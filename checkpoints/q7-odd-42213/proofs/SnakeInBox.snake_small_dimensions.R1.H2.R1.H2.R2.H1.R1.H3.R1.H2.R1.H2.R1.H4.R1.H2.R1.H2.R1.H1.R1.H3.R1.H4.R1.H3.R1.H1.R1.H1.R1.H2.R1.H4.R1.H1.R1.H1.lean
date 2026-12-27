import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2752736 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117658213859356) (lf 57349) (lf 57349)) (lf 56628003282983) (lf 1794255) (lf 2056437)) (node (node (lf 112711552966797) (lf 138553498501216) (lf 112711552966797) (lf 112711552966797)) (lf 7449600047) (lf 12544200348022960848916) (lf 141304224719037)) (node (lf 10256777031044682629126) (lf 9076653869361651826838) (lf 9298167940976811278492) (lf 3490077)) (node (lf 8117414157133615939724) (lf 34638307647519) (lf 9003074085041038983332) (lf 3277145))) (node (node (node (lf 11074084997) (lf 1294366) (lf 11074084997) (lf 11074084997)) (lf 819750800968704134) (lf 15906611405) (lf 16712114405)) (node (node (lf 7674638256168252850316) (lf 139654889193596) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288703017) (lf 999917328870719638) (lf 141304358985967)) (node (lf 7896026205551422750854) (lf 12819341499) (lf 140202833862875) (lf 3162411)) (node (lf 8191210140627843104918) (lf 4228259873) (lf 9076870067985174806694) (lf 3260777))) (node (node (node (lf 4765048839) (lf 126455917625396) (lf 4765048839) (lf 4765048839)) (lf 8560118005452542083208) (lf 16040714439) (lf 16577781975)) (node (lf 7748434236364146507923) (lf 12550856883) (lf 14967070875) (lf 141304291885280)) (node (lf 17044376608787) (lf 4094074925) (lf 9371954918371161129118) (lf 3408183)) (node (lf 123705863954589) (lf 15369543813) (lf 15638241449) (lf 3424633))) (node (node (node (lf 9731907719) (lf 125358553464916) (lf 9731907719) (lf 9731907719)) (lf 12685025453) (lf 1008921229322190992) (lf 8389615675)) (node (lf 14295474325) (lf 9002857885867424759956) (lf 139103322218715) (lf 3383707)) (node (lf 51129505521685) (lf 851282596235411612) (lf 1153045214430625952) (lf 3293509)) (node (lf 10773348923201055662084) (lf 127007486173319) (lf 69826438291503) (lf 85771570872336)))) (node (node (node (node (lf 1204357) (lf 1277980) (lf 1204357) (lf 1204357)) (lf 56628540203047) (lf 6241787981) (lf 2056439)) (node (node (lf 87420906365063) (lf 136354743648356) (lf 87420906365063) (lf 87420906365063)) (lf 12819243183) (lf 990909030104334484) (lf 139104127525053)) (node (lf 10671546503) (lf 136901614297269) (lf 53332690001999) (lf 3178789)) (node (lf 52229017165847) (lf 105015911309471) (lf 61029808365607) (lf 3514795))) (node (node (node (lf 13221601413) (lf 98967321215016) (lf 13221601413) (lf 13221601413)) (lf 26940786663461) (lf 1695823) (lf 16980549845)) (node (lf 1543675923) (lf 97318524493969) (lf 6510272597) (lf 140204578824383)) (node (lf 12416458903) (lf 12819325083) (lf 123710025162911) (lf 3309867)) (node (lf 1318945) (lf 1441185969645944864) (lf 66527500754985) (lf 3342701))) (node (node (node (lf 13355786375) (lf 139650057355316) (lf 13355786375) (lf 13355786375)) (lf 483373) (lf 8781650092566125265038) (lf 25233924200)) (node (lf 29139004465157) (lf 1482805) (lf 53332555817045) (lf 3187075)) (node (lf 102815008792731) (lf 8389107757) (lf 53332690051105) (lf 3522871)) (node (lf 10805813393) (lf 1630279) (lf 68726792429645) (lf 3539321))) (node (node (node (lf 9731907717) (lf 139652204838996) (lf 9731907717) (lf 9731907717)) (lf 11611185293) (lf 5839151123) (lf 17114833147)) (node (lf 99516339626117) (lf 1499191) (lf 139103053766813) (lf 3490067)) (node (lf 85837127663781805736280084) (lf 1135011022027194524) (lf 59930430971941) (lf 3293511)) (node (lf 99517145063557) (lf 13356277897) (lf 140203773452463) (lf 117657408552976)))) (node (node (node (node (lf 1409359877) (lf 92369580261406) (lf 1409359877) (lf 1409359877)) (lf 100617059377319) (lf 7315628109) (lf 2056419)) (node (node (lf 96217938911367) (lf 136354877866086) (lf 96217938911367) (lf 96217938911367)) (lf 11745419407) (lf 1761367) (lf 9445872513899808129212)) (node (lf 14429642887) (lf 12416622761) (lf 53332689936415) (lf 3211559)) (node (lf 86441664369572614550765582) (lf 140200551833775) (lf 13208364209916567142438) (lf 3457381))) (node (node (node (lf 7231862348606289805445) (lf 1376296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940888539839889416) (lf 7449731143) (lf 16443416757)) (node (lf 10403094675) (lf 1466419) (lf 189122443133012) (lf 9445881521099197104318)) (node (lf 12416360585) (lf 9224227824150620029082) (lf 140202699612375) (lf 3244337)) (node (lf 53328528793617) (lf 55531042086981) (lf 1621361843598295080) (lf 3285391))) (node (node (node (lf 11208417415) (lf 125356540198966) (lf 11208417415) (lf 11208417415)) (lf 1532079) (lf 1513254010252525584) (lf 9445854497302812360888)) (node (lf 10537312403) (lf 1387137825643986964) (lf 68725987057749) (lf 3260675)) (node (lf 837756402579759250) (lf 68723570810909) (lf 123710025212065) (lf 3375425)) (node (lf 1008894837821505680) (lf 14430101703) (lf 139104127590605) (lf 3391869))) (node (node (node (lf 1187977) (lf 1753174) (lf 1187977) (lf 1187977)) (lf 3288719399) (lf 14295916691) (lf 17114816699)) (node (lf 7822230220957683957892) (lf 1396149973036613654) (lf 139103322218701) (lf 3277079)) (node (lf 103914654638235) (lf 8523341883) (lf 13134568226422339960868) (lf 3293515)) (node (lf 125906229502117) (lf 127557309087940) (lf 139654017433774) (lf 136349106503696)))) (node (node (node (node (lf 4630683653) (lf 117658348077086) (lf 4630683653) (lf 4630683653)) (lf 127004935774343) (lf 14027432077) (lf 1859763)) (node (node (lf 114910844690577) (lf 2064508) (lf 114910844690577) (lf 114910844690577)) (lf 16040452239) (lf 52232641372183) (lf 1720444884832075870)) (node (lf 118209782145171) (lf 1116994424628740264) (lf 69825364418639) (lf 3408169)) (node (lf 105014032031887) (lf 1144019321196298414) (lf 9076870068535266394278) (lf 3424615))) (node (node (node (lf 1543626759) (lf 100067638165556) (lf 1543626759) (lf 1543626759)) (lf 128104447385737) (lf 14966989007) (lf 16712130743)) (node (lf 12013723795) (lf 3959873587) (lf 16846135515) (lf 141304359002337)) (node (lf 101165137297544) (lf 8389107771) (lf 122609976598687) (lf 3473717)) (node (lf 6509830173) (lf 15369609413) (lf 136904835915945) (lf 3539315))) (node (node (node (lf 1122313) (lf 138550679928886) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 15101206733) (lf 1153058410180968632)) (node (lf 117108525670547) (lf 103916265447589) (lf 68725718556749) (lf 3350935)) (node (lf 1286173) (lf 103915996946589) (lf 1153045214564942032) (lf 3522881)) (node (lf 55528894308389) (lf 14430036103) (lf 130307430383788) (lf 3359103))) (node (node (node (lf 86321394720901) (lf 125359358771296) (lf 86321394720901) (lf 86321394720901)) (lf 4228243495) (lf 981902380739747986) (lf 1711436586065690716)) (node (lf 30238650327047) (lf 7010591510958326464662) (lf 121510330736797) (lf 3277083)) (node (lf 121508719730829) (lf 4228243487) (lf 9003074085041039229092) (lf 3359063)) (node (lf 1026915284316102788) (lf 127557309071496) (lf 811059) (lf 92369446043676))))) (node (node (node (node (node (lf 155653) (lf 123155772080156) (lf 155653) (lf 155653)) (lf 30239321546759) (lf 14631420108) (lf 2007267)) (node (node (lf 918828892453707908) (lf 139653010145376) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449468943) (lf 121510330785941) (lf 141304224653533)) (node (lf 10671546515) (lf 9076653868811560468630) (lf 9298154428528259072156) (lf 3359007)) (node (lf 8117414155484147122316) (lf 69823216672815) (lf 1892455) (lf 3318163))) (node (node (node (lf 13221568645) (lf 136350046027806) (lf 13221568645) (lf 13221568645)) (lf 1035923583082487942) (lf 14832738445) (lf 16712114389)) (node (lf 7674638256168252850312) (lf 3288702993) (lf 1108007568553951382) (lf 141304358887647)) (node (lf 10805764245) (lf 12685107355) (lf 123710025195679) (lf 3195179)) (node (lf 8191210140627843104910) (lf 1441185969645944864) (lf 1908841) (lf 3309929))) (node (node (node (lf 9597689991) (lf 1474612) (lf 9597689991) (lf 9597689991)) (lf 8560118009301034123400) (lf 13893165199) (lf 16577781943)) (node (lf 1220629) (lf 12282388627) (lf 14698569883) (lf 141304291852512)) (node (lf 50029859676187) (lf 4094074909) (lf 9371954918370892693662) (lf 3424567)) (node (lf 10805829777) (lf 125908377247941) (lf 16712016041) (lf 3449251))) (node (node (node (lf 11342520455) (lf 126458065109076) (lf 11342520455) (lf 11342520455)) (lf 11879686285) (lf 5839167571) (lf 8523833435)) (node (lf 12147925125) (lf 9002839869819446395028) (lf 123709890977949) (lf 3178761)) (node (lf 51131384602653) (lf 1135011022429913260) (lf 6913040483) (lf 3342661)) (node (lf 99517413531813) (lf 127008023044231) (lf 1648378493358686254) (lf 86871082516496)))) (node (node (node (node (lf 1204359) (lf 136349911810076) (lf 1204359) (lf 1204359)) (lf 56628540137479) (lf 7315529805) (lf 2023651)) (node (node (lf 96216999387271) (lf 138553766936676) (lf 96216999387271) (lf 96216999387271)) (lf 11879702671) (lf 1098999269653364884) (lf 9445872513900345131228)) (node (lf 12282224791) (lf 12416639145) (lf 69825498701911) (lf 3195173)) (node (lf 86440483642843358226989070) (lf 140200551866551) (lf 13208364209916567371846) (lf 3375461))) (node (node (node (lf 11074183301) (lf 100066832859176) (lf 11074183301) (lf 11074183301)) (lf 57727112241189) (lf 5436465223) (lf 16980549813)) (node (lf 1812111379) (lf 97318390276241) (lf 8120885333) (lf 9445881521099734106334)) (node (lf 12416376969) (lf 16845889723) (lf 140202833862863) (lf 3326251)) (node (lf 2214846493) (lf 175926021586976) (lf 66527500738601) (lf 3162479))) (node (node (node (lf 10134610055) (lf 116560447045686) (lf 10134610055) (lf 10134610055)) (lf 163831125229612) (lf 1712209) (lf 141303956283577)) (node (lf 46732801187861) (lf 33538661720085) (lf 68725718605909) (lf 3195139)) (node (lf 120407194837147) (lf 8389107741) (lf 6510338081) (lf 3359035)) (node (lf 15100813469) (lf 56630687948871) (lf 68726792429613) (lf 3187075))) (node (node (node (lf 11342520453) (lf 123159664394326) (lf 11342520453) (lf 11342520453)) (lf 15906218149) (lf 6107586579) (lf 16980599003)) (node (lf 117108525670533) (lf 1396149973036711974) (lf 123709890928845) (lf 3178773)) (node (lf 85837127663781805736280076) (lf 1564735) (lf 13134568226422340206660) (lf 3162443)) (node (lf 125906229469349) (lf 15638077639) (lf 131407143362735) (lf 123154966773776)))) (node (node (node (node (lf 2483101701) (lf 98966650126366) (lf 2483101701) (lf 2483101701)) (lf 96218610196615) (lf 14027432133) (lf 2056403)) (node (node (lf 927837190414786694) (lf 138553901154406) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452263) (lf 6376054807) (lf 9335178535360133824700)) (node (lf 14429905047) (lf 136901614280873) (lf 69825498701855) (lf 3227943)) (node (lf 88521357615255) (lf 140200551833759) (lf 128108608413863) (lf 3539301))) (node (node (node (lf 1105927) (lf 136350717116456) (lf 1105927) (lf 1105927)) (lf 10920940892388331929608) (lf 7449862223) (lf 17114800375)) (node (lf 12013707411) (lf 3691421747) (lf 189124053745748) (lf 9445881518900173848766)) (node (lf 828750302433935496) (lf 1548349) (lf 122610245099679) (lf 3375413)) (node (lf 6509830175) (lf 55531042021381) (lf 136904835916005) (lf 3342703))) (node (node (node (lf 13355901063) (lf 126456051843126) (lf 13355901063) (lf 13355901063)) (lf 12483674284) (lf 15101206735) (lf 1153058410315284664)) (node (lf 12147925139) (lf 11363464594523139899412) (lf 53332555767837) (lf 3293443)) (node (lf 981886983952629915) (lf 103916399665309) (lf 141302345490593) (lf 3408193)) (node (lf 1351717) (lf 15503843527) (lf 139104127590573) (lf 3416479))) (node (node (node (lf 1384585) (lf 136353804124246) (lf 1384585) (lf 1384585)) (lf 4228259887) (lf 14698602707) (lf 16846119099)) (node (lf 1237015) (lf 105015777091751) (lf 123709890863261) (lf 3293463)) (node (lf 103914654638229) (lf 4228309039) (lf 130307766132933) (lf 3342667)) (node (lf 125905692565637) (lf 114362498449544) (lf 1007715) (lf 138548129792016)))) (node (node (node (node (lf 4630814725) (lf 123155906297886) (lf 4630814725) (lf 4630814725)) (lf 127005875364007) (lf 14832738501) (lf 1728691)) (node (node (lf 6493974569610265067656) (lf 2080894) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1450033) (lf 12617996332616565440534) (lf 1720444884832075838)) (node (lf 118208171532423) (lf 4228358203) (lf 69825364418591) (lf 3424553)) (node (lf 105014031999119) (lf 1144019321196298398) (lf 8781695141208057757862) (lf 3457383))) (node (node (node (lf 4764852231) (lf 116560312827956) (lf 4764852231) (lf 4764852231)) (lf 6789194545579406164104) (lf 16040730831) (lf 17114783975)) (node (lf 14161207443) (lf 3691405331) (lf 14832853147) (lf 141304358969569)) (node (lf 101165808402568) (lf 33539064504349) (lf 140202699579551) (lf 3506485)) (node (lf 6509830161) (lf 13758931077) (lf 15638257833) (lf 3252619))) (node (node (node (lf 22541129293831) (lf 139650191573046) (lf 22541129293831) (lf 22541129293831)) (lf 4094009381) (lf 14027432081) (lf 2056315)) (node (lf 117110136283283) (lf 101716973625493) (lf 68725718556701) (lf 3416479)) (node (lf 18143888236565) (lf 139100905971885) (lf 1013431976714698912) (lf 3547567)) (node (lf 55528088969221) (lf 15503777927) (lf 138554371571884) (lf 3383707))) (node (node (node (lf 95118293082253) (lf 126458870415456) (lf 95118293082253) (lf 95118293082253)) (lf 3154436111) (lf 1744981) (lf 1711436586065690684)) (node (lf 47830836371463) (lf 9076653869361651925158) (lf 139103053717661) (lf 3326235)) (node (lf 6936696433977169445004) (lf 8523341871) (lf 8707908163813707907236) (lf 3178841)) (node (lf 1026919682631049348) (lf 181425459019852) (lf 679987) (lf 98966515908636))))) (node (node (node (node (node (lf 141838207991812) (lf 125354795368476) (lf 141838207991812) (lf 141838207991812)) (lf 56628540153895) (lf 1679437) (lf 2007251)) (node (node (lf 17043571204103) (lf 126459138850916) (lf 17043571204103) (lf 17043571204103)) (lf 91277957943850287122137102) (lf 121510330671253) (lf 141304224653501)) (node (lf 12282159251) (lf 101717107974313) (lf 1826911) (lf 3490079)) (node (lf 8117414157133615890572) (lf 69823216672799) (lf 61029942616103) (lf 3408225))) (node (node (node (lf 10000375941) (lf 138549069316126) (lf 10000375941) (lf 10000375941)) (lf 1035927981531652230) (lf 15906480269) (lf 16712114357)) (node (lf 7674638256168252833928) (lf 3288670225) (lf 1108003719927611542) (lf 141304358887615)) (node (lf 12416376981) (lf 16845873339) (lf 123710025162959) (lf 3244331)) (node (lf 8191210140627843072142) (lf 175926021685296) (lf 66527500755045) (lf 3178861))) (node (node (node (lf 10134560903) (lf 136351522422836) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034107016) (lf 16040845519) (lf 16577650871)) (node (lf 29139004465171) (lf 12550824083) (lf 9224371956933029675162) (lf 141304157634784)) (node (lf 10404369013426366930962) (lf 8389107765) (lf 9371950412022486253726) (lf 3473719)) (node (lf 15100813471) (lf 125908377182341) (lf 1117020816129425576) (lf 3473785))) (node (node (node (lf 1122439) (lf 1736788) (lf 1122439) (lf 1122439)) (lf 15906250925) (lf 6107603027) (lf 8523833403)) (node (lf 14295408773) (lf 9002857884217955877012) (lf 139103053766869) (lf 3211529)) (node (lf 51131384569877) (lf 1135011022429913244) (lf 15504023779) (lf 3211591)) (node (lf 95119098552453) (lf 1035945575865442438) (lf 1648386740299874350) (lf 100065222246416)))) (node (node (node (node (lf 9798992004) (lf 138548935098396) (lf 9798992004) (lf 9798992004)) (lf 10846928735012546469894) (lf 6241755205) (lf 2023635)) (node (node (lf 96217938927759) (lf 139653278580836) (lf 96217938927759) (lf 96217938927759)) (lf 16040468655) (lf 1098995421161226388) (lf 9445872513900345131196)) (node (lf 14429708439) (lf 136901614297257) (lf 53332690001951) (lf 3260709)) (node (lf 86441664369572614550798358) (lf 140200551866527) (lf 13208364209916567371814) (lf 3391845))) (node (node (node (lf 13221666949) (lf 116559507521576) (lf 13221666949) (lf 13221666949)) (lf 57727649128487) (lf 7449747535) (lf 16443547861)) (node (lf 82814444134824463330082835) (lf 97318457409704) (lf 8120967255) (lf 9445881521099734106302)) (node (lf 10805747849) (lf 12550824091) (lf 123710025097375) (lf 3457327)) (node (lf 53328528793629) (lf 175925887369248) (lf 1621361843598311524) (lf 3211631))) (node (node (node (lf 11208351879) (lf 117659958689846) (lf 11208351879) (lf 11208351879)) (lf 1433773) (lf 53331750412305) (lf 141303956185273)) (node (lf 46732801122309) (lf 1387141674136125476) (lf 68725718605853) (lf 3227907)) (node (lf 120407060603027) (lf 33538661785629) (lf 6510321697) (lf 3522875)) (node (lf 123705863938193) (lf 56630687883271) (lf 1639370194458083372) (lf 3219847))) (node (node (node (lf 1122437) (lf 125358687682646) (lf 1122437) (lf 1122437)) (lf 15906349229) (lf 14430150867) (lf 16980598971)) (node (lf 117110136348821) (lf 1396149973036711958) (lf 139103322218709) (lf 3211543)) (node (lf 85837127663781805736230924) (lf 4228341815) (lf 13134568226422340206628) (lf 3195211)) (node (lf 125905424130181) (lf 14027382921) (lf 139654017630414) (lf 125353990062096)))) (node (node (node (node (lf 4630585349) (lf 100066161770526) (lf 4630585349) (lf 4630585349)) (lf 100616656707719) (lf 14832771277) (lf 2056371)) (node (node (lf 927837191354310790) (lf 139653412798566) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819226767) (lf 5839052823) (lf 9445872510601273245884)) (node (lf 100615985488019) (lf 16711622837) (lf 69825364451415) (lf 3309863)) (node (lf 105014166282391) (lf 140200551768223) (lf 131407143297191) (lf 3359079))) (node (node (node (lf 1543577607) (lf 138549740404776) (lf 1543577607) (lf 1543577607)) (lf 10920940892388331913224) (lf 7449731087) (lf 16712130791)) (node (lf 14161191059) (lf 3959857203) (lf 6376104027) (lf 9408965512754617893054)) (node (lf 87970997764232) (lf 4094124085) (lf 140202699612319) (lf 3391797)) (node (lf 2214830097) (lf 1459212463857246212) (lf 15638257893) (lf 3482023))) (node (node (node (lf 13356032135) (lf 1490998) (lf 13356032135) (lf 13356032135)) (lf 3288703013) (lf 14027448465) (lf 1121531563521933496)) (node (lf 14295408787) (lf 1387141674136010772) (lf 53332555702301) (lf 3318163)) (node (lf 981886983818403986) (lf 139100906021045) (lf 141302345474257) (lf 3440961)) (node (lf 29140078370853) (lf 13893165191) (lf 130307497500845) (lf 3441021))) (node (node (node (lf 1155085) (lf 138552827412566) (lf 1155085) (lf 1155085)) (lf 3288719375) (lf 14430134419) (lf 1144052860663316666)) (node (lf 30238650327059) (lf 101717107859607) (lf 139103322218653) (lf 3162395)) (node (lf 121508719763613) (lf 4228309023) (lf 130307766132901) (lf 3178833)) (node (lf 125906229436549) (lf 127556637982856) (lf 1007699) (lf 139647641436176)))) (node (node (node (node (lf 9463472261) (lf 125354929586206) (lf 9463472261) (lf 9463472261)) (lf 127005338427527) (lf 15906480325) (lf 9224480056518695862450)) (node (node (lf 7674566190327676371080) (lf 138555109113976) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288719401) (lf 122609976533143) (lf 1720444884831944766)) (node (lf 118209782210711) (lf 8254906427) (lf 69825364353055) (lf 3457321)) (node (lf 7010483411371519295630) (lf 1144019321196232862) (lf 9076843046387410583718) (lf 3539303))) (node (node (node (lf 2617434119) (lf 123157382692916) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034123428) (lf 14027448463) (lf 17114783959)) (node (lf 12013756563) (lf 12282405043) (lf 14967070931) (lf 141304224751841)) (node (lf 101165808386184) (lf 68723570860085) (lf 140202699514015) (lf 3522869)) (node (lf 10805829789) (lf 15369674949) (lf 16712016101) (lf 3375481))) (node (node (node (lf 1188959098322862084) (lf 117661971955796) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 7315234853) (lf 123709085556881) (lf 8523849851)) (node (lf 10537312389) (lf 6936804533563976614036) (lf 68725718491165) (lf 3514795)) (node (lf 51129505521691) (lf 139100905971869) (lf 1153045214564941984) (lf 3178821)) (node (lf 55528894341157) (lf 127008023109831) (lf 1957999) (lf 3441023))) (node (node (node (lf 112710479126669) (lf 1835104) (lf 112710479126669) (lf 112710479126669)) (lf 7449468967) (lf 6241820693) (lf 1711436586065559612)) (node (lf 47832447049751) (lf 9076653869361651925142) (lf 139103053652125) (lf 3391773)) (node (lf 8117288054694580748428) (lf 8523341855) (lf 9003056068993060733092) (lf 3211609)) (node (lf 1368103) (lf 1695949) (lf 1666398938913718322) (lf 100066027552796))))) (node (node (node (node (node (lf 1106053) (lf 126454307012636) (lf 1106053) (lf 1106053)) (lf 56627600613383) (lf 5436448837) (lf 2007219)) (node (node (lf 9961593105863934074886) (lf 1867876) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879702695) (lf 1098999269653364932) (lf 141304224522429)) (node (lf 14429642899) (lf 12416639157) (lf 69825498701915) (lf 3522847)) (node (lf 1302559) (lf 69823216607263) (lf 61029808365639) (lf 3490145))) (node (node (node (lf 11074117765) (lf 139648580960286) (lf 11074117765) (lf 11074117765)) (lf 1384489) (lf 8707854109071898083468) (lf 16980549861)) (node (lf 1204243) (lf 11215841098488869093392) (lf 1108007568553853078) (lf 141304358756543)) (node (lf 10805764233) (lf 12819325107) (lf 140202833862871) (lf 3260715)) (node (lf 8191210140077751713934) (lf 175926021685280) (lf 57731273498665) (lf 3309933))) (node (node (node (lf 11208302727) (lf 138550545711156) (lf 11208302727) (lf 11208302727)) (lf 385069) (lf 16040714383) (lf 2039929)) (node (lf 46732801122323) (lf 837769598330101906) (lf 1810525) (lf 3162371)) (node (lf 87421711769747) (lf 4094009373) (lf 1843297) (lf 3506487)) (node (lf 123705863954577) (lf 1026937276964839556) (lf 1941613) (lf 3506553))) (node (node (node (lf 9731907717) (lf 136353669906516) (lf 9731907717) (lf 9731907717)) (lf 12684992677) (lf 5704933395) (lf 8255135803)) (node (lf 14295670933) (lf 9002857885867424645268) (lf 121510733455517) (lf 3244303)) (node (lf 85835946946058649289785356) (lf 1135011022429847708) (lf 1876069) (lf 3227975)) (node (lf 125905692598437) (lf 14027382981) (lf 140203773452495) (lf 116557896908816)))) (node (node (node (node (lf 1089541) (lf 139648446742556) (lf 1089541) (lf 1089541)) (lf 10847144907794660253702) (lf 7315497029) (lf 2023603)) (node (node (lf 113810124972175) (lf 1884262) (lf 113810124972175) (lf 113810124972175)) (lf 12819226791) (lf 1098999269653250196) (lf 9445872513900345000124)) (node (lf 12282159239) (lf 16711622839) (lf 69825498701903) (lf 3309861)) (node (lf 86441664369572614550798350) (lf 105015642808479) (lf 13208337187768711561254) (lf 3424613))) (node (node (node (lf 13221798021) (lf 117659019165736) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331929636) (lf 6375989319) (lf 16443547829)) (node (lf 10134659219) (lf 97318457409680) (lf 8120967253) (lf 9445881521099733975230)) (node (lf 12416458901) (lf 16845856923) (lf 140202833862815) (lf 3211569)) (node (lf 2214846481) (lf 1613893) (lf 1621361843598311464) (lf 3244399))) (node (node (node (lf 13355835527) (lf 123157516910646) (lf 13355835527) (lf 13355835527)) (lf 1532077) (lf 53331750395921) (lf 1153058410315284712)) (node (lf 10182981046450943836164) (lf 1387141674136125460) (lf 53332555767885) (lf 3252619)) (node (lf 120407194820755) (lf 68723570810925) (lf 12986944728738600452128) (lf 3350935)) (node (lf 15100813457) (lf 1468220762757849094) (lf 1639378441399271468) (lf 3375485))) (node (node (node (lf 11342585993) (lf 126458199326806) (lf 11342585993) (lf 11342585993)) (lf 15906218125) (lf 14698586323) (lf 17114816731)) (node (lf 117110136283269) (lf 1396146124410372118) (lf 123709890928797) (lf 3227927)) (node (lf 88521223397525) (lf 4228341791) (lf 13134550210374361710628) (lf 3244363)) (node (lf 99517413499013) (lf 15637995657) (lf 131407076245678) (lf 1179664)))) (node (node (node (node (lf 2483200005) (lf 116558836432926) (lf 2483200005) (lf 2483200005)) (lf 127005875314855) (lf 15906513101) (lf 1859795)) (node (node (lf 114908697043081) (lf 2031736) (lf 114908697043081) (lf 114908697043081)) (lf 16040583343) (lf 47834326425623) (lf 2089087)) (node (lf 118208171532435) (lf 16711622825) (lf 69825364451359) (lf 3375401)) (node (lf 122608365609119) (lf 860289795624386718) (lf 9076870068535266394310) (lf 3408231))) (node (node (node (lf 4764803079) (lf 139649252048936) (lf 4764803079) (lf 4764803079)) (lf 128104447402121) (lf 14027448519) (lf 16712130775)) (node (lf 10403111059) (lf 3557187603) (lf 14967087323) (lf 141304359002361)) (node (lf 101165808402580) (lf 4094124061) (lf 140202699579599) (lf 3424565)) (node (lf 53328528777233) (lf 14295867589) (lf 16712016103) (lf 3359091))) (node (node (node (lf 7305658333200028598407) (lf 136351656640566) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094042157) (lf 123709085573265) (lf 1153058410315186360)) (node (lf 99516339626131) (lf 101716973740181) (lf 68725987057693) (lf 3326211)) (node (lf 981886983952621714) (lf 139100906021021) (lf 141302345474209) (lf 3506497)) (node (lf 29139809902597) (lf 15503909063) (lf 139104127393965) (lf 3539325))) (node (node (node (lf 15944059559941) (lf 139652339056726) (lf 15944059559941) (lf 15944059559941)) (lf 7449485359) (lf 14698569875) (lf 2072701)) (node (lf 47832446984211) (lf 105015642742935) (lf 139103053717709) (lf 3244315)) (node (lf 121506572181645) (lf 8523341879) (lf 9003074085041039229124) (lf 3391829)) (node (lf 810742502202318980) (lf 127557309087880) (lf 1007667) (lf 86871887822876)))) (node (node (node (node (lf 10000343173) (lf 126454441230366) (lf 10000343173) (lf 10000343173)) (lf 127005875298439) (lf 13758931085) (lf 16980582645)) (node (node (lf 7674638247921714299016) (lf 139654620758136) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288719377) (lf 1108007568553951430) (lf 1720444884026638398)) (node (lf 118209782145159) (lf 94905178124558541550665754) (lf 123710025195735) (lf 3522857)) (node (lf 8191075032088930599054) (lf 1144019320927797406) (lf 9076870068535266164902) (lf 3178857))) (node (node (node (lf 4764917767) (lf 125356405981236) (lf 4764917767) (lf 4764917767)) (lf 8560081976655523119240) (lf 14966972615) (lf 17114783927)) (node (lf 14161240211) (lf 12148170899) (lf 16846151899) (lf 141304291885304)) (node (lf 1269787) (lf 68723570860061) (lf 9371954918371161194654) (lf 3359031)) (node (lf 88521357631633) (lf 14295801989) (lf 136904835899561) (lf 3408249))) (node (node (node (lf 9731907719) (lf 123159530176596) (lf 9731907719) (lf 9731907719)) (lf 11879686309) (lf 15101206673) (lf 8389615707)) (node (lf 12147990677) (lf 9002857885867424759972) (lf 123709890978005) (lf 3547567)) (node (lf 51129237069845) (lf 139100905906333) (lf 1153045214564843680) (lf 3227973)) (node (lf 55528894275589) (lf 118211393151111) (lf 69826438291535) (lf 3539327))) (node (node (node (lf 112710479093893) (lf 136354475212896) (lf 112710479093893) (lf 112710479093893)) (lf 4228243471) (lf 5704818709) (lf 1711436585126035516)) (node (lf 47832446984199) (lf 9076626847213796245654) (lf 8265136760400524181660) (lf 3440925)) (node (lf 8117414157133615939732) (lf 34638576148511) (lf 9003074083391570215076) (lf 3227993)) (node (lf 30239724216359) (lf 1794253) (lf 2023669) (lf 116558702215196))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x228e0d58375074d 0x229642684ad109d 0x229e42e84ad10bd 0x229c25784ab10d5) (w 0xbe43078300914f 0xb7430382e685f3 0xb9e15e82fc85bb 0xe14180c65d0d39)) (q (w 0x17d62fa869c9153 0x14b40d280530891 0x944144828d02ae 0x194036800c851b) (w 0x1e363e9878c9157 0x1a4634a86010d21 0x1a5631e8537093d 0x1cfa3bcc7db0ef1))) (q (q (w 0x1f4c3e848ad8fb6 0x1602458c785115f 0xbaa2bdc57b0c06 0x784125838303fe) (w 0x1b2436787090e4a 0x160600286c70d9a 0x1aaa459c2990125 0x54245ac60d0c26)) (q (w 0x55a0b7c16f0162 0x22de0be81850646 0x22e634e85f705d9 0x22ee29685230805) (w 0x122624786050911 0x1a2c247c6130915 0xacc17648bd8c52 0x1a2a460c0fd117f)))) (q (q (q (w 0x231631488c38cd2 0x434463c63d0945 0x232e3ed87d89193 0x19f434e88cd8f9e) (w 0x32467c65d0a36 0x129a468c1030212 0xf44250c4a10c1a 0xefc24648d38a4a)) (q (w 0x1adc46148d581de 0x71409d48c38c3e 0x1bf63e986fc91af 0x23663ec87db0f79) (w 0x196246dc0e70915 0x1af418b85c30c3e 0x211441e8829108e 0x1cdc3e186fe907b))) (q (q (w 0x21163e987528dff 0x211e32986331135 0x196632c85ff0cad 0x1a3a3b6c7cd0ed9) (w 0x1edc2fe48dd8cd2 0x188c32747b78dc2 0x238635b864e91bf 0x15a39bc7c30e6d)) (q (w 0x22b439948e387b2 0x239e1c982f891cb 0xbf2474c5c30cb1 0x1dda475c63f0726) (w 0x17042bb47778fa6 0x5b437f82d291db 0xb4e370873282db 0x1e1a37fc3d70b39))))) (q (q (q (q (w 0x211439a47878f12 0x23c63c2854e91df 0x194a479c3d70949 0x14a425148f58c3e) (w 0x23e61db848691ef 0x129a47dc6690d19 0x129e31e853b07b2 0x128246dc63111b5)) (q (w 0xddc34e48fd87b2 0x240629388fc91ff 0x2372481c7db0ea1 0x22b43a849058d72) (w 0x24260de819c920f 0x242e3fd80e70ffd 0x402486c60f05c1 0x9ec17546ed8dda))) (q (q (w 0xedc244427b84fe 0x243e39f82ea84ff 0x1bca488c2b305a1 0x185434646d58daa) (w 0x1b7438046f38c0e 0x210c07388648dbb 0x1ca43c187708e03 0x194a489c24b07f6)) (q (w 0xafc17049158c6e 0x195248cc0db122f 0xf64006491b8b86 0x247e1b582fc923b) (w 0x1cae12586d90e55 0x1efa490c6050949 0x122a491c7350fa6 0x18fc17e492588da)))) (q (q (q (w 0x24a610a82f8924f 0x2322495c5f90add 0x6f409a48c98a76 0x1bbe3dd86ee925b) (w 0x242c06f80e11075 0x13ec314848a9077 0x20a418588389217 0xc44183882a925f)) (q (w 0x104c1fb492f925e 0x97c129493187ea 0x1f4e3e987349267 0xb8249ac3d90949) (w 0xe2c129493786ba 0x240e48187d88717 0x23bc1d649398756 0x24f62a9868e9277))) (q (q (w 0x24fe0e581bd1035 0x1f024a0c5c70d21 0x25163aa89438f86 0x25261d589478c92) (w 0x12824a5c51f11f9 0x1f6c3ca494d8a52 0x253e331869c8f2b 0x2546306861b05fd)) (q (w 0xbfa4a9c66b0989 0x1ca412549558c7e 0x255e31986528e53 0x25660e2852f0abd) (w 0x1a2a4adc4bb0ab9 0x534262495d8c0e 0x41c006414d88ee 0x234440c495f8222)))))) (q (q (q (q (q (w 0x191417f496192be 0xaf4315893692c7 0x43c082800c926f 0x259e48383a692cb) (w 0x1f524b4c7370fa9 0x25a433e47d58f86 0x19f24b6c2d512d7 0x13e413f496f89ae)) (q (w 0xfe420a848892e3 0x11c420188ab076e 0x1ad4360497388de 0x100c25b84e50972) (w 0x25cc246848b076e 0x25d606a800c92e7 0x25ce4b9897781ca 0x4d24bcc3d710e1))) (q (q (w 0x233433d497b80e2 0x25f645687ce919b 0x1f3c1d3854d0cf9 0xbac39f87db0ea2) (w 0xbaa2a6c65d06ee 0x19741bb867d12fa 0xc3c18a88388e7f 0x25fe1bb82ea92fb)) (q (w 0x26061bb896705d5 0xe9c422c8450fa1 0x15361a2854c9307 0x261607980c30271) (w 0x4f24c3c4a910c9 0x1f0c3aa498981ba 0x261c4bc498b8e36 0x263620e85da92f3)))) (q (q (q (w 0x164c02a83d312e5 0xc5c110828f0b2a 0x195402a8547061e 0x18d44bc86230c9e) (w 0xef42be49738b26 0x263e4b582cc92f3 0x1db61fd876d0f59 0x19a435547ad8bc6)) (q (w 0x1f743e187429323 0x264e34e82eb0e87 0x1c944cac7bb0d99 0x9ac2ed4997800a) (w 0x94a4ccc5770afa 0x1f0c38d435b86b6 0xd6e1aa835a8e37 0xfec00289950edd))) (q (q (w 0x266e15982cc932b 0x243a4cec5f30ad9 0x17442bb46e18dc2 0x267e2fc82ea921f) (w 0x94a4d0c2b305d5 0x15ba1abc35706be 0xca41cc435f83b2 0x1b5a4d1c1a5033e)) (q (w 0xafc06046d78db2 0xe2413382528db3 0xaf417382e305c2 0x269e160861c934b) (w 0x268248bc0d7122d 0xd1416749a986ee 0x26b64c1867c9357 0xb3c4d7c8ef074d))))) (q (q (q (q (w 0x1ab4300864e9363 0x26d633882529367 0x124dbc8450cf5 0x15da366c6cf0d9a) (w 0x103c33c46cf8c42 0x26ee15e82de9373 0x1d2238fc6df0e3d 0x1b7c39e47498dbe)) (q (w 0x1cf64cb824a8dbf 0xfea392c7250495 0xd4c129476f8ede 0x211433f435386b2) (w 0x222c35b888c86b3 0x265e35b8898908b 0x52c26249bd9136 0xb824dfc66f0a6a))) (q (q (w 0x2f416349c184ce 0x270e03c8184817b 0x1a724e2c3091375 0x27264bf89c78bee) (w 0x1b1e36486c70009 0x1ab2364c7b50e39 0xacc177471d8cd2 0x27361e2857c9397)) (q (w 0x273e32e83771359 0x1ad24e8c3450cf5 0x259c4d049d38726 0x5fe0a3817e93ab) (w 0xb3c4ebc5f70cf9 0x1b6c39a87d113b3 0x1bd63e586f48db7 0x30239ac2b105f9)))) (q (q (q (w 0x276e06c87d1828e 0x122a4eec6230ca9 0xc5c32c49df89f6 0x278e0d4813693c3) (w 0xb324f2c3751341 0xdf434e49af935e 0x27a618b89dc93cf 0x18724f5c46d0945)) (q (w 0xd8a197c32f065a 0xa4404949ed8646 0x27be15283ac8523 0xc544f8c6250ca9) (w 0x27d6133836693e7 0xd961b2824f06d1 0x142c1b4c65d11fd 0xc3c18b822093ef))) (q (q (w 0x226c4d9828f0cae 0x2394167465780aa 0xeac48382f09367 0x164c2ca865693f3) (w 0xc2432845938c6a 0x14a42ad45958c4a 0x195e1d784888ca3 0x21f24fdc6210ca9)) (q (w 0x164c44d86bb12e6 0x27f6236848c8b27 0xbf24f3c51b13cd 0x15b24ffc30f0216) (w 0x1f72500c2d10bf2 0x188c3294a038f86 0x934127839c940b 0x16cc2b2859c940f))))))) (q (q (q (q (q (q (w 0x1f543c74a098c6a 0x282e292849e8f1f 0x2836239851f093d 0x464507c4750949) (w 0x15417f4a118c8a 0x11042f84a1380a6 0x177c2f08912942b 0x28662b28598942f)) (q (w 0x88a50dc5b70ca9 0x11c09d4a1d851e 0xbf45098a1c943f 0x287608984a505fe) (w 0x38c09e802105c5 0x22a628d88a89443 0x13c4511c4590ac1 0xb4e16987d8944b))) (q (q (w 0x1e623ecc5c70d19 0x1ed43cd4a039406 0x289e294855e8f37 0x28a628f84e30ab9) (w 0x1e424c4c06d1311 0x7c09b47918f6a 0x16cc4fd4a2b8276 0xc844fa4a2d8c6a)) (q (w 0xb724fac2e305c2 0x1f543e04a2f81be 0x1f560a483308f83 0xa3c17b80510441) (w 0x24ce14489329463 0x1232519c0490b39 0x18c42368a3581ce 0x28e620b8560946f)))) (q (q (q (w 0x128236bc6d70009 0x16ac4434a3b8a4e 0x215407e8820947b 0xe76190839c947f) (w 0xe2a467c37d119d 0x9441b3438b8722 0x18bc0fa82e286cf 0x290e14982fa9483)) (q (w 0x18fc33483910d5a 0xb9c14782fe948b 0x240c34f4a47857a 0x292e2b1858c9493) (w 0xe72526c64305cd 0xfda527c2e7148e 0x27041714a5187b6 0x294e29388c69383))) (q (q (w 0x48600480070241 0x233a52ac2a50fdd 0x1d6252bc34b09b6 0x158c2c747598eb6) (w 0x291c4d28a4e94b3 0x19f24d2c2bd05c2 0x23c2244a4f8cba 0xaf4522835a94b7)) (q (w 0x29761de81f8948b 0x297e023804d0135 0x122a3ccc7c30f31 0x185435647c389da) (w 0x298e011848c94c3 0xc02383c75b0e0d 0x197434d48cd919a 0x279e32e89e694cb))))) (q (q (q (q (w 0x299e42c834b0ff9 0x24e64f3837d1271 0x1ac635886090d65 0x22ca359c51b0601) (w 0x13414848b3888e 0x271631289c48523 0x165205ec32d0179 0x46c253432d8c72)) (q (w 0x16563168978894f 0x27324bcc63913fd 0x18d450d49cd8c5a 0x286e3188a3493ff) (w 0x12146c28b0519 0x1b2c00246d38da6 0x1636880048d97 0x92a056c6e90159))) (q (q (w 0x1c8c12546d18e42 0x92e393824a8dd3 0xc7a142c72d0509 0x1d3418f47218e96) (w 0x1c8e3b583fa863f 0xfea393c77107f5 0x1ee42fe43fb8ee6 0x1c0e3ed87028bfb)) (q (w 0xa12390c7db0e41 0x1e2438242858f6a 0x2b63c480ac8e0b 0x1eaa18fc75b063d) (w 0x1f2c368472d8f96 0x1c8e3e587228da3 0x1b2a385c7cd0e15 0x1f3437446cb8f9a)))) (q (q (q (w 0x1c4e3dd87128dd3 0x1d9a3a5c7bb0ebd 0x1eec3bf474d8f76 0x1c363d8870c8eb7) (w 0x123afc7b10f41 0x1ec412540058f62 0x1d863c187608497 0x1b4a3b3c7830ed1)) (q (w 0x1e0c39346d38f06 0x1bee3a786fa8e4f 0x2872146c00b0519 0x764500474f8c8a) (w 0x1dae4a383ac8ed3 0xb322b8c1d90ae1 0x25223b8c1d91256 0xefc006477386fa))) (q (q (w 0x122c24484710eff 0x20323c1c62909da 0x1cf23c4c343068a 0xb3c0eb82b7056a) (w 0x840fc47a185aa 0x1dc23d5c2e31382 0x15b23b8c7d30f1a 0x3f417647b18f1a)) (q (w 0x190c2ce47b586ea 0xbb23ddc2170f73 0xe1445487df0e92 0x100a3e5c0fd0566) (w 0x1f6e29087cd8a56 0x1764454c26d0d1d 0x122420e86131257 0x13b445e86290916)))))) (q (q (q (q (q (w 0x28061c288c09293 0xacc3248923059d 0x28761c589269247 0x1daa4a2c945074d) (w 0x25143244a358686 0x244a534c37d128b 0x15b42b78259081e 0x1abc14b839694d7)) (q (w 0x1ed2536c6691322 0x29c642a8a6f8566 0x32539c9471145 0x16944474a75821e) (w 0xd141a587fa94ef 0x24ae495868a8ff7 0x236c53cc4710019 0x121c20e892a94f7))) (q (q (w 0x18a4462866914fb 0x26cc4604a7f89da 0x2a0e1ba8a818566 0xb32542c3431145) (w 0x262c117493b9276 0x2a2633288fe950f 0x2a2e14482950135 0xed2546c02b05bd)) (q (w 0x11944ca4a8f8eba 0x9ac2ec4a9188ce 0x1a3c16f84211527 0x2a56304860f0d1a) (w 0x1cf254bc6371409 0x1aba54cc201040e 0x141c4a74a9b8cd2 0x253e30984a48a0f)))) (q (q (q (w 0x30254ec2051495 0x51c15f8475022e 0x10842ec4a9f81ae 0x2a8e29884029543) (w 0x127a552c5050d39 0x8142c74aa78a76 0xe14289869e9553 0x2ab61ea83f29557)) (q (w 0x13ec557c0ed0915 0x10843474ab18c56 0x2ad61e886949567 0x122a55bc4f711f1) (w 0x14cc2014ab981de 0x17dc1754abb8a72 0x2afe10182ee957b 0x22e2560c11b11f9))) (q (q (w 0x46c49a48b99196 0x2b1629c84a09587 0xcfc563c6610cf9 0x2b2631e86b4867f) (w 0x2aba46ac63111a9 0x1a6a565c63108da 0x173a566c27304ee 0x2b32567c7230f4a)) (q (w 0x2b461398271157a 0x2b4e32083d7093d 0x1d8a56ac2590b9d 0x1d8e00c83b50dae) (w 0xbaa56bc5f90b1d 0xce45634ad984e6 0x2b6e01f858e958f 0x292e13b82711495))))) (q (q (q (q (w 0x2b6a56ec7910f89 0x14ec4124adb807a 0x2b8620383b495bf 0xbaa56fcadf1141) (w 0x158c2b54ae386d6 0x2b9e0a2818e95cb 0x2ba656a872b0f51 0x2bae1b886650d39)) (q (w 0x19ea576c3d70b2d 0xe9a577c5cb04ae 0xbc0064af186e2 0xce41b783a695e7) (w 0x9d613a8ae695eb 0x2b9e2e5899d15dd 0xc0a577c0170461 0xde41d54af7823a))) (q (q (w 0x2bee332869a95f3 0x2bf6246841b0a01 0x2bfe39387a70b99 0x1dba580c7b30bc5) (w 0xce4578474d8e9a 0xeac4c5823295e3 0xf6408f84a49317 0x1d641d34b038c8a)) (q (w 0x2c1e3aa83a6960b 0x208a524ca490755 0x22b445c4b09823a 0x2c2e465869c9173) (w 0x15aa586c66b0805 0x172420386790f1e 0x2a74218858e8cf3 0x10c610285630b4e)))) (q (q (q (w 0x12823c7c46d15a5 0xfda569c0f30792 0x260c5274b0f87ae 0x2c463a4879c9307) (w 0x26b626b834b1359 0x1c5a4dbc9b7074d 0x232c4e44b138dc2 0x23ee35b88fa9393)) (q (w 0x100a58ac0ef0019 0x22b41764b1787a2 0x11b446a4b198ea2 0x116c1dd83f89637) (w 0x2c7e1ac83ac963b 0x127a590c3d70941 0xfda591c3d10a72 0xf1c1fa4b2588aa))) (q (q (w 0x36c58a4b279262 0x22e61bb88b8962b 0x16742cb82930441 0x1a60348b1c9653) (w 0x2c761fb893108c1 0x2cae58e843907ed 0x2cb61fb802307e1 0xeaa597c3c707e1)) (q (w 0x2cc61bb88b90ea2 0x262a4fcc20513f1 0x2a341704b33840a 0x2cd614b85ee951b) (w 0xfca559cab311f5 0xccc3ec4b37808a 0x2ce625c86748fb3 0x2cee1ec811f0941)))))))) (q (q (q (q (q (q (q (w 0x61259ec4750019 0x1b043294b3f80fa 0x144c1be8a489683 0x2d1621d85f09687) (w 0xeaa57cc29f15f1 0xdd41764b479496 0x2d2e02083ce9693 0x2d361b9820905d5)) (q (w 0x162a5a7c20b05dd 0x127a215c42d0856 0x164c2cc4b518a62 0x2d4e31986970b2e) (w 0x153a5aac0ff041d 0x114c2af4b57889e 0x24a5adc52d16b3 0x24e0d0819f052a))) (q (q (w 0xe7a14ac6bd11e9 0x255a1cdc39b04a2 0x5dc041439f8d76 0x28c13180250846) (w 0x188c2464025813a 0x1b4071813c91eb 0x15462a8893c92af 0x122249ec6390529)) (q (w 0x15cc4954b5d89da 0x23de08688f696bf 0x153a519c0471465 0x11c09c48b19162) (w 0x44c2514b6185fe 0x2d96033813c96c7 0x25442524b6781ba 0x1940064b698226)))) (q (q (q (w 0x2db62de89fa96d7 0x70c5b7c1090275 0x3cc09c4b7180be 0x11409e4b7380b2) (w 0xefc52e4b75826e 0x2dde4e081f894bb 0x325bcc63105c1 0x16625bdc0d101ba)) (q (w 0x25e24b9c59712e6 0x15943674b7d871e 0xa5c5214b7f8b66 0x2e0623684a49487) (w 0x25ca52eca5d0911 0x2e0e31a85b30aca 0x121a5c2c46d090d 0x280c34d4b87877a))) (q (q (w 0x18842b2861c9713 0x2e361df84869717 0xafc5794b8f8c46 0x1572579c2dd05c2) (w 0xefc2444b91838a 0x15aa075c0eb1727 0x156a56ec64915ba 0x136c4c14b9588be)) (q (w 0x1afc2ae4b978696 0x179c1e985969733 0x11b44644b9b8c76 0x2e7e03f88b6973b) (w 0x2e8629284530ab5 0x4d409b80730631 0x1ac629586b09747 0xb3a5d2c3bd0919))))) (q (q (q (q (w 0x19042524ba78196 0x2eae3df86489753 0x23ca5d6c26b03ed 0xf5c1fa48f38c82) (w 0x18a427d8692975f 0x2cbe5968b2e9763 0x1f0a5d9c5650b29 0x13ec5c94bb58c52)) (q (w 0x17443494bb781ca 0x246e18b891a9773 0x3740c2801d0269 0x2ef603681349777) (w 0x1e4a5dfc1c516b5 0xf442524bc18dbe 0x2f1631b84a29787 0x193a5e3c1c312f5))) (q (q (w 0x2f2e2db8bc98c6a 0x1f0a5e6c4c70901 0x106c24647c38c3e 0x2bf42454bcf8916) (w 0x2c6658c83a695fb 0xdd40d98bd1868a 0xa941d54bd38566 0xf5c2db893097ab)) (q (w 0xd144b389e497af 0x16f4327496786ea 0x2f225edc62117b3 0xf042be4bdd8b66) (w 0x193a5f0c1f517bf 0x157a5f1c6bb0c66 0x14c2514be5838e 0x19409d4be7893e)))) (q (q (q (w 0xf7e1ef84a097d3 0x6cc1d54beb8236 0x11b45f34bed86ea 0x44449a4bef8c6e) (w 0x2fc62368637126b 0x10e45f9c4730805 0xfdc49884a50942 0x167402380510c6e)) (q (w 0x2fde0e5855c97eb 0x2fe631a85b713e5 0x2fee159837705d9 0x193a5fec3150cb1) (w 0x22f45ae860d0ae6 0x1aac59a86ae8ae7 0x2d6c5ffc633166b 0x300e10289929803))) (q (q (w 0xb3a602c2b3059d 0x18b45d24c078686 0x2ade3148ab6974b 0x3844ef4c0988da) (w 0x302e23689df8c52 0xfd2606c3d91261 0x19409a4c0f87b6 0x304e2948ac09823)) (q (w 0x156a4adc4c112b5 0xee41f94c1588b2 0xef42444c1788b2 0x236a60dc0e71833) (w 0x1ef43244c1d88da 0xafc23a80c0983f 0x100a610c10701a6 0x23ca4a5c8d31296)))))) (q (q (q (q (q (w 0x4441ef4c2388da 0x252a612c52507bf 0x19408883d9182e 0x309e13785da982f) (w 0x2e92614c4e10989 0x14b42ad4c2b88e2 0x30be28f8952985b 0xfca618c3770749)) (q (w 0x7142a24c3380da 0x2f962978be4986b 0x195261bc26d0bb5 0xd1433f4c398b72) (w 0x30f63ca858e9877 0x2ca261fc47511e5 0x16dc1eb863717ea 0x310607982ec97eb))) (q (q (w 0x1eaa621c56517e9 0x3844924c4580e6 0xf4c1fb4c478c46 0x312e0dc83a69893) (w 0x1284032843907e5 0x18a44924c4d8222 0x314618789fa989f 0x128a629c36b0605)) (q (w 0x2eb42bb4c5588e6 0x2eb630286170afa 0x2fa2615c0d51855 0x43c5b04c57821e) (w 0x31660e5813696c3 0x316e30f86b70ca5 0x3176085807311ad 0x317e08983d71475)))) (q (q (q (w 0x2312630c34314d1 0xbfa631c4ed0d72 0x18c41714c65842e 0xb409c4c6781ce) (w 0x1245b44c698046 0x1502635c645008e 0xc3c4ee4c6d87fe 0x19144f54c6f8c72)) (q (w 0x18e42de8c5098e3 0xaf431782e298e7 0x31de039813a98eb 0x7da622cc450271) (w 0x18fc4e94c7984d2 0x31ee1a283a693a7 0x31f606980e30019 0x128425183e31679))) (q (q (w 0x190c17d4b3d8c82 0x18d430f865498ff 0xb424283c69903 0x104425a83fa9907) (w 0x269e32189a6990b 0x832643c02f03ed 0x32262c5858f04fa 0x1f8a52dc45514b5)) (q (w 0x1b5a645c1bb0366 0x30ba36bc0c7019a 0x552617c4e108e6 0x116420141558652) (w 0x94a647c453191b 0x1a3c345826d0642 0x2cc16b82c69923 0x13e427384028167))))) (q (q (q (q (w 0x18f42398b5085af 0x24b6084892c96a3 0x25be32e835112dd 0x1282649c34f0cf9) (w 0x13ac47c4c958226 0x97612e867e91f3 0x19fe14c84470bdd 0x1f4c1a7825d0599)) (q (w 0x9441b1425d915e 0x1d441d2434f849a 0x6ac4a24363915a 0x149c64a4c978696) (w 0x326e0d583a69933 0x2e9250cc21b1431 0x22b460f4c9d88da 0x327e30d82e2983f))) (q (q (w 0x32862e383330d25 0x2452576c56515d9 0x1a6a651c625062a 0x329e1bb8ca58e86) (w 0x27c618a863713e1 0x32a64ee860f18cd 0x32ae10c83db0b39 0x32b62bb841707f1)) (q (w 0x1952657c4170aed 0x2502658c639061a 0xc3c49e49418666 0x32ce27a868e927b) (w 0x314232bc0c30cad 0x10e42b04c518c72 0x32de1be83a6996b 0x19f250cc6431431)))) (q (q (q (w 0x157265cc65d0fae 0x41c61f4cbb8a4e 0x32f6293849e987f 0x2f40a586750c39) (w 0x10946134cbf865e 0x106e20d8c82984f 0x249247dc61f11f5 0x11b45e249258c46)) (q (w 0x316e3198c5a978b 0x25ca52cc5a514b1 0x18b45c349738c6a 0x2e2e31a8b8a970f) (w 0x320255cc6311571 0xc546544c818b6e 0x2da63228b689907 0x2be2559c6691565))) (q (q (w 0x10041464af9835e 0x29fe35c8a7e851b 0x26b254ac5ff1529 0x102433c49ad8372) (w 0x19e60d98b428813 0x150a573c25515cd 0x167a29fc53f0802 0x2a722a1c59b0c16)) (q (w 0x1adc559459b8b4e 0xfd40168b268b3f 0x283e0578a0e953b 0x2ace26484cf07f5) (w 0x1cf21afc56306bd 0x9cc18d80a915b6 0xbbc11782d1059a 0x1d2438f86df1342))))))) (q (q (q (q (q (q (w 0xb3218dc2050566 0x1b7c18d822f04ae 0xc6e10282b30e3e 0x292c1408b13045d) (w 0x2c4e2cd82050b4e 0x6456d80a90da5 0x22b4168856f05de 0x1c6438b87d30f1a)) (q (w 0x169c0ec85630566 0x441684717840a 0xc6e15986df0636 0xed432f84670bf9) (w 0x542078ad50da6 0x1e4c2b7856d14d6 0x8c411780370636 0x1b443b087a50e2e))) (q (q (w 0x169c2c784310e52 0xacc5898563040a 0x11ac2fe401583b2 0x2a442fe446b8cce) (w 0x2b3c3a58661076a 0x2a3a38bc40f0ede 0x11ac2fe86c708ca 0x96400a87170cce)) (q (w 0x1e4c2b7856d081e 0xdc11784310636 0x8142d3858f0462 0x77c16840378ac6) (w 0xc6e35c89908463 0x10c61688bc10add 0x9cc232c99f0b19 0x854120446b84ee)))) (q (q (q (w 0x1c07845fd80c6 0x2c5424546678016 0x3dc15d82ee8e2f 0x1d2e0718b648e33) (w 0x267e08380d3026d 0x39c3188b7718cd 0x144c2868876951f 0x206428588269523)) (q (w 0x17a435a4a919522 0x1f8c0db87f6959f 0x6b40d887e0836f 0xacc2a641b1836e) (w 0x153665a855c836f 0x40256ac4f50d25 0x2c4e17682eb007a 0x2c5602880550941))) (q (q (w 0x2d0e02280490941 0x283246cc8d90c91 0xbc2506c64107ae 0x244a5b2c38501fa) (w 0x100a28ac5150a32 0x1a2a5bbc45d08ae 0x90a654c92b0ba6 0x201a65ac063042a)) (q (w 0x177c4474cc19816 0x271c0d989b09987 0x83a662c37d0a26 0x9f42c286d30e2a) (w 0x22e44d480a901f2 0x212a663c8ad0a26 0x2152664c8a5189e 0xefc4534ccb8616))))) (q (q (q (q (w 0x4e41fc811312ca 0x112c42a854700e6 0x2e4c4534ccd8b46 0x1cc09c811312ca) (w 0x33342a784c71992 0x4e25c9c4af0a8e 0x216443a80730226 0x12b46638ccb1726)) (q (w 0xc0434f88970c92 0x5c11380c30a26 0x1e1c3aa89430ea2 0xdf466283a70eae) (w 0xe40c74b938366 0x1b5c0a28cc9831a 0x2e4c39b82cc9997 0x2c1c1be8513138e))) (q (q (w 0x150239bc37d0366 0x2e4e21f8b07896e 0x27ac2458ccd894a 0x44c322846d0c52) (w 0x331c417882d1056 0x20cc32484ad095e 0x151c0c38697106a 0x2e4c24548338186)) (q (w 0x20d6322846d0946 0x2e4e4368bb310dd 0x191423688350949 0x2bb241ac6291726) (w 0x218c45388610c86 0x20d25d9c4af0a8e 0x151c5d98b930226 0x212c64e8850906b)))) (q (q (q (w 0x168c41a48a5914a 0x20d62a384af114a 0x11b441a8ba51115 0x26844528bb31726) (w 0x12bc2d185a90456 0x74c2a38649095a 0x16d4576422b83b2 0x20cc1158896906b)) (q (w 0x1a7c2ee81870d2e 0x30c1be85130602 0x1d544a18751115a 0x1d4c3e982cd002e) (w 0x271c0d98737074e 0x8ae662837d0a26 0x246a39bc5c31961 0x20c443886370c3e))) (q (q (w 0x16c43af87809067 0x2ac0c648a58966 0x1bd437540ab8152 0x20ca37ac0cf028a) (w 0x1b1c0ea803b0936 0x1a7433285f50da2 0x64414180ab002e 0x144c1be869f0366)) (q (w 0x250e32384b29237 0x1b9c3b7844f010d 0x250c24d803b0d9a 0x57c2a7891b0ef6) (w 0x64414184350dea 0x1de400b85f5031a 0x1c0c44c81b30156 0x1a74332869f0a0e)))))) (q (q (q (q (q (w 0xee1be85130602 0x7740ea85b11911 0x21e3d787250bc6 0x6360f085ad0465) (w 0x15aa24dc79f0e12 0x126c2b5c1d90b5e 0x91c2f0827704fa 0x102c227805d010e)) (q (w 0x1b8c2168ae10ede 0x63a043c79f0eba 0x13540af876f086a 0x1b4c38a80870a9e) (w 0x1ed424a80fb0d9a 0x17cc283869f138e 0x1bac067869d0cca 0xdf428981b30156))) (q (q (w 0x191c3bd84b3002e 0x9dc2b5818c810f 0x2b6a0c6c2470bc2 0x178c0ee81d5114a) (w 0x1c2c3af818d0e4a 0x12cc3be87810eb6 0x10b4391840b080e 0x63c37a815f0a9e)) (q (w 0x3ec01e80350072 0xec043872d0d8e 0x1e5400b86470be6 0x1c0c45681b30156) (w 0x1a74332869f0a0e 0x20ca01cc37d0a26 0xd40c8403b83aa 0x92c13e8283031a)))) (q (q (q (w 0x51437c870d0ebe 0x1740c640879992 0x1c3c3d186e504fa 0x1b3436986cb0e4a) (w 0x102c227803b010e 0x332a01dc6470a26 0x10b401d83fb0df6 0x11f423f80cb0a9e)) (q (w 0x17cc44c80390952 0x141c34e8665002e 0x1c0c055869f0602 0x1e1c1be85130366) (w 0x1d543ab878d0e36 0x6cc1d387510ea6 0x26bc1158cc506fa 0xdf428989c70366))) (q (q (w 0xee58287de8073 0xe60d9837d0072 0x1760f086d30e1d 0x1b3439486f704e9) (w 0x1c4c10640878da6 0x18d444a40ab8e4a 0x32944d040fb8c66 0x51610485e10706)) (q (w 0x11d432281190945 0x63e0ec82d0831b 0x7c0c8c41507e5 0x8361db8bcf171a) (w 0x8ae12180210479 0x166211ec61512b9 0x92e30c860f0b76 0x9d6137826d0309))))) (q (q (q (q (w 0x4d2141c307148d 0x238a1fdc1111686 0x101e0888b151686 0x172216c11318e1) (w 0x17616682cf002e 0x10d6126825106c1 0x190410c83e30b39 0x126e13b85e288ff)) (q (w 0x1f4c26d80cb13b1 0xc1c52044b3915e 0x105c2ad44d581c6 0x241c451456b8842) (w 0x2e9a2d6c37505da 0x190c63245af8686 0xefc07284888b63 0x4ec057813c8bc7))) (q (q (w 0x1b8e10289a08beb 0x1a6c1808517142d 0x1b9e31b8b6c8dcb 0x8ca37ac5bd0cb1) (w 0x39409e46f7840a 0x15e464385768df3 0x1c0e06189228df7 0x1dca385c051143d)) (q (w 0x35409c470d8356 0x44c09d470f820e 0x3f40d98b308e2b 0x2c4006471b8a16) (w 0x344006402d805a 0x7245bd81348163 0xaf41838a8e8e47 0x1ef43a489c88e5b)))) (q (q (q (w 0x42c17c47558f92 0x14c1f2475b8616 0x126624c82f08ebb 0x1d7e319861f11c1) (w 0x1de619a83410e55 0x32123bdc8ef0749 0x293c10585df0dae 0x1a6c47f82cf0cf6)) (q (w 0x232c3e988af1342 0xe943a88753115a 0xd1432e83770566 0x1e0630382fa8daf) (w 0x1d241028ad712fd 0x1e7e3de87950f92 0x1bb615d86cb0dd9 0x12823d1c2270559))) (q (q (w 0x1e7c32447af821a 0x17fc30782de9067 0x22963aa864885bf 0x1e7c3aa87490931) (w 0x126610283770f92 0x231a470c65d0cf5 0x181430389270d4e 0x4345158b3c918f)) (q (w 0x76416648e3838a 0x250e1bb8b329237 0x276a4aeca990b1d 0x272623882c3022a) (w 0x76e0ed83b30add 0x81e10383cd14b1 0x276639282030d99 0xcf6330833d0cf5))))))))) (q (q (q (q (q (q (q (q (w 0x1c42180c8d90601 0x27aa107c20f0dd2 0xd2c45149db8c82 0x29064a383a4943f) (w 0x1b32523c5f30b19 0x8a44d04a5981fe 0xa042c64229874a 0x39409c428184f2)) (q (w 0x2c4c00286f0951f 0x1f4616187d09533 0x1b3256bc1bb17a9 0x1ae454d4adb819a) (w 0x2bb62e5867a95c3 0xbfc321863f1129 0x7641a182d4960b 0xd040ee82d49627))) (q (q (w 0x2bb61a48aec9663 0x24da599c0d30019 0x255249bc0df060e 0x87c2ce4955860e) (w 0x460088aee971b 0xb524aac2bd12a9 0x1602577c1d50682 0x16060ec82b303aa)) (q (w 0xc0a5c9c08900ad 0x132c3b74ba78c7e 0xc743db4bb389b2 0x7143fb431d85d6) (w 0x9e0138c7898cb 0x3dc0564c718afe 0x1646102859098f3 0xe9a2e9c5d303ed)))) (q (q (q (w 0xc720b2c16502c2 0x40c006431d8572 0x321e1b98728990b 0x1aaa64ec4530805) (w 0x158c2b646118c22 0x32961ca82528d57 0xc2486c5ff1219 0x17dc1664cc580f2)) (q (w 0x17412a83a4998f 0xd04394405d859a 0x331c33e4cc9866a 0x19fe33f81a4998f) (w 0x1a4c03d807d0bb1 0xe545674ccb830a 0x319440143958c76 0x43c494493f927e))) (q (q (w 0xe3c1c482529253 0x84c04880568713 0x84e52583a88123 0xe3e1a081dd0599) (w 0x1f821d4c2c30b61 0x1eea525c1cb039e 0x2b3e2dd85b10c32 0xe923adc3890eb5)) (q (w 0xe9224dc69b0936 0x285c34f4c65959a 0x42c0e28136999f 0x334e50a859899a3) (w 0x33562bd8c270061 0x92c17c82971429 0x92e10b8acf0b62 0x32ca46ec6b711b9))))) (q (q (q (q (w 0x12ac44b4acf8d7a 0x335e29684029967 0x2d4a517c35d145d 0x207266cc5b90bd2) (w 0x15e266dc00d0206 0xb724c6c57d131a 0x156266ec0df06a6 0xffc20b8561186a)) (q (w 0x30d6495868b07fa 0x337e2cf85d911f5 0x338644c84db1011 0x1a6a61cc6351871) (w 0x1d2446582ed0bee 0x15e41dc8c3699c7 0x23a635e88e8986f 0x339627184f30805))) (q (q (w 0x339e2f3863b0635 0x226a27fc4b709fd 0x100a1cfc87d073e 0x3192674c4e109e2) (w 0x10dc1f24c6586f6 0x15f2675c3f507f2 0x32676c5ff0c16 0xa1c1124cef9426)) (q (w 0x13642658912844b 0x27ee2df89fa850f 0x2652600c52f1801 0x1cf21e6c3cd0796) (w 0xaa4129473d8416 0xdb464342a98556 0x2656065880e8557 0x1602643c795006d)))) (q (q (q (w 0xddc371458183ae 0x1e2c38f8c8699e3 0x158c0ec856d0f26 0x22b418e456d8566) (w 0x1ab42228a9a863b 0x25043b444458cd2 0x256c61446ad85aa 0x99c0fb49418a46)) (q (w 0x15dc2e9857c92b7 0x1442ce45d38c4e 0x30a651e88309537 0x1b243cd81db006d) (w 0x158c3a087450f1a 0x150a643c2b303b2 0xee44874cf387a6 0x33d664386e2921f))) (q (q (w 0x1aaa67bc3770b4e 0x33e63c886ab8b4e 0x26041d38903138d 0x99c2bc4cfb86ee) (w 0x97c2bc4cfd8df6 0xdc450b425f8df6 0x329267fc69d0d32 0x1534586438d871a)) (q (w 0x18e41878652994b 0x223c67b8d0190aa 0x30d45128ca49a07 0x17bc38e4ca58396) (w 0x1a2c51c892a8bdf 0x13d4652471d8396 0x30060e28c009473 0x14b6229852d0ab1)))))) (q (q (q (q (q (w 0x29404e828b0559 0xc3c085813a8517 0x32963698cc8855b 0x34162e884fd0d15) (w 0xb32683c37b0f41 0x256453645818b02 0x93c67484530a56 0x18cc5ec8cdf120a)) (q (w 0x105c4954a6d8c3e 0x337e0e5856097b3 0xd82222c4450bdd 0x2f6434545ef8642) (w 0x342615985ae97b3 0x274a685c5e91431 0x19fe1c9810b0cfe 0x13f422d807d084d))) (q (q (w 0x270a27ec5d10772 0x1dec16a49c381ba 0x2fc261847893a7 0x1f4c4e382ce817f) (w 0xe943a887531196 0x269c05f833088f3 0x1dec16744c38582 0x167a4d3c2b306ee)) (q (w 0x18dc14a459f8c3e 0x20d632088349a1b 0x24a226ac2bd09a9 0x18845ee49298616) (w 0x17f618585fc97bb 0x32d21afc5a706bd 0x73c5ca4cb58616 0x2b3e30f8ace972b)))) (q (q (q (w 0x2f8262ec30b18b9 0x189c6824be18c5e 0x2ba612c8ae89a0b 0x31e237bc5a90ded) (w 0x18c438b4c798576 0x238e29488e28e2f 0x15b2235c20908d5 0x76401b456d8b4e)) (q (w 0x18ac1ae8916806f 0x10745af8658922f 0x13b4345860d090e 0x1af430f8a050c12) (w 0x11a62348c78940b 0x321a259c3510965 0x1af45e54c798b4e 0xc546404c878c3e))) (q (q (w 0xd7406f890c9903 0x344621b85969a1f 0x1cca67cccf90e71 0xbbc1688495187a) (w 0x76410282b318f2 0x212442d85630b4e 0x193c5f180fb106e 0x30f649e885481f7)) (q (w 0x20c4410837519e9 0x19a4600888f1086 0x168c35e8c871136 0x187c49e80fb187a) (w 0x2f8c44d40fb8d7a 0x16f44434c798c3e 0x21f407d8c7919eb 0xc3c32a40fb8952))))) (q (q (q (q (w 0x12a443e4c798c72 0x1a3c1d78bcc9a27 0x187c327860919da 0x28944a08402979b) (w 0x187c681494196b6 0x30d2512cc870d7a 0x20c25adc66b09c2 0x3ec6898843144a)) (q (w 0x340e47286e2944b 0xb3c0e983331799 0x1d043e9877705a2 0x30f41bb82b30dc6) (w 0x321c4478463110e 0x2b3c3fc4bcd8d7a 0x250268ac3330686 0x2a0c4d888110352))) (q (q (w 0x20ac1bb82b31a2a 0x1824512893d179a 0x344c35e864f0c1a 0x33d4421861f01f6) (w 0x1b2401b40fb944a 0x12542c749418f2a 0x28963a0879705e2 0x5040a183cd0b1d)) (q (w 0x6ac3a281690f36 0x28fc41083b105e2 0x1e345df848103b6 0x100c40486fd0eee) (w 0xddc2318563144a 0x211c4478887040a 0x168c31a893d187a 0x13c42638b5b0cb2)))) (q (q (q (w 0x316c30f8491186a 0x1af437a82950c12 0x1bd454a83331062 0x344c14a8d0f0d7a) (w 0x344a07dc0fb062a 0x3ec0a0c31711d2 0x150c21e85f081f7 0x86402b809107ee)) (q (w 0x1941fb409187b6 0x28ac62b8b328287 0xc1c08581c519a2 0x14f42f38a5a82d3) (w 0x3ee07d8896879b 0x106e09e841b07e5 0x4d221ec52b16b1 0x179c5a9446380ce))) (q (q (w 0x48229ec5650b66 0x4f409c81f9038a 0x183c3d582e31382 0x187c18a893d052a) (w 0x1af42488a388243 0x32c3fe42958c3e 0x265442447ab9072 0x210406588069073)) (q (w 0x20fc06588049083 0x1eac67b8842907f 0x1af45e58841127a 0x20f23d5c83f0c3e) (w 0x20e43d587f90196 0x151c07d8677052a 0x13d438e42959a26 0x1c7630f86690d7a))))))) (q (q (q (q (q (q (w 0x10d42228321072d 0x2f2c6008a6d0f57 0x19a4319871d127a 0x187c68986bd052a) (w 0x344c06184910242 0x13040be412181f6 0xddc1b189a8852b 0x226c1028a551086)) (q (w 0x2f7449e8855111e 0x2b3c1998cdf08be 0x1af427a8bdb0c12 0x32c40443639062) (w 0x48407d83631086 0x18cc5ed40fb9a26 0x48468986bd01f6 0x3ec18a86f481f7))) (q (q (w 0x225c68986bd0242 0x20c207dc8970282 0x114c61641218b52 0x3ee25580fa8283) (w 0x221a1b1c3db0019 0x1e34356471d94ee 0x24aa356c1d90fa6 0xac52e48398cd6)) (q (w 0x1b3c2e9826b0d06 0x174e1de85950c9e 0x20f627284f70805 0x20fe06c84711215) (w 0x2734420c02b0911 0x22a44624847878a 0x221a454c6290cd2 0x1cd2474c8430ed2)))) (q (q (q (w 0x242e167873586d6 0x16521dac3b50add 0x15fa2b7c5650b6a 0x28e631485d10786) (w 0x273252dc28904a5 0x8f24e6c56503da 0x8f630a861b14fa 0xcee19d834d0e51)) (q (w 0x5fa1a6c2b5059d 0x9541d640d981b2 0x27720bfc34105aa 0x2d544d44a5d8b6e) (w 0x29544084a6d97f6 0x2a0e1e1840294fb 0x29b254ac14d0805 0x33a389c7250e26))) (q (q (w 0x11e2067c6c70dd6 0x92a23ccaef1a0e 0x2954418424b8616 0x1bae0d481cf146a) (w 0xea618581050751 0xf842d0844700ad 0x2b3e1a18c0494db 0x242599c0890139)) (q (w 0x2b3c42a40918b76 0x7144104acf9012 0x104c21d840296ab 0x2afe07f8abe8827) (w 0x195e3b8865705a9 0x1b4a580c72b1601 0x30e25acc0c50192 0x2d6419d4b5b862e))))) (q (q (q (q (w 0x1dee3bd891a8677 0x122a5acc2b31235 0x3241184bbf81aa 0xb5415b87628463) (w 0x13942378486856f 0x32401b47638c52 0x1f4c364879b031e 0xde15987410e8a)) (q (w 0xe5a364c3430ff9 0x63a3a2c24d049e 0x1e4c38f86df0022 0x169c0ec856d0d56) (w 0x246a2b6c2050566 0x1e4e159856d0fb2 0x2314495841d0911 0xb523cdc6690c52))) (q (q (w 0xbc63347d99782 0xaf4183872d16ba 0x39c3cd472d81ce 0xf842d048c589da) (w 0x8ea10ec5eb043a 0x7ec3d58219055e 0x340e7812f086a 0x39406a812d0c1a)) (q (w 0x1e6c53f856101c2 0x2f64454890512b2 0x249c27686290cd2 0x384091812f0bde) (w 0x231411e879b0ac2 0x19a45ec88a9120a 0x1f0a096c4ed0c52 0x7ee27686290ae6)))) (q (q (q (w 0x5cc2f784350889 0x13b431489051152 0x8f62958ce682e7 0xeaa1f0cd030f25) (w 0x11c45b54435853a 0x23442f1848b026a 0x38427d84458bc6 0x10d61bd84348a57)) (q (w 0x100a2b9c07107f1 0x12b443e421d843a 0x246c15b87708bdf 0xa841d642b783b2) (w 0x16d41fc47ab868e 0x22a607084888f87 0x116e22d84550805 0x28d40bf829d0f41))) (q (q (w 0x210c06180330686 0x178c60d8489001a 0x14aa482cc2b077a 0x18a44108809037a) (w 0x58c0b089228a57 0xe1e1c3869e82c7 0xc4453d81090271 0x1cc42187010bc6)) (q (w 0x29ec0878138946b 0x1cc42187010bc6 0x24be113892f10aa 0x38453dc9650271) (w 0x1cc404830b0bc6 0x17041fc4bc190aa 0x29625e6c3bd00e6 0x115462440f781ee)))))) (q (q (q (q (q (w 0x300630b890e94b3 0xfd22cac5c10b29 0x1cc61583bd06c6 0x11c45df4363939a) (w 0x178c1fb83db001a 0x2ada4e6c5a300e6 0xfd421b84031802 0x18a40398bcd0ec6)) (q (w 0x1d6c0e84bbf877a 0x1fe4542881083a3 0x3945d6475b9052 0x18340b985609053) (w 0x29fc3cd88c517b2 0x13b431486690d72 0x1aac20782b682e7 0x1e340ec835f0686))) (q (q (w 0x103e23789be856f 0x221c38086ad1755 0x4844a480c301f6 0x1aae41885ef09da) (w 0xadc1d788a91011 0x81c396884306be 0x1b7c3c6879510aa 0x1f243df87bd0932)) (q (w 0x3ec443889b0c92 0x209a103c4ed0242 0x1ae410342b7888a 0x81e2f788310d56) (w 0x22a42a686eb1011 0x48407d87010806 0x17441de87631832 0x2e1c30986290d16)))) (q (q (q (w 0x1aae10385ef09da 0x14b6201852d1041 0xb3c23c83a1138d 0x1b7c4658505120a) (w 0x1f243de855b0eb2 0xcc64783430dd6 0x22a400688090c92 0xef4380889b0bc6)) (q (w 0x30640618b8708e2 0x28e44ad86928743 0xfcc1ea84030ba2 0x306c0068065191e) (w 0xef43b186290bc6 0x2e1c23886170c26 0x3ec1d0447989da 0x13b41de87630242))) (q (q (w 0x17bc10386ab0d72 0x326a103c88f1062 0x3dc5a743a18686 0xdb415587250da6) (w 0x5640618ace81ef 0x3cc039852b026a 0x1b7c4608bfb16aa 0xba432487c90e92)) (q (w 0x3f445c46ab86ee 0x28d4410451b8a36 0x1aac32487bd0a36 0x81c07d81731136) (w 0x29ea0b9c5ef09da 0xc2c494800d01aa 0xdac03985e310aa 0xe845e046ab89da))))) (q (q (q (q (w 0x19243e48759125e 0x2082356c4ed01f6 0x1aac356885518ba 0x1c742f7820702e6) (w 0x5cc2e08bbe82e7 0x1ae40964173840e 0x384474875a825b 0x2f644a489590186)) (q (w 0x19a463186b90b8e 0xada103c4ed0c52 0x24443da80c316aa 0x223442481d90566) (w 0x1f2436f8749106e 0x3545b542b78c92 0x2d5407981370276 0x146c2f1884317f6))) (q (q (w 0xba418c8207056e 0x1ef427686470c52 0x1f2436f87490eb2 0x17bc32487bf0f1a) (w 0x1dc46508570840f 0x2ed45ae8613075e 0xade3c684ed0c52 0x87c032810f14d9)) (q (w 0x100c006882b043f 0x3410f88508ae3 0xedc2b882b70806 0x183430b847108de) (w 0x13b42f18bb516ba 0x1b7c5898808843f 0xe9215bc6490f92 0xadc443437b86f6)))) (q (q (q (w 0x87c06180e11062 0x17bc32487bf040e 0x92a103c84302e6 0x4b42f7421f92ca) (w 0x248c1a087128497 0x2bac34f80c304fa 0x2d540798493026a 0x1f243a48bfb1352)) (q (w 0x1ef428d83771196 0x42404842b78c92 0x71422280d5001a 0x226c28d82b71026) (w 0x1ef403985e30496 0x13b42c186290c92 0x81c11385ef02e6 0x18342dd8caa8123))) (q (q (w 0xade5da87830c2e 0x178c125821f10a9 0x13b40b982070122 0x2a4c17240918bde) (w 0x8741ad42078d26 0x11bc1db82070f06 0x1834309861b0c2e 0x18a407388db16ba)) (q (w 0x17bc04884ed02e6 0x87607382b68123 0xd0c4d881b50fdd 0x21541bb82b31012) (w 0x4b422f889b043e 0x30c07089cd1086 0x18a42f18c29056e 0x17bc04884ed02e6)))))))) (q (q (q (q (q (q (q (w 0x4b410e8c28825b 0x2460b985ef0122 0x33a096c68519f9 0xf142bf40a98152) (w 0x11e42f7421d83ea 0x2440b985b506c6 0x63c19d891a8123 0xd0c0dc89ae82e7)) (q (w 0x6e40dd87e0843f 0xeb4477891a8497 0x81a15bc1b90686 0x184c30d8bb1083a) (w 0x3b41ae8ab10912 0x3212076c62909f6 0x25dc09e813700ce 0x23ca103c1c316e2))) (q (q (w 0x248463c433b8226 0x1b454743c58c8a 0x124e3e0864888f3 0x23ec2cf85751525) (w 0xcb61968a45138a 0x165a28dc605093d 0x14442a745718b6e 0x15d618a88428a23)) (q (w 0x26842cfc1ff13b1 0x133406746858cc2 0x33e366876f1766 0x167c36380f905e1) (w 0x57c2e687210f4a 0x1a144e8867d0822 0x1d4445680c50192 0x26bc0ea81d90742)))) (q (q (q (w 0xacc4d882b30356 0xe843a988af0356 0x1c840ea859e8d0b 0x5843a889af1302) (w 0x314159815f02ca 0xc7c2c0415f8192 0x56c10187490dbe 0x293c4e7873f0fae)) (q (w 0x197415980c502be 0x574390891282b7 0x274425a84330822 0x1f5c1b4869b149e) (w 0x1b7c14e82a11196 0x26c416789a70e66 0x1aec44d865d02b6 0x202444c887d0566))) (q (q (w 0xc5c41885750f12 0x19345f1887c82b7 0x20a4243415d8c96 0x57444d415f8912) (w 0xc3c42a815b06ee 0x20241ba868482b7 0x1e2418b88311042 0xc3c2ba8855137a)) (q (w 0x56c2a386c10d2e 0x165c02a822082bb 0x182c4cc41658b32 0x5c40a841d58bfe) (w 0x5460c980b70646 0x9bc135816f0061 0xf9c1f6800d049e 0x189c24f8be70bb2))))) (q (q (q (q (w 0x54434786910bfe 0x2f620a8c0b70326 0x11bc270866b170e 0x13845c841718c52) (w 0xd8416c81388327 0x32a4191857d02de 0xfac1f6868f17b2 0x12842ff860b07ce)) (q (w 0x11cc61781510946 0x15640c9866b07fe 0x21c4270855d0396 0x5c4432415181f6) (w 0x546270855902a2 0xc0a0b7c2970731 0x17fc3c0417180aa 0xc7e1e8849e8327))) (q (q (w 0x9a62bc82690df5 0x3218fc525063d 0x2cec0c68361965a 0xe66292845307a2) (w 0x190424f86170b41 0xc6e31e831a87db 0x146a2c0c51f02a1 0x18f465e451b8bfe)) (q (w 0x1936304894e8c97 0x128425284bd0a81 0x103e273840e897b 0x139e08f81190019) (w 0x1a1631e852715c1 0x184c32d8aa50945 0x46406046918c12 0xc02355c4750586)))) (q (q (q (w 0x3ec42546ad8a0a 0x20ec17046c7909a 0x1bae16483330696 0xe2389cb0b0ea1) (w 0x16cc2be47218686 0x1d6e1a280388e5b 0x9042fe806b0019 0xea61d4830b042e)) (q (w 0x1dbe07d809110bd 0x79c04c80e103a1 0x17f465a8c570272 0xfd4675805500a6) (w 0x17041de8363179a 0x2a8a0e8c0730616 0x236434d43638a6e 0x149c18d45fd8cba))) (q (q (w 0x1dc62798c148637 0xacc06380cd1531 0x6bc39882a68f03 0x1e0e0638ada8e63) (w 0x12840498443033d 0x1e6e2758a228127 0x162a3a6c74d079d 0x1ce23d2c58d1696)) (q (w 0x1ed615987331282 0x28523e0c4ef0911 0x16cc504859917c6 0x1572409c6350c42) (w 0x137c2ae4829882a 0x194622f86509057 0x2f4241bc10d1299 0xa4c2f8483b8566)))))) (q (q (q (q (q (w 0x2ca22cbc59d0b2e 0x2f9a424c6350b6e 0x147c5f3485f8a4a 0x23160d789389183) (w 0x26620a8c6b902a1 0x123246cc3f1195e 0x39c5bc48e981ca 0x158c140821291f7)) (q (w 0x1ef43ca87c90eb2 0x158c1408b468427 0x15842908c8c8503 0x241635d855d0a9a) (w 0x2cba030c0611665 0x331a490c5b707a6 0x275c48d4929915e 0x27ba48dc7d3115e))) (q (q (w 0x1f4c49441bb8376 0x24be2f9867c9253 0x193a0fdc1fb1291 0x1834309841d16be) (w 0x18a42458489117a 0x22f631a8a5c8c9f 0x210249cc2051395 0xef45d6402f805e)) (q (w 0x14cc62a4841974a 0x25261a289ae9283 0x2ca24a6c2a30555 0xf74505494f9536) (w 0x137c20149598c82 0x10c24adc02f09d6 0x12ec0ab49a78ac6 0x5f44f6818482af)))) (q (q (q (w 0xd2c0da83ac82fb 0x269e0ec89a6937f 0x1cb24e2c51f18a9 0x2a0a396c6210aca) (w 0xefc47449cb8a66 0x2736070880e91d3 0x16f45d286170af9 0x3843e049d7877a)) (q (w 0x2766277855a8f83 0x1c03687c307c9 0xda4219869a8f87 0x31401e88cb019e) (w 0x2c6426e8751002e 0x273c1d389491362 0xddc32e82b31302 0x281444c40cf8696))) (q (q (w 0x122c0118a7889bb 0x13bc3e08b75027a 0x6bc5ea47c18396 0x27be174897c93db) (w 0x282e1fe84010a01 0x2482511c43908c1 0x15c42cb83fd0876 0x165e3a18b648ae3)) (q (w 0x156409484370941 0x2e7a2a6c5250a9a 0x2ef2490c3ff09e6 0xa6404a4a3581ba) (w 0x28e65c4859a812b 0x260a1acc359137d 0x291626d834b06fa 0x231252ec5f71631))))) (q (q (q (q (w 0x34462c48c5854a 0x29e6029800c94db 0x28e22d0c6110b41 0x1e743a48205157a) (w 0x2c5c252459b8b36 0x11b460489eb0a66 0x1af45ed4611823a 0x2adc5c3892a9473)) (q (w 0x24ae46f86090c1a 0x11963a4879908c9 0x18041e883d71669 0x1aec2938be30a36) (w 0x4744f547998c6e 0xae42cf4a7b8c8a 0x29fe3118bca8b3f 0x1a6c3ef84650fb9))) (q (q (w 0x1f762db865888cb 0x252542c0bf197d 0x11b44744095888e 0x2d8a549c95f151f) (w 0x137c64e4a9b8c8a 0x1fec5394aa3882a 0x10dc45a86948ff7 0xddc34d48b58876)) (q (w 0x18dc0868c549563 0x2b3e2498a4e957b 0x167256dc10d178d 0xf5c2b285b50526) (w 0x16762f685f10c82 0x2f922f6c06507e5 0xff46364ae188be 0xeec03f842695d7)))) (q (q (q (w 0xeee1f18ba880ff 0x1914161811905fd 0x298e0728a6287c7 0x2fbc5e280af0019) (w 0x2cbe13e87289617 0xb6243802d0989 0x121a599c66f1669 0xa5c4c84b478c46)) (q (w 0x2d2e33486af1922 0x11b45c78b0b1249 0x2b5e1bb8ad69617 0x24825a7c2970be1) (w 0x2d560e5800901ba 0xbea5aec1111821 0x2d7e31f86b50c2a 0x986190826114b5))) (q (q (w 0x2262213cc71084d 0xdbc3684a5b8122 0xf6c5c64b6386f2 0x2d3c2cc4b658c86) (w 0x130c17082f30716 0x1b625b5c2bd0c86 0xbd615e82e105ea 0x86c50c82970605)) (q (w 0xc845b546d98c86 0x190c3dc83030882 0x93c31782bd0aca 0x2d423a84710c26) (w 0xbcc1704a198176 0x2632179c2bd0642 0x130c526835505b2 0x184c127862f0aca))))))) (q (q (q (q (q (q (w 0xb6605d847508e2 0xb641798a190b31 0x18bc2b28643016a 0x26d466987b885b3) (w 0x159415e82d90c3a 0x93c128862f0c86 0x293416d898c85e7 0xcac17982f5015e)) (q (w 0x1874197866d064a 0x1594321824f05b2 0xb9216cc62f057a 0x7c42bc826d01a6) (w 0xaf42b2821b04a6 0x2d3a10dc2d90c5e 0x2d4181861d0d52 0x110431782bd015e))) (q (q (w 0x159410d85990f72 0x9b417240af8c86 0x2d631781f10af2 0x21ca0f8c90f1619) (w 0x229c433887f0952 0x1c5c4cc83e70ab2 0x19d459c83ff097e 0x2ec30e81f10d7e)) (q (w 0x290c36c83090232 0x2bc05a82531a16 0x86c3dc85990882 0x1594321800b05b2) (w 0x2d92005c62f057a 0x2f84005800d0aca 0x1a4a005c5b50aca 0x28744d240af89ee)))) (q (q (q (w 0x3205ac2bd1382 0x20ba05dc0d701d2 0x206a06bc82d01f6 0x15da074c7eb035e) (w 0x109a0f8c62d1506 0x108c212841f0832 0x9dc20887ac8437 0x293c4e88433096a)) (q (w 0x1f5c34e869b074a 0x1f4c36f88cb0ea6 0x9b61a2865d0e66 0x9dc21984b50f59) (w 0x1d641d2869d0d36 0x10443de88cb0f92 0xd14527865d13a2 0x31ba16cc7bf115e))) (q (q (w 0xb0449942db8b6e 0x16c417c824305e7 0x16ec1d4830b00e6 0xc9615289be85eb) (w 0x7da197ca550ed5 0x85c17a43558f86 0x17dc60f897e85eb 0x126c208876c8753)) (q (w 0x12d432e8acf0cf6 0x1f243ac865d0cfa 0x1ef446587bf115e 0x17f418084330c92) (w 0x107e4e28b768833 0xd241d282590cf5 0xe960e282ac84b3 0x223a0a4c1490345))))) (q (q (q (q (w 0x18c448c41218242 0x126e2948a7a8847 0x2af20a8c52102a1 0x7244e144bf8a66) (w 0x16c6313890e8987 0xf1210ec62f0439 0x11cc46043c58226 0x71e0e386508c4f)) (q (w 0x275a0fdc6bd03f5 0x14dc45a46438c46 0x19b63228af68ca3 0xcb2057c629015d) (w 0x24490432d8d6e 0x4b6340812c8013 0x269a33ac5651025 0x18b40af46818b4e))) (q (q (w 0xd661a5835882bf 0x15c22e9c6210ba5 0x169440e45718c6a 0x169444546a9903e) (w 0x99c0c246d99126 0x5f238bc02702fa 0xd9a0becc2704ea 0x2d141f84275849a)) (q (w 0x16dc4b983d30bd6 0xfc656c822e86cf 0x322f5c5b517bd 0x16d437f476d8222) (w 0x2fda37fc6410aca 0x6d45ea47b989c6 0xc4e1898c389027 0x20a62948829144d)))) (q (q (q (w 0x20b622b85250ab5 0x194a417c51f0805 0x148c41548b5862a 0x157420a855e9057) (w 0x243e2fa800c9183 0x2ac248cc2b31361 0x1e22490c5990bba 0x10dc20149338396)) (q (w 0x127421f875c92e7 0x157c2b0813b0836 0x1bd40e7845f00e2 0x1854475441b8fba) (w 0x1bd635d8ae0887f 0x2c5a184c30913fd 0x138c262475d8ee2 0x137c5c344e38296))) (q (q (w 0x1d6411448eb88de 0xecc3da42298e92 0x3de5a680f6931b 0x28824d3c6330d81) (w 0x22024daca630c36 0x270e44e89bf895a 0x275e23784df11b5 0x286627580e704fd)) (q (w 0xdf44a3c94713d9 0x38c0698cee9487 0x181464f4a4d857a 0x29ee0888be894c7) (w 0x294a4b1c2bd12c5 0x251a541c10708ea 0x158c56e494786ea 0x172c58f4abd8b4a)))))) (q (q (q (q (q (w 0x4f256cc2a10692 0xdac4a24add81c2 0x26242fa8a7895c3 0x1c43914a798276) (w 0x15d43734af787b2 0x9ac20b8354961b 0x1cb45bf899911b2 0x23661bb8c4a86ab)) (q (w 0x2f605f80bd0c39 0x2fe1ee85251929 0x7c230ec4c7159d 0x181c34941f18baa) (w 0x1e7c56982f08d27 0x1d241bb82050b52 0x7044ec4ad38f92 0x10045994b1f8a5e))) (q (q (w 0x1d2438f83f09667 0xd4460243f183fe 0x10bc2c54b398196 0x103620689b8885f) (w 0xddc10283a908c9 0x189c42f84028753 0x18ec33786ae88cb 0x24425588608c4f)) (q (w 0x183418380b48d5f 0x1bc18c485f8c0a 0x21824dcc135026e 0x12b443c4b65895e) (w 0x61c0848cda96d7 0x11225c4c19f16f3 0xa340514097812e 0x12404b428d88ae)))) (q (q (q (w 0x1e45bc8bc6812f 0xbd46144b8d81c2 0x12a443c42f58e3a 0x2e3443088bb1723) (w 0x22ee03e8abb10da 0x53416281790fa9 0x100c129800d0ce6 0x1ec047808d0112)) (q (w 0x53645d807900fa 0x114436828d1721 0x94c201800d0236 0x5240d2814b028e) (w 0x1ec0df814d0346 0x2e34430807900fa 0x12a443641499176 0x115c02b88790236))) (q (q (w 0xa2404b80a3086e 0xe24129816f051e 0x2de44d14057871a 0xe341c4805704a2) (w 0x100c0a58b8880af 0x1e403e81bf00ae 0x52445d8b8d10c2 0x51c5c4405780f6)) (q (w 0x1e40df8057001a 0x5dc26240579176 0x11dc19583270182 0x6642018253001a) (w 0x66c047808d0112 0x1e445d814900ae 0x266a02bc07b00fa 0x2aa203dc6df0452))))) (q (q (q (q (w 0xeec006408d9406 0x30608883ba812f 0x46e31881271369 0x319a093c2bb0b3d) (w 0x2dba0a4c2bd060e 0x536642814b80ca 0x1a020b7c5311665 0x5de159818f131a)) (q (w 0x2fd20bcc65d1199 0x148c27141998c06 0x82423582848337 0x68e1c1827b0bc2) (w 0x17841048ad10509 0x21920dfc38304f6 0x8a6048820981f6 0x30fc1eb85ed0019))) (q (q (w 0xbbc13c873c84f7 0x315213cc2b3117e 0x25aa142c63d0a62 0xa2659c835109b6) (w 0x32146c4eb04fd 0xa3e4ab899f14f6 0xb163188af313f9 0xb0c61f84750e9d)) (q (w 0x29ec63b8a2b001a 0x8a444c43278226 0x15402383f28453 0xe0e24988e08657) (w 0x11261e885250891 0x115e43b84ab10d1 0x11ae40084ab0ffd 0x124e023804505f1)))) (q (q (q (w 0x21aa271c01f0019 0x191430845238ede 0x17b6357886c8b3f 0x1cb42bc83c30bb5) (w 0x18462d985650c42 0x1842339c3171459 0x12a4425461183ee 0x7c42014681909a)) (q (w 0xffc1de899883e3 0x211a0f8c56503e2 0x1bec30885db0842 0x1b0429e868103e2) (w 0x15943398bdd0c42 0x15e20f8c84f0b66 0x13bc070817d0e2e 0x50c110417d8396))) (q (q (w 0x59433a8a15168a 0x1aec2d985650c6a 0x2a140c0414397ba 0xffc210856b0a8a) (w 0x1bec61385db07fa 0x5f40a1824d069e 0x151c35d815b0396 0x1594310863503e2)) (q (w 0x19cc5168bdd0b66 0x50c164897c8287 0x50e3398c43145a 0x19cc23d8c430d8d) (w 0x1d8c201417d8286 0x15941de85b106ce 0x1af442785b30ebe 0x5f44258bdd0286)))))))))) (q (q (q (q (q (q (w 0x17c412686fa8287 0x6062d98c5082fb 0x50a0f8c5db0df5 0x1af42c041438302) (w 0x8862fb89d08303 0x1962126c5210c4d 0x16642208b4f0d4a 0x18d430181930f76)) (q (w 0x32c410b830d0b72 0x187c5ad41938b72 0x64e0c98854869f 0x2caa1b3c45d0ac1) (w 0x185c24f84a50256 0x117631a8bf507ae 0x1f020ccc19913fd 0x884167456b81c2))) (q (q (w 0x47420f855a8443 0x1894184441f8a52 0x1ffc07d88008613 0x292c0388a788b03) (w 0x295c46288090fde 0xdac52a89d28be3 0x33444bc80710186 0x226c2f88821074a)) (q (w 0x180c30386bb0ae2 0x76418789ff0fba 0xd142db8865110e 0x17c664388991086) (w 0x11644798b2d09cd 0xe642b884030c2e 0x21c41eb8a0d0f32 0xe6641885b70be2)))) (q (q (q (w 0x17c60ec87d30cad 0x181e3f782071041 0x18462f884c71235 0x50c18482db0731) (w 0x21920a1c8550326 0x21f40c9c4a9117a 0x139c04b41438286 0x16dc1eb83c4812f)) (q (w 0xc3c0a1887110aa 0xc3c42a414390aa 0xc26390881085b7 0xad419a83710ef5) (w 0xe662548860856b 0xab21e2c61711e5 0x293a156c0710386 0x2d141fb462792d2))) (q (q (w 0x28244248293008e 0x195e2b2814305d2 0xc4a339c2b31355 0x36c17243138c4a) (w 0x188c5c240db857e 0x1a064f488648ceb 0xfd42a1841307ed 0x7f446589208827)) (q (w 0x1974527873f0f9e 0x16e431a86808d5f 0x3fc00b86d28d03 0xb34167838f0556) (w 0x1b7c4d082ef0e32 0x69a07fc2b30e92 0x72c53c46fb817a 0x1abc2b884db1012))))) (q (q (q (q (w 0x226c0398603068a 0x27845ad8a2d0d76 0xc4c42182b3062e 0x11ec2dc81430c6a) (w 0x22622b8c87d0d02 0x21c21a7c571069e 0xd3c34085718952 0x1abe01e8780869f)) (q (w 0x3cc34f874317f5 0xddc24f84a50a0a 0x1d243578bfa8e2f 0x6dc01c8a4f0fae) (w 0xbaa38cc34506ee 0x1abe15982ed0d5e 0x6a40e487891275 0x79401582af027a))) (q (q (w 0x8ac120829b03a6 0x164c083800d00d6 0x3364351849f0946 0xacc31a889b16a6) (w 0x196430f86050286 0x2d6c301847f062e 0xf5c38b41e58b72 0x11f44d9422b8bba)) (q (w 0x7f41a2873f1352 0x187c11585991132 0x18d45ad86030c0a 0xc4c42182b30b72) (w 0x794340834f0286 0x7961a783131086 0x18d40b28a150cad 0x16cc2b2814305d2)))) (q (q (q (w 0xbb409382f082cb 0x50c1bb889a824f 0xabe2f386b08457 0x2082189c6251169) (w 0x2304201434f8a5e 0xdd41a78821038a 0x50c35d824d055e 0x187c5e5424d86d6)) (q (w 0x8ac126887c869f 0x9365fc88428457 0x173223fc3131085 0x1e9c123829d0ef6) (w 0x104421987270f5a 0x19ec1b4869b096a 0x12d64f98842848f 0xe8a2c9cc811085))) (q (q (w 0x16660d481cf14aa 0x1f5c3ef8247149d 0xd14159865d00f6 0x179c21b85a0848f) (w 0x28fc37a87ee8b43 0x27144048871036a 0x23042d084030f72 0x50c17486350abe)) (q (w 0x1686079887d0d76 0x149c2978a3f10e1 0xe8c22f8a548b73 0x7f42dc855f0b42) (w 0x1d4c2cc89a105da 0x2d6439987d3115a 0xd1415982e9110e 0x2264123889b0d76)))))) (q (q (q (q (w 0x160c0a1822b190e 0x226c35d8bdd10fa 0x22640a18583048e 0x20c4115887d190e) (w 0x1db459e422b83ca 0x8ae115824c8747 0x1b7c1f88abf02e5 0x5ce0ec82b30e92)) (q (w 0xd52162c2c51085 0x188431a85b713e6 0x1c45d743558aca 0xba42db819908ba) (w 0x8ac2a381e50286 0xe8c0838b3c87e3 0x185c09584a48747 0x18d45fa83d717ae))) (q (q (w 0x2b12095c14305d2 0x180c5e4445f821a 0x16dc0a182e917ea 0xf361e983cc8b33) (w 0x97a030c1c300c1 0x294145825f84ca 0x15942d9807113e6 0x16860f286350c42)) (q (w 0x16e60e1822b0732 0x2de400680d50269 0x16dc2b98071077e 0xddc12345cd8386) (w 0x16e42d085cc848f 0x9a2030c1c300c2 0x188431a89f3184e 0x794134c5b30aca)))) (q (q (q (w 0x1bf409f816a8b43 0xeb41c68753033a 0x17c051829b04c6 0x1d40e181090112) (w 0x28c2e683988147 0xd2c26b89cf1136 0x168402b88050372 0x8ac33b814300c2)) (q (w 0x1865198a5080af 0x2f40068103034d 0x1b0435186a10d4a 0x151c0a182e90ade) (w 0x2f2c1158b830aca 0x18d42d989f30c42 0x14d435281a68147 0x27dc201889b029e))) (q (w 0x1ccc5bf88cb0772 0x7dc08182cd04d6 0x28c1e9800d03a6 0xd140308b291166) (w 0x2f2c4f988430566 0x7940a182e90c6a 0x16cc2b286210cee 0x51c22b1706))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(4,68009641239055924328562821),(5,127008962437301),(8,10920940888539839766533),(10,886396201694690895436865437737),(18,66800826099900788803485832),(19,98967322140813),(22,5071206582755589413970745469608070),(23,120960574595205),(27,93997782959210404992327709),(28,572010483016966175),(29,210560637960224),(43,616563962704763808461510967383),(46,53175367061161308051770947012514693126),(48,9076843046387410665607),(52,127557107327109),(61,15975159623998408925225),(63,8707854109071897763973),(67,26125390024826175387184786943403835493996145197060),(70,115758484614792717451845673),(72,139102516093015),(73,549710363109187388973622886534),(74,131402243891334),(75,8523364151434700537988),(81,41376907172465173278614161308540444759),(84,3099179117818564100100),(85,17531416839961858464342022),(86,129660319644891343849947155),(87,9335178530960543686844),(88,86321663099012),(89,837771247731761301),(90,74357940746170613403664532),(93,99516339626118),(94,5071211541165059901782640270147739),(95,1040455223410811063),(96,127008023134343),(103,4686035974915774218269),(107,1139528367697362984),(108,66498779238544706425299091),(109,9002970478057132163219),(116,1008893187614048289),(117,120960574529669),(118,1139536064345972893),(123,6287802019076571733857219320627204),(125,16979255381),(127,130869946607432654112858150),(141,7859141737247642034309),(144,126455112474729),(147,93694038664121072536961028),(149,9187518998432538108072),(150,636377653311096785366848798888),(160,1013430876330262687),(161,16711999542),(162,4686022490505305563183),(164,117110270763172),(165,101165808476295),(166,828750303037939844),(168,140204712927451),(170,981889732597473426),(171,995397782834733202),(173,9482761497894420971616),(174,9482761497894420988060),(175,70126147137343280272277672),(177,36573843384974869593858077),(178,9372067512760629837992),(180,123707340529823),(182,1866130252360779871084523250941964),(183,9445881518899636953303),(184,74356280566225577106915463),(185,1072087509819083444718221467677),(187,31133566480215799031472148),(188,4686036004055584063548),(190,42207938365921043934369050590843404456),(191,11807303344999421444116),(192,1139547610023682263),(198,122060220588179),(199,11363649242107862130708),(200,995408230879887496),(201,1121523313157087319),(204,9187518998431128797352),(205,9224385467181551575197),(209,8620910540316525224013882622099503),(216,711654512695975969),(219,4686035998005652791334),(221,1441205211099373585),(223,1052364497245899770231578312751),(227,1013430876867125393),(232,8449617709737545490601),(234,9298271529816292950212),(237,107598235323386772274356229),(242,16711999657),(248,5111771404985539376768787257065640),(253,1139547610023633044),(259,117110337691793),(260,16980279383),(262,9002970490153370960005),(263,30829748429675369062522886),(265,113945095885372422286073888),(269,73752924623204366440267917),(270,8707894651364685815941),(271,3578947602616963858461),(272,114859316620748507757060116),(274,1035927981732978822),(276,8322490455),(277,16711999584),(280,11363649242107862032389),(286,1148557008704381135),(291,4686036000754431860777),(293,85771571437601),(294,16711999540),(300,14020966716627682312237),(302,15385147558008279416877),(303,604184865318429920885592137896),(304,12819341489),(308,9298280536465791582349),(310,11400659863431501299765),(314,138551150108828),(316,6287802010311564384735479185162244),(317,1040449725382819972),(319,120960574922900),(320,108210667240147478122979360),(321,1107986125795221654),(322,140202431144086),(323,37782363340203724858834988),(324,4612235504314862706717),(325,62870489056614781230874760),(326,123709353992340),(327,118209849499808),(328,113260906021007),(330,67405731997284298554245260),(340,102266461036689),(341,222105577119788),(342,136901479882897),(343,9445881510652964102334),(346,4685927890723740713001),(347,30528955852337957577236509),(354,64987621964039613358063668),(361,3137845),(363,121510330744989),(364,13909417057456000319541),(365,16711622710),(366,846777897163456660),(367,1112492474403037348),(371,9076653869361651949718),(377,860288146155643045),(378,1026921330421735529),(380,855785096552431766),(384,4686036011203080994878),(388,50780714166952200103067677),(393,140754200477877),(397,1148557009174143191),(398,15237452002731508555814),(399,1108009217821393103),(402,1441220602986995729),(403,118209849516192),(405,114362363994247),(406,9408979025199143248053),(407,5313207285961894207520),(413,127008023134391),(414,1711436585125765173),(415,1711436584052023325),(422,1387141674538803220),(423,140754468937959),(425,103915996954781),(426,623997043955529873245334962344),(427,139100905914525),(428,4612172457767900258321),(429,139100905971886),(431,13134545706772720951337),(432,1044949476047995014),(433,140202699579596),(434,138551150149788),(435,9445746396615486472337),(436,1720444885033271351),(445,1441221703773847599),(449,4686036011203349512252),(451,14093884489946221633567),(452,105015642783903),(453,140200551833772),(455,1387164214124494893),(458,9408965504507206557855),(461,139650796011678),(462,1144019321397559454),(463,1121530459982905440),(464,1441185969176043549),(465,127008492937348),(466,1121520014555603080),(468,38387859380283454536474665),(474,7221340035481249591025552033349636),(477,1040449725516660871),(482,127008828481686),(486,1148544912465322129),(495,122060220784775),(496,42540427933790799723709891247849513001),(497,968375087236694163),(502,8781690632659889864870),(504,136904701567172),(509,999917325514866823),(515,122060220252295),(516,37783433336941040001228877),(518,1711436586065436741),(519,1148538315798208669),(521,8560329701575210877064),(524,38388007003775640046911548),(525,1153058408905506961),(527,609134509523296185109586370705),(529,959370087072440467),(531,40546241087151246336802813209816236200),(533,13208337187768711651407),(534,122060220833975),(535,108202919607636519910367311),(536,257522057164172478927826354196),(538,1441221702901375008),(542,1153061707440578720),(543,9408969982265693298838),(546,9003002016997009776788),(548,8781663607213365256334),(555,1144031967324389497),(557,14631444625),(558,5050894465311225544475912407679120),(559,118211393142943),(561,720658413684662405),(562,9076811512392852275335),(564,15827698258648691277843),(565,963886878959804444),(572,117110337618053),(575,140754200477748),(580,120960574849172),(583,1130537661654278292),(585,855785096552194183),(588,113945944440104513876451369),(589,1013428127954034847),(592,122060220711062),(595,140202162249863),(601,1878069769794920477),(602,136905708339252),(606,628947897159989211547749826710),(607,136903896260767),(609,990895282651799685),(618,125906363785349),(622,1121520016569073788),(625,81923415285894),(627,118209782145156),(638,1139536613564719249),(639,8265145769249046364316),(643,1720444883154198590),(648,106389051208812818512216095),(650,38386900045993434027507756),(653,134705074331846),(657,1139533865389334624),(661,139102515347484),(662,9445746396616359247902),(670,1148554809681158351),(671,1144037465621446814),(673,1071984270166769830),(678,9445746396616157946041),(680,76473782561664169179316385),(693,1099002018432221341),(694,3984960646211910934569),(696,14362091605),(697,127557309071505),(698,16711622708),(701,1062977070777794724),(704,1139528367697264668),(712,108202919607636518030991401),(713,139104932913204),(714,1031448573777354916),(715,14130777965446639697951),(716,1153058409308414120),(717,38387453520386983515840553),(718,1144045712361316558),(719,1139528917520408735),(726,2213857014314522877974),(727,1387155418031472669),(728,1139538264443338957),(745,5132066198220934963634023593050280),(753,14765695109),(757,9003051565393433100421),(758,1139536064412590180),(759,15033376855),(760,1032508491542867359161358131241),(762,101165808377992),(766,4686036011203483729982),(771,117110336634896),(776,1032506372676056076587421311017),(782,8154032906459895627836),(787,1391682112235208764),(801,1121522215592165524),(805,1148541614467727558),(806,138003139313814),(807,9445872513348978516116),(808,1153061706769506511),(811,628948804407832819670558752936),(812,140754200363192),(819,954862087519248519),(822,7932955736241568268447),(825,1387177408398270484),(826,1121517267924459716),(828,572017632325533727),(831,77078245408419437031456927),(834,1148557008301646014),(840,14094442994028134785086),(841,9335178530961013309619),(842,1148536116574019782),(852,8486529181490973843486),(853,968374535534575763),(854,8227819882754733834302),(855,767548819398283230912360726549),(857,14093884498192089202719),(867,1139528367697477686),(868,819740898182479925),(869,216055242866692),(870,218254266122244),(871,9187541525778134745284),(872,213858904293420),(873,222652312633348),(874,3318039),(875,38388006922700398239588400),(876,9298194966416557285481),(877,15385147558008749203476),(878,3514653),(879,3547445),(880,1860020734655873062),(881,11437445230550093045801),(882,63473212974271282552515530188510298143),(883,136904567349432),(884,216057927548972),(885,73751264213560902250299453),(886,25993934493262710520725508),(887,3252503),(889,1153060608666992819),(891,89464975227449398050234376),(892,959367886438203525),(893,22838706407107922672520683045766606284849274863758),(895,127008962699430),(896,9999908916),(897,5497674726698989838389),(898,3514655),(899,3547423),(901,101166278246535),(902,4686017987454964064285),(903,968391030222250120),(905,1445725307562344510),(906,968375087236645000),(908,2576175533993429202830646627966997),(909,4685909891718528237599),(910,126459139006569),(911,3547433),(912,572010482547023901),(913,707147614601150598),(914,217707194990636),(916,222105241501740),(917,224854020571180),(920,119685464129957286631448607),(922,9076626847211916353587),(923,136905573720233),(927,38388006873147058443141158),(930,105015575683230),(932,3547447),(933,828761847977091205),(934,3320801285721727492102),(938,13909417040410885677094),(940,3547457),(941,572025878662783007),(942,68010268689594547740868765),(943,140204713124072),(944,3318085),(947,3318087),(948,881506399244266231986032812052),(949,544992733543399456),(952,1013431975707672733),(953,4686017987454964072479),(955,3416405),(956,224854221955118),(959,117111210000518),(961,1787975784867209222),(963,3514721),(964,138548934582325),(966,3416421),(967,127008492937429),(968,3481957),(969,51180470761051022679028470000407453737),(970,3383655),(973,1153045213960839328),(975,113945944440104512735600681),(976,762589200042650530363560067078),(977,97318457409577),(978,886463599641382996314285588558),(981,1441176622521909277),(983,122060220711071),(984,15385071003414905503780),(986,93393320049403090404974596),(987,1860053722890649650),(993,69218899316263053487014021),(997,4686035992508094652447),(998,1148541615004664012),(1000,63475357754257671850197139),(1001,3416373),(1004,1607818055877165076),(1005,140202833862860),(1021,445705566861932880662093881373),(1033,1441185968370720785),(1044,9445746393866707402911),(1045,9445746396066267529375),(1046,8302025743298712567953),(1047,1013432526134952140),(1049,38387859353261304801845289),(1050,130857387729111),(1051,123709488152735),(1052,77380587606841232384024780),(1053,4611965271844411670550),(1054,139103053717710),(1055,139102516387987),(1056,70126147105799939059515524),(1058,9482747975546707083364),(1060,75264155684695099590377606),(1071,950360138837049492),(1105,1441184869798633501),(1106,38387859353256356462649382),(1107,123159665344633),(1108,120960574849181),(1109,1196169),(1110,3383607),(1111,3416445),(1112,14056855885013754445856),(1115,544759509646406076895413289100),(1116,1860056471401062422),(1119,1396149973036736534),(1120,1153045214564819104),(1121,1148557009912430812),(1123,77682892853217634901483670),(1124,140202162667679),(1125,3383679),(1127,4686035995259021262879),(1128,10671546500),(1129,123709488226454),(1130,117112082702469),(1131,1013411081899655304),(1132,11806488217657130016797),(1133,120960574963893),(1134,9408979025203170083004),(1135,1153058410315186389),(1137,1040455223410622623),(1138,2548021),(1139,9408668240539762811030),(1140,134154714497157),(1141,125909182669013),(1142,9003074083391570215081),(1143,2629941),(1144,15348127970173423058976),(1145,127008023134358),(1146,1121513419298078868),(1147,1108009217821393055),(1148,1099002018432434381),(1149,959370087072440498),(1150,122060220317831),(1151,1720444884831944759),(1152,1148541614467235975),(1153,3137857),(1154,1148554809278431392),(1155,2629943),(1156,7010478906672380297358),(1157,6247591280041382783849506246402068),(1158,1112492474403037332),(1159,828750301494296708),(1160,1387138925356941332),(1161,3320765255823988736044),(1162,1153058410180829368),(1163,1139511872942481555),(1164,2287666511357753425940),(1165,126035128835757662777286697),(1166,118210855846020),(1167,9076626847213796114495),(1169,4464580473187998277652),(1170,1121517267924459668),(1171,9408695262688423854230),(1172,15385147558008749203492),(1173,77380587629368027419214037),(1174,716158662347915399),(1175,1711436584522055740),(1176,127557107761288),(1177,1135030811960516661),(1178,135254360342663),(1179,139100503318685),(1180,11437445226701668032534),(1181,2213848007116409045024),(1182,139104932864183),(1183,88517128732700),(1184,1108005919286091926),(1185,314468205850073573737623715848),(1186,544992733677715488),(1187,4464580470438279503889),(1188,4611965270744698748960),(1189,1013428127349784711),(1190,1819488887765344273),(1191,609136625549358428175966994583),(1192,950360688727212182),(1193,9335052421375286984858),(1194,1148518522441482390),(1195,101167217770629),(1196,1040455223410835663),(1197,1013427027972497541),(1198,59485062437019034444343754795411193860),(1199,14429642884),(1200,83021986971678),(1201,7932928714644005372054),(1202,12282159236),(1203,4611933745546501816351),(1206,37783433282875301464145940),(1207,14020097521897922011165),(1208,117111746961556),(1209,119860794851527),(1210,117107988676740),(1211,14295408774),(1213,87970997764241),(1215,1396185707164614694),(1216,4685743240939793858592),(1217,4686035995257343541280),(1218,101164196749333),(1219,14227873879),(1220,101165808459909),(1221,31434358922440823179313160),(1223,37783433282875301464260644),(1224,9445881522749001547998),(1225,38387896201690914952200230),(1226,9371648620261259255829),(1227,141304358969468),(1228,76171329691790631067287748),(1229,1387141674270367780),(1230,13134635782615975370788),(1231,968375087102427283),(1232,1396149973036736550),(1234,628947897897719350262158770324),(1235,1157563659411448032),(1236,1396185707164639270),(1238,563017030140674077),(1239,2287666510258040504352),(1240,2287666510258040471572),(1243,4612235516959716245536),(1244,74960116241685743033024657),(1245,9002857885867559002276),(1246,141303955308668),(1247,1135030259722166359),(1248,9002839869819446468756),(1249,1135043460572610647),(1250,1108009218089869462),(1251,1720444882952634419),(1252,959367336615452819),(1253,69219231389185426411004063),(1254,1144031413340717084),(1255,4686035995257209282592),(1256,1711436586065690677),(1258,2287666511357753475104),(1259,123709756711093),(1260,8302034749398522790045),(1261,1040453574143418518),(1262,1121531562716471480),(1263,139102516822173),(1265,101165137297441),(1266,1396146124611698719),(1267,1720444885033213983),(1269,1108007568553975958),(1270,1441185968370737169),(1271,136901614297140),(1272,136904768676021),(1273,136905708339381),(1274,623995531322313148935049543828),(1275,14093884498192760496183),(1276,31132127499066211769253910),(1277,1121531562514907305),(1278,1098996520874180756),(1279,136905574113464),(1280,11437553330685045284895),(1282,1139547610023633080),(1283,139650795937950),(1284,1121523316177813670),(1285,1135030266232430748),(1286,127008694296791),(1287,1108003719121903763),(1288,118210789040275),(1289,9076694401758298259591),(1291,38387490413869084560539692),(1292,123709353992373),(1293,117112082825397),(1294,9408668240540568223894),(1295,1441220603926536221),(1296,9002839869819446362245),(1297,1008928926104912016),(1298,1029997548557217048855180664870),(1299,9445746393866908729503),(1300,9445746396066401747101),(1301,101165808402565),(1303,1139511872942538909),(1304,105014636109975),(1305,9076843046387410083975),(1306,87971467542661),(1307,118211795779765),(1308,1139547611433050337),(1309,1148541614467629206),(1310,125352446599209),(1311,100066162040855),(1312,544992733677715504),(1313,4686017987454494302225),(1314,4686035991407039340573),(1315,13208422760010325221414),(1316,4685968442362444513312),(1318,9076694401758298284181),(1319,1711437685778513980),(1321,1148541614467727510),(1322,9664077865),(1323,4686035992510107738141),(1324,1044962121035686024),(1325,117106310848599),(1326,4538178298298486751254),(1327,6494006103054195196039),(1328,9445881518900173586611),(1329,950360688592978068),(1330,1720444885033402430),(1331,1135007172124975158),(1332,4686017987455769378847),(1333,59152755433121046056936124568792580132),(1334,1013411081765437587),(1335,1396163716932083743),(1336,1396215945881886751),(1337,4464580473187998097437),(1338,100615448576132),(1339,126451958227045),(1341,118209849327751),(1342,756691608480915486),(1343,140754200355029),(1344,26296424243129542303277076),(1345,140202833797267),(1347,11843278096073809510436),(1348,1720444882952609847),(1349,7047444454062500708488),(1350,9002857885867424759941),(1351,134154848739461),(1352,1144031963700273247),(1353,134154848739479),(1354,75566055071188231870718099),(1355,1153058408234655928),(1356,6287759921559154487902266057605124),(1357,122060220809399),(1358,8560316187477793742984),(1359,968373436358566035),(1360,130307430523052),(1361,123709890928849),(1362,1720497661725851710),(1363,9408947481311798935711),(1364,108202698242201285109932073),(1365,14093884489946423025695),(1366,936862535100989575),(1367,9003002017000365400221),(1368,1720444884832075831),(1369,1837521980522930254),(1370,140202162667727),(1371,139102516822221),(1372,990909030104211589),(1373,122609976574111),(1374,544994935452770372),(1376,122060220391559),(1377,1108003719927292039),(1379,208915598639163),(1380,9408965508355497582782),(1381,990910129817165981),(1382,1720444884831576111),(1383,4686036011203080978492),(1385,933473892936837314568285249577),(1386,76473782561670216627486877),(1387,11806488217656794357777),(1388,4612140932570307436576),(1389,118208171507857),(1390,959367886438375560),(1391,9298163434072474353694),(1392,860254056261058592),(1393,1396220891536703526),(1394,13134568226422474448964),(1395,114861087508177387602190381),(1396,4575283464424686755886),(1397,1144037465621373086),(1398,1711436586065633325),(1399,1387137825308483604),(1400,1441221708136013856),(1402,1441220604194979871),(1403,968383331828940945),(1404,175925014814737),(1405,1720444884026376251),(1406,623995532539951397781544075412),(1407,4021840617514677665836),(1408,4095636594410358423596),(1409,118211594346631),(1410,55617340012335922936791142),(1411,9371954918371362455710),(1412,9150553435095270621214),(1413,1121518367771648213),(1414,136904567349300),(1415,1044962121573073032),(1416,2941239),(1417,11363649242107258052628),(1418,122060220457095),(1419,119861197504711),(1420,2287666511357552099350),(1421,118211795656837),(1422,8560298169780749336712),(1423,9408852904619977990301),(1424,127008492937366),(1425,1108003719927685279),(1426,1044948926292172936),(1427,8560316187477793636484),(1428,609136625549358428175966994566),(1430,127557309087877),(1431,1819515276245696551),(1432,1387164214124453908),(1433,9445881518899636977883),(1434,77380661420849021262217422),(1435,936857587298787463),(1437,122060220588167),(1439,66498484090639526938181777),(1440,76776087826073665729724600),(1441,122060220211335),(1443,1121517267790217412),(1444,1396146124410314774),(1445,77380661434359821083853020),(1446,1396172513025081391),(1447,139654017433791),(1448,140202431144134),(1450,1013422626704695429),(1451,106389051217826614702506001),(1452,11363649245956488470569),(1454,118208238616711),(1455,77077802650515278864507046),(1456,9076626847213796098183),(1457,213859239821343),(1458,1026937271394009185),(1459,828750302903672965),(1460,968382783885336742),(1461,1026943868463775831),(1462,136905708314808),(1464,101165741252743),(1465,101165002055689),(1466,101165808386183),(1467,123709689569425),(1469,10537312390),(1470,1121496924476006559),(1472,1108003720128938134),(1473,1121527164602982497),(1475,125908847075538),(1477,9224493560170953719986),(1479,1121517267790217349),(1481,59847953106111429574983815),(1482,123709958094993),(1483,4686035991409052614685),(1484,76776087821558519753834656),(1485,1148545463832297679),(1486,140202162692255),(1488,1013430876867518624),(1489,9150404814658904178836),(1490,125908377288852),(1491,9408695262138332397718),(1499,139102516387973),(1500,76473782561666368001384636),(1501,8117414157133615906949),(1503,1139538264443232425),(1505,1108003719927685270),(1507,87421241950353),(1509,140754200461543),(1510,125908377272489),(1511,1098995421161300116),(1513,4612122897831369629718),(1517,140754200477925),(1518,140754200355045),(1521,1148554810553598177),(1523,1108007568553951367),(1525,999917328669073543),(1526,1441205210763886623),(1528,136903627808903),(1529,118211661643980),(1530,9187519004480523124904),(1533,1396185707164639254),(1534,140754200363189),(1535,77380661420850670529659086),(1537,314473646016437487651898409001),(1538,1387141674270367764),(1539,1387137825643929620),(1540,139102651064525),(1541,139102651064477),(1542,1044953324808372359),(1543,1044962120297414791),(1545,123709487833223),(1547,125909182636167),(1548,125908847075476),(1550,120960709206197),(1552,118209647952019),(1553,127008023158934),(1554,123709488226439),(1557,15369674899),(1559,1139534415481462938),(1560,1441221703773904944),(1561,114362498449541),(1563,623995532835148849702751412388),(1565,1711436585126035509),(1567,15503909011),(1568,1396198901773951026),(1569,9187519006129790566568),(1570,73752887540551840397705364),(1571,1121517267924459677),(1572,1044962121103302792),(1573,1441205211233746973),(1574,968387732627292295),(1575,1139531666433941652),(1577,9076622340864584368191),(1578,1108007568822427798),(1579,101167351988359),(1580,1013411081765437588),(1581,140204713124024),(1583,1148544913673740471),(1584,38387859353233814460817437),(1586,14094753694022032130095),(1588,108314244595845),(1589,968375087236456583),(1593,16711983287),(1594,8449437548707872800916),(1597,1441220604396478496),(1598,12147925126),(1599,8523251547150365376678),(1601,1121523864859746468),(1604,7261830578286269596025549368918022),(1605,86871083065377),(1607,15101280465),(1609,14020088513049064284205),(1610,122060220711095),(1611,4612231011161065381917),(1612,1148541614467629239),(1615,9002961468658854166676),(1617,140754200223925),(1618,2250741493062791380996),(1619,1400689311288770615),(1622,73753035317191154129731720),(1625,16643711061),(1627,1441221703773716511),(1628,1945624866401779772),(1629,9445881507354093740192),(1632,9335088447423123341340),(1633,126452360929359),(1634,59243416400319521383055493),(1636,222105442885678),(1637,42041906573282533458586650241534165137),(1638,5152341173534926836467689682354326),(1639,7748194936498224836865985079623724),(1640,1013411083510341780),(1642,623991905946860888497117528197),(1643,1013432526336262303),(1646,828761848916770973),(1648,138548934844501),(1649,130881457555906122228359190),(1650,123709890871453),(1652,139103322218702),(1653,8560325195776425787526),(1654,1112516666678870180),(1655,74356280539203979342659716),(1656,11437553339481138307113),(1657,1071984270166843558),(1659,38387195256953955764576297),(1660,11400574282943886073892),(1661,4685896366076239069216),(1663,945824577910272770929064509484),(1664,140754200461366),(1665,11400551742402673942569),(1666,9445872513899338244253),(1668,1387155418165714973),(1670,1139547610023649464),(1672,74357719601440902302277839),(1673,15033098325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752736,get4 s2752736 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752736 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ca41e983c10f85 0x15942d980a3000e 0x7940a182e90c6a 0x1bea02bc057110e) (w 0x1a8c35086a5009a 0x1b045048849129e 0x2f2c4f983bd07ce 0x16cc5c1843b06aa)) (q (w 0x15c44386210aca 0x7940a182e90c6a 0x13633b822b0a8e 0x282458e81c914bd) (w 0x159431a8a3307b6 0x29bc53e40578b66 0x28e3ac8749075a 0x26bc0a7c3751041))) (q (q (w 0x30ec2e3857903a6 0x131c64580a30fae 0xf9c1f48a95013e 0x15c424800d012a) (w 0xee41e081f104be 0x1a84159834506aa 0x574421853d0d46 0x27fc13489f30d82)) (q (w 0x50c17486351796 0x188433b854703ca 0x8ac5c185b30aca 0x3f441d824c80af) (w 0x15c40e83750366 0x21c41158143009a 0xacc0ec8948809b 0x21c40c9822a80af)))) (q (q (q (w 0x27e4ce89d0812b 0x17cc11687610769 0x1eac155800f0b92 0x30ec33e81b9056e) (w 0x202417682ef001a 0x3cc0848103098e 0xf345e3844505ae 0x1ccc45681d90566)) (q (w 0x1b7c3eb87390f22 0x1d4c0dd87ef0386 0x21941a28b590fa6 0xa6c03a809a8147) (w 0x6e426b82b702da 0x3844bb88090112 0x188c05180c30262 0x226c0ec82b310ca))) (q (q (w 0x21c439988cb13ee 0x1d4c0dd87ef0386 0x50c0268b590fa6 0xd1411581e51062) (w 0x12a404a83151086 0x2f4a026c8710456 0x9341748821147e 0x50c1158871009a)) (q (w 0x50c1748c43009b 0x2a9c360407583ca 0x2fd41eb85990c2e 0x7940a182e90c6a) (w 0x13433b822b0a8e 0x210c18a81988113 0x2260448820812b 0x50c17483c517e9))))) (q (q (q (q (w 0x221c02b80948147 0xdd40d9883100ea 0x50c0f282e90112 0xd3a026c04d0456) (w 0x226202bc88b108a 0x16cc02680758ebe 0x15e34b804d00ae 0x5f2044cad70fcd)) (q (w 0x1594310863513e6 0x16c436040958b66 0x2f7432b84410806 0x151c0f285651706) (w 0x15c44385b70456 0xef42e989988213 0x29220b5c62107fe 0x24245e38a550496))) (q (q (w 0x2e405985050a7e 0x151c5c58953058e 0x27fc2ee889b06ee 0x19ac05e8b4f01ae) (w 0x254341814305d2 0x9443108bcb0802 0x5ac44c81650532 0x4242b285b313e6)) (q (w 0x79402b804d0c6a 0x2ce11588871706 0x9c0c1821f0b01 0x342f5802b03a6) (w 0x2f434180b308ee 0x22643358095025a 0xf6c42182b302d6 0x18d45e5865713e6)))) (q (q (q (w 0xddc02681e505d2 0x100402b889b0286 0x16cc2b286210212 0x310c11588871706) (w 0x7940a182e9110e 0xae35b8b4a804f 0x332a02bc4fb1001 0x295419986130392)) (q (w 0xe427d89df01c2 0x87c29588090e36 0x794115883103b2 0x226c1bb86230ace) (w 0x50c1598a7f0d6e 0x18d42db89f31086 0x2a4c0514095804e 0x188c0f2809510e2))) (q (q (w 0x226204ac04d1132 0x23945fd404d809a 0x4d419980f3059a 0xacc0e480711996) (w 0x21c2059c4e90cd6 0x151c22e80b98412 0x18d432a80950456 0x187c0f2814305d2)) (q (w 0x100a05ec04d0b6e 0x159c05980b90256 0x1d7c44d8027012a 0x195405e807114b2) (w 0x16dc31a804d0c3e 0x1c8a059c1e50286 0x1c40928a9d07b6 0x127c27482948173)))))) (q (q (q (q (q (w 0x185c59384030052 0x2fd41eb812b07e2 0x2e405981d901ae 0x25401385670392) (w 0x195405e807114b2 0xba431a804d0c3e 0x2ce2db81e50286 0x1fe4051810d0611)) (q (w 0x79404a822b01ae 0x1342db875f1136 0x87c40440958166 0xddc059809503b2) (w 0x16dc115875f1136 0x9c0a182b3009a 0x2cb2013c04d0b26 0x144209404d991e))) (q (q (w 0xbc64f4051808a 0xd9a04acab901de 0xcd410740a3839a 0x19746538bfa8167) (w 0x1e443eb809e8173 0xd1416687390dbe 0x2f61ba883a813f 0x1aec482843d19c9)) (q (w 0x293c0b082ce81af 0x4261a582b3019e 0x4ae40e852910d9 0x15642af81cb0a05) (w 0x128a096c40107fa 0x26c20a1c475022e 0x21020b0c2b306ee 0x22ac4f98ceb000e)))) (q (q (q (w 0x16f401388f50c1a 0x28a0b2cc2b077a 0xefc67540a389e6 0x5b631e8b3282d7) (w 0x1394314802d0915 0x11b418f402d8cd6 0xffc41c417d8c6e 0x18cc2908b328307)) (q (w 0x149c59a4193804e 0x6663028601156a 0x6761d981df0861 0x26420c1c4e50305) (w 0x18f429b86950882 0x73620a85e2834f 0x25c20f2c0f3117d 0xb5c2f141f181c2))) (q (q (w 0x83e54688428413 0x8ae30086130919 0x1282116c3d108bd 0xf446264117822e) (w 0x946506804c849b 0x320afc3bd02bd 0x11b45e7820d141e 0x121c0228190841b)) (q (w 0x100c5c083b7041a 0x2d442368ab50c7a 0x64646d8842808b 0xddc3e48ce30f79) (w 0x97e35d8312841b 0x118a06fc0df1085 0xafc42142638386 0xa561878b6084d3))))) (q (q (q (q (w 0x342018c8f00fd 0x234c480828519ca 0x7be0f7884280ff 0x210a0f1c1e31085) (w 0xb9c421429985c6 0xafe17088428557 0x210a073c0e71085 0xb7442142c785ca)) (q (w 0x3c616480f085bb 0x210a069c0d31085 0x3bc42140e381c6 0xb86312884281df) (w 0x210a171c62b1085 0x18bc42142e58c62 0xc26188884285cf 0x210a0f4c1e91085))) (q (q (w 0xc1c4214305860a 0xaf615e8842860f 0x210a0f5c1eb1085 0xb2418c41f583ea) (w 0x7de16481f68623 0x210a189c2c906c9 0x26ec421431586ba 0xd3e1a988428633)) (q (w 0x210a1a9ca1b1085 0x27044214355946e 0xd964fa884286bb 0x210a1adc35b1085) (w 0x28844214367934a 0xe6654f8842871b 0x210a1d9c8d51085 0x2b2c42143b592ae)))) (q (q (q (w 0xf466108842878b 0x210a1e9cca31085 0x2c6c42143e7988a 0xffe63a884287e3) (w 0x210a200cc1d1085 0x267c42144139906 0x10f63a588428863 0x210a220c2c90ccd)) (q (w 0xa0c42142df85be 0x117626a88428507 0x210a22fc9371085 0x2434421446392aa) (w 0x135666e884288ef 0x210a274ca2f1085 0x245c421416982d2 0x14d65fe88428a43))) (q (q (w 0x210a10ec21d1085 0xcb4421453d8dd6 0x3b60768842865b 0x210a29fc2c91745) (w 0x23ec421456793e2 0x108e21188428adf 0x86a05ac0b51085 0xb24213421b8592)) (q (w 0x2ee05d8842884f 0x1fea005c00b1085 0x275c42145798592 0x164e4b188428b03) (w 0x210a2ccca631085 0x52442145a1949a 0xa3e14788428293 0x210a2d9cc7d1085))))))) (q (q (q (q (q (q (w 0xb244dc45b790be 0x36e06d88428b73 0x210a08dc11b1085 0x25442145cd9432) (w 0x174e5578842812b 0x210a0afc2c902bd 0x3f405e425f84be 0xdfc1c08728817b)) (q (w 0x1436986f10202 0xb2606e8cc4800b 0xbfc38582370445 0x12ec0a942378276) (w 0x323c506816c82a7 0x9ea0b6c5270abe 0x1eba13dc3d71866 0x28c435a437f8a76))) (q (q (w 0x2e6c2f385bb07da 0x127c30b86130942 0x25ba1c0c3d70c82 0x2ad21f6c4d71162) (w 0xc1c15545eb88da 0x1f4c45782208557 0x26dc2b489488443 0xd1432e83770566)) (q (w 0x83610686488c07 0x18961ec8b371701 0x17fc31285e312e9 0x11641db828d11f2) (w 0x4444a5462588da 0x18942f180d5001a 0x11943bf84888c57 0x11b4315848b0bfe)))) (q (q (q (w 0x2dc26244658c4a 0x1194201851f18aa 0x122c2ff8601063e 0x2de23686250c56) (w 0x1efa232c7891245 0x1b92262c6490db6 0x1b2c3be46258cba 0x100c08388d28c57)) (q (w 0x18be05b84eb09be 0x138e1f98b4309c5 0x18c623683bd174a 0x226a242c48509c5) (w 0x225c38e8855041a 0x11242ee86310bd6 0x12341df800d0096 0x3cc28d8645090a))) (q (q (w 0x234c2928959063e 0x100c6478b1702fa 0x2dc27584df08da 0x13c458b404b8c5e) (w 0x17e455440b789c2 0x1d240bec79505d6 0x2262106c7c90f7a 0x167441a444981f6)) (q (w 0x2a6c08985b6890b 0x17fc307829889bf 0x4b6229812c89c3 0x202a106c2050419) (w 0x3e4177445388d6 0x187c46e42038406 0xacc1a18b1885df 0xd0c02b887488d7))))) (q (q (q (q (w 0x8140db4057868a 0x228c48389e489c7 0x1c6431382ce89e3 0x149626882b3068a) (w 0x27521f6c1ad07d9 0xdb400a4627868a 0x18c634485da8c5f 0x4f231ac269057d)) (q (w 0xaec080465781be 0x8344bf82f1007e 0x2c0437782050b52 0xddc3e487490e4a) (w 0x199e0708ba4841b 0x7cc2bf826f0061 0x74c49488988063 0x18b404885db0afe))) (q (q (w 0x7ce43886490f7e 0xd143c484ef1101 0x15c04884ad04df 0x168c44b84c703e6) (w 0x185c0188c1907fa 0xf544bb800d0c5a 0xef41f983f90b7a 0x15e2368c2b1156)) (q (w 0x7d410e8631058d 0x3460c803100ae 0x18b41fe83d512ee 0x22ac1f986170c36) (w 0x21c2018c3bd1856 0x173402bc8970bde 0xc423784030b7a 0x22ac1de83f908da)))) (q (q (q (w 0x270c43a41f39856 0xdac1d387531252 0x74c3c483110606 0x4d409c857f0352) (w 0x13e427b84eb0842 0x186c30684c70906 0xf94029832b0b7a 0xfcc1fc85b508da)) (q (w 0x18b40f988ab077a 0x30ac23780310806 0x22020facbcd0c2e 0x19240d887bf0442) (w 0x230444b8789128a 0xe2c14585450d7e 0xc0c097836b0712 0x30c1f280531426))) (q (q (w 0x225c49188548363 0x174406187890362 0x109c45485c70baa 0x7cc10d81f51832) (w 0xc420183e50656 0xfcc2d185bd0b6a 0xef43168bcd07f2 0x11bc30b861b0c1a)) (q (w 0xc661588ab08da 0x225a0d8c4150a01 0x6c40af81f38b7a 0x7d62378031191e) (w 0x23b40f384170bb5 0x185c1de862d0b2a 0x59444b421b8062 0x86c23681f501c2)))))) (q (q (q (q (q (w 0x86e4df887483eb 0x1d6441883450375 0x1fa210ec6490f92 0x86c43e821d095a) (w 0x100c22a89990b46 0x185c1de862d082a 0x11bc0188c8f08da 0x135c36d421d83ea)) (q (w 0x1efc404822186a2 0x168c10d887d0c92 0x30640af88a90186 0x323c23683bd043a) (w 0x57e0fa846f0062 0x23b41fa841712e5 0x185c1de862d0b82 0xc461588ab08de))) (q (q (w 0xfd42d8897283eb 0x244438421b8c2e 0x16f42368897043b 0x22ac1de815f0436) (w 0x7d4615846f0062 0x39c0b2805682bf 0xc464781f502be 0x282a018c46f08da)) (q (w 0x15e20a8461043a 0x21ac400822110e9 0xf540afc83d0bde 0x19243df805707e6) (w 0x323c556840280af 0x2e1c1de88eb09d6 0x23a4615800d00ca 0x2ab20b2c62d0062)))) (q (q (q (w 0x19243df815f08aa 0x15e03280c300ae 0x6c20afc5b5181d 0x12841f9883d096e) (w 0x19408883d9049a 0x7d4090805683eb 0x4ec04c824280af 0x26c0f380828243)) (q (w 0xe6c19882a9047e 0x2ccc090812f033e 0x12e430c86c50626 0x7544cc84b70976) (w 0x14c02a804f08c2 0xfd450584150362 0x17040e88bbf179a 0x2e941a9864700ae))) (q (q (w 0x5940fa806502be 0x18b44748c2b001a 0xef40188667170e 0x227c54883ec80af) (w 0x21fc405889d1046 0x23c2041cbdb1666 0x208c11081ad0a1a 0x57443f880b113a)) (q (w 0x30c097819f0106 0x1b14041409b90e2 0x12ec04d8b6d16e2 0x118420181d5096e) (w 0x10dc029804f107a 0x131c5d2835307d6 0x5940fa806502be 0x18b44748c2b001a))))) (q (q (q (q (w 0x112c02b83bd0cce 0x20e0188b87082a 0x19404181f307e9 0x23a4615800d00ae) (w 0x20e1de80310c5a 0x15c04181f307f1 0xef4615800d00ca 0xc6018862d11d2)) (q (w 0x100a02bc4ed0a45 0x14c0b8408388de 0x26e4f7832c80a7 0xf6458b85310059) (w 0x11b455b8629008a 0x1166478558805b 0x4861ba80fd08d5 0xee4f3837d0075))) (q (q (w 0x2aa015c6330055 0xcd41a640418082 0x57631b8a388157 0x57e31986bb17b5) (w 0x1e920b8c2551335 0x1a6c37485f30eca 0x295c224419f95f6 0x7461a18160835b)) (q (w 0x7564d0803d117d 0x320f9c5f704b9 0x28d406f839916ba 0x30ca0fac10d037a) (w 0x11210dc00d0782 0x54629386b902a2 0x17210ec43b1a21 0x25942db405d8566)))) (q (q (q (w 0x5240738191005e 0x4860d58120805f 0x8863468aa10d1d 0x233a145c01f13f9) (w 0xddc16c42a9898e 0x212c255884c8607 0xcae1eb864a8627 0x209415980f31691)) (q (w 0x9161228830865b 0xcc620e841707e5 0xafa0f5c1eb1061 0xa621a6c6050c36) (w 0x2aa2134c0d304d2 0x34c31a43539622 0xf5621e87f08737 0x4e21f2c1130505))) (q (q (w 0x12921f5c0e300da 0x44409c8049069a 0xfb64fd8830869b 0x2dd409e80210019) (w 0x18e031883087fb 0x20c220ac03110a1 0x1b7c48842418482 0x108661f800c882f)) (q (w 0xeb41b882a10e55 0x109e21a8779074e 0x2ac421bc4331601 0x11562fb89c70897) (w 0x1f8a054c0170151 0x32230c1b50356 0x2ec0c243d587aa 0x1fc425587e68177)))))))) (q (q (q (q (q (q (q (w 0x6cc3fb446f8fd2 0x37c09b44838372 0x205c2558818896f 0x6d403387e28973) (w 0x1f82275c7f7001a 0x6ac0d7800d00ce 0x2dd409e810509d6 0x114a275c1a9026e)) (q (w 0x164c02f863908c2 0x43c385813b05fe 0xaf427580e70b66 0x315a229c3070352) (w 0x3342230c3070352 0xc1c22984610b66 0x37c1838cd088a7 0x17fc1ae446188a6))) (q (q (w 0x124c023838905fe 0xc1c4f144eb857a 0xf5227cc45301be 0xf560d48823035e) (w 0xaf4170838d0019 0x6bc25c4501860e 0x2594033811b08de 0x43c082850107aa)) (q (w 0xc1c0d484f90226 0x114c06f813d08c2 0x3a208dc3070352 0x414006843d1916) (w 0xc1c0d4810b021e 0x6d440140e98236 0xa0c26a824b0fd6 0x4cc033802109c2)))) (q (q (q (w 0x46c18381a901c6 0x1f44006410f81d2 0x37c09985b709d6 0xc1c09b4133860e) (w 0x32141c1a901d2 0xa0c06983d596e2 0x4cc40181b50fd6 0x46c18381a91036)) (q (w 0x92a099c10f01d2 0x37c069848307aa 0x4cc4f1810f060e 0x200a087c30701d2) (w 0x43c0d581b3096e 0x6a4183811b01d2 0x43e39b883081d3 0x46e42680910d8d))) (q (q (w 0x2262099c64518a5 0xb9406d424b8c3e 0x64e35d819281b7 0x5ba141c53917d5) (w 0x4543e8416f8c7a 0xf5617285d2822b 0x2520c1c6290305 0x14dc1c0409585ca)) (q (w 0xb2603382c88703 0x2ffa015c61f0055 0xc1c2d0443d804e 0xa5631c829488a7) (w 0x15e2230c3450a79 0x3340ce446f82b2 0x12de0d58c60833b 0x31921d4c5a90751))))) (q (q (q (q (w 0x191420f44b98cba 0xc5e18b8830883f 0x78c41844d58cb2 0x13862df883083c7) (w 0x20c2275c5c31061 0x16ec41844f98b82 0xc3618688308a03 0x20c2037c06f1061)) (q (w 0x1ac418407380e6 0x7a60f4883080d7 0x20c2185c30b1061 0x8444184305860a) (w 0x86610c88308423 0x20c210bc2171061 0x7b441841e783ce 0x8e611c883083db))) (q (q (w 0x20c210ac2151061 0x8ec41843098612 0x90e12188308477 0x88a11fc23f1061) (w 0x89c0fc4223844e 0x7de11381f683f3 0xc42291c2270b89 0x9ac0fb4227844e)) (q (w 0x1884367857d0623 0x15f418885768a7b 0x151618b86548623 0x159c29e86210c6e) (w 0x156603983f48a7b 0x18422bbc63f1135 0x15e632487bf068a 0x15f631f8a6105f5)))) (q (q (q (w 0x15fe15e83070add 0x11522cac19d0f69 0xbb417882b904fa 0x19741bb8ab115da) (w 0xc2c039824084fb 0x168617282c688ab 0x7822d8c2150019 0x1b4408087090006)) (q (w 0x332419a83410daa 0xbb410582cf05a2 0x1d2415982eb0d5e 0x8545b440038dbe) (w 0x7b41e08cd48203 0x5ae003816a83c3 0x10e05280430141 0x2862fa8a750275))) (q (q (w 0x284052c0630019 0xbae037813a85a3 0x4ec09b8c6b0161 0x16ce51580b18226) (w 0x167421d806106c1 0x190441a85b50aca 0x16ac2bc436187ae 0x249c1c882228877)) (q (w 0x3461f82c307c6 0x4e4036807300ca 0x8b45f943918226 0xdd44a245659192) (w 0x16761ba89188af3 0x88a2dacb150445 0x1ac05245b79676 0x11c414a800c8b77)))))) (q (q (q (q (q (w 0x88c17d42958c36 0x15fc5b0836504ea 0x39c31f8307057a 0x136c262427585ca) (w 0x56a1b2c3430196 0x16f45b68bdb0ebe 0x24bc554415b8c66 0x1ccc36f87950fae)) (q (w 0x17e45718ac888e3 0x1e542c88aa90bba 0x150a262c205115a 0x15622a1c3db0432) (w 0x308c1eb895f077e 0x13ac25a45918a02 0xcec10b89508b7f 0x301a2e0c30b0226))) (q (q (w 0x247408045c38562 0x4060688b7b01ba 0x32922e2cc3f06c1 0x14143aa45d381ea) (w 0x9f22eac20515a6 0x1ef43a488af1196 0x28213ec7c90f7e 0x13ac26a45f58df2)) (q (w 0x38c0f482dc89ab 0x186627586548bff 0x8fe0fe81d3047d 0x1862316c4751239) (w 0x185c1884619861a 0x8e011828a8623 0xa2e172830706cd 0x902087c623021d)))) (q (q (q (w 0x90a112c245044a 0x90e17c82ff05e6 0xb0417c821104a5 0xffa179ca1d0716) (w 0x6448843ff83d6 0x9a400640198036 0x6e031806b0472 0x277211cc1891289)) (q (w 0x90c120463189d6 0xef41888b468487 0x8ea188c6230b7a 0xc436c43bd83a6) (w 0x1d1419082208c6b 0x101c10d4221872e 0xa9437b421b88ea 0xe5e22984de8643))) (q (q (w 0x19a464c821b0441 0x111c0d38651052e 0x149c28d831b19d2 0x54405b8a3b032a) (w 0x1b8a05bc16d0d0a 0x224c42c8825070a 0x20ac66b41519142 0x157c551855c832b)) (q (w 0x86e035800c834f 0x886132826b0489 0x99608280d30169 0xaf4184838d05a1) (w 0x118c07185b084d7 0xc2431f8265016a 0x85408f8592852f 0x48c135411f860a))))) (q (q (q (q (w 0xb9c1ff829704ca 0x45210ac30b0c7e 0x82c02e411588ea 0x1c5202ec9e506ea) (w 0x42c21f426b8616 0x4f214bc52f0cfe 0x37c0e583fb0436 0x2b8417e421b8612)) (q (w 0x2a6c135861b0352 0xa5a168c30b0226 0x16ec1684297838a 0xb4631e85271506) (w 0x14fa182cce91695 0x129c086831b96f6 0xffe0798278870b 0x2da203c4af10f9))) (q (q (w 0x19cc44c40b78d72 0xcb429f443f816e 0x191c40681cb070a 0x9aa196c0b705d2) (w 0xcb2223c2d11266 0x216421f8d090186 0x1f243a486df088e 0xcb605b80730c92)) (q (w 0x1cc0e5826b10a9 0x10fc1b287fc887f 0x9e41ba881e887f 0x1fc1c280f3117e) (w 0x202454186470396 0x22bc5638c3b0b8e 0x1f243df825d0e92 0xd9406380cd08fa)))) (q (q (q (w 0x10fc15989230c92 0x1fe196834505a2 0x176c4e281250441 0xfe42bd8c8f08b2) (w 0x340f083c103da 0x1fc2d1871d182e 0x18f40398a83016e 0x28203fc865080e)) (q (w 0x286039830b1312 0x12ac43841e18396 0x1fe432807f04bb 0xdfc46483eb0c59) (w 0xe5c64c4279821a 0x7ac60b822485a3 0xc2403984f9042a 0x149c31e82d0842b))) (q (q (w 0x2022196c85505a3 0x9e410d8821143e 0x1d642938a830612 0xcb444c86490f92) (w 0x86e203807f016e 0x97213cc1cb0cad 0x85438e421b8436 0x974203821b00fe)) (q (w 0xc2413c407f90ca 0x98411d421580e6 0x154112421b85ee 0x95c05940558482) (w 0x2fb413883a703aa 0x2ce4f281b306ea 0x14042ac83c10841 0x8ee37f821907ae))))))) (q (q (q (q (q (q (w 0x2d441c089310805 0x95e1eb850100e6 0x13423a80510019 0x28341eb832b1476) (w 0x986647856080a3 0x14443842718396 0x101c255807f0a02 0x4f408185ba80ff)) (q (w 0xb8c11e83048207 0x8f6293863b0d72 0x131203fc07f10c9 0x128c25086130792) (w 0xa4c11142f78c7a 0x14e02986b5174e 0x88e49c80f305ed 0x2c5a029c61b00a5))) (q (q (w 0x1dc454d8c9908e6 0x202411181cb10aa 0x1efc3de84b30e92 0x2dc32488990f92) (w 0x1fc293888f0b52 0x88e2558871080e 0x1ea149c1c9167d 0xdd40ff88bf0ba6)) (q (w 0xacc3a4820313ca 0x1f92195c7c9060b 0xcb611387fd16ce 0x2082028c5a300a1) (w 0x3c47186490656 0x317c1d18855044e 0x14403f85270c8e 0x88e12e8223080e)))) (q (q (q (w 0x179c33883291591 0x2ec0bd8ce502ae 0x1e03c80070a4e 0x184c33789590805) (w 0x17a45458ac88177 0x19c03c8007069e 0x2ec0718a830a4e 0xe541a7400796aa)) (q (w 0x7467282c7116e 0x181430d83dd0042 0xa1425081350c26 0x37c1fd800d14a6) (w 0x1fba00eca830a4e 0xb442034021928e 0x53c17840678446 0x149c17b80f3021a))) (q (q (w 0x1f243de8749040a 0x2ee44785a90c92 0x43441080070041 0xe8c02881cb003a) (w 0x19c42a80bb0a4e 0x1e03f8223080e 0x208200ec10d04c5 0xc943f7801d14e6)) (q (w 0x38c00388090696 0x8f444c85270746 0x14432487c90eb2 0x19c42a82230176) (w 0x1eda003c07f080e 0x972010c2bb08ce 0x14c2504007800e 0x146089863d1536))))) (q (q (q (q (w 0x140eb80111221 0x1b8c49c820501ea 0xacc10186df0e3e 0x1c43240058e92) (w 0x14e08982aa800f 0x263a033c3451481 0xd1403d407f868a 0x1a1c1a682c48177)) (q (w 0x29ca0a7c40101ce 0x55e41088090686 0x10746028333015d 0x13dc5e784870186) (w 0x39411540af8c52 0x2f9c59a8107001a 0xedc236863d13d6 0x1c2f5816f0806))) (q (q (w 0x1294387891c82df 0xc2c089807308f2 0x1b140b741d788da 0x1c025802d0c8e) (w 0x29ca0b7c0070f1e 0x2164412880d0f12 0xd1424185788407 0xcf2111c7fd0fee)) (q (w 0x2f3a115c24915fe 0xb94236823d81ce 0x30240eb82028493 0x14ec31e800703e2) (w 0x5bc29b85310806 0x14c40f8840284c7 0xa16003816f0a6e 0x394155c9350019)))) (q (q (q (w 0x1c236863d01aa 0x100c13f800681cb 0x9fe0b785370a62 0x75c111846f10a9) (w 0x5bc29d863d000e 0x1c72111c263050a 0x88c00382570062 0x88e0b7853b1042)) (q (w 0xdbc3df8ae90f61 0x25143b5864906f2 0x80c19d88930ac6 0x222c3c485ab03b2) (w 0x7c4604803115be 0x101429d846d0d2e 0x5bc29b85310806 0x15cc1974203800e))) (q (q (w 0x148c072827f0362 0x80c33b85270c8e 0x100c0f88031076e 0x1c0b785370a62) (w 0x9ec0e6800c81cb 0xedc23680c1187e 0x14dc298840301ca 0x80c1a2800702de)) (q (w 0x88c0038031147a 0x3040f884828183 0x14c4201853b000e 0x8f2060c16f0a6e) (w 0x1c23680c105ca 0x5bc29b85310806 0x3060b7852710fa 0x3960d081470b75)))))) (q (q (q (q (q (w 0x4ce1588133138d 0x143c2a484271565 0x285c1c38912828f 0x6c610b88e682df) (w 0x7360de810d0275 0x18dc30f84eb0a89 0x1b7c0bf4203912e 0x158c0ce417f8eb2)) (q (w 0x8f630a86928447 0x100a12bc2771601 0x18c2131cb17164a 0xd8c3604277862e) (w 0x18dc27588df076e 0x151c2638b0b0cea 0x1274035893084f7 0x186432c88c709ce))) (q (q (w 0xd8c2758637061a 0x9ec268886484ff 0x2a6a13dc203112e 0x9fe30c827f0c0a) (w 0x80e101827b1131 0xe2412982c105f9 0x7643ec835e84f7 0xaee0708806850b)) (q (w 0x272a160c0e11009 0x3843fb42c58a72 0xd8c4e6875b058a 0xaec14282c10786) (w 0x19d449283af0186 0x219401383451616 0x131c26884d7112e 0x7244bd42858406)))) (q (q (q (w 0x2cc447784268583 0x13242ef8a171566 0x34141b142c5899e 0xae334802b0d6e) (w 0x223a163c30f0b65 0xbde44b82d1804e 0x32195c35f110d 0x2e3c49280d517e2)) (q (w 0x225c43284c708da 0xb1e08982c6865f 0x221c0ec8cf905a9 0xbbc01585c70666) (w 0x131c44c889b1186 0xb1433c402b88fa 0x6f452a8821056a 0x215416381a90392))) (q (q (w 0xad6015847d02ee 0x2bbc0a38a89199d 0x1d243e987510fbe 0xddc4d48741115a) (w 0x221c6398855040a 0x133c264802b056a 0xcbc269880908fa 0xbdc44b82850406)) (q (w 0x51e018888a8057 0x2192101c04b10f9 0x112142c4c7188e 0x11635d81930a4e) (w 0x21f20c9c6bb1975 0x60413842b58056 0x9c626382b50d7a 0x1d72162c713074d))))) (q (q (q (q (w 0x72c2948837097e 0xacc1ba8c0285df 0x8aa17bc8551042 0xa843eb891319ee) (w 0x1b5c0a2807b0a3a 0x215441082f706ea 0xbbc447865d068a 0xb1c26c84cb004e)) (q (w 0x64c44d407b8396 0xa1426381cb00f6 0x1ee15a82711132 0x1cc4c48a7b121d) (w 0x1ec0e58317028b 0x12c432407b856a 0x340a115c87d0327 0x2154138cd0906ee))) (q (q (w 0x21f4670893d1012 0x209a142c027111e 0x1a2c4f2861311ee 0x223439985d1115a) (w 0x216c10281771a12 0x60449e854d0806 0x226430f8d0d0d7a 0x203c4ca889509b6)) (q (w 0x11431b8027050a 0x3382022c4c710fa 0x21f402283171a1a 0xae015807b0456) (w 0x66a022c8cb14c9 0x323c23989c50c12 0x1ee294810d0ab6 0xbaa015c02b112d)))) (q (q (q (w 0x13ac32c4181839e 0xa16035895e8457 0x3215ac44d0a9d 0x27245818b230412) (w 0x100a104c46d0c8a 0x15541fc42c79282 0x234c4e2840285d7 0x9461eb825085df)) (q (w 0x63a17bc0d50b75 0x79c2bd432f8566 0x184c02841e78442 0x14629d83931192) (w 0x886158891f138d 0xacc06280c91531 0x260c39a85ae8193 0xd0c52787d70dbe))) (q (q (w 0x4dc06885ba8677 0x3d4366433d8276 0x2d5c0b740f981f2 0x177c46587870a0e) (w 0x27b433c87510eae 0xdf428981b3054a 0xd36102896682df 0xfb21a7c2830019)) (q (w 0x261458c435f861a 0xd1405d8cb886c7 0xd0c46c40bb86ee 0xd360d9834c86df) (w 0x9c35d81991229 0x79442a41998c6e 0x1a742828a9b0946 0x1f5c3e787491196))))))))) (q (q (q (q (q (q (q (q (w 0x208432e8a4f06fa 0x92c47b83451136 0x187c302822b0d82 0x18dc18b84eb0caa) (w 0x8ae31b827e83cb 0xdd415983630b39 0x13ac125865484ff 0x9fa125c637062e)) (q (w 0x21f441088550366 0x2324115824b068a 0x195430281e50332 0x18dc039831709d6) (w 0x22ac1dc8cac83cb 0x23242b2861708ea 0x92e57b84a48457 0x130c0bd84bb04c5))) (q (q (w 0x494006807900d2 0x72412581070222 0x1a429e40798c6e 0x185c23982630772) (w 0x1c42de86e700f2 0xe425f882080d3 0x1a427e833304c6 0x1d4456b87ef00e2)) (q (w 0x202443e897f115a 0x9c40ae82b3040a 0x226c432889910aa 0x1a62de8c730062) (w 0x1a444d80bb10a9 0x1a663981e505a2 0x265c42a834d1041 0x57c115887d111e)))) (q (q (q (w 0x2f6c2de862100d2 0x79431b802718e6 0x2022034c02b112e 0x87c43288991816) (w 0xacc1bb8cf70176 0x65c2da407983b2 0xac417e82ff16fa 0x6f452a8809056e)) (q (w 0x44c31b8027055a 0x1fba0aec30f064e 0xd0419a81c902de 0x208439080391012) (w 0x2154187832702ba 0x202201cc1e500f2 0x6a40e588990676 0x44c1878327127a))) (q (q (w 0x12c4328cf710aa 0x226c443803910fa 0x225c0f2863705a2 0x219201cc0690056) (w 0x19a435b87930b2a 0x158c2d3802d0c3e 0x198400a402d8566 0x246c03f85cb0f2e)) (q (w 0x15b40168899068a 0xb60f281d90566 0x1e44535842b0a21 0x197c33083ad0502) (w 0x1d4c3c287970e72 0xd1448d82d512da 0x208406181a91132 0x1441c8832718b6))))) (q (q (q (q (w 0x9c0168855061e 0x158c0f285a703b2 0x4a43098a52805b 0x664096816d087a) (w 0x12c05b85270d76 0xb44443802d10fa 0x225c01580690072 0xb63ad88148057)) (q (w 0xe642982471125 0x225443185251125 0x1a6300848e80a3 0x11c203ccc8f163d) (w 0x5205bcb590b4e 0x1e5c2e58497063a 0x15b42b180b70e66 0x2de1028b591236))) (q (q (w 0x4a600a8b111271 0x4b61bb82b3135d 0x232c3698b2f0d3d 0x774062803d0cca) (w 0x11ac162875103be 0xdbc10f81d119f6 0xddc15981b90686 0x57e455813482bb)) (q (w 0xd1463d894d0759 0x2dc44bb813c82db 0x5ee254886682df 0x33ca072c0e50269) (w 0xbdc2fa41998bce 0x77618581c519a2 0xa5a082c1050b75 0x6c6185810b0362)))) (q (q (q (w 0xea0efc4f903cd 0x6d406741e58356 0x1bc18b816e83cf 0x87e015887082df) (w 0x24aa115c50b1135 0x190c44342478c3e 0x7440ae81d30186 0x21544328343025a)) (q (w 0x87c224822b1136 0x1d2096c1b9112e 0xa8400a407589d6 0xf8415b879d06da) (w 0x2f6c2d1888702e6 0x265c30f86690ebe 0x9c159888f1132 0x215444b80750c66))) (q (q (w 0x221200ac21f025a 0x240c11040758062 0x1fbc52a893b0376 0x221c103810b03b2) (w 0x1c8418780311042 0x43c1a1889b0a16 0x225c31c844910ca 0x188c4cb8d00825b)) (q (w 0x112444b812d10ca 0x87c00a81b905d2 0x226c4e78854802b 0x261a096c4d706a2) (w 0x18cc275831713ba 0x2b64094415d912e 0x814313836d016e 0x221c0188986816f)))))) (q (q (q (q (q (w 0x5744478855016e 0x5426b8351025a 0x6e444b8027043e 0x4a60878986816f) (w 0x102420585f7013d 0x153c3ba842b08a2 0xab4410850d16c6 0x312c1d681bb14aa)) (q (w 0x246c3a987850f2e 0x4a40ec85a715b2 0x223c63988870ac6 0xd4410f8897004e) (w 0x6e405b801509ae 0xd7a00ac87d1012 0x1bc2fa409f8c72 0xac44d8406f839e))) (q (q (w 0x124c023836b05fe 0x1fbc0618977036a 0xe94085820719a2 0x188c1cf81e51042) (w 0xc3c31c83430a8e 0x4bc0c18260808f 0x28140fd82470b7a 0x3ec43286bd09da)) (q (w 0x225c015889910e2 0x6a40b740b7802a 0x79c06788210fde 0x188c5f1889b0242) (w 0x1aec527889a819f 0x342436f84d50fae 0x2154067886509b6 0xd4400a802b10e2)))) (q (q (q (w 0x33e44b84eb016e 0x6b441080730749 0x1aec43888651136 0x33c186810f0cb2) (w 0x5444b802b09d6 0x1b8c3ce862e819f 0x15b401b80ff0b96 0x21c442a8887040a)) (q (w 0x9c0158165111e 0x2dc1a88015112e 0x56c4434037819e 0x32c13881771136) (w 0xdc447885510ca 0x5444b8547004e 0xab43f74037819e 0x6b43a98821064a))) (q (q (w 0x1fba07dc89b0966 0x1d4c187841b064a 0x2f6c4438b130fa6 0x219406580fb0d76) (w 0xdc31c8871008e 0x225c01580b7019e 0xc4200ac809002a 0x3ac14a403781d6)) (q (w 0x11e07086230916 0x22e43c580310655 0x3f429540b78a16 0x9dc0238855016e) (w 0x122430689bd075e 0x13ec07089df0c9e 0x223c43e889910ca 0x112400a8159004e))))) (q (q (q (q (w 0x2de015889710e2 0x219444c80e103f5 0xac4388449016e 0x18c205bc015112e) (w 0x33e18b84d5134e 0x3cc187893910a9 0x1c40e48135027a 0x1d4c3a081bb0fde)) (q (w 0x221c06785a70c22 0x223c1a280e10062 0x5444b802710fa 0x15aa075c0b70cee) (w 0x208207dc623062e 0x72c023844514e2 0x169c2f8874101c2 0xd1407d8037110e))) (q (q (w 0x3ac277888f10e2 0x225c013802b0c46 0x21f201bc0b7002a 0xdc0158871130e) (w 0x30c5408820808f 0x215409e814d06ee 0xcf405080731312 0x35c44d40a1862e)) (q (w 0x2860e580a101af 0x2624006896514d9 0x3ae0e5830f18ae 0x264c52a85051729) (w 0x8141bb86d7098e 0x3ac42a82b30176 0x284013888f0cba 0x21c401b8865068a)))) (q (q (q (w 0x225c00a80b70056 0x11c0e580d7008e 0x1e8200ac897002a 0x2df411b402b8972) (w 0x18e401381c50216 0x2444004037861e 0x1042c64047901a 0x30442d40418b16)) (q (w 0x30443740a1909a 0x30443a40b7912a 0x30441340bb9142 0x30444140d79032) (w 0x46c42c40eb90d6 0x1f2412d841681f7 0x3fe00a86491246 0x2fec47f82390d5d))) (q (q (w 0x232c3e4874906ee 0x42e00a86490f7a 0x43e1a081711861 0x266c0ea810b0151) (w 0xddc5fd81090ce6 0x2c3a084c3450cba 0x304436410b991e 0x30444d411b911a)) (q (w 0x1e2094c8710243 0x17cc2174079881e 0xddc558819f0d3e 0x32242ef83ce825b) (w 0x1c4439487670082 0x291c34c412f8dd2 0x65209ec5e10402 0x20020a6c1a70f36))))))) (q (q (q (q (q (q (w 0x21a20adc80f0182 0x7cc649415d800e 0x66c2014165915e 0xa340a080690106) (w 0x1724572406989de 0x119c0564141881a 0x20240e08068815b 0xd1401540699042)) (q (w 0xa0c08b800c8057 0x20f41df8b170a72 0x11b4627848d09ca 0x12b400a41178c52) (w 0xd8423a831e82df 0x21c20b8c641090a 0x13459341738b82 0x21f41eb8a0d0096))) (q (q (w 0x223c2d1807310e2 0x13411d8870809b 0x324603404d911e 0x75415986df096e) (w 0x19243e4874906ee 0x2d544044177802a 0xdac04b84030742 0xbe41f189c51042)) (q (w 0x85c08988e312a2 0x25e320830b017e 0x2fe03985010215 0x21545fd80f3138a) (w 0x1f243ac8749012e 0x5409486410c92 0x21f44478871009a 0x223c50680be809b)))) (q (q (q (w 0x20840d7803a812f 0x1bc0ee83450fde 0x24442a88990616 0x219400a804d10fa) (w 0x2fe00a804d0956 0x1a5c32386bf0299 0x1f2c41081c5002a 0x13443e80911132)) (q (w 0x12ac4328015017e 0x259205fc015009a 0xbd40cc845512b6 0x42e10b80150b46) (w 0xb0c16685bb0779 0xdac36f82fb0562 0x1dac4a287c90536 0x1fbc0d7810b0c92))) (q (q (w 0x85c0d8806f1042 0x215431d83450616 0x540ae889b1132 0x5b403b86d28217) (w 0x4fc0da846902ce 0x1b743a981a10fde 0x1cec3e986a51726 0xcc10c854307b6)) (q (w 0x30c4bb8125180a 0x540488899068a 0xefc175407780e6 0x1dc09a41678bc6) (w 0x20240b388d10276 0x7142978079029a 0x21f400a84ab02ba 0x1de039889b009a))))) (q (q (q (q (w 0x7c43f787db1729 0x2f440481af09de 0x1dc51f88210b5a 0x42c15982e90b46) (w 0x24444c83451136 0x21f425580bf02ba 0x1da05ec015009a 0x1d2453888210a02)) (q (w 0xba405e86490f92 0x2fc0ae80910216 0x54026887d0956 0x30c070846480ef) (w 0xc403b40bd802a 0x4dc17b813a80ef 0x12ac03b8864817f 0x1de4478015009a))) (q (q (w 0x42e2c881731099 0x5363f281c30b71 0x160c03b84ad0215 0x12b403b410b802a) (w 0x2cc03b4167802a 0xb3405482ce8167 0x15a42a581788153 0x4a400a416d8c06)) (q (w 0x160c03b84ad02e7 0x22b40644179802a 0x26040b08751007a 0xd0c390836f08d6) (w 0xf61bb82b30372 0x20c006821d00c1 0x20fc5db860d0c2e 0x21d402381f113be)))) (q (q (q (w 0x5b43244047802a 0xd1416c826d059a 0x1dc436803d008e 0xc400a82b30b06) (w 0x5e41bb85010b22 0x1dc00a84ad0216 0x12bc43240478b06 0x1da041c01500c3)) (q (w 0x54023858300c2 0x43411682c6808f 0x326257884a80c3 0xa42dd892d0019) (w 0x1e240c280d90912 0xa60e2833304de 0x14fc0b28ac707fd 0xba432381a902c6))) (q (q (w 0x5449180c5115e 0x95407b40d9868a 0x31406c876b18f6 0x29bc4cd801700d2) (w 0x1efc3ac87490dbe 0x192405e89230f92 0x2440b383450566 0x5bc43e871d002a)) (q (w 0x1a600a8031008e 0x8c406280f7117d 0x14fc406892301e6 0x21f40e280790052) (w 0x29bc1c7882502de 0x2f43e487490dbe 0x18d445081470c92 0x11c323816700d2)))))) (q (q (q (q (q (w 0x5404882b305d2 0x2fa014c0150252 0x215203cc5f5020a 0x154c5af40bf8052) (w 0xf2c2c781fd0afa 0x1cac2ee87b30bca 0x2bd415185630082 0x20843f788871136)) (q (w 0x9cc3ac87950352 0x1dac3e487bd06d6 0xc40148649128a 0x1dc03c81a9068a) (w 0x21f40ee830b00de 0x1c7405f801502de 0x22640188015008e 0xa60b980150122))) (q (q (w 0x14fa020c06910a9 0x5bc079887d038a 0x209432380bd17f6 0x19243e487491402) (w 0x18d400a809101f6 0x24401480470082 0x232c67f4041802a 0x1ef42e484cd0a2a)) (q (w 0x2b3c14f82a306e2 0x1dac4a286490706 0x207435480150cba 0xd1401d87f70fc6) (w 0x21f40f0806f03ba 0x1e40d4816f00ee 0xa400a80470062 0x2092034c0410616)))) (q (q (q (w 0x7840ee880d096e 0x104014816f10fa 0x24402380690c6a 0x214a014c871002a) (w 0x12ac43240418606 0x2192014c0150052 0x8fc39f40698892 0xd14159865d00fe)) (q (w 0xa6014887080df 0xa403bc1210029 0x20340de853e80f3 0x5dc32380bd104a) (w 0x1d245fd80f30922 0x5401486490f92 0x30c0a6407f80f2 0x54323817f0546))) (q (q (w 0x25dc019812e817b 0x1d240848854817f 0x1efc45787c90dbe 0xa424880790c92) (w 0x14cc56040c5802a 0x8b408b840312ee 0x1fc60580af0fee 0x5dc062846d0dbe)) (q (w 0x2fec07986910922 0x1e41bb87c90e92 0x5432487bd1196 0x302c0ab407f8052) (w 0x153c2088abd028e 0x6439782a7089e 0x6fc0438a170dd2 0x2fb42898aab01ea))))) (q (q (q (q (w 0x1fc0c381b30166 0x75428380a9066a 0xddc0bb810f17f6 0x1d243ac87c50566) (w 0x1e1c3e486df0e0e 0x1ef4465847b0f8e 0xa424880790c92 0x45a00cc0c5002a)) (q (w 0x257c1b880bd017e 0x312c10983ad102a 0x1ff436481b90e42 0x302c55b88e90ac6) (w 0x214c42c84150c52 0x1d6424880c50032 0x19243de87950f92 0xa42368015008e))) (q (q (w 0x66014820300f2 0x20a03cc4af10c5 0x12bc00a407f8032 0x1b4c0ce8886810f) (w 0x248c0068cc9182e 0x14fc51a80c301a2 0xacc00a86470396 0x4b42c4886502ae)) (q (w 0x1d6408788cb0032 0xacc0d189a90dbe 0xddc0ea87c50f2a 0x2fec07a818701e6) (w 0x1ef443e87c90e92 0x1fc02680150c92 0x2af2057c0290922 0x244c1d884810822)))) (q (q (q (w 0x1b4c23380210cc6 0x2ac0018cc9033a 0x177c2c488651246 0x191c29f812d0186) (w 0x232c00c87bf0eee 0x26a436f8759021e 0x1e5402682b30346 0xddc0ea87c50f7a)) (q (w 0x1f243a48bfb01e6 0x1fc057893f0c92 0xa4248801502ee 0x88c369400390aa) (w 0x248c60b8cc90236 0x191c29f80c316f6 0x5424880a10566 0x75407980f50396))) (q (q (w 0xacc5a6837505da 0x34240ad8749009a 0x1f2436f801910d2 0x3ac05080c10c92) (w 0xa4248800300fe 0x1ec06b40af802a 0x56c27a81cb015e 0x28405d80eb1a12)) (q (w 0x1f2436f800310d2 0x6400a80c10c92 0x2be014849100fe 0x19c57380f90e61) (w 0xdd402e82ed18f6 0x1efc457878d0eb2 0x1d241598b4d068a 0x1b7c33980cd018e)))))))) (q (q (q (q (q (q (w 0x17600a86490f92 0x434294836b01c9 0x72c02e80d70d5e 0x3424339815b0186) (w 0xc43480a101d6 0x6403f804d015e 0x19243e487490dbe 0x5401480c10922)) (q (w 0xc44ef88048007 0x11c00a846d0c6a 0x169443280198052 0x3304431405d802a) (w 0x11c043805d1126 0xa4248803d0052 0x191c18d405d8006 0x1e0c0564067802a))) (q (q (w 0x332404287250da6 0x6bc65b818b066a 0x30bc3f7813f15f2 0x1d4420182c9021e) (w 0xf040f687d30e0a 0x1d1c456800f0012 0x4945fd800d0e82 0x305c03380f3020e)) (q (w 0x72c5d081450e3a 0x54014804709ea 0x61c1bb82b30006 0x219444c887d1012) (w 0xc02685a50032 0x1740148491002a 0x5c31584b08013 0x82c07a81610196)))) (q (q (q (w 0x13c42d681ab135e 0xddc15980090686 0xa4248805d009a 0x13d403d88208013) (w 0xa444c887d1012 0x33a40e34017927e 0x3cc41087ef11a6 0x58445681b517f6)) (q (w 0x64c68480cb0e66 0xd0c014889910fa 0x215402e8009002e 0x299416980a88013) (w 0xd1410585850172 0x14fa00bc3770566 0x6f400cc0150c8e 0x207c40382bb021a))) (q (q (w 0x1d6c01e801700a2 0x3042488525036e 0xc00a80470052 0xa200bc0090cee) (w 0x28a413040518326 0x30432381cb0d7e 0x202433b80150052 0x1b5c14d806f098e)) (q (w 0x168c039887d00a2 0x1460148491009a 0x13c43a885850089 0xddc1a280510742) (w 0x1160148491009a 0x20a42968a291011 0x1bc26386bf1042 0x24fc0c986d70536))))) (q (q (q (q (w 0x19dc2d180c10c8e 0xa42488015009a 0x64a026c87d00e6 0x197443e804d0512) (w 0xc00b80450052 0x124409488550012 0x1ffa001c0150052 0x263908015095e)) (q (w 0xc32281d710c9 0x5e00a84af0052 0xc2c03981010271 0xc40480458226) (w 0x12dc00a404d8052 0x170a026c04d00a3 0xdac3e482fd0dbe 0x24fc1a189450c92))) (q (q (w 0x6a40618017009a 0x54039826b0272 0xc08986450616 0x242c4a240178052) (w 0x9ac09c81a90186 0xc08986450616 0xa2026c0150052 0x132022c003008a)) (q (w 0x1b7c00182c30b76 0xd0c00a86490f92 0x3ac0c087f4809b 0xdac4a28c4b036a) (w 0x56c1a1804d05fa 0x19243e48759008a 0x540608491002e 0xc08986450616)))) (q (q (q (w 0x11400440178052 0xc014864503ae 0x1841dc81de8013 0x24410871d04f6) (w 0x5403982430422 0x44c322830b008e 0x5c2d180290006 0xee438e400990fa)) (q (w 0x1cc1778c8f07f2 0x44c4e285a3008e 0x5401480030c8a 0x124409480170012) (w 0x201a001c029002a 0x2600187fd19e2 0x248c16a81d90829 0x1d2407080090686))) (q (q (w 0xc32487c90dbe 0x212a00bc0c3002a 0x724014c4af0112 0x191c113813b008b) (w 0x212a023c003002a 0x24257804d86de 0x1d243ac8017008e 0x89c09c86490f92)) (q (w 0x5e00180150c8e 0x301c06b81bd02b5 0x28415980ff000a 0x1b7c2488017112a) (w 0x4ec06086490f92 0x191c11381390186 0x11a002c003002a 0x116c01440179846)))))) (q (q (q (q (q (w 0x5c0788c6907e6 0x5432382270272 0xf5c61f8c230006 0x46a00bc8f308e6) (w 0x5c050832f0b8a 0x124409c80c3000a 0x1b7c3ac8647044e 0xc06086490f92)) (q (w 0x2edc0a84005802a 0x1443ad884b0ffa 0x1d245fd8815095e 0xc06086490f92) (w 0x3408680f3002a 0x28200bc1070222 0x124400b88951272 0x30432487c90e92))) (q (q (w 0x5e07980150006 0x178c1f98439160d 0x11e1eb878f077e 0x191c11380451311) (w 0x1f243ac8003002a 0x12bc02687fe808b 0x1f243ac8015008a 0x28418280d6808b)) (q (w 0x5c0238045009b 0x444086800d001e 0x1f242488005020e 0x5400180c10c92) (w 0x104271802c800b 0xc0de883f02a2 0x1f243a480150182 0x41c06a8019187e)))) (q (q (q (w 0xd0c0dd87e4802f 0x5c004800306de 0x30fc3e487490eb2 0x19243e487590052) (w 0x3403880150006 0x5e002806d00ca 0x225405083210fe9 0x1940068c3f002e)) (q (w 0x1402c807100da 0x19243e4871f0922 0x21f400a80030182 0x178c355891c800b) (w 0x10b42a08b070982 0x1fb421d87f2802f 0x82456d87890376 0x2c0c4bb80170b3e))) (q (q (w 0x5406080030062 0x44c2368bc31702 0x19243e487590c8a 0x160418005002a) (w 0x28d45ae81150019 0xdea00bc113037a 0x21f200cc003053a 0x643d04005800a)) (q (w 0x205200cc00315de 0x191c5fd832d1486 0x3c02680150006 0x41c0868749001a) (w 0x4dc5ba87c901e6 0xc32382270c92 0x72c0ac80150922 0x290c3f64029800a))))) (q (w 0x1ea42e787690256 0x4f40fb857b0ef2 0x6144478081084a 0x1e340e58333068a) (w 0x1ef446587950f7e 0x19243e486df15de 0x13cc20280150006 0x2d8a0a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,434216),(2,123159731568693),(3,17114497145),(4,93700237342148570045128732),(5,127008962437172),(8,10920940888539839766533),(10,983093),(11,968374535870193812),(12,96725429335509880642109446),(13,9003060547847702609960),(14,968361340992364677),(16,15237560097920403300371),(17,1098996520873697413),(18,66800826099900788803485832),(19,2040039),(20,7932919693148884369461),(21,63477127932412353672184197462601400326),(22,11651710885160636701112420799381821968718101780727152593248276),(23,120960574742580),(24,1876181),(27,9187528011127874535583),(28,76170812957720502415564841),(29,4686035992508430024735),(30,4685909891168772464669),(33,7674638256168252833927),(35,628943363688165660533950840965),(37,15101255893),(40,572014330837721117),(41,1108003718585311284),(42,574473698805677192465142054952),(43,9335047914476721348704),(48,135254360293535),(49,9195020328),(52,14228095063),(53,9195003944),(57,1122344),(58,126458132217956),(59,14429438005),(60,1035944470648766561),(65,14227873845),(70,115758484614792717451845673),(72,139102516093015),(73,549710363109187388973622886534),(74,990909028358987828),(75,123709487366184),(77,1148557009911996468),(79,136904567087144),(80,819724409534857270),(81,1153045213423575185),(82,80273543823400),(85,169328750534676),(88,7932928714642596012164),(90,74357940746170611323273268),(91,1035897191648772182),(93,1134976383652405334),(96,17114521721),(100,954863184681639990),(103,1135044010329153576),(105,10000425012),(107,711638018477965342),(109,959370085729984564),(111,10537312308),(113,10000310324),(115,14295408692),(116,12281348129),(117,1008875593884500054),(118,1139536064345776180),(119,117107988668468),(120,7822122130718134927413),(124,1787959290716413956),(129,6789122482486803333160),(139,9335020892328597643412),(141,1026889992394014806),(143,968374534258720808),(144,14429438073),(147,93694038664121072536961028),(148,8456708182),(153,945851176529090827328806436915),(160,940942028867070225683328049229),(161,1108007568553533587),(164,117110270623796),(165,101165808476295),(167,77682819070744941636812852),(169,995397782834741403),(170,981889732597473426),(173,702630819223224348),(174,116556689252436),(175,87970997764242),(180,123707340349492),(181,8560325195777566638213),(184,1144041314314887383),(187,4685941416366164058141),(189,1117009263874285655),(190,8377402720568368475406257415856166),(198,122060220588179),(199,11363649242107862130708),(200,120960574963764),(230,968375085626007688),(235,1108003720128815144),(237,107598235323386772274356229),(241,95118829191208),(242,4686035992508430016541),(244,90718635196456),(245,125905154768936),(247,95118829854772),(250,118208171581492),(252,1026915284114505769),(260,968391030155239581),(262,4203863353472243295581043152419859786851754014),(263,9002857885867223064628),(266,123705594642472),(267,127005875298344),(269,472950223541218124266982146088),(274,574473698252265853157117050920),(275,1116994424627699753),(276,8322490455),(285,127008962699304),(286,1139540462862303411),(288,8560118003803140194344),(290,8560118009300698333224),(292,118211795853364),(294,118211393126535),(296,1044962122244219013),(299,4095636594410358448172),(300,14020966716627682312237),(302,14362288213),(303,1148554810687758388),(306,9076897063741529677876),(308,1098979475155214388),(314,631425590848641303079366852649),(316,1013411081765322804),(318,113945944534679557234941974),(322,118207634546728),(323,37782363340203724858834988),(325,76775866302980553704636468),(327,118209849327668),(328,113260906021007),(329,8117490733720443977873),(332,9002839868169239298100),(340,8154032906457613565983),(341,1108003719927185540),(343,9445881510652964102334),(346,106389051217826614836723729),(350,12282388532),(351,9002857885867223187508),(352,86321730322577),(354,4686022485557973057568),(363,121510330744989),(365,16711622710),(366,846777896022474804),(367,1112492474402897972),(368,16712114228),(369,16980549684),(370,16443416628),(371,16443547700),(375,1108009217821343894),(377,9408668240540165390376),(384,4686036011203080994878),(387,12416639028),(388,12415565864),(389,12416639016),(393,963886880704634934),(394,139100905775156),(395,16711622696),(396,9002857885867558862900),(402,1441220602986995729),(408,130305886830728),(415,1711436584052023325),(423,968387730009636996),(425,93997819861729392307134505),(426,118211795779636),(427,139100905914525),(428,4612172457767900258321),(429,139100905914420),(430,9002839868169843277876),(434,4612231011162609066013),(435,628947897897719350260078379060),(436,1720444885033271351),(453,140200551833772),(454,9002839868168970739764),(460,968361341596360756),(461,1098981675520647220),(462,1144019321397559454),(463,1121530459982905440),(465,127008492937348),(468,4686017990757190131753),(473,117112082309172),(474,101165808263220),(477,1040449725516660871),(482,990910129816969268),(486,1148544912465322129),(488,118207835955252),(489,140754200223796),(490,990909030104014900),(495,122060220784775),(498,1108003718115483700),(499,73752887540550189251199028),(504,118211795263540),(510,828753051884093586),(512,120960709206068),(515,15033376853),(518,1711436586065436741),(521,1121523864859607092),(524,38388007003775640046911548),(527,68010194889089859217252497),(528,127008022511748),(529,959370087072161844),(536,968375085693034548),(538,1441221702901375008),(539,4095636603756207259692),(541,7858875991880922210345),(544,954848892909838389),(548,8322211925),(549,7748194942240917650448755074646060),(553,1107994922022248500),(555,1144031967324389497),(558,125906363392052),(559,139100503121972),(560,9002839868166621528125),(571,1112492474402766900),(575,140754200477748),(588,113945944440104513876451369),(589,1013428127954034847),(592,122060220711062),(602,136905708339252),(606,628947897159989211547749826710),(609,990895282651799685),(622,1121520016569073788),(624,136904835899432),(628,1139511871801630772),(629,16712015912),(636,15638241320),(639,8265145769249046364316),(640,15638257704),(643,1720444883154198590),(656,1139511871331786804),(657,1117020816129425449),(666,140754200363060),(680,76473782561664169179316385),(691,136904768675892),(693,1099002018432221341),(695,959370087072415796),(696,14362091605),(698,16711622708),(699,16577388670),(703,117110606323764),(704,123709756710964),(713,7932928714642998607924),(715,14130777965446639697951),(716,950360687451996212),(717,38387453520386983515840553),(719,1139528917520408735),(720,7859159749997756579892),(730,8486502191232848289833),(731,69521425950584441463431209),(735,136905706864680),(738,139653480751319),(742,123709353992244),(746,933471774069999000498228092969),(753,14765695109),(757,140202162692303),(758,1139536064412590180),(759,15033376855),(766,4686036011203483729982),(767,846777893941313576),(771,117110336634896),(782,8154032906459895627836),(786,7748194943147648823081680679305247),(792,1121531561441165352),(806,138003139313814),(822,7932955736241568268447),(840,14094442994028134785086),(854,8227819882754733834302),(857,14093884498192089202719),(870,218254266122244),(879,3547445),(880,1860020734655873062),(883,136904567349432),(886,25993934493262710520725508),(889,1153060608666992819),(896,9999908916),(897,5497674726698989838389),(901,101166278246535),(902,4686017987454964064285),(910,126459139006569),(911,3547433),(914,217707194990636),(932,3547447),(934,3320801285721727492102),(940,3547457),(949,544992733543399456),(952,1013431975707672733),(953,4686017987454964072479),(955,3416405),(963,3514721),(966,3416421),(970,3383655),(975,113945944440104512735600681),(977,97318457409577),(983,122060220711071),(998,1148541615004664012),(1033,1441185968370720785),(1044,9445746393866707402911),(1046,8302025743298712567953),(1047,1013432526134952140),(1049,38387859353261304801845289),(1051,123709488152735),(1054,139103053717710),(1105,1441184869798633501),(1106,38387859353256356462649382),(1107,123159665344633),(1110,3383607),(1111,3416445),(1125,3383679),(1128,10671546500),(1131,1013411081899655304),(1137,1040455223410622623),(1145,127008023134358),(1150,122060220317831),(1161,3320765255823988736044),(1166,118210855846020),(1176,127557107761288),(1184,1108005919286091926),(1185,314468205850073573737623715848),(1186,544992733677715488),(1187,4464580470438279503889),(1189,1013428127349784711),(1197,1013427027972497541),(1198,59485062437019034444343754795411193860),(1200,83021986971678),(1202,12282159236),(1211,14295408774),(1215,1396185707164614694),(1219,14227873879),(1220,101165808459909),(1221,31434358922440823179313160),(1227,141304358969468),(1238,563017030140674077),(1250,1108009218089869462),(1251,1720444882952634419),(1255,4686035995257209282592),(1260,8302034749398522790045),(1261,1040453574143418518),(1262,1121531562716471480),(1270,1441185968370737169),(1271,136901614297140),(1276,31132127499066211769253910),(1283,139650795937950),(1288,118210789040275),(1297,1008928926104912016),(1298,1029997548557217048855180664870),(1299,9445746393866908729503),(1301,101165808402565),(1306,87971467542661),(1310,125352446599209),(1311,100066162040855),(1314,4686035991407039340573),(1322,9664077865),(1325,117106310848599),(1326,4538178298298486751254),(1331,1135007172124975158),(1332,4686017987455769378847),(1333,59152755433121046056936124568792580132),(1337,4464580473187998097437),(1339,126451958227045),(1341,118209849327751),(1347,11843278096073809510436),(1351,134154848739461),(1353,134154848739479),(1355,1153058408234655928),(1357,122060220809399),(1362,1720497661725851710),(1373,122609976574111),(1374,544994935452770372),(1377,1108003719927292039),(1382,1720444884831576111),(1385,933473892936837314568285249577),(1386,76473782561670216627486877),(1387,11806488217656794357777),(1388,4612140932570307436576),(1389,118208171507857),(1390,959367886438375560),(1397,1144037465621373086),(1398,1711436586065633325),(1399,1387137825308483604),(1400,1441221708136013856),(1406,623995532539951397781544075412),(1408,4095636594410358423596),(1409,118211594346631),(1410,55617340012335922936791142),(1412,9150553435095270621214),(1414,136904567349300),(1418,122060220457095),(1424,127008492937366),(1440,76776087826073665729724600),(1458,1026937271394009185),(1461,1026943868463775831),(1465,101165002055689),(1467,123709689569425),(1483,4686035991409052614685),(1484,76776087821558519753834656),(1486,140202162692255),(1500,76473782561666368001384636),(1501,8117414157133615906949),(1507,87421241950353),(1526,1441205210763886623),(1529,118211661643980),(1539,1387137825643929620),(1540,139102651064525),(1542,1044953324808372359),(1545,123709487833223),(1547,125909182636167),(1553,127008023158934),(1554,123709488226439),(1563,623995532835148849702751412388),(1567,15503909011),(1568,1396198901773951026),(1572,1044962121103302792),(1580,1013411081765437588),(1581,140204713124024),(1593,16711983287),(1599,8523251547150365376678),(1607,15101280465),(1610,122060220711095),(1611,4612231011161065381917),(1625,16643711061),(1633,126452360929359),(1638,5152341173534926836467689682354326),(1652,139103322218702),(1654,1112516666678870180),(1655,74356280539203979342659716),(1661,4685896366076239069216),(1664,140754200461366),(1670,1139547610023649464),(1673,15033098325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752736 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xdf40fe858f103d 0xb3c2fc89c70266 0xf241f483ef005a 0x342828a11187e) (w 0xb040328a350ee2 0x4d4248864505de 0x140e580290226 0x232c3ca87c90dbe)) (q (w 0xb600a86490f7a 0xc1658a550469 0x20840d787ee8083 0xb040208a550ed6) (w 0x1c7c0e5813500b2 0x5400186490f92 0xb400280290226 0x3043238b98805b))) (q (q (w 0xb2020c529002a 0x1daa00bc029002e 0x1da014c2a5035e 0x271c0c74017802e) (w 0x2b54412888b06fa 0xcc458185050c0a 0x252c1138c950c9a 0x19453d891d182e)) (q (w 0x72c00a80030c8e 0x64199800d0222 0x1b7c4658aef0056 0x19243e487bd0eb2) (w 0xcc06180150006 0x34406e800d000a 0x17c3fa402b802e 0x89c050813b128e)))) (q (q (q (w 0x72c06080030c8e 0x3740068111000a 0xac06b801701a2 0xa016c0150922) (w 0x28a014c0150052 0xd1401487f50d7e 0x35c06086470176 0x100c00a84910056)) (q (w 0x4440168645138a 0x3740068005184a 0x2b52019c01701a2 0x2c0c32683310c0a) (w 0xa4199800d123a 0x44432289c50806 0x2b52014c00d184a 0xd5c3d186050bae))) (q (q (w 0x13c045864d094a 0x2ddc03e809d0086 0x100c01980290fea 0x191405889c50262) (w 0xc01580d7005a 0x72c00a80c10922 0x340888005184a 0x304c00b80d101ba)) (q (w 0x5c06880dd001a 0x1444044017800a 0xa603b8821002e 0x25dc42c83651095) (w 0x4dc004804902ee 0x191c11388e311ae 0x43441b80170922 0x1d240028029038a))))) (q (q (q (q (w 0x5400186490f92 0x140c35f88288057 0x191424d89c50082 0x5c06086470056) (w 0x1401481c5021a 0x17e44ae402b802a 0x301c42980a70002 0x3400c80ab15de)) (q (w 0x124061834302ee 0x235c09b8a2b0012 0x5c323822711c6 0x20dc1e481c5021a) (w 0x1d243ac80050052 0x1ef43ca87c90dbe 0x5424880030c92 0x6340e2815e8003))) (q (q (w 0xa42004c529021a 0x5540d2866d0886 0x33a200cc18d0126 0x107c5bb8025011e) (w 0x1104078801f0032 0x2a6c4e2861b0012 0x4322849b031a 0x43441b80170056)) (q (w 0x140148529038a 0x28438181368003 0xc00a8647044e 0x23c67486be8057) (w 0x107c5bb8025144e 0x11040788019003e 0x2a6c00489c50c36 0xac322849b031a)))) (q (q (q (w 0x14a4000815b0686 0xa441b810d038a 0x3042488647002e 0x1e2000c005002a) (w 0x12f4320887b00ea 0xf6425083f70872 0x16a42d585a30182 0x1940888003002a)) (q (w 0x11b41dd8074800b 0xc00a85a90b56 0x6f400240098222 0x4e400484410396) (w 0x2608880650276 0x542d480391129 0x20c43c40178006 0xf5c02383f50782))) (q (q (w 0x16ac2d180c1002e 0x5e00180150002 0x6600a807910f5 0xfd41e08b6510f1) (w 0x16ac2d1801907ae 0x9600180150b52 0x5c0128629151d 0x94444740178002)) (q (w 0xc00a85a90b46 0x4e4083800d002e 0x5432382270012 0x62012c0010006) (w 0x3461f802980ea 0x542d485ab00da 0x30fc447402b8006 0x542d4806d001a)))))) (q (q (q (q (q (w 0x89c01280090006 0x400180150c8e 0x214c01e8806804b 0x304248887b112a) (w 0x1b4210402d802a 0x7140de802d0067 0x940868139026e 0x191c11380090b52)) (q (w 0x960008003002a 0xac00c80170841 0x2401289770b52 0xc00a8647044e) (w 0x94421040178002 0xe62d4888e8033 0x6401ec003002a 0x89c00485a3002e))) (q (q (w 0x400180150c8e 0xf5c4988060802f 0x168c0e6802d0c82 0x10600180150b52) (w 0xcc00680d10059 0x542d48041003e 0x223a004c0090006 0x9400b800911c6)) (q (w 0x191c11380010b52 0xa2004c003002a 0xc00a85a90b56 0xfdc21c84bc802f) (w 0xac00b83d71642 0x168c00a80c1000a 0x168c0328c0c800b 0x5c00c888e802f)))) (q (q (q (w 0x542d485a305de 0x6608986450006 0xf401983d71261 0x640028061002e) (w 0x408986450b46 0x302408b40018012 0x60008870800b 0x221a004c01514b6)) (q (w 0xc00a843b0062 0x425588650012 0x14145694001802a 0x26089828a8007) (w 0x53a00aca8717d9 0x41e985750c6e 0xac40e985a0802f 0x2c040ff897f045e))) (q (q (w 0x964199833904ae 0x1d2438f88af0832 0x1f243df84990eb2 0xddc32e85fd0c92) (w 0x22b40be40198002 0x2bc42258368803f 0x1872012c65d086a 0x19dc050819114ce)) (q (w 0x39c00440298002 0xb5a004c0010c8a 0x11b41ea8399069e 0x4184402b8002) (w 0x340358224805b 0x24c404c8a228067 0x90402a8b1507ee 0x1cc1478033048a))))) (q (q (q (q (w 0xb9c134823b09f2 0xb42a3800103d6 0xc180403d90e2 0xe1bb85a90c92) (w 0x144c250810d102d 0x20cc1e488a50a0a 0x218c1bb85a9040a 0xddc2ea404190d2)) (q (w 0x10625780408087 0x1163a885f70dc1 0xd2c1ba88a3135a 0x26b402283a6808f) (w 0x7d2022c1b90696 0x171402040498002 0x229c01e8031000e 0xc406485470062))) (q (q (w 0x5ec256803d912e 0x219201ec03d0062 0x2c342b840418062 0xf6000803d0082) (w 0xff2026c0011619 0x13e00084e901be 0x7ba028c44910e1 0x414c40558002)) (q (w 0x17600082be80b3 0x34a02fc00105b9 0x407140658002 0x1b600080ee80cf) (w 0xb8a037c00105c1 0x417240758002 0x1e600082e680ef 0xc5203dc0010579)))) (q (q (q (w 0x40c8407d8002 0x206000870080ff 0x12d2041c0010631 0x41aa40858002) (w 0x226000835c810f 0xe32045c00106b5 0x41d9408f8002 0x26600083b48127)) (q (w 0xf1204ec001041d 0x41e840a38002 0x2a600083d2814f 0xfc2055c00107cd) (w 0x420040ad8002 0x2c60008412815f 0xb7a059c0010861 0x422e40b98002))) (q (q (w 0x2f6000845e8177 0x11da05fc00106cd 0x427440c38002 0x31e0008168818b) (w 0x14d2064c0010a41 0x404d40cb8002 0x33600080ec8137 0x15ba068c0010acd)) (q (w 0x421140d38002 0x2d600080b481ab 0x2a06cc00101cd 0x42c9400b8002) (w 0x386000859881bb 0x522071c00108a5 0x414740e58002 0x36e00080da81cf))))))) (q (q (q (q (q (q (w 0x1602076c0010b99 0x423f40ef8002 0x3d6000830681e3 0x97a07bc00113dd) (w 0x42ba40fb8002 0x37e00080de81ff 0x7aa04ac0010129 0x41cd41018002)) (q (w 0x41e00081e8820b 0xba074c00101d1 0x40f1402f8002 0x42e00083e48213) (w 0x6a087c00104d1 0x42bf401b8002 0x45e00085fe822b 0x9e2092c0010429))) (q (q (w 0x4132412b8002 0x4be00085be825b 0x47a098c00104e9 0x4124411f8002) (w 0x600080528267 0x43c27c8c170065 0x21f40808079005a 0xce2c1803d10e2)) (q (w 0x1922029c0410892 0x343209ec5a90086 0x4f409fc89701fe 0xf4029887d10e2) (w 0x14e02084491132 0x225c07dc63301f5 0x21f4094889b028b 0x10401e844900a6)))) (q (q (q (w 0x51e01e887c80a7 0x1b3420680110901 0x83414387250c4a 0x842fd82b9007e) (w 0x161c4bf82f104b2 0x1c7c3bb88af1196 0x17842ef87590e92 0x1f243df87bd0f3e)) (q (w 0x192432e83770752 0x1c2d484ab08ae 0x165c3594011840a 0x7e102801e8043) (w 0x182c05c8c3719d9 0x40403c84e1010a 0x12ac019403f805a 0x19dc020803f112e))) (q (q (w 0x4f444d403380a6 0xfe01880070022 0x23440068065026d 0x71404cc14b0132) (w 0x8409ec8210173 0xe7c1bb804d10e2 0x81401f889701fe 0x1e4029887d0066)) (q (w 0x10da019c041007a 0xc042fe83390692 0x6ac4e7403d8832 0xe8a01fc4db0696) (w 0x37c2618293105e 0x14a45dd83a2809b 0x132029c1cb021a 0x20844f687ef105a))))) (q (q (q (q (w 0x13d40e5807d00a6 0x100c32d8bb8809b 0x1e4282851f0d3a 0x3e4093405399d2) (w 0x12ac0b8887080fb 0x223c0138897000e 0xc40208033028e 0x574433403390aa)) (q (w 0x21cc003887681f3 0x4ac1428136824f 0x51e01680df0396 0x761d180670039) (w 0x1e405d810f0019 0x47c019830b0202 0x27c44b41018066 0xcc020810104ba))) (q (q (w 0xdf458482fc813f 0x3dc373410186d6 0x1062038040821f 0x30940294149912e) (w 0xdac006808b192a 0x4096810b19de 0x1ec03c80bb01ea 0x1ef446580330c8a)) (q (w 0x223c44c85a90c92 0x27c0a480330016 0x14e44b8121112e 0x2ec07a8cef1929) (w 0x486019864500f6 0xcc04f800b0071 0xdac35681208073 0x1e407a8001025a)))) (q (q (q (w 0xe601c80330c8a 0x37c4a2834b02b5 0x259400080b506d6 0x3a403c80bb01ea) (w 0xe405b85a90c8a 0x27c019800b0922 0x2e5c405400b80a6 0x43c00588968073)) (q (w 0xc4034400b8066 0xea029c00b10e2 0x1e407c80f508c2 0x21c4074807b0062) (w 0x172034c0330016 0x1a203cc33301be 0x2c43880531966 0x14c639803280a7))) (q (q (w 0x2e005887080a7 0x12a443e80c71045 0x31c02040698956 0xcc0188867102e) (w 0x1a4019403180a6 0x31cc005803100a6 0x7e406d400b8066 0x29c0a9824f0646)) (q (w 0x34a018c00b015e 0x10c19986f3005a 0x192453485c71132 0x223c53b8abd0602) (w 0x144c1d78a931846 0x20841bb80870366 0x221c42a88970d86 0x21c4005869700ee)))))) (q (q (q (q (q (w 0x201a019c86510fa 0x11b405688f30056 0x26b40168003021a 0x1061bb88990cba) (w 0x104002c0d90009 0x18430780aa8083 0x1dc06c8133021a 0x10602080538016)) (q (w 0x6f401580230269 0x16ac00288990052 0x3640868053005a 0x1dc236804110a2) (w 0x1fc2002c8650016 0x7c3a88ad715b6 0x128444883c90b4e 0x14c55d802d13b6))) (q (q (w 0xddc06c8133021a 0x1442b88671112 0x21f401988710016 0x464666818c800b) (w 0x2c0c06c800d0916 0x1a5c03b8645015a 0x2bf2011c86508da 0x167c1048ac312ee)) (q (w 0x1dc08e86451282 0x8e011886508da 0x1dc036810700b1 0x21c401180048053) (w 0x8e32281d6800b 0x1644b84070009 0x4e403280670019 0x47c185811300e6)))) (q (q (q (w 0xca408482528057 0x3403280a700be 0x16dc06e4033822e 0x191407a810b1642) (w 0x2d407184a08083 0x14e03a864501ea 0x196322807b0201 0x34036810700bd)) (q (w 0x18dc097406981aa 0x21e002887100db 0x1a5c07f86c1152d 0x5e0028017000a) (w 0x3cc1e4835305e1 0x27e10284a3093e 0x1a5c5a080ff0009 0x29e002863700de))) (q (q (w 0x74c52a82050029 0x31441081c910aa 0x3fc02480e7017a 0x29c443888f0b4e) (w 0x2c0438005004e 0x48c1ef84bc8093 0x27402e800d123a 0x176082809f0c36)) (q (w 0x17c11e80550bb1 0x1560058067013a 0xf1c155824d17e5 0x2bac27f8055001a) (w 0x33ec199810500ba 0x5c34b88210a26 0x6e444385630b46 0x8141bb80e71012))))) (q (q (q (q (w 0x1bc31b8655111e 0x2c0438005004e 0x7c283874c802f 0x262c3a8805b1196) (w 0x101452a87ef0756 0x330c00b80610386 0x168c1bb82050b36 0x221c34b86530d82)) (q (w 0x20240dc8027111e 0x12407f865501ce 0x140378637010e 0x281c0fc40178016) (w 0x22c03381970106 0x408580ab0082 0x5c42a807b0226 0x3fc32986c101ce))) (q (q (w 0x18dc043806f0d2e 0x250a002c00b000a 0x5e1bb89f916e6 0x21f200fc113017d) (w 0x19c09c4005800a 0x1ebc0a1891d07de 0x144384049821a 0x1562568896800b)) (q (w 0x1a1c03f405b800a 0x13ac065860d0186 0x226418b80810c62 0x14248805b00a2) (w 0x14248805110ca 0x19dc067805a80a3 0x146002898700a2 0x271a02ec1bd0131)))) (q (q (q (w 0xbc44bf8495011a 0xb12030c20506ee 0x25203fc665066e 0x332041c98902ea) (w 0x2c44340878016 0x25604481f8811b 0x178c245861b01c2 0x74c53540998016)) (q (w 0xccc3ef805f0a0e 0x289467d87490f1a 0x169c102801700c2 0x20f4214888f0ac6) (w 0x9c28580ff0132 0x5a02fc37700de 0x17c14e888f0b4e 0x1fc046802701fe))) (q (q (w 0x21c40481b906ee 0x1a1c04c40178a16 0xb6c42a8d01022a 0x226403780d9002e) (w 0x5e02d8051000a 0x17e07f80c313b9 0x1834133809303f1 0x3fc4ee80b100be)) (q (w 0x18202fc00b01b2 0x168c443888f0ac6 0xda43ef874900be 0x340202fc00b004e) (w 0x1a5c02f806f0d82 0x16c02880050a16 0x1200bc0170cee 0x225a002c017130e)))))))) (q (q (q (q (q (q (w 0x17b444540178452 0x5aa028c00b1112 0x1443e405b8a46 0x17e0818136800b) (w 0x21c2030c5a50281 0x13a03fc0050096 0x13e01680c90396 0x1a4409d855111f9)) (q (w 0x414006811100c6 0x20245398333022e 0x1ef4465837700ea 0x14027802d0c92) (w 0x4ec51580a4809f 0xb40e2810d0166 0x21c0278820810f 0x25a027c899000a))) (q (q (w 0x234002804f0b4a 0xe8c2f98aa4809f 0x3e2d5800f03b6 0xcdc14e807d0e49) (w 0xddc539870d068e 0x1f632487c90e92 0x1f441085290039 0x219440987ef001e)) (q (w 0x10c447804d1012 0x1f243ac8377000a 0x1ef446587bf0f1a 0x13c04685ab0c92) (w 0x3e438889900fe 0x19c2a8870b0019 0x14c06e864d0116 0x42c00f812d01c6)))) (q (q (q (w 0x2154322811301ea 0x3c03a80050d2e 0x2062006c89910e2 0x184489400f8172) (w 0x2b342198517007a 0xdf43b985fd0602 0x2bc43de88cb0f1a 0x22bc57687c90eb2)) (q (w 0x23432e86490f7e 0x494404400f801e 0x2084432803f003b 0x215200fc005010e) (w 0x1fc438801f0056 0xd4376401f801a 0x8cc117897f0026 0x9f414e81ff0312))) (q (q (w 0x4e1b4803d004a 0x1d243ac83770006 0x22bc57687c90e3e 0x232c006865d0f7e) (w 0x2342d586490f7a 0x14142c185b48007 0xbfc1b58301007a 0x3d421a80010216)) (q (w 0x1ec07486450226 0x16ac32487c90eb2 0x340018855011a 0x440094003803e) (w 0x1c7c3a4875906ee 0x1efc4578aed0f92 0x1ef4465800d0cba 0x23400f85ab0c92))))) (q (q (q (q (w 0x4603f800310ba 0xc4c07480f5001d 0x7c2d580030022 0x3403f808d000a) (w 0x1409f88988007 0x273c26380ae801b 0xd2c0d58867001f 0x51c411880b007e)) (q (w 0x2192008c005010e 0xfc1a581ab001e 0x208400d812b1012 0xb4008806f01a2) (w 0x2192007c005010e 0x202c01180e9148a 0x21c0a3882310ae 0x34007806d000a))) (q (q (w 0x208401f8808801f 0x39c43281c50396 0x1444b80ff0096 0x37c62c4011801a) (w 0x3d403288670072 0x215c07480090226 0x102004c0050d2e 0x215408980e70aa6)) (q (w 0x4400480a901fe 0x21c4002800d001e 0xe7401940038006 0x47c32280010216) (w 0x71406c805e8013 0x3e1a581e4801b 0x232c1b485190031 0x2342d586490f7a)))) (q (q (q (w 0x25402c40118006 0x3c40440138016 0x342b580199042 0x1dc00b8011005a) (w 0x225c255886501b2 0x2082008c003000a 0x31c01784610552 0x4442a807b01ea)) (q (w 0x12ac4328077002e 0x460018005112e 0x13742b580b90031 0x44037800301fe) (w 0x8140924019800a 0x1400780211012 0x11240088027111e 0xddc001801910ca))) (q (q (w 0x4400280ff027a 0xec03c88088037 0x21401b8821001e 0x2194224806f000a) (w 0x3dc03d80030032 0x6c42a863901d2 0x15ac40240038022 0xdd42568c9710f2)) (q (w 0x46c446800700ee 0x2daa002c0030016 0x1c74002881d0172 0x3040288583005a) (w 0x2c444811b111a 0x1600588510006 0x3e0018129112d 0x310409c4011802e)))))) (q (q (q (q (q (w 0x18c06c80d30562 0xc01680690142 0x41c0708092802f 0x364039813912c2) (w 0x6e04384068033 0x6cc4a28333002d 0x284016801906ea 0x12bc07c40178006)) (q (w 0x19243e48749002e 0x5e00180050b4a 0xd2c53980b901ad 0xc016812502b6) (w 0x1694050801701d6 0x225c00180050022 0x6616b80a2802f 0x5c256812510f9))) (q (q (w 0xdd464b8808803f 0xb400688208043 0x12b443e85a50042 0x12ac07c8011003e) (w 0x21540018005002e 0x29744d64005912e 0x259417940178696 0x364014808910ee)) (q (w 0xc2c03d80770046 0x6c004401f8006 0x7c07c8007024e 0x2d2004c0030616) (w 0xa406c89650aee 0xc185807b00ee 0x6c25580f88037 0xc00280098012)))) (q (q (q (w 0xc44d4005912e 0x7e00181288037 0x76256801d10f9 0x226438e8021103d) (w 0x3122010c00b0122 0x100c64780210a02 0xb407680ef001a 0x740ac85ef00e6)) (q (w 0x3122006c007000a 0x3b40778403191e 0x140403984ad10fa 0x7c002800d10a6) (w 0x62006c01b000e 0x3444b40198bd6 0x260018009001b 0x2594035821b022d))) (q (q (w 0x227c1c581090616 0x224410b8b0518fe 0x24006830b00f6 0x4ba001c003000a) (w 0xe001801b0c66 0x44319899701e1 0x7fc02240058036 0xad2004c00306e6)) (q (w 0x19f432f89130a12 0x22bc3c385c9067e 0xa943a9875706b2 0x6e456c834b064a) (w 0x5a006c00309ae 0x460dc837501fa 0x3e007805510f9 0x2b45ce80310555))))) (q (q (q (q (w 0x5e001846d0032 0x29540e4807115b9 0x28fc1ba81b313f2 0x66001805d1042) (w 0x24008800d0c0d 0x2c44380191012 0x3fc00b887110aa 0x9c319887d111e)) (q (w 0x6c4328005001e 0x2d40898870800b 0x18fc03b80d901ea 0x1400d88650bde) (w 0x20c0094009912e 0x26c04081150262 0x1ec004802701ee 0x6c4328077000a))) (q (q (w 0x1f344ec40058006 0x72c07780ed191e 0x3606088708013 0x2f1c1e6805b11a1) (w 0x1d6419287ef00e2 0xd2c53987c91042 0x215451e88090c92 0x100c00680911132)) (q (w 0x2407780d901da 0x6c0608647000a 0xaba005c00b0006 0x23c1c581310aae) (w 0x4c044805712b6 0x1ec07a80e5005e 0x36403b80c10016 0x1400d85470012)))) (q (q (q (w 0x6c00281450006 0x2623d800590ca 0x2400d8007112d 0x27c0e980e0800f) (w 0xc1028375002a 0x37c0e48a551042 0x34402480e70b46 0x158c003863701fe)) (q (w 0x11c40440098006 0x2084005c003040a 0x18dc06880490012 0x1c07f8c5b1132) (w 0x1c013888f0036 0x26046885510fa 0x29544fc8b731315 0xdd400580df0392))) (q (q (w 0x8140d4800701fe 0x9c410888f0006 0x14ec42a887d000e 0x168c44c80e70012) (w 0x1c07f80d118b6 0x1a9c02040098036 0x18dc05481130002 0x6c00380090006)) (q (w 0x6003801b01f6 0x140008d1310e1 0x1c07d801a8003 0x2) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h56 h58 h59 h64 h76 h100 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2752736 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3951,(R u1 Z3 1),(R u1 Z3 1)⟩,Z943,(R u101 Z1895 101),(R u121 Z2931 121)⟩,⟨⟨Z293,Z4139,Z293,Z293⟩,(R u21 Z1144 21),(R Z2142 u58 58),Z3197⟩,⟨(R Z534 u12 12),Z1392,Z2379,Z3456⟩,⟨Z721,Z1570,Z2593,Z3729⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3977 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z983 u81 81),(R u101 Z1939 101),(R u121 Z2974 121)⟩,⟨⟨Z403,Z4167,Z403,Z403⟩,(R u32 Z1193 32),(R Z2218 u108 108),Z3239⟩,⟨Z564,(R u85 Z1475 85),Z2411,Z3517⟩,⟨Z773,(R u32 Z1614 32),Z2646,Z3797⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4043,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1039,(R u101 Z1996 101),(R u121 Z3039 121)⟩,⟨Z455,(R u121 Z1274 121),(R u101 Z2317 101),(R (R Z3314 u96 96) u120 120)⟩,⟨Z619,(R u32 Z1511 32),Z2432,Z3574⟩,⟨Z807,(R u100 Z1754 100),(R u100 Z2689 100),Z3860⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4116,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1104 85),(R Z2061 u120 120),(R u57 Z3112 57)⟩,⟨(R u76 Z498 76),Z1337,Z2358,Z3341⟩,⟨Z684,(R Z1547 u96 96),(R Z2487 u108 108),Z3639⟩,⟨(R Z906 u17 17),Z1810,Z2824,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3957 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,Z954,(R u37 Z1907 37),(R u121 Z2935 121)⟩,⟨⟨Z331,Z4145,Z331,Z331⟩,(R u85 Z1157 85),(R Z2165 u108 108),Z3204⟩,⟨(R u76 Z543 76),Z1424,Z2387,Z3488⟩,⟨Z731,Z1591,Z2607,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4017,(R u65 Z68 65),(R u65 Z68 65)⟩,Z990,Z1958,(R u121 Z2978 121)⟩,⟨(R u1 Z408 1),Z1214,(R u44 Z2224 44),Z3252⟩,⟨(R u76 Z597 76),(R u85 Z1487 85),Z2415,Z3524⟩,⟨Z777,(R (R u32 Z1630 32) u64 64),Z2656,Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4049,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1046 21),Z2009,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨Z476,Z1288,Z2330,Z3318⟩,⟨Z647,(R u32 Z1515 32),Z2439,Z3579⟩,⟨(R u76 Z814 76),Z1765,Z2770,Z3864⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4123,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1108 85),(R u57 Z2080 57),(R u121 Z3132 121)⟩,⟨Z502,Z1341,Z2365,Z3408⟩,⟨Z694,(R Z1552 u96 96),Z2554,Z3649⟩,⟨Z923,(R u100 Z1848 100),Z2850,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3963,(R u1 Z37 1),(R u1 Z37 1)⟩,Z967,(R u37 Z1913 37),(R u121 Z2939 121)⟩,⟨⟨Z343,Z4151,Z343,Z343⟩,(R u85 Z1167 85),Z2170,Z3208⟩,⟨(R u76 Z547 76),(R u76 Z1434 76),Z2391,Z3500⟩,⟨Z749,Z1597,(R Z2619 u59 59),Z3780⟩⟩,⟨⟨⟨Z87,(R (R Z4030 u56 56) u120 120),Z87,Z87⟩,(R Z1013 u28 28),(R u37 Z1970 37),(R u121 Z2982 121)⟩,⟨(R u65 Z437 65),Z1235,(R u44 (R (R Z2245 u12 12) u36 36) 44),Z3261⟩,⟨(R u76 Z605 76),Z1496,Z2420,Z3547⟩,⟨Z786,Z1729,(R (R Z2673 u36 36) u56 56),Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4057,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1066 85),(R (R Z2034 u36 36) u56 56),Z3100⟩,⟨(R u76 Z486 76),(R (R Z1312 u28 28) u58 58),Z2341,Z3323⟩,⟨(R Z665 u69 69),Z1519,Z2465,Z3614⟩,⟨(R Z827 u96 96),(R u100 Z1796 100),Z2796,Z3874⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z4129 u56 56) u120 120),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u21 Z1130 21),(R u121 Z2100 121),(R u121 Z3144 121)⟩,⟨Z510,(R (R Z1366 u28 28) u59 59),Z2369,Z3427⟩,⟨Z700,(R u32 Z1557 32),(R Z2567 u58 58),Z3668⟩,⟨Z927,(R (R u100 Z1865 100) u108 108),(R (R Z2856 u117 117) u120 120),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3971,(R u1 Z44 1),(R u1 Z44 1)⟩,Z972,(R u101 Z1935 101),(R u121 Z2943 121)⟩,⟨⟨Z399,(R (R Z4163 u56 56) u120 120),Z399,Z399⟩,(R u85 Z1171 85),Z2188,(R (R Z3232 u59 59) u64 64)⟩,⟨Z554,(R Z1442 u96 96),Z2399,Z3509⟩,⟨Z764,(R Z1601 u96 96),Z2642,Z3787⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4034,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1031,(R u101 Z1986 101),(R u121 Z3029 121)⟩,⟨(R u65 Z446 65),(R u57 Z1248 57),(R u101 Z2310 101),Z3293⟩,⟨(R (R u76 Z615 76) u108 108),(R u32 Z1504 32),Z2426,Z3568⟩,⟨(R u32 Z793 32),(R u100 Z1750 100),Z2682,Z3841⟩⟩,⟨⟨⟨Z141,Z4063,Z141,Z141⟩,(R u21 Z1080 21),(R u100 Z2048 100),(R Z3104 u108 108)⟩,⟨Z492,Z1325,Z2346,Z3328⟩,⟨Z671,Z1543,(R Z2482 u108 108),Z3619⟩,⟨Z898,(R u100 Z1800 100),(R (R Z2802 u117 117) u120 120),Z3880⟩⟩,⟨⟨⟨Z284,Z4133,Z284,Z284⟩,(R u21 Z1140 21),(R Z2112 u97 97),(R (R Z3179 u58 58) u64 64)⟩,⟨Z529,Z1388,Z2373,Z3446⟩,⟨Z717,(R u32 Z1561 32),Z2589,Z3716⟩,⟨(R Z932 u81 81),(R (R u100 Z1870 100) u108 108),(R u57 Z2927 57),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3952,(R u1 Z5 1),(R u1 Z5 1)⟩,Z944,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2932 121)⟩,⟨⟨(R Z298 u69 69),Z4140,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1145 21),Z2150,Z3198⟩,⟨(R u76 Z539 76),Z1393,Z2380,Z3460⟩,⟨Z722,Z1571,Z2594,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3978,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z985 u81 81),(R u101 Z1940 101),(R u121 Z2975 121)⟩,⟨Z404,(R u32 Z1196 32),(R Z2219 u108 108),Z3245⟩,⟨(R u76 Z592 76),(R u85 Z1481 85),Z2412,Z3519⟩,⟨Z774,(R u32 (R Z1627 u28 28) 32),Z2647,Z3799⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4046 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1040,(R u101 Z1997 101),(R u121 Z3040 121)⟩,⟨Z459,(R u121 Z1277 121),(R u101 Z2320 101),(R (R Z3315 u96 96) u120 120)⟩,⟨Z622,(R u32 Z1512 32),Z2433,Z3575⟩,⟨(R u76 Z808 76),Z1755,(R u100 Z2693 100),Z3861⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4117,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1105 85),(R u57 Z2067 57),(R u57 Z3117 57)⟩,⟨(R u76 Z499 76),Z1338,Z2359,Z3351⟩,⟨Z687,(R Z1548 u96 96),(R u57 Z2490 57),Z3641⟩,⟨Z920,Z1811,(R (R Z2829 u53 53) u56 56),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3958,(R u65 Z25 65),(R u65 Z25 65)⟩,Z956,(R u37 Z1908 37),(R u121 Z2936 121)⟩,⟨⟨Z332,Z4146,Z332,Z332⟩,(R u85 Z1158 85),(R Z2166 u108 108),Z3205⟩,⟨(R u76 Z544 76),(R u76 Z1428 76),Z2388,Z3489⟩,⟨Z745,Z1592,(R Z2615 u59 59),Z3775⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4018,(R u65 Z69 65),(R u65 Z69 65)⟩,Z993,(R u37 Z1959 37),(R u121 Z2979 121)⟩,⟨(R u1 Z411 1),Z1220,(R u44 Z2226 44),Z3258⟩,⟨(R u76 Z599 76),(R u85 Z1488 85),Z2416,Z3525⟩,⟨(R u32 Z780 32),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2662,Z3818⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4054,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2011,Z3091⟩,⟨Z478,Z1305,Z2335,Z3319⟩,⟨Z648,(R u32 Z1516 32),(R u44 Z2442 44),Z3589⟩,⟨(R u76 Z816 76),Z1782,Z2771,Z3866⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4124,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1109 85),(R u57 Z2083 57),(R u121 Z3137 121)⟩,⟨Z503,(R (R Z1363 u28 28) u59 59),Z2366,Z3412⟩,⟨Z695,Z1553,(R Z2562 u58 58),Z3661⟩,⟨Z924,(R u100 Z1850 100),Z2851,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3964,(R u1 Z38 1),(R u1 Z38 1)⟩,Z968,(R u101 Z1932 101),(R u121 Z2940 121)⟩,⟨⟨(R Z349 u69 69),Z4152,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1168 85),(R u44 Z2177 44),Z3209⟩,⟨(R u76 Z548 76),Z1435,Z2392,Z3501⟩,⟨Z751,Z1598,Z2630,Z3783⟩⟩,⟨⟨⟨Z88,Z4031,Z88,Z88⟩,(R Z1014 u28 28),(R u37 Z1972 37),(R u121 Z3026 121)⟩,⟨(R u65 Z440 65),(R u57 Z1239 57),(R u44 (R (R Z2247 u12 12) u36 36) 44),Z3262⟩,⟨(R u76 Z612 76),Z1500,Z2421,Z3563⟩,⟨(R u32 Z787 32),Z1732,Z2675,Z3825⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4058,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u100 Z2042 100),(R Z3101 u108 108)⟩,⟨(R u76 Z488 76),(R Z1313 u58 58),Z2342,Z3325⟩,⟨(R Z668 u69 69),Z1532,Z2471,Z3615⟩,⟨Z883,(R u100 Z1797 100),Z2797,Z3875⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4130,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u21 Z1131 21),(R u121 Z2102 121),(R u121 Z3150 121)⟩,⟨Z512,Z1372,Z2370,Z3428⟩,⟨Z709,(R u32 Z1558 32),Z2579,Z3670⟩,⟨Z928,(R (R u100 Z1866 100) u108 108),(R u57 Z2923 57),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3972,(R u1 Z45 1),(R u1 Z45 1)⟩,Z980,(R u101 Z1936 101),(R u121 Z2944 121)⟩,⟨⟨Z400,(R (R Z4164 u56 56) u120 120),Z400,Z400⟩,Z1182,(R Z2196 u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨Z556,(R u21 Z1449 21),Z2401,Z3510⟩,⟨Z767,(R Z1602 u96 96),Z2643,Z3789⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4039,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1036,(R u101 Z1987 101),(R u121 Z3036 121)⟩,⟨(R u65 Z447 65),(R u57 Z1251 57),(R u101 Z2311 101),Z3296⟩,⟨(R (R u76 Z616 76) u108 108),Z1506,Z2427,Z3569⟩,⟨(R u32 Z797 32),(R u100 Z1751 100),(R u100 Z2683 100),Z3854⟩⟩,⟨⟨⟨Z147,Z4064,Z147,Z147⟩,(R u21 Z1081 21),(R u100 Z2050 100),Z3105⟩,⟨Z495,Z1328,Z2348,Z3331⟩,⟨Z672,Z1544,(R Z2483 u108 108),Z3620⟩,⟨Z899,(R u100 Z1801 100),(R (R Z2803 u117 117) u120 120),Z3881⟩⟩,⟨⟨⟨Z287,Z4134,Z287,Z287⟩,(R u21 Z1141 21),Z2117,(R (R Z3180 u58 58) u64 64)⟩,⟨Z530,Z1389,Z2374,Z3449⟩,⟨Z718,(R u32 Z1562 32),Z2590,Z3725⟩,⟨(R Z934 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2928 57),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3953,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z945,Z1905,(R u121 Z2933 121)⟩,⟨⟨Z305,Z4141,Z305,Z305⟩,Z1154,Z2161,Z3199⟩,⟨(R u76 Z541 76),Z1422,Z2382,Z3465⟩,⟨Z723,Z1572,Z2601,Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3979,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z988 u81 81),(R u101 Z1941 101),(R u121 Z2976 121)⟩,⟨Z405,(R u32 Z1199 32),(R Z2220 u108 108),Z3246⟩,⟨(R u76 Z594 76),(R u85 Z1482 85),Z2413,Z3521⟩,⟨Z775,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2649,Z3810⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4047,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1041,(R u101 Z1998 101),(R u121 Z3041 121)⟩,⟨Z465,(R u121 Z1280 121),Z2325,(R (R Z3316 u96 96) u120 120)⟩,⟨(R Z643 u5 5),(R u32 Z1513 32),Z2434,Z3577⟩,⟨(R u76 Z810 76),Z1758,(R Z2695 u120 120),Z3862⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R (R Z4120 u56 56) u120 120),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u85 Z1106 85),(R u57 Z2070 57),(R u57 Z3118 57)⟩,⟨(R u76 Z500 76),Z1339,Z2361,Z3352⟩,⟨Z690,(R Z1549 u96 96),(R u121 Z2516 121),Z3644⟩,⟨Z921,(R Z1817 u97 97),(R (R Z2830 u53 53) u56 56),Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3959,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z957 u17 17),(R u37 Z1910 37),(R u121 Z2937 121)⟩,⟨⟨Z334,Z4147,Z334,Z334⟩,(R u85 Z1159 85),(R Z2167 u108 108),Z3206⟩,⟨(R u76 Z545 76),Z1429,Z2389,Z3493⟩,⟨Z747,Z1595,(R Z2616 u59 59),Z3776⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4023,(R u65 Z70 65),(R u65 Z70 65)⟩,Z996,(R u37 Z1961 37),(R u121 Z2980 121)⟩,⟨Z429,(R (R Z1230 u96 96) u120 120),(R u44 Z2229 44),Z3259⟩,⟨(R u76 Z602 76),(R u85 Z1490 85),Z2417,Z3540⟩,⟨Z781,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R Z2668 u36 36) u56 56),Z3820⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4055,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1060 85),Z2020,Z3096⟩,⟨Z479,(R (R Z1310 u28 28) u58 58),Z2339,Z3321⟩,⟨Z651,Z1517,(R u44 Z2448 44),Z3596⟩,⟨Z818,Z1785,(R (R Z2776 u53 53) u56 56),Z3868⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4125,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u85 Z1111 85),(R u121 Z2093 121),(R u121 Z3138 121)⟩,⟨Z504,(R (R Z1364 u28 28) u59 59),Z2367,Z3424⟩,⟨Z697,(R u32 Z1554 32),(R Z2563 u58 58),Z3663⟩,⟨Z925,(R u100 Z1851 100),(R (R Z2853 u117 117) u120 120),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3965,(R u1 Z39 1),(R u1 Z39 1)⟩,Z970,(R u101 Z1933 101),(R u121 Z2941 121)⟩,⟨⟨(R Z352 u69 69),Z4153,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1169 85),(R u44 Z2179 44),Z3210⟩,⟨Z550,(R u76 Z1436 76),Z2394,Z3505⟩,⟨Z756,Z1599,Z2639,Z3784⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4032,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1015 u28 28),(R u37 Z1974 37),(R u121 Z3027 121)⟩,⟨(R u65 Z441 65),(R u57 Z1242 57),(R u37 Z2278 37),Z3263⟩,⟨(R (R u76 Z613 76) u108 108),(R u32 Z1501 32),Z2424,Z3564⟩,⟨(R u32 Z791 32),(R (R Z1734 u33 33) u36 36),(R u100 Z2676 100),Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4061 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1077 21),(R u100 Z2044 100),(R Z3102 u108 108)⟩,⟨(R u76 Z489 76),(R (R Z1314 u28 28) u58 58),Z2344,Z3326⟩,⟨(R Z669 u69 69),Z1533,Z2475,Z3616⟩,⟨Z894,(R u100 Z1798 100),Z2798,Z3876⟩⟩,⟨⟨⟨Z247,Z4131,Z247,Z247⟩,(R u21 Z1132 21),(R u121 Z2106 121),(R Z3155 u117 117)⟩,⟨Z524,Z1375,Z2371,Z3441⟩,⟨Z713,(R u32 Z1559 32),Z2580,Z3689⟩,⟨Z929,(R (R u100 Z1868 100) u108 108),(R u57 Z2924 57),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3973,(R u65 Z62 65),(R u65 Z62 65)⟩,Z981,(R u101 Z1937 101),(R u121 Z2945 121)⟩,⟨⟨Z401,Z4165,Z401,Z401⟩,(R u32 Z1187 32),Z2214,(R (R Z3234 u59 59) u64 64)⟩,⟨Z557,(R u21 Z1462 21),Z2402,Z3512⟩,⟨Z771,(R Z1603 u96 96),Z2644,Z3792⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4041,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1037,(R u101 Z1988 101),(R u121 Z3037 121)⟩,⟨(R u65 Z449 65),(R u121 Z1265 121),(R u101 Z2313 101),Z3302⟩,⟨(R (R u76 Z617 76) u108 108),Z1507,Z2428,Z3570⟩,⟨(R u76 Z804 76),(R u100 Z1752 100),(R u100 Z2687 100),Z3858⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4114,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u21 Z1083 21),Z2052,(R u57 Z3106 57)⟩,⟨(R u76 Z496 76),Z1335,Z2349,Z3337⟩,⟨Z675,Z1545,(R Z2484 u108 108),Z3632⟩,⟨Z901,Z1808,Z2806,Z3883⟩⟩,⟨⟨⟨Z288,(R (R Z4137 u56 56) u120 120),Z288,Z288⟩,(R u21 Z1142 21),(R u44 Z2130 44),(R (R Z3181 u58 58) u64 64)⟩,⟨Z531,Z1390,Z2375,Z3452⟩,⟨Z719,(R u32 Z1563 32),Z2591,Z3726⟩,⟨Z936,(R u101 Z1889 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3954,(R u65 Z19 65),(R u65 Z19 65)⟩,Z946,(R u37 Z1906 37),(R u121 Z2934 121)⟩,⟨⟨(R Z323 u5 5),(R (R Z4144 u56 56) u120 120),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1156 85),(R Z2164 u108 108),Z3200⟩,⟨(R u76 Z542 76),(R u76 Z1423 76),Z2385,Z3467⟩,⟨Z724,Z1573,Z2606,Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3980,(R u65 Z67 65),(R u65 Z67 65)⟩,Z989,Z1957,(R u121 Z2977 121)⟩,⟨Z406,(R Z1205 u56 56),(R Z2221 u108 108),Z3247⟩,⟨(R u76 Z596 76),(R u85 Z1484 85),Z2414,Z3522⟩,⟨Z776,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2651,Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4048,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1044 21),(R u101 Z2000 101),Z3052⟩,⟨Z469,(R Z1282 u81 81),Z2329,Z3317⟩,⟨Z645,(R u32 Z1514 32),Z2435,Z3578⟩,⟨Z812,(R Z1763 u97 97),Z2753,Z3863⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4121,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1107 85),(R u57 Z2074 57),(R u57 Z3124 57)⟩,⟨(R u76 Z501 76),Z1340,Z2362,Z3385⟩,⟨Z692,(R Z1550 u96 96),Z2541,Z3645⟩,⟨Z922,(R u100 Z1845 100),Z2849,Z3907⟩⟩⟩,⟨⟨⟨⟨Z35,Z3960,Z35,Z35⟩,(R Z959 u17 17),(R u37 Z1911 37),(R u121 Z2938 121)⟩,⟨⟨Z335,(R (R Z4150 u56 56) u120 120),Z335,Z335⟩,(R u85 Z1166 85),(R Z2169 u108 108),Z3207⟩,⟨(R u76 Z546 76),(R u76 Z1430 76),Z2390,Z3495⟩,⟨Z748,Z1596,(R Z2618 u59 59),Z3778⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4024,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1011 u28 28),(R u37 Z1969 37),(R u121 Z2981 121)⟩,⟨(R u65 Z434 65),(R (R Z1232 u96 96) u120 120),(R u44 Z2235 44),Z3260⟩,⟨(R u76 Z603 76),(R u85 Z1493 85),Z2418,Z3546⟩,⟨(R u32 Z785 32),Z1712,(R (R Z2672 u36 36) u56 56),Z3821⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4056,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1062 85),Z2026,(R Z3099 u108 108)⟩,⟨(R Z481 u12 12),(R (R Z1311 u28 28) u58 58),Z2340,Z3322⟩,⟨Z657,Z1518,(R Z2459 u64 64),Z3613⟩,⟨(R u76 Z821 76),(R (R Z1787 u33 33) u36 36),(R (R Z2777 u53 53) u56 56),Z3873⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4126,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1112 85),(R u121 Z2096 121),(R u121 Z3143 121)⟩,⟨Z505,(R (R Z1365 u28 28) u59 59),Z2368,Z3425⟩,⟨Z698,(R u32 Z1556 32),(R Z2565 u58 58),Z3665⟩,⟨Z926,(R u100 Z1854 100),(R (R Z2855 u117 117) u120 120),(R (R Z3914 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3970,(R u1 Z43 1),(R u1 Z43 1)⟩,Z971,(R u101 Z1934 101),(R u121 Z2942 121)⟩,⟨⟨Z392,(R (R Z4162 u56 56) u120 120),Z392,Z392⟩,(R u85 Z1170 85),Z2185,Z3211⟩,⟨Z551,(R u76 Z1440 76),Z2398,Z3508⟩,⟨Z760,(R Z1600 u96 96),Z2641,Z3786⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4033,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1025,(R u101 Z1985 101),(R u121 Z3028 121)⟩,⟨(R u65 Z443 65),(R u57 Z1245 57),(R u101 Z2304 101),Z3291⟩,⟨(R (R u76 Z614 76) u108 108),(R u32 Z1503 32),Z2425,Z3566⟩,⟨Z792,(R u100 Z1749 100),(R u100 Z2681 100),Z3833⟩⟩,⟨⟨⟨Z139,Z4062,Z139,Z139⟩,(R u21 Z1078 21),Z2046,(R Z3103 u108 108)⟩,⟨Z491,Z1317,Z2345,Z3327⟩,⟨(R Z670 u69 69),Z1536,Z2477,Z3618⟩,⟨Z897,(R u100 Z1799 100),Z2799,Z3879⟩⟩,⟨⟨⟨Z258,Z4132,Z258,Z258⟩,(R u21 Z1133 21),(R u121 Z2109 121),Z3158⟩,⟨Z528,Z1384,Z2372,Z3445⟩,⟨Z715,(R u32 Z1560 32),Z2588,Z3708⟩,⟨(R Z930 u81 81),(R (R u100 Z1869 100) u108 108),(R u57 Z2925 57),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3974,(R u65 Z63 65),(R u65 Z63 65)⟩,Z982,(R u101 Z1938 101),(R u121 Z2973 121)⟩,⟨⟨Z402,Z4166,Z402,Z402⟩,(R u32 Z1190 32),(R Z2217 u108 108),(R (R Z3236 u59 59) u64 64)⟩,⟨Z558,Z1470,Z2409,Z3515⟩,⟨Z772,(R Z1604 u96 96),Z2645,Z3793⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4042,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1038,(R u101 Z1995 101),(R u121 Z3038 121)⟩,⟨(R u65 Z450 65),(R u121 Z1271 121),(R u101 Z2316 101),(R (R Z3312 u96 96) u120 120)⟩,⟨Z618,Z1510,Z2431,Z3572⟩,⟨Z805,(R u100 Z1753 100),Z2688,Z3859⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4115,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1103 85),(R u100 Z2055 100),(R u57 Z3111 57)⟩,⟨(R u76 Z497 76),Z1336,Z2356,Z3339⟩,⟨Z678,Z1546,(R Z2486 u108 108),Z3635⟩,⟨Z903,Z1809,Z2823,Z3886⟩⟩,⟨⟨⟨Z291,Z4138,Z291,Z291⟩,(R u21 Z1143 21),(R u44 Z2132 44),(R (R Z3184 u58 58) u64 64)⟩,⟨Z532,Z1391,Z2377,Z3454⟩,⟨Z720,Z1565,Z2592,Z3727⟩,⟨Z941,(R u101 Z1891 101),(R u121 Z2930 121),Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
