import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506557) (lf 286725) (lf 286725)) (lf 11342758052) (lf 1679555) (lf 140203907735783)) (node (node (lf 1543675923) (lf 12214255651) (lf 1543675923) (lf 1543675923)) (lf 8855301943827497320616) (lf 1744981) (lf 8389566565)) (node (node (lf 1310870) (lf 139650191573046) (lf 1310870) (lf 1310870)) (lf 12819325083) (lf 68725718491165) (lf 141304358756543)) (node (node (lf 10805829789) (lf 16108052592) (lf 10805829789) (lf 10805829789)) (lf 9371806279240076607646) (lf 123710025212113) (lf 3506487))) (node (node (node (lf 10000375941) (lf 116557896908816) (lf 10000375941) (lf 10000375941)) (lf 1417261) (lf 14832738501) (lf 7583965233)) (node (node (lf 46732801122309) (lf 15436374118) (lf 46732801122309) (lf 46732801122309)) (lf 93089501971846011145191444) (lf 1098995421161226388) (lf 8523800631)) (node (node (lf 981886983818403986) (lf 15033172035) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557187765) (lf 139103053717661) (lf 141303419248833)) (node (lf 15101075617) (lf 106115557105825) (lf 7315693605) (lf 3227975))) (node (node (node (lf 13356032135) (lf 13087506460) (lf 13356032135) (lf 13356032135)) (lf 3288719399) (lf 13893165199) (lf 1007733)) (node (node (lf 117110136348821) (lf 123156577386536) (lf 117110136348821) (lf 117110136348821)) (lf 34638441930775) (lf 1108007568553951382) (lf 8389615675)) (node (node (lf 8117414157133615939732) (lf 14227898452) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7084401006900703232156) (lf 69825364418591) (lf 3514795)) (node (lf 99517413531813) (lf 1728707) (lf 843877) (lf 3490135))) (node (node (node (lf 87420906365063) (lf 10603749406) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446929) (lf 16174948497) (lf 2056439)) (node (node (lf 14429708439) (lf 126455917625396) (lf 14429708439) (lf 14429708439)) (lf 9076653868811560468630) (lf 14967070931) (lf 139104664395965)) (node (node (lf 122606218043535) (lf 126458870415456) (lf 122606218043535) (lf 122606218043535)) (lf 106115691372719) (lf 140202699579551) (lf 3227943)) (node (lf 127004935774343) (lf 14430036103) (lf 68727060930637) (lf 3211631)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (lf 368675) (lf 1794255) (lf 140203907735727)) (node (node (lf 10403111059) (lf 1597475) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 102762974726248130400632900) (lf 7852564533)) (node (node (lf 50029859676187) (lf 117660629778496) (lf 50029859676187) (lf 50029859676187)) (lf 1548349) (lf 139103322218715) (lf 9445881521099197104318)) (node (node (lf 12953329823) (lf 17047576702) (lf 12953329823) (lf 12953329823)) (lf 35738222010401) (lf 141302345474257) (lf 3178813))) (node (node (node (lf 13221666949) (lf 126453501706256) (lf 13221666949) (lf 13221666949)) (lf 7315234853) (lf 14832738445) (lf 141303419363505)) (node (node (lf 12147925139) (lf 16107462768) (lf 12147925139) (lf 12147925139)) (lf 93091568025196665124454420) (lf 103367511432038939215151174) (lf 17114783975)) (node (node (lf 51129237069845) (lf 15435874371) (lf 51129237069845) (lf 51129237069845)) (lf 139100906021045) (lf 9298167940976811344028) (lf 1157563658807279808)) (node (lf 319523) (lf 869299194305052832) (lf 7449927719) (lf 3244363))) (node (node (node (lf 42333143965709) (lf 10469802012) (lf 42333143965709) (lf 42333143965709)) (lf 11879702695) (lf 53331750395921) (lf 974931)) (node (node (lf 30238650327059) (lf 15771959336) (lf 30238650327059) (lf 30238650327059)) (lf 93696104703966975552176150) (lf 53332287348821) (lf 16980599003)) (node (node (lf 86441664369572614550798358) (lf 131955623329876) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823350956091) (lf 123710025195679) (lf 3293455)) (node (lf 774711505958748292) (lf 14295867589) (lf 827433) (lf 3391835))) (node (node (node (lf 783713206245908614) (lf 123155906297886) (lf 783713206245908614) (lf 783713206245908614)) (lf 132503030849705) (lf 5839167571) (lf 2056419)) (node (node (lf 100615985488019) (lf 139650057355316) (lf 100615985488019) (lf 100615985488019)) (lf 4362543159) (lf 16846119067) (lf 9445872513900345000124)) (node (node (lf 8191210140627843072142) (lf 139653010145376) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 140200686117039) (lf 9371950412022486253726) (lf 3244331)) (node (lf 6715398561535624495238) (lf 127008023044231) (lf 139104396091597) (lf 3359091)))) (node (node (node (node (lf 1204359) (lf 85771570872336) (lf 1204359) (lf 1204359)) (lf 1532077) (lf 1053962173398220994) (lf 8855513644349823500462)) (node (node (lf 7748434236364146507923) (lf 14228414548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 102762974726248130400518164) (lf 16443416757)) (node (node (lf 102814874558611) (lf 15772155968) (lf 102814874558611) (lf 102814874558611)) (lf 35738221977645) (lf 123709890928845) (lf 141304359002337)) (node (lf 123708011454623) (lf 11806208975238779502624) (lf 1153045214564942032) (lf 3375425))) (node (node (node (lf 1543626759) (lf 86871887822876) (lf 1543626759) (lf 1543626759)) (lf 15906250925) (lf 7449747535) (lf 132507057660081)) (node (node (lf 10537312389) (lf 17046986878) (lf 10537312389) (lf 10537312389)) (lf 134702859460773) (lf 103367511432038939215052822) (lf 16577781943)) (node (node (lf 103914654638235) (lf 16107044931) (lf 103914654638235) (lf 103914654638235)) (lf 139101174472885) (lf 1826911) (lf 3227907)) (node (lf 1368227) (lf 1153027620096835744) (lf 131407143297191) (lf 3375445))) (node (node (node (lf 95118293049477) (lf 138548935098396) (lf 95118293049477) (lf 95118293049477)) (lf 11745419407) (lf 14027448465) (lf 1007667)) (node (node (lf 47832447049751) (lf 100067638165556) (lf 47832447049751) (lf 47832447049751)) (lf 105015642742935) (lf 1549291054346977364) (lf 9372081034554964132026)) (node (node (lf 88521357615255) (lf 14362116182) (lf 88521357615255) (lf 88521357615255)) (lf 69823350956063) (lf 140202833862863) (lf 3277079)) (node (lf 56628540203047) (lf 954875284410613892) (lf 909419) (lf 3375457))) (node (node (node (lf 44533509398543) (lf 15771877406) (lf 44533509398543) (lf 44533509398543)) (lf 132503030833321) (lf 102157552558725185994768402) (lf 1859763)) (node (node (lf 118209782210711) (lf 116560447045686) (lf 118209782210711) (lf 118209782210711)) (lf 3825639465) (lf 68725718605909) (lf 2089087)) (node (node (lf 53328528793629) (lf 16107044964) (lf 53328528793629) (lf 53328528793629)) (lf 140200551866527) (lf 53332690018337) (lf 3375413)) (node (lf 26940786663461) (lf 13960265924) (lf 1135037413930401964) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 98965710602256) (lf 1597587) (lf 1597587)) (lf 1925295) (lf 7315628109) (lf 7584211053)) (node (node (lf 46732801122323) (lf 15033720928) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 134705007206549) (lf 974935)) (node (node (lf 120409073868947) (lf 14227767363) (lf 120409073868947) (lf 120409073868947)) (lf 68723570810925) (lf 123709890863261) (lf 141304358772929)) (node (lf 106113677893777) (lf 106115691421857) (lf 1153045214430625952) (lf 3522881))) (node (node (node (lf 11208351879) (lf 98966515908636) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 14966989007) (lf 1085498367919390896)) (node (node (lf 14295408773) (lf 11274838056) (lf 14295408773) (lf 14295408773)) (lf 1098977826827436180) (lf 135804653068487) (lf 64878971387960)) (node (node (lf 121506840682637) (lf 17046683715) (lf 121506840682637) (lf 121506840682637)) (lf 103915996946589) (lf 69825498701911) (lf 3326211)) (node (lf 55528894308389) (lf 680003) (lf 1108012517094375590) (lf 3539285))) (node (node (node (lf 918828892453707908) (lf 92369580261406) (lf 918828892453707908) (lf 918828892453707908)) (lf 8781505959783715618958) (lf 14027432081) (lf 2056437)) (node (node (lf 12282159251) (lf 116560312827956) (lf 12282159251) (lf 12282159251)) (lf 1107989974220161190) (lf 14967087323) (lf 14020088513050675216444)) (node (node (lf 122606352326807) (lf 131955757547606) (lf 122606352326807) (lf 122606352326807)) (lf 96111964126363120197550110) (lf 122610245099679) (lf 3490079)) (node (lf 96218610196615) (lf 14430101703) (lf 1925347) (lf 3539297))) (node (node (node (lf 7674638256168252850316) (lf 11274616867) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607913) (lf 14698602707) (lf 1024117)) (node (node (lf 10738647188) (lf 126456051843126) (lf 10738647188) (lf 10738647188)) (lf 12819341499) (lf 68725987057741) (lf 14093884496544365527102)) (node (node (lf 35736342732817) (lf 131956831289446) (lf 35736342732817) (lf 35736342732817)) (lf 140200551768223) (lf 12986944728738600517664) (lf 3522869)) (node (lf 97318121824421) (lf 1704132) (lf 69826572574767) (lf 3375485))))) (node (node (node (node (node (lf 548871) (lf 3539325) (lf 548871) (lf 548871)) (lf 11812544678) (lf 1794253) (lf 132507192058063)) (node (node (lf 10134659219) (lf 12215148598) (lf 10134659219) (lf 10134659219)) (lf 8855301943827497320592) (lf 51133264076883) (lf 8389566549)) (node (node (lf 1310868) (lf 12885450816) (lf 1310868) (lf 1310868)) (lf 12550824091) (lf 105180088500219139439820828) (lf 9445881521099734106334)) (node (node (lf 106113677910173) (lf 16912449643) (lf 106113677910173) (lf 106113677910173)) (lf 1581121) (lf 123710025212065) (lf 3522871))) (node (node (node (lf 11074117765) (lf 117657408552976) (lf 11074117765) (lf 11074117765)) (lf 3288703013) (lf 15906480325) (lf 132507192107217)) (node (node (lf 10182836931262867980292) (lf 1925155) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 93091568025198314593337380) (lf 9003002017000365523092) (lf 7986798679)) (node (node (lf 981886983952621714) (lf 15033983072) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557187741) (lf 139103053652125) (lf 1157564759124345056)) (node (lf 8265006124671624773776) (lf 141300197728433) (lf 107598678076771388835266596) (lf 3342663))) (node (node (node (lf 891803995751956615) (lf 116558702215196) (lf 891803995751956615) (lf 891803995751956615)) (lf 7449485359) (lf 16040845519) (lf 958547)) (node (node (lf 117110136283269) (lf 11275108392) (lf 117110136283269) (lf 117110136283269)) (lf 93694038668630720082395158) (lf 1108003719927611542) (lf 8523833435)) (node (node (lf 8117414155484147122316) (lf 126458065109076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9298023808194401632412) (lf 69825364353055) (lf 3547567)) (node (lf 95119098552453) (lf 1859779) (lf 925799) (lf 3539287))) (node (node (node (lf 96217938927759) (lf 13087522846) (lf 96217938927759) (lf 96217938927759)) (lf 91882494582086001678942224) (lf 132506252353681) (lf 2023651)) (node (node (lf 12282159239) (lf 15772057652) (lf 12282159239) (lf 12282159239)) (lf 35737953558581) (lf 16846151899) (lf 139104127525053)) (node (node (lf 122608365592727) (lf 15772418144) (lf 122608365592727) (lf 122608365592727)) (lf 106115691372703) (lf 140202699514015) (lf 3309863)) (node (lf 100617059360903) (lf 15503777927) (lf 68727060930605) (lf 3244399)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (lf 483363) (lf 1925327) (lf 132507191861423)) (node (node (lf 12013723795) (lf 1335363) (lf 12013723795) (lf 12013723795)) (lf 3691405331) (lf 102762974726248130400632852) (lf 7852433461)) (node (node (lf 10404369013426366930962) (lf 123158187999296) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35738222026805) (lf 123709890977949) (lf 9445881518900173848766)) (node (node (lf 15100813471) (lf 138554572243056) (lf 15100813471) (lf 15100813471)) (lf 96716463925156082222497824) (lf 123709890896033) (lf 3277117))) (node (node (node (lf 13221798021) (lf 131951059927056) (lf 13221798021) (lf 13221798021)) (lf 7315365933) (lf 15906480269) (lf 132507191877809)) (node (node (lf 14295408787) (lf 16912449571) (lf 14295408787) (lf 14295408787)) (lf 93091568025198314593222676) (lf 103366625961301253300994070) (lf 17114783959)) (node (node (lf 85837127537679366701088780) (lf 15436636262) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 139100906021021) (lf 9298167940976811278492) (lf 3162371)) (node (lf 417827) (lf 1153027620231151792) (lf 6912794663) (lf 3293515))) (node (node (node (lf 86321394720901) (lf 126454307012636) (lf 86321394720901) (lf 86321394720901)) (lf 12819243183) (lf 62128917192721) (lf 974899)) (node (node (lf 47832446984211) (lf 131952670539816) (lf 47832446984211) (lf 47832446984211)) (lf 93696104730989123407757334) (lf 5973401685) (lf 16980598971)) (node (node (lf 86441664369572614550798350) (lf 138552693194836) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 35738356211759) (lf 123710025162959) (lf 3178773)) (node (lf 810740302977712260) (lf 13758931077) (lf 925737) (lf 3178845))) (node (node (node (lf 927828394321764486) (lf 10604019742) (lf 927828394321764486) (lf 927828394321764486)) (lf 106114751783057) (lf 6107603027) (lf 2056403)) (node (node (lf 118209782145171) (lf 105565330604086) (lf 118209782145171) (lf 118209782145171)) (lf 3825655849) (lf 9224371956933029675162) (lf 9445872513899808129212)) (node (node (lf 1318945) (lf 15435874404) (lf 1318945) (lf 1318945)) (lf 140200686117023) (lf 1843297) (lf 3309867)) (node (lf 8486285992611741450374) (lf 8486466157489704943750) (lf 139104396091565) (lf 3391859)))) (node (node (node (node (lf 1335431) (lf 86871082516496) (lf 1335431) (lf 1335431)) (lf 1925293) (lf 6241787981) (lf 9372026984762365821102)) (node (node (lf 1220629) (lf 14362001443) (lf 1220629) (lf 1220629)) (lf 12550856883) (lf 117112149942421) (lf 2023543)) (node (node (lf 120407060603027) (lf 131954281152576) (lf 120407060603027) (lf 120407060603027)) (lf 35738221977629) (lf 139103322218709) (lf 141304359002305)) (node (lf 10805813393) (lf 11806208975238511067168) (lf 1013431976714698912) (lf 3408193))) (node (node (node (lf 2617434119) (lf 10469269532) (lf 2617434119) (lf 2617434119)) (lf 12684992677) (lf 7449731143) (lf 141303419117745)) (node (node (lf 12147990677) (lf 98967321215016) (lf 12147990677) (lf 12147990677)) (lf 846776247694688404) (lf 103367511432038389123694614) (lf 16577650871)) (node (node (lf 121506572230805) (lf 16107724912) (lf 121506572230805) (lf 121506572230805)) (lf 106115557073053) (lf 53332690034775) (lf 3252619)) (node (lf 1466531) (lf 1597507) (lf 1108016365720846534) (lf 3391829))) (node (node (node (lf 112710479093893) (lf 139648446742556) (lf 112710479093893) (lf 112710479093893)) (lf 16040452263) (lf 132506252353743) (lf 679987)) (node (node (lf 47832446984199) (lf 105565196386356) (lf 47832446984199) (lf 47832446984199)) (lf 135802505322647) (lf 6376104027) (lf 2072701)) (node (node (lf 105014166282395) (lf 126458199326806) (lf 105014166282395) (lf 105014166282395)) (lf 69823216705567) (lf 123710025097375) (lf 3326235)) (node (lf 56628540137479) (lf 1630279) (lf 1007723) (lf 3408225))) (node (node (node (lf 114910844690577) (lf 131951999451166) (lf 114910844690577) (lf 114910844690577)) (lf 106114751766673) (lf 14430150867) (lf 1728691)) (node (node (lf 118209782145159) (lf 117659958689846) (lf 118209782145159) (lf 118209782145159)) (lf 4362543145) (lf 68725718605853) (lf 14093884496544902529118)) (node (node (lf 35736342749201) (lf 16912449636) (lf 35736342749201) (lf 35736342749201)) (lf 105015642808479) (lf 53332555800609) (lf 3391797)) (node (lf 2751782949) (lf 13960265924) (lf 1957999) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 100065222246416) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532067) (lf 14027432133) (lf 62129856946257)) (node (node (lf 29139004465157) (lf 819235) (lf 29139004465157) (lf 29139004465157)) (lf 33538661834773) (lf 1098999269653364932) (lf 974903)) (node (node (lf 837756402579759250) (lf 14228676692) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570810909) (lf 139103322218653) (lf 141304224686305)) (node (lf 123705863938193) (lf 106115691323553) (lf 1053968771877191842) (lf 3547567))) (node (node (node (lf 13355835527) (lf 100066027552796) (lf 13355835527) (lf 13355835527)) (lf 15906218125) (lf 16040730831) (lf 9445818464107209818288)) (node (node (lf 14295670933) (lf 13087604776) (lf 14295670933) (lf 14295670933)) (lf 9002857884217955877012) (lf 122609976533143) (lf 2056315)) (node (node (lf 121508719763613) (lf 17047249022) (lf 121508719763613) (lf 121508719763613)) (lf 139100905971885) (lf 53332690001951) (lf 3350935)) (node (lf 55528894341157) (lf 811075) (lf 1108016365720617126) (lf 3359063))) (node (node (node (lf 25840603766799) (lf 98966650126366) (lf 25840603766799) (lf 25840603766799)) (lf 1450033) (lf 132506252353741) (lf 2007267)) (node (node (lf 14429642899) (lf 117659824472116) (lf 14429642899) (lf 14429642899)) (lf 1107989974220161174) (lf 14832853203) (lf 14020088513050138345532)) (node (node (lf 105014166282383) (lf 138552827412566) (lf 105014166282383) (lf 105014166282383)) (lf 106115691405495) (lf 140202699612319) (lf 3522847)) (node (lf 127005338443943) (lf 15503843527) (lf 2056427) (lf 3391845))) (node (node (node (lf 936845490254913678) (lf 11275624488) (lf 936845490254913678) (lf 936845490254913678)) (lf 132503030800529) (lf 14430134419) (lf 958565)) (node (node (lf 10738647188) (lf 15772074038) (lf 10738647188) (lf 10738647188)) (lf 12685107379) (lf 68725987057693) (lf 14093884494345342271550)) (node (node (lf 53328528777233) (lf 138553901154406) (lf 53328528777233) (lf 53328528777233)) (lf 7084410014100092207262) (lf 12986944728738600452128) (lf 3359031)) (node (lf 96768366002340) (lf 647235) (lf 69826438291535) (lf 3391869))))) (node (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (lf 11812544676) (lf 1925325) (lf 132507192058031)) (node (node (lf 10403094675) (lf 12885426211) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 48933972369429) (lf 8389566517)) (node (node (lf 1269787) (lf 13087801408) (lf 1269787) (lf 1269787)) (lf 16845856923) (lf 105181121517887267174711324) (lf 9445881521099734106302)) (node (node (lf 123705863954589) (lf 16913358972) (lf 123705863954589) (lf 123705863954589)) (lf 35738356260921) (lf 123710025113761) (lf 3211577))) (node (node (node (lf 13221601413) (lf 123154966773776) (lf 13221601413) (lf 13221601413)) (lf 4094042157) (lf 13758931085) (lf 132507192107185)) (node (node (lf 10182981046450943836164) (lf 1925283) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 93091568025198314593337364) (lf 1098999269653250196) (lf 7986798647)) (node (node (lf 1286173) (lf 819267) (lf 1286173) (lf 1286173)) (lf 139101174472891) (lf 9298167940976811344076) (lf 1157564759124345024)) (node (lf 1335331) (lf 141300197728417) (lf 1892455) (lf 3162443))) (node (node (node (lf 15944059559941) (lf 117658213859356) (lf 15944059559941) (lf 15944059559941)) (lf 7449468967) (lf 8781650092566125265038) (lf 958515)) (node (node (lf 7822230220957683957892) (lf 126455112319016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 93696104730989123407855654) (lf 1108007568553853078) (lf 8523833403)) (node (node (lf 8117414157133615890572) (lf 14227955796) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9298010295745849426076) (lf 123710025195735) (lf 3383707)) (node (lf 99517145063557) (lf 1613893) (lf 843817) (lf 3211609))) (node (node (node (lf 113810124972175) (lf 116558836432926) (lf 113810124972175) (lf 113810124972175)) (lf 106114751783081) (lf 8855446076609906966672) (lf 2023635)) (node (node (lf 14429642887) (lf 131953475846196) (lf 14429642887) (lf 14429642887)) (lf 3825655861) (lf 14967070875) (lf 9445872513900345131228)) (node (node (lf 8191075032088930599054) (lf 131956428636256) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 140200686117047) (lf 8265145767599913156766) (lf 3162411)) (node (lf 127005875364007) (lf 127008023109831) (lf 68726792429645) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (lf 10994736881380318609442) (lf 1794243) (lf 140203773452495)) (node (node (lf 12013756563) (lf 1597603) (lf 12013756563) (lf 12013756563)) (lf 12282405043) (lf 102762974708232082422267924) (lf 16980549845)) (node (node (lf 102815008792731) (lf 12885721152) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860085) (lf 139103053766869) (lf 9408965512754617893054)) (node (node (lf 106113677910161) (lf 139654083887216) (lf 106113677910161) (lf 106113677910161)) (lf 11806208975238779568176) (lf 141302345474209) (lf 3211583))) (node (node (node (lf 882795696851353733) (lf 138548129792016) (lf 882795696851353733) (lf 882795696851353733)) (lf 11879686309) (lf 1695823) (lf 141303419347153)) (node (node (lf 117108525670547) (lf 16912769148) (lf 117108525670547) (lf 117108525670547)) (lf 103915996995749) (lf 103367511432038939215151126) (lf 17114783927)) (node (node (lf 85837127663781805736230924) (lf 1925187) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115557138605) (lf 9298154428528259072156) (lf 3187075)) (node (lf 811043) (lf 1153027620231151776) (lf 108203214782563297027211302) (lf 3342667))) (node (node (node (lf 95117487743109) (lf 15771861020) (lf 95117487743109) (lf 95117487743109)) (lf 16040468655) (lf 15101206735) (lf 1007715)) (node (node (lf 30238650327047) (lf 138549740404776) (lf 30238650327047) (lf 30238650327047)) (lf 93696104730988573316399126) (lf 6510288983) (lf 17114816731)) (node (node (lf 86441664369572614550765582) (lf 139652204838996) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738356211743) (lf 140202833862871) (lf 3195157)) (node (lf 810742502000967812) (lf 14295801989) (lf 1925227) (lf 3244381))) (node (node (node (lf 927837190414786694) (lf 126454441230366) (lf 927837190414786694) (lf 927837190414786694)) (lf 132504104607919) (lf 6107619411) (lf 2056371)) (node (node (lf 100615985488007) (lf 12214362166) (lf 100615985488007) (lf 100615985488007)) (lf 35737953542185) (lf 1810525) (lf 9335178535360133824700)) (node (node (lf 18144022470673) (lf 876644) (lf 18144022470673) (lf 18144022470673)) (lf 105015911309471) (lf 53332690051161) (lf 3326251)) (node (lf 8486322024707295297670) (lf 14027382981) (lf 132507057627309) (lf 3424627)))) (node (node (node (node (lf 1597575) (lf 9663963152) (lf 1597575) (lf 1597575)) (lf 1433763) (lf 6241755205) (lf 9372022478413690945710)) (node (node (lf 29139004465171) (lf 14362632278) (lf 29139004465171) (lf 29139004465171)) (lf 12282388627) (lf 134705007206597) (lf 1040503)) (node (node (lf 102815008776339) (lf 138551351017536) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311925) (lf 123709890928797) (lf 141304358904033)) (node (lf 12953329821) (lf 11806208974138999439392) (lf 1153045214564941984) (lf 3440961))) (node (node (node (lf 4764917767) (lf 10940022812) (lf 4764917767) (lf 4764917767)) (lf 11611185293) (lf 7449862223) (lf 1153054011731837136)) (node (node (lf 14295474325) (lf 100066832859176) (lf 14295474325) (lf 14295474325)) (lf 1098981675319574692) (lf 122609976631495) (lf 974905)) (node (node (lf 121508719730843) (lf 16912449603) (lf 121508719730843) (lf 121508719730843)) (lf 139101174472877) (lf 69825498701915) (lf 3260675)) (node (lf 1859747) (lf 565315) (lf 1108016365720846502) (lf 3424597))) (node (node (node (lf 918828891648401540) (lf 10603487262) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226767) (lf 15101206733) (lf 111830139851395718072385586)) (node (node (lf 10256777031044682629126) (lf 12080144436) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 135801968320663) (lf 6241869907) (lf 14020088513050675347548)) (node (node (lf 88521357582479) (lf 14362173526) (lf 88521357582479) (lf 88521357582479)) (lf 69823216672799) (lf 140202833862815) (lf 3522845)) (node (lf 88859811084653856798556166) (lf 56630687883271) (lf 1941739) (lf 3490145))) (node (node (node (lf 792721505079378060) (lf 138549069316126) (lf 792721505079378060) (lf 792721505079378060)) (lf 132504104607917) (lf 14698586323) (lf 9224480056518695862450)) (node (node (lf 7896026205551422750854) (lf 123157516910646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11511056563710617616424) (lf 68725987057749) (lf 14093884496544902529086)) (node (node (lf 53328528793617) (lf 17046683748) (lf 53328528793617) (lf 53328528793617)) (lf 140200551833775) (lf 12986944728738600517712) (lf 3424565)) (node (lf 3288670247) (lf 1622212) (lf 69826572574823) (lf 3187075)))) (node (node (node (node (lf 2483200005) (lf 105562780467216) (lf 2483200005) (lf 2483200005)) (lf 1925307) (lf 14832771277) (lf 7584211025)) (node (node (lf 46731190509573) (lf 1335396) (lf 46731190509573) (lf 46731190509573)) (lf 33538930286613) (lf 990909030104334484) (lf 8523800679)) (node (node (lf 981871590655615122) (lf 14362001475) (lf 981871590655615122) (lf 981871590655615122)) (lf 95507501207548606221221916) (lf 139103053717709) (lf 141304224686273)) (node (lf 12953329809) (lf 141300197744817) (lf 6778806309) (lf 3178821))) (node (node (node (lf 11208417415) (lf 105563585773596) (lf 11208417415) (lf 11208417415)) (lf 8707709976289488437388) (lf 14966972615) (lf 1153054011731607728)) (node (node (lf 99516339626117) (lf 116559507521576) (lf 99516339626117) (lf 99516339626117)) (lf 1098981675319459988) (lf 1108007568553951430) (lf 8523849851)) (node (node (lf 6936696433977169445004) (lf 117661971955796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100905971869) (lf 69825498701855) (lf 3416479)) (node (lf 55528894275589) (lf 1614019) (lf 9076870067985174806694) (lf 3408215))) (node (node (node (lf 43432789811215) (lf 100066161770526) (lf 43432789811215) (lf 43432789811215)) (lf 35737416622121) (lf 16175079633) (lf 2007251)) (node (node (lf 10671546503) (lf 123157382692916) (lf 10671546503) (lf 10671546503)) (lf 1107986125593821334) (lf 16846135515) (lf 14020088509751603462204)) (node (node (lf 122608365609119) (lf 139652339056726) (lf 122608365609119) (lf 122608365609119)) (lf 106115691405471) (lf 140202699579599) (lf 3309861)) (node (lf 100616656707719) (lf 13893165191) (lf 1941613) (lf 3359079))) (node (node (node (lf 936845490254913676) (lf 12080021539) (lf 936845490254913676) (lf 936845490254913676)) (lf 132504104607889) (lf 14698569875) (lf 958549)) (node (node (lf 10738647188) (lf 131953610063926) (lf 10738647188) (lf 10738647188)) (lf 12685107355) (lf 68725718556749) (lf 141304358887647)) (node (node (lf 53330676293661) (lf 139653412798566) (lf 53330676293661) (lf 53330676293661)) (lf 9371810785588751548590) (lf 12986944728738332016672) (lf 3408183)) (node (lf 96768366002340) (lf 12175328519692063703106) (lf 69826438291503) (lf 3416479))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 385069) (lf 1695939) (lf 140203907735759)) (node (node (lf 12013707411) (lf 12886237248) (lf 12013707411) (lf 12013707411)) (lf 3691421747) (lf 51133264076821) (lf 7852564565)) (node (node (lf 32437673631771) (lf 116561118134336) (lf 32437673631771) (lf 32437673631771)) (lf 9224227824150620029082) (lf 123709890978005) (lf 9445881521099733975230)) (node (node (lf 10805829777) (lf 17046683755) (lf 10805829777) (lf 10805829777)) (lf 35738356260897) (lf 141302345490593) (lf 3227961))) (node (node (node (lf 11074183301) (lf 9664495632) (lf 11074183301) (lf 11074183301)) (lf 7315267629) (lf 15906611405) (lf 141303419363537)) (node (node (lf 10537312403) (lf 16107044899) (lf 10537312403) (lf 10537312403)) (lf 93091568007182266614972436) (lf 1761367) (lf 7986667575)) (node (node (lf 33537051025429) (lf 1597540) (lf 33537051025429) (lf 33537051025429)) (lf 103916399665309) (lf 8265136760400524181660) (lf 1157564759124213952)) (node (lf 303139) (lf 141300197630113) (lf 7449927751) (lf 3195211))) (node (node (node (lf 24740957921293) (lf 123155772080156) (lf 24740957921293) (lf 24740957921293)) (lf 7449600047) (lf 1712209) (lf 1007735)) (node (node (lf 1237015) (lf 11275165736) (lf 1237015) (lf 1237015)) (lf 93696104730989123407855638) (lf 9076798001593970114710) (lf 17114833147)) (node (node (lf 1302559) (lf 15772319828) (lf 1302559) (lf 1302559)) (lf 1564735) (lf 140202833862875) (lf 3244303)) (node (lf 99517413499013) (lf 11953940561512599404548) (lf 925797) (lf 3227993))) (node (node (node (lf 113810124955783) (lf 117658348077086) (lf 113810124955783) (lf 113810124955783)) (lf 97318524493969) (lf 1728595) (lf 2023603)) (node (node (lf 14429905047) (lf 138550545711156) (lf 14429905047) (lf 14429905047)) (lf 35737953558569) (lf 14698569883) (lf 9445872513900345131196)) (node (node (lf 8191210140627843104918) (lf 138553498501216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691307167) (lf 9371954918371161129118) (lf 3195179)) (node (lf 127005875298439) (lf 118211393151111) (lf 110016382146554406048989228) (lf 3342703)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (lf 1433773) (lf 1925339) (lf 140203773452463)) (node (node (lf 14161240211) (lf 14227767331) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 102762974726246480931749908) (lf 16980549813)) (node (node (lf 120407194837147) (lf 126456722931776) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860061) (lf 121510733455517) (lf 141304359002353)) (node (node (lf 123705863954577) (lf 139654889193596) (lf 123705863954577) (lf 123705863954577)) (lf 11806208975238779568160) (lf 141302345375905) (lf 3350935))) (node (node (node (lf 1105927) (lf 139647641436176) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 5436465223) (lf 141303419347121)) (node (node (lf 117110136283283) (lf 17046683683) (lf 117110136283283) (lf 117110136283283)) (lf 103915996881045) (lf 103367511405016791359471638) (lf 16577781975)) (node (node (lf 88521223397525) (lf 1925315) (lf 88521223397525) (lf 88521223397525)) (lf 106115557138589) (lf 9298167940976408625308) (lf 3195139)) (node (lf 1351843) (lf 1153027620231053472) (lf 131407143526567) (lf 3227987))) (node (node (node (lf 112709673787525) (lf 131951865233436) (lf 112709673787525) (lf 112709673787525)) (lf 12819226791) (lf 16174948559) (lf 1007699)) (node (node (lf 47830836371463) (lf 139649252048936) (lf 47830836371463) (lf 47830836371463)) (lf 100617327796375) (lf 6510288981) (lf 17114816699)) (node (node (lf 86441664369572064459407374) (lf 123159664394326) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 69823350956087) (lf 123710025162911) (lf 3293461)) (node (lf 1368103) (lf 117111747289221) (lf 893035) (lf 3318163))) (node (node (node (lf 927837191354310790) (lf 10604077086) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751766697) (lf 5839151123) (lf 1859795)) (node (node (lf 118208171532423) (lf 13087719478) (lf 118208171532423) (lf 118208171532423)) (lf 4362543157) (lf 53332555817045) (lf 9445872510601273245884)) (node (node (lf 35736342749213) (lf 1925220) (lf 35736342749213) (lf 35736342749213)) (lf 140200551866551) (lf 53332690051105) (lf 3309873)) (node (lf 1384489) (lf 13960265924) (lf 1080994218401956012) (lf 3506547)))) (node (node (node (node (lf 1335443) (lf 92368640737296) (lf 1335443) (lf 1335443)) (lf 1532079) (lf 7315497029) (lf 1974385)) (node (node (lf 46731190509587) (lf 15033172003) (lf 46731190509587) (lf 46731190509587)) (lf 12550824083) (lf 121510330671253) (lf 974951)) (node (node (lf 120407194820755) (lf 139650862661696) (lf 120407194820755) (lf 120407194820755)) (lf 68723839311901) (lf 139103322218701) (lf 141304358904001)) (node (lf 15100813469) (lf 106115691421873) (lf 1153045214564843680) (lf 3506497))) (node (node (node (lf 10134610055) (lf 92369446043676) (lf 10134610055) (lf 10134610055)) (lf 15906218149) (lf 14027448519) (lf 1153054011731837104)) (node (node (lf 12147925125) (lf 105564391079976) (lf 12147925125) (lf 12147925125)) (lf 1098981675319574676) (lf 118211661586583) (lf 729145)) (node (node (lf 121506840682645) (lf 16913031292) (lf 121506840682645) (lf 121506840682645)) (lf 139101174472861) (lf 53332690001999) (lf 3293443)) (node (lf 1351717) (lf 581699) (lf 1071983720075411622) (lf 3490133))) (node (node (node (lf 918828892453732493) (lf 10940039198) (lf 918828892453732493) (lf 918828892453732493)) (lf 16040583343) (lf 16174948557) (lf 2023669)) (node (node (lf 10671546515) (lf 13087703092) (lf 10671546515) (lf 10671546515)) (lf 855784546461073558) (lf 104576584825608357357961242) (lf 14020088513050675347516)) (node (node (lf 105014166282391) (lf 15772336214) (lf 105014166282391) (lf 105014166282391)) (lf 69823216607263) (lf 140202699612375) (lf 3359007)) (node (lf 100617059377319) (lf 12027736546106338197510) (lf 1958123) (lf 3514795))) (node (node (node (lf 936845489248256140) (lf 139648580960286) (lf 936845489248256140) (lf 936845489248256140)) (lf 106114751733905) (lf 14295916691) (lf 2007157)) (node (node (lf 10805764245) (lf 12214632502) (lf 10805764245) (lf 10805764245)) (lf 4228358203) (lf 53332555767837) (lf 14093884496544902398014)) (node (node (lf 53330676293663) (lf 15772467302) (lf 53330676293663) (lf 53330676293663)) (lf 140200551833759) (lf 106389051217826615441096736) (lf 3506485)) (node (lf 3288670245) (lf 1704134) (lf 69826572574799) (lf 3219847)))) (node (node (node (node (lf 4630683653) (lf 9664225296) (lf 4630683653) (lf 4630683653)) (lf 1053944579064430754) (lf 15906513101) (lf 7584210993)) (node (node (lf 46732801187861) (lf 15435874339) (lf 46732801187861) (lf 46732801187861)) (lf 31339638464533) (lf 1098999269653364884) (lf 8523800663)) (node (node (lf 981886983952629915) (lf 14362894422) (lf 981886983952629915) (lf 981886983952629915)) (lf 95509714830349899919622172) (lf 121510330736797) (lf 141304224555201)) (node (lf 15100813457) (lf 141300197744801) (lf 7315693637) (lf 3260741))) (node (node (node (lf 13355901063) (lf 10469531676) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 16040714439) (lf 1153054011597390000)) (node (node (lf 117108525670533) (lf 117659019165736) (lf 117108525670533) (lf 117108525670533)) (lf 1499191) (lf 999917328870719638) (lf 8389615707)) (node (node (lf 8117288054694580748428) (lf 123159530176596) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100905906333) (lf 69825364418639) (lf 3449251)) (node (lf 88255274378863047984037892) (lf 1630403) (lf 7584145509) (lf 3424599))) (node (node (node (lf 9961593105863934074886) (lf 105563719991326) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 35737416572945) (lf 15101206673) (lf 2007219)) (node (node (lf 12282224791) (lf 12080414772) (lf 12282224791) (lf 12282224791)) (lf 1107989974220062870) (lf 14832853147) (lf 141304224522429)) (node (node (lf 105014031999119) (lf 15033204832) (lf 105014031999119) (lf 105014031999119)) (lf 140200686117051) (lf 122609976598687) (lf 3211559)) (node (lf 127005875314855) (lf 15503909063) (lf 68727060930661) (lf 3309933))) (node (node (node (lf 1204243) (lf 12080930868) (lf 1204243) (lf 1204243)) (lf 7084346957107568115856) (lf 8043744303020015894674) (lf 958517)) (node (node (lf 1228948) (lf 138550679928886) (lf 1228948) (lf 1228948)) (lf 16845873339) (lf 68725718556701) (lf 141304358887615)) (node (node (lf 53330676293649) (lf 16107044971) (lf 53330676293649) (lf 53330676293649)) (lf 9371810785588751483038) (lf 12986944727638820388896) (lf 3424567)) (node (lf 96768366002340) (lf 1695949) (lf 110620845065368920025317422) (lf 3441021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5bc4c8c34d071d 0xbcc17488b49327 0x23cc26688f4932b 0x23e42e188fc932f) (w 0x266e33e86b89333 0x267649e84cd127d 0x267426784cb129d 0xb5c33382de933b)) (q (w 0xacc32f82bc85af 0xb7e14682da8567 0x2f605e81c50565 0xd544cfc6bd0ded) (w 0x11a425649a18d42 0x8cc11a813c9347 0xd7c1b4821e934b 0x192432786f6934f))) (q (q (w 0x26ae38c85989353 0x12aa3edc7fd0fb5 0xf42255c4b10c92 0x196437544b18d22) (w 0xcbc15b46eb8dde 0x1aac2ae84bc8ddf 0x26be40387ba935b 0x26824d8c8070ef5)) (q (w 0x1ff43fd49b38a7a 0x1b544dbc7d3136b 0x179427c89b98af2 0x26ee33885b48bcb) (w 0x19ac38149bd8cce 0x21408d49bf8cca 0xbf409149c1825e 0xb1a09fc13f028a)))) (q (q (q (w 0x1e044e1c6f70ca2 0x1f0439f87411016 0x152420849c58f7e 0x194c25649c78aa6) (w 0x197424e49c98c96 0x19ac24f449d894a 0x272e34686e5094b 0x3444e6c287058d)) (q (w 0x1a3436386e4939f 0x274e35584c093a3 0x201c40249d581c2 0x1bdc4ecc7f913af) (w 0x1a7c2a089db8db2 0x37400d49dd8d7a 0x34425749df81ae 0x12fc33284c493c3))) (q (q (w 0x13162a583d9097f 0x30c4f1c3cd0941 0x279e0c5810093cb 0xd761ae8367043d) (w 0x1ae21b3c1890201 0x1c4c37449e98cf2 0x2ec24f49eb8d8e 0x1eec40387b093db)) (q (w 0x27c63fe879293df 0x21a24f9c7f70f4d 0x4044fac1a10312 0x27e622e859093ef) (w 0x27aa4fdc6c70dd1 0x1f424fec3310d1e 0x280640289ff900e 0x132c25489ef0919))))) (q (q (q (q (w 0x1952501c4690cfa 0x16523f4c7450fd2 0xde410f4a058e32 0x28263f98774940f) (w 0x217a4fbc9f71215 0x4044fb81a10316 0x282e4d8877093ef 0xb6a506c67f0d71)) (q (w 0x1eca1bbc6ad06ee 0x28463e98a0f8ffa 0x1eea509c4cd0d71 0xb9416249ff93fe) (w 0xb94153477b8ef6 0x285e4ff84a8942b 0x16e250cc7450ee1 0x23ac1ef86af03be))) (q (q (w 0x286e48488b7121e 0x1dca3eac7d70fa9 0xe2e1c58a1d93e2 0x1dee1538a190ef5) (w 0x1bca50fc3df0985 0x1fcc3da4a218d7a 0x288e2a784c08f6b 0x15fa512c64f0de5)) (q (w 0x289e3d9873d0fa6 0x133c2488a110aed 0xf2424d4a298cfa 0x28b635e86f49457) (w 0x27b2517c6c70dcd 0x25bc10f49ed8d22 0x12fa518c1af0382 0xd3c37b4a3387c2)))) (q (q (q (w 0x280e34c8a02946b 0xba416286450d71 0x28e62a68a32946f 0x27ea51dc8070f21) (w 0x17044af4a3d8e22 0x290622e83f6947f 0x19f42474a439196 0x291e0ca8830948b)) (q (w 0x87a524c9b10f21 0x2ec4214a4b8382 0x199c15b4a4d9072 0x2946137821e949f) (w 0x1272529c2e50d71 0x9e41d84a558792 0x296622e859894af 0xa8250ac2871429))) (q (q (w 0x22ca150c2ab0c8a 0x23c2155c8bd0176 0x253252dc8d10176 0x252252ec8e90176) (w 0x1eaa52fc8e50176 0x8341fe876b0f9e 0x175c304821e94c3 0xada531c325066a)) (q (w 0xeaa532c0af0522 0xf8400d4a6784f2 0x29ae0e082b294d3 0x1ae2536c68d0dd1) (w 0xcc43744a6f8cf6 0xdac1d74a718d1e 0x1cec3b64a738312 0xb943bd476d841a)))))) (q (q (q (q (q (w 0x29d6239849e8ef7 0x1dee143869b0ef5 0x80253bc6ad05b5 0x77416b4a798082) (w 0x294a53ec36314f7 0x1a3c3744a7f8d36 0x1b2c10f4a81867a 0x27562b089d49507)) (q (w 0x29fa542c18101f5 0x2d446c4a878cfe 0x127a526ca4d0166 0x2162544c5210d1a) (w 0x106c1fb4a8b8302 0x8b410f4a8d87ea 0x1dce3fe8772951f 0x148c548c5e90dd5))) (q (q (w 0x1edc3eb87769527 0x2a5e1f084c2952b 0xf2428f80ad0939 0x2a6e14a801a9533) (w 0x2a760ef86b10b75 0x2a7e33f82ef0d71 0xb5a550c33d056d 0xdbc10f4aa383ae)) (q (w 0x28ee51d8804954b 0x28741ca4aa78726 0x124651384909553 0x234a555c7d70f6d) (w 0x29a2556c8dd0342 0x6844844a69877e 0x9e41024aaf929e 0x65c0ca890a9563)))) (q (q (q (w 0x65c0c088689567 0x6bc0d88200956b 0x2ae626586b8956f 0x15145194abb8cfa) (w 0x62c2898594957b 0x2b060cb80fa957f 0x12fa561c231043d 0x201c3ee4ac58a9e)) (q (w 0x1b0e36186f68fbb 0x2b1e332867305b9 0x2aea564c6c909d5 0x19cc15a4acb8d32) (w 0x2b3e28b8590959b 0x832568c6ad05b9 0x15542cb476b8ed6 0x93c1c04ad38316))) (q (q (w 0x7841014ad585f2 0x2b6621f861495af 0xb7256dc4230c69 0x77c35883e31536) (w 0x136421084109537 0x2b762cb8599087a 0x13aa56fc65f0dc9 0x812570c47d0226)) (q (w 0x7041024ae384e2 0x18fa573c26f15cb 0x12b2574c5eb04e2 0x1eec4028aeb9352) (w 0x13342be87d10e8a 0xf4132820295db 0x22c14780f5043e 0x40a577cae7156e))))) (q (q (q (q (w 0x6a578c1950166 0x36c431c85710c6 0x219a579c0e101ca 0x2bcc44a891f13be) (w 0x2bce35982dc93bf 0x2bd60d881b31106 0x2bde10282370c6d 0x2a86146868f1541)) (q (w 0x2be607180d90035 0x12aa576c53915d9 0x9e41014afb899a 0x24ec57c890095fb) (w 0x65419b83b095ff 0x2c0e524838e9603 0x1b64582ca090ffd 0x2c2627d86d8960f))) (q (q (w 0x2952585c4dd0ce9 0x5ec2bd4b0d8a3e 0x2c4627686d8961f 0xb0a589c9d90dad) (w 0x2c561a689931492 0x1b6416289b10ff1 0x2c5e35e834f0d42 0xe3a58cc34f0589)) (q (w 0x9241d44b1b8f22 0x2c0c1624b1d849e 0x1fea58fc6a1069e 0x2c861c789f193e2) (w 0x1f0a591c0b10205 0x2c963c184b30e86 0xa8a593c51f0939 0xc6c27d8b29960e)))) (q (q (q (w 0x27cc3f04b2b8d0a 0x1efa4f9c5ff07fa 0x2cbe4058b2d8fe6 0x1b1c3814b318952) (w 0x202c3f9877e9667 0x2cd637b82c50eff 0x87a368c6d10ce9 0xadc59bc3290676)) (q (w 0x1cf43fd86d89673 0x2cf64db86d89677 0x292c15c4b3f8afe 0x2d0614382a29497) (w 0x1a7c5a1c5390951 0x2d1e14382c4968b 0x2d2e3508b4985c6 0xcfe195833f043d))) (q (q (w 0xdf25a6ca010ded 0xdf60b481650602 0x24239cc73b0e71 0x8cc10f473b8522) (w 0xb7c15c82b706da 0xa4c33a4b4f851a 0x20343ea857496a3 0x1f025a9c9b30a7a)) (q (w 0x2d5e3c08b558fae 0x267a5acc293043d 0x202c2bc86d9070e 0x1d1439f87d10ff2) (w 0x1a7c25487bb0f7e 0x13d434186bd08d2 0x1d1635e86d4870f 0x2cd25a5c34f1695))))))) (q (q (q (q (q (q (w 0x27c2454b5b869e 0x1b625aec68b09ee 0xd5459a4b5f8d7a 0x2d8635e86a10a7a) (w 0xeb24dbc9b70afd 0x1fe436c4b6386b6 0x285e50b857896cb 0x12a25b3ca110af1)) (q (w 0x1b625b4c4690d4e 0x28741c74b6b9642 0xc545b7c2a516db 0x10dc2f6841096e3) (w 0x2dce1df863d0c6e 0x15e25bac4690915 0x8c431a4b77967a 0x27fc2bc4b798c7a))) (q (q (w 0x273e35389ce96f7 0x2df631a8b790be1 0x1b5a5bfc6cf043d 0x2d5c16449f193e2) (w 0x2e0e3da87fe9703 0x1edc36c864f0915 0x1ddc39f87410ffe 0x1cc4003473f8eea)) (q (w 0x1a0c39f47318e66 0x122c4f78b428e67 0xeaa39fc4690d3e 0x17c23a0c24f0492) (w 0x1dd631b863d083e 0x1b523dbc76d0fcd 0x2d6416d4417882e 0xad25a1c1b103ca)))) (q (q (q (w 0x1d0c3c14b85851a 0x2e1e0ed821e8f07 0xea23a1c7430ef1 0x1ccc152477984ee) (w 0x1da63b4820c9713 0x1b545c5cb830915 0x1ea63d483fc971b 0x87a5c7c321043d)) (q (w 0x292a193c339064e 0xce62ed866d05fe 0x1fec244864f0db1 0x13aa39ec73d0f66) (w 0x1ece366855b021e 0x1bda3fdc233056d 0x1cac0034a4b8ca2 0x1e4c1ca472b8e5a))) (q (q (w 0x2e4627b848a8e5b 0x12ba5c9c4f70af1 0xd943824b959702 0xe1e29c8386972f) (w 0x2dfa5ccc0c70955 0x156c3864b7f8bb6 0x6341d44b9b8d9a 0x2e7e1498306973b)) (q (w 0x2dee29c8b7b1689 0x2d125d0c6c70e09 0x192c1614ba388d2 0x13dc41d42c38596) (w 0x7a41468b388597 0x2c0c5a44b398362 0xa9432886d89607 0x2e9e1a38b6e974b))))) (q (q (q (q (w 0x2ea625589ff0af9 0x2eae45f8539119d 0x22da5d6c3710e19 0x2e925d7c8eb03be) (w 0x2e9634288010eee 0x127a5adc6a116b5 0x1a9c5ca4bb18a42 0x13dc5138b5c972b)) (q (w 0x27c5c44a2788d2 0x2d225c4c6850636 0x2db41514bb3869a 0x2ede39982a8976b) (w 0xc6c5dcc17116ed 0x177c36a4bbb8d0a 0x17fc0d687b6977b 0xa6c21882470caa))) (q (q (w 0x173c115861b061a 0x1b642ba86f3133e 0x1f4440587ef0daa 0x201c3f987d70ff2) (w 0x1cfc3dd87bf0f82 0x1a1434f84691746 0x130214dc4f50d7a 0xc0c33a430d88e6)) (q (w 0x14e414d4305860a 0x1d612880748537 0x1b3c0f4836f0e19 0x2eb239fc1b1042e) (w 0xc6c41e47b78d9e 0xb345ab84ae8f77 0xcb45c747bf8d4e 0x1fbe11983428f83)))) (q (q (q (w 0xa925abc27b00f5 0x153c2c94a0b9416 0x2eb61e2849c971f 0x2e225dfc4730941) (w 0xd4437b4b8989fe 0x3443df4bc18a82 0x107c31b47bf86aa 0x9440374bc38c7a)) (q (w 0xeb413587c0978b 0x8b415a4bc7875e 0x2f2611886e70cda 0x122a5e5c06300f5) (w 0x4245304bcd89fe 0x8441bf4107820e 0x183c10f4109841e 0x2f462a584bc979f))) (q (q (w 0x2f4e23c85450979 0x1acc075847b0985 0xec411682b297ab 0x268c4f7848a97af) (w 0xcc44c287c097b3 0x2f7604982b697b7 0x2f7e1918333043d 0xad25c5cb8b0db1)) (q (w 0x2f86108828f0392 0x2f8e01f804105b9 0x29825f2c43f0c25 0x7aa2fec5fb0bfa) (w 0x2b1c16d8be7849e 0x2f8c5f34be98ce6 0x39c26182dd05b6 0x2fae05b810297cf)))))) (q (q (q (q (q (w 0xeba5f6c5411341 0xd845ef4bef84da 0x2d8a5f8c3af0762 0x9d4136821f17be) (w 0x11542cc4bf397e2 0x20125fbc51717eb 0x271c42d48059432 0xd724e3c8d711c6)) (q (w 0x28661d683b104ea 0x2bd25fcc54f0b2d 0x2f9e5f38bfb81ce 0x2ff6229854b0b2d) (w 0x2ffe2a2850b0b29 0x6c412480e303d5 0x41a600c2d905b6 0x13fc4ee405b80b6))) (q (q (w 0x177c36b41078636 0x17cc1e985bc9807 0x263c2a08874980b 0xbe43f74c0792b6) (w 0xaca3f7c2b9056e 0x9241d74c098166 0xcb43e0835d1817 0xec4139835c981b)) (q (w 0x18c12c4c0f875a 0x1f04606835d04d6 0xada031cc0f065a 0x24c3748c0d8cda) (w 0x3046244848d09da 0xd6c1b08275043d 0xb62609c3ad0762 0x4341834c1583ca)))) (q (q (q (w 0x306659789a2982f 0x306e356836505b1 0xf041e1840d0da1 0xb4401e81e88da3) (w 0x6840804c1d849e 0x17543738984983f 0xec4116821f0bb6 0x25ea2edcbdb170a)) (q (w 0x254a610c98b0b86 0x2a3a611c94308d2 0x30645f64a8f8496 0x306635380d10a82) (w 0xcb41d8822d0579 0xaf41478a8e984b 0x176a15ec3b1056e 0xd841ad86d30e3e))) (q (q (w 0xb4c49786d08bb7 0xd6c2ed8c1f15f2 0x6841468beb1836 0x176e05d84a085a7) (w 0x2be435885c51255 0x2fac16982d705b2 0xea2169c1a1051a 0xe8c5e546d18702)) (q (w 0x196c33882b8984f 0x1a4423985da9853 0x30b612687049857 0x1662617c9a7075e) (w 0x117431e4c31883e 0x30d621580589867 0x1a61bc35513b9 0x1aa42da47398e72))))) (q (q (q (q (w 0x30ee2a284be9873 0x16e261ec54d097d 0x172447b4c3f8d5e 0xb62621c2eb1883) (w 0xb4a605c3611816 0xb4e621865705aa 0xec4159835b151d 0xb4c60587c1075a)) (q (w 0x310c14681a101fa 0x2be42e4892685a7 0x310c16980b70202 0x195c5cb42d38342) (w 0x17244b74af98cb2 0x25c2169c2d3172f 0x1c84622c5cb0b92 0x79c16e42d385a6))) (q (q (w 0x23f40688872988f 0x312e030807a9893 0x7aa626c2f906fd 0x1c1416c86090c02) (w 0xd444ee4c4f8d5a 0x2a961ba8aa498a3 0xb62629c4ff0db1 0x1b1c1ba870504a6)) (q (w 0x93c16e4c558d5a 0x305262bc28d05be 0x17244864c158d62 0xb4e16982f318b3) (w 0x313262dc6b105bd 0xfda62ec2df18ae 0x318622e8c5f87c6 0x274a3fdc7fb0571)))) (q (q (q (w 0x2407a4c638a9a 0x2d542594c658016 0x1a0c6284c67901a 0x23aa634c31709fe) (w 0x3142635c2f305d6 0x40a636c4ff062e 0x1e6c3cc4c6f8b1a 0x31c640783910f33)) (q (w 0xb5a639c3510721 0x2a9416f4c758492 0x2f0459784ac98ef 0x31e634f86bd0a82) (w 0xadc62b8b4f18b9 0x1ab463b4c7b851a 0xd9435682de98ef 0xa3462a8b3698fb))) (q (q (w 0x32065bf870498ff 0xeba641c1c90571 0x2fea642c19106ba 0x172444e4bfb857e) (w 0x127a169c2d3190f 0x172446f4c898a26 0xb4e16982f11917 0x323619a8325043d)) (q (w 0x323e345809f1799 0x324610782170689 0x324e646824d1741 0xeba64ac66d0e09) (w 0x2f6263ac36118ea 0x1a140834bd988d2 0x1af46388bc0820f 0x1d6a638c69f06a2)))))))) (q (q (q (q (q (q (q (w 0x2c4c4cf475b8f36 0x325e06f80fc9627 0x326617882eb11a1 0xfc25e0c6bd1781) (w 0x326e06384af07a6 0x327647f83171075 0x1c2c383860916fd 0x32861a38706993f)) (q (w 0x2a9e5e08351154d 0xdde14680df06ed 0x18043db8a07193d 0x34447f4a078d52) (w 0x9d41d84ca390ea 0xdc43834ca5865a 0x1b9a653cb7f043e 0xadc15e866d0baa))) (q (q (w 0x1c2a15ec331075a 0x23e2384c7090cc2 0x3d2385c86d01a2 0x267a654c28d0522) (w 0x8d40e44cab8a82 0xe45e24cad8046 0x2f160d88c1c8073 0x185260ec1af1959)) (q (w 0xefc1f546158bae 0x18462eb861087d7 0x11fa2cdc3c30b35 0xef41e8447f8782) (w 0x12c61de84b087a3 0x7b20f4c1b103d1 0x6c40f541ed8362 0x184e2eb861283d7)))) (q (q (q (w 0x17c22f7c5d50bdd 0x6bc0e445f18baa 0x72e0d781ca8393 0x2b620e6c1af0399) (w 0x6bc5474ad98bae 0x2f962eb8be4951f 0x179a377c0b30ddd 0x6a40ea45e78b9e)) (q (w 0x11c61dc847083ab 0xf5a1e3c3b5078d 0x17442ff43d7876e 0x6fe0d381be8bff) (w 0x29f250ac67f1429 0x22c457f4a7d81da 0x2e8e2648ba295ff 0x1bda2edc6910bb5))) (q (q (w 0x1a8451a4cad8d2a 0x1dee33f877a946b 0x2f3258cc6a11631 0x1a7c5e04bcd8d06) (w 0x2f2619d8bc89783 0x2712655c69f1955 0x9c457b49c58d42 0x2b761de8adc95ef)) (q (w 0x2d0a1c3c4c9070d 0x84c5b94b438d62 0xce632c833896e7 0x289a5f0c21b17c1) (w 0x6346074a278992 0x2fa63328be8981f 0x28da2f2c6810bc9 0xefc54d4a378d36))))) (q (q (q (q (w 0x2bb634c8aec9537 0xa6a59ac6a11669 0x13ec5dd429b8992 0x2e363418b8c9777) (w 0x1ae259cc68f1671 0xe8c6494caf85e6 0x2a9e34f8aa69927 0x17f2658c6950d71)) (q (w 0x63403145fd8ba2 0x2d3e62b8b4e80c7 0x30425f3c2bf17cd 0x1cdc0034c118d1e) (w 0x1cbe39780068e6f 0x832003c735000d 0x1d9c10647358eca 0x1d963d283fc841b))) (q (q (w 0xff23b3c7a707f9 0x1eb41fe47a58f56 0x11c63d7847087fb 0x195226bc7c909ad) (w 0x1fb432a47a78fd6 0x1d5e40387568cab 0x1e9a26bc7fd09ad 0x1fcc32a47a78ffa)) (q (w 0x1d663eb87588cab 0x1cd23aac79b0ea9 0x1fd43b247358fea 0x1d363fb874c8ecb) (w 0x832397c7f70e5d 0x1fdc3b3420d8fee 0x1d863f887608ecf 0x1e823c3c7f10f0d)))) (q (q (q (w 0x1fc43e3479b8fe2 0x11c63f884708f43 0x1a3cfc7e50f3d 0x1f3c3a440078fca) (w 0x1d3e3e7874e8e93 0x1e9239bc7cf0e6d 0x1e3c3a947a58f9e 0x1e3e497801a8ea7)) (q (w 0x6a203c4070035 0xef400d43c18782 0x1eae444801a877b 0x6a1d9c3b30035) (w 0xf0c00d43bf877e 0x1006200801a8787 0x6a206c40d0035 0x249c00d47ad9176))) (q (q (w 0x1f1e48d801a8f5f 0x6a3e4c9050035 0x24ec00d47cf926e 0x1f96499801a8faf) (w 0x6a3f5c91f0035 0x24ac00d47ed91de 0x1fce491801a8fe3 0x6a3fac8d70035)) (q (w 0x64208401b9082 0x1fde44684108033 0x1042007c00f0821 0x22943fb4015802a) (w 0x1e3e452878e8823 0x1eaa2cdc1b50b35 0x222c1d947ab834a 0xf0e0da83c28767)))))) (q (q (q (q (q (w 0x1eba3d6c87b0f59 0x22443e347af913a 0x1f2644387c88f8f 0x1f5a3e7c8ad0f9d) (w 0x22a43f247d79162 0x1fae44a87ea8fcb 0x1fc23f6c8830fd9 0x22643f947f19142)) (q (w 0x1fd643f87f48fe7 0x2f2200dc8350035 0x2d0c16b47f78d1e 0x201e1cb8c928ffb) (w 0x2bba41ac6b317cd 0x3c1e04841851a 0x26fc3038889802a 0x3643e4488d88ee))) (q (q (w 0x154444448bb81c6 0x11d42ea85e9111a 0x144c24f89cb08ee 0xf341e048898d1a) (w 0x127c24e888d88ee 0xef246bc68d0a26 0xb1a477c0e301b2 0x300a482c34d01a2)) (q (w 0x1ac42dc491b8d02 0x1e0c163491f83be 0xb94493c80f1247 0x344143835517da) (w 0x154400a492b8d32 0x8e4374492f8a8e 0x19ac49bc5ef1267 0x1a3424f849d0846)))) (q (q (q (w 0xa0a49dc5131396 0x8b40e649bf8496 0x272e0f08ad70402 0x2bbe1aa82e5139d) (w 0x29da5a1caa514ed 0x196432f8c4f01c6 0x2ac05c87ac9793 0x19f433d894097cf)) (q (w 0xba417788d09807 0x32ce30086369927 0x2ccc383825706f5 0xd344804cb58d8e) (w 0xefc1fa4cb786a2 0x32e606c80e311de 0xa3465dc1c50571 0x237a65fc68f197b))) (q (q (w 0x2632660c8e50b8e 0x23f2661c9750b8e 0x262a662c8f70b8e 0x268a663c9730b8e) (w 0x3062664c6990996 0x171c4a44c198996 0x171c4bc4ccb9282 0xc5c41c4ccd8b82)) (q (w 0x7741e04ccf862a 0x24dc3724cd1958e 0x19e433d8972926f 0x3356229859099a7) (w 0x12744f684770779 0x19ec33f88de99af 0x126c211893699b3 0x1a344e886c719b7))))) (q (q (q (q (w 0xdbc5474cdd8a26 0x26f4101820105b2 0x337e0ef86ad0c02 0x1740a4805b0299) (w 0x282c4e7405b829a 0x1761a682e3050e 0x53607180d90f59 0x282e07180d90fe9)) (q (w 0x1804670c1df0b69 0xda61b483ae99c7 0xa8a403cc8d100e 0xd841d74aa99552) (w 0x201e40383ac99cb 0xad2673c5f30de9 0x2f841478ce9804e 0x1fdc125821f17c3))) (q (q (w 0x33ae15e83b1075a 0x33b61598c1d0289 0x109c677c2370bdd 0x1b9c37482b519e3) (w 0x2a0a679c6610cce 0x2a0e37586e90462 0x33aa67ac6c70e0d 0x722675c3310d1e)) (q (w 0xad415b8027046e 0x33de37586e90cda 0x2f861478be1056d 0x9ce139826b043d) (w 0x130a29ac5350d85 0x10841e846c38cd6 0x305e1478c1699f3 0x15e2601cc030d71)))) (q (q (q (w 0xa2c1634cfb9402 0x3c41b182da8517 0x33d267ec6b3051a 0x33d267fc6ab0ac2) (w 0x26a42454d018d56 0x1f4c3e88a0f13ae 0x1b2c3744d038af2 0x15841b58d009a0b)) (q (w 0x8b40e44d078e26 0x342e21280589a13 0x1bea686c0c1093d 0x3432687c3550a7a) (w 0x1ba2686c68f0a42 0xf644d64d11884e 0x28ae28e8a2a9a27 0x3c00a80190f91))) (q (q (w 0x345e06384c09a2b 0x262400780150fad 0x346e025807c9a33 0xb2268ec71319e9) (w 0x11cc0d481ab1a2e 0x3be0778a329a2f 0x270a68fc75b0291 0x1f643e8878313ae)) (q (w 0x174c36b89829387 0x1af448d45d38b9e 0xc763c4831c9237 0x12fa3c4c093093d) (w 0x1aac38649838abe 0x279634889e49a43 0x348e1dc83b50911 0x12f2692c713145d))))))) (q (q (q (q (q (q (w 0x34a63578d2787be 0x2cca695c28d056d 0x1c3c6804d2d8e1e 0xeac1968c9e9a5f) (w 0x2142698c71706ca 0x34aa699c331065e 0x30fa69ac68f0662 0x18f261fc97d07be)) (q (w 0xcc45174d378c02 0xcc45c24d398d1e 0x1c7447e4d3b8d1e 0x240a69ec8ff11d6) (w 0x34fe49a89310e3a 0xd261a486c51959 0x350638787131225 0x350448b871d1319))) (q (q (w 0x245438b898e9a87 0x252a6a1cd431316 0x118431c4d458d22 0x35261ef85b29a8f) (w 0xac1de4d4b8c02 0x353e2f581c89a9b 0x3c00c80150f5d 0x1c3430087289aa3)) (q (w 0x11cc50f47298e0e 0x35163478d449aa7 0x2f6a6aac6b305bd 0x16ea5edc331115a) (w 0x35326abc6ab0c02 0x244468a4d4d835e 0x20bc13e898c9a2b 0x356e18689189ab3)))) (q (q (q (w 0x357625084210a55 0x28ba6afc6071665 0x1a3c19d8d618bd6 0x1a3c38789fa9ac7) (w 0x359600c83be93f7 0x131a3f3c7e70bfd 0x16d26b3c70d178a 0x7942da4d698c02)) (q (w 0x1c3c6b14d6b8c0a 0x35be2e489509adb 0xd946988275193d 0x1faa698c7170d5a) (w 0x255c00c800f002a 0x131c33785b29ae3 0x1c326b9c3df0c02 0x16cc5e28d758cd2))) (q (q (w 0x1abc3008d571ae6 0x10840a24bc587be 0x2bc3fd8c829ae7 0x35de4f286910522) (w 0x1acc1f080f30985 0x358c55287069af3 0x1be26bdc6c70e1e 0x28d237cc6fb0c8e)) (q (w 0x26c44eb82c70ca2 0x1c5c4d38c9e8df7 0x9b44d38c809afb 0x34aa640c71704ea) (w 0x35fe348832f0182 0x11126c0c9d70ded 0x18045e14d83889e 0x361638b86011902))))) (q (q (q (q (w 0xeaa6c3c4731a51 0xf7c1fb4d89868e 0x2c865908b5e9b17 0x26d4244859f0da9) (w 0x33ec4cf46d5941e 0x363630285ba99f7 0x87c59b85eb0dcd 0x364635e8b769b1f)) (q (w 0x19a42d94d938a7a 0xc5c5b54d958e06 0x27c41c74b6b89f6 0x180c1ed85ba93e3) (w 0x262400c8d189b2f 0x366635086f49a33 0x1f026cdc2371709 0x303c0318bc704ae))) (q (q (w 0x11242bf4063831a 0x112627d8578831b 0x2f1e13a826d043d 0x303e0d981af0569) (w 0xae26b1cd63134d 0x2f1c1d54d9d8cda 0x269c30787089b3f 0xec26d0c32d0f82)) (q (w 0x13d447f41998332 0xf641f08d649b47 0x6400a87e49acb 0x26c41634da59302) (w 0x1a8437d4da78f22 0x36a605783be8df7 0x27924e1c6a11385 0xf2c1fc4dab88e6)))) (q (q (q (w 0x36be1ef84be9b5b 0x36c654683d107e9 0x7a237dc34f0df5 0x36ce2dc85b304a6) (w 0x11924e1c9c30af9 0x166a232c3f7151a 0xf441f7459b8bb2 0x12dc57a8be89b6b)) (q (w 0x284424544b7857e 0xada5f4c57915eb 0x95c3084ce999d2 0x13dc540883a9b6f) (w 0x3cc25f4db989da 0x11ec1e04dbb87c2 0x15e450086f29b7b 0x36fe3038b7c9403))) (q (q (w 0x37062f4851d13a1 0x370e30483790e09 0x37160608327056d 0xad26cfcbe11b3d) (w 0x199c3738ce91a9e 0x10ec3094dc78cc2 0x372e30088c49b93 0x7526e6cd231231)) (q (w 0x6dc0ff47618ec2 0xd2c0e882c49b9f 0x180431c41d18d4a 0x374e0eb82d89ba3) (w 0x355e1ef81df1aad 0x352a6eac5570979 0x192436a4d4b8d56 0x1b563e986b90c8e)))))) (q (q (q (q (q (w 0x2f626ebc6970d71 0xc5436b4dd98cfa 0x14bc20185289bb7 0x377629d88588a5f) (w 0x233a6efc5c11185 0x14ec29e88bf0d56 0x378e6ef88c49bc3 0x379e45a8de58d62)) (q (w 0x133c5c94de981a2 0x165a6f5c17d1727 0x37be2a98ded889a 0x59c0b2825500d9) (w 0x59e3d3880880db 0xfaa6f8c44107d5 0x171c4654df3887a 0xd846468c131beb))) (q (q (w 0x33ac45982e5116a 0x37de461887b1192 0x2fac6fcc14d0201 0x37ee17789951166) (w 0x37ec45b871f1bed 0x37f65918df89bef 0x40c08380b91179 0x4040a680e7117e)) (q (w 0xd944678dfd106e 0xb9417788b5116e 0xfc6d84107868e 0x40405d80a90f5a) (w 0x2f5a6ffc8b317d6 0x2f5e38c89a7065a 0x23340838dff0205 0xaf2083c8591bee)))) (q (q (q (w 0x171c46142bd8d1e 0x37fe5e38df79196 0xeb41d7824d0f81 0x233c29887190e12) (w 0x22fc2658c191bb2 0x13fc072869b116e 0x20dc3d688b5132a 0x2cc054814d018e)) (q (w 0x22cc1558beb0202 0x41c42c887b1192 0xfd2700c1030126 0x1c1460080290b62) (w 0x2d0c3568c1b029a 0x2f62600c87b1192 0x22f42a084ff0996 0x53407380b9117e))) (q (q (w 0x1a5433c8093018e 0x30045ecc8cf0202 0x8bc10f82ff05f6 0x23241d683af1922) (w 0x37f441b86d310f6 0x300438c8bd89803 0x22d445b8dfd106e 0x380414c82e505de)) (q (w 0x2f66081810710b2 0x37fa600c6ad1741 0x1c7c1d683af064a 0x2f644668dfb116e) (w 0x41e43d88c9020e 0x1eb25ecc0df0201 0x2fac08080d701ba 0x2f6445a82e51166))))) (q (q (q (q (w 0x1c546274107820e 0xd4416f88cf01c6 0x3246146887b068e 0x132c64d83c50e79) (w 0x1e444d780e7117e 0x26d436c864f0c8e 0x167c39e4dfb8f26 0x37ec63188bf0996)) (q (w 0x26d45af86dd119e 0x68445b83170f26 0x37ee0cb883709fe 0x1c542e08dcb0c79) (w 0x13fc18b89dd119e 0x20d650f88349bff 0x37fe22e8dff117e 0x71c15982390c7d))) (q (q (w 0x233c38a8c4f154a 0x39c07188bf13ba 0x96c6ff80f7029a 0x11746488dfb0722) (w 0xc5c27f85c71196 0x1a4446688c3117a 0x196432e86770d1e 0x22dc43d88c90cae)) (q (w 0x21640cb88370342 0xe46146816b0316 0x232c648c45d07f1 0x1e646394dfb84c2) (w 0x326c63f87c3119e 0xc24464845d0e36 0xae40158dfb0d32 0xe4414682b7029a)))) (q (q (q (w 0x205c0d088b70996 0x5ac0c58859033e 0x38c46b88bd08d2 0x39c45f80f710f6) (w 0xfc2639c8c31bea 0x163c2c3873f0b62 0xfda2c7c21703d6 0x1c1438385b10b0a)) (q (w 0x1ab416c81eb0b1e 0x85c17f8c71119e 0x31cc46687ef0686 0x22fc01583091bf6) (w 0x38c15c87fb056e 0x22dc07b814d01ce 0x65c0cf88170342 0xa340b5818b10b2))) (q (q (w 0x170c52142ff8722 0x1eb45f181e7118a 0xb743fd80a9016e 0x21ec46486ad1686) (w 0x22cc17f8391051a 0x22f427689ec8687 0x1acc45f8c6d18a2 0x32b22c7c3170cca)) (q (w 0x1fe46dd89d70a62 0x31b43d68b5f117e 0xaac05480b709fe 0xd4435e858f18f6) (w 0x19e418b8343119e 0x68445b887b1192 0x62c42c8197106e 0xaae45982ff0722))))))))) (q (q (q (q (q (q (q (q (w 0xb6c62e8be106fd 0xbfc1c8828d18ae 0x6840c586f11166 0x163e38d86e48687) (w 0x1b9a1a1cde50685 0x2d0c3638c7f1b36 0x23341a188cf0e22 0xa341c882ff0556)) (q (w 0x22dc4ca82ef1166 0x21ec46481070342 0xaae289849c820f 0xd8c63a8c8d0759) (w 0x1ab440342ff81be 0x2f1c672434386ca 0xe466098325191a 0x72239fc995116d))) (q (q (w 0x1ac462348078056 0x311e17288b49487 0x31b635486011901 0x2c42639c2fd0241) (w 0x3845114c758612 0x320600787ac9447 0x22da64dc7430551 0x37e445a4d9b85de)) (q (w 0x37e608180b905ca 0x12b26fdc14d01fd 0x22fa6ffc57913fe 0x39c2604e018986) (w 0x14c429d88bf1c07 0x23341cc86e89c0b 0x31c27684fb05b6 0x2d543ea84ad0af2)))) (q (q (q (w 0x17ac6fb4e0782d6 0x2334705c6e71c13 0xd9410f88cf1956 0xd1c1cc824f06b6) (w 0x21ec46482db158e 0x19cc32e866b0cca 0x383e1e6849c9c1b 0x3dc0a68dff09da)) (q (w 0x3832708c16b018e 0xb6c1cf8e07101a 0x19940ca88371c22 0x119c339865d0cd6) (w 0x22fc29d84cd0d32 0x381e0c4885908e6 0x32341d586251a49 0x1eb2312cba10c12))) (q (q (w 0x2f9c14a84a1079a 0x22fc0738d7905b6 0x18046f14e0d899a 0x38345bb86bb0e0a) (w 0x189446684fb0636 0x23243568bc91c0a 0x2eea5e4c67f10f6 0xb5a708c53d0d7a)) (q (w 0x3dc5f383f50082 0x79c3d64e138942 0xb5c2e08295118a 0xf340a688c305b6) (w 0x38567038e139c26 0x39c70884cd117d 0x197c34682db119a 0x381c5e488cf1c2a))))) (q (q (q (q (w 0x65441b818910b2 0x2f266f28df702d6 0x267c35e8b3b1011 0x18fa59dc4fb0636) (w 0x111c22588cb0bd6 0x1bdc35d8e0a9c2b 0x23342bd87d113ae 0x382e33f86951676)) (q (w 0x382c2768e090dd5 0x2cec466868d1c2a 0x87c46786950a7a 0xe6c1b0835b06ca) (w 0x23245e483470732 0x205c0c4885910f6 0x22d40ca8837033a 0x19fc17788b705ca))) (q (q (w 0x41c4608df902d6 0x37943468e129793 0x177c4614e09873e 0x15ec3e989b50dba) (w 0x13ec33f816b0896 0x39c41a4e0b8636 0x133470688bf0cbe 0x232c38b88cf1c22)) (q (w 0x381470488cd1c16 0x381c5e4839f1bca 0x62441b881710b2 0x22dc45a8195033a) (w 0x23046fc82ef05ca 0x193c5dd4835820e 0x62441b8859191e 0x193c5bb4bc9832a)))) (q (q (q (w 0x1a2c647831b1bcb 0x13d42bc87d3141e 0x381e07381009bf3 0x37e4704cdfd106d) (w 0x15e43e98a0f1792 0x325a5e4c4f5099e 0x14ec24588590126 0x325e70388bf08d2)) (q (w 0x323c6f084671c09 0x6540c4883710b2 0x325e27a868b192e 0x36ec25f8bc5096d) (w 0x233c45f8e0501ce 0x2164708853b1bc2 0x14c40ca8189106e 0x2f646ee88be896f))) (q (q (w 0x112c46584b71c0e 0x325c50787d30afe 0x230426784f51792 0x12de41a88bd020e) (w 0x381c5d587130685 0x233a64bc87b1192 0x21646f0853d1a3a 0x325e2988c970312)) (q (w 0x10412985b103d5 0x382e3898ba09c0b 0x11c02485fd1189 0xc2419a812d0ffa) (w 0x11e45c88791192 0x232c2e183df1189 0xd4c02386e90e3a 0x159c4d48a0109b2)))))) (q (q (q (q (q (w 0x197c7028e0b119e 0xb5c260843d0cda 0x1acc07384c305b6 0x119c234846b117e) (w 0x275c5ae86490c9e 0x1f4c3e88755141e 0x27c27b8b930fb2 0x6540c4883710b2)) (q (w 0x11e4608c97099e 0x1262258a271c11 0x232c096c71d0721 0x11c70388bf0092) (w 0x21ec46484b7119a 0x20d445e81071182 0x31c27b8dd8808f 0x40c08088370126))) (q (q (w 0x1a642678c971bfa 0x1260ce8e07117e 0x2f2429d8bd910b1 0x381c45f8049119a) (w 0x23040238817033a 0x11e41a88bd020e 0x21640b88b23106d 0x1260b5814d01be)) (q (w 0x11c1a9c16b0202 0x37fa023c1071182 0x2eac23484c90d3e 0x233c06380e7117e) (w 0x2ddc14e8d02896f 0xd4c35e84f50d16 0xd8c42c853d068e 0x230441a88bd099e)))) (q (q (q (w 0x11c1b288cf020e 0x27c27b8d0286a7 0x1a2c0b58195106e 0x14405881448bfb) (w 0x12dc27684f7106e 0x17f4080814d0092 0x133c1a988cd191a 0x87c46788590a7a)) (q (w 0xd841ad836506c6 0x21ec4648047068e 0x20d445e81071182 0x39c56384c2808f) (w 0x11e0238d9a80a3 0x275c25682c10ded 0x2f7a1a9c6a7135e 0x311a25bc333185e))) (q (q (w 0x14ec6ff4047808e 0x216423486990bfb 0x39c06f8049117e 0x22fa41ac4cf018e) (w 0x289e298853b0982 0x11c45980b301fd 0x20d427a88cc9793 0x23045e489951542)) (q (w 0x22dc05988bd020e 0x2f2602388b315e2 0x3784513847b117d 0x61c0814bd98a76) (w 0x311e06e8100985f 0x2a43d64c97830e 0x30be64b8c2f016e 0x1eb26cdc0b701fd))))) (q (q (q (q (w 0x197423d8b4f016e 0x23242988bab0982 0x23325a7c37710f6 0x24c4eb8b39133e) (w 0x2d3c5c98d030fa2 0xb6c16e8c57068e 0xa3433e84cf1192 0x233c34a84f7106a)) (q (w 0x12fc5d54b3986ee 0x404049815d1a06 0xd1c02080091bf6 0x379c16d82dd1672) (w 0x19f42678377119e 0x57627b8835051a 0x22fc1e08be3097d 0x14c429d8a2717b2))) (q (q (w 0x11a47004a2790f6 0x2f8c049848b08ce 0x2a407f4b399bf6 0x283c59c87ad169f) (w 0x5f45138b930fa6 0x2164146867d099e 0x20dc27b88351b36 0x37a46ff4a279182)) (q (w 0x1acc6f088bf08d2 0x57442c86b5144e 0x22cc4ca82e9099e 0x5f445e84f7008e) (w 0x2f2441b81071182 0x37dc6b18d9e82bb 0x232434783310e26 0x197456646b590f6)))) (q (q (q (w 0x8dc15989c109d6 0x100c36685f10422 0x1c0c3038014944f 0x2a4333866d0f5a) (w 0x17b415982b5016e 0x23246cf89a7046e 0x546404acd90f6 0x35f430385ed0032)) (q (w 0x2b3432b86590e06 0x62443d88c9144e 0x1aa46c285f0944f 0x170415988c5046e) (w 0x193c507848b0126 0x14c45c989b90fa6 0x21ec464816b144e 0x233433e84cf09ee))) (q (q (w 0xeb2513c5dd1186 0x2312566cca5134e 0x230c1d58c6d0b82 0x18da59cc8c910f6) (w 0x2ce41cd85c11b96 0x21ec4648acd144e 0x18243ba4a279186 0x289c3e0832d04da)) (q (w 0x41c460887b1192 0x289e46188b31bea 0x5ec42c8c2f102d 0x3446644b3982e2) (w 0x171c38b88ca97b3 0x22f441b88c3144e 0x57445b86b50a5e 0x41c5e480471166))))))) (q (q (q (q (q (q (w 0x289e1b388588d6b 0x2d7c4664c2f8a7a 0x289a640c3090662 0x22fc6aa88b506aa) (w 0xd1c507848b08d2 0x133c5c98d030fa6 0x2ce407f80930cfa 0x289e4678c2f09ee)) (q (w 0x22fc5d584691bfd 0x16a44de88c4985f 0x1a3c1668ce9039e 0x1bdc46685f30ca2) (w 0x275c64089b31a1e 0x1f4c3e88783136a 0x14f41aa8b930fb2 0x36c07087ad10b2))) (q (q (w 0x20d445a8c2f01ca 0x233c34a8a27018e 0x13dc267867d0d6a 0x2ce40ae88b7117a) (w 0x11c4598bc9106e 0x33ca0aec1071182 0xac64146b59b8e 0x199c2ed82b90ff6)) (q (w 0x1a4405d887b0cca 0x20d602388b302ba 0x133423384ed1bfd 0x2eac2ed849d144f) (w 0x39c34a802b117e 0xae446780c7029a 0x26541468c5518ae 0x2cdc45b883702fa)))) (q (q (q (w 0x21ec4648331067a 0x20d405d81071182 0x11c459815d0d22 0x176c11b88069793) (w 0xacc33686730dce 0x1a4405d8bc9056e 0x201e02388b302ba 0x205c1aa844b15d9)) (q (w 0x1c740ce88cf1196 0x114403b4aed8e26 0x216445f8aed0346 0x31c06e80e5006e) (w 0x72411680ff0206 0x2ce401588c1183a 0x143428e8837002a 0x27b468688b51a9a))) (q (q (w 0x19cc148828d0bb6 0x230446482b70566 0x57434880bb020e 0x2bb640380471166) (w 0x2f260158dfb1329 0x27b424e86730572 0x2bb419886df116e 0x57434880bb100e)) (q (w 0x289a403c0471166 0x14ec2ed849d0d32 0x39c42c802b117e 0xddc0638049029a) (w 0xae43fd872718ee 0x21ec464873f051a 0x1a4405d81071182 0x201c02388b302ba))))) (q (q (q (q (w 0xadc1d281028093 0x1cfe34880bb0ce6 0xae4513c7fb0391 0x232c38b88ce95db) (w 0x26e44eb85df17da 0x37fc2bc864f0fa2 0x22fc42c84cd0a76 0x3fc06380e501ba)) (q (w 0x22d434d86791186 0x2bb4148828d0f5a 0x13ec59c86910176 0x2bc446088cd106e) (w 0x5740248107100e 0xaca59cc0471166 0x2ce40158103074a 0x2ec024873f0bb6))) (q (q (w 0x12602388b302ba 0x1cfe5bb864f1bfd 0x5c445b8af1106d 0xddc4ca4b3982ee) (w 0x14ec6d08859116e 0x230443d88c90a62 0x11c4598049020e 0x14f459c8b76985f)) (q (w 0x2f2445b4b398d7a 0x20dc3398af10572 0x13b427d89ed093a 0x233405d81071182) (w 0x22cc0ae8691100e 0x179402d4bc9808e 0x37fc3ec864f0eb6 0x22fc29d84cd0af2)))) (q (q (q (w 0x39442c8817068e 0x6240ce83ab018e 0x8b407f883702d6 0x7245788221184a) (w 0x353434d88b71186 0x176c4f288b5132a 0xacc3398291051a 0x231c45c8879056e)) (q (w 0x57434880490176 0x41c46080471166 0x16e5e48807119a 0x13741cc8707119d) (w 0x22dc2668b3909b2 0x265445f88590a56 0x53407280dd0276 0x10843d680ff0206))) (q (q (w 0x176c4f689e51aee 0x41c46080bb10f6 0x57402488350cf2 0x201c46680471166) (w 0x12602d83091792 0x37fa0a6c3cd0391 0x31c06e816b1bba 0xfc2110c0ff0206)) (q (w 0x10745d58c2f07d6 0x31c2958dff07fe 0x2fac07f816b0276 0x53424e82210f5a) (w 0x1fec45f8699099a 0x11d423b84730572 0x16c024867308ce 0x2ec34888071792)))))) (q (q (q (q (q (w 0x230402388b302ba 0x1e741e34047820e 0x26dc36e40498e56 0x41e34882b680b7) (w 0xeb20aec2950f59 0x1a7c4cf422186d6 0x1e7623984c28bcb 0x1eb2403c14d0939)) (q (w 0x189240bc0c3015e 0x325460d48359ac6 0x27aa463c1e50c1e 0x15e24cac3370a42) (w 0x201c15c49b7969a 0x7ae12481ea900f 0x18fa59cc5130dd5 0xc6c4ed4b4d88ba))) (q (q (w 0x276e34586bd09fe 0x32c25d5c0f30f39 0x11742cb4bc98cf2 0x6a40d582c4984b) (w 0x31562e38930985f 0x320e3908c81924a 0x28b264ac5c71249 0xc045474d85868e)) (q (w 0x2a7a6cdc3b1075a 0xf3424d4d9f8d36 0x13d43418d229b43 0xadc1488d4c9b8f) (w 0x27142594dcb8566 0x2141d94ddd8a82 0x2f042a08c669bc3 0x1a9c1dc83b701a2)))) (q (q (q (w 0x13dc0be857898cf 0x348a6f3c4c90a72 0xa926f4c68309fe 0x133c04f8b5d152a) (w 0x18243844df58cfe 0x37f634d86b89bf7 0x2d126f0c0b91bc1 0x378424f4e01935e)) (q (w 0x382626786b89c0b 0x19fc7028e0d9232 0x1a6c26f84e705ca 0x33be67782b29c27) (w 0x2a470ac0b70765 0x1ba4376871d19de 0x100c70988d50662 0x33be49a84df09d2))) (q (q (w 0x246446a82e51c11 0x33bc33b868d0d1e 0x3822677c69b126a 0x2241d94e138cf2) (w 0x127448e83cd1ab6 0x24646f089e9099a 0x1a6c6adc2e51c26 0x349c48e4e178cae)) (q (w 0x24e42e08ba31252 0x1ec449889af0e2e 0x24942678dc7192a 0x385c46a86911232) (w 0xeaa693c657076e 0xac449c85f31b0a 0x2b9c1028d7d0eea 0x11c49889d704f2))))) (q (q (q (q (w 0x384c64a87b105d6 0x1a4448c84cf1b8e 0x1b4c34d892d1116 0x356c46a42b18cae) (w 0x1a6c32b8d270562 0x384c70289188563 0x33bc158869b05ca 0xac627384e509be)) (q (w 0x71410f81190765 0x2bf41028ae703b6 0x11c13c85c11252 0x27b448c8e1305d6) (w 0x222c4928c951262 0x137c677869b125a 0x46615888d509ce 0xac629d81711bfd))) (q (q (w 0x22407e4cef81a2 0xecc6adc0851a4f 0xb945064d8597d6 0x137c27285949b8f) (w 0x4644908c830342 0x1704492411991da 0x2fe05f8e0e9907 0x127a70bcc831251)) (q (w 0x27a270cc4c10cae 0x133c54f4e1b8d36 0x1a3c48c88d51c3b 0x387e49a869b0d1a) (w 0x2464710c67d1c11 0x3896174869b1c47 0x1ae4713c67b1249 0x139c7028e249c53)))) (q (q (q (w 0x38a270fce1f09be 0x37f2715c2e90d36 0x1c6c4fc4e2d85d2 0x248464084df09ca) (w 0x381270fc9351c3e 0x23b2702c4df09ce 0x387e08c89031c3e 0x1af41a787e91635)) (q (w 0x16440b587151272 0xa1c1dd83b90b26 0x24c422e8e2f862a 0xba434d89250b8e) (w 0x137c2728e318cf2 0x4644818e1f11da 0xba44f48e1e9c67 0x23b434d81191206))) (q (q (w 0x38de2e089289c6b 0x132c48e84bd07be 0x1a4449289191c6a 0x139c32b8e3311aa) (w 0x166c1824e3389ca 0x170c49843058236 0xc140cb859308ba 0x12f404483df1252)) (q (w 0x2464265891d0982 0x137c27284e71c0a 0x19e4174869b0d72 0x38d633c8e2c860b) (w 0x240c70f830511d9 0x2462182ce330232 0x24747028e399572 0x1a6c27383051446)))))))) (q (q (q (q (q (q (q (w 0x387c33c88ed05d2 0xc1671981191206 0x27861dc83b713c1 0x2c8271dce351205) (w 0x65c41f831709fe 0x11743924e3d82d6 0x38f471fc5950b26 0x24743558939069e)) (q (w 0x381448c8e3b0996 0x240c17484df09ca 0x38cc18286790da6 0xc1608c8e1f11da) (w 0x130404483cd0765 0x139c702849d0cae 0x38166f084df09ca 0x24647028a131239))) (q (q (w 0x19e418289211c26 0x46448182e91c3e 0x38d208cc8ed0d36 0x13347154305899a) (w 0x387e2668e2c9c0b 0x1834719c3db0b65 0x17244924e3b8d52 0xc0c15b4e419172)) (q (w 0x18043814e438242 0x38144814e458d52 0x27a449a4e4791da 0x347e68f87c29c93) (w 0x17c13187490edd 0x904038862103ea 0x28dc0a5857d044a 0x1d6c3e8838f0726)))) (q (q (q (w 0x1f0c4d787990f06 0xd34174800307f6 0xba435c407182ee 0x98e23989d4844b) (w 0x3a310ce2b1205 0xecc08e83cd164e 0xf7c70b4749925a 0x1d2404484c30edf)) (q (w 0x11cc35582631a26 0x1fa45b247499bc2 0xeec1dc8287062a 0x24c421c8b7c946f) (w 0x642e384bf0886 0xecc6b289250112 0x23542ed89e50842 0x19e435e8727146e))) (q (q (w 0x1a6c496888b0da6 0x240c3a4893908e6 0x1abc494474989da 0x359404484c30b82) (w 0x12841e689250766 0x1d2449a868d0a3a 0x3784239892d1116 0x359404484c28e93)) (q (w 0x195c1e683c90766 0x37843a4849f093a 0x1884267891908e6 0x222c4908e47123a) (w 0x188608c88ed125a 0x38bc1d9854b0031 0x24b422e83cd0792 0x24d449285c71262))))) (q (q (q (q (w 0x127446a86770d1a 0x11cc6f089ed093e 0x38b23a4c2e90d36 0x14c09f4b278cfa) (w 0xecc08e800f00a7 0x62c08e413f925a 0x11540074b65832e 0x3842a784c50b26)) (q (w 0x152c22685929c57 0x474058813e9c8f 0x391c49683b31c56 0x35263578d48827f) (w 0x32026adcd5b027d 0x38ae2c386eb0bd2 0x1abc49885c31251 0x38ac2c884c10e36))) (q (q (w 0x6471e8455126a 0xd3463184c51272 0x2184047808905fa 0x65c0c58b65023e) (w 0x1d2448c867d1ab6 0x37723a4c2e9125a 0x356e06883b9076e 0xee41db8d1f0965)) (q (w 0x24d44fd89309a3f 0x273c18b826111aa 0x1e643c189930726 0x295448c4ddd869a) (w 0xba46ee4e2b8996 0x235471889349bbb 0x132c48c89ed11ae 0x377429887c3095e)))) (q (q (q (w 0x34468f85411272 0x21404782fd069a 0x20fc08f881f10c2 0x65c0cf818b16ca) (w 0xee444583b702d6 0x1d2448e869b020a 0x38c61748aca9bbb 0x349c1d94e3d9206)) (q (w 0x37746f0849d079a 0x23b408c89030c42 0x349c55d89189a4f 0x1a6c08c8749123a) (w 0x1884476890305d2 0x181c2a887088e93 0x47c00c83011577 0x27bc6914d27823a))) (q (q (w 0x19f434d84cb13c2 0x23c04484c093df 0x1534355859716ca 0x2b4c43089ef123a) (w 0x6400783b2811f 0x24b420e84531a47 0x144428a8d269bbb 0x1c54569808f1232)) (q (w 0x162047c4ed125a 0x1941be8079041e 0x1e600580890032 0x14c403c8c731c85) (w 0x275c1c6899f04b6 0x218440f86910f32 0x5e446a88030ff2 0x28dc36c816b02de)))))) (q (q (q (q (q (w 0x19e435e83171642 0x144428a8935107e 0xba4276892d0a26 0x23c49c834f0d36) (w 0x46431087491bba 0x291203cc8ed1206 0xc4c047c2a5152a 0xed41dc8287013e)) (q (w 0x24721bec67d05d2 0x195c32e8a231572 0x7147204a378cfa 0x235451b82bb152b) (w 0x48418182fd06fa 0xba434d883f023a 0xf641fb43038766 0x132c639c91d146f))) (q (q (w 0x1464007867d0d72 0x13b449683b30606 0xc0e6ee869b05d2 0x131400c842107f1) (w 0x22435c84cb123a 0x1e448c867d0606 0x18843a4892d1bba 0x23b434d890305d2)) (q (w 0x246203ccc810232 0x19e433e89350a26 0x2dc1be88d48607 0x37841d9883f1232) (w 0x13b403c80850266 0x1e647689030e92 0xc6c49a871f0759 0x235414382e5054a)))) (q (q (q (w 0x2dc17e83010e86 0xecc090883f0f72 0x24c0428133148a 0x19f427683b50772) (w 0x68408141338342 0x2182099c1330c43 0x291648e874993de 0x2462693c09f0549)) (q (w 0xc9415b41338266 0x624294811f0d1e 0x2140998d85032a 0x19f45294529811a) (w 0x248434d8919099e 0x377652988d49b0b 0x2484267869b0a52 0x14a648c867d0266))) (q (q (w 0x390e17e832f0241 0x2a567218a950565 0xecc6c288d5016e 0x22e2099c1330a52) (w 0x2a541d945298b92 0x62407e4a959bc2 0x1bbc17e811f1b0b 0x2a54044808d056e)) (q (w 0x285a046cde10d22 0x22407f411f8a76 0x390e54388d4952b 0x391e0ca81890239) (w 0x3784725ca950206 0x46403c81331c9b 0x1abc261413391da 0x29ce13c8a729c9f))))) (q (q (q (q (w 0x392a50fc6af143d 0x133c490813f010a 0x1ae409980790232 0x392a099c8ed0d36) (w 0x4fe6f080790232 0x4ce09f81331231 0x23b434d813f1c19 0x1e409981a11242)) (q (w 0x24747268e388267 0x23b434d81190266 0x21470a413380f2 0x366e6cd82b2827f) (w 0xeca09fc13f1c95 0xadc1598291038a 0xb9409f88d49bc3 0x1e408c88ed0266))) (q (q (w 0x246404688d48267 0x1e4099867d0cfe 0x1c8462a40798232 0x46613c81fc811b) (w 0x4ce6418a1f1251 0x1c2209fc3df07e9 0x1bb2641c6070ac6 0x37f270ac68d0a42)) (q (w 0x248c3e14e398cf6 0x39363468c889247 0x347e068853b1a3d 0x1b1c3f486a11271) (w 0x39461dd83b90d76 0x370a729c0b101f5 0x10f42614dc38d8e 0x92c5614e558982)))) (q (q (q (w 0x24b444583ad0762 0xedc35384ae9587 0x1a9c68f4e578772 0x39663b882a49a3f) (w 0x23a72dc18701f1 0xed41dc868b013e 0x127c21084a0811f 0x35766ae849e9cbb)) (q (w 0xe3a72fc27b00f9 0x1e444c94da79b4e 0x398e35e8a349cc3 0x3444e786a71649) (w 0x1534430891d069a 0x14c41dc83b70aaa 0x1af40b38e629ccb 0x14c473289390d42))) (q (q (w 0x1a1414383bb0772 0x328635d8ca09ccf 0x39a625e803f0981 0x12fa735c4230bdd) (w 0x1d643c04e6d87ce 0x39be21c80148eb3 0x1e9a738c03d0985 0x116c00a4e738d76)) (q (w 0x16542cc84e50872 0x2d9406e81689ceb 0x36dc3834e778022 0xb8c1524db78e06) (w 0x246273cc2870d0a 0x3741b34e7b9406 0x1efc3b087469cfb 0x5d4328805f0bea))))))) (q (q (q (q (q (q (w 0x1bdc0a78d3f0bf2 0xd544d98d0f1a3e 0xbac73e886101a2 0x240c34d800307f6) (w 0x20343e1875b0a72 0xee41db8b4516aa 0x133434d8e29099a 0x17e2668dfc8007)) (q (w 0x1c5c640414f8cf2 0x41448180031272 0x19cc36f82b68007 0xfee05d85db093a) (w 0x23b403c8e050005 0x1b7e29e88608007 0x28aa3a3c55f0029 0x1d86239875b8d1a))) (q (q (w 0x4823dfc6410d71 0x2ec2274c6cb09d2 0x260a515c68d016a 0x137c08e801507ce) (w 0x235405d89ed1cba 0x1a345158e2d0cfe 0x24b4593891908e6 0xf9e48e80e50022)) (q (w 0x1c9a593c4731455 0xf9e2b5838307ce 0x12fc2728e470201 0x343e072801107c2) (w 0x12fc27287470239 0x1d1e00883e10ec2 0x391a68fcd0f1205 0x2ec4f680fd09be)))) (q (q (q (w 0xd741d44e0588e6 0x24741f38d1e9c53 0x1c9c290874687cf 0x3940088e0513da) (w 0x28ac3a34e0588e6 0xa923a3c47301ca 0x2d43b8883f0636 0x3fc73fc7e90126)) (q (w 0x19fc3a389350d7a 0x381446a828705ca 0x24e41f384cf1232 0x1a6c1dd83b9125a) (w 0xf9e48e80e50ad6 0x3943a3c473152d 0xf9c68f8e250d56 0x23b403c8003123a))) (q (q (w 0xf9e22783f88007 0x385a68fc3e11519 0x22e413c820303c2 0x381634d86b905d6) (w 0x388c23980e50265 0x1e4687890305d2 0x387a099c8ed0d36 0xcc46ee4d0f8cfa)) (q (w 0x133434d8d0f1206 0x38043d84ddd8cfa 0x23544fe8c111272 0xee41db86b905ca) (w 0x1a6c33e84cd076a 0x8826eecddd1c7a 0x1ae417489031c8e 0x4d409042218d36))))) (q (q (q (q (w 0x2d1449c822105fa 0x373443087b1135e 0x377427684df13de 0x133400883b9076e) (w 0x20fa09ac67d0902 0x2cc225849102f6 0x3e4498881f0126 0x624702806301ba)) (q (w 0x27bc48188d510c2 0x384c27a82e905ca 0x24b44458135126a 0x2474266869b076a) (w 0xd9c48141358cfa 0x139c26f849e8443 0x17c17482208923 0x15e202fc0dd1c4e))) (q (q (w 0x27ac1d684ed02d6 0xd1c1aa83311272 0x19fc163893511aa 0x1a6c32286770cf2) (w 0x392a110c69b0d72 0x235405d86910922 0x1f44481822105ca 0x1f0c4d780710f06)) (q (w 0x2184068853b13c2 0x133409a891900be 0x1e40828133123a 0xe00188ed0d36) (w 0x4841a084e713d9 0x1ba437282fd0472 0xe0c346851309d2 0x17c38d8c8080bf)))) (q (q (q (w 0xc49080790022 0x13940c8859480bf 0x1ba417e81210236 0x1a3402f89030e3e) (w 0x13a400189210a26 0x165202fc0790022 0x39da038c1a10e3e 0x48400a830100ce)) (q (w 0x218403884df0a2e 0x1ec429889af13c2 0x24b41db848d1406 0x4434d83b50772) (w 0x366a099c67d0996 0x24c04f88d50662 0x24b438f81a10266 0x38b44814133907e))) (q (q (w 0x2464265867d0266 0x2484476807900be 0x38c4476405f8006 0x2b0c18083ac8267) (w 0x240c38f83370dd6 0x17c0cb851b0266 0x39ba099c0031242 0x1b942cc85950846)) (q (w 0x88606e80fa826b 0xba41a78d5b10c2 0x1c7c38889031272 0x127c155866b026a) (w 0x246434680b50922 0x1e449681970266 0x17c28d88ed0d36 0x1ba202fc0031242)))))) (q (q (q (q (q (w 0x153c08e41338cd6 0x1d64163413589ca 0x1c6c73a44e98292 0x1d6661886ea8cef) (w 0x2d9428d86771901 0x4449684e5026a 0x17c48e80e51466 0x17e001892100f2)) (q (w 0x38fa33bc0e51579 0x1bc463388610316 0x137c27289350706 0x264c5248904903f) (w 0x62c0cb8861107e 0x165438a8c809467 0x235414383151466 0x1ae4265891913da))) (q (q (w 0x19e434d881f1272 0x1394273893505d2 0x139e33b891d09be 0x3ba33bc6af1c2d) (w 0x2cc46a481f8a9e 0x3ec25f8e67026a 0x4d600880e507c2 0x319c49c8a8d125d)) (q (w 0x24b401f80dd10c2 0x24c05d8e7a957b 0x235455e80fb1863 0xed41db85311cce) (w 0x2a3400a4abd85d2 0xc0473b803b00ce 0x246405a811d0242 0x247455e892d1596)))) (q (q (q (w 0x445b282e9026a 0x4449a8b650206 0xc490805f09ce 0xa9209ac8ed00f2) (w 0xbf41d644e7850e 0x374163811b068e 0x1c640088101018e 0x26c43f486bd1272)) (q (w 0xb9418d82a50ee2 0x2d446a883f050e 0xeec1dc80930176 0x40c0d086790d36) (w 0x30ec00a4abd8342 0x3941f084c5151a 0x235453f84cb123a 0x246433c892d15e2))) (q (q (w 0x3745224c67957a 0x20fc27f810101ca 0x68455e891918ce 0x2af622a8592948b) (w 0x240a633c54d1849 0x17c49a8135148a 0x23b403c80031242 0x17e24689188007)) (q (w 0x1a6c2cc871b1c91 0x1c84174890280f3 0x27b203cc59900f2 0x24742658919111a) (w 0x11744458c611b16 0x3fc01f8cd6826b 0x242446c0bb079a 0x36c054829108f6))))) (q (q (w 0x80413481ec948b 0xfe26adcd4d040a 0x11742e08929026a 0x62c4304135924a) (w 0x373c2d149e193c2 0x2d3431e85dd0b62 0x16c622e83bb076a 0x9e46e7c2251205)) (q (w 0x1c846e74ddd8d36 0x16c471b4e018d36 0x1ef43ed8a411bba 0x117403c89e11c02) (w 0x1e6294867b0d36 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,12215083075),(3,14794586003383372529668),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(28,113260906135695),(35,11274756136),(36,247610979993596671374374518788),(40,1108003719122182310),(41,4462669916623847844076646281920645),(45,2535588435190149223542019976560672),(46,287228385649131817761157406740),(47,841863304062539149230029168660),(49,77379886400857008009109649),(54,549707643026093256057979797638),(56,1139534415682830529),(58,6494042135700511531148),(60,596755109129928919771372871735),(70,1157548812245180483),(71,227806659374310734096006266909),(94,846776247090651269),(95,120960574529669),(119,122060220391559),(131,959370086871089300),(132,1144019871287582878),(140,1085473624411127972),(143,2393564521407059343750802237030431),(150,76473450475217251263070368),(153,9445872510600199430332),(154,8892344074402588729411),(159,15503909060),(166,959375034069352613),(167,563003285574189111),(174,6752314567678965612584),(179,115759148765143262890180658),(198,106389051208817216424509457),(204,9445602263833278390417),(223,10773348923201055662084),(228,94569275629700),(229,98967322140804),(230,98967590576260),(232,93695551342177711003418671),(234,10847144907794660253702),(244,819750800968704134),(245,1035925232349929606),(246,1035927981531652230),(262,14499618255385133416482),(272,87971601744007),(274,531488533610242103),(305,140202162692255),(313,8633945523490613641361),(325,93696104730989123407626259),(333,314474552673922235021151223861),(336,11363464596172608667668),(341,1139534415078654100),(344,2393564521407059343750799619760150),(345,103366241058964),(350,77380587377131808972079252),(353,11437260579666835849238),(357,6715317457704702353462),(361,15099961385),(363,104465886920854),(367,1107989974220185750),(383,633901773306150847883991318687),(385,123709890142275),(386,563003285574262839),(390,1108007568553975958),(398,117268165960611931365933084),(403,8633927506343123763357),(412,75867068865325044331724948),(415,9335106447525364908189),(417,633902378470221583083231264928),(420,1720444882952659003),(425,8376949639953824254176687850725431),(430,8633945526239057166495),(435,12953313430),(436,9445881489758954578080),(443,140200014946463),(446,27808430099405914495164445),(451,38388006895679902000398401),(453,93391917921215851992055840),(456,633901773564589917999614673056),(473,80273342496835),(478,887298196832829572),(479,896305396087570564),(480,950348591616016516),(481,124804368744580),(483,1459221259950268420),(488,116561924366468),(491,1468229558850871302),(499,16174932164),(501,1035945575865442438),(509,9482765998747148648629),(510,15053020595190753755202),(512,923326993851793540),(515,932334193106534532),(518,986377388634980484),(520,119860593524899),(523,114852565098911131373248581),(548,106390084249006641569333277),(562,1080987069697278096),(568,14647120165776485146642),(575,981902380739747986),(584,1098998719897100436),(590,120960574849172),(594,1130537661654278292),(597,12617996333166656798742),(600,1103494072113733764),(603,42540468498610616323421894760729936029),(607,122060220711062),(610,123709488226454),(619,126035018123768025208995866),(627,93091568025198314727579668),(628,19608019637851744244579809760379093014),(663,1135030266232471708),(666,14093884494344469831742),(711,76473782561672966145056988),(717,1884387),(745,1711506404651393084),(749,117112082825397),(754,14093884498192559169598),(755,13429734148748914294828),(759,131957301805228),(760,138554371571884),(766,2393564521407059343750799686885398),(767,13503521126143398363182),(776,1080995317645164718),(777,1144046262788145326),(778,1144045712428351662),(784,15101075604),(786,42540468506038256928285255407521743010),(810,127243944051482240049889330),(827,16577650755),(858,77380587620360825211363496),(865,1130538760830238870),(872,5152209941009064974903604935917726),(874,874023450947440970486912819256),(879,711638566623240259),(885,1153060608667254972),(887,1098984424098644125),(892,1720444884026638398),(893,124826276771579287373799446),(900,1153061708313116862),(901,8486322015906839584791),(916,5172638446277916354218360879710398),(917,14351864145614343290884),(918,15347983836291233349664),(919,14499438098204019703812),(920,14647012050793696116740),(921,93394131665628081068408852),(922,14352044302795457003554),(923,14942159955973048942596),(924,15089733908562725355524),(925,7748447747163028619411),(926,1032479775975929111078129664060),(927,170160791926406762045179126039182974386198),(928,1153027620096827559),(929,3547445),(930,14020097521899197530204),(931,1108003720128544903),(932,5829585506292397006903),(934,3219733),(935,3318037),(937,3350811),(938,3547421),(939,3383583),(940,77380587521268440410587296),(941,139102516822221),(944,139102651064525),(946,14352044320389790793794),(947,14499618272979467206722),(948,14610298719827390726178),(949,14905446625006743552034),(950,15089914065743839068194),(951,14430036035),(953,3416373),(954,77380550699847784580120748),(956,7121298999746523037841),(957,2287643992259098345492),(959,3137847),(961,3547447),(963,3252537),(964,1098999269653364757),(967,129202415255684),(972,3547457),(973,3252551),(974,1108003720128938134),(975,3285317),(976,3252569),(978,14942340130748496445506),(979,126035018231867610875183154),(980,14610298737421724516418),(981,80273342496803),(982,756685010740740136),(983,80273342496868),(985,9408830389920510238877),(986,3449173),(987,9408947493956987871391),(989,7084252354570109820981),(991,67627884675128),(992,8633945525140149616802),(995,954843394345042004),(996,864771401797632064),(999,1134987379439861884),(1002,3514721),(1003,1143994578694602878),(1005,3416421),(1006,3383655),(1010,1080944183911415920),(1011,15053047628335000698926),(1012,124826092412252981700476978),(1013,963850593599782998),(1014,819735405523927094),(1015,623995531359238162279860240532),(1016,1035908187637710950),(1017,1008886589873487968),(1018,810728206269186100),(1019,1153060604975915181),(1021,1098977826827509908),(1022,8634116662475879710870),(1026,3137845),(1027,604181237950472603556283482260),(1035,7859128219301800099880),(1039,123709487833223),(1050,42540468506038256928285255407521669282),(1056,579420623038165813715711279255),(1073,711649014467035166),(1092,633902378470253125874822168724),(1094,8117526768567461519522),(1117,864791743903596608),(1123,633902378211953655252885364911),(1131,9335065928322052685958),(1143,887309742778802308),(1154,767558490878640635589368889375),(1165,14020097521898996146236),(1167,1040455772025577641),(1169,103669742742809814099181590),(1171,115759000938956105846243350),(1173,4686035992508094652447),(1175,9408893443614701092999),(1177,77380587633871627382128813),(1179,77380587633871627583455436),(1181,9445872508401511735444),(1217,968387732626989206),(1224,96716463916146683877261343),(1225,96716463916146683877253149),(1226,9408979022452310417565),(1227,1008923976489705526),(1228,131956831862838),(1229,64877092315192),(1230,123159665344601),(1231,14093884498194169839678),(1232,14093884498192558907423),(1233,103367511432038939215175702),(1234,6383316631413488566420),(1235,9408893426020367302818),(1236,1720444882952806462),(1237,9408852908468268966048),(1238,1148536116574019782),(1239,3383639),(1240,3383607),(1241,14093884498192760234015),(1242,3416445),(1243,2576168112700238546999185020272672),(1244,2535603292888878138225496202870816),(1245,1108016365720461478),(1246,130857387319462),(1247,8855301951524280041616),(1248,837758051981418645),(1249,21103462059576420399820379248646160406),(1250,103670074928321627548999702),(1251,8302039248048467902494),(1252,12617996333166656643094),(1253,1040430481311588484),(1254,93696104730989123407880214),(1255,93694961032856553415680031),(1256,9445881522748330311893),(1257,1148539965200285846),(1258,140202162667679),(1259,3383679),(1260,3137917),(1261,314474553264204533479919493149),(1262,314474553190408551085338230815),(1263,83021986971678),(1265,1098995421160833157),(1266,117112082702469),(1267,15100797078),(1268,68727396302904),(1269,9408979022452780179644),(1270,120960574963893),(1271,3394592769463879655455),(1272,2535603292888877994092713793224736),(1273,2271904730338006202848682145497134),(1274,106113677393950),(1275,82469815058462),(1276,1153054010859307228),(1277,9408979020803512697013),(1278,1148557007965921461),(1279,2892119),(1280,2576168112700718175857000131002400),(1281,3468379745758919294996),(1282,9408852909568585900192),(1283,5192928280801277920932169986097311),(1284,3449141),(1285,824257697989820468),(1286,64877092077621),(1287,3416405),(1288,2892117),(1289,531488534214402104),(1290,1387138925356941332),(1291,2393564522011669832017055712854048),(1292,633898146528692006745246269599),(1293,68311392817365298125914152),(1294,2629941),(1295,127008023134358),(1296,14093884498194169970782),(1297,1108009217821393055),(1298,14093884494345342271571),(1299,73751153519580166237618308),(1300,240188780772708476631948460052),(1301,139102516822173),(1302,14093884498194169970750),(1303,9445881522748867313852),(1304,6863004042621361627236),(1305,37387803141577092724440664980551295026),(1306,14093884496543291547703),(1307,14430109903),(1308,1148541614467235975),(1309,3137857),(1310,9408979022453115945148),(1311,15033229408),(1312,16175079622),(1313,1040432131183132807),(1314,118209647952019),(1315,869283249371987996),(1316,2629943),(1317,14093884494344268267571),(1318,81919253839900),(1319,1112523260997050516),(1320,70729281728435107755532450),(1321,531488533610160181),(1322,120960574922900),(1323,9445818439364976648352),(1324,1153054010859290784),(1325,819737051435286580),(1326,1143996227424780340),(1327,1080945831702069300),(1328,2150158270771006118241827568320546),(1329,77078356138432821710004386),(1330,1098995419684708499),(1331,9445818439365111021737),(1332,968383332164452484),(1333,846776247359185044),(1334,9445872513898734330044),(1335,64877964755000),(1336,9445872513898734166197),(1337,9445881516148374446239),(1338,1098999269787607188),(1339,1148522370866495638),(1340,109412749705351),(1341,855784545856962695),(1342,869295344739147911),(1343,63777580441653),(1344,9445872513898734067869),(1345,5192923329947815094563755007525026),(1346,87421711728788),(1347,5906030645),(1348,1139527817807241364),(1349,756693258620698654),(1350,1679558),(1351,1053947328648847525),(1352,9445872508950931939516),(1353,9445872508949925167261),(1354,10403086483),(1355,1108003719927218311),(1356,117111746961555),(1357,69822808711137822655037572),(1358,1071983718196240553),(1359,64877092151349),(1360,1139511323186667668),(1361,855784546259771542),(1362,9408893424920318804130),(1363,314474552120375780576875249695),(1364,2352920464364654436887582388551712),(1365,3514709),(1366,810736450055700532),(1367,963858837386477632),(1368,132504104542372),(1369,88521222914112),(1370,88521222914078),(1371,1384611),(1372,531488533543297080),(1373,9445881516150522241214),(1374,1013431976714674336),(1375,9445872500154973200543),(1376,123705595445396),(1377,77379997081325300167737411),(1378,1013428126947205270),(1379,116010759012502),(1380,9335052421375286984858),(1381,5839167544),(1382,5192928280801277749776693052326048),(1383,9445872500154973159629),(1384,1148518522240155798),(1385,1153061707440586911),(1386,9371806280889343991966),(1387,127005405552775),(1388,1144045712428294318),(1389,9445818464105330745541),(1390,77379886544987041975279776),(1391,9445872513899808129203),(1392,9224371956933029240979),(1393,132502762365092),(1394,99517614891177),(1395,106115020202153),(1396,9445872508950126370985),(1397,7748727257969557929808502066757654),(1398,9002826357370625622148),(1399,11437553330685045284895),(1400,12953493661),(1401,968374537145335958),(1402,106691983639995675218427924),(1403,1153054011731321001),(1404,9445881518350417797303),(1405,12618009847264073793558),(1406,132504104542374),(1407,1143997327339405366),(1408,1153060605781213341),(1409,2393485284176568275008929151631392),(1410,3121461),(1411,11400650854583918886972),(1412,114852565098911131708653597),(1413,74357940935342691024781490),(1414,117111746961556),(1415,106389051217826614903808017),(1416,14020520860264573075516),(1417,2576175541550174941234547688718396),(1418,1318505193969063664843349895127062),(1419,21104030021515892747557267085877198886),(1420,93696436785893249061896230),(1421,15200409884801337065504),(1422,869298093920936096),(1423,314456417236916848212670988320),(1424,2576175539735826751411898984890400),(1425,10738704517),(1426,93998336330025013019721750),(1427,139102651064477),(1428,2535603292888287675761057946026020),(1429,309521885637763895933809229853),(1430,3449175),(1431,3137879),(1432,115759001083088888255889478),(1433,9445881522749001547998),(1434,314473645684251975838515740710),(1435,9335106447525834768546),(1436,9445872506202488479932),(1437,2576175540341175249067532026814493),(1438,13023964333070359429180),(1439,2535603292888472287334577115463712),(1440,93091568025198314727579684),(1441,77077654900915705845399702),(1442,103367843486943064869191750),(1443,93696104730989123407880230),(1444,93696104744503220824875046),(1445,11437553318590417379366),(1446,1153054011597529264),(1447,12147933331),(1448,75566940623001156505264311),(1449,314474552489432276835339001887),(1450,3514711),(1451,8892267485169968095374),(1452,8633900483645847994530),(1453,314473645684265486637397852198),(1454,102762273731957281459183645),(1455,14020097521899197399100),(1456,314474552489270129104798400543),(1457,9445602263834016800928),(1458,1013429773731586194),(1459,12581116359116990382112),(1460,103366625961301253502320695),(1461,2535603292888472165723091914457117),(1462,11400380605617169432608),(1463,2352920464969264934159934936055828),(1464,2535588422192905228450766627536916),(1465,77380144857956366622785709),(1466,102762974726248130534875156),(1467,2535603292888472296343975930331168),(1468,1153054011731607725),(1469,314466089824209518745889587232),(1470,77380550699847784580382924),(1471,1148555905367113890),(1472,103669742715787666243502102),(1473,3121493),(1474,1098981675453816996),(1475,70730683680981960566825122),(1476,37782178872750892799901725),(1477,2535603292888287801877792377241620),(1478,309521886043754414385807376404),(1479,8302025743298779676831),(1480,841834289141892124979079913492),(1481,12986944728738130296861),(1482,1785067471473744751977227037753366),(1483,1925161),(1484,12618253041644019048518),(1485,9408947493956786569375),(1486,7121298999746992791697),(1487,9224227824150620070042),(1488,9445881522749001547966),(1489,12618144956902162473030),(1490,129359674799147903906914324),(1491,3874227456033841689454990374207508),(1492,240188780625143531241661005846),(1493,9076766475296261464199),(1494,120960574455877),(1495,8523260544995784310824),(1496,9335151496718194024596),(1497,93696104744499372399837215),(1498,2352920464969264934159934936088608),(1499,20771540421460900840649393269991833620),(1500,20771662175342365051649850821272920093),(1501,309521885637935051961304080413),(1502,114852565098911132782731356),(1503,1098996520874180756),(1504,14093884498192089227295),(1505,1153054011731583152),(1506,9408924972110560551080),(1507,8892384591956164354210),(1508,69827377692728),(1509,7674638264415596830865),(1510,102763306749625409193877524),(1511,77077839598069161934553250),(1512,9076811512392852299974),(1513,1108009218089869510),(1514,118210789040275),(1515,5172593872878760172897590335242388),(1516,12617996332616766644255),(1517,869298644079460476),(1518,1098981675319574549),(1519,8633945525139679756445),(1520,1098981675722252456),(1521,1107994922022486151),(1522,1144046262788087982),(1523,959359089606967336),(1524,2352999702804366491168061698342932),(1525,12148015237),(1526,14093884498192089145375),(1527,9445818439365110915232),(1528,633896029395829624506663829661),(1529,633898146528692003996467200157),(1530,1153045214430601376),(1531,1153060607928934560),(1532,9445746393866908729503),(1533,14429905059),(1534,9445818456958974943392),(1535,9445746396066401747101),(1536,9445881522748464283831),(1537,116556152111160),(1538,9076838540034976899143),(1539,9372081014208897974367),(1540,103366241058973),(1541,77380329122715877623849120),(1542,1130537659506532500),(1543,134153036538019),(1544,56497382744171945496208457852261122116),(1545,633898146528692006746655572128),(1546,1040435979809603759),(1547,75564874335441879479607453),(1548,4686035992510107934751),(1549,1148524020133937318),(1550,11275640973),(1551,15101075606),(1552,138554573111420),(1553,1035945576267300947),(1554,1153054010859307168),(1555,636364051456599911014700671121),(1556,124806717800596),(1557,118211795779765),(1558,77380661420849018577494191),(1559,11437512784544570728483),(1560,54709390890682134028648515),(1561,1153054011731746992),(1562,1067447680156934276),(1563,314474553190408551085203972127),(1564,1148548762367180966),(1565,1013430327111630998),(1566,1148541614467629206),(1567,9371963921168879042662),(1568,12214255657),(1569,12214280233),(1570,1966121),(1571,10738720903),(1572,8855256897381701705751),(1573,7674638256169192398983),(1574,9371810785588952809630),(1575,42540468498609103542788855944636022918),(1576,314474553190408551085539557407),(1577,114852565098911130903347229),(1578,16106954819),(1579,1107986125795221654),(1580,12885426217),(1581,1040435979809628310),(1582,628947895979280484594502320278),(1583,15503851655),(1584,132506655137927),(1585,1148541614467727510),(1586,963870386419851397),(1587,9445881516150522306720),(1588,38388006850642804872568861),(1589,105565330546729),(1590,77077913385045457242562722),(1591,141302345474196),(1592,314474552120375782775898505247),(1593,114363101528131),(1594,14020520895449146540148),(1595,77077654900917355112841366),(1596,314474552157368362210888507414),(1597,42207978943119045691707177698162032788),(1598,1148524020133961878),(1599,633902378470221580884208165026),(1600,1966147),(1601,9445881516149314142367),(1602,633896030576466281221019943071),(1603,1335337),(1604,9335151503315465552020),(1605,12080021545),(1606,9335106449725394895010),(1607,102763306749625409194074141),(1608,16175079620),(1609,100067638255673),(1610,925763),(1611,10671497351),(1612,100067638190121),(1613,130870499888153826834022420),(1614,9297978754048064987190),(1615,633902378211998707192077582498),(1616,9445881518899099295807),(1617,9297978755151536250903),(1618,9445818439364506919072),(1619,5192928282312435154891671529078943),(1620,7896021713497137275014),(1621,14093884498192089202719),(1622,1720444884831944766),(1623,531488533610242089),(1624,69826773712952),(1625,9445881516151260635312),(1626,5192928284428498061084938158391454),(1627,1144014365272825887),(1628,100616186814596),(1629,9002826357370692731013),(1630,9002835366219214913669),(1631,9334876759545986842757),(1632,16107601972),(1633,17047617662),(1634,16107618358),(1635,16913399932),(1636,1540282755446382614),(1637,16107864148),(1638,16108011621),(1639,810733703222796349),(1640,63777589254200074196631684),(1641,2064501),(1642,9445818456959444811983),(1643,66498779207020607806947460),(1644,1474677),(1645,5192923331761572848966106428907730),(1646,77380661434356521273827538),(1647,9408924973760431710377),(1648,9076870067985174683817),(1649,77078097884011393944314025),(1650,9445602261084499468448),(1651,14094388902452215595070),(1652,1098981675319574661),(1653,633901773306150846784882360480),(1654,66497856869820221669744788),(1655,2393564521407059343750801230389277),(1656,131957301944485),(1657,77380587620360828701081781),(1658,9445881522749001416894),(1659,77380587606836832189718696),(1660,121510263562372),(1661,2576175540340474259280834415018016),(1662,968380035039142047),(1663,9445881522746920779935),(1664,9445881522747390746814),(1665,21103847432788343848839105142306635796),(1666,9445872510600199241915),(1667,1148557007630377119),(1668,97318054699140),(1669,887303695062114436),(1670,1139527817807437981),(1671,436896998315532343),(1672,77380587633871627382005948),(1673,140202162667727),(1674,981897982156210240),(1675,6288156110734662286414108145672227),(1676,1144034165945630846),(1677,7674638256169058181253),(1678,9408979023552426025150),(1679,14430085255),(1680,9408965508355497582782),(1681,8634058124478225891395),(1682,9408979022453853921468),(1683,762606126184779812882075762717),(1684,127008492937426),(1685,1098981675453816980),(1686,9408979023553701462238),(1687,9408979020803647135934),(1688,77077913330981370322133154),(1689,869298644079050780),(1690,1139516820879220884),(1691,9445881516150924902576),(1692,9445881522748330090677),(1693,1139516820879220900),(1694,9482446177196128600118),(1695,1157493281471881280),(1696,1157565308946219072),(1697,1157494381789184064),(1698,134702322122836),(1699,1085498367919128721),(1700,130857387704535),(1701,1148550411634622679),(1702,108312969494662),(1703,9335137999110632939652),(1704,1053962173398220900),(1705,1108012516356300950),(1706,968378385771700374),(1707,9408924972110090526889),(1708,9371815281487770419216),(1709,72846267021364507662499974),(1710,623995532539951397781544075412),(1711,77380661434359820882526415),(1712,77380661434358721370620077),(1713,5192928284428313647687946682671266),(1714,70730204196258027511496836),(1715,42374213577183544972411760654457045159),(1716,9408947495606859612326),(1717,9076883578784056795311),(1718,1148557009375109293),(1719,14362001449),(1720,981902380337037398),(1721,61964717119179488180207756),(1722,9408947493957323702462),(1723,7859258830839094722707),(1724,118211594346631),(1725,5172640920948884651433241160884386),(1726,631423777865834847792350462114),(1727,959372835784401053),(1728,15237582629114894598206),(1729,8892402622299001897102),(1730,106113543618708),(1731,127008492937429),(1732,1153027620096835647),(1733,15503909072),(1734,9076883578782177681574),(1735,42540427933790804815610302520303665314),(1736,2576175539736011349473519827648544),(1737,2576175539736011340464119670374431),(1738,77380661402830224773333190),(1739,1108018014988132518),(1740,14093884496544365264951),(1741,633896029395852145253445492884),(1742,1130537659036631188),(1743,48382874148917),(1744,1098999269653364869),(1745,9297978721614351212598),(1746,8855419053362740494448),(1747,2393485284176568275008928950255638),(1748,64382642513860942950875268),(1749,118211795656837),(1750,13960323205),(1751,127008492937366),(1752,14228701316),(1753,74357461319984127709347974),(1754,954877483903664260),(1755,633902378359595187678180262094),(1756,5192923331759285186911614091829302),(1757,122060220588167),(1758,968389929234120836),(1759,633902378433359642674870214860),(1760,9445881522748665798861),(1761,77380661434359820882141343),(1762,604185469190841254758529122461),(1763,64877092069429),(1764,1144046262788169902),(1765,9002898420463094104198),(1766,12544740797021346791491),(1767,7084081212838078079031),(1768,9408924974859943542960),(1769,9076653868811560542377),(1770,9408947483511157833926),(1771,63778587344952),(1772,292182262422707962826025254932),(1773,114852565098911132446892085),(1775,11275132968),(1776,73751411787508545668300867),(1777,15436415016),(1778,2535588431865492539137347690135584),(1779,106390158035979087915786269),(1780,12544348968460132835357),(1781,12986944728738130567197),(1782,1153045214564835488),(1783,1153045213557817503),(1784,1035945575395221638),(1785,1035950524204638342),(1786,240186060320566859056284057629),(1787,16107503656),(1788,309514329740854972839673200669),(1789,9445881516150320775343),(1790,63777580449847),(1791,2393564522011669832017055712542742),(1793,1108007568553951415),(1794,72844901683043586938527799),(1795,14429905056),(1796,531488534214385720),(1797,9408979023553499766974),(1798,7821950975787064123448),(1799,120960574455941),(1800,38388006895680449608409117),(1801,563014831117606968),(1802,9335178530960543547549),(1803,1884227),(1804,67103500524395383366008980),(1805,68725382774839),(1806,531478088048451637),(1807,522470888927928375),(1808,64877696294968),(1811,958531),(1812,579414275993122874328551260319),(1813,8117490711725647519811),(1814,63777580523575),(1815,22016377548338859715274584540036610301132026601525),(1816,47834460594231),(1817,1108016365720846543),(1818,68725382848567),(1819,15435866179),(1820,55531243241527),(1821,140203236540623),(1824,1376323),(1825,98961952628791),(1826,9445881521099398504670),(1830,1139534415078768788),(1831,1040449725517054102),(1832,124830926058179041962680370),(1833,87971467542661),(1834,1108003719927685270),(1835,12617969311017794461718),(1836,124523639335178673135697940),(1837,87421241950353),(1838,1098995421161300116),(1839,8892267485169968095372),(1840,124521757767283154895495197),(1841,14093884498192558989367),(1842,631417430340446896877010870325),(1844,1108007568553951367),(1845,131957301747884),(1846,999917328668999815),(1848,9076766473646993891463),(1849,126039777491838627939500082),(1852,93091900089111838659616788),(1854,12953313415),(1855,2375232192705858424197645921266526291952574514)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e448e8d8b1c6d 0x11dc24f407988ba 0x249409a80788a53 0x684481407991da) (w 0xc0c6fe413585d2 0x23b409a85b180f2 0x22e417585b0826b 0x348a2d8c8ed04f2)) (q (w 0x109c22189e1802a 0x1364496863f0c7a 0x1c8403c85810b62 0x373c09a8721184a) (w 0x1e418188ed0d36 0x160649689e0826b 0x33e22d8c24b0c75 0x29024f0c3f917d6))) (q (q (w 0x17044948cf987b6 0x278428385110b02 0x2c824f0c92508ba 0xf846ad4d23869e) (w 0x291452083f91b16 0x162c00184cb123a 0x390403c813513c2 0x160421f8a40826b)) (q (w 0x144c283851116fa 0x162c49681351232 0x1e603c89e10b1a 0x152c09ac0e51cd9) (w 0x16362a985928b17 0x32024f0c5451591 0x9dc1d8407980f2 0x23b403c8e429ab7)))) (q (q (q (w 0x15142a585809b9f 0x38061a7838c9bbb 0x13aa4cac68d1329 0x1c22711c5470d9a) (w 0x385a712c4390876 0x141c2c083f707b6 0xdf44814e3d8a22 0x38fe0cb81a1107e)) (q (w 0x20fc047c31b011d 0x13b428b8519126a 0x142c51b85809c87 0x247449a808f107e) (w 0x246472184ed0996 0x391e14382e51c7a 0x152c481871f0b2d 0x142441f858106fa))) (q (q (w 0x38fc7218e470a36 0x38f448c84cb123a 0xdf627682e5050e 0x142471ec44d0b01) (w 0x142c2c04e3f883a 0x13b4047883f089a 0x23e71f8935083a 0x23c48c85071c79)) (q (w 0xb94143837d083a 0xc4c5198c72811f 0x65c0d0883f1206 0x235417282870d36) (w 0x2354047844d0b26 0x3445928aee86fb 0x218449c891d15df 0x14c42a985510a96))))) (q (q (q (q (w 0x1a6c1dc83b706fa 0xedc577437d91aa 0xfe2577c69b0772 0x31ce22a8b258792) (w 0x1e41be85490b02 0x2fd271ecdcf11da 0x240c2c087190342 0x2bbc49c8e650a8e)) (q (w 0x23c1728e3d10c2 0x1e46e7837d11aa 0x2682577c53111da 0xeec1dc86bd02ce) (w 0x1d8449a41678d36 0x218449c858102ce 0x24742a7854d0a8a 0x19fc143853115de))) (q (q (w 0x1e46e7837d11aa 0x19ac372416791da 0x1a3420d841f0936 0x160423a8ac895df) (w 0x1aec73f849e9593 0xee423a84eb0cb2 0x240a71ec67f0776 0x116c7178591011a)) (q (w 0xb9434d85c71262 0x38f42c089250cfe 0x373c047837d02ce 0x1e446a828705ca) (w 0x23600188ed0d36 0x20fc48183131465 0x115405a80710b26 0xb94143869b1c56)))) (q (q (q (w 0x1d8448e4a33811e 0x23449a8ac91466 0x23c001837d02ce 0x23b403c88d51b9e) (w 0x1df41aa82c6811b 0x13043d38861018e 0x24e433086bb1446 0xee423c8e2309d6)) (q (w 0xa1c34d80030776 0x2354047867f05ca 0x132c48e88ed00f2 0x1e66e7808d1232) (w 0x1604047c44d146d 0x2464265891d00f2 0x24746ee8dcf011a 0x373c04689190996))) (q (q (w 0x1abc1ef85ba80f3 0x24743b783f682cf 0x246403c84550996 0x165a03ccdcf011a) (w 0x62c2b4408d8342 0x1dbe1a782c686fb 0xeca519c4791cd1 0xc541514ac98156)) (q (w 0x38ae23d8a1e9b9f 0xb1a564c0b91591 0x113c31e4e2f818e 0x370e3878dc29c7b) (w 0x38fe4928e3911d9 0xe3a721c3db07ed 0x7641014e4782fa 0x87c725c2651c93)))))) (q (q (q (q (q (w 0xacc6f0828f0382 0x235405d8331056e 0xba417288b91206 0x24b44458e3f05d6) (w 0xfc2732c68d11da 0x399e07284bf0872 0x2e40558497080e 0x10e41fb4e6d87b2)) (q (w 0x39d61ec84bf1cdf 0x39de07280db0765 0x39b425083cd1cea 0x3994266891d08e6) (w 0x1a34286851d0b02 0x399603c89211116 0x39dc736ca1f1c6d 0x11cc2508925079a))) (q (q (w 0x1e449084cd123a 0xecc1f083f49ceb 0x247405c80ab092e 0x39ee03c8921099a) (w 0x130c04883e10765 0x24a273fc0031cee 0x249424a85c1027e 0x133448e8e7b1cea)) (q (w 0x1a6c35c80791242 0x399449a867911da 0x39ee05d80fe9ceb 0x31c47682e511aa) (w 0x3a0e29d85789d03 0x26bc43087d102e2 0x133472b80d7107e 0xa4448e873b0dde)))) (q (q (q (w 0xc4768a4508ee 0x1a4405d80791242 0x1f0472583b28ddf 0x222c15c82b7038a) (w 0xab4102473b925a 0x269c0c482650752 0x24e45738841043e 0x395c3de87a70d7a)) (q (w 0x24b444584a7099a 0x1e449083bb0772 0xa1433c88ed0d36 0x36ac73b42ad851e) (w 0x24d439d82ad123a 0x1bbc34880bb1cca 0x240c17288d51d02 0xbac45c84ed05d2))) (q (q (w 0x2ec07f88ed1cea 0x23b473a82e511aa 0x1bbe712863a855b 0xeb448e81890e91) (w 0x136457389a71a02 0x1c4c69284270a4e 0xbac45c892d1116 0xba448183310d1e)) (q (w 0x13b435c82e511aa 0xab448c84cf0cfa 0x23b434d80791242 0x62436f85788e77) (w 0xba448187d302d6 0x13b42448a0f0d72 0x133c33e83b50772 0x1e449082ad1232))))) (q (q (q (q (w 0x40236fc8ed0d36 0x222c15e80b71cee 0x2d1448e82e91206 0x23543d889af076e) (w 0x13b424486b905ca 0x133c33e83b50772 0x1e449082ad1232 0x24e436f88ed0d36)) (q (w 0x325469f46df8e76 0x3814640473b8da6 0x33a405483b30e93 0x240c198868f056e) (w 0x1ae417288d505d2 0xab448c84cf0cfa 0x23b434d80791242 0x1b9c0ca8ac29903))) (q (q (w 0x3204336828f0dbe 0x240c34783310e76 0x1ae417288d505d2 0xab448c84cf0cfa) (w 0x23b434d80791242 0x1cee0378b568dbf 0xea423081db06ba 0x9f44948e0515fa)) (q (w 0x1542e089310812 0x8d44928c950a4a 0x2cc09e82b30852 0x14bc0ca832f017a) (w 0x22e448188d50dbe 0x1ae417582e905ca 0xab448c867d099e 0x2484001892d1116)))) (q (q (q (w 0xab6476869b00f2 0x1b7e0ca80b30281 0x27be48c89ef1239 0x24641d984cf0e91) (w 0x23b405d80a9016e 0x1e449089350cf2 0x291434889ee9587 0x9e456b83b31bc2)) (q (w 0x170443089311252 0x71449281890b8e 0x13ec56182b30206 0xc47686df107e) (w 0x24d415680791242 0x24a40ed8afc93df 0x24942e385c11262 0x24b444589ef0f82))) (q (q (w 0xfdc21d858093df 0x199433784750b66 0x12744f6888d0792 0xab444585c11252) (w 0x384c48c89250176 0x24844f7890305d2 0x24d4476869b00f2 0x197c73f488d9c82)) (q (w 0xab424e849f079a 0x2a5c1d949ef88e6 0x27bc05c80ab1cee 0xb94709891908e6) (w 0x23b434d888d11aa 0x19dc03c8921126a 0x24742668a7e8cef 0x19e444688d50cee))))))) (q (q (q (q (q (q (w 0x23b403c8921126a 0x24842668e3e8cef 0xedc618488d80f2 0x27f449c8539076a) (w 0x235433b82e91206 0x248415688ed05ca 0x1d246f049ef80f2 0xcc434789ef1c4e)) (q (w 0xb9445c890311aa 0x23b444682eb05d2 0x1e449084cd0cee 0x362c31882048e93) (w 0x24a40db85c71262 0x17242e085a31172 0x24741dd83b50fb6 0x18c62ee867b0e92))) (q (q (w 0x73c50f80c70591 0x188c2c085bb08f2 0x17a41ef8d8b089e 0x19dc34d85c71262) (w 0x1df447682e5050e 0x1d2448e86af0c62 0x274470645819c6e 0x1a6c03c89210e1e)) (q (w 0x23b41728677055a 0x1e470489208c63 0x2c6a446c2e50d36 0x20fc728831302fa) (w 0x24843468b270dda 0x247433b82ad00f2 0x23b417282870e92 0x1a6c03c89211c1a)))) (q (q (q (w 0x18c449c834f05ca 0x1bb6476867b0b02 0x2236476867b1119 0x20fc049817d16dd) (w 0x1a342398b27093e 0x1bb4184888d1232 0xab403c8921069e 0xa1c3a4891d0cee)) (q (w 0x18c449c88ed05ca 0x3962318c67b0b02 0x127c37280931ca2 0x37d448c868d08e6) (w 0x1bac1848337107e 0x185c31889031a7e 0xab403c89210772 0x1d2448e86770da6))) (q (q (w 0x23b417282870cf6 0x1a3453a45818b02 0x16062c08c548c63 0x19dc34d8b271c19) (w 0xba433d8749123a 0x1bb603c892111da 0x2642446c0bb14e9 0xc24198890305d2)) (q (w 0x3940708de110c2 0x22e408180ff02d6 0x23b43dc87990b92 0x160446a86770d1e) (w 0x240a476c749123a 0xc19e86ed0dbe 0x160446a8677055a 0x27be1f08db08ddb))))) (q (q (q (q (w 0x373447680b70766 0x133c376883f09ee 0x1a3c522888d1232 0x249433d858111aa) (w 0xab403c89210006 0xe3a4891d0cee 0x17a03cc4790981 0x19fc55c405f8176)) (q (w 0x160634c8a9e855b 0xc4c1c74677899a 0xee4049805e8ddb 0x77c100405f876a) (w 0x23b607181008e93 0x71407180d90765 0x2a7c14988d505ba 0x9c41348903043e))) (q (q (w 0x77c1018afd0402 0x24a435885c91172 0x24c4001892d1116 0x32542e084cd0d32) (w 0x1a645094a75924a 0xb5a561c67f152f 0x39c7364b1b86ca 0x77c45c4c318006)) (q (w 0xc2e085c91252 0x39c6188ac718ab 0x29d4618c91d0006 0x32444984a75924a) (w 0x29d449089250b8e 0x302c64687589903 0x24b444581a10e3e 0x1a3424d4d3f8006)))) (q (q (q (w 0x77c16e4dcd8a26 0x2ec34882b89bc3 0xc0c4ee89349beb 0x27b4644891d09da) (w 0x218433286b306a2 0x62c49c890318f6 0x23bc07e8c770342 0x1fec15b802b0612)) (q (w 0x222c05d86911bea 0xc1468c81125a 0x277607380fe8607 0x23b40e481a10211) (w 0x353451c881f03ba 0x320401589dd0152 0xa3435982dd05be 0xad2084c00301ce))) (q (q (w 0x23b432e81a118ba 0xa346bc8a39103e 0x3fa51cc0e70d66 0x2d3c1d94c5d8052) (w 0x39c0848a3918ba 0xc0c48c84cb123a 0xa181cc810006 0xbe43754b4f93ba)) (q (w 0x34fc080837f0b0e 0x246441f89db126a 0x108c5a78ac9014e 0x14c46ee86950842) (w 0x288c1a3824f1272 0xb6c16e8c630982 0x23541d9829508f6 0x39c62e86b30606)))))) (q (q (q (q (q (w 0x35e21bfcc810006 0x4040cb80c50926 0x320400180e718ba 0x39c1bf80ff0022) (w 0x2e9a1bfc3030006 0x124e16e82d7050a 0x124c00186b11c6d 0x20fc177831318aa)) (q (w 0x6840cb80931206 0x19fc47680ff02d6 0xc1e688ef124a 0x3fa249cc811116) (w 0x23bc24989db9592 0x24742658919079a 0x222c18188d506fe 0x276a181cc810006))) (q (q (w 0x246407384731af2 0x248426684cf123a 0x159a181c0030606 0x1acc186437f8806) (w 0x276e05d8d348927 0x22e43388a9b0b71 0x17042e482dd1252 0x222c1e6892518aa)) (q (w 0x385a564cc810006 0x2b260018ac90d62 0xc56483cd11dd 0x22e2564cc811116) (w 0x240a45cc92919be 0x2d3e1818a9f183e 0x2e9e49286991861 0x24d4146868f0571)))) (q (q (q (w 0x123404f8de911aa 0x1ef40cb8a0f107e 0x353401484af0206 0x38c06c88ef123a) (w 0x222c1db80c701ce 0x320400183b50772 0x2b2448c867d0606 0x222e53a8921174e)) (q (w 0x164438885411271 0xed41db8a030a62 0x24740848a38876b 0xecc4f38861076a) (w 0x246407f80930152 0x31741e8841b0842 0x2b2453a89211116 0x24e2084c0031902))) (q (q (w 0x17042e489311172 0x240c18b8c9516be 0x23b440084ff0342 0x2cc1d98aab107e) (w 0xc49680a900be 0x2b2448c867d0606 0x24844458c5d124a 0x42449a8c8114ea)) (q (w 0x235202fc88b01fe 0x2484445805f169e 0x357a02fcba714ea 0x44418341098aa2) (w 0xffc2298dbe8607 0x272416443b38e2a 0x20fe1b88c16876b 0x218605480b70f8d))))) (q (q (q (q (w 0x12fc26083e91b79 0x15bc59a488b8d5e 0xd3c35e8b1f162e 0x22e612686128adf) (w 0x80a46ac26514a1 0xb62481c1db04d2 0x125c1e849198d62 0x5c45b3491d8052)) (q (w 0x16ca490c4f716ba 0x134c1fe49358d52 0x1abc6a949398832 0x28e63588b509407) (w 0x294630086a90b75 0x1a0c27a86bd1371 0x13d435e8a0094eb 0x5fc0bb88129593))) (q (q (w 0x2640508738969f 0x2d9e27a873c96a3 0x2786284847913c1 0x3002090c3010241) (w 0xbe410f4ba7954a 0x300637486e50472 0x305e4c0800f1b49 0x3752618c4cd0af1)) (q (w 0x2a1262ac6ab08f2 0x4840b24c7781ba 0x1af418d8b088243 0x320634c8e209613) (w 0x1b7264ac0e7097d 0x1dcc18c82a30452 0x19b46054229936a 0x1c641d68bdf096e)))) (q (q (q (w 0xf5a18cc6ad06ca 0x6ac6e7442f885e 0xc545b684b7834e 0xe325b6c87d0d0a) (w 0x1a1425b4c0b8f22 0x34fe34c899a896f 0x2dda6a9c5c11135 0x227a6afc4fb062e)) (q (w 0x3c442a4da58bea 0x36f61b08dd281e3 0x32ea6dfc0e70985 0x32fa6e7c6910186) (w 0x3643d54cbf816e 0x354c44f4dd381c6 0x227a6eec6b11bab 0x7143a48de98b82))) (q (q (w 0x37a2702c89b1ba6 0x3814706c2dd03be 0x37766ee889b051a 0x381605480b70f55) (w 0xe3a70bca6f1135 0x117431c4e2782de 0x38fe2e4889a9c6f 0x21e2720c5c510f1)) (q (w 0x37766ee8e4b9c7e 0x224a3f1c79b0fc5 0x1a5434c88af1a96 0x395e29d88549ca3) (w 0x3966231819f00f5 0x225a512ca250959 0x3c3d54e65899e 0x3a736c92f0032)))))))) (q (q (q (q (q (q (q (w 0x165428b8509089a 0x223273ac8a30b2e 0x227a73bc68f0a26 0x19cc15c4e7f8b86) (w 0x3444f388549d03 0x3a166ee8881018e 0x3a1e28b85ef0dcd 0xfe459b8e051b95)) (q (w 0x229c22e890318c2 0x6942e085c7113e 0x392c44d868f1146 0x3a2e2e3889a9d13) (w 0x3a3e38d8e8d914e 0x1eaa55fc555157d 0x3c748c0150032 0x3a560c483ac9d27))) (q (q (w 0x3774440869b1c2d 0x18043548ba09d2f 0x39406d87aa9d33 0x224c4478a031b56) (w 0xada74dc4cd099e 0x2b9c702821f051e 0x228c0d28ad71206 0x21e41988e9d84f2)) (q (w 0x3a5c17482eb110a 0x3a6c6ee88810d1e 0x2c62744ce89112e 0x3a5e0d581a905d2) (w 0x3a267468e891ba9 0x3a3274fc1c103f9 0x157c7494ea18e3a 0xeba751c8a30ab2)))) (q (q (q (w 0x14e43794ea58342 0x13d45ba4ea78d7a 0x3a240a788aa96eb 0x53e6ee888105d2) (w 0x1a6c05d8ab9111d 0xba474488ab0cf2 0x2ae2754cddd1102 0x2c5255cc6790d36)) (q (w 0x65c42a8833062e 0x6a474281030316 0xba474488ab0356 0x225c7548ddd1102) (w 0x1af45ad414f829e 0x6a4298854d115e 0xba474488ab0356 0x53c4498ddd1102))) (q (q (w 0x225c74d86b8962b 0x3a2445586790d36 0x37546ee888105d2 0x36cc65d87aa96b7) (w 0x1974339866f1c0a 0x12fc25e80e501b6 0x53c4498dd50d5e 0xf7c6ee8b5b162a)) (q (w 0x53e0a788931baa 0x155c2ae8a8d001d 0x1f444eb89a1115e 0x68441988971726) (w 0x2fac578888f02d6 0x14c442a87ab1b56 0x12f407080e501b6 0x220445183df143e))))) (q (q (q (q (w 0x1abc74488ab1bba 0x524d0c14f110a 0x39425f8a8d0886 0x94c3e082b71c0a) (w 0x228c0d285b30b72 0x19740a788850d5e 0x268423c866f0ce6 0x76c6c649a187be)) (q (w 0x68405d8102962b 0x132c44b888f16b7 0x32ee0a78885099a 0x69474e89030f81) (w 0x36360a788851146 0x220434d8cbb0d71 0x3a2445586791bba 0x220265dc9a11126))) (q (q (w 0x11dc6bb4dfd9bfa 0x1c5c30087749aef 0x38a60c48e289c0b 0x38144578c1910aa) (w 0x240c34887c1111e 0x228c0d28d8d04f2 0x26844498e891156 0x21e40a7888515ce)) (q (w 0x37744408cbb05d6 0x2fba0a7cdd51d1a 0x2b3465287c1134e 0xaa418d88329343) (w 0x69c0d58093016a 0x2b360a7887d0d0a 0x20cc5f7c1950205 0x21f418a831b110a)))) (q (q (q (w 0x223c3b98acd029e 0x374c17288809977 0x53c43e849d079a 0x26d407f8b111b1b) (w 0x21f434282a3159a 0x6ac3b981a7029e 0x3a4a588c88f1976 0x2eb4451851f0a1e)) (q (w 0x18f42ee844f0b46 0x170444f86011966 0x1c5c0d681a71136 0x53c43e868504f2) (w 0x12da5d6c6bd115e 0x12de0a7887d05de 0x215444b84ed0bf9 0x6240d080c71b1a))) (q (q (w 0x1adc08180ff02d6 0x20cc5d68e8c8bfb 0x6ac2fe82a30636 0x53c43e8685034e) (w 0x17f625b88850c9e 0x16e25d6c6071c79 0x17f26c6c1e107c6 0x8122fece4b159a)) (q (w 0x23543d5821f0386 0xa5414981dd03ae 0x228c0d28a7705ae 0xfac1fa4ddd86ca) (w 0x1f6c2fe4e3d975a 0x17f63b9888f1622 0x374c742c2c91101 0x1eac05580ff018e)))))) (q (q (q (q (q (w 0xf342e0889f1396 0x392c22e83f91136 0x223c0a781ab0352 0x1a1450988970efa) (w 0x3a262fe814f10fa 0xd8c4578cab10a9 0x20ca74dc34706ca 0x65444b88551c22)) (q (w 0x53c43e81a10312 0x3aa605a81029d3b 0x37c5668e5b1029 0x2ddc42a874302f6) (w 0x2c2427d8e111006 0x225c29c8ea91066 0xebc1d487210612 0x1adc34286bd1d3a))) (q (q (w 0x21e413c82e51102 0x21f4177888505e2 0x337c71e46b7829e 0x37740718dd3079a) (w 0x3a6c35b88af0e2e 0x21e4440888504f2 0x3a2417882e505de 0x129c0a7887d1146)) (q (w 0x3a342fe8809111e 0x1ade34286b88bfb 0x17f4265814f10fa 0x17f426586b6959b) (w 0x1ade0a7887d05ca 0x23526e9c29305b1 0x1c641d787070d9e 0x2154298853b112e)))) (q (q (q (w 0x377406380df1346 0x132c45181a50f7a 0x1ab417888790bfa 0x2b34177888506ca) (w 0x1adc440814f10fa 0x1b742cf889a9c7b 0x13d42458489053a 0x323c4198319112e)) (q (w 0x69471e8a0f136a 0x132c23486851146 0x21f417788850bfa 0x2b3435b8881029e) (w 0xea413c88a68633 0x75c44f8bdf0b86 0x38f645181a503be 0x37c4d1854110a9))) (q (q (w 0x20cc71e82d7018e 0x20243d88e9b191e 0x1af43d387e90f7a 0x6b40d58319115e) (w 0x17f426584690d0a 0xbc443c82ef110a 0x1adc440814f10fa 0x14ec6fc4319959a)) (q (w 0x65444b88551066 0xc640b581a10312 0x132c56682ef110a 0xc662fe814f10fa) (w 0xc6c04f84ff176d 0x21f434281a70356 0x2d8c46a45fd829e 0x69458081950d6f))))) (q (q (q (q (w 0x1adc1d847a79146 0x13dc44b81a10d6f 0xa743d3848b1066 0x1a2c45181a50612) (w 0x2212566c14f10fa 0x53c43e81a1153e 0x20ca5b1c71b14b2 0x13b428d848b013e)) (q (w 0x2ede0a7887d0d16 0xc644558b631d19 0x11a42658bb70996 0x1e9a5b1c3191156) (w 0x21e44408885066e 0x21f417882e505de 0x395c66447a7829e 0x2ede07c80c701be))) (q (q (w 0xb9416480c701f1 0x6ac0d48bb71102 0x26c444b814f10fa 0x34fa5dbcb63135e) (w 0x21f40ca888505de 0x21f2647c4cb029e 0x36926fcc14f153e 0xd1c1ce86f915ae)) (q (w 0x77445782d70a72 0xbc43d388790e26 0x221409688a70d72 0x1eac44080e31bf2) (w 0x2edc05880a7150e 0x225c5ae8833191e 0x228c0d289d716c6 0x1a2c23483191156)))) (q (q (q (w 0x2d8e265814f10fa 0xc7c1e3879f0f15 0x225c4538b5d0b8e 0x1054566871f0e3a) (w 0x6ac245848d0552 0x82c10481a70002 0x21e4442868b1156 0x21f4172888105e2)) (q (w 0x3a843d34001829e 0x2214000809f1066 0xc6445586b9153e 0x53c43e868b08d2) (w 0x65b187710996 0x2154104c53b1725 0x5ac0d08189112e 0x6943d388330d6e))) (q (q (w 0x220417888791146 0x82e0a7887d05ca 0x20cc184809f0551 0x221475087a70416) (w 0x1d0c3e986b9153e 0x132c00087b9141e 0xc6445581a70356 0x60a7887d0d16)) (q (w 0xc24419851b0dd1 0x6ac15382a3013e 0x53c43e868b034e 0x284c55f88968417) (w 0xc644558b4b115e 0x21f433f8001111e 0xb240688855029e 0x3a4a18fc1ab0352))))))) (q (q (q (q (q (q (w 0x165457785530a92 0xf1e45185130b32 0x385a20ac6091919 0xf1c44b848d899a) (w 0x215418f88850312 0x6ac0d482c901a2 0xc644558001111e 0x1ade5098896863f)) (q (w 0x19fc18c88ab0e3e 0x2f2a3c5c14f10fa 0x1c4435b479f84ce 0x1e2c4428b4b115e) (w 0xc6445581a9063e 0xc7e0a7887d0cfe 0x13343c5ce8f112d 0x19fc18c88ab0d72))) (q (q (w 0x32223d3c14f10fa 0x4ce34685130266 0x24c18487a70d6e 0x1df43b98a150546) (w 0x223c0d381ab063e 0x19fc18c88ab0002 0x166218fc14f10fa 0x68403887a78872)) (q (w 0xc4c2118885002a 0x1b243d588331b9a 0x2e405a80ab0cd6 0xc240998b390dd2) (w 0x1a340a7887d1146 0x1b2449b41338a26 0x2bbc21c8569157f 0xbfc2cc83430722)))) (q (q (q (w 0x228c0d281a100e2 0xe3a17fc5130d1a 0x228c736434386a2 0x171c45343918a8e) (w 0xe442f48e8c959b 0x2a945d38cf50886 0x1ab451e89d10472 0x144c34688a3034a)) (q (w 0xf1e0c583c68723 0x5cc2cc845f1029 0xf1c42a834302d6 0xbfc4428391115e) (w 0x4cc15187730f26 0x6ac24688970a26 0xc6445584a7034e 0x21f433f8001111e))) (q (q (w 0xbfe18f8881029e 0x2e41c8c0ab0f55 0x223c08188ed078f 0x98455440018002) (w 0x67c41988150626 0x229c000816b032e 0x6ac38f871b110a 0x19fc18c88ab034e)) (q (w 0xc7c440814f10fa 0x104c282400185fe 0x19fc00086b685ff 0x80a000c14f10fa) (w 0xc7e13c831983be 0x3a2c453889b1bd2 0xbbc43c8881110a 0x21f400082f105ca))))) (q (q (q (q (w 0x2db2000c699029e 0x2ec4419448d829e 0x158442a45058126 0x117444b46b79a2e) (w 0x2a7c44f84cf1b16 0x224c0a7887d0b82 0x2aa6440869b0002 0x2ce62e08a1f113d)) (q (w 0x65c2a28e531d21 0x2d8e00088931146 0x229c55480e71671 0x197400088930b8e) (w 0x2aa6346888f1136 0x20cc5548bef1109 0x6ac1538093013e 0x53c43e867f034e))) (q (q (w 0x3a4a554c68d111e 0x39c7424b399146 0x6a450f8e51018e 0x196c00088930356) (w 0x26c45668de90cba 0x2aa644d8aa90ee2 0x21e444080e71c19 0x226c55482f105ca)) (q (w 0x53c43e86570cbe 0x38aa554c0011126 0x1a6c1644acd81b6 0x6a406380e71102) (w 0x2db600088930356 0x65c2a5875916c5 0x19ac41984c10a36 0x223c105809f0cc2)))) (q (q (q (w 0xa9c00088930266 0x19fc0d382a30612 0x1d660d5814f10fa 0xf944de83610c25) (w 0x77c02882dd05ae 0x1852309c0e70d66 0x2d8e31b863f0876 0xd841ad821f0bd6)) (q (w 0x32325d8c8a3034a 0x2ec41d582d703ae 0x377413c831f1763 0x21e4440888501ce) (w 0x69417882e505de 0x224c0a7887d1146 0x37745d84bb78002 0x390445181a504f2))) (q (q (w 0x392a5d8ce8d113e 0xc7e7468bb1063e 0x22bc0c4835510a9 0x21542338a229763) (w 0x2ec41d744678fd2 0x3fa511c3471d32 0x288c3bd8bb18126 0x6a471f887904f2)) (q (w 0x3a340a7887d034e 0x1892511c31f1102 0x21541aa88af0d56 0x1dec1a383af0312) (w 0x6940d482791762 0x53c43e81a71146 0x3a3455480011126 0x227c720831f1102)))))) (q (q (q (q (q (w 0x133c447431f9446 0x225c4198b270d72 0x1dcc15187590626 0x6a434d8b490efa) (w 0x444981a70356 0x288e0a7887d0cfe 0x20cc2678b27111d 0xa8c3ac8313112e)) (q (w 0x444981a70356 0x1d660a7887d0cfe 0x28ac41983131c8d 0x21f4267888f08e6) (w 0x2ec60008893029e 0x205442a846317f1 0xe3c0b5817902de 0x224c0a7887d0626))) (q (q (w 0x65c52c48158002 0x20cc5f7c51b1797 0x1e4c5d88897102a 0x221470b87590ee6) (w 0x2aa47468bb7063e 0x300420e8b388eb3 0x155c5bc83750aba 0x180474c8ba70e06)) (q (w 0x1a5c457889f0d8e 0x1acc45181a50d2a 0x22043ac80011126 0x3a345db8aa91446) (w 0x2e4a3acc31f110a 0x20cc44787770faa 0xc2419f851d0546 0x5dc2f48a2f0dca)))) (q (q (q (w 0x215430488971672 0x2e842a6855d0aae 0x6ac35586c719fe 0x224c0d388a3034a) (w 0x53c43e867f0002 0x5f439647778a62 0x18fc419877304b6 0xc2420e85230546)) (q (w 0x69c0d586e70dca 0x17a40a7887d0cfe 0x148c33682da8a47 0x153c75186b3112e) (w 0xd441a788551102 0x44498777115e 0xd1c7468bb71552 0x148e18f88850eb2))) (q (q (w 0x22bc34a8bb71c2d 0x1d641a38e8d1a5e 0x1cb600088930a46 0x133c44b818b1ce9) (w 0x223c02087ab0e5a 0x19cc239847b05c2 0x215444086b30982 0x12fc4578351069e)) (q (w 0x1d641a385231a5e 0x4449831f110a 0x39cc105431f9d1a 0x6b4099888f090a) (w 0x69c3b982a3054e 0x6ac0a7887d0cfe 0x82e23989e28267 0x4cc44b84cf111e))))) (q (q (q (q (w 0xa9c04980011126 0x21f40d5867f0ee6 0x1a6c35c81a7029e 0x2db444087ab0efa) (w 0xc7c07380e501b6 0x224c5548e8d176e 0x53c43e867f0002 0x229c6ab88788267)) (q (w 0x444985c70b92 0x17a422d863e863f 0x224c0738c1e8a47 0xbbc44088850002) (w 0x1cb60a7887d05ca 0x1d660cf84630b2d 0x18da099c1331155 0x1bcc1ca85f304b6))) (q (q (w 0x1b5c2b685730bba 0x1a5435e8b5f0d72 0x21f418a82ef0cfe 0x1e4c3b889d7029e) (w 0x12dc3a188030ee6 0x280c6ea456d8266 0x133c4478b6d0ae7 0x19fc00088930d72)) (q (w 0x280a3bbc14f10fa 0x288e000889316da 0x220444f831f1135 0x21f454f869b0d2e) (w 0x96c5e1431f829e 0x1a5c2d683950be6 0x155c59c83d302ee 0x344c2618855113e)))) (q (q (q (w 0x98c2398a23061a 0xc7c267888f16da 0x6a42b688af0d56 0xbbc0008893035a) (w 0x26c40a7887d062a 0x1dcc3c987710fba 0x1b622b6c133096e 0x5ac276848d1942)) (q (w 0x1aac2a68c250b22 0xbbc33f80011126 0x200c0a7887d062a 0x117409984b70e86) (w 0x280a2d6c56d112e 0x140c40a835101e2 0x135444784710f9a 0x1fa444084190906))) (q (q (w 0x1af474b8b5f0dae 0x6b400281ab0d2a 0xbbc33f80011126 0x26c40a7887d062a) (w 0x200c3b987930ee2 0x225c09984b70e86 0x166a9889f0ada 0x1600285ad115d)) (q (w 0x2a7c18f8695115d 0x160a7887d000a 0x384411c8b4d112d 0xd8c17c8855068a) (w 0x304c5f883af1066 0x21e444082791d3a 0x69435c82f105ca 0x53c43e867f1146))))))))) (q (q (q (q (q (q (q (q (w 0x4cc00288850da6 0x2a1c43e40f18d2a 0xa4c5e3431f829e 0xd9407383af05b6) (w 0x228c0d2831f1102 0x22bc3558005110a 0xc7e000889301e2 0x1043d580b91ab9)) (q (w 0x130c32f82950aae 0x39c16b82db13a6 0x224c23986ab06ca 0x29fc44043458002) (w 0x20cc2fe888f068a 0x19fc18f81a1032a 0x4cc369814f10fa 0x3c44578005110a))) (q (q (w 0x4633889281e3 0x2c443be8776863f 0x1dcc65d82a2868b 0x21f433f81a70356) (w 0x1a5c3bb4471829e 0x11c43be8a23113e 0x3c4267888f0266 0x151422d8b3888e3)) (q (w 0x224c5fe85950b32 0xc6c59444838002 0x151459c85191066 0x1af424184ed184a) (w 0x6ac18f8bfd115e 0x19fc0008893034e 0x225c099814f10fa 0x11c444b81a108e2)))) (q (q (q (w 0x1cb4099c005110a 0x3fc0138390863f 0x223c2398d79040a 0x39c18f8897099e) (w 0xb9443c888104f2 0x2214078813305e2 0x224c0a7887d000a 0xf1c07f40058002)) (q (w 0xb9444080e71af2 0x21f4000889308e6 0x1474640f1829e 0x224c0738dfc800b) (w 0x53c43e867f0002 0xc7e34a8a9e8267 0x224c0738e9d0201 0x184c73f43918002))) (q (q (w 0x120e38e8471914e 0x444983911156 0x224a1c8c6f1000a 0x1bc400280010906) (w 0x423888928907 0x3c41a244718de2 0x1c8444b84cf111e 0x120c45586bd08e2)) (q (w 0x3c634a80050722 0x119a1a2c68d0a09 0x28543bd877106aa 0x68408186af0126) (w 0x229c35e85c3113e 0x6a438f87211156 0x224c0d681a70356 0x1a54002867f0002))))) (q (q (q (q (w 0x53c43e80f11102 0x21545b68366835b 0x1dec3b883551362 0xb940d381a9142a) (w 0x53c43e80f11102 0x224c2b9888e8723 0x361442a44678002 0x30bc1648355018e)) (q (w 0x1a540d581a91362 0x21f4078888105ca 0x11c61c88093029e 0x49c29e835509d1) (w 0x3fc4198855018e 0x40c0b581950312 0x24c23887710546 0xb940d688970722))) (q (q (w 0x69c0d580f11102 0x1a540a7887d0cfe 0x22ac5d8878a81e3 0xd443b98791096e) (w 0x4cc42a877d1362 0x444980e116da 0x53c43e82ef000a 0x3c444280ff0267)) (q (w 0x224a1c8c093035b 0x402238c0011af2 0x223c26788970b0e 0x37e42608471078e) (w 0x224c35980050d2a 0x22040d681330002 0xa9c3b889b11632 0x6ac0d3867f0722)))) (q (q (q (w 0x3c444282ef0352 0x20ca1e3c14f10fa 0x2c41a3816b0dda 0x11ec66882db0202) (w 0x4cc0d683c70ce6 0x1e4c58c88810d66 0xa9c3b887731362 0x3c444282ef0722)) (q (w 0x69c0d281ab0352 0x21f433f80011126 0x1c4473240f1829e 0xbbc24688ab1bf2) (w 0x227c442816b0d2e 0x77c1a383650202 0x21f40738ac714ee 0x3c44578005029e))) (q (q (w 0x224c239888f0ce6 0x1c4c45541338002 0x133c6fc85fd110a 0x2c405c8833111e) (w 0x100444f869701fe 0x2ce414a81df03ba 0x155c2ae8a7705ae 0x318c4e988970e02)) (q (w 0x224c0d2813301ce 0x3c445780050002 0x170c1ef889e8267 0x1dc44d88b6d187a) (w 0x22ac4538885096e 0x225c38887150e32 0x140008893099e 0x21f417280f1115e)))))) (q (q (q (q (q (w 0x2a1c0998881029e 0x4cc440814f10fa 0xa9c1898344834b 0x19fc0d381ab0546) (w 0x21f4099888105ca 0x6944478473029e 0x1c4c44280011126 0x69e07888af000a)) (q (w 0x1dc44d88bb30d6d 0x6a43898885034e 0x3c445786ab000a 0x21f417280011126) (w 0x4cc440869b029e 0x119a000c1a5111e 0x1dc44d882c9018e 0x21f417281ab0352))) (q (q (w 0x4cc440869b029e 0x1c5c7464133834a 0x22ac09984b7110a 0x3c445780050002) (w 0x108448e40019c96 0x3c63878e98800b 0x2232099c0bb10c1 0x1aa4671414f8d22)) (q (w 0x69e20e8aee834b 0x1b7a0d4c6b31755 0x173c49c41ab865e 0xa9e3538904835b) (w 0x1421a2c0171aed 0x102c1d940518d66 0xece3428b088723 0x272a1e3c7151111)))) (q (q (q (w 0x1c4466e44218012 0x11c632b8cf288cf 0x1cf2241c0bb19ad 0x1ab46bd448d8d06) (w 0x13560be8b6a896f 0x1ad2281c6911b89 0x1a646ec45058cae 0x15ce3478cf68adb)) (q (w 0x358a2d6c7171341 0x1ac446345fd8e2e 0xfee34883fa8c27 0x359a35ac68f1b1d) (w 0x1a0436a46b78d56 0xed635383b48dab 0x1ca236fc69f1449 0x1c5c41a46ed8d52))) (q (q (w 0x189638986248e53 0x16ea396c7fb100d 0x11a2dbc5b70cc6 0x1a7c75345bb85e6) (w 0x15b6265856c8e7b 0x2cea1bac3750c25 0x1a3c39446138d0a 0x1cb6348872c8e53)) (q (w 0x1dde1fa80291b61 0x1e2e2e285c912d5 0x1eae41385c11051 0x2a023e6c1c11a75) (w 0x1484060833d181a 0x402447dd8d1a 0x201e3888b328093 0xed64d889af0769))))) (q (q (q (q (w 0x194c36c8b831799 0x23da40ac6830ca2 0x20d6175883393b6 0x19d242ac96f1aa1) (w 0x1baa430c6c70d5a 0x215243cc5eb0676 0x327a43ec5090a2e 0x2ccc30482391802)) (q (w 0x1b942f488550a8e 0x25bc084887d147a 0x80243ec6c7113a 0x36c3eb488183ba) (w 0x1724467488581ca 0x4400480c49113 0x223e0618da8911b 0x13c42444893893e))) (q (q (w 0x439c804907fa 0x13f420b84888093 0x28a20bc9b5141e 0x28e000872b0e96) (w 0x225e06d80a901f9 0x226e3488a271be9 0xe84102489f8176 0x228e05d81c50566)) (q (w 0x25bc453c5c71301 0x22be46a82791157 0xe8c10248c7875e 0x24160e2800d118e) (w 0x24121cbc3970409 0xacc6e78397051e 0xe5e05d88a3038a 0x10341de852b0945)))) (q (q (q (w 0x14ec4ae44a38802 0x14e443b48a38a7a 0x2402451c8a310ce 0x23ca482c6950d36) (w 0x2baa48ec6990d36 0x24e6068854106aa 0x1fca0ecc1d903f5 0x19e461b49a181ae)) (q (w 0x80c1d081029397 0xfac2324a238176 0x23540ec821e944b 0xa446ae84a3081e) (w 0xc8419781b30ce6 0xacc15c832d0662 0x7661cb80bb0d22 0x2892251c3c10945))) (q (q (w 0x87c12981db0eea 0x36c6ae840f0812 0xc841d284a308ee 0x6bc1cb86910662) (w 0x67457881f90382 0x76407f803d0206 0x30ac65441f98176 0xf40fc82b71b96)) (q (w 0x1a4408180ff0312 0x103c42041f98176 0x40c0c481951aba 0x12841de80ff01ca) (w 0xe5c15b82910ce6 0x1a4405d81d9035e 0x1b9c1d38202872f 0x40c57e85ef072e))))))) (q (q (q (q (q (q (w 0xadc33686731cba 0x7640e080bb0d22 0x7660fc8a2303f2 0x7e6409817b1061) (w 0x7e40b881751021 0xe5e2eb8bce83f3 0xa1c18a86850add 0x128e3d38594874f)) (q (w 0x13242ba89ff1345 0xcc06a456f89ea 0x12fa06ac2c7058a 0x2f4a162c03d0082) (w 0x27123d3c6af07be 0xf5a420ccb705d2 0x104c2bc47a38f46 0x439544138afa))) (q (q (w 0x1e00080068e57 0x1ce2397c0010e5d 0x439847398002 0x1cde00087368e63) (w 0x1db23b5c0010ed5 0x43b4476d8002 0x1cd600087348ed3 0x2982106c0010419)) (q (w 0x45a848d58002 0x192e3258a4a8003 0xfe42f5802b0399 0x80a4ffc639040a) (w 0x2c9c4254a2383ba 0x5dc1778b6e944b 0x14f437b86410c96 0x1d8c0ea4a2786a2)))) (q (q (q (w 0x9142d487638e6e 0x1bec5a58081019a 0x23c2525c9b10a7a 0x23e2530c9970c62) (w 0x267253fc8f70b82 0xfe40738cb9079a 0x2a062b580ff156e 0x40c4ff827b0345)) (q (w 0x265c47888fd164e 0x15ac223861d1502 0x26724cbc4cf0be6 0x2adc0738cb91c1e) (w 0x15ec2768a6101fe 0x265e267856b132e 0x265c47f89dd12b5 0x17c54f8a971496))) (q (q (w 0x1be40a382990706 0x14f437b8641133e 0x1e4400e81ef0126 0xa7c1c787970faa) (w 0xa7e0bb8351144e 0x5240a580310e71 0x4a604d8129012a 0x42c0a480310295)) (q (w 0x4a417f80990002 0xff43b287530f96 0x15e42be84130862 0x1f543c887570ba2) (w 0xbbc15140318f2e 0x1bdc320829f1412 0x42e1a8853d0c96 0x1e54094c2ef071d))))) (q (q (q (q (w 0x42e1a881770216 0x159a0a4c2ed008d 0xa7e21e814b89b2 0x1a34186849f0986) (w 0x22d407386b308e6 0x133c52588bf117a 0x51c37888cd152e 0x17c0a480930ad6)) (q (w 0x130414f849e85ff 0x11cc26186b308e6 0xa7e34689510d66 0xa7a1fec4cf1281) (w 0x15ac1fe895101ce 0x7cc5a4897311ee 0xc417f81b9152e 0x5dc0a386f100be))) (q (q (w 0x190429a899f0df2 0xd4429e86f70d8a 0x1e444d881490126 0x1e4c3b982a3003a) (w 0x5dc0858149071e 0x14f437b86410c96 0x1ea2018ca2706a2 0x2e41df410b8f42)) (q (w 0xa7e4de82dc8293 0x4a2018c6950061 0xd44018880f0f32 0x8b431c403182ee) (w 0x1cdc3ae4129846e 0x13bc5f442ff837e 0x543f943fd8a66 0x104e4b18019001e)))) (q (q (q (w 0x10c62f484570c69 0x1302224c17d0891 0x13be23d86b301d6 0x1b9c37586c90a4d) (w 0x105620a8e0a8a6b 0x2b7a362c41d07e1 0x1a5c4be47538cda 0x6842cc47578d2a)) (q (w 0x1e560d88b868ecb 0x39c16d47978b6e 0x124a3d0c6730cca 0x7417f449381ce) (w 0xd0217fc2a3054a 0x28a3e5c20f042e 0x14cc3d440a38102 0x75c5ac45338a6e))) (q (q (w 0x264a4cbc2d71686 0xd3416389ff9492 0x1a2c1898d269413 0x292e3588de0944f) (w 0x29861e680b90939 0xc1a540c3cd07e1 0x2322554c6690ce2 0x171c2e4898104f2)) (q (w 0x132c6a48d7095bf 0x103c20584050bae 0x117431a44058bb2 0x25ba577c5d50bae) (w 0x1ac46704adf95be 0x176e33985da9613 0x2c462da80410b65 0xf5a58cc5d90bae)))))) (q (q (q (q (q (w 0x33a23cdc7a90f36 0xb7259cc6570cce 0x28c44644b3b81ce 0x87410c85c50b82) (w 0x4040418102843b 0x364071878e8107 0x23562f188d49463 0x18825a5c9e5113d)) (q (w 0x2e40814b4d8172 0x2d665ad81d896a3 0x1e8a5adc6a90e09 0xf4c5cc47398e72) (w 0x32c25647a385c2 0x2db63548e0a96d7 0x2e0e05480b70f1d 0xefa5c3c2d3008d))) (q (q (w 0x6244384b998156 0x40c04181489757 0x255c2668963033e 0x21c25d8c8a507be) (w 0x20c0b5818b154e 0x1c541df89851312 0x324457783cd0e36 0x96c45284cd12c6)) (q (w 0x3fa452cadf1222 0x2ede06d8aef8156 0x2f3e45283df12ad 0x23ec1748bb10506) (w 0x244410c821303be 0x16d4202894715be 0x17642eb85b31632 0xa042dd8bce9763)))) (q (q (q (w 0x84c58c85b31762 0x24442ec82190bae 0x2c66202894715be 0x2b7c48882e91149) (w 0x1ac447d83e3114e 0x255c202894712de 0xa0a202cb190d5e 0x101452083f708be)) (q (w 0x1abc4ab84cd12c6 0x2b7c10c82131632 0x26145e48988880b 0x118c31a871b0e2a) (w 0x16ec20285d50bae 0x864109827f0502 0x25ba452cadf1222 0x262434a88a794de))) (q (q (w 0x2b7c48885bb080a 0x2ec633c8a129633 0x18d434c870f130a 0x2c646a4846112ae) (w 0x16ec2ec85d50bae 0x864109827f0502 0x22944b18adf1222 0xa404283be84ff)) (q (w 0x19044eb8cac8503 0x1a541c986b90f22 0x2c405383be8727 0x227a452c19301f6) (w 0x14e44c4489f851a 0x2f3e1748a6e9633 0x23ea60fc22511f5 0x175c5844c2f9c5a))))) (q (q (q (q (w 0x10144534b098bb2 0x2b7c48882e90d36 0x101458488fa880b 0x37c4f3427f84fe) (w 0x2b7e06f82d6880b 0xb62633c2e91c01 0x13d46184c89851a 0x327e2e0896e991f)) (q (w 0x9fe13f8ca192ee 0x6b250eca1d0719 0x2d7c0e985fb0002 0x1bd451a82a50dae) (w 0x275c3b989b51692 0xe343c887931362 0x1a741a782e3050e 0x618a86bd0d16))) (q (q (w 0xb620d6c1c50401 0x29c3c745fb8cbe 0x32a607084be946b 0x32ee32b86670569) (w 0x1b5a668c0411ce1 0x14e42ba46d78d7a 0x337605a80fc99af 0x402493c9c9124d)) (q (w 0x338e0c58ce181c2 0x6e60dc86890545 0x164a679ca9712ad 0x35244bb4cf788be) (w 0x17642eb85c319ff 0x754106875e9a2f 0x34be1b183ae9a4f 0x38da20bc469082d)))) (q (q (q (w 0x258c13f85d50bae 0x2cc07c48ab9156 0x3444e482a692c7 0x13e40c64d518a76) (w 0x13e60698730831b 0xa8a6a9c0b901fd 0x1d0c1c68b4703e2 0x1d420f8c7990f06)) (q (w 0x3372003c0d5000e 0x2c451a40d5832a 0x25dc6a48cf28ea3 0x175c46485bb0b8a) (w 0x28d6455867d0bb2 0x28d4650cb091941 0x22ac267867d185e 0xd42198048985f))) (q (q (w 0x2d1439e8081003e 0x26bc4eb84890916 0x1f4c3e88a0f082e 0x13d429c85750ade) (w 0x1c5c4c289890d7a 0x18e431b84470e3a 0x175c2e585c91302 0x9fc49685d50b9a)) (q (w 0x1a6445584cf0cfa 0x2a1c47d404988d2 0x3e413f87511446 0x133c0ca896311c6) (w 0x255c02488c91156 0x2eaa20bcc2f1222 0x26144c480f91832 0x1c7438b88fb1706)))))))) (q (q (q (q (q (q (w 0x25dc31b8b0915ae 0x25bc2e385c11302 0x232413f85d50bae 0x30bc48889570092) (w 0x84c01381cc8b9b 0x124464827f040a 0x62410488708427 0x283c3e980f902d6)) (q (w 0x213426788e316ba 0x173410988ab08d2 0x30bc4888957082e 0x175c2e28cfe8413) (w 0x65408042138bb2 0x159c27781ec882f 0x87438b80c5111a 0x25dc1b38637004e))) (q (q (w 0x3fc4c08203040a 0x8642eb8d171a92 0x17642ea840f0816 0x2324455856b04fe) (w 0x244410484170426 0x2442062c481185e 0x1264648a350092 0x8140e28a31183d)) (q (w 0x314267867d04fe 0x82645580490d32 0x87645586991c39 0x82610e820911c5) (w 0x1c7429d856f1309 0x18e431b8871088e 0x171c3c7898101ae 0x17542eb896f038a)))) (q (q (q (w 0x81434c80c71156 0x8244888203007a 0x826062827f0092 0x2d5449a8b190959) (w 0xb245ca878107a6 0x23ec0f682e5050e 0xf410488e31942 0x8642eb8203039e)) (q (w 0x22ac267827f0bb2 0x11a434c80c5018e 0x35240f640498092 0x39c07288c90406) (w 0x31402489570426 0x9fc2ec82190bae 0x23ec17488a68093 0x25dc5cb88c91612))) (q (q (w 0x255c2668699193e 0x371c47140c59156 0x1334062891103b2 0x22ac2b589570d32) (w 0x2e5c4648b0911f6 0x1244a38c9f12ee 0x176464f89771a92 0x1ab443e40498bae)) (q (w 0x257c4b989750d1e 0x10cc51040c591ee 0x25ca104c53f0952 0x25f2109c8f71a6a) (w 0x86616e86b10d5a 0xfba10ec71b14b1 0xcbc676427f88ba 0x2cc55043ef8166))))) (q (q (q (q (w 0xcc438f83b08817 0xfbe0ca83ee881f 0x87a20bc36505b5 0xb741ad83610362) (w 0x103a29fc04905b6 0xd8c1d6456f8342 0x175603080428b9b 0x23aa20bc6ad082d)) (q (w 0x1ea22ebc83b066e 0x20c227ec4fd09e2 0x1c7448545d98316 0xd9468e47518e36) (w 0x6c416c478f8d5a 0xa243f4484d8366 0x1fa607187f28513 0xa2a438c0e30f9d))) (q (q (w 0x7c39c428b8196 0x6845eb83ac90fb 0x1244d348a78092 0x87e024821e9157) (w 0xd72464c04915b9 0x1243fe435d8092 0x1dd602487748ffb 0xc9a19fc049067d)) (q (w 0x1243e043278092 0x238e0248bde8f83 0x2fc247dc04916f9 0x12450c49118092) (w 0x251e0248a06925b 0x2a924abc049151d 0x124609496f8092 0x26060248c8492ef)))) (q (q (q (w 0x2cda4c2c0491919 0x12465349898092 0x281e0248c7a934f 0x2d0a50cc04918fd) (w 0x12466f4a318092 0x3e024800e946b 0x2a0a547c04919d5 0x1241394a838092)) (q (w 0x56024801484e7 0x24ba00cc0490031 0x12425b492f8092 0x1ad602486b4896f) (w 0x140a550c0491af9 0x12439445038092 0x189602486248e53 0x2f1a031c04900c5))) (q (q (w 0x1242d64aa58092 0x17f602485fc8b5b 0x4b256ec04918d9 0x1245f9412d8092) (w 0x2c660248d649613 0x300259bc0491b35 0x1245d34b438092 0x2e0e0248e2896fb)) (q (w 0x1e5a5cac0491c09 0x1243ca47978092 0x105602484148f2b 0x15fa024c049132d) (w 0x3643f4499782f6 0x2e5e06b87ce8fd3 0x24d25d3c00f0fe9 0x306c3f64bab8c02)))))) (q (q (q (q (w 0x2f5e0ca8852978f 0x1b7218ec7350639 0x2a3a39ac67d09fe 0x643f64bdf981e) (w 0x643e74bf1801e 0x6400a87f097e7 0x18243e04c01801e 0x1c6438b89649827)) (q (w 0x216c53988e4983f 0x304e60983aa94e7 0xebc1d8832d1155 0x1f0445583ac985f) (w 0x30be617826504de 0x31b600c8015174d 0xeb41d8826f1155 0x4c0d88bc698f7))) (q (q (w 0x2f1e00b81b3001a 0x31fe1ae88af0751 0x1eb2642c5fd14cd 0x231a646c00f0032) (w 0xcd41928c9f9156 0x3212650c71318f6 0x1a3c1988c0f0e26 0x321457385ee990b)) (q (w 0xcc44fe8d25084e 0x6846504ca78d1e 0x291e0c48a4699bb 0x22bc54186cb1d0d) (w 0x103c52b82650fee 0x22ba207c68f0662 0x1fde1d883ad06b6 0xc944c288af19c9)))) (q (q (w 0xde46fd4cdf8fee 0x87a675c98919cb 0x28646954ced86f2 0xa3c65a4a198d1e) (w 0x370c4d34cb58cce 0x32d40e084270bde 0xacc51786e90cce 0x286434786c7056e)) (q (w 0x19c0908168934f 0x195c527406781ba 0x5a618a86dc8243 0x23ea50cc6510545) (w 0x545f94a4f8c02 0xbf3801e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2576175535806559587752570792615984),(1,1491011),(2,14832672917),(3,3456776133339973017135969551267913723860271108),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(24,4685909879624235917343),(28,113260906135695),(35,11274756136),(36,77076031587433920668647574),(40,118210789040294),(41,4462669916623847844076646281920645),(45,2535588435190149223542019976560672),(46,287228385649131817761157406740),(47,67),(49,9445602259984048185489),(51,549711271537550549223010877575),(54,549707643026093256057979797638),(56,1139534415682830529),(58,6494042135700511531148),(60,1108007568822427798),(65,1310867),(70,1153045214564843713),(71,15101255887),(81,19949194611138482535448580),(94,846776247090651269),(95,120960574529669),(98,633898144573035358568466612278),(106,117110941655190),(119,122060220391559),(120,1148557009375518910),(131,959370086871089300),(132,77380661434359820882550991),(133,12728730841903350251586),(140,1085473624411127972),(143,2393564521407059343750802237030431),(144,135802303979668),(148,1085498366040055973),(150,9335137974922383736992),(153,99515802632276),(154,122060220784775),(159,15503909060),(164,7859209280796557983878),(165,9371954918371362455710),(166,959375034069352613),(167,120960709206197),(174,6752314567678965612584),(179,130857387614374),(180,114852565071885135562416181),(198,106390084249003342296252433),(204,9445602263833278390417),(210,9408924972110828724393),(211,1153060607123661005),(212,968391031162069127),(213,990898033041580186),(214,99517145071749),(220,93091014622876103306788905),(223,10773348923201055662084),(228,94569275629700),(229,98967322140804),(230,98967590576260),(232,93695551342177711003418671),(234,10847144907794660253702),(236,1008923427472842921),(244,819750800968704134),(245,1035925232349929606),(246,1035927981531652230),(248,589388667972923711196955085386996326481961),(252,711654512695975969),(260,7748727257969816292311925057536079),(261,1098996520873787525),(262,1769972931565568044),(265,7121258445356623757366),(268,6752310062980900307046),(270,1139543211977179296),(271,102266259734690),(272,87971601744007),(274,531488533610242103),(276,1032479775975929093483795988525),(305,140202162692255),(313,869296994543485073),(319,132506252263620),(320,7342691439533838475398),(324,1022575349041176426090307477557),(325,93696104843582412694151187),(333,314474552673922235021151223861),(335,9076870067982288863382),(336,11363464596172608667668),(339,93694961046367352297766943),(341,1139534415078654100),(342,531472590490239029),(344,2393564521407059343750799619760150),(345,103366241058964),(350,77380587377131808972079252),(353,11437260579666835849238),(354,122060220457095),(357,6715317457704702353462),(361,15099961385),(363,104465886920854),(367,1107989974220185750),(383,3434472668208656014158568672651578567322386438),(385,75564874335441879278264467),(386,563003285574262839),(390,1108007568553975958),(396,127005875372201),(398,262462633392378466706752110620),(399,69824894476341),(403,851279847053607069),(412,75867068865325044331724948),(415,1139514621251829917),(417,96718751334932021088878623),(418,117110136438931),(420,1720444882952659003),(425,8376949639953824254176687850725431),(430,869299742987010207),(435,12953313430),(436,9445881489758954578080),(442,9445881510650816422063),(443,140200014946463),(446,76775091584784699926102177),(447,9371954918370355814558),(451,38388006895679902000398401),(453,93391917921215851992055840),(456,1148556459619655887),(457,314465182982167258647262265376),(459,9408915964908889538722),(467,314474552489310662051536216102),(473,14020097521897922011165),(474,1022566885453503851782761398294),(478,887298196832829572),(479,896305396087570564),(480,950348591616016516),(481,124804368744580),(483,77078356138425126470566036),(488,116561924366468),(491,1468229558850871302),(499,16174932164),(501,1035945575865442438),(503,990898033041670301),(509,1157564206750924981),(510,2352999701897524548000900513529876),(512,923326993851793540),(514,15100993695),(515,932334193106534532),(517,139100503318685),(518,986377388634980484),(519,633901772974109453458177540256),(520,119860593524899),(521,1008926177124515936),(522,631425893670518123384773517474),(523,1148524020133937302),(528,127005673988231),(535,1468229559052197894),(536,1153060609002946765),(548,106390084249006641569603613),(562,1080987069697278096),(563,9408979020254092632274),(568,9445872512250808860853),(575,981902380739747986),(577,8117526758669507674244),(582,126035128795223068785541180),(584,1098998719897100436),(585,122060220833975),(590,120960574849172),(593,1153045214430617760),(594,1130537661654278292),(597,12617996333166656798742),(600,1103494072113733764),(603,77078356138423475190014114),(607,122060220711062),(610,123709488226454),(618,309521886338924824917369618461),(619,126035018123768025208995866),(627,93091568025198314727579668),(628,19608019637851744244579809760379093014),(631,122060220588179),(636,119989097627488584571437060),(638,119688268305299409180672066),(641,7859128224801036189853),(642,9445872512247319142568),(657,9445872508951267483824),(660,1098999269652856979),(663,1135030266232471708),(665,119687567288493311217205314),(666,5192923329947888899567644306800796),(671,9076667379610442629270),(694,3468402264857574031380),(695,1139534413736353968),(697,9445872497403912167592),(704,48384350625845),(709,123709488226439),(710,8302025739450421870751),(711,76473782561672966145056988),(717,1884387),(726,9408924951217087725728),(728,77380144857966262831538351),(731,130857387475110),(733,11274821689),(742,9445602263833748177055),(745,1711506404651393084),(746,7305658338148367868039),(747,9334903781686459678748),(748,1013398437313626140),(749,117111143178419),(754,14093884498192559169598),(755,13429734148748914294828),(759,131957301805228),(760,138554371571884),(765,1108020211259728038),(766,77078356138407532808282274),(767,13503521126143398363182),(776,1080995317645164718),(777,314474553264218049226603929629),(778,1144045712428351662),(784,15101075604),(786,631425893670531660572136030370),(792,1139531666433941652),(805,1720444882952634419),(810,127243944051482240049889330),(827,53332152950837),(858,633901773896662832675353378978),(859,5172633490890096238072543470485671),(865,1130538760830238870),(866,121509793808580),(872,5152209941009064974903604935917726),(874,106692315721923597861298232),(875,14020097521899197530172),(879,945889557857576023181557948438),(885,1153060608667254972),(886,631425591586592153365460287678),(887,633902378027517763353822347440),(892,1720444884026638398),(893,124826276771579287373799446),(900,1153061708313116862),(901,8486322015906839584791),(916,77078356160951919358419106),(917,1751936540138848260),(918,8117526758670581694612),(919,1769950938648330244),(920,1787965337157812228),(921,93394131665628081068408852),(922,14020088505352013185053),(923,1823994134176776196),(924,30830486412040401280090116),(925,4888575759802495228653007577161862),(926,14093884498193632993367),(927,170160791926406762045179126039182974386198),(928,1153027620096827559),(929,3547445),(930,14020097521899197530204),(931,1108003720128544903),(932,127005875314852),(934,3219733),(935,3318037),(936,1157564208629153856),(937,1153060608667254963),(938,3547421),(939,17047535735),(940,1153054010859307153),(941,139102516822221),(944,139102651064525),(945,252559716987521837668862312452),(946,1153045214430625985),(947,14499618272979467206722),(948,1783483730447679532),(949,1819512527466643500),(950,1842030525603495980),(951,767561212105432901075004178454),(953,3416373),(954,9445868005352512290988),(955,14228701333),(956,7121298999746523037841),(957,2287643992259098345492),(959,3137847),(961,3547447),(963,3252537),(964,1098999269653364757),(965,1884201),(967,1148557008100139191),(970,1040433780048076967),(971,8781690619463803961513),(972,3547457),(973,262474119257666047147430658054),(974,1108003720128938134),(975,7674633757517434577041),(976,118211661512887),(977,56829486785325218241885150123592974423),(978,14942340130748496445506),(979,127008694296791),(980,14610298737421724516418),(981,15436218384),(982,756685010740740136),(983,80273342496868),(985,9408830389920510238877),(986,3449173),(987,9408947493956987871391),(989,7084252354570109820981),(991,67627884675128),(992,869298644079460514),(995,954843394345042004),(996,864771401797632064),(997,864795044384989340),(998,9334921796642577686697),(999,1134987379439861884),(1002,3514721),(1003,1143994578694602878),(1005,3416421),(1006,1153060607123431581),(1009,3006791),(1010,1080944183911415920),(1011,15053047628335000698926),(1012,1008906931979452512),(1013,963850593599782998),(1014,819735405523927094),(1015,623995531359238162279860240532),(1016,1035908187637710950),(1017,1008886589873487968),(1018,810728206269186100),(1019,77378373745326065670439072),(1021,1098977826827509908),(1022,1040435979809554582),(1026,3137845),(1027,9408979023553500029150),(1034,309512818362206001125778497556),(1035,7859128219301800099880),(1039,123709487833223),(1049,9335011874132682637366),(1050,76472417272894936165326889),(1055,77078245219249011094184093),(1056,6957495422603290617428008413421590),(1062,135252682399907),(1066,119860593524836),(1072,77078356151936474907336882),(1073,711649014467035166),(1080,9297983254904349687932),(1084,9445872508950931742893),(1086,252563344687448504474666156038),(1088,100616656683143),(1090,1144032512986611838),(1092,139649252048997),(1093,8523395679379461947524),(1094,954862087519248519),(1095,7859209291242790887558),(1097,604181237950603219490953248902),(1099,118209648001171),(1101,7859128224800633421956),(1103,959367338091937924),(1105,1144031963700273247),(1106,7342533810797765861510),(1107,633902377437019264621860896916),(1109,1148524020670759074),(1111,869296994543542434),(1116,1144046262788145329),(1117,864791743903596608),(1123,77378373754334914192621728),(1124,9445746390018014355616),(1130,20771479616327491572077834781940203566),(1131,9335065928322052685958),(1137,869298643609600157),(1142,12282232967),(1143,887309742778802308),(1149,9445868005352512553164),(1153,132506654728361),(1154,17047142519),(1160,77378373722804218773110941),(1164,1040435979809603750),(1165,14020097521898996146236),(1166,14362787959),(1167,1040455772025577641),(1168,240188780625134525140777033757),(1169,103669742742809814099181590),(1171,63643727174469558561684245861741551638),(1173,4686035992508094652447),(1174,77380144655277888233537695),(1175,1148541615004549255),(1177,77380587633871627382128813),(1178,1148548762367180998),(1179,77380587633871627583455436),(1180,945889557857612048679974658079),(1181,9445872508401511735444),(1187,633902378027486230457500319903),(1195,105015844151461),(1201,99516541018262),(1207,1148522920622260386),(1211,77380144655277889642840224),(1216,77379554359460933129224351),(1217,968387732626989206),(1218,1139516821281816738),(1220,1139514621721690274),(1224,96716463916146683877261343),(1225,96716463916146683877253149),(1226,1148557007496159389),(1227,106389051208817216625811473),(1228,131956831862838),(1229,64877092315192),(1230,123159665344601),(1231,14093884498194169839678),(1232,8264857500384752599136),(1233,103367511432038939215175702),(1234,6383316631413488566420),(1235,42540468506031001454667464047760523412),(1236,1720444882952806462),(1237,9408852908468268966048),(1238,1148536116574019782),(1239,3383639),(1240,3383607),(1241,14093884498192760234015),(1242,3416445),(1243,2576168112700238546999185020272672),(1244,2535603292888878138225496202870816),(1245,1108016365720461478),(1246,130857387319462),(1247,8855301951524280041616),(1248,837758051981418645),(1249,21103462059576420399820379248646160406),(1250,103670074928321627548999702),(1251,8302039248048467902494),(1252,12617996333166656643094),(1253,38388006873161902185701407),(1254,93696104730989123407880214),(1255,93694961032856553415680031),(1256,9445881522748330311893),(1257,1148539965200285846),(1258,140202162667679),(1259,3383679),(1260,3137917),(1261,1139527816666603701),(1262,14429905044),(1263,83021986971678),(1264,1139534415481462938),(1265,1098995421160833157),(1266,117112082702469),(1267,15100797078),(1268,68727396302904),(1269,9408979022452780179644),(1270,120960574963893),(1271,118211728171140),(1272,2535603292888877994092713793224736),(1273,2271904730338006202848682145497134),(1274,106113677393950),(1275,82469815058462),(1276,1153054010859307228),(1277,9408979020803512697013),(1278,1148557007965921461),(1279,93996380822013768234164253),(1280,2576168112700718175857000131002400),(1281,127008023158934),(1282,9408852909568585900192),(1283,5152341179578412065252784804642964),(1284,2393485283571957786742675004956694),(1285,824257697989820468),(1286,64877092077621),(1287,3416405),(1288,2892117),(1289,531488534214402104),(1290,1387138925356941332),(1291,2393564522011669832017055712854048),(1292,93091826531819124884414500),(1293,68311392817365298125914152),(1294,11400380605617169432624),(1295,127008023134358),(1296,14093884498194169970782),(1297,100617126486151),(1298,9335088447423123341340),(1299,93090424349583742737989661),(1300,240188780772708476631948460052),(1301,139102516822173),(1302,14093884498194169970750),(1303,9445881522748867313852),(1304,9408663734191759048854),(1305,1108007568822427783),(1306,1148550411634270377),(1307,14430109903),(1308,75566866777478066511241399),(1309,3137857),(1310,9408979022453115945148),(1311,15033229408),(1312,16175079622),(1313,1040432131183132807),(1314,118209647952019),(1315,106113676853276),(1316,2629943),(1317,1040432131183288470),(1318,81919253839900),(1319,77380661429853471804883148),(1320,1148550411634393254),(1321,531488533610160181),(1322,120960574922900),(1323,9445818439364976648352),(1324,1153054010859290784),(1325,819737051435286580),(1326,1143996227424780340),(1327,1080945831702069300),(1328,14765695109),(1329,77078356138432821710004386),(1330,1098995419684708499),(1331,9445818439365111021737),(1332,968383332164452484),(1333,846776247359185044),(1334,9445872513898734330044),(1335,64877964755000),(1336,9445872513898734166197),(1337,633902376256369086659301900318),(1338,314474552895283167754157989920),(1339,1148522370866495638),(1340,109412749705351),(1341,855784545856962695),(1342,869295344739147911),(1343,15436529718),(1344,117111948624005),(1345,633901773675207329297907171490),(1346,87421711728788),(1347,5906030645),(1348,1139527817807241364),(1349,756693258620698654),(1350,1679558),(1351,77380587377131809374748832),(1352,9445872508950931939516),(1353,9445872508949925167261),(1354,10403086483),(1355,63778184683576),(1356,117111746961555),(1357,69822808711137822655037572),(1358,1071983718196240553),(1359,64877092151349),(1360,77078097884006443927306402),(1361,855784546259771542),(1362,1085473625552068770),(1363,314474552120375780576875249695),(1364,1022421581635739802),(1365,3514709),(1366,810736450055700532),(1367,963858837386477632),(1368,132504104542372),(1369,88521222914112),(1370,88521222914078),(1371,1384611),(1372,562997787881832503),(1373,9445881516150522241214),(1374,1013431976714674336),(1375,77380587606847829453791436),(1376,123705595445396),(1377,53332152877109),(1378,1013428126947205270),(1379,116010759012502),(1380,2576175540340953888138649257287712),(1381,5839167544),(1382,15503909011),(1383,9445872500154973159629),(1384,1148518522240155798),(1385,1153061707440586911),(1386,9371806280889343991966),(1387,127005405552775),(1388,1144045712428294318),(1389,9445818464105330745541),(1390,9408924972108614082722),(1391,104465886920863),(1392,9224371956933029240979),(1393,132502762365092),(1394,99517614891177),(1395,106115020202153),(1396,9445872508950126370985),(1397,7748727257969557929808502066757654),(1398,9002826357370625622148),(1399,14295416979),(1400,12953493661),(1401,968374537145335958),(1402,106691983639995675218427924),(1403,1153054011731321001),(1404,9445881518350417797303),(1405,12618009847264073793558),(1406,132504104542374),(1407,1143997327339405366),(1408,1153060605781213341),(1409,2393485284176568275008929151631392),(1410,3121461),(1411,11400650854583918886972),(1412,77380144655275139454468253),(1413,74357940935342691024781490),(1414,117111746961556),(1415,106389051217826614903808017),(1416,1108016365720846471),(1417,2576175541550174941234547688718396),(1418,9076883578782177681577),(1419,21104030021515892747557267085877198886),(1420,8043748802220791185540),(1421,1148524020133838998),(1422,869298093920936096),(1423,314456417236916848212670988320),(1424,2576175539735826751411898984890400),(1425,10738704517),(1426,14295892173),(1427,139102651064477),(1428,2535603292888287675761057946026020),(1429,309521885637763895933809229853),(1430,3449175),(1431,3137879),(1432,115759001083088888255889478),(1433,9445881522749001547998),(1434,314473645684251975838515740710),(1435,77378373745324965554774164),(1436,135802303979653),(1437,1108003718115508390),(1438,13023964333070359429180),(1439,2535603292888472287334577115463712),(1440,93091568025198314727579684),(1441,633901773896676362166604251298),(1442,103367843486943064869191750),(1443,93696104730989123407880230),(1444,93696104744503220824875046),(1445,959382181498994856),(1446,123709353894021),(1447,711647912471830561),(1448,14295498885),(1449,314474552489432276835339001887),(1450,3514711),(1451,8892267485169968095374),(1452,117110941851817),(1453,9445881521099197178046),(1454,102762273731957281459183645),(1455,14020097521899197399100),(1456,314474552489270129104798400543),(1457,77380624486822979638263982),(1458,1013429773731586194),(1459,1032479775975951629076266516540),(1460,103366625961301253502320695),(1461,846786653651262990050518294547),(1462,9408979019154983493822),(1463,2352920464969264934159934936055828),(1464,2535588422192905228450766627536916),(1465,77380144857956366622785709),(1466,841837009926003066741935742996),(1467,2535603292888472296343975930331168),(1468,1153054011731607725),(1469,314466089824209518745889587232),(1470,77380661434355418943291554),(1471,1148555905367113890),(1472,103669742715787666243502102),(1473,7121289985950399873183),(1474,1098981675453816996),(1475,15100870713),(1476,37782178872750892799901725),(1477,2535603292888287801877792377241620),(1478,309521886043754414385807376404),(1479,8302025743298779676831),(1480,841834289141892124979079913492),(1481,12986944728738130296861),(1482,77078319244940276244283564),(1483,9297875168512487489660),(1484,7859209280796557885572),(1485,9408947493956786569375),(1486,7121298999746992791697),(1487,9224227824150620070042),(1488,9445881522749001547966),(1489,12618144956902162473030),(1490,129359674799147903906914324),(1491,65894058146388948185825332),(1492,240188780625143531241661005846),(1493,1148550411634622662),(1494,1153061708514320560),(1495,8523260544995784310824),(1496,563014831117623352),(1497,93696104744499372399837215),(1498,2352920464969264934159934936088608),(1499,14430150803),(1500,20771662175342365051649850821272920093),(1501,309521885637935051961304080413),(1502,114852565098911132782731356),(1503,1098996520874180756),(1504,14093884498192089227295),(1505,1153054011731583152),(1506,9408924972110560551080),(1507,140200685887542),(1508,69827377692728),(1509,1153054010859290781),(1510,102763306749625409193877524),(1511,531480287273033783),(1512,9076811512392852299974),(1513,1108009218089869510),(1514,118210789040275),(1515,1144020419029745692),(1516,12617996332616766644255),(1517,869298644079460476),(1518,1098981675319574549),(1519,633901773675085732108236554400),(1520,1098981675722252456),(1521,1107994922022486151),(1522,1144046262788087982),(1523,959359089606967336),(1524,2352999702804366491168061698342932),(1525,12148015237),(1526,14093884498192089145375),(1527,1153060609002840221),(1528,8043708269823003770934),(1529,1135026966690889852),(1530,1153045214430601376),(1531,1153060607928934560),(1532,9445746393866908729503),(1533,14429905059),(1534,9445818456958974943392),(1535,9445746396066401747101),(1536,1035947774888738918),(1537,116556152111160),(1538,9076838540034976899143),(1539,9372081014208897974367),(1540,103366241058973),(1541,15200409884801337065520),(1542,1130537659506532500),(1543,134153036538019),(1544,56497382744171945496208457852261122116),(1545,5192928280801462217218529659584674),(1546,1040435979809603759),(1547,1080983771162443888),(1548,4686035992510107934751),(1549,1148524020133937318),(1550,11275640973),(1551,1157565304919687264),(1552,138554573111420),(1553,1035945576267300947),(1554,1153054010859307168),(1555,636364051456599911014700671121),(1556,124806717800596),(1557,118211795779765),(1558,77380661420849018577494191),(1559,77380661164108104280064160),(1560,12986944728738600509472),(1561,1153054011731746992),(1562,1067447680156934276),(1563,314474553190408551085203972127),(1564,1148548762367180966),(1565,1013430327111630998),(1566,1148541614467629206),(1567,9371963921168879042662),(1568,12214255657),(1569,12214280233),(1570,1966121),(1571,10738720903),(1572,8855256897381701705751),(1573,7674638256169192398983),(1574,9371810785588952809630),(1575,42540468498609103542788855944636022918),(1576,314474553190408551085539557407),(1577,114852565098911130903347229),(1578,140202431144134),(1579,1107986125795221654),(1580,12885426217),(1581,1040435979809628310),(1582,13221675141),(1583,15503851655),(1584,132506655137927),(1585,1148541614467727510),(1586,963870386419851397),(1587,11806488200064943972400),(1588,38388006850642804872568861),(1589,105565330546729),(1590,981897982156111924),(1591,141302345474196),(1592,314474552120375782775898505247),(1593,15101239501),(1594,14020520895449146540148),(1595,87421711712391),(1596,314474552157368362210888507414),(1597,77380661164111952570761376),(1598,1148524020133961878),(1599,477901681540642181157739561119),(1600,53332153114680),(1601,9445881516149314142367),(1602,9408979020801700700329),(1603,1335337),(1604,1107989974220185766),(1605,12080021545),(1606,8043708269822064246824),(1607,106390084249006641502658592),(1608,16175079620),(1609,100067638255673),(1610,122060220711095),(1611,10671497351),(1612,100067638190121),(1613,130870499888153826834022420),(1614,9297978754048064987190),(1615,633902376256396109910159671456),(1616,9408978994411810865312),(1617,9297978755151536250903),(1618,9445818439364506919072),(1619,1148557006153883817),(1620,122060220711071),(1621,14093884498192089202719),(1622,1720444884831944766),(1623,531488533610242089),(1624,69826773712952),(1625,9445881516151260635312),(1627,1144014365272825887),(1628,100616186814596),(1629,135802303979684),(1630,9002835366219214913669),(1631,1139511323186765957),(1632,16107601972),(1633,17047617662),(1634,16107618358),(1635,16913399932),(1636,1540282755446382614),(1637,16107864148),(1638,16108011621),(1639,810733703222796349),(1640,1108003719927357575),(1641,2064501),(1642,9445818456959444811983),(1643,106390158035981836896362576),(1644,1474677),(1645,5192923331761572848966106428907730),(1646,9408979012005607579810),(1647,77380587377132908953485472),(1648,14429716639),(1649,15101255839),(1650,9445881516150320652447),(1651,14094388902452215595070),(1652,1098981675319574661),(1653,5192928284428313593642551459725471),(1654,9408699767386824523935),(1655,2393564521407059343750801230389277),(1656,131957301944485),(1658,9445881522749001416894),(1659,1013431976714305681),(1660,132506655137999),(1661,2576175540340474259280834415018016),(1662,968380035039142047),(1664,9445881522747390746814),(1665,21103847432788343848839105142306635796),(1666,9445872510600199241915),(1667,1148557007630377119),(1668,97318054699140),(1669,887303695062114436),(1670,1139527817807437981),(1671,436896998315532343),(1672,77380587633871627382005948),(1673,140202162667727),(1674,981897982156210240),(1676,1144034165945630846),(1677,7674638256169058181253),(1679,14430085255),(1680,9408965508355497582782),(1681,2576175539735826751410799204818976),(1682,9408979022453853921468),(1683,262474118076930293647676858374),(1684,127008492937426),(1685,1098981675453816980),(1686,9408979023553701462238),(1687,9445602261084499345567),(1688,77077913330981370322133154),(1689,869298644079050780),(1690,1139516820879220884),(1691,9445881516150924902576),(1692,9445881522748330090677),(1693,1139516820879220900),(1694,9482446177196128600118),(1695,48384350789688),(1696,1157565308946219072),(1697,1157494381789184064),(1698,134702322122836),(1699,1085498367919128721),(1700,130857387704535),(1701,1148550411634622679),(1702,108312969494662),(1703,9335137999110632939652),(1704,6937351636592926365221033232228383),(1705,14295416965),(1706,968378385771700374),(1708,9371815281487770419216),(1709,9445602263832808652945),(1710,623995532539951397781544075412),(1711,2535603292888472296341775363342365),(1712,77380661434358721370620077),(1716,9408947495606859612326),(1717,9076883578784056795311),(1718,1148557009375109293),(1719,14362001449),(1720,981902380337037398),(1721,61964717119179488180207756),(1722,9408947493957323702462),(1724,118211594346631),(1727,959372835784401053),(1728,15237582629114894598206),(1729,8892402622299001897102),(1730,106113543618708),(1731,127008492937429),(1732,1153027620096835647),(1733,15503909072),(1734,1108012517094137991),(1736,2576175539736011349473519827648544),(1737,2576175539736011340464119670374431),(1738,77380661402830224773333190),(1739,1108018014988132518),(1740,14093884496544365264951),(1742,1130537659036631188),(1743,48382874148917),(1744,1098999269653364869),(1745,9297978721614351212598),(1747,2393485284176568275008928950255638),(1749,118211795656837),(1750,13960323205),(1751,127008492937366),(1752,14228701316),(1753,74357461319984127709347974),(1754,954877483903664260),(1755,633902378359595187678180262094),(1756,5192923331759285186911614091829302),(1757,122060220588167),(1758,9076667379610442653865),(1759,1108003719927611575),(1760,9445881522748665798861),(1763,64877092069429),(1764,1144046262788169902),(1765,9002898420463094104198),(1767,959366238378991749),(1768,9408924974859943542960),(1769,1107989974488637606),(1771,63778587344952),(1773,114852565098911132446892085),(1775,11275132968),(1777,15436415016),(1778,2535588431865492539137347690135584),(1779,106390158035979087915786269),(1781,12986944728738130567197),(1782,1153045214564835488),(1783,1153045213557817503),(1784,1035945575395221638),(1785,1035950524204638342),(1786,117110136520868),(1787,16107503656),(1791,2393564522011669832017055712542742),(1793,1108007568553951415),(1795,14429905056),(1796,531488534214385720),(1800,38388006895680449608409117),(1801,563014831117606968),(1802,9335178530960543547549),(1804,67103500524395383366008980),(1805,68725382774839),(1806,531478088048451637),(1807,522470888927928375),(1808,64877696294968),(1809,9408852908469007302810),(1810,1153061706366836926),(1811,96716463925156082222358557),(1814,63777580523575),(1815,93697322468302865973043250),(1816,47834460594231),(1817,1108016365720846543),(1818,68725382848567),(1820,55531243241527),(1821,140203236540623),(1825,15503851727),(1826,9445881521099398504670),(1827,96717644530288698296041501),(1828,96768768680071),(1830,1139534415078768788),(1831,1040449725517054102),(1833,87971467542661),(1834,1108003719927685270),(1836,1085491217066762382),(1838,1098995421161300116),(1839,8892267485169968095372),(1840,124521757767283154895495197),(1841,14093884498192558989367),(1843,968387732627292295),(1844,1108007568553951367),(1845,131957301747884),(1847,14966972614),(1851,1139534415213011125),(1852,93091900089111838659616788),(1853,14295670934),(1854,12953313415),(1856,1098994319703179412),(1857,106389051208817217095598111),(1866,1153027620231151775),(1871,815248301188522150),(1874,1153045212618539184),(1876,14295498909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8c17f82230719 0x33ce18b8836996b 0x1b6267fc1970205 0x6bc15c4a199432) (w 0x118c72f4d178366 0x17644234d1d833e 0x2a2c41b45d9956a 0x1c3c67589fa9517)) (q (w 0x355e13d820299d7 0x327a6b1c1dd15a1 0xc8e63d83230666 0x87a53dc0e314f5) (w 0x217a63dc26904e2 0x87a64fca470302 0x15921b6c37306da 0xdce67a8ba10886))) (q (q (w 0x3452024c96f0091 0x18ea6b2c55b0ac6 0xca44c48c7b0c12 0x17a437286e7083a) (w 0x206a6b3c68f0d8e 0x2b444414d778896 0x135a568c1b30362 0xa346b144d78d7e)) (q (w 0x21c643888fe9ac7 0x6ee18881bb0545 0x18da188c2951495 0x32326bdc60104e2) (w 0x545f84c8d802a 0x35f61ad821e97e3 0x247a6c7c28d1495 0x1fc26cdca4b0ce2)))) (q (q (q (w 0x43463f4da5923e 0x15263fc141021b 0x4f41d4842904ee 0x436086835d18fe) (w 0x29c2207c71f081d 0x30363478331181a 0x3a541d8826f06b9 0x35f61b08d7c98ff)) (q (w 0x36a63478c0f081d 0x2b7a6d2c3c31b49 0x8d40e64adf86da 0x117c0ff8d1b00fa) (w 0x371652089129b87 0x366a6e6cc911225 0x2cc67f4a9b9536 0x244413288e29bab))) (q (q (w 0x3f2488c1950fee 0x377606f8dd98316 0xb640fd822f12dd 0x95c5f24de18d5a) (w 0x366c52589bd05ae 0x5c46c94de983be 0x1fec29f8a069bf3 0x8ac18e4dfb851a)) (q (w 0x36f66de87c0863b 0x11a46f384f715e9 0x36f61468dbc95eb 0xcbc05e8a6b0219) (w 0x43630285b4817b 0x20fe10f8b7f107d 0x37fa535c2690409 0x39226fec53b02ee))))) (q (q (q (q (w 0x304c3844e0184d2 0x2f2609c71704f2 0xcf46044e058166 0x29e653c8a409813) (w 0x15a2207c1a1081d 0x16441e8843d0806 0x1c6c6488a4108ba 0x382c28b83d09c17)) (q (w 0xf8c3bb4e0b9922 0x32446b383d09c1b 0x35c3f64e0f8e22 0x1ebc06b886a9c2f) (w 0x2cc19382b29c53 0x16641be85909c57 0x1b941ff8403083e 0x1a9c677437d926e))) (q (q (w 0x37241ff8db499df 0xf8c2db824d1172 0x87a45cc1e115ae 0xadc159828f0382) (w 0x16da71bc3271b6b 0x78456b83e30c52 0x17862f088d49c7b 0x6246ac0d70fe9)) (q (w 0x1fd271fc50b0a32 0x3172720cb230106 0x1aa44034e4998ca 0x93c38448078c1a) (w 0x262463d86090406 0x149a4d3c9a70652 0x145c6364e4b89b2 0x3745cb4e518a12)))) (q (q (q (w 0xfe421b83ea972f 0x37470b4e5787ea 0x37406b87d69c2f 0x397e3238b769cb7) (w 0x394a732cbe3077d 0x9240f64e6d8302 0x39ce10282011ce3 0x1af439e861b1719)) (q (w 0x1f4c2ba84f508d2 0x122c3d88a0f13ae 0x186e29c84f508d2 0x2e36457839d1ba5) (w 0x2904464c8c91921 0x6246974e7588ba 0x39fe22d85989a5f 0xec2742c4570c7d))) (q (q (w 0x7f2743c19511c6 0xc8a744c1af0362 0x2f9448f4323832a 0xa4c1cb89bc97cb) (w 0x248c4d143979232 0x2e365c682029247 0x1dbe14382e30edd 0x1aa430783791741)) (q (w 0x231e1ae88c686f3 0x62463f8335064a 0x17ac6be83aa9d17 0x3743eb4e8d84f2) (w 0x156c2b18bf09d1f 0x3a4e19f86e89d23 0xebc31e82571309 0x15d40b584470762)))))) (q (q (q (q (q (w 0x2e042564e9597d2 0x3a5e1ed85b89703 0x1b1c382844319e9 0x15041aa892299eb) (w 0xeb411888aa9d33 0xcdc0ca8b01145e 0x3a7630185b69d37 0x80a750c5eb1155)) (q (w 0x11a45c08ea3839e 0x3c47508a2e9703 0x3aae301863c9d4f 0x173274cc0d11d31) (w 0x2cc15e45cd8312 0xa1c74c42bd832a 0x1ac40ef8b8c9d33 0x3c47508636971b))) (q (q (w 0x1ae2756cadd0c02 0xb9469f4eaf8d32 0x1a641728e989d63 0x3ace2e4895e9d33) (w 0xbc40234eb59182 0xec40d08eb49d6f 0x321e643887a9d73 0x37da75dceb71a7d)) (q (w 0x3a6447a4ebd988a 0x248442e4ebf93ea 0x34fc1728ec19076 0xc6475f84690a72) (w 0x3a2c58083b10342 0x80a75fc2791d12 0x3b161928ec38f2a 0x3afe13c8ebf066a)))) (q (q (q (w 0x2462763c7f71989 0x22bc1cd8ec98526 0x65476081df0406 0x11a455b8e8b1d8e) (w 0x3b0669f82e50a72 0x21cc763c5c710d5 0x3312765cab71d16 0x2adc3fb8ecb1d32)) (q (w 0x25942e3895e8fef 0x3b043fb81a11d97 0x80a3fbcebb1d7e 0x1e5475fcab7115e) (w 0x3b3619a83251d83 0x266a3fbcebb0fee 0x24844b04ebb9d6e 0x337c48881a11096))) (q (q (w 0x21b42a08e9911f2 0x1fdc4508ebb1d16 0x25d23fbc69908d2 0x321c75688899112) (w 0x17244ba4ebb9d7a 0x2db63078b6c9d9f 0x14ec17282871701 0x21dc4b4890101a2)) (q (w 0x3ab474581a10632 0x1a6413c8e890762 0x12a41e98d9a9703 0x15b44d780c71892) (w 0x13dc5ae853b0f62 0x11a44278873013e 0x14ec4904d9b8d32 0x171c43588491da3))))) (q (q (q (q (w 0x68476584691b36 0x3a2c66183231942 0xa1c06889229b37 0x33744b2492385ca) (w 0x2e046cd4cdd931a 0x366e30785b49703 0xcd419288af1d85 0x3aec55b8b811d87)) (q (w 0x21b476889609703 0x3284745884b0342 0x22843c588c50646 0x11a43fb8b8112fa) (w 0x2e062e488b28fef 0x10cc43e4ed191be 0x283c4eb86f91822 0x1f4c3e880350102))) (q (q (w 0x37fc2bc8b7b17d2 0x19f434c84690a72 0xeac1a38eb910fb 0x15cc0b58aa509da) (w 0x3b443478bdf17c2 0x2f7e3fb805f190e 0x1ae2608c0931a69 0x2f7c75e4eb9808e)) (q (w 0x2f7c1988ed097bf 0x33bc4684bdf8fee 0x20e4556831909ee 0x3a2c58083b110b6) (w 0x6a769c27908d2 0x303405b80a91c1a 0x120443e84ed09ee 0x2a415b4c0d82d6)))) (q (q (q (w 0xe040e2828f0fe6 0x303456b8903040a 0x15bc74582bd0632 0x1a3c52b83ab068e) (w 0x1bc43fb805f1da6 0x9e47448bdf04f2 0x304447e4c0d97be 0x13dc0b88cef17d2)) (q (w 0x30462348873109e 0x2fa4109c0930425 0x212427b817119de 0x14e460885c710d6) (w 0x304633e86d308d2 0x103c74582bd1d96 0x2adc3fb8c0d1982 0x2f7e5ef8ecd17be))) (q (q (w 0x5c413c8d8910f9 0x25844368c1109ee 0x1e2c462840f1d16 0x238415e83311096) (w 0x1fdc02f8bdf1142 0x103e3c588c4857b 0xa3c5ee487d9d76 0x13dc068821f0ada)) (q (w 0x240457389030a76 0x68418c868f12d2 0xec4474885310ee 0x3a2c13c8ead1602) (w 0x33046538cc28633 0x33344b543198632 0x25f44708c8517bb 0x2f7c761831897bf))))))) (q (q (q (q (q (q (w 0x1fdc15e887d156e 0x35f406c87fc857b 0xaf438e8ebc8633 0x3ac45c68cc48fef) (w 0x21f638e8cc10e3a 0x2e363f285c70f5d 0x33a415b88b90152 0x22e41478ec09173)) (q (w 0x120443e868f15ce 0x2adc15e87130e3a 0xe8c762487d8fee 0x1fdc5ee887d066a) (w 0x237a15ec2bd0e3a 0x24846778be90426 0x1504424895f09ee 0xec40b581a110d6))) (q (q (w 0x1b4c23482791602 0x84e4b88e8b0cfa 0x1fde0e781b70ef5 0x23dc75f8205013e) (w 0x17f41b2835f11be 0xeac1a389751092 0x84c4b882791602 0x25c2109c8c3156e)) (q (w 0x170c2e082130e3a 0x2122109c2bd0b8a 0x284474a435f866e 0x11a429c84f716ba) (w 0x257a43ec09f0cfa 0x22e675f82531866 0x21f6552887d1186 0x21cc0eb8e991331)))) (q (q (q (w 0x21f44658e8b1d7e 0x21ea43ec325130a 0xd7c43e8a11956e 0x170c2e282130b4a) (w 0x23da43ec2bd0b82 0x8140eb81b7142a 0x2d743dc87431d7e 0x22e404f85c108d2)) (q (w 0x17042e28aa51186 0x14ec624856c9173 0x3afc43984f703ae 0x22e44658e8b19ba) (w 0x170c2e28325130a 0x21f41af8a11013e 0xaf42e085c50426 0x1704109833111be))) (q (q (w 0x75c69e435f857a 0x26144cd8ebf05ca 0x1c7446588a911ca 0xcc42e285c306be) (w 0x1a8c3698213064a 0xf6c2db4213857a 0xcd44558b6c857b 0x1f346be435f930a)) (q (w 0x1f3633e8eb88adb 0x30ca43ec2791d11 0x75c10148b98c0a 0x2db60238aca942b) (w 0x2f764b885c312d5 0x2f7e1098eb111a5 0x20f46ff84ed0285 0xc04485892102ea))))) (q (q (q (q (w 0x24646e68541018e 0x9c015885f1496 0x73456f82930046 0x355c1388c7b103a) (w 0x243c0ef87490406 0x1a6444384690b82 0x2434606c91311a6 0x31645ef88eb116e)) (q (w 0x171c4864c118426 0x30461098c11194f 0x246266ec3db1d39 0x80c63d82fb05f2) (w 0x2f7c4758baf05f7 0x304462c88b7110e 0x170448785c71226 0x2f7e109890d0426))) (q (q (w 0x23aa491c6991245 0x359442f8923146a 0x3c42988431068e 0x1b1c4698e450c02) (w 0x316445b8bdf122e 0xb9427349238426 0x2f7e2e0890c89cf 0x84c4918c11921e)) (q (w 0x34f62f58d7a9247 0x1aa410f87951b35 0x35ee65389128f2b 0xfca491c2131246) (w 0x16dc3158a83000a 0x1f241f181e115ae 0x240c6da80b70152 0x18ae45b868f110e)))) (q (q (q (w 0x243a541c44f1d55 0x248c2e485c10c56 0x240c4c4462b8426 0x248c443862b1b13) (w 0x170448785c9116e 0x35ec109890d0426 0x3034475462b8426 0x22dc2e388d3150e)) (q (w 0x248442f49238b92 0xcfc119883d15be 0x23ac5d789030e92 0x1d4429c8a871246) (w 0x22dc4898d43121e 0x11a42e485c70b82 0x234c31588870da6 0x1d46109890d0426))) (q (q (w 0x3162491c2eb0d71 0x38f43e44c0d8426 0x240c6da80b70152 0x170448788b7110e) (w 0x17044878d89121a 0x1d443478887121a 0x84c3158c0d116e 0x3462109c2131af6)) (q (w 0x87a315c6010c06 0x35ac37587518bd6 0x303637486690d96 0x38ca14fc6b1053d) (w 0x28ec3254d438c06 0x36261a78b1f071e 0x62c52c8def1ca1 0x33b61b88cec9b37)))))) (q (q (q (q (q (w 0x19a43658d6b043d 0x18463088ba09c67 0x2e8622685530b21 0x166220fc41f126d) (w 0x33d43084e3d832e 0x3a5617c83408c23 0x289a20fc41f0dc9 0x13940914e99850e)) (q (w 0xd3c50e82a49d3b 0x946854eab850e 0x3ac61468dce9a17 0x385a64fc125193d) (w 0x1c440844e1781be 0x148e38d85228213 0x2fba3a2c6790e89 0x1a9c1454bef8e36))) (q (q (w 0x33de0cf8cf68517 0x139a3b7c6a10edd 0x1ac46b544e78cfe 0xe9e17183a69ad7) (w 0x1ce2051c05f0145 0x19ec5de4739876e 0x6ee34481ba977b 0x376a41fc327107d)) (q (w 0x1a140b44ddb8d0a 0x359e3878d6682d3 0x3ab271bcd171c6d 0x5c18c4ebb8e2e) (w 0x36d66078db48633 0x8a25b3c68316cd 0x1a4444942298d0a 0x205627f88149127)))) (q (q (q (w 0x1e6a49cc69f1271 0x1c6445343b7876e 0x229e2648af48f37 0x31fa008c01100cd) (w 0x1c4c74d40678312 0x17862e785e095eb 0x281a63fc71d1d19 0x11b41fe4a079a2e)) (q (w 0x11b61718eaa87fb 0x370a420c2bf1081 0x19cc24f419b8336 0x3043478521056e) (w 0x1a645d84dc3867a 0x36a61988da89d1b 0x2f2008c4090021 0x65470240bd8306))) (q (q (w 0xff626483fc8307 0x21026cdc71b1b35 0xdc435a48418de2 0x212c34388a686e3) (w 0x37ba35ac96112d6 0x10dc2d94def8316 0x1bac3658750886f 0x182c31e47518dd2)) (q (w 0x14241be460b889e 0x17d439c4e058d92 0x1f8c2ff45f58bee 0x1134007442f885e) (w 0xdc40784e9b88aa 0xde638786c706f2 0x3242517cd11145d 0x19d2688ce0f1c92))))) (q (q (q (q (w 0x11fc2c883070dc2 0x102421e86cb16ca 0xb3c16a82d1043e 0x804535859b07d6) (w 0x2c0048c5d0e92 0x32447058ae90056 0x382a167ca4108ba 0x20ea16acc911c92)) (q (w 0xbe41bd447f813e 0x2e9a1bdc7cb0c22 0x15442a3892f0032 0x262463d8a148c23) (w 0x1b2e3478d2b0652 0x1dba370c9891b69 0x344416a4b658f06 0x2e9e54b896885ab))) (q (q (w 0x317642c85c910d5 0x2582688c78b1bc5 0x383e4608de38b8a 0x132c10985bb1a7d) (w 0x3aae54b88c09a7f 0x3b0e46785c512f9 0x1632762c4cb0b01 0x310445a458d889a)) (q (w 0x3c469e896e9883 0x2dcc3ca4d3d8e1e 0x34f44744ecd98f6 0x3b4e64982ef10fe) (w 0x692167c2cf1ce9 0x2b2a69ecd3d036a 0x34fc26582131da6 0x25d42e0897c9da7)))) (q (q (q (w 0x237c2e088e09dab 0x3b4c2c0c5811daf 0x2582769c4cb0426 0x62c73a4ed9947e) (w 0xb841a386f89db7 0x16e42db86710be6 0x2d1425683d3018e 0x14e435889af13ae)) (q (w 0x37c7368a9a968b 0x2d143e88de71072 0x132c234887f11ba 0x132c54f81df0d32) (w 0x324c35c4e6d8d32 0x19f434c84cb1dbb 0xa4c18089189dbf 0x8c19f8c7b0286))) (q (q (w 0x80c11681cd004e 0x20e427687491206 0x5dc3e88b931862 0x237442d8539168a) (w 0x77c34c846910fe 0x34fc7698edf1cda 0x1a6454f84cb0426 0x84a736c4cb0426)) (q (w 0x366c76fc4cb1d8a 0x21fc1674d9b9cda 0x34fc24084a71dbe 0x39b438d8ed30de2) (w 0x19f434c8edd1b36 0x3b5a167c4cb0426 0x84c34c82cf153e 0x169c25442cf8996)))))))) (q (q (q (q (q (q (q (w 0x3b607687d69b37 0x34f415f8cbf15fd 0x13846004e6d9b1e 0x12dc6b38b7d0886) (w 0x3b4e6b6870f1142 0x2df422184e110a9 0x170444e84b71ace 0x21843878d6d1da6)) (q (w 0xa34736859b1daa 0x2cc71b44b78d1e 0x2f3c4804d679206 0x3b7634c84cb12ea) (w 0x21746dc817717d1 0x19f435c82e911ea 0x84c34c846906f2 0x1c3c72285310996))) (q (q (w 0x16d21bcc2cf0d8e 0xde46dcc1b1036a 0x12dc76e86010d52 0x132c1098d3f059e) (w 0xb3c25b8edc86f3 0x3b7626582131a7e 0x240c370c68f0dc1 0x24c1678d3f1dbf)) (q (w 0x3b7430086a91b72 0x387c53f437986f2 0x12dc1bc8ed91b73 0x34fc26582130cfa) (w 0x3641df4379859e 0x16dc0da8be3197e 0x203437c85f30b6a 0x11a429c84ad16aa)))) (q (q (q (w 0x363c06384cb0d32 0x1ac40ef82d9068e 0x1fa225bcd3f051a 0x363c1bc84b7197e) (w 0x20ea25bc2cf1a7e 0x229c64082e91ace 0x89447a47e98cfa 0x34fc33e86990fd2)) (q (w 0x84c1bc82cf0d1e 0x3b7a112c4b70996 0xb3c3478d3f1a2e 0x2122112c2250126) (w 0x229c20586b50b82 0x3b6426582130cfa 0x24c68b86ca896f 0xb3c3478d3f096e))) (q (q (w 0x3b646dc822506f2 0x132c109867d044a 0x3b547698860844b 0x39b4146868f0b36) (w 0x34fc36980c50b82 0x89438d856b059e 0x341410f40c5857e 0x22821bcc68f1312)) (q (w 0x382a25bc89d0b82 0x279c70546b581be 0x3143788cbf0d6a 0xb3c69f8481094e) (w 0x180461c40c5844a 0x1ad60d881b51162 0x2adc38d8edb05a9 0x34fc24084a7018a))))) (q (q (q (q (w 0xf0a062c225059e 0x89600a8019001e 0x1ba2167cccd17b9 0x330216ac6690cb6) (w 0x31426582131d8a 0x38c1df8da48fd3 0x1fa46c78cbf01b2 0xb3c2d28d3f156e)) (q (w 0x171c42747e9818a 0x38c466248a79092 0x31426582130fd2 0x19c41498794818b) (w 0x84e0ef896f1232 0x22a43f4c5c71139 0x23942e188e097bb 0x235606e88d497c7))) (q (q (w 0x1b9261cc547182d 0x14746464cbf8d92 0x11dc5444ccd8a1a 0xd9467a4d05815a) (w 0x359e013849c9a7f 0x1a34363893313a1 0x369666c86b89267 0xb726dcc4cd0d32)) (q (w 0x87a705c1b30362 0x14745f84e318496 0x26f43d14e6d8a1a 0x1bcc1a385f30b6e) (w 0x14e45a2864f1352 0x1bce4eb89af0d62 0x1e8e289851b1085 0x247a5a2cbe50b69)))) (q (q (q (w 0x2d125f2c3c3077e 0x77c35881b5042a 0x19cc66d8752842b 0x19ac2c747538cda) (w 0x24622c7c5e90eb6 0x17cc1a385bd0ce2 0x12ac36f89a907a6 0x1ac44d789d7095a)) (q (w 0x336e2668a86968b 0x3a4e34685211d25 0x1bca769cc7b0a45 0x2baa379c69f03be) (w 0x1a645064aeb8d3e 0xffc20185649dbb 0x1cac3a580a49dc3 0x11bc5b5472b80be))) (q (q (w 0x1d2e60284a888df 0x1be2188c0d90621 0x1fca3a5c9a90e96 0x525b5c0ab0172) (w 0x303220dc41b0876 0x144c34681df05f6 0x296217dc6b10e36 0x1f9a602c71b0a26)) (q (w 0x28740dc476d8eda 0x1f9e0cb88428373 0x1892430c47510c1 0x127a312c6ad06ca) (w 0x17ac6be4a1d8156 0x34fa606c3ab0c7e 0x199c5a54d3f8d5a 0x72415d4b4b8cca)))))) (q (q (q (q (q (w 0x143423a849a9dc7 0x2ac3f24ee58d1a 0xd7e1af8ea68fcb 0x26bc1da85ab0955) (w 0x27aa2d5c2e50ee2 0x3a841d54ea78a1a 0x6dc1024ea19a4a 0x9e475083090546)) (q (w 0xb94143867f0d1a 0x3442d58d111dcf 0x170443545ab8a76 0xed22d5c5ab1dd3) (w 0x9e477387711d46 0x21b429d840f05ca 0x12dc15f85ab0e16 0x27ac5318708876b))) (q (q (w 0x3234666840f8ab6 0xdac6418dc10d1a 0x27ac28688548b57 0x103a385cdc10d1a) (w 0x16ac2e28c010a1a 0x320c6e0868d1d16 0x304425b83b506d6 0x103e2e28dde876b)) (q (w 0x298e1b984151d4d 0x143437186ef0ac9 0x73453546e38e12 0x182433286e31b42) (w 0xe6419a8985082a 0x1a3413c8ca11d42 0x1b8c2e288b48dc7 0x1a342538bc70c4a)))) (q (q (q (w 0x298a371c2990ad6 0x23e445086ad06ca 0x15ac34684a70dc6 0x1ab474846e3876a) (w 0xdac4c2841519ca 0x14343128bf08ddf 0x370434686ef13d6 0x1042312c36b1906)) (q (w 0x6cc0da888310c2 0x1b8c1b58c830c4a 0x30441da8dc10d1a 0x15dc22383f6876b) (w 0x2d0c41e84ed02e2 0x16dc45b81db1d26 0x1f5425583d318b2 0x273c068878116aa))) (q (q (w 0x14c4078834705ca 0xd7c6e08d6510be 0x18043638e450d6a 0x15de1da868d0de2) (w 0x1284332867305b1 0x1bc435a835e8c4b 0xd7c1988ed686bf 0x321477146e38d1a)) (q (w 0x3443f8d250bd6 0xd7c76b46ef8366 0x321428248618d1a 0x1434455837310c2) (w 0x1b8c69285eb13d6 0xdce34684a70ad6 0x1bbc64285c9102d 0xdcc009887f113a))))) (q (q (q (q (w 0x33921b9c6e30d1a 0x21fc636821f0ab6 0x320c1988335064a 0x17242d5432586d6) (w 0x14346368411190a 0x320c19289eb0e16 0xc961b5868d1b82 0x305c67a833108e1)) (q (w 0x23944fe850d0a3a 0x2a3a192c36b064a 0x26bc6a844718312 0x8441c045059362) (w 0x22ac20a45ab841e 0x11d433a4415866a 0x1b8e0d981b50822 0x274449b84230939))) (q (q (w 0x3012377c6c70d1a 0x151c722470b8342 0x218605d82b6902f 0x1cb249bc56319c9) (w 0x1cb62898e4d0ce6 0x30323a8c9850ea1 0xfda4e7c279089e 0x298e1ed89eb889e)) (q (w 0x14742094a8f9db2 0x22e476a4bc78a1a 0x6cc19882b49173 0x24bc5cc4c0d835e) (w 0xbf47114b99878e 0x24cc636834108ea 0x30140cb8dc1147a 0x3216289868d11d2)))) (q (q (q (w 0x11d4189878900b9 0x245c68c885310ee 0x324453083c91732 0x30140cb818b1482) (w 0x144c4fc85130d1a 0xfaa3c4cc8519b2 0x2e6448082fb1102 0x298457483c9039a)) (q (w 0x11744fc8a411922 0xbee28984a70f12 0x9a461986091171 0x1e26289887906f2) (w 0x127c0558a79077d 0x29842b481cd08ea 0x290245cc18b1482 0x29e628989f9087a))) (q (q (w 0x1bba4d5c1a11355 0x126a5ccc5130176 0x69c2088015077a 0x381433580b90156) (w 0x6841be893b0b32 0x128a0d3c5130d1a 0x107c4d5437d8342 0x24ee36385130d1a)) (q (w 0xdec0f0828303f5 0xf040cf87cb039a 0x2d405c80ab0cca 0x2b4c37784670b32) (w 0x1b1c20f8933147a 0x21fa141c5130d1a 0xa0c42b888700ba 0x2e6451e8309057e))))))) (q (q (q (q (q (q (w 0x1a34363841f15a6 0x17628986ef0126 0x3a5453b8ad10505 0x336405a80f700ba) (w 0x2e643a986ef0b32 0x1b1c20f8933147a 0x164202ec5130d1a 0xdf40d34283889a)) (q (w 0x10441e041a78a26 0x119e2a8880686f7 0x26121bcc87906f1 0x68473a46ef84da) (w 0xc9619283728ea7 0x29ba1b9c55b10a9 0x1f2e2dd855b8d32 0x29ba403ceb71db9))) (q (q (w 0x215e2e48699008e 0x1d42192c6170649 0x35c1de48799cda 0x298407d849d01ba) (w 0x26ae530889e910f 0x25d41928ead0769 0x2baa51ec90d113a 0xd5406889c5124e)) (q (w 0x249c238886a924f 0x20cc29c889d0d32 0x28f440388df106a 0x3ad442b88c3121a) (w 0x320c49b837088e3 0x5dc74143718d8e 0x1f2e3e58470900f 0x1a6423885bb1419)))) (q (q (q (w 0x2d429088869067 0x5f44358849106b 0x215e44e816b02ee 0x22741b8837319d5) (w 0x21ac2828e6086e7 0x18245be88f706e6 0x22744fd83790612 0x1f4440343739ada)) (q (w 0x21ac47b85058a0a 0x2154303837116fa 0x21241b984ed0a1a 0x20cc46f87dd1ada) (w 0x1f2c44e85bb1b82 0x16ec76e437188e2 0x19040fa8b349067 0xd3c1c98a970c8a))) (q (q (w 0x26ac47b43938a72 0x16ec46188570726 0xf5a322c83311be 0x91c2ff80350fc6) (w 0x28046568b7b1bfe 0x2a5c32086430b8a 0x21543e8842d13ae 0x13b4286851d0af2)) (q (w 0xdc44ba85390c8a 0x1a643e588c310ae 0xdc623885bb0c2e 0x16ec1b88a6f12bd) (w 0x3ad21b8c69908e2 0xdc675e8371099a 0x9ac1ebc19d075d 0x5c40fc85d71afa))))) (q (q (q (q (w 0x261419a8337028e 0xcde2ed886084d7 0x10b647289db11f9 0x230a238cc0f10fd) (w 0x175e266869914de 0x1a6438e8a6f1219 0x3af42b58371099a 0x156e266855a8bb7)) (q (w 0x237c44f83cd07f5 0x5f41c988f71586 0x25d42ed85d7099a 0x156c2b583710e1e) (w 0x369420588f687f7 0xfec42488570726 0x176c2eb84cd0d32 0x15ac1b8870f12ea))) (q (q (w 0x12721c9cebd0ab6 0x79c02143fb816a 0x213c0c088348087 0x3162205c8731152) (w 0x16ec2b583710e3a 0x244a1b8c393008e 0xbac1b885cb085a 0xe4c75b85bb008e)) (q (w 0x18f4302875086e3 0x15f42bc844709da 0x13341da43938e3a 0x3b541dac71d0706) (w 0x214c0b88876885b 0x15f605c8e8e8ab7 0x9ac7458cdf10b9 0x7e2135c16b0706)))) (q (q (q (w 0x5ac745826b1ab6 0x175e05c87e484d7 0x15de2668577122d 0x1b2a2edc0ab0fad) (w 0x23bc07f46458176 0x1c7413546cb893a 0x9ae38e82791602 0x21fc472871d1d15)) (q (w 0x24323e5c1d910b6 0x336433d87e383b2 0x5c406e885a8fcb 0x2ec05c8a4d0fea) (w 0xb9408181010106 0x32c27c483382d6 0x13e628e8d148197 0x1c3c722842d0aed))) (q (q (w 0x114472145778d8e 0x20d605c87d688a3 0xd9c041857d0205 0x1c74533457d8312) (w 0x3b22b6c3310ada 0xed419240e981d2 0x16946a082cf01db 0x10b44c643258b86)) (q (w 0xed62e185a511d2 0x1a6449382e51dad 0x29fa216c5a5099a 0x10b443548618b4a) (w 0x17041b88e8b10c2 0xed41b88ab70e3a 0x371c47e442d864a 0x227e2e1886191ca)))))) (q (q (q (q (q (w 0x1a6444f842d1219 0xed2216c5c1099a 0x15dc48b4325864a 0xc9446988eb1226) (w 0x170c21685310a72 0x1a341af80ec864b 0x1f9452940ed8e26 0x15ac34c8cc51982)) (q (w 0xd7e0768371099a 0x21b44be82e5124d 0xed634c88f911c2 0x10b64748dc71201) (w 0x1a6449c8dc70f95 0x15de1b884cd0ad6 0x15dc541890310f1 0x1f444d789d7085a))) (q (q (w 0x3a2c45183b50726 0x185c13c871d1d12 0x133434c868d094e 0x1a64430439386e2) (w 0xc941af8393099a 0x40c05c8e28876b 0x249c435818906ce 0x1a64660842105ca)) (q (w 0x33142e38371099a 0x1a641da842d059e 0xc941af8393099a 0x14e42be88a2864b) (w 0xc96253835f064a 0xc944698dc711d5 0x36e2192c4cd0d32 0xc96192835f9926)))) (q (q (q (w 0xf8c1de84771439 0x2f7453083f707f2 0x182c0ac85648727 0x3fc4d3850d04d2) (w 0x2ec1b986e10206 0x1334253889d1092 0xdc42e087e30706 0x1c3c6e087dd0ad6)) (q (w 0x14e44938e2886e7 0x29ac7008975038a 0xba4370837301fe 0x1f8c44e88f70176) (w 0xdc4266856b0d32 0xed619283738b82 0x3b7a216c1d9121d 0x10b42b2c0bb156e))) (q (q (w 0xed419283710ad6 0x1a64537896a8aef 0x15941b8457d899a 0xed419282e90afa) (w 0x159447c45778aee 0xed419283710aee 0x15de2d282ce876b 0x15ac1b881d91af5)) (q (w 0xefa2bec3b5064a 0x16dc0d183e301ae 0x6b4101824d04ce 0x370c37080ff03b6) (w 0x2f74305c0bb0206 0xe0c1b8856b059e 0xc9619283b50afa 0x133434c8dc71dad))))) (q (q (q (q (w 0xed41b9842c876b 0xdce53f83710ad6 0x33641dac8330d71 0xc942668699018a) (w 0xdce1b983710aca 0xdcc441826b11d5 0x37c2135c32506e2 0x11845ab83f70076)) (q (w 0x5ac1b884a70f56 0xee192826b02fe 0xec2b2835f04d5 0x170c427403b86e2) (w 0x1f941da426b9096 0x13342b58699018a 0xec662832506e2 0x215c2e3840a86bf))) (q (q (w 0xc941af817702fa 0x185431b403b8076 0x75c4c28c7f139e 0x2bf413c871d01da) (w 0xec1b884b71822 0x298477284f881db 0x1d2421087c91a9a 0xc442b28cdd15fa)) (q (w 0x2bc24f432583be 0xc94076435f88ee 0x1602076c3710076 0xdc432280ed099a) (w 0x68a192c4b70076 0x70c081852115be 0x2f943a480b914c2 0xc4455b84211aae)))) (q (q (q (w 0x77c07683830ad6 0x3b61b8803b064a 0xc4455b80e317c9 0xc940768eb11b1e) (w 0x243a076c3710076 0xb3a192c9130b86 0xd6c764437381da 0x77c6bd83b59d7e)) (q (w 0x3b41b9803b06e2 0x182c54f8cc08077 0xdc4266856b0d32 0xe0c0768bdd06e6) (w 0xf742b4403b8076 0x235c1e3847507ee 0x117405d89ed0316 0x1c6c28989f914b2))) (q (q (w 0x144c346858e81db 0xdce23a87b286e3 0xf1e60b8ba110e5 0xf563b583d50e6d) (w 0x69a205c03b1db1 0x389a0d3c71f1276 0x29e417d442d8626 0x1c6c3c442fb8e36)) (q (w 0x34437d42fb85f6 0x37cc52044f98a82 0x3b445c456593f2 0x159457483dd0026) (w 0x1a3422e89f91482 0x3b6602871b0a26 0x27e4076892f0ac9 0x144c167871b06e2))))))))) (q (q (q (q (q (q (q (q (w 0x3b668884a70816 0x102e2278457001d 0x40c08080b915fd 0x154461c4565833e) (w 0x176388805c8afb 0x1fca2c0c25b18cd 0x2e7a294cb6b0a52 0x9dc5ce458f86b6)) (q (w 0x189c3118cbe8c17 0x2a341fb85b70826 0x298429483e303c2 0x3ad43468a8f178e) (w 0xee076803b1d96 0xbea294ccb91bd1 0x3b4378805d0d6a 0x86c1a042fb8076))) (q (q (w 0x2ba436488b90dd2 0x1174520843d0ad2 0x30144fc8edb17de 0xd06289868d0e36) (w 0x188e33786651b19 0xde210ac2150a51 0x322210bc21b042e 0x235a294c1df0d62)) (q (w 0x1a3472686231a2e 0x3a5c37146278176 0x188c1e488d70362 0xaac332866b0cde) (w 0x2902155c68d1c9a 0x318446b80ab077e 0x144c5308c871d7a 0x1c2c17d83408c47)))) (q (q (q (w 0x3b401d8623094e 0x20ac2e3882685f7 0x229c1898b6f02f2 0xbbc662834f050e) (w 0x117c6bd8cc3042a 0xe4c66081a700ba 0xaac04980b505f6 0x129c66c8a610c46)) (q (w 0xec28980ed0d1a 0x16dc1f1888e80bb 0x1814396863d0492 0x3af438d845d06f2) (w 0x1743138513190e 0x1caa01dc0ed0076 0x5f45da405d8102 0x5fc40840818626))) (q (q (w 0x150449340ed82fa 0x83418582a282ff 0x7543b1875f037a 0xb1c06981bb0d12) (w 0x1e0c3a18b490516 0x7ea069c2e3050e 0x714715826700ea 0x12e0c9800d0096)) (q (w 0x12f203ac0e7143d 0x2dcc10f41938a9a 0x1b343678d6b0b66 0x180456e8b5b0cd2) (w 0xaca0d3c3650e2e 0xa340ef81c51bc2 0x85632e84bc83ab 0x1caa133c31b16ed))))) (q (q (q (q (w 0x1cc43d484fd09e6 0x141c2c942ab80be 0x1040f442fb8a92 0x2a920f4c5b50b66) (w 0x329449689810642 0xbf4098811a8617 0xb2098c1510112 0x84411d82371382)) (q (w 0x39a42f783ed077e 0x1ba43758657097a 0x4c604481510262 0x1424364845d083d) (w 0x62c2ca41518d1a 0x171c4ac42fd8a12 0x86c08d434192a2 0x107a044c0890262))) (q (q (w 0x278404484c10cae 0xbf4364840308f2 0x16540cb859108ba 0x171c4a840898a12) (w 0x3144ac80c50237 0x14242c8808908ba 0x11740a88cca8113 0x22628485910112)) (q (w 0x250c098c5c11281 0x86e2e4894082a3 0x264448042fd917a 0x2221c9c91710ee) (w 0x31446d441f8a8a 0x195c2fd44c191b2 0x17be2e0895289fb 0x171445e45fb92a2)))) (q (q (q (w 0x35bc45f46239286 0x19162e589488c4f 0x12f2344c5c11285 0x152c14146e387b2) (w 0x1c2e34a895c8507 0x37b2371c54b0dc5 0x2c6413f47118a96 0x640078c17077a)) (q (w 0x1acc6df472d802a 0x12f433785bc8e63 0x195c10a45bd8d5e 0xef458c83f4842b) (w 0x3c00a80190822 0x684388841f17ee 0x1aac0c9475f8e3e 0x19f433f88d88327))) (q (q (w 0x1b0e33086c28ec7 0x190636d86410db9 0x12fc26184e10acd 0xdce28783728db7) (w 0x1b7630683e51269 0x127425084db0a55 0xcd41ae452b8d22 0x197c3398e5c8ed7)) (q (w 0x1ea62ee86408f13 0x1ece33386730979 0x1f2e1df83c10979 0x1f8e47980c511e1) (w 0xada3f2c0df18b5 0xa641848317149a 0x20ce6c087909023 0xc242bc3130061)))))) (q (q (q (q (q (w 0x1afc2f04861862a 0xec49f46bf8d82 0x1f046da4879818a 0x6c40da85b89107) (w 0x6d644a86af07be 0x227e2ae855718d9 0x130646d803b0981 0x22e628c850b0821)) (q (w 0x5c3d785c91421 0x2e4246bc013001a 0x2af2472c67d099e 0x28400349278a32) (w 0x2832050c2870132 0x11040b24937899e 0x2fd2036c4bf00da 0x1a3c23841658a22))) (q (q (w 0x165a238c87f0662 0x273249cc7190a9a 0x145424e493b85ca 0x26462a6830c9303) (w 0x16524d3c41d0b29 0x6cc6fa49c18a0e 0x117c5c741b3835e 0x273e0708ac4939b)) (q (w 0x369a4f0c5c710a9 0xec24fdc287062a 0x182a508c3ad12ae 0x62c008436b86d6) (w 0x152c734460b8aa6 0x28f62a28e68943b 0x2a9a502c1a11409 0x3b3449a4a5382e6)))) (q (q (q (w 0x180433486cd0d9e 0x128253cc7151c8a 0xf460d4a8f8172 0x75255ec28d18fa) (w 0xc4407187eb016e 0x1a5c4ae89531b1e 0x25420eac8950d2a 0x363c2f74ac58b82)) (q (w 0x2a405b87ea95bf 0x2bae0718d6295d3 0x2cd606c80e30fd5 0x41a56fc95115be) (w 0x1d242f741078176 0x71456f4b7d92a2 0x23cc17788db16fa 0x2e2a56fc5bb05d2))) (q (q (w 0x1ccc15486510ca6 0x26d450c42a98d06 0x132440347338ee6 0x97c0b98394900f) (w 0xac406380fe84bf 0x21dc4518bbb0c9e 0x13ec2668699094e 0x62454f89169433)) (q (w 0x286626686991432 0x2df606284f5131d 0x83c116823716c5 0x2e460158d669717) (w 0x2ed25ccc55900f1 0x4025cec685062a 0x2e7e0c58b511cb6 0x83c10882330da1))))) (q (q (q (q (w 0x2e862ac8d188da3 0x240465b82871739 0x14fc149821e978f 0xac6488cc28a7f) (w 0x147c287800e97cb 0x1abc1f28bd097eb 0x1444283800e97a3 0x141c70c4c0f9722)) (q (w 0x3b5261cc4730a8a 0xac4428473143e 0x4fc76a4c67929a 0x320e2888e7e98ff) (w 0x25a2633cc6718fd 0x19e47574c7f9d1a 0x48a642c03b131e 0x32144ae412389be))) (q (q (w 0x2bba642c94d18ce 0x32440158d4d11de 0x9841a3898d14f6 0x24044588395071e) (w 0x29722b2c565105e 0xa860db80930542 0xa8407f8be515fd 0x25342b287930ee6)) (q (w 0x13b463084828543 0x71436c8cc31daa 0x282447489b50ca2 0xe4c0688bc70f26) (w 0x1a640db88b110ee 0x263c18b83830cf2 0xa845cf82bf0076 0xc5c64284cd12d2)))) (q (q (q (w 0x319c4ae803b131e 0x8d468542a1929a 0xa8615088888727 0x8cc11a8a950285) (w 0x11dc05a89ed039a 0x2a5628a8ba68acb 0xec4c786790aca 0x19e454a456592ba)) (q (w 0x2a564ae803b131e 0x37544778bc711d1 0x21dc54b89691582 0x19e445883fb18ee) (w 0x2a5405a803b131e 0x25740db85650fae 0xfec5f28ba687f7 0x257401d898f0cf2))) (q (q (w 0xa84429894d18ce 0x21dc5cf89688543 0xfee429816f02fa 0x2d42b2c16b0205) (w 0xa864a682a107f6 0x29740e28aff01fd 0x16ec17782e911d2 0x326c3ec42a18542)) (q (w 0x2eec2bc80930ca2 0x5ac18d84fb1432 0x19e406a810110a6 0x14ec266803b131e) (w 0x40c50c8bd681ab 0x6dc06a8aff004e 0x23a44b4803b131e 0x9c2ed40d583b2))))))) (q (q (q (q (q (q (w 0x29f40c480df01f2 0xb9448080d510ee 0x40a06ac1d911d2 0x2bfc08043fb804e) (w 0xb945ac88e88bb7 0x3540d083fb0bb6 0x245c633895d129a 0x8b436840d58542)) (q (w 0x188405d81cc8da3 0xfec2ed82bf0da2 0x245c4a681a1173e 0x263c06a8c7f0542) (w 0x2534633895d0076 0xbc474640d59112 0xc5c0bc83948543 0x176e2a28078872b))) (q (q (w 0x20d2368c3cd151d 0x35e407380ff176e 0x113c5d047d988e6 0x2d41fb8a8d0346) (w 0x40407f83e1058a 0xb165db88850fae 0x241e6813f1ce5 0x81413c827b058a)) (q (w 0x257444487d90402 0x15ac4a680d5099a 0x143c24f42c5899e 0x20d605a89808fb3) (w 0xd7a442c5150b25 0x21c1df435f8d22 0x10d437a4087804e 0xcc4eb82ab1cc6)))) (q (q (q (w 0x14043c8801d012a 0xe3c5ce8b6f1b4e 0xa1c1718b1f1a46 0x1a141a786a10d7a) (w 0x1c5469b42ab862e 0x28662f68e849303 0x364253ec0db0985 0xf640074a8f8a72)) (q (w 0x10746364a959632 0x732577c4d90872 0x293424f4aff841e 0x2c6624084ed09f6) (w 0x14e201851900a5 0x1fd25cfc6511b4d 0x1e425d0c0e501b6 0x39fc6364ba78df6))) (q (q (w 0x2eee20f8bfd1ca2 0x2f1e229845b18d9 0x18525ebc26f0399 0x8125f2c63504da) (w 0xfa40d44bfd84ee 0x1a0c2348be88353 0x2cf42ba4c6789ea 0x3a1a59ec68309ea)) (q (w 0x18fa1b4c19506d2 0x2ab46124be597ca 0x31de298853911ba 0xf5a63fc2d313d1) (w 0x206442d827d06c6 0xc24547817b02e2 0x21fc58489771072 0x10cc067873887af))))) (q (q (q (q (w 0x216c41c809d012e 0x319c5648b7b1bfe 0xf5c0b58189032a 0x31dc63f88dd09ea) (w 0x21fc35881a711d2 0x132c34c867d0706 0x238406288e708d2 0x2ae447340978b8a)) (q (w 0x25c4688c99018a 0x33e14b8090812f 0x362c5778a611741 0x11cc76b8d87143e) (w 0x1ce670d88e687af 0x3b5a4bbc44f1981 0x2e8625e8ab987be 0x13045d086af1dad))) (q (q (w 0x31de3598e029743 0x31b426d8aef1741 0x237a5d0c977083a 0x1d44684c7f8b3e) (w 0x1a6434d88e111b6 0x28d476848e18d2e 0x28a51accc11dae 0x12a44d1801f006a)) (q (w 0x283c4d7848b0912 0x14e42ba87d30fa2 0x31dc46d40a388d2 0x111c51a88e90146) (w 0x239c33c8aef09da 0x49446e84cf1742 0x11845f14c8591c2 0x6040778a1f00da)))) (q (q (q (w 0x2d4c46d885b01c2 0x2bbc27684470146 0x237426788e70cf2 0x2344470812509be) (w 0x107429284db190a 0x1b646c8ba10a5e 0x10742928ab918a9 0x28e03688e91742)) (q (w 0x1c5c04b83231165 0x330443f8e1f11a6 0x1b447480a311b6 0x14bc26d8c8511a2) (w 0x19e420e88dd0a4a 0x1b646c8ba111ce 0x1b6036845d1981 0x1074283844d18d9))) (q (q (w 0x2ac0a4409780da 0x11d443f84a107ea 0x69437988e88147 0x2ea429d885a8293) (w 0x3fc08180c70312 0x28c1fa849907a6 0x143c41c881902f6 0x2d4c47441a591ba)) (q (w 0x35c33a885b0d52 0x12546a680ff0116 0x9e410281a5092e 0x5244688c9311a6) (w 0x1ae43e884dd08ea 0x20e440c817b0afe 0x19e434c84ed0a1e 0x2bda045c8dd099a)))))) (q (q (q (q (q (w 0x16bc47481cd0e2e 0x9e457e8b53040a 0x35c46881a310b6 0x237443f8cb90206) (w 0xf3424b83bd0122 0x19c426f847510fe 0x13b428784210116 0x330423088dd099a)) (q (w 0x1b41eb88db012e 0x28c2238ba111ce 0x1184210808b0cb6 0x2e8447384471982) (w 0x1b41eb88db012e 0x31b2036ced71da2 0x1b620e806d12ee 0x3662045c7171c89))) (q (q (w 0x112c5874097869e 0x52644f8e448147 0x324c6a68ab111a5 0xf7c03a8acd07ea) (w 0x11e476884210982 0x69635c84c11982 0x1c3c30084310291 0x5262608cc10d8e)) (q (w 0x237420584cf0349 0x330452083f71b62 0xf7c1eb876311b2 0x52447486950982) (w 0x35341fa41499dae 0x10c605587f4834b 0x34b21bfc3ff06fd 0x1256303855d0d56)))) (q (q (q (w 0x236224cc1e11dad 0x133426788db07ae 0x80c5eb82008943 0x1376526810289b7) (w 0x108424c8afd17c5 0x165c03685948843 0x12663558aa080db 0x1aac24c84151ac1)) (q (w 0xfa4727452f8e3a 0x67413e807c87d3 0x16be05a8ac08aff 0x320a33ac51118d9) (w 0xa04275489f8e42 0x152c63642818936 0x19e436b48e18a8a 0x25de3668db68daf))) (q (q (w 0x2cca55cc70f1b81 0x1b1c3838b4304ae 0x1ba383c68d0e1e 0x141c33a425584aa) (w 0x19c1b587228ceb 0x13ec342826686d7 0x2c402942678d7a 0x3ea029c1970016)) (q (w 0xf8c021470f81ca 0xfdc1c883ea8087 0xf7c6d84ac188ba 0x28ee51d838e95df) (w 0x2c3e56683df0349 0x1f1a1b3c0e106cd 0x38c23e3c0e301b2 0x35a2117c2f9045e))))) (q (q (q (q (w 0x1c2a17cc65b0cae 0x5f46af470b8d32 0x11f623e8b0a9687 0x281a585c0e31485) (w 0x281e14687fb1462 0x2e8645e80c5117d 0x2ea6412817310d1 0x20565c4809f1029)) (q (w 0x11ae23584f109ad 0x8341dc83bb0511 0x89c2ff87e10ece 0x134c121861f0832) (w 0x2d7c6ed85d3086a 0x200c65686f5071a 0x1dcc3a189d70f26 0x19e436986950ee2))) (q (q (w 0x89e18a82ef0d7a 0x11dc05581170121 0xf341e483bd191a 0x2ac05c8406822f) (w 0x141c2888c8c8487 0xa245d888c08513 0x233434c8047093a 0x2a2c07d43b98076)) (q (w 0xa5408b43bb97ce 0x21641dc83cd077a 0x337475e411797ce 0x3af46308eaa8773) (w 0xec4668679008e 0xee408b8a03117e 0x235c45e8a03117e 0x135e14989568773)))) (q (q (q (w 0x1d2452582d70406 0x17fe0f785ba89e3 0x10c476815b05ad 0x284c3f9404383ce) (w 0x54c16d415b8d32 0x11dc05582950122 0xef413f815a82a7 0x354c33c8b8d077e)) (q (w 0x3f40a98c5c82b7 0x24c5b841538156 0xa14146885b068e 0x10c16b80ff02d6) (w 0x56c0f388ed1486 0x7bc358867902a6 0x54e0c582fa8087 0x56e1df83bd07e9))) (q (q (w 0x187e1e4845707f1 0x280c0a380431add 0x10e46b80df0bfe 0x3572278c1df09e1) (w 0x49432d866f1bba 0xeec2048ebd1a86 0x22fc0f3811717ce 0x280c02184f10772)) (q (w 0x51c36984810d62 0xc72021c8d701be 0x1b3c3ca411785ee 0x1ad445441e78cd2) (w 0x1bc425b831d8fd2 0x2dfa1ddc8ab0773 0x92e4c08e450496 0x28822ffc6ab1321)))))))) (q (q (q (q (q (q (q (w 0x2a9a2f2c5e5048e 0x1a3c60646b582de 0x1d9e3898d3e8d9f 0x2cd23f0c87d17b9) (w 0x1a4453247e981ce 0x21e0d7808690fb 0x882454c3611545 0x1a9c23749578312)) (q (w 0x1d4e390875288df 0x24e22b6c6cf0ad9 0x11e451e46cf8342 0x63e0c789cc9273) (w 0x1d424c8c47b14f9 0x1a4419b47518e3a 0x5fe34f817e866f 0x24720d3c6ad034d))) (q (q (w 0xc6c40a41d583aa 0x45e2e78116902b 0x37ea3b6c5d10ed9 0x198471949cd9a2e) (w 0xc2e390830a9427 0x319a208c4110e59 0x1a14399472d8992 0x281e68b8a068e67)) (q (w 0x2d120dcc2ed0371 0x17c05042ed8d3e 0x34e35380d28143 0x40251ec43d1cdd) (w 0x31e441c80c7032e 0x314473846918d2 0x290c51a88e89487 0xbbc20284cb10b6)))) (q (q (q (w 0x32e427883ea946b 0x11546d64a439b62 0x151c5758a43001e 0x185447d82ce9487) (w 0x75c0ef85870b0a 0x292e5c381ad17d6 0xf44080858507f1 0x15a42018a4b1972)) (q (w 0x28f42028a351486 0x12040628b8711ae 0x2fac70b4a35894e 0x1ef24f3c18b13ce) (w 0xf4c1e284a9091a 0x2fc422a8a8d07f2 0x217462889010a8e 0x327441d84ff13ce))) (q (q (w 0x28d447f88d11baa 0x11a433e80c50d32 0x14c417782e90996 0x29e453f448d947a) (w 0x21746348901198a 0x23446ea89e71076 0x235c17782e911fe 0x12360628b87091a)) (q (w 0x6b40158c911981 0x13c43a481df1972 0x279e774886c8953 0x28d64bd85c112e5) (w 0xd442a08b311955 0x3b545758ac0947b 0xf4c4f38a35147a 0x12a476b82cf1482))))) (q (q (q (q (w 0xbbc26584690d32 0x2e1c246840511ae 0x3a7a246c4a7018a 0x14a41ad8d7d115e) (w 0x332251ec7e103be 0x290e2a08cab165e 0x292e51e83651da9 0x3532532c45d1301)) (q (w 0x185c6e68dc507c6 0x30446bd87490622 0x234c17288eb14f3 0x27da53ec48d170e) (w 0x26bc25780c701a2 0x20f427f84890f62 0x37141e283d31baa 0x23ac6bd86171b9a))) (q (q (w 0x15ac48a8a7d14f2 0x11a433e80c50d32 0x12362468b870996 0x33043a482e51989) (w 0x1ddc1df8beb07f6 0x40c16780831c1a 0x2e1c3f081a10ea6 0x12365658481091a)) (q (w 0x309253cc4cb150d 0x7a253ec7210342 0x7a631c85b50492 0x205e38a86cd102d) (w 0x68453e84d914b1 0x28866cd8a209547 0x25ba553c96f1ba5 0x172446643b98772)))) (q (q (q (w 0x2b6c47d4ac192e6 0x2b6e56e89809597 0x247c58a865b1c6d 0x9242da491f8d62) (w 0x926354866916fe 0x2e32222c4530889 0x1c545694aeb801e 0xf0439887ec95a7)) (q (w 0x11ac2f04731877e 0x1f4c08b82f7024e 0x17dc2fc89b7151e 0x2b2427a872d191e) (w 0x11ae35e869f14ea 0x178622d845310a9 0x25022fbcba70685 0x2c564a885f9818a))) (q (q (w 0x2422597cd7d05b1 0x2ef2598c907091a 0x3943f94b358d7a 0x2dc1594b4581b6) (w 0x275c673863896e3 0xe3c4f887910bba 0x2fe25c3c6790d7a 0x250a4d3c54f134e)) (q (w 0x23e25d3c0c50076 0x2e9c4a94bb18d66 0x2a4e54982ce977b 0xcac1678ed31a21) (w 0x3002195c8a11526 0x146c20f832b0506 0x1c6c1674283977a 0x13ec5dc42838506)))))) (q (q (q (q (q (w 0x35fc083884b0612 0xbdc3b6432b851a 0x26dc12384330456 0x11ac56489b91b26) (w 0x13d435e85390d3e 0x5c44b1884a88d7 0x285a549c96102d6 0x13d4549846b1846)) (q (w 0x1af433c832b1286 0x129c5d384cd12f6 0x1a7c1c182991252 0x258463e897d0a72) (w 0x233401d88bc8657 0x24a62a489c088d7 0x270614382e316dd 0x2a52549c515017d))) (q (q (w 0x142c2754927924e 0x28f451a410f821e 0xc244ff82c2974f 0x7140d682b3039e) (w 0xd341748851016e 0x39c560891511fe 0x21d4063848d12b6 0x40c0cb81a10316)) (q (w 0x2e9c47349ff816e 0x19f42648cb0974f 0x247a5dcc48d12ce 0x6b4059828d1cca) (w 0x379c762885111ce 0x1bcc0ef83110fa2 0x12344b384c9115a 0x16ec65846f38d62)))) (q (q (q (w 0x263c33e84c90de6 0x16ee51a848d12ce 0x19f42dd8e1f11fd 0xac22ddc48d12ce) (w 0x214443a8ca309ee 0x240c5ed8e8700ce 0xbac47388cd04f2 0x23fc51a8bb905ca)) (q (w 0x1a642648469115a 0x2e9a379c48d12ce 0x34bc43a491f9242 0x9e44888851123e) (w 0x24543798ac1115a 0x13242348cc70b76 0x12344b3898f0a72 0x21d448f8ca28b77))) (q (q (w 0x263c29c84c908d2 0x12342dd872712ce 0xe4c1f946f39582 0x335c223857f040a) (w 0x283c0bd87d3105a 0x361404988e517d2 0x268c1e980c70de6 0x19f426484691746)) (q (w 0x9e44c785390d32 0x16ec3938ac10e46 0x12344b3885109ee 0x2e5c0e28bfc8727) (w 0x5ec07c8875105a 0x239c049816b02e2 0x1f445ae88e51726 0xe4c3de89af141e))))) (q (q (q (q (w 0x14e4264846910a2 0x1c9c5608967131e 0x239a1c9c48d0b76 0x37c05e88ff05ca) (w 0x77c51a40bd915a 0x73c57e457f8406 0x23fc1aa864b059a 0x31c05e88750afe)) (q (w 0x1c8c13c853901f2 0x1c9c1c981951582 0x20343e187830b76 0x1a6433e86b916aa) (w 0x12344b384c9131e 0x77417288fe817b 0x2cc3e788e70406 0x1ae405e80b1014e))) (q (q (w 0x259c34c867d0992 0x1c9c560872304f2 0x2f61c9848d0b76 0x1f3c10181e11469) (w 0x31c72980f9014e 0xe4c0ca80bd1346 0x1c9c3918ac104f2 0x13244c785390b76)) (q (w 0x2f634c848d12ce 0x2204511822d0091 0xafc45687cf10e2 0x259c68789148727) (w 0x2b8c610457f891a 0xc4451a45bb8e92 0xc462dd81c30726 0x23fc18882131469)))) (q (q (q (w 0xc4605e88ad0afe 0x1c5c3008af71729 0x2f451a8cc704f2 0x21c205ecac10622) (w 0xc4647f8cbd01b2 0x18044b3871516b5 0x1fbc27c898f1c3e 0x28244c982850f22)) (q (w 0x240c6da83090672 0x31c34c88ad146a 0x3514188891505d2 0x21446638cd3017a) (w 0x18840ec433990ea 0xa3c63d82048727 0xce45cb81c51b9e 0x2f44a588ad0726))) (q (q (w 0x34da19cc0ff198e 0x36c3e743938e2e 0x141c4f6457f81ca 0xce457645bb88ea) (w 0x12744ad83cf19fe 0x2ec2888789029e 0xce40a643cf8d22 0x1a4467f8df50ff6)) (q (w 0x27b433980bb093a 0x1bce4b3814f12b6 0xce44ad8bd11469 0x2b0419c895b08e6) (w 0xf3c5f986f30a2a 0xce605d89670b76 0x1a4405d83111581 0xf342bf43119cf6))))))) (q (q (q (q (q (w 0x334c54b43cf9856 0x39ec17483cf12b6 0x15ac56081d9122a 0x3992188c3110672) (w 0xce614680b70152 0x2a43e783e10eed 0x252c05e895b016e 0x1cc0d143cf8622)) (q (w 0x76c1fb83a11c56 0x6b410282b307be 0x15fc4ff81c51ce6 0x40c07080e701ca) (w 0x256c45683cf01fe 0x1ce188894b017a 0x3a020d6c6591b39 0x5c45c943118cba))) (q (q (w 0x15fe0728100879f 0x2b02379c28d15e5 0x11ec631407380e6 0x77c1da47c381b6) (w 0x21fc36588d0876b 0x13ec5308a4d1c6a 0x52447388d909da 0xbcc74646cb899a)) (q (w 0x20b622e8ad28f9f 0x10ae11d842b0be1 0x3902438c5390bc9 0x5ac0b888390afe) (w 0x320c308806c90eb 0x2c9446c46118e2a 0x154446d8c6d091a 0x23742a685850a8e)))) (q (q (q (w 0x2f1c5bc824a9103 0x21fc30088170e12 0x27e2125ced70e2a 0x9841ca47098e2a) (w 0x22b60ce8100872b 0x2e32104c69f0411 0x4045918083007e 0x240e21f88fa91cb)) (q (w 0x26da488c4ff1a45 0x247e1a881770a7a 0x36b2452c3e11149 0x169c56449ff88ae) (w 0xe1e3518539070e 0x3252351c1c30401 0x29c3fa4a238a96 0x2b061798cb08feb))) (q (q (w 0x290c25086cb123d 0x234c254835111ba 0x216c47383b50d7a 0x39c06f88db0982) (w 0x21fc4748695018e 0x22cc2788c8b1166 0x1a8c54d44a99916 0x12a443f804903be)) (q (w 0x84c3518a0a8093 0x77c254887f0092 0x2dfc51c40499702 0x12446f4213843e) (w 0x12a60a488e68093 0x10c2024c0491dad 0x31da351c0ff1aa6 0x312a365c3650f42))))) (q (q (q (w 0x1ce23d0c27d08c2 0x23444598c990292 0x1ce646e84a10092 0xfee0c483fb11a9) (w 0x1e0c59689c90599 0xd54166c80f1016 0x31c1fd885b1366 0x2bf43518205039e)) (q (w 0x387c469827915ae 0x128402488d10d36 0x14e40a488e70cf2 0x1ce446e83d711b6) (w 0x7b41e68afe87f7 0x108457e82051cae 0xfec351c04904f2 0x236c18288d30e72))) (w 0x23740a488e707ae 0xfee660804911a2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2576175535806559587752570792615984),(1,1491011),(2,14832672917),(3,3456776133339973017135969551267913723860271108),(7,119860593524869),(8,8191286701821508419719),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(24,4685909879624235917343),(28,113260906135695),(29,16980287575),(33,8523355129390428037185),(35,11274756136),(36,12282396724),(37,815244451823886469),(40,118210789040294),(41,1013422626704695429),(45,2535588435190149223542019976560672),(46,3099179117818564100100),(47,67),(49,9445602259984048185489),(51,9445602263832808669343),(54,9445746397713320378420),(56,1139534415682830529),(57,16912916604),(58,127008023134391),(60,1108007568822427798),(64,2352999694038547350184795199275037),(65,1310867),(67,896314743211597958),(68,1153060607929073883),(69,9408965510005369061569),(70,1153045214564843713),(71,15101255887),(75,14093884496544365289527),(80,421969742839399216664848502565854433681414),(81,106389641527148872808505361),(94,138546787311701),(95,120960574529669),(98,16979255381),(101,14647106643980540108804),(103,7748474768760792842387),(105,4828255632155160073100154185134072239816556584),(106,139649050722388),(116,9371770235597569949822),(118,702640713217089569),(119,122060220391559),(120,1148557009375518910),(131,117110606307506),(132,9408979023553701355727),(133,12728730841903350251586),(134,9076883578784056729766),(135,75566165760667020611018909),(139,32945590051500394952376348),(140,1085473624411127972),(141,14362222678),(143,2393564521407059343750802237030431),(144,135802303979668),(145,995397782834733202),(148,1085498366040055973),(150,9335137974922383736992),(152,14227923028),(153,99515802632276),(154,122060220784775),(159,15503909060),(164,16980017204),(165,9371954918371362455710),(166,959375034069352613),(167,120960709206197),(168,15436775508),(169,1013430326977495199),(173,89070240841860),(174,6752314567678965612584),(178,1153045213960839328),(179,130857387614374),(180,14020088505352482988085),(191,4685869359321949069343),(193,7121258456904046469277),(198,106390084249003342296252433),(199,1013430876867125393),(201,1148541614467727558),(204,9445602263833278390417),(205,68008718973915880806916241),(210,108862725308550),(211,9408924972108614131874),(212,1040449725718257799),(213,990898033041580186),(214,138000857333908),(217,14295670947),(218,15503482966),(220,250083535267882063511752671273),(221,93091014645394101443641389),(223,10773348923201055662084),(228,94569275629700),(229,98967322140804),(230,98967590576260),(232,93695551342177711003418671),(234,963869837401972822),(236,1008923427472842921),(243,9408970008103478436002),(244,4990069521537040648312524694274216),(245,1035925232349929606),(246,1035927981531652230),(248,589388667972923711196955085386996326481961),(252,711654512695975969),(260,945889557857643573877366472783),(261,1098996520873787525),(262,1769972931565568044),(265,5172618633494152180603390147264674),(266,134705074331846),(267,9445872508950931792053),(268,6752310062980900307046),(269,14227767337),(270,1139543211977179296),(271,102266259734690),(272,87971601744007),(274,124809201172684),(275,93394205601230858849075253),(276,126035128795205474451865645),(279,105016045478050),(289,959380530956247174),(292,77078282337941328869294242),(293,9408924968812025380916),(298,927846537203146886),(303,96716463916146682937729041),(305,140202162692255),(307,314474552489441284032781615133),(309,131956831649820),(313,869296994543485073),(319,132506252263620),(320,340322912878049595222002457726033773895814),(321,1139537164662710374),(324,8302030245798761267240),(325,11437373172956122243091),(333,314474552673922235021151223861),(335,1071983717189468310),(336,563003285574164521),(339,93694961046367352297766943),(340,309512818362206001125912772628),(341,314474552821352054828417941533),(342,531472590490239029),(344,2393564521407059343750799619760150),(345,103366241058964),(350,130857387548838),(353,11437260579666835849238),(354,1144046804959764569),(357,6715317457704702353462),(358,7768455060460864901864688055533590),(359,1966310),(361,15099961385),(362,1153060608063275196),(363,104465886920854),(367,1107989974220185750),(374,8377207149920770869187810119311382),(380,1148552611329007782),(381,8302021238599640678559),(382,14228455508),(383,3434472668208656014158568672651578567322386438),(385,75564874335441879278264467),(386,563003285574262839),(389,72846082535908821832040607),(390,1108007568553975958),(392,116010624778388),(396,1040437629076996243),(398,15503483006),(399,69824894476341),(401,9445881489758484709533),(402,131956831944768),(403,851279847053607069),(405,4665508864314907167841860750860319),(411,117111143235765),(412,9076694401208408096917),(415,1139514621251829917),(416,16107880534),(417,96718751334932021088878623),(418,117110136438931),(420,1720444882952659003),(425,8376949639953824254176687850725431),(430,869299742987010207),(431,120960574726291),(435,14429986975),(436,9445881489758954471581),(437,5111761499046045117767994125312145),(438,860288145685758111),(440,1139543211977121997),(441,1148538315798208669),(442,9445881510650816422063),(443,140200014946463),(444,77380587593326032837787810),(445,65894242622850078675615876),(446,1153045214430617793),(447,1144037465621373086),(451,2576175535807002408701628265275424),(453,93391917921215851992055840),(456,1148556459619655887),(457,9408924972109620846768),(458,96718677764131257143500817),(459,77077544251979209758785698),(467,38388006895667805359087654),(473,14020097521897922011165),(474,127006546518185),(475,32040297760945562395926534),(476,140200551833772),(477,140200686117036),(478,887298196832829572),(479,896305396087570564),(480,950348591616016516),(481,124804368744580),(483,633897843965317323446612262942),(487,12986944728738130288669),(488,116561924366468),(490,17614360247762339142214889415664353284),(491,118211795648564),(499,16174932164),(500,1040449725516660871),(501,1035945575865442438),(503,990898033041670301),(509,1008923426599985204),(510,35062427847049946270531604),(512,923326993851793540),(514,15100993695),(515,932334193106534532),(517,132505782591621),(518,986377388634980484),(519,1376359),(520,8302016736099391078512),(521,1008926177124515936),(522,77078356160951919358484642),(523,1148524020133937302),(525,1076480171736342663),(527,1153060607929049303),(528,869293695471509556),(533,16913375373),(534,96716463925153882997776413),(535,277332120254920113029286051846),(536,7859123705255805616180),(539,9076870067985174896847),(546,72846562295392469364818062),(548,106390084249006641569603613),(552,15503843473),(562,1080987069697278096),(563,1148557008704381135),(565,756672912958324776),(566,314471831225602389870454898708),(567,12617996333166656675859),(568,139101174259764),(574,74357940935342691024519315),(575,6715317451105015078933),(577,8117526758669507674244),(582,15100207189),(584,1098998719897100436),(585,122060220833975),(586,1148557009375387855),(588,77077913330993465621053602),(590,120960574849172),(592,98962556788788),(593,1153045214430617760),(594,1130537661654278292),(596,12080611380),(597,12617996333166656798742),(600,1103494072113733764),(603,1884323),(607,122060220711062),(608,139102583685172),(610,123709488226454),(618,309521886338924824917369618461),(619,860288146155643045),(621,869293695471763588),(622,87966567792668),(627,1387141674270367764),(628,19608019637851744244579809760379093014),(631,122060220588179),(632,127005875314838),(636,124826276740054089982205983),(638,134702926586022),(641,7859128224801036189853),(642,240188176162233715679797108767),(657,1139543211977056432),(660,1040435979809628329),(661,623989487504961895271482228884),(663,631425893596731163034531668130),(665,119687567288493311217205314),(666,5192923329947888899567644306800796),(671,74356059173766546995822742),(685,9371657643955940237345),(690,1212449),(694,9335137974922383892649),(695,1139534413736353968),(697,9445872497403912167592),(699,1966183),(702,9408920465212465315952),(703,14429716615),(704,11806713414131508543543),(709,123709488226439),(710,1013430876330262687),(711,9224241334949502181530),(717,1884387),(725,1144019320927789214),(726,9408924951217087725728),(727,123709353599126),(728,77380144857966262831538351),(731,130857387475110),(733,123709756711093),(734,8781690632659889864870),(742,1153027620096893087),(745,1711506404651393084),(746,7305658338148367868039),(747,1080981018557595760),(748,88517128732700),(749,1108009218089869462),(752,1085491219885858916),(754,115457101809206639326847023),(755,13429734148748914294828),(759,126458199318614),(760,138554371571884),(762,38387564236863727164506116),(763,2576098772038406225591369034096662),(764,139102448812119),(765,15436791894),(766,77078356138407532808282274),(767,1148541614467752086),(773,1013423726283423879),(776,77077913344503164119023668),(777,314474553264218049226603929629),(778,1144045712428351662),(781,2576175539736601658792478325252116),(783,16174981325),(784,15101075604),(785,126458065649748),(786,73752334192277772777603220),(787,14362673238),(789,8892407130847169839230),(792,1139531666433941652),(800,1711436585126035516),(802,131955623100457),(805,1720444882952634419),(810,127243944051482240049889330),(826,8302030245798761365556),(827,53332152950837),(836,126458065100884),(849,596756620066346970062194548788),(858,314474552120375780576875241501),(859,5172633490890096238072543470485671),(863,37783470270965980770877486),(865,138003139313814),(866,121509793808580),(869,1148539965200146615),(871,1148541614467711169),(872,134154714497157),(874,106692315721923597861298232),(875,1711437685778645052),(877,628947897159989211547749826710),(878,1148544913740849359),(879,945889557857576023181557948438),(880,9334867748498441519252),(881,1108009217821393103),(885,1153060608667254972),(886,631425591586592153365460287678),(887,9335137974922786513058),(889,968374537346662550),(892,1720444884026638398),(893,124826276771579287373799446),(899,631425893670518139329705582754),(900,1148550411231936732),(901,17047404663),(903,118208238616711),(904,1153045214095073440),(916,77078356160951919358419106),(917,3099179116718851145732),(918,37782510954693660795731988),(919,1769950938648330244),(920,7932829615108083712054),(921,126035128795207673676472356),(922,14020088505352013185053),(923,1823994134176776196),(924,123157383282740),(925,4888575759802495228653007577161862),(926,14093884498193632993367),(927,170160791926406762045179126039182974386198),(928,1153027620096827559),(929,3547445),(930,1711437685778645084),(931,1108003720128544903),(932,127005875314852),(933,4259907880075743530455019578709165151586279486),(934,3219733),(935,3318037),(936,76473561187221734990135458),(937,16175079617),(938,3547421),(939,17047535735),(940,1153054010859307153),(941,139102516822221),(943,139103322169537),(944,139102651064525),(945,14228553845),(946,1153045214430625985),(947,1148557007093506231),(948,1783483730447679532),(949,9334921801041160978591),(950,33854018585804027250196524),(951,11437553318590417379350),(953,3416373),(954,9445868005352512290988),(955,14228701333),(956,7121298999746523037841),(957,2287643992259098345492),(959,3137847),(961,3547447),(963,3252537),(964,117111747141780),(965,1884201),(967,1148557008100139191),(970,77077544414110445611589794),(971,8781690619463803961513),(972,3547457),(973,77077322904563873509294228),(974,1108003720128938134),(975,7674633757517434577041),(976,8892199926227688104071),(977,1139534415614607388),(978,14942340130748496445506),(979,127008694296791),(980,1711498158918041660),(981,15436218384),(982,756685010740740136),(983,80273342496868),(985,122060220711091),(986,3449173),(987,9408947493956987871391),(989,7084252354570109820981),(991,67627884675128),(992,869298644079460514),(993,140202833797267),(995,954863736451006548),(996,864771401797632064),(997,74357129229031411410845828),(998,756669614490558504),(999,563003285574262825),(1002,3514721),(1003,1143994578694602878),(1004,9002997513400737833108),(1005,3416421),(1006,1153060607123431581),(1008,12953395363),(1009,1139528367697477686),(1010,1040435979809628319),(1011,1013426475196121116),(1012,100615448461398),(1013,963850593599782998),(1014,819735405523927094),(1015,623995531359238162279860240532),(1016,1035908187637710950),(1017,1008886589873487968),(1018,6641535013599545688116),(1019,6161955648646058254356),(1021,1098977826827509908),(1022,1040435979809554582),(1026,3137845),(1027,106389051208816667205836831),(1032,73751153519556521301123133),(1034,4612082381927599218717),(1035,1148550411634614491),(1039,123709487833223),(1046,140203907621023),(1049,11843381719552337100862),(1050,123709353918621),(1055,77075699505508196780597405),(1056,103670074928323276749135894),(1062,135252682399907),(1066,119860593524836),(1067,4685909879623765975069),(1072,4686035998006323879967),(1073,711649014467035166),(1080,115457101809206639528173615),(1082,7932910652957837762591),(1084,139103254085719),(1086,117110606307475),(1088,9408843879275626758196),(1089,73751596254952032952402068),(1090,8302034749398522790045),(1091,8117526748224013197460),(1092,17047027838),(1093,8523395679379461947524),(1094,954862087519248519),(1095,7859209291242790887558),(1097,66498779337645340180627590),(1099,118209648001171),(1101,7859128224800633421956),(1103,8892344070555909496992),(1105,1144031963700273247),(1106,7932996257091933094033),(1107,16107405340),(1108,869295345141883030),(1109,1148524020670759074),(1110,12953239697),(1111,869296994543542434),(1116,1013431426018992285),(1117,864791743903596608),(1123,633883637647874614081497596063),(1124,9445818456958505115808),(1131,163),(1136,8302039254097393516596),(1137,869298643609600157),(1138,131954751307933),(1142,12282232967),(1143,887309742778802308),(1149,9445868005352512553164),(1153,77380550699831290093994183),(1154,17047142519),(1160,21104030021513777127372941484821315613),(1164,1040435979809603750),(1165,14020097521898996146236),(1166,14362787959),(1167,314473646569853337156956200991),(1168,240188780625134525140777033757),(1169,531488533610160169),(1171,557140121105158535093331165341),(1172,9445746396066267529375),(1173,4686035992508094652447),(1174,77380144655277888233537695),(1175,1148541615004549255),(1177,9445881522747256512685),(1178,1148548762367180998),(1179,531478088048377909),(1180,1108009218089869447),(1181,11437512784544503603222),(1187,633902378027486230457500319903),(1195,106113543602311),(1201,99516541018262),(1207,1148522920622260386),(1211,633902378211994207992644591822),(1216,9408924972110761820336),(1217,968387732626989206),(1218,1139516821281816738),(1220,1139514621721690274),(1224,135254360244371),(1225,96716463916146683877253149),(1226,1148557007496159389),(1227,106389051208817216625811473),(1228,131956831862838),(1229,64877092315192),(1230,123159665344601),(1231,14093884498194169839678),(1232,8264857500384752599136),(1233,103367511432038939215175702),(1234,6383316631413488566420),(1235,9445746393866707402911),(1236,1720444882952806462),(1237,990909028292272296),(1238,1148536116574019782),(1239,3383639),(1240,3383607),(1241,14093884498192760234015),(1242,3416445),(1243,2576168112700238546999185020272672),(1244,2535603292888878138225496202870816),(1245,1108016365720461478),(1246,130857387319462),(1247,8855301951524280041616),(1248,287221736446443472858439221268),(1249,21103462059576420399820379248646160406),(1250,103670074928321627548999702),(1251,8302039248048467902494),(1253,38388006873161902185701407),(1254,76775866442592144233513108),(1255,123709488152735),(1256,9445881522748330311893),(1257,1148539965200285846),(1258,140202162667679),(1259,3383679),(1260,3137917),(1261,1139527816666603701),(1262,14429905044),(1263,83021986971678),(1264,119860593524849),(1265,1098995421160833157),(1266,117112082702469),(1267,15436333086),(1268,68727396302904),(1269,16174932166),(1270,120960574963893),(1271,118211728171140),(1272,2535603292888877994092713793224736),(1273,2271904730338006202848682145497134),(1274,106113677393950),(1275,82469815058462),(1276,1153054010859307228),(1277,2535593373953062369972965936988182),(1278,1148557007965921461),(1279,16174915717),(1280,2576168112700718175857000131002400),(1281,127008023158934),(1282,1148541614937571521),(1283,74357940782199410422628500),(1284,2393485283571957786742675004956694),(1286,64877092077621),(1287,3416405),(1288,9445602263833949544608),(1289,76473819441644813566705826),(1290,100617126535337),(1291,2393564522011669832017055712854048),(1292,1153054009516753069),(1293,68311392817365298125914152),(1294,9076811512392852299911),(1295,127008023134358),(1296,63477573697288735066686847914439532626),(1297,1013428127551504567),(1298,9335088447423123341340),(1299,93090424349583742737989661),(1300,240188780772708476631948460052),(1301,139102516822173),(1302,14093884498194169970750),(1303,77380661434362020106969276),(1304,9408663734191759048854),(1305,1108007568822427783),(1306,16913318012),(1307,14430109903),(1309,14130498728526183071776),(1310,1040437629077069993),(1311,15033229408),(1312,16175079622),(1313,38388006850642804671242262),(1314,118209647952019),(1315,106113676853276),(1316,2629943),(1317,7121303500598176718974),(1318,81919253839900),(1319,77380661429853471804883148),(1320,1148550411634393254),(1321,314474552120375780576875241489),(1322,120960574922900),(1323,9445818439364976648352),(1324,1153054010859290784),(1325,819737051435286580),(1326,1143996227424780340),(1327,1080945831702069300),(1328,14765695109),(1329,16175128783),(1330,1148550411634614448),(1331,9445818439365111021737),(1332,968383332164452484),(1333,132502896582820),(1334,9445872513898734330044),(1335,64877964755000),(1336,9445872513898734166197),(1337,633902376256369086659301900318),(1338,314474552895283167754157989920),(1339,1148522370866495638),(1340,47834460512309),(1341,104465886945415),(1342,132506252460225),(1343,15436529718),(1344,117111948624005),(1345,1153054011261837488),(1346,87421711728788),(1347,5906030645),(1348,1139527817807241364),(1349,756693250768879644),(1350,1679558),(1351,2576175539736011340464121482543136),(1352,9445872508950931939516),(1353,123709353599109),(1354,981902929958592674),(1355,63778184683576),(1356,117111746961555),(1358,1071983718196240553),(1359,64877092151349),(1360,77078097884006443927306402),(1361,1153054010859282625),(1362,1085473625552068770),(1363,77078097640790622163222690),(1364,1022421581635739802),(1365,3514709),(1366,810736450055700532),(1367,963858837386477632),(1368,132504104542372),(1369,88521222914112),(1370,88521222914078),(1371,1384611),(1372,1148557009375371469),(1373,9445881516150522241214),(1374,1148524020133961863),(1375,77380587606847829453791436),(1376,572020930256576553),(1377,53332152877109),(1378,14362140758),(1379,116010759012502),(1380,2576175540340953888138649257287712),(1381,9445868005352512553157),(1382,15503909011),(1383,9445872500154973159629),(1384,140198672515126),(1386,9371806280889343991966),(1387,127005405552775),(1388,1144045712428294318),(1389,77077913371531360832331938),(1390,9408924972108614082722),(1391,117653516066873),(1392,9224371956933029240979),(1394,99517614891177),(1395,106115020202153),(1396,963869836059918422),(1397,8855419053362740609158),(1399,127008023150724),(1400,12953493661),(1402,9408979022450967986333),(1404,9445881518350417797303),(1405,12618009847264073793558),(1406,132504104542374),(1408,1153060605781213341),(1409,2393485284176568275008929151631392),(1410,3121461),(1411,11400650854583918886972),(1412,77380144655275139454468253),(1413,127005875388551),(1414,117111746961556),(1415,127008022765702),(1416,1108016365720846471),(1417,2576175541550174941234547688718396),(1418,139102583947364),(1419,21104030021515892747557267085877198886),(1420,73752334255292427660927028),(1421,1148524020133838998),(1422,869298093920936096),(1423,314456417236916848212670988320),(1424,2576175539735826751411898984890400),(1425,10738704517),(1426,14295892173),(1427,139102651064477),(1428,2535603292888287675761057946026020),(1429,309521885637763895933809229853),(1430,3449175),(1431,74356059173768746019111074),(1432,1013427578131185728),(1433,9445881522749001547998),(1434,14020097521898996146268),(1435,77378373745324965554774164),(1436,135802303979653),(1437,1108003718115508390),(1438,309521885637935051963451965500),(1439,2535603292888472287334577115463712),(1440,93091568025198314727579684),(1441,309521886338924840862033125405),(1442,1008924524165496928),(1443,93696104730989123407880230),(1444,93696104744503220824875046),(1445,135803981701288),(1446,123709353894021),(1447,711647912471830561),(1448,14295498885),(1449,314474552489432276835339001887),(1450,3514711),(1451,8892267485169968095374),(1452,117110941851817),(1455,14020097521899197399100),(1456,314474552489270129104798400543),(1457,77380624486822979638263982),(1458,15975452360722967076886),(1459,126035128817741066922393660),(1460,103366625961301253502320695),(1461,1008923424519667808),(1462,92364815900712),(1463,2352920464969264934159934936055828),(1464,103366241058949),(1465,77380144857956366622785709),(1466,841837009926003066741935742996),(1467,2535603292888472296343975930331168),(1468,1153054011731607725),(1469,314466089824209518745889587232),(1470,9371513496330056687701),(1473,7121289985950399873183),(1474,1098981675453816996),(1475,328066765209693651387346689078954278977568),(1476,37782178872750892799901725),(1477,9445877012551230136485),(1478,131951194325124),(1479,8302025743298779676831),(1480,120960574595205),(1481,12986944728738130296861),(1482,77078319244940276244283564),(1484,1108005919286091926),(1485,9408947493956786569375),(1486,309504657153562302308401053728),(1487,2495028554745759047140019833929750),(1488,1139528367697362984),(1489,12618144956902162473030),(1490,129359674799147903906914324),(1492,8264852992934283845665),(1493,1148550411634622662),(1494,1153061708514320560),(1495,8523260544995784310824),(1496,1112515566226948150),(1497,93696104744499372399837215),(1498,2352920464969264934159934936088608),(1499,14430150803),(1501,633901773564549397697394901044),(1502,139103657705574),(1503,1098996520874180756),(1504,14093884498192089227295),(1505,1153054011731583152),(1506,9408924972110560551080),(1508,69827377692728),(1509,1153054010859290781),(1510,102763306749625409193877524),(1511,531480287273033783),(1512,1040455223410835663),(1513,1108009218089869510),(1514,118210789040275),(1516,12617996332616766644255),(1518,1966243),(1519,12885745728),(1520,1098981675722252456),(1522,633902075796053849198806286529),(1523,959359089606967336),(1524,2352999702804366491168061698342932),(1525,12148015237),(1526,14093884498192089145375),(1527,139104395993245),(1530,995412629462950021),(1531,1153060607928934560),(1533,14429905059),(1535,9445746396066401747101),(1537,116556152111160),(1538,1139543211977121952),(1539,9372081014208897974367),(1540,139100368961693),(1541,15200409884801337065520),(1543,1013427027972497541),(1544,15436611648),(1545,631422266007399389527205552290),(1546,1040435979809603759),(1547,1080983771162443888),(1548,4686035992510107934751),(1549,1148524020133937318),(1550,11275640973),(1551,1157565304919687264),(1553,1035945576267300947),(1554,1153054010859307168),(1555,636364051456599911014700671121),(1556,124806717800596),(1557,118211795779765),(1558,77380661420849018577494191),(1559,77380661164108104280064160),(1560,12986944728738600509472),(1561,1153054011731746992),(1562,1067447680156934276),(1563,314474553190408551085203972127),(1564,8302021239699487768724),(1565,1013430327111630998),(1566,1148541614467629206),(1567,9371963921168879042662),(1568,12215189558),(1569,12214280233),(1570,1966121),(1571,10738720903),(1572,8855256897381701705751),(1574,9371810785588952809630),(1575,42540468498609103542788855944636022918),(1576,314474553190408551085539557407),(1577,114852565098911130903347229),(1578,140202431144134),(1579,1107986125795221654),(1580,12885426217),(1581,1040435979809628310),(1582,11275583518),(1583,15503851655),(1584,132506655137927),(1586,963870386419851397),(1589,105565330546729),(1590,981897982156111924),(1591,141302345474196),(1592,314474552120375782775898505247),(1593,15101239501),(1594,14020520895449146540148),(1595,122060220809399),(1597,1085469776657326242),(1598,1148524020133961878),(1599,98963361931316),(1600,53332153114680),(1601,9445818456958840709280),(1603,1376419),(1606,981897982156013608),(1607,106390084249006641502658592),(1608,16175079620),(1609,100067638255673),(1611,10671497351),(1614,9297978754048064987190),(1615,88521222651934),(1617,9297978755151536250903),(1619,12885827648),(1620,122060220711071),(1622,1720444884831944766),(1623,531488533610242089),(1624,69826773712952),(1625,9445881516151260635312),(1626,239480563460393099428661136892216743034526909128130566),(1627,1144014365272825887),(1628,100616186814596),(1629,135802303979684),(1632,16107601972),(1633,17047617662),(1634,16107618358),(1635,16913399932),(1636,1540282755446382614),(1637,16107864148),(1638,9335047913926496157736),(1639,810733703222796349),(1640,1108003719927357575),(1641,2064501),(1642,9445818456959444811983),(1643,106390158035981836896362576),(1645,53332152868917),(1646,132506654990502),(1648,14429716639),(1649,15101255839),(1652,1098981675319574661),(1654,1148522919883980959),(1655,240188176162233725025578639389),(1656,131957301944485),(1657,6198808639032118452264),(1658,9445881522749001294014),(1659,123709958094993),(1660,132506655137999),(1661,2576175540340474259280834415018016),(1662,968380035039142047),(1663,15100780692),(1664,9445881522747390746814),(1665,21103847432788343848839105142306635796),(1666,139102516387987),(1667,1148557007630377119),(1668,97318054699140),(1670,1139527817807437981),(1672,1884328),(1673,140202162667727),(1677,7674638256169058181253),(1678,1085491216597000332),(1679,14430085255),(1680,9408965508355497582782),(1681,2576175539735826751410799204818976),(1682,9408979022453853921468),(1683,262474118076930293647676858374),(1684,127008492937426),(1685,1098981675453816980),(1688,77077913330981370322133154),(1689,869298644079050780),(1690,1139516820879220884),(1692,9445881522748330090677),(1693,1139516820879220900),(1694,9408979020804250853545),(1697,1108018014988288207),(1698,134702322122836),(1699,1085498367919128721),(1700,130857387704535),(1701,1148550411634622679),(1702,108312969494662),(1703,9335137999110632939652),(1705,14295416965),(1706,968378385771700374),(1708,9371815281487770419216),(1710,623995532539951397781544075412),(1717,1085494518957400239),(1719,14362001449),(1720,981902380337037398),(1721,61964717119179488180207756),(1722,9408947493957323702462),(1723,6715263423305535332406),(1724,118211594346631),(1725,16107700288),(1726,869299743725289634),(1729,8892402622299001897102),(1730,106113543618708),(1731,127008492937429),(1732,314465182133594509959883964448),(1733,15503909072),(1734,1108012517094137991),(1737,2576175539736011340464119670374431),(1738,77380661402830224773333190),(1739,1108018014988132518),(1743,48382874148917),(1744,1098999269653364869),(1745,9297978721614351212598),(1747,2393485284176568275008928950255638),(1748,9335065917328211648672),(1749,118211795656837),(1751,127008492937366),(1752,14228701316),(1753,74357461319984127709347974),(1757,122060220588167),(1758,74356059200793093166407842),(1761,139102516584605),(1764,1144046262788169902),(1765,9002898420463094104198),(1768,9408924974859943542960),(1771,63778587344952),(1772,123705729663124),(1773,14020088513050138124341),(1774,123707340349588),(1777,126458870366249),(1778,2535588431865492539137347690135584),(1781,12986944728738130567197),(1782,1153045214564835488),(1783,140752589545631),(1785,1035950524204638342),(1786,117110136520868),(1787,16107503656),(1788,2576175539736011340464119670366237),(1790,2393564521407059343750801901477910),(1791,2393564522011669832017055712542742),(1795,14429905056),(1796,531488534214385720),(1797,135252212474006),(1799,126458870956128),(1800,38388006895680449608409117),(1801,563014831117606968),(1802,9335178530960543547549),(1803,87421308928054),(1805,68725382774839),(1806,531478088048451637),(1807,522470888927928375),(1808,64877696294968),(1810,1153061706366836926),(1812,680117219871195166),(1813,815247201072857245),(1814,63777580523575),(1815,93697322468302865973043250),(1818,68725382848567),(1819,9002826355171669549204),(1820,55531243241527),(1821,140203236540623),(1822,1153045214430625949),(1823,1013431426018943123),(1825,15503851727),(1826,9445881521099398504670),(1827,96717644530288698296041501),(1828,963878634367729797),(1829,8265145769249046364316),(1833,87971467542661),(1834,1108003719927685270),(1835,126458200096902),(1836,1085491217066762382),(1837,1144001726661034110),(1838,1098995421161300116),(1839,2535595865248236584062326535585824),(1841,14093884498192558989367),(1842,74356280534697629862477956),(1843,968387732627292295),(1844,1108007568553951367),(1845,131957301747884),(1848,1035927981732978822),(1850,140753663434912),(1851,1139534415213011125),(1852,93091900089111838659616788),(1854,12953313415),(1858,1153054011597365424),(1862,68725987008568),(1868,93090424349583742872231965),(1869,123709689569413),(1870,1004404982089474194),(1874,1153045212618539184),(1876,14295498909),(1880,959367338091946117),(1881,15033172009),(1882,15033761888),(1883,11274756149),(1884,756669616369631272),(1885,9408979020804250935458),(1886,1966248),(1888,1040437629278322857),(1889,139653413142654),(1891,10604126238),(1893,16107962464),(1895,17046683689),(1896,12080971828),(1898,17047535742),(1899,15436513332),(1900,15436873824),(1904,1008928926440464542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec43a28c7f0911 0x13d433c84a10ff2 0x239c1fd88d908d2 0x32c2459c8dd0292) (w 0x11a429c88b306a6 0x19e4250804911a2 0x23741fd88d90d7a 0x26da1a9c14911ce)) (q (w 0x216c1aa853d10ea 0x1a6c17488d306ce 0x1af4250804911a2 0x23741fd88d909ea) (w 0xd4c46d814911ce 0x52447386791962 0xc8a1a9c8dd0942 0x65426e43238e2e))) (q (q (w 0x124468830511a6 0x237427a84fb1072 0xfee25384c111ce 0x19e40248e1f11a1) (w 0x237425384c111ce 0x234c38b8a7289bb 0xd4c474873909ba 0x32cc35144dd8c2e)) (q (w 0x11a44dc88d90bba 0x20e415881710c9e 0x21fc13c87170646 0x23a439c84a10d36) (w 0x1304473867906a6 0x234406883fb094e 0x237426e853b0092 0x234c64985048647)))) (q (q (q (w 0x12446884dd0646 0x33041fd88dd0942 0x81456e8cc08647 0x234c2108ed7161e) (w 0x5244738e1b05d2 0x128402488d110fe 0xd4c474873911ba 0x30d20a4c32311b6)) (q (w 0x18440a4423b8476 0x236c2a6806c8647 0x1c5419188d9091a 0x2204125406d8292) (w 0x1b60a4856b00da 0x1d8c2548ccf1221 0x324c46883d711b2 0x234c03688e90092))) (q (q (w 0x5240cb883902d6 0x239c66785f68497 0x236c26080d10a82 0x62c0cb885b0496) (w 0x324c0a488d102d6 0x234c03688e90092 0x14c422e85928497 0x13b43c889d7133e)) (q (w 0x52434d8d23071e 0x124468834f1926 0x333c33c806d11d2 0x13c21880fa8647) (w 0xbec2c98c6d02c2 0x19403081490cea 0x8ec56c8638809f 0x38407d80211b16))))) (q (q (q (q (w 0x236424688db139e 0x9ec3cf8b57009e 0x216c40c84631a3a 0x524191816f02f2) (w 0x2eea010c83900da 0x13e0a484c10e36 0x142c47089271481 0x840a4887f0a32)) (q (w 0x1fd2032c04f11ce 0x12ec1f080fb1ca6 0x19422e8a410b26 0x13c47380210292) (w 0x1e0c32982a680cb 0x398c420880f0966 0xf4c29889c7018e 0x29044428b0d01f2))) (q (q (w 0x324c468869b08ba 0x236403688e90092 0x19446d848d149a 0x239c01081250292) (w 0x3b44469824b009e 0x1263908e748043 0x15ac0108383155a 0x2212010ccc10292)) (q (w 0x25da027c555030a 0x228c1e740658812 0x2a43f5406d90ce 0x57c030804d01f6) (w 0xe741ae807b00fa 0x1f02026c89500c6 0x9f41a04061984e 0x18c22380610752)))) (q (q (q (w 0x219c0268867112a 0x5ec0b884471046 0x15e42ba890902d6 0x13dc26787d51bd6) (w 0x2a92026c94f108a 0x15bc6d4806197c2 0x18e0d0868f0662 0x9e4198868f00c1)) (q (w 0x2bf4127888280c3 0x1a1c2678d030126 0x76449e895109ee 0x6244ae88a30c4e) (w 0x21141a385fd02d6 0x253c58083ab0762 0xcc438e806300c2 0x33ea031c8950d1e))) (q (q (w 0x22aa0a4c95d1146 0x133c0ea814915ca 0x5ac1a38279112a 0x1cc1c18aaf09f6) (w 0x24f40ca884500c6 0x295c03381a103b2 0x1ea20b0c89514ce 0x14c402686371002)) (q (w 0x364c4ae8c130c12 0x76427d893d133a 0x684557839910ce 0x9e41c1816b0312) (w 0x19e419788450612 0x1cc0b088950f82 0x9e43ba404d80c6 0x1341d78257065a)))))) (q (q (q (q (q (w 0x18c44a81610f82 0x3b042f7404d84f2 0x1e1417a41618642 0xc3c1238355041a) (w 0x1b545bb89b70456 0x1b40b88a751592 0x1af433c870b12aa 0x228c43384f512ba)) (q (w 0x111c39d882280db 0x196c5a981751a86 0xd1c71b88f30292 0x2c744a982d1007a) (w 0x170409080f90752 0x1b442280b3032a 0x2b9c0b08b8310ce 0xe0c14c889515fa))) (q (q (w 0x25744ce827903de 0x24f427a87170e16 0x253c031807303b2 0x1364a8804d0e42) (w 0x18ea031c7bf136d 0x1b62f486eb045e 0x139a0a4c5ad0041 0x28120b0c09f0636)) (q (w 0x1f0401041858a8e 0x8ee22e8ada83ab 0x35c42c2858300d9 0x205c30084671c8a) (w 0x1b6363889501e2 0xa1c189838b0549 0x145c6b8424b813e 0xcc4010430f8a12)))) (q (q (q (w 0x151c2a88d708647 0x24e450e801486a7 0x210c27a8d328717 0xf3e27b894a873b) (w 0x2b3a1cec39d09f6 0x199450343d78e36 0x33439543fb8cba 0x2dbc6d3801d0192)) (q (w 0xd341438421973a 0x121c11481be8863 0x2ecc35c875d03e6 0x26406689b10e6e) (w 0x369c00e87910f26 0x1a6c5ce838f16de 0xd34143867905d2 0x26c412d8c0a8133))) (q (q (w 0x36c3d782c71a36 0x3f422f870f018e 0x117e14382e90d36 0x96c0fa819b1185) (w 0x209c5d9838d039e 0x26c43c9884912be 0x1dcc0b7817702e6 0x1a6c2738b6f0ee2)) (q (w 0xa1c14c867905d2 0x264218419b869a 0x7d633c82e90d36 0x8a2218c16b01f9) (w 0x7cc4af82ff09f6 0x1dcc4ba8bb30bfe 0x1e4c4a082ab1362 0xe3c04c81f50f22))))) (q (q (q (q (w 0x3444a88431173a 0x25b406380c9019a 0x19e4174869b124a 0x66c049834d050e) (w 0x123403f80a48133 0xf422f895101ea 0x1d7407d81ff0e9e 0x7dc11188c3037e)) (q (w 0xe340db801d04b6 0x1e444af88271682 0x5dc0b988490ee6 0x28243be89b102d6) (w 0x24c04c82c71b4e 0xafc0a3834d0336 0xa1c33c82e90d36 0x3745498e288133))) (q (q (w 0x3f4246894110d6 0x3362468941016a 0x1eba07ac0e101f9 0x3d405880a7103e) (w 0x26443580cd12a2 0x2d47048940819b 0xec2fc419b8d36 0x257c0cd80fc837f)) (q (w 0xba433c8181019a 0xc5404c886b01c2 0x25042678b88819b 0x5f4691897504c6) (w 0xa1c174867909f6 0x212418a809910d6 0x20b44ba419b819a 0x200c1ef8b5f059e)))) (q (q (q (w 0x19e40b084ff0e86 0x21ac4e780cd1092 0x66c4af83150132 0x2e440f83be819b) (w 0x25046ec89cf0156 0x3840cd895f019a 0xc5404c886b113a 0x15242a988548133)) (q (w 0x66e34c8950819b 0x7ce16784f11d79 0xfa20fac3e91719 0xa346fa41f781ca) (w 0x88e06b8b8c83ff 0x2f44a54229988e 0x1841d842ff92b6 0x21c408b44318662))) (q (q (w 0x15f46f68c16822f 0x1962ab806488bf 0x2c4a231c4f50915 0x93c0f644878d7a) (w 0x122e29c872c849f 0xe7454786431bfd 0x129c17f8309065e 0x1524087439d8a72)) (q (w 0xec0628948821f 0x155c5708a688943 0xb9474644a98d9a 0x13762eb81028983) (w 0x280c16744f181ca 0xf3409f82ce8a0b 0x141406d80e5171a 0xb9434d8e12827f))))))) (q (q (q (q (q (q (w 0x4fc74689588adf 0x262c172856f1292 0x15be34d8936827f 0x82c5c6457985ca) (w 0x82e07280db0bae 0x252434685058a0a 0x15e625089590af2 0x160e355855700f1)) (q (w 0x305a09fc579027d 0x1aac60f845500ca 0x2c1a2bcc9650d9e 0x252442781610636) (w 0x19fc27685070a16 0xc6c27f8b068b0b 0x3e20b0c67f02c2 0x5844a485d709e2))) (q (q (w 0x239442744f18d7a 0x262c2bc898d09e2 0x1d7c1ef83d907c2 0x305a2bcc9650342) (w 0x2c342c683ed05f6 0x17e605a8515106a 0x12742eb83e3059d 0xbee2c282fb07da)) (q (w 0x2f7430582430205 0x305a121c1a10bf2 0x21cc17d824318e6 0x6844c686bd1256) (w 0x12844c5848d1292 0x117c2838a048487 0x90c60f81650afa 0x15e44ac848d1292)))) (q (q (q (w 0x175a121c9650342 0xbee5ee88871cfa 0x30ec105c2150415 0xbec439892b12b2) (w 0x26340d080711316 0x262a038c507030a 0x256425082fb9256 0x1c42a4854510e6)) (q (w 0x1c62838185131a 0x13c45c68b23109d 0x262c07280db131a 0x25643af8c3b18aa) (w 0x6840388949091a 0x3c22683f680e3 0x39406d8b8d00a6 0x11541fb4053939e))) (q (q (w 0x213c02984c5182e 0x262c4c686bd02c2 0x1b3c22a845e80a7 0x25643af8053183e) (w 0x90c03881a1091a 0x59422f405392ca 0xbea0c2c965183e 0x128c4ac88730a26)) (q (w 0x137217dc7111bde 0x16342a985150022 0x82c26240118342 0x21cc49589590a96) (w 0xbec38f898b0022 0xf241f840118342 0x26340088c1708aa 0x1c40298949030a))))) (q (q (q (q (w 0x4fc4b281a10486 0x14e2888a548023 0x2fac44b857f1719 0x123452f810280e3) (w 0x840d0807112b2 0x6166c382ce827f 0x2f6209fc011027d 0x3a344b2420b8a76)) (q (w 0x2564250898b027e 0x36144ab82228487 0xeec3bc882a85f7 0x37fc4c6816b02ea) (w 0x21cc624853b1832 0x13d4266869b057e 0xfb623484a11316 0xbee15981c505f5))) (q (q (w 0x14cc1db80cb095d 0x1f4c095818d008a 0x14dc0178755135e 0x2e343dc87b1141e) (w 0x2dc5ba8be907fa 0x41408a82fb0126 0x20ac0f3817b060e 0xd741b5884f0e46)) (q (w 0xa3c1f6818300ce 0xb3c76085c10642 0xbac4658ae712e2 0x24c44bf8bdd0486) (w 0x133400880210d36 0x4fc4b284f50cf2 0x256423484a11316 0x1161758e8c805f)))) (q (q (q (w 0x2d6446584a11316 0x844ac802f1292 0xbe09f89650022 0x84017818900e1) (w 0x372c5df40678022 0x10946b941058d22 0xacc0158dcb0962 0x1c60388020822b)) (q (w 0xb3a095c02f0022 0x8140e2813f95de 0x44010802f16b2 0x2a406d80fe8307) (w 0x3dc2728078831b 0xc1c0978085023a 0xacc65d82b50cb2 0x2d6409f412f851e))) (q (q (w 0xe84457812f038a 0x845ee81830736 0x4ac033802f0022 0x27f467882b28023) (w 0x232a017c3311a4a 0xb3a008c011188a 0x19245064067947a 0xb3a095c4cf1242)) (q (w 0x4447e8ebd076a 0x19e0338ebc8023 0x12844c5412f8042 0x90e02083f08307) (w 0xad61e6845507f1 0xc1e07980eb1719 0x28621b5cd8b1a21 0x1a5c4a943b784ea)))))) (q (q (q (q (q (w 0x13642cc43ed8d32 0x12344a643fd8b2e 0x1234421445f92ba 0xa3444d44a1908a) (w 0x12c63a98010895f 0x3ac5ea85db1529 0x12344a144dd8d66 0x11a415844f192a6)) (q (w 0x152629e899e8a67 0x822bcc4fb1bf1 0xcc42b945858ada 0xf022c6c71d0ada) (w 0x1a4424f835f1722 0x17e609980fe8baf 0x36ec121837f07a1 0x1acc07382dd0bf2))) (q (q (w 0x71c5b84243851a 0xf8422786da8bfb 0x1acc07385f90486 0x5ac4b181f88487) (w 0x13bc6dd87ca8bf3 0x13d42fc89b70a62 0x41c2fe8243099e 0xb7c29f87c1068e)) (q (w 0x33f45fd88ad18ae 0x1bc414686b301ce 0xcaa121c6bd0d2a 0xbd41ac8d6f0b8a) (w 0x8345e487870f1a 0x91c1158c5b0ed2 0x2ddc1a382f70ba2 0xe0c4db8a011372)))) (q (q (q (w 0x19e434a8021057e 0x354c257420d8d7a 0x13344ce804d0176 0x8360108243041a) (w 0x13d427d8a4d01fd 0x228c45685f9041a 0x83637880210486 0x31742e481711091)) (q (w 0x1f044548d1085eb 0x841b182d70362 0x9d413c81c88657 0xcac1d48cbb1672) (w 0x44010836305be 0x8341b181890fca 0x83625880210022 0x2adc10281c51971))) (q (q (w 0x13d4299432b84f2 0x1fa43e388630036 0x36407180df018e 0x37fc23482fc86b3) (w 0x13d427d8842895f 0x14cc25786268a67 0x1a541468107133a 0x26aa257c6f11146)) (q (w 0x1334547839d09da 0xe7618486790d2a 0x5ac0ca84af0c4e 0x174606f80c70486) (w 0x11a2fccbeb0fd5 0x13341ce89e905ea 0x31c34a832f0bf2 0xbd606f80d901c6))))) (q (q (q (q (w 0x12bc1d4827d03f1 0x345b881c71afa 0x37c063869506b2 0x71e1468107133a) (w 0x1d1436c8117133d 0x1ef45aa89b5101a 0x1af433c869515f6 0x115c1f983d30c4e)) (q (w 0x307409e84df0a4a 0xfbc08a82b309da 0x41c0e381250166 0x228c19585d105ea) (w 0x83406380df01c6 0x441c180730486 0x1bc4010828d0962 0x3ad451e8ed8822b))) (q (q (w 0x45601084b1022a 0xeac5338add03d5 0x36f41ba8e0e822f 0x2af460d81170f82) (w 0x25a43568365183e 0x2dda0e3c28d1132 0x19e46ae899d0a66 0x5ac03980f701ce)) (q (w 0x14c433586bb09c6 0x34c463e8c4f15f2 0xc2414687170b5a 0x75c1968d7d065e) (w 0x6c43e0825303c6 0x35f460a81d71d86 0x71c14681b10f82 0x71408c41b1865a)))) (q (q (q (w 0xa3460d80e91d86 0xac40b88de481d3 0x257407488a310ee 0xb5c34986b3018e) (w 0x2cbc33c84fb182a 0xb1442987c11afa 0x6c460d88b1131e 0xa34184832f065a)) (q (w 0x292c44440e9838e 0x3b5429488888233 0x213408b41198232 0xd9438b8abd1836) (w 0x45407481190d5a 0x8414684b10022 0x28644ed853481d3 0x33a409b81c90bd6))) (q (q (w 0x34d421880610b1a 0x1a3c2b683311a76 0xa3407484710e3a 0x3a625880110042) (w 0x113c2b384931ae1 0x2a9450c83630c7e 0xec37386c906b6 0x45638e8d7d0bd6)) (q (w 0x8f40e5840b0c7d 0x45429a812d0272 0x2a9450c86e70d92 0x35f42f586eb06b6) (w 0x267450641158e3a 0x2c047258c77022f 0x35f450c84b10e3a 0x4438e835b154a)))))))) (q (q (q (q (q (q (q (w 0x131a08cc0e91d6e 0xf7c168862b09b2 0x1d5c3858c3f1a92 0x1a3408c86950d2e) (w 0x45432b865b0cba 0x286407482990962 0x17ac375835b154a 0x456008871d1afa)) (q (w 0x17ac08a83b516c5 0x4438e8d7d154a 0x321a08ac36106b6 0x261408a41198fc2) (w 0x344208ac3610232 0x4438e811514ce 0x4e643c894e826f 0x137c3858a61022d))) (q (q (w 0x163c08e80e71972 0x9d455283190ffa 0x173409681950756 0x45e38e8a671d6e) (w 0xedc64685c910a9 0x19a43648a131a86 0x12c409b86b1022e 0x1c7408a8a6701d2)) (q (w 0x118403541178022 0x18f41708155006e 0x794541867104b2 0x4b43588d6b0c0a) (w 0x2614688826d0e3a 0x4b60df895080d7 0x4408b811500d5 0x45c4c2826d142a)))) (q (q (q (w 0x206a035c1190022 0xc1c0fa411582e6 0x268c01a85f4822f 0x14e434f8ba30e7a) (w 0x1a0c30d41198992 0x48e091813c826f 0x55628c850b001d 0x23220d8cb0516bd)) (q (w 0x2d0c41d41c788ba 0x11a426484628397 0x78e06280bd0d06 0xfda0f2c2390be1) (w 0x7ae1fa85b70836 0x11bc244801f0231 0x1ffc4d789d70f6a 0x90406941198ff2))) (q (q (w 0x13d4341811883eb 0x14e4264813708d2 0x4de4da81688233 0x1e0c3b780330141) (w 0xe9c0188b5f1006 0xb8c34586a1069e 0x3945c640a1862a 0x31401d8864841b)) (q (w 0xa1c17381f08473 0x9740dc85e683e3 0x1e944f987df040e 0x1bd42698419086a) (w 0x2d7c2e98ddb1cc6 0x1af40f88803101e 0xa1c15f80030d42 0x222a001c685062a))))) (q (q (q (q (w 0x41401041b9841a 0x6e406d888a820b 0x81e07089828373 0x14f41aa8171136d) (w 0x46459a423d8d42 0x11d43ec424189ea 0x1b4c1a780028487 0x55471f83be8007)) (q (w 0x94e74d83f682ab 0x233212cc00f06f5 0xf40f5425d99e6 0x7ae12e88b6807b) (w 0x97648483171089 0x9b600c801515d5 0x9d648380c51211 0x96204bc77f012d))) (q (q (w 0x2141de4259802a 0x21624d8da109d6 0x25e35e80970edd 0x66213ec45504d9) (w 0xd344fd419984ee 0xb861a789fa8563 0xb9e143834f16dd 0x1a744d789d71441)) (q (w 0x132427a848885eb 0xf3472b430788d2 0xcae29080be8633 0x14343468281093d) (w 0x133c65842818d92 0xd666668a6c8663 0x3232197c32f0041 0x100c55f435b8aae)))) (q (q (q (w 0x10fc59943618a1a 0xd8e355855d135a 0x24cc24d84151cd5 0xd8c666835913a2) (w 0x1a3445f86ab08e6 0x21ec38986c70076 0xdd61ef8d1086c7 0x3943d6841d14c1)) (q (w 0xdd43ce899107e2 0x1aac2ab8c8d0792 0x361c6884375919e 0x11cc689837506f7) (w 0x3a3445f4375919e 0xd8c4668375073b 0x32021b1c8cf008e 0x3846c24375808e))) (q (q (w 0x133c0238e1a876b 0x392c2978df6876f 0x34e44fe868f084e 0xfbe389856b10f6) (w 0x23341f7856f0041 0x22f41ba88bf076e 0x494467804706c6 0x133c34d87cc86c7)) (q (w 0x3ae21bac995117a 0x22f21dbc8cd0cf2 0x1a6c1db84cf06f6 0x2c321dbc83706ea) (w 0x133c45e83ef816a 0x1a6c02386b90807 0x32341ba88cd0cf2 0x20dc1db855d0aae)))))) (q (q (q (q (q (w 0x29821dbc8cf06c6 0x11cc689841997ea 0x23341db839c8837 0x11c1b1883706ea) (w 0xec5d04363919e 0x2e821bacd07117e 0x1bac1ac85e906b6 0x1b1c389887b082a)) (q (w 0x1ab43b3878f1d7a 0x11c746435989da 0xd6e45a8359119a 0x2f5454c85831529) (w 0x35e405f87ad01d6 0xd6c45f80bf88e6 0x13ec27a8837117a 0x21ec2768359119a))) (q (q (w 0x21ec05f40eb916a 0x3a430b8066817f 0x39c72940678042 0x5721acc8b5032a) (w 0x65407384170afe 0x820aec8b506b2 0x109c45e8d390256 0x216438980470a3a)) (q (w 0x1d8445e435986ea 0xd644fe80210256 0x14c42ab8859191a 0x11c3b3878f06ea) (w 0x33445f3878886b3 0x1ab40738b1b082e 0x1b54461435b88e6 0xd6c45e84cf1726)))) (q (q (q (w 0xd6446680470a62 0x1b2a1acc8370d96 0xd640b888590ac2 0x15746464359906e) (w 0x5741ac86cb0aae 0x11aa075c0eb116a 0x11c35c8e8d0cfa 0x22fc0aec699099a)) (q (w 0x233c1b180eb06b3 0xd6e30b8ebc81d7 0x232c43d823b1a21 0x3ac46088cf06b6) (w 0x1d4c1ac88c081d7 0x81a11dc44f146e 0x3943d6420787b2 0xd8e6888a03159a))) (q (q (w 0xdea1bac8bd14c2 0x8ec37883750296 0x22f40758753028e 0xd663a988c106b2) (w 0xd64198c67d0661 0x3ac3a988c1008e 0xebc37783ac86b3 0x2304023833086eb)) (q (w 0x2f221cec0eb0ea6 0x2121dbc0eb008e 0x3234364855901de 0x22fc23987610c62) (w 0x23342358ccd0d1a 0x344220ac8bd10f6 0x22fc07084359406 0x10541db84cd087f))))) (q (q (q (q (w 0x230411d835910b2 0x3af41ce88bd0ea6 0xd661ec8e668477 0x34421cec7a704a5) (w 0x12745f38a8d07c6 0x1b1424d43b78792 0x11cc6898c8d0792 0x304010441598aa)) (q (w 0xf5e22d83d68183 0x118e30485b10e09 0x3232059c0b30041 0xa44010446f8abe) (w 0x12263a9899c8523 0x4cc57e81db0dc1 0x2ef41728ad70042 0x1a9c44881311806))) (q (q (w 0x129c062848904f2 0x126e32288bc8913 0x2502257c6991805 0x39450144c78b8e) (w 0x7060e0802089a7 0x8215cc2b90041 0xadc01042df85be 0xc861908020856f)) (q (w 0x82196c32d0041 0xaec01040bb8176 0xace15980208577 0x82054c0a90041) (w 0x2dc01040af815e 0x30e0618020816f 0x8226fc68f0041 0x71401044e38d22)))) (q (q (q (w 0xa361468020838b 0x82147c28f0041 0xa640e643298652 0xabe1578020839b) (w 0x8219ec33d0041 0x27b4010433b8676 0x142e578802089d7 0x8228ccb850041)) (q (w 0xddc0104327864e 0x1496615802086ef 0x82294c7fb0041 0x2624010452f8fde) (w 0x159e62b80208a6b 0x822b6cbeb0041 0x3434010456f9852 0x163e5f080208b1b))) (q (q (w 0x82241c4830041 0x355401045ad9a8a 0x173669a80208b63 0x822e8cd2b0041) (w 0x27940104345868a 0x179e4fe80208ba7 0x82281c5030041 0x372c01045eb8e52)) (q (w 0x17e659b80208beb 0x822ffca710041 0x39dc010460b948a 0x4ce09980208c23) (w 0x820d5c1ab0041 0x53c010461b9b56 0x18ae4498020829f 0x820ecc1d90041))))))) (q (q (q (q (q (q (w 0x1f740104643912e 0x192644780208c8b 0x8232ec2991119 0x3ac4010467596b2) (w 0x1a3e3cd80208d17 0x82348c9cd0041 0x30bc0104693907e 0x48609080208d3b)) (q (w 0x82351ce2b0041 0x370c01046bb9812 0x41e08380208d8b 0x82365cb4b0041) (w 0x85c0104337866e 0xde61bc8020842f 0x82025c04b0041 0xc2c01046cf9022))) (q (q (w 0x6ce0d980208617 0x82295c52b0041 0x21f4010435f86be 0x1bae50380208dc3) (w 0x8214cc29909b5 0x1bcc01044db8b76 0x1ce03980208b77 0x820d6c1ad0041)) (q (w 0xce401043118622 0x7fe0ff80208673 0x8217dc2fb0041 0x2ba401044318862) (w 0x13602680208ddf 0x821fdc3fb0041 0x175c01045fd8bfa 0x18603080208baf)))) (q (q (q (w 0x822b9c5730041 0x2b9c010418d831a 0x8601780208de7 0xac2017c91d0d71) (w 0x57c12a42b181a2 0x1bd63a9834084ab 0x1adc2db470f929e 0x183454e86690cde)) (q (w 0x1ade1f2855d0dba 0x9f21cac395104d 0x1584654427d889a 0x12f43378e3a889b) (w 0x15b22b0c3df0d5e 0x11cc68947298342 0x27c42d08b9c8e57 0x1a041a7828705c6))) (q (q (w 0x243c340c3150d7a 0x2b461c472d8b82 0xaac1708849018e 0x28d4396896d121a) (w 0xb9476a872102d6 0x1c244fc85930502 0x1034283854506be 0xf241f08a950d36)) (q (w 0x32441fb8a7f096e 0x2b622e84731b16 0x26448687210ec9 0x1cb62a687088133) (w 0x23dc04c861b0159 0x11744fc871b12e6 0x215204cc47318ee 0x2642a58545164a))))) (q (q (q (q (w 0x2ac029409988ba 0x100200bc01709ba 0x35e400b82b5096e 0x2a0408b40ad88e6) (w 0x5c23983df04fe 0x2b605683c908aa 0x1fc208bc8d70e61 0x298413fc7af0b82)) (q (w 0x5e00b84731af2 0x1e9c15ac9e10821 0x1acc37180ad002e 0xb84487401788e6) (w 0x164c4be872102d6 0x1a6c22e872d13f2 0x1e9c47c854505ca 0x31c4bd82cf002e))) (q (q (w 0x2f4c03c862b0502 0x151445084730716 0x290416740178f4e 0x198424f808507c2) (w 0x151445080170cae 0x23c15a84730f4e 0x1e62bb801798e6 0x5c03c85c10131)) (q (w 0x1e639787c4802f 0x141c00c80db0989 0xfc2042c0170a22 0x444894099892e) (w 0x9b45e882ce815b 0x5c288850708e6 0x2644f1840685c3 0x235c1ec821508e6)))) (q (q (q (w 0x21400b854b026a 0x144415a82e108ba 0x2a5200bc0170a0e 0x2502042c5090a2e) (w 0x332a04cc9490b7e 0xc8c15b42e18ea6 0x1224665438b89be 0x24f4665858511e2)) (q (w 0x2b5c587820487b3 0x250c023806107b2 0x25040988c030b92 0x1c0a1ecc69b1122) (w 0x101e35586cd0aae 0xb2614382e50591 0x9b205ec0c50179 0x2263888bf70112))) (q (q (w 0x85610a87b30571 0x104632b86670571 0x1156341831b18a5 0x512026c04d12b1) (w 0x48e10883330246 0xffc204852d0945 0xb9e17182e6828b 0xcce05880a70801)) (q (w 0x369a200c02300a9 0xfe2244c2870626 0x1dac49644a38816 0x2eca1bac71d06ea) (w 0xa9225bc9931492 0xa1c18a80a10362 0xaa2050c4f505c6 0xc5458141b1836e)))))) (q (q (q (q (q (w 0x137614882b68553 0x8122a2c0b30205 0x2f0c75d85f1046e 0x1c5c44a86011966) (w 0x242431385fb04f2 0x644185457792b2 0x1f6215807c8323 0xc2e41d831b11fd)) (q (w 0x299a215c3171a45 0x9622c2c7170776 0x35d212cc47708ea 0x23aa2b1c5630cc6) (w 0x25bc3824663953e 0x26bc29c86de8ccf 0x57446046df93ae 0x11ae05e846a82bb))) (q (q (w 0x2e1a371c7151575 0x1a6435a835104b6 0x3af467c8d108d6b 0x1cbe05a8cfe8e5b) (w 0x11c0b7845d0d69 0x20dc00b88bf08d6 0x11ac0a9885888d7 0x5c45f803b03d6)) (q (w 0x11ae11d88b70e5e 0x11ac1dbc3b71919 0x11ae22e872d0512 0x233c3848547076d) (w 0x3af4396828908d6 0x230a0aec15d0513 0xc5402387330b42 0xede14488c109f6)))) (q (q (q (w 0x264c45a80e70869 0x98c42c83b70f26 0x230402384fb02d2 0x233c0ae88bf0512) (w 0x3ae07588b7062a 0x57445f841b06c5 0x3ae0758837119e 0x1b345708a330819)) (q (w 0x106c646850f0aae 0x230443d8d130806 0x22fc35584730512 0x1564237416982ba) (w 0x216454580f4876f 0x2d411d88b710c2 0x230407583b3106e 0x3ae0ae88bf0512))) (q (q (w 0x1eb207ac6af1a21 0x11cc07280db0ba6 0x3952206c15d117e 0x90c646840d01ea) (w 0x22fc23980bb1cba 0x3d607584e302ba 0x22d442c80c71411 0x233c249826313a6)) (q (w 0x2d7c26c86510c8e 0x20dc0f58d5d0db2 0x1b4c02388b701ea 0x2c6405d814f0cf2) (w 0xa2446080eb09c6 0x8ec0ae88bf08e6 0x5741bd88be81d7 0x15ec223836a81eb))))) (q (q (q (q (w 0x22dc0be80f50a62 0xa2446084fb0476 0x20043ea815d117e 0xd4442c41eb81d6) (w 0x8ec4cf83b7116e 0x3d446785310806 0x230402386b902d2 0x19e40ae88bf0512)) (q (w 0x20dc07587f913ae 0x2f543d640eb83d6 0x2fc6bc83df17ea 0x22d446286b708e6) (w 0x1a5434d8697119e 0x22fc0f5883701d6 0x57421f40bf82ba 0x215c30d836281d7))) (q (q (w 0x1cac46780eb10b2 0x23042908ccd106e 0x23340ae88bf0512 0x3ae11d88b7017e) (w 0xa244608857029d 0x22fc075823b116e 0x155c14040f582ba 0x21ec20a83e1152a)) (q (w 0x2fc466875b0d1a 0x5a60ae88bf08e6 0x233407a8b27106d 0x233c0ae88bf017e) (w 0x3bc5f340f582d2 0x18c407a8859076e 0x2fc466875b01d6 0x2fe0ae88bf08e6)))) (q (q (q (w 0x3ae1a680d10911 0x3d65e083511475 0x5761a888330685 0x5a65a380331275) (w 0x27ba0f5c34f1c8d 0x115c6c5423b8012 0x31546a5855d044a 0x22f2112c3df178a)) (q (w 0x1152140c0bf16da 0x194c3278a27160a 0xa265d28aab091e 0x1174140836b117d) (w 0x344411288ce86c7 0x230c34380471962 0x22f42678281117e 0x3af41b188c1017e))) (q (q (w 0x2fe28b8a90808f 0x9b2140c0c50de9 0x144c1be8c0506c2 0xb8438f81a117ee) (w 0x1a3417043618502 0xa063af828106c2 0x10da170c5c11779 0x353c37343618876)) (q (w 0xdae0e282b286c7 0x2e4424e88ef07f5 0xdee0ff80bb09d6 0xb8c353816f01d5) (w 0x1ee0ce807a81d7 0xdf648d89d91781 0x1e540f382970605 0x13b462841e78776))))))))) (q (q (q (q (q (q (q (q (w 0xc0e6d188f0852f 0xede29983cf10a1 0x265a165c2cb11e1 0x123447943cf8896) (w 0x64a1fdc8f511e2 0x172458a419387be 0xffc20485268807 0xa2604f8288881b)) (q (w 0x144c55c83530e11 0x31ec0dd8328882b 0x17cc1228c331a4e 0xd2432586f90066) (w 0x189c4eb86fb0ee6 0x1e443c985c90b82 0x2554184838f1b12 0xd3c56f871b112a))) (q (q (w 0x6ee4a882811212 0x35c42e08d431779 0xb5437486610d92 0x27e40b585310376) (w 0x144c4a88a5906e2 0x10544ae871b0d1a 0x390c5de41bb91e6 0x91622989510b82)) (q (w 0x34f453d83eb07ed 0x23cc02386ad19ea 0x264c12f834712ba 0x2b7c189842d0686) (w 0x2fbc422845d0e36 0x219c0cf882302d6 0x17d4648425f8316 0x257437783430612)))) (q (q (q (w 0x219c12f84df00da 0x1e4c38d816b0316 0x2b7c4a882e118c2 0xfdc21e830e84bf) (w 0x117412f8c2514b2 0x1b4170425f8e36 0x254438d830f043a 0x1b423382e080db)) (q (w 0x1d240dd406d92a2 0x168c51381b7127a 0x18d463d85dd042e 0xf1432685f30c7a) (w 0x3244656864b0df2 0x170431389d7177a 0x2b7c44a83430f22 0x1f6c3b989510cf6))) (q (q (w 0x5ac5f7884504be 0x117438d85910a62 0x8740c5886706a2 0x1ba212fc06d12ba) (w 0x97c184831309be 0x16440c585690d92 0x117438d830f043a 0x9140368bef108a)) (q (w 0x25742e3857680db 0x134313421d92a2 0x1d1a026c9510b8e 0x174c00b83bd168a) (w 0x6cc33a86cb068a 0x91602684730a4a 0x97e05d80e501fd 0x25842df8a6b12c9))))) (q (q (q (q (w 0xe8475a81fb03b6 0x3401582b303aa 0x7ee4af80b70206 0xf7c16ac5c112c1) (w 0xcb402b837f042a 0x142c1da82b3005a 0x2dc3788103033a 0xc3e0e28eb4842b)) (q (w 0x7ee0fd895f042a 0x1c1430485c712c9 0x7541cc83a50d56 0x25a418782b3035a) (w 0x40c006895f03f6 0x814023400d816e 0x7ee34d8922835b 0xeba006c00d0099))) (q (q (w 0x1ca40064215954a 0xc3e2e487ae801b 0x68432180491719 0x2a45a280fe8093) (w 0x3402680490fe6 0x1261758046801b 0xca636d866f1a85 0x1b0c1bf8e4b0bfd)) (q (w 0x109c6924343897e 0xd1626f83230bce 0x914026823b0019 0x196c33882b6801b) (w 0x20bc4d988128477 0x2ec19c8db0848b 0x1acc07380ff016e 0x17f21a4c04d17f6)))) (q (q (q (w 0x6d40ad4371865a 0x36cc587856e836b 0x6d405b83df0d5e 0xd2406d80e51a22) (w 0x350c36d4399809a 0x19bc2e580ad044a 0x15ac35783df143e 0x2ec3114225808e)) (q (w 0x89470d84cf01fe 0xd2462082eb0732 0x34026838306ce 0xe7c1a14225808e) (w 0x174419c80e70b62 0x1acc23884df0646 0xd2638e84308687 0x41605d825f0209))) (q (q (w 0x1c6238834900e1 0x134191810505f9 0x18a12fc22500e6 0x13b41a382eb0a7a) (w 0xeac620888918ba 0x4438e80610ae6 0x241419180470b96 0xc8c08281950686)) (q (w 0x1c40b581890ad6 0x3412f8471099e 0x18e026822500e6 0x34041dd83710371) (w 0x10341368e4b00ca 0x1c4c2f3834515ea 0x41403186ab0bd6 0x1cc26f832308e2)))))) (q (q (q (q (q (w 0x342b5804d044a 0x15ac0ec813e80c7 0x29a46d84065816e 0x63455b8ab1038a) (w 0x15ac03181d9009a 0x83407f4071801a 0x3b04167410586d6 0x41409fc32d0642)) (q (w 0x18c038818d00ca 0x1372006c00d009a 0x39c2b3404d8152 0x19605b80fe80c7) (w 0x268a038c3070179 0xf543b64105818e 0x8ac17b8433048e 0x280450b8a8f0bbe))) (q (q (w 0x1a0c27a8a75136e 0x14e435e84c908d2 0x1a0c2648a8e831b 0x11c110830e8373) (w 0x9e45c1420d8312 0xacc0d781c105f6 0x3f2106c20d044b 0x624106824781ae)) (q (w 0x18bc0f48d10841b 0x137c39186330c52 0x332a0f4c189075a 0x163c5528723018a) (w 0xeb4006833703d2 0x2e0c07c80df0312 0x8341b8802b06ba 0x89411d81210312)))) (q (q (q (w 0x6320f4c2b3035e 0x19b415b409d813a 0x3b1c056418d8cb2 0x229c66283b719de) (w 0x332c234812f1d96 0x4be253899d0706 0xdac0f38d8d0f5d 0x6bc1678ebd0382)) (q (w 0x8362e3801083cf 0x4840ca814903ce 0x79e15981af0476 0x11c12fc1c10b09) (w 0xbee1c185c9015a 0x21ac67780e911ed 0x212423481490312 0xedc17d894112e2))) (q (q (w 0x3ad217dc1af001a 0x267417d896504be 0x3af212fc00d094e 0x185c0978225844a) (w 0x1a3c00681e704be 0xe2c08382b3035e 0x87c61683aa83cf 0x11447b42fb9156)) (q (w 0xbac16342fd92be 0x11c2e482fc861f 0x1c5c17d81c105fb 0x17ac039818d051e) (w 0x1a3c0f3828d0242 0xcde00682b3035e 0xd0e4b2804511f9 0x4ba1a2c1c11d79))))) (q (q (q (q (w 0xcdc369834983b2 0xacc0d7800d0d1e 0x11c1a1835b06e3 0x1a3c006837186e2) (w 0x79c14682b3035e 0x9cc2004399866e 0x3a741d4813d134a 0x28440d787011dc2)) (q (w 0xeec11a812284e7 0x129c0ca82730e1a 0x1a3c0c68121001a 0xa4414782b3035e) (w 0xd141dd412383ce 0x1cc0918398846b 0x79c32f83370042 0x48e19b82248043))) (q (q (w 0x6541b840218042 0x93438983a900e6 0x634090821f05f6 0x3415981af0d1e) (w 0xcdc0f3828d051e 0xacc1a281230042 0xacc19b8235066e 0x3401d8cca8043)) (q (w 0x48e0068073017a 0x4bc0f3c1d906b5 0x3409180110da6 0x10a40cc80548247) (w 0x6ac09e8023183a 0xacc50885f90422 0x843914023832a 0x332a011c1230046)))) (q (q (q (w 0x48c01180c50d8a 0x40a011c621001a 0x5fa011c0230312 0x15643488f505d6) (w 0x306402381d9127d 0x25a443488f500aa 0x3441664055801a 0x219447889b306aa)) (q (w 0x2cb408280f88247 0x1bdc67d880b02d6 0x291a082c4f50d7a 0x2b5c431807f013a) (w 0x17c437886b13ce 0x276006816b0916 0xbdc21985a70ed9 0x2dec04e83570456))) (q (q (w 0x5ac53a8ac90372 0x13d408283470752 0x7640e7812308d2 0x185c1b58afd04f2) (w 0x3425388a30d32 0x8401181e900aa 0x95204ec00d05fa 0xfcc03d803f0882)) (q (w 0xf1422380fb0752 0xc1c2ba82451ab2 0x1f44406816b02ea 0x26bc5aa8dff141e) (w 0x34410584690f7a 0x35443b8b7d0cf2 0x154451809d1202 0x1a6430b82b3094e))))))) (q (q (q (q (q (q (w 0x8401181e9001a 0x1ee011861701d2 0xc3a04ec4cd0019 0x203c02382850f06) (w 0x267437b81d9020e 0x1af42a0835501a2 0x2744b4886911ea 0x185c253807b01d2)) (q (w 0x8c0f4800d0d32 0x26741ec407b8042 0x2bf41b185d30fc6 0x19cc14783810e82) (w 0x1842e6838b0756 0x1cc05e84df0e3a 0x3425381e900f6 0x8415981af031a))) (q (q (w 0x1ca468440218046 0x68439083b114ae 0x8615980230042 0xd6a011c1450ad1) (w 0x1861c180ad027e 0xc8c0ea86090ee9 0x18446b8aa5065a 0x2242030c0210642)) (q (w 0x534188407b8366 0x276271849d093e 0x2092082c5cb0685 0x7e4434884702da) (w 0x26d433c86d8827b 0x1af429c80a30fa6 0x210c4a688210a66 0x13341758bc88147)))) (q (q (q (w 0x340f380a2827f 0xc8c039832f0612 0x28c0f3893e8147 0xebc457835a8147) (w 0x30dc43489f506ba 0x25a447a884709fe 0xcb41978309001a 0x1a0c30b8bdd0642)) (q (w 0x1cc31080610146 0x35da0a2c0210646 0x14e436c8b3d0232 0x13d426486830d7a) (w 0x14dc0658dfe8233 0x178c0f1801f0ed2 0x2d9c36086bf0d4e 0x1f4c59f805b141e))) (q (q (w 0x20bc1e7844b02f6 0x4644c3890110a6 0x1a0c0a284c909ea 0x3402f80a308d2) (w 0xc8c039832f0612 0x75411f80610c42 0x7e010861717ba 0x24044298cef10ed)) (q (w 0x28e0ce810280b7 0xd7410a401f803e 0xe0c2e4889d015a 0x11c3f088c68197) (w 0x84190832d0196 0x272065c189003e 0x4660ec809d89da 0x2a941d782570ee9))))) (q (q (q (q (w 0xc84196807b03aa 0x84191801f0022 0x13d40dc805a803f 0x3423484cb00aa) (w 0xc8c039832f0612 0x764024817e80b7 0x13ec2998a471076 0x19e41978309151e)) (q (w 0x34266832300e6 0x13ec068873e8093 0x124480885310ee 0x3425388a3099a) (w 0x1cc33c832f0612 0x2744e540498646 0x23d449f886903b2 0x16c00f804912d2))) (q (q (w 0xc8c039832d0612 0x28c065813d00c2 0x2474010832f0c42 0x267200fc00d094e) (w 0x1bc402a89cb0232 0xcb4184800d094e 0x23d4010832300e6 0x307a024c62110d2)) (q (w 0x7c024896903ce 0x25a438b812f0c42 0xc8c197800d0092 0x12600f86210042) (w 0xc8c19783490019 0x8400f87170c42 0x154082804680ab 0x34310832300e6)))) (q (q (q (w 0x156010801f0e2e 0x4fc41d857910b9 0x240202dc4cd0cf2 0x16e02d8045808a) (w 0x1fe409189af1991 0x1af457e86d9039e 0x14cc063873f0ab6 0x16c02381d901f2)) (q (w 0x1a6433c84cd0e46 0x129c02480551146 0x1cc1978309001a 0x7c1d286210646) (w 0x1e5c4a140498042 0x12ac2f983d30b4e 0x1fe44d786df1992 0x361429980c70db2))) (q (q (w 0xcb4197830903b2 0x1af402486210642 0xc8c03986790a72 0x15600684cd0042) (w 0x11c2668c431791 0x84191807300aa 0x15b41114055801a 0x8400f83a51b0a)) (q (w 0x81202dc04912ae 0x1c5c72d8061838a 0x7c1d18d8500b6 0x4202dc0490042) (w 0x16c02385cb0e2e 0x34022801f00aa 0x11c010832300e6 0x3ad2022c05500b6)))))) (q (q (q (q (q (w 0x361202ac3a300c2 0x11402a89571342 0x84310801f0092 0x2a8c011401f80ce) (w 0x297c390819114fa 0x2cc25386f10b86 0x123414081a111ae 0x8600f80bb001a)) (q (w 0x1c640a4869d0935 0x129c246802108be 0x3446b801f0176 0x5ec24540218342) (w 0x7c05d81308047 0x279c60c8ed4808b 0x2f4062825f14fe 0x2ac41578b83008a))) (q (q (w 0x2b407486f304f2 0x2ec059800d0706 0x103c01085a5003e 0xf3a010c5c311ae) (w 0x9dc50788270fa6 0x257c10184f7179a 0x2cc04981e11092 0x132c2468469003e)) (q (w 0x342e58047017a 0x2e3400885c712d6 0x8400f80a9016e 0x20a4011897c808b) (w 0x21b40c487a10292 0x212c47c853319de 0x2ec059809312c2 0x11a405e8021003e)))) (q (q (q (w 0x123430b80e90996 0x2bf2011c013001a 0xbac620404983c2 0x1a6405e86830d72) (w 0x3a402480470996 0x114011800d0c2e 0x8141578b828047 0x11c3f082790de6)) (q (w 0x33bc43186b905d6 0x1fcc00d87ed0a66 0x11430b80e90046 0x2dc24686990996) (w 0x7c05480bb0166 0x3405e868308d2 0x1161468b0a8047 0x7c05d8023098d))) (q (q (w 0xf6470d807280ab 0x3184023899d05d6 0x23c402a8a5f0092 0x8c0998943008a) (w 0x7c05d800d094e 0x29a43ce400d8042 0x2edc46b873101ca 0x7c3598a7e803f)) (q (w 0x7e5db811703ee 0x11a010c201008d 0xd543fb402395fa 0x3b5416782991562) (w 0xd9c0068d1113ce 0x1e7435580ff0126 0x3940098bb714d2 0x56a009c01f03ee))))) (q (q (q (q (w 0x2edc009804991ae 0x129c56681b48027 0x1b74334808a80ab 0x2ac4023405b8aba) (w 0x18dc11b85c900c3 0x2b7438b83bb0c02 0x104a033c95f1132 0x2b745e183931c4a)) (q (w 0x19c38286cd1132 0x19e38b86010d52 0x1ee3c181f51691 0x104a045c60502cd) (w 0x13846a1809d951a 0x156420940a38cde 0x109c6b840cb8abe 0x7402e410589b2))) (q (q (w 0x20c4025886280bb 0x12c25088468233 0x20d43e3404b8d16 0x364071801b11de) (w 0x1fcc0be801a8247 0x5f40bb8830825f 0x4fe05980fc827b 0x2a400d816f10c5)) (q (w 0x5ac2b288ed016e 0x5160b588ec8037 0x4cc08b848d0ddd 0x377415f80b70152) (w 0x48a00dc01b028a 0x1592091c7e9091a 0x218a00dc01b0166 0x2ea20a2c7f302ee)))) (q (q (q (w 0x12c75a4149969e 0x524073816f02ee 0x37c07180d9028a 0x46462e404b8036) (w 0x524025886902fa 0x6c06f80e301b2 0x5ac05b80f88097 0x12c07d41198096)) (q (w 0x325c097414582d6 0x20940a280a9025f 0x21a409f884702f2 0x464025801b02d6) (w 0x4f409780ec828b 0x46400d80b30152 0x12c0b5814501f2 0x5dc09f884681db))) (q (q (w 0x6c02580ed02de 0x1c6c05f401b82d6 0x2fe3638a2e8097 0x3b6479803b0fc5) (w 0x9f208cc8d70779 0x15341a9412f88ba 0x32e2a780ca827f 0x24ea0a2cc190179)) (q (w 0x22e40aa414d8d36 0x56e1718e9882ab 0xb220b6c55d0ac1 0xa6c05e417f8d36) (w 0x64664780bc831b 0x175a0ccc69f0bc9 0x382c29f41ab835e 0x6ce12080bc835f)))))))) (q (q (q (q (q (q (w 0x2220b4c69b02d1 0x1ab43334089984a 0x6e618a86ce836b 0xdea0eaca430179) (w 0xba42fb41d9801a 0x7a6264838683cf 0xac20fac2e30495 0xb8c4fd42018d4e)) (q (w 0x82e1718488840b 0x12da108c2e30551 0xc6c144421585c6 0x89634a8b868447) (w 0xa3415f8ad11461 0x8d613780468457 0x11a11fc271008d 0x70402341c38386))) (q (q (w 0x90613280468383 0x11a122c277008d 0x9ec023424b84f2 0x9561348046849b) (w 0x11a0e2c1c5008d 0x76c02341d783ae 0x7860f0804683b7 0x11a0efc1df008d)) (q (w 0x7f402341dd83ba 0x11e101804683fb 0x3e20e4c1ef0391 0x1ab406a41ef9c2e) (w 0x23ac0ee87c88407 0xefc5d5827e84af 0x41a12fcb8d0786 0xd540a64265851a)))) (q (q (q (w 0xc741df85b284d3 0x1f5c1e18b8d0c02 0x9c60e6807284df 0x37c139c24d0345) (w 0x11c648810317ea 0x8c1e68a611aa6 0x9e66e802704ef 0x9c138823f008d)) (q (w 0x25cc2e48a35198e 0x9e4b985c90042 0x1d2138c45d1b15 0xf7c2dc82798cde) (w 0x28d401382ff0d62 0x24640e18d7c804f 0x1acc59d427b8042 0x9fe27182ba84fb))) (q (q (w 0x9a144c1dd0091 0x95410f402783be 0x7740284299847e 0xa6e18a8e7880a3) (w 0x306a154c0090631 0x1a8416342af83be 0x153c43242b1869e 0x38c02442bb927a)) (q (w 0x1d2a163c0830202 0xb5c16e83470ce2 0x1ac40ef82ed018e 0x7f2164c9d7135e) (w 0x1c3c48442cd8386 0x9a447a42eb85de 0x50a134c0c701ce 0x242c2168847067e))))) (q (q (q (q (w 0x16cc0ed865b0ea2 0x1be42e485f302ce 0x203c65686bd12ce 0x139417283550f22) (w 0x26c43c185310296 0x9a425e895f11ea 0x11e4014802501ce 0x113c20583f50db6)) (q (w 0x22640a386f11b16 0x59e76583df0d5e 0x2d1450f80a31115 0x1abc1ef8ecb02ce) (w 0x362c76c40a39132 0x27662a809c82cf 0x30458682430825 0x143c254426989c6))) (q (q (w 0xbb6395841918aa 0x2264176872b0825 0xbee1f18ed885ef 0x16d40a0860f11c5) (w 0xa9c0e7890b1566 0x506143889902fe 0xc546ed85a11681 0x193c76580671216)) (q (w 0x1dcc4da8b550966 0x23d40a0877d0f02 0x24429880c701b2 0x97c1f5811315c2) (w 0x19ec44c83d305f6 0x259c4a7869912be 0x9a420c82f70272 0x21a428786cd04b2)))) (q (q (q (w 0x197c32d865706e6 0x2d458684130486 0x3b2c5d582d48227 0x90c32d811312be) (w 0x44e05a8b0d0826 0xb9455982c711e9 0x1064134811305de 0x50655981028227)) (q (w 0x364024417f85de 0x80447a825f81c6 0x40c07f816b156a 0xb5606b804884d3) (w 0x5fc13442fb81ba 0xf9c76541418282 0x253c05a8141079a 0x2c3417b813912ce))) (q (q (w 0x120a0a0c113016a 0xf741e685f50276 0x2d41fb83f90206 0x44c44c844f09c6) (w 0x272089cecb0282 0x170c4b083df02da 0x44c4ce809d92ca 0x33e08880ce8283)) (q (w 0xa6431c86fd0c7d 0x12423d89d3019e 0xccc1e58423168a 0x2a3422b83e107f2) (w 0x2a544c840cf9132 0x22645a280490b06 0x102c1fb41118d56 0xf7c76c417f952a)))))) (q (q (q (q (q (w 0x2264088817f18aa 0x44c4ce8141019e 0xfdc22784128223 0x44407283e10b06) (w 0x504089899d019e 0x104c54a89ea819f 0xf7c6f141119132 0x59e22b816682ff)) (q (w 0x33c0bf8a511bc5 0x33e0a08113133a 0x7b412786091a41 0x1b3466883df01ce) (w 0x11e462a85830aae 0x50406781670222 0x33e089899d0d56 0x12fa089c34d1381))) (q (q (w 0x226454a84130aba 0xd3410241418b06 0x5044ff8a6882cf 0x2754070844d08f6) (w 0x5fe2408899133a 0x40c0ac81570dd9 0x196c5888b6b01fe 0x98c09c86a90cb2)) (q (w 0x1bb433586d0840b 0x56406e815704de 0x1bc407f810301ae 0x7842db40dd8d52) (w 0x35c048415787c6 0x3574368849104de 0xbe42da89bd0cde 0x18040ab86a90de2)))) (q (q (q (w 0x8141c180dc8123 0x98c09c815716d6 0x3b2c300817f127e 0x258475988690706) (w 0x9346a340d7947e 0x40c2fa81a303ca 0x37630f84e30a56 0xa7c13b80d91cc9)) (q (w 0x77c5288cdd137a 0x2dac06e80eb11ea 0x1aa4765860102ae 0x51c1c188471132) (w 0x7fa06ec139129e 0x37476c4159838a 0x2d141e683f481bb 0x37476c8a0307be))) (q (q (w 0x37606780d71d66 0xd343b889b10299 0x31c07388f502b6 0xe42128076829b) (w 0xffc126804707f2 0x68c04e803988b2 0xe0c75981410202 0x35c49f814d028e)) (q (w 0x53606e80cf108e 0x50408080390345 0x68c12681ac8283 0x5045a2856d038a) (w 0x35c0a38383019e 0x26740a6809d1d66 0x77458d409d81ba 0x19c76c40cf81c6))))) (q (q (w 0x19e04e890b1d96 0xada04eccd103d9 0x35e271849f18ea 0x36c40728a031db1) (w 0x102a06ec00907c2 0x1241fb80e11732 0x2b341ef86af10d2 0x3403389690146)) (q (w 0x3b6406e8ecb1216 0x39f45b5810281bb 0x25a4495886913ea 0x4e44b3800d00ce) (w 0x242c06e894f133a 0x5060ef802281bb 0x257c2e48ecb1db2 0x29b)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2576175535806559587752570792615984),(1,314474553042879622396837797929),(2,14832672917),(3,3456776133339973017135969551267913723860271108),(6,1581108),(7,119860593524869),(8,16107708528),(9,968391031967457412),(10,119860593524871),(11,15101255893),(12,119860593524883),(13,100609676443681),(15,968391031966957622),(16,11141414952),(17,132504104517672),(19,1135034111972311080),(23,963870383600762936),(24,4685909879624235917343),(28,1085480220742524968),(29,16980287575),(30,1040451373978804359),(33,8523355129390428037185),(34,127005875036212),(35,11812519976),(36,9798992004),(37,1139543211977056444),(38,134153036259380),(39,9408852904619977990301),(40,968382783817834536),(41,123709353992340),(42,127008022511748),(45,9408924972110090723521),(46,3099219652964123844614),(47,67),(48,132504104501288),(49,1108003718115483700),(50,10067419188),(51,140202765713497),(53,1144053406526529648),(54,9335137992516649533505),(56,12544308441011423191108),(57,16912449588),(58,127008023134391),(60,1553778156534546436),(61,39553203948530946810815529063941601174741299109928),(62,9298226480622322581649),(64,2352999694038547350184795199275037),(65,1310867),(66,9335065932723656384674),(67,896314743211597958),(68,9445872500154973216928),(69,1085494518219137190),(70,1153045214564843713),(71,15101255887),(72,347129889829857168068545946440687202500648),(75,38388006954214600514904086),(76,131955623256148),(78,74357424376962981458985127),(80,2576175539736011313440872974442549),(81,69823731192433602034311199),(84,10000425012),(86,16107044928),(87,117107988783156),(89,10537312308),(91,10000310324),(93,14295408692),(94,8322211925),(95,9445881522748867059900),(96,117108525670452),(97,117107988668468),(98,16979255381),(101,1004420928095117408),(102,1013432525396369508),(103,1148524020133584936),(105,4828255632155160073100154185134072239816556584),(106,139649050722388),(107,7707843075319543570356807303856180),(110,1008859099062337591),(116,106115153920052),(117,3210026233041367851037),(118,139102583701558),(119,122060220391559),(120,1148557009375518910),(122,314474552120375782776435376159),(130,8744761115165628940374),(131,117110606282804),(132,9408979023553701355727),(133,12728730841903350251586),(134,9076883578784056729766),(135,9224385467181551575197),(136,8892339569705732374624),(137,287221736372633977464543240212),(138,6715263396914370191391),(139,968354193227153462),(140,108311694327940),(141,14362222678),(143,2393564521407059343750802237030431),(144,135802303709236),(145,8301859080971683397660),(148,1085498366040055973),(149,29319919496377373091422237),(150,16980295780),(151,15101280465),(152,14227923028),(153,81922609545268),(154,122060220784775),(155,15385147566806989807669),(156,139103255052384),(158,711654509541597217),(159,1148541615004549206),(160,1085494516742807592),(162,572004987136565279),(164,1008893187613794337),(165,9371954918371362455710),(166,123158255820896),(167,120960709206068),(168,15436775508),(169,1013430326977495199),(170,8302030241950000717958),(171,130857386958888),(172,959367334869762088),(173,11363577191111229612061),(174,2576168112700127735912759235444767),(176,4612235504314862706717),(178,1153045213960839328),(179,309520675531348156986387849238),(180,11437260579666835972103),(182,140203236450511),(193,131949717749847),(194,131956295262421),(198,38387158345452511361024053),(199,1013430876867125393),(200,12986944728738264948768),(201,1148544913673740498),(204,14093884498192559169583),(205,14362271844),(210,108862725308550),(211,9408924972108614131874),(212,1040449725718257799),(213,8117526749872475127860),(214,11812503592),(215,9076667379610174193814),(216,408557995290635720941457809428),(217,38387564191842029173121079),(218,77380661420844620061180066),(220,9002812817429047550013),(221,76473450434696401502257238),(223,16979361879),(224,95118829191208),(225,95118829854760),(226,90718635196456),(227,1153054010859118752),(228,94569074032681),(229,30243101269526892108072587254611583030),(230,94569074032693),(232,93695551342177711003418671),(234,4685864854623212527638),(235,100617059360808),(236,990909028292116532),(237,127005338427432),(238,100616522227752),(239,127005875298344),(240,127004801294376),(241,1531277205459083284),(243,314465182133594509408584589334),(244,314474552710815723168570286112),(245,792320012116377257676275900445),(247,720663361486880822),(248,8782575547291691768124030245576745),(249,16107626646),(250,2352969983477604496554597858672669),(251,127008023134343),(252,711654512695975969),(253,63777580441641),(254,96768164659240),(255,117110270623796),(256,309511306356250648310832168991),(257,1112489724348448852),(259,14430101663),(260,945889557857643573877366472783),(261,292173496603562474858977927190),(262,16107708517),(264,309520675531379683284700413984),(265,5172618633494152180603390147264674),(266,292173496529775498564542390301),(267,9445872508950931791924),(268,6752310062980900307046),(269,14227767337),(270,117656200593472),(271,102266259734690),(272,87971601744007),(273,2535588430354003115126697197215773),(274,40047212550011432053880776452055957536),(275,93394205601230858849075253),(276,1080951882170687620),(277,1148518521837371444),(279,105016045478050),(282,106114751766568),(284,139098824826910),(285,124807187431476),(286,314473645795067565861780054045),(287,132503030833192),(288,106114751782952),(289,1098998719897116820),(290,106114751537192),(291,87971601744019),(292,77078282337941328869294242),(293,132504104607784),(294,132503030603816),(297,123709689479301),(298,132503030849576),(299,58034601211620937035071528),(300,117112150016204),(302,7896071240446439505981),(303,12282159236),(305,140202162692255),(306,117110606323764),(307,314474552489441284032781615133),(309,131956831649820),(310,131956026753228),(312,132506655138007),(313,596754805865798661694964334632),(314,1139528367697559616),(315,596751481836330579874473353256),(316,127008828481719),(317,571986635572952155842780635176),(318,118209782366374),(319,7859159749997756579892),(320,16980385985),(321,1139537164662710374),(324,824250550828695592),(325,11437373172956122243091),(326,12282388532),(327,12550823988),(328,12013690932),(331,547207885371119329798991085599),(332,1085469776657268776),(333,11363757335096324431892),(336,563003285574164521),(339,93694961046367352297766943),(340,126458200236165),(341,314474552821352054828417941533),(342,531472590490239029),(343,9408879915220948369448),(344,93696436785893249061896214),(345,103365100077108),(346,1013429777355882700),(347,1098981675118002228),(348,1098976176620339252),(349,8302039252440206442526),(350,130857387548838),(353,11437260579666835849238),(354,1144046804959764569),(355,12282232964),(356,8377207149919331982617664127950888),(357,7822239228153448603702),(358,792728653314170920),(359,1966310),(361,15099961385),(362,87421308944516),(363,104465886920854),(367,1107989974219931700),(368,139103657705573),(371,314471831225602389870454767636),(373,963823102587248693),(374,9408825884122060963997),(378,1022576860456646812414933393490),(381,10671546500),(383,138552828133500),(385,9298113876332685008950),(386,563003285574262839),(389,9297978754047796494389),(390,1108007568553975958),(392,116009483796532),(399,69824894476341),(402,131956831944768),(403,851275997957562420),(404,42207978935690499942365937477463818390),(405,139102516387973),(408,69825498619960),(412,9076694401207132921908),(413,139100905906228),(414,139100905775156),(416,16107880534),(428,118211393126535),(431,120960574447668),(432,1108012517094465743),(435,14429986975),(436,9445881489758954471581),(438,860288145685758111),(441,1148538315798208669),(442,9335137974920974434463),(443,140200014766132),(444,77380587593326032367927348),(446,314474553079768619039928582175),(447,1144037465621373086),(456,1148556459619655887),(457,9408924972109620846768),(458,792325151084344482750953619485),(459,77077544251979209758785698),(462,1040455223410737285),(467,38388006895667805359087654),(473,14020097521897922011165),(475,1135023664799686749),(476,140200551833772),(480,950348591616016516),(483,633897843965317323446612262942),(488,116561924366468),(491,1139543211977195725),(500,1040449725516660871),(501,1035945575865442438),(502,15436791927),(503,14295867549),(509,963886880704430134),(510,1153045214363517088),(513,139102583947305),(514,15100993695),(515,1153061708313092311),(517,132505782591621),(520,135800693096500),(523,1148524020133937302),(524,117111814070405),(527,1153060607929049303),(528,93546884657310669365354282719878325537472955656953884),(533,2576175539735826751408600114266141),(534,96716463925153882997776413),(535,277332120254920113029286051846),(546,72846562295392469364818062),(548,106390084249006641569603613),(550,140202162569375),(552,15503843473),(559,1144038014773264510),(561,633902378359595188228338614447),(562,1080987069697278096),(566,314471831225602389870454898708),(574,74357940935342691024519315),(575,6715317451105015078933),(579,314474553264303625318252920892),(582,15100207189),(584,1098998719897100436),(585,122060220833975),(586,1148557009375387855),(588,77077913330993465621053602),(590,120960574849172),(592,1013427578130890780),(593,132505782485125),(594,1130537661654278292),(599,116554138837048),(600,15101075568),(607,122060220711062),(608,563003285574180917),(610,123709488226454),(617,127008023158919),(618,309521886338924824917369618461),(619,860288146155643045),(621,123709756710964),(623,16980549684),(625,16443416628),(627,1387141674270367764),(628,19608019637851744244579809760379093014),(629,120960574963764),(631,122060220588179),(632,1035951623716372582),(636,124826276740054089982205983),(638,134702926586022),(641,7859114711802325475380),(642,1099010264903884912),(652,1098981675453677620),(657,1139543211977056432),(660,1098976177224319028),(663,623995531359238160629116338228),(666,1139514621251829812),(674,10738704436),(676,115457101809206639527968799),(689,9408911459111648346271),(690,1212449),(691,1107986125392363572),(694,10738507828),(695,124805576818740),(699,1148535560240545856),(702,9408920465212465315952),(703,14429716615),(704,11806713414131508543543),(705,140202431144086),(709,123709488226439),(710,1139527817807241268),(717,1884387),(725,1144019320927789214),(726,134698496589876),(727,123709353599126),(733,968374536339898420),(734,8781690632659889864870),(745,117112082309172),(746,7305658338148367868039),(748,88517128732700),(749,1108009218089869462),(752,1085491219885858916),(759,126458199318614),(760,138554371571884),(762,9002898420460879396916),(765,15436791894),(773,118207835955252),(776,1139534415213010996),(777,314474553264218049226603929629),(778,1144045712428351662),(781,118211795263540),(783,16174981325),(784,15101075604),(786,73752334192277772777603220),(789,66498779337645338905329716),(800,1711436585126035516),(802,1153060607123234868),(804,7859209280796557885492),(810,127243944051482240049889330),(814,954848892909838389),(817,7084369444313741312053),(827,53332152950837),(832,38388006913682203868569632),(836,126458065100884),(840,76775866442592142153121844),(841,77075441242078467832651828),(849,783716505988866100),(861,139099228053556),(872,134154714497157),(874,106692315721923597861298232),(875,1711437685778645052),(877,628947897159989211547749826710),(878,1148544913740849359),(880,117110606028852),(881,1148550411231813822),(885,74357940782199408342237236),(887,963852242866847796),(890,123709421002838),(899,631425893670518139329705582754),(900,1148550411231936732),(901,17047404663),(904,1153045214095073440),(917,140202162692303),(919,15101239453),(922,14020088505352013185053),(926,14093884498193632993367),(927,170160791926406762045179126039182974386198),(929,3547445),(934,3219733),(937,16175079617),(939,17047535735),(940,1153054010859307153),(951,11437553318590417379350),(953,3416373),(955,14228701333),(957,2287643992259098345492),(961,3547447),(965,1884201),(972,3547457),(977,1139534415614607388),(979,127008694296791),(981,15436218384),(983,80273342496868),(985,122060220711091),(987,9408947493956987871391),(989,7084252354570109820981),(993,140202833797267),(995,954863736451006548),(999,563003285574262825),(1009,1139528367697477686),(1011,1013426475196121116),(1012,100615448461398),(1017,1008886589873487968),(1026,3137845),(1027,106389051208816667205836831),(1034,4612082381927599218717),(1035,1148550411634614491),(1049,11843381719552337100862),(1066,119860593524836),(1067,4685909879623765975069),(1072,4686035998006323879967),(1084,139103254085719),(1093,8523395679379461947524),(1103,8892344070555909496992),(1105,1144031963700273247),(1106,7932996257091933094033),(1107,16107405340),(1117,864791743903596608),(1131,163),(1143,887309742778802308),(1149,9445868005352512553164),(1153,77380550699831290093994183),(1154,17047142519),(1164,1040435979809603750),(1166,14362787959),(1167,314473646569853337156956200991),(1172,9445746396066267529375),(1173,4686035992508094652447),(1175,1148541615004549255),(1178,1148548762367180998),(1187,633902378027486230457500319903),(1207,1148522920622260386),(1216,9408924972110761820336),(1228,131956831862838),(1229,64877092315192),(1230,123159665344601),(1235,9445746393866707402911),(1236,1720444882952806462),(1240,3383607),(1241,14093884498192760234015),(1242,3416445),(1245,1108016365720461478),(1246,130857387319462),(1247,8855301951524280041616),(1249,21103462059576420399820379248646160406),(1250,103670074928321627548999702),(1253,38388006873161902185701407),(1255,123709488152735),(1258,140202162667679),(1259,3383679),(1262,14429905044),(1263,83021986971678),(1267,15436333086),(1269,16174932166),(1272,2535603292888877994092713793224736),(1274,106113677393950),(1275,82469815058462),(1276,1153054010859307228),(1284,2393485283571957786742675004956694),(1286,64877092077621),(1287,3416405),(1291,2393564522011669832017055712854048),(1292,1153054009516753069),(1293,68311392817365298125914152),(1295,127008023134358),(1297,1013428127551504567),(1298,9335088447423123341340),(1300,240188780772708476631948460052),(1301,139102516822173),(1302,14093884498194169970750),(1304,9408663734191759048854),(1306,16913318012),(1307,14430109903),(1311,15033229408),(1312,16175079622),(1319,77380661429853471804883148),(1320,1148550411634393254),(1321,314474552120375780576875241489),(1325,819737051435286580),(1326,1143996227424780340),(1328,14765695109),(1329,16175128783),(1330,1148550411634614448),(1332,968383332164452484),(1335,64877964755000),(1338,314474552895283167754157989920),(1339,1148522370866495638),(1340,47834460512309),(1342,132506252460225),(1343,15436529718),(1346,87421711728788),(1347,5906030645),(1348,1139527817807241364),(1350,1679558),(1351,2576175539736011340464121482543136),(1353,123709353599109),(1354,981902929958592674),(1355,63778184683576),(1356,117111746961555),(1359,64877092151349),(1360,77078097884006443927306402),(1363,77078097640790622163222690),(1364,1022421581635739802),(1372,1148557009375371469),(1376,572020930256576553),(1377,53332152877109),(1378,14362140758),(1379,116010759012502),(1380,2576175540340953888138649257287712),(1381,9445868005352512553157),(1382,15503909011),(1386,9371806280889343991966),(1388,1144045712428294318),(1391,117653516066873),(1412,77380144655275139454468253),(1415,127008022765702),(1419,21104030021515892747557267085877198886),(1423,314456417236916848212670988320),(1424,2576175539735826751411898984890400),(1425,10738704517),(1428,2535603292888287675761057946026020),(1429,309521885637763895933809229853),(1432,1013427578131185728),(1440,93091568025198314727579684),(1441,309521886338924840862033125405),(1442,1008924524165496928),(1443,93696104730989123407880230),(1446,123709353894021),(1448,14295498885),(1455,14020097521899197399100),(1456,314474552489270129104798400543),(1458,15975452360722967076886),(1460,103366625961301253502320695),(1463,2352920464969264934159934936055828),(1465,77380144857956366622785709),(1468,1153054011731607725),(1477,9445877012551230136485),(1479,8302025743298779676831),(1482,77078319244940276244283564),(1484,1108005919286091926),(1485,9408947493956786569375),(1487,2495028554745759047140019833929750),(1493,1148550411634622662),(1494,1153061708514320560),(1495,8523260544995784310824),(1496,1112515566226948150),(1498,2352920464969264934159934936088608),(1499,14430150803),(1502,139103657705574),(1504,14093884498192089227295),(1505,1153054011731583152),(1509,1153054010859290781),(1511,531480287273033783),(1518,1966243),(1519,12885745728),(1522,633902075796053849198806286529),(1526,14093884498192089145375),(1527,139104395993245),(1535,9445746396066401747101),(1537,116556152111160),(1539,9372081014208897974367),(1543,1013427027972497541),(1544,15436611648),(1553,1035945576267300947),(1560,12986944728738600509472),(1566,1148541614467629206),(1570,1966121),(1571,10738720903),(1572,8855256897381701705751),(1574,9371810785588952809630),(1576,314474553190408551085539557407),(1578,140202431144134),(1580,12885426217),(1583,15503851655),(1584,132506655137927),(1586,963870386419851397),(1589,105565330546729),(1591,141302345474196),(1592,314474552120375782775898505247),(1593,15101239501),(1595,122060220809399),(1601,9445818456958840709280),(1608,16175079620),(1614,9297978754048064987190),(1615,88521222651934),(1617,9297978755151536250903),(1619,12885827648),(1623,531488533610242089),(1624,69826773712952),(1626,239480563460393099428661136892216743034526909128130566),(1627,1144014365272825887),(1633,17047617662),(1634,16107618358),(1635,16913399932),(1636,1540282755446382614),(1637,16107864148),(1641,2064501),(1642,9445818456959444811983),(1643,106390158035981836896362576),(1645,53332152868917),(1646,132506654990502),(1648,14429716639),(1649,15101255839),(1654,1148522919883980959),(1659,123709958094993),(1661,2576175540340474259280834415018016),(1666,139102516387987),(1679,14430085255),(1681,2576175539735826751410799204818976),(1684,127008492937426),(1697,1108018014988288207),(1700,130857387704535),(1701,1148550411634622679),(1702,108312969494662),(1705,14295416965),(1710,623995532539951397781544075412),(1719,14362001449),(1720,981902380337037398),(1725,16107700288),(1729,8892402622299001897102),(1731,127008492937429),(1732,314465182133594509959883964448),(1733,15503909072),(1737,2576175539736011340464119670374431),(1738,77380661402830224773333190),(1739,1108018014988132518),(1743,48382874148917),(1751,127008492937366),(1752,14228701316),(1764,1144046262788169902),(1768,9408924974859943542960),(1771,63778587344952),(1773,14020088513050138124341),(1774,123707340349588),(1785,1035950524204638342),(1790,2393564521407059343750801901477910),(1791,2393564522011669832017055712542742),(1795,14429905056),(1800,38388006895680449608409117),(1802,9335178530960543547549),(1805,68725382774839),(1806,531478088048451637),(1807,522470888927928375),(1808,64877696294968),(1814,63777580523575),(1815,93697322468302865973043250),(1818,68725382848567),(1820,55531243241527),(1821,140203236540623),(1822,1153045214430625949),(1825,15503851727),(1826,9445881521099398504670),(1827,96717644530288698296041501),(1828,963878634367729797),(1836,1085491217066762382),(1839,2535595865248236584062326535585824),(1844,1108007568553951367),(1848,1035927981732978822),(1850,140753663434912),(1854,12953313415),(1858,1153054011597365424),(1862,68725987008568),(1874,1153045212618539184),(1876,14295498909),(1881,15033172009),(1885,9408979020804250935458),(1891,10604126238),(1893,16107962464),(1895,17046683689),(1898,17047535742),(1900,15436873824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73410f829304f5 0x11c01082350482 0x8d40e6417f83be 0x23d20f2c0470042) (w 0x37648580dd029a 0x11c07a824d0291 0x3b6402181df10d2 0x259c18a85c91d96)) (q (w 0x25a42538879133a 0x374177895f00ce 0x1d40ef8ac683db 0x257c2e48ed9040b) (w 0x39c102424181ce 0x11c1498298840b 0x9044a7424f84fa 0x77413e41ed83da))) (q (q (w 0x2dc054899d0fe6 0x122120c28d0176 0x364071899d02b2 0x172412080ff01ce) (w 0xaca0f6c95f03da 0x5240f380a30612 0x14c4587802910d2 0x7dc0638b4501c2)) (q (w 0x44423c8a1f1a52 0xf7c230845707ea 0x25a47658ed91b16 0x7b447a80dd00ce) (w 0x96427684ea8147 0x73c0dc8cdd1a46 0xd3c15882c3050a 0xc5c2ec411189c6)))) (q (q (q (w 0x1e44407838f17da 0x5ac08889b10f06 0x2ec07f8103018e 0x2d944014111869e) (w 0x168407d8ddb018e 0x2d040b581498126 0x89c34083150536 0x3b642e0861f0222)) (q (w 0x132c4b386bd1d96 0x28c4a7899d0272 0xba41a7895f0cf6 0x19c4b481ed11ea) (w 0x2d4416340a381ba 0x2dc0e282b281bb 0x73c0db81fc8223 0x7de23d8a6883db))) (q (q (w 0x82120c4e30d21 0x11a134c1ad1ce2 0x9be16b82dd09ae 0xa4c16b81d7043d) (w 0x6b213dca3112de 0x34485427d847e 0x1ae414fc2e905ca 0x19e434c80a30563)) (q (w 0xb0e253813912ce 0x1a6416bc0a30d71 0x129c09c89670cf2 0xbe60518a9e85ef) (w 0x21a40ea8159127d 0x36406f83470fe6 0x11416e82d9018e 0x25840ef86b1051a))))) (q (q (q (q (w 0x53448541d5947e 0x3acc34c81d505f2 0x53415888f4829b 0x259c33c86990146) (w 0x32d20a6c4a70272 0xe3414581d100f6 0xd2c14381f102d2 0x1e0c3cc82ef0d32)) (q (w 0x77c023407b8e86 0x3417882f683a3 0x7c614a841683ab 0x84c02482350599) (w 0x197c3388673052a 0x33e15780cf03be 0x34109c0a3150d 0x77c30789ba8517))) (q (q (w 0x33e35480cf055e 0x226414588f503aa 0x75676c814d12d2 0x3b620f8c0d903e1) (w 0xa56023828b83be 0xa7e47a829f1c35 0x4e44b380a3052a 0xa2c47a4295894e)) (q (w 0x1ab4553428b8586 0x5344b480a3053e 0xa2c253813912ce 0xa5411f88990532) (w 0x19e434c80a3195e 0x4e44b381d51216 0x820a6cecb094e 0xa2e0ee81d584de)))) (q (q (q (w 0x1b9429a841d08c5 0x137c36385e9017e 0x92c1668498817f 0x31da14ac78b1822) (w 0x8a14fc55708f2 0x18040ab402383ba 0x8ce11981cc82af 0x16aa157c1c103f9)) (q (w 0xcd41d883ab0312 0x11cc36880128563 0x4360ed810c8027 0xad628b85090569) (w 0x1a2161c54b19a9 0x4d44e785bd04a2 0x152c1f284450eb2 0x18d412a861480d3))) (q (q (w 0xa0448341359d0a 0x14b414f826884a3 0x29a46488d4d0796 0x1f0c22e83f707c2) (w 0x2de4124429f832e 0xec2124c6011302 0x5402442cd8342 0x114c007c00f0032)) (q (w 0x205c12583931786 0x17b431d40158c02 0x141c007401988b6 0x234641859508a6) (w 0x2d34163408d8342 0x154c00742d98342 0x2b5475242f79252 0x92c16682d903fa)))))) (q (q (q (q (q (w 0x6840468c8305ee 0x1654283812e811b 0x151c00742fd8b2e 0x59417e8551060f) (w 0x1664213800e861f 0x15a218cc71107fa 0xff447d82f70886 0x6b218dc89f0b2e)) (q (w 0xa22118c231046e 0x14620e1c26f0386 0x2a437542378382 0x3cc2dd426f81b2) (w 0xcec11b40f383ba 0x5344a741dd89be 0xa260e086a2846f 0x1a4a05fc0bf001d))) (q (q (w 0x70c0d6431d8512 0x65459141c384f6 0x23e41778dd68643 0x29da191c67f11d6) (w 0x286404381290dfe 0x8fc54a81ad08ae 0x9ec2c182cf0eee 0xc8c073828b13ba)) (q (w 0x4a654386ab11ae 0x4a4033c4cf00cd 0xfdc042829e8253 0x117438a89f90b2e) (w 0xa7e2a688d7059e 0x4bc5c741298252 0x4a609481508647 0x4a41f6899d153d)))) (q (q (q (w 0x65c59182c6865b 0x13c42468ac4858f 0x4a6094832d065f 0x3042196c29d03c5) (w 0x122094c1510252 0x39406d8269038a 0x277419c87768667 0x70413e43358d56)) (q (w 0x275403281f684fb 0x402032c0e1089a 0x1cd441d41f78666 0x65c2a24337993a) (w 0xcd471689988677 0x4a41928bdd0cfa 0x2cc19980fe864b 0xcfe09488d7066a))) (q (q (w 0x118401c8a9507ed 0x7dc19985830346 0xc9419f8065066a 0xa7c09488d700ce) (w 0x3145628bbc8073 0x31671a8a7e80cb 0xa2411541f780ce 0x6b2115c6ad0ace)) (q (w 0x1240e286a304aa 0x235c11580e301b2 0x4a403282ff03ee 0xbfa0fbc2cf0072) (w 0x11a46fe40c5818a 0x9ec06386b915be 0x19f41bb89e704fa 0x3b641db83ed11ae))))) (q (q (q (q (w 0xb3c0fb8065018a 0x304403380390252 0xe60a88039065e 0x196168822f03f9) (w 0x106010804104d1 0x1bd2062ca8711f1 0x9140d64129891a 0x1a5c34d88f883ef)) (q (w 0x19c5438a7e8457 0x11fc18581b0845f 0x23d41818369035a 0x39c0e141b191ae) (w 0x235c12586ad03e2 0x7c40d281ac8387 0x70c1f5824b0046 0x92c38b8023175a))) (q (q (w 0x12c401c822f059e 0x54401c82cf0c2e 0x6964ce8a8682a3 0xe601c81510019) (w 0x31540b68a8d04d9 0x2a1c475415187be 0x70e0a8803882db 0x19c0f8c91d153d)) (q (w 0xee41cb422f8386 0x77c0108047045a 0x235c01c822f048b 0x8bc122816c845f) (w 0x5b601c88d700ce 0x94c23d803d0781 0x1e9c1ef8193187a 0x64e0978598807b)))) (q (q (q (w 0x235c01c803d0681 0x5b60b6822f891a 0x362c02a8c550815 0x5b4129c3df02ae) (w 0xa640e842698072 0x77c4de891906de 0x9140f8426d8c02 0x9a4033803911ae)) (q (w 0x235c12288ea83e3 0x19c543803903e2 0x1b7422d800e83e3 0x153472286690492) (w 0x62134c8170e2a 0x1c0c0da813f047e 0x1aa40ef85b50cd2 0x128200cc7150c02))) (q (q (w 0x5cc0fa81051796 0x208c1a3855110ce 0x934382870319da 0x9245bc863504b6) (w 0x19f4354845d14ca 0x6447987150c02 0x5b40f88269091a 0x9a459888d70072)) (q (w 0xe446b816d03e2 0x235c0678cc48033 0x19c54380190072 0x101c02d800e819f) (w 0x6c202dc6010e2e 0x2f0c02d82ff034e 0x180438b88d71d76 0x6401c80cf0496))))))) (q (q (q (q (q (q (w 0x16e0338a8700ce 0x6402d803d0251 0x23fa00cc03911ae 0x1aa46ca4027804e) (w 0xe412981c2807b 0x76c193823a80b7 0x33e3008a51126a 0x41612a81db008d)) (q (w 0x77c0ee83b91231 0x242456f802f051a 0x19f401c80bd05fe 0xbe02d80670032) (w 0x33146bd82e91805 0xe446b8245123a 0x2172094c05b00ce 0xc741c483d3023e))) (q (q (w 0x24c19b8641019e 0x26d403881e30b3e 0x11a427a86d3141e 0x14c4224883a819f) (w 0x201c42e87b7063a 0x33c36a411f89ea 0x41410f811f0fa6 0x180433e86a904fa)) (q (w 0x247447988f709ea 0x6401c88d7048a 0xbc094805b00ce 0x33c0338e34819f) (w 0x1edc42f40cf805e 0x285a08fc5310a76 0x8ec5d583d30aca 0x167c04986410612)))) (q (q (q (w 0x283c4da807103c6 0x47c486846909ea 0x462038c6a90c02 0x3e41f980b70152) (w 0xf4c063816b088e 0x2da425681910aea 0x47c03887bd0fa6 0x1aa413e8105043e)) (q (w 0x55c23484f50c02 0x242434c824511d6 0xe446b802f019e 0x16c03380190cfa) (w 0x3402d82370252 0x1c6117802f8032 0x2fe38a8109017d 0x3c22d8acb07f1))) (q (q (w 0x205c38a80bf0722 0x235c0388601017f 0xbc00c80390d52 0x23c2017cccb0033) (w 0x235c1364071950e 0x1c4067c039005e 0x94c4ce40718032 0x1c601c802f00e2)) (q (w 0x251c01e829916e5 0x180435485550f6e 0x71a01ec715102e 0x117407583f70fce) (w 0xf443280cf11e2 0x9a400a893d120e 0x235c038802f0e2a 0xaba00ac0190072))))) (q (q (q (q (w 0x24641b7896f0532 0x24f201ec28d03be 0x23c4174805b095e 0xe400a802f007a) (w 0x241a01ec01911ae 0x6400a803d001a 0x6405f899c8033 0x54017860100b6)) (q (w 0x5646b80390d52 0x1e8c71e4019988a 0x3c44b9402f9086 0x542e480190f16) (w 0x16e13c8d4a807b 0x212c38b81951611 0x69c4864071921e 0x33e00688ea817f))) (q (q (w 0x52084c0e705bd 0x23dc02d81198f16 0x16e00a85c90032 0xbcc02d819b0d71) (w 0x19c00a85c90cfa 0xbc440a807080b7 0x243c1b280e9007a 0x185c46b88f7017e)) (q (w 0x542e485c50032 0x19c0fd805b00ce 0x254201ec0150cfa 0xf4246811904d2) (w 0x6400a88d70b92 0xf6006890c8033 0x362a02dc3151651 0x100c17f406788c2)))) (q (q (q (w 0x6410d801480e3 0xbbc17288ea802b 0x130c5db8a688033 0x2fe23980e71aa6) (w 0x1c1c074c50d001d 0x4663558ab9092a 0x2a5208fc1850029 0x10641768a691532)) (q (w 0x3572094c8d70e56 0x4a4315829108fa 0x12f42cd8a690c92 0x11cc355861b1cd2) (w 0x4a646b84e30232 0x29fc063817702cd 0x1aac1868c1113ce 0x47c08c8a350456))) (q (q (w 0x46646b80151db2 0x27414a80db0091 0x2a84107830d1cd2 0x11cc35581190706) (w 0x4a446b811f002a 0x541318015023e 0x5204ec0151b0e 0x5400b809d0926)) (q (w 0x2e605c8048813b 0x4da08cc151059d 0x5208fc7930b42 0x15742ab800f0c3e) (w 0x1eea04ec119013a 0x5c442f4119862a 0xdd2094c13d107a 0x387209bc8d70312)))))) (q (q (q (q (q (w 0x604670413d8d2a 0x87c14982da827f 0x212a0a8c8d706da 0xa0c4b04167816a) (w 0x5c6419838e82db 0x2c8c2bf80830091 0x61622e8b8e8107 0x43a0cdc9d71459)) (q (w 0x43e23c85db0cc2 0xf5c20f82c3001d 0x13d448a41a78e36 0x6d648381b19216) (w 0x70e4c584f51291 0x7764bd84f51285 0x7c6023822d0399 0x43e070810f0645))) (q (q (w 0x7d628f850f001d 0xfe20fdcb99001d 0x176c007420f8b12 0x235c10f422f898a) (w 0x91646b8534843f 0x23ba124c8d70781 0x235c281425391ae 0x9a646b8a9484c7)) (q (w 0x1a8a136c8d71115 0x235c1bc427991ae 0xa0e46b88a484f7 0x212144c8d70671) (w 0x235c534408591ae 0x48e46b81228527 0x93a0ecc8d703b1 0x235c032424f91ae)))) (q (q (q (w 0x5fe46b817e80cb 0x2fa14ac8d70531 0x9a452040bf91ae 0x9a638d841f0a46) (w 0xe7214cc08507ed 0x26c003429f87be 0xa6c003c287012a 0x200c0e987830e86)) (q (w 0xaac5af8b1702de 0xb8c1438313069e 0x1a204ac6850d4a 0x8fc31c40698c06) (w 0x75c0a886150bda 0x1acc10380e1049e 0x39c19480748137 0x28da03ac3df0d5e))) (q (q (w 0x38bc36d4151889e 0x73c4078cdd0f06 0xf7c3578b611366 0x3a11fc3550d42) (w 0xc4c0f542ab8a22 0xa0e14184c283d7 0x218443280a110b9 0x23e4001897a855f)) (q (w 0x250c050897a8587 0x196425242d192fa 0x13e097804e85bf 0x1c8422e830f0635) (w 0x7346328d5285c7 0x397c39f41cd8562 0x2e5411886368563 0x8c638b824b0c02))))) (q (q (q (q (w 0xbb635881df03a9 0x40c05cc0ab0171 0x3fc14580b885e7 0x11841e683f88617) (w 0xc3e38c830e861b 0x88a15ec60d0579 0x372111c68509fe 0x5bc07a431b8316)) (q (w 0x67e0cf80dc863b 0x1b8c3038b790771 0xc965de897a8647 0xc9e428803b1089) (w 0x2422194c6af1761 0x9444a5432f8502 0xcbe197895a84a3 0x129c22f803b131d))) (q (q (w 0xcd62bb895c8667 0xcde479809d1201 0xce64be809d12a5 0xcfe433809d10ed) (w 0xd0648b809d1211 0xd0e4a7809d12d1 0x3a2076c0ed11fd 0x5b442540e98a3a)) (q (w 0xcbc4a7434592f6 0x946128893e865f 0xd263d3812f1b15 0xd2e4ba809d12a1) (w 0x2632044c71b0111 0x25221a9c959013a 0x171c1a54357802e 0x18342b1435b92b2)))) (q (q (q (w 0xdcc027435d9c76 0xd8e00b8940809f 0xbda1b2c5c90695 0x21120b2c2fd02ca) (w 0x253217bc853013a 0xdcc00742fd802a 0x12c4484436986ba 0x5c478436b929e)) (q (w 0x17041a5436d91e6 0xe4428382aa86df 0x1bd448442ab8e12 0x31841e6804886e3) (w 0x27d417143759922 0x3dc6cb827685c7 0x3740ea89590fd2 0xde60ef86b1040a))) (q (q (w 0xde44b0801712a5 0x1fa40158c9086f7 0x840ea823712b2 0xe0635881df040a) (w 0x286c42583c50445 0x166c16387531922 0xe044b0894312f2 0x4d2111c2bf06f6)) (q (w 0x1c6c22e822f0bd2 0x25e407386b3011e 0x54192897b12c2 0x243a047c37b0702) (w 0xe040f989610ea6 0x88c17580e705de 0x8144a8408f811e 0x23c2e38617059e)))))))) (q (q (q (q (q (q (q (w 0x1d3450480a4811f 0x1f140de80c713be 0x134415182a501f6 0x1a0470d822702d6) (w 0x3c40b895d069e 0xf341ed807f062a 0xdd414380b91212 0x31843a98c911482)) (q (w 0x8dc4a888f3123a 0x187c240808f0cfe 0x32c0a58a6080ff 0x361c138815100aa) (w 0x1fa052c09d09a6 0x8dc0dd895b05d6 0x1fe047861f014a 0x121432a87ff0dad))) (q (q (w 0xa8c152859d0b42 0xd3c70d8227014b 0xdc414386bd062a 0x2544479893d12ba) (w 0x54482867f046e 0x4d613882d68197 0x54482867f0196 0xcba065c08f00fe)) (q (w 0x1b611b895b00da 0x241433f80cb026a 0x1fe047807f002a 0xb94175827111e9) (w 0x259203fc08f00fe 0x1fe03f89590692 0x386a065c24d1cb1 0x1af41138315014a)))) (q (q (q (w 0xd3c17282870cfe 0xc4c12d846c814b 0x28d41a28269013e 0x5c4878943014a) (w 0x25e411588f90ea6 0x258419c895312d6 0x1fe047867f00fe 0x185c765834912a1)) (q (w 0xc84024408f8b8e 0x29608080db01ca 0x171c4b5808f00fd 0x8cc046407f80fe) (w 0x92c3908b4d059a 0x148c1848580811b 0x94c176408f8096 0x3d40658114826b))) (q (q (w 0x4d40a9885d00de 0x127c32b865b021a 0x2c23b800f0a0e 0xdd464880b907b6) (w 0x318422e8a410c3e 0xec013831505de 0x3d2005c07f029a 0xc54415887302e6)) (q (w 0x23f44c5819f0636 0x1fc0a6803b0016 0x3534648400b85de 0xbb407180d90042) (w 0x2c4a483fb03be 0x1fc0a6848d094e 0xbb406c83748017 0x23aa09ac14d022b))))) (q (q (q (q (w 0x1bc40a68135011a 0x23f416c8912826b 0x2cc209ac14d026a 0x4d44a483fb0282) (w 0x53424684a70016 0x1ec069400b80fe 0x21bc2d08ddb1006 0xc5402f867f10d6)) (q (w 0x62c123837480f7 0x2d04049807b01a7 0xc54495822709ce 0x1fc0a6867f0d7a) (w 0x26a209ac34f05ca 0x27142598783101e 0x34c6518c070ede 0x318452080b907a6))) (q (q (w 0xafc3788699094e 0x4d41a7803b05ca 0x217a09ac07f029a 0x31843a980b901a6) (w 0x4d404689151256 0xec00586f1029a 0x1c940b2408d80fe 0x4d60c586f10706)) (q (w 0x262c4958873015a 0x1fc0a6803b011a 0x62c0a4408d8016 0x89c43284e71682) (w 0x19fc35e892b062a 0x5061a782e5091a 0x71c075818b0471 0x1c6c22e8a41005e)))) (q (q (q (w 0x1234253814105fe 0x2cc2017c07f029a 0x25244a0802f0ea6 0x1234253800b011a) (w 0x294a005c07f029a 0xc6c413886b04c2 0x185c66285c7033e 0x331c03f814d05de)) (q (w 0xbe03f803b0c2e 0x4d4113807b1681 0x19fc35e892b062a 0xbbc03f803b029a) (w 0x185c0178cc7069e 0x1892017c07f0076 0x26fc1e6807b89fa 0x11c11688bb01ee))) (q (q (w 0x67c01080dd03aa 0x23635881df05b2 0x188405c81e103c9 0x53404688eb169a) (w 0x8a44fb408d8c2e 0x185c0c58ca7169a 0x3b1c017807f029a 0x4d44958cc6826b)) (q (w 0x1fc01d802f011a 0x185c665800b0c2e 0x1fc0a6848d0016 0x117430f88fa8017) (w 0x45448087150c02 0x303c12f402f85fa 0x77c0f982bd0042 0xbc4c688fd011b)))))) (q (q (q (q (q (w 0x2e4069402f85fa 0x1bc06540d398c2 0x196c0b9810d105e 0x21dc24f82010cae) (w 0x96440b85070666 0x187c05c83db001e 0x123417e8c611482 0x123417e80d305de)) (q (w 0x2c17e803b005e 0x1be03f814d091a 0x32e53083cd041d 0x59406582fb0201) (w 0x123417e80d38316 0x33da086c07f029a 0x14541f7882b0afa 0x282410088a702e6))) (q (q (w 0xbbc0868c4910e6 0x1a640178287057e 0x1bc4c58315131a 0x123400582fd0076) (w 0x3312017c07f029a 0x234661406f8c2e 0x23630b848d05fa 0x1dcc2ea87930729)) (q (w 0x2e427381e107c6 0x32c17d80fb0126 0x62c0278165114e 0x185c18a85c705de) (w 0x33dc2288306809f 0x5cc28a83ef104e 0x21ac0758201114e 0x331c2e38cc3009e)))) (q (q (q (w 0x1bc30b82ef0076 0xbc24682fd011a 0xbe03f814d0016 0x3a027c1a1061d) (w 0x187c48b83db102e 0x123417e87531482 0x330c0278d7a811b 0x53424682fd009f)) (q (w 0xbc046804e8197 0x534246800b05fa 0xfc2dc400b80fe 0x3ac432402f83c2) (w 0x129c0cb818b0942 0x24c07e403f891a 0x24bc1f5404f8536 0x1c5415583f70646))) (q (q (w 0x25f4167845d0c3e 0xb1c436884b063a 0x5342788bbd0636 0x2c192831505de) (w 0x13a046c07f094e 0x21b4113818b05f6 0x129c192892b069e 0x24bc6f9404f91f2)) (q (w 0xaa4027897d0556 0x2ef422e861f07ee 0x534253800b09e2 0x2c04682cf00fe) (w 0x24ac187897c809f 0x40447c82fb10da 0x243c0d08b4d05b2 0x2c2788325009e))))) (q (q (q (q (w 0x2e03f84a7029a 0x23cc4a885c706f1 0xfd41e68054809f 0x13c046c3df09a6) (w 0x6a405c89dc809f 0x19fc54b804e81d7 0x13e17785a50016 0xa9207dc6770015)) (q (w 0x17633f82a300ba 0x121a086cd9f009d 0x45634085a10ae2 0x3c409ac5c706a5) (w 0x1a078c95112ba 0x2dbc3c889b102d2 0x51c07883471c8e 0xa1c177805f0cfe))) (q (q (w 0x3c6189817d0d36 0xd4c0fe827301f9 0x73c0638093036e 0x282408980810b8e) (w 0x3c419f834d042a 0x19fc092817d0626 0xe0c2d2800b0ad6 0x13c34d828705de)) (q (w 0x962078c08d12a2 0xfbc515866f1c76 0x2344ae80f105ee 0xd745cd800e81e3) (w 0x2440e78211068e 0x1aa4027869b0ad6 0x55c05c86010c3e 0x1694005817d024a)))) (q (q (q (w 0x10b408f80808123 0x13ec048833f069a 0xbbc2d2800b0cfe 0x171c1a9895d050e) (w 0x2344a880f112b6 0xf6c6c14081809e 0x3f46b8815f02c6 0x18041b4818106e6)) (q (w 0x5dc1a684208123 0x20417b8091067e 0xd4c0ab861f0172 0x3c44ad83150b8e) (w 0x2c33f895d12a2 0xa1c17784810b4a 0x2a5c046804f0d36 0xbbc2d2800b0cfe))) (q (q (w 0xcc4d880068103 0x82c58f82e70f22 0x5f4189885703d6 0xa1c177805f0cfe) (w 0x317a003c34f0d36 0x19bc12c824906c2 0x28ac682832b0cca 0xce4ad832707de)) (q (w 0xc5411381150545 0x4344a880070066 0xbbc2d2800b0cfe 0xd3c046869b050e) (w 0x13c70f804f0102 0xce2d2800b0cfe 0x13e019808d0439 0x6b2040ccdb0015))))))) (q (q (q (q (q (q (w 0x246125823101aa 0x13a078c1951d51 0x13e2d2800b19b6 0x3dc1dc8d4d00f5) (w 0x75411680d901c6 0x1aa4023802101ba 0x1ee48b8baf11d6 0x1ec0bf80911989)) (q (w 0xec019804f0902 0xcdc0bf834080f7 0x13e019804f00f6 0xbca03dc5a50101) (w 0x9dc12f40819cfa 0x2d46bd81d519ba 0x1ac43fc83b3107a 0x24545d788eb0592))) (q (q (w 0x14e401d84cd0d2a 0x1ec2d2800b009e 0x5ac04040918066 0x20ec708826710ba) (w 0x14e4266817f01e2 0x1ec2d2800b009e 0xec03d80270122 0xcc0468908804f)) (q (w 0x654052407b804e 0x6dc03080108123 0x3c44228b2b0b8e 0x1af403d808d12a2) (w 0x9c02785a50016 0x6b2030c28705ca 0x92c38e8137039a 0x2060c48080814b)))) (q (q (q (w 0x25444ad80a50419 0xafc030807b011a 0x13e013804f0de2 0x18648480eb11d5) (w 0x23403dc17f11e5 0xcc013804f00c2 0x2c2b581a4804f 0x2532019c0270b4a)) (q (w 0x1a6c17280151c42 0xabc11f885e809f 0x102c23c8a1f01c2 0xafc00a856b0cfe) (w 0x186253828705ca 0x300c052c4cf1995 0x1a6c172804f00c2 0xd2c2678a6e809f))) (q (q (w 0x1a6c1728015129a 0x2c0138033094e 0x50c42140618b4a 0x241c01888570612) (w 0x139460184cf10ca 0x287c69480e10296 0x15ac0a8840b08f2 0x1ddc34d82e5002a)) (q (w 0xfd46d8802507ee 0x2c013803307be 0x2a1a012c0610b4a 0x16940058025014a) (w 0x4745544025804e 0x119410f8d490812 0x92c11a83a11b92 0x840d681db0736))))) (q (q (q (q (w 0x40c0158321033a 0x1ddc1fb83f51b62 0xcc56683df06ce 0x1694005856b004a) (w 0x245a012c027002a 0x54385894d1c3a 0xce54f89088063 0x2a030ca9f04e9)) (q (w 0xc601385a50062 0x1ec4052c32d0db1 0x241c0da82c90ff2 0x14e47468a9f0032) (w 0x267400a870b0cfe 0x1af42d2800b0ad6 0xcc018802705fe 0x15ac4ce80150e16))) (q (q (w 0x18401385a50016 0x15ac4ce80150e16 0xc601385a50016 0x9c00a817f1201) (w 0x292019c031004a 0x13d433f8a0f136a 0xd430e842e80c3 0x335c39e81990412)) (q (w 0x1ef43e988091992 0xc0c01aca0d00c2 0x5438582ff0d7a 0x11a429c856b133a) (w 0x5fc3f188f1031a 0x9401385a50016 0xc403d80330062 0x81c0fd4031804a)))) (q (q (q (w 0x11fc514403381c2 0x7dc19081f90596 0xcc42e853d0cc6 0x133c1e2802b088e) (w 0xcdc1fa8a8d07ee 0xf7c6d888f1120a 0xc42538329040a 0x2c0138015004a)) (q (w 0x3ec48740258b4a 0x151c42a4027804a 0xb3c155861f0722 0x130411b8ed50b82) (w 0x28d401d8027004a 0x32a013c03b004a 0x9c1c182370ea6 0xdbc19c402799b6))) (q (q (w 0x3fa013c025004e 0x97c18540318172 0x29fc76a86ad0552 0x3a32013c027004a) (w 0x125c07e40618032 0x3340c582fb0b26 0xaa4648861f08ba 0x24ac16789e70b82)) (q (w 0x9c03082370016 0x1ee0128a7f004a 0x336c42e8e111075 0x1d4c16740a5899a) (w 0x20407880a5046e 0x28d4013802500f6 0x304203dc03b004a 0x82040c0250cee)))))) (q (q (q (q (q (w 0x3fc055825703e2 0x9415f82a904be 0x3d44f340a580f6 0xc6c08c80a505de) (w 0x5ac0408237058e 0x1ec013802501ba 0xaa412f80308103 0x212c2e180110046)) (q (w 0x3c406e816b04ce 0xb6411b84cd0a72 0x1ec01380250102 0x17ec012803b146a) (w 0x29e44804027804a 0x940138039129a 0x8dc24681308063 0x18601380610016))) (q (q (w 0x170c4a4871b1ce9 0x9d45618139007e 0xbfc19280bd01da 0x9c012801900c2) (w 0x133401280c4807f 0x78c14e8e8c80c3 0xbd43fc87b10db2 0xc0c040c46900f7)) (q (w 0x14e40308cdb11e2 0x1b4c013867f099a 0x262018c0310d7a 0x2c11b848d0ea6) (w 0xc601f80270062 0x2f40768cdb04a1 0x9c01f83830062 0x9c01c8ed48063)))) (q (q (q (w 0x2a7c487403f804a 0x6c40404061899a 0x1af4369867f120e 0x2a7c29c84cd0ad6) (w 0x941f684cd00c2 0x2192030c03f004e 0xb1c20284a1063a 0x123459882ef062a)) (q (w 0xc40138061046e 0x17040df4061807e 0x9403082ff064a 0x14e401a4061804e) (w 0x308c0ee818d099a 0x941f6800b1286 0xfc35e86d3004e 0x2c01381308017))) (q (q (w 0x11a427a807a806b 0x19fc2668539006a 0xd6005803f0d7a 0x2c03085c30961) (w 0x1aa005c035046e 0x2c17f83250b86 0x9c01c803100c2 0x7b458b400b804a)) (q (w 0xb9435e867f00b6 0x17ea013c315050e 0x2122005c0250016 0x942398a351456) (w 0xc62e089410016 0xc44bd8a251285 0x1c00580250662 0xd600c800b094e))))) (q (q (q (q (w 0xbe201cc0251469 0x2c012809d0eae 0x945f782ce807f 0x170401c803f1092) (w 0xd400584a700fe 0x7403c84d080b7 0x74c06482e7013e 0x854504816f176a)) (q (w 0x19fc02d8313063e 0x9404e875700be 0x1fc1a782870032 0x7600584a7006a) (w 0x146c5f7810f10e5 0x273c042818480b7 0x3b6402d8831109e 0x1fc2e180250072))) (q (q (w 0x16e2ec800b094e 0xd5c15d818b0111 0x18600b84a710ca 0x20ac26282b5031d) (w 0x1dbc13480c710e6 0x11b44d8817904b6 0x56c04f877105ce 0x19fc01c803f00c2)) (q (w 0x2c253807f0b86 0xd400e805b0626 0x94608802514fe 0x28b4402805c803b) (w 0xc540e985a9012e 0x2a1201ac34f050e 0x21b4425816701c2 0x2184003803505a2)))) (q (q (q (w 0x129c33f80a1074e 0x94005809d0eae 0xd600e86d30032 0x1eaa01cc3630015) (w 0x12e40b984bb0506 0xfdc1128593096a 0xc54005802508ba 0x2ffc0c9403f832e)) (q (w 0x2740cb803f0e4a 0x13b442486d30016 0xe4000825b004e 0x17041a7805f0426) (w 0xe600584a700fe 0x8543c885a90335 0x2743ab8039085a 0x1fc1a78315004a))) (q (q (w 0x61201cc00b094e 0x3bc4e7820702aa 0xaec432884306ae 0x279a01fc017094e) (w 0x16e0058025030a 0x269c1e38bff109d 0x13b402d872510e6 0xfc000825b004e)) (q (w 0x1b4c04e805f0bb2 0x2c253807f0b86 0x13b404a40018426 0xd5c4a2818b030a) (w 0x5c000816110ca 0x170c35e805f0426 0xe400584a700fe 0x29fc00e8019006a))))))))) (q (q (q (q (q (q (q (q (w 0x3b540128c11004a 0x6005809d004a 0x4e005868d0025 0x31c27481270061) (w 0x40c07f8b4102d6 0x28340498773099e 0x6dc5a3877b0efa 0x92c02381ad039e)) (q (w 0x1d5c33f85c3015a 0xb941c18025013a 0x14f41aa800b050e 0x76048800a8033) (w 0x212c009812b1285 0x9429e801912f6 0xd9c4f3801d05ca 0x4e000800b004a))) (q (q (w 0x184c023824b04d5 0xd545b0853d039e 0x1d5c172801d050e 0x279c012800b013a) (w 0x4c012800b06ce 0x2740128ed50002 0x1d4c76c40138016 0x1fc2e180ad004a)) (q (w 0x4c1c1800b094e 0x60128a7f0002 0x4e41e813d1085 0x1acc01984570135) (w 0x45c14980508033 0x3fc15f80a70162 0x76000800b01ce 0x9400988571821)))) (q (q (q (w 0x2c35980bf003a 0x644f340138002 0x4005809d004a 0x4e0128013059e) (w 0x4c48580a3063d 0x18d42c384ee8027 0xa421182cf0f5e 0x2a341fc81d715b2)) (q (w 0x4bc70381d501fe 0x274012822f0516 0x435980e70bb6 0x129c2b5807f0b82) (w 0x4e00980198016 0xd4c4b482c5153d 0x25f41a085c30032 0x2743ab84a70026))) (q (q (w 0x2e2a009c00b004a 0x21c0d782db073e 0x93c0d686db03ae 0xd9c359824b02a2) (w 0x8c07380ff1c0e 0x404e8025059e 0x600c80130016 0x29841f884390295)) (q (w 0x2e1ef8d87079a 0x25aa009c3311285 0xfdc21c86db0d5e 0x172404e83e1097e) (w 0x6607280010b8a 0x172423983e912d5 0x7607280010b8a 0x19740cb81810031))))) (q (q (q (q (w 0x39408080ff003a 0x172c161897c8033 0x25ca00ec0010b8a 0xfdc4af88f7009e) (w 0x27400e83df0016 0x25f2011c0010b92 0xbc4009c9610026 0xcc44a040258002)) (q (w 0x129c178834b12be 0x1b42013c0010b92 0x8c013868d08e6 0x414f878a8047) (w 0x3fc06d80490046 0x1c42540278032 0x129c4b0897d11f2 0x38407f4007813a))) (q (q (w 0x152013c0270053 0x171404e80250046 0x400c80270172 0x9614f80548047) (w 0xa1c189816f16dd 0x740b6884b06a2 0x19fc436897d11f2 0x9400085c505e2)) (q (w 0x6404e80230ad6 0xca00cc0270126 0x7635783df151a 0x42e2813f000e) (w 0x2003c01919c6 0x10e436d40198f16 0x641ef8daf07ee 0x943c54023813a)))) (q (q (q (w 0x1acc000822f1a3e 0xf7c546402581ce 0x9401180330032 0x243400380e70d66) (w 0xd62003c0010b92 0x9b436d837f07a2 0x1abc00480e509a6 0x354c00f400987be)) (q (w 0x7e07382bf08e6 0x14f41aa84cf1385 0x21ac4a080c702ea 0x209c47b834b12be) (w 0x27ac22384610db6 0x24024800b1b16 0x643578acd07be 0x172404e84a705e2))) (q (q (w 0x1c00085cb0022 0xc641388be48017 0x29f4390845d0a96 0x1d400940238342) (w 0x44011800b003e 0x417885cb0b8a 0x62003c007013a 0x16ba003c007003a)) (q (w 0x4b2005ca930246 0x4600085c9000e 0x42e4800712a1 0x4415089728027) (w 0x6600980010b92 0x243200ec715149d 0x25d4001892b05c6 0x117405c8053003a)))))) (q (q (q (q (q (w 0x172c622878b18c2 0x172400889730b8a 0x6411b80130002 0x2c4244003800e) (w 0x14c00e8975063a 0x117402180b910d6 0xc54622878b18c2 0xc47b84b1121a)) (q (w 0x25cc0098019046e 0x172c00382f10022 0x2542001c0010b92 0x543858941055a) (w 0xbc400385c90006 0x39c12040018002 0x419e8e148007 0x1634339827e800f))) (q (q (w 0x2e00080c1067a 0x30429082df000d 0x2bc15c40078002 0xa008c0010522) (w 0xe00086b30176 0x2422009c53d02b9 0x72a00cc001001a 0x133429c83050d7a)) (q (w 0x7e00082b8803b 0xaca011c001056d 0x406040258002 0xc600080a8804f) (w 0x30a019c001016d 0x426f40358002 0xfe00084e28073 0xa3a021c0010519)))) (q (q (q (w 0x4275404f8002 0x14e0008a5a80a3 0x14a202dc00106ed 0x4297405d8002) (w 0x1ae000824480c3 0x15ba03ac0010ad9 0x42d640798002 0x1fe00085d280f7)) (q (w 0x17d2040c00104c5 0x430540858002 0x226000861a810f 0x1912048c001029d) (w 0x434840938002 0x25e0008120812b 0x1aea04cc00104f1 0x452e409b8002))) (q (q (w 0x2860008216813f 0x41a052c00104f5 0x41af40a78002 0x2ae00086e08153) (w 0xc42057c0010dd5 0x414440b18002 0x2de00081fe816b 0x1bba039c00100e5)) (q (w 0x40d540b98002 0x3060008610817f 0x4ca061c00109b5 0x405940c58002) (w 0x2ee00080ba8167 0x32064c0010821 0x4026400d8002 0x32e000823a809b))))) (q (q (q (q (w 0x712022c0010089 0x400d40cd8002 0x36600081d88037 0x18a06ec0010381) (w 0x413240638002 0x3ae000811081c7 0x9ba077c0010675 0x413e40f18002)) (q (w 0x35e00080d681eb 0x562079c00101e5 0x401e40f78002 0x33e00080ce807b) (w 0x3f2000c0010211 0x1d417d80490062 0x5bc69140fb988e 0x3f634184ff062e))) (q (q (w 0x25a2080c04f043d 0xd0a083c015091a 0x133c0514109829a 0x43e0068906821b) (w 0x11cc3168c5f0bf5 0x2c5448007017e 0x1e29080270126 0x2e048815101d1)) (q (w 0x24e048815103e9 0x22414987b30371 0x2fe35e803f0026 0x2174418867b0855) (w 0x13b434a80bf10d6 0x32745af40bf8122 0x1522088c2e919a6 0x2172089c6f1196e)))) (q (q (q (w 0x1fe44eb811305d2 0x136404380bf0222 0x1a540948d5d0922 0x13b405d8473007e) (w 0xa4c3d940bf8122 0x20244da80d70112 0x217c043867b1366 0x124426c890d019e)) (q (w 0x1af40498d5d017e 0x2ec239803f00e6 0xfc282800b0122 0x2466a1800e8017) (w 0x254c12180970196 0x170442283090c3e 0xfc35e84d50026 0x5dc4a8867b0176))) (q (q (w 0xdc0558d4c8127 0x1dc18481ad07f2 0x1640f3824d08c2 0x3d40638c650346) (w 0x35bc30f80ff0206 0x5dc0498073000e 0x228c1a782e90176 0x23cc484895910ce)) (q (w 0x1e34a86f10016 0x23d448580a3179d 0x1e34a800712be 0x250c075800900a9) (w 0x4c2e485c10612 0x5dc4a086f10d7a 0x92005c93f10ca 0x4140628b0f00d6))))))) (q (q (q (q (q (q (w 0x86c2e089430012 0x23c4174800b1296 0x2504483893d1292 0x1e34a86f1000e) (w 0x312004c0bb0051 0x2e07f877707c2 0xb2004c00901c2 0xbec02b80cd079a)) (q (w 0x3fc07a8181030e 0x4e05d861f01f6 0x24f44ac89510b92 0xa003c0070012) (w 0x39c00540038de2 0x33400f40038006 0x1a004c03f006a 0x1ac42f740038006))) (q (q (w 0xfc07b87e9015e 0x25442e480bb12a2 0xe0038003127a 0x39406d80890091) (w 0x185c66580bb01fe 0xe001811b0006 0xc33e810d1961 0xcc1498776800f)) (q (w 0x68a005c0ff0062 0x41407080cd0132 0x2c6d887770206 0x23f453f806707be) (w 0x12040038c6b05d2 0xba403740298006 0x1e0148007005b 0xc2403981b51b25)))) (q (q (q (w 0x12406680eb0136 0x217c0b580e501b6 0x242c09f808301fe 0x243434384810166) (w 0xc48685c9021a 0x1ddc0814029800e 0x19c1ef80e10346 0x12046bd8c110016)) (q (w 0x1e00180070052 0x3fc01880330091 0x87a014c0f301ce 0x21c012830101ba) (w 0x9607580490062 0x43434a8caf0051 0xc600380030cfa 0xc448685c90051))) (q (q (w 0x2b7c4cd4007800e 0x1c484899d0e16 0xe37880030902 0xa003c0cd0091) (w 0x39c04a4003801a 0x6fc18280728063 0xf740244033921a 0xfdc02880a904b2)) (q (w 0x2f3a01ac61f14c2 0x1a7c2538275133a 0xcc039803b0006 0x240c00740378006) (w 0xdc1828bde80ab 0x13c05340578006 0x41407a806b043e 0x3d40808080809f))))) (q (q (q (q (w 0x4c42f4059820a 0x16441e84fb047a 0x1af42668305121e 0x33416a40678006) (w 0x327c04c822101f2 0xb046ff406f8166 0x14e434f8e1b19f6 0x1f431f4077899a)) (q (w 0x5ec40e824d08c2 0x1bc41e807702d6 0x11a40a2810510be 0xc144878907036a) (w 0x1c9c03386d30006 0x244a033c6f10da6 0xc01b8067060a 0x2f4098403780ae))) (q (q (w 0x3343e340578076 0x1ac406282dd003e 0x15c192804503be 0x129c076803b0086) (w 0xc0398039017a 0x9540234057806e 0x10c040804783ae 0x7a44a088f700cf)) (q (w 0x25c447b88490036 0x19e429c8b430b82 0x122037c6bd099a 0x11435880f701e2) (w 0xfc4b588f7008b 0x19c02c88f880ef 0x77c030891880cf 0x1f641d884b0086)))) (q (q (q (w 0x19c4bc804511f9 0x1b4c01f80bb00fa 0x133433c85391686 0x1f440c840458d7a) (w 0x23dc4a082c90036 0x19e29c869f12d6 0x2640c080cd03dd 0xc0c48f810510ba)) (q (w 0x1af4369869f11f2 0x1b52040c0b3099a 0x64467d8a8f070a 0x14e434f894303ba) (w 0x20e33c84cd0da6 0x1f1c043c0cd0041 0x1f4416e81910113 0x20c16481df0d62))) (q (q (w 0x14e434f80430036 0x72033c4cd00ce 0x7633c80670102 0xb2400d87d11861) (w 0x744bc88fd0386 0x1b4c29c869f008a 0x22ea00ec06f099a 0x77c35882dd010e)) (q (w 0x23ac0218bdf121e 0xdc0018057003a 0xde53180e8803b 0x242022c665093e) (w 0x127433784750792 0x11401b805180a2 0x11601d8072806f 0x7425380710006)))))) (q (q (q (q (q (w 0x4ec53040578006 0x133400140679646 0x1bc33c8ac080df 0x7602b801d18b2) (w 0x7202bc05d0391 0x4b44b9401d801a 0xc25385c700bb 0x171c019406f803a)) (q (w 0x1da038c01d0006 0x1c400e85c70b86 0x241a038c01d0b96 0x6cc0194077860a) (w 0x129c4ce403380ee 0x2b2430c8a7480ef 0x24344a088f70036 0x171c01985390d3e))) (q (q (w 0xc037807100ee 0xf200ec00d003a 0x740a640338b8e 0xa644fc40038006) (w 0x28200ec71b08ba 0x7414a854b056a 0xc38d878b04d2 0x762d2895112e2)) (q (w 0x22c18481cf1b11 0x294025853102d6 0xad442a81a70b32 0x1c6c20f85e100d2) (w 0xc140890d05d2 0x25444b8801d12d6 0x2d451182b4803b 0x1bc40318031014a)))) (q (q (q (w 0x1acc001871b0072 0x25cc4a8801d11ee 0x129c02e401d92e2 0x36c003401d803a) (w 0xfdc00583e10082 0x1714003c01708ba 0x25444b882bf0b4a 0x9c44b5400b8006)) (q (w 0x25c4001800b0063 0x1714014400b92a2 0x25c400180310083 0x2e4a8800b11ee) (w 0xc74435818b0205 0xf43978849062e 0x12344a080bb0006 0x7400580318006))) (q (q (w 0x13b4628886a80d3 0x3646ee831700df 0xba439788f71092 0x19e401e80bb00d2) (w 0xc2468941003a 0x5c0dd400b8016 0x740608958803b 0x1a600b8844803b)) (q (w 0x173c2a1810b09a1 0x27c40b8850109e6 0xc5c0b78e351a46 0x1a5402f856b00d2) (w 0x1af41a784810cf6 0x219a02fc0030e5e 0x1a600180170026 0x17c034801712b1))))) (q (q (q (q (w 0x2c15f801d00e6 0x5e00585c90006 0x243f480bb01fd 0x1204001836d0086) (w 0x5e00580170b92 0x134007858b0091 0x107c01c804b01d6 0x954134401d8e36)) (q (w 0x25e200ec01d00d6 0xc2e0801d0692 0x256200ec0730016 0x172400e403980da) (w 0xc2b580390016 0x1e1388006803b 0x1a01cc003057e 0x12e00180078052))) (q (q (w 0x13fc081816b1641 0x3184250825d0172 0xd3c2e084f101de 0x2c33d83830006) (w 0x3343f4404d927a 0x1ac40ef802103aa 0x1341fd85c109e2 0x2c001856b0096)) (q (w 0x213a010c01d002e 0x21cc4a480fd01de 0x23f2025c00319c6 0x844ac804b0052) (w 0x2c2e4801d002e 0x2c2e48038802f 0x5c00689130032 0x9c4020890e803b)))) (q (q (q (w 0x34489801d11d6 0x5e00b80190006 0x9200cc3db001d 0x1acc0008063189a) (w 0x1a000c00d01e6 0x1e00b800305a6 0x15ac0038adf06d5 0x23f2003c003002e)) (q (w 0x338c000891305d2 0x5c16986f1001a 0x600389590006 0x11741fb8c730031) (w 0x5e06189e7000f 0x199427680511095 0x6e406b89cb063a 0x1fe43c182a7050a))) (q (q (w 0x5c5e084f9101e 0xec05d80730d7a 0xc24680ef007e 0xc5c04782fe8033) (w 0x79c3c88e4907a2 0x150427c80d107f2 0x1284432845d02de 0x3bc25382bf0032)) (q (w 0xc7200cc003091a 0x1cc03e801d862e 0xfc01d80bb002e 0x5e00180ef0706) (w 0x77c021808905b9 0x5c27883fb0d62 0x1234253856b0032 0x62c07d40178006)))))))) (q (q (q (q (q (q (w 0x5e00180170033 0x2cc460880c3000d 0x19ec2e0800d002e 0x4253800b0006) (w 0x1c2e4800a800f 0x5e02b801e800f 0x30c639805507ed 0x31bc01a401f88ba)) (q (w 0x7e00f845d0176 0xfea010c0450da6 0x129c2b5802105d2 0x9600080070006) (w 0xa600180210001 0x29403580050045 0x2f403d80730e36 0x96c0e88688800b))) (q (q (w 0x2c246886518e2 0xb4c202801b0002 0xc5c0128003000e 0x12846488047000a) (w 0xb4c00084a7058e 0xa401280430006 0x840014005800e 0x14001848d021e)) (q (w 0x7442740058002 0xba4069872f10e6 0xc24689490306 0x21ca003c0050002) (w 0x6406c81b9052e 0x60c00388fd0086 0x252401f800b0cf6 0x140008003091a)))) (q (q (q (w 0x170c000c005015a 0x25441a4896a800b 0x1400180010b8e 0x1e2e38000800b) (w 0x2005c02d0001 0x33403240198b7e 0x129c003805c8037 0xc40024007800a)) (q (w 0x7600085c7000e 0x1bc06c400b8016 0x250401f80d30372 0x1c33c8005091a) (w 0x8600580430006 0xdf443681df1231 0x34c39781b900c2 0x1234000803f0176))) (q (q (w 0xc16986d3000a 0x6400580430706 0x8e00e80070042 0x2194075830906f9) (w 0x77c16e80df0f8e 0x6401184f10d62 0x400580430042 0x1c002848d094e)) (q (w 0xcc001801d05a6 0x7c4af40018002 0x334c4ba80151c3e 0xb3c000834b037e) (w 0xe2e088f70b4a 0x277c06680b100fd 0x212002c0bb01fe 0xfdc1fc813b07ba))))) (q (q (q (q (w 0x90c007844f006a 0x9c01f83ef1d52 0xc5c5cf84d4800f 0x97c10180ae8017) (w 0xfc00480bb016e 0x2600080430902 0xe0c00480151da9 0xe00080030b4a)) (q (w 0xbf41a4810d1335 0xc4be808d0002 0x2404482895d05d2 0xbc02440198002) (w 0x2c403c807f01fe 0x27c01f80110192 0xc4be82fd01aa 0x2a5c08340118002))) (q (q (w 0x25d433d82e90902 0x240400c80110002 0x13c09a40118002 0xce400080150696) (w 0x6600080110006 0x76000800706b5 0x171c1a1801f06a5 0x5ac00e82f70016)) (q (w 0xd3407f8103018e 0xd2c33d8adf000a 0x64000895b0176 0x27448e801511e6) (w 0x2a5c08440058022 0x4bc72182ce8017 0x7c63980c3001e 0x334c174800b0076)))) (q (q (q (w 0x2e00080150076 0x6600a80591989 0x23f429d801310b9 0x133427d85c70562) (w 0x5ac47b803b19a6 0x14c07f80c70206 0x4bc721401d8902 0x42463980c3001e)) (q (w 0x6441d8c9d003a 0x1cc001800b11f2 0x4400a80050076 0x2400a40058002) (w 0x3aa004c00112fa 0x86448c825f0036 0x4021800903be 0xe00283830006))) (q (q (w 0x4001800d122d 0x11846e88c10800b 0x187c0d185f1049a 0x2ec00380f50206) (w 0xc01d856b0026 0x3400082fd000a 0x2b4002809d066a 0xf2003c0010006)) (q (w 0x1c004c5c70006 0x151c30f800e800f 0x242c005c2ab0aa2 0x1c056800d0006) (w 0x1404e83350076 0x2400082fd0006 0xc24080148007 0x31ac71c4003800a)))))) (q (q (q (q (w 0x3405b82c51202 0x25a44a680d5131a 0x16001800112ea 0xb82003c09d00b9) (w 0x26039809d0b4a 0x25644a980bb006d 0x1ec04e80090076 0x1e002800700e6)) (q (w 0xd2a004c00105f9 0xa007c0011d1a 0x4084800f0b92 0xc004800718d6) (w 0x11d42514007801a 0xac073895900fe 0x2ec05b80af002e 0x1ab4021803f001a))) (q (q (w 0x1f3c001400f8006 0x68c18680ac8023 0x1cc008807500ce 0x16c00781090076) (w 0xfc006801701c6 0x10c00280090176 0x160008003000e 0x1e00180011d9d)) (q (w 0x600083650005 0x401d800b1889 0x240018007000a 0x624080030b96) (w 0x8015000d 0x0 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h52 h60 h64 h68 h76 h92 h100 h108 h114 h188
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R Z1039 u68 68) u92 92) u116 116),(R u101 Z1890 101),Z2837⟩,⟨⟨(R u1 Z408 1),Z3985,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1230,Z2117,(R u57 Z2951 57)⟩,⟨⟨(R (R (R u76 (R Z616 u68 68) 76) u92 92) u108 108),Z4064,(R (R (R u76 (R Z616 u68 68) 76) u92 92) u108 108),(R (R (R u76 (R Z616 u68 68) 76) u92 92) u108 108)⟩,(R u85 Z1487 85),Z2349,Z3247⟩,⟨⟨(R u76 Z804 76),Z4155,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1605,Z2463,Z3578⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3907,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1076,(R u101 Z1936 101),(R u52 Z2878 52)⟩,⟨⟨Z479,Z4004,Z479,Z479⟩,Z1309,(R Z2167 u108 108),(R u57 Z3012 57)⟩,⟨⟨(R Z669 u69 69),Z4085,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1527,Z2374,Z3310⟩,⟨(R u76 Z822 76),Z1646,(R u52 Z2554 52),Z3645⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3948,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1130 21),(R u101 Z1997 101),(R u57 Z2915 57)⟩,⟨⟨Z504,Z4025,Z504,Z504⟩,Z1347,(R Z2219 u108 108),(R u57 Z3112 57)⟩,⟨⟨Z720,(R Z4116 u114 114),Z720,Z720⟩,Z1547,Z2401,Z3337⟩,⟨Z920,(R u101 (R u65 Z1703 65) 101),(R u60 (R u52 Z2649 52) 60),Z3722⟩⟩,⟨⟨⟨Z331,Z3967,Z331,Z331⟩,Z1202,(R u100 Z2056 100),(R u121 Z2935 121)⟩,⟨⟨(R u76 Z545 76),Z4043,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1393,(R u101 Z2313 101),Z3203⟩,⟨⟨Z768,Z4134,Z768,Z768⟩,Z1584,Z2427,Z3501⟩,⟨Z972,(R u100 Z1800 100),Z2767,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1045 21),(R u101 Z1895 101),Z2841⟩,⟨⟨(R u65 Z443 65),Z3990,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1242 57),Z2138,(R u57 Z2955 57)⟩,⟨⟨Z622,Z4069,Z622,Z622⟩,Z1500,Z2358,Z3261⟩,⟨⟨(R u76 Z809 76),Z4161,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1618,Z2475,Z3598⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3911,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1083 21),(R u101 Z1940 101),Z2894⟩,⟨⟨(R u76 Z488 76),Z4010,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1313,Z2191,(R u121 Z3036 121)⟩,⟨⟨Z678,Z4089,Z678,Z678⟩,Z1533,Z2378,(R Z3316 u124 124)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1653 u92 92),(R u52 Z2601 52),Z3665⟩⟩,⟨⟨⟨Z262,(R Z3953 u114 114),Z262,Z262⟩,(R u85 Z1156 85),Z2026,(R u57 Z2921 57)⟩,⟨⟨Z524,Z4029,Z524,Z524⟩,Z1365,Z2224,(R u121 Z3137 121)⟩,⟨⟨Z747,Z4120,Z747,Z747⟩,Z1557,Z2412,Z3388⟩,⟨(R Z932 u114 114),(R u100 Z1749 100),(R u60 (R u52 Z2662 52) 60),Z3735⟩⟩,⟨⟨⟨(R Z347 u69 69),Z3972,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1215,(R u57 Z2067 57),(R u121 Z2939 121)⟩,⟨⟨Z550,Z4049,Z550,Z550⟩,(R u60 Z1401 60),(R u101 Z2322 101),Z3207⟩,⟨⟨Z775,Z4140,Z775,Z775⟩,Z1588,Z2434,Z3521⟩,⟨Z983,Z1811,Z2793,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3896,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1062 85),(R u101 (R Z1904 u69 69) 101),Z2855⟩,⟨⟨Z455,Z3996,Z455,Z455⟩,(R u121 Z1271 121),Z2143,(R u121 Z2982 121)⟩,⟨⟨Z650,Z4074,Z650,Z650⟩,Z1511,Z2366,Z3293⟩,⟨Z813,(R Z1630 u64 64),(R Z2482 u108 108),Z3614⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3940,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1106 85),(R u37 Z1961 37),Z2901⟩,⟨⟨(R u76 Z496 76),Z4016,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1332,Z2195,(R u121 Z3040 121)⟩,⟨⟨Z700,Z4095,Z700,Z700⟩,Z1539,Z2382,Z3321⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1658 u92 92),Z2639,Z3707⟩⟩,⟨⟨⟨Z290,Z3959,Z290,Z290⟩,(R u85 Z1167 85),(R u100 Z2044 100),(R u57 Z2925 57)⟩,⟨⟨Z531,Z4034,Z531,Z531⟩,Z1384,(R (R Z2245 u12 12) u36 36),Z3155⟩,⟨⟨Z751,(R Z4125 u114 114),Z751,Z751⟩,Z1563,Z2416,Z3427⟩,⟨Z954,(R Z1763 u114 114),(R u37 (R u21 Z2716 21) 37),Z3758⟩⟩,⟨⟨⟨Z363,Z3976,Z363,Z363⟩,Z1221,Z2086,(R u121 Z2943 121)⟩,⟨⟨Z557,Z4054,Z557,Z557⟩,(R u60 Z1409 60),Z2335,Z3211⟩,⟨⟨Z781,(R Z4144 u114 114),Z781,Z781⟩,Z1595,Z2442,Z3563⟩,⟨Z990,(R (R u100 (R Z1866 u68 68) 100) u108 108),(R Z2804 u114 114),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3901,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1068 85),(R u37 Z1913 37),(R u52 Z2860 52)⟩,⟨⟨Z469,Z4000,Z469,Z469⟩,Z1288,Z2162,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z663,Z4081,Z663,Z663⟩,Z1518,Z2370,Z3300⟩,⟨Z817,Z1635,(R Z2487 u108 108),Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3944,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1111 85),(R u101 Z1986 101),(R Z2908 u116 116)⟩,⟨⟨(R u76 Z500 76),Z4020,(R u76 Z500 76),(R u76 Z500 76)⟩,(R Z1338 u92 92),Z2213,(R (R (R u60 Z3075 60) u64 64) u188 188)⟩,⟨⟨Z712,Z4101,Z712,Z712⟩,Z1543,Z2388,Z3327⟩,⟨Z898,(R u37 (R u1 Z1677 1) 37),(R Z2644 u116 116),Z3715⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3963,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1180,(R u100 Z2050 100),(R u121 Z2931 121)⟩,⟨⟨(R u76 Z541 76),Z4039,(R u76 Z541 76),(R u76 Z541 76)⟩,(R Z1389 u92 92),(R u101 Z2304 101),(R Z3181 u64 64)⟩,⟨⟨Z757,Z4129,Z757,Z757⟩,Z1574,Z2421,Z3465⟩,⟨Z968,(R u100 Z1796 100),(R u101 (R u85 Z2745 85) 101),Z3764⟩⟩,⟨⟨⟨Z403,Z3981,Z403,Z403⟩,Z1226,(R u121 Z2102 121),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),Z4058,(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,(R u85 Z1475 85),Z2343,(R Z3235 u64 64)⟩,⟨⟨Z791,Z4150,Z791,Z791⟩,Z1599,(R Z2458 u64 64),Z3570⟩,⟨Z1016,(R (R (R u100 (R Z1870 u68 68) 100) u108 108) u116 116),Z2815,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3879,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R (R Z1040 u68 68) u92 92) u116 116),(R u101 Z1891 101),Z2838⟩,⟨⟨(R u65 Z434 65),Z3986,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1232,Z2118,(R u57 Z2952 57)⟩,⟨⟨(R (R (R u76 (R Z617 u68 68) 76) u92 92) u108 108),Z4065,(R (R (R u76 (R Z617 u68 68) 76) u92 92) u108 108),(R (R (R u76 (R Z617 u68 68) 76) u92 92) u108 108)⟩,(R u85 Z1490 85),Z2351,Z3258⟩,⟨⟨Z806,Z4158,Z806,Z806⟩,Z1606,Z2465,Z3579⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3908,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1077 21),(R u101 Z1937 101),Z2888⟩,⟨⟨(R Z480 u12 12),Z4006,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1310,Z2168,(R u57 Z3013 57)⟩,⟨⟨(R Z670 u69 69),Z4086,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1529,Z2375,(R Z3311 u124 124)⟩,⟨Z827,Z1647,Z2566,Z3651⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3950,(R Z139 u68 68),(R Z139 u68 68)⟩,(R u21 Z1133 21),(R u101 Z1998 101),(R u57 Z2917 57)⟩,⟨⟨Z505,(R Z4026 u114 114),Z505,Z505⟩,Z1362,(R Z2220 u108 108),(R u57 Z3117 57)⟩,⟨⟨Z722,Z4117,Z722,Z722⟩,Z1550,Z2402,Z3339⟩,⟨Z921,(R u101 (R u65 Z1704 65) 101),(R u60 (R u52 Z2652 52) 60),Z3724⟩⟩,⟨⟨⟨Z334,Z3968,Z334,Z334⟩,Z1205,Z2057,(R u121 Z2936 121)⟩,⟨⟨(R u76 Z546 76),Z4045,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1395,(R u101 Z2316 101),Z3204⟩,⟨⟨Z769,Z4136,Z769,Z769⟩,Z1585,Z2428,Z3505⟩,⟨Z979,(R u100 Z1801 100),Z2768,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1053 21),(R u101 Z1896 101),Z2842⟩,⟨⟨(R u65 Z446 65),Z3991,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1251 57),Z2140,(R u57 Z2956 57)⟩,⟨⟨(R Z643 u5 5),Z4070,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1501,Z2359,Z3262⟩,⟨⟨(R u76 Z810 76),Z4163,(R u76 Z810 76),(R u76 Z810 76)⟩,Z1627,Z2476,Z3602⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3914,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1085 21),(R u101 Z1941 101),Z2895⟩,⟨⟨(R u76 Z489 76),Z4013,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1314,Z2192,(R u121 Z3037 121)⟩,⟨⟨Z693,Z4090,Z693,Z693⟩,Z1536,Z2379,Z3317⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1654 u92 92),(R u52 Z2604 52),Z3668⟩⟩,⟨⟨⟨Z284,Z3954,Z284,Z284⟩,(R u85 Z1157 85),Z2031,(R u57 Z2922 57)⟩,⟨⟨Z528,Z4030,Z528,Z528⟩,Z1366,(R u60 Z2226 60),(R u121 Z3138 121)⟩,⟨⟨Z748,Z4122,Z748,Z748⟩,Z1558,Z2413,Z3412⟩,⟨(R Z933 u114 114),(R u100 Z1751 100),(R u60 (R u52 Z2665 52) 60),Z3742⟩⟩,⟨⟨⟨(R Z348 u69 69),(R Z3973 u114 114),(R Z348 u69 69),(R Z348 u69 69)⟩,Z1216,(R u57 Z2070 57),(R u121 Z2940 121)⟩,⟨⟨Z554,Z4050,Z554,Z554⟩,(R u60 Z1403 60),Z2325,Z3208⟩,⟨⟨Z777,(R Z4141 u114 114),Z777,Z777⟩,Z1589,Z2435,Z3524⟩,⟨Z985,Z1817,Z2794,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3897,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1064 85),(R u37 Z1907 37),Z2856⟩,⟨⟨Z459,Z3997,Z459,Z459⟩,(R u121 Z1274 121),Z2152,Z2999⟩,⟨⟨Z651,Z4075,Z651,Z651⟩,Z1512,Z2367,Z3294⟩,⟨(R u76 Z814 76),(R Z1631 u64 64),(R Z2483 u108 108),Z3615⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3941,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1107 85),(R u37 Z1970 37),Z2905⟩,⟨⟨(R u76 Z497 76),Z4017,(R u76 Z497 76),(R u76 Z497 76)⟩,(R Z1335 u92 92),Z2196,(R u121 Z3041 121)⟩,⟨⟨Z704,Z4096,Z704,Z704⟩,Z1540,Z2383,Z3322⟩,⟨(R u85 (R u65 Z873 65) 85),Z1659,(R Z2641 u116 116),Z3708⟩⟩,⟨⟨⟨Z291,Z3960,Z291,Z291⟩,(R u85 Z1168 85),Z2045,(R u57 Z2928 57)⟩,⟨⟨Z532,Z4035,Z532,Z532⟩,Z1386,(R u37 Z2278 37),Z3158⟩,⟨⟨Z753,Z4126,Z753,Z753⟩,Z1569,Z2417,Z3449⟩,⟨Z956,Z1765,(R u37 (R u21 Z2720 21) 37),Z3759⟩⟩,⟨⟨⟨Z399,Z3977,Z399,Z399⟩,Z1222,(R u121 Z2093 121),(R u121 Z2944 121)⟩,⟨⟨Z558,Z4055,Z558,Z558⟩,(R u60 Z1412 60),Z2339,(R Z3232 u64 64)⟩,⟨⟨Z785,(R Z4146 u114 114),Z785,Z785⟩,Z1596,Z2448,Z3564⟩,⟨(R u52 Z993 52),(R (R u100 (R Z1867 u68 68) 100) u116 116),Z2806,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3902,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1069 85),(R u101 Z1932 101),Z2862⟩,⟨⟨Z476,(R Z4001 u114 114),Z476,Z476⟩,Z1294,(R Z2164 u108 108),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R Z665 u69 69),Z4082,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1519,Z2371,Z3304⟩,⟨Z818,Z1640,(R Z2537 u114 114),Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3945,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1112 85),(R u101 Z1987 101),Z2909⟩,⟨⟨(R u76 Z501 76),Z4021,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1339,Z2214,Z3105⟩,⟨⟨Z713,Z4102,Z713,Z713⟩,Z1544,Z2389,Z3328⟩,⟨Z901,(R u37 (R u1 Z1678 1) 37),(R Z2645 u116 116),Z3716⟩⟩,⟨⟨⟨Z308,Z3964,Z308,Z308⟩,Z1182,Z2051,(R u121 Z2932 121)⟩,⟨⟨(R u76 Z542 76),Z4040,(R u76 Z542 76),(R u76 Z542 76)⟩,(R Z1390 u92 92),(R u101 Z2307 101),(R Z3182 u64 64)⟩,⟨⟨Z758,Z4131,Z758,Z758⟩,Z1580,Z2424,Z3467⟩,⟨Z969,(R u100 Z1797 100),(R u101 (R u85 Z2746 85) 101),Z3776⟩⟩,⟨⟨⟨(R Z404 u68 68),Z3982,(R Z404 u68 68),(R Z404 u68 68)⟩,Z1227,(R u121 Z2106 121),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z4060,(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,(R u85 Z1478 85),Z2345,(R Z3236 u64 64)⟩,⟨⟨Z792,Z4152,Z792,Z792⟩,Z1600,(R Z2459 u64 64),Z3572⟩,⟨(R (R Z1036 u68 68) u92 92),(R u37 Z1878 37),Z2823,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z1041 u68 68) u92 92) u116 116),(R u101 Z1892 101),Z2839⟩,⟨⟨(R u65 Z437 65),Z3987,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1235,Z2121,(R u57 Z2953 57)⟩,⟨⟨Z618,Z4066,Z618,Z618⟩,(R u85 Z1493 85),Z2354,Z3259⟩,⟨⟨Z807,Z4159,Z807,Z807⟩,Z1607,Z2470,Z3582⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3909,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1078 21),(R u101 Z1938 101),Z2889⟩,⟨⟨(R Z481 u12 12),Z4008,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1311,(R Z2169 u108 108),(R u57 Z3014 57)⟩,⟨⟨Z671,(R Z4087 u114 114),Z671,Z671⟩,Z1530,Z2376,(R Z3312 u124 124)⟩,⟨Z830,Z1648,Z2594,Z3661⟩⟩,⟨⟨⟨Z258,Z3951,Z258,Z258⟩,(R u21 Z1142 21),Z2009,(R u57 Z2918 57)⟩,⟨⟨Z510,Z4027,Z510,Z510⟩,Z1363,(R Z2221 u108 108),(R u57 Z3118 57)⟩,⟨⟨Z723,Z4118,Z723,Z723⟩,Z1551,Z2409,Z3341⟩,⟨Z923,Z1712,(R u60 (R u52 Z2656 52) 60),Z3726⟩⟩,⟨⟨⟨Z335,Z3970,Z335,Z335⟩,Z1213,Z2061,(R u121 Z2937 121)⟩,⟨⟨(R u76 Z547 76),Z4046,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u60 Z1398 60),(R u101 Z2317 101),Z3205⟩,⟨⟨Z772,Z4137,Z772,Z772⟩,Z1586,Z2430,Z3517⟩,⟨Z980,Z1808,Z2770,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),Z2849⟩,⟨⟨(R u65 Z449 65),Z3992,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1265 121),Z2141,(R u121 Z2978 121)⟩,⟨⟨Z647,(R Z4071 u114 114),Z647,Z647⟩,Z1507,Z2361,Z3263⟩,⟨⟨Z811,Z4164,Z811,Z811⟩,(R Z1628 u64 64),Z2477,Z3608⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3916,(R Z87 u68 68),(R Z87 u68 68)⟩,(R u85 Z1103 85),Z1958,Z2899⟩,⟨⟨Z492,Z4014,Z492,Z492⟩,Z1319,Z2193,(R u121 Z3038 121)⟩,⟨⟨Z697,Z4092,Z697,Z697⟩,Z1537,Z2380,Z3318⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1655 u92 92),Z2620,Z3670⟩⟩,⟨⟨⟨Z285,Z3956,Z285,Z285⟩,(R u85 Z1159 85),(R u100 Z2042 100),(R u57 Z2923 57)⟩,⟨⟨Z529,Z4032,Z529,Z529⟩,Z1367,(R u60 Z2229 60),(R u121 Z3143 121)⟩,⟨⟨Z749,Z4123,Z749,Z749⟩,Z1559,Z2414,Z3413⟩,⟨(R Z934 u114 114),(R u100 Z1753 100),Z2700,Z3745⟩⟩,⟨⟨⟨(R Z349 u69 69),Z3974,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1217,(R u57 Z2076 57),(R u121 Z2941 121)⟩,⟨⟨Z555,Z4051,Z555,Z555⟩,Z1405,Z2329,Z3209⟩,⟨⟨Z779,(R Z4142 u114 114),Z779,Z779⟩,Z1591,Z2436,Z3525⟩,⟨Z988,(R u100 Z1845 100),Z2795,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3898,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1065 85),(R u37 Z1910 37),Z2858⟩,⟨⟨Z465,Z3998,Z465,Z465⟩,(R u121 Z1277 121),Z2160,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z656,Z4077,Z656,Z656⟩,Z1513,Z2368,Z3298⟩,⟨(R u76 Z815 76),(R Z1632 u64 64),(R Z2484 u108 108),Z3616⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3942,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1108 85),(R u37 Z1972 37),(R Z2906 u116 116)⟩,⟨⟨(R u76 Z498 76),Z4018,(R u76 Z498 76),(R u76 Z498 76)⟩,(R Z1336 u92 92),Z2207,(R u60 (R u52 Z3061 52) 60)⟩,⟨⟨Z707,Z4099,Z707,Z707⟩,Z1541,Z2385,Z3323⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1666 1) 37),(R Z2642 u116 116),Z3710⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3961,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1169 85),(R u100 Z2048 100),(R u57 Z2929 57)⟩,⟨⟨(R Z534 u12 12),Z4036,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1387,(R u37 Z2281 37),(R Z3179 u64 64)⟩,⟨⟨Z755,Z4127,Z755,Z755⟩,Z1572,Z2418,Z3458⟩,⟨Z959,Z1785,(R u101 (R u85 Z2736 85) 101),Z3762⟩⟩,⟨⟨⟨(R Z400 u68 68),Z3979,(R Z400 u68 68),(R Z400 u68 68)⟩,Z1223,(R u121 Z2096 121),(R u121 Z2945 121)⟩,⟨⟨Z564,Z4056,Z564,Z564⟩,(R Z1415 u12 12),Z2341,(R Z3233 u64 64)⟩,⟨⟨Z786,(R Z4147 u114 114),Z786,Z786⟩,Z1597,(R Z2456 u64 64),Z3566⟩,⟨(R u52 Z996 52),(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116),Z2811,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3903,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1073 85),(R u101 Z1933 101),(R u52 Z2865 52)⟩,⟨⟨Z477,(R Z4002 u114 114),Z477,Z477⟩,Z1300,(R Z2165 u108 108),(R u57 Z3010 57)⟩,⟨⟨(R Z666 u69 69),Z4083,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1521,Z2372,Z3305⟩,⟨(R u76 Z820 76),Z1641,(R u52 Z2545 52),Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3946,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1128,(R u101 Z1995 101),(R Z2910 u116 116)⟩,⟨⟨Z502,Z4023,Z502,Z502⟩,(R Z1340 u92 92),(R Z2217 u108 108),(R u57 Z3106 57)⟩,⟨⟨Z718,Z4114,Z718,Z718⟩,Z1545,Z2392,Z3331⟩,⟨Z903,(R u101 (R u65 Z1692 65) 101),Z2646,Z3718⟩⟩,⟨⟨⟨Z309,Z3965,Z309,Z309⟩,Z1187,(R u100 Z2054 100),(R u121 Z2933 121)⟩,⟨⟨(R u76 Z543 76),Z4041,(R u76 Z543 76),(R u76 Z543 76)⟩,(R Z1391 u92 92),(R u101 Z2310 101),(R Z3184 u64 64)⟩,⟨⟨Z760,Z4132,Z760,Z760⟩,Z1582,Z2425,Z3495⟩,⟨Z970,(R u100 Z1798 100),Z2753,Z3784⟩⟩,⟨⟨⟨(R Z405 u68 68),Z3983,(R Z405 u68 68),(R Z405 u68 68)⟩,Z1228,(R u121 Z2109 121),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z4061,(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,(R u85 Z1481 85),Z2346,Z3245⟩,⟨⟨Z793,Z4153,Z793,Z793⟩,Z1601,(R Z2460 u64 64),Z3574⟩,⟨(R (R Z1037 u92 92) u116 116),(R u37 (R Z1888 u5 5) 37),Z2824,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3881,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1044 21),(R u101 Z1894 101),Z2840⟩,⟨⟨(R u65 Z440 65),Z3988,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1239 57),Z2130,(R u57 Z2954 57)⟩,⟨⟨Z621,Z4068,Z621,Z621⟩,Z1496,Z2356,Z3260⟩,⟨⟨(R u76 Z808 76),Z4160,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1609,Z2471,Z3583⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3910 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1080 21),(R u101 Z1939 101),Z2893⟩,⟨⟨(R u76 Z486 76),Z4009,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1312,Z2170,(R u57 Z3015 57)⟩,⟨⟨Z677,(R Z4088 u114 114),Z677,Z677⟩,Z1532,Z2377,(R Z3313 u124 124)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1652,(R u52 Z2600 52),Z3663⟩⟩,⟨⟨⟨Z261,Z3952,Z261,Z261⟩,(R u21 Z1144 21),Z2011,(R u57 Z2919 57)⟩,⟨⟨Z512,Z4028,Z512,Z512⟩,Z1364,Z2222,(R u121 Z3132 121)⟩,⟨⟨Z724,Z4119,Z724,Z724⟩,Z1553,Z2411,Z3385⟩,⟨Z926,(R Z1735 u36 36),(R u60 (R u52 Z2658 52) 60),Z3727⟩⟩,⟨⟨⟨Z344,Z3971,Z344,Z344⟩,Z1214,Z2064,(R u121 Z2938 121)⟩,⟨⟨(R u76 Z548 76),Z4048,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1399,(R u101 Z2320 101),Z3206⟩,⟨⟨Z773,Z4139,Z773,Z773⟩,Z1587,Z2432,Z3519⟩,⟨Z982,Z1809,Z2776,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1060 85),(R u101 Z1901 101),Z2850⟩,⟨⟨(R u65 Z450 65),Z3995,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1268 121),Z2142,(R u121 Z2979 121)⟩,⟨⟨Z648,Z4072,Z648,Z648⟩,Z1510,Z2362,Z3292⟩,⟨⟨Z812,Z4167,Z812,Z812⟩,(R Z1629 u64 64),Z2481,Z3613⟩⟩,⟨⟨⟨Z88,Z3917,Z88,Z88⟩,(R u85 Z1104 85),(R u37 Z1959 37),Z2900⟩,⟨⟨Z495,Z4015,Z495,Z495⟩,Z1331,Z2194,(R u121 Z3039 121)⟩,⟨⟨Z698,Z4094,Z698,Z698⟩,Z1538,Z2381,Z3319⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1657 u92 92),Z2633,Z3701⟩⟩,⟨⟨⟨Z286,Z3957,Z286,Z286⟩,(R u85 Z1166 85),(R u100 Z2043 100),(R u57 Z2924 57)⟩,⟨⟨Z530,Z4033,Z530,Z530⟩,Z1381,(R u60 Z2235 60),(R u121 Z3144 121)⟩,⟨⟨Z750,Z4124,Z750,Z750⟩,Z1560,Z2415,Z3418⟩,⟨Z936,Z1756,(R u37 (R u21 Z2710 21) 37),Z3756⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3975,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1219,(R u57 Z2080 57),(R u121 Z2942 121)⟩,⟨⟨Z556,Z4052,Z556,Z556⟩,(R u60 Z1407 60),Z2330,Z3210⟩,⟨⟨Z780,(R Z4143 u114 114),Z780,Z780⟩,Z1592,Z2439,Z3550⟩,⟨Z989,(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z2802 u114 114),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3900,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1066 85),(R u37 Z1911 37),Z2859⟩,⟨⟨Z466,Z3999,Z466,Z466⟩,(R u121 Z1280 121),Z2161,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z657,Z4078,Z657,Z657⟩,Z1516,Z2369,Z3299⟩,⟨(R u76 Z816 76),Z1634,(R Z2486 u108 108),Z3618⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3943,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1109 85),(R u101 Z1985 101),(R Z2907 u116 116)⟩,⟨⟨(R u76 Z499 76),Z4019,(R u76 Z499 76),(R u76 Z499 76)⟩,(R Z1337 u92 92),Z2211,(R u60 (R u52 Z3072 52) 60)⟩,⟨⟨Z710,Z4100,Z710,Z710⟩,Z1542,Z2387,Z3325⟩,⟨Z883,(R u37 (R u1 Z1672 1) 37),(R Z2643 u116 116),Z3713⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3962,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1170 85),(R u100 Z2049 100),(R u121 Z2930 121)⟩,⟨⟨(R u76 Z539 76),Z4037,(R u76 Z539 76),(R u76 Z539 76)⟩,(R Z1388 u92 92),Z2299,(R Z3180 u64 64)⟩,⟨⟨Z756,Z4128,Z756,Z756⟩,Z1573,Z2420,Z3460⟩,⟨Z967,(R Z1788 u36 36),(R u101 (R u85 Z2742 85) 101),Z3763⟩⟩,⟨⟨⟨(R Z402 u68 68),Z3980,(R Z402 u68 68),(R Z402 u68 68)⟩,Z1225,(R u121 Z2100 121),Z2946⟩,⟨⟨(R u76 Z592 76),(R Z4057 u114 114),(R u76 Z592 76),(R u76 Z592 76)⟩,(R u21 Z1449 21),Z2342,(R Z3234 u64 64)⟩,⟨⟨Z787,Z4149,Z787,Z787⟩,Z1598,Z2457,Z3569⟩,⟨(R u52 Z1002 52),(R (R (R u100 (R Z1869 u68 68) 100) u108 108) u116 116),Z2814,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3904,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1934 101),(R u52 Z2866 52)⟩,⟨⟨Z478,Z4003,Z478,Z478⟩,Z1302,(R Z2166 u108 108),(R u57 Z3011 57)⟩,⟨⟨(R Z668 u69 69),Z4084,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1524,Z2373,Z3306⟩,⟨(R u76 Z821 76),Z1642,(R u52 Z2553 52),Z3637⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3947,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,(R u101 Z1996 101),(R Z2911 u116 116)⟩,⟨⟨Z503,Z4024,Z503,Z503⟩,Z1341,(R Z2218 u108 108),(R u57 Z3111 57)⟩,⟨⟨Z719,Z4115,Z719,Z719⟩,Z1546,Z2399,Z3333⟩,⟨Z906,(R u101 (R u65 Z1698 65) 101),(R u52 Z2648 52),Z3719⟩⟩,⟨⟨⟨(R Z323 u5 5),Z3966,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1199,(R u100 Z2055 100),(R u121 Z2934 121)⟩,⟨⟨(R u76 Z544 76),(R Z4042 u114 114),(R u76 Z544 76),(R u76 Z544 76)⟩,(R Z1392 u92 92),(R u101 Z2311 101),Z3200⟩,⟨⟨Z767,(R Z4133 u114 114),Z767,Z767⟩,Z1583,Z2426,Z3500⟩,⟨Z971,(R u100 Z1799 100),Z2764,Z3816⟩⟩,⟨⟨⟨Z406,Z3984,Z406,Z406⟩,Z1229,Z2112,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R (R (R u76 (R Z615 u68 68) 76) u92 92) u108 108),Z4063,(R (R (R u76 (R Z615 u68 68) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u68 68) 76) u92 92) u108 108)⟩,(R u85 Z1482 85),Z2348,Z3246⟩,⟨⟨Z797,Z4154,Z797,Z797⟩,Z1603,(R Z2461 u64 64),Z3575⟩,⟨(R (R Z1038 u68 68) u116 116),(R u101 Z1889 101),Z2829,Z3876⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
