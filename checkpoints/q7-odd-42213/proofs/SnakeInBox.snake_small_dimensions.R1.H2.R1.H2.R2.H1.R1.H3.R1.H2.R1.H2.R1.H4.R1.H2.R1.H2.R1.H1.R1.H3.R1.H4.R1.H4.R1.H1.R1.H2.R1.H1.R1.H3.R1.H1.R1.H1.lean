import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2724838 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 572024230804963390) (lf 57349) (lf 57349)) (lf 125905424130181) (lf 127007486173319) (lf 140202699579599)) (node (node (lf 84122371432581) (lf 3326265) (lf 84122371432581) (lf 84122371432581)) (lf 1433647) (lf 14966972615) (lf 57731273498697)) (node (node (lf 46732801122309) (lf 125354526933016) (lf 46732801122309) (lf 46732801122309)) (lf 1098981675319574676) (lf 9003002018649834406036) (lf 140203907735759)) (node (node (lf 981886983952629915) (lf 117660629778496) (lf 981886983952629915) (lf 981886983952629915)) (lf 11732696719620923932702) (lf 68725987057741) (lf 1024117))) (node (node (node (lf 9463472261) (lf 141304358772929) (lf 9463472261) (lf 9463472261)) (lf 127005338443943) (lf 128107668906181) (lf 53332488618016)) (node (node (lf 112710479126669) (lf 3244363) (lf 112710479126669) (lf 112710479126669)) (lf 12819226767) (lf 53331750363153) (lf 132506789404873)) (node (node (lf 117110136348821) (lf 131951865233436) (lf 117110136348821) (lf 117110136348821)) (lf 12685107355) (lf 135804250415303) (lf 508967238281003056)) (node (node (lf 990878240020267148) (lf 125358553464916) (lf 990878240020267148) (lf 990878240020267148)) (lf 141300197728433) (lf 123709890928845) (lf 1040503))) (node (node (node (lf 2617434119) (lf 3326211) (lf 2617434119) (lf 2617434119)) (lf 792726454291169416) (lf 5436448837) (lf 59930162274341)) (node (node (lf 113811198828687) (lf 3211631) (lf 113811198828687) (lf 113811198828687)) (lf 106114751783081) (lf 132505178579089) (lf 62129722466349)) (node (node (lf 118207768879239) (lf 98967321215016) (lf 118207768879239) (lf 118207768879239)) (lf 68723839311901) (lf 123709622493385) (lf 9445818464107209818288)) (node (node (lf 122606218043535) (lf 126459138850916) (lf 122606218043535) (lf 122606218043535)) (lf 11953940565911115702276) (lf 1826911) (lf 17114833147))) (node (node (node (lf 40133315338247) (lf 3227941) (lf 40133315338247) (lf 40133315338247)) (lf 7315267629) (lf 8707854109071898083468) (lf 61029808136231)) (node (node (lf 12013707411) (lf 123154966773776) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 14295916691) (lf 1135039063399170220)) (node (node (lf 972861642219094152) (lf 126455917625396) (lf 972861642219094152) (lf 972861642219094152)) (lf 139101174472877) (lf 16846135515) (lf 2056437)) (node (lf 53330676293661) (lf 56630687899719) (lf 69825364353055) (lf 139105067180221)))) (node (node (node (node (lf 1106053) (lf 141304358756543) (lf 1106053) (lf 1106053)) (lf 125906229436549) (lf 1035941177416278150) (lf 9371954918371161194702)) (node (node (lf 110511187370117) (lf 3244351) (lf 110511187370117) (lf 110511187370117)) (lf 4228243495) (lf 14966972559) (lf 7047274537)) (node (node (lf 117108257235091) (lf 139648178307096) (lf 117108257235091) (lf 117108257235091)) (lf 532533) (lf 1761367) (lf 140203773452463)) (node (node (lf 33537319477275) (lf 131954281152576) (lf 33537319477275) (lf 33537319477275)) (lf 106115691307167) (lf 51132995575837) (lf 8389566565))) (node (node (node (lf 10000375941) (lf 141303419248833) (lf 10000375941) (lf 10000375941)) (lf 126455515504774) (lf 7969930299079227113608) (lf 9445746397716005191888)) (node (node (lf 918828891648401540) (lf 3178833) (lf 918828891648401540) (lf 918828891648401540)) (lf 1450033) (lf 101553901350691461298487312) (lf 132506789388457)) (node (node (lf 7822230220957683957892) (lf 98966650126366) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550824091) (lf 9076798002144061571270) (lf 132507192107217)) (node (node (lf 1302559) (lf 139652204838996) (lf 1302559) (lf 1302559)) (lf 1153027620231151792) (lf 123709890863261) (lf 8523800663))) (node (node (node (lf 10134560903) (lf 3178773) (lf 10134560903) (lf 10134560903)) (lf 1044931881915957384) (lf 7315497029) (lf 4280131071041755185188)) (node (node (lf 2951695233922430500872) (lf 3342703) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 132504104607919) (lf 8855446076609906966728) (lf 13429788193594314162220)) (node (node (lf 963857191810515078) (lf 123156577386536) (lf 963857191810515078) (lf 963857191810515078)) (lf 68723570745373) (lf 1008925627905638600) (lf 958563)) (node (node (lf 999903581552459918) (lf 131956831289446) (lf 999903581552459918) (lf 999903581552459918)) (lf 117111478853765) (lf 53332690001999) (lf 17114816699))) (node (node (node (lf 40133852209157) (lf 3227943) (lf 40133852209157) (lf 40133852209157)) (lf 7315365933) (lf 7449747535) (lf 4353927054535982366758)) (node (node (lf 12013756563) (lf 138548129792016) (lf 12013756563) (lf 12013756563)) (lf 12148170899) (lf 1744981) (lf 62129856897103)) (node (node (lf 118757524668552) (lf 1572928) (lf 118757524668552) (lf 118757524668552)) (lf 139100905971869) (lf 16846119067) (lf 2056439)) (node (lf 87045020344130017658339344) (lf 56630687883271) (lf 123710025195735) (lf 139104127525053)))) (node (node (node (node (lf 1089541) (lf 9445881521099197104318) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 40136939708425) (lf 1843297)) (node (node (lf 110512261177481) (lf 3350935) (lf 110512261177481) (lf 110512261177481)) (lf 4058562945784431820814) (lf 53331750412361) (lf 7047258153)) (node (node (lf 86321931657349) (lf 1277980) (lf 86321931657349) (lf 86321931657349)) (lf 532505) (lf 531476438915366934) (lf 1144046262788341934)) (node (node (lf 33537050976269) (lf 117661166649416) (lf 33537050976269) (lf 33537050976269)) (lf 140200551768223) (lf 105181121531399715726917660) (lf 7852433461))) (node (node (node (lf 13221666949) (lf 3162371) (lf 13221666949) (lf 13221666949)) (lf 3837138962656239321096) (lf 8560262142083443753096) (lf 1153045214564909264)) (node (node (lf 9961593105864873598982) (lf 3342685) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 62125695688721) (lf 132506252353743) (lf 1080992019110232232)) (node (node (lf 47830433718279) (lf 116558836432926) (lf 47830433718279) (lf 47830433718279)) (lf 35738222026781) (lf 9076798002144061472918) (lf 141303419347121)) (node (node (lf 34636696838159) (lf 131955757547606) (lf 34636696838159) (lf 34636696838159)) (lf 46734412161093) (lf 139103053717661) (lf 16577781975))) (node (node (node (lf 11208351879) (lf 3227927) (lf 11208351879) (lf 11208351879)) (lf 163831125229612) (lf 15906513101) (lf 9003074085041039229092)) (node (node (lf 936845489248256136) (lf 83572547584016) (lf 936845489248256136) (lf 936845489248256136)) (lf 132503030833321) (lf 1728595) (lf 132507057823917)) (node (node (lf 2214797333) (lf 138549740404776) (lf 2214797333) (lf 2214797333)) (lf 139101174472891) (lf 1008925627771322520) (lf 974899)) (node (node (lf 35736342749213) (lf 139654083887216) (lf 35736342749213) (lf 35736342749213)) (lf 125908377182341) (lf 53332689936415) (lf 68726792364093))) (node (node (node (lf 40134926082057) (lf 3244331) (lf 40134926082057) (lf 40134926082057)) (lf 15906250925) (lf 7449862223) (lf 9076870068535266394278)) (node (node (lf 46730922074131) (lf 92369177608216) (lf 46730922074131) (lf 46730922074131)) (lf 33538661834773) (lf 522468140014780436) (lf 69826438291535)) (node (node (lf 102815008792731) (lf 1835104) (lf 102815008792731) (lf 102815008792731)) (lf 9298010295745849426076) (lf 68725987057755) (lf 2056419)) (node (lf 10773132750418941878276) (lf 118211393167559) (lf 140202833862871) (lf 9445872513899808129212)))) (node (node (node (node (lf 2483200005) (lf 141304359002337) (lf 2483200005) (lf 2483200005)) (lf 56628003266567) (lf 468418346611163144) (lf 53332555735073)) (node (node (lf 1155085) (lf 3227975) (lf 1155085) (lf 1155085)) (lf 16040468655) (lf 62127843418185) (lf 7047028777)) (node (node (lf 117108257235077) (lf 117658213859356) (lf 117108257235077) (lf 117108257235077)) (lf 8254890043) (lf 119311441748167) (lf 62129856946257)) (node (node (lf 121508719730843) (lf 131954818023496) (lf 121508719730843) (lf 121508719730843)) (lf 4362575921) (lf 123709890977949) (lf 16443547861))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (lf 97318121824393) (lf 1794253) (lf 15504023779)) (node (node (lf 96217938927759) (lf 3309923) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446953) (lf 132505178579145) (lf 62129722662989)) (node (node (lf 87421443301523) (lf 126454441230366) (lf 87421443301523) (lf 87421443301523)) (lf 68723570860061) (lf 119311441764505) (lf 141303419117745)) (node (node (lf 105014032031895) (lf 126458870415456) (lf 105014032031895) (lf 105014032031895)) (lf 55530236715013) (lf 9298167940976811344028) (lf 8389615707))) (node (node (node (lf 13356032135) (lf 3326235) (lf 13356032135) (lf 13356032135)) (lf 12483674284) (lf 13758931085) (lf 9003074085041038983332)) (node (node (lf 3422724115) (lf 1179664) (lf 3422724115) (lf 3422724115)) (lf 132504104607913) (lf 6107619411) (lf 139104127590605)) (node (node (lf 119307280507029) (lf 109963242962996) (lf 119307280507029) (lf 119307280507029)) (lf 106115557138605) (lf 6376087635) (lf 811091)) (node (lf 53330676293663) (lf 1026937276964839556) (lf 69825364451359) (lf 563017030879117372))) (node (node (node (lf 110510650499207) (lf 3326257) (lf 110510650499207) (lf 110510650499207)) (lf 12684992653) (lf 14027448519) (lf 9076870067985174806694)) (node (node (lf 46730922074117) (lf 109961363914776) (lf 46730922074117) (lf 46730922074117)) (lf 103915996995749) (lf 119311307415701) (lf 13503584177088541343790)) (node (node (lf 102815008776339) (lf 2064508) (lf 102815008776339) (lf 102815008776339)) (lf 69823350956063) (lf 68725718605853) (lf 1859763)) (node (lf 95119098552453) (lf 118210990497927) (lf 140202833862815) (lf 69827243663455))))) (node (node (node (node (node (lf 155653) (lf 572024230268092478) (lf 155653) (lf 155653)) (lf 99517413499013) (lf 127008023044231) (lf 122609976598687)) (node (node (lf 92918464454789) (lf 3178813) (lf 92918464454789) (lf 92918464454789)) (lf 3288719399) (lf 16040714439) (lf 7584161895)) (node (node (lf 83417800140907063963435012) (lf 126454038577176) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1098977826827436180) (lf 9002984002601856041108) (lf 140203907735727)) (node (node (lf 981886983818403986) (lf 123158187999296) (lf 981886983818403986) (lf 981886983818403986)) (lf 11732696719620923834398) (lf 53332555702301) (lf 958565))) (node (node (node (lf 10000343173) (lf 141304224686305) (lf 10000343173) (lf 10000343173)) (lf 127004935774343) (lf 119310502109321) (lf 141302345490649)) (node (node (lf 112711552868493) (lf 3260747) (lf 112711552868493) (lf 112711552868493)) (lf 16040583343) (lf 62127843385361) (lf 132506789404841)) (node (node (lf 117110136283269) (lf 138548935098396) (lf 117110136283269) (lf 117110136283269)) (lf 16845873339) (lf 118211661586583) (lf 508967238012370992)) (node (node (lf 990895282651873428) (lf 126458065109076) (lf 990895282651873428) (lf 990895282651873428)) (lf 106115624304816) (lf 139103322218709) (lf 974951))) (node (node (node (lf 4764917767) (lf 3350935) (lf 4764917767) (lf 4764917767)) (lf 1044931881915957412) (lf 6241787981) (lf 4280131071041755430980)) (node (node (lf 927837190414786694) (lf 3260783) (lf 927837190414786694) (lf 927837190414786694)) (lf 97318524493969) (lf 132506252353737) (lf 68726792429645)) (node (node (lf 118208171532435) (lf 1376296) (lf 118208171532435) (lf 118208171532435)) (lf 33538661785629) (lf 123709622493337) (lf 9445818464106941382832)) (node (node (lf 855771350710796430) (lf 131956697071716) (lf 855771350710796430) (lf 855771350710796430)) (lf 117111747322053) (lf 53332690034775) (lf 16980599003))) (node (node (node (lf 40133852209159) (lf 3309861) (lf 40133852209159) (lf 40133852209159)) (lf 4094009381) (lf 1695823) (lf 4353927054535982596166)) (node (node (lf 10403111059) (lf 125353990062096) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 14698602707) (lf 1135037413527748780)) (node (node (lf 118757524684948) (lf 131953475846196) (lf 118757524684948) (lf 118757524684948)) (lf 139101174472861) (lf 14832853147) (lf 2007267)) (node (lf 53328528744465) (lf 47833655336967) (lf 105784551419033653416149022) (lf 141304224653533)))) (node (node (node (node (lf 1204357) (lf 9445881521099734106334) (lf 1204357) (lf 1204357)) (lf 810742502202318980) (lf 1035945575865442438) (lf 8265145767599913156766)) (node (node (lf 110512261111941) (lf 3277119) (lf 110512261111941) (lf 110512261111941)) (lf 7449468967) (lf 16040714383) (lf 7584161893)) (node (node (lf 99516339626131) (lf 86871887822876) (lf 99516339626131) (lf 99516339626131)) (lf 434217) (lf 52232641372183) (lf 131407143362735)) (node (node (lf 33537319477269) (lf 138551351017536) (lf 33537319477269) (lf 33537319477269)) (lf 140200686117039) (lf 68725718556701) (lf 8389566549))) (node (node (node (lf 11074117765) (lf 1157564759124345056) (lf 11074117765) (lf 11074117765)) (lf 1384489) (lf 8560226109437932765320) (lf 1013431976714764496)) (node (node (lf 918828892453707908) (lf 3293521) (lf 918828892453707908) (lf 918828892453707908)) (lf 26941189333009) (lf 123709085573321) (lf 128108474212521)) (node (node (lf 1237015) (lf 1294366) (lf 1237015) (lf 1237015)) (lf 16845856923) (lf 8191327264458147414166) (lf 132507192107185)) (node (node (lf 34636831121435) (lf 123159664394326) (lf 34636831121435) (lf 34636831121435)) (lf 140750441922736) (lf 139103322218653) (lf 7986798679))) (node (node (node (lf 11208302727) (lf 3227925) (lf 11208302727) (lf 11208302727)) (lf 1044931881915941000) (lf 7315628109) (lf 130307497681061)) (node (node (lf 792713258540826760) (lf 3252619) (lf 792713258540826760) (lf 792713258540826760)) (lf 132503030849681) (lf 8855378520966094717072) (lf 13429788191944442740780)) (node (node (lf 1253401) (lf 125355600674856) (lf 1253401) (lf 1253401)) (lf 95507501207548606221221916) (lf 1008925627905638552) (lf 958547)) (node (node (lf 999903581552427150) (lf 138553901154406) (lf 999903581552427150) (lf 999903581552427150)) (lf 125907571875973) (lf 69825498701911) (lf 1144052860663316666))) (node (node (node (lf 40134925950981) (lf 3309863) (lf 40134925950981) (lf 40134925950981)) (lf 11879686309) (lf 6375989319) (lf 131407277777123)) (node (node (lf 7748434236364146507923) (lf 139647641436176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824083) (lf 51132995625029) (lf 62129856897071)) (node (node (lf 50029859676187) (lf 1638472) (lf 50029859676187) (lf 50029859676187)) (lf 139100905906333) (lf 9224371956933029675162) (lf 2023651)) (node (lf 1351717) (lf 12027664488512367419398) (lf 140202833862875) (lf 9445872513900345131228)))) (node (node (node (node (lf 1409359877) (lf 9445881518900173848766) (lf 1409359877) (lf 1409359877)) (lf 25841275035655) (lf 468418346611163204) (lf 53332690051153)) (node (node (lf 110512261243017) (lf 3178821) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 62127843434569) (lf 7584161865)) (node (node (lf 99516339658901) (lf 105563585773596) (lf 99516339658901) (lf 99516339658901)) (lf 335897) (lf 531472590289027094) (lf 1080995317645164718)) (node (node (lf 51131384569877) (lf 123158724870216) (lf 51131384569877) (lf 51131384569877)) (lf 864796144299262110) (lf 105181121517887267174711324) (lf 16980549861))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (lf 97318121824421) (lf 745549) (lf 1153045214430691536)) (node (node (lf 87420906365063) (lf 3211615) (lf 87420906365063) (lf 87420906365063)) (lf 26941055115281) (lf 123709085573265) (lf 1080992018976014504)) (node (node (lf 47830836371475) (lf 117658348077086) (lf 47830836371475) (lf 47830836371475)) (lf 68723839311931) (lf 9076798001593970114710) (lf 132507057660081)) (node (node (lf 3468267126628559306766) (lf 138552827412566) (lf 3468267126628559306766) (lf 3468267126628559306766)) (lf 55530505183301) (lf 139103053652125) (lf 139654554501334))) (node (node (node (lf 13355835527) (lf 3277079) (lf 13355835527) (lf 13355835527)) (lf 1433773) (lf 14027432077) (lf 8707908163813707907236)) (node (node (lf 936845489248239752) (lf 85771570872336) (lf 936845489248239752) (lf 936845489248239752)) (lf 106114751766673) (lf 5839167571) (lf 139104396091597)) (node (node (lf 2214797321) (lf 139649252048936) (lf 2214797321) (lf 2214797321)) (lf 103916399665309) (lf 1794139) (lf 1007715)) (node (node (lf 53328528793629) (lf 139654889193596) (lf 53328528793629) (lf 53328528793629)) (lf 954875284611965060) (lf 69825498701855) (lf 563017031416119388))) (node (node (node (lf 79790579942186610048679940) (lf 3309867) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12684992677) (lf 6375989263) (lf 8781695141208057757862)) (node (node (lf 46731190509587) (lf 98966247473176) (lf 46731190509587) (lf 46731190509587)) (lf 4094074901) (lf 522464291522641940) (lf 69826438291503)) (node (node (lf 120407194837147) (lf 1867876) (lf 120407194837147) (lf 120407194837147)) (lf 1564735) (lf 53332555816989) (lf 2056403)) (node (lf 10773348923201055662084) (lf 127007486189767) (lf 123710025162911) (lf 9335178535360133824700)))) (node (node (node (node (lf 4630683653) (lf 141304359002305) (lf 4630683653) (lf 4630683653)) (lf 1324083581899038726) (lf 468418346611146760) (lf 53332622934096)) (node (node (lf 86321394720901) (lf 3342663) (lf 86321394720901) (lf 86321394720901)) (lf 12819226791) (lf 62128917192781) (lf 132506789404901)) (node (node (lf 117110136316053) (lf 123155772080156) (lf 117110136316053) (lf 117110136316053)) (lf 4228341811) (lf 122610110881991) (lf 62129722695729)) (node (node (lf 103914386137229) (lf 138551887888456) (lf 103914386137229) (lf 103914386137229)) (lf 292768064666468384) (lf 139103053766869) (lf 16443547829))) (node (node (node (lf 2617319431) (lf 3260675) (lf 2617319431) (lf 2617319431)) (lf 97318121808009) (lf 1794255) (lf 15436906723)) (node (node (lf 113810124972175) (lf 3342691) (lf 113810124972175) (lf 113810124972175)) (lf 62125695639569) (lf 114912724066449) (lf 62129722662957)) (node (node (lf 118207768879251) (lf 131951999451166) (lf 118207768879251) (lf 118207768879251)) (lf 68723839311925) (lf 123709622509769) (lf 9445818464107210014928)) (node (node (lf 122606218076311) (lf 131956428636256) (lf 122606218076311) (lf 122606218076311)) (lf 55531042086981) (lf 9298167940976811278492) (lf 8389615675))) (node (node (node (lf 7305658333200028598407) (lf 3244321) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417261) (lf 15906611405) (lf 1892455)) (node (node (lf 1812127763) (lf 105562780467216) (lf 1812127763) (lf 1812127763)) (lf 132503030800529) (lf 5839151123) (lf 139104127590573)) (node (node (lf 119307280507017) (lf 116560312827956) (lf 119307280507017) (lf 119307280507017)) (lf 106115557138589) (lf 8255168603) (lf 679987)) (node (lf 18143888220177) (lf 1630279) (lf 69825364418639) (lf 4612235521360850026556))) (node (node (node (lf 92919001325703) (lf 3195187) (lf 92919001325703) (lf 92919001325703)) (lf 15906349229) (lf 14966989007) (lf 1908841)) (node (node (lf 46732801155093) (lf 116558433779736) (lf 46732801155093) (lf 46732801155093)) (lf 103915996881045) (lf 121510330671253) (lf 13503584176538181550126)) (node (node (lf 120407194820755) (lf 2080894) (lf 120407194820755) (lf 120407194820755)) (lf 69823216705567) (lf 53332555767885) (lf 1728691)) (node (lf 125905692598437) (lf 127007083520135) (lf 140202699612375) (lf 69826975227999))))) (node (node (node (node (node (lf 155655) (lf 572022031244836926) (lf 155655) (lf 155655)) (lf 125906229502117) (lf 1035945575865450695) (lf 140202699579551)) (node (node (lf 110510650499205) (lf 3326269) (lf 110510650499205) (lf 110510650499205)) (lf 4228259887) (lf 13893165199) (lf 62129454243913)) (node (node (lf 86321931657363) (lf 131951596797976) (lf 86321931657363) (lf 86321931657363)) (lf 9002857884217955877012) (lf 9003002017000365523092) (lf 132507191861423)) (node (node (lf 981886983952621714) (lf 125357211287616) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115691405471) (lf 68725987057693) (lf 958549))) (node (node (node (lf 11074084997) (lf 141304224686273) (lf 11074084997) (lf 11074084997)) (lf 127005338427527) (lf 128107668906121) (lf 123709890961617)) (node (node (lf 95118293049477) (lf 3293515) (lf 95118293049477) (lf 95118293049477)) (lf 16040452239) (lf 62128917192721) (lf 128108608430249)) (node (node (lf 6641530511650192507012) (lf 139648446742556) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819325083) (lf 122609976533143) (lf 508966138500743216)) (node (node (lf 990895282651873420) (lf 131955623329876) (lf 990895282651873420) (lf 990895282651873420)) (lf 1153027620231151792) (lf 123709890928797) (lf 974935))) (node (node (node (lf 4765048839) (lf 3211529) (lf 4765048839) (lf 4765048839)) (lf 8560081976655523119240) (lf 7315529805) (lf 4280131071041755430948)) (node (node (lf 927837191354310790) (lf 3285391) (lf 927837191354310790) (lf 927837191354310790)) (lf 132503030849705) (lf 132505178546321) (lf 68726792429613)) (node (node (lf 118208171532423) (lf 105564391079976) (lf 118208171532423) (lf 118208171532423)) (lf 68723570810925) (lf 119311307448473) (lf 9445818463007429755056)) (node (node (lf 999886538786652302) (lf 138553766936676) (lf 999886538786652302) (lf 999886538786652302)) (lf 125907840344261) (lf 69825498701915) (lf 16980598971))) (node (node (node (lf 40134925950983) (lf 3326245) (lf 40134925950983) (lf 40134925950983)) (lf 7315234853) (lf 5436465223) (lf 4353927054535982596134)) (node (node (lf 12013723795) (lf 126453501706256) (lf 12013723795) (lf 12013723795)) (lf 1378133375302656018) (lf 14430134419) (lf 1957999)) (node (node (lf 972861642219094152) (lf 138550545711156) (lf 972861642219094152) (lf 972861642219094152)) (lf 103915996946589) (lf 16846151899) (lf 2007251)) (node (lf 53330676293657) (lf 56629748359175) (lf 105785658228184424664121374) (lf 141304224653501)))) (node (node (node (node (lf 1204359) (lf 9445881521099734106302) (lf 1204359) (lf 1204359)) (lf 1026915284316102788) (lf 1646665) (lf 9371954918371161129118)) (node (node (lf 92919001391241) (lf 3309887) (lf 92919001391241) (lf 92919001391241)) (lf 7449600047) (lf 8781650092566125265038) (lf 62129454227529)) (node (node (lf 117108525670547) (lf 92369446043676) (lf 117108525670547) (lf 117108525670547)) (lf 434201) (lf 531476438915366982) (lf 140203773255855)) (node (node (lf 51129505521685) (lf 139650862661696) (lf 51129505521685) (lf 51129505521685)) (lf 140200686117023) (lf 68725718491165) (lf 8389566517))) (node (node (node (lf 13221601413) (lf 1157564758318907584) (lf 13221601413) (lf 13221601413)) (lf 3288670245) (lf 8560262138234951729288) (lf 1153045214564942040)) (node (node (lf 1171471) (lf 3178845) (lf 1171471) (lf 1171471)) (lf 62125695688745) (lf 132505178595529) (lf 132506789159081)) (node (node (lf 47830433718291) (lf 105563719991326) (lf 47830433718291) (lf 47830433718291)) (lf 9224227824150620029082) (lf 9076798002144061571222) (lf 141303419363505)) (node (node (lf 34636831121431) (lf 125358687682646) (lf 34636831121431) (lf 34636831121431)) (lf 140750441906352) (lf 139103053717709) (lf 17114783975))) (node (node (node (lf 13355786375) (lf 3326229) (lf 13355786375) (lf 13355786375)) (lf 385069) (lf 14027432133) (lf 130307497435301)) (node (node (lf 936828446616682632) (lf 3187075) (lf 936828446616682632) (lf 936828446616682632)) (lf 106114751766697) (lf 8855446076609906933904) (lf 139104396091621)) (node (node (lf 18143619768341) (lf 126455112319016) (lf 18143619768341) (lf 18143619768341)) (lf 106115557187765) (lf 977398781112287384) (lf 1007735)) (node (node (lf 8191210140077751713934) (lf 139653412798566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 125908377247941) (lf 53332690001951) (lf 2072701))) (node (node (node (lf 40133852274697) (lf 3326247) (lf 40133852274697) (lf 40133852274697)) (lf 12685025453) (lf 7449731143) (lf 131407143526599)) (node (node (lf 1220629) (lf 85772107743256) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 51132995510293) (lf 69826572574799)) (node (node (lf 10404369013426366930962) (lf 1736788) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 7084401006900703232156) (lf 1810525) (lf 2023635)) (node (lf 55528088969221) (lf 12027736546106405347334) (lf 123710025195679) (lf 9445872513900345131196)))) (node (node (node (node (lf 4630585349) (lf 9408965512754617893054) (lf 4630585349) (lf 4630585349)) (lf 56628003282983) (lf 3837283095438648967176) (lf 53332690051105)) (node (node (lf 7379382255801213173892) (lf 3227973) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819243183) (lf 62128917192783) (lf 7584161833)) (node (node (lf 117108525703317) (lf 109961632350236) (lf 117108525703317) (lf 117108525703317)) (lf 1405158271601672216) (lf 531476438915268630) (lf 1144046262788145326)) (node (node (lf 86322065875085) (lf 125357748158536) (lf 86322065875085) (lf 86322065875085)) (lf 1144019321196232862) (lf 123709890978005) (lf 16980549845))) (node (node (node (lf 7231862348606289805445) (lf 3195139) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 92919941079177) (lf 181425459019852) (lf 6913040483)) (node (node (lf 96216999387271) (lf 3318163) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446957) (lf 132505178595473) (lf 1941613)) (node (node (lf 47830836371463) (lf 123155906297886) (lf 47830836371463) (lf 47830836371463)) (lf 33539064504349) (lf 123709622509781) (lf 141303419314385)) (node (node (lf 3468267126628559273998) (lf 139652339056726) (lf 3468267126628559273998) (lf 3468267126628559273998)) (lf 55531042054213) (lf 9298167940976811344076) (lf 2056315))) (node (node (node (lf 11208417415) (lf 3293463) (lf 11208417415) (lf 11208417415)) (lf 1532077) (lf 14832738501) (lf 9003056068993060733092)) (node (node (lf 1204243) (lf 86871082516496) (lf 1204243) (lf 1204243)) (lf 132504104607917) (lf 6107603027) (lf 139104396091565)) (node (node (lf 144128933447761928) (lf 1474612) (lf 144128933447761928) (lf 144128933447761928)) (lf 139100906021045) (lf 6376104027) (lf 1007699)) (node (lf 53328528793625) (lf 1026932878649892996) (lf 69825364451415) (lf 563017031416119356))) (node (node (node (lf 84122371432583) (lf 3326251) (lf 84122371432583) (lf 84122371432583)) (lf 11611185293) (lf 7449731087) (lf 9076843046387410583718)) (node (node (lf 46732801122323) (lf 1245208) (lf 46732801122323) (lf 46732801122323)) (lf 33538661720085) (lf 522468140014665748) (lf 13503584177088541540430)) (node (node (lf 102814874558611) (lf 1884262) (lf 102814874558611) (lf 102814874558611)) (lf 69823350956091) (lf 68725718605909) (lf 2056371)) (node (lf 10773348927599370608644) (lf 113812943986823) (lf 140202833862863) (lf 9445872510601273245884)))) (node (node (node (node (lf 4630814725) (lf 141304358904033) (lf 4630814725) (lf 4630814725)) (lf 1324114368627269638) (lf 119310502125765) (lf 53332622934048)) (node (node (lf 95117487743109) (lf 3162443) (lf 95117487743109) (lf 95117487743109)) (lf 11745419407) (lf 53331750395921) (lf 128108608659657)) (node (node (lf 99516339626117) (lf 125354795368476) (lf 99516339626117) (lf 99516339626117)) (lf 8254906427) (lf 135804653084887) (lf 62129722499121)) (node (node (lf 121506572181645) (lf 139651399532616) (lf 121506572181645) (lf 121506572181645)) (lf 141300197744829) (lf 121510733455517) (lf 16443416757))) (node (node (node (lf 4764803079) (lf 3293443) (lf 4764803079) (lf 4764803079)) (lf 128104984289445) (lf 14631420108) (lf 1876069)) (node (node (lf 96217938911367) (lf 3178861) (lf 96217938911367) (lf 96217938911367)) (lf 62126769446929) (lf 132506252353741) (lf 68727060930637)) (node (node (lf 87421443301511) (lf 138549069316126) (lf 87421443301511) (lf 87421443301511)) (lf 35738221912093) (lf 123709622509721) (lf 9445818464107210014896)) (node (node (lf 105014032031887) (lf 138553498501216) (lf 105014032031887) (lf 105014032031887)) (lf 55531042021381) (lf 9298154428528259072156) (lf 8523833435))) (node (node (node (lf 1122313) (lf 3326241) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 14832738445) (lf 61029942616135)) (node (node (lf 10134659219) (lf 109960827043856) (lf 10134659219) (lf 10134659219)) (lf 132504104607889) (lf 14430150867) (lf 1135039063399366828)) (node (node (lf 119307280490633) (lf 123157382692916) (lf 119307280490633) (lf 119307280490633)) (lf 139101174472885) (lf 4501428942933745877018) (lf 4501537042519412064306)) (node (lf 53328528777241) (lf 47834058006599) (lf 52232641437727) (lf 563013732344234044))) (node (node (node (lf 110511187370119) (lf 3309875) (lf 110511187370119) (lf 110511187370119)) (lf 15906218125) (lf 16040730831) (lf 62129454243941)) (node (node (lf 46731190509573) (lf 117657945423896) (lf 46731190509573) (lf 46731190509573)) (lf 846776247694688404) (lf 9003002018649834406084) (lf 140203907735783)) (node (node (lf 837756402579759250) (lf 109964048269376) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823216607263) (lf 68725987057749) (lf 9224480056518695862450)) (node (lf 99517145063557) (lf 127008023109831) (lf 122610245099679) (lf 572024230805094494))))) (node (node (node (node (node (lf 141838207991812) (lf 141304358887615) (lf 141838207991812) (lf 141838207991812)) (lf 125905692565637) (lf 963883583378350214) (lf 140202699514015)) (node (node (lf 92919001325701) (lf 3211583) (lf 92919001325701) (lf 92919001325701)) (lf 7449485359) (lf 16040845519) (lf 7047274569)) (node (node (lf 99516071190675) (lf 138548666662936) (lf 99516071190675) (lf 99516071190675)) (lf 1098981675319459988) (lf 9003002018649834291348) (lf 140203773452495)) (node (node (lf 1286173) (lf 126456722931776) (lf 1286173) (lf 1286173)) (lf 140200686117051) (lf 68725718556749) (lf 958517))) (node (node (node (lf 13221568645) (lf 141304224555201) (lf 13221568645) (lf 13221568645)) (lf 95668787273862) (lf 8560262142083443769540) (lf 141302345474265)) (node (node (lf 774704907479523460) (lf 3342667) (lf 774704907479523460) (lf 774704907479523460)) (lf 8781505959783715618958) (lf 101553901283135817486237712) (lf 132506789388489)) (node (node (lf 7822122132367603810436) (lf 92369580261406) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16845889723) (lf 135804653068439) (lf 132507192107241)) (node (node (lf 990895282651824268) (lf 138552693194836) (lf 990895282651824268) (lf 990895282651824268)) (lf 140750441922748) (lf 139103322218701) (lf 8523800679))) (node (node (node (lf 9597689991) (lf 3326223) (lf 9597689991) (lf 9597689991)) (lf 1044928033423917192) (lf 6241755205) (lf 4280113054993776934948)) (node (node (lf 1771031555610981269512) (lf 3309935) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 106114751783057) (lf 132506252353681) (lf 13429734148748914294828)) (node (node (lf 711652314142883974) (lf 109962437656616) (lf 711652314142883974) (lf 711652314142883974)) (lf 68723570810909) (lf 123709622395033) (lf 1007733)) (node (node (lf 999903581552459926) (lf 139653278580836) (lf 999903581552459926) (lf 999903581552459926)) (lf 125908377215173) (lf 53332690034719) (lf 17114816731))) (node (node (node (lf 40133315338245) (lf 3211559) (lf 40133315338245) (lf 40133315338245)) (lf 4094009357) (lf 6376005711) (lf 4353900032388126785574)) (node (node (lf 14161207443) (lf 131951059927056) (lf 14161207443) (lf 14161207443)) (lf 12550840499) (lf 14698569875) (lf 69826572574823)) (node (node (lf 118757524684936) (lf 139650057355316) (lf 118757524684936) (lf 118757524684936)) (lf 139100905971885) (lf 14967070875) (lf 2007219)) (node (lf 53330676293649) (lf 56630687948871) (lf 105785658223678075989245982) (lf 141304224522429)))) (node (node (node (node (lf 9798992004) (lf 9445881521099733975230) (lf 9798992004) (lf 9798992004)) (lf 1026919682631049348) (lf 44535120453701) (lf 9371950412022486253726)) (node (node (lf 110511187435657) (lf 3326271) (lf 110511187435657) (lf 110511187435657)) (lf 7449468943) (lf 1712209) (lf 7047258185)) (node (node (lf 117110136283283) (lf 98966515908636) (lf 117110136283283) (lf 117110136283283)) (lf 532521) (lf 423386199232135190) (lf 1144046262788341966)) (node (node (lf 51129505521677) (lf 116561655005256) (lf 51129505521677) (lf 51129505521677)) (lf 140200551866527) (lf 105180088500219139439820828) (lf 7852564565))) (node (node (node (lf 11074183301) (lf 1157563658807279808) (lf 11074183301) (lf 11074183301)) (lf 7046832169) (lf 8560262142083443769480) (lf 1153045214564942032)) (node (node (lf 9961593105863934074886) (lf 3277149) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 62126769446959) (lf 114912858284177) (lf 1080992019110461640)) (node (node (lf 47830836387863) (lf 109961766567966) (lf 47830836387863) (lf 47830836387863)) (lf 1548349) (lf 9076770979996205891734) (lf 132507057856721)) (node (node (lf 34636696870935) (lf 126458199326806) (lf 34636696870935) (lf 34636696870935)) (lf 1613893) (lf 121510330736797) (lf 17114783959))) (node (node (node (lf 10134610055) (lf 3211543) (lf 10134610055) (lf 10134610055)) (lf 483375) (lf 14832771277) (lf 9003074085041039229124)) (node (node (lf 936845489248256140) (lf 3219847) (lf 936845489248256140) (lf 936845489248256140)) (lf 97318390276241) (lf 8855446076609772716176) (lf 132507057823949)) (node (node (lf 18143619751945) (lf 131952670539816) (lf 18143619751945) (lf 18143619751945)) (lf 106115557187741) (lf 1008925627905540248) (lf 974931)) (node (node (lf 18144022470673) (lf 138554572243056) (lf 18144022470673) (lf 18144022470673)) (lf 117111747289221) (lf 69825498701903) (lf 68727732019293))) (node (node (node (lf 40134926016521) (lf 3162411) (lf 40134926016521) (lf 40134926016521)) (lf 11879686285) (lf 5302181903) (lf 9076870068535266394310)) (node (node (lf 15944596496403) (lf 86871619387416) (lf 15944596496403) (lf 15944596496403)) (lf 33538661834789) (lf 522468140014780484) (lf 69826572574767)) (node (node (lf 87421711769747) (lf 1753174) (lf 87421711769747) (lf 87421711769747)) (lf 9298023808194401632412) (lf 53332555817045) (lf 2023603)) (node (lf 55528894341157) (lf 12027736550504854511622) (lf 123710025162959) (lf 9445872513900345000124)))) (node (node (node (node (lf 1409392645) (lf 141304359002353) (lf 1409392645) (lf 1409392645)) (lf 56627600613383) (lf 468414498119122952) (lf 53332689952801)) (node (node (lf 7379454313395251101828) (lf 3211591) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702671) (lf 53331750395977) (lf 62129453998121)) (node (node (lf 99516071190661) (lf 116558702215196) (lf 99516071190661) (lf 99516071190661)) (lf 4228358203) (lf 122610110882003) (lf 1974385)) (node (node (lf 103914386186381) (lf 126457259802696) (lf 103914386186381) (lf 103914386186381)) (lf 1581121) (lf 139103322218715) (lf 16980549813))) (node (node (node (lf 1105927) (lf 3227907) (lf 1105927) (lf 1105927)) (lf 128104447402149) (lf 1695949) (lf 194620404039779)) (node (node (lf 113809185431687) (lf 3228003) (lf 113809185431687) (lf 113809185431687)) (lf 35737416572945) (lf 123709085556937) (lf 68727060930661)) (node (node (lf 10256524826167014998022) (lf 125354929586206) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 68723570860085) (lf 119311441764553) (lf 141303419314353)) (node (node (lf 87421577519247) (lf 125359358771296) (lf 87421577519247) (lf 87421577519247)) (lf 46734143692805) (lf 8265136760400524181660) (lf 8523849851))) (node (node (node (lf 13355901063) (lf 3326231) (lf 13355901063) (lf 13355901063)) (lf 1532079) (lf 15906480325) (lf 9003074083391570215076)) (node (node (lf 1543675923) (lf 98965710602256) (lf 1543675923) (lf 1543675923)) (lf 106114751733905) (lf 5704933395) (lf 132507057627309)) (node (node (lf 84122774184073) (lf 105565196386356) (lf 84122774184073) (lf 84122774184073)) (lf 139100906021021) (lf 8255152219) (lf 1007667)) (node (lf 53328528793617) (lf 1026937276696404100) (lf 52232909938719) (lf 563017031415988284))) (node (node (node (lf 92918464454791) (lf 3178801) (lf 92918464454791) (lf 92918464454791)) (lf 15906218149) (lf 4058707078566841466894) (lf 9076870068535266164902)) (node (node (lf 46731190542357) (lf 105563317338136) (lf 46731190542357) (lf 46731190542357)) (lf 4279914870218672078868) (lf 121510599237781) (lf 13503521126143398363182)) (node (node (lf 120407060603027) (lf 1966192) (lf 120407060603027) (lf 120407060603027)) (lf 69823350956079) (lf 51133398294557) (lf 1859795)) (node (lf 99517413531813) (lf 127008023060679) (lf 123710025097375) (lf 2089087)))) (node (node (node (node (lf 2508919334607006007301) (lf 141304358904001) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 96218610196615) (lf 119310502125705) (lf 53332622835744)) (node (node (lf 95118293082253) (lf 3195211) (lf 95118293082253) (lf 95118293082253)) (lf 16040452263) (lf 62128917192777) (lf 128108608659625)) (node (node (lf 117108525670533) (lf 126454307012636) (lf 117108525670533) (lf 117108525670533)) (lf 12819341499) (lf 122610110881943) (lf 508967238281003088)) (node (node (lf 846763051944411276) (lf 123159530176596) (lf 846763051944411276) (lf 846763051944411276)) (lf 141300197744817) (lf 139103053766813) (lf 2023543))) (node (node (node (lf 1543626759) (lf 3318163) (lf 1543626759) (lf 1543626759)) (lf 128104447385737) (lf 1679437) (lf 59930162520133)) (node (node (lf 113810124955783) (lf 3309933) (lf 113810124955783) (lf 113810124955783)) (lf 91880723694654925561987088) (lf 123709085556881) (lf 68727060930605)) (node (node (lf 118208171548823) (lf 139648580960286) (lf 118208171548823) (lf 118208171548823)) (lf 68723839311917) (lf 119311441666201) (lf 8892402629997261095088)) (node (node (lf 105014031999119) (lf 139653010145376) (lf 105014031999119) (lf 105014031999119)) (lf 11953940561512800755716) (lf 9298167940976408625308) (lf 8523833403))) (node (node (node (lf 13745036271623) (lf 3178789) (lf 13745036271623) (lf 13745036271623)) (lf 4094042157) (lf 15906480269) (lf 61029808365639)) (node (node (lf 10403094675) (lf 116557896908816) (lf 10403094675) (lf 10403094675)) (lf 8855234388183685070992) (lf 14698586323) (lf 1080994217999302828)) (node (node (lf 84122707067016) (lf 125356405981236) (lf 84122707067016) (lf 84122707067016)) (lf 106115557073053) (lf 14967087323) (lf 2023669)) (node (lf 53328528777233) (lf 56630151028807) (lf 69825364418591) (lf 141304224768189))) (node (node (node (lf 110512261111943) (lf 3326259) (lf 110512261111943) (lf 110512261111943)) (lf 8707709976289488437388) (lf 14027448463) (lf 7047274597)) (node (node (lf 46732801187861) (lf 123155503644696) (lf 46732801187861) (lf 46732801187861)) (lf 1098981675319574692) (lf 8117540287063797563540) (lf 132507192058031)) (node (node (lf 981871590655615122) (lf 116561118134336) (lf 981871590655615122) (lf 981871590655615122)) (lf 11732417495893935505438) (lf 53332555767837) (lf 2007157)) (node (lf 125906229469349) (lf 118211393151111) (lf 140202699612319) (lf 572024230805094462))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14324eac30f1285 0x1a0c4bb49d787c2 0x20400749d992ea 0xc1a4eec07513b7) (w 0x7f417ec2fd0ece 0x1edc40049df823a 0x278e269851093c3 0x27961398275033d)) (q (w 0x279e3e9875509dd 0xe1e1c3838b04b1 0x27a63a787551001 0x3a4f5c6a50855) (w 0x18ca4f6c07d0112 0x1d3c28749ef9042 0x1164054450f8a2a 0x1fd43b087f08a2b))) (q (q (w 0x1fc61ad83008e9f 0x1fd63d786010a51 0x19624f8c3e10a1d 0x30a329c6530ec6) (w 0x1b9c3ff4659854a 0x1db43b9880a93e7 0x1b3401883d493eb 0x1f0c3f584fd0a02)) (q (w 0x6124fbc4df0f2a 0x27e60d081a70642 0x27ee3a8875b0a21 0x13fe283876509fd) (w 0x141e3ca87c10fd5 0x14b24fec4d309e1 0x280609f89ff8f5e 0x280e0838117001d)))) (q (q (q (w 0x3a502c7b70fad 0x282609c8a07827a 0x14ae295876d0a61 0xc02298c5ef07e2) (w 0xf242814a0b8ebe 0x257a507c123141b 0x28464b189650d9a 0x962509c7690fd5)) (q (w 0x198a50ac3850712 0x206c3f74a178c6a 0x46c2804a198f82 0x2876467889e9437) (w 0x1fba50fc38d0385 0x1e5c50c4a218f82 0x20843164a2386ba 0x264c2a2899e944b))) (q (q (w 0x151c2a1898e944f 0x1a0c3914a27944e 0x264c29f89aa9453 0x14f42a389909457) (w 0x1d643234a2b9456 0x25f42a2897e945b 0x28c6355864e945f 0x14ba519c3f70ce9)) (q (w 0x1edc3fe4a3587ee 0x28e63aa87fc946f 0x1e1427a4a3b8a1a 0x13f251fc57f147b) (w 0x151c4df4a418786 0x151c49a4a43933a 0x1f043f64a45925e 0x286e3ce8a1a948f))))) (q (q (q (q (w 0x25b2524c3f90a55 0x2882525c96b0a8a 0x1e843ff4a4d9032 0x29464278136949f) (w 0x245a529c1f704b1 0x96252ac90f0236 0xf0c27f4a57859a 0x296e16c83ac94b3)) (q (w 0x18ca52ec45f0fe5 0x151c48d4a5f8986 0x46c4ac4a61922a 0x46c4b64a63931e) (w 0x1d3a533c95514cb 0x20fc42a4a698d9a 0x1d9c3ba87ec907f 0x259c08d89a890ab))) (q (q (w 0x29b63d0880094d7 0x2002514c6e71451 0x22d44524a6f8f6a 0x29c6128843510e6) (w 0xd441b0870304b1 0x29d6174830094e7 0x11d451d4a77821e 0xb641d2447588de)) (q (w 0x29e61fc800e9477 0x1cf253dc1f705f9 0xd743f74a7d8e06 0xeaa540c79714ff) (w 0x210c43a4a83871a 0x4540b0487584a2 0x2a1e26e8500950b 0x13ca544c059048d)))) (q (q (q (w 0x1e5c3f74a8b89a6 0x1f1412c4a8d86d2 0x28063028a00951f 0x256a428c8cb10a1) (w 0x256e52a8113022a 0x2956216844d085d 0x215a548c5c10c3d 0x9ac12c48579086)) (q (w 0x2a56369874e9527 0x43427f4a978b66 0x240254cc3c30b5e 0xc0254dc9050d16) (w 0x1b6c12c4a9d86d2 0x2a862be8906953f 0x191a551c2d90495 0x1e145454aa58c6a))) (q (q (w 0x2a9e2f48a489517 0x15aa554c7bd1001 0x169c3144aab8f86 0x2abe366873c955b) (w 0x2012439c87304a1 0xa6c1ca4ab18dce 0x88c1244ab3863e 0x16ac5464ab58d4a)) (q (w 0x2ae64148742956f 0x157c55dc4550879 0x2af631886330902 0x5de27381770ad5) (w 0x2afe31a86e70cc5 0x2b0616681f70495 0x504561c13b001d 0x2b1e0898168958b)))))) (q (q (q (q (q (w 0x2b2635682d90491 0x1f5a565c3630759 0x1f72566c585068e 0x15843be4acf8d6e) (w 0x2b4e2d78a5895a3 0x2b5614d82930745 0x32a56bc11102d1 0x159c3044195832a)) (q (w 0x2b6e1e3865495b3 0x1bdc21a8a1d1181 0x2b7e1d7841295bb 0x20da570c7c11015) (w 0x1c4388ae39196 0x9c413b824a95cb 0xd9c12c4ae78dc2 0x1dec3f3850495d3))) (q (q (w 0x2ba2575c30305fa 0x2b8c4504ae986aa 0x1f52571c435000e 0x294c1814aed8d6a) (w 0x2bc646588a095df 0x1432579c7530c89 0x15aa57ac7a90b96 0x193a57bc1730b3e)) (q (w 0xdac12c4af98db2 0x210c420435786ae 0x210617480ea86d7 0x13bc421c7590c85) (w 0x29d60858a7495f7 0x1432537c37314dd 0x1f4a57ec4d30f52 0x1f0c3be4aff8f6e)))) (q (q (q (w 0x15fc07f84f09603 0x1adc4bb4b038f22 0x127c3104b0592e6 0x11e436b843c960f) (w 0x1cea584c7430e7a 0x1b8c585c74304e2 0x1f2412c4b0d8e76 0xeac1af8a14961f)) (q (w 0x129430f4b11875a 0x2c561da84ee9627 0x1f4a58bc0f7121d 0x2c663c586510d6a) (w 0x20de41c8837000d 0x1b8a41cc78b0fad 0x2c6e39e874308a2 0x266258ec32f0fad))) (q (q (w 0x257a58fc9950d6e 0x2322590c959076a 0xed44b54b2390ea 0x11243e94b2592e6) (w 0x2ca60768a3c964f 0x962595c2e9001d 0x1a5c20c4b2d8442 0xedc4ca4697893e)) (q (w 0x2b941284b2f877a 0x2cc624f841295cb 0x1f4a438c87104a1 0x190a599c4f10eaa) (w 0x228421a4b358ea6 0x2cde1a682589143 0x2ce61b2835304b1 0x2bbe3ba832315dd))))) (q (q (q (q (w 0x13bc59dc7550fad 0xed43468412967b 0x17fc0b9856a967f 0x9cc1804b418f8e) (w 0x2c5e07d8b169687 0x2d1624f84a511b9 0x19425a3c09b034d 0x1d5c4004b498db6)) (q (w 0x20cc41880069697 0x20ce2bf84f09063 0x2bf25a6c57f0c39 0x17fc40a4afd8b96) (w 0x2d462e0861c969f 0x24425a9c7c11019 0x4bc4954b558afe 0x1bdc1ba8b2296af))) (q (q (w 0x2d663fe8801051a 0x3a5adc5d31261 0xf4432a4b5d804e 0x2d86019800e96bf) (w 0x1e245b1c6b70fa5 0x2d9e0b781a296cb 0x1f5a5b4c09f019d 0x127c4ce4b6b8eae)) (q (w 0x2dbe0b780ea96db 0x27f25b8c38f1029 0x2dce07f87910afe 0x34406584530991) (w 0x2dde04680d096eb 0x10625bcc5b10a01 0x74c30e4b7b80ba 0x2dfe26e852c96fb)))) (q (q (q (w 0xca619583290ef9 0x2e0635f83450fa9 0x287621a8a1d1165 0x1f245b845e78bce) (w 0x2e0e14e80c296e3 0x144a5c2c09302d1 0xaf41cd4b878256 0x2cde1ac8b368737)) (q (w 0x2dda5c4c789159d 0x77c30e4b7785b6 0x2e3626e85029717 0x2e3e2ef83791001) (w 0x20e61a3858b1071 0x1cf25c8c58b13f9 0x3125c9c74308a2 0x9ac1064b95853a))) (q (q (w 0x2c143c487d4972f 0xcbc1ae89790f6e 0x9ac1d64b9992e6 0x2e6e180802f041a) (w 0x2e761f085df0a1d 0x144c5cfc7590cc5 0xe9c1638b369743 0x3dc4884ba38756)) (q (w 0x28542ef892a974b 0xe9c36d8386974f 0x2ea63e0835d0fda 0xe9c1d682d3070d) (w 0x9ac17f4bab86b6 0x2eb613887ed0eea 0x7225d7c4a30831 0x2e40684bb18182))))))) (q (q (q (q (q (q (w 0x2ed637387fc9767 0x69a5dbc58b09e1 0x1c2412c4bb9813e 0x2ef62f785289777) (w 0x2efe27185e90a51 0xbf25e0c4e50a5d 0x9625e1c3ad04d6 0x195a5e2c34f06be)) (q (w 0x1e3c2794bc7875e 0x2f2e31a86649793 0x1e2c3db858b0fad 0xb9c10682fe979b) (w 0x2e6c17f4bcf84aa 0x2f460f582fc9737 0x29c25e9c4830e29 0x59a5eac6f10de6))) (q (q (w 0x1b9c5e54bd78096 0x5a4012830297b3 0xb241d54bdb822e 0x2f7e3a9866297bb) (w 0x169c5f0c4b70c65 0x1e2436287da97c7 0xeb416a8a148fb7 0x12c43184be5874e)) (q (w 0x1f6e1a487da97cf 0x2fa625885ef0c61 0x2fae2f485990c59 0x27825f6c6b70fa9) (w 0x1adc3244bef86e6 0x59c011816297e3 0x2fd608982fc97e7 0x27725fbc0570cf1)))) (q (q (q (w 0x27760b38163020e 0xeaa5fcc4a30835 0x2cdc50a8bfb8526 0xb4c50a4bfd86b2) (w 0xa9a5ffc3a7075a 0x2ff450a82c70172 0x2ff65ff8359166e 0xe1c59b82d30759)) (q (w 0xc02600cba30716 0x15b407687ef0eea 0x199a601c4ef09e6 0x2812602c63507c2) (w 0x30262b68c078f02 0x140427f80e716c1 0x49a604c3031812 0x209c3f785a30b56))) (q (q (w 0xcb2605c009001a 0x1e844f04c0d82e2 0x2dfa608c5df181f 0x9417e4b7f8a6a) (w 0x3b45e84c138046 0x305e18988f4982b 0x162c269878109e1 0x25bc60dc9111833)) (q (w 0x3b4089896d12f2 0x59c0af85430a7a 0x209c11380550096 0x30761158ad5074e) (w 0x25ea60fc35b1221 0xcbc610c58b180e 0xd745328979183e 0xa4c59b4a659042))))) (q (q (q (q (w 0x299660e8a650756 0x307e34c8689132d 0x150c603858b12d9 0xba45ae85029847) (w 0x7ac1184b5d8ef6 0x2f344b68b5d0606 0x58c0b4805500ba 0x25dc4bd86951846)) (q (w 0xa4c1d588291042 0x8444bc8911166e 0x29941ad835d065e 0x12c1134a65983a) (w 0x1541134c1d82be 0x30644bc4c258536 0x1f1454f4c27904e 0x15b459287ef0e9e))) (q (q (w 0x2a7e26989fd09e6 0x25e2614c6cd0fd9 0x25bc6138c19153e 0x14f42a389110f0a) (w 0x59c076811314ce 0x89c59b804b183a 0x8ac612829b05da 0x269437389a2953f)) (q (w 0x2ac63d08ab0983b 0x25ba532ca9f14c9 0x150c29e896d09a6 0x30ae1f08512953f) (w 0xbf2616cbcd1345 0xeb460c826b01da 0x30be410838706b2 0x3b45928205060d)))) (q (q (q (w 0x24ac50a8bb709de 0x308c607832f0bbe 0xdcc2c58c2f12f6 0x150c4b687850a8e) (w 0x10f405b80cc9863 0x165c31280ab05be 0x57450186d90d9a 0x2e6c3f687ef022e)) (q (w 0x96417383270602 0xd741d68295175a 0x24446188979104e 0x2e6e4138ab68c4b) (w 0x2e9a618c2951525 0x25ec0d38c0f04ea 0x30c41d688210c4e 0x1dd41738b9b12f2))) (q (q (w 0xd6c0898301060e 0x18961b9822b0c4a 0xc1a5d3c04d0ce9 0x30ce1ac83ad04d6) (w 0xc0418382e71861 0x15c0af4c35875a 0x17d433c8407009a 0x1eb440688130ee2)) (q (w 0x244261bc5470a7a 0x309e0768113184e 0xc0418382e71525 0xc1e59b83a7184e) (w 0x19e4549c3db0831 0x30e6180876f0ef2 0x25e44888c371841 0xcbc1ae835b0742)))))) (q (q (q (q (q (w 0x25b42a3896b1872 0x2a4c02d4c218a86 0x30840ac815d1406 0x23644bb806f0946) (w 0xb1c14c82970592 0x1a642a1896d060e 0x25ea0acc54712d6 0x20844bc89111846)) (q (w 0xeac197835d06b6 0x18940ac815d8746 0x25e20acca65153e 0x1bc5d74a6586ba) (w 0xb1c16488d912ee 0x25d41f0815d060e 0x307c312896d12d6 0x2a7c0ac85470a86))) (q (q (w 0x2eda0acc53d12de 0x1e944f143078f0a 0x2a7e08d85029527 0x1b3416f84b30199) (w 0x83421e80ab009e 0xa5413881571406 0x30d417f85a70b2e 0x1fbc3f683ad074e)) (q (w 0x12ce413835d1736 0x3b40898bb71221 0x2e6e2698785186a 0xe1c2c58a0512f5) (w 0xcbc1ad83591222 0x309c5cd4c218f0a 0x2e6e3b78c210602 0x1fc41978bcd1221)))) (q (q (q (w 0x2084613897b0602 0x30865ed8ac512de 0x2f342e0881112f5 0x2cdc14c89111526) (w 0xe9c1d5832f06b6 0x12cc4bc8b9b1842 0x8ac0958ac512de 0x2e6e3b78bdb0ed2)) (q (w 0x1ebc610c9fd12dd 0x1e141978c0712f6 0x14ac2e08c0e986f 0x30641c3896f12f6) (w 0xbfc1d6837304d6 0x162c3b78c37074e 0x30e63738a36986f 0x1ec429589750b82))) (q (q (w 0x309c4bb897b12de 0x1e7c61b88291042 0x134089891101da 0x2e6c0b181671406) (w 0xa5436682de986f 0xbfc1d6826b041a 0x209c1ae87ed074e 0x2e6c4ee8c3712f2)) (q (w 0x8ac3b4876f17b6 0x1b344ee82de986f 0xc9c5e784b30fda 0xa545d6825905ce) (w 0xe9c61a83ad022e 0x564115897906ba 0x12cc41389788967 0x30ee31c86788967))))) (q (q (q (q (w 0xc0461ecc131655 0x44c5638049187f 0xe845d94c4186b6 0x309c562896e9887) (w 0x59c0b4811714ce 0x2f443244c4585da 0x25cc5828b251732 0x25b44b7879b184e)) (q (w 0x150c29e854702b2 0x20a44bb86950f02 0x8325ccc82112f6 0x311e5ae830317b6) (w 0x24445e6896d0f3a 0x55c197835b06b2 0x177c5494c498092 0x1e744b7892b12da))) (q (q (w 0x304c61f8ac51412 0x312e02481570256 0x2f344b68b5d1811 0xd6c62489110f36) (w 0x55c0248c4b065e 0x25d461b8c3a9813 0x2c1437286e70f36 0x14ac2e087d3146e)) (q (w 0x162c025804d12de 0x299c5018c271222 0x311460481630226 0x25ec3d087b71732) (w 0x20a4410878112ee 0xbfa5ccc2ed0456 0x19d2613c7630ef2 0x2e5c17e4c378f5a)))) (q (q (q (w 0x1d8c3bc83029877 0x1e7426e8a9e9897 0xeb46098c3a989b 0x18cc2af85bc9877) (w 0x16f6367872f0c62 0x116c397c4510c65 0x19545ae85bd0dc2 0x9c5ed8c4b0cae)) (q (w 0x1d0a2dec79b004a 0x1a5aec6a70986 0x17a4295436b86d6 0x31462f8852a989f) (w 0x25ba037c06f0835 0x45c5338ac51722 0x2b1c0b4891101da 0x2e463c082ed02ce))) (q (q (w 0xeac1648b050fb9 0x24444bd858b070e 0xd6c1ac8b371892 0x58c61d8781065e) (w 0x162c59284f49877 0x44c083891113da 0x30ee3c08c3b01da 0x58c6198049188d)) (q (w 0x30ec4b68a670f3a 0x30ee5c882ed0456 0x2e6c54985c11025 0xf1c54f4b9b8256) (w 0xeac14c8b9b12da 0x25ec6008387012e 0x2cdc4b780e71812 0x16f461f8ac5001e)))))))) (q (q (q (q (q (q (q (w 0x58c61980491882 0x1e6c5c887cd0456 0xdcc1d340e79876 0x25ec6038c0f065e) (w 0x30842958c510b82 0x55c488858b009a 0x3b40898a671406 0x1e041768b9101ce)) (q (w 0x203414c815c81cf 0x2444611897b185e 0x25b4197835b166e 0x16f629e896f0a86) (w 0x28544bd8c111255 0x1c925c8c373070e 0x2c1446c8b9b8946 0x2e4416a82d312ee))) (q (q (w 0x1a642de83a7075a 0x25ac3af87610f36 0x14f42a3815912de 0x25e20accb9901ce) (w 0x5660ac84b30f2e 0x12ce34a86911385 0x3422dec0b90395 0x39c5324b998166)) (q (w 0x277446c40e7875a 0x25dc4bd8c090576 0x20a44108c4512f2 0xaa411580e7104e) (w 0x20a4582864881cf 0x2c945c88359075a 0x1e5c3cd897912e6 0x25bc3c284d30c4a)))) (q (q (q (w 0x14f42a3815d12da 0x8b411780e70a86 0x2e3a073c1590552 0x82418141598f52) (w 0x12c43a1415d8f36 0x8be1ed850c845b 0xfec217462580b6 0x29965a1830293bb)) (q (w 0x5224ffc5f113fd 0x1c825a1c00b0012 0xcbc5e84c098dce 0x3086372881497a3) (w 0xade15c82b711cd 0x25a2611c3411799 0x39e0738c2f861e 0x1fca619c6350ccd))) (q (q (w 0x2e3a61dc6b50f6a 0x30125c7c7a90f6e 0x2f344764c058f56 0x305a61fc32f06b6) (w 0x2c3c40640e781ce 0x31161e3820c9883 0xeaa623c3030a06 0x240934c49942a)) (q (w 0x1b9c3344c53801a 0x168c2804c5587c2 0xd841a8825898af 0x1e4407f8bb698b3) (w 0x94c12b8370976f 0x3176013850298b7 0xaec4c44c5f82d2 0xc2c4aa4c6191b6))))) (q (q (q (q (w 0x2442073c0e718c7 0x2c3a632c9790682 0x319e409880f0e06 0x31a64cd83411229) (w 0x2bc621a8af11129 0x1adc35e8c6b877e 0x1a6434a899898db 0xd6416a83ac98df)) (q (w 0x31ce3b8865698e3 0x2c3c12c838f101d 0xd7461a83a698eb 0x20443b48812986b) (w 0x204e17481489023 0x31de01582750419 0x145232cc48b0cb1 0x1445ca4515805a))) (q (q (w 0x1460288b82972b 0x3132298c53b0a61 0x44c3f84b838a72 0x282e3b78a0a8fe3) (w 0x2b6a55ac07f1569 0x1e4c5a44adb8f32 0x2d7e3cc8b5e9693 0x301254fc79d153d)) (q (w 0x1eac4eb4c058d02 0x31e63d389f2989b 0x2baa5d6c3671759 0x1d845774aeb8f2e) (w 0x2f6633e8bd895df 0x2df223ac5db08e9 0x1e2c3e94c7b8b0a 0x2ea63c98ba898fb)))) (q (q (q (w 0x30aa601c7971805 0x20f40034c2b8f56 0x20d641a8006907b 0x942003c83b000d) (w 0x21ec172425190de 0x21be43e82e49077 0x10d2172c87f05c9 0x227c21a487b913a)) (q (w 0x21fe451843490fb 0x10d244ec8a50869 0x22dc31b4435914e 0x228e45d8636913f) (w 0x94231bc8b90c6d 0x233443d4251919a 0x20d6467883490f7 0x21f241dc8cf1075))) (q (q (w 0x232c425487d919e 0x218646588609097 0x2252434c8cb10d1 0x232c44c48959196) (w 0x227e465889e9133 0x1a452c8c51185 0x231443f4007918a 0x229e45a88aa90ff)) (q (w 0x227241ec8b51079 0x2244447489d916a 0x211e4488846911f 0x2162432c89110c9) (w 0x224443648599122 0x2136448884c90db 0x2172442c8911109 0x224443c485d9122)))))) (q (q (q (q (q (w 0x2206448888090f3 0x2eb2172c89105c9 0x1e9c5ec48918f2e 0x22d621c89f69157) (w 0x2ea223ac7a908e9 0x1ad432b48b79036 0x3a45dc7dd1173 0x13fc27088c38792)) (q (w 0x23163ca85a30a02 0x232e34c86911329 0xdba466c78917d9 0xc0c32882e70da2) (w 0x7fc3cd8c4b05fa 0x12f439d48cf8d52 0x17d421e49f78d9e 0x9ec3f74ba98bd6))) (q (q (w 0xc025ecc6df175b 0x1dd43e48a6506de 0x7fc174830297db 0x320608c800e98ff) (w 0x1adc5cd4c838212 0x1ab42174c85857a 0x1e0c4d04c878986 0xc244aa4c898f0a)) (q (w 0x1a8c37e873c9917 0x203c1518392991b 0x20da647c7c115c2 0x144428784db07c6) (w 0x17742eb889c9923 0x258c37389609927 0x271c1da899c992b 0x32661bc897a992f)))) (q (q (q (w 0x257a64dc1fd0605 0x274264ec9630d16 0x25da64fc9c70d16 0x271a650c9730d16) (w 0x24ba651c99d0d1e 0x2652652c9370d1e 0x25aa653c68b0d26 0x273a654c9730d1e)) (q (w 0x2fb2655c9c50d16 0x1a2c4d24bed8ec2 0x1a2c4e44cad9342 0x2f643f54caf8cfe) (w 0x1e043c189c497b3 0x32ce25886289963 0x257a65ac4e1001d 0x2f6265bc7830f0e))) (q (q (w 0x1f0465cc4fd08ae 0x32ee2d187950a0e 0x14125cdc6931735 0x7945834cbd875e) (w 0xa5415080ca997f 0x330e01782fe9983 0x9645e7cbcf05ce 0xeb41d38891052a)) (q (w 0x31dc0d34cc5986a 0x1d4c3e94cc785fa 0x2b8a664c7890c8a 0x28f2665c4d709aa) (w 0x127c20d4ccd81ee 0x334624d8620999f 0x1d6417e81eb0c8d 0x1e3c51e84ef01da))))) (q (q (q (q (w 0x335613b86de99a7 0x1fbc17f8cd788b6 0x33663b4876f0fda 0x2a3a66dc5c10a65) (w 0x2a3e3a787ef04e2 0x331266ec7c1101d 0x832662c35d0f2e 0xbfc180802f04ee)) (q (w 0x337e3a787ef0eea 0x2f3e1738bcf0601 0x338616982c704b1 0x10d2671c3730745) (w 0x1572672c4950936 0x1dcc2974ce78f7a 0x33ae2e3861c99d3 0x2bda676c2e71819))) (q (q (w 0x2bde3e185fd09c6 0x33be272814301d5 0x33c6085816f05d2 0x13c2679cce111b1) (w 0x22fc3654cf581ee 0x18fc3ae46cb913a 0x33e607684f299ef 0x187267dc56f09dd)) (q (w 0x33fe2b78cfd8b8a 0xe0a680c7af19b9 0x24aa127c381049e 0x1c8a1c0c97b071a) (w 0x1e8c33143838dca 0x34163e287ee9a07 0x3402683c57b19a1 0x342640d8605071a)))) (q (q (q (w 0x140267ec57319f9 0x116c3f74d0b8242 0x343e1f887f49a1b 0x1ff2688c5ad1481) (w 0x34a61dc71f1876 0x3372042c09b010a 0x1e45cc4d139036 0x34562b684f09733)) (q (w 0xea268bc6b50e3d 0x27c0654d19871a 0xdec4004d1b8166 0x347e238871e9a3b) (w 0x190a524c1451491 0x15f43104d218d6e 0x34963db88cc9a47 0x220e12888830695))) (q (q (w 0x15f466443198632 0xc643e94d278d6e 0xb41ea43198fba 0x69c2828d2988b2) (w 0x1402695c79d0242 0x34be0908d2d8a6e 0xce4698c7bb0fad 0x34d63d788149a67)) (q (w 0x1ffa507c79d141d 0x201269bc285050e 0x291a69cc285050e 0x1b943a04d3b9036) (w 0x21ec45e86c89a7b 0x346640f8d188d93 0x129c454c87b1151 0x1ec41fb85289a7f))))))) (q (q (q (q (q (q (w 0x137429b852c9a83 0x351640b8ae09a87 0x2bea6a3c25f0fb9 0x34c26a4c6c30776) (w 0x2cd43e94d318666 0x199a6a5c6c30882 0xa0c5e54d4d8086 0x18d43224d4f850e)) (q (w 0xeec6654d518f06 0x198a6a9c4f1147a 0x355e2358d5588e2 0x35661ae835b1245) (w 0x1d0a6a6c0411a99 0x18d43214d5b8dfa 0x25a441289769abb 0x19226b0c9791abf))) (q (q (w 0x164a6b1c4470896 0x20dc45780f101de 0x34b2077c8a110fe 0x1efc5364d2d89ba) (w 0x206c4c44d6586ea 0x20944e84d67902e 0x274a6b4cd67131a 0x35a44e7898b103e)) (q (w 0x35ae22586429ad3 0x1a846b6c3f70cdd 0x18d46a64d6f8dfa 0x13742824d718f46) (w 0x35d6302892a9ae7 0x1ff2619c7a31865 0x35de2e7861f08d2 0x35e6362825f0fa9)))) (q (q (q (w 0x34be3ce84dd1a5d 0x25ea6bdcb350fa9 0x1f443244d759aea 0x1b145798d789afb) (w 0x35fe36a820c9af3 0x20ba6a3c2611a8d 0x360640788150dfa 0x28d26c1c3af1ae5)) (q (w 0x2f2a6c2c4dd0a6e 0x174c6074d878f46 0x362e091800e9b13 0x363626e81210a09) (w 0x19226c7c3731001 0x111457d4d9183d6 0xb7446c4d938882 0x1efc3ff4d9592ee))) (q (q (w 0x140c22a85ba9b2f 0x366e3808ae09b33 0x1e5c1b386d5148d 0x1e5c40b8a209b3b) (w 0x110422289e69443 0x227445f86c69b3f 0x368e46486f69b43 0x2b926d2c6b50e89)) (q (w 0x15f430e4da7867e 0x36ae3dc87d69b53 0x311a6d6c8171b39 0x1e74174810f14ca) (w 0x13542774c47941e 0x20143a688029b5f 0x207c1c38c669007 0xb241c38c40900b))))) (q (q (q (q (w 0x105a620c81f05aa 0x231c37b4c678772 0x34f635a8d3c9b63 0x36ce29b84dd1a81) (w 0x10ba057c847015d 0xc8c5e74db587ee 0x140c22a83d48647 0x2c0878db78a02)) (q (w 0x36ee3e287ec9b73 0x340457082a318e9 0x1bfc33b4dbd9b3a 0x2ba436a87ec9b7f) (w 0xebc20b4dc184b2 0x37162e9861c9b87 0x140a6e3c5850c39 0x227255dc5011576))) (q (q (w 0x22826e4c5cf0b8a 0x33ea6e5c5cf0b8a 0x1adc3924cfb89aa 0x373e2b6861c9b9b) (w 0x2ff45d182a3166d 0x12743104bfd97fe 0xb2412c449d8af6 0x128430f4dd185aa)) (q (w 0x36766ce83869ba7 0x25e26eac7750605 0xcbc59e4dd78afa 0x1adc57d4dd999a6) (w 0xbf26edc78f0afa 0x2eac46a4ddd86b6 0x10f25d5c93f1216 0x13745074ddf87e2)))) (q (q (q (w 0x378e3dc87d29bc3 0x379652a83d90859 0x89a6c5c10f1b15 0x379e33a866f053e) (w 0x37a62178027084d 0xc026f5c10f0a05 0xa8c3894cc39986 0x34066808ae11bdb)) (q (w 0x24426f7c0490851 0x37c62b6857f151a 0x141a6f9c4e5001d 0x33a6fac6d30b5a) (w 0x20326fbc2cb0172 0xc026fcc7030722 0xbfa6fdc1211672 0x1dbc3f68cc31afe))) (q (q (w 0x11f438a4d7f8ed2 0x104c235861e9bfb 0xf7c6aa4dff8922 0xecc36186429aab) (w 0xb1412c4e018f12 0x1cfc5b88e0385a2 0x355e6ab861e9c0b 0xfaa702c6fd1c09)) (q (w 0xeec4f34e07808a 0x198a704c7890d86 0x355c705c46908ca 0x38163518e049aaf) (w 0x34c059809b001d 0x230437c4e0d81a2 0x383e1f2821a9183 0x187a6ecc7891bb1)))))) (q (q (q (q (q (w 0x17ec2944e118ba2 0x35be3d78d6e9c27 0x38561de80f91479 0x61270bc4830811) (w 0x173430e4e1981c6 0x16fc21c85b89c37 0x1d7c0898a9c8b73 0x7845a645bf8ede)) (q (w 0x38762558630953b 0xa840614e1f8bee 0x30e2061c1c7038a 0x12142054c398f4e) (w 0x11740ce80aa9c43 0x334068826f0052 0x388e03e800e833b 0x3896044811702d1))) (q (q (w 0x20841c383591785 0x30d63cb8c349787 0x177c4f14e27904e 0x38ae2d184fe9c53) (w 0x3762716c6cd0fd5 0x1e246bd4dd9876a 0xed4717c6b71af7 0x38ce36883869c63)) (q (w 0x31063d686fd1881 0x102271ac3b5082d 0x14b429785ef009a 0x38e635f8a709c6f) (w 0x2e9a71dc4bd0879 0x168421e4ba78096 0x38fe35a86429c7b 0x39063d285cd0a21)))) (q (q (q (w 0x390e4a5868b129d 0x31641d2872b1a75 0x31ea395cb530e06 0x206c5a94e458ba6) (w 0x392624f861e9c8f 0x1882725c08102d1 0x4f40b34e4d894a 0x1ba41ef86629c9f)) (q (w 0x394e083800e9ca3 0xe9a72ac29905bd 0x39666388e57870e 0x396e4a386871299) (w 0x2d3272ec10702c5 0x35fc66c4e5f8ba6 0x39861f084129aff 0x5a2731c049001d))) (q (q (w 0x3c732c1630092 0x39a601381689ccf 0x2a0a622c3c91889 0x312c32a4e6b903e) (w 0x39be3d285109cdb 0xefa738c12b1525 0x8321dfc8311126 0x3b44fe4a6594ca)) (q (w 0x75c30e4e738f0a 0x30263418c089ceb 0x11b437787bf14e1 0x39de28688031002) (w 0x39e60e985d31c91 0x57a73dc79d0601 0x301a5bdc12b16f6 0x8143284e7d865e))))) (q (q (q (q (w 0xed46694e7f8da2 0x3a0e349894e9d03 0xe8a742c49f0c35 0x1e3c58a4bef97de) (w 0x3a2631c86509d0f 0x27826ecc68f1bb1 0x13742974e8b8f52 0x3a3e3d589e29d1b)) (q (w 0x3332395cd9d0e55 0x75430e4ccd876a 0xd3c6708b109d23 0xd8c2d88a189d27) (w 0x3a5e07d84f09d2b 0xdaa364c2650d91 0x3244098c12d0262 0x11da74cc8a1086a))) (q (q (w 0x11d637683dd08ea 0x348223bc7a71769 0x137427e4bb58f12 0x2ffe7498bfe9a43) (w 0xe9c40882991789 0xe8a749cb11071a 0x7ac6644e9b99c2 0x15041e384fc9d3b)) (q (w 0x3a8629a8a869d3f 0x1d3a751c06d17f1 0x130c3a24ea58b46 0x2ebe0368bae9d4f) (w 0x28f2666c58b1999 0x19f43224ea9876a 0x170c30e4eab8c6a 0x1edc5274ead8ae2)))) (q (q (q (w 0x3abe2618630949f 0x15642784eb18a76 0xc9461845598aaa 0x1df2759c3ad074e) (w 0x1edc3ae4eb58c72 0x13f401885009d6f 0x3aee0438ad69d73 0x2d8275ec1dd0c41)) (q (w 0x3afe17e830105d2 0x4841ad8ec18a0a 0x2a762e58a9c9d87 0x72a762c7031021) (w 0x3b264088ec7854a 0x2df2765c1d71625 0x150c50d4ecd8b9a 0x47c1e484fe9d9f))) (q (q (w 0x1c1c1f9866e9da3 0x7fc17e4ed38f5a 0x1eb437e880a9dab 0x137429c8a009daf) (w 0x3b66247862a9403 0x3b6e2f784ab0c55 0x2042702c7ad1c09 0x1e6c63f4edd8bea)) (q (w 0x3b863d8852e9dbf 0x2b2a771c3630e9d 0x24c0b24ee585b2 0x28d63d88a349dcf) (w 0x206c3c983630fdd 0x3ace75982fc9dd3 0x2042775c3c70a05 0x1fca776c7010c0e))))))))) (q (q (q (q (q (q (q (q (w 0x1fb2777c7950b62 0x1b6c3c987c106c2 0x3bce1e386529de3 0x58277ac79518ad) (w 0x3bde08881a70042 0x14ba77cc7c11bf1 0x57a77dc52d0902 0x11542814efd811a)) (q (w 0x36642804eff8a02 0x3c061fe87f49b33 0x13fa781c1d90c39 0x15c2964f058b42) (w 0x115c36f4f078a52 0x3c2e1ff852a9e13 0x5142994f0d828a 0x3c4636686509e1f))) (q (q (w 0x72a789c0550a5d 0x37b44074f15827a 0x1ec1244ded9016 0x3bae3cc8eea9e2f) (w 0x14dc688c7951a21 0x78c5894f1989ba 0x3c6e1ff85329627 0x2de63ca811516f1)) (q (w 0xe8a78ec4dd0a72 0x1ec0b34f1f942a 0x57a791c9431e43 0x2844fc4f258236) (w 0x38b63c98e2c93f3 0xfec31c8223186d 0x1da43b98f06986f 0x3ca6397874e9e4f)))) (q (q (q (w 0x2922795c8270c59 0xf142144f2d8be6 0x1b9c5274f2f896e 0x3cce1ad8ed49e63) (w 0x1d1279ac35b0345 0xf1c27f4f3785b2 0x13940754f398236 0x3cee09d810705d2)) (q (w 0x2a9e2988aa70879 0x3cf6121829b0755 0x1d026ddc6cd1b75 0x5047854f3f852a) (w 0x2a9a7a0c5ef1e17 0x1f40a083f91e5e 0x3cbe13e86e0954f 0x19527a1c4e11dd5))) (q (q (w 0x209c53f4f458c72 0x3d1e16b83ac94ff 0x3a52614c7931851 0x1f1c2b54e958f2a) (w 0x11f44084f498bd6 0x1dcc3f54f4b88f6 0x1e54226845109fa 0x1ec41fb86769e9b)) (q (w 0x3d4625187229e9f 0x3c1a7a9c27b0dc1 0x139451a4f5589c6 0x130405080d2946b) (w 0x1f041b48c288983 0x3d6625687429eaf 0x36f277cc8171df1 0xf1c2134dbd902e))))) (q (q (q (q (w 0x3d6e1f884ad0d4e 0x10ba7aec7050e79 0x11ec21443f387e6 0x157c20485289ebf) (w 0x3d8677f85bb0876 0x1d027b1c53902d1 0x44c0d14f659e96 0x3da611182469ecf)) (q (w 0x13ba79cc5451e71 0x14e45434f6b8afa 0xf1c6904a878236 0x3db6271852c9a43) (w 0x31fe3cd810718fd 0x3d0a7b7c4c30861 0x1f40b34f438212 0x1b3440b87ea9ee3))) (q (q (w 0x1be27b9c7930f82 0x24c21846f98516 0x168c3ca84fc9eeb 0x168c40c85069eef) (w 0x46c3ce83029ef3 0x3df62b687f29ef7 0x151c7bfc09302cd 0x366e2fa8d9a9f03)) (q (w 0xcb27c1c1790659 0x13e432a4f8582ea 0x33b61c78cec89f3 0x14ac29684031be5) (w 0x4440074df38f62 0xa6438a4f87820a 0x7fc17382fe9f13 0x295e1608a569f17)))) (q (q (q (w 0xd5c37f82c50e79 0xb141244f8d8e9e 0x13ec1ec4f8f8442 0x1eb43374f918062) (w 0x112c2aa84349f27 0x36163d88d849f2b 0x3e5e37e87ad0ced 0x86a7ccc0330415)) (q (w 0x3e6e33186670516 0x1d3a728c6851ca1 0xdaa7cec363104a 0x2cf27cfc0f50202) (w 0x43c4204fa18afa 0xc940c1484189c2 0x12ac25b843c9f47 0x1a1c34989c89f4b))) (q (q (w 0x3ea618f82589f4f 0x3eae3f787eb04f6 0x8601580210481 0x3eb601780230481) (w 0x26ea690c7991a41 0x26246b488210b0a 0x138c7094faf8fee 0x3e8c0e24e138f5e)) (q (w 0x2b363db8acc9f47 0x5a27d8c3450fad 0x187a7d9c0930a8a 0x14427dac4a103ae) (w 0x23c2a44fb7825e 0x29027dcc15f02c6 0x122c3894a418b42 0x11941f64fbb854a)))))) (q (q (q (q (q (w 0x1e740918c9a9f7b 0x378629b8de09937 0x33227dfc1e11b8d 0x15145074fc18d6e) (w 0x20542e085109f87 0x3df42774fc58f4a 0x3f1e3c289fc9efb 0x2df27e4c57f16f9)) (q (w 0x3f2e2bf8b7d8ba6 0x1fca51cca390a21 0x168c5434fcd9b9e 0x1dec1814fcf8f2e) (w 0x315e0ff8c571fa3 0x3f4e2d386df0fd9 0x3baa7eac2051691 0x2d4a7ebc4dd0a6e))) (q (q (w 0x14ca7ecc6fd0f5a 0x35b2336c77d0cda 0x11242094d6d8c72 0x3f762b6861a9fb7) (w 0x14ca7efc45707a5 0x1ff27f0c8150ee6 0x27f27f1c7b70b96 0x21c0b449fd8afa)) (q (w 0x36fe1108dbe9fcb 0x3eca7f3c12b0a65 0x13846234fe98236 0x207c37e8b1a988f) (w 0x1e6c1a68f8a9fd7 0x2cdc1c38bdc9fdb 0x57a5eece5918e2 0x1b9438f4e5980f6)))) (q (q (q (w 0x386e0ea8e1a9fdf 0x19d27acc7011eb1 0x297a7f8c22307f6 0x9f436f4a5f8a8e) (w 0x151c5c24ff388be 0x57c0498548970b 0x11ec3194ff582c6 0x3fe62e5861c9fef)) (q (w 0x18ca7fdc7bd0eb9 0x2bd27fec4c30a82 0x3ffe6bb84650eaa 0x1b7a800c48f0c3d) (w 0x19fc619500384e2 0x28d609d8a349867 0x3ca2802c03307a5 0xd8c54b4f298b4e))) (q (q (w 0x13fc3cc8d28952f 0x2b7a803c501034e 0xcbc8034adf8d26 0x3cbe22f8f2ea013) (w 0x3cb27c8c4551f21 0x206c7784f2d8a76 0x3f6640b8fd89de3 0x3d0a690c5371a41)) (q (w 0x1e745434f438a8a 0x28d629f8a34950f 0x363254bc825152d 0x19fc6c34d8d8f3a) (w 0x35c633f8d709b0f 0x3d3274fc7991d3d 0x14ec76d4f4d889e 0x36ee3c98dba9db7))))) (q (q (q (q (w 0x3d5a53fc79714fd 0x1a8c7c74f57902e 0x3d9e1ad8f669f1f 0x3e2a7adc5371eb5) (w 0x1a8c6df4f8b8f36 0x22d62cd88b49b7f 0x2afa462c5411189 0x1a346424abf8cfa)) (q (w 0x2fb63e08bec990b 0x36e26a8c67f1aa1 0x161c7044db98f3a 0x2a9e29f8aa69c13) (w 0x32ea566c78d1599 0x1d7c66c4cbb9032 0x2cf63c58b3c99b3 0x352257dc78f15f5))) (q (q (w 0x1e3c6c94d498f16 0x37ee3ce8dfa9b27 0x3402805c74b1675 0x1d7c6bf4d018f5e) (w 0x337e3cb8cde9aff 0x36725eec81f17b9 0x1e747604d9d903e 0x3cf61608f3c9d83)) (q (w 0x3b0a5d0c7ab1741 0x1a2c5da4ec38f3a 0x37063cb8dc0976b 0x367a6a5c7891a95) (w 0x9746bc4d9f8f16 0x11d62ed84749af3 0x19b251cc7a91471 0x1eb46c0466d8f62)))) (q (q (q (w 0x1cae40f872a9b03 0x13327c6c6a31f19 0x19da266c4cf086e 0x2afa267c6730ed6) (w 0x13846dc46738f4e 0x2afe3d48fe28cef 0x364a6a4c5871a91 0x110c6a54d938886)) (q (w 0x367e2c38d9e9a97 0x11d26bcc7891af1 0x1ebc6de44758926 0x1cae3cb872a9b73) (w 0x36f621680311bc9 0x3f8e34486911381 0x4036471867f11c9 0x10d25e0c0dd1781))) (q (q (w 0x396a807c56f0af6 0x3fcc0d34e5b983e 0x404640c8ae09fe7 0x404e3e1859f1519) (w 0x1d3a80ac63b0ef9 0x1154802501788ae 0x136c0968512a00b 0x153226dc7ab07c2)) (q (w 0x4066316862f0986 0x198a80dc07b001d 0x407e31a901d87c2 0x143420984d11979) (w 0x1b541b3874e997b 0x130c2a08628a043 0x1d643a484f08c53 0x408e01d821a8e93))))))) (q (q (q (q (q (q (w 0x4a2812c69112a5 0x2b8a813c00d0012 0x3a3c286812d07ce 0x21f445985e4825b) (w 0xecc35c86428bcb 0x14023a5c7590e96 0x10766c58505083a 0x22ce3d784e30a65)) (q (w 0x3a3e2c38b2709dd 0x13bc3eb801b1b4d 0x21240814da789e2 0x45c72550299062) (w 0x397609d8e5c9c97 0x46c3ce8a651ef5 0x40ae60289aa94cb 0x1e7454385391ec1))) (q (q (w 0x8844dc902b0236 0x2cdc52b82410422 0x1dbc04389b71326 0xbf41ad835d05ce) (w 0x1dec7e1811b03fa 0x150c0b44f619936 0x40b608d8fe4a057 0x267449785851b89)) (q (w 0xeaa817c99b122a 0x301448f503194ae 0x301a819c9151232 0x172c4f850358b0a) (w 0x266c4d989cb206f 0x40ce81a9032a073 0x26544d690371381 0x1882819d0392066)))) (q (q (q (w 0x1614250903583be 0x23ac6b4899d206f 0x8a46fb9033124a 0x20ac38b86a30e6a) (w 0x17fc21e47358422 0x1cd440a8df78c0e 0x40c41d082410496 0xcbc0fe8009072e)) (q (w 0x2d0c095835b06ba 0x40ce14f82408e6b 0x1cd281dcb3714ae 0x1dd43b78035079e) (w 0x2d0c50a82e72076 0x7f417e83591936 0x2cdc14e81c88e6b 0x11742dd855f0ac6))) (q (q (w 0x90439a802d0a0a 0x1dec3ce90310742 0x326c5a18a1505ce 0xbf41ac835d06b6) (w 0x1aa4797473583fa 0xf445af8657006a 0x3d8439a815e9e5f 0x3f0c81685391e5e)) (q (w 0xbf4625877b06ba 0x2404381fd1936 0x141239ac11b0f3a 0xb643574f2f8b76) (w 0x15c33c8241048e 0xba481d800f00aa 0x1e741818c4b0ede 0xf542824f61869a))))) (q (q (q (q (w 0x1f2c21c8561205b 0xd341ae879d17ba 0x1df45ee87b28f97 0x40ee3ce86a30f96) (w 0x24fc81ec1d31c91 0x40fe60789d1124a 0x41062e985cd1369 0x410449985cb127d)) (q (w 0x303c81f899c9267 0x24f481e899aa07f 0x24cc81f89cf1246 0x20ac1d58373207b) (w 0x20ac1d5503f8f5a 0x19e457782a30e12 0x40ec357903f0efa 0xd6c1ae879d047a))) (q (q (w 0x17347244aef85f2 0x40fe1a68a56a077 0x40f2821c7a112f5 0x19ac1538373070e) (w 0x2bbc31d8b371f1e 0x13c02b903f1e2e 0xd6429c813d00aa 0x56c7b0835b06ba)) (q (w 0x19ae08d87350a8a 0x17344d68acf1361 0x24440e985850c3a 0x24ec2c28fc0959f) (w 0x2b3e56789371216 0x266c4d981d32075 0x2bbe4e78923127a 0x329c4e1868f1331)))) (q (q (q (w 0x32c45778acf2077 0x2f740e9902e959f 0xd6c1ae8915125e 0x40be5ee904095df) (w 0x2cdc4f88f8f123d 0x40bc63d835b1232 0x2f74603893e98f7 0xcbc63d890b0b0a)) (q (w 0x1ecc80a4c7b86b6 0x1ece59b8bdd1f1e 0x1eca63dcc7b15dd 0x3c09c8acf0f96) (w 0xcbc29c879d0cd6 0xbe40f5835b06ba 0x1cd42a2815b1ec2 0x40bc4f842f98236))) (q (q (w 0x31ec49e89b31396 0x40fc78b8aef0d46 0x3c09e8055159e 0x3d840f582f909c2) (w 0x14e42a287350236 0x4ac1ad835d065e 0x295c12042f982b6 0x31fc0ff800f00aa)) (q (w 0xd3439a815b05f2 0x19ae72c800e85f3 0xbe439a811b18fe 0xc0c174866a8f67) (w 0x19ae39a811b0f3a 0x60421c85632059 0x3c923e5c4e11082 0x1e743e549b385f2)))))) (q (q (q (q (q (w 0x2b3e1ea8f2e8f97 0x239a577c709099d 0x31ee310849f0942 0x31ec4cd8b1f0fb9) (w 0x1e944b74b1f9962 0x247c35b8eaa98f7 0xd6c48e8d591242 0x239a792c35d1962)) (q (w 0x238c80688e91f82 0x2c7c1ae8f2503be 0xd74197882b15de 0x1cfc3048ec6963f) (w 0x113c58f8ec7903e 0x10dc1d5856d08b6 0x32ac667899a9e5f 0x2bbc79285851f5e))) (q (q (w 0x1134763882b163e 0x3cbc28283af08ae 0xeac5678437080e 0x21043e5817b142a) (w 0x23403d800f09c2 0x26cc02e823f046a 0x19ac0f58b3714ae 0xd341ad82f90f66)) (q (w 0x46c3ce835906ba 0x14e42a28735072e 0x19ae78b800e85f3 0x46c3ce830105d2) (w 0x1c2440a47b38582 0x5241518bf68f97 0x1abc78f815f0746 0xb0456a87b3047e)))) (q (q (q (w 0x3b5429c85450e6a 0xc0417487790ede 0xbe417e81f70f3a 0xc0417382590236) (w 0x46c17c82fd03ee 0x363c1d147b38f3a 0x25ec60790389367 0x57c09583a306e6)) (q (w 0x1514007807b1f1e 0x1e7408d830105d2 0x207c499882505b2 0xb9c12c87350a72) (w 0x1ecc16c8f1f0602 0x1e7408d82fd03ee 0xbe43d98a5b05f2 0x87c12042f992e2))) (q (q (w 0x2b3e57988cc8f67 0x57a56ac139001d 0x1cd43354af39412 0x2c7e11d81688cd7) (w 0x92433580930ced 0x46c17c8b1f03fe 0x295c3d982588cd7 0xd34174800f00f6)) (q (w 0x1e7417e830306b2 0x5a239ac7350236 0x1cd417c811b046a 0x19ac11f81688f67) (w 0x46c17c87350f66 0x23540ef890a85f3 0x74c0eb88d28cd7 0x2eec33c466b8cd6))))) (q (q (q (q (w 0x12844cc47358f5a 0x3fdc31647b3894a 0x2eee2be861a963f 0x2fde25e85a90c5d) (w 0x32ae141828b0e45 0x1b2a763c5351eed 0x3c9638f872304c2 0x2ec2797c33f0fad)) (q (w 0x9e47d44bb18722 0x7140d081a30542 0x3b7c33b4279838e 0x1642954f61821e) (w 0x1342954fa980aa 0x1aec5384faf8092 0x191e32386450892 0x3fde3d883f7177d))) (q (q (w 0x40563de85d50ff9 0x40b609785df1471 0x151c0738f7f1285 0x17542ed8a709eff) (w 0x1d8c3bb8504a05f 0x187c221861ca073 0x41062488a70a07b 0x23623a8c7511695)) (q (w 0x19fc4ba4b4b811a 0x21fc457504592e6 0x41262af860ca08f 0x86a6b6c69d1ad9) (w 0x200a825c87110d2 0x127c391504d8bb6 0x1b4c25c873aa09f 0x30f661e82fea0a3)))) (q (q (q (w 0x31aa829cbc50759 0x1b343a25055893e 0x115480b50578986 0x41665398e46a02f) (w 0x1ad435b86571201 0x90a82dc7790ece 0x273282ec249004a 0x18ca82fc7a10f46)) (q (w 0x9ec0d350618a7a 0x2cb4267506384fa 0x5047d78160a0cb 0x21ec456858ea0cf) (w 0x338404e80caa0d3 0x81c329506b8102 0x1ff4233871ea0db 0x1bcc334506f8dda))) (q (q (w 0x3e7c44f83e30432 0x86653884351142 0x1e842ed83dd0a19 0xf8c7cf88a2a0e3) (w 0x20d452848a387c2 0x41ce201867494a3 0x40a283ac7b10446 0x170c450507781ae)) (q (w 0xec457150798b92 0x13bc07e80f320f7 0xf7426987811832 0x151427f507d87c6) (w 0x42061e4811920ff 0xf2427f80230851 0x1e740918504a107 0x1ea42ef8fb6a10b)))))))) (q (q (q (q (q (q (q (w 0x421e2be84f09f6f 0x101a844c5cb1d15 0x1a6c338508b809a 0x423e3bd8a9ea11b) (w 0x46c73283011d7e 0x16433750918f3a 0x22641f650938ce2 0x100c78750959142)) (q (w 0x59c06e81689e1f 0x39360f18e4ca12f 0x18824f9c7b713e5 0x299284cc1df0afe) (w 0x4648154a659f86 0x426e3d6880c9f87 0x193a84ec03107a5 0x57a84fc6511f32))) (q (q (w 0x1eb472350a18222 0x42960738942a147 0x2f5a853c109001d 0x4240b24bd780aa) (w 0x37c00750a98276 0x137476350ab8062 0x1e5426e8eb89d8f 0x9a432250ad8b46)) (q (w 0x4fc0af50af84c6 0x42ce1b5889aa163 0x42d63dc85750fa5 0x42de3af876f05fd) (w 0x8a4789c0591e25 0x42ee02c8408a173 0xc0285ec7b70fa9 0xef409650bf8236)))) (q (q (q (w 0x3e6c41e886aa183 0x43162b88bd4a187 0x58a863c5cb0c35 0x1ae453850c9822a) (w 0x2fcc6f950cb8d76 0x126439250cd827e 0x43460298408a19f 0x1ff2869c57d1bb1)) (q (w 0x36ba86ac5cf0de2 0x22a42544daf8aea 0x85c1f48c328953 0x22a63ca8d2c842f) (w 0x125c1d98d6b0c41 0x34b61ba8d968767 0x106a86bc6ed0e45 0x15543e950d980e2))) (q (q (w 0x5347e350db8f72 0x15c467250dd9526 0x1f5286fc61d0c3e 0x29c2870c7bb066e) (w 0xed45da50e384be 0x98438f4bb58c6a 0xebc54542618e46 0x439e2bd8620a1cb)) (q (w 0x1c7a874c4430e49 0x43ae35e87d30886 0xebc233846b0825 0x43be35b871ea1db) (w 0x43c61bb837510e5 0x3b8a747c4d31d1d 0x86a771c8270b56 0x44c7fa50f390da))))) (q (q (q (q (w 0x43de3a98664a1eb 0x428287cc6e708ee 0x78431050fb810e 0x43fe2b681a2a1fb) (w 0x4406144828d0cc9 0x3b9a881c11902c9 0x9a439251058a7e 0x28b61da8a2ca20f)) (q (w 0x1942884c04d0a65 0x40441b510b8f26 0x443e2bb887ca21b 0x444623884670e45) (w 0x3ef2889c04320ed 0x206466e50b3a166 0xdac1f48512a22b 0x1af439251178262))) (q (q (w 0x35ac2774d9f9b3e 0x22bc2c84d6b8776 0x3ef4286459190fe 0x1e142ba8daa90ff) (w 0x36ae36287d4915f 0x337a7dec31b10dd 0x250a66fc35d104e 0x1e9480a51198626)) (q (w 0x1fcc3da87fca237 0x447e3dd87d4a23b 0x1882890c82112e1 0x3fbc40a51238882) (w 0x4496511897a9fdf 0x351c18c512792f2 0x70a894c725055a 0xa341bf512b82e2)))) (q (q (q (w 0x301c51b8c0f062e 0x1edc7478434a25b 0x187a897c5d50bb6 0xcfc6d5513188ca) (w 0x1a8426184269b57 0xd6c66351338a8e 0xccc88f51358226 0xedc1ee8ae28667)) (q (w 0xd7441383aca26f 0x24f44108a82a273 0x25ea89dd13913a6 0x3d9c1ad8eb32242) (w 0x44864aa89110226 0x8561f3821514e1 0x44d44918a231249 0x243c3e08ee8a27b))) (q (q (w 0x2442774c96712be 0x18f44b488f5226a 0x4464631857f0ada 0x44fe07389d512e2) (w 0x44f64b4913d11e9 0x44fc7e3514198c6 0x450e89a891ca27f 0x3a42a482091c45)) (q (w 0x1fc40b182fd02be 0x1e5c48881131ece 0x23d48a189790a12 0x44642748a930256) (w 0x15f42bf8d590ada 0x27544b8913f12d2 0x29bc1d340e981ce 0x3a46314a6f8fde)))))) (q (q (q (q (q (w 0x162457140e99f8e 0x2ada571c0fd0aee 0x1f044b889111032 0x16f61c885bc956f) (w 0x10d289fc0e712e1 0x389c4b851458762 0x34763df8d1ca28f 0x200423687bd0869)) (q (w 0x11b42c851499006 0x452e53688030f7a 0xec489b88a31ff5 0x228e07a84d3076a) (w 0x2d3407e81d314a1 0x11b444e4ffb81ae 0x1d5c3a887fd1f7a 0x11940d6861e9f7b))) (q (q (w 0xc5c400514da292 0x4534807514f8f7e 0x215c807514d8af6 0x34743fe813708da) (w 0x3223dfc0430f7e 0x216c1bf81e91a72 0x187c41f8851111a 0x4524232846f026e)) (q (w 0x15ec021900f229a 0x3ee446c446f8f7e 0xa2c118485b91ea 0x19841184d399a72) (w 0x216c7da82b307da 0x18444018d3910e6 0x21cc15980c687db 0xfb41be81ad0362)))) (q (q (q (w 0x4ac44e887d112e 0x75c89841b18086 0x215c09b885b0362 0x33ec2bd87bf08de) (w 0x6c00b801909de 0x3b406b90290026 0x275418580e91ff6 0x2a4c095850d0086)) (q (w 0x1e14274913f0c22 0x446426987a50a12 0x1bf431c8f92802f 0x227431b41b18d36) (w 0x1d72159c3dd07c2 0xd8c4b443ed8c6e 0x15d4450446f9222 0x1a9c32946618b0e))) (q (q (w 0x44cc4b047bf8d9a 0xebc4ae89631642 0x34e68a284ee90b7 0x257c4b28f7312c5) (w 0x4494774513192ce 0x15fc4ea896912f2 0x44fc00b856d0afa 0x6c8894ee98616)) (q (w 0x1e1454984ef0a1a 0x3fea889c4d30f4a 0x1e94549850d0086 0x3ba47fdd11309a6) (w 0x44fc88c830b01d2 0x44960ec8a509dd3 0x3fec2b6857f2281 0x18f489f80172232))))) (q (q (q (q (w 0x275418580e91dd2 0x5c2be8ffa802f 0x446489f830b01d2 0xec41f19136802f) (w 0x144c09a8f9e81d3 0x134c1d880e9086a 0x151c7574ee981ea 0x17742eb8ee89d5f)) (q (w 0x208c4128982a267 0x45162248724a283 0x44448998c6b0882 0x43a28a6c5d70202) (w 0x44442aa85910896 0x33948a28434a1d3 0x454641389bea28b 0x454e40d88191305))) (q (q (w 0x45468a991511319 0x423284dc6fd2135 0x42363d686390dfa 0x144a8a9c2f50fb9) (w 0x214c23585dd026e 0x134c7cf8007086a 0x25528aac0f50202 0x40644825157a24e)) (q (w 0x1b9c1f6501991fe 0x1dc432743ed8ff2 0x25c44118976a2b3 0x2b8e0798ae2a2b7) (w 0xe041ae881b074d 0x25e44aa8c2f12f6 0x44fc8aec5cd0b96 0x193a8afc30b002e)))) (q (q (q (w 0x4c20d51618d36 0x454461a898ca2c7 0x459e5e183a6a2cb 0x1c92105c6db0415) (w 0x45944b342b98572 0x458631c9160a2cb 0x258a8b1c44322c5 0x448c21a4eaf9d5e)) (q (w 0x6c814836b03c2 0x45a65ee8976a247 0xe9c8b4881f12c5 0x17344bd8c2f0702) (w 0x62c894832f0b96 0x110422486210fba 0x13b411580170616 0x2c4064516b8f0a))) (q (q (w 0xd2c1268d4704ce 0x32613281f48163 0x7d615d8d470d8d 0x8741268cab0d8d) (w 0x1f7406481f50462 0x1eec31081e90162 0x144c3ae840f0822 0xdac06b80f301b2)) (q (w 0x31ac2e6830b09a6 0x21b443288470036 0x227c21a885d110a 0x45ac44e88bf20f2) (w 0x1e1427687a522be 0x446400b85c90b86 0x207c4bb40b18456 0x4ac0b188f48193))))))) (q (q (q (q (q (q (w 0x152405883e30a26 0x457c8b58c6b081a 0x134c28484e90036 0x184407691190f4a) (w 0x8ac00b85c30b92 0x7d63c28f6a8163 0x8ac26980b122be 0x87606b8a508163)) (q (w 0x42541598eb70bc9 0x40a428980d908d6 0x2c489f424d843a 0xeac14c8b368163) (w 0x1b1a132c82122ce 0x1d4c3e987d70692 0x19445e8d4d0d2e 0x21ec1b58c2b07c2))) (q (q (w 0x1f72032c43518d6 0x110422486210316 0x170c2e480f300ca 0x6c2be822b002e) (w 0x1e943c284d303ea 0x30ac06b810280cb 0x6c21a8c6b109a 0x30bc8b4897a84cf)) (q (w 0x1104224912918c6 0x15f40fa806504ce 0x44643c284d322be 0x172c2e480b10616) (w 0x44fc11580170b86 0x2c6132881080cb 0xd6c5f242659786 0x24ac4bb89111052)))) (q (q (q (w 0xa5c78a800e8823 0x8141048ce105be 0xbf41d182e705d2 0x24ac488835b0fe2) (w 0x104438b89f306e6 0x10468a1879b12e2 0x3f1a423c12b1855 0x44c4884eb78afa)) (q (w 0x15b489088f49e2b 0x1e1426984f11832 0x25a4115830b2232 0xe8a7b5c0651d6e) (w 0x208474950298552 0x8ac7b5915ea243 0x1d7444f86609ed7 0x44c3f8841105c2))) (q (q (w 0x1edc8a1879b1222 0x429447f42e18ada 0xb864aa822b05c2 0xb82208c79b0fe1) (w 0x1e142698fc71832 0x170418591190f4a 0x177c2e5896900ca 0x8ac00b8f6b0bb6)) (q (w 0x29c2032c22b22be 0x1e146988f2f1d1e 0x8ac4ea806485c3 0xab41558d3e80cb) (w 0x23cc7dc88d68557 0x8c406381eb05fa 0x31e095803f0072 0x7ac7b5c2fd12a9))))) (q (q (q (q (w 0x31c289803d0462 0x29c431082130556 0xcbc1a4818b0322 0x31e30880ed0a12) (w 0xe041d580c912f5 0xfc14882a9185e 0x1bd421a888f049e 0xfe109889d118e)) (q (w 0x25a41c08b370745 0xf411882a912aa 0xa04109803f0a26 0x190436286b714e2) (w 0x85c69980c70fba 0x17242e19079106e 0x1f7201fc7a50b9a 0x1adc063ccc917a2))) (q (q (w 0x13a401f913e8323 0x8ac00b91190616 0x3a1c6a480fd01e6 0x1e1426984ef00ca) (w 0x2bfc1728cf6807f 0x34cc01f87b7225e 0x1e943c284d309de 0x194115830b002e)) (q (w 0x3abc590403f81e6 0x42bc1a5421391e6 0x25ec0648810842f 0x1b942e08c2f0702) (w 0x1b1435b82151796 0x1d743dd82170fba 0x36428990950c6a 0x2214081800501ae)))) (q (q (q (w 0xeec83c84351096 0x170c0fa83bd076a 0x134c2e685c90b96 0x446418587a50f0a) (w 0xfc032822b002e 0x246a002cfc7227e 0x23fc4ae8983226a 0x8563e78cf6807f)) (q (w 0x84e4ab88290425 0xfa10bc35b074d 0x15b42be858b214a 0x8ac88c830b000a) (w 0x4062002c0650c7a 0xfe4848905103a 0x1611589d50009 0x8c63c2858b0fb9))) (q (q (w 0xaae4de914712b9 0x8ac00b830b22b9 0x39cc15542e5800a 0xc2c07382e51306) (w 0x44f44aa42ab800a 0xb962b685cb0afe 0x25544bc8cdf12e1 0xc2c88c82e512d2)) (q (w 0x19431e822b002e 0x16155856d000a 0x1b7a00bcae309e5 0x28843f9845f20c6) (w 0xda43e08797034e 0x8ac4ea800480cb 0x10d2155c943000b 0x13bc07883bb222e)))))) (q (q (q (q (q (w 0x1e142698e1509e2 0x109c4be42e58f4a 0xd2e310848f103e 0x3e4c1a587711015) (w 0x25dc3d686a30dfa 0x244214434b92ea 0x109a37ac99711ca 0x129437a896b0d4a)) (q (w 0x5441a58621091e 0x1f7413181f082a3 0x542131c6b71a4e 0x10d4098851307b6) (w 0x13bc17283af0776 0x134c70a84f11d0e 0x17242e087a50f0a 0x152c15588f50b86))) (q (q (w 0x25ec27485090c22 0x20841c0821682a3 0x3dc488897112d2 0x85e3c284d309e2) (w 0x3772172d03f074d 0x85c4bd434b83d6 0xeaa0a8c15111ea 0x23fc1c6882105ca)) (q (w 0x85e47b890911de 0x1bd6410881f1375 0x1adc7e380ed018d 0x23dc4838bdd120a) (w 0xd6c52d40c78f0a 0x1f3c67a89108f9f 0x1e1426986f512ee 0x33241a58910910b)))) (q (q (q (w 0x2c147e380ed01ee 0x18f4442871712f2 0x17344b482ab018e 0x454a063c97b02a2) (w 0x25720a8cd270d6e 0x3ec58b89292242 0x10f21a5c8f51f8e 0xfc5fb87010b32)) (q (w 0x242201fc8ff120a 0x16663c289671d2e 0x3f1c442c0fb12a9 0x45a2063c0c711ea) (w 0xeec83c886104c6 0x134c4bc81f5077a 0x239600282ed0f0a 0x2f0e5e188210161))) (q (q (w 0x2f744dd4bf79292 0x24ec1c680b099bf 0x2c637a8cdf17ba 0x44ec1c6882105c9) (w 0x2c40c8893d137a 0x1e144728e7317ee 0x253a058c5c1000a 0x2434749881f02a2)) (q (w 0x2544493894101fe 0x24820a8c0050f0a 0x258c49d80ff1d26 0xb641c083aa85cb) (w 0x23962e080c905ca 0x1adc693915304c5 0xeec83c886112f2 0x54447284ef077a))))) (q (q (q (q (w 0x1704002878509a6 0x24320a8cfc70162 0x250441080ff1d26 0x24ba131c9271292) (w 0x2a0c49a8b851d0e 0x3b437a82e505b2 0x17942338d1e90c3 0x266a472c6b721b6)) (q (w 0xeec47289bd170a 0x21843c28e8709de 0x170400284d304c6 0x3b406381510162) (w 0x3a1c4be40b19f8e 0x144a284d3170a 0x5467e3898301da 0x3122058c0b112d1))) (q (q (w 0x98e41482d918e2 0x2e14430ce871339 0x144a984d301da 0x25ea472c9bf1f8e) (w 0x99466f40b18162 0x3b43c281910dea 0x9945e189bc84cb 0xd641c3426581da)) (q (w 0x395a493c3ab075a 0x249c16082cd166e 0x9961328fc6924f 0xeac1d6835f070d) (w 0x1bd44dd82d917ef 0x1adc8a98cc899bf 0x1e1407f891b19be 0x266266fc95d1f8e)))) (q (q (q (w 0x84c2774cf59d0e 0x2452109c78509a6 0x414c10980ff1d0e 0xb64410863d09a6) (w 0x33d416c83ab0716 0x84e66f882109a6 0x2bec3ee82f51641 0x2e1410986b71992)) (q (w 0x52c31e878501da 0x17342e08fc719be 0x2e14743899a8427 0x84c27889bd01da) (w 0x994155878509a6 0x31c05885cd0b82 0x2c42e680c711ca 0x24c3568f6e8427))) (q (q (w 0x5941ed8b8684cb 0x23962a38093190e 0x2c42e6821302a1 0xd6c49040b1818e) (w 0x270c4828ed501ee 0x341c82a40c781da 0x62c18c41518c42 0x1f7438f8d47050e)) (q (w 0x6c6358c6d1b3e 0x53c07484188317 0x416c3ee421381e2 0x7fc3cd832f0606) (w 0x84c18cc9011daa 0xbb40a886170316 0x3b42e185c90556 0x134c0fa801b075e)))))))))) (q (q (q (q (q (w 0x1e6c7364b218f0a 0x249a5c3c1ff0d52 0xaac59080c7103e 0x3b5407b8d5899bf) (w 0x337c67ac9c5120e 0x134c27882ab01da 0x2e1c4e84cdf8f0a 0x3adc59083af01da)) (q (w 0x337c4e989c703ea 0x2c8615580b109a6 0x337e4db8f331235 0x337c67bc821124d) (w 0x85e076821701ee 0x3b447f80f719bd 0xa1c3dd888299bf 0x3a3c3ee871f1a8e))) (q (q (w 0x31ac63684411b3e 0x3dc078851301d2 0xebc00d8319025e 0x1e943c284d309de) (w 0xc6607682ed0556 0xc0c1ac876f1009 0x11060ff879b1daa 0x110448e4d1f9202)) (q (w 0x31c3e78d1f01ee 0x17742eb88210632 0x337c07685c1042e 0xd6c49240c78556) (w 0x24244e380f71daa 0x31c67a421781da 0xaac05880ed042e 0x2f12063cfc71642)))) (q (q (q (w 0xb644088d190e06 0x38e210bc38d103e 0x1f7414087bb0892 0xc661978bc50fae) (w 0x54430b82130315 0x24a40fa821712c6 0x2c5c07c80fb12ca 0x17342e485c311ea)) (q (w 0xaac2e0878509a6 0x2044719873c8427 0x241401f82d90d52 0x166201fc8ff1042) (w 0xeb210bc4d30696 0x175c8a683190552 0xfc27782170bba 0x23cc41080ff11da))) (q (q (w 0x13a4483890111fe 0xaac2e087850a12 0x134c3d285990426 0xe1a01fc0b1018e) (w 0x84e1d383ad059a 0x3f1c0638885007d 0x7a40308418807f 0x31ac42e8f9f01d2)) (q (w 0x3fc00d8d9f228a 0x21c007406181ea 0x90449d813d018f 0x1bd414f85cd1fea) (w 0xe1c40788151042 0xd6459b876f0eea 0x1e6c76a8a570606 0x270c63f8fed03fe))))) (q (q (q (q (w 0x247210bc5c10a12 0x41f400785491d76 0x62c09c813d081a 0x142427489c5126e) (w 0x1e14095851309de 0x3fba18cc4d30f4a 0xe743b787750d6a 0x3b5462583030cae)) (q (w 0x249c18c81ff0f36 0x6c0a886171fea 0x17242e184ef075e 0x142427486110b9a) (w 0xbb42e0878509a6 0xebc45d431981da 0x3b54625832f09de 0x26dc4de81ff0f36))) (q (q (w 0x2f0c3c284d30632 0x85a18cc5c101da 0x3b4274831917ba 0x1dbc32c8fc4842f) (w 0x724196812b027a 0x295c5878171038e 0xe8c16082d7059a 0x4ac0b14319871a)) (q (w 0x103407485490a26 0xcbc3ee844918d6 0x170c0fa893b0632 0x13a430885cd0b92) (w 0x1e943c284d30a12 0x13ba0fac9cf0b82 0xb945c289992266 0x24840fa86f51376)))) (q (q (q (w 0x258c07f810101ea 0x17043d2878509a6 0x1ec11441f581da 0xb961258243191a) (w 0x1aa41c381fb0da2 0xe2c16c881f12be 0x1b4435482e48697 0x2f141c3891d03f6)) (q (w 0x3fc1c582d9103e 0xb641d683ab0696 0xaac10b81f5103e 0x31a0fac0b1007e) (w 0x58c0b48e650272 0x24a40c5840d0a92 0x62e07684e912ca 0xe8c49182a900c1))) (q (q (w 0x52c269838d0632 0xe041d142e581fe 0xb9449e80610552 0x13bc00d81510296) (w 0x7a2172c78509a6 0x10d4538885d0562 0x1f746a387bb0892 0x6c0a880610fae)) (q (w 0x3fc3c284d309de 0x52c172832f12f2 0x6c0a886170316 0x17342e485c309de) (w 0x1e1426985090c22 0xfc15582170b82 0x30c1f50162 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,57180443811881),(3,220453289377796),(11,287230199775830094490494017542),(16,792726454290980997),(31,41874596748650211712285868486227042368),(40,113260906021007),(48,2843688049508691995958978833425224938792943637),(50,77078356079875580388155540),(55,3837283095438514528273),(66,7674750854955835465861),(87,15089787958355189424134),(88,5111479212445918842839777749409856),(97,67102983763327300746215558),(99,761192459464155270),(100,141304358510704),(115,1843241),(116,27204041057644087159070738),(119,2515249074903823188992562502352900),(150,160630392903898043794177731971886906130436),(152,1842020078028251140),(168,18777373921610478107820361374666850308),(172,572024228724351007),(174,1031423832416747653),(187,9224371956933029240979),(200,448179029088841898906497097820),(202,53198529038822694076924040),(206,8154397711225463095432),(216,1148550411634647238),(250,2843688049508692015768135082175634938234667029),(261,76473302878739515617616004),(265,1153061705292939433),(266,2535593389368600766685292511404082),(267,190836674572978950896535569548758831843189610508714005),(268,778596042343668338554314863520559387100777334415676506133),(270,1106912743459423043588),(278,77380144857964064949264560),(279,896281203341713490),(280,563009332753956893),(294,421297714884445465827082614393517830291091677526224814837804298190852),(295,1432213955031851038),(296,213858904293420),(304,508967238012370989),(305,8892344059559182409887),(306,72846082639502610659614873),(307,1148624505626675192436039406879802683543453717),(316,67103500272163014149587092),(341,92365956767829),(345,30226798351064124178899015),(347,1080943079768596521),(348,4169450606598088564777),(368,2535603285634659092710122595033134),(380,8265100717857529208985),(382,103366241058964),(387,562996688168656916),(396,42373645538477885033037295595006124114),(401,9261364528668149719208),(404,9076897086833086128283),(409,563013732344012859),(427,139100905914525),(437,224851335888900),(448,106115690905630),(449,1076422440328495152),(451,140200686117036),(461,4169256928723025002513),(473,287233524912201913119432843296),(479,30225949719762040749342724),(502,67128589945346827633368782166284714034),(505,70126220906302428560302216),(520,8449478080004806123673),(526,604181237950603220591672991878),(538,224306412503116),(567,139100905013276),(570,572019280922140745),(571,572024230469492830),(590,436895898266763281),(596,33853465129440271045066768),(601,131956697014313),(608,8892253978219175354504),(614,1080987069898621072),(615,1071984270166769830),(621,463918595274121235),(636,604184865318429941228973097109),(639,990910679573102740),(643,9445881522748330311893),(647,51682885550102),(650,108313439240333),(661,999917878962077846),(664,1013428127551529110),(684,522469789684899860),(712,37480242601799905253621788),(732,1135030266232471708),(734,9408839372927086542993),(735,1139546507558756505),(754,38084705520614419095715870),(755,38084668604606074516504606),(786,3367251419139847623215925340856402),(788,77380144799411771899814089),(795,222108194734179),(803,19276098108688549960134680277521121316),(809,1062977070777794724),(816,1783494178157273166),(821,711654512695975969),(822,5071206587893929989214439466221718),(825,572019281996062790),(827,8412688192242479177875),(843,4169401049959085973512),(868,37480832969667857997201445),(869,37480722248671019093557292),(890,1157565304919687264),(892,13503584177088541343783),(917,9408979023553701093557),(919,9445800442560801079501),(922,77077544414117043620905126),(932,54432000286740),(933,4169432590550513066057),(935,1153060608667254972),(936,69825297104947),(985,1080973868241920017),(991,9335137994714801275044),(997,77078245480481981489201327),(999,9445818439364506886301),(1005,4612235513113438691357),(1016,9002880402216092672153),(1018,9408812373322977894598),(1025,69826371108926),(1026,9408947495606255362220),(1032,1153061708313116862),(1033,7896021713497137275014),(1048,213856219611140),(1049,4280081520999218257940),(1050,216055242866692),(1051,218254266122244),(1052,563017029335293981),(1053,1769946542883889170),(1054,222652312633348),(1055,3318039),(1056,959366236768223379),(1057,4280131071041755308100),(1059,680100174420918345),(1061,3252501),(1062,3350805),(1064,3252503),(1066,1153060608666992819),(1067,3350807),(1068,3350811),(1069,37887014242676285096369693758555988020),(1072,76774168810667520975085650),(1074,3350821),(1076,3252519),(1078,3350823),(1079,1819486138784964626),(1080,217707194990636),(1081,222105241501740),(1082,224854020571180),(1084,3350833),(1085,213861052039244),(1086,216060075294796),(1087,6612357715470792687868834457649158),(1088,3350841),(1089,19345063877848428137775132),(1090,98961750958101),(1095,3350847),(1096,1153060604975915181),(1098,3252549),(1100,3252551),(1102,222657145061452),(1103,218259904036963),(1104,217709342736460),(1105,1416257952659451971430942870031014231900594182),(1106,3285359),(1107,3318097),(1108,9335043411426850447508),(1109,572019281996062758),(1111,68725584339004),(1113,9408839397120100843670),(1114,77380587593325485431103688),(1115,1148557008569901237),(1116,9003042556542897651821),(1117,4949474988140540958171541778694204),(1120,14462814868921438027822),(1121,959377234770149510),(1122,9335065928324669931654),(1125,125357748199465),(1126,563017031214735420),(1127,623994626029937016361509421204),(1138,4888617848252489117559136790962258),(1171,1153061705292882089),(1177,1144031963700273247),(1197,689132662241525788),(1241,58337607564880934064799838),(1258,1376321),(1259,4353895523839958990921),(1260,16108011625),(1261,689131017068421254),(1262,70126220906302428157116551),(1263,846776247090651269),(1264,572025880072405054),(1265,531476438915391510),(1266,779213455781740692),(1267,4612208495363965493316),(1268,69825297276990),(1269,69823140833611887920095368),(1270,110511187443849),(1271,9408852908468805959873),(1272,463922444504735766),(1273,4686036009554417606718),(1274,1153061708313116883),(1275,77380144857964065217847501),(1276,544759511306613043529272934545),(1277,51682885394454),(1278,4612208489316315996180),(1279,9408852906269715611798),(1280,1148536116774953113),(1281,99516071190662),(1282,572025879938170940),(1283,716156463526068356),(1284,87421443301508),(1285,135802303979668),(1286,73752444949314405024301189),(1287,7969952822025367494789),(1288,8744567407048492089396),(1289,9445872512251077689564),(1290,106115691282591),(1291,4353927054535982620742),(1292,9408979022452780179644),(1293,8117540287063797440665),(1294,192970331111500),(1295,9408708759741464232078),(1296,9408979020803512697013),(1297,1148557007965921461),(1298,9408852909568586088641),(1299,977365238222061640),(1300,572019281995890736),(1301,977365238222078024),(1302,35062686146501874832449572),(1303,8006751703236677795904),(1304,73753182891143743537709225),(1305,74357498236005668642955430),(1306,1040449724912705683),(1307,572025880072536158),(1308,572017632124526614),(1309,9445818439365111021737),(1310,50583239688212),(1311,436895897662758932),(1312,73752777004220180550230217),(1313,9371923354684687646792),(1314,8006598580850152505374),(1315,9445881522748867313852),(1316,8191327264457543114887),(1317,119307279958088),(1318,9408979022453115945148),(1319,69827377872958),(1320,1106912743459221716996),(1321,837769048171552933),(1322,8560262140434176327816),(1323,106115355779241),(1324,8117540287063462060180),(1325,1153054008711545001),(1326,76473782561661419192287373),(1327,9445818456959310438553),(1328,8006589573650897764380),(1329,7379386762146062336052),(1330,564565040962565718358415966361),(1331,84122639433780),(1332,9445872508951536042172),(1333,9371635122109512581172),(1334,69827176415294),(1335,5192923329947298464132497845174366),(1336,3320765255823988736044),(1337,9408979020804787806397),(1338,1098981675319402643),(1339,1098995419684708499),(1340,968384434159108228),(1341,846776247359185044),(1342,77380661380311127191584943),(1343,9335178524913699397813),(1344,9445872513898734166197),(1345,1153061705292841119),(1346,7969952792885087879304),(1347,990910129817165977),(1348,8560185559446818193543),(1349,47834460618772),(1350,9445872513898734067869),(1351,77380587606836832189685934),(1352,122602056712224),(1353,51682885672982),(1354,9445872508950931939516),(1355,1139543210634780829),(1356,7969952819276588228755),(1357,1080989265095893016),(1358,4685909891720541642781),(1359,7969952822025031950489),(1360,9297843613625530097688),(1361,8892375584755768656008),(1362,4280113056093489889316),(1363,8449622213886123122823),(1364,572022030171070526),(1365,9335052421375286984858),(1366,77380587521269540660576461),(1367,77380587593335931865440432),(1368,572019281996005438),(1369,1144019321397502110),(1370,1040442026653720711),(1371,1148557005347880988),(1372,72846562326919316090921136),(1373,73752518749803148616515732),(1374,9445746394416664862917),(1375,572025879535558743),(1376,8560158544446727987336),(1377,968358042658717828),(1378,118207768879236),(1379,972877035851686024),(1380,8892235973167320187016),(1381,1153060605781213341),(1382,572025878662783005),(1383,309520072839564499570345345060),(1384,74357940935342691024781490),(1385,7969952819276588228756),(1386,716156463525970052),(1387,972863841443577989),(1388,9371954918370892693659),(1389,8560320698775009566884),(1390,33854018585810625662386222),(1391,887271254368264262),(1392,9445881522749001547998),(1393,3431477246561202905094),(1394,2140029502323630850052),(1395,76171182140357687318487176),(1396,139100905971886),(1397,77682818922115706425475220),(1398,1067421839351775292),(1399,9408884439712303276198),(1400,178676679950412),(1401,716156463324659844),(1402,572010484829143110),(1403,1139531116677685405),(1404,76473561146694288360972484),(1405,3984965149814021595204),(1406,572010484829167686),(1407,572025879938302044),(1408,76473634987712128990462130),(1409,436895898602479645),(1410,131956697178221),(1411,508960090381426720),(1412,633898146676441616215547707565),(1413,9445818464106941382829),(1414,633901471333153050184327495884),(1415,140204578291884),(1416,1153027619291390109),(1417,508960090515251217),(1418,4280099539246220197961),(1420,4949482416688577839808586030219349),(1421,633901471333153050184327233708),(1422,851249057237991516),(1423,1153045214430691535),(1425,201764276387884),(1426,125357748035653),(1427,4612235521359776161861),(1428,81919790981188),(1429,99517815898244),(1430,1040433780048076967),(1431,1026930671908069381),(1432,4169432588350818664516),(1433,4612208495363965493268),(1434,4538421519069932724292),(1435,106115557138606),(1436,103915996954781),(1437,563013731270418492),(1438,563000536661000252),(1439,4169419070955336572998),(1440,9408830389920510238877),(1441,117658348609669),(1442,900799097895395409),(1443,8117414155483744444549),(1444,9335097462319832473764),(1445,92919001325584),(1446,436900846605959197),(1447,77078245480485829578571935),(1448,122602056810528),(1449,9445881522749001547966),(1450,85768417288277),(1451,86867257270295),(1452,2576168112700791985351292166348844),(1453,7822131125819473125460),(1454,77380144857962415681773744),(1455,8560320698775009263749),(1456,108312969494662),(1457,4612235521361185644636),(1458,563017031214735452),(1459,8117414156583860076691),(1460,7674638263315883761806),(1461,563013731270230067),(1462,9371846778646742966353),(1463,63475173286816934754680979),(1464,9408947493956987871391),(1465,436896998315434013),(1466,594278926303840326245927731336),(1467,8892267485169498333326),(1468,9335025395928627650713),(1469,46246873304923730570952727),(1470,572010485164269597),(1471,9076811516241478590614),(1472,4612235521361185251373),(1473,968391031027835033),(1474,1013420428419604628),(1475,8892362075606959333524),(1476,563012082607030332),(1477,436900847075696657),(1478,9002984003701568995476),(1479,572025877991792671),(1480,869299742986707031),(1481,9445818464106941358256),(1482,113260906135695),(1483,1026918033095172228),(1484,7674750854955969683591),(1485,508966136420106257),(1486,4685936913317500280854),(1487,4353927054535982473286),(1488,4058752127208035762198),(1489,1153027620231094417),(1490,85767611424789),(1491,9076843046387410083975),(1492,140202833862860),(1493,633883637463344099301259444240),(1494,77380587633871627382128813),(1495,4169432575156477435921),(1496,9408839390520346402970),(1497,7674638264415529607304),(1498,4612194981816908292169),(1499,562996688168853533),(1500,8117414164280441471121),(1501,563003286044188752),(1502,74357239914028594649227462),(1503,9076811514592278274246),(1504,9076770979995400183955),(1506,106115557081245),(1507,9003074083391569952837),(1508,454910297112084500),(1509,4353927054535982620710),(1510,572025877857533981),(1511,9003038032051945513128),(1512,99515734925349),(1513,1144046262788087982),(1514,38387490413869084560539692),(1515,118758464233607),(1516,633901773896676373164203933900),(1517,9002983985007522160773),(1518,140203907358901),(1519,4538430527368699109446),(1520,9445746396616225038537),(1521,9445872500154570481865),(1522,1153054008711544991),(1523,9445818456959444779215),(1524,9445818456959042117839),(1525,9445746396066469306525),(1526,9408969986663605567636),(1527,58337607564880934266126430),(1528,37783212016546201601605668),(1529,118757524684933),(1530,846776246755106969),(1531,1153061705292841117),(1532,4169432575156343152648),(1533,1153027620231045287),(1534,1153027619626934417),(1535,1153027618150523025),(1536,1153061705292882065),(1537,633901771608996313068376571972),(1538,463926292795432998),(1539,69827377725500),(1540,572019282331623472),(1541,5132068673496292208019745470062727),(1542,75564874335441879278280861),(1543,69827377741886),(1544,572025877991768095),(1545,103366240837765),(1546,103366240018453),(1547,1245225),(1548,562997787881611284),(1549,702630267185700884),(1550,8855473099851636269140),(1551,126457259827241),(1552,9408965512753543889007),(1553,572025877857574941),(1554,105014636109975),(1555,124807187701924),(1556,9445872513900143747260),(1557,463918595878494230),(1558,69521056619354309393874973),(1559,1572905),(1560,105015844151461),(1561,56631627399206),(1562,1153060605781254292),(1563,77077581330140232613699719),(1564,572025879736934494),(1565,344406301240456781604946178421155097722960),(1566,9002857884217016131718),(1567,477901983587539548993162485784),(1568,1148550411634352305),(1569,636364051456599911014633447560),(1570,7859218307238809895077),(1571,7969952817076222886035),(1572,1153027619291496607),(1573,124806717800596),(1574,463922444504809545),(1575,8302021240249378193558),(1576,9408852906269715513494),(1577,954848893111279751),(1578,314472437459597813035324481574),(1579,5132053813682349063498124546613396),(1580,139101174472878),(1581,1135011022027219100),(1582,73752444949314401467441285),(1583,73752444949314401803075717),(1584,8855301925678172479529),(1585,1474601),(1586,138548934615101),(1587,3837377671030823256069),(1588,9298059818841827450941),(1589,30226466255621554296102916),(1590,309519165997544756919897989124),(1591,131954817966121),(1592,1153054008711487661),(1593,9261364533069014925476),(1594,77380661402821424854696095),(1595,125355601207437),(1596,572024230469492798),(1597,1753207),(1598,563017030879117397),(1599,1031423831812808851),(1600,959350843269857414),(1601,117108257235078),(1602,4612194980715517452305),(1603,72846082639502610793832584),(1604,15302557813),(1605,1474625),(1607,633902378470275642222282490014),(1608,119990241451739539671531524),(1609,1824010081726464031),(1610,8855473082259450224692),(1611,9371972920119111884869),(1612,139642339319839),(1613,959366238378991749),(1614,1080989266974941236),(1615,1144046262049292393),(1616,16107995241),(1617,1144039663100477545),(1618,1026930676807311390),(1619,125357748265065),(1620,15302459497),(1621,508963937866604583),(1622,1080989269122424916),(1623,131956831232101),(1624,16913301621),(1625,77380144799411771899838671),(1626,117112149426308),(1627,15302295669),(1628,348491185633614272747359012979740235178194),(1629,631425893449098665299034153170),(1630,332152148205239737023341769194789487059014),(1631,4169401060404647960601),(1632,860283745827127432),(1633,1098981675319574661),(1634,9445872501802294223016),(1635,68916889132202542184505492),(1636,4612172464368527310884),(1637,3136320334185749331972),(1638,4612140928723895689241),(1639,4169432588350818648072),(1640,508960090381459488),(1641,56826191711672146827321412),(1642,1080994217999302821),(1643,1080994217999442085),(1644,77380587620358628872519861),(1645,9076766473646993752159),(1646,9445881522749001416894),(1648,106115355779217),(1649,106115489988671),(1650,1837530776884428881),(1651,4685896383670841393178),(1652,9261373529272213880982),(1653,436899747496984607),(1654,77078245219249011094184093),(1655,7932901679850289528979),(1656,968373436358566035),(1657,106115355779088),(1659,1148541612991094953),(1660,671100121857540164),(1661,522470889196527684),(1662,572010485097168925),(1663,572010485097603104),(1664,633902378470248625024578281678),(1665,495453140528414790),(1666,9445872510600199241915),(1667,508960089911697440),(1668,1148557007630377119),(1669,73752592536779443454517405),(1670,77380587633871627382005948),(1671,9408812373322977894601),(1672,9335025395928628043977),(1673,9408979023552426025150),(1674,995359295028215828),(1675,1067415241476603984),(1677,53199119352651849338519687),(1678,572022030170808351),(1680,1031445275377049801),(1681,563003285440167968),(1682,572025879736918076),(1683,37783101295547713162223652),(1684,125357748953229),(1685,564567156693471051244407005341),(1686,572022031244599355),(1687,8117535783463566090397),(1688,563013731270271035),(1689,563013731270221853),(1690,9408965508355497582782),(1691,572024230804594735),(1692,1010194134300245408827520434249),(1693,9408979022453853921468),(1694,9445818447610508075117),(1695,33853243727977340482420752),(1696,8523395679932775022793),(1697,9076798001594171465878),(1698,9408979023553701462238),(1699,563013731270139949),(1700,563007134804648013),(1701,563007134804615245),(1702,4353900032388126400519),(1703,4353900032388327940143),(1704,59380540940324),(1705,287232617885737251576437850116),(1706,35667149065323536305479753),(1707,35667149065323536439697440),(1708,869298644079050780),(1709,77380661380308928101482672),(1710,4280131071041889673284),(1711,141304223629376),(1712,141295566585920),(1713,4280113054993441464356),(1714,69825297129531),(1715,1157565308946219072),(1716,1157494381789184064),(1717,35062686146509021792321613),(1718,9076870067985376272585),(1719,9408924972110828986569),(1720,56631627014151),(1721,9003002018100078477460),(1722,122609975935006),(1723,4686022498754461556768),(1724,563007134804353069),(1725,4612172464368527114300),(1726,309520072507491574996653285412),(1727,77380587620352029118341288),(1728,631425591586592153365460287678),(1729,9003002018100078084165),(1730,1040449725718405270),(1731,60480052568102),(1732,572025878662856735),(1733,117110136283270),(1734,8117535783463230546077),(1735,860257356004376670),(1736,6087948021261535060036),(1737,468429892288651341),(1738,106114751266832),(1739,572022031244574779),(1740,5111771402567281864138860839272596),(1741,77380661434359820882550991),(1742,9408979020801700782261),(1744,33853944789827131569438764),(1745,15053047628335000698926),(1746,9445818460806795624557),(1747,170161456540392272382270591526839001432070),(1748,563003286044188704),(1749,4612235521360380043309),(1750,1148557009375109293),(1751,563013731203326020),(1752,14905473675745324285998),(1753,1040453574143418569),(1754,70126220906306276918108296),(1755,604183655912936430039030988932),(1756,77078356138423477337497759),(1757,9445872508951535780027),(1758,574473094970082794893888102536),(1759,9076883578782177681577),(1760,77380587633869974691815598),(1761,887266306096152584),(1762,572010485164277791),(1763,563003286043754525),(1764,1824027674583752780),(1765,1783495277937418316),(1766,4612194982366664065072),(1767,121502545199136),(1768,132504104681649),(1769,436900845800652817),(1770,1130537659036631188),(1771,138544975421525),(1772,6678284360167790911561),(1773,37783101295547713162223684),(1775,981902929958609095),(1776,968391031363379333),(1777,563013732344234075),(1778,574473094970082794893887996036),(1779,74357498236005667501834374),(1780,8560262142083443769477),(1781,73752444949314404689027219),(1782,633902378359595187678180262094),(1783,65289669010057028514799751),(1784,77380587633836983369572437),(1785,8523395679932774531204),(1786,9445881522748665798861),(1787,140202699489439),(1788,77380661420849022000029855),(1789,959366238379032733),(1790,1144046262788169902),(1791,3837359659931050475552),(1792,4612154448320548937801),(1793,132503634845865),(1794,631422266524079377970911060127),(1795,12027664488512367419431),(1796,68726255427661),(1797,4353900032388126875727),(1798,62870636590033325060661384),(1799,88859848099756237056704551),(1800,436893149621911583),(1801,1148538315999994054),(1802,454914145603756037),(1803,1076486768202145926),(1804,981886983952621719),(1805,436899747228540953),(1806,9445746397715736682697),(1807,9445746394416597770399),(1808,1035945575395221638),(1809,905307647540011140),(1810,972888032578576517),(1811,1139534413736353940),(1812,4686004467312716144662),(1813,9335065929974743072916),(1814,9445872513900143747292),(1815,4612194982366663966780),(1816,37783101295547712356819004),(1818,3837377677628094857224),(1819,4990042282926429514369593045598345),(1820,309519165997544756920166334510),(1821,1085491219885859022),(1822,1013431426824708302),(1823,8744279165676485886020),(1824,436896998113927190),(1825,1080989266169634856),(1826,572025878662602781),(1827,9408979023553499766974),(1828,508960090515644448),(1829,972877035583185029),(1830,508960090381033489),(1831,972864940955205767),(1832,4353940564784773193801),(1833,815235655193903236),(1834,8855513613009849483408),(1835,1153061705292939436),(1836,761192459732680839),(1837,126457260343401),(1838,972895729159970963),(1839,4685909890617472966685),(1840,3837386685927331012676),(1841,83022926913668),(1842,118757524668551),(1843,972861642084860036),(1844,972885831676231813),(1845,1148550409084076191),(1847,51682885648406),(1848,83019436843093),(1849,81919790997589),(1850,436900847075713041),(1851,21103888037221632335520640290787934252),(1852,4685981954811332124701),(1853,959370086871089300),(1854,103912372674652),(1855,73753367372096930460377261),(1856,56826191711672146827321417),(1857,1080956276592681000),(1858,508960090515800137),(1859,454914145604223049),(1860,9003074085041173471396),(1861,572025878461734974),(1862,9076770979996407218326),(1863,4612235521359440683085),(1864,436900847075713049),(1866,1148557007496159389),(1867,4280059003001081602073),(1868,2393557093162323787637995855880196),(1869,869299194305134737),(1870,6087988553658181394524),(1871,8449622216635707965641),(1872,9003024538847128756372),(1873,4169432575156343218193),(1874,9445872506202488479932),(1875,77380144848956865694474416),(1876,454914145604149268),(1877,4280153591239049781284),(1878,563003285842878496),(1880,9445818456959444771017),(1881,9445602263833613918356),(1882,75566940623003906559590578),(1883,563003285574426644),(1884,9003002018649834406021),(1886,436899746758762521),(1887,9002898420463094104198),(1888,66498779337639292866560134),(1889,66498779337642041645703302),(1890,9445881516150320775343),(1891,1139534415213011140),(1892,77380661294717441678762134),(1893,508960090515300369),(1894,436899747228540957),(1895,8302025742199402438809),(1896,8117540287063193264261),(1897,9408884439714182586569),(1898,1031427680908943508),(1899,9445881521099398504670),(1900,1013431976714764369),(1901,1013430876867518665),(1902,9445881514501254799550),(1903,1031423831812767891),(1904,8523368657784919343254),(1905,1139540463197888669),(1906,9445872508949119705245),(1907,7969898756286629200020),(1908,19607938570119097163013164302357225493),(1909,8449581680390569533588),(1910,9445881516149314142367),(1911,9335178530960543547549),(1912,1148557008569901229),(1913,8707908163812835532964),(1914,9335065929974743187604),(1915,66498889919007499012456581),(1916,9408979023553700946079),(1917,9076770979996205965462),(1918,761192459732680849),(1919,9002984002601856114836),(1920,9408879927867479834831),(1921,436900847075991583),(1922,8302007727800557535380),(1923,9076798002144061571207),(1924,1080994217999245484),(1925,8191327264457945718919),(1926,8191327264457945768071),(1927,74357461301979076927676551),(1928,76473561187228334476247204),(1929,9076770979996205637767),(1930,99516071190556),(1931,8560081976655523029127),(1932,1139528917520589001),(1933,74357129229057803783684231),(1934,1139528917520195737),(1935,869298093988085919),(1936,972870438513459335),(1937,972861642218987560),(1938,2515298598550983041090666382344268),(1939,1130525566757953671),(1940,9445872500154570481852),(1941,9335065933273747882177),(1942,1013428127148531847),(1943,4612235521359776063533),(1944,572025879736934462),(1946,8117436686676624883860),(1947,77380144848956864553558185),(1948,8449599694788474871961),(1949,968373436022988947),(1950,9445777906967457898660),(1951,77380144857966262831538351),(1952,8302007728900203028615),(1953,1031441426146336915),(1954,9003056070092773687460),(1955,1153027620096778385),(1956,9408852908469007302810),(1957,1153061706366836926),(1958,9445872495206566863053),(1959,8781695141207319584934),(1960,4169459613796873404433),(1961,1135039063399170237),(1962,9076798003793396162695),(1963,9408979020804116619421),(1964,77380661380308926490812592),(1965,8892362086054467592393),(1966,77380144848956864486310063),(1967,67405584369311056089612424),(1968,7969952816526467080339),(1969,968391028141883528),(1970,633902378027517763353822347440),(1971,8117436686676624883865),(1972,8560329674634894049415),(1973,103365100077108),(1974,9076798003793396162710),(1975,72846340934460285912645768),(1976,972888030699503751),(1977,1148557009375502556),(1978,70125667467947571225632921),(1979,9335065929974743187652),(1980,1148557009039925461),(1981,959366238378950809),(1982,5132068673496698013831782027903044),(1983,123708548259990),(1984,1013420428419604630),(1985,75564874335441879278280851),(1986,75564874335441879278264467),(1987,86321931657350),(1988,1144046262788145329),(1989,1031427681311695017),(1990,633901773564598946092073427101),(1991,1085494515534733448),(1992,125359158239381),(1993,9408911461862038323398),(1994,1837528577726980174),(1995,9408924972660920205478),(1996,887308094182588581),(1997,727944410248868925175312482310),(1998,9335137998564367016093),(1999,1842018980395655174),(2000,4612208489316181639228),(2001,549711270947250233615007760526),(2002,123709689569481),(2003,131956831232073),(2004,999917878961823879),(2005,77380587633871626241040558),(2006,792726454291046533),(2007,999917878961578119),(2008,4612235521359775965229),(2009,959377232891158676),(2010,436900845800644625),(2011,572004986935042073),(2013,131957436235919),(2014,2576158201926111010775838264549394),(2015,563003286044024861),(2016,4612194982366664163364),(2017,1013427024415490181),(2018,631424986976139899957829845014),(2019,50583374045204),(2020,436900846605951005),(2021,572010484694507549),(2022,626473226745202394265299959840),(2023,9335065929424987136153),(2024,1098994319703179412),(2025,42540427933790804778689814218281549996),(2026,9335097462319832539309),(2027,1031442526463664276),(2028,1148557009375518910),(2029,4021858626415561875526),(2030,121502545199184),(2031,1067469673342738564),(2032,631423777755100336306609701014),(2033,126459138875433),(2034,972870438513442949),(2035,9076798001593970114583),(2036,959377233696596121),(2037,5172638443557316751253578446143660),(2038,1031430430090764457),(2040,74357498236005667703169159),(2041,72544293960510362747117716),(2042,67707742059738821475614868),(2043,8523409192380991725769),(2044,572010485164728352),(2045,240188780772717486578908463125),(2046,9445818456959310536905),(2047,38387748641262869798314016),(2048,114905475432480),(2049,1080994217999302833),(2050,995412079304810661),(2051,544758907139085352216846114964),(2052,544758907139085352214765666365),(2053,68725651431484),(2054,1035953268285317136),(2055,1837521980522930254),(2056,9408979023553500029150),(2057,1153060607526084765),(2058,572022031244812375),(2059,1153060606586691772),(2061,761192459464155268),(2062,35667370430758769427931209),(2063,35667370430758769629257801),(2064,9445872508950931742893),(2065,1324083581899038729),(2066,1144006672785416293),(2067,954862087519248519),(2068,106115624304689),(2069,1013427024415588488),(2070,572017631654305817),(2071,38386900045993434027507756),(2072,1153027620231135401),(2073,8818336396986193051784),(2074,436899746758762513),(2075,563003284634443793),(2076,1022438075987951764),(2077,131956697792617),(2078,53332622811168),(2080,240187571441019956135555612716),(2081,2080887),(2082,15436906601),(2083,191870819483724),(2084,9371954918371362455710),(2085,2140029502325107515398),(2086,572017631654699070),(2087,4169459613798484222000),(2088,77380587593335931865243849),(2089,1153027619291512989),(2091,633901773564580930594388123824),(2092,77078356160951919358492861),(2094,1044931881915957381),(2095,17047535735),(2096,9445746396616157954201),(2097,1067474069576982676),(2098,71939646596761015184359593),(2099,8191327264454321799303),(2100,29017651170518961356374044),(2101,58337533764408135539343493),(2102,8707908163811694452869),(2103,38387896309805347112812623),(2104,572004986935435337),(2105,74357498236005668642668679),(2106,8560329705974398263431),(2107,15717068780757343856017412),(2108,1783478785128718412),(2109,222854899623056136557652131844),(2111,8117526769666905809044),(2112,990909029500002437),(2113,66498890031625530464845957),(2114,8117526774614708363397),(2115,4612208489316181753876),(2116,572025878663061566),(2117,963883583378350217),(2118,1148550411634647206),(2119,7969952814327443906713),(2120,972894630118334617),(2121,9076870068535266394247),(2122,30830929165428868883472390),(2123,118757524660360),(2124,436895898468065297),(2125,9445881521099398504638),(2126,954875284611965077),(2127,604186074354943536044875022504),(2128,707149264204136581),(2129,9408979019154983493822),(2130,1843368),(2131,959350843269759108),(2132,7969961830870668173448),(2133,108312298430598),(2134,9335065929974877429893),(2135,4280113054993776877613),(2136,968361341327933576),(2137,30830597097011191943839748),(2138,563013732344225877),(2139,135802303979684),(2140,74357424381469331744473255),(2141,1035941177416278183),(2142,572025879938302012),(2143,9002970478057132277913),(2144,1315884179831888408140364785115827547549147142),(2145,2393581855892524201312068346888196),(2146,2576175538225075449395465706487852),(2147,572010485164728400),(2148,972894628037730454),(2149,34156176249234388490338350),(2150,8523395679932774604953),(2151,4169450606597887303728),(2152,1035941177416278159),(2153,6678284360168126455881),(2154,4686022498754864357455),(2155,4685981958660092977200),(2156,3837283095438514528281),(2157,563013732344258651),(2158,3468402264857574121497),(2159,15053106176229332729888),(2160,563013732343963701),(2161,27203708975711765798461486),(2162,108307734503444),(2163,436895898468458528),(2164,307043285734533586578026397724),(2165,37783433390990833404936269),(2166,887266307572621385),(2167,4612194985665400447056),(2168,1819524072808636460),(2169,1841997539046645766),(2170,554661822953434477520328269974),(2171,4538430527368699109414),(2172,38387748713329811161595942),(2173,761194658957279365),(2174,436899746759057437),(2175,846763051944411229),(2176,4353900032388126728239),(2177,7969952790685863182469),(2178,7933005268139210096788),(2179,4169432579004164341805),(2180,74357129229057799958372487),(2181,9335115478367811158180),(2182,14647097629632178044934),(2183,14499559723435532320797),(2184,508963938873499696),(2185,232760535889618931535023636501),(2186,9408979023552627589310),(2187,1012670619247540833861540921348),(2188,1376281),(2189,69826371084375),(2190,5132053815797784654234915712122974),(2191,563013732343971899),(2192,9408852909566773682333),(2193,132044846312885654187475298225167846752262),(2194,240180013883525718955998101508),(2195,990898033041326204),(2197,7010605008561659625614),(2198,787368252992492114178778595358),(2199,123315119636700629517918293),(2200,66497561474192870334038068),(2202,68916889154720540321357977),(2203,1825632291587963895034968969199622),(2204,1139534413736353968),(2207,786473),(2208,1157564208629153856),(2211,1139516820744732768),(2212,123315119605163336223219774),(2213,2576173057811192995662985037332508),(2215,572022030170824763),(2216,1157564200911634496),(2218,19608039989595360378255292035372326918),(2219,990898029350322228),(2220,9261364533069216522436),(2221,141304223629408),(2224,9003096605238333579460),(2225,31435502751195376564477957),(2226,76776124264632270153318452),(2227,77380661308229890700910740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2724838,get4 s2724838 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2724838 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x208449a83191235 0x4484530418b8426 0x24c20c8549148a 0x4ac0b1815f00ba) (w 0x179423584670a26 0x1f5c3ee855b0892 0x1e9428484e909de 0x1e142e0818b065e)) (q (w 0x4484491418b89a6 0x17040c589bd127a 0x31b417987dc8317 0x1e1426984ef1dd2) (w 0x175c2ee81010f4a 0x266c77484ee83d3 0x175c0f489bd170a 0x1e14269818b0bba))) (q (q (w 0x1844aa80ff0f4a 0x3b4058821703ea 0x194a01fc03f0556 0x18635481fb0da2) (w 0x22ea01fc03f12f5 0x1e6c76a8c4b065e 0xfc7e340b183fe 0xf4c043824a807f)) (q (w 0xfe01f89688317 0xe8a0f4c0fb11e9 0x85e50a81f594ae 0x40c2172cd9d1475) (w 0xd841a88319870e 0xb921a5c81b0426 0x84a172c35d1036 0xaaa220c81b06ba)))) (q (q (q (w 0x92a01fc03f0696 0x3f4a2adcf1f03f6 0x295c5478fed0f8a 0x44e452d82c11122) (w 0x25ea2ccc79706ba 0x31d201fc969007e 0xe4476246599bf2 0xc0445dcae910bb)) (q (w 0x1f046d686590ede 0xb9c64746598f2e 0x3be463a49658ede 0x25940fb845b0dbe) (w 0xbf452387ef0ede 0x1e5c3e08ed50602 0x2fc7d181ca938b 0x7a44aa4a45827a))) (q (q (w 0x2c5e18888f483d3 0x25d43ee86b51c09 0x8740818d710682 0x10ac1ed851301ae) (w 0x25cc59280930d5a 0x1e14269892b12f2 0x52c00d83af0f4a 0xebc0768943170e)) (q (w 0x3e6a590c84b05da 0x26c01a4bc39a9a 0x2c5c01f4c6d83fa 0x25dc0c88150991b) (w 0x14310848f1642 0x134c277801b01da 0x2c864bc8fc70f0a 0x4f40468c6d001d))))) (q (q (q (q (w 0x3fd448888d90272 0x24ac59081e103ce 0x3b4308850909d2 0x134c27783af1f8e) (w 0x17342e090790f0a 0xaac01f85c30b92 0x2c44b94b21991a 0x2c841dd80b192f2)) (q (w 0x13bc1d78fc701da 0x322c155878509a6 0x23aa590c97b007e 0x23944bb4c6d83ce) (w 0x2c431e8191164a 0x3b4002894312e2 0x1e9427783af1f8e 0x2c84058c78509a6))) (q (q (w 0x3d12472cc8d12f2 0x151c7734b218d3e 0xfc4728c8a99bf 0x23fc07d895c91cb) (w 0x151c0498c8699eb 0x1aa436686529a33 0x35c636c843c9a3f 0x3544ef8a071fe9)) (q (w 0xbb4488810306d2 0x367649580ed0296 0xf6c1f489eb12e9 0x25dc40b86589b3f) (w 0x4ac77e88d9094a 0x448c2478d9f0a26 0x36740f080f30c42 0x13a4495896b0126)))) (q (q (q (w 0x18440a582ed0a12 0x13bc00d83af01da 0x1e142698e871f8e 0x212c155897b0f4a) (w 0x23942e083bb20f2 0x170c2e485cd191a 0x1e14269803f09de 0x24440f081508cb3)) (q (w 0x3b545c3836912ee 0x196415583af12e6 0x3f1c07684ef0036 0x1e1426985c90b86) (w 0x2c920a8c8e5007e 0x245232cc971170a 0x3b432c484b970a 0x323431e82ab02a2))) (q (q (w 0x9962a38264991b 0x134c2778c8d1f8d 0xe4466e4c8d8f0a 0x2ba43b789651b3b) (w 0x7fc3cb8ed50606 0x25cc40c8e731b3f 0x144bd894312e2 0x3eec0e54dad872e)) (q (w 0x9643d6838f1022 0xe447644c7598ea 0x5446468dac9bbb 0x546472803f0b82) (w 0x1fcc04f80a10dbd 0xe443e548e5834e 0x29400747cb8f5a 0x68c0b8816f04b2)))))) (q (q (q (q (q (w 0x377463a40a5834e 0x544645803e98eb 0x188425288d0807f 0x32363568ea682a3) (w 0x25a21c1c2a90705 0x25e45118dad962e 0x37e601f857d0ada 0x1960328ed51285)) (q (w 0x25e448880ed06d2 0x15fc2be856d000a 0x1440104e05807e 0xe445d881c9052e) (w 0xd459c81970136 0x3c04381fd13be 0x44c7fa8139027a 0x8649e89511246))) (q (q (w 0x1461b4811300c9 0x19640b88bb1441 0x37e401080511221 0x13a470284f3075e) (w 0x170400284d30a12 0x15f42e686110ada 0x863c2803f0afe 0x25c458b8cf712d1)) (q (w 0x2c5c47b40518556 0x1460108050832f 0x11ac2338b7b0a25 0x161c5c285e512d6) (w 0x2adc48889790226 0xfc2aa87a509a6 0x1444b880051286 0x345c4bb48bb8042)))) (q (q (q (w 0x19423384710fd6 0x17943e087971032 0x22ec2c5858912f2 0x15b42e089711256) (w 0x196010803f0aaa 0x3d9c1ad88211d65 0x3fd44a445898226 0x22ee01089708bcb)) (q (w 0xbf44b98b051b21 0xa8440a493d9daa 0x1c2439a80d10ee2 0xd9459c8b2d0586) (w 0x23640ad893d06a6 0x123c251840f0c56 0xf6c0898b8512d6 0x24f24a8c9770f5a))) (q (q (w 0x25ca49eced5164a 0x2bbc37d869f21de 0xd9459c8b2d0502 0x25dc4a8893d06a6) (w 0xf6c0898b850f0a 0xc941c9436592ea 0x1bf459c88110346 0x1eb41b2881d1b7e)) (q (w 0x144c61583db12ea 0x2e144b584d30256 0x162400289430226 0x207431743258f4a) (w 0x321420d8977091e 0x3c63f8973164a 0x21c046807b11b2 0x25ac192815f00ba))))) (q (q (q (q (w 0x44c2c48b8512d2 0xc9600289431222 0xd963cd81ff1641 0x161c64988c70649) (w 0xfc2b685c10b16 0x1942ee81a900a2 0xa547a543259176 0x87c2288241087a)) (q (w 0x7ac55245899e92 0xc0c4b98659118f 0x144a187851b3e 0x323c3d6897512ca) (w 0x15b43cb8a4d06aa 0x20642e081a9007e 0x18bc03d85888cb3 0x45c17d800f02fa))) (q (q (w 0x323c3b68659020e 0x61c3f5835515d2 0x1e5c55b8819149a 0x250c4bc91270f82) (w 0xfc2b685c1000a 0x1940d480510042 0xc62010c3251176 0x2084109834f06be)) (q (w 0xd5c16180ca80a3 0x26c0d081a7036e 0x86010895480cb 0x6de01f857d12e1) (w 0x292109c30d11e9 0xc244b440a586ae 0x25e44a1834b0633 0x5c412c4325800a)))) (q (q (q (w 0xd5c0d381a3013e 0x840db8324869f 0xc9615e90e8836f 0x250c488805112d1) (w 0xc240db8357800a 0xd2c4bc41b78042 0x144a1858992d2 0xfc0db858b0cb3)) (q (w 0x864bd80210612 0x7d201fc3091319 0x7fc47241b782e2 0xda418082fd0eea) (w 0x43747fd41f58f2e 0x22ee32c8eb71b52 0x6c02190dd2249 0x35c277850d0c3a))) (q (q (w 0x134c45d8a931f8e 0x25a245dc7a50f0a 0x15f42b689791446 0x8458b88bb12aa) (w 0x23963c28e969177 0x87245dc2131175 0x1d9c606421d8202 0x18740f09112927b)) (q (w 0x25463c284d309e2 0x3f1c510c0ed1fe9 0x2a96308850909d2 0x33745a984870c15) (w 0x4ac55282aa95df 0x15f432c4b7b9526 0x2dee01088bb16f6 0x2a96549812b1549))))))) (q (q (q (q (q (q (w 0x1fb43a2829915d1 0x1e5c36984b920a2 0x380c38187409763 0x1fb4227835515d2) (w 0x1e5c3e086d30fd6 0x254618489509927 0x364630f84a511b1 0x2554308850921e9)) (q (w 0x250c488812b09d2 0x25442bf8a93000a 0x8445d814b16f6 0x23d245dcb7b0612) (w 0x33dc4aa4951974a 0xaac45d897112d2 0x2e960f5864496f7 0x2dea6cfc16f04f1))) (q (q (w 0x4740074df9962e 0x38ce4768e058216 0x2c2736c7b90ab9 0x1adc1f3885b0f9a) (w 0x44dc1df84350c7a 0x1f743eb84490f72 0x444c07e834106d6 0x52c27884ef01ae)) (q (w 0x1e14286804307b6 0xefe54984d30f4a 0x13a44a490f51235 0x8e43a1485b8a12) (w 0x57c35186fd1f2e 0xf8420d8975091e 0x207466f83db12d6 0x57c2518b4a9d0f)))) (q (q (q (w 0x3a1c20d89771697 0x4c4a18cdf12d6 0x52c07684ed20ee 0x4ac002858b0086) (w 0x1c2434f866e9d0f 0x25d46258b390f5a 0x24441f081ff1daa 0xf6c66f896b164a)) (q (w 0x13cc78a80051286 0x4ac3c284d31d0e 0x31fc0074e878b16 0x1ec046808711c6) (w 0x14743885a9d27 0x134c3d2850d0256 0xefe1df858b1526 0x21c03d816f001d))) (q (q (w 0x255242dc15f04f2 0x2e1c59243bf877e 0x1952743c3af12ee 0x7fc4ba8c4b0d3e) (w 0x25ac592879707c2 0x143474bc3af12f2 0x1e943c284d309de 0x3aee2f5843c9d5f)) (q (w 0x25d43d68ed71b36 0x25dc3e083e11926 0x3aba649c97912d6 0x324a6cdc12b19be) (w 0x324e1ed89771a32 0x2a4c1558e731b35 0x27141b38c749b37 0x25c21b3c8190bf2))))) (q (q (q (q (w 0x2dec6fc83bf1b36 0x17e64aa80211176 0x271626186ad0e85 0x1e942698c930a19) (w 0x5a63ac8190556 0x4d428683dd1d2e 0x31d438b83671256 0x337c4bc8ab712d6)) (q (w 0xe5c3d2878509a6 0x25c4549812b0556 0x22ec5bd83bf0bf2 0x18921b3cdf90042) (w 0x1ec10f8241052e 0x293417d8ae9001e 0x41c08b89790f2e 0xaac549812b06ce))) (q (q (w 0x25c42b687a509a6 0x2dec6fc83bf0bf2 0x5a010c0211176 0x1e1426983dd01d2) (w 0x844aa40178aee 0xd9e45d89708043 0xd9c01080ff06ad 0xd9c60c8356877f)) (q (w 0x841848659077e 0x15fc492402192f6 0xd9e581892486af 0x40f409884650869) (w 0x53407c861f19fe 0x2a4c47a81318b96 0x134c0108af50b96 0x1a945968674829b)))) (q (q (q (w 0xc044ba877905ce 0xef409689790f2e 0xbf4505897303ee 0x1e942698d591daa) (w 0x4b647a896912d6 0x1aac4ba90c112e5 0x3c03f842d0d4a 0x23d448889df0216)) (q (w 0xef61d787a509a6 0xef21dfc6b50c89 0x4b44b589691ab2 0x13a428486110a96) (w 0x2a4c57a804307b6 0x13cc2238eb70b96 0x534278857f0ade 0xaac3c2802109a6))) (q (q (w 0xedc74c88f4825b 0x111c2e5812d20e2 0x534278856f09e6 0x1e943c2802109a6) (w 0x1dd452e412d92aa 0xc040fa81f70152 0x277c3cb82fd034e 0x2d8c2b68f34829b)) (q (w 0x3c4bb897302de 0xd6c4ef82631daa 0x1e144a889711256 0x228441b803701da) (w 0x3c474785db0baa 0xaac3db88f501f2 0x842ef812d0f0a 0x13b45f841f592d2)))))) (q (q (q (q (q (w 0xbf448081eb16c6 0x30fc07687851daa 0x23fc4778263120a 0x2e440db43bd8f6e) (w 0x68c0fb81b79256 0xaac488835b05fa 0x1e1426984f10ada 0x152e0108c190bbe)) (q (w 0x7260e4804f038d 0x6de49581b71722 0x100455a908b0481 0x25d437282230cf2) (w 0xe8c1b989f30ffe 0x7dc1668c27216e 0x3c1318977036e 0x1e9428489711256))) (q (q (w 0xd6c3db85df0b82 0x84155810b023a 0x3064096854b1222 0x5c410b410b83ea) (w 0x3cd417e81f7036f 0x28540e441f586b6 0x42c4b441c9836e 0x85e0db81a28217)) (q (w 0x2bb2085c10b12a9 0x2a22a5c651065e 0x67c1d1845d05ae 0x85e0db8a15042e) (w 0x25e22ccc8270b31 0x25e22fcc9711c4e 0x19664b886258b32 0x25a4155812d0216)))) (q (q (q (w 0x1984896410b92aa 0xef407c88371112 0x11b4549804301ae 0x8428687b70ffa) (w 0x23d21dec4d30f4a 0xef654983bd025e 0x4b41de80ed0bf1 0x18da1dec2ab0216)) (q (w 0xc6c10a875d0cbe 0x1edc3fe914f223e 0x1d7432f9094842b 0xdfc0998fbd01d2) (w 0x223414680430f0a 0x14343fe846d113a 0x227410a84d30f4a 0x13cc28687fd08da))) (q (q (w 0x3f1c54985870aea 0x1e1426987b7181e 0x196218dc0210f4a 0xef418d82ab025a) (w 0x42e4aa89690216 0x15b42c581f51221 0x2c63e680b11256 0x2c2096c8290f9d)) (q (w 0x2c601085cb0bbe 0x7d6571836b1a71 0x172c07680b10bf1 0xacc3ae43bd8042) (w 0x306478a80b08567 0x295c12540b1877a 0xef60ff8fed0d56 0x42c15580b10cb1))))) (q (q (q (q (w 0x57a058c0210b96 0x367a2fcc07b027a 0x3cc0fa46598272 0x2c44b441f581fa) (w 0xb3450a40b192aa 0x312232fc3a7075a 0x197c1b0835114ae 0x2442444c8270f9f)) (q (w 0x2a4c2bf812b21ea 0x14242748611154a 0xbf411d83a29177 0x22745fc8db093e7) (w 0x234c2ba84ed07c2 0xd6c5e68c0714c2 0x11b414689f3065e 0x143451b805d011a))) (q (q (w 0x4ac747815f02c6 0x303c18d8a9306e6 0x1e943c284d30f6e 0x42c05888bb0042) (w 0x39c42f249f38556 0x1894002850909d2 0x42c05888bb13e6 0x22ec4b845e58556)) (q (w 0x1ec12046258c4a 0xc6c31248bb843e 0x42c15585e501da 0x3fd2058c9690162) (w 0x2c44aa410b9ce2 0x924354820e8163 0xedc83d431b8482 0x189658b80b08bcb)))) (q (q (q (w 0x18fc3ae80d910dd 0x13b46358d3115fe 0x22743db87850036 0x5344118c0290df) (w 0x152a4f9c3690b56 0x152e3cd82fd1896 0x1b1c52ec6ef0ffd 0xb8457f83b521e2)) (q (w 0x134c276886f1e5e 0x3a3c44e88bf0f4a 0x25aa170c7b70f0a 0x2c12437c971170a) (w 0x2ce431e87d51f1e 0x21c4ef824d065e 0x17e432c800f0022 0x1704495891112ea))) (q (q (w 0x21bc61583e30296 0x177c2ea87b70a26 0x4081424d8b96 0x162c12680d7026e) (w 0x134c17084ef0ada 0x176c2ea85df0556 0x215c42687b71d1e 0x2c4312814b225e)) (q (w 0x63c287a50042 0x25d40ff869f0a95 0x134c2068c2b164a 0x3a1a126c86f0f0a) (w 0xed420c8e930946 0x196400742e180ba 0x1ec170884b125e 0x3fd466f815f010e)))))))) (q (q (q (q (q (q (q (w 0x15b4126812b0a16 0x47e384f31832 0x134c28484e90f6e 0x177c2e585c10f0a) (w 0x631282ab0042 0x152448889f312f1 0x103420d805d02d2 0x1e14269850909d2)) (q (w 0x9362c8844310de 0xf8c2898039082d 0x934571886f05c3 0x172c3d284d309da) (w 0xaac01085db0baa 0x3a1a20bc0010c4a 0x1d7420787f91e4a 0x40c06b80d90a26))) (q (q (w 0x21ec13386371092 0x10341d883b5113a 0x52c15585db0baa 0x13bc00d80010c4a) (w 0x134c3d28021082e 0x842e5886f0f0a 0x3a1a000c2ab0c4a 0x4ac01c84191696)) (q (w 0x10340fa80e90a26 0x189415585db0baa 0x1e94010841709de 0x4079878509a6) (w 0x189401085cb10de 0x211c4ba40018556 0x1954043869f02be 0x7fc63f8c4b001e)))) (q (q (q (w 0x24ac59285f90f36 0x21bc1d784d3081a 0x1e14269800109e6 0x189401085df0b96) (w 0x1d4c63c40018556 0x88c34f82468037 0x31e41bb821a8073 0x3e6c37387530cd2)) (q (w 0x25dc01c897507c2 0x7fc01b807b1a3e 0x10345928979001e 0xebc08b8107000a) (w 0x1e9426980ed09e6 0x151c72740398f0a 0x24ac4b5800f0126 0x21ac60d803912e2))) (q (q (w 0x3f1c2798447113a 0x3b40898107022e 0x1e1405884d30002 0x176c2ea85df0b96) (w 0x631282ab0042 0xddc42886611b4d 0x2e3c3db8c0f026e 0x134c28680431aca)) (q (w 0x8454987a50f0a 0x1bdc38c864881b3 0x1d748a4828d0c6e 0x22942198557202a) (w 0x13bc126841b1076 0x213c4298857107e 0xedc07e80130032 0x35941558a51026e))))) (q (q (q (q (w 0x36428683e10086 0x134c8388a9301ae 0x52c01087a50f0a 0x452a079c0b10002) (w 0x7d4277907722c6 0x5641bc87bd0bca 0x364286804301e6 0x134c8388a9301ae)) (q (w 0x52c01087a50f0a 0x3fd206cc0b10002 0x13a406c80f38c22 0x4549812b0a12) (w 0x15d415940d98556 0x1e943c284d30f6e 0x57c2fc80c68207 0x4ac52880d51256))) (q (q (w 0x5c8a540c78296 0x31c5c783790266 0x111c1db80f30086 0x13a406c8fc709e6) (w 0x1e14269850d0a12 0x4549812b0f4a 0x31e15580210162 0xe4488910f10cd)) (q (w 0x111c08990711836 0x134c07684f31f8e 0x244201cc7850042 0xe406340d9953a) (w 0x25aa01cc2ab0162 0x4ac155897119be 0x3cc0008a930072 0x2a4c095850909d2)))) (q (q (q (w 0x2f2a063c2ab0002 0x3e044b540f38436 0x2a4c095813792e2 0xe4063811301b2) (w 0x8405880010556 0x1ef42c840018c4a 0x255201cc3e708ee 0x17dc21e40018002)) (q (w 0x2412063c5ed0163 0x209c41188f7064a 0x18b4483841b00e6 0x20d42c38443108a) (w 0x3fc0808cf522aa 0xb8427980fb01ea 0x143d2878509a6 0x172c2e0800105da))) (q (q (w 0x15342b680210baa 0x366274840d0a12 0x56611082230149 0x1a8c7c68729099d) (w 0x25c48ad89770c5e 0x936444896883eb 0x5640fa90e9057a 0x21141ed897500e6)) (q (w 0x144c61589790836 0x161c2218911106a 0x3d407f8101043a 0xb84279915501da) (w 0x143d2878509a6 0x15b42ea85c10002 0x24ac2e589710296 0x13bc01085df01b2)))))) (q (q (q (q (q (w 0x2039c78509a6 0x3b443740d98612 0x13ca0acc78509e6 0x1cc0ac81e983d2) (w 0x4176878509a6 0x1ce15580210b96 0x40a0acc63f0431 0x40e1da80e905c6)) (q (w 0x7d641482d91621 0x1c843348283205d 0xfb431b83370fa2 0x1794171875d05ee) (w 0x444082800f006e 0x25dc5c081f310b6 0x40c289812b03ea 0xedc1da830912d2))) (q (q (w 0x177c49585c1000a 0x3a3c44e85cb12e2 0x21942ea85db0f6e 0x845db8911225e) (w 0x134c00087a50f0a 0x7ce03984ed0ada 0x3e0406e8111140d 0x24ac0f9896b10de)) (q (w 0x24442e589710bbe 0x134c0008021176e 0x1d740ac886e83e7 0x3ec4178833701da) (w 0x7cc6038fc715fe 0x1e1426987b71d1e 0x176c2ea80010f4a 0x1ce01085cb00e6)))) (q (q (q (w 0x1cc4bc80d90499 0x177c2e5892b12e2 0x1bbc39040738042 0x4039821282b3) (w 0x20dc33040738556 0x13cc27780f50202 0x4bc09b88f483e7 0x221c10a830906fe)) (q (w 0x15f443e889d0206 0x1edc747812b0aea 0x28dc23681f3051a 0x1e143d2850d0086) (w 0x404572410389a6 0x13c47d8914f01ea 0x10c1468103180e 0x303c549850d146e))) (q (q (w 0x1e943c284d30f6e 0x40603980010042 0x2a2081cdbf1f55 0x3b8c0d3845f20c6) (w 0x21c046896908de 0x24442b6815f0612 0x4ac27980ed01fe 0x43c284d31526)) (q (w 0x4be080897900e6 0x2a4c0958a2109e5 0x134c28484e9025e 0x134c0f480730f0a) (w 0x4be00082ed0f0a 0x1aa4366879322b1 0x241448081379c5a 0x209477241e9920e))))) (q (q (q (q (w 0x25f44cd8999122a 0x7d641283a483e7 0x4cc09a801708dd 0x209c495850d14de) (w 0x2a4c06c8969049a 0x1cc01087a509a6 0x103459287930ada 0x5e0808979025e)) (q (w 0x35477b8f21001d 0x1434074891108de 0x25c42a4856f0afe 0x2a4c06c80170256) (w 0x134c28484e9081a 0x4bc2b680730f4a 0x228200bc10112f2 0x440406ac21b10d2))) (q (q (w 0x2ac487c86350aee 0x25d44b983e70072 0x10c21686a50d56 0x25dc549850d07b6) (w 0x134c308854704ca 0x1cc01080050f4a 0x4bc22383af0202 0xe600b896b0126)) (q (w 0x25e46b08ee512ed 0x3e2426740d992d2 0x1a9455a822308c6 0xf6c4b58975212a) (w 0x403c14490f281d3 0x3a41f38ab121f2 0x41400780d90e2e 0x10c1848ff50222)))) (q (q (q (w 0x2a4c488812b0a1a 0xe44b8856f0afe 0x134c28484e9002e 0x843fb80050f4a) (w 0x111c08080730002 0x160008213025e 0x45243ab81af0ab9 0xec483888a30bca)) (q (w 0x10c7cf80f509de 0x1e1427887a50a1a 0x4ac510401789a6 0x14242748a931f8e) (w 0x87400b896b19be 0x4ac076850d0086 0x1cc0108a931f8e 0x400288e511ea))) (q (q (w 0x615584d30f4a 0x1639183732051 0x2e1200bc4430825 0x2f4c33840218226) (w 0x246c07b88fe8073 0x278c098850c80e7 0x220a06cc7a909a6 0x40614680e984d2)) (q (w 0x2d22097c5c11841 0x29ec10b413183f6 0x19c20d7c35b13be 0x2c3c67642158dfe) (w 0xb14125421984b2 0x173478142678d5a 0xb1410f82488557 0xaf638287408567))))))) (q (q (q (q (q (q (w 0xb8657487e9058a 0x38b2192c0771a35 0x1b9c5ef440f9046 0x1b343548650882f) (w 0x110e1b48bf48867 0x2a22285cb4904b1 0x152e0498d190d5a 0x183a2a6c6a51ed1)) (q (w 0x309c28545578872 0x92c1498ae91f16 0x24c355850b848e 0x1dbc6ce459183fe) (w 0x176e17e830315d2 0x406a312cb3516c5 0x2ce417e462f810e 0x16411446378226))) (q (q (w 0xd742ed8c8e8c7f 0xc0c3b782fd06aa 0x2f6439787ea8bb7 0x19867c4866e8c93) (w 0x562285c1ff0a15 0xc47ef41599a6e 0xc0c37bc6550ca2 0x27aa397c76b0ede)) (q (w 0x3e246fe843707b2 0x2ad41fd84cf0532 0x294a3a0c07f0446 0x1d5e18082fd05ce) (w 0xb3c192476b9672 0x1fe63c59086864b 0x13ba41ac6bd1c71 0x1d4c323483b8f16)))) (q (q (q (w 0x211684b800e907f 0xb82423c70d1029 0x18bc28542e18962 0x4042317cc7f0d52) (w 0x10ca424c7070f5a 0x157c2db484b8c72 0x3b5461386f6909b 0x21460ff90b6909f)) (q (w 0x214e2cb85a70879 0x101a42bc3e10ce5 0x3eec40a485b8e0e 0xf2c32948838396) (w 0x129a443c6ab0402 0xa4c11444a783ce 0xb341d081c89113 0xe840db81a48393))) (q (q (w 0x15d453848a3859a 0xcbc67148a58b0e 0x346455e8264917f 0x21fc30d42658986) (w 0x2396258908a90ff 0x1d124efc4bd0c65 0x7bc53849e38972 0x27ce434907893d7)) (q (w 0x2002503c1eb05ed 0x2a44514a218ea6 0x122430484390b3e 0xe7c0e481b70386) (w 0xd8c2ad82cd05ae 0x1aac61b41c9a1f6 0x182620386788913 0x1eb4384839116a5))))) (q (q (q (q (w 0x103c3b884329147 0xb045474a518f26 0x192529cacb06c6 0x1960468a090222) (w 0x19524ebc7a913ad 0x28541d34a6183d6 0x2a2614a8a8e94f7 0xeb2037c4a100dd)) (q (w 0x3bc41c34aa599e6 0x3372571c80f156f 0x2b963e0880d090e 0x44e41d388911429) (w 0x2cd62af843c95db 0x291c1d38271070d 0x40725a4c3631596 0xf642154b4b8f56))) (q (q (w 0x2d8e36a838687b3 0x69a5bdcfd9148e 0x1954327802b0fc6 0xf4c1b090168fc7) (w 0x193c32880331f32 0x18e43c986cd0d36 0x2ede0898c349723 0x20fa5e9c0892141)) (q (w 0x200c40086ef0dda 0x4443f1483f9a3a 0x57a3f1c7930796 0x89433a4bdf80fa) (w 0x19525fac25907f6 0x82e3c9864f0416 0x300e0b1842302bd 0x1bf47ec8b630e79)))) (q (q (q (w 0x16ac5294b639882 0xf2c104865494a7 0x82480b83d29833 0x21fc7cf889a9837) (w 0x1e143d284d309e2 0x10f4256874490ff 0x193c3e18dd1078a 0x251c5c888ca9137)) (q (w 0x30de18589429843 0x198261fc7931e21 0x1fbc1d4875f0ec6 0x41343fe83730f6a) (w 0x15bc84a846308da 0x10c43f856d0af6 0x172c57a8a9307b6 0x19863fb87a509a6))) (q (q (w 0x251a43fc4b31c85 0x1a544904c6b98de 0x1b341074c75921a 0x1bfc121905d0e7a) (w 0xd841a88c59165a 0x31e617682d914b6 0x4a2330c67b0cc1 0x294e84b8b4314a6)) (q (w 0x32842a38f810f26 0x1424274897110de 0x25ac04987cf05da 0x23d461b8c790cc2) (w 0x922330c0010cf6 0x24c4b5486f94ae 0xd841a88b2d10de 0x433d8c370cc2)))))) (q (q (q (q (q (w 0x1dc444d466191ea 0x1b343c98c291b76 0x198633089749137 0x226c5b19025138d) (w 0x2742610c67b1842 0x2cd263cc9530d2a 0x116c55b8cdd15ca 0x31e43d68a19148e)) (q (w 0x3086610887f0f26 0x1a4439e86cd138d 0x2d8c62c89530dfe 0x324e1a8867b1ba2) (w 0x316466fc7092145 0x324c43f8c79156e 0x1a2c4db4c219842 0xd2c64f4c939376))) (q (q (w 0x33742af8aee99c7 0x1e4c3d68ab71432 0x1f3c284861112f6 0x33d61a589d099db) (w 0x294e5c28a531f01 0x24c3e789bf1486 0x1e4c676834b133a 0xbb428484e919c6)) (q (w 0x1c243384a4394b6 0x18e44ce87ad19c7 0x90c124820f0126 0x316452b8b2d20ba) (w 0x3084521836106a2 0x290e176867b09d2 0xd4462c8dd114f9 0x1a544e486cd1852)))) (q (q (q (w 0x29f63e0867b1fc6 0x273453e834b1299 0x447a86611486 0x257c34889408cc3) (w 0x2562676ccc51487 0x226c328864f1836 0x33b43c986390d9a 0x1984000867b09d2)) (q (w 0x23c434a890499db 0x258c34a89409a33 0x25dc34a89429a37 0x1cf2676c00119da) (w 0x31643668dd10dfe 0xd441ae8a431a36 0x1984000867b19da 0x33b62bf8ecc9487))) (q (q (w 0x212a69cca5b1485 0x373a425c79b03fe 0xb0446b8a8f03ae 0x243a547c79305ae) (w 0x24a45478acb19da 0x151c5294a8f8f9e 0x24a42ef8a8f12ba 0x32743e780930f26)) (q (w 0x142427488f312b2 0x295c596824294a7 0x18e47f681ff0262 0x24ec7e48920951f) (w 0x24dc7e4891c99db 0x324c2e58ced0d16 0x2a6c2cc87cf176e 0x34e433d8a53151e))))) (q (q (q (q (w 0x294e0008a430cc2 0x23cc4ac809310dd 0xd841a8835d165a 0x433d8a4314a6) (w 0x226c4e44a438cc2 0x294e33d8fe30d2a 0x24e42bf81d31ff1 0x25342cc87cf1372)) (q (w 0x2edc1ae891f14a6 0x290c481899712c2 0x271a49cc6610002 0x26744a9889b0d22) (w 0x31e24a9c67b16c6 0x30844a9887f116e 0x273453e894c916f 0x30841ae88b69487))) (q (q (w 0xd2c4b348b79486 0x2a3c2208c9e94a7 0x110633d8a5b14a6 0x16441728caf1381) (w 0x16464e6899712c2 0x2cb44ac80930491 0xd841a8835d14ae 0x23d445b85910882)) (q (w 0x19ec27486611272 0xd7460d44418002 0x1b345c886510c9e 0x253c4a587930c72) (w 0x25da2c8c67b1cb6 0x1a3c2c8866194b6 0x13a420686990d26 0x240478b8406916f)))) (q (q (q (w 0x1cf483286cd08f2 0xb6462c86ff0e86 0x25dc1a88361165a 0x164445b89750a12) (w 0x103434c86930d1e 0x433d84e90882 0xebc67c8c028883 0x82e09587e30416)) (q (w 0x172c5818a931242 0x209c41284d31376 0x24323f1c78505da 0x172c5818a930416) (w 0xbb43f186951292 0x209c3c2867b09a6 0x209463c887f18d6 0x2fd4007420b9036))) (q (q (w 0x1fc453a876f05ce 0x3f402190b28fc7 0x2bd4549861b01ae 0x172c3c284d309e2) (w 0x1f8c63a80d78afe 0x206c63c88271376 0x18e46358c191faa 0x19ec412887f0f26)) (q (w 0x4ac5ef800e81fb 0x2434549811314ea 0x35e4a485cb01ae 0x306406b869501f9) (w 0x19ec31c820b1a36 0x206c63c8c6b104e 0x35e412887f0f26 0x3f64a686951391))))))))) (q (q (q (q (q (q (q (q (w 0xd841ae87e5213d 0x1e4c07e863901ae 0x433d887f1a32 0x2c8206bc441104a) (w 0x72207ec3cb0402 0x19347e641c9827a 0x1da446c842b03ae 0xb5c160892b1bfa)) (q (w 0x2ad40e484cf0cea 0x14242a683fb0446 0x1e4c40d8827104a 0x42a105c0930c72) (w 0x42e28484e9020a 0x3f4105c20b001d 0x209c2e5810b0f26 0x25c45b989110a9b))) (q (q (w 0x32844b5867b104e 0x15344ae47e3904a 0x2e2c46b454d904e 0x25742bf855b05ae) (w 0x1fc476689288fe3 0x172c2a6890f0afe 0x256464e895d0126 0x209c412867b0fc6)) (q (w 0x724082800e8a9b 0x72640d8827042e 0x724499810b0415 0x24c40d88270a12) (w 0x18e4098879301fa 0x26744b38c9f06ce 0x19ec269854d22a2 0x394a085c81b104a)))) (q (q (q (w 0x19ec66183010e82 0x2cb443741c9a076 0x24c56081c905ce 0x42c3cb8a8f2076) (w 0x206c41284e911ea 0x433d80d70882 0x23b45b988f28217 0x2dcc48a41c991fe)) (q (w 0x724049899312b2 0xd8c1ae8b2d0492 0x42c1b083a106a2 0x433d80d712ea) (w 0x357a06bc441104e 0x422080d70d26 0x241444d890081af 0x226c4a5410b91f2))) (q (q (w 0x26ea0e4c947129e 0x19840e4420b9606 0x19fc6b080010cf6 0x1f3400086890d06) (w 0x2dcc47f421781ae 0x23b452b86cd1d4e 0x23e447889051202 0x1cf21b3c0010cf6)) (q (w 0x1b34220c86f053e 0x247452b809318b2 0x1f34486892103e6 0x25220f9c36306a2) (w 0x15364a3894b20ae 0x271439e86cd136d 0x25ac049886f053e 0x19ec6e88b730a9a))))) (q (q (q (q (w 0xd4462c89d90002 0x196c1b381f30002 0x19ec10b836306a2 0x433f86830d12) (w 0x295c22041f381ae 0x258c508809318b2 0x7cc4ac88f31282 0x85c1ae83510f9a)) (q (w 0x19fc34186890cf6 0x258a0f9c0d70002 0x209441389210416 0xd74000868303e6) (w 0x35c269821706c6 0x7cc343800083e7 0xe433a40d781ae 0x7ce3508b628073))) (q (q (w 0x31641b0838719bd 0x85e353889a8417 0xd9e4b5897712e6 0x250a220c30d12a9) (w 0xc4c4bb854d94b6 0x13c42b68a6e8cc3 0x1e942698ca10f26 0x1c5c44280010f0a)) (q (w 0x27645478ca08e83 0x1d043f1c9430cf6 0xc4c33080010e2e 0x254c33f8a428cc3) (w 0x259a0e4c67b0392 0x25d23a0c96116c6 0x7ce4bd896b03e6 0x19ec33f830d0e81)))) (q (q (q (w 0x25ea3a0c3670002 0x40e4874105ca 0x116c59a41c992ee 0x2864523880f15ca) (w 0x1f043d68793156e 0x1c5c4bd89d91942 0x198400081c90e83 0x197c49541c98626)) (q (w 0x7242ef83131286 0x19fc0f98ca08393 0x35c0e480010c7a 0x7cc3a0836683e7) (w 0x72606b81c90002 0x35c0e4835d0881 0x7ce22080d68393 0xd9e4e186831381))) (q (q (w 0x35c0f983130fc5 0x35e0e488250002 0x72639e86ff18b1 0x213a330cdbb1ba1) (w 0x16444b9874183fe 0xd743cb840d09d2 0x19ec34786930d32 0x1d044a745918002)) (q (w 0x19ec2c888252076 0xd7400086990d26 0x103427481f30f2e 0x338a06bc96901ae) (w 0x7ce3d68259165a 0x9622c8c3c515f1 0xb2c5d947e38daa 0x1c16382873a8597)))))) (q (q (q (q (q (w 0x2d4a3f8c69b1d11 0x2f8c063484f8e26 0x31e70f88530c5a 0x213a442c45117b1) (w 0x22143f5484f95ca 0x226e3da87ea910b 0x61245bc111168d 0x100433a45678ace)) (q (w 0x24362a4816291e3 0x30405e82a50c11 0x182629d8ff6854b 0x35b2459c5fb1165) (w 0x14d485649398f62 0x1d2e346874a9283 0x28da4a3c5392151 0x1e0457f494f8f42))) (q (q (w 0x10ce3c9843292a7 0x36e2508c79b1831 0x1e347d84a438c0a 0x29be3d5901e94a7) (w 0x435253ec78d1701 0x1e245f84af58f4e 0x86659c821895f3 0x99210ec0fb0439)) (q (w 0x207c5b142658a8e 0x2c862e98eca95ff 0x107259ac78b1f41 0x17cc866441d8f3a) (w 0x2d4e4109166968f 0x2912126c24d1285 0x206c5a44a45801a 0x1cbe3af872e9693)))) (q (q (q (w 0x43e2547c69f151d 0x1e6c3a04b638f4e 0xa9614e82a48e83 0x35aa5b9c7810fad) (w 0xda40a64b818f1e 0xb8641182e0829b 0xfb25c5c78f1aa5 0x1eac88b43ed8ff6)) (q (w 0x6463c181908ff7 0x29d25c8c7a91ced 0x1b7a5d9c79706d2 0xf5421184210566) (w 0xb9c12c850108ae 0x3b040048277041a 0x1fcc3bd85050c9a 0x1e5c2d883010eea))) (q (q (w 0xace1b4812105fa 0x2d1a210c68114dd 0x10ec5224a6f8a7a 0x19660828658948b) (w 0x2f220c8c68b0321 0x2a344764b47876a 0x3702546c56d0afe 0x1f143f1438f871e)) (q (w 0x19223f1c7ef0e9e 0xeb25dbc7c30b2e 0x3f625e4c7ed2006 0x205c3e088a3071e) (w 0x228e6868a46871f 0x71a37dcb230df5 0x3e442144a4782e6 0xd545e74b2382d2))))) (q (q (q (q (w 0xe444234bf18f2e 0x157c40848478c0e 0x2ec439e85b7052a 0x3d5c71686cd0d4e) (w 0x1f046148ae90e06 0x3fc4884bb1902e 0xad4157887497eb 0x1d5e5748756855f)) (q (w 0x3f8c4a5867f1299 0x3662e580d89297 0x25366378e8318d5 0x1b343c987851ef9) (w 0x2ba4381873a9807 0x205c5d88c290986 0x3a39dc6cd0f82 0x275406b4bb187f6))) (q (q (w 0x380c58481f29833 0x306e64580d69613 0x257e4af867f12c1 0x1daa32ec65d0a19) (w 0x40a610cf8f0226 0x13c4286856d07b6 0x30643c287a509a6 0x1eb47ec8c1b0f2e)) (q (w 0x1f0440b8ed70b82 0x37c470d410392f6 0x31ae60d89711256 0x23fc54682ab11dd) (w 0x2a3660d80d718d6 0x422a3abc7970ead 0x3e3c6df80930902 0x14241c78a8d0eae)))) (q (q (q (w 0x3b5c0768c1b1832 0x25ec3d687c1102e 0x19fc48141038206 0x40c822438f9202) (w 0x24c61041038002 0x2a7458b8ca91222 0x1e5c60c89710002 0x40e06b81031836)) (q (w 0x2a360498f8f0ead 0x40e00081032089 0x300c1b489511515 0x10cc68f8771075e) (w 0x134c081862f03fe 0x962081cc1b1832 0x2a2e3cb8ae91a0a 0x2a76347867f132d))) (q (q (w 0x2a744ca86871381 0x300e58b80d6953b 0x4192610c7851a29 0x95c37f8f8f2116) (w 0x1d0c4e288e498d7 0xb1437f8f8f20ca 0x30848108a8b04ae 0x208c33d84d30a12)) (q (w 0x460c8c1b0206 0x2716411826491cb 0xb1437f822d18d5 0x2394076875704a6) (w 0x142460189c5153a 0x306c60c80010cf6 0x10f2116c1031046 0x169c3b88c2905c2))))))) (q (q (q (q (q (q (w 0x7fc52884330b2e 0x306c0818823045a 0x32bc1b341039832 0x40818ca0845b) (w 0x2474345892085c3 0x306c872836486cf 0x2662219cc1905c2 0x2762472c9050126)) (q (w 0x10ce08180010866 0x142c76f80272035 0x19ec06b8365162e 0x306c21980ed0002) (w 0x44ec8c1905c2 0x1a0c4cb40d78206 0x35dc5ac41039332 0x10ce2708b6e85c3))) (q (q (w 0x10f24e2c3db1b85 0x2862528c59b0b5a 0x1bfc3a14b598416 0x2d7c01784fe96df) (w 0x2eb42834c0387a2 0x44725d6c7950f82 0x69a60cc6b50e32 0x2b6a60dc09b023e)) (q (w 0x342610c6390d3a 0x31d605d81cb08f6 0x2a261d38a890759 0x90c82e8277041d) (w 0xa5614a825898f3 0x25fa64ec4b70861 0x8045af4c9f8612 0x13646734caf8c72)))) (q (q (q (w 0xd0c4394cc38baa 0x1d2c4504335866a 0x11d42888c9109b2 0x16b46fb43438b96) (w 0xe043d68b591a26 0x337e495879512f6 0x10f2086c10d16cd 0x31c4774b6797c6)) (q (w 0x32ac1484ce3904e 0x339e7a6843c8523 0x10f2676c6930e3d 0xf3433a86710906) (w 0x1f143e18505165a 0x18e43ca87690ee6 0x10dc2ab4cf98d3e 0x34161e6843c8aaf))) (q (q (w 0x2a22449c8930781 0x344e1b18d0d904e 0x10e621b84390c15 0x14421b6c32106d9) (w 0x324268ac5d509b2 0x23d209ac837026a 0x160c5384d198882 0x26342ef892c9a37)) (q (w 0x10f268fc5c11e56 0x3cf269cc44d08fa 0x1fac7bb869f0c9a 0x183c3e184df176e) (w 0x3cac6868b1f18b2 0x322c4b4824d104e 0x150c2d189430f2a 0x3464284897118c6))))) (q (q (q (q (w 0x2c7c45a8e3a8c1f 0x150c2d18a5f0c66 0x183c68c864d9046 0x22d643a8da28c1f) (w 0x3dda6a9c60f12e1 0x188c0e54d5987aa 0x2f1e35a8bc68c47 0x31626afc7930fe1)) (q (w 0x35961d583ad0536 0x29963b6876f14c9 0x1e542cd84df09f9 0x2dee1058b7a9ad7) (w 0x17fc50c8a731021 0x37d43ca843d14a2 0x3572539c38d1dda 0x41126b6c6b5075e))) (q (q (w 0x182a557c67b155e 0x20442cd87e91eca 0x1cf43668c788c17 0x30da63cc6a3165a) (w 0x2b640e54d9b8696 0x2b6605c8c750386 0x354263ac35d12a9 0x25d44b9830503d6)) (q (w 0xe1c577876f12aa 0x166c27b86b50daa 0x31d450c8d3b1852 0x1e545bd87c10c22) (w 0x257c6b64d518a12 0x44c428384fd196e 0x4164305876d1ee6 0x374412c83870e06)))) (q (q (q (w 0xd741b0835112c2 0xd463ca8b7b0f9a 0x30a44aa82e51afd 0xe1c577460b8f82) (w 0x34ec2cd86d50c16 0x14246a883511432 0x10f21a8c6110f2a 0x29cc4bb460b8b36)) (q (w 0x25860fb82fe92bf 0x286612982550729 0x29ce1b0838720b1 0x3412577c7711851) (w 0x4de71681370f86 0x3b5a5bdc77309f9 0x46c8a34cb78bd6 0x31643f14d5191fe))) (q (q (w 0x380c7ae82588fc7 0x1b343b887c50262 0x3d7462c4d6d8d52 0xe2c76e4d7f85b2) (w 0x240c21088f89b3b 0x368e32688f49b3f 0x38ac3bd8c9b07a9 0x168c2a18ecf0236)) (q (w 0x1e5475c8d589b4f 0x35b409b4d598b46 0x34462a28d10826f 0x27ba428c35d10a1) (w 0x3aec79549ef8a86 0x3de436c85a30a86 0x3b3c5bc836c9adb 0x168c52684df1e92)))))) (q (q (q (q (q (w 0x339a1b6c5430f2a 0x1e542a18633176e 0x150c58f4bb78b46 0x36763868d9c99cf) (w 0x1c2c11284010cf1 0x27bc6b68884844b 0x10063e085a30f2a 0x1c2e2d18a231a31)) (q (w 0x1c2a081cfa70205 0x1dd417f44018802 0x27be1ae8a8103fe 0x1e545268d9d18b1) (w 0x150c3194a4d8b46 0x168c3ca87c1110a 0x35b606e8124910b 0x2ede2d18ce7176d))) (q (q (w 0xd744b086df1d49 0x1e542d18bd90eea 0x2f663b98d5892c3 0x21226acc4d11899) (w 0x408454548498bea 0x36761648c589517 0x7a1a8c95f06a1 0x20dc0f683b900d6)) (q (w 0x15cc1ee83e31142 0x32f42c1818f031a 0x33144b4406b8c36 0x18820c6cc3712aa) (w 0x6320c7c4970b06 0x1384711418d93aa 0xd420b0c50102c2 0x42040b041ed8e2e)))) (q (q (q (w 0x5868408a090a8a 0x5821a8c7a51ffd 0x24741dcc1150b62 0x7640f08901126e) (w 0x427a1f1c79503ca 0x29a43b8836106ba 0x318a41bc6cd1c5a 0x250a4afc94306ba)) (q (w 0x42fc47a4cc598c6 0x257c6148775198a 0x30bc4a183130f2a 0x30ba0c6c18d1286) (w 0x257e4a18c6306ba 0x36c647681df11a1 0x2ac423b831d06fd 0x36e60e9846e863b))) (q (q (w 0x275e23b875513ad 0x36ee85f8545211d 0x1ad425282bb0e49 0x1dd417387ed154a) (w 0x1a543ca8c63217e 0x250c18988f512ee 0x1fba0c6c95f031a 0x10f24afc79516f6)) (q (w 0x30bc4a24225844a 0x260a0c6c9d5031a 0xc3c189895d1aa2 0x6360c68949186e) (w 0x2de428285451a51 0x3fcc0d38eef0ee6 0xd8c2d88795022a 0x32440998134928b))))) (q (q (q (q (w 0x1ae7ee806a8267 0x379a09ad0470b25 0x23644ba877900ea 0xd7485f8a0b02be) (w 0xf6c1a1812b12aa 0x1e540358cbd0006 0x1e9430d856d03be 0x46c4aa400390ae)) (q (w 0x1acc4bd800300d7 0x63440d887f081a 0x160c30d40038c22 0xf9c50b43438936) (w 0xd4430f449b8dd2 0x24a40b0895886a3 0x2ac4144831c82c3 0x10c84a431d96c6))) (q (q (w 0x143a288c50d0a22 0x31341f087591786 0x24ec1dc89208b27 0xf1c83f43b98f2a) (w 0x1f3438b8d608d67 0x25764ea8611031a 0x2a964a1881b185d 0x25cc48880031c91)) (q (w 0x250c61b8977093e 0x634552882d128a 0x4242001c95d0c22 0xc662835d1496) (w 0x63406b8aa5105a 0xc4c47a895d0c22 0x206c4b440039286 0x24aa552c5cb12f6)))) (q (q (q (w 0x77c0e98cf31e3e 0xbf417382051c92 0x25dc1ae90bf1222 0x6344ea8aa512ba) (w 0xacc08d87950c22 0x25ac5258eea92bb 0xd7485f895d0ef6 0x35c662811b185e)) (q (w 0x250c55280030f2a 0x23d4308818d13aa 0x1f8a001c9430626 0x123c2b687430dfe) (w 0x636412861f0c3a 0x24fa4aecd9b12f5 0x33924eac92503a6 0x2a9630f861d0ae6))) (q (q (w 0xe8a5b1c34b12f5 0xa8462c4b7998b2 0x3441d683ab16f7 0x24aa631c2d7011a) (w 0x33161cb8db90f9e 0x1f3c6628f470cd5 0x59c027800e998b 0x25ac5259081212e)) (q (w 0x23456c8b7899e7 0x4645044ad985ae 0x24c7d9892b02ce 0x24444b58a4b03a6) (w 0x164e2c9897496f3 0x3cda694c0651df9 0x88462c4d51904a 0x5326dcc55b0492)))))))) (q (q (q (q (q (q (w 0x370e49089630b62 0xb6456588251989 0x38c0a44cc5904a 0x133c0af81498446) (w 0x23644ba808d0d3e 0x3dd26f8c1a903ae 0x35444be8a2f078e 0x10c26fbc6a90d9a)) (q (w 0xf1c2a28df98d56 0x23960a588e51332 0xf1c2a280931bf1 0x209463188d89bf3) (w 0x25a44bb84a1091e 0x37f60018e490c3e 0x1d5c4368f8f0b25 0x25545338435011a))) (q (q (w 0x1e9411580d711b2 0x40f46fe83090006 0x164e30f84a10922 0x15cc4aa82b31221) (w 0x18746fe83090b26 0x164e30f849f12ee 0x243e17c8945121d 0x243c4ab82b31225)) (q (w 0x255e6628968921f 0x380e2c98dfd8006 0x74c4a2c9451221 0x387e2c98e0312d2) (w 0x4ac50480111921 0x27a412d8b908023 0x4456c8373142a 0x24ac5b184751142)))) (q (q (q (w 0x14243e6858911b2 0x184400189770023 0x77c7018e1f0f4a 0x3a142b985930b06) (w 0x96e701896912ee 0x380c12d894512d1 0x24a469488d684b7 0x256c48885b10566)) (q (w 0x16260f081e70612 0x35c2c9825b03b2 0x39244c4425b8006 0x2516724897691af) (w 0x1a7c04682d71b71 0x164c0ec895695b3 0x37c24abc9770006 0x25ec61d81a30dca))) (q (q (w 0xf844b48e9506c6 0x16c408a8cbd07b6 0x74c4ab849f1222 0x1e943ca850903b2) (w 0x96e12d85930006 0x424abccc512ed 0x18440ef83430ae6 0x292008c49f0c36)) (q (w 0x24ac0db85f904a6 0x244408a83630346 0x127c30d856d0022 0xc3d2896912ae) (w 0x96c2c4825b0b26 0x4600180d70b26 0x2964ac82f912f9 0x24c840820f04cd))))) (q (q (q (q (w 0x20943f1825312d6 0x33cc06841b78f2a 0x25ac04988d905ae 0x35c0db8977094a) (w 0x123c17680110006 0x96e30e856d0c3e 0x243a133cdf912d5 0xbe40db8977154a)) (q (w 0x25a430e856d0c22 0x8ac18a88810022 0x25520dbc14b0006 0x24c0db86ab0a16) (w 0x440018611014a 0x123c133896904b6 0x29600880030c3e 0x39ba0dbc01112d5))) (q (q (w 0x286c0b284d10256 0x15140498c8b0236 0x373c0528003036e 0x3ecc08a8b78814b) (w 0x35c00880a512d6 0xa2c46040118006 0x2962108c0510fa 0x106420980150781)) (q (w 0x25a440d87ce836f 0xc4bd892b04b7 0x99e00885cd0b96 0x10641d989f32045) (w 0x108460286350dd6 0xd3a145c49f07c2 0xc5646c8911022a 0x1d5a1a1c30904cd)))) (q (q (q (w 0x24ac42e895514ce 0xa2c4ba434f902e 0x1d5c4b987cb0f06 0x8ac3e089550236) (w 0x24ac06b834f12ee 0x442e085cd0686 0x442e5897b0006 0x442e6892a8517)) (q (w 0xd0c184825a8687 0x22ec007425b8006 0x2bac40a83d10532 0xc0c2ed83910ede) (w 0x299c0ff8c7f0eae 0x96c3e0879512aa 0x170400180d70686 0x25ea145c28b0022))) (q (q (w 0xa2e008828b0b96 0x236418a80650b79 0x79c48885b11256 0x1704001826703c2) (w 0x25ec14580110b9a 0x1642032c0110b96 0xacc48a42678eee 0x1dec64d428b92b2)) (q (w 0x28241e48955153e 0x15140498a6702ca 0x35c12d892b12d6 0x19400885cd0006) (w 0x4600885cb12f6 0x4447a40658426 0x19603289548023 0x25da12dc21b1b0d)))))) (q (q (q (q (q (w 0x288a172c96905ca 0x25a218ac0651b9e 0x4418a83438622 0x35841ae8a5a862b) (w 0xc3e6896912ee 0x40b418e434f80ca 0x24443738aa5111e 0x194008897b0566)) (q (w 0x441888315069e 0x33744288cd8863b 0x25a440d835d0702 0x17044bd82e50e2e) (w 0xece3558ada869f 0x172c2e68311069d 0x440018065063a 0xb64351818c863b))) (q (q (w 0x1d645d2824a869f 0x1444352809105ae 0x127c60c896b1b22 0x33f42b6834f12ee) (w 0xd4430f861d207a 0xacc4b989110f06 0x1e943ca835d151e 0xc744ba80650006)) (q (w 0x4418a897b0686 0x173466f834280cb 0x444ba80650b96 0xc9478f4065863a) (w 0x306c08682d7001e 0x11bc49588d90b62 0x79400189691222 0x1940f181d503ba)))) (q (q (q (w 0x366c0f640118022 0x1fdc6b38cf50fee 0x19600180110d06 0x18fa0f6c95d12cd) (w 0x24c564842d053e 0x25ac5258aaf078e 0x1a1c32d867b208a 0xc06b82d9104a)) (q (w 0x12e430543158022 0xf1c6a88d7f03d2 0xe3c47c810b0d9a 0x196c3e68825062a) (w 0x1a1c33d867f0d06 0x2392085c0030022 0x196c482822d2002 0x10f20f4c6870d06))) (q (q (w 0xf1c25684b91ad6 0x28bc4c2897d1bee 0x35c0f4810b11ee 0x44343867f0006) (w 0x25a403281ec8217 0xa032c10b0b96 0x6344ba410b8696 0xb6441287cf1266)) (q (w 0x19ec3ca818d8a12 0x25dc0f4c0030022 0x10b20f6c0650216 0x24c7a183c71762) (w 0x25ac18accaf0a8a 0x7b434989751942 0x3464008867b0006 0x196032810b03d2))))) (q (q (w 0x1a4c4c2831512f9 0x25a2085c67b0d16 0x25aa032c44100ca 0x193a0f4c9770d26) (w 0x1920f6c451089a 0xb9400140659916 0xf1c3df431d8e2e 0x25cc31781ff11f2)) (w 0x44343867f0006 0x64b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,1139527814988177495),(2,58337607281144810483351615),(3,220453289377796),(8,1139527810693210199),(11,3837341644433029382212),(13,572019281996046398),(16,8301940156211544694937),(28,628947897750361596845895303334),(31,139650862661685),(40,1148541612990996637),(48,1085493417432424617),(50,9335011866980219805728),(53,117108257234996),(55,3837359656632179826705),(57,8264843990133075779605),(66,7674750854955835465861),(82,2555860939762476901350322098241609),(87,15089787958355189424134),(88,1013432526336262303),(97,67102983763327300746215558),(99,9445872500154570449055),(100,141304358510704),(106,27203708975703518253211654),(107,16979255381),(108,4685909891720541315093),(115,1843241),(116,32945590042491546430193692),(119,2515249074903823188992562502352900),(121,5963320610572159880481292006260742),(126,9003051565391755419781),(128,274855634311405921422960656412),(129,131956832010345),(133,571992680534051082768665616448),(134,8117526762517597233299),(150,8892344059559182409885),(151,9408965512751395758175),(152,9335097462319832473769),(153,119990241451739539671605252),(154,37480131907821365579317276),(155,633901773933556344464890044585),(164,69823362050408539378376855),(166,76473413518672111051448468),(168,45944494316609227370790936),(172,38387896309805347112812591),(174,1031423832416747653),(176,4949452701290234562241735600537630),(187,9224371956933029240979),(197,4706043976286440924873786215661721),(198,345768926576544877358031062809951209185312),(199,436891499951816733),(200,6678387956154769383516),(202,53198529038822694076924040),(203,12886147096),(206,8154397711225463095432),(215,7121258456903845126292),(216,1148550411634647238),(219,802216581217963559589350285382),(228,5192923329041194570895914067009712),(244,16107765865),(246,9003056068993060839629),(249,77077581330138582339649705),(250,9335137974922853712048),(261,1148557008704118973),(265,1245237),(266,74357830281905344559308966),(267,77380587593330981982445756),(268,9408654724793481027741),(270,3136185199805092503558),(274,74357461319995124302078087),(278,131956832239721),(279,896281203341713490),(280,563009332753956893),(294,1139534411453693992),(295,1432213955031851038),(296,213858904293420),(301,88860106489297750485958662),(304,508967238012370989),(305,8892344059559182409887),(306,9445818456958035107993),(307,76473561146694287354339529),(316,67103500272163014149587092),(325,9335011877973658075164),(328,279807698175818433819364941838),(330,105015844151468),(338,609136323133382041685091147919),(341,436899747228819487),(343,1842034374364053553),(345,139102516584605),(347,1080943079768596521),(348,4169450606598088564777),(350,77380144848943670346776751),(357,8892267488468435869832),(368,21103969179244887944011305021704863776),(370,9408978987814740688960),(380,8265100717857529208985),(382,103366241058964),(387,562996688168656916),(394,70126220964851972092272793),(396,1572917),(397,596741507091464576815783280772),(398,631425893485924575254799900736),(401,9261364528668149719208),(402,626470505518162384070915055640),(404,9076897086833086128283),(409,563013732344012859),(410,1819487788119474205),(417,1572889),(421,140204712665257),(427,9371648620262064889941),(434,1040457421158785193),(435,1080989265364328476),(437,224851335888900),(438,631425892895655804092420554905),(448,106115690905630),(449,1076457625304760400),(451,140200686117036),(455,1035953268822188056),(461,4169256928723025002513),(473,8449626716386238996644),(476,626470203286797579894965649436),(478,8449514115399096279176),(479,8744279165676485885988),(492,4706083592785844875715963922743428),(497,626466576509338706869377048609),(502,8194407951708271570803958917775410),(505,70126220906302428560302216),(512,633902378470248622275195158721),(519,9335178533710396661980),(520,8449478080004806123673),(523,38387933203293494263472198),(526,66498779337646440900370566),(528,495452590638293065),(537,64381867651527906635710611),(538,224306412503116),(540,1008928926440464542),(545,1139510222534189209),(567,139100905013276),(570,572019280922140745),(571,572024230469492830),(580,9408879935013365555335),(589,35667481111223211886567503),(590,436895898266763281),(595,6815166954715201037145109479039009),(596,33853465129440271045066768),(601,131956697014313),(608,8892253978219175354504),(614,1080987069898621072),(615,1071984270166769830),(621,463918595274121235),(636,604184865318429941228973097109),(639,990910679573102740),(643,9445881522748330311893),(645,9335097462316812542088),(647,51682885550102),(650,108313439240333),(661,999917878962077846),(664,1013428127551529110),(677,72846082571931021915398279),(678,1153054008711544872),(683,1144036915261579422),(684,522469789684899860),(685,574473396352879371023644090504),(691,1004404982089474194),(716,1139534413736353961),(732,1135030266232471708),(735,1139546507558756505),(754,27203967239142594794635270),(755,38084668604606074516504606),(764,761195758468890759),(772,1040455223679312073),(773,1139532216055480524),(775,628950013038472994024095219799),(785,77681785922458677188673678),(786,309520072839564499570345607236),(788,77380144799411771899814089),(791,9335137994713458876569),(795,815247201072816281),(803,19276098108688549960134680277521121316),(804,5192923331761572848961158962184408),(806,1139543211977121945),(809,1062977070777794724),(812,8191345248066774179987),(814,35667407328750516205969490),(815,1153027620096778399),(816,77380587593330981445533873),(821,711654512695975969),(822,5071206587893929989214439466221718),(825,572019281996062790),(827,8412688192242479177875),(843,4169401049959085973512),(857,8449599694788474642580),(868,37480832969667857997201445),(869,37480722248671019093557292),(890,1157565304919687264),(891,604184865318429938479321612437),(892,13503584177088541343783),(893,38085258954455229361668140),(898,77380144848956864553672879),(901,9408979012006949953688),(917,9408979023553701093557),(919,74659729681894429093699748),(922,77077544414117043620905126),(925,631425893486010170043717460149),(928,70126147101307335890870441),(932,54432000286740),(933,508962288800735305),(935,1153060608667254972),(936,69825297104947),(949,9002826355171669549204),(985,1080973868241920017),(997,9408965504507206557855),(1005,4612235513113438691357),(1016,9003096605238333579428),(1018,9408812373322977894598),(1020,563003285440184340),(1021,123616465476733266517180420),(1025,69826371108926),(1026,9408947495606255362220),(1032,1153061708313116862),(1033,7896021713497137275014),(1048,213856219611140),(1049,4280081520999218257940),(1050,37783101318059662709833774),(1051,5192923329948073403046525343899816),(1052,563017029335293981),(1053,563000536661114948),(1054,222652312633348),(1055,172883050861813886856789872520580766662687),(1056,959366236768223379),(1057,4280131071041755308100),(1058,972861641279455364),(1059,9408965512752537133215),(1060,1148557008704381135),(1061,9335137995816191828137),(1062,8265145769249046364316),(1063,633902378470275652120437309614),(1065,139103322218702),(1066,1153060608666992819),(1067,4685981958111746515017),(1068,3350811),(1069,77077839584549018143350918),(1072,76774168810667520975085650),(1074,3350821),(1076,3252519),(1078,3350823),(1079,8560158547195238596744),(1080,217707194990636),(1081,222105241501740),(1082,224854020571180),(1084,3350833),(1085,213861052039244),(1086,216060075294796),(1087,131956697530473),(1089,5172633493308612027649046307135638),(1090,633902378470248623925267964057),(1091,1062975419631083653),(1092,126455716831366),(1096,1153060604975915181),(1097,14315123807345938309124),(1098,3252549),(1100,3252551),(1101,9445872510601273245819),(1102,222657145061452),(1103,218259904036963),(1104,217709342736460),(1105,77380661434362020106969276),(1106,37782363340203724858834988),(1107,3318097),(1108,9335043411426850447508),(1109,572019281996062758),(1111,68725584339004),(1113,1148538315932745878),(1114,33854018585804027250196524),(1115,8117414155484079988869),(1116,9003042556542897651821),(1117,6494042136800291659911),(1119,106114683756605),(1121,959377234770149510),(1122,9335065928324669931654),(1123,6087948019062444695620),(1125,125357748199465),(1126,563017031214735420),(1127,623994626029937016361509421204),(1131,72542633163502900751106080),(1144,74357498236005668105797767),(1158,67707742059755863905845396),(1171,1153061705292882089),(1177,1144031963700273247),(1180,1071983720276877513),(1182,75566903486297736943493277),(1184,1139534415213011077),(1186,1080917243191697440),(1187,968391028141875336),(1189,126459139391593),(1190,131954818482281),(1191,69827377872990),(1192,85772108210197),(1193,69827377856604),(1197,689132662241525788),(1199,77380587498748243787415740),(1200,42540427909027167736233862451151937705),(1202,633902378470167539337812926622),(1241,58337607564880934064799838),(1250,896324634721984520),(1258,9371657643955940237345),(1259,4685981958111276752969),(1260,16108011625),(1261,689131017068421254),(1262,70126220906302428157116551),(1263,9445818456959310561485),(1264,572025880072405054),(1265,77380144848956864352297136),(1266,779213455781740692),(1267,4612208495363965493316),(1268,69825297276990),(1269,250091091644622525645818544165),(1270,110511187443849),(1271,633901773675247879287813349545),(1272,463922444504735766),(1274,1153061708313116883),(1275,77380144857964065217847501),(1276,544759511306613043529272934545),(1277,51682885394454),(1278,4612208489316315996180),(1279,9408852906269715611798),(1280,1148536116774953113),(1281,99516071190662),(1282,572025879938170940),(1283,6087947994869833023508),(1284,87421443301508),(1285,135802303979668),(1286,73752444949314405024301189),(1287,7969952822025367494789),(1288,8560320698774204096645),(1289,9445872512251077689564),(1290,106115691282591),(1291,4353927054535982620742),(1292,139650795937950),(1294,192970331111500),(1295,9408708759741464232078),(1296,572022030506639422),(1297,1148557007965921461),(1298,9408852909568586088641),(1299,977365238222061640),(1300,572019281995890736),(1301,977365238222078024),(1302,35062686146501874832449572),(1303,8006751703236677795904),(1304,73753182891143743537709225),(1305,74357498236005668642955430),(1306,1040449724912705683),(1307,572025880072536158),(1308,572017632124526614),(1309,9445818439365111021737),(1310,50583239688212),(1311,436895897662758932),(1312,73752777004220180550230217),(1313,9408979020803177095327),(1314,8191286701271551254663),(1315,8191340761509711290518),(1316,8191327264457543114887),(1317,119307279958088),(1318,77380661434348274131263681),(1319,69827377872958),(1320,139103053717710),(1321,563017029805056045),(1322,8560262140434176327816),(1323,106115355779241),(1324,8117540287063462060180),(1326,4686022498755535159343),(1327,9445818456959310438553),(1328,9003056068993060732965),(1329,7379386762146062336052),(1330,74659582035878196790231193),(1331,84122639433780),(1332,9445872508951536042172),(1333,9371635122109512581172),(1334,69827176415294),(1335,1040455223410417817),(1336,3320765255823988736044),(1337,9408979023553701093565),(1338,1098981675319402643),(1339,1098995419684708499),(1340,968384434159108228),(1341,1153027620096802975),(1342,563017031214342189),(1343,9335178524913699397813),(1344,9445872513898734166197),(1345,1153061705292841119),(1346,7969952792885087879304),(1347,990910129817165977),(1348,9445872510600199282876),(1349,9445872508950931742894),(1350,626470506182335285602792186004),(1351,9335092958717990576297),(1352,122602056712224),(1353,51682885672982),(1354,9445872508950931939516),(1355,1139543210634780829),(1356,7969952819276588228755),(1357,1080989265095893016),(1358,126459139653737),(1359,7969952822025031950489),(1360,9297843613625530097688),(1361,8892375584755768656008),(1362,15053052124237509427229),(1363,8449622213886123122823),(1364,572022030171070526),(1365,9335052421375286984858),(1366,77380587521269540660576461),(1368,572019281996005438),(1369,1144019321397502110),(1370,1040442026653720711),(1371,1148557008569901247),(1372,72846562326919316090921136),(1373,73752518749803148616515732),(1374,9445746394416664862917),(1375,572025879535558743),(1376,8560158544446727987336),(1377,968358042658717828),(1378,118207768879236),(1379,972877035851686024),(1380,8892235973167320187016),(1381,1153060605781213341),(1382,572025878662783005),(1383,309520072839564499570345345060),(1384,74357940935342691024781490),(1385,7969952819276588228756),(1386,716156463525970052),(1387,972863841443577989),(1388,626467483793963237340257394833),(1390,33854018585810625662386222),(1391,887271254368264262),(1392,9445881522749001547998),(1393,633902378470293669817414828225),(1394,9445881522749001294014),(1395,76171182140357687318487176),(1396,139100905971886),(1398,77380587521253595862704287),(1399,9445872508951536099516),(1400,178676679950412),(1401,716156463324659844),(1402,572024229798355023),(1403,1139531116677685405),(1404,4612194982366663966756),(1405,3984965149814021595204),(1406,572010484829167686),(1407,9408979020804318355649),(1408,76473634987712128990462130),(1409,436895898602479645),(1410,131956697178221),(1411,508960090381426720),(1412,348491517758056674844917771386238482727081),(1413,9445818464106941382829),(1414,633901471333153050184327495884),(1415,140204578291884),(1416,1153027619291390109),(1417,508960090515251217),(1418,4280099539246220197961),(1419,1245249),(1420,4949482416688577839808586030219349),(1421,633901471333153050184327233708),(1422,851249057237991516),(1423,1153045214430691535),(1424,572019281592836113),(1425,564567459035597412695129923720),(1426,125357748035653),(1427,4612235521359776161861),(1428,81919790981188),(1429,99517815898244),(1430,1040433780048076967),(1431,1026930671908069381),(1432,4169432588350818664516),(1433,4612208495363965493268),(1434,563003285440069692),(1435,106115557138606),(1436,103915996954781),(1437,563013731270418492),(1438,563000536661000252),(1439,4169419070955336572998),(1440,9408830389920510238877),(1441,117658348609669),(1442,900799097895395409),(1443,454910297112125460),(1444,1148557009576534173),(1445,4058752127208774099017),(1446,436900846605959197),(1447,77078245480485829578571935),(1448,122602056810528),(1449,9408852893623519715476),(1450,85768417288277),(1451,86867257270295),(1452,9408979022453518598337),(1453,7822131125819473125460),(1454,77380144857962415681773744),(1455,8560320698775009263749),(1456,108312969494662),(1458,563017031214735452),(1459,77380587521267341637304521),(1460,7674638263315883761806),(1461,563013731270230067),(1462,9371846778646742966353),(1463,77380144830941916288123055),(1464,9408947493956987871391),(1465,68727664771132),(1466,594278926303840326245927731336),(1467,8892267485169498333326),(1469,1139516821416157327),(1470,572010485164269597),(1471,9076811516241478590614),(1472,3837377684775725842509),(1473,968391031027835033),(1474,1013420428419604628),(1475,8892362075606959333524),(1476,563012082607030332),(1477,30528771529027799841030148),(1478,9002984003701568995476),(1479,572025877991792671),(1481,9445818464106941358256),(1482,113260906135695),(1483,1026918033095172228),(1484,7674750854955969683591),(1485,508966136420106257),(1486,4685936913317500280854),(1487,4353927054535982473286),(1488,4058752127208035762198),(1489,1153027620231094417),(1491,9076843046387410083975),(1492,140202833862860),(1493,633883637463344099301259444240),(1494,9445881522747256512685),(1495,4169432575156477435921),(1497,139100368904339),(1498,4612194981816908292169),(1499,77380587588826834210037913),(1500,8117414164280441471121),(1501,563003286044188752),(1502,74357239914028594649227462),(1503,9076811514592278274246),(1504,9076770979995400183955),(1505,727944410248868925175312482327),(1506,106115557081245),(1507,9003042556540749717573),(1508,5192923331761572848961157552677052),(1509,4353927054535982620710),(1510,572025877857533981),(1511,9003038032051945513128),(1512,99515734925349),(1513,905309847033135237),(1514,38387490413869084560539692),(1515,118758464233607),(1516,626473528386311963368935227592),(1517,9002983985007522160773),(1518,140203907358901),(1519,905307647808536711),(1520,9445746396616225038537),(1521,9445872500154570481865),(1522,1153054008711544991),(1523,9445818456959444779215),(1524,9445818456959042117839),(1525,9445746396066469306525),(1526,9408969986663605567636),(1527,58337607564880934266126430),(1528,1139536062601142440),(1529,118757524684933),(1530,85767611654165),(1531,1153061705292841117),(1532,4169432575156343152648),(1533,1153027620231045287),(1534,1153027619626934417),(1535,1153027618150523025),(1536,1153061705292882065),(1537,70126147164368727669645445),(1539,69827377725500),(1540,572019282331623472),(1541,5132068673496292208019745470062727),(1542,75564874335441879278280861),(1543,69827377741886),(1544,572025877991768095),(1545,103366240837765),(1546,103366240018453),(1547,1245225),(1550,8855473099851636269140),(1551,126457259827241),(1552,1040457422299799716),(1553,572025877857574941),(1554,105014636109975),(1555,124807187701924),(1556,9445872513900143747260),(1557,463918595878494230),(1558,69521056619354309393874973),(1559,1572905),(1560,105015844151461),(1561,56631627399206),(1562,1153060605781254292),(1563,1376309),(1564,572025879736934494),(1566,9002857884217016131718),(1567,9335137996365948010660),(1568,1148550411634352305),(1569,636364051456599911014633447560),(1570,7859218307238809895077),(1571,7969952817076222886035),(1572,1153027619291496607),(1573,124806717800596),(1574,463922444504809545),(1575,8302021240249378193558),(1576,9408852906269715513494),(1577,954848893111279751),(1578,314472437459597813035324481574),(1579,5132053813682349063498124546613396),(1580,139101174472878),(1581,1135011022027219100),(1582,73752444949314401467441285),(1583,73752444949314401803075717),(1584,8855301925678172479529),(1585,77380587444692400922108049),(1586,138548934615101),(1587,3837377671030823256069),(1588,9298059818841827450941),(1589,4888635188481643205678709427503273),(1590,9371594577066536214561),(1591,131954817966121),(1592,1153054008711487661),(1593,9261364533069014925476),(1594,139101174472756),(1595,125355601207437),(1596,42540427911506070350592978073182109865),(1597,1753207),(1598,563017030879117397),(1599,1031423831812808851),(1600,959350843269857414),(1601,117108257235078),(1602,4612194980715517452305),(1603,72846082639502610793832584),(1604,15302557813),(1605,1474625),(1606,77380144848953015792959657),(1607,633902378470275642222282490014),(1609,1080989269927731296),(1610,8855473082259450224692),(1611,9371972920119111884869),(1612,139642339319839),(1614,70125999545371894375547016),(1615,116561118134325),(1616,16107995241),(1617,1144039663100477545),(1618,1026930676807311390),(1619,125357748265065),(1620,15302459497),(1621,508963937866604583),(1622,1080989269122424916),(1623,8560329707623531487365),(1624,16913301621),(1625,77380144799411771899838671),(1626,117112149426308),(1627,77380661420846272550281435),(1628,348491185633614272747359012979740235178194),(1629,631425893449098665299034153170),(1631,4169401060404647960601),(1632,860283745827127432),(1633,572007736318550042),(1635,68916889132202542184505492),(1636,4612172464368527310884),(1637,3136320334185749331972),(1638,4612140928723895689241),(1639,4169432588350818648072),(1640,508960090381459488),(1641,56826191711672146827321412),(1642,1080994217999302821),(1643,1080994217999442085),(1645,9076766473646993752159),(1648,106115355779217),(1649,626465669925654511470734721048),(1650,1837530776884428881),(1651,9445746396616023728281),(1652,9261373529272213880982),(1653,436899747496984607),(1654,508967238280806473),(1655,7932901679850289528979),(1656,968373436358566035),(1659,1148541612991094953),(1660,5132071145447509560596275303620756),(1661,522470889196527684),(1662,572010485097168925),(1663,572010485097603104),(1664,633902378470248625024578281678),(1665,495453140528414790),(1666,1031444175731146949),(1667,508960089911697440),(1668,1148557007630377119),(1669,73752592536779443454517405),(1670,9335151503315935174844),(1671,9408812373322977894601),(1672,9335011883480142913689),(1673,9335151503315935174813),(1674,572022029969711126),(1675,1067415241476603984),(1676,1474712),(1677,240188478467435059386320781341),(1678,572022030170808351),(1679,5152358504997597583681411370115136),(1680,1031445275377049801),(1681,563003285440167968),(1682,572025879736918076),(1683,37783101295547713162223652),(1685,564567156693471051244407005341),(1686,572022031244599355),(1687,8117535783463566090397),(1688,563013731270271035),(1689,563013731270221853),(1690,9408965508355497582782),(1691,572024230804594735),(1692,131406270963909),(1693,9408979022453853921468),(1694,9445818447610508075117),(1695,33853243727977340482420752),(1696,8523395679932775022793),(1697,9076798001594171465878),(1698,9408979023553701462238),(1699,563013731270139949),(1700,563007134804648013),(1701,563007134804615245),(1702,4353900032388126400519),(1703,4353900032388327940143),(1705,76776124638478873618284631),(1706,35667149065323536305479753),(1707,35667149065323536439697440),(1708,950316152532951113),(1709,77380661380308928101482672),(1710,4280131071041889673284),(1711,9335137998565105508516),(1712,141295566585920),(1713,4280113054993441464356),(1714,1153060605781213351),(1716,1157494381789184064),(1717,1139531116745236676),(1718,6641530511650326749316),(1719,9408924972110828986569),(1720,1139541013222342862),(1721,9003002018100078477460),(1722,122609975935006),(1723,4686022498754461556768),(1724,563007134804353069),(1725,4612172464368527114300),(1726,309520072507491574996653285412),(1728,631425591586592153365460287678),(1729,9003002018100078084165),(1730,1040449725718405270),(1731,60480052568102),(1732,572025878662856735),(1733,117110136283270),(1734,8117535783463230546077),(1735,860257356004376670),(1737,468429892288651341),(1738,106114751266832),(1739,572022031244574779),(1740,5111771402567281864138860839272596),(1742,1139543209829441713),(1743,69520614010078284644802584),(1744,33853944789827131569438764),(1745,1139543211977121816),(1746,9445818460806795624557),(1747,5132014198391723335806587216666777),(1748,563003286044188704),(1749,4612235521360380043309),(1750,1573016),(1751,563013731203326020),(1752,5756068777312087449624),(1753,1040453574143418569),(1754,70126220906306276918108296),(1755,604183655912936430039030988932),(1757,73752334214799069785006233),(1758,574473094970082794893888102536),(1759,9076883578782177681577),(1760,77380587633869974691815598),(1761,626470203286653461958110904348),(1762,572010485164277791),(1763,563003286043754525),(1764,1824027674583752780),(1765,1783495277937418316),(1766,4612194982366664065072),(1768,132504104681649),(1769,436900845800652817),(1770,1130537659036631188),(1771,138544975421525),(1772,6678284360167790911561),(1773,37783101295547713162223684),(1774,9445881505701805940886),(1775,981902929958609095),(1776,968391031363379333),(1777,563013732344234075),(1778,574473094970082794893887996036),(1779,74357498236005667501834374),(1780,8560262142083443769477),(1781,73752444949314404689027219),(1782,633902378359595187678180262094),(1783,65289669010057028514799751),(1785,8523395679932774531204),(1786,9445881522748665798861),(1788,8449568166842304110745),(1789,959366238379032733),(1790,76473450380588876086902817),(1791,3837359659931050475552),(1792,4612154448320548937801),(1794,99516339626118),(1795,12027664488512367419431),(1796,68726255427661),(1797,4353900032388126875727),(1798,62870636590033325060661384),(1799,88859848099756237056704551),(1800,436893149621911583),(1801,1148538315999994054),(1802,454914145603756037),(1803,1076486768202145926),(1804,981886983952621719),(1805,436899747228540953),(1806,9445746397715736682697),(1808,1035945575395221638),(1810,972888032578576517),(1811,1139534413736353940),(1812,4686004467312716144662),(1813,9335065929974743072916),(1814,9445872513900143747292),(1815,4612194982366663966780),(1816,37783101295547712356819004),(1817,6678405983748827086872),(1818,3837377677628094857224),(1819,4990042282926429514369593045598345),(1821,1085491219885859022),(1822,1013431426824708302),(1823,8744279165676485886020),(1824,436896998113927190),(1826,572025878662602781),(1827,9408979023553499766974),(1828,508960090515644448),(1829,972877035583185029),(1830,508960090381033489),(1831,972864940955205767),(1832,4353940564784773193801),(1834,8855513613009849483408),(1835,1153061705292939436),(1836,761192459732680839),(1838,972895729159970963),(1839,4685909890617472966685),(1840,3837386685927331012676),(1841,83022926913668),(1842,118757524668551),(1843,972861642084860036),(1844,972885831676231813),(1845,1148550409084076191),(1846,4612109407376003186714),(1850,436900847075713041),(1852,4685981954811332124701),(1853,959370086871089300),(1854,103912372674652),(1855,73753367372096930460377261),(1856,56826191711672146827321417),(1858,508960090515800137),(1861,572025878461734974),(1862,9076770979996407218326),(1864,436900847075713049),(1866,1148557007496159389),(1869,869299194305134737),(1870,6087988553658181394524),(1871,8449622216635707965641),(1872,9003024538847128756372),(1873,4169432575156343218193),(1875,77380144848956865694474416),(1876,454914145604149268),(1877,4280153591239049781284),(1878,563003285842878496),(1880,9445818456959444771017),(1881,9445602263833613918356),(1882,75566940623003906559590578),(1883,563003285574426644),(1884,9003002018649834406021),(1886,436899746758762521),(1887,9002898420463094104198),(1888,66498779337639292866560134),(1889,66498779337642041645703302),(1891,1139534415213011140),(1893,508960090515300369),(1894,436899747228540957),(1895,8302025742199402438809),(1896,8117540287063193264261),(1897,9408884439714182586569),(1898,1031427680908943508),(1899,9445881521099398504670),(1900,1013431976714764369),(1901,1013430876867518665),(1903,1031423831812767891),(1904,8523368657784919343254),(1909,8449581680390569533588),(1911,9335178530960543547549),(1913,8707908163812835532964),(1914,9335065929974743187604),(1917,9076770979996205965462),(1919,9002984002601856114836),(1920,9408879927867479834831),(1922,8302007727800557535380),(1923,9076798002144061571207),(1924,1080994217999245484),(1925,8191327264457945718919),(1926,8191327264457945768071),(1927,74357461301979076927676551),(1929,9076770979996205637767),(1932,1139528917520589001),(1933,74357129229057803783684231),(1934,1139528917520195737),(1935,869298093988085919),(1937,972861642218987560),(1938,2515298598550983041090666382344268),(1939,1130525566757953671),(1940,9445872500154570481852),(1942,1013428127148531847),(1944,572025879736934462),(1948,8449599694788474871961),(1949,968373436022988947),(1951,77380144857966262831538351),(1952,8302007728900203028615),(1953,1031441426146336915),(1955,1153027620096778385),(1958,9445872495206566863053),(1959,8781695141207319584934),(1960,4169459613796873404433),(1961,1135039063399170237),(1962,9076798003793396162695),(1964,77380661380308926490812592),(1965,8892362086054467592393),(1967,67405584369311056089612424),(1968,7969952816526467080339),(1969,968391028141883528),(1971,8117436686676624883865),(1973,103365100077108),(1974,9076798003793396162710),(1975,72846340934460285912645768),(1976,972888030699503751),(1979,9335065929974743187652),(1980,1148557009039925461),(1981,959366238378950809),(1983,123708548259990),(1985,75564874335441879278280851),(1986,75564874335441879278264467),(1987,86321931657350),(1988,1144046262788145329),(1992,125359158239381),(1993,9408911461862038323398),(1994,1837528577726980174),(1998,9335137998564367016093),(2002,123709689569481),(2003,131956831232073),(2004,999917878961823879),(2005,77380587633871626241040558),(2006,792726454291046533),(2007,999917878961578119),(2010,436900845800644625),(2011,572004986935042073),(2013,131957436235919),(2015,563003286044024861),(2016,4612194982366664163364),(2017,1013427024415490181),(2018,631424986976139899957829845014),(2021,572010484694507549),(2023,9335065929424987136153),(2024,1098994319703179412),(2027,1031442526463664276),(2029,4021858626415561875526),(2032,631423777755100336306609701014),(2034,972870438513442949),(2035,9076798001593970114583),(2036,959377233696596121),(2037,5172638443557316751253578446143660),(2038,1031430430090764457),(2040,74357498236005667703169159),(2042,67707742059738821475614868),(2044,572010485164728352),(2046,9445818456959310536905),(2050,995412079304810661),(2051,544758907139085352216846114964),(2052,544758907139085352214765666365),(2053,68725651431484),(2054,1035953268285317136),(2055,1837521980522930254),(2057,1153060607526084765),(2059,1153060606586691772),(2061,761192459464155268),(2067,954862087519248519),(2069,1013427024415588488),(2070,572017631654305817),(2073,8818336396986193051784),(2074,436899746758762513),(2075,563003284634443793),(2076,1022438075987951764),(2077,131956697792617),(2078,53332622811168),(2080,240187571441019956135555612716),(2081,2080887),(2082,15436906601),(2084,9371954918371362455710),(2085,2140029502325107515398),(2087,4169459613798484222000),(2089,1153027619291512989),(2095,17047535735),(2096,9445746396616157954201),(2099,8191327264454321799303),(2100,29017651170518961356374044),(2101,58337533764408135539343493),(2102,8707908163811694452869),(2103,38387896309805347112812623),(2105,74357498236005668642668679),(2106,8560329705974398263431),(2112,990909029500002437),(2113,66498890031625530464845957),(2114,8117526774614708363397),(2116,572025878663061566),(2117,963883583378350217),(2118,1148550411634647206),(2120,972894630118334617),(2121,9076870068535266394247),(2123,118757524660360),(2124,436895898468065297),(2125,9445881521099398504638),(2126,954875284611965077),(2129,9408979019154983493822),(2130,1843368),(2131,959350843269759108),(2133,108312298430598),(2135,4280113054993776877613),(2136,968361341327933576),(2138,563013732344225877),(2139,135802303979684),(2140,74357424381469331744473255),(2141,1035941177416278183),(2142,572025879938302012),(2145,2393581855892524201312068346888196),(2146,2576175538225075449395465706487852),(2147,572010485164728400),(2148,972894628037730454),(2149,34156176249234388490338350),(2151,4169450606597887303728),(2152,1035941177416278159),(2153,6678284360168126455881),(2155,4685981958660092977200),(2156,3837283095438514528281),(2157,563013732344258651),(2159,15053106176229332729888),(2160,563013732343963701),(2161,27203708975711765798461486),(2163,436895898468458528),(2165,37783433390990833404936269),(2166,887266307572621385),(2168,1819524072808636460),(2171,4538430527368699109414),(2174,436899746759057437),(2175,846763051944411229),(2176,4353900032388126728239),(2177,7969952790685863182469),(2178,7933005268139210096788),(2179,4169432579004164341805),(2180,74357129229057799958372487),(2181,9335115478367811158180),(2182,14647097629632178044934),(2184,508963938873499696),(2186,9408979023552627589310),(2188,1376281),(2189,69826371084375),(2191,563013732343971899),(2197,7010605008561659625614),(2202,68916889154720540321357977),(2207,786473),(2208,1157564208629153856),(2215,572022030170824763),(2216,1157564200911634496),(2219,990898029350322228),(2224,9003096605238333579460),(2226,76776124264632270153318452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2724838 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35844b5835d042d 0x1c5c3e68969208a 0xd3e00886870cb6 0x1941a783110649) (w 0xd4608d8a8c869f 0x1e5418e818d12d1 0x194008867b0006 0xd44654418d869e)) (q (w 0xc47a89750c5e 0xc441a780650022 0x309c1d9418d831a 0x262418ec1ff06ba) (w 0x196c341822d0206 0x42e0858988869f 0x261c116831d0205 0x2a3c4c4431d869e))) (q (q (w 0x1a4c547897c869f 0xc740ff8c21069e 0x240c3418904863b 0x31fc80d850a869f) (w 0x23e21e0c9050767 0x19ec1e086930766 0x1a4c1e3896a8767 0x27644bb8ca106ca)) (q (w 0x440018065031a 0x38820c6cdfd00cb 0x13145bb842f00a6 0xe3c80685450126) (w 0x6321e0c67b153a 0x18bc48144419916 0x14241e08441064a 0x79c0f280110006)))) (q (q (q (w 0x2472192c065031a 0xacc14583c18d1e 0x23d442582ed06a2 0x7940f083250882) (w 0x1940088003031a 0x10f41338d10831b 0x37e46b5842d08f2 0xf1c3ca85450126)) (q (w 0x6344ec801084cf 0x63465080108517 0x239c56c893a864b 0x237456c892e86a3) (w 0x74c0ef83510d26 0x2454349892086a3 0x156c0a482488883 0x2a404682d702be))) (q (q (w 0x69c0d18eef0db2 0x16c408a836319f2 0xc5408583510882 0x18e46578d190262) (w 0x14241458325063a 0x194008867b0006 0x99c1a7410b831a 0x4c633d822d0206)) (q (w 0x40ec1f1868b0771 0x5820a4c1d903c2 0x4541848dc30d26 0xc541d984410b62) (w 0x19ec3ca8149195e 0x79409881d903c2 0x440c680650216 0x30841d941498006))))) (q (q (q (q (w 0x346454d81ff195e 0x42c0f281310292 0x19ec0018065031a 0xb145b740038022) (w 0x1a0c4c340119516 0x1a2c4c240659312 0x13447bb410b9312 0x17042098c4d075e)) (q (w 0x150c319862d091e 0x10f20a4c3e10b46 0x1b640b0cce706da 0x6362d18f79175a) (w 0x1922145cc091339 0x168c3ca87c11032 0xc760018970862b 0x24a2192c4df1681))) (q (q (w 0x259c64a902d018e 0x10c40268426818f 0x6360c688f686a3 0xc721b6ca6b1211) (w 0x7bc32343b3a14a 0x34741f482892096 0x19cc5e5911b1562 0x1e0c3d286e70bbe)) (q (w 0x368c18e41ef8c6a 0x25a44138bb68513 0x7ba1dcc289063a 0x240411587a50936) (w 0x24242a08ce3120a 0xf0c4af41ef8e16 0x23cc1f1c96106ba 0x1b9c6cf854103de)))) (q (q (q (w 0x23dc413870b1212 0x8b41dc8901120a 0xecc18e85a30512 0x1c5c172895483df) (w 0x24ac5ce896a85cb 0x25ec4aa826316ae 0xecc0f7830d05ca 0xc8a08ffd063a)) (q (w 0xb964b4831d0b46 0x25ec4b5885712ed 0x25cc0a5831d0e16 0x209c2d183e28773) (w 0xc3406343e38a82 0x209c2a0870b07c6 0x52c1d983b9063a 0x352063c2e503de))) (q (q (w 0x35638f8cab0d72 0x25ea063c0c712d1 0xa2418e8543062a 0x97460441ef91ea) (w 0xfa486586472096 0x19cc24d8bcb2236 0x1e0c3d289770dce 0x8ac1ba83770c6a)) (q (w 0x170476c80d485cb 0x126c5e5911b07d2 0x25dc37386731562 0x150c11582e50f4a) (w 0x7bc47a89730b46 0xc7406383b30512 0x8b4326838e81ab 0x10f206ac31d01aa)))))) (q (q (q (q (q (w 0x3520f7c4ad0972 0x319a063c0c70622 0x136c86140d580d2 0x4dc207428987c2) (w 0x293420041378b46 0x99a0c6c18d05cb 0x20640b043158d56 0x3de436d86d90b46)) (q (w 0x25a4413814882c3 0xecc063831512d6 0x526184831d11ea 0x302209bc823026d) (w 0x219c15a887d0d82 0x19a4020821b2096 0x1e941f084751742 0xddc1ba86e72236))) (q (q (w 0x264c13388fe8083 0x19ec0988687026e 0x6e00d8b4a8263 0x45440c6836d22c9) (w 0x63609b800301ae 0x86e4b185991311 0x99e4ac859912f9 0x99c4eb824d1a3d)) (q (w 0x8ac0c687f70436 0x168c00181310292 0xc5418e8543026e 0x259a0c6c3b3018e) (w 0x150c3ca836d18ae 0x6e373801a8437 0x298c0ff8fd11d9d 0x10400d424d92b2)))) (q (q (q (w 0x58410d824d12ee 0x35c18a818d072e 0x4c40a4822b0f2a 0xc7409b85a30006) (w 0x27ba00dc3b3018e 0x23cc0cb8041904e 0x52418e85a30036 0xecc00187950262)) (q (w 0x1044aa401b818e 0xc742d1879512d2 0xecc063801b061a 0x6e4ba801b0622) (w 0x193430788191109 0xc7400d8d190006 0x1db43528ff0818f 0x335418241318eee))) (q (q (w 0x89457441498fe6 0x137c1e18149118a 0x1db43b9877b0eee 0x168c3ca8ef51c56) (w 0xf3c73341498a82 0x6366d386771c56 0xecc06385990639 0x130c008421b92d2)) (q (w 0x2ad2008c6a51046 0x10bc65d84ab1f12 0x88c03f8131099e 0x43c091800f07f6) (w 0x632008c0110292 0x31c18e88f50a86 0x46c47a41318766 0x86c18880c70262))))) (q (q (q (q (w 0x1a942d180108263 0x31c1d981310a82 0x195a008c31d0036 0x5846a940c787a2) (w 0x4400d80031a32 0x31e10480c68263 0x354c098881b05c9 0xecc09b801b0006)) (q (w 0x23c2001c31d0022 0x137c0078d050446 0x3bd4715876d09c2 0x46c34f8caf0c72) (w 0x1044b441318a86 0xecc00187950b46 0x2c5a020c011063a 0xc18e80410262))) (q (q (w 0xe00d80110766 0x234a008c1e71ba5 0x20fa00dc1e103ce 0xed46ed40419552) (w 0x14ec29441318d1a 0x22488141378be2 0x5863448d028293 0x63626e85350a51)) (q (w 0x3a10dc7650a51 0x134429942259bd2 0x93622486c68457 0x382c23387590a19) (w 0xb962c28b8884cf 0x89a18ac7611279 0x89e338866f00b2 0x2f94624834d1ba1)))) (q (q (q (w 0xa6c5fd431d98e2 0xe3e40c8d0086db 0x18b21d9c2a704b1 0xc3447d43b98b2e) (w 0xfa61f8852887c7 0xfa2200c3b51ab9 0x29721f4c5ef0a76 0x17bc70e440f86fa)) (q (w 0x1ddc33c44418a76 0x10f2285c7b10a52 0x3eb4055451188f2 0x318c6b28cc1097e) (w 0x2b2c0b4836118b2 0xb5c04683ad0756 0x313c21e44bf904e 0x409c0ab84090ab7))) (q (q (w 0x14f4326831b18f2 0xdb412b82530b32 0xb041d582a31596 0x10f20abd0a5104e) (w 0x55c26590610b2e 0x209c852853d097e 0xc6e3af8a1282af 0x25ac4b68b250829)) (q (w 0x19c433d869f082b 0xeac151836d0ee2 0x15ce24788270582 0x1e4c338867b0829) (w 0xf6c2b987eb0ec6 0x17418d852f1c6e 0x4a409d909709ca 0x41842478f4d08a2))))))) (q (q (q (q (q (q (w 0x14f42cc81570b4e 0xeac1518acb06da 0x55e85288270582 0x55c0b18e651585) (w 0x3eb47f241578a7a 0x209c160836d02ae 0xee20abd0a50a7a 0x316479444158bd2)) (q (w 0x55c21e88270a7a 0x55e29e8827082a 0x1fb451e87931649 0x23644bb8b9b0d6a) (w 0x86a2b9c96d12d6 0x12fc2b9421b8ebe 0xaa458f85a30ada 0x55c5f490a5075a))) (q (q (w 0x3b419388270a7a 0xeb41d38fe514ae 0x5048528c59001e 0x18c423c852b0276) (w 0x14f40ab85ef104e 0xb041b68240897f 0x12fc0438fe5005e 0x14ac0a0813b001e)) (q (w 0x55c2f7863108f2 0xbe413853d214a 0x110429e841516cd 0x4da017c827005e) (w 0x1da467441378f5e 0x1f643a387dc82af 0x173c376880286db 0xc962ce8324897f)))) (q (q (q (w 0x3e4a2b9c6851cc1 0x260a2c4c70707fa 0x44522c8c97d11ae 0x20b22c9c7af0be2) (w 0x16663a787f30f82 0x23c0448ad511a9 0x237409c89da811f 0x58c732808f125e)) (q (w 0xd8450a408f82d2 0x6c402c908c86c3 0x16f60ef8dc68b63 0x176e1048c4b16bd) (w 0x10d2307c6b506d9 0x484750462f8ae2 0x1dec294463f8f3a 0x35c4b646478ede))) (q (q (w 0x1ee441a464992de 0x19362c28d330fae 0x313233ccbc5074d 0x267a2eac4d90baa) (w 0x10f2342c0d70006 0x892344c6010bf6 0x1ec451a853f1e26 0x226443846c187ee)) (q (w 0x1b346af46c787d6 0x1c2e29e86308dd7 0x5a3a7cd0507a9 0x1c740db4017888e) (w 0x28742f1471d8d6e 0x13fc2b6836c8bc7 0x20ca320c3af0c82 0x205c61447578f0a))))) (q (q (q (q (w 0x11ac53847b98f82 0x12142458fe08f7f 0x4432245c1cb0f5e 0x11e420447cf81ea) (w 0x1f8e2d08be08fb3 0x186a419d00b09e1 0x17c438545d18ba2 0x1af44f3470b9042)) (q (w 0x51c299483f8762 0x199470386629097 0x215e2b88de290a3 0x13fa42ec7811665) (w 0x113406948818b4a 0x20ca226c3d308b2 0x18b207bc78101ee 0x1ad44a948858b2a))) (q (q (w 0x162c8058306911f 0x20ce3c288329183 0x20fa31fc5a50c7d 0x3e441e483f8b0e) (w 0xa7c38a40f181e2 0x2d9207cc6750cde 0x235e2be88c58f6e 0x2396450889910a1)) (q (w 0x23c61d38c310759 0x13f2479c53509f9 0x362c282490f8f3a 0x29c2494c79d0ada) (w 0x15e419c834902b2 0x84462a493d8b1a 0x127c2e1861a92af 0x22062a1888092b3)))) (q (q (q (w 0x3c1a4aec5ef1e0d 0x2c247c949618bd2 0x1a8c3b887c70f92 0x258e40e8ed70dfa) (w 0x144e3a687550a25 0x259e88886ed129d 0x21d441a83490fa9 0x1d543a38b1493b7)) (q (w 0x27be08c850293cf 0x254c837893d1199 0x39ea466c6b70f6e 0x162c6ec411b8236) (w 0x1e2c5b582f6927b 0x284e2be89d293e7 0x1f7c1804a1b81ae 0x13ba3efc7970eea))) (q (q (w 0xa2250ec78f145a 0xa2603480630f56 0x1882516c5851249 0x296e24b8a4d8b02) (w 0x29ae069847f0195 0x18c42ca85a10a21 0x12046824a8b8c5a 0x13746f9852f0abe)) (q (w 0x167421e44818f62 0xff45de45af8b5e 0x1e746f54a8d8f62 0x277e2d089de951f) (w 0x2a3a0c2c5630309 0x1afc1b64a8f89c2 0x37444154aa98692 0x2ad62c28ecc955f)))))) (q (q (q (q (q (w 0x27ba56cc5e91ed9 0x167428049ef8792 0x220608a888095b7 0x221c21884b715cd) (w 0x43c28048878796 0x3d4a573c79d09c2 0x9c65a4aeb86ba 0x220473281690a02)) (q (w 0x20746ad4b098b4a 0x2cce6e48872962b 0x16ea36bc6d713c5 0x14024f1c4370876) (w 0x13a42b6858512b6 0x2d061e68f0492b7 0xe525a5c5950879 0xa8c12c4b63863e))) (q (q (w 0x372c3de847696cb 0x2d9e44b889910fa 0x23966838d5711c9 0x3a25ac4b50879) (w 0x2dae6f981450286 0x38ea5b7c0090249 0x18cc2f48b778962 0x9ec5b246338c5a)) (q (w 0x9ee18f87450e86 0x18cc5f489df1695 0x97475546338a6a 0x9763c186bb1812) (w 0x386a35dc9e718f9 0x19ac30e49e78afa 0xb2462c866096cb 0x14b42b2877c8cc3)))) (q (q (q (w 0x1df2070c0dd01c2 0x140c2b0848101ca 0x1e6426e80e10a02 0x38600586390f62) (w 0x1022072c1d50c3d 0x14a2240ce131eaa 0x101a2b0c4dd0a72 0x3b5a0d8c1b10b62)) (q (w 0x75c3104565903e 0x11e44fa87f48b63 0x127c87e49f588fa 0x17f4301843c96f3) (w 0x198641286608bfb 0x2e263d78ab715c9 0x2b8a5c8c13f02cd 0x3a42571c81b0f5e))) (q (q (w 0x206c5c44ba18ba6 0x3962e980e49713 0x18e434e829f0ce9 0x1c3c38a87b107ee) (w 0xe3e2f8838e8e1f 0x10f2472ccff11c9 0x1ebc6a24ba58176 0x2ec616e83a8975b)) (q (w 0x1c0638086011759 0x12443fe846d0825 0xf41f747fd8b9e 0x186a5d6c4130836) (w 0x253a5dbc5cf0922 0x301c18b87d30202 0x332a080c7b7181e 0x1c5426747fd8ffa))))) (q (q (q (q (w 0x2f863d78804977b 0x31725fdc4031dc1 0x171c5384c058232 0x306e16e80d29833) (w 0x4020bcc17919dd 0x1e0430e81e503ba 0x29c419f837e9877 0x200451b828d229e)) (q (w 0xdfe44e888d0f6e 0x2e82446c5851875 0x345b74c498ada 0x13f4855856a96df) (w 0x313e7f38154989b 0x37b262ac7812179 0x205c6fa4c578f8e 0x3eac1518ae098bb))) (q (q (w 0x3842631c7c1101e 0x205c6314c678922 0xa840624c798f2a 0x146c29088148543) (w 0xb422c83d28a37 0x1adc4218b4687a7 0x11941334521876a 0xc7c136829484cf)) (q (w 0x210e2728146852b 0x31f667083852255 0x2f0a42bc78910ad 0x143e287850d0eb2) (w 0x39fa273c4e715a1 0x2d7c0074ad18f36 0x2f0c104800e9787 0x2c062718b009787)))) (q (q (q (w 0x195a07bc58b01ed 0xadc6304c8b87a6 0x31861da8afa856f 0x324626a85751cd9) (w 0x52219dc33b1af5 0x12e421841498a8a 0x3a264dc3c3192b 0x209c57640e9862e)) (q (w 0x40143754aed86ba 0x2ce2657c6cd22c2 0x3b5446786710442 0x1e6c0ff86f70e5e) (w 0x7ca65ac6a30c72 0xc0265dc7710f92 0xbf43cd82091656 0x30cc37c8a169657))) (q (q (w 0x1e6475a46f98f46 0x187c2b890409867 0x2d1a65ed03d0c3a 0x218c41880f109ae) (w 0x3c6031806910be 0x5c4a984451fb5 0x3a2c1468a3690c7 0x29de3ce8a76998b)) (q (w 0x41aa0bcc2eb02f1 0x20a41324cd584aa 0x31e3cd80c684cb 0x29022edc1230bb5) (w 0x1e348704a418a82 0x258627189608f1b 0x27d2191c7610645 0x150c54249f58c02)))))))) (q (q (q (q (q (q (q (w 0x33663c590b4950b 0x344a10bc825042d 0x1eac24d45ab8b56 0x33763ce8dba8937) (w 0x100266fc68f1c69 0x181c24544018f1e 0x9ee14a827a8917 0x20da14ac6a70e75)) (q (w 0x20a418e473b904a 0x99e3d58266863b 0x31aa41bc3b51439 0x22c4434a1d84a6) (w 0x233634588cc910f 0x1c72144c0710511 0x151c217471b8e36 0x2e3c4bd471d8126))) (q (q (w 0x25e42fa85f71256 0x1bdc46745f781ae 0x25dc6df86390c6e 0x1a1c349872f12ea) (w 0x32a44b5879b03fe 0x32a2635c67b12aa 0x91c671c95503fe 0x1014203908b0446)) (q (w 0x2952202c67b18d6 0x25ec2f5843d045e 0x3194488858b140a 0x151c4bc89550042) (w 0x1e9428484050126 0x134c3c280d709d2 0xc2400090a50cf6 0x2c5c2fb85c1072e)))) (q (q (q (w 0x1bfc3b588ce845f 0x25dc31c8cb50dee 0x1e6c343869312ea 0x2554654896b19c6) (w 0xe5c184867b09d2 0x122407e800e880b 0x8a42a589d881fb 0x91c125829301fa)) (q (w 0x19ec63f879b03fe 0x411207ed0a50126 0x25ec07e8ca112c6 0x255401089111846) (w 0x1014117830912f2 0x2c5c00080d7214a 0x162c4478c8c8043 0xb6434788ed11f2))) (q (q (w 0x2a6c480812d1052 0x3f606b89070002 0x1a1c4148b5d11f1 0x2cb414f8903069e) (w 0x3fb452b8359166e 0x4b40258c3c825b 0x7fc52b82430496 0x23dc07e8fed0f36)) (q (w 0x8485280010cf6 0x4b63cd8c3c81fb 0x1a1c4148b5d12d5 0x2cb414f897513b2) (w 0x12c0968359166e 0x3fb452b82430496 0xd0c85281ff0cf6 0x2d5c714412d8002))))) (q (q (q (q (w 0x1e9465082631256 0x3f409690a50002 0x25ea07ec0fd0686 0x8407e896919ee) (w 0x25a207ecd19214a 0x99465040218042 0x182096cca9214a 0x25d2030c1fb0316)) (q (w 0x28740c5c96b0d0e 0x12c425e806104b2 0xeac1d6827b063e 0x429433d882905b2) (w 0x2ef2030c1e9025a 0x1c744ec82570956 0x1445eb805710de 0xef484b8129001e))) (q (q (w 0x151c5c28f7f110e 0x4b403082650126 0x142485280fd0042 0x433d80d709d2) (w 0x19c414982268043 0x1f1c65b40518e7e 0x197451b4061903a 0x4a66208b1481fb)) (q (w 0x1dc458782930ce1 0x12c4246412d8f5a 0x24bc349893a844f 0x276c2c78952845f) (w 0x10d43db8781106a 0x439a12bc87b115a 0x844c04263892e 0x11a445a426592fe)))) (q (q (q (w 0x186c5ea828d0e32 0x2372149cc0f129e 0xe1c51d434f83be 0xf2c32a4405903e) (w 0x50400744078d3a 0x18e434e8a328913 0x45c17e44ab8f62 0x1b346398c288a97)) (q (w 0x6922fbc793104a 0xe2450a8bc5013e 0x1ebc2f88f06834b 0x35c00189a28cbb) (w 0x123415187108e33 0x1c460a283ff0396 0x253a38cc719135d 0x253a235c46b08da))) (q (q (w 0x36a2233c46908ce 0x17fc52344698b96 0x17b62f6888488db 0x18c22ffc9f50c61) (w 0x3dba38ec62d089e 0x165474f476b957a 0x295c121486f89be 0x221635481ff1fda)) (q (w 0x221e602877b17b5 0x3b3a447c81f1ab5 0x221a456c4df0b2a 0x1d846ea48878f3a) (w 0x233e3b28fd0916b 0x13c426a84d70bc9 0x14fc7b84903947a 0x13944ff49638282)))))) (q (q (q (q (q (w 0x35724edc53d0276 0x332a4ffc7830cfe 0xed451e8b470896 0x15d42c384a8940b) (w 0x15d63538b228953 0x170c21a8ce51499 0x5a250ed0df0b92 0x42bc62a4a33822a)) (q (w 0x62408046c58d8a 0x15c4661861d180e 0x172c66241018b96 0x28ee0e986208313) (w 0x1c8a2d8c4a50b61 0x2be2097c61b025e 0xf3c27f4a4d875e 0x2a6e0ec8dc4879f))) (q (q (w 0x16d621b843b0b69 0xb9255ec7891b55 0x124430f42e58682 0x1c4c58788149647) (w 0x254c07487d696bb 0x1fc2074c7b70f02 0x1d6432247f18f32 0x2f6e2c28ebc977b)) (q (w 0x1d9c3f94c05893e 0xa0c14386689847 0x186c22287d2987b 0x13145cc4c418b02) (w 0x8043584b9985ba 0x30e2635c64f0cae 0x177c61c4c7f8b82 0x12542e4861a991b)))) (q (q (q (w 0x2d1c1ed822a996b 0xa4007422b967e 0x4fc1c6848a8053 0x2d1e02582288917) (w 0x1f563ea825f0e41 0x434262bc43b18ad 0x310c59b4cb7890a 0x132423d8a449887)) (q (w 0x1d406880cb08a6 0x114c0554cc38166 0x94c1638cc101a2 0x19845e78dd088a7) (w 0xeb416c835d0f2e 0x2782671c35d104a 0x17d45f34ce59266 0x2f765ee895499cf))) (q (q (w 0x2552674c5eb1449 0x1a840944cf3966e 0x3fb44aa41298986 0x2c9e2238b2699eb) (w 0x285459b820505f9 0x257421e43898712 0x100c39a495d92c2 0x18e434d8ad092c3)) (q (w 0x1eb43e3880e966f 0x309c27c82fc99ef 0x15fc4d344f98f3a 0x2ab64118aac99f3) (w 0x2eea681c2eb1819 0x105c23b4bbb893e 0x3bd44a090a6882f 0x16841e7447789ba))))) (q (q (q (q (w 0x34460a08bfa9a0f 0x393a5f6cbed12a9 0x17ec62b4d1380fa 0xa6e14d82289a33) (w 0x1f1c2fd817714f1 0x29662d08a5882ef 0x389472e8963001d 0x109e1fa84269a3f)) (q (w 0x7f47fa85f915a9 0x14fc68f4ad585fa 0x1e7475f8b8c9a3f 0x41c09d91049a53) (w 0x288c66b82fc9a8b 0x1b8a17ec35d1a76 0xd1c62a435d88b6 0x1e943d189ae99af))) (q (q (w 0x1b5e16a86d69aa3 0x354e4da80211351 0x356e48c8021122d 0x267252cc54114b1) (w 0xd1c4194d5f9cbe 0x359e2e989e09acb 0x310414981ab1921 0x174c607914f0c3a)) (q (w 0x1e144a982690f6e 0x29c20d5c57d0f42 0x37044aa4c918f1a 0x36606c89fc9ad7) (w 0x27f61bd837d14e1 0x4044a98c410525 0x1e0460383490672 0x152a080c5850f6e)))) (q (q (q (w 0x22fc60342038406 0x161448b4293981e 0x44cf48bf8afa 0x3646766893e9aff) (w 0x26aa6cdc023001d 0x160486246858d0a 0x17ae2f58cf69357 0x2fee007814517f5)) (q (w 0x2b3e35b8789159d 0x1daa6cfc185033d 0x3efc488476b8986 0x10e021821c9b47) (w 0x87606b8eb712f1 0x369e174810f0609 0x18923eec5850fb9 0xf3a312c6b70f12))) (q (q (w 0x10ba1e7c43d0b5e 0x34e621684cf1a72 0x324227cc1ff09f1 0x1a347404c9194fa) (w 0x36e609d852c9b57 0x25526ddc4891be5 0x4ec6f94d299a52 0x334c4aa4dbb9b76)) (q (w 0x2b6e26f8ada9b7f 0x1adc6bd8641159d 0x27765d389dc8c83 0x1adc6938bd106d9) (w 0xcbc59a4bd18afa 0x37a2669c57d19a6 0x15469c4d279f4a 0x9bc0554d398092))))))) (q (q (q (q (q (q (w 0x3052055c0d1019a 0x38c42908af9065e 0x33634683b50f1e 0x9be383860115c1) (w 0x10f2346c7b311cd 0x2d622cfc59f0b66 0x384c21e45b394a2 0x224e43d88928f67)) (q (w 0xe3e2f885ff071d 0x2c1433e87891ab9 0x17fe4bb897512e6 0x41b207ec7a701f9) (w 0x1ebc62b4af984e2 0x1e546268500982b 0x25526aec7c30b36 0x341427e4dc186b6))) (q (q (w 0x1adc35e81b69b87 0x8141ac82fe836f 0xb9c1c28c0c9b9f 0x42444aa435b86b6) (w 0x1fd42418ae0870b 0x58a3fac7af0c02 0x24a44aa4ae1827e 0x15f40d58c069253)) (q (w 0x1a863508f4e8357 0x36761d58d9d074d 0x349a6e9c1430a55 0x32bc39d4dd58c12) (w 0x18fe31f89548e77 0x2ab2090c12112a9 0x3cfc4064aad897a 0x17245914de38e06)))) (q (q (q (w 0x44e08989549bd3 0x120621d85fb0901 0x31ca174c2e912a9 0x4646834c738ec2) (w 0x34dc3914d078a86 0x15548344deb8dde 0x23344a9906f1ac6 0x268465686b7181e)) (q (w 0x1edc4d281eb040a 0x6f40d24cad8f02 0x69650a82d316d2 0x106a0dec69f0e81) (w 0x27d23a0cb270932 0x36124fac70b1042 0x7dc4aa4b698282 0xbfe17f895483ef))) (q (q (w 0x2552181c30312a9 0xd344aa43018602 0xd661ac8954869b 0x492182c30512a9) (w 0x4744aa412585da 0x41e0838954823b 0x2552087c10f12a9 0x48c4aa4117822e)) (q (w 0x1e5e3cb89548247 0x25523cec79d12a9 0x7f44aa479b8f36 0xdc6176837083fb) (w 0x2552173c2e712a9 0xd544aa435386a6 0x7fe0ff895486ab 0x2552102c20512a9))))) (q (q (q (q (w 0xbb410742098412 0xbee17d8954841f 0x25521b4c36912a9 0x2b044aa4ac7958e) (w 0x2ce659c89549583 0x2552638cc7112a9 0x2a7c4aa4c139826 0x2e0e5c18954953f)) (q (w 0x2552448c89112a9 0x5744aa4ae995d2 0x2e8e5d1895482bb 0x2552613cc2712a9) (w 0xbb462d4c4b9896 0x33c6678895498b7 0x25525e7cbcf12a9 0x204c4aa4c35986a))) (q (q (w 0x358e76f89549027 0x2552521ca4312a9 0x34ac4aa4d8d9b1a 0x19de33b89549a57) (w 0x2552623cc4712a9 0x288c4aa4a0f941e 0x37b66fd89549447 0x2552395c72b12a9)) (q (w 0x2eac4aa4bfd97fa 0x331e66389549757 0x25526f8ce2512a9 0x3ce44aa4d2f9a5e) (w 0x37de76089549beb 0x25526fdced512a9 0x3acc4aa4dfd9d7e 0x2a0654089549c07)))) (q (q (q (w 0x255253fca7f12a9 0x3b0c4aa4e079e76 0x386e7e789549c17 0x2552501ca0312a9) (w 0x3d9c4aa4e1d9ef6 0x210642089549c3f 0x25526f0cde112a9 0x10744aa4a87950e)) (q (w 0x38868098954883b 0x255217cc2f912a9 0x392c4aa4e239cba 0x37666ec89549c4b) (w 0x2552714cf6112a9 0xbb48134d8b9b16 0x38c67f489549c57 0x255271ad08512a9))) (q (q (w 0x434c4aa4e37a16e 0x2d4e5a989549c73 0x2552721d13512a9 0x25944aa41918322) (w 0x1046208895492cb 0x25521dec3bd12a9 0xd944aa4e339c66 0x2e1e5c3895486cb)) (q (w 0x255210cc21912a9 0x389c4aa4927924e 0x5360a689549c4f 0x2552505ca0b12a9) (w 0x18dc4aa41af835e 0x1cbe39789548c6f 0x2552221c44312a9 0xacc4aa4a7594ea)))))) (q (q (q (q (q (w 0x16fe2df89548567 0x25525d9cbb312a9 0x28444aa4bf197e2 0x46e08d89549423) (w 0x255214ac29512a9 0x33744aa4a6594ca 0x31e063895499bb 0x25522edc5db12a9)) (q (w 0xbb46b6431d863a 0x2b9e57389549adb 0x2552487c90f12a9 0x1f7c4aa4aeb95d6) (w 0x2a3e54789548fbf 0x255253bca7712a9 0x2bb44aa43238646 0x2f0e5e1895495db))) (q (q (w 0x2552568cad112a9 0xbb45b74e059c0a 0x2cae595895485db 0x2552456c8ad12a9) (w 0x233c4aa48b5916a 0x152e2a58954919f 0x2552443c88712a9 0x2b544aa493d927a)) (q (w 0x2dbe68f895495ab 0x2552671cce312a9 0xe244aa4c439886 0x347e6d389548713) (w 0x2552101c20312a9 0x35144aa44f989f2 0x2cde59b89549a8b 0x2552442c88512a9)))) (q (q (q (w 0x36ac4aa42fd85fa 0x300660089549b4f 0x25525e8cbd112a9 0x3344aa4cd399a6) (w 0x342e6858954819b 0x25526d5cdcf12a9 0x32b44aa435b86b6 0x6f60de8954995b)) (q (w 0xa824aac53d0901 0x15d421741bf837e 0xa86261882914be 0x101a2bace2b1cc9) (w 0x2e044f544078c72 0x27a43c2868b0082 0x1bbc37688010ea6 0x1b9c42840419006))) (q (q (w 0x56464848518c6a 0x1edc35b906f19b2 0x27a62c58d6482b3 0x27ae2f085d913f9) (w 0x5663458e0902b1 0x119e233846b0831 0x27f63f686b50801 0x436c18b8d3721c5)) (q (w 0x293c62a906f0e42 0x1e043d090eb146e 0xb9c3be47218f6e 0x15b474e4a5f8f92) (w 0x2b3a5c0ccc71ed6 0x2e0635b8b81065e 0x229453883bb0c49 0x36d21ddc6b719b2))))) (q (q (q (q (w 0xd4c1824c918a76 0x158c0c0435385ce 0x3e943048c148ac7 0x30562f886311d62) (w 0x14d426e87991b85 0x2c262a18b089acb 0x20523a6c74d21ed 0x1c1c352850b184a)) (q (w 0x1ddc3b9852b1da6 0x142e1fb87b10a52 0x309626e85371a1d 0x14ec8418bbf1f49) (w 0x10f43048974977f 0x398c2144db59db6 0x36141fb8bbf01ba 0x2964520875f12ea))) (q (q (w 0x14ec6da84b70786 0x37bc7464bbf89ba 0x25ea6dac3f91b0b 0x196c11687a3082e) (w 0x370e84090a6882f 0x36d46e18213121d 0xf0c26e8a410ebe 0x12de52c853b096e)) (q (w 0x35b42988c4d0879 0x14ec3af87691d72 0x25ca520c4b709ba 0x31365a786e5142e) (w 0x35b679682131b15 0x17046dac4c30c55 0x225c4284dc38a76 0x17644ff86b910fa)))) (q (q (q (w 0x17fc4bc46b98bc2 0x25dc35c892a8bff 0x1e7c116897b12e6 0x370c007865d12ba) (w 0x37844878ae7075e 0x137429d840d0a12 0x12dc5df865b1a42 0x3740a346b99ada)) (q (w 0x1ae41768a4116fe 0x14ba176c5c11ada 0x25740a38ad91bbe 0x14c42ad452f8a76) (w 0x36d22adc3f90a76 0x196c2ff46b98a76 0x3c243f983af0bff 0x5f60be82550642))) (q (q (w 0x5f42b58edb0879 0x3c2ad85270d72 0x1d7c3b48eb909fa 0x348426e853b0a5e) (w 0x3db20bec4b7177e 0x14c421e85e91482 0x14ec0068ae701ba 0x3ae40074321896e)) (q (w 0x3cb426e853b0ebe 0x362a293c32102fa 0x105c4bb452f9e5a 0x6e43d1822d189a) (w 0x18ac3b0856b0986 0x14bc0928eb9087a 0xfa45bf818d07b6 0xc840be85f30a4e))))))))) (q (q (q (q (q (q (q (q (w 0x348426e853b05da 0x49625b8bbf0cb6 0x42400781410ab5 0x18fa0bec4b72102) (w 0x4960be81250426 0x1d7c4ae88c309fd 0x12dc26e81250a02 0x38c2b5417d8a76)) (q (w 0x5f421e85e91eda 0x14043af876107d2 0x137429d84b7024a 0xebc4638d1e824b) (w 0x41144bc87b7163a 0x84c658897b12e6 0x2a3461285a30ada 0x86c2818fd70276))) (q (q (w 0x37429d8ddf0bde 0x16842ca843d0a62 0x2a344ba84dd024a 0x16842ca843d0a76) (w 0x27220bec4dd024a 0x272c4e689c1118a 0x10a47d78d9a8373 0x13741e38eeb05db)) (q (w 0xbb627d82ec8643 0x140c1d783210bfd 0xbb40dc84dd0436 0x30942f78a8d0642) (w 0x14ec21e8fa51bbe 0x16542d1856d09ba 0x6e60be81250b42 0x137429d8a8d12e9)))) (q (q (q (w 0xdf436381608643 0x1edc52787db06f6 0x24ac4bc89430c6a 0x10344bd89731222) (w 0x51c01b8049190e 0x16942d1856d0a12 0x3094231817d024a 0xfc429881b91eb6)) (q (w 0x3a0b0c3210a76 0x86c26e82ed141a 0x584796821b87e2 0x130c0be81250a76) (w 0x86a0b0c5ef0372 0x5843728227009e 0x14c4261817d024a 0x6e41f8853b0bde))) (q (q (w 0x584785821a82c3 0x5f4092853b0bde 0x168421e81b90986 0x202a092c1250b2a) (w 0x5863d787c70bf6 0x11543ba909d0609 0x29a461482170bee 0x5f63cd8c75104a)) (q (w 0x14240dcc0030c91 0x2c7c80b874e8437 0x250462c8827082a 0x14d476381250b46) (w 0x25c44b6896f12d2 0x86c4bc422792f2 0x25e2113c2270437 0x42944b842ed81ae))))) (q (q (q (q (w 0x2f8c1dc843c8643 0x3d421dcc53b0882 0x23641dc896b03d2 0xea416c82d712ee) (w 0x209c49585f318b2 0x13a419089710c92 0xa344b4822712f2 0xa041bb837d050a)) (q (w 0x1c3c49c422786e6 0x1d7c3b78302850b 0xdde3d0840e8643 0x9541af8d9f034d) (w 0x1c2c2278a248753 0x35f441b43b98be2 0x38621f8c3b50f12 0x103e1948533027e))) (q (q (w 0x2a220bc8251b39 0x7fc32944418056 0xb1c1d144558d56 0x36741b08be4858f) (w 0x13846db4361904a 0x149e0f589f2896f 0x14be1b481130601 0x10ca298c2e70e69)) (q (w 0x1fa4370443385d2 0x15ae17483008ab7 0x81c32b827d0069 0x81e6fc8c36806b) (w 0x824063855b0609 0x3c3598035040e 0x1e6421b83f51906 0x1a9c21487770ef6)))) (q (q (q (w 0x3d0c4f685450862 0x1ac0b24035878e 0x137401a840b00ae 0xf1c21484310d3a) (w 0xd67a189ed0a8a 0x31e488834712f1 0xd66fc8c370069 0x1442103c44f0b75)) (q (w 0x1aac518842d08a2 0x1ddc2a283c70f32 0xd47a189ed09be 0x28a21facc3704fb) (w 0x26e44dd89bf056e 0x31b44c642b79292 0x104415b8621218e 0x15b42478003040e))) (q (q (w 0x104441742b792de 0x202c4b78003040e 0x11ec216869d056e 0x12b423e84af08f2) (w 0xfd46fa844f087a 0x27b401a8fa504fa 0x1dcc3bd84df09ba 0x15147a183c70eda)) (q (w 0x9f62529034806b 0x1aac216805702cd 0x3c03e8a9f186e 0x1e642a289ef1e86) (w 0x188201ac3c7006a 0xd410942b79b62 0x10f4256842687eb 0x102c508800e8817)))))) (q (q (q (q (q (w 0x2b4c7758adb0eee 0x2a3c35387990242 0x3a213c3c707ea 0x14461e383f5151e) (w 0x102e20584b906a1 0x12e65088777141d 0x12e41e3840b0a21 0x23fa205c6a707ea)) (q (w 0x123c15bd119056e 0x15b44378427006a 0x12e40078351098a 0xfd44878a8f0d4e) (w 0x144620584df078e 0x9222adcb5712dd 0x16428884550e66 0x12e40078351009a))) (q (q (w 0xf1c35383f5151e 0x10b403f82b688ab 0x21bc213803508aa 0x123c26f890f0ada) (w 0x102c0078351098a 0x1a9c1fa8a8f0972 0xba43be42b7878e 0x102e307865287eb)) (q (w 0x3a213c7810fa5 0x22140878cf3043e 0xd0c2ed8b8709f2 0xadc35383c72232) (w 0xd4109803511ea 0x1f9c3828ae8856f 0x3784087800e88ab 0x2e7c28644b99fae)))) (q (q (q (w 0xf9e2e486e907ce 0x1902080c5cb0201 0xf41b544df865e 0x13e62e98d1c807b) (w 0x412a1f5cb6707d5 0x127c6764045808a 0x1446249871e8a1b 0x16ee03a814102bd)) (q (w 0x1e9c6f58cab0e99 0xa0c3a645f78dce 0xc122ffc7a71a6e 0x1f3c481460f8412) (w 0x2ca4182462b8f22 0x1e9c37388e48d67 0xd6e3e2835a8d73 0x1ed43a98e3f0fe5))) (q (q (w 0x106c2328cde8d8f 0x240c231843c88cb 0x165e2b685a70b2e 0xe922d3c5a71529) (w 0x31d418047059432 0x1cd617487338f2e 0x12323a6c1fd1ed5 0x405c5ec448d8dca)) (q (w 0x1e542d1895f0fde 0x192c201863a8b47 0x16dc2718b010a66 0x2e323a7c5b908b6) (w 0x319c60c475f8046 0x1a042004769997a 0x104c009803c8803 0x2c3c09740138836))))) (q (q (q (q (w 0x32ec1758f84807b 0x25b20f9c38703e6 0x33e4491476d9bae 0x1e344394791917e) (w 0x1f3e5aa896c8f3f 0x1f6e4d480d71369 0x25bc4b681e90001 0x19c442d86748fcf)) (q (w 0x20ec3aa842690a3 0x216e010896e9077 0x22164b8886f92da 0xe4a09bc3f7026d) (w 0x14f47f243938e12 0x10dc21d85b6912f 0x2b141fc8e8c9187 0x29946238a0f001e))) (q (q (w 0x137429c8e31006a 0x1e7462f8db6918b 0x231426e853900d6 0x158c70348c592de) (w 0x37f40078dc1069a 0x2b845c18a870f3a 0x39922b1c06b0a72 0x2312463c53900d6)) (q (w 0x2e0c463856307a2 0x1cac17e48c592de 0x92c4a148e58f2e 0x25c444b90a49283) (w 0x3a44bc96f022e 0x257629e89499c46 0x3daa4afc8251869 0x25744b849b59b82)))) (q (q (q (w 0x315a44bc96f112e 0x25763d78be119ee 0x31d4511845b1a75 0x1de4180445b8f2e) (w 0x7fc4a149ed8ec6 0x2444460896c93e7 0xeb24ffc32f01da 0x25ea506c8290592)) (q (w 0x20a41d38373181e 0x3ebc2e085f113fe 0x39940a081670226 0x27fe017853d12f2) (w 0x25ec15d89671205 0x1e044b5897711b2 0x2534488896d0b16 0x1ec2f8894313fe))) (q (q (w 0x3ebc076811300ea 0x258c4bc8e6502ce 0x5044b8802f0a7a 0x25bc4628897006e) (w 0x23ac81b89248577 0x139466d4897933a 0x3c30d83db0276 0x26d234bc49f0d2e)) (q (w 0xba418148c58226 0x1a644b54963820e 0xcbc3cd830092cf 0x25ec71c8c0712e6) (w 0x25b45ee810705d2 0x1f342b1800f0eda 0x40dc48849ff92d6 0x9404088c511b2))))))) (q (q (q (q (q (q (w 0x25ec3d78696941f 0x25cc595832f180e 0x25b408389770262 0x158c00789ff0eda) (w 0x1743e6896b141e 0x37644b945639286 0x1dec66d469792d6 0x44c208861b1416)) (q (w 0x27fe25090371222 0x27fc81b8dc11221 0x1db44b688d90d2e 0x231c03a804d12d6) (w 0x158e3e685630282 0x1f4044853f1291 0x1f615d896f0ac6 0x3c1fc8b510a55))) (q (q (w 0x14fc0b28117020e 0x80e1ac82028113 0x5042b1cdf1001d 0x16140e980890276) (w 0x2e4456389111256 0xaec4b7807d0a7e 0x1a5e3d189748113 0x265c01b84911205)) (q (w 0x3a4a4c00f1346 0xa424ffc903006e 0x11c4126824f055a 0x222c43981d308e6) (w 0x109c310861b117a 0x12444188007107a 0xedc3aa84d7176e 0x28f42788ea91206)))) (q (q (q (w 0x20cc1a483390f02 0x3b41cb80371222 0xaec089806b117e 0x1e4b38a0312d6) (w 0x2cc661839f0395 0x1ac003896c849b 0x25b2003c0891286 0xc8c097424f9ec6)) (q (w 0x69c4e18185093e 0xac10482a9033e 0x2f746e088c50746 0x2c1a148c203070e) (w 0x247449b89c303a6 0xc8e5a2868c855b 0x11c64b5849f12ed 0x74c09882911221))) (q (q (w 0x25ac4958977001e 0x57c09f813b0282 0x15f45ee84710c42 0x250c4b3824f0f5e) (w 0x11ce0d5892a8523 0x6ac4ce468d92f6 0x42c43464831925e 0x224003824f0522)) (q (w 0x1e15d896f00fa 0x36fc037857f11a5 0x3f2c49b406f876a 0x245203ec9c7123a) (w 0x1f4037892f1abe 0x25e463a89430cd6 0x2372044c2bb000e 0x238a127c9152132))))) (q (q (q (q (w 0x93c037891d2132 0x250c04483610646 0xaec003897918ea 0x304c884809680df) (w 0x61409f90b10c06 0x1dec63b859f033e 0x14bc22185bf1c86 0x2fc403781131766)) (q (w 0x25e463a879712de 0x1b64054406f800e 0x186c2b687f3034e 0x57c02685330b82) (w 0x814191800f0282 0x257c3ef877b0412 0x14bc22185bf186a 0x31d43cb81131766))) (q (q (w 0x17043e7861a8113 0x5040af804d0a66 0x1dec1748209001e 0x31d43998f6b1416) (w 0x25e191808909d2 0x240c0ef8bb711d5 0x93c488857f0c42 0x3c01b83230f0a)) (q (w 0x2240768117020e 0x25bc003897900de 0x25e403780970576 0x338c4b782bb000e) (w 0x2742037c00712f2 0x226490893b16fa 0x1c9424f828b1291 0x1ad43a787b10112)))) (q (q (q (w 0x3c17f87ed0282 0x45c08382e7064e 0x41241548ce101da 0xeb461a856d1186) (w 0x18445448bfd1746 0x338c2748c750f2e 0x2df448a40978f0a 0x2df449d4185925e)) (q (w 0x77e0c2849f1242 0x77e0ef8b6d1ad1 0x2754127c5d31255 0xe5c0ef86210c36) (w 0x25e4037809719c6 0xa2e4b782bb000e 0x152a148c1070e69 0x113c42643278412))) (q (q (w 0x4fc059824d033a 0x13a4308856d0516 0xc9c00785bb00ea 0x25c671829118ea) (w 0xaec003897900de 0x192c3f9419d92de 0xb9c195832905fe 0x33840e185170a3a)) (q (w 0x330c059824d073e 0x50403a81670f2e 0xa4463a8327001e 0x1f3c14540b399c6) (w 0x184404b819d0166 0x1c4bc82bb09d2 0x114a04bc06f12de 0x1d46618395016a)))))) (q (q (q (q (q (w 0x330412c40758012 0x80c2a5802b0167 0xe8c03a800f1826 0x184404b8bf119c2) (w 0x338c1488c750576 0x25e003897900de 0x80c01580b30745 0xb9c0078ce11826)) (q (w 0x44c29784430b76 0x1e5c4b7806f012e 0x1c4bc829118ea 0x14e44638d2880df) (w 0x31d44b6809780d6 0x2ce003897912de 0x307a05ac56d1b89 0x19ec4658c6f0e76))) (q (q (w 0x250c0598b6f00de 0x25e463a80970f2e 0x2f22037c96f000e 0x116c5a4884d15c6) (w 0x1cac40d8a230f82 0x31d404b806f0f5e 0x25bc00389790f2e 0x1222003c2bb0c22)) (q (w 0x1f24196815f01c6 0xe8c52b823b05ce 0x23143a681f7070e 0x2052037c1131b82) (w 0x147c67983a12066 0x3f943a68387116a 0x3c10181fd010e 0x249c3d7813b0282)))) (q (q (q (w 0x1c243868408812f 0x2ce3d788150a66 0x38e2e0860516c9 0x15a40c0848b0879) (w 0x1b7423080e30166 0xd34679839d014e 0x139430884cd06b2 0x29e5b7800f1c0e)) (q (w 0x7dc11d83870745 0x358c1eb80a71ed6 0x1ec043808d001e 0x22fc2dc809702be) (w 0x249c1a5897900de 0x25e30882f916de 0x1ebc52f866d0c75 0x16a053c7c905ce))) (q (q (w 0x1ddc28c90751f76 0x1f243d78815014e 0x18142fd817e80b7 0x8cc11e805a814f) (w 0x1c4a02dc2e705fe 0x1d9429983ff0806 0xcb4053881500b6 0xb0467a82e70f92)) (q (w 0x16e3d783a314ae 0x14cc3cd877b1b55 0x90411180590d5e 0x20241cf81f71582) (w 0x22ea053c7af070e 0x16c67982fb0742 0x50403d8167014e 0x25c08b8107001e))))) (q (q (q (q (w 0x16e0378b6f124e 0x3792037c3230c41 0x2a8c1de81fd14f2 0x351429f80930d5a) (w 0x25bc5ee805a812f 0x26a202dc2bb000e 0x301c80589c710c2 0xcbc35488bf014f)) (q (w 0x7f43a68aa3118a 0x2ce30882f9022e 0x1994699834917a9 0x271c4e084d50762) (w 0x13c451e8749123a 0xa4a071c7811bb2 0x361c36186f31666 0x268c4a98d330692))) (q (q (w 0x38c4d489171342 0x332a071c781117e 0x352457a8037165e 0x3c2788a3d0f6e) (w 0x298c4ce8995132e 0x3dac076810701c6 0x84434b80a7065e 0x2a8c12086a30d52)) (q (w 0x25c059878105b2 0xbe445f805b12de 0x38e15d8611000e 0x1f20c0c1851339) (w 0x3c7c0c0896d1bb2 0x1f645f80a7065e 0xb6407181f703fe 0x25bc30882f9012e)))) (q (q (q (w 0x38e15d800700b6 0x32945be83c11229 0x328c596834d1e3e 0x92c12481ff153a) (w 0x22fc071867b1582 0x25bc04b82d900b6 0xaec308800705f2 0x44c562815e81c7)) (q (w 0x25c02d80b301c6 0x1c15d861105f2 0x338c4bc40b392de 0x1f2059c0b301c7) (w 0x25c16c8f6b03ee 0x41c6b1861105f2 0x6141ac807c830b 0xbe404b82d900fb))) (q (q (w 0x6160838d630c22 0xd74371845f034d 0xa8c310848f0e7e 0xe8c0fb823f04b2) (w 0x6146e088c502ea 0x3c0838e071ac6 0x2cc043807b05b2 0xaec02d896f000e)) (q (w 0x44c0d7417592f2 0x1f66b1807c830b 0x1f20cec34f1229 0xb640c2800f020e) (w 0x1ec30882f9012e 0x20c44c7407d810e 0x26a46c48930812f 0x37041d183730d1a)))))))) (q (q (q (q (q (q (q (w 0x25e40ba807d0cd6 0x23430882f905b2 0xaec003805b0166 0x362203ecce312de) (w 0x26a449883a306e6 0x1e442be8dc1030a 0xb6403e8ce312f2 0xaec308800705f2)) (q (w 0x380c70f407d80b6 0x20ac3c881131b82 0x532059c56d0c22 0x50472c414d8226) (w 0xa4463a874d001e 0x263c2bf891482eb 0x90411186ae830b 0x1ec78f81f71582))) (q (q (w 0x15b40a687ce8387 0x2ce30882f90166 0x8ee089866b00dd 0x186c41b8b5b13a9) (w 0x6040ef82ad0c42 0xb9c81d82ff03d6 0xe8c1d6807519ea 0x1f341cb823b05ae)) (q (w 0x184417c8c750f2e 0xa4408b800f0226 0x60616b8cc280eb 0x1b6c6138c8b04fd) (w 0x1e5c78f81c303ee 0x307482741c398ea 0x325a0efc9a9134a 0x77c51e8903176e)))) (q (q (q (w 0x1c5402984cf033a 0x186c2e08a450396 0xbfc0378233047a 0x33d41738c892076) (w 0xaa41cf8a570582 0x197c0c083230386 0x3c01b814100ea 0x5d407681170226)) (q (w 0x1e5c63a829116de 0x14e059861105f2 0x37644e381ab126d 0x8f401c406f83be) (w 0x44c46289ed0466 0x2cc3d886210cd6 0xd3432f82c105ae 0x1844029882b14ae))) (q (q (w 0x197c81d809700de 0xb5c1a68cf50646 0x20ac05982a914ae 0x184417c805312f2) (w 0x29c19783ac8073 0x1da2037c61105f2 0x2ff404b893f13aa 0x225c3dd86bd0d7e)) (q (w 0x301c3eb836d13a2 0xa043c086111056 0x23141d6832f19e6 0xbe401c806f03fe) (w 0x25e4308882b0166 0x16c03e8b6f00a6 0x1e15d896f000e 0xeb41d382e71861))))) (q (q (q (q (w 0x14e46284110073 0xbfa02dc1070ad5 0x179c30e406f8ef6 0x4f45ef407584c6) (w 0x3c732854900fb 0x42244b840978a12 0xe8c1b9800712f6 0x2e5c04b800312f2)) (q (w 0x2b5204bcf6b000e 0x29e003850905f2 0x3c00185491cc9 0xe9c1738dd11056) (w 0x8141c483011e3e 0x1c28480970f36 0x243204bc0a71ed6 0x3a059ca770272))) (q (q (w 0x26a204bc09700fa 0x252c000899f2112 0x10941d18de706e6 0x57c0b18b97083e) (w 0x4e405989790f36 0x3453b829100b6 0x3dac0038509012e 0x25e05389ed1416)) (q (w 0x267c4d48101122d 0x14418a894b0002 0x1ce439b872d0e62 0x1e5c4bc882b1ba2) (w 0x1461d38007072e 0x2f3c6e886491055 0x1c2848cdd00a2 0x2f3c5574051874e)))) (q (q (q (w 0x1442a4879d0006 0x285478f8169074e 0x80c1938c130066 0x282c0038509012e) (w 0xce7b580a713da 0x1463b087750601 0x26844d287910321 0x64449b4097933e)) (q (w 0xd9c3c88ecd12ee 0x2ce04b80011926 0x24c409587591c81 0x2e040d78ff50c8a) (w 0x64434586b70afa 0x4e6003850903d6 0x1d340f98ff1001d 0x8b481d887f03ee))) (q (q (w 0x5d64d080010cf6 0x1c34581391afd 0x282c5ee817512ee 0x46c7b58b5313da) (w 0x1e6c3bf873312f2 0x101209cc0070602 0x1a444bb894303ee 0x2f744d241758002)) (q (w 0x270a0bac00702ea 0x21fa0bac17517ba 0x25c0598001014e 0x1c09c81750e2e) (w 0x25e408d8f6b16a6 0x4e6180879b0e66 0x26dc48e8ab5126d 0x248455a893a82eb)))))) (q (q (q (q (q (w 0x293428241819376 0x6be0c8819d8ada 0x2cc0cec19d1f81 0x7dc43f81750302) (w 0x70e3e681eb040a 0x1f3417c8dfb0165 0x7ce0038b5317ba 0x1f344cf879116c9)) (q (w 0x2374765892e8477 0x19ac0ba8e49006a 0x1a54000823b035e 0x96416381eb12e2) (w 0x1dec5ee81c3070e 0xb9c0038b530ece 0x7cc4a18f6b0272 0xe1c40a85c10302))) (q (q (w 0x14450580070386 0x1dec3b38f6b16a6 0x11020c0cbdd0272 0xe8c0cf89e519c2) (w 0x23c440484390ace 0xe1c13a83a883e7 0x1c28481f3102a 0x3dac5a980511416)) (q (w 0x7ce09c82e905ce 0x8ee17e8ab71c8d 0xe1c1c681f30385 0x25e43bd8b53000e) (w 0x4e43b38bdd0476 0x60211fca0b1ed6 0x2f7411d897903e6 0x60650581390ece)))) (q (q (q (w 0x1d542b68b05084d 0x404b8fc51bee 0x4f400783270966 0x1c0c18a1f0256) (w 0x8ec4bc82e90ef6 0x1445058b4f0ece 0x9ac16f82971286 0x3a6c5ee8b53014e)) (q (w 0xe8c09c82e71ed6 0x57a04bc23f0302 0x31dc609819f0376 0x34142824183841a) (w 0x1f473285490b5e 0x25c0c18327001e 0xe8c5a7860704d6 0x8fc40a8181014e))) (q (q (w 0x14450580070a12 0x1dec3b38f6b16a6 0x395204bc13905d2 0xe341d18e9b04d6) (w 0xb9c7b58b53014e 0x29e04b8bdd0272 0x25c449585b111b1 0x96414c83a28303)) (q (w 0x60e04b813905ce 0x3dac0c1826b0745 0x23940e189788307 0x30c4403820520a6) (w 0x29c0c183870716 0x1dec1738bdd012e 0x1c5a981390ece 0x25b204bcf6b1416))))) (q (q (q (q (w 0xbb400380a78006 0x22209cc00712f2 0x2264dd89210b0a 0x21fc3bd81af02e9) (w 0x2cc3ce82f90236 0x2243e68f6b03d6 0x2ce00380970272 0x2cc3cd80390601)) (q (w 0x3dac09c87cd1056 0x3d1c0544039812e 0x67c0158c7708ba 0x23c470182551c3e) (w 0x20aa015cf6b00a6 0xae01c802b012e 0xac06b82b312d9 0x2212015c0070072))) (q (q (w 0x1c01cc6110a12 0xe8a054c54300a7 0x1e6c5cb820d1432 0x58c01288130602) (w 0x1c2848e6502d2 0xac05480971ed6 0x2ce08d80528153 0x3c03d902b00a5)) (q (w 0x2a43a680b305d2 0xba47c1402b8056 0x285478f800f14ae 0x1440fb874d0bf2) (w 0x354a029c02b1ed6 0xe8c1b98021195a 0x46c2848b97041a 0x1c3d2873312f2)))) (q (q (q (w 0xac04b80330c22 0x14c7b583010f36 0x269446689a08153 0x4e628480211aa6) (w 0x5a43138cc71ab6 0x2a41018c1314f6 0x25e43d280330f36 0x1424399811b0602)) (q (w 0x14c0158097000e 0x26845c08d5a8153 0x14240108139134a 0x1e94713897903d6) (w 0x14c4a68097000e 0x150c1c240539ed6 0x2f43118e648273 0xe240078259027a))) (q (q (w 0x23c41748327040a 0xac7b580a905ce 0x1f42a38562817b 0xac09c80bd00a6) (w 0xac01980a905d2 0x25c019402b812e 0x1e942848ce480a7 0x37441d1837312e2)) (q (w 0x152408d897b05ce 0x25e404b850900fb 0x1c029802b19c6 0x2f665480008153) (w 0x3c02d879b12da 0x1c05483851cca 0x5a2012cf6b004a 0x25e4029802500fa))))))) (q (q (q (q (q (w 0x25c003850919c6 0xb645f740258056 0x1c28489330f4a 0x25c015803312e2) (w 0x2e5c5a18bd280a7 0xb74173866b0822 0x26cc00385091ba2 0x1f63db800708d2)) (q (w 0x1f44b685450709 0x24cc3d28f6b00a6 0xac012803312e2 0x25ec0038509012e) (w 0x9601580e3012e 0x20a447882e70165 0x967b5802b004a 0x406a015cb852149))) (q (q (w 0x40ac2a18e29110e 0x429401580070072 0x140462288ce8057 0x9f2019c79d09fe) (w 0x73c47040398b0a 0x14e33589351236 0x16141b68cb50c99 0x1e044b8891100fb)) (q (w 0x3704197800712ee 0xa040158c7512f2 0x25e5ee802519e6 0xe663a803912f1) (w 0x161401c8c0711d5 0x244463a8979065e 0xac04b89711b82 0x36444924039804a)))) (q (q (q (w 0x24944ea8dc68153 0x31d44bc8dc1181e 0x2ff44998ba306e6 0x2ce4b880070a12) (w 0x25c01580250072 0xac05980248073 0x40449040b3812e 0xeac16489d11376)) (q (w 0x1c1cb8cf3142a 0x31d44bc83591b82 0xe404b802b004a 0x25c4844889681c7) (w 0x31d44bc8dc1081a 0x28b430e4139800e 0x4f628489332112 0x301c17c856d0065))) (q (q (w 0x26fc4cf8993144e 0xcbc0038139027a 0x25c63a897906b2 0xac05980e300a6) (w 0xeac1b980251b82 0x38c044834d1ba2 0x25c01580391b82 0xce0128c7512f2)) (q (w 0x25c42be8ff90151 0x31d44bc8dc1000e 0x38c02980970066 0x946e0802b0166) (w 0x2444722892a8067 0x39f42c289108073 0x9463a89791b82 0x3243c0807c80a7))))) (q (q (q (q (w 0x25e40198cf30502 0x1c012832f18ea 0xcc029897a8067 0x25c40128dc11222) (w 0x1a0c00040258056 0x874183891a8057 0xbb4012811301da 0x1e003802109a6)) (q (w 0x25b2019c07b1285 0x1e012806b000e 0x3354069847f0189 0x96040825305a6) (w 0x6fc0628c5b0745 0x14e06580d308fe 0x1ee2d484bd20c1 0x25aa03eccb90fd5))) (q (q (w 0x2c22040c973006a 0x16141b64089822a 0x5040b34097868e 0x250a054c947001e) (w 0x2b244a140b3848e 0x32651a800e818b 0x18042c487710ac9 0x4e618b8d9681c7)) (q (w 0x137478c8d5d1bbd 0xb5413f413d87f2 0x60e29e89f482eb 0x242a0cfc22714b9) (w 0x65a0d7c1e103b2 0x208c2d341bb8622 0x70e3e088a2837f 0x28620dcc1b912dd)))) (q (q (w 0x16542a18ce90bda 0x1f343b68b06839f 0x2dac08e860e83e7 0x186c1ed85c10c8e) (w 0x6f44a180710832 0x476206879b1b82 0x127c09889730426 0x25b4349800112de)) (w 0x1db40a58cbf12d2 0x24440ea892b0f9a 0xdec1f303ba 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,16980287575),(2,58337607281144810483351615),(3,12953264180),(8,436900845800923153),(9,123616502338691271628070930),(11,468425493705203782),(13,702640713217089569),(16,15100207189),(18,477897147035715376582063341701),(20,81923415318662),(21,62129319895125),(23,1139534415212847257),(25,84121834545192),(26,125908377215129),(28,711654511555354721),(30,347128891874316298711202260550556442034224),(31,139650862661685),(32,172883050800936944462171594168156809502751),(33,3136266277243238670357),(34,2619698892536864374823),(40,138001326964788),(41,343036697051799608715302118197854978752565),(45,1098981673440272436),(48,1148550411634614491),(50,1080990367291875392),(53,117108257234996),(55,1098994320172941364),(57,8264843990133075779605),(58,20937308555152150442940213352881979422),(61,77380144799407922602025113),(62,42540427933790804778689811469167141074),(64,117108256833608),(66,7674750854955835465861),(68,1099002018432000153),(71,7969682571954206523408),(75,563009333559205917),(82,2555860939762476901350322098241609),(83,16979255380),(84,7969961830870668083332),(85,62871669594184056575164548),(87,15089787958355189424134),(88,1013432526336262303),(89,1044926384022028328),(90,995365343147065375),(94,125357748052053),(97,67102983763327300746215558),(98,8892235973167118614568),(99,138548934582325),(100,8523364146484884848772),(102,4612194980716322824244),(106,3837377671030823395333),(107,16979255381),(108,38388006981253792612917273),(112,69823915677937673894011027),(113,77077913376038259464462529),(114,572010484358963225),(115,1843241),(116,314474552304838721562902642716),(119,2515249074903823188992562502352900),(120,10810246937490304999433),(121,5963320610572159880481292006260742),(123,562996686692261913),(124,628947897750361596845895565510),(126,38388006931717495716503634),(128,38388006895679900590964765),(129,131956832010345),(131,84122639949876),(133,1080989267780247616),(134,8117526762517597233299),(135,117107988783156),(137,86321931657268),(139,84122639835188),(141,959370086669557812),(142,1416197257636724801496015636109612036776404999102693539865),(144,117108525670452),(145,117107988668468),(146,123709488275657),(148,9408924972110761763009),(150,77078282337941882249027756),(151,42374213577169033840686215347518963760),(152,4612194980717128228937),(153,119990241451739539671605252),(154,37480131907821365579317276),(155,9408879932815282159817),(156,572022031244566587),(158,76472749417889753648931015),(164,959377231817392261),(166,76473413518665513176342580),(168,45944494316609227370790936),(171,1130522268155822230),(172,38388006990269788900204597),(174,1031422181135917108),(176,1153061708313092311),(186,72846488364282292471103628),(187,631415919036265033522105000068),(188,968376734893375635),(190,76473450452709699157786676),(192,1008893187614187612),(193,9408852905719422787737),(194,7822320292946741272648),(196,4686036009553343733807),(197,15436677225),(198,9076811516241478590662),(199,436891499951816733),(200,5460799257900634308660),(202,53198529038822694076924040),(203,12886147096),(206,4949435369221809484466168848490532),(207,38387970114798789575049263),(210,66498594793639009896865937),(213,572025878663045151),(215,711654509541597217),(216,77077913371533560258347208),(219,6571810230749138825169523169632326),(220,2072790),(221,12886147137),(222,571993587966087376314017849369),(223,1139543211977056444),(225,9445881522748867059900),(228,5192923329041194570895914067009712),(231,633893310272101300760533639321),(239,5152326320067437785970676999987248),(244,16107765865),(246,9003056068993060839629),(247,132505782591689),(250,9335137974922853712048),(251,95119098552372),(254,92919806599220),(255,125905424130100),(259,9298167940976811319452),(260,125905155432500),(261,1148557008704118973),(263,1026915284114505781),(265,1245237),(266,74357830281905344559308966),(267,9335137994714801250492),(268,9408623198495705374772),(269,1015895),(270,53332153114644),(274,70125667467947571359662214),(277,40878264097677729542994321149417562132),(278,131956832239721),(279,1080973872335757342),(280,563009332753956893),(295,86869942214751),(296,213858904293420),(299,21104030014089462360109902238228889646),(301,88860106489297750485958662),(302,572019281996062765),(304,508967238012370989),(305,436895898267099168),(306,1013427578131185728),(307,468430991934496847),(311,77380661434359820211380431),(316,67103500272163014149587092),(317,9445818460806795747517),(322,76775645023141755612676297),(324,31435871780660139847262217),(329,7121235915813681872988),(330,77078356138427325427032116),(333,126456656355462),(336,596755108982805387624687280264),(338,609136323133382041685091147919),(341,436899747228819487),(343,1842034374364053553),(345,139102516387892),(347,132506520821961),(348,4169450606598088564777),(350,77380144848943670346776751),(357,8892267488468435869832),(368,21103969179244887944011305021704863776),(370,4612194980717128065053),(371,12550823988),(372,12013690932),(374,8322211925),(383,1098981675118133300),(384,1098981675118002228),(385,1098976176620339252),(386,9002857882567748780084),(394,9039760383413524357277),(396,1572917),(397,1153060609405583580),(398,1085491218207727668),(400,135800693096500),(401,1080973871396167761),(402,1148538315798208669),(409,563013732344012859),(410,1819487788119474205),(413,37782916828106974120386613),(417,1572889),(424,8560262142083443753095),(425,9002853371271070253108),(426,139100906020916),(427,9371648620262064889941),(428,106115557072948),(429,9334921798840124416052),(430,1135037413527888044),(432,139104395731103),(434,1040457421158686772),(436,139100905775156),(437,224851335888900),(438,68726725247036),(440,9298010295745312423989),(443,572024230469034015),(447,2576175540340363560794296261517342),(448,106115690905630),(449,1076457625304760400),(451,140200686117036),(455,633902378470248625024779616471),(457,77077839584536922911359134),(461,4169256928723025002513),(473,71938096867584744782872718),(476,77077323008161509956657305),(477,2535581006341135234067634657280044),(479,8744279165676485885988),(487,65894427121817113412665477),(489,116561655931021),(492,4706083592785844875715963922743428),(497,116558433779765),(499,35667481111223211618132047),(500,9076811512392852299977),(501,21103786600415719838211137743304056838),(502,8194407951708271570803958917775410),(504,37782769240634789804351524),(505,70126220906302428560302216),(506,75566940623001156504936500),(512,486445391383535689),(515,9003051565391755378821),(517,70126147029229946415054908),(519,40878710337945455283104811925793628313),(522,9445872500154771898583),(523,139104395731134),(526,66498779337646440899985460),(528,495452590638293065),(531,68727664902236),(537,64381166666242057993084980),(538,224306412503116),(545,1139500876215558196),(550,64080448024510723427205252),(554,5132046388157991812474359244103732),(557,1148557006959288372),(562,31435797935132651807080456),(563,4686036001855554265096),(565,69827377619015),(566,9408825870374541697174),(567,139100905013276),(568,131954817900625),(569,711638568502304853),(570,572019280922140745),(571,76472860098354195905847430),(576,77078097834465200302645448),(580,968358042658816132),(582,8191291231262276173935),(589,4169432591651232735311),(590,436895898266763281),(595,6815166954715201037145109479039009),(596,309518863286488021993932832784),(597,1040457422434017446),(602,1085487370991141009),(603,604183655912936424537983180932),(604,8449577176790337634356),(607,572019281593229374),(608,8892253978219175354504),(614,1080987069898621072),(615,1071984270166769830),(621,463918595274121235),(623,534854479244714619094097002597),(627,74357940935342691024519315),(636,572022030372134943),(639,990910679573102740),(643,9445881522748330311893),(645,77077544396112542662516937),(646,508967238280945737),(647,727944410248868922977430323240),(648,4169459615997977288777),(649,67625804152854),(650,108313439240333),(653,77078245444445487419154622),(656,309520072839546483521494786068),(659,49872802159499779833765908),(661,999917878962077846),(663,9335151477473183735860),(664,631419243840446817494164095028),(678,1153054008711544872),(683,1144036915261579422),(684,522469789684899860),(685,117658347577367),(688,9076798001594171441305),(690,9408965510005369061569),(697,4169428079254102941764),(698,7969948288735704571957),(708,9408884439714182652111),(712,72543814219048257260617760),(713,1148557008301646014),(715,626465670109739086860574162950),(716,626471413208899039531325980860),(719,139103053660317),(721,633901773084934052332917293244),(725,1139544861244399773),(727,121510330744989),(729,77078356151939223887921345),(730,1135030266232471759),(734,563003286043729937),(744,436899746759172127),(746,572013783632502857),(749,1044961021926613044),(753,29017724957496355706208286),(754,27203967239142594794635270),(755,38084668604606074516504606),(757,9445881510652964200638),(758,9445746396066469290143),(763,4685981958661636489263),(766,122609976574111),(767,4685968447862754123823),(772,1040455223679312073),(773,1139532216055480524),(786,4612194982366664163396),(788,77380144799411771899814089),(789,119989282180510362326441990),(791,15053106167432971141196),(793,1153054010859249877),(795,783716505653289012),(799,1013428127953821748),(800,534854477731978015660810477628),(803,999917878962077875),(804,16980295892),(809,1062977070777794724),(812,8191345248066774179987),(814,9408852906269715611783),(816,1139543212245393585),(821,711654512695975969),(825,572019281996062790),(827,8412688192242478899252),(828,1153027620231037085),(834,139103255052384),(836,140202699579596),(848,8892402627247341117606),(857,604171565252566992884712636468),(860,21103786602893413748318751897244205088),(861,4612172462718655832137),(864,574474001627545014367587459225),(866,38388006981257641843245101),(867,5132053810960900491415657569361988),(868,37480832969667857997201445),(869,37480722248671019093557292),(875,77380144830927622167339181),(885,1139543212379906212),(890,1157565304919687264),(891,604184865318429938479321612437),(892,906210194052755325548975734854),(893,38085258954455229361668140),(896,1148557009375387855),(898,77380624270623805621510302),(901,9408852905719489896601),(903,76775645059170552631640265),(904,42207857213995476752897974104728125575),(908,139103657705574),(909,6571810230749138735093132105924657),(910,1153045214564909261),(912,4686036006805437251688),(919,74659729681894429093560372),(921,1139516820543406132),(928,309521886338996903952891060232),(932,54432000286740),(933,508962288800735305),(936,69825297104947),(939,436895898602283028),(943,73752444958323253210849413),(949,633898146455049161034264273032),(950,138552692973661),(966,68726724976693),(968,1135023664799686749),(971,16980549684),(973,16443547700),(974,16443416628),(975,14905532220887924064300),(985,9408812373322709434566),(988,1148557009375502524),(991,28715308972093318854197292),(997,9408965504507206557855),(999,116558702321757),(1002,309521886338996907253506572333),(1004,1035942826683719814),(1005,1144053407936053374),(1006,4612208495364300832797),(1009,9445746394417000456393),(1011,131955758366920),(1016,8892393620049025999012),(1018,77380661434343326463181007),(1020,563003285440184340),(1021,123616465476733266517180420),(1022,1416263397509974536070037493709256456381972484),(1025,69826371108926),(1026,9408947495606255362220),(1032,1153061708313116862),(1050,37783101318059662709833774),(1051,3837377681477190885412),(1052,563017029335293981),(1053,563009333223923780),(1055,4612208498112274735177),(1056,959351393092788276),(1057,7933050298088102748294),(1058,972861641279455364),(1059,9408965512752537133215),(1060,1148557008704381135),(1061,4990022472863264961729953019347078),(1063,633902378470275652120437309614),(1064,5172623585556725316543522345894022),(1065,139103322218702),(1066,1153060608666992819),(1067,563009333828001883),(1068,3350811),(1069,15101247573),(1070,563009333223923732),(1073,4686036001855420047430),(1074,3350821),(1076,3252519),(1078,3350823),(1079,15101247700),(1080,217707194990636),(1082,224854020571180),(1084,3350833),(1085,213861052039244),(1086,216060075294796),(1088,1013427027301343385),(1089,5172633493308612027649046307135638),(1090,14363033696),(1092,126455716831366),(1094,38388006895683748076167193),(1095,77077913376038258994585776),(1096,1153060604707446836),(1097,30226466282644251840389124),(1098,3252549),(1100,3252551),(1101,9445872510601273245819),(1102,222657145061452),(1103,218259904036963),(1104,217709342736460),(1106,37782363340203724858834988),(1107,3318097),(1108,9335043411426850447508),(1109,572019281996062758),(1110,1013430326977044532),(1111,68725584339004),(1113,1148538315932745878),(1114,137999716352052),(1115,8117414155484079988869),(1116,9003042556542897651821),(1119,954848891298914397),(1120,562996686692261908),(1126,4686036009554417590301),(1127,116009483796532),(1131,4686036006804833181781),(1138,77078356160944772532568116),(1145,73752777022235678772707524),(1153,35062243352582662803062790),(1159,8117540287063797563444),(1172,7859258839083149664308),(1180,1071983720276877513),(1182,4612140928723895877661),(1184,1044931881580167208),(1186,1080917243191697440),(1187,968391028141875336),(1191,69827377872990),(1192,85772108210197),(1193,69827377856604),(1194,631423777459965944126303174809),(1195,413510360870030341627469029449),(1196,4169401060405856100425),(1197,4949442797771027083831316274978868),(1198,633902377326455908614127730860),(1200,631419243840523382536120090759),(1201,1098968479300739124),(1202,633902378470167539337678536756),(1237,314474553005990655443782287404),(1242,869284898573287476),(1250,896324634721984520),(1259,4685981958111276752969),(1260,16108011625),(1261,1148541614467260563),(1262,609136625549358438073316745351),(1263,9445818456959042101453),(1264,572025880072405054),(1265,1135030266232430748),(1267,4612122915425703157785),(1268,562996686222499860),(1269,4685900878472496381983),(1270,124807187431476),(1271,73752444949314405024342149),(1272,463922444504735766),(1273,125905154768936),(1275,77380144857964065217847501),(1276,544759511306613043529272934545),(1277,51682885394454),(1278,42540427933790802859669917120431038537),(1279,361518390303437326034122907668),(1280,1148536116774953113),(1282,269901457077455982749745725444),(1283,6087947994869833023508),(1284,87421443301508),(1285,135802303709236),(1286,1085491218207965359),(1288,8560320698774203703348),(1289,9372080965826292457557),(1290,106115691282591),(1291,4353927054535982620742),(1293,9371513496330056687701),(1294,15053106176229332672544),(1296,572022030506639422),(1297,1148557007965921332),(1298,9408852909568586088641),(1301,977365238222078024),(1303,8006751703236677795904),(1305,972894628037730440),(1307,572025880072536158),(1308,572017632124526614),(1309,436899746758778909),(1310,50583239688212),(1311,436895897662758932),(1313,9408979020803176914996),(1315,8191340761509711290518),(1316,8191327264457543114887),(1317,119307279958088),(1318,7268580177124371767332),(1320,139103053717710),(1321,563017029805056045),(1322,8560262140434176327816),(1324,1013427027905683604),(1325,563003284903239712),(1328,9003056068993060732965),(1331,84122639433780),(1332,9445872508951536042172),(1333,932341889620869256),(1334,69827176415294),(1335,1040455223410417817),(1336,3320765255823988736044),(1337,9408979023553701093565),(1338,1098981673708707892),(1339,117110606028852),(1340,968384434159108228),(1341,1153027620096802975),(1342,563017031214342189),(1343,9335178524913699397684),(1344,9445872513898734166068),(1345,1153061705292841119),(1346,8301994186211859808392),(1347,990910129816936500),(1349,9445746397715736731847),(1350,8523409190731657134287),(1351,972894630654926900),(1352,122602056712224),(1353,51682885672982),(1355,1139543210634780829),(1356,7969952819276588228755),(1357,572010485164548127),(1359,7969952822025031721012),(1360,9297843613625530097688),(1362,15053052124237509427229),(1363,8449622213886123122823),(1364,563012082002665501),(1365,9335052421375286984858),(1366,9335137992517187469517),(1368,572019281996005438),(1369,1144019321397502110),(1370,563003285573984285),(1371,1148557008569901247),(1372,72846562326919316090921136),(1373,73752518749803148616515732),(1374,563017030409134125),(1375,572025879535558743),(1377,968358042658717828),(1378,118207768879236),(1381,1153060605781213341),(1382,572025878662783005),(1383,4612194982366663901220),(1384,8892375604550803234868),(1387,972863841443577989),(1390,33854018585810625662386222),(1391,887271254368264262),(1392,972895727683575956),(1393,77078356178959722744570049),(1394,9445881522749001294014),(1396,139100905914420),(1397,8855504620655411175476),(1398,1139534413736173620),(1399,9445872508951536099516),(1400,178676679950412),(1401,716156463324659844),(1403,1139531116677685405),(1404,8560320682279919001733),(1405,3984965149814021595204),(1406,572010484829167686),(1407,9408979020804318355649),(1409,436895898602479645),(1410,131956697178221),(1411,508960090381426720),(1413,9445818464106941382829),(1414,633901471333153050184327495884),(1415,140204578291884),(1416,1153027619291390109),(1417,508960090515251217),(1418,77077913376038260135559344),(1419,1245249),(1420,4949482416688577839808586030219349),(1421,633901471333153050184327233708),(1424,572019281592836113),(1425,436900846203641888),(1426,125357748035653),(1427,563017031415865413),(1429,1031427678694064180),(1432,4169432588350818664516),(1434,563003285440069692),(1435,1085494519158644788),(1436,103915527053364),(1437,563013731270418492),(1438,563000536661000252),(1439,4169419070955336572998),(1440,8449622214436684669076),(1441,117658348609669),(1442,900799097895395409),(1443,126455515504777),(1445,1013431426489106636),(1446,436900846605959197),(1448,122602056810528),(1450,85768417288277),(1451,86867257270295),(1452,9408979022453518598337),(1454,5172623587974540044265836049186988),(1455,8560320698775009263749),(1456,108312969494662),(1457,1144019321397559454),(1460,8523364153085175996551),(1461,8523395679932774604932),(1463,118210990121012),(1464,9408947493956987871391),(1465,68727664771132),(1466,594278926303840326245927731336),(1467,132506252427473),(1468,4169401060404647960605),(1469,1139516821416157327),(1470,572010485164269597),(1473,968391031027605556),(1476,9408979014206107541697),(1477,30528771529027799841030148),(1478,9002984003701568995476),(1479,572025877991792671),(1480,972895727683575944),(1481,9445818464106941358256),(1482,113260906135695),(1484,8892235973166648926343),(1485,508966136420106257),(1486,4685936913317500280854),(1488,572010485164269593),(1490,981896879624298639),(1491,9076843046387410083975),(1492,140202833862860),(1493,633883636614649716040613986320),(1494,807168341448901064183173947460),(1495,4169432575156477435921),(1496,9445818439365111021713),(1497,139098758209588),(1498,4612194981816908292169),(1499,572010485164662857),(1500,8117414164280441471121),(1501,4612194978517903646793),(1502,4280131071041755308068),(1504,9076770979995400183955),(1505,70126147164364874680680500),(1506,106115557081245),(1507,9003042556540749717573),(1508,5192923331761572848961157552677052),(1509,4353927054535982620710),(1510,572025877857533981),(1512,366468034729768109083302993972),(1514,38387490413869084560539692),(1515,118758464233607),(1517,563003285104205849),(1518,140203907358772),(1520,9408924967162288283820),(1523,9445818456959444779215),(1524,9445818456959042117839),(1525,9445746396066469306525),(1526,9408969986661927780404),(1527,58337607564880934266126430),(1529,118757524684933),(1530,85767611654165),(1531,1153061705292841117),(1532,4169432575156343152648),(1533,69823436044574056642658436),(1534,1153027618150424628),(1535,1153027618150523025),(1536,1153061705292587060),(1537,70126147164368727669645445),(1538,4612194978516493901849),(1539,69827377725500),(1540,572019282331623472),(1541,5132068673496292208019745470062727),(1542,75564874335441879278280861),(1543,69827377741886),(1544,572025877991768095),(1545,103363288014900),(1546,9445881507353825304777),(1547,1245225),(1549,8892267498363100954760),(1550,8855473099851636269140),(1552,1040457422299799716),(1553,9335178530961013309619),(1554,1148536116775346377),(1555,124807187562548),(1557,463918595878494230),(1558,69521056619354309393874973),(1559,1572905),(1561,75566940564456010818404530),(1564,572025879736934494),(1565,38388006895683750760710169),(1566,4353900032386247565359),(1567,9335137996365948010660),(1568,4612235521360111845453),(1569,636364051456599902217600827444),(1572,995365343147057177),(1573,124805576818740),(1575,4990022472863264961660675262939144),(1576,9408852906269715513494),(1577,954848893111279751),(1578,69827377856572),(1580,139101174472878),(1581,1135011021691519029),(1582,1148557009375371469),(1584,3984965149814021595209),(1585,77380661434359821083853020),(1586,138548934615101),(1587,436892599463444511),(1588,9298059818841827450941),(1589,4949502225844974456960681499984005),(1592,1153054008711422004),(1593,1130533264211607716),(1594,139101174472756),(1596,77078356160951921304895701),(1597,1753207),(1598,58337201659966613343051918),(1599,1004372544281518183),(1600,959350843269857414),(1601,117108257235078),(1602,4612194980715517452305),(1604,15302557813),(1606,4686036006804967317535),(1607,633902378470275642222282490014),(1608,70126220946838673564442760),(1609,1080989269927731296),(1610,72846340893921841952358536),(1612,139642339319839),(1613,72846340893926240267346056),(1614,70125999545371894375547016),(1615,116561118134325),(1616,16107995241),(1618,1026930676807311390),(1619,125357748265065),(1620,15302459497),(1623,626471413245770012429454573768),(1625,77380144799411771899838671),(1627,126457260597391),(1631,4169401060404647960601),(1633,4868332962466785702914012541493383),(1634,4686036009553142407215),(1636,4612172464368527310884),(1638,4612140928723895689241),(1639,4169432588350818648072),(1640,508960090381459488),(1641,37782769240641387679481908),(1643,572025879400980509),(1644,68726725238869),(1648,106115355779217),(1649,139104395730996),(1651,9445881516150522314959),(1653,436899747496984607),(1655,7932901679850289528979),(1656,968361341596360756),(1657,106115557081140),(1661,522470889196527684),(1662,572010485097168925),(1663,572010485097603104),(1664,633902378470248625024578281678),(1665,75564874335441878003196051),(1666,1031444175731146949),(1667,1013427027905290373),(1668,1148557007630377119),(1669,73752592536779443454320692),(1670,9335151503315935174844),(1671,9408812373322977894601),(1672,8523368657784918974599),(1673,972888031102181511),(1674,572022029969711126),(1675,1067415241476603984),(1676,77380661402831324217827543),(1677,240188478467435059386320781341),(1678,572022030170808351),(1679,9002970478055991173172),(1681,563003285440167968),(1682,572025879736918076),(1683,70125999554385140944257157),(1685,564567156693471051244406808628),(1686,572022031244599355),(1687,8117535783463565893684),(1688,563013731270271035),(1690,9408965508355497582782),(1692,574474001738252496559116836999),(1694,9445818447610508075117),(1695,33853243727977340482420752),(1696,8523395679932775022793),(1697,9076798001594171465878),(1699,563013731270139949),(1701,563007134804615245),(1702,4353900032388126400519),(1703,4353900032388327940143),(1704,15436791927),(1706,35667149065323536305479753),(1707,35667149065323536439697440),(1708,950316152532951113),(1712,141295566585920),(1714,69219305198682468769243342),(1715,4686036009553343528991),(1716,1157494381789184064),(1717,77380587633869974691758132),(1719,9408924972110828986569),(1720,1139541013222342862),(1721,9003002018100078477460),(1722,122609975935006),(1723,4686022498754461556768),(1724,563007134804353069),(1725,4612172464368527114300),(1728,631425591586592153365460287678),(1729,9003002018100078084165),(1730,4990007617582904262690735348285575),(1732,572025878662856735),(1733,117107988676660),(1734,8117535783463230349364),(1735,860257356004376670),(1737,468429892288651341),(1738,106114751266832),(1739,572022031244574779),(1740,5111771402567281864138860839272596),(1744,33853944789827131569438764),(1745,702630267856863297),(1746,9445818460806795624557),(1747,56823682940962375174004788),(1748,563003286044188704),(1749,9003042538399747907636),(1750,1573016),(1751,563013731203326020),(1752,5756068777312087449624),(1753,1040453574143418569),(1755,604183655912936430039030988932),(1756,74357129233564152391475347),(1757,8523395679932774555780),(1758,574473094970082794893888102536),(1760,106115556941876),(1762,572010485164277791),(1763,563003286043754525),(1764,1824027674583752780),(1765,1783495277937418316),(1766,4612194982366664065072),(1769,8191327264457341788307),(1770,574474001996506921287833665669),(1773,37783101295547713162223684),(1774,9445881505701805940886),(1775,981902929958609095),(1776,968391031362986036),(1777,633902378359595188228338614447),(1778,574473094970082794893887996036),(1780,436896997912944672),(1781,38387896309805346844180527),(1782,959364588843016244),(1784,972888030699364404),(1785,8523395679932774531204),(1787,66498779337639290651852852),(1790,9002898420460879396916),(1791,3837359659931050475552),(1792,4612154448320548937801),(1794,86321663098932),(1797,66498779337642040034902068),(1798,62870636590033325060661384),(1799,88859848099756237056704551),(1800,436893149621911583),(1801,1148538315999994054),(1802,454914145603756037),(1803,1076486768202145926),(1805,9335065929424986906676),(1806,959364588171894836),(1808,1153060607525888052),(1809,972895727280873524),(1810,972861641883426868),(1814,9445872513900143747292),(1815,4612194982366663966780),(1817,5608481308422950846488),(1818,8117526774614707970100),(1819,135802303840308),(1820,4612140935321771122740),(1821,1085491219885859022),(1822,1013431426824708302),(1826,572025878662602781),(1828,508960090515644448),(1830,508960090381033489),(1832,4353940564784773193801),(1835,1153061705292939436),(1844,972885831676231813),(1845,1148550409084076191),(1846,4612109407376003186714),(1850,436900847075713041),(1852,4685981954811332124701),(1858,508960090515800137),(1862,9076770979996407218326),(1866,1148557007496159389),(1873,4169432575156343218193),(1875,77380144848956865694474416),(1876,454914145604149268),(1877,4280153591239049781284),(1878,563003285842878496),(1884,9003002018649834406021),(1896,8117540287063193264261),(1897,9408884439714182586569),(1899,9445881521099398504670),(1913,8707908163812835532964),(1917,9076770979996205965462),(1919,9002984002601856114836),(1920,9408879927867479834831),(1923,9076798002144061571207),(1926,8191327264457945768071),(1927,74357461301979076927676551),(1932,1139528917520589001),(1933,74357129229057803783684231),(1934,1139528917520195737),(1935,869298093988085919),(1937,972861642218987560),(1938,2515298598550983041090666382344268),(1939,1130525566757953671),(1944,572025879736934462),(1952,8302007728900203028615),(1961,1135039063399170237),(1962,9076798003793396162695),(1964,77380661380308926490812592),(1967,67405584369311056089612424),(1973,103365100077108),(1987,86321931657350),(1992,125359158239381),(1994,1837528577726980174),(1998,9335137998564367016093),(2002,123709689569481),(2003,131956831232073),(2004,999917878961823879),(2007,999917878961578119),(2010,436900845800644625),(2011,572004986935042073),(2015,563003286044024861),(2017,1013427024415490181),(2037,5172638443557316751253578446143660),(2051,544758907139085352216846114964),(2052,544758907139085352214765666365),(2053,68725651431484),(2055,1837521980522930254),(2069,1013427024415588488),(2075,563003284634443793),(2076,1022438075987951764),(2077,131956697792617),(2078,53332622811168),(2081,2080887),(2082,15436906601),(2085,2140029502325107515398),(2087,4169459613798484222000),(2089,1153027619291512989),(2095,17047535735),(2099,8191327264454321799303),(2103,38387896309805347112812623),(2105,74357498236005668642668679),(2112,990909029500002437),(2117,963883583378350217),(2121,9076870068535266394247),(2123,118757524660360),(2125,9445881521099398504638),(2129,9408979019154983493822),(2131,959350843269759108),(2136,968361341327933576),(2140,74357424381469331744473255),(2141,1035941177416278183),(2148,972894628037730454),(2151,4169450606597887303728),(2155,4685981958660092977200),(2156,3837283095438514528281),(2165,37783433390990833404936269),(2166,887266307572621385),(2168,1819524072808636460),(2174,436899746759057437),(2175,846763051944411229),(2176,4353900032388126728239),(2179,4169432579004164341805),(2181,9335115478367811158180),(2188,1376281),(2191,563013732343971899),(2207,786473),(2215,572022030170824763),(2219,990898029350322228)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2724838 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a0f9c14b0425 0x14ac18281450412 0x53c20c83db0c8e 0x1062101c79b01da) (w 0x135c2f2815307ca 0x13c451e85591ca2 0x1e8c3c286930e92 0x80c592841a82a7)) (q (w 0x37040a98203829e 0x186c2e081f319e2 0x7540ee892b1222 0x25bc24f840d0c42) (w 0x32fc4b486930002 0x103407d820282a7 0x25cc186811c81f7 0x2dac00580fb1d52))) (q (q (w 0x2444237861b0b82 0x18840ea81dd1256 0x25b4000896f12d2 0x54c4ba81bd12f2) (w 0x25b4349849f197e 0x3ee8ab83428017 0x4760a587a10426 0x1d5403180690ff9)) (q (w 0x1a4c3c284f3199e 0x8245fd86b082a7 0x2c94639864f03fe 0x1fcc3b98771075e) (w 0xd944ba41bd8f2e 0x1ad428686e72232 0x1c5c1d78b25037a 0x1a4c000896f081a)))) (q (q (q (w 0x37fc07741bd8ada 0x54c0318069029e 0x24ac67881bd199e 0x7cc1b480fb01ca) (w 0x15ec2b7876d023a 0x2c2b687cf0afa 0x1034308814b0aa2 0x1a4c000896f093e)) (q (w 0x5344a1400b92da 0x25a42cc86b50572 0x1c5c003879706d2 0x281420040638c22) (w 0x396356894280d3 0x347a077c00711e9 0x180c78640fb8f3a 0x53633e849a823b))) (q (q (w 0xf3a0a7c7af1a31 0x15043f1411f823e 0x6f63ce8d0a82a7 0x12020f9c7ad04dd) (w 0x1e6c6d541ff8f5e 0x816300850a8407 0x3052104c54513dd 0x1e2c6d7420d8a76)) (q (w 0x8ee3cb852e844f 0xbb211fc53d0771 0xadc14a42479b52 0x9363c98cae8497) (w 0x331212ac7c115c5 0x279c176426b8f52 0x6263d4818884df 0xbb213ec54308ed))))) (q (q (q (q (w 0x1ebc4aa427f91ae 0x9600480248517 0x3182148c79d12b5 0x1e0c36242958d1e) (w 0xa663d583e6852f 0x2142143c2870bfd 0xe1c4ae42a38f5a 0xae63c5883e855b)) (q (w 0x223215dc7a11199 0x19fc37c42c7861a 0xb4e3c785208593 0x115216ac57d0951) (w 0x1d1c36342df8fd2 0xbee347846485f3 0x1c6a03ec79500f9 0x1eac28742fd8d7a))) (q (q (w 0xc1e05f8710860b 0x250a06cc0d905d9 0xb3c4a142cd859a 0xb461688942859f) (w 0x250a0fcc1f91285 0xb044a141f783ee 0xb5e16b89428583 0x250a16cc2d91285)) (q (w 0x1a7c4a143178d52 0xca63558942864f 0x250a195c6a31285 0xb6c4a1434b8d4a) (w 0x8ce119894285b7 0x250a162c2c51285 0x8e44a142c38586 0x8f611e89428473)))) (q (q (q (w 0x250a046c08d1285 0x24c4a140918122 0x21e04389428127 0x250a041c0831285) (w 0x1fc4a1407780ee 0x7f60fe894280ff 0x250a10fc21f1285 0x88c4a142218442)) (q (w 0x7ee0fd89428447 0x250a100c2011285 0x8d44a1408b8116 0x8de11b8942846b) (w 0x250a121c2431285 0x9244a142418482 0x91612289428493 0x33aa1a6c68113f9))) (q (q (w 0x27cc32a434f8ae2 0x24c21643658f36 0xc7c1b843678a7e 0x2cd417a8ea8870b) (w 0xbd61da857d106e 0xb2426c87fb1191 0xb2626d83e1014a 0x32421c4c3e10609)) (q (w 0xf7c03443958986 0xb3c04180d280d3 0x173c807439f813a 0x13c21d0c6210c3e) (w 0xb1412c43a9977a 0x32dc20743b985a2 0x71c3b087710ee6 0x181423688830396)))))) (q (q (q (q (q (w 0x10ba0e3c13f0f5e 0x23ca1dec09301ca 0x1a4c4c843c189ba 0x3c36783511362) (w 0x13843278c0303da 0x1e641e684fd0eee 0x6c44d841ed8cf6 0x26443438693135e)) (q (w 0xf0421b81ed0a82 0x6c62d083cd0f32 0x33a0f6c6e90a21 0x26d2023c0d3008e) (w 0x1af486740cf8242 0x22c443b858f057e 0x25ea128c87504a2 0x97c12843519042))) (q (q (w 0x111c39290d91d46 0x254c62a858d0932 0xdec68a883504ae 0x28e460784750dde) (w 0x25dc49581e90bbe 0xe5c1a8896b12f2 0x13a441388290c22 0x21bc2ad8c7b12de)) (q (w 0x1d7431e889e86a3 0x116401684d107aa 0xcdc0d3900710e2 0x174542402d865e) (w 0xbbc04c812b003e 0xb40d389fb05e2 0x4542d28543065e 0x22200fc881075e)))) (q (q (q (w 0x7c62a8b050f32 0x25ac3c08a7d13ae 0x25e4410897b0f6e 0x1c4148977104e) (w 0x1f5c2bc8834803f 0x7c48880c718aa 0x1bb453e88710266 0x303c4a7837d06f6)) (q (w 0x1e043db80070bbe 0x23d444289771256 0x25bc4b5897912f6 0x20a43088c7b06a2) (w 0x95a00fc821104e 0x15e42c6837b0dda 0x177c6038c0f129e 0x2660438fc2805b))) (q (q (w 0x4324197802d1221 0x25c400f8543074e 0x84c09581ad1c92 0x177c135800112da) (w 0x6e44bc8c1106e6 0x94200fc6930a12 0x31043a0834700ce 0x20d45388c550fa6)) (q (w 0x1a4c18583090f0e 0x3452016c7b714fa 0x4cc0168969003e 0x1edc1358a7d10e2) (w 0x11d468e81b912f2 0x14243d086930002 0x3a00fc5df0612 0x7c4b5402d8066))))) (q (q (q (q (w 0xcc054401f9256 0x69e04681668267 0x1c3c23e89dd0449 0x1ec449c869d0c72) (w 0x16bc76841ad87ee 0x384c2ce8176844b 0x38ba0bbcc25044a 0x9464db89bb1926)) (q (w 0xc9c31c820116bd 0x9ae291816684af 0x2e32177c2070851 0x1adc66b42f187a2) (w 0x14ac65b81ca86a3 0x4ce00481328397 0x92405982cd041d 0xf143538c9486fb))) (q (q (w 0xf361e88b828783 0x3daa0aec11702b9 0x3a321e7c11703fa 0x9c3af43d5809a) (w 0xf5602483d487af 0x19dc17489f30605 0xcc7c343df8f3a 0x2ca1f3c16302ce)) (q (w 0x2502200c9411112 0x274012440585a2 0x1af400b8426804b 0x28dc88087be802f) (w 0x18d45ea87ff142e 0x2b2a04ec7b70f4e 0x1ebc539440f85b2 0x2ba42278de28823)))) (q (q (q (w 0x1f0436981c30fd6 0x1ee431d441b8f2e 0x1096208854c883f 0x2f8416c81f90489) (w 0xe1a0fcc08b01ca 0x1b441ec424583ee 0x17ec4598be10092 0x340048a79087a)) (q (w 0x2502004c7290e4e 0x87c025825903ee 0x10e6139820e801b 0x3daa220c1f705fd) (w 0x932122c3a5048a 0x1b340e48a69042e 0x9020e4c6610d36 0x35ac10f84f707aa))) (q (q (w 0x1dd4173800f0fde 0x38dc7b582ff0246 0xb643ca8c7501f6 0xcac1108214842f) (w 0x1e5c63a87ec842b 0xc4c3bd8440849b 0x1ebc57287f5070e 0x141a1eacc750f2e)) (q (w 0x95452885fb1ae2 0x7cc2d944419712 0x17bc65944478f2a 0x114e3ac8d4c889f) (w 0x240a22acaef187d 0x1d12229c4f108a6 0xb4618b86d105a2 0x116618b89f30ca5))))))) (q (q (q (q (q (q (w 0x35420c82670591 0x1a1c1f082891c02 0x1a6c4fb40d58c6a 0x2c54585812c84cf) (w 0x8c04a412d8dfa 0x53c11f843c8513 0xab41c680248593 0x36ec21e84cb0bd6)) (q (w 0x60c29e870b047e 0x60c16442ad8be2 0x14d4545818c8593 0x2d2a0c6c5f10f5e) (w 0x11766c585011dfe 0x8fc0c1828b0879 0x73c673843c8307 0xeac4ef831f06e2))) (q (q (w 0x150c0038bf7075a 0x3412141cf85b2 0x2e4c258843c801b 0x18419582d9111e) (w 0x150c318423f8dfa 0x18b42588b4a863f 0xc7e2a1831f13be 0x10f2058c5ed0161)) (q (w 0x1ee5f48beb00f6 0xeb41218ab30755 0x277c058832b05b2 0x1fc2058c543063e) (w 0x3e9218fc1fb0da2 0x1504318862d0b2a 0x90a0a9c1531752 0x1b5c13b80090452)))) (q (q (q (w 0x3a9c09485f117c2 0xb643a187031eb2 0x2442004c0e50986 0x25ac4bb87cf16f2) (w 0x3a094c97112d2 0xdc60198229810e 0x9c613882771281 0x9d45358b950195)) (q (w 0x23416789410492 0x15b46d389728197 0xda4221806313e6 0x25b44bb849f0252) (w 0xc64081897112d6 0x23d213ac82f00c7 0x25c44b589770016 0x377213ac27504ef))) (q (q (w 0x24ac6ba8637027e 0x25cc09481d913e6 0x1db4098849f0c42 0x25a44b5896d12ee) (w 0x18c4bc82750fee 0x25ba031c9710632 0x18c098c96d0002 0xabc21a40638206)) (q (w 0x18e031827684eb 0x4e07a84ed0025 0x1aba07ac25f220d 0x97e120824913e6) (w 0x14a2157c1f70c6d 0x20443b98f271c2e 0x107a22fc7af101e 0x2594647877d06aa))))) (q (q (q (q (w 0x106c21e85fb09c6 0x1c043cb88171486 0x250220fc7af0f82 0xc5c4f982db011a) (w 0x1284230c97311b2 0x25e42be8e390c42 0xc24000896f083e 0x107c0dc446592d6)) (q (w 0x11962328062883f 0x25ac4bc8e3908c1 0x11940f38309083e 0x10f2031c18b00c6) (w 0x1ebc38081ff0836 0x18c0dd41ff902e 0x34114894080c7 0x44c31b8353058a))) (q (q (w 0x27cc3cd8963062e 0x25a4031896c86a7 0x107e24885d080c7 0xe3a031c06312e1) (w 0x1d221c7c53d1032 0x1e8c72881ed0fa2 0xe3e1c7897883db 0x18c010896f0376)) (q (w 0x8a6114816888c3 0x119629e811320ce 0xebc62588b906d9 0x2cf407689f30f36) (w 0x2ed42c588c112e6 0x25dc4ba8c651222 0xc644ed84650f9a 0x118603185f108c2)))) (q (q (q (w 0x34405080b70879 0x11840dd4047808e 0x286031802112de 0xebc35a8c4b0cad) (w 0x230459e836d01da 0x244c4f9879b0b16 0xe3c0668465130a 0x17c44c488f713b6)) (q (w 0x1e6c03740b78686 0x3c4c2865d13e6 0x14f41c783cf019a 0xcbc4c488f713b6) (w 0x2841328343016e 0x25b44b5831900c6 0x2f9c38e843c80df 0x17c440e853d0516))) (q (q (w 0x216c0dd806300de 0x318a031c96d00c6 0xabc10c406f90a6 0x18e03189688143) (w 0xd8c05bc2cd1cad 0x2442132c81b17ee 0x24ac24f87cf1476 0x3424132897112ee)) (q (w 0xa2e4b5806312f2 0x1d4c3a482f30fad 0xf9420c803b0cce 0x107c2e388a10c56) (w 0x15f424f8bbb0572 0x1e143d1897112ee 0x3fe07f89e88077 0x24aa01dc03b000d)))))) (q (q (q (q (q (w 0x24443fb8381038e 0x25ac01d8974838f 0x40c00380ff038e 0xb34160803c8077) (w 0xa2a01ec3a30552 0xee13b80630076 0x206c22d83d50879 0xb341608218838f)) (q (w 0x25ca10cc38d0746 0x25e45fa8ab71d52 0x207c5fb8007074a 0xa2c20889788517) (w 0x207c16c8bf70f9e 0x25c44b580630076 0x1c07f89108517 0xec40f82d917ee))) (q (q (w 0x25e2145c28b00c6 0x7fe47a830d03fe 0xabe1c6860508bd 0x117c1c382d112e5) (w 0x36a469185c1091e 0x7745d542d1903e 0x23d416881e303aa 0xabc10987f71c72)) (q (w 0xa2c2a881ff103e 0x25c44b580630076 0x208416482128077 0x1e5c1a6897283ff) (w 0x1f042c98ab718ea 0xa2e410897912ea 0x370405bc0b70759 0x7b422942af9042)))) (q (q (q (w 0x3dc2c581db02aa 0x2364488895100da 0x23d43d1878512ee 0x300414582af12ea) (w 0x2084164810303fe 0x19e0338bf880db 0x25ac031806d0075 0xec0c1821280db)) (q (w 0xa24120415580c6 0xe941228c530536 0xabc1ac81f71802 0x18c16c8821000e) (w 0x17c40368be102aa 0x34d201dc0630076 0xb048278b0f0dca 0x18e1d182a9059a))) (q (q (w 0x201dc03b12d9 0x25b401d896f0316 0xb041c386788077 0x1b64108bf7059a) (w 0x6ea0aac4951c21 0x60e18c803b16de 0x4ec20081fd001d 0x7dc20241db8282)) (q (w 0x60e0c1896883db 0x24c29f81db02cd 0x40c1896e83b7 0x319411889108307) (w 0xebc3bc86b283ff 0x1ad43cd86530ca2 0x108c13886e08463 0xca41b28651078a))))) (q (q (q (q (w 0x65a122c79b13e6 0xec0c1867b03b6 0x1fe20edc3110632 0x25a2144c57d1676) (w 0xebc20541db83b6 0xb461a0828b967a 0x26b2179c9d90305 0xd4c0dd434d8cfe)) (q (w 0xb144a0438fa08a 0x60c18c838e87ab 0x92c1a6438f85e6 0xa2a125c0d70e32) (w 0xee417382ff065e 0x24c4b889410f22 0x6ec3cd89f312f2 0xe3c12590450cf6))) (q (q (w 0x60c18c803b05e6 0x76c437896903b6 0x164200418392da 0x2b141f340598166) (w 0x76e29f809315ae 0x2034160829f0491 0x206c3e08ab7109e 0x9ac6dc8a788497)) (q (w 0x1704218842f0796 0x1e44310861d091e 0xca43d7824b0a7e 0x9ae0c1803b0126) (w 0x425c16b802900a5 0x19ac2ba816902ce 0x76c125897104d6 0x24c3d7853f1722)))) (q (q (q (w 0x4c401d81830652 0xa64ba89770d06 0x206c68785c11a01 0x74c4bc84d10c3a) (w 0x1f3c49580ff1606 0x14fc5c8891112e2 0xec0c181db0126 0xa6014822d0262)) (q (w 0x208401082c912dd 0x10f2014c1830052 0x2e243c9814f0386 0x276409840539036) (w 0xa60148212829f 0x14a116c2d70745 0x343c3d9405398ea 0x9143bd83c514f2))) (q (q (w 0x29d417f83651422 0x27cc1948dc1184e 0x2444a0424b8f36 0x36c40a8426b85ae) (w 0x54472688d882a3 0xcbc11841518f22 0x162c07b885d0463 0x246c47f8073137a)) (q (w 0x14c125826b02a2 0xec4bb832913e6 0x1ce0c18029000e 0x116c63a87971791) (w 0x8620a8c81b0f82 0x3b43fc42199b82 0x25cc2138bd10eaa 0x25e4125c57d160a)))))))) (q (q (q (q (q (q (q (w 0x5444b8802912ee 0x27640c1802900e6 0xa4410820c8053 0x25b40a781830076) (w 0x1ce2c08cd08053 0x7ec21e85fb1009 0x39416c8f590782 0xea20a7c7af103e)) (q (w 0x25cc310848f1b4a 0x7ac0e9814f208a 0x2fd448887cf1256 0x2fdc541853f1282) (w 0x39447a89710126 0xa440f82d90076 0x149a0a7c7870306 0x2fdc4a08bf5018e))) (q (q (w 0x23d44b8876d0126 0x53c4b782ed01ae 0x207c16c803b01ca 0x35e18681830052) (w 0xec06b800910b5 0x25b40c18029103e 0x151c3b582a08013 0x2f7201dc0e50126)) (q (w 0x260c180290012 0xd2c1b383cb0191 0xa6255822307ee 0x384c1028a550879) (w 0xfdc1a580930a7e 0x139469c800e81af 0xfdc09b8c511a4e 0x7ba09bc53b0c12)))) (q (q (q (w 0xcac29f86c11c26 0x1ddc1fb86fd0d42 0x162471d414f9ade 0x17c476b8771025a) (w 0x13d20c1c061103a 0x25e41328bf50f9e 0x7be18c8785164a 0x82c85183830749)) (q (w 0x7bc24f881b156e 0x25dc4b581e912f2 0x7be4b883190012 0x15f4582829512e5) (w 0x14940b3420592d6 0x8e458788150a36 0x602106c3a3059a 0x15f41c3838d0196))) (q (q (w 0x8320c0c009064e 0x19c43378221178a 0x2f1401e420d8f5a 0xc9c0c0820d0e12) (w 0x3fc48882050c72 0x25ac0f48277093e 0xc6400487ad12ee 0xf64b881ef0afa)) (q (w 0x70c2fd859f0b6d 0x82c3c9825516b2 0x84a0c0c81b03e6 0xf6004803d01ae) (w 0xf40e1c2ed12dd 0xb5c73a88d883df 0x39d20f9c5cd0492 0x32c1c342058b9a))))) (q (q (q (q (w 0x2f1410288d9045a 0x32e0d481f30442 0x9645e28d03001d 0xb0410083fb161e) (w 0x9240598675059a 0x3a0f9c6390f5a 0x303418a82eb080e 0xb341198b0f04b2)) (q (w 0x88c1108bc50746 0x32c1c0892b03e6 0xa22065c0930fee 0x32840658bf5018e) (w 0x4c43f3857d0cf6 0x1e14004897112de 0x7bc3e6803d0632 0x38c21e403d8426))) (q (q (w 0x32e37e881f02c2 0x186c3da85c10ac9 0x1ad44bc857d0fa6 0x223c39e8aff091e) (w 0x207c37e832b12e2 0x1e14004803d05b2 0x35c156403d8632 0x84c071c821047e)) (q (w 0x2418c803d10b6 0x4de1a58136807b 0x7be482869311f1 0x7dc11b8961001d) (w 0x110c1e789ed05ce 0xda4089823b1766 0x7ce01e80090252 0x3c12c87092125)))) (q (q (q (w 0xf3c4f682e703ee 0x44c11d8bb30886 0x7cc09487ad06d2 0x9dc01e800912f2) (w 0x35e06b8dac8253 0x25ca094c0090252 0x25c44b581f39c72 0x115c7a98f6a840b)) (q (w 0x1e6c32886550dee 0x82e31c832713e6 0xf400487cd040a 0xebc41d41298252) (w 0x1e6c32886550d6a 0x4a2102c63913e6 0x10f206bc00901ae 0x1c0440b841b02c2))) (q (q (w 0x96417383028253 0x27cc3cd82150dee 0x5861958639166e 0x53c4b8896b03e6) (w 0x1eb437e812912f2 0x36b4004803d01ae 0x4a617382fe81af 0x53e03f808b001d)) (q (w 0x27e04f82cf01a5 0x9220f9c3270409 0x81619582c50442 0x4c20e1c0d70385) (w 0x15f40f9820d9942 0x35c01e80090386 0x38e44d6423392e2 0x15f40f980bd1322)))))) (q (q (q (q (q (w 0x4c205ec009007a 0x17046d142379952 0xaac4958b710142 0x7b410282590afa) (w 0xcac37e87ad0126 0x2405e896f0376 0x70c11980d7007a 0x3daa05ec97112d2)) (q (w 0x195437b845715d6 0xc9c4f9879b0ca2 0x1c13b40d78c72 0x25e20e1c03d017a) (w 0x60605e80090302 0xf40c0815112f1 0x115c3d94151817a 0x194432a82451da6))) (q (q (w 0xd2c31c89f30f36 0x3284125418187ee 0x25dc0a887cd0302 0x546004803d0386) (w 0x1bf41958b930195 0x25c2065c2d9103e 0x2405e80cb02a2 0x6060dc897882a3)) (q (w 0x80c13882e9029d 0x194432a84570dc2 0xd2c31c89f30f36 0x70c0c087cd041a) (w 0x544004803d017a 0x2f601e80bd17ba 0x20643cb884900dd 0x25e4037c5f10f5a)))) (q (q (q (w 0x546004803d017a 0x2f403781370415 0x11920dcc009007a 0x21ea0e1c5f113b6) (w 0x7c442f80f105f6 0xcfc1f882d30032 0x161c0e188f51af6 0x25cc66c81ff0d76)) (q (w 0x25a4592896b160a 0x4dc037903b12ee 0x2405e803d0372 0x2f4010896f02a2) (w 0xcac0c1885a8033 0x6605e80090032 0x25ac4888ccd12e5 0x1bc06b897911ea))) (q (q (w 0xabc42d823f026e 0x2f400c80071042 0x664b68009007a 0xe4405c82c3054d) (w 0x3d4a01ec7090442 0xc2c00c406f88ae 0x1c6178018817b 0x1c61740bd817a)) (q (w 0x6405e8c1681e3 0x89c5e38cd88033 0x36041c9880a817b 0x1bda09bc77505ce) (w 0x38145954151984e 0x3bc61741839b82 0x70e07789688373 0x7fe5b982690fa5))))) (q (q (q (q (w 0x80e4c280071201 0x207403082670879 0x51478d40618dfa 0x1dc041800e828b) (w 0x1a2409e852880ef 0x14dc26e87af1e32 0x3c03f84288107 0x2a3c2d7820714f2)) (q (w 0x14dc26e8de1121e 0x31e209ec43d0786 0x1ebc62e87010c16 0x3c1eb8168841b) (w 0x14e40358f0707be 0x65c3ce84dd0f5e 0xd0c4b480190612 0x42ec02a8532844f))) (q (q (w 0x8e640d8d008467 0x14e42b081330811 0x4ec1b88168848b 0x4cc2968c830497) (w 0x13743d788f50a72 0xe1c5ae42558032 0x97a132c2cd0582 0x13620490bb009a)) (q (w 0x14cc119804904bd 0x13342464233809a 0x97c15482d7209e 0x14cc02a804f0092) (w 0x6426e87af07fe 0x20840c640498206 0x97e1868254831b 0x25e2133c34304a9)))) (q (q (q (w 0x2392144c2670472 0x455c02981c709ee 0x1ebc00c87f712f2 0x97c12a82890876) (w 0x13dc3fa41c784ce 0x206c11c8c6311ca 0x1e7426e87af00a6 0x8e6705891080a7)) (q (w 0x13743d782650466 0x15b4133825f0032 0x9540ea86210b0a 0xa2402482388513) (w 0x754310856d0b0a 0x97c0c6825509ba 0x71c24f801904ce 0x27cc56789368513))) (q (q (w 0x29dc181832f03d6 0xa563ce810f05d2 0x99402682331095 0xa8600c84dd0f5e) (w 0xd64155c3871a69 0x14cc7b588b50906 0x3c0a3812303fa 0xa2414a82a10092)) (q (w 0x52c08184dd0f5e 0x99c12f818d04aa 0x26da0a3c1c70032 0xcbc0f589f3159e) (w 0x43c1748a770606 0x51c4b842558f3a 0x51e00c8267031a 0x1ad40138c6b0d5d))))))) (q (q (q (q (q (q (w 0xa7c38f82410486 0x312c67988150dca 0x48c0fe8f6b116a 0x8cc2998143001e) (w 0x13743d78265009a 0xe3400c879d0206 0x362c6c18b30804f 0x33ca026c79d07b6)) (q (w 0x7f46fb88b5108e 0x14cc0a1800f0246 0x9c02489e3009a 0x40c26e87af093e) (w 0x86400c8053031a 0x126133825f028e 0x3dac5fe80771885 0x128c09181fd11c2))) (q (q (w 0x8cc013800f091e 0x63426e87af04ca 0xcbc12840278032 0x48c1d78dfd07a2) (w 0x5144f1800f1c6a 0x71c0248255004e 0x13743d781470432 0x14c0c6879d0206)) (q (w 0x25dc00c826704be 0x25c488402792d6 0xd40ed8049960a 0x71c186801911ea) (w 0x640928971004e 0x2804109404d804e 0x1f1c31d83f480a7 0x378409e84b914f2)))) (q (q (q (w 0x3c1c294804d0f3a 0x49429b8c250106 0x6426e87af004e 0xca41008940804f) (w 0x294475c404d8116 0x137429c8dbb1e02 0x206c22340838f2a 0x244406387dc8117)) (q (w 0x22c3c38979160a 0x36ec0438ad704ae 0x25c400c8539004e 0x36ea09ec2130632) (w 0xcec4b941458a72 0xebc4bc8969160a 0x95c21e859509fe 0x9f46dd8d070232))) (q (q (w 0x14d4546865d01c6 0x6409e802709ba 0x38400740e38426 0x40ec0d88257087a) (w 0x14d432e8a8d01c6 0x36cc26e8509027a 0x902070c019004e 0x3872071c2a900ba)) (q (w 0x14e46dd813703fa 0x20c41787af1402 0x640708027032e 0x35cc52682028107) (w 0x4842d781eb13e6 0x24141cb879d019e 0x3bc0414119800e 0x4de1a1808381c2))))) (q (q (q (q (w 0x22646c683ef15bd 0x15b42c288a11222 0xd3c0aa8b0700e6 0xdc0ea849f0a12) (w 0x8e209ec0190cb6 0x4f4310856d0b0a 0x25e4495849f03aa 0x6426e896b12e2)) (q (w 0x88c2018530827b 0x382c0fb830113da 0x33c6e081210b5e 0xaaa0a3c79d09ba) (w 0x51c0fb80510e0e 0x640678dc10242 0x4f2028c0e1004e 0x22c07080831b66))) (q (q (w 0x25dc09b8019004e 0x51e87685e6827b 0x15542b685831ae6 0x362c0ee8e490c42) (w 0x1e743fb85091246 0x24a20aac49f0032 0x18840398555028e 0x33ca039c49f1c92)) (q (w 0x78c03188d3007a 0x127c0aa8bdb00e6 0x22c07087f70a12 0x3c3c1c681a900a2) (w 0x1ebc00c84dd004e 0xf467983a280c7 0x2452039c38d05ae 0x18c5a2899b17b6)))) (q (q (q (w 0x14400c808b1b66 0x25c401380e100e6 0x18e09b813d0106 0x26644e790371241) (w 0x1cc03188e71376 0x4dc0458051027a 0x38400c80271b66 0x1974546845c80a3)) (q (w 0x18e3ce84dd0a6a 0x3c039c22320e5 0x34143e38c3305d2 0x27cc31c85890caa) (w 0x14433d903b04ae 0x36cc070879d00c6 0x6426e87af004e 0x29e454c8dde804f))) (q (q (w 0x309429b822502ee 0x18e184891280a3 0x20e40f82d917ed 0x94055408b804e) (w 0x32dc3ec8437011a 0x1584099824511b2 0x244410990370a72 0x25e43d7880512d6)) (q (w 0x64013820d0116 0x84a012c01900a6 0x42e40fc8a790276 0x9429b8d430a52) (w 0xc64402897104a6 0x6401384dd0f5e 0x9c0658318804b 0x139c6cc4025804a)))))) (q (q (q (q (q (w 0x362c028841d05d2 0x3c1c294863b14f2 0x1ebc29b82b71bc2 0x89c3ce820d09ba) (w 0x14e00c8027004a 0x14c40f8c711009 0x14e01280270f5e 0x344403583df0451)) (q (w 0x65a045c4dd0a72 0x36cc013808b0196 0x14c06583430032 0x18ca012c027004a) (w 0x640138025103a 0x9e3cc82f0804b 0x92029c30b0049 0xc4c02980ef185e))) (q (q (w 0x110403e4025804a 0x10943e08a5100a7 0x14e44b489791036 0x6426e82130612) (w 0x14a03ec0250c02 0x1f0462e85ad1036 0x32040b4405389ba 0x2a1c6d6408b928e)) (q (w 0x17ec21e845b0b5a 0x25e400c80250c02 0x2a444b8407d80fa 0x2a2055c0250be2) (w 0x2364488808d023e 0x14e405581d703a6 0x35d44bb88f5093e 0x17c400c87f712e2)))) (q (q (q (w 0x2ae01285fb0c02 0x14e4864811f1585 0x19ac046808a8197 0xc34055408b8a72) (w 0x22c6e389108157 0x23d429c813317ee 0x25c430285c10032 0x1f418680250be2)) (q (w 0xc64055881f05b2 0x14e40358efe8157 0x36b4070c79d09ba 0x18042fd843d0156) (w 0x23b2077c019004a 0x7bc72481d30232 0x18142e0890511de 0x10f4070807d081a))) (q (q (w 0x2ac01286010bf6 0x251208cc0ef0032 0x4640ea80250b82 0x4842d789f8823f) (w 0x78c14a890b11aa 0x8bc49d8e4903ba 0x18142e08119023e 0x9430085fb087a)) (q (w 0x2ac00c807d081a 0x1f605580ef17ba 0x2ae01285f112e1 0x3be185807d80fa) (w 0x10f407780e111e9 0x6401286010bf6 0x23e203ec07d0626 0x326a077c9071e32))))) (q (q (q (q (w 0xbba08cc0e50126 0x47e0a490810a4a 0x3bc29c805312f1 0x18042fd843d0032) (w 0x371a029c07d004a 0x4cc06589150b82 0x9430085fb0a72 0x3a077c07d0032)) (q (w 0xf0c0498947023e 0x14e409980cb01de 0x17ec21e85f10032 0x84c3e680250c02) (w 0x14e185831900a6 0x6bc48981d31259 0x4cc065808a81df 0x14421440cb8a72))) (q (q (w 0x234447680910976 0x75c0e985370786 0x10f406588ef11f2 0x181400c80530616) (w 0x1f401286010bf6 0x29e41038d8480a3 0x2a3c48781211b16 0x378478c83c31dfe)) (q (w 0x38447c80538a6e 0x13743d780510f3a 0x17ec21e85f10032 0xc3403e80250c02) (w 0x14c03e896a80a3 0x13743d780510f3a 0x17ec21e85f10032 0x9605580250c02)))) (q (q (q (w 0x262c2e98af71259 0x18440128591131a 0x15f458340518612 0x144184897f1312) (w 0x2bdc127897a80a3 0x25dc0128e4912f2 0xaa4588893080a7 0x15f44d481df0ba6)) (q (w 0x20ac24f8e490c42 0x368203ec6110f9a 0x2edc055c95314a6 0x274417a857d0f6e) (w 0x14c52d807d134a 0x14e0288553004a 0x30a065c02512f5 0x5cc7878a47034a))) (q (q (w 0x17042b6824f027e 0x127c0658e490c42 0x47e3d884e30876 0x6d40d980db02d9) (w 0x8b45ba8373015a 0xc8c42c808d05ae 0x319c131861f086a 0x1e8449d85d309f2)) (q (w 0x273c4e8836315ee 0x1844012811f134a 0x1440c385530876 0x348c4d440ad80a6) (w 0x3e1c13c40db804a 0x24c409f81731e1e 0x17042e9856d0afa 0x127c06d8e490c42))))))))) (q (q (q (q (q (q (q (q (w 0xc8a06dc7b109c6 0x6ac49d862117fe 0x36c4d289d10afa 0x14c05687cd1056) (w 0x146308802500a2 0x346a029c57f00c5 0x245c14382b51a5a 0x77c4bf89a3183a)) (q (w 0x392401f85cf00a6 0xfe82f849f0c42 0x1a2029c3571351 0xed4339806707ca) (w 0x413c1308f25057e 0x21e400986e70bee 0x98c2bf900f123e 0x383c5e54063893e))) (q (q (w 0x3e54365886d0ce6 0xa1c28682610b06 0x77c4d18c1d122e 0xe5c02985cf00c6) (w 0x127c7248621007e 0x22fc310403fa0be 0x944bb849f007e 0x14c310403f8aa6)) (q (w 0x80437b4063804a 0x42c419386390f26 0x127c2bf8b3f123a 0x3c1ed896d0f22) (w 0x3c3c0bd853306e2 0x1e44555824f027e 0x392431085c10ada 0x1ec4271849f00c6)))) (q (q (q (w 0xfe0288977007e 0x23bc4838af711d9 0x18842e9857d0afe 0x2424482849f1c92) (w 0x10ec264803f11f6 0x8aa01fc611004a 0x143479286b50636 0x24b44c3813f0dce)) (q (w 0x1844012882d1316 0x93c7244051893e 0x31f40ca81c480c7 0x3c18380bf099a) (w 0x19641b890b10222 0x4c0288063027e 0x15f42bd900f0612 0x15542e084630c22))) (q (q (w 0x188406585d30ada 0x1460128e49093e 0xc2409a807d12fd 0x14460e850d0896) (w 0x392431085550196 0x127c0c38463004a 0x19bc193897280a3 0x14cc79287770dca)) (q (w 0x93c009813f0456 0x127c2be83a10af6 0x25b42aa85c10f62 0xff472486210196) (w 0x84c24f846300a2 0x14c583405192ee 0x1882033c02513a2 0x1f624f80698f9e))))) (q (q (q (q (w 0x2ec4c482d701a1 0xc8c49d8309011a 0x15fc3108b7d091e 0x1f44d289051242) (w 0xfc21e805100ce 0x3c9201fc30d12d6 0x14637385f701e6 0xdc3d0849f12ea)) (q (w 0xdc421f90b11f0e 0xdc7c340ad8cb2 0xfb4171815f06d6 0x8ac1db84eb1e4a) (w 0x2b432d87b1175a 0x18c09f865906e2 0x37242b685c10a12 0x15f46e5889910d2))) (q (q (w 0x10d424f86210026 0x39242e7843f0b8a 0xfc06582130f0e 0x18e4b5897712da) (w 0x3c7a056cb550c41 0x28e05180b918b2 0x262416b80d301a2 0xc8c49d8309011a)) (q (w 0x18845be89cf091e 0x2414490857f01fe 0xfc033807d134a 0x34a033c30d00c6) (w 0x25f416b8b750146 0xc8c497808d0612 0x18844cd85d3091e 0x61447c80ff169a)))) (q (q (q (w 0x263c4ce830d122a 0xfc21b806300ce 0x103a01fc611004a 0xc24031c98d1ad2) (w 0x1c5c310857d13a6 0x3e1c0af4067804a 0x171c450862b006e 0x2ec2a9843c80fb)) (q (w 0x2b1403e893f00ea 0x130406980d10136 0x184c475808d05b6 0x19c24784a10922) (w 0x19e13180250a12 0xc244e9871700c5 0x1874250849105aa 0x26a448480670c3e))) (q (q (w 0x18e01f8717004a 0x25e4033c825081d 0x15f4184896900eb 0x4140bc407d8c42) (w 0x27c70682cb04b2 0x24b446d808d05b6 0x1d540558074813f 0x1e1c38b8ea909e2)) (q (w 0x26c60d40758b9e 0x42c40af88d5158a 0x5bc2da80c28147 0xdc446a8ac50cb2) (w 0x3b4051808d010e 0xc2404f806700ea 0x18446e5862b006e 0x173c2e0826319fe)))))) (q (q (q (q (q (w 0x1f42508613091e 0x18c01f82130ba6 0x66c6b083ac80eb 0x306c04d8ac502be) (w 0xb6403388e9011a 0x123c4b4807d8e2e 0x2884321409b8c3e 0x1ad44808373076a)) (q (w 0xd8c7ce8a691762 0x23dc4688907104a 0x15b416a83090136 0x187c30e84a10922) (w 0x1e8401f871700ea 0x342031c78700c6 0x18c4b64075974a 0x1d6260807480c7))) (q (q (w 0x18e4b5830d00c5 0x26e18c83611255 0x173c3db82f50155 0x26c4bc409f8b8a) (w 0x2b4309809f0ba6 0x18c06582630e2e 0x2dec1d6409b807e 0x27e41280d1082e)) (q (w 0x244c491808d05b6 0x124416a88ed11a6 0x1874184848f0942 0x1c5c04d861f169a) (w 0x26e1868063007e 0x174c4988361193d 0x944d48acd134e 0x27c4bf40a3922e)))) (q (q (q (w 0x237c04682db0612 0x28c30f848f0942 0x944d48acd134e 0xfc04d83e3122e) (w 0xd844be409b80c6 0x266c2e9892f0612 0x267448a80ff169a 0xfc031809b131e)) (q (w 0x12d403a403f804a 0x27fa031c2db0982 0x1e1c07681050222 0x195407a8a0680eb) (w 0x18e453883270026 0x1bbc4ba900f0f26 0x200c55884bf12e6 0x11341b987510082))) (q (q (w 0x23416b88b7045a 0x25dc59084f911b2 0x25a4495897908de 0x15b43d081870f0e) (w 0x18642bd856f0afa 0x424a009c03f0c2a 0x3c9431c83270dca 0x2eb43d883b5164a)) (q (w 0x142401b805112ea 0x68c0b783708083 0x22640204051a162 0x15f480788a110da) (w 0x12020c57b0ade 0x3e1c02084bf0dda 0x25e4237897700a2 0x15b43d0818712d2))))) (q (q (q (q (w 0x186418480130afa 0x1db2002c03f0196 0x14184896900ce 0x3ac3b78532800b) (w 0x1064272816f07b6 0x42c409f805d06e2 0x170430b85d31256 0xb64149807c8027)) (q (w 0x123c250847112d2 0x2edc03a80130c36 0xc2401f80050196 0x25b4186896b11ea) (w 0x18e41938a60800b 0x1b9c19a897505ee 0x1e4c4bb8f251bd6 0xec459283611b92))) (q (q (w 0x25e43ad8755075e 0x3fc5818a3d1d52 0x24445fa892b12d2 0x173c3c387a112d6) (w 0x185430b85d30b8a 0xfc00283090196 0x127c1b089768027 0x74c30d89791256)) (q (w 0x24443e7896901fe 0x14184801312d6 0x194a002c96d007e 0x1b440fd817507a6) (w 0x27842e9892b1e3e 0x8545e283a306e6 0x19c3d8863912f2 0x7a40c5896905b2)))) (q (q (q (w 0x143d0867b1952 0x722009c0cb0612 0x2b344b489791ac2 0x7a40c589110d26) (w 0xc24065896b1952 0x308a002c0050026 0xc9c32840138eea 0x1054227843c807f)) (q (w 0x23ea020c823155a 0x284c4d440519542 0x1d63d88f0e80cf 0x1f62f485ef1ac9) (w 0x14f40998099214d 0x14f4414807a8137 0x13940a1853280f7 0x194c57c86e0813f))) (q (q (w 0x3752026c329009a 0x4241b840a387ee 0x2ae09f816715c2 0x922056c53d1e81) (w 0x84407140b98446 0x2c441668a7a8177 0x17bc71e807c817f 0x3c0a08efa80fb)) (q (w 0x4fc2f981ca8187 0x90c5a3894081a3 0x18e43cc803e81a7 0x2fc1608bc4807f) (w 0x1dc415240db9622 0x2bc2071c7ad0f96 0x1c9439181b70dd2 0x3ce5dc838681d7))))))) (q (q (q (q (q (q (w 0x9041248327041d 0x8b45e2835f0442 0xd7c28a40f585ae 0x138408685050342) (w 0x1514519410582de 0x3fac138873c821b 0x44640f82d90dfa 0x18a08fc37102bd)) (q (w 0x320c0b44063811a 0x3c8c6418162826b 0xdc45eb8240826f 0xe1a084c1091906) (w 0xeac1d6810904e6 0x20840a941098a86 0x175c0b58e6c827b 0x80464e804c8287))) (q (q (w 0xea026c3290796 0xb34370403b9052 0x10f20a3c9410ca2 0x20447a4149895e) (w 0x38b43b88c3e8103 0x5b625b800e82ab 0x5be2e185c90149 0x25620b9c4a70c35)) (q (w 0x35e43cf41758ae2 0x224c44a8d4f05fa 0x54450889d01d6 0x1ec44ba40eb8832) (w 0x198c022866482ef 0x25d401f8972808b 0x32e065896e82f3 0x6164e68025135d)))) (q (q (q (w 0x19c426789c52071 0x65618b8454831b 0x33f46e48b231139 0x11241b6419b831e) (w 0x68624b85810826 0x18240d1cfa51921 0x442a0d7c34b034b 0x5220d8c3270c72)) (q (w 0x643ed41498976 0x25bc01080a68367 0x21400740a78d0a 0x11a0dbc2dd1732) (w 0x3384042800f00f2 0x944ce40478292 0x9448c40799322 0x644d44085924a))) (q (q (w 0x6de26281b68293 0x18ba0e2c3291de5 0x349c5b541c78b02 0x5663d081588393) (w 0x25b20e5c2d91571 0x3a0ebc96f024a 0x377c301811d1ba6 0x140c2cd8a510792)) (q (w 0x1e5426e85371152 0x18241fb81c883b7 0x7262f9853b0696 0xfa207ec4d301f9) (w 0x1ec414281ad09ca 0xe544b841ad8a76 0x84c049867b12de 0x4946938de483df))))) (q (q (q (q (w 0x26c44dd83f70c12 0x10340498a2b03de 0x25d4654867b0426 0xeac1c283ac83df) (w 0x84c16c88290112 0x4b60968ed683f3 0x20a41d58b630759 0x25a40fdca6f05b2)) (q (w 0x85401282130612 0x1f2100c7b10c72 0x1f612b81450bd2 0x7bc4b8820112ed) (w 0x6920a2c97512de 0x329c64989ad0126 0x1a2c38b867b0426 0xdc456b800e834b))) (q (q (w 0x7be1f3813b0282 0x6944b7802912d5 0x69610981450d26 0x194017804d1089) (w 0x40c0498aa70612 0x6944dc89af1382 0x1c5c349868b1456 0x2c2026c213028a)) (q (w 0x20a404c83ad0872 0x24c1ca406585b2 0x316c1d640b18656 0x1ec16c882903f6) (w 0x1f3418c8213004a 0x25e40178968828b 0xc240a28213034b 0x24c1a581a2828b)))) (q (q (q (w 0x25bc0a289768347 0x18cc1a38c2c828b 0x1ec41489cb123e 0x27241848987005e) (w 0x25bc1098145030a 0x18240d1407b92e2 0x26c2d29008828b 0x24444b68d2509ba)) (q (w 0x6944b982bb02b2 0x84c29e807b028a 0x3a04dc30912de 0x307409d81410132) (w 0xd1437783bb07ce 0x1c84837891f066e 0x14f438b835118aa 0x272c35b87b70f42))) (q (q (w 0x27044c38213005e 0x1ec02683090136 0xbe4b880cb12de 0x13625885f50259) (w 0x25b407f81ef1221 0x1ee109853d034a 0x1ea04dc1ef0425 0x25bc017807d0612)) (q (w 0xbe4b889750426 0x1fdc4b8806512d1 0xc2444289770426 0x4da032c02f0a12) (w 0x150c49580991412 0x88c1be407b8426 0x25a404c902b1906 0x6a400f80930696)))))) (q (q (q (q (q (w 0xc24109897100f6 0x14244428065005e 0x4645864065805e 0x32a440e86fd0986) (w 0xcac109854312f6 0x20840e7407d9942 0x524109896912f6 0xb5c5cd88d881ff)) (q (w 0x25ac32081090552 0x2084582813d018e 0x6044bd897300da 0x1f407f897712d2) (w 0x5242a180030a12 0xbc4b8802100ca 0x2da010c3090426 0x7e418c40659042))) (q (q (w 0x843cc8003063e 0x7a03ec02f12e2 0x25c403d89770352 0x8401a802f00fa) (w 0x134030407d8426 0x2fe446c404d903a 0x2632030c05d011a 0xc9c18f804d03f2)) (q (w 0x4dc109404d8f32 0x88c02b8674816f 0x8d47a9817880af 0x320c1518b412056) (w 0x1943d680b700ae 0xc9c31e896912f6 0xc2402685430c72 0xd44b8800300fa)))) (q (q (q (w 0x84c01785090042 0x25d40178509110a 0xd9c1e480c88043 0xbe1a583f716d2) (w 0x25ea026c32500c5 0x20c4bd40578222 0x5c487f812e80c7 0x1eb44bb81e91256)) (q (w 0x20ac1918259161e 0x8b415482c1059a 0x18441c083a3074e 0x8b2032c65b0042) (w 0x3a1446c856d01e6 0x17344b589771f6a 0x25ec032865b0042 0xc109811500c6))) (q (q (w 0x41408f40638632 0x38c3b185af0382 0x454152803d0182 0xe2c15387ad0426) (w 0x19638482c10442 0x23407a8b4302bd 0x24ac2e68fb511b2 0x14241c5896b00ca)) (q (w 0x84c08a865b0042 0xc640318bc512f6 0x123c51d892a80c7 0xb644bd888f1cd6) (w 0x19632d80210656 0x2c14641825715e5 0xb5c49580971986 0x188446c81d3011a))))) (q (q (q (q (w 0x25ac4bb849f206e 0x842c282130c22 0x24442c280650cb6 0x196c010831900c6) (w 0x43402b804880c7 0xd4049834b12d2 0x84109830900c6 0xc4bc80030cb6)) (q (w 0x344c09a40498196 0x172c3d08bee80af 0xb6432d80210092 0xe743a140638632) (w 0x422c2428479054e 0x81437f8221099e 0x14244888063178a 0x18e18c82d90656))) (q (q (w 0x24444bb80db003d 0x1fdc30880631056 0x196c01080490006 0x840248acd0632) (w 0x320c047401f8cb6 0x39142de892b1a26 0x1514049810d1222 0x1242e5801f081a)) (q (w 0x25e4109865b0042 0x151402b401f8006 0x18e00f896e80af 0x24ac722809b1221) (w 0x18c032c5390156 0x84c024865b0042 0xdc45b0894080fb 0x25dc09d832b05b2)))) (q (q (q (w 0x24445288e791df6 0x1e5478e85030a02 0x320c4bc896b1256 0x137409981770156) (w 0x8403e80630a72 0xc244b480490cb6 0xbc4b740498426 0x7e109801f0092)) (q (w 0x7c017c01912f5 0x8740218a928093 0x2bf44bc85cb0356 0x196c010864912da) (w 0x10e4b78049003e 0x2b5c3e78bf51479 0x37944b68367075e 0xa4049834b07ee))) (q (q (w 0x7c02180050a7e 0x7e109865b0042 0x39ac4888ab51255 0x412a021c2d90106) (w 0x144c61e86671a9a 0x1e343928d470ea6 0x3ac2248581002e 0x5d424f82991662)) (q (w 0x25d41f0804312ee 0x289200bc787003e 0x30ac2e0900b0ada 0x2dc063812b13e2) (w 0x5c4b8854300da 0x25d40c5897b12d6 0xc274801f1aa2 0x371a00bc2130632)))))))) (q (q (q (q (q (q (w 0x5c0c040438b9a 0x4f455a8970802f 0x4344bd892b1222 0xc6400b809300ae) (w 0x5e4b781810426 0xc1443385d510f9 0x253c1f086f110c6 0x172c4ba818b12d6)) (q (w 0x2e7403d4049803e 0x150c05b812b12d6 0x5c024802112e2 0x1ea024c1810426) (w 0x25c401d8977191a 0x15c08680390042 0x12404980170632 0x5e4b781810426))) (q (q (w 0x7c00b800912f5 0x7e00f89748013 0x7c4b680fd0261 0x221400480170b96) (w 0x264b78181002e 0x82405440178136 0x2d344b684dd0f2a 0x244449581d30ba6)) (q (w 0x14fc04980171722 0x24012897b0426 0x24ac05a8500803f 0x1e5478e8c830116) (w 0x14e426e81330156 0x25ec109801f000a 0x244200fc009004a 0x84c29f8017159a)))) (q (q (q (w 0x25e4004802512f6 0x1940024021803e 0x84c00f89790042 0x16004802512f6) (w 0x2da00fcb7d1255 0x14f409980991586 0x84c004800512e2 0x8441c896c8043)) (q (w 0x69400b87b71222 0x25ec00289710a7a 0x941098319072e 0x76a002c30b0012) (w 0x17545ea40099e32 0xc8406140178842 0xd403589f307be 0x141e684dd0a72))) (q (q (w 0x2a1c52880f10043 0x25ba01ac00512f2 0xd601a89790006 0x51c53b8ba7001d) (w 0x95c1b284571ea6 0x1ec431c8327007e 0xe600289f30f36 0xca41fc807f0859)) (q (w 0x141e384b90a6e 0x12641282168077 0xba407d87e11865 0x1cc5e14057800a) (w 0x1ec431c803f00ae 0x13744f9867b1f4e 0xb0412c4057800a 0x294427b811c80c7))))) (q (q (q (q (w 0x140878123001e 0x126002804880cb 0x4a039c03511e9 0x1e6c63a82ff1a2e) (w 0x7a03dc00513e6 0x32c03d856d00ca 0x15c15989110006 0x25ac24f8c751ed6)) (q (w 0x27cc02489770076 0xc9c849401f800a 0x7c37286e712ea 0x1dd40078c0b12e2) (w 0x38dc17f89770246 0x12453b8f6b184e 0x27cc065834318ea 0xd43cd80730626))) (q (q (w 0x60400289790006 0x9e0918026803f 0x27cc411831702a9 0x157c7aa4035800a) (w 0xc844b1843d001e 0x8429c8a87079a 0x144f9879b00d6 0x18ca010c00501c2)) (q (w 0x2b441b740579052 0x196002831706a6 0xcc120805502c9 0xdbc1e8826d001e) (w 0x2244b18a9f05ce 0x150c7b588cf0606 0x7c3e6879b00d6 0x1942039c00513e6)))) (q (q (q (w 0xcbc35a807b984e 0x20e002810080fb 0x1952045c0050865 0x1e6c193803f00de) (w 0x144f9801f0f9a 0x9041608cf280df 0x3c1c7d78fa91c6e 0x15e40a1408f800a)) (q (w 0x43c181409789b2 0x14067409985d2 0x114402c842a8137 0x9e00280268153) (w 0x51a04cc0050131 0x2f0c22b8e37174e 0xc9c01f806f06ca 0x26400f87cd0c72))) (q (q (w 0xfe002879b13e6 0x7fc055c4451b41 0x16145ed8cfd12a6 0x2d63db87811aee) (w 0x36842228b2721b1 0x1edc3c0895303fe 0x208460040b78d32 0x8447a40c1800a)) (q (w 0x20631e80808043 0x21b456e86870711 0x37a40c481c70ae2 0x172c55f8c410c3a) (w 0x224a061c7b70f02 0x10642b981a1002a 0x127c14c817507c2 0x1bc4bb81e912ea)))))) (q (q (q (w 0x25c4173832f00ca 0x1cc70e8f6b1896 0x13a431e806b000e 0x10344f9801f0f9a) (w 0x25bc04088f5000a 0x5600281b90042 0x16140ee8b070169 0x30ec2e280b68043)) (q (w 0x1434c807108ce 0x176c025800e80cb 0x82037c9410486 0x31fc04740218f42) (w 0x25dc01c800f12ea 0x25c429a8057004e 0x137401d896b0042 0x1f3431e80cb12de))) (w 0x24443cd8099003e 0x8600289f30136 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(1,16980287575),(2,53),(3,12953264180),(4,9335020892328396316820),(5,954825249919672345),(6,70124560519167615516966952),(8,436900845800923153),(9,1139540462862303411),(10,15369674776),(11,314467903544975824368878174252),(12,2089172),(13,702640713217089569),(15,15369674876),(16,8449568158588248326169),(18,2089175),(20,8523427204579470811176),(21,62129319895125),(22,689131016531509288),(23,1736830),(25,84121834545192),(26,9335137994716412084264),(30,9408879905323732836392),(31,8855477612802884509736),(32,76473450434700800018809047),(33,4612122915422146387997),(34,2393596711475411674330448575954984),(35,65893873629411914462412945),(36,76473450389659854130413608),(38,631422265675204855669281923112),(40,9298113859840010592280),(41,9371900838335818244189),(44,8560325187527941095464),(45,1098981673440272436),(48,46246467517099699746668584),(49,869296994543566888),(50,2576175538527196223834130785574937),(51,9372081013107238641757),(52,954848889419726880),(53,117108257234996),(54,1148541612990898216),(55,574473397090695084177883562024),(58,8523395679382683246727),(59,80274080735272),(60,109959619199048),(61,73753182904656190814584884),(62,73753035317157062825713716),(63,110510113611816),(65,4686035998007800365085),(66,85770363387932),(67,84121834528808),(68,1099002018432000153),(69,7859029134062751219859),(70,84122371432488),(72,110510650499112),(73,110511187370024),(75,562999987039100957),(76,134154714120339),(77,117110941712541),(78,2576175536109455283082613892792364),(79,9076798001593164488851),(80,77075441183528923494252584),(81,70126220946839223790018693),(82,2555860939762476901350322098241609),(83,16980295776),(84,4807505549764473005165738458153000),(85,33853944789827131770781740),(86,1013428127551135879),(87,15089787958355189424134),(88,72846304040971588737376296),(89,1044926384022028328),(92,8560329678481305690152),(93,738617279608315913),(94,73752924623181822760280149),(95,9445602263832137539624),(96,140202833617041),(97,314474553042857116494536704032),(98,8892235973167118614568),(101,1032278),(102,4612194980716322824244),(104,569520428118590073071000084633),(105,8560325174884228694056),(106,311998672964313385240023867417),(107,594281042772628935630511308840),(108,4685995465611154202649),(109,1153027618150522920),(114,132506789158952),(115,1843241),(116,314474552304838721562902642716),(119,864778000343506977),(123,562996686692261913),(124,628947897750361596845895565510),(128,38388006895679900590964765),(129,131956832010345),(131,84122639949876),(133,1080989267780247616),(134,959377232085852296),(135,117107988783156),(137,86321931657268),(139,84122639835188),(141,959370086669557812),(143,689133216293077032),(144,117108525670452),(145,117107988668468),(146,123709488275657),(148,1098981675722113076),(152,14363033704),(156,572022031244566587),(158,1148541614333436097),(164,14228111444),(166,508963389520404559),(167,110510717607976),(168,4949482416688061493138746183426100),(169,1153061707440627913),(171,1130522268155822230),(174,1031422181471461428),(176,609139345632466079588280598568),(182,604183655912936424537983074436),(183,2555860939762476932879918140325961),(185,55829847693030856421724327859720822817),(186,4612194978517702336585),(187,16577650790),(190,76473450452709699157786676),(192,1753212),(193,1031430428077113396),(194,126452293746774),(198,334877398289169072139296025474582815776776),(199,436891499951816733),(200,5460799257900634308660),(202,77380587593330981109792808),(203,12886147096),(205,14942434710188626018333),(206,4949435369221809484466168848490532),(207,38387970114798789575049263),(211,972861642219069480),(213,572025878663045151),(214,76775645023141756283838665),(215,8523409190180961189928),(216,9335115477818054836264),(217,139102583947390),(219,72845197092181188809998481),(220,3489996824),(221,12886147137),(222,8117540287063797243956),(223,1139543211977056444),(225,4295393304),(226,8707894644217054789672),(228,8523409190180961378344),(229,72846562326919316090921000),(235,123708547711060),(239,5152326320067437785970676999987248),(244,16107765865),(246,8892375573758436868136),(247,972895727549358120),(249,69823915254531130474790952),(250,9335137974922853712048),(251,95118829191208),(254,90718635196456),(257,1026875694917255192),(258,1085494515534463016),(261,623994323872435739229776412712),(269,1015895),(271,96218475716648),(272,127005338427432),(273,127004801294376),(278,869299194304798760),(280,574473395282612384192801513524),(283,125358688600264),(285,1139508572796952628),(286,128104984256552),(287,77380661380308377942892584),(288,792724804889280552),(289,1044931881714614312),(291,436900846740611104),(292,1044931881714384936),(293,7969961797885185130536),(294,9445872513899807907892),(301,88860106489297750485958662),(302,572019281996062765),(309,8560194579840212541480),(311,436896998315253785),(312,1067480666646577192),(314,34155475169369098644045873),(315,1080987070099947672),(317,9445818460806795747517),(319,4685981957011966451797),(325,70126146885093315647807548),(328,534854480019500388186961190964),(331,4686036001857030864941),(333,126456656355462),(345,139102516387892),(347,132506520821961),(348,563012081533165641),(349,572025879736918045),(350,77380144848943670346776751),(352,106114751782952),(354,132503030849576),(355,4686035998008269840409),(358,106114751766568),(360,574473395282684441786839474205),(363,106114751537192),(364,132504104607784),(365,132503030603816),(367,626470506219318860588716105780),(368,21103969179244887944011305021704863776),(370,4612194980717128065053),(371,12550823988),(372,12013690932),(374,8322211925),(380,626471412470813048267707555908),(383,1098981675118133300),(384,1098981675118002228),(385,1098976176620339252),(395,132506789388328),(398,1085491218207727668),(403,128108608659496),(404,128108474212392),(405,132506789404712),(409,563013732344012859),(417,1572889),(421,128108608430120),(423,563003285842427935),(425,8892362054164602585128),(426,139100906020916),(428,106115557072948),(429,9334921798840124416052),(430,1135037413527888044),(436,139100905775156),(438,68726725247036),(443,572024230469034015),(447,2576175540340363560794296261517342),(461,4169256928723025002513),(463,936843839980740648),(473,71938096867584744782872718),(476,132503634845736),(478,72845750562080487002808360),(479,8744279165676485885988),(487,846760851511083048),(490,8892375574859828232232),(492,4706083592785844875715963922743428),(501,21103786600415719838211137743304056838),(505,70126220906302428560302216),(512,8560325168284608544808),(522,9445872500154771898583),(545,1139500876215558196),(551,77380144799410672119767247),(556,8892393618947298459688),(563,4686036001855554265096),(565,69827377619015),(569,711638568502304853),(580,968358042658816132),(590,436895898266763281),(607,572019281593229374),(623,534854479244714619094097002597),(661,999917878962077846),(683,1144036915261579422),(715,626465670109739086860574162950),(721,633901773084934052332917293244),(725,1139544861244399773),(753,29017724957496355706208286),(763,4685981958661636489263),(766,122609976574111),(786,4612194982366664163396),(788,77380144799411771899814089),(793,1153054010859249877),(795,783716505653289012),(799,1013428127953821748),(800,534854477731978015660810477628),(803,999917878962077875),(825,572019281996062790),(860,21103786602893413748318751897244205088),(868,37480832969667857997201445),(885,1139543212379906212),(890,1157565304919687264),(891,604184865318429938479321612437),(893,38085258954455229361668140),(898,77380624270623805621510302),(919,74659729681894429093560372),(921,1139516820543406132),(932,54432000286740),(933,508962288800735305),(939,436895898602283028),(950,138552692973661),(968,1135023664799686749),(971,16980549684),(973,16443547700),(974,16443416628),(999,116558702321757),(1002,309521886338996907253506572333),(1011,131955758366920),(1025,69826371108926),(1050,37783101318059662709833774),(1051,3837377681477190885412),(1056,959351393092788276),(1057,7933050298088102748294),(1065,139103322218702),(1066,1153060608666992819),(1067,563009333828001883),(1074,3350821),(1090,14363033696),(1096,1153060604707446836),(1101,9445872510601273245819),(1106,37782363340203724858834988),(1107,3318097),(1109,572019281996062758),(1110,1013430326977044532),(1111,68725584339004),(1119,954848891298914397),(1182,4612140928723895877661),(1184,1044931881580167208),(1191,69827377872990),(1192,85772108210197),(1193,69827377856604),(1195,413510360870030341627469029449),(1201,1098968479300739124),(1237,314474553005990655443782287404),(1260,16108011625),(1269,4685900878472496381983),(1270,124807187431476),(1272,463922444504735766),(1273,125905154768936),(1284,87421443301508),(1285,135802303709236),(1286,1085491218207965359),(1288,8560320698774203703348),(1290,106115691282591),(1293,9371513496330056687701),(1294,15053106176229332672544),(1297,1148557007965921332),(1303,8006751703236677795904),(1311,436895897662758932),(1316,8191327264457543114887),(1317,119307279958088),(1320,139103053717710),(1324,1013427027905683604),(1331,84122639433780),(1334,69827176415294),(1336,3320765255823988736044),(1338,1098981673708707892),(1339,117110606028852),(1340,968384434159108228),(1343,9335178524913699397684),(1344,9445872513898734166068),(1355,1139543210634780829),(1357,572010485164548127),(1362,15053052124237509427229),(1363,8449622213886123122823),(1364,563012082002665501),(1368,572019281996005438),(1373,73752518749803148616515732),(1374,563017030409134125),(1396,139100905914420),(1398,1139534413736173620),(1401,716156463324659844),(1403,1139531116677685405),(1405,3984965149814021595204),(1417,508960090515251217),(1419,1245249),(1420,4949482416688577839808586030219349),(1421,633901471333153050184327233708),(1424,572019281592836113),(1426,125357748035653),(1436,103915527053364),(1446,436900846605959197),(1448,122602056810528),(1451,86867257270295),(1463,118210990121012),(1467,132506252427473),(1468,4169401060404647960605),(1473,968391031027605556),(1477,30528771529027799841030148),(1479,572025877991792671),(1485,508966136420106257),(1488,572010485164269593),(1495,4169432575156477435921),(1497,139098758209588),(1499,572010485164662857),(1504,9076770979995400183955),(1510,572025877857533981),(1515,118758464233607),(1518,140203907358772),(1526,9408969986661927780404),(1529,118757524684933),(1538,4612194978516493901849),(1539,69827377725500),(1540,572019282331623472),(1543,69827377741886),(1545,103363288014900),(1552,1040457422299799716),(1555,124807187562548),(1559,1572905),(1564,572025879736934494),(1567,9335137996365948010660),(1568,4612235521360111845453),(1572,995365343147057177),(1573,124805576818740),(1575,4990022472863264961660675262939144),(1586,138548934615101),(1587,436892599463444511),(1588,9298059818841827450941),(1594,139101174472756),(1602,4612194980715517452305),(1604,15302557813),(1612,139642339319839),(1616,16107995241),(1618,1026930676807311390),(1620,15302459497),(1636,4612172464368527310884),(1641,37782769240641387679481908),(1644,68726725238869),(1649,139104395730996),(1655,7932901679850289528979),(1656,968361341596360756),(1661,522470889196527684),(1662,572010485097168925),(1670,9335151503315935174844),(1673,972888031102181511),(1682,572025879736918076),(1685,564567156693471051244406808628),(1687,8117535783463565893684),(1688,563013731270271035),(1694,9445818447610508075117),(1695,33853243727977340482420752),(1696,8523395679932775022793),(1701,563007134804615245),(1706,35667149065323536305479753),(1707,35667149065323536439697440),(1708,950316152532951113),(1712,141295566585920),(1715,4686036009553343528991),(1723,4686022498754461556768),(1724,563007134804353069),(1732,572025878662856735),(1733,117107988676660),(1735,860257356004376670),(1737,468429892288651341),(1738,106114751266832),(1739,572022031244574779),(1740,5111771402567281864138860839272596),(1745,702630267856863297),(1747,56823682940962375174004788),(1750,1573016),(1755,604183655912936430039030988932),(1758,574473094970082794893888102536),(1760,106115556941876),(1762,572010485164277791),(1766,4612194982366664065072),(1773,37783101295547713162223684),(1775,981902929958609095),(1776,968391031362986036),(1782,959364588843016244),(1784,972888030699364404),(1785,8523395679932774531204),(1787,66498779337639290651852852),(1792,4612154448320548937801),(1794,86321663098932),(1802,454914145603756037),(1805,9335065929424986906676),(1808,1153060607525888052),(1809,972895727280873524),(1810,972861641883426868),(1817,5608481308422950846488),(1819,135802303840308),(1820,4612140935321771122740),(1828,508960090515644448),(1830,508960090381033489),(1844,972885831676231813),(1852,4685981954811332124701),(1858,508960090515800137),(1862,9076770979996407218326),(1866,1148557007496159389),(1877,4280153591239049781284),(1878,563003285842878496),(1932,1139528917520589001),(1935,869298093988085919),(1938,2515298598550983041090666382344268),(1939,1130525566757953671),(1944,572025879736934462),(1967,67405584369311056089612424),(1973,103365100077108),(1992,125359158239381),(2002,123709689569481),(2007,999917878961578119),(2010,436900845800644625),(2011,572004986935042073),(2015,563003286044024861),(2075,563003284634443793),(2078,53332622811168),(2081,2080887),(2082,15436906601),(2089,1153027619291512989),(2103,38387896309805347112812623),(2123,118757524660360),(2125,9445881521099398504638),(2155,4685981958660092977200),(2165,37783433390990833404936269),(2168,1819524072808636460),(2174,436899746759057437),(2191,563013732343971899),(2207,786473),(2215,572022030170824763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2724838 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x53c13880a90dc1 0xf1c19481c51842 0x26400f87cd056e 0x9e002879b13e6) (w 0x30144bd8bdd12ed 0x1ba01cc0050202 0x27cc04c831705b2 0x90201dc0050f36)) (q (w 0x30403b897b12ae 0xf845d788d905ae 0xec4bb803f12ea 0x9c4b5803912e2) (w 0x26c48880210f4a 0x264188801f0686 0x143cd831313e6 0xec0f4401f802a))) (q (q (w 0x7c1898343004e 0x16940de4015802a 0x8c44a9401f800a 0x28fc71940218516) (w 0x34007810711f6 0xd540768031058a 0x309c62583af15d2 0x543668c3f08b2)) (q (w 0x36002831713e6 0x24c0598bd70801 0x1418b89f30052 0x31a414540278a7e) (w 0x14ca014c015131e 0xc0c37b877716a2 0xb6c1dc801b05ce 0xcc0a0894100b2)))) (q (q (q (w 0x1cbc0b088bf0f36 0xd4c013831713e6 0x100200dc005002a 0x2492018c00f010e) (w 0xc201dc9a905a2 0x9c39781610036 0x27cc00a879b12c6 0xa2a00dc005062e)) (q (w 0x2424028895300fa 0x543cd801b11f6 0x344bc831713e6 0x5400c800512de) (w 0x6e0028b6e801b 0x87c574812904b1 0xcc4a080b31122 0x8845744027800a))) (q (q (w 0xc404383cf0166 0x144b18027001e 0x63c24f8f24804f 0x2edc37381e119fa) (w 0x25d4488896b12ee 0xfe00a863d0f9e 0x2744492805316f1 0xc9c00a803f00f2)) (q (w 0x110c00d80270cf6 0x25bc4f9879b12f2 0x18441cb800d105a 0x14010403f800a) (w 0x40c0ef80cb0043 0x22fc0148015117e 0x2cc154821f0c6e 0x258c01880331282))))) (q (q (q (q (w 0x1f3410589f30f36 0x301a014c005002a 0x3552028c7cd0eda 0xdb474288350ea6) (w 0x274405e8d310fae 0x26a40338079030a 0x3dac140832f00a2 0x1e6c08986371896)) (q (w 0x410c3c087cd002a 0x31946034051800a 0x14445f80cb0f9a 0x82c014867b002a) (w 0x27cc00a803f0f9a 0x144b7800d0036 0x30bc58b80150032 0x17040e6400d872e))) (q (q (w 0x1400681c28053 0xcc1ea8ae8801b 0x1bac61f8031184e 0x27cc3cd8963062e) (w 0x172c6d1403f800a 0x25e43c8803b00a3 0x27cc18b8353007e 0x1400680150032)) (q (w 0xbb44b6403b861e 0x2ca02bc01500a7 0x24c4ec86370442 0x1f9c09880510652) (w 0x27cc284801500ae 0x7cc4e64057800a 0x274450d89790056 0x142402b81b31352)))) (q (q (q (w 0xc3c00280150032 0x3647a800d0076 0x1e6c136827100f5 0xae00289f31282) (w 0x36002800d0385 0xee006814b162d 0x187431085c50155 0x33c40db40579aee)) (q (w 0x29d4609800e80cf 0x24aa037c0051b82 0x7746e2861d0052 0x49c14e80df01ba) (w 0x312c069829b0046 0x1bc4888b190c72 0xb6412189410096 0x52c3cd89f3062e))) (q (q (w 0x543b6896d001a 0xa600289790f6e 0x25bc46c80671221 0x15c06c81e303ba) (w 0x254c4b5892b04d2 0xa403281ab180e 0x18f44bc876d0f6e 0x25ec38b9043001a)) (q (w 0x1e1401d89690032 0xa6002801512da 0xa40be831313e5 0xec00a800d12d2) (w 0x141ad4029800a 0x2504015806280af 0x60c17f807f05ce 0xca44f9879b1b82)))))) (q (q (q (q (q (w 0x1294034802b800a 0xca413588d903c6 0x52c13b897713e6 0x25a43088029001a) (w 0xa600280150076 0x33c457b8057008d 0xc4c014403b800a 0x1fc37b400d801a)) (q (w 0x3dac613894100de 0x543cd8dc105b2 0xa6002831713e6 0x543cd81511ed5) (w 0x1417f4047800a 0x19e002830080cb 0x3daa034c00506b1 0x14090406f800a))) (q (q (w 0x1ce002810680e3 0x45a03bc005021d 0x140914079800a 0x1f600282e880f7) (w 0x1e5a040c00503e1 0x143ce408f800a 0x2a6002879a8133 0x31d2055c00505cd)) (q (w 0x141b440b3800a 0x2de0028a66816b 0x2e0a063c0051671 0x1457440c9800a) (w 0x3660028c26819f 0x33c206ec0051895 0x145f640df800a 0x38e0028d2a81c3)))) (q (q (q (w 0x37b2075c0051445 0x146f840ed800a 0x3ce0028bdc81e3 0x37da07ac0051a5d) (w 0x1454040fb800a 0x3fe0028a7e81fb 0x3782080c0051081 0x147104103800a)) (q (w 0x41e0028e22820b 0x38e2084c0051c6d 0x140c8410f800a 0x4560028a0a8223) (w 0x110a08bc0050c6d 0x145d94119800a 0x4860028a10823b 0x46a091c0050c7d))) (q (q (w 0x14148411b800a 0x4b60028a768253 0x362a097c00515d9 0x140744133800a) (w 0x4d6002893c81d3 0xaca09bc00519c5 0x1470d4143800a 0x51e00288ac828b)) (q (w 0x334a0a8c0051b4d 0x140894155800a 0x1ae002806a8227 0x38120acc0051b81) (w 0x140664161800a 0x5c6002831c819b 0x8ea0bcc0051c49 0x1416f417d800a))))) (q (q (q (q (w 0x61600289f28307 0x16a003c005000d 0x14399405b800a 0x62e00289ec8313) (w 0x7da0c8c00503f9 0x144b141a1800a 0x69600283528347 0x2820d4c005079d)) (q (w 0x140f640a1800a 0x6ce002824c8357 0x82a0aec00502b9 0x1406b41b7800a) (w 0x6f6002820281af 0x6e20e0c0050385 0x2a9c0184005800a 0x61405481a30652))) (q (q (w 0x3c03981628063 0x3c668980f11412 0xc9c01387e5008d 0x9e05481850362) (w 0x60a023c015036d 0xd40ca88530962 0xd618b81851046 0x72c069829f0485)) (q (w 0x31945e640d385b2 0xfc0d289791222 0x23d44bb801512da 0xd0c006897101ce) (w 0x131c04a403f872e 0x37406980230986 0x12c2c58b190c72 0x250412189110f6e)))) (q (q (q (w 0xd416c802912f2 0x25a40548185062e 0x25dc01f81c10296 0x544b6800d12e2) (w 0x8c006913e8047 0xa60ac80668047 0x8e00a8023005d 0xac1948121024d)) (q (w 0x574007402f802a 0xf6c29586470282 0x1ffc2e087530cc6 0x8201ac6e71562) (w 0xcbc06c40218b16 0xfe05488af017a 0x1e2c45288350fa9 0x19e05582588097))) (q (q (w 0x15dc26a816b0ab9 0x435a04ac7bd0bb2 0x6b401840bd8926 0x25c400c80230e2e) (w 0x11a018c015001a 0x9e0118717004e 0xdcc64c80d11255 0x7a40138975006a)) (q (w 0x6482180cb0062 0x1c5c05481850346 0x70428480150046 0x344b888f50a7a) (w 0x9e006897101ce 0x19406c807d005d 0x844bc80b300de 0x25b4054802b1222))))))) (q (q (q (q (q (q (w 0xd0c1948185002a 0x9c28480cb0296 0x178402580e88043 0x30e401f837706f6) (w 0x16ac4bc87b71e62 0x544b680a9030e 0x1b9c4b4800d12e2 0xd244f5402b8046)) (q (w 0x3cc461c90eb01ee 0xbe37387850f6e 0x165c3a483e50cc5 0x1943ba80ff0ada) (w 0x254401789790166 0x25d4373802b1222 0x2a4188896901ae 0x6140a5800d12e2))) (q (q (w 0x8c38b81e90f0a 0x5400c904312da 0xc44013402b92d6 0x2f405d8668805f) (w 0x1b9c2f1846b08ce 0x25d461c82b9007e 0x25a409780d712f2 0x7a4015892b005e)) (q (w 0x410c065802112d6 0x8c38b81850032 0x344b8801512da 0x25c407380270a12) (w 0x540068885001a 0x561bd8d96801b 0x863fb8c991acd 0x40c29b8a49001d)))) (q (q (q (w 0x644016815e8047 0x4fc08c80df0226 0xae2a280f0804f 0x3c6403b85fd0045) (w 0x92c0b140098012 0x2c5c617853900d6 0x8e4b4896f12da 0x2d40f583bf0025)) (q (w 0x15b43e7811902fa 0x29b430e89790ea6 0x76464c85d30042 0x4e00689730fee) (w 0x1cc03c8a791b79 0x14fc072809302ca 0x63c3644021801a 0x2bec41b8bb703c2))) (q (q (w 0x25e401387cf1222 0x2c944b58cfb02aa 0x4c495813f0042 0x25dc4b9878509d2) (w 0x36f40b4402f801a 0x32a41fb853f0126 0x2c5c017867b208a 0x8c3d084e9185e)) (q (w 0x2442017c971001a 0x25e401387cf21fa 0x2c944b58ddb093e 0x3284009892b0036) (w 0x30bc58b897312e2 0x1e84274802f0e2e 0x25a400680230f0a 0x56478f401392de))))) (q (q (q (q (w 0x9e1cb81c08047 0x3f43f988250dbd 0x2942017c00d0166 0x68401784fb1ebe) (w 0x14ac0ab81150212 0x29e40a780991d1a 0xc608180b3025a 0x96424382c1054d)) (q (w 0x1f0c3e28f270c1a 0x684120402f805e 0xb041d14035859a 0x191c793832d04b2) (w 0xc402a803514f2 0x5fc0a78103001e 0x24059812d0b36 0x2ac11e83b2807f))) (q (q (w 0x10a47c8818900de 0xfc23d8487085e 0x2404c802f14a2 0x15401a804f14f2) (w 0x53c081800f0062 0xbe00680b3025a 0xfe05982d903e9 0x12401f81a11429)) (q (w 0x3c0c8806e808f 0x12e09681330093 0x13e03f821f0189 0x2c4c552828f015d) (w 0x174c0da8803097e 0x25dc495891103aa 0x4ac02a8373018a 0x3c018802f006e)))) (q (q (q (w 0x40c29b8f19029e 0x2cc09681430fee 0x20043da80fc805f 0xfc5d083730ada) (w 0x174c73c89771ac2 0xbc495891112d6 0x1e841cb89790286 0x33bc0bd8d98805f)) (q (w 0x8a018c07d00ee 0x2fc0d0882b05b2 0x19cc6ab83ea80ab 0x96a039c7a10c6a) (w 0x1d44ba85f70dce 0x1de0068973006e 0x1dc007807b01f5 0x18842b6819b10d6))) (q (q (w 0x774724849f0b82 0x24444b58ca912ee 0x50c0048047025a 0x137401789790166) (w 0x260068013004e 0x25b2017c1610091 0x312407a40098012 0x8b47da88d8808f)) (q (w 0x11c4b58d8906e6 0x24ac48885d302b2 0x16146e2892a808f 0x152023c04703ba) (w 0x3a02ac09b02b2 0x4b402440778322 0x11c02a89108093 0xb1a03cc7f70f9a)))))) (q (q (q (q (q (w 0x3a03dca490b82 0x40c29b807b0062 0xc626e80990f9a 0x285403a839f001d) (w 0x4b404e83a312ea 0xd2419c848f092e 0x23642e085c5065e 0x301c31082bb1b2a)) (q (w 0x25ac6549037058e 0x7742c289730062 0x1374023805500f2 0x25b400687cd0fee) (w 0x2600980270012 0xa604c80710051 0x702004c00912e1 0x4c018c3970626))) (q (q (w 0x6ac01140098012 0x53c41582d901ca 0x312023c0df01b6 0x92202ac07f0446) (w 0xbc111803500c6 0x2cc06f8057029e 0xbe46c740358696 0x1b5442a806480af)) (q (w 0x209401f8a150342 0x25e2031c0b3011e 0x12b41ec406588e6 0x25046ef843d0322) (w 0x20940728a97020a 0x3408e814f05b2 0xb5c1a580b880eb 0x2c8403988d912ea)))) (q (q (q (w 0xbc6508037207a 0x10340a7807512ee 0x4742e989730166 0x15b402b4075801a) (w 0x32a413b861d007e 0x13a43d08007164a 0x344b980b3011e 0x1d43e7861c807f)) (q (w 0x24ac0ea85d3007e 0xfe01384e900ca 0x13441fb805f189d 0x1d5c4ba81771716) (w 0x364c69f809d1c2a 0x17142e783490672 0x2d3407b86210b82 0x340ee896b12e6))) (q (q (w 0x3c0c8894080af 0x1542e0809f029e 0x411430e87b107ee 0x1c5c16c80e500ae) (w 0x7744b9810f12d6 0x25da02bc00d004e 0x254448880570576 0x1db4087896b008e)) (q (w 0x13a400387f712f2 0x1ca023c00d12e6 0x25d401b81e3093a 0xec01a802f11b2) (w 0x3284059802701be 0x344b9806312ee 0xd2c0d08940805f 0x1ae41d18975142a))))) (q (q (q (q (w 0x23643ac82d70122 0x2444726875703ba 0x2c01787cf12a2 0x18c4bb82771942) (w 0x9c01f80470166 0x4c00484e9000e 0x4c0188971001a 0x13c12c400992de)) (q (w 0xa402481a10156 0x2e038809b02b2 0x8140d5806701d9 0x86c00440138656) (w 0x229c0b9861c805f 0x310487889ab002e 0x253c1ba86f1052e 0x172c33f8635181e))) (q (q (w 0x25cc00bc7810f6e 0x344b94031801a 0x25ac0f380c2806b 0x4c046809311b2) (w 0x3efc488897712ea 0x64457940378b96 0x2a6c102892b022e 0x8dc4ba876d0126)) (q (w 0x3408987cd0a12 0x23d401b897700a2 0x2401789690062 0x5c55e82e08063) (w 0x1ea44b4897303ca 0xc400687b70b96 0x262a00bc02f0012 0x30bc00b40318006)))) (q (q (q (w 0x240018978802f 0xee3bd8db6806f 0x2c1cb80831221 0x64401d400b92ee) (w 0x26404d80710052 0xe4488403f801a 0x2401cc39712d6 0x2c2a7803f002e)) (q (w 0x5c0038509004e 0x9c18980370012 0x14c004400b802e 0x8c0d0806e808f) (w 0x91a011c15902c2 0x154011891103ba 0x1a44822892b05b2 0x25b4098897304de))) (q (q (w 0x8dc006850912ee 0x9c00685cb0a12 0x2e00b80090016 0x31045388abd12d1) (w 0xa346928857229e 0x1a2c8378c0f129e 0x1e243db85cb0f52 0x2c00480350d6e)) (q (w 0x1d647db4017805e 0x3104538837f052e 0xa346928857229e 0x1a2c8378c0f129e) (w 0x1e243db85cb0f52 0x9c011c0350d6e 0xdc00b800b0012 0x23ea017c047004f)))))))) (q (q (q (q (q (q (q (w 0x1c1cb81bd04fe 0x9c0178023001a 0x25c4004800b002e 0x16409d80768013) (w 0x394049802107f2 0x14f409284c3077a 0x5a40438a088017 0x2b4007401782c6)) (q (w 0x6fc0d4805b087a 0x14f44118415011e 0x59c5f9802c8043 0x8e29e813f020e) (w 0xaf2005c0b10015 0x208c42987e90962 0x1a43824027819e 0x5645069052805b))) (q (q (w 0x210a017c2d91052 0xde6a08df31f5e 0x1edc3ff8d3d0fa5 0x39c29e81ee808f) (w 0xbc1a18049832e 0x226a017c00901ce 0x170421e8a6d0da6 0xb140138041089e)) (q (w 0x24ac20a80cf06f2 0xe5c0cb853d0042 0x240738823011e 0x3247348db68043) (w 0x2dc4b6809909ba 0x2c488896b026a 0xe5c07381970a7a 0xbc004800d12f2)))) (q (q (q (w 0x2e0e08021006a 0x861a1813712f1 0xd0c414863312d9 0xdcc02340278012) (w 0x25ac19784c3074a 0x9c2c5813501ee 0x244441482d90042 0x1e8400480e70686)) (q (w 0xbc00580350f06 0x39c0118dac8017 0x25bc005800902e2 0x2e3c0c0400b92ee) (w 0x5a010c5091256 0x25e200bc54300d6 0x14243088027814e 0x1b8c2ab8628805f))) (q (q (w 0x130c072874506ba 0x10600680090fee 0x244a023c77b01c5 0x5a2027c8ed000e) (w 0x150403580518126 0x14e1cb80e7032e 0x39c00b80210015 0xe5c18881970012)) (q (w 0x2c2848611110a 0xb402040218012 0x1fdc414817105b2 0xcac58d40418012) (w 0x253c4f886e512ea 0x24ac016896b0bbe 0x5c416c804116ae 0x14243fb83431052))))) (q (q (q (q (w 0x343e6800901ce 0x840e08009005e 0x142430888850016 0xa2005c0090016) (w 0x340ac85a5008e 0x2e00589768043 0xb6277819309e5 0x1d543a5819f14e1)) (q (w 0xcf4198802d017a 0x2c00486110732 0x5e484b8488805b 0xb41cd88d9034e) (w 0x25ac592809500c2 0x32841bc81d10036 0x25cc488892b12da 0x14f400587171912))) (q (q (w 0x25e40a280e70046 0x1243d0800d0012 0x349200dc009072e 0x2c4b9802398ca) (w 0x12400d800d0f9a 0x25bc58b8009072e 0x14d42d1401b8622 0x2cc4b7896d03ae)) (q (w 0x344b48979104e 0xbe455800a805b 0x2f042f7818b01f1 0x6bc051814f006e) (w 0x1ec41a581c907ee 0x14ec00587170fee 0x48c4b640378012 0x25ac15d8911019a)))) (q (q (q (w 0x11e00d89688083 0x1ed460486b50365 0x54022819f0506 0x1b9c31a802f04ba) (w 0x2c34587a10c22 0x343200ac009104e 0xdc4b581510ada 0x2cc495801512ea)) (q (w 0x25e4016808f025e 0x6c01a800b01ce 0x560238009000e 0xd0c02482bb009d) (w 0x6c4c280150012 0x272016c00d0016 0xa5c6928cd90272 0x1e043d087b721d6))) (q (q (w 0x2c34186e70d6e 0xaec488402f8c6a 0x24017896d0246 0xbe01a800b002a) (w 0xcbc0ac80f71221 0x24073803703ae 0x7040168007002a 0x10401789750036)) (q (w 0x2c00a8009006a 0x6e10d801592de 0x25cc04c80890045 0x14240058611110a) (w 0x2400d87cd002a 0x8e00683970376 0x1504014877b003d 0xd0c15d89110042)))))) (q (q (q (q (q (w 0x2c01a801b0012 0x184444280230382 0x2600a85090012 0x2422005c0930219) (w 0x32a00ac8fd004a 0x25e4001801b8012 0x560048014803f 0x3408d81a90075)) (q (w 0x52417680ca8043 0x22200fc009003e 0x392405240238132 0x17340ec8c67069e) (w 0x4446c402d8012 0x25ec4bb816f009a 0x9d2017c0091256 0x5340ba8dcd0666))) (q (q (w 0xb4017849f0d6e 0x25c4005896b1c02 0x7c3c486350112 0x6c00081490132) (w 0xe5c0dd80350cfe 0x2944b5402d8012 0x17244958d4b0056 0x1884088861d0b9a)) (q (w 0x2dc0f085851d5a 0xbe004867f0002 0x118c2ee8d591575 0x190404b8e01014a) (w 0x5c495805312d6 0xbc4b88543028e 0x2dc016891118ca 0x1f3431a83970376)))) (q (q (q (w 0x40a48099003e 0x2400d80350cfe 0x22c08f40018622 0x244bd40178226) (w 0x10345258050803f 0xfca016c4e9016e 0x23d2017c43d1f4a 0xb600f8019005a)) (q (w 0x6644978ca50319 0x56c0808221002e 0x12c0b6800f018e 0x4c02e80870066) (w 0x1ac04c832b0dfa 0x3e00687ad0032 0x23644bb808d0025 0x17340ec80111c92))) (q (q (w 0xf464288d88023 0x24ac00780a112ee 0x244401189710022 0x25cc4ba88f512d6) (w 0x6c00189790002 0x34016801f0032 0x1bf416d873e801f 0x25dc24786b50656)) (q (w 0xb94310836d11b2 0xd042c281e1206e 0x426a008c00d12e6 0x20741958b7704f6) (w 0x51c010864112ee 0x38400889710a86 0x23d4654896b016e 0x61c1a0897312ea))))) (q (q (q (q (w 0xc4bc802d001e 0x13a400083970036 0x3400f80190132 0x296401740018622) (w 0x150c035834b0126 0x10c489400f828e 0xac005892d01de 0xc46d6800112fa)) (q (w 0x3cc00481490002 0x25dc00f802512de 0xcbc3bd811a8017 0x28bc08886410252) (w 0x261438b810b00d6 0x26040188dad001a 0x9400581490002 0x702008c009003e))) (q (q (w 0x7ac0ce40138002 0xa404d80710ef6 0x20200bc68b0132 0x2aa46648865003a) (w 0x7742c28a1d0c4a 0x1a2c35b80171222 0xc4bc8013006a 0x2c0a480110036)) (q (w 0x44b4400b8012 0x1c07989048023 0x25e42a7803f0072 0x25bc0018011000e) (w 0x1034308801f004a 0x16140758978803b 0x2140ee86210ada 0x560048007002a)))) (q (q (q (w 0xc009803912f1 0x1c2a7803f002a 0x184400f80250022 0x52400e849f081a) (w 0x54a003c0090016 0x44c1897d103a 0x7c003897701e6 0x25d2005c0090292)) (q (w 0x8fc0e0803501aa 0x4012896f12e2 0x25dc004801f0dea 0xc005801112f2) (w 0x52400f802512de 0x1ba001c009000e 0x1904755832f03d6 0x1ac00789870d6e))) (q (q (w 0x15043c187170216 0x36b40068001130a 0x260c4c0803112fa 0xc00381490002) (w 0x2e004801f004a 0x1b44bc8017136d 0x3e006801f1d2a 0x25aa008c00712e1)) (q (w 0x5240058011027a 0x82005c009003e 0x264035854309be 0x26044c280311b5a) (w 0x1c0a480011306 0x1a4c206801f004a 0x3400480030016 0x3619c911e8003))))))) (q (q (w 0xac41f083dd0df5 0x2e6c5d7871f1af2 0x3406088d90946 0x1adc009891112e2) (w 0x9c3c0801b006a 0x2c3498001001e 0x1c0a4801f004a 0x62000c0090006)) (w 0x600f800109d2 0xc4c0004003800a 0x6 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h44 h60 h64 h80 h81 h91 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2724838 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3234 u64 64) u191 191),(R u1 Z3 1),(R u1 Z3 1)⟩,Z925,Z1810,Z2425⟩,⟨⟨Z178,Z3587,Z178,Z178⟩,Z1129,(R u101 Z1995 101),Z2650⟩,⟨⟨Z479,Z3932,Z479,Z479⟩,(R Z1337 u92 92),Z2166,Z2840⟩,⟨⟨(R Z668 u69 69),Z4069,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1576 u27 27),Z2343,(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3300,(R u65 Z62 65),(R u65 Z62 65)⟩,Z969,Z1858,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z288,Z3665,Z288,Z288⟩,(R u85 Z1169 85),Z2029,Z2679⟩,⟨⟨Z504,Z3957,Z504,Z504⟩,(R u85 Z1481 85),Z2204,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R Z719 u80 80),Z4116,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1647,Z2366,(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3327,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1036 u92 92),(R u37 Z1906 37),Z2560⟩,⟨⟨Z346,Z3820,Z346,Z346⟩,Z1213,Z2053,Z2769⟩,⟨⟨Z547,Z4017,Z547,Z547⟩,Z1516,Z2260,Z2909⟩,⟨⟨Z768,Z4141,Z768,Z768⟩,(R Z1737 u33 33),Z2382,(R u121 Z3132 121)⟩⟩,⟨⟨⟨Z148,Z3491,Z148,Z148⟩,(R u21 Z1080 21),Z1957,Z2613⟩,⟨⟨(R u65 Z440 65),Z3909,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1235,(R u121 Z2100 121),(R Z2803 u117 117)⟩,⟨⟨(R Z613 u80 80),Z4043,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1541,(R u101 Z2310 101),(R u121 Z2931 121)⟩,⟨Z793,Z1773,Z2402,Z3193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3247,(R u65 Z19 65),(R u65 Z19 65)⟩,Z929,(R Z1814 u97 97),Z2429⟩,⟨⟨Z182,Z3609,Z182,Z182⟩,(R u21 Z1140 21),(R u101 Z1999 101),(R u60 Z2656 60)⟩,⟨⟨Z489,Z3939,Z489,Z489⟩,(R u60 (R u28 Z1407 28) 60),Z2170,Z2850⟩,⟨⟨Z674,Z4075,Z674,Z674⟩,Z1587,Z2347,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3310,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z988 u81 81) u91 91),Z1866,Z2482⟩,⟨⟨(R Z296 u69 69),Z3689,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1182,Z2035,Z2686⟩,⟨⟨Z510,Z3964,Z510,Z510⟩,(R u85 Z1490 85),Z2217,Z2888⟩,⟨⟨Z724,Z4123,Z724,Z724⟩,(R Z1656 u80 80),Z2370,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3412,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1040 u92 92),(R u37 Z1911 37),(R Z2567 u178 178)⟩,⟨⟨(R Z376 u136 136),Z3825,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1217,Z2058,(R Z2777 u53 53)⟩,⟨⟨(R Z564 u91 91),Z4025,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1520,(R Z2270 u124 124),(R u57 Z2916 57)⟩,⟨⟨(R Z774 u80 80),Z4150,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1753,Z2387,(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z156,Z3501,Z156,Z156⟩,(R u21 Z1085 21),(R u37 Z1961 37),(R Z2619 u179 179)⟩,⟨⟨(R u65 Z449 65),Z3916,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1271 121),Z2117,Z2812⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z4050 u27 27) u91 91),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1545,(R u101 Z2322 101),(R u121 Z2935 121)⟩,⟨Z798,Z1785,Z2409,Z3204⟩⟩⟩,⟨⟨⟨⟨Z35,Z3261,Z35,Z35⟩,Z936,Z1822,Z2435⟩,⟨⟨Z186,Z3613,Z186,Z186⟩,(R Z1154 u151 151),Z2016,(R u60 Z2662 60)⟩,⟨⟨Z496,(R (R Z3945 u27 27) u91 91),Z496,Z496⟩,(R u60 (R u28 Z1413 28) 60),(R (R Z2193 u44 44) u171 171),(R Z2854 u117 117)⟩,⟨⟨Z688,Z4104,Z688,Z688⟩,Z1599,Z2353,(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3317,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1012 u148 148),Z1870,(R Z2486 u80 80)⟩,⟨⟨(R Z326 u5 5),Z3749,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1192,Z2045,(R Z2698 u124 124)⟩,⟨⟨Z521,Z3970,Z521,Z521⟩,Z1503,Z2221,Z2900⟩,⟨⟨Z741,Z4129,Z741,Z741⟩,Z1723,Z2374,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3425,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1934 101),Z2589⟩,⟨⟨(R Z404 u80 80),Z3895,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1221,Z2064,Z2792⟩,⟨⟨(R u28 Z577 28),Z4032,(R u28 Z577 28),(R u28 Z577 28)⟩,Z1530,(R Z2275 u124 124),(R u57 Z2922 57)⟩,⟨⟨Z780,Z4164,Z780,Z780⟩,Z1758,Z2391,Z3178⟩⟩,⟨⟨⟨Z161,Z3521,Z161,Z161⟩,(R u85 Z1106 85),(R u37 Z1972 37),Z2642⟩,⟨⟨Z463,Z3922,Z463,Z463⟩,Z1294,(R (R Z2140 u44 44) u170 170),Z2823⟩,⟨⟨Z647,(R (R Z4056 u27 27) u91 91),Z647,Z647⟩,Z1551,Z2332,(R u121 Z2939 121)⟩,⟨(R Z904 u17 17),Z1796,Z2414,Z3208⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3293,(R u1 Z43 1),(R u1 Z43 1)⟩,Z955,(R (R Z1843 u44 44) u164 164),Z2450⟩,⟨⟨Z247,Z3645,Z247,Z247⟩,(R u85 Z1159 85),Z2023,(R u60 Z2667 60)⟩,⟨⟨Z500,Z3951,Z500,Z500⟩,(R u21 Z1456 21),Z2198,Z2862⟩,⟨⟨Z707,Z4110,Z707,Z707⟩,(R u28 Z1617 28),Z2359,(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3322,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1021,(R u101 Z1891 101),(R u121 Z2516 121)⟩,⟨⟨Z334,Z3773,Z334,Z334⟩,Z1200,Z2049,Z2765⟩,⟨⟨Z539,Z3974,Z539,Z539⟩,Z1510,Z2253,Z2905⟩,⟨⟨Z762,Z4134,Z762,Z762⟩,Z1728,Z2378,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3449,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1938 101),Z2593⟩,⟨⟨(R u1 Z414 1),(R (R Z3902 u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1226,(R u57 Z2076 57),Z2796⟩,⟨⟨Z595,Z4038,Z595,Z595⟩,Z1537,(R u37 Z2287 37),(R u57 Z2926 57)⟩,⟨Z787,(R Z1763 u97 97),Z2398,(R (R Z3182 u64 64) u190 190)⟩⟩,⟨⟨⟨Z174,Z3551,Z174,Z174⟩,(R u85 Z1110 85),(R u101 Z1985 101),Z2646⟩,⟨⟨Z474,Z3928,Z474,Z474⟩,Z1319,Z2158,(R Z2830 u53 53)⟩,⟨⟨Z656,(R (R Z4063 u27 27) u91 91),Z656,Z656⟩,Z1563,Z2339,(R u121 Z2943 121)⟩,⟨Z921,Z1800,Z2418,Z3225⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3235 u64 64) u191 191),(R u1 Z5 1),(R u1 Z5 1)⟩,Z926,Z1811,Z2426⟩,⟨⟨Z179,Z3598,Z179,Z179⟩,(R u21 Z1130 21),(R u101 Z1996 101),(R u60 Z2652 60)⟩,⟨⟨Z480,Z3933,Z480,Z480⟩,(R Z1338 u92 92),Z2167,Z2841⟩,⟨⟨(R Z669 u69 69),Z4070,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1578 u27 27),Z2344,(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3304,(R u65 Z63 65),(R u65 Z63 65)⟩,Z972,Z1859,Z2467⟩,⟨⟨Z289,Z3666,Z289,Z289⟩,(R u85 Z1170 85),Z2030,Z2680⟩,⟨⟨Z505,Z3959,Z505,Z505⟩,(R u85 Z1482 85),Z2211,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z720 u80 80),Z4117,(R Z720 u80 80),(R Z720 u80 80)⟩,(R (R Z1653 u80 80) u92 92),Z2367,(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3328,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1037 u92 92),(R u37 Z1907 37),(R Z2562 u178 178)⟩,⟨⟨(R Z349 u69 69),Z3822,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1214,Z2054,Z2770⟩,⟨⟨Z551,(R (R Z4018 u27 27) u91 91),Z551,Z551⟩,Z1517,Z2262,Z2910⟩,⟨⟨(R Z771 u80 80),Z4144,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1749,Z2383,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z150,Z3495,Z150,Z150⟩,(R u21 Z1081 21),Z1958,(R Z2615 u179 179)⟩,⟨⟨(R u65 Z443 65),Z3910,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1245 57),(R u121 Z2102 121),(R Z2804 u117 117)⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4046,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,Z1542,(R u101 Z2311 101),(R u121 Z2932 121)⟩,⟨Z795,Z1774,Z2404,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3258,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z930 u81 81),(R Z1817 u97 97),Z2430⟩,⟨⟨Z183,Z3610,Z183,Z183⟩,(R u21 Z1142 21),(R u101 Z2000 101),(R u60 Z2658 60)⟩,⟨⟨Z491,Z3940,Z491,Z491⟩,(R u60 (R u28 Z1409 28) 60),Z2188,Z2851⟩,⟨⟨Z683,Z4077,Z683,Z683⟩,Z1588,Z2348,(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3311 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,Z989,Z1867,(R Z2483 u80 80)⟩,⟨⟨(R Z298 u69 69),Z3694,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1188,Z2042,Z2689⟩,⟨⟨Z512,(R (R Z3965 u27 27) u91 91),Z512,Z512⟩,(R u85 Z1493 85),Z2218,Z2889⟩,⟨⟨Z727,Z4124,Z727,Z727⟩,(R (R Z1657 u80 80) u92 92),Z2371,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3415,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1041 u92 92),(R u37 Z1913 37),Z2574⟩,⟨⟨(R Z400 u80 80),Z3854,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1218,Z2060,(R Z2778 u53 53)⟩,⟨⟨Z565,Z4026,Z565,Z565⟩,Z1521,(R Z2272 u124 124),(R u57 Z2917 57)⟩,⟨⟨(R Z775 u80 80),Z4152,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1754,Z2388,(R Z3155 u117 117)⟩⟩,⟨⟨⟨Z157,Z3505,Z157,Z157⟩,(R u85 Z1103 85),(R u37 Z1969 37),Z2621⟩,⟨⟨Z455,Z3917,Z455,Z455⟩,(R u121 Z1280 121),Z2122,Z2813⟩,⟨⟨Z622,(R (R Z4053 u27 27) u91 91),Z622,Z622⟩,Z1546,Z2325,(R u121 Z2936 121)⟩,⟨Z883,(R Z1787 u33 33),Z2411,Z3205⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3262,(R u1 Z37 1),(R u1 Z37 1)⟩,Z942,(R (R Z1839 u44 44) u164 164),Z2437⟩,⟨⟨Z187,Z3632,Z187,Z187⟩,(R u85 Z1156 85),Z2017,(R u60 Z2664 60)⟩,⟨⟨Z497,Z3946,Z497,Z497⟩,(R u60 (R u28 Z1414 28) 60),(R (R Z2194 u44 44) u171 171),(R Z2855 u117 117)⟩,⟨⟨Z690,Z4105,Z690,Z690⟩,(R Z1600 u91 91),Z2354,(R u121 Z2977 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3318,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1016,(R u37 Z1875 37),(R Z2487 u80 80)⟩,⟨⟨Z331,Z3752,Z331,Z331⟩,Z1194,Z2046,(R Z2699 u124 124)⟩,⟨⟨Z525,Z3971,Z525,Z525⟩,Z1504,Z2222,Z2901⟩,⟨⟨(R Z748 u143 143),Z4131,(R Z748 u143 143),(R Z748 u143 143)⟩,Z1724,Z2375,(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3427,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1060 85),(R u101 Z1935 101),Z2590⟩,⟨⟨(R Z405 u80 80),Z3896,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1222,(R u57 Z2067 57),Z2793⟩,⟨⟨(R u28 Z582 28),Z4033,(R u28 Z582 28),(R u28 Z582 28)⟩,Z1532,Z2276,(R u57 Z2923 57)⟩,⟨⟨Z781,Z4167,Z781,Z781⟩,(R Z1760 u97 97),Z2392,(R (R Z3179 u64 64) u190 190)⟩⟩,⟨⟨⟨Z162,Z3524,Z162,Z162⟩,(R u85 Z1107 85),(R u37 Z1973 37),Z2643⟩,⟨⟨Z466,Z3923,Z466,Z466⟩,(R u28 Z1300 28),(R (R Z2141 u44 44) u170 170),Z2824⟩,⟨⟨Z648,(R (R Z4057 u27 27) u91 91),Z648,Z648⟩,Z1553,Z2333,(R u121 Z2940 121)⟩,⟨(R Z906 u17 17),Z1797,Z2415,Z3209⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3294,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z957 u17 17) u27 27),(R (R Z1844 u44 44) u164 164),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z284,Z3651,Z284,Z284⟩,(R u85 Z1166 85),Z2025,Z2674⟩,⟨⟨Z501,Z3952,Z501,Z501⟩,(R u21 Z1458 21),Z2201,Z2872⟩,⟨⟨Z714,Z4112,Z714,Z714⟩,(R (R Z1630 u64 64) u160 160),Z2361,(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3323,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1027,(R u101 Z1895 101),(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z335,Z3774,Z335,Z335⟩,Z1201,Z2050,Z2766⟩,⟨⟨Z542,Z3977,Z542,Z542⟩,Z1513,Z2254,Z2906⟩,⟨⟨Z763,Z4137,Z763,Z763⟩,Z1729,Z2379,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z139,Z3471,Z139,Z139⟩,Z1076,(R u101 Z1939 101),Z2594⟩,⟨⟨(R u1 Z417 1),Z3903,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1227,(R u57 Z2080 57),Z2797⟩,⟨⟨Z600,Z4039,Z600,Z600⟩,Z1538,(R u37 Z2290 37),(R u57 Z2928 57)⟩,⟨Z788,Z1765,Z2399,(R Z3183 u190 190)⟩⟩,⟨⟨⟨Z175,Z3555,Z175,Z175⟩,(R u85 Z1111 85),(R u101 Z1986 101),Z2647⟩,⟨⟨Z475,Z3929,Z475,Z475⟩,Z1331,Z2161,(R Z2832 u53 53)⟩,⟨⟨Z657,(R (R Z4064 u27 27) u91 91),Z657,Z657⟩,Z1569,Z2340,(R u121 Z2944 121)⟩,⟨Z922,Z1801,Z2420,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3236 u64 64) u191 191),(R u1 Z9 1),(R u1 Z9 1)⟩,Z927,(R Z1812 u97 97),Z2427⟩,⟨⟨Z180,Z3604,Z180,Z180⟩,(R u21 Z1131 21),(R u101 Z1997 101),Z2653⟩,⟨⟨Z486,Z3936,Z486,Z486⟩,Z1339,Z2168,Z2842⟩,⟨⟨(R Z670 u69 69),Z4071,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1582,Z2345,(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3305,(R u65 Z64 65),(R u65 Z64 65)⟩,Z981,Z1864,Z2472⟩,⟨⟨Z290,Z3668,Z290,Z290⟩,(R u85 Z1171 85),Z2031,Z2683⟩,⟨⟨Z506,Z3960,Z506,Z506⟩,(R u85 Z1487 85),Z2214,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z721 u80 80),Z4120,(R Z721 u80 80),(R Z721 u80 80)⟩,(R Z1654 u92 92),Z2368,(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3352,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1038,(R u37 Z1908 37),(R Z2563 u178 178)⟩,⟨⟨(R Z352 u69 69),Z3823,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1215,Z2056,Z2771⟩,⟨⟨Z556,Z4019,Z556,Z556⟩,Z1518,Z2264,Z2911⟩,⟨⟨(R Z772 u80 80),Z4146,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1750,Z2385,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z151,Z3496,Z151,Z151⟩,(R u21 Z1083 21),(R u37 Z1959 37),(R Z2616 u179 179)⟩,⟨⟨(R u65 Z446 65),Z3911,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1256 u17 17) u27 27),(R u121 Z2106 121),Z2806⟩,⟨⟨(R Z615 u92 92),Z4048,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1543,(R u101 Z2316 101),(R u121 Z2933 121)⟩,⟨Z796,Z1775,Z2406,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3259,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z932 u81 81),Z1818,Z2432⟩,⟨⟨Z184,Z3611,Z184,Z184⟩,(R u21 Z1144 21),Z2009,Z2659⟩,⟨⟨Z492,Z3943,Z492,Z492⟩,(R u60 (R u28 Z1410 28) 60),(R (R Z2191 u44 44) u171 171),Z2852⟩,⟨⟨Z684,Z4078,Z684,Z684⟩,Z1589,Z2349,(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3315 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u28 Z1000 28),Z1868,(R Z2484 u80 80)⟩,⟨⟨Z300,Z3742,Z300,Z300⟩,Z1189,Z2043,Z2692⟩,⟨⟨Z516,Z3966,Z516,Z516⟩,Z1496,Z2219,Z2894⟩,⟨⟨Z730,Z4125,Z730,Z730⟩,(R (R Z1658 u80 80) u92 92),Z2372,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3420,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1044 21),(R u101 Z1932 101),Z2586⟩,⟨⟨(R Z401 u80 80),Z3866,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1219,Z2062,Z2790⟩,⟨⟨Z566,Z4027,Z566,Z566⟩,Z1527,(R Z2273 u124 124),(R u57 Z2919 57)⟩,⟨⟨Z776,Z4153,Z776,Z776⟩,Z1755,Z2389,Z3158⟩⟩,⟨⟨⟨Z159,Z3506,Z159,Z159⟩,(R u85 Z1104 85),(R u37 Z1970 37),Z2632⟩,⟨⟨Z459,Z3918,Z459,Z459⟩,Z1288,Z2135,Z2814⟩,⟨⟨(R Z643 u5 5),(R (R Z4054 u27 27) u91 91),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1547,Z2329,(R u121 Z2937 121)⟩,⟨Z899,(R Z1788 u33 33),Z2412,Z3206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3263,(R u1 Z39 1),(R u1 Z39 1)⟩,Z943,(R Z1841 u164 164),Z2439⟩,⟨⟨Z189,Z3635,Z189,Z189⟩,(R u85 Z1157 85),Z2019,(R u60 Z2665 60)⟩,⟨⟨Z498,Z3949,Z498,Z498⟩,(R u28 (R Z1415 u27 27) 28),(R (R Z2195 u44 44) u171 171),(R Z2856 u117 117)⟩,⟨⟨Z702,Z4106,Z702,Z702⟩,(R Z1605 u91 91),Z2356,(R u121 Z2978 121)⟩⟩,⟨⟨⟨Z87,Z3319,Z87,Z87⟩,Z1018,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2490 57)⟩,⟨⟨Z332,Z3756,Z332,Z332⟩,Z1197,Z2047,Z2753⟩,⟨⟨Z530,Z3972,Z530,Z530⟩,Z1506,Z2250,Z2902⟩,⟨⟨(R Z749 u143 143),Z4132,(R Z749 u143 143),(R Z749 u143 143)⟩,Z1726,Z2376,Z3105⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3428,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1062 85),(R u101 Z1936 101),Z2591⟩,⟨⟨Z406,Z3897,Z406,Z406⟩,Z1223,(R u57 Z2070 57),Z2794⟩,⟨⟨(R (R Z587 u44 44) u140 140),(R (R Z4034 u27 27) u91 91),(R (R Z587 u44 44) u140 140),(R (R Z587 u44 44) u140 140)⟩,Z1533,(R u37 Z2278 37),(R u57 Z2924 57)⟩,⟨Z784,(R Z1761 u97 97),Z2394,(R (R Z3180 u64 64) u190 190)⟩⟩,⟨⟨⟨Z172,Z3525,Z172,Z172⟩,(R u85 Z1108 85),(R u37 Z1974 37),Z2644⟩,⟨⟨Z469,(R (R Z3924 u27 27) u91 91),Z469,Z469⟩,Z1305,(R (R Z2143 u44 44) u170 170),(R Z2827 u53 53)⟩,⟨⟨Z650,(R (R Z4058 u27 27) u91 91),Z650,Z650⟩,Z1557,Z2335,(R u121 Z2941 121)⟩,⟨(R Z908 u17 17),Z1798,Z2416,Z3210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3298,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z962 u17 17) u27 27),Z1846,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z285,Z3661,Z285,Z285⟩,(R u85 Z1167 85),Z2026,Z2676⟩,⟨⟨Z502,Z3953,Z502,Z502⟩,(R u21 Z1462 21),Z2202,Z2875⟩,⟨⟨Z715,Z4113,Z715,Z715⟩,Z1636,Z2362,(R u121 Z2982 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3325,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1028,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2541⟩,⟨⟨Z343,Z3810,Z343,Z343⟩,Z1202,Z2051,Z2767⟩,⟨⟨Z543,Z3979,Z543,Z543⟩,Z1514,Z2256,Z2907⟩,⟨⟨Z764,Z4139,Z764,Z764⟩,Z1732,Z2380,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z141,Z3475,Z141,Z141⟩,(R u21 Z1077 21),(R u101 Z1940 101),Z2600⟩,⟨⟨(R u65 Z434 65),Z3906,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1228,(R u121 Z2093 121),(R Z2801 u117 117)⟩,⟨⟨Z606,Z4041,Z606,Z606⟩,Z1539,(R Z2299 u173 173),(R (R u57 Z2929 57) u185 185)⟩,⟨Z790,Z1770,Z2400,(R (R Z3184 u64 64) u190 190)⟩⟩,⟨⟨⟨Z176,Z3560,Z176,Z176⟩,(R u85 Z1112 85),(R u101 Z1987 101),Z2648⟩,⟨⟨Z477,Z3930,Z477,Z477⟩,(R Z1335 u92 92),Z2164,Z2837⟩,⟨⟨(R Z665 u69 69),Z4067,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1573,Z2341,(R u121 Z2945 121)⟩,⟨Z923,Z1808,Z2421,(R (R Z3232 u64 64) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3246,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z928,(R Z1813 u97 97),Z2428⟩,⟨⟨Z181,Z3608,Z181,Z181⟩,(R u21 Z1133 21),(R u101 Z1998 101),(R u60 Z2655 60)⟩,⟨⟨Z488,Z3938,Z488,Z488⟩,(R Z1340 u92 92),Z2169,Z2849⟩,⟨⟨Z671,Z4072,Z671,Z671⟩,Z1583,Z2346,(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3306,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z983 u81 81) u91 91),Z1865,Z2473⟩,⟨⟨(R Z294 u69 69),Z3670,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1180,Z2034,Z2685⟩,⟨⟨Z507,Z3963,Z507,Z507⟩,(R u85 Z1488 85),Z2215,Z2886⟩,⟨⟨(R Z723 u80 80),Z4122,(R Z723 u80 80),(R Z723 u80 80)⟩,(R (R Z1655 u80 80) u92 92),Z2369,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3390,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1039 u92 92),(R u37 Z1910 37),(R Z2565 u178 178)⟩,⟨⟨(R Z374 u136 136),Z3824,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1216,Z2057,(R Z2776 u53 53)⟩,⟨⟨(R Z559 u91 91),Z4022,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1519,Z2267,(R u57 Z2915 57)⟩,⟨⟨(R Z773 u80 80),Z4147,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1752,Z2386,(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z154,Z3500,Z154,Z154⟩,(R u21 Z1084 21),(R u37 Z1960 37),(R Z2618 u179 179)⟩,⟨⟨(R u65 Z447 65),Z3914,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1268 121),(R u121 Z2109 121),Z2811⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4049,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z1544,(R u101 Z2317 101),(R u121 Z2934 121)⟩,⟨Z797,Z1782,Z2408,Z3200⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3260,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z934 u81 81),Z1819,Z2434⟩,⟨⟨Z185,Z3612,Z185,Z185⟩,(R u21 Z1145 21),Z2011,(R u60 Z2661 60)⟩,⟨⟨Z495,Z3944,Z495,Z495⟩,(R u60 (R u28 Z1412 28) 60),(R (R Z2192 u44 44) u171 171),(R Z2853 u117 117)⟩,⟨⟨Z686,Z4103,Z686,Z686⟩,Z1595,Z2351,(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3316 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u28 Z1007 28),Z1869,(R Z2485 u80 80)⟩,⟨⟨(R Z323 u5 5),Z3746,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1191,Z2044,(R Z2694 u124 124)⟩,⟨⟨Z519,Z3969,Z519,Z519⟩,Z1500,Z2220,Z2897⟩,⟨⟨Z736,Z4126,Z736,Z736⟩,Z1712,Z2373,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3424,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1050 21),(R u101 Z1933 101),Z2588⟩,⟨⟨(R Z403 u80 80),Z3868,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1220,Z2063,Z2791⟩,⟨⟨Z576,Z4030,Z576,Z576⟩,Z1529,(R Z2274 u124 124),(R u57 Z2921 57)⟩,⟨⟨Z779,Z4163,Z779,Z779⟩,Z1756,Z2390,Z3166⟩⟩,⟨⟨⟨Z160,Z3517,Z160,Z160⟩,(R u85 Z1105 85),(R u37 Z1971 37),Z2641⟩,⟨⟨Z460,Z3919,Z460,Z460⟩,Z1293,(R (R Z2138 u44 44) u170 170),Z2815⟩,⟨⟨Z645,(R (R Z4055 u27 27) u91 91),Z645,Z645⟩,Z1550,Z2330,(R u121 Z2938 121)⟩,⟨Z901,(R Z1791 u33 33),Z2413,Z3207⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3292,(R u1 Z40 1),(R u1 Z40 1)⟩,Z946,(R (R Z1842 u44 44) u164 164),Z2444⟩,⟨⟨Z190,Z3644,Z190,Z190⟩,(R u85 Z1158 85),Z2022,Z2666⟩,⟨⟨Z499,Z3950,Z499,Z499⟩,(R u21 Z1449 21),Z2197,Z2859⟩,⟨⟨Z705,Z4107,Z705,Z705⟩,Z1606,Z2358,(R u121 Z2979 121)⟩⟩,⟨⟨⟨Z88,Z3321,Z88,Z88⟩,Z1019,(R u101 Z1889 101),(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨Z333,Z3769,Z333,Z333⟩,Z1199,Z2048,Z2764⟩,⟨⟨(R Z533 u27 27),Z3973,(R Z533 u27 27),(R Z533 u27 27)⟩,Z1507,Z2251,Z2903⟩,⟨⟨Z761,Z4133,Z761,Z761⟩,Z1727,Z2377,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3430,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1066 85),(R u101 Z1937 101),Z2592⟩,⟨⟨(R u1 Z408 1),Z3901,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1225,(R u57 Z2074 57),Z2795⟩,⟨⟨Z593,Z4035,Z593,Z593⟩,Z1536,(R u37 Z2284 37),(R u57 Z2925 57)⟩,⟨Z786,(R Z1762 u97 97),Z2395,(R (R Z3181 u64 64) u190 190)⟩⟩,⟨⟨⟨Z173,Z3545,Z173,Z173⟩,(R u85 Z1109 85),(R Z1983 u167 167),Z2645⟩,⟨⟨Z472,Z3925,Z472,Z472⟩,(R Z1313 u154 154),Z2156,(R Z2829 u53 53)⟩,⟨⟨Z651,(R (R Z4061 u27 27) u91 91),Z651,Z651⟩,Z1562,Z2336,(R u121 Z2942 121)⟩,⟨Z920,Z1799,Z2417,Z3211⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3299,(R Z61 u130 130),(R Z61 u130 130)⟩,Z968,Z1853,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z287,Z3663,Z287,Z287⟩,(R u85 Z1168 85),Z2028,Z2677⟩,⟨⟨Z503,Z3954,Z503,Z503⟩,(R u85 Z1475 85),Z2203,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R Z718 u80 80),Z4115,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1641,Z2365,Z2999⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3326,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1031,Z1905,Z2547⟩,⟨⟨Z344,Z3816,Z344,Z344⟩,Z1203,Z2052,Z2768⟩,⟨⟨Z545,Z3980,Z545,Z545⟩,Z1515,Z2258,Z2908⟩,⟨⟨Z767,Z4140,Z767,Z767⟩,(R Z1735 u33 33),Z2381,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z146,Z3488,Z146,Z146⟩,(R u21 Z1078 21),(R u101 Z1941 101),Z2606⟩,⟨⟨(R u65 Z437 65),Z3907,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1231,(R u121 Z2096 121),(R Z2802 u117 117)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4042,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1540,(R u101 Z2304 101),(R u121 Z2930 121)⟩,⟨Z792,Z1771,Z2401,Z3188⟩⟩,⟨⟨⟨Z177,Z3561,Z177,Z177⟩,Z1128,(R u101 Z1988 101),(R u60 Z2649 60)⟩,⟨⟨Z478,Z3931,Z478,Z478⟩,(R Z1336 u92 92),Z2165,Z2839⟩,⟨⟨(R Z666 u69 69),Z4068,(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1574 u27 27),Z2342,Z2946⟩,⟨Z924,Z1809,Z2424,(R (R Z3233 u64 64) u191 191)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
