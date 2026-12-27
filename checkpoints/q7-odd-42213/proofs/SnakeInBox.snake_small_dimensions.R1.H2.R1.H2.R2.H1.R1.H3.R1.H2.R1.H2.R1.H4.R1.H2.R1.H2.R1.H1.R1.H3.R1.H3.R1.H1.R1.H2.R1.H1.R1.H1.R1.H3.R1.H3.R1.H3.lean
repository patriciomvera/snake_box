import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 1161947396767268868) (lf 1098981675319459988) (lf 9003074085041039229124) (lf 3441021)) (node (lf 927837191354318991) (lf 17114325175) (lf 69826438291503) (lf 13087604776)) (node (lf 8191210140077751713934) (lf 1695939) (lf 1139548161054572732) (lf 125358687682646)) (node (lf 4094042157) (lf 1761481) (lf 3522871) (lf 4094042157))) (node (node (lf 11074084997) (lf 9076653868811560468630) (lf 8781695141208057757862) (lf 126453501706256)) (node (lf 10182981046450943836164) (lf 1630403) (lf 130857723297968) (lf 117659824472116)) (node (lf 95119098552453) (lf 15906480325) (lf 211114689265760) (lf 15772450916)) (node (lf 7449485359) (lf 53332555767885) (lf 3293515) (lf 7449485359))) (node (node (lf 13355786375) (lf 33538661785629) (lf 16712016103) (lf 126454307012636)) (node (lf 14429642899) (lf 8412634141899923931268) (lf 16712114405) (lf 136351656640566)) (node (lf 56628540137479) (lf 53331750412361) (lf 3178765) (lf 139654889193596)) (node (lf 1450033) (lf 139103053652125) (lf 3514795) (lf 1450033))) (node (node (lf 11342520453) (lf 103915996946589) (lf 2056427) (lf 11274616867)) (node (lf 120407194837147) (lf 8486430125394151096454) (lf 16577781943) (lf 125357748158536)) (node (lf 89464347826474012186542088) (lf 712723) (lf 3162411) (lf 89464347826474012186542088)) (node (lf 12282388627) (lf 140202699612319) (lf 3162479) (lf 12282388627)))) (node (node (node (lf 1204359) (lf 1396149973103861782) (lf 9003074083391570215076) (lf 3539327)) (node (lf 936845489248256136) (lf 140200551866551) (lf 16040911055) (lf 123156577386536)) (node (lf 53328528777233) (lf 1925339) (lf 1720444884026638398) (lf 136353804124246)) (node (lf 7315234829) (lf 1745097) (lf 3178821) (lf 7315234829))) (node (node (lf 13221666949) (lf 66524279119913) (lf 66527500755045) (lf 139647641436176)) (node (lf 12147925125) (lf 55530505183301) (lf 2023669) (lf 15772057652)) (node (lf 125906229436549) (lf 5436465223) (lf 3227907) (lf 15772467302)) (node (lf 4228243471) (lf 51132995575837) (lf 3473749) (lf 4228243471))) (node (node (lf 13356032135) (lf 12685107381) (lf 16712016101) (lf 139648446742556)) (node (lf 12282159239) (lf 56630687899719) (lf 16980549845) (lf 14228676692)) (node (lf 100616656707719) (lf 15101206735) (lf 3522845) (lf 100616656707719)) (node (lf 11879702673) (lf 53332690034719) (lf 3424613) (lf 11879702673))) (node (node (lf 13490266249) (lf 9298010295745849426076) (lf 13429788191944845393964) (lf 13422362659)) (node (lf 33537319477269) (lf 12101532526851584983048) (lf 136905708437736) (lf 138551887888456)) (node (lf 792726454291169416) (lf 1531274456545656852) (lf 3326251) (lf 792726454291169416)) (node (lf 1387141674337476644) (lf 140202699514015) (lf 3482023) (lf 1387141674337476644)))) (node (node (node (lf 1089541) (lf 105015642742935) (lf 1612349146718330918) (lf 85771570872336)) (node (lf 10134659219) (lf 9371806279240076607646) (lf 16040714415) (lf 15771959336)) (node (lf 29140078370853) (lf 7315497029) (lf 1148555360443547838) (lf 126458870415456)) (node (lf 12684992677) (lf 2040009) (lf 3211591) (lf 12684992677))) (node (node (lf 4764852231) (lf 16845873339) (lf 66527500754985) (lf 98966515908636)) (node (lf 1237015) (lf 55531042021381) (lf 2056439) (lf 13087719478)) (node (lf 1026919682631049348) (lf 14027448519) (lf 3326211) (lf 16643981419)) (node (lf 11879702695) (lf 139103053766869) (lf 3473751) (lf 11879702695))) (node (node (lf 40133315338247) (lf 139100906021045) (lf 16712016041) (lf 116558836432926)) (node (lf 100615985488007) (lf 12027664488512367419398) (lf 17114800375) (lf 15436636262)) (node (lf 127005875298439) (lf 14027432081) (lf 3309861) (lf 127005875298439)) (node (lf 11879686289) (lf 69825364418591) (lf 3359079) (lf 11879686289))) (node (node (lf 9887797121270329483268) (lf 34638307647519) (lf 16980484301) (lf 15301640227)) (node (lf 990895282651824268) (lf 14027399367) (lf 17114816731) (lf 125358553464916)) (node (lf 1044931881915941000) (lf 1761367) (lf 3391797) (lf 1044931881915941000)) (node (lf 11363464596172608667668) (lf 123709958095056) (lf 3449251) (lf 11363464596172608667668)))) (node (node (node (lf 2483200005) (lf 1107989974220161190) (lf 128108608413863) (lf 100065222246416)) (node (lf 46732801122323) (lf 12752224432) (lf 9372022478413690945710) (lf 100067638165556)) (node (lf 55528894341157) (lf 14832771277) (lf 8523849849) (lf 138553498501216)) (node (lf 8707709976289488437388) (lf 1126021967399051418) (lf 3490121) (lf 8707709976289488437388))) (node (node (lf 79187223900077411688054791) (lf 9224227824150620029082) (lf 57731139051561) (lf 116558702215196)) (node (lf 47832447049751) (lf 125907840344261) (lf 2056371) (lf 123157516910646)) (node (lf 30239321546759) (lf 16040714439) (lf 3482023) (lf 17046683755)) (node (lf 16040452263) (lf 123709890863261) (lf 3375457) (lf 16040452263))) (node (node (lf 40134926016521) (lf 16980091061) (lf 909419) (lf 15771877406)) (node (lf 17044376608787) (lf 127008023109831) (lf 17114783975) (lf 17047249022)) (node (lf 1035927981531652230) (lf 8265082710607389065360) (lf 3424553) (lf 1035927981531652230)) (node (lf 12282405043) (lf 123710025097375) (lf 3539303) (lf 12282405043))) (node (node (lf 25840603766799) (lf 12819325087) (lf 139104127393965) (lf 16912449571)) (node (lf 86441664369572614550765582) (lf 1695949) (lf 1711436585126035516) (lf 136353669906516)) (node (lf 1925293) (lf 14967038103) (lf 3359031) (lf 1925293)) (node (lf 1098981675319574692) (lf 1603340847951945796) (lf 3187075) (lf 1098981675319574692))))) (node (node (node (node (lf 1106053) (lf 1499191) (lf 9003074085041039229092) (lf 3359103)) (node (lf 927837191354310790) (lf 12819226783) (lf 13503516619794991923246) (lf 109962437656616)) (node (lf 18144022470673) (lf 1794255) (lf 1139548160517701820) (lf 126458199326806)) (node (lf 7315267629) (lf 2040023) (lf 3326269) (lf 7315267629))) (node (node (lf 11074117765) (lf 31339772813353) (lf 9076870068535266164902) (lf 15771762704)) (node (lf 12147925139) (lf 1859779) (lf 130857723101360) (lf 123157382692916)) (node (lf 125905692598437) (lf 15906611405) (lf 3162371) (lf 136354743648356)) (node (lf 4228243495) (lf 68725987057749) (lf 3342667) (lf 4228243495))) (node (node (lf 13355835527) (lf 68723570810925) (lf 15638257865) (lf 15771861020)) (node (lf 10671546503) (lf 1630279) (lf 16712114389) (lf 138550679928886)) (node (lf 88858040197222780681601030) (lf 53331750395977) (lf 3326223) (lf 88858040197222780681601030)) (node (lf 1369121227842879504) (lf 8265136760400524181660) (lf 3539297) (lf 1369121227842879504))) (node (node (lf 110512261111941) (lf 139100905971885) (lf 1941613) (lf 12080021539)) (node (lf 981871590655615122) (lf 1646665) (lf 16577650871) (lf 126457259802696)) (node (lf 89464347826477860678582280) (lf 745491) (lf 3195179) (lf 89464347826477860678582280)) (node (lf 1482805) (lf 140202699579599) (lf 3211631) (lf 1482805)))) (node (node (node (lf 1597575) (lf 1396146674501730326) (lf 9003074085041038983332) (lf 3178881)) (node (lf 936845489248239752) (lf 140200551833775) (lf 16040911023) (lf 125355600674856)) (node (lf 303139) (lf 1053962173398220994) (lf 140203773386943) (lf 138552827412566)) (node (lf 11879686309) (lf 2040021) (lf 3227973) (lf 11879686309))) (node (node (lf 13221798021) (lf 1531963) (lf 57731273498697) (lf 86871887822876)) (node (lf 14295670933) (lf 55531042054213) (lf 2056437) (lf 136351522422836)) (node (lf 810742502202318980) (lf 7449747535) (lf 3252619) (lf 136354877866086)) (node (lf 7449600047) (lf 123709890978005) (lf 3490133) (lf 7449600047))) (node (node (lf 7305658333200028598407) (lf 12685107357) (lf 15638241481) (lf 92369580261406)) (node (lf 14429642887) (lf 47833655336967) (lf 16980549813) (lf 14362894422)) (node (lf 127005875314855) (lf 14027448465) (lf 3490079) (lf 127005875314855)) (node (lf 1450159) (lf 69825498701911) (lf 3457381) (lf 1450159))) (node (node (lf 7379454313395251101828) (lf 1564735) (lf 16980484325) (lf 14227767331)) (node (lf 85837127663781805736280084) (lf 12101532530700077023240) (lf 17114833147) (lf 139651399532616)) (node (lf 1044931881915957412) (lf 14832803989) (lf 3440943) (lf 1044931881915957412)) (node (lf 1387141674337476628) (lf 8265145767599913156766) (lf 3252619) (lf 1387141674337476628)))) (node (node (node (lf 1409359877) (lf 135802505322663) (lf 1612345848116068390) (lf 86871082516496)) (node (lf 10403111059) (lf 12819341489) (lf 140203773452495) (lf 136350717116456)) (node (lf 29139809902597) (lf 5167947789) (lf 1148555359906676926) (lf 15033262176)) (node (lf 15906218149) (lf 1794139) (lf 3375433) (lf 15906218149))) (node (node (lf 2617434119) (lf 12819325083) (lf 57731273269289) (lf 100066027552796)) (node (lf 30238650327059) (lf 11953868503918762827780) (lf 2023651) (lf 109963377180726)) (node (lf 1368103) (lf 14966989007) (lf 3350935) (lf 16644923512)) (node (lf 12819243183) (lf 139103053766813) (lf 3490135) (lf 12819243183))) (node (node (lf 40134925950983) (lf 139100906021021) (lf 15638012073) (lf 117658348077086)) (node (lf 118208171532423) (lf 127007486189767) (lf 16712130791) (lf 1925315)) (node (lf 819750800968704134) (lf 15101206729) (lf 3309863) (lf 819750800968704134)) (node (lf 1450157) (lf 140202833862875) (lf 3408231) (lf 1450157))) (node (node (lf 918820095555379332) (lf 69823216672815) (lf 16980484269) (lf 15435874339)) (node (lf 1302559) (lf 14027399365) (lf 17114816699) (lf 126458065109076)) (node (lf 10994736881380318609442) (lf 1540282755446259734) (lf 3473717) (lf 10994736881380318609442)) (node (lf 99517816152213) (lf 15504023779) (lf 3473785) (lf 99517816152213)))) (node (node (node (lf 4630683653) (lf 1107989974220161174) (lf 131407143297191) (lf 13087408144)) (node (lf 29139004465157) (lf 1556656) (lf 16040960209) (lf 13087703092)) (node (lf 55528894275589) (lf 15906513101) (lf 8523849825) (lf 139653010145376)) (node (lf 1433647) (lf 1810525) (lf 3162443) (lf 1433647))) (node (node (lf 9597689991) (lf 1548349) (lf 66527500509225) (lf 117658213859356)) (node (lf 47832446984199) (lf 125908377247941) (lf 1859763) (lf 125356540198966)) (node (lf 56628540153895) (lf 16040845519) (lf 3547567) (lf 17047576702)) (node (lf 12819226767) (lf 139103322218653) (lf 3408225) (lf 12819226767))) (node (node (lf 11342520455) (lf 12684992669) (lf 1941739) (lf 136350046027806)) (node (lf 32437673631771) (lf 127007486173319) (lf 17114783959) (lf 116561655005256)) (node (lf 1384489) (lf 712789) (lf 3457321) (lf 1384489)) (node (lf 12550840499) (lf 140202833862815) (lf 3178861) (lf 12550840499))) (node (node (lf 9961593105863934074886) (lf 17114325179) (lf 9298226494919463764140) (lf 17046683683)) (node (lf 999886538786652302) (lf 1679555) (lf 139104127525053) (lf 138552693194836)) (node (lf 1532079) (lf 1108007568553853078) (lf 3408183) (lf 1532079)) (node (lf 1098981675319574676) (lf 1603340847951945764) (lf 3219847) (lf 1098981675319574676))))) (node (node (node (node (lf 1204357) (lf 34638441930791) (lf 8707908163813707907236) (lf 3383707)) (node (lf 792713258540826760) (lf 17114325167) (lf 13503584176538449985582) (lf 116559507521576)) (node (lf 53328528793629) (lf 1925327) (lf 1139544861982818492) (lf 14362173526)) (node (lf 4094009381) (lf 16711950549) (lf 3350935) (lf 4094009381))) (node (node (lf 13221601413) (lf 66524279136309) (lf 9076870067985174806694) (lf 136349106503696)) (node (lf 12147990677) (lf 1613893) (lf 130857454665904) (lf 125356405981236)) (node (lf 125906229469349) (lf 14832738445) (lf 3187075) (lf 138553766936676)) (node (lf 3154436111) (lf 53332555767837) (lf 3375445) (lf 3154436111))) (node (node (lf 11208417415) (lf 68723570810909) (lf 15638257833) (lf 136349911810076)) (node (lf 12282224791) (lf 47834058006599) (lf 16712114357) (lf 139650191573046)) (node (lf 100617059377319) (lf 53331750363153) (lf 3178773) (lf 100617059377319)) (node (lf 11879702697) (lf 9298154428528259072156) (lf 3375461) (lf 11879702697))) (node (node (lf 11342585993) (lf 139100905971869) (lf 68726792429645) (lf 12214255651)) (node (lf 981886983818403986) (lf 40136939708425) (lf 2039929) (lf 15772221512)) (node (lf 89464347826477860678565896) (lf 1744981) (lf 3244331) (lf 89464347826477860678565896)) (node (lf 33538930286629) (lf 122609976598687) (lf 3244399) (lf 33538930286629)))) (node (node (node (lf 1597587) (lf 11437260579666835849238) (lf 1892455) (lf 3211649)) (node (lf 1204243) (lf 140200551833759) (lf 17114718415) (lf 126455112319016)) (node (lf 319523) (lf 1679437) (lf 1148555360443678942) (lf 139652339056726)) (node (lf 12685025453) (lf 1843401) (lf 3293509) (lf 12685025453))) (node (node (lf 1105927) (lf 4228358203) (lf 57731273498665) (lf 10469269532)) (node (lf 117110136348821) (lf 46734143692805) (lf 2007267) (lf 138550545711156)) (node (lf 1026915284316102788) (lf 7449731143) (lf 3260675) (lf 138553901154406)) (node (lf 7449468943) (lf 139103322218715) (lf 3539285) (lf 7449468943))) (node (node (lf 1122313) (lf 16980091067) (lf 15638241449) (lf 98966650126366)) (node (lf 14429905047) (lf 56629748359175) (lf 16443547829) (lf 15033983072)) (node (lf 127004935774343) (lf 14027432137) (lf 3522847) (lf 127004935774343)) (node (lf 11879686313) (lf 53332690001951) (lf 3506533) (lf 11879686313))) (node (node (lf 24740957921293) (lf 34638576148511) (lf 15906676941) (lf 14362001443)) (node (lf 85837127663781805736230924) (lf 12101532530700077006856) (lf 16980599003) (lf 117661971955796)) (node (lf 8560081976655523119240) (lf 121510330671253) (lf 3178801) (lf 8560081976655523119240)) (node (lf 1387139475112755220) (lf 1843297) (lf 3375481) (lf 1387139475112755220)))) (node (node (node (lf 4630585349) (lf 135801968320663) (lf 13208364209916567142438) (lf 92368640737296)) (node (lf 1220629) (lf 12752224432) (lf 140203773452463) (lf 138549740404776)) (node (lf 55528894308389) (lf 7315496973) (lf 1148553160883421374) (lf 15772418144)) (node (lf 12684992653) (lf 14967087323) (lf 3408201) (lf 12684992653))) (node (node (lf 4764917767) (lf 16845889723) (lf 66527500738633) (lf 13087506460)) (node (lf 47832446984211) (lf 11953940561512800755716) (lf 2023603) (lf 116560447045686)) (node (lf 30239724216359) (lf 16040730831) (lf 3375365) (lf 16912449643)) (node (lf 16040468655) (lf 139103322218709) (lf 3539287) (lf 16040468655))) (node (node (lf 40133315338245) (lf 12685058221) (lf 9150634525732254580904) (lf 123155906297886)) (node (lf 118209782145159) (lf 127008023060679) (lf 16712130775) (lf 16644595832)) (node (lf 1035927981531660455) (lf 14027399313) (lf 3375401) (lf 1035927981531660455)) (node (lf 1450153) (lf 140202833862871) (lf 3424615) (lf 1450153))) (node (node (lf 918828892453707908) (lf 69823216672799) (lf 15906480301) (lf 1925155)) (node (lf 52231030431767) (lf 647245) (lf 2072701) (lf 14227955796)) (node (lf 1433773) (lf 14967038151) (lf 3506485) (lf 1433773)) (node (lf 134702322458773) (lf 1876069) (lf 3506553) (lf 134702322458773)))) (node (node (node (lf 4630814725) (lf 1107986125593821334) (lf 9076870068535266394310) (lf 117657408552976)) (node (lf 46732801187861) (lf 1540272) (lf 16040960177) (lf 109963242962996)) (node (lf 88255274378863047984037892) (lf 14027432077) (lf 8523817057) (lf 126459138850916)) (node (lf 3288719399) (lf 53332555817045) (lf 3195211) (lf 3288719399))) (node (node (lf 10134560903) (lf 33539064504349) (lf 15638257893) (lf 123155772080156)) (node (lf 10256777031044682629126) (lf 125908377182341) (lf 1126035163149254834) (lf 126456051843126)) (node (lf 56627600613383) (lf 8781650092566125265038) (lf 3383707) (lf 138555109113976)) (node (lf 16040583343) (lf 139103053717709) (lf 3440993) (lf 16040583343))) (node (node (lf 13490004103) (lf 16980091053) (lf 1958123) (lf 138549069316126)) (node (lf 50029859676187) (lf 127008023044231) (lf 17114783927) (lf 117661166649416)) (node (lf 22542605918217) (lf 745557) (lf 3506473) (lf 22542605918217)) (node (lf 12148170899) (lf 140202699612375) (lf 3244397) (lf 12148170899))) (node (node (lf 113810124972175) (lf 12819292335) (lf 1957999) (lf 98967321215016)) (node (lf 999903581552459926) (lf 1794253) (lf 1139548161054703836) (lf 139652204838996)) (node (lf 1925295) (lf 1761493) (lf 3473719) (lf 1925295)) (node (lf 1098977826827436180) (lf 1603338648727093284) (lf 3391869) (lf 1098977826827436180))))) (node (node (node (node (lf 1597573) (lf 1396149973103861798) (lf 9003056068993060733092) (lf 3408255)) (node (lf 936845489248256140) (lf 17114325151) (lf 17114718439) (lf 117659019165736)) (node (lf 53328528793617) (lf 1794243) (lf 2089087) (lf 15772336214)) (node (lf 7315365933) (lf 1843413) (lf 3547567) (lf 7315365933))) (node (node (lf 11074183301) (lf 66524279136297) (lf 1908841) (lf 138548129792016)) (node (lf 14295474325) (lf 46734412161093) (lf 129757943038128) (lf 126455917625396)) (node (lf 125906229502117) (lf 1695823) (lf 3195139) (lf 139653278580836)) (node (lf 7449468967) (lf 68725987057693) (lf 3391829) (lf 7449468967))) (node (node (lf 13355901063) (lf 11658900734477227884572) (lf 136904835915945) (lf 138548935098396)) (node (lf 14429708439) (lf 56630151028807) (lf 16980549861) (lf 13423370312)) (node (lf 127005338443943) (lf 14027448521) (lf 3277079) (lf 127005338443943)) (node (lf 11879702697) (lf 1826911) (lf 3391845) (lf 11879702697))) (node (node (lf 13490069641) (lf 139100905906333) (lf 68726792429613) (lf 1597475)) (node (lf 33537051025429) (lf 12101532530700077023300) (lf 206716307046456) (lf 136352864600136)) (node (lf 128104984289447) (lf 6241820693) (lf 3309867) (lf 128104984289447)) (node (lf 33538661720085) (lf 140202699579551) (lf 3285391) (lf 33538661720085)))) (node (node (node (lf 106662426886276) (lf 1396149973036613654) (lf 1612349146718330950) (lf 3342721)) (node (lf 1543675923) (lf 140200551768223) (lf 17114718383) (lf 11275165736)) (node (lf 1351717) (lf 5436448837) (lf 1148555360443678910) (lf 125359358771296)) (node (lf 15906250925) (lf 2040033) (lf 3342661) (lf 15906250925))) (node (node (lf 4764803079) (lf 12685107379) (lf 66527500755017) (lf 92369446043676)) (node (lf 117110136283269) (lf 55530236715013) (lf 2007219) (lf 139650057355316)) (node (lf 1026919682362613892) (lf 5302181903) (lf 3293443) (lf 139653412798566)) (node (lf 91277957943850287122137102) (lf 123709890977949) (lf 3359063) (lf 91277957943850287122137102))) (node (node (lf 22541129293831) (lf 103916399665309) (lf 136904835899561) (lf 109961766567966)) (node (lf 118209782145171) (lf 56630687883271) (lf 16443416757) (lf 15302418532)) (node (lf 127005875364007) (lf 15101206733) (lf 3178789) (lf 127005875364007)) (node (lf 11879686313) (lf 69825498701855) (lf 3539301) (lf 11879686313))) (node (node (lf 24740957888517) (lf 69823216705591) (lf 15906676909) (lf 15033172003)) (node (lf 990895282651873428) (lf 13490512069) (lf 16980598971) (lf 123159530176596)) (node (lf 1044931881915957384) (lf 1098999269653250196) (lf 3375413) (lf 1044931881915957384)) (node (lf 1387141674136010772) (lf 12986944728738600452128) (lf 3408249) (lf 1387141674136010772)))) (node (node (node (lf 2483134469) (lf 855784546461073558) (lf 131407277777063) (lf 98965710602256)) (node (lf 29139004465171) (lf 1556668) (lf 140203773255855) (lf 139649252048936)) (node (lf 55528088969221) (lf 14027432133) (lf 9408965512754617893054) (lf 136354475212896)) (node (lf 15906349229) (lf 14967070875) (lf 3457353) (lf 15906349229))) (node (node (lf 4765048839) (lf 16845856923) (lf 66527500738601) (lf 109961632350236)) (node (lf 30238650327047) (lf 11953940565911115702276) (lf 2056419) (lf 117659958689846)) (node (lf 56628003282983) (lf 14966972615) (lf 3416479) (lf 16913358972)) (node (lf 12819226791) (lf 139103322218701) (lf 3318163) (lf 12819226791))) (node (node (lf 40134925950981) (lf 12685058205) (lf 893035) (lf 125354929586206)) (node (lf 10067542152) (lf 118210990497927) (lf 16712130743) (lf 16913031292)) (node (lf 1035923583082487942) (lf 15101206673) (lf 3408169) (lf 1035923583082487942)) (node (lf 1450129) (lf 140202833862863) (lf 3457383) (lf 1450129))) (node (node (lf 1171471) (lf 12819325111) (lf 139104127590573) (lf 16643981347)) (node (lf 86441664369572614550798358) (lf 1486246157188972620) (lf 8389500989) (lf 15772319828)) (node (lf 1532077) (lf 16577716439) (lf 3522869) (lf 1532077)) (node (lf 846776247694688404) (lf 57731139018789) (lf 3539321) (lf 846776247694688404)))) (node (node (node (lf 78582687194285503361908741) (lf 1107989974220062870) (lf 9076870068535266394278) (lf 123154966773776)) (node (lf 46732801122309) (lf 1614019) (lf 130857723298000) (lf 116560312827956)) (node (lf 99517413531813) (lf 14832738501) (lf 8389599329) (lf 15301697636)) (node (lf 4228259887) (lf 53332555816989) (lf 3244363) (lf 4228259887))) (node (node (lf 11208302727) (lf 68723570860085) (lf 128108608659625) (lf 125354795368476)) (node (lf 12282159251) (lf 7822338331541218279556) (lf 16980582645) (lf 15772074038)) (node (lf 56628540203047) (lf 1712209) (lf 3522823) (lf 139654620758136)) (node (lf 8781505959783715618958) (lf 139103053717661) (lf 3490145) (lf 8781505959783715618958))) (node (node (lf 110512261111943) (lf 16980091037) (lf 1925347) (lf 139648580960286)) (node (lf 102815008792731) (lf 7896134315035445444742) (lf 16577781975) (lf 123158724870216)) (node (lf 89464347826477860678582308) (lf 696339) (lf 3522857) (lf 89464347826477860678582308)) (node (lf 12550856883) (lf 122610245099679) (lf 3342701) (lf 12550856883))) (node (node (lf 113810124955783) (lf 12819292319) (lf 69826438291535) (lf 100066832859176)) (node (lf 999903581552427150) (lf 1925325) (lf 1139548161054703804) (lf 123159664394326)) (node (lf 128655344124076) (lf 1843415) (lf 3506487) (lf 128655344124076)) (node (lf 9002857884217955877012) (lf 13134568226422339960868) (lf 3416479) (lf 9002857884217955877012))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85e10b84b5043d 0x80210fc5f10b79 0x86a0fbc1f7095e 0xa140bf45bd83b2) (w 0x17fc2e3474384f6 0x141425585028e8b 0x141612b81fa8a07 0x164c2d7c6050b5d)) (q (w 0x14e42eb84128e8f 0x10cc09d83730b62 0x18142bc45398592 0x17f62ff85fc8e93) (w 0x101620284ad0815 0x9ce1398135040d 0x153c2b2811d02e6 0x148c29485250a56))) (q (q (w 0x2e4104440b8002 0x132427584fc8a9f 0x28c054800e8e97 0x180e30286028e9b) (w 0x1bc23a7c4a903f5 0x1cf23a8c6fb08d6 0x13f23a9c4c50996 0xa0c0bf47558962)) (q (w 0xe4436d475784f2 0xe2437c47598716 0x1a7a3adc7590dce 0x14023aec69d0712) (w 0x17ec2ce475f89d6 0x1a141c386888b3b 0x964265875e8ec3 0x1b7c1c486ee8ec7)))) (q (q (q (w 0xe341c386da8ecb 0xe0437f47658eca 0xe3436e47678dbe 0x1d9e3b3837f0ed3) (w 0x1442025c2d70095 0x17a42d8476b850e 0x1d242b7476d8bae 0x86a3b8c2070edf)) (q (w 0x169a3b9c4dd051a 0x8940f645a78bfe 0x16fe2e085be8eeb 0x1ad23bbc4eb09fd) (w 0x1c3a3bcc6b30712 0x12d40fd477b8852 0x1dfe0e6817e8efb 0x1e0637b87430df9))) (q (q (w 0x6960d481a5040d 0x81a0d4c1d50539 0x135438645798af2 0x2ac37c44d589a2) (w 0x11ac28147838d56 0x12bc25c84fe8f0b 0x12fc26486f88f0f 0x132c264869e8f13)) (q (w 0x159c2db85a08f17 0x5fa2d0c17305ee 0x93412e845d091e 0x1e3e27f84a10f1b) (w 0xa6a3c8c1490439 0x75414a47938e86 0xb5e16b800e8f2b 0x14023cbc4c90a01))))) (q (q (q (q (w 0xa6a3ccc4cb04b2 0x1e76328879b850e 0x15a60b985330ad1 0x1dc611287710ee9) (w 0x1e7e2b885ff0bdd 0xa5a3d0c4dd0435 0x132c28047a38502 0x13bc0bf47a584ca)) (q (w 0x1ea60c5817e8f4f 0x3a2b8c5ff0ae1 0x11c428145ff8daa 0xe4438446d58782) (w 0xe0c36e47ab8702 0x16a23d5c7ab0dce 0x5fa3d6c5cb0bd2 0x17042d547af8512))) (q (q (w 0xb5e15082d68b57 0x17423d8c1d502e1 0x104c2e287b38c0a 0x1ede27683988f6b) (w 0x8723dcc46b0941 0x159c0b947bb89ba 0x13241da875e8acf 0x1efe25784fc8f7b)) (q (w 0x12823e0c1d50535 0x7540b747c38326 0x97c14e47c588a6 0x18062f886008f8f) (w 0x178a048c091001d 0x14322cec2f70b3a 0x17ac29447c989d6 0x1f3600085650f97)))) (q (q (q (w 0x946128826302fd 0xbdc00087cb0b3d 0x3841d983988f97 0x94c133817e8733) (w 0x99e08a83fc84a7 0x166a298c5330a61 0x14ce17b85410bf2 0x14de29b85c707f1)) (q (w 0x16ca2a0c1df0979 0x4540af45b38b82 0x45421c83fc8b8f 0x1f4613b82968f9f) (w 0x128419884750615 0x127a3e9c2a1094a 0x11ec3eac4a5031e 0x13cc0bf47d7893e))) (q (q (w 0x16662e085988fb3 0x58c175855d8aba 0x1f7623184a08fb7 0x23efc4c509d1) (w 0x15e2294c52b0a52 0x1304200452b8a7a 0x6dc0d882948a7b 0x1f861ac849e8af3)) (q (w 0x1284252831b08f5 0x1f9619f84a48fc7 0x15623f3c1d903f1 0x14ec2af421f843e) (w 0x157e29d85808ab3 0x15da2c0c14702fd 0x1f340b9453b8a76 0x15962b281728aef)))))) (q (q (q (q (q (w 0x5fa2cfc59f05ed 0x93c0bf47cd8492 0x17a42cb424f84c2 0x165e23b840284c3) (w 0x148e29285230001 0x143a292c5e90ab5 0x2c41b9455b8502 0x1f6623087d88fd3)) (q (w 0x5823f5c4eb0a1d 0x13a23f6c1150872 0x1fc620c87ef89a6 0x1c2a302c6050aa9) (w 0x130c3f9c6fb06b6 0x1fc61c187f1097e 0x1bf23e6c2550f99 0xcc43eb47f58a36))) (q (q (w 0xe4416f830505f2 0x134c27484c10706 0x106c20c80490542 0x57a20cc7f109ea) (w 0xc6c250441b8ab2 0x62c14e47d7894a 0x9c3fbc12d0fe3 0x117c25e47f983f6)) (q (w 0x7243e647fb88c2 0x1d0a3fec29b052e 0x74614b829d03a2 0x13fc25c818b03f1) (w 0x9c3a747ff831e 0x200625481d90fce 0x200e06d80dd0b41 0xff22e4c6010b91)))) (q (q (q (w 0x62c0fb46018556 0xf542884805853a 0x1f32403c4e30502 0x5fa404c2590e6e) (w 0x1022405c24b04b6 0x4b40fc480d854a 0x7e2407c17703b6 0x12410e47f98ff2)) (q (w 0x12042d04047808e 0x15f4107448188fe 0x20460e5829a8b43 0x204e04e824503dd) (w 0xa6c14e827d1015 0x5fc40587d0902b 0x205e40a81d30396 0x168613a80b90b41))) (q (q (w 0x1d5a40cc46309fd 0x206e14b829d03a6 0x17422ebc5e90bad 0x3240ab45d18c0a) (w 0x181610c821b0362 0xa0428784170431 0x204e2b98812882f 0xa6a2e5c5e90b95)) (q (w 0x12e40fd45e98362 0x9f40e9817e903b 0x207e14b829d04ee 0x20861b985af0bd9) (w 0x8e2411c2c30825 0xa0410c40df81be 0x2443a7482589ba 0x76410c82171002))))) (q (q (q (q (w 0x1d3e28c873a8123 0x89c35f85bd09ba 0x6c43e688090e66 0x17a43e648018536) (w 0x1143a686d3104f 0x1b8a369c2971002 0x1f323a6c43b0862 0x76410a85e90ff6)) (q (w 0x55c0be87fc842b 0xe3401084e100d6 0xfc0ad80d70b7a 0x7640fe821501ae) (w 0x1ac35f882680d7 0x1ccc413406b844e 0x1ae14b86d300d6 0x35c0ec803f02a5))) (q (q (w 0x74c14e421583f6 0x1e0e1ad87828da7 0x8541bf870903c6 0x6dc39987cd02b6) (w 0x1ff60228152842b 0x1d0a108c1b70422 0x1464362880183a6 0x200414e48278d7e)) (q (w 0x20a623584fe9003 0x206c1488235101e 0xa7441386c31002 0x1afc0a987cd0006) (w 0x1cda400c15b036e 0x118422d882b89fe 0x1f9c14e818b02fe 0x1fec0bf482d9012)))) (q (q (q (w 0x7643f3829d0316 0x20bc3a787cc905f 0xa0413b8213105a 0x84410a82271002) (w 0x1ae0ad806b036e 0x1ad4108c1d91049 0x84e37c86fd044e 0x1c3411382110d6d)) (q (w 0x846109835b0e12 0x5fc3e687f10fcd 0x84e383827704fa 0x24412c85190e15) (w 0x1adc10982170192 0x84438486cb044e 0x1bea109c38706fe 0x32404882590a32))) (q (q (w 0x20b2048c6c9042e 0x24413b827d0a32 0xd6c37c82270d6a 0xdfc1c382110426) (w 0x1ccc11386be8123 0x954413829c8423 0x20a43fc42138e86 0x1ffc0bf81db046a)) (q (w 0x1ea210ac29d0366 0x76c14e87a98366 0x20a2100c1fb0402 0x72c3e647f1846a) (w 0x200614b829b0ff3 0xa5a035c06b0121 0x1b0c048c259042a 0x89c048873c842b))))))) (q (q (q (q (q (q (w 0xe3c108815b042a 0x109425b850e8123 0x1d0c408421589b2 0x12b425d81f8904f) (w 0x20b6243850c8977 0x20be37c835b0e11 0x20c61c7838706fe 0x20ce14d81b50a1d)) (q (w 0x20d622583530949 0x128a298c5310001 0x20de0e5829b037a 0xa5a41cc05905d9) (w 0x200241dc23b04d6 0x89c28c86c50426 0x84e1c782111062 0x132c3a982270d85))) (q (q (w 0x862048c2130122 0x207a109c27d0bd2 0x76410985e98f9a 0xe3c03584a90e66) (w 0x12a42ad47538122 0x11743a788018956 0x12a40ec82130bd2 0x2441c7875300d6)) (q (w 0x1cdc404881e8bd3 0x1ac25484cb0426 0xe3c04885e903b2 0xa6c13e87cc80d7) (w 0x146439b4091853a 0x10522f4c73b0427 0x121c0ab47538592 0x13742878219091e)))) (q (q (q (w 0x8c614482311063 0x143a144c28b0f5d 0x6e410c47af88fa 0x1374275828b0a1e) (w 0x20fe0d88216907b 0x16f2420c2c90825 0x143a421c28109ba 0x1d5c14d48458fb2)) (q (w 0x17562f885d4908f 0x9340bf827d1021 0x8a435485f184ba 0x32410d481180d6) (w 0x72c0bf81df0462 0xa0414d818d0502 0x1aa40ad85190d5e 0x8a403588110d5a))) (q (q (w 0x137428c86ae8463 0x8a440886ad0462 0x9340bf423180d6 0x1aa440f481184ba) (w 0x8c6118806b0452 0x5ee0ba817b04d1 0x9a640881b50fd5 0x1072424c4b90a1d)) (q (w 0xe1c37c484b87e6 0xa6a426c23106b6 0x1be241fc27d107e 0x1d1c175484f86b6) (w 0x21460e588108e8f 0x8c4426837f0e11 0x15362c3854c8463 0x1a62118c38f0461))))) (q (q (q (q (w 0x1b02426c6ab044e 0x2134429c2290446 0x1ac118838f109b 0x144424787d880d7) (w 0x2e436142318a2a 0x1fe440f48558cba 0x95436940918122 0x215e25b84088ff3)) (q (w 0x80425c845b09fd 0x80612c829703f6 0x144e28984b10a29 0x145637482ab0e49) (w 0xb8224cc45d0931 0xa8416f42e18542 0xafe14f82be85bf 0x11ea160c29f0581))) (q (q (w 0x294282447b88b6 0x11a622b84688a0b 0x12120a1c10d0285 0x1164241448588b2) (w 0x476085811c8907 0x21022cbc4c70b2d 0x98c3ff48598856 0x1f4e0bc87d28fff)) (q (w 0x120220bc4dd082d 0x42c205448188b2 0x14be29780008817 0x2293c5270001) (w 0x14d400f40018a5a 0xe629f8038803f 0x5ca296c56102e5 0x15ac0d741738ac6)))) (q (q (q (w 0x14d62cd82f6835f 0x152a17bc5a305ed 0x161c2a4453f8b82 0xe62c380388a93) (w 0x14b22a5c5f90bc1 0x17e429a452d8bf2 0x149e2fd85268a6b 0x162a0b9c5fb02e5)) (q (w 0x179c00045618bd6 0x158e2db858c8003 0x150a297c5b70a5d 0x16142c145438b0a) (w 0xc06180800e8ad7 0x3a14fc29f001d 0xa8400745838cce 0xa8e151800e8543))) (q (q (w 0x3a17dc2fb001d 0x1a040074307860e 0x161e367800e8b0b 0x3a2c5c6c7001d) (w 0x1b5c007458d8d92 0x168e36c800e8b37 0x3a2dbc6cb001d 0x1b4400745c18d62)) (q (w 0x179e366800e8bc3 0x3a2f5c69b001d 0x18d400745f98c36 0x36006830a801f) (w 0xc2a003c0070615 0x132c3ff400b8016 0x9a614982688617 0xffa2fdc11503d9)))))) (q (q (q (q (q (w 0x4540f4461b822a 0x17fa333c5710c6b 0x1ccc003800b001a 0x1a6e2af82088d03) (w 0x1ac613a82250a9d 0x12bc41880c90f41 0x121c25046c78956 0x10d439346c9888a)) (q (w 0x10d436d46cb8dd6 0x51c3ec46cd8de2 0x1b24287841f08de 0x11341f984d9090e) (w 0x1b46142829a8d9f 0xa6a134c81104d2 0xa941b746d784fa 0x1e8613482968db3))) (q (q (w 0x2160d981bb0109 0x76c3ffc02703f1 0x6cc0bf880f901e 0x80414e82970616) (w 0x216e2c482b29063 0x1f2e1af835d0f95 0xff242ec51b0e7d 0xda404a81f7021e)) (q (w 0x7aa42fc5a70e8a 0x63c3d348618ae2 0x15da0c7c5030a02 0x144209bc137027a) (w 0x132c41847a789d6 0x203c0fd483184b2 0x4ec208480f83b6 0x11f41e3850c90c7)))) (q (q (q (w 0x434085815e90cb 0x13b41ef839890cf 0x21a629285f28733 0x1a02435c4db0f4d) (w 0x13bc280486d87ba 0xf9c143886a90df 0x21ce09d841290e3 0x140419183b10d01)) (q (w 0x1a0243ac4eb0eee 0x82a1efc3e507be 0x2c2d148778272 0xa6243cc73b000e) (w 0x11cc3bb487b850e 0x11a243fc74310fb 0x14d622b85350bb6 0x70e0e1852d0ad9))) (q (q (w 0x11a22b6c01b07fd 0x14c42c745db8306 0x7ea440c01b0566 0x67c103488383b2) (w 0x221e01a8412910b 0x6760d0819d0821 0x139c1fd85cb0be5 0x132c12c88828343)) (q (w 0xce01988869113 0xaca443c3e70cb9 0x221c3a0488b861e 0x223624384a4910f) (w 0x1dda2b6c1170ad9 0x1f9a447c4cb04b2 0xa52448c4cb04b2 0x15a42ef48938502))))) (q (q (q (q (w 0x144a2b4c4570bb6 0xb5420e45db890e 0xfea44ac4870886 0xac14f445788ae) (w 0x2266239812c912f 0x161a44dc01902c1 0x2276003800d0016 0x1daa44fc5990be9)) (q (w 0x1dae3a0865d110e 0x17ca314c1d70c51 0x98c43e45f38bae 0xb6419e487d8996) (w 0xf9403e834b0912 0x8c40e9829880fb 0x53c20f433d850e 0x2c2db43e58916))) (q (q (w 0x2286383800d000e 0x1a0213fc27f0529 0x8c21e0c3c10766 0x1d0c42248a38e86) (w 0x104a422c1d30396 0x4ec2168863065a 0x110c24387d6865b 0xfba452c487108a)) (q (w 0x13bc27f48a7867e 0x94423984fe9153 0x2c44b48ab82fe 0x22b62af85d8912f) (w 0x208c1bd48af840e 0x14ae29585549047 0x21e639d800d10f1 0x22c60e981cb02fd)))) (q (q (q (w 0x1174230850d0e75 0x22d643e87429167 0xdea45bc8b10529 0x1ffc0fd48b98586) (w 0x206611d88188fff 0x22ee23883bd0e95 0x22da1b6c36d03fd 0x22640fc480f901e)) (q (w 0x12c425a84ff0ffe 0xaa423283f89133 0xb0619082c0917b 0x103a45fc1410415) (w 0x862195c32b0652 0x136c44a48c1828a 0x107420c841e912b 0x85a461c4d10833))) (q (q (w 0x5fa462c1330162 0xa740d9830b0fe2 0x1fc6263869104b2 0x20163a182551009) (w 0x1faa100c4cb0401 0x11ac27e48c789ba 0xa0426e87a09193 0x17c62f8881e8f43)) (q (w 0x1fc414b48cb8d22 0x1fc634882591062 0x2336112838f0d25 0x19fc3f888cf8cfa) (w 0x121c42247f19196 0x233433f48cb89b2 0x1f3433e822f0c0a 0x72c458827b052e)))))))) (q (q (q (q (q (q (q (w 0x19fa466c6911196 0x134426e8693044a 0xa5c3e6867d119a 0x1a440e588b104f6) (w 0x1f34467867e84f7 0xa6c14e8281050a 0x1a4a13dc69104f6 0x9ec34b838f0a32)) (q (w 0xba213dc7f10d2a 0xdfc34347f18556 0x233e23684a6919b 0x1dda468c51f0d29) (w 0x123c4088295093a 0x1b1e36388d38fd6 0x22d43bb846b101d 0x1a5c34a84cb04b2))) (q (q (w 0xa5a46ac51d0a3e 0x1a3246bc7f90e86 0x235246cc683085e 0x162415a48d58d22) (w 0xa0436342b58a46 0x147c34b869509ba 0x1b1e34986910a3a 0x236e343835b0d09)) (q (w 0x7ea46ec3830716 0x237436348df899e 0x1a4a363c27b0d12 0x19f411288e191ba) (w 0x1a2446a88e091c7 0x1b1c33f88e304f6 0x1b1e1f9840284f7 0x234a46ac44909d1)))) (q (q (q (w 0xb241b948e3916a 0x2126424882491cb 0x55a473c14f092a 0xefc3af48e9808a) (w 0x1db420748eb84be 0x1d5446a48ed86e6 0x1e9a3aac4c108d6 0x1ecc20748ef89a2)) (q (w 0x23ce0d8815691e3 0x140a2c9c59305d5 0xaac1b448f5876a 0x23e6086820691ef) (w 0x144a47dc7490bd9 0xd5c1f848fd891e 0x124c169841c91ff 0x4940fb490189b2))) (q (q (w 0x20b626c882c9207 0x1234482c3d70a25 0x242604e81ea920f 0x1092485c25f0a05) (w 0xf6c289490d8926 0x12341f48512921f 0x13ac12e84fe9223 0x9ac1044913898e)) (q (w 0x11de23b8912922b 0x1442489c53b0b9d 0x7ea11bc2370466 0x130446a4917898a) (w 0x704135829a91ab 0x246e29f857e9233 0x13a425684871185 0x238a461c4d30882))))) (q (q (q (q (w 0x10ec27348e38996 0x247e0558200923b 0x822490c4c71191 0x6a248dc0f71236) (w 0x10dc273492384b2 0x6dc14d4925844e 0x22a2493c1c702d6 0x6cc25148a988d6)) (q (w 0x20a626388289253 0x144a475c4c911d5 0x108a495c333066a 0x20a216ac4df05aa) (w 0x1292496c4eb04ca 0x1244250492f868e 0x24ce0ad84549263 0x22a49ac92b0945))) (q (q (w 0x17bc273493783ae 0x131c27588c89273 0x1dcc25c85109193 0x1a43e24773851a) (w 0x24ee25f84e88f8b 0x1d2a49ec281042d 0x2ac444474b876a 0x2506220893a927f)) (q (w 0x24e24a1c4c109d1 0x14324a2c2290e8a 0x2144250494787aa 0x1632428c46b1052) (w 0x1bdc0058007001a 0x1dfe0e2877e9293 0x15024a5c4d90839 0x1364211454189c2)))) (q (q (q (w 0xac095494d890e 0x26404f85308257 0x8ce11980e4929f 0x3ea463c289118d) (w 0x1db41b940fb8466 0x2302119c2c910b2 0x19d4048476d84fa 0x254606a87909183)) (q (w 0x19ba4a9c10b0c01 0x147433d49558a3e 0x256633a85f092af 0xf1c289495b8cf2) (w 0x2c006858292bb 0x24644334583800e 0x17dc2af855911f2 0x1994113843b09ce))) (q (q (w 0x248c33048679182 0x19a41c7867710ce 0xd6c3354867871a 0xe0c33688c18716) (w 0x257e09385969233 0x121c4b0c4d90fd5 0x20a40ea880e92c7 0x132c33a8259052a)) (q (w 0x19ec2758675116a 0x19bc48c86770a3a 0x11f44ae480f90ce 0x257622884e890cf) (w 0xdea4b2c321057d 0x121c3f149678162 0x1fe441387cc92d3 0x146433d87f991ae)))))) (q (q (q (q (q (w 0x19dc40786790cea 0x1674242480f9232 0x209e0e0829c8b3b 0x5ba46bc2810f81) (w 0x25524b5c1d5088a 0x19ac1c58677070e 0x24be246892e92ab 0x139a4aac35b12a9)) (q (w 0x1f443bf496d844a 0x19943e8c6750f8e 0x199241dc83b11f2 0x198c4acc22512b2) (w 0x97c3e8496f901e 0x8a411286610cca 0x19c23e8c80f0cc6 0x19824b8c4371052))) (q (q (w 0x8ec31689711076 0x7b40f484e7013a 0x25bc40786630216 0x24e62b889389077) (w 0xa5a4b7c8c10cee 0x25bc4b8c1e90476 0x9ac40786630216 0x123c408496f91f2)) (q (w 0x13ac428882912e7 0x214633a851d0cf6 0xe1c337896f084e 0x255433c835b0cd6) (w 0x25c24b7c8c10cee 0x203c331810b0a76 0x19cc4b1867a92e3 0x17dc27384290a3a)))) (q (q (q (w 0x19bc4b7867112e2 0x19ac4aa8679070e 0x9ac460867706b6 0x258c339496f91f2) (w 0x19c423984290e86 0x109c33d88510eee 0xe1c33784e70a3a 0x15c42f681e90476)) (q (w 0x19d44b7857b0e92 0xd6c33584c90216 0x230433b89550cf2 0x256a4b7c80f0cc6) (w 0x25644b7866512aa 0x255433c88c10cee 0x160a460c80f0cc6 0x10d44a945838cea))) (q (q (w 0xa724a9c9190cee 0xcd424c49558efe 0x204219ac4a1094e 0x256614a8217028a) (w 0x160c4adc4710eed 0x123c24683dd1022 0x19b433a87eb10d6 0x19ec26d887f1182)) (q (w 0x230433686750a3a 0x20ea43fc9190cee 0x1d142af853b0bde 0x13ac33889530b9e) (w 0x19dc28e867b10a2 0x19ac1bf866f1232 0x19b41c0866906fa 0xac15f483b9182))))) (q (q (q (q (w 0x11c41a784a690a3 0x19b426d895692df 0x25c648c86771182 0x19c426388a9116d) (w 0x7a44a9826b0476 0x157c29d874511f2 0x19d427385f70bde 0x198c48c86770216)) (q (w 0x19ac41d8427101e 0x19b41c0866906fa 0x24e40f648b79182 0x19dc08588f9813a) (w 0x42e40786631232 0x19c421e88230ce5 0x17b43a287b312a6 0x199406684e70bde))) (q (q (w 0x246433b810d116e 0x19a44b8883b084e 0x19b41be866b0702 0x23da086c66f1182) (w 0xe9433889530f5a 0x1984316844d013a 0x19a408682290fa2 0x19bc1be83810cd6)) (q (w 0x2304336880f0cc6 0xdfc41d89190cee 0x1b52086c8c10cda 0x19d4134466984be) (w 0x9a6460866d09b6 0x21fc264810b0cd5 0x160c334862d04d2 0x147433d83dd07c6)))) (q (q (q (w 0x246433b88c10cda 0x19e4086883b084e 0x19dc14089568217 0x75406689591232) (w 0x8a411286610cca 0x203c33186750216 0x246433b88c10cda 0xdfc337410b8cf2)) (q (w 0x2304336810b021b 0x19dc28f810c8217 0x2304336810b1232 0x43625f87768217) (w 0x1062134c1d710f5 0x1344288441989a6 0x18b626388a88b07 0x1df2330c4e312a1))) (q (q (w 0x10a40d046638952 0x199626488748343 0x2262335c4d91149 0x1384473466d8952) (w 0x19c626588aa8cdf 0x108621084b30845 0x218a211c4d111a9 0xbfc3354673885a)) (q (w 0xa2e145866e8cd7 0x19be21884370e39 0xe761ce83a105ed 0x1e921d0c00d112d) (w 0xefc0568265103a 0x1d3446c40ad8992 0x10a44a2826684cb 0x19de43085ee8ceb))))))) (q (q (q (q (q (q (w 0x8b404780330aed 0x57c0f681e9033e 0x156429d82070416 0x8b6085813b0abe) (w 0x8b40af818103d1 0x60609d85590a76 0x6740d5852b02bd 0x8b6339813b085a)) (q (w 0x6c019808f0a5d 0x1d240f683fd0416 0x155c2aa85710e8a 0x42c09d842d022a) (w 0x60400981ec8037 0xd7c15941818a76 0x5417283110a5e 0x6042e783fd07f6))) (q (q (w 0x158c00d8161005e 0x4ec21684130ace 0x19cc22c8115045a 0x1f2c159401b8216) (w 0x42c188859f0ac2 0x148c1ae885a845b 0xb94188822d06c6 0x6042e783fd07f6)) (q (w 0xbc3398459065a 0x4ec216841302c2 0x46c0f6402f8216 0xace08582b4845b) (w 0x24ea15ac4d709d1 0xc8428142e588a2 0xd8e3a4820a8643 0x100c22cc31f10a1)))) (q (q (q (w 0x13a623587550802 0xff215ac4510569 0x103a295c1ed1226 0x147439345618592) (w 0x1c8444e45638e1e 0x11cc13185028aef 0x19e628f874084c7 0x19ee42c88ad0415)) (q (w 0x82a3bec4db06f5 0xd8c2f647a5816a 0x1c323e8c9250f5b 0x2076385880f8a36) (w 0x208e1e783cd0e19 0x208c32983cb0cbd 0x1cf43fc885c9047 0x1d0241dc2590e66))) (q (q (w 0x1cdc3fc885b8a3a 0xe2c41d851f10bb 0x147c42d483b84b2 0x116c28f882a90b7) (w 0x20ee41d81a89057 0x133c0fd81db12a9 0x21d641d87150156 0x1d0c43fc5190e35)) (q (w 0x9541c587170536 0x9243bf82590e32 0x21d641d871510ea 0x18aa44bc5190e31) (w 0x1842315c6130212 0x18463158105020e 0x2c003800d0bf1 0xf541bd45f98c46))))) (q (q (q (q (w 0xee41f8462389b6 0x42c401462b869e 0x120608584809007 0x148a09bc10b026d) (w 0x42c00045238216 0x149e08585268003 0x14c23e5c10b0f95 0x42c29445318216)) (q (w 0x14be085852e8a53 0x15922b3c10b0acd 0x42c29645658216 0x5ce08581728a5b) (w 0x22020e1c10b0385 0x42c2b448818216 0x42e085894e8ad3 0x22661c5837d0e11))) (q (q (w 0x50a44ec3830dd9 0x23c019852f0aa6 0x139444c889c811f 0x1c0408a86868287) (w 0x1ba41a286268aa7 0x4742978550913b 0x1c00585e6823b 0x127a2a8c715001a)) (q (w 0xbda452c471069a 0x202c14e48a98a62 0x22de114891c9157 0xf0a18fc31f0641) (w 0xc8627f850309da 0x5aa460c9730fd5 0x1efa010c16f0042 0x33410d47bf8972)))) (q (q (q (w 0x239e15388a891b3 0x117420cc4410831 0x14ec0f6444188be 0x2741b485ad1227) (w 0x140c1cd83bb0c86 0x190e08a82ab08b6 0x17da48cc1d50d21 0x54c21249139226)) (q (w 0x24e621b8918923b 0x12a426c84ff0bd1 0x11741a9849e8bd3 0x131c27f493b88b6) (w 0x1f6a4a2c45b08c2 0x107c20e81330586 0x100a3edc45f08ba 0x116c17f840110a2))) (q (q (w 0x15740b2494f88be 0xaac08a855d85da 0x16424f843d0aee 0x75c2fc8359068a) (w 0x11740e086910452 0xbfc182855108b6 0x1b9422087330612 0x10ec48c495183aa)) (q (w 0x1ccc372895112a7 0x147c39b49518882 0x118426484fe92ab 0x147c2a8495788b6) (w 0xc2418282ff12b3 0x12a420e49718e66 0x127c17982f10802 0x24e439089530dca)))))) (q (q (q (q (q (w 0x117c22d845d084e 0x45420287209273 0x4cc177815f021e 0x116c22e841f083a) (w 0x17dc2ac85e908be 0x8a422d846109ce 0x75439986910886 0x1ccc49c82930382)) (q (w 0x190c4a842ef8882 0x13244a286f70aee 0xc1417f846109fe 0x1b94149845b0612) (w 0x754348822905de 0x186a321c4410e66 0x155c3a2866709ee 0x75c2fc805902ca))) (q (q (w 0xbfc0e081150556 0x13de1148309060a 0x164254833f0fb5 0x10f42fc894f093e) (w 0xbfc22e81c103ae 0x1b9422d8309060a 0x24e41b284f70e42 0x1a4411482ef0dca)) (q (w 0x1cdc220873303aa 0x10f420f42ef8c86 0x1f6e08a816489ef 0x24e637b838712b1) (w 0xbfc321873705de 0x11043998309060a 0x844055888285df 0xe1c4b84643899e)))) (q (q (q (w 0x110414989570e6e 0x107c024841c92a3 0x10924b8c45f08ba 0x117c22e8151008e) (w 0x17dc2af8206808f 0x1a4410884e712e7 0x1afc213813302ce 0xd6c38342118e66)) (q (w 0x84421282dd12eb 0x117c22e8971008e 0x22ca023c6f704d6 0x146438a873b07aa) (w 0x1cdc18282df0a3e 0x84639984430996 0x844212816702a5 0x80c22f817d08ba))) (q (q (w 0x107c0ea815282cf 0x117c0be845d02ce 0x110410182ef0d52 0x11044a880470ff6) (w 0x1afc140874e808f 0x1fec2658737008e 0xbbc35484410e66 0xa4c22d84610bd2)) (q (w 0x2562023c4410e66 0xc2418282ff07aa 0x22cc4ba87330e6e 0x110439985190e76) (w 0x13fc39b89510dee 0x116c2308293095e 0x17da023c047096a 0x59e49282270836))))) (q (q (q (q (w 0xe2c108c35b0ded 0x12a425a87fe85bb 0x118426584fe85df 0x2564399441b88b6) (w 0xc1417f838306fe 0xa4c20d87370612 0x1fee4ba86f68bd3 0x1ffe25a81fb0156)) (q (w 0x8424a8c06b0d21 0x17a44ba49718156 0xc1417f87331272 0xa4c20d87370612) (w 0x22cc14383ea9273 0x25d618483050e76 0x24e41c785510a36 0xc2418282ff0ffe))) (q (q (w 0x17a4149841b0e6e 0x1ffc26782108fff 0x58a267c5e90e0e 0x13fa2f4c4e710d2) (w 0x251410947ff897e 0x24e609d820690d3 0x255c1c389590e6d 0x2516184830505fe)) (q (w 0x147441584a912e9 0xc1417f84610aa2 0x251410849578612 0x11740eb87e0928b) (w 0x1f8622d830505fe 0x2514450837f0702 0xa4c184830505fe 0xe441c787e0928b)))) (q (q (q (w 0x2466218891892b3 0x25164ac89450e65 0x255e1c6838112ad 0x1cec4ab886908a9) (w 0x157c49c86bf0502 0x139411484e70bee 0x1a44213872904d6 0xe2c1c187fa90d3)) (q (w 0x75443487330ff7 0x133c35480470526 0x11843ff4047928a 0xe144a7429388b6) (w 0x14f424f82f30fc2 0x116c22e84c10892 0x1ac2ae438588be 0x70437287e100b2))) (q (q (w 0xc2418281d70bf2 0x43c20082a505fe 0x127c19f845f0806 0x2552267c45d08b6) (w 0x116c23083c309fa 0xc2417f83050aa2 0x127c17984ce8abb 0x117c22d845d0802)) (q (w 0x118441544cf8d22 0x1f8412f89548fc3 0xbfc18285510aba 0x43c406455d8612) (w 0x15642cc816505da 0x22dc3f0c5f70bea 0x1ffe22f845b0452 0x117c22d87e109cd))))))))) (q (q (q (q (q (q (q (q (w 0x190c28f88088fc3 0x1ffc354817d0fc2 0x15743998059068a 0xc2418282ff0aa2) (w 0x334450455d8e66 0xa9410b82e90592 0x4cc09d84090d7e 0x16640b28163021e)) (q (w 0x139c2fb85f50ab2 0x116c184830505fe 0x1574035805908be 0x704267844b0dca) (w 0x75c2fc8691008e 0x246417f8309060a 0x1d3a267c3850e66 0x1cdc22e84610a1e))) (q (q (w 0x1ccc26784a9098e 0xe163908047070a 0x7f2267c4d10a1d 0x454354855d92e2) (w 0x4ec0e08167021e 0x136c26e87070d7e 0x10b428784a9096a 0x11c26787330d22)) (q (w 0x59e1c2846108ba 0x133e113813b02c5 0x59c321c51d0e75 0x1d3c1bf87148e9f) (w 0xbfc18283091142 0x9bc0c3801a8e9f 0x1d242b8893903d2 0x1d141fd85550f66)))) (q (q (q (w 0x6e21681150aae 0x1f8610c88e90435 0x22823ffc0cd042d 0xbfc18283090706) (w 0xa4a3a7c74f0e66 0xa4e0be87371012 0xa4c1c7851b0aa1 0x1cec184830505fe)) (q (w 0xe24108429382ce 0x17b43d988590dca 0x1572406c13b124a 0x1464404455d83b2) (w 0x12a42ae812d05de 0x203435f81d90c0a 0x1034023817d02f2 0x1cec348838507ea))) (q (q (w 0xa4c399874f02ce 0x16f4474821882f3 0xd84440429383b2 0xd6c1b982c903da) (w 0x2c4062865907a2 0x57c099813d042e 0x17b42ac853b0b5e 0x139c0d083110bee)) (q (w 0x10b402381c10cea 0x4543a781670e76 0x1aa43488229070a 0xb74399413d82f2) (w 0x57a09ec74f027a 0x4ec11182dd8036 0x1aa408a813d0d7e 0xe1421681c102f2))))) (q (q (q (q (w 0x7540b3873b0d22 0x1cdc404841a827b 0x1364287416782fa 0x4cc161842082f3) (w 0x88416187e882fb 0x2542177c4e1084a 0x1cec28e871503aa 0x1174230817909ce)) (q (w 0xc4609e8729008e 0x1b9428e893b0e29 0x5e421389530e76 0x11c22e84610622) (w 0x1cca188c13d0e52 0x117c22e83110832 0x1f6a188c13d0e52 0x10f4372857700b2))) (q (q (w 0xc1417f84270886 0x5f417543858612 0x1b944a9805902c6 0xe1424f893b067e) (w 0x1a4403581670d52 0x1c540eb81d50bf2 0x110439985190a3a 0x11840e081790e76)) (q (w 0xc2418282ff08ba 0x4f4394804708b6 0x17d42cc85f70ab2 0x4ac20040478622) (w 0x1ac13d413d8806 0x118426484fc82fb 0x79c1b4431188b6 0x118426d894683cf)))) (q (q (q (w 0x45416e438588ba 0x99a16ec42d0276 0xb3c20944198556 0x106e05c8538859f) (w 0x1042220c7b31081 0x128222fc5c70ba2 0x157622d845d008e 0x117423084dd0ab5)) (q (w 0x16f644f82ea8ab7 0x1b9608b82b107f9 0x1cde2b281390a51 0x143a188c3b50621) (w 0x1d3e22e846109b6 0x143c459828d07d5 0xc24182845d08c2 0xb9a146c73b09ba))) (q (q (w 0xdfc38344618552 0xc4618886f706b6 0x84a37bc3bb1215 0x1fec39987150622) (w 0x1c541c382108427 0xa1c2a786588423 0x1fec399822504d6 0x8441c287068623)) (q (w 0x84638a82130e76 0xbaa109c4270ab9 0x190c399438580b2 0xa322aec2110ff6) (w 0x141c108837107da 0x19c044428d8aba 0x59e28f816680cf 0x1fec39982110d52)))))) (q (q (q (q (q (w 0x196605d85288c87 0x11743cd83eb0a25 0xfb40238309060a 0x15741b883110422) (w 0x1afc4b685f70abe 0x1fec3998643051a 0xb3e0a082ce851b 0x68e0d181ab0821)) (q (w 0x1ccc28e855b0e75 0x1cea184c2110ff6 0x1fec399851d0e9e 0xa34383826b0422) (w 0xc4621e8720851b 0x8443fd81670e65 0x1ca408a831082cf 0x157c29d893903d2))) (q (q (w 0xc463fd87330452 0x128418885f712d9 0x116c22e83090d7e 0x59c354828d008e) (w 0xc4634887fb0e66 0x7a4099810f02d1 0x17dc2af853b040e 0x114c1ac806512da)) (q (w 0x1afc25184a1044a 0x59c35483110612 0xc1417f845d051a 0x1fec399804708b6) (w 0x5820b3c21107da 0xa720c0c1150302 0x11e0b3823b008e 0x11a0b3c09f0a51)))) (q (q (q (w 0x13643e440478426 0xcf412d82308423 0x11ac22584a68427 0xa363cd865c8463) (w 0x59217fc2810435 0x11c4184305904e 0x9dc13e817e8613 0x226a188c0470436)) (q (w 0x122c21240138026 0xd66088840a867b 0x116e02385f10d71 0x252a1acc11506b1) (w 0x117621e848707e6 0x7a217fc4dd05fd 0x13ec204455b847e 0x44c3ba455d898e))) (q (q (w 0x23243564643813e 0x1b12348c6af0d4a 0x1e4a354c6af1112 0x20240fb46bf808e) (w 0x1aa635487408e0f 0x11c12c866d11c5 0x137414087a68cdb 0x9040f847158d76)) (q (w 0x121c0bc41f18222 0xfcc24384f68e43 0xa0428844f789b2 0x4ec20a472989ba) (w 0x1cee064859a8e67 0x10023a0c4b70801 0x540b0474f887a 0x563d28531003a))))) (q (q (q (q (w 0x760238805052d 0x1d0a3a7c3f30e9d 0x11c0bf4743808e 0x1d5e023875682ff) (w 0x94a3c9c0470fc5 0x11c1274253808e 0x1f3602387cc849f 0x20523f1c0471015)) (q (w 0x11c40d47e9808e 0x24602380908ff7 0xa223d4c0470f51 0x11c40f4289808e) (w 0x20260238846900b 0x942405c0471021 0x11c0034251808e 0x74602381d0800f))) (q (q (w 0x2a0c7c047031d 0x11c006400b808e 0x20360238844801b 0x228a338c0470ce1) (w 0x11c4714811808e 0x206e02388d2902b 0x1fe240fc0471161 0x11c45a47f9808e)) (q (w 0x20ae02388ca904f 0x1e822f8c0470be1 0x11c40b47a1808e 0x20c602388c6902f) (w 0xe823bfc0470efd 0x11c4b443a1808e 0x211e02388aa908b 0x23022c0c0470b01)))) (q (q (q (w 0xa1c2ed4047808e 0x17ae00385ea90d3 0x2206003800d0b81 0x1782444c00d0b35) (w 0x1786003800d0016 0x1d0a44dc3f50611 0x228e14d829d04aa 0x1f34455c743052d)) (q (w 0x228e45181c5039a 0xa6c14e825b0e85 0xa6a458c1d504b7 0x2c2f548b38502) (w 0x7343a145eb801a 0x101245ac297053a 0x2306226812308de 0x231e2fb855f0a9d))) (q (q (w 0x1dce26e80c50ee5 0x232e15f806102e1 0x234e12c88270f29 0x1616003800d0b09) (w 0x9343a1877f0535 0x1b12471c8b504ba 0x9dc3bf48e98be2 0x1b5a48cc29d052e)) (q (w 0x2464126880b0efe 0x23f249dc6c50daf 0x3ec07f428f851e 0x222203fc0c300fe) (w 0x144a061c0070016 0xcec1f540fb88fa 0x94207fc7a70fd6 0x229427f84a7036a))))))) (q (q (q (q (q (q (w 0x6d62658471069a 0x1c006800b001d 0xd4c22984a4801f 0x1cee39d86c29113) (w 0x22022c2c00b0b09 0x9dc0bf48818016 0xa740e6875684ef 0x1dfc40448a5852e)) (q (w 0x2296452825d049a 0x128213bc27d04ed 0xab447348fd889a 0x25161a483f091cf) (w 0x113423584c70e81 0xd1c24c47419242 0x253e40f8298928f 0x24643f481c50fc5))) (q (q (w 0x7643b687cc838b 0x111e22387ee8edb 0x25122cbc1230b2d 0x124425143d987b2) (w 0x1fbe1f086808fd3 0x93e052824f03ed 0x101c201802912c9 0x12cc25a81fd0053)) (q (w 0x7f622781250fbe 0x20d2108c4930421 0x1fba0e3c48f038e 0x12ec014440787d2) (w 0x13140fe47ef9206 0x240e268895c83fb 0x129a454c2cb1151 0x113c4a14919869a)))) (q (q (q (w 0x5d40de8792889f 0xf841f488809287 0x254604e86489103 0xac44a9c7b3005d) (w 0x6c0f6852b0ade 0xd624aac223022a 0x6cc0c743598226 0x20e20c7c29d052e)) (q (w 0x15644a94957868a 0x4541fd85cf0b8a 0x256623b874292a7 0x20ca455c4771155) (w 0x974275880b0e86 0x143c19d87a692bb 0x15e43f0433b89d6 0x122421045798432))) (q (q (w 0x25a6239874292cb 0x1d5a4b8c25d0261 0x25d627f829508e6 0x1dda274c4bf09d1) (w 0x207a4bbc96312d2 0x1a024bcc29901be 0x97418f497b872a 0x100c015812b057e)) (q (w 0x131c235843d0802 0x17c4360402b87e6 0x25f61d286448257 0x6cc185862d02fd) (w 0x25fe12c8297053a 0x121c4b189690941 0x25fc18449819056 0x6a434949839246))))) (q (q (q (q (w 0x261e23e84a0930b 0xae41d08347094d 0x100c20084ed103e 0x1a2421b870e8743) (w 0x262e114827a9313 0x20a431684b70741 0x25821d0c46b098e 0x6f414d4495892a)) (q (w 0x175c372802e92c3 0x15ec2be87450a4a 0x12bc40d46e5822a 0x263614084dd0af2) (w 0x1ee24c7c0c5107d 0x10ac14d8723037a 0x110c4c047b9884e 0x9743a184949323))) (q (q (w 0x131c39144959016 0xe8622583a09327 0x1374140883d0525 0xd4c118429383b2) (w 0x20f63ab894e8463 0x34003800b0b15 0x1c9c1d086ea929f 0x22262458888932b)) (q (w 0x265e250848b1015 0x1fba4ccc62d103d 0xb4c4b24125824a 0x1fbe11281ea85a7) (w 0x2596243848910f1 0x12824cdc47302fd 0x1b9449c41b18362 0x267621683fa8dcb)))) (q (q (q (w 0x14420d8c1b90361 0x20c4144848d12f6 0x1ddc280847308e2 0x2142418c4dd09d6) (w 0x12dc29e8403063e 0x112423584bf1052 0x1b1e21e86c68a7b 0x253a428c42d12a9)) (q (w 0x4f21f4c3e107d2 0x7a24aac4fd096e 0x14c0b1497b8222 0x268625f895a933f) (w 0xb4a4d1c3dd0ef9 0x10b413342d38886 0xf9627083e484cf 0x133a0c1c1830ad1))) (q (q (w 0x10e420c44cf8862 0xb7611182dc8ad3 0x1fa00dc2230035 0x1124274407f8012) (w 0x496266812489d3 0x84a22fc42d08bd 0x10b44a94213850e 0xbe08a802e92a7)) (q (w 0x15821acc22306b1 0x88c49c45618856 0x1fe181807e9273 0x2502017c223005d) (w 0x12cc27444d389a6 0x4cc22044e991aa 0x140c277899a9283 0x1292129c2530a02)))))) (q (q (q (q (q (w 0xba4cdc3470922 0x9424d2c7b30a4a 0xd3c18f849f0916 0x1b1c2008129057e) (w 0x11ac265843d07e6 0xafe45684128253 0x144a07ec0e101f9 0x12841e181b3072a)) (q (w 0x2484235844b036a 0x20a4128848f125a 0x27431941b589d6 0x18dc04e869c915b) (w 0x269e04e8640925b 0x1a324d4c09d0c7d 0x26ae337868b0852 0x26b634484310e21))) (q (q (w 0x26be34b84310e5d 0xfcc36381910279 0x1c9c214872e9363 0x1a9421486a69367) (w 0x1dee3bd8710936b 0x132c128886f02fd 0x10d421486e290df 0x1b84217871c936f)) (q (w 0x1c15146e1936e 0x1402151c00b001a 0x17ea256c4b7095a 0x13b427e49b78ae2) (w 0xec41de85849373 0x26f624a875e9377 0x94c4dfc1cb0531 0xedc4a4425384be)))) (q (q (q (w 0x64c09849c1875a 0x1a024e1c16b0042 0x3a4e2c3b1077a 0x18e2007c3b1077a) (w 0x159a4e3c3b50776 0x25224e4c23d0482 0x3414f49cb872a 0xa7e15e82bb0016)) (q (w 0xbb417582a91151 0xec41de85ea8553 0x148c2a280a08577 0x21de05d8876857b) (w 0x20f236cc0950db1 0x140428184ef08e6 0x25c04d852e8a03 0x3860708948907b))) (q (q (w 0x3ba41ec83d1391 0x18e41ec866901c2 0x1bd404a883d138e 0x131c36340e18476) (w 0x15ec07389b687b3 0x78c426854f1236 0xa0440d40e78172 0x6dc40546c789ba)) (q (w 0x2712454c29b053a 0x9744aa499b9336 0x13244cd846b0742 0xe84126881f1016) (w 0x4b40ff499b8896 0x271e04d822c83ff 0xba4e4c13b06c5 0x14942eb85fb0136))))) (q (q (q (q (w 0x88c2bd857d0ae2 0x15cc2928014939b 0x149c04d822d0a56 0x10b44e688770f4a) (w 0x8b6111813b022a 0x13744188281008d 0x1e9624a89768a4b 0x20c63bb89690529)) (q (w 0xf843af878d0a25 0x22ec26485851376 0x15da3c6c2871222 0x13243af88290762) (w 0xfaa4b4c8bb09d6 0x144c1d884fb126a 0xa3c26e888089f7 0x2206143880b008e))) (q (q (w 0x23b249ac33705bd 0x6e43e286e70592 0x207c14d41b988fa 0x1b9c4cd87228f8b) (w 0x78c29c820b139a 0x1f124bbc6930276 0x266e12e824d0eae 0x7044cc82dd0e45)) (q (w 0x11ac21e89b085bb 0xb141cf82a89363 0x255c17583ef055e 0xaa621c8059068a) (w 0x149c0b9809b03e1 0x14240d684830bc6 0x3e41b9832f0062 0x15c429f85b30c12)))) (q (q (q (w 0x15fc2af80d901b6 0x88c2a7891b0af6 0x4ac018c2750172 0xefc28041738d26) (w 0x1fc48e41ad8992 0x12c425b83330662 0xa0c23984ff0946 0x12242f882990eae)) (q (w 0x59410f83ee80ff 0x10a4217899483e3 0x894463896c843f 0xcbe05c89c8858b) (w 0x11ac4e1439f91d2 0x14fe22285810942 0xef41f789650fc9 0xfea2c0c39b0762))) (q (q (w 0x118c2b183fb822a 0xfb42c084a3087a 0x14741de83b112ca 0x16061cd83ef067e) (w 0x1bac2e3813305a5 0x18a44cc83450ac6 0xfbc43c85810382 0xfb41cd83b1077a)) (q (w 0x41432445818a3a 0x158a2c0c3bf0b02 0x202c33245e38c6a 0xa1c2038911051e) (w 0x213434944079176 0xf3405c88e312ee 0x1b0439584070cb6 0x78c26485250f4a)))))))) (q (q (q (q (q (q (q (w 0x1b02203c8eb0c8a 0x1d0c3e245258836 0x199612e8609849a 0xdcc19782c90d05) (w 0x1b8a3e2c5af0172 0x193a310c621068a 0x1de2309c613068a 0x184c3e28619068a)) (q (w 0x144c1e383ef0c42 0x20c40eb849d0c22 0x1ddc1cd84730e86 0xd6c36386650ebe) (w 0x16fc2f688eb0992 0xe2413284e70bea 0xa04462449d9316 0x1e94471849c8c27))) (q (q (w 0x4ec220449d8992 0xf841f485e10c33 0x24444058881051e 0x26742f043e9850e) (w 0x25a41d88463022a 0x1d141f4875f0eee 0x99427385ef0bda 0xa1c48888bb0992)) (q (w 0x22941c4878d1316 0x1324203849d0f4a 0x1a5c1cf865e87d3 0x139c2f6872f1316) (w 0x25b21cfc98b135e 0x24ec203c0b91042 0xe24375842f0592 0xe7c32f83711046)))) (q (q (q (w 0x1864362439f8e5e 0x17b41c485f10dd6 0x1a5c4c589af09ce 0x1474397839f114a) (w 0x26c42f1439f87d2 0xfb4264849d8476 0x262c28e869703c6 0xdc441185808bc7)) (q (w 0x262c28e86970cbe 0x26dc36c861a8b03 0x140c3c284630ac6 0x1d142df85e30b02) (w 0x17bc2fa85590a76 0x1bac21d88b70bee 0x1a5c1f684c90712 0xfa41cf898b0a3a))) (q (q (w 0x202c245853e8b03 0x7540d4825d049a 0x16061cf81e30b02 0x12764c581e30939) (w 0x266402c87db0ac5 0x21e403f81c10c52 0x6b428083b1077a 0x17dc2ac853b093a)) (q (w 0xe24375843b116e 0x22944c586970992 0xfb428e839f0b02 0x17c4292439f87d2) (w 0xf2c349835b0eb6 0x7ac00c808e893b 0x11041b980b903d2 0x17b429d85af0f66))))) (q (q (q (q (w 0x7a00cc2c90bee 0x1ec04d82af00aa 0x150c298806f0232 0x37406c82f71006) (w 0x7c1a18460803f 0x1c8c23588fc803f 0x6e4207847f003e 0x9842d7819b0e62)) (q (w 0x3e407b85b10bae 0xb241b985b50a9a 0x1f1c32281050796 0x83c0a087b903aa) (w 0x2e41b985b50abe 0x202c36b86c104ea 0x1d6c16481d50796 0x12740ea829d06b6))) (q (q (w 0x14fc0b9401f8cb6 0x191440f848b020a 0x97c12e824d1016 0x1cac1e5873103c6) (w 0xf2c082803080ab 0x3c401282c08063 0x242c053878506de 0x13240188645077e)) (q (w 0x1541c4812b0e62 0x1544c2865b003e 0x7e39f801f0cb6 0x175c42040259336) (w 0xa6413589390afa 0xc621982dd0276 0x16408a843903e1 0x18943918109068a)))) (q (q (q (w 0x1fc0e081d71332 0xe6c4e280310e56 0x940d685010c8a 0x17c434986c1109a) (w 0x13241ad88a50eb6 0x7c39f83cb03c6 0x3e200fc3e9073e 0x17b403b84e7040a)) (q (w 0x16d42d781bf0a9a 0xb2411983730266 0x1a444da875d0172 0x137427d86991192) (w 0xf340828047091e 0x1a9c3a1881f02fe 0x974126864d0c62 0xfb41ad84f504b2))) (q (q (w 0xdc426487a511d6 0x193420d867c804b 0x38c002812d0e0e 0x207c07f84b50472) (w 0x20c43a181d50396 0x13ac414837109ea 0x1a9a018c77708e6 0x1d0c01880ff0cc6)) (q (w 0x1ddc23983710f4a 0x156331875c8063 0x1ddc23988d303fd 0xd6c018805480df) (w 0x1ddc239874301fe 0x1a62018c37107da 0x1c03740558cc6 0xf34289864d091a)))))) (q (q (q (q (q (w 0x137402a8031078e 0x11cc3a180ff096a 0x1ddc41483b106d6 0x13ac1f680250ebe) (w 0xdc426488bb11d6 0x249419785ec804b 0x7c0124031844e 0x14e44ca40258a3a)) (q (w 0xcf2018c0b90062 0x98c256886f0962 0x1a5a02ac2590f32 0xc612c803110ea) (w 0x1bac15486290531 0xec41de887905a6 0xb0c104805504d6 0x16fc1b983610266))) (q (q (w 0x157c2d783630b32 0x24942fb85ed0bea 0x192412c8739044e 0x5fa02ac6af015a) (w 0x18b4250895f0916 0x11ac1f9843d1332 0x20ec34b80550e4e 0xfb405c80310e5e)) (q (w 0x2b4324810504b2 0x24fc36240318d5e 0x1abc411865f0062 0x147400f8371004a) (w 0x139c34d85f6804b 0x15615785268063 0x1be11384370061 0x17ac0bf83e1051d)))) (q (q (q (w 0x244412c825d049a 0xf1c1f74077850e 0x11f42c785131116 0xb3c3398859002a) (w 0x1d143d985bf07f2 0x17d408b855f0ab2 0x6842fb85ef0bda 0x10a4113813b124a)) (q (w 0x5414985c0802b 0x1c08488d30f1a 0x2c2f085eb001a 0xec400784630bf2) (w 0x1ddc13489690736 0x1e9448880770ebe 0x23ac264835b1176 0x1eb4273400f850e))) (q (q (w 0x1de1c486ea802b 0x24942f687b310b2 0x9643ca86970276 0x47c0fc407b8d5e) (w 0x87c220807680ff 0x17b409d86af04b2 0x12e403f8697124a 0x1d5c13c82830ce2)) (q (w 0x1abc12c84c900f6 0x49c1b6840880ef 0x12dc25c82950eae 0x11ac3c288291332) (w 0x96426480770e4e 0x12e403f40778d5e 0x7543ca89750eae 0xef44b2407b84b2))))) (q (q (q (q (w 0x1e144cc84a10762 0x226c393846b087a 0x1ec12c80770e5e 0x1de264800f0d5e) (w 0x2bc18589990259 0x1b14354889104fe 0x1abc12c807b00ee 0x7c26484f5001e)) (q (w 0xa42007c0250a3a 0x1aaa012c17502ee 0x3e00f800f123e 0x25743a184730219) (w 0xe2c007401f89a2 0x1de111827a801f 0x156429d80130bf5 0x4544a9899d0b9e))) (q (q (w 0x18d203dc13b085a 0x1fb203fc07b1032 0x13fa047c8590ba2 0x270c0b5802112e2) (w 0x1d04276829e8137 0x13b449040a79242 0x2be15f820a815b 0x1ae2078c3870e35)) (q (w 0x1c4431e822d0d8e 0x183435186890e1e 0x11cc30440f78c1e 0x3dc3a583b50ebe) (w 0x3c426487a511d6 0x13744ae898c81ef 0x2564495883681f3 0xec4126855102fe)))) (q (q (q (w 0x11dc46487770e96 0x3c423584c91176 0x3c27a852101ee 0x7a43b786b081e3) (w 0x1ae43ab865501ef 0x97411d85f10536 0x3fe08a824d103e 0x63c4c586890e1e)) (q (w 0x1952084c00f0992 0x17c43fd86b90d62 0x17ec07480e6821b 0x15ec07b83d10ae2) (w 0x43435c865504d6 0x1c5c2f887fb052e 0x1c3c38b898b022a 0x18f407f86a30d12))) (q (q (w 0x1c3c4c58109077e 0x3c35187170d12 0x139a073c38701e2 0x187c16480590b7a) (w 0xcfc1a3834b0dbe 0xef42a884910946 0x2c418840e98762 0xf443e283730d72)) (q (w 0x3de2d786df0592 0x17b407b88090ca9 0x2554258844b09ce 0x262c23589210f7e) (w 0x93440f825d0d46 0x3a44d889ad0e22 0x202c40f8711135a 0x1a24264824d1362))))))) (q (q (q (q (q (q (w 0x3a6351898b08d6 0x3a407bc9990539 0x207c3f440e98e2e 0x3a207fc24d1016) (w 0x3c07880e7070e 0x3a61e9882c81cf 0x39a078c13b10b1 0x2ac0fd41098612)) (q (w 0x132412c88290972 0xc2073c0e70212 0xff2018c0b904ea 0x42621c8117055e) (w 0x1ae4086c2750589 0xd6c3b286d7086a 0x1a8c38788a50caa 0x21d438b88e30e36))) (q (q (w 0x4ae1438910823f 0x47e007811f01cd 0x29c1d883bd0aa1 0x1dfc498817e814f) (w 0x11ac25b84ef0b2e 0x24c4405412d889a 0x4b4414817383aa 0x47c235844d014e)) (q (w 0x2412007c0e7001e 0xe1c00740a7850a 0x29e24b80a6801f 0x1ad2007c38b001d) (w 0x13fc03f895d09ba 0x6842fb84630a76 0x13ac4c58115116e 0x17cc492407f8d0a)))) (q (q (q (w 0x1a7c14986b501e2 0x1a143d286f300fe 0x200203fc00f06b6 0x3c42b086b508fa) (w 0x1ad42a7865081cf 0x258c400826b050e 0x1ecc07386f3090e 0x22dc2fb85ed0abe)) (q (w 0x1a1403f878b1316 0x6203fc00f06b6 0x20c4328823b079a 0x1a7c0ea815b114a) (w 0xd6c3d286f311a6 0x158442c81a7001e 0x8944b685ed0f66 0x1fc469869f086a))) (q (q (w 0x147437e87a50de6 0x1ad200cc00f06b6 0x147437e80190d8e 0x194200cc00f06b6) (w 0x1fac1e38287080e 0x1ecc2b0847d0f92 0x3c1ad896d0bda 0x2602073c2c9086a)) (q (w 0x39c08fc6f3088a 0x12a44ae88930d6a 0x754469869f0032 0x3c28e86fd00fe) (w 0x26844e5401986b6 0x2574477833b0ebe 0x1be43c484d1003e 0x4b64cd87fa81cf))))) (q (q (q (q (w 0x4ec2eb85a10ca2 0x1bf434286f301e2 0xd6c378801901ce 0x17c435a4177801e) (w 0x1be42698177031f 0x1b6c37886ef0032 0x8ca0bbc35b001e 0x26c32881330172)) (q (w 0x12c41e58923114a 0x39c17286f30dfa 0x1ad422881d5088e 0x1e2437c8177056a) (w 0x1b6c37886ef0032 0x38200cc00f06b6 0x9cc3ba81e910ee 0x1a7a04dc35b022a))) (q (q (w 0xc4328809b0612 0x17dc29d855f0d0a 0x10d400c817d09ce 0x1bc437c807f0dfa) (w 0x63c007835b0db6 0x842018c00f06b6 0x154173407f87ae 0x69c242832b06c2)) (q (w 0xb242b08859059e 0x17d43d98599023e 0x182c4b6854b0bda 0x234c290869f0c1a) (w 0x10d41ad800f09ea 0x1a7a02ac3ed0a0e 0x26e1ad810d1246 0x1bf404d88a50ca1)))) (q (q (q (w 0x10d41ad800f00aa 0xc41ad800f031e 0x1be436d86f10032 0x641c7800f06b6) (w 0x4ec22085ec8033 0x1a7c35a8031916e 0x1bcc4ae825909ba 0x1bf427587a51052)) (q (w 0x64263851d0876 0x1561ad800f0db6 0x15437c84e90031 0xd6c00786ef0d0a) (w 0x26e05c879c80ab 0x754275844d0f1d 0x13d428e86fd0ea2 0x1be2070c4c707ea))) (q (q (w 0x3c37780e109d2 0x15602a801906b6 0x22dc2f687b30825 0x38609d82c90876) (w 0x1b6c070897f0d3d 0x3c1ad80190d0a 0xae094802a81c3 0xac37980e1031d)) (q (w 0x3c37c80550032 0xd2407f402b86b6 0x11ac3aa853d1382 0xd6c00c80550056) (w 0x26e44a4402b801e 0x25bc25383491382 0x131c235844d03aa 0xac02a801906b6)))))) (q (q (q (q (q (w 0x4ec0c04019801e 0x19b434f402b8ab2 0x17dc2f687b30056 0x10dc37a8227124a) (w 0x264437986850de2 0x156007835b0032 0x264402a80f90d69 0x1bbc00c851d0dfa)) (q (w 0x1be202ac35b001e 0xd6c00c80550722 0x12cc0234055801e 0x112c0da83a1027a) (w 0x1bf43a8847712b2 0xfd437784f50a3a 0xb8c3ad4047898e 0x154023801906b6))) (q (q (w 0x238c007835b0032 0x1bbc37c851d0dfa 0x641c8835b001e 0x3c1c68018801f) (w 0x660e5880a801f 0xaa023c3a10462 0x24e202ac11508ae 0x2d432c40e191f6)) (q (w 0xc6c18b840081cf 0x1cbc21786ea81f3 0x544068822081ff 0x7e00f881a821b) (w 0xf9420e87d302fd 0x5e425b84f109e6 0x47e14084871056 0x45421c82ab0a55)))) (q (q (q (w 0x5de244884a8253 0x60614a8239103d 0x1c20c7c1350e6d 0x1240a94071862a) (w 0x37a0cdc41f083a 0x13e206fc4b1096a 0x97428141ad8fba 0xd6c3c441b588e6)) (q (w 0xf4c39441b98e12 0x7ae15583f8837f 0x1c020f8c3390945 0x7e63438709086e) (w 0x7fe450835b1291 0xb82102c4db0f91 0x1cf2107c3310016 0x87e00782118a36))) (q (q (w 0x88624982d91295 0x8b622e804909ed 0x1ad2118c24312f5 0x1bea131c6b706b6) (w 0x230c37e42798a36 0x1f64117841684ff 0xa6c14b818d02fe 0x9e2117c2810516)) (q (w 0xe3c377827f09a6 0xe3c28d86ee84f3 0xa0e0ef881e84ff 0x235c3f0828b8536) (w 0x1bf4140880502f6 0x24426b84f504fe 0x1bea13cc81704f2 0x50a13cc2790be2))))) (q (q (q (w 0xa6a147c6fb001e 0x21941b9429183a6 0x1ec2149c5af11e2 0xf742f542a988a2) (w 0x3c35042bf87c6 0x89c0d182068583 0xf62167c55f0276 0xb1c17342d388d6)) (q (w 0x2640b342dd8656 0x59e21884e68133 0x15ca184c2250411 0xa72185c56f134a) (w 0x209218ac2970f52 0xce60ec8843008a 0xcee05180a90b6d 0x32605f80c90b6d))) (w 0x1bb219ec0ab11bd 0xfb41c387670556 0x10442ea81ae8687 0xd1e3a28600835f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289377796),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,2072663),(9,89464347826474012186419205),(10,4464580470988974899222),(12,16980091057),(13,89767428043307229095829545),(14,140200350490772),(15,1148557009912512756),(16,1044931881915957381),(18,1144019320927789214),(20,604184865318429938479321612437),(21,71951726636971403119225102427339792425),(23,886454532439467932373360123908),(24,299612925378793139371745124393),(25,1612345848115683335),(28,130868802688602808906743815),(35,139103590686921),(37,64987179143083960426365063),(42,71951727255941422761915239876901904425),(51,936859235224002702),(53,15099961385),(55,4464566963488627695638),(56,9887945740058032709636),(59,92362802389045),(61,32644797613768524266119209),(62,1040449725315408017),(63,1148557008704381135),(66,860283745827127432),(71,2089338279360887753965761592606728),(72,1499317),(76,1787975784867209222),(77,77076843212601231548014615),(83,140202833731759),(86,139103590645979),(87,31435871654542306642804758),(97,1135026966690889852),(100,963870935705747542),(111,9113547359708362563741),(112,13909308936427172962345),(115,1787976884513071108),(116,1148555359436939483),(120,108202661339699891323461673),(123,16980418748),(124,9003056068993060839629),(125,140202632265839),(126,8191340761509711290518),(127,9371981927318366920809),(132,1603336997580382213),(133,1842018980395655174),(134,74357461157846294518292615),(142,30224768984008543076139012),(143,1148553160480841911),(146,70126147101307335890870441),(148,30528513220555479965835284),(149,17114456223),(150,2072735),(155,262474420308376188456381071364),(158,604186074354943536044875022504),(161,16710811732),(179,1693419987257458729),(185,9335115478366334460073),(187,9076843046387611984070),(188,1148555359906750654),(189,1135011022027219100),(190,15100870713),(191,12483674284),(192,1126004373065187482),(193,4575283464424686755886),(199,262460819782225059435908317188),(205,609138438975003871658447847592),(206,1612345848115896367),(208,4464598511229094789156),(209,1612345848116011055),(210,1396146674501804047),(212,1540265),(214,114856734558500736306217020),(215,272378244514402169588847788046),(216,129757942767783),(218,16980345005),(220,1139547061610004600),(223,1148555359034237111),(225,3910970979345934680080),(226,12282306717),(227,9408870925615087607977),(232,17114300561),(243,102762089250996398223433765),(245,13134568226422340100169),(248,1062963875161890992),(251,103366241058964),(252,9150611998933997396054),(254,9187509989583680348329),(255,981902380739707084),(256,16980025492),(258,1148557009174118615),(263,8486484173537817460935),(264,1135043454063018081),(265,1148553159809163421),(266,9408911461310067622054),(267,104465886920854),(271,1116962534630105175),(272,9408884439714182652111),(278,140203236565127),(279,140203370799287),(280,11363757330148387823657),(281,31133566520765789206003734),(283,1148553159809392795),(295,99517480599709),(296,139100905971886),(297,1139544860908830877),(301,17114202269),(304,3481929),(305,117661972742198),(306,1035937876733272169),(307,13134545706772720951337),(308,140200350310545),(313,11437553313642615005225),(315,12819292332),(316,136903426236500),(317,11274756136),(319,1121512863971647572),(321,12282388657),(324,140200551833772),(325,12752183475),(326,1148556455256752158),(327,136903425753172),(328,1556653),(329,8377266591295115421459993787416598),(335,1031444175731146949),(336,109411205955716),(337,124809201172684),(340,136900540399752),(345,30225949719762040749342724),(346,136905573720233),(349,9335047913926496256052),(350,3099179116718851145732),(351,9408843898519966613556),(352,139102583685172),(354,36573843357957120254713887),(359,1072164277346575324201276006441),(361,139103724937380),(362,8781695141207319584934),(363,968384434159108228),(366,108210962388052655999623236),(367,963883583378350214),(368,1035941177416278150),(370,139104933036201),(375,56829324605287432133439569433671221335),(379,1837526928123871308),(381,112709740839044),(383,140200014921878),(384,113809252466820),(386,89467447095659424043532296),(387,120406322233476),(388,11437526295343385714710),(389,93393320049403090404974596),(392,1107986125593870486),(394,12617990309),(399,139101979844796),(400,626471413061271037147977580700),(405,1612345848116158543),(406,13208332683068297371689),(407,124825391296333604054179871),(410,9372008966515296960686),(412,140200014946439),(413,963869836059918422),(414,117110606307506),(417,1013427570681233477),(419,15385052987366054633508),(428,51510160965145973619431956719197110278),(433,1860017436120891414),(450,99135754491495030974652433),(460,1139531116677685405),(462,15053020599040051159118),(464,139103590490300),(480,9335169515514481582200),(495,9150589481488032718968),(509,13134568226422339837993),(514,1062977070777794724),(515,299612925046751744395705753631),(517,3456788386828941752405947757497653176093949956),(524,107598235323379624643567657),(528,1071984270166769830),(529,17114800357),(544,15237479035876024066086),(551,136905708314793),(556,995412079304810661),(557,139103254085686),(558,140203236565190),(559,272377942209133270787797884966),(564,1639378441399271468),(571,140204712960173),(573,1135037413527748780),(576,38387490413869084560539692),(577,1648378493358686254),(578,1648386740299874350),(586,140204712976573),(588,1144045712428351662),(605,124807187701924),(615,89464975227449398050234376),(617,16980582631),(618,136905774579798),(628,1139547610292060360),(635,140203236565158),(641,139104060407996),(642,134152566751389),(649,140203706269886),(650,9298185943824139460677),(657,213856219611140),(659,216055242866692),(660,218254266122244),(661,31435797858558812415623188),(662,1751958533056086060),(663,222652312633348),(664,224851335888900),(665,1211526579919372364),(666,4575283472122610548780),(667,1878060425221546052),(669,3547445),(672,9224471042172615352503),(676,3547421),(677,3187055),(679,11437373172956122243103),(680,1008926177124515936),(681,8412679160296561352741),(684,3547433),(685,11363757331797856657444),(686,76473007717346079250292900),(687,3547447),(689,1144039664711049316),(690,1783483730447679532),(691,1819512527466643500),(692,13134536690777708732457),(693,3350845),(694,107598382910851807147368453),(696,3416373),(699,1026940575633997924),(700,74357424264360896213958824),(705,1148555360644874430),(706,981897982156013608),(707,1026900988382969956),(709,900800198816596040),(710,954843394345042004),(713,15200585535083281694728),(716,3514697),(717,1134987379439861884),(718,38085258972476226283339822),(719,1783483732595425356),(721,1143994578694602878),(723,3416405),(725,3514709),(727,3383639),(729,3514711),(731,963850593599782998),(735,3514721),(739,732891939054749636707565772838),(740,3121509),(741,3481957),(749,140203236507838),(755,1008886589873487968),(756,36573843218337834285187080),(757,981897982156111924),(760,2072759),(765,11363649243757330898964),(766,3416445),(767,1116972980930379896),(768,13134550210373489336356),(769,3383679),(770,74357424264358147099336872),(776,711654512695975969),(777,140200013783063),(780,124825428261896389149515817),(781,107598382910851808959569961),(785,1148541614467629206),(789,123709957972125),(794,11363649245956555579433),(801,93091752605228492617228293),(816,968374537145360519),(819,15385039454025237831721),(820,16980222109),(821,140203236368585),(823,1035953266741813289),(825,13208364209366676987945),(826,4464575992129231691817),(827,1697890048626040852),(828,1144052852273913953),(829,255046176679795868404157825046),(832,1117012568181407864),(840,8117378109642684268596),(863,17114202284),(868,1148547662855143593),(869,9371972920119112179817),(870,8412670170691841892436),(871,9408879935012627415209),(872,17114202287),(873,1540269),(874,139101979771037),(880,1035953272043544681),(882,2109625644956379683443027552411689),(891,139104060448925),(906,9408979013656820613174),(912,140204511649982),(916,140204511576247),(921,108202919607636518030991401),(925,9297839136966555172918),(929,17114325164),(930,3416421),(931,12654934852911363571720),(932,3383607),(934,1035937873579024425),(935,1099008066954502340),(937,108202919607636519171989542),(939,12819202207),(940,16710795336),(944,92365419872296),(945,140204712886453),(946,6443139144),(947,6443155528),(948,123709420126280),(949,76171551115762207072157726),(950,1107989424464371881),(952,36572293687334791633207316),(953,140202632208543),(954,11363739315200122454036),(955,1148557009576886460),(957,8486529217774857560160),(958,1148539965200187542),(960,954868135906754644),(961,1116974629257928756),(962,139103590645948),(963,139104060145843),(968,9076622340864785694855),(969,9298230997419579277484),(970,12752224425),(971,1139548159443902652),(973,17114202271),(975,3088693),(976,17114833079),(977,17114300599),(979,1148557009710989502),(981,8053768264),(983,1148555360443285615),(984,127554691563656),(985,3383655),(986,1607842248488697894),(987,1139532766281162906),(989,1148518522240155798),(990,1148557008301629628),(992,1556649),(993,1071984266475577509),(995,16979984541),(996,1148557009711120606),(997,3911092592480805240836),(998,12685058222),(999,13134536684180303421481),(1000,36573732537877240318574614),(1001,8781695134059420057773),(1002,130857454665901),(1003,130857454641328),(1004,140204578291884),(1007,136905708339381),(1009,12685000861),(1011,1098981675453816996),(1013,1148557009711120574),(1015,11363739317949035880468),(1016,99135754586077220420763656),(1017,138552828133500),(1018,1144030861974052948),(1019,1026924080409124996),(1020,2089141),(1022,819750800968704151),(1023,118210252169382),(1024,140204176162999),(1025,262466865186095392525568417819),(1027,1148555359034204343),(1029,16980091054),(1030,140204243271857),(1031,1144031961485680726),(1032,140204243140780),(1033,15643401971191922327581),(1034,140204713099445),(1035,1499293),(1037,1148557009711169726),(1038,1144052858179297366),(1039,1523889),(1043,140204712648885),(1044,139105000005820),(1045,17114652849),(1046,140204511650014),(1047,136353804877944),(1049,1148555360443285679),(1050,1071982620496699568),(1052,99135754491495030840434705),(1054,32038784961280736659415046),(1055,12282355862),(1057,140200014946454),(1058,77078319204407881946759340),(1059,11812585629),(1060,9408947493954840354982),(1062,1116992775226073129),(1063,136353669906519),(1064,314467903544966805623409025044),(1065,1116992766971650089),(1066,9297978755151536250903),(1067,9261364533069014925476),(1068,13208332683068834390054),(1069,139654889152609),(1070,1135006620222169185),(1071,1032498818955718821412696924228),(1072,1878034033720860692),(1073,13208364209916567019561),(1075,140200484135007),(1076,140203236507807),(1077,1148557008100319422),(1078,77078171589914098054824056),(1080,140204712845471),(1081,13208337187766832390185),(1082,123159597981865),(1083,11437373169657520136199),(1084,1144034165945630846),(1085,140200350449823),(1086,140204712566957),(1087,1144037459044016224),(1089,1098981675453816980),(1090,11437233557518913232934),(1091,9298163434072474353694),(1092,8523409182482702393513),(1094,1148545463832150192),(1095,140204713017525),(1096,139100503318692),(1098,1148544913740849353),(1099,1135030259923492960),(1100,14295171158),(1102,9298059812248247607377),(1103,3088713),(1104,981902380337037398),(1105,17114243241),(1106,16979927199),(1107,12987449133546267705376),(1108,16979984551),(1109,140204712960188),(1110,6715317451105015078933),(1111,1616826354845016102),(1112,17114144925),(1113,17114259632),(1114,17114300585),(1115,1693419985244168233),(1116,1108007568553459783),(1117,140204712829133),(1118,13134644787616005333065),(1119,11437445227251557908487),(1120,125907236135081),(1121,17114800359),(1124,140204712960220),(1125,574468258824028433212132106404),(1126,123706333118504),(1127,1044961021591658672),(1128,1134999473195065384),(1130,16712122597),(1131,17114259625),(1132,1108003718585311410),(1133,117661972627496),(1134,16711483432),(1136,11275272232),(1137,17114833065),(1138,12618036868861838041110),(1139,262470492295739760873408970758),(1141,140204712829085),(1142,33249297426092078395867158),(1144,1860047126223708230),(1145,1035925232349929606),(1146,1139540463198052540),(1147,12544240884268099248148),(1148,36573843348946622330732573),(1151,123709958094993),(1152,9408884439714182586569),(1153,140204444647593),(1154,1148548761964372158),(1155,140202833731774),(1156,11363577188362517651485),(1157,139104060407965),(1158,77078097838972647616594086),(1159,1148548761964232863),(1161,1697887849401319444),(1162,1396220891603853334),(1163,1121499673456427156),(1164,1062977069167222960),(1170,1693419987123232809),(1171,127555094257828),(1172,1071986467646464175),(1173,140201759989950),(1174,7379508363184359145493),(1175,1148545462221480112),(1177,9150634525732254580777),(1178,1004420378071195782),(1179,114358941221000),(1180,11437445230550093045801),(1182,140200014823574),(1184,15237762763203378077769),(1185,9298203973620308770991),(1186,123709958095055),(1187,9372022476213258363054),(1188,981901280825409620),(1190,1148545463832068262),(1191,981897982156275784),(1192,9371648620261259255829),(1195,99135754568056224505733137),(1196,140204712960191),(1197,1148557009576632508),(1198,140204713099453),(1200,16040460463),(1201,140204712976574),(1203,1108007568553852951),(1205,127004935766152),(1206,1693419987324559413),(1209,1697891148137685030),(1212,9224227824150015893661),(1214,9150287688079015387221),(1216,140204712984807),(1217,2072757),(1219,129757942775919),(1220,8412724196295184293984),(1221,92367097372725),(1223,12282355871),(1225,1139547061609234532),(1227,9335115478367945072816),(1228,139103590383793),(1231,732891938021731965830582026247),(1233,1148538315932745878),(1235,8486204891529061244949),(1236,8412417914134711410709),(1237,1035953269896061033),(1240,76473561142190686250369192),(1241,9371981942711529709673),(1245,9335047913926496157736),(1246,1148557009576845532),(1247,12752224431),(1249,71637415128336662732808358),(1251,11363649243757330800645),(1254,93997782959210404992327709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5da1a5c38b0df9 0x64c19a417785b2 0x1cfa0c5c1750316 0x4ec10543358696) (w 0x4ec16480ae86d7 0xc440ef817e86db 0xc461be86fc83bf 0x63a18bc3170945)) (q (w 0x3c33c439f847e 0xcd437e83870e36 0xada19ac3110e1a 0x45429542b7861e) (w 0xed603487b0861f 0x10b4133813b0f69 0x99c157830a84cf 0x12fc4c942678c6a))) (q (q (w 0xef623a8918855f 0xefe236844d094d 0x1a821e8c00f0d59 0xf461e883d98706) (w 0xf621f2c059099d 0x20a1ecc69f06b6 0x21c045848d0076 0xa140cb81950946)) (q (w 0x1e6c14e829b0e86 0xf6201dc61703ae 0x22e35580878716 0x84a1ecc2851065) (w 0xa0c14a43e987ce 0x106e2318986882f 0x1a8a223c9150531 0x1a8a22bc6ad0a3e)))) (q (q (q (w 0x147c356446186fe 0xd6c1c086a088ff 0x1a9c1f286168923 0x22c0e0882b03ae) (w 0xaac28f869087cb 0xc641a8861712ae 0x1a9a24bc08b0876 0x128c23e848710c6)) (q (w 0x17b43d986a508da 0xea24ec43b09ce 0x125c24e82ab12ae 0x16641ad86a108c2) (w 0x17dc2ac83e50bea 0x1394426843b09ce 0x1a64248869d0116 0x106c0f5403b8d5e))) (q (q (w 0x56c35384550ce6 0x11fa0f5c3f50d3a 0x13940f584870f92 0x12820f5c69d0876) (w 0x83220dc487087a 0x9ac278820f12ce 0x136c289850d0946 0x2c416189a2841b)) (q (w 0x123400a84150bd6 0x1a9c09d820d08fa 0x1a7421d846f0836 0x7ac230420d857e) (w 0xafc408820d0d4a 0x1d143d983e50076 0x17bc2f6855f0ab2 0x1a7421d84e70bee))))) (q (q (q (q (w 0x139434c884d0922 0x1a8435784db0116 0x206c22b403b86b6 0x86c25c84af100e) (w 0x22c01d8281019a 0xd6c35086af09b6 0x7ae1a688ce8077 0x8360e5880b1331)) (q (w 0xb020bbc4df02ed 0x8b416f420f86fe 0xcc45f421b88ba 0xb7e40583a08067) (w 0x13d41e8851d0d55 0xd3410786a2869b 0x12341f18204841f 0x5de21e8176869b))) (q (q (w 0x11c41e8c95d0a05 0x5fc23983d087cb 0x123c26d87b7046e 0x17aa102c2c1040a) (w 0xb0426d820507ca 0x8141f282be840b 0x83c35782c109b6 0x257445a867c840b)) (q (w 0x1abc16084db0076 0x83c10282bb0d3e 0x816160847e8077 0x1ab4357834d0075) (w 0xee045851f0a3a 0x2042045c3710409 0x33c10e420589b6 0xffa067c4e303c2)))) (q (q (q (w 0x12e410c4185830a 0x432107c4dd0a2e 0x49c3f3410d89c2 0x87626682770f9a) (w 0x243211bc35b0d0d 0x5460a884e105b6 0x11ac3a7845905a5 0x6e625f81b88577)) (q (w 0x322038c18900e1 0x88c03d40c9819a 0x62627881be80f7 0xd0a0dfc44b03d5) (w 0x9f410e41eb86fe 0x9f626389b0843b 0x1fc2139c22304e5 0x137408f42bf886a))) (q (q (w 0x7e25f801e823f 0xc3a133c22304cd 0x10cc1b642c1885a 0x156216805485a7) (w 0x1cb2015c42d0055 0x1c9216dc6e9085e 0x1172187c72d0852 0x3400580070542)) (q (w 0x13c407442a190f2 0xa8421a857681d3 0x1f541a4834f129e 0x141c213848701d2) (w 0x129c1a788ca8543 0x73c23788c10246 0x109c15082650dc2 0xd0e22887de8543)))))) (q (q (q (q (q (w 0x57a13bc2770431 0x215c414436d910a 0x1a521e8c4c708d6 0xadc17443e5801e) (w 0xf8407e42b785d6 0xe1c1bf87f281fb 0x106e09d845e882b 0x2fe05f81e105fd)) (q (w 0x1b24367846f0e85 0xac418541e183aa 0x13c41f085108617 0x10b642e871887c3) (w 0x8940f4883d0ee9 0x21741c3871888af 0x10b222cc38b0e7a 0x1bec1ad870b06fe))) (q (q (w 0xe0c39e442d88b2 0x1bec1ad870b085a 0xd7c473442d88b2 0x47a22cc36906ba) (w 0x1f642a0445f887a 0xd141c2446182fe 0x1aac04586a2870b 0xec3514087810e)) (q (w 0x223201dc0870d42 0xea043c1d5088a 0xdfc350408b870e 0xec045869f06b6) (w 0x5c401f81588077 0x1134091808b82d6 0xd3c1df41cf839e 0x22418e8074877f)))) (q (q (q (w 0x1d60ba81c9010a 0x21d40fe89610f25 0x7541c7839108a2 0x1fe428c870c8113) (w 0x1f3412a80890e12 0x2264c1842d0352 0x4d42af855906d9 0xa5c1358206826b)) (q (w 0xedc45080a71016 0x1a1c09d817d075a 0x29e2f886b711c6 0x118c38082ab0c35) (w 0x140c4ac803b02eb 0xf4c1d687a70ec6 0x12543de86ed09b2 0x131c0ba41c98e06))) (q (q (w 0x1d8c4de85030076 0x1d140e481ff076e 0x1a1c0be84e70bde 0x12543de86ed00fe) (w 0x110c22286dd0e06 0x1fe3818981084e 0x15a405388c90e01 0x17dc2f7855f0e8a)) (q (w 0x5f401d86ed02ce 0x238c4c183870d0e 0x1212053c07f0dba 0x1ecc1968673059e) (w 0x5f40b385f70bda 0x11c38088e30d0e 0x17c435b8507014e 0x71c16f40a780fe))))) (q (q (q (q (w 0x10bc38086870dba 0x1fc05384290862 0x141c290860b0a96 0xea03fc4f507da) (w 0x11d435f40a78ff2 0xd3c243882b0946 0x71e3e0817c82eb 0x17bc3a281eb07f1)) (q (w 0x11d43a181c709ce 0x71e380842908c6 0x19d20e4c055014d 0x1adc048803b03d6) (w 0x17b43a287b30392 0x5f40b385f70bde 0x5d438187010d0e 0x128c28587c08123))) (q (q (w 0x1c0c0e3809103aa 0x2461a783f102ea 0x1f2a0bac3d71289 0xff416e86ed0236) (w 0x22f401981eb070e 0x157c3a287b30b32 0x17dc2f785ed0bea 0x228c01d896d044a)) (q (w 0x1c2c0c486b70e0a 0x3a4381842900fe 0xfc41a986dd0e02 0x2440ba88a107a6) (w 0xcb40ce859c838f 0x1ecc0b188bd0ce6 0x17bc2f685590e8a 0x59c09d80590bee)))) (q (q (q (w 0x1b740e3868702fa 0x1adc30e83530852 0x62447f83f10e06 0x22841c983d301d2) (w 0x141c382809102ea 0x246380807f0e16 0x5f40b3889f1071 0x91433b41758d0e)) (q (w 0xec4b68225013a 0x18ec15581751146 0xebc37687030d6e 0x10d41d580e90312) (w 0xd5c36e88a10c3a 0xcfc1a983490632 0x71e45883c482eb 0x72604e82450fdd))) (q (q (w 0x18ec1dc83af038d 0x14ec1c386ed0392 0x1adc214896d0bee 0x228c46b87030076) (w 0x5d63858175010e 0x17bc0e3c3470ecd 0x144c14086b7124a 0xebc45083d7091a)) (q (w 0x7ae34383ed0772 0x5f40f588f90c75 0x7ae1c386ec82fb 0x5d40fc855302fa) (w 0x139403f87010122 0x18ac4504091814e 0x3f609583db01fa 0x2dc2b286430a51))))))) (q (q (q (q (q (q (w 0x194c13682710166 0x8c4058863b01fa 0x14ec49c820b0392 0x59c09d85f70abe) (w 0x1fe401d82250e0a 0x176c41a893481fb 0x121c415845d045a 0x66a07ec0fd0e06)) (q (w 0x136424383f3087a 0x1c0c07081668257 0x3f413582850256 0xec112820302b6) (w 0x73c3a140e18ff2 0x1a1c0f087c1050a 0x1812070c20301c2 0x137422f829b0506))) (q (q (w 0x38435b828111ae 0x1fc385809103d6 0x2463e6803a80ff 0xd1c4c084430db9) (w 0x249437285ef0e06 0x238c34381f90aa6 0x13fc11284c90dda 0x1adc01d870108e6)) (q (w 0x209c4ac87431016 0x139413582850502 0x25cc4b640e189d6 0x24ac14f86ec81fb) (w 0x128c04e855d072a 0x18ec259810f0a26 0x25740f487ef091e 0x20a411d880b04be)))) (q (q (q (w 0x1c04235820d1192 0x14ec3a287b300aa 0x25b42fb85ef0bda 0x13ac11389830076) (w 0x1564b187030862 0x1a1c02a87a10d6d 0x147c38588e301c2 0x2b202ac07f0dfe)) (q (w 0xefc0b988a1075a 0x93440f846b089a 0x18ec04e81ea80ff 0x1c0c44486dc815b) (w 0x1fc3808429086a 0x1fe126881f1016 0x1a1c13e80470e99 0x17bc273807f03f2))) (q (q (w 0x97c05687ef0ae2 0x8940f184e50476 0x3f203fc5f10d6e 0x10ec38180e18276) (w 0xa6436e82bb04d6 0x834023878511ea 0x1adc11284c708d6 0xdba023c07f0be2)) (q (w 0xaac3b441738992 0x186c15281730dda 0x2b41dd86f708c6 0x14ec3a285fb012a) (w 0x7e449285f70bde 0x139434380470e02 0x6a42f886b7044a 0x260c01d404780fe))))) (q (q (q (q (w 0x1bfc385804700ff 0x154386851d0a32 0x15604e88f6808f 0x1bea056c2590075) (w 0xf8c4364173874a 0x13941ad87aa82eb 0xc2c160417d8eb2 0x135400f419b8bf6)) (q (w 0x12ac4bc401f8e1a 0x6dc0ac41cf895e 0x129c4a384a0836f 0x1d0c3ec823883d7) (w 0x105c2bc41f982fe 0x1c341ad86fc83fb 0xfc01e82168407 0x1c0c1ad86f2807b))) (q (q (w 0xd6c1bf86dc807f 0x8e61c683870db6 0x129a117c22f023d 0x93621e846b041a) (w 0x9661d183a70c71 0xa543ca882b11e5 0xa0e007804684fb 0x1bfa14fc00f0dfd)) (q (w 0x172c40942c186b6 0xb061c182c0859f 0x45440985cb0f9d 0xc2e3e1879285bf) (w 0x108218ec35b0e19 0xc72196c48905b2 0x65c23d431d8706 0xc7618e834a86a7)))) (q (q (q (w 0x2ee05d82cb06e5 0xb2e461851b0639 0x1bba160c38f0581 0xb0418ec38f0716) (w 0xd2e24989048583 0x1652121c243073d 0xa3a1abc957068e 0x134c3f9428f8716)) (q (w 0xa3e1c1828f06ca 0xa3e14782cb0581 0x1a12160c9170075 0x852165c6830556) (w 0x26ec3cb436d8586 0x95e12b803a86df 0x12cc09e818b0805 0xa3c26088d50892))) (q (q (w 0x62e2408508827b 0xac6158811b0a55 0x1a3419580330f95 0xfbc1fb82cb0cd6) (w 0x1ecc2df811b06d2 0x17d4489855f0b4e 0x9ec2fb85ef0bda 0x1a1404e83a50d1e)) (q (w 0x26044d542cb861a 0xddc4ae83a08657 0x260446d82651356 0x139c213851f0d2a) (w 0x2374349836504f6 0x75c22a84a684cb 0x257423886151052 0x1a5419f834509d6)))))) (q (q (q (q (q (w 0x1a0c082851f07de 0xf741c0864b0b0a 0x1a1c1bb83e707c6 0x16fc1e383a506b6) (w 0x237434982650bea 0xec40a869486ef 0x1a2c08282cb0a3e 0xf7422e864b0b0a)) (q (w 0xd941ba83e707c6 0x23743498265078e 0x99611b837709b2 0x21f434580550075) (w 0xe9428f869508ee 0x8dc46e8693040a 0x1562f785a704ca 0x8dc02a83810d05))) (q (q (w 0x1a5423b832a80ab 0x15427384270a3e 0x9ec1328237040a 0xdba02ac8dd0d26) (w 0x1a54275895d069a 0x136c46e86930a3e 0x1a1c28f83e4846f 0x1a1446e8693046e)) (q (w 0x81202ac69700aa 0xecc1ee850308e6 0x236c1a686d50b0a 0x18bc46888eb04be) (w 0x2374349869700aa 0x258c4ae81fc80ab 0x2374349851f0d2a 0x8de33f828109ba)))) (q (q (q (w 0x8da132c81f10f5 0x1d8402ac69700aa 0xd6c466423786ca 0x15434482370d0a) (w 0x8de22182d480ab 0x6614d8019052d 0x15213dc51d00a9 0x3c46640558a32)) (q (w 0x237434980550d2a 0x15413d868880ab 0x123c494850e80ab 0x15602a88e084f7) (w 0xea052c0a50075 0x10fc09241dd83ba 0xb2e282803a824b 0xea0fdc1fb0075))) (q (q (w 0x95401d42498492 0x2ae055803a84ab 0xea0fbc1f70075 0x2a401d40a38146) (w 0xb56262803a8153 0xea195c4cb0075 0x7d401d436f899a 0x7660ec803a83eb)) (q (w 0xea0f9c1f30075 0x49c01d41db83b6 0x4be0f1812e824f 0xea098c1e30261) (w 0x94401d43759086 0xdde25d803a84a3 0xea0bdc1e302f5 0x217c01d42018402))))) (q (q (q (q (w 0xe4e448803a871b 0xea1cac87d0075 0x1d8c01d439f9106 0xeb6413803a8757) (w 0xea00ec01d0075 0x93c01d43af8eda 0xede0f1892c849f 0x270a19ec33d0075)) (q (w 0xce401d43b983c6 0x87610e803a8673 0xea1a1c3430075 0xcec01d43bb885a) (w 0x226044803a8677 0x4f21dfc88f0075 0x49401d413d83c6 0x1be414786f28077))) (q (q (w 0x9b41388566824b 0x42978547017a 0x2f613783588003 0x78e20f87d70545) (w 0x9b609d88af0ce5 0x9be0c7899f0a5d 0x9c61fc85c909f1 0x1ec0cf822b0305)) (q (w 0x106c0bf89cd1272 0x11f424783bf0de2 0x11c441486f30c72 0x258c4ae86d50fd6) (w 0x147c18686fb09d6 0xf741f186ef1292 0x89c102878107aa 0x14320c1c6fd09b6)))) (q (q (q (w 0x67e26d84f107ba 0x4cc23e83b90941 0xb241e6823311da 0x1bc421581430172) (w 0x13441a1844f063a 0x1be40be81d508a2 0xdc40a14233824a 0x26c47642a38df2)) (q (w 0x160c28783c708fa 0x8cc328409b89a2 0x1bb4164809b050e 0x10ac13c86b50546) (w 0x113c48186f10956 0x1bf4268812503aa 0x204dc6f902fa 0xd7c10582070066))) (q (q (w 0xa8e09d89728467 0x1ecc13580fb0e65 0x1cfa07dc5ed0546 0x10e41a3431d843e) (w 0xd6641f81de8687 0x146c1dcc8b30e7d 0x63612e818d0e7a 0x1cfc28d85f10e79)) (q (w 0x1c5c1ac818d0f46 0x63606684e306fe 0xd661ad86c10e12 0x4e609c80b70415) (w 0xae4236844b0801 0x91c2b585de8417 0x3241ba424788d2 0xdd61c787088573)))))))) (q (q (q (q (q (q (q (w 0x2a419d80c90f21 0xb541d7839f03b2 0xad615a87088677 0x204c1cfc5cb07f9) (w 0xaa4155842b021e 0x1c24147870302fa 0x1bfc17f880e8553 0x6e438584af06ea)) (q (w 0xaa40e2863a875f 0x1c041d780c900c2 0x6e426086ed0e16 0x1c2419d82b50986) (w 0x6e622787088193 0x75442389430f81 0x22e493808a838b 0x172c045810f0c01))) (q (q (w 0x18ec04e83690b52 0x2240ea8451038a 0x1eac1d182ab0856 0x13d41ba86ff0286) (w 0x1c2414787030e02 0x1c2a064c0c90372 0x32638480c905ca 0x22a404580210261)) (q (w 0x75422884e9004a 0x2294044838b0032 0x134426b828f0722 0x1bfa010c7090192) (w 0x32426a83750a36 0x86010870b0e12 0x2734380846b0279 0xa3c381807f1272)))) (q (q (q (w 0x9638480210d0e 0x203a044c5a711ed 0x1c2c1ba86ff014e 0x50c384408b80fe) (w 0x154c16785688193 0x7c211870b0e02 0x9200fc6870e1a 0x17c400c86b704d6)) (q (w 0x7c283851b0e16 0x1bfc04580c902fa 0x7e384802106ea 0x95c0ed881f0539) (w 0x24e2012c2d50596 0x58c13585550e92 0x18741258059052e 0x10cc0e081d7103e))) (q (q (w 0x96c40e408b8276 0x9403b808b0f8e 0x1c0c0be88170d6e 0x1a1c1ba86ff051e) (w 0x7c31d87090042 0x3f2010c047003f 0x9611281a70356 0x1c22045c79503f9)) (q (w 0x3c00f40c9801e 0x216c43f8718827b 0x69e3a1879482c7 0x6ae246880d125d) (w 0x12dc278820b0aa1 0x716144850e8373 0x6120fec09908b1 0x79c1a34185830e))))) (q (q (q (q (w 0x2642ee41e78b4e 0xca415f420b88d2 0x1e7c3ba424b85da 0x2394384425792da) (w 0xdfc14142898dce 0xaa41bf813c8553 0xafe08783d0856b 0x16a2137c26f0acd)) (q (w 0x23dc155842b073e 0x9640b986468597 0xbe418183c282e7 0xde01b82e884b3) (w 0x1c5a167c37d0041 0xe0c38b42d58a32 0x5c60b8805485cb 0x29c0b180a90401))) (q (q (w 0x2a601083830e2e 0x2a2174c5190df1 0xeea054c02106fe 0x2b40fd42ed8a32) (w 0x29c38d41fb8656 0x7ec181c3bb0a32 0xdfc2f380a303ba 0xdfc17280210152)) (q (w 0xc8c3bb40a38042 0x2a619580ad0756 0x10bc11382a309cd 0x15401d870e83bb) (w 0x10bc21d84350e22 0xa5c05683028077 0x1520fdc3830e2e 0xe0436f81a903ba)))) (q (q (q (w 0x6a61c1871704d6 0x1340b281c1108d 0x29412780d7021e 0x13418240a58196) (w 0x12f20b2c0cb01ae 0xfcc093817f046a 0x7d40f983470e1e 0x17bc26f810f02ca)) (q (w 0x1b7c27385f70ab2 0x49e1c187170702 0xddc1b7843d0051 0x1f2c0ae824a8053) (w 0xe3408b83a9040e 0xa438782ab068e 0x29431e812703ee 0x17d42af85590b32))) (q (q (w 0x89c27385f70bde 0x1c441358713005a 0xe0436f803b0352 0x1bbc0fd83830e2e) (w 0x16c0a6896a8053 0x6a4388802900aa 0x6cc14e402983f6 0x58a014c1fb0052)) (q (w 0x87433087f70726 0xa435c81d90572 0x7ec1c187170006 0xa601082cf0146) (w 0x9541dd874310fd 0x1c5c0fd8029015a 0x841bf80210706 0xeea01dc51f0053)))))) (q (q (q (q (q (w 0xee01d807f80fe 0x28e1f383dd01c5 0x1cfc03fc51b00fd 0xec01480210706) (w 0x30406585fe8053 0x10e415583568077 0xa60538028814b 0xdc408bc5190405)) (q (w 0xcf40148371105e 0x8041dd801d0582 0x49e16a871a803b 0x7dc18a81db0039) (w 0x59605386fc803b 0x7405683bb05d2 0xe1c014835b071e 0x5609d80148353))) (q (q (w 0x195431e81030c3d 0xe2c09341038c22 0x147c39f41278dde 0x49c3fa838b0a36) (w 0x6a400e80ad0776 0x76014835b014e 0xbb2056c3890dbd 0x29c1014127856a)) (q (w 0x740558371024e 0xe3c3c140a78052 0x29e053801d0052 0x2ac053807f0ddd) (w 0x740558165003a 0x58a00ec02906b6 0x16c02a407f88ba 0x29e28f85e680b7)))) (q (q (q (w 0x13941ad8383003d 0x27c3d9802e803f 0x15a4428801b0b8a 0xe0c1c587f28037) (w 0x13941c1813c8157 0x9fc04d40ab8156 0x26e272801f0156 0x156409a81c304dd)) (q (w 0x2d402b8059047e 0x19ec04782670bb2 0x4ec21582c901e2 0x15e03d8467022a) (w 0x15a047c01f0285 0x7404d805500ee 0x139409286f50156 0x23c0be82790d6a))) (q (q (w 0x9fc37e4057803e 0x2ac02b86f10846 0x15200fc38b003e 0x7445b80578f82) (w 0x1c4203bc01f0e2e 0x13d416182c900fe 0x39a03fc1150e1e 0x23e09d82d30026)) (q (w 0x86c41583310949 0x26e21e845d090e 0x21ec13582c50ca9 0x1c440b1882b0532) (w 0x156c11d8565011e 0x1c4c3ba813503d2 0x8c42ac843b09ea 0x89445b85f70a76))))) (q (q (q (q (w 0x2f404d871a811f 0xadc388815d01fa 0x148c03f858910e6 0x44c08a870f06c2) (w 0x1ecc2cc8877011e 0x17dc2f685f50abe 0x1c4c1b8835b116e 0x1fe21d82e3044a)) (q (w 0x5dc21e87d70aa1 0x19540598446811f 0x14b42a2887b0142 0x1c4c2ad8347048a) (w 0x18d411d85fb022a 0x2ae18c84a28143 0x1d0c2a88479036a 0x20ac26d87eb069a))) (q (q (w 0x28205ac487033e 0x1d1408481350462 0x17dc2f7855f0a76 0x1c5c21d8225116e) (w 0x20b2050c115051e 0x2f61f18221096e 0x21c222831b0aa2 0x121c0cf882b0d92)) (q (w 0xdec3fe8424810f 0x20b41428281096e 0x121c1f182d90bb6 0x28401440e789b2) (w 0x28614080298d72 0x2362014c02900a9 0x136428780290972 0x1c3c05a871906e2)))) (q (q (q (w 0x19ac36f882b011e 0x67c04380e70aa2 0x19ac36f80a1090e 0x23c38780e70aa2) (w 0x21c0cf871900aa 0x20ac2438371016a 0x10d4162801c8053 0x1954135828f0e2e)) (q (w 0x1ae401486ff050e 0x26241fd40878502 0x15ec3a283b500aa 0x118c0c9801d0612) (w 0x21c36f84430942 0x9ac415848707ea 0x2e414787170e86 0xa437f82870caa))) (q (q (w 0x4aa043c2810d72 0xa04043870f03c2 0x24040dc4087850a 0x12ac014843d0136) (w 0x1364043850f096e 0x2e41b1408f890e 0x128c1a982948143 0xa7c41582f90666)) (q (w 0xa424380870bb6 0x1e6c1f5408f811e 0x13c42ed882b011e 0x121c26c80870a1e) (w 0x13bc40f40298052 0x85a043c4a709fe 0x79c333408f81aa 0xaac09485ef06ce))))))) (q (q (q (q (q (q (w 0x15421b898b09ce 0x3560e98198816b 0x16dc1c080b50b15 0x163205ac587001e) (w 0x3c2db80b506fa 0x3c1be85b6816b 0x114c02a40e78b36 0x69c1e181b481e3)) (q (w 0x257445580b51162 0xfb428e85a309b6 0x166c18380e703fe 0x179a05ac30105f6) (w 0x2d62cd80b5056a 0x7fc05a83830d01 0xc0417d830701ce 0x39e28e821e816b))) (q (q (w 0x26fa092c2230c69 0x131c15d4127850a 0x4f60ec82768257 0x7120a1c2230335) (w 0x10cc30c415d89ba 0x1d60dd807482cb 0x91a04fc09f0561 0x88c015417d830e)) (q (w 0x61e0e680548057 0x152090c12100a9 0x113402a419983aa 0x69e22280548337) (w 0x152032c06500a9 0x18402a406980d2 0x17e02f805480c3 0x1520a2c14500a9)))) (q (q (q (w 0x53402a4147828e 0x52e0a58054829b 0x152091c12300a9 0x52402a406380c6) (w 0x5ae0b580548293 0x1520b4c16900a9 0x5b402a416f82de 0x5560ad815480ab)) (q (w 0x55a0a9c15b02a5 0x56c097415782b6 0x2d605a801c825f 0x5ba0adc757039d) (w 0x147c2ff416d8332 0x179a0d4c0b50706 0x7a20d4c1a906fe 0x5720d9c5f70a76))) (q (q (w 0x22a0aec47d0fb2 0x137442441b98502 0x7160cc825a8377 0x29e05a8387014d) (w 0x16341ad81a90b6d 0x7c2ff40a7814e 0x48c02a40a7814e 0x33c05340b5830e)) (q (w 0x54c0d340cf80c2 0x121c25b841d084a 0xdc0b04187905a 0xde2ca855700a6) (w 0x23a029c2250039 0x664459408f8292 0x73618c85028353 0x5c20e7c2ab05bd))))) (q (q (q (q (w 0x52c06741d580d2 0xdc414f8896819f 0x5ba0edc01f0e2e 0x1c6a0a5c14b034e) (w 0x2b20eec1db0052 0x2b61ad86ef0ea6 0x1ecc03bc5ed00ed 0xe2436f842f0ea6)) (q (w 0x786388801f0e2e 0x2b20d4c1a90d71 0x24f425c81330f5e 0x1c6c26e828105fe) (w 0x17b43d9843103b6 0x1c4400e822902ce 0x79e00f871703ba 0x1ae41c4807f0dbd))) (q (q (w 0xd6c37780b103ce 0xdc414f8719003a 0xa6a03fc01f0e2e 0x10c4056847d101a) (w 0xa0426e85ed0f66 0xdac35c81db0e36 0x59c2fb855f00fe 0x740ee87110452)) (q (w 0x83a056c01f0e2e 0xdcc47883c708fa 0x4cc1c486df0592 0xdac35c8281015a) (w 0x1bbc2af85af00fe 0x59c1ad85f70bda 0x7c38b82290862 0x1c4400e81db0e36)))) (q (q (q (w 0x23c403b407f83ba 0x1b7c16481bb08fa 0x76c38d82810712 0xd6c37781dd0e22) (w 0x23c4433837280ef 0x76c38d820904d6 0x16bc2fb855f00a6 0x7c38b896d0bda)) (q (w 0x77438882c9003a 0x6ee0cc879a815b 0x1b7c05680b90caa 0x1bbc03b86b90712) (w 0x1fc0ed871b06b6 0x1a40b640778266 0x1dc213842f0dbe 0x1c4400f87170266))) (q (q (w 0x1d9203bc07f03ba 0x6cc273416d86b6 0x7840c8815c83cf 0x1374140808b028a) (w 0x43c0f382250d72 0x1bbc03b816f02e2 0x1c440b6842f06b6 0x96c31e824503ba)) (q (w 0x740ed871b00fe 0x7c38b829f0e32 0x25b40d4408b86e2 0x1c3c42c87b30bda) (w 0x5b421780770336 0x1c6c03f81dd0e22 0x7c38b801d03b6 0x1ae405c80ac80ef)))))) (q (q (q (q (q (w 0x16c03080a7017e 0x6ec32a80770116 0x10bc03f81db0e36 0x1c5c0ee871102da) (w 0x1de03f8199003e 0x11bc20282f3094d 0x15441ee82050246 0x136c0d58199037e)) (q (w 0x1b7c218877b084e 0x1fe0148711085e 0xa7a03bc0770dfd 0x1da045c1630702) (w 0x13fa03fc08b00fe 0x13b424d848b1016 0x5dc07c84a10aa2 0xa7c126846b098e))) (q (q (w 0x1c3c01483f302c6 0x10bc21a81990e22 0x109c03f86df0876 0x22e19881f080ff) (w 0x274489831f057d 0x131c23586ef0642 0xdf414f40ad8c7a 0x3e43e380ac81f3)) (q (w 0x1ae4029801d041a 0x6643e340ad8be2 0x1bbc00781c681f3 0x3e408a829f06fa) (w 0x25b4056870f0bde 0x7403f85f10d72 0x58402781c282bb 0x115c04b818f0b8e)))) (q (q (q (w 0x17ec09a8241047a 0x271c2ac8125022a 0x66414e404f8a76 0x57431e804f012f) (w 0x25b42fb80ad0e1e 0x1c4c2f886b900a6 0x2572027c01d00fe 0xdf437740ad89b6)) (q (w 0x17dc29d8909026b 0x7414f805312da 0x116c12f863d0476 0x2027c07f009e) (w 0x1b42029c9390272 0x18f40aec7e30396 0x1fbc1be86ef013a 0x8ec4b685f70a76))) (q (q (w 0xa2c17f416d803a 0x5b435c80cd0502 0x5de26d83e882db 0x4089801304ad) (w 0x89409d89390462 0x17dc29d85590abe 0x71405980b712da 0x1c4438981770caa)) (q (w 0x4d2009c3710052 0x14ec009863d0392 0xa52009c96d0bee 0xc241b5826b0332) (w 0x8942fb855f0026 0x74014871112da 0xce413e82188027 0x1ae209ac28103b2))))) (q (q (q (q (w 0x136c0b680130372 0x4f2009c0290e32 0xa612a8091028a 0x13c0b1801300ed) (w 0xc6413d401380fe 0x11c44ad84fd04a2 0x492027c32b09d6 0x19dc0b340778f3e)) (q (w 0x2b4455407f8452 0xb8406089a2827b 0x8a421b88f8828b 0x5f403b416d822a) (w 0x1eec0d081670c66 0x8ac04981570c82 0x1d0c0bf81f912c6 0x4bc114811501aa))) (q (q (w 0x14d203bc63f014e 0x16641ae811905ba 0x17d41a385370f66 0x5f615585ef0bda) (w 0x5f44b681b90c65 0x109c07886410c6e 0x66425184a7090e 0x13ac1ec863f00ee)) (q (w 0x1e1c0548669061a 0x11c428183250632 0x44c029801480ef 0x17dc48986bb0abe) (w 0x1c7403f81670482 0x2740b6871f0cae 0x19bc114808d00ee 0x1d0c4b181570f76)))) (q (q (q (w 0x4bc06a81f90126 0x1e1c28183250152 0x29c27583d908e2 0x14c0c186b480a7) (w 0x258c04981570f76 0x4bc06a874303f2 0x140c3c38325012e 0x4f445d84710152)) (q (w 0x13ac1ec80ad014e 0x19a029c87109b6 0x4bc06a807306aa 0xbc44d1406783a6) (w 0x19c07884a70182 0x74c23983b3028a 0x20b410283ad036a 0x14c00683dd10d6))) (q (q (w 0x21c41ec80ad0106 0xd3426d84eb014e 0x4840b84053827a 0x19bc03182050332) (w 0x1d242f6896d084e 0x2c4435826b0612 0x28c0c0406386f2 0x13ac05686690f0e)) (q (w 0xf74003847110d6 0x157c104826b10d6 0x18c37084e70bee 0x2c41128005069a) (w 0x25a002c00f008e 0xb841bd4063815a 0x19e1c0834d09b6 0x1c7433489a70251))))))))) (q (q (q (q (q (q (q (q (w 0x2039c6f30dc6 0x57c01a81110166 0x11f40e08733002a 0x1ecc2ac849f094e) (w 0x157c49c813b0bda 0x5611284e70bee 0x195c00a80ad0399 0x24cc039802f0e3e)) (q (w 0x156423888bb09ca 0x139c2f687b30bee 0xe0403186e1044a 0x19c1ee83e7000e) (w 0x4409e834d000a 0x147c007804700a6 0x18ca002c0130a3a 0x19a403186b502da))) (q (q (w 0x1b4c10240119176 0x2b4008800707ba 0x4f41a680050d76 0x147c007804700a6) (w 0x268a002c0130a3a 0x461c080cd05c2 0x136c00280ad0371 0x812002c00f008e)) (q (w 0xe54027800707ba 0x14c1a684db000a 0x147428f800f008e 0x2ac28140058026) (w 0x5623880ad1056 0x14243819f000e 0x11c1a6851d00a6 0x16009851f001e)))) (q (q (q (w 0x121c0cf80150015 0xd1c1db4015869a 0xbe4b682570bde 0x1af445682cb0d65) (w 0x26a412b402f805e 0x7e2017c02f0e2a 0x19a43c380e30da6 0xf6443882fd08e2)) (q (w 0xd605684db09d6 0x115c027c10f02d1 0x4cc09f853b00b6 0x10a427380fd0bee) (w 0x1bd43788639044a 0x14e01686b50de6 0x103c37189a711ed 0x2c44d182c305ae))) (q (q (w 0x157c2d387b30412 0x25b42fb85ef0bda 0xe043704067844a 0x124027406780ce) (w 0xe044d186e1005e 0x5402980cb00b6 0x74c13584eb0e52 0xecc1cd886b075a)) (q (w 0xf7410281b50762 0x1c740708714805f 0x18ca024c66f0452 0x1bca027c16d00ce) (w 0x12402786b504da 0xecc1d8802f0452 0x9ac1d681b50736 0x21ac394820508fa))))) (q (q (q (q (w 0xd400583dd033e 0xc004834d09d6 0x11c09e8005002a 0x1ecc0154005801e) (w 0x6ba007c5f70bda 0x940ce813f0346 0x8f42948565034a 0x157c43087b306be)) (q (w 0x17dc2f785ed0232 0x8944b68257013e 0x1740254015813a 0x67c005402582aa) (w 0x1b0a015c4870cd6 0x8a40dc85e90276 0x10c426d80590776 0xbe1b287f30e5a))) (q (q (w 0x136c0dc80cb0049 0x189c040802f0dd2 0x20ac40681d7091a 0x96c0e081990396) (w 0xd943f9817709b6 0x9600280130a3e 0xbe23683170811 0x23a012c15d0049)) (q (w 0xab408e40358502 0x21841b4835f0482 0x89412b85ef0b4e 0xeec04e801512da) (w 0xb439a872d05b6 0x1b0c374864702e6 0x1261b287f3006a 0x5340cf832d03c5)))) (q (q (q (w 0x6640248487034e 0x1261b287f309b6 0x12e392816d0775 0xd7c361818f0465) (w 0x157c3d981130372 0x244c11d8241047a 0x22dc03f85f70bda 0x1cb400e809d0452)) (q (w 0x12421d804b045a 0x136c1ad87350dd2 0x12632383650fe6 0x164420982f505a1) (w 0xd7c29381370566 0x169c3d9811306d2 0x8f42f785ed1226 0x8a403f81670482))) (q (q (w 0x1cb41dd8431013a 0x1cd402583f5045a 0x12e171835b005a 0x15400580451345) (w 0x95c392810f037e 0xb5c0168735002a 0x241b287f30006 0x274078892f00be)) (q (w 0x81402280b4802b 0x6fc00583dd1346 0x1cb41dd8015061e 0xd449786c30056) (w 0x12c0cc80f100be 0x5cc323804905ae 0x147c1b287f3004a 0xc0048013000a)))))) (q (q (q (q (q (w 0x197409980a0802b 0x17b402d879b02de 0x5ba012c22512da 0x1b0c1408149007a) (w 0x1bec1be8021004a 0x1ba40cc83bb085e 0x9628f86fb0712 0x1df407280430201)) (q (w 0x5dc1f080d309e6 0x19743b58887050e 0x1bea015c4db0012 0x644098402d86fa) (w 0x6e40a4803d02d2 0x101c36184dd0502 0x841dd82c9079a 0x10340cc8003005a))) (q (q (w 0x1bec1c486e9085e 0x664012819b051a 0x10402a40258a3e 0x2114250894d0326) (w 0x121c11681a7029a 0x147c0cc80250e5a 0x1b0c42a806e804b 0x1f4201ac26b0502)) (q (w 0x1b0c42a8133044e 0xfac19b8151042a 0x5e42ed84b709e2 0x1c942438021006a) (w 0xf61be80f3045a 0x7443d823b0249 0x24942fb853b0083 0x5e425c810d0d86)))) (q (q (q (w 0x1c9401e865d050e 0x1bec243822d1056 0x263c14881de807b 0x10e14384dd01a2) (w 0x72024c1650bd9 0x1ba402186c30062 0x197401580210712 0x10c428f86fb0a3a)) (q (w 0x250449e402b804a 0x22dc361873b0bda 0xf34218801d080e 0x1ba41be80210592) (w 0x1bec00180090712 0x1cb4015803d0e5a 0x147c00a8025007a 0xdca001c013000a))) (q (q (w 0x1ba416484410c26 0xf3419786c30712 0x59c2f685af0862 0x55c49e40098452) (w 0x1ba200ac0c5131e 0x5436180490712 0x10340b380090cba 0xd414c40098452)) (q (w 0x8a402086350476 0x1b0a00ac53b003a 0x1c942fb80151166 0xe24374809b116e) (w 0x74004872d1056 0x1400180210df6 0x30a004c0130a3e 0x56243866b033e))))) (q (q (q (q (w 0x8632e888710d1 0x1428f802d0011 0x121c0ab40098026 0xbfc25c83d90a1e) (w 0x136c14087ff019a 0x61409c820a804b 0x45409483ff0cce 0x1c9428a855f0e8a)) (q (w 0x22dc21e85f70bde 0x1ba418687d70876 0x12dc1f188950186 0x20ac11481790bb6) (w 0xd943f98487033e 0x24941a185ee8057 0x8dc39286e9022a 0xac142815309ee))) (q (q (w 0x1b0c00e84870042 0x861b287f3004a 0xd440b080590c4d 0xbc37484a3021e) (w 0xf8c06181bf08da 0x143c28984ab096e 0xae26d880d033e 0x9ac015847d0821)) (q (w 0x3f42ac87b30e4a 0x4ec2fb85ed001e 0x84396843102ce 0x7411480250d86) (w 0x241b287f30e6a 0x4c002851f0a3a 0xe2416d40098006 0x860bd8126801f)))) (q (q (q (w 0x11a012c009012d 0x166417582c906fa 0x2fc361896d0bea 0x18403280a7113a) (w 0x147c374872d009a 0x5a445981588057 0x109c0d380f10056 0xb60cc825b0042)) (q (w 0x1a4243800f0055 0x65c01681710942 0x66435f81990a3e 0x8940d9896c801f) (w 0xb63a180568057 0x2400e800f0322 0x4c00280250006 0x30c0088158801f))) (q (q (w 0x24bc00a83bd02de 0x460cc80f100d2 0x1b0c0b4810f04ad 0x27414d8281036e) (w 0x8400882db0c8e 0x1c9200ac19904b6 0x5ac2d3819b11ee 0x95c4b6810f0bde)) (q (w 0x29c05f86c302b2 0x27416d801500c2 0x8400886e90c8e 0x61a008c19904b6) (w 0x67c3e980c307c6 0x121c0d3811f0fae 0x5cc26d802d0022 0x8400786fb0fe6))))))) (q (q (q (q (q (q (w 0x240cc801d04b6 0x4c28f80050006 0x1612e829c8007 0x1dc4365810f03a9) (w 0x4c2004c22501fa 0x4cc0b7816b00c2 0xe8409540098012 0x11ac4cb800f8f0a)) (q (w 0x8dc36584e68023 0x218424581470bde 0x9ac14a823b1016 0xd944a880110012) (w 0x1b1411281a701f2 0x160cc8005003a 0x140a5805b019d 0xf42002c199066a))) (q (q (w 0xda411d8727054a 0x17bc2d3886111ee 0x1bac12b896d021e 0x7aa004c22501fe) (w 0x95c4d9846b0362 0x1a40b78171021e 0x25441d2800901e2 0x3e43248199003a)) (q (w 0x142f886c50622 0x97c4848648800b 0x9ac14c40098476 0x834007872f1272) (w 0x14ec004855f06ca 0x1baa004c01d0452 0x242b184190702 0x25b42fb85ef0e8a)))) (q (q (q (w 0x14188801d0d8a 0x147400181630506 0x83400840098026 0x10c421b872f0e4e) (w 0xc441b28009084e 0xc0b18283000a 0x42002c0130a3a 0x12004c20d087a)) (q (w 0xe00181630be2 0x1c005800d014d 0x1e1548002800b 0x37400b853300e1) (w 0xa005c0eb01da 0xb14328400d86fe 0x3e023826306b6 0x1d0c14382a106fe))) (q (q (w 0x46001805704d6 0x3ec05c83db0ca1 0x139c36d82c905a6 0x11c01f826306b6) (w 0x44035874d001a 0xa006c01d0006 0x360068011870e 0x22343eb83490009)) (q (w 0x121c07481a70332 0x15b41b082428027 0xac12b874506c6 0x17bc2f684630172) (w 0x128c37a8651022a 0xd6c36686f109ce 0x86c131881f069e 0x13cc00280470fe6))))) (q (q (q (q (w 0x1c841a5890f07aa 0x1ac24380e90bb6 0x1c001800d0026 0x10940228622802b) (w 0x12dc24384d9030e 0x128a00bc3d5105a 0x14012c34f08ea 0x74c007801705b2)) (q (w 0x1d0c14382850542 0xc074801504d6 0xe1c00e800d090e 0x2c4149400d8006) (w 0xb2427981df0bda 0x207c0e988b7085e 0x11c01f817b0332 0xdfc0dc88170536))) (q (q (w 0xa0426e8239000e 0x24ca007c003001a 0x123c3eb84a308da 0x9240148091103e) (w 0x3a00ac4dd026a 0xd3c2728015070e 0x6241408907000a 0xbba007c003001a)) (q (w 0x11842f6814f0b5e 0x11c415802509ce 0xf1c1ea84b70972 0x1c84400806b0876) (w 0x3c24380130bb6 0xa040c48907000a 0x36001800d0472 0xc1bf81170829)))) (q (q (q (w 0x1e008800d000e 0x1c17182390005 0x67c05e80048007 0x69c002c7d7090e) (w 0x167a003c199090e 0x233a006c3c903fa 0x4541a3400f8336 0x6d43ab82528023)) (q (w 0x56045837a8027 0x6d412f815b0025 0x19a40ba82048027 0x226437c4017836a) (w 0x25f4014c371004b 0xe94012402b81f2 0xdc43c2825f0c8a 0xe5c45c402d8736))) (q (q (w 0xd0434082e7005f 0x42c058839d064e 0x157c2cc80370412 0x173c2e6874501de) (w 0xaac09483ff012a 0xe6c1b887ab0872 0xe9432281150e62 0x9d403d872b09be)) (q (w 0x1cfc32d86c110a6 0x5c009881708c6 0x191412f86691216 0xb43918029074a) (w 0x1c5c1cd873d0056 0x4c1d180248027 0x7c1bf83710e2e 0x9611185fa8027)))))) (q (q (q (q (q (w 0x36c189806d0315 0x3ac076836901ba 0x16e42a485a70c06 0xd141f785c30b76) (w 0xae1e78105013a 0x5a4405802700e9 0x22a400c829d01ae 0x21a013c19900ca)) (q (w 0x11ac3c283210632 0xb2c39182af0336 0x2741b2823b03ca 0x8c042402d8c8a) (w 0xa7401d81691016 0x19401388a90032 0xab420540198332 0xda447b81410166))) (q (q (w 0x169c103820903da 0x170c2dd855f0a76 0xfbc120823d005a 0x6431283450056) (w 0x196c08283cf04ea 0x2743988013025a 0x1c5c10887170c8a 0x104c16387ca8047)) (q (w 0xda415682a70066 0x15ec2e985750b56 0x9e04e88611212 0x128c24c81bd0529) (w 0x1e1419082590632 0xae157820d08d6 0x8ec01582450e79 0x4ec2198723004e)))) (q (q (q (w 0xd9401188530036 0x1cc400985070052 0x1cac36086e70c8a 0xae1b888988047) (w 0x5ac0b8805b02b1 0x16fc453800e805b 0x8142ba83c702ea 0xb4087812303de)) (q (w 0x3e0cc80130336 0x2dc16680510071 0x2c2988079027e 0x37406c82f71006) (w 0x98423280eb05ba 0x16a413885490f66 0x46c08c85ad0b4a 0xb2c47b82ab0856))) (q (q (w 0x84122800f0e46 0x196c08280630e7a 0x1cc400981990f36 0x191404e86c10e56) (w 0x914455873c8017 0x10cc39180270476 0x2c42981430276 0x1cfc01586f9013a)) (q (w 0x1cc4009872b0046 0x1b0438b86e70c8a 0x1c8c04485ba8017 0xd9404e800907de) (w 0x40c1e783450052 0x4b400c865b0c4a 0x1cfc38b86450026 0x1c39f8211000e))))) (q (q (q (q (w 0x4a439140078e2e 0xa41b2809d0012 0x12007c6e70c8a 0x1cfc21e84871056) (w 0x1be40e7851b0e46 0x214c007873d0056 0x1b9c322800b000e 0xe041bf818d0e2e)) (q (w 0x1407c8210800b 0x1c12d873e800f 0x52003c0050332 0x20a41ef86810962) (w 0x19a41cc820d08d6 0x97c07b400b84be 0x6c28d87230e7a 0x1cac1be86f906b2))) (q (q (w 0x3e00380050dce 0x561a683c1002d 0xa9c16682c70019 0x16fc4ab82eb07de) (w 0x15f42bf85a704c2 0xd1402c84330af6 0x44c000400d820e 0x156429d81610462)) (q (w 0x3d405983ef0b86 0x3449c836b0272 0x10cc02c8345020e 0x75c12d40018276) (w 0xdf437c80010c4a 0x196c398801306e2 0x205c42986c102ee 0x1cfc00280150e7a)))) (q (q (q (w 0x1b9c3958007001e 0x61bf83810e2e 0x1892003c0070e2d 0x1c8c03e8115014a) (w 0x19a41cc800b0d02 0x1be40638001000a 0x5dc39f821106fa 0x1c38b86e7000a)) (q (w 0x179424185088017 0xb9c01780ee801b 0xc9c1a083c10d02 0x9cc10480b1001a) (w 0x165430380950132 0x4409480370af6 0xf3c08a84390556 0x214c39f872304ea))) (q (q (w 0x5437c80090d82 0xdf42f8825f0cd2 0x1400084df081a 0x1cfc415825a8013) (w 0x1cf400280010a36 0x1c005865b0012 0xe041bf86e70e2e 0x32439e4001803e)) (q (w 0x4ec05740058002 0xc7438440078446 0x39c38440098002 0x1e6c004400b8002) (w 0xc2c0b8400d8332 0x6640d384870136 0xa6c0ca8742801f 0xd1431281d1126e)))))))) (q (q (q (q (q (w 0x16bc2dc83ef067e 0x664007872b0512 0x121c0d6400f8dce 0x16bc144872b034e) (w 0xfbc2dd85b90bfa 0x3c0328625068a 0x13d41d381050012 0x196c1e686e70332)) (q (w 0x3e0008709001a 0x3c32281c50639 0x213a007c0010e12 0x1c2400780118712) (w 0x1b02007c0050002 0x21a439f4013800e 0xdb200ac3c70796 0x153c1b9813304d6))) (q (q (w 0x15bc3a485af06c6 0x26c24387230c6a 0x438482d30e56 0x1dcc00940178dce) (w 0x1cfc39582c90866 0x1c241e383cb002a 0x1d1c14440138002 0x1641a282c90866)) (q (w 0x75c41586250e56 0x4c073873f0f36 0x4e00087090dce 0x189200ac1d71165) (w 0x1b041308015070a 0x10cc14480070b62 0x438486e70592 0x5e1118016800f)))) (q (q (q (w 0x1cac00b822f0d81 0xf34073873f000e 0x438480130cb6 0x10cc22085928027) (w 0x4438440178592 0x3c00980010033 0x1b0400583b8801f 0x66400087090172)) (q (w 0x2e007800d0cb6 0xb2421981650b25 0x1894395834500b2 0x1e6c0eb800d9056) (w 0x1b9c05c865b0012 0x5a009c0010e12 0x18943958059068a 0x5425c81330e42))) (q (q (w 0x2417f893d0502 0x1c2437380130d82 0x2c00780b10002 0x84a005c0010032) (w 0x196c143826501be 0x32007c3c7079a 0xaf2006c87b04d2 0x941b080bb0212)) (q (w 0x15fc2b887450b66 0x9ac104835b0af6 0x20ac04d82990e46 0x196c05c80070e56) (w 0x1b04429800f001a 0x91432281c5102e 0x1c243738009000a 0x44005823b0002))))) (w 0x1c5a002c0010e12 0x4384884f070e 0x74001801f000a 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h41 h58 h64 h76 h80 h81 h92 h96 h108 h120
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u57 (R u41 Z2921 41) 57)
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z1340 u92 92),Z2588,Z3876⟩,⟨(R Z350 u69 69),(R u96 Z1586 96),Z2824,Z4021⟩,⟨Z776,(R u101 Z1894 101),(R Z3207 u128 128),Z4125⟩,⟨(R u21 Z1078 21),(R u108 (R u76 Z2258 76) 108),Z3579,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z64 65),Z1393,Z2643,Z3911⟩,⟨(R Z481 u12 12),(R u101 (R u65 Z1698 65) 101),(R (R u120 Z2907 120) u128 128),Z4040⟩,⟨Z921,(R u101 Z1937 101),(R u64 (R (R Z3288 u32 32) u56 56) 64),Z4143⟩,⟨(R u21 Z1133 21),Z2340,Z3668,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1517,(R u120 Z2678 120),Z3954⟩,⟨(R u76 Z542 76),Z1761,(R u121 Z2974 121),Z4062⟩,⟨Z956,Z2016,Z3372,Z4167⟩,⟨Z1182,Z2375,Z3763,Z1182⟩⟩,⟨⟨(R u76 Z181 76),Z1543,(R u101 (R u85 Z2746 85) 101),Z3981⟩,⟨Z648,Z1814,(R u121 Z3040 121),Z4106⟩,⟨Z1013,(R u57 (R u41 Z2080 41) 57),Z3517,Z1013⟩,⟨(R u121 Z1277 121),Z2424,Z3818,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1364 u25 25) u59 59),Z2592,Z3886⟩,⟨(R Z404 u80 80),Z1592,(R u120 Z2838 120),Z4025⟩,⟨Z792,(R u101 Z1901 101),(R (R Z3237 u59 59) u61 61),Z4130⟩,⟨(R u21 Z1086 21),(R u108 (R u76 Z2264 76) 108),Z3632,(R u21 Z1086 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1409,Z2649,Z3917⟩,⟨(R u76 Z499 76),Z1724,(R u121 Z2930 121),Z4045⟩,⟨Z929,(R u37 Z1959 37),Z3321,Z4149⟩,⟨(R u21 Z1143 21),Z2347,Z3712,(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1527 96),(R u120 Z2684 120),Z3960⟩,⟨(R u76 Z546 76),Z1773,(R u121 Z2978 121),Z4082⟩,⟨Z970,(R u120 Z2045 120),Z3458,Z970⟩,⟨(R u96 Z1216 96),Z2386,Z3778,(R u96 Z1216 96)⟩⟩,⟨⟨(R u76 Z187 76),Z1551,(R Z2777 u56 56),Z3993⟩,⟨Z683,(R Z1842 u44 44),(R (R Z3100 u92 92) u128 128),Z4112⟩,⟨(R Z1036 u92 92),(R (R Z2143 u44 44) u58 58),Z3525,(R Z1036 u92 92)⟩,⟨(R (R Z1310 u25 25) u58 58),Z2428,Z3830,(R (R Z1310 u25 25) u58 58)⟩⟩⟩,⟨⟨⟨Z35,Z1384,(R (R Z2616 u49 49) u59 59),Z3896⟩,⟨(R u65 Z434 65),Z1605,(R u120 Z2842 120),Z4029⟩,⟨Z894,(R u37 Z1911 37),(R Z3260 u128 128),Z4134⟩,⟨(R u85 Z1107 85),(R u108 (R u76 Z2269 76) 108),Z3644,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1482 85),Z2656,Z3944⟩,⟨Z512,Z1732,(R u121 Z2935 121),Z4052⟩,⟨(R Z934 u81 81),(R u101 Z1985 101),Z3327,Z4156⟩,⟨(R u85 Z1156 85),Z2361,Z3721,(R u85 Z1156 85)⟩⟩,⟨⟨Z148,Z1533,(R u120 Z2691 120),Z3970⟩,⟨Z555,(R Z1787 u33 33),(R u121 Z3026 121),Z4090⟩,⟨Z982,(R u120 Z2053 120),Z3495,Z982⟩,⟨(R u96 Z1222 96),Z2401,Z3784,(R u96 Z1222 96)⟩⟩,⟨⟨(R Z270 u5 5),Z1570,(R u120 Z2793 120),Z4001⟩,⟨(R Z723 u80 80),(R u108 Z1849 108),(R u121 Z3143 121),Z4116⟩,⟨(R Z1041 u92 92),Z2170,Z3564,(R Z1041 u92 92)⟩,⟨(R Z1314 u58 58),(R (R Z2485 u80 80) u128 128),Z3861,(R Z1314 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1389 u92 92),Z2630,Z3902⟩,⟨Z469,(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2858,Z4034⟩,⟨Z901,(R u101 Z1933 101),(R u64 Z3265 64),Z4139⟩,⟨Z1128,(R Z2325 u105 105),Z3658,Z1128⟩⟩,⟨⟨Z113,Z1496,Z2663,Z3950⟩,⟨Z531,Z1750,(R u121 Z2941 121),Z4056⟩,⟨Z944,(R u101 Z1996 101),Z3335,Z4160⟩,⟨(R u85 Z1168 85),Z2370,Z3758,(R u85 Z1168 85)⟩⟩,⟨⟨Z160,(R u96 Z1539 96),(R u37 (R u21 Z2716 21) 37),Z3976⟩,⟨Z619,Z1808,(R u121 Z3036 121),Z4102⟩,⟨(R Z988 u81 81),Z2059,Z3510,(R Z988 u81 81)⟩,⟨(R u121 Z1265 121),Z2417,Z3792,(R u121 Z1265 121)⟩⟩,⟨⟨Z308,(R u96 Z1582 96),Z2799,Z4013⟩,⟨Z749,(R u101 Z1889 101),(R (R Z3183 u58 58) u61 61),Z4121⟩,⟨(R u85 Z1064 85),(R u108 Z2203 108),Z3572,(R u85 Z1064 85)⟩,⟨(R Z1336 u92 92),(R (R Z2562 u49 49) u58 58),Z3866,(R Z1336 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1341,Z2589,Z3880⟩,⟨(R Z352 u69 69),(R u96 Z1587 96),(R Z2829 u56 56),Z4022⟩,⟨Z779,(R u101 Z1895 101),(R Z3208 u128 128),Z4126⟩,⟨(R u21 Z1080 21),(R u108 (R u76 Z2259 76) 108),Z3604,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1396,Z2645,Z3913⟩,⟨(R u76 Z488 76),(R u101 (R u65 Z1704 65) 101),(R (R u120 Z2909 120) u128 128),Z4041⟩,⟨Z922,(R u101 Z1939 101),Z3317,Z4145⟩,⟨(R u21 Z1140 21),Z2341,Z3670,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1518,(R u120 Z2679 120),Z3956⟩,⟨(R u76 Z543 76),Z1765,(R u121 Z2975 121),Z4063⟩,⟨Z957,Z2022,Z3390,Z957⟩,⟨(R (R Z1206 u32 32) u56 56),Z2377,Z3764,(R (R Z1206 u32 32) u56 56)⟩⟩,⟨⟨Z183,Z1544,Z2753,Z3983⟩,⟨(R Z666 u69 69),Z1818,(R u121 Z3041 121),Z4107⟩,⟨Z1014,(R u57 (R u41 Z2083 41) 57),Z3519,Z1014⟩,⟨Z1288,Z2425,Z3820,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1365 u25 25) u59 59),Z2593,Z3887⟩,⟨(R Z405 u80 80),Z1597,(R u120 Z2839 120),Z4026⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),Z3257,Z4131⟩,⟨(R u85 Z1103 85),(R u108 (R u76 Z2265 76) 108),Z3635,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1447,Z2650,Z3940⟩,⟨(R u76 Z501 76),Z1726,(R u121 Z2931 121),Z4047⟩,⟨(R Z930 u81 81),(R u37 Z1961 37),Z3322,Z4151⟩,⟨(R u21 Z1144 21),Z2356,Z3713,(R u21 Z1144 21)⟩⟩,⟨⟨Z139,(R u96 Z1529 96),(R u120 Z2685 120),Z3963⟩,⟨(R u76 Z547 76),Z1774,(R u121 Z2979 121),Z4084⟩,⟨Z971,(R u120 Z2047 120),Z3465,Z971⟩,⟨(R u120 (R u96 Z1217 96) 120),Z2388,Z3780,(R u120 (R u96 Z1217 96) 120)⟩⟩,⟨⟨Z190,Z1553,(R u120 Z2790 120),Z3995⟩,⟨Z694,(R Z1843 u44 44),(R u121 Z3132 121),Z4113⟩,⟨(R Z1037 u92 92),(R u108 Z2156 108),Z3539,(R Z1037 u92 92)⟩,⟨(R (R Z1311 u25 25) u58 58),Z2430,Z3854,(R (R Z1311 u25 25) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1385,(R (R Z2618 u49 49) u59 59),Z3897⟩,⟨(R u65 Z443 65),(R u96 Z1634 96),Z2849,Z4031⟩,⟨Z897,(R u37 Z1912 37),(R Z3261 u128 128),Z4135⟩,⟨(R u85 Z1109 85),Z2276,Z3652,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1487 85),Z2657,Z3945⟩,⟨Z524,(R Z1734 u33 33),(R u121 Z2936 121),Z4053⟩,⟨Z936,(R u101 Z1986 101),Z3328,Z4157⟩,⟨(R u85 Z1157 85),Z2365,Z3722,(R u85 Z1157 85)⟩⟩,⟨⟨Z151,Z1536,(R u120 Z2692 120),Z3971⟩,⟨Z556,Z1797,(R u121 Z3027 121),Z4094⟩,⟨(R Z983 u81 81),(R u120 Z2054 120),Z3505,(R Z983 u81 81)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z2411,Z3786,(R u120 (R u96 Z1223 96) 120)⟩⟩,⟨⟨(R Z295 u69 69),Z1571,(R u120 Z2794 120),Z4003⟩,⟨Z724,(R u108 Z1855 108),(R u121 Z3144 121),Z4117⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2195 u44 44) u59 59),Z3568,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1322,(R u121 Z2516 121),Z3862,Z1322⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1390 u92 92),Z2639,Z3905⟩,⟨Z476,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R u120 Z2888 120),Z4037⟩,⟨Z903,(R u101 Z1934 101),(R u64 Z3267 64),Z4140⟩,⟨Z1129,Z2329,Z3661,Z1129⟩⟩,⟨⟨(R u65 Z115 65),Z1500,Z2667,Z3951⟩,⟨Z532,Z1755,(R u121 Z2943 121),Z4057⟩,⟨Z945,(R u101 Z1998 101),Z3339,Z4161⟩,⟨(R u85 Z1169 85),Z2371,Z3759,(R u85 Z1169 85)⟩⟩,⟨⟨(R u76 Z175 76),(R u96 Z1540 96),(R u101 (R u85 Z2736 85) 101),Z3978⟩,⟨Z621,Z1810,(R u121 Z3037 121),Z4103⟩,⟨Z989,(R u57 (R u41 Z2067 41) 57),Z3512,Z989⟩,⟨(R u121 Z1268 121),Z2418,Z3810,(R u121 Z1268 121)⟩⟩,⟨⟨(R Z323 u5 5),(R u96 Z1583 96),Z2804,Z4015⟩,⟨(R Z772 u80 80),(R u101 Z1890 101),Z3204,Z4122⟩,⟨(R u85 Z1066 85),(R Z2222 u105 105),Z3574,(R u85 Z1066 85)⟩,⟨(R Z1337 u92 92),(R (R Z2563 u49 49) u58 58),Z3868,(R Z1337 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1346,Z2590,Z3881⟩,⟨(R Z400 u80 80),(R u96 Z1588 96),(R Z2830 u56 56),Z4023⟩,⟨Z781,(R u101 Z1896 101),(R Z3210 u128 128),Z4127⟩,⟨(R u21 Z1081 21),(R u108 Z2261 108),Z3613,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1398,Z2646,Z3915⟩,⟨(R u76 Z497 76),Z1712,(R (R u120 Z2910 120) u128 128),Z4042⟩,⟨Z924,(R u101 Z1940 101),Z3318,Z4146⟩,⟨(R u21 Z1141 21),Z2342,Z3707,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1519,(R u120 Z2680 120),Z3958⟩,⟨(R u76 Z544 76),Z1770,(R u121 Z2976 121),Z4064⟩,⟨Z967,Z2029,Z3412,Z967⟩,⟨(R u96 Z1213 96),Z2380,Z3775,(R u96 Z1213 96)⟩⟩,⟨⟨(R u76 Z184 76),Z1545,Z2770,Z3985⟩,⟨(R Z669 u69 69),Z1822,Z3052,Z4109⟩,⟨Z1015,Z2117,Z3521,Z1015⟩,⟨Z1299,Z2426,Z3821,Z1299⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1366 u59 59),Z2594,Z3888⟩,⟨Z406,Z1598,(R u120 Z2840 120),Z4027⟩,⟨(R u21 (R u1 Z842 1) 21),Z1905,(R Z3258 u128 128),Z4132⟩,⟨(R u85 Z1104 85),(R u108 (R u76 Z2267 76) 108),Z3639,(R u85 Z1104 85)⟩⟩,⟨⟨Z88,(R u21 Z1449 21),Z2651,Z3941⟩,⟨Z504,Z1727,(R u121 Z2932 121),Z4048⟩,⟨(R Z932 u81 81),(R u37 Z1970 37),Z3323,Z4152⟩,⟨(R u21 Z1145 21),Z2358,Z3715,(R u21 Z1145 21)⟩⟩,⟨⟨Z141,(R u96 Z1530 96),(R u120 Z2686 120),Z3964⟩,⟨(R u76 Z548 76),Z1775,(R u121 Z2981 121),Z4086⟩,⟨Z972,(R u120 Z2049 120),Z3467,Z972⟩,⟨(R u96 Z1219 96),Z2389,Z3782,(R u96 Z1219 96)⟩⟩,⟨⟨Z261,Z1565,(R u120 Z2791 120),Z3997⟩,⟨Z697,(R Z1844 u44 44),(R u121 Z3137 121),Z4114⟩,⟨Z1038,Z2161,Z3545,Z1038⟩,⟨(R (R Z1312 u25 25) u58 58),Z2435,Z3858,(R (R Z1312 u25 25) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1387,(R Z2619 u59 59),Z3900⟩,⟨Z459,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2850,Z4032⟩,⟨Z898,(R u37 Z1915 37),(R Z3262 u128 128),Z4136⟩,⟨(R u85 Z1110 85),(R u101 Z2304 101),Z3653,(R u85 Z1110 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1488 85),Z2661,Z3948⟩,⟨Z528,(R Z1735 u33 33),(R u121 Z2938 121),Z4054⟩,⟨Z941,(R u101 Z1987 101),Z3329,Z4158⟩,⟨(R u85 Z1159 85),Z2367,Z3724,(R u85 Z1159 85)⟩⟩,⟨⟨Z154,(R u96 Z1537 96),Z2697,Z3972⟩,⟨Z558,Z1799,(R u121 Z3028 121),Z4098⟩,⟨(R Z984 u81 81),(R u120 Z2056 120),Z3508,(R Z984 u81 81)⟩,⟨(R u120 (R u96 Z1226 96) 120),Z2414,Z3787,(R u120 (R u96 Z1226 96) 120)⟩⟩,⟨⟨(R Z298 u69 69),Z1572,(R u120 Z2795 120),Z4006⟩,⟨Z743,(R u37 Z1873 37),Z3158,Z4118⟩,⟨(R u85 Z1060 85),(R u108 Z2201 108),Z3569,(R u85 Z1060 85)⟩,⟨Z1334,Z2541,Z3863,Z1334⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1391 u92 92),Z2641,Z3908⟩,⟨Z478,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R u120 Z2889 120),Z4038⟩,⟨Z906,(R u101 Z1935 101),(R u64 Z3270 64),Z4141⟩,⟨(R u21 Z1130 21),Z2330,Z3663,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1506,(R u120 Z2674 120),Z3952⟩,⟨(R Z534 u12 12),Z1758,(R u121 (R Z2945 u105 105) 121),Z4058⟩,⟨Z946,Z2009,Z3341,Z4165⟩,⟨(R u85 Z1170 85),Z2372,Z3760,(R u85 Z1170 85)⟩⟩,⟨⟨(R u76 Z176 76),(R u96 Z1541 96),(R u101 (R u85 Z2742 85) 101),Z3979⟩,⟨Z622,Z1811,(R u121 Z3038 121),Z4104⟩,⟨Z992,(R u57 (R u41 Z2070 41) 57),Z3514,Z992⟩,⟨(R u121 Z1271 121),Z2420,Z3813,(R u121 Z1271 121)⟩⟩,⟨⟨Z335,(R u96 Z1584 96),Z2806,Z4017⟩,⟨(R Z773 u80 80),(R u101 Z1891 101),(R Z3205 u128 128),Z4123⟩,⟨(R u85 Z1068 85),(R u108 (R u76 Z2253 76) 108),Z3577,(R u85 Z1068 85)⟩,⟨(R Z1338 u92 92),(R (R Z2565 u49 49) u58 58),Z3874,(R Z1338 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z1363 u25 25) u59 59),Z2591,Z3882⟩,⟨(R Z403 u80 80),(R u96 Z1589 96),(R u120 Z2837 120),Z4024⟩,⟨Z786,(R u101 Z1898 101),Z3211,Z4128⟩,⟨(R u21 Z1085 21),(R u108 (R u76 Z2262 76) 108),Z3620,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1403,Z2647,Z3916⟩,⟨(R u76 Z498 76),Z1723,(R (R u120 Z2911 120) u128 128),Z4043⟩,⟨Z927,Z1958,Z3319,Z4147⟩,⟨(R u21 Z1142 21),Z2345,Z3708,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1524 u32 32),Z2682,Z3959⟩,⟨(R u76 Z545 76),Z1771,(R u121 Z2977 121),Z4080⟩,⟨Z969,(R u120 Z2043 120),Z3427,Z969⟩,⟨(R u120 Z1215 120),Z2382,Z3776,(R u120 Z1215 120)⟩⟩,⟨⟨(R u76 Z185 76),Z1546,Z2771,Z3990⟩,⟨Z677,(R Z1839 u44 44),(R (R (R Z3076 u44 44) u58 58) u59 59),Z4111⟩,⟨Z1022,(R u41 Z2124 41),Z3524,Z1022⟩,⟨Z1305,Z2427,Z3823,Z1305⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R Z1367 u25 25) u59 59),(R (R Z2615 u49 49) u59 59),Z3892⟩,⟨(R u1 Z408 1),Z1599,(R u120 Z2841 120),Z4028⟩,⟨Z883,(R u37 Z1906 37),(R Z3259 u128 128),Z4133⟩,⟨(R u85 Z1106 85),(R u108 (R u76 Z2268 76) 108),Z3641,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1478 85),Z2655,Z3943⟩,⟨Z505,Z1728,(R u121 Z2934 121),Z4049⟩,⟨(R Z933 u81 81),(R u37 Z1971 37),Z3325,Z4153⟩,⟨Z1154,Z2359,Z3716,Z1154⟩⟩,⟨⟨Z147,Z1532,Z2688,Z3969⟩,⟨Z554,Z1785,(R u121 Z2982 121),Z4088⟩,⟨Z980,(R u120 Z2051 120),Z3488,Z980⟩,⟨(R u120 Z1221 120),Z2392,Z3783,(R u120 Z1221 120)⟩⟩,⟨⟨Z264,Z1566,(R u120 Z2792 120),Z3999⟩,⟨(R Z720 u80 80),(R u108 Z1846 108),(R u121 Z3138 121),Z4115⟩,⟨(R Z1040 u92 92),(R Z2168 u105 105),Z3563,(R Z1040 u92 92)⟩,⟨(R (R Z1313 u25 25) u58 58),(R Z2457 u44 44),Z3859,(R (R Z1313 u25 25) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1388 u92 92),Z2627,Z3901⟩,⟨Z465,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z2852,Z4033⟩,⟨Z899,(R u101 Z1932 101),Z3263,Z4138⟩,⟨(R u85 Z1111 85),(R u101 Z2317 101),Z3656,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1493 85),Z2662,Z3949⟩,⟨Z529,(R Z1737 u33 33),(R u121 Z2939 121),Z4055⟩,⟨Z943,(R u101 Z1995 101),Z3331,Z4159⟩,⟨(R u85 Z1166 85),Z2369,Z3756,(R u85 Z1166 85)⟩⟩,⟨⟨Z157,(R u96 Z1538 96),(R u37 (R u21 Z2710 21) 37),Z3973⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z1800,(R u121 Z3029 121),Z4100⟩,⟨(R Z985 u81 81),(R u120 Z2057 120),Z3509,(R Z985 u81 81)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z2416,Z3789,(R u120 (R u96 Z1228 96) 120)⟩⟩,⟨⟨Z300,(R u96 Z1580 96),Z2797,Z4011⟩,⟨Z747,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u64 Z3173 64),Z4119⟩,⟨(R u85 Z1062 85),(R u108 Z2202 108),Z3570,(R u85 Z1062 85)⟩,⟨(R Z1335 u92 92),Z2557,Z3864,(R Z1335 u92 92)⟩⟩⟩,⟨⟨⟨Z61,(R Z1392 u92 92),Z2642,Z3909⟩,⟨Z479,(R u101 (R u65 Z1692 65) 101),(R (R u120 Z2906 120) u128 128),Z4039⟩,⟨Z920,(R u101 Z1936 101),(R u64 Z3276 64),Z4142⟩,⟨(R u21 Z1131 21),Z2333,Z3665,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1507,Z2677,Z3953⟩,⟨(R u76 Z541 76),Z1760,(R u121 Z2973 121),Z4060⟩,⟨Z954,Z2011,Z3349,Z4166⟩,⟨Z1180,Z2374,Z3762,Z1180⟩⟩,⟨⟨Z177,(R u96 Z1542 96),(R u101 (R u85 Z2745 85) 101),Z3980⟩,⟨Z647,Z1813,(R u121 Z3039 121),Z4105⟩,⟨Z1011,(R u57 (R u41 Z2074 41) 57),Z3515,Z1011⟩,⟨(R u121 Z1274 121),Z2421,Z3817,(R u121 Z1274 121)⟩⟩,⟨⟨Z344,(R u96 Z1585 96),Z2823,Z4018⟩,⟨(R Z775 u80 80),(R u101 Z1892 101),(R Z3206 u128 128),Z4124⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u108 (R u76 Z2256 76) 108),Z3578,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1339,(R Z2567 u58 58),Z3875,Z1339⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
