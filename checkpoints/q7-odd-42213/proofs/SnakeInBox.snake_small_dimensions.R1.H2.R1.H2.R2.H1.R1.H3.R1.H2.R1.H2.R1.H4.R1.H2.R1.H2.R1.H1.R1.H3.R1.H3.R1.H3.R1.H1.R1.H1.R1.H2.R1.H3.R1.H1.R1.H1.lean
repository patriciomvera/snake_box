import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2715844 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 57349) (lf 57349)) (node (lf 88521357598865) (lf 15772336214) (lf 88521357598865) (lf 88521357598865)) (lf 46734143692805) (lf 9076870068535266394310)) (node (node (lf 110511187370117) (lf 13087473688) (lf 110511187370117) (lf 110511187370117)) (lf 1433763) (lf 1695949) (lf 132507191861423)) (node (node (lf 86321931657363) (lf 14228414548) (lf 86321931657363) (lf 86321931657363)) (lf 12282405043) (lf 114912724066449) (lf 1153060609606910140)) (node (node (lf 102815008792731) (lf 12214796342) (lf 102815008792731) (lf 102815008792731)) (lf 106115557187765) (lf 105181121517887267174711324) (lf 3178801))) (node (node (node (lf 1409359877) (lf 3457393) (lf 1409359877) (lf 1409359877)) (node (lf 319523) (lf 131956697071716) (lf 319523) (lf 319523)) (lf 1630279) (lf 66528037642313)) (node (node (lf 918828892453707908) (lf 98966515908636) (lf 918828892453707908) (lf 918828892453707908)) (lf 12684992653) (lf 100344827939109294114897932) (lf 13577312604388730732592)) (node (node (lf 1237015) (lf 16912769148) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 8043744303020015894674) (lf 3162371)) (node (node (lf 85837127663781805736230924) (lf 12885934144) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 7084401006900703232156) (lf 105785658223678075989245982) (lf 3244349))) (node (node (node (lf 1543577607) (lf 3359103) (lf 1543577607) (lf 1543577607)) (node (lf 8412490009117514285188) (lf 1032299) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 127008023109831) (lf 893035)) (node (node (lf 6493974569610265067656) (lf 10603487262) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040468655) (lf 100949364644900102929432590) (lf 2023603)) (node (node (lf 118207768879251) (lf 16107503728) (lf 118207768879251) (lf 118207768879251)) (lf 12953493657) (lf 1540282755446259734) (lf 3211535)) (node (node (lf 88521357615255) (lf 16107724912) (lf 88521357615255) (lf 88521357615255)) (lf 106115691307167) (lf 1585320401457250336) (lf 3375433))) (node (node (node (lf 1122313) (lf 109960827043856) (lf 1122313) (lf 1122313)) (lf 127005875298439) (lf 12101424440460528091144) (lf 139104127590605)) (node (node (lf 14161240211) (lf 10604232734) (lf 14161240211) (lf 14161240211)) (lf 106114751783081) (lf 62127843418185) (lf 827445)) (node (node (lf 18143619768341) (lf 131953475846196) (lf 18143619768341) (lf 18143619768341)) (lf 16845889723) (lf 16846119067) (lf 3440925)) (node (node (lf 53328528793617) (lf 138551887888456) (lf 53328528793617) (lf 53328528793617)) (lf 12953559201) (lf 1062977070778040516) (lf 3424599)))) (node (node (node (node (lf 1106053) (lf 3506535) (lf 1106053) (lf 1106053)) (node (lf 123705863954577) (lf 14362329174) (lf 123705863954577) (lf 123705863954577)) (lf 125907840344261) (lf 9076870068535266164902)) (node (node (lf 110512261177481) (lf 123155503644696) (lf 110512261177481) (lf 110512261177481)) (lf 1925307) (lf 1695939) (lf 1080995317913600174)) (node (node (lf 117110136283283) (lf 15033720928) (lf 117110136283283) (lf 117110136283283)) (lf 12282388627) (lf 132506252353737) (lf 69826438225983)) (node (node (lf 120407194820755) (lf 13087801408) (lf 120407194820755) (lf 120407194820755)) (lf 139100906021045) (lf 69825498701915) (lf 3375413))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 1859747) (lf 15435915366) (lf 1859747) (lf 1859747)) (lf 47833655336967) (lf 128108608659657)) (node (node (lf 87420906365063) (lf 13087506460) (lf 87420906365063) (lf 87420906365063)) (lf 1433647) (lf 15906480325) (lf 141303419347153)) (node (node (lf 17044108140551) (lf 12215189558) (lf 17044108140551) (lf 17044108140551)) (lf 170427993604118) (lf 117112149942421) (lf 3252619)) (node (node (lf 103914386186381) (lf 14228676692) (lf 103914386186381) (lf 103914386186381)) (lf 35738356211759) (lf 123710025162911) (lf 3408193))) (node (node (node (lf 4764917767) (lf 3506559) (lf 4764917767) (lf 4764917767)) (node (lf 56628540137479) (lf 16107159664) (lf 56628540137479) (lf 56628540137479)) (lf 8486466157489772093634) (lf 1925347)) (node (node (lf 7674638256168252850312) (lf 100066161770526) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226767) (lf 14027448463) (lf 1859795)) (node (node (lf 118209782161559) (lf 100067638165556) (lf 118209782161559) (lf 118209782161559)) (lf 105565331554456) (lf 999917328870719638) (lf 3277077)) (node (node (lf 8191075032088930599054) (lf 16913031292) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 864796144299262110) (lf 141302345490593) (lf 3539273))) (node (node (node (lf 40133852274697) (lf 15771762704) (lf 40133852274697) (lf 40133852274697)) (lf 97318121824393) (lf 114912455614661) (lf 9298240007368015970476)) (node (node (lf 29138736029715) (lf 12080930868) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607919) (lf 53331750363153) (lf 16577650871)) (node (node (lf 1261025489527685140) (lf 105565330604086) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1548349) (lf 53332555816989) (lf 3522847)) (node (node (lf 53328528777241) (lf 125358553464916) (lf 53328528777241) (lf 53328528777241)) (lf 17248559265) (lf 1062977070777794724) (lf 3178845)))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (node (lf 106113677893777) (lf 15772418144) (lf 106113677893777) (lf 106113677893777)) (lf 125908377247941) (lf 66527500755045)) (node (node (lf 86321394720901) (lf 15771828248) (lf 86321394720901) (lf 86321394720901)) (lf 4094042157) (lf 1925339) (lf 62129856913489)) (node (node (lf 117108257235077) (lf 15436374118) (lf 117108257235077) (lf 117108257235077)) (lf 1387141674136010772) (lf 8855446076609906966728) (lf 1720444884026638398)) (node (node (lf 981886983818403986) (lf 123158187999296) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472885) (lf 53332690001951) (lf 3522869))) (node (node (node (lf 10000343173) (lf 3473785) (lf 10000343173) (lf 10000343173)) (node (lf 95119098552453) (lf 138553901154406) (lf 95119098552453) (lf 95119098552453)) (lf 98531217785703672605851654) (lf 128108608430249)) (node (node (lf 113810124972175) (lf 123155772080156) (lf 113810124972175) (lf 113810124972175)) (lf 4228243495) (lf 1695823) (lf 9445818464107210014896)) (node (node (lf 47830433718279) (lf 13423149128) (lf 47830433718279) (lf 47830433718279)) (lf 9076653868811560468630) (lf 117112082825364) (lf 3350935)) (node (node (lf 720662262378037388) (lf 15301640259) (lf 720662262378037388) (lf 720662262378037388)) (lf 69823350956063) (lf 1008928926708973774) (lf 3522881))) (node (node (node (lf 11208302727) (lf 86871082516496) (lf 11208302727) (lf 11208302727)) (lf 96218610196615) (lf 1646665) (lf 62129722662957)) (node (node (lf 1812111379) (lf 116558836432926) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 16040845519) (lf 1024121)) (node (node (lf 100615985488007) (lf 109963242962996) (lf 100615985488007) (lf 100615985488007)) (lf 1531963) (lf 9076798001593970114710) (lf 3424537)) (node (node (lf 8191210140077751713934) (lf 117661166649416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1441187619047702576) (lf 1153045214564843680) (lf 3260747))) (node (node (node (lf 110510650499207) (lf 86871619387416) (lf 110510650499207) (lf 110510650499207)) (lf 15637749897) (lf 8560226109437932765320) (lf 69826572574799)) (node (node (lf 29139004497941) (lf 12886237248) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833321) (lf 123709085573321) (lf 16846119099)) (node (node (lf 10268893333) (lf 116560447045686) (lf 10268893333) (lf 10268893333)) (lf 33539064504349) (lf 68725987057741) (lf 3326247)) (node (node (lf 35736342700049) (lf 131955623329876) (lf 35736342700049) (lf 35736342700049)) (lf 581699) (lf 57731273252903) (lf 3211615)))) (node (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (node (lf 123708011454617) (lf 15033417824) (lf 123708011454617) (lf 123708011454617)) (lf 7822338331541218279556) (lf 66527500755017)) (node (node (lf 95118293049477) (lf 10201579544) (lf 95118293049477) (lf 95118293049477)) (lf 12685025453) (lf 6241787981) (lf 13577312605488510992464)) (node (node (lf 117110136348821) (lf 16107462768) (lf 117110136348821) (lf 117110136348821)) (lf 12685058197) (lf 14295916691) (lf 141303419248833)) (node (node (lf 33537050976269) (lf 15772155968) (lf 33537050976269) (lf 33537050976269)) (lf 103915996946589) (lf 69825364451415) (lf 3473719))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 125905424130181) (lf 983147) (lf 125905424130181) (lf 125905424130181)) (lf 113812943986823) (lf 132506789159081)) (node (node (lf 927828394321764486) (lf 131951865233436) (lf 927828394321764486) (lf 927828394321764486)) (lf 7449600047) (lf 6375989319) (lf 9445818463007429755056)) (node (node (lf 47832446984199) (lf 15302197348) (lf 47832446984199) (lf 47832446984199)) (lf 12953510057) (lf 188022797295686) (lf 3383707)) (node (node (lf 1302559) (lf 876611) (lf 1302559) (lf 1302559)) (lf 69823216672799) (lf 53332690051153) (lf 3293509))) (node (node (node (lf 11208417415) (lf 100065222246416) (lf 11208417415) (lf 11208417415)) (lf 127004935774343) (lf 57729259986953) (lf 132507057823949)) (node (node (lf 10403094675) (lf 15771877406) (lf 10403094675) (lf 10403094675)) (lf 62126769446957) (lf 53331750412361) (lf 1024101)) (node (node (lf 6715326495144419672198) (lf 125356405981236) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12819341499) (lf 14967070931) (lf 3293467)) (node (node (lf 53328528793629) (lf 13422649416) (lf 53328528793629) (lf 53328528793629)) (lf 12953575613) (lf 1876069) (lf 3359055))) (node (node (node (lf 84122371432581) (lf 98966247473176) (lf 84122371432581) (lf 84122371432581)) (lf 1433773) (lf 647245) (lf 69826438094895)) (node (node (lf 46732801155093) (lf 1597603) (lf 46732801155093) (lf 46732801155093)) (lf 106114751733905) (lf 123709085573265) (lf 1711436585126035516)) (node (node (lf 720660063086346376) (lf 126456051843126) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723839311917) (lf 68725718491165) (lf 3260715)) (node (node (lf 88521357631641) (lf 123159664394326) (lf 88521357631641) (lf 88521357631641)) (lf 1859779) (lf 1612345848116068390) (lf 3440993))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 155653) (lf 155653)) (node (lf 106113677910169) (lf 131955757547606) (lf 106113677910169) (lf 106113677910169)) (lf 55530236715013) (lf 9076870068535266394278)) (node (node (lf 110512261111941) (lf 109961363914776) (lf 110512261111941) (lf 110512261111941)) (lf 1532079) (lf 1679555) (lf 131407143362735)) (node (node (lf 117108257235091) (lf 14362001443) (lf 117108257235091) (lf 117108257235091)) (lf 12550840499) (lf 132506252353741) (lf 140754468946108)) (node (node (lf 120407194837147) (lf 138550679928886) (lf 120407194837147) (lf 120407194837147)) (lf 106115557187741) (lf 105181121531399715324264476) (lf 3211569))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 1351843) (lf 15301804132) (lf 1351843) (lf 1351843)) (lf 47834058006599) (lf 13282196226605860044900)) (node (node (lf 1171471) (lf 100066027552796) (lf 1171471) (lf 1171471)) (lf 15906349229) (lf 14027432133) (lf 141303419363565)) (node (node (lf 17044108140563) (lf 1032227) (lf 17044108140563) (lf 17044108140563)) (lf 1396149973036613654) (lf 1744981) (lf 3187075)) (node (node (lf 88521223397525) (lf 13422362691) (lf 88521223397525) (lf 88521223397525)) (lf 1564735) (lf 123710025195735) (lf 3277117))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 1925246) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 118211393151111) (lf 909419)) (node (node (lf 7674566190327676371080) (lf 10940039198) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819226791) (lf 14027448519) (lf 2056419)) (node (node (lf 87421443301511) (lf 1376376) (lf 87421443301511) (lf 87421443301511)) (lf 12148088985) (lf 122609976533143) (lf 3522833)) (node (node (lf 122606352326807) (lf 983107) (lf 122606352326807) (lf 122606352326807)) (lf 105015911309471) (lf 1585320401323032608) (lf 3424585))) (node (node (node (lf 40133852209159) (lf 116557896908816) (lf 40133852209159) (lf 40133852209159)) (lf 8486285992611741450374) (lf 12101532526851584983048) (lf 139104127590573)) (node (node (lf 7748434236364146507923) (lf 1376291) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524493969) (lf 62128917192781) (lf 696373)) (node (node (lf 13745439023113) (lf 12080578612) (lf 13745439023113) (lf 13745439023113)) (lf 12550824091) (lf 1126021967331868826) (lf 3490077)) (node (node (lf 53330676293663) (lf 13422805064) (lf 53330676293663) (lf 53330676293663)) (lf 106115557105825) (lf 1062977070778040484) (lf 3473751)))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (node (lf 123708011454623) (lf 125359358771296) (lf 123708011454623) (lf 123708011454623)) (lf 125908377215173) (lf 9076870067985174806694)) (node (node (lf 110512261243017) (lf 125354526933016) (lf 110512261243017) (lf 110512261243017)) (lf 1053944579064430754) (lf 1794255) (lf 1076488969238724782)) (node (node (lf 86321931657349) (lf 15301640227) (lf 86321931657349) (lf 86321931657349)) (lf 12550824083) (lf 123709085524113) (lf 210015244632158)) (node (node (lf 120409073901723) (lf 109964048269376) (lf 120409073901723) (lf 120409073901723)) (lf 139100906021021) (lf 53332690034719) (lf 3391797))) (node (node (node (lf 4630683653) (lf 3375481) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 15772467302) (lf 1351717) (lf 1351717)) (lf 56629748359175) (lf 128108608659625)) (node (node (lf 96216999387271) (lf 109961632350236) (lf 96216999387271) (lf 96216999387271)) (lf 3288719399) (lf 13758931085) (lf 132507057660081)) (node (node (lf 30238650343447) (lf 12886278208) (lf 30238650343447) (lf 30238650343447)) (lf 1396149973036613654) (lf 14295908548) (lf 3260675)) (node (node (lf 103914654638229) (lf 14362001475) (lf 103914654638229) (lf 103914654638229)) (lf 35738356211743) (lf 123710025097375) (lf 3440961))) (node (node (node (lf 4765048839) (lf 3539327) (lf 4765048839) (lf 4765048839)) (node (lf 10846928735012479320070) (lf 16912449656) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 7896134315035445444742) (lf 2056427)) (node (node (lf 7674638256168252833928) (lf 105563719991326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 14966972615) (lf 1859763)) (node (node (lf 100615985488019) (lf 105565196386356) (lf 100615985488019) (lf 100615985488019)) (lf 100067639099544) (lf 1108007568553951382) (lf 3277079)) (node (node (lf 8191210140627843104918) (lf 1032259) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1581121) (lf 140752589668560) (lf 3162443))) (node (node (node (lf 9740205138888510980100) (lf 9664659472) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879653541) (lf 128107132035271) (lf 1957999)) (node (node (lf 46730922074131) (lf 12214255651) (lf 46730922074131) (lf 46730922074131)) (lf 132503030849681) (lf 62127843385361) (lf 25233924200)) (node (node (lf 1261021641035644936) (lf 12214362166) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738222026805) (lf 53332555767885) (lf 3211559)) (node (node (lf 35736342732817) (lf 126458065109076) (lf 35736342732817) (lf 35736342732817)) (lf 9445602264933595480224) (lf 1892455) (lf 3277149)))) (node (node (node (node (lf 1335431) (lf 3211631) (lf 1335431) (lf 1335431)) (node (lf 123705863938193) (lf 131956428636256) (lf 123705863938193) (lf 123705863938193)) (lf 117111747289221) (lf 57731273498697)) (node (node (lf 112709673787525) (lf 131951596797976) (lf 112709673787525) (lf 112709673787525)) (lf 7315267629) (lf 1053962173398220994) (lf 62129856913457)) (node (node (lf 117110136316053) (lf 1335403) (lf 117110136316053) (lf 117110136316053)) (lf 103915996995749) (lf 8855378520966094717072) (lf 141304224686305)) (node (node (lf 981886983952621714) (lf 125357211287616) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557073053) (lf 69825498701903) (lf 3359031))) (node (node (node (lf 13221568645) (lf 3506553) (lf 13221568645) (lf 13221568645)) (node (lf 125905692598437) (lf 15436071014) (lf 125905692598437) (lf 125905692598437)) (lf 98531217821735768159698950) (lf 132506789388489)) (node (node (lf 96217938911367) (lf 125354795368476) (lf 96217938911367) (lf 96217938911367)) (lf 3154436111) (lf 5436465223) (lf 8892402629997261095088)) (node (node (lf 47832447000599) (lf 14228455508) (lf 47832447000599) (lf 47832447000599)) (lf 12953510069) (lf 14295793812) (lf 3449251)) (node (node (lf 846764701413228692) (lf 15302418532) (lf 846764701413228692) (lf 846764701413228692)) (lf 69823216705591) (lf 1008928926708908190) (lf 3547567))) (node (node (node (lf 13355786375) (lf 10939924496) (lf 13355786375) (lf 13355786375)) (lf 127005338443943) (lf 40136939708425) (lf 68727060930637)) (node (node (lf 1812127763) (lf 117658348077086) (lf 1812127763) (lf 1812127763)) (lf 35737416622097) (lf 14966972559) (lf 991333)) (node (node (lf 118208171532423) (lf 116560312827956) (lf 118208171532423) (lf 118208171532423)) (lf 4228358203) (lf 1794139) (lf 3473689)) (node (node (lf 1318945) (lf 123158724870216) (lf 1318945) (lf 1318945)) (lf 1441187619047702560) (lf 1153045214564843680) (lf 3293515))) (node (node (node (lf 92919001325703) (lf 10200834072) (lf 92919001325703) (lf 92919001325703)) (lf 8560081976655523119240) (lf 1044945627757707400) (lf 69826572574767)) (node (node (lf 46731190542357) (lf 548899) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766673) (lf 132505178595529) (lf 2072701)) (node (node (lf 88520954912905) (lf 117659958689846) (lf 88520954912905) (lf 88520954912905)) (lf 35738221977645) (lf 53332555702301) (lf 3162411)) (node (node (lf 53328528744465) (lf 14228062292) (lf 53328528744465) (lf 53328528744465)) (lf 1614019) (lf 61029808136231) (lf 3318163)))) (node (node (node (node (lf 873787397950718084) (lf 3342703) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123708011454609) (lf 126459138850916) (lf 123708011454609) (lf 123708011454609)) (lf 8412634141899923931268) (lf 66528037642341)) (node (node (lf 112710479093893) (lf 86871887822876) (lf 112710479093893) (lf 112710479093893)) (lf 15906250925) (lf 6241755205) (lf 13577312605488510992432)) (node (node (lf 117110136283269) (lf 983075) (lf 117110136283269) (lf 117110136283269)) (lf 12148056213) (lf 14698602707) (lf 141304157569216)) (node (node (lf 51131384569877) (lf 131954281152576) (lf 51131384569877) (lf 51131384569877)) (lf 139100905971885) (lf 69825364418639) (lf 3506487))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 1925240) (lf 125906229502117) (lf 125906229502117)) (lf 127008023060679) (lf 1049465172316979368)) (node (node (lf 1187857) (lf 10469965852) (lf 1187857) (lf 1187857)) (lf 91277957943850287122137102) (lf 7449731143) (lf 2056439)) (node (node (lf 84023517438318590189256710) (lf 15436415078) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953510041) (lf 188022797295638) (lf 3178761)) (node (node (lf 86441664234464075638292494) (lf 1925187) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 69823216607263) (lf 53332689952801) (lf 3227975))) (node (node (node (lf 13355901063) (lf 105562780467216) (lf 13355901063) (lf 13355901063)) (lf 100617059360903) (lf 57729259970569) (lf 132507057823917)) (node (node (lf 12013707411) (lf 131951999451166) (lf 12013707411) (lf 12013707411)) (lf 62126769446929) (lf 62127843434569) (lf 1024085)) (node (node (lf 7896026202252887867526) (lf 126455917625396) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12685107355) (lf 16846151899) (lf 3326235)) (node (node (lf 18144022437905) (lf 15772221512) (lf 18144022437905) (lf 18144022437905)) (lf 106115691421857) (lf 130307497681093) (lf 3178833))) (node (node (node (lf 92918464454789) (lf 100065759117336) (lf 92918464454789) (lf 92918464454789)) (lf 1417379) (lf 745549) (lf 110620845065368920025317422)) (node (node (lf 29139004465157) (lf 13422362659) (lf 29139004465157) (lf 29139004465157)) (lf 132504104607913) (lf 132505178595473) (lf 139105067180221)) (node (node (lf 1269787) (lf 12214689846) (lf 1269787) (lf 1269787)) (lf 68723839311901) (lf 105180088500219139439820828) (lf 3309867)) (node (node (lf 88521357631633) (lf 125358687682646) (lf 88521357631633) (lf 88521357631633)) (lf 1613893) (lf 13208364209916567142438) (lf 3473761))))) (node (node (node (node (node (lf 155655) (lf 3424615) (lf 155655) (lf 155655)) (node (lf 123705863954585) (lf 14362280022) (lf 123705863954585) (lf 123705863954585)) (lf 97926681115943859833552900) (lf 8781695141208057757862)) (node (node (lf 92919001391241) (lf 116558433779736) (lf 92919001391241) (lf 92919001391241)) (lf 1925295) (lf 1794253) (lf 1080995317913796814)) (node (node (lf 99516339626131) (lf 14362632278) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 123709085556881) (lf 139105000063164)) (node (node (lf 120407060603027) (lf 12214845494) (lf 120407060603027) (lf 120407060603027)) (lf 139101174472891) (lf 1826911) (lf 3244337))) (node (node (node (lf 4630585349) (lf 3506545) (lf 4630585349) (lf 4630585349)) (node (lf 1368227) (lf 138553766936676) (lf 1368227) (lf 1368227)) (lf 56630151028807) (lf 13282196222757368004680)) (node (node (lf 9961593105863934074886) (lf 105563585773596) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 15906218125) (lf 15906513101) (lf 132507192107217)) (node (node (lf 30238247673875) (lf 1335422) (lf 30238247673875) (lf 30238247673875)) (lf 170428463505446) (lf 51132995510293) (lf 3195139)) (node (node (lf 103914654638235) (lf 13423370312) (lf 103914654638235) (lf 103914654638235)) (lf 35738356244535) (lf 123710025195679) (lf 3350935))) (node (node (node (lf 4764803079) (lf 3441023) (lf 4764803079) (lf 4764803079)) (node (lf 1368103) (lf 16107110512) (lf 1368103) (lf 1368103)) (lf 127007486173319) (lf 1941739)) (node (node (lf 7674638247921714299016) (lf 11275583518) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11745419407) (lf 14966989007) (lf 2056403)) (node (node (lf 118208171548823) (lf 16912810108) (lf 118208171548823) (lf 118208171548823)) (lf 12953395353) (lf 135804653068439) (lf 3490067)) (node (node (lf 122606218076311) (lf 1597560) (lf 122606218076311) (lf 122606218076311)) (lf 105015642808479) (lf 141302345490641) (lf 3457353))) (node (node (node (lf 13745036271621) (lf 125353990062096) (lf 13745036271621) (lf 13745036271621)) (lf 8486322021408760414342) (lf 12101532530700077023240) (lf 139104127393965)) (node (node (lf 1220629) (lf 1376419) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 53331750395921) (lf 16577781975)) (node (node (lf 18143619768329) (lf 138550545711156) (lf 18143619768329) (lf 18143619768329)) (lf 16845856923) (lf 53332555817045) (lf 3522845)) (node (node (lf 18143888220177) (lf 117661971955796) (lf 18143888220177) (lf 18143888220177)) (lf 12953460897) (lf 1044961022799544484) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 1335429) (lf 1335429)) (node (lf 88521223381137) (lf 126458870415456) (lf 88521223381137) (lf 88521223381137)) (lf 117111478853765) (lf 1908841)) (node (node (lf 7379454317793297612932) (lf 126454038577176) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1417261) (lf 1925327) (lf 1974385)) (node (node (lf 99516339658901) (lf 15302156388) (lf 99516339658901) (lf 99516339658901)) (lf 6863008549520194945170) (lf 132505178546321) (lf 210015244632126)) (node (node (lf 837756402579759250) (lf 116561118134336) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557138605) (lf 53332690001999) (lf 3424565))) (node (node (node (lf 4630814725) (lf 3424633) (lf 4630814725) (lf 4630814725)) (node (lf 55528894341157) (lf 131956831289446) (lf 55528894341157) (lf 55528894341157)) (lf 56630687948871) (lf 132506789404873)) (node (node (lf 113809185431687) (lf 116558702215196) (lf 113809185431687) (lf 113809185431687)) (lf 4228259887) (lf 15906480269) (lf 141303419314385)) (node (node (lf 47830836387863) (lf 1376323) (lf 47830836387863) (lf 47830836387863)) (lf 12819292327) (lf 14295908500) (lf 3293443)) (node (node (lf 103914386137229) (lf 14362894422) (lf 103914386137229) (lf 103914386137229)) (lf 69823350956087) (lf 122610245099679) (lf 3473729))) (node (node (node (lf 9597689991) (lf 83572547584016) (lf 9597689991) (lf 9597689991)) (node (lf 10847144907794593103878) (lf 1032312) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 8486430125394151096454) (lf 1941613)) (node (node (lf 1204243) (lf 10603749406) (lf 1204243) (lf 1204243)) (lf 16040452239) (lf 16040714439) (lf 1728691)) (node (node (lf 118208171532435) (lf 12080144436) (lf 118208171532435) (lf 118208171532435)) (lf 105565331456152) (lf 1108003719927611542) (lf 3375385)) (node (node (lf 8191210140627843104910) (lf 1597566) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738221944865) (lf 123709957996704) (lf 3195211))) (node (node (node (lf 84122371432583) (lf 9664708624) (lf 84122371432583) (lf 84122371432583)) (lf 11342749833) (lf 1044949476249747652) (lf 69826572574823)) (node (node (lf 29139004465171) (lf 12215148598) (lf 29139004465171) (lf 29139004465171)) (lf 106114751766697) (lf 62128917192721) (lf 16980599003)) (node (node (lf 1261025489527685128) (lf 13087719478) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 35738222026781) (lf 68725987057749) (lf 3227943)) (node (node (lf 53328528777233) (lf 14227955796) (lf 53328528777233) (lf 53328528777233)) (lf 1597507) (lf 61029942616135) (lf 3293533)))) (node (node (node (node (lf 1597575) (lf 3244399) (lf 1597575) (lf 1597575)) (node (lf 123708011454621) (lf 15033368672) (lf 123708011454621) (lf 123708011454621)) (lf 125907840311429) (lf 66528037642343)) (node (node (lf 95118293082253) (lf 10201530392) (lf 95118293082253) (lf 95118293082253)) (lf 7315365933) (lf 1679437) (lf 62129856716849)) (node (node (lf 99516339626117) (lf 1925283) (lf 99516339626117) (lf 99516339626117)) (lf 103915996995733) (lf 14430150867) (lf 141304224686273)) (node (node (lf 1286173) (lf 126456722931776) (lf 1286173) (lf 1286173)) (lf 139101174472877) (lf 53332689936415) (lf 3408183))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (node (lf 99517145063557) (lf 16107044971) (lf 99517145063557) (lf 99517145063557)) (lf 118211393167559) (lf 132506789388457)) (node (node (lf 113810124955783) (lf 126454307012636) (lf 113810124955783) (lf 113810124955783)) (lf 7449468967) (lf 6376005711) (lf 9445818464107209818288)) (node (node (lf 47832446984211) (lf 14362673238) (lf 47832446984211) (lf 47832446984211)) (lf 12282405033) (lf 1761367) (lf 3514795)) (node (node (lf 846764701413228684) (lf 15435874371) (lf 846764701413228684) (lf 846764701413228684)) (lf 69823216705567) (lf 1004422578034032798) (lf 3178821))) (node (node (node (lf 10134610055) (lf 11275468816) (lf 10134610055) (lf 10134610055)) (lf 100616656707719) (lf 57729796874311) (lf 110016824868412175078228012)) (node (node (lf 1234000593027235859) (lf 125354929586206) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 62126769446959) (lf 8781650092566125265038) (lf 991317)) (node (node (lf 118209782210711) (lf 117659824472116) (lf 118209782210711) (lf 118209782210711)) (lf 4228341787) (lf 6376104027) (lf 3490073)) (node (node (lf 18144022470681) (lf 125357748158536) (lf 18144022470681) (lf 18144022470681)) (lf 1441187619047604256) (lf 140752589553824) (lf 3342667))) (node (node (node (lf 110511187370119) (lf 10939990040) (lf 110511187370119) (lf 110511187370119)) (lf 385069) (lf 1044949476249747592) (lf 69826438291535)) (node (node (lf 29138736029701) (lf 1597475) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607917) (lf 114912858284177) (lf 8389369917)) (node (node (lf 10805780629) (lf 123157516910646) (lf 10805780629) (lf 10805780629)) (lf 35738221977629) (lf 68725987057693) (lf 3195179)) (node (node (lf 53330676293657) (lf 138552693194836) (lf 53330676293657) (lf 53330676293657)) (lf 1630403) (lf 1612349146718330950) (lf 3375457)))) (node (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (node (lf 7084274890716363292816) (lf 15301697636) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8412670170696942895236) (lf 62129454227529)) (node (node (lf 112711552966797) (lf 10940022812) (lf 112711552966797) (lf 112711552966797)) (lf 12684992677) (lf 7315497029) (lf 13577312605488510795824)) (node (node (lf 6641530511650192507012) (lf 1335416) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103915996881045) (lf 14430134419) (lf 141304157438144)) (node (node (lf 85835946946058649289785356) (lf 12885884992) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 139100905971869) (lf 69825364418591) (lf 3522871))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 16912449643) (lf 125906229436549) (lf 125906229436549)) (lf 118210990497927) (lf 1080992019110232232)) (node (node (lf 44533509398537) (lf 138548935098396) (lf 44533509398537) (lf 44533509398537)) (lf 11879702695) (lf 5302181903) (lf 2023651)) (node (node (lf 84023517546408279781031942) (lf 1376363) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12282306713) (lf 188022327394326) (lf 3211529)) (node (node (lf 86441664369572614550798358) (lf 1925315) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115691405471) (lf 1585320401457348688) (lf 3293511))) (node (node (node (lf 13356032135) (lf 9664225296) (lf 13356032135) (lf 13356032135)) (lf 127005875364007) (lf 57729796874249) (lf 139104396091597)) (node (node (lf 10403111059) (lf 10604183582) (lf 10403111059) (lf 10403111059)) (lf 11215908654132681342992) (lf 62128917192783) (lf 1024053)) (node (node (lf 7896026205551422750854) (lf 12080472116) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16845873339) (lf 14967070875) (lf 3375389)) (node (node (lf 35736342749209) (lf 131954818023496) (lf 35736342749209) (lf 35736342749209)) (lf 12953575585) (lf 130307766132933) (lf 3391829))) (node (node (node (lf 110510650499205) (lf 105563317338136) (lf 110510650499205) (lf 110510650499205)) (lf 1532077) (lf 745551) (lf 132507192058063)) (node (node (lf 83418980732527781374738436) (lf 13423108168) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030800529) (lf 123709085556937) (lf 141304224653501)) (node (node (lf 10404369013426501148690) (lf 15772074038) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 33538661785629) (lf 105181121531399715726983196) (lf 3326251)) (node (node (lf 106113677910173) (lf 126458199326806) (lf 106113677910173) (lf 106113677910173)) (lf 55530505183301) (lf 131407277777095) (lf 3490145))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 106113677910161) (lf 138552827412566) (lf 106113677910161) (lf 106113677910161)) (lf 117111747322053) (lf 9076843046387410583718)) (node (node (lf 110511187435657) (lf 117657945423896) (lf 110511187435657) (lf 110511187435657)) (lf 1532067) (lf 1925325) (lf 1080995317913796782)) (node (node (lf 117108525670547) (lf 15033172003) (lf 117108525670547) (lf 117108525670547)) (lf 12550856883) (lf 132505178579089) (lf 140754468831420)) (node (node (lf 102815008776339) (lf 12885450816) (lf 102815008776339) (lf 102815008776339)) (lf 103916399665309) (lf 53332690034775) (lf 3326257))) (node (node (node (lf 1409392645) (lf 3539313) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 15301853284) (lf 1466531) (lf 1466531)) (lf 56630687899719) (lf 132506789404901)) (node (node (lf 9961593105864873598982) (lf 10469531676) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 8707709976289488437388) (lf 14027432077) (lf 141303419363561)) (node (node (lf 47830433718291) (lf 12080971828) (lf 47830433718291) (lf 47830433718291)) (lf 170428463505430) (lf 1531274456545656852) (lf 3227907)) (node (node (lf 103914386186389) (lf 14227767363) (lf 103914386186389) (lf 103914386186389)) (lf 69823350956091) (lf 123710025162959) (lf 3375425))) (node (node (node (lf 2617434119) (lf 3473791) (lf 2617434119) (lf 2617434119)) (node (lf 56628540203047) (lf 138554572243056) (lf 56628540203047) (lf 56628540203047)) (lf 127008023044231) (lf 1958123)) (node (node (lf 7674638256168252850316) (lf 98966650126366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040452263) (lf 16040730831) (lf 2056371)) (node (node (lf 118207768879239) (lf 1376382) (lf 118207768879239) (lf 118207768879239)) (lf 105565331554472) (lf 1108007568553951430) (lf 3178773)) (node (node (lf 7010483411371519295630) (lf 16912449603) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 864796144299327662) (lf 123710025113761) (lf 3490121))) (node (node (node (lf 40133852209157) (lf 126453501706256) (lf 40133852209157) (lf 40133852209157)) (lf 11342766245) (lf 12101532530700077006856) (lf 8855504637150434525356)) (node (node (lf 15944596496403) (lf 12080021539) (lf 15944596496403) (lf 15944596496403)) (lf 106114751783057) (lf 62128917192777) (lf 16577781943)) (node (node (lf 18143619751945) (lf 12080627764) (lf 18143619751945) (lf 18143619751945)) (lf 9224227824150620029082) (lf 68725987057755) (lf 3490079)) (node (node (lf 35736342732825) (lf 123159530176596) (lf 35736342732825) (lf 35736342732825)) (lf 17248559281) (lf 1062975421309026468) (lf 3539287)))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 1597573) (lf 1597573)) (node (lf 123705863938201) (lf 15033262176) (lf 123705863938201) (lf 123705863938201)) (lf 125907571875973) (lf 62129454243941)) (node (node (lf 9887797121270329483268) (lf 10201423896) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288703013) (lf 1794243) (lf 62129856946257)) (node (node (lf 117108525703317) (lf 15435874339) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 132506252353681) (lf 210015244501054)) (node (node (lf 981871590655615122) (lf 117660629778496) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557138589) (lf 69825498701911) (lf 3506485))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 99517413531813) (lf 15436021862) (lf 99517413531813) (lf 99517413531813)) (lf 98530627489893313900199942) (lf 132506789404841)) (node (node (lf 96217938927759) (lf 117658213859356) (lf 96217938927759) (lf 96217938927759)) (lf 7449485359) (lf 1062963875027648652) (lf 9445818464107210014928)) (node (node (lf 30238247673863) (lf 1597608) (lf 30238247673863) (lf 30238247673863)) (lf 12282290327) (lf 117112082825364) (lf 3326211)) (node (node (lf 6936696433977169445004) (lf 15033172035) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823350956079) (lf 122609976598687) (lf 3506497))) (node (node (node (lf 10134560903) (lf 85771570872336) (lf 10134560903) (lf 10134560903)) (node (lf 100617059377319) (lf 16912466044) (lf 100617059377319) (lf 100617059377319)) (lf 8486466157489704943750) (lf 62129722662989)) (node (node (lf 1543675923) (lf 109961766567966) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715618958) (lf 13893165199) (lf 1126035161941164210)) (node (node (lf 118209782145171) (lf 13087703092) (lf 118209782145171) (lf 118209782145171)) (lf 105565197238424) (lf 1108007568553853078) (lf 3408153)) (node (node (lf 8191210140627843072142) (lf 116561655005256) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 11806208975238779502624) (lf 140752589668512) (lf 3244363))) (node (node (node (lf 92918464454791) (lf 85772107743256) (lf 92918464454791) (lf 92918464454791)) (lf 15637815465) (lf 936859236700815496) (lf 62129856897071)) (node (node (lf 15944596496389) (lf 12885426211) (lf 15944596496389) (lf 15944596496389)) (lf 97318390276241) (lf 101553901283135817486237712) (lf 16980598971)) (node (node (lf 1261025489527668744) (lf 109963377180726) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 68723839311931) (lf 53332555767837) (lf 3309863)) (node (node (lf 53330676293661) (lf 15772319828) (lf 53330676293661) (lf 53330676293661)) (lf 565315) (lf 61029942616103) (lf 3342685)))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 123705863905425) (lf 138553498501216) (lf 123705863905425) (lf 123705863905425)) (lf 125908377182341) (lf 62129454243913)) (node (node (lf 112710479126669) (lf 138548666662936) (lf 112710479126669) (lf 112710479126669)) (lf 11879686309) (lf 5436448837) (lf 62129454063665)) (node (node (lf 117108525670533) (lf 16107044899) (lf 117108525670533) (lf 117108525670533)) (lf 12685058213) (lf 14698586323) (lf 141304224555201)) (node (node (lf 51129505521685) (lf 12885778496) (lf 51129505521685) (lf 51129505521685)) (lf 139101174472861) (lf 69825498701855) (lf 3424567))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 125906229469349) (lf 16108052592) (lf 125906229469349) (lf 125906229469349)) (lf 127007486189767) (lf 128108474212521)) (node (node (lf 113811198828687) (lf 15771861020) (lf 113811198828687) (lf 113811198828687)) (lf 4228243471) (lf 7449747535) (lf 9445818464106941382832)) (node (node (lf 47832447049751) (lf 15033761888) (lf 47832447049751) (lf 47832447049751)) (lf 12282405017) (lf 52232641372183) (lf 3547567)) (node (node (lf 846764701413179532) (lf 15436636262) (lf 846764701413179532) (lf 846764701413179532)) (lf 69823216672815) (lf 1843297) (lf 3227973))) (node (node (node (lf 13355835527) (lf 98965710602256) (lf 13355835527) (lf 13355835527)) (lf 127005875314855) (lf 44535120453641) (lf 139104396091621)) (node (node (lf 10134659219) (lf 126454441230366) (lf 10134659219) (lf 10134659219)) (lf 35737416605713) (lf 1712209) (lf 991285)) (node (node (lf 118209782145159) (lf 123157382692916) (lf 118209782145159) (lf 118209782145159)) (lf 1414164371881811994) (lf 6241869851) (lf 3522841)) (node (node (lf 35736342749213) (lf 126457259802696) (lf 35736342749213) (lf 35736342749213)) (lf 1441187618913386528) (lf 15504023779) (lf 3490125))) (node (node (node (lf 110512261111943) (lf 11275534360) (lf 110512261111943) (lf 110512261111943)) (lf 10994736881380318609442) (lf 1044949476249731208) (lf 69826438291503)) (node (node (lf 46730922074117) (lf 1335363) (lf 46730922074117) (lf 46730922074117)) (lf 132503030833297) (lf 132506252353743) (lf 68726792364093)) (node (node (lf 10268876937) (lf 125356540198966) (lf 10268876937) (lf 10268876937)) (lf 35738221912093) (lf 51132995575837) (lf 3244331)) (node (node (lf 53330676293649) (lf 14228111444) (lf 53330676293649) (lf 53330676293649)) (lf 1728707) (lf 1612349146718330918) (lf 3408225)))) (node (node (node (node (lf 872488965) (lf 3441009) (lf 872488965) (lf 872488965)) (node (lf 1335331) (lf 15772450916) (lf 1335331) (lf 1335331)) (lf 8412670172895966150788) (lf 66527500738633)) (node (node (lf 918828891648401540) (lf 11275567132) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906218149) (lf 7315628109) (lf 13577312605488242360368)) (node (node (lf 7822122132367603810436) (lf 16912449571) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 846776247694688404) (lf 14698569875) (lf 141303352131776)) (node (node (lf 85837127663781805736280084) (lf 138551351017536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100905906333) (lf 105784551419033653416149022) (lf 3440955))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 16913358972) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 127007083520135) (lf 1080992018976014504)) (node (node (lf 82209907356971112272592904) (lf 10470015004) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12819243183) (lf 7449862223) (lf 2023635)) (node (node (lf 87421443301523) (lf 1925288) (lf 87421443301523) (lf 87421443301523)) (lf 12953493673) (lf 1540282755446259734) (lf 3293453)) (node (node (lf 86441664369572614550765582) (lf 16107044931) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115691372703) (lf 1585320401457348640) (lf 3342663))) (node (node (node (lf 7305658333200028598407) (lf 13087408144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005338427527) (lf 12101532530700077023300) (lf 139104396091565)) (node (node (lf 14161207443) (lf 138549069316126) (lf 14161207443) (lf 14161207443)) (lf 11216124826914795126800) (lf 53331750395977) (lf 827477)) (node (node (lf 1253401) (lf 15772057652) (lf 1253401) (lf 1253401)) (lf 12819325083) (lf 14698569883) (lf 3391773)) (node (node (lf 53328528793625) (lf 13422755912) (lf 53328528793625) (lf 53328528793625)) (lf 12953559217) (lf 130307497435301) (lf 3359063))) (node (node (node (lf 92919001325701) (lf 10201096216) (lf 92919001325701) (lf 92919001325701)) (lf 1925293) (lf 12175328519692063703106) (lf 132507192058031)) (node (node (lf 83418980840616371454885892) (lf 14227767331) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132504104607889) (lf 132505178579145) (lf 140754468946156)) (node (node (lf 87421711769747) (lf 131953610063926) (lf 87421711769747) (lf 87421711769747)) (lf 95509714816837451367415836) (lf 105181121531399715726917660) (lf 3457327)) (node (node (lf 123705863954589) (lf 14362173526) (lf 123705863954589) (lf 123705863954589)) (lf 42336097181701) (lf 131407143297191) (lf 3514795))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x29460eb83ab07a5 0x25fa529c4270a71 0x1c1252ac9790c2a 0x20bc3fc4a5786d2) (w 0xee43874a598ea2 0x1ce43ef853e94b7 0x164452ec16d0e9a 0x2986255809e94bf)) (q (w 0x1f7a531c5910a7d 0x210c3c94a659086 0xc9c534c74d14cf 0x296a536c16914d7) (w 0x20fc41e4a6f8b2e 0x1b043658602907b 0x29ce099816894e3 0x31253ac66d0e19))) (q (q (w 0x29de24980a1015a 0x14b432b80390835 0x145c37686ff0a56 0x68c06c818c94f3) (w 0x29f6532874c94f7 0x2a060b68a7f8a76 0x21143874a8380d2 0x124a399c7e10e66)) (q (w 0x14b2542c5ab0b4a 0x2a2637f8a878d8a 0x2102545c137064d 0x4dc29e4a8d9086) (w 0x2a46399853a951f 0x153a549c1370b3a 0x10d42a4c5490d7e 0x1034297454f8b4e)))) (q (q (q (w 0x4b45314a958236 0x259432b895894c7 0x195c4f44a9792c2 0x1bfa54cc9f113ea) (w 0xd044954a9b8d76 0xf041454a9d8686 0x20fc3af4a9f877a 0x2a86089852c8ebf)) (q (w 0x285446e820b1339 0x2a9641f87a89547 0x250a553c8390f99 0x1fd2554c99d068a) (w 0x2ab64208aab9086 0xd0c4a14aaf8b82 0x1e36417878c9563 0x2ace38685ef0dd5))) (q (q (w 0x1a7a55ac7f50b81 0x1ff42e04ab78c2a 0x1f8a55cc7af0e6a 0x1f7255dc8071046) (w 0x18dc2f04abd907e 0x24ac19e8968957f 0xcec1a289289583 0x2aac3ef4ac19582)) (q (w 0x2b0e3ef85389557 0x10ec3034ac58e72 0x1ff63ff87fc958f 0x10ec2a64ac98f5e) (w 0x2b3639a88489597 0x21f2567caaf0e1d 0x2b4654e8877067e 0x258a569c4070a55))))) (q (q (q (q (w 0x287c1454ad59562 0x8be111822f046e 0x1c3a56bc43d0a91 0x210c3d34ad9875a) (w 0x2b763088a0a95b7 0xc9456fca670f4d 0x44c4564ae187aa 0xbb41454ae39142)) (q (w 0xadc159832485db 0x2b9620385328567 0x1752573c1f90391 0x19343824ae98a12) (w 0x24cc089892695d7 0x2bbe421881c95db 0x195c3834af19006 0x1d8e39a876295e7))) (q (q (w 0x2a744a58345124d 0x259c08989f6953b 0x258408989f095eb 0x1dec3f987d295ef) (w 0x14e257cc27708fe 0x10f400d4afb897a 0x2bfe1c8870295fb 0x1df2101c203039d)) (q (w 0x14b23bec2770e62 0xe743814b018a2a 0x2c16377828a9607 0x2b8c086810f12a5) (w 0x2b8e0fc88c4821b 0x2c1e493833d1291 0xd0c584c3371251 0x128c23a4b0b960e)))) (q (q (q (w 0x20fc3c54b0d88e6 0x24744e2801a8f17 0x271632e8706907f 0x2c3e449861b1115) (w 0x14c256dcadb1081 0x8dc205831f0d9a 0x255c10c894a9623 0x2bf61fa8afc9627)) (q (w 0x1eac416c82f1059 0x2c5e1078178962b 0x158a401c8431005 0x1dec13b4b198dda) (w 0x210657788408ef7 0x61628f81850ac5 0x2bbe32f82f10d71 0x14ea58dcadb14e9))) (q (q (w 0x1fd43efc7390fbe 0x2c7e2c785c1163b 0x2c86220843713a1 0x14ca591cadf07a5) (w 0x105c2974b25806e 0xc8e56f8322964f 0x2b820b8c1710a59 0xeb41924ae1875a)) (q (w 0xeb459183249653 0x2cae2ae85b09647 0x2cb60e781c70996 0x1b3a597c40b0bc9) (w 0x2a9c4094b318de2 0x14e2599c67b08fe 0x2cd63cd87350fca 0x21143f0c82f0fc1)))))) (q (q (q (q (q (w 0xf5259cc539166f 0x2cf60f18b3b8762 0x1fe459fc82f0f85 0x17045a1c4651683) (w 0x1e5e4178796968b 0x1c3c1928b47908a 0x2b0e2c78ac29693 0x2d2e1c4839b0515)) (q (w 0x158a5a6c58f0a71 0x19842f04b4f8306 0x2d4e33085e296a3 0x2d561c5839f0515) (w 0x2b3a5abcaad0e1d 0xf1a567c3b10b2e 0x2d660e781c906be 0x38a397c7310e5d))) (q (q (w 0xc1c3674731860a 0x2d763ff87e496b7 0xe8c3874b5f8f36 0x2d8e1d68b4896c3) (w 0x2d225b2c6ed0d9d 0xf4a5b3c5970772 0x2dae2df8b699592 0x170a5b6c1f50b7d)) (q (w 0x2aac2df4b6f89ce 0x1cd43cd832896e3 0x4b452f47358fca 0x1f1e3ff87c694bf) (w 0x17023abc7370ead 0x1c9c0034b7389da 0x6040e547278e52 0x2cc628d8b308e53)))) (q (q (q (w 0xa2a3cec7370f39 0x6040da4b7584a6 0x1cde39b879096ef 0x117a3c8cb410b85) (w 0x1ddc13b4b7989ce 0x1f3e3e7847e8eef 0xa2a1c0c3810515 0x20825bdc399070e)) (q (w 0x2df63fd88219046 0x249a5bfcb4108bd 0x208c3e24b818dc6 0x5bc5c1c7530f8b) (w 0x1ce43c98b28970b 0x2e2604881b6970f 0x21525c5c7ab07a9 0x29642e14b8d80d2))) (q (q (w 0x178a5c8c16f171f 0x4ac1954b938cc6 0x7d40f488a4972b 0x2e6655e874e972f) (w 0x1c863918721000d 0x14f2391c3b91729 0x29f429e4b958e6a 0x2e760998b9b94e6)) (q (w 0x1f963f28acd0e15 0x16fa566c56f0b7d 0x48429f4b9f83d2 0x297e0ef8a5e9743) (w 0x1d425d1c1830925 0x2e963d58751905e 0xcaa5d3c3d502d2 0x2dc45a64ba98756))))) (q (q (q (q (w 0x2a943ee4b718b1e 0x191432586fe8fbb 0x2eae09688c8954b 0xf5a5d6c06702dd) (w 0x163c5244baf8f4e 0x2ece072852c9763 0x17043fa87391585 0x2ed634a85c09587)) (q (w 0xca25dbc4170bc9 0x6ca39cc7390f26 0x254063479382fe 0x14fc55585c09773) (w 0x2e0e5c1816c9777 0x73a5dec2f7018d 0x1b744a24bbf877e 0x2f0e20b85329783))) (q (q (w 0x251a5e2c0e50a61 0x2f2649a8bc78b1e 0x2f2e28c83090d9d 0x2f36083817f01c5) (w 0x14425e7c5190612 0x83406080c9012e 0x2b2656485c297a3 0x144203cc0790185)) (q (w 0x2f4e06480c1094e 0x2a4a5eac0850191 0x60c0d94bd78772 0x2f6e06c81c897b3) (w 0x1b3a5eec5150a95 0x1fc21b1c36506c6 0x16843f8c47f154e 0xe061c683808b43)))) (q (q (q (w 0xf521c6c2fd17a9 0x133c5d143238646 0xfd454281cf0396 0x2a9e2d485cc950b) (w 0x2e8e2f284a90bc5 0x17325eac3fb0a65 0x14542974bdf8986 0x16741d8870e97c3)) (q (w 0x2f96275846497c7 0x1c2a5f3c0af0191 0x20bc4224be98cda 0x9e413e83c897d7) (w 0x2fbe2d3854697db 0x2fc628d85a30a8d 0x1ba40a7851d0a99 0x2fd60a7883e97e7))) (q (q (w 0xe061c88a3f0701 0xe0e1c183930515 0x2be21c9c4cd0d11 0x180a5fbc6750cee) (w 0x20bc40f4bf98bae 0x2ff62ce8a5a97f7 0x20125ffc4fd0ba9 0xc742f34beb97d6)) (q (w 0x201e41188069803 0x300e27b85a70ba5 0x1f0a602c5a30b9d 0x299441547c397f6) (w 0xd9a603c53b17f7 0x2cdc29d4c098302 0x30360c081b29817 0x1b44607c6d513e9))))))) (q (q (q (q (q (q (w 0x304e32b87009823 0x181a5fecc0b17f9 0x2cc0e74c1580a6 0x30662758466982f) (w 0x175260dc6e50c15 0x12b40504c1d894a 0x1cbe3978006983f 0x181a610c5a30a91)) (q (w 0x308e2eb86270dca 0x322612c0af039d 0x2b6c3884c278152 0x1a7c3e1846495b7) (w 0x11d23e1c4eb0cda 0x19b434d4c29887e 0x30b61ae86ce9857 0x2f8a3d8c7b30f61))) (q (q (w 0x1352605c59d1816 0x18b423a4c2f8162 0x20bc4024c318a12 0x196420485e0900b) (w 0xe541c2828a905f 0x30d62eb86009867 0x30c23b4c7b30ed1 0x1b0c2f34c37887e)) (q (w 0x298261dc6ff1873 0x8941324a61806a 0xc36113830c84cb 0x1a12345c6470d15) (w 0xfd422746858c8e 0x1a1e3238686889f 0x1132224c3f50891 0xfd4225444d87ea)))) (q (q (q (w 0x14861fb85208897 0x106220fc3f3083d 0xfcc20d441987e6 0x10761f9841c8837) (w 0x1a22131c22504c5 0x191433346898c8e 0x19a632286688ccf 0x8fa120c2230481)) (q (w 0x88c121423f8446 0xe4e32383928487 0x92a32ac6410ca9 0x884126424b8442) (w 0x10161f78404849b 0x10ca217c3f1085d 0xfc4218443387e2 0x19ee321867a8863))) (q (q (w 0x29e2542c1ff1509 0x166c57d4a79891e 0x2fde3218bf695f7 0x29da3e1c6170f85) (w 0x1cb40034a77802a 0x1c9639280068e5b 0x352003c72b000d 0x1dcc13b40d58e8a)) (q (w 0x1d163ba82768e57 0xaea13bc77904ed 0x1e7c1ab42bb8efe 0x1dce3e5847e86af) (w 0x11fa3bac7cd08fd 0x1f4c23f47798fa2 0x11fe3ea847e8eff 0x1302250c7d70941))))) (q (q (q (q (w 0xaea260c8430fb2 0x1ffc3aa42bb9046 0x1d9e3ff87668eab 0x128206ac7ff01a9) (w 0x1ecc3b244a18ffe 0x1d0e3d987428ecb 0x1dca395c8370e55 0x20e43924773906e)) (q (w 0x1d1641c87448e4b 0x1db23bac8390ee9 0x20a43db476d9052 0x1ece41487ba8f3f) (w 0x1a3dbc8291019 0x205c13b4007902e 0x1de640b877884ef 0x1d6239fc7f30e7d))) (q (q (w 0x1fcc3dc47598fe6 0x1eee3f987bc8f73 0x1cb23dec7f30fd9 0x1fcc3bf472d8fe6) (w 0x1d6e3d2875a8eff 0x1e1a3b8c7a50ee1 0x26f400d47878f4a 0x1226244801a8f4b)) (q (w 0x6a1fbc3f70035 0x23d400d43f387e6 0xfb61f6801a8f97 0x6a1fac3f50035) (w 0x120c00d43f987f2 0x123e247801a8907 0x6a3e6c92f0035 0x269400d47d19366)))) (q (q (q (w 0x1f564d4801a8fa7 0x6a3ebc9890035 0x273400d47d99392 0x1fce4e0801a8fdb) (w 0x6a3ffc9ad0035 0x26dc00d480d92da 0x208e440801a902f 0x6a414c94f0035)) (q (w 0x22a400d483790be 0x6600c84928037 0x124a41cc8f90925 0x54249400f801e) (w 0x124e48a8838802b 0x1f2a3d2c9150f49 0x23dc1f6421f843e 0xfe611483f887db))) (q (q (w 0x1f423e5c8e50f99 0x23f43e947cd921a 0x1f4e48087d48fa3 0x1f623eac8f10fad) (w 0x24943f647d79242 0x1fb648c87f28fb3 0x20323f9c9050ffd 0x244440b47ff91da)) (q (w 0x205e43a8822901b 0x20da411c8e91051 0x227400d482990a6 0x20de2428a788037) (w 0x29da41cc1e3159d 0x2b7c1e748438012 0x30da1e7c3ab1516 0x10341fb485380ea)))))) (q (q (q (q (q (w 0x217e29685330a32 0x3c00a8019107d 0xeac54548819476 0x23d637386069153) (w 0x1e7419348f984ae 0xe82497c84b122b 0x1bfc35c86ef05e2 0x253e31a86570e0e)) (q (w 0x25b633382a30e05 0x14b429984a90d8a 0x2c541e949899512 0x142431c8474934b) (w 0x1b5436989e89353 0x2544213895a935b 0x2584336895a9367 0x258430d8958936f))) (q (q (w 0x289c30d8a48937b 0x25dc30d897e9383 0x186c31089d49393 0x184430d8a2c939b) (w 0x25b64b686fe94ef 0x1b4453cc6d31449 0x30f627b85ca959f 0x1b4c61fc6d712b1)) (q (w 0x14ac254896c9883 0x254430f89589887 0xf3e1ba83ce988b 0x14c2623c2570c05) (w 0x19ac3864c4987f6 0x2dba625c6c30c16 0x139c2334c4d83ea 0x5bc5cc8526989f)))) (q (q (q (w 0x31462b780f31733 0x199a3c8c79108cd 0x16142a84c53853e 0x1c0c14d8b0498ab) (w 0xb9c1454b058e0e 0x4943934c5785e6 0x316e2c4870e98b3 0x317626e84e308fd)) (q (w 0x153262fc1050fa5 0x3bc0b74c618d8a 0x2bae57586a098c7 0x2d3a2c5c58b0b7d) (w 0x319637685ad0a36 0x1474071c14d01c5 0x319e082817f060a 0x4f609e80070e95))) (q (q (w 0x19563bf88110ca9 0x316c408caad0b7d 0xc9a2b2c5650b12 0x16242df4c69824a) (w 0x31b6377870298d7 0x9de1bf82770f45 0x31aa3a4c0070e91 0x12ac05047a38ad2)) (q (w 0xee42cb871098d7 0x42408d83ec98df 0x31ce08c852c98e3 0x31d62d785ad1101) (w 0x39c3964c778a96 0x31ee423870a98f3 0x28bc63ec66d0be9 0x1f5263fc4210876))))) (q (q (q (q (w 0x320600780150032 0x290c00780150fb1 0x24403e80ca9907 0x309e0388c26990b) (w 0x302643c64d0d31 0x170a644c0a9012a 0xed43874c8b89c6 0x323625f8698876b)) (q (w 0xc9a62cc12f18b1 0x54c56b4c8f8256 0x3246546870e95af 0x14c425580350835) (w 0x20fa649c119036e 0x20fa64acc85184e 0x2fd264bc14d02a6 0xabc3864bf582ae))) (q (q (w 0xabc3884c99855a 0x3940b74c9b855a 0xc7c180834c993b 0x32862218014993f) (w 0x1f6a651c72b0f01 0x151a277c4ef0ee6 0x2d2a3edc6e50876 0x32961128647058e)) (q (w 0xcaa3c3c78708fd 0x3fa653c2ad0556 0xaac2fb40ff8e92 0x12fc2fa4749855e) (w 0x1d5c41a4ca98972 0x32b639387849957 0x1f3a657cb4b063d 0x1c544bf4cb189b2)))) (q (q (q (w 0x1602659c98312d2 0x1c9c3f580eb01ce 0x261a65ac7cf0ef2 0x32de4e389bf0e2a) (w 0x1c0a65cc65f153d 0xe4465dc31f0d8e 0x32fe321870a997b 0x1baa660c3a70e1d)) (q (w 0x10ec3004cc39956 0x170425b870a998b 0xe9c1e94cc78b26 0x33e06780fe9993) (w 0x119a665c03b07e5 0x9741984ccd89d2 0x6400a87cc999f 0xfec5f04cd1801e))) (q (q (w 0x335628a8aca99a7 0x20ca66bc11b0fad 0x24841c04cd98f8e 0x98419843818722) (w 0x145408c853099b7 0x332e1118cca99bb 0x2c561eb8b150dd5 0x320266fc1550661)) (q (w 0x164c3874c819332 0x2c427d80c699c3 0x19f422084d499c7 0x33962d780b109f6) (w 0x19ea673c01907e9 0x32e435c4ce99036 0xdbc6644cb987d6 0x19fc12e86029993)))))))) (q (q (q (q (q (q (q (w 0x3c00a87f299d7 0x119a676ca010032 0x32525a0c5c11682 0xdec45d4c9583f6) (w 0x1ba45fa854a99df 0x10f40ab854c99e3 0x1ec41e94cf38dd2 0x2d0e5a185c299eb)) (q (w 0xfec3ab8c9d17c1 0x17045a08c9d9002 0x1d443d583d299ef 0x2e965d2816e99f3) (w 0xf5267dca8d0e21 0x1bbc3824adb95b6 0x325c63a854899fb 0x3406533832699ff))) (q (q (w 0x340e3a987c508cd 0x1c0a201c40308c5 0xff423f4d058dda 0x342624a88809a0f) (w 0x32e2685c6ed1101 0x1c5417f850d040e 0x1f6e28a87da9973 0x1522686c66b0e15)) (q (w 0x11d2687c1210842 0x2202688c62d0876 0x29ba689c4f309fe 0x27144404a6f968e) (w 0x345e084852c9a2b 0x1c3a68cc6ef0e01 0x16c0ac48119022 0x118a68dc54b0a8e)))) (q (q (q (w 0x546654d1d87f6 0x3486007841a9a3f 0x1dfa691c79d1015 0xcaa692c5930b12) (w 0x1f3a534c16d14d2 0x32ea693c5930b12 0x646414d29873a 0x33ec3fa4c839486)) (q (w 0x34ae425871099f7 0xbd617a82e90515 0x34b609084210aa1 0x34be0b78a590b81) (w 0x34c608c811b0035 0x339e21a843d19cd 0x28dc00c80150fd9 0x34d668087a69a67))) (q (q (w 0x2a5269bc10907e9 0x4246984d398a2a 0x89c5b284929a63 0x34025b2c3f907ea) (w 0x1d445c54d3b875a 0x11d4019846c9717 0x34fe20f846c9a7b 0xeb469d87a707a9)) (q (w 0x350e084852e9a83 0xfda6a2cb1b07a9 0x2ab43854d478a3a 0x2bc0634aad8b7e) (w 0x352e05480c09a93 0x1a226a6c12b11a5 0x1a46664d4f898e 0x117c25c85c0999b))))) (q (q (q (q (w 0x24e419a89769aa3 0x354626c8d509aa7 0xc7a6aac06302d9 0x1d241ea4d578232) (w 0x1db63b6824c8e93 0x356609583ab064d 0x17026adc4a90835 0x12c2174ca99952)) (q (w 0x10be65182de8097 0xc92651c06104e5 0xca26aec3a9048e 0x1ddc3968c590492) (w 0x12cc2fa4d5f8ef6 0x32a66548d61896e 0x32c05480910fa9 0x1ec3ea4d638192))) (q (q (w 0x108422f4d6580de 0x32401780c69acf 0x35ae25188809ad3 0x170216bc2d707ad) (w 0x4ac5d445958b2a 0x17f4266844c9753 0x132c2a1844a8bfb 0x1ff4419454380b6)) (q (w 0x90620582409adb 0x17026b7c1370a75 0x9326b8c1f309d2 0xbc0504d738272) (w 0x1aca017c0c70192 0x13c42e94d759a1a 0x35e6267844e9aef 0x24e26bdc4cb089d)))) (q (q (q (w 0x1b444a24d7d8da6 0x360636a89329aff 0x29d26c1c6d11285 0x1c4c37f4d85951a) (w 0x362636a89429b0f 0x14e26c5c59d0a75 0x195c37f4d8d8b0a 0x364636b89429b1f)) (q (w 0x30523e1c4270f85 0x31f44a04c1580a2 0x2c7658e85be9b27 0x17026caca531275) (w 0x186c4a04d979ada 0x2bc0e34d999272 0x36765328a529b37 0x11326cfc07507ed))) (q (q (w 0x19b43884da18996 0x1a7c5be85c29b47 0x24c430c893a96fb 0x90620682409b4b) (w 0x1c126d3c6151281 0x36244994da98cc6 0x36b636b89269b57 0x36be32d823b0bc5)) (q (w 0x25026d8c6e517f1 0x16442e04db38c42 0x10845a64db583c6 0x36e62eb85e29b6f) (w 0x1f2a6ddc1210a75 0x15326dec14b02a2 0x9042994dbf8a2a 0x46c08487ca8483)))))) (q (q (q (q (q (w 0x24a4099853a9b83 0x49c098872e9b87 0x13026e2c47f0a76 0x2994338842315f6) (w 0x2a345f4893a8983 0x2aee55d85f895f7 0x14aa420c8410d31 0xecc3864dc78a2a)) (q (w 0x251c2cb88c49b93 0x102c29543bf877e 0x1f0e03487c29b97 0x14f260cc0691831) (w 0x109c29e4dcd94ca 0x374628486b89b9f 0x374e4a187171afd 0x36fa6eacbeb0e19))) (q (q (w 0x7140d84dd782ae 0x161c58e41c58386 0x8841924dd98ace 0x3776099853c9bb7) (w 0x272a6efc5d70d9d 0xe42964de1875a 0x7a46284de38a56 0x3796078816898a3)) (q (w 0x269a6f3c1f502d1 0x37844c34de98a5a 0x37b61d583d49bd7 0x37be2ce87330a81) (w 0x149a5cec0f31739 0x1cca6f8c0f30ade 0x272c6f9c58f075a 0x37de1f88ddc9beb)))) (q (q (q (w 0x73a48ac9150fcd 0x1b5c4e14df9859a 0x37f636a89a69bf7 0x172a6ffc6d1138d) (w 0x10342994e018a12 0x1b5c4a64e03822e 0xfc43108b789c0b 0xcfc4964e0787de)) (q (w 0x382e6388e049c13 0x38362af8dfd0a5a 0x1c141b48de107a5 0x384636989b09c1f) (w 0x19fc6d84e138cae 0x2acc5a589b1136a 0x2534369860d048a 0x1b5c37583251356))) (q (q (w 0x2a3441683ad169a 0x1eac4e58a6714ca 0xfc43828e0f0f4e 0x1bfa559c9bb11ee) (w 0x36c62b087131c26 0x2fee6ee8bfb0dd5 0x269c70acdcb1345 0x1b4c36a86211362)) (q (w 0x143c2e84e178dd6 0x38344e14e198e26 0x386e1a1892c9c1b 0x26c2547c3f1151d) (w 0x2534369831f047a 0x10dc3004e1d8dae 0xd6c1ce81909c3f 0x2d342c787329c43))))) (q (q (q (q (w 0x169c5ef4e2387e2 0x83c102818e97bf 0x169c27885cc9c4b 0x4dc1f88dee9c4f) (w 0x38a61f8853c9bdf 0x1532715c2371361 0xa7c11f4e2d8dca 0x38c61cb87069c5f)) (q (w 0x1c0a565c6e51595 0x33643754e33872e 0x38de2ef85309c6b 0x377271cc40b0a5d) (w 0x26ac71dc82b14ca 0x197469e8d3e9c7b 0x1c0a69fcdd10a12 0x38247024e3f86b6))) (q (q (w 0x29944158e169c13 0x17d270bc3f11bba 0x1854720c66d1baa 0x16a42a586e5136a) (w 0x390e1f88e171356 0x391611b85d7165d 0x391e4d1840b0bd1 0x38406c86d51bd1)) (q (w 0x14c420b8e109bd3 0x38844a64e499c16 0x1b3470586d71c3a 0xd32705c3ed1c92) (w 0x37f270ec31f046a 0x37a46ff8e0d1c16 0x382e6388e1c9bd3 0x378a706ce3f0321)))) (q (q (q (w 0x24546fb4e1d8a2a 0x13e42e94e218266 0x29f653e81688ba7 0x39262a584cb0a99) (w 0x20460fa83ab1021 0x2e6a2a0ca7d0a81 0x29f609983f103d2 0x270a5cdc67f0d65)) (q (w 0x34d41e94de99bd2 0x39360f185be9c97 0x2a2a727c1df0b7d 0xfc47204b35966a) (w 0x39461dc8c8e9c83 0x152a729c3ad14e9 0x199a72ac54700b6 0x110c2a44e578952))) (q (q (w 0x1d9c3cd4e5982a6 0x4ac6ac83ab037a 0x396e26280148ecf 0x178a72ec1530aa1) (w 0x10642f24e5f8cae 0x398e02c854c9cc3 0x399626b85850b95 0x399e32b865d0835)) (q (w 0x157426285030029 0x5b2734c5cf0baa 0x102c2f04e6b80d2 0x388e1d68e229cdb) (w 0x2fa2737c58f15b1 0x188471a4e718b1e 0x1b4465b4e359c0e 0x1f8c3e28e071c46))))))) (q (q (q (q (q (q (w 0xfc44d189cb169a 0x381e70489868fc7 0x1b245e2cbc51bcd 0x18dc3f38b2f0eae) (w 0xd340998ddd046e 0xf2c4b583f110fe 0x26c420586d7129a 0x270c36a89a70da6)) (q (w 0x39cc08985329ce7 0x26c44d3894d0816 0x381c36986d50dae 0x1f8e4b589c30fc6) (w 0x269c703c40b17c1 0x39ce36986d51362 0x25ac3ce8de1064d 0x9cc12c89b49ceb))) (q (q (w 0x24b44d182370c32 0x18407282d11ce6 0x1e9c0b68de707aa 0xc9c3cd8a670eaa) (w 0x1b4c4d8860d03ea 0x1b5c375894d1bc2 0x26ac6f48e75106a 0x270c43f896b0fc6)) (q (w 0x39d62d780149ce7 0x269c28a8e351c29 0x1b4c36a8cb71362 0x14545694e158da2) (w 0x39e60f98b729cef 0x26ac7398e151385 0x305c1454e738fc6 0x305e4dd88f7153e)))) (q (q (q (w 0x154273dc6d51385 0x1aec00a8e7d8886 0x195c66e8ab30822 0x1b4c36b89b1129a) (w 0x4844dd88a70306 0x15840c84e7f8a2a 0x195c5594e818dde 0x1c7c73f81951d02)) (q (w 0x23340fa8e7b134e 0xf2c2db871d0256 0x26ac43f8e731c2a 0x444b589c30fc6) (w 0x39fe4e18e111bd2 0x26c44a6841119b9 0x2acc74086d30dae 0x1c7c6fe865d0022))) (q (q (w 0x15742d780150e3a 0x38541e581f51cfe 0x21fc739812b119a 0x25ac4e18de91376) (w 0x2ace3f189ab0b6e 0x253270ac10f0a59 0x1454739c6d71542 0x26ac73fc6d5134e)) (q (w 0x385628a8e149d07 0x63a741ce831385 0x39dc2a4855d1cea 0x2aca73ac011087a) (w 0x11da3f1c7e31d06 0x1cc1a34ab389e6 0x3a1636287029d07 0x24b273fce7f1385))))) (q (q (q (q (w 0x157c2964e8780e6 0x388e71189ca9d13 0x3a2e4a68341130e 0x270c73f89ab0dae) (w 0x20ac3754e8d92d6 0x3a466e389aa9d1f 0x2532749cdff1385 0x26fc4e286d7073a)) (q (w 0x110c4d180151c6a 0x1aec4dd8551087a 0x64c0a98e810d8a 0x270c2b080110dde) (w 0x1a5c4e289be9d2b 0xf5437585c106d2 0x1ec441687fd07a6 0x5442588451092))) (q (q (w 0x3a542c285af15b2 0x15840c989cb075a 0x7d400889bb0dde 0x21fc4e18e09130e) (w 0x268c73a8dfc9d2b 0x1bfc70989bf1c6a 0x1c0c1ad818d02a6 0x3a4c74a80111376)) (q (w 0x270c4b587e31d1a 0x69c2964e759bd2 0x39d46fe85150e06 0x1f8c7468de91d2a) (w 0x1f8e749896b1386 0x261c3f18e231355 0x1f8e4b589c31c12 0xa0c00a85ab16b1)))) (q (q (q (w 0x5e40c88411009a 0x2a84089855f0a66 0x1b4c36b89b1129a 0x8144e180111376) (w 0x37a40a187e3135e 0x37bc4668e2110fe 0x25ac1e589cb075a 0x1c5c57f8e049c13)) (q (w 0x26bc4e18e09130e 0x37a40088e810fc6 0x396a704c9c31bfa 0x1bfc2ea85cf0952) (w 0x50c74381789c47 0x272c1d68def119a 0x1b147118717130e 0x43c744852d0a66))) (q (q (w 0x26ec1078e7b134e 0x26bc704896b1bd2 0x37ac7104def8fc6 0x37847104deb8e2e) (w 0x38865798e109bc3 0x3a1470b4e23872e 0x261c1cb8e23137e 0x37bc43f8deb1bc2)) (q (w 0x26bc4b589c31c12 0x12946504de18fc6 0x16a40a985d10aa2 0x1b1437785610326) (w 0x1c1c38180110d76 0x1c5c4dd8215072e 0x15742d4818e9943 0x3a0438b8e0c9bdf)))))) (q (q (q (q (q (w 0x305c1ca87029c13 0x1c5c0a9820b0316 0x305c71f818c982f 0x37bc74087171c12) (w 0x384260bcca10022 0x110c00a8ca18cc2 0x54c1ad85490e0a 0x37bc740818f0322)) (q (w 0x39020c7c9bb0022 0x272c4df89b50c2a 0xeac72a8db10dca 0x446f7818b119a) (w 0x305c4c3818f0abe 0xeb472189be9bdf 0x63c2af89cb1b62 0x54c43f8c17130e))) (q (q (w 0x63e0088def031a 0x269c28a8c731c09 0x395260bc9ab0daa 0x1c0a6d8c6bb0d8a) (w 0x305c0c74def834a 0x1f8c4d78de11356 0x63e4b58de91386 0x39a23b3c1dd0ecd)) (q (w 0x30743834c178e26 0xd946508704983b 0x169c0c9801506b6 0x444dd855d0b52) (w 0x17d45788ab68327 0x272c42e866d05b6 0x135c28289bf130e 0x173c2e68c170e2e)))) (q (q (q (w 0x26ec1f88e25002a 0x26d430c84430022 0x152421e89a3088e 0x8642e74365828e) (w 0x39cc4d3455d8e2e 0x64c1b2855f0daa 0x37a46f089ab031e 0x63e3f189af1386)) (q (w 0x2b5a0c9c1e707a5 0x96461143658b52 0x18644df89b5088e 0x63c74947e38c42) (w 0x21760ee83d2831f 0xbec35c49b58756 0x178c32b8dfe9377 0x14ca55bc92d046e))) (q (q (w 0x305e0898af18816 0x14ac2ed8d871bfd 0x1b0c36486d5134e 0x18d449645db956e) (w 0x23322edc5db156f 0x3774547887f040a 0x14642964a8f87e2 0x176e2ed8e109847)) (q (w 0x19a2650c6571a31 0x146471c4d19854a 0x37a62eb85e49bc3 0x261c6f586c515fd) (w 0x1b440f389c70a56 0x37743f3875702d2 0x229c6e389ab0266 0x14cc1f880e50232))))) (q (q (q (q (w 0x21fc36a89a70816 0x17326f5c96b1c36 0x168c58c4e098b56 0x37ae6f58e109633) (w 0x14b428a8e3d0dd5 0x18841f886d5134e 0x268c4b585db137e 0x1c5c57f4e0d9bd6)) (q (w 0x48403081789c2f 0x1f1c5478e2908c6 0x1bac415883314ca 0xfc429685151356) (w 0x21fc6fe862107de 0x37ac4d1896b1c1a 0x390a1f7c5db137e 0x4ac46689cb075a))) (q (q (w 0x2a3e0f381690242 0x1454547833f130d 0x1d5c5328ddd1356 0x1bac49688351056) (w 0x44c08c887f114e 0x268c072862107e2 0x26fc6f583ef1bfa 0xf421f7c96b0bb6)) (q (w 0xfbc70245db875a 0x2a3e72a83f487df 0x37ae29586c50dfd 0x16d26fec4a3094a) (w 0x299c6ac4e0d840a 0x388e1d683269c37 0x13ac34f4e258266 0xee459a4e2985b6)))) (q (q (q (w 0x38f61518668966b 0x1a721f7c3ef1385 0x1e746954e3f9042 0x390628e8aca9a57) (w 0xc9a721c3ad0e19 0x2abc3884e5b8242 0x141c04b80ca9cd3 0x388671089c29ce7)) (q (w 0x32dc71083911c09 0x261c34689c3138e 0x17a24c3c9c30da2 0x1b444e14cb7882e) (w 0x183465b89b09c43 0x20b470986eb0da6 0x272c1d683d30f56 0x382c1b48e21138e))) (q (q (w 0x8d40fa83cb02be 0x269c4b58987125a 0x270c1f789af1cf6 0x32de30686ea9397) (w 0x1b4c3068bb71361 0x270c73d89a70dd6 0x26e4479842e9c17 0x7d47098e0e885f)) (q (w 0x25ac1f789af130e 0x1ec46ff86c71386 0x272c3658e0b106a 0x23ce4e1892d046a) (w 0x1b4c4968e2b063d 0x25ac3d389b506d2 0x38c4668e1b1386 0x31c447983ed060a))))))))) (q (q (q (q (q (q (q (q (w 0x14544c3896b031e 0x383a071ce7b134e 0x24b411b85e30d86 0x271c4d88657156e) (w 0x20d43d886d10da6 0x261c0fa89c312d6 0x391a0c7c3ef135e 0x24b430682370fc6)) (q (w 0x1b4c4e389b10cae 0x270c0c786eb0da2 0x38e0718e7b134e 0x38c4d58df51bed) (w 0xfbc4d7898712d6 0x269a071c9c31c0a 0x38d44d186d515e2 0xfbc4d780e3137e))) (q (q (w 0x29f4748418f9386 0x63c0728119114e 0x1b5c4d3894d0816 0x26fc71a89a30daa) (w 0xfbc4d7896b01c6 0x38e4e18e111386 0x11d20c7c6810d61 0x7bc1e943ed886e)) (q (w 0x229e0888b268fc7 0x21fc4b58dfb1d15 0xfbe1f789af01c6 0x371a466c1131601) (w 0x39fc43f48f38816 0x38e1f789ab01c6 0x24b21f7c51b0a95 0x1b242f0496b867a)))) (q (q (q (w 0x179471785e0930f 0x40c6f049a38d92 0x161426b85d0934f 0x26e63898af2935f) (w 0x11da4dfc6e90661 0x1ba45ee49cb8116 0x25ae4b580e294fb 0x11ba0c3c18706cd)) (q (w 0x12a420f407d80fa 0x1f4a20fc46d1a7a 0x27bc00a800f0032 0x152c2238d46956f) (w 0x1a22593c6e50a92 0xb841764c718582 0x19fc17286b085db 0x113a6a3c70716aa))) (q (q (w 0x11b423b84cd00a6 0x127c2aa847e9bc3 0x33563728cd49beb 0x8fa5adc6e716b5) (w 0x178414e8df78076 0x37fe1ce88a49bf7 0x17d42fc82b50495 0x38162eb88f88497)) (q (w 0x1702617c4f5185d 0x2ab20b2c46502ca 0x2d5467e4e0b8ada 0x18843754cfd8516) (w 0x146408487309c1f 0x2f6e06b8bda9c23 0x64258cc51b1631 0x13f400a4e1386be))))) (q (q (q (q (w 0x30043824e1b89e2 0x28b2600c6c90d8a 0xc9a516c6190c42 0x38ae5338e218266) (w 0x34ca717c3590515 0x3792699ca37001e 0x384c0e44e3583aa 0x38163158e049c27)) (q (w 0x14ea723c4b30861 0x2d7429d4e758b1e 0x1e744258a749cf7 0x1e9c5468be29cff) (w 0x33e667c81689d03 0x246a5a1c4e71685 0x1b5447f4e878da2 0x3a2e0968c0a9d13))) (q (q (w 0x2fe2746c5850a75 0x108402f4bf984ba 0x3a4e084821e9d23 0x238a40ac7b31029) (w 0xd0c4714e95866a 0x8dc32b8db89d2f 0x187c30c890b121e 0x2ca44914e998c1a)) (q (w 0x3a6448b4e9b8442 0x299c7474e998c42 0x3a2274ec2211652 0x242c2eb8237165e) (w 0x185430d88fb121e 0x238c74e860d0c42 0x246c48b88ef1246 0x3a5447587130e2e)))) (q (q (q (w 0x87c03b8c369d13 0x424471890f122e 0x242c29686110c36 0x87e47985151a72) (w 0x242a61bce8d0b95 0x186c471890f1c8a 0x30dc28489170c2a 0x2d7410f89030266)) (q (w 0x21cc7448e9b0f36 0x23fc74a88eb1d2e 0x238a10fc60d0daa 0x87c47d890f9d32) (w 0x3a6c533882b0dd6 0x238a10fce9511d6 0x87c471c8ef067e 0x8ec5c9421f9236))) (q (q (w 0x23ac1d688e291df 0x2b5c74948e39d2a 0x161428a8d391c72 0x23ec38788ff1216) (w 0x1bac48786d50da6 0x299c3ce882b1096 0x3a5447588e31bb6 0x2302471c91b1206)) (q (w 0x23ac11088e316ce 0x248c10f89071d2a 0x2d7473a89229183 0x230409983290f36) (w 0x87c483822110e6 0x87e74b8e9511d6 0x1c32110c5d71989 0x23061d68873968e)))))) (q (q (q (q (q (w 0x3152471c4a90831 0x163c38548eb8842 0x23fe27485c291f7 0x5ba481c1210aa1) (w 0x3a1c48f490783ca 0x1334225421f843e 0x243e47c890b8c06 0x96448bc43f0c0d)) (q (w 0x12b41528666923f 0x2d1e2b58c8a9247 0x39d25b3c6c50a61 0x31560998c379be6) (w 0x214645c2e317cd 0x376e26285d4998b 0x1602722c3b107a5 0x163c5b64e878932))) (q (q (w 0x2fe63738bf896db 0x1702744c3071811 0x1b5c48d4e8d89ae 0x39060a08e409237) (w 0x3a4e32e85030d71 0x87e10f891b11cd 0x346243fc96b10fd 0x18442fc48e7895a)) (q (w 0x246e3748dd68bf3 0x31f24b5c6411be9 0x75c1e74c7d8c1e 0x19563208654879f) (w 0x358a625c6bb1895 0x166c2604d1983f6 0x34fe3898d3e8983 0x18226a3c62f1a8d)))) (q (q (q (w 0x345a302c6050d7a 0x136c26046098a32 0x250c044886a8983 0x2194308886689b7) (w 0x250c03b883e9a2f 0x87c0778c789ac7 0x32ec3628e3698f3 0x347a6ebc7030e0e)) (q (w 0x2a1c5814d1f8032 0x248c0db4df58232 0x1c1a74ac7071247 0x135c2324e978952) (w 0x3a6e28585d49d33 0x3a7621381270a79 0x32b253fca7f02d1 0x10be10f82df085e))) (q (q (w 0x17da656c3530649 0x109c2fa4e9f855e 0x3a8e562882a9d43 0x3342752c13302d5) (w 0xe6c3834cd1943e 0x1b4c5134ea78cbe 0x34de08d8d369d53 0x4d41944eab8a5a)) (q (w 0x3abe5678a4a9d5b 0x3abc36c8acf1445 0x165c2c88a089d5f 0x234c2c788e09d63) (w 0x1b645114eb19d62 0x288430f89dc9d67 0x112402f4eb5939a 0x20fa224c2cd0d02))))) (q (q (q (q (w 0x1b4c51d4eb78da6 0x2aae555853e9d73 0x362a75dc6d31415 0x3aec50a4ebd826e) (w 0x3b0636c8a4a9d7f 0x214642881ed1135 0x21440ec81e1109d 0x13b427489dc83c3)) (q (w 0x376e6ed85ce90a3 0x1952761c5030ba1 0x195634c869f0526 0xb5a557caaf17d1) (w 0x34d41e842d783e2 0xa847174d35875a 0x2b9c0d881b30592 0x11c09d42c98396))) (q (q (w 0x152209dc327064a 0x1522573c05900ba 0x2c9a717c04f00a6 0x5c00585a9029a) (w 0x1b9421d8bf09d8b 0x1f6206807c97e3 0x722763c5990e15 0x4b46c541c98412)) (q (w 0x16642cd8af89b17 0x13e40074ec9843e 0x198c37f4ecb8a0a 0x1b242984ecd92da) (w 0x170424c85be9d9f 0x2fde10f8bf69da3 0x1a390c21f0e41 0x87c3924007843e)))) (q (q (q (w 0x1cbe10f872e8e4b 0x1cb2393c21f0e4d 0x87c3bd472d843e 0x1df610f877c8ef7) (w 0x1caa3bbc21f0eed 0x87c3a2472b843e 0x4f610f813c8e8b 0x9da57cc21f15f1)) (q (w 0x87c65a4277843e 0x3fe10f80fe996b 0x3162067c21f019d 0x87c6af4c59843e) (w 0x87e10f8dc49abf 0x21726e2c4d915f1 0x165c387485d8762 0x1dbc1264ed38762))) (q (q (w 0x18444bc4ed58e5a 0x1de43f54ed792ee 0x882743ce871db3 0x18ac30142218c52) (w 0x292a76dc5d704ae 0x1b845114edd8dba 0x3b8667a884a9dbf 0x3b4e0f183b11da6)) (q (w 0x3b8e14f82970d65 0x1cee03587210e75 0x11fa772c4e70d3d 0xf2c5684ee78e5e) (w 0x3bae369888a9dd3 0x1474374814f0a95 0x3bbe36386fe9ddb 0x6da778c2190ba9))))))) (q (q (q (q (q (q (w 0x2dd2779c2a50546 0x3bd63028b75844a 0x3bde070855f0321 0x15ea53ec14914f9) (w 0x29fa2bdc7730fd2 0x3be60ee87e9825a 0x3bee13c82830741 0x96477ec4470c0d)) (q (w 0x161c3e74eff8dca 0xabc33d4f018b1a 0xc9c56f8a509e07 0x4442994a518756) (w 0xc42374adf881a 0x182a782c40d0a66 0x1b5c51d4f0784ae 0x3c2e36a8a3a9e13))) (q (q (w 0x112a786c6e71db5 0x1b9c6234f0f80a6 0x180c02e8600988f 0x39762238e5c9e23) (w 0x39b2789c6d712bd 0x1c02736c6490c8a 0x1b5c51f895f0722 0x1c06322864b0da2)) (q (w 0x117a78ac7551c69 0x1ba43674f17884e 0xc04324864b0a2a 0x3c6e10d85d49e33) (w 0x2e8278ec1330e71 0x1b9c30583310842 0x3c7e01c84189743 0x27bc73686d319a1)))) (q (q (q (w 0x124424684870daa 0x178c6fb85e0891b 0x37de09a853a8923 0x2d62736c4210a71) (w 0xfd2790c05b00ae 0x3502791c03901b2 0x14fa6a0c1f50266 0x1e9a6f9c58f1be6)) (q (w 0x3c9e1ea8f259922 0xa1450f822f0bc5 0x8be32486450512 0xa263248647188d) (w 0x20d4623c79d0649 0x1b4c117895e9e53 0x1b9c7834f2b8dae 0x290a323c6490c8e))) (q (q (w 0xdcc3be4f07875a 0x3cac51d4f2d86d6 0xdbc1bc8af89e5f 0xe8c09083309e63) (w 0x3cbe797893e9e67 0x27ba79ac1f507a9 0x1b5c36a895f1e32 0x24fa79cc97d1e6f)) (q (w 0x98a137cf2f04de 0x398a028c05104d2 0x174226426980ba 0x185c0b2853e80bb) (w 0x1c42731c4e7084e 0x163c09983ad125e 0x3cee5328dce9e5f 0x92e125872d0edd))))) (q (q (q (q (w 0x2d2279ec8031d41 0x3cbc2c78df30be6 0x2ad26f9c133075a 0x8ac1884ab589ce) (w 0x21143f08a529e7f 0x2be27a0c58f11f6 0xf5a328c6510c9e 0x24bc56c4f43974a)) (q (w 0x2fa27a2c3ad0266 0x113259cc4271672 0x19c62c4f4780ae 0x164c33a870a9e93) (w 0xc240a58bcc9e97 0x8bc7894bcd8a32 0x28ec50f8635045f 0x18c3928782943f))) (q (q (w 0x287a7a6c2df00ce 0x287e49f8a371d72 0x173251bc3a70e19 0x1df462e4eb98a16) (w 0x22dc1cb87049e9f 0x192c0fa81e91332 0x4c43974f518c8a 0x10843234f53824e)) (q (w 0x287c5f485391456 0x2a34532893f1eab 0x25f451d86eb1056 0xa245154f57875a) (w 0x3d5c144c60d0c2a 0x287c51d83ad12fa 0x1c027abca43127e 0x3ce2380c9990e2e)))) (q (q (q (w 0x28ea79cca3b1e0e 0xa2649f8a1f0512 0x3d5265bccb71e55 0x38ac4be8a8d14ca) (w 0x224449f8cb71056 0x1c047ab8a431476 0x20aa795ca3f1476 0x24fc65b8c919922)) (q (w 0x1c045218f391476 0x284451d8f2b1402 0x1c0651d86d1147e 0x592246c6310919) (w 0x10844ed853f09ce 0x299449f8647091a 0x20cc3fe87c71056 0x1c0444882890dd6))) (q (q (w 0x28aa246ca1f1476 0x20ac546848d17d2 0x28ec50f82890dd6 0x1a7c14986988513) (w 0xa2479b8a00891b 0x1baa144ca431476 0x22440998a3b180e 0x183430d822e8c8f)) (q (w 0x28ec50f822f927e 0x32de5468be8980f 0x3cde3758f2b9056 0xe5c0658de30141) (w 0x1c144ed8089040e 0x2dcc26b84e710d2 0x27bc7a885150b82 0x290c1dc8f0b11b2)))))) (q (q (q (q (q (w 0x28043fe8f071332 0x301c37586471066 0x192c13f828912fa 0x24fc1378645090e) (w 0x224451d8701143e 0x295c1e9427f947e 0x121e64886ea8513 0x301c13f8a431476)) (q (w 0x2e7a13fca3b0da2 0xcd44af46478aea 0x2662380c93f1e12 0x2a9438b8a431c4a) (w 0x20d43ce870112fa 0x28fc4488a3b0dd6 0xb543bd47019422 0x1e940378d4a93b7))) (q (q (w 0x22dc43481ad020e 0x7740f381f111b2 0x24fc448826f03a6 0x3bb472a87a4835b) (w 0x394c515426f8dd2 0x1e9c3678a8d0dca 0xeb44af83d3062a 0x6b4137897d0dae)) (q (w 0x387429683691332 0x2a9428a87050e2e 0x28045218f0b13de 0x1924322864b0e02) (w 0x9fc2c28a1f1476 0x290a0d6ca11147e 0x10c194426f8b1e 0x9bc13f43158266)))) (q (q (q (w 0x3c1c144426f835a 0x22447a886450c96 0x26641c0870484ff 0x280478c897d04fe) (w 0x1914142864b04de 0x28ec37588350f62 0x6b451f8f0b13de 0x28ec1178a3b1e26)) (q (w 0x1d143b541ad943e 0x9be24c86a0845f 0x6b651d86d10359 0x9fe25a84b908bd) (w 0x1dea117c22f0499 0x6b2142c3af074e 0x3a820d6c93f0686 0xe9c76442898cda))) (q (q (w 0x191638b8e308703 0x3c4a324c1171785 0x6da0d6ca3b035a 0x12dc57c464b806a) (w 0xac415c85f68e03 0x21a64d286ea8f4b 0x1e09d80070e95 0x9ca09dc2950d41)) (q (w 0x12d434f42958486 0xddc14244bf897e 0x22463898b028e97 0x1c2a45bc7131a51) (w 0x15fa46cc5390976 0x113a2bfc7790fd6 0x11c406484cf0152 0x1fae72385388ef3))))) (q (q (q (q (w 0x28d249fc3911bfd 0x6040e3495f8d32 0x26662f9832a92fb 0xc424d2c23d0f95) (w 0x8b418849ef86ea 0x1424236422d86e6 0x18cc35c4a018c5a 0x1b2c1984a118cae)) (q (w 0x28ae7748878943f 0x17a51dc2610c0d 0xe5c4b44a3f8152 0x18cc2f44a439146) (w 0x32bc4cf4aa58cae 0x2e7e0d6894b11e2 0x301e1b48f3f1875 0x2bca648c3691e7d))) (q (q (w 0x9ba603c657180e 0x12fc2aa857f093e 0x35609a80d484df 0x32be4ab871312c1) (w 0x1782047c08f0339 0x189c2f04d298d86 0x389609a83269bff 0xf4a723c663047d)) (q (w 0x37fa0cbc19b032e 0x2a5c4b08dff8bae 0xa2a764c95912b6 0x6b4421428b835a) (w 0x2a7e0d68a9e9087 0x2dea5aac1ad16a9 0x6b41c14b7b835a 0x2a160d68a848707)))) (q (q (q (w 0x2d2a619c1ad1865 0x6b40074b4b835a 0x2c160d68b04801f 0x5262bc1ad18ad) (w 0x6b400c4015835a 0x32e60d68cb88033 0xbd2690c1ad1a41 0x6b467342f5835a)) (q (w 0xbb60d682ec99cf 0x386a6a3c1ad1a8d 0x6b467e4e1b835a 0x3b2e0d68eca99fb) (w 0x347a164c1ad0591 0x6b477a4d1f835a 0x6b60d68b749dd3 0x1dea5bac00f1045))) (q (q (w 0x3bcc3334ef58752 0x3c00c87fe9e0f 0x6400a880c9e13 0x18c42364f0b801e) (w 0x3c66210853c9e27 0x2dd600c801516e9 0x18d4119865b0bd1 0x3c00c87ca9e73)) (q (w 0x3d4624e86989e7f 0x2d4709ce13039d 0x24401e40b58286 0x3d563158de8807b) (w 0x3d5e1b583730ef5 0x17a27acc08b1351 0x1ffa7adc6350cae 0x1ffa7aec017001a)))))))) (q (q (q (q (q (q (q (w 0x6040bf828b0132 0x2667ae81b70366 0x21a2571cae3113d 0xdbc4344f5d86d2) (w 0x3d8611b8f549ebf 0xa2a7b1c0af0181 0x38d27b2c2e505e2 0x2d5404c4f67825a)) (q (w 0x604145409991da 0x6dc0d980951ed3 0xf0c1454f6b96aa 0x28ac43e4f6d878a) (w 0x24a419b89269457 0x944059805e9edf 0x3bce77987049ee3 0x3c00c80150035))) (q (q (w 0x3dd60fb8b729ee7 0xb227bbc29d0e0d 0x135c23342c982fe 0x3dee31586009ef3) (w 0x3df628486390d6d 0x3c2279fc0151e7d 0x30341454f09802a 0xac41264c0d96aa)) (q (w 0xb22158cead1c4a 0x18d435842c9827e 0x3dfe4b08959152e 0x3ae07580f70e5d) (w 0xb227c0c6730e19 0x8dc6f442c9802e 0x38141c98eda9bd3 0x16ac5ba4edb8dce)))) (q (q (q (w 0x96404c4f838b4a 0x1a94302409984a6 0x1c4c27b85d09f0b 0x3db4394828a9f0f) (w 0x3e26339869a8e53 0xf147b68b551de5 0x3bce36186cb0662 0x180c1c983c51bf1)) (q (w 0x195c6944df991f2 0x222c7c5cd8f0c6a 0x117a7c6c8971126 0xbd41f54f8f8932) (w 0x5440a5883e9f23 0x242e48586069f27 0x22527cac3930c05 0x2e4a079c8bb01e6))) (q (q (w 0xcd44b14f978466 0x50c41f4f998daa 0x19fc3014f9b827e 0x13e428288809f3b) (w 0x23fe0fb88fe9f3f 0x345255dcabb1bb9 0x220268ac6ed0b56 0x34542e74fa18b56)) (q (w 0x292c1ce88910e26 0x16ac7c3489183fe 0x3e8e039883e9a2b 0xda41ce80f319f1) (w 0x7cc4354fa5912a 0x3ea6064886a9f4f 0x363a644c06f1911 0x18d42f14fab8e26))))) (q (q (q (q (w 0x198c1454fad8cae 0xafe15f81ce9f5f 0x178a605c1371815 0x38342e54fb191c6) (w 0x120424284a50baa 0x209a706c96d0dfe 0x19ac30148278f62 0x3d063368f409f67)) (q (w 0x1c3403386731da9 0x3ede0f38cf89f6b 0x17942f1803911c5 0x32261778c8891c7) (w 0x163426e842d1775 0x19bc12385f6885b 0x1ffc08288a28cdf 0x90e00482429f73))) (q (q (w 0x252a7ddc82707a9 0x1c127dec8a1072e 0x3c1e18f86c71e0e 0x5fc41f82350136) (w 0x3ac0db81b3007e 0x288a04dc1ff01ca 0x8d636a80eb8dbe 0x9ca7dfc1831101)) (q (w 0xf440f882d109b6 0x2e2c0b64fc187a6 0x3dea5c5c06905b6 0x1a642108a2f0cd6) (w 0x135c22f8f7b9b9e 0x17343e2882116ba 0x1e643cd864d03fe 0xc9c38288dd0b0a)))) (q (q (q (w 0x1b1c3658a931522 0x291418f8a4d0d82 0x3cc29288b7073a 0x1b5444a813301ca) (w 0x192c20c4fc3846e 0x37a4282839d11c6 0x173445d862b0bae 0x74c0f38a2f10d6)) (q (w 0x5ac5398dcf00d2 0xc9c3cd875516ba 0x8dc44a81330b0a 0x148c2288a151496) (w 0x3f145488a4c9f8b 0x292c44a81331f86 0x37727e1c6d5142a 0x20845ae84d71ef6))) (q (q (w 0x1e6c32681ff0b9a 0x1c1446e85850f32 0x1b2c5498a91064e 0xc7c52686c10d8e) (w 0x3cc45b839d148a 0x1b5444a813301ca 0x114c6ee48b7846e 0x1d545ae852702d6)) (q (w 0xc9c3ca879b157a 0x22540998fc3116e 0x114e36a8a151496 0x114c45bc3ad1499) (w 0xb8c53044538daa 0x7fc1288273036e 0x103c46e883f1ac6 0x2e4c2f28a930516)))))) (q (q (q (q (q (w 0x1b2c1818305149a 0x394079839d063e 0x298631b8237123a 0x220435d81851929) (w 0x30bc2eb86010a16 0x19ac2108a2f10d6 0x377453a82d105b6 0x2d74425826f0d32)) (q (w 0x1e643cd879d1042 0x125424f8499064e 0x2a4c2cd88dd0afe 0xe744dc8a45149a) (w 0x28545258133032a 0x15542c286370daa 0x9be16a83d4830b 0x26e43d7877d148a))) (q (q (w 0x11fc3aa836d06ee 0x5a467c8fa50972 0x22ec0f38b9d0aee 0x22540998555030a) (w 0x285422989df14c2 0x14ea0c2c6d51496 0x28ba2bbc133122a 0x149c53a83fb1bd2)) (q (w 0x1e543ce8abd1096 0x26e45228a4d064e 0x29b22bfc133073a 0x6142bf88bb03ce) (w 0x22540998a610aee 0x277c31b8a151496 0x1b5445b86d508a6 0x61461b8a4c830b)))) (q (q (q (w 0x225409982350db6 0x38c19f899d1302 0x61636a8ad51f32 0x25b211acd0302d9) (w 0x7c45c5445389fa 0x1b540c289628aef 0x15fe79d874c830b 0x3e723cac5d71f59)) (q (w 0x1b0c377828b035a 0x245648a8dce9527 0x3e225c5c6e30309 0x18c0b54b9d85aa) (w 0x37a633586049a07 0x3cee26b82d10d41 0x18dc11c840f0bd1 0x3e2627e88809ef7))) (q (q (w 0x3932773c4291dcd 0x239c0db4e4d8b22 0x7cc27685c291cf 0x3e9627b88809f33) (w 0x7c403482db1e85 0x3f0e1e283309e87 0x23727e3c2571db6 0x140c2ea4fc997ae)) (q (w 0x3f365d283d29f97 0x6c27e7c1dd02d1 0xe4c47c41b18306 0x37a62108de89fa3) (w 0x7dc7e9c2db07a9 0x1a8641086a09fab 0x13b40fb8ab91fa9 0x3f6639682849faf))))) (q (q (q (q (w 0x26027e3c6e71f8d 0x2b643358a2f1e1a 0x3a527edcec717d2 0x112c3054fdd96aa) (w 0x3bd61d28ef49fbf 0x34547d585031a15 0x3eac3618fac9fc3 0x3f961d88da29fc7)) (q (w 0x3eac35c86ef1ec9 0x247431a86571fc2 0x3f9e1708b049fc3 0xa2a7f4c59d1df1) (w 0xcc436583071f3a 0x347a7f5c6e71eda 0x3e2c37684f70a06 0x3f8e7d58fe3129e))) (q (q (w 0x19842048d290dfd 0x3fb62c78a4c9a53 0x1de27f7c4e908c9 0x4b47e747798112) (w 0x88c7d689189f9f 0x1cd639a853a9fe3 0x2e527f9c4370c0d 0x180c30082450842)) (q (w 0x3fd633e8604972b 0x322a604cc090515 0x82c46240898112 0x3fe6059828a9fef) (w 0x391e2f08e470bc9 0x3fee511861d1489 0x3ff6207823d0bc9 0x1ae2348c6910e15)))) (q (q (q (w 0xbd42048d1f09e6 0x1b0c2f185e10dda 0x304e32b8c131942 0x3d523cac2370f29) (w 0x258a7ffc40f0472 0x3d0450a50018dc6 0x3e567ca8606a007 0x40164b1833f1285)) (q (w 0x97460450078dc6 0x304a604c6e70662 0x14245084c138c66 0x402654f8f909423) (w 0x24a27f3cfe707d5 0x1b54803500b8666 0x288430a8a1aa00f 0xbd665082f4a01b))) (q (q (w 0x2d427fac4371fe9 0x1a0c3014b518812 0x1bbc640828b035a 0x403e47886bb0dda) (w 0x2672808c2e50d65 0x320a803d0070daa 0x3db460450138cfa 0x405632f828a9813)) (q (w 0x1b0c3778ceb0e0e 0xbac5f350178e06 0x3fac0a8844a97cf 0x7fc12e8d150c0a) (w 0x19f470f501996aa 0x406e15e86b09c3f 0x3a24145501d9f3a 0x406e163901aa03f))))))) (q (q (q (q (q (q (w 0x178a458c1e71161 0x1c1214bc491052e 0x9146f450218dda 0x40965468ad8a047) (w 0x1b0c3778ceb0515 0xe7c33f9018a04f 0x3db40e7501996aa 0x36e63138db8a053)) (q (w 0x13c4815c5ab0b95 0x40be1548af8a05b 0x407a7d7c6ef1f5d 0x407e38286631eda) (w 0x3e0a818c6610dfd 0x25b2819c5cf17fe 0x3ebc3835035894a 0x1bfa7d7cb550e06))) (q (q (w 0x9747e15035a06a 0x1804130844a9f87 0x2e4a81bc6890c06 0x35a27bbc6631eee) (w 0x1c2434f50399d96 0x40f616a8f56a077 0x10242808097095d 0x333c67e503f8cc2)) (q (w 0x2e22667c6e71eda 0x1b9c7e1410b8216 0x3842af85209713 0x3861838b5b06ce) (w 0x2dc05982cd1fbd 0x157e01a8c6a86cf 0x882028c2bd00a1 0x18b47fa42218dca)))) (q (q (q (w 0x3a4e3898e9298d7 0x3fc27e1c1ff154d 0x1c4c5084fdf8452 0x33ae3738cea9423) (w 0x30aa70fc62d1c3d 0x1bcc7644c2b8c2a 0x2d600880b49d93 0xd9a328c6410ca1)) (q (w 0x284469f42c5858a 0x112633f844886cf 0xac269fc2471d3d 0x1b0c8074005800a) (w 0x26612b80988563 0x3a8274fc6bd1de5 0x7ec6444ea18c26 0x2d624580b49913))) (q (q (w 0x1122080c1010591 0x2d5480f42c9858e 0x3a7e1148e9e8893 0x29ca779c5a50b95) (w 0x1bbc80a4ff194d6 0x2d547fac7030e0e 0x13cc34086b6a01f 0x1bbc7cb828aa02b)) (q (w 0x2d32224c4490d86 0x11c280fc8450fc2 0x1a40b750418872 0x3784357504383e2) (w 0x38363768e0c9bc3 0x37e612b86e71bf1 0x411635d86c70661 0x3efa7d0c5a51f41))))) (q (q (q (q (w 0x3e840e781cb016e 0xf1482287050cc2 0x22ec0ff8449049e 0x2de48e836906ea) (w 0x1a227dfc6c30e09 0x3dc423a86050992 0x411e21f825900be 0x26044a183352001)) (q (w 0x22463798890a093 0x7740f388dd1176 0x6144a1504b912a 0x309439441858c3a) (w 0x3d1452647299eda 0x30968249007112a 0xeb4800904b1fe1 0x29340998c37142a))) (q (q (w 0x3d168249007112a 0x3fc609983ad1fe1 0x74c0f88eb910d5 0x285461285851fe2) (w 0x412444a8133186e 0x19ea75cca4d200e 0x2ac475c4815902a 0x2ac48004eb9a002)) (q (w 0x28542c78c252097 0x19fc5a5504d949a 0x10642818e970d5e 0x175c6dc85e1047a) (w 0x1abe32b87130c4e 0x3d16522904b1e89 0x277c1878a390309 0x2ac47e28c24830b)))) (q (q (q (w 0x3d140c28a231286 0x41241d690010de6 0x3ae44ef8a4d200e 0x5a20c2d04d0b6e) (w 0x1ce43a64c2583ce 0x7bc0fa886e9d73 0x13b45648fd49e8b 0x19cc56d4ac983ee)) (q (w 0xafe15f8b589f8b 0x3f560ff8fa10ba1 0x5b2824c4f91101 0x34ac6ae504b862a) (w 0x222695c3ad0cee 0x315452640898a1a 0xb6416a877c9abb 0x10dc1338606a09f))) (q (q (w 0x1aec36188811e0e 0x11fc3828a2f092a 0x288c04d89230c1e 0x2e2c30689c314c2) (w 0x4cc54885990b36 0x224452283ad112a 0x3940ff81b30306 0x28e48038bd711ba)) (q (w 0xe7452683351302 0x400455880f3209a 0x412204dc1851286 0x15dc2e6886b094e) (w 0x6dc0c1809b13be 0x22440ff8a450366 0x2f5c54888dd0b0a 0xe740998a4d075a)))))) (q (q (q (q (q (w 0xcd444a80f31302 0x250c0c280e51562 0x26e800904d200e 0x616498861f1271) (w 0x1c42253cdb31261 0x163c5a68f292046 0x22464158a8d14ca 0x173a530cef319a1)) (q (w 0x13c47044ab18b4a 0x26e36a809a9717 0x3e72448c3ad1121 0xeb44944cd18d76) (w 0x175c6fd8db89b67 0x382621f83f49bf7 0x3c1e51386111465 0x401e4ac861112b5))) (q (q (w 0x2b7450650238dae 0xcc41d1871095bb 0x181c30286cb0cd6 0x2d3429d84210242) (w 0x163c3738a65151a 0x3f7c32b8d46a09b 0x3b526a3c7130d1a 0x32ac0b45051856a)) (q (w 0x222c308888ca0a7 0x2d2c636828aa0ab 0x187c30889d698db 0x275430c8a1aa0af) (w 0x29dc8065057a0ae 0x4036361870294ef 0x4166459861b1171 0x256a229c45308ed)))) (q (q (q (w 0x416e36b89610c2a 0x4176449808b13b9 0x417e4ee861513ad 0x163c22c845d1585) (w 0x2d3422a85c09587 0x1d343ab8a651002 0x41862c78ac302de 0xdcc1428fc50ef5)) (q (w 0x1eec3f54fc586d6 0x3f1681e8fc48fd7 0x1fae3f581310a75 0x544831c14b1045) (w 0x419e27c85cca0cb 0x259a611c1071845 0x29640b450698b1e 0x41b633f86b6a0d7))) (q (q (w 0x2c9620b8b25176d 0x23745ff8fa10b9d 0x267450a87171546 0xfac1738b04a0df) (w 0x76c285886aa0e3 0x285438b906f0baa 0x5ba0edc1d3133a 0x36b44a14cc39986)) (q (w 0x254c2058950a0e7 0x1b4c36b8c411d92 0x41de2c887e8a0eb 0x1c2a83cc4571699) (w 0x40f41ea468f8d1e 0x41ee142903d87a6 0x6da83ec11710bd 0x73a83fc091022e))))) (q (q (q (q (w 0x2cba840c5ab0162 0x322841c5d70c52 0x421605881cf098a 0x421e33084110bcd) (w 0x2932844c11d0a59 0x1f94526508b9cea 0x3c34210866b0a72 0x1f967f68a231c0a)) (q (w 0x1f92846c58f1639 0x258c50a90730dc2 0x142457747e59302 0x2202847c2571fd6) (w 0x424636286ed15a6 0x23e45698a850741 0xcc436586cd060e 0x1c0c37f82a31eda))) (q (q (w 0x95c373902d2122 0x13dc6855093923a 0xbc457786ff1d26 0x1b9c80b8feb0546) (w 0xe4a685c91d04ae 0x1b1c30188f91712 0x95c3738703201a 0x421c7d08df8a12b)) (q (w 0x1b841158a230bae 0x237409089f30622 0x3f6284bc09b025a 0xf5c1e9806705b2) (w 0x1e2c3aa87a902de 0x14144b64fd98f1e 0x37e42e886c30bae 0x3f6484b50998412)))) (q (q (q (w 0x4c409389c31472 0x3d0c4358209149a 0x3f6609688dd148a 0x2d5404b82e31a91) (w 0x3f646a4c1e71176 0x82484c8fa10a0a 0x42541b48f4310d6 0x424c4ef8d0b148a)) (q (w 0x258c4ce89f3123a 0x26c09688dd0242 0x426e3158edea12f 0x380284bc963212e) (w 0x3b7a0e1cae90386 0x342c0e190191fc6 0x24743738535202e 0x20c2294d0b92c6))) (q (q (w 0x3e4c848840d1ffe 0x29fa229d093205a 0x16147d085051a92 0x3d0c43582092132) (w 0x291448e909506d2 0x95c373890e9a93 0x29fc5ce8380921f 0x1e2c410822d19f2)) (q (w 0x28e40b4874f0ea6 0x79c45d422d9386 0x1874298822d022e 0xda432684950826) (w 0x403437f896d1446 0x243c36186c90bae 0x277c6a481511f26 0x29346858a4508a6)))))))))) (q (q (q (q (q (q (w 0x27cc4ce89630a6a 0x2932116d0970136 0x2f8c526438190ba 0x3f3c3a68a8d08a7) (w 0x352627086989a17 0x342c46e909b0459 0x411a116c963133a 0x248c08b883f1ac6)) (q (w 0x2e2c8488a571a17 0x2dc45d81ff179e 0x342c382509386ea 0x7fc5e78b8b2122) (w 0x23e46f18e089a17 0xc2636586cd0612 0xc240908fc71dbd 0x425e04d891d13e6))) (q (q (w 0x22ec0a8907d1f25 0x41f648e83752126 0x342c1d18fb71175 0x95c3738fc70662) (w 0x3e22685c91d0612 0x11cc23b8517086e 0x3e4c20680831bc6 0x27cc84b907d1a16)) (q (w 0x3a7c48744378136 0x342e12b8009022e 0xb6c27586a10ea5 0x1934644886b2086) (w 0x1b0c3658a571812 0x1a861ba88bb123a 0xe4c63882790529 0x180c47c8c15088a)))) (q (q (q (w 0x1874685883f0d42 0x22ec51181ff179e 0x95c3738375016e 0x2de4ef8a4512c6) (w 0x17143658c8b206d 0x3db439483312102 0x342c41f8c8900de 0x247412b86e7179e)) (q (w 0x3f6214ac2090e26 0x21ac14a88bb03ce 0x14d409080b71e86 0x10dc4ef8a4513e6) (w 0x1a8604d89630e26 0x1b0c2eb892314ad 0x3e4c0ff890f022e 0xdd405b88bb02a2))) (q (q (w 0x1b2c6fc40b792c6 0x29fc1d185850662 0xa5445d81e719f2 0x27cc12b86e70a6a) (w 0x29147a1886b0412 0x302604d89df0e26 0x3e4c48786c91bc5 0x2dc6048d0b82a2)) (q (w 0x27cc29a84370d42 0x2de04d871312c6 0x3f040f380611749 0xa6414e88bb04e6) (w 0x2e241d18f6d16aa 0x247412b86e70662 0x353c301429986d2 0x45c23b86c91df6))))) (q (q (q (q (w 0x217c20680831bc6 0xc2414c81511f26 0x267448e82570dce 0x3bec76d8ede8533) (w 0x3d0c4358535052a 0x29144f9829913be 0x2dc1b489630e26 0xa64685809b133a)) (q (w 0x26744f98535016e 0x2d9a05bc09b0e26 0x248c0db8705006a 0x2da14ac1ff022e) (w 0x237205bc9632136 0x8b452680b71fd2 0x41cc3f28981133a 0x2dc19c8980816f))) (q (q (w 0x1b5c4a940b7a0e6 0xa6682687f4845b 0x79c6128f3307a5 0x10de36b894a8613) (w 0xf5c0b782d11945 0x363c36989588d43 0x170426b8aef204e 0x259c0fa858f0532)) (q (w 0x1b9c36b88e912ae 0x15023f2c43704ae 0x425447c81210842 0x231c4b3858f201a) (w 0x2eba5d2c1f520ee 0x17043758697209a 0xa1234bc2990b1e 0xf4c3f58baf85b2)))) (q (q (q (w 0x20ac3d88a6507ae 0x17042738697106a 0x7d42f5858f0532 0x2e941b489670d2f) (w 0x1b5c4ae895712c2 0x1f9621b87e504ae 0x26c375906120e9 0x2e94826882a974b)) (q (w 0x1b5c4ab896703ea 0x2e9612b85eb0d1a 0x30262eb8239176d 0x52c369882312b2) (w 0x2e9438f414b82a2 0x10dc83980b70fca 0x3f4430147e5816e 0xfe41fa88f8974b))) (q (q (w 0x8a41408ba49947 0x215a5d2c2570dce 0x254457790430a1e 0x23a412b908f1fd6) (w 0x40644504aef8e26 0x2bbc09081c3184a 0x23a43738713202e 0x12a40d385308387)) (q (w 0x23e41668a85038e 0x1b2c3668a711dde 0xe7c5aa8f6d1712 0xa2a0d3c25703fe) (w 0xc243508307053a 0x69c4508efb03ce 0x95c373909506d2 0x17146fc429d91d2)))))) (q (q (q (q (q (w 0x1ec41048c8b053a 0x383c821883510ae 0x1b346e589511e1e 0x52c4b08edb1f8e) (w 0x381426685d70386 0x372c4a8414b9e1a 0x3f1c4b086cd1c1e 0x20cc29e81211fd6)) (q (w 0x52c3a6875514ca 0x175c7028f970842 0x23a412b85351882 0x52e04d86d712a6) (w 0x25645328f191c09 0x4b47e786d30e9a 0x52e36b814b118e 0x403c17e850f20d9))) (q (q (w 0x52c21b41c38e26 0x52e3f29073016e 0xdb41bb89db07a9 0xcc418483a3053b) (w 0x309409081e70f62 0xddc3bd45c58eae 0x2ebc1eb47e586da 0x138425049db87a6)) (q (w 0x3522250c64f07fa 0x193e763847f0c9e 0xdc61b8837d0ef5 0x31021bec4a30835) (w 0x2dc839814b0c56 0x361a0a5d0730672 0x2a1632e8ad30d8a 0x41ec4ed82751ead)))) (q (q (q (w 0x2522577c72d04eb 0x2dc0a58baf8dae 0x54403b9046816f 0x1464651414b8c62) (w 0x10fc3188c091b96 0x16942b14d0b9c0a 0x353e0378a3e9a93 0xf361b483cd15d5)) (q (w 0x2dc575c6d710f1 0x3a9205bc0b7112a 0x10a41958e251f6a 0x38ec3ce8757151a) (w 0x38c70788351056 0x215a195c1330642 0x309482188a10386 0x379c4ab862f11d2))) (q (q (w 0xcac4b08e2b0e9a 0x17ac36b894b075a 0x1b5c4b341c38266 0x11da0e1c1c31c4b) (w 0x310442b840b0a16 0x379c03081f112ae 0x38ac3a68ea502d2 0x252c4a883ad0c62)) (q (w 0x389409986d712a6 0x70e05b809b0386 0x73c005800902b5 0x3042828f830142) (w 0xe5461980af1916 0xbe44749071072e 0x41a429d415b8e2e 0x38ac1d1815b12ae))))) (q (w 0x1a40e988c710ae 0x3a940b48ebd00c2 0x20d4415875714ca 0x70c09983210a6a) (w 0xadc0b70dae 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,11438305440071300866067),(3,51509329287318229683830175380585627652),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(23,515044718053547161499015979150),(30,59243416400319521383055493),(37,12027664488512367419431),(40,126455716831369),(46,1035941177416278183),(60,62870046267194771252543621),(62,7859249834636969386117),(68,72845197011121893276901521),(71,386605299501656585157741767432309592686596),(76,5132021609105300274847721683320886),(77,16979255381),(90,67103020661321796974485639),(91,76473081297118850762326036),(103,207993875794555024665588318212),(106,15827698258648691277843),(112,5071174397523272421231499501068471),(113,1491011),(117,15301804117),(121,702645112807268373),(127,207993875794555023565875363844),(128,8191075032089131950227),(133,6936696433977102311557),(134,689132662241525788),(157,111225344837124888237309997),(158,212945636025492529259076435972),(165,72544072477963946053329031),(173,4204034874063456082392288105892543399469457428),(178,58492684702407144246499531251719020567),(184,117112082473111),(194,1026930677478531177),(195,75564874335441879278280851),(199,77380144848956864486310063),(201,11806208975238779346969),(203,11806335077677747380245),(211,23386847557382483340165125538522415162624828481686),(214,1040433780048076967),(216,8080394567646874599564),(225,42041521078739790999603624554019364884),(226,8227964015537009361036),(228,68010268423848631332905102),(237,76471974222227662677745689),(240,711654512695975969),(257,67102504287595721726804110),(271,56826646987983072070380302455355416580),(272,1071983720276877513),(278,116560313131092),(279,32040297616812779986280454),(282,257515709381282286892631638024),(287,810742502202318980),(288,7859218293494646087828),(289,1026919682631049351),(293,7261360160767892067384578992553988),(294,1324114368627269638),(305,1035923583082487942),(306,1035927981128999046),(308,1108003719927357575),(311,11806425149670294937632),(314,1000352270494138392211066626080),(315,307041168527758110209454997532),(319,12101532538946816909380),(322,14905541226988472623148),(324,108203546837467972772749385),(325,102266259734690),(330,5132043909859803312027723805991045),(331,71335183677961894102442152),(332,874055793956236134624525033559),(334,8194885795656482901275590302892061),(344,5132071145749814730407088525484096),(345,170427993677839),(349,128452426897000134244352014),(351,549703412597462412191520178318),(354,609136323133382041685091147919),(356,596759340149382546285063635079),(363,11806208974138261053457),(374,869296994543542434),(378,633901773564567400001813487778),(388,435607957628579607644684088881842938388500),(390,837769598330101906),(394,11437373169105750794247),(401,19647332212727234408218646),(405,21103948884452861031427615557324840980),(427,1891545932383084570),(433,1108009767241474203),(434,1013428127148531847),(435,626470506219336877185846263984),(440,14905446626656480772125),(446,1026935627428962436),(448,11806456674867552182297),(449,869298643609600157),(454,72845455238512379174199438),(457,131957435981998),(474,1720444882952609823),(479,7121303500597303713887),(486,7464553207365726276925015282130977),(487,26296534901074886576562205),(502,8560329696078257004680),(503,1108007568822427798),(505,887298196832829572),(506,896305396087570564),(507,950348591616016516),(508,124804368744580),(513,99135754586070623149162501),(514,11953940565911115702276),(524,954875284611965060),(525,1026932878649892996),(526,1026937276696404100),(527,71637415128354257066598598),(534,34155954870289456265691158),(535,2271773491464582780496249394085892),(536,12027736546106405347334),(537,12027736550504854511622),(539,105565196853312),(548,5132024103119856498693960484774045),(549,963883583378350214),(550,1035941177416278150),(551,1035945575865442438),(553,1720441034192199711),(575,15053020595190753755202),(577,923326993851793540),(579,572023680109625406),(580,932334193106534532),(582,13577312605488242360365),(583,986377388634980484),(584,71335183677961894102401192),(585,119860593524899),(592,129661463572743782413180940),(595,1080973873006977129),(607,13577312602189103489072),(608,15237582624165011775561),(621,110510113488912),(631,2271892346101135253292025345753104),(656,981902380739747986),(672,28412966809682178847457300),(673,122608969900183),(676,122060220711062),(679,1013428127551529110),(686,1139534415682609305),(687,108313439338637),(690,4685909893919564873760),(699,34154847921516098097430545),(701,2150173130585465956269840052797468),(703,1265568125979009046),(709,12986944727639021322271),(714,12986944721041146249247),(720,2555846082063747991168796903096350),(738,4828661272664297138799899743424592383853142036),(745,9445746397715132317841),(749,11806488200064943972400),(764,13208413748962578186278),(766,1076488417469587590),(770,1071984270166769830),(772,14295670931),(802,1139540463197888669),(803,12987070831177568067609),(804,125908376854661),(805,7268863929742976516229),(807,37272551695187691657453164375678201947836954255426),(808,279807395833728110513388732462),(810,500916249433740747871160036878566971506754),(819,1080994217999302828),(820,1135039063399170220),(823,13208377720715449131055),(829,13503521126143398363182),(834,131957436235982),(835,131957436235950),(836,131957436039342),(837,131407076245678),(839,14093884491596496093265),(840,14093884491596227657809),(843,21194349726482799244131405018734317929044195639321),(848,435607957344591207245609466478702083907604),(855,5132046386646723875508227581321378),(896,2251609936497483573855380341899308),(912,1751936540138848260),(913,11437553313091718209561),(914,1769950938648330244),(915,1787965337157812228),(916,4503148070054836992469201363058833),(917,1751958533056086060),(918,1823994134176776196),(919,1842008532686258180),(920,7748447747163028619411),(921,188574767759422),(922,423386197419933718),(923,3547445),(924,227052842434582),(925,21763099804354644795244548),(927,3318029),(929,3547409),(930,1769972931565568044),(932,886461786031288120993244373024),(933,122106193731489567728967709),(936,3449113),(938,3514649),(939,3547417),(940,3318043),(941,3350811),(943,3416349),(945,3514653),(946,3547421),(947,3468280650071825137689),(948,3547423),(950,1787985130246430726),(952,3350823),(953,14352044320389790793794),(954,14499618272979467206722),(955,1783483730447679532),(956,315820256148460409418912161107197832716433),(957,1819512527466643500),(958,1842030525603495980),(959,14942340130748496445506),(963,11252991316006586122306),(965,3416373),(966,3449141),(968,257520848017045989605989679112),(969,6936696435076882399379),(970,9335137995816191828137),(971,3449143),(974,3547447),(975,3252549),(977,12987079838376621506589),(978,1612345848116011055),(984,3547457),(985,3252551),(987,3252585),(988,3318085),(989,3318087),(990,3318109),(993,314470925933311835585707712529),(994,3481929),(995,3514697),(997,92368775725188),(998,1026900988382969956),(999,14610298737421724516418),(1000,900800198816596040),(1001,954843394345042004),(1002,864771401797632064),(1003,1134987379439861884),(1004,80273342496894),(1005,1040453574143418569),(1006,2793793),(1007,227055460081686),(1008,3449175),(1009,11806353092076257116189),(1010,14905446628856040898589),(1012,3468379716619243560980),(1013,1002834798742294250698641571865),(1014,1080944183911415920),(1016,12950091770787864870978),(1017,963850593599782998),(1022,3514721),(1023,819735405523927094),(1025,3383655),(1026,3449191),(1027,3481959),(1030,1035908187637710950),(1032,314466089898014497342797111321),(1034,12064675088394053337134),(1035,684627416702812184),(1040,3481969),(1041,810728206269186100),(1043,3023169),(1044,657604719426961424),(1046,3449209),(1047,8892375604550803497161),(1051,9445872508950864896200),(1052,572010484359241759),(1054,3416445),(1055,80273342496888),(1056,14130714927699797540944),(1057,4422080338314117699579800034803847),(1064,1080973868241920017),(1065,8892371098750474723463),(1070,11806488200064943775769),(1071,959377232421355654),(1076,4464580475937247166496),(1081,170982581846078),(1087,548888),(1088,119860593524856),(1096,933476915841682148304714473527),(1107,1031441426750316677),(1108,1396163717603188767),(1112,8264843959344669401113),(1115,65975060258871),(1120,1400689310483095607),(1126,118211795656857),(1132,14094852773211955454031),(1137,70126147164364328548991125),(1139,76171182140333495109787796),(1141,9076766473643772076103),(1143,9335097462319832539309),(1145,125908511531209),(1146,8560329705973257527462),(1148,8560329705973257527465),(1149,1720444884026662999),(1151,12986944727637813633041),(1153,9076798001593970114583),(1155,10330307299411780313096),(1157,609136625549358436973267959942),(1159,574474002033391393988452622470),(1162,3800421132488084480022),(1163,74357498236005667703144583),(1165,968391031162069127),(1167,74357498236005667703169159),(1169,72544293960492768682025108),(1175,210560637919254),(1183,1139514621720789020),(1191,5192923329040936208371049727074460),(1199,111230030337156604477898832),(1205,15053034108739421585474),(1206,9445872513900076630220),(1214,57430876234641815261855886),(1219,1062977070777917636),(1220,9445872508401713062036),(1228,93695846661227923003334678),(1233,70126147096801536703266948),(1234,8449424029661579591814),(1235,1031441426146336915),(1236,8892344063958369771656),(1238,15302557817),(1239,1153045210403168337),(1241,8486403092793753395252),(1242,11806208974138932191257),(1243,8855473082259450224692),(1244,1139543212245655740),(1245,77380144848956864553558185),(1246,8855464075059792781364),(1247,7932955736241568268438),(1248,1080989263351193705),(1250,1153060609002676412),(1252,8855464076159304409142),(1253,8560226109437798326425),(1254,1026930674324349033),(1261,1000352270494138392211066683424),(1271,11363487112520337170452),(1280,8892371098750475092164),(1288,9335137994716411928752),(1295,9076820505846399418518),(1301,83567179104280),(1302,1080990362527146057),(1307,1720444884026400827),(1309,74357498236005667501957255),(1311,59847953106111429574983815),(1313,9334903781686459678748),(1320,2398346975798534316054),(1321,1540287703718486089),(1322,8855473083358559150134),(1323,139105000063037),(1324,2892057),(1325,1720444882952577055),(1326,28412966809682178847457288),(1327,3579060201952221798408),(1328,633894217187804429766490316900),(1329,12618009843414641926169),(1330,3383639),(1331,3383607),(1332,18740379517029239962648584),(1333,154485544902678),(1334,2287643980713353723924),(1335,1400689309610598431),(1336,1071984270166614182),(1337,10330568524683647590420),(1338,1720444884228038718),(1339,1080990369707925609),(1340,138553766936697),(1341,837758051981418645),(1342,999917329071923353),(1343,3468379716618840883220),(1344,3468379716618840883208),(1345,28412966823192977729568785),(1346,9335137992516583399625),(1347,16846069908),(1348,1153060608667197588),(1349,1396163717401862175),(1350,3383679),(1351,609133602644441524198700105860),(1352,572008835561537558),(1353,5132071149981424160061994871103650),(1354,959382182841196677),(1355,8744567407048492089396),(1356,8744711522236567945300),(1357,140754468921580),(1358,10268180532),(1359,869299742987010207),(1360,117112082702489),(1361,725145517147291678),(1362,9335137994714801275044),(1363,1013428127618302111),(1364,10268639296),(1365,1589822351347335190),(1366,4685968444013859799072),(1367,38387564200849228897583136),(1368,1153045214363123871),(1369,8892375592454497796232),(1370,15200626076827186176032),(1371,981901280825409620),(1372,1445708813008764960),(1373,31435871731111196889497625),(1374,3416405),(1375,8707894651363880632489),(1376,10268180534),(1377,38387269025916952812716041),(1378,227055460081734),(1379,74357498236005668642955430),(1380,4169401060404111065105),(1381,1040449725517078678),(1382,12986944728738130296861),(1383,16913301625),(1384,12147228696),(1385,117112082899145),(1386,10268639284),(1387,999917328266420359),(1388,1720444882952658999),(1389,38387453479834795660148768),(1390,8486529217774857560160),(1391,117111478493317),(1392,4685765758937796493344),(1393,756693258352181276),(1394,117111747322004),(1395,122060220457095),(1396,1153054010859135136),(1397,98966248038424),(1398,756688860037677108),(1399,435582533445409067223243443053400539840516),(1400,125908377215124),(1401,1153060609002873020),(1402,689132665060360244),(1403,8855126288044705611828),(1404,262470492037476332793191841836),(1405,15238046525165885333598),(1406,7933005284632488460420),(1407,1153060609606557877),(1408,14430150804),(1409,1153060609606459549),(1410,9445872479810987868322),(1411,98966314598452),(1412,99517077856310),(1413,10268098612),(1414,1044947826982305928),(1415,8855464059666629992472),(1416,69218862391239811863486612),(1417,6641553030194527731764),(1418,4464580475937112850464),(1419,8301741982433502462088),(1420,1139534415481462938),(1421,1445725306958438462),(1422,3579091739247999451158),(1423,4685909891720205828118),(1424,1040445326731427912),(1425,4685765761687045324832),(1426,1044961022799683717),(1427,8523395679379461947524),(1428,1396185707835744294),(1429,1008928926440472731),(1430,554661822473859659052858130574),(1431,8560320698775009566884),(1432,9076816018191838306482),(1433,2271904730338006202848682145497134),(1434,4685896380920652816415),(1435,3137879),(1436,4685981958111276752969),(1437,11806488200064138477599),(1438,11806488217657465503775),(1439,3449161),(1440,257520848090832965900827885576),(1441,279805884528888644087987830792),(1442,257520848090832965900962103304),(1443,12987016787981436035104),(1444,572008833883758630),(1445,1139514621721690274),(1446,1540300898059345990),(1447,9224371956382669463709),(1448,9335097462319832735945),(1449,9335097462319832735908),(1450,1139514621251829917),(1451,194072325898302),(1452,549703412597448901392638066830),(1453,9224412492627606724791),(1454,3514711),(1455,2810167),(1456,210019539738718),(1457,572008834085085222),(1458,5132058759699407531524040141357188),(1459,138003005079700),(1460,1589806406750928928),(1461,29319919527907518889558048),(1462,106390158035981836829073433),(1463,12987016787981905764384),(1464,4685909894469454970912),(1465,12987016787982039646225),(1466,981897982156111924),(1467,6936818032816711508108),(1468,99136086640987943144570948),(1469,851279847053607069),(1470,279807698175895011507852148768),(1471,13023869734385554604100),(1472,12080971861),(1473,1481701871268839432),(1474,1481701871268823048),(1475,1860056469454905382),(1476,8523220018653901873302),(1477,1013423729102028959),(1478,756683907134595081),(1479,1265564827779727392),(1480,29319845686869884097691656),(1481,9335097462319832473764),(1482,609138438975003871652071530518),(1483,864776896871931929),(1484,27808430103891370167140360),(1485,72846488539946319787458735),(1486,111225861386506744799698991),(1487,475422778704764485921533329460),(1488,56829324605287432133439569433671221335),(1489,1044961022799618212),(1490,8855482117500010045603),(1491,19647332181193240051105812),(1492,11437274089914821238809),(1493,6715326459403781218327),(1494,10330505461644010881029),(1495,100067638714422),(1496,1080925489730412631),(1497,14295908373),(1498,106389641590200916993515552),(1499,8560320698775009263749),(1500,62870636653085369849487502),(1501,29319919505397767626555414),(1502,72845455256526777146785932),(1503,67102504256071074493677710),(1504,16912810037),(1505,125908376780933),(1506,693310805048222702762715193366),(1507,92365487071319),(1508,117659019255903),(1509,9224480046622218576019),(1510,959367336615452819),(1511,7859137221553789517971),(1512,39881383643390443131807643919503704200),(1513,4868332964281059952614886513688712),(1514,14295400517),(1515,69824827285535),(1516,8080520668986331078804),(1517,8191075032088595030158),(1518,1108007568553975958),(1519,1013428127551512736),(1520,118211795779732),(1521,1720444882482896927),(1522,99136086640974748803276808),(1523,72845455265533977341075592),(1524,1720444884228038750),(1525,3137895),(1526,105565935476894),(1527,9076811512392852299974),(1528,1040455223679312073),(1529,118210789040275),(1530,968374535333118072),(1531,314470321470415540720478142508),(1532,8781695141208258961583),(1533,4464580488032411901977),(1534,4685896380919645986838),(1535,1153045213423935648),(1536,76473265985268412507922581),(1537,9445818456958974943392),(1538,1153045214363574432),(1539,762648444787387580319506276372),(1540,8560329707623531487365),(1541,572004985794387999),(1542,626450254497965287935378170004),(1543,138552693194873),(1544,16913170553),(1545,633901773564567404400195633314),(1546,9076843046387410083975),(1547,1031441426146566297),(1548,99136086640974748669124625),(1549,8781690634858913120422),(1550,9445872500153832145056),(1551,1067447680156934276),(1552,1013430327111630998),(1553,14295474323),(1554,10330469431197724491796),(1555,62871559003799854343397511),(1556,8560329696077853819015),(1557,111225861422538290866479152),(1558,9076816013242291151026),(1559,71939277553794800009076881),(1560,8892371098750475092104),(1561,1139516821281816738),(1562,9076870068535266418886),(1563,4685909891719199383574),(1564,1130533264211607716),(1565,9445872506202756776100),(1566,1153054010859307215),(1567,125356406153316),(1568,15302295673),(1569,633901773896658357116426952914),(1570,8412616116501197168692),(1571,238048428613670),(1572,117112082432069),(1573,115461677079162465094197310),(1574,106389641527147772022104089),(1575,99136086640987943144554504),(1576,3579051193653321211912),(1577,1080994217999302821),(1578,4685909891719199383577),(1579,869296994543485073),(1580,14647012062339038109700),(1581,1720444883154198590),(1582,123314603042287727034376258),(1583,64079746868077093224218708),(1584,1130538760830238870),(1585,10330320812410021150725),(1586,1139531116677685405),(1587,968373436358566035),(1588,1396149973036507155),(1589,1085494517682479270),(1590,9445872475962495828130),(1591,14093884489946423025695),(1592,131957436039345),(1593,117112082702493),(1594,1004420928095117432),(1595,74356870952119471957000312),(1596,14942159953224739758086),(1597,233104988815454),(1598,13208440776058035019846),(1599,886430055307623966930042232936),(1600,981897982156210240),(1601,119860593524862),(1602,62871559003799854209179781),(1603,13577871053491706593360),(1604,6383334645262242160775),(1605,62870599741582824055120008),(1606,111225344855152483168288847),(1607,1396149973036556313),(1608,1387212600152334356),(1609,564565040962561218607280554141),(1610,515043811359123902082040602744),(1611,968361341193584760),(1612,210015244132399),(1613,1720444882952527919),(1614,106695636640247375703777288),(1615,58035376132517817715196052),(1616,9445872508951535780027),(1617,574474000446768720772995268740),(1618,1139542110049312935),(1619,1396146124343336982),(1620,108211847831768195266109472),(1621,3088665),(1622,1396149423549374502),(1623,9482765963555997745204),(1624,980480551227314684194674253890),(1625,9482446177196128600118),(1626,168797668150216573936684183442075429158916),(1627,1860056472676524126),(1628,5132046386947922168615372374401169),(1629,9445872479811256221844),(1630,9445872482560035291284),(1631,210015244607582),(1632,1720444882952659003),(1633,4464580457792821952520),(1634,62870599741582824055185553),(1635,14094897809208430420000),(1636,11806488233050628382752),(1637,108312969494662),(1638,99135754568056224505602065),(1639,42041622587348039348711604568429142166),(1640,75868987556423631027691686),(1641,118211795386437),(1642,1040449725718405270),(1643,76170185763930494244798588),(1644,3088713),(1645,74357461157846294518218887),(1646,968391031027835037),(1647,74356870862035935812698271),(1648,1720444883154100286),(1649,72845418376549429549342860),(1650,8892371093253319286929),(1651,65894390187793823386845316),(1652,15053047628335000698926),(1653,8892375605650314944687),(1654,981902380337037398),(1655,702630269400129597),(1656,8191322758107928494200),(1657,968389382095954055),(1658,1950094376940568608),(1659,35727322797486039980923081407970091016),(1660,19647332235236435579551764),(1661,1589840494832894014),(1662,9335115446478148223133),(1663,7933018794881413316728),(1664,227053312335894),(1665,10330505457795518857223),(1666,140754468692156),(1667,1010191112317737761732460847170),(1668,119860592836685),(1669,69823915650907827644735650),(1670,210022760964190),(1671,122060219670551),(1672,8892371093253386739848),(1673,1085487370991116408),(1674,9335137992516180377759),(1675,8486529173794392449040),(1676,4219216619733235869011128433573952),(1677,609133602644441514852582883474),(1678,12101951378659562012680),(1679,981897982156251301),(1680,8412697195593711812805),(1681,2941239),(1682,122408425186410819356295234),(1683,119688342092277903713206338),(1684,9445872504003733594313),(1685,4685936917165254303791),(1686,9076798001593969074199),(1687,29319919473846178935898120),(1688,959366236432547868),(1689,1080983771162443888),(1690,4685765761687045406742),(1691,7859209291242790887558),(1692,968391031363379333),(1693,1860056469454905366),(1694,1044949476249747589),(1695,13208337187765825708079),(1696,38386973832963681350451225),(1697,959382182505652371),(1698,38387564200831634563792928),(1699,76473450461726246408888477),(1700,9224385467181551575194),(1701,53198639737299335484866695),(1702,7895918079571503816727),(1703,59848063818106017361830023),(1704,871608923411475773052359835680),(1705,125356473090102),(1706,10330505461644010897415),(1707,7859159751647963676829),(1708,1396151622303997977),(1709,1067478469435760772),(1710,4427655474687265660953),(1711,421967749342159459622661945971799740268548),(1712,1612345848116158543),(1713,905303798645293176),(1714,7084310912915574169664),(1715,12101960385859286540356),(1716,7674638256168252850309),(1717,981899631557910648),(1718,3088737),(1719,1540282755446136863),(1720,12986944728737324933137),(1721,88859811269309688327757847),(1722,945859036502570463696186761310),(1723,9445746397715132653728),(1724,1035945575395221638),(1725,1035950524204638342),(1726,15302197369),(1727,16912810105),(1728,14228455545),(1729,1376381),(1730,1860056472676524094),(1731,1139548160853377249),(1732,1376341),(1733,1540300897387798553),(1734,188031454339142),(1735,1153060609606951141),(1736,1376309),(1737,108207716049339255087751238),(1738,12618608866696914198601),(1739,1697910392141512736),(1740,1080989266169765993),(1741,57430433512784046031290513),(1742,1860043277261791305),(1743,63778253305456582278062212),(1744,1035950523265114246),(1745,14093884491596093440062),(1746,1035937876733272169),(1747,1080956277666685031),(1748,1139548160047677613),(1749,1736872),(1750,12080971897),(1751,8892375604550803300525),(1752,138003609215111),(1753,819747499681521727),(1754,12986944724889504325663),(1755,1540340482491293783),(1756,1085497268072390820),(1757,188026622558295),(1758,824251101457080452),(1759,1108003720128938134),(1760,959366237707739270),(1761,12618392693914800414745),(1762,17614238560735380151456110419145769004),(1763,14430150852),(1764,1720444884026351671),(1765,125908377288905),(1766,227054990180374),(1767,1540287703248609302),(1768,77380144848956865694474416),(1769,141302345244840),(1770,197370860912702),(1771,77380587539278989488464020),(1772,4612122917624860639254),(1773,140752589545632),(1774,1540278906014588953),(1775,9224480049372071608498),(1776,5192893616968946864281896246386884),(1777,14295908485),(1778,10330415389651731947542),(1779,10330613566177009647636),(1780,1044962118283944007),(1781,1153060608667197636),(1782,11806208971389683367967),(1783,9445872513894774448283),(1784,12544222866020157857817),(1785,38387195238940657437827097),(1786,1153060607123431581),(1787,1540282755446136851),(1788,39881545964572134024485101500795969686),(1789,596758434119240263244606505128),(1790,1153060607123661005),(1791,1085497268072390852),(1792,1153054010859307209),(1793,117111478526085),(1794,1040457421293019305),(1795,1031442526463664276),(1796,8523301094991194112132),(1797,38388006954232195318456352),(1798,633901773527669425849033736345),(1799,206716307120201),(1800,959366236768223379),(1801,549711269803552101045015560334),(1802,118211795460249),(1803,1139548159779283125),(1804,9335137992517187010705),(1805,1013429776953188487),(1806,14430150789),(1807,9076883578784056991945),(1808,1396163717401862169),(1809,1396185707835744278),(1810,12080627833),(1811,1013428127551529120),(1812,111225344864159680946511889),(1813,1860034479021023257),(1814,1040449725517054102),(1815,122060220211335),(1816,1153060608667033757),(1817,1153060609606557853),(1818,10330415389101976133654),(1819,8744788132365077880980),(1820,1031441426750709908),(1821,1697904892972556313),(1822,1135039063399170237),(1823,15680241429891399680048),(1824,1040449724912705683),(1825,1720444884026400823),(1826,11806488200064943783967),(1827,626467786025566774630070681732),(1828,1108003719927685270),(1829,2398355985748178763798),(1830,12986944727638753157151),(1831,12986944728738600050713),(1832,1396185707164459033),(1833,14093884491596093202487),(1834,1108007568553951367),(1835,1080994217999245484),(1836,999917328669073543),(1837,170434436251703),(1838,74357461301979076927676551),(1839,9335137996365948010660),(1840,574473397570472581674774593668),(1841,58492969210743569005132254251194064921),(1842,140752588628049),(1843,9335137999112780685444),(1844,38387453493361538668937248),(1845,10330505461644010897425),(1846,188029843783767),(1847,14093884482798926438455),(1848,14093884491596093464663),(1849,72845344589573134576918664),(1850,1540300898059345942),(1851,118211795853513),(1852,12987016787982039588881),(1853,235851553103894),(1854,74357129229057803783684231),(1855,1400689310684733502),(1856,1445725305213296671),(1857,7084369478402964529287),(1858,140754468626620),(1859,20605184100368234344513846969725632540),(1860,75564874335441879613825181),(1861,572004985794191385),(1862,1585381974309847072),(1863,27649843304),(1864,6124994650490130194503),(1865,9335137996365679403184),(1866,633901773527669405504108732564),(1867,1153060606586691772),(1868,12102005421855090458632),(1869,1153045213155164305),(1870,12618036865012607426579),(1871,5132011709816189466968577182711956),(1872,13208364209366677250121),(1873,207264250781766),(1874,10330568524683177787400),(1875,1153060609002479789),(1876,15301853305),(1877,7859258840735571787910),(1878,1396163716931960851),(1879,2064612),(1880,117658348167263),(1881,15301845112),(1882,1080989268317249641),(1883,80273342496869),(1884,154485075001366),(1885,125359358943328),(1886,1540300897387995167),(1887,15302656096),(1888,16912416869),(1889,9445818456959444689056),(1890,1040455223410417811),(1891,1720444884026613847),(1892,76471790025011701868167220),(1893,1013429776952729733),(1894,9445872513900076433581),(1895,124808865546388),(1896,1585320401457225760),(1897,572010483352567839),(1898,30830043577577798159613956),(1899,8486529194685113376822),(1900,12876304794493026664514),(1901,8855477612800871088297),(1902,16912416821),(1903,15301804085),(1904,1724914395572043808),(1905,8892402627796626940069),(1906,111225344864159682557190192),(1907,17614096576439607659686152916426702852),(1908,71939646596761015184359593),(1909,125354527105048),(1910,122060220588179),(1912,1153045213625196697),(1913,1153045214363517087),(1914,14905446628856175190060),(1915,116010960257179),(1916,3468379734761185419284),(1917,864795044384989340),(1918,74357498236005668642668679),(1919,8560329705974398263431),(1920,119687567288493311217205314),(1921,13503521126143398363185),(1922,959381083329708165),(1923,1035953267077488745),(1924,981897982156128310),(1925,1035947774888738918),(1926,1071983720276615337),(1927,963883583378350217),(1928,9076870068535266394247),(1929,8523332621290513662121),(1930,15827545123067422515222),(1931,99135754595085519656919108),(1933,1153045213625196689),(1934,1860034478551121945),(1935,954875284611965077),(1936,549705528586604144961552375943),(1937,7342691439533838475398),(1938,176480139853886),(1939,4685896368825487982624),(1940,207262103035942),(1941,1697926886091186270),(1942,15089914069593136472110),(1943,38387453493357689371549721),(1944,2535563670948496279326200072478766),(1946,11806353092076257017881),(1947,4686017992406525075550),(1948,1085493417432424617),(1949,13577744987886713667688),(1950,15237506058024617959497),(1951,119860593524904),(1952,4685981958111478079561),(1953,34154847921514998585786385),(1954,702645111263600673),(1955,1035941177416278159),(1956,119988581118654520838250505),(1957,1720444883556900943),(1958,18610672720312785016853349397329739785),(1959,2292174757820739162940200808988716),(1960,111225344864159681416372293),(1961,15089828501747556081668),(1962,1040457421158686884),(1963,14905446628856040955950),(1964,8892344063958369771673),(1965,9335137994714465509540),(1966,6973414252596089569312),(1967,37783396443433098956726304),(1968,1040457421158785193),(1969,53199193144132843315757192),(1970,1085469776657326242),(1971,10330568523584068886553),(1972,6420241645857945133211),(1973,626450254129021398712042291345),(1974,860288145685758111),(1975,92369244831796),(1976,59848285192545700758487175),(1977,981897982155915292),(1978,12987016787982039916561),(1979,9445872504003733766317),(1980,12102005421855090442248),(1981,1062975419631083653),(1982,77380144857960215047700649),(1983,5192886172401683367290121199845428),(1984,1720444884227702831),(1985,8302039248048468779060),(1986,72846525433434467273851046),(1987,9335137992517187395744),(1989,9445872508951535845545),(1990,633884543714959929812338901016),(1991,99135754550044025355288644),(1992,633898145016045481903791554720),(1993,824246153117728888),(1994,74357793388417197140197542),(1995,9335097462319832473769),(1996,12987016787981905371153),(1997,716156463525953656),(1998,74357830281905344559308966),(1999,1013429776952729720),(2000,1013432525396369528),(2001,6235688627930359955576),(2002,8892344073304957091960),(2003,648584323548848153),(2004,62870636594528677679530000),(2005,1139548160853319905),(2006,9335137994716478775460),(2007,9445872502350774812829),(2008,574473397570472579475550011524),(2009,9076843046387410321519),(2012,55012803184930330922893340),(2013,1661864000788758560),(2014,9334903780586948034588),(2015,139104060465340),(2017,1013428127618293917),(2018,8194407950801318875095517702299680),(2020,711638568166678583),(2021,1153054010859167904),(2022,19647332235236435579535368),(2023,10330568530181138620436),(2025,11806425149670294814737),(2026,77379554427030319830114424),(2027,4169401061503622692881),(2029,63475281888991090264642704572471238721),(2030,5192923328738667706840363667005588),(2031,1139536611148849264),(2032,5192923329040936284919597666394232),(2033,5192923329040936284932243392372892),(2034,115457101755155197461012511),(2035,633901771793504325790174822560),(2037,4888635188480499354405059534512278),(2038,65977208004695),(2039,99135754568056224639754248),(2040,38386604798997516255436820),(2041,74357498236005668106084518),(2042,9445872508948784201890),(2043,1013416030306050078),(2044,6862963503626974257287),(2045,1080989262948409417),(2046,8560320698774204096645),(2047,1040457421494231173),(2048,12080578645),(2049,67704531911908040614010953),(2050,12952993844),(2051,8486529193585601749044),(2052,5192893603971370791764669741924511),(2053,106115020161078),(2054,140754468757692),(2055,9445872508947844579485),(2056,72846562344937562890952873),(2057,8892407130847169839230),(2058,77380144830928721678827695),(2061,9445818463007429484711),(2062,5192905997880718380563311133212847),(2063,1724948482781536326),(2064,139104060399804),(2065,1035953270701367401),(2066,1860056471401144375),(2067,5132071149981424160061995609325730),(2068,549700692145365843807275499662),(2069,1153045213625311391),(2070,1153045213558153375),(2071,433311053604868139712348897324),(2072,1153060609606852813),(2073,77379554395491928366112820),(2074,9445872513900076630225),(2076,68010120926460533521105029),(2077,911162256478245234053829091376),(2078,1000352269977598010409617891360),(2079,9335083938325132976273),(2080,70125372315538792245166215),(2081,10330505479785952739345),(2082,1130507972356915350),(2083,4868352778877511753253117848780935),(2084,8302016732800721494136),(2085,767607452374289978878517755911),(2086,1022608598670481767612419940439),(2087,15089945617330784911409),(2088,33551454927356013437829124),(2089,1697874653382623252),(2090,8486529178192438960152),(2091,1035953272043544681),(2092,8855464061865653248028),(2093,1080990366486700137),(2094,8855198339041673674776),(2095,8855473093254163800136),(2096,314468507860311677441769938964),(2097,55314997791391183054864436),(2098,6752319066331931508788),(2099,1013431975841890449),(2100,810701265616691252),(2101,1589788262325731348),(2102,77380144830941916288123055),(2103,9334957790799275229214),(2104,633901771793504325789705044113),(2105,1474728),(2106,76471199463488965147525192),(2108,103367843486942514710650889),(2111,7859159740101682143365),(2113,1040457422299799716),(2114,512564606734553706001419346056),(2115,9335083949870810767524),(2116,64383048337723666600181892),(2117,1540297049768648726),(2118,4685909894469454659606),(2120,9335183021915317543032),(2125,1049465718112714805)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715844,get4 s2715844 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715844 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19fc68f8c331a09 0x1c5417d8f7f0cfa 0x25842eb8fad0822 0x1b4c7078c411d92) (w 0x341647485eb0de6 0x254c682815b12cd 0x56e0e1809b0dae 0x47268fc7172065)) (q (w 0x14cc36285191c66 0x3bbe20587171b96 0x38e478cc1071045 0x2e5430286bf087e) (w 0x1c2c0f4866b1142 0x9143ab884902d2 0x14ec39a87e716ba 0x3ffc777895720d2))) (q (q (w 0x70c0998c410bae 0x2544318809b12a6 0x259c0ad80b70dae 0x1e4a0adcdad0dae) (w 0x41c41f41c3820e 0x94c12c8c0d0f27 0x175c7cb8c090c0a 0x14f4511866b0842)) (q (w 0x24740e986e10e1a 0x212c84d88bb11ba 0xeb43cd879d16ba 0x56c7118fcf184a) (w 0x267405b813302d2 0x26c0ad89f302b6 0x299c711899c9e67 0x2dc0998f330e9a)))) (q (q (q (w 0x4cc3ef4f3382b6 0x3e2619083489eff 0xdcc188828f07ad 0x56c7998a4c851f) (w 0x3ed67118a4c9e67 0x163c7bf4fb794ce 0x199482480ca9f83 0x1c0c54f86ed054a)) (q (w 0x247438b90710e0e 0x288c31582729f8f 0x6b47e8c6e10456 0xda41ca83850622) (w 0x1e74425870e9fb3 0xe8c46e8e210b3a 0x247438b90711f8e 0x7340bd80d49f8f))) (q (q (w 0x161454f80af1daa 0x299c7bf88dd0652 0xaa43c4878f1ece 0xe546198fd91176) (w 0x21ac17c8fc7072e 0xc8407185eb123a 0x5a40e9816b00c2 0x18c03380690266)) (q (w 0x73206ac13302d6 0x175c5a980190312 0x14ec51186830b0a 0x1ec37082cf107e) (w 0x2bc138826d00de 0xbe48388c331fb2 0x144a7e3c717123a 0x2d4c2e88605098e))))) (q (q (q (q (w 0x16142108fe10bae 0x794541853d1446 0x22ec138826d0dc2 0x3f9c1cb83df1fb2) (w 0x23745518fc710d6 0xca475e83a3048a 0x1e2c5338a651c42 0x114406a874f0e9a)) (q (w 0x24742db83cb0266 0xee471540d58e2e 0x76c0b4906f0e9a 0x4cc2db80d513be) (w 0x3da40e640d58796 0x76e26384c5059e 0xb7431287b70f09 0x1a6418882a90522))) (q (q (w 0x8ac33586890d3a 0x18142ec8789103a 0x19343338fc104e6 0x40842288631087e) (w 0x29140ed80150a22 0x3f9c04b84d70e2a 0x2a454f80c10192 0xbe441f82591912)) (q (w 0x23741cb907f0386 0x7cc0ef88bb10d6 0x5a403081d303d2 0xf2c09985eb02d6) (w 0x285404d89f3123a 0x3f043a641db81aa 0x293406a8a1503b6 0x258c05b815b1e66)))) (q (q (q (w 0x56c4a140b782b6 0x39bc44c40b7816e 0x21e436b889481ab 0x106a05bc0b702b7) (w 0x128c26185131d96 0x94c80788a283b7 0x18121efc22504ae 0x1aac35282731e1e)) (q (w 0x14f631785d11f0e 0x6b469084c70c15 0x17441cf84a303b6 0x90c22541db9d2a) (w 0x17447c28f870a7a 0x76c29842438c5e 0xe2c36186c50dda 0x76e2e88e95206a))) (q (q (w 0x3b6a29ec0150895 0x69a312c8a31df6 0x24743158c091f26 0x37e2355c98111ba) (w 0x175c702890f00b6 0x188434c47858c56 0x1aae36b86aa8f6f 0x181c30184cd0a79)) (q (w 0x1bb429881ad0822 0x175c35d86c50dde 0x7fc3c2453d8c56 0x2bc44b788ab119e) (w 0x1b242964a839312 0x37e6317900f19d6 0x2e82737c6d71429 0x343636186c71a1a)))))) (q (q (q (q (q (w 0x1a2476783071741 0x3bec24084a90742 0x1c0c37f896d0546 0x2d8468643079a1a) (w 0x288a5b0ca65151a 0x14f43814ba18dae 0x228c44e86251a16 0x189631585d71eee)) (q (w 0x1c0a685ce6d1c09 0x3ddc228853d0d56 0x2e84312862b0bae 0x2dc07280f10dc2) (w 0x372c29e46ab8a6a 0x150c0d34d0d8d8a 0x25bc47e88cf1c0a 0x18943558a830c56))) (q (q (w 0x3ddc686870301e2 0x2bc429a862b0bae 0x2dc07286e11742 0x9cc28b8e36834f) (w 0x13341608c15002a 0x38147868edb121e 0x150e31585d70dce 0x69c2a18e8b12d1)) (q (w 0x40c41c581ad15e2 0x189468687030dfe 0x2e842eb862b1eee 0x3c407285350dc2) (w 0x1b5c45d41a7816e 0x124c6fc8f088717 0x7fc68a82430b4a 0x1bfc32e8703073e)))) (q (q (q (w 0x145c2da4543950e 0x2ba4635852d03fe 0x1b8446a46259c02 0x26722a1c5350a86) (w 0x18942a186d71d16 0xf7c1c58d470a6a 0x2dc07880e5034e 0x82470c41a79cde)) (q (w 0x5400c83f28717 0xf7e20b84110926 0x348400c83f70a61 0x150e2498015001e) (w 0x27ca0d3c1a720e5 0x26c0d386258dae 0x41343158988834f 0x322c7ee46ab84ae))) (q (q (w 0x212446e8fdb03f6 0x1fac26d8b5d1d16 0x139c26e89df0efe 0x170413a886b09ae) (w 0x1e9c3fa8b731da2 0x267452286ab03ea 0x28e44e1891d1176 0x163c2f586d71302)) (q (w 0x2a0e12b904c8d57 0x1b5c48e8df91175 0x3c407286ab0692 0x3a520d3c1a7016e) (w 0x7d443446ab83f6 0x69e0d38d909743 0x1892541c62f1505 0x119a0d3c09b034e))))) (q (q (q (q (w 0x23e25eac4d717aa 0x11941fd84211d9e 0xfec7674c6b88ce 0xfc214890f08c6) (w 0x31ac270847f0e5e 0x52c42f4c6b8a6a 0x4c40b08aee8297 0x3b9a0b0c0e901ea)) (q (w 0xff6233846507fa 0x274382841b16cd 0x303414a8923036e 0x73a04ec1ff16aa) (w 0x5b40908e9f058a 0x18c45d2814a852b 0xb161f885388297 0x14b421f86c911f1))) (q (q (w 0x40e21f8c63110be 0x1ca40e68f930306 0x7fc48e80af05c6 0x5b247cc3c504f2) (w 0x1f243d8875702c2 0x7c4275806907fa 0x27430e88f910d6 0x23740ff87851446)) (q (w 0x16142cc859d0b36 0x28e407480f50a6a 0xfc44ef8a451386 0x39407888bb123a) (w 0x16941ef853282c3 0x38143c2890f088a 0x7fc76f85d70c56 0x22ec48e83f10a6a)))) (q (q (q (w 0x29721fec0e501e2 0x9d247cc0630852 0x77447c872d1d02 0x5841fe88dd025a) (w 0x267452283f113be 0x260451c89c3123a 0x3a407a80e50dae 0x36440d3871f016e)) (q (w 0x58404d862482c3 0x5843898e6e82c3 0x1a8c3824161834e 0x1b247ce860316aa) (w 0x2bbe29683fd8d8a 0x95c36b891d1176 0x2625b3c62f0dce 0x1afc1fe885903f6))) (q (q (w 0x18bc4b7852d1ae2 0x1b5c4c0409991da 0x1c7c07880e516ce 0x364404d86250b6e) (w 0x58605b81a702c2 0x1c0c74a86631a19 0x10120d3c645042a 0xce44a143fd8f6a)) (q (w 0x1b5c322c9810c4b 0x12844ac416182c2 0x1f3c3c2819b0332 0x31e4393820913b6) (w 0x2574034806310ae 0x3bc07381e7129a 0x118a0ccc95112c2 0x14dc7a989591a0e))))))) (q (q (q (q (q (q (w 0x664635816d0c56 0x39429a85850b32 0x39c0f3894d12ba 0x1f1c4a8896101de) (w 0xc1c3328f6c8333 0x2d84685896d0dfe 0x299454684c10332 0x20ac41987b10eae)) (q (w 0x25447078621106a 0x23a407282570296 0x254c4a58e8b118e 0x249c4b088a10136) (w 0x5844b18949016e 0x249c7f18c40860f 0xc1e0b08963060e 0x7fc373878503b5))) (q (q (w 0x7143668b8883b7 0x1bfc25484ad0a62 0x3e0c6858b61013a 0x20ac53281db0b0a) (w 0x95c1f889511c1e 0x26c4a988e90a6a 0x2dc072892712c2 0x252c74588c71292)) (q (w 0x76e183816112c6 0x76c250cdf9069d 0x254c05b80e5060e 0x5844a4809b11d2) (w 0x383c2738d9683b7 0x1a5c0cd8b6c860f 0x249c12b86310532 0x25744b0830712a2)))) (q (q (q (w 0x31020cdc1f50b1e 0x1fd42e084d7129e 0x249c0fa858f1506 0x252405b88a10336) (w 0x252c0ed895712c6 0x1b1471c419b82c2 0x1a5c1b48c410e06 0x2dc07282570c62)) (q (w 0x26c4a9894912ba 0x7d44b0830712a2 0x36b40b089630b1e 0x76c4ab89631296) (w 0x3940cd84a102c2 0x26c4748953016e 0x1f920cdc1611292 0x31e432789db0ce6))) (q (q (w 0x256429d81311ea6 0x130441081991a16 0x1ec43ab8a65151a 0x20d441588331062) (w 0x52c4a88e0f0c42 0x231c4a6895d01ca 0x26c4a989611d16 0x52e49380ef03ce)) (q (w 0x1ca46b4806f20c5 0x215c17180af1916 0x3940b381f117aa 0x59e13c81ff11d2) (w 0x13e428281830a85 0x215c0578c8b039a 0x25440ff806100d2 0x2741e28167052a))))) (q (q (q (q (w 0x95c0ff86e70f0a 0x39447483f112a2 0x9e40e28cce82cf 0x27425584a90d9a) (w 0x3e0c68585330a5a 0x29943e381670b0a 0x20d441588330eae 0xfc44a88e0f0c42)) (q (w 0x231c47480e50a6a 0x26c4a989611d16 0x1c7c1a7814b1142 0x258c4a58949016e) (w 0x23e204ec19b02c2 0x136465a814b8262 0x2db476887a320ea 0x26c37987f50b82))) (q (q (w 0x59e07781f50b1e 0x17ac0b38a83124d 0x25244a6895d016e 0x2743468caf12c6) (w 0x59e0b0894b0336 0x39412b862f15dd 0x228449386e7016e 0x254c0cd809d02ce)) (q (w 0x5844a4809b11d2 0x252419c8926813b 0x2760b0809d02cf 0x2d3a0b0c7f51d19) (w 0x39d20ccc6ed0a2e 0x3e947ea419b8266 0x76e7c4809c838b 0x69e1cb8717034d)))) (q (q (q (w 0x163c09987332115 0x5b483f8fa6852b 0x3b5401f8043107e 0x23740fe81c30e6a) (w 0x1d3414a83b70772 0xc8407181331f82 0x14d40d38a150b1e 0x26c4f983970bd6)) (q (w 0x39436b88bb1286 0x3d4078809d03b6 0x1c0a021c0b701d2 0x22ec1cb81a7950e) (w 0x10c38a86d713e6 0x2dc072809b01e2 0x1c5c0d3404383b6 0x20aa0d3c09b12a6))) (q (q (w 0x2bc462042959c56 0x256214cce0f12a2 0x193432886ff0a7a 0x1c242e884d70f6e) (w 0x254c29a85850b32 0xa541d989510136 0x347c1ca8c330552 0x3dfc105859b034e)) (q (w 0x29944108ebd118e 0x1c5c14c882b1062 0x254c19080e301ca 0x69e4b0809b11d2) (w 0x1afc28c89171045 0x175c71c8fff048a 0x2544620860d0e6a 0x20aa14ace0f0dd6)))))) (q (q (q (q (q (w 0x255c83482951f82 0x4cc0728961034e 0x90a0d3c09b12a6 0x1bb40d68d871f56) (w 0x3f9c5ba8395070a 0x231c700820b1a2a 0x38ac75e85850746 0x23a429a8a651efe)) (q (w 0x18bc17d8e930e2a 0x17ac68290748487 0x90c4ab429592a6 0x1a3414a882b1f82) (w 0x258c493809b034e 0x2dc04e81db0086 0x2760f88e6a8087 0x118a05bc3c120e1))) (q (q (w 0x1b5c52241a79892 0x90e36b89de83b7 0xa5602186d71499 0x38c49483150e75) (w 0x12860998baa87e3 0x193e7078d6d1899 0x10e021829512cd 0x3f2328c5990a75)) (q (w 0x8443f87210e8e 0x1c860fd8f6a81fb 0x3b442e087a31961 0x56e021815a8e6b) (w 0x1c441228de91699 0x299c5328a8d1652 0x36423a3c3ad0b1e 0x17323c2c15b067a)))) (q (q (q (w 0x3b2c2a1807909a6 0x14cc2098035082e 0x215203cc52d0a2e 0x167446548f985b6) (w 0x245e2c2855d1342 0x1e140ad83211615 0x253e20b8c408f0b 0x353a541c1110a66)) (q (w 0x128c22f85130842 0x114405a85cd09ae 0x2a40614a8787f6 0x2d86318904695df) (w 0xf4418882d11fa1 0x3c825b3c7b10e6e 0x1814139851305c6 0x18ac84380b50b9a))) (q (q (w 0x288c2c2866b0bae 0x8ac3708ad90e1a 0x2d9c42583cb0622 0x260412c8a4d075a) (w 0x1bb428b8d48816b 0x3241ab8f9f02f6 0x1dac43587450152 0x93416882db05b2)) (q (w 0x1ea459483d10556 0x1e243c5878d14ce 0x291451c85eb016a 0x29344c083ad007e) (w 0x1f9c75e88dd16c2 0x9641d6837516ce 0x293441f89811176 0x43c0bb81750dae))))) (q (q (q (q (w 0x56c07281030222 0xf3a05ac3cb068e 0x21ac46e88bb05b6 0xd5e10b8205041e) (w 0xd5c0bc807f1f45 0x146436b8a451302 0x1e141a380b50a5a 0x30205ac3cb02b6)) (q (w 0x4dc54843578156 0x3e8446e83cf8772 0x15742ea8dfd0b0a 0x26744c082190e2e) (w 0x56c3c286d7149a 0x376c1ef40b5816a 0xcc3ea87171312 0x145c28c853302f2))) (q (q (w 0x1c5c1a34a918a5a 0x305431f85dd1512 0x5e4548807300ea 0x14b436486bf0a66) (w 0x2a2636b899c8c7f 0x2a1c1af8ef70a55 0x363405481c9039e 0x3f4a0e4cd4f0842)) (q (w 0x1f1c0e4885703d6 0x20ac41987b114ca 0x25447078621106a 0xd1c12c896116c2) (w 0x444411810f02ee 0x231c1d683cb0206 0x259c4b189491816 0x8140ad809b021a)))) (q (q (q (w 0x259c0ad8c0b118e 0x1b474841779292 0x1ccc29f80ab04be 0xee409b8c330a26) (w 0x383446387031b96 0x2dd47c186ed0a2e 0x17546ed8dfd0b0a 0x252c58987170aba)) (q (w 0x40c088882302ee 0x259c474815b0a6a 0x5de3c280b51292 0xcc1e58e831045) (w 0x231c10281790c7e 0x14644158a651d7a 0x5dc29685330532 0x259c4b189611292))) (q (q (w 0x2d60ad8785016a 0x29420bbc6d7107d 0x260445d88dd06ea 0x43c0bb81430dae) (w 0x72609081030222 0x13ac69a83cd07a9 0x20843d3861d05b6 0x299c4ef8a2310d6)) (q (w 0xeb420b80790f32 0x260441f8fb510be 0x1b5c48e8a4d148a 0x48429a815d040a) (w 0x14b428c86c50a66 0x5203cc15b0392 0x39ea0aec4a3098e 0x3ed446e879b0b3a)))))))) (q (q (q (q (q (q (q (w 0x50c36b8a4d1302 0x4840ad878500f2 0x2ff446e4079816a 0x245c36b8a4d1302) (w 0x4440bb81c98286 0x262214cc1210206 0x267441f8717082e 0x14b428c85330dae)) (q (w 0x1e1403c82990392 0x1e605a812102b6 0x4fc0a18a831045 0x5c20e4cc0b118e) (w 0x376c6fe8b750a2e 0x252c58987170baa 0x259c4b189490392 0x1e140ad80b500f2))) (q (q (w 0x1e4737895680f3 0xfdc1f9852a80f3 0x3c00c8493016b 0x376c41b8503002a) (w 0x5c63898ae90baa 0x7264c0833d1285 0xf4c3d38a671516 0x237445d83b106ea)) (q (w 0x74c36b8a4d133a 0x5c410782050432 0x33a214cc15b00f2 0x197c80443478efa) (w 0xd7e38187070dde 0x2c1a14cc2991cdd 0x5c410288c71816 0x255c0b88b1302b6)))) (q (q (q (w 0x56c03c829912ce 0xa6620d852a80f3 0x26c03c822d13e5 0x18cc4c38e3880f3) (w 0x14aa1e6c6570816 0x3c477c463f8a2e 0x1df60788a7e8cbf 0x1e1632b86271bf5)) (q (w 0x1df21afc1fd06bd 0x3c543cd477d825a 0x73a3ccc1371c42 0x2bc84281c71656) (w 0x261e3698976922f 0x26264b3833f128d 0x2502541c6d31325 0x22a2543c961067e))) (q (q (w 0x1a44ef4a8b94ce 0x145c3674a9190d6 0x2c1e11382290926 0x14c2068c0d10ecd) (w 0x3c00a83f7023a 0x19841ef84930032 0x1e661dc87989627 0xf7a595cb8308c9)) (q (w 0x2d866c78f8b0dda 0x5c25b3c0190239 0x3c5b34b6d8432 0x376c41b85030a86) (w 0xe5c1f08ae90baa 0x1b142954b6796da 0x16740ea877c96db 0x14c40728c068efb))))) (q (q (q (q (w 0x3e1c26886b49707 0x30cc7fa4ba589ee 0x2f5636b89569757 0x3e5c7b2818f0515) (w 0x18d432b86c30dde 0xbec0c78c3297fb 0x301e0f28e6a831f 0x2cd2624c6d31219)) (q (w 0x5d42964b358b3a 0x5d610285b50a2e 0x2d8214ccde30531 0xfdc2954c6b97fa) (w 0x123c03683569917 0x32be10c8dda86af 0x1a0c12f84450c15 0x32c6516905e84bf))) (q (q (w 0x333e2e5820b0b69 0x472674c4f10b95 0x1b1414c4d0581ae 0x1c1c381865d1a0f) (w 0xf842ea4b6796ce 0x343638190351a17 0x14ac6fe8d0b1d2d 0x2d9c68686c50532)) (q (w 0x342e27b902a96cf 0x343681a8dfd1a0d 0x1c1c38185dd16d9 0xf7c5898dea9a3f) (w 0x348624983f69627 0x19243629031002a 0xf7c589852b1846 0x34d67538c6c9627)))) (q (q (q (w 0x26be52e89af1655 0xba1afc39706bd 0x2232595c27905d6 0x1db26a3c8b503d2) (w 0x3ca439a8a53056a 0xeb40f781390e22 0x251c5e4889f1a76 0x2a345328535127a)) (q (w 0x1db641987fd1056 0x137c6a4c5730b85 0x5e428c8d9e9b1b 0xfca0bccadf0a5a) (w 0x5e42998143027e 0x7a444e413f95be 0x7e409f489d90ea 0x12ec40a84309b23))) (q (q (w 0xc945a685f3056a 0x39d41d681390e22 0xddc16b42b58b1e 0x10c666384ef15f2) (w 0x22cc25dc10f027d 0x78c0f7888b11aa 0x13be48681d303ea 0x299c5328a8d0569)) (q (w 0x3b443d18430902b 0x20cc3d887fd0b82 0x163c5468cc1106a 0x365e1c88dac8863) (w 0xd046d64de995e6 0x35f46f4892a9bd7 0x30ec18e85309bd3 0x1ff474686b4863b)))))) (q (q (q (q (q (w 0x1bac58a883305a2 0x183480e8da49877 0xf7c0f786811876 0x34d418e889f0816) (w 0x195c47289271bea 0x1bb436286c30d76 0x163c57983691b1e 0x369261dc6d7128e)) (q (w 0x1784210840b0c02 0x20b4375860d16e2 0x16fc55687f90cd6 0x30ec6f44aad8b1e) (w 0xbac1454b719afa 0x2dc65b889369877 0x21326fcc1e914e5 0x11ba706c86f03da))) (q (q (w 0x1dfa70cc0871cda 0xf5c4ed86951d8e 0x227c6fa8dac8d2b 0x365c4954e2183de) (w 0x38de49f8fbc9b2f 0x262c70cc40b1c31 0x2dcc01083f09cdf 0x1ff40b68df91bee)) (q (w 0x20cc3ce875714ca 0xc842c788351056 0x1a4458f43f18266 0x1bac29d8b5d1092) (w 0x2504183813307e2 0x1a4680583f18b1e 0x37d444f834110ee 0x251c5b886d7124e)))) (q (q (q (w 0x2de05b8fae963f 0x11ba5b6cb6d0e05 0x1b5c54e4db79b6e 0x227c05b88549bef) (w 0x77c0f481f3118a 0x2de0e988e510ee 0x2da73ac25f0029 0x2c7c6cb8d7d1bee)) (q (w 0x2dc44a040b79256 0x24c426b8e18963f 0x249a6cbc3070b82 0x24c470cc6d7182e) (w 0x3d3a73dc58f060e 0x33042e087a305b2 0x1ec454687fd07ae 0x330641a882b1066))) (q (q (w 0x369c49d825d0d2d 0x24a466086eb0c1a 0x2d2c44f82a907e2 0x39ec43b8dad1bea) (w 0x239449e89470b1e 0x2dc6be8b71125a 0x2dc7108b1f06d2 0x227c3f587e48d2f)) (q (w 0x1a545ce8df517d2 0x1374347892710ee 0x3b442e086d71b2e 0x1ec449e892d060e) (w 0x20ac5468a65106a 0x3dd442a88311042 0x163c37588330ffa 0x97c79f4cc19c42))))) (q (q (q (q (w 0x31b435d86ed1b82 0x175c47287031bae 0x2d4436b89271baf 0x175c2f09083053e) (w 0x369c253893b0816 0x2c7c4a38cc10c1a 0x2dc46be80b70d2e 0xb6477a40b7926e)) (q (w 0x3cd214fc3d707a6 0x1a5e0f78b150e96 0x1d2e83c8c63043d 0x10c41d78c9b1e69) (w 0x3b442e08cc70e96 0x1a344a38bc90f46 0x1ec449e892d0a6a 0x2a3453288350eae))) (q (q (w 0x7bc41987fd1056 0x5bc00f819c963f 0x2dc63b2875701de 0x322271c4e31a91) (w 0x25c036801509f6 0x6dc0e181830f96 0x1b608781b30216 0x7ec6428c270f95)) (q (w 0x2dc1e5871e8217 0x3b642c041b38b6e 0x5e66dd8178984f 0x2542491c9230e09) (w 0x231c45088e91b22 0x321665f8a4098c7 0x407a5cdc2eb1735 0x163c2e08cc70966)))) (q (q (q (w 0x299454688d8997f 0x23662c78cbf0fea 0x56a65fc0910835 0x32dc49d8cc18666) (w 0x365c43b83f11252 0x29943fe8b7310aa 0x35f4375882b1066 0x250429a8bc9128e)) (q (w 0x16dc05b892b0e2a 0x305c56f8e4687e3 0x1a440ad4cc78816 0x24ec2eb8cc710ee) (w 0x251c1f8860d1b4e 0x14d45e483071262 0x2dc49587151282 0x24a21f8cd7d0b6e))) (q (q (w 0x2fa4099893b1982 0x21546cb88770a76 0x299454687fd16e6 0x251c6be882b1066) (w 0x1c544a085351792 0x42a348c5b7016e 0x2e5479f809f098e 0x3ff447781b7118a)) (q (w 0x1afc28c851716a2 0x2b441f48133079e 0x24ec2988ecf07ce 0x18346d381192016) (w 0x1a4436b86eb124e 0x251c1f8889f072e 0x2f2418389310816 0x24ac38a89410a6a))))))) (q (q (q (q (q (q (w 0x27e6be85b7016e 0x189c2eb82971ae9 0xae433d410b8cae 0x39bc42d42978e16) (w 0xfc6087853287cf 0x129c49d85d7198d 0x37ac49546918c1a 0x2e5638a894096e7)) (q (w 0x370a660c5b7016e 0x398c49d815b0666 0x299429a88771792 0x20cc3fe87c71056) (w 0x24ac5b986eb1982 0x2e565ca892a96e7 0x2da660c10f02f1 0x3cfa663c5b7172a))) (q (q (w 0x21c6db850109ea 0x35d620581ed10aa 0x18fc6ba8cc1113d 0x24c420589471792) (w 0x35d60e9853511ca 0x364628084f51905 0x20ac5328b731ae9 0x35d604f8d7d0dd6)) (q (w 0x22fc6cbc40b07e1 0x3cec5774db793c6 0x370e0f488769b77 0x14ec00a81212109) (w 0x1c8428b83c105ce 0x56c57d4deb8a62 0x1f2c0388deb0232 0x21540e1903f20fe)))) (q (q (q (w 0x77c0f98397118a 0x74c4728877113e 0x331c4a3840b14ca 0x35f45b98dc31262) (w 0x27c375882b1aea 0xb9c314868695f7 0x10e40648471185e 0x320c3ec80b100e2)) (q (w 0x70c6c8903f20fe 0x7cc1cb819910da 0x163c7588899117e 0x24c42058afb0b0a) (w 0x2dc29a87151b86 0x27c0e98d7d0b6e 0x2bee4958d7516e6 0x1afc28b8e7507ed))) (q (q (w 0x70c08c8531181a 0x23bc7fe889f118a 0x7a40ef8b510722 0x102c43b85d702b6) (w 0x369c25386911276 0x74c2db80b70e2a 0x2bec49588e50c1a 0x42a04fcd7d013e)) (q (w 0x24a4529893b066e 0x2a34532876d128e 0x1c7c0af887f1056 0x16dc05b85c109ae) (w 0x65404f83cb1afa 0x2f2437588330ffa 0x15a42df476d8a6a 0x1db44984afb8b0e))))) (q (q (q (q (w 0x20a427687ec8edb 0x1084237808700ea 0x305c4d185390c66 0x170426b8adf1b96) (w 0x20cc3fe882b14ca 0x2bd203ac9a70816 0xf3411580e513de 0x102c1e5871f154a)) (q (w 0x26c3b680750b1e 0x27c6be85b7016e 0x21e37588350e6e 0x24ec56c8b090215) (w 0x189c5cd410b928e 0x21b4519810f0e42 0x195c45f892511c2 0x35f4529810a8edb))) (q (q (w 0x2dc1e5871f14ca 0x27c4158a8d0b6e 0x20cc3fe85c109ae 0x14d45e489310dd6) (w 0x2c26346871e93df 0x246445c81f90975 0x163c6db48db91b6 0x21c4f7845100ea)) (q (w 0x21da03ac6eb1afa 0x1d43758941163e 0x16dc05b8b09013e 0x1812043c09f0796) (w 0x1f2c49d862704c2 0x27be498864914a6 0x1b2c2eb80510661 0x178435984710d7a)))) (q (q (q (w 0x2f3c4f7840b0c66 0xe8c33581210842 0x316c763853b0a72 0x66c74388c51252) (w 0x195c4a388d91d16 0x24f443b8941113e 0x27c6be809b0de6 0x135c53282c5151a)) (q (w 0x31cc362870480a3 0x1d402849ef873a 0x16fc4158ed1010e 0x1bac41987fd0b82) (w 0x1a340d9809e80a3 0x3652028cbc700a2 0xbac036839d0f0a 0x1bac4158a651afa))) (q (q (w 0x2bc0e9813f1262 0x227c472810f0e42 0x21540f188c503de 0x1c7c04f805103ee) (w 0x27c1e585b7016e 0x141c27d8c8280eb 0x21da043c76d10da 0x27c02881f500ea)) (q (w 0x3b3c35685e080eb 0x117c03083fb0192 0x109c05782eb08ca 0x66408780870e42) (w 0x36dc45f892510da 0x161429a86571d62 0x16dc05b871f0b1e 0x20cc3e383cb1afa)))))) (q (q (q (q (q (w 0x7bc0f181d30dd6 0x1d42dd809f03ee 0x1440fa887700a2 0x302c5854051813e) (w 0x37ea03ac8c50dae 0x21e32b8db9062e 0x19f45958ee30515 0x1bb41ef80b109f6)) (q (w 0x80404387050dde 0x175c2f084111b72 0x1d1c58540878cae 0x21520d9c7f50dae) (w 0x6cc2e084e9010e 0x18342288da500ea 0x251c6be805111ca 0x1d604f889f03de))) (q (q (w 0x24c41e686d715d9 0x1d66be809b00ea 0x21e60586d71edd 0x115429c8b370215) (w 0x1b2085c5c109ae 0x2bc1758491073a 0x7dc42a872104f2 0x2b8c46281b30216)) (q (w 0x27c4a38931010e 0x175c2f5819511ca 0x1d40878af11b4a 0x35f4028860d0cae) (w 0x1b46d3869080db 0x32d2036c0511afa 0x1b9c55685690ae6 0x2a0409881331252)))) (q (q (q (w 0x2b0c6d280ef0bae 0x24f4496845120c2 0x38e203ac1f511b2 0x2a942f086c90636) (w 0x249c03a89310816 0x21dc44f89470dae 0x144306809f0de6 0x1d66be865700da)) (q (w 0x21e6d289ef02b5 0x45c08c839f047d 0x17843618ecf0e0a 0x1d4043840b154a) (w 0x1443068d7d0cae 0x16dc05b871f00da 0x14d45e4809f0796 0x1b636b898880a3))) (q (q (w 0x317203ac6d712c1 0x21e2e085bf0ad2 0x1c4204fc3411881 0xd0c46340b78776) (w 0x6ce1a189668217 0x3daa11fc0510dae 0x2a0a175c10f198a 0x1b5c585409f813e)) (q (w 0x230c660889a8923 0x12ec4b745bb919e 0x1a4619e88ed1146 0x22aa356c34312c1) (w 0xbae47e886105d6 0x24644ee8af7027d 0x1db61a18950827f 0x1db40bc834311d1))))) (q (q (q (q (w 0x1f941d4826e82f3 0x1e163bf826f853e 0x13740bc811312ba 0x57c43f809b027e) (w 0x13b41a18856827f 0x42c09f82010d5a 0x3b442e0805115f6 0x4fe36989d48217)) (q (w 0x259a0bcc33d12dd 0x2a3436b834315b2 0x27c37580511056 0x12ec45248c38922) (w 0x12ee478898b1196 0x1b61e7806d1341 0x1421e7c7151375 0xd0c21b89bb868a))) (q (q (w 0x1b24f7c1ef00a2 0x22444b3406d83c6 0x3a8c1a189b30c56 0x1bac0288df70dae) (w 0x224624884511186 0x26ce4b483351295 0xf3c4c5840b1395 0x11da4e5c6350cae)) (q (w 0x27742058a818c6e 0x2542556c15f20ba 0xf9c1a08ac38dae 0x170426b882b14ca) (w 0x230c37588330ffa 0x22c54043e79122 0x13b41f34a818816 0x2a0444889cb155a)))) (q (q (q (w 0x20cc3fe85c109ae 0xf9e02888c30dd6 0x2ab634682b513c5 0x2a2c55686d70215) (w 0x170426b8a8107ce 0x20d43ce87b100a2 0x1ff44158a8d14ca 0x224446186eb1066)) (q (w 0x2ab44e5410b93de 0x233a1f3c0511502 0x218410682eb1ade 0x2a0445583e710a2) (w 0x83602885c109ae 0x26ec25d82b51b6d 0x8340e9868d00da 0x1ff446188910216))) (q (q (w 0x20ac5328a8d1066 0x1b637588350f3a 0x140431f84f51ee5 0x22ac427840b1502) (w 0x50c1288d4e856b 0x130c04881010912 0xb8c5e880c1098a 0x21840428721015e)) (q (w 0x43c57888fd05d6 0xd1425d81f7056a 0x74c0368d6f0b76 0x1442db810b041a) (w 0x2a3453288350f3a 0x1bac41987fd1056 0x5e2036c8911186 0x1442e084d71502))))))))) (q (q (q (q (q (q (q (q (w 0x230c37588330ffa 0x16ea085c06d1122 0x2b040f181ef0d22 0x2244036810b03a6) (w 0x144375882b14ca 0x25fc19a896080db 0x50e19a896e8217 0x5e6320864312bd)) (q (w 0xa7a106c6d311a9 0x9420242eb8fca 0x1baa1f3c46508be 0x13d41f644bb9ada) (w 0x16ee3648b5087db 0x8fa320c4e30f09 0x373a036c06d0b1e 0x4cc6f2423f8266))) (q (q (w 0x1a6424f8c268d23 0x3d4074872e90a3 0x170422b853e90c3 0x32d2448cd8d1e02) (w 0x3b4429f84b30ad2 0x3522259c5c10b7e 0x1ac2598f0109ca 0x1c9c392873d1122)) (q (w 0x170a035c02101ce 0x208441987fd10a2 0x1b5c51544b39062 0xcfc71244e580da) (w 0x299429d858f1342 0x139409986eb1056 0x30cc65c44e580a2 0x18e41af8e0d0112)))) (q (q (q (w 0x1cf643a81d30e2a 0x1bac4158a8d01a9 0x3aa206ac06d09ca 0x299474e89e31622) (w 0x1dd424a901290a3 0x14317876b0c0a 0x91421088511466 0x37d4756871f1bba)) (q (w 0x1b5c4b380ff073a 0x16142c685870332 0x84035853b117e 0x39452088e1062a) (w 0x4cc6f3819b02da 0x2a2c3fe80d503ea 0x20cc3ce875714ca 0xf2c37588351056))) (q (q (w 0x1bcc19080e309ca 0x1602885b70136 0x21ec028833510f1 0x1ae36b806d000a) (w 0x35631b840b08e1 0x1b5c4a483391295 0x256a07fc00500a2 0x20c3f643158dae)) (q (w 0x39b406a447180ee 0x1dfc64d869689cb 0x20d43d88afb0862 0x20ac53282c5151a) (w 0x1bac41987fd1da2 0x4044224443191b2 0x23a43798959152e 0x3b1c33586d312c2))))) (q (q (q (q (w 0x18e421888a11d0e 0x16fc2e084d712c2 0x26c54688d91292 0x254474588c70de6) (w 0x20cc3fe8ed11b3a 0x1bac4158a65058a 0x321436b89671e56 0x20ac546800500a2)) (q (w 0xc5403580ff0dd6 0x389207fc06d02b6 0x25a207fc0ff0b1e 0xcfc02842c5867e) (w 0xb14028444981fe 0x14234bc0ff000a 0x1a5e07f8697066a 0x4641ce8b11130d))) (q (q (w 0x3674218896f1146 0x2a346428005130a 0x3fc34b86eb1056 0x26145f4806b00a2) (w 0x1bac4158a8d066a 0x1a5e07f800500a2 0x2cba428c3351309 0x163c42848918c6e)) (q (w 0x3fc00280510d2e 0x2bec3a584308d2f 0x299441a875711b2 0x1ff476885c11056) (w 0x2062218c6eb1066 0xae433d84510fd6 0x46462d8ec70132 0x10c44518e871bea)))) (q (q (q (w 0x14404d86f312fe 0x1a5c4bc897b01fe 0x299474588c911b2 0x16fc2e0882b151a) (w 0x1bac41987fd1da2 0x144c2844912d2 0x2e743f2409980d6 0x1fac6fa868f1146)) (q (w 0x1a3427386950e3e 0x20842e08ed10132 0x1ec45328a8d0ffa 0x20d441588331062) (w 0x11244b488d90dd6 0x3fc03585b7130a 0x266002897b0d2e 0x1404c858f1309))) (q (q (w 0x10c63698a1a8133 0x14407f83350131 0x26419a80e28133 0x25e204cc05101fe) (w 0x1bac0ad882b196e 0x2a7c7f3833f1966 0x26143ff858f1912 0x232442c907f0386)) (q (w 0x23b44b488a31486 0x1403680510de6 0x77c0f481f503a6 0x16035809903e6) (w 0x74c0448a531315 0x32243548cfc8113 0x41c3ea8d651a32 0x2247b5900f022e)))))) (q (q (q (q (q (w 0x1bac17e882b14ca 0x2294465885b1336 0x74c028833911e2 0x7cc0ef81e903ea) (w 0x226002806b0132 0x22419c8f371341 0x1ac04c81f500a2 0xce44d04089800a)) (q (w 0xce44ca40ff8b1e 0x1440ad80ff0112 0x1ac04c81f500da 0x1440028335000a) (w 0x220c2058f8c800b 0x1bcc38a89bb20aa 0x186430886150bd6 0x1d2035c051000a))) (q (q (w 0x18fc00a406d8c2a 0x44427984ff0faa 0xf344e589a70816 0x1ac43e89931316) (w 0x1864308805100da 0x56c446406b800a 0x1ae03589bb00db 0x269c2058e0908e5)) (q (w 0x262c03acc090116 0x183430d86211326 0x1ac21b408991e2 0x304c0c78b6080d7) (w 0x23a48038a9712a2 0x184430a860d0de6 0x14436b87150c32 0x416c002815f0086)))) (q (q (q (w 0x1ac0af8043000a 0x1ac0af8043062a 0x18844b7406b886e 0x128c2f0409992fe) (w 0x88c03a40ff894a 0x18844a8418fa106 0x23a44de896100ea 0x2a0203ac3150dae)) (q (w 0x25442c7881502c2 0x1b5c4a4900712ce 0x18542f5806b00a2 0x58657580050c32) (w 0x17043f084551699 0x1d1c56c87f5108a 0x259c4ad858f20ea 0x26c34686d71292))) (q (q (w 0x58403580050c1a 0x1440b0806d00ea 0x259a036c0050c1a 0x1ac36b89491be6) (w 0x57c021831500da 0x102c552406b80da 0x1b61a182371106 0x1b403ac3431115)) (q (w 0x1430c861100a2 0x58619f899280db 0x102c1e6c33f1315 0x1440b082371eb6) (w 0x1430c86110893 0x184461b8a2688ab 0x37cc4f144a38266 0x128c11b8f5b0816))))) (q (q (q (q (w 0x1154002861900a2 0x3d6a251c06b00da 0x3b5c4b782370816 0x1442f586190946) (w 0x1aa251c06b000a 0xcfc4ca467b95a2 0x1b4c22e84488d1f 0x1d343fa816d0b82)) (q (w 0x4cc002858f1f82 0x1a564c489a08893 0x19ec162830f0892 0x2232162c06b00a2) (w 0x1b4c03a44498686 0x11243ca805100eb 0x19ee251806b00a2 0x1a5e0998c371465))) (q (q (w 0x31543698795144d 0x25da34bc0510d2e 0x1a5c4bc86d30f2a 0x14425182c50cf6) (w 0xcfc4cd42c580d6 0x266a33dc6150947 0x19ec34740898112 0x1a5e36981608cf7)) (q (w 0x18841e646a980a2 0x19ec11b90830946 0x1402886a9079b 0x2702251c2c500d6) (w 0x1441a18b0f18aa 0x185444946a9800a 0x17c429f4747911a 0x2f1239cca650e72)))) (q (q (q (w 0x4cc39c874b8e9a 0x1b2420586151762 0x8dc44883430e8e 0x1ce600280511962) (w 0x1d2e0998f7f0e95 0x1ce43a5858f1465 0x224436483430e8e 0x8dc0028cb10816)) (q (w 0x224a39cc0510d52 0xd0c441474b8686 0x278a3f0c74b0c42 0x1f8462a8a490c42) (w 0x1aa411b87392106 0x25ba354c00500a2 0x27247b086210816 0x128c3548a5512fe))) (q (q (w 0x14028806b058a 0xb16811800480d7 0x128e00286191585 0x2b4c31f84f31901) (w 0x1aa62058a81068a 0xf3c718850d03c1 0x1aa443e873d0e2a 0x128c20585e10d92)) (q (w 0x195c002860d062a 0x38c20f0c051058a 0x262c45584a38e2a 0x26542518d468d53) (w 0x38c4286884e8947 0x1de239cc715079e 0x232c42d82fd0a1a 0x1864354840b0e72))))))) (q (q (q (q (q (q (w 0x7a40ef81f30946 0xb1432b81e102be 0x1430680510a6a 0x115434741e183a6) (w 0x786035805103c2 0x2b440ad8345086d 0x1a5a162c1e100a2 0xb140af80430f2a)) (q (w 0x35e20f0c05103c2 0x14341c6847500ae 0x415c82a8d170116 0x365c56140578c1a) (w 0x18645758051056a 0x7dc02b81ef062a 0x1403581d303ea 0x15e0f0853500a2))) (q (q (w 0x14402b806d0891 0x15e03581e103ea 0x3ba4210901f15b1 0x163c67e82830cfe) (w 0x3e5c36b89671142 0x310432b8fdf0bae 0x1a34002860d00a2 0x1ac0f08baf03de)) (q (w 0x187c459406d80ae 0x1b43ca8074856b 0x1440f081f500ae 0x16ec569405780d6) (w 0x11cc261844f002a 0x102c0458a810c7e 0x14433d905a80db 0x56a0f0c057000a)))) (q (q (q (w 0x784028809f0d2e 0x22ac31088b8813f 0x56c1a28088858b 0x1440f0809f079a) (w 0x1d1a044c057000a 0x183453b8cb100da 0x13bc30d88da813f 0x7860f181ef1d6a)) (q (w 0x1b5c356862118c5 0x63c3f082c5021e 0x78c0f7860d03c2 0x1ac04481f5013e) (w 0x14d4028800500ae 0x8dc84187e083c3 0x27c0f0815b161e 0x1ac02b808903ea))) (q (q (w 0x15e00280510a6a 0x1ae4ca86191315 0x3c00a83f90bc1 0x37f4263801907be) (w 0x1c541e786b1106e 0x10da044c65705f6 0x15c02883350672 0x34d4172906c83c3)) (q (w 0xcf419a815a871b 0x10de19e815a879f 0x3102224c00f07ed 0x115602b8051066a) (w 0x128e519861913c5 0x13be4ad861912a1 0x143644686191105 0x16ee00286d709dd))))) (q (q (q (q (w 0x1b2c35e82670661 0x3a2c4638f6d20ca 0x178471286d710f2 0x1b47bd8f39154a) (w 0x183429a85bb0816 0x195c0f08057000a 0x14434684551fbe 0x10dc02b8051066a)) (q (w 0x15c19a805100ae 0x18544ca41e180a2 0xcd482d42679336 0x78402b800500a2) (w 0x266c30d8992800b 0x63c11b815a83c3 0xf3c002418fa106 0x24dc002c05100ae))) (q (q (w 0x1bb480a85b480a3 0x15e57f82e90416 0xf3e02887131bd1 0xf7c2818b8316e9) (w 0xb442c28ba50ba2 0x1cdc54685db15b2 0x20d441581d30f62 0xda41d686eb10d2)) (q (w 0x1b1437687130e0e 0x251c49486571b0e 0x361c3628dcb1b4a 0xf3c0288d7d0cae) (w 0xb440e98ba4886f 0x1c4c1d685db10d2 0x24a437588350f62 0x10dc4a3831d07be)))) (q (q (q (w 0x1bb46e58da5079e 0x1c1c6c383690d8a 0x35f432b80510e26 0x36b4199892a879f) (w 0xaf435a4437879e 0x34d47b690450d02 0x3a9c47288c51b7a 0x2f8c20b83df09ee)) (q (w 0x251c36286ed063a 0x35f432b89b91f56 0x36b4375882b151a 0x1c4c1e78da5086e) (w 0x3fdc495431d80a2 0x102c3198de088ab 0x3bcc79f45bb8cae 0x21dc74588c51a16))) (q (q (w 0xcdc5428713128e 0x14242dd84371882 0xf3c0288713063a 0xa244a3431d8a6a) (w 0x10de10485d0879f 0x20ac40183cf1281 0xc7425389310dd6 0x16ee63c87e4879f)) (q (w 0x35f21e7c3cf1275 0x173a2edc3cf1c32 0x2fa46c5858508aa 0x2a345328941128e) (w 0x1c5c6d386eb1056 0x21dc00289371256 0x1c14648892688ab 0x1b243628c010bce)))))) (q (q (q (q (q (w 0x8245c5461b81ca 0x19846158f3f11f2 0x23144a3861b0c9a 0x2bc431f80e51f9e) (w 0x11546be840b1b96 0x20c43ab87371042 0x176c43b86eb106a 0xf3c00289371282)) (q (w 0x1a7a18ec31d1b4e 0x20c44108f2b1cca 0x14c23643cf8cda 0x2bd444c445588ee) (w 0xc7618e893a8bb7 0x23a230dc0051d75 0x5844ac468f867e 0xc740b0c6d70da6))) (q (q (w 0x23546058ea88d2f 0x289a354c171040a 0x1b4c3548a211ca6 0x1bac4158a8d0c36) (w 0x34ea354ceeb0d2e 0x46c40b4739826e 0x38046bd8f588e7b 0x1d1c21c81748e8f)) (q (w 0x5c43898e011eb2 0x1aa42488eea82eb 0x415c0ba90548923 0x14d430d849114ee) (w 0x26643864175863a 0x1e7409983ad1c76 0x12464158a8d106a 0x2982201c0670805)))) (q (q (q (w 0x1c4c5428509205a 0x25dc19a8c3e8d53 0x1bac75484910da6 0x1d1e34b8175063a) (w 0x1aa446a8e8b1e0d 0x1d1c56e861120ae 0x1aa60ba8697000a 0x79c6128c7905d5)) (q (w 0x109c74e824a8e8f 0x1b5c6a989588497 0x1bac75484910da6 0x1a5c0ba86a914ee) (w 0x3f7c6358faa82eb 0x18dc03646978d1a 0x1a5e38986968d53 0x1a5c4e9806d1111))) (q (q (w 0x1b6306809f0c32 0x1b5c444834312ad 0x1ab204fc005063a 0x1bac41588030512) (w 0x1de63368f3c8d5b 0x1aa40d986ad0ed9 0x14d4002806d0dae 0xc740ba809f0d2e)) (q (w 0x372c36488908367 0x20ac3bc88988d53 0x1aa444188930dd6 0x1a5c0d98879046e) (w 0x14d403686d7013e 0x1b60ba831d000a 0x264436b833f12ad 0xcd44ba409f800a))))) (q (q (q (q (w 0x255c50c84910367 0x1404f86eb0dae 0x3d6c11b8bd48d5b 0x186450989d30816) (w 0x1ab600286ad0c2a 0x1db677782390d51 0x26cc19f83391291 0x1fae36b842717f6)) (q (w 0x262c40ac2370d51 0x1db44a848199296 0x1b5c3f58819067e 0x5d403686ad02be) (w 0x19ec3b647eb863a 0x57c3f582671962 0x5d403686ad0d2e 0x299411f4267863a))) (q (q (w 0x8fc4288966847f 0x259a11fc6eb1056 0x254233dc9e3102a 0x19ea0a1caf10286) (w 0x142c06a423f847e 0x22aa33dc95110ae 0x19ec11b81190d52 0x5a4210806103e2)) (q (w 0x3946e68c2502d6 0x17d429b8cb68cf7 0x19b43bc81430cf6 0x1b5c11f84910216) (w 0x20d441587571006 0x5d435686970dd6 0x42e0368267063a 0x1fb411fce1b08ed)))) (q (q (q (w 0x18fc28c823908e2 0x32c42058dcb0d52 0x1a5c085860d0c2a 0xc740ba806d0d5a) (w 0x256a085c43100db 0xc7444686d70686 0xcd44bc417580da 0xcfc18a42678266)) (q (w 0x1d1a18ac31d00da 0x1b45194471a096 0xcd471189788923 0x124436b895b04ce) (w 0x265437588350f3a 0x1b418e8175062a 0x203403b823e82eb 0x1aa431f85190472))) (q (q (w 0x1a5c658840b1b96 0x28340ba860d0216 0x1b6002831d00da 0x42e1d3836d10d1) (w 0x5d65948d73064d 0x247a11fc3ad1c55 0x99e36486bf0c62 0xc563828c53063d)) (q (w 0xc764628dbd1711 0x124663c8bad0e59 0x1b9c18082610b89 0x29cc09389290922) (w 0x227c01f81e7184a 0x24f46e089311282 0x14de08c80e50eae 0x12a438245c590ee)))))))) (q (q (q (q (q (w 0x387c2498b4a8cf7 0x145c1a68cbb19d6 0x14b412086bf0d92 0x1c4c753862d150a) (w 0xa1c1418d348c5b 0x5860b08d7c8d53 0xe32356c33f11e1 0x1db631887130a12)) (q (w 0x3c3c3f5c31704e5 0x3d9433f84f70c0a 0x21d41c6cd35071a 0x6b431787030686) (w 0x20563898ea70d52 0x3e74550887518d9 0x205435d86c30d8a 0x3a9c35481ad0c5e))) (q (q (w 0x18bc1c648158e26 0x1c4c75386a9035a 0x8a448788ec871b 0x1aec301484f8026) (w 0xe3433f8703201a 0xeb40ba438d9a6a 0x310403a8d7c82eb 0x22fc0f3847080eb)) (q (w 0xc8407181331482 0x20ac11f8ea888e3 0x58603a81610dd6 0x261a428c1270921) (w 0x35f46208161066a 0x230e36988b282c3 0x214661288510fc9 0x25bc4bd84910ef5)))) (q (q (q (w 0xddc16a833501c6 0x21a41ea8131024e 0x1ec40f38c250216 0x42e37588350eae) (w 0x99c2068343102d 0x103629685330a32 0x13c4638831b04e5 0x96403b84750c0a)) (q (w 0x21d440b876d087e 0x103408981090236 0x3fcc583440d8c62 0x99c203885f044a) (w 0x14cc35f86c50d92 0x1e2133c6310a5a 0x205440bc06d000a 0x3ad430d806d0a6a))) (q (q (w 0x23f240ac161030a 0x6b41c6890d0c3e 0x57c0218ea70d52 0x3ad43898185102a) (w 0x183430d806d0a6a 0xfd4618404382c2 0x214c42f810302e6 0x23946cc871315d2)) (q (w 0x10fc69b417395be 0x18b435b82bd0c0a 0x142469a80570cfe 0x5cc3898ae91c02) (w 0x15e30688e51b32 0x310402b8c490ed9 0x186c021853502c2 0x8fc4e0417380da))))) (q (q (q (q (w 0x79c0728a730e9a 0x5cc82c833f03c2 0x15c20682670232 0x3104021853502c2) (w 0x27220f0c06d0c36 0x15c0b981e1066a 0x186c0b080431882 0xc7a021c06d0a6a)) (q (w 0x58638280578bbe 0x6ca0b9c00517a9 0x1bac4158a19047e 0x284c31083431112) (w 0x14404f81730f2a 0x1b4021800513a6 0x19843318dd6800b 0x24ac38b83910e0e))) (q (q (w 0x1b40218005102e 0x5ce20b85e6813f 0x23941f9825f1695 0x145c20b83df02c2) (w 0x1afc36286cd0a32 0x175c0898aa10a66 0x195c80d8cd08367 0x7862eb8fab0c4e)) (q (w 0x205c0d983210699 0x1b4021809f0796 0x18c21489ae84bf 0x23e463c82090262) (w 0xf5c4ed88c50612 0x3a2c373830104ba 0x251c494894103ce 0x24f44968877113e)))) (q (w 0x1bac41a87570f62 0x10c0d981e1094e 0xe741b4825f00da 0x1404f88171696) (w 0x3c3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,9335061424724975231063),(3,51509329287318229683830175380585627652),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(23,515044718053547161499015979150),(30,59243416400319521383055493),(33,1139536064345481303),(37,12027664488512367419431),(40,9335061424722827747415),(43,71637304308265030409142420),(46,1035941177416278183),(53,8486403099393105141824),(54,1139537163857109079),(58,15301812248),(60,1139537711398125655),(62,7859249834636969386117),(67,8276094662233603991441753449431069),(68,626470506219354892134044410025),(71,386605299501656585157741767432309592686596),(76,8855337975369738035254),(77,16979255381),(78,10330505479785952755729),(79,76472417304412988140871744),(90,959355790870757508),(91,14093884489946221633567),(103,207993875794555024665588318212),(104,28412155085388391460806675),(106,69218862422772157221511304),(112,5071174397523272421231499501068471),(113,1491011),(117,15301804117),(121,702645112807268373),(126,25388475337673277540737030),(127,1044961022799651021),(128,8191075032089131950227),(133,149674302784542617488418604303914995223474873246621716),(134,689132662241525788),(157,111225344837124888237309997),(158,212945636025492529259076435972),(159,125357748330568),(161,69218862247102626239266868),(165,3468379739159299039239),(173,1139537711398584407),(174,1076480171736342663),(176,626473226191624431674183794836),(178,58492684702407144246499531251719020567),(179,106114952118324),(184,1139543211977121952),(185,8707894651364685676677),(186,767611685090609855399134158894),(187,80273342496821),(188,1657456611449176144),(194,1026930677478531177),(195,75564874335441879278280851),(199,626467786099367271071049130071),(201,11806208975238779346969),(203,11806335077677747380245),(204,9335052420825128099997),(205,12618144956902162227225),(211,812153048819403040219745271816),(214,1040433780048076967),(216,8080394567646874599564),(217,76473081517828773917294745),(225,7859159740101816459411),(226,633898146196763212205050273912),(228,10268639286),(237,16107044917),(240,42540427842169941805717766817480106057),(257,67102504287595721726804110),(262,125354929758238),(271,56826646987983072070380302455355416580),(272,1071983720276877513),(278,116560313131092),(279,32040297616812779986280454),(282,257515709381282286892631638024),(287,15237582609869884022809),(288,7859218293494646087828),(289,13422362677),(293,487341176037229325557815686541472459440132),(294,1324114368627269638),(303,76472417304412988140871735),(305,1035923583082487942),(306,1035927981128999046),(308,1108003719927357575),(311,1000352269977598010409147957277),(314,1000352270494138392211066626080),(315,307041168527758110209454997532),(319,12101532538946816909380),(322,14905541226988472623148),(324,108203546837467972772749385),(325,102266259734690),(327,96725429056282854917668884),(330,76473081297118850762317849),(331,945896811412502722554310017087),(332,1026937827123364040),(334,8194885795656482901275590302892061),(335,1000352269977598010409483690016),(344,5132071145749814730407088525484096),(345,170427993677839),(346,8412417925680925843484),(349,128452426897000134244352014),(351,549703412597462412191520178318),(354,8855337961076086874140),(356,596759340149382546285063635079),(363,11806208974138261053457),(373,8194885795656482901271741005561885),(374,869296994543542434),(378,633901773564567400001813487778),(387,4464621025928227135520),(390,837769598330101906),(394,5132068672287477118409156400136340),(398,69822218392812764749922334),(401,19647332212727234408218646),(405,21103948884452861031427615557324840980),(419,277332120402588641210264829996),(427,36391186522030295863961056291794813060),(431,77380587593311188155621533),(433,1108009767241474203),(434,1013428127148531847),(435,626470506219336877185846263984),(440,14905446626656480772125),(446,1026935627428962436),(448,11806456674867552182297),(449,869298643609600157),(453,9335137992517187002513),(457,131957435981998),(474,1720444882952609823),(479,7121303500597303713887),(486,594280437719283689321508184128),(487,933484169175238915992482275376),(495,1031444175731146949),(499,6653432566578965862614287772098630),(502,8560329695528098078856),(503,1108007568822427798),(504,117111142981785),(505,887298196832829572),(506,896305396087570564),(507,950348591616016516),(508,124804368744580),(510,14315123807345938309124),(513,99135754586070623149301765),(514,11953940565911115702276),(524,954875284611965060),(525,1026932878649892996),(526,1026937276696404100),(527,71637415128354257066598598),(534,34155954870289456265691158),(535,2271773491464582780496249394085892),(536,126459139006566),(537,12027736550504854511622),(539,9445746397715199418513),(548,65894242622850079749456006),(549,963883583378350214),(550,1035941177416278150),(551,1035945575865442438),(553,1720441034192199711),(554,1044949476249731207),(568,435612942923098863123251951257630823268377),(575,15053020595190753755202),(577,923326993851793540),(579,572023680109625406),(580,932334193106534532),(582,13577312605488242360365),(583,986377388634980484),(584,8215069157966257656968425051930630),(585,119860593524899),(592,819741999438700567),(593,1035937873914699881),(595,1080973873006977129),(601,282116219941991364953770115064859973429343248240082972),(605,23690420328),(607,13577312602189103489072),(608,15237582624165011775561),(621,110510113488912),(625,12987016787980898795549),(626,6937151125369838634485973426880599),(631,8486403092796035375156),(646,8486403077402872586264),(656,981902380739747986),(667,4828438044939903037833157287815999267524845593),(670,42041926823505998099043773796110901396),(672,28412966809682178847457300),(673,68916815457829984342179988),(676,122060220711062),(679,1013428127551529110),(686,1139534415682609305),(687,108313439338637),(690,4685909893919564873760),(699,34154847921516098097430545),(701,2150173130585465956269840052797468),(703,1265568125979009046),(709,12986944727639021322271),(714,12986944721041146249247),(720,2555846082063747991168796903096350),(733,2150098845719558013830939430526982),(738,4828438044939903037833157287829544152676712513),(745,9445746397715132317841),(749,671105619348324376),(764,13208413748962578186278),(766,1076488417469587590),(770,1071984270166769830),(772,14295670931),(786,12953510008),(799,14698586308),(800,3925366735148544090211014647609288722236047389),(802,12952993846),(803,12987070831177568067609),(804,125908376854661),(805,7268863929742976516229),(807,36574175444402937182822425),(808,1540300897656692758),(810,500916249433740747871160036878566971506754),(815,28412966787175725985407001),(819,1080994217999302828),(820,1135039063399170220),(823,13208377720715449131055),(829,1139548158437138620),(834,131957436235982),(835,131957436235950),(836,131957436039342),(837,131407076245678),(839,106114214813748),(840,84628017354219986402648089),(842,8456241204),(843,9335137994716412027049),(848,435607957344591207245609466478702083907604),(852,1153060609002528949),(853,5192923328738667769889108981350545),(854,99517145047104),(855,5132046386646723875508227581321378),(896,2251609936497483573855380341899308),(912,76470978287233507569860753),(913,11437553313091718209561),(914,1769950938648330244),(915,1787965337157812228),(916,4503148070054836992469201363058833),(917,1751958533056086060),(918,1823994134176776196),(919,1842008532686258180),(920,7748447747163028619411),(921,188574767759422),(922,65803925514002631188525785215066701853),(923,3547445),(924,15237582609869884022815),(925,21763099804354644795244548),(926,64381978300462753186365464),(927,3318029),(929,3547409),(930,1769972931565568044),(931,3568500366793346693032449944603238202729480198),(932,886461786031288120993244373024),(933,1080963427713548312),(936,3449113),(938,3514649),(939,3547417),(940,3318043),(941,3350811),(943,3416349),(945,3514653),(946,3547421),(947,3468280650071825137689),(948,3547423),(952,3350823),(953,14352044320389790793794),(954,14499618272979467206722),(955,1783483730447679532),(956,124826276857169123924959305),(957,1819512527466643500),(958,4685864837028946092057),(959,14942340130748496445506),(962,435580207154399965940830382033066233430045),(963,11252991316006586122306),(965,3416373),(966,3449141),(968,257520848017045989605989679112),(969,7859020122464376094840),(970,9335137995816191828137),(971,3449143),(972,38386604753960420403027993),(974,3547447),(975,3252549),(977,12987079838376621506589),(978,1612345848116011055),(984,3547457),(985,3252551),(987,111225640025578960065265737),(988,3318085),(989,3318087),(990,3318109),(993,314470925933311835585707712529),(994,3481929),(995,3514697),(997,92368775725188),(998,1026900988382969956),(999,14610298737421724516418),(1000,900800198816596040),(1001,954843394345042004),(1002,864771401797632064),(1003,1134987379439861884),(1004,80273342496894),(1005,1040453574143418569),(1006,2793793),(1007,227055460081686),(1008,72542928689751683710656536),(1009,11806353092076257116189),(1010,14905446628856040898589),(1012,3468379716619243560980),(1013,70124671222156655263531144),(1014,1080944183911415920),(1016,12950091770787864870978),(1017,963850593599782998),(1022,3514721),(1023,819735405523927094),(1025,3383655),(1026,3449191),(1027,3481959),(1030,1035908187637710950),(1032,314466089898014497342797111321),(1035,1139527815793680471),(1036,69218862350696962540961844),(1040,3481969),(1041,810728206269186100),(1043,3023169),(1044,657604719426961424),(1046,3449209),(1047,8892375604550803497161),(1051,9445872508950864896200),(1052,572010484359241759),(1054,3416445),(1055,80273342496888),(1056,14130714927699797540944),(1057,4422080338314117699579800034803847),(1063,70126220897290828708601910),(1064,25577460711216717424339093092131354958083368583174),(1070,11806488200064943775769),(1071,959377232421355654),(1072,15089733919008555704326),(1076,4464580475937247166496),(1081,170982581846078),(1087,548888),(1088,119860593524856),(1096,8449626716386238996644),(1102,734172511369699361),(1107,1031441426750316677),(1108,1396163717603188767),(1112,8264843959344669401113),(1115,65975060258871),(1120,1400689310483095607),(1121,125354795540508),(1126,118211795656857),(1137,70126147164364328548991125),(1139,76171182140333495109787796),(1141,9076766473643772076103),(1143,9335097462319832539309),(1145,125908511531209),(1146,8560329705973257527462),(1149,1720444884026662999),(1151,12986944727637813633041),(1153,9076798001593970114583),(1155,10330307299411780313096),(1157,609136625549358436973267959942),(1162,3800421132488084480022),(1163,37222724788103240020365959704943403144),(1165,968391031162069127),(1169,626473226597592412882832957588),(1175,210560637919254),(1183,1139514621720789020),(1191,959375034605936761),(1205,15053034108739421585474),(1206,9445872513900076630220),(1214,57430876234641815261855886),(1219,125356540370998),(1233,70126147096801536703266948),(1234,8449424029661579591814),(1235,1031441426146336915),(1236,8892344063958369771656),(1238,15302557817),(1242,11806208974138932191257),(1243,8855473082259450224692),(1244,1139543212245655740),(1247,7932955736241568268438),(1250,1153060609002676412),(1254,1026930674324349033),(1261,1000352270494138392211066683424),(1280,8892371098750475092164),(1288,9335137994716411928752),(1295,9076820505846399418518),(1301,83567179104280),(1302,1080990362527146057),(1307,1720444884026400827),(1309,74357498236005667501957255),(1311,59847953106111429574983815),(1320,2398346975798534316054),(1321,1540287703718486089),(1323,139105000063037),(1324,2892057),(1325,1720444882952577055),(1326,28412966809682178847457288),(1327,3579060201952221798408),(1329,12618009843414641926169),(1330,3383639),(1331,3383607),(1332,18740379517029239962648584),(1333,154485544902678),(1334,2287643980713353723924),(1335,1400689309610598431),(1336,1071984270166614182),(1337,10330568524683647590420),(1338,1720444884228038718),(1340,138553766936697),(1341,837758051981418645),(1342,999917329071923353),(1343,3468379716618840883220),(1344,8449568166842304110745),(1345,125357211459648),(1346,9335137992516583399625),(1347,131954348261428),(1348,12885426229),(1349,1860034479222349855),(1350,3383679),(1351,609133602644441524198700105860),(1352,900799098364567561),(1353,5132071149981424160061994871103650),(1354,959382182841196677),(1355,8744567407048492089396),(1356,8744711522236567945300),(1357,140754468921580),(1358,10268180532),(1359,869299742987010207),(1360,117112082702489),(1361,725145517147291678),(1363,1013428127618302111),(1364,10268639296),(1365,1589822351347335190),(1367,38387564200849228897583136),(1368,1153045214363123871),(1369,8892375592454497796232),(1370,15200626076827186176032),(1371,981901280825409620),(1372,1445708813008764960),(1373,31435871731111196889497625),(1374,3416405),(1375,8707894651363880632489),(1378,227055460081734),(1379,74357498236005668642955430),(1380,4169401060404111065105),(1381,1040449725517078678),(1382,12986944728738130296861),(1383,16913301625),(1385,117112082899145),(1386,10268639284),(1387,999917328266420359),(1388,1720444882952658999),(1389,38387453479834795660148768),(1390,8486529217774857560160),(1391,117111478493317),(1392,4685765758937796493344),(1394,117111747322004),(1395,122060220457095),(1396,1153054010859135136),(1399,62870046294216368882516103),(1400,125908377215124),(1401,1153060609002873020),(1404,262470492037476332793191841836),(1406,7933005284632488460420),(1407,1153060609606557877),(1408,14430150804),(1409,1153060609606459549),(1410,9445872479810987868322),(1413,10268098612),(1414,1044947826982305928),(1417,633901773121796013633207435416),(1418,4464580475937112850464),(1419,8301741982433502462088),(1420,1139534415481462938),(1421,1445725306958438462),(1422,3579091739247999451158),(1424,1040445326731427912),(1425,4685765761687045324832),(1426,1044961022799683717),(1427,8523395679379461947524),(1428,1396185707835744294),(1430,554661822473859659052858130574),(1431,8560320698775009566884),(1432,9076816018191838306482),(1433,2271904730338006202848682145497134),(1434,572004986129932319),(1436,4685981958111276752969),(1437,11806488200064138477599),(1438,11806488217657465503775),(1439,3449161),(1440,257520848090832965900827885576),(1441,279805884528888644087987830792),(1442,257520848090832965900962103304),(1443,12987016787981436035104),(1444,572008833883758630),(1445,1139514621721690274),(1447,9224371956382669463709),(1448,9335097462319832735945),(1449,9335097462319832735908),(1450,1139514621251829917),(1451,194072325898302),(1452,549703412597448901392638066830),(1453,9224412492627606724791),(1454,3514711),(1455,2810167),(1456,77380587593330982787858601),(1457,572008834085085222),(1458,5132058759699407531524040141357188),(1459,633901773084934050682777378996),(1460,1589806406750928928),(1461,29319919527907518889558048),(1462,1153060607123554492),(1463,12987016787981905764384),(1464,130868433726703586047631365),(1466,981897982156111924),(1467,6936818032816711508108),(1468,99136086640987943144570948),(1469,851279847053607069),(1470,279807698175895011507852148768),(1471,13023869734385554604100),(1472,12080971861),(1474,1481701871268823048),(1475,1860056469454905382),(1478,756683907134595081),(1479,1265564827779727392),(1480,29319845686869884097691656),(1481,9335097462319832473764),(1482,1157564203730337856),(1483,864776896871931929),(1484,27808430103891370167140360),(1486,111225861386506744799698991),(1487,475422778704764485921533329460),(1488,36573843402994766265679897),(1489,1044961022799618212),(1491,19647332181193240051105812),(1492,11437274089914821238809),(1493,9445872508949119746210),(1497,14295908373),(1498,106389641590200916993515552),(1499,8560320698775009263749),(1500,62870636653085369849487502),(1501,29319919505397767626555414),(1502,72845455256526777146785932),(1503,67102504256071074493677710),(1504,16912810037),(1505,125908376780933),(1508,117659019255903),(1509,9224480046622218576019),(1510,959367336615452819),(1513,4868332964281059952614886513688712),(1515,69824827285535),(1516,8080520668986331078804),(1517,8191075032088595030158),(1518,1108007568553975958),(1519,1013428127551512736),(1520,118211795779732),(1522,99136086640974748803276808),(1523,72845455265533977341075592),(1524,1720444884228038750),(1525,3137895),(1526,105565935476894),(1527,9076811512392852299974),(1528,1040455223679312073),(1529,118210789040275),(1530,968374535333118072),(1531,314470321470415540720478142508),(1532,8781695141208258961583),(1533,4464580488032411901977),(1534,633901773933556344464017268898),(1535,1153045213423935648),(1537,9445818456958974943392),(1538,1153045214363574432),(1539,10330505459994743455761),(1540,8560329707623531487365),(1541,572004985794387999),(1542,626450254497965287935378170004),(1543,138552693194873),(1544,16913170553),(1546,9076843046387410083975),(1548,99136086640974748669124625),(1549,8781690634858913120422),(1550,9445872500153832145056),(1551,1067447680156934276),(1552,1013430327111630998),(1553,14295474323),(1554,10330469431197724491796),(1555,2515281262251981731506388558430236),(1556,8560329696077853819015),(1558,9076816013242291151026),(1561,1139516821281816738),(1562,9076870068535266418886),(1563,4685909891719199383574),(1564,1130533264211607716),(1565,8892168410377017901201),(1566,1153054010859307215),(1568,15302295673),(1569,633901773896658357116426952914),(1570,8412616116501197168692),(1571,238048428613670),(1573,115461677079162465094197310),(1574,106389641527147772022104089),(1575,99136086640987943144554504),(1576,3579051193653321211912),(1578,4685909891719199383577),(1579,869296994543485073),(1580,14647012062339038109700),(1581,1720444883154198590),(1582,123314603042287727034376258),(1583,64079746868077093224218708),(1584,1130538760830238870),(1586,1139531116677685405),(1587,968373436358566035),(1588,1396149973036507155),(1590,9445872475962495828130),(1591,14093884489946423025695),(1592,131957436039345),(1593,117112082702493),(1594,1004420928095117432),(1595,74356870952119471957000312),(1596,14942159953224739758086),(1597,233104988815454),(1598,13208440776058035019846),(1599,886430055307623966930042232936),(1603,13577871053491706593360),(1605,7859195769997474447492),(1606,111225344855152483168288847),(1607,1396149973036556313),(1609,564565040962561218607280554141),(1610,515043811359123902082040602744),(1611,968361341193584760),(1612,210015244132399),(1613,1720444882952527919),(1614,106695636640247375703777288),(1615,58035376132517817715196052),(1616,9445872508951535780027),(1617,574474000446768720772995268740),(1618,1139542110049312935),(1619,1396146124343336982),(1620,108211847831768195266109472),(1621,3088665),(1622,1396149423549374502),(1623,1153045213558087833),(1624,1080990367828877417),(1626,168797668150216573936684183442075429158916),(1629,9445872479811256221844),(1630,9445872482560035291284),(1631,68916298890444174362026125),(1633,4464580457792821952520),(1636,11806488233050628382752),(1637,108312969494662),(1638,99135754568056224505602065),(1639,633893310235212324460085911713),(1641,118211795386437),(1642,1040449725718405270),(1643,76170185763930494244798588),(1644,3088713),(1645,74357461157846294518218887),(1646,968391031027835037),(1647,74356870862035935812698271),(1648,1720444883154100286),(1649,72845418376549429549342860),(1650,8892371093253319286929),(1651,65894390187793823386845316),(1652,1153045214564835529),(1653,8892375605650314944687),(1654,981902380337037398),(1655,702630269400129597),(1656,8191322758107928494200),(1657,968389382095954055),(1658,1950094376940568608),(1659,35727322797486039980923081407970091016),(1660,19647332235236435579551764),(1661,1589840494832894014),(1662,9335115446478148223133),(1663,7933018794881413316728),(1664,227053312335894),(1665,10330505457795518857223),(1666,6641530511650326749316),(1667,1130528865091420360),(1668,119860592836685),(1670,77380587588826833404698824),(1671,122060219670551),(1672,8892371093253386739848),(1673,1085487370991116408),(1674,9335137992516180377759),(1677,609133602644441514852582883474),(1678,12101951378659562012680),(1679,9445872504553489473724),(1680,65894242622850078675615876),(1681,2941239),(1682,122408425186410819356295234),(1683,119688342092277903713206338),(1684,9445872504003733594313),(1685,4685936917165254303791),(1686,9076798001593969074199),(1687,29319919473846178935898120),(1688,959366236432547868),(1689,1080983771162443888),(1690,9445872508948314439842),(1691,7859209291242790887558),(1692,968391031363379333),(1693,1860056469454905366),(1694,1044949476249747589),(1695,13208337187765825708079),(1696,38386973832963681350451225),(1697,959382182505652371),(1698,38387564200831634563792928),(1701,53198639737299335484866695),(1702,7895918079571503816727),(1703,59848063818106017361830023),(1704,871608923411475773052359835680),(1706,10330505461644010897415),(1707,7859159751647963676829),(1708,1396151622303997977),(1709,1067478469435760772),(1710,4427655474687265660953),(1711,421967749342159459622661945971799740268548),(1712,1612345848116158543),(1713,905303798645293176),(1715,12101960385859286540356),(1716,7674638256168252850309),(1717,981899631557910648),(1720,12986944728737324933137),(1723,9445746397715132653728),(1725,1035950524204638342),(1726,15302197369),(1727,16912810105),(1728,14228455545),(1729,1376381),(1730,1860056472676524094),(1731,1139548160853377249),(1732,1376341),(1734,12986944719391476154397),(1735,1153060609606951141),(1737,108207716049339255087751238),(1741,57430433512784046031290513),(1742,1860043277261791305),(1743,63778253305456582278062212),(1744,1035950523265114246),(1745,14093884491596093440062),(1746,1035937876733272169),(1748,1139548160047677613),(1749,1736872),(1751,8892375604550803300525),(1752,138003609215111),(1753,819747499681521727),(1754,12986944724889504325663),(1756,1085497268072390820),(1757,500925056522607404827262099564469836152936),(1758,824251101457080452),(1759,1108003720128938134),(1760,959366237707739270),(1762,17614238560735380151456110419145769004),(1763,14430150852),(1764,1720444884026351671),(1765,125908377288905),(1767,1540287703248609302),(1768,77380144848956865694474416),(1769,141302345244840),(1770,197370860912702),(1772,4612122917624860639254),(1773,140752589545632),(1774,1540278906014588953),(1775,9224480049372071608498),(1777,14295908485),(1779,10330613566177009647636),(1782,11806208971389683367967),(1783,9445872513894774448283),(1784,12544222866020157857817),(1785,38387195238940657437827097),(1786,1153060607123431581),(1788,84628386433217747979804692),(1790,1153060607123661005),(1791,1085497268072390852),(1792,1153054010859307209),(1793,117111478526085),(1794,1040457421293019305),(1795,1031442526463664276),(1797,38388006954232195318456352),(1799,206716307120201),(1800,959366236768223379),(1801,549711269803552101045015560334),(1802,118211795460249),(1803,1139548159779283125),(1805,1013429776953188487),(1806,14430150789),(1807,9076883578784056991945),(1809,1396185707835744278),(1811,1013428127551529120),(1812,111225344864159680946511889),(1814,1040449725517054102),(1815,122060220211335),(1817,1153060609606557853),(1818,10330415389101976133654),(1819,1139514613868953628),(1820,1031441426750709908),(1821,1697904892972556313),(1822,1135039063399170237),(1823,15680241429891399680048),(1824,1040449724912705683),(1825,1720444884026400823),(1826,11806488200064943783967),(1828,1108003719927685270),(1829,2398355985748178763798),(1830,12986944727638753157151),(1831,12986944728738600050713),(1832,1396185707164459033),(1833,14093884491596093202487),(1834,1108007568553951367),(1835,1080994217999245484),(1836,999917328669073543),(1837,170434436251703),(1838,74357461301979076927676551),(1839,9335137996365948010660),(1840,574473397570472581674774593668),(1843,9335137999112780685444),(1844,38387453493361538668937248),(1845,10330505461644010897425),(1848,14093884491596093464663),(1849,72845344589573134576918664),(1851,118211795853513),(1852,12987016787982039588881),(1854,74357129229057803783684231),(1855,1400689310684733502),(1858,140754468626620),(1859,20605184100368234344513846969725632540),(1860,75564874335441879613825181),(1861,572004985794191385),(1862,1585381974309847072),(1863,27649843304),(1865,9335137996365679403184),(1867,1153060606586691772),(1868,12102005421855090458632),(1869,1153045213155164305),(1872,13208364209366677250121),(1874,10330568524683177787400),(1876,15301853305),(1877,7859258840735571787910),(1879,2064612),(1881,15301845112),(1883,80273342496869),(1884,154485075001366),(1886,1540300897387995167),(1887,15302656096),(1888,16912416869),(1889,9445818456959444689056),(1890,1040455223410417811),(1891,1720444884026613847),(1892,76471790025011701868167220),(1893,1013429776952729733),(1894,9445872513900076433581),(1895,124808865546388),(1896,1585320401457225760),(1897,572010483352567839),(1898,30830043577577798159613956),(1902,16912416821),(1903,15301804085),(1904,1724914395572043808),(1906,111225344864159682557190192),(1908,71939646596761015184359593),(1909,125354527105048),(1910,122060220588179),(1912,1153045213625196697),(1914,14905446628856175190060),(1917,864795044384989340),(1918,74357498236005668642668679),(1919,8560329705974398263431),(1921,13503521126143398363185),(1922,959381083329708165),(1925,1035947774888738918),(1928,9076870068535266394247),(1929,8523332621290513662121),(1931,99135754595085519656919108),(1932,64381941429492603098791988),(1933,1153045213625196689),(1934,1860034478551121945),(1935,954875284611965077),(1937,7342691439533838475398),(1938,176480139853886),(1939,4685896368825487982624),(1941,1697926886091186270),(1942,15089914069593136472110),(1943,38387453493357689371549721),(1944,2535563670948496279326200072478766),(1946,11806353092076257017881),(1951,119860593524904),(1952,4685981958111478079561),(1953,34154847921514998585786385),(1954,702645111263600673),(1955,1035941177416278159),(1956,119988581118654520838250505),(1957,1720444883556900943),(1958,18610672720312785016853349397329739785),(1960,111225344864159681416372293),(1961,15089828501747556081668),(1962,1040457421158686884),(1963,14905446628856040955950),(1966,6973414252596089569312),(1967,37783396443433098956726304),(1968,1040457421158785193),(1969,53199193144132843315757192),(1970,1085469776657326242),(1971,10330568523584068886553),(1976,59848285192545700758487175),(1980,12102005421855090442248),(1982,77380144857960215047700649),(1984,1720444884227702831),(1991,99135754550044025355288644),(1992,633898145016045481903791554720),(1993,824246153117728888),(1994,74357793388417197140197542),(1995,9335097462319832473769),(1996,12987016787981905371153),(1997,716156463525953656),(1998,74357830281905344559308966),(1999,1013429776952729720),(2000,1013432525396369528),(2002,8892344073304957091960),(2004,62870636594528677679530000),(2005,1139548160853319905),(2006,9335137994716478775460),(2007,9445872502350774812829),(2008,574473397570472579475550011524),(2009,9076843046387410321519),(2011,1860052621164208150),(2012,55012803184930330922893340),(2013,1661864000788758560),(2015,139104060465340),(2016,15237582615368918556697),(2017,1013428127618293917),(2018,8194407950801318875095517702299680),(2020,711638568166678583),(2021,1153054010859167904),(2022,19647332235236435579535368),(2023,10330568530181138620436),(2026,77379554427030319830114424),(2027,4169401061503622692881),(2031,1139536611148849264),(2034,115457101755155197461012511),(2037,4888635188480499354405059534512278),(2038,65977208004695),(2039,99135754568056224639754248),(2040,38386604798997516255436820),(2044,6862963503626974257287),(2045,1080989262948409417),(2046,8560320698774204096645),(2048,12080578645),(2049,67704531911908040614010953),(2050,12952993844),(2055,9445872508947844579485),(2064,139104060399804),(2066,1860056471401144375),(2067,5132071149981424160061995609325730),(2068,549700692145365843807275499662),(2071,433311053604868139712348897324),(2072,1153060609606852813),(2074,9445872513900076630225),(2077,911162256478245234053829091376),(2078,1000352269977598010409617891360),(2079,9335083938325132976273),(2080,70125372315538792245166215),(2081,10330505479785952739345),(2082,1130507972356915350),(2087,15089945617330784911409),(2088,33551454927356013437829124),(2089,1697874653382623252),(2091,1035953272043544681),(2099,1013431975841890449),(2101,1589788262325731348),(2111,7859159740101682143365),(2113,1040457422299799716),(2114,512564606734553706001419346056),(2115,9335083949870810767524),(2116,64383048337723666600181892),(2117,1540297049768648726),(2118,4685909894469454659606),(2120,9335183021915317543032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715844 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc720b9c23d02e5 0x251c4948e8b0602 0x1bf40b9826790ee 0x6cc2eb8b4b03c2) (w 0x1b4021809f102e 0x336c1fb417384be 0xf0c5ad8dbd1796 0xc0414588c50dde)) (q (w 0x24a41338e8b0dce 0x10c2eb8877128e 0x8ec11e81e180da 0x6cc12f8173193e) (w 0x10c04f83cb102e 0xeb44a3417380da 0x227c09981e719f2 0x10c0d9836910ee))) (q (q (w 0x5cc08c80e500da 0x20d212fc09f102e 0x26e425386eb0b8a 0x6cc19080e304be) (w 0x205c0b9806d0086 0x78212fc005013e 0x78640b811b0736 0x1b440b81b310ed)) (q (w 0x24b429b42678086 0x99c25386eb106a 0x5cc12f81e11372 0x1404f88170366) (w 0x24c4472806d0086 0x5ce0308f78813f 0x82405787eb018e 0x157c603885b05c6)))) (q (q (q (w 0xe7449f8b4b035a 0x9ca0d9c3fb0712 0xa2c60a8a710582 0xc0c3ea81e1835a) (w 0x232a12fc6c1060a 0x29943e38ebd0366 0x20d441588330eae 0x5844b481331c1e)) (q (w 0x175c3158f97066a 0x6ce356833f1ec2 0x1840e98dbb04e5 0x301c7528a7310b6) (w 0x20c446587571042 0xcac70783b9106a 0x96437389690266 0x1f54452855f0d9e))) (q (q (w 0x39408481190a52 0x21f44d0825f0366 0x1ab44cd83cd0562 0x3e5c60486970bd6) (w 0x1934843833f1ec2 0x18ac2eb82370bc6 0x1404f88170686 0xba0d9c06d0086)) (q (w 0xb4405787eb02e6 0x74c0f583d1109a 0x21a443887b10f8e 0xeb460588351066) (w 0x1f8444c886f0dd6 0x11c2017c39d06d2 0x20d43d8879d0eae 0xb120b9ca491c1e))))) (q (q (q (q (w 0x20ac1e986eb03ce 0x5cc1d6823f0f4e 0xda47b083fb005e 0x3e5c1c481ad073a) (w 0xbe15485d70c56 0x276c63c81311aa9 0x20d43d887570d42 0x25fc4c281e71c1e)) (q (w 0xbc43d88a312f6 0xe241ce8b4b035a 0x175c3158f9706d2 0xfca017c0e3046e) (w 0x1b04182830303c2 0x14f4017816082e7 0xd0c8438535066a 0x5cc00286970366))) (q (q (w 0x3e5c40b82371ec2 0x175c04f862b1812 0x9ca017c06d0086 0x7ac168884d00de) (w 0x20d43d8886907a2 0x1dac0ba41ad8dd6 0x6b41bb836d0e8a 0x20c43ce8821173a)) (q (w 0x21bc37583ad106a 0x223c3f0874b0bb6 0x5d611b830f0136 0x22fc7078cab1849) (w 0x309445c41ad9492 0xeb411f832b0e9a 0x17ac0ba8133035a 0x5d612c80e50c56)))) (q (q (q (w 0x1ec43ab88510d41 0x383c0858835075e 0x25fc4c281e70c42 0x5d443d88a312f6) (w 0xfc12c833501c6 0x394084811907e6 0x3d846048697005e 0x175c11b85e30c9a)) (q (w 0x27c40b83430c56 0x6cc0368043000a 0x20ac11f8924800b 0x21d442786210dd6) (w 0x14d40d980051fbe 0x27c40b83430c56 0x22aa002c06d0086 0xda41ce87a70326))) (q (q (w 0x50c0b083ad047e 0x30240b985350a7a 0xc3c40c83431106 0x8dc47e89e3067e) (w 0x205c7b0862b1f2e 0x1b402185d7013e 0x3fc44b7402f800a 0x46445581e7066a)) (q (w 0x20644f1802f01ca 0xcfc1a180051106 0x10c04f8817061e 0x18a40c78050800b) (w 0xbe021806d000a 0xfdc70d843f08d9 0x9046e5863f0212 0x198c40b823d005e)))))) (q (q (q (q (q (w 0x18a411185e1031e 0x175c00290830816 0x2672002c06d0086 0x200c125402f8e2a) (w 0x18c03387f514ca 0x10e2138b450b82 0x14616f872b0f01 0x251a036cd9d0e99)) (q (w 0x3a5c333409f9b66 0x50e1d9870e8217 0x58621d86310c0d 0x5ce51a84e702f1) (w 0x1b5c4ae83351279 0x151a0bac97b1472 0x19f461a41798a2a 0x28a43ca8a34831f))) (q (q (w 0x6b630c8621127a 0x17020d9c5ab20cd 0x6940c641e183ee 0x3760e080dd06b6) (w 0x3ff441f41eb8e06 0x14241b2846b206a 0x122c41b85128483 0x372c81a424b890a)) (q (w 0x97e376824b0a12 0x1c0c76682410741 0x62c1f785490d7a 0x121458c81eb0312) (w 0x173c10581ff0dda 0x97a0c5c5cb0a12 0x97e4f982418a2e 0x62c2898fab01d5)))) (q (q (q (w 0x122c12f809b140a 0x8242e586ed090a 0x11a47b0418b8b9e 0x19ac4f589331dd2) (w 0x1bac34e860d0c2a 0x254c41688210712 0xf5c36b87ab0f5a 0x1c0c81a8ecd06d2)) (q (w 0x1bfc32689f109ae 0x99e28489f105b6 0x144c158cfab1359 0x144c6886304ce) (w 0x1bb4242848b0136 0x144c12582b084cf 0x1bb4242848b0497 0x173c104818b0563))) (q (q (w 0x3ff44a942bd8b96 0x1af423586d7206a 0x70424783ef0a92 0x279458c83650312) (w 0x62c13386ed1202 0x173c0e9820b0412 0x6262e582bd0a12 0x9040c486d50315)) (q (w 0x6262e785cb0412 0x62e376848512d9 0xe820e0c2870319 0x3b341ad85e5062e) (w 0x11a42358703206a 0x7ac2a585490d7a 0x1bb4242851b1632 0x173c10785cb0a12))))) (q (q (q (q (w 0x1524008844c84cf 0x1c0c1ad80dd031a 0x173c6f78b1881bb 0x7ac1f742878dda) (w 0x2c6406ec0dd0dca 0x1bb424580dc83d7 0xa1c58c81890b9e 0x1b5404d8a0501bb)) (q (w 0xaf61f08702850f 0x69410e8aff2001 0x142c5028b190e06 0x172c2e786ed050e) (w 0xa1e36a809b0312 0x1b5404d82671409 0x2812133c2870aba 0xa1c107826703d6))) (q (q (w 0x1bb4245809b0daa 0x92a0f5c1890b9e 0x1bb4242848b042e 0x263a10bc5cb0b9e) (w 0x29ea125c98d000a 0x14b44aa85630712 0x99e37680050a2e 0x22144f28e8b13ed)) (q (w 0x1bb4381826711a2 0x85c158821b0496 0x3742e785cb0312 0x29ea06ec6d703d6) (w 0x145c296856306b6 0x37438189f30dda 0x7ac0c485cf0dda 0x85e1a1893281bb)))) (q (q (q (w 0x6941f0821d0742 0x6242e7856306b6 0x3b340f5850b0482 0x172c06e8509090a) (w 0x27da0d2c6ed0e06 0x87457f89530efa 0x99e44288d1115a 0x99e1338b030459)) (q (w 0x97c13382170459 0x1bb40d2851b13ca 0x142c12081890b9e 0x3760f585cb01ba) (w 0x1f1c0b68d2d08c9 0x62641a88330eae 0x11fc09181290e5d 0x7ae11f87a6834b))) (q (q (w 0xf1a10bc6d313f5 0x5c0e042418596 0x97e2d180dc8383 0xe5438342678e2e) (w 0x254c04d8954850f 0xb1600289328563 0x26c3e943098136 0xce449a431d800a)) (q (w 0xce4499426784ce 0x189419c83088657 0x14312426784ce 0x2ce451743098656) (w 0xe3638b8b668657 0x42221cac4350a8d 0x124a1cdc5151c3a 0xe5c10a8e971bb6))))))) (q (q (q (q (q (q (w 0x24144808dc70736 0xfca1d0c717002e 0x39dc6798ce717e6 0x14546e38e1d16ce) (w 0x24cc49a82670e2e 0x99c18483330742 0xf1e2d38ce88767 0x169c0bc8eed151d)) (q (w 0x1ba428a8e1d1626 0x24cc38b8267126a 0x99c19983a10766 0x1b4c50242678612) (w 0x99e19c82668613 0x22521d0c6d5107d 0x169c1ca43b38daa 0x189436a8266872b))) (q (q (w 0xf365c6893084cf 0x2802206c5a71aed 0x34cc78583f319ce 0x10a600a8019001e) (w 0x11a6676809b156d 0x182a133c33b04cd 0x54226433b8d92 0xfcc6e3446b8986)) (q (w 0x2adc00a80190926 0x144a238c5051d96 0x11c449981711bfa 0x3bc42e78ddb0b46) (w 0xd0410c87171702 0x14f637189f28a6f 0x14da2aec6d71045 0xd1479f4537868a)))) (q (q (q (w 0x14dc206825f17fe 0x2ada1a2c7170432 0x1c5c12f852b0daa 0x97c1f984891102) (w 0x1b5411645378e2e 0x17161e38014845b 0x14de38b825f0a6e 0x10342a7820b02b1)) (q (w 0xfda2edc0130926 0x99c2ed85370b8a 0x14de38b825f068a 0x13c23783e11d2d) (w 0x10f438b8bff09fa 0x176e35d8c608b8b 0x385c73b900113e5 0x1bfa2efc43d0bb6))) (q (q (w 0x8b42ef461b8bb6 0x10f473b85db1c2e 0x1b8c41145c58b8a 0x120c3e98223197a) (w 0x2ffc10a811f0b8a 0xd1438b85371cee 0x171600c800f0a6f 0x177e2c986710e21)) (q (w 0x3dc0b780250a4d 0x1fdc55e88010eae 0x189630b8f1681ef 0x18b60b6802102d1) (w 0x1c1a333c3ad1c95 0xe140c3469d8e3e 0xf7c29541878dde 0x1afe3178a928d43))))) (q (q (q (q (w 0xc9237ec1191601 0xfdc2a3474b8556 0xeb43ec476d87ea 0x20343ca87ca8efb) (w 0x208c30c87ed0fae 0x1b5c3758e0f0da2 0x25cc04d89708f2b 0x1f8636a824a8f5b)) (q (w 0xf4a06ec5a501b9 0xdd476945a59e4a 0x20562748b448fd7 0x309240bcd9d0fe9) (w 0x279a2bfc0f10afe 0x181a40cc09b000a 0xac2416c2250452 0x2032158c955000a))) (q (q (w 0x89460d484d8cda 0xd04474484f8452 0x1b843e643418dae 0x214e32b8db890a3) (w 0x2402438c6d30f99 0xf7c20d48d58daa 0x894009890a91b3 0x18ac3e548db8452)) (q (w 0x242e24d8f8e91f3 0xc74486c6d11241 0x78c4344905920a 0x167e3f8859e921f) (w 0x178a3f8c3430f95 0x153248fc2290446 0x1ba40a48a7d1b42 0x109422f41498a2a)))) (q (q (q (w 0x1fc4474493f9ac2 0x4c00680170dae 0x254e28d84928fe3 0x8a411186570bcd) (w 0x1fc63f8891c8bcf 0x10ac2fd487590ea 0x18cc597442b8492 0x11324aac2290446)) (q (w 0x201c63d49598986 0x8a41118ba292bf 0x25ee7dd8ee492db 0xa124c4c7091249) (w 0x244c47b89999a4a 0x1a6416c849f124a 0xc1c27389891dca 0x20c4410864f03ea))) (q (q (w 0x20fc31088750dd6 0x26260098017001a 0x15c437b8c8d15f1 0x21a448988f71ebe) (w 0x20c4410855503ea 0x1ec479a82d505b2 0x1bde43a86eb106a 0x3ee40b48f4902dd)) (q (w 0x23a418f833501ca 0x1dfc3e78f570fca 0x88c009800d044e 0xda443a891311ee) (w 0x26ce2c98924935f 0x19ac427884d1249 0x15ac48584b30842 0x1fcc4d989af0ae6)))))) (q (q (q (q (q (w 0x239437b8921063a 0x1d5c3e38f3505aa 0x20d441985550f62 0x21a437583070c9e) (w 0x4c00680170c42 0x7d4273891311ee 0x254c5b244b390ea 0x3400b860b0882)) (q (w 0x15ae11482250026 0x12ce4c484b31239 0x23c237bc6d1107d 0x355a1a0c4b30682) (w 0x227436b88e9071e 0x89c3e98341060e 0x3425988f10446 0xd0636a8013002e))) (q (q (w 0xb763a2878305b9 0x24721a0c3411239 0x23e4416438f921a 0x1a34372856b0726) (w 0x8a411190870502 0x24942c787f3071e 0x4c00b800d0682 0x18f436b868e8503)) (q (w 0x20843db864d123e 0x114434686eb1062 0x185c25988f109ce 0x5c140880d0cda) (w 0x24744928013001a 0x4c00b800d10e2 0x5c1d04281923a 0xd064808013001a)))) (q (q (q (w 0x23cc43842818502 0x3400b828111fa 0x3418e87f30026 0x3441f8013002e) (w 0x17d2140c013002e 0x2352025c5f70096 0x5c006883f0502 0x414c37542818026)) (q (w 0x20fc140890c871f 0xa06009800d002e 0x113424985db2061 0x57c2d485a702b2) (w 0x97c009801710ea 0x1c1c0858b6c8743 0x24941e786ea8217 0x20fc30a82811212))) (q (q (w 0xf3e0098017001a 0xf7c1d084f90b95 0x371c085825f0816 0x9ec18f8335023e) (w 0x88c0068227002e 0xcd43be87fe8743 0xe841b484b390d2 0xf3c16d882911ca)) (q (w 0x242434685eb0c2a 0x57c18e87f30502 0x6c43a81e7107e 0xe8600680170026) (w 0x1ffc310877d10d1 0x8940b083350fa2 0xc743f986e50452 0x4c00b800d107e))))) (q (q (q (q (w 0x6c43a81e711ca 0x58600680170026 0x347c1ef84410c0d 0x47c6e3810b04be) (w 0x1b940b08369063e 0x21d40af83a11222 0x88c113827b0d1a 0xa044848229044a)) (q (w 0x3441f831d0fe6 0x1f2a085c013002e 0x5c006810b0d5a 0xa741e9410b8026) (w 0x19c3be81250e5a 0xcd40b787ff0082 0x20d447287b10eae 0x1f443108795071e))) (q (q (w 0x1fcc48988f711e6 0x5c006883f063a 0x47c43881e70026 0x88c113831f01ca) (w 0x1f5443a883f02be 0xa04484810b0e2e 0x3400b80130036 0x185425988e4823f)) (q (w 0x47c1b48161101a 0x1c5c3ea887503ce 0x20fc14089090216 0x3400b80130036) (w 0x5c006883f121a 0x7c41eb401b8026 0x1bf41a0410b85b6 0x3441f89050036)))) (q (q (q (w 0x20fc2ae8013002e 0x6e00b800d0026 0x1ca208fc50b154d 0x1e74711416182aa) (w 0x9ee36a87d2844f 0x20fc140c6d10fad 0xd063cb8326853b 0xfcc36a8dc70fa5)) (q (w 0x1ecc02543a18036 0x12241d088808097 0xe8600d8483091e 0x1cea1e7c92f0e1d) (w 0xc7414044b3824e 0x123c1d08ced107e 0xa0600d84830912 0x395218ec5a71ca9))) (q (q (w 0x158400c448f8b46 0x142e2eb84410d9e 0x26c2aec6db1495 0x3c6a2b5c9f30ac3) (w 0x19ea2fbc7190a1e 0x229c1fc463d8d86 0x1af42a58e550282 0x1b544f2467b8d92)) (q (w 0x1ab607487248d1f 0x2bba392c7a50e91 0x3e43f4474980e2 0x1e0e24882ea8efb) (w 0x15c42e14795824a 0x11040c7457189be 0x32c26480c0831f 0x1e9632c85e08f2f)))))))) (q (q (q (q (q (q (q (w 0x2eea3d9c5ad07dd 0x5b22c6c58d09b2 0x1ede03182491d72 0x1f460a681530fb1) (w 0x1b9430084d10a8d 0x133426885488a8f 0x19c06687268fb3 0x11c0b647e980c6)) (q (w 0x11045f747ff80c6 0x14646a148298dca 0x4060fc8100909b 0xfba24bc4970809) (w 0x16b41ef484f8b46 0x36435d8562913b 0x1454580884f0b46 0x14b46f18d05023a))) (q (q (w 0x12b42f448a78a36 0x3a256c0a10abe 0x14b22afcce7086a 0x23562918575021a) (w 0x23c628284f916e9 0x5060a381411045 0x375234dc8270d35 0x12c3bb4827875a)) (q (w 0x23de671868a8097 0x23e62748b8f2085 0x1db247ec1210469 0x24165938153029a) (w 0x321a484c0090239 0x77459d490d904a 0x1ba40aa8bdc9223 0x247e36889649227)))) (q (q (q (w 0x30cc17a49258562 0x6040d742f585d2 0x152c2ad86ce835f 0x145429680d701b6) (w 0x63a06dc5d70dca 0x19646ff418f8dca 0x63c5ba895387be 0x3bfc604882301b6)) (q (w 0x18842eb892712c2 0x23cc306895109de 0x3b2448f49899882 0x1a24141830c935f) (w 0x156c305891b0d9e 0x14541348e55088e 0x3d5449342698dca 0x208c20b852f006e))) (q (q (w 0x175c28a80db04d2 0xc36315892684d3 0x9a628a82690d41 0x9a4220830d0a8d) (w 0xc1a134c5d70a2a 0xf7c4d7430d8b2e 0x1a342f585d901b6 0x3bfc6048823031e)) (q (w 0x36e2eb82690c4e 0x249a134cc9b15f1 0x39144a540db81b6 0x1c1441b871506d2) (w 0x1ff42df88d512ca 0x1bac41a88330f62 0x148c296810d03b2 0x178c13586b2821b))))) (q (q (q (q (w 0x151e3688a9684d7 0x17643ec84c304d6 0x152433d89270d1a 0x3d72135c4170282) (w 0x22844ab870503de 0x262470a86970dda 0x2a7458583ad123e 0x151c1ef892712ce)) (q (w 0x3c9a2a3c68d0bb2 0x22844a582d103de 0x2a5c70a80890d66 0x231c1dc86d112ca) (w 0x16bc262894912ae 0x9ac37485850b4e 0x259c2a38e490fb2 0x1a342ec85150282))) (q (q (w 0x226493840b082e 0x9ae0aa86e90aa1 0x151e03380630e4d 0x224225dc4bb0b85) (w 0x9c0b7455b8472 0x258a013c065017e 0x1a8c38140bf8da2 0xec438847d98e0a)) (q (w 0x16bc5ba48238b2e 0x1c5417a48d58b5a 0xac4479822c85eb 0x77c2e042b192c6) (w 0xb1c303491f8b2e 0x1b9421d85d70c52 0x367a163c6850d12 0x1c545d540818102)))) (q (q (q (w 0x258c1588c40935f 0x63e313818e8563 0x243a14bc2970e1d 0x114219490f8756) (w 0x5824d9c45f08ce 0x13642de416183f6 0xa8405045bd8b26 0x175c3158efe8143)) (q (w 0x26ee2238e2c8543 0x13bc62282a1124d 0x1c9c39a42a188a2 0xed462d826889df) (w 0x2e844158291151a 0x77c1d88f270dd6 0xee40b342698b2e 0x9a44a58597090e))) (q (q (w 0xa844a6895d09b2 0x247c2cb81df1da2 0x1464083853082cf 0x2fc4b242698816) (w 0x14ba05fc9510562 0x5040888515129e 0x2a5c086414192c6 0x1bb4369830712c2)) (q (w 0x2544620852b07be 0x76436889650562 0x168c46a8957118e 0x22844b389890b0a) (w 0x14ac1ef84111c2a 0x222086c5151882 0x17d44db89270c6a 0x310406d895b1312)))))) (q (q (q (q (q (w 0xee410188c68113 0x394c386894b0746 0xa864018e8e8407 0x4342a484210112) (w 0x26240a085150a56 0x764557410d92ce 0x16bc4ab88c709ce 0x80a0ecc5850b4e)) (q (w 0x133c2fa8807108e 0x26dc0ec85490842 0x249a0ecc95b12c2 0x195c04485e10c6a) (w 0xa8462086d112ca 0x76435e85490842 0x145472486e91292 0x254470a88a1021a))) (q (q (w 0x36c36889650562 0x5044c489671882 0x231c1dc84868113 0x252404485850b5e) (w 0x14540868e490dd2 0x2264b389890282 0x2b5206dc10f162d 0x45c78c40898112)) (q (w 0x5062cb8e4e821b 0x145429584111881 0x2d3c5ba41d992c6 0x54c2a48db10886) (w 0x2fc0b388c711aa 0x7645808515021a 0x21e437588330ffa 0x59e4b189890112)))) (q (q (q (w 0x1f3a101c0111211 0x25446c6806718b2 0x25345ba855f0962 0xa860f488e912ba) (w 0x14be2958f230ac5 0x1aec37489490542 0x145447485490a96 0x20cc3fe87a303b2)) (q (w 0x1bac41a875702de 0x22840f4838f0242 0x258c072898910f2 0x22458081670406) (w 0x254403384ee8543 0x231c4b281230562 0xa842c288d50da2 0x7a41c7816f0082))) (q (q (w 0x1d5c3fe81671142 0x253437588351066 0x2624044887912ba 0x76458080e512c6) (w 0x168c2d38b7482cf 0x2f7437489488543 0x22443c81210256 0x21e40ea82b1871e)) (q (w 0x22407289631312 0x215c4788aa689df 0x21e41c781d303ca 0x201e4c480e50112) (w 0x1a442b820917bd 0x74c5ed8e12908f 0x133c4a8884702de 0x201c09085490a9e))))) (q (q (q (q (w 0x231c37588350eae 0x2624044887909de 0x2dd40ca80e512c6 0x59c4ab82a11602) (w 0x2240ca88a703b2 0xac2277c16712ae 0x3f0c2e688c703a6 0xac64c4808910f2)) (q (w 0x29d2403cd670a91 0x54c4b088c70772 0x108442b85490a1e 0x1f1c233845f00d2) (w 0x1bac4158833151a 0x25241fd82b109ae 0x1b94374852b12b6 0x228408680bf1caa))) (q (q (w 0x59c4ab82a109de 0x262458080e503b2 0x22443c851512c6 0x2fe1d68ba08113) (w 0x20d2086c29107a9 0x39aa0b3c6eb044e 0x349c39a41d983e6 0x315c1c18b768543)) (q (w 0x105c5f042b185ce 0x13be10985cc85cf 0x1a222cac4d90b29 0xeb41ea48478596) (w 0x175c3158f9690af 0xd4255841890f3 0x3f945f58c7c9143 0x1ab607a86ac914f)))) (q (q (q (w 0x27ca463c6d113e9 0x14043a448d5935a 0x315c1de897c8a03 0x9147d9474983f6) (w 0x5ae1e6816a91d3 0x24e2098093095d 0xf3609181290e4d 0x15f2109c2131d35)) (q (w 0x28ea23dc58308f6 0x25122bec6e7087e 0x211c3014583866a 0x1c9e37380e1065a) (w 0xcc2197c32f0e61 0x1b9c12e8bf90596 0x112c41787268597 0xcc426683590032))) (q (q (w 0xc042eb86e711ea 0x147428c86c50022 0x621acc51f01be 0x1064393c6691c3e) (w 0xc5c2f285e30952 0x175c37380e10712 0x1464362827d0016 0x180a005c51f0a3a)) (q (w 0x1b9c005832d06b2 0x20bc225400b8bae 0x13341c9814f0032 0x4447a86030662) (w 0x2c36783610de2 0xa0c37385d70602 0x178c254872681c3 0x42418d88e30bca))))))) (q (q (q (q (q (q (w 0x1bbc37880e1065e 0x9f400586cf06c6 0x2e18085d70dce 0xa2c4778d830b05) (w 0x5c2eb825704ba 0x196c42340e18016 0xcc4145831b0bc6 0x5c18080d70596)) (q (w 0x180c47a84cd0016 0xc5e37385d701c2 0x8ec2f182a3063d 0x2d4437680188547) (w 0xcbe36d89f2865b 0x303c52543598da2 0xcb4755835906c7 0x53c06f844b0d9e))) (q (q (w 0xc5c151828b0596 0x38447a8603099a 0x1b9c00880170016 0x30b2005c3010bae) (w 0x122c18f828b0a42 0x178c22588e30cb6 0x37e004823d1ffa 0x1a245a590270fb1)) (q (w 0x180c02d84450596 0xc04373826111ea 0x1fca070c5d711de 0x2c07087d30136) (w 0x6c429891881c3 0x7d470543178446 0x267450a88950b1e 0xcdc19986d113e6)))) (q (q (q (w 0xcb43688a04865b 0x2482196c335128e 0x112c47a4317862e 0x2d2c12e8bf90d06) (w 0x8f47fe88e3063e 0xc042eb80e10012 0xcb418b836301c3 0x19a41c4828a865b)) (q (w 0x238c20a82a3063e 0x3ff406f85e50bc6 0x89413083f5047a 0x1b9c301860117f2) (w 0x37e00583010bae 0xe4471857d07e5 0x175c11d82a30bca 0x172a112c00b0602))) (q (q (w 0x10642f086a30d4a 0x1b3c2908559090a 0xe4c198832d06c2 0x15f413088f500b6) (w 0x2c18085d70dce 0x1f2a11dc0df0cd6 0x2c11d82a39946 0x172a11dc2250516)) (q (w 0x1a94367800f0ab2 0x19a41ae867d0d46 0x238c20a831f065a 0x8f47fe85e50bc6) (w 0x175c373828b0476 0x38406f866b0602 0x3ff422540e1844a 0xb2c47a805b07ea))))) (q (q (q (q (w 0x175c070825d0d06 0x37e06f800b0602 0x37c18b86d11239 0x24644aa88da81bf) (w 0x1e9400a40e18036 0xd84367851707be 0x17fc225805b0662 0x33ac6d7828b0602)) (q (w 0x1b9c06f80e10bae 0x2edc1f9423b8cfa 0x38143e543178bca 0x181c1308317047a) (w 0x3842eb800b0476 0xc5a11dc6e701be 0x180413083f5047a 0x38400585d70c06))) (q (q (w 0x1fb2196c6e701be 0xc5c11e83378502 0x16c165839286bb 0x175c1ae826111ea) (w 0x37c070800b0602 0xa8a165c32d0dce 0xb2c11d857d1ffa 0x1b9c06f80e1065a)) (q (w 0x269206fc00b0bae 0x175c0058317046e 0x3419a87ca81c3 0x28ea070c00b01c2) (w 0x19a211dc6e7088e 0x178c00783890cfa 0xe46658415063e 0x179201cc5d707e6)))) (q (q (q (w 0xa2c5988039134a 0x1804416825d044a 0xc0437386071c0a 0x37c11d80e10016) (w 0x1bec33440398bae 0xa2c367825d1f3a 0xc7c0078b310a36 0x17942f188e3082a)) (q (w 0x1b9c11283f5047a 0x8ec070800b0602 0xe4220843b0bae 0x25b4730400b81be) (w 0x10ec005800d0446 0x37c11d80e10072 0x6c48c400b8bae 0x2c3158d888073))) (q (q (w 0x37e005862b1266 0x250c070c0051afd 0x24d406f800b0c56 0x14c2112c00b0c56) (w 0x53c708850b0822 0x145469b82e707ea 0x1b9c06f8225088e 0x2c31380390602)) (q (w 0x1fb2112cbf301bf 0x1344423423b8742 0x9842a8860b137e 0xb9a11ec6e702ae) (w 0x89411d42a38236 0x175c28a823d0546 0x37c00586270602 0x18ac070893481bf)))))) (q (q (q (q (q (w 0x18ac4a180df0016 0x1449a40df8016 0x18ac06f8d8081c3 0x45419b40df8016) (w 0x37c4a14105820a 0x221a005c00b0c56 0x31206fc8850136 0x1782112c0b109f2)) (q (w 0x1584502423b87be 0x26c502423d93e6 0xc041a742a393e6 0x42439e42cb8662) (w 0x26b450886ae8603 0xc5e0f3885705a2 0x7fc68a89c5156d 0xc5c06e88ad073a))) (q (q (w 0x240474581eb11a2 0x56c389809b000a 0xcfc49941eb82be 0x56c00283178136) (w 0x7ac4fb432d82be 0x1404d832d131a 0xcb6078890683d7 0x16c2143c665050d)) (q (w 0x178a198c481090a 0x88c1a7c6570c66 0x88e00d89190452 0x16fc2e085671b89) (w 0x22411642299da2 0x1c3c15c870a8113 0x7360c081cc8573 0xe200dc01b1fbd)))) (q (q (q (w 0x255401c43618bce 0xe8636a85608727 0xc0220ac5a91225 0xef40c341138226) (w 0xc0628d848e830f 0x337a08fc209023d 0x6c5fe43bd8dd2 0xd7e38a835e8037)) (q (w 0x1afa222c4f908e1 0x1b94482444b8d76 0xa2630b828888e3 0x409a1a3c643068d) (w 0x7ec394448f8d76 0x146e30b87788a17 0x1632214c4930851 0x84415844238846))) (q (q (w 0x147e24c8e868563 0x23e2290c3b70e95 0x4bc3db455983e6 0x15f60f786408ac3) (w 0x160e4f086191461 0x163651886111449 0x16c64b7861912f1 0x179e52386151461)) (q (w 0xb5a2ffc6d1112d 0x13dc26a42d786f2 0x22ac30c88b48c17 0x27843108a468c83) (w 0x1a0e00783368ccb 0x175c7b082371f61 0x27ec04d89e88d13 0xd4e1a983268d4b))))) (q (q (q (q (w 0x1b942eb8629158d 0x140604b85008d5f 0x390a35fc7130e0d 0x1b3e0f383ad1dc2) (w 0x27aa373c5a90b9d 0x25e2378c09b000a 0x151c3bb470f8dd2 0x13e42d385cc8e4f)) (q (w 0x12dc25a870a8e53 0x1c2e5aa8704896b 0x118a162c2c51289 0x245224bc465092e) (w 0xb6c42b4731875a 0x145c6e5473d83e2 0x1de636a8a4a8e97 0x2512166c2cd0189))) (q (q (w 0x163c6ce47a58686 0x31e4092838e8f6f 0xb7c2ef857c8fa7 0x31e43c08cc300ca) (w 0x14843f2872b0e5a 0x2a343fe885718b6 0x4bc09287b10f3a 0x20ac419836d06ee)) (q (w 0x1bac05f8167106a 0x3b52032c3ad03ea 0x1cae097832101c6 0x1f5c223833b0aa1) (w 0x1614335872b003a 0x32b40a18a37048a 0x31a445e827718ce 0x1b9451e8291075a)))) (q (q (q (w 0x4ac46f81211462 0x59c36b806512ca 0xc840718a3d140e 0x215c3ce8521017e) (w 0x66c0fa88350f62 0x1bac4158a65151a 0xc8407180648677 0x6400a8b6480cb)) (q (w 0x1b143768c4b1642 0x12ec48587030d76 0x3c0c3468c5d0e3e 0x1eec40d84950866) (w 0x1dac3b787710eea 0x91476a824d003a 0x9dc6568a3719c2 0xda41e585b70676))) (q (q (w 0x29940cd88330f8e 0xa444158a8d18b6 0x38c0b3812f0dae 0x1ec442b85210642) (w 0x20d41d6879d18d2 0x1940fa80bf0dd6 0x219a219c6d10bd6 0x3c2c16d84431a9e)) (q (w 0x1dd440d84951e06 0x743b58771101a 0x33841228ed5049a 0x9dc6328cad146e) (w 0x24ec63386d10676 0x27f446b895b116a 0x2a3462d8a650336 0x4ac09082911056))))))))) (q (q (q (q (q (q (q (q (w 0x38c0b3812f0dae 0x1ec442b85210642 0x20d41d6879d18d2 0x1940fa80bf0dd6) (w 0x1b3418a41678866 0xe742968ae50d8a 0x163c15c43158232 0xcee1b78e4a8573)) (q (w 0x30ea1b7c4130a65 0x1ec4664443385ee 0x16445558e4c8e57 0x1c641058ae88ed7) (w 0x1f6604a8bbc8f03 0x17023f6c50f0b99 0x24944b147f389b2 0x206e2dc845e901b))) (q (q (w 0x17ee15582af0bf5 0x14fa416c7151f21 0xa9460f482f825a 0x258c0448966854b) (w 0x4bc6814089901a 0x1a7c14982dc901b 0x3c7441542938d32 0x211e2678f4685bb)) (q (w 0x1c02433c4930abd 0xed476885c10522 0x39144118c9b18b6 0x20cc3d88a8d0ffa) (w 0x78c79388351056 0xcfc04447018762 0x235e1c880889047 0x5246dc10919ad)))) (q (q (q (w 0x36ba18ec301063a 0xc32478c5d70c4e 0x1b544f4430d83be 0x1c4c2e548f5800a) (w 0xe0c1588f6291f3 0x24160fa8e4a8563 0x7ec0d48d9b0705 0x7d45b48c4c8353)) (q (w 0xe0e1e08382920f 0x12be283865d095d 0x315c1798a9f0399 0x24264dd833685e7) (w 0x14b470e8103066d 0x51c4dd49138a2a 0x18246f187d4922b 0x45c08383369233))) (q (q (w 0x249e62c8d26924b 0xaea4a4ca6f1ca1 0xacc33b82471a7e 0x26c4f842b3876e) (w 0x8542e742bb800a 0x253636a89f09297 0x2a1a4a7c43908d9 0x1b5c04441db83b6)) (q (w 0x55c0a7833692a3 0x10d42d384d492ab 0x13561998950886b 0xe8644283a1110d) (w 0x22b24abc6d513ed 0xcfc4a8495b8daa 0x157a4b0c94512bb 0x1ba40a78bf3109e))))) (q (q (q (q (w 0x124c2d18e0092c7 0x27aa4b2c515072a 0x1b544e749678daa 0x195c17a86b892db) (w 0x251217ac7150c4e 0x1b544f34627867e 0x1bc637889fc92fb 0x27ea4c4c81913f1)) (q (w 0x112c6c748f591ea 0x18745a1487990f2 0x41fc0e18280934b 0x380c6118280936f) (w 0x26f60a989ba8503 0x26fe456809b115d 0x1542484c9551211 0x2cf24e0c4410b5e))) (q (q (w 0x87a4e4c5971572 0x1104302421f8982 0x45462f44c18cfa 0x42418f467d915a) (w 0x4cc61249cb860a 0xcee1d2833a93d3 0xe962ba837b120d 0x27be54587f51b69)) (q (w 0x11cc302815d08e9 0x27f61d58e4a82bb 0x30a2500cd0d0ba9 0x139c4f74a1b982a) (w 0x377c189870493df 0x2722189c6ed0a2e 0x2d5c5da41e383c6 0x28a60998d4c9393)))) (q (q (q (w 0x13f42788e1b0891 0x28d60078d208893 0x576027805902b9 0x15e366852900ad) (w 0x1d32294c0150d05 0x7d484646839a76 0x642944a3b8266 0x1a6e34d88568a53)) (q (w 0x39a2053c741014d 0x349c3e78a438ce2 0x263404d898e94ab 0x240e4818a68931f) (w 0x28d2530c12f0499 0x15a458e4a35802a 0x4bc24845878b0e 0x33ec2df4a698fca))) (q (q (w 0x29ce33c8e6894df 0xee453bcb57123d 0x1e747284a7b8b2e 0x82c3734a879096) (w 0x158c06c83f28dcf 0x14a206cc52b1bc6 0x1dcc1fe4a8b89fa 0xd0e1a1808887fb)) (q (w 0x2a3e72883b91cfd 0x372c23b85190891 0x1f52549c40b0e96 0x24aa3eac14d02a6) (w 0x14b254bc8c503ba 0x35a254ec6ed0a5e 0x2e347f74aa58866 0x1641324aab90aa)))))) (q (q (q (q (q (w 0x2a1e5438c6e84cb 0x170a556c3df1b8d 0x1b441624ab7a0d6 0x104c5f04ac1926a) (w 0x1b541624ac3822e 0x24d4568c6d1158f 0x24a2571c94315ab 0x5343e54ae589aa)) (q (w 0x2bae4798d7c829b 0x250c56a89431266 0x24d2576c9430daa 0x148c6c182c515d6) (w 0x2542577c94315d7 0x31646aa4af5919a 0xe3a57bc0ef196a 0x2b9457b8cc31e92))) (q (q (w 0x138c25d8d270aea 0x129c49e892d03d2 0x20d43ab84e70d1a 0x24c470788330ffa) (w 0x16242c9894315de 0x63c0c244bb928e 0x9f45524ae59b4a 0x2f340fd81610f96)) (q (w 0x17ec3f24aa591ca 0x6422fdc7e307aa 0x17e414184970fd2 0x914131817b16e2) (w 0xebc16581d10fca 0x1f3c3da85fb0746 0x36343d187730efe 0x24f4496892b03ea)))) (q (q (q (w 0x1ec4258848b02be 0x1f1c4158803106a 0x24ec37588330ffa 0x81c5df417b913e) (w 0x133c5558aa502f6 0x108422084430986 0x1f1c374815504d6 0x148c2d786eb1066)) (q (w 0x35a4046417b8a2a 0x195c31d408d8192 0x251438a86b50d6e 0x81c46285970c8e) (w 0x110c26684c3011a 0xbfc576884702be 0xfa415286fe8323 0x41144a280c9018a))) (q (q (w 0x247c494864709ae 0x2444f89490b2e 0x16b4283846a83a3 0x231410381cf0192) (w 0x1134029805b03a2 0x2aac17f819100ba 0x227c5768931108e 0x20cc3fe87c70842)) (q (w 0x191c16241d18dd6 0x1ff449a8bc90daa 0x3a62131c6eb1066 0x81c63480c90a8e) (w 0x349c1df88c51252 0x113402984870b2e 0x36340e881910746 0x24b444f81e904c6))))) (q (q (q (q (w 0x1ff441a879d127a 0x24c455582ff108e 0x1bac41987c715da 0x6464a18421128e) (w 0x2ee4060805312b1 0x2320e8c847012a 0x71a131c84712b2 0x247c4628a9f0306)) (q (w 0x32426b850708d6 0x744131805300b6 0x2aac17f81910422 0x23945768931108e) (w 0x1ff43e3842102be 0x250c4a386eb1066 0x200c210893b1b26 0x250c4a386eb1056))) (q (q (w 0x227c1cb89b680b7 0x81c5b781e90307 0x6464a38141118a 0xb3c1c8825d0695) (w 0x19fc0e3c0af105a 0xbfc4d782830782 0x24d422381911282 0x81c6c18945058a)) (q (w 0x57c4728141118a 0x2bb44988aab0ffa 0x1bac41987c700b6 0x24cc4a18421128e) (w 0xf040e341919b12 0x19fc14182ff040e 0x309c1e68e34838f 0x100c79f85530f9e)))) (q (q (q (w 0x1ad404489390cba 0x24a426b833305ea 0x25240ef891f0b2a 0x26bc33f81c7118a) (w 0x24b44a08b9505fe 0xf2c0af88e5127a 0x2aac3fe88350eae 0x1bac41987c71216)) (q (w 0x71e4a28943128e 0x60c0f484bb0b81 0xc3427388c5040e 0x24d42208447038e) (w 0x2aac3fe8945058a 0x1f1c02d8aed1262 0x10844a386eb1066 0x6446c489331286))) (q (q (w 0xac40aa81a88307 0x33744db834b07b2 0x87a0e3c211088e 0x19c0e389351792) (w 0x117c23283fb00c2 0x24b418684e7118a 0x29940af88e5127a 0x36244998aab1056)) (q (w 0x20cc3e384211216 0x2bb449889470dd6 0x227c2b3894300b6 0x71e0c881830aea) (w 0x14fc59984b502c9 0x24d45e488fb0572 0x2a34532893d125a 0x20cc3fe87c71056))))))) (q (q (q (q (q (q (w 0x204c14b41658dd6 0x87e26c85b90eea 0x97683f81c30f95 0xe0c048814d0351) (w 0x844472825d0562 0x53448f88c4829b 0x111c10f846500c2 0x159c44f81c702ca)) (q (w 0x64448581830aea 0x24c45558d891266 0x1ff402d85eb15da 0x20ac4198a8d0f8e) (w 0x24b44a389430dd6 0x1c0202dc421127a 0x24b44a3814d8b2e 0x16c49586eb127a))) (q (q (w 0x2bc5aa8d7e82cb 0x23942e084d7011a 0xb4446281fb08a2 0xfec66e8950811b) (w 0x2c5404685b908be 0x23140fd825d06d2 0x1ff40fa815f02ca 0x20cc3e384211556)) (q (w 0x250c02d892b0dd6 0x34dc4a8408d888e 0x204c14b89468307 0x354427385b90eea) (w 0x60c5f083fb08be 0x7d4472893d125a 0x1ff44158a8d0bd6 0x20cc3e384211216)))) (q (q (q (w 0x250c02d892b0dd6 0x23444f8569088e 0x14e2046c9431b02 0x46429983fb1036) (w 0x15d444f86d70112 0x24d436a82c51266 0x1f1c4158a65011a 0x10844a186eb1066)) (q (w 0x104c0d88542811b 0x7ec0488be105ce 0x332c3f484628323 0x251c5f08d2707f6) (w 0x24f44968369193e 0x137c2df87c70842 0x170c36a8933088e 0x1bac41987fd011a))) (q (q (w 0x16c49581f51286 0x2c04f408d82be 0x2345d086d31272 0x111c36b80890306) (w 0x250c36a893311ca 0x1b54560805b1256 0x1c242fd408d9286 0x6a66c6877f0b42)) (q (w 0x14540d48c73113d 0x22449982c5126a 0x1b5c36a85f51952 0x1ec4210893d125a) (w 0x1ff44158803106a 0x162449586eb1066 0x23449d81f5128e 0x6a60b2805b1256))))) (q (q (q (q (w 0x1ba4165817b00b9 0x251c1d1809f0242 0x1dfc65a85fb071e 0x24b456685691266) (w 0x1144210815f127a 0x20d43d8808d1276 0x594462882b1006 0x25047688ac7126a)) (q (w 0x170426c85bf060e 0x20cc3fe81f50352 0x19c02d892b0dd6 0x132c0e6405d80c6) (w 0x25c79a8f3f0746 0x32406182d10866 0x17444f81fb18ca 0x23442388e500c2))) (q (q (w 0x2aac41a87b108a2 0x59446284210f8e 0x25045638935128a 0x6a42e084d7060e) (w 0x1bac41987fd03ea 0x24ca02ec05b1256 0xfec072852517c2 0x16fc02e846302de)) (q (w 0x108456389350352 0x1f1c41a875703ea 0x24ac37588330ffa 0x390a02dc6d100b6) (w 0x236415805d951a 0x22204fc6fd0111 0x140c47c40c38232 0x5962738b7e8233)))) (q (q (q (w 0x2220bdc5af1e7d 0x4441b741a9860a 0x19cc64c869e838f 0x1ec481d83d4839b) (w 0x87e4188821106a 0x97651e800513d9 0x1bcc116833f158d 0x1e2131c005045b)) (q (w 0x18645fd4297867e 0x17cc16e42b1884e 0x2a34116898f1c86 0x14d43758bfb1056) (w 0x2542116c09b13d6 0x28447b28ca10712 0x14d46f989890e26 0xae44ae898e8573))) (q (q (w 0x24cc30889f111ea 0x14d44f5822d0c2a 0x24ca116c09b1202 0xa5e04d8fc1052e) (w 0x57c116831702b5 0x26fc0828c0c8573 0x74c0f3825904a6 0x9143498323058a)) (q (w 0x19ac0f5860513e2 0x377472189890842 0x2d7442588ef0336 0x26b43cd879d0bae) (w 0xae44c783ad064e 0x240429a86f30c1a 0x26c5eb88d10266 0x4160af822d02b6)))))) (q (q (q (q (q (w 0x66e375823f1055 0x20ac0cd82970fc1 0x14d411681050dd6 0x79c078828e820b) (w 0x7ae5cb838e8337 0x222116c6371285 0xc7c04442978732 0x476187811c8573)) (q (w 0x22208ac1150111 0xc6404441098212 0x46e08d8088858b 0x222165c31b0111) (w 0xc0c04442dd866a 0xbfe1c3808885eb 0xd2211bc2370111 0xe740444303861e))) (q (q (w 0xc5e5818088860b 0x22218ccb7b0111 0x31cc044431b9696 0xc8e6338088863f) (w 0x222199ccdd0111 0x182404443359926 0xd2654a8088867f 0x2221a5ccbb0111)) (q (w 0x37040444383994a 0xe266988088870f 0x2221c7caa10111 0xc3c4d14391919a) (w 0xe7669c80888733 0x2221dfcdf50111 0xc3c77d43e99a6e 0x10ce7b080888827)))) (q (q (q (w 0x222226c8ef0111 0xc3c14a44659ffa 0x121e6368088852b 0xe3203cc30f00f1) (w 0xc3c589438d861e 0x12c635480888917 0x22225acd350111 0x6b404444cd9d56)) (q (w 0x56e187815a835b 0xe6a267c30f1a09 0x2134044439b861e 0xd761ae80888a4b) (w 0x22229cc6890111 0xc3c10141138226 0x2e00580888407 0x222187c7a50111))) (q (q (w 0x24640444315862a 0x150e31380888a7f 0x2222cac9cb0111 0x19f404445a191b6) (w 0x17e647880888b73 0x222189c3130111 0x1a4196405780ae 0xcb65c28c4e8113)) (q (w 0x91e12382d515c1 0x3d403383ff0659 0x31a46e48d5f15f2 0x164c30b8a67151a) (w 0x19b42738e690b12 0x1a64796896a865b 0x1fd440e83d3189a 0xb642c9832d0f4e))))) (q (q (q (q (w 0x7d4123897b1cd2 0x139c1d6866d0c2e 0x30746ed8528848f 0x26c469432d8e2e) (w 0x1f441f43ff91a2 0x13c4545407180e2 0xbd417f82b880fb 0x18267e7899c89e3)) (q (w 0x184626b84ed1f51 0x13b4308874910d5 0x1e4a313c1fd123a 0x4445e1463b9c06) (w 0x80c01883f48223 0x2bc428c844908da 0x1d2c6e5840b1526 0x380c083848287eb))) (q (q (w 0x5c73b89628893 0x371c4b283f288db 0xcdc36c87d70e26 0x1ba44798e1d0f9a) (w 0x39dc236851519e6 0x10a4346852888db 0x28bc47984308853 0x10c4517448397e2)) (q (w 0x10c647985151052 0x2b4c21884830851 0x378c26744298a2a 0x5c29780188863) (w 0x133c08e854f0a92 0x39dc28a86bb1bc6 0x14be75b87cc8907 0x10f471789a90699)))) (q (q (q (w 0x19b4046434d8e32 0x213c433854c8c8f 0x19f61ca831d02b2 0x70424985a30ac5) (w 0x1aec0ac83f30a9e 0x308400a41598cfa 0x38020e0c43d0a9e 0x3aba1a6c46d069a)) (q (w 0x9f41ad8e570e0a 0x14dc757418d831a 0x9e41608843043a 0x1f471384350d0e) (w 0xd340c685630a52 0x7042a2804f00aa 0x1aec6f1852b02b2 0x11b447985150cfa))) (q (q (w 0x56673b84290bd6 0x642d1848307dd 0x4419f80d70a9e 0x1b442d0418d9cee) (w 0x20fc19b8e010e26 0xd9428a84831bc6 0x9f60c681590b52 0x2d943e686d90b41)) (q (w 0xd9473b88f3073a 0x16a40bc8515072a 0xd346f1811c869b 0x14540c6815904fa) (w 0xfcc0a381c082b3 0x2b7c08188750a56 0x63673b851502be 0x237213eceeb1129)))))))) (q (q (q (q (q (q (w 0x26045228a4d151e 0x27c1b2827d0dae 0x11b4214818d02b2 0x182c00a434d91e6) (w 0x11d40d186a70ac6 0xd342848e010b9a 0x7042a2804f00aa 0x56473b8515087a)) (q (w 0x23cc42886bb031a 0x564083809f1c06 0x14247e14055831a 0x15418e867d066e) (w 0x6340ac8e03020e 0x14b473b846d0a2a 0x76c4cd40558a2a 0x15e42aa859e82b3))) (q (q (w 0x68e0ff8ec2831b 0x7064f2826313e5 0x76e46b871515e5 0x371a131c6190dd5) (w 0x15435f8e1d1cce 0x1eb4133824a869b 0xd6e29a8819000a 0x237c50384151305)) (q (w 0x92a1b2c9f5142e 0x99c4c688cb082a 0x376c74b88d887df 0x82c619871704be) (w 0x25a46e380551c3a 0x25c44b988c911da 0x13544ba43ef87de 0xd961b283ef1322)))) (q (q (q (w 0xd941ad8961133d 0xd9604d877886b7 0xeec1db86d506b5 0xf7a1adc2a9075e) (w 0x14546e38e49109e 0x14ac1ef8a828777 0x267428a88290b46 0x3954544853e87df)) (q (w 0xfbe372851507de 0x1782214c2c70441 0x10d620486590c66 0xc5449186c50669) (w 0x392a236c3050186 0x1a0c6f3448386ea 0x2cbc364852a8927 0x8a6692822889ab))) (q (q (w 0x14de16d81f712f5 0x2b8a070c0e11285 0x19a229fc5151502 0x2afc1198d13094a) (w 0x145c364840b1122 0x151636b89430a7e 0x11cc25284c31469 0x1b242058637157e)) (q (w 0x269c1c980810a2e 0x1454070453f8a7e 0xc3a070c53f0a8a 0x250c49a80050da2) (w 0x372c28a853f01c2 0x1464592811c81c3 0x102c29585330d92 0x52187c63301c2))))) (q (q (q (q (w 0xfdc21a80771566 0x308c36485170732 0x102c1c9852b0c92 0x253a187c30f0c66) (w 0x322a1ccc01509e6 0x102c18785250726 0xe6427f845487ef 0x119436483488733)) (q (w 0x102c1cc83f68693 0xc3e319830f0692 0xd262508a2912e5 0xc3e205863f061d) (w 0x28d21ccc1ab1c71 0x41021fbc5190a2e 0x267a21ac48900ee 0xb744a144658a86))) (q (q (w 0x2672279c9810943 0x91475c44ffa00a 0x40fc38d452582d2 0x1d2c10981b30a52) (w 0x285445d886b11ba 0x7d40f381f103ba 0x38444a830f133a 0x8b422a421383a6)) (q (w 0x102c7018c23107e 0xc3c50a874b00fa 0x38408e900488ab 0x3c14314844e8a7f) (w 0x146429f8009164a 0x14ac29981b30d92 0x1f402a81d30816 0x84c1878a150e96)))) (q (q (q (w 0x79443581d511ba 0x38444a84551176 0x132c038846e8367 0x13d40588c9505e6) (w 0xa0428083f680e3 0xe4c13480710a56 0x74c1878a450816 0x23740f9886b0426)) (q (w 0x6cc0f488bb03be 0x250a038c0e1112a 0x23cc50241b381aa 0x14cc0188d6283ab) (w 0x146429540318816 0xcda018c40b0062 0xc3c703839d0212 0x20042be84fe83cb))) (q (q (w 0x161c3aa87570f5e 0x26040998df9085a 0x128444a8a391386 0xb2c45d9083145e) (w 0x38403880e50186 0xc3c52288f3140a 0x250c11b88908427 0x84e20582131d9e)) (q (w 0x84c50a822d1525 0x11da109c0310726 0x28543a5807d045a 0x8b6018830f0816) (w 0x1c0a179cedd0425 0x2cb482283f70732 0x3dc405983c50872 0xe4c38f8d291f5e)))))) (q (q (q (q (q (w 0x8b42db8031061e 0xce412a863705e6 0x4cc096898111ba 0x14d407088950242) (w 0x200474680d484ab 0x18b42a087570842 0x3d4018807104aa 0x8b407088950426)) (q (w 0x250c00e8269107e 0x170426b84e481ab 0x1d343ab8a651002 0x956116803100e2) (w 0xdd41ccc3391339 0xd543f183988873 0x21c2ab875b02fa 0x1ff43d4819d0342))) (q (q (w 0xc443c7878b0ec6 0x2604011801f0872 0x9547b3869102de 0x3d40018a391386) (w 0x225406a88bb1286 0x29140388213045a 0xc42001c0e1061e 0x1d7c3c5819d0052)) (q (w 0x8b47f68002803f 0x2994845400383aa 0x8b403881690e9a 0x38444a88f3140a) (w 0x3b1c61340238242 0x1fd45ae8ed11092 0x19b43ef853b163a 0x10d2014c42d0b1e)))) (q (q (q (w 0x102c1c986370ab6 0x135c81f85291286 0x1c473c85c110d6 0xbcc1878a45045a) (w 0x3563fa80e1112a 0x8c07880291499 0x28e44e185230242 0x291411686f300e2)) (q (w 0x84c14a8a2f061e 0x2814070889505e6 0x142c435402391e6 0x3ebc73c898104f2) (w 0x293438f858f1be6 0x291411685b70726 0x281414a8a2f061e 0x38444a821311e6))) (q (q (w 0xbcc4ce87f50046 0x3b3c2a980d4833b 0x36d421680e50a3e 0x4b42c886091c9a) (w 0x654134819d11ba 0x28e44e1840b0a46 0x291411686f300e2 0xbcc14a8a2f061e)) (q (w 0x1fd43a688f3140a 0x38444a8213133a 0x42c09884b281ab 0x3c41ba816902de) (w 0x11444ce80d51176 0xc10980711386 0x23cc50280e1112a 0x1d343d3830f148a))))) (q (q (q (w 0x21c7a9816881ab 0x270c0788a4d0b1e 0xc10980711472 0x23cc50280e1112a) (w 0x1d341878a45045a 0x189c46e40038fea 0xa419b812d015a 0x8442a9852920fe)) (q (w 0x21ac26e851f207e 0x163c2df8e790b82 0x22ec1348397149a 0x148c3fa80d50006) (w 0xc40388a391386 0xc3c522822d0de6 0xbcc1098295145e 0x23cc50280e1112a))) (q (w 0x39c452640038046 0x28bc1878a45045a 0x22541798213052a 0x2a344798a0501c2) (w 0x14a2001c0030047 0x65481f8c270aa6 0xa6379830f0a46 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1031446374754361464),(2,139102516093015),(3,51509329287318229683830175380585627652),(5,127008962437172),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,77380587638373577205080233),(15,1032460128606800371649442119685),(17,1860112554481229944),(19,693328631907169929454030012421),(20,2821356001657097468887889653977580117269512258),(23,1157564208629350464),(24,1031441426146205816),(28,1966243),(30,59243416400319521383055493),(33,141574580417182622171313540291119479521305),(37,487302628465918862921066335602695125450796),(40,33853833920188962826453008),(42,123709488275657),(43,71637304380335269904613428),(45,60150258176829303877607449),(46,1860056472474886199),(50,2576165633193640785307732891901977),(53,8486403099393105141824),(54,1265568126448885833),(56,1031441426146066465),(58,15301812248),(60,1139537705760907317),(62,1080987620258488521),(64,7785431311701242953865),(68,10330505473189151449105),(70,1697926885889548343),(71,386605299501656585157741767432309592686596),(73,8707822583874506072197),(76,8855337975369738035254),(77,16979255381),(78,10330505479785952755729),(79,118211795460148),(80,918838238302544004),(83,14462598659850004193286),(90,959355790870757508),(91,14093884489946221633567),(95,314473343821889584590508974105),(97,117108525670452),(103,207993875794555024665588318212),(104,28412155085388391460806675),(108,619037123106312035833765601414),(109,8301994186211859808392),(110,1153060607929049247),(111,1139528367697231896),(112,125908377215129),(113,1491011),(117,15301804117),(121,702645112807268373),(123,13023815693936053395461),(126,25388475337673277540737030),(127,1044961022799651021),(128,999886538988003475),(130,626461740363005135755424489497),(132,117107988783156),(134,11806208975238846586912),(136,125908376821893),(137,959348643239198744),(138,86321663090740),(140,1139543211977195725),(141,117107988668468),(142,5756068780064155664437),(143,1013428127148531857),(157,111225344837124888237309997),(158,212945636025492529259076435972),(159,125357748330568),(160,12987079838376688607257),(161,1720444882952609847),(164,69521167687169556727668870),(165,3468379739159299039239),(166,113945944449108413187104799),(172,16107044928),(173,1139537709519003701),(174,70126220915305778919956615),(176,549710363957796167558068674705),(178,106691873013579375486484548),(179,2576165633193640807843323886100505),(181,84632186827337429963423764),(184,1139543211977121952),(185,13577884560991651110985),(186,876598),(187,80273342496821),(188,1108007568553976006),(189,8228229759804418359455),(193,7859209280796557885561),(194,1026930677478531177),(195,9334921798841399500947),(196,513186687580872898765867060572174262935560),(197,1153060608935755995),(198,20771337607270500553677534112361201693),(199,1085494519158989007),(200,4361245489508903837087314719416453),(201,11806208975238779346969),(203,11806335077677747380245),(204,9335052420825128099997),(205,96725429056282854917644313),(209,77380144799411770892738717),(210,2150158270771006118226982751887364),(211,812153048819403040219745271816),(212,12013690932),(214,76473007244405440105750580),(215,56826413324834500674486412),(216,8080394567646874599564),(217,69218862422772157221240952),(224,1139528367697567828),(225,7859159740101816459411),(226,633898146196763212205050273912),(227,117111746928773),(228,10268639286),(230,115465993148854618477428783),(232,569512871704852527901645709457),(236,10330613570575056158737),(237,1139543212245393460),(240,12986944728737795022865),(241,4685909887870908629023),(242,8449577176790337634356),(245,475416127657131489626027114516),(257,702645114753835061),(262,125354929758238),(265,1031441426146066484),(267,125358687854678),(271,7646782891502649991184493312344096),(272,1071983720276877513),(273,139103590490275),(274,68009715098090362155139208),(275,1950128462002315286),(276,36998185298977635240150162691437845901240288247840),(278,1031441426146066528),(279,32040297616812779986280454),(282,257515709381282286892631638024),(283,125905424130100),(285,71335183677961896652873934),(286,14363033720),(287,15237582609869884022809),(288,1076465876877131958),(289,13422362677),(291,172882219891467664330413567687934874132505),(293,9335016377178527531072),(294,1324114368627269638),(302,558512881428783188),(303,1153060607929049303),(305,206716307038281),(306,1035927981128999063),(307,139103321989303),(309,8191322758108935544991),(311,1000352269977598010409147957277),(314,1000352270494138392211066626080),(315,307041168527758110209454997532),(317,954843394345042041),(318,15302066200),(319,12101532538946816909380),(320,959377232085696625),(322,14905541226988472623148),(323,1153060606586658989),(324,13208440776058034905161),(325,102266259734690),(327,96725429056282854917668884),(329,61146779990770191806619569453269368848),(330,9335092916379678318617),(331,103915459944500),(332,1026937827123364040),(334,138548264091780),(335,1000352269977598010409483690016),(336,65803925514002631188444720421774032925),(337,139102583947384),(338,130302598029444),(344,4464575984432985858073),(345,1052357243690982083009507156015),(346,8412417925680925843484),(348,846774597487591476),(349,1139542655241158743),(350,1153060609606557857),(351,549703412597462412191520178318),(354,12684795956),(355,8855513641600037798089),(356,596759340149382546285063635079),(357,11074183220),(358,72240992360238507778736264),(363,11806479192864682352657),(366,12282306612),(371,1031442526463230085),(373,8194885795656482901271741005561885),(374,869296994543542434),(377,1135033014474580088),(378,12550823988),(383,103916399468596),(384,1108009218089869447),(385,105565331324981),(386,139100905775156),(387,4464621025928227135520),(388,14362124374),(390,38387859393790403114426393),(391,132506520821961),(393,5132058767558347808823805551616052),(394,76473413554718502403940404),(395,1153060609606262836),(396,851275997957562420),(397,1139514621251829812),(398,9076811512392852275335),(399,117112082505780),(401,968361341596360756),(405,69517920641329983772090441),(406,76473413541210451764281504),(407,14228103288),(408,123160269340877),(409,968391031027638324),(410,564565040962561218605871243316),(411,131951194325124),(413,4611978784842451255318),(415,14295392308),(416,231451358846998),(417,11342651444),(418,1139534415212847257),(419,33854018585804027250196524),(420,963870386418819095),(421,9445872479810115239988),(422,9335137992516717682876),(423,9335137994716479037604),(425,1396149423549374486),(427,36391186522030295863961056291794813060),(428,1736829),(429,4686031507602916499503),(430,4868352778273971378809521342300212),(431,9335137974920974426269),(432,139103590449315),(433,16913170556),(434,8322211925),(435,626470506219336877185846263984),(439,117111746887813),(440,14905446626656480772125),(446,1026935627428962436),(448,11806456674867552182297),(449,1139542110049198132),(451,959359089606967348),(452,959348643239198748),(453,9335137992517187002513),(454,76472970819349934425776181),(455,117112082473012),(456,118211795427380),(458,9076811512392852299977),(461,7933059304187845820469),(462,968391031362986036),(464,117661972496408),(466,309519165554746330809706455065),(473,10201243672),(474,1720444882952609823),(477,9076829532289255514262),(478,7932955736241568268447),(479,1153060607123234868),(483,1153045214095073481),(486,14647012049144898576388),(487,572008833883758614),(495,1031444175731146949),(499,6653432566578965862614287772098630),(500,7859209280796557885492),(502,8560329695528098078856),(503,8523409190181766955072),(504,117111142981785),(505,887298196832829572),(506,4706086072595116814132553457008693),(507,117112150016204),(508,124804368744580),(510,2150183033198864486649485104529412),(511,1139528367697281054),(513,99135754586070623149301765),(514,11953940565911115702276),(518,9445746393866841956512),(521,864795044049289269),(522,1013428127954034847),(524,954875284611965060),(525,1026932878649892996),(526,1026937276696404100),(527,71637415128354257066598598),(529,3579060206902842753046),(532,8855477612803018834121),(533,108202919607636518232317959),(535,2271773491464582780496249394085892),(536,64383048229635076452950069),(537,1040457421158686772),(539,9445746397715199418513),(546,8302016736099591921748),(548,64382863964861820549898374),(549,76473819441644812828483746),(550,9335097462319832473652),(553,1720441034192199711),(562,138546787123252),(564,9335034403677772824780),(565,8486484173537817460935),(566,76473413554718499652476980),(568,8523395679379462021252),(573,12839492374438441811996),(575,15053020595190753755202),(577,19647332212729982784610326),(579,9445872472114070831156),(580,932334193106534532),(581,633901773121796013633207205941),(582,13577312605488242360365),(583,626473528865958842727098843298),(584,8215069157966257656968425051930630),(585,38386973733878989976682516),(587,6653432566578965862610439078215684),(593,1035937873914699881),(595,1080973873006977129),(598,70126146921143557438939268),(599,9335137981520325779596),(600,1153060609002528820),(602,9445872508947844579380),(605,527420793604983371821698228249),(607,13577312602189103489072),(608,8892375605649576943782),(614,7859258840734296490036),(615,5756068781163868618805),(618,8560320691627378639012),(621,110510113488912),(625,12987016787980898795549),(631,1013431975908974737),(632,842263300809064500),(633,8053506100),(639,8053588020),(645,549700692145365843257385468049),(646,8486403077402872586264),(653,15237582624166085582921),(655,2515281262251981731508037960089628),(656,1396185707164606511),(658,6161460236192359563284),(660,131956026753228),(663,125354124558468),(667,279807698175895001061485166609),(668,574474002144062851230515363892),(670,14228062261),(672,28412966809682178847457300),(675,14647043593583743614985),(676,122060220711062),(684,29319845655362828647956497),(686,16912416853),(687,8043748802220925706402),(688,3800358072195683131399),(690,4685909893919564873760),(693,14228062295),(696,12987070831176427577376),(699,34154847921516098097430545),(701,2150173130585465956269840052797468),(703,255041944922882352690147565590),(705,9298194951023394496617),(709,12986944727639021322271),(710,9298194966416557285481),(714,959370085729984564),(719,2150173131189928875084353894891550),(722,4685896368825488080928),(728,8486403093895547002934),(732,7822090597270244720668),(733,2150098845719558013830939430526982),(734,12987079838376689000521),(738,626465669999504545310672756929),(745,9445746397715132317841),(749,138003139313814),(751,14093884491595690663998),(755,9298240003512342618217),(763,132506252222609),(764,1085494519158644788),(765,4505237867623886682807178226927844028261335069),(766,1076488417469587590),(767,138548666638360),(770,1071984270166769830),(776,435803256100726314392596783185),(781,9445872506201817268374),(786,99136086636478846428848196),(797,7859218285247033557112),(798,1139535514053419196),(799,14698586308),(800,8486403079601895841820),(802,12952993846),(803,13909417050858997686327),(804,125908376854661),(805,7268863929742976516229),(807,36574175444402937182822425),(808,1540300897656692758),(810,500916249433740747871160036878566971506754),(815,28412966787175725985407001),(818,9298239987019668201577),(819,4685765761687045275670),(820,1135039063399170220),(823,13208377720715449131055),(829,8449631224934608576665),(833,1265581318641999894),(834,131957436235982),(837,131407076245678),(839,117661972242518),(842,8456241204),(843,9335137994716412027049),(845,2576145827362085644315750748782624),(846,9335133494965008072892),(848,1031444175731179726),(850,1139536064413335652),(853,5192923328738667769889108981350545),(854,14499438108649850052614),(855,1040457422434017446),(871,38387453349227657217417241),(883,1153045214094958751),(888,1139537163924217958),(891,80273342496893),(901,9335178530957926088861),(903,1112515566226948150),(912,76470978287233507569860753),(913,11437553313091718209561),(914,108210667240147475707060256),(915,2150116177182228783602249391816713),(916,1013428127551193233),(917,15975452393708987047968),(918,1823994134176776196),(919,1842008532686258180),(920,38387195193896964582727702),(921,188574767759422),(922,65803925514002631188525785215066701853),(923,3547445),(924,15237582609869884022815),(925,21763099804354644795244548),(926,96718751551107551914565649),(927,3318029),(929,3547409),(930,1769972931565568044),(931,3568500366793346693032449944603238202729480198),(933,125908779966665),(936,3449113),(938,3514649),(939,3547417),(940,3318043),(941,3350811),(943,3416349),(946,3547421),(947,3468280650071825137689),(948,3547423),(949,29319845718415974894657558),(950,74357129229031411410845828),(952,3350823),(953,14352044320389790793794),(955,1783483730447679532),(957,1819512527466643500),(958,28412966877247718599942169),(959,14942340130748496445506),(960,1085491218744877215),(961,239478005799084820490659234402112782990398207102697478),(962,435580207154399965940830382033066233430045),(963,11252991316006586122306),(965,3416373),(966,3449141),(968,257520848017045989605989679112),(970,239478005799084820490659234402112782990398207102738438),(971,7637744768020833730696),(972,38386604753960420403027993),(974,3547447),(975,3252549),(977,12987079838376621506589),(982,1139528367697477686),(984,3547457),(985,1108005919286091926),(987,15237582618668124790857),(988,3318085),(989,3318087),(990,3318109),(993,314470925933311835585707712529),(994,3481929),(995,3514697),(997,92368775725188),(999,14610298737421724516418),(1000,968361341193584766),(1001,67294621715684885394545247845221556230),(1002,7932964730244871258176),(1003,1134987379439861884),(1004,72845455256526777952116878),(1005,1040453574143418569),(1006,2793793),(1008,1139528366354800704),(1009,11806353092076257116189),(1010,14905446628856040898589),(1013,4685909879623765975069),(1014,1085491220153893009),(1016,1335449),(1017,12986944728737727979552),(1022,3514721),(1023,10330505465492771381255),(1025,3383655),(1026,3449191),(1027,812155769086973621072208404548),(1030,10330505474288394600455),(1032,314466089898014497342797111321),(1034,257520848090801439051752808456),(1035,1589827299619561545),(1036,1139533859148005463),(1040,3481969),(1041,12953395252),(1043,1616862092596879415),(1047,12617996332615759814681),(1051,9445872508950864896200),(1052,572010484359241759),(1054,3416445),(1055,80273342496888),(1056,14130714927699797540944),(1059,126457260597391),(1063,1108009218089869462),(1065,1139543212379906212),(1067,11806488200064608370720),(1070,11806488200064943775769),(1071,959377232421355654),(1072,15089733919008555704326),(1076,4464580475937247166496),(1080,1026900988382969977),(1081,170982581846078),(1084,77380587593332083372925090),(1087,548888),(1088,119860593524856),(1102,69219231389185426411004063),(1104,116561655931021),(1107,314470925933374897526839713823),(1108,1396163717603188767),(1112,8264843959344669401113),(1115,65975060258871),(1120,1400689310483095607),(1121,125354795540508),(1123,138552693170260),(1130,15302557780),(1131,139101174472756),(1137,70126147164364328548991125),(1139,76171182140333495109787796),(1140,9076843046387409870887),(1141,9076766473643772076103),(1145,125908511531209),(1146,1139536064412590180),(1147,4888652519338559649412119413268620),(1150,373889326887302675329947213832),(1151,12986944727637813633041),(1153,334874739488324538909158410131055864651784),(1154,29318849481640505665331222),(1155,279803768724151304958333386777),(1156,72544072541029185182908548),(1157,12101532537847171063878),(1158,15791480342336852787280),(1159,36573843402994766131421215),(1160,11806488200064138469401),(1161,1080982122364346502),(1162,1040449725516685447),(1163,37222724788103240020365959704943403144),(1165,968391031162069127),(1167,12987079838375883300889),(1170,1080981019094589574),(1171,21103644608692608973194863281422131204),(1175,210560637919254),(1183,108210962388052655999623236),(1188,572010482681241625),(1189,1153045214564720797),(1190,131955623403632),(1193,72846304058987637320040653),(1194,1080982120351064196),(1195,14228111481),(1197,116558702518300),(1199,197370860912734),(1203,126458065264742),(1206,116561655308360),(1213,2292184663456931848695686485114912),(1214,123159530381408),(1219,125356540370998),(1220,1139533865389334624),(1228,2576128492272046993798201755557932),(1234,279804977834523933116106801160),(1238,15302557817),(1239,1139543209829318818),(1241,6653437518339196800118881595760708),(1242,11806208974138932191257),(1243,527419282152768146927441199217),(1244,1139543212245655740),(1245,1040449725516660871),(1246,1040449725516734599),(1248,74357461270451130555687062),(1250,1153060609002676412),(1252,314470926228504788307146055712),(1254,1026930674324349033),(1261,1000352270494138392211066683424),(1268,84628017399257081986621460),(1271,34155733464316877956636703),(1278,2398346975798601441302),(1280,633901773527669425848630968480),(1293,74357498236005668173193351),(1295,9076820505846399418518),(1301,83567179104280),(1302,1080990362527146057),(1307,1720444884026400827),(1309,38386973855493774786355225),(1311,59847953106111429574983815),(1313,314470925711982435748956061728),(1320,2398346975798534316054),(1321,1540287703718486089),(1322,539028372989374369486206884551102074175520),(1323,139105000063037),(1324,2892057),(1325,1720444882952577055),(1326,28412966809682178847457288),(1327,3579060201952221798408),(1328,88859811125189551979700247),(1329,12618009843414641926169),(1330,3383639),(1331,3383607),(1332,25577460692159741781977912399438903222636397125650),(1333,154485544902678),(1334,2287643980713353723924),(1335,38387453493361539474243616),(1336,1071984270166614182),(1337,314466089897960461844319952928),(1338,1720444884228038718),(1339,38386973864497125548875801),(1340,138553766936697),(1341,4685909887870237401113),(1342,999917329071923353),(1343,3468379716618840883220),(1346,9335137992516583399625),(1347,4685968444011242053657),(1350,3383679),(1352,900799098364567561),(1355,864783498035339289),(1356,8744711522236567945300),(1357,140754468921580),(1358,626464763342024317485643481222),(1359,869299742987010207),(1361,725145517147291678),(1363,1013428127618302111),(1364,10268639296),(1366,1031444175865422030),(1367,38387564200849228897583136),(1368,1153045214363123871),(1370,15200626076827186176032),(1371,29319845686869884097708052),(1372,1445708813008764960),(1373,31435871731111196889497625),(1374,3416405),(1377,968391031631618181),(1378,227055460081734),(1380,4169401060404111065105),(1381,1040449725517078678),(1383,16913301625),(1384,11275280471),(1386,14362673273),(1387,999917328266420359),(1388,1720444882952658999),(1389,38387453479834795660148768),(1390,8486529217774857560160),(1394,72845713664088188186992745),(1395,122060220457095),(1396,1153054010859135136),(1397,117111478616185),(1401,1153060609002873020),(1402,118211795427449),(1404,262470492037476332793191841836),(1406,7933005284632488460420),(1408,14430150804),(1410,9445872479810987868322),(1414,1044947826982305928),(1421,1445725306958438462),(1425,4685765761687045324832),(1426,1044961022799683717),(1428,1396185707835744294),(1432,9076816018191838306482),(1434,572004986129932319),(1436,4685981958111276752969),(1439,3449161),(1440,257520848090832965900827885576),(1441,279805884528888644087987830792),(1443,12987016787981436035104),(1444,572008833883758630),(1449,9335097462319832735908),(1450,1139514621251829917),(1451,194072325898302),(1452,549703412597448901392638066830),(1454,3514711),(1455,2810167),(1456,77380587593330982787858601),(1457,572008834085085222),(1460,1589806406750928928),(1461,29319919527907518889558048),(1462,1153060607123554492),(1463,12987016787981905764384),(1464,130868433726703586047631365),(1468,99136086640987943144570948),(1470,279807698175895011507852148768),(1475,1860056469454905382),(1478,756683907134595081),(1480,29319845686869884097691656),(1481,9335097462319832473764),(1482,1157564203730337856),(1483,864776896871931929),(1484,27808430103891370167140360),(1487,475422778704764485921533329460),(1488,36573843402994766265679897),(1491,19647332181193240051105812),(1492,11437274089914821238809),(1497,14295908373),(1504,16912810037),(1510,959367336615452819),(1513,4868332964281059952614886513688712),(1515,69824827285535),(1516,8080520668986331078804),(1518,1108007568553975958),(1520,118211795779732),(1522,99136086640974748803276808),(1523,72845455265533977341075592),(1524,1720444884228038750),(1526,105565935476894),(1529,118210789040275),(1530,968374535333118072),(1531,314470321470415540720478142508),(1535,1153045213423935648),(1537,9445818456958974943392),(1538,1153045214363574432),(1544,16913170553),(1546,9076843046387410083975),(1548,99136086640974748669124625),(1553,14295474323),(1554,10330469431197724491796),(1555,2515281262251981731506388558430236),(1561,1139516821281816738),(1563,4685909891719199383574),(1564,1130533264211607716),(1566,1153054010859307215),(1569,633901773896658357116426952914),(1571,238048428613670),(1574,106389641527147772022104089),(1576,3579051193653321211912),(1578,4685909891719199383577),(1579,869296994543485073),(1580,14647012062339038109700),(1581,1720444883154198590),(1586,1139531116677685405),(1588,1396149973036507155),(1592,131957436039345),(1594,1004420928095117432),(1595,74356870952119471957000312),(1599,886430055307623966930042232936),(1603,13577871053491706593360),(1607,1396149973036556313),(1610,515043811359123902082040602744),(1611,968361341193584760),(1612,210015244132399),(1613,1720444882952527919),(1614,106695636640247375703777288),(1619,1396146124343336982),(1620,108211847831768195266109472),(1622,1396149423549374502),(1623,1153045213558087833),(1624,1080990367828877417),(1626,168797668150216573936684183442075429158916),(1631,68916298890444174362026125),(1633,4464580457792821952520),(1636,11806488233050628382752),(1637,108312969494662),(1638,99135754568056224505602065),(1639,633893310235212324460085911713),(1641,118211795386437),(1642,1040449725718405270),(1644,3088713),(1648,1720444883154100286),(1650,8892371093253319286929),(1652,1153045214564835529),(1655,702630269400129597),(1656,8191322758107928494200),(1657,968389382095954055),(1658,1950094376940568608),(1659,35727322797486039980923081407970091016),(1662,9335115446478148223133),(1663,7933018794881413316728),(1664,227053312335894),(1667,1130528865091420360),(1668,119860592836685),(1671,122060219670551),(1672,8892371093253386739848),(1673,1085487370991116408),(1677,609133602644441514852582883474),(1678,12101951378659562012680),(1681,2941239),(1682,122408425186410819356295234),(1683,119688342092277903713206338),(1685,4685936917165254303791),(1687,29319919473846178935898120),(1693,1860056469454905366),(1694,1044949476249747589),(1695,13208337187765825708079),(1696,38386973832963681350451225),(1698,38387564200831634563792928),(1701,53198639737299335484866695),(1708,1396151622303997977),(1709,1067478469435760772),(1710,4427655474687265660953),(1711,421967749342159459622661945971799740268548),(1717,981899631557910648),(1720,12986944728737324933137),(1725,1035950524204638342),(1726,15302197369),(1730,1860056472676524094),(1731,1139548160853377249),(1734,12986944719391476154397),(1735,1153060609606951141),(1742,1860043277261791305),(1745,14093884491596093440062),(1746,1035937876733272169),(1748,1139548160047677613),(1749,1736872),(1752,138003609215111),(1756,1085497268072390820),(1759,1108003720128938134),(1763,14430150852),(1764,1720444884026351671),(1767,1540287703248609302),(1768,77380144848956865694474416),(1769,141302345244840),(1772,4612122917624860639254),(1773,140752589545632),(1774,1540278906014588953),(1775,9224480049372071608498),(1777,14295908485),(1782,11806208971389683367967),(1784,12544222866020157857817),(1785,38387195238940657437827097),(1790,1153060607123661005),(1792,1153054010859307209),(1793,117111478526085),(1795,1031442526463664276),(1799,206716307120201),(1802,118211795460249),(1806,14430150789),(1809,1396185707835744278),(1812,111225344864159680946511889),(1815,122060220211335),(1817,1153060609606557853),(1818,10330415389101976133654),(1819,1139514613868953628),(1820,1031441426750709908),(1821,1697904892972556313),(1822,1135039063399170237),(1823,15680241429891399680048),(1824,1040449724912705683),(1825,1720444884026400823),(1828,1108003719927685270),(1829,2398355985748178763798),(1832,1396185707164459033),(1833,14093884491596093202487),(1834,1108007568553951367),(1836,999917328669073543),(1837,170434436251703),(1838,74357461301979076927676551),(1839,9335137996365948010660),(1844,38387453493361538668937248),(1849,72845344589573134576918664),(1851,118211795853513),(1852,12987016787982039588881),(1854,74357129229057803783684231),(1858,140754468626620),(1860,75564874335441879613825181),(1865,9335137996365679403184),(1867,1153060606586691772),(1872,13208364209366677250121),(1874,10330568524683177787400),(1876,15301853305),(1881,15301845112),(1887,15302656096),(1888,16912416869),(1890,1040455223410417811),(1896,1585320401457225760),(1897,572010483352567839),(1898,30830043577577798159613956),(1902,16912416821),(1903,15301804085),(1904,1724914395572043808),(1910,122060220588179),(1914,14905446628856175190060),(1918,74357498236005668642668679),(1919,8560329705974398263431),(1928,9076870068535266394247),(1929,8523332621290513662121),(1935,954875284611965077),(1941,1697926886091186270),(1942,15089914069593136472110),(1943,38387453493357689371549721),(1944,2535563670948496279326200072478766),(1951,119860593524904),(1952,4685981958111478079561),(1953,34154847921514998585786385),(1954,702645111263600673),(1957,1720444883556900943),(1958,18610672720312785016853349397329739785),(1960,111225344864159681416372293),(1963,14905446628856040955950),(1969,53199193144132843315757192),(1982,77380144857960215047700649),(1984,1720444884227702831),(1993,824246153117728888),(1994,74357793388417197140197542),(1996,12987016787981905371153),(1997,716156463525953656),(1998,74357830281905344559308966),(1999,1013429776952729720),(2000,1013432525396369528),(2002,8892344073304957091960),(2006,9335137994716478775460),(2007,9445872502350774812829),(2011,1860052621164208150),(2015,139104060465340),(2016,15237582615368918556697),(2018,8194407950801318875095517702299680),(2020,711638568166678583),(2021,1153054010859167904),(2022,19647332235236435579535368),(2026,77379554427030319830114424),(2027,4169401061503622692881),(2037,4888635188480499354405059534512278),(2038,65977208004695),(2044,6862963503626974257287),(2045,1080989262948409417),(2049,67704531911908040614010953),(2055,9445872508947844579485),(2064,139104060399804),(2066,1860056471401144375),(2068,549700692145365843807275499662),(2071,433311053604868139712348897324),(2072,1153060609606852813),(2078,1000352269977598010409617891360),(2081,10330505479785952739345),(2082,1130507972356915350),(2087,15089945617330784911409),(2088,33551454927356013437829124),(2091,1035953272043544681),(2113,1040457422299799716),(2114,512564606734553706001419346056),(2120,9335183021915317543032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715844 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa41fb811d1c71 0x35ec26580110012 0x137419881b301c2 0x39e42e0886b09ae) (w 0x8c3fa85bf1da2 0x281414a80030b0a 0x8b42db82f311e6 0x28e403880310426)) (q (w 0x38452289c3112a 0x254c79f4003861e 0x466d2818515ca 0x378c29680d70ed9) (w 0x1b9442783010b46 0x23946d284a70022 0x1fb2011c51500aa 0xa60b4816b03a6))) (q (q (w 0x1b5c08d40319766 0x55c0a787cb06de 0x231479f8a5b1252 0x16142d485a7128e) (w 0x8c375882b151a 0x2ecc02a802880e3 0x1bac41a87570242 0x145457a88770046)) (q (w 0x168c018407180e2 0x1d5c28a812100e2 0x21dc01186eb106a 0x1732018c05515ea) (w 0x135c46280718412 0x118c22f812b171a 0x14ac07283fb0052 0x1ba449489310a5a)))) (q (q (q (w 0x14542a4854b0842 0x20cc3e388350eae 0x2bd443b80230dd6 0x10ba014c03100aa) (w 0x5a464d82910246 0x24ac54b891110ba 0x1a45c680630bee 0xed4346840308c6)) (q (w 0x296c4944087918a 0x21c210854d0dd2 0x1a84295893907f6 0x168c4628b0101ca) (w 0xa42c285a90b4e 0x1ec428a8031128e 0x20ac54688350eae 0x8c37588330f8e))) (q (q (w 0x1544988af510ee 0x45c71a889e8053 0x36fc1c387cb0242 0xc6374891b17e6) (w 0x2fa449d84470305 0x239452d89290062 0x20ac54688350eae 0x2bd443b80230dd6)) (q (w 0x24a2018c0291282 0x4840958bdd0dd2 0x2a5c6e985ce810f 0x1614043816903a6) (w 0x20d43ab81b90062 0x2bd443b80230dd6 0x54c403403181ca 0x1aec29580d907f6))))) (q (q (q (q (w 0x2a745e040d58a2a 0x3540bc8e5507d2 0x2a9c26b85050a52 0x23940b4816b03a6) (w 0x39402a89310a2a 0x135c03840d58b52 0xfec60c845f10aa 0x4842a484210a56)) (q (w 0x24c428a85a901aa 0x251a038c94100aa 0x1d5c03888c50062 0x1bac41987c7106a) (w 0xa457a88770046 0x2312018c5150a5a 0x74c1048169010e 0xfec60c88550e52))) (q (q (w 0x169c58080e51b8e 0x1f1c01489410062 0x1bac41a88330eae 0x24c457a88770046) (w 0x1cba011cad500aa 0x357c1174029808a 0x11627481e08063 0x5ea008c011094d)) (q (w 0x336466640718b5a 0x4449a40878dd6 0x27c49a401195a2 0x2bca06ac6d715a2) (w 0x235c1e58941172a 0xc1a06bc6d1128a 0x227c0f489310976 0x366011893701aa)))) (q (q (q (w 0x35f406c86d701ad 0x1614135892881af 0xc1c462806500b6 0x7a449e830d0c42) (w 0x151c2c2873481b3 0x1ff4462816d04d6 0x20cc0a689290eae 0x1bac032805b106a)) (q (w 0x42e0f4892d127a 0x195c372831310a5 0x25140c28da50022 0x3644a086d70da2) (w 0x227c06b892b128e 0x24d428a893101aa 0x46011893715a2 0x58c09e8049034d))) (q (q (w 0x39407780e70216 0x227c03288330f8e 0x2b4449a851501aa 0x24ac00886eb029a) (w 0x24c449e894701ae 0x42e4968023126e 0xa14377828d0515 0x24ec18d85fb0e0a)) (q (w 0x1f2c51f826104b6 0x136422b80930efe 0x1704283865d019a 0x18c2c28071027a) (w 0x7ac0308067171a 0x5bc6c6826b02aa 0x1ff446287a30216 0x24a43d887571006)))))) (q (q (q (q (q (w 0x20d44158833029a 0x44375806500b6 0x1b5c4a380d91282 0x24f40f480d71256) (w 0x24d428a892d11ca 0x24c4368894515a2 0x35444f8023126e 0x441c888768023)) (q (w 0x2bac36b8ad1126a 0x8e2738e688023 0x120a02dcee114e9 0x250a038c3ab026e) (w 0x7d401140118022 0x460088daa8127 0x6da06ac50f086d 0x73206bc091022a))) (q (q (w 0x20c4410882b151a 0x42e086886881b3 0x1f8a086c6dd06c9 0x1b54526411d875a) (w 0x293209bc05513ee 0x282404d89f7000a 0x26c3474137826e 0x62c294414f8a46)) (q (w 0x2ffc0708caf02e2 0x2812070c7170432 0x3840e0809b029e 0x53e002889481c3) (w 0x386070888701be 0x1540b1c3b31109 0x42070c0e1068a 0x12a427e843b1e26)))) (q (q (q (w 0x13c05c82ce82d7 0x1bbc2ed828b04ca 0xf841f283dd0e06 0x9c401c821b0e2e) (w 0x154190841f08de 0x13f425482870dce 0x1204342871717fe 0x2e6330816b0cba)) (q (w 0x31fa0bcc0eb13e5 0xee4647860f1a46 0x26b45518a23145e 0x15407081370b6e) (w 0x19740ac866117fe 0x2e40b587170796 0x1c5c12f85c48173 0x1c5c05c83c702b3))) (q (q (w 0x5ae1f087068173 0x5ee05c8717081a 0x5ec0ac816b17fd 0x1a3a05cc7170172) (w 0x2e40708137020a 0x4209bc0b90546 0xbec7be41599046 0x56436b8ede82d7)) (q (w 0x5ec31b83f482f7 0x134410a816b0072 0x57c38b8ce91bb6 0x5ae0ac813701c2) (w 0x17520bdc74b0915 0x1c5c0c5807d199e 0x16d437682bc80fb 0x1f4700878115d2))))) (q (q (q (q (w 0x57c38b816b02f6 0x56409b80b901c2 0xb84008407d8022 0xca412282cf0173) (w 0x29b43a683a314ce 0xe4070c28b02d2 0x1c0c4dc86630dde 0x13441a483e10e0e)) (q (w 0x74c19085a709a6 0x4de38b8ddb0416 0x1c0c33186ef01c1 0x38601c87170e0e) (w 0xf8c6198525059d 0xc841a480e107b6 0x38601c820b03a6 0x38740b5c4cf0a91))) (q (q (w 0x132426384c301c2 0x32bc09b85cb09ee 0x39438b8ddb042a 0x4de36282bc81c3) (w 0x120403e80e10532 0x14b2070c7171bb6 0x1c5c6ed80e1026e 0x4de2d585d281c3)) (q (w 0x172c29684c302d5 0x169c70e85151296 0x38444a8005110e 0x1b5c29e8717195e) (w 0x5ae03e824281c3 0x2914517844b0021 0xa1c30e86130dfe 0x122c4408a231ab6)))) (q (q (q (w 0x371c70e825f123a 0x1b5c29e83450e2e 0x5ee03e80e102d6 0x185c5178aa902b5) (w 0x5ac1e58a45140a 0x22020b5c6d702f6 0xbec74982a3106e 0x5ec0b5860d0e2e)) (q (w 0x4403e80e10dae 0xa8c5b08ede82d7 0x5ee07080110e2e 0x186a0c1c5a31101) (w 0x197474986b50bfa 0x220410184cf1bfa 0x97c296839705d2 0x387428a834d135e))) (q (q (w 0x1f438b891d0a7a 0x1b5c0bd834501c2 0x1c5c74b8b6c82f7 0xf842458a00830b) (w 0x5ec070807d0e2e 0x17420c2c185090a 0x23742c280af0a26 0x293416787991672)) (q (w 0x29141f083d90d0a 0x277c2138abb048a 0x22ec00882ed145e 0x56c0b5807d112a) (w 0xe1471986d7140a 0x14a437687031866 0xe438b80e1030a 0x122c1c6416b82f6))))))) (q (q (q (q (q (q (w 0x1f438b816b04be 0x5ae36b853d01c2 0xcb20c2c6d70545 0x86438b87030dda) (w 0x6120cec16b02f6 0xd5a0c2c16b068a 0xfdc62b852d0206 0x37f428980a10a52)) (q (w 0x61450085d50222 0x6741c283971866 0x5ec01c816b0432 0x56403e871701c2) (w 0x1a9436982a280fb 0xe3c0a7888681c3 0x44607087030d8a 0x215c64c80630b75))) (q (q (w 0x212c4f4816d0326 0x299c3ce87550f4e 0x4cc19080e30f36 0x53e19381e7075a) (w 0x267452688bb075a 0xefc00281331472 0x5ee18489fa82d7 0x384088807d02d6)) (q (w 0x11b40a788ba8223 0x15dc46e886b0412 0x291409983ad17ae 0x225451c899d149a) (w 0x3841a1817b000a 0x38603e81110e26 0x64a088c0051359 0x4cc7db414f916e)))) (q (q (q (w 0x22541b4814f0f4e 0x38418281111176 0x5ec03e8111133a 0x8140b840e18686) (w 0x1b5c76f80e0829f 0x3a5c68340e181c2 0x420b5cb6d0e06 0xaa45ac40e181c2)) (q (w 0x61632e86b482e3 0x1e411f834301bd 0x142db89f7033b 0x26c12586eb1056) (w 0x36144ab41a180fa 0xf441b489b913e2 0x440d086f10f62 0x1bac41a882b01c2))) (q (q (w 0x1403e809b0496 0x6841d689568343 0x1f404d824b000a 0xaec38988788343) (w 0x240430c86210de2 0x11a20d3c09b000a 0x228401980dd044a 0x10cc29c83ff16a6)) (q (w 0x27dc03c8739046e 0x21e44f882db10c6 0x24042db85d70c56 0x1f404d824b000a) (w 0x1b5c1a140dd85a2 0x1bc42138e3b01be 0x20ac002845101ba 0x440d386eb0342))))) (q (q (q (q (w 0x67437840dd81c2 0x1c4c4f889f70a36 0x20ac00285b701ba 0x38400881a70dd6) (w 0x26e03e809b0496 0x408206ec1330e61 0x14147cf80a1054a 0x1c2050c0c90182)) (q (w 0x40943d3407183ae 0x67619e801081bf 0x6863068eff0021 0x77c09583b914d9) (w 0x1ec037883e834f 0xb4406081b38022 0x64608b81908183 0x1b5444280050bfd))) (q (q (w 0x7061198010836f 0x420e6c6d11129 0xb7400841d58c6a 0x78612b801083af) (w 0x119c22f80210051 0xa636a89708043 0x2932042c0850021 0x4f20f5ca050656)) (q (w 0x316415042038092 0x5bc0b48d8d00ce 0x2d82105c7550ffa 0x1c3200dcd8f0036) (w 0x21cc19342119082 0x19b402e87a6842b 0x85c00d801080bb 0x1a3c502401b8e26)))) (q (q (q (w 0x85c34b8010842f 0x8663178010842f 0x4210dc6390021 0x964008407380e6) (w 0x8b611b8010844b 0x42119c2b51155 0xc3c4e9423784a6 0x288a129c9e70487)) (q (w 0xce400842558006 0x96662186fe84af 0x157a12dc3e90571 0x10f428a8e77153a) (w 0x996848870284c3 0x8e52680231489 0x187c501821713f5 0xd6c7c042178c42))) (q (q (w 0x185c3108a2e84d3 0xa1e220852884e3 0xa567a288b11111 0xad646e81dd1129) (w 0xaee45d81e71129 0xaf6457800512b5 0x145472a8e1d0ed9 0xb8638989c485bb)) (q (w 0xba64b980050f59 0x1c12176c6d51301 0x12642bd42f39872 0x14bc111829c8603) (w 0x397c14e422387e6 0x75466583f9066e 0xe6c162429d866e 0x2c047e581ab0fe2)))))) (q (q (q (q (q (w 0x1bdc490871302d6 0x88c14e841d0836 0x42111c3f3066e 0x21c448e427384e6) (w 0x3eb4008429d87e6 0xa7441f86d11242 0xfe419b8ccb07e6 0xa741b08870853b)) (q (w 0x9ec05a891d0fae 0x9761b2825c816b 0x16e20c3c30b030d 0x16bc72c427b8712) (w 0x4de1048136853b 0x37b2082c0050209 0x1541b341dd83ba 0xe601c835c858b))) (q (q (w 0x26da184c3ad1209 0x3ec00f430b83f6 0xbbe1778010803f 0x42178c2f10021) (w 0xbe400842318462 0xbee17d801085f3 0x42186c62b0021 0x18c400843138c6e)) (q (w 0xbf617e80108653 0x42172c2e50021 0x22c00842e385c6 0x1fe03f80108117) (w 0x4203dc07b0021 0x1dc008406f80de 0x93e127801080ef 0x42128c2510021)))) (q (q (q (w 0x20c00842398472 0x9b613680108107 0x20fa008c3430021 0x159c2c540b5816a) (w 0xcb611685e48657 0x179205ac6f70169 0x754196433183aa 0xcf664c80508673)) (q (w 0x26e29a809b1311 0x178c20486bd18ed 0x17a42078c970bd2 0xd260ea86b28687) (w 0x17d21abc5971021 0xb94145435b8cea 0xbc57942f185e2 0x2814213882e86bb))) (q (q (w 0x169c0c1436193be 0x14b4679863a8307 0x2b0c4f943678a2a 0x27942d488d086df) (w 0x196420885e8870b 0x21ac5488be4870f 0x4cc322438993be 0x1614090850a871b)) (q (w 0x37745298dcf1302 0x31a1c7c427123a 0x178a026c0cb009a 0x273a063c5d7061a) (w 0xfbc4ca4393800a 0x286c69e80b48733 0x18a42eb82c7098e 0x88621d86e50442))))) (q (q (q (q (w 0x1812163c2d104e5 0x2c921d5c43f044a 0x8521d9c30d0bae 0x39ca10ac3b90256) (w 0x14c6df43b585fa 0x3fe441f404f809e 0x72c0e7817f0302 0x72e0378d4a8303)) (q (w 0x73e1d786770e19 0x185430c82431425 0x160a121ca0d15ba 0x3e721d7c58d061e) (w 0x2d21dcc219046e 0x3e00780150032 0x25c200ac5a71879 0x664c6807d04ce))) (q (q (w 0x17a21e3c2f10d69 0x3a1ecc1d5045a 0xf6e6018c051f96 0x70404a82ef054d) (w 0x198c0e085e287bb 0x1cc03f81768383 0x1fe0b989d880e7 0x11fa0b9d04f08fd)) (q (w 0xa4409d41779e5a 0xf860eb887a8277 0x1b3415c43e383ea 0x25c056852887cb) (w 0x14a2056c04d0192 0xfa6056850509f2 0x2d21f7c0b1001d 0x3600b800d0026)))) (q (q (q (w 0xb1a009c66307b9 0x7a42714017848a 0xa9c2528510858f 0xa9e04a80cb0f2e) (w 0x32a1eec22504e5 0xfce0fd809505de 0x8940378153147d 0x12a471e43f5888e)) (q (w 0xffe72a833687f3 0x39f2201c2f51661 0x1a47a6440982a6 0x1bc03d8336881b) (w 0x107669f87e4881f 0x3c05a80970395 0x75413941918322 0x7ec0c8441f845a))) (q (q (w 0xc2e1fa830a885b 0x2d41fd810717c1 0x1544210844716f2 0x1d1a083c51512aa) (w 0x89477e44338f2a 0x10de3e98490886b 0x9aa21cc11705cd 0x7460b081fb03a2)) (q (w 0x133a21ec3df17c1 0x574041852d0892 0x145421d8cd508e6 0x3220aec00d080e) (w 0xfbe0fd8e7307de 0x39cc1f784fb001d 0x390c0ba440785fa 0x1eec4d944498c86)))))))) (q (q (q (q (q (q (q (w 0x113e7df8e5e8897 0x183482b85830cae 0x1f642d7902888ab 0x7ec0aa84fb0162) (w 0x2dc57c40b1801a 0x19c404940b797ee 0x164c52144578b26 0x1ec439b828e88cf)) (q (w 0x11a60fd8406851f 0xaac623446d80c2 0x19e43888adb1096 0x21aa237c3ad0b26) (w 0x11b6821816f08da 0x164c26c86751cd1 0x20044058ca888e7 0x33f436181c088ef))) (q (q (w 0x2d5451186570e0a 0x1c7c7d74483801a 0x3fc0074485801a 0x1ae435886c30d02) (w 0x10be07a842e81ff 0x114236837306d6 0x1ff446e83d307aa 0x1d9c09287b10eae)) (q (w 0x34ac1e7884b1092 0x154c2c48c5b0aae 0x7d42b083ad0d1a 0x344206448b93be) (w 0x69c0f18b4106e6 0x3460fa85971da6 0x15441e986bb14ad 0x8d43e481210f62)))) (q (q (q (w 0x11ac4358a91199a 0x2204340834909f6 0x34446e8c6518ea 0x195c24182a905ca) (w 0x126c3708a2303aa 0x122c613851f092a 0x6543798a2f08e6 0x7d428a89c31472)) (q (w 0x385444a89df0d1a 0x1b8c4f98a4d075a 0x17047968b688917 0x164c26c846f0fde) (w 0x11be1d68c270b02 0xdcc1b582ab085d 0xf4c1ea846d008a 0x1ec43ab87fd11ba))) (q (q (w 0x21243b38125025e 0x155c1e78b491096 0x7d42a9858918b6 0x10be1d689df0d1a) (w 0x110454888fd0aa1 0x319463a888119ca 0x34224cc6e513be 0x237454381e3055e)) (q (w 0x125424d84df0932 0x1bcc245842f08de 0x14544e18a39032a 0x277c526868d03ea) (w 0x1b8c4f98e15112a 0xd6e212835a81a3 0xa140aa828d1fd5 0x28e476983d311ba))))) (q (q (q (q (w 0xa145394425801a 0x78421283731e5a 0xd6c5178219084b 0x20043fa87b11006) (w 0x13643f787bd0b82 0x28e461385810b26 0xdac028435b9386 0xf4c1ea804506e6)) (q (w 0x212c42487b10ffa 0x10b2245c58918b6 0x10b65e682fd0162 0x21ac54884e919ed) (w 0x201439244a193be 0x122c42588450f62 0x12963468a3918b6 0x1bbc33f83c92089))) (q (q (w 0xdbc52b86b317ea 0x1304440865d0a0e 0x1294517821903c2 0x10b446e83b11da6) (w 0x154c2c484a105fa 0x277c1e58a4d03ea 0x8664f98e15112a 0xdac05d867700a1)) (q (w 0x78c2508e6906e6 0x7d451c85971da6 0x45c1738ede80a3 0x31d44408409107e) (w 0x1ba428a8c65179a 0xec402840bb93e6 0x385444a80bb11ba 0x1464f98a4d0d1a)))) (q (q (q (w 0xdac05dc2af068d 0x3b4c0f18e6906e6 0x78e46e85970762 0x137c0288a2f0932) (w 0xd6c23c84950936 0x277c06889810432 0x7d428a81950de6 0x29343468e15112a)) (q (w 0x3b7a028c6e313e6 0x2a347a540d18006 0x13642c985c10fea 0x8642128a2e8433) (w 0x1ef42e088010f62 0x26042c984d90fde 0x28e42378c270b02 0x165c53b43479386))) (q (q (w 0x1eac59f846086b7 0xeb459183d30be2 0x178401d8c968793 0x1aec36185511cbe) (w 0x11ac54883c914ae 0xb9434086b309f6 0x184c51184830cae 0x385444a8515145e)) (q (w 0x183406889df149a 0xee632888118ea 0x1b9454882451205 0xec67284410982) (w 0x23746328c751102 0x293428a83ad06b6 0x385444a81f501a2 0x130c359403b8c1a)))))) (q (q (q (q (q (w 0x31d444085510d02 0x20e446e8c6502aa 0x288c241865705ca 0x183452685150c26) (w 0x31940f143c98dd2 0x28bc0f084c11102 0x137c01d89810792 0x1a3423c84950936)) (q (w 0x14430689df149a 0x385444a81f501a2 0xf2201dc6e313e6 0x1b2c274823b0902) (w 0x237421683bd10d6 0x93c24583a30762 0x288c24186570552 0x29343468a390c26))) (q (q (w 0x22540fa80d113be 0x78e2a9860d1c2a 0x295c2478bed2089 0x29341e581b91da6) (w 0x1b0c385423b801a 0x3fac05a82790342 0x2fd411d88dd179a 0x1304440865d06de)) (q (w 0x26040f18a2f03c2 0xec1a38553085e 0x3444ef80510c1a 0x7d40ca86f3149a) (w 0x1b8c4f98e15112a 0xf2c181403b801a 0x74446e40519c2a 0x16142cb82d110d6)))) (q (q (q (w 0x7d4049897b0a6e 0x34517866d13be 0x1ef43d882748127 0x746613858108ee) (w 0x207c2108b3f1215 0x127c63a869904d6 0xec446e81d1092a 0x91c33689810126)) (q (w 0x270c51c8195145e 0x139c0fa89f30a2a 0xda4355409393be 0x15dc72583b310d6) (w 0x11042a88121192e 0x319472e8529124a 0xd6c24a88dd18ea 0x65437983ad08de))) (q (q (w 0x7d428a89c31472 0x16dc1e58a4d0e3e 0x1b8c4f98e15112a 0xec52289df09ce) (w 0x112c7ab41d18dca 0x1fe43398ed3167e 0x31d4768802311ba 0x139c51c85350b0a)) (q (w 0x26ca0f1c495148a 0x3f143fc87bb167e 0x7d42cb8ed3123e 0xa1c135423b89ce) (w 0x8ec46e8c65048f 0x309c24a849b03c6 0x28e40ca853508ae 0x277c0fa85151386))))) (q (q (q (q (w 0x225452280930bd6 0x78e37989f31c2a 0x2d42c983f50941 0x1bcc24a836f184e) (w 0x22544e18a39032a 0x91a11dc9f31c2a 0x31945e6823b18ea 0x26040f183b111ba)) (q (w 0x1454379809303a2 0x27cc70a889503ea 0x293401d8a450dc6 0x17c26985b28127) (w 0x111c1fa806f020e 0x2f84492811702ae 0x26044d981e107f6 0x1b9413a8ad90f76))) (q (q (w 0x28bc3d88a8d167e 0x2abc40087f50ff2 0x154c2c485c10942 0x277c273809308fa) (w 0x7d451c85b70a6a 0x1b8c4f98e15112a 0x24e526803b148a 0xeb40908585079d)) (q (w 0x2bf44c085db1b62 0xa041b38c2304b2 0x291428a80031c06 0x24942964107801a) (w 0x1b9411b8607088e 0x3fec13885d7090a 0x41c4ef80930c1a 0xec5228a4d0e3e)))) (q (q (q (w 0x16dc1e589f30a2a 0x5942e0403b8dc6 0x82c3d7409389ce 0xd22083c1ef023a) (w 0x104476f41178cae 0x8ac72f415798ea 0x1e2c511831103aa 0x260408e87a90dc2)) (q (w 0x55c72a8cf10d7a 0x14541ba8103107e 0x59607287eb11ba 0x39240e8c3df1dbd) (w 0x41c4c086e90f66 0x325c0728165112a 0x277c6f1852d0a56 0x14541ba89c31472))) (q (q (w 0x22ec52687eb11ba 0x31d41308cfe83c3 0x7840f1ce771bc6 0x22ec52687eb11ba) (w 0x29420f0c00d0a2a 0x23a11dc3750256 0x5a4248873f01a6 0x1d5c3b2828f04ea)) (q (w 0x200403180670f62 0x3d0c0f785c11a5e 0x23e273837501e2 0x1764c0805d0239) (w 0x28bc0ab837514fa 0x1454081883f122a 0x26020abc7eb11ba 0x23c083858519e2))))))) (q (q (q (q (q (q (w 0xdd44e18a3913be 0x62c2af8cfe811f 0x225404780031cee 0x14b429580e502ae) (w 0x1fac38f88dd1bc6 0xf2c0f08a45149a 0x27cc28a88bb0b6e 0x9544ef408f801a)) (q (w 0x55e51782710c1e 0x14540818915107d 0x15bc2b9808e8207 0x1b3a01dc03b1176) (w 0x37c08e408f86ea 0x4ac4fe40df86ea 0xee01d8edc8317 0x22720f0c5ad001d))) (q (q (w 0xeb46c242478b5e 0x4e1cf801284ab 0x103c05a8037054d 0x1c840da81cb02fe) (w 0xbbc1cf827903f6 0x3a01bc00d012a 0xf6a0bfc4f90a0a 0x2c041a687130356)) (q (w 0xeb47e28e4a8357 0x260415a81210b0a 0x1ef44de89bb1caa 0x11ec05a8a451212) (w 0x1bcc70e8c230356 0x27cc28a81951472 0x6d6372803b142a 0x161421088a71445)))) (q (q (q (w 0x33c448d88dd0776 0x1454374841512aa 0x72e5228a4d1c3a 0xad45538c650889) (w 0x21ac81e825983a6 0x9541d687a70e7a 0x6d451781cb1302 0x29341118a450f7a)) (q (w 0x371c61181ab08f6 0x65451c86f31c3a 0xec50a89f3112a 0x60a0d5c6e31dba) (w 0x1c4c2ea85cf0a06 0x72e04283b4836b 0x6ae0d58e150a79 0x293446e83b10b49))) (q (q (w 0xaec1ba85850b52 0x5400742239176 0x56389811904be 0x28540d582231dba) (w 0x10c429641198076 0x28bc336808e84c3 0x10547628981011f 0x9ae45d88950736)) (q (w 0xe6c29e42878a7a 0x237411d89811dda 0x88c45d8895050e 0x291401d8a150356) (w 0xf1a08cca4d0232 0x361c08186ef0d16 0x1c4c4f98b011c3a 0x19740da85c70b4e))))) (q (q (q (q (w 0x1b8c00680150306 0x540c182e10826 0x7446e341b58796 0x7462d185a70a7a) (w 0x74c16880a110d5 0x20741e983d11c52 0x954423866d0f4e 0x15245178157075a)) (q (w 0x51c71789151302 0x244c53e8e1d13be 0xdd44f9851500aa 0x22ec0da81d1148a) (w 0x6ac0a3c6e30143 0x3b7401d8a150232 0x195c07f403b949a 0xb8c7b140ff9b1e))) (q (q (w 0x6ae33682108233 0x6d60fe83c107d5 0x6d40e8ca7b11b9 0x291427382571302) (w 0x3ebc1ae89df0172 0x344ce83970006 0x2d205cc03b1dbe 0x309a0dac92505ce)) (q (w 0x16242c984091a12 0x148c4e18a390b0a 0xfd451742118a2a 0x139c6978aaf1522) (w 0x42140c8422393be 0xbe42078287953e 0x3463281fd0026 0x2f841238e5c85c3)))) (q (q (q (w 0x34bc25080e502ae 0x277c27385150422 0x21ac0f980031522 0x2a7c63a81808423) (w 0x1aec3828da90cc2 0x240a982e10422 0x7f463281c3036a 0x29141cb81950de6)) (q (w 0x26040e8800d0006 0x277c273899d04ae 0x2e40178a450006 0xa1a05cca150076) (w 0x319417c840f006e 0x340fe83970386 0x2d43258be08303 0x2e476f41b5924a))) (q (q (w 0x75437680fe8173 0xbc4d782fb1b1e 0xb4202402f801a 0xc945308326805b) (w 0x19543b7866d0e12 0x195207fc5931a4a 0x3fe2c980ff0ce6 0x1f3c1db86710525)) (q (w 0x1d5c0b48c5914aa 0x50c400806700d2 0x139c07f85c11a5e 0xc44016846081ff) (w 0xaa43a983710f8a 0x61c2a3828b02de 0x1e7c05a8421019a 0x34946938e5d0aa2)))))) (q (q (q (q (q (w 0x7a428a85230b0a 0xb600686e501e2 0x61e05781870515 0xfd48428bd3016a) (w 0x184548820705f2 0x70454f802d1a5e 0x55c1d985d7192e 0x21243c780ff0c1a)) (q (w 0x2674105879b104a 0x7a437989c31472 0x291427385d901e2 0x3450a800313be) (w 0x15a42b982571302 0xbc50a80b91176 0x1912001c03b133a 0x267400188dd034e))) (q (q (w 0x22ec0788a150076 0x14540f140038172 0xc76f402d801a 0xe29e8a4d112a) (w 0x325430883f3030d 0x277c43584db05f2 0x7f426b84e709da 0x1b7c4f940b9801a)) (q (w 0xe0018edc81ff 0x1b9472e83b30169 0x31640b641878a2a 0x2a4440a41e38a8e) (w 0x3972103c9df10d6 0x99c4c042118dca 0x169c556425780fa 0x95c76e42878b46)))) (q (q (q (w 0xc01d899d05c3 0x145421c8cf08007 0xc01d8aa885cf 0x3fec12388dc8007) (w 0x10844ef8093034e 0x15341fd8acb0b0a 0x145429582610a96 0x22ec07881e913e6)) (q (w 0x293452286e5112a 0xee32286e3142a 0x1d5c6e480890525 0x209442488091a7e) (w 0x2dbc1058b7d1002 0x237401689df09ce 0x28e4001866d150e 0x293407881e91386))) (q (q (w 0x29141e589f302ae 0x22ec32286e3145e 0x3b7401d8a15112a 0x12e337804a8077) (w 0x7cc7cc8c9d0f21 0x54c0c0886b1522 0xb40e189df036a 0x2a1c46e81fd0172)) (q (w 0xc51781570cda 0x28545268397148a 0x39421e8ffa8127 0x16142d782230942) (w 0x70c0da8e5d07ea 0x394446e81fd18ca 0xc5b788010f3a 0x293428a8397148a))))) (q (q (q (q (w 0x21aa05cc9df0dca 0x77c0f988dd0616 0x18143358a868303 0x10ec14088dd00b2) (w 0x2e40168cd50652 0xe5c52280930302 0x14f43228a15149a 0x572016c8950076)) (q (w 0x1f6c1948c750b5a 0xb60168edc8077 0xbe1e5802f1dbd 0x166200806718a1) (w 0xb6016802f1db9 0x21ac54884e91721 0x1d5c3c1409393be 0xea409781250f62))) (q (q (w 0x31344838ab71002 0x293205cc1f509ce 0x2374522803b011e 0x1b8c4f988950476) (w 0xdd407880b913be 0x22544e18a390006 0x3bd481e403b948a 0x203409280670e5a)) (q (w 0x7d455b828f02de 0x20043ab87b109ce 0xc84028408f989a 0x277c04780f913e6) (w 0x270c50a899d148a 0x14f2028c0031472 0x22ec028808f81a2 0xb44ce88950076)))) (q (q (q (w 0x34c393403b942a 0x2adc0b782ad06aa 0x1f8c0cd819f07ae 0x1460fa837501e2) (w 0x6441718b551609 0x319401b81610b5e 0x237476e800d03f6 0x1c7c39680cd0246)) (q (w 0x7d44e18a3904ea 0x277c62688010f62 0xc4ce8a15148a 0x5bc0208067149a) (w 0x22ec0fa8093156e 0x1d5c39b876500a2 0x139c62688010f62 0x28544ce89df148a))) (q (q (w 0xde0018a391386 0x288c0ab83b3107d 0x23744d28b43179a 0x18c0b681290092) (w 0x9d45264049807e 0x3d407480490e5a 0x22ec4c081f5006e 0x1d5c39b876500a2)) (q (w 0x139c62688010f62 0x28544ce89df148a 0x14f40018a391386 0x2254016803b011e) (w 0x28e40838a4c806f 0x3c44ce83751386 0x266201dc8951176 0x66c3f185bf1b1a))))))))) (q (q (q (q (q (q (q (q (w 0x1d5c3c587af1002 0xdd40fa874f0eaa 0xf5c1d3833c8093 0x1e343d4819b0fc6) (w 0x1d743b0875f151a 0x19c09e80d3033e 0x124612816f0082 0x15641ba81f50fd6)) (q (w 0xc29a8a4d01e2 0x267434689c31472 0x225401688bb0076 0xee4ef8037142a) (w 0x16f415584df02ed 0x316c1e988570b86 0x2a343d788011652 0x1d343aa875714ce))) (q (q (w 0x170a020c3ad03ea 0x1ebc69387fd09be 0x392c1e98b6b18b2 0x1c82024c3ad03ea) (w 0x21ac2c484df205e 0x23fc2df85c30b7a 0x14600689c31472 0x2ca464c812f0061)) (q (w 0x1e7454688571c46 0x14440087f50f62 0x3a4024837306d6 0x319423680e501ea) (w 0x237402086dd1496 0x270c51c800306ae 0x28544ce8a4d03ea 0x3194216403193be)))) (q (q (q (w 0xabc091840c8083 0x1d5c1ea816902de 0xdcc53788010f62 0x3b4c1d885970282) (w 0x10476e405183ea 0xc049805111ba 0x277c34681f51386 0x7641018460811f)) (q (w 0x20043fc8757167e 0x21ac54888ff09d2 0x270c29a81b90082 0x5b2020c98113be) (w 0xabc2068777079a 0x20043d887571222 0x5041b9836b14de 0x7d476983b10b2e))) (q (q (w 0x3b7466980408173 0x3d407480b911ba 0x28e4001808f01ca 0x1a3450a899d1386) (w 0x2934018898113be 0x2e641fd84ae8083 0x101c4408061012e 0x5543d981fb0162)) (q (w 0x292c526805111ba 0x27cc07c86db0126 0x7d44e180030082 0x277c3468a15133a) (w 0xec01889810dd2 0xe44a802d006e 0x14f4016c30f1dbd 0xe01b80030063))))) (q (q (q (q (w 0xa2a01bc99d05c2 0x345aa403b801a 0x14600683188083 0x217a047c00d0635) (w 0x342444093801a 0x2c6006855e812f 0x142a05cc00d201d 0x3424340d3801a)) (q (w 0x3e6006872081eb 0x12d2091c00d06bd 0x342664129801a 0x5060068470827b) (w 0x96a040c00d0101 0x3416e4155801a 0x3600682f082bb 0x1b8c46e826b13e5))) (q (q (w 0xaec44a80030316 0x293401b88bb06ea 0x387426783ba82c3 0x2604374853d1602) (w 0x3b7c522800302c2 0x135c6438a5682c3 0x21ac12c84ef07a6 0x9543d3881d0e7a)) (q (w 0xeb451782710cda 0x39546d889810dca 0xa1c526892505ce 0xdc4f985151602) (w 0x1b8c0018a45112a 0x3b7476f89df02c2 0x5861438014806f 0x3b7401b80030a7a)))) (q (q (q (w 0x2c416240379dbe 0x2c6389825f1d26 0xdc0bbc0550a79 0xde55480038006) (w 0x14542968de30205 0xc0ce805c8207 0x28545268a2f06ea 0x17601b88bb148a)) (q (w 0xc371810313e5 0x3b7202ec05d0207 0x6064ce8003068a 0x17436e81471495) (w 0x1740c08a4d0006 0x3b744ce802f00bb 0x8ac33d8e5e805f 0x1e2c06f83110b0a))) (q (q (w 0x51e1ba811d0f52 0x1e07680fb000d 0x1b8451181d5028d 0x1e9c1248a67000e) (w 0x1fac1d6811d1646 0x57c4e18535149a 0x7bc1ba805d0006 0x14f436e8a4b1176)) (q (w 0x2932076c02f000f 0x3b7429180030142 0x2854017853d0143 0x14aa076ca2f01da) (w 0x174526852d02ca 0xc28a88bb005e 0xc0a48edd0012 0x14f450a80ed1302)))))) (q (q (q (q (q (w 0x28401740ed8206 0x722050c53d01da 0xbc5178003000e 0x2046884007942a) (w 0x5143d98acb1a26 0xda017ce410dca 0x285445d8a4d0fd6 0x284003802f11ba)) (q (w 0x2840bb800300ba 0xc70a89f2800f 0xea001c6e3000e 0x1e08c8041035e) (w 0x1041778231054d 0x1e0488119000e 0x2c02017c047045d 0xa7404b403781ca))) (q (q (w 0x2061ba811c80bb 0x28ba04bc15b1db9 0x28140ad82572006 0x34415140a18006) (w 0x3ee06889de81db 0x2840018a4b0546 0x29345228a4b133a 0x9d41c782ba8143)) (q (w 0x202414687b116ba 0x29d414482851016 0x22540018a051472 0x105c11c803c8207) (w 0x103c0a88f93124a 0x4c0694145979a 0x40c43540d3828a 0x19b451b81730f86)))) (q (q (q (w 0x1dfc2ce88dd0142 0x22544ef8b390b36 0x292c0ad8a2f148a 0x28e45268003140a) (w 0x34c15d41039386 0x1ec459f82750712 0x109c081884b108a 0x55c06e89810b0a)) (q (w 0x167446e80a10546 0x277c59c859b0efe 0x56c5178a45112a 0x29340018a051496) (w 0x28651189c31472 0x1f1c40e8f510c49 0x17d427088091006 0x55c213866d0142))) (q (q (w 0x56c51789df0546 0x28145228a4d1496 0x3b2050c6e10006 0x28652580a10006) (w 0x2842cc8b3901f5 0x292c0ad82a3145e 0xc5028a4d148a 0x7cc10340a18dba)) (q (w 0x25c50240d390d6 0x218453f40ed8006 0x3ee0a5842308fe 0x3fb400185411409) (w 0x285445d80f103d2 0xc50282570246 0x3b744ce80a1112a 0xc5028a2f084e))))) (q (q (q (q (w 0x13dc7ea410393be 0x3b408141238902 0x28144ce8895071a 0x27cc050802d0006) (w 0x2cd452640ed8dc6 0x281421380ed11ba 0x28bc4ce86450006 0xc502809713be)) (q (w 0x3b401880a081db 0x151c40b87348063 0x7d42c7806d02de 0x29342bf812701e2) (w 0x277c0188a391386 0x1b60018a05112a 0x9b472f86bd143d 0x93c05982cf0592))) (q (q (w 0x120c7c980b5078a 0x308c2ec81d50c92 0x32fc31f40b38546 0x6cc1f780cb1ce6) (w 0x34c02181fb09ae 0x270c0598a230c26 0x308c50289df084e 0x3a22021c9810546)) (q (w 0x3402086ef0786 0x163c4c0804305ca 0x29340fa8a051be6 0x11a454840419496) (w 0x1b74020404380c2 0x1b445d80310006 0x10644a80a1142a 0x28ba036c1b308d1)))) (q (q (q (w 0xadc05240418082 0x309c2ab81bb037a 0x270c211876b1da2 0x3ea052c5911472) (w 0x1d040528dd91da2 0x1a435687690fea 0x1df42a087e714ca 0x197c5318a5f0296)) (q (w 0x10446e812d0b22 0x28e44e18a2f084e 0x7d400189df140a 0x25c44a8031142a) (w 0x7a020c003140a 0xe9c3ac872d02fa 0x66c52682850b32 0x1d3c3aa878b0f5e))) (q (q (w 0x2247e68131024e 0x270c1ba80f10afe 0x56c51789df1472 0x7c454881b9140a) (w 0xc2c2838b10d6 0xc444a80a10082 0x6640d181c4803f 0xc151801f1176)) (q (w 0x161405080410e26 0x23742ce8a4c803f 0xc5028a4b003e 0x25e562874c803f) (w 0x2f9c34581851f41 0x143c09b82fd0716 0x5bc43580610412 0xaec07880970112))))))) (q (q (q (q (q (q (w 0x1c4c44a80311176 0x28bc21380a10082 0xc5028a4b02b6 0x2202044c01f13be) (w 0x293204bcfa10332 0x19ac5118ea112be 0x3a4c28186b503aa 0x48c17280970cba)) (q (w 0xa8c4ef80890172 0x28bc05080410e26 0xc5028a4b02b6 0x3d5c1c04089803e) (w 0x2e43d8872d0552 0x22ec3f3806701d2 0xd840a58a5d0a82 0x237415a812d0cbe))) (q (q (w 0xc451c89c30112 0x2840208713112a 0x292c0ad8a2f084e 0x7c4ef8003140a) (w 0x1c4c700401f8dba 0xc01682a28063 0x7e76e801f0142 0x245c07c402d9552)) (q (w 0x7bc55c80808083 0x28fc08083368103 0x3245e984c3098a 0x21400382e3046e) (w 0x43c07c80af0402 0x48443580811176 0x30dc7eb8a2f11ba 0x277c7a084e713de)))) (q (q (q (w 0x29341d6858f003e 0xc5028a4b0546 0x3442db802d148a 0x1e0018a4b0546) (w 0x112040c58f01bd 0x1182044c1f716d2 0x1e243e0831101fa 0x1f0204bc4271b3a)) (q (w 0x203c311845f158a 0x10845b1824d0ee2 0x8ac04b8a2f0c0a 0x106c2ec81d504e6) (w 0x135c28b853107f6 0x11a412082c30122 0xa0c154811917ce 0x3e40e580850082))) (q (q (w 0x57c044886b05fa 0xd941d683210b1e 0x4d409080070d1a 0xa8c0878c370272) (w 0x20445d81f91496 0x16dc5eb88dd13be 0xb41e58003140a 0x8ba020c01f149a)) (q (w 0x36741ea8b2905a6 0x20043fa87b10f3a 0x11a443581f7008a 0xdac0e18bd900e6) (w 0x163c020836906e6 0x30dc09c8007075a 0x7e452582a3021e 0x28e44ef80811176))))) (q (q (q (q (w 0xc5028bd711ba 0x34400f8a4d005a 0x1b740018a4b0546 0x144a003c01f0392) (w 0x17546ed8dfd1f3e 0x23741028ab11dba 0xc50288bb00e2 0x10600f8007142a)) (q (w 0x189434c849d0ca9 0x1f0440e85cd09ae 0x146c2c285990b36 0x28bc0f582710cda) (w 0x1bcc07080790bb2 0x4344f980410e36 0x81452289c313be 0x281445d807111ba))) (q (q (w 0x285400f80030796 0x15aa020ca4d000e 0xc502804101a2 0x35aa020c981005a) (w 0x1e655885d51bb6 0x19240398f9b01b5 0x1e438d80e11846 0xb41e589810006)) (q (w 0x285402083f1041e 0x29347e4801f000e 0x277c0018981140a 0x212c22940798a7a) (w 0x20646e88a90f3a 0x27cc70180db1f36 0x1c50a801f140a 0x1e404586e30006)))) (q (q (q (w 0x2604016801f0082 0x1040a78edc8083 0x1e600f8007142a 0x281403c807111b9) (w 0x1c64c0802d0006 0x3e840d88fa50b99 0xfc410781c7006a 0x308c0394035821e)) (q (w 0x285401a8f9b01b6 0x22ec040801f000e 0x26040018a0500e2 0x67429e8041005a) (w 0x95c4ce4003803e 0x1dc05a40079496 0x1b0c72f401f8106 0x141c007402d9b1e))) (q (q (w 0x25447b86b0806b 0x10613c82f70cb6 0xa038c1e90415 0x38c03840038dae) (w 0x16140c440718642 0x843df40739ae2 0x1bc451840219366 0x22f400288ae80f3)) (q (w 0x20e372870e8103 0x28f4721807d132d 0x21632181751482 0x2264158a8d04d1) (w 0x2d200cc01913e9 0x13a4039408b8422 0x7cc0b7407383e6 0x80c231409580d2)))))) (q (q (q (q (q (w 0x1bbc006409782da 0x356c1be8d870d72 0x1c4c6e38e1d02c2 0x2863068451042e) (w 0x2962d48ec5030d 0x20cc3fe806900e5 0xcac2b880b680e7 0x2ce7a581df0b2e)) (q (w 0x260a05bc819142d 0x92c4cf40b985d2 0x34943f9877e8193 0x7bc065cd8d0f46) (w 0x282c1338a2481a3 0x36e0d2859e81a7 0x5a200cc01913cd 0x9744ff4037806e))) (q (q (w 0x6636a801881bf 0x2742042c085141d 0xebc2f340e98726 0x3c62d781e081db) (w 0x10a4110851d0729 0x7b406540f98dca 0x3f62f78e4281f7 0x4065138db91465)) (q (w 0x1c12081c0030021 0x192086c003060a 0x22f411089830bce 0x794061810919e6) (w 0x40c44b830f1c0e 0x281c28a8a4f147a 0x17cc68e410f8006 0x2ca419c840d1b92)))) (q (q (q (w 0x31a43658c9904ee 0x1f1c15c88570216 0xda43d8879d151a 0x21a441a882b1066) (w 0x271c30c826300ca 0x40c44b81f5147a 0xeb4346810f13c2 0x42e001822d149e)) (q (w 0x48e01d80030805 0x63c1dc833907be 0xc37285d70bf2 0x42c06188bc824f) (w 0x49c2c18a3100ca 0x281c51e8103112e 0x42e001810f149e 0x42c096c1d71305))) (q (q (w 0x29d40b3410b8006 0x2a340968131875a 0x199452386eb1056 0x28f4527810f0216) (w 0x42e0018103112e 0x278413187b71055 0x291a087c53500f2 0x3b418786eb1e56)) (q (w 0x2e40058079021e 0x40c44b858f18aa 0x293c001810b0a6a 0x43e0eb80b88217) (w 0x14841938c6914d1 0x1ec43ce875710ae 0x79c3758869106a 0x49c0764135875a))))) (q (q (q (q (w 0x4d409640ed8cca 0x15445e89e101da 0x225c5038a4f013e 0x285c0818a3d138e) (w 0x202076c0030216 0x79c01d82b905fe 0x5b411b86c101ca 0x116430286011d4a)) (q (w 0x2d743358ddd0842 0xc9c375879b1182 0x175c2fc823f1056 0x7544f082b100f2) (w 0x29ac1168535061e 0x225c0768133075a 0x1baa040c0030206 0x1854085c66d011a))) (q (q (w 0x27844158e0e825b 0x4b403c9083047e 0x3b429a8081148e 0xc1168103112e) (w 0x3b429a810f149e 0xc0ac40818006 0xc040846481db 0x47420e83d48103)) (q (w 0x4b61d6829501a2 0x1ec440187fd1456 0x20d4415883310de 0x223436186eb021a) (w 0x49c72f88890a1a 0x8b40b0865703aa 0x220c44c888f10fe 0xc002888711e6)))) (q (q (q (w 0xc9c68785f4826f 0x212c422879d100a 0xa546c687848273 0x177c62d83bf10de) (w 0x223c43f88890e3e 0x226443e83ad1126 0x1b9444641458006 0x44c14386471caa)) (q (w 0x145443e81451602 0x1ec400288871132 0x1ff44158a8d106a 0xc4498e0f1066) (w 0x1dec07d82928227 0x19b406c8dc9091a 0x20cc3fe882b151a 0x36627388311042))) (q (q (w 0x220c09b81590225 0x204002888711e6 0x40c1f080030206 0x3f419240fb8006) (w 0x4743d38a67151a 0xeb4032845506d2 0x44e0ac898a81fb 0x1b0c08688ab01fa)) (q (w 0x49c72f825313ae 0x148c0b0865703aa 0x2044f180fb045a 0x3f600188f313b2) (w 0x6a42ca86fb1bbd 0x17941238187023b 0x1b942eb8137818e 0x22ac032860d1962)))))))) (q (q (q (q (q (w 0x1c7c4a483bf119e 0x278c28a822d13a6 0xc1e588f313b2 0x32c408589d6828b) (w 0x424143815d0dca 0x27744f181451602 0x3f4089800311e6 0xc47980fb0102)) (q (w 0x1dbc3ff824c81fb 0x1d443fe80cb064a 0x90c30c81ad14ce 0x1e9c3d587af0c82) (w 0xeb414a83d310d2 0x32e001832101c6 0x10843da8547092d 0x39c2a887730f9e))) (q (q (w 0x24fc3d18d8d01de 0x1ff403882470faa 0x20cc46588030f8e 0x7a437589491056) (w 0x265c03589951322 0x148c2ec80cb1c6e 0xc8407188f30a2a 0xfec35e812702c2)) (q (w 0xaa41b4810d082e 0x1b0c38288d7011e 0x195c1ec81d51cbe 0x45a035c003045a) (w 0x117c2fa84d70cd6 0x200c3e385510842 0x20ac41982470fa2 0x128c487826311c2)))) (q (q (q (w 0x1ac4d08a190202 0xda404782e511ae 0x1b0c1fd84170e0a 0x49c72f83d90d7a) (w 0x17640b0865703aa 0xc4798515045a 0x26f432388b480d7 0x27c13d88b91136)) (q (w 0x112409a8d591602 0x20d4415879d151a 0x38c28a85230dd6 0x472065c0030642) (w 0x10d401c41018006 0x1b942eb80c70202 0x1454116860d145a 0x1ee417541018006))) (q (q (w 0x12fc25c82d507ce 0xefc45f82c70f0a 0x139c183871f0aaa 0x148c2db81f50c9e) (w 0x20d43d8832101c6 0x208441987fd0f8e 0x29041e586eb1062 0x5c2085c0031492)) (q (w 0x21b442382eb0412 0x410c2a481e7086e 0x3943e888bf101a 0x387404f80a50b52) (w 0x23840858a191602 0x32c5208a491ab2 0x38c47985d90796 0x1d5c3ce87b10642))))) (q (q (q (w 0x1ac08086eb106a 0x3ec07e80810206 0xff401040a58006 0xc1c07780e70b26) (w 0xb1c03880d90f46 0x139c1df88a5172e 0x14291899b0e3e 0x1ff43e3832101c6)) (q (w 0xc2db86eb1066 0x23cc2ec807f02b2 0x40437588311042 0x5644c840218006) (w 0x135c553407f8006 0x22446582090526 0x306410a8dc910b6 0xe644cd83fb0cda))) (q (w 0x21403f807d1b8e 0x1f1c4158a8d0042 0x1bac41888211066 0x204081806b0202) (w 0x1a5405280fb01fa 0x10c003014a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,53),(2,139102516093015),(3,123703380607040),(5,127008962437172),(6,16174760113),(7,14631420108),(8,1253428),(9,1139536611417235601),(10,1139543211977195735),(11,1044925282630639655),(12,954831298844426304),(13,76473450434696401501757526),(15,13490077833),(16,8449577176785170145335),(17,594247490690291567888723066912),(19,693328631907169929454030012421),(20,116560447348790),(22,9445872508951737442468),(23,32040297616812779986280471),(24,1139543211977195721),(26,1085487370991157393),(27,10331145072297369608214),(28,594281345004146896826260308020),(29,12483674284),(30,59243416400319521383055493),(32,42540184500305487897926282413381755025),(33,596752992772136077935687966729),(34,12986944728737325260817),(36,172881056634402424161482288064028697894916),(37,3991987216445864941503620530024376271848792108),(38,7674638256168252833927),(39,1108003720128438407),(40,103915527053364),(42,123709488275657),(43,71637304380335269904613428),(44,3579051196402100281349),(45,38387564200831634563891232),(46,968387730009636996),(50,2576165633193640785307732891901977),(54,72845824128356207354323064),(55,9731907719),(56,8701468188776658315394179276152852),(57,7647077552063519062148332715712529),(58,15301812248),(59,13490004103),(60,1035945570361876582),(61,9731907717),(62,139103321989175),(64,1135033014473949305),(65,135804115271734),(67,36573843402999164714557457),(69,69823657405502941157277828),(70,1697926885889548343),(71,139100905914420),(73,117111478452358),(74,10330613570575056142353),(75,245464316405211622860920615557715509982258062956756996),(76,8855337975369738035254),(77,9334597489634342150199),(78,10330505479785952755729),(79,118211795460148),(80,626470505961028366924161663049),(83,14462598659850004193286),(86,4868318109604165922084120947654791),(88,76473450466227646342176944),(89,34897276695314462295247227371740166600586707591193),(90,9798992004),(91,1008874494372872279),(92,963870384137904182),(93,33854018585804027250221100),(95,314473343821889584590508974105),(96,48362419886954710867836977),(97,117108525670452),(99,129757876101284),(100,7896071222853985009728),(101,39881201119013105891180602386255634457),(103,207993875794555024665588318212),(104,8215247437653889348809568935223325),(105,8412584592953274302560),(106,9445818456959444312209),(107,6936696433976565342260),(109,144295676237479095047708894060146988343300),(110,38387195193896964582727705),(111,117656066662507),(112,9335079445721493610551),(113,1491011),(116,9335016381576574042184),(117,15301804117),(118,193),(120,122609976574111),(121,702645112807268373),(122,1153060604506112052),(123,13023815693936053395461),(124,8855477612803689996489),(125,1031441420978692120),(127,14228062309),(129,153),(130,76471974253766605508370457),(131,172881056634355380324332343279085395582996),(132,117107988783156),(134,139105000063133),(135,963838498098823220),(136,139103522725975),(138,86321663090740),(140,6457081089159628685448),(141,117107988668468),(143,1013428127148531857),(145,9076816018191838199980),(147,1085494519158989013),(148,1153060609002422324),(150,17979777363341883902021074488148720482701425732421644343238685),(152,63473212964365042265944939547421237273),(154,21103948867122304427801741411332890649),(155,2821379144015471712278170406753793481238634548),(156,948329173408185307327560663095),(157,13577312602188096708653),(158,959382182706593844),(159,125357748330568),(160,1040453574142976132),(161,1720444882952609847),(166,113945944449108413187104799),(170,64382642545394937442123828),(171,1035945020337561705),(172,1581108),(176,9335137994716412043477),(177,14228324376),(181,9445872501803636555964),(185,2292174755704676234238833057022001),(186,876598),(188,15302557816),(189,15302574166),(191,123709689569425),(193,1013432526134935672),(198,20771337607270500553677534112361201693),(201,11806208975238779346969),(203,11806335077677747380245),(208,1040455773166035049),(213,38387564223371075929112638),(219,83571004596248),(224,1139538264443338925),(230,10201571352),(231,1720444883556638767),(232,47757255888257861594570777),(234,16175145189),(235,1499188),(237,1139543212245393460),(238,11806208971389683359769),(241,8052809881137044397161287738605572),(261,583945645280939089262663028902021004730388),(262,125354929758238),(264,8523395679382683246727),(265,1031441426146066484),(266,572017629506822169),(268,4685936918815461416992),(269,16175145161),(271,7646782891502649991184493312344096),(274,15503515783),(275,1950128462002315286),(276,36998185298977635240150162691437845901240288247840),(278,15369281588),(281,8412616103307057635356),(282,257515709381282286892631638024),(283,15503581351),(286,14363033720),(291,8449613206687674048671),(293,9335016377178527531072),(296,11745419399),(305,206716307038281),(306,77380587467217548032311416),(311,1000352269977598010409147957277),(312,126451421356105),(313,1044931881714614408),(315,307041168527758110209454997532),(318,15302066200),(319,12101532538946816909380),(323,1031448024693006549),(330,1008892088639037473),(331,103915459944500),(332,1026937827123364040),(335,1000352269977598010409483690016),(336,65803925514002631188444720421774032925),(337,139102583947384),(338,130302598029444),(345,1052357243690982083009507156015),(346,711652312061845537),(348,846774597487591476),(349,702645112807104545),(350,1139528363938881564),(351,549703412597462412191520178318),(357,11074183220),(358,72240992360238507778736264),(363,11806479192864682352657),(370,16174686383),(374,12214509622),(377,9335115476716328812708),(378,12550823988),(382,16174686353),(384,2150173130585465956271489454456860),(386,139100905775156),(387,4464621025928227135520),(388,38386973733881740769042454),(390,15638257893),(393,15638241481),(394,76473413554718502403940404),(395,1153060609606262836),(398,9076811512392852275335),(399,117112082505780),(401,968361341596360756),(404,15638257865),(406,1044961022799544372),(407,14228103288),(408,1085493419445878948),(409,968391031027638324),(410,564565040962561218605871243316),(413,4611978784842451255318),(415,14295392308),(416,231451358846998),(417,4787223139858958855254753529815160),(421,9445872479810115239988),(422,9335137992516717682876),(423,9335137994716479037604),(425,1396149423549374486),(427,38386973855481679487164441),(428,1736829),(429,4685909887870707163161),(433,16913170556),(434,8322211925),(446,1026935627428962436),(449,1139542110049198132),(450,8302039252440206442526),(451,8892375604549931081892),(455,56827985787969369835217742328976973849),(456,118211795427380),(462,968391031362986036),(464,117661972496408),(466,309519165554746330809706455065),(469,1071984270166794375),(473,127008962683013),(479,1153060607123234868),(487,572008833883758614),(492,1085497267937902644),(493,1153054010859249824),(494,8560329678483184746631),(495,1031444175731146949),(497,5608247083309310836769),(498,950362886475251764),(500,4868335443787030466444542472159367),(502,8560329695528098078856),(507,117112150016204),(508,1135039063399112893),(511,74357793343372403699499140),(518,2271810634803806764752606127603721),(519,131951194415241),(524,954875284611965060),(525,1026932878649892996),(527,8892362064610836152372),(533,108202919607636518232317959),(537,29233155004771096251301176074476658079882593640454),(548,210015244607553),(550,9335097462319832473652),(551,76473450484245894081773732),(563,38387564173818284277743648),(569,38387195238936259928244256),(575,15053020595190753755202),(584,8215069157966257656968425051930630),(585,38386973733878989976682516),(592,35727323035184733361435357503658655769),(598,70126146921143557438939268),(600,1153060609002528820),(618,8560320691627378639012),(621,110510113488912),(632,842263300809064500),(633,8053506100),(639,8053588020),(656,1396185707164606511),(675,14647043593583743614985),(676,122060220711062),(684,29319845655362828647956497),(686,16912416853),(688,3800358072195683131399),(690,4685909893919564873760),(696,12987070831176427577376),(699,34154847921516098097430545),(714,959370085729984564),(722,4685896368825488080928),(728,8486403093895547002934),(733,2150098845719558013830939430526982),(770,1071984270166769830),(798,1139535514053419196),(808,1540300897656692758),(819,4685765761687045275670),(820,1135039063399170220),(823,13208377720715449131055),(833,1265581318641999894),(839,117661972242518),(845,2576145827362085644315750748782624),(846,9335133494965008072892),(855,1040457422434017446),(871,38387453349227657217417241),(913,11437553313091718209561),(917,15975452393708987047968),(918,1823994134176776196),(921,188574767759422),(925,21763099804354644795244548),(926,96718751551107551914565649),(929,3547409),(930,1769972931565568044),(936,3449113),(938,3514649),(939,3547417),(941,3350811),(948,3547423),(955,1783483730447679532),(957,1819512527466643500),(962,435580207154399965940830382033066233430045),(963,11252991316006586122306),(968,257520848017045989605989679112),(974,3547447),(977,12987079838376621506589),(984,3547457),(995,3514697),(999,14610298737421724516418),(1006,2793793),(1008,1139528366354800704),(1009,11806353092076257116189),(1010,14905446628856040898589),(1022,3514721),(1025,3383655),(1026,3449191),(1030,10330505474288394600455),(1040,3481969),(1043,1616862092596879415),(1051,9445872508950864896200),(1054,3416445),(1055,80273342496888),(1065,1139543212379906212),(1067,11806488200064608370720),(1070,11806488200064943775769),(1088,119860593524856),(1104,116561655931021),(1107,314470925933374897526839713823),(1115,65975060258871),(1120,1400689310483095607),(1121,125354795540508),(1123,138552693170260),(1130,15302557780),(1131,139101174472756),(1137,70126147164364328548991125),(1139,76171182140333495109787796),(1140,9076843046387409870887),(1141,9076766473643772076103),(1145,125908511531209),(1146,1139536064412590180),(1155,279803768724151304958333386777),(1158,15791480342336852787280),(1171,21103644608692608973194863281422131204),(1175,210560637919254),(1183,108210962388052655999623236),(1188,572010482681241625),(1190,131955623403632),(1195,14228111481),(1203,126458065264742),(1206,116561655308360),(1214,123159530381408),(1219,125356540370998),(1238,15302557817),(1242,11806208974138932191257),(1248,74357461270451130555687062),(1252,314470926228504788307146055712),(1254,1026930674324349033),(1261,1000352270494138392211066683424),(1309,38386973855493774786355225),(1324,2892057),(1325,1720444882952577055),(1331,3383607),(1336,1071984270166614182),(1338,1720444884228038718),(1340,138553766936697),(1341,4685909887870237401113),(1346,9335137992516583399625),(1350,3383679),(1352,900799098364567561),(1356,8744711522236567945300),(1357,140754468921580),(1367,38387564200849228897583136),(1370,15200626076827186176032),(1371,29319845686869884097708052),(1374,3416405),(1380,4169401060404111065105),(1383,16913301625),(1387,999917328266420359),(1395,122060220457095),(1396,1153054010859135136),(1408,14430150804),(1414,1044947826982305928),(1421,1445725306958438462),(1439,3449161),(1443,12987016787981436035104),(1451,194072325898302),(1455,2810167),(1464,130868433726703586047631365),(1475,1860056469454905382),(1480,29319845686869884097691656),(1481,9335097462319832473764),(1487,475422778704764485921533329460),(1488,36573843402994766265679897),(1491,19647332181193240051105812),(1492,11437274089914821238809),(1513,4868332964281059952614886513688712),(1515,69824827285535),(1516,8080520668986331078804),(1518,1108007568553975958),(1524,1720444884228038750),(1544,16913170553),(1546,9076843046387410083975),(1548,99136086640974748669124625),(1554,10330469431197724491796),(1555,2515281262251981731506388558430236),(1574,106389641527147772022104089),(1578,4685909891719199383577),(1580,14647012062339038109700),(1581,1720444883154198590),(1586,1139531116677685405),(1588,1396149973036507155),(1592,131957436039345),(1595,74356870952119471957000312),(1612,210015244132399),(1619,1396146124343336982),(1622,1396149423549374502),(1626,168797668150216573936684183442075429158916),(1633,4464580457792821952520),(1636,11806488233050628382752),(1637,108312969494662),(1638,99135754568056224505602065),(1648,1720444883154100286),(1655,702630269400129597),(1658,1950094376940568608),(1664,227053312335894),(1677,609133602644441514852582883474),(1693,1860056469454905366),(1696,38386973832963681350451225),(1698,38387564200831634563792928),(1709,1067478469435760772),(1710,4427655474687265660953),(1734,12986944719391476154397),(1745,14093884491596093440062),(1752,138003609215111),(1763,14430150852),(1764,1720444884026351671),(1768,77380144848956865694474416),(1777,14295908485),(1784,12544222866020157857817),(1785,38387195238940657437827097),(1799,206716307120201),(1806,14430150789),(1809,1396185707835744278),(1815,122060220211335),(1823,15680241429891399680048),(1825,1720444884026400823),(1829,2398355985748178763798),(1833,14093884491596093202487),(1834,1108007568553951367),(1837,170434436251703),(1839,9335137996365948010660),(1851,118211795853513),(1858,140754468626620),(1876,15301853305),(1881,15301845112),(1887,15302656096),(1888,16912416869),(1896,1585320401457225760),(1898,30830043577577798159613956),(1914,14905446628856175190060),(1928,9076870068535266394247),(1935,954875284611965077),(1943,38387453493357689371549721),(1944,2535563670948496279326200072478766),(1994,74357793388417197140197542),(2000,1013432525396369528),(2016,15237582615368918556697),(2072,1153060609606852813),(2088,33551454927356013437829124),(2091,1035953272043544681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2715844 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x107a035c00303ad 0xc172825100de 0x5f45b8809680df 0x11fc3e7875b0a8e) (w 0x2e841d38d8d0f46 0x20d43ab8295029a 0x25a441987fd0f8e 0x24fc03780b5019a)) (q (w 0x20cc42c88030f8e 0x16c413180731056 0x25e44c288a312ea 0x23c03580e312de) (w 0x434382836911ae 0x1af436183fb082e 0x7540938e5f07b2 0x8b400281610cae))) (q (q (w 0x1ce00188f30a2a 0xb5406887e513b5 0x17041df821f1146 0x16dc27383e30e3e) (w 0x20d43d8897f01c6 0xc1e588330ffa 0x13842a980da80ff 0x2fa422f83df04fe)) (q (w 0x20c03384210886 0x48418e8cc30a92 0x104461280b503ce 0x42414388a307f6) (w 0x387404f8dc701ca 0x145403f89751602 0x1d5c002898501c6 0x1f1c4158a8d106a)))) (q (q (q (w 0xc4bf8e0f1066 0x19c0ac896880cf 0x1cc035896f0132 0x40c479802102ea) (w 0x8600180fb0102 0x1352033c1590495 0x148c074840b0626 0xc0408021045a)) (q (w 0x1f840968a0880e7 0x235c3d888030ffa 0x22bc41a882b1066 0xc7c30c82630e0a) (w 0x27e403c86c30d92 0x195c0ea88531cbe 0x37c11681030036 0x20400280211356))) (q (q (w 0xc7a00dc00300e6 0xc061830507ca 0x26ac09a82bd00f3 0x28240028a030c42) (w 0x19c0018005045a 0x20429180730036 0xc01080df01f6 0x6e0018021021e)) (q (w 0x145420b82470115 0x14541238e548043 0xc084811b016a 0x1ce00d8a4a80cf) (w 0x6c040c1031129 0x36340f187ce8107 0x2a343a887fd18b6 0x1eac3d780e701de))))) (q (q (q (q (w 0xda43f181070f4e 0x11cc08687051176 0x49c72f8a2f0d86 0x7d41d6865703aa) (w 0x8b451c899d148a 0x23cc4ef806b01c6 0x1ac4c08a4d0006 0x22635d8702810b)) (q (w 0x3bc2b9812f1969 0xda408389070cce 0x8c2c480890117 0x28e43728a2f0cda) (w 0xeb40fa84670d1a 0xc1df88bb09ce 0x25e001834a8113 0x19c105890d05e5))) (q (q (w 0x22c273809701ca 0x9c433680230b12 0x7d42338a39145e 0x139c1d6835b11ba) (w 0x1c7c04483bf1176 0x2674042868d0b6e 0x20c47989df1302 0x1cc116806b01c6)) (q (w 0x4da011c0030036 0x22401185d7061a 0xeb438f835b11ba 0x2604071822d0a2a) (w 0x267434685b700d6 0x1cc041808509ce 0xc00d88f313be 0xc0ac801b149a)))) (q (q (q (w 0x9cc168869a8047 0xc116864d0bba 0x1c141b4805a80cf 0x28bc138866d00ce) (w 0x36c40f383ad0dca 0x29144ce8a4d063a 0x22ec7178ae70822 0x1f4084883f050e)) (q (w 0x387404f8dc702c2 0x26040118a151602 0x23cc035808313be 0xc03985150036) (w 0x16e37289c08047 0x19e0018df309e5 0x26045228fc11569 0x19c517800b10a6))) (q (q (w 0x84c4ef858f03ea 0xb2033c003045a 0xc116871303aa 0x28bc06e84f2805b) (w 0x1ce001821313be 0x15e00180570a59 0x31c02b83690ccd 0xcb40058981045a)) (q (w 0x15e00185d7061a 0x12b441f80a90181 0x3940618109174e 0x11341d9822d00ae) (w 0x21ac10485d7061a 0x2c4c083ad0aee 0x84c4ef802d148a 0x1e415d40578006)))))) (q (q (q (q (q (w 0x4cc5eb88dd00ae 0x2854039800b1302 0x2814081889500ce 0x8b400d8a4b0046) (w 0x6c4ce8a4d0006 0x40c0e6400b81da 0xfe42f2401b8016 0x2c379830d018e)) (q (w 0x2a011c003045a 0x1ec01e40578da2 0xec03780b5082e 0xc8c27881fb0082) (w 0xc0ea822d0186 0x31c01188e6807b 0x8b400586f30bae 0x33d2020c0030186))) (q (q (w 0x33343c887c90dea 0x13a404a80cf0056 0x237401e886b1522 0xc8407185230256) (w 0x158445d83ad0016 0x49c51789df03ea 0xc00d80570426 0x212c05988dc80cf)) (q (w 0x1e741bc803d0ffa 0x388c7258a910f36 0x38c033816d0676 0x84c4ef8a390642) (w 0x7d40058127145e 0x15c45d83ad0036 0x15c479840678006 0xacc037cc5b07a6)))) (q (q (q (w 0x200c54687af1002 0x1d4c3aa875714ce 0xc8407180670e9a 0x7d410c83ad1472) (w 0x2c4ef8127145e 0xc02b82130036 0xb4c3a280a680cf 0x215c66482d7004e)) (q (w 0x390a039c7b10e86 0x1f2442584610bda 0x254067802b00e6 0xf44358a9109d2) (w 0x148c095812f11ba 0x86451c832101c6 0x277c0938a2f03ea 0x22ec109801b0016))) (q (q (w 0xae001806700ae 0x2a4422e803d03a1 0x15c109801b13be 0x5b201ec003024e) (w 0xf400d81f50056 0xae02b88bb00ce 0x1ebc40081cf00dd 0x1d343aa8757151a)) (q (w 0x3bc024403d8432 0xac2ba837b020e 0x7d41d6871d007a 0xc8407186f30796) (w 0x84c00d89df1472 0x28540058127145e 0x15c27f800300ae 0xbf420f402b8006))))) (q (q (q (q (w 0xf600180611522 0x15c522802b1499 0x212c39581728057 0x2abc53a86530b12) (w 0x9c451781ab1a8a 0x12627384671472 0x175c18680210659 0xe9445d83230092)) (q (w 0x38c53d83ad11ba 0xac273800b0642 0x28540fa821313be 0x2934001801b00ae) (w 0xc02b84ff00ae 0x19340c686f88043 0x4ac5ee86bd0bc6 0xc84071800b0242))) (q (q (w 0x1ea441e86670b6e 0x1b3c1e985a50cea 0xe1c0c18a39075a 0x57c15d822d03aa) (w 0x3b44ce837b0036 0x8404f88bb0016 0x28145228127145e 0x15c526800300ae)) (q (w 0x3c4409e86008043 0x28bc2eb830d0dca 0x6c367866b0cda 0x22ec005837b0a2a) (w 0x28145268003013e 0x15c27f802100ae 0x6c6ae80218006 0x15c27f8057142a)))) (q (q (q (w 0x2f64021402b8006 0x1d341e9816d06d2 0x237468081ff0f4e 0x30c0998bd7075a) (w 0x392a024ca4d0006 0x126099804919de 0x30c2ca8bd900d9 0x2d7c1c740678006)) (q (w 0xaec0338297064e 0x57c02481d3056a 0x34043a6809d10d6 0x2c001813313be) (w 0x22dc00d82130042 0xc02b802b045a 0x1be4180846080db 0x1084680883b0f82))) (q (q (w 0x14411b803d0c0a 0x35403386a306d2 0x7c415d81e710d6 0x166446e804903a6) (w 0xf3c5eb85850b36 0xcc43268a4d07f6 0x1b451785d7018e 0x2c29181d5116e)) (q (w 0x8b40af832101c6 0x8409989df1472 0x16dc00d80570426 0x2932015c0030056) (w 0x8400d803d81ba 0x15c517821313be 0x19ac71f40498006 0x18143a984eb05b6))))))) (q (q (q (q (q (q (w 0x103c029816d10d6 0xe4112827300c2 0x12a433485950536 0x31c011832d0c9a) (w 0x1bcc02485d7061a 0x4cc4ef822d0016 0x2914010801b0426 0x2e00180570056)) (q (w 0xaec020803d145d 0x57c015800b03a6 0x15c109802113be 0x15c27f80030036) (w 0xc02b84f30006 0x6e03589808017 0xc005801102c5 0x8600583588023))) (q (q (w 0x299c19285ef0d9d 0x2fc1e988ad0f4e 0xeb40fa8369060a 0xc4fb86d113ea) (w 0x397c4f586c30e0a 0x1b444fa8a9910a6 0x8b4346800b0bb2 0xa436a800303aa)) (q (w 0x27da011c0110016 0xae01486d518aa 0x45400785af07fd 0x3a141a586bb0cc2) (w 0x319418283170d3a 0x3d201cc0030646 0x175c3578b93046e 0x188430a89cf13d6)))) (q (q (q (w 0xe445680650c1a 0x27b42db83cb0e3e 0x234436889f513e2 0x8b400589f71292) (w 0x1b5400589e50006 0x2c01580230052 0x3b44c640238022 0x8e36a80230016)) (q (w 0x292c32b8305089d 0x8b400589f30ada 0xcba014c00303aa 0xd0c78f402b8016) (w 0x18f41ab82b911ba 0x29341ec86cb0d92 0x281432b83051cbe 0x267401583651496))) (q (q (w 0x8b40ea802901da 0xc522800b13e6 0xa601189810022 0x195c1a786c90685) (w 0x27cc11686db1496 0x18cc51d8a050016 0xd5c46e8003148a 0xae00589f30ade)) (q (w 0x32643bb8c591c45 0x21241bb836d10ae 0x82c08387af0f36 0x28e401589df00b2) (w 0x29340f4800b13e6 0x157400181da8057 0x3cc015899d148a 0x22ec0af800b13e6))))) (q (q (q (q (w 0x38c00889810052 0x4ac24940298046 0xe41a588dd01ca 0x1c7c2b68a4b060a) (w 0x267462a8a050b6e 0xae001800b13e6 0x1574001822d0071 0x8b4015835711ba)) (q (w 0x28142db868d0e3e 0x267400589f318aa 0x1f743c240398006 0x3dc0128b471be2) (w 0x5bc092812f0e76 0x962b781f5184a 0x1ebc4008b470f09 0x7d401287550eae))) (q (q (w 0x9426e8466804b 0x22ec079856f1592 0x7d41d685650072 0x2c4f9815f133a) (w 0x3b452684511472 0x8c4c0801101c6 0x29ec52640258052 0x277c273898111ba)) (q (w 0x8c0088029004a 0xae0158a4c8073 0x4645e9809100b9 0xd44168803b015e) (w 0x4ec77a837f07aa 0x4c0fd87a1053e 0x116c0928c590e5a 0x2034293886b00c2)))) (q (q (q (w 0x28e42ac8b9102d2 0x292c27385b70d1a 0xd945028323032a 0x2c0fa89f301ee) (w 0x2af440087570f62 0x31343fd88210fee 0x31da009c00313be 0x1c7c1d690311cb6)) (q (w 0x27cc1b28a05149a 0x1b34525899d0016 0x39415c86c10d8e 0x3134400879d0026) (w 0x38c18280390056 0x944ef868d1302 0x292c2db80110052 0xc011899d045a))) (q (q (w 0x1cb43d8826e8027 0x313403181251002 0x15bc02c8b91156e 0x7d400988bb01e6) (w 0x440af80e3133a 0x260451c800b13e6 0x8c01289df09ce 0x1b6c00181590052)) (q (w 0x4e005802313e6 0x30a011c0030571 0xc08440258006 0xae001811a8053) (w 0xbd201cc0030595 0xc182403d8006 0x126001808e8083 0xcd2028c0030645)))))) (q (q (q (q (q (w 0xc19f40538006 0x166001827680af 0xe0a02ec003019d 0xc1ce40618006) (w 0x19e00183be80c7 0x12c2036c003173d 0xc094406f8006 0x1e6001809e80e7)) (q (w 0xc5203dc0030665 0xc1c840838006 0x22600180d6810b 0x8b2045c0030659) (w 0xc0aa408f8006 0x2c009897c8007 0x3042048c013142a 0x2440168a4b0016))) (q (q (w 0xeb40958340805b 0x86010802c812b 0xb646f807d1195 0x291400580211299) (w 0xe1409c40218042 0x185410a86d51ca6 0x259c1d685350cda 0x2c01080910032)) (q (w 0x6636880110026 0x267439e811f10d5 0x394c4ce409780fa 0x5a04cca4b00fa) (w 0x1cf40ee8ba909b6 0x26442587b10f3a 0x5e525807d133a 0x5c46e8b1b012d)))) (q (q (q (w 0x292c03e899d075a 0x644f98a2f0db6 0x23c010800b0626 0x28ba00bc0110122) (w 0x26741d6802114ea 0x640488a4b00fa 0x27605482be812f 0x396c20780b507d2)) (q (w 0x10463280510112 0x27e10485a900fa 0x22ec15d849104dd 0x21ac04a88dd013e) (w 0x201439e8c690856 0x21143d8879d0eae 0x26741d680971096 0x1a340718a4b00fa))) (q (q (w 0x19b4008815f1472 0x644ef8271145e 0x1b6c0488021002e 0x5e005801913e6) (w 0x6601d803d0045 0x1c8a04ac00b12d9 0x2e1a04bc21511d2 0x1b943358603048a)) (q (w 0x1b2046c82b011a 0x70408c803b007a 0xb44cf885b0412 0x1f1c60c8097011a) (w 0x383c41a88330f3a 0x1b9400880950c42 0x22841fd80ed11c6 0x178c25484190066))))) (q (q (q (q (w 0x24407c800b011e 0xc3404580210d1a 0x2202008c0170bae 0x180c22082370246) (w 0x62016c6e50c02 0x9ca00cc061046e 0xb400c8f950582 0x1b940088a4b0382)) (q (w 0x12a420c803311c6 0x3e4005808f0bc6 0x22c010868d0122 0xd6400b85d7061a) (w 0x40c1d040118016 0x41446340178016 0x2c4f289cf002e 0x27ca00bc0110daa))) (q (q (w 0xa8c1b140198016 0x6400580110db6 0x443474017802e 0x26c60840198016) (w 0x5c009800b0032 0x46008800b047a 0x2934008800b12ad 0xbb44b840118022)) (q (w 0x2b2005c0110016 0x22405a8153013a 0x103c632804102fe 0x4610485a900a2) (w 0xd2005c06b0015 0xf72009c0c509f6 0x14b405a801f0072 0x40c13e401780ae)))) (q (q (q (w 0x2c56740198016 0x237c4a48982803f 0x2c3688eb28043 0x2c4a48986805b) (w 0xd6005820c8067 0xe600580330419 0x4ac69d874d006d 0x7d401c898111ba)) (q (w 0x25a44a488ca806f 0x25cc4a488d28073 0x25c44a488d08077 0x6401c803b006e) (w 0x2d201bc00b1d7e 0x1d201cc06315ae 0x3c401c403b8016 0xe65808e770052))) (q (q (w 0x2c4ea808710c9 0x332c001403d8da6 0x415c53886050422 0x1614335803d0c1a) (w 0x32b40a18dc9048a 0x3264224829100b2 0x1e74546885707a6 0x7d441a882b0f62)) (q (w 0xfec01c83ad0a2a 0x305402f40038016 0x2d4051863d088e 0x16c00e8027001e) (w 0x48409782451daa 0x1d0c1138c69064a 0x18341d6879d0eae 0x9e16986e50dd6)))))))) (q (q (q (q (q (q (w 0x8443658ccb0045 0x10842c2866b0c02 0x212c23080451c86 0xfec28a87c91002) (w 0x215a011c6e509d2 0x1a401187b1004e 0x183482b826309d2 0x1b4c37589d510ca)) (q (w 0x1ec02981fb0006 0x94028804118ca 0xe428a81f5032a 0x230a001c00b0de6) (w 0x20ac546844900ca 0xc9a013c00b0dd6 0xeb42908325005e 0x212c67080ba805f))) (q (q (w 0xdb4017879d1182 0x7d442b83d30522 0x2c3698a1d075a 0x3bc0239050805f) (w 0x31a419283271c86 0x1ebc5338a8d00e2 0x28744ea802f0f4e 0x415c11985eb0da6)) (q (w 0xe400f8003004e 0x38c4c3800b075a 0x8a43bd40038016 0x2c759401f8ae2) (w 0x106c00e805c804f 0x4bc3ab849502de 0x1e4411a87c9184e 0x13a466685890b26)))) (q (q (q (w 0xfec0fd886b0942 0x319403d80530086 0x277c51c8515032a 0x3162017c00b1496) (w 0x1ddc248816d0002 0x31a464c87e5081a 0x215c148879d0eae 0x61d683d306da)) (q (w 0xf60688c990fc9 0xf4c42b80011002 0x329a023c3ad03ea 0x65c3f285bf124e) (w 0x1c40688d8d01de 0x21243ce805d8ffa 0xbc45d80471096 0xe44ef8a451472))) (q (q (w 0xf4c1b48857004e 0x682023c3ad03ea 0x7400780b50c7a 0x4840978ed500b6) (w 0x1e741138c69195a 0x21ac16980590046 0x1ec029804303f6 0x654012805118ca)) (q (w 0xa445258a390a2a 0x184c517860d06d2 0xeb401c89df1446 0x174424400f8016) (w 0xf4c42b879d0002 0xf2000c3ad03ea 0x22ec00088011096 0x215c1e98047001e))))) (q (q (q (q (w 0x277c5228a3903ea 0x601383ad0072 0x3e5258041005d 0x363407781e30541) (w 0x118200ec7fd00e2 0x1b94274804511d6 0x5b4517886b0242 0x10c1fd861303f6)) (q (w 0x319403d800f00a6 0x31a400e88bb0082 0x299c59f87510ffa 0x43d387ab0f5e) (w 0xe44ef80271496 0x28e45118a45075a 0x38c28a80031302 0x2c01b801903ea))) (q (q (w 0x2c0bd800b11aa 0x264c369899c8003 0x3afc00580010007 0xac05a40018016) (w 0x1ac000400f8052 0x2c01c813e8003 0x7a011c033006a 0x4c403f89831992)) (q (w 0x1ff416c82d50892 0x20cc10f87b1151a 0x188418388351056 0x7d40118e0f09ce) (w 0x38c346803b02be 0x12f4025401f8002 0x1e743b48353037e 0x368c45388271096)))) (q (q (q (w 0x28e451781570cda 0x8e00583ad1446 0xfb413286d90041 0x277c26d80230652) (w 0xb6439e886b1446 0x26d41b481f510ae 0x4ac2cb8d3b0f4e 0x8600588dd1302)) (q (w 0x237401084e706b5 0x342010c981075a 0x7d4137843314b2 0x1d44634801c8047) (w 0x1e9c3d587af14ce 0x1fe40978340803b 0x9bc16a80d10046 0x7d41d6801d10ae))) (q (q (w 0x22ec0338ec0803b 0x8401c89df003a 0x260451c8a230102 0x38c346871f003e) (w 0x2c46a800b0002 0x2c75f800b02f6 0x400580028003 0xe36a800180d6)) (q (w 0x17041ea80bd02d9 0x34ec5ab87a70e9a 0x3aa00ec1f5075a 0x3b400580010006) (w 0xdf4255804c8003 0xe00580090836 0x408181b71129 0x14d462a80c8803f)))))) (q (q (q (q (q (w 0x12dc3c3402186ca 0x170416f8ed10ca2 0xa441578b570e66 0xeb40fa8309003a) (w 0x28e44ce8d411e5e 0x4cc19080e30b1e 0x743688020803b 0x29e200ec001003e)) (q (w 0x8600581110016 0x76000801d0036 0x2c00e8eb30da2 0x2674002899e803b) (w 0x8e05c8980800b 0x3cba00ec0ed0039 0x163c0fa8d411392 0x7c1d6801d0002))) (q (q (w 0xd9446a8001000a 0x2892002c00b0002 0x760058a2311ea 0x14d4002806b0045) (w 0x16076802d0002 0x1400080b71429 0x2c0028a0b0db2 0x1604289ac8003)) (q (w 0x36058806f0019 0x1600580051445 0x22cc4ea80a10269 0x28744d8806700aa) (w 0x1f44c989fb0e26 0x222c4d6800b0002 0x27ec5108a23000a 0x1ac4bb40058016)))) (q (q (q (w 0x2c51280050016 0x1429a801c800b 0x161452d40058da2 0x2c0028a22803b) (w 0x20400fc6d3000b 0x145402b8d1a8047 0x36389800c804b 0x502014c00f0125)) (q (w 0xae28a85a91bc6 0x4a006c21b0019 0xb940558a9b009e 0x356c255800f043a) (w 0xf6c14c88370092 0xd3470e8dc71602 0x34389851500f2 0x57c0dc80ff0016))) (q (q (w 0x52006ca4b00fa 0x292c00688dd0b52 0x400f8023000a 0x7c502801f0036) (w 0x1636c8004801b 0x7c522400d801a 0xb32006c00d0027 0x1dc7d0821d054a)) (q (w 0x2ba46e886b70012 0x86c54280290062 0x19c4ef82e50a12 0x1c4c15180e100e6) (w 0x2c035898101da 0x540028a4a802b 0x4006853502be 0x160098023003e))))) (q (q (q (q (w 0x2c00080551359 0x275406589ac801b 0x1a344bb800d139a 0x64369800b000a) (w 0x402a80fe801b 0x4e006800b1446 0xc38285c91b61 0x371c0078d5b02d6)) (q (w 0xe0058b011c3a 0x4095892f0131 0x3e0028981075a 0xda4168800301fd) (w 0xaec0c988570007 0x3c46e80111176 0xf2c346873d10d6 0x288c0008a4b02be))) (q (q (w 0x2c4c08005075a 0x26041d680051636 0x774001885c801f 0x21ac0008a4b1446) (w 0x2c00289810e7a 0x237401580fe8007 0x28bc0008a230006 0x3400c8013001e)) (q (w 0x7446e40038016 0x57c000802b004a 0x2a3407f86e51302 0x3c51780030f4e) (w 0x3451180190026 0x3401340038016 0x2c0bd806b0006 0x34c03e89768007)))) (q (q (q (w 0x2c2db8a251326 0x343698006801b 0xe00180078002 0xe00180270da2) (w 0x288c006c6d10042 0x34040400f8016 0x16ec34181688023 0x38c33688270cde)) (q (w 0xaec45d81331472 0x57c002868d0106 0x3844ef8029007e 0x3400185351302) (w 0x5a009c00b0002 0x2c3426383f718e2 0xca421f83ab08ea 0x1dc00480050d1a))) (q (q (w 0x55c00986668013 0xa415d8009145e 0x38409989df0106 0xc29a868d1302) (w 0x57c0008005001a 0x3a000c00b0022 0x340008a4b0db2 0x400681788003)) (q (w 0x3475940018016 0x1ac0058001000e 0x47548a4c8003 0x16) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h20 h44 h58 h64 h92 h108 h110 h124 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2715844 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z808,Z4128,Z808,Z808⟩,Z1727,Z2641⟩,⟨⟨Z182,Z3927,Z182,Z182⟩,(R u85 Z1065 85),(R u101 Z1889 101),Z2842⟩,⟨⟨Z486,Z3996,Z486,Z486⟩,(R u121 Z1265 121),Z2050,(R Z3206 u122 122)⟩,⟨⟨Z647,(R Z4062 u124 124),Z647,Z647⟩,Z1527,Z2354,Z3545⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4144,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1765,Z2664⟩,⟨⟨(R Z298 u69 69),Z3944,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1110 85),Z1931,(R Z2885 u64 64)⟩,⟨⟨Z512,Z4014,Z512,Z512⟩,Z1341,Z2112,Z3317⟩,⟨⟨Z697,(R Z4078 u127 127),Z697,Z697⟩,Z1547,Z2408,Z3601⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z932,(R Z4160 u127 127),Z932,Z932⟩,Z1808,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z400,Z3961,Z400,Z400⟩,(R u85 Z1159 85),Z1983,(R u121 Z2938 121)⟩,⟨⟨Z542,(R Z4030 u20 20),Z542,Z542⟩,(R u92 Z1432 92),(R (R Z2196 u41 41) u59 59),Z3384⟩,⟨⟨Z751,Z4096,Z751,Z751⟩,Z1587,(R (R Z2460 u44 44) u64 64),Z3652⟩⟩,⟨⟨⟨Z141,Z3906,Z141,Z141⟩,Z982,(R Z1840 u44 44),Z2796⟩,⟨⟨(R u65 Z450 65),(R Z3980 u127 127),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1213,Z2023,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z566,Z4046,Z566,Z566⟩,(R u85 Z1488 85),(R u101 Z2322 101),Z3454⟩,⟨⟨Z786,Z4112,Z786,Z786⟩,(R u92 Z1644 92),(R Z2588 u122 122),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3791,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z812,(R Z4132 u127 127),Z812,Z812⟩,Z1750,Z2645⟩,⟨⟨Z186,Z3931,Z186,Z186⟩,(R u85 Z1073 85),(R u101 Z1894 101),(R Z2856 u127 127)⟩,⟨⟨Z495,Z4000,Z495,Z495⟩,(R u121 Z1277 121),Z2054,Z3231⟩,⟨⟨Z657,Z4066,Z657,Z657⟩,Z1533,Z2385,Z3563⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4148,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1774,Z2676⟩,⟨⟨Z331,Z3948,Z331,Z331⟩,Z1129,(R u101 Z1937 101),Z2899⟩,⟨⟨Z517,(R Z4018 u20 20),Z517,Z517⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2152,Z3322⟩,⟨⟨Z705,Z4082,Z705,Z705⟩,Z1558,Z2415,Z3615⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3885,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z956,(R Z4164 u127 127),Z956,Z956⟩,Z1812,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z404,Z3965,Z404,Z404⟩,(R u85 Z1169 85),(R u101 Z1988 101),(R u121 Z2942 121)⟩,⟨⟨Z548,Z4034,Z548,Z548⟩,(R (R u92 Z1443 92) u124 124),(R Z2218 u108 108),Z3417⟩,⟨⟨Z772,Z4100,Z772,Z772⟩,(R Z1603 u127 127),Z2471,Z3660⟩⟩,⟨⟨⟨Z159,Z3913,Z159,Z159⟩,Z1021,Z1845,Z2803⟩,⟨⟨Z462,Z3984,Z462,Z462⟩,Z1217,Z2029,(R u121 Z3041 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4050,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1500,Z2333,Z3467⟩,⟨⟨Z790,Z4116,Z790,Z790⟩,(R u92 Z1651 92),(R Z2593 u122 122),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z817,Z4136,Z817,Z817⟩,Z1755,Z2649⟩,⟨⟨Z284,Z3935,Z284,Z284⟩,(R u21 Z1078 21),(R u101 Z1901 101),Z2865⟩,⟨⟨Z500,Z4004,Z500,Z500⟩,(R (R Z1309 u25 25) u28 28),Z2058,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z669 u69 69),Z4070,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1539,Z2389,Z3570⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z921,Z4152,Z921,Z921⟩,Z1788,Z2683⟩,⟨⟨Z335,Z3952,Z335,Z335⟩,(R u21 Z1140 21),Z1958,Z2907⟩,⟨⟨Z521,(R Z4022 u20 20),Z521,Z521⟩,Z1393,(R (R Z2168 u110 110) u122 122),Z3328⟩,⟨⟨(R Z719 u110 110),Z4087,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1563,(R Z2429 u127 127),Z3619⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3897,(R u65 Z117 65),(R u65 Z117 65)⟩,Z968,Z1818,Z2766⟩,⟨⟨(R u1 Z411 1),Z3970,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1182,(R u101 Z1998 101),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z555,Z4038,Z555,Z555⟩,Z1447,Z2222,Z3434⟩,⟨⟨Z776,Z4104,Z776,Z776⟩,(R (R Z1628 u28 28) u64 64),(R Z2485 u110 110),Z3666⟩⟩,⟨⟨⟨Z174,Z3919,Z174,Z174⟩,(R u92 Z1035 92),Z1867,Z2814⟩,⟨⟨Z471,Z3988,Z471,Z471⟩,Z1221,Z2042,(R u121 Z3150 121)⟩,⟨⟨(R u92 Z594 92),Z4054,(R u92 Z594 92),(R u92 Z594 92)⟩,Z1506,Z2343,Z3506⟩,⟨⟨Z794,Z4120,Z794,Z794⟩,(R u37 (R u1 Z1672 1) 37),Z2604,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z822,(R Z4140 u127 127),Z822,Z822⟩,Z1760,Z2655⟩,⟨⟨Z290,(R Z3939 u127 127),Z290,Z290⟩,(R u85 Z1104 85),(R u37 Z1907 37),(R Z2880 u64 64)⟩,⟨⟨Z504,Z4010,Z504,Z504⟩,(R u92 Z1326 92),(R u121 Z2100 121),Z3310⟩,⟨⟨Z688,Z4074,Z688,Z688⟩,Z1543,Z2394,Z3577⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z925,(R Z4156 u124 124),Z925,Z925⟩,Z1798,Z2692⟩,⟨⟨(R Z348 u69 69),Z3957,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1144 21),(R u37 Z1969 37),Z2911⟩,⟨⟨Z532,(R Z4026 u20 20),Z532,Z532⟩,(R u92 Z1425 92),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3341⟩,⟨⟨Z724,Z4091,Z724,Z724⟩,Z1572,Z2437,Z3639⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3902,(R u65 Z128 65),(R u65 Z128 65)⟩,Z972,Z1828,Z2791⟩,⟨⟨(R u65 Z437 65),Z3976,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1197,Z2016,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z559,Z4042,Z559,Z559⟩,(R u85 Z1475 85),(R u101 Z2313 101),Z3447⟩,⟨⟨Z781,Z4108,Z781,Z781⟩,(R u92 Z1633 92),Z2541,Z3680⟩⟩,⟨⟨⟨Z178,Z3923,Z178,Z178⟩,(R u85 Z1060 85),(R u37 Z1873 37),Z2826⟩,⟨⟨Z475,Z3992,Z475,Z475⟩,Z1225,Z2046,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z613 u108 108),Z4058,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1515,Z2349,Z3522⟩,⟨⟨Z804,Z4124,Z804,Z804⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2618 u49 49) u59 59),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z809,Z4129,Z809,Z809⟩,Z1728,Z2642⟩,⟨⟨Z183,Z3928,Z183,Z183⟩,(R u85 Z1066 85),(R u101 Z1890 101),Z2851⟩,⟨⟨Z489,Z3997,Z489,Z489⟩,(R u121 Z1268 121),Z2051,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z648,Z4063,Z648,Z648⟩,Z1529,Z2355,Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4145 u124 124),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1770,(R Z2669 u20 20)⟩,⟨⟨Z300,Z3945,Z300,Z300⟩,(R u85 Z1111 85),(R u101 Z1932 101),Z2887⟩,⟨⟨Z513,(R Z4015 u127 127),Z513,Z513⟩,(R (R Z1362 u25 25) u28 28),Z2117,Z3318⟩,⟨⟨Z698,Z4079,Z698,Z698⟩,Z1553,Z2409,Z3602⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z934,(R Z4161 u127 127),Z934,Z934⟩,Z1809,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z401,Z3962,Z401,Z401⟩,(R u85 Z1166 85),(R u101 Z1985 101),(R u121 Z2939 121)⟩,⟨⟨Z543,(R (R Z4031 u20 20) u124 124),Z543,Z543⟩,(R u92 Z1434 92),Z2214,Z3399⟩,⟨⟨Z757,(R Z4097 u124 124),Z757,Z757⟩,Z1591,(R (R Z2461 u44 44) u64 64),Z3654⟩⟩,⟨⟨⟨Z150,Z3907,Z150,Z150⟩,Z985,(R Z1842 u44 44),Z2797⟩,⟨⟨Z455,(R Z3981 u20 20),Z455,Z455⟩,Z1214,Z2025,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z567,(R Z4047 u124 124),Z567,Z567⟩,(R u85 Z1490 85),(R Z2325 u110 110),Z3456⟩,⟨⟨Z787,(R Z4113 u127 127),Z787,Z787⟩,Z1646,(R Z2589 u122 122),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z813,Z4133,Z813,Z813⟩,Z1752,Z2646⟩,⟨⟨Z187,Z3932,Z187,Z187⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1895 101),(R Z2858 u127 127)⟩,⟨⟨Z496,Z4001,Z496,Z496⟩,(R u121 Z1280 121),Z2055,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z660,Z4067,Z660,Z660⟩,Z1536,Z2386,Z3564⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,Z4149,Z883,Z883⟩,Z1775,Z2677⟩,⟨⟨Z332,Z3949,Z332,Z332⟩,(R u21 Z1130 21),(R u101 Z1938 101),Z2901⟩,⟨⟨Z518,(R Z4019 u20 20),Z518,Z518⟩,(R (R Z1366 u28 28) u59 59),(R (R (R Z2164 u108 108) u110 110) u122 122),Z3323⟩,⟨⟨Z709,Z4083,Z709,Z709⟩,Z1559,Z2417,Z3616⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z957 u20 20),(R Z4165 u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,Z1813,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z405,Z3966,Z405,Z405⟩,(R u85 Z1170 85),(R u101 Z1995 101),(R u121 Z2943 121)⟩,⟨⟨Z550,Z4035,Z550,Z550⟩,(R (R u92 Z1444 92) u124 124),(R Z2219 u108 108),Z3427⟩,⟨⟨Z773,(R Z4101 u127 127),Z773,Z773⟩,Z1606,(R (R Z2482 u108 108) u110 110),Z3661⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3915 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u92 Z1026 92),Z1850,Z2806⟩,⟨⟨Z463,Z3985,Z463,Z463⟩,Z1218,Z2030,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4051,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1501,Z2340,Z3500⟩,⟨⟨Z791,Z4117,Z791,Z791⟩,Z1656,Z2594,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3820,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z818,Z4137,Z818,Z818⟩,Z1756,Z2650⟩,⟨⟨Z286,Z3936,Z286,Z286⟩,(R u21 Z1080 21),(R u101 (R Z1904 u69 69) 101),Z2866⟩,⟨⟨Z501,Z4007,Z501,Z501⟩,Z1319,Z2060,Z3304⟩,⟨⟨(R Z670 u69 69),Z4071,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1540,Z2390,Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z922,(R Z4153 u127 127),Z922,Z922⟩,Z1791,Z2685⟩,⟨⟨Z343,Z3953,Z343,Z343⟩,(R u21 Z1141 21),(R u37 Z1959 37),Z2908⟩,⟨⟨Z522,(R Z4023 u20 20),Z522,Z522⟩,(R u92 Z1421 92),(R (R (R Z2169 u108 108) u110 110) u122 122),Z3333⟩,⟨⟨(R Z720 u110 110),Z4088,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1566,(R Z2432 u127 127),Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3899,(R u65 Z118 65),(R u65 Z118 65)⟩,Z969,Z1822,Z2767⟩,⟨⟨(R u1 Z417 1),Z3971,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1190,(R u101 Z1999 101),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z556,Z4039,Z556,Z556⟩,(R u21 Z1449 21),Z2276,Z3436⟩,⟨⟨Z777,Z4105,Z777,Z777⟩,(R (R Z1629 u28 28) u64 64),(R Z2486 u108 108),Z3668⟩⟩,⟨⟨⟨Z175,Z3920,Z175,Z175⟩,Z1038,(R Z1868 u108 108),Z2815⟩,⟨⟨Z472,Z3989,Z472,Z472⟩,Z1222,Z2043,Z3158⟩,⟨⟨Z602,Z4055,Z602,Z602⟩,Z1511,Z2344,Z3517⟩,⟨⟨Z795,(R Z4121 u124 124),Z795,Z795⟩,(R u101 (R u65 Z1692 65) 101),Z2613,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3825,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z823,Z4141,Z823,Z823⟩,Z1761,Z2658⟩,⟨⟨Z291,Z3940,Z291,Z291⟩,(R u85 Z1106 85),(R u37 Z1910 37),(R Z2881 u64 64)⟩,⟨⟨Z505,(R Z4011 u124 124),Z505,Z505⟩,(R u92 Z1328 92),(R u121 Z2102 121),(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z690,Z4075,Z690,Z690⟩,Z1544,Z2399,Z3578⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z927,(R Z4157 u124 124),Z927,Z927⟩,Z1799,(R Z2697 u124 124)⟩,⟨⟨Z353,(R Z3958 u124 124),Z353,Z353⟩,Z1154,(R u37 Z1970 37),(R u121 Z2935 121)⟩,⟨⟨Z534,(R Z4027 u20 20),Z534,Z534⟩,(R u92 Z1426 92),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3351⟩,⟨⟨Z746,Z4092,Z746,Z746⟩,Z1573,Z2444,Z3645⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3903,(R u65 Z129 65),(R u65 Z129 65)⟩,Z979,Z1834,Z2792⟩,⟨⟨(R u65 Z440 65),Z3977,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1202,Z2017,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z562,Z4043,Z562,Z562⟩,(R u85 Z1481 85),(R u101 Z2316 101),Z3449⟩,⟨⟨Z782,Z4109,Z782,Z782⟩,Z1635,Z2573,Z3689⟩⟩,⟨⟨⟨Z179,Z3924,Z179,Z179⟩,(R u85 Z1061 85),(R u37 Z1875 37),Z2829⟩,⟨⟨Z476,Z3993,Z476,Z476⟩,Z1226,Z2047,Z3193⟩,⟨⟨Z618,Z4059,Z618,Z618⟩,Z1516,Z2351,Z3524⟩,⟨⟨Z805,Z4125,Z805,Z805⟩,Z1712,(R Z2619 u59 59),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3787,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z810,(R Z4130 u124 124),Z810,Z810⟩,Z1737,Z2643⟩,⟨⟨Z184,Z3929,Z184,Z184⟩,(R u85 Z1068 85),(R u101 Z1891 101),(R Z2853 u127 127)⟩,⟨⟨Z491,Z3998,Z491,Z491⟩,(R u121 Z1271 121),Z2052,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z651,(R Z4064 u127 127),Z651,Z651⟩,Z1530,Z2382,Z3547⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3831,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4146,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1771,(R Z2671 u20 20)⟩,⟨⟨(R Z323 u5 5),Z3946,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1112 85),(R u101 Z1934 101),Z2888⟩,⟨⟨Z515,(R Z4016 u127 127),Z515,Z515⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2135,Z3319⟩,⟨⟨Z700,Z4080,Z700,Z700⟩,Z1554,Z2412,Z3613⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z936,(R Z4162 u124 124),Z936,Z936⟩,Z1810,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z402,(R Z3963 u20 20),Z402,Z402⟩,(R u85 Z1167 85),(R u101 Z1986 101),(R u121 Z2940 121)⟩,⟨⟨Z545,(R Z4032 u20 20),Z545,Z545⟩,(R u92 Z1437 92),Z2215,Z3408⟩,⟨⟨Z763,(R Z4098 u124 124),Z763,Z763⟩,Z1596,Z2469,Z3656⟩⟩,⟨⟨⟨Z152,Z3910,Z152,Z152⟩,Z986,(R Z1843 u44 44),Z2799⟩,⟨⟨Z459,(R Z3982 u20 20),Z459,Z459⟩,Z1215,Z2026,(R u121 Z3039 121)⟩,⟨⟨Z570,Z4048,Z570,Z570⟩,(R u85 Z1493 85),Z2330,Z3458⟩,⟨⟨Z788,Z4114,Z788,Z788⟩,(R u92 Z1649 92),(R Z2591 u122 122),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z814,Z4134,Z814,Z814⟩,Z1753,Z2647⟩,⟨⟨Z191,Z3933,Z191,Z191⟩,Z1076,(R u101 Z1896 101),Z2859⟩,⟨⟨Z497,Z4002,Z497,Z497⟩,Z1282,Z2056,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z665 u69 69),Z4068,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1537,Z2387,Z3566⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z901,Z4150,Z901,Z901⟩,Z1782,Z2679⟩,⟨⟨Z333,Z3950,Z333,Z333⟩,(R u21 Z1131 21),(R u101 Z1941 101),Z2902⟩,⟨⟨Z519,(R Z4020 u20 20),Z519,Z519⟩,(R u92 Z1372 92),(R (R (R Z2166 u108 108) u110 110) u122 122),Z3325⟩,⟨⟨Z714,Z4084,Z714,Z714⟩,Z1560,Z2421,Z3617⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3895,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z959 u20 20),(R (R Z4166 u124 124) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,Z1814,Z2753⟩,⟨⟨Z406,Z3967,Z406,Z406⟩,(R u85 Z1171 85),(R u101 Z1996 101),(R u121 Z2944 121)⟩,⟨⟨Z551,Z4036,Z551,Z551⟩,(R (R u92 Z1445 92) u124 124),(R Z2220 u108 108),Z3432⟩,⟨⟨Z774,(R Z4102 u127 127),Z774,Z774⟩,Z1620,(R (R Z2483 u108 108) u110 110),Z3663⟩⟩,⟨⟨⟨Z172,(R Z3917 u127 127),Z172,Z172⟩,(R u92 Z1029 92),(R Z1865 u108 108),Z2811⟩,⟨⟨Z465,Z3986,Z465,Z465⟩,Z1219,Z2031,(R u121 Z3137 121)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4052,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1503,Z2341,Z3501⟩,⟨⟨Z792,Z4118,Z792,Z792⟩,Z1659,Z2600,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3821,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z819,(R Z4138 u124 124),Z819,Z819⟩,Z1757,Z2652⟩,⟨⟨Z287,(R Z3937 u124 124),Z287,Z287⟩,(R u21 Z1085 21),Z1905,Z2869⟩,⟨⟨Z502,Z4008,Z502,Z502⟩,Z1320,(R u121 Z2093 121),Z3305⟩,⟨⟨Z671,Z4072,Z671,Z671⟩,Z1541,Z2391,Z3574⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z923,Z4154,Z923,Z923⟩,Z1796,Z2686⟩,⟨⟨Z344,Z3954,Z344,Z344⟩,(R u21 Z1142 21),(R u37 Z1960 37),Z2909⟩,⟨⟨Z528,(R Z4024 u20 20),Z528,Z528⟩,(R u92 Z1422 92),Z2170,Z3337⟩,⟨⟨(R Z721 u110 110),Z4089,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1569,(R Z2434 u127 127),Z3632⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3900 u20 20),(R u65 Z125 65),(R u65 Z125 65)⟩,Z970,Z1824,Z2778⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z3973,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1191,Z2009,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z557,Z4040,Z557,Z557⟩,(R u21 Z1461 21),(R u37 Z2278 37),Z3437⟩,⟨⟨Z778,Z4106,Z778,Z778⟩,(R (R Z1631 u28 28) u64 64),(R (R Z2487 u108 108) u110 110),Z3670⟩⟩,⟨⟨⟨Z176,Z3921,Z176,Z176⟩,(R u21 Z1044 21),(R Z1869 u108 108),Z2823⟩,⟨⟨Z473,Z3990,Z473,Z473⟩,Z1223,Z2044,(R u58 Z3177 58)⟩,⟨⟨(R u92 Z603 92),Z4056,(R u92 Z603 92),(R u92 Z603 92)⟩,Z1512,Z2345,Z3519⟩,⟨⟨Z796,Z4122,Z796,Z796⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2615 u49 49) u59 59),Z3758⟩⟩⟩,⟨⟨⟨⟨Z35,Z3826,Z35,Z35⟩,⟨Z824,Z4142,Z824,Z824⟩,Z1762,Z2659⟩,⟨⟨Z293,Z3942,Z293,Z293⟩,(R u85 Z1107 85),(R u37 Z1911 37),(R Z2883 u64 64)⟩,⟨⟨Z506,(R Z4012 u124 124),Z506,Z506⟩,Z1331,(R u121 Z2106 121),(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z692,(R Z4076 u124 124),Z692,Z692⟩,Z1545,Z2401,Z3579⟩⟩,⟨⟨⟨Z87,Z3874,Z87,Z87⟩,⟨Z929,Z4158,Z929,Z929⟩,Z1800,(R Z2698 u124 124)⟩,⟨⟨Z372,Z3959,Z372,Z372⟩,(R u85 Z1156 85),(R u37 Z1971 37),(R u121 Z2936 121)⟩,⟨⟨Z538,(R Z4028 u20 20),Z538,Z538⟩,(R u92 Z1428 92),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3352⟩,⟨⟨Z747,Z4094,Z747,Z747⟩,Z1582,(R (R Z2456 u44 44) u64 64),Z3649⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3904,(R u65 Z130 65),(R u65 Z130 65)⟩,Z980,Z1837,Z2793⟩,⟨⟨(R u65 Z443 65),(R Z3978 u124 124),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1203 u20 20),Z2019,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z564,Z4044,Z564,Z564⟩,(R u85 Z1482 85),(R u101 Z2317 101),Z3451⟩,⟨⟨Z783,Z4110,Z783,Z783⟩,(R u92 Z1638 92),Z2579,Z3708⟩⟩,⟨⟨⟨Z180,Z3925,Z180,Z180⟩,(R u85 Z1062 85),(R u37 Z1879 37),Z2838⟩,⟨⟨Z481,Z3994,Z481,Z481⟩,Z1227,Z2048,Z3199⟩,⟨⟨(R Z644 u5 5),Z4060,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1517,Z2352,Z3525⟩,⟨⟨Z806,Z4126,Z806,Z806⟩,Z1724,Z2626,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3789,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z811,Z4131,Z811,Z811⟩,Z1749,Z2644⟩,⟨⟨Z185,Z3930,Z185,Z185⟩,(R u85 Z1069 85),(R u101 Z1892 101),(R Z2854 u127 127)⟩,⟨⟨Z492,Z3999,Z492,Z492⟩,(R u121 Z1274 121),Z2053,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z656,Z4065,Z656,Z656⟩,Z1532,Z2383,Z3551⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3832,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z4147 u127 127),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1773,Z2674⟩,⟨⟨(R Z326 u5 5),Z3947,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1128,(R u101 Z1935 101),Z2890⟩,⟨⟨Z516,(R Z4017 u20 20),Z516,Z516⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z2139 u41 41) u44 44),Z3321⟩,⟨⟨Z703,Z4081,Z703,Z703⟩,Z1557,Z2413,Z3614⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3884,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z954,Z4163,Z954,Z954⟩,Z1811,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z403,Z3964,Z403,Z403⟩,(R u85 Z1168 85),(R u101 Z1987 101),(R u121 Z2941 121)⟩,⟨⟨Z547,(R (R Z4033 u20 20) u127 127),Z547,Z547⟩,(R (R u92 Z1442 92) u124 124),(R Z2217 u108 108),Z3412⟩,⟨⟨Z771,Z4099,Z771,Z771⟩,(R Z1601 u127 127),Z2470,Z3658⟩⟩,⟨⟨⟨Z156,Z3911,Z156,Z156⟩,(R u92 Z1017 92),(R Z1844 u44 44),Z2802⟩,⟨⟨Z460,Z3983,Z460,Z460⟩,Z1216,Z2028,(R u121 Z3040 121)⟩,⟨⟨Z576,(R Z4049 u127 127),Z576,Z576⟩,Z1496,Z2332,Z3465⟩,⟨⟨Z789,Z4115,Z789,Z789⟩,(R u92 Z1650 92),(R Z2592 u122 122),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z816,Z4135,Z816,Z816⟩,Z1754,Z2648⟩,⟨⟨(R Z270 u5 5),Z3934,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1077 21),(R u101 Z1898 101),Z2862⟩,⟨⟨Z498,Z4003,Z498,Z498⟩,Z1288,Z2057,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z666 u69 69),Z4069,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1538,Z2388,Z3569⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z920,(R Z4151 u124 124),Z920,Z920⟩,Z1787,Z2680⟩,⟨⟨Z334,Z3951,Z334,Z334⟩,(R u21 Z1133 21),(R Z1957 u110 110),Z2906⟩,⟨⟨Z520,(R Z4021 u20 20),Z520,Z520⟩,(R u92 Z1375 92),(R (R Z2167 u108 108) u122 122),Z3327⟩,⟨⟨Z718,Z4085,Z718,Z718⟩,Z1562,Z2426,Z3618⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3896,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z967,(R Z4167 u127 127),Z967,Z967⟩,Z1817,Z2765⟩,⟨⟨(R u1 Z408 1),Z3969,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1180,(R u101 Z1997 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z554,Z4037,Z554,Z554⟩,(R (R u92 Z1446 92) u124 124),(R Z2221 u108 108),Z3433⟩,⟨⟨Z775,Z4103,Z775,Z775⟩,(R Z1627 u28 28),(R (R Z2484 u108 108) u110 110),Z3665⟩⟩,⟨⟨⟨Z173,Z3918,Z173,Z173⟩,(R u92 Z1033 92),(R Z1866 u108 108),Z2813⟩,⟨⟨Z470,Z3987,Z470,Z470⟩,Z1220,Z2034,(R u121 Z3138 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4053,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1504,Z2342,Z3505⟩,⟨⟨Z793,Z4119,Z793,Z793⟩,(R u37 (R u1 Z1666 1) 37),Z2601,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z821,Z4139,Z821,Z821⟩,Z1758,Z2653⟩,⟨⟨Z288,Z3938,Z288,Z288⟩,(R u85 Z1103 85),(R u37 Z1906 37),Z2878⟩,⟨⟨Z503,Z4009,Z503,Z503⟩,(R u92 Z1325 92),(R u121 Z2096 121),Z3306⟩,⟨⟨Z684,Z4073,Z684,Z684⟩,Z1542,Z2392,Z3575⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z924,Z4155,Z924,Z924⟩,Z1797,Z2689⟩,⟨⟨Z346,Z3956,Z346,Z346⟩,(R u21 Z1143 21),(R u37 Z1961 37),Z2910⟩,⟨⟨Z531,(R Z4025 u20 20),Z531,Z531⟩,(R u92 Z1423 92),Z2188,Z3339⟩,⟨⟨(R Z723 u110 110),Z4090,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1571,Z2435,Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3901,(R u65 Z127 65),(R u65 Z127 65)⟩,Z971,Z1825,Z2790⟩,⟨⟨(R u65 Z434 65),Z3974,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1196,Z2011,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z558,Z4041,Z558,Z558⟩,(R (R Z1470 u25 25) u61 61),(R u37 Z2285 37),Z3439⟩,⟨⟨Z780,Z4107,Z780,Z780⟩,(R (R Z1632 u28 28) u64 64),(R u121 Z2516 121),Z3677⟩⟩,⟨⟨⟨Z177,(R Z3922 u20 20),Z177,Z177⟩,(R u21 (R Z1059 u5 5) 21),(R Z1870 u108 108),Z2824⟩,⟨⟨Z474,Z3991,Z474,Z474⟩,Z1224,Z2045,Z3178⟩,⟨⟨(R u92 Z605 92),Z4057,(R u92 Z605 92),(R u92 Z605 92)⟩,Z1514,Z2347,Z3521⟩,⟨⟨Z797,(R Z4123 u127 127),Z797,Z797⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2616 u49 49) u59 59),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3828,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z830,Z4143,Z830,Z830⟩,Z1763,Z2661⟩,⟨⟨(R Z296 u69 69),(R Z3943 u20 20),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1109 85),(R u37 Z1913 37),(R Z2884 u64 64)⟩,⟨⟨Z507,Z4013,Z507,Z507⟩,(R Z1339 u122 122),(R u121 Z2109 121),(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z694,Z4077,Z694,Z694⟩,Z1546,Z2404,Z3593⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨Z930,Z4159,Z930,Z930⟩,Z1801,(R Z2699 u124 124)⟩,⟨⟨Z375,(R Z3960 u127 127),Z375,Z375⟩,(R u85 Z1157 85),(R u37 Z1972 37),(R u121 Z2937 121)⟩,⟨⟨Z539,(R Z4029 u20 20),Z539,Z539⟩,(R u92 Z1431 92),(R (R Z2195 u44 44) u59 59),Z3378⟩,⟨⟨Z749,Z4095,Z749,Z749⟩,Z1585,(R (R Z2458 u44 44) u64 64),Z3651⟩⟩,⟨⟨⟨Z139,Z3905,Z139,Z139⟩,Z981,(R Z1839 u44 44),Z2794⟩,⟨⟨(R u65 Z447 65),Z3979,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1205 u20 20),Z2022,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z565,Z4045,Z565,Z565⟩,(R u85 Z1487 85),(R u101 Z2320 101),Z3452⟩,⟨⟨Z784,(R Z4111 u124 124),Z784,Z784⟩,(R u92 Z1643 92),Z2586,Z3716⟩⟩,⟨⟨⟨Z181,Z3926,Z181,Z181⟩,(R u85 Z1064 85),(R u37 (R Z1888 u5 5) 37),Z2839⟩,⟨⟨Z484,Z3995,Z484,Z484⟩,Z1228,Z2049,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z645,Z4061,Z645,Z645⟩,Z1525,Z2353,Z3540⟩,⟨⟨Z807,Z4127,Z807,Z807⟩,Z1725,Z2639,Z3763⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
