import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2721343 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3440925) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 18144022437905) (lf 13423370312) (lf 18144022437905) (lf 18144022437905)) (lf 55531042021381) (lf 8523604059)) (node (node (lf 110512261243017) (lf 3490133) (lf 110512261243017) (lf 110512261243017)) (lf 96768366002340) (lf 972891882211803272) (lf 1108012517094375590)) (node (node (lf 46732801187861) (lf 3211649) (lf 46732801187861) (lf 46732801187861)) (lf 92484965266054652776169490) (lf 14027399313) (lf 679987)) (node (node (lf 84628054252196339615170568) (lf 12214255651) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 16980123821) (lf 66526426882073) (lf 8389501021))) (node (node (node (lf 4630814725) (lf 3326251) (lf 4630814725) (lf 4630814725)) (node (lf 106113677910169) (lf 125357748158536) (lf 106113677910169) (lf 106113677910169)) (lf 56630151028807) (lf 140202699579551)) (node (node (lf 25840603766799) (lf 3539297) (lf 25840603766799) (lf 25840603766799)) (lf 7315267629) (lf 5436448837) (lf 68726792429613)) (node (node (lf 117110136283269) (lf 10200834072) (lf 117110136283269) (lf 117110136283269)) (lf 12148056213) (lf 51132995510293) (lf 8121131061)) (node (node (lf 972865490711117960) (lf 13423149128) (lf 972865490711117960) (lf 972865490711117960)) (lf 34638576148511) (lf 136903762043033) (lf 1148553160883421374))) (node (node (node (lf 4765048839) (lf 3277113) (lf 4765048839) (lf 4765048839)) (node (lf 10773348923200854310916) (lf 15772336214) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8486466157489772093634) (lf 12986931216839938277408)) (node (node (lf 82209907429036952849072136) (lf 3342701) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879702695) (lf 14832738445) (lf 17114718439)) (node (node (lf 47830836371475) (lf 139648178307096) (lf 47830836371475) (lf 47830836371475)) (lf 1107989974220161174) (lf 990910679573102740) (lf 7986798647)) (node (node (lf 51129237069845) (lf 117659824472116) (lf 51129237069845) (lf 51129237069845)) (lf 140200551866551) (lf 104576584825608357357961242) (lf 3227907))) (node (node (node (lf 40133852209157) (lf 3457353) (lf 40133852209157) (lf 40133852209157)) (node (lf 10846928735012479320070) (lf 16913358972) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 99135754527523827993837576) (lf 129757741858980)) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783057) (lf 16040845519) (lf 130857723101360)) (node (node (lf 100615985488019) (lf 138548935098396) (lf 100615985488019) (lf 100615985488019)) (lf 4228341787) (lf 9076798002144061571270) (lf 2040054)) (node (node (lf 86441664369572614550798350) (lf 136351656640566) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1597507) (lf 6241755165) (lf 3326221)))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 1204359) (lf 1204359)) (node (lf 4362346527) (lf 14362894422) (lf 4362346527) (lf 4362346527)) (lf 125907840344261) (lf 8523604047)) (node (node (lf 15944059559941) (lf 3424599) (lf 15944059559941) (lf 15944059559941)) (lf 96768365985928) (lf 12175328519692063703106) (lf 66527500755017)) (node (node (lf 99516071190675) (lf 11275468816) (lf 99516071190675) (lf 99516071190675)) (lf 12550856883) (lf 6107603027) (lf 2023635)) (node (node (lf 119307280507029) (lf 14362001443) (lf 119307280507029) (lf 119307280507029)) (lf 16980025501) (lf 66526426865737) (lf 2089087))) (node (node (node (lf 13221568645) (lf 3375413) (lf 13221568645) (lf 13221568645)) (node (lf 106113677893777) (lf 138551887888456) (lf 106113677893777) (lf 106113677893777)) (lf 56630687948871) (lf 1144036915530088606)) (node (node (lf 96216999387271) (lf 3424613) (lf 96216999387271) (lf 96216999387271)) (lf 11879686309) (lf 5167947789) (lf 15906676941)) (node (node (lf 7822230220957885309060) (lf 105563317338136) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 31339772698647) (lf 102762974708232082422267924) (lf 7852564565)) (node (node (lf 50029859676187) (lf 15436415078) (lf 50029859676187) (lf 50029859676187)) (lf 69823216672799) (lf 136903761928345) (lf 8523849793))) (node (node (node (lf 13355786375) (lf 3375425) (lf 13355786375) (lf 13355786375)) (node (lf 99517145063557) (lf 126459138850916) (lf 99517145063557) (lf 99517145063557)) (lf 8486466157489704943750) (lf 15504023779)) (node (node (lf 7674638256168252850312) (lf 3309935) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11745419407) (lf 7449747535) (lf 17114718383)) (node (node (lf 47832447049751) (lf 98966515908636) (lf 47832447049751) (lf 47832447049751)) (lf 35737953558581) (lf 103367511432038939215151174) (lf 16712130775)) (node (node (lf 14832345243) (lf 136351522422836) (lf 14832345243) (lf 14832345243)) (lf 140200551833759) (lf 16846151899) (lf 3326211))) (node (node (node (lf 92918464454791) (lf 3195211) (lf 92918464454791) (lf 92918464454791)) (node (lf 127005338443943) (lf 139654620758136) (lf 127005338443943) (lf 127005338443943)) (lf 110514274869385) (lf 1892455)) (node (node (lf 46730922074131) (lf 3219847) (lf 46730922074131) (lf 46730922074131)) (lf 11879686313) (lf 1712209) (lf 974965)) (node (node (lf 118208171532423) (lf 100066161770526) (lf 118208171532423) (lf 118208171532423)) (lf 1532059) (lf 9076798002144061472918) (lf 2056315)) (node (node (lf 122606352326799) (lf 13087801408) (lf 122606352326799) (lf 122606352326799)) (lf 811075) (lf 68725718491165) (lf 3490067)))) (node (node (node (node (lf 1089541) (lf 3211559) (lf 1089541) (lf 1089541)) (node (lf 2214830097) (lf 16643981379) (lf 2214830097) (lf 2214830097)) (lf 125907571875973) (lf 69825364418639)) (node (node (lf 9887797121270329483268) (lf 3391835) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433773) (lf 1925325) (lf 876643)) (node (node (lf 86321931657349) (lf 9664225296) (lf 86321931657349) (lf 86321931657349)) (lf 29140480991253) (lf 14430150867) (lf 2056371)) (node (node (lf 88520954912905) (lf 16643981347) (lf 88520954912905) (lf 88520954912905)) (lf 1135012671697289372) (lf 5973286937) (lf 69826438225983))) (node (node (node (lf 13221798021) (lf 3506485) (lf 13221798021) (lf 13221798021)) (node (lf 864779649745649808) (lf 126458065109076) (lf 864779649745649808) (lf 864779649745649808)) (lf 127007486189767) (lf 6376103969)) (node (node (lf 113811198828687) (lf 3359079) (lf 113811198828687) (lf 113811198828687)) (lf 15906218149) (lf 14027432133) (lf 15906480301)) (node (node (lf 47830433718291) (lf 116558433779736) (lf 47830433718291) (lf 47830433718291)) (lf 93696104730989123407855654) (lf 121510599237829) (lf 8523817079)) (node (node (lf 120407194837147) (lf 16912810108) (lf 120407194837147) (lf 120407194837147)) (lf 140200686117051) (lf 1117012018962432152) (lf 1024121))) (node (node (node (lf 11208417415) (lf 3178821) (lf 11208417415) (lf 11208417415)) (node (lf 125905692565637) (lf 139653278580836) (lf 125905692565637) (lf 125905692565637)) (lf 40136939708425) (lf 107598678076773038304280644)) (node (node (lf 1812111379) (lf 3391859) (lf 1812111379) (lf 1812111379)) (lf 16040452239) (lf 7449862223) (lf 140203773255855)) (node (node (lf 100615582834835) (lf 13087506460) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023607) (lf 103367511432038939215052822) (lf 17114783927)) (node (node (lf 8117288054694580748428) (lf 12214362166) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9371806279240076607646) (lf 6241869909) (lf 3514795))) (node (node (node (lf 110512261111943) (lf 3342667) (lf 110512261111943) (lf 110512261111943)) (lf 100617059360903) (lf 114912455598217) (lf 108203214782563847118798918)) (node (node (lf 15944596496389) (lf 3391869) (lf 15944596496389) (lf 15944596496389)) (lf 11879653521) (lf 44535388905489) (lf 1007735)) (node (node (lf 7895918115861830975622) (lf 117658348077086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16980123835) (lf 48934106603593) (lf 8523833403)) (node (node (lf 8191075032088930599054) (lf 125357211287616) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1859779) (lf 139103053717709) (lf 3375385)))) (node (node (node (node (lf 4630585349) (lf 3195179) (lf 4630585349) (lf 4630585349)) (node (lf 88521357631641) (lf 17046683715) (lf 88521357631641) (lf 88521357631641)) (lf 8412634141899923931268) (lf 122610245099679)) (node (node (lf 112711552868493) (lf 3408225) (lf 112711552868493) (lf 112711552868493)) (lf 128655344124076) (lf 1794243) (lf 1925347)) (node (node (lf 117108257235077) (lf 138548129792016) (lf 117108257235077) (lf 117108257235077)) (lf 93091568007182266614972436) (lf 14430134419) (lf 1126035161941164210)) (node (node (lf 7969714099905612644488) (lf 12215189558) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738356244535) (lf 136903762043093) (lf 1148555360443678942))) (node (node (node (lf 4764803079) (lf 3473719) (lf 4764803079) (lf 4764803079)) (node (lf 811043) (lf 139652204838996) (lf 811043) (lf 811043)) (lf 127007083520135) (lf 761945)) (node (node (lf 1187857) (lf 3539303) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 14832738501) (lf 1957999)) (node (node (lf 30238247673863) (lf 10201423896) (lf 30238247673863) (lf 30238247673863)) (lf 93696104730988573316399126) (lf 990910679573217476) (lf 8523800679)) (node (node (lf 981871590655615122) (lf 12080144436) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115691307167) (lf 6241869851) (lf 1729451534465302592))) (node (node (node (lf 1122313) (lf 3342663) (lf 1122313) (lf 1122313)) (node (lf 1026919682631049348) (lf 139653412798566) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 44535120437257) (lf 130307497681061)) (node (node (lf 10403094675) (lf 3375481) (lf 10403094675) (lf 10403094675)) (lf 1369129474381430828) (lf 16040730831) (lf 16040730801)) (node (node (lf 118208171548823) (lf 125354795368476) (lf 118208171548823) (lf 118208171548823)) (lf 66524279119897) (lf 119311441649815) (lf 2039929)) (node (node (lf 52228882915351) (lf 117659958689846) (lf 52228882915351) (lf 52228882915351)) (lf 12953575585) (lf 6241820749) (lf 3522823))) (node (node (node (lf 110511187370117) (lf 3375445) (lf 110511187370117) (lf 110511187370117)) (lf 97318121824421) (lf 7969930299079227113608) (lf 131407143297191)) (node (node (lf 46730922074117) (lf 3383707) (lf 46730922074117) (lf 46730922074117)) (lf 3959857203) (lf 14027448521) (lf 1007715)) (node (node (lf 31337759285257) (lf 138549069316126) (lf 31337759285257) (lf 31337759285257)) (lf 12953493677) (lf 8120901719) (lf 16980598971)) (node (node (lf 1318945) (lf 136352327729216) (lf 1318945) (lf 1318945)) (lf 55531042054213) (lf 995415378645057692) (lf 3522841))))) (node (node (node (node (node (lf 1106053) (lf 3490077) (lf 1106053) (lf 1106053)) (node (lf 35736342749209) (lf 14227767363) (lf 35736342749209) (lf 35736342749209)) (lf 97926090784102505085681668) (lf 6376054863)) (node (node (lf 6198790635083801870468) (lf 3539285) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 792726454291169416) (lf 647245) (lf 1108016365720617126)) (node (node (lf 46732801122309) (lf 83572547584016) (lf 46732801122309) (lf 46732801122309)) (lf 12282405043) (lf 941365585509941392) (lf 111830139851395718072385586)) (node (node (lf 84628054252200188107210760) (lf 12885426211) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16980123805) (lf 5973385289) (lf 14020088513050675347548))) (node (node (node (lf 78582687194285503361908741) (lf 3211569) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 106113677910161) (lf 126457259802696) (lf 106113677910161) (lf 106113677910161)) (lf 56630687899719) (lf 140202699514015)) (node (node (lf 43432789811215) (lf 3342691) (lf 43432789811215) (lf 43432789811215)) (lf 3020201997) (lf 5436448781) (lf 13429720636300764741676)) (node (node (lf 6641530511650192507012) (lf 11275534360) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 99517749035156) (lf 102762974726248130400632900) (lf 8389566565)) (node (node (lf 1269787) (lf 14228455508) (lf 1269787) (lf 1269787)) (lf 69823216705591) (lf 136903762026697) (lf 9408965512754617893054))) (node (node (node (lf 79187223900077411688054791) (lf 3162431) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 99517413531813) (lf 136353804124246) (lf 99517413531813) (lf 99517413531813)) (lf 7896134315035445444742) (lf 1859683)) (node (node (lf 6493974569610265067656) (lf 3211631) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819243183) (lf 15906480269) (lf 16040911055)) (node (node (lf 47832446984211) (lf 86871887822876) (lf 47832446984211) (lf 47832446984211)) (lf 1107986125593821334) (lf 1761367) (lf 7986667575)) (node (node (lf 10477894764999764770828) (lf 125356405981236) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 140200551866527) (lf 14967087323) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 3490121) (lf 40133852274697) (lf 40133852274697)) (node (lf 10847144907794593103878) (lf 17046683755) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 99135754527527676485877768) (lf 125909249589412)) (node (node (lf 1220629) (lf 3539321) (lf 1220629) (lf 1220629)) (lf 12953460911) (lf 14966972559) (lf 130857723101360)) (node (node (lf 118208171532435) (lf 139648446742556) (lf 118208171532435) (lf 118208171532435)) (lf 8254873627) (lf 8191327264458147414166) (lf 16712122584)) (node (node (lf 86441664369572614550765582) (lf 138550679928886) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 565315) (lf 8389369885) (lf 3293455)))) (node (node (node (node (lf 1597575) (lf 3490079) (lf 1597575) (lf 1597575)) (node (lf 18143888220177) (lf 15301640259) (lf 18143888220177) (lf 18143888220177)) (lf 112713432342661) (lf 6375989279)) (node (node (lf 24740957921293) (lf 3473751) (lf 24740957921293) (lf 24740957921293)) (lf 483373) (lf 1695949) (lf 66527500738633)) (node (node (lf 117108257235091) (lf 98965710602256) (lf 117108257235091) (lf 117108257235091)) (lf 12282388627) (lf 5704933395) (lf 2023603)) (node (node (lf 88520954929289) (lf 15301640227) (lf 88520954929289) (lf 88520954929289)) (lf 16979959965) (lf 48933972287513) (lf 8523833455))) (node (node (node (lf 11074117765) (lf 3391797) (lf 11074117765) (lf 11074117765)) (node (lf 106113677861009) (lf 139651399532616) (lf 106113677861009) (lf 106113677861009)) (lf 56630687883271) (lf 1144036915530023070)) (node (node (lf 96217938927759) (lf 3457381) (lf 96217938927759) (lf 96217938927759)) (lf 1450157) (lf 7315628109) (lf 15906676909)) (node (node (lf 1237015) (lf 10201096216) (lf 1237015) (lf 1237015)) (lf 34638307680295) (lf 102762974726246480931749908) (lf 7852564533)) (node (node (lf 10404369013426501156891) (lf 1376363) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 96114251527134608856825886) (lf 1117012018962530504) (lf 1040505))) (node (node (node (lf 10134610055) (lf 3408193) (lf 10134610055) (lf 10134610055)) (node (lf 125906229469349) (lf 15301697636) (lf 125906229469349) (lf 125906229469349)) (lf 1646665) (lf 1053968771944571074)) (node (node (lf 7674638256168252833928) (lf 3342703) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 5436465167) (lf 16040714415)) (node (node (lf 47832446984199) (lf 100066027552796) (lf 47832446984199) (lf 47832446984199)) (lf 31339772813337) (lf 103366625961301253300994070) (lf 16712130743)) (node (node (lf 10805813397) (lf 138550545711156) (lf 10805813397) (lf 10805813397)) (lf 140200551768223) (lf 14967070875) (lf 3350935))) (node (node (node (lf 110510650499207) (lf 3244363) (lf 110510650499207) (lf 110510650499207)) (node (lf 100616656707719) (lf 139654889193596) (lf 100616656707719) (lf 100616656707719)) (lf 114912455614601) (lf 57731273252903)) (node (node (lf 29139004465171) (lf 3277179) (lf 29139004465171) (lf 29139004465171)) (lf 12953460909) (lf 5436465225) (lf 958563)) (node (node (lf 118209782210711) (lf 105563719991326) (lf 118209782210711) (lf 118209782210711)) (lf 12819325083) (lf 9076798001593970114710) (lf 8523849851)) (node (node (lf 122608365609119) (lf 109964048269376) (lf 122608365609119) (lf 122608365609119)) (lf 1614019) (lf 139103053766869) (lf 3522835)))) (node (node (node (node (lf 872488965) (lf 3227943) (lf 872488965) (lf 872488965)) (node (lf 4362346525) (lf 16644595832) (lf 4362346525) (lf 4362346525)) (lf 125908377247941) (lf 69825364418591)) (node (node (lf 86321394720901) (lf 3211615) (lf 86321394720901) (lf 86321394720901)) (lf 1532077) (lf 1695939) (lf 1007723)) (node (node (lf 99516339658901) (lf 109960827043856) (lf 99516339658901) (lf 99516339658901)) (lf 11363446580124630417428) (lf 14698586323) (lf 1859795)) (node (node (lf 119307817394325) (lf 16912449571) (lf 119307817394325) (lf 119307817394325)) (lf 1135009372759752860) (lf 8120901657) (lf 115457101795695841518534718))) (node (node (node (lf 1105927) (lf 3522869) (lf 1105927) (lf 1105927)) (node (lf 303139) (lf 15772319828) (lf 303139) (lf 303139)) (lf 113812943986823) (lf 778329)) (node (node (lf 927828394321764486) (lf 3408231) (lf 927828394321764486) (lf 927828394321764486)) (lf 1417357) (lf 14832771277) (lf 139104127590605)) (node (node (lf 17044108140551) (lf 117657945423896) (lf 17044108140551) (lf 17044108140551)) (lf 93696104730989123407855638) (lf 121510599237781) (lf 8121147495)) (node (node (lf 120407060603027) (lf 17047027838) (lf 120407060603027) (lf 120407060603027)) (lf 106115691372719) (lf 1117012018828214424) (lf 8389599297))) (node (node (node (lf 13355901063) (lf 3227973) (lf 13355901063) (lf 13355901063)) (node (lf 125906229436549) (lf 15435915366) (lf 125906229436549) (lf 125906229436549)) (lf 57729796874311) (lf 107598678076773038304280612)) (node (node (lf 1812127763) (lf 3506547) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715618958) (lf 7449731087) (lf 9372022478413690945710)) (node (node (lf 118207768879251) (lf 109961632350236) (lf 118207768879251) (lf 118207768879251)) (lf 66524279136281) (lf 103367511432038389123694614) (lf 16577781975)) (node (node (lf 1302559) (lf 13087719478) (lf 1302559) (lf 1302559)) (lf 1581121) (lf 68725718605909) (lf 3547567))) (node (node (node (lf 92918464454789) (lf 3391821) (lf 92918464454789) (lf 92918464454789)) (lf 127005875364007) (lf 119310502109321) (lf 108203214782563847118798886)) (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (lf 12953460881) (lf 5436448785) (lf 974947)) (node (node (lf 7896026205551422750854) (lf 125354929586206) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12550840477) (lf 66526426882133) (lf 114248139091603012690067514)) (node (node (lf 8191210140627843104918) (lf 126456722931776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1613893) (lf 121510330736797) (lf 3408153)))) (node (node (node (node (lf 2483134469) (lf 3244331) (lf 2483134469) (lf 2483134469)) (node (lf 88521357631633) (lf 17047249022) (lf 88521357631633) (lf 88521357631633)) (lf 8412670172895966150788) (lf 140202699612319)) (node (node (lf 918828892453707908) (lf 3440993) (lf 918828892453707908) (lf 918828892453707908)) (lf 1417261) (lf 1925339) (lf 2056427)) (node (node (lf 117110136316053) (lf 139647641436176) (lf 117110136316053) (lf 117110136316053)) (lf 11363716796102272647188) (lf 14698569875) (lf 8389599349)) (node (node (lf 972865490711134356) (lf 12886278208) (lf 972865490711134356) (lf 972865490711134356)) (lf 35738356211759) (lf 119311441764505) (lf 1148555360443678910))) (node (node (node (lf 2617368583) (lf 3506487) (lf 2617368583) (lf 2617368583)) (node (lf 1351717) (lf 125358687682646) (lf 1351717) (lf 1351717)) (lf 127008023109831) (lf 761937)) (node (node (lf 26939175854089) (lf 3178861) (lf 26939175854089) (lf 26939175854089)) (lf 4228243495) (lf 15906480325) (lf 69826438291535)) (node (node (lf 47830433718279) (lf 15771828248) (lf 47830433718279) (lf 47830433718279)) (lf 105015642742935) (lf 990910679573217428) (lf 8523800663)) (node (node (lf 981886983952629915) (lf 13087703092) (lf 981886983952629915) (lf 981886983952629915)) (lf 140200686117039) (lf 6376087635) (lf 3162371))) (node (node (node (lf 40133315338247) (lf 3375433) (lf 40133315338247) (lf 40133315338247)) (node (lf 1368103) (lf 16643981419) (lf 1368103) (lf 1368103)) (lf 57729796874249) (lf 125909316706469)) (node (node (lf 12013707411) (lf 3408249) (lf 12013707411) (lf 12013707411)) (lf 1369121227842879504) (lf 14966972615) (lf 15906513073)) (node (node (lf 100615582834823) (lf 126454307012636) (lf 100615582834823) (lf 100615582834823)) (lf 66524816023577) (lf 135804250415255) (lf 8121032793)) (node (node (lf 52231030431767) (lf 125356540198966) (lf 52231030431767) (lf 52231030431767)) (lf 106115691323553) (lf 8389369941) (lf 3178761))) (node (node (node (lf 110512261111941) (lf 3391829) (lf 110512261111941) (lf 110512261111941)) (lf 92919941079177) (lf 936859236700815496) (lf 1108016365720846534)) (node (node (lf 46732801155093) (lf 3408255) (lf 46732801155093) (lf 46732801155093)) (lf 3557187603) (lf 14027448465) (lf 1007699)) (node (node (lf 84626873552489231146975240) (lf 139648580960286) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12953493661) (lf 5973401625) (lf 17114816731)) (node (node (lf 18144022470681) (lf 138551351017536) (lf 18144022470681) (lf 18144022470681)) (lf 46734143692805) (lf 1135028616763637916) (lf 3277083))))) (node (node (node (node (node (lf 1204357) (lf 3522845) (lf 1204357) (lf 1204357)) (node (lf 2214846489) (lf 14228676692) (lf 2214846489) (lf 2214846489)) (lf 97926681079912863791333380) (lf 8523604055)) (node (node (lf 7379382255801213173892) (lf 3359063) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 92919873962120) (lf 745549) (lf 66527500755045)) (node (node (lf 83417800140907063963435012) (lf 85771570872336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12550840499) (lf 1728595) (lf 2056439)) (node (node (lf 84628054252200188107194376) (lf 13422362659) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12148121757) (lf 8120901717) (lf 16980484317))) (node (node (node (lf 10000343173) (lf 3244337) (lf 10000343173) (lf 10000343173)) (node (lf 88521223381137) (lf 13422649416) (lf 88521223381137) (lf 88521223381137)) (lf 47833655336967) (lf 1144036915530088654)) (node (node (lf 9961593105863934074886) (lf 3375461) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7315234853) (lf 6241755205) (lf 13429788191944845393964)) (node (node (lf 7822230220957885309074) (lf 98966247473176) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1499191) (lf 102762089264516544363790356) (lf 8389566549)) (node (node (lf 17044376608787) (lf 14362673238) (lf 17044376608787) (lf 17044376608787)) (lf 34638307647519) (lf 119311307448473) (lf 8523849849))) (node (node (node (lf 10134560903) (lf 3211583) (lf 10134560903) (lf 10134560903)) (node (lf 95119098552453) (lf 138552827412566) (lf 95119098552453) (lf 95119098552453)) (lf 8486430125394151096454) (lf 6913040483)) (node (node (lf 7674638247921714299016) (lf 3244399) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040468655) (lf 5436465223) (lf 16040911023)) (node (node (lf 30238650327047) (lf 10469269532) (lf 30238650327047) (lf 30238650327047)) (lf 1107989974220062870) (lf 52232641470487) (lf 17114800375)) (node (node (lf 10478164982626875818004) (lf 126455917625396) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 105015642808479) (lf 16846135515) (lf 3260675))) (node (node (node (lf 9740205138888510980100) (lf 3539273) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 100617059377319) (lf 17047576702) (lf 100617059377319) (lf 100617059377319)) (lf 99135754527527676485861384) (lf 1062975421309026468)) (node (node (lf 15944596496403) (lf 3187075) (lf 15944596496403) (lf 15944596496403)) (lf 11879702673) (lf 16040714383) (lf 15973613744)) (node (node (lf 118209782145171) (lf 11275583518) (lf 118209782145171) (lf 118209782145171)) (lf 1564859) (lf 9076798002144061571222) (lf 16712122584)) (node (node (lf 88521357582479) (lf 139650191573046) (lf 88521357582479) (lf 88521357582479)) (lf 581699) (lf 51132995575837) (lf 3326223)))) (node (node (node (node (lf 1597587) (lf 3522847) (lf 1597587) (lf 1597587)) (node (lf 35736342732825) (lf 15435874371) (lf 35736342732825) (lf 35736342732825)) (lf 125908377215173) (lf 8523603999)) (node (node (lf 42333143965709) (lf 3490135) (lf 42333143965709) (lf 42333143965709)) (lf 876603) (lf 1679555) (lf 893035)) (node (node (lf 117108525670547) (lf 100065222246416) (lf 117108525670547) (lf 117108525670547)) (lf 12550824083) (lf 6107619411) (lf 2056419)) (node (node (lf 119307817394327) (lf 15435874339) (lf 119307817394327) (lf 119307817394327)) (lf 864793395117523100) (lf 66526426865689) (lf 8523735103))) (node (node (node (lf 11074183301) (lf 3424565) (lf 11074183301) (lf 11074183301)) (node (lf 725166411895472272) (lf 117661971955796) (lf 725166411895472272) (lf 725166411895472272)) (lf 98531217785703672605851654) (lf 1144036915261587614)) (node (node (lf 113810124972175) (lf 3506533) (lf 113810124972175) (lf 113810124972175)) (lf 15906250925) (lf 7315496973) (lf 16980484301)) (node (node (lf 17044108140563) (lf 13087473688) (lf 17044108140563) (lf 17044108140563)) (lf 34638307581975) (lf 102762974726248130400518164) (lf 7852433461)) (node (node (lf 10404369013426501148690) (lf 1925288) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115691405495) (lf 977398781112287384) (lf 8523817025))) (node (node (node (lf 11208351879) (lf 3522881) (lf 11208351879) (lf 11208351879)) (node (lf 125905424130181) (lf 136354743648356) (lf 125905424130181) (lf 125905424130181)) (lf 44535120453701) (lf 1876069)) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (lf 12819226767) (lf 6375989319) (lf 140203773452495)) (node (node (lf 84023517546408279781031942) (lf 105563585773596) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524279136309) (lf 103367511432038939215151126) (lf 17114783975)) (node (node (lf 10537312397) (lf 139650057355316) (lf 10537312397) (lf 10537312397)) (lf 7084410014100092207262) (lf 9224371956933029675162) (lf 3375365))) (node (node (node (lf 92919001325703) (lf 3260747) (lf 92919001325703) (lf 92919001325703)) (lf 127005875314855) (lf 119310502125705) (lf 61029808365607)) (node (node (lf 46731190509587) (lf 3309947) (lf 46731190509587) (lf 46731190509587)) (lf 106114751733905) (lf 5436465169) (lf 958547)) (node (node (lf 118209782145159) (lf 109961766567966) (lf 118209782145159) (lf 118209782145159)) (lf 12953542837) (lf 1777753) (lf 8389615707)) (node (node (lf 122606218043535) (lf 116561118134336) (lf 122606218043535) (lf 122606218043535)) (lf 1630403) (lf 121510733455517) (lf 3178773)))) (node (node (node (node (lf 1409359877) (lf 3309863) (lf 1409359877) (lf 1409359877)) (node (lf 2214797329) (lf 16912449603) (lf 2214797329) (lf 2214797329)) (lf 125908377182341) (lf 105785658223678075989245982)) (node (node (lf 112709673787525) (lf 3318163) (lf 112709673787525) (lf 112709673787525)) (lf 1925293) (lf 1794255) (lf 1941739)) (node (node (lf 117108525703317) (lf 117657408552976) (lf 117108525703317) (lf 117108525703317)) (lf 11363716797751741530148) (lf 14295916691) (lf 1859763)) (node (node (lf 119307817394313) (lf 17046683683) (lf 119307817394313) (lf 119307817394313)) (lf 1135012671294636188) (lf 66526426767385) (lf 140204578824415))) (node (node (node (lf 1543577607) (lf 3359031) (lf 1543577607) (lf 1543577607)) (node (lf 319523) (lf 136353669906516) (lf 319523) (lf 319523)) (lf 127008023060679) (lf 778321)) (node (node (lf 927837190414786694) (lf 3457383) (lf 927837190414786694) (lf 927837190414786694)) (lf 1941677) (lf 15906513101) (lf 139104127590573)) (node (node (lf 30238650343447) (lf 125354526933016) (lf 30238650343447) (lf 30238650343447)) (lf 93696104703966975552176150) (lf 119311307415701) (lf 8121147479)) (node (node (lf 120409073901723) (lf 100067638165556) (lf 120409073901723) (lf 120409073901723)) (lf 106115691372703) (lf 1794139) (lf 1024065))) (node (node (node (lf 13356032135) (lf 3342661) (lf 13356032135) (lf 13356032135)) (node (lf 810742502202318980) (lf 136354877866086) (lf 810742502202318980) (lf 810742502202318980)) (lf 44535120453641) (lf 107598678058756990325784612)) (node (node (lf 82814444134824463330082835) (lf 3539315) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1450033) (lf 14027448519) (lf 16040960209)) (node (node (lf 87421443301511) (lf 116558702215196) (lf 87421443301511) (lf 87421443301511)) (lf 35737953542169) (lf 122610110881991) (lf 16577781943)) (node (node (lf 52231030448159) (lf 109963377180726) (lf 52231030448159) (lf 52231030448159)) (lf 11806208975238511067168) (lf 51133398294557) (lf 3383707))) (node (node (node (lf 110510650499205) (lf 3178833) (lf 110510650499205) (lf 110510650499205)) (lf 1035923583082487942) (lf 119311039013001) (lf 108203214755541699262988326)) (node (node (lf 46731190542357) (lf 3441021) (lf 46731190542357) (lf 46731190542357)) (lf 1466419) (lf 5436416017) (lf 974931)) (node (node (lf 1253401) (lf 126454441230366) (lf 1253401) (lf 1253401)) (lf 16980074677) (lf 48934106603545) (lf 17114833147)) (node (node (lf 8191210140627843072142) (lf 12885778496) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 46734412161093) (lf 139103053717661) (lf 3473689)))) (node (node (node (node (lf 2483200005) (lf 3260715) (lf 2483200005) (lf 2483200005)) (node (lf 106113677910173) (lf 116561655005256) (lf 106113677910173) (lf 106113677910173)) (lf 1630279) (lf 140202699579599)) (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (lf 3288703013) (lf 1053962173398220994) (lf 1941613)) (node (node (lf 117108525670533) (lf 85772107743256) (lf 117108525670533) (lf 117108525670533)) (lf 11363716797751741415444) (lf 1744981) (lf 8121131109)) (node (node (lf 972861642219094152) (lf 1376323) (lf 972861642219094152) (lf 972861642219094152)) (lf 35738356211743) (lf 136903762043081) (lf 1148555360443547838))) (node (node (node (lf 2617434119) (lf 3522871) (lf 2617434119) (lf 2617434119)) (node (lf 55528894341157) (lf 126458199326806) (lf 55528894341157) (lf 55528894341157)) (lf 118211393151111) (lf 761889)) (node (node (lf 26939175837705) (lf 3244397) (lf 26939175837705) (lf 26939175837705)) (lf 7449468967) (lf 13758931085) (lf 69826438291503)) (node (node (lf 47832447000599) (lf 136349643374616) (lf 47832447000599) (lf 47832447000599)) (lf 855784546461073558) (lf 972894631594852500) (lf 8523800631)) (node (node (lf 981886983818403986) (lf 109963242962996) (lf 981886983818403986) (lf 981886983818403986)) (lf 140200686117023) (lf 6376087579) (lf 3187075))) (node (node (node (lf 40133852209159) (lf 3408201) (lf 40133852209159) (lf 40133852209159)) (node (lf 56628540203047) (lf 16644923512) (lf 56628540203047) (lf 56628540203047)) (lf 99135754527527676485877828) (lf 130307497435301)) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (lf 106114751783081) (lf 16040714439) (lf 15973843152)) (node (node (lf 118207768879239) (lf 10469859356) (lf 118207768879239) (lf 118207768879239)) (lf 11511056563710617616408) (lf 135804653068487) (lf 113643491687329514818043960)) (node (node (lf 52231030431759) (lf 126456051843126) (lf 52231030431759) (lf 52231030431759)) (lf 12953460897) (lf 6241820701) (lf 3326217))) (node (node (node (lf 92919001391241) (lf 3424597) (lf 92919001391241) (lf 92919001391241)) (lf 97318121808009) (lf 972888033719779464) (lf 1108016365720846502)) (node (node (lf 29139004465157) (lf 3506559) (lf 29139004465157) (lf 29139004465157)) (lf 3959873587) (lf 14027432137) (lf 811091)) (node (node (lf 84628054144109948558278664) (lf 1376291) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 16980123829) (lf 66526426882121) (lf 17114816699)) (node (node (lf 18144022470673) (lf 139650862661696) (lf 18144022470673) (lf 18144022470673)) (lf 55530236715013) (lf 1826911) (lf 3326235))))) (node (node (node (node (node (lf 1597573) (lf 3359007) (lf 1597573) (lf 1597573)) (node (lf 2214846481) (lf 14362001475) (lf 2214846481) (lf 2214846481)) (lf 117111747322053) (lf 6376054815)) (node (node (lf 1155085) (lf 3408215) (lf 1155085) (lf 1155085)) (lf 96768366002312) (lf 745551) (lf 57731273498697)) (node (node (lf 86321931657363) (lf 86871082516496) (lf 86321931657363) (lf 86321931657363)) (lf 12148170899) (lf 5839167571) (lf 2023651)) (node (node (lf 88520954929301) (lf 14227767331) (lf 88520954929301) (lf 88520954929301)) (lf 16980025517) (lf 5973385241) (lf 139105000063196))) (node (node (node (lf 11074084997) (lf 3277107) (lf 11074084997) (lf 11074084997)) (node (lf 106113677893785) (lf 136352864600136) (lf 106113677893785) (lf 106113677893785)) (lf 56629748359175) (lf 1004422578034032798)) (node (node (lf 87420906365063) (lf 3391845) (lf 87420906365063) (lf 87420906365063)) (lf 7315234829) (lf 7315497029) (lf 16980484325)) (node (node (lf 7822230220957683957892) (lf 100065759117336) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 34638441930791) (lf 102762974726248130400632852) (lf 8389566517)) (node (node (lf 32437673631771) (lf 15302197348) (lf 32437673631771) (lf 32437673631771)) (lf 69823216672815) (lf 136903762026649) (lf 1040509))) (node (node (node (lf 11208302727) (lf 3350935) (lf 11208302727) (lf 11208302727)) (node (lf 125905692598437) (lf 139652339056726) (lf 125905692598437) (lf 125905692598437)) (lf 8486466154191170060422) (lf 106993846205060452603936802)) (node (node (lf 7674638256168252850316) (lf 3285391) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226791) (lf 6376005711) (lf 17114718415)) (node (node (lf 47830836371463) (lf 11275567132) (lf 47830836371463) (lf 47830836371463)) (lf 9076653868811560468630) (lf 52232641372183) (lf 16712130791)) (node (node (lf 10478164982626875768844) (lf 12080472116) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 140200551833775) (lf 14832853147) (lf 3293443))) (node (node (node (lf 84122371432583) (lf 3162443) (lf 84122371432583) (lf 84122371432583)) (node (lf 96218610196615) (lf 138555109113976) (lf 96218610196615) (lf 96218610196615)) (lf 114912455614661) (lf 129757741613220)) (node (node (lf 29138736029715) (lf 3195259) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766697) (lf 8781650092566125265038) (lf 15839396016)) (node (node (lf 100615985488007) (lf 98966650126366) (lf 100615985488007) (lf 100615985488007)) (lf 1532083) (lf 9076770979996205891734) (lf 2040024)) (node (node (lf 122606352326807) (lf 12885450816) (lf 122606352326807) (lf 122606352326807)) (lf 680003) (lf 68725718556701) (lf 3457297)))) (node (node (node (node (lf 106662426886276) (lf 3195173) (lf 106662426886276) (lf 106662426886276)) (node (lf 2214830105) (lf 1925187) (lf 2214830105) (lf 2214830105)) (lf 117111478853765) (lf 52232909938719)) (node (node (lf 24740957888517) (lf 3539287) (lf 24740957888517) (lf 24740957888517)) (lf 10994736881380318609442) (lf 1794253) (lf 909419)) (node (node (lf 117110136283283) (lf 105562780467216) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 5839151123) (lf 2056403)) (node (node (lf 119307280507017) (lf 1925155) (lf 119307280507017) (lf 119307280507017)) (lf 1135012671697354908) (lf 8120901705) (lf 8523604031))) (node (node (node (lf 13221666949) (lf 3473717) (lf 13221666949) (lf 13221666949)) (node (lf 864779649745649816) (lf 125358553464916) (lf 864779649745649816) (lf 864779649745649816)) (lf 118211393167559) (lf 778333)) (node (node (lf 113811198697607) (lf 3539301) (lf 113811198697607) (lf 113811198697607)) (lf 1417381) (lf 100344827939109294114897932) (lf 16980484269)) (node (node (lf 30238247673875) (lf 109961363914776) (lf 30238247673875) (lf 30238247673875)) (lf 93694038668630720082395158) (lf 119311307530389) (lf 2023543)) (node (node (lf 87421711769747) (lf 16644374648) (lf 87421711769747) (lf 87421711769747)) (lf 106115691405471) (lf 1117012018962530456) (lf 1040449))) (node (node (node (lf 13355835527) (lf 3547567) (lf 13355835527) (lf 13355835527)) (node (lf 125906229502117) (lf 138553766936676) (lf 125906229502117) (lf 125906229502117)) (lf 57729259987013) (lf 57731139018789)) (node (node (lf 1543675923) (lf 3359091) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 7449731143) (lf 140203773452463)) (node (node (lf 87421443301523) (lf 10469531676) (lf 87421443301523) (lf 87421443301523)) (lf 35737953558553) (lf 103367511405016791359471638) (lf 17114783959)) (node (node (lf 14832345237) (lf 105565330604086) (lf 14832345237) (lf 14832345237)) (lf 9371810785588751483038) (lf 1810525) (lf 3416479))) (node (node (node (lf 110511187370119) (lf 3293515) (lf 110511187370119) (lf 110511187370119)) (lf 127004935774343) (lf 119311039013061) (lf 56631493189671)) (node (node (lf 46732801122323) (lf 3375485) (lf 46732801122323) (lf 46732801122323)) (lf 12953460905) (lf 5436448841) (lf 958515)) (node (node (lf 6715326495144419672198) (lf 116558836432926) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12953542813) (lf 5973401685) (lf 8523833435)) (node (node (lf 7010483411371519295630) (lf 117660629778496) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1728707) (lf 139103053766813) (lf 3277079)))) (node (node (node (node (lf 2483101701) (lf 3326247) (lf 2483101701) (lf 2483101701)) (node (lf 4362346521) (lf 16913031292) (lf 4362346521) (lf 4362346521)) (lf 7822338331541218279556) (lf 140202699612375)) (node (node (lf 112710479126669) (lf 3375457) (lf 112710479126669) (lf 112710479126669)) (lf 1532079) (lf 1925327) (lf 1958123)) (node (node (lf 99516071190661) (lf 136349106503696) (lf 99516071190661) (lf 99516071190661)) (lf 11363716797751741530132) (lf 14698602707) (lf 1728691)) (node (node (lf 720660063086346376) (lf 12080971828) (lf 720660063086346376) (lf 720660063086346376)) (lf 1564735) (lf 119311441764553) (lf 140203773386943))) (node (node (node (lf 2617319431) (lf 3408183) (lf 2617319431) (lf 2617319431)) (node (lf 417827) (lf 138552693194836) (lf 417827) (lf 417827)) (lf 118210990497927) (lf 778273)) (node (node (lf 927837191354310790) (lf 3506535) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906218125) (lf 14027432077) (lf 9298226494919463764140)) (node (node (lf 47830836387863) (lf 126454038577176) (lf 47830836387863) (lf 47830836387863)) (lf 93696104730989123407757334) (lf 121510330671253) (lf 8121147447)) (node (node (lf 837756402579759250) (lf 105565196386356) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200686117047) (lf 6376104027) (lf 991297))) (node (node (node (lf 7305658333200028598407) (lf 3227975) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1026915284316102788) (lf 138553901154406) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 57729796874309) (lf 107598678076773038304034852)) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (lf 35737416622097) (lf 14966989007) (lf 16040960177)) (node (node (lf 100615985504407) (lf 117658213859356) (lf 100615985504407) (lf 100615985504407)) (lf 66524816023605) (lf 122610110881943) (lf 16577650871)) (node (node (lf 34636696870935) (lf 116560447045686) (lf 34636696870935) (lf 34636696870935)) (lf 12953575601) (lf 68725718605853) (lf 3457287))) (node (node (node (lf 92919001325701) (lf 3342673) (lf 92919001325701) (lf 92919001325701)) (lf 1035927981531652230) (lf 972891882211819716) (lf 108203214782563847118569510)) (node (node (lf 29138736029701) (lf 3359103) (lf 29138736029701) (lf 29138736029701)) (lf 3691421747) (lf 12396576851988690042896) (lf 974899)) (node (node (lf 31337759301641) (lf 136350046027806) (lf 31337759301641) (lf 31337759301641)) (lf 16980074653) (lf 5973401673) (lf 16980599003)) (node (node (lf 8191210140077751713934) (lf 15772155968) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 55530505183301) (lf 139103053652125) (lf 3490073)))) (node (node (node (node (lf 4630683653) (lf 3309867) (lf 4630683653) (lf 4630683653)) (node (lf 88521357598865) (lf 117661166649416) (lf 88521357598865) (lf 88521357598865)) (lf 47834058006599) (lf 122609976598687)) (node (node (lf 17043571204103) (lf 3514795) (lf 17043571204103) (lf 17043571204103)) (lf 3288702989) (lf 1679437) (lf 68726792429645)) (node (node (lf 117110136348821) (lf 86871619387416) (lf 117110136348821) (lf 117110136348821)) (lf 12148170917) (lf 51132995624981) (lf 8121131093)) (node (node (lf 972865490711134344) (lf 1597608) (lf 972865490711134344) (lf 972865490711134344)) (lf 69823350956087) (lf 119311441666201) (lf 1148555359906676926))) (node (node (node (lf 4764917767) (lf 3211577) (lf 4764917767) (lf 4764917767)) (node (lf 55528894275589) (lf 14362173526) (lf 55528894275589) (lf 55528894275589)) (lf 127008023044231) (lf 729121)) (node (node (lf 44531361882121) (lf 3309933) (lf 44531361882121) (lf 44531361882121)) (lf 7449600047) (lf 15906611405) (lf 13503584176538449985582)) (node (node (lf 30238650327059) (lf 138548666662936) (lf 30238650327059) (lf 30238650327059)) (lf 1107989974220161190) (lf 990909030104334484) (lf 7986798679)) (node (node (lf 1286173) (lf 116560312827956) (lf 1286173) (lf 1286173)) (lf 105015911309471) (lf 6107586587) (lf 3195139))) (node (node (node (lf 40133315338245) (lf 3424585) (lf 40133315338245) (lf 40133315338245)) (node (lf 56628540137479) (lf 16912449643) (lf 56628540137479) (lf 56628540137479)) (lf 99135164195684672269221896) (lf 129757741859012)) (node (node (lf 12013723795) (lf 3473785) (lf 12013723795) (lf 12013723795)) (lf 11879702697) (lf 13893165199) (lf 15973843120)) (node (node (lf 118209782161559) (lf 136349911810076) (lf 118209782161559) (lf 118209782161559)) (lf 1531963) (lf 122609976533143) (lf 16712122584)) (node (node (lf 86441664369572614550798358) (lf 12214689846) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115624206496) (lf 8389369933) (lf 3178765))) (node (node (node (lf 110512261177481) (lf 3473749) (lf 110512261177481) (lf 110512261177481)) (lf 792726454291169416) (lf 972891882211819656) (lf 1071983720075411622)) (node (node (lf 46731190509573) (lf 3178881) (lf 46731190509573) (lf 46731190509573)) (lf 3691405331) (lf 14027432081) (lf 811059)) (node (node (lf 84628054252200188107210772) (lf 12080021539) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12953428125) (lf 48934106505241) (lf 2072701)) (node (node (lf 2214846493) (lf 13422362691) (lf 2214846493) (lf 2214846493)) (lf 55531042086981) (lf 6376087639) (lf 3391773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28723b9c6930ee5 0x1522536c58f0b0a 0x1522537c4230aee 0x28b2538c4290c06) (w 0xd12539c5850af2 0xd0219ec33d0e16 0x141c2a643458606 0xec41dd829894eb)) (q (w 0x29e647988a694ef 0x152e2a886f50a95 0x15463f887d5110a 0x181c2bd8a7b8306) (w 0x181c2bd854a94fb 0x1cb407d831694ff 0x18742b04a8185ee 0x23e44424a838e9e))) (q (q (w 0x20d2543c85b150b 0xccc3f88a8991f2 0x3ec545c2f702fe 0x23c647988f0951b) (w 0x19f2547c2d10169 0x5fa548c70b0e2a 0x1e62549c13d0aea 0x106254ac7090e1e)) (q (w 0x14e429d86a7005e 0x2a5e28987770f0e 0x1fc20dbc0d9036d 0x2a6e2a68a99950a) (w 0x2a7637b87010a99 0x52454fc2f70665 0x2a8e3ba87869543 0x2a9628385710a4d)))) (q (q (q (w 0x564553c74f0ac9 0x23de47c88f69553 0x1d0c2b881490a9d 0x1c242b44aab8a0e) (w 0x103c29e45638ac6 0x3cc18b4aad8242 0x1c043768355155f 0x29fe09b8a7e9563)) (q (w 0x2ace4e586a71385 0x2ad651b86a7145d 0xa6255bc7050f0d 0x67a1dcc3af0772) (w 0x19143384ab98442 0x27ac2d189ec9577 0x16a450e4abd93f2 0x169451a4abf8b4e))) (q (q (w 0x24c2560cabf144e 0x2b0449e892f0b46 0x1ffe47987fe9587 0x2b164de85a5137d) (w 0x21e2563c11b0a75 0x2002564c88511f2 0x71c565c82d11ba 0x23cc4254acd8626)) (q (w 0x2b4636482d2959f 0x269c569c6a71545 0x225a56ac9b31362 0x2b242944ad791f2) (w 0x1f54467870295b3 0x2b6e1e58298919f 0x1e72416c8dd1059 0x23344454add877a))))) (q (q (q (q (w 0x2a244144adf916a 0xedc360879a95c3 0x25ec571c7550eea 0x2b964b4897512f2) (w 0x1952573c3c90679 0xf241a04ae98dfa 0x23cc43d4aeb8ea2 0x1902577c89915db)) (q (w 0x103423e4af1912e 0x27ac2d289ec95e7 0x2b5e56b888495eb 0xd3418c4af78c82) (w 0x71c565831a95f3 0x227644f889c95f7 0x2b3e1ea8acf1055 0x273a57ec7570681))) (q (q (w 0x159a57fc9fd15d6 0x237443e4b01886a 0x14ac581c80110fb 0x2bbc3204b05838e) (w 0x1c7c2c2852d15df 0x2c262038538960f 0x1d3c31084370ad1 0x2c2e11389428ad3)) (q (w 0x16e62de85b90c81 0x27222dec2e70531 0x28e2586c9bd0b52 0x1502587ca3314ee) (w 0x8640f84b11880e 0x2be617b8af89627 0xc4e18e86ef0625 0xc763a28749148d)))) (q (q (q (w 0x28d258ac74b0ec9 0x200a58bc9c90236 0x46c51c47d18fa2 0x22544374803939a) (w 0x2c661478489103e 0x1a5c58dc6c90531 0x2c7e1b88381163b 0x1d243b14b218dbe)) (q (w 0x3a591ca27143e 0x1b2436f4b25886e 0x1bb42964b278d4e 0xef41ef45258a4a) (w 0x1f2c410452d8442 0x23cc46d4821851e 0x144429d4b299056 0x2cb63a883409657))) (q (q (w 0xed4597c26b0679 0x2cce39d8a689663 0x14ea554c6211551 0x12c423f4b358bea) (w 0xaa414c4b3788fa 0x2cee479882a9673 0x20c2509ca13001d 0x2cfe4408b3d913e)) (q (w 0xd242948b418632 0x290a5a1c72d05ee 0x287a5a2c59f0b52 0x2d165a28a270b42) (w 0x2d1e45588cd10fd 0xcf25a4c6550a52 0xf0414c4b4b84ca 0x2d3e3a2875e969b)))))) (q (q (q (q (q (w 0x1d82440c89f1101 0xfb45924b518e8a 0x2d4e1778288964b 0x22c25aacaed11b5) (w 0x1a9c36e48b191f2 0x1c2438b834296af 0x2d6e35386de96b3 0x14a25aec2f50685)) (q (w 0x207c1474b5f8e02 0x2d861378286903f 0x17325b1c4dd0da5 0xa220d9c51b0366) (w 0x90c144451b85d2 0xbbc1ef42e785ce 0x1abc17486e696cb 0xccc3e7883696cf))) (q (q (w 0x2be41a682f71056 0x6825b4c7370e42 0x71a5b5c2270226 0xac436f4b6d8bc6) (w 0x152a5b8c28916df 0xbbc1434b738af2 0x2dde46e88f496eb 0xcc2588c5f31621)) (q (w 0x15b43b34b79873e 0x2df608881a096f7 0xc5a5bfc40d0cc5 0x168c3af4b818e02) (w 0x217e46e885e9707 0x247a5c2c7750f31 0x235c3e04b878292 0x2e2e000881b1713)))) (q (q (q (w 0x2e361ba83870531 0x12240008b8910d5 0x2e3e17b83149713 0xc8a5c8c8d710d5) (w 0x1d1c3b04b938606 0x2e5e3028548972b 0x23cc42e4b998e76 0x17bc2e64b9b90f6)) (q (w 0xbdc1984b9d8362 0xddc1c58298973f 0x1f263e587c89743 0x219a3e5c30701c1) (w 0x2e8e24487df11ca 0x229c29186fd0ca1 0xa623e7c7cf10f6 0xd1419183bf055e))) (q (q (w 0xc2438c487b8606 0x2e9644f888c914f 0xc2414c4ba79076 0x2eae3bb87189753) (w 0x1cb42ee81010a4d 0x2ebe11d8318975b 0x2ec64f883f913d5 0x15225d9c7b5139d)) (q (w 0x12725dac5070e86 0x1b9436f84d50d62 0x141c2934bb787da 0x2eee2cc875e9773) (w 0x2a825decba70a95 0x1df414c4aa18e86 0x2f065d38334977f 0x2f0e09e82f70a96))))) (q (q (q (q (w 0x218a53ec13714f9 0x1f4c3fc4bc5913e 0x2f1e34e86de8ff3 0x8741ef837f0771) (w 0x2f2e3d389e49793 0x25225e6c3f90a45 0x21f447a4bcf81ea 0x2f463da89fc91eb)) (q (w 0x1f063e187c10001 0x1cec2938ac9172d 0x1c0429347c38a0e 0x13a436e4b978632) (w 0x1b9425a86b697a7 0x13a43724bd58dbe 0x26f41fc89c297af 0x9cc5d4834097b3))) (q (q (w 0x20f63e9883c97b7 0x2de25eec2690531 0xbdc18c4b79869e 0x20ca5efc0fb0696) (w 0x2e2c14747d38fa6 0x206e40d828e9067 0xa62435c86b0911 0xdcc14c4b8b86da)) (q (w 0x6c42e64385870a 0x2f8e3bd861b17c3 0x20ae41588f30fe5 0x26d25f2ca7910b9) (w 0x26da5f3c355069e 0x2f9e5f389cf0696 0x2fa639680fb0631 0x2a325bcc73d16f1)))) (q (q (q (w 0x2fae39e81350752 0x1fd4430c8cd10c1 0x2f3e07d8bce97db 0x24225f7cbed0309) (w 0x1ebc4cd4bf180c6 0x85c107894c97e7 0x2fde57687f297eb 0x1eee3de87bb0001)) (q (w 0x149a3dec2f31791 0x2a642a74bf98bba 0x141c3a1813d1526 0x2ff65e0854e97f7) (w 0x2ffe3a1813d05ee 0x5fa5dfc69b177d 0x149a600c52717ee 0x3d46004c0397ee))) (q (q (w 0x26641a7899a980b 0x29f61028a7c980f 0x2e62604c7750f35 0x1bdc1974c0b8a0e) (w 0x4dc4b4432f866e 0x30363d789b2866f 0x198a5e1c7431785 0x1c042a74c0f882a)) (q (w 0x304e07b81849823 0x1f563ea88350669 0x20d63fb8b3d062d 0x2fb40c14b3d8dd2) (w 0x305e17a8340982b 0x26ca60cc4150a81 0x1c6260dc9a50c0a 0x38260ec5150616))))))) (q (q (q (q (q (q (w 0x1e8a60fc10d035e 0x17743e14c218786 0x322611c1010e5a 0x1d0c5fe4c2580fa) (w 0x309e2d4876697fb 0x118a614c5a10ecd 0x16844d24c2b80b2 0x30be2888564985b)) (q (w 0x153a610c77d1841 0x30c63a18339174e 0x30925c5c3791715 0xa4c1ca4c2585e2) (w 0x1e9c4fe438f871e 0x30ce5708316872b 0x2fea5e1c34b1785 0x14f261ac0f5041a))) (q (q (w 0x15d461a4c378a22 0x30e647c88a4986b 0x30c261dc6ff0ca5 0x1b7a61ec3a90292) (w 0x2da61fc6e5096a 0x15d45fd42c98592 0x19c437c879297f7 0x108c309854a9883)) (q (w 0x1bf43384c438afe 0xb845c54c458a9e 0x2a640be4c4787be 0x2ac0644c499886) (w 0x31362f385269897 0x313e0d381a91631 0x22a25cdcb9b08c9 0x14642b348a996ee)))) (q (q (q (w 0x284a5bbc75702ca 0x2b242934c5182ca 0x2e2a62aca7518a7 0x22da62bc37d14c2) (w 0xdfc14c4c59913e 0x300c0be4c5b86de 0x317639485289807 0x25aa62fc9f11762)) (q (w 0x31644314c6195fe 0x4ac09b8c6090c7 0x118c5f6817c98b3 0x14c02a834297db) (w 0x1aec35e8b1898c3 0x318e37e86748d7b 0x19f2632ca8708c1 0xb1c13a4c678c92))) (q (q (w 0x31ae12d867298d3 0xd0c1a08c6118d1 0x153a634c15f0ace 0x108c2b88aa51592) (w 0xf7a552c5070e7e 0x22dc33a4c6d85c6 0x223644686ff113e 0x31be1ef83b318b5)) (q (w 0x31c663782e318b5 0x1cfc2a7888d1861 0x14ac47a8782911b 0x2d1e5a3865091eb) (w 0x2df245ac8cd1169 0x2846274c3180f2 0x27c050883298e7 0x77c0f181a7034a))))) (q (q (q (q (w 0x184c4bc4c7583fa 0x14aa63bca4514d6 0x23344554c79967e 0x31ee2e785409157) (w 0xee463ec2c107bd 0xb4a63fc3791716 0x31fc1dc82e10156 0x153a63fc3791716)) (q (w 0x2a1446c4c8198c6 0xcfa642c54b1907 0x149a643c751076e 0x30e44424c8996aa) (w 0x108c1fc854f0caa 0xb0c59c4c398c8a 0x322e08d853c9673 0xc8a646c3f308c9))) (q (q (w 0x14446454c8f8e2a 0x1f263e480009923 0x7140e3808b189d 0xb8c5c54c9383fa) (w 0xf7c1d98b8a992b 0x29e05380c8992f 0x2d321e7c365079d 0x7040ef4b4d878e)) (q (w 0x21e440485290a46 0x221444488f911ba 0x141c2b883f90a9a 0xb2c19f48098e52) (w 0x1d443ba83c70f36 0xd141638342910b 0x191433948898606 0xd1444483ce91bb)))) (q (q (q (w 0x32661578322879f 0x5ce002800302e5 0xcf2426c84f1099 0x191433a4c9b8582) (w 0xf3a64fc423193b 0x327a1e7c88910f6 0x1d441a2487b8e7e 0x2b42734c9f876e)) (q (w 0xc0c4428b8c89cf 0x32865df879a910b 0x24a2651c57f144d 0xee41ef4ca5980e) (w 0x32a62b88a74994f 0x32ae1c083710531 0x32b639681011899 0x32be14882970725))) (q (q (w 0x32c665582c51811 0xf7a659c7110f35 0x315264dc3b31936 0xa429e4c558a0e) (w 0x32de2118548996b 0x203265cc3b50679 0x1cd4599480d909e 0x1e743648bbe9667)) (q (w 0x2e444294cbb8f42 0x2baa429c4050912 0x32ea5c8c30302ae 0x1d343608c2115b6) (w 0x25e40a489e295b7 0x325664a8c969843 0x2efc14c83c30f39 0x1e7c38287a0992f)))))) (q (q (q (q (q (w 0x25d40a489dc8f3f 0x28a41fc8a4e8f43 0x2a3e2728a8e997b 0x1b4a026c04d0591) (w 0xfb422442c98d2e 0x11061f684408893 0x192a222c3ed0889 0xfb4221464b87e2)) (q (w 0x106e1f5841a8887 0x106220bc3eb082d 0xfb4223441987d6 0x1ade34a86b6888f) (w 0x2eea369c69716c5 0x1d2c3b04b638e92 0x32462cd8c909777 0x1a8a352c68d0d49))) (q (q (w 0x8d413046a38d1a 0x98e11a826284c3 0x1012180c2370601 0xf94216440587c6) (w 0x1afe34786be885b 0x191a201c3e30805 0x8cc12046478d22 0x2a061a58a808483)) (q (w 0x2cc257cc72115f1 0x5a42b44b3182ce 0x2d860388b608ad3 0x302a5efc72d17bd) (w 0x1a1c43d4c0b8ade 0x29be39f8a6e90f7 0x310a538c73f14e1 0x1c946264c43826e)))) (q (q (q (w 0x2dc61748b70989b 0x2faa3e1c56f0f85 0xd2c5ff4beb8696 0x2f6e3aa8bda97ff) (w 0x316214ac295176d 0x126454b4bb7827a 0x2a361a58a8c952f 0x1af2620c7391881)) (q (w 0x88c63f46bd8d1e 0x30e639f8c3898b3 0x23e3c7c70001 0x1f1400047bf8f7e) (w 0x8e3e680228003 0x10a3e2c7d70085 0x1fa406a40438fb2 0x3563f580d48f9b))) (q (q (w 0xa3a3ebc819051d 0x209c180428f903a 0x1f6643384888603 0x12223f4c8690911) (w 0x21bc24447eb90da 0x122643884889033 0x1702257c873095d 0x228c32345c19122)) (q (w 0x207646887028c8f 0x1c0a413c8d50e05 0x23ac3b9470391a6 0x21a6473877290cf) (w 0x201a3b9c8ed0ee5 0x23cc257480791f2 0x170647985c0895f 0x1f9a40ec8f31039))))) (q (q (q (q (w 0x23343e247e7919a 0x1fde44f87f68f8b 0x1f32405c89f1015 0x213c40247cd913e) (w 0x10e4278042900b 0x210a06ac84f01a9 0x23943ec484391ca 0x203e474880e8fb3)) (q (w 0x1f5a3dfc8e90f7d 0x23a43f447d791d2 0x213e47488688fd3 0x215a409c8d71025) (w 0x231c000485791ae 0xa3e463828e8003 0x1f8a3f5c8c70fd5 0x22543e347e3912a))) (q (q (w 0x206644a88188f8f 0x1ff23f2c8470fc9 0x211c40b47fd908e 0x1f7642387dc902f) (w 0x3a3f0c8470fc1 0xfbc00744938926 0xfae1f5800e87df 0x3a1f0c3e1001d)) (q (w 0xfc400743ed87da 0x1236246800e87e3 0x3a24cc499001d 0x28040074847933e) (w 0x21b6502800e90d3 0x3a437c9e9001d 0x286c0074871942e 0x2246504800e90e7)))) (q (q (q (w 0x3a44ac9d3001d 0x26ec007489f925a 0x3e4a8800e9147 0x1272006c00d0939) (w 0x2c24e4007800e 0x127611c86468017 0x308a323cbdb0679 0x123c54b48c78ade)) (q (w 0xf5e1eb8cb0919b 0x30e2468c75718d1 0x54443748d38d0e 0xbe441948d582b6) (w 0x103424042f985f6 0x326401382569067 0x3450942578646 0x235e52e80070016))) (q (q (w 0x23960ad815107d5 0x239e0ad81511425 0x23a61ce81490665 0x23ae13687550d01) (w 0xe32476c83d0665 0x1e1c373877905d2 0x1aac1c848f38d4e 0x323c1918661060a)) (q (w 0xaa412c48f98496 0x24b61378b61050a 0x1c443be8c990721 0x267e594831692a3) (w 0x26ee12583070645 0x28ba4e9cb4d1659 0x27124f4c71f0e3a 0x1b7a500c9bd0846)))))))) (q (q (q (q (q (q (q (w 0xb3c1e64a058d82 0x28263ba8b850f3a 0xfdc04684f1095d 0x11f2257c69f0bd2) (w 0x92419144f187da 0x294250bc3030bd3 0x29aa50dca2b0d16 0x2f6e3d98a978f5a)) (q (w 0x308e39a857314e9 0x1c6e38d871d149d 0x30e638e87211385 0x31a6527868b1451) (w 0xa1419f83c11671 0x1d443608a91050e 0x1b0454843c184da 0x77c63981e298ff))) (q (q (w 0x2a82639c1e30146 0xe741a482f71866 0x1aac1348bbe9963 0x1b04502879b0cfa) (w 0x19f265fc6490e9a 0x1d4432486c104da 0xf5c1dd83de9983 0xecc1ef43d79956)) (q (w 0x33162c38a349987 0x331e16182cd0185 0x332628585091711 0x1492665c0f50a49) (w 0x3d40c28bf797ee 0x2d7c18b4ccd8bba 0x1e725afcb3b15da 0x4bc3e04ccf8eea)))) (q (q (q (w 0x334e387856699a3 0x1ddc30c85171739 0x53400087ee973b 0x1fbe17f8332829b) (w 0x1744291412f825e 0x1d3c3108cce99ab 0x33663a78cce99af 0x336e4f283bd12d1)) (q (w 0x336c1da83b712f5 0x3a4096817e99b7 0x337e30b88d699bb 0x2a0a670c7010665) (w 0x17c45844ce3885e 0x187c30c88d69613 0x39607287c699cb 0x1c005800d10dd))) (q (q (w 0x1c005887299cf 0x1d40654ce994ca 0x1ac05340758126 0x24e09c8cd080d7) (w 0xcca053c16d10e5 0x165c29d4cd1826a 0x187e30f856299d7 0x1ae03a806b1425)) (q (w 0x284a03ac5c30bf5 0x3142676c16302d2 0xf8c2914c5182da 0x22ec3524cef87ce) (w 0x21d245dc68d0fb2 0x15823ecc4f70fb2 0x1a9243ac753086a 0x1f2442a4cf18542))))) (q (q (q (q (w 0x7e1f1801f0806 0x100e28885970ac9 0x2e3242ac3c9199d 0x32ea679c6970596) (w 0x21c267ac3b706f2 0x19d267bc16d02ca 0x22ac46f403f807e 0x14941ff8cc899f3)) (q (w 0x19c267dccef0a4e 0xdec4b04cfd89a2 0xf401f4cff86fa 0x34063fc88e2807f) (w 0x1e72681c75d0306 0x1dd41e4874f0c42 0x25ac4fe89cf1a0b 0x18844bc4d0793f6))) (q (q (w 0x1b043724d0994d6 0x343632286509a17 0x195e25284ab0cad 0x2302675c51119d5) (w 0x20863468cf11042 0x1e7a460c4ab0ca1 0x10d433d4cf18d82 0x3446288853e9a1f)) (q (w 0x3272689c50108f5 0x1a743c34c9d8e66 0x345e01883ea9a2b 0x106a68cc4f508c9) (w 0x165c5804d1b8062 0x1ccc46e4d1d8a22 0x348609088709a3f 0x27ea673c9f719cd)))) (q (q (q (w 0x2b72691c7b70f62 0x2b7653589791a12 0x21da692c2f31235 0x128c04884f70fc2) (w 0x1f8609a833489ef 0x21de29e84b90bf5 0xfb246fc8b511bd 0x22fc3514d27801a)) (q (w 0x13a423f46a39032 0x1b14139867c9a53 0x33d63a88cf49a57 0x34003800b1121) (w 0x86c0354a419482 0x34b638687a280d7 0x1d5c21b816d0acd 0x13f420384789a5f))) (q (q (w 0x159c30b804511ae 0x14443a78ce30ac2 0x14442b54d31886e 0x17dc2f788d69a67) (w 0x33b467285629a6b 0x34de53b8cba99db 0xbac1718a771941 0x34e61de879e9943)) (q (w 0x30fa69dc3fd08c1 0x34f63608ca10d82 0x21d62cb851110e9 0x235a69fc4e90c81) (w 0x10626a0c4f909fa 0x350e29d853d0972 0x325a6a2c005021e 0xe1c66c8b85059e)))))) (q (q (q (q (q (w 0x352636286829a8f 0x19ea6a5c00b1a2d 0x22e26a6c7990e1a 0xf2c65d4d4f907a) (w 0x1824300886a9aa3 0x18262848cd48c03 0x3356532800d19d1 0x316462382cf1715)) (q (w 0xb8c14c4c478446 0x1c441914c5985d6 0x354e44c864099d3 0x349a6aaca790ca1) (w 0xfb2693c42f086e 0x102c2404d57821e 0x2cdc20d847c9ab3 0x192e34c864a9ab7))) (q (q (w 0x1a6623f802908ed 0x23726aec10f0a79 0x1b243cd4d5f8d72 0x1ab42f88aa29ac3) (w 0xb9405580c69ac7 0x1b241e5879a9acb 0x35a609a89709acf 0x313268cc0631a31)) (q (w 0x108467e4d6b81ea 0xfdc34f86509adb 0x16445134d6f8e46 0xe741994d718b26) (w 0x12ec20c4d73826a 0x4d41ce81e29aeb 0xe6c12e83309aef 0x97c19a4d798e82)))) (q (q (q (w 0x206c3e380931af7 0x13143384d7d903e 0x1cc43744c98992 0x230c35f4d7f80d2) (w 0x9941e3833e9b03 0x361636086e09b07 0x15826c3c265067d 0x1b0433d4d898c2e)) (q (w 0x100407c85249b17 0x35f63a08d7c81f3 0x11126c6c71f18a9 0x157c2214d8f89ba) (w 0x23826c8c05309b6 0x168c3b34d93913a 0x138c02580b69b2b 0x366626d84489b2f))) (q (q (w 0x31626cdc7511811 0x1a9c3c34d9d86e2 0x36863a883d69b3f 0xdc46558c591985) (w 0x1be437e88f49b47 0x22b4440852a91eb 0x23d43c186510df6 0x1b04650452b8e46)) (q (w 0xdec4a348f58e9a 0x369635486e69943 0x19d26d3c7d30635 0x15242a586fd0652) (w 0x26ca6d4ca851162 0x36b64d78dab8f56 0x26ca6d7c7b11361 0x2d8c4d24db1969e))))) (q (q (q (q (w 0x36d63a88daa9b67 0x32aa6dbc15f0ac9 0x36ee6048db98d92 0x26c46da8dbd876e) (w 0x26b43d587b11366 0x9c6138833c9b6b 0xd344cd8db51331 0x1d9c4d78dbf86ae)) (q (w 0x370e3d589ae9b83 0x2d660af8b590acd 0x36c26e2c06f07dd 0x1edc4d74db18f5e) (w 0x37266d889ae9b8f 0x15946e5c4db0889 0x1bd637a85269b9b 0x26c26e4c7b71b91))) (q (q (w 0x26bc3d88dcf86fa 0x5246114dd18ece 0x268434489a89ba7 0x37246e8899a9bab) (w 0x198a6e0cdc1132e 0x373c4cd4dc9991e 0x10126e8c7b70f62 0x1e8a202c7bb10a2)) (q (w 0x37444d74851951e 0x2eb2547cdc10b52 0x1d446de4dd795da 0x2a3c6df89969bb3) (w 0x2a3e6e085a9135e 0x26ba6dfc5130a7d 0x1c444284db59b6a 0x2594175852c90a3)))) (q (q (q (w 0x17f460d86071a6e 0x29ba6edc9a5135a 0x2eec6da4c6398c6 0xd346e889969b6b) (w 0x26646e085a1135e 0x2e2c4cb4ddd9b6a 0x26bc296834d05c6 0x376c303874512ca)) (q (w 0x26644d68ddd134a 0x93c3304ddb9b6a 0x16846e14ddd8d56 0x37046ed89b31836) (w 0x1404d80c69b87 0x18940de848b09ae 0x2ac0fa81ef0b96 0x26c2063c2e10772))) (q (q (w 0xf7a2e5c37d0f4e 0x26cc53b89ad18b2 0x26b41bc836d0b96 0x18960a48c548b97) (w 0x14b44a389650202 0x1cb43a182eb06fe 0x29bc5648bac9bb7 0x23d41b789a9128e)) (q (w 0x376c53b83df18b2 0xdbe28389ad0bb6 0x1d141b783d71361 0x844320436f935a) (w 0x2594063890909ea 0x2bb409581491132 0x17740808bad18aa 0x32ac1b88383128e))))))) (q (q (q (q (q (q (w 0x26cc3d389b10702 0x1d0c283872d06de 0x16842d389a51346 0x172c4cb834d135e) (w 0x26846e0856d135a 0x370c6da8999151e 0xdbe0808c54818f 0x52439683d78bba)) (q (w 0x16842d389a51346 0x37042b6834d135e 0x251c6e18db51332 0x172e1108965044e) (w 0x268c6edc1491951 0x26bc2d085a7134a 0x30b44d74ddf9ba2 0x377a616c7370e86))) (q (q (w 0x178c3208897150a 0x172c4cb837d1362 0x251c484896509ea 0x7e4113822b0442) (w 0x2a3c4d0856d018e 0x36d44cc8c2d1b86 0x2d444d740c79b82 0x2a3e5a889b28b97)) (q (w 0x31c616c99b0f5e 0x31e063899b1b8e 0x26625e6c7291799 0x19243304db59776) (w 0x370e28885669b83 0x26ba6e3c73f14e9 0xd6c6038ddf9776 0x301e063892307a6)))) (q (q (q (w 0x1d826e8cdd11bbd 0x265c1ac89af0ea2 0x3126efc0c71246 0x8b46cb8171008a) (w 0x377a6f0c1e70aae 0x3141164dd19ba2 0x378e27486e29bbf 0x152a665c3f91995)) (q (w 0xd4c2e54de58846 0x31c4918dd11332 0x374602882748b97 0x22ea6d6c5cb1b59) (w 0x2b7c33842a5854a 0x2adc3b04de78a96 0x5dc2a54ab78d4e 0x5de5e28ba508c6))) (q (q (w 0x19d26f4c7110f0d 0x1d846d64deb95be 0x37be1be89969bdb 0x37b43a589990696) (w 0x31c49187a71362 0x172c4d98c071336 0x2d8c4d140c79b5a 0x172e2bd8587134a)) (q (w 0x3152603c5110a71 0x16743b24dad8e76 0x1e7c1628c5a9bdb 0x333a6f8cbc9077a) (w 0x1d243b04df38e8a 0x37de1fc8b489beb 0x31126fcc02b0185 0x14a2622ca851162))))) (q (q (q (q (w 0x2e544d44dfb968e 0x162e2c58cca9bfb 0x332e2c183f90a49 0x16de2db85bb0a4d) (w 0x37fe11a82370661 0x2362700c13d0a9d 0x192438c4e039512 0x14e4017853a9c0b)) (q (w 0x33361078ccc9c0f 0x17742c38bf702fd 0x2df25fbc0f5041e 0xbb44884e0980ee) (w 0x382e02c8063050e 0x38362ed872519dd 0x5fa707c0f302fd 0x1492708c34f042e))) (q (q (w 0x3802709c0f50bba 0x1d0c1f383e50aea 0x385e59f83169c2b 0xeec70cc6c90f3d) (w 0x7d270dc7ab1432 0x150270ec79f05a2 0x19ea70fc11d081e 0x1b043cc4e218862)) (q (w 0x166c5544e238e9a 0x1d4c6874aa98a22 0x3400383e09a1f 0x3896080831687c3) (w 0x33e63ae8cf90ca9 0x159a713c7b11429 0xac412a4e298ea6 0x38b6177852c9c57)))) (q (q (q (w 0x2c02717c0810339 0x166c5954b018ea6 0x1ec41be8a149657 0x38ce206853c9c63) (w 0x11f271ac3690375 0x188c3cf4e37886a 0x2fc27b4e398d8e 0x23b6476888e89ef)) (q (w 0x281c43c8a851815 0xf942b685a10a46 0x359a71dc3e307ce 0x1f4c4574e3d8eea) (w 0x159426d85669c7f 0x1d242cc85649c83 0x233c41483169c87 0x391e1a583329c8b))) (q (q (w 0x65a724c2f7026a 0xc5a10fc21f00fa 0xf9c396810118f2 0x161c7094c7987c6) (w 0xe2461a894e9c27 0x223c3e98a811372 0x30d61a783e51c2a 0x14f263cc5dd18f1)) (q (w 0xa1a70ac53b0972 0x21dc29d4e4b85e2 0x393627e848090ef 0x3922727c39707bd) (w 0x14c2b24e518752 0x10f42b14e538ac2 0x395639689b8887b 0x1d2428885991ca5)))))) (q (q (q (q (q (w 0x39662c18e0c9caf 0x159a72dc6a70cc1 0x3ec2944e5d80a2 0x397e1f183e70e5a) (w 0x3802730c0630305 0x1d0c1f383e50af6 0x399617886e49cc7 0x13a427a86b91222)) (q (w 0xf8c1f2845d0ce2 0x16a43b2491187d2 0x39a603682869ccf 0x39ae28885971611) (w 0x1202736c1151669 0xbbc7344e6f89f2 0x39ce03681969ce3 0x394a6a3c74f1a8d))) (q (q (w 0x207273ac7050e1e 0xbdc18b4e7785ee 0x39ee17786e69cf3 0x9da73ec51507dd) (w 0x39fe144828505be 0xf82740c5150a75 0xb1c1ef43e18016 0xf82741c2df0502)) (q (w 0xb0c37143e1941e 0x10f60ae843c9d0b 0x3a1e38f85730eb9 0x198a744c5151c65) (w 0x12e43c34e8b8c92 0x3a3e70b85289d1b 0x1e7a748cb3b062d 0x11fa749c4d709b2)))) (q (q (q (w 0x1c3c3c34e958102 0x3a5e25884b50a72 0x3a663a984350d05 0x37b274dc5171ca5) (w 0x2b247314ded8e92 0x3836501892b1c1a 0x383274ec5191601 0x27442b685a90b46)) (q (w 0x38363b38ded140e 0x168c4958c351405 0x383450a87670b52 0x30d66f68a0713a2) (w 0x280c72f837d1371 0x383450a87670b46 0x398c2bd888715da 0x279c6f68a0713a2))) (q (q (w 0x309c4954c35986a 0x92c72a4c35986a 0x1a9c2e786611c76 0x24443438a0b156e) (w 0x22d472c8a15133a 0x221c4458aed10c2 0x1d1c50c8a0d1732 0x1d0c3b087070e8a)) (q (w 0x16842d38a071406 0xf9c1f287670ada 0x383661a89ff13a2 0x147471dc5ad0ecd) (w 0x198c29a83229cab 0x282c72fc24b1cb3 0x1d9c50689110d0e 0x1d84383870b0e8e))))) (q (q (q (q (w 0xf7c0fc8a7a9223 0x1ebc4f382ef1c16 0x1d843a28a190c0a 0xf941f38bff04b6) (w 0x20f417b8333072e 0x24444dc834b111e 0x22d42a18e551406 0x1644731888b10c2)) (q (w 0x4f43a18c3513fe 0x2446706892b13a2 0x13fc495c0970195 0x2446488899c93ff) (w 0x24464888df5140d 0x1b925ffc23b0511 0x136436f4c3589f2 0x1d3c71e4e0b8dce))) (q (q (w 0x13e420684769c1b 0x1b2c36f4e55885e 0x170c22285609cc7 0x3a7e70a85fb092a) (w 0xeec750ce930dc5 0x283c3c28cab05c6 0x17ac2f883e10d8e 0x1ec44f38a19142a)) (q (w 0x244450887b70f56 0xbdc1a68c7887c3 0xe0c1be894f1372 0x1edc3d889e7142a) (w 0x280c4888a1113a2 0x389c50843e187c2 0x1a14328494f9222 0x282a63cc3e907c6)))) (q (q (q (w 0x1a7453c8c790d4e 0x1d345518887141a 0x1b242fe879b0a92 0x1c846558e1b0776) (w 0x286471887751372 0x15e43db87ab13ce 0x1cdc1f38a0f07ca 0xf844e889111422)) (q (w 0x1d3c6b043e1929e 0x32ac1c08a770eea 0x1edc3d589e71432 0x253c4888a11141e) (w 0x2caa1f0c3e1140e 0x103460349118236 0x274628b8564929f 0x2852503c7130cbd))) (q (q (w 0x1ec44f38a191b7a 0xf8450787b70f56 0x198c715865e9417 0x2862507c713141b) (w 0xf843d58a0b0ea2 0x2cae0858e889417 0x2844603cbbb07c1 0x173c68a4a0b9416)) (q (w 0xc4440e4c798ca2 0x36f61db833c9a2b 0x67270dc26d0685 0x2d62713c029005e) (w 0x2d663ab80470092 0x30ba715c48f0c55 0x4241914c2f8eae 0x2040cf4e318496))))))))) (q (q (q (q (q (q (q (q (w 0x2e4e1258b929d13 0x11dc34c84bb0835 0x3a9607d8a929d47 0x36763538d9d0dbd) (w 0x21b2753ca9d0669 0x28cc0058007001a 0x16f616e85bc90db 0x2e8436282df0dbd)) (q (w 0x9a416f82869467 0x3aae3aa833e9d53 0x1122756c7471ccd 0x11dc24084dd0092) (w 0x3ac63a6867a9d5f 0x229a68ec7531a39 0x1d3434148a78eaa 0xc412a4eb38d82))) (q (q (w 0x118c34389f09d6b 0x222c19188610496 0x152c5f38ca501c6 0x13d4211818302fa) (w 0x273c09e817500c6 0xe244a64eb7842a 0x2fe275dc0f51d73 0xe244f8894d0e52)) (q (w 0x141c2b683230496 0x3af6385859d13de 0x3afe14482c10509 0x5f2760cb8d0642) (w 0xe247608bf500b2 0x221c3fc8aed1d7a 0x3aec3028dc7111e 0x27cc5f38ca513fa)))) (q (q (q (w 0x27dc3a3874b0e8a 0x16744f781750ada 0x19d415e8260994b 0x19244754ebb8ce2) (w 0x1bbc37483329d7b 0x3bc08187c88dd3 0x2c006889e9d83 0x1f2a49dc93b000e)) (q (w 0x366a761c515021e 0x1c843ae4d9b969a 0x2a741994ec586b2 0x2a2409e87431d8f) (w 0xd9414c4ec9950a 0x3b363c382b51d97 0xc5a767c1fb1c1d 0x145c6c442f985f2))) (q (q (w 0x16940d04d898e9e 0x1042a74ed18102 0x236441e8a85066a 0x32a2769c14b11c6) (w 0x2a840a4883b174a 0x2e9453a4ca98e86 0x15bc39d86050e06 0x3b5611c82370a0e)) (q (w 0x3b5e0bf8d010eb9 0x152a469c50711a5 0x3b66211887b15be 0x361a76dc41d0a95) (w 0x57c2b34d878766 0x17a609085e89dbb 0x265276fc7b71305 0x34040c24ee18f4a))))) (q (q (q (q (w 0x3b8e3d989929a03 0x3b8a772c3b31695 0x2eec4c8898f171a 0x1eb44ca87511b06) (w 0x1eb65dd89910606 0x1eb44c1898f1715 0x9946438ee09b07 0x260c1be89931b06)) (q (w 0x2eec4c883030f5a 0x360e2d28aac8f5b 0x25f2633c27318cd 0x22d433947ad8f5a) (w 0x4f419a4ee19072 0x26343028ed89dc7 0x8d43a28747132a 0x16b2774c7611dcf))) (q (q (w 0x1d9c383870b1cb2 0x3ba44c5824b0ec2 0x1eb44c08543027a 0x39662c8844b02ea) (w 0x3964774cdf51311 0x2de41be8ca49cb3 0x1534447883d066a 0x4f44ca85070c0a)) (q (w 0x168c4c48745130e 0x1d9c6f687610ada 0x8dc11a8e59130a 0x1d825bcc7ad1302) (w 0x92c72d4ca58e5e 0x22d443d898b1cb3 0x18142118bb51116 0x26544c68987130a)))) (q (q (q (w 0x1d1c2b685a70b52 0x1d843b387070e8a 0x2de44908c291312 0x1eb44c08235194a) (w 0x165c7194b7992fa 0x1d346044eeb8a22 0xdf476f4eed8d82 0xa025bccb791322)) (q (w 0x12ec20b4eef8486 0x3bce3d389949de3 0x8dc39285071039 0x4f476a42398472) (w 0x265449087250ed6 0x36543a285a9130e 0x1eb44c087610ece 0x37d44c48b791326))) (q (q (w 0x3b9c72f898a9dab 0x15dc0ba813d0b5a 0x37d44c48ed5130a 0x1d8438587070ece) (w 0x25f63d6898112fa 0x261c11c88871769 0x108c4be89210b4e 0x26544c6876b0c0a)) (q (w 0x1d843b387450e8e 0x2de44c987ad1302 0x3b544c28577194a 0x2ee211ccdf51312) (w 0x1ec44c9476b8bb6 0x8e611c899116f2 0x2f523d6c2691a91 0x82c0c2497d8d82)))))) (q (q (q (q (q (w 0x2e2c53b8c6c96f3 0xedc5b24bb986f2 0x32963d8899098db 0x14fa6a4c15b1ce5) (w 0x1d147794e5f881a 0x1b1c61a4e738ec2 0x3b562d18b4e986b 0x8dc11a834b1dc5)) (q (w 0x1d9a771c23912fe 0x39cc6524ee78b4e 0x39ce1a6875c994b 0xc2419f4ef38ae6) (w 0x2f7c5708ee29deb 0x2b8611c897f0466 0xd344c0898f1b45 0x8e44bf83571306))) (q (q (w 0x3bde1c189449dc7 0x264c11c897f175a 0x141c2b98ca51dbe 0x3be63e983149dbf) (w 0x66c0cb80810b55 0x3b7e76f89909df7 0x1cb411982370629 0xc6a77ec23912fe)) (q (w 0x248411389450202 0xd5c1ac8ee31306 0x1cb411982371dfa 0x220c3e9823912fe) (w 0x32944c989911dbe 0x108c4638ef6928b 0x26544c685a9130a 0x1d843b387450e8e)))) (q (q (q (w 0x264c4a2823912fe 0x2b865708921194a 0x265276fcbbb1301 0x2b844c187af16a2) (w 0x25164a28edf128a 0x2b8630284231785 0x26544c689851242 0x15b42d185a71302)) (q (w 0x1d9c3a587450e8e 0x8e44bf82350ec2 0x264211ac945130e 0x3672490c2350f6e) (w 0x263c3d589951b72 0x32944c989211306 0x3be2490c2351322 0x8e44bf8233046e))) (q (q (w 0x26347768994928b 0x238c3ae86850f56 0x15e4490898b128a 0x26443908ca51326) (w 0xe5c11c897f046a 0x2cec18a49219bfe 0x8cc11b8921106e 0x25fc11a89910e42)) (q (w 0x37644ca42338472 0x263c3db89830f56 0x26046528993046f 0x8ce11a89910466) (w 0x319a490c76f1039 0x8dc4c049458eaa 0x8d44c88233069a 0x8e44bf8ca51326))))) (q (q (q (q (w 0x1cd43b089908467 0x149a119c2330e5e 0x8cc7744235967e 0x8e60a98e9c846f) (w 0x1b7c37384d90591 0x2606018841692ff 0x333a4c2c59f1601 0x1b246044987872e)) (q (w 0x263c1c08cab14ee 0x260c11989890e9e 0x26443d587b7132a 0x21da119c993046e) (w 0x329411942378232 0xfa61f4849c8467 0x390a0f6c1ed1b2d 0x165c4a7449d8a22))) (q (q (w 0x260e2d28b2a929f 0x8e24c4c74d0ec1 0x1a1464e42398b3e 0x26363428d1e9317) (w 0x3a5a4c7c7351d0d 0x165c72a49918966 0x23362f588cc9327 0x23a24cac5871999)) (q (w 0x1dd44a848e98e86 0x2cae1a78d7292a3 0x3462633c2031aed 0x1d0c7004c9d8b22) (w 0x33361a58ea4994b 0x24b2469c57111a5 0x1cb45af492d8006 0x34663a68d3c96bf)))) (q (q (q (w 0x34c23e7c7290f9d 0x1cd46c64d1f8b2e 0x311639f8c449a63 0x36a269ec7431da5) (w 0x15fc0bb4d738e82 0x35de3a18ea682ef 0x49609280050251 0x4a631484950c59)) (q (w 0x18a633f87070d05 0x3512316c3071c61 0x1ca4469467f8a2a 0x234e038892c8d07) (w 0x34c2496c4911a31 0x6346f04d198ae6 0x11f40178d5a9a63 0x26bc0388a129a8b))) (q (q (w 0x17442ec84889b1b 0x8cc07880e49b2f 0x352e0068d4a81cb 0x236a68acd150a51) (w 0x3676762835916be 0x1c847628359133d 0x258c1bd89cc9b53 0x37663a28db993fa)) (q (w 0x148a6f0c23f0631 0x141c2b883f91736 0x101611984049737 0x173c2938b3f0625) (w 0x38f464b4dff8f0e 0x27f44b58745070e 0x27dc2fe86050c0e 0x199c125899a9c03))))))) (q (q (q (q (q (q (w 0x1ca41f989f10d4e 0x221c5768c550a4a 0x1d0c494813d14ea 0x177475c4e31939e) (w 0x15b42d48e011c62 0x2af42ce89ef1776 0x35da718c7590896 0x27c26bbca89150a)) (q (w 0xa2412d824b10f6 0x1ae45eb4e43850e 0x19143438de708c6 0x35fc08789bb13e2) (w 0x243c1788e4300b2 0x1fe443088b51d6e 0x108c2a5888f1116 0x1c2c3a389eb13e6))) (q (q (w 0x4f44cd87611b2a 0x27bc700857b0e86 0x24a45dd89cf16c6 0x2bb472c8c5e97af) (w 0x108c2838ca5110e 0x38c44f989ef13d6 0x1c1c3a387490ada 0x2eec4e787610ece)) (q (w 0x25345eb89ed01ea 0x32925ebc9290712 0x2f5c4cd4c5f9532 0x198425c898097af) (w 0x26063538ab70cbe 0x221c5768bcd13e2 0x108c2ee85071732 0x27cc4fe89ed13d6)))) (q (q (q (w 0x1d142b685a70b52 0x1d9c4f787070e8e 0x25345eb8c290ec2 0x4c42a74bd78712) (w 0x1cfc211857f0a1e 0xc6471f86549aff 0x1d4442a4e018e56 0x5fc54c8a7490ab)) (q (w 0x38c609e8aa49533 0x9c12b806d07dd 0x1cfc52a42578e2e 0x108c3384e3f8e6a) (w 0x4f40c04e438c8a 0x1eac5284e5586a6 0x3a5e3a887189d0f 0x2e444bc4e9d8eea))) (q (q (w 0x272c49f89e314d6 0x3a9e098854c9d4b 0x3ade036826b0509 0x3b4e0ae815310e5) (w 0x49a76fc7b114d5 0x2e22771c0090006 0x371c2a481310852 0x108c2a74b898466)) (q (w 0x353c19a4dc78e7e 0x355a774c74310f6 0x145c2b54d578242 0xbfc19a4ef78e9e) (w 0x1fb40824ef98286 0x263a082c2330f76 0x3a7a3f6cc231906 0x5cc13f8b8b04d2))))) (q (q (q (q (w 0x21dc11083dd0936 0xc0d08e07033a 0xdf4181870b00ee 0x360c08d824906f6) (w 0x28aa611c5e90e2e 0xf741444c838f4e 0x29926c1c24900ee 0xee45308a5d0f4a)) (q (w 0xb2c13f4e9f877a 0x3bf634b8b8b0b7a 0xc0c0b98e9f16c9 0x65c1bc837d0bd2) (w 0x308c2cd85a71b06 0x14fa611c11b00ee 0x123424c83eb0bf6 0x3a7e20c853e9b07))) (q (q (w 0x291a77fc7b114b9 0x25ea780c60d0c0e 0x3c0678089710c0a 0x3c0e398873713c9) (w 0x2ee4782c7a714d1 0x3c1e1be8a5d14ce 0x2ee4784c7ab14d5 0x3c1c3d88f0b94c2)) (q (w 0x3c1e0c6837d0b4e 0x99c5c58eff18ad 0x1b40cb83dd04fe 0x92c19187171b06) (w 0x169c611811b0c5a 0x3bfe783837b06fa 0x125c34a85030dc5 0x9fc1338b8b0922)))) (q (q (q (w 0x65c77e822b07ba 0x1c5c1838d8300da 0x1694611811b0646 0x125e1bd836d06fa) (w 0x95c0cb83d90f35 0x1e94384851514ca 0x297420c85fb0a7e 0x1a5c248849b14c2)) (q (w 0x169c2d2811b0d36 0x3c22248c37b06fa 0x29861be869b8f62 0x298477ecf0514cd) (w 0xfbc1338e6894c3 0x1b2c22080569e1b 0x170c74f444185a2 0x2982787c627091e))) (q (q (w 0xb4c0578f0f0f3e 0x3aa4133837d0882 0x166c2d28f0d1b06 0x2e2c1bd837d0b4e) (w 0xdb461184910b7a 0xf641108eff092e 0x2be08d8f07032e 0x6ec24785c71d3d)) (q (w 0x2bc220c5151d86 0x308c08d81970442 0x3c1c1bd836d0b4a 0x95c6c140af9dfe) (w 0x1cdc4ec42578236 0x329c2204a618e6a 0x2bc0ca806d04ae 0x3bfc24b84910b7a)))))) (q (q (q (q (q (w 0xdf41b6837b1e0e 0x1694611811b06f2 0x27843a18a42815f 0x2b5c2a5444194c2) (w 0x125e133827e8923 0x994530c18d0679 0x39a412b4ad78766 0xdec1be8c23050e)) (q (w 0x9f40d042578496 0x20433f43dd87ba 0xf74125828704ae 0x2f5212bc11b015e) (w 0xa621eec2990596 0x126c03685bd092e 0x1c5c18388771b06 0xde41be836d06f6))) (q (q (w 0x2bc611811b0646 0x19fe1f78d82892f 0x145443b849b07b9 0x308c1be836d0cfe) (w 0x2dac13c82430496 0x125c13d819d00a2 0x125c12b80af0236 0x241c1088942815f)) (q (w 0x7fc103890484af 0x9b4643425784ae 0xb341598eca87bb 0x125e0f98b1303a2) (w 0x126e02880550ac5 0x19fe09b860f0a99 0x14fa42cc8590859 0x80c0c14b138e26)))) (q (q (q (w 0x8cc63a4b6b826e 0x313e1198c4e9847 0x1af263ac2331925 0x8cc3dd46bd8466) (w 0x611980008f77 0x33223dfc2330f7d 0x8cc3e44c938466 0x1f0611987c08f93)) (q (w 0x207a3e3c2330f8d 0x8cc639481f8466 0x206e119881a98e7 0xa3a3ebc2330fad) (w 0x8cc67d428f8466 0x536119814c994f 0x7a58cc2331631 0x8cc410401f8466))) (q (q (w 0x24e11980929043 0xbe2664c2331af9 0x8cc76042f98466 0x33ee2e186268467) (w 0x290a6bec4e90dcd 0x24ca6c1c93d0b36 0x360e6c185990b4e 0x3a7e036826b050d)) (q (w 0x3b0651685a11261 0x3b2e2d38bbb124d 0x3bfe3e3881504c5 0x207a783c5c30c55) (w 0x20541304f0d8f8e 0xfe067803f0f8e 0x33e06780d103bd 0x3b02068c7c11189))))) (q (q (q (q (w 0xa22760c7591b06 0x13d448c4f0f8102 0x8cc2444f119452 0xaa43704f138a52) (w 0x1eec3ed4f158562 0x1d144f247db80ca 0x67a78bcbbb0ec2 0x38244738a1300da)) (q (w 0x37de3228df69e33 0x3c6e3a2874714b1 0x3c763a1813d1531 0x3c7e35684fd0db9) (w 0x1172790c7c90911 0x19ca791c4eb083e 0x20f445883350dfe 0x1d72792c8e311b2))) (q (q (w 0x1a9c3734f279c06 0x39ce39b8e729e53 0x3cae14380270501 0x1cc6398873314b1) (w 0x18a2796c0f312a9 0x57c6174f2f97ba 0x3cc62ba8a74985f 0x2a62128c2510ccd)) (q (w 0xe32799c203026e 0x1a0279ac291052e 0x3cde3a9826f087e 0x3ce630185ff10d5) (w 0xd045d4c2651751 0x274a79dc74b067a 0x1e8a5d4c33d1752 0x1cb47124f3d969a)))) (q (q (q (w 0x3cfe1fa8f209c4b 0x150270dc7551c35 0x3d0620781190b4a 0x1d0c1a5813d0665) (w 0xbbc4d64f4385ee 0x1f4c5768b96935b 0x110a5cbc8e311b6 0x215c2164f458092)) (q (w 0x57c1a1442d90d6 0x67c06b81a090af 0x3d262e78aa49e8f 0xd027a5c7f90301) (w 0xcba6e8c33f1ba2 0x1fdc7674f4d8f22 0x3cc1894f4f9062 0x3d4e3a6879a9ea3))) (q (q (w 0x152a7aac13d1aed 0x1f2442c4f57827a 0xcd43808ca490b3 0x198475a865e9eb3) (w 0x44608881969eb7 0x6727aec1430a99 0x67a7afc1530216 0x3641f64f6182be)) (q (w 0x179443540d9805e 0x4163e081050baa 0x20f409e8ce11949 0x175646c8a8511c6) (w 0x17964d687b713ed 0x2c62670c0530891 0xc0c19f4f638736 0x17945a88a5c9ecb)))))))) (q (q (q (q (q (q (q (w 0x26b43d789f68bcb 0xa122f2c5e514ca 0x318a4d6c0770492 0x52c64049f78846) (w 0x57c19e4a5d8856 0x318e02a8e5c94cb 0x27de54288b113ed 0x179434a86970dbd)) (q (w 0x1a5611d82808bcb 0xc4a34bc7c71029 0x2f9422e4c818476 0x4540cd4be58ca2) (w 0x19e033819e9cbb 0x31ee07183f318f5 0x33227b3c04f0889 0x18147ab4f6981ce))) (q (q (w 0x2ffe02c8bfe9eaf 0x14541858161183d 0x367607d8d9c983f 0x3dae098813b0f91) (w 0x11727b6c74f0f35 0xdc7ac4f6f87ee 0x6aa7acc13d0072 0xed41ef4f7186c2)) (q (w 0x47608e8c189ee7 0x1f02088c0770221 0x97c52e4c198296 0xaec15f867294bb) (w 0x3dde08c819c9eeb 0x9fa717c59f1c5d 0x167c7444f7980ee 0x39761138e5c9ef7)))) (q (q (q (w 0x7c2574c3f915d1 0x40c3e041f1809e 0x1f24215854e9efb 0x23042914f7f9ed6) (w 0xc0446748c187fe 0x33f2146c693051a 0xa344358b890852 0x2a1428380010f82)) (q (w 0xdf475c428d9162 0x3b5c7b58d968603 0x149c39a86310c06 0x2bb428385730e3e) (w 0x373a435c98f11b6 0x14a4200828d0ba6 0x267418785070a4e 0x26a4322813b0262))) (q (q (w 0x25941da83450eaa 0xa364cc812b026e 0xa342e9c0f51941 0x1d544d486451182) (w 0x4dc4b283b5068a 0x1cd438f87ed0256 0x1edc4cd85730a0e 0x236446d8a7915da)) (q (w 0xa364cc80c7131e 0xa342fe8cf51835 0x1edc4cd85431332 0x8047b887cc851b) (w 0x19409782ff0416 0x12243fe87dd0f92 0x12941fc84011eb2 0x14a45498e550b6e))))) (q (q (q (q (w 0x3294266871f0a4e 0x4f479885730a0e 0xa342e980658e6a 0x20f43fc8aed150a) (w 0x238c46d88d911c2 0x26ac063899b131e 0x1012097c7b7133a 0x612146c01908a2)) (q (w 0x4c409d828d042e 0x4bc39a87ed0a92 0x2a1447187f9133a 0x149c29484a511b2) (w 0x2bb428385730e3e 0x4be063898f11b6 0x133400c845110a5 0x61217fc54f0302))) (q (q (w 0x1fe443586310032 0x141c294852711c6 0x15cc4c788db15da 0x267409783458e3e) (w 0xbfa097c0c71356 0x14a42528f310b6e 0x373a17fc5070a4e 0x266c1bd8947189a)) (q (w 0x2bb42b98507025e 0x4be063898f11b6 0x251c1bd87b71335 0x32ea097c12f01ea) (w 0x107c244445186fe 0x4ec0988f6b080a 0x8f418945b787ca 0x1eac77689b28ba7)))) (q (q (q (w 0x26a43db899b076a 0x14a425284011712 0x236454287350ba2 0x1c7c29385db1362) (w 0x236c57685070ae6 0x4f44cc813b131e 0xd143f6813712ca 0x26744d5899701f6)) (q (w 0x612318c12f018e 0x4ec318828d0c7a 0xd143f685490262 0x3ec2938529094a) (w 0x2a144cb899d1356 0x236c46c87f915da 0x4bc063898f11c6 0x15cc28387350e3e))) (q (q (w 0x273456989c2825f 0x107c790428d9396 0x3ae44fd463187f6 0x24941be893e8f9b) (w 0x1ff61db83408fbb 0x214e5358c9f13c5 0xd041d683b30531 0x1a44467486b8bca)) (q (w 0x1f344db4a938d26 0x1b043248eb08f9b 0x33f63a887fc9943 0x2d326cdc5e51b35) (w 0x1a9c3334b4d8bca 0x14a425284049b9f 0x2b4c4f844a58a4e 0xbec18b4eb993f6)))))) (q (q (q (q (q (w 0x365c11985290c62 0x107c28385d10bb2 0x18c61c1894885f7 0x258c4f2822718e1) (w 0x2c6a7acc5e51282 0x1c1c65d8b8506ca 0x1a9c6e7865f055e 0x1ddc66a4b1b8bca)) (q (w 0x3dc630389789ed7 0x3e063a883b7199d 0x25aa7c1c9db13e2 0x3d4a7c2c9cf10aa) (w 0x1b0433e4f878d82 0x1e727c4c74d0c92 0x21c27c5c751076e 0x3e044db4f8d82b6))) (q (q (w 0x197a7c7c9cd136a 0x1c1c32f4f918e1a 0x27f45c8896a9f27 0x50c3f74b919252) (w 0x1ad635a82548fdf 0x29da7cac6490cbd 0x179414c4a778bca 0xee62f283b88533)) (q (w 0x2f22323c5e50c8d 0x17945ea4bc98bca 0x2e862f28ba097ab 0x2e2a1c2c5e50709) (w 0x179462d4b8b8bca 0x31be2f28c6e98b7 0x325256dc5e515b5 0x179459c4c958bca)))) (q (q (q (w 0x32ae2f28caa9673 0x325a5c6c5e51719 0x17941e74c978bca 0x22162f28884879f) (w 0xf024e9c5e513a5 0x179400343c18bca 0x2e2f2800a800f 0x351a006c5e50019)) (q (w 0x179469b4d478bca 0x36ee2f28dba9a6f 0x3162623c5e5188d 0x17945dc4c598bca) (w 0x23d62f288f49773 0x36826d1c5e51b45 0x17946384da18bca 0x349e2f28d2698e3))) (q (q (w 0x37c23dec5e50f79 0x17947664df18bca 0x16f62f285bc9d9b 0x125a519c5e51465) (w 0x17946a544978bca 0x25f62f2897c9a97 0x3cf279dc5e51e75 0x17947974f3d8bca)) (q (w 0x2f762f28bdc9e5f 0x2bfa2f2c5e51751 0x273a57fc96b0606 0x1c4514b919722) (w 0x2ea61cd881e9147 0x22527c7cf8f1395 0x21c27cbc007001a 0x4bc4914f99801a))))) (q (q (q (q (w 0x3e6e3d8893e825f 0x3a41ff8f7f0911 0x3e4293852319de 0x15cc39a871f0a0e) (w 0x348c67a89e281d3 0x1b046a640f98f62 0x353631b818299df 0x25e27bfc5fd01f1)) (q (w 0x3dfc76f4f9d8f62 0x3e7e3648b8a9eff 0xffc21680391a99 0x2f3429180e9194a) (w 0x23643fc8aed150a 0x4f44c788e311b6 0xc941f08f9b06a6 0x141c30185ff1efe))) (q (q (w 0x16f2074c5730e3e 0xd641a2442d86da 0x35363d88a151396 0x3dfe07d87b11395) (w 0x3a60748f9b1a9a 0x322607d8c891d89 0x353638f89b71252 0x1c7c4e68c891281)) (q (w 0x3e8e16e8c5a9f43 0x36bc3d88e2d12f1 0xd3469e40e981d2 0x38b44b34d3d85ee) (w 0x3bcc66d8b649f4b 0x31c39a871f1f4a 0x131c22e4fa7931e 0x3a46914fa9899a)))) (q (q (q (w 0x3eae69e823281d3 0x2f52074c0e91dbd 0xbbc04082e71f3e 0xf7c1bc8a769f5b) (w 0xdfc53b4faf885a 0xbbc7d9c3df1f63 0x3ede1db83de9f6b 0x3a27dccac91b8d)) (q (w 0x92c6e440e98c0e 0x3eee07a8cfe9b93 0x3e27dec7b1127e 0x285449f834506a6) (w 0x3b7c2fe8fbd0f62 0x3d41bd896281f3 0x9945c54fbd9282 0x3f063648c5a9f7f))) (q (q (w 0x29da7bfcf7f1f35 0x2c4514fc38d56 0x3e47bf48a3801a 0x3f1635586609eff) (w 0x3e2c69b870d055e 0x3bcc4938fc78ea2 0x1cd438f8935124a 0x3f161238fc49f93)) (q (w 0xd4c4e18fc71369 0x236c4c78fc91d8a 0x3e847bf852715da 0x1cd438f850701f2) (w 0x3a607485fd0ae6 0x17f46f8860712c9 0x3e64cb8101128e 0xbbc29686071f39))))))) (q (q (q (q (q (q (w 0x3f1e03682769eff 0x3a60748f7f1b5d 0x3dfe12386ab0ccd 0x3f26471883d1541) (w 0x3a669180e91dbd 0x3f2e0ab83c90bc9 0x3f363a88b4d1975 0x2bac10f885103e9)) (q (w 0x1d446a481570792 0xd4c1be8f8e843f 0x249a428c77f0fba 0x263c4288ec51de6) (w 0x21462938aed11b6 0x24727c7c37d1f41 0x1f7448f81011be2 0x3f3e30385fd0efe))) (q (q (w 0x3d407d837d0c61 0x1c7c28388511f9e 0x1dd47c585730e6a 0x141c7c785fd01d2) (w 0x214607485730e6a 0x3e3e29683710b79 0x8844b44fcf92ce 0x211a7d3cfa71de6)) (q (w 0xf7a7e8c007001a 0xdc453b8fd38b7a 0xdf407c4fd58702 0x263c46d8aed0a4e) (w 0x15cc38f8507018e 0x2c2e1108b0a81f3 0x236c7d34fd79faa 0x3f3c7eb8bad15da)))) (q (q (q (w 0x141c30380f906fa 0x21442b987350e3e 0x17f407487751f16 0x3e9e1c1896281f3) (w 0x3f661be89cd0202 0x236c7798da313c9 0x27347ec852715da 0x150c780822106fa)) (q (w 0x15cc39a871f0a0e 0x32ac2de8cc29de7 0x3e47794cc386e2 0xc0207cc0e910a2) (w 0x15cc6a6892901ea 0x3e12428c5070e6a 0x279c2fe834506a6 0x27f449488510c0e))) (q (q (w 0x325a1a2c0e901f2 0xf2c70c48519ace 0x27f47eccb8d1de7 0x96c12682849fb7) (w 0x53c0aa833510de 0x27ac04081970256 0x12241ff83f513e2 0x20f457682330a46)) (q (w 0xbdc47188db1a7a 0x87c4e78e73069a 0x26dc080894d0432 0x1c7c28380e31fb6) (w 0x266c4f385730e6a 0x3f644db421f93fa 0x2bb446d8f851ce6 0x1c7c283821f0a4e))))) (q (q (q (q (w 0x17fc4b589fd0ae6 0x3a42fe86070c06 0x2822074c34501f2 0x249a07cc70b060a) (w 0x3eaa10fc9b501f6 0x3a21a2c5730a0e 0x2c7cc40e98f6e 0x9941c243f5800e)) (q (w 0xc0c3a883c9067e 0x3eae3648b8c9f33 0x19527eec4250a9d 0xf2c70e4fdf8c8a) (w 0x3f862748c2a9c3b 0x2f3c48e81011249 0x1e8c1e58ba09fc7 0x1e7a7f2c7750e0e))) (q (q (w 0x52c7ee4fe78d72 0xd6c1a889269fbb 0x3a631780e886a3 0x3e664bc8f9912c1) (w 0x3a2a423c079108d 0x2ac0614e8b8496 0x56e0ad8b2e8187 0x2cbe16f82e90531)) (q (w 0x4f417f4fe98506 0x15cc39a871f00ca 0x3b3e09b8ece80cb 0x2c2e585821912d5) (w 0xd6409b81fb1dad 0x3f544f14feb8e6a 0xefc14c4fed939e 0x191475d43c5878a)))) (q (q (q (w 0xc047cc89e29fdf 0x3fc60958d189f33 0x3e6c4fd885301ea 0x3fd63ee89289fe7) (w 0x4ac1be8aff139d 0x3e647f980f51a32 0x2bfe3d88ff5025e 0x3e663a883b71b75)) (q (w 0x2bfc4da8d4d1396 0x1ec42b987350a0e 0xc0467f89fa95ff 0x3fde1c18bce9fe7) (w 0x3d47f98d4d1396 0x3fd457f81371a32 0x1ec42b987350a0e 0x3f544e54aff8f6e))) (q (q (w 0x17742ed8ff29ff3 0x18c631889ca9ff7 0x176c2ee8ffb136e 0x3a43db8aff1ff7) (w 0x3f8c7f885e495ff 0x24fc1db83830702 0x1c7c6444ff1924e 0x141c6a687b11fe2)) (q (w 0xc3c09785730e6a 0x35361c1891c9913 0x256a7f8c929127e 0x2b9410e894b0782) (w 0x273c1e089f295cb 0x16400c8b8915ca 0x4ec09b81f9030a 0x2b9628387350ae6)))))) (q (q (q (q (q (w 0x3f542f2837f12c1 0x845c44ffd99b6 0xbd41368be913e6 0x3ff44b58bb715ce) (w 0x282c2948ae51fda 0x2a1409581370276 0x1fb43fc87d315da 0xd6447188db11b2)) (q (w 0x141c7f880fb1d8a 0x4bc2b987350e3e 0x17642ee85db0ba2 0x4be0748aff1912) (w 0xbee2b9871f05f5 0x3fd2097c7b7025d 0xd4c3f64ae58f62 0xe0c49f4aff827a))) (q (q (w 0x15cc5d6891d0f62 0x236c57689290a0e 0x15cc38f8ae51ce6 0x3a409787b715fe) (w 0x1fb40958c9e825f 0x31c4cb89991336 0x1f347f9863095cb 0x5d41be8b908c63)) (q (w 0x1f347e789b68f9b 0x3eb23e6c1751d4a 0x272c4f18f111726 0xdf47cc89b495ff) (w 0x26da57fc22b15fe 0x2e264fd89cf110a 0x190457f8faf1ff1 0x1f345c481ff1723)))) (q (q (q (w 0x2a1407188970c62 0x15cc39a8a751a32 0x2e42644c7b115ca 0xd744c788e1113a) (w 0x3fc0ff80011082 0x15cc07186311712 0x5d43d88ae51416 0x210642989ca8c63)) (q (w 0x49c3a880db0ff9 0x2bfc420837d136a 0x3f540fc82270c82 0x1efc0088b891082) (w 0x236c4c7835d107e 0x18c42938aed1132 0x4ac3e681470282 0x141c28e87b11912))) (q (q (w 0x5d450585730e3e 0x25820a0cffb15ca 0x3fb20a3c94b1f32 0x1ec40a3822718e2) (w 0x10144088fee828f 0x136c4c3435d8f7e 0xcc04f844903c6 0x11ec4f9841d06ba)) (q (w 0x13d44f580810782 0x190448784e90942 0x282c0fc8b0b044a 0x273c3a8894d07e6) (w 0x25ac1c58fca86bb 0x18c64a689cf13f6 0x11344f5808108f5 0x113627483f3083a))))) (q (q (q (q (w 0x1f360cd8e0911a9 0x112426d84dd0f31 0x1904103890e907f 0x20fc23d84e90a02) (w 0x1f342d580810782 0x1d441ae8d490c62 0x27ec4e7894d0eea 0x225c29183f3028e)) (q (w 0x3bc4068aed116a 0x2a1407181010206 0x1ec444788871116 0x1fb453a8d19018e) (w 0x1d6428385430a3a 0xd762b987350e3e 0x66c02388470b55 0x38c4a38227032e))) (q (q (w 0xc2c5768527175a 0xedc3fe88db067a 0x26644cd898f0ea2 0x141c2a1851d018e) (w 0x18c62b9871f0eb2 0x20414482af0bc9 0x278c78882ef076e 0x197420d47cd8f62)) (q (w 0xa2437384bb0062 0x13d44ea808108f6 0x3e64274890d05de 0x7e411586410f9a) (w 0x1f346368fec8f9b 0x2a1444c8549083a 0x51c5d6887915da 0x15cc39a85070a3a)))) (q (q (q (w 0x138431347cd8f62 0x17923fecccf1812 0x17bc67345e5969a 0x27ac55184fd107f) (w 0x2a145d68a6f129a 0x141c44c889715da 0x186c27f8ce69083 0x8444b58f85121e)) (q (w 0x19041c5894d03fe 0x1b7c27484d91082 0x1abc50289f316ce 0x27ec4e785e505d2) (w 0x4ac31887b10f9a 0x36821aec57306ba 0x266c4d88947044e 0x51e0a386319332))) (q (q (w 0x17943e6c6af1545 0x211e3648ba09083 0x211e4238b711b35 0x253442088d500ee) (w 0x18c40a389fb139e 0xd742e785db0bba 0xe0c4a341418282 0xdf44cb8bad028f)) (q (w 0x15cc28387b11362 0x263c46d8aed1336 0x3eb465e435d818e 0xfcc3d889cb1b92) (w 0x15433c84488c63 0x2dd423d88418dca 0x13d44de8081186a 0x8ac320890b09d2)))))))))) (q (q (q (q (q (w 0xdf47ea82ef03f2 0x225c29183f30c62 0x221c54280e315da 0x1fb453a8d19069a) (w 0x1cd438f85070a86 0x38b461046318ae6 0x2d545d648538f62 0xdf47eb8fa51ce6)) (q (w 0x141c318814910a6 0x18c619285730e3e 0x25844e582271f5d 0x25241138fd49217) (w 0x214a485c90b06fa 0xd343f681491fae 0x18c42ed85dd1216 0x3a40978141064a))) (q (q (w 0x1ae455d463186ba 0x3bb467389f31e3e 0x3f640f586230c36 0x392c61a884083d7) (w 0x11ec0f5823105e2 0x7e432084e9089a 0x2041f98dc913e2 0x3c7a0f5c301037e)) (q (w 0x21bc67389ad19e6 0x188c0a781550c36 0x1b24372444d9fb2 0x13a41ba8b8d165e) (w 0x11344b581ff0c82 0x20418081eb032e 0x148c1f98dc91762 0x26dc57688b5112e)))) (q (q (q (w 0x221c4458a8501c6 0x1fb453a8d19069a 0x1cd438f85070a86 0x2e320f5cd230ae6) (w 0x13f478f86e7058a 0x188c673444d8d5a 0x25ac7ed88418c36 0x5040f581491a46)) (q (w 0x4bc1ae863101d2 0x2cbc36486e290a7 0x1e1c2598375171a 0x214c485c7750d5a) (w 0x214e318835d1a46 0x38c4a68b0b1df5 0x236c5768527175a 0x147442989b71ce6))) (q (q (w 0x1c7c3ac85070a86 0x7ac0a4812b0ae6 0x4bc0a0835d0c62 0x6c424b41eb81d2) (w 0x13f467388410bde 0x6c6040847b09f2 0x2e844f986c91e5d 0x11bc5388b6706ee)) (q (w 0xd140cc81b11b2e 0x27ac040831701c6 0x25ac585841d05f6 0x2a1409581490a92) (w 0x23643f687d315da 0x34f417b88e311b6 0xc044db8e73069a 0x176c2ee89fb129a))))) (q (q (q (q (w 0x5041ae863103d6 0x15cc39a871f0a0e 0x4be0978a0b01d2 0x1c006800b001d) (w 0xba41578288801f 0x4be3db812e8283 0x6c61818fbf190d 0x31fa0f5c76d0b81)) (q (w 0x278a17dce1b04da 0x2040a043459f1a 0x125e11e831486bb 0x4ac5db8cdb1659) (w 0xc2c70d45c1826e 0x1b0417486de8c63 0x214e0058fd08edb 0xa624c3c00b1f2d))) (q (q (w 0xdf4535498f875a 0x3e9c53549ad8f62 0x26b47d085db0bba 0x4bc2b987350a0e) (w 0x27f2572c12f13fa 0x258a4d6c12f135a 0x26b44e64aff8bba 0x375c7ac49ad825e)) (q (w 0x1fb453a834d110e 0x1fb62b987350a0e 0x11ec35386ad1a35 0x28ac04086e70512) (w 0xbbc20e84e909ea 0x2a1444c85490c82 0x17745d6887915da 0x89c11589631236)))) (q (q (q (w 0x1cd4283851d03f2 0x27f43d88a6b0ae6 0x368c5354b0b9366 0x3a44d68b0b0f62) (w 0x2d56572812f13fa 0xd3417b899f1ce5 0x3bec0718b5513ca 0x14743f6812b1616)) (q (w 0x15cc38f87590a86 0x26cc572817501d2 0x3a64d6812f13fa 0x386c097c71511d5) (w 0x267e64d8caa8fdb 0x21ca074c7b701d1 0xaec13149ad8c62 0x3a63d580e895cb))) (w 0x192585c26d1d55 0x16f4144406586a6 0x5aac24b06da 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,981897982155915292),(15,25390246441303524251942918),(17,124521868339641412000743429),(31,3991994021096221501338927721835645101815275524),(33,130868802688602808906743815),(38,113260906135695),(50,39190326541199315507580780537013566795643286134804),(51,7969714099905612619911),(53,5030552625516973389041000359534712),(58,1135029716476592284),(73,14647012062339038109700),(83,76774722469722402436710526),(87,959372835650085017),(97,53199193144132843315757192),(99,1376313),(103,86441664369572614550757395),(104,1652857348336697348),(106,130869245464505973024653331),(108,896324638145159302),(114,14942159953224739758086),(116,544993836008136789),(124,631425892784853725417055871134),(130,144295177574126863061208438789530416365572),(136,6235720159176139391109),(142,8449599696438547423365),(146,954862087519273109),(148,139652943757470),(151,1040440377856123049),(160,11611218056),(163,139101174300700),(166,212945636025492529259076435972),(173,855784545856987271),(185,963870386419851397),(187,8701411239907704825711267949256729),(216,1148524020133961897),(217,9224371956933029240979),(219,837756402579759253),(245,126035128804232467466305562),(246,122607224676495),(248,67102725513416617487417479),(271,6715425574331791884309),(281,15089819494550180372486),(282,93393799624234754296659988),(283,623987674226953477861527462021),(284,1040449724912705683),(288,1315106069726666756),(296,1062975419295572101),(299,86871888756769),(304,1324087980348203014),(305,1324114368627269638),(312,855784546259615879),(326,8117378109642684268596),(327,1806001728584532012),(330,1071976571437711533),(332,12483674284),(338,37480722203628425615786021),(356,1144045712428351662),(371,869294245496037512),(380,419247152002633911266214393359402937663492),(381,1148544910854791318),(383,2096708343687157076980366556645598685327418915267044098068),(384,139100368142364),(393,1387139475112755220),(398,136905774579798),(407,11437260579666835849238),(411,6715326459403781218327),(414,104465886920854),(418,76167972019532010070442038),(424,819738703185846329),(430,110512529809561),(439,19608465930102068645621777045601361942),(450,12148129949),(455,138551351476380),(458,139650862653504),(476,106115691282591),(480,1148544910854791304),(482,105015642783903),(487,76775866208404963610247316),(491,2393611563733015098010211117670422),(494,9408879915220948369577),(496,1491011),(500,224307217989731),(501,108311694327940),(502,109411205955716),(503,116008275722372),(504,124804368744580),(506,1135026966690889852),(513,9076798001594171465878),(514,247610980104290664207699984388),(523,954875284611965060),(524,1026932878649892996),(525,1026937276964839556),(534,106115020234921),(542,8191327264457945718919),(544,136353804632183),(545,963883583378350214),(546,1035941177416278150),(547,1035945575462789254),(548,1035945575865442438),(550,139101979877557),(552,9408947485158948716701),(580,15053020595190753755202),(582,112709740839044),(584,13023824702788266934294),(585,113809252466820),(587,93091568209845899315527725),(588,120406322233476),(589,999917878961823879),(590,1121518367436087446),(594,3791284591385592259339281184908107224923029508),(599,126035128835749417312296977),(612,108203214755541699263078479),(627,71939277558301698171330705),(632,65289410733093407115231364),(635,24483625863555102776827908),(653,95119098544264),(658,12544200349672429617172),(661,7707625167042290613445145177653268),(662,1148524019664019609),(677,12617996333166656798742),(680,10367493556174091501590),(689,999917878962077846),(692,9408812373322373521543),(709,102762421323924269040902169),(731,17614299407966004495187798652459606020),(732,12986917703841495646235),(734,106115355779241),(736,5172467588787402351493090816237591),(741,136900472676377),(745,11363649243757330931732),(746,7646760601025529179849719768604697),(754,1148518521837527190),(756,959366238378991749),(768,14610393321811133169730),(772,12544308437712955416644),(783,7969961827575153287318),(786,19608465930102068645621777045735596052),(788,130857387475110),(790,1031423831812808851),(792,1040432130579153043),(803,1040435979809554582),(805,15436906723),(811,107598678058756989990314020),(831,846786653540582525608260788249),(833,31133566489239492302766102),(842,96768366002213),(843,1328598175166021636),(844,972891882211819653),(845,17047715961),(849,269902968788186869195566759980),(850,1639378441399271468),(858,76473302878739515617616004),(859,1135037413527748780),(862,314470321470415540720478142508),(863,1648386740299874350),(873,1144045712428294318),(884,11437508280944943357974),(890,102763085514801162939441172),(897,129359564235807841105625138),(909,138553766912117),(920,139653412757623),(949,102763306875727848363696148),(950,1148547662855119017),(953,14905536733288342437946),(975,140203706269886),(976,8486322015906839584791),(982,1108012515215138985),(989,1751936540138848260),(990,106113543676049),(991,1769950938648330244),(992,1787965337157812228),(993,38387674831768577091616788),(994,128450951049373550557331463),(995,1823994134176776196),(996,1842008532686258180),(997,7748447747163028619411),(998,140204712886445),(999,1032474637598514425730978979908),(1000,3514653),(1001,3547445),(1002,124825944559043676800860182),(1003,1769972931565568044),(1004,262470492148165809933201719312),(1005,21763099804354644795244548),(1006,869278299288141848),(1008,767558489734897463723427094553),(1009,3318031),(1010,3350799),(1011,3481873),(1012,14499618272979467206722),(1013,14794766178158820032578),(1014,1040440377856041110),(1015,93696104843582412694151187),(1019,3514649),(1020,3547417),(1022,77078356160939276384059550),(1023,3416349),(1025,9371635122109512581172),(1026,3547421),(1027,3383583),(1028,160630060596891669320068071977207424327702),(1029,3514655),(1030,3547423),(1031,3219749),(1033,3252519),(1035,3350823),(1036,14942340130748496445506),(1037,1783483730447679532),(1038,126035018231867610875183154),(1039,1819512527466643500),(1040,37480722140567033904218156),(1043,130568490055422470280331314),(1045,2531609),(1046,3449141),(1049,8449581680390435315848),(1050,10367592617771425742868),(1054,3547447),(1055,76472712479359561232523328),(1056,9408843892471847182400),(1057,3187007),(1059,9408978988914252685448),(1062,3547457),(1063,14499708363666732302394),(1064,9408965512753543741599),(1065,119860593524904),(1066,1148557008100057247),(1067,9076766458802244731033),(1068,252563344724350999821138575364),(1071,3449161),(1072,3481929),(1073,2941257),(1075,14757962780698666025018),(1076,900800198816596040),(1077,9076667379610442629270),(1078,981901280825409620),(1079,864771401797632064),(1080,1134987379439861884),(1081,1143994578694602878),(1082,1040453574143418569),(1083,76170370389032406965518484),(1085,13208332683068834390054),(1086,3449173),(1088,3514709),(1090,140204712583349),(1092,1107986125795221654),(1094,17282053251296826546188019068156821526),(1096,963850593599782998),(1098,819735405523927094),(1102,3514721),(1103,684627416702812184),(1105,981897982156111924),(1107,9224412492627606724791),(1108,3121509),(1109,3481957),(1112,3383655),(1114,3481959),(1117,37480722203628425615786028),(1120,59157542118927522824365464420080042061),(1123,4685864854623749578781),(1126,1139531116745236680),(1127,124826092412252981700476978),(1128,569517707998579924663146971289),(1129,8523422693281852891271),(1130,7084373967159050666048),(1131,1117012568181407864),(1134,108203214782563847118823462),(1135,3088743),(1138,887309742174822532),(1139,9150409303414520447096),(1140,93694961046367352297766943),(1141,1040455772025577641),(1142,103669742742809814099181590),(1144,3416445),(1145,626466878999079603339101806748),(1146,140203236270257),(1147,3383679),(1148,76170776109298042581254292),(1157,1148557006959190185),(1160,990910129817165977),(1168,1032480380512733986576573022258),(1173,62871706577752443885592712),(1174,140203236368577),(1181,981897982155882520),(1186,1071983720276615343),(1191,1031445275377049801),(1192,9408969986663605567636),(1214,9408974511706863960236),(1215,1144044063160664238),(1216,9335174023513498091720),(1217,1031441426146336915),(1218,8523364151435908554902),(1219,981897982156128310),(1220,17114800359),(1221,13208413748962578186278),(1222,13208413752811003355174),(1223,869299743725306028),(1224,1139529467276435661),(1225,1031442526463713481),(1226,3136252768093556908040),(1231,1139516820879048854),(1238,628943362175325446270681645182),(1245,1031423831812767891),(1256,9076798003793396162710),(1257,1148518522240204950),(1268,125358553636981),(1275,1022574139598789428403421913126),(1279,7563957791726800871560),(1280,8486403092793753395252),(1282,140203572125872),(1283,129757741736132),(1284,631425893670432554441829171358),(1285,67),(1286,8449626707038980866180),(1287,8449559153044570308740),(1289,1116972980930379896),(1291,824258248953725061),(1293,9371972920119112179817),(1305,1139540463600345245),(1312,981902380337037398),(1326,7261949424761318277199185171636231),(1328,8006742712535601127577),(1330,968378385771577497),(1334,116561655308377),(1335,12618036868861838114889),(1336,12618036865563303231567),(1337,117661972242521),(1338,103367511432038939215175702),(1339,140200686117036),(1340,3416421),(1341,1906764406486890619787100750528520),(1342,3210048751587784073224),(1343,1540278906014392345),(1344,1387155418165714969),(1345,9408812373322977894598),(1346,3383639),(1347,2810185),(1348,3383607),(1349,19607897943394122334570776875350802452),(1350,2393542236369772647757286555721750),(1351,16711483518),(1352,130857387319462),(1353,15237542093418975084594),(1354,140203706269907),(1355,1144052852139696193),(1356,19608019702233996569353263451172159508),(1357,84931392682915844300881942),(1358,12617996333166656643094),(1359,93696104730989123407880214),(1360,93694961032856553415680031),(1361,140204713017564),(1362,287233222348656069942127542292),(1363,9408839395470833500310),(1364,1148536116774953113),(1365,103366367693365725098336287),(1366,7969952822025367494789),(1367,93091568007182266614915097),(1368,11363568183911840456729),(1369,1067452076055625780),(1370,1067469668241670228),(1371,139104932896988),(1372,7969862721992052097160),(1373,108203214782563847118823494),(1374,8006751685094735937600),(1375,1121515614495211592),(1376,977365239832674376),(1377,977347095474798616),(1378,8006697660041149349940),(1379,8117540287063797440665),(1380,2810197),(1381,2531613),(1382,1866120348840465588042324057948172),(1383,11400380605616900931616),(1384,9408695258289840373902),(1385,140204712960220),(1386,990884285454975076),(1387,65591346981561035033682073),(1388,103669669072943054303297556),(1389,1148544913472061599),(1390,623997346740324037168890609694),(1391,2941271),(1392,2576121061911433025961610363322393),(1393,1148557008704118967),(1394,1324114369768120326),(1395,1148518521434792086),(1396,881448370657337257603008897060),(1397,1148518522240098454),(1398,3416405),(1399,12581102847218328141856),(1400,15200540505685084471328),(1401,8449581680389965529224),(1402,8006751703236677795904),(1403,12654889823513166348320),(1404,11363739315200122454036),(1405,2352987311010934225596850825756684),(1406,968378385771675798),(1407,1144000075715551317),(1408,8523368657784919367830),(1409,2793757),(1410,2352987320683521518249789710565388),(1411,299609902658406729827106422804),(1412,9335025395928628043977),(1413,1040435979809603753),(1414,8006697660043565269044),(1415,7822288786995836600404),(1416,7969952819276588228756),(1417,1022438075987951764),(1418,16711876791),(1419,9150274193224595308596),(1420,262470492037476332793191841836),(1421,1148557008570138820),(1422,140203773083820),(1423,140204713042113),(1424,1148557009039663280),(1425,972887478728573000),(1426,968384434159108228),(1427,1148557008569761967),(1428,3088693),(1429,93696104744499372198453273),(1430,1148522370866495638),(1431,12483698857),(1432,869295344739147911),(1433,139654620700759),(1434,9335025395928627650708),(1435,972890232944377992),(1436,105015844151461),(1437,3416373),(1438,10367606128570307854356),(1439,2793781),(1440,103065206019002957306298388),(1441,1785062519713513864012229450694676),(1442,977365239832690760),(1443,103065206253218178899132484),(1444,19275915559573569796066474858350149652),(1445,855784546259771542),(1446,140200551833772),(1447,17114800344),(1448,2089209),(1449,106114214822024),(1450,1031430429688012936),(1451,139104194699472),(1452,7969961814377993674887),(1453,139104194699440),(1454,1107986124788383795),(1455,126033763704625419824570388),(1456,1040442026653720711),(1457,16711868629),(1458,106115624149152),(1459,139102180974761),(1460,36572293687334791498874900),(1461,693273021577870709375000322056),(1462,10478313601414578995212),(1463,130853696282789),(1464,130853494923400),(1465,12618117933655130685462),(1466,106114214838408),(1467,972895730301067411),(1468,693273020434010430175254290440),(1469,2039897),(1470,7969714102104837128325),(1471,1031448573777617060),(1472,11363716812595349856276),(1473,136905708183753),(1474,1148557009711120606),(1475,5829855722268025618455),(1477,12953493678),(1478,16980025518),(1479,11363716797751875772452),(1481,1031424932129874068),(1482,2040039),(1483,7646755650474334818982092440109076),(1484,12618144951954360123462),(1485,2353017036080536666313911580565512),(1486,1139531116677685405),(1487,93696104730989123407880230),(1488,16979968157),(1489,9924825742699498405954),(1490,3514711),(1491,2810167),(1492,122105418783589787358388268),(1493,9335160511064878760114),(1494,12544182333624451244061),(1495,93093376058319117262143508),(1496,8412616123095850721344),(1497,105565331103798),(1498,103366625961301253502320695),(1500,140200686035104),(1501,2039991),(1502,11474298200596664598550),(1503,140204578291884),(1504,103669742715787666243502102),(1505,232759326963731764562383650841),(1506,3514697),(1507,15973351533),(1508,106114684543133),(1509,139650191564854),(1510,102762421323925919114084425),(1511,810733700538114069),(1512,139650862661757),(1513,15973843025),(1514,1135037963283333292),(1515,1139547607808778304),(1516,8412616116498780954676),(1517,139654889152577),(1518,1040433780048076967),(1519,11363577185613537116185),(1520,75566055071195379098968221),(1521,9408830389920510238877),(1522,19275996696640531701773554442528407620),(1523,864791196093325337),(1524,93090424309049696622772249),(1525,314463369482712331315556114457),(1526,17281748995341499459303909360840900616),(1527,99437395542479395497345032),(1528,756683907134595081),(1529,12886278271),(1530,105563585519641),(1531,3136252768093556908054),(1532,102762974708232082421948436),(1533,215427259092119380839597547540),(1534,1785067471473744751977227037753366),(1535,96768364945417),(1536,19275672138467955724196192034754838548),(1537,19275672138467955724088101795205906440),(1538,19275672138467955724196192035023298582),(1539,2039875),(1540,1148557009711120574),(1541,1540300897388240966),(1542,17047027777),(1543,1031448573777313925),(1544,103367511405016790554009622),(1545,693273020434118520414937350149),(1546,99437395542479395497361416),(1547,1107989974219931699),(1548,119989097627488584571437060),(1549,139652339400799),(1550,9224480046622218576019),(1551,959367336615452819),(1552,9297978755151536250903),(1553,389300641935207681905832873525591345864708),(1554,7674606730971398152334),(1555,16711753881),(1556,16711868569),(1557,99136972084698533870510150),(1558,16711680168),(1559,8191327264458348617881),(1560,7969898751339095335045),(1561,11474397262193998839828),(1562,140201625723056),(1563,972895731307806868),(1564,125356406153333),(1565,107598678076773038303895588),(1566,2576083923407838528698169916964895),(1567,15973589168),(1568,7748766872050519959116362566647870),(1569,103367843513964111937658905),(1570,1022571721747150195846537592854),(1571,106115020087441),(1572,172880557991349938983517529779463591723016),(1573,62870636662092569238446216),(1574,102763306749625409193877524),(1575,2150128559605231334346751075393563),(1576,9150553435095270719608),(1577,103669669090959102281662484),(1578,2393611563733162676467502080507924),(1579,106115020210300),(1580,12953534641),(1581,12953436317),(1582,102762421305909871135719444),(1583,84930285846742924660236313),(1584,1107994922022486151),(1585,9076770979996205637767),(1586,103669226351078687398985736),(1587,86441664383096057816621070),(1588,9298185943824139755625),(1589,108205022599515166275854434),(1590,1148524020133863584),(1591,869295345208918173),(1592,106115154313373),(1593,3189150858733424164177580376726053472253952017),(1594,386578382959305069783817477890380000296977),(1595,9372081014208897974367),(1596,7221164292122016912313637610954820),(1597,972894623742074901),(1598,869299193432563872),(1599,140203236155558),(1600,1387199398697934868),(1601,139651399524424),(1602,13909268418326325411862),(1603,1148524020133937318),(1605,7969952822025031950489),(1606,99139185693987379016704008),(1607,124806717800596),(1608,968391031027835033),(1609,262468981064678267941168398340),(1610,106115154485408),(1611,9408947485157673500831),(1612,99517749108884),(1614,12101532526851450413073),(1615,1148524020133961878),(1616,140203236565190),(1617,9150485846462082768921),(1618,103366404595866019574505497),(1619,462803294968600701273900144005811613515780),(1620,1906761930002459846718472539512863),(1621,16980123822),(1622,102763306749625409194074141),(1623,138550546129052),(1624,35062058795057287434330132),(1625,1148553160883159219),(1626,7969952822021810364549),(1627,846786653983331405525146026057),(1628,869295344537821334),(1629,1148553159809417388),(1630,9298185943824139460677),(1631,9408879935012627415209),(1632,1148544913941913769),(1633,1139516820879122592),(1634,1117009263874220057),(1635,7047444454062500708488),(1636,28317776302989068642133190450579977017154502541316),(1637,12544240884268099248148),(1638,84628017489329076144701465),(1639,1148557009710989502),(1640,767558489956262898957153460249),(1641,9261373529272213880982),(1642,1144034165945630846),(1643,1148557007630352543),(1644,1148557008100319422),(1645,869299739899117598),(1646,693273021504043187489376247827),(1647,77078171589914098054824056),(1648,1035945575865442455),(1649,9408812373322977894601),(1650,9150589481488032718968),(1651,981897982156210240),(1652,138000857333908),(1653,990910129817329812),(1654,614083549412826601206813065336),(1655,1148553160413659334),(1656,140203236507838),(1657,139104261415079),(1658,1148539963723669685),(1659,9298127387684947132540),(1660,20106967047813608386982015733418360868),(1661,1004424227301474462),(1662,1148524020133937302),(1663,106115019800604),(1664,113944505377854945593819144),(1665,20106967047813607907177487843408920584),(1666,1148557007630295199),(1667,64986846921532349673291806),(1668,9298163434072474353694),(1669,140203236393136),(1670,107598678076773038438522948),(1671,1071983720075550921),(1672,990910129817288852),(1673,905332389907144840),(1674,4650168178185767948605416452004964240816775205),(1675,108312969494662),(1676,36573474445607390108893204),(1678,1040449725718405270),(1679,77078171553884201188122744),(1680,76170185763930494244798588),(1681,16913006713),(1682,1144020420103487504),(1683,8043748802220925706372),(1684,972888033719287889),(1685,1108012517094252719),(1686,9408947493957323702462),(1687,7969961829224622252167),(1688,37056632180424777868648959363538632844),(1689,9076798001594171441302),(1690,9335169515514481582200),(1691,1148553159809441964),(1692,1148548761762930847),(1693,812120101569158100485777981445),(1695,12987449131896866013216),(1696,1117012568382709880),(1697,68916741670855888258367620),(1698,68916741666347340694462600),(1699,9408979010357816631455),(1700,6752269527285920596103),(1701,981897982156251301),(1702,1139516818797592600),(1703,2941239),(1704,9408947485157740609695),(1705,15348114458274760884256),(1706,126034796825896133218549828),(1707,959376134184804486),(1708,7969930301278451204229),(1709,68916741666347340694356100),(1710,7969952822025031950483),(1711,108207678930658481849278502),(1712,1148555360443285679),(1713,140204712829133),(1714,7674633752569565028492),(1715,1148555360443162783),(1716,7895918079571503816727),(1717,102763306749625409193877529),(1718,886400735277397600364078424137),(1719,107599010100150317097787465),(1720,136352864346137),(1721,8376892688969619483514553105850423),(1722,1067478469435760772),(1723,1022566885453503851782761398294),(1724,93695551342177711003418671),(1725,767558491468895913001336619015),(1726,15839133777),(1727,12618036865012607426579),(1728,1765480330611507246),(1729,977398225181523992),(1730,1148547662855405744),(1731,9076667379610442653865),(1732,1148538315999994054),(1733,1148553160413692102),(1734,9150490364358582894712),(1735,1076486768202145926),(1736,122608969900183),(1737,3088737),(1738,16711852233),(1739,15053020596840490975298),(1740,1035950524204638342),(1741,1148557009173799084),(1742,299617156656059788918845251609),(1743,139105000005852),(1745,139101174423712),(1746,125908041703600),(1747,15975402814529660551188),(1748,299617156656059771325451018260),(1749,17047027833),(1750,2576153250166027710283027342082068),(1751,16912810105),(1752,136903694549057),(1753,136903493222486),(1754,16711483446),(1755,74357129233564152391721113),(1756,1143983578880049180),(1757,1148557009710751934),(1758,1148524020133838998),(1759,990912328840544404),(1760,129757876101284),(1761,9076770979996407218326),(1762,7785431306752970793092),(1763,103366958002694580072947734),(1764,1031432078955454612),(1765,1035950523265114246),(1766,4990042280206309504225034221305990),(1767,139103590449316),(1768,74357424264358147099312296),(1769,103367622112502831582208031),(1770,1035937876733272169),(1772,9187591007088845160476),(1773,846786653651258485350775316511),(1774,125909249466541),(1775,4219177001118470015299023543566472),(1776,762606126775057607192802918405),(1777,130857722839121),(1778,103366958029716727928528918),(1779,19608344260406572436277187413438677014),(1780,139104060407987),(1781,103669742931986839857840166),(1782,16711868617),(1783,139101174300724),(1784,1148539963723473053),(1785,1148557009912316094),(1786,2040023),(1787,19275915564526236647572706930163220500),(1788,53198824209243672341971077),(1789,19275996696640531701773557191911440404),(1790,16711483494),(1791,344407298485793898796376122307242885414932),(1792,2109620692288900960889202582781972),(1793,3088695),(1794,9224480049372071608498),(1795,990910679573217413),(1797,15839387824),(1798,1148557007630229663),(1799,693273020434118520415205924886),(1800,84628054292745229137264660),(1801,1531270607113789465),(1802,972894631594926228),(1803,12581201906616571936788),(1804,140202632265903),(1805,1040432131183288470),(1806,9408839372927153725590),(1807,8117540287063193264261),(1808,9076870067985174880457),(1809,140204511650014),(1810,11363577186163293044765),(1811,972885831676248197),(1812,8523368657784919343254),(1813,1144036914724708510),(1815,7933005268139210096788),(1816,2353014557480190524965911041089556),(1817,8449581680390569533588),(1818,119857371906203),(1819,8523368657784315347080),(1820,140201625632927),(1821,1121513969188143256),(1822,1148557009710604447),(1823,136354877857879),(1824,9076770979996205965462),(1825,886400735498763035597402202185),(1826,2474746160557239841455093315944468),(1827,767558489956258394258014412822),(1828,93696104730988573517668377),(1829,92919873806472),(1830,972890232944361608),(1831,106114684551231),(1832,93696437024583479422345241),(1833,9076798002144061571207),(1834,693282995252875096854754394120),(1835,1121518367436087431),(1836,1139536614974202025),(1837,139103590695076),(1838,7969952812676565639318),(1839,8449599694789079015572),(1840,693273021061321329719944331281),(1841,129756265054383),(1842,130855843733649),(1843,136905708085401),(1844,792726454291079303),(1845,1139528917520589001),(1846,9335025395928627650713),(1847,972891332455989384),(1848,869287647956377735),(1849,113643491678315717419524149),(1850,1130525566757953671),(1851,1032478869355459468289500438581),(1852,11363716797751875772436),(1853,129756332302505),(1854,117112149426308),(1855,8486322021958314688646),(1856,990910679572709523),(1857,869290946692677792),(1858,1071986467646464175),(1859,139653278539876),(1860,7969898756287098986646),(1861,1040457421158785193),(1862,1139548160517578949),(1863,2352977417163207235220786267963412),(1864,15385107005820423782420),(1865,140201759989950),(1866,7969930299079226892441),(1867,9408965501757622247602),(1868,1071983719337238694),(1869,9076798003793396162695),(1870,9408979012556504359090),(1871,824255500174696583),(1872,9408911464059450671280),(1873,71637267500358471861739718),(1875,846786653651262990050518048787),(1876,127005338443912),(1877,1040435979809603750),(1878,136904701452441),(1879,72241804197143180798927044),(1880,1148548762367180998),(1881,140203236311206),(1882,887308094182588581),(1883,824251651548455047),(1884,9408830375071331418176),(1885,7261830582517546880698291272990726),(1886,1040457421293019305),(1887,96218610172040),(1888,1121515609998917656),(1889,959366236768223379),(1890,113643491687322916674248729),(1891,56830784658964547859598668365763633174),(1892,1022566885453503855081363529753),(1893,1121515618521497624),(1894,1139548159443722414),(1895,693273021577830175329086578713),(1896,7859218291844841676948),(1897,9371914347487110922366),(1898,140204444393673),(1899,20106967047813607907177487843408920596),(1900,255046176938117856474140295190),(1901,12618469214426132832278),(1902,74356907868128918665355417),(1903,139654889193593),(1904,93998336402091954316001318),(1905,954862087519248519),(1906,869295345141883030),(1907,16711852185),(1908,2089338279360887753966861708214294),(1909,1031442526463664276),(1910,140204712976574),(1911,815248301188522150),(1912,1067469673342738564),(1913,140202632143007),(1914,1107989974488637606),(1915,9408839397120100843670),(1916,93696104843579114092019731),(1917,614082944839078682571887001748),(1918,139654890193016),(1919,30830043577577798159613956),(1920,139652339318879),(1921,139650191532151),(1922,139654620749944),(1923,1144036915731349662),(1924,139654889177209),(1925,9298028307394237268089),(1926,262463237744553761983627837444),(1927,905320293467455641),(1928,1135017066924834897),(1929,31058203380797880962463520292804677593601029873670),(1930,130855843766437),(1931,16711139382),(1932,5030572427117177516946135622762616),(1933,136905774579814),(1934,1906764406487444022121956890583060),(1935,139104194502857),(1936,262470492037476332790507159556),(1937,99135754527531525179252804),(1938,7646760607675248525644175455338518),(1939,93998447118591790729068600),(1940,139103590547632),(1941,96768366002309),(1942,7822122094977765023765),(1943,8781690619463803961513),(1944,103367511432038389324652566),(1945,19608019702233996569393809042360705044),(1946,105565197295772),(1947,1040455773166313607),(1948,14610298740171107565634),(1949,9187334333253415149718),(1950,77078245480485829779841196),(1951,17614096571487847391846150224063021060),(1952,990909029500002437),(1953,11437373172956055117849),(1954,963883583378350217),(1955,972865490711109768),(1956,547204560013328044837371559956),(1957,130869466852455905547681800),(1958,767561211847313592031891472406),(1959,765073542712670575809599315990),(1960,11363446580123690835993),(1961,1148555359906750654),(1962,1022566885453503851782761398297),(1963,103367843446410117325971481),(1965,8707894651362471149736),(1966,846786653651262990050518294547),(1967,7969961830870668173448),(1968,7969961814378463568008),(1969,17614096554156082120668585983862038572),(1970,1107989974220185766),(1971,1035941177416278159),(1972,231979223474086450316355096172058013672210891461009412),(1973,9372085538152712339582),(1974,1148555359906619582),(1975,812120101569158104334538973254),(1976,1134993975838236759),(1977,869295345208918175),(1978,108203214755541699262930991),(1979,7969952790685863182469),(1980,6494015113553259995269),(1981,7933005268139679883414),(1982,119989023840511190087385094),(1983,125907236135081),(1984,1148557008100139191),(1985,77078356079876674463203382),(1986,77078356052838581608562718),(1987,140204511649982),(1988,140203236565158),(1989,1148555358832697527),(1991,9408978994411810840729),(1992,138004548853956),(1993,135805525598404),(1994,129757876101316),(1996,140204712665271),(1997,138548666638360),(1998,138549069291550),(1999,140203773141173),(2001,106114751733917),(2003,1144053406526062620),(2004,99135754559057272326660164),(2005,140204713042101),(2006,631425590774800289088237019289),(2007,1148524019999645856),(2008,140200686117021),(2009,1148524019664027805),(2010,1148524019194265757),(2011,1148524020133920928),(2012,103064726547790922779271190),(2013,7121258432159866363925),(2014,76773910803976508374949909),(2015,869295345544536231),(2016,140203773141149),(2017,1148548212476879039),(2018,125909249401001),(2019,69519950026403262925840521),(2020,113944468511401592092008479),(2021,9408663730893022814361),(2022,140202632208556),(2025,869299194170777760),(2026,1148557006153785504),(2028,1148557008100040863),(2030,846786653429897554816993255431),(2031,107598678058758090038738980),(2032,99139628564472732379062342),(2033,810733705034899477),(2034,77078356124915427704037533),(2035,140202632265839),(2036,837762450564874376),(2037,20106926453279003920802055338839973908),(2039,7261830582517546880699940540432390),(2042,684615317376630808),(2043,9334921794986866581525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721343,get4 s2721343 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721343 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9fa4c7c3b3131d 0x3cfa5c4c26700da 0xfa44904b9187f6 0x2bb432288c087d3) (w 0xbbc5e448c194f2 0x108c63285489243 0x32261328caa976f 0x326e6cf86a71f21)) (q (w 0x3cac68dc2590501 0x28a41c189529a7b 0xefc59c4da193d6 0xefe0ad8eb71d3e) (w 0x375e4e7838313c5 0xfa2704c4f90591 0xfec1fc8b910f92 0x1edc1be89f487d3))) (q (q (w 0x3a44e387b114be 0x89c7d18c6e87f7 0x39cc54988d89c5b 0x36ec52f4ea585ee) (w 0x298c3a883b70f62 0x277c3db89f50f56 0x1cd42b983fb1d4a 0x3a607485070e3e)) (q (w 0xfee0b381611425 0x3a966e38adf10f5 0x3cfe4af80f51279 0xcfc13f82ab1699) (w 0x3d44a04f598ea2 0x21ac1e74f8d92c6 0x2e2a1e7c3031932 0x315264cc3031b0e)))) (q (q (q (w 0xb7c7954f918bb6 0x3e867a282869f2f 0x392a744c5a91d11 0x5545094fa380fe) (w 0x1b1433e4fa5829e 0x3f4602c84609f9f 0x3f5e0a4860714e9 0xa1a6f5cdeb1949)) (q (w 0x3fb616f8fdb84ce 0x1e7a7f8c13d02fd 0x1b2c3714f9f9f3e 0x2e343c282df1fe7) (w 0x3cfc1068c009ff3 0x284a7fdc93d12be 0x186c46b4ffd80da 0x17741c4895e9fff))) (q (q (w 0x141c7dc8bcca003 0x400e10a89169f73 0xbfa802c0471425 0x20ec57687f7174a) (w 0x17747fd5007906e 0x12e420b4ffb92be 0xa241608b8ca013 0x92c040900b850a)) (q (w 0x403e0a18b90a01b 0x1f22808c06d10e5 0x1d0c538848914ba 0x1dc0368870a027) (w 0x405e7788660a02b 0x9da80cc41b0901 0xc8c1608d4500aa 0x16a40408f0f050a))))) (q (q (q (q (w 0x399e73387470e16 0x356c24584d52031 0x11742ff900e9e1f 0x108c5378a711b8e) (w 0x403e28387431fba 0x2f347d480150209 0x2f144408bb508c2 0x52c45288ad150a)) (q (w 0x37dc34186550286 0x1ca428386450846 0x92c805410587f2 0x3ea612d82849bef) (w 0x390a6fdc7291bf5 0x1ae45e94adf95be 0x2f4e2118e4308ba 0xcca42cc04110b1))) (q (q (w 0x3d2c447500b906e 0x19840178ef09e97 0x1c2c1918ef18cc6 0x97c44650198e0e) (w 0x357c52b488d8856 0x2dd45ca8bd504b6 0x404a80dca4f05de 0x246a809ca851162)) (q (w 0x16403f8c03042a 0x29ac4fe872516aa 0x28046328dc6a03b 0x3ea2500c9bd138a) (w 0x1a0c7528fa98476 0x2d1c2914ea58a0e 0x2f347918d96968f 0x222c3e48aed10c2)))) (q (q (q (w 0x29bc5db8017110e 0x4163a18507020a 0x396c32f824d2011 0x2acc55b87610e0e) (w 0x148a5dbc64d0efe 0x26da63cc72918f2 0x177470889490706 0x14c0f850098a42)) (q (w 0x2f345648fdc83e3 0x2f8c46b4ac98a0e 0x408636388d6a03f 0x1d0c7ee842518c9) (w 0x35466a88c9698cb 0x2e9445a88fd1881 0x184435d85491116 0x2eec4f246118852))) (q (q (w 0x40961358a12a047 0x409e12590190ec1 0x1e9c4fc81b114d1 0xdf44fc50298f6a) (w 0x1ebc4428a68a057 0x40ac074902914ce 0x3a44f0902914ce 0x3c5a816cbbb2053)) (q (w 0x1ebc78b502f8f4e 0x40c41be89cea063 0x40a4816902f13c6 0x1e063c08d54a053) (w 0x19145e9869d168d 0x218443c88b107f2 0x2d1e2838bcd10fe 0x396c03b806d07e1)))))) (q (q (q (q (q (w 0x3556125862d1bee 0x17f4816ce2314a9 0x389e0b98e26a063 0x40ce35484090ccd) (w 0x13d46e48fad144d 0x225c291864107e6 0x221c54280e315da 0x5243038a7518aa)) (q (w 0x8841158977122e 0x7e42b787430a0e 0xb9c53b4fad9f5e 0x300c2fe80591f3e) (w 0x4f41bd8f3f18aa 0x3ebc0fc8fad127a 0x1e9c2ed89f914d2 0x141c3bf87250f6a))) (q (q (w 0x3eb62b780e90e86 0x2a147dc903114e9 0x3ebe2838bcd10f2 0x403a7ffc6231ffd) (w 0x2b6c52a81050c6a 0x5240a189771ffe 0x21fc54288611f5e 0xfe45e68ac910f2)) (q (w 0xc941f087430a0e 0x1e7a564c56f01d2 0x2cbc3648287058e 0x1f2256dc375171a) (w 0xffc3ec8489013e 0x148c32081a90996 0x2bb444b81df03c6 0x221c542839d101a)))) (q (q (q (w 0x3ffc53a8977111e 0x3b407f8adb0bfa 0xc941f087430a0e 0x1ca4800890b0ade) (w 0x27e1098a270102 0x27c62a85fd15b5 0x1ca4800856f0e86 0x257c5138081149a)) (q (w 0x3b61e18b2e813f 0x25dc07fcfff1fb1 0x2b241c4809f0292 0x242c0ba8d55149a) (w 0x29a43ba9001070e 0x40a47d68a670f5e 0xfcc5fb44cb81d2 0x92c1c48dcf12be))) (q (q (w 0x1ca41c48ffa8fb3 0x4f41a787d9149a 0x15bc28384cb127a 0x3a48148fad14ce) (w 0x1f662e185f88997 0x3eb453384cb2055 0x3a92265d02901d2 0x108c5278cbd1fa2)) (q (w 0x28a46e3888b10c2 0x1e044434ac98a0e 0x150c28e85ac8f03 0x16b45a74fad8ece) (w 0x40c61be8bd6a057 0x4160a1814b0209 0x28a45648a4f197a 0x14740ba8c27204e))))) (q (q (q (q (w 0x15bc814832507c2 0x1e9c5ca8a570c0a 0xb9c80d4ac98996 0x36b431e817d00b2) (w 0x3eec2b78a4f0e52 0x1fe43d787a713f6 0x3cc444588b5111e 0x11cc5aa501b8c0a)) (q (w 0x4f480d824b0cc6 0x1c1c564893f0b5a 0x1e9c4fd87610ece 0x1d0c2a1851d0f5e) (w 0x29aa239c4cb2052 0x406e3da8ac996a2 0x29442ee8725168d 0x3c6c6ec8a6b1456))) (q (q (w 0x409c2b787610e8a 0x406c3a1851d184e 0x29446af8bd49bb3 0x2dd4173825b203a) (w 0x300c43c80591162 0x258c07a820f189a 0x176c09e82ef06f6 0x29ac4fe89410e4a)) (q (w 0x3eb43b087451e36 0x141c239901b1bb2 0x15bc26590290e86 0x357e3d7903088e7) (w 0x1ca41c48aff168d 0x2d4478d8a2b14a2 0x309c813856f0ec2 0x11cc6af87430a3a)))) (q (q (q (w 0x301257fd0290996 0x1ca41c489630bba 0x2d1c72c8a50968f 0x141c8188217069e) (w 0x250409e87070ade 0x357c57f876116a2 0x11ce81484cb08e6 0x271450080591d49)) (q (w 0x2f644e189bd0a0e 0x28067f086e48997 0x316c1bf86c917a9 0x2d1e5a889cc95ff) (w 0x11cc4e489cb0f4e 0x1e046e34c0581d2 0x27323c0c6451f72 0x27245a88dd98f5e))) (q (q (w 0x412752c47301d2 0x16b42658bd902ea 0x26e42a1851d137a 0x15b430289c3138a) (w 0x2eec4da8b950ece 0x3a44e48b51139a 0xe0c7f1410588e6 0x29e463c90091b5a)) (q (w 0x223c44387f915da 0x16a4492813d1e62 0x1ca43228605020a 0x26d43a185071386) (w 0x1c145ca89c51776 0x27343b3856d0ec2 0x301475289b716a2 0x41623980e91392))))))) (q (q (q (q (q (q (w 0x132e373846f0cbd 0x1c1c0828bb70d4e 0x26dc17787610ece 0x2724602851d1d4a) (w 0x3452082c0e908e6 0x371c341888715da 0xfe42b8872d0a0e 0xc4432a44738c8a)) (q (w 0x2bb453c881d0a52 0x2cbc7d043118e5a 0x1fb41848a9109ba 0x2d0a341c26d1c36) (w 0x135422449b9847e 0x110a548c47d0902 0x10443334bb78d9a 0x220417f4bd9849a))) (q (q (w 0x20a44188a850fee 0x3cea602ca8105ff 0x4f460243c5878a 0x34563838662980b) (w 0x53e0aa814f10e5 0x96c136887b14a9 0xcd426688589d4b 0xbdc283854f14ea)) (q (w 0x2b7c53744cd8692 0x2b7e63083ec90b3 0x1094632803717f9 0x3c8c5438a74806f) (w 0x8cc3e08d971e72 0x2a1e2ec80ef0206 0xccc79183991ec5 0x21fc11e883d10c2)))) (q (q (q (w 0x2a1c2948b431106 0xdc39685d90ba2 0x141c1a482f707f2 0x2eb459f8e24806f) (w 0x29ba59fc2f70692 0x2b6628383f915b2 0x65a5a1c2c104ed 0x222c07188611856)) (q (w 0x108c2838dc7154a 0x5840b388709857 0x181c1ce8ca898c3 0x2a14430900e98cb) (w 0x3192654c87910fe 0x93413f4c658692 0xcd47d48bde9e47 0x2844396900705fe))) (q (q (w 0x3cee17b834b01f6 0x284a7b1c83d1e85 0x1cb47474fa18616 0x3ea63da89f89d1f) (w 0x2bba7d6c0e914ce 0x257c48b8bad09ea 0x2bbe0fc82270456 0x316c0a4836f12bd)) (q (w 0x31b41dd89e10882 0x25dc3038aef07be 0x176c3d38a690a5a 0x24f439685070a86) (w 0x31521b7c2ef01d2 0x257c2f281010256 0xf041138e3f055e 0x31b649e872d18da))))) (q (q (q (q (w 0x257c19c82271c9d 0x31544478101107a 0x110417b814914ea 0x25dc3038c6d13c2) (w 0x176c3d38a690a5a 0x2045ba828904b6 0x150c177836f144e 0x414074893d0e5a)) (q (w 0xdbe7d680e914ce 0xbbc7b98a8113c1 0x2e6c2db846298db 0x23404485b902fa) (w 0x71403184f5193a 0x88c4af8917038e 0x1fe463681f9043a 0x218444188050fa6))) (q (q (w 0x149c576889910fe 0x1cb42ed850701f6 0x19022dbc0e9020a 0x81453f8c0308aa) (w 0x16dc4bb81370c0e 0x21e45768a851132 0x3a428385db0a4e 0x16de08280fb0e5a)) (q (w 0x2e6e2fe8f8b13c1 0x190415785fd1f99 0x393e02c80bf0512 0x3ffc7b9c4fd0dcd) (w 0x4ac2f281f7056a 0x32bc05a8e4f02fa 0x2db40e28b310346 0x33344af891713c2)))) (q (q (q (w 0x31b40fc821d0446 0x1f4c3fc830f077a 0x29a461a8883100a 0x149c57688990f4e) (w 0x299c2ed850701f6 0x34a205ac2ef0e5a 0x300c320841d00b2 0x4dc303820514fe)) (q (w 0x2a1444c80b512ee 0x176c293887915da 0x14742db8a270b5e 0x299c39685070a86) (w 0x3ec0ba8fad01d2 0x2d62b7810506de 0x3002101c20302fd 0x1d0c4ee436f827a))) (q (q (w 0x2e9c47445b78e7e 0x1cb46024b6d9556 0x1d141ca4c0581f6 0x1ed405a83958ec2) (w 0x34a63d7901a98db 0x31b405a8e4f93f6 0x3eb63038f3298db 0x35f27dcc7670169)) (q (w 0x3c6c3b04d7d8d3a 0x401e5a889409fc3 0x1f4c540500f8f4e 0x391280ec8832037) (w 0xbdc07d872d0a0e 0x407478b4e458696 0x8ec18d501d8f4e 0x40d66138a20a053)))))) (q (q (q (q (q (w 0x1b940c784e91855 0x25ec16782870292 0x316c5e483df058e 0xa220c7c2ef044e) (w 0xc6c48d823b00fa 0x220c65487d309ea 0x63c4b18101175a 0x2d4478b8a5905ee)) (q (w 0xbbc082872d0a0e 0x150c22585ad0bb6 0x2d463687670a3a 0x30ae81a8934831f) (w 0x28ac654cc271281 0x1e9c5ca818f16a2 0x30120c7ca0b016a 0x40742934c058696))) (q (q (w 0x141c0c780fb0bb6 0x63e05a81050e5a 0xb1c1678a01050d 0x21841138c5b07be) (w 0x29bc463888b12c2 0xbbc5ca8a570846 0x24fc6138a290c0a 0x2d463681050a0e)) (q (w 0x112c71d4a01831e 0x24643de8978a03b 0x177410a820512c2 0x4f41a58c551532) (w 0x278a81ac0fb0e5a 0x280430290351776 0x2d463681050e76 0x89c7da4a01831e)))) (q (q (q (w 0x63c5008ac898db 0x10a479040b5816a 0x15b47dc418f8856 0x3e8470d40b5816a) (w 0xefc5094a018222 0x86477d8111020e 0x84294411182ae 0x2cec5768319094a)) (q (w 0x8cc18b40218e5a 0x1fac4338399111a 0x2cec460881d0912 0x2d43bf872d0a0e) (w 0x1914082834905ee 0x23a45d38a74877f 0xefc80544a58c0e 0xefe082834905ee))) (q (q (w 0xd2417b872d1d21 0x5242524ba7820a 0x26e620089b8894b 0x29d27d0c2330f92) (w 0x8fc78648ed91da 0x3af45428eda9f6b 0x5fc4f08e3f0fe2 0xd5410b8f1d1532)) (q (w 0x10ac5fe4ebd81f6 0x3ee68168edb84be 0x28442838d970466 0x21544f082f70eea) (w 0xe641cd8f0ca017 0xccc24b84cd14ba 0x20f43e98a851162 0x402c291888310f2))))) (q (q (q (q (w 0x150c2208a110e5a 0x21544f0834905ee 0x3bc0748507016a 0x3eba266c1050206) (w 0x1dd45088105006e 0x29a442a844113c2 0x181c4bb80b50c0a 0xde2a185fd01d2)) (q (w 0xffc79c8fb90f81 0x3bc0818037099a 0xbdc3ba86031422 0x29a442a89e10692) (w 0x181c4bb80b50c0a 0x3a428381050bfa 0xbdc2838e8e806f 0x25dc42a89e10692))) (q (q (w 0x29a405a85fd0c0e 0x133607481050c0a 0x1dcc0d580d5104d 0xefc76d83990f82) (w 0x1dfc39685070c8a 0x4141a482f7016a 0x20643f587fb205a 0x13341ff84011e72)) (q (w 0x28442838b3f006e 0x11043ba85ff0c06 0x29a442a89e10a86 0x181c4bb80b50c0a) (w 0xde08280e90bfa 0x35649e8f8f13f1 0x295455d8d790d7d 0x20f44588a691c46)))) (q (q (q (w 0xffc291888310f2 0x1cb44658d970912 0x3e841a482f71422 0xdc2a3814b0286) (w 0x21544f0844101aa 0x17fc4bb8a690eea 0x17f430386050c06 0x2d408285070a86)) (q (w 0x239a01bc0e91422 0x37a470d8f5900ee 0x2d246fd823b0d3a 0x29d475286f31c7e) (w 0x14a443c8a851162 0x6ae074850707f2 0x29a21dfc38312bd 0x100607483ff8f5e))) (q (q (w 0x295435c818f1575 0x28440a083c11b36 0x2d342da87fc899b 0x22d44608141099a) (w 0x150c53a88871116 0x1d4405a872d0a0e 0x2954082810301de 0x38fc266c0e90782)) (q (w 0x55c47380770782 0x10042a1851d1df6 0x11722a3c0e901c6 0x13d454384650072) (w 0x16d628383f9179a 0x257c10c84cd0801 0x62c07481050202 0x8cc6cb46f38a8e)))))))) (q (q (q (q (q (q (q (w 0x1bcc1e08e3e8ee7 0x1bce2a384010316 0x16d451380810999 0x221c4458aed10c2) (w 0x89448b8a1114ea 0x4044af85470432 0x8960748401020a 0x38fa266cc7f1c35)) (q (w 0x1004379822505f6 0x289c0408846844b 0x1cb462a85cf0356 0x1dc1e041ab81d2) (w 0x16ac78c42fb91ce 0x3bec500810711a6 0x14740d58e3f05f6 0x193418780e90a86))) (q (q (w 0x5060a085e48a8f 0x9b4266818b0781 0x4142a381ab1c7e 0x6ae11280b50802) (w 0x152c136841d1d65 0x21e462a8a851c7e 0x6ac4af8bad0bba 0x1cb40748507044a)) (q (w 0x29520d5c401020a 0x40c3e38edb1dda 0xbdc508850701de 0x1f4c24b881f062e) (w 0x223c1cb83990736 0xbdc1a48a7511da 0x10040d589e10882 0x41439680e90a86)))) (q (q (q (w 0x2eb41df4103816a 0x2ccc53a888715da 0x107409741ab8a0e 0x38fc220854b07ba) (w 0x177443c8c55150a 0x31b44af8101175a 0x150c08189f90356 0x2d4082872d0a0e)) (q (w 0x40e01b80e9127a 0x1b04112cf1f1ffd 0x2ea21eec7751c46 0xf2c60444cd8732) (w 0x3bea2a3c74d0d9e 0x38c09585430a3a 0x27841c585e48b57 0x16ac10c89770292))) (q (q (w 0x2d4082810112be 0x16ae200812b01d2 0x16d628383f91d1d 0x295456c835d144d) (w 0x27842f286af0eda 0x385c293435d81d2 0x2e9c4438a711b2e 0x16d451383dd14aa)) (q (w 0x50c4dc89770f92 0xbdc0a483490296 0x414396850706ba 0x4ac0748a11016a) (w 0x257a200c5ab0802 0x38c0808efb044e 0x237452a45ab8a3a 0x96c1368b330d72))))) (q (q (q (q (w 0xbbc5ba835d0dca 0x289c320808109d2 0x2bb457788b11132 0x7e45d685dd10f2) (w 0x2784716899f12be 0x3a42d5872d0a0e 0xee47e9435d8a86 0x16ae110838106e2)) (q (w 0x27e41ae814912ee 0xdc081812b0802 0x3a449e80b5020a 0x1c24368901e806f) (w 0x2e841e5879d0f3e 0x40e3ba87870d66 0x9343638fe51cb5 0x38745d0435d9f4a))) (q (q (w 0x17dc2f788d706ba 0x2cfc4af82190206 0x25dc534885513c2 0x141c2fe86070c0a) (w 0x293449e80b5020a 0x396a1aec0e9006e 0x3f2c57582470e2a 0x1dc791440182ae)) (q (w 0x366c13288e7058a 0xb161c58ba10bca 0x17bc368cb4d0ff9 0x29d409585e48de7) (w 0x33042748e3f16ce 0x2bb454288990c82 0x257c5d685dd10f2 0x10044bb8209058a)))) (q (q (q (w 0x141c4f087af14d2 0x293449e80b5020a 0xb161ae80e9006e 0xddc5d08b2f1cc5) (w 0x3ffa200c6a706bb 0x1dd408187870d66 0x17bc20088d68207 0x29a408186b38bee)) (q (w 0x12944af89770f5e 0x1d0c17b8349167e 0x2d40828507058a 0xb160748037149a) (w 0x13a43f5c2ef1e51 0x2bb430388990c82 0x8845d685dd12ee 0x38b4661895f03f2))) (q (q (w 0x5240d548278a0e 0x181c312484792ee 0x17742d589770c4b 0x11041c1895f0202) (w 0xb144fc882713c2 0x150c49e8037149a 0x3a405a81050e5a 0xb163578a32806f)) (q (w 0x85c54c8eed1c7d 0x23063568aa2904f 0x29a442a8fff0bee 0x3a44f080b50f5e) (w 0x131422a84f691a7 0x4c37b85490c82 0x174c71281c70bfa 0x2a1444c8855030a)))))) (q (q (q (q (q (w 0x29a43fc87d3100a 0x1ebc441887915da 0x234c4af8bad0bba 0xd5407d80b50a0e) (w 0x3a44f08217020a 0xb145a644c5806e 0x3fec5998e3f104e 0x25dc09b86071f5a)) (q (w 0x2d43968507098a 0xdc1aa80fb02ea 0xb1607489e1020a 0x17f4302885514d1) (w 0x293408183fe898b 0x3af2081ca4d0d66 0x199a27bc1370c0e 0x1a9c569823b0972))) (q (q (w 0x1f4c42a83131ffe 0x2eb43d7888314d2 0x13dc4bb810312be 0x141c4f082c5149a) (w 0xd5407d80b501d2 0x223a081c105006e 0x2cec54042c5a036 0x4f42a4ce110fe6)) (q (w 0x41401b80fb0206 0x181c26289768207 0x1b2c3628448898b 0x1b943538cab1d46) (w 0x13d451382ef0dce 0x2bb444c864109d2 0x245c4af8bad0bba 0x14745988223043a)))) (q (q (q (w 0x330c0fc85070a86 0x2b8c71f4827898a 0x17746d68c5514d2 0x25dc09b838312be) (w 0x3ec39684c5104e 0x14740ba85430b5e 0x17741078c00904f 0x25dc6f88a6891a7)) (q (w 0x23762fe86070c0a 0x4f41a588d3077d 0x40c4fc882713c2 0x3a4283803701f6) (w 0xde05a81050e5a 0x21ca3b7c76f1721 0x30c47448f4702aa 0x55610c85a90102))) (q (q (w 0x249a4cfcbbb13b9 0x2eec500c9d5184e 0x24dc6138a22950f 0x2b8e3f8817e95b3) (w 0x1da45768a7918f1 0x141c6e38473110e 0x11ce32283f90e7e 0x29e4188876918f1)) (q (w 0x4dc101431195da 0x1ebc78b80368407 0x186c31189869693 0x2e9e0808962930f) (w 0x390c2fe86b91709 0xc4444388b3176a 0x1d0c283864507f2 0x29625d4c4230e8a))))) (q (q (q (q (w 0x1ebc7f04bb5972a 0x3f440cb4bcd806e 0x11cc188812b10ba 0x108c283864507f2) (w 0x17bc2fb8cd49863 0x294463ccd9f0802 0x8640718c311be3 0x12944bd8b3f12c6)) (q (w 0x1d8438282f70692 0x2f344a08c271456 0xdc3d78b490e86 0x8662838105016a) (w 0x2174459869d17a5 0x19141fc83111bf6 0x1c1410c8df10a0e 0x258c6138a2b0ec2))) (q (q (w 0x1ebc59f87431282 0x4145a480b5006e 0xdc5a88bcd0a0e 0x1dd46b38ba0816b) (w 0x4f407d85488433 0x4145a480b50a93 0x19141fc8310816b 0x2d266eb894a8623)) (q (w 0x1dfc21188c71776 0x41478b8b95133e 0xe0c4ac4a87950e 0x1dbc2914bcd93e2) (w 0x8cc3368d97103a 0xea412f8c410c22 0xbdc3a1872d187a 0x22d44438aed0c0a)))) (q (q (q (w 0x2e645d288fd1116 0x19b607784230a0e 0x20fa3b7c38312d5 0x2adc20085f78bee) (w 0x173c55b483f8b56 0x1dbc0a4866d18aa 0x1814505872d107e 0x2e644438311179a)) (q (w 0x108c08288c70e86 0xc6a41fc507150e 0x396c4a1823b0cda 0x1c1c41f894d0b56) (w 0x1f4c1888bcd0ec2 0x231c5cc888f110e 0x1d0c505872d0a0e 0x108c0828a8705ee))) (q (q (w 0x20fe10386408cdb 0x2bb45d68c7912c5 0x16ac4bd8aab110e 0x1d84382874513fa) (w 0x31b44f84aab8a0e 0x16ac4bd4bd394a2 0x11cc5d4814913fa 0x1774080862488e7)) (q (w 0x2f4c2d5895912e6 0x19b4555847313e2 0x1d0c082872d0846 0xe0c4ad4473950e) (w 0x221c5768bad0cdb 0x1e844ba86070a9a 0x141c23989f30b56 0x1d0c1928b95020a))))))) (q (q (q (q (q (q (w 0x14742258e3b150e 0x2eb46d044738a86 0x181c2a6888715da 0x27ac2d5896d0292) (w 0x1d0c3bf8507184e 0x1c1c8148e5a9557 0x3f8c5d688830fa6 0xc3c2838383123a)) (q (w 0xa025e9c2f70e5a 0x19cc12d8329175e 0xbdc39682ef0f16 0x21e43e988b1119e) (w 0x17745d68c551106 0xc3c283891d1fc6 0x41417b87430e5a 0x30ac1c186450c0a))) (q (q (w 0x2d443b0894117a6 0x11cc56c8aab1252 0xca65438b95020a 0x96c02c823b0509) (w 0x1f4c19a818117be 0x1534447883d0ff2 0x4f417b80fb0a0e 0x2d444b144738696)) (q (w 0x2a1e5a889fc923b 0x11cc302891d0706 0x141c09e834b11a6 0x11ce39f80fb0e5a) (w 0x32ac1658f971a35 0xbbc37286e70d4e 0x226432084e916ce 0x17745d6820f15da)))) (q (q (q (w 0x2b66302830f0a0e 0x2b641c18bbb1295 0x2b645dd89ce95b3 0x11cc78b8ad988e6) (w 0xd2c469866c975f 0x3ec3968507027a 0x2ebc4ee8b9513e6 0x1532336cbbb172a)) (q (w 0xb163a18507058a 0xca6194866d0209 0x19b64d08c271245 0x3b6a5d7cbc10a99) (w 0xca43364bc18296 0x108c46381468cdb 0x37f20a3c3290cda 0x149a0a3c1470652))) (q (q (w 0x51c4cd466d9682 0x16a44d041478652 0x2f4e1948a8e9683 0x13846674147828e) (w 0x37ba615c7750f36 0xca44cd81470652 0x3c7431e8dac828f 0x3ec3968605027a)) (q (w 0xca44cc4c318696 0x29d20a3c1471862 0xf8c5c84c3d9e96 0x1d843a581469723) (w 0x2a620a3c3291bde 0x1cec09b861303f6 0x184c1d488ec9a37 0x266c0a38bd29acf))))) (q (q (q (q (w 0xcb43c941478652 0x22cc47d854d0ce6 0x1cb473b4329910e 0x23ec1be89c691f7) (w 0x1a4c28386050652 0x298c39786910d1e 0x277c3a38a530e8a 0x51c4fa87610e96)) (q (w 0xca620d847a828f 0x14a247dc6af14ed 0x2bb45ef8bd38c9e 0x29d444788870fa6) (w 0x3ec3968507027a 0x256c0ff880897bf 0x25d43d083830752 0x16a451189a90b56))) (q (q (w 0x277449b86050ece 0x1d2c3a3872f1e36 0x2d065a089229013 0xa04795838104b1) (w 0x141c5d68d4c9baf 0x37c611e8fb49a9b 0x3f8c655831b0572 0x5240a1891f1792)) (q (w 0x2e642a687710856 0x21e43e98a85119e 0x18141778d4d1106 0xc3c55582f71282) (w 0xf843a2872f0a0e 0x2d0450086450e52 0x51c40486870ece 0x24923b8c7610e96)))) (q (q (q (w 0x40c45864a01a062 0x1a1c3b387711402 0x1d840a387591012 0x202661389808ee3) (w 0x1c1c28e89371492 0x16a44c04a018e8e 0x132a555c923134e 0x24d4265c6a705de)) (q (w 0x1c1c2a1851d0b5a 0x231c4e14b0d8ece 0x29445e684232062 0x1d9c2d487451442) (w 0x2aac58685a91302 0x1c1c28e8a010ece 0x27123b8c7710ec2 0x3c6c61888c786fa))) (q (q (w 0x1d843a5874713ba 0x30c44cb4a018ee2 0x1d144d9899906fa 0x11cc4f24aab8e96) (w 0x2b663a5874515b2 0x3fdc62a90090a51 0x223c3fc87290a0e 0x181453a888715da)) (q (w 0x40c44e689b5027a 0x1d143978aab15b2 0x1d843b88a010e96 0x1d9c26589809403) (w 0x30144cc89db14eb 0xf8439787070a3a 0x1d843b88a010e96 0x29d481889c28ee3)))))) (q (q (q (q (q (w 0x1dc4383851d1bde 0x27aa3b8c7611402 0x28064948687184e 0x24a4500880913e1) (w 0x27cc38381470a3a 0x20263b087710e8e 0x27cc5eb8473136d 0x1d843a589cf0e8e)) (q (w 0x11ce3b8899b1012 0x289434389811495 0x1d9c3838a530b52 0x271a3b8c761172a) (w 0x1a4434990311c8a 0x1cfc28e87711272 0x294c3b0874b13be 0x51e0a38473172a))) (q (q (w 0x359a239c6c30dc9 0xe0475a46918292 0x1924353865f0cc2 0x1dc62ee895e8d27) (w 0x1a42404caef044e 0xdc4d7469185ee 0x198a4e3c14701d2 0x211a35ac65f0d6a)) (q (w 0x51c49e89af0b56 0xa1a423c6050f12 0x26bc177808104da 0x295449e884713c2) (w 0x2782423c147144e 0x23ec36f4a019986 0x23ee47a86c11dda 0x29544238a4b94d2)))) (q (q (q (w 0x5245004847828e 0x26bc2d581ab12ee 0x1e2428386051012 0x211c5258147127a) (w 0x198a0d5c14714aa 0x2722331c41104a6 0x6ae0a381ab06fa 0x1a42423c4e916cd)) (q (w 0x3aaa348c735069a 0x6aa500c98f0616 0x23ec4a04a4b8f56 0x96253ac9371496) (w 0xa0479586df0d4e 0xdc46558bdd0d8a 0xa1a555c2ef0702 0x23ec4d94ad98b7a))) (q (q (w 0xbdc0a488ec95df 0x19f25b3c34d161b 0x28ac3a68bcd8d9e 0xa1c12c80810c92) (w 0x16f45ee8f2b0502 0x2bbc1c083711956 0x211c2f24c05861e 0x4ac3d088478c82)) (q (w 0x181c5768d191132 0x25d408085dd175a 0x3f542d5895b03f2 0x301452c89a918da) (w 0x6ac2838a751496 0x2bbe57789a894eb 0x26f4602c081050d 0xdc41be85bd17ba))))) (q (q (q (q (w 0x3fd457788c70702 0x231e3bf8a751496 0x37544d3837d0d25 0x24d473484428d27) (w 0x1b7c79786a709aa 0xbbc65586c50dca 0x150c1b8838117ba 0x62c19e89dc9497)) (q (w 0x296456c83df0d22 0x1b7c36482cb059e 0x16ac65586a712ea 0x24dc52489c505de) (w 0x1a4c1b8837d1496 0x271c463844b0d16 0x1eac53141ab8356 0x51c52d8a5311f6))) (q (q (w 0x177431241ab8356 0x25dc56c826513c2 0x1cfc4d785ab0102 0x289c49e83710356) (w 0xe0c4af81011956 0x51c1be89c90e5a 0x2b6416586de8c4b 0x20465586a70d23)) (q (w 0x251c6d089590b7a 0x231e1c183710efe 0x2c9a4e3c7ab0c49 0x250449a8cab0b7a) (w 0x26ca525c3711246 0x276a53ac9a7164e 0x8ec36f8af90d4e 0x2b6414482cb04ca)))) (q (q (q (w 0x71c0468c74964f 0x244c512896d1863 0x2c9c03e808104ae 0x1f4c4028a8514e2) (w 0x17745d6888310f2 0x40407486850a0e 0x316453a85ab0572 0xdc465580e90d0a)) (q (w 0x271c52588c70706 0x189407486851416 0x16f434848c78356 0x265c55980811956) (w 0x1dfc46389bd124a 0x3a4342837d06e2 0x2022312c1ab0c4a 0x141c11089770c0e))) (q (q (w 0x29341678b5a8d23 0xdc2de868707be 0x32ac4e48691135e 0x18940d5837106fa) (w 0x1a460a3893d14b6 0x1894348868901d1 0x16479d41ab8356 0xd2c3028bdf187a)) (q (w 0x296c01b80fb027a 0x209c4f046258e76 0x2374469895e8d23 0x7e43028f1c9013) (w 0x27845008d8c918f 0x16f43128ad91e56 0x23ec53489af17ba 0xe041b8837d1392))))))))) (q (q (q (q (q (q (q (q (w 0x51c52a8a270356 0x1bac770833491bb 0xd2c34846eb8dde 0xb1609e82c49227) (w 0x141c39680fb1012 0x25b61a58809827a 0xf7c41388c713c1 0xe0468d89770772)) (q (w 0xe0c4af81ab179e 0x51c2de837d1392 0x4ac54c482786e2 0x231e6618b4b03f2) (w 0x2e6a162c2c513c2 0x1dd453b82c51012 0x32ac1c0882714d2 0x27240d58383179e))) (q (q (w 0x26bc489814706fa 0x27240d588dd0e7e 0x26a2162c14706fa 0x23ec4e648098d0a) (w 0x23ec4ee4827938a 0x99469e48dd93ca 0x231a4e3c9db1227 0x20ac18948c7931e)) (q (w 0x209e34288269403 0x2a4c3fb888100c9 0x20a44188a89150a 0x1cd428382f71502) (w 0x209c46e80658e3e 0x2bbc2de891307c2 0x209e074864d0d0a 0xf8403288d31291)))) (q (q (q (w 0x141c1928353027a 0xdf41c18bcf0e3e 0x28963648d9a91bb 0x234a525c9b31332) (w 0x27941ac8b4b0256 0x1b2416789cd12c6 0x2f3c38f86a70dbe 0x282c53182fe94eb)) (q (w 0x231c2fe8f810626 0x4ac38f873506b2 0x271a17fc98f1696 0x237452585bd14ea) (w 0xe042838cab104e 0xdf41c18bcf06e2 0xb160d582c50f56 0x1a440d581470c49))) (q (q (w 0x6ac0a389c9135e 0x1b7c3628caa8c4b 0x271455982ef0d23 0x1a9c34848278efe) (w 0xbbc4ed89dd0d23 0xdf43d58624918f 0x23764b689e08c4b 0x23724b6c7511b75)) (q (w 0x29a41be89c91f32 0x237631281ab028e 0x3ec19283e100c9 0xbfc132869480cb) (w 0x32ac2de8065118e 0x209c07d838106e2 0x1a2c34986890356 0x3a4162844b0c4a))))) (q (q (q (q (w 0x27e20d5c37d11ba 0xb160d581470f56 0x1f4c5af864f0625 0x23ca17fc88f110e) (w 0x105c25884b91466 0x192472d865f049a 0x1a244f889f30d4e 0x105e4cd844b0d16)) (q (w 0x273a312c73516cd 0x21044b586250782 0x3bb42fe8f1f072e 0x1dd44db8e230d82) (w 0x24a404082c513fa 0x3a420b89eb1336 0x6ac28e814713f2 0xd761ae85f68c4b))) (q (q (w 0x502349c34d1cf1 0x1f4c34989cf11aa 0x253408085271106 0x1a9c2e78bd906ba) (w 0x27cc34289f11d72 0x141c49480810c4a 0x266c4db871f0efe 0x105c16289fd13d6)) (q (w 0x14740a389f901d2 0x1abc3b641418356 0x2f7c4e78d9b0c4b 0x27cc71186c10bfa) (w 0x266c4db87350d0a 0x3a416289fd0eea 0x5040d5814713f2 0x25ac4208f848edb)))) (q (q (q (w 0x220c81987f91d9e 0x149c11d8065129a 0x1a9c2e78dff06ba 0x3ec3b689f11d72) (w 0x1dfc283814106b2 0x27ac4cd89b70e3e 0x105c16289fd0eea 0x14740a389f901d2)) (q (w 0x2f745e640658356 0x11ca0a0c74d0532 0x1ab4373435d89f2 0x2cbc1ae8ce709fa) (w 0x190220bc7770ef2 0x1b9427485dd03fe 0x225c5c6830105be 0x25ac4e78dd3150a))) (q (q (w 0x1b042fe88411b36 0xb144fe83871c46 0x27ac4f98417089a 0x3a434586851336) (w 0x1940a381ab13f2 0x33cc2388fe8858b 0xb7c4f586df0dce 0x27cc5c683750d12)) (q (w 0x92c6e786610c92 0xb144f886a71336 0x51c0d589f901d2 0xaac36f406580ca) (w 0x110458641478d5e 0x25dc0a38d9b13c2 0x3bb41ee85fd072e 0x150c3ba8e230d82)))))) (q (q (q (q (q (w 0xb161728c4a8357 0x1b7a172c6c31c41 0xe2c37942c18582 0x3ec7f189410432) (w 0x141c2a187851bfe 0x2892180c7870e5a 0xb021c5cba10716 0x3ffc42a42c18596)) (q (w 0x11ce15486e6882f 0x1c1c7ad82af0cc1 0x1ebc03246f38d4e 0x15245a08db08edb) (w 0x265c0328bbb1332 0x1bce3798760904f 0x2f92413c827135d 0x231e274869d083a))) (q (q (w 0x1d1c5d08e3d1819 0x25942838b3f128e 0x2eec4cc806518ca 0x221c5cc89b291ab) (w 0x1a1c21183111752 0x26a2188c7430a0e 0x2eec4cc831111aa 0x1bcc4d34311932e)) (q (w 0xc464d788270622 0x80c3f986f71d21 0x32da379c72d1e66 0xd941c648278e7e) (w 0x237617b8e2491ab 0x25da479c6cf1289 0x25165d08c650a8e 0x17a2512c6171ded)))) (q (q (q (w 0x166c6174a338606 0x29d63a18ef89497 0x3d7a549c7211ce5 0x1d0c3f74ab38b36) (w 0x1a4e39086928fdf 0x324a577c7551a55 0x18846a343e787ce 0xa861508820961b)) (q (w 0x378233fc50d0cfd 0x1cfc72148218e56 0x2d062c08e54964f 0x3cf2202c3e30809) (w 0x15ec7ab4b678ea2 0x125e39584969733 0x36725cdc7431fb9 0x15d478e4ba98b1a))) (q (q (w 0x2e5e3968b96979b 0x17524fbc73f13ed 0x1d0c52e45d58e86 0x3e618180f894bb) (w 0x22320c7c3e5031d 0x1ce430843e58296 0x1bae3a086ea8c23 0x2a62446c73f1bcd)) (q (w 0xef42284a998aea 0x2f3e0798fea88a3 0x12922e0c3250b81 0x1d0c5d744a58ade) (w 0x23b63a188ec975f 0x329a4e3c291138d 0x7f46394bd98e52 0xf8e1f183e883fb))))) (q (q (q (q (w 0x2f3a1f4c687164d 0x1e242e04b278b02 0x12963a184a48b83 0x2bfa4e3c2dd138d) (w 0xfe462e4aff8706 0x1d843838980979f 0x188c30d893a9303 0x2f7e3778c548c47)) (q (w 0x2732617c76d151d 0x1945a88c3d8a92 0x25040aa897a9897 0x30f403241559456) (w 0x12940aa891c987b 0xbdc1a48c4b167e 0x141c78b8b51139a 0x1b920aac065185e))) (q (q (w 0x552625c4f90d96 0x2f4c18c41558eda 0x221c3e98aed0042 0x3c5a010c72d111e) (w 0xe2448e43198eda 0x19ac19a86ef11a6 0x2a245a88b9514b2 0x85c7088bfb0fe2)) (q (w 0x1d0c283813d069e 0xc3c53181050632 0x30bc032815516a2 0x1db45a88a2b1952) (w 0x2ed434380b482ab 0x1945a8831994c6 0x2942469cc2f02aa 0x112c28e8b511302)))) (q (q (q (w 0x27120aac8d302aa 0x1db40aa48d3972a 0x294418c806482ab 0x5565bd81548633) (w 0x13f43568e8d1d5d 0x25dc1e484171812 0x1dd426281ab0de6 0x27841aa85430ea2)) (q (w 0x5542ba80650a92 0x15d4032815507fe 0x24f42a1851d0b5e 0x6ae0aa89c902aa) (w 0x373a379c3c91dd9 0xc0420b823b0972 0x1a1c52686a715a6 0x1dd43a886f314aa))) (q (q (w 0x40c4e4835514d2 0x296c49e857500ca 0x15d403283110f5e 0x5540d58a27127a) (w 0x15d42a480648603 0x2f3c27b8a4c8a93 0x25dc10187f315da 0xc441aa85070602)) (q (w 0x6ac513857500ca 0x272449e854913c2 0x1dc28d41ab82aa 0xc2c18d8a130476) (w 0x2bac3e9815b05ea 0x29a444183c91f96 0x4444af87af175a 0x1cb428385430a3a))))))) (q (q (q (q (q (q (w 0xc440aa80651392 0x29a2088c1ab02ae 0x1940aa87af07ba 0x55c2da8a2682af) (w 0x4444f0834905ee 0x55e0aa89c900ca 0x365c336864f1d1d 0x1cb43e4802114e2)) (q (w 0xbdc5e086871372 0x1532010c5070692 0x1e7a17fc50705fe 0xc063638c3501da) (w 0xbfc2fe8ef31741 0x55452d80650206 0x1ebc53480210286 0x40c508815714aa))) (q (q (w 0x150c2208a5b0622 0x278459f895f0692 0x141c4e480650222 0x1acc569402182aa) (w 0xc443b68a6902af 0x2cfc4af8021149a 0x272408889e10a0e 0x29a2010c15500ca)) (q (w 0x211a088c1550eda 0x3154576812b1132 0xe2c4af85dd175a 0x141c04083c11c7e) (w 0x82430389c90e5a 0x2784010897700ca 0x44418881ab02aa 0x388c6c88eb28357)))) (q (q (q (w 0x1a1c52a868304da 0x40c2a181ab144e 0x4443ba8a5b00ca 0xbfe188815513c2) (w 0xe740a4834911d9 0x314c53743c185ee 0x6ac52a85cf144e 0xc442838cc115a6)) (q (w 0x29344f081110e5a 0x25dc30383c105fe 0x55403289c90042 0x6ae0aa89ae8043) (w 0x11fa17fcf2b07f5 0x353c33a431180de 0x13de7d58d9a8783 0x1948008bdf0949))) (q (q (w 0x27840a485430882 0x5540108111110a 0x16d622680fe8a93 0x2b6a2a3c5471719) (w 0x25dc49e8fff0102 0x22144f08149027a 0x289a327c9af1216 0x55401081110b6a)) (q (w 0x15262a489768b6b 0x4422dac1550b6a 0x16d42fe80211fb2 0x19b430389768cdb) (w 0x29322dac1550b6a 0x151c6aa8a550d0e 0x52409e8977127a 0x2932336c88513c2))))) (q (q (q (q (w 0x295438386871cb2 0x1dd42a38fff10a2 0x15242a3c90b070e 0x296c03281030b6a) (w 0x5540108111135e 0x1bbc7a48ad28a93 0x108c3438b6d149a 0x15242fe8e2314aa)) (q (w 0x16d4336854712ee 0x22144f089af0206 0x84032815514b6 0x5fa2a3c1110eea) (w 0x1f543f84549841a 0x44432780208b6b 0x27a359c155144e 0xd3c49e83891aaa))) (q (q (w 0x1acc52d888513c2 0x6ac2a381110042 0x3eba359c15500ca 0x24f46aa8a4d2002) (w 0x19b44f08441069e 0x6ac08186b3110a 0x8408887750a8e 0x55452d854300ca)) (q (w 0x1bfc5fe40218ade 0x40e09e87431bd6 0x2d442b78c0d00c9 0x3bb41638f888223) (w 0xb0c2e1879e82ab 0x1a9c22686df0bf2 0x2e3436483891b3e 0x4444d741ab8eea)))) (q (q (q (w 0x2d4461e89408223 0x1ebc0108bbb043e 0x87e6138b7b00ca 0xc62226cb511455) (w 0x2d44226851d1302 0x2dec3b6821f0222 0xe243d78f8c843f 0x87c0328b510042)) (q (w 0x104403883ea8a8f 0x10466e489bb1bee 0x356a2fcc7af0899 0x399c1248f0f19c2) (w 0x2048068b15033a 0x150c2fc85a91d5a 0x8407181110a3a 0x151e2a38065043e))) (q (q (w 0x2d4481387af0631 0x194088821f0a3a 0x87e5bd85470896 0x1e7a180cfff0601) (w 0x89636483cb044a 0xbdc25289771742 0x1941c589e10692 0x87c010810112be)) (q (w 0x2724513806507fe 0xe2479f4319843e 0x12941c4809e894b 0x194327888513c2) (w 0x87c5138a5b0822 0x8407181110632 0x27e10f806507fe 0x112c2a182fb0d05)))))) (q (q (q (q (q (w 0x1a1c52a80fb127a 0x1941ff8157149a 0xdc010810112be 0x87c04f8a5b0222) (w 0xbec4a289e085f7 0x55c526868714aa 0x84080895f07fe 0x296c088803700ca)) (q (w 0x3cfa17dc09f043e 0x3ebc5268d5502ae 0x221433690010882 0x27243b68a690eea) (w 0xdc010854305f6 0x27c10f8a5b0222 0x20244d340218ade 0x15cc3db8064806f))) (q (q (w 0x1c541a040218042 0x18945a640658e0e 0x1a1452c409f9dda 0x1a144e2411194a2) (w 0x9e450241579386 0x87e3538dc11f12 0x21ca17dc0810a35 0x1a14511431982ce)) (q (w 0x1a2452443ff8d16 0x3cba1ffc3ff1442 0xa5c3628ea91e8a 0x3400383f08823) (w 0xc240a044a58016 0x9b45a68eab0e2a 0x151e03683ea8a37 0x3bb436081471699)))) (q (q (q (w 0x80c09b8a9a8ae7 0x189601089a28bf3 0x143c0988a9b02fd 0x15462a8817e8263) (w 0x174c189823f05f1 0x17c442945d38e56 0x145459a464f8bd6 0xedc615466d821a)) (q (w 0x1ace3f188148d07 0x1502379c22918dd 0x1054607876d805a 0x1f8e3248b7e8fab) (w 0xa0479582b104b1 0x17ac2f888d69013 0x23b61618298908f 0xfec18485bd1e55))) (q (q (w 0x1d541da8cb9067e 0x17c4007490b84da 0xfb4475491d8bd6 0xabc14c48eb87e2) (w 0x26e60868a12928b 0x1534511c6ed062d 0x29c624f8b189493 0xfaa54dc5811945)) (q (w 0x1054209800b001a 0xd641aa89f88827 0x1742128a7a882b 0x2c56282854c95b7) (w 0x2b6a58cc4a108c1 0x144c5f04adb8276 0xcda59fc5f50eee 0x14342a64337827a))))) (q (q (q (q (w 0x2f062878f5c96db 0x3ff2318c1510c61 0x13640054bd380ee 0x38c3494bdf8962) (w 0x191e4c7864697c3 0x26bc0408ea91955 0x1d9c51389f9127a 0x15e42bd856d0f5e)) (q (w 0x211c7664bfb8aee 0xb541418c3504d2 0x1dd418a83d50476 0xd2417b8eed072e) (w 0x23ec4fc857313c2 0x20410f8a4d0e56 0x2a2459d8849135e 0xbdc1a48333106e))) (q (q (w 0x27e422089e10292 0x23ec1cb857312ee 0x289c2a18eed07ba 0x15ec49e8a6907bb) (w 0x2fec31f85770af2 0x284a2b9c56d0ece 0x30d402888471d02 0x5cc11d82d50506)) (q (w 0x21240cc831507aa 0x20dc54480e31676 0x74c1ce8aa11962 0xd2417b80810a86) (w 0x3ffc0f9419993c2 0x3e9414c86ad06d2 0x3d043e68aa31d9a 0xc044234bfb8eea)))) (q (q (q (w 0x8945fd83018be2 0x293420e8af297f7 0x1bb43958ba50aa6 0x52455081991076) (w 0x2045fd8977073a 0xa220ccc9e10692 0x2b4c7a087cd04b2 0x154e0408c35108e)) (q (w 0x1b5c579cfff0f3d 0xc045514bfb8d5a 0x2e8411883c317f6 0x154c17882df165e) (w 0x3b4408c88e68603 0x6625fdc081033e 0x6661e9830f0602 0x30ae2b68c0d935e))) (q (q (w 0x26bc180c30117f5 0xf4c3d78a691856 0xc3c319863f0ada 0x15dc513857b127a) (w 0x2fee2b98e3f0af2 0x24f44d782ef0aa5 0xc3c534855393f2 0xf7c1638caa9857)) (q (w 0x14ec0288e7c985f 0x312c4234c3d833a 0x5cc0288c3d04ee 0x38c6184173833a) (w 0x78c05080a302e6 0x20dc41d87ff1016 0xbdc1d481490672 0x38fc52d854313c2)))))))) (q (q (q (q (q (q (w 0x257c12d85ab12ee 0x30bc11589170706 0x32241778081050e 0x26bc1778081050e) (w 0x282e4fc893d1416 0x9c665583d904e1 0x15b45fd8a0b1855 0x15ec319863f0c72)) (q (w 0x15cc2bc8577144e 0x18ce38487fc8ae7 0xa1a2b9cb7b0ae5 0x89416f8ea902e6) (w 0x22144d78b8d0102 0x281c71941739392 0x29a2112c6a7081a 0xdf44fc87af02e6))) (q (q (w 0x24f44e48a27162e 0x15ec2b680210a86 0x1d9c2b985770af2 0x3f441041738ada) (w 0x17ac28985388ae7 0x18fc31985388c7f 0x117432083f30b9e 0x222c5428861112e)) (q (w 0x1fcc59d86928c67 0xd6409e8a0782fe 0x1a1c3194bfb81e6 0x2b4c3e68a4d14ee) (w 0x2a1444b86410b9e 0x108c48b854b09ea 0x154c7ea8a270456 0x181c0ba83d30a86)))) (q (q (q (w 0xe0c4af897703fe 0x29541878149135e 0x3544d7455392ee 0x5d47cc89e10aa6) (w 0x2a1452440d587a6 0x154e3f987f11676 0x3cc17b834b1d9e 0x902319c607026e)) (q (w 0xc4c0e1872b0036 0xeac1458361062e 0x3d0c19a82bb0c66 0x1fc43ff8b3b1512) (w 0xbdc1a5817f0fe6 0x83c7cc89e1027a 0x210c06a893d01e6 0x257c48088ff101e))) (q (q (w 0x1dfc1e983830f72 0x35671f878902e6 0x38c4af85051669 0x80c76781c38a9a) (w 0x3b2441d87f1174a 0x4f4303839d1656 0x1034513424185ee 0x8ec6e38a4d1b9e)) (q (w 0xc5c1898ab10e56 0x1fcc3f88b3b150a 0xbdc09e80f30a92 0xf2c3568af286c3) (w 0x17d45d08aa30d92 0x9044bb836112be 0x1fcc59d8ab086c3 0x17e60798ecf0bf2))))) (q (q (q (q (w 0x257a06ac8fb01a9 0x105c1c589770bf2 0x10541b089e1098a 0x38fc52a89f91ac6) (w 0x108c6068a2686c3 0x23a441d8ba50a96 0xc9430382090292 0x1b7a262c34905ee)) (q (w 0xf0c59782990d5e 0x235c363879f0796 0x3ffc1928199119a 0x6666b184c512ee) (w 0x1b1c3cf80ed0dbd 0x3ffc56986a7108e 0x173446b40ed9ac6 0x1e7c38486c7108e))) (q (q (w 0x1ee66b18775199e 0x233c1b1828f10cd 0xccc1ea8545053e 0x7140d187b9072e) (w 0x1f444258d79038e 0x20a44188b3b1512 0x296c3c4877f062e 0xd2417b8e3f14aa)) (q (w 0x1b1c423853a901f 0x210e667879f0e12 0x1abc433c6c70dbd 0x3b345978299108e) (w 0x38c42183cb0786 0x29343958645101e 0x6642ff862f01da 0x13144bb8fff0eea)))) (q (q (q (w 0x295471f8361127a 0x27e41098d6302e6 0x2a52076c9af01aa 0x257c7368ba10d92) (w 0x13144bb8fff01da 0x38fc52a89f91ac6 0x5cc06a8361127a 0x66626b86e281db)) (q (w 0x2d345c282e90d5e 0x233446b87fd0d8e 0x358c20b87510602 0x1b1c0cc8b848603) (w 0x3b3435782ab108e 0xf2e3a88775169a 0x3b44f08301135d 0x5cc2a18361127a))) (q (q (w 0x1b92076c0d5061e 0xb54180c8d709ae 0x212422583d5119a 0x2a8449e8a8907ba) (w 0x1b043a183490482 0x25dc1048eed072e 0x358c3ba8e231ffe 0x27841e383ca8483)) (q (w 0x3b4776824106c3 0x3560b980d513f2 0xd34079820f140d 0x906192833701db) (w 0x24721eec34d140d 0x105e56986a710ce 0x3dd41d0823d1991 0x1f4c4588ec9062a)))))) (q (q (w 0x3b1447188d9107a 0x105c4ac86850c8a 0x8141ee80f701ce 0x9044ae89430c0e) (w 0xd3417b87210e6a 0xc9419b838307c2 0x3cc1ee44c585de 0xcdc4ba895b03fe)) (w 0x80f864a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,981897982155915292),(15,25390246441303524251942918),(16,16979255381),(17,124521868339641412000743429),(27,1035953269896061033),(31,3991994021096221501338927721835645101815275524),(33,130868802688602808906743815),(38,113260906135695),(50,124807321936022),(51,7969714099905612619911),(53,5030552625516973389041000359534712),(58,1135029716476592284),(73,14647012062339038109700),(79,1148557008704037033),(83,76774722469722402436710526),(87,959372835650085017),(90,51081027056884454653599809),(97,53199193144132843315757192),(99,1376313),(103,86441664369572614550757395),(104,1652857348336697348),(106,631425893744192520679345283125),(108,896324638145159302),(114,14942159953224739758086),(116,66527433515093),(118,36573252918026623925821462),(124,77078356052838589461323934),(127,77078356169938776842559608),(129,17282053251296826546188015769621938201),(130,6235476935654773530676),(136,9371981942711529709673),(142,8449599696438547423365),(146,954862087519273109),(148,139652943757470),(151,1040440377856123049),(152,2393557092557860778727296989298707),(160,9408879933363091505321),(163,16980492461),(166,212945636025492529259076435972),(167,9371662145907978174590),(170,1148557008704413871),(171,8486529193585601749044),(173,855784545856987271),(185,139102515830871),(187,8701411239907704825711267949256729),(199,262474421489161483201370275844),(204,1071986468653228208),(213,9408979014205906165941),(216,1148524020133961897),(217,9224371956933029240979),(219,837756402579759253),(225,31242418879811665462338702905922407374573906608149),(245,126035128804232467466305562),(246,122607224676495),(248,8191250673024489439367),(254,389300641935232441916208542080267184160785),(257,693273021577870709375000322068),(268,1148557009710473373),(271,1148557008704413865),(274,9335083944373252595860),(281,15089819494550180372486),(282,93393799624234754296659988),(283,623987674226953477861527462021),(284,1040449724912705683),(288,391225625667242309781247205401),(296,1062975419295572101),(299,86871888756769),(304,1324087980348203014),(305,1324114368627269638),(312,9334921796641235320967),(326,8117378109642684268596),(327,1806001728584532012),(330,1071976571437711533),(332,12483674284),(336,4575283464424686755886),(338,37480722203628425615786021),(352,15839125671),(354,7674633752569565028488),(356,1144045712428351662),(370,1108012517094449353),(371,869294245496037512),(380,419247152002633911266214393359402937663492),(381,905318644200013977),(383,614073574335811099187632857208),(384,74962182470708671941050488),(392,7969930299079226761351),(393,1387139475112755220),(396,76773541770015293968515198),(398,136905774579798),(404,564564738657337360201624387716),(407,11437260579666835849238),(411,819741999438700567),(414,104465886920854),(418,76167972019532010070442038),(424,819738703185846329),(430,127007486189744),(432,77078356169943725315653686),(439,157906306158334445960426050175500414033940),(450,12148129949),(453,140204712583325),(455,138551351476380),(458,136902083584064),(476,106115691282591),(479,1139547058119573532),(480,93998336375069806460190758),(482,9187302802008508194966),(485,631425893744178997790063837304),(487,9372053975570247237780),(491,2393611563733015098010211117670422),(494,299608087904474104849596858388),(496,1491011),(497,312048047561845286035970809474571681425499417196249094),(498,257522661258232989104866779143),(499,32039670540121858879045636),(500,13208364209366677250121),(501,108311694327940),(502,109411205955716),(503,116008275722372),(504,124804368744580),(506,1135026966690889852),(509,9150409306713055330424),(511,1035953272043544681),(512,1139536613699035293),(513,9076798001594171465878),(514,30225949719762040749342724),(520,69823362217059868673933481),(521,1031444175731146949),(522,1116998264529788953),(523,77078356084375331389276188),(524,1026932878649892996),(525,1026937276964839556),(534,106115020234921),(542,8191327264457945718919),(544,136353804632183),(545,963883583378350214),(546,1035941177416278150),(547,1035945575462789254),(548,1035945575865442438),(550,136902620463176),(552,9408947485158948462749),(569,129756332138661),(580,15053020595190753755202),(582,112709740839044),(584,13023824702788266934294),(585,113809252466820),(587,11363649243757330972717),(588,120406322233476),(589,999917878961823879),(590,1121518367436087446),(594,124809201172684),(599,126035128835749417312296977),(610,23295503679181527052854961899359171320962659819545),(612,108203214755541699263078479),(613,76473007717343880562614441),(614,14905446628856175190060),(627,71939277558301698171330705),(632,65289410733093407115231364),(635,1148557005482795180),(653,1148544910854815913),(658,12544200349672429617172),(661,7707625167042290613445145177653268),(662,1148524019664019609),(675,7268778357501027491972),(676,693273020766173422891324063764),(677,12617996333166656798742),(680,1906764406486890619787100750528532),(681,46691526909037727896524961835886231572),(689,999917878962077846),(692,9408812373322373521543),(697,93091014604860055328366597),(709,102762421323924269040902169),(725,1139516819939516569),(730,84931392511760914035556374),(731,126456051982423),(732,12986917703841495646235),(734,106115355779241),(736,77075773310452154306338839),(741,136900472676377),(745,6247244631740855158911867610628102),(746,933433389199257004003780124697),(754,1148518521837527190),(756,959366238378991749),(763,9335047910077265846336),(764,19608019702233995831483512048064897049),(768,14610393321811133169730),(772,12544308437712955416644),(776,314468205850222213968555532350),(783,7969961827575153287318),(785,9408843892469632532504),(786,139102449369175),(788,130857387475110),(790,1031423831812808851),(792,1040432130579177619),(793,292180448849362462662142959641),(799,1139531116745236676),(803,1040437629076996246),(805,15436906723),(807,1139532216055480488),(811,107598678058756989990314020),(817,1031448572972146821),(822,1139529467276009619),(831,103367511418528140332621849),(833,9408979023551419392183),(840,1139537714687254704),(841,1387175209375014932),(842,96768366002213),(843,1328598175166021636),(844,972891882211819653),(845,17047715961),(849,269902968788186869195566759980),(850,1639378441399271468),(857,2416911),(858,76473007717332334281031812),(859,1135037413527748780),(862,314470321470415540720478142508),(863,1648386740299874350),(872,631425893670414552137746186398),(873,1144045712428294318),(884,11437508280944943357974),(885,289711218490205055511922262038),(889,869295345208893585),(890,102763085514801162939441172),(897,129359564235807841105625138),(909,138553766912117),(920,139653412757623),(949,102763306875727848363696148),(950,8117540287062857785477),(951,1139497577679945758),(952,1116978477548675157),(953,262471398990104467995925585926),(960,1393954483208468545276599381456186535232176150),(975,140203706269886),(976,8486322015906839584791),(982,1108012515215138985),(988,631425893744219542281807675512),(989,1751936540138848260),(990,106113543676049),(991,1769950938648330244),(992,1787965337157812228),(993,38387674831768577091616788),(994,128450951049373550557331463),(995,1823994134176776196),(996,1842008532686258180),(997,7748447747163028619411),(998,140204712886445),(999,1032474637598514425730978979908),(1000,3514653),(1001,3547445),(1002,8449626720235536687237),(1003,1769972931565568044),(1004,1004424227167240348),(1005,21763099804354644795244548),(1006,869278299288141848),(1008,767558489734897463723427094553),(1009,1040457422299799716),(1010,3350799),(1011,3481873),(1012,14499618272979467206722),(1013,1139536613766340777),(1014,1040440377856041110),(1015,11437373172956122243091),(1019,3514649),(1020,3547417),(1022,77078356160939276384059550),(1023,3416349),(1025,9371635122109512581172),(1026,3547421),(1027,3383583),(1028,8744783610621226983590),(1029,3514655),(1030,3547423),(1031,38218509885807574336525580586229080089),(1033,3252519),(1035,3350823),(1036,14942340130748496445506),(1037,1783483730447679532),(1038,126035018231867610875183154),(1039,1819512527466643500),(1040,93091014604860055328292869),(1043,103366958029716727928602697),(1045,2531609),(1046,3449141),(1049,8449581680390435315848),(1050,10367592617771425742868),(1054,3547447),(1055,106388940528352774368518161),(1056,9408843892471847182400),(1059,9335169515514951745656),(1062,3547457),(1063,14499708363666732302394),(1064,9408965512753543741599),(1065,119860593524904),(1066,1148557008100057247),(1067,9076766458802244731033),(1068,2393596711475411687861041419141193),(1071,3449161),(1072,3481929),(1073,2941257),(1076,900800198816596040),(1077,9076667379610442629270),(1078,981901280825409620),(1079,864771401797632064),(1080,1134987379439861884),(1081,1143994578694602878),(1082,1040453574143418569),(1083,76170370389032406965518484),(1085,13208332683068834390054),(1086,3449173),(1088,3514709),(1090,140204712583349),(1092,1107986125795221654),(1094,2231322579063310946033274303594518),(1096,963850593599782998),(1098,819735405523927094),(1102,3514721),(1103,684627416702812184),(1105,981897982156111924),(1107,9224412492627606724791),(1108,3121509),(1109,3481957),(1112,3383655),(1114,3481959),(1117,37480722203628425615786028),(1120,140204712886477),(1123,39382618891470494255621747568169001028),(1126,1139531116745236680),(1128,569517707998579924663146971289),(1129,136901278089268),(1130,864796143896592540),(1131,1117012568181407864),(1134,11363577186163427287069),(1135,3088743),(1138,887309742174822532),(1139,9150409303414520447096),(1140,93694961046367352297766943),(1141,8523220013704153186436),(1142,105015844151468),(1144,3416445),(1145,1148544913941913775),(1146,140203236270257),(1147,3383679),(1148,76170776109298042581254292),(1149,140204712976577),(1157,74961924081164407383777400),(1160,990910129817165977),(1161,68915524037109542349537449),(1168,106114214781085),(1173,62871706577752443885592712),(1174,140203236368577),(1181,981897982155882520),(1186,12483674277),(1191,1031445275377049801),(1192,9408969986663605567636),(1206,1148557006153957559),(1214,9408974511706863960236),(1215,1144044063160664238),(1216,1139547610292060360),(1217,1031441426146336915),(1218,8523364151435908554902),(1219,9408843892471176093750),(1220,17114800359),(1221,13208413748962578186278),(1222,13208413752811003355174),(1223,106115691372716),(1224,1139529467276435661),(1225,1031442526463713481),(1226,3136252768093556908040),(1231,136904633532470),(1238,628943362175325446270681645182),(1244,74961259836229473207877752),(1245,1031423831812767891),(1251,68915892971990466381512758),(1256,9076798003793396162710),(1257,1148518522240204950),(1268,125358553636981),(1275,124825428261900238379884582),(1279,7563957791726800871560),(1280,1265542285173751828),(1282,140203572125872),(1283,2454389456415757203387290262618132),(1284,631425893670432554441829171358),(1285,1551071083999676060454735825235507772888744747173494915096),(1286,8449626707038980866180),(1287,8449559153044570308740),(1289,1116972980930379896),(1291,824258248953725061),(1293,9371972920119112179817),(1297,11363568178964038303764),(1298,1148538315932745878),(1305,959367338091946117),(1312,981902380337037398),(1317,999917329071923353),(1326,886468435123296014099766763527),(1328,8006742712535601127577),(1330,968378385771577497),(1334,116561655308377),(1335,12618036868861838114889),(1336,507587455961990950708201242668),(1337,117661972242521),(1338,11437373169657520111635),(1339,140200686117036),(1340,3416421),(1341,1906764406486890619787100750528520),(1342,3210048751587784073224),(1343,1540278906014392345),(1344,1387155418165714969),(1345,9408812373322977894598),(1346,3383639),(1347,136902083592256),(1348,3383607),(1349,19607897943394122334570776875350802452),(1350,2393542236369772647757286555721750),(1351,16711483518),(1352,69521204585161854402232454),(1353,13872496536165005320245),(1354,140203706269907),(1355,1144052852139696193),(1356,2393557092255555536847344857432084),(1357,1117002664724062233),(1358,12617996333166656643094),(1359,93696104730989123407880214),(1360,93694961032856553415680031),(1361,140204713017564),(1362,287233222348656069942127542292),(1363,9408839395470833500310),(1364,1148536116774953113),(1365,1139537712271229097),(1366,7969952822025367494789),(1367,93091568007182266614915097),(1368,11363568183911840456729),(1369,968391028141875336),(1370,1067469668241670228),(1371,139104932896988),(1372,7969862721992052097160),(1373,108203214782563847118823494),(1374,8006751685094735937600),(1375,1121515614495211592),(1376,977365239832674376),(1377,977347095474798616),(1378,8006697660041149349940),(1379,8117540287063797440665),(1380,138555176239228),(1381,2531613),(1382,1866120348840465588042324057948172),(1383,11400380605616900931616),(1384,9408695258289840373902),(1385,140204712960220),(1386,990884285454975076),(1387,65591346981561035033682073),(1388,869296994006646920),(1389,232759326963745275909612183559),(1390,623997346740324037168890609694),(1391,9076694401208206639236),(1392,2576121061911433025961610363322393),(1393,124522606299482950872514580),(1394,1324114369768120326),(1395,1148518521434792086),(1396,881448370657337257603008897060),(1397,1148518522240098454),(1398,3416405),(1399,127008761110703),(1400,15200540505685084471328),(1402,8006751703236677795904),(1403,12654889823513166348320),(1404,11363739315200122454036),(1405,2352987311010934225596850825756684),(1406,968378385771675798),(1407,1148543262258495645),(1408,8523368657784919367830),(1409,2793757),(1410,2352987320683521518249789710565388),(1411,299609902658406729827106422804),(1412,9335025395928628043977),(1413,1040435979809603753),(1414,1148557007630278815),(1415,7822288786995836600404),(1416,7969952819276588228756),(1417,1022438075987951764),(1418,103370942634526338850676758),(1419,9150274193224595308596),(1420,812120101089511231571163136008),(1421,1148557008570138820),(1422,140203773083820),(1423,140204713042113),(1424,1148557009039663280),(1425,972887478728573000),(1426,968384434159108228),(1427,299616552193145460409961259033),(1428,3088693),(1430,1148522370866495638),(1431,12483698857),(1432,869295344739147911),(1433,139654620700759),(1434,9335025395928627650708),(1435,972890232944377992),(1436,105015844151461),(1437,3416373),(1438,10367606128570307854356),(1439,9335052420825128099997),(1440,84629271876933285769805832),(1441,1035927981732978822),(1442,977365239832690760),(1443,136901278285876),(1444,819723306197762076),(1445,855784546259771542),(1446,140200551833772),(1447,17114800344),(1448,2089209),(1449,106114214822024),(1450,1031430429688012936),(1451,139104194699472),(1452,7969961814377993674887),(1453,139104194699440),(1454,1107986124788383795),(1455,126033763704625419824570388),(1456,1040442026653720711),(1457,16711868629),(1458,106115624149152),(1459,9408965508355497320620),(1460,36572293687334791498874900),(1461,693273021577870709375000322056),(1462,103367511432040588549742614),(1463,130853696282789),(1464,130853494923400),(1465,12618117933655130685462),(1466,106114214838408),(1467,972895730301067411),(1468,693273020434010430175254290440),(1469,2039897),(1470,7969714102104837128325),(1471,1031448573777617060),(1472,11363716812595349856276),(1473,136905708183753),(1474,1148557009711120606),(1475,5829855722268025618455),(1476,6494042136800291659911),(1477,12953493678),(1478,16980025518),(1479,11363716797751875772452),(1480,262470492295739760873408970758),(1481,1031424932129874068),(1482,2040039),(1483,933434598162037657476048125972),(1484,12618144951403463237657),(1485,103366404595866019775832071),(1486,1139531116677685405),(1487,93696104730989123407880230),(1488,16979968157),(1489,9924825742699498405954),(1490,3514711),(1491,9371648620261259255829),(1492,36574359943365023043592217),(1493,9335160511064878760114),(1494,12544182333624451244061),(1495,1906764406487333341657515841339414),(1496,8412616123095850721344),(1497,105565331103798),(1498,139654687866982),(1499,77077839584549018143350918),(1500,140200686035104),(1501,2039991),(1502,11474298200596664598550),(1503,140204578291884),(1504,103367511432038939214929939),(1505,232759326963731764562383650841),(1506,3514697),(1507,15973351533),(1508,106114684543133),(1509,139650191564854),(1510,232759024658426834214059188244),(1511,102762421305909871135760404),(1512,139650862661757),(1513,9150346253019401756792),(1514,1135037963283333292),(1515,1139547607808778304),(1516,56494340006368608151984496294695583748),(1517,139654889152577),(1518,1040433780048076967),(1519,1076480171736342663),(1520,1387190606967005237),(1521,9408830389920510238877),(1522,19275996696640531701773554442528407620),(1523,864791196093325337),(1524,93090424309049696622772249),(1525,314463369482712331315556114457),(1526,17281748995341499459303909360840900616),(1527,99437395542479395497345032),(1528,756683907134595081),(1529,12886278271),(1530,105563585519641),(1531,3136252768093556908054),(1532,102762974708232082421948436),(1533,299608089085074744311604813849),(1534,1785067471473744751977227037753366),(1535,96768364945417),(1536,19275672138467955724196192034754838548),(1537,19275672138467955724088101795205906440),(1538,905320293467472025),(1539,2039875),(1540,1148557009711120574),(1541,1540300897388240966),(1543,1031448573777313925),(1544,103367511405016790554009622),(1545,693273020434118520414937350149),(1546,99437395542479395497361416),(1547,1107989974219931699),(1548,119989097627488584571437060),(1549,139652339400799),(1550,9224480046622218576019),(1551,959367336615452819),(1552,9297978755151536250903),(1553,389300641935207681905832873525591345864708),(1554,7674606730971398152334),(1555,16711753881),(1556,16711868569),(1558,16711680168),(1559,1139516820409344160),(1561,11474397262193998839828),(1562,140201625723056),(1563,972895731307806868),(1564,125356406153333),(1565,107598678076773038303895588),(1567,15973589168),(1568,7748766872050519959116362566647870),(1569,103367843513964111937658905),(1570,1022571721747150195846537592854),(1571,106115020087441),(1572,172880557991349938983517529779463591723016),(1573,113812943798447),(1574,102763306749625409193877524),(1575,2150128559605231334346751075393563),(1576,9150553435095270719608),(1578,2393611563733162676467502080507924),(1579,106115020210300),(1580,12953534641),(1581,12953436317),(1583,84930285846742924660236313),(1584,9297983259302731743356),(1585,9076770979996205637767),(1587,86441664383096057816621070),(1588,9298185943824139755625),(1589,108205022599515166275854434),(1590,1148524019194241177),(1591,869295345208918173),(1592,106115154313373),(1595,9372081014208897974367),(1596,76776124724056061893648510),(1597,972894623742074901),(1598,869299193432563872),(1599,140203236155558),(1600,1387199398697934868),(1601,139651399524424),(1602,13909268418326325411862),(1603,1148524020133937318),(1605,7969952822025031950489),(1606,99139185693987379016704008),(1607,124806717800596),(1608,968391031027835033),(1610,106115154485408),(1611,9408947485157673500831),(1612,1107991623487627433),(1613,139103590645956),(1614,12101532526851450413073),(1615,1148524020133961878),(1616,140203236565190),(1618,103366404595866019574505497),(1621,16980123822),(1622,102763306749625409194074141),(1623,138550546129052),(1625,1148553160883159219),(1626,7969952822021810364549),(1628,869295344537821334),(1629,1148553159809417388),(1630,9298185943824139460677),(1631,9408879935012627415209),(1633,1139516820879122592),(1634,1117009263874220057),(1635,7047444454062500708488),(1636,28317776302989068642133190450579977017154502541316),(1637,12544240884268099248148),(1638,84628017489329076144701465),(1640,767558489956262898957153460249),(1641,9261373529272213880982),(1642,1144034165945630846),(1643,1148557007630352543),(1644,1148557008100319422),(1645,869299739899117598),(1646,693273021504043187489376247827),(1647,77078171589914098054824056),(1649,9408812373322977894601),(1650,9150589481488032718968),(1651,981897982156210240),(1652,138000857333908),(1653,990910129817329812),(1654,614083549412826601206813065336),(1655,1148553160413659334),(1656,140203236507838),(1658,1148539963723669685),(1659,9298127387684947132540),(1660,20106967047813608386982015733418360868),(1661,1004424227301474462),(1662,1148524020133937302),(1663,106115019800604),(1664,113944505377854945593819144),(1665,20106967047813607907177487843408920584),(1666,1148557007630295199),(1667,64986846921532349673291806),(1668,9298163434072474353694),(1669,140203236393136),(1670,107598678076773038438522948),(1671,1071983720075550921),(1672,990910129817288852),(1673,905332389907144840),(1674,135805055565988),(1675,108312969494662),(1678,1040449725718405270),(1679,77078171553884201188122744),(1680,76170185763930494244798588),(1681,16913006713),(1682,1144020420103487504),(1683,8043748802220925706372),(1684,16913473601),(1686,9408947493957323702462),(1687,7969961829224622252167),(1688,37056632180424777868648959363538632844),(1689,9076798001594171441302),(1690,9335169515514481582200),(1691,1148553159809441964),(1692,1148548761762930847),(1693,812120101569158100485777981445),(1695,12987449131896866013216),(1696,1117012568382709880),(1697,68916741670855888258367620),(1698,68916741666347340694462600),(1700,6752269527285920596103),(1701,981897982156251301),(1704,1148553159809269919),(1705,15348114458274760884256),(1706,1139536611954204825),(1707,959376134184804486),(1708,7969930301278451204229),(1709,68916741666347340694356100),(1710,7969952822025031950483),(1711,139104932503679),(1712,1148555360443285679),(1713,140204712829133),(1714,7674633752569565028492),(1716,7895918079571503816727),(1717,102763306749625409193877529),(1718,886400735277397600364078424137),(1719,107599010100150317097787465),(1720,136352864346137),(1721,8376892688969619483514553105850423),(1722,1067478469435760772),(1723,1022566885453503851782761398294),(1724,93695551342177711003418671),(1725,767558491468895913001336619015),(1726,11812053073),(1727,12618036865012607426579),(1728,1765480330611507246),(1729,977398225181523992),(1730,1148547662855405744),(1731,9076667379610442653865),(1732,1148538315999994054),(1733,1148553160413692102),(1734,9150490364358582894712),(1735,1076486768202145926),(1737,3088737),(1738,16711852233),(1739,15053020596840490975298),(1740,1035950524204638342),(1741,1148557009173799084),(1743,139105000005852),(1745,139101174423712),(1746,125908041703600),(1747,15975402814529660551188),(1748,299617156656059771325451018260),(1749,17047027833),(1750,2576153250166027710283027342082068),(1751,16912810105),(1753,136903493222486),(1754,16711483446),(1755,74357129233564152391721113),(1756,1143983578880049180),(1757,1148557009710751934),(1758,1148524020133838998),(1759,990912328840544404),(1760,129757876101284),(1761,9076770979996407218326),(1762,7785431306752970793092),(1763,103366958002694580072947734),(1764,1031432078955454612),(1765,1035950523265114246),(1766,4990042280206309504225034221305990),(1767,139103590449316),(1768,74357424264358147099312296),(1769,103367622112502831582208031),(1770,1035937876733272169),(1771,76472970675216602797252774),(1772,139650056855604),(1773,846786653651258485350775316511),(1774,125909249466541),(1775,4219177001118470015299023543566472),(1777,130857722839121),(1778,103366958029716727928528918),(1780,139104060407987),(1782,16711868617),(1784,2150185501824428796423941451300870),(1785,1148557009912316094),(1786,2040023),(1788,53198824209243672341971077),(1792,2109620692288900960889202582781972),(1793,3088695),(1794,9224480049372071608498),(1795,990910679573217413),(1796,9372022476213258363054),(1797,15839387824),(1798,1148557007630229663),(1799,693273020434118520415205924886),(1800,84628054292745229137264660),(1801,1531270607113789465),(1802,972894631594926228),(1803,12581201906616571936788),(1804,140202632265903),(1805,1040432131183288470),(1807,8117540287063193264261),(1809,140204511650014),(1811,65289890352962715876794501),(1812,8523368657784919343254),(1813,1144036914724708510),(1814,869295344739131545),(1815,7933005268139210096788),(1816,2353014557480190524965911041089556),(1817,8449581680390569533588),(1818,119857371906203),(1819,8523368657784315347080),(1820,140201625632927),(1821,1121513969188143256),(1823,136354877857879),(1824,9076770979996205965462),(1827,767558489956258394258014412822),(1828,93696104730988573517668377),(1829,92919873806472),(1830,972890232944361608),(1831,138555176779900),(1832,93696437024583479422345241),(1833,9076798002144061571207),(1835,1121518367436087431),(1837,139103590695076),(1838,7969952812676565639318),(1839,8449599694789079015572),(1840,693273021061321329719944331281),(1841,129756265054383),(1842,130855843733649),(1844,792726454291079303),(1845,1139528917520589001),(1846,9335025395928627650713),(1847,972891332455989384),(1848,869287647956377735),(1850,1130525566757953671),(1852,11363716797751875772436),(1853,129756332302505),(1855,8486322021958314688646),(1856,990910679572709523),(1857,869290946692677792),(1858,1071986467646464175),(1859,139653278539876),(1861,1040457421158785193),(1865,140201759989950),(1866,7969930299079226892441),(1867,9408965501757622247602),(1868,1071983719337238694),(1869,9076798003793396162695),(1870,9408979012556504359090),(1871,824255500174696583),(1872,9408911464059450671280),(1873,71637267500358471861739718),(1875,846786653651262990050518048787),(1876,127005338443912),(1877,1040435979809603750),(1880,1148548762367180998),(1881,140203236311206),(1883,824251651548455047),(1884,9408830375071331418176),(1885,7261830582517546880698291272990726),(1887,96218610172040),(1888,1121515609998917656),(1889,959366236768223379),(1890,113643491687322916674248729),(1891,56830784658964547859598668365763633174),(1892,1022566885453503855081363529753),(1893,1121515618521497624),(1894,1139548159443722414),(1895,693273021577830175329086578713),(1897,9371914347487110922366),(1898,140204444393673),(1899,20106967047813607907177487843408920596),(1900,255046176938117856474140295190),(1902,74356907868128918665355417),(1903,139654889193593),(1905,954862087519248519),(1906,869295345141883030),(1907,16711852185),(1908,2089338279360887753966861708214294),(1909,1031442526463664276),(1910,140204712976574),(1911,815248301188522150),(1912,8449626715836416032917),(1913,140202632143007),(1914,1107989974488637606),(1917,614082944839078682571887001748),(1918,139654890193016),(1919,30830043577577798159613956),(1920,139652339318879),(1921,139650191532151),(1922,139654620749944),(1923,1144036915731349662),(1924,139654889177209),(1925,9298028307394237268089),(1928,1135017066924834897),(1929,31058203380797880962463520292804677593601029873670),(1930,130855843766437),(1931,16711139382),(1933,136905774579814),(1936,262470492037476332790507159556),(1938,7646760607675248525644175455338518),(1939,93998447118591790729068600),(1941,96768366002309),(1942,7822122094977765023765),(1943,8781690619463803961513),(1944,103367511432038389324652566),(1946,105565197295772),(1947,1040455773166313607),(1948,14610298740171107565634),(1951,9150287705672744869909),(1953,11437373172956055117849),(1958,767561211847313592031891472406),(1959,765073542712670575809599315990),(1960,11363446580123690835993),(1961,1148555359906750654),(1962,1022566885453503851782761398297),(1965,8707894651362471149736),(1968,7969961814378463568008),(1969,15975272215088604815385),(1970,1107989974220185766),(1971,1035941177416278159),(1972,231979223474086450316355096172058013672210891461009412),(1973,9372085538152712339582),(1974,1148555359906619582),(1975,812120101569158104334538973254),(1976,1134993975838236759),(1977,129756131041456),(1979,7969952790685863182469),(1980,6494015113553259995269),(1981,7933005268139679883414),(1982,119989023840511190087385094),(1983,125907236135081),(1985,77078356079876674463203382),(1986,77078356052838581608562718),(1987,140204511649982),(1988,140203236565158),(1989,1148555358832697527),(1990,9371648634557662142485),(1992,2535593389368047305812987735097364),(1993,135805525598404),(1994,129757876101316),(1996,140204712665271),(1997,138548666638360),(1998,138549069291550),(1999,1148539963723727029),(2001,110512261349521),(2003,1144053406526062620),(2004,136352327770232),(2008,140200686117021),(2009,1148524019664027805),(2011,1148524020133920928),(2013,7121258432159866363925),(2014,76773910803976508374949909),(2015,869295345544536231),(2016,140203773141149),(2017,1148548212476879039),(2018,125909249401001),(2019,69519950026403262925840521),(2020,113944468511401592092008479),(2022,140202632208556),(2023,1108012517094187174),(2026,1148557006153785504),(2027,103367511405016791560675359),(2028,1148557008100040863),(2029,792729753027149959),(2031,107598678058758090038738980),(2035,140202632265839),(2038,96218609942663),(2039,7261830582517546880699940540432390),(2040,693273021577830176428665282580),(2041,1062963875161702575),(2042,684615317376630808),(2044,9335047911177784303785),(2047,9408956492908697215096),(2049,1116971880478416921),(2050,9150337241971252297848),(2051,136899399237656),(2055,136899399229464),(2056,76773025234156882953797758),(2057,37726193094674033974350015802911729055312294068228),(2058,9297920205609078169724),(2059,69219342056131922356371588),(2060,9113723013288842141860),(2062,1121513969187749961),(2064,9408956501705730130040),(2065,139654687866934),(2066,74960153085638142573183096),(2067,9187509989583680348329),(2069,9408960991561059467416),(2071,16711131190),(2072,139104932503616),(2073,125907840344228)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721343 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x203c12084c5128d 0x19ac54942418706 0x2a146bb88db0a96 0x13161a688291676) (w 0x17ac3c28ea11275 0x1c2434980e30a76 0x32ac53b86c91b76 0x13146b182ef0702)) (q (w 0x181c0a48923126e 0x3b2407c241123e 0x8ec1414843827a 0x1c840c1831500b2) (w 0xcd412d87d30ff2 0x1a1476288e3107a 0xe0c177841712b2 0xbdc1a6813d0e6a))) (q (q (w 0x32ac0558ad090cf 0x96c4338215120a 0x3b14471883d066a 0xbbc20b89590d0a) (w 0xe0c1a682f70e6a 0x256c4a3813d077a 0x1e7a20bc3831086 0xef420b8b1f0c46)) (q (w 0x2ca20bcd63101e 0x8ec3cf84e31712 0x32ac18a86c905a6 0x35dc550825b072e) (w 0xbdc47188d9107a 0x3f5411582ef0292 0x3a4c23885028c47 0x1b94384853d0512)))) (q (q (q (w 0x1b246dd80e30476 0x32ac1ec8693062a 0x358c1778fd50456 0x11c61a682f70e42) (w 0x268411e8225134d 0x1f1c21189ab103e 0x29742a5825d0742 0x2a144588d771542)) (q (w 0x1d7447188d9107a 0xf841a687210e6a 0xda407c149064a 0x3f44078dd5044a) (w 0x1a4c18a80e301d6 0x181c0a484c508e2 0x3ae1a682f70e42 0x38c29d87850dbd))) (q (q (w 0x1a9c4b9480f8d26 0x236c54986850dbe 0x1b24384880f1676 0x3f5465583d91b76) (w 0x3ae075896505de 0xb4c2718e690165 0x35dc364825b0f3e 0x20a41158cab07b2)) (q (w 0xd3417784711faa 0x25d430389a908e3 0x3ae19280eb0f42 0x181c0a48471128d) (w 0x3ae1c180eb1286 0x214c30d8b1f0f3d 0x11c61de8e391ac6 0x3ae20b80eb0b56))))) (q (q (q (q (w 0x38c5428b151669 0x2c9c76b88d9129a 0x105e39087351d8a 0x27ac11280e307b9) (w 0x105c342868913e2 0x524303834d040a 0x19542f082a489c7 0x13a44f886410ca2)) (q (w 0x11fc0ff83f3081a 0x39b4040894d08fa 0x19bc282850d13d6 0x153420e84290846) (w 0x2a146bb889d0a96 0x236c46c88e114f2 0xf8439a877f0eba 0x17860a48607064a))) (q (q (w 0x27c44f58be10449 0x266a3d0c6850d12 0x138c49487a10bc2 0x1c843038149098a) (w 0x6d41c644e3869a 0x1c242f585cd0f9a 0x2e8471c879d19ce 0x1dd46b188411de6)) (q (w 0x339c36381468bc3 0x3b341e185eb0532 0x25ac4208ef30bc2 0xc3c07589f309c6) (w 0x252a075cd630eea 0xc5c3a8892701e6 0x4dc49344e39b76 0x1b242718d9b153a)))) (q (q (q (w 0x2a141c08cab14ee 0x1d7447188d90fa6 0x271a3d0c7210e6a 0x1a1465586c916b6) (w 0x366c493480f85de 0xe0465583590d92 0x1e86187880f0f42 0x366c54e8337124d)) (q (w 0x32ac53b86c909c6 0x2a1447187d30702 0x1c8439a875d11b2 0x1a0c32744e38706) (w 0x1a144cc8ad50ea2 0x181c3d080c709c6 0x138e1c187890efe 0x138c66d896d12d1))) (q (q (w 0x378c32044e38f12 0x189a341c5cf0f0a 0x1e7c2f587851d42 0x9640c88ebe8c4f) (w 0x189c5698e070a76 0x32ac6dd86c90e12 0xbbc7ea83d90702 0x138c7cc89990f43)) (q (w 0x2772407c30f0a86 0x203e075880f1f32 0x36ec7798751130d 0x358c429c3bd1956) (w 0x1b42407c0eb101e 0x27ac20685eb1efe 0x1a244cd89f11d72 0x1b463a8877f0d0a)))))) (q (q (q (q (q (w 0xd6409b8205082d 0x23942f244178c0e 0x144c31f87cd1c0e 0xaac0cc48678bd6) (w 0x3b345a68b850f0a 0x1dd467387fd0d8e 0x219c4cd41998ea2 0x1ff41e3819890cf)) (q (w 0x1b4420b892910ce 0x27cc6b1854312d6 0x3ac40789cf0ea2 0x105c1e485e0882f) (w 0xc3c075880f139e 0x24a42748e9481d7 0x173c0ff8ecf0c82 0x2e8476689eb129a))) (q (q (w 0x266c4f882690d16 0x2a4c20e8ca10c52 0x2e9444e88d90a96 0x52441d8a890fee) (w 0x3bb41cb834d1542 0x358c420896b0bfa 0x1b043ba8e2311f6 0x17ac0cc441781d6)) (q (w 0x273c5a683c70f9a 0x388c47d8841082e 0x3543db80eb1dda 0x5cc2a187751ac6) (w 0x3b3c0e1817e81ab 0x3b2441d87f1174a 0x5241a582051e86 0x1a0c211849081d7)))) (q (q (q (w 0x211c50586cb144e 0x70e52a86050b9e 0x1e4a20bc08116e9 0x22345d286f911fa) (w 0x105c51384230a96 0x14ea248c6b90596 0x1ddc28985cd036e 0x6447ed8a12836f)) (q (w 0x1b46703853b0216 0x96c04e86cb05a5 0x20f4406833903c6 0x1534356888f11ae) (w 0x1b4438785050f0e 0xf4c1ef81c3036e 0x3ac49e814905ee 0x316465586050752))) (q (q (w 0xe0c4af81ff06e2 0x151a368c9af12ee 0x381c29d82870216 0x1e2c38145478a72) (w 0x1cac322868710b2 0x1c3c2828d9f149a 0x108c2a58ba50a8e 0xb1c0e18417144e)) (q (w 0xbdc1e98cab0da2 0x7fc0a485430252 0x26bc177838312be 0xea4075893d14aa) (w 0x3545998a690c0a 0x5fa075c97702e6 0xd2c10780f30aa6 0x26ba2a3c2f7027a))))) (q (q (q (q (w 0x151c49e85538b56 0x1814599838312be 0x3540b980eb14d2 0x289c02c8c4881d7) (w 0x8b40798fa3050e 0x4ac4af8977127a 0x9fc01885408da3 0x62c0c388e70386)) (q (w 0x2d2c09586d102ea 0x29541e98cc304ca 0x31641c0898f1956 0xe0c4af81ff06e2) (w 0x2a7451141c392ee 0x1fc459d8a850a9a 0x1e1473146d18fe6 0xdc462c8cab108e))) (q (q (w 0x29a40e189ae8df3 0x99417f8b4a8387 0x316465582ff876a 0x1b440bf470386e2) (w 0x70c38189ae8da3 0x3540b980eb13c2 0x13540db88d681d7 0x1b947978c3f0f0a)) (q (w 0x150c09489af0dbe 0xdc462c83830702 0x2782094ccab0d8a 0x16ac485893d0a8e) (w 0xe0c4af8129135e 0x3ac53486051666 0x1b42075c0d502e6 0x4a61ac813701e6)))) (q (q (q (w 0x17c43c28e6319a9 0x389c1f741b78bd6 0x6dc29d85410a2a 0xc54071823b1712) (w 0xd340a484c5062e 0x3c04390832505ee 0xcfa0dbc97b0a86 0x345c29e87090e2e)) (q (w 0x5440c5818704fe 0x263c132815b1696 0x25040db89e51986 0x32ac4b181ff0252) (w 0x150c78083830702 0x2a4a0dbc2ef12f6 0x26ca0e1c34d1f92 0x1eac0b98a59036e))) (q (q (w 0x1b7c3538808836f 0x1b144d9870397ba 0xe041b88cab18b2 0x6de0db87ab061e) (w 0x2d2c0b08f2b10e5 0x2fec4f28b3104ca 0x32ac4b183b9041e 0xbbc4a083830702)) (q (w 0x6dc3c5c9b30b56 0x2ccc0b980eb0f56 0x1ebc4fc40eb81aa 0x1eac4fe41b794d2) (w 0x6de0db880f8f6e 0x2f9206ac0d501d6 0x1cac322868707e6 0x293434e84f50a7e))))))) (q (q (q (q (q (q (w 0x2b4c55189170e12 0x1be411581931b76 0x2b0c7ea842307b2 0x257c0108633127a) (w 0x27842a184410706 0x3ae47d8a551f32 0x358c7ff8ef31955 0x25dc07589ae8c67)) (q (w 0x3ae06a81730c66 0x24dc48f81490989 0x2772120c2410d26 0x14fc071824109c6) (w 0x1b9438485fd08de 0x36ec3cf86271b36 0x150c6558a770d92 0x16c41b88c590702))) (q (q (w 0x8ac1ef42418a86 0x1b243728e930a06 0xdc46558a7718b2 0x9046b185a50702) (w 0x210c49d424191f6 0x214c779861b001e 0x16ac1de8e391956 0x9042388d630706)) (q (w 0x3e06a817301d6 0x3ae0a48c851525 0x330c132898f14c1 0xe0465580eb13ca) (w 0x169451586890846 0x9064bd85431e02 0x8141c1812912c5 0x25ec4d982411282)))) (q (q (q (w 0x296459985431e02 0x1eac06a81730f16 0x3c4d94241801e 0x9041878aab0f56) (w 0xc5c00e803e8483 0x1bb437e8149062a 0x27dc537854b0e02 0x23643e98a851162)) (q (w 0x2a8201fc42311c6 0x11c61d48149177a 0x8a262cad71985 0x29407e83fd00be) (w 0x1f943e4808f047a 0x6a40d28489189e 0x8c2778f6e8047 0x8c5ad8a4c8047))) (q (q (w 0x28442488c410d76 0x218454282b914b6 0x2e9447e888b116a 0x223c40681e303be) (w 0x7fc30284230a96 0x8e177838312be 0x1a9c1ef82cf0dbd 0x1a1c56c8a4d032a)) (q (w 0xce412d825f0046 0x5242a5888f107a 0x13144f082f70752 0xbbc30283711956) (w 0x26bc0108ac10846 0x9947d1822c8047 0x257c2a389e11986 0x16c449e83831956))))) (q (q (q (q (w 0x18142a189af0046 0x1c0c4d7402392ee 0xdc46558c590d8a 0x8c52a830f0702) (w 0x154c011cb3314d2 0x278417f89ae80bf 0x32ac4af8c590a8e 0x17c49e838306e2)) (q (w 0x90453486050046 0x3540b9800f1666 0x8e1b38e9c801f 0x2b4c3e6864b071a) (w 0x3cd40cc85eb0a26 0x1a2407589cf0716 0xc3c2a189f30846 0x70a02fc96b1ac6))) (q (q (w 0xe5c4f889cf0d16 0x17c776821f013e 0x11bc6df405f92d6 0x1b2462586e519ce) (w 0x38c2fa8ba105be 0x81409486d1129a 0x27ac4948359026e 0x844cd805f15ea)) (q (w 0x25ac3038d630e6a 0xfdc2ff901280bf 0x11743208545003a 0xccc3f783150d26) (w 0x20f43e98bc5113a 0x236447089f10422 0x1d74332890f11c6 0x1a2438384e909f6)))) (q (q (q (w 0x2bd45c286e30846 0x24a436382ab055e 0x14c4357884319ce 0xa644a685cf0bd6) (w 0xbdc1a68ba11d9a 0x3bcc1cb83c313e6 0x21042f08e231f0a 0x279c6b1805f03a6)) (q (w 0x1cd439087b713ea 0x35418781730042 0x7600781b70eea 0xd240a48bbd11d1) (w 0x8c14c405f85ee 0x144c56987cd0c96 0x3cd41e587fd0bd6 0x17c4f087510716))) (q (q (w 0xc3c2a18a550846 0x26ba011c97713f2 0x17c1e6841d0f5a 0x1d344bb89f9064a) (w 0x3bb41b283611dda 0x319c05d82da811f 0xf545b584971046 0x1fc441487bf1016)) (q (w 0x3b24215883b1092 0xbdc1ce805f1542 0x2b4c4f082b9149a 0x257c2fa838b1742) (w 0x1b442fc80e701ee 0x8c5618415026e 0x840478a551c7e 0x8244bb89f91422)))))) (q (q (q (q (q (w 0x8e4fc89770c0e 0x3b3414c83690f71 0x342047c7750f9a 0x51c14c409f87fa) (w 0x211c3638e390786 0x358c7ff8ef3011e 0x3c0db801d0046 0x78a007c17301aa)) (q (w 0x236404e875d064e 0x223c54282d3101a 0x108c76c854b04b6 0x1b9200ec1490e6a) (w 0x38c29f802388de 0x26f449283531dae 0x30e40ab801d158a 0x26d4569828d0292))) (q (q (w 0x1b2438487510c4e 0xa6430381ff1b76 0x25244e28a7718b2 0xdf41c0837112ce) (w 0xe0c39a80210efe 0x1f72047c54311f6 0x1d744cb83530f42 0xfcc3288a7911b6)) (q (w 0x30e40ab86450d3a 0x2b4c1468aa30a72 0x366c3138709136a 0xa6453b86c91b76) (w 0xe041b889c518b2 0x2ee47d877f06fa 0x2ea068c0e31dad 0x5cc04785430e6a)))) (q (q (q (w 0x2732047c7ab001e 0x3c04780bb86fa 0xd4c068408f8f56 0x11bc494853f01a3) (w 0x24a206ac9eb15ea 0x354563853b01a2 0x189c00e87090dca 0x1cd401085431812)) (q (w 0x1a1438e86c90292 0x2e344b5899b05be 0x20f45428ec6803b 0x1cd43ae88e311b2) (w 0x1afc04f865081a3 0x2a8c26981a50d3a 0x203434181e303be 0x97c4478897114a))) (q (q (w 0x3b642a5888d1ae6 0x5240ff86070846 0x30144f5409f8c8a 0x3441a98ff5013e) (w 0xb7c00e8397058e 0x1dfc38e86851336 0x25340ff860713ce 0xae44b581490712)) (q (w 0x764db8b8d0d92 0x150c31382df1335 0xb0c36f409f8d92 0x27c475c86a7013e) (w 0x2e34364877f003a 0x2bd4563401d936e 0x1d740bf868b1fea 0x3fd204fc71d136e))))) (q (q (q (q (w 0xd4c75484110102 0x77c32081c1013e 0x1fe4406889711b2 0x13a42a5888f150a) (w 0x1e1420e84db0e26 0x2814797867d0dca 0xb0c16389f11336 0x3bb47118155072e)) (q (w 0x1b2400e89f30e9a 0x150c3bf8375171a 0x1dd41c387350042 0xe244a681ff0c0e) (w 0x764b58149136e 0xe1c00e84f7139d 0x5cc04789b7036e 0x763d587b7001e))) (q (q (w 0x228c14c861b1de5 0x38e41be838106e2 0x1d72047cd63077a 0x2ea04fc6eb1e4a) (w 0x743d5800f011e 0x358c4208fd8811f 0x7404789b7036e 0x35d200ec00f0f6e)) (q (w 0x2b1c2f4853f0b4a 0x8c2d8408f8236 0x38c011c53f0a76 0xd3c76487f10406) (w 0x2b4c551808f127a 0x302431387090e16 0x27844bb839d0a86 0x1b241ba8b2f110a)))) (q (q (q (w 0x35d206ac9c9171a 0x23c2d2831f1ef2 0x3ae08d8ac70a7e 0x17a4509806d1fd9) (w 0x2a8c07587170a2a 0x35541ba8b2f171a 0x379451340eb9392 0x3fe444b84f9150a)) (q (w 0x7fc30388470d06 0xdd4597838912be 0x245c0318a2681fb 0x144c1808a948253) (w 0x1fc410180e30046 0x3ac49e834f1d92 0x5246b1854301fa 0x2cbc44289e1073a))) (q (q (w 0x35416386c906ea 0x25dc30389f9135e 0xa02075c9c9171a 0x1c4c04780230642) (w 0x28140a08c7f0f0a 0xb1c0758a5502aa 0x2e3459786c901aa 0x25dc303854306ea)) (q (w 0x26bc4fc89c9070e 0x3c4e4817306fa 0xa4c1e84023803a 0xdf40db408f8522) (w 0x744e4802301ab 0x358c07f4023801e 0x8c007801d1392 0x3c00e89c901aa)))))))) (q (q (q (q (q (q (q (w 0xe0453b8dba801f 0x1b8a011c745003b 0x3a06ac6af0556 0x151c49140eb96a2) (w 0x1bdc59e40fd928e 0x151a07fc6d102fe 0xee41ef41478e86 0x4ac76c415598b2)) (q (w 0x55e19f834104b6 0x1d0c2a18c1b01f9 0x265c7738db50706 0x3f6075800f02e6) (w 0x27c20cccbf31365 0x29620e0ca510f5e 0x27920e1c9f30f5e 0x6120efc9cf0f5e))) (q (q (w 0x3f40cc42039402 0x37644db40fd81d6 0xbdc09e8ee88333 0x87e4f289411456) (w 0xe9c1d18df10629 0x52c0a1883d173e 0x27dc76c88b91052 0x24e4561868710f6)) (q (w 0xbdc302872b0042 0x16dc60387591d96 0x1d9c2d38bbb172a 0x1fc470789528483) (w 0xa3609e8d771db2 0x61411180631219 0x3b6407987f1066e 0x27544a5868713ee)))) (q (q (q (w 0x87c3028241051a 0x1d9c2d38d951776 0x30bc0fc825b0706 0x2b8449a424185de) (w 0xa364ed8a2114a2 0xb0e4f2834b1281 0x1a742318bff0ca5 0x32ac48182c109ea)) (q (w 0x22940a4891f0446 0x108c4fb8ed910b6 0x847658ac30d0e 0x96c3b385a70eb2) (w 0xbfe32282ef185e 0x5dc11184f51219 0x21ec76c88b7066e 0xd2c4ea86870846))) (q (q (w 0x904161860505fe 0x96c617828d0e56 0xbbc6ca8bbb1bae 0x197a0bbc7670b4e) (w 0x1a9c55b82418a62 0xbfe6bb8ae2851b 0x4f41a5860501e6 0x267c49b8a5912b6)) (q (w 0xe0c2d38b9502ee 0x375c61781f904b6 0x1d843b38707051a 0x4f476c417785de) (w 0x234c4de89250c0a 0x5dc4e189cd136a 0x1c1c1468dd704b6 0x36543b387610b4e))))) (q (q (q (q (w 0x3da20bbcbbb05de 0x3d0c70884970732 0x18441e87f90fa6 0xbdc2a58a7b111e) (w 0xc06211813d042e 0x3cc2e9882b1c21 0xc7e60a8462862b 0x96410d80ab1bf1)) (q (w 0x16403182831236 0x2e8414882df063e 0x18d4780831512c6 0x96c12f825d0602) (w 0x28ac10f86870846 0x298c0e08c070a86 0x4f44fe82170586 0x5dc0ef8ee71282))) (q (q (w 0x3c07e8bbb02e6 0x38c07f421f81d6 0x151c4b14301966a 0x4f410b87430602) (w 0x3cc41a8e108603 0x312c66a431585ee 0x258c5d08b3f05be 0xc042fe8f01062a)) (q (w 0x168c5c187091612 0x2504161813d043e 0x2eec0ef854313fa 0x5dc0e0872b1dce) (w 0x3ac0b9800f01fa 0x223c3c68f62843f 0x1a1c2118b99111a 0xc0609e86050c8a)))) (q (q (q (w 0x18143a185471299 0x99c0388282864f 0xa4416f886f04b2 0x17d45d0866d1c0e) (w 0x27ac3af8709064e 0x1ebc4948301157a 0x1d6401081c1043e 0x2eec0b9817703be)) (q (w 0x3c07e8ee701d6 0x13647b58c788383 0x1b7c373896309fe 0x246c70882f101e6) (w 0x29ec44780630ff2 0x4f410b86a70a96 0xa0e3768c5e843f 0x4f407983151c22))) (q (q (w 0x2cfc2098c9a8603 0xc044b185f50802 0x108c10f85fd1e02 0x3e4c5c1421f8a86) (w 0x87c5154301881a 0x87e4fe89410586 0xc9e4a68bf51c1d 0x367c64d87770825)) (q (w 0xc9c2fa840106c3 0x108c5cc888f0ff2 0x24a44f58be7027a 0x1a9c180821f0f5e) (w 0x5cc0bb81df0382 0x3f477380eb1776 0x2e540e141c1801e 0x3ac0b981770382)))))) (q (q (q (q (q (w 0x5dc0cc800f01fa 0x3ac007817301fa 0xcd437e83c081d7 0xbb448d40fd97fa) (w 0x18d418f4177850e 0x40c38080fc8333 0x40e2f88cd481fb 0x3a0ccc19914f5)) (q (w 0x3ac0078d5f151e 0xa1c12d80fc8383 0x164031891b05e2 0x1a1c4fe834f0332) (w 0x294409e8423041e 0x296451589631282 0x1ebc5eb41999e2e 0x1c1c146837d0332))) (q (q (w 0x2d443b387610b6e 0xe240b98bbb1dce 0x7040758d95172a 0x31647f9400f801e) (w 0x38e2075c3711956 0x398c6554173877a 0x15f4497419985de 0x184c23841c18b02)) (q (w 0x3fe09b80fe8387 0x15a07ec13d01f9 0xe5c7f340578152 0x4f446c85d5188a) (w 0x77e06b81228153 0x189210fcc331e85 0x181c01f428d801e 0x15dc50185ab12de)))) (q (q (q (w 0x23ec518837d137e 0x2dca01fc00f0042 0x24c409e80a90bfa 0xfa443d82bd007e) (w 0x2a4c46c8a851162 0x26fc3458735069a 0x108c2bb828d06fa 0x1edc4f688fb1462)) (q (w 0x3c01087ab1472 0xfc7cc89d6807f 0x1edc4f687ab1472 0x28d201fc00f0042) (w 0x52476c43018046 0x16ac6eb896f04b6 0x28e42d686052062 0x2e5418087671462))) (q (q (w 0x15dc2a183d305de 0x28d41468bbb13ae 0x8450e8a2f007e 0x2d4451c4301801e) (w 0xc044f687af064f 0x2874517803f146a 0x371a01fc021001e 0xbbc6eb43018e02)) (q (w 0x2ad41778b20871b 0x1edc3d589ed1472 0x28d21d3c64d0efe 0x8400783a71302) (w 0x152a01fc28d007e 0x23640548a850bfa 0x181c31140a9827a 0xdf44df85ab12de))))) (q (q (q (q (w 0x841468f9913ae 0xf0647187d3001e 0x24c41c18f2d1b51 0xbdc3428a930782) (w 0x26fc4eb8a31069a 0x28e41be8f9911f6 0x1cd42bc87ab13d2 0x840078a2f146a)) (q (w 0x3cc1c189548783 0x35dc0fc87f102fe 0xe341a5825b185e 0x18141779031137e) (w 0x15b44eb813d1472 0x1d9c5dd893116a2 0x8401f83c1184e 0xe361e9828d001e))) (q (q (w 0x1d843b387070995 0xfc1c683a7146a 0xfe146800f0042 0x1ebc146c3271469) (w 0x3c01f89ed0f6e 0xb8c655400f8042 0xc462d28310807f 0x1c341c0837d1eb5)) (q (w 0x3fc2193c6a71b3e 0x169429c438d841e 0x169471943a7881a 0x50e0a18c188783) (w 0xf0e34783e914a5 0x21ec3f482bd1b01 0x21ca1e1c3c307d2 0x4f470743cb8232)))) (q (q (q (w 0x3dc07387c8879b 0xff6206847a87d3 0x2dd218cc1610631 0x12c432f44018582) (w 0x19ac2a54411896a 0x27c2238ca851aee 0x197a248c9f30d0a 0x104c003800b07e2)) (q (w 0x23344c884d9001a 0x1a9c1778e7b0dbe 0x131600383ee892f 0x132e52c86891455) (w 0x2f8a0b3c16707e1 0x12423b44e38a26 0x200c4a044f78902 0x4f41a9817e8a8b))) (q (q (w 0x3cc76b45478b02 0x50c6bd455386b2 0xe64266881b0f8e 0x15f6090889e899b) (w 0x1a2d3c10b2021 0x34ea2e9c4f909fa 0x10ac2a545e180c2 0x143c753413b8276)) (q (w 0x17e628a80e08bd3 0x188e13687551ec9 0x2612312c577144d 0xa5414c462782be) (w 0x1dec3be8aef0cf6 0x1b0447a8f530e1a 0x10d43404633876e 0x27d47cc8a5e8c6b))))))) (q (q (q (q (q (q (w 0x298c4ef87b70f62 0x296c5dd89de8c9b 0x1eac52d464d8c9a 0x19963ab87608ca3) (w 0x1942335cd010eb9 0x76c0bf46518cca 0x1a641f541d583aa 0x28fc328864c83b7)) (q (w 0x2e04293464d93be 0x161c07d817e8ca3 0x19b607b87c08ccb 0x3942341c4ad0121) (w 0x184c6ed468f8e7a 0xdb462c46138e7a 0x1b465e387828d77 0x1c940808e171959))) (q (q (w 0x1be61638c7c8dd7 0x249a37ec1351dad 0x273a381c359069a 0xd1a3c5c35b06a6) (w 0x3c4d247a180aa 0x1ee607980fe8f5b 0x1f961ec8b4b1955 0x2167958085050d)) (q (w 0xc4a3f7c3f91a19 0x5fc3f98b3b0d2a 0x1a9c51d469586b2 0x200e01089a48ffb) (w 0x1d5c76e48439346 0x2904010886c9093 0x21667018b9e90a7 0xcba433c74f1709)))) (q (q (q (w 0x163476b432f9e4e 0x21b63828cd28b1b 0x1e9c533487b8f0e 0x138a44fc00f110b) (w 0x103433344e38bda 0x22de2ac84469147 0x1b36366843b1d61 0x22e60b6816507d5)) (q (w 0x233e0c1801502fd 0x1d0c12f842b01f9 0x234e2c98cc48857 0x2bf2472c3810771) (w 0x1547c448e9876a 0x1c5c70a48fd9942 0x94c6478c0e91ff 0xd400c83e684a7))) (q (q (w 0x5fc0c285250a4e 0x276401089d69203 0x242e37b8da69207 0x35bc6e385bb0785) (w 0x131c53c8a851162 0x60c18f87f30fe2 0x1914334857f14f6 0x5c2263c4230d0e)) (q (w 0xbdc10f417181ae 0x3adc03b88ea843f 0x16ee318826d050a 0x2cec5428ab11b8d) (w 0x3cc2a487f30fe2 0x30022a4c3550afe 0x15bc2f388eb8a0e 0x2476177827e921b))))) (q (q (q (q (w 0x167c23b8c6303b5 0x76e21a87530472 0x370248fc00f1381 0x372c2b349258d4e) (w 0x14443ab815f1496 0x108422e49278b36 0x2fe249bc4c9126b 0x3df249cc71f0b0a)) (q (w 0x109c33b493b81de 0x15aa33bc74104be 0x1e7c38786c7088a 0x2a7a4a4c74f0f3a) (w 0x30ec410494b869a 0x8fc3958b3b14f2 0x256e17b8e4692b3 0x3a5a4aec2050cc9))) (q (q (w 0x1bec2a749678606 0x1c9453346f18de2 0x3c533496d8042 0xa441dd839092e7) (w 0x46429e439186ca 0x327c0288c8692eb 0x39c3df49858606 0x15d407d80fe930f)) (q (w 0x279417b8e0081ff 0x842ed8a6a9323 0x29e45748522932f 0x28e24cfc72915da) (w 0x311c48d49ab9dce 0x38440be89fd00c6 0x26d6107813d0fee 0xfde32a83f70785)))) (q (q (q (w 0x143478089b5115a 0x32942a584d10dda 0x286454288b1188a 0x108c34386450cd2) (w 0x2e2a4daca47027a 0x246c176828704ce 0x5f44fe805900c6 0x29444da87f11c22)) (q (w 0x4f42d18a2b0ada 0x26f61078599148e 0x22340428c471e01 0xb745ea86b90596) (w 0x19142b68b8b06fa 0x291c2118a510d0e 0x2162d18a2b0b32 0x27f470889b50fe1))) (q (q (w 0x29442b689bd010a 0x250409e85a31456 0x36e2042c599148e 0x2144b183891a52) (w 0x3c044464085939a 0x246c3728c470d72 0x291c21184e909ea 0x3f412d8ad8936b)) (q (w 0x1a1c2b6805902f2 0x291c211873f14a2 0xa5c2d18a2b0b32 0x14341fb41799716) (w 0x32942a58d6d0dda 0x216c53c8a851162 0x26d40bc846310ba 0x28644fe8b8b05ba)))))) (q (q (q (q (q (w 0x1914334856d139a 0x108c39f8a510d0e 0x291c09e85a31456 0x22c41e141798b32) (w 0x13ac27787f10bfe 0x19a418f818314f6 0x246a18fc4230d0e 0xc7c02c80631c96)) (q (w 0x85c1a780fd04b6 0x286409e808502f2 0x2944343856d1282 0x166452384230e7e) (w 0x21651c85a31456 0x2920bcc3190789 0x17403182610d66 0x9840678696814b))) (q (q (w 0x218401d817d0bc2 0x78c26980a50ff2 0x222c1cb82bd101a 0x55c76c888d111e) (w 0x3c04102813714fe 0x1d2c181817912f6 0x1a1c211808513ca 0x27344a08a190c8a)) (q (w 0x168c515856d14a2 0x2ed451c8599148e 0x92c12482430ece 0x29a44d589cd0476) (w 0xaa4158897e8077 0xec4d940858522 0x296018876c8077 0x4f45c7882b0305)))) (q (q (q (w 0x55e1708c5a819f 0x5e600787b514d5 0x53c0cf85a70335 0x9867738a68829f) (w 0x17412f85b50305 0x60c14180ce8633 0x246a18fc13d0696 0x8544fe89630f7a)) (q (w 0xee21e2c217041e 0x88c17683df055e 0x18c18f902287ef 0x108c2bf83f71236) (w 0x2d8c52c8a2b148e 0xf1411d8b951b2a 0x2d8c0bc8a46863f 0xc7e4a0831f13fa))) (q (q (w 0x21ca1c6c57b0719 0x33520b4c16302d2 0xc7c53443c58c32 0x28e401d82611366) (w 0x2d8c0078a46863f 0x96c0bb44d394d2 0x29f45e1805900c6 0x2964211897b1e02)) (q (w 0x3654515857f172a 0x1d2c4f282c3148e 0x5de4a08b630ec2 0x2f42277c3a51dfd) (w 0x29a42698a6b02ee 0xec18f82611366 0xc2414c403b9472 0x4d47a7417790d6))))) (q (q (q (q (w 0x986079835915f2 0x26ca18fc75710d5 0x169e4e684d38496 0x29ac4c9863f0205) (w 0x253c20685970f62 0x169e1ac85a68207 0x40e51c81030075 0x1a9c0ccc19906c1)) (q (w 0x1d640db87b114d6 0x1ec424b8a6a86c3 0xd8429981b7092f 0xb43ac82af04aa) (w 0x40c01d8a3909a6 0x166c24b89b286c3 0x1d6451c8103036e 0x13842b044d38076))) (q (q (w 0x952299c7530cf6 0x21424b8a6b06fa 0xec3ac81b70f62 0x144429e80310206) (w 0x196c2998a3906c2 0x28e428883610a7a 0x14ce3d8803a892f 0x125c26e84d50db9)) (q (w 0x14cc53585eb0826 0x144429e853b0cba 0x26ca24bca3906c2 0x66419345b585e2) (w 0x258a0ccc759036e 0xdf41c189cd1ea2 0x1ec40cc8a6a864f 0x125c01d865d0a62)))) (q (q (q (w 0x1a9c76f41999472 0x17862658f950a63 0x39ea298c5310075 0x196e32081b709d2) (w 0xee466a80b103dd 0x27f42f68c5b0392 0x81410b896312f6 0x60a058c1f9041e)) (q (w 0x19b20e4c05d007a 0x72475d8af901ce 0x1afc46588c5102e 0x107433a8671057a) (w 0x196c2fe8d6d0ad6 0x1f4c458889d0162 0x238c46c88e10ff2 0x92c12389cd1d8a))) (q (q (w 0x14443ac823b1432 0x26cc2e785a70b2a 0x1c1c3218a590e62 0x28ac298865f1f2a) (w 0x6641b08d110bc2 0xec08184d31282 0x17c476f40b19472 0x6641b08d110162)) (q (w 0x29a058ca390076 0x2e3c4f240a782ca 0x3b1447187d3014e 0x92c12689cd0e42) (w 0x8ec39986891366 0x169c0818a2b0b2a 0x2c401d84d31282 0x1c643bc8ede8207))))))))) (q (q (q (q (q (q (q (q (w 0x1a044398bdd01be 0x144412682471e6e 0x15642ad8a390076 0x296432484970162) (w 0x1a058c9b30206 0x1d7206fc5f30bda 0x38bc4a0859306a6 0x10bc2b3875713ca)) (q (w 0x4443988a510e3a 0x38443941039602 0x158c2b284370e16 0x14ec0ccc5c30b8e) (w 0x29e446d81031a96 0x296408886450caa 0x144411d8b01080e 0xc41f98a510e3a))) (q (q (w 0x40e01885111a86 0x3b7a1b0c0311a85 0x164c3ae44978bd6 0x191432a8a7911b6) (w 0x1c7411d8a590222 0x9ec31444d394a2 0x21d426b84e108fe 0x125c6938d4b09a6)) (q (w 0xd4c1b084070a76 0x3b4c4f28f031282 0xfcc28881031172 0x96c34041038062) (w 0x190c32287e114b2 0x20f453c86550dfe 0xd4c3ae88e311b6 0x15644f28f0312f6)))) (q (q (q (w 0x1c7445c81690ab6 0x21ca1b0c56d07e6 0xaec21f8eff019a 0x33442b588cf0392) (w 0x18ac10281350fc2 0x29643a98a1912f6 0x1b8433c82868393 0x107423080590b6a)) (q (w 0xaee4a08c9d1236 0x7a606281e90195 0xbc40f4827b0d01 0x1d4c0e482bb0ad6) (w 0x190c322891b14b2 0x2f1432a8c9d0dfe 0x238441e87f914f2 0xd4c3ae88e311b6))) (q (q (w 0x1c74288823b0e6e 0x7264a0803107e6 0x2964398864519f1 0x32e40db41e98e3a) (w 0x1d6411d81e904da 0x273215dc3f314a2 0x26b21e7c359079e 0x18ac2b58497887e)) (q (w 0x1d5c1e781e90576 0x12c41b081c913ca 0x35d4245848f097a 0x25045158a1b0832) (w 0x40c2b6859b0b2e 0xfcc52885110476 0x386c4f241038062 0x27344a0896304c2))))) (q (q (q (q (w 0x355c085810d01b6 0x1d4c2b3843f10e6 0x14d401885110476 0x7a20e4c97b0206) (w 0x8ec0e481e98222 0x38020e4c3f314a2 0x96c2c9854516ba 0x1d5c2b3841d0cea)) (q (w 0x40c29a80e30a22 0x22c43988a391366 0x29643228655114a 0x294438e83f30476) (w 0x1512130c03b0162 0x2c44d981030b26 0x264215dca390076 0x8ec52c82610c8a))) (q (q (w 0x40c07183f314a2 0x28e401d80b11366 0x42c4a042618576 0x159c21f859310e6) (w 0xaee29a85110ea6 0x98615d811104c1 0x26cc08180310392 0x72651c803b0162)) (q (w 0x244415dc2af04b1 0x40c29b80311282 0x28e401d80b11366 0x27343ab8c9886c3) (w 0xd6c1ac89e513fa 0x7241b083cf86a6 0x27f20e4c03b1366 0x15140a783570442)))) (q (q (q (w 0x53e51c83cf1282 0x39ea0f4c1e914a1 0x7a468e84190962 0x53c130436187e6) (w 0x2c408185350392 0xec4d980311472 0x35d41b081b684c3 0x53c13081e91a3a)) (q (w 0xfcc3ac823b0392 0x26cc08185350062 0x53e51c803b0162 0x98c34286451c01) (w 0x206c54488130fc2 0xe841d288290536 0x2da457c82f704b2 0x7261a9823b061e))) (q (q (w 0x294438e85931dad 0x18a20f4c10301c6 0x444143847f0db2 0x258c0fd81e91436) (w 0x1140e489cd023e 0xd4c019805300a2 0x3c0c4a0897b10e6 0x3b4c0b480d713ca)) (q (w 0x14d40a7812b1172 0xfcc018810301c6 0x294401d8a3914c6 0x2c4a081c9b30162) (w 0x21cc31a85c301ae 0x9c022827b19aa 0x11dc23e84f909fa 0x1d4c68e843510ea)))))) (q (q (q (q (q (w 0x53e50d81110b2e 0x4ac07181990a81 0x164c10a8d030cd6 0x13e427e8f0319aa) (w 0x5a6288847716ee 0x66614886d31e29 0x11ac0cc8d5d04b1 0x246c4398169086a)) (q (w 0x20403f80711282 0x1c742888059004e 0x3b7a0b4c14f14a2 0x10bc27e8cd50c7e) (w 0x40c0b4847d0902 0x28e401d80b11366 0x666022828682d3 0x1d4c21f826f0ace))) (q (q (w 0x8ec18980ba8393 0x1d7447187d301c6 0x40c0a78a510e3a 0x28e401d80b11366) (w 0x29ac29e858f036e 0x28ac28887590a66 0x28e401d810302d2 0x29c7208cd48177)) (q (w 0x14f429c802d0be2 0x27f20b4c5110c7e 0x26b20f4c16917b6 0xbbc0e48f2b014e) (w 0x3c0c398826d03d2 0x40c28880bb0e5e 0x2ee51c803b1366 0x3c0c39884970fd9)))) (q (q (q (w 0x72412286468393 0x7267818731101e 0x203c4c7812f1d55 0x7242ac80a7048a) (w 0x4be781873104da 0xc9a0e4c30f0575 0x8ec3ae88e30fa6 0x4bc3d881b714d6)) (q (w 0x2ec2b6859b1282 0x53c528871d0eb2 0xec05889b30206 0x32444e640b19472) (w 0x2ee1a9834d1282 0x1d5c2cd81691dbd 0x2732097c0bb13ca 0xd6c1ac89fd1932))) (q (q (w 0x27943ab812f1282 0x26cc08180b10176 0x3572058c03b1472 0x145429e40bb8a2a) (w 0x291c0078ede8207 0xa0201dc03b0162 0x309c53440b185de 0x4be2c185851456)) (q (w 0x21cc0a7c40f12e9 0x34bc31388d10616 0x2acc1e541698a22 0x57c0b480811c5e) (w 0xf120b4c5111a5e 0xc4459b823109f2 0x38bc21b849b022a 0x2acc76988731ef6))))) (q (q (q (q (w 0x38dc73f41e98102 0xbc40f48003081e 0x204142828905de 0x28ac52389b302d2) (w 0x164c2c785791282 0x28e401d8b7b14d2 0x4bc4a041698ada 0x25ea097c1690b0e)) (q (w 0x17b429d41698c32 0xb406d83ec83d3 0x98e3588f7284c3 0x17ea15dc1530acd) (w 0x1a188c48b092a 0x2da193cd27085e 0xb3c14c436185a2 0xf2e00789ca878b))) (q (q (w 0xf2e1e58df51381 0xf121e7c0030245 0xd9437386e5056a 0x27243d383ca878b) (w 0x36b2247c9c9168e 0x125e30287250ade 0x114225ec3bb1ac1 0x89c7d944518c42)) (q (w 0x2f241718c5a89a7 0x14ce0ab8c6e8a63 0x190229ac41d1449 0x13f46d244c98992) (w 0x15942e487188a6f 0x3e522a2c0d701b6 0x3a6c22245598d52 0x1d5c2b5455b9b12)))) (q (q (q (w 0x13941b045a782d6 0x18402e87c086c3 0x14442cd856089cb 0x17861268b7e8b6b) (w 0x26dc313c74f0039 0x247c3d587b7139a 0x167c3ab8db68c6b 0x328447e84428cab)) (q (w 0x196e3a88d368887 0x2a0a2dac7530b69 0x19b626c84d5152a 0x1d242cc85110ac1) (w 0x19e619385628ceb 0x371233dcd1708f9 0x122c715469780f2 0x1b862808e648d67))) (q (q (w 0x1bfe363861d10cd 0x1dfc1e586351391 0x1db63a78d368c6b 0xd0a21fc43f1c51) (w 0x1de63ab830b02ca 0xff6038843307f9 0x103428a810d0a7d 0x1fb608c8cb48f7b)) (q (w 0x203e11582f30195 0x395c24e80d707d9 0x241e7449d8cea 0x14e406c85cc879f) (w 0x19d610a8e6081b3 0x1e7476682cf1709 0x2c745b348138eea 0x22965c08bac902f))))))) (q (q (q (q (q (q (w 0x2bb445087d30202 0x360c29d48cb9132 0x103c45c8d1c91a3 0x24461108efa9173) (w 0x19ea48fc0f7130d 0x8e62cf8239086a 0x23b233dc1591571 0x255a476c3650556)) (q (w 0xf0a4bac93301e6 0x1f472543c38cd2 0x261e28b8baa92ff 0x290c0e08595143d) (w 0x8449941c19536 0x2d3477a49919262 0x104e209865e9357 0x26b651a80211485))) (q (q (w 0x14f429c85ed079d 0x464249453d8a26 0xc2459c41198216 0x15f6087857c936b) (w 0x2de24dbc4071c99 0x9a41c249bd81e6 0x3bc480c88f90cfa 0x50247cc6490496)) (q (w 0xcd20a0c70d0efa 0x25b24dfc33315ca 0x15e4312496d8e3e 0x1a0e15386828c4b) (w 0x5e245bc053116d 0x5d40e041798f5e 0x15f608d857c8383 0x94a4e0c7431781)))) (q (q (q (w 0x5ac47442538242 0xaee28c82ba91d3 0x1fba336c61d0cd9 0x1d4431947ef8e52) (w 0xf1647683c48c67 0x244a33ac5910ce9 0xd2c1e649138522 0x87e1a5821e879b)) (q (w 0x27a4cfc3f9133d 0xd5418a409f8e82 0x3f639f80fc862b 0xbfa2a9c7210aa5) (w 0x1c7c2c642ff827a 0x243607a890c8b1b 0xc62067c34b019d 0x3cc34a41398272))) (q (q (w 0x133639f84cc8633 0x1a56514868914ad 0x270e52b8685149d 0xeb44c785bd1ddd) (w 0x272a311c26d0c46 0x2c24e2c93f01f6 0x3774125836d17ba 0x1e944f149c78c92)) (q (w 0x15662048558939b 0x2be2058c24b0161 0x1ecc49f4235846a 0x3a2c12590168f67) (w 0x1b5c14449db8c92 0x276c47c86610052 0x271c3248e8b0496 0xfbc42488948053))))) (q (q (q (q (w 0x1c9c18b46d787da 0x2aba424c2f70696 0x43474048958e4e 0x271e0078a3c91f3) (w 0x2d2c4edcfc50531 0xc244ed49dd80ca 0xc244ee49db8e2a 0x3c4b049dd8682)) (q (w 0x21845c8846093bf 0x25e469c8d2288c3 0x17f4302860714d6 0x1bbc04f8baf0d72) (w 0x85448c49e98dda 0x16403f818313ef 0x272c48f8af89403 0x233c107896106f6))) (q (q (w 0x21141a98a150f7e 0x2072501c3d30756 0x21142a7884f0cde 0xcac50183ab0a1e) (w 0x9742bd813d0e7e 0x3e7c4e543ab87a6 0x238c2fe883d12b6 0xd4c39b875d01a2)) (q (w 0x181453583bd027a 0x19be1a9813d01a2 0xeae2ff86070755 0x173c32b8e5f149d) (w 0x1f6c0c784f30c82 0x3b5c68188cf01c6 0x143421182051452 0x15345b98a030a0a)))) (q (q (q (w 0x285452f83ab1382 0x10ac09e80e9146e 0x29e447187d304ba 0x227446c8a8511b6) (w 0xd4c39b875d11c2 0x2c44e543ab8f56 0x1a92282c7210e36 0x19143298fdf094e)) (q (w 0x22fc13f824b149e 0xe3468180e500b2 0x272c1bd8961041e 0x1f4c53c85bd171e) (w 0x238c46d835f0516 0x96c282875d0756 0x10ac09e8737142a 0x280a072c9b106a6))) (q (q (w 0x29d4302860705fa 0x20f43e98f55066a 0xafc3ae88e311b2 0x1cdc072809f13d2) (w 0x3961a9842b027a 0xd4c39b89e9065d 0x3dc406842fd827a 0xbf412d85050cde)) (q (w 0x26c409e835301ca 0x396107855281a3 0x1bcc0fc831912c1 0x21c217ec2ed07be) (w 0xc2c795833d0332 0xcfc3a88a968333 0x66617889fb0332 0x11403980d710e1)))))) (q (q (q (q (q (w 0x350a18cc27f0646 0x28dc7d183210b62 0x92c12489c301d2 0xbb419e87590632) (w 0x1d5c52287091616 0xbf44e54319867e 0x16040cc81750632 0x1d2c533833d0256)) (q (w 0x66619f8757148a 0x272a17ec7ab14cd 0x31c4f189fb0362 0x6c61a9835b06b2) (w 0x5d407a8cff1389 0x2a643178c008633 0x26c2197c56f0a0e 0x1d4431989c313ba))) (q (q (w 0x4f409b89e319b6 0x348c18c832f0256 0x25b417e8a6b0362 0x6c653380e90e6a) (w 0x3bcc61f861b07e9 0xbcc0b98c5b0d92 0x85c4fd82151232 0x8144bc820f12c2)) (q (w 0x6c65338f090362 0x348a17ecf0914cd 0x1a4c4f1431989a6 0x9bc12589c2865f) (w 0x42480a88710512 0x38c19789cb022e 0x42411a89ca865f 0x3cac14088710476)))) (q (q (q (w 0x220c3e9832f1cd2 0xc644b085dd1272 0x3a44b6856f0a0e 0xbf40d8893f14ce) (w 0x348a11ac9e301c6 0x8d4533831985de 0x3a7c15485e4846b 0xc9443883451d6e)) (q (w 0xba40c485e4865f 0x16ec14486951522 0xcbc001802d005e 0x33f4691402fa02a) (w 0x8d401781510616 0x24fc53380e90a86 0x1a52017c2fd0362 0x270a0c4c5bb05f6))) (q (q (w 0x914123832f0c62 0x348c53341898312 0xbee1268288846b 0x270c80a832f05de) (w 0x6242f2851b02a2 0x9dc2698cae8313 0x105c5aa82ef00a2 0x62434a89c30102)) (q (w 0x28147e18cbe865f 0xbf411a832f05de 0x299c07481b1127e 0x2045b8897c868b) (w 0xd1463482ef0d82 0x24fc53380e9065e 0xcbe11a82fd0362 0x372437286c11385))))) (q (q (q (q (w 0x148c32083f309d2 0x2bb444b82ef1396 0x31544438a850202 0x258430385dd1ba6) (w 0x7e411389791842 0x278c1978efb1222 0x150c01782350312 0x25b42b785070a3a)) (q (w 0x24fc53380e90e6a 0xbe4d882fd0362 0x1e720c4cd790999 0x2a620d8c77b0c36) (w 0xba11ac0fb026e 0xf9423042fd9776 0x222c06684230c22 0x184c02c901514ae))) (q (q (w 0x1be44bc8ad9172a 0x17744b08c5b1792 0x309c51485070ba2 0xbc1778365072e) (w 0x297c05a89fb16ca 0x33649f89b10ade 0x29bc4e0841f07c5 0x2a142918c0b1736)) (q (w 0x190444c889715da 0x2d941e284e9019a 0x141c52f80b513f6 0x26c46138a290ade) (w 0x181439d893f005e 0x302c2298640819b 0x21e45768a851132 0x302a197c6050ade)))) (q (q (q (w 0x148c227845715ee 0x18142b78507065e 0x164290845e865f 0x1be411d8ad90636) (w 0x2d9462d83651d06 0x258439687af13f6 0x218444787d30bba 0x52c3e243459116)) (q (w 0x25fc04e823304b6 0x3c4461284890a52 0x13a4275845b08ae 0x141c50a8a5f068a) (w 0xcbc2ec85d10ade 0xbf44f182f7019a 0xbc4d88c271452 0x2bb4445872d127e))) (q (q (w 0x113c789414b910e 0x2bb40a58425083e 0x141c50a8a5f110e 0xcbc2ec85d10ade) (w 0xbf44f182f7019a 0x24fc0178c271452 0x2e5452b40cd8e5a 0x141c30280cd14de)) (q (w 0x24fc0178c271452 0xba066c02f1592 0x30841eb414b96a2 0xbf4113822112c2) (w 0x15bc52f80b513f6 0x3344d8893f0e5a 0x52c53586050e76 0xd163d789fa816b)))))))) (q (q (q (q (q (w 0xcbc2ee8961044e 0x2d4613872d1452 0xbc066814b14d6 0xfdc14440b5927e) (w 0x25e448c807d05da 0x84c0ff821113f6 0x3364d8893f016a 0x24620a5cd29005d)) (q (w 0x25e437c820712fe 0x52c4fd892118b6 0x2d40fc89b1127e 0x2b2205ac0cd12c2) (w 0x2462066c02f0c0a 0x2ebc10a825b1f46 0x4f41a580cd179a 0x16b417e89e305ee))) (q (q (w 0x2d40ba80fb0ece 0x15bc283851d0a86 0x33fa05ac9b1005e 0x13e423d40cd841e) (w 0x14a416486d307e6 0x293c5ea87290596 0x5f402c8b7516aa 0x2bb40668fbb05de)) (q (w 0x3cc444788870ff2 0x150c0ba813d0b5a 0x278c2b785070a3a 0x29ac302873b1776) (w 0xde43b3874716a2 0x2d41e589b10ec2 0x1a1c52740cd805e 0x24fc6138a29204e)))) (q (q (q (w 0x1d843a38a57019a 0x41401783cb0a3a 0x393c52f89b1016a 0x54c438402f805e) (w 0x2bc69140b582ba 0x34a453340cd9362 0x26c405789fb019a 0x31a40148694819b)) (q (w 0x92c6a24029819a 0x42443884370102 0x28dc0178a450b3e 0x343a082c117019a) (w 0x39fc34c82890db2 0x52c21a8e7e8297 0x57405a8249191e 0x29142cf8e2f02be))) (q (q (w 0x2040668a37005e 0x20418c82888297 0xbc5228ded14ce 0x52c08280cd146e) (w 0xbc7b68a44820b 0x348a0a5c0cd146e 0x1b240a542079e16 0x1eac62b83d914d6)) (q (w 0x52e67482071a46 0x29ac3b686171c69 0x348c3d58221044e 0x146405a87cb0486) (w 0x29140a5824910e2 0x81c0668a37005e 0x8464cf8d528297 0x92c3b68a4f0bfa))))) (q (q (q (q (w 0xbc522823b0486 0xbb45c48c5685db 0xbbc78889610bba 0x1eac115822714d6) (w 0x1b40cb81f91a46 0xa42c4814b02ba 0x33451b802f148a 0x299a0a5c1051452)) (q (w 0xbc522814b1852 0x29120a5c0cd146e 0x33451b802f1852 0xc662fe8b0685fb) (w 0x29ac78882ed0511 0x348c3d5822b05de 0x405408989610bba 0x1624014814b0212))) (q (q (w 0x28a40fc82fd14ce 0xa60668a37020a 0x416284850b1721 0x67c2d0820714cd) (w 0x42405a90150052 0xbc522814b022e 0x149a014c0cd146e 0x26c2066c525020a)) (q (w 0x12ac1f341058052 0x52e1fc8525179e 0x81e15b84c30d6d 0x1fa42728b1908c5) (w 0xade35f88c3118a 0x2a245428c110665 0x1d6424742ed8e86 0x283c0138b7e85fb)))) (q (q (w 0x2efc453432f8e26 0x233c0c7435b8532 0x81453f81370bd2 0x5ac4ee418f8c0e) (w 0xd021afc3b50eae 0xbea1d5cee513b6 0x4dc2a542fb80f6 0x1ec431a89ca8797)) (q (w 0x342a17ec2fd1392 0x11c13b43d785de 0x18c1008d0287c7 0x23647a68f548403) (w 0xf9609e88e3107a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979735667294212),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,2072663),(14,140204713099457),(15,25390246441303524251942918),(16,16979255381),(17,140204713124033),(20,1135006623242330236),(23,138546787311701),(27,1035953269896061033),(29,139649050722388),(31,16980123825),(33,130868802688602808906743815),(38,113260906135695),(43,59848285179029953738506375),(47,232759326963731770060076130335),(50,124807321936022),(51,7969714099905612619911),(53,5030552625516973389041000359534712),(58,1135029716476592284),(66,139653413183653),(71,1144019320927789214),(73,14647012062339038109700),(79,2454443940286366640565195148410902),(82,990910679572848773),(83,9371914363979785339006),(84,62645041573335752944782996772183531545),(87,959372835650085017),(88,1031430429688012966),(90,9298127371192272715900),(93,972894630655205523),(97,53199193144132843315757192),(99,1376313),(102,56494542842844045061542538519756570630),(103,2352977417766673953283129603203080),(104,3122447364490284262501045259509627289570934809),(106,139104194527405),(108,41542878107970445643222130851709100166),(111,995412629462950021),(114,299617156656059771324041732118),(116,66527433515093),(117,1139540462057152705),(118,36573252918026623925821462),(124,77078356052838589461323934),(126,2109625641027444592700574591664153),(127,232759024658426833114547609625),(129,972894630654935187),(130,138550613057660),(136,9371981942711529709673),(140,959380530352267398),(142,8449599696438547423365),(146,954862087519273109),(148,9150485859658302169097),(151,17046683737),(152,2393557092557860778727296989298707),(156,19608202243916197124102777795615334407),(157,103366958029716727928135687),(160,1148555909192319145),(161,14647106643980540108804),(163,28413003779744166194683929),(165,462802131894104388263474821567616265535492),(166,212945636025492529259076435972),(167,7969952822025367265413),(170,869296994207924383),(171,106114751635601),(173,855784545856987271),(179,8375646055617254277252),(180,9371950412572308520990),(184,7895918115861831000198),(185,140201625657503),(187,9076667379610174193814),(188,17046364225),(196,28317776302992558027903688022739890441053253287940),(199,3813808564807951136570035177327763657003884569),(204,5111637692650073440798300556984345),(213,9408979014205906165941),(216,1148553159608090783),(217,9224371956933029240979),(219,17047683264),(224,1117010368754556953),(225,314463369556566863255616004127),(228,125355399610421),(234,693275137234939515924220420116),(237,69823399128566814393819289),(239,6641530511650326749316),(244,8080646798916378140820),(245,126035128804232467466305562),(246,122607224676495),(248,8191250673024489439367),(254,389300641935232441916208542080267184160785),(256,164716274055689075976225277801401795395601),(257,217894373831218552184353488904),(259,138554371768461),(264,17282012701334411092974745534649892896),(268,1148557009710473373),(271,35062058781546488552169492),(274,9335083944373252595860),(281,15089819494550180372486),(282,2393557092255555536858890199359513),(283,623987674226953477861527462021),(284,69823399088010775026008198),(288,8707894651365222981845),(296,1062975419295572101),(297,125908377051269),(299,86871888756769),(304,896314743211597958),(305,112713432170669),(312,9334921796641235320967),(321,84931355762405548220669977),(326,116556689244244),(327,1806001728584532012),(330,1071976571437711533),(332,12483674284),(336,4575283464424686755886),(338,37480722203628425615786021),(347,245450249530032148855748512318098840220237321203818514),(349,9076770979995400216723),(352,15839125671),(353,9371765728147973546037),(354,7674633752569565028488),(356,1144045712428351662),(370,1108012517094449353),(371,869294245496037512),(374,1022565072027804383796517068822),(380,419247152002633911266214393359402937663492),(381,1031434827398979717),(382,1474612),(383,1906764406486374106452736260382740),(384,103366958002694579468787734),(392,138553297854620),(393,1387139475112755220),(394,287228687880564202319191941142),(396,552157830921906704653457031188),(398,136905774579798),(399,7932969247040450429078),(403,981902929958609095),(404,564564738657337360201624387716),(407,567040921078029975302104744073),(411,819741999438700567),(414,104465886920854),(418,138551351042172),(424,819738703185846329),(429,77077544414123640489361580),(430,127007486189744),(431,8449577165794013683871),(432,131402243891334),(439,157906306158334445960426050175500414033940),(450,12148129949),(453,140204712583325),(454,84628017358724685340286996),(455,138551351476380),(456,1148556456263803036),(458,136902083584064),(467,8449599694789079015577),(469,74357387384384647188521110),(476,106115691282591),(479,1139547058119573532),(480,8449568167941815607444),(481,59485508650031222213458178638443257922),(482,1704127),(485,103366625961301252495368217),(486,693273021577825671729526317081),(487,810733705035423879),(491,1148544912532709545),(494,299608087904474104849596858388),(496,1491011),(497,1035927981531652233),(498,7646782890897596749524828189671449),(499,32039670540121858879045636),(500,15089733919008555704326),(501,108311694327940),(502,109411205955716),(503,116008275722372),(504,124804368744580),(506,1135026966690889852),(507,869287647889318033),(509,9150409306713055330424),(510,69218862422775455957721223),(511,1035953272043544681),(512,1062955626676953224),(513,9076798001594171465878),(514,30225949719762040749342724),(520,125909249695949),(521,8707894651365021622478),(522,1116998264529788953),(523,905329639316308121),(524,1026932878649892996),(525,1026937276964839556),(534,106115020234921),(542,8191327264457945718919),(543,8523368657784918950023),(544,136353804632183),(545,9408879935014238273736),(546,1035941177416278150),(547,1035945575462789254),(548,1035945575865442438),(550,136902620463176),(552,9408947481310657765533),(568,8376895164849698054275101964558358),(569,129756332138661),(580,15053020595190753755202),(582,112709740839044),(584,8486529200182671515712),(585,113809252466820),(587,38388006873161903863152660),(588,120406322233476),(589,999917878961823879),(590,9187478466036428349572),(594,124809201172684),(599,126035128835749417312296977),(606,1148555360443310255),(610,8043730788922128744582),(611,1405117105806748911672874787916468950015328264),(612,487342837856180271870484514779995818287136),(613,9371981927318366920809),(617,1148524019664003225),(625,1148538315798208669),(627,71939277558301698171330705),(631,2068969206700267029874852973559812),(632,65289410733093407115231364),(635,972891882211803271),(642,76169447840133694706622581),(658,12544200349672429617172),(661,7707625167042290613445145177653268),(662,1148524019664019609),(664,12953313437),(665,869295344135151761),(666,1148538315932352583),(667,125907840344240),(670,66196658576715274691739783),(674,609134811717862121814629720211),(675,84629271876933286239608852),(676,255041944922882352690147565590),(677,12617996333166656798742),(680,1906764406486890619787100750528532),(681,2454463747326441646688199405412374),(684,127008962617545),(685,5172623584951930333818784113606856),(689,999917878962077846),(692,9408812373322373521543),(697,93091014604860055328366597),(702,959366236432547864),(709,102762421323924269040902169),(710,2454463747326330979734555761754132),(723,8191322758108935544991),(725,1139516819939516569),(730,8523395679382884892825),(731,126456051982423),(732,12986917703841495646235),(734,106115355779241),(736,77075773310452154306338839),(741,136900472676377),(745,119860794826885),(746,933433389199257004003780124697),(752,8449626716386238996613),(754,1148518521837527190),(756,103367511432038939214684179),(763,9335047910077265846336),(764,7859114700806403817619),(768,14610393321811133169730),(772,12544308437712955416644),(783,7969961827575153287318),(785,1040437629077069993),(786,136352864346199),(787,140204712845505),(788,130857387475110),(790,1031423831812808851),(793,140203236270263),(799,1139531116745236676),(803,1040437629076996246),(805,15436906723),(806,7181353014),(807,1139532216055480488),(808,6896781871368011104488712133058580),(810,8191322758109136871577),(813,1148539963723669676),(817,1031448572972146821),(818,84627943571747291191779350),(821,20106967047813607907177487843408904200),(822,1148536666665394383),(826,10330505474838150430737),(827,108202919607636518232317959),(828,67103426741923787264565398),(829,7969961819875954598024),(831,103367511418528140332621849),(833,1207024624592855044),(839,11437553313092724842521),(840,1139537714687254704),(841,1387175209375014932),(842,9298194951023394496617),(843,950370032562618505),(844,972891882211819653),(845,17047715961),(849,269902968788186869195566759980),(850,1639378441399271468),(857,139652943683742),(858,76473007717332334281031812),(859,1135037413527748780),(861,12953493681),(862,314470321470415540720478142508),(863,1648386740299874350),(870,1148544913740849359),(872,114856734306271119425831004),(873,1144045712428294318),(875,65289927048272686871511094),(880,130855373971601),(884,11437508280944943357974),(885,309511609325692409056575504413),(888,12618126937555850543126),(890,102763085514801162939441172),(892,106114617499808),(894,164716274055689075975598083999846201761812),(895,140204712845519),(897,819738703185780789),(909,138553766912117),(920,139653412757623),(949,102763306875727848363696148),(950,1148539965200146604),(951,1139497577679945758),(952,1116978477548675157),(953,262471398990104467995925585926),(956,118209782268051),(960,1393954483208468545276599381456186535232176150),(965,864791192133902361),(975,140203706269886),(976,74356280566225577106915463),(982,16980295848),(985,1134990677101781016),(988,1906764406486374097442238403682329),(989,1751936540138848260),(990,8449599694788474675347),(991,1769950938648330244),(992,1787965337157812228),(993,38387674831768577091616788),(995,1823994134176776196),(996,1842008532686258180),(998,140204712886445),(999,1032474637598514425730978979908),(1000,3514653),(1001,3547445),(1002,8449626720235536687237),(1003,1769972931565568044),(1004,1004424227167240348),(1005,21763099804354644795244548),(1006,869278299288141848),(1008,767558489734897463723427094553),(1009,1040457422299799716),(1010,9334921796641772282006),(1011,3481873),(1013,1139536613766340777),(1014,7969952822022145908869),(1015,107598382910852910686052425),(1019,3514649),(1020,3547417),(1022,1139541012214743126),(1023,3416349),(1025,139102583586901),(1026,3547421),(1027,3383583),(1028,8744783610621226983590),(1029,3514655),(1030,3547423),(1031,7674714813513627435144),(1033,1148557009710989532),(1035,9408965499556988379308),(1036,14942340130748496445506),(1037,1783483730447679532),(1038,126035018231867610875183154),(1039,1819512527466643500),(1040,93091014604860055328292869),(1043,103366958029716727928602697),(1045,2531609),(1046,3449141),(1049,8449581680390435315848),(1050,10367592617771425742868),(1054,3547447),(1055,106388940528352774368518161),(1056,9408843892471847182400),(1057,139102583947432),(1059,9335169515514951745656),(1060,11363757329598631845908),(1062,3547457),(1064,9408965512753543741599),(1065,9335034403677772824780),(1066,1148557008100057247),(1067,9076766458802244731033),(1068,113945612209534162084208678),(1071,3449161),(1072,3481929),(1073,2941257),(1075,1148557009174118615),(1076,900800198816596040),(1077,9076667379610442629270),(1078,1130522268155822230),(1079,864771401797632064),(1080,1134987379439861884),(1081,1143994578694602878),(1082,1040453574143418569),(1083,76170370389032406965518484),(1085,76473265944738765915865238),(1086,3449173),(1088,3514709),(1090,138555109138552),(1092,1107986125795221654),(1094,2231322579063310946033274303594518),(1096,963850593599782998),(1098,93091900048575593386844185),(1102,3514721),(1103,136347965653079),(1105,1062975420436652196),(1106,6896781871367863517009380454408212),(1108,3121509),(1109,3481957),(1112,3383655),(1114,3481959),(1115,1035947224730230935),(1116,8523364153085176357047),(1117,37480722203628425615786028),(1120,140204712886477),(1123,39382618891470494255621747568169001028),(1125,106691983621979625495109661),(1126,1139531116745236680),(1127,84628054252200188107210757),(1128,66498779337617298539855896),(1129,136353669652505),(1130,864796143896592540),(1131,1117012568181407864),(1134,11363577186163427287069),(1135,3088743),(1138,139101174489247),(1139,9150409303414520447096),(1140,968380035039117471),(1141,19275672138468560297786463791599501332),(1142,1564849),(1144,3416445),(1145,1148544913941913775),(1146,140203236270257),(1147,3383679),(1148,990910679572783251),(1149,140204712976577),(1150,140203236565127),(1151,972894631259168916),(1152,31060032055518113687527301553520585352446738636820),(1153,1139528367697477686),(1157,15975416359963360264212),(1158,2535588428842845786547071446360086),(1161,8412539555311223431337),(1166,869287647956467848),(1167,14499438108649850052614),(1170,139103724937380),(1171,69521167687169556727668870),(1173,62871706577752443885592712),(1174,140203236368577),(1178,812120101642945080629511397444),(1179,59489605733910268203474826212166672452),(1181,14647097636781151133702),(1186,12483674277),(1188,631418941461494533986939224198),(1189,93696215663658443332821014),(1191,1031445275377049801),(1192,9408969986663605567636),(1196,1032474637598514405937420337157),(1197,93696104730988573517619222),(1198,84627943571747291124670486),(1203,9408965501757622247605),(1209,136347764326487),(1210,7895909108658213396501),(1214,9408974511706863960236),(1215,92919873872017),(1216,1139547610292060360),(1217,1031441426146336915),(1218,1148524020133961863),(1219,9335160511064878801074),(1220,17114800359),(1221,13208413748962578186278),(1222,13208413752811003355174),(1223,106115691372716),(1224,1139528367697231896),(1225,1031442526463713481),(1226,3136252768093556908040),(1227,1143983580826493013),(1231,1032473428561973812063675949092),(1237,9408947465916823994534),(1238,1139547059529613432),(1242,860288146155643045),(1243,972894631259349128),(1244,74961259836229473207877752),(1245,1031423831812767891),(1246,693273020434118518765669982216),(1247,6288274921542192701679705044205574),(1248,12617996333166656675859),(1249,9298194966416557285481),(1251,139103657705574),(1254,1135007170179309622),(1256,9076798003793396162710),(1257,1148518522240204950),(1262,9076829513045654184086),(1263,85770229178396),(1275,1134986279256334361),(1279,7563957791726800871560),(1280,46528091517395153736148041341696417814),(1282,140203572125872),(1283,2454389456415757203387290262618132),(1284,631425893670432554441829171358),(1286,8449626707038980866180),(1287,8449559153044570308740),(1289,1116972980930379896),(1291,824258248953725061),(1293,9371972920119112179817),(1298,1148538315932745878),(1305,959367338091946117),(1312,981902380337037398),(1317,999917329071923353),(1326,886468435123296014099766763527),(1330,968378385771577497),(1334,116561655308377),(1335,12618036868861838114889),(1336,507587455961990950708201242668),(1337,117661972242521),(1339,140200686117036),(1340,3416421),(1341,1906764406486890619787100750528520),(1342,3210048751587784073224),(1343,1540278906014392345),(1344,1387155418165714969),(1346,3383639),(1347,136902083592256),(1348,3383607),(1349,19607897943394122334570776875350802452),(1350,2393542236369772647757286555721750),(1352,69521204585161854402232454),(1353,13872496536165005320245),(1360,93694961032856553415680031),(1361,140204713017564),(1362,287233222348656069942127542292),(1363,9408839395470833500310),(1364,1148536116774953113),(1366,7969952822025367494789),(1369,968391028141875336),(1371,139104932896988),(1373,108203214782563847118823494),(1374,8006751685094735937600),(1375,1121515614495211592),(1377,977347095474798616),(1381,2531613),(1382,1866120348840465588042324057948172),(1383,11400380605616900931616),(1385,140204712960220),(1388,869296994006646920),(1389,232759326963745275909612183559),(1390,623997346740324037168890609694),(1391,9076694401208206639236),(1395,1148518521434792086),(1397,1148518522240098454),(1398,3416405),(1399,127008761110703),(1400,15200540505685084471328),(1404,11363739315200122454036),(1405,2352987311010934225596850825756684),(1407,1148543262258495645),(1409,2793757),(1410,2352987320683521518249789710565388),(1414,1148557007630278815),(1415,7822288786995836600404),(1416,7969952819276588228756),(1417,1022438075987951764),(1419,9150274193224595308596),(1421,1148557008570138820),(1424,1148557009039663280),(1425,972887478728573000),(1426,968384434159108228),(1428,3088693),(1430,1148522370866495638),(1434,9335025395928627650708),(1437,3416373),(1440,84629271876933285769805832),(1441,1035927981732978822),(1442,977365239832690760),(1444,819723306197762076),(1446,140200551833772),(1447,17114800344),(1448,2089209),(1449,106114214822024),(1450,1031430429688012936),(1451,139104194699472),(1452,7969961814377993674887),(1455,126033763704625419824570388),(1456,1040442026653720711),(1457,16711868629),(1458,106115624149152),(1459,9408965508355497320620),(1462,103367511432040588549742614),(1463,130853696282789),(1464,130853494923400),(1466,106114214838408),(1470,7969714102104837128325),(1471,1031448573777617060),(1473,136905708183753),(1474,1148557009711120606),(1475,5829855722268025618455),(1476,6494042136800291659911),(1477,12953493678),(1478,16980025518),(1479,11363716797751875772452),(1481,1031424932129874068),(1482,2040039),(1483,933434598162037657476048125972),(1484,12618144951403463237657),(1486,1139531116677685405),(1487,93696104730989123407880230),(1488,16979968157),(1489,9924825742699498405954),(1490,3514711),(1491,9371648620261259255829),(1492,36574359943365023043592217),(1494,12544182333624451244061),(1496,8412616123095850721344),(1497,105565331103798),(1499,77077839584549018143350918),(1500,140200686035104),(1501,2039991),(1503,140204578291884),(1505,232759326963731764562383650841),(1506,3514697),(1509,139650191564854),(1511,102762421305909871135760404),(1513,9150346253019401756792),(1514,1135037963283333292),(1516,56494340006368608151984496294695583748),(1519,1076480171736342663),(1522,19275996696640531701773554442528407620),(1523,864791196093325337),(1524,93090424309049696622772249),(1525,314463369482712331315556114457),(1526,17281748995341499459303909360840900616),(1527,99437395542479395497345032),(1528,756683907134595081),(1530,105563585519641),(1531,3136252768093556908054),(1536,19275672138467955724196192034754838548),(1537,19275672138467955724088101795205906440),(1539,2039875),(1540,1148557009711120574),(1545,693273020434118520414937350149),(1547,1107989974219931699),(1550,9224480046622218576019),(1551,959367336615452819),(1553,389300641935207681905832873525591345864708),(1555,16711753881),(1556,16711868569),(1558,16711680168),(1559,1139516820409344160),(1561,11474397262193998839828),(1562,140201625723056),(1563,972895731307806868),(1564,125356406153333),(1567,15973589168),(1569,103367843513964111937658905),(1570,1022571721747150195846537592854),(1571,106115020087441),(1573,113812943798447),(1574,102763306749625409193877524),(1575,2150128559605231334346751075393563),(1576,9150553435095270719608),(1578,2393611563733162676467502080507924),(1579,106115020210300),(1580,12953534641),(1581,12953436317),(1584,9297983259302731743356),(1585,9076770979996205637767),(1588,9298185943824139755625),(1589,108205022599515166275854434),(1590,1148524019194241177),(1592,106115154313373),(1595,9372081014208897974367),(1597,972894623742074901),(1600,1387199398697934868),(1601,139651399524424),(1603,1148524020133937318),(1605,7969952822025031950489),(1606,99139185693987379016704008),(1610,106115154485408),(1611,9408947485157673500831),(1612,1107991623487627433),(1613,139103590645956),(1614,12101532526851450413073),(1615,1148524020133961878),(1616,140203236565190),(1621,16980123822),(1623,138550546129052),(1625,1148553160883159219),(1629,1148553159809417388),(1630,9298185943824139460677),(1633,1139516820879122592),(1635,7047444454062500708488),(1636,28317776302989068642133190450579977017154502541316),(1637,12544240884268099248148),(1638,84628017489329076144701465),(1642,1144034165945630846),(1643,1148557007630352543),(1644,1148557008100319422),(1645,869299739899117598),(1646,693273021504043187489376247827),(1647,77078171589914098054824056),(1649,9408812373322977894601),(1650,9150589481488032718968),(1651,981897982156210240),(1652,138000857333908),(1653,990910129817329812),(1654,614083549412826601206813065336),(1655,1148553160413659334),(1656,140203236507838),(1658,1148539963723669685),(1659,9298127387684947132540),(1661,1004424227301474462),(1662,1148524020133937302),(1663,106115019800604),(1665,20106967047813607907177487843408920584),(1666,1148557007630295199),(1667,64986846921532349673291806),(1668,9298163434072474353694),(1669,140203236393136),(1670,107598678076773038438522948),(1672,990910129817288852),(1673,905332389907144840),(1674,135805055565988),(1675,108312969494662),(1678,1040449725718405270),(1679,77078171553884201188122744),(1680,76170185763930494244798588),(1681,16913006713),(1682,1144020420103487504),(1684,16913473601),(1686,9408947493957323702462),(1688,37056632180424777868648959363538632844),(1689,9076798001594171441302),(1690,9335169515514481582200),(1691,1148553159809441964),(1695,12987449131896866013216),(1696,1117012568382709880),(1697,68916741670855888258367620),(1700,6752269527285920596103),(1704,1148553159809269919),(1705,15348114458274760884256),(1707,959376134184804486),(1708,7969930301278451204229),(1709,68916741666347340694356100),(1712,1148555360443285679),(1713,140204712829133),(1714,7674633752569565028492),(1716,7895918079571503816727),(1717,102763306749625409193877529),(1719,107599010100150317097787465),(1720,136352864346137),(1721,8376892688969619483514553105850423),(1722,1067478469435760772),(1723,1022566885453503851782761398294),(1724,93695551342177711003418671),(1726,11812053073),(1727,12618036865012607426579),(1729,977398225181523992),(1730,1148547662855405744),(1731,9076667379610442653865),(1732,1148538315999994054),(1733,1148553160413692102),(1734,9150490364358582894712),(1735,1076486768202145926),(1737,3088737),(1738,16711852233),(1739,15053020596840490975298),(1740,1035950524204638342),(1741,1148557009173799084),(1743,139105000005852),(1745,139101174423712),(1746,125908041703600),(1748,299617156656059771325451018260),(1749,17047027833),(1751,16912810105),(1753,136903493222486),(1757,1148557009710751934),(1758,1148524020133838998),(1761,9076770979996407218326),(1763,103366958002694580072947734),(1764,1031432078955454612),(1766,4990042280206309504225034221305990),(1767,139103590449316),(1768,74357424264358147099312296),(1770,1035937876733272169),(1774,125909249466541),(1775,4219177001118470015299023543566472),(1778,103366958029716727928528918),(1780,139104060407987),(1782,16711868617),(1785,1148557009912316094),(1786,2040023),(1794,9224480049372071608498),(1795,990910679573217413),(1796,9372022476213258363054),(1797,15839387824),(1798,1148557007630229663),(1801,1531270607113789465),(1804,140202632265903),(1807,8117540287063193264261),(1809,140204511650014),(1814,869295344739131545),(1816,2353014557480190524965911041089556),(1817,8449581680390569533588),(1820,140201625632927),(1821,1121513969188143256),(1823,136354877857879),(1824,9076770979996205965462),(1828,93696104730988573517668377),(1830,972890232944361608),(1833,9076798002144061571207),(1837,139103590695076),(1838,7969952812676565639318),(1839,8449599694789079015572),(1845,1139528917520589001),(1847,972891332455989384),(1848,869287647956377735),(1850,1130525566757953671),(1852,11363716797751875772436),(1853,129756332302505),(1857,869290946692677792),(1858,1071986467646464175),(1859,139653278539876),(1865,140201759989950),(1868,1071983719337238694),(1873,71637267500358471861739718),(1876,127005338443912),(1877,1040435979809603750),(1881,140203236311206),(1888,1121515609998917656),(1889,959366236768223379),(1890,113643491687322916674248729),(1894,1139548159443722414),(1898,140204444393673),(1899,20106967047813607907177487843408920596),(1900,255046176938117856474140295190),(1903,139654889193593),(1905,954862087519248519),(1906,869295345141883030),(1907,16711852185),(1909,1031442526463664276),(1910,140204712976574),(1912,8449626715836416032917),(1913,140202632143007),(1918,139654890193016),(1919,30830043577577798159613956),(1920,139652339318879),(1921,139650191532151),(1922,139654620749944),(1923,1144036915731349662),(1928,1135017066924834897),(1931,16711139382),(1933,136905774579814),(1936,262470492037476332790507159556),(1941,96768366002309),(1944,103367511432038389324652566),(1948,14610298740171107565634),(1951,9150287705672744869909),(1953,11437373172956055117849),(1962,1022566885453503851782761398297),(1968,7969961814378463568008),(1971,1035941177416278159),(1977,129756131041456),(1979,7969952790685863182469),(1983,125907236135081),(1985,77078356079876674463203382),(1987,140204511649982),(1989,1148555358832697527),(1990,9371648634557662142485),(1992,2535593389368047305812987735097364),(1993,135805525598404),(1994,129757876101316),(1996,140204712665271),(1997,138548666638360),(1998,138549069291550),(1999,1148539963723727029),(2001,110512261349521),(2003,1144053406526062620),(2004,136352327770232),(2008,140200686117021),(2011,1148524020133920928),(2014,76773910803976508374949909),(2015,869295345544536231),(2016,140203773141149),(2019,69519950026403262925840521),(2022,140202632208556),(2023,1108012517094187174),(2026,1148557006153785504),(2027,103367511405016791560675359),(2031,107598678058758090038738980),(2039,7261830582517546880699940540432390),(2049,1116971880478416921),(2050,9150337241971252297848),(2051,136899399237656),(2055,136899399229464),(2060,9113723013288842141860),(2062,1121513969187749961),(2064,9408956501705730130040),(2066,74960153085638142573183096),(2067,9187509989583680348329),(2069,9408960991561059467416),(2071,16711131190),(2073,125907840344228)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721343 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26a212c4df1ecd 0xb8466380c9096e 0x1aec1ef409b8522 0x10ae3d8810485c3) (w 0x1e9c18e444f86fa 0x113c229ca430ec2 0x2692227c37d020a 0x1ec45238a451faa)) (q (w 0x1edc4f744578f56 0x1a4a22bc45708b7 0xbf2230c9570202 0x2e2c17e448f9772) (w 0x133642c8a92896f 0x1d74071856d0a75 0x29e43e988db0d26 0x24ca26fc34d115e))) (q (q (w 0x38c2b681931b52 0x34341f9853f0a72 0x1c244ec82f709be 0x746cd87330d0a) (w 0x23ec34e86c9147a 0x115c3e68aa31956 0x2b4c61c8a3b05fa 0x763d58a4706fa)) (q (w 0xdf417e838308c1 0xbf454988e30fa6 0x11865398a2d06fa 0x118434288fb1479) (w 0x747cc89d908c3 0x1eac5238ad31476 0x1eac2308a46803b 0x1a9c01f8b2088c3)))) (q (q (q (w 0x1eac52384611476 0x137e3c280ea88c3 0x17c42f58a411d26 0x1eac523801d08c2) (w 0x276200ec45707b2 0x1eac523801d1f32 0x115e1b682fc803b 0x118600e87b11489)) (q (w 0x40417b8acf062d 0x116e230845a89cb 0x28da230c37d05f9 0x26ea28dc00f0f62) (w 0xa240238871021e 0xdb42de82530162 0x40a291c00f0496 0x21c46ab846d08d2))) (q (q (w 0x9a4362807b0c52 0xbbc5b08b8b1d52 0x2462081c9c318d2 0x16403f8d030416) (w 0x10b413f446995b2 0x1fe40688a010476 0x148c081875d11c6 0x160439a813d06a6)) (q (w 0x3460078029127e 0xdec177822d07bd 0x3184014893f0332 0xc0c1bc898f067a) (w 0x295c06889e31466 0x2c438d40d1801e 0x1412068c00f01a2 0x274169442d801e))))) (q (q (q (q (w 0x203417781e318ae 0x223444786b90f1a 0x25e463b820b1886 0x6640958c611232) (w 0x277c535898f067a 0x28cc1bd8c8706f2 0x24fc2c085430606 0x28a421186950052)) (q (w 0x148c527864501a2 0xada04ec00f14ae 0x35fc26887910a1a 0x31145e2854b0a9e) (w 0x236447085d5150a 0xd4c07e875d04ba 0x10b404e89e3027a 0x34451486950846))) (q (q (w 0x285452f873514ae 0x3c014893f0b02 0x3c3028a6a8053 0x1c6c081875c813b) (w 0x3f61348b8a81a3 0x3c451480611681 0x10477f8cff08d2 0x1cd42a58f551382)) (q (w 0x4f43348581142a 0x2a14082893f06a6 0x1b3c0a087a28083 0x17f404e874d0776) (w 0xa4414b82b90082 0x238c46c87f91716 0x188c4f1835301a2 0x3f4058871b0206)))) (q (q (q (w 0x41449f85810e6a 0x17f47cf4041801e 0x23641f28f5514d6 0x1cd408180d1013e) (w 0x4f412d8a570b02 0x3c082893f06a6 0x148c0208029058e 0x3efc4f1409d9716)) (q (w 0x3c0208029013a 0x1060878d208053 0x28da04ec6491bb9 0x55c061409f8bba) (w 0x3c50f40b198b6 0x34630e8cde8187 0xbf2078c15d087d 0x309c51540fd92a2))) (q (q (w 0x843d3802e8207 0x1d143d381028283 0x2d14010802f0ec2 0x40e3b38abf0eb2) (w 0x28a20abcdf50b59 0x28ac1be81998f4e 0xbc51b41e39772 0xade3d38297948a)) (q (w 0x181c3928fbd18a9 0x28e44cb897b0292 0xee45dc82b7148e 0x1d84397837905c2) (w 0x2ee45e5837d052e 0x168c2b6837d052e 0x32540f187670b3a 0x149a0f1c10305fa)))))) (q (q (q (q (q (w 0xb1c4a242e18bb6 0xf1423a8b7516a6 0xbbc3b383df06ca 0x291c10a8bea86cb) (w 0x24544b88a2d13b2 0x2c3c10280fe87cb 0x51c4aa442d92f6 0xa5c1c189030042)) (q (w 0x3c041f2842d0f4e 0x10b64c78a770772 0x291c51c80fb043d 0xe5c0e983bd19b6) (w 0x336c546896e83a7 0xe5c19b85b70c0e 0x3c044c483b7134a 0x232c320443f84ae))) (q (q (w 0x1c9c51689570bb6 0x3fc10f8cda88d3 0x255207fc39701f6 0x11a407f896f0f72) (w 0xadc0e98257087e 0xdfc1c082970e4e 0xf142748501085a 0x36541b280c707be)) (q (w 0x23aa07fc7670b3a 0x3ec010802f0bb6 0x349458782150e5a 0x275c102823483a7) (w 0x3cc44d1423592d2 0x8d47a1883b174a 0xcdc78081d30e76 0xeb41d883af07ca)))) (q (q (q (w 0x26920e9c0c7072e 0x212441888810ed6 0x37444cc80fb0e4e 0x26cc17187451312) (w 0xd9c14b87a71346 0xbcc17581d306e2 0x36541b280ff18b2 0x212207fc7670b3a)) (q (w 0x3ec3b588830fa6 0x13cc32041d38e5a 0x3fe07f81e2846b 0x3fc19bcb511905) (w 0x254c3028146875b 0x1d843a48383143e 0xeb451480231456 0x78c07f8bbb13aa))) (q (q (w 0x28745b18a1e8047 0x3fc1b285ca81ff 0x8e01185870af6 0x8c49783651245) (w 0x2eec4ea40238206 0x51e163827681ff 0x2eec4ea834b1cf1 0x37d450f41e381e6)) (q (w 0x15b441887f7079a 0x78c07f82c78ece 0x90207fc1f90e56 0x28a46cf89810d4e) (w 0xd2c17b82c7112a 0x1d844ea87050e0e 0x7e407f8a211776 0xcdc51440ff8ece))))) (q (q (q (q (w 0x8c07f89530706 0x78e6f6880281ff 0x78e0f18d951345 0x26944cc81d31345) (w 0x37b44d189a50aea 0x2eec07f81e31362 0x25c20f1c0ff1b2a 0x28b44ab8beb043a)) (q (w 0x1b7a120c1f913b2 0x1ada163c6e71c12 0x13f423a86d516e2 0x1c412c8b52866f) (w 0x22c56643658006 0x28b448a881b0bba 0xf341d18093147e 0x2a243fb8331066a))) (q (q (w 0x3cc18988291062 0x25521d1c2f70696 0x441d182410042 0x11d45a9823b04b2) (w 0xb2c1c186e10dca 0x96c1b282770572 0xc3c0fc88090d5e 0x2e543b3856d05de)) (q (w 0x2eec6ca8ded1206 0x1002120c7610e5e 0xbbc37382c708ea 0xd94353824086cb) (w 0x1e9c14b8c07172a 0x37b46ca80230f12 0x78e07f81e30ece 0x2d4418e80211471)))) (q (q (q (w 0x333478b42418ec2 0x3ec3b588830ff2 0x1d9c2b68a471472 0x365412082970e4e) (w 0x12ec23d42419bda 0x78c5a882408747 0x3fe01181f901fe 0x24cc4c8900f005d)) (q (w 0x24bc6ca8ded1262 0x3fe08180ff03c7 0x9062a18d95056d 0x1adc19b841d0745) (w 0x2d5417383650a9e 0x21e402c80c7150a 0x3e344868c4d1806 0x1c94283856d12c6))) (q (q (w 0x27941bd813d0bb6 0x78c14b82411472 0x2d446ca854303f2 0x2e545dd85b70ece) (w 0x6620f1c2fd001e 0x3fc0f1844d001e 0x55a011c1030046 0x1d6450f8b2316c6)) (q (w 0x291c1be82b682af 0x55c6f68d9516a2 0x40c07f82fd0046 0x185c0d98b248047) (w 0x185c4e840ff8ef6 0x10cc23b41578e9e 0x6ce0408b548333 0x98a0f1c4bf0d6d))))))) (q (q (q (q (q (q (w 0x11419e424185d6 0x1ec451442b7808e 0xcde5c682fc85cf 0xb9c3d58f991455) (w 0xa5c01489b085cf 0x41449f4029948a 0x176c2f189548747 0x8b428086e4875b)) (q (w 0x33d464f81e70856 0xdb462c837b1772 0x9944d98b8b0596 0x321c76f41e79716) (w 0xb9c3d5830303ce 0x79e17e837d05fa 0x24c200ec00f0039 0x32aa165c5930b0a))) (q (q (w 0x1404059436d8766 0x1b941a381e50096 0x9cc1ae871505a6 0x12e3aa8aef0d8a) (w 0xd7c0b0849910a5 0xd9411681df044a 0x3cac03886a70a6e 0x244c02584171f46)) (q (w 0x1f941328ad91896 0xdc41718dab1986 0xc3c17383831956 0x7a025c36d03ce) (w 0x23cc1ad401f894e 0x1c9c07d876a8167 0x1ea451c41e58af6 0xb9e5b78bd484e7)))) (q (q (q (w 0x18a2061c0c31451 0xb821adc6c30876 0xbc39285070ade 0x17fc5b642e18042) (w 0xbdc418831686bf 0x2f7c23f43658e4e 0x187a1b6c47d0c52 0x1d0c7eb437182b2)) (q (w 0x7a628981e886fb 0x268a1d7c23b171d 0x26421d8c9a107f2 0x35a21e6c5a90b3a) (w 0x1441b643e5827a 0x2c262436d808a 0x168c2cc80c28803 0x10ae1028bea8187))) (q (q (w 0x184609882b1041 0x20ec3fb8180885b 0x10b607b842c8867 0x212221fc34b1515) (w 0xd2c0bf844d9056 0x87e079821e88d3 0x58e28c81630ac9 0x14ea236c40f1521)) (q (w 0x3663bb85eb01b2 0x26c21bdc37b05f9 0x88c3d383df11ca 0x251c4ca8bf105e6) (w 0x26cc01180c70a62 0x11547f7447596a2 0x22c444c88150c82 0x21e457680610f8e))))) (q (q (q (q (w 0x162c4ca812d0266 0x8143438bf70bba 0x2fc45f78c9c88ab 0x251c63882291212) (w 0x814306899908aa 0x267423a89650856 0x2d444d98739018e 0x8c5ca89a90d0e)) (q (w 0x8c2c8846101f6 0x8c22589a30762 0x3c6d943b19246 0x30a41d8442b9362) (w 0xec64d8842b1086 0x1b7c26c864f1301 0x2adc353803f0dce 0x112c4d883b1134e))) (q (q (w 0x2d444d987a70046 0x10ae35e87928763 0x26920f8c1f10891 0x26bc6d7800f0c4e) (w 0x24aa22ac9b30762 0x1bf223ac22905e6 0x4d4100447f8e6e 0x10bc1b842018e6e)) (q (w 0x10be01f83de86e3 0x266a08fc11f05f9 0x11563db87ab08aa 0x129e3648e850f35) (w 0x1dd43cd80d511a9 0x26bc1d88c2c81ab 0x18846a843b188aa 0x44e08982fc88ab)))) (q (q (q (w 0x12fe24a86170ab5 0x6c2183c30705f9 0x90c17e44c58792 0xc8e19182fc8487) (w 0xbf21bcc37905f9 0xc3c091411b8236 0x49e18781268247 0xbf2084c10905f9)) (q (w 0x45c17e410f821e 0x48609082fc822f 0xbf2124c24905f9 0xc3c1c943038606) (w 0xc1618282fc8727 0xbf21b9c37305f9 0x92c17e437586ea 0x93e12782fc8497))) (q (q (w 0x96212ac30f04a9 0xc3c1c74259861e 0xc8619082fc871f 0x2f9a1c4c38905f9) (w 0x322c17e44d1861e 0x148e44482fc8a0b 0xbf2293c30f195d 0x2c3417e4387870e)) (q (w 0x14fe62b82fc8a53 0xbf22a5caad05f9 0xe1417e454f99fe 0x156e62382fc870b) (w 0x283a2b2cec305f9 0x2e4c17e4589861e 0x166631682fc8b17 0x3b8a057c0af05f9)))))) (q (q (q (q (q (w 0xc3c092459d861e 0x3e607c82fc824b 0xbf22d0cc9905f9 0x372417e45a996aa) (w 0x16ee80c82fc8b5b 0x1ad22ded02705f9 0x198c17e45cb861e 0x6ae0d582fc8bab)) (q (w 0xbf2308c30f11a9 0xc3c506425384a6 0x77e18781de8c27 0xbf230fc96705f9) (w 0x261417e40bb8176 0x188e31182fc8c5b 0xbf229ec30f0a79 0xc3c1e7457d8afa))) (q (q (w 0x41608282fc879f 0xcba318cce905f9 0x285c17e432f861e 0xe8e1d182fc8c6b) (w 0xbf2227c44f05f9 0x10417e40298052 0x6ce0d982fc8083 0x35204ec09d05f9)) (q (w 0x13fc06540d5861e 0xbf603189bc8197 0x1aa437384b10ccd 0x10ce2198334861f) (w 0x12c61c18975062d 0x15b411182fd1229 0x14c43b383df12ae 0x1d045cf839705de)))) (q (q (q (w 0x26941a58b95147a 0x25c441887f7143e 0xc744148a890d1e 0xa041fb89148c9f) (w 0x193c3fb825b05fa 0x15b4177834b1062 0xfde50f89a50ece 0xa0402c823b0405)) (q (w 0x1ff41604203850e 0x80c2588cab0e56 0xfdc44a8a45041e 0x15b4177834b05ee) (w 0x25d44ab89a50ece 0x7ec21f420382ea 0x80c4b883e50752 0x1d040ba895712ea))) (q (q (w 0x1d9c2b68b95147a 0x1e9c52241fb863a 0x8c22581fb0706 0x30fc25241fb863a) (w 0xc1438c42038cfa 0x141c6b543f78efa 0x1d3c69944b18aea 0x63e2bd818e8c9f)) (q (w 0x235a32bc46113f1 0x26e2331c5c30966 0x22a4295466f9c3e 0x338a295c7231a1a) (w 0x123235ac5110b2e 0x24a2086ce1f021a 0x356a35bc35306a2 0x8ac24746bb886e))))) (q (q (q (q (w 0x1dec30b87988d7b 0xd3419a46cf8e9e 0x8401746d985ee 0x1b863858322805f) (w 0x299a379c89f14d1 0x33f453487a70702 0x1d5c509830b10d6 0xf640ad46fd82be)) (q (w 0x35244d7415b935e 0x2428e81bf024e 0x257c71689ae824f 0x49e37e815b024e) (w 0x56e0bb8ee5135d 0x299c3d38fb714d1 0x1d5c0ad83810556 0x332c52641bf82be))) (q (q (w 0x9d444c83ab15da 0x1e6c2fe86c10c82 0x1e9c3888a691f16 0xf645338341067a) (w 0x7e400182910702 0x404115891709ea 0x56c113895f0bba 0x1d5c0af8127037e)) (q (w 0x20d40bf41278b06 0x2cec576865082b7 0x75c5cf41bf8e5a 0xa0213ac2f7066a) (w 0x197a155c2891f8e 0x199a328c4090d52 0x174c24046fd8496 0x1c8e472842e8e17)))) (q (q (q (w 0x1cbe3b087af0639 0x3f7a39ac9ef1486 0x3a0c15547399156 0x17741c189568e77) (w 0x1d1e3b08a428e87 0x30bc39d8f2b04b1 0x10bc1778981011e 0x309c2d5844f1dce)) (q (w 0x1d143a58735172a 0x2912047ca430e8e 0x842047c08f08a6 0x28ec3a1823b0d0e) (w 0x15b476081950512 0x3b9c177898109ea 0x291461380230ece 0x88448a8f010f4e))) (q (q (w 0x1d1404781f90456 0x5d439a8747063a 0x26945218b95147a 0x302447686de811f) (w 0x8465768cca832b 0x133218ec45b011d 0xd3439b82bd057e 0xafe53b879e857b)) (q (w 0x2be47ef80e7003d 0x1c741a98be90ca6 0x7e17b86450d0a 0x113e22d8b511485) (w 0x20ca1e0c1150781 0x114e4c186970b4a 0x11f425a84d50801 0x1c4c2d2840d0cbe)))))))) (q (q (q (q (q (q (q (w 0x114c4c186970a26 0x11dc03783ec88a7 0x20430944b58902 0x260c1f683f108fa) (w 0x114c0a7840d0a0a 0x105c7d444cd8b4a 0x1546138a67135e 0x1bc005847d0bd6)) (q (w 0x13e41d384b3099a 0x1694229814f096a 0x348a266c40d1306 0x12cc00585eb082e) (w 0x260c0a784b509f2 0x11f402a8453074e 0x133420685a500de 0x7e40f8825680df))) (q (q (w 0x1be03783b083e3 0x11f42fd80810b95 0x1bc1f6849907e2 0xe9c0a784b50966) (w 0x169422985050782 0x104a037c40d1306 0xe9e2fd84a50d4e 0x1eac69182bf0075)) (q (w 0x27843a88a68857f 0x83c39380cf0f4e 0x299c4af8a430af6 0x8ec6ca82bf127a) (w 0x197c5bf87190daa 0x3dfc02c806f0a3a 0x2e0c77e42bf881a 0x33a1e0c6d50f32)))) (q (q (q (w 0x257c4f0820f0e4e 0x1d941a1893d14ce 0xf04451823b04f6 0x4ba067c05900de) (w 0x8c5a789290f52 0x33c2bd893f127a 0x290a067c06f0896 0x29aa067c0cf0eca)) (q (w 0x1ec43d58d231a6e 0x1c1c067840d1efe 0x77c06d8563057e 0x38cc01281230106) (w 0x144c2e185eb0b8a 0x12cc28084f9074e 0x1bc206847d08ee 0x33e3d5803a8107))) (q (q (w 0x38cc1308e050e9a 0x15642fd85130b8a 0x3c18884490fc6 0x36e041851d0a86) (w 0x263c17d81df0755 0xbbc2068f7f00de 0x39ac31f83a684f7 0x95215fc993081a)) (q (w 0x14dc120802d05de 0x1aac12843aba066 0x170c0ab876d03be 0x348c53583ab0bf6) (w 0x3bac3d882bf0f56 0x36c22d806f081a 0x941978e3281b7 0x3bf2128c40d00f6))))) (q (q (q (q (w 0x199c36a8b630d9e 0x94016870b0902 0x3bf2197ceeb081a 0xcbc0ef849d154e) (w 0xcbe2888eeb00de 0xf060638f7f13a5 0xec5a783ab1f51 0x40cc775851d0f4e)) (q (w 0x299c15f85c30bf6 0xafc197855d0eca 0x112215fc0db0106 0x1122197c48b0ab2) (w 0xafc04183ab8622 0xec3a68e0487db 0x171471987a704c2 0xfb421883a70a26))) (q (q (w 0x20c197851d14ce 0x290c00782bf01b6 0xeaa06dc2bf01b6 0x103406d87e31b9e) (w 0xc4206dc2bf0106 0x112423584dd16ae 0xafc06d8b951522 0x17ea041c40d0106)) (q (w 0x38cc11287130ca2 0x103404183cf0a7a 0x1f54091408380de 0x14e42a087130a2a) (w 0x20e037840d0106 0x19440388e6f0015 0x1c4c289858907de 0x103429c811d11f2)))) (q (q (q (w 0x13e41fe40db8106 0x1454200858907de 0x13e40cc411d881a 0x73c71941998016) (w 0x36c2f985ed023a 0x94438541cf8106 0x20c06d85ed039e 0x17542494083881a)) (q (w 0x7a438984010332 0x2ec08f8b111c66 0x14e206dc40d0106 0x123424983ef074e) (w 0x36c20680830176 0x66427e84f6823f 0x1754389854a8333 0x10340cc811e839f))) (q (q (w 0x32ea08fc083039e 0x1814176803b072e 0x4f42a385510fe2 0x10740f889990b02) (w 0x26bc4d28923018e 0x1474333824f15be 0x38c24a80db00de 0x13dc28085c71c66)) (q (w 0x1c1c72986490e2a 0x170c05d81cf0932 0x144c20680830a72 0x1a6c77e40db823e) (w 0x36c36a87990333 0x1c1c27b85c50c7e 0x170c05d81cf0932 0x144c20680830a72)))))) (q (q (q (q (q (w 0x1b6c14340db823e 0x12402a80db0dfa 0x126427b87070ebe 0x20c08f80bb039e) (w 0x18fc0cc40db881a 0x103408f87070ebe 0x93c69b8d228333 0x36343cc86d50cce)) (q (w 0x1d7c06d847d0332 0x17142e1863f0e0e 0x126427b85130a72 0x20c05d81cf023e) (w 0x36bc4d740bb881a 0x2ec5bf824b1b2a 0x1034041811f0c7e 0x34dc36a8f928107))) (q (q (w 0x27dc49f40bb8f3e 0x17d42f583a681b7 0x8b40e58e5e823f 0x2ec1ef85c30c36) (w 0x1a6c69182ef14ee 0xec47bf850100de 0x13f427c83f5081a 0x3c22d40bb8f62)) (q (w 0x20c2cb80bb0333 0x145428984008177 0x13f427c80bb039f 0x7a609e84688177) (w 0xd1a0f8c2ef0a6d 0x89623d8047008a 0x15f2127c0530f41 0x1adc2d685a900e2)))) (q (q (q (w 0x1bc206870306a6 0x138408f4251864a 0x358c58d8ad30dba 0x34b208fc40d0d4e) (w 0x165c22d42618e0e 0x1c1c3cd42bf8106 0x348a188c6c70e1a 0xec47bf83a794ee)) (q (w 0xc4415f800f081a 0xeae1f28b868623 0x281a1d3c00f074d 0xa64589845701c6) (w 0x24fc36485c3040a 0x1ec4691879b0f3a 0xe9c0d883ab001e 0x15b41d88f7f04a2))) (q (q (w 0x129420687070e1a 0x165c15f90330622 0x6c47ce806f0106 0x3c8198311094a) (w 0x3dfc15f83a70e0e 0x348a188c40d0762 0x2ec18886591cf6 0x1a6c15f800f0762)) (q (w 0x472188c2bf001e 0x3b44b0411d8a26 0x18dc23840ed8bda 0x1fdc46d817f0eba) (w 0x2be441488311676 0xfd40768e5f01c6 0xbbc1eb8c3514ae 0x15b409e87b11a46))))) (q (q (q (q (w 0x94439b80bb0106 0xec11d82bf001e 0x474390851d0f56 0xec42f08b7f0496) (w 0x3c7cd83110ca2 0xe3a076c06f057e 0x9462f685c30cb6 0x30d43d889e307ea)) (q (w 0x3dfc076869b03e2 0x2ec3f582ef081a 0x20c2cb8198857f 0xafe15f81999a46) (w 0x1292188c7b113c5 0x2d34128879b0d8e 0x1aac188870d0d36 0x40cc6e78b7f0cce))) (q (q (w 0xe3e076840d1a2a 0x1c26d865b1a45 0x11ec197869b04a2 0x103412a8003004e) (w 0xe3c04180bb0b2e 0x1aac239432f857e 0x1eb41c780bb065e 0xafe15f80830b2e)) (q (w 0xcbe4ec800f0621 0x20c0768597057e 0x279400789cc857f 0x20c076859713b2) (w 0xe3c0f381b6871f 0xafc04185a30896 0x112c0f38d22871f 0x2ec1c7811f057e)))) (q (q (q (w 0x2ec08f8310857f 0xafe1c780ed057e 0x3b40418597065d 0x38e40d883f481db) (w 0x1d4405d811f0f62 0x205a08fc0ed0792 0x1dec30d85cd036a 0x19406b8166836b)) (q (w 0x3b41e4811f0ca2 0x3664363826081af 0x2dfc23d8007023f 0xb401287e32066) (w 0x10340da80d70006 0x14bc15f80bb0b2e 0x35e07683c90106 0x103435584730ccd))) (q (q (w 0x35e06b81678176 0x11ea0dac24f0449 0x99403882d3009e 0xa6412a86c905be) (w 0x6d438a830916fe 0x2d343a880bb081a 0x9520dac0ed02ce 0x59c5a6875113ba)) (q (w 0x35c0da817101da 0x89603780830b2e 0x2dfa08fc11f0891 0x6d40b8822500ca) (w 0x35c041859700de 0x1960768167169a 0x945bf811f08f5 0x10340328003005a))))))) (q (q (q (q (q (q (w 0x2d3405d80830b2e 0x2ca032c0ed02ce 0x3b40b380650c92 0x33c032c0830a5e) (w 0x373c34d40b38a3a 0x19620680650166 0x366426e8b670d35 0xb94001802708f6)) (q (w 0x73c08e86a70d56 0x197c32887090e1e 0x1945898e5f16fe 0x2ec0418597081a) (w 0x662032c0ed057e 0x112c076806503ce 0x26bc03885a880cb 0x2ce03280830b46))) (q (q (w 0x2cc05dc7b51579 0x20c032851d0896 0x147422580ba8167 0xc8a067c08300ca) (w 0x3b638a80d7821e 0x2cc07682531425 0x2dfc04185a300ca 0x3b65a6879a8167)) (q (w 0x168c059824b135d 0x26ba059c0650106 0x2cc53386a70dfa 0x20c2d18065081a) (w 0x47e0078a428167 0x20c2cb85a300ca 0x1e6c2e1902082cf 0x27e43798a771a6e)))) (q (q (q (w 0x199c38686ab0f6a 0x103468a903316fe 0x59c53385971486 0x5c604185a300ca) (w 0x257c1cb821f13c1 0x198c2f6879d1f16 0x30d4383870d1a82 0x1aac154865f0dce)) (q (w 0x5c43798727081a 0x290c059816714ce 0x14742258ac30b2e 0x5c604185a300ca) (w 0x66610780f303d1 0x17b4128895f13c2 0x7c44d741b594ce 0xbbc4d741cf8bf6))) (q (q (w 0x73c2f988d7186a 0x15b43798171036a 0x290c28e844b1586 0x1940b380b30b2e) (w 0x299c05d80830b46 0x19428e844b02ce 0x25ca05dc0830b46 0x168c0328a43019e)) (q (w 0x29a2067c0830b2e 0x72c0ef87a70bca 0x2c20b3c98f07be 0x16448b8977039a) (w 0x7e410a820512be 0x1fdc0f4838d0302 0x4f407183131062 0x3c12058c16713c2))))) (q (q (q (q (w 0xe4c0ef83670782 0x27844c783df0396 0x47472f80b10696 0x2b0c2b6806f0a6e) (w 0x165c521851d0896 0x2ec64d8a670476 0x2cc04185a300ca 0xbbc126840d1efe)) (q (w 0x168c03289af019e 0x1ef403540b18106 0x25dc4af850105e6 0x854102820f122e) (w 0x19428e844b1586 0x1ae05d80830b46 0x20c2d18065135d 0xbec3de9024823b))) (q (q (w 0x168c4c7827b067e 0x345405980650106 0x2ec5bf8b130e2a 0x103405886670d56) (w 0x278208ec11d05de 0x15b4067811d03d2 0x2cc28e844b1586 0x373c53385971486)) (q (w 0x38c04185a300ca 0x10340588b7f1626 0x1ac4fc40b18176 0x19456180b1042e) (w 0x147422580830b46 0x15ec33f818e80d7 0xdc0328dd48107 0xe601c87c8806f)))) (q (q (q (w 0x13c11083b903dd 0x394c2b38e410c56 0xf44a5406582ba 0x1284480403d973e) (w 0x129c5d040b18a4a 0xdba059c4fd0d5a 0x141c2ba80f5041a 0x2be205dc02f0bce)) (q (w 0x290a067ca931652 0x23a08eca271bca 0x16f41d84167801e 0x63e09e855082e3) (w 0x624196850f1b8d 0x2a820c4c32507c2 0x1ce443f41b58742 0x1ca466583f90d0e))) (q (q (w 0x4d41d4843e8397 0xcda0e6c73d040a 0xd5c3d987570a46 0x1eca0e7c92906a2) (w 0x24a40e78933001e 0x7a612383b0839f 0x1fba0f7c26d0761 0x5401c41f18d0e)) (q (w 0x258200ac46508ba 0x291a01cc3ad013e 0x1a0204fca390042 0xec210fc67d176e) (w 0x1c04600407d80fa 0x7ec4ec42258dde 0x27bc2308bbb0ec2 0x1d6404789330e5e)))))) (q (q (q (q (q (w 0x1cb407d815a83f7 0x93e04381c6848f 0xec2128c1bf11b5 0x9241d840af815e) (w 0x9562e984788493 0xec2130c2890761 0x1b41d842438486 0x6ce0d983b084db)) (q (w 0x412137c26f0761 0x92c1d8427b88c2 0xafe18383228553 0xb9623087b10209) (w 0x16641258bd30511 0x9ee3d3827a8497 0xb9418e8c2914d2 0x54c0ae8a128513))) (q (q (w 0xc461bc876c85f7 0xec213fc27f0761 0x316461f426984d2 0xc440688d610f2a) (w 0xde422b84b714ee 0xc741448c290e9e 0x8ac033428985ca 0xc4648e83b080cf)) (q (w 0x2e22196c0d110cd 0x135c28142dd85ba 0x2a1427a8af0865f 0x3a4c0d9850286a3) (w 0x1b245ea8c3f0dca 0xde425b8a770d7a 0x6ce22b8c5908c2 0xf4437c897f0761)))) (q (q (q (w 0x6cc22b82f307be 0x5521abc55b0456 0x8840aac45706f2 0x4141728f0486df) (w 0xdf2172c1b308c2 0x28e448d897b06a2 0x15dc1d687a713ca 0x8c77385431e02)) (q (w 0xd5c1b7825705ca 0x4141bd82890366 0x16841d841b388c2 0x1d2c31a88e686a3) (w 0x12dc1d88d871dca 0x79a1abc1b30606 0x79e31183ff0896 0x1e9451c87510b41))) (q (q (w 0xa242c581e701d2 0xec40d98461020a 0x2c5a057c0af06ae 0xc845a941058a36) (w 0x6ce1d88081015e 0xa24057811b0209 0x79e0c9848e820b 0x41413d8a39169e)) (q (w 0x1f0a082c0af0236 0x38c0178725075a 0x414057811b0226 0x44e14481030846) (w 0x8840c98b4f1e01 0x46e05782890a86 0x21e45428827091e 0x40c05780e305c2))))) (q (q (q (q (w 0xa24082856f0a0e 0x64c0aa897a8327 0x2a1441386070236 0x38c08982e110f2) (w 0x4142b78507015e 0x3a2089c1030512 0x16a208dca690996 0x3a41ff8dd500da)) (q (w 0x45c1448a2710d2 0x6cc33480af0212 0x92a036c113020a 0x1a1c1d88a4d05de) (w 0x42603681130d12 0x3a44bb8221091d 0x46c41386070212 0xb8443c8a850282))) (q (q (w 0x141c33480af01c6 0xa240d981050ade 0x8a036c06d0226 0x79c3b140e98896) (w 0x2e5413d8f1b14b2 0x1b6057806d05ca 0xec2057cc6d0761 0x13a441f410596ca)) (q (w 0x2d944bf83c51236 0x2e9c62d82270df2 0x2a141d88aa5112e 0x3c044bd8a6f0292) (w 0x141c2a1806d0e5a 0x2e540a08a590ade 0xc6c11d82aa8213 0x220c06387d305de)))) (q (q (q (w 0x2e9c2938bad0dd6 0x504084853112c6 0x2e542b785db0206 0x2d44283877f0e5a) (w 0x1b481782f7064a 0x40e614808e818f 0x40a063c759018e 0x31e3ac80c7005e)) (q (w 0x40e6148ee7052d 0x40c3ac8c2902cd 0x40c3d3828c8207 0x31e7738759018e) (w 0x1ec44c7838114d5 0x27943ab8c63067a 0x40e0ae80c714d2 0x27843d88d6313c5))) (q (q (w 0x318c720800b1b7a 0x574063874f02ae 0x23344f141098dae 0x1aac37141138f62) (w 0x263c1d983db0da6 0x44e0cf8113067a 0x1e9c1d98ecd14cd 0x106408989e1067a)) (q (w 0x3c1c28185c90a72 0x39043598b250c56 0x31c7298c631b86 0x57403381090206) (w 0x44e33d8ab30dae 0x1b4148825905b9 0x1d5c3d589e0822f 0x1b5c08481030226))))))))) (q (q (q (q (q (q (q (q (w 0x1b5c0788ab3018e 0x8ec18841039566 0x1ec4514858f019e 0x2dd41d8410980da) (w 0x18aa08dc0550227 0x367c20c4155919a 0x1e1453341678a72 0x3ac0638a690f4e)) (q (w 0x299c0aa84d702ce 0x1d3c3598a690f4e 0x19ec08d8dc310da 0xec2075c15d018e) (w 0x35d432e811b850a 0x211c29c81558f0e 0x10f453487a714ce 0x3ac5538e750936))) (q (q (w 0xda075c15d018e 0x55434d40379ce2 0x5745538e750936 0x1920aac53901d6) (w 0x23346cf81b90e0a 0x1acc34d84190702 0x12ec551810880cb 0x1940ab861d0016)) (q (w 0x40c33d8ab3006e 0x6740718e5d01e2 0x55429c80eb02ba 0x318c3a780648213) (w 0x397433d8ab30212 0x55429c80eb02ba 0x17ec26b84de80cb 0x19ec2e186b31e0e)))) (q (q (q (w 0x1902084c15d1cba 0x28a42c7875d1b26 0xdc2f887b11e22 0x1d3c30e8c630016) (w 0x1942e785c30212 0x7e403380f10bfa 0x1c8439b815d033e 0x1b408180eb069a)) (q (w 0x17c42f5800a806f 0x10f40aa869b00cb 0x5740758037154e 0x19e08b8caa806f) (w 0x3ae037869b0762 0x3aa033c06f00cd 0x2acc5928dc30e9e 0x19c533406f82ba))) (q (q (w 0x370c3a78a690f4e 0x31c0ae8ab3164a 0xde01b806f0762 0x2acc01b83eb09e1) (w 0x135437240678b3e 0x3284360844311ea 0x1b343868e2280df 0x57c11640eb8c3a)) (q (w 0x35da078c3df0682 0x12cc36e41038292 0x39ac06c83268213 0xec206cc4370a22) (w 0x83449e411784d6 0x52c0f8415592be 0x22443a78dba8297 0x21c41c08a77001e))))) (q (q (q (q (w 0x5743d5887282bb 0x2d8c007889082bb 0x1264249815d11ae 0x284a0aec871091a) (w 0x3c43841678f6e 0x21bc5b181668327 0x5760c9889102ba 0x1eac437862710e5)) (q (w 0x12640ae88530f6e 0x59e249848d10e2 0x214c0b38df511ad 0x1234438849902ba) (w 0x3c0fd415d8926 0x64e03687dc82cf 0xf320d9c7ab113d 0x167c1b841b98b46))) (q (q (w 0x836258802e83cf 0x1312125c4d70cc5 0x1cdc4a5426b8ea2 0x7960f2802e84f7) (w 0x11d2142c74f097d 0xd2446e428989fe 0x53e2d2814e851b 0x6aa155c7370db1)) (q (w 0x15fc56d41ab80d6 0xb86114853285bb 0x1152172c497005d 0x1cdc01e43118e9e) (w 0x3b63a880ec807b 0x151205dc34f0175 0x1cb446540dd81ba 0x3962c980e48643)))) (q (q (q (w 0x74a193c68d0d45 0xb3404d41d38aea 0x87e3a6821e8137 0x139209cc7410271) (w 0xd4c23f42cd8692 0x8062ca82008683 0xd92041c73f0105 0x15c43c043578696)) (q (w 0xbc39286870a0e 0xba41d8436587f2 0x91612283b085d3 0xec2177c2ef0761) (w 0x9e41d842f185e2 0xb7e16f83b084f3 0xec213ec27d0761 0x2041d8407f80fe))) (q (q (w 0x1de03b83b08103 0xec2039c0730761 0x1c41d8406980d2 0x99613283b080e3) (w 0xec2133c2670761 0x1ec1d8424d849a 0xa0614083b080f7 0x572143c2870761)) (q (w 0x7bc340436f8f62 0xdf603f8d1286e3 0xe364e7811710dd 0x362a0c8c19104c1) (w 0x32cc19f438f8e9a 0x1d541b843938ea2 0xe9e0f7833c86e3 0x21ca0aec7a702b9)))))) (q (q (q (q (q (w 0x576509815d16a2 0xac4140436f86de 0x1ae412d86df17aa 0xef467889488757) (w 0x1d7446f898c875b 0xec6399871b149e 0xece17481e904fd 0x9c1e0c77906dd)) (q (w 0xf0603b83c08793 0x215a1e6c2b11409 0x10840a543d18eae 0xf5e08b836e8297) (w 0x29a2065c2f10195 0x2a044f087af0716 0x1f4c1c1838913f2 0x1e2423081b68713))) (q (q (w 0x7640a686151502 0x224c57688990c82 0x12a406987bf1c26 0x71c0e280130946) (w 0x161c01084850bb2 0x14a453443db806a 0x2a0423089f90f5e 0x26b40108977029a)) (q (w 0x71c00987d30a3a 0x177440281c501a6 0x5fc0c2803512be 0x1fe40ba83891e7e) (w 0x120c1ed40218b0e 0x32ac1ea89f887b7 0x207c04882b9017a 0x195a1f2c01314b6)))) (q (q (q (w 0xa7c15183d50626 0x75c0d383db07ca 0x1eec3e387df0042 0x71c0e2801301a6) (w 0x6140bf80350bba 0x20141c4895f1e7e 0x5d442687f90fa6 0x116420240218b0e)) (q (w 0x6b424385b917b2 0x34c01a80010ff6 0x75e29481b68003 0x4c16d80931049) (w 0xbdc0c280bd1af2 0x295441b87f3059a 0x6fc4f083970536 0x335c4288e230e5a))) (q (q (w 0x1d3c310877510aa 0x28444fc81b703ae 0x3d42c3851d135a 0x242049c9770bba) (w 0x1804145864109da 0x2eb425483e70002 0x1f7c41888811c26 0x5343dd87c11502)) (q (w 0x6fc3f98185006a 0x606980fb0642 0x5340e38acb1501 0x1fcc0c280350002) (w 0x606980fb037e 0x4c57d87011609 0x5e39680170032 0x200443e882d1149))))) (q (q (q (q (w 0x61400b8001038a 0x3ec39681bf0fe6 0x662df81ac8003 0x4d41a5820f0001) (w 0x2f617482608123 0x34e17482df0531 0x150c5138b450cf1 0x11b20a6c4950916)) (q (w 0xf2a0d6c0030b4a 0x289c52181c10846 0xa2e0f78c8683af 0xa8e37486f50665) (w 0xc4e1cf873d0665 0x1e0c3fd82a7051d 0x71c37d850b0032 0x299c3928c4d038a))) (q (q (w 0xe741cc89770a52 0xc4c53482a30736 0x23c43ff8a5b044a 0x2cec14687f11512) (w 0x1fcc576820d1486 0x3cfc0aa834f02fe 0x24fa00cc95f02ea 0x91413f4155801e)) (q (w 0xa3e1368036841b 0xa8e08b816d0679 0x387a153c10b06dd 0x17b407f40df81be) (w 0x37e35a80df1b12 0x3fe21c826f0c51 0x312189c0771eed 0x318c13b438989fe)))) (q (q (q (w 0xf2e6e68dc2873f 0x14440018b59006d 0xc288828e806f 0xa1c18480d2851f) (w 0x102472643db87a2 0xf9e11d827e87cb 0x370a1e5c5110795 0xf021f5c0450092)) (q (w 0x2d0c08d43c183de 0x26d4143411b84c2 0xa621f6c33d0686 0x2d34184833d04ca) (w 0x45c0ae43ef93a6 0xfc65758ae70616 0x33f21fec1ef050d 0x6220a8c1510616))) (q (q (w 0x1d444d541898656 0x10062b2836e8657 0x101619f88ed0501 0x1c9c350823d0ca5) (w 0x1bb44788782881b 0x1ab40ca44138df6 0x119c2378560882f 0x10c62aa847a8833)) (q (w 0x106437344378902 0x1db40f486ab0cce 0xa0220cc5170c2e 0x1dc13044398476) (w 0xebe1d7827e887b 0x129a221c74f08a1 0x1ab43c383370966 0x17bc40944518eea))))))) (q (q (q (q (q (q (w 0x1b3a229c74f0c2e 0x114419b8ce70d92 0x115631386ff0e9e 0x19cc4e7825b07a1) (w 0x21e43e988b10d26 0x2ea429289291106 0x199c38a864307e6 0xabc1e8c7330cc2)) (q (w 0x18444f985850202 0x336471186b913da 0x1dd430b86cf0bd6 0x17dc4a685cf0d4e) (w 0x115431386ff15a6 0x33c19589ce88b3 0x8ec0f4827901a6 0x27cc35c83d10dce))) (q (q (w 0x3e5406a85850202 0x358c25c84b313da 0x1a9c3a7845919ce 0x2b4c2fb894d0b9e) (w 0x35622a86270dfe 0x40cc13e843107c9 0x1f6425c84b30a6e 0x3624673427980d6)) (q (w 0xf14204846708de 0x27ac13c8cd91636 0x65436089f30d12 0x1d3c31385f701aa) (w 0x3563538ad30dfe 0x12e467385eb0835 0x16cc0a98a2484f3 0x163213ec285088a)))) (q (q (q (w 0x59609581650f16 0x1d74762861f0f15 0x107433888b111b2 0x2fd407a8165144a) (w 0x161439985190eea 0x167c0a98aa681eb 0x27b413e80f51252 0x185c36785eb0d72)) (q (w 0x17dc4a685190eb2 0x20424040f58cd2 0x15aa13ec2bb088a 0x11145d884f50632) (w 0x54c13e859f13d6 0x31ac1a3427d8a32 0x23644e7836b1162 0x3b141a0816501c2))) (q (q (w 0x95c13e8929024a 0xc44186890f12d6 0xba406982f10d72 0x14643a786e70dba) (w 0x1ccc34286690e3a 0x253408089f10c8a 0x114425989ed0b0a 0x3d46738d630d5a)) (q (w 0x19a434286450c96 0x3544f8871d0e9e 0x38637f85f70b9e 0x1b3c67386ad0211) (w 0x9e407089f30d82 0x3861b780d50dfe 0x1b04367841719cd 0x204a07ac6ff0e9e))))) (q (q (q (q (w 0x3844608ce70c2e 0x22ea070c6ff0e9e 0x2f14304823d126e 0x2bb44cf87cf1162) (w 0x191446d88d911c2 0x189c070410987f2 0xbbc122826081c3 0x1ec24881258eda)) (q (w 0x9ec54488d91526 0x5960958cd9072e 0x1e6205807904a9 0x157c2ab800702de) (w 0x1bfc0b286170c42 0x1dcc0a54165800a 0x2aec12f8109126e 0x27b44f58bb10c8a))) (q (q (w 0x189c4fa89f113e6 0x1ae4003849f1ac6 0xe5c66c8c090c2e 0x22c45e283330556) (w 0x238441e8aed14f2 0x1d7447188db11b2 0x1bfc3a7816507fe 0x1cdc1f087210022)) (q (w 0x52e095834d05ee 0x1c6b1807914d9 0x15b437f86170abe 0x1db417586e680f3) (w 0x1ab453689ed0ba6 0x161437f80071ac6 0x28c455d8a2e82cb 0xa146c4841d01b2)))) (q (q (q (w 0x9ec41c88b502ca 0x33645c283970d72 0x16142b687370e9e 0x188403c816e82cb) (w 0x4ac0a5875b02ca 0x3c22d87b10f6e 0x1ec21b4005800a 0x81407d834080f3)) (q (w 0x1c844b589ed1252 0x52e6b186270596 0x5962e9840b00f1 0x1884003814b07fe) (w 0x52e06a86ff0c2e 0xbbc03d820d0ed9 0x8361ff849102df 0x24a400f823b0235))) (q (q (w 0xf40b789f113e6 0x236c41e87d314f2 0x100c165875d11c6 0x1c843a7844b00f6) (w 0x7e106834d0e6e 0x111432785b30ac5 0x33641cb8147003e 0x35437f87590296)) (q (w 0x27b408489ea803f 0x189c2e789f113e6 0x1c3ae849f1026 0x11143278a2514da) (w 0xf639086ff0e9e 0x274400385d31ab1 0x83403b803d0b3e 0x1bfc3a78cd9028e)))))) (q (q (q (q (q (w 0xf61a6873707c2 0x1bfc30b8165000d 0x3f7c49b82a48237 0x27cc0a5c64503e2) (w 0x27b44f58bb10c12 0x22c45e2862713e2 0x23644708aed14f2 0xffc536875d11b6)) (q (w 0x1c24f8d630236 0x1400f803d0c2e 0x35437f8737069a 0x1ec4007845b01c2) (w 0x161f087210f6e 0x116c0028627139d 0x2aea002c7b7001e 0x3b5c458812b0a6a))) (q (q (w 0x105410280fb11b2 0x1ccc39087591d8a 0x1114512401f8b0a 0x185c28b865502be) (w 0x27b42f58812807b 0x25ac01e8929003e 0x3e0c35c89f30922 0x185c367826b1f16)) (q (w 0xc9437f874f0eea 0x3b1420a8250803f 0x10f4494411b8eb2 0x3f3412282e90236) (w 0x177408085850e66 0x358c4f6838b129a 0xfbc12280bc8237 0x19020b2c15f00ee)))) (q (q (q (w 0x22745ec87db09da 0x424099812d15da 0x39433588db11c2 0x5944948ec5082a) (w 0x17740ff811b0bfa 0x253439985850202 0x27cc2488d0713da 0x443ac89e713e2)) (q (w 0x358c24f83250e42 0x1bfc00f80070716 0x14192864d0c4e 0x3c22d80e101aa) (w 0x163d587b70f62 0x185c4c3876d01f1 0x14a41c38451000e 0x1bfc3a7864b000a))) (q (q (w 0x3c22d80e101aa 0x189c07a40058f6e 0x3c22d8005003f 0x182c26440058f6e) (w 0x22c444e823f17b2 0x23644708b9715da 0x1ccc390875d11b6 0x189c22d40e18c8a)) (q (w 0x5b41a140f5801e 0x243a789cf071a 0x2ec468641098006 0x129c24f84fd0d4a) (w 0x22f42298ba10016 0x237411e893b129a 0x1f4c53c8b8f0d26 0xd3454988e311b6))))) (q (q (q (q (w 0x1d3c3ba8de90212 0x124438e89e70066 0x1bfc4f8801f13e6 0xdac2e641098b0a) (w 0x185c66c8fcd1412 0x1ab4188800b0a2e 0x1d3c3ba81090d5e 0x94454941098dfe)) (q (w 0x4b6080834d0237 0x9b417482af04fd 0x3841ac81cf07de 0x341c1c6816d03fe) (w 0x2534080812d139e 0x161408485cf0bee 0x27d401980030012 0x27c400f89f30922))) (q (q (w 0x2a00fc6ff01aa 0x358c03288130c2e 0x1152019c6ff0e9e 0x3d401989ed003e) (w 0x1eac007845b000a 0xca2002c7b10f6e 0x28943b680450d56 0xc592800b0c2e)) (q (w 0x11ea00fc6d50012 0x1b5400f84bb00e2 0x147414b8003164a 0x30fc005401f8012) (w 0x7c032c6cf0067 0x2a00fc51d052e 0x356360892d0d9e 0x3864367861d0065)))) (q (q (q (w 0xb8c019c3bb0d92 0x147414b8d2318b6 0xa5a070c7b1000a 0xce177851d0066) (w 0x12da07ac3b70545 0x161434a8033025a 0x3d44f189610072 0x80a019c51d052e)) (q (w 0x1b0413786cf06b6 0xa5c3a782ef0066 0x270c1d840338a3a 0x1b7c154825b0d72) (w 0xd4c00f8261050e 0x278c03885850746 0x30d406a8a5701ea 0x7e28e829705de))) (q (q (w 0x28943b680510765 0x270c29b800b0c2e 0x278c06a801f025a 0xbbc03880f5186a) (w 0xe44b08033164a 0x14742c2829701c2 0x240028d230f62 0x50c462401f8006)) (q (w 0x133c03286bf089e 0xaac4c586b9057a 0x15cc143825b0762 0x236441e87d31162) (w 0xbdc1a68a9311c6 0xbbc61a8071142a 0x44a019ca4f0d0a 0x116a032c071022e)))))))) (q (q (q (q (q (q (w 0x164c2bc893f051e 0x35669187b10ada 0xbbc0198aff12c1 0x3fa019c06513c6) (w 0x1446e140e18d82 0xa1c3a78b250b2e 0x38452b80330052 0xc004806b00e2)) (q (w 0x90c130403385de 0x1c613380470532 0x60c32781351a11 0xa1c02c8049008a) (w 0xfdc47187f900e2 0x1d3c38d864b0eba 0x3861d183530a22 0xaa413080470501))) (q (q (w 0x278c24781f901c2 0xbbc51b862d0052 0x342409a893e81c3 0xe7c155864f0b36) (w 0x96c028826700aa 0x1464f185110e9e 0x246432782011a11 0x1240348045127e)) (q (w 0x20f4028828704da 0x278c1a68a9311c6 0x1c84344866901ea 0x96c303810280a3) (w 0x9b4296828712f2 0x2a4c46c80a902aa 0xadc1434055869a 0x1544f183b7022e)))) (q (q (q (w 0x28dc028844f0846 0x19a417780e10d12 0xcc51486890e66 0x1eac6918a3701aa) (w 0x12413f40338f62 0x25f436f8eb30562 0x295c36088fd04de 0x348c3d882ef0066)) (q (w 0xfd200fc005003e 0xce360892d0d9e 0x1264bc8d090759 0xfd461a85b30cd9) (w 0x1b0468586cf187e 0x1b92028c29705de 0x153a02ac6c70cda 0x220446d8e131d8a))) (q (q (w 0x32f40f888ad14f2 0x164c34e86a9149e 0x19aa054ca290e66 0x18c25b80fb06b2) (w 0x1b9c27f891901b6 0xfd461f86c90152 0x1a542d9828500aa 0x1c7c2c982ef1452)) (q (w 0x14452b8733052e 0x1563ac81750a3a 0x1e44f18cf702ed 0x25e425d82050682) (w 0x270c188876d0dce 0xbbc29b826309fa 0x2a3203cc74f0b26 0x278c1cb8205026a))))) (q (q (q (q (w 0x1dec7c5879d15ba 0x147414b874f0c2e 0x30fc36480788153 0x164c07d80a907ea) (w 0x1ccc28e82970e3e 0x1e61778c3514ae 0x1b243678c3f07e9 0x15461a8079096e)) (q (w 0x1474028829705de 0x36a2028c75902ea 0x394079812b182e 0x9941c940558b26) (w 0x1ac34a40798d92 0x258402a80a99386 0x1e452b8c5b0e66 0x1563a883b70c66))) (q (q (w 0x1d3c68484030091 0x4ac09e813508b6 0x12669187b10f56 0x1ac3728c3f065d) (w 0x2bfc11486c91c32 0xf74079896118b6 0x51a06ac3df03f2 0x1641438261079a)) (q (w 0x20ec10287f70306 0x29dc1de895b12f2 0x164c17780d5072e 0x1544f1873706b2) (w 0x28dc02a89e30092 0x1eac691801f00a2 0x1002024c7b1000a 0x21dc0dd82490aae)))) (q (q (q (w 0x1db425e86170c62 0xdec1bc853f0622 0xa43a7851108ae 0x14451b80490082) (w 0x348c00f87b10f56 0x2d41e54029800a 0x108c22d874f0b36 0x2a4c4708bc508c6)) (q (w 0xdbc788815113c6 0x348c02c807700fa 0x1ec4514858f14ae 0x20436080a90093) (w 0x1ec415a82610dbe 0xdba028cd2305de 0x64403b818b0bf2 0xf7c1b4836704c2))) (q (q (w 0x149c0288a770532 0x14669182ef09a6 0x6340c38cfb0a81 0x3b41f78d170d8e) (w 0x54431989270cb6 0xa1a02ac2ef0a5a 0xf7c02a804904ee 0x149c5df8f870152)) (q (w 0xabc53b82ef09a6 0xa40c9893f00a2 0x1ec40028d23003e 0x26dc03a81248093) (w 0x20412c80a5035a 0x3e1c024806b0b4a 0x1441578a77177e 0x24fc2698527003e)))))) (q (q (q (q (w 0x1ec4014819305de 0xf92024c0051a46 0x3c444e180810b3e 0xc8446d86410eba) (w 0x278c399834d037e 0x8ac0788a5707ea 0x3e1c2fe86170c3a 0x2efc3b683df06ce)) (q (w 0x7fc3908a770532 0x1614293852d12f2 0xbbc26989610202 0xf413b40518e9e) (w 0xcc131828707ea 0xce1778081186a 0xbbc01ec2af04c1 0x9dc21c80ce80ab))) (q (q (w 0x1dc1b7815113c6 0x4042c2869500aa 0x134c293803312c2 0x1874677403385de) (w 0x30fc367829507ea 0x1d3c02880330d82 0x12451b82970072 0xa40c9893f09a6)) (q (w 0x14691801f05de 0x286c3ae40058f62 0x1b1413488db1d32 0x17743488cab037e) (w 0x258c390812f174e 0x27941a68f030706 0x350a00fc2ef00da 0x20403b8c2f0322)))) (w 0x98414085110b36 0xbbc01d8a39124a 0xff413683c08053 0x7e1778029003e)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,95042365940106021401599459753510609194519195325505559),(2,2089081),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,2072663),(10,67963434172371949241304661630266810386),(11,227806658857675784396950544389),(12,41209232222363979689956355765726027798),(14,139102583791737),(15,628950013038427947030893543545),(16,8782909830998880113515213856440345),(17,16711688264),(23,8322211925),(27,65289927318514506325500039),(29,139649050722388),(30,11812577416),(31,16980123825),(32,9298118361792853803060),(33,130868802688602808906743815),(37,9372085506265330950216),(38,113260906135695),(43,59848285179029953738506375),(47,232759326963731770060076130335),(50,110513872101511),(51,532378599941145837806430519428),(52,9731907719),(53,15369674953),(54,12953264180),(55,9408879935014238224577),(56,837766298922442804),(57,9731907717),(59,10268778629),(60,140200484724911),(61,13490004101),(62,10268844169),(63,13490069641),(64,13490135177),(65,6937277362911205738865713528168473),(66,139653413183653),(71,117658012811350),(72,1416241615118176063919059332507973577471107095),(73,2821381859626015396817175999958829353580814349),(77,477902587829124472164515381380),(78,127008962355252),(79,1144053407936053374),(83,9371914363979785339006),(87,140200685838489),(88,31060032055518113687527301553631274824088250687508),(89,77078356178969067452440733),(93,35062058885134777674080281),(94,11611177096),(97,1121515618522071112),(99,16711688345),(101,923325894273106056),(102,56494542842844045061542538519756570630),(103,36573843362456871457030164),(104,9408956492909435781240),(105,1523889),(107,959364588171845684),(108,76472749417889753648931015),(110,74357276821028091041325203),(111,77077101647232625978974365),(116,16711753921),(117,140203236450511),(122,1148536115432972423),(124,77078356052838589326934068),(126,9408969986661927780404),(129,1022566885453503851782761398303),(130,12953567392),(134,544758907139062834766384636038),(135,117107988783156),(136,9371981942711529709673),(137,12953370760),(139,12282290311),(140,959380530352267398),(141,2454429081378564341324998666264596),(142,6937198167393267421107041015103510),(143,139104865665144),(144,117107988668468),(145,5756068780064155664437),(147,5030569954259929972510679708016693),(148,9150485859658302169097),(151,17046683737),(152,2393557092557860778727296989298707),(156,2089306088687998771623656480251911),(157,103366958029716727928135687),(160,8523538517),(163,1035932929870848134),(165,17979801889247713653753705176914877562318742765005438741676098),(166,614085362801569509209841533000),(167,959382182840967301),(168,1148524020133732499),(171,1148538315999994006),(173,2352977408397425050780460285870100),(174,80273342496888),(177,9076798002144061153427),(179,16980582614),(180,9371950412572308520990),(184,1121522215525351476),(185,140201625657503),(187,9076667379610174193814),(188,17046364225),(196,255943100479493417313745382518411280690967333384282116),(199,1906764406486890619799745604034580),(202,1148557009711120620),(204,37782178881757542298656793),(213,1148557008569966644),(214,69521130793681957050974341),(216,1148553159608090783),(217,16644038743),(218,93694961019345754533568543),(219,17047683264),(220,1139547609486663704),(223,126033911292098154231930900),(224,1117010368754556953),(225,314463369556566863255616004127),(228,125355399610421),(229,31133566511757490439618580),(230,38386641647448567822098452),(233,4612077878327904739353),(234,693275137234939515924220420116),(235,6937198167393267421107041014636569),(237,69823399128566814393819289),(239,5756068781163868618805),(241,1135037413527888044),(242,1531271707766464537),(243,968387732828315801),(244,15369347237),(245,126035128804232467466305562),(246,122607224676495),(247,15503646887),(248,13134568225872584286281),(253,139104932773974),(254,389300641935232441916208542080267184160785),(259,138554371768461),(264,15385039471619370197012),(268,1148557009710473373),(271,77077544414125840653402246),(274,1866199586674607837779829656305684),(281,15089819494550180372486),(282,106388940528352774167199761),(283,623987674226953477861527462021),(284,69823399088010775026008198),(288,112713432309933),(289,11611185204),(290,11611185285),(291,217903138654167793777867169814),(292,11074052148),(293,1117015317967151224),(294,15369281669),(295,10478385691994167156756),(297,125908376657972),(299,86871888756769),(300,1026915284114505781),(304,11812503688),(305,112713432170669),(306,12282355879),(307,11745419399),(308,15503581351),(309,140202430881951),(310,10268778631),(311,15503515783),(312,9334921796641235320967),(313,1144030861973946433),(314,767558489734897465372694536219),(319,96768164659336),(320,11812520100),(321,84931355762405548220669977),(322,9408875425917187055816),(323,11812520072),(324,923344037020311688),(325,1148544911525994674),(326,11363577191111229612061),(327,7969961830873352577159),(331,138552828133500),(332,12483674284),(336,4575283464424686755886),(337,118210252169351),(339,959350843269759108),(340,15369281588),(341,11437526291494960676886),(351,90169886793780),(352,15839125671),(353,9371765728147973546037),(354,7674633752569565028488),(355,9372008965413839175854),(356,1144045712428351662),(358,2352969983477604496554597858672669),(366,28412966823206172338888711),(367,1450159),(368,106115154288785),(370,4685887373722404438036),(371,1135037963283333285),(372,1450157),(374,1022565072027804383796517068822),(375,1581233),(376,1450129),(380,419247152002633911266214393359402937663492),(381,9150553418602596302968),(382,693273021061321341265084882961),(383,1906764406486374106452736260382740),(384,103366958002694579468787734),(385,12282388532),(386,12550823988),(387,12013690932),(391,125907840139428),(392,140202162356383),(393,972894627769270405),(394,287228687880564202319191941142),(398,14362550358),(399,7932969247040450429078),(400,13023797679539154755613),(401,97867541938228),(403,32946918338680239438708780),(406,77078356169957470822301816),(411,16979968052),(414,104465886920854),(418,138551351042172),(424,135252883726388),(427,15790975907288924233748),(429,127008023109798),(430,127007486189744),(431,12618104421207048380438),(432,131402243891334),(434,3800484190580992712726),(438,69823509836049005923197063),(439,9798992004),(440,127008761233591),(441,12550643764),(442,16980074548),(444,12953428020),(445,12953296948),(446,110514207752337),(450,11678228532),(452,7563957783479456989320),(453,140204712583325),(455,140203236540614),(456,1148556456263803036),(458,136902083584064),(465,138546787024920),(467,127006345191574),(469,1135032462235000871),(471,762624263060788878817874075701),(476,106115691282591),(479,1139547058119573532),(481,59485508650031222213458178638443257922),(484,7932924201697455186054),(485,609136020532996767301737037958),(487,702645114753835061),(491,100616522317956),(493,968374536339923080),(496,1491011),(497,1035927981531652233),(499,96768164429861),(500,15089733919008555704326),(501,9076770979996406718599),(502,9076622334267447492744),(503,140200014872726),(504,9408663723744921944184),(507,9408947487359112798260),(509,9150409306713055330424),(510,127005875372168),(514,1107986125593821348),(518,107599010100150317097590829),(520,125909249695949),(521,1878069771338743891),(522,1116998264529788953),(524,631423777423045432181157011632),(530,126457260597391),(533,4259615216634865371870020713575019373090258988),(534,2048741269480695421768562722938885),(535,139101174481056),(537,19607897928538539447156311339269521416),(543,2393542229418190921537392270819348),(544,136353804632183),(545,1148536115432775837),(546,1035941177416278150),(547,1035945575462789254),(548,1035945575865442438),(550,10367633149618316058644),(551,17114513494),(552,1148557009710850100),(553,1148557007898992797),(560,16980123700),(564,309511608218757147048789852180),(568,8376895164849698054275101964558358),(580,15053020595190753755202),(583,140200685862964),(595,9408965512754483560623),(599,126035128835749417312296977),(603,12953436212),(606,1148555360443310255),(611,1405117105806748911672874787916468950015328264),(613,9371981927318366920809),(616,864791187838902297),(617,1148524019664003225),(625,1148538315798208669),(627,71939277558301698171330705),(631,2068969206700267029874852973559812),(658,12544200349672429617172),(659,138550210428981),(660,1148557007630098484),(661,2535568626940816239306472935686164),(662,1148524019664019609),(664,12953313437),(667,125907840344240),(676,255041944922882352690147565590),(680,1906764406486890619787100750528532),(681,2454463747326441646688199405412374),(692,9408812373322373521543),(718,954848892909838389),(723,8191322758108935544991),(730,8523395679382884892825),(731,126456051982423),(733,9113723013288842002484),(736,77075773310452154306338839),(756,103367511432038939214684179),(772,12544308437712955416644),(776,864796143359590453),(786,136352864346199),(787,140204712845505),(788,130857387475110),(793,140203236270263),(803,1040437629076996246),(805,15436906723),(818,84627943571747291191779350),(823,5030582340612753309935096401281144),(826,10330505474838150430737),(827,108202919607636518232317959),(829,7969961819875954598024),(831,103367511418528140332621849),(833,1207024624592855044),(839,11437553313092724842521),(840,1139537714687254704),(844,972891882211819653),(845,17047715961),(858,1148536116775346377),(861,564565947841447420655591022724),(863,1648386740299874350),(871,140203706245335),(872,114856734306271119425831004),(880,135800693096500),(888,12618126937555850543126),(889,139654620708951),(895,140204712845519),(913,139101174235295),(920,139653412757623),(950,1148539965200146604),(951,1139497577679945758),(952,1116978477548675157),(956,118209782268051),(975,140203706269886),(992,1787965337157812228),(993,38387674831768577091616788),(995,1823994134176776196),(996,1842008532686258180),(1000,3514653),(1001,3547445),(1003,1769972931565568044),(1004,1004424227167240348),(1005,21763099804354644795244548),(1008,767558489734897463723427094553),(1011,3481873),(1014,7969952822022145908869),(1019,3514649),(1020,3547417),(1023,3416349),(1026,3547421),(1027,3383583),(1029,3514655),(1030,3547423),(1031,7674714813513627435144),(1033,1148557009710989532),(1036,14942340130748496445506),(1037,1783483730447679532),(1038,126035018231867610875183154),(1039,1819512527466643500),(1043,103366958029716727928602697),(1046,3449141),(1050,10367592617771425742868),(1054,3547447),(1056,9408843892471847182400),(1059,9335169515514951745656),(1062,3547457),(1071,3449161),(1072,3481929),(1073,2941257),(1082,1040453574143418569),(1085,76473265944738765915865238),(1088,3514709),(1090,138555109138552),(1094,2231322579063310946033274303594518),(1098,93091900048575593386844185),(1102,3514721),(1109,3481957),(1112,3383655),(1114,3481959),(1115,1035947224730230935),(1116,8523364153085176357047),(1117,37480722203628425615786028),(1123,39382618891470494255621747568169001028),(1127,84628054252200188107210757),(1128,66498779337617298539855896),(1129,136353669652505),(1131,1117012568181407864),(1134,11363577186163427287069),(1138,139101174489247),(1140,968380035039117471),(1142,1564849),(1144,3416445),(1146,140203236270257),(1147,3383679),(1151,972894631259168916),(1157,15975416359963360264212),(1167,14499438108649850052614),(1171,69521167687169556727668870),(1178,812120101642945080629511397444),(1179,59489605733910268203474826212166672452),(1188,631418941461494533986939224198),(1191,1031445275377049801),(1196,1032474637598514405937420337157),(1198,84627943571747291124670486),(1209,136347764326487),(1214,9408974511706863960236),(1216,1139547610292060360),(1219,9335160511064878801074),(1223,106115691372716),(1238,1139547059529613432),(1247,6288274921542192701679705044205574),(1251,139103657705574),(1279,7563957791726800871560),(1284,631425893670432554441829171358),(1289,1116972980930379896),(1293,9371972920119112179817),(1317,999917329071923353),(1326,886468435123296014099766763527),(1330,968378385771577497),(1336,507587455961990950708201242668),(1339,140200686117036),(1340,3416421),(1341,1906764406486890619787100750528520),(1342,3210048751587784073224),(1343,1540278906014392345),(1346,3383639),(1347,136902083592256),(1348,3383607),(1353,13872496536165005320245),(1362,287233222348656069942127542292),(1364,1148536116774953113),(1369,968391028141875336),(1385,140204712960220),(1398,3416405),(1405,2352987311010934225596850825756684),(1407,1148543262258495645),(1409,2793757),(1416,7969952819276588228756),(1430,1148522370866495638),(1434,9335025395928627650708),(1437,3416373),(1444,819723306197762076),(1446,140200551833772),(1447,17114800344),(1448,2089209),(1455,126033763704625419824570388),(1457,16711868629),(1470,7969714102104837128325),(1473,136905708183753),(1479,11363716797751875772452),(1482,2040039),(1484,12618144951403463237657),(1486,1139531116677685405),(1488,16979968157),(1489,9924825742699498405954),(1490,3514711),(1491,9371648620261259255829),(1492,36574359943365023043592217),(1494,12544182333624451244061),(1497,105565331103798),(1501,2039991),(1505,232759326963731764562383650841),(1506,3514697),(1511,102762421305909871135760404),(1522,19275996696640531701773554442528407620),(1526,17281748995341499459303909360840900616),(1536,19275672138467955724196192034754838548),(1550,9224480046622218576019),(1551,959367336615452819),(1553,389300641935207681905832873525591345864708),(1556,16711868569),(1559,1139516820409344160),(1561,11474397262193998839828),(1562,140201625723056),(1563,972895731307806868),(1567,15973589168),(1575,2150128559605231334346751075393563),(1576,9150553435095270719608),(1578,2393611563733162676467502080507924),(1581,12953436317),(1597,972894623742074901),(1600,1387199398697934868),(1606,99139185693987379016704008),(1611,9408947485157673500831),(1621,16980123822),(1629,1148553159809417388),(1635,7047444454062500708488),(1636,28317776302989068642133190450579977017154502541316),(1637,12544240884268099248148),(1642,1144034165945630846),(1644,1148557008100319422),(1646,693273021504043187489376247827),(1649,9408812373322977894601),(1650,9150589481488032718968),(1653,990910129817329812),(1654,614083549412826601206813065336),(1656,140203236507838),(1666,1148557007630295199),(1669,140203236393136),(1670,107598678076773038438522948),(1672,990910129817288852),(1678,1040449725718405270),(1679,77078171553884201188122744),(1684,16913473601),(1688,37056632180424777868648959363538632844),(1690,9335169515514481582200),(1691,1148553159809441964),(1695,12987449131896866013216),(1696,1117012568382709880),(1697,68916741670855888258367620),(1705,15348114458274760884256),(1708,7969930301278451204229),(1713,140204712829133),(1714,7674633752569565028492),(1719,107599010100150317097787465),(1720,136352864346137),(1721,8376892688969619483514553105850423),(1722,1067478469435760772),(1724,93695551342177711003418671),(1726,11812053073),(1729,977398225181523992),(1730,1148547662855405744),(1732,1148538315999994054),(1735,1076486768202145926),(1739,15053020596840490975298),(1743,139105000005852),(1745,139101174423712),(1746,125908041703600),(1748,299617156656059771325451018260),(1761,9076770979996407218326),(1775,4219177001118470015299023543566472),(1782,16711868617),(1785,1148557009912316094),(1786,2040023),(1795,990910679573217413),(1797,15839387824),(1798,1148557007630229663),(1804,140202632265903),(1816,2353014557480190524965911041089556),(1820,140201625632927),(1821,1121513969188143256),(1823,136354877857879),(1824,9076770979996205965462),(1828,93696104730988573517668377),(1837,139103590695076),(1845,1139528917520589001),(1850,1130525566757953671),(1859,139653278539876),(1873,71637267500358471861739718),(1877,1040435979809603750),(1881,140203236311206),(1890,113643491687322916674248729),(1898,140204444393673),(1900,255046176938117856474140295190),(1910,140204712976574),(1912,8449626715836416032917),(1913,140202632143007),(1921,139650191532151),(1922,139654620749944),(1933,136905774579814),(1936,262470492037476332790507159556),(1948,14610298740171107565634),(1951,9150287705672744869909),(1953,11437373172956055117849),(1968,7969961814378463568008),(1977,129756131041456),(1989,1148555358832697527),(1990,9371648634557662142485),(1992,2535593389368047305812987735097364),(2003,1144053406526062620),(2008,140200686117021),(2011,1148524020133920928),(2016,140203773141149),(2022,140202632208556),(2023,1108012517094187174),(2031,107598678058758090038738980),(2049,1116971880478416921),(2050,9150337241971252297848),(2051,136899399237656),(2062,1121513969187749961),(2069,9408960991561059467416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2721343 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2992014c2651955 0xce6d1802907b2 0xd3409784cb0235 0x1a9c16082c68073) (w 0x98411d80cf0222 0x177401c8081050e 0xbbc036812f174e 0x19a01cc38312c6)) (q (w 0x1262888081029e 0x96c189812b0555 0x166c559827f06de 0x13d46468c3680a3) (w 0x1f41b7891b0216 0x2f14028805900ee 0x2a4c47188e1107a 0xa3c02484cb1456))) (q (q (w 0xe401d8a390b36 0xbbc00f803313ca 0x258a00fc06d025e 0x1a42019c38311ba) (w 0x7c00e4039807e 0x1a6c3d587b713fa 0x3cc7d3401f800a 0x1261078fa6807f)) (q (w 0x14678186470e61 0xbdc095831f13c9 0x3cc6d4855305ea 0x19e095815a80ab) (w 0xd6439086f700a2 0x9a4353811080eb 0x1d402a82810582 0x258c0798cab0702)))) (q (q (q (w 0xbbc024812f0706 0x1a6c00e803b08c2 0x7c4a087b713fa 0x3f3a024c7ab000a) (w 0x8940ad407584d2 0x286c01c84ca814b 0x4ac02880548153 0x4bc2308359014a)) (q (w 0x83c7c6871f003a 0x258c2ee801f1282 0xbbc7b980a90706 0x27f434d80490d5a) (w 0xe043d580050f6e 0x1a6c3d587b713fa 0x7dc4bd4051800a 0x19944f2812b026a))) (q (q (w 0x6fc34487f30096 0x173c2e3820f00aa 0x258c7c687d906b2 0xb4416784610f0e) (w 0xb243bb83830522 0x1b7c37384d919aa 0x14744a0812f0d4e 0x1563988a5905de)) (q (w 0x27f4025803313c9 0x3b1447187d306b2 0x12ac0a54033825e 0xfe466581f10a12) (w 0x22c45e28033179e 0x23644708aed14f2 0x4bc07d8ec511b6 0x444230871f1432))))) (q (q (q (q (w 0x296439880551d0e 0x250434d801d0f62 0x27f40288049003e 0xce3d587b7000a) (w 0x9c1e480a704e1 0x7bc1fe8da30502 0x3c0c5d4402785de 0x27f41fc868b004e)) (q (w 0x4d40b4856a804f 0x91a02ac5170256 0x25ea052c2f706b2 0x83c1028963173a) (w 0x279466a8055014a 0x28ac025835d086a 0xe47438461004e 0x14417780330ea6))) (q (q (w 0x7400f89410092 0x1409789fd0d36 0x1b92002c7b70f56 0x18a432186df118e) (w 0x9a4362807505be 0x7e06986e2803b 0x1b9a013c25f0199 0x1a0a019c6ab05d2)) (q (w 0x71c0d4801b1746 0x1c4140401b838a 0x2c003836e8093 0x1dc1b74007801a) (w 0xac4130400b84da 0x9141eb400d855a 0x148400a404b87da 0x363c2b0401581de)))) (q (q (q (w 0x1e743cf870f1cea 0x18240a540518e9e 0x1c6056800680ab 0x12e1f7804b04c1) (w 0x1de1db807918b5 0x1a03cc22716f9 0x1dd437f84530166 0x55c00340a58e9e)) (q (w 0x29e2cf81e702b2 0x2a619d88ed04fd 0x1a056c617000d 0xbbc61a85370832) (w 0x4d44ae40b38e9e 0x6c41318006816b 0x1d3c61a83bd0622 0x5440af804a819b))) (q (q (w 0x1b9a025c7510102 0x140403f80c5040e 0x33405980b7045a 0x8b2067c2ef186a) (w 0x1b9400385010c36 0xe443648e19187e 0x1b461a848f096e 0xdc206ac37b08c2)) (q (w 0x87a06dc28b0e2a 0xedc19e80db00a6 0x14e145871503de 0x1b0436780eb000d) (w 0x1144367800681b7 0xc1419140e18dfe 0xaa403a8ef10532 0x36a03ac649013a)))))) (q (q (q (q (q (w 0x27617786c1187e 0x336437f84510159 0x1b2419b40ad8e9e 0x1a06dc74f01c2) (w 0x358c37f88130bd6 0x6bc1b740e58e9e 0x25c034807303a2 0x25e17889ff0be6)) (q (w 0x3ae03d824d04c1 0x11140fb80090379 0x312004c425116e 0x110c00440ed80e6) (w 0x1d3c69b82930b4e 0x33c40288f8b0ef6 0x261db879f0d8e 0x12cc29d810d03bd))) (q (q (w 0x11f423b836d00f6 0x165c28884351a3a 0xed41514051880e 0xf6c3bc800a81df) (w 0x1c406440f183de 0x1c8a038c21b13fe 0x13ec00340ff8442 0x86c17889ff00e2)) (q (w 0x52a084c05900e3 0x20bc42e88b31156 0xfe4396831716be 0x5443186768217) (w 0x206446486bf0466 0x562ec85d11b2e 0xf540f083630541 0x2174426880d103a)))) (q (q (q (w 0x28c22e8be510ca 0x42c28f80150842 0x1d04322839d122e 0x129c52a897709fe) (w 0x2e8415c801d1c1a 0xbdc1a483f90d5a 0x278452688d7144e 0x2b4c37f80a508a6)) (q (w 0x6dc3a787750716 0x18ec6fa8a5b1422 0x1ebc31c862f0c7a 0x1cb43bf83d30b9e) (w 0x295200ac5d90ba2 0x1a1c5d081950d8a 0x235c513801d8d5a 0x1bfc0528453149a))) (q (q (w 0x28e0db874f15a6 0x114c526801d11ad 0x763a78ad30dfe 0x541e985cf0145) (w 0x1b2c2088006802b 0x28e37386df0e1a 0x34200acdf50029 0x42e3a788131ac6)) (q (w 0x28d41e985cf036e 0x6da00acdf5002a 0x446085810d87a6 0x381c67280d919d9) (w 0x28d208dc5971cd6 0x173c4af85dd0222 0x37200acdf5002a 0x39ac4a780070c96))))) (q (q (q (q (w 0xf3c09183cb1c82 0x235a06ec51103be 0x338c06f866f1622 0x44628885971a3e) (w 0x54091c7b514cd 0xb3200ac0151a52 0x1a9c051412585aa 0xa419e40a39b3e)) (q (w 0x381c45c80dc825b 0x14442cb8ceb0a72 0xe0c4fc40dd8eae 0x1ddc051412f802a) (w 0x28e65582ef1b3e 0x4ce1da816b0259 0x544fc85cf0145 0x46e288811a8287))) (q (q (w 0x3cc17b8c330d1d 0x7d427f8ce48297 0x88c0aac0ab058a 0xbf40c2891700b2) (w 0x56c418812b0fee 0xee45138d71062e 0xe04079820f0236 0x52c4bb41599956)) (q (w 0x27e42e782f702b2 0xbd40334159802a 0x9946b8833f067a 0x27843ab80dd131e) (w 0x257c079820f02b2 0x50c526872b025e 0x173c6558381127a 0x19e00a8df513f2)))) (q (q (q (w 0x1de40ae80730225 0x263c132822d0546 0xd2c4f08da30266 0x4bc1c08cab00ce) (w 0x37d449e801513f2 0x19c0858a6880cf 0xefa033cdf50b9e 0x27e40338a350bba)) (q (w 0x2214033c0151bea 0x3f0461f40dd9bea 0xbbc1bf876d01a2 0x12241f48468825f) (w 0xa240944143826a 0x4bc4af415980b2 0x29a40338a670bc6 0x37d400a89f901ba))) (q (q (w 0x381c14782a680cf 0x28d42888d8311a2 0x1dc406ec1750a86 0x19c53385cf0706) (w 0x2a097c01513f2 0x19c0d0819b02a6 0x257c6c18115044e 0x4bc2ed85e3146a)) (q (w 0x27e403381750a86 0x560338c29002a 0x142033c07b04c1 0x14643a8ce50c32) (w 0x88c655824f1ac9 0x190427484f5122e 0x1fe43c787ff1142 0x83c0bf843f0fe6))))))) (q (q (q (q (q (q (w 0x3cc0e689770696 0x1a9c7058846822b 0x20d2051c2ef0146 0x554655412f85ee) (w 0x61448b80590446 0x454095812f05fa 0x7344bb8741002a 0x289c107834b01e6)) (q (w 0x23940518a4d0e56 0x257c07981cd12ee 0x350434c8cec822b 0x46c67285eb01b2) (w 0x4542cb80d99cd6 0x257c07981cd12ee 0x3cc107815a822b 0x4396834b05ee))) (q (q (w 0x150c0e68115146a 0x83c5088a5b002a 0x61a5895f01e6 0x6000862714d1) (w 0x1ac41118f730251 0x6c40d188d703e6 0x18841de81730622 0x1f444bb8185038a)) (q (w 0x4ac09a874f0fee 0x22540ad8a691062 0x453387270f4e 0x3cc10782ef002a) (w 0x61a582f712be 0x456395834b0295 0x45453480d101c9 0x293473580d912ee)))) (q (q (q (w 0x22c3ed40d980d6 0x6940bd80131992 0x4d412e825f0742 0x1f8472481c5038e) (w 0x2a243fb87d112ee 0x29a44148831019a 0x36453387a7112a 0x15b46b8859111a6)) (q (w 0xbdc1a587410002 0xbbc5088a5b002a 0x64af80f3041e 0x31441328073050d) (w 0x8b41ec812d1956 0x4e6d182ef0266 0xa603f80290225 0x1e9c53486210011))) (q (q (w 0x57414c824500ce 0x1c5c185830904ca 0x3bc1da88e9067a 0x3b2004c2ef02d6) (w 0x18740ae84ff016e 0x252418582b301a2 0x312033cb2d07de 0x3440f684ff012a)) (q (w 0xd841c488d680ff 0x1e7c3bd82b30d8e 0x1cc03f8f8b0eda 0x33c116806718a2) (w 0x3edc07a83b70a4e 0xbbc00487a714d2 0x44f0801314ce 0x140a000c93d14aa))))) (q (q (q (q (w 0x30fc37282d30156 0x32ac13486c506b6 0x91a004c2ef11ca 0x14451a88d30122) (w 0x278417b834b0012 0x296c00a85430266 0x24f44af820f1422 0x26000809d14d2)) (q (w 0xa0411680690791 0xbbc0f783fd1b46 0x35c406c88d28027 0x4c4f081cd0ada) (w 0x257c079800912ee 0x404e8a69127a 0x404e8a69110a 0x3c12004c3830003))) (q (q (w 0x2453380010886 0x3040ee86408027 0x814513812909ea 0x17cc0034051922e) (w 0x165c08886b501be 0x4d4102846880cf 0xb6414e8b8e80e7 0x22847248051074a)) (q (w 0x1fe459d8a890fce 0x19d43f987f10fea 0x4d41a58727122e 0x8a40824051944e) (w 0x247c41180511f62 0x28d40338a270272 0x284400a807301f6 0x8141a582f707a6)))) (q (q (q (w 0x29a404e8a550e82 0x234a028c9770f4e 0x29a40288d7100ce 0x449e80130f4e) (w 0x3c12009c00914ce 0x299c00989e100ee 0x42a000c0010012 0x299c004c6ff108e)) (q (w 0x27e4009c7b5036e 0x1f4404981c680a3 0x299c09a80679062 0x28d43da8019051a) (w 0x85c20a801500a2 0x24f44af80f313f2 0x1304212887a8033 0x13fc0658d850192))) (q (q (w 0x55c11788d70d5a 0xbc40db8d050dfe 0x61448b812b00b2 0x299c3f982fd0cca) (w 0x28d42d987b5037e 0x3cc00c89e100a2 0x85c20a801512be 0x289c49e800113f2)) (q (w 0x1462fa810a8033 0x293401088831995 0x34d451a8ad301f6 0x6dc53386ff00a2) (w 0x105450880150f6a 0x6451389f9042e 0x19a00cc001127a 0x1994079828d016a)))))) (q (q (q (q (q (w 0x8620a89f9042e 0xb5c400882d05f1 0x3f341ea81c50536 0xd42fe81d503b2) (w 0x71a033c0f3030a 0x13b405f80b11606 0x33743ed80670c82 0x844f08d0512ee)) (q (w 0x19940c28035002e 0xc840df884b0fe6 0x299c0048a350e5a 0x5407987b5036e) (w 0x85c20a8a1114b6 0x299a00bc44b13f2 0x863da81b7014a 0x24f400c801712be))) (q (q (w 0x234a00bc00113f2 0x44fc80170026 0x14c44af4001927a 0xa1411b82fa8027) (w 0x5d46c185110796 0xdba00bc74f0a86 0x14441478ab3029e 0x66040859f146a)) (q (w 0x308a01ac61d0299 0x29e44058fdf047a 0x245c19c88371076 0x4ac13f822b04b6) (w 0xc4c1f980310342 0x350c61b80110fda 0xea408c872b0d0e 0x25dc4238a4d0c1a)))) (q (q (q (w 0xa3c07f80dd0146 0x257c5088a5b05de 0x1d0417b89f9144e 0x5d451a8d830a22) (w 0x29544f085430002 0x9c1984011910a 0x20c441b84eb1102 0xc8446e81bf0c82)) (q (w 0x404396874105ee 0x1bec21540278b06 0x6a40d384a90116 0x7140e38525175a) (w 0x225c4028aed11ee 0x13d432088a11132 0x18340ff85830202 0x32ac016809a8063))) (q (q (w 0x30bc217819704fe 0xb6177822b00fa 0x9fc655802b198d 0xb4617842f05f6) (w 0xae177822b00fa 0xea40158031122d 0x284400a80ff12ee 0x44af874113f2)) (q (w 0x27845138011110a 0xa3c00b401194aa 0x150c0ba8d8313f2 0x4453480010012) (w 0x9841368276802f 0x34fc6d2402d8502 0x20c42fe80d1113a 0x8ec0f4831b0eda))))) (q (q (q (q (w 0xbdc0008015005a 0x10a016c2ef13c2 0x9740a2842700b6 0x313c00d87c90142) (w 0x24dc0d481a50912 0x22c4430869f038a 0x21e443f852b100a 0x1a1c11f823d1106)) (q (w 0x72c3228ccb07f2 0x299c293802d149a 0x14b44bb81ff0c4e 0x284452d801505de) (w 0x278452a87410002 0x257c080872d13f2 0x29a400b8a350b06 0x16d2008ca270022))) (q (q (w 0x1b0c21d86e50496 0xbbc51a80dd108e 0x29341088898802f 0x4042c180390c82) (w 0x95c30684f5002e 0x3fc0158977122e 0x29a4000895f002a 0x29a444289f9013a)) (q (w 0x289c00889f9013a 0x360c01b89268023 0x200bc1750a86 0x289c00b8a35024e) (w 0x400880f10002 0x240db401193f2 0x1ed4533801787a6 0xe742fe8026805b)))) (q (q (q (w 0xc44308897719b2 0x296c353866703d2 0x1ebc534821307a6 0x160c29283f30692) (w 0x20c44408ccb149a 0x40400a8a27051a 0x257c008802d146a 0x9e52a80110246)) (q (w 0x5e44280170021 0x8c417480990711 0xc60af8f6107de 0x5c5348aa901a2) (w 0x292c6e183eb009e 0x5d42a18d83124e 0x57c3ab801107a6 0x5e000802713c2))) (q (q (w 0x984259807d0a05 0xba4569803303d2 0x22ec27589348067 0x71c68681a9095a) (w 0x201443088ab038a 0xfe4343888310fe 0x25dc0198a4d1996 0x28443bf86ff1a0a)) (q (w 0xfbc14d8a270b06 0x84c52a812302be 0x43451a81010e5a 0x4401389e1002e) (w 0x5e00a800112be 0xe5c3968125187d 0x1b047768a35065a 0x84c00b810d0012)))))))) (q (q (q (q (q (q (q (w 0x44091801112be 0x4407889e08023 0x9da008c0170002 0x1f1c2ce881f0572) (w 0x51409f81a7033a 0x1f440fe81c50256 0x22c0468089100e 0xc6c57d88291062)) (q (w 0x404396891705ee 0x299c00c802b0a3a 0x544f083a90f4e 0x8ec1438a5b1422) (w 0x257c0ff82ef04c2 0x19ec4bb8a690c1a 0x4008859f0102 0x9940428176802f))) (q (q (w 0x98400b815f0eae 0x4404082ef050e 0x347c35d40178002 0x189c29382770006) (w 0xa1c00b80b30096 0x442cf82ef0102 0xb6a001c9f90002 0x206c41187c10112)) (q (w 0x97c1ea829f0fae 0x9d41ce81a7034a 0xbdc1a48d790e82 0x13f46ac8a12802f) (w 0x18842b480a702c6 0x66040874f0b3e 0x212c0e28017038d 0x20c459d8a890fa2)))) (q (q (q (w 0x28d4080828d1052 0x296c5088015005a 0x235a00bc95f0426 0xd40ab804d0062) (w 0x5c4f0815f07b6 0x112c040801912ee 0x295400080110b3e 0xe001810d07a6)) (q (w 0x984143826f0471 0xc4fc82ef0102 0x29a43d780010022 0x1c4c6a081da802f) (w 0x5c1c78eb31b12 0x442cf8003086a 0x41c00540038002 0x1e2008c19f0336))) (q (q (w 0x440a982fb0016 0xc1c188848023 0xc1138010802f 0x134c53440118002) (w 0xc00082ef002e 0x66086801793f2 0x9e091874f0431 0x29e4458885f00a9)) (q (w 0x226444b889b15da 0x282427485fd0c82 0xfe45d08377094e 0x1d04526849f0d5a) (w 0x278400e8ad311ae 0x1bfc1c58d3508a6 0x1d3c5088a670eea 0x9c001401d8f6a))))) (q (q (q (q (w 0x28d40288122804f 0xae00b80190006 0xac39685830039 0x5401389770412) (w 0xf4c5138a550006 0x27e200ac019002e 0x400a859f0022 0xf4c01080028003)) (q (w 0x30fa000c0150002 0x1b04776832d11da 0x5c08680038246 0x1902000cdf50002) (w 0xf8c13040119afa 0x1bcc52140158502 0x82c0be40178002 0x290a00cc9170252))) (q (q (w 0x86000801d92e6 0x602013c001023d 0x290a015c34b089a 0x24f400081c10332) (w 0x29ec04b9002805b 0x3bcc01585fd01c6 0x138c46b8c5b02b2 0xd2c016895f043a)) (q (w 0x290c211893d0382 0xae0b98a270002 0x22c30183270f05 0x71c1af811d0de2) (w 0x1ffc4788a850d0e 0x13d43f987f117da 0x284448b81290032 0x289c52184230382)))) (q (q (q (w 0x3eda00cc20f0bc6 0x400c82f30446 0x9ac46b849f0e4e 0x4c49e80f302e6) (w 0x299c00b802b13c2 0x290c52a8e3f004e 0x2bfa009c00113f2 0x6cc534806f11ea)) (q (w 0x7044f0819912be 0x290c0078a67127a 0x18cc00b40198002 0x4e00989f90032) (w 0xbc49e81d313c1 0x29a200cc0011486 0x2a941728a550c66 0x24f407d872d0bb6))) (q (q (w 0x640008a43005e 0x289c4fc8013146a 0x23fc01280bc8027 0xfc41f788d7048a) (w 0x5cc3a881b10b82 0x4b453387a714d2 0x4f44f083b50256 0x16c44fc893d0026)) (q (w 0x170200cc0011486 0x209c2fe879d0e22 0x21e45348a850ea2 0x27842ed81e50f86) (w 0x24f407d872d027a 0x290c211802f0a0e 0x7045138a550002 0x4c09e89e1076a)))))) (q (q (q (q (q (w 0x28d44fc8a43127a 0xed41d380010032 0x4c095813d13c2 0x27e449e80011486) (w 0x27840cc89728027 0x660008a430af6 0xe0c5338aff1e09 0x24f4035801912be)) (q (w 0x664fc82ef0026 0x28d2012c1d3005d 0x24f44f080250032 0x44a00cc0011486) (w 0xfec013c26500f6 0x27e41da812d1956 0x11dc0b08d308057 0x101c26183ef192e))) (q (q (w 0x350446b86e70482 0x5cc3a881b10892 0x299c29387a714d2 0xed400081050056) (w 0x4c4fc806505de 0x9c1b7402b8032 0x1940158c1f18b6 0x9e00c801313f2)) (q (w 0x235c37385371d45 0x1d440d884491a82 0x290c0a08a6902e6 0x16bc0008a35076a) (w 0x41778065004e 0x9e4fc80190026 0xe9c1fe807b07f5 0x27e401383b505de)))) (q (q (q (w 0x3c82009c0190026 0x6a40d284a309d6 0x178c0e281c70c82 0x174030800f14ce) (w 0x296c50880f302fa 0x24f4102857b026e 0x290c00989770c0e 0x1c9c1d740198002)) (q (w 0x96c02c838314ce 0x15ec1a58bc314fa 0x4c4bb8607127a 0xbbc0008a430846) (w 0x31ec22f402793f2 0x4a427a817d0c82 0x2782015ca27122e 0x644af802705c2))) (q (q (w 0x79451a802b13f2 0x20145768861112e 0x222c54287f90fa6 0x108c0eb888f110e) (w 0x8142bd813714aa 0x4c4bb8607127a 0x42d88a271486 0xbfc09884ee8033)) (q (w 0x8142bd8137087e 0x50a013c34b0c0e 0x19fc320841f0bbe 0x20ec5d2889d14fe) (w 0x9c48f8811137e 0x342c52684e9085a 0x1e9c16e8a6900de 0x278422082f70696))))) (q (q (q (q (w 0x15ec09b8a5b1422 0x25dc303893d040a 0x299c3348a270026 0xbbc0008a43001e) (w 0x1bca013c01913f2 0x644fc802700a6 0x256200cc0011486 0x50c664869f01ee)) (q (w 0x17a412e840d0852 0x6d453f8a5d0cfe 0x2a14458810308e2 0x1fcc3f88a791512) (w 0x181c102857b026e 0x9e322834b05ee 0x1f6c20984f31aa5 0x29742a685df0d3e))) (q (q (w 0x2a1445884710106 0x39c46781830c0e 0xd2c2bd802702fe 0x1f6a015c205026e) (w 0x20c09d85df046a 0x4dc46781830c0e 0x2e3a016c2050af6 0x3d0c1d28cc9047a)) (q (w 0xb4447883d036a 0x39c0158829112e 0x84013817f119e 0x28d40358a4d0e56) (w 0x284417b834b004a 0x8142bd813714b6 0x112c0098977127a 0x290c71f8a550032)))) (q (q (q (w 0xa411640278002 0x27e453383831b46 0x178c00887828053 0x2bfc53440118e4e) (w 0x444af802b8366 0x2a14450854d0df6 0x1fcc3f887f911e2 0x24f4102857b026e)) (q (w 0x38fc17789770c0e 0x278401489f91486 0x40098019004e 0xdf420782588023) (w 0x3edc130822d055e 0x1e9c0be8a6900b2 0x15ec09b895f01e6 0x290c4bb893d040a))) (q (q (w 0x4c01489f905de 0xac00c806b0002 0x25dc49e8a7f083a 0x27844fc8a4305de) (w 0x440008013004e 0x377a016c01900d6 0x21c2748113009a 0x190402c8c351f6e)) (q (w 0x178c0be8a69038e 0x4dc4af80f30f4e 0x181c49e82050af6 0x27e41778a4312ee) (w 0x400980190052 0x2a1440288970056 0x1ac008802d111e 0x27844fc8a4305de))))))) (q (q (q (q (q (q (w 0x460008019004e 0x4451a80fb1f21 0x9c4f080290e4e 0x24f42bd81371c7e) (w 0x290c00989770c0e 0x2bfa008c0190002 0x28d4534895f00d6 0x278401287a70332)) (q (w 0xbbc00c893d0af6 0x290c0078a6713f2 0x18cc78240138002 0x440078a670026) (w 0x460008a4313f2 0x400887b50039 0x4e3da89728023 0x2cec5428301062d))) (q (q (w 0x660c087f30fe2 0x7600081b31485 0x44177852d002d 0x1bc1738260804b) (w 0x29da013c2ef0d82 0x8ac40783df0566 0x190427484f5122e 0x295408e8a85112e)) (q (w 0x189451382ef004e 0x1b0436840279486 0x4742a68a550df6 0x226444b88f1150a) (w 0x245c22084f50c82 0x9c005807d02a2 0x442f181ff002e 0x289c17787270efe)))) (q (q (q (w 0x944bb86070c4a 0x1bca013c0011486 0x290c013895f015e 0x1bca013c0110002) (w 0x3436f40298a5a 0x3617786c112fa 0x1ac00681ad0391 0xbbc04082610002)) (q (w 0x242c62a400d8022 0x15bc5d681011106 0x178c0068a350a0e 0x181c00b80af12be) (w 0x98411d802912ee 0x290c17780270102 0x1dfc4fc80110002 0x27e2006c0210e4e))) (q (q (w 0x2c01e4017804a 0x74534815107de 0x5244f0812b0022 0x25dc17780011486) (w 0x4c00689f9002e 0x7aa005c0011486 0x59a006c60f0352 0x63a008c00b0002)) (q (w 0x15244fd40178696 0x762bb8199027a 0x864fe80c71281 0x9649f80c713f5) (w 0x9e49880c713d9 0x2912014c08f1265 0x59c4fd402b83f6 0x113c3d38a46805b))))) (q (q (q (q (w 0xc600580010056 0x295a019d01d0045 0x2c5ca8001138e 0x641418180806b) (w 0x6609e84230afe 0x181439181f9002d 0xc448c890f120e 0x1f4c640827e806f)) (q (w 0x2e645e1888f04b6 0x88c39140398c0a 0xdc1788038807b 0x70c00c805900c6) (w 0xc401a84230afe 0xde0b389e28033 0x6401cc00b0002 0x8543028a7a8033))) (q (q (w 0x10e2bf890500c6 0x12e00580010059 0x12c298838312f1 0x70c09e80f30086) (w 0x10e01884230afe 0xb4298803d12c1 0x250a01ec00b0002 0x10c01e89790ede)) (q (w 0xc4211857f0386 0x640798b4901e6 0x6601a800b1776 0xda01ec13d087d) (w 0x45dd80190696 0x96c21940198016 0xa0417b813d00b2 0xec4f2803f04c2)))) (q (q (q (w 0x16dc1778b5114d6 0x12c0058b950062 0x640188bbb0afe 0x2d4416140378016) (w 0x5d45dd8019006e 0x8c01640198016 0x6600580010032 0x14c44bd402d8f4e)) (q (w 0x66402c896314fa 0x2794161842304c2 0x1d845a88f1b0076 0x15fc005817505de) (w 0x42448740378062 0xd5c3fb86750302 0x4f44fe857f09c6 0x181c1028016807f))) (q (q (w 0x5e2bf803f12d6 0x1a743b488ef0f05 0xe5c36f879905da 0x127c0038e390d8e) (w 0x1d142fe8f390c5e 0x18c038890e807f 0xba464b404380b2 0x1f042fe8ef3007e)) (q (w 0x15fc393813914f6 0xbdc00587450846 0x39c07b8031027a 0x1b1c27d84e6807f) (w 0x1a44208007088e 0x8544878071012e 0x2c5ca800103f2 0x138c021803f09c6)))))) (q (q (q (q (q (w 0x38c4fe89f50896 0x1dfc00e894d002e 0x2c5ca89f30846 0xbc41f340178062) (w 0x96c3e9890f171e 0x2f0c447805900c6 0x25ac3038a7f14fa 0x273c2688423002e)) (q (w 0x38ec1f0803713e6 0x4225857f1776 0x2c0188175172a 0x5e01680190e4e) (w 0x27ac4f68ed513f9 0x2c01680170046 0x5d40008032802f 0xba00cc51d0016))) (q (q (w 0x64018801d872a 0x1ebc00bc00b002e 0x40b38a6a8033 0x29c4003402d8016) (w 0x1b1c14d8a5f0ef6 0x1e7c65d8df30f3a 0xe6c2fe85ff0c06 0xf42a883970732)) (q (w 0x16dc1f08355042e 0xc409e800b172a 0xc401a8423005a 0x1c448c4033802e) (w 0x62201bc05900c6 0xbb464b83350536 0x1fc47798a89150a 0xdc53d81830bfa)))) (q (q (q (w 0x297c211813d09c6 0x25e4303805e806f 0x444b08217006e 0xd5401980f7005a) (w 0xd42a4842305ee 0x2c5ca85b70032 0x4600b8031027a 0xb2019d02b1471)) (q (w 0x112c01980110e8a 0x2c00c81750002 0x2cd4071815a8023 0x1c24395831512c6) (w 0x168c0358b8314a2 0xd545358a2b042e 0x2c018813d05ee 0xb40618b4e805b))) (q (q (w 0x28da016c00b002e 0x4008802d02ce 0x5a008c00b0032 0x15ec01c80110f6a) (w 0x2eec00b87b50062 0x1ed401740118016 0x460088031002e 0x843d381670049)) (q (w 0x5e400080110016 0x2d4400080110052 0x180c1e140018016 0x14000400b8bfe) (w 0x46132833e8003 0x11c02082bf06dd 0xbbc129828104c2 0x118200bc0010552))))) (q (q (q (q (w 0x2d8c53340198002 0x36c0db4025800a 0x940008b630053 0x47c012c0250032) (w 0x27ea016c00514ce 0x5e0168d29002e 0x5c016802502cd 0x9618e8932802f)) (q (w 0x3628685d70019 0xdea016c30701ad 0x1ed400b40318002 0xb6000802c8067) (w 0x94c13090050501 0x4154802d05de 0xd6002803313f2 0xa04129804706dd))) (q (q (w 0xaa401682ef04c2 0xcc00b83950002 0xf4c0144017806a 0x1ed41d140338002) (w 0x9600080250066 0x1449e806d13f1 0x4c00080250067 0x960008033000a)) (q (w 0xbc53380291485 0x28d401889f90f6a 0xa60028001002e 0xbc53380db1485) (w 0xce0008017146a 0xd61e987b5036e 0xde00082ef01a9 0x38c470c80d11485)))) (q (q (q (w 0x1d452a8015028e 0x98414085bb008e 0x278415482ef061e 0x5c51a80330e4a) (w 0x29a2019c001144e 0x6453387a7006e 0xe6002803513f2 0x299c3d3803314d1)) (q (w 0xd44fc80390032 0xa44af8f3f0bba 0x5c51a802502ea 0x6e43b34025800a) (w 0x5c4c080010746 0xa601280010746 0x9e00b87b5004d 0x2d440a087b50041))) (q (q (w 0x30a418e8029004e 0x1e9c0144021804a 0x860128021200e 0x37b40d587af013d) (w 0x8c00b89ed146e 0xaa013c0010896 0x94013802f1bda 0x5c4c08a36804f)) (q (w 0xce00083728053 0xd60178df50055 0x9e01280270052 0x27b400b8b5104e5) (w 0xc1c1b74029802e 0x34c19180eb0092 0x258c600803301c6 0x291c09e80bb0a0e))))))))) (q (q (q (q (q (q (w 0xaa45a88ded0f4e 0xa42ed87250b0e 0xd3c10b844b0046 0x112c01183950002) (w 0x8422580231766 0x38ea010c027004a 0x92013c7610e92 0x84000801702e2)) (q (w 0x96017802a8043 0xc8a014c0051469 0x41bc402f8002 0xe6000810e8067) (w 0xc0a01ec0010241 0x41ba403f8002 0x10e00084b68083 0x3f2023c001066d))) (q (q (w 0x4294404b8002 0x13e0008384809b 0x3e2028c001091d 0x41d140538002) (w 0x16600083f680ab 0xaa202dc0010dc1 0x4036405d8002 0x186000824880bf)) (q (w 0x1142031c0010485 0x402440658002 0x19e00083508093 0x382035c0010159) (w 0x944d640018002 0x144fc4025852e 0x1be132840480db 0x28dc72d80470e0e)))) (q (q (q (w 0x8402e803f002e 0x299c037804680e3 0x2eec010805d007e 0x1be0108757000a) (w 0x1c403780050049 0x2eec51a4025802e 0x5e0108017000a 0xa02037c7b50049)) (q (w 0x1c6177804304ca 0x843ab806700d9 0x1d5c033839500de 0x96012806f0042) (w 0x8402e807100d9 0x1c44f7801d00de 0x5c037802100ba 0x1e240db4017804a))) (q (q (w 0xe401e836e803b 0xf4030802e8043 0x640028884804b 0xbe6fa801d803a) (w 0x7401787a70055 0xbe2a181668057 0x1e9c00e83450056 0xbc3d380548073)) (q (w 0xbbc1d5888c805f 0x108c32286871db2 0x150c0b38a4f14ae 0x5c09e8577172a) (w 0x8c015802f0c0a 0x8e3d38039003a 0x1d843a5801913c5 0x1e9c0118039003a))))) (q (q (q (q (w 0x27e402f893c803b 0x1c02989868047 0x1ac37f80650f2e 0x192c1e9874f0002) (w 0x290c5338a690cd2 0x29a40268017003a 0x740028a4314ce 0x1ed40028a67001e)) (q (w 0xdbc0258c1c8003 0xfc1e38010800f 0x84003400f8ea2 0x18c05440078ea2) (w 0xd0c19f8045169a 0x940278007022e 0x1e0078751007e 0x29a4000800314a9))) (q (q (w 0x4c00e80051486 0x1140544001800a 0x122001c02d06de 0x84023804105be) (w 0x4535876100b6 0x28e401d87b5003a 0xd40008b51003a 0x29a2000c7b50002)) (q (w 0x289a007c01d000a 0x400289f9006e 0xcc1884011801e 0x1a413380568027) (w 0x14e401085550aae 0x7c6ba81e31a22 0x1c44068802509fe 0xcc36484bd0eda)))) (q (q (q (w 0xc4009822d0086 0x2743a7864b00b2 0x8c0ba85110012 0x44fc800f00a2) (w 0x2c6b94009802e 0x217442d84af1162 0x4a427a84c708c6 0x4f42c8844b122e)) (q (w 0x742118a4d0d0e 0x13ac1e1400b802e 0x22d444b8d6f0c82 0x222c5428a79001a) (w 0x25dc3038a7f110e 0x1a1c211800b0446 0x7e42c88a4d0c8a 0x2e00b801d0bc6))) (q (q (w 0x3652a803312f9 0x257c00c8a670016 0xbbc0048a430062 0x8c4fc89e100a2) (w 0xf840078001000a 0xa400880170896 0x2d3403180028013 0x1d440f78eab0686)) (q (w 0x1a001c03f004a 0x1d44001864b00ce 0x5c00780290012 0x1401b89f88007) (w 0x6a003c001001e 0x22ac49b8d0d1ade 0x21fc40288b110c2 0x72c05c888310f2)))))) (q (q (q (w 0x3cfc4af822d1996 0x19143a086870062 0x7e452a89770bb6 0x14404e801314ce) (w 0x1ca45088a5b0032 0x8c2c389f902ea 0x1452683f90002 0x289c00b8003001e)) (q (w 0x2600289e1000e 0x1c51383650019 0x44fc8a4d05de 0x5c001800f000a) (w 0x2452189ad027a 0x144f080010046 0x19a001c0030a3a 0x144fc80030ea2))) (q (q (w 0x2a1c001c001001e 0xa000c01d0002 0x82002c00101d2 0x16c00a828104ce) (w 0xc5ca876105de 0x7451c803b0002 0x1c3a58066800f 0xa003c0010006)) (w 0x14000805f004e 0xc5a880070a3a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h20 h48 h64 h81 h92 h94 h112 h116 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2721343 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3454,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z782,Z4080,Z782,Z782⟩,Z1732,(R u48 Z2385 48)⟩,⟨⟨Z187,Z3713,Z187,Z187⟩,(R (R Z1037 u92 92) u116 116),(R Z1870 u116 116),(R Z2644 u116 116)⟩,⟨⟨Z478,Z3888,Z478,Z478⟩,Z1256,(R u120 Z2056 120),(R u57 Z2928 57)⟩,⟨⟨Z589,Z3985,Z589,Z589⟩,(R u94 Z1541 94),Z2233,(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z809,Z4106,Z809,Z809⟩,Z1771,Z2427⟩,⟨⟨Z308,Z3764,Z308,Z308⟩,(R u21 Z1080 21),(R u37 Z1906 37),Z2771⟩,⟨⟨Z505,Z3920,Z505,Z505⟩,(R u94 Z1331 94),Z2135,(R u57 Z2950 57)⟩,⟨⟨(R Z617 u92 92),(R Z4022 u20 20),(R Z617 u92 92),(R Z617 u92 92)⟩,Z1565,Z2259,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3585,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z906 u20 20),Z4128,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1812,(R u48 Z2457 48)⟩,⟨⟨Z378,Z3817,Z378,Z378⟩,(R u85 Z1156 85),(R u101 Z1940 101),(R u120 Z2837 120)⟩,⟨⟨Z525,Z3939,Z525,Z525⟩,(R Z1390 u92 92),(R Z2169 u122 122),(R u57 Z3014 57)⟩,⟨⟨Z678,Z4040,Z678,Z678⟩,Z1592,Z2299,Z3321⟩⟩,⟨⟨⟨Z156,Z3656,Z156,Z156⟩,⟨(R Z957 u20 20),Z4159,(R Z957 u20 20),(R Z957 u20 20)⟩,Z1842,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z455,Z3863,Z455,Z455⟩,Z1216,(R u101 Z1998 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z550,Z3959,Z550,Z550⟩,(R u21 Z1461 21),Z2217,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨Z748,Z4062,Z748,Z748⟩,Z1659,(R u48 Z2344 48),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u48 Z787 48),Z4084,(R u48 Z787 48),(R u48 Z787 48)⟩,Z1750,(R u48 Z2390 48)⟩,⟨⟨Z258,Z3719,Z258,Z258⟩,(R (R Z1041 u92 92) u116 116),(R u37 (R Z1888 u5 5) 37),Z2655⟩,⟨⟨Z488,(R Z3900 u20 20),Z488,Z488⟩,(R u121 Z1274 121),(R u57 Z2070 57),(R u121 Z2937 121)⟩,⟨⟨Z595,Z3997,Z595,Z595⟩,(R u94 Z1545 94),Z2237,Z3211⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3563,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z817,Z4112,Z817,Z817⟩,Z1782,(R Z2431 u112 112)⟩,⟨⟨Z332,Z3778,Z332,Z332⟩,(R u85 Z1103 85),(R u37 Z1912 37),(R u120 Z2791 120)⟩,⟨⟨Z511,Z3925,Z511,Z511⟩,Z1349,Z2141,(R u57 Z2954 57)⟩,⟨⟨Z622,(R Z4027 u20 20),Z622,Z622⟩,Z1572,Z2269,(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z923,Z4141,Z923,Z923⟩,Z1817,(R u121 Z2516 121)⟩,⟨⟨Z404,Z3824,Z404,Z404⟩,(R u85 Z1167 85),(R u37 Z1961 37),(R u120 Z2841 120)⟩,⟨⟨Z531,Z3944,Z531,Z531⟩,Z1395,Z2191,(R u121 Z3028 121)⟩,⟨⟨(R u94 Z707 94),Z4047,(R u94 Z707 94),(R u94 Z707 94)⟩,Z1598,(R u101 Z2316 101),Z3327⟩⟩,⟨⟨⟨Z173,Z3663,Z173,Z173⟩,⟨Z969,Z4166,Z969,Z969⟩,Z1848,Z2594⟩,⟨⟨Z463,Z3868,Z463,Z463⟩,(R u120 Z1221 120),Z2011,(R u57 Z2914 57)⟩,⟨⟨Z556,Z3965,Z556,Z556⟩,(R u94 (R u85 Z1481 85) 94),Z2221,Z3105⟩,⟨⟨Z759,Z4066,Z759,Z759⟩,(R u37 (R u1 Z1678 1) 37),Z2349,Z3408⟩⟩⟩,⟨⟨⟨⟨Z35,Z3500,Z35,Z35⟩,⟨(R u48 Z792 48),Z4097,(R u48 Z792 48),(R u48 Z792 48)⟩,Z1754,Z2399⟩,⟨⟨(R Z270 u5 5),Z3735,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1060 85),(R u101 Z1892 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z496,Z3904,Z496,Z496⟩,Z1296,(R u121 Z2093 121),(R u121 Z2941 121)⟩,⟨⟨Z602,Z4011,Z602,Z602⟩,(R u94 Z1550 94),(R u48 Z2241 48),Z3231⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z827 u112 112),Z4117,(R Z827 u112 112),(R Z827 u112 112)⟩,Z1797,(R u48 Z2439 48)⟩,⟨⟨Z346,Z3784,Z346,Z346⟩,(R u85 Z1109 85),(R u101 Z1932 101),(R u120 Z2795 120)⟩,⟨⟨Z516,Z3929,Z516,Z516⟩,Z1363,Z2154,(R u57 Z3000 57)⟩,⟨⟨Z648,(R Z4032 u20 20),Z648,Z648⟩,Z1583,(R Z2274 u112 112),(R u64 (R u48 Z3276 48) 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z928,Z4147,Z928,Z928⟩,Z1822,Z2562⟩,⟨⟨(R u1 Z411 1),Z3835,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1171 85),(R u37 Z1972 37),Z2852⟩,⟨⟨Z541,Z3948,Z541,Z541⟩,Z1401,Z2195,(R u121 Z3038 121)⟩,⟨⟨Z719,Z4051,Z719,Z719⟩,Z1605,(R u48 Z2330 48),Z3337⟩⟩,⟨⟨⟨Z177,Z3670,Z177,Z177⟩,Z979,Z1857,Z2615⟩,⟨⟨Z470,Z3874,Z470,Z470⟩,(R u120 Z1227 120),Z2024,(R u57 Z2919 57)⟩,⟨⟨Z560,Z3971,Z560,Z560⟩,(R u94 Z1530 94),Z2225,(R u57 Z3118 57)⟩,⟨⟨Z772,Z4071,Z772,Z772⟩,(R u101 (R u65 Z1704 65) 101),Z2372,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3519,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z804,Z4101,Z804,Z804⟩,Z1761,Z2421⟩,⟨⟨Z289,Z3759,Z289,Z289⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1898 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z500,Z3916,Z500,Z500⟩,Z1312,(R u121 Z2106 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z613,(R Z4018 u20 20),Z613,Z613⟩,Z1554,Z2252,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3577,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4123,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1801,(R u64 (R u48 Z2447 48) 64)⟩,⟨⟨Z353,Z3792,Z353,Z353⟩,Z1129,(R u101 Z1936 101),Z2806⟩,⟨⟨Z520,Z3934,Z520,Z520⟩,Z1367,(R Z2164 u122 122),(R u57 Z3010 57)⟩,⟨⟨(R Z666 u69 69),Z4036,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1587,(R u37 Z2285 37),(R u64 (R Z3286 u56 56) 64)⟩⟩,⟨⟨⟨Z141,Z3651,Z141,Z141⟩,⟨(R Z934 u81 81),Z4153,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1831,Z2574⟩,⟨⟨(R u65 Z437 65),Z3858,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1204 u20 20) u56 56),(R u101 Z1987 101),(R u120 Z2895 120)⟩,⟨⟨Z545,Z3953,Z545,Z545⟩,Z1410,Z2205,Z3052⟩,⟨⟨Z737,Z4055,Z737,Z737⟩,(R u94 Z1635 94),(R u48 Z2340 48),Z3349⟩⟩,⟨⟨⟨Z182,Z3707,Z182,Z182⟩,Z1016,Z1866,Z2639⟩,⟨⟨Z474,Z3881,Z474,Z474⟩,(R u57 Z1242 57),(R u120 Z2043 120),(R u57 Z2923 57)⟩,⟨⟨Z579,Z3979,Z579,Z579⟩,(R u94 Z1537 94),(R u48 Z2229 48),(R u121 Z3138 121)⟩,⟨⟨Z777,Z4076,Z777,Z777⟩,Z1726,(R Z2377 u112 112),Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z783,Z4081,Z783,Z783⟩,Z1734,(R u48 Z2387 48)⟩,⟨⟨Z188,Z3715,Z188,Z188⟩,(R Z1038 u116 116),(R u37 Z1873 37),(R Z2645 u116 116)⟩,⟨⟨Z479,Z3895,Z479,Z479⟩,(R u121 Z1265 121),(R Z2059 u112 112),(R u57 Z2929 57)⟩,⟨⟨Z590,Z3987,Z590,Z590⟩,(R u94 Z1542 94),(R u48 Z2234 48),(R Z3183 u30 30)⟩⟩,⟨⟨⟨Z61,Z3546,Z61,Z61⟩,⟨Z811,Z4107,Z811,Z811⟩,Z1773,Z2428⟩,⟨⟨Z309,Z3774,Z309,Z309⟩,(R u21 Z1082 21),(R u37 Z1909 37),(R Z2776 u56 56)⟩,⟨⟨Z506,(R Z3922 u20 20),Z506,Z506⟩,(R (R Z1338 u92 92) u122 122),Z2138,(R u57 Z2951 57)⟩,⟨⟨Z618,(R Z4023 u20 20),Z618,Z618⟩,Z1566,Z2263,Z3263⟩⟩,⟨⟨⟨Z113,Z3606,Z113,Z113⟩,⟨Z920,Z4130,Z920,Z920⟩,Z1813,Z2488⟩,⟨⟨Z400,Z3820,Z400,Z400⟩,(R u85 Z1157 85),(R u101 Z1941 101),(R u120 Z2838 120)⟩,⟨⟨Z528,Z3940,Z528,Z528⟩,(R Z1391 u92 92),Z2170,(R u57 Z3015 57)⟩,⟨⟨(R Z692 u30 30),Z4042,(R Z692 u30 30),(R Z692 u30 30)⟩,Z1595,(R u101 Z2304 101),Z3322⟩⟩,⟨⟨⟨Z159,Z3658,Z159,Z159⟩,⟨(R Z959 u20 20),Z4160,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1843,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z459,Z3864,Z459,Z459⟩,(R u120 Z1217 120),(R u101 Z1999 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z551,Z3960,Z551,Z551⟩,(R u21 Z1467 21),Z2218,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z749,Z4063,Z749,Z749⟩,(R u37 (R u1 Z1666 1) 37),(R u48 Z2345 48),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3465,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z788,Z4087,Z788,Z788⟩,Z1751,(R u48 Z2391 48)⟩,⟨⟨Z261,Z3721,Z261,Z261⟩,(R u21 Z1046 21),(R u101 Z1889 101),Z2661⟩,⟨⟨Z489,Z3901,Z489,Z489⟩,(R u121 Z1277 121),(R u57 Z2074 57),(R u121 Z2938 121)⟩,⟨⟨Z596,Z4001,Z596,Z596⟩,(R u94 Z1546 94),Z2238,(R u64 Z3213 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z820,Z4113,Z820,Z820⟩,Z1785,(R Z2432 u112 112)⟩,⟨⟨Z334,Z3780,Z334,Z334⟩,(R u94 (R u85 Z1104 85) 94),(R u37 Z1913 37),(R u120 Z2792 120)⟩,⟨⟨Z512,Z3926,Z512,Z512⟩,Z1352,Z2142,(R u57 Z2955 57)⟩,⟨⟨(R Z642 u5 5),(R Z4028 u20 20),(R Z642 u5 5),(R Z642 u5 5)⟩,Z1577,(R Z2270 u112 112),(R u64 (R u48 Z3270 48) 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z924,Z4142,Z924,Z924⟩,Z1818,(R Z2537 u81 81)⟩,⟨⟨Z405,Z3825,Z405,Z405⟩,(R u85 Z1168 85),(R u37 Z1962 37),(R u120 Z2842 120)⟩,⟨⟨Z532,Z3945,Z532,Z532⟩,Z1397,Z2192,(R u121 Z3029 121)⟩,⟨⟨(R u94 Z709 94),Z4048,(R u94 Z709 94),(R u94 Z709 94)⟩,Z1599,(R u101 Z2317 101),Z3328⟩⟩,⟨⟨⟨Z174,Z3665,Z174,Z174⟩,⟨Z970,Z4167,Z970,Z970⟩,Z1851,Z2604⟩,⟨⟨Z465,Z3870,Z465,Z465⟩,(R u120 Z1223 120),(R u48 Z2016 48),(R u57 Z2916 57)⟩,⟨⟨Z557,Z3966,Z557,Z557⟩,(R u85 Z1487 85),Z2222,(R u57 Z3106 57)⟩,⟨⟨Z760,Z4067,Z760,Z760⟩,(R u101 (R u65 Z1692 65) 101),Z2361,Z3410⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3501,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u48 Z793 48),Z4098,(R u48 Z793 48),(R u48 Z793 48)⟩,Z1755,Z2401⟩,⟨⟨Z284,Z3752,Z284,Z284⟩,(R u85 Z1062 85),(R u101 Z1894 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z497,Z3906,Z497,Z497⟩,(R Z1309 u30 30),(R u121 Z2096 121),(R u121 Z2942 121)⟩,⟨⟨Z604,Z4013,Z604,Z604⟩,(R u94 Z1551 94),(R u48 Z2242 48),Z3237⟩⟩,⟨⟨⟨Z88,Z3570,Z88,Z88⟩,⟨(R u21 (R u1 Z836 1) 21),Z4119,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1798,(R u64 (R u48 Z2441 48) 64)⟩,⟨⟨(R Z348 u69 69),Z3786,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u94 (R u85 Z1110 85) 94),(R u101 Z1933 101),Z2796⟩,⟨⟨Z517,Z3930,Z517,Z517⟩,Z1364,Z2156,(R u57 Z3001 57)⟩,⟨⟨Z651,(R Z4033 u20 20),Z651,Z651⟩,Z1584,(R Z2275 u112 112),(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3635,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z929,Z4148,Z929,Z929⟩,Z1824,Z2563⟩,⟨⟨(R u1 Z417 1),Z3840,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1180,(R u37 Z1974 37),Z2858⟩,⟨⟨Z542,Z3949,Z542,Z542⟩,Z1404,Z2196,(R u121 Z3039 121)⟩,⟨⟨Z724,Z4052,Z724,Z724⟩,Z1606,Z2335,Z3339⟩⟩,⟨⟨⟨Z179,Z3672,Z179,Z179⟩,Z980,Z1859,Z2616⟩,⟨⟨Z471,Z3875,Z471,Z471⟩,(R u120 Z1228 120),(R u48 Z2026 48),(R u57 Z2920 57)⟩,⟨⟨Z564,Z3973,Z564,Z564⟩,(R u94 Z1532 94),Z2226,Z3129⟩,⟨⟨Z773,Z4072,Z773,Z773⟩,Z1712,Z2373,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3521,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z805,Z4102,Z805,Z805⟩,Z1763,Z2424⟩,⟨⟨(R Z298 u69 69),Z3760,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1076,(R u101 Z1901 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z501,Z3917,Z501,Z501⟩,(R Z1313 u30 30),(R u121 Z2109 121),(R u57 Z2947 57)⟩,⟨⟨(R Z614 u92 92),(R Z4019 u20 20),(R Z614 u92 92),(R Z614 u92 92)⟩,Z1558,Z2253,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z883,Z4125,Z883,Z883⟩,Z1808,(R u64 (R u48 Z2449 48) 64)⟩,⟨⟨Z359,Z3810,Z359,Z359⟩,(R u21 Z1140 21),(R u101 Z1937 101),Z2823⟩,⟨⟨Z521,Z3935,Z521,Z521⟩,Z1384,(R Z2166 u122 122),(R u57 Z3011 57)⟩,⟨⟨(R Z668 u69 69),Z4037,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1588,(R u37 Z2287 37),Z3317⟩⟩,⟨⟨⟨Z148,Z3652,Z148,Z148⟩,⟨Z936,Z4156,Z936,Z936⟩,Z1837,Z2577⟩,⟨⟨(R u65 Z440 65),Z3859,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1205 u20 20) u56 56),(R u101 Z1995 101),(R u120 Z2901 120)⟩,⟨⟨Z546,Z3954,Z546,Z546⟩,Z1413,Z2206,(R u64 Z3069 64)⟩,⟨⟨Z743,Z4057,Z743,Z743⟩,Z1640,(R u48 Z2341 48),Z3351⟩⟩,⟨⟨⟨Z183,Z3708,Z183,Z183⟩,Z1018,(R Z1867 u116 116),(R Z2641 u116 116)⟩,⟨⟨Z475,Z3882,Z475,Z475⟩,(R u57 Z1245 57),(R u120 Z2047 120),(R u57 Z2924 57)⟩,⟨⟨Z586,Z3980,Z586,Z586⟩,(R u94 Z1538 94),(R u48 Z2230 48),(R u121 Z3143 121)⟩,⟨⟨Z778,Z4077,Z778,Z778⟩,Z1727,(R Z2379 u112 112),Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u48 Z784 48),Z4082,(R u48 Z784 48),(R u48 Z784 48)⟩,Z1735,(R u48 Z2388 48)⟩,⟨⟨Z189,Z3716,Z189,Z189⟩,(R (R Z1039 u92 92) u116 116),(R u37 Z1875 37),Z2649⟩,⟨⟨Z480,Z3896,Z480,Z480⟩,(R u121 Z1268 121),Z2064,(R u121 Z2935 121)⟩,⟨⟨Z591,Z3993,Z591,Z591⟩,(R u94 Z1543 94),(R u48 Z2235 48),(R u94 Z3204 94)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3547,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z814,Z4108,Z814,Z814⟩,Z1774,(R Z2429 u112 112)⟩,⟨⟨(R Z323 u5 5),Z3775,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1083 21),(R u37 Z1910 37),(R Z2777 u56 56)⟩,⟨⟨Z508,Z3923,Z508,Z508⟩,Z1341,Z2139,(R u57 Z2952 57)⟩,⟨⟨Z619,(R Z4024 u20 20),Z619,Z619⟩,Z1570,Z2264,(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3608,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z921,Z4131,Z921,Z921⟩,Z1814,(R u57 Z2490 57)⟩,⟨⟨Z402,Z3821,Z402,Z402⟩,(R u85 Z1159 85),(R u37 Z1959 37),(R u120 Z2839 120)⟩,⟨⟨Z529,Z3941,Z529,Z529⟩,(R Z1392 u92 92),Z2183,(R u121 Z3026 121)⟩,⟨⟨(R Z694 u30 30),Z4043,(R Z694 u30 30),(R Z694 u30 30)⟩,Z1596,(R u101 Z2310 101),Z3323⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3660,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z967,Z4161,Z967,Z967⟩,Z1844,(R Z2592 u122 122)⟩,⟨⟨Z460,Z3866,Z460,Z460⟩,(R u120 Z1218 120),(R u101 Z2000 101),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z554,(R Z3963 u20 20),Z554,Z554⟩,(R u94 (R u85 Z1475 85) 94),Z2219,(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨Z755,Z4064,Z755,Z755⟩,(R u37 (R u1 Z1672 1) 37),Z2347,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3467,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z789,Z4089,Z789,Z789⟩,Z1752,(R u48 Z2392 48)⟩,⟨⟨Z262,Z3722,Z262,Z262⟩,(R u21 Z1057 21),(R u101 Z1890 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z492,Z3902,Z492,Z492⟩,(R u121 Z1280 121),(R u57 Z2076 57),(R u121 Z2939 121)⟩,⟨⟨Z598,Z4003,Z598,Z598⟩,(R u94 Z1547 94),Z2239,(R u64 Z3220 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z825 u112 112),Z4114,(R Z825 u112 112),(R Z825 u112 112)⟩,Z1788,(R Z2433 u112 112)⟩,⟨⟨Z335,Z3782,Z335,Z335⟩,(R u85 Z1106 85),(R u37 Z1915 37),(R u120 Z2793 120)⟩,⟨⟨Z513,Z3927,Z513,Z513⟩,Z1358,Z2143,(R u57 Z2956 57)⟩,⟨⟨(R Z644 u5 5),(R Z4029 u20 20),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1580,(R Z2271 u112 112),(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z925,Z4145,Z925,Z925⟩,Z1819,Z2541⟩,⟨⟨Z406,Z3830,Z406,Z406⟩,(R u85 Z1169 85),(R u37 Z1969 37),Z2849⟩,⟨⟨Z538,Z3946,Z538,Z538⟩,Z1398,Z2193,(R u121 Z3036 121)⟩,⟨⟨(R u94 Z714 94),Z4049,(R u94 Z714 94),(R u94 Z714 94)⟩,Z1600,Z2325,Z3329⟩⟩,⟨⟨⟨Z175,Z3666,Z175,Z175⟩,Z971,Z1853,Z2607⟩,⟨⟨Z466,Z3871,Z466,Z466⟩,Z1225,(R u48 Z2020 48),(R u57 Z2917 57)⟩,⟨⟨Z558,Z3969,Z558,Z558⟩,(R u94 Z1527 94),Z2223,(R u57 Z3111 57)⟩,⟨⟨Z768,Z4068,Z768,Z768⟩,(R u101 (R u65 Z1698 65) 101),Z2362,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3505,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u48 Z795 48),Z4099,(R u48 Z795 48),(R u48 Z795 48)⟩,Z1758,Z2408⟩,⟨⟨Z286,Z3756,Z286,Z286⟩,(R u85 Z1064 85),(R u101 Z1895 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z498,Z3908,Z498,Z498⟩,(R Z1310 u30 30),(R u121 Z2100 121),(R u121 Z2943 121)⟩,⟨⟨Z609,Z4015,Z609,Z609⟩,(R u94 Z1552 94),Z2243,Z3251⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3572,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4121,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1799,(R u64 (R u48 Z2443 48) 64)⟩,⟨⟨(R Z349 u69 69),Z3789,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u94 (R u85 Z1111 85) 94),(R u101 Z1934 101),Z2797⟩,⟨⟨Z518,Z3932,Z518,Z518⟩,Z1365,Z2158,(R u57 Z3002 57)⟩,⟨⟨Z660,Z4034,Z660,Z660⟩,Z1585,Z2276,(R u64 (R u48 Z3280 48) 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z930 u81 81),Z4151,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1825,Z2565⟩,⟨⟨Z429,Z3841,Z429,Z429⟩,Z1182,(R u101 Z1985 101),(R u120 Z2888 120)⟩,⟨⟨Z543,Z3950,Z543,Z543⟩,Z1406,Z2201,(R u121 Z3040 121)⟩,⟨⟨Z734,Z4053,Z734,Z734⟩,(R Z1627 u30 30),Z2336,Z3341⟩⟩,⟨⟨⟨Z180,Z3689,Z180,Z180⟩,(R Z985 u81 81),Z1862,Z2618⟩,⟨⟨Z472,Z3876,Z472,Z472⟩,Z1235,(R u48 Z2029 48),(R u57 Z2921 57)⟩,⟨⟨Z565,Z3974,Z565,Z565⟩,(R u94 Z1533 94),Z2227,(R u121 Z3132 121)⟩,⟨⟨Z775,Z4073,Z775,Z775⟩,Z1723,Z2374,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3522,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z806,Z4103,Z806,Z806⟩,Z1765,Z2425⟩,⟨⟨Z300,Z3762,Z300,Z300⟩,(R u21 Z1077 21),(R u101 (R Z1904 u69 69) 101),Z2753⟩,⟨⟨Z503,Z3918,Z503,Z503⟩,(R Z1314 u30 30),Z2117,(R u57 Z2948 57)⟩,⟨⟨(R Z615 u92 92),(R Z4020 u20 20),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1559,Z2257,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3579,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z901,Z4126,Z901,Z901⟩,Z1809,(R u64 (R u48 Z2451 48) 64)⟩,⟨⟨Z365,Z3813,Z365,Z365⟩,(R u21 Z1142 21),(R u101 Z1938 101),Z2824⟩,⟨⟨Z522,Z3937,Z522,Z522⟩,(R Z1388 u92 92),(R Z2167 u122 122),(R u57 Z3012 57)⟩,⟨⟨(R Z669 u69 69),Z4038,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1589,(R u37 Z2291 37),Z3318⟩⟩,⟨⟨⟨Z150,Z3653,Z150,Z150⟩,⟨Z954,Z4157,Z954,Z954⟩,Z1839,Z2586⟩,⟨⟨(R u65 Z441 65),Z3861,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1213,(R u101 Z1996 101),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z547,Z3955,Z547,Z547⟩,(R Z1415 u20 20),Z2213,Z3076⟩,⟨⟨Z744,Z4058,Z744,Z744⟩,(R u94 Z1646 94),(R u48 Z2342 48),Z3359⟩⟩,⟨⟨⟨Z184,Z3710,Z184,Z184⟩,Z1027,(R Z1868 u116 116),(R Z2642 u116 116)⟩,⟨⟨Z476,Z3885,Z476,Z476⟩,(R u57 Z1248 57),(R u120 Z2049 120),(R u57 Z2926 57)⟩,⟨⟨Z587,(R Z3981 u20 20),Z587,Z587⟩,(R u94 Z1539 94),Z2231,(R u121 Z3144 121)⟩,⟨⟨Z779,Z4078,Z779,Z779⟩,Z1728,Z2382,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3460,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u48 Z786 48),Z4083,(R u48 Z786 48),(R u48 Z786 48)⟩,Z1749,(R u48 Z2389 48)⟩,⟨⟨Z247,Z3718,Z247,Z247⟩,(R (R Z1040 u92 92) u116 116),(R u37 Z1879 37),Z2650⟩,⟨⟨Z486,Z3897,Z486,Z486⟩,(R u121 Z1271 121),(R u57 Z2067 57),(R u121 Z2936 121)⟩,⟨⟨Z592,Z3995,Z592,Z592⟩,(R u94 Z1544 94),(R u48 Z2236 48),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3559,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z815,Z4111,Z815,Z815⟩,Z1775,(R Z2430 u112 112)⟩,⟨⟨Z331,Z3776,Z331,Z331⟩,(R u21 Z1086 21),(R u37 Z1911 37),(R u120 Z2790 120)⟩,⟨⟨Z510,Z3924,Z510,Z510⟩,Z1346,Z2140,(R u57 Z2953 57)⟩,⟨⟨Z621,(R Z4026 u20 20),Z621,Z621⟩,Z1571,Z2265,(R u64 (R u48 Z3267 48) 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z922,Z4132,Z922,Z922⟩,Z1815,Z2511⟩,⟨⟨Z403,Z3823,Z403,Z403⟩,(R u85 Z1166 85),(R u37 Z1960 37),(R u120 Z2840 120)⟩,⟨⟨Z530,(R Z3943 u20 20),Z530,Z530⟩,Z1393,Z2188,(R u121 Z3027 121)⟩,⟨⟨(R Z697 u30 30),Z4044,(R Z697 u30 30),(R Z697 u30 30)⟩,Z1597,(R u101 Z2311 101),Z3325⟩⟩,⟨⟨⟨Z172,Z3661,Z172,Z172⟩,⟨Z968,Z4165,Z968,Z968⟩,Z1845,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z462,Z3867,Z462,Z462⟩,Z1219,Z2009,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z555,Z3964,Z555,Z555⟩,(R u94 (R u85 Z1478 85) 94),Z2220,(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨Z757,Z4065,Z757,Z757⟩,(R u37 (R u1 Z1677 1) 37),Z2348,Z3395⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3489,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u48 Z790 48),Z4092,(R u48 Z790 48),(R u48 Z790 48)⟩,Z1753,Z2395⟩,⟨⟨Z264,Z3724,Z264,Z264⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1891 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z495,Z3903,Z495,Z495⟩,Z1288,(R u57 Z2080 57),(R u121 Z2940 121)⟩,⟨⟨Z600,Z4006,Z600,Z600⟩,(R u94 Z1549 94),(R u48 Z2240 48),(R u64 Z3221 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3568,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z826 u112 112),Z4116,(R Z826 u112 112),(R Z826 u112 112)⟩,Z1796,(R u64 (R u48 Z2438 48) 64)⟩,⟨⟨Z345,Z3783,Z345,Z345⟩,(R u94 (R u85 Z1107 85) 94),Z1931,(R u120 Z2794 120)⟩,⟨⟨Z515,Z3928,Z515,Z515⟩,Z1362,Z2147,Z2999⟩,⟨⟨Z645,(R Z4031 u20 20),Z645,Z645⟩,Z1582,(R Z2272 u112 112),(R u64 (R u48 Z3274 48) 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z927,Z4146,Z927,Z927⟩,Z1821,Z2557⟩,⟨⟨(R u1 Z408 1),Z3833,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1170 85),(R u37 Z1970 37),Z2850⟩,⟨⟨Z539,Z3947,Z539,Z539⟩,Z1400,Z2194,(R u121 Z3037 121)⟩,⟨⟨(R u94 Z716 94),Z4050,(R u94 Z716 94),(R u94 Z716 94)⟩,Z1603,Z2329,Z3331⟩⟩,⟨⟨⟨Z176,Z3668,Z176,Z176⟩,Z972,Z1855,Z2610⟩,⟨⟨Z469,Z3873,Z469,Z469⟩,(R u120 Z1226 120),(R u48 Z2022 48),(R u57 Z2918 57)⟩,⟨⟨Z559,Z3970,Z559,Z559⟩,(R u94 Z1529 94),(R u48 Z2224 48),(R u57 Z3117 57)⟩,⟨⟨Z771,Z4069,Z771,Z771⟩,(R u101 (R u65 Z1703 65) 101),Z2365,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3506,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u48 Z796 48),Z4100,(R u48 Z796 48),(R u48 Z796 48)⟩,Z1760,Z2420⟩,⟨⟨Z288,Z3758,Z288,Z288⟩,(R u85 Z1066 85),(R u101 Z1896 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z499,Z3915,Z499,Z499⟩,(R Z1311 u30 30),(R u121 Z2102 121),(R u121 Z2944 121)⟩,⟨⟨(R Z612 u92 92),(R Z4017 u20 20),(R Z612 u92 92),(R Z612 u92 92)⟩,Z1553,Z2251,Z3257⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4122,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1800,(R u64 (R u48 Z2445 48) 64)⟩,⟨⟨(R Z352 u69 69),Z3791,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1112 85),(R u101 Z1935 101),Z2804⟩,⟨⟨Z519,Z3933,Z519,Z519⟩,Z1366,Z2161,(R u57 Z3003 57)⟩,⟨⟨(R Z665 u69 69),Z4035,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1586,(R u37 Z2278 37),(R u64 (R u48 Z3283 48) 64)⟩⟩,⟨⟨⟨Z139,Z3645,Z139,Z139⟩,⟨(R Z932 u81 81),Z4152,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1830,Z2567⟩,⟨⟨(R u65 Z434 65),Z3854,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1190,(R u101 Z1986 101),(R u120 Z2889 120)⟩,⟨⟨Z544,Z3951,Z544,Z544⟩,Z1407,Z2203,(R u121 Z3041 121)⟩,⟨⟨Z736,Z4054,Z736,Z736⟩,(R u94 Z1634 94),Z2339,Z3345⟩⟩,⟨⟨⟨Z181,Z3696,Z181,Z181⟩,(R Z988 u81 81),(R Z1865 u116 116),Z2619⟩,⟨⟨Z473,Z3880,Z473,Z473⟩,(R u57 Z1239 57),(R Z2034 u56 56),(R u57 Z2922 57)⟩,⟨⟨Z573,Z3978,Z573,Z573⟩,(R u94 Z1536 94),(R u48 Z2228 48),(R u121 Z3137 121)⟩,⟨⟨Z776,Z4074,Z776,Z776⟩,Z1724,Z2375,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3524,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z808,Z4104,Z808,Z808⟩,Z1770,Z2426⟩,⟨⟨Z305,Z3763,Z305,Z305⟩,(R u21 Z1079 21),Z1905,Z2770⟩,⟨⟨Z504,Z3919,Z504,Z504⟩,(R u94 Z1319 94),Z2124,(R u57 Z2949 57)⟩,⟨⟨(R Z616 u92 92),(R Z4021 u20 20),(R Z616 u92 92),(R Z616 u92 92)⟩,Z1560,Z2258,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3582,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z903,Z4127,Z903,Z903⟩,Z1811,(R u64 (R u48 Z2454 48) 64)⟩,⟨⟨Z366,Z3816,Z366,Z366⟩,(R u21 Z1144 21),(R u101 Z1939 101),(R Z2830 u56 56)⟩,⟨⟨Z524,Z3938,Z524,Z524⟩,(R Z1389 u92 92),(R Z2168 u122 122),(R u57 Z3013 57)⟩,⟨⟨Z671,Z4039,Z671,Z671⟩,Z1591,(R u37 Z2294 37),Z3319⟩⟩,⟨⟨⟨Z154,Z3654,Z154,Z154⟩,⟨Z956,Z4158,Z956,Z956⟩,Z1840,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u65 Z446 65),Z3862,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u120 Z1215 120),(R u101 Z1997 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z548,Z3958,Z548,Z548⟩,Z1447,Z2214,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨Z747,Z4059,Z747,Z747⟩,(R (R Z1657 u92 92) u128 128),(R u48 Z2343 48),Z3372⟩⟩,⟨⟨⟨Z186,Z3712,Z186,Z186⟩,(R Z1036 u92 92),(R Z1869 u116 116),(R Z2643 u116 116)⟩,⟨⟨Z477,Z3887,Z477,Z477⟩,(R u57 Z1251 57),(R u120 Z2053 120),(R u57 Z2927 57)⟩,⟨⟨Z588,Z3983,Z588,Z588⟩,(R u94 Z1540 94),Z2232,Z3158⟩,⟨⟨(R u48 Z781 48),Z4079,(R u48 Z781 48),(R u48 Z781 48)⟩,Z1729,(R u48 Z2383 48),Z3452⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
