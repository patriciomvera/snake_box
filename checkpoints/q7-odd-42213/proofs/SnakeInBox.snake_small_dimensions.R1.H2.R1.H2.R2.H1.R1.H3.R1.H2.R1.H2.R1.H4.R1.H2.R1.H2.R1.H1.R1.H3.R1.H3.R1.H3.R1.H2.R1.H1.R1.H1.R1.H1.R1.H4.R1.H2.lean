import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1531963) (lf 68727060930661) (lf 138555109113976)) (node (lf 86321931657349) (lf 680003) (lf 16980598971) (lf 86321931657349)) (node (lf 105014166282391) (lf 16040845519) (lf 3424597) (lf 105014166282391)) (node (lf 128655344124076) (lf 14967070879) (lf 16643981347) (lf 128655344124076))) (node (node (lf 7231862348606289805445) (lf 139101174472891) (lf 7584194641) (lf 7231862348606289805445)) (node (lf 30238247673863) (lf 125908377182341) (lf 135255903944894) (lf 30238247673863)) (node (lf 12953329821) (lf 14698586323) (lf 3539303) (lf 12953329821)) (node (lf 16040452263) (lf 14899871904) (lf 12080513076) (lf 16040452263))) (node (node (lf 110512261111943) (lf 9298023808194401632412) (lf 8389566517) (lf 110512261111943)) (node (lf 118209782145159) (lf 1646665) (lf 3490073) (lf 118209782145159)) (node (lf 125905692598437) (lf 122609976533143) (lf 10200834072) (lf 125905692598437)) (node (lf 12148170899) (lf 1062977070777794724) (lf 14227767363) (lf 12148170899))) (node (node (lf 82814444134824463330082835) (lf 12819325111) (lf 2023607) (lf 82814444134824463330082835)) (node (lf 50029859676187) (lf 1794255) (lf 3522869) (lf 50029859676187)) (node (lf 127004935774343) (lf 1794139) (lf 10603487262) (lf 127004935774343)) (node (lf 93696104703966975552176150) (lf 62129454227529) (lf 117661971955796) (lf 93696104703966975552176150)))) (node (node (node (lf 1204359) (lf 16845873339) (lf 139104127590573) (lf 1204359)) (node (lf 117110136316053) (lf 1728707) (lf 8389615725) (lf 117110136316053)) (node (lf 35736342749213) (lf 62127843418129) (lf 3391835) (lf 35736342749213)) (node (lf 15906250925) (lf 1827023) (lf 1376323) (lf 15906250925))) (node (node (lf 13355786375) (lf 106115557138605) (lf 2023651) (lf 13355786375)) (node (lf 47832447049751) (lf 56630687948871) (lf 8121098305) (lf 47832447049751)) (node (lf 7084274890716363292816) (lf 8043744303020015894674) (lf 3539313) (lf 7084274890716363292816)) (node (lf 62125695688721) (lf 1053968771944571074) (lf 109963377180726) (lf 62125695688721))) (node (node (lf 110512261177481) (lf 35738356211743) (lf 2023543) (lf 110512261177481)) (node (lf 7896026205551489900678) (lf 128107132035269) (lf 3359007) (lf 7896026205551489900678)) (node (lf 125906229502117) (lf 1108003719927611542) (lf 10201096216) (lf 125906229502117)) (node (lf 93091568025198314593337380) (lf 108203214755541699262988326) (lf 1925187) (lf 93091568025198314593337380))) (node (node (lf 14161191059) (lf 1581121) (lf 2039929) (lf 14161191059)) (node (lf 981871590655615122) (lf 5167947789) (lf 3359035) (lf 981871590655615122)) (node (lf 1035927981531652230) (lf 16846119067) (lf 1376291) (lf 1035927981531652230)) (node (lf 1107989974220161190) (lf 136904835915945) (lf 15772336214) (lf 1107989974220161190)))) (node (node (node (lf 4630814725) (lf 9224227824150620029082) (lf 1957999) (lf 4630814725)) (node (lf 117110136283269) (lf 55531042086981) (lf 139105000063164) (lf 117110136283269)) (node (lf 10805829789) (lf 14027432081) (lf 3391845) (lf 10805829789)) (node (lf 15906349229) (lf 14967070879) (lf 16644374648) (lf 15906349229))) (node (node (lf 7305658333200028598407) (lf 139101174472877) (lf 2056403) (lf 7305658333200028598407)) (node (lf 87421443301511) (lf 113812943986823) (lf 3293443) (lf 87421443301511)) (node (lf 811043) (lf 14295908548) (lf 3219847) (lf 811043)) (node (lf 106114751766697) (lf 107598382910851810972958756) (lf 13087801408) (lf 106114751766697))) (node (node (lf 42333143965709) (lf 106115691405471) (lf 7986798647) (lf 42333143965709)) (node (lf 88520954929301) (lf 1044945627757707400) (lf 3244331) (lf 88520954929301)) (node (lf 1368103) (lf 5839167513) (lf 10201464856) (lf 1368103)) (node (lf 103915996881045) (lf 9076843046387410583718) (lf 16644595832) (lf 103915996881045))) (node (node (lf 1220629) (lf 106115624304816) (lf 2040054) (lf 1220629)) (node (lf 85837127663781805736280084) (lf 15906480325) (lf 3162443) (lf 85837127663781805736280084)) (node (lf 1044931881915957412) (lf 51132995575837) (lf 1597475) (lf 1044931881915957412)) (node (lf 9076653868811560468630) (lf 128108474212521) (lf 136354743648356) (lf 9076653868811560468630)))) (node (node (node (lf 13221568645) (lf 68723570810909) (lf 16040911023) (lf 13221568645)) (node (lf 7822230220957885309060) (lf 125908377215173) (lf 137455464202462) (lf 7822230220957885309060)) (node (lf 12953329823) (lf 5839167571) (lf 3359079) (lf 12953329823)) (node (lf 11879702695) (lf 1818832) (lf 13087703092) (lf 11879702695))) (node (node (lf 40133852274697) (lf 139100905971869) (lf 1728691) (lf 40133852274697)) (node (lf 118209782161559) (lf 127008023044231) (lf 3522821) (lf 118209782161559)) (node (lf 55528894275589) (lf 14295793812) (lf 3383707) (lf 55528894275589)) (node (lf 3691421747) (lf 1062977070778040516) (lf 12885819456) (lf 3691421747))) (node (node (lf 96216999387271) (lf 12953575607) (lf 16712130775) (lf 96216999387271)) (node (lf 87971199107208) (lf 1695949) (lf 3375413) (lf 87971199107208)) (node (lf 96218610196615) (lf 8120868937) (lf 10469269532) (lf 96218610196615)) (node (lf 103366241058964) (lf 62129454243941) (lf 117661166649416) (lf 103366241058964))) (node (node (lf 99516071190675) (lf 106115489988768) (lf 8389615707) (lf 99516071190675)) (node (lf 103914654638229) (lf 14966989007) (lf 3440973) (lf 103914654638229)) (node (lf 10994736881380318609442) (lf 52232909938719) (lf 15301640227) (lf 10994736881380318609442)) (node (lf 66524816023607) (lf 1958123) (lf 16644923512) (lf 66524816023607))))) (node (node (node (node (lf 1106053) (lf 94905178124558541550665754) (lf 68727060930637) (lf 1106053)) (node (lf 117108525703317) (lf 811075) (lf 2056411) (lf 117108525703317)) (node (lf 8191210140627843104910) (lf 16040714383) (lf 3408215) (lf 8191210140627843104910)) (node (lf 1417261) (lf 14967038159) (lf 16912449571) (lf 1417261))) (node (node (lf 1105927) (lf 103916399665309) (lf 111225344864161882050265136) (lf 1105927)) (node (lf 47832447000599) (lf 8412634141899923931268) (lf 8389599345) (lf 47832447000599)) (node (lf 10805780625) (lf 14295916691) (lf 3408241) (lf 10805780625)) (node (lf 16040583343) (lf 1704096) (lf 136351522422836) (lf 16040583343))) (node (node (lf 92919001325701) (lf 9298010295745849426076) (lf 7852564565) (lf 92919001325701)) (node (lf 6715326495144419672198) (lf 114912455614661) (lf 3391773) (lf 6715326495144419672198)) (node (lf 99517145063557) (lf 1108007568553951430) (lf 11275534360) (lf 99517145063557)) (node (lf 12550856883) (lf 1892455) (lf 14362001475) (lf 12550856883))) (node (node (lf 10134659219) (lf 12819292335) (lf 16577781975) (lf 10134659219)) (node (lf 120407194820755) (lf 1794243) (lf 3359031) (lf 120407194820755)) (node (lf 127005875364007) (lf 104576584825608357357961242) (lf 10603749406) (lf 127005875364007)) (node (lf 105015642841239) (lf 66528037642313) (lf 14227996756) (lf 105015642841239)))) (node (node (node (lf 1597575) (lf 12819325083) (lf 139104127393965) (lf 1597575)) (node (lf 99516339626117) (lf 1859779) (lf 8389615709) (lf 99516339626117)) (node (lf 18144022437905) (lf 14027448521) (lf 3318163) (lf 18144022437905)) (node (lf 12684992677) (lf 14966972575) (lf 14228455508) (lf 12684992677))) (node (node (lf 11208417415) (lf 106115557138589) (lf 2023635) (lf 11208417415)) (node (lf 87421443301523) (lf 56630687883271) (lf 211114555015232) (lf 87421443301523)) (node (lf 303139) (lf 1744981) (lf 3359091) (lf 303139)) (node (lf 106114751783081) (lf 1876069) (lf 117659958689846) (lf 106114751783081))) (node (node (lf 110512261243017) (lf 34638576148511) (lf 8121147479) (lf 110512261243017)) (node (lf 7896026205551422750854) (lf 128106595131529) (lf 3522847) (lf 7896026205551422750854)) (node (lf 125906229436549) (lf 1108007568553853078) (lf 109961363914776) (lf 125906229436549)) (node (lf 93091568025198314593337364) (lf 131407277777095) (lf 917571) (lf 93091568025198314593337364))) (node (node (lf 10403111059) (lf 106115691421873) (lf 991337) (lf 10403111059)) (node (lf 981886983952629915) (lf 100344827939109294114897932) (lf 3547567) (lf 981886983952629915)) (node (lf 128104984289447) (lf 1126021967331868826) (lf 12080021539) (lf 128104984289447)) (node (lf 1107989974220161174) (lf 128108608430249) (lf 14362214486) (lf 1107989974220161174)))) (node (node (node (lf 78582687194285503361908741) (lf 1548349) (lf 62129856897103) (lf 78582687194285503361908741)) (node (lf 6641530511650192507012) (lf 97926090784102505085681668) (lf 16980590780) (lf 6641530511650192507012)) (node (lf 106113677910169) (lf 14027399313) (lf 3424613) (lf 106113677910169)) (node (lf 15906218125) (lf 14967038159) (lf 16912810108) (lf 15906218125))) (node (node (lf 1122313) (lf 139101174472861) (lf 2056371) (lf 1122313)) (node (lf 118208171548823) (lf 127008023060679) (lf 3326211) (lf 118208171548823)) (node (lf 1351717) (lf 14295908500) (lf 3391869) (lf 1351717)) (node (lf 106114751766673) (lf 107598678058756990325784612) (lf 116561118134336) (lf 106114751766673))) (node (node (lf 918828892453707908) (lf 12953575611) (lf 7986667575) (lf 918828892453707908)) (node (lf 88520954912905) (lf 1044949476249747592) (lf 3309867) (lf 88520954912905)) (node (lf 56628540203047) (lf 8120885321) (lf 136349643374616) (lf 56628540203047)) (node (lf 103366241173668) (lf 9076870068535266164902) (lf 16912449603) (lf 103366241173668))) (node (node (lf 29139004497941) (lf 106115624304800) (lf 16712122600) (lf 29139004497941)) (node (lf 85837127663781805736230924) (lf 15906480269) (lf 3244363) (lf 85837127663781805736230924)) (node (lf 1044928033423917192) (lf 68725718556701) (lf 13422362659) (lf 1044928033423917192)) (node (lf 35737953558581) (lf 136904835670185) (lf 136354877866086) (lf 35737953558581)))) (node (node (node (lf 11074183301) (lf 68723570745373) (lf 16040714415) (lf 11074183301)) (node (lf 1237015) (lf 117111478853765) (lf 137455464202430) (lf 1237015)) (node (lf 106113677893785) (lf 6107619411) (lf 3408231) (lf 106113677893785)) (node (lf 12819243183) (lf 14899871904) (lf 109963242962996) (lf 12819243183))) (node (node (lf 84122371432583) (lf 139100905906333) (lf 1126035161941164210) (lf 84122371432583)) (node (lf 118209782145171) (lf 7896134315035445444742) (lf 3547567) (lf 118209782145171)) (node (lf 10773132750418740527108) (lf 1761367) (lf 3211649) (lf 10773132750418740527108)) (node (lf 3959873587) (lf 1062977070778040484) (lf 136352327729216) (lf 3959873587))) (node (node (lf 927837191354318991) (lf 106115691307167) (lf 16712130743) (lf 927837191354318991)) (node (lf 87971199090824) (lf 1679555) (lf 3391797) (lf 87971199090824)) (node (lf 127005338443943) (lf 5704851481) (lf 10469531676) (lf 127005338443943)) (node (lf 1499191) (lf 66528037642343) (lf 13422690376) (lf 1499191))) (node (node (lf 117108257235091) (lf 1597507) (lf 8389615675) (lf 117108257235091)) (node (lf 86441664369572614550798358) (lf 16040730831) (lf 3440975) (lf 86441664369572614550798358)) (node (lf 1433773) (lf 52232641437727) (lf 15435874339) (lf 1433773)) (node (lf 66524279136281) (lf 1925347) (lf 16913358972) (lf 66524279136281))))) (node (node (node (node (lf 1204357) (lf 12819341499) (lf 68726792429613) (lf 1204357)) (node (lf 99516071190661) (lf 1614019) (lf 2056379) (lf 99516071190661)) (node (lf 1318945) (lf 1712209) (lf 3539287) (lf 1318945)) (node (lf 11879686309) (lf 1827031) (lf 12215189558) (lf 11879686309))) (node (node (lf 10134560903) (lf 139100906021045) (lf 111830139851395718072385586) (lf 10134560903)) (node (lf 47830836371475) (lf 8412670172895966150788) (lf 8389599297) (lf 47830836371475)) (node (lf 12953329817) (lf 14698602707) (lf 3482023) (lf 12953329817)) (node (lf 16040452239) (lf 6913040483) (lf 138550545711156) (lf 16040452239))) (node (node (lf 110511187370117) (lf 9298023808193998979228) (lf 7852564533) (lf 110511187370117)) (node (lf 7895918115861830975622) (lf 128107132035271) (lf 3440925) (lf 7895918115861830975622)) (node (lf 125906229469349) (lf 999917328870719638) (lf 98966247473176) (lf 125906229469349)) (node (lf 12282388627) (lf 108203214782563847118798918) (lf 14362894422) (lf 12282388627))) (node (node (lf 10403094675) (lf 12819292319) (lf 16577781943) (lf 10403094675)) (node (lf 120409073901723) (lf 1053962173398220994) (lf 3408183) (lf 120409073901723)) (node (lf 127005875298439) (lf 14967070875) (lf 117658348077086) (lf 127005875298439)) (node (lf 105015642742935) (lf 136904835916005) (lf 136353669906516) (lf 105015642742935)))) (node (node (node (lf 1597587) (lf 16845889723) (lf 1067481769849749676) (lf 1597587)) (node (lf 117108525670533) (lf 1613893) (lf 114852565098911132447113276) (lf 117108525670533)) (node (lf 18143888220177) (lf 14027448465) (lf 3514795) (lf 18143888220177)) (node (lf 15906218149) (lf 1826975) (lf 14362673238) (lf 15906218149))) (node (node (lf 13355901063) (lf 139101174472885) (lf 2023603) (lf 13355901063)) (node (lf 100615582834835) (lf 118211393167559) (lf 3227907) (lf 100615582834835)) (node (lf 319523) (lf 6241820741) (lf 3449251) (lf 319523)) (node (lf 97318524493969) (lf 107598678076773038304280644) (lf 136351656640566) (lf 97318524493969))) (node (node (lf 15944059559941) (lf 34638307647519) (lf 8121147447) (lf 15944059559941)) (node (lf 1253401) (lf 1044949476249747652) (lf 3178789) (lf 1253401)) (node (lf 1026915284316102788) (lf 5839167561) (lf 116558433779736) (lf 1026915284316102788)) (node (lf 93091568007182266614972436) (lf 9076870068535266394278) (lf 1597552) (lf 93091568007182266614972436))) (node (node (lf 12013756563) (lf 106115691421857) (lf 16712122600) (lf 12013756563)) (node (lf 981886983818403986) (lf 14027432133) (lf 3178821) (lf 981886983818403986)) (node (lf 128104984289445) (lf 51133398294557) (lf 12214255651) (lf 128104984289445)) (node (lf 1107986125593821334) (lf 136904835899593) (lf 136353804124246) (lf 1107986125593821334)))) (node (node (node (lf 10000343173) (lf 68723570860061) (lf 62129856897071) (lf 10000343173)) (node (lf 7822230220957885309074) (lf 117111747322053) (lf 16980476092) (lf 7822230220957885309074)) (node (lf 10805829785) (lf 941365585509941392) (lf 3457381) (lf 10805829785)) (node (lf 1433647) (lf 14967038111) (lf 105565196386356) (lf 1433647))) (node (node (lf 13745036271621) (lf 103915996946589) (lf 1859795) (lf 13745036271621)) (node (lf 100615582834823) (lf 118210990497927) (lf 3350935) (lf 100615582834823)) (node (lf 55528894341157) (lf 117112082825364) (lf 3416479) (lf 55528894341157)) (node (lf 797232803100295312) (lf 130307766132933) (lf 117660629778496) (lf 797232803100295312))) (node (node (lf 25840603766799) (lf 106115691372719) (lf 2040055) (lf 25840603766799)) (node (lf 87971199107220) (lf 1044949476249731208) (lf 3326251) (lf 87971199107220)) (node (lf 56628540137479) (lf 5839069209) (lf 138548666662936) (lf 56628540137479)) (node (lf 103366241173652) (lf 9076870067985174806694) (lf 16913031292) (lf 103366241173652))) (node (node (lf 29139004465157) (lf 869299194305052832) (lf 2040040) (lf 29139004465157)) (node (lf 88521223397525) (lf 100949364644900102929432590) (lf 3293515) (lf 88521223397525)) (node (lf 1044931881915957384) (lf 68725718491165) (lf 14227767331) (lf 1044931881915957384)) (node (lf 31339772813337) (lf 1117020816129425608) (lf 1925232) (lf 31339772813337)))) (node (node (node (lf 13221666949) (lf 106115557187765) (lf 1076488969238724782) (lf 13221666949)) (node (lf 30238247673875) (lf 125907571875973) (lf 137455464071358) (lf 30238247673875)) (node (lf 10805813401) (lf 5839151123) (lf 3424615) (lf 10805813401)) (node (lf 16040468655) (lf 1818784) (lf 116560312827956) (lf 16040468655))) (node (node (lf 92919001325703) (lf 7084401006900703232156) (lf 8121131061) (lf 92919001325703)) (node (lf 118208171532423) (lf 8486430125394151096454) (lf 3383707) (lf 118208171532423)) (node (lf 99517413531813) (lf 5839052823) (lf 136349106503696) (lf 99517413531813)) (node (lf 12282405043) (lf 1044961022799544484) (lf 138551351017536) (lf 12282405043))) (node (node (lf 6493974569610265067656) (lf 12953575599) (lf 2023655) (lf 6493974569610265067656)) (node (lf 17044376608787) (lf 1794253) (lf 3473717) (lf 17044376608787)) (node (lf 100616656707719) (lf 8120868889) (lf 117658213859356) (lf 100616656707719)) (node (lf 93696104730989123407855654) (lf 62129454243913) (lf 136352864600136) (lf 93696104730989123407855654))) (node (node (lf 117108525670547) (lf 565315) (lf 2072827) (lf 117108525670547)) (node (lf 86441664369572614550765582) (lf 14966972615) (lf 3490127) (lf 86441664369572614550765582)) (node (lf 1532077) (lf 14967070935) (lf 1925155) (lf 1532077)) (node (lf 66524816023605) (lf 2056427) (lf 16643981424) (lf 66524816023605))))) (node (node (node (node (lf 1597573) (lf 12685107355) (lf 139104127590605) (lf 1597573)) (node (lf 117108257235077) (lf 1630403) (lf 2072701) (lf 117108257235077)) (node (lf 18144022470673) (lf 62127843434513) (lf 3359067) (lf 18144022470673)) (node (lf 12685025453) (lf 14967038111) (lf 12886278208) (lf 12685025453))) (node (node (lf 11208302727) (lf 139100906021021) (lf 2056439) (lf 11208302727)) (node (lf 47830836371463) (lf 1630279) (lf 8389533761) (lf 47830836371463)) (node (lf 12953329809) (lf 14430134419) (lf 3506545) (lf 12953329809)) (node (lf 1450033) (lf 15504023779) (lf 12214362166) (lf 1450033))) (node (node (lf 110512261111941) (lf 1564735) (lf 7852433461) (lf 110512261111941)) (node (lf 7896026205551489900690) (lf 114912455614601) (lf 3522845) (lf 7896026205551489900690)) (node (lf 125905424130181) (lf 1108007568553951382) (lf 105563317338136) (lf 125905424130181)) (node (lf 1482805) (lf 108203214782563847118798886) (lf 15301640259) (lf 1482805))) (node (node (lf 12013707411) (lf 7084410014100092207262) (lf 16577650871) (lf 12013707411)) (node (lf 837756402579759250) (lf 1679437) (lf 3522871) (lf 837756402579759250)) (node (lf 1035923583082487942) (lf 14698569883) (lf 136350046027806) (lf 1035923583082487942)) (node (lf 855784546461073558) (lf 128108608659625) (lf 138552693194836) (lf 855784546461073558)))) (node (node (node (lf 106662426886276) (lf 12550824091) (lf 1135037413930401964) (lf 106662426886276)) (node (lf 117110136348821) (lf 55530236715013) (lf 16980590828) (lf 117110136348821)) (node (lf 106113677910173) (lf 14027432137) (lf 3375461) (lf 106113677910173)) (node (lf 12684992653) (lf 14967070935) (lf 1376368) (lf 12684992653))) (node (node (lf 13356032135) (lf 106115557073053) (lf 2056419) (lf 13356032135)) (node (lf 118207768879251) (lf 127007486189767) (lf 3252619) (lf 118207768879251)) (node (lf 417827) (lf 102762974726246480931749908) (lf 3187075) (lf 417827)) (node (lf 106114751783057) (lf 107598678076773038304280612) (lf 12885450816) (lf 106114751783057))) (node (node (lf 24740957921293) (lf 106115691405495) (lf 7986798679) (lf 24740957921293)) (node (lf 84626873552489231146975240) (lf 936859236700815496) (lf 3162411) (lf 84626873552489231146975240)) (node (lf 1026919682631049348) (lf 8120885333) (lf 117657945423896) (lf 1026919682631049348)) (node (lf 93091568025196665124454420) (lf 8781695141208057757862) (lf 16643981379) (lf 93091568025196665124454420))) (node (node (lf 7748434236364146507923) (lf 106115557105825) (lf 16712122600) (lf 7748434236364146507923)) (node (lf 85835946946058649289785356) (lf 15906513101) (lf 3195205) (lf 85835946946058649289785356)) (node (lf 792726454291169416) (lf 68725718605853) (lf 12885426211) (lf 792726454291169416)) (node (lf 1107989974220062870) (lf 136904835899561) (lf 138552827412566) (lf 1107989974220062870)))) (node (node (node (lf 11074084997) (lf 35738221977629) (lf 16040911055) (lf 11074084997)) (node (lf 7822230220957683957892) (lf 125907840344261) (lf 16846282943) (lf 7822230220957683957892)) (node (lf 10805829777) (lf 1728595) (lf 3539301) (lf 10805829777)) (node (lf 91277957943850287122137102) (lf 14966988961) (lf 12080144436) (lf 91277957943850287122137102))) (node (node (lf 40133315338245) (lf 139100905971885) (lf 1859763) (lf 40133315338245)) (node (lf 118207768879239) (lf 127007083520135) (lf 3391749) (lf 118207768879239)) (node (lf 55528357404677) (lf 117112082825364) (lf 3441021) (lf 55528357404677)) (node (lf 864788446912544912) (lf 130307766132901) (lf 15772155968) (lf 864788446912544912))) (node (node (lf 43432789811215) (lf 106115691372703) (lf 16712130791) (lf 43432789811215)) (node (lf 84122707067016) (lf 12175328519692063703106) (lf 3440943) (lf 84122707067016)) (node (lf 100617059377319) (lf 8120885273) (lf 86871887822876) (lf 100617059377319)) (node (lf 99517749035156) (lf 1908841) (lf 116561655005256) (lf 99517749035156))) (node (node (lf 46732801187861) (lf 106115624206496) (lf 2056315) (lf 46732801187861)) (node (lf 103914654638235) (lf 14027448519) (lf 3342667) (lf 103914654638235)) (node (lf 1044931881915941000) (lf 1826911) (lf 14362001443) (lf 1044931881915941000)) (node (lf 66524279136309) (lf 1941739) (lf 16643981419) (lf 66524279136309)))) (node (node (node (lf 13221798021) (lf 106115557187741) (lf 7584211053) (lf 13221798021)) (node (lf 30238650343447) (lf 125908377247941) (lf 137454927200446) (lf 30238650343447)) (node (lf 10805813393) (lf 14430150867) (lf 3506535) (lf 10805813393)) (node (lf 12819226791) (lf 14899871904) (lf 117659824472116) (lf 12819226791))) (node (node (lf 110511187370119) (lf 9298023808194401697948) (lf 8389566565) (lf 110511187370119)) (node (lf 118209782210711) (lf 8486466157489704943750) (lf 3490067) (lf 118209782210711)) (node (lf 95119098552453) (lf 103367511432038389123694614) (lf 86871619387416) (lf 95119098552453)) (node (lf 12550840499) (lf 1062975421309026468) (lf 13422362691) (lf 12550840499))) (node (node (lf 1204243) (lf 12953575583) (lf 2023639) (lf 1204243)) (node (lf 32437673631771) (lf 1695939) (lf 3506485) (lf 32437673631771)) (node (lf 127005875314855) (lf 8120770585) (lf 136349911810076) (lf 127005875314855)) (node (lf 93696104730989123407855638) (lf 66528037642341) (lf 138551887888456) (lf 93696104730989123407855638))) (node (node (lf 117110136283283) (lf 581699) (lf 16980599003) (lf 117110136283283)) (node (lf 88521357615255) (lf 16040714439) (lf 3375445) (lf 88521357615255)) (node (lf 1532079) (lf 1827035) (lf 917539) (lf 1532079)) (node (lf 66524279119897) (lf 1941613) (lf 16912449648) (lf 66524279119897))))))
set_option maxRecDepth 65536 in
private def p2720983 : Prog := (q (q (q (q (q (q (q (q (q (w 0x79e0f3842d03dd 0x6020f7c1bd03d5 0x1442129c25304ba 0xe4c1a145118a6a) (w 0x14e4271460388be 0x14ce29a853289c7 0x181621584310931 0x3d607a806501cd)) (q (w 0x181e24784310665 0x182605481b903bd 0xd1a305c47d091d 0x10ac1a5460d88be) (w 0xe0c1568345868a 0x24414d83348697 0x1cc0e5460f8862 0x184e08a80d88c23))) (q (q (w 0x946128825b0301 0x130a12dc3a50789 0x11f424943c58a6a 0x185604483328987) (w 0x16ea30bc3f308e9 0x130a30cc5670232 0x14ac212461b845a 0xe341ce4425897a)) (q (w 0x1362295c119097b 0x185c2d4461d89c6 0x7322c2c5850b5a 0xacc1a441cd83ee) (w 0x131429685008b53 0xcc2262c0f3065e 0x11f42484501852a 0x188615a83448c3f)))) (q (q (q (w 0x6c40c04623870a 0x189e14a83388c4b 0x11ca0e6c1b90399 0x142c27a447388b6) (w 0x13d60bc82d709a6 0x11c222cc45908e1 0x7040ea462988b6 0x8b4249462b80fe)) (q (w 0x44c12f82768c5b 0x18c610984928c5f 0x13560bc84b509a9 0x7aa319c31f0665) (w 0x8e4249463588c2 0x18e624081808c6f 0x18ee16882ed05a5 0x136a31ec1850301))) (q (q (w 0x174400744db8a6a 0x18fe0ab81e68ba3 0x11ba130c2610301 0x4942da464188aa) (w 0x19161be86208c87 0xdaa28cc5390a31 0x11840f6464788fe 0x134e26981788c93)) (q (w 0xe82325c45508e1 0x6da326c115071a 0x5d40b98263030a 0x12a42a8464f83ce) (w 0x14de29685368ca3 0x139c19f84bb0a09 0x195623e84988ca7 0x195e11282370301))))) (q (q (q (q (w 0x60232cc1bd03ad 0x12ca11dc2270476 0x70403744b3896a 0x12d60e1818080df) (w 0x602304c4530c11 0x8bc128465b890a 0x946087827904ee 0x12b625784ad0001)) (q (w 0x12be0cf819904e1 0x10ea32ec1bd03a5 0x12ec273465f841a 0x19860ad818089cf) (w 0x5e225dc4bb09c1 0x13cc16b44d189a2 0x87610e818089c3 0x88e11a82230301))) (q (q (w 0x75211ac01b03a9 0x10241dd44f38316 0xff61fe865a8cc7 0x8f232dc47d0935) (w 0xa841de46658322 0x19a615083388ccf 0x19ae19181c50875 0x36a336c31f068d)) (q (w 0x8a410e466f8096 0x8fc0be8244843b 0x8fe30e81ca82fb 0x9dc13981af0439) (w 0x9e40d98252848b 0x6140e9467184e6 0x19ce0c484910866 0x19d606f80e109e9)))) (q (q (q (w 0x19de00280030189 0x9cc0ce81870369 0x14dc289467984ee 0x6f411a865c8a6f) (w 0xc941be8342846b 0x2ec19383488cf7 0x2ec2e8467d88ce 0x9641c2849c8cff)) (q (w 0x8bc0c0468188ce 0xe3424e4683843e 0x13be29884ee8d0b 0x7b2298c12104f1) (w 0x1742017c02d005e 0x75432e80630036 0xe9c1e64687837a 0x1a2e01380d88d13))) (q (q (w 0x9dc13c82550d05 0x1a3e18783a28d1b 0x19d2289c52d0a25 0x149428a469180aa) (w 0x36400a80d48a2b 0x115c1f2846c8a4b 0x115e0cc827687cb 0x602236c43303a9)) (q (w 0x9640f44693849e 0x66c31e469588c2 0x1a5e01483d08c7b 0x7540ec81bf0c79) (w 0x22419a469984f2 0xf54217849a8d37 0x10dc0e943d588ba 0x12ce25980008d3b)))))) (q (q (q (q (q (w 0x3c4079804f0ce9 0xdf41a240f1820e 0x1a861c283448d3f 0x115e12a845703d1) (w 0x7a2130c26304c1 0x11f4131849b0342 0x67c0f646a388c2 0xf1a0cfc1bd03de)) (q (w 0x13cc0eb46a5874a 0x18361c2860c89e7 0x1a9e00280030195 0x1aa6230826103dd) (w 0x1aae12c846103dd 0x1a8e0de86a30cad 0x1772356c0690875 0x2406346af86aa))) (q (q (w 0xac0f440c78192 0x1476296851c8193 0x6021fec19d07f9 0x196a296c2310442) (w 0x1ace29686b1833a 0xb3a265c4eb0995 0x12a42ff46b5854e 0xfdc24845ff894a)) (q (w 0x9cc0ea86990866 0x109c2504699845a 0x18e4249449f893e 0x70406544a18ce6) (w 0xa1c15f40cb837a 0xfe61fc841c857f 0xea215ec2870579 0xa1c15d428b8516)))) (q (q (q (w 0xca614483288577 0xa8a152c2850549 0xfdc20642a3850a 0x10361fb840e8753) (w 0x4ea207c45b03dd 0x9f4149413b8256 0x73621e81cc8527 0x220ec2370ce5)) (q (w 0x12dc00940018962 0x4e25c80128963 0x5e2030c4bf00c1 0x135c0cb4179899e) (w 0x80e2748202832f 0xb5a25bc4f105ad 0x13e417542d789ee 0x12e627e82f485d7))) (q (q (w 0xd8a17ac4fb05e9 0x14241b144bf8a0e 0x132629c84c886c7 0x12fa101c5390405) (w 0x14d425844bf8a72 0xd8e29a83628963 0x182260c50d0981 0x143425c40618a1a)) (q (w 0x131e27584c68973 0x5e2009c4eb0025 0x14bc25b41798a5e 0x62858000896f) (w 0x3a16fc2df001d 0xa1400742898512 0x133e2b8800e850b 0x3a13dc27b001d))))) (q (q (q (q (w 0xb6c0074287850e 0xb8e171800e85b7 0x3a26bc5b1001d 0x173400744e98baa) (w 0x13c62e2800e89d7 0xb92007c599001d 0x1c172400d801a 0x2e00582e4800f)) (q (w 0x1742135c26b0d65 0x17e4003800b001a 0x2d405685d085cb 0x57c23283d089ef) (w 0xdfc1c4800a89f3 0x13f60c8849289f7 0xbc421885078752 0x142630383330672))) (q (q (w 0x1214279824103a9 0x98431a450b8866 0xd3c1a985d68a1b 0x12740d182668a5f) (w 0x75a29ac47d0caa 0x15c60de85398286 0xa12283c507091d 0xbc428345998646)) (q (w 0x182c23e85b18662 0x3ec34880fc8b8b 0x182207dc0fd00ae 0x9240f981b9047e) (w 0x127c0c383fc83e7 0x9dc139849d07fb 0x173622f839504be 0x14b4135825d04ed)))) (q (q (q (w 0x6bc0d9869284d7 0x9da2eac27904e6 0x14b40d7867384aa 0x9ac13946918baa) (w 0x1ace00d81d284d7 0x124a276c4ed0525 0x62431c46b7884e 0x12720c4c4950926)) (q (w 0x6340a6463988fa 0x10cc0e981d50036 0x60235cc4950926 0x12b20d9c1b3035e) (w 0xe5431c409d813a 0x117c31c439588be 0x1af615686028d77 0x1c005800d09ad))) (q (q (w 0x4c41d7857889af 0x28404e46bf8256 0x28605e8620813b 0x19fa05ec4010759) (w 0xacc1a146218182 0x6f40ea467f88c6 0x99613286388d83 0x16ba361c22d0cb9)) (q (w 0xa12362c5d30c36 0xc7c2d446c7803e 0x135e2db84d68b53 0x7822dbc439068d) (w 0x3414346c9813e 0x1c00584f08d97 0x9c2278c5e9001a 0x18841a345e984aa))))))) (q (q (q (q (q (q (w 0x3041a446cd88ce 0x19fa060c467056a 0x1fc199467f863e 0x197411a814c8d9f) (w 0xd0c01680c2829b 0x139c29046d1868e 0x1b5626080ce8da7 0x75a0c6c18d0cb9)) (q (w 0xad436546d78866 0x2c27546cb855a 0xa1a36cc5f5001a 0xa9416846db80fe) (w 0xfec145463b8c76 0xb4c00c82cc8517 0x1b7603f833487f7 0xfe2359c6b303a9))) (q (q (w 0x1aec32a86df8346 0x1b8e19382888dc3 0x7520a6c6a30299 0x1242111c08f0446) (w 0x11f4351814d031a 0x63617882a2829b 0x404e815503c1 0x7a204ec4d309a2)) (q (w 0x7a20aac15704c6 0x114404e44d182ae 0xbf41a082ba813b 0xc2c1d04341805a) (w 0x36a373c38b0dcb 0x196a022c045010a 0x118413546e988c2 0x192c2c8426b84b2)))) (q (q (q (w 0x1bb61da85068dd7 0x3ca34bc0270d2d 0x9406d42e985d2 0x96413946ef81aa) (w 0x116c064840e8de3 0x8cc26140c9837a 0xe9421f80bc8de7 0x1bd618f8330817b)) (q (w 0x9cc24f819d0d05 0x43e128810f04be 0xcc2128c4a30b25 0x49c34845938532) (w 0xe941ec83ae8d23 0x1be618583988def 0x4bc0ee46fb8706 0x17a434941dd825a))) (q (q (w 0x74199469384e2 0x4941ce46fd8662 0x7540e086c68dff 0x19413d470183b2) (w 0xd9437f4703810e 0x1c1e25185ca8e0b 0x1ac06147098ba6 0xd9c1ce860d0232)) (q (w 0xd5c2e1436786ca 0x1c142a483670e17 0x17021b3c64b0b9e 0xa6c19c470586ba) (w 0x12a42e5470d811a 0x1c4632585cf0e1f 0x1a1b3c3670b5e 0xe1c1a5839b061e))))) (q (q (q (q (w 0x10c2c440b38166 0x1c4e38785ae8737 0x9ea38ac389093d 0x162238bc00d000e) (w 0x8ac07647198286 0x18cc2e1422b840e 0x35a319c70306a6 0x1ac2c4871b8096)) (q (w 0x18cc2df829b04f6 0x9ea2c4c7030672 0x35406d806b0736 0x3a21cdc713024a) (w 0x2042e185bf0166 0x19413d834f06b2 0x16242e081250736 0x20638983670b92))) (q (q (w 0x9ea059c22d03b1 0x1b40ea439b8e32 0xcd2036c22d0736 0x1b405943358532) (w 0x83c359406d8e12 0x9ec115808b01da 0x1b61b3806d00ca 0x9ca045c08d0e09)) (q (w 0x3a4103820b0232 0x1942a4808b01da 0x2041b3806504f6 0x1c1c37985d28117) (w 0x122423583ac8167 0x136426e84250a2a 0x14242e982190396 0xa04059855b00e6)))) (q (q (q (w 0x7ec226828304fa 0x169c0dc80810a92 0x171c0368597087a 0x2042a487050116) (w 0x11f4118849080db 0x94c059c4090117 0x11f422f8385093a 0x17242e584a30ba6)) (q (w 0x2042a4870b00da 0xbfc32a406d8e26 0x182422986528103 0x158c2e182490152) (w 0xa0413f838d070a 0x192c2e740e986ee 0xd1a036c06d0417 0xea2107c343005a))) (q (q (w 0x45425e422b85e2 0x126436f849c8503 0x14021b3c4550507 0xda4076439b863e) (w 0x20c19943698902 0x11562188492884b 0x39c1b281190739 0x16bc249820701da)) (q (w 0x1b400483690e22 0x1c3c37985ae80db 0x1b632585cf00da 0x3b62138431041d) (w 0x72a050c3870141 0x1b438443658372 0xb3a036c64b0b9e 0xce214bc30f052e)))))) (q (q (q (q (q (w 0x191400543698532 0xc8c199446b8696 0x172400587168913 0xad414b846a897b) (w 0x103201fc03f016e 0x128c36241938326 0xef214bc5cb0952 0x1a4306446b874e)) (q (w 0xdf4323455b80c6 0xdf41c184bc8ac7 0xdfc241836a8b13 0xbe417d849e8b8f) (w 0x172e10782868b93 0x2dc05786fd04f5 0x15242e1831f068a 0xbdc2df835f06a6))) (q (q (w 0xe241cc82f90616 0x12f4092868e84f7 0x1524074837f0b5e 0x7dc1a983570b7e) (w 0x169c14b827b0b2e 0xa5e1c285c281d3 0x10c424740e981d2 0xbb417785498662)) (q (w 0x12f419086468b2f 0x3a41cc87090b2e 0x171a074c06d04f6 0xd3c2e1806d064a) (w 0x12f2036c0e90b82 0xd642df806d0df2 0x170c2c480e90b82 0x1b607485c1069e)))) (q (q (q (w 0x3a42e0834f052d 0x16fc036830f0732 0x82c07485c106b2 0x3a60c8840c80db) (w 0xd1a105c2bd0685 0x11f4340427b864a 0xd660af8172852f 0x35a25ec08903ad)) (q (w 0x3622c4c019003a 0x129c30045a78096 0x74a2d7c5fd0b76 0x17060a285bf837e) (w 0x7a22e1c1ab0c49 0x118c2d445d388ca 0x13e61d384f88b53 0x1ba2e6c1190b99))) (q (q (w 0x158a037c32300fe 0xc3c0054563864a 0x98437446098616 0x64410281808c4b) (w 0x1b62319c493091e 0x5ba322c5f5000e 0x13e200dc01b002a 0xc0c1fc44f987ce)) (q (w 0x10cc22b41a5834a 0x115e0a285788607 0x8d40ea8063099d 0x3240f481570cae) (w 0x116c0de857d081e 0x98409e814c8c8f 0x15f4131865703a6 0x834356414d837a))))) (q (q (q (q (w 0x57c0c084cf0516 0x6f42be813d02ba 0x5142b4420d88b6 0x195c0e9814d0ca7) (w 0x5360de857d04c6 0x5360a686470ad1 0x15f4323c13d04c1 0x129c2bf40c98192)) (q (w 0x1b160a686ad8b06 0x133a1f4c3e90ad1 0x7540e980630192 0x1342064c1bd046a) (w 0x32410e86d984aa 0x15f4362856f0ad2 0x15ba064c45b037a 0x67c2be821d0d5a))) (q (q (w 0x53622d80c9029a 0x74c2b481450419 0x7b40a6823503aa 0x6f4064840f033e) (w 0x24429c40c988b6 0x3242528580829b 0x5ac10e8270841b 0x96434a856902ae)) (q (w 0x6f42be820d0ade 0x4f40b6869282d7 0x160c2be822d0d86 0x15fa0b5c56902d6) (w 0x3242c0820d8952 0x15ba0b5c16b0ade 0x2142b84235841a 0x2d405684ce881f)))) (q (q (q (w 0x15c6252856e8a73 0x160a207c40f0a71 0x1aa229cc21d0ae2 0x103c2be8659027a) (w 0x1e404284ce8ae3 0x7b40ae85710d27 0x103e0de8461081e 0x5140c0828b0cbd)) (q (w 0x74a2b8c57d027a 0x14e232fc1bd040a 0x197c0c081d3046e 0x67c2be80690ae2) (w 0x6f40f6815f03de 0x1aca034c0c90b02 0x5dc32f8181030e 0x1a42678143002a))) (q (q (w 0x7b40cf81ef02ba 0x1a60b581bd0afa 0x7be0a1801502e5 0x133c012864702e5) (w 0x5ac2be81e503de 0x12942c1416b80c6 0x8de251857e83df 0x534252c35d0ae9)) (q (w 0x5ac0f4802b099e 0x16040de806900c6 0x118420785410192 0x53612a863e80d3) (w 0x16042be865703dd 0x1ac06240c98192 0x3240ea416b82ba 0x11840aa8069037a)))))))) (q (q (q (q (q (q (q (w 0x8740ea40c9837a 0x15bc03481bd0afa 0x55c34a40698192 0x6f4064856f00d2) (w 0x3260b1868880d3 0x133a034c0690ad1 0x55627d800d000e 0x36401e803b0369)) (q (w 0x1a4c20e819b016e 0x49434c827904e6 0x11642c04163845a 0x117c1c2863883df) (w 0x7bc0b18234881f 0x7be21c81d682c7 0x26c05486130ac1 0x5b42df85c2846b))) (q (q (w 0x15f4116812504f2 0x1074254856e883b 0x192c2c0857f0ad2 0x45434980d4883b) (w 0x2a411a8561007a 0x356034856d0136 0xffc25e83b108ad 0xce43038439051a)) (q (w 0xd3c2ba80890666 0x4b40f084e50a22 0x114c098812b025e 0x192c2c080690ada) (w 0x58c2bb856901aa 0x9e40d584a081ab 0x7e42b7822d024a 0x15b42be856901aa)))) (q (q (q (w 0x356325858100d2 0x58e32b86930e01 0x16040fcc3df0afd 0x58a11ac0d50c96) (w 0x5cc1de815b02c2 0x15cc2bd804b074e 0x5142bf83e307b6 0x16042be82350af2)) (q (w 0x15a406a841d0c96 0x58e0fc857881ab 0xe2c27386c90ac1 0x182400585170732) (w 0xa342bc84cf0762 0xcc42c9850100fe 0x10c423f860f0666 0x4b424a862d07fe))) (q (q (w 0x4c4095857d025e 0x3542a081fb089a 0x15bc11680690ada 0x3542a084a5041a) (w 0x1a41af857280d3 0x5c2034c0d50a82 0x17040c085c302b6 0xf6c2b4857b028a)) (q (w 0x8b42be84090afe 0x194c1dd413187ae 0x8b40988491085e 0x1a41eb820d0ade) (w 0x1602034c06902c6 0x782098c0690c82 0xd542bb415b8146 0x15a41f984590ae6))))) (q (q (q (q (w 0x150403485810262 0x91c1ca406981aa 0x4b436481dd0ac2 0x117432d40d5825e) (w 0x58e09282768263 0x160a0eec45d0939 0x192c2c080690946 0x192c2c040698afe)) (q (w 0x7d40ad420d846e 0x1a42b5812f025a 0x15b42be826a82b7 0x15ac0fe856f03ee) (w 0x7f42b7812500d2 0x16020fec0690ad6 0x7f42a04235869e 0x192c11a41fd83fe))) (q (q (w 0x2a41408560846b 0x1504097812d03c2 0x78622a8332825b 0x7340e480710426) (w 0x4bc09684e509b6 0x160c11a85750256 0x192c2c0843d041a 0xe8a096c0690ad6)) (q (w 0x49437f81cd85f2 0xbc42b7800b0503 0x133c2ac8331042e 0x20c03d843108fe) (w 0x78424a8493010e 0x1a42b5857d0426 0xdfc2be815483c3 0x15e40fc86be82ab)))) (q (q (q (w 0x18e41808155080e 0xffc0c882610c4a 0x15f423084c30c16 0x556034856b087a) (w 0x7840e484dd0a2a 0x8342c1812b025e 0x160421e82350aea 0x1504034856b0c96)) (q (w 0x322096c12d0ada 0x5542b640c988ca 0x1374271851502b6 0x130c10981c909b2) (w 0x8342c1812b025e 0x15ac3258581087a 0x16040fe812d00d2 0x15ac10685830c96))) (q (q (w 0xfa42c0412d80d2 0x4b4227857b0896 0x1124225858108de 0x11642bb412d825a) (w 0xe141ce4155825a 0x7861c286fe82b7 0x4b42bb84a90ade 0x7e62bf81550b02)) (q (w 0x4ac09786310391 0x5542c081ff087a 0x15ba095c0690ad6 0x4b42bb84a90d02) (w 0x11f42bf81550b02 0x35430e812a825f 0x4bc2b6844d08fa 0x15040ff812d0aee)))))) (q (q (q (q (q (w 0x15ac0aa858103f2 0x160411b858300d2 0xbcc0c9406982aa 0x4ae23e850a81ab) (w 0x262096c45f0dc1 0xf4a04ac095000a 0x1b3a04cc3cf0852 0x7431d412f8646)) (q (w 0x1042e8415585a2 0x4f436141938b22 0x8e423686368393 0xbc424a408f811e) (w 0x7f6230826483f3 0x7fe225844f0be5 0x8360048003012d 0x36a11ac0910db5))) (q (q (w 0x3540104237824a 0x35620c80988043 0x8e6225844d0b55 0x8e42d684530bd9) (w 0x5660ac816e84cb 0x1a120e6c1cd0739 0xa41a242f384be 0xacc33d42f9804a)) (q (w 0x1024247439588c6 0x1a433a43b18a0e 0x3c603480f0879f 0x12b21e9c0690965) (w 0x1a400043db80d2 0xf7e03484d28003 0x135207dc06901f5 0x1a40bc43e980d2)))) (q (q (q (w 0xfce03484f482f3 0xf32034c0690139 0x2761d3815f07ce 0x14c220ec3d305ad) (w 0x2ec1a3442f8d06 0x5c21a3c32708ce 0x123a00bc175002e 0x4342ab44498866)) (q (w 0xd6c2f2410b8216 0x4941d1435b86be 0x5ec0bf823c8897 0x14340ab84b482ff) (w 0x128c2de444d83ce 0x21c19c44558952 0x5416744578536 0x77a14dc29b0672))) (q (q (w 0x6e422981f50146 0x276232809c83bf 0x11b606c806301b5 0x11d2237c3ef0c81) (w 0x21c11b43ed87da 0x17ec1fb860a846f 0x1246015868a87ef 0x7600e8065050d)) (q (w 0xfda032c31f0df9 0x17d432585f90946 0x95e12b827687ef 0x7f2046c08d0cd1) (w 0x8b435c41fd871a 0x129612c81ea8943 0x7ac12782550301 0x118425244ad87ee))))) (q (q (q (q (w 0x9861fb8260894b 0x11ee23d82150919 0x12ce23082590c71 0x12d623082590939) (w 0x18606e80a500c1 0x602052c3f704a5 0xfdc11d418187ee 0x8761fb821c8477)) (q (w 0x1a32129c3f70d05 0xfdc31e44bd87ee 0x134e1fb852c899f 0x1a8a26ac3f70cad) (w 0xfdc12244db87ee 0x1e1fb8006848b 0x19c2272c3f70ba9 0xfdc0c444e787ee))) (q (q (w 0x6ce1fb81b28313 0x32005c3f70015 0xfdc27d400d87ee 0x88e1fb822289eb) (w 0x1b2a135c3f704d5 0xfdc01f44fb87ee 0x43e1fb810e807f 0x18ca285c3f70d21)) (q (w 0xfdc2e1450d87ee 0x14c61fb86088a5b 0x1982217c3f7085d 0xfdc226453987ee) (w 0x1136003800e87ef 0x15422a0c2ef0a0d 0x94a2abc5550946 0x96413b82730356)))) (q (q (q (w 0x8a405245598242 0x158613b82790453 0x6c410e80a504e5 0x9da2b0c5610356) (w 0x2c226456984b2 0x6c4052444d801a 0x16922b5c27304f2 0x884296456d8946)) (q (w 0x29429682768adf 0x15ac11882210ae3 0x14b22bac1250ae7 0x15de13c8273049e) (w 0x884269852d0ce5 0x136c36045798aee 0x68c23e850c8af7 0x11842bec49d0caa))) (q (q (w 0x3fc0b5457f88fa 0x6040e1821103d2 0x11aa0b5c46107ee 0x12a42c7421187ce) (w 0x8ee11d84c288d7 0x19222a3c6510a8d 0x8bc2b8458182ba 0x87e090856b043e)) (q (w 0x95a117c1450cb9 0x6c40b542578ade 0x5ae12c82710356 0xafc17e82ff0931) (w 0xfde13083f685fb 0xb5401683eb057d 0x15be1c48397059e 0x15c622e84190cb5))))))) (q (q (q (q (q (q (w 0x9aa1b1c47906c5 0xfe432a426b824a 0xb3c1f5830b072e 0x93c0c0458385a2) (w 0x95e12b8576849f 0x12040c0852d0bd1 0x8b40e4862d0903 0x95e08c82568393)) (q (w 0x184a127c255049d 0x53c0b842558096 0x841e04017802e 0x5bc0c382608043) (w 0x8720b8c46103d2 0x144262421d8db2 0x1742148c3710522 0x21403c84f70b02))) (q (q (w 0x8760de821c810b 0x198a042c1bd0109 0x2c42e843718282 0xc4417240ab8156) (w 0x11405540b1861a 0x9542ee8553022a 0x5642e840ab8bba 0x2ae06680aa82b3)) (q (w 0x60212ac39105c9 0x129c2fe430d8cc6 0x5bc0cd86b08623 0x135421680cb0056) (w 0xcec0ec871b03ae 0xa9c19f43918096 0x170434e830c8783 0x5cc0bb819909aa)))) (q (q (q (w 0xc360a2804b07e2 0xb6417b82a505a9 0xea430f442d8c76 0x10540a983c6898b) (w 0x15de0d1850c878f 0x21630080850af5 0x121c1a782690b5d 0x11427b85a68af7)) (q (w 0xc440424045824a 0x154c2ee80450b76 0x116c2c240458b5a 0xd441a6804508e2) (w 0xd442a94045869e 0x15ec2dd8561024a 0xbbc1cc4085869e 0x116e23e848f0a0e))) (q (q (w 0xeb402b832d01e1 0x132c263851101fa 0xcfc1d285050a06 0xfac15380710be6) (w 0xb54167871b0a7a 0xddc2b781950246 0xb9c187868f05e2 0x116c10984d507fe)) (q (w 0xcec261848f0a0e 0x18dc2af806d0632 0x2ac2b3804b08fa 0x177418685f10886) (w 0xd3c1a88553069a 0x159c05482490212 0xd441a685530156 0x76c23e86370abe))))) (q (q (q (q (w 0x2ae1a7860108a6 0x1804055861b0b75 0x1161a78045010a 0x2161bf838905c9) (w 0xafa055c64b0089 0xd6416882d505ee 0x13dc05a8147053a 0xef207ec04b07e2)) (q (w 0xbc14341098852 0x5a60cc8168805f 0x15aa0cac37f05c9 0x9da0ccc11b04a6) (w 0x46c0cc825d0356 0xaac154841c8237 0x92608a839c8333 0x952153c68f0bb9))) (q (q (w 0x102c17242558dce 0x15fc305838906fe 0x9242a942ab87ee 0x92415382548493) (w 0x9262a981150bba 0x5ae2bc847d02d5 0x2920c4c19b0311 0xc0431c40b38166)) (q (w 0xfe212ac47d0936 0xf842fe432d8342 0x52c1de441d8be2 0x10641e64453853a) (w 0x3cc02880f0879b 0x3ce157809881e3 0x134c11880a50ae1 0x5e0ab8016855f)))) (q (q (q (w 0xf320fbc1f706c9 0xf3622e81810a72 0x123a282c3f90cb5 0x954282456b880e) (w 0x15c6102823c8a0b 0x3222a0c541091d 0xf2c16740c98832 0xdfc172830f05aa)) (q (w 0x117431c82550cb6 0x15ee0ca839c8797 0x143424e82550329 0x130c247817f080e) (w 0x10f40fb419588fa 0x18618e806083ef 0x66218ec451078d 0x41c07d419984fe))) (q (q (w 0xbc4376847481f7 0x109c247842b0662 0xcf41e4427f88e2 0x109c21981f0867b) (w 0xf2601683f6878f 0x53c00fc01f0795 0xd640ba818504c2 0xeac1ec85f302be)) (q (w 0x3f415543ab87ae 0x16b402583ab0be2 0xf2415d40fd8bfa 0x27427c8371082e) (w 0xf842f985f1074e 0x17f407e85dd07ba 0x1a07ec3d70b5a 0x116a155c30f0616)))))) (q (q (q (q (q (w 0xbc416a42bb861a 0x7342bd4371891e 0x98400f42a7854e 0x5d4327818509ee) (w 0x12c1f5815f06b2 0x12740f28172803f 0xb4406b83970d8e 0xc17e815505a6)) (q (w 0x556230804b000a 0x13dc17e815d0c9d 0x48c02581550c76 0x160a0aac461024a) (w 0x12c1fb858902f6 0x1b1c0b8418588c2 0x14142c181e503c6 0xbf40c284c302fe))) (q (q (w 0x11f402580050006 0x16b419d801f08c2 0x4742af821703e6 0x111c2dd82490ace) (w 0xa9c09181250b46 0x154c1a685dd0dd6 0x3ea0b8c64b06a2 0x6162648519067a)) (q (w 0xf6c27080570971 0x147c26580fb014e 0x10840cc86a50a42 0xeb41b68139083e) (w 0x13fc287832f0766 0x5441cc8377030a 0x7b4123828d0592 0x17c03385050b06)))) (q (q (q (w 0x25c0bd818305fa 0x13dc38d83f7041a 0xa441d2815502e2 0x173c2fb83190be2) (w 0x3f4082847d0096 0x14f42fe84610656 0xcec00f81ff0be6 0x157c10b81f30b5a)) (q (w 0x16ec1248567023a 0x48c09285a3088e 0xd342ee86eb054e 0x65432583510aa6) (w 0x85c0f985ad08c2 0x9242b385a3088e 0x4942dd811d0abe 0xd442a9834d054e))) (q (q (w 0xdc4172401f8c96 0xaec1c4837f072e 0xa9c00f80ab07ae 0x1774375804b08fa) (w 0x17dc1a8834d0aa6 0x814133401f8c96 0x4c202fc17f0a0a 0x14e40ba84cf033a)) (q (w 0x32c0ea822509aa 0x10b431d802d057e 0xe441eb8143027a 0x1dc2d18045061a) (w 0x1c6c08e81150abe 0x154c2ee804b0cde 0x192c2fb8351069a 0xcec00f80710dd6))))) (q (q (q (q (w 0xe041ce401f8656 0x12e1bf8644808b 0x162c00fc34f003d 0x1de19082e480cf) (w 0x130a04bc07d0911 0x13f430540a7855e 0x62413c40ab88fa 0x66c0c040cb84e6)) (q (w 0x10e42d8844881fb 0xbb415141158866 0x5561bb83c08263 0x5c613081c303e1) (w 0xa120c1c3570d5d 0xa8414f800b001a 0x6261b48508830b 0x19920cac2070479))) (q (q (w 0x7c4249848f0386 0x16402e4199878e 0xbb417d800a80b3 0x66e151833080bb) (w 0x17720cec13d03a5 0x14fa01cc53d0072 0xcda0f1c0a90146 0x1c00582890126)) (q (w 0x7fe2038185001a 0x152a106c25d0e29 0x66a10bc35706a6 0xd5c2a1419b8dfa) (w 0x92623e85410896 0x99e2c784a90b0d 0x99a148c0890a11 0xa2419842498492)))) (q (q (q (w 0x13d40c28007001a 0x182c20386ff06fe 0xc842c982168547 0xa8c157c1ff054f) (w 0xaee30586f30c36 0x171c30a84250329 0x135a0cac4c30642 0x99a15fc6450952)) (q (w 0x162124c2490576 0x83201dc2e30076 0x130c26980598836 0x181430a8570841b) (w 0xe6408e82fb0b92 0x99a15dc389039a 0x1502124c249041a 0x99e23e844b0546))) (q (q (w 0xfd42b780250189 0x118400b83f70cd6 0x68400d42a384ae 0x10ac191865b0126) (w 0x134c29685090b8a 0x88437980ab014a 0x12ca0d0c61b0986 0x186c05585790546)) (q (w 0x182c23e850705e2 0x130c110852d09a6 0x682151c0a70516 0x1bcc30d8267055e) (w 0x68610682490c16 0x17c0b081b702dd 0xa24091817f029e 0x21c03d80d30856))))))))) (q (q (q (q (q (q (q (q (w 0x14242e283a30106 0x150405584c30c9a 0x3442b8863508fa 0x45428483a30106) (w 0x150405584c30522 0xd5c2a340d388fa 0x68412480d30247 0xafc0ca82a681a7)) (q (w 0x2ac30580d3080e 0xaec09140d38342 0x34c0d080ab0986 0x4e41aa829281a7) (w 0x137428a83af075a 0x13bc0fa81b90396 0x1642091c445074a 0xb9c09185ad0546))) (q (q (w 0x7c19d85070be2 0x84c30583ff08fa 0x154c03980a70be6 0x130c269805904ce) (w 0x1bcc2af861b0b46 0xc842c981828247 0x154c305812303fe 0x130c269805904ce)) (q (w 0x164a091c6f30c36 0x17740ff81a18642 0x48c1ec83dd0be2 0x17cc02c853b04ce) (w 0x134c379861b0956 0x17f42438269014e 0x48e261860b01a6 0x159c0f980710a11)))) (q (q (q (w 0x11142618213071a 0xfe424f41b78be2 0xcda0e5c17f0ae2 0x89c07c85350856) (w 0x72a0f9c4c30222 0xe7c0f9857103ba 0x130c05585a3036e 0x34c2a081230b76)) (q (w 0x11f428382f105b2 0x5620dbc1db0c16 0x2440e88049035a 0x141c34785090252) (w 0x1354148808f08fa 0x1bc2c881830986 0xcec1c680c701d6 0x76c23e850705ba))) (q (q (w 0x154c04784c3044a 0x48c0db83990522 0x12623e854101a6 0x14241d180d10c69) (w 0x1be23e8541022a 0x19dc047c0630125 0x14140af81990a12 0x2ac130833b02fe)) (q (w 0x3e40c440d188c2 0x3ae26181830d1e 0x7f426180d10b21 0x136c055826100de) (w 0x984037855301d6 0x34c28380490b5a 0x48c05584c308fa 0x65415d82e48093))))) (q (q (q (q (w 0x1da037c0ab0986 0x2140c185930df2 0x124203806f0aa6 0x12606981230c16) (w 0x10cc116819d0989 0xc3c1cc406f8a0e 0x34611f81de80ef 0x15042cb84310335)) (q (w 0x6140ff854881a7 0x15ac005828881d7 0xcc404b808d0862 0x122046c18501d6) (w 0x19e033804984fe 0x179204bc3570a99 0x192c024801f0a5e 0x16cc2ba809681d7))) (q (q (w 0x7c02480670952 0x25e024801f0bc6 0x7c04b86170bc9 0x12603380eb0092) (w 0x19e20982a904b5 0xa2204bc1450d85 0x9b426840eb800e 0x3e621c842b09a6)) (q (w 0x12c2025c3890095 0xa3c03a804d006e 0xe141a140378272 0x45618f834280eb) (w 0x39a087c38d021d 0x3fc035820701ee 0x1742091c49300d7 0x284162854108a6)))) (q (q (q (w 0xb7417083148273 0x5642c9854082b3 0x4e411e417f88fe 0xd1421484930762) (w 0x48c07180e504f6 0x44423f82dd0ac6 0x4e61cc839d0232 0x17940bfc32102fd)) (q (w 0x17b409c83148313 0xb741708189003e 0x4e61ce81170732 0x5640c4c3ed0a81) (w 0x45c1cc813908fe 0x12a42f54139873a 0x4240a582e282b3 0xd1416182c504f6))) (q (q (w 0x5642da41098142 0x1242a08109032b 0x3fc07183990272 0x46408880e5047a) (w 0x124c2478191073a 0xb74170831508fe 0x38e1cc839d022e 0x12407185630329)) (q (w 0x38e1ce81190272 0x124c07b856302b1 0xc4c094801f08fe 0x38c1ce82690732) (w 0x81c07a80d681cb 0x48c1a282c70926 0xe64071847f0ac6 0x7c0ac40f7873a)))))) (q (q (q (q (q (w 0x190a072c0e501ee 0x153a07bc39d01ee 0x4b207fc01f06ba 0x3dc07f8109872a) (w 0x39600f82e101ca 0x39c1a280090579 0x39e249820700d6 0x9ea07bc01f0329)) (q (w 0x39e07384630246 0x49c08f80f70ac6 0xb7417080e5062a 0x38c1ce839908fe) (w 0x11fc17080e681cb 0x39e2b180e3073a 0xb84073811f0629 0x39e1cc839d05ba))) (q (q (w 0x6441d483e506cd 0x39c2f68493091e 0x7c23f82dd05c2 0x4242f640f781ca) (w 0x11fc17080f70312 0x396072801f0732 0x3d207bc0490bc1 0xc84199836b040e)) (q (w 0x39c24980f708fe 0x394071839d08fe 0x12430685e081c7 0x5fc1ce836b00d6) (w 0xe6407180e50626 0x3da035c47f0926 0xc4c0bf806b064a 0x1ae072839901c6)))) (q (q (q (w 0x5d40b783b7029d 0x3961bf84b481c7 0x1adc0f440e788fe 0x93c13881b5095e) (w 0x1b0c0de822d0292 0x63207ac4a10a16 0x162c37a84950b52 0x7b40bd823102ce)) (q (w 0x1423380bb095a 0x1242c681c50012 0x426156834281ff 0xc7c03280930665) (w 0x162c379858d0223 0x3fe07a804901fe 0x19436683830119 0x172a08bc5ed063e))) (q (q (w 0x2341c18115068e 0x47e233831f00ca 0x3fc2c580e70b1a 0x176207ac04901ea) (w 0x3e42c980ff86be 0x102424041238af2 0x153c09184950926 0x39c04b8117023e)) (q (w 0x25e13f80f50092 0x176208bc16b01e9 0xd7c0b783310596 0x18fc00b8677029e) (w 0x9bc26980f902ae 0x153c08b823104da 0x17b407a857904ae 0x72404b804904fe))))) (q (q (q (q (w 0x7e4037401781ea 0x7e4006406f845a 0xd1c0f5838304da 0x15e408881c50176) (w 0x119c37a806f0ab2 0x3d40738097002e 0x5c14b85e0802f 0xd6c2ee40178092)) (q (w 0x25e195835d00df 0x7c1ae86290bd9 0x5c00f82970a9e 0x39e1c18108802f) (w 0x195200bc26b002d 0xdf403540f588be 0x1d622f807481f3 0xd0a084c0030185))) (q (q (w 0x9ca088c2870512 0x31208bc12104a6 0x6e406840c580c6 0x47e024859e81a3) (w 0xe7207ac38501e9 0xa1c03a412386fa 0x192c17241398512 0x13c402484e90946)) (q (w 0xb8c16d82df0272 0x5261c1820e8273 0x18020acc37d041d 0x1242d741678092) (w 0x1aac015869482d7 0x128c2f7417b837a 0x62628e819682ff 0x63632280070271)))) (q (q (q (w 0x6461878531001a 0x6020cbc1af04a5 0xd120ccc4ad0386 0x1b720cdc2ff0602) (w 0xdf413d419d8646 0x6be0418338835b 0x36c19980190b31 0x6608e81af0dde)) (q (w 0x36e27d82ad000d 0x126a08ec29f0671 0x2bc00741af8cf2 0x4041d0400f816e) (w 0x40606d8348815f 0x19b20dbc0030125 0x168a05fc467017e 0x65c27241c98c96))) (q (q (w 0xe542264197897a 0x181430141cb8616 0x9520e8c2fb05ee 0x4b2059c45f0166) (w 0xd742ce412d870a 0x14e0c7805283bb 0x3a08fc11f0ad9 0xc7c306400f80ca)) (q (w 0x722007c00f031f 0x240db41df88d2 0xcc400e836a836f 0x15141af859a803b) (w 0x7ce241828283d7 0x7ac18781cb089a 0xe1408a839905ee 0x3e0e4845f001e))))))) (q (q (q (q (q (q (w 0x3f20e4c47d0af9 0x30a07ec205030e 0xe141a186a1064e 0x1cc2ae41cb88be) (w 0xa120f5c59f0a9e 0x13aa0fcc3bd0cce 0x7e40a581fd8272 0x17b410b80fe8297)) (q (w 0x5ac2f640ff8306 0x11542ff85b883f3 0x6560ca85ec83ff 0x16ba102c3850391) (w 0x7c2a7420d83fe 0x125c0f842178a9a 0x5fc2f541f18876 0x8960c283b882ff))) (q (q (w 0x3240a081710301 0x32623283e70422 0x16442c6834f0b15 0x179400f85ec82e3) (w 0xae41f281708423 0x10e4198417183fa 0x11940b88185005e 0x5c60c280c8805f)) (q (w 0x70c1dd81410799 0x119406481f105e2 0xca404e83e7074e 0xae4016802f02e2) (w 0xb60fe800b02ca 0x2fa017c40b0115 0xdfc035408b870e 0x27606680fe80d7)))) (q (q (q (w 0x56205fc48301c9 0xe4c0e840c9864a 0x19e227806681cb 0x5f2068c1f501a1) (w 0x41c078405f80be 0x3fe103810281e3 0x40e22082190c21 0x41e22f8385041d)) (q (w 0x5061c180e50731 0x18020acc6d509bd 0x6d20b2c64b069e 0x9cc0c381af0606) (w 0xb4a0b8c25904ee 0x14dc37b417d8562 0x6d625b84ec835f 0x5c20e8c4a90b29))) (q (q (w 0x168a0b8c21f032e 0x47e2d081df023e 0x7720cbc2e103e5 0x47c0f08545001e) (w 0x16840e881df0b46 0x1632007c1df0b46 0x13c208fc5ef0ae6 0xe8c0e682ef00d6)) (q (w 0x128c08f41d18c16 0x47e23485eb032a 0x38a0eec37f0dfd 0xcc284858d0036) (w 0x1b24067808d02a2 0x138c260806b0c16 0xd7426c84df0bc2 0x7ac02c81b903ee))))) (q (q (q (q (w 0x8b42698231001e 0x484082821304de 0x153c04f81fb0472 0x4642b282690c86) (w 0x130c00b85ab023e 0x65400dc17f002f 0x524005409f88d2 0x120c24e40c98192)) (q (w 0x8240c040cf88ba 0x47e095800e81c7 0x4ae2f781650bcd 0x12e02586e50c89) (w 0x163a0a4c38f032d 0x19120a8c5db0c2e 0xc7c0a480770d7a 0x17ac2f1845f070a))) (q (q (w 0x17f42ed835706ba 0xd742f1416582a2 0xe720bfc3850cfe 0xd5c2f541958242) (w 0x176c0a885fd02fe 0x7742a8415182ca 0x594347804a82cb 0x176c0a88551024a)) (q (w 0x5460bd800e8097 0x5962aa835d0bcd 0x9e013802503cd 0x2ec33e81ad01b5) (w 0x12400b40bb88ce 0x33e1bf80ce802f 0xb4a06dc12102e1 0x176168809900ba)))) (q (q (q (w 0xe8a04cc4170e29 0x8a412240d381a6 0x754007417189ce 0x5fe15583fa82f7) (w 0x176012802b00b9 0x636006800b0319 0x632075c00b01d5 0x91c068419786fe)) (q (w 0x394057819a83ab 0x2be1c2812d01ea 0xa0c24c82fb0731 0x634298817c81cb) (w 0x5c60b8800e82fb 0x1b220cdc2fd0535 0x11440a9831d0da6 0x2f61ec80bc83bf))) (q (q (w 0x117c1c980810c05 0xe3c0c2822a8103 0x182c0e480ab0662 0x163422f831f0102) (w 0x56c2c640818092 0x2ae3258591069e 0x162c040c08104a1 0x2ae32585910156)) (q (w 0x150c325835d0b21 0x1642055c0ab024a 0x2ac2c5864b0102 0x11041b240818b1e) (w 0x37e06f82028157 0x56e325846b0b21 0x2060ad80810b0d 0x16420adc1c1001d)))))) (q (q (q (q (q (w 0x4f400741c187e2 0x7260e9800e827b 0x3a0e9c1d7001d 0x76400740898112) (w 0x24e0e3809283af 0x3a03cc079001d 0x244007407f80fe 0x50e0a1800e8123)) (q (w 0x90a0dec1bd001d 0x6fc00741d9838e 0x5160a2800e837f 0x3a0a7c1c7029d) (w 0x1aac00741eb8cba 0x7ce34d800e83e3 0x3a0fbc4f3001d 0x1a1c00741fb89aa))) (q (q (w 0x67e0cf800e8407 0x3a097c12f001d 0x88c00742078c36 0x87e32c800e8413) (w 0x252111c235001d 0x8740074095838e 0x89e117800e843b 0x3a114c561001d)) (q (w 0x71c02f422b88a6 0x2360e3808c80bf 0x3a047c1c7011d 0x18ac007419d833a) (w 0x52e0a5800e845b 0x3a0dbc1c7036d 0x7bc00741c78dae 0x7be04f85ec801f)))) (q (q (q (w 0x2cc30f805f03f5 0x5f416782a5076a 0xe140e5800305f2 0xc2c16c80af01f2) (w 0x117c11d812d05fe 0xe20780f50346 0x189c17283210665 0x192c31380850df2)) (q (w 0x2be185819080bf 0x88c0a584350669 0x67416682d50052 0x18c10781108053) (w 0x117c18f80650666 0x19a2059c18f070a 0x1bf409c4111810e 0xc7c06082c10096))) (q (q (w 0x2ee1cd80ba825b 0x4a41ce412d825a 0x1c1be83990626 0x39c045870d08ae) (w 0xe6c096831f08ce 0x2ec18f80c103fa 0xd1400e800c800f 0x1bf404780930696)) (q (w 0x761cd831f084e 0x32406181ad0201 0xd2c34f800a8117 0x117c045400b856a) (w 0x1e1cd8007063e 0x341be801d04f5 0x2409780630696 0x1bf40fe40098736))))) (q (q (q (q (w 0x2400380a1063e 0x2606481fc800f 0xcc414280b70015 0xe6c18f845700f6) (w 0x1f422f80088017 0xc7c00580070e1a 0x1e18f83330736 0x1292004c04b0b71)) (q (w 0x5342c8400b838a 0x61c2b4400d8332 0x2e4233800d0de2 0xd342d685ed024a) (w 0x7632585ec801b 0x72025c6a70a49 0xbbc206407d813e 0xc8c19080ea8117))) (q (q (w 0x28603f81d28127 0x64a05bc0490bd9 0x2e614c8339002a 0xa6405c83230661) (w 0x2bc0e080288173 0xb52014c2990342 0xa640d080af0382 0x2bc1cc40b98172)) (q (w 0x3061c2806b0177 0x10ac191819b0511 0x165c3138501036e 0x134c035805905ca) (w 0x130c3798207014e 0x334325847d0422 0x6e00f801a80d7 0x1ae060801700d5)))) (q (q (q (w 0x1242a7864303a1 0x1ae03580c104d2 0x6e00f801b0039 0x272002c0050211) (w 0x20200ec06b04fe 0xe0c00e401f8356 0x23e0478344814f 0xe6417b801d00ca)) (q (w 0x7340908281014e 0x124c1368254803b 0x74199842b0862 0xbdc047401d839a) (w 0xc7c0ca83990666 0x1242a7838300ca 0x85a00ec281003a 0x740e681250282))) (q (q (w 0x23e237808080cb 0x19400e806b00dd 0xd7c032406f8c96 0xd7403740a780de) (w 0x7403580a70bae 0x29435d401d80ca 0x2342e24065870a 0x74037c31f01f2)) (q (w 0x9fc2f64017802e 0x7403780170092 0xbe0178064802f 0x7401780f90319) (w 0xbc07b801b005f 0x32a00bc0170037 0xea017c017024a 0x24c0d9833300f6)))))))) (q (q (q (q (q (q (q (w 0x165c18a8053031a 0x6c06983a30222 0xbc110823309a6 0x1ac00e8017024a) (w 0x89c0404017840e 0x760af80808037 0x202017c2b300e9 0x5dc040403b8286)) (q (w 0x19609e808080a7 0x20201ec03d0101 0x584040406b87de 0x1d60a2808080df) (w 0x1e603c815b03a5 0x5ea046c16f0101 0x8a404040a78866 0x2e42f840c1824a))) (q (q (w 0x32610e80808187 0x62065c11b0101 0x5cc04040198106 0xf741f185f28107) (w 0x39e0ae808081a7 0x522033c3d900cd 0x117c10240eb88be 0x3e613e81b481ef)) (q (w 0x10cc0fb80e3014d 0x4060d8808081c7 0x202084c13f0101 0xfc4040411187ce) (w 0x4a61f580808237 0x202096c16d0101 0x10404040438086 0x4e60ab80808083)))) (q (q (q (w 0x20209ec1470101 0x5d40404047808e 0x4fe03a83bc8103 0x506232801d07a1) (w 0x20c2e98109049d 0x4f414e80208213 0x50e00e86948043 0xeea0a2c26903f1)) (q (w 0x8da0a3c3a70222 0x2d40fe41498086 0x7f205ac46d01b2 0x199a013c0b5004e) (w 0x2d608883a7027a 0x53c0c081c30211 0x2040418101003e 0x11ca040c129003a))) (q (q (w 0x5a4041406b80d6 0x1d410f410980a6 0x2e056800a827b 0x11042028135075d) (w 0x12407b809e815b 0xe14083820a8297 0x52c0ff414d88be 0x2425185de82af)) (q (w 0x5760ab82690296 0x121420c81010301 0x57e24e849f04ea 0x155a0b0c12702e1) (w 0xd4c04f41698296 0x5b60ae815703c2 0x5740b6835f02d1 0x164071849882bb))))) (q (q (q (q (w 0x53408382ff0446 0xe1422f831f022a 0x127c17f814c80b3 0x38e1c2831f022a) (w 0x4940a4800b004d 0x49413c400b84b2 0x264067818c804f 0x1141c5818c819f)) (q (w 0xe741c48196808b 0x4560ae81078d1e 0x52c00484a302c9 0x4940ae82c104d2) (w 0x5a2004c157022a 0x55c08a812506ae 0x240ae8007013e 0xf402181fc8013))) (q (q (w 0x8608d8020813f 0x3f60f280fd0119 0x45623080c90035 0x48413b801f022d) (w 0x2fc057844a822f 0x1a605680688293 0x5fc193805d0511 0xe54159802f0d42)) (q (w 0x50c21b8140805f 0x50c219868080bb 0xbe094802e815b 0x506020804703f9) (w 0xbcc31783fd02bd 0x52e22e838d04be 0x1772043c08703f9 0x17cc06983d90186)))) (q (q (q (w 0x34e07b820c8187 0xcb424d40f784d2 0x53631a81e70866 0x49c09180b10745) (w 0x2b412c80e28247 0x7d40ac80aa815b 0x16b2039c21900e6 0x42c04d8073015a)) (q (w 0xe422f818f0a56 0x18042a981230a7a 0x154c1ad855f002e 0xe140ca40398bba) (w 0x8201cc5bb0072 0x3ac05d4021808e 0x3dc01c8385005e 0x360ed800c8073))) (q (q (w 0x3dc2dd81e10071 0x59c2f6403988b2 0x4407c40478072 0x154c01c809c8137) (w 0x2b61a885e48157 0x75205dc34d0bc9 0x1c42af80cf0432 0x154c02f819500ee)) (q (w 0x12430084410156 0x2b42dd80390bda 0x1de2a980390bda 0x1cc019812905a9) (w 0xa5408281210abe 0xe42f680a3020e 0xdfc04280af015a 0x16ec2a985ad00ee)))))) (q (q (q (q (q (w 0x17cc02486010156 0x172019c0390bda 0x504040405d8252 0x2e403bc143038a) (w 0xcc2f980ab0b76 0x714010802c8103 0x50c02e8077012a 0x26405f845d01b6)) (q (w 0x124019808104b2 0x16ec01c85ed0be6 0x18403440218156 0x137c12584e30a2a) (w 0x34401a84d909ba 0x14f410c80730206 0x49c03881df0abe 0x17c08286190242))) (q (q (w 0x30c2f883a5020e 0x17f42fb85cf0172 0x7d40dc83c30b76 0x8402384410146) (w 0x154c05580390bda 0x154c01c85ed015a 0x15c18382f4805b 0xce20982a906f6)) (q (w 0x3141cc83890299 0x2bc08c8121036e 0x96405f810700be 0xb42d684610b76) (w 0xe405580210786 0xb61a885ec8043 0x154c01085e50072 0x11e01c81448043)))) (q (q (q (w 0x3fc0ec40218042 0x43c13981a50202 0x97c089849f0c5e 0x17603d808680af) (w 0x17404f84910119 0x4b4112406980f6 0x1ce1988435077e 0x9c034818b0149)) (q (w 0x15a013c12502c6 0x15e092814b071a 0x1a61bc80e106c5 0x9c08e80850dfd) (w 0x1ca03bc5bb0042 0x7740e6808b030a 0x1dc08081250896 0x1ce2dd80170042))) (q (q (w 0x4d41ef824d01f5 0xdc03081cf0002 0x148c29384cb0976 0xf5420884230a52) (w 0xd04041820107ea 0x364052814f0302 0x12440d3801f0202 0x174013809f0046)) (q (w 0xce4173807100f6 0x4c41bb80850a7a 0x77437f83050162 0x6e42fb85cf0896) (w 0x159c0548441024a 0xe42f6802100ae 0x10042ee841d0432 0x16ec00b86010be2))))) (q (q (q (q (w 0x12c2d680730bfa 0x5c02b8039024a 0x177405d80210b76 0x41c2af80390bda) (w 0x32c01085bb024a 0x3ca000c5bb0042 0xe40fc401f882e 0x60238000804f)) (q (w 0x842f2800b004d 0x34000400b8002 0x7e400585dd0042 0x524010400b8072) (w 0xe40fc800b0002 0x180400b85ba8003 0xeec080840c8017 0x192c000400d80a6))) (q (q (w 0x974080842e8003 0x200bc117014a 0x4e40f440018012 0xe7434780448043) (w 0xdd417440278232 0x8b434b81fc806f 0x4fc17880e9001a 0xe9c0888147016a)) (q (w 0x36000807508c6 0x2430080b3016d 0xac06b4039811e 0x61c0fe803d011a) (w 0x7cc0df82410542 0x3c0e9801900f2 0xe4243808903ae 0x154a007c00100ea)))) (q (q (q (w 0x30400740198012 0x1a2007c0190002 0x28200cc31b06de 0x242fe402b82b6) (w 0xf42538038807b 0x16ec0068058808b 0xe424385ed008a 0x3600080090052)) (q (w 0x32015c0010055 0x3c00480290306 0x40b0400d8002 0x36047800c801f) (w 0xa60fe80430211 0x411586e30875 0x10e00485e48073 0x74a022c0010391))) (q (q (w 0x40eb40478002 0x14e000807e8097 0x4ea02bc0010121 0x40de40598002) (w 0x18600081ea80bb 0x7ea034c00103e1 0x410140738002 0x1ee000819e80ef)) (q (w 0x4ba03fc001023d 0x410440818002 0x216000822c8107 0x71a043c00102a1) (w 0x403a40898002 0x22e00080c080eb 0xea046c001014d 0x4032403b8002))))))) (q (q (q (q (q (q (w 0x1e6000807880cb 0x6a048c0010229 0x409e401b8002 0x600080c8812b) (w 0x1e408d803f0051 0x11642fe402980ea 0x23c2fe403f8012 0x178c01f85eb069e)) (q (w 0x192c300403f801a 0x4ac325821080f3 0x154c01780288133 0xa603e80090bba) (w 0x16dc21884350071 0x117c08d86230c1a 0x129c03c4039870a 0x33401f800d0006))) (q (q (w 0x156c0fe4003805e 0x394002808901da 0xe400185bb0a56 0x1774017845f070a) (w 0xa406680750012 0x22c0b5400383de 0x241a88553000b 0xe00680430006)) (q (w 0x17b42a9808b01a5 0x129c01f40298012 0x341ad80288073 0x2400240298006) (w 0x60c2a940058052 0xb040148009000a 0x262001c08f0006 0x5407e40058012)))) (q (q (q (w 0x4e403d81e90c42 0x174004860100e6 0x119c04a801b00ea 0x1ac01f84a70006) (w 0x3400240158006 0x16ea002c039002a 0x1400180090122 0x7f2001c00300d6)) (q (w 0x11a002c05300ae 0x12a006c0570076 0x2140fe80570076 0x86c10a83e8802b) (w 0xc7c04086d08037 0x16ec04585528053 0x5e426680588073 0x5600080148077))) (q (q (w 0x17b4207857701e9 0x124004860108fa 0xc4201fc0090c02 0x19aa01fc03f0012) (w 0x82024c1fd00fe 0x86230805d04c6 0x12623080050091 0x98403280fd00c1)) (q (w 0x39c0f681e9004a 0x17400680830092 0x3f2010c02108c2 0xac02281fd004a) (w 0x192c01f402580ba 0x19c04d86f68057 0xbaa01fc401017a 0x100c1ba80510612))))) (q (q (q (q (w 0xc406a805a808b 0x7e03782b7003e 0xcc427a86f90125 0x2f401f828d05ce) (w 0xf4c06e80ee8063 0xfcc16b821b009e 0x104094801e8093 0x11ec10d803a803f)) (q (w 0xde0088375006e 0xfc07c851d0065 0x100421f86f70022 0x1540c44011817a) (w 0x54c20a81a9049a 0xdc0084033863a 0x14cc00c80bd0dee 0x100421f83c50a22))) (q (q (w 0x2bc35a833e8023 0xc41b0831b06f2 0x10fc2fb80bd051a 0x177400385ed0be2) (w 0xf3a00cc0030086 0xd400980ef026e 0x4e263810d009a 0x12412581bb01bd)) (q (w 0x6c078848b0026 0x131c086804505ae 0xe640aa82ce8027 0xcc418b8321015e) (w 0x12fa00dc0070bda 0x11e4070836f06f2 0x6c14680130636 0x6428b850f0a26)))) (q (q (q (w 0x44281851b00ce 0x17cc06183a50066 0x140118041003e 0x17b406381e300e2) (w 0x9c02f861904ca 0x10c2ee8107000e 0x17c42fb803d00da 0x43400580cd0b5a)) (q (w 0x157c01c800f0a7a 0x2401585bb002e 0x173401440058006 0xb0404e838508be) (w 0xe42dd80cd000a 0x16021802b0012 0x7b413080650049 0x34230801d0ba6))) (q (q (w 0x21c00a400780ba 0x1184003828b0042 0x160018043000a 0x84c09981af0919) (w 0x1b44031808d008e 0x10c421984770c1a 0x1bec01782830be6 0x110c1c2845f0b9a)) (q (w 0x157c1b98039019a 0x17f420085bb002e 0x14004800b0be2 0xe401680030056) (w 0x25c01580050012 0xac00280090072 0x21c00080768007 0x16ec001846100d2)))))) (w 0x325802b0012 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2720983 : (runProg 5 (evenMask 217) (s2720983,get4 s2720983 0) p2720983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h44 h64 h81 h92 h110 h112 h120 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1447,Z2764,Z4165⟩,⟨Z496,(R u37 (R u1 Z1677 1) 37),(R u121 Z3138 121),Z496⟩,⟨Z756,(R u101 Z1998 101),Z3710,Z756⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u112 Z2412 112),Z4011,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z87,Z1530,(R u64 Z2873 64),Z87⟩,⟨Z520,Z1758,(R (R u127 Z3262 127) u128 128),Z520⟩,⟨(R u112 Z819 112),(R u121 Z2096 121),Z3792,(R u112 Z819 112)⟩,⟨(R u85 Z1168 85),(R (R u112 (R Z2486 u108 108) 112) u128 128),(R Z4046 u120 120),(R u85 Z1168 85)⟩⟩,⟨⟨Z177,Z1550,(R u57 Z2953 57),Z177⟩,⟨Z558,Z1818,Z3437,Z558⟩,⟨Z922,Z2214,Z3920,Z922⟩,⟨(R u121 Z1271 121),(R Z2593 u122 122),Z4081,(R u121 Z1271 121)⟩⟩,⟨⟨Z429,(R u127 Z1592 127),(R u127 (R u121 Z3038 121) 127),Z429⟩,⟨Z622,(R u101 Z1895 101),Z3570,Z622⟩,⟨Z972,Z2276,Z3961,Z972⟩,⟨Z1365,Z2659,Z4114,Z1365⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1482 85),Z2797,(R u65 Z25 65)⟩,⟨Z501,(R u101 (R u65 Z1703 65) 101),(R u64 Z3160 64),Z501⟩,⟨Z780,Z2027,Z3735,Z780⟩,⟨(R u85 Z1106 85),(R u127 (R u112 Z2416 112) 127),(R Z4020 u20 20),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1537,(R u121 Z2936 121),(R u65 Z118 65)⟩,⟨Z531,Z1782,(R u64 Z3282 64),Z531⟩,⟨Z824,Z2112,Z3832,Z824⟩,⟨Z1192,(R Z2537 u81 81),Z4053,Z1192⟩⟩,⟨⟨Z186,Z1559,Z2999,Z186⟩,⟨Z563,Z1856,Z3460,Z563⟩,⟨Z927,(R Z2220 u108 108),Z3926,Z927⟩,⟨Z1310,Z2618,Z4092,Z1310⟩⟩,⟨⟨(R u65 Z441 65),Z1606,Z3052,(R u65 Z441 65)⟩,⟨(R Z666 u69 69),(R u37 Z1912 37),Z3589,(R Z666 u69 69)⟩,⟨(R Z988 u81 81),(R u101 Z2322 101),(R Z3981 u20 20),(R Z988 u81 81)⟩,⟨(R Z1389 u92 92),Z2682,Z4128,(R Z1389 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1496,Z2806,(R u1 Z45 1)⟩,⟨Z505,Z1729,(R (R Z3206 u122 122) u128 128),Z505⟩,⟨(R u112 Z807 112),(R u112 Z2052 112),Z3776,(R u112 Z807 112)⟩,⟨(R u85 Z1111 85),(R u127 Z2424 127),(R Z4031 u20 20),(R u85 Z1111 85)⟩⟩,⟨⟨Z139,Z1541,(R u121 Z2940 121),Z139⟩,⟨Z543,Z1798,Z3325,Z543⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z2164 u108 108) u110 110) u122 122),Z3868,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1219,Z2564,Z4066,Z1219⟩⟩,⟨⟨Z262,Z1582,(R u57 Z3014 57),Z262⟩,⟨Z592,(R Z1868 u108 108),Z3521,Z592⟩,⟨Z936,(R u44 Z2227 44),(R Z3936 u120 120),Z936⟩,⟨Z1331,Z2644,Z4098,Z1331⟩⟩,⟨⟨Z459,(R (R Z1654 u92 92) u128 128),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128),Z459⟩,⟨Z694,(R u101 Z1937 101),Z3661,Z694⟩,⟨(R Z1037 u92 92),Z2347,Z3990,(R Z1037 u92 92)⟩,⟨Z1393,Z2689,Z4145,Z1393⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1519,(R u127 Z2850 127),(R u65 Z65 65)⟩,⟨Z511,Z1752,(R (R u127 Z3258 127) u128 128),Z511⟩,⟨(R u112 Z813 112),(R u57 Z2067 57),Z3784,(R u112 Z813 112)⟩,⟨(R u85 Z1156 85),(R (R u112 (R (R Z2482 u108 108) u110 110) 112) u128 128),Z4037,(R u85 Z1156 85)⟩⟩,⟨⟨Z159,Z1545,(R u121 Z2944 121),Z159⟩,⟨Z548,Z1811,Z3338,Z548⟩,⟨Z903,(R (R (R Z2169 u108 108) u110 110) u122 122),Z3881,Z903⟩,⟨(R u57 Z1239 57),(R Z2588 u122 122),(R Z4075 u120 120),(R u57 Z1239 57)⟩⟩,⟨⟨Z332,(R u127 Z1586 127),(R u121 Z3028 121),Z332⟩,⟨(R (R Z616 u92 92) u108 108),(R u101 Z1889 101),Z3563,(R (R Z616 u92 92) u108 108)⟩,⟨Z968,(R u44 Z2237 44),Z3941,Z968⟩,⟨(R (R Z1340 u92 92) u122 122),Z2648,Z4104,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z488,(R (R Z1658 u92 92) u128 128),(R u57 Z3111 57),Z488⟩,⟨Z709,(R u101 Z1986 101),Z3674,Z709⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2395,Z4001,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1401,(R u101 (R u85 Z2742 85) 101),Z4157,Z1401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1470,Z2767,(R u65 Z19 65)⟩,⟨Z498,(R u37 (R u1 Z1678 1) 37),(R u127 (R u121 Z3143 121) 127),Z498⟩,⟨Z774,(R u101 Z2000 101),Z3718,Z774⟩,⟨Z1076,(R u112 Z2413 112),Z4013,Z1076⟩⟩,⟨⟨Z88,Z1532,Z2882,Z88⟩,⟨Z522,Z1761,(R u64 Z3275 64),Z522⟩,⟨(R u112 Z821 112),(R u121 Z2100 121),Z3827,(R u112 Z821 112)⟩,⟨(R u85 Z1170 85),(R (R u112 (R (R Z2487 u108 108) u110 110) 112) u128 128),Z4047,(R u85 Z1170 85)⟩⟩,⟨⟨Z181,Z1551,(R u57 Z2954 57),Z181⟩,⟨Z559,Z1845,Z3452,Z559⟩,⟨Z923,(R Z2217 u108 108),(R Z3922 u20 20),Z923⟩,⟨(R u121 Z1274 121),Z2594,Z4083,(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z434 65),(R u127 Z1597 127),(R u121 Z3039 121),(R u65 Z434 65)⟩,⟨Z657,(R u101 Z1898 101),Z3572,Z657⟩,⟨Z980,Z2299,Z3967,Z980⟩,⟨Z1379,Z2664,(R Z4120 u120 120),Z1379⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1487 85),Z2799,(R u65 Z27 65)⟩,⟨Z502,(R u101 (R u65 Z1704 65) 101),(R u64 Z3161 64),Z502⟩,⟨Z782,(R u112 Z2042 112),Z3756,Z782⟩,⟨(R u85 Z1107 85),(R u112 Z2417 112),(R Z4023 u20 20),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1538,(R u121 Z2937 121),(R u65 Z128 65)⟩,⟨Z539,Z1785,(R u64 (R (R Z3287 u48 48) u63 63) 64),Z539⟩,⟨(R u21 (R u1 Z836 1) 21),Z2117,Z3833,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1213,Z2541,Z4055,Z1213⟩⟩,⟨⟨Z187,Z1565,(R u57 Z3002 57),Z187⟩,⟨Z564,Z1860,Z3467,Z564⟩,⟨Z929,(R Z2221 u108 108),Z3928,Z929⟩,⟨Z1311,Z2626,(R Z4095 u120 120),Z1311⟩⟩,⟨⟨(R u65 Z443 65),Z1634,(R u64 (R u44 Z3069 44) 64),(R u65 Z443 65)⟩,⟨(R Z668 u69 69),Z1931,Z3620,(R Z668 u69 69)⟩,⟨Z1022,(R Z2325 u110 110),Z3983,Z1022⟩,⟨(R Z1390 u92 92),Z2683,(R Z4129 u120 120),(R Z1390 u92 92)⟩⟩⟩,⟨⟨⟨Z61,Z1500,Z2812,Z61⟩,⟨Z506,Z1734,(R (R (R Z3207 u110 110) u122 122) u128 128),Z506⟩,⟨Z809,(R u112 Z2055 112),Z3778,Z809⟩,⟨(R u85 Z1112 85),(R u127 Z2425 127),(R Z4032 u20 20),(R u85 Z1112 85)⟩⟩,⟨⟨Z141,Z1542,(R u121 Z2941 121),Z141⟩,⟨Z545,Z1799,Z3327,Z545⟩,⟨Z883,(R (R (R Z2166 u108 108) u110 110) u122 122),Z3874,Z883⟩,⟨Z1222,Z2565,Z4068,Z1222⟩⟩,⟨⟨(R Z298 u69 69),(R u127 Z1583 127),(R u57 Z3015 57),(R Z298 u69 69)⟩,⟨Z602,(R Z1869 u108 108),Z3524,Z602⟩,⟨Z954,(R u44 Z2231 44),Z3937,Z954⟩,⟨(R (R Z1336 u92 92) u122 122),Z2645,Z4099,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z471,(R (R Z1655 u92 92) u128 128),(R (R (R Z3102 u92 92) u108 108) u122 122),Z471⟩,⟨Z697,(R u101 Z1941 101),Z3665,Z697⟩,⟨(R Z1039 u92 92),Z2348,Z3993,(R Z1039 u92 92)⟩,⟨Z1395,Z2693,Z4151,Z1395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1520,(R u127 Z2852 127),(R u65 Z69 65)⟩,⟨Z512,Z1753,(R (R u127 Z3259 127) u128 128),Z512⟩,⟨Z815,(R u57 Z2076 57),Z3786,Z815⟩,⟨(R u85 Z1157 85),(R u112 (R (R Z2483 u108 108) u110 110) 112),Z4038,(R u85 Z1157 85)⟩⟩,⟨⟨Z172,Z1546,(R (R u121 Z2945 121) u122 122),Z172⟩,⟨Z554,Z1813,Z3339,Z554⟩,⟨(R Z904 u20 20),Z2170,Z3888,(R Z904 u20 20)⟩,⟨(R u57 Z1248 57),(R Z2589 u122 122),Z4076,(R u57 Z1248 57)⟩⟩,⟨⟨(R Z350 u69 69),Z1587,(R u121 Z3029 121),(R Z350 u69 69)⟩,⟨(R (R Z617 u92 92) u108 108),(R u101 Z1890 101),Z3564,(R (R Z617 u92 92) u108 108)⟩,⟨Z969,(R u44 Z2238 44),Z3947,Z969⟩,⟨Z1341,Z2652,(R Z4110 u120 120),Z1341⟩⟩,⟨⟨Z489,Z1659,(R u57 Z3112 57),Z489⟩,⟨Z747,(R u101 Z1987 101),Z3683,Z747⟩,⟨(R u85 Z1060 85),Z2400,Z4003,(R u85 Z1060 85)⟩,⟨Z1404,(R u101 (R u85 Z2745 85) 101),Z4159,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1475 85),Z2771,(R u65 Z21 65)⟩,⟨Z499,(R u101 (R u65 Z1692 65) 101),(R u127 (R u121 Z3144 121) 127),Z499⟩,⟨Z777,Z2011,Z3724,Z777⟩,⟨(R u85 Z1103 85),(R u127 (R u112 Z2414 112) 127),(R Z4018 u20 20),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1533,(R u57 Z2929 57),(R u65 Z116 65)⟩,⟨Z525,Z1763,(R u64 Z3277 64),Z525⟩,⟨(R u112 Z822 112),(R u121 Z2102 121),Z3830,(R u112 Z822 112)⟩,⟨(R u85 Z1171 85),(R u57 Z2490 57),Z4048,(R u85 Z1171 85)⟩⟩,⟨⟨Z182,Z1552,(R u57 Z2955 57),Z182⟩,⟨Z560,Z1850,Z3454,Z560⟩,⟨Z924,(R Z2218 u108 108),Z3923,Z924⟩,⟨(R u121 Z1277 121),Z2615,Z4084,(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z437 65),(R u127 Z1598 127),(R u121 Z3040 121),(R u65 Z437 65)⟩,⟨Z660,(R u101 (R Z1904 u69 69) 101),Z3574,Z660⟩,⟨Z982,(R u101 Z2317 101),Z3971,Z982⟩,⟨Z1384,Z2675,Z4121,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1488 85),(R Z2802 u120 120),(R u65 Z32 65)⟩,⟨Z503,Z1712,Z3183,Z503⟩,⟨Z788,(R u112 Z2046 112),Z3763,Z788⟩,⟨(R u85 Z1109 85),(R u127 (R u112 Z2418 112) 127),(R Z4024 u20 20),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1539,(R u121 Z2938 121),(R u65 Z129 65)⟩,⟨Z541,Z1796,Z3321,Z541⟩,⟨(R u21 (R u1 Z842 1) 21),(R u44 Z2128 44),Z3861,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1214,Z2562,Z4062,Z1214⟩⟩,⟨⟨Z258,Z1570,(R u57 Z3003 57),Z258⟩,⟨Z565,(R Z1865 u108 108),Z3488,Z565⟩,⟨(R Z932 u81 81),(R u44 Z2225 44),Z3929,(R Z932 u81 81)⟩,⟨Z1312,Z2642,(R Z4096 u120 120),Z1312⟩⟩,⟨⟨(R u65 Z449 65),Z1635,(R (R (R Z3099 u108 108) u122 122) u128 128),(R u65 Z449 65)⟩,⟨(R Z669 u69 69),(R u101 Z1932 101),Z3632,(R Z669 u69 69)⟩,⟨Z1028,Z2336,Z3985,Z1028⟩,⟨(R Z1391 u92 92),Z2687,Z4130,(R Z1391 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1510,Z2813,(R u65 Z63 65)⟩,⟨Z508,Z1749,(R (R (R Z3210 u110 110) u122 122) u128 128),Z508⟩,⟨(R u112 Z810 112),(R Z2060 u120 120),Z3780,(R u112 Z810 112)⟩,⟨Z1129,(R u127 Z2427 127),Z4035,Z1129⟩⟩,⟨⟨Z152,Z1543,(R u121 Z2942 121),Z152⟩,⟨Z546,Z1800,Z3328,Z546⟩,⟨Z901,(R (R Z2167 u108 108) u122 122),Z3875,Z901⟩,⟨(R Z1231 u120 120),Z2579,Z4069,(R Z1231 u120 120)⟩⟩,⟨⟨Z308,Z1584,(R u127 (R u121 Z3026 121) 127),Z308⟩,⟨(R (R Z614 u92 92) u108 108),(R Z1870 u108 108),Z3525,(R (R Z614 u92 92) u108 108)⟩,⟨Z956,(R u44 Z2232 44),Z3938,Z956⟩,⟨(R (R Z1337 u92 92) u122 122),Z2646,Z4100,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨Z476,(R Z1656 u128 128),(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128),Z476⟩,⟨Z698,Z1983,Z3668,Z698⟩,⟨(R Z1040 u92 92),Z2349,Z3995,(R Z1040 u92 92)⟩,⟨Z1397,(R Z2694 u120 120),(R Z4155 u120 120),Z1397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1527,(R Z2855 u120 120),(R u65 Z70 65)⟩,⟨Z515,Z1754,(R (R u127 Z3260 127) u128 128),Z515⟩,⟨(R u112 Z816 112),(R u57 Z2080 57),Z3787,(R u112 Z816 112)⟩,⟨(R u85 Z1159 85),(R (R u112 (R (R Z2484 u108 108) u110 110) 112) u128 128),Z4039,(R u85 Z1159 85)⟩⟩,⟨⟨Z175,Z1547,(R u57 Z2950 57),Z175⟩,⟨Z556,Z1814,Z3341,Z556⟩,⟨Z920,(R u44 Z2179 44),Z3915,Z920⟩,⟨(R u121 Z1265 121),(R Z2591 u122 122),Z4077,(R u121 Z1265 121)⟩⟩,⟨⟨Z400,(R u127 Z1588 127),(R u127 (R u121 Z3036 121) 127),Z400⟩,⟨Z619,(R u101 Z1891 101),Z3568,Z619⟩,⟨Z970,(R u44 Z2239 44),Z3951,Z970⟩,⟨Z1363,Z2653,Z4111,Z1363⟩⟩,⟨⟨Z492,(R u37 (R u1 Z1666 1) 37),(R u127 (R u121 Z3132 121) 127),Z492⟩,⟨Z749,(R u101 Z1995 101),Z3686,Z749⟩,⟨(R u85 Z1062 85),(R u112 Z2409 112),Z4006,(R u85 Z1062 85)⟩,⟨Z1407,(R u101 (R u85 Z2746 85) 101),(R Z4162 u120 120),Z1407⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u85 Z1481 85),Z2796,(R u65 Z23 65)⟩,⟨Z500,(R u101 (R u65 Z1698 65) 101),Z3158,Z500⟩,⟨Z779,Z2021,Z3733,Z779⟩,⟨(R u85 Z1104 85),(R u112 Z2415 112),(R Z4019 u20 20),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1536,(R u121 Z2935 121),(R u65 Z117 65)⟩,⟨Z530,Z1765,(R u64 Z3279 64),Z530⟩,⟨(R u112 Z823 112),(R u121 Z2106 121),Z3831,(R u112 Z823 112)⟩,⟨Z1182,(R u121 Z2516 121),Z4051,Z1182⟩⟩,⟨⟨Z183,Z1553,(R u57 Z2956 57),Z183⟩,⟨Z561,Z1851,Z3458,Z561⟩,⟨Z925,(R Z2219 u108 108),Z3925,Z925⟩,⟨Z1288,Z2616,Z4087,Z1288⟩⟩,⟨⟨(R u65 Z440 65),Z1600,(R u121 Z3041 121),(R u65 Z440 65)⟩,⟨(R Z665 u69 69),Z1905,Z3579,(R Z665 u69 69)⟩,⟨(R Z985 u81 81),(R u101 Z2320 101),Z3978,(R Z985 u81 81)⟩,⟨(R Z1388 u92 92),Z2677,Z4122,(R Z1388 u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1490 85),(R Z2803 u120 120),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z504,Z1728,(R (R (R Z3205 u110 110) u122 122) u128 128),Z504⟩,⟨Z806,(R u112 Z2048 112),Z3775,Z806⟩,⟨(R u85 Z1110 85),(R u127 Z2420 127),(R (R Z4030 u20 20) u120 120),(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1540,(R u121 Z2939 121),(R u65 Z130 65)⟩,⟨Z542,Z1797,Z3322,Z542⟩,⟨(R u21 (R u1 Z847 1) 21),Z2142,Z3866,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1216,Z2563,Z4065,Z1216⟩⟩,⟨⟨Z261,Z1580,(R u57 Z3013 57),Z261⟩,⟨Z586,(R Z1866 u108 108),Z3517,Z586⟩,⟨(R Z934 u81 81),(R u44 Z2226 44),Z3930,(R Z934 u81 81)⟩,⟨Z1313,Z2643,Z4097,Z1313⟩⟩,⟨⟨Z455,Z1646,(R (R (R Z3100 u92 92) u122 122) u128 128),Z455⟩,⟨Z692,(R u101 Z1934 101),Z3633,Z692⟩,⟨(R Z1036 u92 92),Z2339,Z3987,(R Z1036 u92 92)⟩,⟨(R Z1392 u92 92),Z2688,Z4131,(R Z1392 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1512,(R u127 Z2849 127),(R u65 Z64 65)⟩,⟨Z510,Z1750,(R u127 Z3252 127),Z510⟩,⟨(R u112 Z812 112),Z2064,Z3783,(R u112 Z812 112)⟩,⟨Z1154,(R u112 Z2470 112),Z4036,Z1154⟩⟩,⟨⟨Z154,Z1544,(R u121 Z2943 121),Z154⟩,⟨Z547,Z1801,Z3330,Z547⟩,⟨Z902,(R (R Z2168 u110 110) u122 122),Z3876,Z902⟩,⟨(R Z1232 u120 120),Z2580,Z4074,(R Z1232 u120 120)⟩⟩,⟨⟨Z309,Z1585,(R u121 Z3027 121),Z309⟩,⟨(R (R Z615 u92 92) u108 108),(R u37 (R Z1888 u5 5) 37),Z3539,(R (R Z615 u92 92) u108 108)⟩,⟨Z967,(R u44 Z2233 44),Z3940,Z967⟩,⟨(R (R Z1338 u92 92) u122 122),Z2647,Z4103,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨Z478,(R (R Z1657 u92 92) u128 128),Z3105,Z478⟩,⟨Z700,(R u101 Z1985 101),Z3670,Z700⟩,⟨(R Z1041 u92 92),Z2382,Z3997,(R Z1041 u92 92)⟩,⟨Z1398,(R u101 (R u85 Z2736 85) 101),Z4156,Z1398⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1529,(R u64 Z2861 64),(R u65 Z71 65)⟩,⟨Z518,Z1755,(R (R u127 Z3261 127) u128 128),Z518⟩,⟨(R u112 Z818 112),(R u121 Z2093 121),Z3791,(R u112 Z818 112)⟩,⟨(R u85 Z1166 85),(R (R u112 (R Z2485 u110 110) 112) u128 128),Z4040,(R u85 Z1166 85)⟩⟩,⟨⟨Z176,Z1549,(R u57 Z2951 57),Z176⟩,⟨Z557,Z1817,Z3408,Z557⟩,⟨Z921,Z2196,Z3919,Z921⟩,⟨(R u121 Z1268 121),(R Z2592 u122 122),Z4079,(R u121 Z1268 121)⟩⟩,⟨⟨Z406,(R u127 Z1589 127),(R u127 (R u121 Z3037 121) 127),Z406⟩,⟨Z621,(R u101 Z1894 101),Z3569,Z621⟩,⟨Z971,(R u44 Z2243 44),Z3958,Z971⟩,⟨Z1364,Z2658,Z4112,Z1364⟩⟩,⟨⟨Z495,(R u37 (R u1 Z1672 1) 37),(R u121 Z3137 121),Z495⟩,⟨Z751,(R u101 Z1996 101),Z3707,Z751⟩,⟨(R u85 Z1066 85),(R u127 (R u112 Z2411 112) 127),(R Z4009 u120 120),(R u85 Z1066 85)⟩,⟨Z1410,Z2753,(R Z4163 u120 120),Z1410⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2720983 ok2720983)
