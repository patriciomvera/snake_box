import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2742549 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123159664394326) (lf 57349) (lf 57349)) (lf 88521357598865) (lf 141300197744817) (lf 13429788191944442740780)) (node (lf 110511187370119) (lf 97318121808009) (lf 8560262142083443753096) (lf 69826438225983)) (node (lf 29138736029701) (lf 91882494649641645491191824) (lf 1777813) (lf 3506473)) (node (lf 7969822190145161576584) (lf 68723839311917) (lf 9371954918371161194702) (lf 3359079))) (node (node (lf 78582687194285503361908741) (lf 8265006124671624773776) (lf 1459221259950268420) (lf 69826438291503)) (node (lf 15944059559941) (lf 4094042157) (lf 1679501) (lf 1157564759124345024)) (node (lf 12147925125) (lf 7084346957107568115856) (lf 123709622509769) (lf 3359031)) (node (lf 1286173) (lf 103915996946589) (lf 128108474179749) (lf 3252619))) (node (node (lf 4764852231) (lf 125906229436549) (lf 12027664488512367419398) (lf 62129856716849)) (node (lf 96216999387271) (lf 7449485359) (lf 14966972559) (lf 3482023)) (node (lf 100615582834835) (lf 1396149973036613654) (lf 1843357) (lf 3227973)) (node (lf 105014166282391) (lf 69823216607263) (lf 62129454243941) (lf 86871082516496))) (node (node (lf 22541666164743) (lf 100616656707719) (lf 57729796874249) (lf 1024101)) (node (lf 7674638247921714299016) (lf 8781505959783715618958) (lf 123709085573321) (lf 3490073)) (node (lf 13745439023113) (lf 4228358203) (lf 69825364418591) (lf 3359063)) (node (lf 35736342749201) (lf 7084410014100092207262) (lf 132506789388489) (lf 1294366)))) (node (node (node (node (lf 1204359) (lf 139653010145376) (lf 1204359) (lf 1204359)) (lf 123705863954577) (lf 141300197728433) (lf 139104396091565)) (node (lf 110510650499205) (lf 8560081976655523119240) (lf 1794255) (lf 1720444884026638398)) (node (lf 10268876947) (lf 106114751783057) (lf 1761367) (lf 3244331)) (node (lf 50029859676187) (lf 68723570745373) (lf 193520556818512) (lf 3539303))) (node (node (lf 13221568645) (lf 29139809902597) (lf 13490495621) (lf 132507192058063)) (node (lf 86321394720901) (lf 12685025453) (lf 7449747535) (lf 3162371)) (node (lf 47830433718291) (lf 101716973625493) (lf 14564270233) (lf 3522871)) (node (lf 33537050976269) (lf 1564735) (lf 127558718357668) (lf 3375485))) (node (node (lf 10134560903) (lf 30239724216359) (lf 127007486189767) (lf 13577312605488510992432)) (node (lf 113811198713999) (lf 4228243471) (lf 53331750412361) (lf 3490055)) (node (lf 118208171548823) (lf 101717107974313) (lf 1135030266031079580) (lf 3424585)) (node (lf 8191210140627843104918) (lf 140200686117051) (lf 62129454243881) (lf 117657945423896))) (node (node (lf 40133315338245) (lf 819750800968704134) (lf 12101532530700077023240) (lf 2089175)) (node (lf 1204243) (lf 35737416622097) (lf 123709085573265) (lf 3440925)) (node (lf 1261021641035644936) (lf 12685107355) (lf 123710025195679) (lf 3539287)) (node (lf 35736342732825) (lf 35738356260913) (lf 1080992019110461640) (lf 126455112319016)))) (node (node (node (node (lf 1409359877) (lf 1966192) (lf 1409359877) (lf 1409359877)) (lf 123705863938201) (lf 9445602264933595545760) (lf 1135037413527748780)) (node (lf 92919001391241) (lf 385069) (lf 7315497029) (lf 141304359002353)) (node (lf 86321931657349) (lf 132503030833321) (lf 188022327394326) (lf 3457327)) (node (lf 120407194837147) (lf 103916399665309) (lf 1585320401457250336) (lf 3342703))) (node (node (lf 11074183301) (lf 10773348923201055662084) (lf 1026932878649892996) (lf 132507191861423)) (node (lf 918828892453732493) (lf 11611185293) (lf 14027448519) (lf 3252619)) (node (lf 47830433718279) (lf 103366241058964) (lf 1827035) (lf 3375425)) (node (lf 12684861595) (lf 35738356211743) (lf 61029942616135) (lf 3539325))) (node (node (lf 13355835527) (lf 56627600613383) (lf 118211393151111) (lf 141303419347121)) (node (lf 927837191354310790) (lf 11879702695) (lf 62127843418185) (lf 3522833)) (node (lf 118208171532435) (lf 101717107875993) (lf 53332690034719) (lf 3162443)) (node (lf 1318945) (lf 106115691307167) (lf 57731139051561) (lf 86871887822876))) (node (node (lf 22541666230281) (lf 1384489) (lf 128107668971721) (lf 1761463)) (node (lf 10134659219) (lf 35737416605713) (lf 114912724066449) (lf 3522847)) (node (lf 101715094462601) (lf 35738222026805) (lf 123710025097375) (lf 3318163)) (node (lf 53330676293661) (lf 11806208975238779502624) (lf 1941613) (lf 105565330604086)))) (node (node (node (lf 2483134469) (lf 123708011454617) (lf 1613893) (lf 62129856897071)) (node (lf 6198790635083801870468) (lf 1532079) (lf 14027432077) (lf 141304224686273)) (node (lf 10268876933) (lf 106114751733905) (lf 999917878962077846) (lf 3391797)) (node (lf 120409073901723) (lf 139101174472885) (lf 9445746397715736690848) (lf 3457393))) (node (node (lf 1105927) (lf 99517145063557) (lf 47833655336967) (lf 1080995317645164718)) (node (lf 43432789811215) (lf 15906218125) (lf 14966972615) (lf 3326211)) (node (lf 47832446984199) (lf 1396149973036613654) (lf 2072795) (lf 3506497)) (node (lf 6936696433977169445004) (lf 34638576148511) (lf 1612345848116068390) (lf 3473791))) (node (node (lf 7305658333200028598407) (lf 10847144912193109417990) (lf 1035945575462789254) (lf 8892402629997261095088)) (node (lf 82209907429036952849055752) (lf 12819226791) (lf 53331750363153) (lf 3375385)) (node (lf 6715326495144419672198) (lf 106115288604825) (lf 69825498701903) (lf 3342667)) (node (lf 53328528793629) (lf 140200551866527) (lf 128108608659625) (lf 105563719991326))) (node (node (lf 84122371432583) (lf 10920940888539839889416) (lf 7969930299079227113608) (lf 17249050813)) (node (lf 15944596496403) (lf 62125695639569) (lf 132505178546321) (lf 3309863)) (node (lf 6789122479188201341064) (lf 35738221977645) (lf 140202699612319) (lf 3473761)) (node (lf 53330676293649) (lf 106115691389105) (lf 68727060930637) (lf 123158724870216))))) (node (node (node (node (node (lf 141838207991812) (lf 1753174) (lf 141838207991812) (lf 141838207991812)) (lf 106113677910169) (lf 141300197744801) (lf 139104396091621)) (node (lf 110512261111943) (lf 101716168319113) (lf 181425459019852) (lf 210015244632158)) (node (lf 29139004465157) (lf 106114751783081) (lf 14564237461) (lf 3522857)) (node (lf 7969822190145161560200) (lf 68723839311901) (lf 8265145767599913156766) (lf 3424615))) (node (node (lf 9463472261) (lf 1351717) (lf 13758963909) (lf 13503521126143398363182)) (node (lf 24740957921293) (lf 7315267629) (lf 15906480269) (lf 1157564759124213952)) (node (lf 6641530511650192507012) (lf 1482805) (lf 119311441666201) (lf 3424567)) (node (lf 18143888236565) (lf 139100905971885) (lf 130307497435301) (lf 3449251))) (node (node (lf 2617434119) (lf 810742502202318980) (lf 12027736546106405347334) (lf 62129722499121)) (node (lf 113809185431687) (lf 4228243495) (lf 16040714383) (lf 3514795)) (node (lf 118207768879251) (lf 1396149973036613654) (lf 2072781) (lf 3227975)) (node (lf 105014166282383) (lf 96114251527134608856825886) (lf 57731273498697) (lf 1179664))) (node (node (lf 40133852209159) (lf 127004935774343) (lf 12101532530700077023300) (lf 1024053)) (node (lf 7674638256168252850316) (lf 1450033) (lf 132505178595529) (lf 3522841)) (node (lf 10330320810210796666888) (lf 4228341787) (lf 105785658228184424664121374) (lf 3424599)) (node (lf 53328528793617) (lf 9371810785588751548590) (lf 132506789388457) (lf 138549069316126)))) (node (node (node (node (lf 9798992004) (lf 1867876) (lf 9798992004) (lf 9798992004)) (lf 123708011454623) (lf 141300197695665) (lf 139104127590573)) (node (lf 92919001325701) (lf 8560118005452542083208) (lf 14631420108) (lf 1720444884026638398)) (node (lf 99516339626131) (lf 132504104607919) (lf 52232641372183) (lf 3260715)) (node (lf 50029725442067) (lf 106115557187765) (lf 1585320401457250336) (lf 3309933))) (node (node (lf 10000375941) (lf 55528894308389) (lf 125907571875973) (lf 132507192058031)) (node (lf 95117487743109) (lf 11879686285) (lf 6375989319) (lf 3187075)) (node (lf 30238650343447) (lf 103366442524836) (lf 123709622395033) (lf 3391803)) (node (lf 10478020867438799962132) (lf 35738356244535) (lf 129757741613220) (lf 3391869))) (node (node (lf 11208302727) (lf 56628003282983) (lf 113812943986823) (lf 13577312605488510795824)) (node (lf 96217938911367) (lf 7449600047) (lf 62127843434569) (lf 3326221)) (node (lf 100615582834823) (lf 101717107974297) (lf 1826911) (lf 3457353)) (node (lf 8191210140627843104910) (lf 106115691372719) (lf 57731273269289) (lf 125354526933016))) (node (node (lf 22541666164741) (lf 1035927981531660455) (lf 12101532530700077006856) (lf 2089143)) (node (lf 1543675923) (lf 62126769446959) (lf 132505178595473) (lf 3490077)) (node (lf 1261025489527685128) (lf 12819325083) (lf 123710025162959) (lf 3359067)) (node (lf 53328528777241) (lf 11806208975238779502624) (lf 1080992019110461608) (lf 131952670539816)))) (node (node (node (node (lf 2483101701) (lf 2064508) (lf 2483101701) (lf 2483101701)) (lf 106113677893777) (lf 9445602264933595480224) (lf 1957999)) (node (lf 110511187435657) (lf 163831125229612) (lf 12249124497688531337228) (lf 141304359002305)) (node (lf 99516339658901) (lf 106114751766673) (lf 1540282755446259734) (lf 3178801)) (node (lf 102814874558611) (lf 139100906021045) (lf 193520556703776) (lf 3375473))) (node (node (lf 13221666949) (lf 10773348927599370608644) (lf 1630279) (lf 140203773452495)) (node (lf 918828892453707908) (lf 15906218149) (lf 14966989007) (lf 3260675)) (node (lf 47832447000599) (lf 846777897163456660) (lf 1794203) (lf 3408193)) (node (lf 12684894365) (lf 69823350956087) (lf 61029808136231) (lf 3359103))) (node (node (lf 11208417415) (lf 56628540203047) (lf 127007486173319) (lf 141303419314385)) (node (lf 1187857) (lf 12819243183) (lf 62128917192781) (lf 3277077)) (node (lf 100615985488007) (lf 106115288703145) (lf 53332690001999) (lf 3195211)) (node (lf 18144022470681) (lf 140200686117039) (lf 62129453998121) (lf 98966515908636))) (node (node (lf 40133852274697) (lf 26940786663433) (lf 119311039013001) (lf 2072701)) (node (lf 10403094675) (lf 62126769446957) (lf 123709085556881) (lf 3178789)) (node (lf 119307280507017) (lf 35738222026781) (lf 140202833862815) (lf 3375457)) (node (lf 35736342700049) (lf 1441187619047604256) (lf 68727060930661) (lf 1490998)))) (node (node (node (lf 2483200005) (lf 123708011454609) (lf 55530505183301) (lf 69826572574799)) (node (lf 7379382255801213173892) (lf 12483674284) (lf 1679557) (lf 141304224555201)) (node (lf 12147957909) (lf 132504104607913) (lf 15101272279) (lf 3424565)) (node (lf 981871590655615122) (lf 106115557073053) (lf 1876069) (lf 3482023))) (node (node (lf 1543577607) (lf 125906229469349) (lf 56629748359175) (lf 1144046262788145326)) (node (lf 9961593105863934074886) (lf 1433647) (lf 16040714439) (lf 3350935)) (node (lf 84023517438318590189256710) (lf 170428463505446) (lf 1794205) (lf 3522881)) (node (lf 86441664369572614550798358) (lf 69823216705591) (lf 13208364209916567142438) (lf 3506559))) (node (node (lf 1122313) (lf 100617059377319) (lf 1035945575865442438) (lf 9445818464107209818288)) (node (lf 97316510998665) (lf 11745419407) (lf 62127843385361) (lf 3408153)) (node (lf 7896026202252887867526) (lf 833265998702641304) (lf 69825498701855) (lf 3490125)) (node (lf 18144022437905) (lf 105015642808479) (lf 132506789404873) (lf 117658348077086))) (node (node (lf 92918464454791) (lf 10920940892388331929608) (lf 8560226109437932765320) (lf 16980484285)) (node (lf 29139004465171) (lf 62126769446929) (lf 132506252353681) (lf 3375401)) (node (lf 7969714099905612644488) (lf 35738221977629) (lf 140202699579599) (lf 3490145)) (node (lf 88521357631641) (lf 106115691389089) (lf 68727060930605) (lf 126457259802696))))) (node (node (node (node (node (lf 1106053) (lf 139652339056726) (lf 1106053) (lf 1106053)) (lf 123705863954585) (lf 106115557171377) (lf 132507057823949)) (node (lf 84122371432581) (lf 6789194545579406164104) (lf 1695949) (lf 210015244632126)) (node (lf 10182836931262867980292) (lf 97318524493969) (lf 1613973) (lf 3162411)) (node (lf 1269787) (lf 33538661785629) (lf 9371954918371161129118) (lf 3457383))) (node (node (lf 10000343173) (lf 29140078370853) (lf 125907840344261) (lf 13503584177088541343790)) (node (lf 42333143965709) (lf 7315365933) (lf 1695823) (lf 1157564758318907584)) (node (lf 1237015) (lf 1387141674136010772) (lf 15101272265) (lf 3473719)) (node (lf 18143888187405) (lf 139100905971869) (lf 129757943210180) (lf 3187075))) (node (node (lf 4765048839) (lf 1026915284316102788) (lf 12027736550504854511622) (lf 62129454063665)) (node (lf 96217938927759) (lf 3154436111) (lf 8781650092566125265038) (lf 3547567)) (node (lf 87421443301511) (lf 855785096552431766) (lf 1679517) (lf 3375433)) (node (lf 7010483411371519295630) (lf 106115691405495) (lf 57731273498665) (lf 85772107743256))) (node (node (lf 40134925950983) (lf 100617059360903) (lf 12101424440460528091144) (lf 827445)) (node (lf 7674638256168252850312) (lf 35737416622121) (lf 114912858284177) (lf 3375389)) (node (lf 10330320810210796666888) (lf 1414164371881811994) (lf 123710025195735) (lf 3473751)) (node (lf 53330676293663) (lf 9371806279240076607646) (lf 128108474212521) (lf 139648580960286)))) (node (node (node (node (lf 1089541) (lf 131956831289446) (lf 1089541) (lf 1089541)) (lf 88521223381137) (lf 7121298999747529801888) (lf 1080994217999302828)) (node (lf 110511187370117) (lf 8560118009301034123400) (lf 5436448837) (lf 141304358887615)) (node (lf 10537312403) (lf 132503030849681) (lf 188022797295686) (lf 3309867)) (node (lf 87421711769747) (lf 106115557187741) (lf 193520556818464) (lf 3211631))) (node (node (lf 11074117765) (lf 55528088969221) (lf 15369609413) (lf 140203907735759)) (node (lf 95118293082253) (lf 15906250925) (lf 5302181903) (lf 3195139)) (node (lf 47830836387863) (lf 103366442524820) (lf 1008925627905540248) (lf 3277119)) (node (lf 10478020867438799912972) (lf 69823350956091) (lf 1062977070777794724) (lf 3416479))) (node (node (lf 13355786375) (lf 30239321546759) (lf 118210990497927) (lf 13577312605488242360368)) (node (lf 113810124955783) (lf 7449468943) (lf 62128917192783) (lf 3211535)) (node (lf 118207768879239) (lf 106115288719529) (lf 53332690034775) (lf 3490121)) (node (lf 8191210140627843072142) (lf 106115691372703) (lf 62129454227529) (lf 1245208))) (node (node (lf 40133852209157) (lf 1035927981128999046) (lf 128106595147973) (lf 1892567)) (node (lf 1812111379) (lf 35737416605737) (lf 123709085556937) (lf 3522845)) (node (lf 1261025489527668744) (lf 104466222637210) (lf 123710025162911) (lf 3440987)) (node (lf 35736342732817) (lf 1441187619047702576) (lf 1049465172316979368) (lf 1376296)))) (node (node (node (node (lf 4630585349) (lf 2080894) (lf 4630585349) (lf 4630585349)) (lf 106113677861009) (lf 9445602264933327044768) (lf 69826572574823)) (node (lf 110512261177481) (lf 1433773) (lf 1712333) (lf 141304358904033)) (node (lf 10537345173) (lf 132504104607917) (lf 1540282755446259734) (lf 3211569)) (node (lf 102815008776339) (lf 106115557138605) (lf 17248821471) (lf 3408241))) (node (node (lf 13221798021) (lf 99517413531813) (lf 47834058006599) (lf 131407143362735)) (node (lf 17043571204103) (lf 12684992653) (lf 16040730831) (lf 3293443)) (node (lf 47832446984211) (lf 1499191) (lf 14967070875) (lf 3440961)) (node (lf 10537312397) (lf 69823350956079) (lf 1612349146718330950) (lf 3383707))) (node (node (lf 13355901063) (lf 56628540137479) (lf 963883583378350214) (lf 9445818464107210014928)) (node (lf 82209907356971112272592904) (lf 11879702671) (lf 53331750395921) (lf 3277079)) (node (lf 118208171532423) (lf 106115288703129) (lf 69825498701911) (lf 3244363)) (node (lf 18144022470673) (lf 140200686117023) (lf 132506789404901) (lf 105563585773596))) (node (node (lf 40134926016521) (lf 10920688686960707141640) (lf 128107668906121) (lf 208915598770236)) (node (lf 84672462880915) (lf 35737416572945) (lf 132505178579089) (lf 3227941)) (node (lf 101715094446217) (lf 68723839311931) (lf 140202699612375) (lf 3408225)) (node (lf 53328528744465) (lf 1441187618913386528) (lf 62129722662989) (lf 138550679928886)))) (node (node (node (lf 4630683653) (lf 7084274890716363292816) (lf 42336097181701) (lf 69826572574767)) (node (lf 7379454313395251101828) (lf 1417261) (lf 15906480325) (lf 141303419248833)) (node (lf 10537312389) (lf 132503030800529) (lf 14564384969) (lf 3506485)) (node (lf 981886983952629915) (lf 139101174472877) (lf 59930162274341) (lf 3506545))) (node (node (lf 2617319431) (lf 125905424130181) (lf 56630687948871) (lf 1144045712428351662)) (node (lf 9961593105864873598982) (lf 3288719399) (lf 13893165199) (lf 3391749)) (node (lf 84023517546408279781031942) (lf 170428463505430) (lf 1843405) (lf 3547567)) (node (lf 86441664369572614550765582) (lf 69823216672815) (lf 1071984270166769830) (lf 3539327))) (node (node (lf 13745036271623) (lf 96218610196615) (lf 1646665) (lf 9445818464106941382832)) (node (lf 6493974569610265067656) (lf 12819226767) (lf 62128917192721) (lf 3424537)) (node (lf 7896026205551422750854) (lf 864792845495894168) (lf 69825364451415) (lf 3359055)) (node (lf 35736342749209) (lf 140200551833759) (lf 132506789404841) (lf 125354929586206))) (node (node (lf 110510650499207) (lf 10920940892388331913224) (lf 8560262138234951729288) (lf 140754468831420)) (node (lf 15944596496389) (lf 91880723694654925561987088) (lf 8855446076609906966728) (lf 3424553)) (node (lf 7969822190145161576596) (lf 68723839311925) (lf 122609976598687) (lf 3514795)) (node (lf 88521357631633) (lf 141300197744825) (lf 62129722466349) (lf 131954818023496))))) (node (node (node (node (node (lf 1204357) (lf 1835104) (lf 1204357) (lf 1204357)) (lf 106113677910161) (lf 106115557105825) (lf 132507057823917)) (node (lf 92918464454789) (lf 8560118009301034123428) (lf 1794253) (lf 210015244501054)) (node (lf 99516071190675) (lf 132503030849705) (lf 14497120404) (lf 3195179)) (node (lf 32437673631771) (lf 68723570810909) (lf 1843297) (lf 3506535))) (node (node (lf 11074084997) (lf 55528357437477) (lf 15369576645) (lf 13503584176538181550126)) (node (lf 9887797121270329483268) (lf 11879686309) (lf 5436465223) (lf 1157563658807279808)) (node (lf 30238247673875) (lf 103916265447589) (lf 15101272217) (lf 3506487)) (node (lf 33537319477269) (lf 9298023808194401632412) (lf 129757943210148) (lf 3219847))) (node (node (lf 79187223900077411688054791) (lf 1368103) (lf 118211393167559) (lf 13577312605488510992464)) (node (lf 113810124972175) (lf 7449468967) (lf 1712209) (lf 3383707)) (node (lf 100615985504407) (lf 106115288719541) (lf 2072733) (lf 3408201)) (node (lf 8191075032088930599054) (lf 106115691405471) (lf 62129454243913) (lf 100065759117336))) (node (node (lf 13745036271621) (lf 127005338427527) (lf 12101532526851584983048) (lf 2089191)) (node (lf 7674638256168252833928) (lf 62125695688745) (lf 132506252353743) (lf 3391773)) (node (lf 1261025489527685140) (lf 12819341499) (lf 140202833862875) (lf 3490135)) (node (lf 18143888220177) (lf 1581121) (lf 132506789159081) (lf 109962437656616)))) (node (node (node (node (lf 872488965) (lf 1884262) (lf 872488965) (lf 872488965)) (lf 106113677893785) (lf 9445602264933595545776) (lf 1135039063399170220)) (node (lf 110512261111941) (lf 8560118009301034107016) (lf 7315529805) (lf 1153061708313116862)) (node (lf 12147925139) (lf 106114751766697) (lf 188022797295638) (lf 3326251)) (node (lf 102815008792731) (lf 139101174472891) (lf 1585320401457250336) (lf 3285391))) (node (node (lf 13221601413) (lf 55528894275589) (lf 15369543813) (lf 140203907735727)) (node (lf 112710479126669) (lf 12684992677) (lf 100949364644900102929432590) (lf 3227907)) (node (lf 30238247673863) (lf 101167217803412) (lf 190221820583962) (lf 3350935)) (node (lf 10537361549) (lf 35738356211759) (lf 1892455) (lf 3506557))) (node (node (lf 10134610055) (lf 56628540153895) (lf 127007083520135) (lf 13577312604388730732592)) (node (lf 113811198828687) (lf 91277957943850287122137102) (lf 53331750395977) (lf 3293455)) (node (lf 100615985488019) (lf 106115288719513) (lf 69825498701915) (lf 3539273)) (node (lf 8191210140077751713934) (lf 140200686117047) (lf 62129454227497) (lf 139648178307096))) (node (node (lf 40134925950981) (lf 1035927981531652230) (lf 128107132035271) (lf 1892535)) (node (lf 1812127763) (lf 62125695672361) (lf 132505178579145) (lf 3490079)) (node (lf 88520954929289) (lf 1548349) (lf 140202833862863) (lf 3211615)) (node (lf 53328528777233) (lf 1441187619047702560) (lf 1080992019110232232) (lf 1474612)))) (node (node (node (lf 1409392645) (lf 123705863905425) (lf 9445602263833815416992) (lf 62129856897103)) (node (lf 110512261243017) (lf 1532077) (lf 15906513101) (lf 141304358904001)) (node (lf 99516071190661) (lf 132503030833297) (lf 14967038151) (lf 3309873)) (node (lf 120407194820755) (lf 106115557138589) (lf 17248821457) (lf 3441009))) (node (node (lf 7231862348606289805445) (lf 125905692598437) (lf 56630687899719) (lf 140203773255855)) (node (lf 25840603766799) (lf 15906349229) (lf 14027448463) (lf 3318163)) (node (lf 47832447049751) (lf 34638307581975) (lf 1843419) (lf 3473729)) (node (lf 12684861581) (lf 69823350956063) (lf 1612349146718330918) (lf 3441023))) (node (node (lf 13356032135) (lf 10846928735012546469894) (lf 1035941177416278150) (lf 9445818464107210014896)) (node (lf 82209907429036952849072136) (lf 16040468655) (lf 62128917192777) (lf 3293463)) (node (lf 118209782210711) (lf 101716973658265) (lf 53332690001951) (lf 3293515)) (node (lf 35736342749213) (lf 105015911309471) (lf 128108608659657) (lf 1277980))) (node (node (lf 40134926082057) (lf 10920940892388331929636) (lf 8560262142083443769540) (lf 141304224653501)) (node (lf 1220629) (lf 62126769446953) (lf 132506252353737) (lf 3309861)) (node (lf 119309428007049) (lf 33539064504349) (lf 122610245099679) (lf 3440993)) (node (lf 53330676293657) (lf 106115691421881) (lf 62129722662957) (lf 1572928)))) (node (node (node (lf 4630814725) (lf 8264866511433774596240) (lf 55530236715013) (lf 69826438291535)) (node (lf 7379454317793297612932) (lf 3288703013) (lf 1941709) (lf 1157564759124345056)) (node (lf 12147990677) (lf 132504104607889) (lf 14564384921) (lf 3522869)) (node (lf 981886983818403986) (lf 139101174472861) (lf 130307766132901) (lf 3539313))) (node (node (lf 4764803079) (lf 125906229502117) (lf 56630687883271) (lf 1974385)) (node (lf 87420906365063) (lf 4228259887) (lf 16040845519) (lf 3449251)) (node (lf 87421443301523) (lf 170427993604118) (lf 2072801) (lf 3178821)) (node (lf 105014166282395) (lf 69823216672799) (lf 1908841) (lf 85771570872336))) (node (node (lf 22541129293831) (lf 127005338443943) (lf 44535120453701) (lf 9445818463007429755056)) (node (lf 7674566190327676371080) (lf 16040452239) (lf 101553901350691461298487312) (lf 3473689)) (node (lf 1253401) (lf 1531963) (lf 69825364418639) (lf 3178833)) (node (lf 53328528793625) (lf 140200551768223) (lf 128108608430249) (lf 126454441230366))) (node (node (lf 92919001325703) (lf 92919941079177) (lf 8560262142083443769480) (lf 2089087)) (node (lf 29139004497941) (lf 91882494582086001678942224) (lf 8265082710607389065360) (lf 3457321)) (node (lf 7969822186296669536392) (lf 35738221912093) (lf 140202699514015) (lf 3539297)) (node (lf 106113677910173) (lf 106115691323553) (lf 13429734148748914294828) (lf 1638472))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dda40bc4370a19 0x163440cc6dd0f46 0x20761df86869037 0xf261e483d30535) (w 0x1b6436387610a25 0x207e2ab83d382d6 0x1d82410c5570a25 0x1e142dc48238f6a)) (q (w 0x144c360c7650d82 0x209621b85cb049e 0x1b64413c7b50e41 0x59c415c33d1053) (w 0x20be2ad881c905b 0xa418c7ad0f55 0xcea419c06100d6 0x1a1241ac3bd0492))) (q (q (w 0x30c07048378c2a 0x1b6241cc48b0166 0x20f6287883b9046 0x1edc343483f82d6) (w 0xcf235fc7630d7e 0x1ed43d94841826e 0xcc4141832c9087 0x15ac22385188507)) (q (w 0x211e2148506908b 0x20c43ca48498242 0x208609688208f2b 0x212e1e383d10535) (w 0x1ffa426c2030301 0x21463e6884f8a52 0x1fda373c7ad0dcd 0x214e40387e10416)))) (q (q (q (w 0x1d4a42ac7ad0e65 0x215e24186cd0f4e 0x1fdc1acc3590fd9 0x216e3da877290b3) (w 0x217e2c8885d8f66 0x1fe629385290ff1 0x16238dc7a30e35 0x1a4c3fb4861889a)) (q (w 0x1692431c813102a 0x216c3b048658c06 0x1dea433c50d10b7 0x21a639c877b8efa) (w 0x21b61f8886b8b22 0x1a1a437c44d0a31 0x1ed439848718766 0x21d6413873090e7))) (q (q (w 0x7ec0e248778676 0x1f4e08d87d290f3 0xcea43dc30f0535 0x1e4a162c2c9058a) (w 0x46c3f742c98f6a 0x1ade35b86d690fb 0x164236bc6c30dd5 0x1dc43ab46eb8ee6)) (q (w 0x21fe14984830e1a 0x2a440c10f0659 0x12b42864883821e 0x221e226800a910b) (w 0x222610183d50829 0x1c3e14986bb0e1d 0x222e2c7885d1039 0xfca3e9c1150fa5))))) (q (q (q (q (w 0x1c62446c59110d2 0xe9419647198f5a 0x1eca447c11f074b 0x22461f9887390e6) (w 0xa4a449c7b50f01 0x15cc2cc470d8e1a 0xb243d94895840a 0x1ece43988368593)) (q (w 0x1d8636387610a1d 0x22662c888978ee6 0xe7c20b489b8aaa 0x21d41f7439f841e) (w 0x1b1c390833e913b 0x220e09088828d8f 0xce244fc09302f5 0x19843e5433990ea))) (q (q (w 0x22861d9833a8f97 0xcea451c73107dd 0x1eaa44ec3b3113a 0x1e8c39a47ab90aa) (w 0x14d42c048558dfa 0x7340e284b9114b 0x22a621385a8914f 0x1c9c36187670a19)) (q (w 0x1b0e1d985550676 0x1edc3b1c7a30ec5 0x1e8c3a448ab8a1a 0x11a4456c7770e93) (w 0x1c8a458c591115f 0x22ce3db87238f46 0x183a45ac6870676 0x22de2d285a90566)))) (q (q (q (w 0x183c15682b3051d 0x22ee1d1829a9173 0x1e5c37ec7a30df9 0x22ee1c988ba8f2f) (w 0x143245ec77b0b21 0xecc1f948bf8aaa 0x230e42e86869183 0x7340e3836b07c5)) (q (w 0x1ae635d86b887c7 0x1c9c35dc77d0ecd 0x231643483ee8ecf 0x219c2c648c78b1a) (w 0x232626b859290cf 0x232e32e82ad0ca9 0x1842466c85b0b19 0xcfa465c6551196))) (q (q (w 0x4b440f48cf8ece 0x23463be874c903f 0x9ec23488d38e02 0xbdc2e984d711ab) (w 0x1b8e36286e291af 0x13742c848d982da 0x2376263859291b7 0x237e35886af0005)) (q (w 0x1842470c81b02d9 0x238e32b865d092e 0x1e42472c07102d5 0x1b1438148e78e1e) (w 0x1ca636287288e07 0x23a626b85d308d1 0x1b1438f48eb80ee 0x23b645685928e3f)))))) (q (q (q (q (q (w 0x119a384c7090525 0x1d5424148ef80ee 0x23c61c5829a8eab 0x23ce1d083910535) (w 0x1de43ccc79b0f31 0x164c47bc64f11eb 0x193c362879e91f3 0xabc19646c58e76)) (q (w 0x1d2e3cd874a91f7 0x23a40b688fd8dbe 0x20642c948ff80ee 0x169a481c16d1203) (w 0x4ac1a049058c16 0x2426414816a920f 0x1aa635586a90005 0x1bfa355c3bf120d))) (q (q (w 0x242e36f86ff8f36 0x1442486c1eb0b19 0x4bc0b5490f919e 0x1abc41980031223) (w 0x81c20646af8d62 0x207e0ef881e8d63 0x1cd436ec7a30db9 0xd02489c1671067)) (q (w 0xeb447349158762 0x1a0c34382cb0c46 0x2466036816c922f 0x163248dc6410b21) (w 0x10bc2d4491d8ee6 0x2486419816a923f 0x1dc0b5492387ea 0x249e05680e2924b)))) (q (q (q (w 0x216e289885b0b21 0x38a47ec8fd02d5 0x156c3434929862e 0x24b60c680f49257) (w 0x23643bf492f821a 0x24c604280de91b3 0x1c84499c7b50df5 0x24d604880e48e43)) (q (w 0x24c249bc0f3038d 0x25c0c149398152 0x24f617a83f49277 0xe9a478c39511e1) (w 0xc7449a42af855e 0xce619c83f2926b 0xfd249fc79704f5 0x7a41fa49139226))) (q (q (w 0xedc34349418706 0x125c32b49438ac2 0x242c0b649458cba 0x1dc2e9827b128f) (w 0x252e03b827a9293 0xc24478494d8ba6 0x19f24a7c4150822 0x136c2344951855a)) (q (w 0x255606280e492a7 0x21fa4abc6150d05 0x1eda4acc1870312 0x1df43c3495b8f46) (w 0xe341cd829a92bb 0x1d364ae874c8737 0x257614b82450655 0x257e30f862110fd))))) (q (q (q (q (w 0xcba4b0c7930c99 0x258e08b8183004e 0x1a2a40ec5611039 0x1a2e3c187a30f6e) (w 0xcba4b2c30b0829 0x1a2c2db49678236 0x256e4ad87828d17 0x104420b83151095)) (q (w 0x1e163cd878492d3 0x16624b5c4e70b31 0x15ac2cc496d8ada 0x24cc3c0496f89ce) (w 0x2de05b89588f03 0xaba499c0290a0d 0xabe197832d06ce 0xa6a4b8c11b0659))) (q (q (w 0x105c1e283cb062a 0xf1414d49738822 0x25d60c7836c878b 0x19f24bbc52702f9) (w 0x46c28349798c06 0x25f625180b292f7 0x256235cc6b90005 0x7540d581ad0146)) (q (w 0x256603a846a8147 0x23c24bfc30b11e1 0x260620b84150796 0x3924c1c4370b75) (w 0x9041974985817e 0x21ce4398688930f 0xcba4c4c61507e2 0x140ae48fb91f6)))) (q (q (q (w 0xedc4c4415d800e 0x1cf439d49898ac2 0x262e21b85b88e77 0x9124c6c0c70989) (w 0x263e1978507084e 0x264627b85db08fd 0x264e105884b0829 0xa6a3c1c7a30f05)) (q (w 0x1bc23d1c39d071e 0x113c4c846f18e7a 0x26044bf89729323 0xe5418a84169303) (w 0x265e1cc832c932b 0x25ea422c5211089 0x83449c49998a3e 0x262e2e1898a9273))) (q (q (w 0x254248ac1371229 0x157c44249518746 0x1ad635a8002910b 0xa356c6ad0005) (w 0x1af401040038d66 0x11e36480468043 0xa4a359c7050525 0x1c2c14946bd8e0e)) (q (w 0xb3e38882ce8527 0x120a1b2c72b06c9 0x1d4c24146c98ea2 0x1c1e3ab84828e0b) (w 0x124a241c7590905 0x1d7425744938eb6 0x1c2e3b5852e895f 0x12ba297c76d0a5d))))))) (q (q (q (q (q (q (w 0x1ed438544af8f6a 0x863d680208e17 0xb3a1b2c7ad06c9 0x1df437042cf8f36) (w 0x1bbe3be86ee8dc3 0x124a023c77d008d 0x1cf437644938efa 0x1b4639e86d08ddb)) (q (w 0x1b22359c7a50d65 0x1e9c35646c98f4a 0x1af63d386bc8d5b 0x1bd2382c7a70e09) (w 0x1e843a046f58f42 0x1cae3d087428e23 0xa4a001c78f0005 0x1dc436742938f1e))) (q (q (w 0x1ad63b886b48d9f 0x1b2a383c7710e0d 0x1441c46cb8e5e 0x23ec01382448e5f) (w 0x5040054027865e 0xec4420414b8296 0x1ef4394833c8e7b 0x4dc1df881d0e83)) (q (w 0x1d4611d832e8e87 0x1d4e27b85e708fd 0x6f23abc239065d 0x6f405c81bb016e) (w 0x2e63cb864e816f 0xbe403884dd04fa 0xc2418983c48eb3 0x10523adc4170822)))) (q (q (q (w 0x215413b475d8796 0x1db630986848ed7 0x141a3b8c1f71191 0xb7406e477d8a3a) (w 0xc4195478f85a6 0x11aa3cdc95d0f2f 0x23b423547a189ae 0x127c159860c8f4b)) (q (w 0xcb23d3c67d0656 0xc2414d479b8f36 0x49c46f47ad8626 0x207612785b68f6b) (w 0x153c34348398c2a 0x133426984829083 0x25762fa864691db 0x1904476854f0d05))) (q (q (w 0x190632086849337 0x16324cec0fd02d9 0xcdc13d45518aa2 0xbdc1fa499f82d6) (w 0x268e371879e9343 0x6344d2c15101e9 0x1f4005410b8216 0x1eb43e149a78112)) (q (w 0x1c0c371899e9353 0x1b5600186d4933f 0x1e2c300413d827a 0x4bc35c46018e0e) (w 0x1ac03086b89357 0x26be42e858c935b 0x1ae44d8c1270679 0x9f413d822d049a))))) (q (q (q (q (w 0x1fca4d9c9b1135a 0x173c40549b58ce2 0x26de2a7858c8b9f 0x18324dcc3470655) (w 0x122a4ddc67d093e 0xc36945758aea 0x49c07c81668007 0x26f612785b88da7)) (q (w 0x26fe1df855b0d11 0x1f5a4e0c44b08f1 0x27160f589c38a8e 0x18544e3c66d101d) (w 0x1c3c2fb86491393 0x26ca4e5c3bd0776 0x271a4e6c7290e06 0x27343c488399072))) (q (q (w 0x23b44e589b711da 0x224c41c49cb936e 0x26b24e7c7731073 0x2734371899f0da6) (w 0x26dc4e588ed0f3e 0x2724326479f939e 0x20e43c949ad8b9e 0x202c2e7879f135a)) (q (w 0x1e7e40a89c3138a 0x19f424f85390915 0x26d4334879e9073 0x15f42bb848a8f3f) (w 0x1e7e3cf88028aef 0x16d24d6c0f90d69 0x93419f49cb8c2a 0x2a404480e693a3)))) (q (q (q (w 0x261603e898493a7 0x3724eac3d50825 0x4bc3da49d7815a 0x19041dd870e8f6b) (w 0x7fc3e046419336 0x4ac19e499b8426 0x276e0aa886e93b3 0x1b4c0b580fd1355)) (q (w 0xcec13986d382da 0x1c3c39486e30776 0xb9c32088ed0f7a 0x156c3f0427385de) (w 0x26dc13985928c83 0x1a1a139c803139e 0x173c13949ab9086 0x1f5c33887f3138a))) (q (q (w 0x9ce3cf88030a8e 0x9cc3cfc6691029 0xa4c39642739006 0x104a149c3610786) (w 0x15f428c43c38752 0x274c4c2800a8e5b 0x273e29d848a930b 0x204c4e9c6611015)) (q (w 0x2052139c27313bb 0x55400546418c82 0xb0434249df82a2 0x1a4c33e49e1857e) (w 0x275634b89d493c7 0x1d7a3b6c76d0cb5 0xd1c196475f8d92 0xafc15e834093cb)))))) (q (q (q (q (q (w 0x279e10389d4857b 0x2752001c0030209 0xe644f2410583fe 0x27a61cc867c93ab) (w 0x27ae1a383990655 0x1a1a4f6c6091095 0x1dc23449ef875a 0x27ce1d683ee93e3)) (q (w 0x2a075c0eb0005 0x182412249f5806a 0x2446030891093ef 0x9e24fcc51d1091) (w 0x242c13e49fb8036 0x19f24ffc16d13fb 0x280e1d18a018c12 0x13ac0e381af01c5))) (q (q (w 0x55405f848b0afa 0x31c27580e2835f 0x1c1c3c585fe940b 0x1e2e3c886228bff) (w 0x27ca503c72b0ea9 0xbb438649f386ea 0x1a445014a0985ca 0xd1c1e6840e9417)) (q (w 0x283e456846a941b 0x1cc2508c73b13e5 0x7f44c249ab9356 0x284e42a827a930b) (w 0x26bc4384a1587e6 0x28661c187d6942f 0x212408788fb131d 0x19a40aa8640931f)))) (q (q (q (w 0x263c005844d0a32 0x21242a5867106ba 0x286e39d83ee8c83 0x200a457c8af0b25) (w 0x26ac1f74a1d936a 0x287e12382789357 0xfba4f7c9ef10fd 0x1b4c1b986dd0e6a)) (q (w 0x1d544d886ae8da7 0x107c20d87290dc6 0x17442c987a50efe 0x1b4c4e146af80ee) (w 0x1dc17282ed10fe 0x1bf44d946d38906 0xfcc3988735104e 0x1abc26784830da6))) (q (q (w 0x174440985590a9e 0x1b4e3fb83b31016 0x1dcc4d9c84310e1 0x20543698a169443) (w 0x200c3ff8a1d0cd2 0x5b2369c9d30fee 0x210c34448339066 0x21ce43983f29447)) (q (w 0x9c40af851d0c81 0x20543698a1d142e 0x19063fb88030cd2 0x1b4e4ef85770a31) (w 0x164a512c8270679 0x1e0413d4a278ef6 0x1b7c3a5846a9453 0x28b61ea868e9457))))) (q (q (q (q (w 0x1dfa517c79f1005 0x17442c986af133e 0x47c4f2499f80ee 0x24442224a31872e) (w 0x1b8c449881d0e56 0x1dfc3b986810eaa 0x1e942c986af0836 0x156403b85d1115e)) (q (w 0x1e0413c441b8a9e 0x28bc20d89b4888b 0x106e40588030ffe 0x212a357c5430915) (w 0x81c3c0c4131402 0x106c26c87c31467 0x1a641cc87ff05c6 0x204432089d31026))) (q (q (w 0x28bc2ad87e104e6 0x1ffc4cf880a8837 0x1db24cfc54f0ab2 0x212c4e686090f7a) (w 0xc7c10384130752 0x136426787c30906 0x26d420d899f098e 0x15642a7855b0fc2)) (q (w 0x202c3ff85d11006 0x204c34c8399145e 0x9cc408864113a6 0x1db612782788837) (w 0x19b4198880f0446 0x1b8c381816d01ee 0x1dc2e8858b0efe 0x4ac415816a8b17)))) (q (q (q (w 0x28cc3f0482b877e 0x13643e1831f1056 0x106c33887f30b16 0x274c40983990d32) (w 0x202c3ff8077145e 0x190413988111006 0x162e33088128837 0x1e02415c9090681)) (q (w 0x81c18f88130d32 0x39406288f10cc2 0x1f0c18f84f9040e 0x2044405805b00e2) (w 0x8b422285b88f03 0x49c09786b90882 0x1a0440e422d849e 0x1b6441388930682))) (q (q (w 0x8b2222c24f02d6 0x8b63aa84830e56 0x224c40e86810675 0x164c3bf87730e52) (w 0x81c2094909849e 0x13543e1899f863e 0x212c222822d1212 0x19b433e880f0c12)) (q (w 0x198440983990d32 0x26d42a7855908ba 0x156c3f088031022 0x17144e3422d945e) (w 0x1f843c0822d088b 0x200c4058a2f0ab6 0x8b620d864104e6 0x204440586990b15)))))))) (q (q (q (q (q (q (q (w 0x19f44fb83308f03 0x122c22384790a0a 0x204c1cc85430a72 0x147442487810cc2) (w 0x13e402d880b04e2 0x200c40880710f86 0x190620d82730c82 0x16e409284330a31)) (q (w 0x1dcc371889302d6 0x20a435547818efe 0x1e042c6482982d6 0x1474336880f049e) (w 0x20a609588288f03 0x190422287811005 0x106c401880b136a 0x13bc2454445845a))) (q (q (w 0x3dc470478189c6 0x15dc28e84230a0e 0x203c12788290fc2 0x11144da86410cda) (w 0x28bc401841b045a 0x106e459882e845b 0x15144e744458d56 0x2c05480e28c83)) (q (w 0x14ec0d780c709d6 0xc7c08586410a8a 0x1f5c3fb87e10f86 0x7ac0fb81df03ea) (w 0x200c408822d03a2 0x126c218422d84e6 0x1c08782738a0e 0x15240fe80de9053)))) (q (q (q (w 0x20be24480c709d6 0xcf2484c9af0d0d 0x1ca43c449af8766 0x15642a78706939b) (w 0x15642a78754939f 0x28d6394833a9467 0x1dca51bc85507d5 0x21a42c64a239446)) (q (w 0x93c51485b89473 0x1b840b14a298b8a 0x242c0b54a3b8e4e 0x13f251ec27b1217) (w 0xc2c14d4a3f8962 0x280c1e44315862a 0x290640c85909407 0x283c2c44a4382da))) (q (q (w 0x2916223848a941f 0x163a523ca250e61 0x292e3278a4991ea 0x11da512c3b31449) (w 0xfca526c47f0052 0x293e1d98a250e62 0x141a528c24f0671 0x93c50a4a53821e)) (q (w 0x1e5e3cb832c942b 0xfca52ac3b10671 0x21743414a578f66 0x296e30a8a598b1a) (w 0xcb2465c62d1195 0x21ca52ec11f11e6 0xcaa439c55b076e 0x27de33e879713ee))))) (q (q (q (q (w 0xcf252fc06302d5 0x1102530c12b0762 0x129c2da4441808a 0x1e3431244a78952) (w 0x39401180e28953 0x299617883f494c7 0x7d4533c4d90b21 0x39401180b294d3)) (q (w 0x13542c7402381c6 0x29ae092834489ab 0x29b604681190305 0x2ca537c10902f9) (w 0xaac01584a1036a 0x60a015c0df01ca 0x1d720dac08d022e 0x25cc1c787a3062a))) (q (q (w 0x25ce302865e8ebb 0x1d72538c8970b19 0x2140c1475d8d32 0xbec26e88f894e7) (w 0x29de0a2818094eb 0x1a2253cc0790402 0x23d42c94a7b8c2a 0xf242084a7d8c9a)) (q (w 0x27dc3d34a7f932a 0x5f4024818293ef 0x2a0e47d82449503 0x169a542c0ad01cd) (w 0x5e2543c607047e 0x16da088c111010a 0x10dc2894a8992b6 0x2a3612383449517)))) (q (q (q (w 0x186c21a8885095d 0xb2432344af9046 0x221641185108593 0x1a12547c74508d1) (w 0x15345384a9192b6 0x2a5609985109527 0x59a54bc1eb0b25 0x7dc0b34a9981fe)) (q (w 0x15541d986be9537 0x2a76317868e8d7f 0x2a7e34782df0399 0x4dc2ab81d914e1) (w 0x18b42b7868e9543 0x2a96101817c9547 0x1a3a553c4270a0d 0x19f2554c62d0afe))) (q (q (w 0x169a555c60b073a 0x13a42cc4aad8c06 0x20ee41d8166955f 0x2ac60fb83b11211) (w 0x145244fc201113d 0x126c28345159076 0x2ace52383ee9077 0xfca55ac1e50b19)) (q (w 0x90448f4ab785ea 0x27661df89d89573 0x554228c4510a31 0xec40f283f29577) (w 0x6ec3778726957b 0x29860958a610762 0x22d255fc07302d5 0x21c2560c3b3049e)))))) (q (q (q (q (q (w 0x15544ab4ac38aaa 0x2b1e2f288a8958b 0x236a3bec4270ef9 0x77c2c64ac983ea) (w 0x2b36227847c9597 0x1cf2530c1dd14c1 0x15b44ed487590ea 0xec40ee83ee959f)) (q (w 0x50c08380f495a3 0x11460a6845095a7 0x1a3a56ac2b90c1d 0x183a56bc4b3096a) (w 0x1d2439a4ad9856e 0x2b763cc864a95b7 0x1a2256fc3b30d09 0x25c0134ae190be))) (q (q (w 0x1b0e12786c2804f 0x2be27a80af01cd 0x195a571c4e30cb9 0x11da25ac65f096a) (w 0x111c27185e1084e 0x2b9e13885ec95cb 0xfba574c44908fd 0x12cc23c4aeb83e2)) (q (w 0x53428c808115db 0x2bc62ab858c95df 0x2a9a579c11902fd 0xcc0bf4af58212) (w 0x121c2c240338052 0x8ec083832e95ef 0x9e013817e95f3 0xdb257dc2b10485)))) (q (q (q (w 0xd243a84afd832a 0x2c06044847895ff 0x1a5424284e71195 0x23cc1ec89749197) (w 0xc5c18688f38536 0x18ee16b863a9607 0x21ea582c23b0655 0xef443f487b8606)) (q (w 0xb1c12b4b078776 0x263212bc5b50b72 0x43c07a498d89ca 0x24de07889369613) (w 0x122a1b5c36b033d 0xcf2270c4e109da 0x2c2e41384ed8266 0x71a586c1d31531))) (q (q (w 0x78c2c841c786d6 0x45c47d436b89b2 0x4e44e88230961f 0x1c3438486b50dea) (w 0xb7c26186389623 0x2c4e2aa850e8c73 0x2c5603b8437103d 0x1d5a58bc4d7115d)) (q (w 0x21223abc3490242 0x15543414b198a52 0x2c76038816c9637 0x22824cbc11b132d) (w 0x7bc46d4b1f8e42 0x20dc30a8a8891b7 0x22ce45986849513 0x2c12590c4d90b25))))) (q (q (q (q (w 0x5b2591c3530716 0xf244b24b2583ce 0x259653f899511e2 0x2b8a53fc1df15e1) (w 0x1b1c37d4ae38c5a 0x2ca624b85a4964f 0x2cae25182b90c19 0x2c4a49dc52b1275)) (q (w 0x9e2596c1330d7e 0x13ec2cc4b2f80b6 0xb8c32b4b31842e 0x2cd64ad89569667) (w 0x2b3a251c4a315a9 0x1a4c5554acf8a42 0x2b562948af49557 0x2b924f3c31f13cd))) (q (q (w 0xd5c57c4ae58a3a 0x272e2e089ca95eb 0x21ca4c0c3471301 0x1a5c4b2487383ca) (w 0x280e34b8a0292cb 0x12ba417c485105d 0x7f40d744af8abe 0x20762e2881c835f)) (q (w 0x1f0a257c4cb095d 0x2a04ac7ed012a 0x26b257cc7ed0106 0x93c19f49ad81fa) (w 0x2ce60948510966f 0xb042db4b3b886e 0xd42d084308583 0x2cf621b85b48863)))) (q (q (q (w 0x143a59fc13302d1 0x1dbc2b14b418252 0x10dc28845638e0a 0x2d0e44287728edf) (w 0x7340e781fb033d 0x2d1609a833e833f 0x8ca5a3c2c70c4d 0x1bcc1194b49853e)) (q (w 0x29ce08b8a728467 0x2a0e08d8a8312cd 0x2d2e29382190305 0x20125a6c39913b9) (w 0x1f92402c55b0aae 0x1f6e40287db0aaa 0xd5408d87511699 0x1f961aa811b065a))) (q (q (w 0x201609b85610a1d 0x2d363e081ef0fa1 0x2d340ec81e30f7d 0x217e42f895683c7) (w 0x4ea532c1f314c9 0x2d3619e833b0086 0x20a608787511051 0x2d3e02980570a31)) (q (w 0x2d46024804d0a31 0x2d4e1df81370681 0x1a0a580c4291601 0x14c42c14b558aba) (w 0x1f3428f880296af 0x24ae1db892a96b3 0x1ef25adc5310b09 0xedc4958a1b9436))))))) (q (q (q (q (q (q (w 0xa9c32c492b83ca 0x170434542a78566 0x135c3264b5d8c2a 0x2d8635c848296bf) (w 0xfbc1fa83ab1411 0x2d960f8858c96c7 0x3725b3c2130825 0x2da604287ad0156)) (q (w 0x2dae15b82ad0825 0xcaa5b6c3550369 0x15343aa4b6f8692 0xd2c4c34b718aa6) (w 0x1bf43db4b73822e 0x2dde127833a96eb 0x21fa483c24f120d 0x2c9c13d4b798bf6))) (q (q (w 0x2c6658c8a8296f7 0x169a5bec43708c5 0x6140e44b7f8446 0x2a42178036830b) (w 0x2e0e21785aa9703 0x5fa5c2c1350a1d 0x293a5c3c1430212 0x144a527c1f70266)) (q (w 0x259a5c4c5550d7e 0xd2c5414b8b8696 0xdc41bc870e9507 0x2e3e4118816971b) (w 0xe0443f4b918e62 0x18843844b9386ea 0x2e5e2938182972b 0x2e660ee812d07a5)))) (q (q (q (w 0x29aa5cdc07704f9 0x135c42f4a6b8752 0x1d043444b9d8aaa 0x2e7e2aa81330766) (w 0x22d25d0c8230edd 0x2e7c2aa8b890b66 0x1baa45ac1330766 0x1d8c40b46eb89ae)) (q (w 0x2c6e2aa8b1b0f6e 0x135c5c4c5550b11 0x2e9608a817c9747 0x296a5d3ca3907e9) (w 0x17d443f4a5b8aaa 0x224443845f58bee 0x5ac44286d89123 0x2eae41983f49753))) (q (q (w 0x22ae21b88ab12ad 0x28525d6c0790301 0x23644644a158766 0x20dc5ba894c91b3) (w 0x2dd617b83b3049e 0x1a0a5d7c05108ad 0x14325d8c5590c3e 0x9f25d9c4370aba)) (q (w 0x137a5dac22705da 0x53c49744df8ebe 0x24be26785928ebf 0x1b403186ad0e29) (w 0x1dc23546ad85fe 0xfb617b83ec88d7 0x1ae259bc133166d 0x1c225dbc1290262))))) (q (q (q (q (w 0x10cc2864bb98c3a 0x2ef621c88de9777 0xf6099803d067d 0xfba5dfc4d30b25) (w 0xeb43864bc18752 0x210c4ab4bc3876a 0x2f1e09c88de978b 0x193a36ac6d51699)) (q (w 0x135c2c442a5854a 0x2d361078ba48b13 0x9f25d2c1f9156d 0x11413c4bc980e2) (w 0x9e45a4827a808b 0x2f2e040800a9693 0x44e089834b0749 0x9f21d2c01113f5))) (q (q (w 0x16200dc0110036 0xb9c38449fb817e 0x17842d64bcd85de 0x17842d24bcf8c06) (w 0x1125e9c60317a3 0xec13c403f807e 0xfe01f85110086 0xc92022c02d15f5)) (q (w 0x169257dc225070a 0x182c1214bd58baa 0x110e127844297af 0x26025ecc13f0015) (w 0x2a3413c4bdb8d3a 0x2f760a98344951b 0x193a5efc24b04ed 0xebc3864be185ee)))) (q (q (q (w 0x21fc1dc856297c7 0x4940be4563960e 0x2f9e1ef8a9c97cb 0xa6a5f4c32d1176) (w 0x71c0e64beb87be 0xda066c145019a 0xde438641c78152 0x1a445f4437186e2)) (q (w 0x1a3c31c81cc97d3 0x2fb614d866707b2 0x1a3a54fc3df153d 0x2a7c5f64bef87be) (w 0x7ec10087be97db 0x1f4410687c097e3 0x31406e4bf197e2 0x17602e816a97e7))) (q (q (w 0x2dba586c12d1619 0xf5c14d4b6f8476 0x125c23d43d787b6 0x2d1c1d7833a892f) (w 0x18643264b478c4e 0x179443d828e97eb 0xf1243dc23b1646 0x8140be43c58796)) (q (w 0x53c0054b23828e 0x128c01b414f82a6 0x23d432641538b5a 0x2fde0ec87e091eb) (w 0x4fe09f81450015 0x13ce27484f30915 0x2a52590c1f91641 0x4cc0b346c18d82)))))) (q (q (q (q (q (w 0x2fee2b8848a97f3 0x2a5fec6310cb5 0x15e42454bff80fe 0x300607287c28af3) (w 0x2a3a601c04b0015 0x732547c4af086a 0x22ec5824c0585a6 0x2c16145828f05a2)) (q (w 0x2c12603c08b17fd 0x10f442d4b058476 0x16da604c553099a 0x2de230cc61904a6) (w 0x16f44074b798bf2 0x303617583f29817 0x11a2515ca2b02d5 0x2e8436c4c0f8e96))) (q (q (w 0x159c2b7848a9743 0x15e62bf85788acf 0x11f424084b108b5 0x164c43483f488b7) (w 0x304e54885b69823 0xa4a60ac2d104dd 0x155445542938586 0x7d426e85928587)) (q (w 0x3066273848a982f 0x59a419c83307dd 0x10f45b041dd83ba 0x13743264c1b887e) (w 0x307e06380e4983b 0x218c34d8555100d 0x1fca34dc6730fee 0xeac5f14c218cde)))) (q (q (q (w 0x308e1db8a7a97c7 0x1554612c66b1029 0x77609681dc984f 0x143a524ca490c8d) (w 0x14422a48cf919e 0x12fc26183e29853 0x13644ac4c2b8c6a 0x30be55583c8985b)) (q (w 0x2d7a474c07511d1 0x7d44724c318f32 0x2c760fa8b1c91cb 0x1d6c20a838f0f59) (w 0x5a23adc3cd040e 0xe644fb49fd93fa 0x30ce31485bc93ef 0x27b633e89ed081d))) (q (q (w 0xa6a61ac6290cb9 0x23dc5d140cb8196 0x16945eb85a891ef 0x30de09b87e097af) (w 0x173640585cd1021 0x10ae21582410b51 0x28e0d680a50145 0x30d2052c4491865)) (q (w 0xf6414d4c3389c6 0x30e62ed87fe986b 0x19524aac30d12a9 0xf645f54c3b8c62) (w 0x30f621b86c297d7 0x143a61fc5d50b4d 0x1840b547678ece 0x23fe0fb88fe9883))))) (q (q (q (q (w 0x2eae03b81e91755 0x132c257861b12c1 0x25861758370895f 0x1e82621cb0b0db1) (w 0x6e008801b11a6 0x2a435c86b07e9 0x176c05248d380f2 0x2e1e28f8b86814b)) (q (w 0x33243dc35310f5 0x7e453a40cd8012 0x18ce3198c2a94eb 0x2a3a160c2530581) (w 0x75405b44cb8996 0x170e2e18b3c816f 0x332547c21516d1 0x1dc59f40cd8912))) (q (q (w 0x1a2e30a868a967b 0x20362e985cb1019 0x2cfe27186310cb9 0x2da60f9807302d9) (w 0x11fa2b4c56917f5 0x27342dc4bfb8102 0xf7c0cf4c2b8676 0xf7e2e48276833f)) (q (w 0x1b62622c1e902cd 0x239c3134c478d8e 0x312e1a7875c9893 0x31360b5805b08f5) (w 0x2fba627c3930f35 0x5ea5f7c8f30af2 0x1d9c5a94c51810a 0xf8a3b3c561026e)))) (q (q (q (w 0x1e643924b53980a 0xf601e816a980b 0x314e17982eb0e1d 0x202a286c5b10a19) (w 0x315e3f78c558cca 0x1fba48bc843122d 0x20f40b34c598cca 0x22f647688bc907b)) (q (w 0x164262dc1291079 0x20640b348f591ea 0x317e06287a298bb 0x1ae44764c61839a) (w 0xfbc4b083f291db 0x31c0e649619786 0x392632c57118c7 0x319e06381cd0966))) (q (q (w 0x1aba634c55514e1 0xb4c14d4c6b8a72 0x303e60786de85a7 0x1c32636c2f31785) (w 0xfd2637c37306fe 0x14ba636c3ef18da 0xe14386452f8aba 0x208c5894c7186ee)) (q (w 0x31b4148837098e7 0x4cc3b0429192c2 0x2586333881486e3 0xde4192829f07e9) (w 0xdc62aa837086f3 0x31b639487bd0d0d 0x201c09989c502cd 0xdc436c4c758a7e))))))))) (q (q (q (q (q (q (q (q (w 0x258429f880718ea 0x31b42764c759842 0x31b663986d889db 0x122a63acc750f99) (w 0x250c3f04c77885a 0x18c21c83d298f3 0x31f639f842098f7 0x36606c86d10efd)) (q (w 0x31ea620c1311881 0x10cc54a4c7b8262 0x31fe07f89c2952b 0x8ae11582251621) (w 0x2c2a588cc7f18e9 0x2c443f74c758752 0x32062aa891c98ff 0x11aa44cc4d71131))) (q (q (w 0x31cc3b94c838ba6 0x4b42ab850e990b 0x3226520816a990f 0x160e24284870b05) (w 0xa6017802901bd 0x2ee2017c55d0a1d 0x1344327864d0bfa 0x1f322fec755179a)) (q (w 0x10c46b4bcd98fe 0x10e21c80650a26 0x6e2e9801d0035 0x21ae26b82f710d5) (w 0x274246bc0bf01bd 0x1c3c3c549d18272 0x105c16c87a28f17 0x18241e242d9882a)))) (q (q (q (w 0x31aa63fc40f0cbe 0x93c3634c8b8afe 0xcfc1c28292991b 0x6600c82308527) (w 0x4cc0f580ff1079 0x11a45c787448463 0x10dc2e5807509b2 0x323e5c78772907b)) (q (w 0x3232648c2031895 0x19ac3f94c93826e 0x71445281cc992b 0x2392452c0c518ce) (w 0xd4c4f64c978266 0x9124f6c3990636 0x2aa24a8c95112f2 0x1b3c50443d987b2))) (q (q (w 0x61c25680410176 0xbd40dd81bd0a26 0x1c9c1f586ef0d76 0x93c64989150e62) (w 0x1cf2020c3b1026e 0x199c40746cf904e 0x22ec15d80410e7b 0x1f5c0ec855706de)) (q (w 0x1fcc3fb87ed0a8e 0x239a64cc7e10cd6 0xb34020862506fe 0x20740dd81bd030e) (w 0x1c9439387850dde 0xec409b824f122a 0x25e4252880b0e7a 0x155c3f68c991072))))) (q (q (q (q (w 0x151c3eb87e103b2 0x19ac3f9863f0cfe 0x1ffa020c7f70fde 0x265a0c3c7c300e6) (w 0x93c3b3462586aa 0x38403e85ec8ddf 0x31ac27580c318fe 0x103c1e2823f0562)) (q (w 0x48410f800b063e 0x27544f58981021e 0x16bc37787f3068e 0x1fb41cc87e10a8e) (w 0x30e46198c6a8187 0x1f0c03b831f0ffe 0x2c2c36c88e502d6 0x151c3eb81d9077e))) (q (q (w 0x30c4078c21025a 0x161c3f686250f9a 0xa5c1f240c38fc2 0xf6414d42b1852a) (w 0x282c2bc8be718d6 0x1e5c4a843d98a86 0x27b41a389eb141a 0x3b453043e58732)) (q (w 0xa5414b83e081db 0x1bbe636816687c3 0x11a23b3cc0f02d9 0x93c48748e791fa) (w 0xcf2487c43711fb 0x273440e49518752 0x1e8c18a8bfc9303 0x93c4c54997871e)))) (q (q (q (w 0x27ae2bf8be6939b 0x27b64138907101d 0x2afa530c3d51551 0x93c3604c0f83ce) (w 0x93c21b86c09867 0x31fe078812298db 0x32661d88c4303b9 0x20343fe85c90ff5)) (q (w 0x1f9c2e387e88ff7 0x2a523f3c7fb0fd6 0x91c36c85bd1046 0x1fa6099882b02d6) (w 0x31b23f5c5611731 0xc2c3d147fb8b96 0x2aa44f58c348ffb 0x2a5610a8c4a901b))) (q (q (w 0x2e6614a830d0045 0x163453f81d90f89 0x2d8e6378b628f8b 0xebc61ac2e507e5) (w 0x31c0114b6396c6 0x2fee2948bfa98db 0x1dcc578c1e515e1 0xed461a46cf8d9e)) (q (w 0x38c15a8022986b 0x326e186829a856b 0x18325fcc1eb17f1 0x24c240460d96d6) (w 0xd3c20a4b6b8a52 0x14a45534c9d842a 0xfbc1798be2993f 0x1e40bc4be387ea)))))) (q (q (q (q (q (w 0x1bc20f87a09943 0x328e0358bb68f43 0x16d24cec06b1339 0x2e6221ec617087a) (w 0xbb41fa4617818a 0x15545c74b9986fe 0x1a0c1658622994b 0x17c411185aa8597)) (q (w 0x2564327827d0832 0x1cfa311c2f900ea 0x109c5e949598d52 0x10cc2858c4c97a7) (w 0x229618688a48a17 0x1a22015c02b154d 0xebc60643c18782 0x1c1c606cbe318de))) (q (q (w 0x25c2f28480994f 0x2f1a654c4270a52 0xb1c2544bc7826a 0xb1e2e1898b0e0a) (w 0x28b2254cc6f17c5 0x5421045c38d26 0x2dc200ac46908c6 0x2ba24c5c0150e22)) (q (w 0x2efc6534a2d89ca 0x2a660998a9895d3 0x32ae2f2842708f5 0x32aa582c5e51609) (w 0x2f143b94bbb9776 0x11f425886ae995b 0x14a404b8ca90a72 0x31dc2d24caf884e)))) (q (q (q (w 0x23be21b88ee9963 0xd2c08d86790659 0x32ce4d68c6e8237 0x32d6240804d08ed) (w 0x7a462289ad0951 0x5aa01ec03d196f 0xbe45e44cb983a6 0x26b448c86b49793)) (q (w 0x2e0e1208b829233 0x22aa65dc6990fed 0x1ffc40788110d36 0x1a6e65d867310c6) (w 0xbfc389c6b30e25 0x32fe3a28466997b 0x4c4030843f07a5 0x27de1aa89f69983))) (q (q (w 0x10619183d90081 0x19ec5d386311665 0x151c3eb81f118d6 0x313c14d879706de) (w 0x1fcc541834b161e 0x10440a85550d86 0x17b43e689f70fee 0x315c3f68437100e)) (q (w 0x1fcc613886687b3 0x1f5c2e28c3303d6 0x10dc403880b0fda 0x1ad21ecc3d90a8e) (w 0x1cec3948b63168a 0x28a43c4806f00ca 0x19ac3f9824f139a 0xbdc0f88b9d102a))))) (q (q (q (q (w 0x202c21b86250fee 0x151c3eb88110fda 0x22c461387f28b8b 0x1f3403b8c3303d6) (w 0x20443eb84d70b8a 0x151c21b88070fda 0xf6662b83d90fce 0x46c3e681f710cd)) (q (w 0x20542aa86c30fe6 0x315c34888070fda 0x46e1ec869b086e 0x9dc231859d17c1) (w 0x224c38188d10f26 0x93c4e687890f0e 0x19ac3f982f7086e 0x1fb440886a509ae))) (q (q (w 0x1a6c1f388071016 0x46e08d87e707b2 0x203a13bc4c913dd 0x46e29f87ff0236) (w 0x1dc0f58133107d 0x27dc1f287cd0fe6 0x199c40a85550186 0x30e2a387d70fda)) (q (w 0x151c3eb81f1142d 0x10440a8c210aaa 0x46c62b80c30fee 0x62c38540418ffe) (w 0x1e845f088df0bea 0x1d243cc87090086 0x18741bf83731046 0x21ac3b987770ef2)))) (q (q (q (w 0x135c0f8859111ea 0x174417b84af0aaa 0x2054408880b1386 0xdc43f940438cce) (w 0x164407b877313aa 0x1f3403b81eb1486 0x1f5c40884d70c4a 0x1fb402187f70a8e)) (q (w 0x25844058c590aaa 0x1ffc403811b0082 0x10e0998c208083 0x7ac2c8877318e6) (w 0x151c3eb86250f9a 0x258433f85550d4a 0x315c403881109ae 0x30e02087ff0236))) (q (q (w 0x22c43b98435122d 0x62e2aa85d10b22 0xfba1ecc9170ee5 0x16321f2cc3518de) (w 0x89c0c584c907b2 0x202c3f681f10aaa 0x26dc1728276844f 0x9f45da892f0b22)) (q (w 0x1ce442186fd0ef6 0x7c42e887310e6a 0x1c1c5e183e484ef 0x132426783d9136e) (w 0x2e640f885550316 0x1fb4405822704ee 0x30820c5c1f10aaa 0x2e12113c8150766))))))) (q (q (q (q (q (q (w 0x15541f286b50d7e 0x19bc3f98a3903e2 0x62c0378065044e 0x20542aa87ed0b5e) (w 0x46c2a387d703e2 0x18fc3488cbb0ffe 0x10640380410186 0x1fca061ca210b21)) (q (w 0x14fc020411b984a 0x28403480208083 0x86117841f0206 0x261a034c3bb0d0d) (w 0x23457940a18242 0x73462f899e811b 0x174c5af418b879a 0x9de0fc8590845f))) (q (q (w 0x26544b4897f1325 0xf9625d865a87b3 0x2aba20fc4b10915 0x171c5be44af8ad6) (w 0x5ac00881668b3b 0x95421f86c08023 0x17161d98ab2887f 0x2bf21cec39d1095)) (q (w 0x136c311438f871e 0x17b6269895c8ba3 0x5e22fac37b1255 0xdf44954625813a) (w 0x1d451b827c8d37 0x136445846bf85ea 0x3fc5d08c448d87 0x10dc26b885a8e17)))) (q (q (q (w 0x1e4e3018c3e8f13 0x16aa3d0c69112f1 0x178445447e78c06 0x245e0f78a66907f) (w 0x115a4aecb790c8d 0x29ac44244578962 0x2f0a4bfc843106e 0x1c4c17e4987939e)) (q (w 0x1c4e1dd868485fb 0x264e26e81f5144d 0x11062db84410b69 0x16d60fb82f713fd) (w 0x16de17d81f307e9 0x1102391c7230679 0x1ef44ab49958e56 0x1d0434349ef8e52))) (q (q (w 0x15c410280cc8e83 0x27de2e988108ae3 0x11dc4ffcb29116d 0x288608c8506942f) (w 0x19d2514c84314f5 0x268251bc7331062 0xe0c0f486750f56 0x20ec21885068f57)) (q (w 0x24f60fc893c8863 0x12a609389190951 0x3222485c90b04f9 0x12dc06e4a3980ee) (w 0xbdc1ef4a6781ce 0x29ae2ab878887bf 0x2a0e0998ba102cd 0x2abe2a984c910b5))))) (q (q (q (q (w 0x18c12a8c4702d5 0x2bf6576851895e7 0x2c3e25d84bf0a31 0x22da3b6c0770ed9) (w 0x11ea594c5470a8a 0x19d2599c44f00fa 0xbfa1c4c3890bf6 0x1ad438a813100ba)) (q (w 0xfbc15f870d0d7a 0x1234210405d87ea 0xe0c0f683f485ff 0x2d7e2148a208e2b) (w 0x2ada5bec39915b1 0x12242a44ab783c2 0x12c428c4b9d890a 0x2076548881c9743))) (q (q (w 0x207251bca370e29 0x29fa40ec6150766 0x1c22548cb0b0ee6 0x26cc3984995932a) (w 0x93c4f7833e9367 0x18f6502863c93df 0x2da626c890116d1 0x22725dac0050245)) (q (w 0x26044834be1849e 0x23ac3a685ba920f 0x137452045bb8b96 0x1a1a3a6c1f511ca) (w 0x193a13cc279066e 0x13b2475c5d305de 0x1e8c4bc44ed8aaa 0x6843e949798616)))) (q (q (q (w 0x260662e85928fa7 0x2906036806311bd 0x222a510c42f1441 0x5c0b64c4f8ab6) (w 0x5200bc06701aa 0x1a644bc40158e22 0x81c06282b481ab 0x52444f47118612)) (q (w 0x156c0ef859092f3 0x2bde2428af698af 0x1a1a5b3c31f16cd 0x156c56542cb8596) (w 0x24ce08c89329597 0x31662ad83bf1211 0x2ad62ad88c31569 0x2ed24d2c1951349))) (q (q (w 0x7d455f40098012 0x2ed6519858c957f 0x2a225d2c3b31749 0x8340594c5d8766) (w 0x272a62fc0e101ca 0x21324adcc2312b6 0xaa41694c238292 0x43c19842a986ce)) (q (w 0xd9e48f800a85a7 0xd9e1b382410015 0xcc2490c9211341 0x26e2644c23f0746) (w 0x26e61e288f1047e 0x1ffa661c6631025 0x2a4fbc7ed13ee 0x331e0848cc58232)))))) (q (q (q (q (q (w 0x232664c2f50e29 0x13bc240408d8a52 0x86c2574ccb8846 0x2c9607f8b24895f) (w 0x121e24284870b01 0x33364ce8c4111bd 0x122a0a2c1451941 0x72a650c5370a7a)) (q (w 0x1a5c5304ccf831e 0x2a3e14b8a8e94c3 0x2802632c20918c9 0xf1c1c74a018d22) (w 0xf1e1e589b8871f 0x23ba08ec11d1701 0x1a644cb43cb8b96 0xf6634e83d891df))) (q (q (w 0x1db24cbc435155d 0x155c3e2476d8b96 0x26e61c18a368f8b 0x2bca51bc1f516d1) (w 0x7540514aaf825e 0x7562e985fc8147 0x188a2fec1f115d1 0x143434146238ba6)) (q (w 0x29961c08a648a1b 0x2252574c4e70989 0x4cc5384af38d2a 0xd8419e4b6983ee) (w 0xecc50d8ade86c3 0x12544b64b8183d2 0x3346520870892db 0xbfe23482ff08cd)))) (q (q (q (w 0x334e3c287b915bd 0x33560f982fb1181 0xd0262ec24f18b9 0xbfa1a0c94d0e42) (w 0x148c4bc42ff92b2 0x4cc2aa89ee8e43 0x16f402882e0929b 0x672028c5d504ce)) (q (w 0x1284071419d8a66 0x1eb40c981b884cf 0x214469419381b6 0x169424f88b68943) (w 0x109424b85a48a67 0x237c5b8858c892f 0x5340a1800a91a7 0x25e61278c2a92b3))) (q (q (w 0x23824f7c2010289 0x328c0b648e180ee 0x13dc5794c2b82ce 0x1c5617d87149947) (w 0x2aca66bc24f1825 0xc5c64d437586ea 0x33662ad89089937 0x2e9255ac3b71569)) (q (w 0x2dc266dc7bd0e76 0xe0c6084cdd999a 0x336c5614c1183e2 0x337e1d98aea99b7) (w 0x338626484351161 0x24a2671c54d10cd 0x10a401b4929815a 0x33962648590806f))))) (q (q (q (q (w 0x144a673c525154d 0xebc3594ce9825a 0x17ee2fd88ea8d67 0x9ba475c2b912f9) (w 0xa8c17e426f8096 0x2eba17ec6470c9a 0x12cc066497d897a 0x39406e849909fa)) (q (w 0x2ca066c0bf00f2 0xc243c780e50932 0x1e6c18a40dd852a 0x126618d839901aa) (w 0x259227ec56f12d5 0x1fba3c7c7ef06aa 0xe643f7479b91e2 0x2ebe1d98cd692d7))) (q (q (w 0x212c478823f0665 0x175454348f187a2 0xd961dd8364950f 0x33ae5f5857f0395) (w 0x23160fb88c50ee1 0x1eb4189884b199d 0x15d62bd8574999f 0x5be0b9816f12c5)) (q (w 0x105a0b9c08114ed 0x28ca1ccc3990932 0x76c0b1457b8f6a 0x106e20d89d883b7) (w 0x188412982c1059d 0xb3a4b1c3bd058a 0xb14310825313c2 0x112c23b42c5877a)))) (q (q (q (w 0x1d5e3ab87ee859f 0x29de0e484c10389 0x11e21a3c3470fdd 0x11e202bc0570096) (w 0x1241a24ced80aa 0x28c43f74cef8096 0x180c06a865e9463 0xb8232fc6990baa)) (q (w 0x2a060c2650182 0x23342894265804a 0xbe405c8bc8919b 0x8b611687ee8173) (w 0x16025e4c3cd17b9 0x18422cac4bf0b2a 0x1dc49042b7856e 0xfd2490c1e90706))) (q (q (w 0x20c439c86750546 0x2f761c086db0dc2 0x5f21bac3ab06e9 0x10e42894bd997b2) (w 0x210c56f4cf18272 0x33d610381cc99e7 0x222a3eec6610fb9 0xcb43f7488b83b2)) (q (w 0x1cb60a4872c865b 0x156c1df81d91211 0x2c2658487ee99ef 0x80453c8a7317b1) (w 0xecc17b889094f3 0x246e461891a9123 0x32021f6c38307d9 0xbdc4a04bd986e2)))))))) (q (q (q (q (q (q (q (w 0x37c15580b29903 0xe0c44e40df81ca 0x1b3405e42ab83d2 0x186e30d8ae0817b) (w 0x1ccc36d8a5f196d 0x47c3f746cd83d2 0x297e39d8bc0823f 0x315a511ca230b19)) (q (w 0x156c1df8bc19186 0x33e640c8c1698af 0x1b2463e4cfb963a 0x31f62fc8b068d93) (w 0x143641188430a19 0x1aca1efc24f07bd 0x10a422d46b38756 0x326e64d8a6299fb))) (q (q (w 0x1fba1cbc3970fdd 0x7ac52c497192e2 0x230c46d4a598aaa 0x2a960a48aa49187) (w 0x4123cbc7970fdd 0x1ff42084105862a 0x54428c47fd882a 0x2bbe2238aee82a3)) (q (w 0x33fe382878d0595 0x3142680c55319c9 0x2e3c4514c518402 0xd561aa87ee9147) (w 0xde60f480ff06f1 0x1fba1d0c3a10fdd 0xcac3f74235846a 0xcbe19787ee8657)))) (q (q (q (w 0x1fba1c5c38b0fdd 0xcc43f74395872a 0xcce19987ee8663 0x1fba091c3230245) (w 0x43c3f74107820e 0x45e08b87ee821f 0x1fba090c1210fdd 0xd4c3f743298652)) (q (w 0xd5e1ab87ee86a7 0x1fba11cc2390fdd 0xd243f742838506 0xd2e1a587ee8693) (w 0x1fba1c8c3910fdd 0x8ec3f743938726 0x8fe11f87ee8477 0xd6a120c2410fdd))) (q (q (w 0xc8c121435b8646 0xc9e19387ee8487 0x1fba1d1c3a30fdd 0x26643f7497b92f6) (w 0x23ee47d87ee9333 0x1fba157c2af0fdd 0x253c3f748bb9176 0x42e08587ee929f)) (q (w 0x1fba3d3c7a70fdd 0x27543f747518ea2 0x282e50587ee93ab 0x1fba506ca0d0fdd) (w 0x263c3f749e593ca 0x212642487ee931f 0x1fba52eca5d0fdd 0x25943f741b5836a))))) (q (q (q (q (w 0x280e50187ee92cb 0x1fba569cad30fdd 0x9c3f7496792ce 0x27e64fc87ee804f) (w 0x1fba57fcaff0fdd 0x2c0c3f74af595ea 0x1f963f287ee9607 0x1fba539ca730fdd)) (q (w 0x220c3f748299052 0x2db65b687ee9107 0x1fba5b9cb730fdd 0x2fa43f741138226) (w 0x21ee43d87ee97d3 0x1fba479c8f30fdd 0x2f6c3f74b6f96de 0x223e44787ee97b7))) (q (q (w 0x1fba5ebc32317ad 0x10ac3f74bef97de 0x2c6658c87ee8857 0x1fba582cb050fdd) (w 0x2ae43f74b839706 0xf661ec87ee9573 0x31fa5e6c3231799 0x2df43f74c7f8646)) (q (w 0x294e52987ee96fb 0x112440c8810fdd 0xf1c3f740458646 0xd9e1b387ee878f) (w 0x22644cc890fdd 0x2843f740098646 0xc8e5c587ee8143 0x1fba1ccc3990fdd)))) (q (q (q (w 0xb4c3f748f191e2 0x5be0b787ee85a7 0x1fba24cc4990fdd 0x2a1c3f749e993d2) (w 0x1fbe53c87ee950f 0x64e184839b0325 0x2c921cdc6150881 0x1dc46c444180e6)) (q (w 0x2c9629f881294f3 0x2c0603e8b010015 0x339c5c5c9d31649 0xe461c8833099cf) (w 0x175c23b844f06cd 0x1341b34d0394a6 0x341652984770902 0x1f5c2d585f10f55))) (q (q (w 0x141c3fb811f0652 0x17943f68345068e 0x149429b84e11a0a 0x2dea683c663084e) (w 0x58a5bdc133049e 0x1b7407b87e1025a 0x205439a8ce707ba 0x1fdc0f98a5707e6)) (q (w 0x1fcc68383a9078e 0x340c407880316f6 0x1fb417c87cd0b7e 0x14dc2708d050bca) (w 0x7ce33184270a4a 0x294c00581210a0d 0x2dee388879a87bb 0x1f82673c8931379)))))) (q (q (q (q (q (w 0x155c09281790402 0x205c3b7805b0f86 0x234435d846911d2 0x171c26b89bd0f0e) (w 0x1cf4161811b086e 0x80c502862488d3 0x2cc1d3848b0616 0xda40c681970536)) (q (w 0x2ce005813f01ea 0x2f540288241085a 0x17c44078613187e 0x210c33a88170d06) (w 0x1dd43b988311046 0xc2c40a85551712 0x80c1ca879b12ca 0x19cc1aa87e511e2))) (q (q (w 0x21445ac86611016 0x1f34294866310fa 0x2b0c40a405186de 0x65e33787f30cce) (w 0x172c45f89bd0235 0x1fb40cb880f086e 0x46c1ab87508237 0x1dcc41188931086)) (q (w 0x1443fb81f10b26 0x2d64330880b0fae 0x198c3e6887d10a2 0x46e0f8886680a3) (w 0x2dcc0a54197886e 0xf1433083451016 0x91c4ea88fb1026 0x172c4de85b90fe6)))) (q (q (q (w 0x65c3fb87e50fda 0x1d943c28437100e 0x131c26e8c00832f 0xe9e1ea88148617) (w 0x22ec33c8307167d 0x1fb42f3847f0506 0x16e646180948507 0xe6c2f68189140d)) (q (w 0x1bc43c187990376 0x18543de87b70f72 0x16fc2ef880f14f6 0xa0c40885b908fe) (w 0x7ac3ff822d0fda 0x129409583bf1016 0x152452284b30cca 0x14743f08af716b6))) (q (q (w 0x161c33f85310a96 0x1ffc3be880b0fae 0x20ec2bb42839006 0x200c3ff851d0506) (w 0x205465688da8507 0x178440786691022 0x2c0411687c30cda 0x113423c847715f2)) (q (w 0x198c08789f90016 0x14742a184951026 0x14142a588030ffe 0x16c51d89d88737) (w 0x1f8425984790256 0x15dc2458a45102a 0x3dc282839b0aea 0x14c440187ff0a3a))))) (q (q (q (q (w 0x20ec2ba439b83d6 0x14741cd8283102a 0xa0e3eb88030ffe 0x15d629884950915) (w 0x203a2dcc21916d9 0x1dcc41186670ede 0x205440884d70b26 0x189640381f118d2)) (q (w 0x203a341c0f918b5 0x206c66646bb8cde 0x2da464a47518d06 0x210c0a78c788edf) (w 0x3c43be89d2902f 0x122c422853f1026 0x262433c53d0a6e 0x2d440128b01198e))) (q (q (w 0x2a9c50b84790bca 0x204c330880b084e 0x11e45a882649187 0x15ac46142658a0a) (w 0x148424584e1148a 0x219c29e85370a7e 0x1fb41df89069187 0x20543f9880b0fc2)) (q (w 0x56402487530f9a 0x230c572866910ce 0x19c42908447108a 0x211c0054159938e) (w 0x2b3c132c44704ca 0x13dc433852102b2 0x9920acc56b1186 0x5643098ae9009e)))) (q (q (q (w 0x15ac42284f710ce 0x56646184470a42 0x15ac0ac845104c9 0x230c27b88670a42) (w 0x8543c741599942 0x85e10b8a7284cb 0xa5c3e189a913ad 0x10943028bd08a43)) (q (w 0x148c0a6817a884b 0x1a643fe47538102 0x21161bd8ab28f1f 0x211e2f2823b0b59) (w 0x219e2f087810901 0x1a643fe839d12d1 0x1ff6111832a873b 0xf62461c82716ed))) (q (q (w 0x45464f43d98416 0x23c624a854891d3 0x23d2483c2e717e9 0x7bc17c86150aaa) (w 0x204440787c30fae 0x259640187ed100e 0x25a612781370671 0x14f427089c10915)) (q (w 0x2c04084270a6e 0x26f62948b5f15aa 0x2b324e0c4e51381 0x14c447849d78bae) (w 0x2bbc28c847918d6 0x204294814d089a 0x32bc4ff8ca891e3 0x22da4ecc4270bca))))))) (q (q (q (q (q (q (w 0x109c23784b118d6 0x31ac661446f892a 0x9ac14c819e93ff 0x278c3fb419f8cd6) (w 0x241c051836f06f6 0x1de42f886ed0f32 0x155c2c78a4b0efe 0x162051c1ef05f2)) (q (w 0x28c3f0813f033e 0x12dc3e18965102a 0x129427284b3173a 0x1f5c3f689ff0912) (w 0x16fc4038811101e 0x25ec263846f08fa 0x2044eb8aa701ee 0x2c4de88f11006))) (q (q (w 0x23a42948b5f15aa 0x164a051c9d9084e 0x27fa0cfc4dd03de 0x20405184790896) (w 0x109c4bd8ad50016 0x1202051c52916be 0x14e4661446f9796 0x12544bd848b0903)) (q (w 0x2d7c2f0846f09c6 0x28c2138ad50a52 0x15243018cb08147 0x13dc271848108df) (w 0x17842138477092a 0x150c29c846e88ef 0x2a9a237cae50bc2 0xa041214481804a)))) (q (q (q (w 0x5642378cc28487 0xa9c12186588503 0x1e0401884bb08b6 0x2a9c3018c6b1622) (w 0x17842138cc30a72 0x200c05187cd08ee 0x2f3c66142438502 0x2a9a121c4270486)) (q (w 0x90e05182430012 0xa0624584e3059d 0xa04553810d0015 0x178412185450a76) (w 0x120443342a7884e 0x109c121853b054e 0x90c08f8aa68487 0x90c529800a854f))) (q (q (w 0x13bc65a42cf884e 0x10ac21382cf0502 0x290a140c5e10486 0x240458e42cf8aaa) (w 0x1f0c3f681eb0f9a 0x8ec3eb87cd100e 0x32d426384f91152 0x14dc0058aa701ee)) (q (w 0x294c153842b0502 0x178405184270486 0x181c11f85ac8487 0xdb40cc85488503) (w 0xa6c3cd88f3084a 0xa04121852517ce 0xa9e34b84270bc2 0x1d5c22dc10f0015))))) (q (q (q (q (w 0x27943fb446f95fe 0x20c433a836f0706 0x20542aa890d0eea 0x11de29d87d70cd6) (w 0x1ad4035850d04f9 0x24245e18b4107d2 0x1dcc41187030aaa 0x7dc3bf86e31882)) (q (w 0x1dd441886750702 0xfa61118803184a 0xfa4240cc270b19 0x152451887f703ee) (w 0x1174428850108ee 0x14744018525100e 0x10942d285f10ce6 0x8ec3f6866f101e))) (q (q (w 0x109c2f08243107e 0x1fdc36787e087d3 0x13b440a83c917d6 0x9b223bc8510752) (w 0x194417084c50896 0x122c5f78667019e 0x11dc2d284250af2 0x1f84479862f0a76)) (q (w 0xa0441f823b0d9e 0x2cb440a84270bc2 0x147440183e90fe6 0x1494403845d10a2) (w 0x2ce435a426d8486 0x2d8c48880110a16 0x1ea439d86e31046 0x16942f886750f62)))) (q (q (q (w 0x9b43eb876f0706 0x4cc0fb8b2d102a 0x20fc11d87ed10a2 0x109c2f083e90fe6) (w 0x1494403851d1006 0x2052136c45d0486 0x155c2aa87e1054e 0x1fcc23b86730a96)) (q (w 0x109c2f0828107d2 0x1494403851d1006 0x3132153c45d0486 0x23343bf84330dc6) (w 0x17840f582e18b1a 0xb82212c8030266 0x9b43fb82a70266 0xfa43f984270bc2))) (q (q (w 0x1494403851d1006 0xb86121845d10a2 0x1226123824f1815 0x72c2ca84b9119e) (w 0x6342a2848b018e 0x2d9c4f3853b130a 0x77c3e187e1063e 0xe5c17081d103ea)) (q (w 0x1fdc15384250fae 0x11dc428813304da 0x1fcc41f823b0fda 0x109c2f0828107d2) (w 0x1494403851d1006 0x23720e5c45d0486 0x2394371877f03ea 0x1fb40e584f90f86)))))) (q (q (q (q (q (w 0x1fcc099883f0476 0x201c28e880307d2 0x90c22e88510a4a 0x90e08f87d68397) (w 0x9b633c8c3b1175 0x109c0e588651025 0x2f4c66141cb8bc2 0x15043eb41cb8396)) (q (w 0x7dc0f488070503 0xa9e05187cd0fee 0xaa170c541100d 0x138429281d10112) (w 0x201c65080c70a6e 0x74c3f081e70f86 0x28c3e682e10fae 0x2c49b8aa68057))) (q (q (w 0x31c01580df00fa 0x1f0c29e8ca10ad2 0x1f5c0e981e70fc2 0x149429b84e105c2) (w 0x74405187cd100e 0x74e0868aa68057 0x11e21f4c07d1381 0x261466784b91602)) (q (w 0x74c32084e5018e 0x1f0c15381d1084e 0x1f5c0ef87e103ea 0x28c3e6802b03d6) (w 0x1fb44a6880e83a7 0x109c23d8cab0bae 0x28c3e681cb1022 0x74c28e88030056)))) (q (q (q (w 0x109451887f2884b 0x6e440a804501b6 0x63c2bc84b90b56 0xc64667860f071a) (w 0x31c4c283130f5a 0x14042a2854709ca 0x7440e584270c82 0x1f840fa87c3054e)) (q (w 0xac0f587d703be 0x1160e980a30f9a 0x333c40a84b90849 0x74429080e519d6) (w 0x1d7c3f9818d054e 0x11432080c709ca 0x7d43e181eb0fae 0x1f3401581df0fc2))) (q (q (w 0x1a7c20940db8146 0x249c0db884b19d6 0x31c06d819301c6 0x634320854709ca) (w 0x1f843eb8045021a 0x7d40ef81eb0f86 0x744153802b0b0e 0xae05187cd0396)) (q (w 0x2ca2022c5471985 0x2a9c23a81cb084e 0x72206dc045023e 0x4362a58555074e) (w 0x16320c9c2e718e1 0x9c404c8207021a 0x16c0b686e30efe 0x73a086c7cd01fe))))) (q (q (q (q (w 0x20542e18c2f0c72 0x137456482cf0a96 0x321c3f0810d012a 0x240918c7f01e6) (w 0x1dfc36c8823004a 0x198c4098b110dc6 0x3fc02d802b02da 0x72c40880db0fae)) (q (w 0x252004c0a30f9a 0x204405187cd182e 0x11d45eb40f38396 0x9c42138007154e) (w 0x269c3e140f381e6 0x1dfc00480f3182e 0x5b433188130dc6 0x1f5c07f805b0056))) (q (q (w 0x1f340e5881101b6 0x16dc04a40098146 0x243fb837b1342 0x3fc0b686e10e72) (w 0x36c3eb805b0056 0x72c40880a30f9a 0xdbc09989228013 0xbec57c82d30fe6)) (q (w 0x20c047823b08de 0x72c40887ed012a 0x16c01580a30f9a 0x4364c9873881e7) (w 0x13740d480d9182d 0xbdc08685b719f6 0x4365df88d281b3 0x3f438081310ef6)))) (q (q (q (w 0x17242da827d1216 0xd74111866f101e 0x9c43e6888105a6 0x48e07487f705ee) (w 0x1dec4ce8c410219 0x268439a87390dba 0x2c074812306de 0x3643e1808900fa)) (q (w 0x16c01587f701e6 0x28c3e680db0fae 0x36600481cb1022 0x2dec18480c504cd) (w 0x9d2079c2070f36 0x1fcc126803f0c8a 0x3cc16989e50446 0x11cc2c98a7f0fc2))) (q (q (w 0x109c0038a530132 0x72c40880db00b6 0xe413880d90012 0x1b7c37f86d91046) (w 0xac05187cd1882 0x22460b87c2800f 0x234c01c80070016 0x72c408802b177e)) (q (w 0x1f5c07e80f901ee 0x1e05187cd01b6 0x203c01fcac51029 0x4cc3f9866f0cd6) (w 0x1dcc371884302d6 0x72c40880070efe 0x28c3e6805b0056 0x19d4321827c800f)))))))))) (q (q (q (q (q (q (w 0xcbc2e482230b26 0x19bc1a38813101e 0xdc44b0408993aa 0x209c3f98b37101e) (w 0x16c003816d0db2 0x26601580a30f9a 0x43c440836f0111 0xd1c0508cef0016)) (q (w 0x1bfc3bf8099078e 0x1b6c36f86e31062 0x16c015800702da 0x72c40880a30f9a) (w 0x16a2003c0d90012 0x1c3f685e50476 0x27fa003c4270012 0x11741cd8519088e))) (q (q (w 0x3c44da88030a3a 0x28c3e6842714a6 0x1df428e80db0fae 0x1fca004c0071006) (w 0x2c3388b510506 0x1df428e80250012 0x1f3422e80071006 0xd12003c0db0146)) (q (w 0x204a004c3c7068e 0x16c408853f03e6 0x201c0ac81cb0146 0x12402587c3000e) (w 0x2a9c012800b00fa 0x9600388070a4a 0x294c044c53f1985 0x201c2928427004a)))) (q (q (q (w 0x4b45384007800e 0x15c1ee40258aae 0x201c292853709c2 0x24335881514b6) (w 0x200c337880f084e 0x72c408802b0ce2 0x138467683dc80af 0x1c21385250a6e)) (q (w 0x26401288068133 0x200c02b814f0fc2 0x28c3e680a10ce2 0x131c59940258056) (w 0x203c3e185d71136 0x15e2aa894d0e9a 0x2665df80f911a5 0x1b643b98bf9133a))) (q (q (w 0x93c06dc6c701b3 0x47c1cb832c81e3 0x203c07887d701e7 0x109c02b88150cce) (w 0xac3e681cb1022 0x1fb405180250fe6 0xe4092800710f6 0xefc2ad868a80af)) (q (w 0x93c334810d902a 0x11f440787e10b7e 0x200c28e866d02aa 0x2044213805500ae) (w 0x1fb401287f30396 0x116a02ac00710f6 0x3c202bc77d13f2 0x14ca078c5c9087e))))) (q (q (q (q (w 0x1f5c078880f0bae 0x56c440839712d6 0x49402a80571006 0x1f340e58811084e) (w 0x28c01287f30056 0x156003887b0fda 0x72c440849f16f9 0x1f5c1b880d882ab)) (q (w 0x22dc333888f102a 0x2c01c844f092e 0x175c21585a502aa 0x1fcc01587cd084e) (w 0x21ec3f680a3004a 0x3660e58811000e 0x203c07980f10fad 0x72c408813301b2))) (q (q (w 0x943f9802b0f9a 0x1c43d87ed0146 0x47c141886e81b3 0x200c3be851d00ae) (w 0x1f3422e805501b2 0x9601287f30146 0x11e4650844b07b9 0x1c213853709c2)) (q (w 0x9440380558a4a 0x1ce43bf85fc804b 0xdbc6138ba681b3 0x134c60d40f1865a) (w 0x209c3bd8b450b26 0x2e9c39887390a9a 0x3ce12782f71342 0xccc1118b2707bd)))) (q (q (q (w 0x28f403580f306de 0xbdc2e48c33049e 0x258440740f38266 0x1fcc0798a4f02ab) (w 0x1fdc17b802b01e2 0x201c0e58811004a 0x3c605187cd00aa 0x17e409486dd19b9)) (q (w 0x1eac5d389130e6a 0x31ac40983831282 0x1f5c00587c31382 0x484087850119f6) (w 0x109c07880f7023e 0x15440380070056 0x1fdc17b80a30f9a 0x3c60e58811004a))) (q (q (w 0x276c0928a550fc1 0x1fcc1cd824f0a32 0x275c33887d7101e 0x147402b811f089a) (w 0xbdc07888030efa 0x28c3e6842708ba 0x15440380070056 0x943fb81cb1022)) (q (w 0x2c1424f88b8804b 0x943f685e5108e 0x9600381cb084e 0x962078c23b158d) (w 0x9d432582cd0df2 0x35c2e489ad192e 0x1b8c38186d10f32 0x1c417c80b919f6)))))) (q (q (q (w 0x164c3e1877f0ef2 0x112c23d84c709ca 0xd1c3f940398072 0x1c43718123192e) (w 0x13942c987c30efe 0x1fb4012802b098e 0x201c05187cd01e2 0x2e60e5881100aa)) (q (w 0x23e4030806b11d9 0x3841a382e30246 0x1d6461987c30fe6 0x12f4671880f0b92) (w 0x2e423d84330892 0x23ac01c836701d2 0x31ac2a388030fae 0xca4193860f0efa))) (q (q (w 0x22a41118241047e 0x1f340e58811084e 0x94003802b0146 0x3c43f68055100e) (w 0x1a9201cc49f0be2 0x30cc3f983470cd6 0x18640885c90866 0xe621380390b49)) (q (w 0x1fca05cc9c10015 0x1dfc394866b166e 0x18426240d78b1a 0x23cc31b80cf0d1e) (w 0x152c2ab87e117d6 0x296c40a880701ae 0x30c811100e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1918587496001439842308),(3,15369576585),(4,8449478081103512387636),(8,1261025489527685125),(10,983023526947173509142120308806),(11,693328631907169929454030012421),(12,10773348923201055662093),(13,34155733401252737667211269),(16,126034243265919892595023877),(17,515044718053547161499015979150),(18,125907571769396),(19,564565947324812459414817767476),(20,7674732831760427630725),(21,15369576481),(23,1540300897656692758),(25,7969880750134456926341),(27,7416329789343385321605),(28,127558718398516),(30,3568541228425153646518891608102043224325169174),(31,14094456448748769517655),(32,1139536063473451095),(33,126999431684119),(34,1286197),(35,129659876868988179732037639),(40,4888598037584714171247529778872344),(42,125909182521396),(43,1031442525657808948),(46,29233155003406809704853298819714185436689856610308),(48,21925022526575106008130536294141881542187260575769),(52,1720444882952609847),(68,1843253),(70,905324690440110213),(74,110510112833552),(76,58488323967008173985188047058620170244),(80,125906430500916),(81,15369576601),(82,1085494517682479270),(87,72845344589573134576918664),(89,23021338305461789843008029266901382189449894477956),(91,5801001902343641559859117187842065),(92,534852666298923239248497803396),(94,14462598659850004193286),(96,71938096854073946101915783),(97,38386973864497125750399008),(101,837764099362381959),(102,39881383628527908515178591336019402887),(106,1139543212245393585),(108,8763060659606883386490951823712285),(109,153823748502418898905312747664098535325702),(110,3914977999496187675971710406951044),(111,515044717463179285298995593348),(117,1918587497101152796676),(118,28412155085388391460806675),(120,125907571646516),(130,77077913200374232550465693),(131,84122639949876),(133,968361341596360756),(134,628907695948763984346151698463),(135,10000425012),(136,55616491367525793297211525),(137,1139511321576022068),(139,84122639835188),(141,3579091736498079801373),(142,8449347462419258081413),(143,10537312308),(144,10000310324),(158,25993897505195122300600324),(159,87421443301508),(162,55616491376532992417734791),(165,100615582834820),(167,100615985488004),(168,8191327264457341788307),(169,5111761501465224958596606862622853),(170,1032294),(172,15101255881),(174,963870386419851397),(183,6789090952890425581620),(185,65289410679057909711839367),(194,8191210140627843072027),(195,109960826658825),(197,42540427911501233245348448159417942161),(201,122105677019986922620395549),(203,466904629531751770974175730771149464174621),(206,102265185861787),(207,1585329197751181329),(215,4888600521324470866560491344502919),(218,65289410679057909309022260),(227,59243416400319521383055493),(229,16175112393),(234,8032745365302539670057424236527657),(237,84625951183758698876117000),(238,10330568530181138620436),(241,711654512695975969),(267,68010047175509187411091508),(275,139653479407679),(277,51509349549918677013035279974718914564),(278,8412152194057900466201),(279,111225344864155832655675433),(280,29319919505384022590332953),(281,14315123789751604518916),(282,95119098552372),(284,92919806599220),(285,125905424130100),(287,125905692565556),(288,125905155432500),(289,9999646748),(299,886453928013460628651850924038),(306,9408924951215208538164),(310,626470506366942352774293594164),(311,1035927981531652233),(313,1026939475719258244),(315,12986944728737795022865),(316,63476640706440619343634452076992585736),(320,1843228),(321,67403370264563021557194777),(328,122113314269304000203890720),(329,51510140578750918046434050647257227286),(338,111225344837124888237309997),(340,12819341489),(341,38388006751547118584045593),(343,76169411045734636842025012),(344,1144019320927789214),(346,515044718533180521813973803150),(347,1135037413527748797),(350,1396146124343336982),(352,13208337187765825708079),(353,4685981958111478079561),(354,128462463042712374295846959),(355,59485508672314747789346716269643661385),(356,14130714927699797540944),(357,115465919361877773749305422),(361,103365100068916),(364,77380587377133459179102368),(368,1286240),(382,61146779990769586458193985707245371408),(383,6652887871751758288414238459346948),(389,53198639660733192204984401),(394,132504104681649),(401,100616321048628),(404,101715899752500),(405,103366442385460),(406,103366442254388),(407,101166076821556),(408,103365100077108),(409,846777896022474804),(412,19647332212727234408218646),(416,2292093043198753985496359578574870),(419,106115288719412),(420,101717107875892),(421,101717107744820),(425,106115288604724),(426,106115288473652),(427,101716168220724),(428,106115288473640),(429,833265997897203765),(432,1396149423549374486),(434,15385156547615750807578),(435,1044961017430327348),(437,12986944728737324982289),(440,15237582615368918556697),(442,4611978784842451255318),(444,96725429056282854917644313),(452,1711436585461194781),(453,106115557187636),(455,1139516821147476115),(456,842263300809064500),(457,139100906020916),(458,106115557072948),(459,106115556941876),(460,77380587593311189632024628),(462,9335137974922450829471),(463,77380587377133459179020441),(464,103915459944500),(465,139100905906228),(466,10920940888539839766533),(480,14093884489946221633567),(481,9445602263833278414911),(482,106115691372716),(483,1031430430359216180),(484,140200686117036),(485,99135717629532080812924953),(489,28412966809682178847457288),(491,105015642783903),(492,8892344059559383654452),(495,89464680079549716725309476),(496,864796144030818462),(497,5152281742740121736583994464714894),(498,77380144848943670346965168),(500,7969925795479465107591),(502,96718677764131257546252317),(525,572010482681241625),(527,119860794851527),(536,1049457473856250004),(542,13208377720715449393231),(543,3837386685925652897799),(544,10330505473189151449105),(545,807160482324201356930176049158),(546,4685909874125201203225),(552,8191327264457945718919),(555,1035942826683719814),(564,5172470057112506323513185961320489),(565,99135754491495030840434713),(576,1585367680658628640),(577,224306412503116),(579,1144037465621446861),(580,8781695123054638997543),(585,15827792847988184350732),(588,9335137974922450968628),(592,84122438606985),(593,138554573168781),(595,1612345848116158543),(596,3568500366792677371036626714255007099146919942),(599,77379554463065167384551569),(602,9445818463007429746864),(613,38387564205347329960124424),(618,12986944728737593425937),(623,33853465129440271045066768),(624,123709689569481),(633,123709689569425),(638,77380661380305078804144288),(650,28412966809682178847457300),(663,1891581668591591450),(680,1585320401255530527),(689,1947346557761733558664032065798188),(691,140202833862860),(692,123710025072799),(696,8301967165713808564359),(698,14966989006),(699,122609976574111),(701,314466089934835922396606816260),(705,1008928926440464542),(708,1585329197751713865),(709,2064485),(718,99136086636478846428848196),(731,11806425149670160539665),(732,68010047252092371845816372),(733,2292184663154700393794776561139737),(737,9408979019154379514015),(738,4685765761687045275670),(742,131956697014345),(743,125351909728297),(744,7464738912278545694705177598435345),(758,111225344864159682825822285),(762,4685909879623765975069),(765,111225787599515054718165033),(767,33853944789827131569438764),(768,37480722248671019093557292),(774,633897844408075202315341512864),(779,596749970605233053198351302801),(780,13208377720715449131055),(781,314470925711982435748956061728),(785,7464738912278545694691983458902033),(786,72543813710076076479455254),(793,591805161882311353947127013526),(797,1144046262788145329),(798,42207877518690417524345286283314208908),(800,1687709),(815,9335137995816192049345),(833,3468379716619109343251),(845,4686035998006323879967),(852,213856219611140),(853,11437553313091718209561),(854,18610672678221916912980718385530798089),(855,16980328654),(856,58337681405931764137058449),(857,1751935993403334700),(858,222652312633348),(859,3318039),(860,224851335888900),(861,1499238),(862,216057927548972),(863,2109551357672841624852033526038545),(864,31435871731111196889497625),(865,257520848090801439051752808456),(866,11843318661460032880688),(867,227052842434582),(868,3689754181594427990020),(869,3350797),(870,8437762191633267924724018636333078),(871,436896996973273119),(872,3547409),(873,7969961825925885845636),(874,6287759921559154397826974975311876),(875,3514653),(878,3449113),(880,3514649),(881,3547417),(883,3416349),(885,15200626076827186176032),(886,3547421),(887,38386973832945537395114004),(888,3547423),(890,3252517),(894,3449129),(895,3481897),(897,3547433),(898,216060075294796),(899,222657145061452),(900,217707194990636),(901,255041944922882352690147565590),(902,222105241501740),(903,224854020571180),(904,515044718680813029445344657553),(905,1720444884026351671),(906,11806479219254303629329),(908,3416373),(909,3449141),(911,3547445),(912,7933005262641651941521),(913,231451358846998),(916,3547447),(917,3252551),(918,7969961827575153287321),(919,4422080338314117699579800034803847),(925,3547457),(926,2089062),(928,572008833883758614),(929,69824827285535),(932,3449161),(933,3481929),(936,982953711112097314594504286233),(937,7933005263191407755399),(938,217709342736460),(941,77380587377133459648798865),(942,9335137974922451017888),(943,100615985537171),(944,227055460081686),(945,3449175),(947,257515709381291294091886362632),(949,11843278096073809510436),(950,89464311009554755215458329),(952,12987016787980630630425),(957,3514721),(958,125908511432852),(960,132505782591689),(961,3449191),(962,3481959),(964,279805582297442755326731616278),(965,33854018585804027250196524),(967,9335137974922853679264),(969,1139543212379906212),(970,3121521),(971,103366442131508),(972,3481969),(973,106115557081140),(975,1761406),(976,1148557009375502524),(977,139101174472878),(978,31435650338658765123092488),(979,77380587588826831726772276),(981,37783101313542316703850521),(982,106115355779217),(985,1445725306958438462),(986,1787959290313760772),(994,12987210473002788118559),(997,125354527137816),(1001,86321931657268),(1005,1144031963700273247),(1006,125354929791006),(1010,106114214731828),(1011,1139543212245418148),(1012,4827787959666002072814074915397640),(1013,38386604821521011883319304),(1015,65288783377165563873861684),(1020,119307280056392),(1021,3800421132487614603289),(1022,103366441467941),(1026,1540300897387995167),(1030,9445881516149313994911),(1035,124828343063657560008220737),(1036,2892057),(1037,154487894032416),(1038,38387564200851425974476841),(1039,3579060201952221798408),(1040,12618009843414641926169),(1041,3383639),(1042,31133308234815862091358230),(1043,3383607),(1044,7969894260934412754996),(1045,18740379517029239962648584),(1046,2287643980713353723924),(1047,623994625845537117522585813128),(1048,3416445),(1049,19647332235236435579535368),(1050,1396185707164590121),(1051,1720444884228038718),(1052,140754468585660),(1053,14497194132),(1054,31133418946813199529615377),(1056,1720444883154198590),(1057,3383679),(1058,19647332212729982784610326),(1060,118760745771060),(1061,106115691282591),(1062,65289115531152180200521864),(1063,14563876936),(1064,14563213336),(1065,88517129011230),(1066,2629929),(1067,148989866000460),(1068,101715093749800),(1069,29319919505397767626555414),(1070,3137889),(1071,38387564200849228897583136),(1072,64987179143083960426365063),(1073,141295700901952),(1076,2892097),(1077,279803768797938281253037219872),(1078,240188780329896536974230421536),(1080,1720444882952658999),(1081,4685968444011913281567),(1082,1445703313504264223),(1083,176475777458214),(1084,57429843203460139597349006),(1086,10268876852),(1087,3320765255823988736044),(1088,103366442246196),(1089,10000318516),(1090,227054990180374),(1091,968384434159108228),(1092,77380661164109754017243289),(1093,38386973864497125079113757),(1094,29319919473864323361013792),(1095,139100570230836),(1096,38387564160299237447639072),(1097,3383655),(1098,77380661308242536426627225),(1099,194070111248406),(1100,34155733495849772466307094),(1101,4685909891720205828118),(1102,4685765761687045324832),(1103,65289410566464070132859025),(1104,1396185707835744294),(1105,255044061059611547751374356512),(1106,345766932328836146454681658844254324269192),(1107,5152286701149998147341654684778638),(1109,4685981958111276752969),(1110,2892105),(1111,31435650338658765257310216),(1112,257520848090832965900962103304),(1113,170982581846078),(1114,38387195238940657437827097),(1115,9298240004618901356740),(1117,139100905914420),(1118,129672347205793216497139744),(1119,1540300898059345990),(1120,11806488200064608370720),(1121,1860043275114045481),(1122,34155733401262084925653017),(1123,3579091724402914983968),(1124,1585329197751541792),(1125,77078319244940828349309135),(1126,3579091736498079531030),(1128,3514697),(1130,257515709381291302889053274120),(1131,62870046294216368882516103),(1132,34155733401243940500439048),(1133,12987016787982039621649),(1135,218254266122244),(1136,29319919442325929816432660),(1137,633901471333153050184327233708),(1139,257515709381291294091886379016),(1143,76473450484232698465886397),(1145,9408623198495705374772),(1146,279807698175895012607363776544),(1147,2576145826757475129042745399255088),(1148,34156139369260888378179616),(1149,101166680801332),(1150,3800421130838347161622),(1151,279803768023161519357078741012),(1153,3579028655863706583048),(1154,1139538264442904740),(1155,111225344837137533896089641),(1156,572010485298741280),(1157,257506036793989633953746829320),(1158,1585320401456832537),(1159,3800421132487614603286),(1162,11437373174605322436639),(1163,12986944728737324965905),(1164,1002816059321899812604786917382),(1165,314470926228504788307146055712),(1166,226505905651744),(1167,127558718095493),(1168,309519164669266573278274854934),(1170,10330505466592283009046),(1172,72845455256526777952116878),(1173,572010483352567839),(1174,716158662482231443),(1175,1585320400316342304),(1176,62870046267194771252543621),(1177,118757524578437),(1178,72845455238512379174199438),(1180,7674552683927042113669),(1181,68009493773195773224362132),(1182,11806353092076122742801),(1183,13614165527149926465544),(1184,11806479192864883712025),(1185,1720444882482896927),(1186,9445818464106941358256),(1187,1337586683192967176),(1188,279796513545776008663348224020),(1189,89464347903039054343880729),(1191,77378373754333814076874804),(1192,170437120548886),(1193,99136086640974748803276808),(1194,72845455265533977341075592),(1195,1720444884228038750),(1196,118207768879236),(1197,314470925933374897526839713823),(1198,61147023387114284788241597892563255342),(1199,38387490413869084560539692),(1200,1892478),(1201,1052357243690982083009507156015),(1203,101166076862516),(1204,2089303610390289922561633939619871),(1205,139101174472756),(1206,77379554463065167250063519),(1207,77380144799408473029337248),(1208,103366442295348),(1209,77380144830940816776732848),(1210,855787295844065437),(1211,8301863583471933505684),(1212,3837386676580274069545),(1213,118760410390580),(1214,126457260597391),(1215,8377090783557078043452415968731206),(1216,3579028655863706599444),(1217,108202919607636519171989542),(1219,38386973868998526354579500),(1220,2576145825245690521095919175467039),(1221,54500457445397658376255120880901365830),(1222,71939277553794800009076881),(1223,7969898764533973016628),(1224,72846304040972138493051015),(1226,59485184133954048180597475060742471724),(1227,3579060206902842753046),(1228,118210654576692),(1229,869283249304879120),(1230,10330361346456203501573),(1231,77380144655278989489987729),(1232,11806425149670160670752),(1233,3023129),(1234,968376734893375635),(1235,110510717673609),(1236,106115355779088),(1237,4685896368825488080928),(1238,1823973793681547270),(1239,1396185707835744278),(1240,1396149973036507155),(1241,1445725305683058743),(1242,1761334),(1243,1585336894333083680),(1244,4612172442924493283345),(1245,9445872508401712857260),(1247,14093884489946423025695),(1249,2072604),(1250,139094730743833),(1251,1761382),(1252,118206023737455),(1253,13208440776058035019846),(1254,108202661339699891323461673),(1255,1824027674583752780),(1256,1396163716931985415),(1257,1867901),(1258,1139516820878950452),(1261,8191327264457543114887),(1262,2064612),(1263,118208171532420),(1264,210015244132399),(1265,1148557009039663292),(1267,9408924951217557463185),(1268,1153060608667033652),(1269,9445881516149314019487),(1270,124830076656737784900608025),(1271,6789117975588439728263),(1272,99135754491495030974652441),(1273,11806488233050628382752),(1274,108312969494662),(1275,131954818482281),(1276,118210989957172),(1277,59847953106111429574983815),(1278,257506036793989630105254789128),(1279,1687605),(1280,1148557009375166637),(1281,9408979020801700782132),(1282,72845418376549429549342860),(1284,1819489987478298665),(1285,1148557009375043636),(1286,77378373745326066140176436),(1287,31435650401713008532815880),(1288,15975452393708987047968),(1289,11843278096073809510408),(1290,2576123542324171682469133957726216),(1292,85770296107069),(1293,1724914395572043808),(1294,704566),(1295,10921224649951181832200),(1296,125908578148485),(1297,4685968444013859553312),(1298,1860056469454905366),(1299,235851754373152),(1300,15237582624166085640254),(1301,257515709381282286892631638024),(1302,70126220906301878401376392),(1303,1032278),(1304,106115154288692),(1305,1783495277937418316),(1306,238048428613670),(1307,3578997148808256847889),(1308,240188780329932554224498057238),(1310,257506036793998641153001570312),(1311,8855446076609772716231),(1312,1787969185918369801),(1314,981902929958609095),(1315,176475777458198),(1316,279807698323500492044639010848),(1318,8560262142083443769477),(1319,38386973832963681350451225),(1320,255035295425001063863829135382),(1323,38387564200831634563792928),(1324,4685968444013389520921),(1325,4685981958111478079520),(1326,101166747983924),(1327,1950163646374445088),(1328,1148550410023739551),(1329,7674638256168252850309),(1330,11806479192864682352657),(1331,7637744768020833730696),(1332,12986944728737324933137),(1333,279805582297411222430007156758),(1334,7969898764533436194949),(1335,7969822190145161576595),(1336,436900846740176918),(1338,4169450606599229415441),(1339,7637807818416556556438),(1340,34155733401248888772567060),(1341,14093884491596093440062),(1342,34156213156237183216386080),(1343,1585320400987086873),(1344,7969822190145161560199),(1345,31133049917338538226163732),(1346,62870636653085369849487496),(1347,1085494519158644788),(1348,4685981958661636341798),(1349,12618036868861838041110),(1350,6004063715513162776193889242218504),(1351,7121222419309793493125),(1352,3579060197555785949209),(1353,436899197472735254),(1354,9335137974922383663249),(1355,1585320400517308441),(1356,84628017354219986402648089),(1357,10330613566177009647636),(1358,9445881516150320775343),(1359,77380661294709194334920854),(1360,436896996301987869),(1361,9445881516150522241214),(1362,65289927228437564365152404),(1363,125908578541716),(1364,9445881516149314142367),(1365,1148557008569901229),(1366,1139543212447015076),(1367,3800358072195683131399),(1368,38386973864488878741905433),(1369,2398355985748178763798),(1370,69825498456095),(1371,11806208975237504294929),(1372,127558717841460),(1373,8191327264457945768071),(1374,11806353092075787255839),(1375,10330613570575056158737),(1376,4685936917165254303785),(1377,14093884482798926438455),(1380,12987016787982039588881),(1381,1585336894332592153),(1384,11806208974138932191257),(1385,968358592548855860),(1387,1153061706366836926),(1388,1135039063399170237),(1389,2695489),(1390,15680241429891399680048),(1391,1720444884026400823),(1392,38387453493361538668937248),(1393,77380661380308926490812592),(1395,1049465172316979241),(1396,72846562295392469364818062),(1397,11806353092076257116189),(1398,67405584369311056089612424),(1400,1585320400987365407),(1401,77077913344504815265505433),(1402,1031417233669251124),(1404,905303798645293096),(1405,11363433064927097757716),(1406,534855084371945943980223676552),(1409,77077913128300693647663156),(1411,38386715538020300621275180),(1412,84672462872628),(1413,1860034479021023257),(1414,10330568523584068886553),(1415,1076479072627450006),(1416,9335092916379678318617),(1417,1540300898059345942),(1418,31133418915280303409061913),(1419,34155991763769906499420168),(1420,8412620622303002304564),(1421,4685968447312595968073),(1423,1337638912679927846),(1424,1585320400047841297),(1425,68010047175525681025196180),(1426,1843324),(1429,131957302001805),(1430,4685909891719199383577),(1431,10921089541962360733732),(1432,77380144799411771630887057),(1434,1616862092798517342),(1436,1540278906014343187),(1437,12618036865012607426579),(1438,84628017435285879810891796),(1441,194069641347094),(1442,1396163716931960851),(1443,906265805156997957200971833399),(1444,6004316231099598000573751083728900),(1445,8301904129062719357064),(1446,7969862735736215904406),(1447,999917878961823879),(1448,999917878961578119),(1449,5152281742740121750094793346826382),(1450,1720444884026613847),(1451,1008928926440472734),(1452,14563328024),(1454,38387564200851427920691238),(1455,118760745934981),(1456,3320765255821304053764),(1457,122113313990048935858929693),(1458,1585320401457127453),(1461,8560226109437798195345),(1463,1031427681043161140),(1464,1783478785128718412),(1465,1031424930250530868),(1466,314470925933248780793347907609),(1468,37783101318059662709833774),(1469,515044718680813020649050218548),(1471,129757943210021),(1472,38387453349227657217417241),(1473,129757741097012),(1474,1540282755446136851),(1475,968375085223272584),(1476,1585336894333050960),(1477,1868001),(1478,1842007985816510510),(1479,1860043277261791305),(1480,1445712111543705673),(1481,37782252628212986168188974),(1482,14610393324560448962604),(1483,8301863583471933489288),(1484,11806208965891655467037),(1485,89464347903039054343864345),(1486,138553499181212),(1487,38387453493357689371549721),(1488,8191327264458080379030),(1489,12987079847173117632585),(1490,96718751479049957876768785),(1491,3579091724402780667936),(1492,3210048738393241862152),(1493,180758892994059742028555821076),(1494,65288783381669163635449991),(1495,38387453524891682856165417),(1496,1720444883556900943),(1497,12618144960200965808201),(1498,14611406643272297840672),(1499,1842020078028251140),(1500,14610393325660497461292),(1501,846820205549123896657387962455),(1502,14647106647829904506884),(1503,1585329197751574560),(1504,38386973864497125548875801),(1505,1819524072808636460),(1506,1860056472676524126),(1507,1787976884513071108),(1508,7121271975399778410631),(1510,1139537709519003701),(1516,4685909891718528106521),(1517,8892344059559316553780),(1518,1265580219130290208),(1519,89464348038147043567673380),(1520,38387195094810625283792928),(1521,122113314206227216806109216),(1522,7969822190145161560087),(1524,631425893485965109304874926132),(1525,140200551743647),(1526,633902377990552182424838856854),(1528,725163654659670032),(1529,53199193144132843315757192),(1531,86867928424477),(1532,84628386433217747979804692),(1533,8560226109437932413063),(1534,77380144848943670346776751),(1535,761192459464155268),(1537,91819019935876),(1538,3023159),(1539,92919001399433),(1540,34155954870289456265691158),(1542,122113314206227216470376477),(1543,10330505459994743455761),(1544,4612122911576070422557),(1545,4685968447862754230310),(1546,1035927981732978822),(1548,1085491219885859020),(1550,111225344864159682556985361),(1551,62871780364728738858016904),(1552,1892406),(1553,65289927228437564365152392),(1554,1499262),(1555,100611824279639),(1556,963883583378350223),(1557,123622995624112820179902484),(1558,99135754568056224505733137),(1560,128452537793668148296753200),(1562,11806488200064071442464),(1563,86867257516055),(1564,132506789404744),(1566,314467903397401870129397424169),(1567,1085497268072390820),(1569,1265559328208117785),(1570,10330469431197724491796),(1571,154485075001366),(1572,38085258954455229361668140),(1573,9335137974922383720601),(1575,4685909887870237409311),(1576,65287861012938631364616325),(1577,1842034374364053553),(1578,1867829),(1579,4685909887870237401113),(1580,572010482681249823),(1582,38387564205356125113475113),(1583,4219246330294658315468693994274948),(1584,5131999333438996736522878270488721),(1585,67103020796430335752716433),(1586,8301967182756440096913),(1587,512564606734553706001419346056),(1588,572010484828733462),(1589,2072782),(1590,4219253766397522424581977686638737),(1591,1819489987679600669),(1592,1819487788119474205),(1593,1860056471602651158),(1594,1860091655303389209),(1595,125908712800453),(1597,3468379739159299039239),(1598,2576175538829759688598220207218732),(1599,5756068781163868618805),(1600,96718677764131256136867865),(1601,99136086532888357612363801),(1602,1589840493960421398),(1604,1139536611417161780),(1605,140204712911007),(1606,1860043274644168726),(1607,1589827299619561545),(1608,9335137974922383712409),(1609,15237474523478155927583),(1610,2089014),(1611,84628386433217748785111057),(1612,3210026233039891406868),(1613,72845455315073572302602373),(1614,77378373754333265394868369),(1616,1843406),(1617,77077913344504814795743385),(1618,15237582618668124790857),(1619,6490650874821122007319212233850909),(1621,8449545644995675234440),(1624,1062977070777974990),(1625,19647295278696244109811718),(1627,53174799185879753336284697128371142662),(1628,10330316308810393894920),(1629,141304224686144),(1630,33852062992223840661471248),(1631,15200585531234789654536),(1632,31133308234798268361678855),(1633,2064437),(1634,84122639941766),(1635,10268876934),(1636,11806479192864413949969),(1637,8892375597402568597640),(1638,983009019209883096316450643986),(1640,22065036237469306539098121),(1641,1616862092596879415),(1642,96718751551107551914565649),(1643,38387453524891682654838825),(1644,572010483151011871),(1645,38386973832963681350393873),(1647,96718751479049958212427805),(1648,257520848090864494397089906696),(1649,436899197473046560),(1650,12986944728737727979552),(1651,15237479035874883067945),(1652,12617996332615759814681),(1655,855785096552194183),(1656,12617996332615961337863),(1657,1860056472474886199),(1658,67102504287595721525436558),(1659,572010482681241629),(1660,1265573624207843345),(1661,4169401032363879858193),(1662,574473699433001609403569324165),(1663,945824577541333385855246123084),(1664,12986944724889437282336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742549,get4 s2742549 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742549 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e72067c471154d 0x4cc06d406180c2 0x1fb43f9824f087e 0x3e461540d78f9a) (w 0x2dc424186dd199a 0x2e9c26687350a9a 0xe0c60889410bf2 0xd1c3fb82f70f56)) (q (w 0x18432087d701ae 0x1fb40158813019e 0x8fc40785bf01e2 0x15440380a30f9a) (w 0x1df440181cb1022 0xe42eb80250652 0x33e613880680c3 0xdfc3818bdf0e11))) (q (q (w 0x1d445d3877f06e6 0x1fdc17b80cf0b1a 0x151c3eb80d7068e 0xca43be880300c2) (w 0x1f340e588110446 0x201c012802b0146 0x16fc07887ed00aa 0x18601c85d7101e)) (q (w 0xb4c09085010171 0x2e633d8c6b0662 0x2b643d582430661 0x29d43e180b91026) (w 0x16ac40885f1093e 0x1c21383470fee 0x16fc07887ed004a 0x28c3e680610072)))) (q (q (q (w 0x2e60e58055100e 0x1f5c08f83970661 0x204405c835d01ae 0x9401580a30396) (w 0x16fc0788055100e 0x18401c85d7101e 0x19a408687e0804b 0x1fcc141824f13b6)) (q (w 0x147402b8671023e 0x203c01288030efa 0x1fb401c85bf0bae 0x117402a880701e2) (w 0x28c3e681cb1022 0xe60448806804b 0x330c0124055804a 0x267205cc54700c3))) (q (q (w 0x33e3e687ed1036 0x1dfc2c884c71775 0xac36c86e31046 0x1ac206bc055000e) (w 0x1fdc1a68319079a 0x6b206dc36f06f6 0x36c192871d0dae 0x4c00780670f86)) (q (w 0x2a640b687e10fe6 0x33c08080d7161a 0x1543e680b90fae 0x3e051802b004a) (w 0x1c6441382930649 0x16a436d86d90446 0x1fcc0998bf9105a 0x19e40a83e70cd6))))) (q (q (q (q (w 0x2fe437086e301b1 0x40405cc7f7192a 0x323436c40cf9022 0x4cc5fc87ed01af) (w 0x19ac03387f30bca 0xac0e58427019e 0x94588880f0202 0x15342a980a30f9a)) (q (w 0x3c2aa88150aae 0x1844e1806100aa 0x111c63f8afc801f 0x1df428e8c6b0a8e) (w 0x109c006800f1006 0x18401280070146 0x19344d18162801f 0x185403882f9024a))) (q (q (w 0x203c3f687c30a32 0x179426384e50966 0x11f423c85bf0bae 0x31ac3348447102a) (w 0x109c3be851d01ee 0x28c3e681cb1022 0x33e03080070056 0x1f8440a85c30171)) (q (w 0x12ec46685570aaa 0x192205cc0ff0866 0x29c30981ad0326 0x18043f086cb131a) (w 0x2efc53f84830e0e 0x1c643cc877f15f6 0x1b6c36f86e30dce 0x16fc67d81670f86)))) (q (q (q (w 0x166c655847b0fda 0x3c3398007084e 0x1f5c54980b901fe 0x203c6048c6b0a8e) (w 0x18406788031622 0x1f34015802500aa 0x1e0e588110146 0x3fc00384c71301)) (q (w 0x15401585470fae 0x28c3e68061004a 0x29e2f287ec800f 0x3252033c24f00ce) (w 0x12043f940b98266 0x1f34012802b1532 0x15406788030146 0x1844e187730db2))) (q (q (w 0x1fcc335803e81b3 0x155c033403f8266 0x19ac3f98231067e 0x3fc01f8c73102a) (w 0xac21385470fae 0x203c0e5881100aa 0x1f3403080251622 0x209c06788030146)) (q (w 0x1a01fc0d91086 0x1f3406788030172 0x22f439c40678146 0x155430a829116aa) (w 0x2edc35a8067102a 0x1fdc00381310252 0xac06c8843007e 0x72c4088055001e)))))) (q (q (q (q (q (w 0x33c4018b11101e 0x28c3e68061004a 0x20444ab8814800f 0x3252007c8430a96) (w 0x16343bf86e31532 0xac00785470fae 0x2c4440781cb00aa 0x28c3e68061004a)) (q (w 0x1c2a580cf1006 0x154003854b123a 0x1a5455140078056 0xae11f8330801f) (w 0x281201fc4d904ed 0x211202acb030152 0x286a033c3b1026e 0x200a05cc943076e))) (q (q (w 0x122a067c7ff1516 0x32414d40d98aca 0x19a06dc4850046 0x14fc403406783ae) (w 0x33610080cc81e3 0x160400584b31271 0x7140e68191031a 0x10401687e681e7)) (q (w 0x13ac49a80291262 0x11746358625018e 0x151c3eb82010a7e 0x272a014c13f024a) (w 0x24c0204101966a 0xefc41640418122 0x2a086c1df0256 0x48e3f6808700f6)))) (q (q (q (w 0xa60a480291005 0x520adc6f904ad 0x1fb200ac75509be 0x4bc354419196de) (w 0x251c3b64193824e 0x1ed45da41a980ee 0x5b40b3892f00da 0x1b7a0b3c6e10ef6)) (q (w 0x25240b685b31862 0xbdc2e4807711fe 0xb2434241b783ee 0x1854459833c8373) (w 0x74e1008c62839f 0x1f940f9c0a31631 0xd4197423186aa 0x147c43e835504e6))) (q (q (w 0x8c640182311332 0xe5c1c5819d15a5 0x147c552832d0016 0x1522121c87d06aa) (w 0x2d44298832d12d6 0x2a040bf8b4d0432 0x147c43e8355029a 0x8c2126c9990936)) (q (w 0x26641268243085e 0xa3c3f642319006 0x9361cb83328487 0xcba12bc23b0fd9) (w 0x1a641cc4107820e 0x178c603828e84b3 0x2eb211dcaf50476 0x2a144794267842a))))) (q (q (q (q (w 0x73213ac9551606 0x2dec64d8487027e 0xe2c1cb82310a12 0x253c34f879b018a) (w 0x9de4b5820306aa 0x13d43298ab90165 0x21f4051814504ee 0x26a44a7869f0476)) (q (w 0xd5410185870f86 0x2ce4b5838b1096 0x13640288be514e1 0x7bc2aa815f0ffe) (w 0x6d400540518fae 0x144294898f02e6 0x8c4101887d0fca 0x25ac409839706aa))) (q (q (w 0x18431187fe80a3 0x1d243cc86611016 0x1dfc3bb87790e06 0x20443f688db09ba) (w 0x8c42aa80510fca 0x204c1cb87d7102a 0x2cc4e9405192d6 0x25ac1ca881300a2)) (q (w 0x1861aa832c80a3 0x1fcc3f08cf70fad 0x9f42df85a48167 0x16e44c7800a828b) (w 0xd5410c893b1502 0x13a415a41b58a56 0x914283883b18ee 0xb7410b853712ce)))) (q (q (q (w 0xe5c3cd87ad129e 0xd54030838b072a 0x27210bc5270432 0x2d2c29389331502) (w 0x85c11dc21906aa 0x6d411d4217836a 0x165c06d848a8477 0x102411d85370a7a)) (q (w 0xe2c1ca8397042e 0x2ffa06dc21900c2 0x2d2c29388291266 0x36e06d81b506aa) (w 0x197456b81cb09fd 0x99431788e3128a 0x25ac1ca879b0792 0xe2c18a80db00c2))) (q (q (w 0x2b5c5ab41b580c2 0x18442cf832e842f 0x2a742c182170cb6 0x14243cd83c90c5e) (w 0x1844b583950462 0xd5444481b501b6 0x6d6030838b062a 0x29f406789970c4d)) (q (w 0x1c3c4fb87ff0f22 0x2dc40583b90146 0x19d41c485f90be6 0x1dcc37888311046) (w 0xbe446d877f0eea 0x20442ab813709ba 0x1fcc3eb87e10f86 0x8543f287ed100e))))))) (q (q (q (q (q (q (w 0xd54444841503a2 0xe5c1b782310a12 0x19fc06d896b1026 0xaec0da83950792) (w 0x1f8205bc0610f36 0x85e3f987d71542 0x28c3ff8b8f0e79 0x20c433a85f31016)) (q (w 0x204446d87750ee6 0x8c440387d70f86 0x25ac409839706de 0xe2c3d681b501b6) (w 0x2dc16b868f0a96 0x1841ca83c90f36 0x1460288806816f 0x6d605b80db00c2))) (q (q (w 0x205211dc0071015 0x1841cb88070166 0x2de0da80b701b6 0x8c20dac0db100d) (w 0x6d40308397042e 0x1c23487fe836b 0xd5411887ed13a6 0x20443f2896b1026)) (q (w 0x36c0da80510d2e 0x36c40380b700c2 0x1f940f987fe816f 0x65c45f41b586aa) (w 0x19ac40a80510fb6 0x10dc1cb87d70a12 0xd54030866f101e 0x201c11881b5016e)))) (q (q (q (w 0x1fc3f6405181b6 0x14643e805080c3 0x235203fc7af0ce9 0x12dc06840b7849e) (w 0xa541898a8f01ce 0x142068c085042a 0x31ac40940db8cc6 0x161206dc4b901b6)) (q (w 0x308c02c84c10a72 0x86433486631026 0x1660a6818100a2 0xefc2c78a350efd) (w 0x1ffc26c88150fc2 0x36c3348059048e 0x308c0e889b50a96 0x1f0c0c08219100e))) (q (q (w 0x1fb202cc14d04ce 0x11444ff40db8516 0x315202cc05100b2 0x16602880590146) (w 0x29120cbc1370d8d 0x1c3a0dac5430a72 0xfbc1fa83ad05da 0x104a0f9cc35171a)) (q (w 0x203a10bc6970792 0x5bc0a542198b8e 0x7c40f287d08463 0x7b404287c084cb) (w 0x1efa133c7d10016 0x75c0f0800b010a 0x2a040c1814104ce 0x149c43e81d102fa))))) (q (q (q (q (w 0xf5c54641418696 0x78619788fb0446 0x21f4133c5271645 0xf5a0a0c34b0282) (w 0x25da13bccef11f6 0x5043e9834b03a2 0x7445cb834b0462 0x5061a581410fa6)) (q (w 0x504118c1e5100d 0x201a141c1470fc2 0x7c43eb428b8282 0x314079428f8516) (w 0x1f843e1827707b6 0x7e40a0851f14ba 0x21f40e8817d02f2 0x19ac1a582830516))) (q (q (w 0x3160a08231051e 0x7a43e640f38f9a 0x150406281418fae 0x31607981f7100e) (w 0x1fb2079c3b719b1 0x1443e642318bce 0xa0e0af8b1084ef 0x2aea145c69313d1)) (q (w 0x12cc2ba428f8afa 0xa4e2e0843c8523 0x442153c52b1945 0x5c40b74111841a) (w 0xb262948b5e82df 0x342166c5c9120d 0x154c67040d1800a 0x37616e80dc859f)))) (q (q (q (w 0x9b216bc39716f5 0x8a4115426d8cf6 0x8ae18787ec8453 0x1fb216ec3110fd9) (w 0xc0c3f64235846a 0xc2618c87ec8607 0x1fb2187c31b0fd9 0x17643f643118bc6)) (q (w 0xc662ee87ec8627 0x1fb218dc5df0fd9 0xd4c3f64327869a 0xc7618e87ec8653) (w 0x1fb2183c3070fd9 0x2443f64305860a 0x25e04b87ec8123 0x1fb2045c08b0fd9))) (q (q (w 0x1ec3f64087810e 0x20e04187ec80f7 0x1fb211cc2390fd9 0xd243f6434d86a2) (w 0x96e12d87ec8693 0x1fb212ec25d0fd9 0x98c3f6425f84be 0x8de11b87ec84c7)) (q (w 0x1fb211ec23d0fd9 0x9fc3f6408f811e 0x98613087ec84ff 0x1fb21a8c3570fd9) (w 0xa143f64287850e 0xa3614687ec850b 0x9aa144c2890fd9 0x9c4134426b84e2)))))) (q (q (q (q (q (w 0x916138824484d3 0xd72190c2710641 0x9c42f7435384e2 0xd5e13885ea86ab) (w 0x27a04ec2710139 0x9c41ad409f84e2 0xd6e0fb875084e3 0xa321aec2570b51)) (q (w 0xd2c4b8438b861e 0xe564f08cbc871b 0x237c1b2852f03a9 0x3f40d381a301f2) (w 0xd96193838a83ab 0x2ac21c5c329081d 0xc1c14d43998ab6 0x14a467e439b85ba))) (q (q (w 0x8c423f4005800a 0x10dc67443a7812e 0x3621dcc7ff1006 0x10b42d640d98ad6) (w 0x61c4a943dd8c0a 0xbfa204c7ff0f86 0x252c13e8251003e 0x10dc3b186fd1676)) (q (w 0x9463a483cb00ee 0x1f0c2048adb0b6d 0x20544c487e084fb 0xa14335814f05c6) (w 0xbfe1308cef068a 0xa0e3e682831985 0x162126c11f0499 0x98c2de405980c2)))) (q (q (q (w 0x8e41914413889e 0x5f40488220884b 0x8f448f442b82fe 0x10bc283423d8626) (w 0x10f64be81cc885b 0xd6402c444f8a32 0x116e217899880b3 0x45e08b82390665)) (q (w 0x60a234c257065d 0x305406d446f8116 0xb7412144718486 0x63c065800a85bb) (w 0x32e0e481cd031a 0x3420c6c3190519 0x12ac28740ab8156 0x188434240d18a22))) (q (q (w 0x12c41f24473876a 0xc3c1ac839e87cb 0x8c41308364873f 0x8d412143658106) (w 0x11d612e804b0536 0x11de4b583290655 0x195432d8ae70735 0xb5616a832088f3)) (q (w 0xa1a190c25d0135 0x25bc245448188ea 0x146c105896d0a6e 0x146c4b78ca08417) (w 0x166429b84e0890f 0x125629e85670a4a 0x8de30582370b4d 0x125e030808b0015))))) (q (q (q (q (w 0xa1224dc2350655 0x126a24fc26100f6 0x120a24dc3490746 0xa8415244ab98a6) (w 0x12c6057848a854b 0x122a259c2471305 0xbec60e44b7818e 0xb7611a82dc8973)) (q (w 0x12ee3aa85f90ce9 0xc64183825f0519 0x137624e8ad8899b 0x2d22015c3a10055) (w 0xe940c981610de6 0x64e1e78c9c82c3 0xe863f880510f8d 0x12c2119c6b30465))) (q (q (w 0x1ab202ac055010a 0xc44144408580e6 0x12a465b43a584ae 0x12a60958cb8879f) (w 0x12c65c38cc50305 0x12c2106c20d015d 0x147c0e881e30122 0x147c43e883a83c7)) (q (w 0x8c404b8cca8963 0x1f540ec87d889d3 0xc444b944ed84ca 0xe7e34c839e89df) (w 0x7f405784b701c9 0x13d6048831d096f 0x13e61ac82030739 0x12dc27fc4eb0915)))) (q (q (q (w 0x1e8a057c31d015e 0xd64206450b84b6 0xf0443f4359841e 0x63c53b43c192be) (w 0x1874173822e8a1b 0x14862ac861a8a23 0x2a40568beb0195 0x2be0fe80ae8a57)) (q (w 0x131c26c84f50f85 0x1e0038c5489eb 0x16443b988431761 0x2f02264c4c90ab2) (w 0x59c39c45318ab6 0x2ab2299c1f119be 0xecc3d945498446 0xdec33887f319be))) (q (q (w 0x8ec3ff4559901e 0x8ee40782190b82 0x15961bd89b319bd 0x2a2b5c3130b4d) (w 0x9aa088c9ef0222 0xc145f942d185a2 0x6e630a81b88aeb 0x5aa2bccc570fc1)) (q (w 0x1b0a2c0ca410f6a 0x160e3ff87c3030e 0x1b8c389844105f9 0x1e743dd87870582) (w 0x23240b38a7d0efe 0x135c07f81eb0c2a 0x18644ca42c18ffe 0x205400382c085fb)))))))) (q (q (q (q (q (q (q (w 0x8ec40783e70cd2 0x1f343eb89b51022 0x330c2a3866d100e 0x1c44277880a8583) (w 0x1f0c4cf86650f46 0xc3c4c084c709b2 0x1f841f38cbb03d6 0x1ffc3eb80ff021a)) (q (w 0x81c0c281aa89df 0x110448c87c318e2 0x1de437186ed058a 0x61655780ff0efe) (w 0x1f0c4cf820718c1 0x32ec0c2859309b2 0x1c9c08687e107ce 0x3fc0f581670f76))) (q (q (w 0xb162be8c6a830b 0x13bc09281270309 0x19f2093c7ff0fae 0xf4442586090f46) (w 0xf9c65d82c5024e 0x1f5c07f810d0fc2 0x61625a8c6a824f 0x32ec18783110c06)) (q (w 0x293436942c587ce 0x8c429c81b50f02 0x1f84093851d0a86 0x1e7c3eb80ff021a) (w 0x142c207410d9986 0x26d2093c327068a 0x1f34403880f021a 0x4362a3866d0582)))) (q (q (q (w 0x1f0c0c384d91205 0x43466141b58ffe 0xd8c0778cd0821b 0xfd44c0816d057e) (w 0x3fc57583790356 0x1f5a15fc1f706f6 0x1bb415f82c1808a 0x1dfc39d86e30e3e)) (q (w 0x1ffc40884d70ee2 0x43400388070fee 0x14cc3cf42bf8f9a 0x1f5c07f87f706f6) (w 0x24bc4c343638f9a 0x1dfc1bc8aeb0b1a 0x1b8437187190e72 0x11061bd81f70db6))) (q (q (w 0x2bac1fa83ad0729 0x210c38d873306f2 0x6ac37286e90dce 0xec036813d01de) (w 0x17d42208c4502da 0x3fc51b837b03ee 0x1fdc31f85090f3e 0x1f3408687d706c6)) (q (w 0xee3ff82bf100e 0x1ce4519877b125d 0x2acc1f788c70f6a 0x204a077c3b303ee) (w 0x11401d410d8a8e 0x4f60e58c548077 0x1ffa01dc2bf0076 0x7ac07f800714f2))))) (q (q (q (q (w 0xec40387cd0fae 0x62a0d5c0451022 0x81c1ce827102ae 0x110465d87e10fee) (w 0x1dfc40a88131596 0x152c37186690cc6 0x6d403b88e102da 0x7ac0d5803b0ffe)) (q (w 0x1c3e680ff100e 0xee04480450fae 0x11628d84af1941 0x26fa038c07103b5) (w 0x203c3f988430c2a 0x163c33686710ee6 0x204433488150ab6 0x331c55287e103c6))) (q (q (w 0x57c2848b5900b2 0x20443ff84d70fee 0x166403803b10b2 0x1854127893f045d) (w 0x1cb463541578ba6 0x62c28b843c8317 0x203c30a8cd70752 0x174c0a482030cda)) (q (w 0x57c5ac87ff1022 0x222a0c5c5090076 0x135c0c587e10ab6 0x26d440888070ffe) (w 0x20d460285108317 0x1640c5879e8357 0x1c66187f70fae 0x201c2ac879e80b3)))) (q (q (q (w 0x19b402c87d71022 0x62e184828480b3 0x196a02cc08900b1 0xf9458785190522) (w 0x288406a860312b2 0x150c24586651016 0x1fdc02c8cbb0a72 0x142401d815f16b2)) (q (w 0xc406e40899986 0x105c0bc82850f46 0x85404882d90f1e 0x15241924031861e) (w 0xdec66f87330e32 0x3ec08186d481bb 0x202c18880dc81f7 0x95441380fb0cca))) (q (q (w 0xecc66f889d0e62 0x142433488150bea 0xdec02c803b02be 0x205201dc7d703e2) (w 0x204c334803b17c2 0x1f5c0f8837b0cc6 0x26d440780390112 0xbe40ab403b8cda)) (q (w 0x151c01d405980ea 0x111c1d3403b9986 0xf02044c52309c6 0x210c3bd884109aa) (w 0x21cc39887390c3e 0x156c0f282f5156e 0x1e642e840dd876e 0x1c3207dc7030e92)))))) (q (q (q (q (q (w 0x92c49f41b58e26 0x9ea0edc2cd05ce 0x1f620f1c24b13c2 0x9bc12142078836) (w 0x12cc4bf424b850e 0x9be21b86151126 0x14fc40782c3100d 0x9c601d8803179a)) (q (w 0x1ffa15fc18f0535 0x20444098271000e 0x9241a04271902a 0x9261738133077a) (w 0x1d6a138c66304e1 0x20843f987e1064e 0x1dc37188231532 0x22bc3bf8773030e))) (q (q (w 0x10dc0f584d71192 0x203c11d87d7100e 0x218c5e685470a7e 0x19fc40888031026) (w 0xec3ff87f704e2 0x200a166c6630f9a 0xb3216cc03b0506 0x2d0c3b842cd800e)) (q (w 0x4cc40787ff086e 0x200c3e682cd0fe6 0x1c16c88110076 0x9c601c82710cd6) (w 0x200a166c6c507e9 0x1aba17cc03b0a2a 0xbe42aa881514c2 0x1f5c29c80ff03d6)))) (q (q (q (w 0x200c29f8547100e 0x1fdc13887cd0076 0x29dc06082be85f3 0x24a4531814f0016) (w 0x330a060c4eb018e 0x200c407843705f2 0x29a215fc7ff0076 0xafa17ccabf1032)) (q (w 0x32ec09342bf85b2 0x4941388cc3061e 0xafc09987f3079a 0xec40187f70f9a) (w 0x267c4778c6a824f 0x131c26c86030f86 0x7ac33287671016 0x32ec2a387d701fe))) (q (q (w 0x4cc3f983cd04e2 0x200c21b87f7057e 0x172c3e680770076 0x330c3ff880f024e) (w 0x9c409e803905b2 0x9c609e8270824f 0x2a4c383846102b5 0x10dc497899710b6)) (q (w 0x3fc54c816500c6 0x155c3e681df025a 0xec40181270fc2 0x1e143b98b150582) (w 0x1da43b288230dc6 0x155c3e6880f0772 0x1ffc40181270fc2 0xec40182830076))))) (q (q (q (q (w 0x1632031c03904e2 0x30940fb8555191e 0x18c38581330fe6 0xec40187cd0ffe) (w 0x16c057818680c7 0x201c03182c0815f 0xec4018283101e 0x9c433188130a7e)) (q (w 0x200c44d881480c7 0x3fe3ff84d70076 0xf5418187a30821 0x49e34988890406) (w 0x49c3f08a6b0e79 0x18c42c80ff02b7 0xec40188130fee 0x243c39e41658ffe))) (q (q (w 0x200c3ff866b0fe6 0x59407f82718076 0xa6c1c7800a81ff 0x16f4482825f04c6) (w 0x5e20b2c313047a 0x5942de813f04fe 0x5961018313047a 0x1f8207fc0ff1021)) (q (w 0x15542ab8815024e 0xa0e3b98ba284ff 0x9fc01d88030ec2 0x200c40a80631026) (w 0xafe3ff88110076 0x1f5a160c14b02f1 0xb662a3812717ee 0x16f408482630015)))) (q (q (q (w 0x59611e831302ca 0x18c40982d9057d 0x229c25e8c28847b 0x3fc42c823c857f) (w 0xa0a07fc0630fee 0x8f601d880318e6 0x203c4b088110ffe 0xec40187ff121e)) (q (w 0xb0c35d40ff81fe 0x1fcc3358283902a 0x204401d880301fe 0x46409f40ff8ffe) (w 0x466101884d0306 0x1f0a07fc00701fd 0x83c10a87d711b6 0x76463442158ee6))) (q (q (w 0x13e43f0839f0fae 0xec03188030fee 0x1e1426782c6864f 0x10dc549876510b6) (w 0x200c3ff80cf132e 0xd065718c6a858f 0x199c40782c70462 0x1f5c0ec8327102a)) (q (w 0xe7c13f87e11016 0x216418784f9058a 0xec40187f700c6 0x612193ccbb0c7e) (w 0x35606a86030baa 0x20941b1c80f18aa 0xde63ff803b1006 0x1f843e1889706d5))))))) (q (q (q (q (q (q (w 0xde43f98c91152a 0x200c2aa80630ffe 0x9c209ec13d0076 0x2054332880b0396) (w 0x3fc65d8327027a 0x2ca07fc7f71026 0x3fa09ec203041e 0x213c08c40ff8cc6)) (q (w 0x10dc47e87f28233 0xec401880f0cd6 0x1f0c18f81928397 0x208c3f9877306d6) (w 0x18c21b80cf11fa 0xec40185570ffe 0x4dc64a41938d2e 0x49e40981270fc2))) (q (q (w 0x104420a83030f45 0x71429a8cb084e3 0x19dc16f8635039a 0x12fc0e641c58f46) (w 0x714206863b0986 0x212c15f816504e2 0x5961018313046e 0x1ad432785f70e19)) (q (w 0x23d401087990c3a 0x7bc1af87750ef2 0x8ac3e1829b11b6 0x135c17183090606) (w 0x331c0bc41c58ffe 0x33604880cd03df 0x4dc3f0816518a9 0x204440a82c3101e)))) (q (q (q (w 0x4944098803024e 0x1ffc01d80630b0e 0x9c624b8178846f 0xb0c40782371841) (w 0x49c40a87ff1022 0x8de01d880300c6 0x1dcc3378b8f101d 0x4dc3e187f306d6)) (q (w 0x13e41cf87e10062 0x204c13f82371976 0x216407f81250fee 0xec40187ff00c6) (w 0x210c10a40318cc6 0x204440783a914f6 0x9841b2866f068a 0x42409b800b0fe6))) (q (q (w 0x2340bf81810fc2 0x9fc4278119102a 0xec4018813024e 0x18c04b845d024a) (w 0x18c42c80310cc6 0x202a018c0ff0fee 0x1dfc3bb877901f6 0x1ffc2e988db0cca)) (q (w 0x3ee01d88030aaa 0x80c4098c6718d5 0x19f42f888f68213 0x42417184050816) (w 0x20542e984d71026 0x4263ff88111006 0x31ac53382b90cf9 0xff442583f707f2))))) (q (q (q (q (w 0x1f5c07d87c30212 0x1f841018031024a 0x3fc1a787f3026e 0x205440980630fee) (w 0x151c408803b1006 0x106450740fb9026 0x5dc0ba81098a0e 0x20542aa80fb00b6)) (q (w 0x135c01d880300c6 0xc43ff88110ba6 0x2aac6458bec81f7 0x60662a81198d26) (w 0x1f84101812501f6 0x3fc1a787f3026e 0x200c40980630fee 0x2e3c1b140fb8076))) (q (q (w 0xec40188130ee6 0x172c4bc42158ffe 0x13ac60f4237886e 0x32fa13fc31f18d6) (w 0x16fc21b8b8f0832 0x3540c2880f0a0e 0x5dc0ba80410c06 0x1f0c18f827f00b6)) (q (w 0x20542aa8215122e 0x200c3ff80630406 0xec40985470fae 0x3545308c6a81ab) (w 0x4dc3f080fb1976 0x18c3fb834f0fe6 0xec401881301fe 0x2cba06ac663000e)))) (q (q (q (w 0x3dc3438179066e 0x210c0348229064a 0x1dcc39487030e3e 0x15540d585890efe) (w 0x1ffc2e980d5024a 0x1f8410181350062 0xec40180ff026e 0x20520bac0630fee)) (q (w 0x1f8410181750302 0x1fdc0318803026e 0x204c40880ff024a 0xa0c40141758076) (w 0xec0bbc7ff1022 0x5d43f9866b0303 0xe7466141758cc6 0x1f840318203042b))) (q (q (w 0xa0e01d8803026e 0xae621b85cb1161 0x1f0c03a84d90d76 0x204c3ae8a9503a2) (w 0xafe40a85550fee 0x200c3ff80630cc6 0x5d414187f30076 0x1fdc07f803101aa)) (q (w 0x5d414187f30cd6 0x1c06a80ff0fee 0x205411e88108063 0x1bc13c40d58ffe) (w 0xa9438682290d6a 0x1c0c421879900d2 0x1dfc3b987790e52 0x174c26b85551746)))))) (q (q (q (q (q (w 0x3fe09c81350356 0x1ffc018881101aa 0x216401d8803102a 0x18c3fb834f0fe6) (w 0x197c11b880e81ab 0x267c27580410752 0x80c01d880304fe 0x20f41b1413580c6)) (q (w 0x32ec63581350f86 0x1ffc2aa803106de 0xd3c3f987430fc2 0xec401881510b2) (w 0x35606a80630fee 0x330a065c84b0195 0x31cc40140d581aa 0x2f1c5dc41358076))) (q (q (w 0x1f0c1d480210d12 0x1f5c0e280cd081a 0x1a46788b8506de 0xa9440582030aaa) (w 0x4d409281650b9a 0x210c40287e10eea 0x203c06a87731046 0x18c2c387f70586)) (q (w 0x1de43cc803109ae 0x20543ff88111746 0x330c2a3803b1006 0x13e461b83268043) (w 0x1fdc031803b1006 0x14ec27a8b88826b 0x1eec3bd83870fae 0x4f420683a90d0e)))) (q (q (q (w 0x1fdc1878063066a 0x155406a803106de 0x1ffc01081351026 0x4e601d8803102a) (w 0x91c40780910319 0xdac1a180cf0f86 0x1dec09c87e1026e 0x1edc3dd87290ec6)) (q (w 0x10341d486870f7a 0xcd4010830f027a 0xc41b787f700c6 0x200c40a85550ffe) (w 0x2422010c0d50076 0x312c20781d10752 0xc3c2aa88131976 0x2ac16040cf8fee))) (q (q (w 0xdac08a87c30122 0x1a1c3f087bb0ef6 0xd641d483cd078a 0x33c1c387d7041e) (w 0x843f98177061e 0xc41b787f700c6 0x200c40a85550ffe 0x3212010c0d50076)) (q (w 0x200c0188ba301fe 0x1ffc01088150076 0x1f8410182151022 0x20543fb80630e86) (w 0x2ae06a803b1006 0x33e05581810fe5 0x33c33182bf0ffd 0x35401080ab0fe6))))) (q (q (q (q (w 0x8601d880300c6 0x199c08c81250395 0x18c10183d50c1a 0x29241738c488157) (w 0x4dc0ec882511f2 0x174c05587e10aae 0x49c16c815a8157 0x135c07d80ab1026)) (q (w 0x150c3ff80631022 0x129440189e30be2 0x151c3eb838506ee 0x218c41c866b0fe6) (w 0xec018836f0cfe 0x2ae01087f71026 0x1f8440781370325 0x2ac5308667026a))) (q (q (w 0x218c41c866b0fe6 0x1fdc01d88031026 0x8433f803106de 0xf544ba81048043) (w 0x1c33180208063 0x2ae2aa85648043 0x2ac067c10d0fad 0x2054010803b1006)) (q (w 0x5dc3f940ab8cc6 0x2baa06ac03b0156 0x331a07dc5551722 0x2440728179017e) (w 0xb8c3e184c70402 0x1dcc1f8803f0b22 0x20542aa8b8f0e62 0x2440f740e58ffe)))) (q (q (q (w 0x1dcc01f87c30402 0xea41a28261171e 0x51c337880f01ca 0x7c41bd85f50fc2) (w 0x1ffc40a85550042 0x1fcc1a6803b1006 0x9c2048c0630156 0xd340a381fb0ebe)) (q (w 0x1a6c08640e5822a 0x205401080e50fc2 0x1f5c03180ab0fe6 0x136415c40918122) (w 0x32943ff40e580ea 0x3fe40a803b1006 0x24bc4db8d010905 0x7c4398877303e6))) (q (q (w 0xfc434893c820b 0x26dc6808cfe822b 0x210c0f88555125e 0x10d445f4119820a) (w 0x7cc3c885550596 0x1dfc39d88231086 0x18fc08280ff0232 0x7c43ff809101aa)) (q (w 0xec40188150042 0x416417864081ff 0x41208cc3db1149 0x63c43c41058b0e) (w 0x2c1eb829b017e 0x151c08280a9015a 0x51c3af84a10232 0x4543f087c317e2))))))))) (q (q (q (q (q (q (q (q (w 0x20542aa80631256 0x200c3ff80ab0fe6 0x24406a85870076 0x24607f87d70042) (w 0x432054c1f901c9 0x3fc3eb809106fa 0x1dfa048c0070042 0x31ac5908aa914be)) (q (w 0x1dec0cf40ab8d22 0x204417d83f50e72 0xdec0f880910156 0x35666187ff0042) (w 0x1ce207fc1d318d5 0xea41f78105944e 0x7c440884d701fe 0x18c014854b06f6))) (q (q (w 0x1ffc01080d50f86 0x3fe15a8a008053 0x31ac40684eb018e 0xa418e86910a86) (w 0x1f0c10081a10122 0x31b2014c06301aa 0xa466140d589d6 0xc9400c81ac8053)) (q (w 0x1c2408186650dea 0xebc1d582f30d6a 0x2bac1fa8b8519e2 0x1c7c376882317c6) (w 0x16443bf87730e76 0x661bd81f109ae 0x31ac46383a91551 0x40e4088cc30d22)))) (q (q (q (w 0x7c404880290032 0x1ffc01087f306f6 0x2d1a00cc03b1006 0x18043c6822507be) (w 0x1dec117892f0e0a 0xb3441386fd0f32 0x1cd439b87391822 0x199417b85d30e62)) (q (w 0xdec0f884d71342 0x31c18b80fe8053 0x31ac100880d09d6 0x1a442a180ab0f86) (w 0x154c01488111986 0x24433f80630a9a 0x1fcc1bd81f10342 0x6401d88030ffe))) (q (q (w 0x21ac08140298042 0x1ffc04880190052 0x19ac010837b03e2 0x19c64a40198122) (w 0x8404880190fc2 0x330c4e1803b1006 0x3062003c039000e 0x149c579853d0a6e)) (q (w 0x172c21b80b68033 0xa60eb80b88043 0x149c29e85671661 0xfa424540398d2a) (w 0x1394245403b8a72 0x19e0478af880c7 0x1cd2047c4cf115d 0x15841e9409184a2))))) (q (q (q (q (w 0x18f432b40ab825a 0xa5418b8607015a 0x3fe0f58166816f 0x1b243aa8bbd08cd) (w 0x1cc0fa816c8207 0x2004334880880e7 0x154449783c0822b 0x4665d881df0ab6)) (q (w 0x26dc4e78ce50e0d 0x4d60f88127925e 0x133c23184910ce9 0x4f62be8c628273) (w 0x2a031c4f100c5 0x29142be828f02a2 0x141c29c8c6b0852 0x13f424541478a3a))) (q (q (w 0x51a0a8c5370a7a 0x143414d41478a86 0x31c275892907ae 0x54634a815082b7) (w 0x2b418b8a670c81 0x5961888aac815b 0xcba0b3c61707c5 0x1c43e825706a2)) (q (w 0xb8c3b58abc82eb 0x10c43e184eb0cb2 0xdcc19880dd0446 0x93c44e836f06fe) (w 0x1c0f887ff0b96 0x2854032813a81bb 0x10c432c82e30672 0xdbc63783310d6e)))) (q (q (q (w 0x1c1d985cb049e 0x269414d82bb113a 0xa3c22b800b01d2 0x7c406e87e10da6) (w 0x203c3ff824f0a12 0x1fcc5878c890fee 0x19a43eb881512b2 0x14443e815f0c06)) (q (w 0x5d42a384b10146 0x147c22d8c6b0cda 0xecc52b4065800e 0x1fcc032881105ee) (w 0x1fdc2a387d703e2 0x5d429f880700a2 0x19a440a866d101e 0x1964098671000e))) (q (q (w 0x1dfc3c5873b1869 0x1634252837f06e6 0x7c463588c71446 0x18fc2aa85470fae) (w 0x28c3ff8c3d0766 0x16c0f040dd82ea 0x8045c781790df6 0xd2c07d83b70fc2)) (q (w 0x1f0c2e58b730296 0x1554337880f0152 0x1f5c1b780e9800e 0x3743f98113071a) (w 0x5d4051887d0ffe 0x7c444640dd800e 0x151c40787d7044e 0x204417b84d70586)))))) (q (q (q (q (q (w 0x19fc0ba80a30ffe 0x1f8206ec0dd0aaa 0x22ec63586cf13d6 0x19ac34887a10fe6) (w 0x3ee00380dd102a 0xf7a09dcb83027d 0x1c0c1f98b990466 0x7c42c9877f0e76)) (q (w 0x8403785470fae 0x5d426b82f70b36 0x3ec40880a30ffe 0x37440a866b0fe6) (w 0x37440a873d000e 0x1943fb80f11006 0x19600380511026 0x29c226808308f9))) (q (q (w 0x1c21380570a3a 0x97403d83a480af 0xcc2037c007060e 0x140414740a7800e) (w 0x43c090800b18d6 0x1c23b40dd800e 0x5de03287cc81f7 0x1c12b81651021)) (q (w 0x1c06e833082cb 0x5e41b788c482f3 0x135c1d985310fc2 0x606090842c82f3) (w 0x19c43f9825702f1 0x204c0bb81650fee 0x1e7c00380570ffe 0x1c12b881308ee)))) (q (q (q (w 0x22720b2c81301e2 0xccc11181a91966 0x4bc2e58a1505ca 0xecc0fb824f1056) (w 0x6a20bcc00700ee 0x7dc0bc80f70ffa 0x21540b04179800e 0x5e41b7853319be)) (q (w 0xd4c415888f0fae 0x166c19a824f0766 0x1fdc0fb807700ca 0x172c334881502ee) (w 0x1ffc409866d101e 0x26d40038165004a 0x5e6003832c82ef 0x5de409817701e1))) (q (q (w 0xf9c3018cbb13d1 0x210c0da418d800e 0x1db40d486fb135a 0xcc407b88d8831f) (w 0x16ec21d818f0446 0x25ac0ab824f05de 0x174c26b81db0c2a 0x203c2a387d700ee)) (q (w 0x14fc403818d1022 0x1943e680250ffe 0x1c409816502ee 0x1fcc29f8807138a) (w 0x204c03287cd0ce2 0x2a0b2c79f0cda 0xe4c08783070902 0x11a418880a11176))))) (q (q (q (q (w 0x1fcc40883490322 0x943ff88b50586 0x1baa0bbc00704ae 0x1e4c3f9881106e2) (w 0x7dc0bb880f0cde 0x95c01287ff0aaa 0x1943e680f1000e 0x5de40981651006)) (q (w 0x1e840c283930735 0x1c30183110d22 0x1dc4456859c830b 0x1ffc26b85070832) (w 0x26020c7c007004a 0x32540c9c1f70266 0x204426b818f01ee 0x1c01287ff030a))) (q (q (w 0x942c3852d0e7a 0x59440180650f9a 0x1fdc0bb88151026 0x5de40980f1000e) (w 0x24646598bc31355 0x1b8c5cc8c3502da 0x1a0c2c6877f0e76 0x7dc03b855518f6)) (q (w 0x63e3fd873c830b 0x68640a866b0fe6 0x1ffc2a387d7030a 0x1943e68007004a) (w 0x1fdc40981651006 0x5de40980f102ee 0x135c09981eb1301 0x20443f987d701ee)))) (q (q (q (w 0xb140c885470666 0x943ff82570652 0x1c29f880712d6 0x28e4021880e8357) (w 0x10e26b85550586 0x151c3eb81eb0342 0x201c0d5818d1022 0x1ffc40181770a7e)) (q (w 0x1943e68813004a 0xc82032c00702ca 0xa1c12582430436 0xc3c34e84871572) (w 0x15c12b866d0622 0x15e003832902ea 0x1f0a0b2c1750f99 0x5ec07a81f90942))) (q (q (w 0xdbc0d981b117c2 0x1c28f887d0662 0xe0c0f88be081eb 0x19541488ba082ef) (w 0x190407a84310b46 0x304c30981770fae 0x19b4407824f0b96 0x28c43e87ff12b2)) (q (w 0x147c22d89990766 0x271a07ac00700ca 0x1ffc40885d318ba 0x59440180a301ea) (w 0x19cc33f85870d46 0x1f8207ac7f700ca 0x7b40eb87c302ce 0x20441c18be103a2))))))) (q (q (q (q (q (q (w 0x31743eb841f12fa 0x150429b85190b96 0x201c06c8959101e 0x12c422d866d0ffe) (w 0x28c33f83350a3e 0x594401800700ca 0x47206cc7f701ea 0x228207ac0070482)) (q (w 0x190431984530912 0x2c10085d5066a 0x21f449684a101ea 0x2e8c408411d800e) (w 0x2d9440787d7023a 0x494394877b187a 0x1eec3ff87e10f86 0x2b0c66d87410f7a))) (q (q (w 0x28c3a185550766 0x7b43e1411d8fee 0x11645748be1018e 0xa43f085690ae2) (w 0x184c2a087d70706 0x122c284880f175e 0x17c461f41678a6e 0xbd435f89b90446)) (q (w 0x4ea0c6c38303da 0x35430b83e30ca2 0x16640c687c3018e 0xa43f082050ad2) (w 0x2a1c2a087d70706 0x19433f833502ce 0x139c05187ff0766 0x149c29e85370916)))) (q (q (q (w 0x59e003811d100e 0x17c40bd8b830139 0xbd42e289b9024a 0x28c43e80d303da) (w 0x27600380650706 0x354328813b16a5 0x166404e87c3018e 0x1f8410285690ae2)) (q (w 0x15043eb83830052 0x59c2e5880f150e 0x19fc19a806509ce 0x149c29e85370916) (w 0x28c3ff811d100e 0x2743e140d3800e 0x15a42b8859909e6 0xe0c01487e1040a))) (q (q (w 0x34c35085410fae 0x122c032867f0ce6 0x201c293853d0a6e 0x59406c87f7023a) (w 0xa600382770f9a 0xc4c2b584dd0b51 0x1c12b80650ce6 0xa14181879a813b)) (q (w 0x1c5a88b4f0656 0x9d410684fe81a7 0x4fc496800b00f2 0x7ec43e8b0300aa) (w 0x54a02ac0070a76 0x19a44014079885e 0x366367880681ab 0x150440883ed0fad))))) (q (q (q (q (w 0x1fdc55b87c30072 0xec443a800700a2 0x1443fb80d9102a 0x8206cc00700ca) (w 0x47626c807505ea 0x4ee127887715d5 0x54e21b85cb19cd 0x1d145cc813910fd)) (q (w 0xeac0a987310f52 0x338c2a9813b075e 0x1f5c1c181f10236 0x10dc08e87c300aa) (w 0x1443fb88150b96 0x1c55c4055800e 0x15602a873c8237 0x1f8440a87ff00ca))) (q (q (w 0x4e6051880701b2 0x235c2a28a3f13f5 0x4ee54f852b04d6 0x2c09d857f0c81) (w 0x16c07a813f125a 0x16bc08e80210f86 0x19cc353887d066a 0x135c60887d703f6)) (q (w 0x19440380a30ffe 0x1443fb881105ee 0x205409c873d000e 0x284a010c0d90fc2) (w 0xbdc2e9871500ea 0x5c4120807880eb 0x13143468c65027e 0x13cc3f780c7112a)))) (q (q (q (w 0xd5422c80750f86 0x19433985af049e 0x1443fb80a30ffe 0x6440885690a4e) (w 0x122c2a085710fae 0x1c29b887d0a7a 0x3643f080210e7a 0x5d440a80d50a12)) (q (w 0x29aa010c7cd0052 0x71a014c13703ca 0x1bc005842f010e 0xe440fe80b70536) (w 0xc4412b811f0216 0x3f435c406f800e 0x43c19740758906 0x1c194824c80f3))) (q (q (w 0x1c441832e810f 0x2de00381808147 0x1cc075801d0f49 0x1bc3e1818709b2) (w 0x1f5c33f812b0fc2 0x203c3ff81f7155e 0x1c01080250cda 0x1ef408c87e081b3)) (q (w 0x1ca41c0806f0ef6 0x26bc55981870e4e 0x1ffc06c816b06ea 0x19fc336880f004a) (w 0xecc01081f700ca 0x2e4a06cc0070fae 0x3d642083ef125e 0x210c39c877f12c6)))))) (q (q (q (q (q (w 0x1b8437188271126 0xecc06c86d90dbe 0x19b440781f70992 0x9401080650ffe) (w 0x1af405e40d9800e 0x27cc532801705d2 0x5e39d86d11182 0x1ef423285b115bd)) (q (w 0x3ac00e80170e9e 0x1f0c0c384d900e6 0x4ac09787e100de 0x203c0fb84c90cfe) (w 0x8403287ff0cda 0x1c06c87d7004a 0x11840378578802f 0x9401087ff030e))) (q (q (w 0x1be003867f0cda 0x840fb801702d5 0x5e3eb80d900de 0x1ce43bf847301e9) (w 0x1b6437086e31086 0x3f4077406f8992 0x1bc00b83830a66 0xf9c0fb83b30d46)) (q (w 0x9401087ff0ce6 0x19433f866d101e 0x26a00bc007100e 0xb6c4ef857719ea) (w 0x2cc14c83d108ea 0x92c1438ab90486 0x1fdc1948087061e 0x201c0af8335002e)))) (q (q (q (w 0xc441ee80250042 0x5e003866d04ae 0x16c0c3831d0749 0x5c3cf4073800e) (w 0x284425540179022 0x20dc2fc854f0f7a 0x203c0dc8a5710be 0x19b426b85210432)) (q (w 0x1ffc00b80650766 0x8440381f7004a 0x31f204dc79f000e 0x2ec441b86470a9e) (w 0xe243cf861510be 0x1de441888430f32 0x7ac54b87750ee6 0x19b43eb8219101e))) (q (q (w 0x135c04d87f7010e 0x840328807002e 0x1c01287ff04ae 0x169c2f88674802f) (w 0xfbc399883100ca 0x50412b83110766 0x1fdc1c1802102be 0x1f5c032833500ae)) (q (w 0x200c40880170a82 0x15e401879f000e 0xe0c01089c91701 0x1e7c2a087d700ca) (w 0x26e02b8803002e 0x1f842b680d30145 0x1c194851b0256 0x15b44ef844e8147))))) (q (q (q (q (w 0xea41df87e110a6 0x28c0e780b38b0e 0x19b44078669102a 0x2dc02b809b0fee) (w 0x8440180170a36 0x5e003802504ae 0x3b463d806d0005 0x7dc2ab881f1932)) (q (w 0x2bc5d44003800e 0x1f5c29d80030fc2 0x201c3ff813303ee 0x23c5ee887e8007) (w 0x91c129807302d6 0x265c54983750d82 0x1ffc21b813303ee 0x174151867480af))) (q (q (w 0x1dfc3ba873b1062 0x118407c8a971822 0xdd40b580111536 0x1761c1813303ee) (w 0x1dfc33a892f0bfd 0x1b6c3718bdd1062 0xc1c1805700ba 0x2044333880f086e)) (q (w 0x2a4c59688150b36 0x4cc0fb8065132e 0x943ff8021002e 0x262a001c007100e) (w 0x22143a28773125e 0x86440784370f12 0x2054001866709ae 0x1ffc2cd8b2d03ee)))) (q (q (q (w 0x8401280170266 0x1e2001c007100e 0x300c1434057800e 0xc441878ab90486) (w 0x1c12b832900ae 0xdbc52084ba80bb 0x1b8c418833302d6 0x1dfc3ba80f701f2)) (q (w 0x232454989971302 0x7ac02e881109ae 0x1fdc19480870fae 0x95c03288070006) (w 0x9400b81330ffe 0x3282001c0070042 0xea41d98815001e 0x150450c8ab280db))) (q (q (w 0x15040a040738266 0x194036807300f3 0xc010801702be 0x1ce140800280db) (w 0x2a0c4d683890e19 0x94c03986cd1062 0x203c21f84370d82 0x204401287ff0432)) (q (w 0x4cc032806d06ea 0x1ce0038021002e 0x136c17d861315b9 0x5ac3e185bd0dbe) (w 0xa2402d8123009a 0xb4c156836704c6 0xd742f8849d0c1e 0x1cc189856b013a)))))))) (q (q (q (q (q (w 0x1ffc12b80650ce6 0x5c01080250266 0x1e4003806d1022 0xe001802102be) (w 0x5ac204805b0315 0x1c19486d90e8a 0x10dc3608247110a 0x4cc3ff8219101e)) (q (w 0xca404e832a809b 0xa12036c00704ae 0x1f0c12383090246 0x13421b81e70d82) (w 0x20440368219101e 0x21c02e80570fae 0x5c00187f70652 0x8412b80250ffe))) (q (q (w 0x3442214003800e 0x1cac46f8b451672 0x2c7c0b040178266 0x172c037882b02da) (w 0xecc0fb8077049e 0x1942cd89c7000e 0x942a088070ffe 0x1e7c00380210006)) (q (w 0xc7c2a281ae809b 0x23440058c2d0f86 0x3ac380800d003a 0x93c2a0880702c2) (w 0x1f5c29d810b0b96 0x2c1a006c007025e 0x24bc19d829f136e 0x209c37f877f04f6)))) (q (q (q (w 0x5b436c86df0dc6 0x93c03b84c90352 0x24a4425405d8b96 0x190406384eb027a) (w 0x3402e81f50f86 0x11143f081ff024a 0x1f5c2a08807049e 0x298c4ef80ca801b)) (q (w 0x15dc06384eb1252 0x1f0c18f85450c82 0x7fc00680d7157e 0x150440384450fc2) (w 0x271c3cf824f0fae 0xc2cd804d0fee 0x9401087d70ffe 0x2dd43cf400d800e))) (q (q (w 0x20440018021138e 0x1c01287ff001a 0x266c1e18c12809b 0x16430a869f05c6) (w 0x19cc33f815718ae 0xe5c26b85d300ee 0x1943cf8007049e 0x150440387ff0006)) (q (w 0x3440880250042 0x1c3eb804d0fee 0x5dc3cf400d938e 0x24bc519890c809b) (w 0x5843da87010ef6 0x7ac03b816d133a 0x16600385cb049e 0xa7c26c87170601))))) (q (q (q (w 0x1db413d8593024e 0x210c37f877f03c6 0x1dc36c86df0dc6 0x1762e5824f03d6) (w 0x1dc02e805902d5 0x166c026879f03d6 0x1ffc010800d00ca 0x1360038003004a)) (q (w 0x26b438186f71691 0x1e943bf843b003a 0x135c4648b171206 0x166c12785cb009a) (w 0x9400187ff00ee 0x1c006802103d6 0xaaa00ec803138e 0x10ec023404d849e))) (q (w 0x2d2437986a9016a 0x1b840b180f901fa 0x1aac39287270dfe 0x1f843e181d10256) (w 0x1a741058045090e 0x1c2e5824f00ee 0x8b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15368380456),(2,70126184003803229971349637),(3,53),(4,8449478081103512387636),(6,125908510236700),(7,1148550411231813822),(8,1261025489527685125),(10,446469076701830468691339374401742965358608),(11,65969876642460020214227671083705745412),(12,1148550411231420569),(13,34155733401252737667211269),(14,125900591644727),(16,15368380440),(17,515044718053547161499015979150),(18,15369576500),(19,564565947324812459414817767476),(20,279805582297411222432221945887),(21,1031419432960950324),(23,1540300897656692758),(24,9408924951217557463197),(25,7969880750134456926341),(27,7416329789343385321605),(28,1148550411231371409),(29,76472528002909975883161735),(30,3568541228425153646518891608102043224325169174),(31,12986944728737325260817),(32,9335079406134445023319),(33,314470925711950906700723388441),(34,2687546086280086139413193453701726997049483289),(38,314474552710671590385355300889),(40,12953264180),(42,347128060478012228041725691316070508847145),(43,12349374611),(48,84121834545192),(49,119860794826897),(50,1876092),(51,110510717607976),(52,1720444882952609847),(56,84626320145663420233056273),(58,222852783928886652089099501574),(61,79723788034088),(63,235303877836860),(65,110510113611816),(66,2271810629665761341916591599796233),(68,8892299031260832145448),(69,84121834528808),(70,905324690440110213),(71,31435650325147966375198728),(72,6510911005433887160928992816865305),(74,110510112833552),(75,110511187370024),(76,58488323967008173985188047058620170244),(79,7379382251952721133609),(80,125906430500916),(82,1085494517682479270),(83,12617810068),(84,255044968012293730548219977745),(85,38386604821502869941461000),(86,8892109854235006476424),(89,38219868955832237085210580647078780983),(91,15369699461),(92,4685864843627962040351),(96,328071750443588540511586454032403175456913),(97,38386973864497125750399008),(98,100609676443681),(102,2676394350058868231640774834324948081974583336),(103,1015836),(106,2089046),(109,8560118003803140194344),(110,139102650622101),(111,515044717463179285298995593348),(114,255044968012293730546609291281),(116,2553684437348830007135041088613443586096439325),(120,2072672),(121,572010483352338463),(125,139101174267944),(127,1062190940680626183650712690708),(128,4685981958111746572358),(129,446467747392680283839548256293858811379716),(130,176478126473248),(131,828752501658509364),(132,534834831063969688213743280136),(134,1286268),(135,10000425012),(136,455609995051316395033664569489),(137,1139511321576022068),(138,123153758814294),(139,6936804518167793008680),(141,15571132549),(143,10537312308),(144,10000310324),(154,122416726315819579352817693),(159,87421443301508),(162,732931838329793903538559287304),(163,1139528916714905748),(165,100615582834820),(167,100615985488004),(168,1148550411231887520),(170,1032294),(172,15101255881),(173,4888573276971093154575393555136657),(174,963870386419851397),(183,689133765310586932),(185,65289410679057909711839367),(188,12617973908),(194,314466089639674511917003808793),(199,9408231330895318294553),(200,1031427681042202664),(201,29319661219447290957340692),(203,1860034478551121951),(206,102265185861787),(207,1585329197751181329),(219,279805582297348167637781389332),(234,2574904578716223888891631763320333756726044367420473384966),(238,10330568530181138620436),(259,58034269084639975889625113),(267,77077913200374231879483552),(277,106114751766568),(278,8412152194057900466201),(280,132506789158952),(282,95118829191208),(284,90718635196456),(285,15435964521),(287,125905692565556),(289,8560118009300698333224),(290,1026915284114505769),(292,314470925342952964936547246105),(296,8539151965799054203323717945466905),(299,125905154768936),(300,9335137974922450829364),(301,100617059360808),(302,96218475716648),(303,127005338427432),(304,100616522227752),(306,711654509541597217),(307,8301863596116719902868),(308,819750800901324841),(309,1035927981531652137),(310,76473450466218299956371508),(311,8377090783555639134359324038193225),(313,1026939475719258244),(315,12952436760),(318,495219541213090810116813848601),(322,6789194543930004275240),(323,8560118009300832780328),(325,1148557009039663156),(326,8560118009300832550952),(329,13208377720165559361615),(339,9408924968810615922841),(340,12819341489),(343,76169411045734636842025012),(344,1144019320927789214),(346,515044718533180521813973803150),(347,1135037413527748797),(350,1396146124343336982),(353,4685981958111478079561),(355,35560905681161973557610863283381993494),(356,13490135173),(359,31435650370187261385113608),(360,1035927981732978729),(361,103365100068916),(362,7084346956006177234985),(363,62871669760841433184608308),(366,72846340749789057327202344),(368,1286240),(380,3579091728798478155793),(382,487303127007546920679125356226131735797804),(383,17357383860976681469490471524473358059279208480800),(385,106114751782952),(386,97318524297256),(389,53198639660733192204984401),(391,132504104607784),(392,132506789388328),(394,132504104681649),(396,132506789404712),(397,128108608430120),(398,132503030603816),(401,100616321048628),(404,106115287646248),(405,103366442385460),(407,101166076821556),(408,103365100077108),(409,846777896022474804),(416,77380661434357071499305136),(419,106115288719412),(420,101717106917416),(421,101717107744820),(424,101715093651496),(425,864792845495762985),(427,1080992019110461481),(429,982953711112097327789247799321),(432,1396149423549374486),(453,77378373754336014173110312),(454,103366375186484),(457,139100906020916),(459,106115556941876),(460,4685909879623900192793),(464,819690320177823768),(465,139100905906228),(483,1031430430359216180),(484,140200686117036),(485,99135717629532080812924953),(487,435607954930746749394119471954956921282566),(489,28412966809682178847457288),(491,105015642783903),(492,8892344059559383654452),(495,89464680079549716725309476),(496,864796144030818462),(500,7969925795479465107591),(521,8781695141206379520040),(525,572010482681241625),(530,824242853374230568),(533,37222765357876624705280241754222788648),(543,3837386685925652897799),(552,8191327264457945718919),(564,1031425479670136872),(565,99135754491495030840434713),(567,65288783381669163501133864),(568,574473698252265853157117050920),(572,5192893617573557348049497091539130),(577,224306412503116),(580,8781695123054638997543),(585,15827792847988184350732),(586,1153061707440529568),(588,9335137974922450968628),(589,1139511322648936488),(591,55617340003327623834951720),(593,138554573168781),(595,1612345848116158543),(596,10330424396301230874632),(600,118211258556468),(603,596752993067360545410701729928),(604,111225344864159682557124625),(612,4685936918815461416992),(613,38387564205347329960124424),(614,8892371076208741384232),(623,33853465129440271045066768),(624,123709689569481),(628,8892303533760947888168),(630,864778000343506977),(633,123709689569425),(663,1891581668591591450),(664,4685909887870707163161),(689,1947346557761733558664032065798188),(692,123710025072799),(698,52896408282395678191190056),(699,122609976574111),(701,314466089934835922396606816260),(704,983009018693437312647097892868),(705,495219540881017904787125174297),(709,2064485),(743,125351909728297),(744,7464738912278545694705177598435345),(758,111225344864159682825822285),(765,111225787599515054718165033),(779,596749970605233053198351302801),(800,1687709),(833,3468379716619109343251),(852,213856219611140),(858,222652312633348),(861,1499238),(868,3689754181594427990020),(871,436896996973273119),(878,3449113),(881,3547417),(887,38386973832945537395114004),(888,3547423),(895,3481897),(897,3547433),(900,217707194990636),(905,1720444884026351671),(912,7933005262641651941521),(913,231451358846998),(916,3547447),(919,4422080338314117699579800034803847),(925,3547457),(926,2089062),(929,69824827285535),(932,3449161),(933,3481929),(937,7933005263191407755399),(938,217709342736460),(942,9335137974922451017888),(944,227055460081686),(945,3449175),(947,257515709381291294091886362632),(957,3514721),(961,3449191),(965,33854018585804027250196524),(970,3121521),(971,103366442131508),(972,3481969),(973,106115557081140),(975,1761406),(979,77380587588826831726772276),(986,1787959290313760772),(994,12987210473002788118559),(997,125354527137816),(1006,125354929791006),(1012,4827787959666002072814074915397640),(1013,38386604821521011883319304),(1015,65288783377165563873861684),(1020,119307280056392),(1021,3800421132487614603289),(1030,9445881516149313994911),(1035,124828343063657560008220737),(1036,2892057),(1038,38387564200851425974476841),(1039,3579060201952221798408),(1041,3383639),(1043,3383607),(1048,3416445),(1049,19647332235236435579535368),(1052,140754468585660),(1057,3383679),(1060,118760745771060),(1061,106115691282591),(1063,14563876936),(1064,14563213336),(1065,88517129011230),(1067,148989866000460),(1070,3137889),(1072,64987179143083960426365063),(1073,141295700901952),(1078,240188780329896536974230421536),(1080,1720444882952658999),(1086,10268876852),(1088,103366442246196),(1089,10000318516),(1091,968384434159108228),(1095,139100570230836),(1096,38387564160299237447639072),(1097,3383655),(1100,34155733495849772466307094),(1103,65289410566464070132859025),(1105,255044061059611547751374356512),(1109,4685981958111276752969),(1114,38387195238940657437827097),(1115,9298240004618901356740),(1117,139100905914420),(1120,11806488200064608370720),(1121,1860043275114045481),(1123,3579091724402914983968),(1125,77078319244940828349309135),(1128,3514697),(1136,29319919442325929816432660),(1139,257515709381291294091886379016),(1149,101166680801332),(1156,572010485298741280),(1157,257506036793989633953746829320),(1158,1585320401456832537),(1162,11437373174605322436639),(1164,1002816059321899812604786917382),(1165,314470926228504788307146055712),(1166,226505905651744),(1168,309519164669266573278274854934),(1170,10330505466592283009046),(1174,716158662482231443),(1175,1585320400316342304),(1177,118757524578437),(1192,170437120548886),(1194,72845455265533977341075592),(1195,1720444884228038750),(1197,314470925933374897526839713823),(1198,61147023387114284788241597892563255342),(1200,1892478),(1204,2089303610390289922561633939619871),(1205,139101174472756),(1208,103366442295348),(1213,118760410390580),(1224,72846304040972138493051015),(1228,118210654576692),(1231,77380144655278989489987729),(1235,110510717673609),(1238,1823973793681547270),(1240,1396149973036507155),(1245,9445872508401712857260),(1251,1761382),(1254,108202661339699891323461673),(1256,1396163716931985415),(1257,1867901),(1258,1139516820878950452),(1261,8191327264457543114887),(1262,2064612),(1264,210015244132399),(1267,9408924951217557463185),(1270,124830076656737784900608025),(1271,6789117975588439728263),(1272,99135754491495030974652441),(1274,108312969494662),(1276,118210989957172),(1278,257506036793989630105254789128),(1281,9408979020801700782132),(1284,1819489987478298665),(1285,1148557009375043636),(1286,77378373745326066140176436),(1294,704566),(1295,10921224649951181832200),(1297,4685968444013859553312),(1298,1860056469454905366),(1299,235851754373152),(1300,15237582624166085640254),(1301,257515709381282286892631638024),(1302,70126220906301878401376392),(1303,1032278),(1304,106115154288692),(1310,257506036793998641153001570312),(1315,176475777458198),(1319,38386973832963681350451225),(1320,255035295425001063863829135382),(1324,4685968444013389520921),(1325,4685981958111478079520),(1334,7969898764533436194949),(1335,7969822190145161576595),(1336,436900846740176918),(1341,14093884491596093440062),(1347,1085494519158644788),(1348,4685981958661636341798),(1352,3579060197555785949209),(1353,436899197472735254),(1370,69825498456095),(1376,4685936917165254303785),(1380,12987016787982039588881),(1384,11806208974138932191257),(1385,968358592548855860),(1388,1135039063399170237),(1392,38387453493361538668937248),(1395,1049465172316979241),(1396,72846562295392469364818062),(1398,67405584369311056089612424),(1400,1585320400987365407),(1412,84672462872628),(1413,1860034479021023257),(1417,1540300898059345942),(1421,4685968447312595968073),(1426,1843324),(1429,131957302001805),(1430,4685909891719199383577),(1438,84628017435285879810891796),(1442,1396163716931960851),(1452,14563328024),(1454,38387564200851427920691238),(1456,3320765255821304053764),(1457,122113313990048935858929693),(1461,8560226109437798195345),(1465,1031424930250530868),(1468,37783101318059662709833774),(1471,129757943210021),(1477,1868001),(1479,1860043277261791305),(1482,14610393324560448962604),(1485,89464347903039054343864345),(1487,38387453493357689371549721),(1490,96718751479049957876768785),(1491,3579091724402780667936),(1493,180758892994059742028555821076),(1497,12618144960200965808201),(1498,14611406643272297840672),(1499,1842020078028251140),(1503,1585329197751574560),(1504,38386973864497125548875801),(1506,1860056472676524126),(1508,7121271975399778410631),(1516,4685909891718528106521),(1517,8892344059559316553780),(1524,631425893485965109304874926132),(1533,8560226109437932413063),(1534,77380144848943670346776751),(1540,34155954870289456265691158),(1542,122113314206227216470376477),(1543,10330505459994743455761),(1554,1499262),(1564,132506789404744),(1569,1265559328208117785),(1570,10330469431197724491796),(1571,154485075001366),(1575,4685909887870237409311),(1576,65287861012938631364616325),(1580,572010482681249823),(1583,4219246330294658315468693994274948),(1586,8301967182756440096913),(1588,572010484828733462),(1589,2072782),(1591,1819489987679600669),(1593,1860056471602651158),(1594,1860091655303389209),(1598,2576175538829759688598220207218732),(1600,96718677764131256136867865),(1601,99136086532888357612363801),(1605,140204712911007),(1609,15237474523478155927583),(1610,2089014),(1611,84628386433217748785111057),(1616,1843406),(1619,6490650874821122007319212233850909),(1632,31133308234798268361678855),(1636,11806479192864413949969),(1641,1616862092596879415),(1642,96718751551107551914565649),(1649,436899197473046560),(1655,855785096552194183),(1657,1860056472474886199),(1660,1265573624207843345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742549 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2cc0228a891021 0x16bc28d804d0fee 0x1e7c3ff85cb049e 0xc01080650b36) (w 0x146c05b800d004a 0x1c401801d100e 0x16f2006c803138e 0x7604f804b08a6)) (q (w 0x1f0c18f84eb096d 0x15543fb87e105f2 0x25840998b2d0e86 0x1754314811b003a) (w 0x1ffc00187fb101e 0x342a2853b0916 0x1c012802102be 0x1dc2aa8108803b))) (q (q (w 0x14242c3852d023e 0x1ffc26b85d302be 0x8400e8811004a 0x25840038003001a) (w 0x8400687fb101e 0x1c01287ff0006 0x1b643098cf2803b 0xecc099816b0fd2)) (q (w 0x7600e82e0808b 0x2f62022c1e90089 0x114c244404783d6 0xdb40ca833f0016) (w 0x18a432e8405062a 0x46c0998ca109ce 0x11c40383d90d3a 0x2a1c3a187e11096)))) (q (q (q (w 0x1f5c2ea80450fee 0x343fd880f003a 0xc01287ff00ee 0x1c36c88270042) (w 0x13ec16b899e8097 0x4cc0258c0f0f86 0x212c02388070d3a 0x1fdc54387430fc2)) (q (w 0x743eb85d5008a 0x1dc00687fb101e 0x8400180250ffe 0x11c403853d000e) (w 0x84006801d0fae 0xefc62184a8808b 0x203c0228960808f 0xc010800d0ff6))) (q (q (w 0x11600380250ffe 0xcf2021c1eb0085 0x2dfc485404b8ac6 0x12c14e82ef0c1e) (w 0x209c4118761005e 0x5ac51586d909a2 0x1dc26582490266 0x13645b84190ba6)) (q (w 0x17e4268849300fd 0x27440178b6080b3 0x11aa02ec8271046 0x1d1433a8b9b0c86) (w 0x16402e87a90df6 0x3e407e81a5034e 0x174c03b84cb0266 0x11ac268804a80b3))))) (q (q (q (q (w 0x208c3b0874b005e 0x1b6436f82ef104e 0x4cc02c8b3d13fa 0x174c03b84cb0492) (w 0x169c56c833080b3 0x106402680590446 0x201c29e8673116e 0x11440880650086)) (q (w 0x1ffc006801d0fae 0x1c0108003004a 0x1342d08330809b 0x11c3f084c705ae) (w 0x4cc49087f700ee 0x174c3cc85d10f86 0x14f436f86ff0e96 0x20440328043100e))) (q (q (w 0x3400e87d7008a 0x8400180250ffe 0xb8c0114059800e 0x88c11f890b0047) (w 0x14dc24580c70662 0x1fdc51584c705ae 0x248402388530fc2 0x1f5c02188070a7a)) (q (w 0x1e642e887c3003a 0x11440885d300ca 0x5ac36f86ff0e96 0x34099800300ee) (w 0x1c01287ff0042 0x1a1463e864680bb 0x17ec21984c50c26 0x1b6442185d311ce)))) (q (q (q (w 0x1dc0b586df0f32 0x12c17789fc80db 0x1b2428980fd003e 0x31c03684d108be) (w 0x17429b84f30916 0x1e6401785d10f86 0x209c41186ff0e96 0x166c0b586d90dbe)) (q (w 0x174c26582490266 0x11c3f0853d0ad2 0x194021880700ee 0x743eb80451022) (w 0xc01287ff001a 0x5a2025c0070042 0x1b8c3ce89d103aa 0x1d1c46887490e52))) (q (q (w 0x1dc26581330e9e 0x1e54323405d8ba6 0x1cfc21085f90cea 0x3e407e81a70d52) (w 0xbc389895c80db 0x1b7c41188430f32 0x184c0368b3d0db2 0x13cc24580c7098a)) (q (w 0x27c421984390a6e 0x132c12481331906 0x1f0c2b485d300ee 0x1d8c297406d83ce) (w 0x3f40d18103005e 0x8c0a2406f81f2 0x1c111823f0b3e 0x183c15680e28047)))))) (q (q (q (q (q (w 0x31c01185ab0946 0x16437f85370916 0x13440378b3d0dbe 0x1f0c02e806d098e) (w 0x14f4026804b03ce 0x174c26586730b36 0x10c42988070fc2 0x20444908077008e)) (q (w 0x1f5c0018065008a 0x343ff8133003a 0x8e0038021004a 0x2de432386810a1d) (w 0x132c124833d0776 0x4cc01785d300ee 0x1244a881cc805f 0x15a401784c701be))) (q (q (w 0x17443e180bf0a7a 0x208c37f874b0f32 0x2c36c86df104e 0x3dc0878121167a) (w 0x10c40388530046 0x174c03b80470fc2 0x19402288111242 0x4cc00e87d70006)) (q (w 0x84012800d0ffe 0x63c001401d800e 0x84012800d0ffe 0xe003801d102a) (w 0xa1c06d82a919dd 0x3600382610692 0x1e6c67783030509 0x9840c88257078e)))) (q (q (q (w 0x24b4088401d800e 0x3a405487d70f86 0x203c01287ff0aaa 0x11a45b9814b0cde) (w 0x205405c87e10696 0x19c4401838d06de 0x1fdc062887d0cd6 0x1c00187f300a2)) (q (w 0x8413388068043 0xdbc1a580b90fc2 0x1fdc0628815071a 0x19ac338880300a2) (w 0x1f3400187f310fa 0xaa424f4021800e 0x2044062827d05fe 0x742df83110fee))) (q (q (w 0xdbc0058437001a 0x64402b80a11006 0x1ffc12b83490ce2 0x1fcc337880f004a) (w 0x3600380210006 0x30200ec0031439 0x19041eb815b061a 0x7f408f802b125a)) (q (w 0x160c30987d7024a 0x155458d818507a6 0x207c3f080c50b96 0x1fcc337880f086e) (w 0x3403b801d0006 0x1c01080250ffe 0x20540018c948047 0x2edc47340238046))))) (q (q (q (q (w 0xbdc0db84d70036 0x23c24180231022 0x172c03b8ce3059e 0x7421b8021001a) (w 0x19bc40780250ffe 0x1c00187f3018a 0x122a011c2e10037 0x244664402b8332)) (q (w 0xaa017c5cb05ea 0x15a410481c918ca 0x20c424786748057 0x1b6c2af855d09be) (w 0x10e0b583d311ce 0xae1eb802b0535 0xcc415a80c71941 0x185c015823f062e))) (q (q (w 0x13ec00187f30a7a 0xf2a015c0070412 0x2ecc2538015083a 0x208c449874b0d6a) (w 0x1b6436f83ad1412 0x5b44198bab0ece 0x4a4098802b01ee 0xbc3e18043024a)) (q (w 0x1f8401187d70706 0x1dc032859b0fd6 0x10dc010800d0b96 0x203c01287ff003a) (w 0xc3f980c50cde 0x1c31f801b100e 0x5600187f3184a 0x1cd464080230fad)))) (q (q (q (w 0x5440882f704a2 0x342e580650b36 0x1fcc337880f0ffe 0x84012801d0006) (w 0x1d44704015800e 0x338c0478cc10d06 0x1dc0f585550992 0x2aa00dc4370b96)) (q (w 0xf645ed87e103a2 0x22011c007068e 0x1234364801f143e 0x1f841e589f1029e) (w 0x15742b086fb0e8a 0x204445584cb04de 0x166c00d88070046 0x8400685cb00ee))) (q (q (w 0x943ff801d086e 0x28c43eb866f101e 0x543fb83470142 0x309400380030fe6) (w 0x1dca001c0030fe6 0x11c2004c7c5032e 0xcaa006c00b0116 0x18406d825d1176)) (q (w 0x97c45d4015800e 0x34045811701b6 0x1c08380150016 0x7c409a8b62801b) (w 0x1f8200ac73b0ef6 0x7d40ef87c313ce 0x7667c8c968037 0xd1a00fc007065d))))))) (q (q (q (q (q (q (w 0x1c1994021800e 0x96003810e8047 0xe4a015c0070241 0x1c4b5402f800e) (w 0x11600383a28087 0x1e6a023c00710f9 0x1c4bd4049800e 0x13600389988097)) (q (w 0xaba02bc00711f5 0x1c45d4059800e 0x19600387a680bb 0x282a036c00713a9) (w 0x1c506406f800e 0x1d6003884880e7 0x1e5a03bc0070459 0x1c5014079800e))) (q (q (w 0x21e0038ad280ff 0x2c22013c007004d 0x1c4fc408b800e 0x2460038276811f) (w 0x2fa204dc0070225 0x1c4b8409d800e 0x2860038880813f 0xc8a051c0071105)) (q (w 0x1c12c40a9800e 0x2be00382d28157 0x1262059c00702dd 0x1c14540b5800e) (w 0x2e60038a30816f 0xd2a05ec007111d 0x1c3f740bf800e 0x31e00383968183)))) (q (q (q (w 0x142065c00704d9 0x1c1a84051800e 0x34e003832881a3 0x31206bc0070471) (w 0x1c1a440c5800e 0x36e003823481b3 0x45a06fc0070719 0x1c1c540e3800e)) (q (w 0x3ae003849a81d3 0x1092076c00705b9 0x1c1d040ef800e 0x1e00384b081eb) (w 0x29b409f8a6f0015 0x1fec3ff40f982e6 0xa5439741039006 0x2184110826b05a2))) (q (q (w 0x2ba040c7530102 0x67414b8369048a 0x202043c003010e 0x2c0a684510982) (w 0x11c04784e3010e 0x13ac0654007800e 0x131c62787f28103 0x21c06580a6810f)) (q (w 0x1f8400185af15ce 0x31ac0038273006a 0x11c02680d10a72 0xd600185af09da) (w 0x88431884eb08f1 0x17401786790cf6 0x9cc49980e30306 0xc63580470112))))) (q (q (q (q (w 0x60c2758220805f 0x2b9c0bc89330196 0x31ac017800704e6 0x1e00180470a72) (w 0x1fdc55a80030fb9 0x21e2a3802f9026 0x1f7a01ac51f0069 0x22633684ed01e6)) (q (w 0x22407a8c590fb1 0x21c01784ed006a 0x19b400340358f9a 0x1f3428f802f0a8e) (w 0x201c4018811006a 0x1f8c20d87f4800f 0xd600189d2805f 0x21e3f983990fc1))) (q (q (w 0x1c04382070fe1 0x276c0054007900e 0x9ca043c08f0a3a 0x147c0a48033004e) (w 0x9e0018047009a 0x1f0c3908c5104e5 0x203c4618731174a 0x52401380d10cda)) (q (w 0x1f341d98b59008e 0xda019c0030fe6 0x80409f80b101ae 0x3e40bf80ed03f6) (w 0x14a404b823109d2 0xcc4014037808e 0x15dc04340338fee 0x960a38543004a)))) (q (q (q (w 0x21e001880b0b16 0x24640b580010f69 0x278463780850e12 0xa8439486e31362) (w 0xecc1f783731182 0x4d44f08c6e8003 0xfbc46080010efe 0xaf2000c3b303ee)) (q (w 0x3f4637858d0af6 0x1dec07f8135125e 0x43de87bb0e52 0x21c3ff810d0fae) (w 0x7dc1f788c1006a 0x16045da40018766 0x1dec07f892f01fa 0x1b744d880cf010b))) (q (q (w 0x1cc439a8739104e 0x21c3ff80350002 0x7dc03b87f30766 0x200c00180070066) (w 0x2a000c8070fee 0x7a003c0a100f2 0x2015c02b01ae 0x17400340018ce2)) (q (w 0xd14019c25b04c2 0x1e606c80eb07ae 0x10aa000c0011005 0x6cc0bc408981a2) (w 0x6cc23740b182fa 0x5340a181790016 0x34428f80470162 0x50c4fa801e8163)))))) (q (q (q (q (q (w 0x2c40138089029a 0x1f34026804701a2 0x7c40e89c6803f 0xc40587f316b2) (w 0x6f425682fc803f 0x1ef439486f106c2 0x185453d895b19a6 0xecc405880f0476)) (q (w 0x1984017404d8006 0x13418d8a2d1072 0x202c3ff851d012a 0xbcc66a87c300ee) (w 0x2b441b781f71182 0x4ac2ad8a250e62 0xbe00187e10fe6 0x1f8401784d70a61))) (q (q (w 0x4d2017c7f30766 0x7dc60683cf1032 0x1b744d88084809b 0x1cc439a8739104e) (w 0x1ddc0978722810b 0x30341758135009a 0x7dc1d980851182 0x1f5c2a3858a809b)) (q (w 0xbc04387ff009a 0x1a943f9880b003e 0xc000867f0c7e 0x19c43fb88071006) (w 0x217403440019006 0x2bb4635401f8b22 0x19c28c81790a0a 0x34c02180a1110e)))) (q (q (q (w 0x36c142402f811e 0x1032026c0d30456 0xa6c01d8303043e 0x1440bc836d0a0a) (w 0x2c0178053009a 0x14e40cd8067011e 0x9406980430142 0xc3c34c80e8804b)) (q (w 0x36c425403b8086 0x8a026c0fb0076 0x284051800b01ae 0x1a600189dc80cf) (w 0x163c4078a290ee5 0x1004146830b0636 0x34c02189bb0806 0x21600188110752))) (q (q (w 0x1cba043c54700d1 0x31ac2a1853909d6 0x19c403382b100f6 0xec18780d30086) (w 0x134055821f009a 0x1ee06980510cfe 0xac4029804f0109 0x150c0418025005e)) (q (w 0x1f5c0f5867f0a3a 0x19c403855b00f6 0x1443e6804301a6 0x2f02012c7e10ce2) (w 0xefc01287ff09ae 0x1443e686710fe6 0x1f842ad807b1022 0x3740bc4025900e))))) (q (q (q (q (w 0x200c01280d30086 0x1dc043800100d2 0x402888070f9a 0xc40540018006) (w 0xbe06887cc804b 0x31a2005c44b0015 0x1f5c0f887e1026e 0x43fb802f017a)) (q (w 0x255402e8066809f 0x1f0c020820113de 0x1dcc2c8803f098e 0x13c01b87ff171e) (w 0x2f43eb87f703e2 0x40178555008e 0x198440987cd0006 0x1fda01bc811004a))) (q (q (w 0xde0008037116a 0xfe266805d013d 0x16f43c584a508a9 0xaec12f862b05e2) (w 0x17400f8ae110da 0x19c3ff84d906de 0x10403080970f86 0x7c41d98319007e)) (q (w 0x2f43eb87f7101e 0xbc01b85550a12 0x204c3e680030002 0x7e01286611022) (w 0x1fdc1d981f71211 0x400f80378aaa 0xedc451884e803f 0x19bc3f08089101e)))) (q (q (q (w 0x37c0a5836f00f2 0x1fcc04d80c501de 0x204c3fb87cd008e 0xd400f80010aaa) (w 0xce06c8032807f 0x13e3f0812d18d1 0x43fb81f700f2 0x14c40b891c80a7)) (q (w 0xac3fb81f70aaa 0x204c3f9800101b2 0xc4e9803f003e 0x29c14a8244803f) (w 0x138c5fd80cb04d2 0x1d463580a50892 0x203c61c802b8006 0xcd422e85291582))) (q (q (w 0x1ef400a87ba807f 0x1ffc2a387d710e2 0x11c4088555007e 0x49453840158002) (w 0x204635403f811a 0x16bc0728ae70f86 0x1aec00187ff01be 0x2a402b8245007e)) (q (w 0x543f980bf018a 0x20443fb87cd008e 0x400f85551026 0xdfc5d340158006) (w 0xfe0fb855505da 0x231c51183731729 0xfc2aa835b03ee 0xed41d6870880a7)))))))) (q (q (q (q (q (q (q (w 0x1f5c1ad803f00a6 0x435d85550a8e 0xdc3fb88130fe6 0xd400f8001002a) (w 0x31cc3b9890c802b 0x155440985470fae 0x7e02887cd0266 0x31ac282850107d1)) (q (w 0x1b40398007043e 0x10c34c80ab016a 0x1fcc01080b91026 0x540288811003e) (w 0x7ac02740378002 0x2f440887d7009a 0x1443e680d31026 0x1b6463a899e807f))) (q (q (w 0x7ac17c89250f86 0x151c3eb87ff0fc2 0x155440980430d32 0x1443e687430266) (w 0x1cc0e8804e809b 0x10c34c875d016a 0x1343f980211026 0x1f3401b803f1022)) (q (w 0x274c000801500a2 0x62442b40158006 0x1f840de81bb0176 0x17b425c87c30182) (w 0x1bc43c187990526 0x94c3de87b70f72 0x18545ae8a7b04aa 0x7c41d985550b82)))) (q (q (q (w 0x2dac211848a806f 0x4fc1108063145a 0x203c18d800d01ae 0x60c0bf8125006e) (w 0xcd43ff8851012e 0x1f3402380250fee 0x2f43eb80150a72 0x360008813005e)) (q (w 0x7c400684d70185 0x204c01780bd0fae 0x43fb80150aaa 0x293c48d8b9e801b) (w 0x54000855503ee 0x7c4448402f8766 0x204c00685470fae 0x42aa87f7005e))) (q (q (w 0x31452d400d802a 0x1fcc3fb80150d76 0x3601a8001001a 0x255c3db87631625) (w 0x2962017c1330aaa 0xde18d84130c26 0x203c01b88990ffd 0x19c2aa8133005e)) (q (w 0x2f43eb81eb0086 0x4b4377402f81a6 0x1b45e480f70fc2 0x7ac01787f30066) (w 0x10c05e80670fae 0x5400087cd1026 0xbe00680d300a2 0x7e000801f0019))))) (q (q (q (q (w 0x1f423d850308fd 0x2b242c887c3098e 0x2f141ab84330ee6 0x18fc2aa85af0202) (w 0x203c16187ff0006 0x1c3eb81eb0cde 0x2e4409804300da 0x9400f87f30042)) (q (w 0x14400a80010f9a 0xc4e9802f001a 0x943308b25100e 0x5f405982728003) (w 0x11c102818301f2 0x2ff2003c0030a4e 0xc0248407056e 0x5604887f6801b))) (q (q (w 0x1f3a00fc1591005 0x406887c90cd2 0xbe0008a2e8043 0x60c110831d0681) (w 0xb1c11880970a52 0x1a4440382650aae 0x1f8429f8137017a 0x1fcc0688047102a)) (q (w 0xbc28487cd1022 0x4409802507ce 0xde068809e8067 0x121427280c918bd) (w 0x174022830518d6 0x224110815d006e 0x1ffc42880970306 0x14241f388070052)))) (q (q (q (w 0x2f401787e1008e 0x1f343f9853f01a2 0x1f32014c8130066 0x860108803004e) (w 0x440a8c8b0139 0x5fc164813e804f 0x11c06880970a52 0x90c016813e8067)) (q (w 0x80402080cd0aea 0x1c17182fb0f86 0x3440238027017a 0x412016c0030066) (w 0x17401683f509ae 0x1ffc2f4803706de 0x7c401388110066 0x1c05e88070fae))) (q (q (w 0x843e680d1008e 0xc40985af0052 0x1bc4068c6a800f 0xec454840218d22) (w 0x843f080f1004f 0x64a014c001102a 0x303465389ad09a6 0x4404c402d83ee)) (q (w 0x1ce436e877b188a 0x33c549802d0e6a 0x4cc0fb8c09087e 0x204c01488110b82) (w 0x9401780070fe6 0x94330881301e2 0x40aa8001184a 0x1f84010858a800f)))))) (q (q (q (q (q (w 0x1ca4371803c8023 0xa6099877f0e76 0x1dcc01483af1615 0x2052019c1f70b1a) (w 0x10c03240378002 0x1fdc06988631026 0x19840008003000e 0x1fc01d403d9016)) (q (w 0x1c3fb881100d2 0x18fc01e4007806e 0x2bc2003c003000e 0x1f8448a87270ef6) (w 0x200c40887f70042 0x19a44038091049e 0xaa01dc0071026 0x1ffc40780470bb6))) (q (q (w 0xec40887cd10a2 0x1fcc00380371026 0xee02f86b48057 0xc2015c0350055) (w 0xec44b44031818e 0x19ac015403d800e 0xb54262402b806e 0x12c308846d0cb6)) (q (w 0x3c31688cb07c2 0x14434a8039054e 0x14f4245856f09c2 0x14fc00180070a6e) (w 0x1fe43ff88110cd6 0x1f3401b802b0b0e 0x1c00180768057 0x202c0138010807f)))) (q (q (q (w 0xc0158037007e 0xc7c05682168023 0x5ac3e1805b0426 0x31c00d8133192e) (w 0x324c39e401b800e 0xc43f0801b0db2 0x93c004401b800e 0x199c010880f0fc2)) (q (w 0x57c01a80071026 0xac01b87f70036 0x1fcc015803f0022 0xdc33588071022) (w 0x22c03a800a8013 0x7040e181bf15d2 0x15cc650800f0c5a 0x2e34a84950a4a))) (q (q (w 0x466508059001d 0x1f436c899113d9 0x4407b80a303ba 0x2c3f0821d0762) (w 0x150400f87f30a7e 0x57c34a849506a6 0x2429280370056 0x2e408800707ce)) (q (w 0xffc32d82b30045 0x18b400683c907f6 0x13dc29e8ca1001e 0x1c2006c695092a) (w 0x93c00680f7188e 0x199c10d880f0f86 0x2c943fb81330ce6 0x1a5424a87f310a6))))) (q (q (q (q (w 0xac00588111006 0x240ac8587006e 0x1ffc01b866b000e 0x1f84367802e8013) (w 0x200a005c8070fe6 0x19a440387f300aa 0x400380211026 0x2c01088130f96)) (q (w 0x19ac00180370012 0x9c3f0400b806e 0xc00380770fe6 0x1a2005c00b100e) (w 0x19ac01b800b0042 0x1cf2005c015006e 0x1424006c7f30206 0x201c01f845d000e))) (q (q (w 0x19ac01b80090016 0xfaa005c811006e 0xec43eb8383148e 0x74410882f5026e) (w 0x1fcc40987c30fc2 0xe400c853f02a2 0x3543e680070a4e 0xda005c00b006e)) (q (w 0x54005800f8cd6 0x1fcc081880e8017 0x19a4333800708ba 0x3c0058009006e) (w 0x1409f40099022 0x2e0f2803c800b 0xf7c13d80130075 0x1ca43818c0d168a)))) (q (q (q (w 0x1c12782f70e76 0x24c002889e8023 0x1dfc0cf4005808e 0x7c400287c30022) (w 0x2c3f085470fae 0xbdc31f880f06ae 0x199c00180070b9e 0x1f34401880700d2)) (q (w 0x21443ff86690fe6 0x1d52002c0370012 0x209c4118bbf002e 0xebc03587310052) (w 0x10fc5288a3d005a 0xcc2a9873d049e 0x204c05e87d71526 0x57c17b83e706a6))) (q (q (w 0x1c03b813303ee 0x2401b80350006 0x173c0034005800a 0xd4592400b8006) (w 0xc03b81148023 0x1fca009c001000e 0x201c004800b000a 0x274c59280370cd6)) (q (w 0x289c3c340058006 0x1cf400384d7139a 0x942a387d703e2 0x201c01b80d50fe6) (w 0x3c40980050012 0x16008800313a6 0xfec032400b802a 0x39c26084c30d1e))))))) (q (q (w 0x1f0c03189a701c2 0xacc15680af003a 0x2dc41c89bb1656 0x218c40985390086) (w 0x1fcc40a88070ffe 0x2431f80130fee 0x1c001800b000a 0x274c0008c250002)) (q (w 0x3440a40058006 0x117400580130a12 0x30940008007000a 0x18b8b0002) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h58 h59 h60 h64 h106 h110 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2742549 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4124,(R u1 Z3 1),(R u1 Z3 1)⟩,Z808,Z1641,(R Z2778 u53 53)⟩,⟨Z176,Z1027,Z1870,Z3231⟩,⟨Z473,Z1206,(R u110 (R u106 Z2156 106) 110),Z3514⟩,⟨Z616,Z1515,Z2429,Z3784⟩⟩,⟨⟨Z61,Z827,(R (R Z1737 u33 33) u42 42),Z2824⟩,⟨Z258,(R u21 Z1078 21),(R u110 (R u101 Z1940 101) 110),(R Z3312 u124 124)⟩,⟨(R u106 Z505 106),Z1229,Z2254,Z3572⟩,⟨Z671,Z1543,Z2583,Z3854⟩⟩,⟨⟨(R u1 Z101 1),Z929,(R Z1787 u33 33),Z2869⟩,⟨Z332,(R u21 Z1133 21),(R u101 Z1999 101),Z3335⟩,⟨Z541,(R (R Z1366 u28 28) u59 59),(R u110 (R u106 Z2368 106) 110),Z3635⟩,⟨Z756,Z1573,Z2648,Z3897⟩⟩,⟨⟨Z149,Z970,Z1837,(R u58 (R u57 Z2951 57) 58)⟩,⟨Z402,Z1180,Z2042,Z3437⟩,⟨Z567,(R u21 Z1449 21),Z2401,Z3716⟩,⟨Z785,Z1600,Z2685,(R (R Z3978 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4140,(R u65 Z25 65),(R u65 Z25 65)⟩,Z812,Z1647,Z2794⟩,⟨Z180,Z1038,(R u101 Z1895 101),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u106 Z489 106),Z1216,Z2170,Z3521⟩,⟨Z622,Z1520,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3792⟩⟩,⟨⟨(R u65 Z65 65),Z897,(R u106 Z1753 106),Z2838⟩,⟨Z284,(R u85 Z1104 85),(R u37 Z1961 37),Z3317⟩,⟨Z516,Z1328,(R u106 Z2264 106),Z3579⟩,⟨Z688,Z1553,(R (R Z2591 u113 113) u122 122),Z3873⟩⟩,⟨⟨(R u65 Z116 65),Z941,Z1797,(R Z2881 u64 64)⟩,⟨Z336,(R u21 Z1143 21),Z2016,Z3347⟩,⟨Z545,Z1422,(R u110 Z2379 110),Z3654⟩,⟨Z773,Z1583,Z2654,Z3930⟩⟩,⟨⟨Z154,(R Z983 u81 81),(R Z1843 u44 44),(R u123 (R u121 Z3037 121) 123)⟩,⟨Z406,Z1190,Z2046,Z3454⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1481 85),Z2412,Z3724⟩,⟨Z789,Z1608,(R Z2694 u124 124),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4162 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,Z816,Z1655,(R Z2804 u117 117)⟩,⟨Z184,(R u21 Z1044 21),(R u37 Z1911 37),Z3292⟩,⟨Z496,Z1221,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3540⟩,⟨Z648,Z1532,(R (R Z2460 u44 44) u64 64),Z3825⟩⟩,⟨⟨(R u65 Z69 65),(R Z906 u17 17),(R Z1761 u97 97),Z2842⟩,⟨(R Z297 u69 69),(R u85 Z1108 85),(R u101 Z1985 101),Z3322⟩,⟨Z521,(R (R Z1339 u89 89) u122 122),(R u110 (R u101 Z2304 101) 110),Z3614⟩,⟨(R u110 Z707 110),Z1559,Z2600,Z3879⟩⟩,⟨⟨(R u65 Z127 65),Z946,Z1809,Z2900⟩,⟨(R Z352 u69 69),(R u85 Z1156 85),Z2023,Z3399⟩,⟨Z551,Z1428,Z2386,Z3661⟩,⟨Z777,Z1587,Z2663,Z3940⟩⟩,⟨⟨Z158,Z989,Z1861,(R u123 (R u121 Z3041 121) 123)⟩,⟨(R u65 Z434 65),Z1196,Z2050,Z3467⟩,⟨Z599,Z1501,Z2417,Z3756⟩,⟨Z793,(R Z1630 u64 64),Z2753,Z4050⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z822,Z1712,Z2813⟩,⟨Z188,(R u85 Z1066 85),(R u101 Z1935 101),Z3305⟩,⟨(R u106 Z500 106),Z1225,(R Z2218 u105 105),Z3564⟩,⟨Z660,Z1539,Z2486,Z3829⟩⟩,⟨⟨Z88,Z923,Z1774,(R Z2855 u117 117)⟩,⟨Z309,(R u85 Z1112 85),(R u101 Z1995 101),Z3327⟩,⟨Z532,(R (R Z1362 u25 25) u28 28),(R u110 (R u106 Z2361 106) 110),Z3618⟩,⟨Z718,Z1565,(R (R Z2618 u49 49) u59 59),Z3884⟩⟩,⟨⟨Z139,(R Z962 u17 17),(R Z1815 u97 97),Z2908⟩,⟨Z379,(R u85 Z1166 85),Z2029,Z3432⟩,⟨Z559,Z1437,Z2390,Z3670⟩,⟨Z781,Z1595,Z2677,Z3966⟩⟩,⟨⟨Z172,(R Z1013 u28 28),Z1866,(R u110 Z3200 110)⟩,⟨Z460,Z1201,Z2056,Z3505⟩,⟨Z612,Z1511,Z2424,Z3761⟩,⟨Z797,Z1637,Z2767,Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z4130 u60 60) u124 124),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z809,Z1642,Z2790⟩,⟨Z177,Z1029,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z476,Z1213,(R u106 Z2158 106),Z3515⟩,⟨Z617,Z1516,Z2430,Z3787⟩⟩,⟨⟨(R u65 Z62 65),Z883,(R u106 Z1749 106),(R Z2829 u53 53)⟩,⟨Z261,(R u21 Z1080 21),(R u101 Z1941 101),(R Z3313 u124 124)⟩,⟨Z506,Z1288,Z2258,Z3575⟩,⟨Z672,Z1544,Z2586,Z3861⟩⟩,⟨⟨(R u1 Z102 1),(R Z930 u81 81),(R Z1788 u33 33),Z2875⟩,⟨Z333,(R u21 Z1140 21),(R u101 Z2000 101),Z3337⟩,⟨Z542,(R (R Z1367 u25 25) u59 59),(R u110 (R u106 Z2372 106) 110),Z3645⟩,⟨Z758,Z1577,Z2650,(R (R Z3915 u60 60) u124 124)⟩⟩,⟨⟨Z150,Z972,(R Z1839 u44 44),(R u58 (R u57 Z2953 57) 58)⟩,⟨Z403,Z1182,Z2043,Z3439⟩,⟨(R Z586 u28 28),(R u21 Z1461 21),Z2406,Z3719⟩,⟨Z786,Z1601,Z2686,Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z4145 u60 60) u124 124),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z813,Z1650,Z2797⟩,⟨Z181,Z1039,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3237 u59 59) u61 61)⟩,⟨Z491,Z1217,Z2188,Z3522⟩,⟨Z625,Z1527,(R (R Z2457 u44 44) u46 46),Z3816⟩⟩,⟨⟨(R u65 Z66 65),Z898,Z1754,Z2839⟩,⟨Z285,(R u85 Z1105 85),(R u37 Z1969 37),Z3318⟩,⟨Z518,(R (R Z1336 u89 89) u122 122),Z2267,Z3591⟩,⟨(R Z694 u46 46),Z1554,(R (R Z2592 u113 113) u122 122),Z3874⟩⟩,⟨⟨(R u65 Z117 65),Z943,Z1798,(R Z2883 u64 64)⟩,⟨Z343,(R u21 Z1144 21),Z2017,Z3380⟩,⟨Z546,Z1423,Z2382,Z3656⟩,⟨Z774,Z1584,Z2657,Z3932⟩⟩,⟨⟨Z155,(R Z984 u81 81),(R Z1844 u44 44),(R u123 (R u121 Z3038 121) 123)⟩,⟨(R u1 Z408 1),Z1191,Z2047,Z3456⟩,⟨(R (R Z590 u28 28) u44 44),(R u85 Z1487 85),Z2413,Z3733⟩,⟨Z790,(R Z1627 u28 28),(R Z2695 u124 124),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4165 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,Z817,Z1656,Z2806⟩,⟨Z185,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1931 u46 46),Z3294⟩,⟨Z497,Z1222,(R (R Z2195 u44 44) u59 59),Z3545⟩,⟨Z650,Z1533,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3826⟩⟩,⟨⟨(R u65 Z70 65),(R Z908 u17 17),Z1765,Z2849⟩,⟨(R Z298 u69 69),(R u85 Z1109 85),(R u101 Z1986 101),Z3323⟩,⟨Z522,(R Z1340 u122 122),(R u110 (R u101 Z2311 101) 110),Z3615⟩,⟨(R u110 Z713 110),Z1560,Z2613,Z3880⟩⟩,⟨⟨(R u65 Z128 65),Z954,Z1810,Z2902⟩,⟨Z353,(R u85 Z1157 85),Z2025,Z3417⟩,⟨Z555,Z1431,Z2387,Z3663⟩,⟨Z778,Z1588,Z2666,Z3944⟩⟩,⟨⟨Z159,Z995,Z1862,Z3158⟩,⟨(R u65 Z437 65),Z1197,Z2052,Z3488⟩,⟨Z600,Z1503,Z2418,Z3758⟩,⟨Z794,(R (R Z1631 u28 28) u64 64),Z2764,(R (R Z4062 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z823,Z1724,Z2814⟩,⟨Z189,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u110 (R u101 Z1936 101) 110),Z3306⟩,⟨(R u106 Z501 106),Z1226,(R u106 Z2250 106),Z3566⟩,⟨(R Z666 u69 69),Z1540,Z2541,Z3830⟩⟩,⟨⟨(R u1 Z90 1),Z924,Z1775,(R Z2856 u117 117)⟩,⟨(R Z323 u5 5),Z1129,(R u101 Z1996 101),Z3328⟩,⟨Z534,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u110 (R u106 Z2362 106) 110),Z3619⟩,⟨Z747,Z1566,(R Z2619 u59 59),Z3885⟩⟩,⟨⟨Z141,Z967,(R Z1817 u97 97),Z2909⟩,⟨Z391,(R u85 Z1167 85),Z2030,Z3433⟩,⟨Z562,(R Z1444 u124 124),Z2392,Z3677⟩,⟨Z782,Z1596,Z2679,Z3971⟩⟩,⟨⟨Z173,(R Z1014 u28 28),Z1867,(R u110 Z3204 110)⟩,⟨Z465,Z1202,Z2057,Z3508⟩,⟨Z613,Z1512,Z2425,Z3762⟩,⟨Z804,Z1638,Z2768,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4132,(R u65 Z19 65),(R u65 Z19 65)⟩,Z810,Z1643,Z2791⟩,⟨Z178,Z1036,(R u101 Z1889 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R Z484 u42 42),Z1214,(R u110 (R u106 Z2161 106) 110),Z3517⟩,⟨Z618,Z1517,Z2432,Z3789⟩⟩,⟨⟨(R u65 Z63 65),Z894,Z1750,(R Z2830 u53 53)⟩,⟨Z262,(R u21 Z1085 21),Z1958,(R Z3315 u124 124)⟩,⟨Z512,(R (R Z1309 u25 25) u28 28),(R u106 Z2260 106),Z3577⟩,⟨Z682,Z1545,(R (R Z2588 u113 113) u122 122),Z3866⟩⟩,⟨⟨(R u1 Z104 1),(R Z932 u81 81),(R Z1791 u33 33),Z2878⟩,⟨Z334,(R u21 Z1141 21),Z2009,Z3339⟩,⟨Z543,(R Z1388 u89 89),(R u110 (R u106 Z2373 106) 110),Z3652⟩,⟨Z771,Z1580,Z2651,Z3918⟩⟩,⟨⟨Z151,Z979,(R Z1840 u44 44),(R u58 (R u57 Z2955 57) 58)⟩,⟨Z404,Z1187,Z2044,Z3451⟩,⟨(R Z587 u44 44),(R (R Z1470 u25 25) u61 61),Z2409,Z3721⟩,⟨Z787,Z1605,Z2689,Z3980⟩⟩⟩,⟨⟨⟨⟨Z35,Z4150,Z35,Z35⟩,Z814,Z1653,(R Z2802 u117 117)⟩,⟨Z182,Z1040,(R u37 Z1906 37),Z3246⟩,⟨(R u106 Z492 106),Z1218,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3524⟩,⟨Z645,Z1529,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3820⟩⟩,⟨⟨(R u65 Z67 65),Z899,(R u106 Z1755 106),Z2840⟩,⟨Z287,(R u85 Z1106 85),(R u37 Z1971 37),Z3319⟩,⟨Z519,(R (R Z1337 u89 89) u122 122),(R Z2274 u124 124),Z3610⟩,⟨(R Z697 u46 46),Z1557,(R Z2593 u122 122),Z3875⟩⟩,⟨⟨(R u65 Z118 65),Z944,Z1800,(R Z2884 u64 64)⟩,⟨Z344,(R u21 Z1145 21),Z2019,Z3384⟩,⟨Z547,Z1425,Z2383,Z3658⟩,⟨Z775,Z1585,Z2659,(R (R Z3937 u60 60) u124 124)⟩⟩,⟨⟨Z156,(R Z986 u81 81),Z1847,(R u123 (R u121 Z3039 121) 123)⟩,⟨(R u1 Z411 1),Z1193,Z2048,Z3458⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z1496 u89 89) u125 125),Z2415,Z3737⟩,⟨Z791,(R (R Z1628 u28 28) u64 64),(R Z2697 u124 124),(R (R Z4031 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4166 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,Z820,Z1657,Z2811⟩,⟨Z186,(R u85 Z1060 85),(R u110 (R u101 Z1933 101) 110),Z3298⟩,⟨(R u106 Z498 106),Z1223,(R (R Z2196 u41 41) u59 59),Z3546⟩,⟨Z656,Z1537,(R u110 Z2464 110),Z3827⟩⟩,⟨⟨(R u65 Z71 65),Z920,Z1770,Z2851⟩,⟨Z305,(R u85 Z1110 85),(R u101 Z1987 101),Z3325⟩,⟨Z528,Z1341,(R u101 Z2317 101),Z3616⟩,⟨(R u110 Z715 110),Z1562,(R (R Z2615 u49 49) u59 59),Z3881⟩⟩,⟨⟨(R u65 Z129 65),Z956,(R Z1813 u97 97),Z2906⟩,⟨Z375,(R u85 Z1158 85),Z2026,Z3427⟩,⟨Z556,Z1432,Z2388,Z3665⟩,⟨Z779,Z1589,Z2674,Z3946⟩⟩,⟨⟨Z160,(R Z1010 u28 28),Z1864,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨(R (R Z455 u89 89) u105 105),Z1199,Z2053,Z3491⟩,⟨Z605,Z1504,Z2420,Z3759⟩,⟨Z795,(R (R Z1632 u28 28) u64 64),Z2765,Z4063⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z824,Z1725,Z2815⟩,⟨Z190,Z1076,(R u101 Z1937 101),Z3310⟩,⟨(R u106 Z503 106),Z1227,(R u106 Z2251 106),Z3569⟩,⟨(R Z668 u69 69),Z1541,Z2560,Z3831⟩⟩,⟨⟨(R u1 Z91 1),Z925,Z1782,(R Z2858 u117 117)⟩,⟨(R Z326 u5 5),(R u21 Z1130 21),(R u101 Z1997 101),Z3330⟩,⟨Z538,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u110 (R u106 Z2366 106) 110),Z3620⟩,⟨Z749,Z1571,(R Z2643 u113 113),Z3886⟩⟩,⟨⟨Z146,Z968,Z1818,Z2910⟩,⟨Z400,(R u85 Z1169 85),Z2031,Z3434⟩,⟨Z564,(R Z1445 u124 124),Z2394,Z3680⟩,⟨Z783,Z1598,Z2680,Z3973⟩⟩,⟨⟨Z174,(R Z1015 u28 28),Z1868,(R (R Z3206 u122 122) u125 125)⟩,⟨Z470,Z1203,Z2058,Z3510⟩,⟨Z614,Z1513,Z2426,Z3763⟩,⟨Z805,Z1639,Z2769,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4138 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,Z811,Z1646,Z2792⟩,⟨Z179,Z1037,(R u101 Z1891 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z488,Z1215,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3519⟩,⟨Z621,Z1519,Z2435,Z3791⟩⟩,⟨⟨(R u65 Z64 65),Z896,(R u106 Z1752 106),(R Z2832 u53 53)⟩,⟨(R Z270 u5 5),(R u85 Z1103 85),(R u37 Z1959 37),(R Z3316 u124 124)⟩,⟨Z515,Z1325,(R u106 Z2262 106),Z3578⟩,⟨Z683,Z1550,(R (R Z2589 u113 113) u122 122),Z3868⟩⟩,⟨⟨Z113,Z936,Z1796,(R Z2880 u64 64)⟩,⟨Z335,(R u21 Z1142 21),Z2011,Z3341⟩,⟨Z544,Z1421,(R u110 (R u106 Z2374 106) 110),Z3653⟩,⟨Z772,Z1582,Z2653,Z3924⟩⟩,⟨⟨Z152,Z981,(R Z1842 u44 44),(R u123 (R u121 Z3036 121) 123)⟩,⟨Z405,Z1189,Z2045,Z3452⟩,⟨(R (R Z588 u28 28) u44 44),(R u85 Z1475 85),Z2411,Z3722⟩,⟨Z788,Z1606,Z2692,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4151 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,Z815,Z1654,(R Z2803 u117 117)⟩,⟨Z183,Z1041,(R u37 Z1908 37),(R Z3261 u125 125)⟩,⟨(R u106 Z495 106),Z1219,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3525⟩,⟨Z647,Z1530,(R (R Z2459 u46 46) u64 64),Z3823⟩⟩,⟨⟨(R u65 Z68 65),Z903,(R u106 Z1758 106),Z2841⟩,⟨Z288,(R u85 Z1107 85),Z1983,Z3321⟩,⟨Z520,(R (R Z1338 u89 89) u122 122),(R (R (R Z2299 u41 41) u46 46) u61 61),Z3613⟩,⟨(R u110 Z706 110),Z1558,Z2594,Z3878⟩⟩,⟨⟨(R u65 Z125 65),Z945,Z1801,(R Z2885 u64 64)⟩,⟨Z346,Z1154,Z2022,Z3388⟩,⟨Z550,Z1426,Z2385,Z3660⟩,⟨Z776,Z1586,Z2660,Z3939⟩⟩,⟨⟨Z157,(R Z988 u81 81),Z1850,(R u123 (R u121 Z3040 121) 123)⟩,⟨(R u1 Z417 1),Z1195,Z2049,Z3465⟩,⟨Z596,Z1500,Z2416,Z3752⟩,⟨Z792,(R (R Z1629 u28 28) u64 64),(R Z2698 u124 124),(R (R Z4047 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z821,Z1658,Z2812⟩,⟨Z187,(R u85 Z1062 85),(R u101 Z1934 101),Z3299⟩,⟨Z499,Z1224,(R u123 Z2213 123),Z3550⟩,⟨Z657,Z1538,(R u110 Z2475 110),Z3828⟩⟩,⟨⟨Z87,Z922,Z1773,Z2852⟩,⟨Z308,(R u85 Z1111 85),(R u101 Z1988 101),Z3326⟩,⟨Z531,Z1358,(R u110 (R u106 Z2356 106) 110),Z3617⟩,⟨(R u110 Z717 110),Z1563,(R (R Z2616 u49 49) u59 59),Z3883⟩⟩,⟨⟨(R u65 Z130 65),(R Z957 u17 17),(R Z1814 u97 97),Z2907⟩,⟨Z378,(R u85 Z1159 85),Z2028,Z3428⟩,⟨Z557,Z1434,Z2389,Z3668⟩,⟨Z780,Z1591,Z2676,(R (R Z3958 u60 60) u124 124)⟩⟩,⟨⟨Z161,(R Z1011 u28 28),Z1865,Z3199⟩,⟨Z459,Z1200,Z2054,Z3495⟩,⟨Z611,Z1506,Z2421,Z3760⟩,⟨Z796,Z1633,Z2766,(R (R Z4076 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z825,Z1728,Z2823⟩,⟨Z191,(R u21 Z1077 21),(R u110 (R u101 Z1939 101) 110),(R Z3311 u124 124)⟩,⟨(R u106 Z504 106),Z1228,(R u106 Z2253 106),Z3570⟩,⟨(R Z669 u69 69),Z1542,Z2580,Z3832⟩⟩,⟨⟨(R u1 Z92 1),Z927,Z1785,Z2859⟩,⟨Z331,(R u21 Z1131 21),(R u101 Z1998 101),Z3333⟩,⟨Z539,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u110 (R u106 Z2367 106) 110),Z3632⟩,⟨Z753,Z1572,Z2647,Z3896⟩⟩,⟨⟨Z147,Z969,Z1819,Z2911⟩,⟨Z401,(R u85 Z1171 85),Z2035,Z3436⟩,⟨Z565,Z1447,Z2399,Z3689⟩,⟨Z784,Z1599,Z2683,Z3974⟩⟩,⟨⟨Z175,Z1018,Z1869,Z3211⟩,⟨Z471,Z1205,Z2059,Z3512⟩,⟨Z615,Z1514,Z2428,Z3764⟩,⟨Z806,Z1640,(R Z2776 u53 53),(R (R Z4111 u60 60) u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
