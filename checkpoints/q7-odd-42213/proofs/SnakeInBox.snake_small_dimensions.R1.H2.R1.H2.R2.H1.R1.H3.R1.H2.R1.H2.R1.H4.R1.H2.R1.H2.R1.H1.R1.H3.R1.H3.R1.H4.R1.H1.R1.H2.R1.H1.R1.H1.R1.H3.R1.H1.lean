import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 92369580261406) (lf 155653) (lf 155653)) (lf 132503030849681) (lf 103367511432038389123694614) (lf 2056403)) (node (node (lf 25840603766799) (lf 13422362691) (lf 25840603766799) (lf 25840603766799)) (lf 139100905971869) (lf 123710025195679) (lf 14093884496544902398014)) (node (node (lf 85837127663781805736280084) (lf 17047576702) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 127008023044231) (lf 62129454243941) (lf 3195211)) (node (lf 26940786663461) (lf 14966989007) (lf 139104127590605) (lf 3187075))) (node (node (node (lf 78582687194285503361908741) (lf 1597603) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 103366241173668) (lf 66526963769369) (lf 8523800679)) (node (node (lf 12013707411) (lf 17046683715) (lf 12013707411) (lf 12013707411)) (lf 12685025441) (lf 9371950412022486253726) (lf 3293443)) (node (lf 53328528793617) (lf 114912455614601) (lf 66528037642281) (lf 3440987)) (node (lf 1532079) (lf 62127843418129) (lf 110621361574202983892762670) (lf 9663873040))) (node (node (node (lf 13355786375) (lf 16644333688) (lf 13355786375) (lf 13355786375)) (lf 991273) (lf 12839492372788972978204) (lf 2040054)) (node (node (lf 47830836387863) (lf 15772336214) (lf 47830836387863) (lf 47830836387863)) (lf 1613893) (lf 123709957996704) (lf 3522845)) (node (lf 417827) (lf 1925327) (lf 136904835899593) (lf 3506533)) (node (lf 12684992677) (lf 132505178579089) (lf 13577312605488510992464) (lf 286744))) (node (node (node (lf 110512261111943) (lf 136350717116456) (lf 110512261111943) (lf 110512261111943)) (lf 68723570810909) (lf 69825498701915) (lf 2072701)) (node (node (lf 17044376608787) (lf 136354743648356) (lf 17044376608787) (lf 17044376608787)) (lf 56630151028807) (lf 1044961022799544484) (lf 3522871)) (node (lf 125906229469349) (lf 15906480325) (lf 1925347) (lf 3441009)) (node (lf 16040452263) (lf 14765670596) (lf 958547) (lf 17046683672)))) (node (node (node (node (lf 1204357) (lf 123155906297886) (lf 1204357) (lf 1204357)) (lf 16174686381) (lf 1108007568553951382) (lf 1728691)) (node (node (lf 96217938927759) (lf 15033172035) (lf 96217938927759) (lf 96217938927759)) (lf 8523341871) (lf 140202833862863) (lf 140204310388927)) (node (node (lf 8117414155484147122316) (lf 138555109113976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1646665) (lf 66528037642343) (lf 3342667)) (node (lf 97318121808009) (lf 13893165199) (lf 9298240007368015970476) (lf 3416479))) (node (node (node (lf 11074117765) (lf 14362632278) (lf 11074117765) (lf 11074117765)) (lf 103366241058964) (lf 104576584825608357357961242) (lf 974951)) (node (node (lf 15944596496389) (lf 125357748158536) (lf 15944596496389) (lf 15944596496389)) (lf 104466222547104) (lf 12986944728738600517712) (lf 3391749)) (node (lf 53328528744465) (lf 8560226109437932765320) (lf 136904835916005) (lf 3318163)) (node (lf 1053944579064430754) (lf 62128917192721) (lf 140203907735759) (lf 92368640737296))) (node (node (node (lf 11208417415) (lf 17046986878) (lf 11208417415) (lf 11208417415)) (lf 8120606745) (lf 16980353243) (lf 8523849851)) (node (node (lf 5838659603) (lf 139652339056726) (lf 5838659603) (lf 5838659603)) (lf 11953832472922519257092) (lf 15504023779) (lf 3227941)) (node (lf 1466531) (lf 1679437) (lf 136905372803241) (lf 3424615)) (node (lf 15906218125) (lf 8855446076609906933904) (lf 13577312604388730732592) (lf 548888))) (node (node (node (lf 110512261177481) (lf 13087703092) (lf 110512261177481) (lf 110512261177481)) (lf 12685107357) (lf 69825498701903) (lf 14020088513050138345532)) (node (node (lf 102815008792731) (lf 15772467302) (lf 102815008792731) (lf 102815008792731)) (lf 56630687883271) (lf 108203214782563847118798918) (lf 3178821)) (node (lf 6641602578041397330052) (lf 1695823) (lf 62129722662989) (lf 3539313)) (node (lf 8781505959783715618958) (lf 14765555860) (lf 1007715) (lf 13087506460)))) (node (node (node (node (lf 1335431) (lf 131951999451166) (lf 1335431) (lf 1335431)) (lf 16174686353) (lf 53332287348809) (lf 8121131061)) (node (node (lf 6493974569610265067656) (lf 15436636262) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226783) (lf 122610245099679) (lf 1148555360443547838)) (node (lf 86441664369572614550765582) (lf 48933703852103) (lf 66527500754985) (lf 3178833)) (node (lf 1044928033423917192) (lf 1712209) (lf 62129856897103) (lf 3539325))) (node (node (node (lf 13221798021) (lf 15302156388) (lf 13221798021) (lf 13221798021)) (lf 319511) (lf 1810525) (lf 16712130775)) (node (node (lf 10537312389) (lf 131954818023496) (lf 10537312389) (lf 10537312389)) (lf 565315) (lf 12986944728738332016672) (lf 3383707)) (node (lf 123705863954577) (lf 647245) (lf 132506789404873) (lf 3473761)) (node (lf 7315267629) (lf 114912858284177) (lf 140203773452463) (lf 123154966773776))) (node (node (node (lf 1122313) (lf 109962437656616) (lf 1122313) (lf 1122313)) (lf 12819341499) (lf 15101304989) (lf 8523833403)) (node (node (lf 118208171532423) (lf 15772418144) (lf 118208171532423) (lf 118208171532423)) (lf 15369576645) (lf 107598678076773038304280612) (lf 3244331)) (node (lf 55528088969221) (lf 6241755205) (lf 8855486620552901755048) (lf 3178861)) (node (lf 7449485359) (lf 5839151123) (lf 1085498367919587504) (lf 15033171992))) (node (node (node (lf 42333143965709) (lf 125356405981236) (lf 42333143965709) (lf 42333143965709)) (lf 12685058221) (lf 52232909938719) (lf 139105000063196)) (node (node (lf 837756402579759250) (lf 139653412798566) (lf 837756402579759250) (lf 837756402579759250)) (lf 127007486189767) (lf 128108608413863) (lf 3227975)) (node (lf 6912598055) (lf 5436465167) (lf 68726792429645) (lf 3473779)) (node (lf 62125695672337) (lf 52232775721031) (lf 811059) (lf 125354795368476)))) (node (node (node (node (lf 873787397950718084) (lf 11274616867) (lf 873787397950718084) (lf 873787397950718084)) (lf 12148170899) (lf 48934106505241) (lf 8523817079)) (node (node (lf 7674638256168252833928) (lf 16643981379) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 140200551768223) (lf 140202699579551) (lf 3162371)) (node (lf 18144022470681) (lf 99135754527527676485877768) (lf 66527500738633) (lf 3473751)) (node (lf 1433773) (lf 62128917192783) (lf 69826438291535) (lf 3441023))) (node (node (node (lf 79187223900077411688054791) (lf 1925283) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 434217) (lf 68725987057741) (lf 2039929)) (node (node (lf 1237015) (lf 123159664394326) (lf 1237015) (lf 1237015)) (lf 1614019) (lf 123709890896033) (lf 3375385)) (node (lf 15100813457) (lf 1794253) (lf 128108608430249) (lf 3375461)) (node (lf 90673421238059478307602444) (lf 123709085556937) (lf 9372026984762365821102) (lf 138548129792016))) (node (node (node (lf 40133852274697) (lf 126455112319016) (lf 40133852274697) (lf 40133852274697)) (lf 1548349) (lf 16980353181) (lf 17114816731)) (node (node (lf 1677910037) (lf 139653010145376) (lf 1677910037) (lf 1677910037)) (lf 15369543813) (lf 130307766132901) (lf 3178801)) (node (lf 88253503491431971867082756) (lf 14027432133) (lf 909419) (lf 3285391)) (node (lf 11879702695) (lf 14698602707) (lf 1085497268139327664) (lf 1925144))) (node (node (node (lf 918828891648401540) (lf 131953475846196) (lf 918828891648401540) (lf 918828891648401540)) (lf 16980091053) (lf 69825364353055) (lf 139104060407996)) (node (node (lf 51129237069837) (lf 16644923512) (lf 51129237069837) (lf 51129237069837)) (lf 127007083520135) (lf 9076843046387410583718) (lf 3457353)) (node (lf 127004935774343) (lf 7449862223) (lf 132507057823949) (lf 3424633)) (node (lf 97318524493969) (lf 103366625961301253300994070) (lf 2023651) (lf 136349911810076))))) (node (node (node (node (node (lf 155655) (lf 98966650126366) (lf 155655) (lf 155655)) (lf 11879686313) (lf 135804653068439) (lf 2056371)) (node (node (lf 43432789811215) (lf 13423370312) (lf 43432789811215) (lf 43432789811215)) (lf 1564735) (lf 123710025162959) (lf 14093884496544365527102)) (node (node (lf 85837127663781805736230924) (lf 136355548954736) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 7896134315035445444742) (lf 66527500755045) (lf 3244363)) (node (lf 3288670247) (lf 16040730831) (lf 139104127590573) (lf 3219847))) (node (node (node (lf 9463472261) (lf 13422362659) (lf 9463472261) (lf 9463472261)) (lf 103366241173652) (lf 66526426767385) (lf 8523800663)) (node (node (lf 7748434236364146507923) (lf 17047249022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 104466222547104) (lf 1843297) (lf 3326211)) (node (lf 18143888220177) (lf 128107132035269) (lf 62129453998121) (lf 3490139)) (node (lf 1925295) (lf 62128917192777) (lf 140203907735783) (lf 85771570872336))) (node (node (node (lf 10134610055) (lf 16912449571) (lf 10134610055) (lf 10134610055)) (lf 991257) (lf 15101305051) (lf 16712122600)) (node (node (lf 1677910023) (lf 131955757547606) (lf 1677910023) (lf 1677910023)) (lf 55530505183301) (lf 123709823778976) (lf 3522847)) (node (lf 811043) (lf 1794243) (lf 136904835899561) (lf 3539301)) (node (lf 11611185293) (lf 132506252353737) (lf 13577312605488510992432) (lf 1335320))) (node (node (node (lf 92918464454789) (lf 138549740404776) (lf 92918464454789) (lf 92918464454789)) (lf 68723570745373) (lf 53332690001999) (lf 14020088513050675347548)) (node (node (lf 32437673631771) (lf 138553766936676) (lf 32437673631771) (lf 32437673631771)) (lf 56630687899719) (lf 1062975421309026468) (lf 3178813)) (node (lf 125905424130181) (lf 13758931085) (lf 2056427) (lf 3457393)) (node (lf 12819226767) (lf 14765670548) (lf 958515) (lf 86871887822876)))) (node (node (node (node (lf 1335429) (lf 125354929586206) (lf 1335429) (lf 1335429)) (lf 132503030833297) (lf 1108003719927611542) (lf 1126035161941164210)) (node (node (lf 96217938911367) (lf 15033983072) (lf 96217938911367) (lf 96217938911367)) (lf 8523341855) (lf 123710025097375) (lf 140203773386943)) (node (node (lf 8117414157133615890572) (lf 139654620758136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 44535120453701) (lf 62129454243913) (lf 3391821)) (node (lf 128104984289445) (lf 16040845519) (lf 9298226494919463764140) (lf 3441021))) (node (node (node (lf 13221601413) (lf 15033172003) (lf 13221601413) (lf 13221601413)) (lf 417831) (lf 14967087323) (lf 974935)) (node (node (lf 99516339626131) (lf 126457259802696) (lf 99516339626131) (lf 99516339626131)) (lf 12752126112) (lf 106389051217826615441096736) (lf 3416479)) (node (lf 10805829789) (lf 1044945627757707400) (lf 128108608659657) (lf 3375457)) (node (lf 1417261) (lf 101553901283135817486237712) (lf 140203907735727) (lf 13087408144))) (node (node (node (lf 13355901063) (lf 98967321215016) (lf 13355901063) (lf 13355901063)) (lf 8120508441) (lf 14832853149) (lf 8389615707)) (node (node (lf 5838725143) (lf 125359358771296) (lf 5838725143) (lf 5838725143)) (lf 11953940561512599404548) (lf 8634112179769926238370) (lf 3326245)) (node (lf 1859747) (lf 5436448837) (lf 132506789159081) (lf 3457383)) (node (lf 1433647) (lf 8855446076609772716176) (lf 132507192107217) (lf 1597464))) (node (node (node (lf 756683911430455428) (lf 109963242962996) (lf 756683911430455428) (lf 756683911430455428)) (lf 16980091067) (lf 53332689936415) (lf 114852565098911132447113276)) (node (node (lf 120407194837147) (lf 131956831289446) (lf 120407194837147) (lf 120407194837147)) (lf 98530627489893313900199942) (lf 108203214782563847118798886) (lf 3227973)) (node (lf 8412490009117514285188) (lf 5436465223) (lf 62129722662957) (lf 3359091)) (node (lf 1450033) (lf 1761367) (lf 1007699) (lf 109961632350236)))) (node (node (node (node (lf 1597575) (lf 136350046027806) (lf 1597575) (lf 1597575)) (lf 1466419) (lf 66526963769431) (lf 8389566565)) (node (node (lf 7674638247921714299016) (lf 1925187) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 17114325167) (lf 140202699612319) (lf 1148555359906676926)) (node (lf 105014166282391) (lf 44535120437257) (lf 57731273269289) (lf 3359063)) (node (lf 1044931881915957384) (lf 53331750412361) (lf 62129856897071) (lf 3359103))) (node (node (node (lf 1105927) (lf 15435874339) (lf 1105927) (lf 1105927)) (lf 4228276263) (lf 68725987057755) (lf 17114783975)) (node (node (lf 12147990677) (lf 136352864600136) (lf 12147990677) (lf 12147990677)) (lf 581699) (lf 12986944727638820388896) (lf 3490055)) (node (lf 15100813471) (lf 12175328519692063703106) (lf 132506789404841) (lf 3490145)) (node (lf 4094009381) (lf 132506252353743) (lf 131407143362735) (lf 15771762704))) (node (node (node (lf 40133852209159) (lf 117659019165736) (lf 40133852209159) (lf 40133852209159)) (lf 12685107355) (lf 139103322218701) (lf 17114833147)) (node (node (lf 86871553228934) (lf 131956428636256) (lf 86871553228934) (lf 86871553228934)) (lf 13490495621) (lf 107598678058756990325784612) (lf 3309867)) (node (lf 55528894341157) (lf 7315497029) (lf 9150634525732254580904) (lf 3309933)) (node (lf 4228243495) (lf 1761491) (lf 8892402629997261095088) (lf 15301640216))) (node (node (node (lf 24740957888517) (lf 126455917625396) (lf 24740957888517) (lf 24740957888517)) (lf 12685058205) (lf 69825364418639) (lf 139105000063164)) (node (node (lf 981871590655615122) (lf 16107044971) (lf 981871590655615122) (lf 981871590655615122)) (lf 113812943986823) (lf 9076870068535266394310) (lf 3375433)) (node (lf 6912532487) (lf 6375989319) (lf 68726792429613) (lf 3252619)) (node (lf 62125695639569) (lf 52232641470535) (lf 679987) (lf 126454307012636)))) (node (node (node (node (lf 4630585349) (lf 11275624488) (lf 4630585349) (lf 4630585349)) (lf 1482805) (lf 66526426882073) (lf 8121147495)) (node (node (lf 82814444134824463330082835) (lf 16644595832) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1144019321196232862) (lf 140202699514015) (lf 3187075)) (node (lf 18144022470673) (lf 99135754527527676485861384) (lf 66527500738601) (lf 3490135)) (node (lf 1417379) (lf 53331750395977) (lf 69826438291503) (lf 3473791))) (node (node (node (lf 9597689991) (lf 16107044899) (lf 9597689991) (lf 9597689991)) (lf 434201) (lf 53332555702301) (lf 13872496543863466164312)) (node (node (lf 1677910035) (lf 125358687682646) (lf 1677910035) (lf 1677910035)) (lf 1630403) (lf 123709958095056) (lf 3408153)) (node (lf 1008894837821505680) (lf 1925325) (lf 136905372803301) (lf 3391845)) (node (lf 11879686309) (lf 132505178579145) (lf 9372022478413690945710) (lf 139647641436176))) (node (node (node (lf 79791760605864921497911300) (lf 11275165736) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 68723570860085) (lf 9298167940976811278492) (lf 17114816699)) (node (node (lf 1677910025) (lf 126459138850916) (lf 1677910025) (lf 1677910025)) (lf 8412634141899923931268) (lf 128108474179749) (lf 3211569)) (node (lf 99517413531813) (lf 14832771277) (lf 876643) (lf 3342703)) (node (lf 12819243183) (lf 14430134419) (lf 974965) (lf 16107044888))) (node (node (node (lf 918828892453707908) (lf 136351522422836) (lf 918828892453707908) (lf 918828892453707908)) (lf 16980091037) (lf 105785658223678075989245982) (lf 2089087)) (node (node (lf 51131384569883) (lf 16912449643) (lf 51131384569883) (lf 51131384569883)) (lf 127008023109831) (lf 9076870068535266164902) (lf 3490121)) (node (lf 127005338427527) (lf 7449731087) (lf 132507057823917) (lf 3449251)) (node (lf 132503030849705) (lf 103367511432038939215151126) (lf 2023635) (lf 138548935098396))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109961766567966) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132503030833321) (lf 1108007568553951430) (lf 1859795)) (node (node (lf 87420906365063) (lf 14362001475) (lf 87420906365063) (lf 87420906365063)) (lf 8523341883) (lf 140202833862871) (lf 14093884494345342271550)) (node (node (lf 88521223397525) (lf 138554572243056) (lf 88521223397525) (lf 88521223397525)) (lf 8486430125394151096454) (lf 57731273498697) (lf 3260747)) (node (lf 7046832169) (lf 14966972615) (lf 130307497500845) (lf 3375485))) (node (node (node (lf 10000343173) (lf 13423108168) (lf 10000343173) (lf 10000343173)) (lf 99517749035156) (lf 6376104027) (lf 1040503)) (node (node (lf 1220629) (lf 117661166649416) (lf 1220629) (lf 1220629)) (lf 12752224432) (lf 53332690051153) (lf 3350935)) (node (lf 53328528777241) (lf 1044949476249747652) (lf 66527500509225) (lf 3277149)) (node (lf 1532067) (lf 53331750363153) (lf 132507192058063) (lf 86871082516496))) (node (node (node (lf 11208351879) (lf 16912769148) (lf 11208351879) (lf 11208351879)) (lf 3557105689) (lf 139103322218715) (lf 2040040)) (node (node (lf 47830433718279) (lf 136353804124246) (lf 47830433718279) (lf 47830433718279)) (lf 55530236715013) (lf 1859683) (lf 3178789)) (node (lf 1351843) (lf 1925339) (lf 128108474212521) (lf 3359079)) (node (lf 15906218149) (lf 132505178546321) (lf 13577312605488510795824) (lf 11274616856))) (node (node (node (lf 110510650499205) (lf 139649252048936) (lf 110510650499205) (lf 110510650499205)) (lf 11658617006051033448476) (lf 69825498701911) (lf 14020088513050675347516)) (node (node (lf 50029859676187) (lf 139653278580836) (lf 50029859676187) (lf 50029859676187)) (lf 47833655336967) (lf 1062977070777794724) (lf 3350935)) (node (lf 125906229502117) (lf 15906611405) (lf 1941613) (lf 3482023)) (node (lf 16040583343) (lf 14094467220) (lf 1007735) (lf 10940022812)))) (node (node (node (node (lf 1597573) (lf 126454441230366) (lf 1597573) (lf 1597573)) (lf 11879653521) (lf 1108007568553853078) (lf 8389599349)) (node (node (lf 927837191354318991) (lf 15302418532) (lf 927837191354318991) (lf 927837191354318991)) (lf 12819325087) (lf 140202833862815) (lf 1148555360443678942)) (node (node (lf 1302559) (lf 139654889193596) (lf 1302559) (lf 1302559)) (lf 48933166964805) (lf 62129454243881) (lf 3440973)) (node (lf 792726454291169416) (lf 16040714383) (lf 1957999) (lf 3473789))) (node (node (node (lf 11074183301) (lf 15033720928) (lf 11074183301) (lf 11074183301)) (lf 516135) (lf 16846135515) (lf 17114800375)) (node (node (lf 10537312403) (lf 13422649416) (lf 10537312403) (lf 10537312403)) (lf 12617908384) (lf 12986944728738600517664) (lf 3522821)) (node (lf 123705863954589) (lf 1044949476249747592) (lf 128108608659625) (lf 3408225)) (node (lf 3288703013) (lf 123709085573321) (lf 132507191861423) (lf 109960827043856))) (node (node (node (lf 13356032135) (lf 11274838056) (lf 13356032135) (lf 13356032135)) (lf 1531963) (lf 15101305037) (lf 8389615675)) (node (node (lf 5838659591) (lf 126458870415456) (lf 5838659591) (lf 5838659591)) (lf 13758963909) (lf 1876069) (lf 3162411)) (node (lf 1351717) (lf 6241787981) (lf 136904835670185) (lf 3506535)) (node (lf 3288719399) (lf 1728595) (lf 132507057660081) (lf 13422362648))) (node (node (node (lf 15944059559941) (lf 117659824472116) (lf 15944059559941) (lf 15944059559941)) (lf 103916399665309) (lf 69825498701855) (lf 14020088509751603462204)) (node (node (lf 120407060603027) (lf 136354877866086) (lf 120407060603027) (lf 120407060603027)) (lf 98531217785703672605851654) (lf 108203214755541699262988326) (lf 3293509)) (node (lf 1368103) (lf 6376005711) (lf 68727060930637) (lf 3391859)) (node (lf 62125695688745) (lf 52232775721043) (lf 1007667) (lf 117658213859356)))) (node (node (node (node (lf 1335443) (lf 138549069316126) (lf 1335443) (lf 1335443)) (lf 417811) (lf 53332287348761) (lf 8389566517)) (node (node (lf 7674638256168252850316) (lf 16107044931) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 17114325151) (lf 140202699579599) (lf 1148553160883421374)) (node (lf 8191210140627843072142) (lf 99135754527527676485877828) (lf 66528037642341) (lf 3408215)) (node (lf 1044931881915941000) (lf 62127843434569) (lf 69826572574799) (lf 3383707))) (node (node (node (lf 4764917767) (lf 15436374118) (lf 4764917767) (lf 4764917767)) (lf 4228177943) (lf 53332555816989) (lf 17114783959)) (node (node (lf 12147925125) (lf 138551887888456) (lf 12147925125) (lf 12147925125)) (lf 680003) (lf 123710025212065) (lf 3211529)) (node (lf 10805813393) (lf 1695949) (lf 136904835915977) (lf 3514795)) (node (lf 7315234853) (lf 123709085573265) (lf 140203773255855) (lf 131951059927056))) (node (node (node (lf 13745036271621) (lf 123156577386536) (lf 13745036271621) (lf 13745036271621)) (lf 16845873339) (lf 16980353229) (lf 16980599003)) (node (node (lf 117658348609682) (lf 136354475212896) (lf 117658348609682) (lf 117658348609682)) (lf 125907571875973) (lf 107598678076773038304034852) (lf 3326251)) (node (lf 55528357404677) (lf 7315628109) (lf 1925227) (lf 3211631)) (node (lf 7449468967) (lf 1794259) (lf 1085498367919390896) (lf 15435874328))) (node (node (node (lf 112710479126669) (lf 12080472116) (lf 112710479126669) (lf 112710479126669)) (lf 16980091061) (lf 52232641437727) (lf 139104999932092)) (node (node (lf 981886983952621714) (lf 16108052592) (lf 981886983952621714) (lf 981886983952621714)) (lf 127008023060679) (lf 9076870068535266394278) (lf 3408201)) (node (lf 96218610196615) (lf 7449731143) (lf 110016382146554406048989228) (lf 3375481)) (node (lf 11215841098488869093392) (lf 52232641470487) (lf 111830139851395718072385586) (lf 10469859356)))) (node (node (node (node (lf 4630683653) (lf 12080930868) (lf 4630683653) (lf 4630683653)) (lf 33538661834789) (lf 66526963769417) (lf 8121147479)) (node (node (lf 10134659219) (lf 16912449603) (lf 10134659219) (lf 10134659219)) (lf 12819341489) (lf 8265145767599913156766) (lf 3227907)) (node (lf 53328528793629) (lf 128106595147973) (lf 57731139051561) (lf 3539287)) (node (lf 1532077) (lf 44535388905489) (lf 110620845065368920025317422) (lf 3506559))) (node (node (node (lf 10134560903) (lf 16107462768) (lf 10134560903) (lf 10134560903)) (lf 991285) (lf 68725987057693) (lf 16712122600)) (node (node (lf 47830433718291) (lf 126458199326806) (lf 47830433718291) (lf 47830433718291)) (lf 1728707) (lf 1013431976714698912) (lf 3473689)) (node (lf 303139) (lf 1695939) (lf 132506789388489) (lf 3424613)) (node (lf 12685025453) (lf 132506252353741) (lf 1974385) (lf 10469212184))) (node (node (node (lf 92918464454791) (lf 15771959336) (lf 92918464454791) (lf 92918464454791)) (lf 68723570860061) (lf 1826911) (lf 16846119099)) (node (node (lf 1677893641) (lf 15772450916) (lf 1677893641) (lf 1677893641)) (lf 1630279) (lf 1062977070778040516) (lf 3326257)) (node (lf 125905692598437) (lf 15906513101) (lf 1941739) (lf 3375473)) (node (lf 16040468655) (lf 14698569875) (lf 1007733) (lf 16643981336))) (node (node (node (lf 1171471) (lf 138550545711156) (lf 1171471) (lf 1171471)) (lf 103915996946589) (lf 123710025195735) (lf 14093884496544902529118)) (node (node (lf 51131384602653) (lf 16913358972) (lf 51131384602653) (lf 51131384602653)) (lf 118211393151111) (lf 9076870067985174806694) (lf 3539273)) (node (lf 1035923583015338118) (lf 100949364644900102929432590) (lf 139104396091597) (lf 3473785)) (node (lf 11879702673) (lf 103367511405016791359471638) (lf 2023603) (lf 139648446742556))))) (node (node (node (node (node (lf 1106053) (lf 117658348077086) (lf 1106053) (lf 1106053)) (lf 11879686289) (lf 999917328870719638) (lf 1859763)) (node (node (lf 113809185431687) (lf 14362894422) (lf 113809185431687) (lf 113809185431687)) (lf 4228243487) (lf 123710025162911) (lf 115457101795695841518534718)) (node (node (lf 8117414157133615939732) (lf 139654083887216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8486466157489704943750) (lf 57731273498665) (lf 3293515)) (node (lf 97318121824421) (lf 16040714439) (lf 8855504637150434525356) (lf 3391869))) (node (node (node (lf 11074084997) (lf 14362001443) (lf 11074084997) (lf 11074084997)) (lf 846776247694688404) (lf 6241869907) (lf 7986798679)) (node (node (lf 15944596496403) (lf 123158724870216) (lf 15944596496403) (lf 15944596496403)) (lf 12752224416) (lf 53332555800657) (lf 3375365)) (node (lf 53328528777233) (lf 936859236700815496) (lf 132506789404901) (lf 3211615)) (node (lf 1925307) (lf 62127843385361) (lf 132507192058031) (lf 10939924496))) (node (node (node (lf 13355835527) (lf 17046683683) (lf 13355835527) (lf 13355835527)) (lf 8120606761) (lf 123709890977949) (lf 2056315)) (node (node (lf 5838675991) (lf 138552827412566) (lf 5838675991) (lf 5838675991)) (lf 55530505150469) (lf 6913040483) (lf 3195173)) (node (lf 1368227) (lf 1053962173398220994) (lf 136905372803273) (lf 3408231)) (node (lf 15906349229) (lf 8855378520966094717072) (lf 13577312605488242360368) (lf 12080021528))) (node (node (node (lf 110512261111941) (lf 12080144436) (lf 110512261111941) (lf 110512261111941)) (lf 12685107381) (lf 53332690001951) (lf 14020088513050675216444)) (node (node (lf 87421711769747) (lf 15435915366) (lf 87421711769747) (lf 87421711769747)) (lf 56630687948871) (lf 1892455) (lf 3547567)) (node (lf 125906229436549) (lf 15906480269) (lf 68727060930661) (lf 3506545)) (node (lf 16040452239) (lf 120960373522580) (lf 974931) (lf 92369446043676)))) (node (node (node (node (lf 1204359) (lf 15771877406) (lf 1204359) (lf 1204359)) (lf 16174686377) (lf 9076798001593970114710) (lf 8121131109)) (node (node (lf 927837191354310790) (lf 15435874371) (lf 927837191354310790) (lf 927837191354310790)) (lf 17114325179) (lf 140202699612375) (lf 1148555360443678910)) (node (lf 86441664369572614550798358) (lf 40136939708425) (lf 66527500755017) (lf 3359055)) (node (lf 1044931881915957412) (lf 8781650092566125265038) (lf 69826572574823) (lf 3506557))) (node (node (node (lf 13221666949) (lf 15301640227) (lf 13221666949) (lf 13221666949)) (lf 516119) (lf 9224371956933029675162) (lf 16712130791)) (node (node (lf 12147925139) (lf 15772221512) (lf 12147925139) (lf 12147925139)) (lf 1597507) (lf 12986944728738600452128) (lf 3547567)) (node (lf 10805829777) (lf 1044949476249731208) (lf 136905372803303) (lf 3440993)) (node (lf 4094042157) (lf 132505178595529) (lf 140203773452495) (lf 117657408552976))) (node (node (node (lf 7305658333200028598407) (lf 13087604776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228358203) (lf 16980386013) (lf 8523833435)) (node (node (lf 118208171532435) (lf 15033262176) (lf 118208171532435) (lf 118208171532435)) (lf 125907840344261) (lf 107598678076773038304280644) (lf 3195179)) (node (lf 55528357437477) (lf 7315529805) (lf 9150666052579048063176) (lf 3539303)) (node (lf 4228259887) (lf 6107619411) (lf 1085498367919587536) (lf 14362001432))) (node (node (node (lf 24740957921293) (lf 123157382692916) (lf 24740957921293) (lf 24740957921293)) (lf 139100906021045) (lf 69825364451415) (lf 139105067180221)) (node (node (lf 120407194820755) (lf 138553901154406) (lf 120407194820755) (lf 120407194820755)) (lf 118211393167559) (lf 108203214782563847118569510) (lf 3211591)) (node (lf 6912548903) (lf 7449747535) (lf 68727060930605) (lf 3424627)) (node (lf 62125695688721) (lf 48934106587207) (lf 811091) (lf 123155772080156)))) (node (node (node (node (lf 1597587) (lf 139648580960286) (lf 1597587) (lf 1597587)) (lf 12550840499) (lf 66526426882121) (lf 2023543)) (node (node (lf 7674638256168252850312) (lf 16107724912) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 140200551866527) (lf 122609976598687) (lf 9408965512754617893054)) (node (lf 1318945) (lf 99135754527523827993837576) (lf 62129454227529) (lf 3424599)) (node (lf 10994736881380318609442) (lf 44535523123217) (lf 69826572574767) (lf 3408255))) (node (node (node (lf 4765048839) (lf 1335403) (lf 4765048839) (lf 4765048839)) (lf 11437512784544167936022) (lf 68725718605853) (lf 16577781975)) (node (node (lf 810733704834072708) (lf 139651399532616) (lf 810733704834072708) (lf 810733704834072708)) (lf 811075) (lf 123710025113761) (lf 3358995)) (node (lf 15100813469) (lf 1679555) (lf 136904835915945) (lf 3539297)) (node (lf 7315365933) (lf 132505178595473) (lf 8855513644349823500462) (lf 136349106503696))) (node (node (node (lf 40133852209157) (lf 125355600674856) (lf 40133852209157) (lf 40133852209157)) (lf 9224227824150620029082) (lf 14832738461) (lf 16980598971)) (node (node (lf 117658348609670) (lf 138553498501216) (lf 117658348609670) (lf 117658348609670)) (lf 15369609413) (lf 130307766132933) (lf 3522861)) (node (lf 55528894275589) (lf 100344827939109294114897932) (lf 893035) (lf 3244399)) (node (lf 7449600047) (lf 1728659) (lf 1085498367650955440) (lf 876568))) (node (node (node (lf 112711552868493) (lf 15772057652) (lf 112711552868493) (lf 112711552868493)) (lf 12684992669) (lf 69825364418591) (lf 1139548160517701820)) (node (node (lf 33537319477275) (lf 16643981419) (lf 33537319477275) (lf 33537319477275)) (lf 118210990497927) (lf 8781695141208057757862) (lf 3424585)) (node (lf 127005338443943) (lf 5302181903) (lf 139104396091621) (lf 3408249)) (node (lf 11879702697) (lf 103367511432038939215151174) (lf 2056439) (lf 131951865233436)))) (node (node (node (node (lf 4630814725) (lf 1335363) (lf 4630814725) (lf 4630814725)) (lf 103915996881045) (lf 53332287234073) (lf 991351)) (node (node (lf 10403094675) (lf 16913031292) (lf 10403094675) (lf 10403094675)) (lf 12819341473) (lf 9371954918371161129118) (lf 3252619)) (node (lf 53328528793625) (lf 110514274869385) (lf 66528037642313) (lf 3391835)) (node (lf 1433763) (lf 62128917192781) (lf 110621361578709332567638062) (lf 3539327))) (node (node (node (lf 11208302727) (lf 16643981347) (lf 11208302727) (lf 11208302727)) (lf 335897) (lf 68725718491165) (lf 16712122600)) (node (node (lf 2080579607) (lf 14362173526) (lf 2080579607) (lf 2080579607)) (lf 1859779) (lf 123709958095008) (lf 3522841)) (node (lf 319523) (lf 1794255) (lf 132506789388457) (lf 3457381)) (node (lf 15906250925) (lf 123709085556881) (lf 62129856946257) (lf 10603446296))) (node (node (node (lf 110510650499207) (lf 131952670539816) (lf 110510650499207) (lf 110510650499207)) (lf 68723570810925) (lf 53332690034775) (lf 9372081034554964132026)) (node (node (lf 84628054144109948558278664) (lf 131956697071716) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 47834058006599) (lf 1062977070778040484) (lf 3473719)) (node (lf 99517145063557) (lf 14832738501) (lf 1958123) (lf 3408241)) (node (lf 12819226791) (lf 14832672917) (lf 958563) (lf 16912449560))) (node (node (node (lf 17043571204103) (lf 139650057355316) (lf 17043571204103) (lf 17043571204103)) (lf 139100905971885) (lf 140202833862875) (lf 14093884496544902529086)) (node (node (lf 85835946946058649289785356) (lf 17046683755) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 127007486173319) (lf 1908841) (lf 3162443)) (node (lf 1384489) (lf 14027448519) (lf 139104396091565) (lf 3506553)) (node (lf 16174686383) (lf 103367511432038939215052822) (lf 2056419) (lf 10940039198))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x243e171841107ed 0x2446173846307ed 0xa2c489c6490d01 0xa4c0d449158c4a) (w 0x17ac340428f851e 0x1e2439d49178bce 0xfe248cc75f0e77 0x1e21fcc3ff0bce)) (q (w 0x10541fc407986c6 0x9cc11143ff88ce 0x18d424a84049237 0x247e3ca8712923b) (w 0x11b448a49218de6 0x24963c487869247 0x24a633189278e5a 0x15c421c892b895a))) (q (q (w 0x24be2c7867e925b 0xd1c03d80870125 0x17ec300868c810f 0x15dc01782da9263) (w 0x195433883e107c6 0x27c078493387aa 0x18041f14105820a 0x19c249bc671126b)) (q (w 0x18d420449398ca6 0x24f63ca87929277 0x17ec206493f8f0a 0x120c1778407880e) (w 0x250e16983e49283 0x251e3008945816a 0x198c4a4c9250ebd 0x3041ff494b8b82)))) (q (q (q (w 0x25362fb867087ff 0x253e46b81331029 0xa3614682910351 0x1dd24a8c4c709d1) (w 0x19d24a9c7930f2a 0x4cc40949558ca6 0x1e0c380495791aa 0x256e13a895492b3)) (q (w 0x1caa4aec7df0fc2 0x25863c9895f8f2a 0x1dac2fa49638962 0x18bc32146b18d62) (w 0x171a4b2c5350ed7 0xbdc02749678a12 0x1d2c3b2871892d3 0x25b62a6864492d7))) (q (q (w 0x1f724b7c5ef09a5 0x25c63e687d30a82 0x1c4a4b9c54509b9 0x1cd4399471392be) (w 0x257e17a840a8e67 0xfdc4bac5eb0cf9 0x25e616683e092ef 0x19ca4bdc22f0d01)) (q (w 0xbdc206497d8ca6 0x6a2206c6350932 0x5140ad816111ba 0x260617b840692ff) (w 0x19124c1c7950f09 0x80c0d449858a8e 0x262616683e8930f 0x130a4c5c20f0559))))) (q (q (q (q (w 0x1e543ae498d8786 0x19e24c8c745131f 0x180c33949938aee 0x1b4c3948706932b) (w 0x19024cbc1970666 0x22cc45289998c62 0x267610c82229337 0x2bc00c499f815e)) (q (w 0xddc1bd89769343 0x25de2a6864286ef 0x624d1c20f0549 0x9d433a49a585ee) (w 0x65c35286d4934f 0x26a61e983e28dab 0x19d24d5c2950229 0x195c0d449ad8502))) (q (q (w 0x12bc4b08914935f 0xcac1ac832c9363 0x210444d80189367 0x115c05683e89137) (w 0x14543e949b5859a 0xaec4d249b78fb6 0x26e63bd8778934b 0x1ce44ddc7950e89)) (q (w 0x26fe3278680937b 0x1902369c6d3032d 0x263c3c949c18c5a 0x163c3428967131f) (w 0x270e4c7867e92cf 0x271629c81790325 0x3b61ee80ed085d 0x26ae099848d1355)))) (q (q (q (w 0x64a4e3c91707f5 0x1e2a4e4c54b041e 0x2d44d049cb8ef6 0x13c6278876a9343) (w 0x182a4e6c43d0ccd 0x115c4c449cf885a 0x274e1e9840893a3 0x182a4eac2d109c1)) (q (w 0x25643aa465d8cba 0x1c5a4ebc59d0666 0xfdc3cc87178ef6 0x1bde3bd86f693b3) (w 0x277618c89db8e5e 0x16224efc6530d19 0x278626e84e1038a 0xf9a4f1c27f0351))) (q (q (w 0x9bc4f149e58862 0x279e49484a893c7 0x1aae35587870ccd 0x12cc3c3c9270ccd) (w 0x27ae2f484d093d3 0x27b6311846507ed 0x1a8a4f7c9610d01 0x86405146a38d4a)) (q (w 0x27c639984a88d4b 0x267238dc7350e35 0x191c340499d8156 0x27d6324866693e7) (w 0x12ca4fbc9270965 0x1e1c25649f98746 0x175c0df85ce8f0f 0x27f638984ac93f7)))))) (q (q (q (q (q (w 0x27fe2e789fb0b15 0x1bea500c65b0351 0x1abc35f46fb8e6a 0xaac13b828c8d7f) (w 0x12c2501c12b055a 0x1a740024a058752 0xd742c5469d8d3e 0x22c234fc5d10bae)) (q (w 0x1972503c8a90ace 0xd4c331465d87b2 0x1abe35786e09413 0xc62505c1770351) (w 0x12ca506c3a30a46 0x1b440cb4a0f93b6 0x28462f586628da3 0xcca509c5e9099d))) (q (q (w 0x99c0d447038e06 0x9f413681a8942b 0x9f63b2876284db 0x12cc2e487638e62) (w 0x286639d86f4942f 0x1be250dc1c10445 0x287635e86f98eca 0x287e1d183a90f59)) (q (w 0x12510c58309bd 0xa8a34cc69b0d32 0x12b234dc1eb04b2 0x158c5004a23824a) (w 0x289611f88529403 0x1382513c6530d1d 0x14404b4a2985b2 0xfe438984b09457)))) (q (q (q (w 0x28be16c83e8945b 0x28c6429846510c9 0x1992519c5670cc5 0x12a251ac56f04be) (w 0x25643934a378e26 0xfda23dc47b0666 0x9c450a47278bd6 0x19f44c785c292b3)) (q (w 0x13841b084de942b 0x28ee1e983e49473 0x174251ec7950e71 0xa6a51fc5d706ba) (w 0x67415682a50266 0xb40b581bb0332 0x270c2e14a418446 0xb8c23b83f89387))) (q (q (w 0x17bc2744a438832 0x2562523c3fd148b 0x292615582a703fa 0xf82525c53b0c89) (w 0x293622786410bf6 0x17f433984d90441 0x136632286410bee 0xa9c1568207051d)) (q (w 0x180c0dd8220949f 0xa32528c1bf0ce6 0x8841538a4102ca 0x29561d3831894a7) (w 0x25a52bc0a501bd 0x163c33e4a598112 0x38c072899694b7 0x1e4e51e879294bb))))) (q (q (q (q (w 0x263c2e34a3d89a6 0x1dec3cc4a5f8cfa 0x18bc297863e94c3 0x14a426484f894c7) (w 0x272c39e4a658c5e 0x1012534c66514cf 0x26644364a6b8906 0xf6423e840494db)) (q (w 0x29c61e9840a94df 0x29ce13a88fd12b1 0x9de13482770351 0x1d1253ac48d0d21) (w 0x159c27586651306 0x15043214983898e 0x260e309898294ef 0x67410b816b0441))) (q (q (w 0x29ee317864094f3 0x37a53ec1370559 0x88250ec319143a 0x5341144a419482) (w 0x2a061c385b894ff 0x2a0e2cc859b132d 0x2682542c5ef09d9 0x1dec3b049a18576)) (q (w 0x2a1e3a485c30ec3 0xa14144846f132d 0x19f41b6834f0ade 0x1e642e385c30cfe) (w 0x1d243ca877b0eba 0x19240b784ef0e8a 0x13aa3a2c58f0c42 0x2a1c2754a8982da)))) (q (q (q (w 0x163c4c14a878ace 0x163c5434a8b8c92 0x11dc48a4a87898e 0x8dc2f98400951b) (w 0x8da547c6df0e32 0x1e6436f86870bda 0x1d243a5877b0eca 0x26f64de84d08dbf)) (q (w 0x1f7a548c9190b85 0x7fc15547458e8a 0x9c44ac828d1527 0x13a254ac13314a6) (w 0x9c45294a978bd2 0x1f4a54cc133051a 0x163c26387db0a76 0x2a6e27f84ef09da))) (q (q (w 0xa2c0658477151d 0x9d43a287da951f 0x1efc0998a53152a 0x2a6c3a58765151e) (w 0x1f243e184ff02fe 0x1f843e087d90fae 0x2a2c3ef474582de 0x29043ed825904ea)) (q (w 0x1f344b885410a8e 0x8e43e3874505c6 0x18c43f087cf02de 0x19042fe86170c5a) (w 0x13fc31c817f0f86 0x1b8411b47458c8a 0x1e7c27586e70be2 0x32c23b8a8d0dbe))))))) (q (q (q (q (q (q (w 0xee426146df8516 0x1cf63bd873c8dc3 0x297a4b8ca610e91 0x8241464a418c92) (w 0x1d2a529c2a7055a 0x8fc3a2474b8eca 0xecc24184c08e8b 0x298611c887094bf)) (q (w 0x1992040c08114b9 0x1d143ea4a958ace 0x11dc40a4745847e 0x1cfa54dc8c7121a) (w 0x14a4321473f8eca 0x29ec3a247658c5e 0xa340ec82aa8e8b 0xa3254ec27112b2))) (q (q (w 0x2a7e15382ad040e 0xa340fe808903d1 0x2a7c1388959153a 0x2a863018222953b) (w 0x18ec33389cb0ef1 0xff24e5c60d0c92 0x247c3ba4aa3950a 0xb8c31d83f9154b)) (q (w 0x254c31d4aa7882e 0x2aa6227867492a7 0x19e2555c0e904ad 0x254c4894aad889e) (w 0x9c1144aaf8c32 0x9043ee4ab1804a 0x1d1455ac23f1567 0x2ade2bb86728e8b)))) (q (q (q (w 0x2ae646182e31161 0x88255dc04109f1 0x2afe26f8abd8c0e 0x892560c3a70635) (w 0x7743474ac38c0e 0x14f41e185d6958b 0xd9e1b3807a958f 0x2972351c6a30009)) (q (w 0x46c080810300de 0x297631984f48203 0xa9a564c47d080d 0x237a565c2590506) (w 0x1b7a566c5210a36 0xb8c27746df8b1e 0x2b460428096959f 0x13aa569c1670449))) (q (q (w 0x286c1124ad5898e 0x1d863b087789437 0x13b23bcc25914fd 0x29fe31382e3098e) (w 0x1f6a56bc1c50cf1 0xcb256cc7a103e6 0x22ca56dc3c30a62 0x8fc3ee4add8832)) (q (w 0x35c00780d495bf 0x4cc14682aa81ab 0x29fc3a58a8e81af 0x14ec3e687d305c6) (w 0x1b7a570c62b0a8e 0x2b8432246df8c56 0x1f5436f87db15c3 0x1904316862f0fc2))))) (q (q (q (q (w 0x9c43ef80d70f7e 0x1f3c3ec81eb04ea 0x2b843f04ae39332 0x298c3ea86410c5a) (w 0x4cc09c87bf15b2 0x7ac3e78ae3055a 0x90456f823f1332 0x60e3a281850306)) (q (w 0x1e820c2c77b0e91 0x8fc3e14745874e 0xf8a0c1c1830e93 0x7745004ad9889e) (w 0x9e413581a895c3 0x2abe3068aae95c7 0xfda572c4c909e5 0x1b9c3614ae785c6))) (q (q (w 0x8e4120887a8d87 0x2bae324867e95d3 0x8e40c1823f0f8d 0x2b6e17c8ada8307) (w 0x1a5434885ab1401 0x9c410482ac95db 0x6a414b869095df 0x17dc34a4af19402)) (q (w 0x70c0b546938d26 0xac03c40298052 0xa60a2802880f3 0x16ea0e1c5630cbd) (w 0xaec18345bb8abe 0x16de2af85b6860f 0x132a182c2bb0609 0xaec18144cb857e)))) (q (q (q (w 0xb6e15c82da8607 0x16e20bec14702f9 0x15742c345b98abe 0x16262ae85888b0f) (w 0x5aa2c5c55d0b15 0x5140b4416b828a 0x197e318863c82d3 0x15d234ac55f1501)) (q (w 0x17f411145758aae 0xb2e15882ca9503 0xbb2175c2b305d5 0x4f40ac42ed8566) (w 0x167e2ac859e82b3 0x1682164c2b10591 0x15642ce45a18ab2 0x1036068840c8b3b))) (q (q (w 0x29fa4e2c0611389 0x189c4874a7f8a0a 0x24463138910921f 0x2942521c0c11485) (w 0x18644e54a5184fe 0x2a3e3128a8e9397 0x2a7a53cc1a514f1 0x14045434a9f825e)) (q (w 0x2a2e2808a8a950f 0x24b2499c3431265 0x186c4b3492d8c26 0xdde239837692cf) (w 0x2a0a553c627154d 0x4bc54e4a838ab2 0x260e2808982953b 0x12043c013010d)))))) (q (q (q (q (q (w 0x1aa401040058d42 0x1a9e35380208d43 0xe2010c6ad0041 0x1adc04d40398d66) (w 0x1aa636681968137 0x6e20cbc6cf032d 0x1bfc19941b98dae 0x1ace38083328d5b)) (q (w 0xcca35bc7050665 0x1c2419946cd8e0e 0x1b3e38583568667 0xdf21abc70d06ad) (w 0x1c7c214437d8e1e 0x1bfe39184288daf 0x17d2214c7210851 0x1dbc2fa47018eda))) (q (q (w 0x17d63b885f48e0b 0xdf204dc7950135 0x1e24350437d8f2a 0x1b3e3c486ce8d43) (w 0x1c0236bc7890dad 0x1dec38247018f12 0xe639a80388e0b 0x1b0237fc7350dfd)) (q (w 0x1b9c01046c18dce 0x6e637381b88043 0x1ab2354c7810d51 0x1e0c36346ad8f02) (w 0x65e3c181968d8f 0x1b22359c7830d65 0x1dcc37546c98ee6 0x1bae3b986f08dcf)))) (q (q (q (w 0x1bb235bc7590d6d 0x1ca400246ed8e52 0x1b3639486cc800b 0x1b72365c6e50d95) (w 0xcf400c46dd8dca 0xaf615e8018867b 0x6215cc2b90031 0xaec00c42af855e)) (q (w 0xafe15f80188577 0x6219bc3370031 0x213c00c43438686 0x1bc644680188dcb) (w 0x62383c8830031 0x228c00c4709913e 0x1c3644b80188e17 0x62387c8870031))) (q (q (w 0x1f2c00c471f9122 0x1c8e44580188e43 0x62394c8690031 0x1fa400c47358f56) (w 0x5e00b83468033 0xd1a3acc821068d 0x4c1a3400d801a 0xd1e41c87588027)) (q (w 0xaba265c14b0995 0x52c15f42af903e 0x1b9640d86e4857f 0x1c1a378c8310de1) (w 0x21143844707904a 0x1c2e424870a8e13 0x1c3a386c83d0e19 0x20d438f470f9052))))) (q (q (q (q (w 0x1c863e187208e3f 0x1ca2391c82d0e45 0x1e9c39a4729903a 0x663f280188e6b) (w 0x2a2a3acc621150d 0xce4499476d8c42 0xdde31183768edf 0x21a3b8c50f154d)) (q (w 0xb4c15e4087800e 0x113c1f183e907ae 0x149428d88a88ee7 0x14f4168832e8a4b) (w 0x5c44d477b8786 0x1e0647c800d0026 0x4a3c1c6131529 0x19d23c4c47f0912))) (q (q (w 0x198a3cac587038e 0x2494087878301f6 0x2a343cf87970d86 0x159c32484770516) (w 0xf0c2a5832c8f4f 0xf44172869c8f57 0x1b3a3e5c3fb07f2 0x10fc1618071073a)) (q (w 0x163c439439d8ae2 0x147c45446cf90f2 0x145447547e98a2a 0x1e5433848218a06) (w 0x183430788e28f2b 0x213e1d984ba9073 0xd843ca48698912 0x113c49c865307c2)))) (q (q (q (w 0x26e070809a9107 0x4423d3c6130f4d 0x444041810f0102 0x18ec3b085c88103) (w 0x2b82041c51f074e 0x1a443498761837a 0x126414a82ab054e 0xa4c15548878c6a)) (q (w 0x223616083e69117 0x882448c41f13f1 0x29e410b8897805a 0x8a4014810a913f) (w 0x13442f486628053 0x228e309873b124a 0xc6a499c3a30635 0x7142c349f9941e))) (q (q (w 0x19d41108a0f86ca 0x29e62fb85fd0ce6 0x19e433a81bf135d 0x2a1e3298690935f) (w 0x88c01681c502d5 0x19e433a86030442 0x85c44f82229517 0x81c0fe81a8952b)) (q (w 0x2ee05d869c83fb 0x13aa103c2830545 0x2a9e263858f02de 0xcca4dfc461137d) (w 0x1702570c399073e 0x18042054af38ad2 0x2aae10b8aaa95eb 0x28a57bc6bf0ed1)))))))) (q (q (q (q (q (q (q (w 0x864051c3db019e 0x12b2055c0ab01ce 0x118425640e792c2 0x2bee1b2858695f3) (w 0x19d257ec48f0f01 0x10d457c4aff8cae 0x2c0601882da95f3 0x2a9a581c2f3064d)) (q (w 0x2cc1f14aa78c4a 0x2c1e1b28674960b 0x1e02584c2ef1239 0x25f433a83650892) (w 0x11544bc4b0b8ca6 0x27c05a89a4961b 0x123c21783e3080a 0x2c2458687810892))) (q (q (w 0x18d432983d31082 0x2c4605a83e2961f 0x2c4e24b84910f01 0x13a2002c0a70009) (w 0x2ea58ac4c70b1e 0x3444c040bb8186 0x1e7c361810e8187 0x2c5e2b384ce9303)) (q (w 0x99258cc6490f05 0xac16d42658dc6 0x2cc08583e706c6 0x97432686668057) (w 0x1b8e31a869686c7 0x2c6e06780d11135 0x2c760e781d10cfd 0x73e0e781d10d09)))) (q (q (q (w 0xeae1d586ad0e21 0x1c4631b82f50809 0x1df22adc55b09a1 0xd2c1644b1f8e7e) (w 0x2c8e2d185d69643 0x1352592c4c7099d 0x1102593c35106aa 0x1adc34e8725014e)) (q (w 0x15fc14644418e06 0x1c961e983e68d6f 0x11a4258836f0cf9 0x156e2ab855a9653) (w 0x2cae2b981af0cc9 0x1992596c3d31609 0xc415c4b2f9426 0x15cc4f58b2a9663))) (q (q (w 0x2cce2bf816a9657 0x3400b80130de1 0x2cde1e9895e966b 0x1c2259cc61b15a9) (w 0x21145394b3b816a 0x4bc5684a7384ea 0x3d609580f495a3 0x2cf61e980b307cd)) (q (w 0x19fa598c1451661 0xd7c22d4b3f8ca2 0x1d2c3be4b4187ca 0x9fc2bf897c9687) (w 0x2d1e00b82ba968b 0x1d4e36687530ae9 0xcb23adc75b0b39 0x1adc2ec4b498722))))) (q (q (q (q (w 0x4c38746b78552 0x2d2e4608017001a 0x12c44edc9db0635 0x2d3e1e9840e969b) (w 0x1a0a4eec9dd0965 0x24f4341c6850bca 0x2d464b886828d0b 0x2c4e58d8b13080d)) (q (w 0x19aa5a9c28f15d9 0x6b40d784d10bd2 0x249439d86130362 0x2d5630083e08cd7) (w 0x1e025abc2c5062d 0x299c2674b5988aa 0x184c2b8834b0cc6 0xf1409786b696b7))) (q (q (w 0xf4c38846b78422 0xebc1dd87808e23 0xf941af82da96bb 0x240578b5f87c6) (w 0x2d8e32b867296c3 0x19ca073c0e71225 0x2d960d489e30afe 0x2d9e202804b01a5)) (q (w 0x19243c34b698812 0x2cc60098b3096d7 0xf941af800d05b5 0x17fc2794b6d87c6) (w 0xa645764b6f8d1a 0x11a423086cc95db 0x11a4230870296e3 0x1a16342872a96e7)))) (q (q (q (w 0x25625bac5670b91 0x2a7c54e8a4903ca 0x7fc0d44a9d825e 0x1a3448042098412) (w 0x5141104b778ac6 0x157c5bb4b798292 0x2dee5a2828e96ef 0xa925bec6030449)) (q (w 0x276c2544b7f8412 0x2e06139822893b7 0x22bc4028a9d0f59 0xbdc5a34b83904a) (w 0x4c3864b4785de 0x25125c2c8f5002e 0x192c3314b8787a6 0x17c1e2832c9713))) (q (q (w 0x132e2b084ca9717 0x88a5c6c0af07c9 0x24f433f4897912e 0xc745c682ba971f) (w 0xc765c383d305ee 0x12b25c8c1e50b6d 0xf41934b938e66 0x2d9e5b3893a972b)) (q (w 0x134456a81810b85 0xf6c15e4b9784fa 0x12b44b0867c87b7 0x2e6e1c884ae9733) (w 0x27fa5cec6490cf9 0x16ac34749ff8b52 0x15f422a8938973f 0x2e86316863c9273)))))) (q (q (q (q (q (w 0x19cc44b8b330441 0x16e2599c5f70bfa 0xc742024ba38706 0x15c4267431d87a6) (w 0x22ca5d2c6130586 0xb6a5d3c421083e 0xdc1754ba986c2 0xdbc1b584e8806f)) (q (w 0x2eae3aa859e85d7 0x8e04b80230129 0x18ea5d6c48f0809 0x13c427a4baf9372) (w 0x2ec631684f189e6 0x5aa5d9c7330efd 0xb441f24bb585a2 0x49421e892a976f))) (q (q (w 0x163c4c2885e9773 0x17ac171867d10a2 0x12c25ddc3fb07f2 0x2efe0948bbd874a) (w 0x252a5e0c3ad0981 0x28525e1c58f0c92 0x2856310858f0c92 0xc1a3d3c0cb0f4d)) (q (w 0x19244e14bc5870a 0x143c31d49c38ace 0x2f2622783e8978f 0x21825e5c5770ce1) (w 0xfc55d4bcd9382 0x17bc11884ec9577 0x247c4dd83f707f2 0x2f462fd8640979f)))) (q (q (q (w 0xfea5e9c99910a5 0x133a389c4ad0e26 0x2b8c3394bd58aca 0x18ec5d984b097af) (w 0x215c28a885e97b3 0x2f7628f863a97b7 0x2f6628f83a317b1 0x247c49e897b07f5)) (q (w 0xea42e4497b8c56 0x10241c2830497bf 0xb8427443858816 0x163c34142e18b22) (w 0x171c3b184b297c3 0x2bbc14782a697c7 0x9d44fa886297cb 0x2ccc53c49f584b2))) (q (q (w 0x2f9e533866c9667 0x1e1c5f4c5eb0e25 0x2ed61698bb497d7 0x19da4fbc9f70cd9) (w 0x17743404bed8b06 0x1f2c3814bef8c76 0x2a16542890e97e3 0x15ee2bd816509bd)) (q (w 0x244a5f9c53b0c7d 0x2ed41f44bf58c46 0x2fde4b884ea976b 0xe9401481350f51) (w 0x31c4258a2d0166 0x1f12014c7c50476 0x8ec4254bf98486 0x2f365fc8bcc97f7))))) (q (q (q (q (w 0x2f4a5fecbf910c1 0x280a5ffc5e1121e 0x2182134c26903fa 0x18d43204c018486) (w 0x9ec22c89549807 0x301613a8bfa92ab 0x214a4f7c9ef0959 0xcc4318859d1776)) (q (w 0x16f429d85750c7e 0x12b4395893d123e 0x1324278433190ae 0x21642bac62f0a52) (w 0xcc442f859d8b1e 0x217a198c58d10ae 0x13342b38a9516fe 0x1d543a8822f0662))) (q (q (w 0xa0c0eb81970d52 0x206442e8b991226 0x1cac49e881b10b6 0x24ac0db8259095a) (w 0x2f3443286490f0e 0x244c1278bfd1096 0x12b4395893d0c4a 0x2f3443286490f0e)) (q (w 0xcc611d87c4832f 0x2ffc4284197832e 0x21642c7885f130a 0x2e6442b858d0aea) (w 0x19240cb85db0c26 0x247c5fe8bcd10ca 0x2f5a0cbc4ad0e56 0x2fcc2e885f703fe)))) (q (q (q (w 0x163c42f85770a76 0x1d4640d885d0b1a 0x18c442980c707f5 0x21441718bd296ff) (w 0x18fc27f854109d2 0x19f42f485eb16fe 0x1d463e286210ea2 0x1d463a8876510b1)) (q (w 0x21645bfc0c71775 0x185c318862f10a6 0x2eee49e891f0f8a 0x2ff43108b7f0f89) (w 0x2ff45e98bcd10ca 0xb7c1e78bf096ff 0x277438982c50586 0x247c06e80d90636))) (q (q (w 0x12b439786f70e56 0x1afc06380de81b3 0xfe206ec4ad0e6e 0x247c06e80db061e) (w 0x188c06c84ad0e56 0x133c2b4870281b3 0x1f2c2f085ef079e 0x36c02b82df0e26)) (q (w 0x188c06c89db062a 0x217c1d1899910a6 0x216429a852f10a2 0x2eec31f84ff16fe) (w 0x65c431875110ae 0x247c4dd893d0dee 0x1cb4395872f0e76 0x216c4268819095a))))))) (q (q (q (q (q (q (w 0x2ff45e688650f8a 0x133c1aa870281b3 0xb7c2f085ef084e 0x37631183fb0f96) (w 0x374429899917f9 0x1cec48f86f7062a 0x1cac39780db00ae 0xe8c2588b4d0e5a)) (q (w 0x1f1442d884d1032 0x36e06c8bcd10ca 0xcc442582751515 0x37606c84cd0862) (w 0x8ec01482731095 0x374431843d0fce 0x21644cc885305c6 0x1f1406d885f0a5e))) (q (q (w 0x133406c843117fa 0x26fc220402989fe 0x29fc11681731226 0xe4c3a5879d01be) (w 0x1ae438c871b0626 0x31c5e783f9145a 0xb8c31182c506a2 0x1f1442d884d1032)) (q (w 0x36427f8bcd10ca 0xa45fe899910a6 0x2f406286a281b7 0x31638183330f96) (w 0x165416f837706f9 0x25ea06ec93d123e 0x374062864f084e 0xe8c258872b123e)))) (q (q (q (w 0x36c42c852f10be 0x20644cc88530c46 0x21943e2885b109a 0x3641a88bfd179a) (w 0x18fa014c029058a 0x21940148bfd1776 0x25ac27440c5979a 0xb8c06ec3f901b7)) (q (w 0x21640638505098e 0x175c31f858d0c5e 0xe8c3d4885f0422 0x1cac2588bbf0722) (w 0x21943e28623018a 0x3160148bfd179a 0xa4062865f10a5 0x188452d402997fa))) (q (q (w 0x19f42c6859c818b 0xe8c258872b127a 0x8462948858832f 0x26644298623032d) (w 0x21945fe802910ae 0x2cc48d4197979a 0x17f411d884b0627 0x65c42f853b0c7e)) (q (w 0x1f14324843d0fce 0x2ff4014885701b2 0x2fca198cbcd10ca 0x18fa1bbc577129a) (w 0x247c5dd890f0422 0x65c25885eb0e56 0x218c1bb885f0746 0x215c4cc88530662))))) (q (q (q (q (w 0x2ff45e688650052 0x19d2014c0d90862 0x65e3e285f7180a 0x84609a81fd0559) (w 0x10c45fe81970c81 0x184c58b419781b2 0x215c1608331898e 0x15041f088590e72)) (q (w 0x17ec3178bbb09fe 0x2614320864510be 0x2f34432819710c6 0x214406c843117fa) (w 0x10545e940298052 0x170206ccbfd0f8a 0x163c0628197931e 0xdf61e983e086ef))) (q (q (w 0x4943f38269153d 0x47c40081290f52 0x206c3e280d90052 0x77413b402990ba) (w 0x4ac14a82a70d26 0x18b454340d99406 0xa44cc8a3084d3 0xa63e28c011382)) (q (w 0x2b02213c2d107c1 0x2ed4112444180b2 0x8b45c787848a5f 0x215c2c7876d0f06) (w 0x19244c2854110be 0x247c4dd8a468b3b 0x12fc21889f48ea3 0x200422e85e10266)))) (q (q (q (w 0x1e1452183f907fa 0x1064171858f0ea2 0x2704432859d10a2 0x31c12c827510c6) (w 0x13fc31788590f8a 0x214c32086170c8a 0x21545fc88611332 0x8b433f491b8052)) (q (w 0x1c6c3a5879d09de 0x13fc2c7891b0e32 0x167442882e30c92 0x191430b89c110ca) (w 0x216412c827510c6 0x266442986410c5e 0x1a8248dcbf910c2 0x1cc02b82c50152))) (q (q (w 0x5cc4cb86a302aa 0x394071837b0666 0x2e942748a7f01c2 0x1cec3a5810f0222) (w 0x1c7438a87190d86 0x46452184770516 0x215c06b84c71002 0x246c42f853b03fe)) (q (w 0x31c2ce885105c6 0x18bc43284ff10b2 0x19044e086450c2e 0x1f1442d884d1032) (w 0x9cc3f3827104b2 0x206c42e89590396 0x2664429827510c6 0xa442a8bf910c2)))))) (q (q (q (q (q (w 0xdee09982ac80e7 0x290c38d879d17e9 0x11dc431854110a2 0x6ec4008aa902d6) (w 0x225c1108a9910b2 0x19142fb85fd0c5e 0x1f1440d885d0c82 0x2f34432802910aa)) (q (w 0x1cc1538283055a 0x90c430899910a6 0x1bcc18c459d8f8a 0x1641d3858f0ea2) (w 0x214442f841905c6 0x1a8627f85410a76 0x227c0b581990535 0x88c11088590d42))) (q (q (w 0x19142fe862f112e 0x21844cc864110a6 0x1f141218625017e 0x176238ec80110ca) (w 0x1cc38e47e78786 0x4cc09c87a9179a 0x1c7601488550b3a 0x21640dd86a102d5)) (q (w 0x18bc06388970442 0x214c32285fd0c2e 0x21943e289990c82 0x167409c87a9179a) (w 0x1c74152802910aa 0xa63e28c0100e6 0x19fa039c0fb021d 0x16452a416b92e2)))) (q (q (q (w 0x1f140148bfa8b3b 0x131c28084d08053 0x1c761e787128d43 0xff23d4c43308be) (w 0x2c7c31d4801818e 0x2166264860a90a7 0x216e1f0802f07c5 0x1e7c361828b021d)) (q (w 0x12ca087c92308da 0x16342ba489f824a 0x25362d586929237 0x12ea4bdc1211409) (w 0xb4c1f4498f8786 0x168c34649db8162 0x122434949dd8c66 0x28c631b840a93eb))) (q (q (w 0x19e2523c1c502d1 0x18dc4af4a5b84f6 0x2a2e13d867492bf 0x19ca54cc48d0d25) (w 0x2aa62c1865304f2 0x1f22560c135012d 0xed42604b178486 0xacc31583fc969b)) (q (w 0x18c42044b7f856a 0x2ed62fb8640971f 0xd7e1f1835f07c9 0x12fa5a0cb4107c5) (w 0x36c5bf4bbb88a2 0x223c06384190b1e 0x19044cc862f110a 0xade31282b70566))))) (q (q (q (q (w 0x1912447c44d07d1 0xf4c2024b7f89fe 0x10140258408977f 0x2f361b085868097) (w 0x2f4e06882fd080d 0x2f5e31883d30095 0x137a5f8c0d1081d 0x1242054bf98aee)) (q (w 0x133c48c85c097f7 0x2ff65d1832c9233 0x2e463468b910d21 0xf4c5864bff8c5a) (w 0x30160948a049803 0xcba603c2fd081d 0xbe41954c09875e 0x17dc300804a9817))) (q (q (w 0x303e24380c2981b 0xf8a608c20f0bb1 0x15dc5b14c1387ae 0x30561eb8bb696c7) (w 0x12f260bc4c909c1 0x18043384c198916 0x306e1ac835d07c2 0x152444082b71129)) (q (w 0x213427f88a112da 0x1f2411f86451382 0x162215bcb171132 0x14dc32147c9838e) (w 0x2c5e1ad8c1a909b 0x197a60dc2751665 0x258c3414c1d8a9a 0x30861d785d6983f)))) (q (q (q (w 0x308e2ec83830ba1 0x1742612c2d10649 0x5fc2a94c278b5a 0x30ae1c083269853) (w 0x1012616c4670959 0xb441be4c2f860a 0x30ce1ec84089863 0x137261ac60509b9)) (q (w 0x291e30284e1148e 0x18ea61bc3c3065d 0x113c1f04b439686 0x19603283269873) (w 0x27fe19a83b313fd 0xf6a555c2971555 0x18dc20384090602 0x30ee0ee85b887b7))) (q (q (w 0x30f60b082170441 0x64a4c3c1f7130d 0xc1a61fc17703f6 0xc9419783870082) (w 0x310e31984f29883 0x13d427b86370605 0x2cde31b8b36988b 0x311e1428289132d)) (q (w 0x13740e0803102d1 0x214c26741c189be 0xb82429c60f0ace 0x4cc44342e18a16) (w 0x4c00b8720910f 0x1a92624c7d9001a 0x23aa352c3d7015e 0x6a2625c50f0a3e))))))))) (q (q (q (q (q (q (q (q (w 0x19d433881c704a2 0x23d40068b84989b 0x18d41ec8bac970b 0x192413089cc975b) (w 0xe9409084b0939b 0x16162c284e2989f 0x16da4bcc44d12f1 0x12a20f3c1e7071a)) (q (w 0x25ac1fc4c518e56 0x20cc4b5c2e314fe 0x4fc2a685371046 0x315623684ac98a7) (w 0x13b262bc999104d 0x50c09f862705c6 0x25d64ba83fa89db 0x163c41185471075))) (q (q (w 0x50c09f84eb09da 0x113c3384c5989fe 0x3176304822498b7 0x114e22985870ce5) (w 0x20fa62fc2430f81 0x13fc630cc5f0c8a 0x319611f87c098c7 0x178426982c11499)) (q (w 0x1d3439d871b1002 0x29fc17184190e8e 0x20bc41988270c52 0x150c29b89991046) (w 0x318463288190a9a 0x1f0462f883f18c6 0x20060a1813d027e 0x211c419846512d5)))) (q (q (q (w 0x293609f862d0c5e 0x9a43578283046d 0x119453f88470e9e 0x14dc629883308ba) (w 0x50409f8a4d0c7e 0x5062a18644827f 0x107c063813f105e 0x4fe62b88011056)) (q (w 0x4fe09f896d1045 0x18a431f85371065 0x4fc3e042698c2e 0x8fc40c413f84d2) (w 0x2704423413f827e 0x4fe09f87c084d3 0x20fa3e0c3d3176d 0x4fe09f880198be))) (q (q (w 0x20ae0b08545157d 0x13aa41fc62f1099 0x18ac62b484796a2 0x29362a4863c909b) (w 0x1ce44dd8c5904d1 0x20bc309856709a2 0x151c2a088331076 0x210c0a1813d0a6a)) (q (w 0x2664413884d027e 0x26f4276426989fe 0x20bc41985670c26 0x15242a185371076) (w 0x9a44118c651032 0x210c0a1813d09fe 0x19144cc8827027e 0x1924232867c827b))))) (q (q (q (q (w 0x13dc1bf8c44827f 0x9a62d1869e8287 0x30f209ec13d1001 0xa3c54944ed84ce) (w 0x14d65f28aef12b2 0x200627a83870605 0x30b240cc58d0b81 0x16a46104823823e)) (q (w 0x5e417c84f8904f 0x20ce1ae84dc905f 0x161a41dc1f914b1 0x25c40624843837e) (w 0x26f61e98b8e909b 0x13c252cc5031671 0x14cc61f44f18c5e 0x1dbe224876e9527))) (q (q (w 0x2c52553c50d154d 0xd044ff4abf8a02 0x273630a89cc93ff 0x1d4258ac34d16b5) (w 0x145442947518c4e 0x2cbe3098b2e90a7 0x2f62595c1ad1655 0x18a45e74b39883a)) (q (w 0x25d6311897496a3 0xf22297ca1b0a5d 0x13ea1e4c3cb066a 0x2afa1e5c4f70bf2) (w 0xf5c5b044f78c42 0x4fe311813e89f7 0x226a55fc6131655 0x211a595c86100c2)))) (q (q (q (w 0x2a400248478c42 0x5c5984005827a 0xa0455089ac9663 0xb22140c4590166) (w 0x19e24d6c7030dce 0xff2550c2db06c2 0xb8c20c83d1017a 0x150c0c740bd8c4e)) (q (w 0xc426d82da96b7 0x2d8617184e889b7 0xf344464b8f898e 0x1dd448f83f7062a) (w 0x2e8a446c77f0df6 0x237459a41dd83ba 0x15fc13f8678966b 0x2244451872c84ff))) (q (q (w 0x2ecc2594ba38ace 0xb8c1fe4bb38c76 0x15a42674bcf8c4e 0x2f662f785e10586) (w 0x103a5f2c9a107c5 0x2eca610c63507b2 0x119c4644c2d874a 0x119440b4c3d88da)) (q (w 0xfea61ecc3d100e 0x22c261fc4d10bde 0x31163f488df0a32 0x1c4a629c5b10795) (w 0x183c45d880b0196 0x1cbc4dc863b0bc2 0x18ac4624c57895a 0xa2c4e34c598c3e)))))) (q (q (q (q (q (w 0x2aba62fc0cb08ee 0x1e0a630c4770516 0x2f9c35049eb93d6 0x1e9409387e297cf) (w 0x47409087a28f4b 0xe9445847a58f4a 0x5c39a4c638752 0x1ece3d98013001a)) (q (w 0x31960e681d50b8d 0x31253ac29514e9 0x134203496392c6 0x1042034c678092) (w 0x15ac4cb4c69807a 0x4f426984d106a6 0x18dc17a8a6e86a7 0x196169806494df))) (q (q (w 0x31ae327846f0cf9 0x31b6060847107f5 0x4f42378473132d 0x12c41a684ac98df) (w 0x40609e810098e3 0x1a62541c13d1505 0x4f43514699827a 0x1a7609e869c8d47)) (q (w 0x202369c13d0da5 0x4f436a4081827a 0x1b4609e86d08dab 0x1f2a354c13d0d51) (w 0x4f44cb47cb827a 0x2ee09e80ba932f 0x174a09ec13d188d 0x211a0ddc1c50376)))) (q (q (q (w 0x311e263858f0a02 0x1c8a639c3a30b8d 0x234400b800d0026 0x31de351833298eb) (w 0x88455882190e41 0x29f613b8a7c9563 0x1f124f6c41313d9 0x113c3e84c799346)) (q (w 0x312263ec41318f7 0x289c63fc42b0716 0x25f44ad836516a6 0x1f643e18b7b04ea) (w 0x31e40bf8b33168a 0x9d43e187d916f6 0x16bc2158c489667 0xd943198a27150e))) (q (q (w 0x2d1613a897d12b6 0xd945138c7f150d 0x31e613a897d12b6 0x9d43298ab71665) (w 0x31fe2248c489667 0x9043e24c8186ca 0x6fc2c381a909da 0x16d415287c30fb2)) (q (w 0x9d44be83651902 0x18b43ee8b3312b6 0x17845d741bf98f2 0x12b4389872f175f) (w 0x32c4aa87bd023a 0x122424d87d10f7e 0x1a4c22e842b1892 0x1f3c63e8509037e))))) (q (q (q (q (w 0x185c31686350fba 0x10c45a28c790faa 0x9d44be895b06ca 0x1ef20dfcb330fb6) (w 0x119c62b811d12aa 0x1f6c28a861f0862 0xa3c55487d31666 0x31f41f587d90f86)) (q (w 0x6fc14a87bf12b6 0x312224dc95b18f6 0x18d44ef842b092a 0x126c4e087dc9667) (w 0xd9459987cf0937 0x2cce13a897d12b6 0x884304821916cd 0x1a24345849b0f9e))) (q (q (w 0x9d44be81c51666 0x1f0c0df828f052a 0x4743df41bf8fb2 0x1f6c3a287cc8937) (w 0x1d160a38a0a8d13 0xdb42e04a0b8796 0x1dd449e85950cfa 0x13e2599c77d04fa)) (q (w 0x117c3814b458602 0x83c42e4b6788c6 0x158c3394c5791ea 0x1041814c798aba) (w 0x31f612187d898f7 0x320e53d8c8191f2 0xbb638186eb05d9 0x12725f8c30117e1)))) (q (q (q (w 0xd044808b77052a 0x8f443b449d868a 0x32161d48bb296ef 0x3122497c649125d) (w 0x163c4e14c878486 0x32244e089009913 0x320c474828303d6 0x2172645cc7d11f2)) (q (w 0x23d41078c8d847e 0xd041a28c491916 0x320c47486290676 0xa7614e8c7911fa) (w 0xa74280850718ad 0x21da14ecc8311d2 0x137c4bf88778476 0x15740d381a30a86))) (q (q (w 0xd041a28c490ac2 0x23e414e88dd0676 0xcec6248c8d18fa 0x29da0d3c3450682) (w 0x15bc4cb429d8c62 0x10444f8876692ff 0x1a3a3b3cc730746 0x8fc3ec49f18c5a)) (q (w 0x29cc63c485d90ba 0x32020d1c1a311fa 0x158c2af81a713e2 0x29ce0d18b76834f) (w 0x31d445784650ecd 0xd0419d844f12da 0x15743388431068a 0x7ac4cc88c10ac6))))))) (q (q (q (q (q (q (w 0x23d40d389010b1e 0x23f453988f9041e 0x29cc47c8b7f10ba 0x6cc12786d48ecf) (w 0x13443c182e10666 0x24944dd8425174a 0x1d745e181d30e76 0x1d6464485670ebe)) (q (w 0x29042e384c70c26 0x13fc2a183a7166a 0xcec4b68645115e 0x224c2aa83450682) (w 0x1556324858f0c42 0x3202449c2e30629 0x23d40d389010aaa 0xd0410687b3041e))) (q (q (w 0x7ac42e833b068a 0x14dc64641a78ece 0x157c27881a711d2 0x69e0d388e90ac2) (w 0x198a278c0c707f1 0x90c47c45558c92 0xcec62481a70ac3 0xfea0d3c3450682)) (q (w 0x60c014433b8192 0xbc04f82ba8683 0x6cc0db84d0805f 0xd160eb8996813f) (w 0x2a123b3c5011911 0x33455147b385c6 0x1b2436842e985d2 0x266446046c982b2)))) (q (q (q (w 0x29062fe822091f3 0x1eca539c04d17f5 0xc123d9c91f1376 0x164c4cb4a85809a) (w 0x2dde32486649547 0xf820d1c1a310ed 0x12744f8487785b6 0x12762af85631202)) (q (w 0x1e344dd873d172d 0x157e26387850f16 0x1b7c12c837b101d 0x2d820d3c1a70eda) (w 0x1c5c0c2890f0bde 0x1884232813f0f32 0x23d42a4885c86f7 0x266424e46df8c8a))) (q (q (w 0x127625189010c5a 0x12742c7837b11f1 0x23a427f87d90346 0x153445786df14f6) (w 0x316c47e41a38c8a 0x68c468855d0ac6 0x1e6c116892e893b 0x23045c7874b034e)) (q (w 0x150c46e84ff1332 0x2344322854d115e 0x23a42c786210346 0x1b7c4e0890114f6) (w 0xc520d1c85d093a 0x265a0d3c4cf1432 0x31224ec56b0ad2 0x2d822aec62113b2))))) (q (q (q (q (w 0x15743cc85ef030a 0xb8c2c78621018a 0x11e02383048ac7 0x68e3ec81a30ac1) (w 0x19f2278c46509e1 0x12f22b0c4690b32 0x1a7225ec451090e 0x109433146df87a2)) (q (w 0x10cc57044258c96 0x19923ecc4ad0962 0x31212dc64d04b6 0x6c42e0480f8c92) (w 0x10f4511485d8b8e 0x23061618314915f 0x13aa058c0b1145d 0x163c06288d18bd2))) (q (q (w 0x23a6066869c91bb 0x13aa174c17305d1 0x12a20e9c1d303ae 0x10420748f58746) (w 0x23f606686a291f3 0x2022326c64d0cc9 0x2b52480c12b026e 0xf0c19241818302)) (q (w 0x9d415649d98a62 0x1f7c0df87e093e3 0xdd42e04a198f8e 0x2140274a2386d6) (w 0x15dc29e84e4945f 0x17b62f6866296c3 0x13725cbc16f09dd 0x149c26e4bfb8bfe)))) (q (q (q (w 0x316e323868c98af 0xa3a62bc4c918ad 0x68c0d4428f8346 0x21e0d180868353) (w 0x280a146c1a30519 0x68c34f4a038346 0x9b60d1826c8d3f 0x25624f0c1a313c1)) (q (w 0x68c13b49598346 0x294e0d18a5284ef 0x35a54fc1a3153d 0x68c57140d78346) (w 0x278e0d189e295c7 0x2922578c1a315e1 0x68c0064a498346 0x293e0d18a4e801b))) (q (q (w 0x7f24d7c1a3135d 0x68c00941fd8346 0x5e0d180168027 0x1ada3c4c1a30f11) (w 0x68c5b246b78346 0x2db60d18b6c96cb 0x2a725a9c1a316a5 0x68c1044a9d8346)) (q (w 0x14d60d185348413 0x2d1a5bdc1a316f5 0x68c06c4b478346 0x8460d1821081b3) (w 0x261a626c1a31899 0x68c59849878346 0x9a60d182689663 0x282a53ec1a314f9)))))) (q (q (q (q (q (w 0x68c3a24a0b8346 0x1ac611986b08347 0x1d163e881330f7d 0x19b263cc00d0e51) (w 0x9923bcc8a30ef2 0x4c38f42658d52 0x1de263ec00d002e 0x159c31d8777124a)) (q (w 0x83c57780d68ef3 0x320e138828e9903 0x24043f781330fc5 0x5c0098c788fc7) (w 0x5240a2822498f3 0x13b432b84529913 0x7dc5288987135e 0x114e13a89f11316))) (q (q (w 0x305a4c5c2990351 0xb941fe49f18a5a 0x305e26384d294a3 0x1f9a528c0cd14a1) (w 0x159c26a47e78a96 0x27c60b089f089ab 0x175a36bc64b0dad 0x3104645c3c30a96)) (q (w 0x452620c20f0a96 0x261c0ca4c8d8506 0x323e0b084ed0a8a 0x35a648c2030519) (w 0x2de42294c93930e 0x32562cb85c288a7 0x2f2c29f857717f5 0x2fee3ef87db0fa6)))) (q (q (q (w 0xaa264bc34d0629 0x200427c4c998412 0x1e7434044f98a6e 0x6dc13248018e36) (w 0x211a64dc1d704cb 0x246c4394c9d8b1e 0x288248dc0c50cfa 0x25243c1415d82ba)) (q (w 0x28862d384f49293 0xed61da83bf0f01 0xefe0d48a011555 0x2a5a555c03f1135) (w 0x14fc26f4a978b1e 0xce42504c9f8aee 0x328e09a82a29943 0x28ca652c5490c89))) (q (q (w 0x159c0d34a139426 0x2c7464a41a78746 0x329e0d685c2992b 0x6a2654c7390d41) (w 0x88c114821702b6 0x32b608f87129957 0x32be4d385f70c7d 0x164e2c9817109d5)) (q (w 0x32b24bfc56d12fd 0x2bb45784cad88ce 0x11fc244878095db 0x29363168a4c95e3) (w 0xcac197837f060d 0x32ce17184f69963 0x188c23982e701b9 0x32de1728c76996b))))) (q (q (q (q (w 0x1e1a65cc5f909c1 0x5ac56a4cbb8bca 0x32f60a686a082d7 0x190a65fc1eb0b8d) (w 0x9641034cc18a86 0xe8c51b890e840f 0x36e2f480da946f 0x11942b182e3121e)) (q (w 0xea4259490f8b1e 0xef42614cc38252 0x13e631784f8998b 0x1e0235ac6c70d69) (w 0x3f403946c78706 0x15d634a857480e7 0xb8c2ae80db07ed 0x12c206dc6230b1e))) (q (q (w 0xa9a2aec5c10ec6 0x1a5609982ad1922 0xa3a3b1c1db135d 0xe2c5434aa99552) (w 0xf2a648c6530d1e 0x1a441d4cc78b4a 0xa942bf828c9077 0x145c4814cc98ce6)) (q (w 0x59c2704ccb91c2 0xebc2ec42d585aa 0x195410482cf1662 0xa2598c4df09ba) (w 0x2fe44184247848e 0x5140a5881b0a36 0x2b345ed451b89fe 0x2d8c2ff8b30959b)))) (q (q (q (w 0x232a598c577156e 0x63a5edc8d30a2a 0x5840ae89870346 0x23720aec4c909da) (w 0x1f4a0d1c9bb127a 0x1f0c3e687db1662 0x40c038810089db 0x40e17883ca8203)) (q (w 0x14840bf851b1079 0x14861468c988a37 0x5c00680130e0d 0x237c28488da91bb) (w 0x2d8e5b182089663 0x2e625fcc2f1198d 0x15fc0d44c998b1a 0x17e40e08ab6998f))) (q (q (w 0x70629d85770bee 0x289a14bc2971315 0x2a44350498b8b6e 0x2a461ae8794944f) (w 0x2b9a4c5cc911315 0x2a443384ae78c4e 0x2a8e2c88aa29523 0x2fe2610c48f1841)) (q (w 0x188c63545318a62 0x2f6628b8bd897f3 0x1552635c6191739 0x4b425e45558c1a) (w 0x208e20a8822897b 0x2e3a636c3cf18d9 0x18345ee4b8f8c4e 0x1d9e310876697bb)))))))) (q (q (q (q (q (q (q (w 0x2e5a497c621125d 0x10542784b978c52 0x28d630a8a3489e3 0x28ca2b0c6210ac1) (w 0x184c26a4ccd8c1e 0x9b613683be89ab 0x29421dfc6131465 0x18a42c94a338c56)) (q (w 0x2946236897a8b27 0x317a5bccb791955 0x189c3d94c5f8c46 0xba631582e88f67) (w 0x25fa176c2b305d9 0x155c24e497f8aae 0x576296815c893b 0x2a8a0d1c6210345))) (q (q (w 0x189c06e4aa38ab2 0x158e285856281bb 0x28da487c627121d 0x142c06d4a378822) (w 0x32ae20a8cac81b7 0x2e8a513c501144d 0x14342af4ba38a2e 0x20608d80808abf)) (q (w 0xd4a3bcc60f0ef1 0x26142c343538ab6 0x216c16d8675038e 0xf841b0864509ae) (w 0x17dc22786710bf6 0x14145c744d78c82 0x114e13a84528ab7 0x243a338c1331901)))) (q (q (q (w 0x304655490f8822 0x1de628a8778971f 0x19d433c8657198d 0xebc2d685d69903) (w 0x327e0b08c9e9957 0x32b64398a6310f1 0x210e33988430559 0x2ec2583cb0712f9)) (q (w 0x14a626485290b5e 0x2de241dc3c51075 0x14944284bb193c6 0x1f1428887d4998f) (w 0x331c28c88568a23 0x146c40d45258a4a 0x215e1d68c188a37 0x3066438850310e5))) (q (q (w 0x331e3e985030fa9 0x2bfe4f18aff0351 0x333e28c85031155 0x333c454850f11b5) (w 0x21242d18a5c999f 0x282a52ec1470296 0x6842d38a9318f6 0x5c00682be8343)) (q (w 0x20845984a0b8026 0x22c428488aa9043 0x2cc626b886e9527 0x175a52dc45914b5) (w 0xb41f44c7b8b4e 0x334e16c8a2919a3 0xdac59485eb13d9 0xd161ba834486d7))))) (q (q (q (q (w 0xdd6264852b13a9 0x16062c082d709c5 0x6b60da81ad0b91 0x6d615387630559) (w 0x6a23b1c44916b1 0x2c343c041db83b6 0x10a24f6c6010caa 0x10a623783cf0c9e)) (q (w 0x1f2c1e78bd90e05 0xd6416d4b5987f6 0x8ec41f887a99ab 0x8fc4254cd78486) (w 0x265a66bccd70476 0x8f43ee4cd98692 0x1f1266dccd70f8e 0x336c3e3883f0472))) (q (q (w 0xcd46504cd799ae 0x2b7620d8adc9943 0xd1c00980170571 0x32da66dc2d905ae) (w 0xc6e18d83190586 0xc5a165c6e90595 0x4cc401434b8696 0x200e31189c68dd3)) (q (w 0x271e224845518f1 0x13a19dc3d10675 0xe3617f84fd071a 0x31e61ac83830025) (w 0x1d6a65bc2b91871 0x15fc290475b8daa 0x148633a86790cae 0x2eda66ec2db1871)))) (q (q (q (w 0x15dc168853d186a 0x11241ea83e0986b 0x338618587cc99bf 0x1482671c23b0fb9) (w 0x1eca290c4590256 0xe6c4604ce582de 0x339e12187c69183 0x882674c2430fc1)) (q (w 0xa343018ceb82b6 0x9d410789a31992 0x1edc02c88b29993 0x218611f886099db) (w 0x67414d4cef8fba 0x8e40144cf18332 0x32c06387be99e7 0x18f62a3863c99eb))) (q (q (w 0x1f82545c4591515 0x136460d4cf78476 0x277260dc2750c82 0x5bc53f4cf988fe) (w 0x14bc580822499f7 0x24dc5e486090afa 0x134a297c44f15b2 0x54628e8151058a)) (q (w 0x1f42269cae31901 0x115463a451d8492 0x309c57149378892 0xa4c4fa4b01841e) (w 0x1f542ad87cc93eb 0x309e11e8ce69793 0x320620d84170f99 0x5140a482750441)))))) (q (q (q (q (q (w 0x33f611e87c699cf 0x3376227885b19b9 0x27d242ac24110a9 0xbfc27e45b58b6a) (w 0x28620bdc5b302f6 0xbfe33d8661047a 0xb842d9c3cf18ed 0xbfa170cbcf017a)) (q (w 0x312c54942ff8486 0x584301822093eb 0x12ea549c275134e 0x27405b4c77875a) (w 0x33ac2c38aac99ff 0x113c3ca860304ea 0x3d607a81089a03 0xaf2084c74b151d))) (q (q (w 0x1cec65e4a8f868e 0x341613f8afe9a07 0x1f52290c27b0a41 0xa2683c7f3024a) (w 0x4743de4d098482 0x12ca685c4ad1046 0xdaa686c39b0876 0x8040d4436b8c3a)) (q (w 0x1f6c50287a08403 0x1ef409387a0940b 0xacc15a83f69a1f 0x158c2f580da8567) (w 0xad65aa867481b7 0x23f22b1c16f0345 0x12a219dc2b30676 0x254247ec39f0876)))) (q (q (q (w 0x12c25aac59105ce 0x24f448f841306d6 0xdae3bf87330eea 0xbb2688c3d107f9) (w 0xd61fb83fb006a 0x134a689c91715cd 0xe4421885d70b4e 0x63268ac4b1095a)) (q (w 0xb7c5ac4d17841a 0x247c49e8d1296b3 0x32606488e89a27 0x23a62ac855b11cd) (w 0x29fc35981d51755 0x34420eac8e90ab6 0xb0c5b3869d0192 0xb8c1748315058a))) (q (q (w 0x1bec3ba89bb123e 0x2ebc3cc40c98efe 0x32c30e8c5f07f6 0x1dd43ce8bee85d3) (w 0xa0c174891f0e36 0x187466489a30f7e 0xd2474c2750f86 0xa8c1418be1122e)) (q (w 0x28141d1812f041a 0x1ccc2588c7115f2 0x1dd43bf836b127a 0x11943eb84130c3a) (w 0x32743ea40358fb6 0x1f4c117823102ba 0x177c2f0860f07f6 0xba43df80350c76))))) (q (q (q (q (w 0x11943e184130c3a 0x1f6c11e87c704ea 0x1f4c0348c8e806b 0x18ec1d1860f0f9a) (w 0x1cac3ba84b1140a 0x23a43ed8035123e 0x8f43e382810f7a 0x18743e187e108ca)) (q (w 0x90c17f8d090826 0x20ec57186b6806b 0x45c2a585211a1e 0x10c4628436b8f86) (w 0x7243ea86770346 0x2440b681790722 0x174042818d012e 0x2d405786030e42))) (q (q (w 0xa345d8815b19d6 0x8343df82a30522 0x1f6c3de8d0f023a 0x1f1c13a88e90502) (w 0x1f0c3f08465047a 0x45c17f8d090826 0xca201ac243006a 0x18ea042c54505a2)) (q (w 0xfcc27440918c1e 0x177431d40978bde 0xca62a289d48347 0x2c045fd83bb18fd) (w 0x13b42bb82d11822 0x139c3308cc70f9a 0x13fc3e185030a12 0x13b668480350a1e)))) (q (q (q (w 0x13b4284823d10f1 0x335c3ea44ed806a 0x21ca276c4ed0a43 0x90c27645df847a) (w 0xd741ac84dc89db 0x327c13a8abc86b3 0x34241aec7d302c2 0x140e12180350a06)) (q (w 0x24f462f46b789da 0x1efc68a872b123e 0x2864664820f08ca 0x104c33087d50f86) (w 0x86c01a84ff1a12 0x200a35bc6b709da 0x1cac401c91f127a 0x90c35b483b8506))) (q (q (w 0x9d455e83288d6f 0x139c41089f502c2 0x1f0c0ae89b68653 0xd412183290faa) (w 0x1adc0aec4ed1a12 0x1f5428487da8653 0xd411e8c1889db 0xd428787cc8d6f)) (q (w 0x296c1e287a491d3 0x177c474836b1822 0x1adc2bb803509fe 0x296c3f545df9a12) (w 0x23a652d8d068f4b 0x304452d83c50f45 0x4a4474850f0f4a 0x1adc2bb85df024a))))))) (q (q (q (q (q (q (w 0x143e01a84ff1a12 0x140c2efc2430fa9 0x1ef2281c3290a1e 0xa043e6836b0936) (w 0xca466b835d0a32 0x90c2818d09006a 0x7ec63d403582ba 0x33ec435415d9a0a)) (q (w 0xca6425887310e2 0x4cc32a8cab0941 0xd764d3895b03fe 0xdae1a0803510a9) (w 0x126e19780410649 0x1efa250c0350fa1 0x33f4338895d18be 0x18ec3ba891f127a))) (q (q (w 0x113c30e86611902 0x140e3e9860f0f86 0x26344c7835d184d 0x1f0c26985030a96) (w 0x113c1b583eb198e 0xe842e0435d8942 0x32045a18bc88a07 0xad2287c60f0c3a)) (q (w 0x19c66808275059a 0x163c287823d0f8e 0x1f4c3ed82ff0fc2 0x1284227835d1042) (w 0x207217fc24306d6 0x113c338435d99ce 0x19c605a87208a1f 0x1ade1d783bb0019)))) (q (q (q (w 0x13ba3d1c05716ad 0x13be4dd8751046a 0x187423b880105d1 0x113c54987c685d3) (w 0xbfc1b5823d0942 0xbfe12187d50486 0xfe2250c2430941 0x335c17f47a596b2)) (q (w 0x17ec29c882e9003 0x2b5c57f48218c0a 0xa2c174482f93c6 0x114c4d387450c8e) (w 0xd43308c8112ba 0xdac40084a1089e 0xe9c50e40358486 0x14e41e1815c85d3))) (q (q (w 0xeb461d89c488a7 0x20841e5832d1106 0x215617c817900c2 0xd467384530a1d) (w 0x2004250844f05fe 0xecc0d0403586d6 0x9fc2998d0502ba 0x2084644877282bb)) (q (w 0x114c42a41a195b2 0x2bc05a87c30e42 0x68629c844f0342 0x57441885191049) (w 0xfac622852519ae 0xd4250844f05fe 0xf2c17c89a082bb 0x169c29785d703b2))))) (q (q (q (q (w 0x146c56683c31a0a 0x68213fc4ff089e 0x57401a827f0486 0xd617f84a11002) (w 0xdac400844f1525 0x2ba201ac0350942 0x245a0aec0290c8a 0x1e6c4b58ae7045e)) (q (w 0x1d343a584650e36 0xca443f816f0822 0x2704656886f10d6 0x16f40148a6119e6) (w 0x5760ae85530aa2 0x1f1a0d0c46501b5 0x9fe014823f19e6 0x57217fc6a90db1))) (q (q (w 0xd43ee415d8682 0x2182194c15d1836 0x57460d8329006a 0xca601a8cee82bb) (w 0xdae20884150f99 0x5760ae8a7b0651 0xca632882850d01 0x2b4a229c48513a5)) (q (w 0x169457244a1816a 0x149613087868a37 0xc12235c46b095d 0x1026204840b092e) (w 0x1a842ad81531545 0x1c5438c873b0e96 0x19342f5864b07fa 0x189c2b386130cca)))) (q (q (q (w 0x1e1439c8ba505c6 0xa240b8816a895f 0x99c104416b8c4a 0x14be5778a5301ae) (w 0xce419f876f078d 0xf0c2138a90878f 0xf542228655078e 0x111425f81310976)) (q (w 0xf1e0d280f08263 0x2b6421782530209 0x19d4222865507aa 0x4c422284bf0caa) (w 0x5240a5860a820b 0x52600a83c68263 0x10121e3c4d70fb9 0x120c63b444585de))) (q (q (w 0x194612487ce8aa7 0x111236cc73b1649 0x120c5e044458906 0xae45a389d89003) (w 0x5c0068b8518fa 0x120c5a648218026 0x41623e810490ab 0x32dc009844f0aa5)) (q (w 0x4cc0694861820a 0x441a388011282 0x20041e988609003 0x17dc57a4105820a) (w 0x41660081049003 0x17b2430c00701a5 0x177433645ed8bc6 0x165434146698cd2)))))) (q (q (q (q (q (w 0x142c449466d88d2 0x16bc17d8c429107 0x16e634585b89127 0x1cec0c2818109a1) (w 0x163c50a87970f32 0x159c30984c7101e 0x59c5618a288303 0x9c41338c928d17)) (q (w 0x101234ac3410d2a 0x1012474c5fd0c12 0x2bca48bc2bb057a 0x192c4bf495d873e) (w 0x263621e83630cce 0x12ba4d1c4110341 0xa9a257c505098e 0x2b9a4e2c13704ee))) (q (q (w 0x2de24ecc3cf08de 0x1bac36849e392b2 0x51c2ba8a64940b 0x8e43724575833e) (w 0x262e316898a94a7 0xb8c1d184111459 0x194c1e9813094b7 0x2a461a88c9694c3)) (q (w 0x298211ac2350ee1 0x194c55b4a618c6a 0x2ade1b989969547 0x52c0a2853d13a9) (w 0x2b4e0938bbc959b 0x1b8256bc2610031 0xfb440746e1889a 0x1d1c3a587010f36)))) (q (q (q (w 0x2b6626386491966 0x602572c9990e1d 0x32941a04ae78a0e 0x254e4a98c6a95d3) (w 0x16240a581451471 0x8fc3724a3989be 0x2bd616f83f895e7 0x51c317881909f9)) (q (w 0x206628b83a30296 0x15a440c863b1135 0x1d7c3bb8703106a 0xf3c16e82e305be) (w 0xfe43e5873b0bc2 0x2c00a87a507f6 0x18ac41b881f0022 0xe2451545698a2e))) (q (q (w 0xb74181837f141a 0x7ac0f988190e6a 0x57442285670b92 0x2c00a84f90dca) (w 0xc240a581470022 0x1be426683eb0746 0x244420871904fa 0x18ac28b891f0eea)) (q (w 0x1cd40288d1683e7 0x33ec09483191036 0x7cc38f87c305c6 0x2c00a84b1022e) (w 0xe8c0a381450022 0x1cac38c874b0df2 0x21020f9c517123e 0x4401a815d09f2))))) (q (q (q (q (w 0x13e61f5814b028e 0x210439d875f1031 0x21142b38853099e 0xb8c162883509f2) (w 0x15a42f085ef05ba 0x145c0f983fb07f2 0x7ce3158309099a 0x15d453285290605)) (q (w 0x2d6a181c1470022 0x8fc39a881b041a 0x1c7c3e18a5b0252 0x2c00a85bd0606) (w 0xc240a381450022 0x4a60f9883107d6 0x52c0a2819b1471 0x14b412086e4828f))) (q (q (w 0x18343b88835028e 0x4a444d85bd0cc2 0x20c400880150016 0xd4422414b83e6) (w 0x54094889b0296 0x572094c0110016 0xd4420883f0606 0x31c3e1414b87d6)) (q (w 0x90c39041298252 0x4400a800b0337 0xbfe17f81f483e7 0x70c19c842d10ed) (w 0xc0e4cc88408387 0x54094870f03e6 0x4c2094c0110016 0x1c3c1e986310386)))) (q (q (q (w 0x2c00a884908ca 0xc244e081a50022 0x10e41df41318252 0x1d5434b86b30c8e) (w 0x20d42d082950c66 0x207c23380c90ffe 0x2494212845d106e 0xde42c686130eee)) (q (w 0x17242e081d10252 0xe8c28b877d04fa 0x7d2064c67b0ace 0xac40e41a58dba) (w 0x1f944cb812b04b6 0x10f421c825907a6 0x1ffc3c1870f0862 0x11b432484650aaa))) (q (q (w 0x184c2128837103e 0x2c00a86f10ace 0x43406941c38022 0xb7418a82c308f6) (w 0xf4c49d8635080a 0x70c42480c90e1e 0x170455f837903a2 0x1bec13e84250b92)) (q (w 0x1dfc3be873b124a 0x226c30f8bdd0eee 0x145c30985670262 0x4400580150de2) (w 0xe8c1848837103e 0x326422812908ba 0x226a098c1d10b81 0x1d2437241c383e6)))))))))) (q (q (q (q (q (w 0x540f988410a86 0x3240a380110016 0x90c44d40c98b7a 0x210414a898a828f) (w 0x119c01a814b0ffe 0x52e0cf8a611052 0xd720cfc285167d 0x1c3c18180c9047a)) (q (w 0x3240a5884908ca 0x4400580150b7a 0x2102064c1290612 0x32420e841115ca) (w 0x326008800b002a 0xde275803709d1 0x24ba094c4331711 0x2c0e1414b8506))) (q (q (w 0x20944b68011002a 0x2c00a8af30192 0xd02064c7c30022 0x32441681c392da) (w 0x1f0c20c8ae483a3 0xc0e008800b002a 0x199449781b30279 0x24943cd8ba50d42)) (q (w 0x1d2c65a846f0e76 0x131c06380dd0e8e 0x32cc2c786490f86 0x20a4424871f05c6) (w 0x19044cc862d0c5e 0x207c008800b002a 0x184c2b38517106e 0x32441684d7108a)))) (q (q (q (w 0x2c0e887070606 0x5437880150022 0xd020d9c0110016 0x6cc064882d0282) (w 0x6ce2418bbe8193 0x163c32489490b85 0x12fa0e8c5670a02 0xc5623e83038886)) (q (w 0x3240cdc19b1135 0x32600880150016 0xd1a212c4511659 0x133a23dc44d0886) (w 0x92444d430b8616 0x2664643889a89d3 0x3241a18337067a 0x13e622883e089d7))) (q (q (w 0xcf41a1896d11b9 0x66e0cd80c9066e 0x66c372823f0e41 0x2cd44f886e48337) (w 0x142c28b85230e3e 0xcdc19e82b90686 0xb82291c19b0192 0xb86313891f1376)) (q (w 0x2cd4294c54313c1 0x1e141f08431077e 0x1c2c324858f0ea2 0xafc2de87091382) (w 0x106441f871f05c6 0x148c39080c70336 0x13ac5a582b9057a 0x3241a18337067a))))) (q (q (q (q (w 0x194c22e8bfe8a47 0x684092870b14b6 0x135c1408c750032 0x1c7c2de80c70a46) (w 0x66c3908419107e 0xcdc19e84eb1696 0x1c8457980c90686 0x1a8410e86648033)) (q (w 0x1d1c39d89250e02 0x159c30a86491966 0x1c2a10ec4c70c4e 0x1c7c10e85239382) (w 0xd0c19e84eb1696 0x1bc400c87290336 0xae419b86610a52 0x20fc2de82bf0192))) (q (q (w 0x1e542188a368ad3 0x194c5ff8cc108ba 0x135c63a890f0e16 0x20fc38f850b0b7a) (w 0xcdc19e84eb1696 0x1c240cd80c90686 0x30e463a45758ad2 0x18b438581a10b43)) (q (w 0x1c2441f871f0aea 0x2d2c15e82b90ad2 0xd0c19b833d09d6 0x1bc22b4c19b0192) (w 0x1c24294871f043a 0x270461c883f0e16 0x16f42b4841118ea 0x2d2c15e82b9057e)))) (q (q (q (w 0xd0c19b833d09d6 0x64394819b0192 0x12bc27c8ad6843b 0x36c4dd8c7507ea) (w 0x163c56c8cb306f6 0x2d2c15e82b9055e 0xd0c19b833d09d6 0x17cc00c87290192)) (q (w 0x66c28b85e10bce 0xafc29486f10a46 0xae410e87090b7a 0x1c7a10ec0c9066e) (w 0x148a10ec21d107e 0x20fc38f84110342 0xcdc19e84eb1696 0x16840cd80c90686))) (q (q (w 0xcf415c8343043a 0x294c06482bd066e 0x660a380190e52 0x9741318c95132d) (w 0x1c820cdc43f086e 0x120c02540198032 0xabe23e804a843b 0xfd62f285eb07f9)) (w 0xc94257c83313c1 0x9d7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159953224739758086),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,80273342496881),(16,130868728892618215167950853),(17,7674638256168252850309),(20,1376296),(21,564567156582745544208336289949),(23,7342691439533838475398),(26,16979533911),(27,59489565169092874325779411905010057288),(28,129659876868988179732037639),(35,1035941177416278159),(37,1108007568553951367),(50,936859236700397701),(57,708130115659372115451963482134),(60,108313439240333),(64,389300641935232441916208542080267184160785),(65,2454463750954141690464541191045137),(66,8449545644995675234440),(67,4422080338314117699579800034803847),(72,13872496543862660833368),(75,886400735498763035596999549011),(77,1022563257273840241868556894227),(79,107598678058756990325727277),(81,7932901679850289528979),(85,968373436358566035),(88,125908846616709),(93,1787965337627713540),(94,12618036865012607426579),(97,999917328266420359),(98,14093884496544566927454),(100,1335409),(106,14362591383),(107,1013406684725657759),(108,1148539961643098269),(109,38387564200847579227545673),(110,2231322579063310946033274303594518),(115,2576175540340474259280834415018016),(118,9224371956933029240979),(122,4462669911486872354917104068214924),(128,3166850113202627106908418604445470220431294481),(129,8781695141206782714022),(130,9335065929424181543044),(132,13245334249909587853343),(135,38388006895649661806395414),(148,14020088509751603503195),(152,111225344855152482161401903),(158,314468809833471633322033012780),(159,14093884498193632993367),(160,16711983273),(161,589329584920792349826102902918),(163,1116972980930379801),(164,89620802142363),(165,14094172729670303096935),(168,107598678045244540498288645),(172,10773132750418941878276),(174,1139536063473451095),(180,810742502202318980),(181,38387896273771601955954735),(189,9076838540037728886919),(190,126455515504774),(192,2576175540341064600133237581004841),(193,1843241),(194,3449191),(203,14130714927699797540944),(205,2341928568337640723942144062690717826576502920910723325981),(207,1720444884563640379),(208,38387564200849228494987337),(209,13872505552712122564696),(210,15089657353967874932752),(211,170160459558577920281647469926857583411268),(212,102266259734690),(214,13577312602188096577573),(217,1108009217821368518),(218,1139531664621584544),(220,130870204740245898366582796),(221,8892402627796626940069),(223,140204712566808),(224,76473745681695617137934504),(225,16711950537),(231,14093884494344268161071),(232,38388006967746293205008432),(233,108203214755541699262930991),(234,3992146471252161624255490651304732565120294978),(237,860289795288826018),(238,1144046262788169905),(243,131957436235919),(249,1335417),(254,102266460979345),(256,8892168410377017901201),(259,96767761178685),(260,132503634845858),(264,846778995399958673),(270,9076811512392852299911),(282,299616552156283516154450272295),(291,11275280437),(301,14020088509751603191861),(306,32947139568993738032529436),(308,631425591254555267487008948396),(310,77075699505508196780597405),(315,103915527094429),(318,3481969),(319,1474728),(320,16980025501),(326,105014904504479),(327,140200551743650),(331,1148522919883980959),(334,136904567349449),(343,9076811514592211124359),(345,12618104422856315822147),(346,139102986469564),(347,67),(348,887298196832829572),(349,896305396087570564),(350,950348591616016516),(351,124804368744580),(356,1459208065542299652),(357,1747451636101980164),(362,8560320698774204096645),(365,1026932878649892996),(368,309053613260836765115660662494205289561491955838402564),(372,153824911597242194916258282357250884509704),(373,108203214755541699263078479),(374,262474119257666047147497807878),(383,32038674262801896899411984),(385,123709958086816),(386,1035941177416278150),(387,1035945575865442438),(389,7220825053633943386428761229041735),(393,12148162717),(394,123709756727456),(397,245448422574926069058715598029328151317532899547348996),(398,74357535088955371162083490),(404,1720444884563509307),(408,107599010140684363347304516),(409,15053020595190753755202),(411,923326993851793540),(413,1012738319646873103806698283012),(414,932334193106534532),(416,1843368),(417,986377388634980484),(418,2251609936497299083896645445173292),(419,119860593524899),(421,812120101089511231571163136008),(425,3969690555134157295794631275832246199942234148),(427,126941195970631135958433804),(428,1044961022799651021),(430,16979877940),(431,14094540948),(433,14020088509750529450013),(435,1067447680156934276),(437,109957673066583),(442,127008962584740),(443,314473646385435442613838397520),(445,314474552969101674194794111049),(446,14765711556),(450,74357424376962982666748038),(454,609136323133350497794323972231),(462,126035128835749417312296977),(469,2271892346101135253292025345753104),(474,9150598490336890331256),(479,14020088513050473963612),(483,139103321391128),(484,1080987069898621072),(485,1071984270166769830),(493,8523395679379461947524),(506,12618126937555850543126),(508,12617996333166656798742),(511,12618009843414641926169),(515,122060220711062),(516,609136020496080754006604038278),(518,1148536115969646727),(530,123709488013469),(531,125908847050953),(532,15495837029652341907482),(544,812122821762932697843544301585),(546,9076811512392852299977),(553,1148553160010948758),(565,106389051208812818512216095),(573,123709890871459),(589,1044949476249731207),(590,279807395833728110513388732462),(592,125906229543045),(599,76171182117838041390915780),(606,1013428127618293917),(613,15436906723),(617,1139543211641258146),(618,107599010140684363212816420),(619,16980582625),(620,1139547610291863733),(621,1049450876786745509),(628,9150242659781671559193),(629,623994323909329235073845215428),(630,1080990362527146008),(631,8376927353406708660923870835425343),(632,12618144956902162350105),(635,13208440776058035019846),(636,123709152592029),(637,125357748822163),(641,111225344864161882050240529),(647,76473413554725099473903785),(648,1035920281392979992),(653,74357830281905344760897734),(654,123153423269941),(656,12080431128),(658,20771662175342365051649850820803166237),(663,8892344052960837501087),(664,1085494517682479270),(666,1148550408278655136),(681,1013430876867518665),(682,14020097521899533074524),(685,13208364209366677250121),(686,2292184664666116030829683314130976),(687,7727890247903576009709022910128169),(688,14093884496543895789647),(689,124826276857169123925016617),(701,8892375604550803300525),(704,1139536614974398628),(706,8449626711987856973988),(707,1080994217999302828),(708,1135039063399170220),(709,1135037413527748780),(713,13208377720715449483311),(718,812122821762932697843678519313),(719,13503584177088541343790),(729,2150150844642001512495151921020932),(730,140202833731759),(731,1080995317645164718),(732,8855513638300898812078),(733,1144045712428351662),(751,15436030054),(758,1711436585126035507),(762,128150638416193211930918962),(798,136905708413129),(806,14020088509751603200059),(808,117655865049141),(814,9076816018191838306482),(815,16712007895),(820,1711436585126035516),(821,126035128849273411609174061),(822,14093884491595690663998),(824,815233455969320984),(833,1720444884026638398),(834,1589840494832894014),(836,1080973871396036632),(837,1044961019779252357),(841,140203706269886),(842,123707206156447),(844,1751936540138848260),(845,104464342556721),(846,1787965337157812228),(847,76171219038349435975631020),(848,107598678099293235598630948),(849,1842008532686258180),(850,99516138307731),(851,124521868339641412000743429),(852,1751958533056086060),(853,15385147574505182036028),(854,14352044320389790793794),(855,3547447),(856,1022575349041176426090307510311),(857,14499618272979467206722),(858,2400521),(859,1085487370991116421),(863,3547417),(864,3547421),(865,3547423),(867,9150661540731674001528),(868,262460819671553603842240454660),(869,3350821),(870,14942340130748496445506),(871,8855473082259450224692),(872,1783483730447679532),(873,1819512527466643500),(874,1842030525603495980),(875,126035128804232467466305562),(876,126034796825896133352792132),(879,14647106653327127003140),(880,123708817088672),(881,9408965508355497582782),(883,3252549),(884,1013408883009814558),(885,3252551),(886,3318085),(891,3449161),(892,3481929),(893,3514697),(895,129661795582611912733114394),(896,126035018231867610875183154),(897,14610298737421724516418),(898,127243944051482240049889330),(901,1143994578694602878),(902,1080944183911415920),(904,127008492937417),(905,2393564522011669832017055712542742),(907,3449175),(909,3514711),(910,2393564522011669845528404686012438),(912,80273342496792),(913,1008886589873487968),(914,120960709066900),(915,103367696007569365969592390),(921,3514721),(925,3416421),(926,3449189),(927,3481957),(930,88517128732696),(933,3481959),(936,1022571721747150195846537592854),(937,2271899778577775274351287710793772),(940,38388006967746293204910118),(941,277332120402588641210264829996),(944,9408970012502665863330),(945,1139547059999326328),(946,16711999717),(947,38388006967746293205024816),(949,16712007911),(950,38388006967746293205008422),(951,139104395944136),(952,36574286151890077655572502),(953,9335065921724982919302),(956,3671482606295977325805707260035160),(957,1085493419378811016),(960,1117012568181407864),(961,14020088513050473963580),(963,2535603292888472296343975930331168),(964,1148541615004549255),(969,3137893),(970,9335178533160573698252),(977,812120101569158100485778120709),(978,32522225018673593348898117115195992547684008509444),(979,314474553079768619037713752093),(980,309520676712101926535528972310),(981,8892344063958369771656),(985,1022569908321500267456127115302),(992,125908511432852),(996,1135039063399170237),(1004,67797767502730360792979215978949263392),(1009,88517128732700),(1011,8892393616748611764393),(1012,1026930674324349033),(1024,138003139313814),(1025,124826276771591933837950998),(1031,14093884498193834369118),(1040,4564081967666118052877509807964262),(1041,12986944727638752878617),(1043,9408924972659309617328),(1045,8707894637619112747177),(1047,9335043392732535234722),(1052,138553766912117),(1053,106694750809236017345388566),(1055,16711999657),(1057,76473782543651418662207648),(1059,314470019275912684102266372134),(1062,13245334269153927553118),(1063,1085491220154384591),(1066,1013428127551193233),(1067,8302025738900263403679),(1068,9224480049372071608498),(1069,14765670533),(1070,13577312605488242360365),(1072,86871553228933),(1076,1148550411231920335),(1089,812122821726039217393512292420),(1091,1148541614467334303),(1093,140199545135264),(1094,513182366088748094714532029421150827782214),(1095,123708817047700),(1096,106389641527147772021833753),(1097,9408884439714182652111),(1099,103366241173637),(1101,1116972980930379896),(1103,106389051208817216625811481),(1105,126035128867289459990429732),(1111,106390084249006641569308697),(1120,812120101569198641129231818822),(1128,108203399286036679835312166),(1134,981897982156275784),(1140,122060220711091),(1146,106389641527148872808988745),(1148,74357129229057799958372487),(1150,106389641527148872540463133),(1152,88521222914078),(1160,103366958043227526810714191),(1161,14093884498194169839678),(1162,1720444885033271327),(1163,74357129229031411410845828),(1164,2353039321721917269672125079879748),(1165,63475687685751986537701672966152765492),(1166,1148536116574019782),(1167,3383639),(1168,2810185),(1169,1720444885033295903),(1170,3416445),(1171,3121505),(1172,13023964333070359560284),(1173,2535603292888878138225496202870816),(1174,309521885785522518650746675232),(1175,14093884498193834369086),(1176,140203706269907),(1177,812122821762973238486863740936),(1178,16846127252),(1179,1139533865859792992),(1180,140204713058509),(1182,3383679),(1183,3137917),(1184,1013428127551529110),(1185,115462211010693),(1186,115462211281029),(1187,138002199650437),(1189,2535603292889062664220725840937040),(1190,1148550411030347951),(1191,1134995625105686558),(1192,108203214782563847118823494),(1193,2576175541247943486331990578020440),(1194,17114833053),(1195,1116981226327769118),(1196,103915996954786),(1197,140204712886453),(1198,111225344864159682825822285),(1199,1040449725517078678),(1200,3137889),(1201,2576168111189302646921681460396064),(1202,16711999689),(1203,314473344153958015459305963568),(1204,64987179143083960426365063),(1205,255046176938117856474140295190),(1206,16711753897),(1207,107598678058756989319151652),(1208,3137895),(1209,8707894651363880632489),(1210,945889557857576023181557948438),(1211,136905708085417),(1212,123709152665801),(1213,106389641527148872540086289),(1214,140204713017532),(1215,309519165997544756919495245870),(1216,115758115495227372037423126),(1217,2535603293493525574025291447631910),(1218,16712081609),(1219,102266461036706),(1220,120960038019220),(1222,517249969260299925194123394567616422330397),(1223,1085491220154384585),(1224,3023207),(1225,1139543212245614780),(1226,139104060145843),(1227,262470492037476332793191841836),(1228,2040023),(1229,109959216545864),(1230,103366241001619),(1231,12617949331),(1232,896315842521899142),(1233,4685981958111478079561),(1234,7933005284632488460420),(1235,139104999932085),(1236,14765711508),(1237,1148541610709139598),(1238,262470492037476336092465086468),(1239,9335043396581027332258),(1240,314474552489441286233616810015),(1241,1044947826982305928),(1242,112713432014995),(1243,1080989263015518232),(1244,3449209),(1245,3383655),(1246,136904097587350),(1247,14093884494344469831742),(1248,2089209),(1249,2576175540341064627155385100779568),(1250,1013414381441269917),(1251,1139532215585505332),(1252,1085478022457639048),(1253,38388007003775639376035900),(1254,14020097521897922011165),(1255,9076816019291618558130),(1256,112713432014996),(1257,135254830145686),(1258,1044961022799585444),(1259,2271904730338006202848682145497134),(1260,103367843513966311968006217),(1261,120959769223301),(1262,1148555360108077278),(1263,1148557009711120606),(1265,815247201408401556),(1266,115461875466333),(1267,2535603292888878138225496202870864),(1268,2535603292888472287334577115463712),(1269,63145550647122476797166260155119534116),(1270,9335183041156771029112),(1271,2576168112700238546999185020272672),(1273,14094442945647475408958),(1274,1080990367828877417),(1275,2535588435190149223542019976560672),(1276,2109610786955935926285395390889992),(1277,1085498367650955437),(1278,12654903335411828588576),(1279,77078319244940828349309135),(1280,1148555905367113890),(1281,96767896182941),(1282,1472735356159115308),(1283,8855464086055177527368),(1284,114852565098911131373248581),(1285,124809201172684),(1287,1080994217999442085),(1288,14020088509751603462227),(1289,63145550647122476797166260155119796292),(1290,314474553079800153585719427120),(1291,2292179711696774792755625400336416),(1292,69277554475032),(1293,99517749108884),(1294,17281748995341499459303909360840900616),(1295,900799097895395409),(1296,74357830281905344559308966),(1297,13577312604388730724423),(1298,117659019165721),(1299,287236245327382478658266857508),(1300,1044961022799282309),(1302,240188780625143531241661005846),(1303,59847953106111429574983815),(1304,1040449725517054102),(1305,12617969311018801242119),(1306,14020088513050473570349),(1307,279805582297442758076450619465),(1309,14430011540),(1310,115758927341155737255051300),(1311,1085498367650930864),(1312,135802303979684),(1313,103367843513964111937658905),(1314,108203214782563847118676038),(1315,70126147096801536703266948),(1316,855783445875654801),(1317,16712081637),(1318,140204444623017),(1319,1148521269945434257),(1320,106390158108042179712901137),(1322,812122821762932697843678453768),(1323,84630304899092368748363784),(1324,13208413752811003355174),(1325,279805582297442755326731616278),(1326,1085495069048594558),(1327,1085491219684516000),(1329,16712081639),(1331,3121509),(1332,13171538285660035973180),(1333,9076811512392852299974),(1334,136901277958196),(1335,1040455223679312073),(1336,135254360244374),(1337,1108003719927357575),(1338,1148555360443572383),(1339,136905708314825),(1340,9335165022361691324597),(1341,2040039),(1342,1013406684859875485),(1343,13208332683068834390054),(1344,135802303979668),(1345,314470321470415540720478142508),(1346,1035941177416278183),(1347,1148557009710989502),(1348,108205022599515166275854434),(1349,16980590749),(1350,1720444885033213983),(1351,65894242622850078675615876),(1352,99135754550050072937701446),(1353,1139536614571548841),(1354,1026924081684324520),(1355,886403456061535570322036416582),(1356,1148548761964232863),(1357,9372081014208897974367),(1358,99516675252369),(1359,103364965949585),(1360,76472970796824789261975684),(1361,1148557009375502524),(1362,3088727),(1363,13208440776058035019817),(1364,1148557008569884834),(1365,9150337241971252297848),(1366,139104060448956),(1367,38388007003775639510253630),(1368,6936791013416493957144),(1369,16643334168),(1370,2031657),(1371,2150170653798176453410861072367660),(1372,8855401035659521876039),(1373,9076843046387410083975),(1374,124807187701924),(1375,114861087508177387602190381),(1376,7674638254518985408648),(1377,124806717800596),(1378,9408965512751396298927),(1379,8892402626148500578480),(1380,1013430327111630998),(1381,10737934397),(1382,132506520723619),(1383,886400735498763035596462563366),(1384,7674638255618496987271),(1385,106389051217824415410790417),(1386,108203214782563847118823462),(1389,8892371098750474584199),(1390,1117002664724062233),(1391,16643981353),(1392,123314603042287727034376258),(1393,139100905914530),(1395,314474553264290111771061764137),(1396,16712081633),(1397,14093884498194169970750),(1398,77078097884006442517938335),(1399,132503299268768),(1400,9408956494009484279928),(1402,103366625961301253099692054),(1403,3023129),(1404,106390158035981287140098077),(1405,1080994217999442092),(1406,77078171589914098054824056),(1407,9335043392732535292066),(1409,7674777890300112208007),(1410,120960373399709),(1411,1148557009979285692),(1412,1148536116574019785),(1413,9408979024650863870072),(1414,139102315454665),(1415,77078356169944825498869880),(1416,120960373399685),(1417,74961333834901890245099640),(1418,37783433336941040001228877),(1419,16980254925),(1420,14020097521898996146236),(1421,9150553421901131186296),(1422,14093884496544902029359),(1423,3088741),(1424,1459210814321369092),(1425,9408924972660920287408),(1426,107598678076773038438522948),(1427,107598678058756989990314020),(1428,7748752016770491319457928652120096),(1429,74960817064825511073480744),(1430,120960708944029),(1431,940942028867007175288410374204),(1432,1139547607002775604),(1433,933445177517486532621052477519),(1435,127008023060630),(1436,299617157098894243277373513760),(1437,9297974246605583335548),(1438,990910128676315293),(1439,14093884494345342009403),(1440,9298167939327006572692),(1442,74357498236005668642668679),(1443,65894390187793823386845316),(1444,1044945627757215825),(1447,1108007568553853078),(1448,124825428261900238447108166),(1449,9408947495606255190178),(1450,886400735609443500039659511887),(1453,9187509969790390550692),(1454,9150670547930928717944),(1455,1026936177184374916),(1456,9335137994714801275044),(1457,9335137994713928704162),(1458,76473782548131927001776290),(1460,9076798001593969787026),(1461,2576175539736011349473519827648544),(1462,8412697197792869286036),(1463,77078097870501145153880262),(1464,122408425186410819356295234),(1465,119688342092277903713206338),(1466,111225787599528250737033264),(1467,14020097521899197530172),(1469,9408979020801566482594),(1470,138000857333908),(1471,2039913),(1472,99516809453716),(1473,900819436108496912),(1475,118210990350469),(1477,8892375589155761168519),(1478,115461875736723),(1479,35666890761360860283920409),(1480,77078245480486929828659406),(1481,15827743316089871466528),(1482,7674750867053080666247),(1483,13208364209916567142441),(1484,2576168112700718175857000131002400),(1485,12987449133546267705376),(1486,14093884498194169970782),(1487,9408965512754818957487),(1488,17114800360),(1489,2535581005434293326926520235851801),(1490,107599010100150317097787465),(1491,1117002665260949529),(1492,1067478469435760772),(1494,140202431144134),(1497,2454463750953809599533818548191264),(1498,2056441),(1499,125908175888532),(1500,2535603292888878138225495933952025),(1501,123709957603485),(1503,135254830145734),(1505,2576175539736601708340871393149008),(1506,1035950524204638342),(1507,113643491687329514750935113),(1509,1139548160853319900),(1510,1080994217999245484),(1511,103366958002694580072947734),(1512,2040019),(1513,999917328669073543),(1514,107603142224867673034735684),(1515,136904097587335),(1516,13134590742770001485897),(1517,8855464099249048592480),(1518,113643639274794003492175945),(1519,111225344855152483302244369),(1520,14093884491596093440062),(1521,2292184663456931934276724996833312),(1522,8117513257767505510534),(1523,2535588436701712375976671587041316),(1524,2495028564418346339810553052266518),(1525,170160791926406762045179126039182974386198),(1526,9335178527112722612397),(1528,74357461301979076927676551),(1529,136905708413157),(1530,14093884498192559169598),(1531,115759001155155279460712486),(1532,1720444884026613847),(1534,628946084324738670260160675976),(1536,139102650998985),(1537,17114800343),(1538,106389641527148872540037137),(1539,74357129229057803783684231),(1540,8892375592454497796232),(1541,8560329692229227577479),(1542,138003609215111),(1543,1013428127148531847),(1545,14765162643),(1546,125907571474579),(1547,107598678058758090038738980),(1550,136903627710633),(1551,314470019017617729175188652064),(1552,1148538315932745878),(1553,1085497268139319472),(1554,1044961021591625926),(1556,9150634525732254580777),(1557,8228180212511533465736),(1558,20106967047813608239381041546313072657),(1559,609136020754357694537387278470),(1560,125908847091913),(1561,1108007568822427798),(1562,1139543212245459092),(1563,8892375602350102446216),(1566,1144031963700273247),(1567,3969998171224864727779392751712516402667880470),(1568,596756620472179851531178770601),(1570,1080989268317249641),(1571,38387564200851427920691238),(1572,119860593524760),(1573,1080990362527146057),(1574,9335178522162974015650),(1575,106389051217824415410806801),(1577,9408884439712303276198),(1578,106390158035981836895911967),(1579,1085497268072390852),(1580,16644751479),(1581,1148553160883421307),(1582,116010624778388),(1584,38388007003775639107592223),(1585,1080973868241920017),(1586,13577312602188096593959),(1587,122060220457095),(1588,122060220211335),(1589,14093884498194371297374),(1590,103367511418528140332621849),(1591,2576128491667288936085707345477676),(1592,12986944728738331992096),(1593,111225344864159682557190192),(1594,1008926177124515936),(1595,1013431976714690761),(1596,1076480171736342663),(1600,109959283679319),(1601,1148522921024987298),(1602,20106967047816328580752111692056625169),(1605,8892402623947866505385),(1606,8191075032088662097983),(1607,8449514108801221148808),(1608,1148557009710866622),(1610,7748791630851748451635522859499567),(1612,4847810368919319084661649793810464),(1613,274855635860932423614562992156),(1616,1144036915261579422),(1617,855787295105851537),(1618,16712081577),(1619,111225344864161882049978405),(1620,124523639573898044044517412),(1623,1139547610493452469),(1624,70126184003803232857030790),(1626,2576138397908276708162469263695894),(1628,1112516666678870180),(1629,2535595865248236584062326535585824),(1630,107600485893726007131431013),(1631,13577600837514064363600),(1632,136905708314793),(1633,106389641527147773028409361),(1634,1085491220020043936),(1635,1035953266741813272),(1637,9150666049822886010953),(1638,114852565098913881561800796),(1639,1035953272043544681),(1640,120959433744517),(1641,1044961022799741061),(1642,1026935627428962436),(1643,1892532),(1644,507587455961990950708201242668),(1645,125908712800453),(1646,9335079445721226248392),(1647,16980336836),(1648,900764460460318744),(1649,16643981365),(1650,1022569908321500267456127115305),(1652,17046683769),(1653,846776247694762153),(1654,9150485859658302169097),(1655,16644374648),(1656,139650795937950),(1658,10603913239),(1659,17046683701),(1660,9408965510005369086171),(1661,13208332683068834390057),(1663,810733704968315012),(1665,126036604642849102045700197),(1667,1035913683048079393),(1669,871556939342964423314864005151),(1670,106389051190796770332639261),(1671,702640713216827416),(1673,1022576859644949537476464681022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1554599819b0f05 0x1ddc49285670c92 0x1df413e8775127a 0x56435a805a8337) (w 0xf92000c0030002 0x8a4001c35f09b6 0x15345e88b5e80b7 0x10fc4cb44db8c8a)) (q (w 0x2a441704523886e 0x31c1fa87a3077e 0x247c26382e30832 0x974131852285c3) (w 0x1bec3c682e08a47 0x134439c87410e7e 0x29e448686130ace 0x22dc4648549120e))) (q (q (w 0x25b44cc86410c8a 0x87c385803316fe 0x23c426384db015e 0x53445088ff107e) (w 0x21fc0b088e502be 0x2192170c90b0fc2 0x12ca26dc7e1047e 0xe6e1cd85298872)) (q (w 0x136a28dc2fb0a35 0xc466842e185c2 0x2edc1688a468063 0x118c1c98a2c89b7) (w 0xb8667b82e08ad3 0x15d622b844b0019 0xbee31b82fb14d5 0x2e322d0c44d1989)))) (q (q (q (w 0x15bc334462f87ae 0x90c170456f84c6 0x183421e8c2c85c3 0xb8617087e08d6b) (w 0x30ca35ac1270d69 0x112c1f146dd88fa 0x16ce1e885b28dcb 0x1bc61eb80af07c5)) (q (w 0xaea383c2750f91 0x25e2050c02d0142 0xcfc22d470987a6 0x1504612470f866a) (w 0x11945b5471f90e2 0x1cd65f48b988e53 0x323a0c65f10d9 0x21ca3a4cb4705de))) (q (q (w 0xb5c44747cb8eca 0x74456587668fcb 0x199449f892e83a3 0xab415582590506) (w 0x184c2b381d103d6 0x24fc1df41d18c92 0x24ba332c649122a 0x18c45df47ff8f26)) (q (w 0x206e4e0887e9033 0x6a240ec46d0cc9 0x193c062481f83ca 0x1bbc37586b316e6) (w 0x4f40a783528dd7 0x1e6c0628bf90bba 0xa24142836912ba 0x271c39c875d0e96))))) (q (q (q (q (w 0x158c2638aa7188e 0x5bc23288710f2a 0x150443c86cf161a 0x17dc2fd886d09fe) (w 0x19044cc8645130a 0x270443f887510ce 0x21f426b886f1096 0x25b4435896510e6)) (q (w 0x329443c414f90d6 0x21fc41f88730342 0x158e0a784111382 0x2fcc43c81a10f95) (w 0x53c20889c110fe 0x21e40d088728d9f 0x57436787650382 0xc244e0887f0ac6))) (q (q (w 0x53e43e814f0822 0xf6c06880cf122d 0x70600380b682bb 0x29b21edccff16bd) (w 0x53e43e8b31029e 0x1ba22b1c5490681 0x106406d81d108ee 0x25b42a1886b10e2)) (q (w 0x21cc2b188790682 0x266443687c7029e 0x71c40f45638c8a 0x1b3e12885d90bae) (w 0x26ec39e830b12a1 0xc2e26387850f16 0x20fc4e0856310fd 0x119453645638682)))) (q (q (q (w 0x1ba643d856310de 0x21c2377c1a10e81 0x249449e83bf1236 0x21ca3a0c72d0e56) (w 0xdda377c6ef0ed6 0x150c43988710ace 0x1ba437784ff0a6e 0x21e41d1814f0c92)) (q (w 0x21ec2b1886f194a 0x14dc2088a6c8a6f 0x206c43d856310de 0x1e6c489453790f6) (w 0x33ec4b5874b045e 0x5bc322853b10e2 0x53c4258a6310e6 0x158c437841108ca))) (q (q (w 0x21fc4cc886d0c46 0x29ec43946e99382 0x104437488790342 0x270443f899910da) (w 0x21ec29b856310de 0x60631081808343 0x14de0a786490e81 0x12a41c883bf0e3d)) (q (w 0x14de0a786490a6e 0x159c2b1c5011649 0xf8416082d110e2 0x17841e685370862) (w 0x1c5c1fc83fb05ba 0x1e5c3cc873b124a 0x21cc4c28879018a 0x188c0a7864912ca)))))) (q (q (q (q (q (w 0x70c43787c7082a 0x31c43d81a110d6 0x60442545378f8e 0x25dc43984ff10f2) (w 0x53c4b2865f130a 0x21b414e88710c62 0x21ec0d0886b0a6e 0x18c44bb827e829f)) (q (w 0x21bc0a7846510da 0x21ec0d0886b0386 0xda0a7c87b1036 0x26ec49e81818dd6) (w 0x9fe2d3869e8343 0x14de0ff8ae316c5 0x146a35ac41d0d69 0x15e462b451b8c6e))) (q (q (w 0x15c029869c8dd3 0x1a7623689b080a7 0xe0c1bf89311239 0x18d45548c9086ff) (w 0x11b408f84b08707 0x125431a89de8dd7 0x149c28d46ef8b52 0x198c64d8c6a8a37)) (q (w 0x1dd41278925127a 0x18ec55789cb0eee 0x199238fc6190c92 0xa2c4b3474188ee) (w 0x2d4a3b2c19303d6 0xc04518476b8c6a 0x18417980848f2b 0x1b7e36f8702810b)))) (q (q (q (w 0x53e3e38243029d 0x170236cc6d90ebd 0x27415d47c79322 0x1f2e40c8bd7137a) (w 0x10ba0e0c00f0381 0x28a017c3e1005e 0x18345bb40a381de 0x206e32c8b909033)) (q (w 0x277a40fc2d90e49 0x194c3488c4d03ca 0x216c3e589a8904b 0x14c381483187a6) (w 0x10f430a85249067 0x249459745258c92 0x1b642e148378e76 0x76a36cc58f0a02))) (q (q (w 0x265a0dec251037a 0x139c0ea41db84ba 0x94628c863a83ab 0xb22094c6130251) (w 0xf744e742c98036 0x89e057822687bb 0x21162708a290571 0x59c00cc0190e19)) (q (w 0x32441e4167908a 0x1c361e880528193 0x231464084231149 0x5942c2483d95ba) (w 0x161666d84dc82cb 0xf941f0844b0381 0x2bc338484587aa 0x99612782648ce3))))) (q (q (q (q (w 0xa3a424c13910a9 0x18d4229484b83e6 0x2fd40eb8b9c88a7 0x110c226878090a7) (w 0x219652e80c890ab 0x24da433cacd0191 0x7942dc486b889e 0x2860a280a08b73)) (q (w 0x20ba436c27119d5 0x2d43454145828a 0x96e30a825a8d17 0xaba194c6250651) (w 0x18940cf42af87b2 0xdfe24a837e833f 0x25a1ecc62716a9 0x145404840978bce))) (q (q (w 0x57631b815c8123 0x9920dec1bd0d9d 0x15643ad42658aae 0x1b3e2cc8cb48bcf) (w 0x208219dc62b0675 0x5fc123462b868e 0x15a616f8568848f 0x342a277c62909dd)) (q (w 0x1414185475b88ce 0x66e28a819a8617 0x1e92080c11b0201 0xb3c374411b8566) (w 0x1ba632c8cf88567 0x17fc50081d909e9 0x3400c41d98c66 0x11b41458c1e89eb)))) (q (q (q (w 0x208632483be8f4b 0x75c2df836f0bcd 0x2abc63584a91506 0x18d4242804a83af) (w 0x179e0568c128b7f 0x31aa29dc53b0cbd 0xc0a1b6c36f06da 0x151c32f43038902)) (q (w 0x231c06387de86df 0x20be20c87de8a8f 0x8dc03e894f1919 0x1a8c02981730072) (w 0x17cc5ec83330e06 0x1abc38d8bcf017a 0x117454d847708de 0x1b3c06e874f0e9a))) (q (q (w 0x238c263855b0f46 0x227447d86450a86 0x1d4439c86f30c4e 0x163c463850b05c6) (w 0x20fc47789c1121a 0x17cc4b688b48be7 0x128c65287df120a 0x22d22a3c54710c6)) (q (w 0x218c2a3896d105e 0x14c18d4547918e 0x13045ec83910e06 0x1c6c4a78bcf017a) (w 0x1d343d1845d08de 0x1bcc39c86cf01ba 0x4343a884c70ab6 0x150c06a858f11c6))))))) (q (q (q (q (q (q (w 0x1914482890d09fe 0x1f7c20c8ca51382 0x20fc45a88ef05c6 0x128c44e88fb12da) (w 0x151c05c88c710c6 0x10ba2a3c1831332 0x109a075c0eb088e 0x2052213c3d50886)) (q (w 0x268c45a44478516 0x11941fd45f391de 0x2f9a2edc5e10bb6 0x88c1128259029a) (w 0x2b84294482f8ace 0x1f64231845f0666 0x152c1a04529882a 0x15cc04f88188fb3))) (q (q (w 0x1c7a04fc9250e76 0x10a425689cb01ee 0x1dfc39989b90866 0x214a07bc4650826) (w 0x4bc155442988ca 0x14c1a583188e3f 0x167c3aa87570d66 0xd2e16084d480a7)) (q (w 0x167e36986ed1641 0x1bb62b3812915c1 0x2e6a100c20b0401 0x9c4ea420b8e66) (w 0x1aaa3aac605148e 0x184c0d346ab8bd6 0x16dc5008696834f 0x155413286668b6f)))) (q (q (q (w 0x227a132c6490c1a 0x20661d18757887a 0x2f3a41fc3930961 0x186c20b8bc7154a) (w 0x12a41a7866290a7 0x3041fc434f8872 0x8d611a87b290df 0x5f20e4c1c906cd)) (q (w 0xcfc40d417d807e 0x171c0d882fe867f 0xe2402341b18b82 0xbfe1a38748808f) (w 0x8221b3c11d0d39 0x83c13a8537152a 0xe2629a814e8413 0x310229ac959029d))) (q (q (w 0x9d40a745378786 0x1ece1a88a088d3b 0xd440dc2430fbd 0x21ce0578b3a90e3) (w 0x876157821d0025 0xabe3ef823f10c5 0x15ea00ec01d1359 0x46a293c4c90a4e)) (q (w 0x6a22bdc73b123e 0x125457e425584aa 0x187420b863a90c7 0x21de54b80c490eb) (w 0x190413a84d914f1 0x152411f885090f3 0xab2428c7cd0c8a 0x214243dc2750412))))) (q (q (q (q (w 0x8fc42f4851930a 0x24b446f487d983a 0x98c2b289971056 0x16643c3892b04b2) (w 0x2e642f08289050a 0x10f43d4871313de 0x192431488f3024a 0x1ea62328415018e)) (q (w 0x17f43d483130fed 0x230c11f885f12ee 0x241c4b288eb10fa 0xc4e43c89051382) (w 0x1f6c18981c311a5 0x53c15b88511162 0xcfe247833e8627 0xc4c3d4c23b0fb5))) (q (q (w 0xc4e11d83129057 0x20ac18989850f99 0x1c4c2f589ee8627 0x7942dd471388ca) (w 0x3ae24080ea83cb 0x196424780ed1349 0x120609b8bba81db 0x1f6a2ddc44d1311)) (q (w 0xbcc192482b8486 0x217e415890290a3 0x283c11448798626 0x9d613a897d12b6) (w 0x6ca43ec3650b15 0x186c45e41b385de 0x2d940a7487f8c3a 0x21c643888c6911f)))) (q (q (q (w 0x1ccc2aa834f03ad 0x1dfc07b8925127a 0x98c12e87770eea 0x186420989cb0c76) (w 0x3de21e86490c1a 0x75e55782071395 0xa92103c0250679 0xd445d489d83fe)) (q (w 0x22862488c48913f 0xfe247dc54711ad 0x117c495490f93fa 0x3443ca49178c96) (w 0x24de16089e49237 0x184c39d892513d5 0x71c2c5493b8ace 0x89e10c8226838f))) (q (q (w 0x284a4a4c23f0fc1 0x159c309873b124a 0x53c0598b80929f 0x1d7c2bd875c92b3) (w 0x33417283f88af7 0xf2c63c832c819b 0x7ac2e242e58656 0x12742ee84d08b8b)) (q (w 0x4bc08a495d829a 0x259e533882092cb 0x11b4145811d13dd 0x320c52449778c4a) (w 0x3d40854989949e 0x42e1ea86e481eb 0x53a352c6a5029d 0xfc1e542238446)))))) (q (q (q (q (q (w 0x262e0068a8e8dcb 0xb9601e804905c9 0x2c4405a803118b9 0x5c00984f48063) (w 0x26c62ca8c1e89eb 0x20824dec437132d 0x148e32487830a46 0x279a3dacc630f69)) (q (w 0x271e22f84330c96 0x53a140c281029d 0x4c4c540b38166 0x117c21a871c9317) (w 0x1a1634284ac8e3b 0x273e224845509e9 0xb2a1dcc3b909e9 0x7c4d642cb8d5a))) (q (q (w 0xf640b585228d5b 0x2786324858f0a02 0x27844f2c1411151 0x1e5c49288ad1102) (w 0x19240628799030a 0x22ac45889c1116e 0x1ab24f0c45d14f6 0x158c26884371446)) (q (w 0x131c309882109ee 0x22044548a070a02 0xd2466088b1115a 0x18c423e848311ba) (w 0x61413e89e1114a 0x1e643cd873b124a 0x1fac32480c50f2e 0x29ec45588b1116e)))) (q (q (q (w 0x2c62356c45d1382 0x22b64078881927e 0x1ab62a3896d0d59 0x158c12d81570b3d) (w 0x159c350816b06ee 0x28d430a873b0b1e 0x203c3cb89250c92 0x7444f241578a02)) (q (w 0x29ec45586ad026e 0x151c4e0896d116e 0x96e65284d70626 0x45c09987a71009) (w 0x5043f588a903a2 0x22c42a384811336 0x96c31c8ca509ae 0x270445b8a7b1156))) (q (q (w 0x52e49e814a8283 0x4f20a0c96d0281 0xe7c0d0425b8ada 0x14041df894b0f0a) (w 0x131c310858f0ace 0x1f1c0c041a18c92 0x15840d08439094a 0x14042638621101e)) (q (w 0x6062c785670c92 0x1cec19782c10ac5 0x203c1bb87970722 0x6862b386490a02) (w 0x1954224802f07c5 0x8e10080228903 0xf82100c273029d 0x18c40d9427399b6))))) (q (q (q (q (w 0xcc628083308367 0x184c0c0893f1041 0x12962c787a48303 0x105406381250e69) (w 0xe1c4ef456388ca 0x167e31a8495123a 0x1ab61cc84630951 0x101a39ac897029d)) (q (w 0xe2c2dc47a5819e 0x15ac65384d08b73 0x165c0e785c68ad7 0x1096212814e839f) (w 0x53a3e3c49915d9 0x2f44194805905e 0x86610c814e905f 0x171e2cb8b1d0b8d))) (q (q (w 0x53a0adc15b029d 0x8940a742218442 0x99e133814e844b 0x53a138c271029d) (w 0x86c05b42298452 0x2be057814e816f 0x53a05ac0b5029d 0x85c0a7415f82be)) (q (w 0x9be137814e842f 0x53a0b0c161029d 0x86c0b44833928e 0x87e10f814e82d3) (w 0x53a26cc4d9029d 0x286c0a7489795de 0x237655e814e9163 0x53a48ecac3029d)))) (q (q (q (w 0x29e40a740ab8156 0x251e587814e927f 0x53a4a5cb3d029d 0x13ec0a7402b8056) (w 0x25164a2814e89f7 0x53a4adc95b029d 0x2e0c0a749df953a 0x27965bd814e93c3)) (q (w 0x53a4f3cb2d029d 0x269c0a7431d863a 0x27ae10d8a46934f 0x53a4f7cb87029d) (w 0x2f940a749f19502 0x26864d0814e93fb 0x53a503cab1029d 0x29040a741bf837e))) (q (q (w 0x1de63bc814e9413 0x53a506cc8f029d 0x26740a7426d84da 0x283e657814e933b) (w 0x53a16ac2d5029d 0x86c66b4a139526 0x28ae57f814e9437 0x1482436c86d029d)) (q (w 0x5140a745218436 0x143e287814e828b 0x53a345c68b029d 0x14bc0a746958d2a) (w 0x278e4f1814e8a5f 0x53a518c21b19fd 0x16c0a746f18de2 0x1c1e383814e80b7)))))))) (q (q (q (q (q (q (q (w 0x53a317c62f029d 0x86c1ed499f933e 0x59e0b3814e87b7 0x21120b2c165029d) (w 0x19c40a748458436 0x70610d81c08ce3 0x53a250c4a1029d 0x86c3aa4a3596fa)) (q (w 0x28e662e814e8eab 0x53a43dc87b029d 0x21cc0a74227844e 0x826104814e90e7) (w 0x53a10dc21b09b5 0x9d40a744db8a4e 0x149e4c4814e84eb 0x53a018c031029d))) (q (q (w 0x163c01b414f960a 0x90c3e74037898e 0x112c22b84f49313 0x254e30c89529483) (w 0x1cf4112814d09a9 0x10c41608ccd0f16 0x8f4378862f0432 0x30543e987db136e)) (q (w 0x1dcc3ef87e10c92 0x198a523c7c3001e 0x1f14310858f0abe 0xf8c0a087d50862) (w 0x192452387dd14f6 0x184c1eb83090fc2 0x30543e987db0ace 0x1f0c00787730fbe)))) (q (q (q (w 0x70e0e187dc8ee7 0x19602f80651135 0x21543c083d507c5 0x278c1a047c38b76) (w 0x3243e185b50476 0x85c30547c38386 0x27043e147c58cb6 0xeb61d683b88f87)) (q (w 0x2eda139c3d304e5 0x1044d081670c0a 0xee63178325065e 0x23424f1c36509c5) (w 0x18d45a745e58bca 0x291e56f8b2a91a3 0x1e02524c48310a9 0x2c223c0c42b06b6))) (q (q (w 0x9243ef4a4f87a6 0x297612487bc94a7 0x18ae31585bd09e9 0x20c42efc5df11d9) (w 0x20d6537847d106a 0xf4c0d982fb0bbd 0x298441a862a94c3 0x29c2315c3d312f2)) (q (w 0xbc00b4835972a 0x2dc4a08407002a 0xf4c2fb885b1462 0x8f4671402f8e12) (w 0x274c42d8a3094c3 0x303c22e83d3005e 0x641b7814694c7 0x27bc37881478ce2))))) (q (q (q (q (w 0x263a531cc0f14c6 0x1ffc1984a6588ba 0xa2c08289090fff 0x2384481890b1026) (w 0x90c3ff87de94d7 0x90c3df4a6d8516 0x1f4a536cce914da 0x21e45368a6f8486)) (q (w 0x16fc5358309020a 0x299406480191062 0x27bc1f086f10582 0x11743158c3107a6) (w 0x274069410594c6 0x4140e0802f13a6 0x102a082c45d14c6 0x87406986dd05fe))) (q (q (w 0x11f421742ff888a 0xae44a08149068e 0x52617f85f701a6 0xbdc4a08ac90025) (w 0x20543b282ae868f 0x20e45378ce90342 0x682157c30910f2 0x238448589090c26)) (q (w 0x21e41c88323055e 0x1e4c40741a18612 0x238448484d5055f 0x1cec60b8a6e8647) (w 0x111c34146dd8f2e 0xc8c41c86dd101e 0x8840a682e10b1e 0x21e40d0832d09fe)))) (q (q (q (w 0x6741298bcd0cee 0x3c6160830901e2 0x3c4217855309e9 0x100c01e8049131e) (w 0x2dc0a482f7068e 0x18c431a885b07c2 0xf4c17f85f70bfa 0x414384862b1862)) (q (w 0x11f40178c3281e3 0x1bc404e8941002e 0x51a007c709001e 0x2da017cc0f13de) (w 0x3c078802f10b6 0x18c4530400f87a6 0x12f2017c00f084a 0x87417f80190786))) (q (q (w 0x3c4ed80ad005e 0xf4c1f1870907a6 0x71c0c487e6801f 0xd044cf82250f56) (w 0x2743e08a6111d2 0x5c0d984831282 0x5422684430e92 0x23b2017c00f089e)) (q (w 0x259c19840f18486 0x2384481890b1212 0xbc3b980f10486 0x2743e083e50582) (w 0x6cc527894105f6 0x113c21883d3002e 0xbe007844d0886 0xdc0cf856b1409)))))) (q (q (q (q (q (w 0x26ec49e873d04fa 0x5ac3c2878b0f1a 0x131c28088210c26 0x1aa01bc6490b1e) (w 0x1514634802500ca 0xb445db84eb064e 0x242c484803711c2 0xc241f588f71206)) (q (w 0xde527836907a6 0x1961938c69040d 0x2761e982d1176e 0x1f6a032c3df00c9) (w 0x206c11e8243100a 0x23a401b883914de 0x1942ef80c9013a 0xbec22285f90c2e))) (q (q (w 0xeb43a481b30906 0x10c41e980c909ea 0x3c2268443089e 0x1eac1a04037805e) (w 0xdc01780d3007a 0xcf204ec2ef1282 0xbbc1e980651286 0x27460781f300cb)) (q (w 0x3c01783c30906 0x303c0328841006e 0xf0c017800f013a 0x196241803706de) (w 0xaec15c87d90649 0x194009847b001a 0x113401780370786 0x942007c00f0886)))) (q (q (q (w 0x7c364402f8c1e 0x2494451894f06c6 0x123c34640378ace 0x25aa032c6350cb2) (w 0x89204ec0cb08ce 0xa2c62340d38bfa 0x47462a40f188da 0x15e429e84dc820b)) (q (w 0x7140b44147859e 0x32e426e83e5005a 0x13920a4c5f90bf6 0xcba0d0c54502c2) (w 0x24ba0d9c53d0d6e 0x293451241c79102 0x230c3e78989118a 0x81e099852e83e7))) (q (q (w 0x2c0a128c35b08b5 0x14ac60542538762 0x282c2bb8584859f 0x343c4fb42ef88b6) (w 0x294c308824904c2 0x1474328841314ba 0x25cc2b2896d19c6 0xb441e283c30722)) (q (w 0x8f453b8ce285ff 0x28c420382ff0bf2 0x11245db802500d6 0xebc17783d50856) (w 0xc941ad83c3078a 0x10c429e82d10656 0x2edc012806a85ff 0x14dc26087550272))))) (q (q (q (q (w 0xf0c29e82d1178a 0x1d545db406b8ef6 0xc8e1688067004a 0x338a0b4c18902d1) (w 0x62611e853d0cbe 0xace19a82b3060d 0x1ae183806b0e1d 0x21621a3c18905fe)) (q (w 0x1ca405082e10c66 0x10b420a8125176e 0x215417788d507aa 0x1854130834705e2) (w 0xacc218853d1212 0x23143fc87dd05fe 0x174a050c189047a 0xe1c65881bb02d2))) (q (q (w 0x1d8c50d8b5d005a 0x28466f8c350aee 0x8f417f853d05a2 0x2d84035402d8312) (w 0xbfc168802d06ea 0x52431e402d8312 0x14f416883090282 0x1c3c2bb85ce80d7)) (q (w 0xc1c190838700d6 0x6240168a7b1962 0xb629e82d105fe 0x1840a3877b08b5) (w 0x2edc61a821b0c0a 0xb400381c1108a 0x2da016c53d05a2 0xfa430283d719a6)))) (q (q (q (w 0x14f4168802d07c2 0x1846048012805b 0xf544f582bd028e 0xf8405885e70c0a) (w 0xb429e82d110ce 0xaf41d7808480d7 0x219c1eb898b13d6 0x2142042c53d05a2)) (q (w 0x13a2050c013075e 0x2edc0568721130a 0x115c22580a1010a 0xb4429e802d00d6) (w 0x21419181b2810b 0xb44016806b0896 0xb5419e402d8a7a 0x42c302898b0142))) (q (q (w 0x219c05989d1176e 0xb44016862f0a7a 0xf841e182ee80d7 0xcdc19e82bd064a) (w 0x18bc29e88670576 0x21603582d1005a 0x28605083bb0935 0x2c616a86051289)) (q (w 0x2c416880a10109 0xa2042c53d005a 0x18345d940a18496 0x1f7c2888d0f0826) (w 0x28405bc7cf0fa2 0x337c213806b19de 0x126c1e283910862 0x17e40258c590992))))))) (q (q (q (q (q (q (w 0x219c29e80b10686 0xb41f0842b0c5e 0x50604283d505a2 0x28405bc87f016d) (w 0x6842e681928143 0x190c020804d0282 0x2c41a1849b0bf2 0xb4042862f10ce)) (q (w 0x2da0a0c2d10a7a 0x1840148adf0496 0x12c32181410656 0x109c03585f90992) (w 0xf84215843119be 0x126c1e2839107aa 0x219c05880850686 0xb4429e802d0c5e))) (q (q (w 0xbdc634832a816f 0xbe437282ce8283 0x52608b82ac828f 0x50467781470141) (w 0x13740b085cb130a 0xe441e280b713aa 0xf84218842b0936 0x109c1ea8cdf0686)) (q (w 0x18bc03580b1010a 0x14f41688867005a 0xf5c1ea898a805b 0x21610c860a80d7) (w 0x892050c60d0cc5 0x2b460a40b1815e 0x17e02f8252815b 0x2de48f893d12e9)))) (q (q (q (w 0x18ba0a0c54519dd 0x9c0a3ca470476 0x1f74168814113aa 0x2edc0128146804f) (w 0x1f7416880270c0a 0x27bc0578018804b 0x33ba013c02d0f82 0x960128867141a)) (q (w 0x29141fb414199c6 0x1644173891f1376 0x28445c7414788c6 0x31c449384390ada) (w 0x2da0b4c467082a 0x3da0c4c4650b1e 0x106406d40f788ca 0x6ce1d18c1e8343))) (q (q (w 0x17920ddc3950b81 0x163c31085c718ca 0x9f43ba893d1376 0x7342f241c18efa) (w 0x19da0e6c621163a 0x86e32385e917aa 0x3c3e780350385 0x92e67882a48387)) (q (w 0x4a004c00910c1 0xae44c78c8b0716 0xd041ae850f041e 0x195441982cd05a2) (w 0x1a7437889a7056a 0x70e0e1823b089e 0x1f3a129ca250f9d 0x8ec1e342b38476))))) (q (q (q (q (w 0x262446242b9847a 0x15f44c98cdc857b 0x180434e8aad0386 0x70e15c844f134e) (w 0x284c4368bcd0569 0x269c301869d155a 0xd040e182b9089e 0xae62c6838e8387)) (q (w 0x19d2167c84d09ed 0x226a16ac67315f6 0xbbe014806300ba 0x1f3217fc417005d) (w 0x12ca190c7d30a32 0x88a191c3a9024e 0x329412943378d3a 0xd0e0fe871e8683))) (q (q (w 0x5b445d816116b5 0x7342e085e5093a 0x24f413e867f167e 0x1cac39881eb1376) (w 0x307c4488be308c2 0x107c1d181250a16 0x22e43f688a506d2 0x135c140896d139e)) (q (w 0x163c31087cf110a 0xd0446189c11192 0x10c41298a7b117a 0x7365da89a70506) (w 0xd1e49f81611411 0xb520cbc1970cfd 0xa9410189870cae 0x73434e83471982)))) (q (q (q (w 0xacc12983411052 0x94e4c08680839b 0x25f20cac1950051 0xace34e895b06ca) (w 0xa21a0c6070445 0x7fc156416182c2 0xd1e10c822483ff 0x305a1adca1f0f69)) (q (w 0x119455743658e76 0x180c111436f8826 0x6a456282a486eb 0x3304014438f851e) (w 0x1fe421e8976872b 0x26321d8c6491026 0xeee21e86690d5a 0x22320a0c14111c1))) (q (q (w 0x24f420b847306da 0x25c45cb436d8eea 0xf1e2c7850d101e 0xa2084c10914fd) (w 0x272401441918322 0x224c2ff89dc87ab 0x90c3e843d7892a 0x10ae11f87d087ef)) (q (w 0x1d22216c24f167d 0xbdc1e98c010902 0x1d8c4f68674885f 0x242c0d989028873) (w 0x10f409289e88367 0x111e53d88bc888b 0x113e285851f11d9 0x13d222dc653160d)))))) (q (q (q (q (q (w 0xa223dc48f092a 0xf0c1d644818a96 0x12f624b8bd2875b 0xf6226ec3810f01) (w 0x18d419f43d98a02 0x8261ae8208867f 0xbfa1aec2931139 0xa4c5cf42ff8c3a)) (q (w 0x13ae3108ae689d3 0x10a2286c4110ad1 0x18d43e344298c46 0x8e00580228a1f) (w 0x5aa288c60d12a5 0x3240b3416b8b36 0x144e2898ce482cf 0x275a04fc60f013d))) (q (q (w 0x155c3a9452b8ab2 0x14de15889ac8a5f 0x27200ec2b10039 0x189c0a3409d8822) (w 0x4261718108828f 0x69a0cdc6190335 0x10cc48b41a78a2e 0x14f631187128563)) (q (w 0x158a2a5c62110ed 0x47c0b445538c46 0x86e2ee821a82d3 0xdd22abc6131009) (w 0x95630188b104aa 0xa22a4c5490051 0x81401442038406 0x56e0ad8028840b)))) (q (q (q (w 0xa20fbc1f70051 0x83c014420d841a 0x150e2a18028841f 0xa22a6c54d0051) (w 0x14b4014453f8a7e 0x15162a280288a5b 0xa2299c5330051 0x61c01445398a72)) (q (w 0x7ee0fd8028830f 0xa20fcc1f90051 0x1a4014418b8316 0x18e031802880d3) (w 0xa202ec05d0051 0x57c014406180c2 0x5d60ba802882bf 0xa20bbc1770051))) (q (q (w 0x58c014417982f2 0x19e033802882c7 0xa20c7c18f0051 0x64c014418d831a) (w 0x5fe0bf85508053 0xdb201bc613006d 0x156402941938c3a 0xdb624c88d080a7)) (q (w 0x14fc2a8c16109c1 0x158e2a486448ab3 0x168c43282bb09e5 0x14cc38582bf0032) (w 0x152431f42bb8032 0x1a7c0e2818e857f 0x7162c6816d0ba2 0x64279c23f0ac5))))) (q (q (q (q (w 0x90c2b4c89b0e42 0x29ec3ea457d8e42 0x8140fd81a88b0b 0x1e743a6854a8b37) (w 0xe661cc846a8a97 0x231441e82e310dd 0x33b452a446b9166 0x1a4a2e3c8b30f6e)) (q (w 0x242c22e858d051e 0x304521886f0ea2 0x172e48f82e31082 0x2520ddc5910375) (w 0x1f7a04cc0990076 0x11346244591806a 0x110c27a45cd8886 0x17965d68c748bbf))) (q (q (w 0x179e4f7862f0e45 0x31d22bac57513b5 0x42e05989d10216 0x15d45d6844b01d9) (w 0x92408540ed949e 0x108c45c88a7149e 0x197a085c7d10836 0x300c46a42498a86)) (q (w 0x181e2a686428c03 0x42c305c9c111a9 0x18462a18ba08217 0x185e17c81790795) (w 0x14b426481631451 0x300c28e88d482c7 0xf8412883268a3b 0x2eb463a8c01059a)))) (q (q (q (w 0xf7230eca4f07a6 0x8645a082f50996 0x26944d0802710d6 0x251430e82f713fa) (w 0x293c1e98635105a 0x1476453851d0c3b 0x293c166831f0bc9 0xc7c11e85e6863f)) (q (w 0x108c453851d00c2 0x1f440858c0311aa 0xbdc01e8a708a3b 0x18d418f82450bce) (w 0x914123861c848b 0x1802122cc0311aa 0x147412288a70846 0x182a085c7d10216))) (q (q (w 0x1f4408588b90836 0x289c0f685228217 0x2cc0a684730fde 0x20c411182211172) (w 0x208458c843104b2 0x2224275855f08ba 0x163c31088cf105a 0x7b62b385e30426)) (q (w 0x1ce401489bb1511 0x18451386a103d6 0x267c1108569029a 0x14042f885e30426) (w 0x1db411981c6848b 0x25141228259048f 0x18842a686430bf6 0x42c46c858f0c72))))))))) (q (q (q (q (q (q (q (q (w 0x117415742458ace 0x1cd40a687cb0d42 0x91c12c82230442 0x91445384191172) (w 0x2364416856703da 0x7b62f182130216 0x12ba122c23f02c1 0x150453b83b90bf2)) (q (w 0x2fdc407424785a2 0x1f2c2a1845d02de 0x91445c82250cbe 0x91c45384190a16) (w 0x17c40f688cb0942 0x16f4310882d0426 0x198408588d90b1e 0x197c11f854283db))) (q (q (w 0x91c45384191172 0x91641685bd0cc2 0x117420582dd078d 0xf4c3188bd701a2) (w 0xb6616c8a3a855f 0x18241858945114d 0x10c42ab88211786 0x163c31080b50062)) (q (w 0x1404309810b11b2 0xc441bb431f8ace 0x22e45eb845d059e 0x229c27d84190ad2) (w 0x42c46c86490c72 0xc4646585670a02 0xc742a6845d09d5 0x1c0218ec6310cbe)))) (q (q (q (w 0x203c167879707de 0x131c30986490c42 0x17d43a584f6878f 0x22e41e383ed07e2) (w 0x131c18f8311063a 0x188441688cb0c26 0x42e08588d90c92 0xc464cc84191171)) (q (w 0x42e0f682450215 0x190434e84d9127d 0x42e2de810b11ae 0x42e08583110625) (w 0x42c0f6c24311a9 0x233453d81ec8217 0x452085c23b0216 0x1f420f6c407008e))) (q (q (w 0xf4c1c242458216 0xf40208a708623 0x8161028194863b 0xfea18fc1f70351) (w 0x2821b9c3fd06e6 0x2ada050c56d1522 0x19fc4a88b9d03a6 0x192431084c71506)) (q (w 0x15cc0a984d083a7 0x97c2b98a690c2a 0x5340c641538c2a 0xe160ad884a84bf) (w 0xfc0d4815b0329 0xdfc2eb43c782ea 0x56c110437f8b52 0x1a343b5860304e2))))) (q (q (q (q (w 0xfb631a85a9092a 0xe1615283850451 0x223c0ba831d0319 0x2d430182170afa) (w 0x89c50482290442 0x28821f7c20f0d3a 0x15f21f8c53302ee 0x360068013002e)) (q (w 0x166a009c483109d 0x5e2e785d51852 0xff629f816109c9 0x18d424285bf185d) (w 0x336c2bc83fc8817 0x2c8c4fd81d887fb 0x4e429341d98b46 0x16d412a868c8837))) (q (q (w 0x102c2df83871342 0x121431a83d3177e 0x1a4c1c3840a84ab 0xe1e24283d3177e) (w 0x26841f1835f0bbd 0xf1e1e3818e8943 0x2c8c51f83b30019 0x168c3748533041e)) (q (w 0xc542d0800c8767 0x122c00644e594be 0x132434f43038606 0xab429a85a707e2) (w 0x122e1078533112e 0x50c1e580410051 0x6f42fc85a702ee 0xaac156848b0a6a)))) (q (q (q (w 0xeb20a1c20f0a66 0x6f626084bf0886 0x6f4244847f0019 0x5842a7447f8dc2) (w 0x15f2245c18d0052 0x2e00a800b0022 0xa8c10181f704d9 0xc7a008c2950256)) (q (w 0x1a44154865b0406 0x9b60058886802b 0x31cc500858d0dc5 0xa8c0f5820303ee) (w 0xc643d9882e863f 0xb8c1d181471106 0x5b40c64147923e 0x8160ad8204897f))) (q (q (w 0x3225fc14d097d 0x3241c1833f08b6 0xe0e1068ca2867f 0x343c3d0861f1909) (w 0x46100801088b7 0x4dc15581f71389 0xf14249813a8983 0x28fc2eb8ac7001a)) (q (w 0xa4c2d5894d0d3e 0x1a7441383890a6a 0x32249c2710402 0x17fc0ec8893077a) (w 0x766374848513ba 0x168c03283d70019 0x1f6c28f87cc80cb 0xf5e3198b6e877b)))))) (q (q (q (q (q (w 0x14cc0fd81770051 0x14cc51f806483f7 0x28ba032c20f0b46 0xc040bc805d01a2) (w 0x148e233897a8a3b 0xa6404481f903d1 0x1f220bbc5b102ee 0x85c32e41f986c2)) (q (w 0x11ec2178bbe8533 0x10be06486351802 0x6223dc0d1180d 0xc9a293c05d00c6) (w 0x9444d2801900c2 0x27bc1f0862f1482 0x13d416680c907a6 0x13d6224800c8193))) (q (q (w 0x18d449c86ef104a 0x157e024840e8a83 0x33c2be4569950a 0x7dc42585b6819f) (w 0x122a2bcc00b0406 0xc161828a850082 0x103c2b4803d0915 0x24ec3e945a1860a)) (q (w 0x89412c814d02c2 0x2e422d1c219133e 0x168c00c815f146a 0x18e42bc85a10ce2) (w 0x28644fa83d30c6a 0xae22bcc7db0cf6 0x7ac1068c730792 0x124021803d0916)))) (q (q (q (w 0x18d431c82fd081e 0x1f4a15cc9f507a6 0x1ef440f843d0ef2 0x640af89590e1e) (w 0x15e415c86710b46 0x1f6c3e681bf0fa2 0x18ec3be827d0eee 0x286430687d50c36)) (q (w 0x664fa867b047a 0x640dfc00b04a9 0x21200cc243047a 0x9c4d286590996) (w 0x21611e89ef0192 0x293c217804b080a 0xf4c31a8019001e 0x10743e640198016))) (q (q (w 0x6fc12280c98842 0x21200cc019047a 0x640078a4f085e 0xf4c31a804b080a) (w 0xd2c3e940198016 0x29040a681610e4a 0x2163ed89590166 0xa540bb8535063d)) (q (w 0x12cc08b811d0f7e 0xe8c3de843d08b6 0x9f43bf87330fb6 0x183430f863b0efa) (w 0x1f3420e867b1432 0x2c00c8711047a 0x16bc425869682ef 0x2cc042815b06ea))))) (q (q (q (q (w 0x1cec0bb89590402 0x187c20e863b0eee 0x28643e887cd0c1a 0x6438886350cf6) (w 0x10f44484177847a 0x5de121817684ab 0x16fc5df82fb0941 0xae600583d30c6a)) (q (w 0xaec17ec1791689 0x336c32c88590432 0x584264889309c2 0x5dc27f8c4502c6) (w 0x64388823d0572 0x661e986350cf6 0x3b44d289b50e91 0x3b60058a4f0aea))) (q (q (w 0x27f410c83dd1681 0x132c4d289a101da 0xb44f7804b080a 0x2c2a083d30c6a) (w 0x16a42b4818c81db 0x180c2be868d00ba 0x2564110813b016a 0x56c44b899f070a)) (q (w 0x18d41078b5304e2 0x8f400c80ed07a6 0x9c415240ed8016 0x3b41078b53052a) (w 0x2c11e80190c6a 0xf6a076c01900ca 0x166c1bf853f0012 0x44c34684510cb6)))) (q (q (q (w 0x102c1c385a910d2 0x18d4229800f07a6 0x762089c00b09ca 0x44c0bbc00b0a66) (w 0x3c0bb840b07da 0x2c1e9801901da 0x336c39240198482 0x123c159800c81db)) (q (w 0x8f440d8019092a 0x254445808e8227 0xf0403a81350132 0x83c3df8c4f0f42) (w 0x1cec04287bc80eb 0x2f7459c8777023a 0x1f6c3df83bd0c3e 0x1834184849908ba))) (q (q (w 0x107400c84950226 0x1ef2042c243047a 0x12b421e824300ea 0x45c31d877f0e66) (w 0x1941c48ccf0c3e 0x117420e808507fa 0x44c30683090932 0x6424a848f001a)) (q (w 0xfda03ac00b047a 0x90403a8019090a 0x1f7c60087cc80eb 0x26941288834810b) (w 0x18bc1f080b30ce2 0x27bc60082cd06be 0xf4c31a823d0f9a 0x1254247800d090a))))))) (q (q (q (q (q (q (w 0x90c00580750032 0x1dd449e81ce8033 0x26c203ac77d04fa 0x180c33b408f88d2) (w 0x16b41ac800c812b 0x2662ec85d10bfe 0x18d4412893910c5 0x142c3e641138016)) (q (w 0x50445941778faa 0x506476844f0a02 0x320e7c52d09bd 0x1742be41d98922) (w 0x2f2c2bb809884a3 0x18842c781968133 0x79e0f38692832f 0x191215ccaf70b81))) (q (q (w 0x195404c42bb8a9a 0x134c1078bcb0a7e 0x18dc5f840998016 0x11f42418272863f) (w 0xc36186895084e7 0x14fc2bb8c230ec5 0x3204cc20f0132 0x44a1a5c4570896)) (q (w 0x130a089c6ef0ec6 0x212418a8855076a 0x2c14743158272 0x6a600581a8851f) (w 0x280a146c00b0519 0x2c50043598016 0xdfe005853486bf 0x2a7a13bc00b04ed)))) (q (q (q (w 0x2c06b43858016 0xe1e00589ae81af 0xcf20fec00b03f9 0x2c1c4433d8016) (w 0xed600589e48713 0x3621e4c00b0e91 0x2c10840d98016 0xf6e0058a7c8423)) (q (w 0x134a1f6c00b1455 0x2c0da43fd8016 0x10160058694836b 0xa5a0aec00b02b9) (w 0x2c3b542978016 0x108600587608817 0x143a217c00b10f5 0x2c4ef444b8016))) (q (q (w 0x81e005820688a7 0x26921dcc00b0771 0x2c1a144578016 0xe3e005838e8687) (w 0x1302008c00b0021 0x2c00a448b8016 0x123e0058492802b 0x91a0a1c00b0285)) (q (w 0x2c2cd42478016 0xf1e00583c68927 0xfba00bc00b002d 0x2c20d43ef8016) (w 0xa9e14682a68017 0x106e22b89b31625 0xa9a1c6c1790719 0xa9e1ac812b0406))))) (q (q (q (q (w 0x338a14bc583052d 0x145c46d44959332 0x12f419e44a18a16 0x18841858bc2867b) (w 0xc2e2b388210b1e 0x9cc226c44d0019 0x5f40ca42738906 0x48c06f417d831e)) (q (w 0x2442260c7b719da 0xb3c2a585eb0e36 0x2462269c46505ce 0xb3a1a6c351069a) (w 0xb9e32482e708e6 0x1c9a1a6c3550699 0xd462a582cf0e36 0x73a1aac01f0a6d))) (q (q (w 0x2c5c36341cf8992 0x11ce3b785d10bb2 0xa860fb82a1070d 0x10f44e6892711e9) (w 0xa9c0fb8276870f 0x80c0d4427786b2 0xd6665d8bea854f 0x12a451b86ab0e59)) (q (w 0x80c14744a98746 0xcb40ee80288a1f 0x11c407286d683bb 0x40e2d781028a6b) (w 0x16222a0c1c31211 0x137e0ca84df0406 0x1854130843d13d1 0x1ff44d187ea8a97)))) (q (q (q (w 0x1f422b4c7f70fe6 0xe1c45245758476 0xe1e46188c90fda 0x15e640b80c114b5) (w 0x23c448384a9116d 0x15a4130843d0a4a 0x338c53d8495070e 0xe8c2a544a98c2a)) (q (w 0x192446187ed114a 0x2324463838708ca 0x12a42f98904870f 0xe1c6718a7b08ca) (w 0x1f3a254ccf7092a 0x14961b588a5083e 0x1482254c4950952 0x12540e689a30476))) (q (q (w 0x1f32290c7a919c6 0x148667b85210476 0x15d22a5cc3d0af1 0x4941c345218a42) (w 0xe1e29287ed0f9e 0x1f82254c5210951 0x341c3ed87cd1346 0xe1c2b484a9024a)) (q (w 0x14846718a7b092a 0x270467143878aea 0xaec6714387870e 0xe1e1c382390953) (w 0x23ea290c23b0f79 0x135e67184a309ae 0x11bc21f81530279 0xc2c26382e7038e)))))) (q (q (q (q (q (w 0x150c32487d3059e 0xadc4e086450fc2 0xb8c13086150fae 0x338c2c284950f9e) (w 0x123414a81e6827b 0x54e05c8cf51356 0x29ec0bb81830279 0x8ec26b8ce30f9a)) (q (w 0x13bc497413d870e 0x24ba0bbc58f127a 0x26ec49e8acf045a 0x1f6a0f3c58f0c4e) (w 0x12a209ec23b027a 0x14841c3813d0306 0x7360e688c6827b 0x304375883b0549))) (q (q (w 0x6d4232880d0542 0x11644aa88f104ee 0x16141d1841504f6 0x29ec46688ab11de) (w 0x11dc4804261839a 0x9ec22c81b50342 0x7344d187d111f6 0x191c1ad89628543)) (q (w 0x6d433a8117026a 0x1054232827b08b2 0xa8445388b50f9a 0x45c2a54135839a) (w 0x9ec22c81b504ee 0x236448687e1116e 0x270413081cd026a 0x4d624a8ce3027a)))) (q (q (q (w 0x17e66f805f0019 0x8e467182bb0269 0xd6c0608a2c826b 0x6d41088811022e) (w 0x119411f827b04ee 0x2a2c4aa8657120e 0xc24171841908b2 0x21e446987db120a)) (q (w 0x4f453d813511d6 0x4d624a8ce3039a 0xcbc1f08605095d 0x135c09a41b585a2) (w 0x19c030857c826b 0x32c41798a4080cf 0x2b403381b50656 0x2b62a68a7b05a2))) (q (q (w 0x6ea0dac0c714b5 0x6ee28583d91322 0x11943f080d90f7d 0x12543e787d108ce) (w 0x36609e823b08ba 0x7d439d8925157d 0x1b6c090871516ea 0x296c1fc857b02e2)) (q (w 0xb0c065809d0d66 0x1efc0dd89c7058a 0x9dc2638567034e 0x1f5c15b83950fa6) (w 0x18b431383a305c6 0x29ec3ea89a30fc2 0x338c3e685850a16 0x4d43e78615027a))))) (q (q (q (q (w 0x36424a823b0fa2 0x8ec3e887cf06d6 0x18b43f040cb892a 0x15343e884650c86) (w 0x1254065823b0f9e 0x55c3f040d999c6 0x16143e986070c5a 0x2b4184823b0fae)) (q (w 0x4f409a86610196 0x8e406c849519c6 0x1912056c23b0fb6 0x216c66a40cb8a86) (w 0x130c32085fb09f2 0x3660658451026e 0x486671813d015a 0x12a409081830159))) (q (q (w 0x362056c0ad0306 0x942090c7db047e 0x1054122406380c6 0x4f61e0800c826b) (w 0x8e467185630159 0x117c23181d4815b 0x1f3401687d282af 0xc9424d8306834f)) (q (w 0x7d620e82448377 0x19f2056c23d0159 0x24ca108c59508d2 0xd0a02bc057003e) (w 0xe141358279051a 0x8ee24b847a8473 0xa9a11ec1c3118d 0xa5454c425183ee)))) (q (q (q (w 0x9ae0e187de84c3 0x23220fec1fd0f41 0xd446b41f383e6 0x2dc441f86cc84f3) (w 0x13d213dcd0d15f2 0x127428142a188aa 0x8f445c42a7932e 0x239400c88ba847b)) (q (w 0xc962f78352860f 0xc0a197c0350479 0x7620dec1bd0dc2 0x643f641d9892e) (w 0x4cc0de43038ffa 0x1ac075800c8267 0x11442dd8857126a 0x110c22640eb825a))) (q (q (w 0x1204016898f13fe 0x4b600787cc805b 0x125c25e87a50af9 0x112415082d30792) (w 0xd0e1e989a907ca 0x159c0c084a706ed 0xd4e2c786490a22 0x30dc56d82d30af9)) (q (w 0x9ca169c48100ce 0xb7c0c9427388fa 0x64e21884330a56 0xd0a093c12704f5) (w 0x2b414c427b9802 0xfc42ac8cdb0352 0x18dc26484db0a36 0xd1c2be4299815a)))))))) (q (q (q (q (q (q (q (w 0x65401f88730687 0x14fc107868b031e 0x15f21a3c0ad02c2 0x1f2426f899f1576) (w 0x73c0b1855106c2 0x58431b84c90a5a 0x184195435b815a 0xb44013854505ee)) (q (w 0x49c0d84027815a 0x7040cf885d0da6 0x1ccc3ba893d0b1e 0xe8c3be827d0efe) (w 0x67e29682fc824f 0x864113866f10b1 0xbf40b341b1815a 0x18dc26481cf0362))) (q (q (w 0xf4c0b084ff1896 0x7dc0d441b1815a 0x5e455d81908383 0x15f425e82a08323) (w 0xbf605680af016a 0xc12195c0ad07dd 0x103c23d8bed0382 0x1efc22e82fd01a2)) (q (w 0x28241e984a512c6 0x85c30182290ce2 0x1f6c1d1869d0442 0x9c3e681610656) (w 0xa320e0c0ad0faa 0x1efc15182fd17da 0x45c687811d041a 0x180c11482810f7a)))) (q (q (q (w 0x2b434e81610442 0x70409381a286d7 0x1f5c15b86390faa 0x1f8430c82810f7a) (w 0x6c43ed80c90032 0x9c3e681610656 0x19c40cf80ad06d6 0x58411488dd1412)) (q (w 0x1f4412080ad0d3a 0x23e20cfc81b04d6 0x15740c6845d007a 0x6a42b281f702ea) (w 0x180c5048bed012a 0x58434e8221042e 0x90c0cf403d815a 0x67e40d80351312))) (q (q (w 0x25f20d1c0b505b1 0x204a0d8ca87052e 0x163c252803d05fa 0x23b4227833f1216) (w 0xcac48183a307a6 0x2d444d80271166 0x1a7411382490452 0x204a01ec0ad02c2)) (q (w 0x9bc24941c19636 0x15dc29f8aa308e6 0x181a113c0ad004a 0x150c0b082d11972) (w 0x8fc01e426f815a 0x1fe40928025174e 0x67c3ee89090502 0x70c46a403d815a))))) (q (q (q (q (w 0x67c484803d052f 0x1f7411f8098807b 0x240c04cc19f1212 0x231401288b31346) (w 0x2b40cf84e7007a 0xcfe0cf8909052e 0x267c50481911135 0x58c04c85810e0e)) (q (w 0x2b7c0b0852d039e 0x2b40cf89090992 0x1a7450481b08133 0x204c056890b1212) (w 0x240c0da845d08ce 0x242c4598161044e 0x49446288ed067e 0x1f7448482810ff2))) (q (q (w 0x67c0128099007a 0x242456f8297015a 0xd1c482403d833e 0x9bc0e688b51346) (w 0x29ec47788fb0492 0x2663ef823f007a 0x26448686110079 0x136204cc7df047e)) (q (w 0x2b401e80990d3a 0x109c1d683b8807b 0x26605682d10a8a 0x137c5048abb140d) (w 0x73c2a883610e0e 0x64a0b1c4c90a5a 0xd3c3de82650166 0xdbc07b8429027e)))) (q (q (q (w 0x18343eb864908ca 0x1dd449e8777124a 0x4fe056877f0e66 0x7ac0748bdf03f9) (w 0x10cc154810712fe 0x2cc100812b0862 0xca414187bd04ca 0xdbc07b84290422)) (q (w 0x189432482b708ca 0x2a343df87dd0fae 0x1382074c0ad0fb6 0x198429681cf03f2) (w 0x41e0568161007a 0x5d40c8c6710685 0x83c0be868b031e 0x2b40b082990a7e))) (q (q (w 0x3240938bdc8327 0x1c820cfc625056e 0xb643f28219043a 0x2b41e980d3044a) (w 0x6340fb837e8363 0x12c6348c671412 0x7e613981b5815a 0x67c3e881b10ce2)) (q (w 0x1f6c1ad83bd0faa 0xf4c01387cd0326 0x1ef43eb803d0cc2 0x9e056816112b2) (w 0x63c0ca803f0321 0x58429f820f0d16 0x19840b1403f815a 0x2b401f8161007a)))))) (q (q (q (q (q (w 0x21d40f3877482c7 0x3dc3e880990f9a 0x1f6c0b187d509da 0x1ef401387cf007e) (w 0x1834120816112b2 0xadc01e87d70fba 0x69c04c4027815a 0x14d20c8c4cd0f9a)) (q (w 0xeea0c9c3cf086e 0xa8c12c837f0396 0x1d6c3df8295025e 0x1dfc10689250e66) (w 0x10f431d845b0eee 0x1f3c30682b70826 0x67e05687bd0032 0xc6400d80a10595))) (q (q (w 0x64c44184750bd6 0x1dc442989250df6 0x1ddc3bf87bf0d12 0x21d4202800b02a6) (w 0x64404c841705c6 0x13b43de819f0fa2 0x1f3c4ac87db0faa 0x640b0803f02c6)) (q (w 0x1f8430682410c3e 0x133401387d70fba 0x6e05682b7007a 0x29c19980a90d45) (w 0xfe10c80b0804f 0x68a04cc0ad12b1 0x118412d40a1815a 0x258c2b0892f0b82)))) (q (q (q (w 0x2c615b86490b1e 0xb7402389650b8d 0x204c14a849906da 0x22cc22780b9017e) (w 0x121c58d81ec808f 0xa0c145881312ae 0x2b401f41538946 0x654555818e807f)) (q (w 0xfc29f820f0d16 0x137a0b1c0ad02c2 0x59c1b08a091576 0x14b40e781070aa2) (w 0xfc01e86610992 0x226a083c0ad02c2 0x9140b3c0a103f2 0x90c01288b3083e))) (q (q (w 0x6c11f8161007e 0x2c20c8c0ad07a6 0x1edc0f8893d04fa 0x114c5f1872b0e62) (w 0x10f41d883a304aa 0x1fe447b88d5024a 0x59c05689030b1e 0x26401e83d30322)) (q (w 0x240c2278161007e 0x41c47680251166 0x6c121823f02c6 0x114c40940b1815a) (w 0x36c37984770b8e 0x231441e81e705c6 0x240c227803d0162 0x41c47680251166))))) (q (q (q (q (w 0x6c121823f02c6 0x1c1c27140b1815a 0xb040528229123a 0x36e05689f901be) (w 0xdfc14981e10dc5 0x59e0568229146a 0x2d444d804d0abd 0x33b4106818d02ce)) (q (w 0xfc43180db00a2 0x10f431a83d3089e 0x11c39b86bf0746 0x49412a872f0dee) (w 0x2643fc81bf11aa 0x64401e88b302c2 0x8fc0b18903020e 0x90c01280b11216))) (q (q (w 0x3b206dc0ad0036 0xce419a891d13c6 0x6a2076c0ad05ae 0xdfc46e87c502ca) (w 0x144106818d02ea 0x2d406f84c11136 0x36c16b80ed014a 0x1cbc35f86f7008e)) (q (w 0x235409282550e6e 0xf4c0df81910c6a 0x41c01288b3007a 0x1fe40b18903007e) (w 0x242c11f81610132 0x2b400d82430162 0xfd42f08146808f 0x249448f86f7179e)))) (q (q (q (w 0x954396872b0e5e 0x8a206dc2e30e3a 0x1bcc05285cb04e2 0x33b42e383a7143a) (w 0x101400588130f6e 0xb8c47b80db11aa 0x2a06dc0ad1166 0x1edc46a800b815a)) (q (w 0x31c06d8123024a 0x242c02388c5107a 0x23b43fc86290162 0x41c04c8903089e) (w 0x94459816102c6 0xadc00d8243047e 0x14ba00dc0ad007a 0x272c2aa8461036e))) (q (q (w 0x20640928d0d1652 0x2494324843d115e 0x1ccc3ba893d0eee 0x1834211863b0efe) (w 0x33c20440258c32 0xd2a023c7bf055e 0xf4c0a780ab067a 0x32c00d40ab815a)) (q (w 0x2b4228814e8163 0x198412387cc8197 0x33e056801b007a 0x2b4059820100b5) (w 0x3b621e836680b7 0xe8c02d87bd008e 0x27043e687db0fc2 0x18c414e853b0cbe))))))) (q (q (q (q (q (w 0x1f3c2c280a107a6 0x2c400d8a7b007a 0x6a01ec0b1047e 0x27043f040479496) (w 0x33c3ed89a300b7 0xf400d8585008e 0x49421e890e8037 0x6c11f80b0807b)) (q (w 0x2c40c1842a8037 0x11dc0d0401b8036 0x28622b832c808f 0x1292058c1ad132d) (w 0x2b411040cf823e 0x51e0568224820f 0x99a0b0c0ad0445 0x2b41384163815a))) (q (q (w 0x59e056822882cb 0x2ba059c0ad0165 0x2b405a40af815a 0x6460568218816b) (w 0x85a0acc0ad02b1 0x2b410f4195815a 0x68e056869c8343 0x22c20d3c0ad06fd)) (q (w 0x2b446e41ad815a 0x6de056893e8363 0x252a0e7c0ad128d 0x2b401541e1815a) (w 0x79e05684fa8057 0x27820f6c0ad12b5 0x2b41c441f9815a 0x84605683b483fb)))) (q (q (q (w 0x269a10bc0ad13cd 0x2b43524219815a 0x87e05689ee843b 0xa02110c0ad13e1) (w 0x2b45044223815a 0x89e0568778844b 0x2672114c0ad141d 0x2b41f64247815a)) (q (w 0x51605681448493 0x109212dc0ad0809 0x2b43784265815a 0x9be056862e84cf) (w 0x2138c0ad133d 0x2b43384001815a 0xa06056855684e7 0x10ba149c0ad1471))) (q (q (w 0x2b41044297815a 0x9d605682748413 0x53a07bc0ad01ed 0x2b4229414f815a) (w 0xc605680308533 0x81a100c0ad0401 0x2b401b4207815a 0xa7605687c4806f)) (q (w 0xaca069c0ad01a5 0x2b419b42a9815a 0xace0568340855f 0x57a165c0ad06e9) (w 0x2b40ad415f815a 0x46056801082b7 0x812168c0ad091d 0x2b40a14205815a))))) (q (q (q (q (w 0xb5e05683c68287 0xc120dfc0ad037d 0x18419640ad815a 0xc16100816085b3) (w 0x23b219ac8fb1211 0x111c46243379332 0x122c28782ac867b 0xd7a156c201026e)) (q (w 0xa3c34986910b62 0x24c1db813c867f 0xcb41d78438827b 0x87c24084571656) (w 0x30c2be4341974e 0x12f445040c3843e 0x300405782730186 0x87c055434384f6))) (q (q (w 0x2bc0ec80c2868f 0x15f20ecc27b1802 0x51a13dc0af016a 0xca20a3c0b502be) (w 0x6a21a7c4b112c2 0x12043ed435b82b6 0xa422e866506bf 0xc7402584310f7e)) (q (w 0xf4c064814f0156 0xa8a055c2230fbe 0x4ae100812b051a 0x13fc4db8a21198d) (w 0x1efc236828b155e 0x7dc0ba80ab0256 0x1f7c2be81950352 0x9c40b082210566)))) (q (q (q (w 0x804111815b02be 0x6c3e980b30132 0x2e2c09d82968157 0xd8600d84ff136e) (w 0x8641ef8c2b0541 0x29c420388010442 0x68c138845700ce 0x7dc0f44367843e)) (q (w 0x303424f81a90716 0xdae10c86550cae 0xdb6101815b0319 0xdbe0d184310cf1) (w 0x17c0fb813b0545 0x88412b83df0352 0xf4c5b488e9181a 0xd9c024836d08ae))) (q (q (w 0x3cc033821f0afa 0x7640d182710892 0x62c0f481a881e7 0xf7c1578167032a) (w 0xe041c5832d064e 0x7641b582a101e6 0x1241b6804308ae 0x19c10f857d06ce)) (w 0x79c1a304e2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,21762288246706138920386569),(1,1049454175321366676),(2,14942159953224739758086),(4,10604437637),(5,17114603665),(6,14631420108),(7,15101255881),(8,140198404137000),(9,1085491220020125903),(10,77078097798420458485579816),(11,5030634340744343984657919081251002),(12,17114521721),(13,229),(14,32039854985043498058162197),(16,130868728892618215167950853),(17,72845455315073572302602373),(18,21104030033898921209308641414860742681),(19,2150158270771006118225883240243206),(20,1044931881714384936),(21,68916889231292180689322141),(22,77078319244936979655761960),(23,13872496543862459400265),(24,1802373),(26,16979533911),(27,567611759503734256304188192345529577177117),(28,129659876868988179732037639),(30,2535541389237083946519147762098198),(31,1343635),(35,38387564200843729929756697),(37,1108007568553951367),(41,245450249541189327102352242658135966848710137321037842),(43,6652910155882276769684385685512197),(45,16711139352),(46,79723788034088),(47,9334971346135089815687),(48,110510113611816),(49,80274080735272),(50,1148550411634532392),(51,110510717607976),(52,110510650499112),(53,14161658060),(57,708130115659372115451963482134),(58,933445177369890057084497166383),(60,108313439240333),(64,389300641935232441916208542080267184160785),(65,2454463750954141690464541191045137),(66,968386628148592664),(67,4422080338314117699579800034803847),(71,314470925711955414151191838752),(72,13872496543863264813144),(74,1139540462862303411),(75,108202919607636519708975187),(76,1343645),(77,1022563257273840241868556894227),(78,31133566534276588088115231),(79,1032480380771010924905849700397),(80,70125630574459420450816132),(81,8080642276071874658451),(85,64985555653949142579085336),(86,614090803521155619494598934568),(87,1220755),(88,4103490941773863459830361162984519162663387173),(89,1286293),(90,1220741),(91,124826276843652826478075926),(93,1787965337627713540),(94,12618036865012607426579),(97,999917328266420370),(98,14093884496544566927454),(100,109959283744857),(101,15101214877),(102,12617996333166656823303),(103,314470925933356879830466158617),(105,16577233044),(106,14362591383),(107,123706870694047),(108,1121520015696437288),(109,104913370525189055843528970528805615034937443809403948277182963734),(110,2231322579063310946033274303594518),(115,2576175540340474259280834415018016),(116,520014602449534580619534808499650827051032),(117,1013420427748548756),(118,4686035998007330332701),(120,38387564200851428121821215),(121,5152358504695181607317467328380968),(122,544759510679549845812714553484),(123,2576175541247500710423878053675037),(128,386578382959305066761281567924922548912145),(129,9408884439712907468966),(130,106390158035981836895903773),(131,12617924772),(132,38387195256955056484040735),(133,123151745490969),(135,38388006895649661806395414),(137,9408979024653212901496),(141,3969998171224803875597914686913573309043097604),(144,9187559536326406807664),(147,4203863352142913932321507660804885700956979229),(148,14020088505353087230043),(149,96768567271581),(150,123709487120408),(152,111225344855152482161401903),(153,15101141151),(154,123151275712537),(158,72845824204910803681378440),(159,34438048597090797010536687941598617086485020033048),(160,1117019159479066729),(161,9298244507666826395688),(162,139102986289317),(163,11946467368),(164,12617908257),(165,15237870862240295297127),(167,14765670557),(168,107598678045244540498288645),(169,5030607102133695894132459865833535),(171,487305287043602413890586590131697629077570),(172,1315075283132653572),(173,11611185192),(174,1040453574142976132),(175,11074052136),(176,12617924756),(177,1548475),(178,1548461),(179,12617810068),(180,2535593389368748322620184807596057),(181,4686022491058282995759),(186,96218475716648),(187,8376949640861219667228851228565574),(188,127004801294376),(189,9076838540037728886919),(190,8560325174884228694056),(191,8855486620552901754921),(192,172884213875445638384442215364310881337410),(193,1843241),(194,3449191),(195,97317987590184),(196,1022576860013924956295171596310),(197,128104984256552),(198,792724804889280552),(199,1044931881714614312),(200,1466515),(201,15385147557460805148701),(202,1532083),(203,314473646385435442613838282814),(205,7646782895130054720405976321114141),(207,42372306731063947290723962409414098968),(208,12684927125),(209,2072765),(210,15089657353967874932752),(211,1548462),(212,12483674284),(214,11946795156),(216,15235252388),(217,345768095727618255005717143322211633315872),(218,8191322758106653450280),(219,1139546511518761148),(220,130870204740245898366582796),(221,70126184003807081819349188),(222,123708548317343),(223,1148544363917926600),(224,9150553417501809508382),(225,2072801),(226,623994626140779607637679734823),(227,38388006967746293205024828),(228,130302598029444),(230,136903559970902),(231,9408979024651467956344),(232,5903530129466793451621),(233,34897343597550057887119129673395410492580658888748),(234,487305287043602413890328299680920874065986),(235,3570100269443272320078323456376920),(236,139102650966175),(237,20771337592410081520240228793716146205),(238,5152326322788259186771235720724520),(240,120960709066909),(242,1144045712428351679),(243,15302459539),(246,17114833116),(249,117656200806486),(250,123153423212617),(251,11879702568),(252,109955994861584),(253,1085494515534463016),(254,17114734752),(255,132503769047200),(256,1548445),(257,11879686184),(258,1085495065156059176),(259,16175079583),(260,16980517041),(261,15828247720897538654240),(262,11879456808),(263,16174686248),(264,140204713058495),(267,14765711517),(268,16980590812),(269,881489780646695517812570234948),(270,10335994003),(271,14430052485),(272,16577429652),(273,2072733),(274,16577429668),(275,366468035024979071254777266264),(276,139104932921564),(282,68623849741191848776764721270425722943),(284,16979845265),(285,9076766473647597805703),(286,117656066457686),(290,15033172057),(291,12617752723),(292,139102986289324),(293,1144017671257694366),(296,12483698728),(297,2576168112700127722386565512773654),(298,871547570758171720647228760089),(301,1843359),(303,792724803009445925),(304,140203706294431),(306,15101255837),(307,1802387),(308,631425591254555267487008948396),(309,15100510232),(310,140202833797279),(311,1605779),(312,1540243),(313,10000318488),(314,1148557009308385428),(315,10671595560),(316,1008874494372872279),(317,1220742),(318,3481969),(319,623994626140793147028227350700),(320,53802659772108899043024988),(326,12819202207),(327,17114325164),(329,14161313940),(331,16980517024),(332,1302673),(334,1148553160078016699),(336,16980353230),(339,33615797800456339924670011851176018378201472794641),(340,17114833101),(342,140202833322024),(344,309520072655047512089650978848),(345,15235252372),(346,139102986469564),(347,67),(348,10367579136663049011280),(349,16711753768),(350,16644751446),(351,136905708412968),(356,1459208065542299657),(357,16845865108),(359,38387896287281850947977286),(360,9408924972658906865840),(361,8892371098750474666024),(362,9335178533160573436076),(363,8560127016499953066024),(364,8560226109437932265512),(365,1026932878649892996),(368,17047003262),(370,70126220915305778919956615),(371,38388006967746293205229647),(372,153824911597242194916258282357250884509704),(373,108203214755541699263078479),(374,262474119257666047147497807878),(375,9150242665829321605160),(381,1040455223410835663),(382,1139532216189313173),(383,1693419987123494985),(385,702630819223224348),(386,11946664084),(387,1026889992394014806),(389,2576175539736601690325922993635401),(390,7261394825205866787613918974517317),(392,9076834030390317596806),(393,16711024712),(394,1117016417075601528),(397,245448422574926069058715598029328151317532899547348996),(398,135254359744647),(399,8523395679382683246727),(400,1026930674324283416),(401,106389641527147773028442129),(402,3969690555134157295792213165938599909659099172),(404,210015244501051),(405,1139543211305631784),(407,1139528361791397984),(408,13134644792563942072388),(409,15053020595190753755202),(410,138546787582048),(411,126458266583142),(413,123625283051928999770120196),(414,117655798071382),(415,1148553160413659308),(416,344406966280452142938840918071694275706905),(417,1139528916714905624),(418,2251609936497299083896645445173292),(419,118210990170269),(421,14832746653),(422,287236245327364463160044789837),(423,38386973864501524803575840),(424,21103888037224655129748079772831506502),(425,11602063207604393162555713243870571578840268210242),(426,32039854985043498058162213),(427,126941195970631135958433804),(428,20771540433842114880613154476613959702),(429,102266259677224),(430,140203907317935),(431,1049449221612437528),(432,42041379124160925905425420178493874200),(433,14020088509750529450013),(434,126034796807881184953008164),(435,1139528916714831912),(438,95118896988200),(439,16980475997),(441,103367511405016791359545366),(443,314473646385435442613838397520),(445,314474552969101674194794111049),(446,14765711556),(449,855787293830684712),(454,609136323133350488997291417640),(455,9408965512751262154924),(460,106389641527147772424486943),(461,106390084249003342296588320),(462,126035128835749417312296977),(469,2271892346101135253292025345753104),(472,614066017811379571079953260632),(473,1148550411634614312),(479,14020088513050473963612),(485,1071984270166769830),(490,1085478022256066600),(491,9408911461862038290630),(492,13208377720165559361615),(493,123706870710429),(494,9076816019291618295955),(506,12618126937555850543126),(507,15033376864),(510,139104395952302),(511,12618009843414641926169),(517,1148550411030552748),(518,1148536115969646727),(525,5030612050871021793143035121401976),(528,1148555909729329329),(534,14093884494345342001211),(544,812122821762932697843544301585),(546,2535603292888472269315779217039385),(549,1148550410560438431),(555,968384434159108228),(565,6937198167393267421107041014636569),(575,140202833682592),(576,132506789158952),(590,279807395833728110513388732462),(592,1035953266204942409),(606,118211392823431),(607,792708303892570149),(608,46528010385273302637171533040167600148),(613,15436906723),(617,2576145825548512433959865410052175),(618,107599010140684363212816420),(622,1117015317967151224),(626,132506252402848),(628,1148555360443703471),(629,38388006967746293205286953),(632,12618144956902162350105),(633,16712081433),(635,13208440776058035019846),(646,3579060206902842753046),(649,124825391341390493196558377),(654,8523364123394603802664),(657,106389641527145573938094097),(659,1080944184649654312),(660,67797767502730360792979212129181892633),(664,1085494517682479270),(665,132506789404712),(667,32039854985043498058162180),(668,128108608430120),(670,314466089824209518744547098646),(672,136354542354552),(675,138555177050236),(676,136905372803112),(678,136904835670056),(681,38387453493360439626801177),(685,13208364209366677250121),(686,2292184664666116030829683314130976),(689,16712081448),(692,628946083992553136999522557980),(693,7464808182514804135206361469042733),(695,14020088508101261893661),(702,9798992004),(706,16710942744),(707,1080994217999302828),(709,1135037413527748780),(712,68177841807384),(713,13208377720715449483311),(718,812122821762932697843678519313),(719,1148557007630516431),(729,262469585527588075255755751428),(730,140202833731759),(732,131957436178623),(738,13577600837514064396368),(739,54503378359982797874707006628448223257),(741,562187679710131262906942409305196360622105),(742,123709890871320),(749,103367843577020005286076438),(758,1711436585126035507),(771,136905708085288),(779,8781695141206379520040),(806,14020088509751603200059),(818,38388006967745193223880735),(820,1711436585126035516),(821,126035128849273411609174061),(822,14093884491595690663998),(834,314470019017617731374748778528),(836,1080973871396036632),(841,140203706269886),(844,1751936540138848260),(845,104464342556721),(847,76171219038349435975631020),(848,107598678099293235598630948),(849,1842008532686258180),(851,124521868339641412000743429),(852,1751958533056086060),(855,3547447),(856,1022575349041176426090307510311),(858,309521584181288440345229762577),(863,3547417),(864,3547421),(865,3547423),(869,3350821),(870,14942340130748496445506),(871,314468205850267250514920595478),(872,1783483730447679532),(873,1819512527466643500),(874,1842030525603495980),(876,314471832996706020120186093616),(879,2150158273491347520844867620093956),(883,3252549),(885,106390158035979637335777305),(886,8276163990502839726534314276036674),(891,3449161),(892,3481929),(895,129661795582611912733114394),(896,126035018231867610875183154),(897,14610298737421724516418),(898,127243944051482240049889330),(902,119989097704059676727123977),(904,127008492937417),(907,3449175),(909,3514711),(910,292183169080179185646930468886),(914,120960709066900),(916,2576175539736011340464121482543136),(921,3514721),(925,3416421),(926,3449189),(927,3481957),(928,38388006967745193089622047),(930,88517128732696),(933,3481959),(936,1022571721747150195846537592854),(939,106390084249003342497554457),(940,38388006967746293204910118),(941,106391227947138112050356255),(947,38388006967746293205024816),(950,38388006967746293205008422),(952,36574286151890077655572502),(961,14020088513050473963580),(963,2535603292888472296343975930331168),(964,1148541615004549255),(970,1040449725516660871),(977,812120101569158100485778120709),(979,314474553079768619037713752093),(993,9408920465210988462200),(1009,88517128732700),(1012,1026930674324349033),(1023,38388006967746293205073982),(1025,124826276771591933837950998),(1036,871547570758171728896317431833),(1038,38388006967745193425207327),(1040,14020097521898996146268),(1041,12986944727638752878617),(1045,16107118704),(1051,126035128867289459990233148),(1052,138553766912117),(1054,1117010368754556953),(1057,76473782543651418662207648),(1059,314470019275912684102266372134),(1061,140200551743609),(1066,1117016417478754424),(1069,14765670533),(1071,16644964464),(1073,9408956492909435781240),(1080,138552827412601),(1082,13872496542763149090889),(1084,16107044936),(1086,1135037413527888044),(1103,1139536064412590180),(1105,126035128867289459990429732),(1110,38388006967746293205286972),(1111,106390084249006641569308697),(1120,812120101569198641129231818822),(1128,1148539965200187542),(1150,106389641527148872540463133),(1159,240188780772721991279255486486),(1161,14093884498194169839678),(1162,1720444885033271327),(1164,2353039321721917269672125079879748),(1165,1040449725516734599),(1167,3383639),(1168,2810185),(1169,1720444885033295903),(1170,3416445),(1172,13023964333070359560284),(1173,2535603292888878138225496202870816),(1174,309521885785522518650746675232),(1175,14093884498193834369086),(1176,140203706269907),(1179,115458653790277),(1182,3383679),(1188,17046683689),(1191,126035128889807458127282244),(1194,17114833053),(1195,1116981226327769118),(1198,3969757252139791343579595028697824770887467054),(1199,1040449725517078678),(1200,3137889),(1201,2576168111189302646921681460396064),(1204,64987179143083960426365063),(1205,255046176938117856474140295190),(1207,107598678058756989319151652),(1211,38387896215218208723165213),(1212,123709152665801),(1217,2535603293493525574025291447631910),(1218,16712081609),(1220,14362288214),(1223,1085491220154384585),(1226,139104060145843),(1227,262470492037476332793191841836),(1228,2040023),(1229,109959216545864),(1233,4685981958111478079561),(1241,1044947826982305928),(1243,1080989263015518232),(1244,3449209),(1245,3383655),(1246,20771337599837721755952508793843449885),(1247,14093884494344469831742),(1248,2089209),(1249,2576175540341064627155385100779568),(1253,38388007003775639376035900),(1260,103367843513966311968006217),(1270,9335183041156771029112),(1273,14094442945647475408958),(1276,2109610786955935926285395390889992),(1290,314474553079800153585719427120),(1291,2292179711696774792755625400336416),(1294,17281748995341499459303909360840900616),(1297,13577312604388730724423),(1299,287236245327382478658266857508),(1305,12617969311018801242119),(1310,115758927341155737255051300),(1313,103367843513964111937658905),(1316,9150598493086475280504),(1319,140202162643145),(1320,106390158108042179712901137),(1323,84630304899092368748363784),(1324,13208413752811003355174),(1331,3121509),(1337,1108003719927357575),(1338,1148555360443572383),(1341,2040039),(1343,13208332683068834390054),(1350,1720444885033213983),(1360,76472970796824789261975684),(1367,38388007003775639510253630),(1369,16643334168),(1370,2031657),(1372,8855401035659521876039),(1375,114861087508177387602190381),(1376,7674638254518985408648),(1384,7674638255618496987271),(1385,106389051217824415410790417),(1386,108203214782563847118823462),(1390,1117002664724062233),(1392,123314603042287727034376258),(1396,16712081633),(1397,14093884498194169970750),(1400,9408956494009484279928),(1402,103366625961301253099692054),(1409,7674777890300112208007),(1413,9408979024650863870072),(1418,37783433336941040001228877),(1420,14020097521898996146236),(1421,9150553421901131186296),(1423,3088741),(1427,107598678058756989990314020),(1429,74960817064825511073480744),(1435,127008023060630),(1440,9298167939327006572692),(1444,1044945627757215825),(1448,124825428261900238447108166),(1455,1026936177184374916),(1460,9076798001593969787026),(1462,8412697197792869286036),(1465,119688342092277903713206338),(1481,15827743316089871466528),(1484,2576168112700718175857000131002400),(1489,2535581005434293326926520235851801),(1490,107599010100150317097787465),(1491,1117002665260949529),(1492,1067478469435760772),(1494,140202431144134),(1497,2454463750953809599533818548191264),(1500,2535603292888878138225495933952025),(1517,8855464099249048592480),(1520,14093884491596093440062),(1534,628946084324738670260160675976),(1536,139102650998985),(1538,106389641527148872540037137),(1542,138003609215111),(1547,107598678058758090038738980),(1552,1148538315932745878),(1567,3969998171224864727779392751712516402667880470),(1572,119860593524760),(1577,9408884439712303276198),(1580,16644751479),(1581,1148553160883421307),(1584,38388007003775639107592223),(1590,103367511418528140332621849),(1591,2576128491667288936085707345477676),(1595,1013431976714690761),(1600,109959283679319),(1608,1148557009710866622),(1610,7748791630851748451635522859499567),(1612,4847810368919319084661649793810464),(1616,1144036915261579422),(1620,124523639573898044044517412),(1630,107600485893726007131431013),(1631,13577600837514064363600),(1633,106389641527147773028409361),(1635,1035953266741813272),(1637,9150666049822886010953),(1639,1035953272043544681),(1642,1026935627428962436),(1644,507587455961990950708201242668),(1648,900764460460318744),(1652,17046683769),(1654,9150485859658302169097),(1656,139650795937950),(1658,10603913239),(1661,13208332683068834390057),(1665,126036604642849102045700197),(1667,1035913683048079393),(1671,702640713216827416),(1673,1022576859644949537476464681022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7c3ce820b064d 0x1f54110867717c2 0xf4c3888b69181a 0x9c410f857d08ae) (w 0x82e0ec87bf08da 0x5343ea83650f2d 0x191c08384fd0d02 0x86404a82c10bfe)) (q (w 0x1f4c307861907c2 0x28f204ac01b0346 0x59c2638be1029a 0x14e416083df0faa) (w 0xa841c0832d064e 0x82c20185b9012a 0xdb42c3836f01e6 0xd9c02483d510f2))) (q (q (w 0x11b4145811d06c2 0x19c22b857d0f7e 0x324042821f03b2 0x183c1e9867b03ea) (w 0x9c405587bd0fa6 0x21600d87df0346 0x161c3bf836f1725 0x124678863b07aa)) (q (w 0x15f41b380f306c2 0x87c600806708ae 0x1f4c30786190cf6 0x47423681a304e2) (w 0x6c05587bd0f7e 0x4762188218812b 0x1ccc34081050c8e 0x18ec3ba877f127a)))) (q (q (q (w 0x11b414580950642 0x1f4c30786190f7e 0x25600d80ab0f7a 0x26fc0d58075132d) (w 0xa341d188fd0cda 0xa5c15187db0506 0x2b4c3d0812f041a 0x68c3eb82b70652)) (q (w 0x1dfc3998775127a 0x18643e9860f0c76 0x83c15240758036 0x56c146420b8346) (w 0x59a12bc32b0416 0xca62be82af82be 0x1f52195c27104e6 0x1d4093845d063e))) (q (q (w 0xc843e687db0c76 0x21404a834304ae 0x18643ef81a30656 0x183c1e987d7056e) (w 0x6c05587bd0fa6 0x9c403380a080eb 0x2494240866704b2 0x19943cb83910fb6)) (q (w 0x1924236892301da 0x26ca042c21f087a 0x331c006835306be 0x12f422e84910faa) (w 0x19c22b80c31236 0x1f5c15b82710656 0x3600d821f07a6 0x256030817507a9))))) (q (q (q (q (w 0x15f45a081910145 0x25a2050c3d304e6 0x18406881750116 0x1f4c00681a70142) (w 0x7d403a86610156 0x22e00d80c9043e 0x32404580850f7d 0x2ac3de87d30c1e)) (q (w 0x272a042c01b00ea 0x28412c891b198e 0xf4c184821f001a 0x6c3de843d0cc2) (w 0x15c423081d2801b 0x147433181d70faa 0x24f4195812f041a 0x9743d089251376))) (q (q (w 0x1ddc3ba825904c6 0x1f3431d89cb0d6a 0x25dc3df800d0642 0x1d4324843d010a) (w 0x1f5c30780ab0f7a 0x6c30c82b70fa6 0x1d60778b40801b 0xa34042c15b02f9)) (q (w 0x2d4157408b8522 0x90c00640a18afa 0x28e1388328801b 0x282055c0b30609) (w 0x341fb40a184e2 0x5e41ea400d8482 0x120404540c380c2 0xa2045c20f0416)))) (q (q (q (w 0x185c0bc858d197e 0x41a064c0610a72 0xa340ad857f132a 0x2622077c1a30416) (w 0x2540d4400d801a 0x2ac051815b032a 0x25605980990402 0x15cc2b880810755)) (q (w 0x2494088866306e2 0x1e7c3cb80e50d86 0xa2c49180ed021e 0x184c324846d017e) (w 0x106a051c43d024a 0x872076c21f1656 0x2c6c07680af00ea 0x1fe4051881300eb))) (q (q (w 0x22644818481012a 0x107c48488e111ee 0x1f745d3821f07a6 0x2072051c01b11aa) (w 0xd1c10b88130862 0x702076c01b11c2 0x23b449e8b371246 0x10f41df81810f0a)) (q (w 0x226405180ed0ff2 0x242432488e111ee 0x1f745d3821f083e 0x6c00688c511aa) (w 0x28e00687dd047e 0xa2c0738431042d 0x18943ee811f08da 0x3b413b881281db)))))) (q (q (q (q (q (w 0x43e48488d501db 0xf4c10f848100e9 0x98c12e86d480eb 0x15c4494839a824f) (w 0x8bc26041c18c26 0xa8c369812f000a 0xa1414485730d7e 0x39c49587370506)) (q (w 0x192447b8899115e 0x49431288e10c26 0x6c019843d0fba 0x1edc1778ad0800b) (w 0x23b20ebc391074a 0x1174230831f03a6 0x70447b8899000a 0x1f74092843d1166))) (q (q (w 0x1600d88e10c92 0x5e422e8c990795 0x14144768301063e 0x26ec49e800509fe) (w 0x1114395826304ba 0x9c405081d70eae 0x189447086130c92 0xf4c21e87dd024a)) (q (w 0x452002c01b1166 0x4bc04480231636 0xe441d2845d0f6e 0x58c22287870522) (w 0x22cc0028259034e 0x2384309864900ea 0x1f7409283b1041e 0x235408787f9087a)))) (q (q (q (w 0x16481801b1212 0x1edc3c787331985 0xec421e8299077e 0x238400280ed0ff2) (w 0x235448486490fba 0x2314051823f0036 0xb52002c00d0fba 0xdda011c01b0346)) (q (w 0x1edc24e88ed0752 0x24c0e5817b09fe 0xe0407280e30052 0x94c128829b06d2) (w 0x191c32b89ed181a 0x240c01185f70bfe 0xa0c678834100f6 0x10c03080b90092))) (q (q (w 0xd9c07982710c4a 0x238444c867b0142 0x494600821f0346 0x204c23682230ff2) (w 0x23543ee8ba703b2 0x1f74462823f0036 0x2b02021c005001a 0x1f41c887b7041a)) (q (w 0x1ccc08886eb14a2 0x1a043cf879d0d86 0x1d63ee80bf0516 0x1a1203dc2230009) (w 0x77c2c682490862 0xf1467880290bae 0x83c33d848100d2 0x1f6105828301de))))) (q (q (q (q (w 0x115422483b7010d 0x72409e40898542 0x86433c81e30caa 0x1c02e808907fa) (w 0x83c0d180a119e2 0xa5c09d80ef0416 0x1a9a044c67b01de 0x1a8c16087b700aa)) (q (w 0x24f419380870666 0x10d421d80e101f2 0xda40528381029a 0x25dc129868104a2) (w 0x27b41658c0d020e 0x180c32386550cae 0xbdc0798cf10046 0x226433d8c0100c2))) (q (q (w 0x2243fc812511ee 0xcc31288d508da 0x1f7405f81a30142 0x2572011c8130516) (w 0x13140d88681137e 0x5e427e873b127a 0x1cb439586370602 0xd3c2c6859711da)) (q (w 0x6cc06786eb011e 0x8c4598ccb0746 0x19ec05086250516 0x4940d188e11132) (w 0x22448187dd0ff2 0x6c46a881308da 0xa84110823a8047 0x2c2043c3d305fa)))) (q (q (q (w 0x157426885970b2a 0x86c33b82c30aca 0x191c2ee85e90c9e 0x1cc413e872d0e76) (w 0x1302047c3a30962 0xacc1178093814a 0xc0428e817909fa 0x19f4476858d0c6e)) (q (w 0x24f4047868112c6 0xd3c39b872b0d7e 0x238447b88990962 0x76445983a3024a) (w 0x23e00d80a1010e 0x2ec27b830f01bd 0x2945b986bf1376 0xb0c16287690eba))) (q (q (w 0x2ea448c85c10e4a 0x191c2ee86770aca 0x6c2c784c70746 0x8ec056840e8147) (w 0x19dc12685f704a2 0x3440d18565093a 0x8b456a40ad863e 0x17040cb875d1376)) (q (w 0x163c051816b015a 0x1184234831f11da 0xe8c043808f08ba 0x76400388b31996) (w 0x23dc44c83d30142 0x1f7409281a311c2 0x8c00d86251206 0x1446288d50112))))))) (q (q (q (q (q (q (w 0x3403d87f90086 0x1600687dd047e 0x2ec52b400d9332 0xb1435f82210da2) (w 0x1cdc12c826304ba 0x164259844513f2 0x201c14c87af074a 0x1fb421e812512ee)) (q (w 0xafc2fe80ab02d6 0xc4c461841f0a0a 0x18e419e88850f9e 0x184c45c8649117e) (w 0x3445d8005039a 0x53c3f640238036 0x181c218843d0bf6 0x22140e688a50302))) (q (q (w 0x22fc45d8639067a 0x32f404c40438036 0x10f43af87ed0e76 0x10c1d1830b0b82) (w 0x8c280858f0ace 0xcf445d88b90c26 0x1431c800d039a 0x8fc3e740058036)) (q (w 0xcca002c005001a 0x23040a889d90676 0x1bcc39c896b0e36 0x33ec289816f0e9a) (w 0x104428384c708ca 0x16443ee400d85c6 0xa5c03e813a8047 0x10e00284650116)))) (q (q (q (w 0x10a03dc8711211 0x68c05081490186 0xfac04a820f00f6 0x10e0028023026a) (w 0x10c03ec23f0045 0x10e002830910f2 0x14f42188aa10569 0x49414188130182)) (q (w 0x1fe4003820b01de 0xd411180a11206 0x8c1f5807b0346 0x4d4021807d0036) (w 0x343a021c0050046 0x69c39481fb00d2 0x331c061832b04b2 0x2543de843d01ee))) (q (q (w 0x6c30684130fae 0x2abc11a877480fb 0x1f34190802f027e 0x1f6c209860d00fa) (w 0x119431187dd0fa6 0xd1203ec01b056e 0x2e64487824f04c6 0x1c741ac892d01ce)) (q (w 0x11943118125087a 0x2d7a043c6130c92 0x226055815f0c12 0x1fe404c80b3012a) (w 0x23dc47080871206 0x1f409a80c70486 0x6c0218005056e 0x26405980888087))))) (q (q (q (q (w 0x2acc021407d8036 0x272021c043047e 0x8a43df854902de 0x12b43d084310472) (w 0xa0c689872b15a6 0x8243de8117054a 0x11940d18223052e 0x6c3e985850822)) (q (w 0x1a7c0cc80848113 0x1664006820f0a92 0x1f7c309837b0b1a 0x1f5c15b8a7b0112) (w 0x6c3e985850a0a 0x237a006c3130fb6 0x862042c01b0ac6 0x1c6c218879d13e6))) (q (q (w 0x494278822d121e 0x23ac3fb8ab912d6 0x2142b189050446 0x29ec232862307d6) (w 0x31c18984110612 0x216006823f001a 0x12044c1c501b9 0xf2042c043010a)) (q (w 0x104446d87f105c6 0x2244b5403d8036 0x6c17184c70a0a 0x239c04387f28113) (w 0x17f4055803d0112 0x119415f820f0a92 0xf6330841114f6 0x1c045d287a30b65)))) (q (q (q (w 0x1c64109873b0df2 0x1b3c0b980ab0e2a 0x14144b587f709e2 0x21c3098ab9098e) (w 0xfac47988df11d6 0x104418484650c46 0x6c32482b7018e 0x22c11f803c8117)) (q (w 0x34063831314f6 0x140218085056e 0x238444f88e2801b 0x188c1a8403d8036) (w 0x15343e640438a02 0x12fc60b40858c8a 0x1c5c0c285db15aa 0x188c10d80c50f32))) (q (q (w 0x1ce4280858f08ca 0xb2406f408b8312 0x1b9c106808b003a 0x10ec60287030f6e) (w 0x1ae439580610862 0x134c0c488b30aa6 0x11944d1858f0a02 0x23dc44c81a30142)) (q (w 0x49431180c70e3a 0x7601a82230ff2 0x9442a986570239 0x18430b80290b1a) (w 0x25ba045c1790a72 0xfec2ed8057058a 0x1cec48f86f70236 0x12c4396872b0e5e)))))) (q (q (q (q (q (w 0x22c45983a31996 0x188c063801d11da 0x68c05085bd08ca 0x88c3fc812511ee) (w 0x1ec09a801b006a 0x141f58023007a 0x268c042401d801a 0x494258403d8b0a)) (q (w 0xcb405583910ff6 0x153403482dd0bfa 0x22d43dc80430c0e 0xf460289a311c6) (w 0x512034c01b08ca 0x634152804f03c6 0x3540b6843105ba 0x414021820d0a4e))) (q (q (w 0x1eb42b4810d01e2 0x6dc30381f91152 0x68c11180a104e2 0x6243958c0500d2) (w 0x11941f5867b1346 0xf40638a7b0b7a 0x15c19240438036 0x46c1fd85db0512)) (q (w 0x1cec48f88030dee 0xd3c396872b0e5e 0x13fc1d1850d0962 0x181c31f871d1156) (w 0x88c0db87f31a0e 0x23bc46d88e70346 0x188c15b80c70086 0xf453d85bd08ca)))) (q (q (q (w 0x7401e81350036 0x7611f800d000a 0x190201ec0050046 0x1f7c021c1a3036e) (w 0xf400e801b0b7a 0x9f4074401d801a 0x1dd43be8925127a 0x104c04885150eee)) (q (w 0x16f431187dd0fa6 0x47c03a403d8036 0x9dc123881300ce 0x238404387f90402) (w 0x1194311824311ee 0xf406381350c92 0xadc002800d003a 0x1fa401240578036))) (q (q (w 0x6c47088a90fe2 0x23dc04387f8804b 0x15c03e80250486 0x7401e80c7026a) (w 0x8fc15b8005001a 0x14006801d007a 0x153416c80a0804b 0x1f3412c82dd0722)) (q (w 0x22b428082cf06ee 0x16142b389a309d6 0x6c32484650fa6 0x17f405587f0807b) (w 0x22a43958607115e 0x119446d89a30312 0x15e00d803d14f6 0xea437681af0349))))) (q (q (q (q (w 0x6241bb8a150f0a 0x1fcc456850102d6 0xadc32484650fea 0x62465440698ace) (w 0x248c4b086ea80eb 0x1d4455880d0746 0x65430382510256 0x2ac0a6815b0442)) (q (w 0x1a410080990166 0x15c30985671772 0x31c53d864908ca 0x4d401e823f007a) (w 0x1400e8025007a 0x13cc469400d801a 0x1413c88d50fa2 0x16f4021401d801a))) (q (q (w 0x9e446b88d5003a 0x7600d800d000a 0x9600683f711a9 0x26ec3a881c514fd) (w 0xf600d850505c6 0x6b42ec887d07cd 0xc5c05283910582 0x1ae437980df0632)) (q (w 0x1ec40918059007a 0x11dc3f788090532 0x17ec2fe80890156 0x8fc15f820f0a92) (w 0x198412287d1018e 0x1417188d3003a 0x232c53d88cd0a0a 0x6c0128313001a)))) (q (q (q (w 0xf600683f6804b 0x2b5449783f30d61 0x26ec49e8177016e 0x184c32482450c46) (w 0x14042c784c7003a 0xf446a8a7b119a 0x1f4406380251196 0x15e00d8005001a)) (q (w 0x2643f7843703b5 0x1a842b5834d029a 0x1ce43ae88211632 0x22240b580570f0a) (w 0x159c3098649119e 0x131c00e800505ce 0x29ec46685010b1e 0x34465803d11aa))) (q (q (w 0x3c002c01b004a 0x90c00d87d2801b 0x7457488e0803b 0x9600d800511be) (w 0x92a01ec2650f9d 0x79c5b4405782ca 0xf6a034c01b07a6 0x83c09b820103fe)) (q (w 0x216c2218b6c80eb 0xc7c0ae82fb04f6 0x21600d83d3090e 0x12043c2650009) (w 0x7942ea408984d6 0xdf40098cd51752 0x6c002800f0cf6 0x305c186802e8027)))))))) (q (q (q (q (q (q (q (w 0x1e6439d89b9030a 0x16340a6867f0f2e 0x12d425c85d5036a 0x183c273801310fa) (w 0x13941e98183041e 0x22e00d8007000a 0x14cc0bc831d0051 0x22c3ea808f8c6e)) (q (w 0x60c107832b054a 0x22e002800f0f9a 0x27c42382310101 0x1e5c1a4858d0d86) (w 0x245462481e90f3e 0x1174241847d0076 0x6840ba81b5031a 0xadc0c18b5f0afa))) (q (q (w 0x79c1e9828b0fae 0x131c0d38005001e 0x34c188403b8036 0x1c004815f016a) (w 0x1efc0c184e70076 0x9fa004c005001e 0xa7c00487d50a66 0x4e43d0808b034e)) (q (w 0xa2c324866109ca 0x60c10780570f7e 0x1ef400d867b000a 0x21c3ee86190112) (w 0xc3460b4009804a 0x1afc39d81850982 0x2bac3cf87970f32 0x6d42ea814d0b1a)))) (q (q (q (w 0x4c524887d0972 0x189404387f909ce 0x15c409828b017e 0x70c48486130cf6) (w 0x83c152831509ca 0x2840038b5f014a 0x1400783d30306 0x23c19b40078036)) (q (w 0x60c10780a1000e 0x15cc0404007800a 0x1e7c3cb86c3106e 0x12ec2c6845d0cfe) (w 0xb0466a8ba90baa 0x10c421f837d0062 0x6c002800f0c92 0x29400180d28027))) (q (q (w 0x1174080869f16d2 0x2bac48984790b1a 0x1e443c286c1127a 0x184c32480130cce) (w 0x1400781e707a6 0x9640d381cb0036 0xc544cd87b7000e 0x1fe444c88f7001e)) (q (w 0xa2c05f8625010e 0x15c0e189091026 0x19ec0028183041e 0x81c01280090486) (w 0x60c2b182bd000a 0x4b40024003800a 0xc01282430a32 0xdf45d485d8800f))))) (q (q (q (q (w 0x1a442a8147096e 0x6a40ca801b0306 0x18dc2d285a70286 0x344598505066e) (w 0x70c10780570d3e 0x13fc00281830cf6 0x9400382070036 0x145748003000a)) (q (w 0x22f428288a4800f 0x1c15e8a7b130a 0x20ac001c0250006 0x1c4cc8902800f) (w 0x174a001c0031186 0x21f42d28531030e 0x99c01f81ad0b9a 0xf0c1698191015e))) (q (q (w 0x16441908cc70cc2 0x1ea003c01b09fe 0xfac2518009865e 0x162c650898e8027) (w 0xf0c24085d910fa 0xee00d80050cf6 0xea015c6090055 0x19ec103820f00ae)) (q (w 0x8c330803b800a 0x8e002818307d6 0x32041038c610f7d 0x8c0028183000e) (w 0x1e00287dd0026 0x4c011c1c30669 0x1b7c38040138946 0x5cc0c987a3174a)))) (q (q (q (w 0x1c5437987390456 0x11ac2e5896b0d9e 0xfac263850505c6 0x9430986490c46) (w 0x22cc56e80c711ee 0x582040c00308ee 0x1e7c0ca86bf0126 0x169c34381a70352)) (q (w 0x50c34f81390b1a 0xa2c04088ed0a66 0x204c02b8add08ee 0x81c107803b0ff2) (w 0x192412180c700ea 0xfac33d80130cc2 0xadc00281830c46 0x158c00d8003000e))) (q (q (w 0x2aa003c0050306 0x6c10084510056 0xee003885e8057 0x37c5d2870d0e05) (w 0x1ae439c81930e02 0x4645a887150456 0x204423b8a430212 0x1b3c5af80a504b6)) (q (w 0x192430987f7028e 0x5fc06385fb0bfa 0xb8c32085470242 0x191418484190a0a) (w 0x1443c87db0386 0x23cc44a80030c46 0xec53d88eb098e 0xe00d8025000e)))))) (q (q (q (q (q (w 0x1e35486c502b1 0x96001858f14b1 0x238201dc9990fb9 0x1ffa02bc01b1332) (w 0xdf401882c102a6 0x3c459830b0862 0x15c28084e70c26 0x2064cc8003000a)) (q (w 0xb043cb80fb106d 0xdf4332891504a6 0x117408c828b017e 0x2da43fc881310aa) (w 0x9940f3808505f6 0x159c324800507a6 0x22cc66586370c4a 0x3400d80030b7a))) (q (q (w 0x2064cc8081066e 0x21e1d3828b032d 0x9aa044c01f000d 0x1502045c0050486) (w 0x23e002808b1332 0x260c3ac87450d35 0x128c141822d0516 0xc2c78649000a)) (q (w 0x13dc0068ce08127 0x1e6439d81850662 0x24c0cb892f0f2e 0x159c30c86490486) (w 0x740018509011e 0x20dc05c8072813b 0x1e7c3cb87950d86 0x199448a82c10afa)))) (q (q (q (w 0x1174145837d0062 0xbec5b487bf0b9a 0xf4c0f380850f7a 0xc2b38005007a) (w 0x3400d8637011e 0x145404e82430faa 0x222006c003003a 0xcc43508c95085a)) (q (w 0x6bc39d875d0f36 0x1d643a389bb0e96 0x19242c78983004a 0xc2b3860d0c32) (w 0x15c040803a804b 0x2624006c08f001a 0x4e404387ae8077 0x96c0e888a5100e))) (q (q (w 0x231419e82bb0a02 0x8f42b386490076 0x128c0c1800d1176 0x3600d8003000a) (w 0x1f8c05980eb0055 0x66c54687bf0f7a 0x3400284a30fae 0x24f400182b70116)) (q (w 0x1824065402b8eea 0x3f43a0403b8156 0xf600680030f4e 0x188c00180930ecd) (w 0x185a02bc08b001a 0x15c3ea82f917fa 0xa8c0f581f70316 0x16f433d815b051a))))) (q (q (q (q (w 0x140c180610006 0x5e401287d480af 0x654128818d02da 0x1efc3a28057020e) (w 0x18401d87bd007a 0x128c01582ff0f9a 0x7428a808b001a 0x60c12c80a10006)) (q (w 0x96c3df4025800a 0x2c643c2893d151a 0x22c0068243004a 0x96001801d000a) (w 0x9601282430fad 0x5e417c81dd0c2d 0xc2de867b0a72 0x299c58c402b80c2))) (q (q (w 0x53427f825909aa 0xa4c160864302c2 0x32c1f485fb0c12 0x1400184510166) (w 0x14251802280af 0x2245134023804a 0x1ce001858f0db2 0x1e5c58a89bd006d)) (q (w 0xa8c141892f032e 0x98c4ab807303d6 0x128c12c803d04ba 0x184c47b82b7000a) (w 0x131c00682e70ace 0xc470850102d6 0x6c01280230c92 0x26ec04b870480e7)))) (q (q (q (w 0x1db43c2878b0466 0x20658c81c7115a 0x163c28084c700e6 0x192400686230006) (w 0x8c01288e10c26 0x163415c40738036 0x13f43db83a70982 0xbbc05288b315ba)) (q (w 0x6c411280670082 0xc0ad836d02ce 0x1060bc8025001a 0x22cc56e8ced05d1) (w 0xc1e5861705ba 0x943db8179001a 0x2c9c637867c810b 0x1d7439d8037127a))) (q (q (w 0x270c2e182890ebe 0x5340c580850b1a 0x48c0b08107014a 0x83412887b7032a) (w 0x10414682a303d6 0x31c47b86490c46 0x23842b38613001a 0x21600d8003004a)) (q (w 0x145c015c02b1165 0x9c44ab8813010a 0xf412e82630142 0xadc00184a304b2) (w 0x23b447087dd0046 0x1401d87f900e6 0xa32042c01b004a 0x28413882a30082))))))) (q (q (q (q (q (q (w 0x94002803b0ff2 0x1040b280d68083 0x1400188e10ace 0x282020c01b004a) (w 0x1edc0d383a70056 0x7ac10681f70b92 0x9447085670082 0x22ca015c01b0006)) (q (w 0x204c0158517037a 0x24f413e8a8d12ae 0x21458c87850f1a 0xec3fc807311da) (w 0x8c00180050946 0x343ee80c711c2 0x22b2012c01b004a 0x340018477007a))) (q (q (w 0xac3a281d08057 0x1f4c2c280570f7a 0x8c00180050946 0x188c040402b8036) (w 0x184c2c78649001a 0xee26380030a02 0x22a4023825b1015 0x6c0068003000a)) (q (w 0xa940a58738807b 0x8940a6818b0d42 0x184c2b3803b04b2 0xaec3228641007a) (w 0x9401580230006 0xc08c87a68077 0x96c4064003801a 0x236c02b87f30006)))) (q (q (q (w 0x29ec011802b0076 0x60c00d8005004a 0xb340dd4003800a 0x1f3c00c87e0800b) (w 0xd2c10b400d8006 0x2d040c883dc8047 0x9613d857d07c6 0x242a011ca4f0045)) (q (w 0x1a82015c00319d2 0x159c19883d906aa 0x184102884a8077 0x1204168832b054a) (w 0x1f201ec20f0f9a 0x90c01e4041812a 0xa3a01ec8790056 0x2841528061040a))) (q (q (w 0x22cc107848105a2 0x11e0158879007a 0x30fa02bc2430019 0x1efc67a814d08ce) (w 0x4404c873b123e 0x159c0cf87770eea 0x16f43e989b70122 0xd443888390826)) (q (w 0x1352039c01b0032 0x18240a68227126e 0x145405580990166 0x1ce12180728103) (w 0xac00c8c5900ae 0x13741934085808e 0x28403384570096 0xb0412c826f07c2))))) (q (q (q (q (w 0xf4c492894f0cd2 0x24242b3821f0c6a 0x6c470802b039e 0x184539825e810f) (w 0xa7401286a104a2 0x8c1e984cb11da 0x159c309821f0c6a 0x238401581cf1212)) (q (w 0xb9413d40898036 0x257c17a8bad1682 0x22e01183d30a72 0xd8c2b7839919b1) (w 0x204c43185930252 0x12c39687470f1a 0x131c043873f081a 0x23b40a08089004a))) (q (q (w 0x49421e808b0996 0x24243fc86130ace 0x73c0118635043e 0x23dc251802b07a6) (w 0x8e00d87dd11c2 0x324402f82950275 0x2840db884307be 0x194c15481ed1616)) (q (w 0x242411181a304ea 0xea012c01b0056 0x1cac476873b1376 0xa429185390e5a) (w 0xac41c181750f6e 0x19c128828f0352 0x2840ad811f02d2 0x2644098191032a)))) (q (q (q (w 0xac00880ab0402 0x184c3ee841511ee 0x16f445980250ace 0x12e00d88e10946) (w 0x1afc0f7800101bd 0x29439b8a170d32 0x59c2948ae10066 0x96436286cb0142)) (q (w 0x7c0a68159000e 0x228c1b1856f0cd2 0xac421e8925129e 0x10543098567024a) (w 0x1edc14c88128003 0x1f7420a83231046 0xe7c2e24007887a 0x5e4176858d0052))) (q (q (w 0x28401980610c2e 0x17ac1fa825906e6 0x19a427f85010282 0x448f827d077e) (w 0x1cb43958731124a 0x49421e82b1000e 0x184c2b3804b0ff2 0x231420a80c7004a)) (q (w 0x1f74459802318b2 0x16f404288f711c2 0x6c25182b7008e 0x1e8409787be8003) (w 0x7f421e86b50eb6 0x7cc20e87db0f7a 0x1ccc12180030032 0x7428c802f0efe)))))) (q (q (q (q (q (w 0x7cc01a887100fa 0xac00c841d18b2 0xe3a003c0030612 0x80404c860302b6) (w 0x59415240238156 0x9610782950896 0x234409e807710c5 0x13402480451842)) (q (w 0xd7402e81a906da 0x132c14e820f0142 0xf4c015863500ca 0x21f41f040298036) (w 0x51c1e080171752 0x13a4205860310c6 0xa40d381650b56 0xa7401180250276))) (q (q (w 0x44c03286350996 0x6c01581fd07a6 0x8e108820a802f 0xe744dd815716a1) (w 0xe9418c86f50de6 0x107c18487b719da 0xc17188e10a0a 0xe4c0ea40258036)) (q (w 0x1d2c3958ba50956 0x1c6448f873b0326 0x204c23383ff0e2a 0x14141718025025e) (w 0x45c20f88e1098e 0x9600d8003087a 0x5940ad82d70141 0x23b42998269033a)))) (q (q (q (w 0x1fe40118909004a 0x83c00b88c50082 0x1c3ee890303fa 0xc2425182b70056) (w 0x7b403d40078036 0x4945d98431087a 0xc1c00683030c1e 0x1cc00d80030032)) (q (w 0x107428f8c5900fa 0xe8c184802b0032 0x3d2006c001000e 0x78416d80790672) (w 0x2e8c14784310706 0x5340ad815f023e 0x24244098191032a 0x2ac10080990166))) (q (q (w 0xc2401589550022 0x4600d87dd11c2 0x24240d1859f1615 0x4c401b401787a6) (w 0x1cb4398866b04fa 0x159c40c843d142e 0x1fe40928017004b 0x23dc1d1802b0022)) (q (w 0x107c2de8ccb11c2 0xe32008c01b0fba 0x35409d854f05de 0x56c14a81b105ae) (w 0x210c648819d0406 0x2c2c05081b705aa 0x24240d186530552 0x6c0f3807d0056))))) (q (q (q (q (w 0x1f43fc8125004a 0x1f74665841f0022 0xe8c00688f711c2 0x418480070b7a) (w 0x1dc2000c01b0946 0x234a003c1d508ea 0x3601582ad0082 0x33d40c9839d000d)) (q (w 0x1ef43df87a10faa 0x6c00182b70fa6 0x1ddc3ba89bb0486 0x81c1d98ccf0c76) (w 0xc2462c83f70016 0xac00c81f3082e 0x34415801b0006 0xd441c803d10e2))) (q (q (w 0x4015801903e6 0x12003c0030036 0x12041e18af10912 0xac011800f005a) (w 0x2d441bc81d4800b 0xb8c28289bb0ea2 0x1fc01c400d8006 0xccc3a686a302e6)) (q (w 0xc64053839703aa 0x1ae437984c10f46 0x23dc0c9839d001a 0x141467680bf0f6e) (w 0xc45982e311c2 0x5c4029400d8036 0x2f453f855b05d6 0x1c543a3831918da)))) (q (q (q (w 0x20f4171800d0dea 0x33b40df8505118a 0x131c31480051166 0xecc4ab87f911da) (w 0x7f4005854100ea 0x23843ee890311aa 0x415b802b000e 0xda002c01b0006)) (q (w 0x202003c9250ade 0x232c5ed863b163e 0x20e443887d10216 0x642de8955055a) (w 0xfda006c01b0056 0x4c11e40118002 0xbe45a480c88027 0xc4133857d00ce))) (q (q (w 0xe841ab40178a72 0x8e2b6843f00e2 0xec2c9843f000d 0x1002012c4c70e76) (w 0x14dc1e684751446 0xb04218843f07c2 0x5c414382368053 0x1d7401480070bda)) (q (w 0x1d344dd86af0e36 0x1a8400f80250e9e 0x249439d85670662 0x16bc62d40258326) (w 0x10c42e684b5077e 0x314c046402d8c66 0x5e417c8103009e 0x99c033857d005f))))))))) (q (q (q (q (q (q (w 0x1f5429c802d0062 0x1f343eb8925004a 0x17ec4bc402d99ea 0x1634349868f0f12) (w 0x6ac0f8884b0b86 0x1e0c32686470da6 0x15f439f81270f1a 0x99c01d83330d9a)) (q (w 0x10c421b843f0062 0xf642b385150c1a 0x1e2463b806a806b 0xec160834907c2) (w 0x24c41f040378662 0xd2401187890582 0xd8c15389970b1a 0x1cfc39e878d0ade))) (q (q (w 0x1e3a01bc3d9006e 0x39423883bf0dfe 0x15f201cc3cf0c96 0xc60188267006e) (w 0xa040b3819506b5 0x184179832707be 0x17342da81a70656 0xd401c80310972)) (q (w 0x145430684c70b26 0x11fc00587a10fae 0xbc41eb40358f9a 0x5c2e684b50b5e) (w 0x1d7c01a87d50a72 0x1d1406a802d0e8e 0x1f343de847f0266 0x14543068019056e)))) (q (q (q (w 0x90c0058057003a 0x400680110026 0xac00c8c59000a 0x4e12e864c8023) (w 0x4c4cb847515e9 0x98421b87bf19ea 0x2afc0f7858d000e 0x1a24041839d0b82)) (q (w 0x1f443de800b0f42 0xc242de82b70fae 0x1ddc492873b082e 0x1df413e8775123e) (w 0x147c43a801d0ace 0x5200bc0570c1a 0x98453a82ab0842 0x5a00ac48d052a))) (q (q (w 0x4400680090486 0x4015801918b2 0x10dc0144009800a 0x2152006c75f0e2a) (w 0xe401884b91606 0x184c47b82c1001a 0x3c46288e10ace 0x6c3af87471166)) (q (w 0x1a8c07080fe801b 0x265c199826300de 0x5e21b80388023 0x1e3401180130021) (w 0x1d0c39f873d0d82 0x184c47b800d0662 0xf6400b80330ace 0x22cc00788c50e8e))))) (q (q (q (q (w 0xea006c01b11c2 0x463098331058e 0x840118155132d 0x7c40dc401980da) (w 0xb1c00f899704c6 0x1cf43c680130032 0x15400887430e7e 0xf642c9800d00da)) (q (w 0xadc26380250e8e 0x48c2b3861311ee 0x33d462c800b0f6e 0x9ec03080a50266) (w 0x5c3ee85bd0f86 0x11fc4ab800f118a 0xac15687f91166 0x238400088d50a82))) (q (q (w 0x3600d80050012 0x460308539005d 0x4447681410019 0x4cc3e180d504f6) (w 0x142de88b3001e 0xac00088d50016 0x9b4034400d8012 0x36a007c4850c6a)) (q (w 0xb8c2e386f51a06 0x48c47085670c26 0x1edc2de8ccb0612 0x9c06f40118036) (w 0x1afc48f8a3306e6 0x133c37e86f30bde 0x31c02c81230882 0x8541e8809a8027)))) (q (q (q (w 0x1af416f86f90636 0x23dc2608a1d0d72 0x164184812311c2 0x5e00d80c70f6e) (w 0x28422e8165067d 0x1a8c48f8033019a 0x18cc18d83330de6 0x46c49085c68033)) (q (w 0x29c00c847505be 0x64c00982c5002e 0xc242b3861311ee 0x1641d385bd1996) (w 0x1f74063801111da 0x23841ce873b0056 0x52009c01b0f6e 0xac46a881312ae))) (q (q (w 0xb0c16f8018802b 0x167463680a70152 0x1bd438a80df0882 0x18cc00a80130d76) (w 0x20f4063801111da 0x1640078c59118a 0x341848ccb074e 0xab43db87f90246)) (q (w 0x1f7446a800b0a82 0x16f400488f711c2 0xac15b8001000a 0x1615d80018036) (w 0x5f40c7817504f5 0x152415f820f01a6 0x2432004c00114f6 0xc00d80010086)))))) (q (q (q (w 0x1c4dd85928017 0x10f412a872d0e56 0x23fc00489070016 0x23c44728505098e) (w 0x2643fe812514f6 0xc00087e105c2 0x1446c88b70036 0x270400040058006)) (q (w 0x44e08004800f 0xaec4e088b6800b 0x2005c0030002 0x241a006c00300b6) (w 0x1c00182e10012 0x46417487ba800f 0x63440b805100c6 0x5940fb817501ae))) (q (q (w 0x31c052827b034e 0xfc3fe80d3044a 0xb8c20c80d90c82 0x266447888c905c2) (w 0x128400680050576 0x453d800b000e 0x44e0801b0006 0x400189488003)) (w 0x270455a80008007 0x6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h27 h28 h64 h76 h91 h96 h106 h108 h122 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3963,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1218,Z2196,(R u121 Z2940 121)⟩,⟨⟨Z308,Z4079,Z308,Z308⟩,Z1545,Z2412,(R Z3234 u64 64)⟩,⟨⟨Z694,Z4161,Z694,Z694⟩,Z1811,Z2648,Z3663⟩,⟨Z990,(R u101 Z1986 101),Z2796,Z3866⟩⟩,⟨⟨⟨Z61,Z3992,Z61,Z61⟩,(R (R Z1336 u92 92) u122 122),Z2242,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z440 65),Z4101,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 Z1646 96),Z2434,Z3325⟩,⟨Z786,Z1851,Z2665,Z3737⟩,⟨(R u85 Z1066 85),Z2027,Z2832,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4012,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u28 (R u27 Z1403 27) 28),(R Z2354 u42 42),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨Z519,Z4128,Z519,Z519⟩,Z1712,(R (R Z2486 u108 108) u128 128),Z3458⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1896 101),Z2687,Z3782⟩,⟨(R u85 Z1107 85),Z2053,(R Z2880 u64 64),(R Z3920 u76 76)⟩⟩,⟨⟨⟨Z177,Z4031,Z177,Z177⟩,Z1519,Z2385,Z3158⟩,⟨⟨Z619,Z4145,Z619,Z619⟩,Z1771,(R Z2591 u122 122),Z3579⟩,⟨Z924,(R u101 Z1937 101),(R u101 (R u85 Z2745 85) 101),Z3828⟩,⟨(R u85 Z1168 85),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z2917 57),(R Z3939 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3972,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u96 Z1223 96),(R Z2219 u108 108),(R u121 Z2944 121)⟩,⟨⟨Z334,Z4085,Z334,Z334⟩,(R u27 Z1571 27),Z2416,Z3255⟩,⟨⟨Z722,Z4165,Z722,Z722⟩,Z1818,Z2652,Z3670⟩,⟨Z1027,(R u101 Z1997 101),Z2803,Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3998,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1340 u92 92) u122 122),Z2299,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z470,Z4106,Z470,Z470⟩,(R (R u96 Z1656 96) u128 128),(R Z2456 u64 64),Z3330⟩,⟨Z795,Z1867,Z2675,Z3756⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2031,Z2840,Z3900⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4016,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u28 Z1410 28),(R u106 Z2361 106),(R u57 Z3106 57)⟩,⟨⟨(R u27 Z528 27),Z4132,(R u27 Z528 27),(R u27 Z528 27)⟩,(R Z1734 u42 42),(R u121 Z2516 121),Z3491⟩,⟨(R u85 (R u65 Z873 65) 85),Z1905,Z2691,Z3787⟩,⟨(R u85 Z1112 85),Z2062,(R Z2885 u64 64),(R Z3926 u76 76)⟩⟩,⟨⟨⟨Z186,Z4037,Z186,Z186⟩,(R u96 Z1529 96),Z2390,(R Z3182 u64 64)⟩,⟨⟨Z647,Z4149,Z647,Z647⟩,Z1785,Z2615,Z3632⟩,⟨Z930,Z1958,Z2765,Z3832⟩,⟨Z1180,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u57 Z2923 57),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3977,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u96 Z1228 96),Z2228,(R u57 Z2950 57)⟩,⟨⟨Z400,Z4090,Z400,Z400⟩,(R u96 Z1587 96),Z2421,(R Z3260 u128 128)⟩,⟨Z749,Z1823,Z2656,Z3689⟩,⟨(R Z1039 u92 92),Z2011,Z2812,Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4002,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u28 (R u27 Z1349 27) 28),Z2329,(R u121 Z3028 121)⟩,⟨⟨(R u106 Z503 106),Z4110,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2460 u64 64),Z3341⟩,⟨Z812,(R u37 Z1873 37),Z2679,Z3761⟩,⟨(R u21 Z1080 21),Z2044,Z2850,Z3909⟩⟩,⟨⟨⟨Z141,Z4022,Z141,Z141⟩,(R u85 Z1475 85),(R u106 Z2368 106),(R u57 Z3118 57)⟩,⟨⟨Z556,Z4136,Z556,Z556⟩,(R u106 Z1752 106),Z2563,Z3521⟩,⟨Z899,(R u37 Z1910 37),Z2696,Z3810⟩,⟨(R u21 Z1133 21),(R u57 Z2080 57),(R Z2907 u128 128),(R Z3931 u76 76)⟩⟩,⟨⟨⟨Z262,Z4042,Z262,Z262⟩,(R u96 Z1537 96),Z2395,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z665 u69 69),Z4153,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1797,Z2630,Z3645⟩,⟨(R u27 Z954 27),(R u37 Z1962 37),Z2770,Z3839⟩,⟨Z1198,Z2175,(R u57 Z2927 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3981,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 Z1271 121),Z2232,(R u57 Z3000 57)⟩,⟨⟨Z405,Z4097,Z405,Z405⟩,Z1599,Z2427,Z3317⟩,⟨Z778,Z1843,Z2661,Z3721⟩,⟨(R u85 Z1060 85),Z2019,Z2823,Z3883⟩⟩,⟨⟨⟨Z113,Z4008,Z113,Z113⟩,(R u28 (R u27 Z1396 27) 28),Z2343,Z3052⟩,⟨⟨Z512,Z4124,Z512,Z512⟩,(R u101 (R u65 Z1692 65) 101),Z2476,Z3432⟩,⟨(R u96 Z823 96),(R u101 Z1891 101),Z2683,Z3775⟩,⟨Z1102,Z2048,Z2856,Z3916⟩⟩,⟨⟨⟨Z159,Z4027,Z159,Z159⟩,Z1500,(R u106 Z2374 106),(R u121 Z3143 121)⟩,⟨⟨(R u28 Z568 28),Z4140,(R u28 Z568 28),(R u28 Z568 28)⟩,(R u106 Z1758 106),Z2580,Z3545⟩,⟨Z904,(R u101 Z1932 101),(R u37 (R u21 Z2716 21) 37),Z3823⟩,⟨(R u85 Z1156 85),(R u121 Z2102 121),(R Z2911 u128 128),(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4046,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1541 96),Z2402,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z680,Z4157,Z680,Z680⟩,Z1801,Z2644,Z3656⟩,⟨Z972,(R u37 Z1972 37),Z2791,Z3860⟩,⟨Z1214,Z2192,(R u121 Z2936 121),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3964,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u96 Z1219 96),Z2215,(R u121 Z2941 121)⟩,⟨⟨Z309,Z4080,Z309,Z309⟩,Z1553,Z2413,(R Z3235 u64 64)⟩,⟨⟨Z697,Z4162,Z697,Z697⟩,Z1813,Z2649,Z3665⟩,⟨(R u28 Z994 28),(R u101 Z1987 101),Z2797,Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3993,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1337 u92 92) u122 122),Z2243,(R u57 Z3011 57)⟩,⟨⟨Z455,Z4102,Z455,Z455⟩,(R u96 (R Z1653 u92 92) 96),Z2435,Z3327⟩,⟨Z788,Z1856,Z2666,Z3739⟩,⟨(R u85 Z1068 85),Z2028,Z2837,Z3896⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4013,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u28 (R u27 Z1404 27) 28),(R u106 Z2356 106),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨(R u27 Z520 27),Z4129,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1724,(R (R Z2487 u108 108) u128 128),Z3467⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1898 101),Z2688,Z3783⟩,⟨(R u85 Z1108 85),Z2054,(R Z2881 u64 64),(R Z3921 u76 76)⟩⟩,⟨⟨⟨Z179,Z4032,Z179,Z179⟩,Z1520,Z2387,(R Z3179 u64 64)⟩,⟨⟨Z621,Z4146,Z621,Z621⟩,Z1773,(R Z2592 u122 122),Z3598⟩,⟨Z925,(R u101 Z1938 101),(R u101 (R u85 Z2746 85) 101),Z3829⟩,⟨(R u85 Z1169 85),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u57 Z2918 57),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3973,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1224,(R Z2220 u108 108),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z343,Z4086,Z343,Z343⟩,(R u27 Z1572 27),Z2417,Z3257⟩,⟨⟨Z723,Z4166,Z723,Z723⟩,Z1819,Z2653,Z3672⟩,⟨Z1028,(R u101 Z1998 101),Z2804,Z3876⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3999,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u28 (R u27 Z1343 27) 28),(R u101 Z2304 101),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z491,Z4107,Z491,Z491⟩,(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2457,Z3331⟩,⟨(R u96 Z806 96),(R Z1868 u108 108),Z2676,Z3758⟩,⟨Z1076,Z2034,Z2841,Z3905⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4017,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u28 Z1414 28),(R u106 Z2362 106),(R u57 Z3111 57)⟩,⟨⟨(R u27 Z531 27),Z4133,(R u27 Z531 27),(R u27 Z531 27)⟩,(R Z1737 u42 42),Z2537,Z3496⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1906 37),Z2692,Z3789⟩,⟨Z1129,Z2063,Z2888,(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4038,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u96 Z1530 96),Z2391,Z3183⟩,⟨⟨Z648,Z4150,Z648,Z648⟩,Z1787,Z2616,Z3635⟩,⟨Z932,(R u37 Z1959 37),Z2766,Z3833⟩,⟨Z1182,Z2170,(R u57 Z2924 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3978,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1235,Z2229,(R u57 Z2951 57)⟩,⟨⟨Z402,Z4092,Z402,Z402⟩,(R u96 Z1588 96),Z2424,(R Z3261 u128 128)⟩,⟨Z756,Z1831,Z2657,Z3716⟩,⟨(R Z1040 u92 92),Z2016,Z2813,Z3880⟩⟩,⟨⟨⟨Z88,Z4003,Z88,Z88⟩,(R u27 Z1352 27),Z2332,(R u121 Z3036 121)⟩,⟨⟨(R u106 Z504 106),Z4111,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2461 u64 64),Z3347⟩,⟨(R u96 Z813 96),(R u37 (R Z1888 u5 5) 37),Z2680,Z3762⟩,⟨(R u21 Z1081 21),Z2045,Z2851,Z3913⟩⟩,⟨⟨⟨Z150,Z4024,Z150,Z150⟩,(R u85 Z1481 85),Z2369,(R u121 Z3132 121)⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4137,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,(R u106 Z1753 106),Z2565,Z3524⟩,⟨Z901,(R u37 Z1911 37),Z2697,Z3816⟩,⟨(R u21 Z1140 21),(R u121 (R u106 Z2093 106) 121),Z2908,(R Z3932 u76 76)⟩⟩,⟨⟨⟨Z264,Z4043,Z264,Z264⟩,(R u96 Z1538 96),Z2399,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R Z666 u69 69),Z4154,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1798,Z2641,Z3652⟩,⟨(R u27 Z956 27),(R u37 Z1969 37),Z2771,Z3854⟩,⟨Z1201,Z2181,(R u57 Z2928 57),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3982,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1288,Z2233,(R u57 Z3001 57)⟩,⟨⟨Z429,Z4098,Z429,Z429⟩,(R Z1605 u91 91),Z2428,Z3318⟩,⟨Z779,Z1844,Z2662,Z3722⟩,⟨(R u85 Z1061 85),Z2022,Z2824,Z3884⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4009,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u28 (R u27 Z1397 27) 28),Z2344,(R Z3073 u64 64)⟩,⟨⟨(R u27 Z515 27),Z4125,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2482 u108 108) u128 128),Z3433⟩,⟨(R Z825 u76 76),(R u101 Z1892 101),Z2684,Z3776⟩,⟨(R u85 Z1103 85),Z2049,Z2858,Z3917⟩⟩,⟨⟨⟨Z164,Z4028,Z164,Z164⟩,Z1507,Z2379,(R u121 Z3144 121)⟩,⟨⟨(R u28 Z573 28),Z4141,(R u28 Z573 28),(R u28 Z573 28)⟩,Z1761,Z2583,Z3546⟩,⟨Z920,(R u101 Z1933 101),(R u37 (R u21 Z2719 21) 37),Z3825⟩,⟨(R u85 Z1157 85),(R u121 Z2106 121),(R u57 Z2914 57),(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4047,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1542 96),Z2408,Z3211⟩,⟨⟨Z681,Z4158,Z681,Z681⟩,Z1808,Z2645,Z3658⟩,⟨Z981,(R u37 Z1974 37),Z2792,Z3861⟩,⟨Z1215,Z2193,(R u121 Z2937 121),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3969,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1221,(R Z2217 u108 108),(R u121 Z2942 121)⟩,⟨⟨Z331,Z4083,Z331,Z331⟩,(R u27 Z1566 27),Z2414,(R Z3236 u64 64)⟩,⟨⟨Z698,Z4163,Z698,Z698⟩,Z1814,Z2650,Z3666⟩,⟨(R u28 Z1007 28),(R u101 Z1995 101),Z2798,Z3873⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3994,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1338 u92 92) u122 122),(R u37 Z2278 37),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z459,Z4104,Z459,Z459⟩,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2437,Z3328⟩,⟨Z790,(R Z1865 u108 108),Z2667,Z3746⟩,⟨(R u85 Z1069 85),Z2029,Z2838,Z3897⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4014,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u28 Z1408 28),Z2358,(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨Z521,Z4130,Z521,Z521⟩,Z1728,Z2488,Z3488⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1901 101),Z2689,Z3784⟩,⟨(R u85 Z1109 85),Z2056,(R Z2883 u64 64),(R Z3922 u76 76)⟩⟩,⟨⟨⟨Z180,Z4033,Z180,Z180⟩,(R Z1521 u32 32),Z2388,(R Z3180 u64 64)⟩,⟨⟨Z622,Z4147,Z622,Z622⟩,Z1774,(R Z2593 u122 122),Z3613⟩,⟨Z927,(R u101 Z1939 101),Z2753,Z3830⟩,⟨(R u85 Z1170 85),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u57 Z2919 57),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3974,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 Z1225 96),(R Z2221 u108 108),(R u57 Z2947 57)⟩,⟨⟨(R Z350 u69 69),Z4088,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u96 Z1582 96),Z2418,(R Z3258 u128 128)⟩,⟨⟨Z724,Z4167,Z724,Z724⟩,Z1820,Z2654,Z3674⟩,⟨(R Z1036 u92 92),(R u101 Z2000 101),Z2806,Z3877⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4000,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u28 (R u27 Z1346 27) 28),(R u101 Z2310 101),(R u121 Z3026 121)⟩,⟨⟨(R u106 Z492 106),Z4108,(R u106 Z492 106),(R u106 Z492 106)⟩,(R (R u96 (R Z1658 u92 92) 96) u128 128),(R Z2458 u64 64),Z3338⟩,⟨Z807,(R Z1869 u108 108),Z2677,Z3759⟩,⟨(R u21 Z1077 21),Z2042,Z2842,Z3906⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4020,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1447,(R u106 Z2366 106),(R u57 Z3112 57)⟩,⟨⟨(R u27 Z532 27),Z4134,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u106 Z1749 106),Z2541,Z3517⟩,⟨Z883,(R u37 Z1907 37),Z2693,Z3791⟩,⟨(R u21 Z1130 21),Z2064,Z2901,(R Z3928 u76 76)⟩⟩,⟨⟨⟨Z258,Z4040,Z258,Z258⟩,Z1532,Z2392,(R Z3184 u64 64)⟩,⟨⟨Z651,Z4151,Z651,Z651⟩,Z1788,Z2618,Z3639⟩,⟨Z936,(R u37 Z1960 37),Z2767,Z3835⟩,⟨Z1189,Z2171,(R u57 Z2925 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3979,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2230,(R u57 Z2953 57)⟩,⟨⟨Z403,Z4095,Z403,Z403⟩,(R u96 Z1589 96),Z2425,(R Z3262 u128 128)⟩,⟨Z775,Z1839,Z2658,Z3718⟩,⟨(R Z1041 u92 92),Z2017,Z2814,Z3881⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4004,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u27 Z1358 27),Z2333,(R u121 Z3037 121)⟩,⟨⟨(R u106 Z505 106),Z4112,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u37 (R u1 Z1677 1) 37),Z2465,Z3352⟩,⟨(R u96 Z817 96),(R u101 Z1889 101),Z2681,Z3763⟩,⟨(R u21 Z1083 21),Z2046,Z2852,Z3914⟩⟩,⟨⟨⟨Z152,Z4025,Z152,Z152⟩,(R u85 Z1482 85),(R u106 Z2372 106),(R u121 Z3137 121)⟩,⟨⟨(R (R Z561 u76 76) u91 91),Z4138,(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,Z1754,Z2567,Z3525⟩,⟨Z902,(R u37 Z1913 37),Z2700,Z3820⟩,⟨(R u21 Z1142 21),(R u121 (R u106 Z2096 106) 121),(R Z2909 u128 128),(R Z3933 u76 76)⟩⟩,⟨⟨⟨Z288,Z4044,Z288,Z288⟩,(R u96 Z1539 96),Z2400,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R Z670 u69 69),Z4155,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1799,Z2642,Z3653⟩,⟨Z968,(R u37 Z1970 37),Z2776,Z3858⟩,⟨(R Z1203 u32 32),Z2183,(R u57 Z2929 57),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3984,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1293,Z2240,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z434 65),Z4099,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 Z1634 96),Z2430,Z3321⟩,⟨Z781,Z1847,Z2663,Z3724⟩,⟨(R u85 Z1062 85),Z2024,Z2829,Z3885⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4010,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u28 (R u27 Z1398 27) 28),Z2345,(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z516,Z4126,Z516,Z516⟩,(R u101 (R u65 Z1703 65) 101),(R Z2483 u108 108),Z3436⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1894 101),Z2685,Z3778⟩,⟨(R u85 Z1104 85),Z2051,Z2859,(R Z3918 u76 76)⟩⟩,⟨⟨⟨Z173,Z4029,Z173,Z173⟩,Z1510,Z2382,(R u121 Z3150 121)⟩,⟨⟨(R u28 Z579 28),Z4143,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1765,(R Z2588 u122 122),Z3551⟩,⟨Z922,(R u101 Z1934 101),(R u101 (R u85 Z2736 85) 101),Z3826⟩,⟨(R u85 Z1159 85),(R u121 Z2109 121),(R u57 Z2915 57),(R Z3937 u76 76)⟩⟩,⟨⟨⟨Z300,Z4048,Z300,Z300⟩,Z1543,Z2409,(R Z3232 u64 64)⟩,⟨⟨Z687,Z4159,Z687,Z687⟩,Z1809,Z2646,Z3660⟩,⟨(R Z988 u91 91),Z1983,Z2793,Z3862⟩,⟨(R u96 Z1216 96),Z2194,(R u121 Z2938 121),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3971,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u96 Z1222 96),(R Z2218 u108 108),(R u121 Z2943 121)⟩,⟨⟨Z333,Z4084,Z333,Z333⟩,(R u27 Z1570 27),Z2415,Z3237⟩,⟨⟨Z720,Z4164,Z720,Z720⟩,Z1817,Z2651,Z3668⟩,⟨Z1016,(R u101 Z1996 101),Z2802,Z3874⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3997,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1339 u122 122),(R u37 Z2281 37),(R u57 Z3013 57)⟩,⟨⟨Z460,Z4105,Z460,Z460⟩,(R (R u96 (R Z1655 u92 92) 96) u128 128),Z2446,Z3329⟩,⟨Z792,(R Z1866 u108 108),Z2674,Z3752⟩,⟨(R u85 Z1073 85),Z2030,Z2839,Z3899⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4015,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u28 Z1409 28),Z2359,Z3105⟩,⟨⟨(R u27 Z522 27),Z4131,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1731,(R u57 Z2490 57),Z3489⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R Z1904 u69 69) 101),Z2690,Z3786⟩,⟨(R u85 Z1111 85),Z2060,(R Z2884 u64 64),(R Z3923 u76 76)⟩⟩,⟨⟨⟨Z183,Z4036,Z183,Z183⟩,(R u96 Z1527 96),Z2389,(R Z3181 u64 64)⟩,⟨⟨Z645,Z4148,Z645,Z645⟩,Z1782,Z2594,Z3620⟩,⟨Z929,(R u101 Z1941 101),Z2764,Z3831⟩,⟨(R u85 Z1171 85),(R (R u106 Z2168 106) u122 122),(R u57 Z2921 57),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3976,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1226 96),Z2222,(R u57 Z2948 57)⟩,⟨⟨(R Z352 u69 69),Z4089,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u96 Z1583 96),Z2420,(R Z3259 u128 128)⟩,⟨Z747,Z1822,Z2655,Z3680⟩,⟨(R Z1037 u92 92),Z2009,Z2811,Z3878⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4001,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u28 (R u27 Z1347 27) 28),Z2325,(R u121 Z3027 121)⟩,⟨⟨(R u106 Z495 106),Z4109,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1659,(R Z2459 u64 64),Z3339⟩,⟨(R u96 Z811 96),(R Z1870 u108 108),Z2678,Z3760⟩,⟨(R u21 Z1078 21),Z2043,Z2849,Z3908⟩⟩,⟨⟨⟨Z139,Z4021,Z139,Z139⟩,(R u21 Z1449 21),(R u106 Z2367 106),(R u57 Z3117 57)⟩,⟨⟨Z551,Z4135,Z551,Z551⟩,Z1750,Z2562,Z3519⟩,⟨Z896,(R u37 Z1908 37),Z2694,Z3792⟩,⟨(R u21 Z1131 21),(R u57 Z2076 57),(R Z2906 u128 128),(R Z3930 u76 76)⟩⟩,⟨⟨⟨Z261,Z4041,Z261,Z261⟩,Z1533,Z2394,Z3193⟩,⟨⟨Z657,Z4152,Z657,Z657⟩,Z1796,Z2619,Z3644⟩,⟨(R u27 Z945 27),(R u37 Z1961 37),Z2768,Z3837⟩,⟨Z1192,Z2172,(R u57 Z2926 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3980,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1268 121),Z2231,Z2999⟩,⟨⟨Z404,Z4096,Z404,Z404⟩,Z1595,Z2426,Z3263⟩,⟨Z777,Z1842,Z2659,Z3719⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2018,Z2815,Z3882⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4007,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u27 Z1367 27),Z2339,(R u121 Z3039 121)⟩,⟨⟨(R Z506 u76 76),Z4113,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u37 (R u1 Z1678 1) 37),Z2470,Z3401⟩,⟨(R u96 Z819 96),(R u101 Z1890 101),Z2682,Z3764⟩,⟨(R u21 Z1085 21),Z2047,Z2855,Z3915⟩⟩,⟨⟨⟨Z156,Z4026,Z156,Z156⟩,Z1496,(R u106 Z2373 106),(R u121 Z3138 121)⟩,⟨⟨(R (R Z563 u76 76) u91 91),Z4139,(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,(R u106 Z1755 106),Z2579,Z3534⟩,⟨Z903,Z1931,(R u37 (R u21 Z2710 21) 37),Z3821⟩,⟨(R u21 Z1144 21),(R u121 (R u106 Z2100 106) 121),(R Z2910 u128 128),(R Z3934 u76 76)⟩⟩,⟨⟨⟨Z289,Z4045,Z289,Z289⟩,(R u96 Z1540 96),Z2401,(R Z3209 u122 122)⟩,⟨⟨Z674,Z4156,Z674,Z674⟩,Z1800,Z2643,Z3654⟩,⟨Z969,(R u37 Z1971 37),Z2790,Z3859⟩,⟨(R u96 Z1213 96),Z2191,(R u121 Z2935 121),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3991,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1331,Z2241,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u65 Z437 65),Z4100,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1635 96),Z2432,Z3322⟩,⟨Z784,Z1848,Z2664,Z3735⟩,⟨(R u85 Z1065 85),Z2025,Z2830,Z3886⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4011,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u28 (R u27 Z1402 27) 28),Z2349,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨(R u27 Z518 27),Z4127,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2484 u108 108) u128 128),Z3439⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1895 101),Z2686,Z3780⟩,⟨(R u85 Z1106 85),Z2052,Z2862,(R Z3919 u76 76)⟩⟩,⟨⟨⟨Z174,Z4030,Z174,Z174⟩,Z1518,Z2383,Z3155⟩,⟨⟨Z587,Z4144,Z587,Z587⟩,Z1770,(R Z2589 u122 122),Z3577⟩,⟨Z923,(R u101 Z1936 101),(R u101 (R u85 Z2742 85) 101),Z3827⟩,⟨(R u85 Z1166 85),(R u106 Z2161 106),(R u57 Z2916 57),(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z305,Z4049,Z305,Z305⟩,Z1544,Z2411,(R Z3233 u64 64)⟩,⟨⟨Z692,Z4160,Z692,Z692⟩,Z1810,Z2647,Z3661⟩,⟨Z989,(R u101 Z1985 101),Z2794,Z3863⟩,⟨(R u96 Z1217 96),Z2195,(R u121 Z2939 121),Z3962⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
