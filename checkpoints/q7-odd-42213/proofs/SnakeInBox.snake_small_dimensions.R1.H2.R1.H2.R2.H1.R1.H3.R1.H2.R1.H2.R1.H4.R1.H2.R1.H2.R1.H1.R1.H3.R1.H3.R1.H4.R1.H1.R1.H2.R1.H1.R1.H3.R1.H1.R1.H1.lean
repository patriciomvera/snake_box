import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2742942 : Store4 := (node (node (node (node (node (lf 57349) (lf 3557187605) (lf 1843297) (lf 3391773)) (node (lf 7674638256168252850316) (lf 13758963909) (lf 62129453998121) (lf 3506535)) (node (lf 8117288054694580748428) (lf 14966989007) (lf 1144045712428351662) (lf 123157382692916)) (node (lf 1044931881915957384) (lf 66526963769417) (lf 16980599003) (lf 1044931881915957384))) (node (node (lf 13221666949) (lf 8120606761) (lf 6913040483) (lf 3473717)) (node (lf 10268876947) (lf 12027664488512367419398) (lf 128108474212521) (lf 3506553)) (node (lf 53328528777241) (lf 62127843385361) (lf 9445818464107209818288) (lf 138551887888456)) (node (lf 12685025453) (lf 68725718605853) (lf 1153060609606779068) (lf 12685025453))) (node (node (lf 40133852274697) (lf 33538661785629) (lf 1062975421309026468) (lf 3424585)) (node (lf 47830433718279) (lf 99135754527527676485877768) (lf 68726792429613) (lf 3539327)) (node (lf 99517413531813) (lf 1761491) (lf 2056403) (lf 99517413531813)) (node (lf 11879702695) (lf 53332690034775) (lf 1148555359906676926) (lf 11879702695))) (node (node (lf 7379454313395251101828) (lf 1432179320012783646) (lf 57731273498697) (lf 3318163)) (node (lf 50029725442067) (lf 7315497029) (lf 69826572574799) (lf 139648178307096)) (node (lf 11342766215) (lf 103367511432038939215151174) (lf 8523800663) (lf 11342766215)) (node (lf 132503030849681) (lf 123710025162959) (lf 3187075) (lf 132503030849681)))) (node (node (node (lf 1106053) (lf 103915996881045) (lf 12986944728738600517664) (lf 3227943)) (node (lf 1543675923) (lf 125907571875973) (lf 128108608659625) (lf 3375473)) (node (lf 122608365609119) (lf 16040714439) (lf 13577312605488510992464) (lf 1835104)) (node (lf 163831125229612) (lf 6376104027) (lf 2072701) (lf 163831125229612))) (node (node (lf 2617434119) (lf 4228358203) (lf 59930162274341) (lf 3277119)) (node (lf 86321931657349) (lf 127008023060679) (lf 136904835670185) (lf 3375485)) (node (lf 88521357631633) (lf 132506252353743) (lf 958563) (lf 125359358771296)) (node (lf 15906218149) (lf 68725718491165) (lf 14093884496544902529118) (lf 15906218149))) (node (node (lf 92918464454791) (lf 11658617006051033448476) (lf 108203214782563847118798886) (lf 3244363)) (node (lf 1253401) (lf 936859236700815496) (lf 139104396091597) (lf 86871619387416)) (node (lf 125906229469349) (lf 14430134419) (lf 1728691) (lf 125906229469349)) (node (lf 16040452263) (lf 69825498701911) (lf 141304358969585) (lf 16040452263))) (node (node (lf 95117487743109) (lf 17114325179) (lf 62129454243881) (lf 3473761)) (node (lf 120407194837147) (lf 14832771277) (lf 13503521126143398363182) (lf 1294366)) (node (lf 15503515783) (lf 103367511432038939215052822) (lf 17181909224) (lf 15503515783)) (node (lf 1080961229026328720) (lf 140202833862815) (lf 3326211) (lf 1080961229026328720)))) (node (node (node (lf 1089541) (lf 846776247694688404) (lf 141302345490653) (lf 3408169)) (node (lf 12013707411) (lf 1026932878649892996) (lf 136904835915977) (lf 3482023)) (node (lf 999903581619609742) (lf 53331750412361) (lf 132507192107241) (lf 2031736)) (node (lf 12483674284) (lf 14967087323) (lf 14020088513050675216444) (lf 12483674284))) (node (node (lf 11208302727) (lf 12685107379) (lf 107598678076773038304034852) (lf 3547567)) (node (lf 10268876933) (lf 963883583378350214) (lf 1941613) (lf 3473789)) (node (lf 88521223381137) (lf 132506252353737) (lf 974931) (lf 131956697071716)) (node (lf 3288719399) (lf 14832853149) (lf 14093884494345342271550) (lf 3288719399))) (node (node (lf 84122371432581) (lf 139100905971885) (lf 128108608413863) (lf 3359063)) (node (lf 87971199090824) (lf 181425459019852) (lf 139104127393965) (lf 109961363914776)) (node (lf 1026915284316102788) (lf 14765670548) (lf 8121131061) (lf 1026915284316102788)) (node (lf 1450033) (lf 69825498701855) (lf 141304224751841) (lf 1450033))) (node (node (lf 113809185431687) (lf 17114325151) (lf 66528037642341) (lf 3375461)) (node (lf 1286173) (lf 15906480325) (lf 132507192058031) (lf 131951999451166)) (node (lf 2751782949) (lf 14430126278) (lf 17181909224) (lf 2751782949)) (node (lf 3959840787) (lf 140202699579599) (lf 3383707) (lf 3959840787)))) (node (node (node (lf 10000343173) (lf 1458342) (lf 1153045214564942032) (lf 3309867)) (node (lf 29139004465171) (lf 56630687899719) (lf 132506789388489) (lf 3408249)) (node (lf 18144022470673) (lf 62127843418185) (lf 141303419347121) (lf 125357748158536)) (node (lf 7315267629) (lf 9224371956933029675162) (lf 141304224522429) (lf 7315267629))) (node (node (lf 891803995215036551) (lf 1548349) (lf 128108474179749) (lf 3211591)) (node (lf 12147925125) (lf 1646665) (lf 68727060930637) (lf 3408255)) (node (lf 1351717) (lf 8855446076609906966672) (lf 811091) (lf 138554572243056)) (node (lf 4228243495) (lf 14832738461) (lf 1153061709118554334) (lf 4228243495))) (node (node (lf 92919001391241) (lf 1135011022429847708) (lf 1071983720075411622) (lf 3490135)) (node (lf 87971199090824) (lf 14631420108) (lf 1957999) (lf 126454038577176)) (node (lf 56627600613383) (lf 1761367) (lf 8523817079) (lf 56627600613383)) (node (lf 62125695672337) (lf 69825364418591) (lf 1157564759124345056) (lf 62125695672337))) (node (node (lf 82209907429036952849072136) (lf 55530505183301) (lf 66527500738601) (lf 3359079)) (node (lf 85837127663781805736230924) (lf 5302181903) (lf 140203773452495) (lf 1376296)) (node (lf 792726454291169416) (lf 53332287348761) (lf 8389615675) (lf 792726454291169416)) (node (lf 1532083) (lf 9371954918371161194702) (lf 3375385) (lf 1532083))))) (node (node (node (node (lf 155653) (lf 4094074901) (lf 53332690051153) (lf 3522845)) (node (lf 7674638256168252850312) (lf 125907840344261) (lf 132506789404901) (lf 3342701)) (node (lf 8117414157133615890572) (lf 16040730831) (lf 1974385) (lf 136351522422836)) (node (lf 1044931881915941000) (lf 53332287234073) (lf 16980598971) (lf 1044931881915941000))) (node (node (lf 13221798021) (lf 8120606745) (lf 15504023779) (lf 3522869)) (node (lf 99516339626131) (lf 118211393167559) (lf 136905372803273) (lf 3539321)) (node (lf 53328528777233) (lf 62128917192721) (lf 9445818464106941382832) (lf 139651399532616)) (node (lf 15906250925) (lf 68725987057741) (lf 1139548160517701820) (lf 15906250925))) (node (node (lf 40134926016521) (lf 68723570810925) (lf 1062977070777794724) (lf 3457353)) (node (lf 47830836371475) (lf 99135754527527676485861384) (lf 13429788191944442740780) (lf 83572547584016)) (node (lf 95119098552453) (lf 1794259) (lf 2056371) (lf 95119098552453)) (node (lf 12819243183) (lf 69825498701915) (lf 141304359002361) (lf 12819243183))) (node (node (lf 24740957921293) (lf 1432213954964701214) (lf 57731273498665) (lf 3375457)) (node (lf 10404368998033204142098) (lf 5167947789) (lf 69826572574767) (lf 98966515908636)) (node (lf 15503532199) (lf 103366625961301253300994070) (lf 7986798679) (lf 15503532199)) (node (lf 97318390276241) (lf 140202833862871) (lf 3195139) (lf 97318390276241)))) (node (node (node (lf 1204357) (lf 103366241173668) (lf 12986944728738600452128) (lf 3260711)) (node (lf 3422740499) (lf 15369609413) (lf 136905372803303) (lf 3408241)) (node (lf 855771900802187406) (lf 16040845519) (lf 13577312605488510992432) (lf 1867876)) (node (lf 1433773) (lf 6241869907) (lf 68726792364093) (lf 1433773))) (node (node (lf 4764917767) (lf 8254906427) (lf 107598678076773038304280644) (lf 3309887)) (node (lf 99516339658901) (lf 118210990497927) (lf 9150666052579048063176) (lf 3391869)) (node (lf 88521357598865) (lf 123709085556937) (lf 958547) (lf 136354475212896)) (node (lf 12684992653) (lf 12839492372788972978204) (lf 14093884496544902529086) (lf 12684992653))) (node (node (lf 92919001325703) (lf 103916399665309) (lf 108203214755541699262988326) (lf 3293515)) (node (lf 84628054144109948558278664) (lf 1044945627757707400) (lf 139104396091565) (lf 92369177608216)) (node (lf 125905424130181) (lf 14832787605) (lf 137454121795762) (lf 125905424130181)) (node (lf 16040583343) (lf 53332690001951) (lf 141304358969569) (lf 16040583343))) (node (node (lf 95118293082253) (lf 140200551866527) (lf 66527500755017) (lf 3490145)) (node (lf 120407194820755) (lf 15906513101) (lf 13503584176538181550126) (lf 109961766567966)) (node (lf 1035923583082487942) (lf 103367511432038389123694614) (lf 17181909224) (lf 1035923583082487942)) (node (lf 1466419) (lf 140202699612375) (lf 3350935) (lf 1466419)))) (node (node (node (lf 4630585349) (lf 103366241058964) (lf 141302345490641) (lf 3522857)) (node (lf 14161191059) (lf 1630279) (lf 136904835915945) (lf 3359091)) (node (lf 999903581552459918) (lf 62127843434569) (lf 132507192107217) (lf 2064508)) (node (lf 1417261) (lf 14832853147) (lf 14020088513050138345532) (lf 1417261))) (node (node (lf 13355786375) (lf 12685107355) (lf 128108474425509) (lf 3178821)) (node (lf 12147957909) (lf 1035941177416278150) (lf 68727060930661) (lf 3539325)) (node (lf 123705863938201) (lf 123709085524113) (lf 1007715) (lf 136354743648356)) (node (lf 4228259887) (lf 15101305037) (lf 141304358985919) (lf 4228259887))) (node (node (lf 92918464454789) (lf 139100905971869) (lf 1071984270166999206) (lf 3408215)) (node (lf 10738671764) (lf 1695949) (lf 1080994217999302828) (lf 117657945423896)) (node (lf 1026919682631049348) (lf 14094467220) (lf 8389566565) (lf 1026919682631049348)) (node (lf 62125695688745) (lf 69825364451415) (lf 141304224686305) (lf 62125695688745))) (node (node (lf 96217938927759) (lf 140200551768223) (lf 62129454227529) (lf 3391845)) (node (lf 33537319477275) (lf 15906611405) (lf 140203907735759) (lf 136350046027806)) (node (lf 3288670247) (lf 14899929286) (lf 2056315) (lf 3288670247)) (node (lf 1482931) (lf 122609976598687) (lf 3522833) (lf 1482931)))) (node (node (node (lf 11074084997) (lf 1556646) (lf 1013431976714698912) (lf 3326251)) (node (lf 15944596496389) (lf 47833655336967) (lf 132506789388457) (lf 3424633)) (node (lf 53328528793629) (lf 62128917192781) (lf 9445818464107210014928) (lf 126457259802696)) (node (lf 4094009381) (lf 1810525) (lf 139104127525053) (lf 4094009381))) (node (node (lf 1122313) (lf 33539064504349) (lf 1062977070778040516) (lf 3227975)) (node (lf 6641530511650192507012) (lf 44535120453701) (lf 68727060930605) (lf 3441023)) (node (lf 55528894308389) (lf 1728595) (lf 811059) (lf 139654083887216)) (node (lf 3154436111) (lf 16980353181) (lf 1153061709118554302) (lf 3154436111))) (node (node (lf 110511187435657) (lf 1564735) (lf 1908841) (lf 3359067)) (node (lf 17044376608787) (lf 6241787981) (lf 69826572574823) (lf 131951596797976)) (node (lf 1324083581899038726) (lf 48934106587207) (lf 8121147495) (lf 1324083581899038726)) (node (lf 62125695639569) (lf 123710025195735) (lf 1157564758855909600) (lf 62125695639569))) (node (node (lf 114910844690577) (lf 55530236715013) (lf 57731139051561) (lf 3408231)) (node (lf 121506572230797) (lf 7449731087) (lf 131407143362735) (lf 125355600674856)) (node (lf 1044931881915957412) (lf 66526426882121) (lf 8523833435) (lf 1044931881915957412)) (node (lf 1466515) (lf 8265145767599913156766) (lf 3473689) (lf 1466515))))) (node (node (node (node (lf 155655) (lf 3557072917) (lf 53332555800657) (lf 3408159)) (node (lf 7674638256168252833928) (lf 15369576645) (lf 136904835916005) (lf 3285391)) (node (lf 1302559) (lf 14027448463) (lf 62129856946257) (lf 1638472)) (node (lf 385069) (lf 66526963769369) (lf 17114816731) (lf 385069))) (node (node (lf 7231862348606289805445) (lf 8120508441) (lf 15436906723) (lf 3440955)) (node (lf 10537312403) (lf 127007486189767) (lf 136905372803241) (lf 3187075)) (node (lf 53328528744465) (lf 123709085573321) (lf 9445818463007429755056) (lf 126458199326806)) (node (lf 12684992677) (lf 53332555702301) (lf 1153060608667254972) (lf 12684992677))) (node (node (lf 40134926082057) (lf 68723570810909) (lf 1892455) (lf 3490121)) (node (lf 47830836371463) (lf 128106595147913) (lf 139104396091621) (lf 1179664)) (node (lf 125905692598437) (lf 1728659) (lf 1859795) (lf 125905692598437)) (node (lf 16040468655) (lf 53332690034719) (lf 141304359002353) (lf 16040468655))) (node (node (lf 42333143965709) (lf 1432213954964602910) (lf 66528037642343) (lf 3408225)) (node (lf 87421711769747) (lf 7315628109) (lf 69826438291535) (lf 1277980)) (node (lf 127004935774343) (lf 103367511432038939215151126) (lf 2039929) (lf 127004935774343)) (node (lf 132503030833321) (lf 123710025162911) (lf 3227907) (lf 132503030833321)))) (node (node (node (lf 1204359) (lf 103366241173652) (lf 12986944728738332016672) (lf 3326247)) (node (lf 82814444134824463330082835) (lf 13758931077) (lf 132506789404873) (lf 3441009)) (node (lf 999903581619609754) (lf 16040714383) (lf 13577312605488242360368) (lf 1884262)) (node (lf 1532077) (lf 8255152219) (lf 14020088513050675347548) (lf 1532077))) (node (node (lf 4765048839) (lf 94905178124558541550665754) (lf 107598678076773038304280612) (lf 3326271)) (node (lf 10537345173) (lf 127007083520135) (lf 8855486620552901755048) (lf 3416479)) (node (lf 123705863954585) (lf 132505178579145) (lf 1007735) (lf 138553498501216)) (node (lf 15906349229) (lf 15101305051) (lf 14093884496544902398014) (lf 15906349229))) (node (node (lf 110511187370119) (lf 139100906021045) (lf 108203214782563847118569510) (lf 3342667)) (node (lf 88520954912905) (lf 1044949476249747592) (lf 139104127590605) (lf 98966247473176)) (node (lf 125905692565637) (lf 14161584277) (lf 8389599349) (lf 125905692565637)) (node (lf 16040452239) (lf 69825498701903) (lf 141304358904033) (lf 16040452239))) (node (node (lf 112710479126669) (lf 12819226783) (lf 66527500754985) (lf 3514795)) (node (lf 837756402579759250) (lf 14027432077) (lf 140203907735783) (lf 117658348077086)) (node (lf 1384489) (lf 122060220809414) (lf 2097401) (lf 1384489)) (node (lf 3959857203) (lf 122610245099679) (lf 3416479) (lf 3959857203)))) (node (node (node (lf 4630618117) (lf 12752142502) (lf 141302345490593) (lf 3162411)) (node (lf 945853788618653843) (lf 47834058006599) (lf 128108608430249) (lf 3252619)) (node (lf 1318945) (lf 62128917192783) (lf 141303419347177) (lf 2080894)) (node (lf 3288703013) (lf 16846151899) (lf 14020088509751603462204) (lf 3288703013))) (node (node (lf 11208351879) (lf 16845889723) (lf 130307766132933) (lf 3227973)) (node (lf 10537312389) (lf 1035945575462789254) (lf 62129722662989) (lf 3359103)) (node (lf 123705863905425) (lf 132505178546321) (lf 1007699) (lf 131956831289446)) (node (lf 3288719375) (lf 16980386013) (lf 141304358756543) (lf 3288719375))) (node (node (lf 92919001325701) (lf 851282596235411612) (lf 1044962122311188646) (lf 3424599)) (node (lf 10268868744) (lf 1794253) (lf 1135039063399170220) (lf 123155503644696)) (node (lf 1368103) (lf 120960373522580) (lf 8389566517) (lf 1368103)) (node (lf 62125695688721) (lf 69825364418639) (lf 141303956250849) (lf 62125695688721))) (node (node (lf 113810124972175) (lf 1144019321196232862) (lf 62129454227497) (lf 3424613)) (node (lf 85837127537679366701088780) (lf 6376005711) (lf 140203907735727) (lf 138549069316126)) (node (lf 7046832169) (lf 53332287348809) (lf 8523849851) (lf 7046832169)) (node (lf 12550840499) (lf 140202699579551) (lf 3490067) (lf 12550840499)))) (node (node (node (lf 13221568645) (lf 12752142502) (lf 1153045214564941984) (lf 3375413)) (node (lf 86321931657363) (lf 56630687948871) (lf 136904835899593) (lf 3449251)) (node (lf 53328528793625) (lf 62128917192777) (lf 9445818464107210014896) (lf 131954818023496)) (node (lf 7315365933) (lf 68725987057755) (lf 1153060609606910172) (lf 7315365933))) (node (node (lf 40134925950983) (lf 68723570860085) (lf 1062977070778040484) (lf 3375433)) (node (lf 47830433718291) (lf 99135754527527676485877828) (lf 62129722466349) (lf 3473791)) (node (lf 55528894341157) (lf 6107619411) (lf 111830139851395718072385586) (lf 138555109113976)) (node (lf 7449468967) (lf 9298167940976811278492) (lf 1153061709118423230) (lf 7449468967))) (node (node (lf 110512261177481) (lf 69823216705567) (lf 62129454243941) (lf 3440987)) (node (lf 32437673631771) (lf 7315529805) (lf 62129856897103) (lf 136349643374616)) (node (lf 11745435815) (lf 52232775721031) (lf 8121147479) (lf 11745435815)) (node (lf 97318524493969) (lf 140202833862875) (lf 1157563659344281824) (lf 97318524493969))) (node (node (lf 6493974569610265067656) (lf 55530505150469) (lf 66528037642313) (lf 3424615)) (node (lf 103914654638229) (lf 100949364644900102929432590) (lf 1080995317645164718) (lf 131952670539816)) (node (lf 8560081976655523119240) (lf 48934106505241) (lf 8523833403) (lf 8560081976655523119240)) (node (lf 1482805) (lf 9371954918371161129118) (lf 3522841) (lf 1482805))))) (node (node (node (node (lf 141838207991812) (lf 93091568025196665124454420) (lf 12986944728738600517712) (lf 3211559)) (node (lf 1204243) (lf 13490495621) (lf 128108608659657) (lf 3342703)) (node (lf 86441664369572614550765582) (lf 14966972615) (lf 62129722499121) (lf 1753174)) (node (lf 483375) (lf 66526426767385) (lf 17114816699) (lf 483375))) (node (node (lf 1543577607) (lf 1531963) (lf 1876069) (lf 3178813)) (node (lf 12147925139) (lf 113812943986823) (lf 132506789159081) (lf 3219847)) (node (lf 88521357631641) (lf 132505178595529) (lf 1007733) (lf 139652339056726)) (node (lf 11611185293) (lf 68725987057693) (lf 2089087) (lf 11611185293))) (node (node (lf 84122371432583) (lf 68723570745373) (lf 108203214782563847118798918) (lf 3195211)) (node (lf 10256524826167014998022) (lf 1044949476249747652) (lf 132507057823949) (lf 85772107743256)) (node (lf 99517145063557) (lf 14698602707) (lf 1859763) (lf 99517145063557)) (node (lf 12819226791) (lf 53332690001999) (lf 141304359002337) (lf 12819226791))) (node (node (lf 86321394720901) (lf 12819325087) (lf 62129454243913) (lf 3440993)) (node (lf 102815008792731) (lf 14027432133) (lf 69826438291503) (lf 136349911810076)) (node (lf 15503581351) (lf 103367511405016791359471638) (lf 13872496543863466164312) (lf 15503581351)) (node (lf 132503030800529) (lf 140202833862863) (lf 3252619) (lf 132503030800529)))) (node (node (node (lf 9798992004) (lf 99517749035156) (lf 12986944727638820388896) (lf 3375401)) (node (lf 10403094675) (lf 15369543813) (lf 132506789404841) (lf 3457393)) (node (lf 8191210140627843104910) (lf 1712209) (lf 13577312604388730732592) (lf 1966192)) (node (lf 1532079) (lf 104576584825608357357961242) (lf 14020088513050675347516) (lf 1532079))) (node (node (lf 9597689991) (lf 12819341499) (lf 107598678058756990325784612) (lf 3350935)) (node (lf 99516071190661) (lf 127008023044231) (lf 9150634525732254580904) (lf 3441021)) (node (lf 123705863954577) (lf 132506252353741) (lf 974947) (lf 126459138850916)) (node (lf 15906218125) (lf 16980353243) (lf 14093884496544365527102) (lf 15906218125))) (node (node (lf 110512261111943) (lf 103915996946589) (lf 131407277777063) (lf 3359055)) (node (lf 87971199090824) (lf 1044949476249731208) (lf 139104127590573) (lf 1245208)) (node (lf 125906229436549) (lf 14765670596) (lf 8121131109) (lf 125906229436549)) (node (lf 8781505959783715618958) (lf 53332689936415) (lf 141304224751857) (lf 8781505959783715618958))) (node (node (lf 87420906365063) (lf 17114325167) (lf 57731273269289) (lf 3539297)) (node (lf 981886983818403986) (lf 14832738501) (lf 132507192058063) (lf 126454441230366)) (node (lf 26940786663461) (lf 14899929298) (lf 2040040) (lf 26940786663461)) (node (lf 3557187603) (lf 140202699612319) (lf 3547567) (lf 3557187603)))) (node (node (node (lf 4630683653) (lf 1556658) (lf 141302345474209) (lf 3244331)) (node (lf 1220629) (lf 56630151028807) (lf 136905372803301) (lf 3375481)) (node (lf 18144022470681) (lf 53331750395977) (lf 141303419347153) (lf 123158724870216)) (node (lf 4094042157) (lf 14967070875) (lf 141304224653501) (lf 4094042157))) (node (node (lf 13356032135) (lf 9224227824150620029082) (lf 130307766132901) (lf 3342661)) (node (lf 12147990677) (lf 1035945575865442438) (lf 62129722662957) (lf 3383707)) (node (lf 1008894837821505680) (lf 8855446076609906966728) (lf 1007667) (lf 139653412798566)) (node (lf 7449485359) (lf 16980353229) (lf 140204578693311) (lf 7449485359))) (node (node (lf 110511187370117) (lf 1135011022429913260) (lf 1071984270166769830) (lf 3473751)) (node (lf 10738671752) (lf 1794255) (lf 1135037413527748780) (lf 125354526933016)) (node (lf 56628003282983) (lf 14765555860) (lf 7852564533) (lf 56628003282983)) (node (lf 62125695672361) (lf 52232641437727) (lf 1157564759124410592) (lf 62125695672361))) (node (node (lf 113811198828687) (lf 1613893) (lf 66527500738633) (lf 3457381)) (node (lf 85837127663781805736280084) (lf 7449747535) (lf 132507191861423) (lf 139648580960286)) (node (lf 89464347790445215167578120) (lf 66526963769431) (lf 8389615707) (lf 89464347790445215167578120)) (node (lf 12148170899) (lf 140202699514015) (lf 3211543) (lf 12148170899)))) (node (node (node (lf 11074183301) (lf 3557105689) (lf 1153045214430625952) (lf 3424565)) (node (lf 99516071190675) (lf 56630687883271) (lf 136904835899561) (lf 3473785)) (node (lf 53328528793617) (lf 53331750363153) (lf 8892402629997261095088) (lf 136352864600136)) (node (lf 11879686309) (lf 53332555816989) (lf 1153060609606910140) (lf 11879686309))) (node (node (lf 40134925950981) (lf 68723570860061) (lf 1044961022799544484) (lf 3408201)) (node (lf 47830836387863) (lf 99135754527523827993837576) (lf 68726792429645) (lf 3506559)) (node (lf 55528894275589) (lf 5839151123) (lf 2056419) (lf 139654620758136)) (node (lf 7449600047) (lf 1826911) (lf 1153061708313116862) (lf 7449600047))) (node (node (lf 110512261243017) (lf 69823216607263) (lf 66527500755045) (lf 3195229)) (node (lf 50029859676187) (lf 6241755205) (lf 62129856897071) (lf 138548666662936)) (node (lf 127005338443943) (lf 48934106488855) (lf 8523800679) (lf 127005338443943)) (node (lf 132503030849705) (lf 123710025195679) (lf 3162371) (lf 132503030849705))) (node (node (lf 7674638247921714299016) (lf 1459208065542299652) (lf 66528037642281) (lf 3457383)) (node (lf 121508719763613) (lf 14027448519) (lf 1144046262788145326) (lf 1474612)) (node (lf 1044928033423917192) (lf 66526426882073) (lf 17114833147) (lf 1044928033423917192)) (node (lf 3557187621) (lf 9371950412022486253726) (lf 3326235) (lf 3557187621))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d0614c837506c1 0x1c1c3a1c3770e11 0x11c028800e8e8b 0x1d260f982168e8f) (w 0x16b23a5c5750b59 0x3a3a6c5310a6a 0x19ca3a7c04d00ae 0x10c434586738d5a)) (q (w 0x4ec23a81db0a1e 0xda429883628ea3 0xda61e5837906c7 0x19423a9c3f106d9) (w 0x1ab435547558d6e 0x16343acc6650eaf 0x151c229475b8812 0x1d7e26d85aa8ebb))) (q (q (w 0xa423b0c5410b71 0xd3c1a884c50042 0x1d8e1a185810b3a 0xd422fcc7550bf1) (w 0x16723b2c59d0a82 0x2bc00747678afe 0x1adc35a4769813e 0xdca3b6c6a90ed7)) (q (w 0xd4a3b7c3e10546 0x1a2a3b8c0b9050e 0x1dce284858d0eae 0x182a1b4c0bf06d1) (w 0x170c3b3460b8d0a 0x1dd62e887088d0b 0x4b406b47778e26 0x1dee21084468ef3)))) (q (q (q (w 0x1a5a300c6ad0c01 0xd423bec6b50d6e 0x170c389477f8166 0x1d9a3c1c7150f03) (w 0x1c54387870b098a 0x15fc2d047858e26 0x1e2635b86628f0f 0x14f23c5c40d0d6a)) (q (w 0x15ba29ec5f10d26 0x1c1438884918922 0xfd41b745f18e1a 0x1c2409686e88d27) (w 0x1e0c388478d81ae 0x19fc34886568f1f 0x1e4e138821a8f23 0x1c2a3cac271042d))) (q (q (w 0x1e5e37c8711093e 0x19423ccc4a10875 0x1e261b086518f12 0x19aa3cdc16308a9) (w 0x1e5438a466b8cda 0xaa615483708f3b 0xd843cfc5350b51 0x1e8e140834e8f43)) (q (w 0x1e1a3d2c57f0b3d 0x1adc35447a78b8e 0x31e2fb80c68f53 0x1b8a2fbc4a30ae1) (w 0xa041ab46e38166 0x1eb6198841e8f57 0x1c3c3d7c5cf0e25 0x16c42d684db0aea))))) (q (q (q (q (w 0x1ece35b86888f63 0x12a42b747b58cf2 0x1c0e05987028953 0x10323dbc0b301a9) (w 0x198432547b98cc6 0x18660c482d10c32 0x8323ddc1610431 0x3a3dec0a703ee)) (q (w 0xbec3d047bf814e 0xaac00742f985f2 0x6242f5861a85f7 0x1e861a083508c37) (w 0xd823e0c03702fd 0x58410d47c38e9a 0x1f1e12985a08f8b 0x1b8a3e4c5830321))) (q (q (w 0xeec1a846e3815a 0x1f360f9820c8f97 0xb9e16582e70599 0x3a3e7c19f0321) (w 0x94c10647d183f6 0x1f560ae821a8fa7 0x1c223ebc2690321 0x1a7434d47d98266)) (q (w 0x1f7620a836e8fb7 0x16b23efc6b70cf1 0x152410c47e18af6 0x1ece3d986b48fc7) (w 0x5940c047e58b56 0xc2428047e7892a 0x1f463e882188a03 0x14923f4c163055a)))) (q (q (q (w 0x1f4a3f5c4cb03ca 0x1a7435747d383e6 0x1efe05c87be8fdb 0x16423f7c4510add) (w 0xee43d547f1874e 0x1fce050800e8f57 0xd041b747f58162 0x27604e800e8fef)) (q (w 0x1ab430847f98152 0x2a605480d88c23 0x10fa1cbc39707f1 0x1a7432a43f9850a) (w 0x190232ac3610d76 0x1ab633386418d3a 0x1ff620687fb8582 0x6423ffc57f0b71))) (q (q (w 0x163a400c24d04a2 0x150c2e048038962 0x17b43558590900b 0x201e3ac85908bdb) (w 0x14cc2164809881e 0x20360f9820e9017 0x203e2b083c906c1 0x17a2408c4cd0875)) (q (w 0x6940c845e98bd6 0x1d24107820d04ce 0x28c00745eb83e6 0x204e0fc854a8147) (w 0x64232cc66d0cb1 0x1d64207481583f2 0x1e263c48408902f 0x102240cc31d081d)))))) (q (q (q (q (q (w 0x68c28d4807900e 0x1944204481b8a46 0x146c40d84d6903b 0x20862c38190903f) (w 0x17f2322c66d0c89 0x179400345fd8bde 0xbac26b45e58bce 0x85a26bc51d0a46)) (q (w 0x7cc10545e7902a 0x184e2f786129047 0x188a412c15f0321 0x1ab420745ef8bde) (w 0x185e30b81888c47 0x1cc2413c5330855 0x1924168447b88f6 0x93c12581908c93))) (q (q (w 0x1a3a127c6e50497 0x20a6334868f8d22 0xe62415c40f0a1e 0x3a62c283ef01d2) (w 0xaf2416c6730c7d 0x7c106482f8c8a 0x20ce0d2820c9063 0x17ee2fd86910c85)) (q (w 0x1b9221ec4cf0879 0x177c00346438242 0x7c05145df8bc2 0x7cc1258823041a) (w 0x178609084088147 0x203a051c1670145 0x16ea41ac3c9103a 0xa3c21f48378afe)))) (q (q (q (w 0x20ee13885c09073 0x20f61b186510819 0x20fe1a281fb0a95 0x7ec05280e50129) (w 0x58c37c4095868a 0x210608a80d881cb 0x1fe4421c12701a5 0x91408d88068ff3)) (q (w 0x12cc2c648458aaa 0x12ec121858e908f 0x212e32884069093 0x1b9212bc23304ad) (w 0x20143ca484d848a 0x69412c480584e2 0x16a43d9850a909f 0x214610f86fe8f67))) (q (q (w 0xdf414c83d906c5 0x215629c844690a7 0x7cc10c485786ce 0x32a42dc85110b3) (w 0x217642985f98bf2 0x7cc418c8311045 0x218626d85a890bf 0x37606e80df0c31)) (q (w 0x15aa431c69d0d75 0x219e24588658baa 0x6360c5818d04e9 0x1bfa434c42308a9) (w 0x172c2b6486b901a 0x21be3f6867490db 0x114360861302ed 0x1c34382855f0f62))))) (q (q (q (q (w 0x3c0a88169093a 0x208c1068139003e 0x71c0c68275045e 0xd241df83e504b6) (w 0x5b41b883730e92 0x15bc22d81f302aa 0x1c1c2b685cb0e2a 0x1ec642d821f0dfe)) (q (w 0xdc2438c34906e1 0x1ec438848738682 0x89438847b1844a 0x1e763ce86e890eb) (w 0x12cc382849d0e15 0x5dc285804510ef 0x1ad435b860f0d12 0x1d2426d825b0b56))) (q (q (w 0x15bc0b4845b0e1a 0x15842ba81550f7e 0x175438987150e1e 0x4e42b687750b96) (w 0x7cc2008823041a 0x216c3d888750dfe 0x1ea433c4879843e 0x108425984490b1e)) (q (w 0x1ea624e856e8cf3 0x21ee226879106cd 0x1aaa3cec0bf0f39 0x4e42c781770c22) (w 0x11443585530966 0x12142f887bf0e16 0x554112844502d2 0x87c37f856f08b6)))) (q (q (q (w 0x18462a986788be3 0x16ac33cc25b0e91 0x113433e869d0d76 0x1c2c24e87050532) (w 0x17c438684db0c22 0x1c5438785750ac2 0x172c2ea845b0e26 0x8e42b6856f0eea)) (q (w 0x1ec443a86ff10f2 0x216c0aa821f0802 0xb042fd80ca8be3 0x184601b82188bf7) (w 0x186227fc30909fd 0x112a273c4e509ce 0x108c22946ab8a72 0x1c443f7885a8f63))) (q (q (w 0x1a3242dc5f1044a 0x71c3a448798d3a 0x8640f9861102d6 0x17c437f81f310b6) (w 0x5aa2f8c16d043e 0x1f8c10b885b838e 0xb1406b487d8a92 0xdbc18384150566)) (q (w 0x1f8c3ee42c590fa 0xb14019803701ae 0xcc06b42c582da 0x1ba424e812d056a) (w 0x16a425983d90e16 0x116c34686bb0a16 0x10043ba87130aea 0x175438784db0abe))))))) (q (q (q (q (q (q (w 0x1c1c2e587150e1a 0x1b9412282068fbb 0x7cc09980970dfe 0xcc30880d701aa) (w 0x5c4385849d056a 0x113429d85290842 0x1a7430f867d088e 0x1b3c14982c50fba)) (q (w 0x1dd4389845b0be2 0x1c3c26d855f0802 0x172c38a870d0baa 0x142c190887682e3) (w 0x1ad435b86890a1a 0x1ba436283d90b52 0x116c06b8779026a 0x1f9428642b58aea))) (q (q (w 0x86c362832104b6 0x1d3c01880470e0a 0x15d422d800d056a 0xc84344850c858b) (w 0x1d1c35a86c50d6e 0x86412d81fb0b56 0xa6422681550436 0x1122294c4db0abe)) (q (w 0x7ec210821902aa 0x1c1424e874f0e16 0x15d422d82b50a52 0x157c20087750e26) (w 0x1c542ea870f09b6 0x3ba15ac67d0b96 0x4340fd81f90726 0x4b410b87f90836)))) (q (q (q (w 0x96c1df83d90dd2 0x14342d585a9061e 0xad434e868d0d76 0x1c4c2ba845b058a) (w 0x136c2af84010eea 0x172c38a85d50e1e 0x21f401880d6856b 0xdcc1b884150fc6)) (q (w 0x5b40b882b50e0e 0x5c62f886cf0e1a 0x86410b861110b5 0x5c42b642b586e2) (w 0xe4e05980d282e3 0x111a0b8c1710add 0x2cc107441b8a66 0x14ee34e86748a53))) (q (q (w 0x19fa30fc8630cf9 0x15c05446758d22 0x1a36259858e8cff 0x1ad626c829308b1) (w 0x11461b884510431 0x114233bc6910ced 0x6406946918682 0x1f9600787dd81ae)) (q (w 0xdc41b782af082a 0x1a46348854903f6 0x1f7420b80b106a1 0xc8413b87508ff3) (w 0x4d420b86c5069e 0x136422c803301ae 0x1fe40078169058a 0x1dd438984b30aaa))))) (q (q (q (q (w 0x1244382856f0802 0x15b42e587150ac2 0x7ec2a4854702e2 0x116600e8352858b) (w 0x105c030801d06ad 0x1fd406980d5026a 0x1c1c162821902d2 0x1c2c2b784910d22)) (q (w 0x1860b8856d02da 0x213a162c4850add 0x105e107820d045e 0x8640b480a30ed2) (w 0x1dd437f81f30e92 0x1c3c200856d00c2 0x1860b882c510ce 0x852051c5430419))) (q (q (w 0x1fb434d417182ce 0x15d4242c5670b22 0x1d5434b46918a9a 0xa642b383630ea3) (w 0x1df42b3476986f6 0x159c3a883648efb 0x15643be874a8ea3 0x17c62f886ce8fdb)) (q (w 0x11523e7c1c30f9d 0x2cc1a947f98066 0x216e2a3820a909f 0x1a431c1f7041d) (w 0x18c06e45e98bd2 0x18e08c80f701f2 0x1cc207bc1a30881 0x86223fc47f08f2)))) (q (q (q (w 0xa64226486782d2 0x21f6117827490ef 0x9623ebc26f0fad 0x53c107487f831e) (w 0x220e0e482149103 0x22162bf826f0b76 0x7cc3a481c70431 0x934444c191110f)) (q (w 0x22262c188889117 0x1d22446c4210891 0x862447c259045e 0x221c43e48918062) (w 0x694445487d8e92 0x223c0f9820d041e 0x83410781a50266 0x83a0d2c0b303e6))) (q (q (w 0x21e434d48339066 0x6960d283928d37 0x5541c9c25b0435 0x222e3eb874890f3) (w 0x223e14c84210895 0x83444385eb10f9 0x158c44745eb83e6 0x224e11286ce911f)) (q (w 0xa6443d4895834a 0x200243dc56109b6 0x1f2442c1f3110a 0x4bc3df8031006a) (w 0x175438781db0d8a 0x6ac097c1d10ada 0x8bc400824b04b2 0x7cc10c874910fa)))))) (q (q (q (q (q (w 0x6ae2d385eb110e 0xc401a81a700fd 0x1274199816b02a2 0xb14386407f8922) (w 0x63405f815110f6 0xcce1be85a70dd2 0x99c0c881a7025d 0x82c2d385eb0e92)) (q (w 0x7cc10c88870356 0x6942f888950e22 0x10542098082825f 0xd4199870706e6) (w 0x5ac19d80310c22 0x8d416284330a96 0x4bc0c6827502a2 0x76c362807f0e0a))) (q (q (w 0x15b42b785d50e1e 0x1d240ba81d102da 0x217c2d388870432 0x5cc36781ab0416) (w 0x1c440f981a50be2 0x21b438a4035912a 0xd644a8711006a 0x19f203fc5d50ad9)) (q (w 0x15343f6412f8d3a 0xd411086fe82eb 0x69e14c8360834b 0x1c3a0d2c1a50e21) (w 0x74636281ab83b6 0x15b40d2423580c2 0xccc2ea82348667 0x1d1a11ac1a5026a)))) (q (q (q (w 0xd437f44138142 0x34c20980d6806b 0x18438781db0d8a 0x69411a83330baa) (w 0x6962ba85aa80c3 0xd411ac21f0d9d 0x7cc3ca403580c2 0xcce1ec874a80c3)) (q (w 0x223a209c04f0fcd 0x158c3a0443388c2 0x19f605f88528be3 0xcca348c5590d21) (w 0xf5417c43338ac2 0x1a761d3884485f3 0x1a3a0c5630ed1 0x17d404640078bc6))) (q (q (w 0x62630a8188811b 0xb42116c6250459 0x192c16845e38c8e 0xb4632682d08beb) (w 0xe3a17ec64f05f9 0x19741c746158cb6 0xbf635b82fc871f 0x23230ac6b70c29)) (q (w 0x18c4301408d8cda 0x17ce31885f28c07 0x197a0c4c6a50311 0x1a9c00346258d4e) (w 0x178e35385e2800f 0x18d2304c6950c11 0x1a5431d46318d2a 0x17d633085f48c6b))))) (q (q (q (q (w 0x17fa316c62f0c59 0x18bc30645ff8c5e 0x18be16a87628c1b 0x1d0217cc56105f1) (w 0x13cc16c463b88d6 0x4ec21846478ec2 0x19361f382d88c97 0x1d941a184c90c8e)) (q (w 0x3a323c3b506a2 0xd441ab8345050e 0x6c0a8464f876a 0x1a3200dc20f1066) (w 0xcbc28d465b8aa6 0xf74326465d898e 0x197e0d685a08c9b 0x70c0f4466189a6))) (q (q (w 0x19b60cf815283d3 0x59424a841302fe 0x20cc12c820c82cb 0x218a12cc5430b0e) (w 0x1f5c10b44138292 0x1a3613b83528b0f 0x1a5619884a70599 0xd8c19f829b0bc9)) (q (w 0x51c10746a586ca 0x11c423e87188d4f 0x117c23887348d6f 0x1f8c0b0800e8e83) (w 0x1986330859c8e8f 0x1d8e1f383290831 0x1da61a782f10cc1 0xc842b3869b0a1d)))) (q (q (q (w 0x9dc1aa469b88fa 0x1fb61c188188fcf 0x1d5c21685330b19 0xb0a40cc5530ce6) (w 0x188c1614845863a 0x16840d187c88c47 0x15fc2de41a38b4a 0x1f861e187e08f93)) (q (w 0x1022429c4b50a11 0x61c13248638786 0xfac16c418784c6 0x9962c185a084c7) (w 0x1b92431c39f10c5 0xa4243dc6c50252 0xa9c164487d8046 0xbce17985a0911f))) (q (q (w 0x1e8a44ac2a30ea5 0x2e41a84897876e 0x108426d84469133 0x97612e85ac9137) (w 0x196a44ec4b30855 0x189c124489f8aea 0x189e2bc85908493 0x22860d981b70b55)) (q (w 0x18de13f85e90c6d 0x17143ff4017802e 0x229613887c89147 0x229e37483f50e29) (w 0x2232015c02b0895 0x1a7a0dbc1b70362 0xa401548a98cee 0xae27685228053)))))))) (q (q (q (q (q (q (q (w 0x1922455c4210855 0x171438748ad8622 0x22c63898715115f 0x41e0d981b5020d) (w 0x163a0dac0450581 0x8c0074827904e 0x22d62ad888c9167 0x16b245bc6450d41)) (q (w 0x19d434f48b984b6 0x22f626587a49177 0x17143c348bf84a2 0x13a634384e89183) (w 0x230e278816708a5 0xb0a462c5c5117d 0xdc2356c40d0d5a 0x1f5c2de48c78556))) (q (q (w 0x22fe2bf85c5117e 0x16ba3fdc7fb081d 0x187c2d7c5b10a5a 0x23261db82d88b63) (w 0xa42465c29306e5 0x23361a8835305de 0x217e411885f02a1 0xf0e1e683c30c91)) (q (w 0x11ea467c5c30f49 0x6a4411447b8902 0x234e157837091a3 0x1dc246ac2a305b1) (w 0x15dc2c648d78682 0x236e053835291b3 0x233a46ec1cb09f9 0x136c37742f385e6)))) (q (q (q (w 0x237e1a4800e8ddf 0x207a470c5750b51 0xedc3b3481f89e6 0x221442f48e38992) (w 0x2dc125820c90bf 0x2396037807c8497 0x221442f88d10b3d 0x217e2e1859f8afe)) (q (w 0x10aa468c5c90ad1 0x12fe2a98279097e 0xa82473c2f10521 0xf3c20642a1805a) (w 0x23ae0ae821491d3 0x121629885350909 0x14b4298c7db0acd 0x23b620488070cce))) (q (q (w 0xd4a477c66b0d41 0xc7c20648f1850a 0x55410d48f3824a 0x136c2ba877291eb) (w 0x136c2ba87b291ef 0x17442b647b38abe 0x15c05780d891f3 0x23f62e9859c91f7)) (q (w 0x167247fc3b506ad 0x10d43304901898a 0x241600d80d89207 0xdc41f080330565) (w 0xc43fc490786de 0x1d663ac840a8ff3 0x242610c803101a9 0x242e2a48345001e))))) (q (q (q (q (w 0x1946204865106c9 0x15441d3824511d9 0x159c477840c91db 0x1bec23886fc921b) (w 0xf442ba869c8df7 0x15d42f686b88d3b 0x1bf61d382450e96 0x159a171c2e301f1)) (q (w 0xc74486490f88fa 0x122c2b7491188fa 0x24562e7856c9227 0x143a48bc7e306e1) (w 0x13400749198646 0xdbc18382b29237 0x247e1a4891d86e2 0x11c490c12b01ad))) (q (q (w 0x137414b8446808f 0x248e26d85ae852f 0x2496011843902a1 0x54240bc8170b29) (w 0x1aac2f849279066 0x1d543ef81550d57 0x159c12d86970436 0x11ac2ae854d02ea)) (q (w 0x125c2b549298532 0x15843a5492b8b92 0x220e0e588828e97 0x30605e80c10bd1) (w 0x24b632482d10d4a 0xa5417cc2f905f9 0xbf63b5875509c2 0x21823c8c791088d)))) (q (q (q (w 0x154c44e48618abe 0xd041a7489d8842 0x24c6142834e925f 0x215e3aa87df10ad) (w 0x862499c63d0581 0x1174216493582aa 0x22a42b349378842 0xd3c01083509153)) (q (w 0x2a602a80a89273 0x106249dc4f50b7d 0xa1c1ab493d8662 0x524109493f816a) (w 0x250e27685b89283 0x25161b7830706e1 0x1e82468c4a311a1 0x16406749478776))) (q (q (w 0xd4a4a5c12b1293 0xdba177c35105de 0x1364223494d87e2 0x16e446e85bc929f) (w 0x25461a0889691bb 0x10224a9c0ad0f95 0x255e1cd8955822a 0xdba4acc2ad0595)) (q (w 0xa141ab495b8a82 0x257e1a2835092bb 0x10fa4b0c34511e1 0x16141cc49638846) (w 0xc0c2df496587ba 0xd1c1b745bf8602 0xaa61a482a8868f 0x16ba4b3c4930add)))))) (q (q (q (q (q (w 0x17c00d49698f16 0x25b605687a092d7 0x12ba27bc4f70a39 0xc04164496f82da) (w 0x24ba4b8c373009a 0x2c406a4973850a 0x104a02bc05712eb 0x7ec10c4413813e)) (q (w 0x25e60a4852892ef 0x25824bdc16302fd 0x13406b49618142 0x2c40f9888092fb) (w 0x13142e2859c92ff 0x170c2b649818afe 0x26162e4856c9307 0x15aa251c4a30add))) (q (q (w 0x22ec2b349878b9e 0x26261da834e9177 0x262e1da85c70ecd 0x3524c6c1630431) (w 0x245a00ec01d0042 0xff24c7c0310066 0x46c476499185aa 0x125e24b856e9327)) (q (w 0x261a4bcc1f312f1 0x16d41fe49878916 0x265e02f80d6932b 0x20324b5c96b01a9) (w 0xca440f480d8292 0x237a40fc5cd05a6 0x237e1b9836f055e 0x82e0a481f50415)))) (q (q (q (w 0x57e0af81df0301 0xb3c1848033056d 0x94c3724999858e 0x112c0de815a9337) (w 0x108c3cd444b888e 0x12cc454842a933b 0x119c14b48a98a9e 0xc9419582d8852f)) (q (w 0x11ac23e8734933f 0x268e3eb88369343 0x16740d6822f0321 0x9143f841ad8b42) (w 0x47c20647f18aea 0x12244ce49a5863e 0x73418684fc933b 0xc3618e87fa839b))) (q (q (w 0x15b24d3c4b30859 0x15bc24589a98bb2 0x1a9e05c86a68917 0x5ea4d5c1f30a51) (w 0x7cc35349ad8386 0x59e0b387b0935f 0x35a3cfc79f06c9 0x152410747b1931e)) (q (w 0x26ce27688369363 0x11224dac2e10579 0x127c2b745b18b62 0x15d41e485a8936f) (w 0x26ee02580ce9373 0xeaa4dec301083d 0x187c43043ab85b6 0x26ce2e289b2937f))))) (q (q (q (q (w 0x22d23b1c5cd0ec5 0x123c0af48b588be 0x18be1d7862e82bf 0x192a44dc45d1135) (w 0x15fc12c464b8aae 0x247e006891e84b3 0x23ca179c57f05e5 0x15543f848f38706)) (q (w 0x1e1645887848fe3 0x592323c5cd0c8d 0x14ac24241658012 0x215e2b18856890b) (w 0x209a454c4711151 0xe0448848278aa6 0xbf61ea82fc9223 0x24a23cfc5610f3d))) (q (q (w 0x157c44d492986f6 0xbce2e182f29137 0x5924dcc5611371 0x155437e4165809e) (w 0xbf618982fc8dfb 0x10ba2d8c55f0b61 0x2706210813b0aae 0x2dc12980a30f8d)) (q (w 0x18c413f40a38776 0x2f41b346318c92 0x158c14c837d067e 0x8c21c8290817b) (w 0xc7425988168f8f 0x271614c84469387 0xcec3f349c78842 0x1a5c3aa8361057a)))) (q (q (q (w 0x152a3f3c6a10c8a 0x9442d249c98afe 0x5840bf49cb8996 0x23bc20749cd8096) (w 0xa641b348ef8ace 0x12d421543678ac6 0x273e29c852b04f2 0x444089812701dd)) (q (w 0x2cc493852881df 0x249e14883548227 0x1c9e1e883cb0e4d 0x1c9c37683c90ded) (w 0x1cc423b871c8ddb 0x154c4e146b78d6e 0x1c9e405865a8def 0x10723a8c3770ea1))) (q (q (w 0x6f4286441d937a 0x1e2c43041b18362 0x202e0198372837b 0x10b417084b70c31) (w 0xf4c2d449bd885e 0xf643cf49c38af6 0xb6c204479f817e 0xe441fd49d1881a)) (q (w 0x2756188861893a7 0x275e02581610301 0x276630c82790855 0x86209ec13d09cd) (w 0xe441fe49db8eba 0x58c244845287fb 0x5740c849dd8846 0x277e2a185830432))))))) (q (q (q (q (q (q (w 0x108426d845d0b61 0x185c304815a8b63 0x17a62f482d093c3 0x14c6333852b0a61) (w 0x16724f1c34906dd 0x156c39b49e58a86 0x125422947378ab2 0x152410b49e78a8e)) (q (w 0x16a417a850893d3 0x1a3c34b876b09c2 0x1c06344e18d3e 0x62c0c78254818f) (w 0xf1c1e0864893d7 0x1f862b087e093db 0x86c2c3815d1029 0xa1c0588356902b))) (q (q (w 0xd5c00c82c893df 0x2e41aa4019850e 0xf6405f836493e3 0xcc15849f38ac2) (w 0x1d7e2ba875e93eb 0x11324fbc1f30a95 0x12ec30c48cb9196 0x27e614c82bc8977)) (q (w 0x11024fdc5750b19 0xd437c428f851e 0x27fe05080d493fb 0x2806010808f001d) (w 0x24e2089c1f30225 0x1f8c1b74a038682 0x66c0ce842c940b 0x1aae14c86aa8337)))) (q (q (q (w 0xdc2503c3930e99 0xacc1b84a09806e 0x1d543ef86aa9417 0x1a1e30d86868d57) (w 0x1862506c0370565 0x15d42c74a0f89be 0x8342a483509423 0x2856148834e9427)) (q (w 0x6f61e8811d0379 0x20b6215882d0579 0x285e25b84b50c31 0x19562af865510c1) (w 0x237e09687dd11bd 0x1aec29c812f1389 0x136c2af88610caa 0x4ec4d34a198532))) (q (q (w 0xb024d3c5550842 0xf2449448b7916e 0xf3427285a89253 0x15e411e858e9437) (w 0x287627186168b1f 0x178250fc57510c1 0x54c0bc45e1874e 0x218429984489443)) (q (w 0x6fc2244a2389b6 0x4e40bc4a258372 0x28a60ce850e944f 0x22321c6c38d0a79) (w 0x2ac3e9416f82de 0x248a055c7130dca 0x1b3a3e9ca2310f2 0x22e410b40ab8156))))) (q (q (q (q (w 0x15f412e48b98ae6 0xe6037803884bb 0x16b2055c0ab0dfd 0x185a515c57d0452) (w 0x1c220ebc1d703a6 0x171c3844a2d8ba6 0x22943744a2f8e2a 0x36c061808c914b)) (q (w 0x36e29f843a811b 0x28c638a80610dd1 0x922519c089018d 0x126c0bd42498312) (w 0x2004139893a946b 0x9ce13981909277 0x258a014c0290895 0x17c34a444b8912))) (q (q (w 0x171449d88c08d2b 0x10c625984309183 0x23aa225c1490895 0x1cc03e48eb8fae) (w 0x77c0f281909277 0x28de09386e892c7 0x73427e82d701dd 0x28e609986e481df)) (q (w 0x208a51dc99d0e19 0x99c0c84a3d8292 0x9b4400426784da 0x20dc18583fa947f) (w 0x1f5c40a43fb8f92 0xfbc1fb82d8902b 0x1c04406872887df 0x1b3c0f9879c87ef)))) (q (q (q (w 0xcc425385228e53 0x29060fd898c8a47 0x123c27681e50a39 0x291626f850c9487) (w 0x1e6a523c1f31319 0x12543cdc98d0a8e 0x574136821a9493 0x29363e68a4b9002)) (q (w 0x1f14007808f0219 0x208c418814104ce 0x8dc0c8410d83e6 0x86c007815d011e) (w 0x50413389df0f8a 0x29340f988231062 0x1f1211bca4b011f 0x2bc007810d147e))) (q (q (w 0x126c0a9410d813e 0x86a4efc1790302 0x70c0bc4a3f84ce 0x13fc4ee41c39002) (w 0x138c2854a4b933a 0x1e6e247879a89c7 0x240424d84c501b5 0x1fa63f48a4881b7)) (q (w 0x56c527c6090c91 0x1c3c3cd870c94a3 0x295616d82bc94a7 0x114a52bc12d01a5) (w 0x4cc0694a5989fe 0x297613781ac94b7 0x13fa52fc8290a19 0x26344f3821b0396)))))) (q (q (q (q (q (w 0x92227fc1631492 0x9260df819d833a 0x105a0e1c2090385 0x1e1a4f3c20d1002) (w 0x1afc51147878b86 0x195e32b86590cea 0x6024ddc1271375 0x51421e4a4993ea)) (q (w 0xbf414a893294c3 0x298e2e989009267 0x64220dc4db0835 0x129c3e0443d887a) (w 0x10f23e0c05f0d2a 0x704400820b10b6 0x82e0a4817f0306 0x10f618e84b31059))) (q (q (w 0x142a271c8a109c5 0x5040c84195832a 0x216e106821303ea 0x12ea328c11d0ca1) (w 0xf2c32844b98972 0x1946025800e8977 0x104c24d820b00aa 0xc244b18a488827)) (q (w 0x26343cd81f90eba 0xbfc15b479b82c6 0x226a450c2cb059e 0x13e41584a498532) (w 0x4440e685c089f3 0x299614d85e8839b 0x17c2533c611001d 0x1e42425c31d1096)))) (q (q (q (w 0x18244f647918a66 0xa742f446098052 0x3141b545e9853e 0x187e30f892286d7) (w 0x25ea4f6c3230a19 0x1e441b0497b892a 0x158426d82990caa 0x1424414840c8cab)) (q (w 0x1f7c3b587d28f23 0xc2c3e447d38ac2 0x1be2185c57f0b76 0x160416c45bb843e) (w 0x158c4e248298cc2 0x13be2778456938b 0xa26144814f087d 0x1bea21fc2210df1))) (q (q (w 0x17c3cd447f88fe 0x288a37dc1630302 0x18a534c7df0ed6 0x59a031c0f900ca) (w 0x296422a4065838a 0x1cc4232872e82cf 0xa9615284ee8e63 0x258c118822f0429)) (q (w 0x13be2658a428463 0x114a408c2831021 0xb640c8882509f6 0x64227dc5810b06) (w 0x160c46185a50996 0x14722d2c5a10a7e 0x268a28ec1c90382 0x9ca288c4cb0a22))))) (q (q (q (q (w 0x13f441b426b84d6 0x13f6175866084e7 0x69a139c30b04e5 0x8bc12a41a78ac6) (w 0x13f627e859c845f 0x283a461c131019d 0x9c40e64a0f89ba 0xa9624682a4839b)) (q (w 0x270a246c4631381 0x11cc4e749c18ac2 0x273e2ac88e09387 0x271a4fdc54d13f5) (w 0x153448749c78ac6 0x1d7e2af875e921f 0x269a424c5551091 0x157c50d49a788ba))) (q (q (w 0x23619f808c9437 0x211a218c5530861 0x145428848478aa6 0x14562b186aa8a23) (w 0x1ca21f2c3e511bd 0x157c32b46ab8b4e 0x1ca62af8a688caf 0x288a3a8c55d0ea1)) (q (w 0x150c45c48df8abe 0x28662338a189173 0x1952425c3751095 0xc4c499465588ce) (w 0x1e6e247879a8627 0x13ea25dc3790975 0x43452644fb8a7e 0x24b61be892c821b)))) (q (q (q (w 0x94c05b83bb1425 0x24ce23089c684a7 0x12ea3cec5a70f39 0x11bc39a44bb817e) (w 0x13416644818902 0xfa61f488c08e6b 0x222a275c68709d5 0x2412343c1f31066)) (q (w 0x5740c0488b83e6 0x1f34126880112c6 0x216e400885a9183 0x11b6365846d0db1) (w 0x3a365c547042d 0x13bc3eb4905855a 0x16ba277c5c51366 0x151c26c821d04b6))) (q (q (w 0x203c149845508ae 0x203e1e487550ed6 0x216a4e3c7e90f35 0x6420afc05f02be) (w 0x1c6a132c80104ca 0x1cba42dc47708be 0x216e42d871908d6 0x292a398c7410e61)) (q (w 0x26b410a47418396 0x165c2cd826502ba 0x9440f981490886 0x119438d4597947a) (w 0x17442b449ad8e3a 0x284e52f840c8ba3 0x1f2e05283450f95 0x214636788510df1))))))))) (q (q (q (q (q (q (q (q (w 0x1d9a511c01f06ad 0xfe232fc57f0cbe 0x20a521c423090e 0x292e03a81110602) (w 0x2966266828b0881 0x1c4252fc3af1191 0x1bfa428c85112ce 0x52c41c4a698446)) (q (w 0x29a44284a6b8846 0x13643ae821c90a3 0x14d43a685a904b6 0x16a63b583c9101e) (w 0x27923a0c74113b9 0x203e2a185490ed2 0xf4c19e857b071d 0xcf44e18648871f))) (q (q (w 0xf2417e83650d4a 0x150447e43d38eaa 0xe247ec4c9112e 0x214436740398092) (w 0x270e14582d890a3 0x29b62b081630b51 0x9e45324a6f891e 0x1c62161c2c30582)) (q (w 0x11ee23d871d08ea 0x2872119c23304a9 0xc64287850d097a 0x1a920ebc64903ae) (w 0x29b2062c5e5018a 0x218c4564319892a 0x186225ec9d1081a 0x1ad41b045e5874a)))) (q (q (q (w 0x1c541ec86e88c93 0x1d3432485ae8d6b 0x1de40c682548c93 0x3c473804b0b46) (w 0x24e44a989890e82 0x1f8c10d854303f2 0x58c1da84ff131a 0x6340f442559482)) (q (w 0x214412a89fc89ff 0x8c437d42558e12 0xed424781630b4a 0xcbc16c42318ba6) (w 0x107c20e862f0b4b 0x1bee2e983b50f5a 0x21441ac823113f9 0x186c274425584aa))) (q (q (w 0x95612a870889d3 0x1c2238cc2911311 0xd0c1a7477991f2 0xc0429048ad875e) (w 0x238c1f785bc91cf 0x9dc45549898afe 0x197c40a48ab8962 0x239a50ec3af102b)) (q (w 0x1f5c3ff859b0342 0xb641fd84f3035a 0x287421f48e78afe 0x132c47387a494cb) (w 0x29941fd87d704de 0xfee471840106b2 0xfee1fd82711311 0xd444ef80a10ca1))))) (q (q (q (q (w 0x152410a46519272 0x42c1cb811091cf 0x1b3a039c0731496 0x684290410b8446) (w 0x270a088c3010996 0x36e48080db0b02 0x1d9c33082f106ad 0x9dc32541a18afe)) (q (w 0xe5e1bd87168603 0x13cc4d181110ffd 0x132e1ee89428223 0x29844b184f70321) (w 0x126c262853f0b06 0xdfc1bd86d089ef 0x198626482d88c97 0x10623b3c62f0eca))) (q (q (w 0x262616c83ff065e 0x1bec096862f102a 0xf743e44815876a 0x238c32f87d705b2) (w 0xada1eec3b50dc2 0x1fac0a98231139a 0xcc4253869513de 0xed41ac83dd102a)) (q (w 0x249a1eeca690463 0x2594076800b014e 0x238c1f482d90686 0x272c132818f0146) (w 0x2cc3b3400b876a 0x2c38a40ed876a 0x148c27a87148017 0x272c13281df0016)))) (q (q (q (w 0x18bc4c4400b876a 0x42c1da86fb025a 0x63e37f85a706b2 0xd4405087c1001d) (w 0x27bc1ff81530686 0x29a436743e9825a 0x24f43f583e90c5f 0x63c19887ad094e)) (q (w 0x63e2d383b506b2 0xcc01d885d14a5 0x29c104800f02f2 0x5741488355012e) (w 0x1c1405f8117135e 0x8263e2800e822f 0x3ac4d7835584ce 0x45c37483df0732))) (q (q (w 0xb542c083430b42 0x77c05186e50a06 0x28e1da89cb04ca 0xcbc4f288830a41) (w 0x192c05182d90992 0x9940ef80ed0d9e 0x28e1da818f1396 0x3ae1da87630e29)) (q (w 0x23fc2a486a70521 0x45e1da877f0166 0x5742d085410ca1 0xb560c581df13d6) (w 0xcbe1da89390e31 0x15042a481ad042d 0x1bec09982d5065e 0xb56169862f076a)))))) (q (q (q (q (q (w 0x271206dc4f701b5 0xcbe26c81a70a72 0xf7e1da80b30341 0x25943bf89530465) (w 0x8ce1da87a70686 0x16fc3b0877f045d 0x107420c81330606 0x26844d6441d87ce)) (q (w 0x2b411782168993 0x1e9c1ef880f0342 0x106227bc3b50cbe 0xcac20c4325864a) (w 0x1c74234871a8657 0x119c38644818902 0x9ca290c70f0e0a 0x197c07e822f13d6))) (q (q (w 0x99207ec3b50f4e 0xddc1cb42659396 0x10fc2cf86fe872f 0x224045808c8b7f) (w 0x12f400880c50d4a 0x2ac374811b0226 0x19ac1e485890192 0x1d5438286ff1126)) (q (w 0x11e42b386970d42 0x10fc2a787150df2 0x2262ae83970b7e 0x4ac206831f0d89) (w 0x224c059888b022a 0x159c350866b0dfe 0x1c541e486f908f2 0xe5c2df843f0a9e)))) (q (q (q (w 0x1c2438280890aba 0x22e1d2840e8113 0x1bfa044c0890e15 0x274c132408d887e) (w 0x268c1f7830b09ea 0x238c46288bf0fae 0x2ae1ac808d0e2a 0x23ea1cbc9ef0225)) (q (w 0x1b3c089839712ae 0xf2421f82250dfe 0x159c350866b0156 0x15742a786f908f2) (w 0x1d0c384870b0112 0x1e9408882d88113 0x2222055c4c50e2a 0xe5e48086ff1396))) (q (q (w 0x157420485310f11 0x169c2f543a586ee 0x1bfc36780ab0166 0x8941cb83af076e) (w 0x226044843f0df2 0x1c52055c0b306ad 0x3621cbc6ff0b3e 0x19ac055839b12aa)) (q (w 0x14a400d86a10046 0x7cc08980b30ace 0x23438586cf0a9e 0x1be411283970792) (w 0x11fc1bb855d087e 0x48c361401b8112 0x1f5c18540898d8e 0xe5e4cd86fe8157))))) (q (q (q (q (w 0x10fc38a88850dfd 0x133c05582d887df 0x16841d787a5099a 0x1c5400d83ef0afe) (w 0x218411582608037 0x2cc2f5422b9246 0x89437f86cf07df 0x195223fc5a7087e)) (q (w 0x1be225eca190a6a 0x6e384801b08fe 0x8ac0ad860b0c51 0x248c3cf829f0372) (w 0x56e26d889b116a 0x312045c31b0115 0x2112061c6a50186 0x1dea01fc03f04f6))) (q (q (w 0x75a062c4dd053a 0xd8a0dcc25d0186 0x69c14c85390052 0x69e3a681a683af) (w 0xfba039c1e100e5 0x1be411286cf0b8a 0x10fc200801b0dfe 0x8ae51886fe83c3)) (q (w 0x23405986870bb5 0x100400d81e10aca 0x6e37c82250d9e 0x16ba046c4db1381) (w 0x18941d541e184be 0x17c40eb833d0c0e 0x281a1d5c7df0eaa 0x1c3428a85f102aa)))) (q (q (q (w 0x1dac3aa837714de 0x2ac46286fe88ff 0x238c50e82d907f6 0x6c2c487151162) (w 0xcf409e40ab8a06 0x10841b0877b085e 0xb3c386829304ee 0x17c2538319059a)) (q (w 0x1a64339870b0e0a 0x274434b87df0eaa 0x1a84335840d061e 0x129c05988c0827b) (w 0xb3638286ff00be 0x10ba18cc9970e09 0x1f5c13b81e3144e 0x5843e2834f0e2a))) (q (q (w 0x3c3a387d30842 0x3543f480a10e1a 0x17c4f783230d8a 0x1c2c382870f0a9e) (w 0xfee34c86730d2e 0x26ec0548095001d 0x2a637486e5015a 0x1e12262c9790dfd)) (q (w 0xb3a28ac50308fe 0x14c6142805f0942 0x1c2a2cfc30f0e0a 0x13bc38a45bf8a9e) (w 0xeac387870d08fe 0x159c34b816d0b12 0x15741bb801b0b7e 0x1e6c0eb870c8757))))))) (q (q (q (q (q (q (w 0xe7c38782d10c1a 0x10244e883110756 0x1d543ef866b081a 0x159c48886970d42) (w 0xddc2ae83590b7e 0x75e15c801b02da 0x1b9436280ad1291 0x75c08a811b023e)) (q (w 0x1f0c38a43ab8036 0xe43c9825b0526 0x28400781610f8a 0x1ba4362894b0162) (w 0x1d540eb80398246 0x16fc2b386970ed6 0xeac2ae83770036 0x45400d83ab0152))) (q (q (w 0xe6c28a41d783ae 0x159c14c8697074a 0x1bfc3cd85510e1a 0x15741ac85890826) (w 0x109c15c801b06ee 0x154426243ab83ae 0x15741d5870f1222 0x69a1d5c1d70036)) (q (w 0x1bfa0d3c7550ed6 0x46c37183971282 0x14541dd86e4872f 0x1a5c08d84270b12) (w 0xeac1cb85510ace 0x15741bb801b03ae 0xa6451d44138e1e 0xeec05687e70526)))) (q (q (q (w 0x159c209831d0dca 0x157408d83970aa2 0x75c1d5801b06ee 0x45401c80a8872f) (w 0x159c34b876b0eaa 0x6c1bb855d0aa2 0x6c26283970756 0xb341fd403983ae)) (q (w 0x19ac20684090736 0x15742df85670d42 0x2a600d803906ee 0xe6c44b89ef0e8d) (w 0xa4c17f83a505b2 0x258425088ad0596 0x17c0548531050a 0x2a601c801b0e0a))) (q (q (w 0x89c007896313ad 0x129c06a813d0142 0xfec02f89ef0156 0x103401c801b0e0a) (w 0x1a8433584090736 0x157405485510ace 0x19ac206859f06ee 0x2a42a885670d42)) (q (w 0xe400d83770aba 0x2a408a83188153 0x229201cc01b0072 0xf2c37440a98b8a) (w 0x7e407740ab8072 0x85c3ea8163107e 0x9c441d821b0d96 0x6c2bf80ab0152))))) (q (q (q (q (w 0x2a601c83cb077e 0x1c52055c5451021 0xe601c83c90152 0x128410540a98d9e) (w 0x944475880081df 0x153c2b3413d83e6 0x1bfc11180a883af 0xd2c21289c88417)) (q (w 0x4f41068a3d0b42 0x89e2bf88af03e6 0x27242a7833b0ea1 0x1aac51e84250e16) (w 0xe400d81f3027a 0x1ba201cc4450416 0x32a11bc0bf046e 0x6042f4803b0136))) (q (q (w 0x17f43aa84a706c6 0x1a8c34b8705067e 0x15742b3863b0ea2 0x52451a409b86ee) (w 0x57404d854f0e16 0x8dc126880112c6 0x160c28c85a28197 0x26c0ef89630346)) (q (w 0x1c2c007854f02c2 0x32c3e68a3d014e 0x1c543728863046e 0x82c12989af0152) (w 0x10241cd89d10036 0xd9204dc70f06ee 0x1f6c2b3852b046e 0x26c33186670eaa)))) (q (q (q (w 0x2a400d83770aba 0x16fc2b3409b8416 0x1f4c02e869701de 0xc8c38a87050d8a) (w 0xddc2ae840d063a 0x82c00d80390136 0x198c3e9871480bb 0xe601c809b00ba)) (q (w 0x293413880a70411 0x17638a86e9135e 0x17204dc4a107f1 0x82c01c83c90796) (w 0x99c3e240398036 0x291c01c870c80bb 0x190a01cc20b0036 0x2a401c820b04a6))) (q (q (w 0xa1448282ca8073 0x2a6535805f12c2 0x1b6a065c0b302bd 0x1c2a077c6d908ca) (w 0x1c120afc70d08be 0x225a0d1c70b08ee 0xb2c17f82d90156 0xa1402f8531115a)) (q (w 0x1cc426480ef0157 0x57c01c40ef88b6 0x1c3423587048413 0x6c10480ab0417) (w 0x18ba11bc03908b6 0x82410582850b2e 0xe422d801b046e 0x27bc45688c88413)))))) (q (q (q (q (q (w 0x25ec0b2800f1166 0x68c02f80cb054a 0x2142065c1631482 0x82401c80cb148e) (w 0x29ac4e340cb8036 0x6c1ac82090196 0x4da065c03908b6 0x11c43854163947e)) (q (w 0x32c01c81658e1e 0x8de3eb87408347 0x290c054814910a1 0xac411b87c4849b) (w 0x108c1848a61049a 0x8240d189dd133a 0x6c01c845b0196 0xa9c1ff401b86b2))) (q (q (w 0x193c32383430e6a 0xcc4059877f025a 0x174c1da893d0f5a 0x32e1da88fc8073) (w 0xb620d1c01b0e11 0x1334104c41d0466 0xed44c587a70cbe 0x8de4fe81a28467)) (q (w 0xf7c27e80fd083d 0xed42bf85c70342 0x3a61a180e881fb 0x6861678033058d) (w 0x8c2119c2330d9d 0x6c51682d5031e 0x45c16980ec849b 0x3b600d8a2d049a)))) (q (q (q (w 0x1fac183864d07d1 0x32c49e86950072 0x1bec07684a70662 0x6c51683b506b2) (w 0xe60d182370d9e 0x1c541bd88bb1491 0x1c2c07e87050a9e 0xe4398855d0e1e)) (q (w 0x7a451040cb8346 0x3c0b087c5031a 0x4b409a80d50142 0x17c15c81fd0632) (w 0x1bfa076c3b513de 0x17c07e80ed0f6e 0xe40d182370196 0x63c1ee40398d9e))) (q (q (w 0x32e00d8a2d05aa 0x1ba403b826d039d 0x89c38a867d0146 0x554065826503be) (w 0x1c14499843309b2 0x6c5168503046e 0x1f7c3aa81a3076a 0xdfc0af85670d2e)) (q (w 0x1574385854f0072 0x1494455899880ef 0x1bfc13281df0a46 0x1dc25383310446) (w 0x153c2b386990ce6 0x68c1da870b02be 0x6c2ae8359145a 0x1de01c837f046e))))) (q (q (q (q (w 0x1bfa051c1fd14d1 0xed43d380a3027a 0x20a2051c01b0e12 0xefc38283250656) (w 0x28c38a815b1492 0x1c241da870f02da 0x1dac3ef87550036 0x1c2c2a785670d2e)) (q (w 0x2942051c55d06fe 0x32e28481b1096a 0x13c3e281c3011d 0x1bfc52680a7001e) (w 0x32c18780190446 0xa4c14f81550dd2 0x22343cf89c10e0a 0x28bc26d8a491136))) (q (q (w 0x1dac34780c50146 0x1a5c34f87550fbe 0x1c2c1da854f0ace 0x1dc39887090e1e) (w 0x6c2ae803906fe 0x8c200cc23702da 0x2a01cc5d301d6 0x2e01c85d301d6)) (q (w 0xe61da80db14c5 0x68c03bc2330e29 0x2aa047c01b145e 0x171c10440a38942) (w 0x133c26683b50f4e 0x23c00c40cb9316 0x36e5168038811f 0x1c3c26d88f50899)))) (q (q (q (w 0x1a5c38287df0532 0x1c12075c55d0ace 0x28c07580ed86f6 0x6c11b801901b6) (w 0x23c2a8825b0d9e 0x271438240eb8346 0x1c3c26d85ab0a66 0x159c34b87df0ed6)) (q (w 0x154405180ed0aba 0x6c11b801901b6 0x23c0d180eb0d9e 0xe62e98038811f) (w 0xe438b80ab0da9 0x36e22d80ef08d6 0x1b5438080b307ed 0x6406d808f084e))) (q (q (w 0x1da075c01b046e 0x1bfa03bc01b145e 0xefc35a812d021a 0x1c3c382837b097a) (w 0x36c04780770b4e 0x28c07580390036 0x26a03bc2370032 0x1b2204dc9310a8a)) (q (w 0x1b8425e83d900ba 0x29c128813d001e 0x1b4440689af147a 0x1b340a4809b0c96) (w 0xed401c80770db6 0x6c06d808f01d6 0x28f202ec019046e 0x88c37f8715027a)))))))) (q (q (q (q (q (q (q (w 0x1de11b801900ba 0x29c12883550dd1 0x20344d78a3d07b2 0xdfc38786ff097a) (w 0xe611181a30072 0x1bfc38281490135 0xed411180770072 0x8dc00c805d0346)) (q (w 0x171c27b40198e1a 0x68c06485a70016 0x64428801b04aa 0x291c00c400b846e) (w 0x952005c2370016 0x6400d88510196 0x53c147401b8016 0x6e00d81a28073))) (q (q (w 0x1fe43ae81c502f9 0x7d400788250322 0x524107405d83ee 0x1dc1a6854a80ef) (w 0x298453584fb00ba 0x108c0a48a590896 0x2c11b801b0912 0x173c388400b8032)) (q (w 0x1c1425e870e8033 0x1c443ba83c90e1a 0x6600c85890f1e 0x6e39583750e3d) (w 0x1dd402ec3750e09 0x1c4200cc0190036 0x6600580190ae2 0x6425789150959)))) (q (q (q (w 0x6e1e484bc8033 0x1c4200cc9fd0031 0x15f44de40778016 0x24b433c87e0811f) (w 0x9ec33187550ed6 0x1ab4189840d04f2 0x38414d80c68137 0xe7c30a883501be)) (q (w 0x28e1e4833d0af6 0x152442782ef10f9 0x32e0598213041a 0xd5c2a489250a51) (w 0x32c12885990efe 0x34a065c56f0166 0x35c02380510fe6 0x46c09186e90d8a))) (q (q (w 0x7400740db822a 0x1f2c1ab85491212 0x761dd80ad12a6 0x143c0bb81bb142d) (w 0x1e60d5804300f2 0x1b1409580470fc9 0x7bc103823b00f2 0x1c3c0638a33010e)) (q (w 0x1ba42ab813b0192 0x1401e82c280f3 0xf4c05181b900f2 0xbf4320868f007e) (w 0x17cc33987550ed6 0x199c33486130bde 0x103433786650cc6 0x1bfc00e86e501b6))))) (q (q (q (q (w 0x158438580c90196 0x11ec2c487830792 0x1c3c18e83750df2 0x26a002c0770e0a) (w 0x1b3c1298643008a 0xdd418e800510a2 0x1c3c2b083c908f6 0x1e0c37c87050e16)) (q (w 0x15b403b80190b12 0x1dc4c3870900ee 0x16ea002c9fd0032 0x220200cc56f0926) (w 0x1444269403d8172 0x233c17984370352 0xfe2b588851046 0x281412d83bf0b5d))) (q (q (w 0xd2448340778436 0x21e122880680f3 0x102a04dc121074e 0xfcc15940a3879e) (w 0x872063c36f06e2 0xa8c1b640c9806e 0x149c2ca40cb87c2 0xec407440db8b26)) (q (w 0x38623389f881bf 0x1c34387855b1221 0x10b2074c7050e12 0x1aec339812f02de) (w 0x287c26d87b30d72 0x3ae25985530842 0x130a077c54905dd 0x214a07ec61b0d06)))) (q (q (q (w 0xdd400d410d8636 0x45e50785088037 0x51403d80ad02c5 0x27344eb897d01aa) (w 0x14c416588a1006e 0x17c25082850152 0xc741ba883c8153 0xb7c52a412b8532)) (q (w 0xd5c1cd80da827b 0x58e1a0891c82b7 0x56e13b842902b5 0x1d7a075c46301d5) (w 0x273a0b7c76b0726 0xa84223417d8efa 0xe7446c418f8892 0x6a615d842a8347))) (q (q (w 0x3da0d5c2970c31 0x138c30c40f7833e 0xea41d0823f048e 0x6e605883528363) (w 0x27ec27081b10cb5 0x1a643ab84b30aea 0x1a7c34786970ed6 0xbbc3e383528363)) (q (w 0x70e23c85668377 0x150417889030ad1 0x7161a883570eca 0x1f20f4c0231445) (w 0xd1a03ec085060a 0xf2c09541ef87da 0x8c00f835283eb 0x4740fa41f78682)))))) (q (q (q (q (q (w 0x8261a288da83eb 0x18cc0c481f10bbd 0x95c08141f184fe 0x46c20441018202) (w 0xf6c1a34103874e 0xca42ea8418841b 0x8c61f689c2844f 0xd420dcc2870371)) (q (w 0x24400742338762 0x259c4fe401f803e 0x10043bb856c846f 0xae2e6802a849b) (w 0x94e16982d70779 0x12ea12ac49d0ad1 0x15ec43042578676 0x18e431a85e30786))) (q (q (w 0xa3e00480ba84cb 0x1f7c29d81a90ef5 0x6a621086a90d5e 0x63a14bc2af10e5) (w 0x1f7c3b5818f84ca 0xa6e27884d684cb 0x2441b783950a95 0xbfc3b087528123)) (q (w 0x1a8448742a18606 0x20b415e852f0c8a 0x2642152c4b30a9a 0xfc445142b185a6) (w 0x171447142b389e6 0x163412489ce8577 0x1a5c11487570ed6 0x159c0ba86910d32)))) (q (q (q (w 0x1162124c5590aea 0xf1430c42c38162 0xb563da8508859b 0x19ac20481210491) (w 0xe142a685670d42 0x28ac13042df8ab2 0x15d42d688e1037e 0xb7a130c5f50c56)) (q (w 0x3414742df874e 0xd3c5008398851f 0x248c43c88de85e7 0xc162a68a1085fb) (w 0x86a189c58511b9 0x282418cc56d0b6a 0x6b40e587fe864b 0x23a20d6c57f0b7a))) (q (q (w 0x17140d641cb8622 0xe9c2aa80868657 0x1d5c41340878aea 0x11dc2b343478ce6) (w 0x68e2a981a28697 0xd8c1b085390051 0x17aa014c7df0eaa 0xd360f988330b0e)) (q (w 0xfba1aac1f90f9d 0xcb4167436580c2 0x8a40ce437f8502 0x10341ce89d4833b) (w 0x282a114c9d10812 0x17021c2c7bb131a 0xe562b98533129e 0x4f44fd82dd1369))))) (q (q (q (q (w 0x1a8432286990eae 0x4f62a685590ace 0xe5e3a581bf11c1 0x22f2073c0e7021d) (w 0x15542c743998b8a 0xa861f882a0874b 0x312088c5c50221 0x170c01f40c58ac6)) (q (w 0x75e23881d6807f 0x26a0e1c54f0385 0x11840d4409b8aaa 0xa9623e82a48353) (w 0x6c21d5c5610b51 0x46403141b188e2 0x17342c284ca80c7 0x20840e084528233))) (q (q (w 0x62c43f41c18a7e 0xed62ba88468317 0x6fc28282f709d1 0x5d44e7840709ce) (w 0xf3e052895e8787 0xbd617b82f5139d 0xc8c08f83cb1219 0x24c217bc55d06ee)) (q (w 0x85a1e9c343075a 0x2cc1a643dd83f6 0x13040cd830487bf 0x9221f4c7570ce6) (w 0xe3c204869101e6 0x1a8433587db073a 0xe5a079c3c906ee 0x173449e42498792)))) (q (q (q (w 0xe5e13b8430871f 0xfb626f81570891 0x1e221fbc5350bd9 0x10f219ec3c1067a) (w 0x6742c843fb8aa6 0x6762ba854d13f6 0xe8c20382dd0b19 0x6cc0cc80fc85bb)) (q (w 0x66616b831281fb 0x6ce4e6866d13ad 0x159a131c3f104c5 0x3a16bc55d06f6) (w 0x12ac0d9431391a6 0x24e4007828b055e 0xecc0f981fb069e 0x8344a282d9070a))) (q (q (w 0xd042b289fd06e2 0xe1620d88608367 0x1b3c38481b30e0d 0xae41c3838106f6) (w 0xfac0cc41b38a06 0x2d4052800e870f 0xffe25485ba814b 0xe6c2c5830106ad)) (q (w 0xb1e15382c68603 0x7ec15483490569 0x25f44cb87dd001e 0xad63a486fe8553) (w 0x102601b80310591 0x104e2ae855b0e49 0x235220dc0310435 0x1b7a20ec871041a))))))) (q (q (q (q (q (q (w 0xb741e1441f87be 0x1d5c3b5866b13f6 0x1a6434b86a101e6 0x1a442b38247047e) (w 0x15d42a6855906ee 0xc0c19b40f3874e 0xf0e126872c8607 0xc0a1b1c81d06c5)) (q (w 0xf043ad42ed85da 0x74c30c43038aee 0x9e414a8247047e 0xc3440b83031056) (w 0x11d41d381210c46 0x12cc1c18045063a 0x14245423f8aa6 0x9bc0b842478922))) (q (q (w 0xc4c0fd845084f3 0x3c0b487e28607 0xe444ca41698626 0xc0c3f789390436) (w 0x15bc3fb8371128a 0xc0a186c3410ada 0x23220b4c1690692 0x5a41a08939128a)) (q (w 0xfd42ec41698ade 0x7bc0b4856d0fee 0x1c1a0b4c237061a 0x13644024005800a) (w 0x101c28486e9077e 0x1bdc332868b0236 0x12cc18e83a71032 0xb0c42086f683df)))) (q (q (q (w 0xb0e1a888cd0736 0x47c06c80510d89 0x19cc1cb4051822a 0x10341cd866506ae) (w 0x1ba41e580510dee 0xd144338795001e 0x1b9405682c30a92 0x1461ba831d03de)) (q (w 0x4ec33983011031 0x7be09880d281b3 0x1a2c28781db0d8a 0x91437280ad01b2) (w 0x1c4c24584b300a2 0x4ec00287070d9e 0x5a4382831d08f6 0x1c3c1628967046e))) (q (q (w 0x2b40f740058032 0xb14002870a8033 0x164b386f90922 0x1b92028c2470e0d) (w 0x1c2c3678705047e 0x274c22785c081b3 0x9640f4821504a6 0x44c1b2856f13ce)) (q (w 0x92c06c89ab0166 0x217c0f982790922 0x1c1c42f87130df2 0x5a400286ff00a2) (w 0x1c3c11b8967058a 0x19cc3ab8726800b 0x1c22028c4b30aa6 0x2482002c005046e))))) (q (q (q (q (w 0x244c00240d980b6 0x44e0cd89d8800b 0x1420b4c3430465 0x1d5c259834702b6) (w 0x2ce05986fe82b7 0x115a0cdc5c30359 0x7a44d840318062 0x1bfa0d6c8990172)) (q (w 0x1db444f40b7816e 0xb6c50741e9943e 0x1c120f7c50b0a1e 0xc6c13242338952) (w 0x117442387730d52 0x10842af84db0966 0xb540c742378aea 0x286c11b83a30806))) (q (q (w 0x1174210855f143e 0x63e26d84b30aea 0x24fa11bc2871141 0xbcc1a8423f8776) (w 0x2272123c581075e 0x1db41da425988ba 0x24ba0c7c553031e 0x9e652f82659386)) (q (w 0xfc43a983090ffd 0xb0e41886fe850f 0x10b2151c2a312e1 0xcf20cac4b7032a) (w 0x50437f42c5873a 0x83e10786fe8283 0x1bfa108c2110dfd 0x7f405d42138426)))) (q (q (q (w 0x27e04f86fe8177 0x1bfa053c0a70dfd 0x2e437f40af815e 0x51e0a386fe8173) (w 0x1bfa0f9c1f30dfd 0x53c37f41498292 0x54e0fe8152829f 0x1bfa128c2510dfd)) (q (w 0x93c37f42d59046 0x18603086fe849f 0x1bfa16dc84f0dfd 0x105c37f42f39066) (w 0xc0e40086fe8603 0x1bfa186c8870dfd 0x1dc437f431b8f9a 0x92e12586fe867b))) (q (q (w 0x1bfa1a4c96b0dfd 0x27c437f436591ae 0xebe4bf86fe872f 0x1bfa201c1fd13d5) (w 0x17ac37f441790b2 0x10ae35586fe8853 0x8ba144c2890dfd 0xe437f422f83fa)) (q (w 0xfbe1f786fe8073 0x40201fc03f0dfd 0x27dc37f410183fa 0x82610486fe8863) (w 0x1bfa21bc7bd0dfd 0x7f4147434d869a 0xf601e86fe83fb 0x1bfa147c3df0dfd)))))) (q (q (q (q (q (w 0x107c37f43df9356 0x10f63df86fe883f 0xb620d6c1ad0dfd 0x5f21d8c3b10772) (w 0x8cc4fe417d8ab2 0xee61e487288467 0x111e1d387590fe1 0x1e8a224c3411129)) (q (w 0x3a20ec41d0682 0x10741a088c71406 0xd0406582d8883b 0x32e20e83b3075a) (w 0xc6a1a5c54f0695 0x46c223431b8166 0x111e2cd84d4883b 0x92225c0ad11e1))) (q (q (w 0x5360a68441035e 0xb3c24e843f0e21 0x25843a78531050a 0xe42238210835f) (w 0x25740a681af029e 0xb4c15387f5001e 0x126416485450a92 0xa144b0874f059e)) (q (w 0xadc20482188073 0xb3c16484870072 0x1d3c1a08549050a 0x1274388403992c2) (w 0x53e17483bc829b 0xb620d7c7a90e21 0x74c522421185fe 0xa9e1cf85e483a7)))) (q (q (q (w 0x84215bc43f035d 0x12843cc82cb05d6 0x1d3c1a18545050a 0xa3c15b803912c2) (w 0x267c44782d88073 0x24c414283d30766 0x6e44b0800f009a 0x121c4ac42118072)) (q (w 0x297c1c8814e856f 0xaac15183730592 0x1ec0c042a3809a 0xba401b833901ae) (w 0x2ac29882cb04a6 0x13416d843f0942 0x6e44b0800f0422 0xa1401c844b1262))) (q (q (w 0x1cfc376841c806f 0x1cac373873d0de6 0x11c2ee82550332 0xce416c83910f52) (w 0xadc16d82ff14be 0x3c10882a3009a 0xa1422581b912c2 0x24c4174830f006e)) (q (w 0x53416540478072 0x3c01b804d008e 0xa1401c81b912c2 0x11c0a682ce808f) (w 0x2584007804d006e 0xde01c81b9050a 0x15ba023c91b059d 0x1ee38880370932))))) (q (q (q (q (w 0x6e402383310151 0xb2c155803912c2 0xa1402680370932 0xe416d807b087e) (w 0xe40dc800f050a 0x88c367803792c2 0xc9c1634039835e 0xa24007404785b2)) (q (w 0x23c40b48545008e 0x82424c80b70f56 0x3a026c2850072 0x1ee14280390412) (w 0x11e023832d0341 0x2a614485450679 0x2a4142804700f5 0x1be2023c4990072))) (q (q (w 0x1534477407b844a 0x1b7c236808906ee 0x299a044c6d30daa 0x82424c80a90a8e) (w 0x222055c2850072 0xb2a03dc07b0826 0x3c2a380ab1122 0x126401c82090152)) (q (w 0x202c1654089850a 0xc415b40ab8556 0x2ac388807b055a 0x52428985170bee) (w 0xcd404483f90876 0xe6c1c881a1061e 0xd0c456800f069e 0x134054804707a6)))) (q (q (q (w 0xdc14280390412 0xd0c16c40318932 0x11e3f1834e8073 0x1d543ef885506c1) (w 0x1361e384dd053a 0x1ee2bf85b514b9 0x972044c3c901e5 0xdf425e40a987a2)) (q (w 0xb601689e08157 0xd22079ca250355 0x16820a6c0b303e6 0x5a62bf82730806) (w 0x10b400984b50c6d 0x26fc44d4199885e 0x13941ea82f88343 0x6ae3b5875505ea))) (q (q (w 0xb320d7c37b0695 0x11520dcc2290396 0x16c20e5c45309f2 0x60c37c4211926a) (w 0x5260a486f88307 0x1be2114c01302ed 0xf640f44253936e 0x12e02586f884ab)) (q (w 0x167212ec005123d 0x2b452d42738ed2 0x9141d380da850b 0x5fe0bf86f88513) (w 0xd044a8824711a9 0x3cc3af42478556 0x1f7c3b583a51092 0xe7434586890eae)))))))))) (q (q (q (q (q (w 0x108447b85090746 0xc742ba85550966 0x3ce23384db0abe 0x1be204fc09f0699) (w 0x129c37c42a38952 0xade002870c855b 0x6ba062c45d0189 0x1446e41af8aba)) (q (w 0x3ae2af80ea858f 0xfb2124c5610491 0x15340be42cb88d2 0x74e23481d282fb) (w 0xfa2048c0930121 0x158c02640938a9e 0x53601b814c809b 0xb7a0d8c5590361))) (q (q (w 0x14b41ca42cd8446 0xb6e23983fa85a7 0x6aa16fc55f0709 0x158c01441ab853a) (w 0xba625286f88053 0x1be20f1c1e30df1 0x50c37c41e583ca 0x5060a086f88287)) (q (w 0x1be2175c49f0df1 0x122437c42f58936 0xbfe24786f885f3 0x1be2193c4950df1) (w 0x77c37c41e783ce 0x7760ee86f883bf 0x1be202cc0590df1 0x15437c405f80be)))) (q (q (q (w 0x14e02986f880ab 0x1be2024c0490df1 0x51c37c404f809e 0x5760ae86f8828f) (w 0x1be20a2c1450df1 0x58437c414b8296 0x5ee0bd86f882c3 0x1be20bcc1790df1)) (q (w 0x5b40b541818302 0x5460b6815082d7 0x1c120b6c16d0959 0x3a196c70b006e) (w 0xba42b5433182c2 0xce6174856e866b 0x153418f88b70acd 0xd0e1748864867b))) (q (q (w 0x86a1a4c21f0671 0xa64014434b81ca 0xd8602a87d08053 0x2121c2c05f02fd) (w 0xe4603481e300a6 0x1b2c10d883f0661 0x7940ef8190872b 0x1afc34082de83cb)) (q (w 0x28e18a80a285bf 0x20211bc009046d 0x3a017c085005e 0x1bc2040c0d70836) (w 0x21619981a50dde 0x86412d85470c91 0x1dac3aa80e50436 0x11f416b8697034b))))) (q (q (q (q (w 0x8842ac855106f6 0x1c34374870507b2 0x12f400587208667 0x3b423284db02fa) (w 0x113443c808481db 0xb5c34b87df0ed6 0x2c37a86eb0532 0x15642a880ed07b2)) (q (w 0x119426d84450a06 0x1ec404e40858666 0x247204ec0d30fba 0x3b610d89e91412) (w 0x86a199c05512e9 0x16406b439d82c2 0x6ce0d98704873f 0xc621dec05f01ad))) (q (q (w 0x141b78371141a 0x85218cc341129a 0x2424180818b02d6 0x62e05981f30636) (w 0x3540698059026d 0x52e0a5883887a7 0x232a07cc01501f1 0xbf403b83bf02aa)) (q (w 0x1de26d87df0ed6 0x6041f4c1f903c9 0xc1c50643ed8432 0xf7c48581ba860f) (w 0x6ee1d7856f0166 0x21aa1d7ca6710e5 0x226a0fbc0b903ee 0x1fdc14983bf0c3e)))) (w 0x2d400743f990e6 0x1fdc9470f96 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2040039),(3,216055242866692),(5,16979533911),(11,2804229396311583113222),(12,10537345169),(13,4685981958111478079561),(14,16979828889),(15,98417364869254),(20,8377363106487111451338147499679784),(21,77077913376038260135559344),(22,2619698892536864374823),(23,7674638256168252833927),(24,16175112393),(26,1843241),(27,15369576601),(28,14161658060),(30,125906027847732),(31,140204713123892),(35,14765555878),(36,79723788034088),(37,84121834545192),(38,1022572628441514911766288195663),(39,110510113611816),(40,126035128889807458127020068),(41,79723788017704),(42,84121834528808),(43,13490135173),(44,84122371432488),(46,109957673066583),(47,110511187370024),(48,17114062900),(49,5760432131980570209328342092644369),(50,1044962122512343215),(57,42207877481547381159018757183136473224),(59,124829523547184188841853031),(60,8486515702033475068041),(61,1148557008167469247),(62,7637744768020833730696),(63,16712081633),(64,855771900399468676),(66,60452120723882431667167285),(67,314474552489441284032781615133),(68,314474553374930040517197987869),(69,106389641527145573267013661),(70,14093884491596093415511),(71,3969705529220080230445787062986822741089697828),(72,1017933926738600083),(73,1032480380771010924905849700397),(74,10671595667),(77,309521885637935051961304064025),(78,118208238690457),(79,10268860468),(81,106389641527147772424486943),(82,10537312390),(83,10000425012),(84,14093884494344469569567),(85,38387564200847579160322073),(87,84122639835188),(89,10268876852),(91,10537312308),(92,10000310324),(93,5756068780064155664437),(94,12618036865012607426579),(96,1842020078028251140),(97,8052963399303364421297108674666500),(98,13208377720165559361615),(99,8486470663288422391942),(100,109414159106183),(101,15101255881),(108,110511590154385),(109,1711436585126035516),(110,23576857594774246954082331),(111,140202430685341),(112,812122821726039217393512292420),(114,15503515688),(115,67102393593621030745907342),(116,594280740356652504604717334560),(117,38388006967746293205286953),(118,126458267238590),(119,13758783636),(121,314474553079777633937912307765),(123,1031448572636569773),(124,703177750153868048357413519365),(126,37480722248663321505382449),(128,623988277066311086771828523061),(129,106390084249006641569325085),(131,86441664311034065799340054),(133,10201538613),(134,111225344864159682825822285),(136,1148557009375322301),(137,3969690554303389798429058855267370635759140910),(139,61146779985817827149719797685241200684),(140,1148550411634614491),(149,279805582297442755326731616278),(151,3449191),(158,314474553374930035568724746310),(160,95118829191208),(161,95118829854760),(162,125905692565544),(163,90718635196456),(164,125905154768936),(165,1044961022799028264),(166,13490135092),(167,9298167940976811319452),(168,1026915284114505769),(169,1026915284114505781),(173,126035977494082992298827836),(174,11745419304),(175,126459139006569),(176,11208286248),(177,126458267238534),(178,131956697145449),(179,76775645027646455489609894),(180,5192928284428276736200244093747253),(181,1035923583015108649),(182,8855486620552901754921),(183,15237758272249611034727),(184,127006345150639),(186,38388007003775639510253630),(188,792724804889280552),(189,1044931881714614312),(190,38388007003778938716274776),(191,1044926384022028328),(192,1044931881714384936),(193,1044931881580167208),(195,174830805049374),(196,213858904293420),(197,9298194926836084277289),(198,139650795937950),(199,2576175538829538377219378900549704),(202,7464808182514804135206361469042733),(204,484581366593525060521805494575229732724742),(205,1148557009912316124),(206,7707630123941009637078583111696412),(208,38387896287281850947977286),(209,14020088505353087230043),(210,1022608292601811323062724517928),(211,1022576859644949537476464681022),(212,7727890247903465320234632484626505),(213,1022576860456727882156028387407),(214,14765039668),(215,1693419987123494985),(216,113945944534690003401089053),(217,109959283875929),(218,812120101089506725772310945817),(219,108203214755541699464142895),(220,479138343779727127840355885847298164654111),(221,1121522214719660084),(222,2576168111189302646918382388240409),(224,77078282337941882249027756),(225,13872496543862459400233),(226,9445872513350320750740),(229,631419546256495281921452195974),(230,77078245453459833968918687),(232,131951059410985),(233,13577312601638340780073),(235,13872496543863264813144),(238,97318524297256),(239,132503030849576),(240,14093884489946221633567),(241,97318390079528),(242,132503634845736),(243,132503030603816),(244,38388006967746293205286972),(247,61146779985817827149733313980473409580),(248,188188649182011256154445889540),(249,1466420),(250,279805582297411222429939998742),(251,14429495348),(254,702645114753835061),(260,13154541620),(261,126457259958377),(262,15101288663),(263,97867541938228),(264,53801884954809110020997182),(265,103365100077108),(275,9187564039927511089359),(276,732891937874121980595394609157),(277,8456142878),(278,126941712344346214680379418),(279,860291444220592181),(280,8449613206687204286623),(281,16711950408),(282,10200981545),(283,8560325195776761331845),(287,139101711081605),(291,1139532765945471175),(292,14093884498192760496175),(293,97868213100596),(294,16711950460),(295,103915526193180),(296,139100905906228),(297,16711983144),(298,314474553079777633937241112607),(299,63775190853172831648473113),(300,13134644792563942072388),(302,136903627702419),(304,63473212974270073294717581424647970846),(305,140202699579596),(306,1031445275578392782),(307,12819202207),(309,140200551743647),(313,77380587633869427754893522),(316,1139536614437609678),(322,15100780697),(323,9445881522746920943823),(324,14020088505352818434077),(327,1253428),(331,15503908999),(333,5192920853160968421677524556570796),(336,1153061706769506511),(337,16711753768),(338,2535600816101846907796848086925380),(339,29319882571365127322697757),(340,118210990178457),(342,132506789158952),(344,1144037465621373086),(345,1148557009375387855),(346,1556532),(347,2039910),(349,140204713058509),(353,103366039478324),(354,309520676712101926535529283616),(355,77380661420850671200747726),(357,108203214796074095909134377),(358,314474553374930040517667561497),(360,224306412503116),(361,886442145340542829720847048774),(362,12617809972),(363,13872496542763149090889),(365,2535581005434330242940914612355140),(366,7708187196958725059795520710180941),(367,129359748680723983330164806),(369,703177750449056501326776868884),(371,1044947826982305928),(372,136905372803112),(373,136904835899432),(374,8855513638850856026253),(375,14094540948),(377,97868145918004),(378,132506789388328),(379,299616552525263439123412410385),(380,128108608659496),(381,968384434159108228),(382,115465624213973144286584926),(383,132506789404712),(384,9298019298545446846516),(385,139100905914420),(386,14020097521899533074492),(387,1035950523265114279),(389,1153061709319626942),(390,1433652),(393,1040449725516628100),(396,140204444410056),(397,12617719860),(402,9408960996509063200903),(403,128108608430120),(405,1148557009375445212),(406,10268475464),(407,7261949461331324320545016308752457),(408,91819019894824),(409,10268745768),(410,140754200436776),(412,16712081448),(414,20771641897886637287967715372755460104),(417,136905372737576),(419,126035128867289459990233148),(420,136905371328537),(421,15503704104),(422,1212468),(426,105015374389413),(432,747681659978039336),(433,240188780772721991279255486486),(434,118210989957172),(435,103366958002694580072947734),(436,12618009843414641926169),(437,846786653651258483701306351623),(447,1085495067304075400),(450,8560194564996805632040),(451,9445881515601102069975),(454,1022574140041488767624826994738),(455,9408924968812025708745),(456,7674624745369370665000),(457,1359935),(458,137451705237544),(459,990907379896852532),(460,1148557009375166637),(462,12751790120),(463,87971199066152),(466,1711436585125765173),(469,1022608598670405184976264560727),(471,118209446559876),(472,14832746653),(474,14020097521898996146268),(476,1022576860013929463193937829926),(478,110511657263144),(481,138555176222816),(487,14765236371),(489,8264852999535179497512),(494,1556627),(495,11007107124),(498,1040455223410417817),(500,132503165083688),(502,1085495064686297128),(503,17046904884),(507,15385147571205036466236),(508,7932671970977103257662),(509,139102650605702),(510,9371954918371362455710),(511,136902686973977),(521,126458199482487),(523,1359924),(527,138546787024920),(532,17046863924),(533,1148501473702084631),(536,137454121795636),(537,13208332683068834390054),(539,12617670708),(542,10000318516),(548,140202162643145),(576,1080990367828746281),(578,37783396443447944108728380),(582,13134545706772720951337),(587,16712081637),(593,16712081609),(604,37783101318059662709833774),(607,107599010100150317097787465),(619,633901471333153050184327233708),(624,933445177517486532621052477519),(625,7748791630851748451635522859499567),(627,38387490413869084560539692),(629,38085258954455229361668140),(639,9372026958370261155984),(640,1144045712428294318),(654,9445818463007429484711),(656,131956832010345),(669,3449189),(670,124826092412252981700476978),(707,17114218668),(722,1085491219885859022),(728,38387564200851427920691238),(744,139104932921569),(752,106390084249006641569308697),(755,12752109740),(759,3547445),(760,103366958043230825345597513),(764,103668635803040358059900936),(765,17281748995341499459303909360840900616),(767,3350811),(768,3416349),(769,3547421),(772,3991994021096221501348298409755340450944057367),(776,13356122247),(779,217707194990636),(780,3320765255823988736044),(787,14020088509750529458235),(790,3350847),(792,3320765255824928448516),(800,3449161),(801,85768416796697),(802,3514697),(806,140202833862860),(811,103670075013913113367658534),(812,3514711),(813,14020088513050473963580),(814,77380144857964065217847501),(815,1153061709319733421),(816,1139543212782469326),(821,3514721),(825,3416421),(826,3481959),(827,3481957),(830,103367843513964111937658905),(831,905311496569036933),(834,1148557009912430812),(838,14094073925),(839,3481969),(840,38388007003775639376035900),(841,140202162667679),(845,2454463750954141690464541191045137),(846,38388006895680449608409117),(859,1080989268317249641),(869,1859774),(891,2535581005434293326934769056317472),(894,314474553264218049226603929629),(897,1116976830227611700),(920,1080990369707925609),(923,139653412757623),(930,123159664599129),(938,3383639),(939,3416445),(949,3383679),(951,123709488226505),(956,16980582496),(957,108203214782563847118823494),(960,141304358969468),(961,141303955308668),(963,1148557009912299708),(965,14130642861308324216864),(966,84121767116830),(968,2292184664666116030829683314130976),(969,17114120351),(970,17114218655),(971,128101158518824),(974,1148515767353024535),(976,14765711508),(980,16711983305),(983,141303956250748),(985,314474553079800153585719427120),(988,15200554017583478210592),(1001,124826276857169123925016663),(1003,17114325164),(1004,88521223381088),(1006,10738671749),(1007,3383655),(1014,106389641527147772021833753),(1018,10268876934),(1019,1818839),(1021,2109610786955935926285395525107720),(1022,2109610787560398836092710112460808),(1025,14020592917858611003452),(1027,2535603292888472296343975930331168),(1028,2535603292888472287334577115463712),(1033,137454121795771),(1035,2535588435190149223542019976560672),(1036,126035128867289459990429732),(1037,9445818464106941382829),(1039,77078319244940828349309135),(1047,129661131472797063147208772),(1050,314466089824209518745889587232),(1051,1153061709319880894),(1054,240188780625143531241661005846),(1057,87421711753364),(1060,14020088513050473570349),(1061,279805582297442758076450619465),(1062,85770296074293),(1067,1022571721747150195846537592854),(1069,1035953272043544681),(1072,14093884496544566927454),(1073,106390158035981287140098077),(1074,136905372795105),(1076,1044962122512515238),(1077,11007066164),(1078,17114800353),(1079,3121509),(1080,14430027923),(1081,1761478),(1082,16643334169),(1083,886400735498763035596462563366),(1085,88521356574736),(1094,108203214782563847118823462),(1097,10201538601),(1101,13208440776058035019846),(1103,14020097521898996146236),(1107,122609975935006),(1108,309521584181328974942577557572),(1116,1720513054888607838),(1121,707149264069992584),(1123,118211594494087),(1128,140204444623049),(1138,53198639737299335484866695),(1139,14161526950),(1142,2535600813381616266737337235669021),(1145,12986944728737324933137),(1147,2576175539736601708340871393149008),(1148,16980582625),(1156,97866803740807),(1157,116008745599108),(1160,299617157098894243277373513760),(1162,16980582641),(1163,14430027942),(1164,111225344855152483302244369),(1172,38388007003775089955758153),(1173,140204444623077),(1175,14765711556),(1179,107598678099293235598630948),(1180,14765670533),(1181,53199193144132843315757192),(1183,120959769223301),(1185,9445881521099398504670),(1186,14430126287),(1187,139102650605716),(1192,139102650998985),(1193,139102315061401),(1197,16846143703),(1204,314470019017617729175188652064),(1206,120960708747417),(1207,9150634525732254580777),(1209,125908847091913),(1211,1360019),(1216,1148557009375502556),(1217,17114833145),(1218,17114800369),(1223,14429528199),(1225,2535600813381616266737337235660829),(1231,123709689569481),(1233,1153061709319880876),(1234,106389051217824415410806801),(1235,107599010140683813456879657),(1236,1144052860529279200),(1241,1148557009375518910),(1244,14093884498193632993367),(1246,484581366593525060521805575663115454234660),(1249,125908712800453),(1261,130857454854310),(1265,14899929235),(1270,111225344864159682556985361),(1271,120959769190533),(1273,103367843446410118131081241),(1274,963883583378350217),(1279,10268860552),(1282,14899929254),(1284,118211594215559),(1287,34156250045217882449068076),(1289,2292184663456931943283924251574304),(1290,8412706204991989809284),(1293,14093884496543895789647),(1295,14093884498193834369118),(1300,111225344837124888237309997),(1301,14093884494344268259387),(1307,88521223381022),(1308,123705863905308),(1316,108203546837467422882717769),(1319,162184005533772),(1323,123705729687700),(1327,16980353230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742942,get4 s2742942 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742942 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x141a0898f018d 0x100e0728360818f 0x25dc10b81c702d5 0xd540c041c783f6) (w 0x6421aac21b0432 0x1f5c0fc821b02ba 0x7ec19844098b0e 0x106e3ca879303f7)) (q (w 0x105a20ec14910d5 0x3944ed442d81ca 0x21a2217c2ff09da 0x3a21dc0e505f2) (w 0x124472443f814e 0x5fa220c1e300d6 0x584027817f86aa 0x4e609c8178888f))) (q (q (w 0x278a0bdc14102f5 0xd840078871060e 0x110a183c04b00aa 0x270c26382f50292) (w 0xd86241865c8293 0x13b4015881b0381 0x12c02a800e8057 0xd540a183308097)) (q (w 0x5060a082d480ab 0xd3420b80af0661 0x1240bc409f813e 0x58420b40af82c2) (w 0x50612881408383 0x28a2035c06b00f9 0xe2c1c64197832e 0x1b403882d884a3)))) (q (q (q (w 0x21da017c02f0106 0x4cc1de406d82aa 0x7cc0a0858680e3 0x15dc1d486308107) (w 0x78c03542d5818a 0xd561f18a0480d7 0x21a40e5803302fd 0xce072842305f2)) (q (w 0x9a43eb81e502f5 0xbfc0f980e5042a 0x8740e4816a82f7 0x3262a480c90b82) (w 0x5ae453811d0d9d 0x3261b780c906e5 0x189a040c7dd0101 0xd8416c41c9847a))) (q (q (w 0x46627685cd0232 0x3a0e5c9ff05f5 0xdb2024c04900a6 0xd044a88263048e) (w 0x3c02782c880a7 0x8241d8814f05f6 0xa041a08365069e 0x454074404f85b2)) (q (w 0x27c4c780d70aa2 0x1c4a04fc6cf02c6 0x3a42a685510106 0xefc453809f023a) (w 0x20e2d387090fee 0x17c02b81cb06e1 0x13c08580e98682 0x112402985dd070e))))) (q (q (q (q (w 0x1c3a027c5650106 0x10f41a640538366 0xd2c04f40838382 0xaec11183e3077e) (w 0xfac16c83b700f6 0xae438987f707e2 0x25dc18940838106 0x42c02780e50666)) (q (w 0x27e3fb83e30682 0x2b4077890902c5 0xfac16c810b085e 0x27c15c87f707e2) (w 0x1b94105899281df 0xae43fb83bf085e 0x3bc1c0809f0106 0x1c243fb85a7114e))) (q (q (w 0xbba041c7f707c6 0x13a04fc3410166 0x1fdc04183e3085a 0x10c42db82b4809f) (w 0x13c0a4817b084a 0xfc41f582d90682 0x884027c0830fee 0x20c04f88928107)) (q (w 0x1fdc1f883eb05b2 0x3a4382404f809e 0xdfa041c04f0216 0x20a04fc2ad00be) (w 0x46c37440838442 0xbec43940ef8dca 0x46e1b282810412 0x20c08d804f0e09)))) (q (q (q (w 0x1fdc1f883eb05b2 0x20e4bb804a809f 0x46e17f80e507da 0x18620a4c2f502a5) (w 0x168a0a7c4e703c2 0xe4c1fc417b8a86 0xd04504828b0dae 0xa420e5c0050db2)) (q (w 0x19820e5c1cb04a6 0xacc342819b07d6 0x5a4268822e83c3 0x66c3c385c304c6) (w 0x5a60f080050d0a 0x24616c84250121 0x58c4a2895112e6 0x7861a081fd0176))) (q (q (w 0x82606b810901d9 0x179a10ac2eb0ad5 0xfcc118421d84ce 0x1e8449c81e08447) (w 0x16920f0c0050682 0x256c1634231841a 0x172c1f184190542 0x19ec35c82fc848f)) (q (w 0x1400681c684c7 0x25cc1408090801b 0x7f405d8163128a 0xd0449787a11272) (w 0x89c1184091800a 0x172c1f182470832 0x105402580d68177 0x1fdc3d0856d0142)))))) (q (q (q (q (q (w 0x7f60c6822e838f 0x1b3a09ac135073d 0xb9407e42278692 0x1e4450989690afa) (w 0xc741c181bd023a 0x88c29087050dd2 0xefc1cd842712e6 0x3f6387870d09b6)) (q (w 0x21cc149882f05bd 0x9dc1df831d0706 0x6f6385845d0e12 0x3f40de88c70e09) (w 0x1c24367870f0e1a 0xd0449787f7000a 0xe6c0f083fb0736 0x24ea07ec589044e))) (q (q (w 0x169c4d441e183ba 0x3ce07986d6845f 0x3f611380fd045d 0x3a016c1b70059) (w 0x24e404883cf064a 0xe6c38a83410fee 0x286a07ec71101fa 0x9920dbc3110f16)) (q (w 0x1c42113c3db07c2 0x8c607e822f849a 0x22343d983a50059 0x1c2c22e84b30342) (w 0x1d5c097884904a6 0xefc50f86b90d76 0x136c11885750fee 0x1c54386870f0abe)))) (q (q (q (w 0x3f438880bb000a 0x89c3fb402d8736 0x32c2e8800502da 0x1c2a065c4010786) (w 0x1fdc1df822701d6 0x1438680bb0e2a 0x1c44016870f0196 0x1c4403f839b01fa)) (q (w 0x67c0a9402d81fa 0x12c10440bb8302 0x260c14880a10562 0x24bc3d089390546) (w 0xe9c38983410fee 0x94c38480050736 0x1b92065c02d0e22 0xb41cd80cb12da))) (q (q (w 0x168c0fe80ec8197 0x88c21a82790b02 0x142b7891502da 0x25140b4892f0fee) (w 0x24e400788730556 0x3ae3d080a10682 0xe6c37283a70e26 0x32c01687110e12)) (q (w 0x32e016839b12da 0x32c01a839b038d 0x45a016c02d0e22 0x83416c40cb8346) (w 0xa1c52f40fd8ede 0x284025411784e6 0x1a4c2a080c882a7 0x5e2064c3f504e2))))) (q (q (q (q (w 0x13fc15780d5003e 0x86c10c89170096 0xf9409a835512ee 0xf1425c401f81ca) (w 0x246405181d30816 0x11a408f81db0646 0x67e129871082d3 0xeec3fb81bd069d)) (q (w 0x1fb403b8662837b 0x190a0e9c55f08ce 0xd0420081d3037a 0x67c2c4856d0f06) (w 0x1c4415b8711005a 0x100438889a90e1e 0x2d40e5834e837b 0x1b6c4a383fb0776))) (q (q (w 0x297a0e5c3410e22 0x72c04881d3928a 0x6f437087110682 0x1b7c10a80f28123) (w 0x1b6c37080910bb2 0x1c4400281bd0db2 0xd0408b40918802 0x170c10a80f38afe)) (q (w 0x32a08bc0910e22 0x19cc3ab868f097e 0x1994334823d0486 0xc741c187ed0dee) (w 0x1fda065c4b30842 0x148438580cb02d6 0x32e002870d0e26 0x5ae23384730e5d)))) (q (q (q (w 0xb40cf85a70195 0x1c3c08b80910e22 0x24638282350d9e 0x32e04887790e21) (w 0x136c2af81a911ed 0x1c5438684b3076a 0x94c08bc16b0e16 0x1c3c1e18555000a)) (q (w 0x5ac436870882d7 0x1c4401680910196 0xecc16c40cb8e0a 0x67e1f0822702d7) (w 0x1b520d4c21f0195 0x32c04881a9006a 0x7f4269817a8123 0x184452f818d0562))) (q (q (w 0x35c43989450212 0x254c07681630fee 0x12c12980050682 0x26a4388809104ba) (w 0x32e38883190e22 0x15b40e384110fed 0x32e04887110196 0x17644a981d301d5)) (q (w 0x272075c3410ada 0x1644122884d1472 0x93435485550aea 0x14386855f00ee) (w 0x27600284810e2a 0x3aa0cfc19f0fed 0x1c4404880cb013a 0x1c4418c870f005a))))))) (q (q (q (q (q (q (w 0x8d438882a30123 0x1b140e889ec813b 0x15f435e814e8197 0x226c0d086750af6) (w 0x102c18782c90526 0x36437483d10146 0x43413b80cb00b6 0x19c4344848d032a)) (q (w 0x23e438480770cc6 0x1c3c26d855f08d2 0xaa408a84210aae 0xadc38a87a90e16) (w 0x63c38440a38546 0x1c2c05187130466 0x1c3c1ac87150f52 0x1c4a051c2b70572))) (q (q (w 0x1b12075c78101e6 0x36c42681690262 0x2064332868b0392 0x12cc2ab813b08d2) (w 0x1c244d386770d62 0x324154886d0dd2 0x28c01b870b01d6 0xa8c002870f056e)) (q (w 0x1de2af80768147 0x1c4404880a30139 0x1c4419c802d805a 0x31c1044091846a) (w 0x285204ec0050fee 0x251400482b107fa 0x141a081630fee 0x276200809d092e)))) (q (q (q (w 0x261404e807f0e11 0x1c4401680910946 0x1f7c036816e805b 0x138c089406d89b6) (w 0x1a2435e865b074a 0xf5433a86a90ce2 0x2924210806d0712 0x12cc2ba85550156)) (q (w 0x1fe1bc83aa80db 0x13602683150f71 0x108c07282f908a5 0x27605680d08123) (w 0x1992051c04b019d 0xc74203884b07ee 0x31e0e683bf0157 0x32614c846f0ff9))) (q (q (w 0x28a04ec0590139 0x2b4051c127012a 0x10c18f80c8819f 0x1ce13680728087) (w 0xcda064c0ad01a9 0x50c03e8025051a 0x960f1839100d2 0xcac2dc84f314bd)) (q (w 0x642034c5c50afe 0x260432f84251026 0x20dc52f803909ea 0x17142bf89b30616) (w 0x44452f40398576 0xe43eb807b0732 0x54c06b403980d2 0x1ee0968a5700d3))))) (q (q (q (q (w 0x155412283a71011 0x1c3400d870480fb 0x1c54002801b8e1e 0x1c24388802d0e0e) (w 0x3ce00d870881d7 0x1c52088c711000a 0x260c38841138036 0x1f7c165412781d6)) (q (w 0xf1c33184b904a6 0x103c29985790e16 0x205c16286f70156 0x155412283a700fa) (w 0xa6418e83750e26 0x2ae016870680fb 0x2ac15b856300f9 0x31a03ec711024e))) (q (q (w 0x155412283a70a86 0x45407787130f2a 0x3ac00282b700fa 0x49c38880ab06ea) (w 0x1c2438286e50e1e 0x31e4c1871280fb 0x1c42075c3ff0e21 0x23c43041278546)) (q (w 0x19dc06282cb011a 0x187431087df0ed6 0x23621084690ac6 0x65415380f903e1) (w 0x1a3c24682cb021a 0xa743018673025e 0x1ae435d86bd053e 0x7b443081a10d82)))) (q (q (q (w 0x11a42b182070a6e 0x4ec046842109b6 0x8a2046c3c90aae 0x26f4318850702ae) (w 0x218c206848d126e 0x183c33186710116 0xf2423487d3009a 0x13609d84210aae)) (q (w 0x85c205839b02f5 0x16c41dc825b0cc6 0xf2423481730a0e 0x1dac17e408b8962) (w 0x37407a408f8fbe 0x36420283150dd2 0x5dc065850d02ae 0x22c047860f0d12))) (q (q (w 0x24dc0cc827d002a 0x98c3008673091a 0xf2423480030002 0x4ec210855709b6) (w 0x8ec02682410472 0x615c870f011a 0xe1e48469011d 0x62412f81570b61)) (q (w 0x9fc06c86330dd2 0x1a24246810d0196 0x90400080030ce2 0xf24234808d0476) (w 0x615c870f09b6 0xdaa001c3c9011d 0x564374833b0cae 0x5c06c8353053e)))))) (q (q (q (q (q (w 0x123408680cb04ee 0x26400186710d12 0x1c2c3678001012e 0x11a43d483c909b6) (w 0x1c3c38a87130ac6 0x3ac15182b9056e 0x638880c70e22 0x3bc36780d90d89)) (q (w 0x1f400081210246 0x21bc14440018156 0x1ea438584b3134e 0x1c4438782b70546) (w 0x1c24372800100fa 0x45c03687148003 0x15bc129886d0f2e 0x1438685630aaa))) (q (q (w 0x1c1429080038e22 0x1c44055824d000a 0x56000870f006a 0x1ec3cb82550dd1) (w 0x15bc20088f90786 0x21b438a80350e22 0x1c3c15b802d0e0e 0x1b3c47c83c3048a)) (q (w 0x400a87110802 0x5401a8126802b 0x1c22000c6e50002 0x31c38380050226) (w 0x1c44151802d0e22 0xcba00bc21f002b 0x18f44d187550fbe 0x712026c299036a)))) (q (q (q (w 0xefc02686cf015a 0x1e0c1dd819b0cbe 0x1c4c089831d06ea 0x1c24382801b0e1a) (w 0x1c1c00080050902 0x5600a802d0e22 0x1b3c056890b12a5 0x54389823f002e)) (q (w 0x73a00ac70f0002 0x7740f0802f05da 0x4a413580e70322 0x5e094844100de) (w 0x6e03380250201 0x38419f8013000d 0xa432085f10c0e 0x9c33186670eaa))) (q (q (w 0x119c14c87fd081a 0x210a003c375063a 0x24fc4854013815a 0x52013c0ad06a2) (w 0x4440554015845e 0x283a017c7110546 0x215c1018201045a 0x190431e81250bf6)) (q (w 0xa641bc80410582 0x304008841a809b 0x61c0718849009a 0x18b42ff80bd05a6) (w 0xb443ab87550fbe 0xb041d1863f0c7a 0x3c409280410ff6 0x9c41bc80150002))))) (q (q (q (q (w 0x29400d40118532 0x6e02481610662 0x239c00b80a506a1 0x12406f82710036) (w 0x3ec0f04017812a 0x1ac08780e70322 0x12400b83b100ea 0x25400886c510f6)) (q (w 0x148438286e904e2 0x162407880050226 0x400a802f056e 0xf1c1e083bf0e22) (w 0x1c12008c0ab0796 0x4aa008c011063a 0x2d40124007800e 0x25402484090836))) (q (q (w 0x47409286e90d8a 0x44c3828007022a 0x2ac15b8011000a 0x1c4415187110002) (w 0x1fea003c70f0e12 0x1a008c3a3062e 0x28c3744007843e 0x1c241e586cf015a)) (q (w 0x4003802d0e0e 0xe6c19d884a802f 0xb6c13b835706a6 0x2b4129870b0842) (w 0x1c1415b82990d9e 0x5438380010e22 0x5c01680070e12 0xb4384870700ba)))) (q (q (q (w 0x10a00bc7110546 0x1c367401b823e 0xbe42186e8804b 0xf2c00c801b0d89) (w 0x2b43828375005e 0x1c1c00082b7004a 0x1c4400b802d0e12 0x206434589188037)) (q (w 0x4ec36281d10736 0xcb400c80270966 0x1c4415b84690d9e 0x1c38480150002) (w 0x1c3c00d82b9002e 0x1c1c0018014800f 0x1c2908705005a 0x1b3a001c711000a))) (q (q (w 0x40038003050a 0x401a80068003 0x1c3c0038035024e 0xe1e681b68003) (w 0x4003c7af0669 0xcd400040158e22 0x15410e40178e22 0x1240f3818300e6)) (q (w 0x1b9404a86c510f6 0xe54365814a8033 0x69c45c870b04b6 0x1ff433184610ed6) (w 0x104092831f11e6 0xa642b183c906f2 0x200a00dc0050e1a 0x13640dc851f0486)))))))) (q (q (q (q (q (q (q (w 0x1afc4dc82490152 0xc3c18b87570cc6 0x20f432987550cb2 0x1ba405f811d0cfa) (w 0x6c362801903ce 0x4174802d0532 0x1438685630aaa 0xf242ba809b0e22)) (q (w 0x1c2405583790e2a 0x6415187048033 0x438880170b92 0x41748865002a) (w 0xde438440158e22 0x5610f8014802f 0x6638883390001 0x1b3a009c0130dc9))) (q (q (w 0xf740404015802a 0x1bf4043825b022a 0x5448a87130026 0xf2415b85630002) (w 0xb438387110e2a 0x4c402186c48027 0x1b9405680d3022a 0x5448a87130d3a)) (q (w 0x1c541e480130dd2 0x1c1c0008711056e 0x2009c019005a 0x4e3888013130a) (w 0x1c4400ac4a30e09 0x2009c0130002 0x6e38887090686 0x6a012c0350e11)))) (q (q (q (w 0x4e0098709006a 0x438883750029 0x94009802d0e0e 0xe0438440018032) (w 0x5623e870e8027 0x1c2407282ff00fd 0x13c38340198e1a 0xb8406d401b8e2a)) (q (w 0x9618b83a3057a 0x5aa013c10b0001 0xc41c7881f075a 0xea4171402d855a) (w 0xae0158942805f 0x1c3c020c11b004d 0x9a024c70d0087 0x1c1c0248503003e))) (q (q (w 0xaa00fc7090e1a 0x2015c32907ce 0x1ec374404982ca 0x3940bf404d804e) (w 0x21402ac32700be 0x1c24000804d020a 0x10e021801f004e 0x30a024c0410091)) (q (w 0xa541eb82a504f6 0xe94284861709d6 0x1a7c3ab87550d1e 0x7540ec86990d2e) (w 0x12cc190869b0ace 0x1c4c36281b30e0a 0x154409a80550e16 0x1c3c024804d0aba))))) (q (q (q (q (w 0x10c000800b0082 0x106013801f0e12 0xc244fa80650301 0x394048843b02ce) (w 0x462024c42305f2 0x122015c5cd0056 0xac38a40498066 0x1a4069402b85f2)) (q (w 0xac024405d804e 0x10401b87090086 0xae013801f06b2 0xb604f864d0059) (w 0x352015c02b0e19 0x10614b87f50806 0x1b1408a809d01dd 0x1ba41e582f71222))) (q (q (w 0xcc3c9870f0d6e 0x1c5438280e5085e 0xac1ac80270aa2 0x154000855d088a) (w 0xce000801b004e 0x4382811b0029 0x17c0bf4015804e 0x1a5c2b3845b002a)) (q (w 0x15642a880e5034a 0xcc1e4800106ee 0x5601384450056 0x9c00a80410e0d) (w 0x16419e86c4802b 0xce01380010076 0xf2c4d288c30d89 0x9c05680cf0dd2)))) (q (q (q (w 0x1822020c00106f6 0x16442f883670a66 0x21341d38025090a 0xa6401980410dca) (w 0x1d5c1bd80150e1a 0x1a5c3ef87550d32 0xb5c350866b0c8a 0x9a012c0010aa2)) (q (w 0x4e410340338106 0x9a404b84ab03ca 0x9c10d80d502fe 0x5400085510aca) (w 0x554019821903d6 0x1a8c2f784270866 0x154416b86970fbe 0xd1434640338002))) (q (q (w 0xec02580cd057e 0xc84070403b804e 0xbd407b870f04ee 0x8640bf81790a8e) (w 0xccc0a280a10662 0x1c2c01d840901aa 0x1743ec884d0066 0x9438481350d8a)) (q (w 0xdec16b86a10c8a 0x82c38a87050532 0x104c01385510e1a 0x2c3898001002a) (w 0x15c0fd40258002 0x1b92019c7930f2a 0xddc1e588ed0192 0x454000800b0e26)))))) (q (q (q (q (q (w 0xb5201dc02701ae 0x1f7c32d80db027e 0x1a6434b875700a2 0x42a885671152) (w 0x1022020c4b30842 0x15dc1d486190326 0x12cc32d83a501b6 0x10e01382b9065a)) (q (w 0x18c01782510c61 0x24dc0ff8205027e 0x1abc301853b04b2 0x137c02186b30d52) (w 0x10842a880c50ef6 0x213425981150e1a 0x17c06b803b0fb2 0xdc0af82b9065a))) (q (q (w 0x40058713002a 0xcc40234049804e 0x28405882770736 0x1d5c0ad834701b6) (w 0x7ba023c4b3004e 0x10c2bb8185020e 0x1c3432d83a501b6 0x400a803702be)) (q (w 0x12cc02f80d7022a 0x10e01382b9065a 0x14f401785770c61 0x24dc0ff8205027e) (w 0x1abc301853b04b2 0xd7402186b30d52 0x314024835f06b6 0x11c302867b0d16)))) (q (q (q (w 0x1c3c36284b30082 0xb409a8a39109a 0x1ba401d87090fb2 0x35c21081150066) (w 0x1c54389815f065a 0x5420985510e1a 0xdc15c80010016 0x1c1c013802500be)) (q (w 0xb600a870c804b 0xbe00089290e09 0xe840d58a4f0051 0xf6409e86910d2e) (w 0x28e414c837b05ae 0x42a88705009a 0x9c02e8133109a 0xb401787090416))) (q (q (w 0xa60128001002a 0x57c372803b146d 0x41bb83c9010e 0x45402f8037002a) (w 0xe12016c02700ba 0x35405083310176 0x7a438782ad046e 0xae4026832d07b2)) (q (w 0x2134015805f006e 0x94016870900e2 0x1c4c0138029002a 0x9638380010016) (w 0xa601280e9004d 0x2ba015c0770d2d 0xa4409b81dd0872 0xac41a780ad04ea))))) (q (q (q (q (w 0xff406a817f03f2 0xc1c0b086110212 0x1fdc4398333128a 0xd0402e816301da) (w 0x402780150802 0x522016c025004e 0xe740bc817f031a 0x4027800902c2)) (q (w 0xfa410c4009804a 0x540b181610012 0x1e40254009804a 0xbe0128027002a) (w 0x1c2401781050011 0x159a004c029005a 0x24029870f0056 0x5402787370aa2))) (q (q (w 0x941ac801f0002 0x1c22004c029005a 0x1e3200fc029005a 0xb4013801f005e) (w 0xd6400d80090052 0x278a004c0250002 0x1cc4007851b082a 0x1404141802105e2)) (q (w 0x35417382cf02ba 0x111c4cf80d702fe 0x13c00a805f01fa 0x94013820d08b6) (w 0x67c42d401b8002 0x400f820d0036 0x8840048025002a 0x16c06840018002)))) (q (q (q (w 0x2609880ad0e0a 0x6ea00ac001051d 0x10fa00dc001006e 0x7cc0e0841d007a) (w 0x54367401f8002 0x84112801e8043 0x3600683ae804b 0x94388402783ee)) (q (w 0x40f98026804b 0x24543d480f2804f 0x9c38388f9000a 0xa60128713003e) (w 0xa4000803f0e29 0xfba014c0250e26 0x1dac130402b8002 0x14ac33180bf100e))) (q (q (w 0xb1400885e106c6 0x15d41e488350006 0xe1d381210532 0x182008c7a90049) (w 0x44382402d8002 0x9400d86ce805f 0x40f9800c8067 0x7c0f9803d0e0e)) (q (w 0xd32006c001004a 0x158c00186e5016e 0x1c3438a846f008a 0xa4018892b0e0a) (w 0xde4012801f000a 0xa60008033001a 0x7d437440318e1e 0x1c34089842b005a))))))) (q (q (q (q (q (q (w 0xbc0188001000a 0xcc00680290022 0xd438480250036 0x4107400d803e) (w 0x6e00082128023 0x29a00fc001016d 0x405c40258002 0xbe00081f28053)) (q (w 0x93a018c0010e05 0x417940338002 0xee0008300806f 0xc3201ec0010605) (w 0x4125403f8002 0x10e00082b48083 0xe5a023c0010585 0x421440498002))) (q (q (w 0x136000822a8097 0x10da028c0010861 0x41a640538002 0x15e000819c80ab) (w 0x107a02cc00107bd 0x4044405b8002 0x17e00080b280bb 0x51a030c0010359)) (q (w 0x40a640638002 0x19e000831a80cb 0x62a034c0010281 0x40e0406b8002) (w 0x14c023800e8003 0xa40318010808f 0x58401e804680db 0x1a4133821b02ba)))) (q (q (q (w 0x9402a4047805e 0xbc000806d001e 0x444987108003 0x6a012c5a70056) (w 0x14c007802900c6 0x26a419c8024801f 0x9c000401b8b4e 0x963838025004f)) (q (w 0xf4a014c00b00b5 0x1b74018801d008e 0x76012805b0052 0xa6017803f0081) (w 0xc649480650e09 0xc438680e50431 0x1b72018c6cf005e 0x9400e8031002a))) (q (q (w 0x760058712802b 0x5740b0803d001d 0x1cf4007c02f0432 0x135a018c025003a) (w 0x7c020803703be 0x5f415686e509b2 0x24a422f8705059a 0x1c2c01785890792)) (q (w 0x77c14d403d801a 0x1b9400f8041006e 0x6417f86630bc2 0x5c1e4803d0e1a) (w 0x340178589004a 0x16242eb80150e1e 0x6638885a70062 0x64003800f0e71))))) (q (q (q (q (w 0x162400d8018800f 0x743884007800e 0x3fc030400f804a 0x147447340198cfe) (w 0x27bc024896f0962 0x5440b883050046 0x16401b80410472 0x15c1cd802f00ce)) (q (w 0x96c0df86e50eae 0x5d402e817d0d32 0x1d1423c81c300be 0x1c2c388870f0d9e) (w 0x1c1e4856106b2 0x3c2c485d7004a 0x1c43a800d0b4e 0x7601b81508037))) (q (q (w 0x6c38789150e25 0xc62d3802a8047 0xc372801f0095 0x5c2518705008a) (w 0x1c3423180310d9e 0x169c011870b0e1e 0x1400380250ac2 0x17e2001c00d0036)) (q (w 0x243624007812e 0x1b9417b86cf063a 0x18640d88261032e 0x227c0d18a2b05ba) (w 0x1dac335868f037e 0x13840ba817d0eae 0x1a6434b86a10d3e 0xf242b081d708e2)))) (q (q (q (w 0x2625985530aea 0x27ca00dc00d0e15 0x186413080930a72 0x227c0d18a2b05ba) (w 0x1d543b5866b037e 0x13840ba817d0eae 0x11c434c86970d42 0x15d41e4856103ae)) (q (w 0x7e38884b30aa6 0x9400a80170036 0x1b7200ac00f0006 0x22011c5a70056) (w 0x2600d802306ee 0x7c00682250e65 0x9400a8009002e 0x842004c00f0006))) (q (q (w 0x6c017804304b6 0x94002870d0792 0xe38480090006 0x2004c2250001) (w 0x42001c003006a 0x1b3a007c00d003a 0xc38a401180ce 0x1ac00c800e802b)) (q (w 0x128c39f400f80ce 0x1cec39180210012 0x89401040178006 0x234438840198002) (w 0x1c1400b80190e1e 0xcc1378216802f 0x4601780f10022 0xf2c00881030dc9)))))) (q (q (q (w 0x16c350866b009a 0x1c24383800b035e 0x1c2c00a804f0026 0x2e0068003002e) (w 0x5400589850e21 0x4601387108017 0xa6401d800706d1 0x1ba4386804301de)) (q (w 0x141be8045005e 0x1c24017879d0002 0x1c1c3888029005a 0x2c00480390022) (w 0xd43878017002a 0x17c00740078002 0x82004c001005e 0x1c1a005c00110ea))) (q (q (w 0x5b2007c00b004e 0x1c281856f0012 0x340058983000a 0x95c02840018002) (w 0xe9c13885b30dd2 0xa42b686e50086 0x143868563084a 0x260c389800f0e12)) (q (w 0x1c5400086cf0016 0x2a000c00d0006 0xc000871510da 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h64 h75 h91 h96 h106 h108 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have good : Claims4 f s2742942 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u28 Z1291 28),Z2435,Z3452⟩,⟨Z403,(R u106 Z1749 106),Z2666,Z3791⟩,⟨Z719,(R u101 Z1986 101),(R Z2858 u117 117),Z4041⟩,⟨(R Z1040 u92 92),Z2240,(R u121 Z3137 121),(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z70 65),(R u28 Z1409 28),(R u57 Z2490 57),Z3568⟩,⟨(R u106 Z489 106),(R Z1787 u33 33),Z2689,Z3863⟩,⟨Z790,Z2030,Z2909,Z4112⟩,⟨(R u85 Z1104 85),Z2339,(R Z3207 u122 122),(R u85 Z1104 85)⟩⟩,⟨⟨Z159,Z1517,(R Z2592 u122 122),Z3654⟩,⟨Z521,Z1843,Z2771,Z3886⟩,⟨Z920,(R u121 (R u106 Z2093 106) 121),(R u121 Z2940 121),Z920⟩,⟨(R u85 Z1156 85),Z2383,(R Z3263 u123 123),(R u85 Z1156 85)⟩⟩,⟨⟨Z190,(R (R Z1574 u27 27) u32 32),Z2650,Z3756⟩,⟨Z625,(R u37 Z1911 37),Z2814,Z3939⟩,⟨(R u91 Z970 91),Z2191,(R u57 Z3011 57),(R u91 Z970 91)⟩,⟨Z1218,Z2413,Z3318,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1331,(R Z2458 u64 64),Z3501⟩,⟨(R u1 Z408 1),Z1754,Z2677,Z3826⟩,⟨Z760,(R u101 Z1996 101),(R Z2880 u64 64),(R (R Z4070 u32 32) u96 96)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z2278 37),Z3158,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1449 21),Z2560,Z3610⟩,⟨Z496,Z1799,Z2693,Z3873⟩,⟨Z805,Z2045,(R u57 Z2916 57),Z4133⟩,⟨(R u85 Z1109 85),Z2349,(R Z3232 u64 64),(R u85 Z1109 85)⟩⟩,⟨⟨Z173,(R Z1521 u32 32),Z2616,Z3665⟩,⟨Z565,(R Z1866 u108 108),Z2793,Z3919⟩,⟨Z924,(R u121 Z2106 121),(R u121 Z2944 121),Z924⟩,⟨(R u85 Z1168 85),Z2388,Z3295,(R u85 Z1168 85)⟩⟩,⟨⟨Z285,(R u91 Z1592 91),Z2654,Z3761⟩,⟨Z648,(R u101 Z1933 101),(R Z2829 u53 53),(R (R Z3966 u32 32) u96 96)⟩,⟨(R u91 Z982 91),Z2195,(R (R (R Z3099 u108 108) u122 122) u123 123),(R u91 Z982 91)⟩,⟨(R Z1232 u96 96),Z2418,Z3327,(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨Z35,(R Z1339 u122 122),Z2464,Z3509⟩,⟨(R u65 Z440 65),(R Z1761 u97 97),Z2681,Z3830⟩,⟨(R Z775 u75 75),Z2016,Z2886,(R (R Z4076 u32 32) u96 96)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z2304 101),(R Z3181 u64 64),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1478 85),Z2567,Z3620⟩,⟨(R u106 Z500 106),(R Z1813 u97 97),Z2753,Z3877⟩,⟨Z814,Z2054,(R u57 Z2921 57),Z4144⟩,⟨(R u21 Z1130 21),(R u106 Z2362 106),(R Z3236 u64 64),(R u21 Z1130 21)⟩⟩,⟨⟨Z178,Z1544,Z2630,Z3716⟩,⟨(R (R Z613 u75 75) u108 108),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2799,Z3928⟩,⟨(R Z932 u81 81),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u57 Z2950 57),(R Z932 u81 81)⟩,⟨Z1182,Z2392,Z3302,Z1182⟩⟩,⟨⟨Z333,(R u91 Z1598 91),Z2658,Z3775⟩,⟨Z671,(R u101 Z1937 101),Z2839,Z3977⟩,⟨(R u28 Z991 28),(R (R (R Z2220 u75 75) u108 108) u123 123),(R (R (R Z3104 u92 92) u108 108) u122 122),(R u28 Z991 28)⟩,⟨(R u57 Z1254 57),Z2425,Z3341,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R Z2482 u108 108),Z3524⟩,⟨Z465,Z1773,Z2685,Z3859⟩,⟨Z779,Z2023,Z2900,Z4106⟩,⟨(R u21 Z1080 21),Z2325,Z3200,(R u21 Z1080 21)⟩⟩,⟨⟨(R Z139 u75 75),Z1500,Z2583,Z3644⟩,⟨(R u106 Z505 106),Z1818,Z2767,Z3882⟩,⟨Z883,Z2061,(R u57 Z2926 57),Z4163⟩,⟨(R u21 Z1140 21),(R u106 Z2373 106),(R Z3258 u123 123),(R u21 Z1140 21)⟩⟩,⟨⟨Z184,(R Z1550 u96 96),(R Z2646 u123 123),Z3722⟩,⟨(R (R Z617 u92 92) u108 108),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2806,Z3933⟩,⟨Z946,Z2170,(R u57 Z3000 57),Z946⟩,⟨Z1198,Z2401,(R Z3314 u96 96),Z1198⟩⟩,⟨⟨Z378,Z1724,Z2662,Z3784⟩,⟨Z697,(R u37 Z1971 37),Z2849,(R (R Z4019 u32 32) u96 96)⟩,⟨(R Z1036 u92 92),Z2230,(R u57 Z3112 57),(R Z1036 u92 92)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2429,Z3432,(R u121 (R u91 Z1274 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u28 Z1300 28),Z2437,Z3458⟩,⟨Z404,Z1750,Z2674,Z3817⟩,⟨Z723,(R u101 Z1987 101),Z2859,Z4047⟩,⟨(R Z1041 u92 92),Z2241,(R u121 Z3138 121),(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z71 65),(R u28 Z1410 28),(R u121 Z2516 121),Z3570⟩,⟨Z491,Z1796,Z2690,Z3864⟩,⟨Z792,Z2031,Z2910,Z4113⟩,⟨(R u85 Z1106 85),Z2343,(R Z3209 u122 122),(R u85 Z1106 85)⟩⟩,⟨⟨Z160,Z1518,(R Z2593 u122 122),Z3656⟩,⟨Z525,Z1844,(R Z2778 u53 53),Z3895⟩,⟨Z921,(R u121 (R u106 Z2096 106) 121),(R u121 Z2941 121),Z921⟩,⟨(R u85 Z1157 85),Z2385,Z3291,(R u85 Z1157 85)⟩⟩,⟨⟨Z261,(R (R Z1576 u27 27) u32 32),Z2651,Z3758⟩,⟨(R Z640 u5 5),(R u37 Z1912 37),Z2815,Z3944⟩,⟨(R u91 Z971 91),Z2192,(R u57 Z3013 57),(R u91 Z971 91)⟩,⟨Z1220,Z2414,Z3319,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1336 u92 92) u122 122),(R Z2459 u64 64),Z3503⟩,⟨(R u1 Z420 1),(R u106 Z1755 106),Z2678,Z3827⟩,⟨(R Z771 u75 75),(R u101 Z1998 101),(R Z2881 u64 64),(R (R Z4071 u32 32) u96 96)⟩,⟨(R u85 Z1060 85),(R u37 Z2281 37),Z3178,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1462 21),Z2562,Z3611⟩,⟨Z497,Z1800,Z2694,Z3874⟩,⟨Z808,Z2048,(R u57 Z2917 57),Z4138⟩,⟨(R u85 Z1110 85),(R Z2354 u42 42),(R Z3233 u64 64),(R u85 Z1110 85)⟩⟩,⟨⟨Z175,Z1532,Z2618,Z3668⟩,⟨Z587,(R Z1868 u108 108),Z2794,Z3922⟩,⟨Z925,(R u106 Z2150 106),(R (R (R u121 Z2945 121) u122 122) u123 123),Z925⟩,⟨(R u85 Z1170 85),Z2389,Z3296,(R u85 Z1170 85)⟩⟩,⟨⟨Z287,Z1595,Z2655,Z3762⟩,⟨Z657,(R u101 Z1934 101),(R Z2832 u53 53),Z3969⟩,⟨(R Z985 u81 81),Z2196,(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z985 u81 81)⟩,⟨Z1235,Z2420,Z3328,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1340 u92 92) u122 122),Z2469,Z3515⟩,⟨(R u65 Z441 65),Z1765,Z2682,Z3833⟩,⟨(R Z776 u75 75),Z2017,Z2888,(R (R Z4077 u32 32) u96 96)⟩,⟨Z1076,(R u101 Z2311 101),(R Z3182 u64 64),Z1076⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1481 85),Z2571,Z3632⟩,⟨(R u106 Z501 106),(R Z1814 u97 97),Z2764,Z3879⟩,⟨Z816,Z2055,(R u57 Z2923 57),Z4145⟩,⟨(R u21 Z1131 21),(R u106 Z2366 106),Z3241,(R u21 Z1131 21)⟩⟩,⟨⟨Z179,Z1545,(R Z2642 u123 123),Z3718⟩,⟨(R (R (R Z614 u75 75) u92 92) u108 108),(R u101 Z1889 101),(R Z2802 u117 117),Z3930⟩,⟨(R Z934 u81 81),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u57 Z2951 57),(R Z934 u81 81)⟩,⟨Z1189,Z2394,Z3304,Z1189⟩⟩,⟨⟨Z334,Z1599,Z2659,Z3776⟩,⟨Z674,(R u101 Z1939 101),Z2840,Z3978⟩,⟨(R u28 Z994 28),(R (R (R Z2221 u75 75) u108 108) u123 123),Z3105,(R u28 Z994 28)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2426,Z3399,(R u121 (R u91 Z1265 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R Z2483 u108 108),Z3525⟩,⟨Z470,Z1774,Z2686,Z3860⟩,⟨Z781,Z2025,Z2906,Z4107⟩,⟨(R u21 Z1081 21),Z2329,Z3204,(R u21 Z1081 21)⟩⟩,⟨⟨Z141,Z1506,(R Z2588 u122 122),Z3645⟩,⟨Z506,Z1819,Z2768,Z3883⟩,⟨Z898,Z2064,(R u57 Z2927 57),Z4164⟩,⟨(R u21 Z1141 21),(R u106 Z2374 106),(R Z3259 u123 123),(R u21 Z1141 21)⟩⟩,⟨⟨Z185,Z1553,Z2647,Z3733⟩,⟨Z619,(R u37 Z1907 37),Z2811,Z3936⟩,⟨(R (R Z957 u17 17) u27 27),Z2172,(R u57 Z3001 57),(R (R Z957 u17 17) u27 27)⟩,⟨Z1201,Z2409,(R Z3315 u96 96),Z1201⟩⟩,⟨⟨Z399,Z1728,Z2663,Z3786⟩,⟨Z706,(R u37 Z1974 37),Z2851,Z4026⟩,⟨(R Z1037 u92 92),Z2231,(R u57 Z3117 57),(R Z1037 u92 92)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2430,Z3436,(R u121 (R u91 Z1277 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u28 Z1302 28),Z2446,Z3462⟩,⟨Z405,(R u106 Z1752 106),Z2675,Z3823⟩,⟨Z724,(R u101 Z1988 101),Z2862,(R (R Z4067 u32 32) u96 96)⟩,⟨(R u21 Z1044 21),Z2242,(R u121 Z3143 121),(R u21 Z1044 21)⟩⟩,⟨⟨Z87,(R u28 Z1414 28),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3593⟩,⟨(R u106 Z492 106),Z1797,Z2691,Z3866⟩,⟨Z795,Z2042,Z2911,Z4126⟩,⟨(R u85 Z1107 85),Z2344,(R Z3210 u122 122),(R u85 Z1107 85)⟩⟩,⟨⟨Z161,Z1519,Z2594,Z3658⟩,⟨Z530,Z1854,Z2790,(R (R Z3903 u32 32) u96 96)⟩,⟨Z922,(R u121 (R u106 Z2100 106) 121),(R u121 Z2942 121),Z922⟩,⟨(R u85 Z1159 85),Z2386,Z3292,(R u85 Z1159 85)⟩⟩,⟨⟨Z262,(R (R Z1578 u27 27) u32 32),Z2652,Z3759⟩,⟨Z645,(R u37 Z1913 37),Z2823,(R (R Z3946 u32 32) u96 96)⟩,⟨Z972,Z2193,Z3052,Z972⟩,⟨Z1221,Z2415,Z3321,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1337 u92 92) u122 122),(R Z2460 u64 64),Z3506⟩,⟨Z429,(R u106 Z1756 106),Z2679,Z3828⟩,⟨(R Z773 u75 75),(R u101 Z2000 101),(R Z2884 u64 64),(R (R Z4072 u32 32) u96 96)⟩,⟨(R u85 Z1062 85),(R u37 Z2284 37),(R Z3179 u64 64),(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1470,Z2563,Z3612⟩,⟨(R u106 Z498 106),Z1801,Z2696,Z3875⟩,⟨Z810,Z2049,(R u57 Z2919 57),Z4139⟩,⟨(R u85 Z1111 85),(R u106 Z2356 106),(R Z3234 u64 64),(R u85 Z1111 85)⟩⟩,⟨⟨Z176,Z1533,Z2619,Z3670⟩,⟨Z602,(R Z1869 u108 108),Z2796,Z3923⟩,⟨Z928,(R u106 Z2152 106),(R u57 Z2947 57),Z928⟩,⟨(R u85 Z1171 85),Z2390,Z3298,(R u85 Z1171 85)⟩⟩,⟨⟨Z288,(R u91 Z1596 91),Z2656,Z3763⟩,⟨(R Z665 u69 69),(R u101 Z1935 101),Z2837,Z3971⟩,⟨Z989,(R (R Z2217 u108 108) u123 123),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z989⟩,⟨(R u57 Z1242 57),Z2421,Z3331,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R u91 Z1389 91) u92 92) u123 123),Z2471,Z3517⟩,⟨(R Z455 u75 75),Z1770,Z2683,Z3854⟩,⟨Z777,Z2019,Z2896,(R (R Z4078 u32 32) u96 96)⟩,⟨(R u21 Z1077 21),(R u101 Z2316 101),(R Z3184 u64 64),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1488 85),Z2579,Z3635⟩,⟨(R u106 Z503 106),(R Z1815 u97 97),Z2765,Z3880⟩,⟨Z821,Z2056,(R u57 Z2924 57),Z4150⟩,⟨(R u21 Z1132 21),(R u106 Z2367 106),Z3247,(R u21 Z1132 21)⟩⟩,⟨⟨Z181,(R Z1547 u96 96),(R Z2644 u123 123),Z3719⟩,⟨(R (R (R Z615 u75 75) u92 92) u108 108),(R u101 Z1891 101),(R Z2803 u117 117),Z3931⟩,⟨Z936,(R (R u106 Z2168 106) u122 122),(R u57 Z2953 57),Z936⟩,⟨Z1192,Z2399,Z3307,Z1192⟩⟩,⟨⟨Z335,(R Z1603 u96 96),Z2660,Z3778⟩,⟨Z693,(R u37 Z1960 37),Z2841,Z3979⟩,⟨(R u28 Z1007 28),Z2228,(R u57 Z3106 57),(R u28 Z1007 28)⟩,⟨(R u121 Z1268 121),Z2427,Z3408,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R Z2484 u108 108),Z3563⟩,⟨Z486,Z1782,Z2687,Z3861⟩,⟨Z784,Z2028,Z2907,Z4110⟩,⟨(R u21 Z1085 21),Z2332,(R Z3205 u122 122),(R u21 Z1085 21)⟩⟩,⟨⟨Z151,Z1507,(R Z2589 u122 122),Z3652⟩,⟨Z516,Z1839,Z2769,Z3884⟩,⟨Z901,(R u57 Z2076 57),(R u57 Z2929 57),Z4165⟩,⟨(R u21 Z1142 21),Z2379,(R Z3260 u123 123),(R u21 Z1142 21)⟩⟩,⟨⟨Z186,Z1569,Z2648,Z3737⟩,⟨Z621,(R u37 Z1908 37),Z2812,Z3937⟩,⟨(R u91 Z967 91),Z2175,(R u57 Z3002 57),(R u91 Z967 91)⟩,⟨Z1214,Z2411,(R Z3316 u96 96),Z1214⟩⟩,⟨⟨Z400,Z1731,Z2664,Z3787⟩,⟨Z709,Z1983,(R Z2855 u117 117),Z4030⟩,⟨Z1038,Z2232,(R u57 Z3118 57),Z1038⟩,⟨Z1288,Z2432,Z3439,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1313,(R Z2456 u64 64),Z3500⟩,⟨Z406,(R u106 Z1753 106),Z2676,Z3825⟩,⟨Z749,(R u101 Z1995 101),Z2875,(R (R Z4069 u32 32) u96 96)⟩,⟨(R u21 Z1050 21),Z2243,(R u121 Z3144 121),(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1447,Z2541,Z3598⟩,⟨(R u106 Z495 106),Z1798,Z2692,Z3868⟩,⟨Z804,Z2043,(R u57 Z2915 57),Z4132⟩,⟨(R u85 Z1108 85),Z2345,Z3211,(R u85 Z1108 85)⟩⟩,⟨⟨Z172,Z1520,Z2615,Z3663⟩,⟨(R Z533 u27 27),(R Z1865 u108 108),Z2791,Z3918⟩,⟨Z923,(R u121 Z2102 121),(R u121 Z2943 121),Z923⟩,⟨(R u85 Z1166 85),Z2387,Z3293,(R u85 Z1166 85)⟩⟩,⟨⟨Z284,(R u91 Z1591 91),Z2653,Z3760⟩,⟨Z647,(R u101 Z1932 101),Z2824,Z3958⟩,⟨(R u91 Z980 91),Z2194,(R Z3073 u64 64),(R u91 Z980 91)⟩,⟨Z1227,Z2416,Z3322,Z1227⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1338 u92 92) u122 122),(R Z2461 u64 64),Z3508⟩,⟨(R u65 Z437 65),(R u106 Z1758 106),Z2680,Z3829⟩,⟨Z774,Z2011,(R Z2885 u64 64),(R (R Z4075 u32 32) u96 96)⟩,⟨(R u85 Z1066 85),Z2299,(R Z3180 u64 64),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1475 85),Z2565,Z3613⟩,⟨Z499,Z1811,Z2697,Z3876⟩,⟨Z812,Z2051,(R u57 Z2920 57),Z4141⟩,⟨(R u85 Z1112 85),(R u106 Z2361 106),(R Z3235 u64 64),(R u85 Z1112 85)⟩⟩,⟨⟨Z177,Z1543,Z2627,Z3680⟩,⟨(R (R Z612 u75 75) u92 92),(R Z1870 u108 108),Z2797,(R (R Z3925 u32 32) u96 96)⟩,⟨Z929,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z2948 57),Z929⟩,⟨Z1180,Z2391,Z3301,Z1180⟩⟩,⟨⟨Z331,(R u91 Z1597 91),Z2657,Z3764⟩,⟨(R Z669 u69 69),(R u101 Z1936 101),Z2838,Z3974⟩,⟨Z990,(R (R (R Z2219 u75 75) u108 108) u123 123),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z990⟩,⟨(R u57 Z1245 57),Z2424,Z3339,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2477,Z3521⟩,⟨Z459,Z1771,Z2684,Z3858⟩,⟨Z778,Z2022,Z2899,Z4105⟩,⟨(R u21 Z1078 21),(R u101 Z2317 101),Z3199,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1496,Z2580,Z3641⟩,⟨(R u106 Z504 106),(R Z1817 u97 97),Z2766,Z3881⟩,⟨(R Z827 u96 96),Z2058,(R u57 Z2925 57),Z4153⟩,⟨(R u21 Z1133 21),(R u106 Z2372 106),Z3253,(R u21 Z1133 21)⟩⟩,⟨⟨Z182,(R Z1548 u96 96),(R Z2645 u123 123),Z3721⟩,⟨(R (R (R Z616 u75 75) u92 92) u108 108),(R u101 Z1895 101),(R Z2804 u117 117),Z3932⟩,⟨Z943,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u57 Z2955 57),Z943⟩,⟨Z1195,Z2400,(R Z3313 u96 96),Z1195⟩⟩,⟨⟨Z346,Z1712,Z2661,Z3780⟩,⟨Z694,(R u37 Z1961 37),Z2842,Z3980⟩,⟨Z1012,Z2229,(R u57 Z3111 57),Z1012⟩,⟨(R u121 Z1271 121),Z2428,Z3424,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u28 Z1408 28),(R Z2487 u108 108),Z3566⟩,⟨Z488,Z1785,Z2688,Z3862⟩,⟨Z786,Z2029,Z2908,Z4111⟩,⟨(R u85 Z1103 85),Z2333,(R Z3206 u122 122),(R u85 Z1103 85)⟩⟩,⟨⟨Z157,Z1510,(R Z2591 u122 122),Z3653⟩,⟨Z519,Z1842,Z2770,Z3885⟩,⟨Z903,(R u57 Z2080 57),(R u121 Z2939 121),Z4166⟩,⟨(R u21 Z1144 21),Z2382,(R Z3262 u123 123),(R u21 Z1144 21)⟩⟩,⟨⟨Z187,Z1573,Z2649,Z3743⟩,⟨Z622,(R u37 Z1910 37),Z2813,Z3938⟩,⟨Z969,Z2179,(R u57 Z3010 57),Z969⟩,⟨Z1215,Z2412,Z3317,Z1215⟩⟩,⟨⟨Z402,(R (R Z1734 u33 33) u42 42),Z2665,Z3789⟩,⟨Z713,(R u101 Z1985 101),(R Z2856 u117 117),(R (R Z4035 u32 32) u96 96)⟩,⟨(R Z1039 u92 92),Z2233,(R u121 Z3132 121),(R Z1039 u92 92)⟩,⟨(R u28 Z1290 28),Z2434,Z3449,(R u28 Z1290 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
