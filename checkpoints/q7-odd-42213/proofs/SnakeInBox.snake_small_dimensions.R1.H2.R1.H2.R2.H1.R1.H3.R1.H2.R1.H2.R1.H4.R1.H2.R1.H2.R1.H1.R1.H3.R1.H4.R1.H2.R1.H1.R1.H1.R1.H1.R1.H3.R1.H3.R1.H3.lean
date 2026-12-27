import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2652806 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3277079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351843) (lf 12080472116) (lf 1351843) (lf 1351843)) (lf 4362592303) (lf 107598678076773038304034852)) (node (node (lf 11342585993) (lf 3178833) (lf 11342585993) (lf 11342585993)) (node (lf 128104984289445) (lf 138553766936676) (lf 128104984289445) (lf 128104984289445)) (lf 1630279) (lf 909419)) (node (node (lf 99516339626117) (lf 3539325) (lf 99516339626117) (lf 99516339626117)) (lf 35737416605737) (lf 14966989007) (lf 141303419314353)) (node (node (lf 981886983952629915) (lf 10940039198) (lf 981886983952629915) (lf 981886983952629915)) (lf 1396146124410372118) (lf 1794139) (lf 140754200477928))) (node (node (node (lf 9463472261) (lf 3227943) (lf 9463472261) (lf 9463472261)) (node (lf 99517145063557) (lf 138550679928886) (lf 99517145063557) (lf 99517145063557)) (lf 864796144299327662) (lf 108202919607636519910162470)) (node (node (lf 43432789811215) (lf 3539297) (lf 43432789811215) (lf 43432789811215)) (lf 1925295) (lf 15638077639) (lf 110016824881924623630434348)) (node (node (lf 118207768879251) (lf 105562780467216) (lf 118207768879251) (lf 118207768879251)) (lf 106114751766697) (lf 132505178595473) (lf 13651140117477859147826)) (node (node (lf 1302559) (lf 11275624488) (lf 1302559) (lf 1302559)) (lf 94905178124558541550665754) (lf 6510321693) (lf 14020088513050675216444))) (node (node (node (lf 2617434119) (lf 3375413) (lf 2617434119) (lf 2617434119)) (node (lf 56628540203047) (lf 15301640259) (lf 56628540203047) (lf 56628540203047)) (lf 106115691421857) (lf 66528037642343)) (node (node (lf 7674638247921714299016) (lf 3178861) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906218149) (lf 1794255) (lf 62129856897071)) (node (node (lf 7896026205551422750854) (lf 100065759117336) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1466419) (lf 679957) (lf 9224480056518695862450)) (node (node (lf 18144022470673) (lf 15435874339) (lf 18144022470673) (lf 18144022470673)) (lf 35738221912093) (lf 53332689936415) (lf 7449862207))) (node (node (node (lf 22541666164741) (lf 3408193) (lf 22541666164741) (lf 22541666164741)) (node (lf 8486322024707362447522) (lf 15772336214) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 581699) (lf 16712016103)) (node (node (lf 1220629) (lf 3539315) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 14027432077) (lf 62129856946225)) (node (node (lf 87971199107208) (lf 92369446043676) (lf 87971199107208) (lf 87971199107208)) (lf 33538661720085) (lf 1108007568553951430) (lf 16980549813)) (node (node (lf 88521357631633) (lf 11275075624) (lf 88521357631633) (lf 88521357631633)) (lf 139101174472885) (lf 6510338129) (lf 3227907)))) (node (node (node (node (lf 1597573) (lf 3326235) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 138550545711156) (lf 1351717) (lf 1351717)) (lf 4228341791) (lf 134705543946405)) (node (node (lf 24740957921293) (lf 3408215) (lf 24740957921293) (lf 24740957921293)) (node (lf 8560081976655523119240) (lf 136354877866086) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15503843527) (lf 1958123)) (node (node (lf 30238247673875) (lf 3441023) (lf 30238247673875) (lf 30238247673875)) (lf 62126769446957) (lf 16040845519) (lf 9445818464107209818288)) (node (node (lf 85837127663781805736280076) (lf 105563719991326) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 105015642742935) (lf 14832853147) (lf 8389615707))) (node (node (node (lf 10000375941) (lf 3457321) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 12885688384) (lf 125906229502117) (lf 125906229502117)) (lf 860289795624386718) (lf 128108608413863)) (node (node (lf 113810124972175) (lf 3457381) (lf 113810124972175) (lf 113810124972175)) (lf 1417261) (lf 127557309087940) (lf 132507057823917)) (node (node (lf 100615582834823) (lf 125353990062096) (lf 100615582834823) (lf 100615582834823)) (lf 132504104607917) (lf 16174948497) (lf 2007251)) (node (node (lf 86441664369572614550765582) (lf 12215148598) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 16845889723) (lf 8389369885) (lf 141304224768237))) (node (node (node (lf 11208302727) (lf 3506485) (lf 11208302727) (lf 11208302727)) (node (lf 88859811120685952352403462) (lf 1925187) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115557105825) (lf 62129454227497)) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (lf 8707709976289488437388) (lf 1053962173398220994) (lf 7449927727)) (node (node (lf 2214797335) (lf 117657945423896) (lf 2214797335) (lf 2214797335)) (lf 3959873587) (lf 565269) (lf 991349)) (node (node (lf 35736342749201) (lf 16107044899) (lf 35736342749201) (lf 35736342749201)) (lf 68723570810909) (lf 6376054863) (lf 210014103650366))) (node (node (node (lf 92918464454791) (lf 3522881) (lf 92918464454791) (lf 92918464454791)) (node (lf 1384489) (lf 15301640288) (lf 1384489) (lf 1384489)) (lf 1630403) (lf 16175145189)) (node (node (lf 1946361877) (lf 3424633) (lf 1946361877) (lf 1946361877)) (lf 11745419407) (lf 15906611405) (lf 13577312605488510992432)) (node (node (lf 32437673631771) (lf 10469531676) (lf 32437673631771) (lf 32437673631771)) (lf 11363716796102272647188) (lf 1108007568553853078) (lf 16712130743)) (node (node (lf 106113677910161) (lf 15771959336) (lf 106113677910161) (lf 106113677910161)) (lf 103915996946589) (lf 12986944728738600452128) (lf 3326211)))) (node (node (node (node (lf 1335443) (lf 3359007) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 117659958689846) (lf 55528894308389) (lf 55528894308389)) (lf 4228243487) (lf 9003056068993060733092)) (node (node (lf 112710479126669) (lf 3293529) (lf 112710479126669) (lf 112710479126669)) (node (lf 385069) (lf 16643981419) (lf 385069) (lf 385069)) (lf 127008023109831) (lf 68727060930661)) (node (node (lf 30238650327059) (lf 83572547584016) (lf 30238650327059) (lf 30238650327059)) (lf 62126769446929) (lf 62128917192783) (lf 958563)) (node (node (lf 103914386186381) (lf 10603986974) (lf 103914386186381) (lf 103914386186381)) (lf 1107989974220161174) (lf 1810525) (lf 8255135803))) (node (node (node (lf 13221666949) (lf 3195179) (lf 13221666949) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 15772155968) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738221944865) (lf 8781695141208057757862)) (node (node (lf 927837191354310790) (lf 3408231) (lf 927837191354310790) (lf 927837191354310790)) (lf 4094009381) (lf 127557309071496) (lf 139104127590605)) (node (node (lf 118208171532435) (lf 136349106503696) (lf 118208171532435) (lf 118208171532435)) (lf 132503030800529) (lf 745555) (lf 2023635)) (node (node (lf 122608365609119) (lf 1335363) (lf 122608365609119) (lf 122608365609119)) (lf 35738222026805) (lf 121510666272924) (lf 139104664527037))) (node (node (node (lf 11208417415) (lf 3424567) (lf 11208417415) (lf 11208417415)) (node (lf 100616656707719) (lf 16643981379) (lf 100616656707719) (lf 100616656707719)) (lf 869299194305052832) (lf 13282196226605860044840)) (node (node (lf 10403094675) (lf 3441009) (lf 10403094675) (lf 10403094675)) (lf 7449485359) (lf 7315529805) (lf 132507192058031)) (node (node (lf 10330320810210796666888) (lf 10201423896) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550840499) (lf 6376054867) (lf 8389566517)) (node (node (lf 35736342732817) (lf 16912449571) (lf 35736342732817) (lf 35736342732817)) (lf 106115557187765) (lf 122609976598687) (lf 141304224686273))) (node (node (node (lf 11342520455) (lf 3227975) (lf 11342520455) (lf 11342520455)) (node (lf 10920940892388331929636) (lf 16107044960) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 6778626117) (lf 15638241449)) (node (node (lf 3557007381) (lf 3187075) (lf 3557007381) (lf 3557007381)) (lf 16040452239) (lf 1695823) (lf 141303419363565)) (node (node (lf 102815008792731) (lf 125354795368476) (lf 102815008792731) (lf 102815008792731)) (lf 1098981675319574692) (lf 8120967255) (lf 2039929)) (node (node (lf 106113677861009) (lf 100067638165556) (lf 106113677861009) (lf 106113677861009)) (lf 9298023808194401632412) (lf 8634112179769926238370) (lf 3514795)))) (node (node (node (node (lf 1409359877) (lf 3178789) (lf 1409359877) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 12214689846) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691372703) (lf 61029942616163)) (node (node (lf 918828892453732493) (lf 3408225) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1532077) (lf 136355548954736) (lf 1532077) (lf 1532077)) (lf 8486466157489704943750) (lf 68727060930605)) (node (node (lf 47832446984199) (lf 10939924496) (lf 47832446984199) (lf 47832446984199)) (lf 132503030849705) (lf 62128917192721) (lf 1007667)) (node (node (lf 8117414157133615939732) (lf 131951999451166) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1531963) (lf 6241869853) (lf 2072701))) (node (node (node (lf 1543577607) (lf 3326251) (lf 1543577607) (lf 1543577607)) (node (lf 56628003282983) (lf 14362001475) (lf 56628003282983) (lf 56628003282983)) (lf 11806208975238779502624) (lf 1908841)) (node (node (lf 44533509398537) (lf 3539303) (lf 44533509398537) (lf 44533509398537)) (lf 12685025453) (lf 1679555) (lf 9298240007368015970476)) (node (node (lf 118209782210711) (lf 10200834072) (lf 118209782210711) (lf 118209782210711)) (lf 8855234388183685070992) (lf 14698569875) (lf 2056371)) (node (node (lf 8191210140627843104918) (lf 786467) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860061) (lf 6510338139) (lf 9445872513899808129212))) (node (node (node (lf 1122313) (lf 3359035) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 14362083414) (lf 127005875364007) (lf 127005875364007)) (lf 1153027620231053472) (lf 15638257893)) (node (node (lf 12013723795) (lf 3539313) (lf 12013723795) (lf 12013723795)) (lf 4228243471) (lf 5167947789) (lf 1080995317913796782)) (node (node (lf 720660063086346376) (lf 138548666662936) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550824083) (lf 5839052823) (lf 16980582645)) (node (node (lf 53330676293657) (lf 105564391079976) (lf 53330676293657) (lf 53330676293657)) (lf 139100906021045) (lf 122609909481630) (lf 141303889133760))) (node (node (node (lf 10268778629) (lf 3195211) (lf 10268778629) (lf 10268778629)) (node (lf 10920940892388331913224) (lf 15301697636) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 13758931077) (lf 16712016041)) (node (node (lf 99516339626131) (lf 3416479) (lf 99516339626131) (lf 99516339626131)) (lf 26941189333009) (lf 6375989319) (lf 132507191877809)) (node (node (lf 120407194820755) (lf 131951865233436) (lf 120407194820755) (lf 120407194820755)) (lf 1098981675319459988) (lf 794649) (lf 1153058410315284712)) (node (node (lf 303139) (lf 117659824472116) (lf 303139) (lf 303139)) (lf 35738356211759) (lf 107598678076773038304280644) (lf 3211529))))) (node (node (node (node (node (lf 1106053) (lf 3408153) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 15772057652) (lf 1368227) (lf 1368227)) (lf 4362592287) (lf 130307766132901)) (node (node (lf 11342651529) (lf 3391829) (lf 11342651529) (lf 11342651529)) (node (lf 128104984289417) (lf 15435915366) (lf 128104984289417) (lf 128104984289417)) (lf 56630687948871) (lf 876643)) (node (node (lf 702645114753925252) (lf 3359103) (lf 702645114753925252) (lf 702645114753925252)) (lf 26941055115281) (lf 16040730831) (lf 141303419117745)) (node (node (lf 981886983952621714) (lf 92369580261406) (lf 981886983952621714) (lf 981886983952621714)) (lf 1396149973036613654) (lf 6376104027) (lf 140754200461544))) (node (node (node (lf 10000343173) (lf 3375401) (lf 10000343173) (lf 10000343173)) (node (lf 125906229469349) (lf 12885450816) (lf 125906229469349) (lf 125906229469349)) (lf 864796144299327646) (lf 13208337187768711561254)) (node (node (lf 9961593097067841052678) (lf 3375461) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 1532067) (lf 14027382921) (lf 110016824868412175078228012)) (node (node (lf 87421443301511) (lf 13087408144) (lf 87421443301511) (lf 87421443301511)) (lf 97318390276241) (lf 16174948557) (lf 2023669)) (node (node (lf 34636696870935) (lf 12080021539) (lf 34636696870935) (lf 34636696870935)) (lf 12819341499) (lf 68725987057741) (lf 14020088513050138345532))) (node (node (node (lf 4764917767) (lf 3391797) (lf 4764917767) (lf 4764917767)) (node (lf 56628540137479) (lf 15302418532) (lf 56628540137479) (lf 56628540137479)) (lf 106115691323553) (lf 62129454243881)) (node (node (lf 7674638256168252850316) (lf 3309933) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12684992653) (lf 1925327) (lf 7584211023)) (node (node (lf 1253401) (lf 105563317338136) (lf 1253401) (lf 1253401)) (lf 3691421747) (lf 6241804357) (lf 2007157)) (node (node (lf 35736342749213) (lf 15436374118) (lf 35736342749213) (lf 35736342749213)) (lf 68723839311917) (lf 6510338079) (lf 210014909087838))) (node (node (node (lf 22541666230281) (lf 3440961) (lf 22541666230281) (lf 22541666230281)) (node (lf 8486285992611741450374) (lf 131955757547606) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 680003) (lf 136904835915945)) (node (node (lf 29138736029715) (lf 3252619) (lf 29138736029715) (lf 29138736029715)) (lf 12819243183) (lf 14832738501) (lf 62129856716849)) (node (node (lf 87971199090824) (lf 98966515908636) (lf 87971199090824) (lf 87971199090824)) (lf 11363464594523139899412) (lf 999917328870719638) (lf 16443547829)) (node (node (lf 106113677910173) (lf 125355600674856) (lf 106113677910173) (lf 106113677910173)) (lf 106115557073053) (lf 6510338081) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 105565330604086) (lf 29140078370853) (lf 29140078370853)) (lf 34638307647519) (lf 9003074085041039229124)) (node (node (lf 42333143965709) (lf 3424599) (lf 42333143965709) (lf 42333143965709)) (node (lf 1044928033423917192) (lf 138553901154406) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 15503909063) (lf 1925347)) (node (node (lf 30238650343447) (lf 3473791) (lf 30238650343447) (lf 30238650343447)) (lf 35737416572945) (lf 16040714383) (lf 9445818464106941382832)) (node (node (lf 85837127663781805736230924) (lf 10603749406) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 135802505322647) (lf 14967070931) (lf 8389615675))) (node (node (node (lf 11074117765) (lf 3506473) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 125357211287616) (lf 125906229436549) (lf 125906229436549)) (lf 1581121) (lf 131407143297191)) (node (node (lf 927828394321764486) (lf 3506533) (lf 927828394321764486) (lf 927828394321764486)) (lf 3288703013) (lf 114362498449544) (lf 139104396091597)) (node (node (lf 118207768879239) (lf 126453501706256) (lf 118207768879239) (lf 118207768879239)) (lf 132503030833297) (lf 1080978823360118928) (lf 2007219)) (node (node (lf 88521357615255) (lf 12885426211) (lf 88521357615255) (lf 88521357615255)) (lf 12550824091) (lf 68725718491165) (lf 139105067180221))) (node (node (node (lf 13355786375) (lf 3522869) (lf 13355786375) (lf 13355786375)) (node (lf 100617059377319) (lf 1925315) (lf 100617059377319) (lf 100617059377319)) (lf 141300197728433) (lf 66527500738601)) (node (node (lf 1543675923) (lf 3342703) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 1679437) (lf 7449731119)) (node (node (lf 1677910025) (lf 10201333784) (lf 1677910025) (lf 1677910025)) (lf 3691405331) (lf 6241689621) (lf 8121131061)) (node (node (lf 53328528793617) (lf 16107462768) (lf 53328528793617) (lf 53328528793617)) (lf 68723570745373) (lf 6376054815) (lf 1720442135247568958))) (node (node (node (lf 9731907719) (lf 3547567) (lf 9731907719) (lf 9731907719)) (node (lf 26940786663461) (lf 15435874400) (lf 26940786663461) (lf 26940786663461)) (lf 1728707) (lf 132506789388457)) (node (node (lf 29138736029701) (lf 3449251) (lf 29138736029701) (lf 29138736029701)) (lf 16040452263) (lf 14832738445) (lf 13577312605488510795824)) (node (node (lf 50029859676187) (lf 13087506460) (lf 50029859676187) (lf 50029859676187)) (lf 93091568025196665124454420) (lf 794711) (lf 16577781975)) (node (node (lf 88521223381137) (lf 131952670539816) (lf 88521223381137) (lf 88521223381137)) (lf 139100905971885) (lf 1859683) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3490079) (lf 1597587) (lf 1597587)) (node (lf 55528088969221) (lf 12214599734) (lf 55528088969221) (lf 55528088969221)) (lf 106115691405495) (lf 9003074083391570215076)) (node (node (lf 112710479093893) (lf 3391835) (lf 112710479093893) (lf 112710479093893)) (node (lf 10994736881380318609442) (lf 16644923512) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 118211393151111) (lf 62129722662989)) (node (node (lf 47832446984211) (lf 85771570872336) (lf 47832446984211) (lf 47832446984211)) (lf 91882494649641645491191824) (lf 53331750412305) (lf 958515)) (node (node (lf 121506840682637) (lf 125354929586206) (lf 121506840682637) (lf 121506840682637)) (lf 1107986125593821334) (lf 6510321755) (lf 16980599003))) (node (node (node (lf 13221798021) (lf 3244331) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 131954281152576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11806208975238779502624) (lf 9076843046387410583718)) (node (node (lf 18143082831881) (lf 3424615) (lf 18143082831881) (lf 18143082831881)) (lf 7315234853) (lf 745551) (lf 139104127590573)) (node (node (lf 118209782145171) (lf 138548129792016) (lf 118209782145171) (lf 118209782145171)) (lf 132504104607889) (lf 679955) (lf 2023603)) (node (node (lf 122608365592719) (lf 1597603) (lf 122608365592719) (lf 122608365592719)) (lf 35738222026781) (lf 138553297944732) (lf 9445872513900345131228))) (node (node (node (lf 13355901063) (lf 3473719) (lf 13355901063) (lf 13355901063)) (node (lf 127005875314855) (lf 16644595832) (lf 127005875314855) (lf 127005875314855)) (lf 1153027620231151792) (lf 13282196226605860028456)) (node (node (lf 12013707411) (lf 3457393) (lf 12013707411) (lf 12013707411)) (lf 4228243495) (lf 5436448781) (lf 132507191861423)) (node (node (lf 88520954929301) (lf 15771828248) (lf 88520954929301) (lf 88520954929301)) (lf 12148170899) (lf 5839151127) (lf 958565)) (node (node (lf 53328528777233) (lf 16912769148) (lf 53328528777233) (lf 53328528777233)) (lf 106115557187741) (lf 122610177982670) (lf 141303956250817))) (node (node (node (lf 84122371432581) (lf 3293511) (lf 84122371432581) (lf 84122371432581)) (node (lf 89464347790445215167578120) (lf 16643981408) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 6778560517) (lf 16712081641)) (node (node (lf 3556941829) (lf 3219847) (lf 3556941829) (lf 3556941829)) (lf 8781505959783715618958) (lf 5436465223) (lf 132507192107217)) (node (node (lf 120407194837147) (lf 126454307012636) (lf 120407194837147) (lf 120407194837147)) (lf 1098981675319574676) (lf 6510272537) (lf 206716307144808)) (node (node (lf 725166411895472272) (lf 105565196386356) (lf 725166411895472272) (lf 725166411895472272)) (lf 1564735) (lf 1876069) (lf 3547567)))) (node (node (node (node (lf 4630585349) (lf 3260709) (lf 4630585349) (lf 4630585349)) (node (lf 99517413531813) (lf 15772074038) (lf 99517413531813) (lf 99517413531813)) (lf 106115691307167) (lf 57731273482279)) (node (node (lf 918828892453707908) (lf 3473761) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1925293) (lf 138554572243056) (lf 1925293) (lf 1925293)) (lf 14027382981) (lf 68726792429645)) (node (node (lf 84023517438318590189256710) (lf 92368640737296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751783057) (lf 12396716465226540220432) (lf 811091)) (node (node (lf 8117414157133615939724) (lf 136350046027806) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4228358203) (lf 68725718605853) (lf 68727732019261))) (node (node (node (lf 2617319431) (lf 3457327) (lf 2617319431) (lf 2617319431)) (node (lf 30239321546759) (lf 14362894422) (lf 30239321546759) (lf 30239321546759)) (lf 1441187619047604256) (lf 62129454243941)) (node (node (lf 114910844690577) (lf 3260777) (lf 114910844690577) (lf 114910844690577)) (lf 15906250925) (lf 1794253) (lf 1957999)) (node (node (lf 118209782145159) (lf 10939990040) (lf 118209782145159) (lf 118209782145159)) (lf 8855301943827497320592) (lf 981902380672499858) (lf 1859795)) (node (node (lf 8191210140627843072142) (lf 1335392) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738221977645) (lf 6510338135) (lf 9335178535360133824700))) (node (node (node (lf 22541129293831) (lf 3277117) (lf 22541129293831) (lf 22541129293831)) (node (lf 127005338427527) (lf 125358687682646) (lf 127005338427527) (lf 127005338427527)) (lf 1153027620096835744) (lf 128108608659625)) (node (node (lf 14161207443) (lf 3359091) (lf 14161207443) (lf 14161207443)) (lf 7449600047) (lf 7315628109) (lf 1080995317913600174)) (node (node (lf 720660063086346376) (lf 86871887822876) (lf 720660063086346376) (lf 720660063086346376)) (lf 6863008549520194945170) (lf 12617996332616565440534) (lf 16712114405)) (node (node (lf 53330676293649) (lf 11274838056) (lf 53330676293649) (lf 53330676293649)) (lf 139100906021021) (lf 6510338141) (lf 3162371))) (node (node (node (lf 11342520453) (lf 3244363) (lf 11342520453) (lf 11342520453)) (node (lf 97318121824393) (lf 15772450916) (lf 97318121824393) (lf 97318121824393)) (lf 15369543813) (lf 9150666052579048063144)) (node (node (lf 86321931657349) (lf 3441021) (lf 86321931657349) (lf 86321931657349)) (lf 62125695688745) (lf 7449731143) (lf 141303419347121)) (node (node (lf 120409073901723) (lf 136349911810076) (lf 120409073901723) (lf 120409073901723)) (lf 1499191) (lf 991257) (lf 1153058410315284712)) (node (node (lf 319523) (lf 12080382004) (lf 319523) (lf 319523)) (lf 35738356211743) (lf 107598678076773038304280612) (lf 3227913))))) (node (node (node (node (node (lf 1204357) (lf 3490073) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 131953475846196) (lf 1466531) (lf 1466531)) (lf 34638576148511) (lf 128108474179749)) (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 792726454291169416) (lf 15772467302) (lf 792726454291169416) (lf 792726454291169416)) (lf 12027664488512300269574) (lf 1007723)) (node (node (lf 810733704834072708) (lf 3383707) (lf 810733704834072708) (lf 810733704834072708)) (lf 62125695672361) (lf 14966972615) (lf 9445818464107210014896)) (node (node (lf 1286173) (lf 98966650126366) (lf 1286173) (lf 1286173)) (lf 11437260579116744491030) (lf 104576584825608357357961242) (lf 2056315))) (node (node (node (lf 11074084997) (lf 3408169) (lf 11074084997) (lf 11074084997)) (node (lf 125905424130181) (lf 13087801408) (lf 125905424130181) (lf 125905424130181)) (lf 864796144299262110) (lf 13208364209916567142438)) (node (node (lf 87420906365063) (lf 3391845) (lf 87420906365063) (lf 87420906365063)) (lf 1925307) (lf 15637995657) (lf 139104396091621)) (node (node (lf 100615985504407) (lf 117657408552976) (lf 100615985504407) (lf 100615985504407)) (lf 132503030833321) (lf 14027432081) (lf 2056437)) (node (node (lf 86441664369572614550798358) (lf 12080930868) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 16845873339) (lf 68725987057693) (lf 114852565098911132447113276))) (node (node (node (lf 4765048839) (lf 3424565) (lf 4765048839) (lf 4765048839)) (node (lf 88858040197222780681601030) (lf 15435874371) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 141300197744817) (lf 66527500754985)) (node (node (lf 7674638256168252850312) (lf 3342701) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906349229) (lf 1794243) (lf 7584210991)) (node (node (lf 13745439023113) (lf 10201096216) (lf 13745439023113) (lf 13745439023113)) (lf 3959857203) (lf 761925) (lf 8389599349)) (node (node (lf 53328528793629) (lf 1925155) (lf 53328528793629) (lf 53328528793629)) (lf 68723839311901) (lf 6376087639) (lf 210014909087806))) (node (node (node (lf 9739988966106397196292) (lf 3473729) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322021408760414342) (lf 136353804124246) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 811075) (lf 15638257833)) (node (node (lf 3556941843) (lf 3375481) (lf 3556941843) (lf 3556941843)) (lf 16040468655) (lf 15906480325) (lf 62129722499121)) (node (node (lf 1269787) (lf 100066027552796) (lf 1269787) (lf 1269787)) (lf 11363716799950764785700) (lf 1108007568553951382) (lf 16712130791)) (node (node (lf 88521357598865) (lf 126455112319016) (lf 88521357598865) (lf 88521357598865)) (lf 139101174472877) (lf 6510321745) (lf 3260675)))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 12214362166) (lf 55528357437477) (lf 55528357437477)) (lf 4228309039) (lf 9003074085041039229092)) (node (node (lf 86321394720901) (lf 3490135) (lf 86321394720901) (lf 86321394720901)) (node (lf 1044931881915957384) (lf 16107044971) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 14430036103) (lf 2056427)) (node (node (lf 30238247673863) (lf 3506559) (lf 30238247673863) (lf 30238247673863)) (lf 62126769446953) (lf 8781650092566125265038) (lf 9445818463007429755056)) (node (node (lf 88521223397525) (lf 13087522846) (lf 88521223397525) (lf 88521223397525)) (lf 855784546461073558) (lf 14967070875) (lf 1007707))) (node (node (node (lf 13221601413) (lf 3522857) (lf 13221601413) (lf 13221601413)) (node (lf 6641602578041397330052) (lf 126456722931776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356260913) (lf 9076870068535266394310)) (node (node (lf 927837190414786694) (lf 3539301) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094042157) (lf 127556637982856) (lf 139104396091565)) (node (node (lf 118209782161559) (lf 15771762704) (lf 118209782161559) (lf 118209782161559)) (lf 106114751733905) (lf 1728595) (lf 2056439)) (node (node (lf 105014166282395) (lf 12886237248) (lf 105014166282395) (lf 105014166282395)) (lf 9224227824150620029082) (lf 139103053766813) (lf 141304224653533))) (node (node (node (lf 10134610055) (lf 3359031) (lf 10134610055) (lf 10134610055)) (node (lf 96218610196615) (lf 16107044931) (lf 96218610196615) (lf 96218610196615)) (lf 141300197728417) (lf 66528037642281)) (node (node (lf 1812111379) (lf 3375473) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 5436448837) (lf 110620845065368920025317422)) (node (node (lf 2214797333) (lf 125354526933016) (lf 2214797333) (lf 2214797333)) (lf 92484965266054652776169490) (lf 12544308438262308438036) (lf 8389566565)) (node (node (lf 53330676293663) (lf 16643981347) (lf 53330676293663) (lf 53330676293663)) (lf 95509714830349899919622172) (lf 6375989279) (lf 141304224751857))) (node (node (node (lf 92919001325703) (lf 3227973) (lf 92919001325703) (lf 92919001325703)) (node (lf 22542605918217) (lf 876640) (lf 22542605918217) (lf 22542605918217)) (lf 1859779) (lf 16712016101)) (node (node (lf 3556974613) (lf 3473785) (lf 3556974613) (lf 3556974613)) (lf 12819226767) (lf 15906480269) (lf 13577312605488242360368)) (node (node (lf 10404369013426366930962) (lf 117658213859356) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 11363716799950764670996) (lf 991319) (lf 16577781943)) (node (node (lf 106113677893785) (lf 136350717116456) (lf 106113677893785) (lf 106113677893785)) (lf 139100905971869) (lf 6913040483) (lf 3416479)))) (node (node (node (node (lf 873787397950718084) (lf 3522847) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894341157) (lf 125356540198966) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405471) (lf 9003074085041038983332)) (node (node (lf 112711552966797) (lf 3318163) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433773) (lf 16912449643) (lf 1433773) (lf 1433773)) (lf 127007486173319) (lf 62129722662957)) (node (node (lf 30238650327047) (lf 86871082516496) (lf 30238650327047) (lf 30238650327047)) (lf 106114751783081) (lf 62128917192781) (lf 1007715)) (node (node (lf 6936696433977169445004) (lf 126454441230366) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1107989974220062870) (lf 68725987057755) (lf 16980598971))) (node (node (node (lf 7231862348606289805445) (lf 3260715) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368103) (lf 136352327729216) (lf 1368103) (lf 1368103)) (lf 1441187619047702576) (lf 9076870068535266164902)) (node (node (lf 26939175854089) (lf 3457383) (lf 26939175854089) (lf 26939175854089)) (lf 7315365933) (lf 12175328519692063703106) (lf 9298240007368016167084)) (node (node (lf 100615985488007) (lf 85772107743256) (lf 100615985488007) (lf 100615985488007)) (lf 7084346957107568115856) (lf 14698602707) (lf 2056419)) (node (node (lf 7010483411371519295630) (lf 14362001443) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 68723839311931) (lf 138553297830044) (lf 9445872513900345131196))) (node (node (node (lf 13356032135) (lf 3506487) (lf 13356032135) (lf 13356032135)) (node (lf 127004935774343) (lf 16912449603) (lf 127004935774343) (lf 127004935774343)) (lf 1153027620231151776) (lf 132506789404901)) (node (node (lf 14161191059) (lf 3482023) (lf 14161191059) (lf 14161191059)) (lf 3154436111) (lf 6241755205) (lf 131407143362735)) (node (node (lf 88520954929289) (lf 131951596797976) (lf 88520954929289) (lf 88520954929289)) (lf 12550856883) (lf 6376054855) (lf 7852564533)) (node (node (lf 53330676293661) (lf 98967321215016) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472891) (lf 122610177982622) (lf 141304157634800))) (node (node (node (lf 9731907717) (lf 3342663) (lf 9731907717) (lf 9731907717)) (node (lf 10920940888539839889416) (lf 16912449632) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 11953940561512599404548) (lf 136905372803241)) (node (node (lf 86321931657363) (lf 3375485) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 6376005711) (lf 132507192107185)) (node (node (lf 102814874558611) (lf 10469859356) (lf 102814874558611) (lf 102814874558611)) (lf 1098977826827436180) (lf 8120885273) (lf 141303956300009)) (node (node (lf 864779649745649808) (lf 12080144436) (lf 864779649745649808) (lf 864779649745649808)) (lf 35738356244535) (lf 55531981545509) (lf 3383707)))) (node (node (node (node (lf 2483200005) (lf 3309861) (lf 2483200005) (lf 2483200005)) (node (lf 95119098552453) (lf 131953610063926) (lf 95119098552453) (lf 95119098552453)) (lf 105015911309471) (lf 13208364209916567371846)) (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (node (lf 1433763) (lf 138555109113976) (lf 1433763) (lf 1433763)) (lf 15637995717) (lf 68726792429613)) (node (node (lf 87421443301523) (lf 98965710602256) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607919) (lf 16174948559) (lf 811059)) (node (node (lf 8117414155484147122316) (lf 138549069316126) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4094124083) (lf 6510321741) (lf 14020088513050675347548))) (node (node (node (lf 4764803079) (lf 3178801) (lf 4764803079) (lf 4764803079)) (node (lf 56628540153895) (lf 786499) (lf 56628540153895) (lf 56628540153895)) (lf 1441187618913386528) (lf 66527500755045)) (node (node (lf 6493974569610265067656) (lf 3309929) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992677) (lf 1925325) (lf 7584211047)) (node (node (lf 6715326495144419672198) (lf 92369177608216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8855301943827497287824) (lf 761939) (lf 1859763)) (node (node (lf 8191210140077751713934) (lf 15301640227) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 35738221977629) (lf 53332690001951) (lf 9445872510601273245884))) (node (node (node (lf 22541666164743) (lf 3350935) (lf 22541666164743) (lf 22541666164743)) (node (lf 127005875298439) (lf 126458199326806) (lf 127005875298439) (lf 127005875298439)) (lf 1597507) (lf 136905372803303)) (node (node (lf 12013756563) (lf 3391859) (lf 12013756563) (lf 12013756563)) (lf 7449468943) (lf 14027432133) (lf 1076488969238724782)) (node (node (lf 87971199107220) (lf 10469269532) (lf 87971199107220) (lf 87971199107220)) (lf 1482805) (lf 118211661586583) (lf 16712114357)) (node (node (lf 87045020344130017658339344) (lf 13087604776) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557138605) (lf 53332690051153) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 3293515) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104984289447) (lf 131956697071716) (lf 128104984289447) (lf 128104984289447)) (lf 125907840311429) (lf 1925227)) (node (node (lf 99516339658901) (lf 3473789) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622097) (lf 7449862223) (lf 132507057660081)) (node (node (lf 837756402579759250) (lf 138548935098396) (lf 837756402579759250) (lf 837756402579759250)) (lf 1396149973036711974) (lf 8120967193) (lf 140754200477940)) (node (node (lf 417827) (lf 125356405981236) (lf 417827) (lf 417827)) (lf 4362592311) (lf 107598678058756990325784612) (lf 3244303))))) (node (node (node (node (node (lf 1335429) (lf 3277083) (lf 1335429) (lf 1335429)) (node (lf 1859747) (lf 136351522422836) (lf 1859747) (lf 1859747)) (lf 4228341815) (lf 130307497435301)) (node (node (lf 15944059559941) (lf 3490133) (lf 15944059559941) (lf 15944059559941)) (node (lf 1044931881915957412) (lf 131956831289446) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 14430101703) (lf 1941739)) (node (node (lf 1237015) (lf 3408255) (lf 1237015) (lf 1237015)) (lf 35737416605713) (lf 16040714439) (lf 8892402629997261095088)) (node (node (lf 85837127663781805736280084) (lf 100066161770526) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015642841255) (lf 14967087323) (lf 1024123))) (node (node (node (lf 13221568645) (lf 3424553) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 117660629778496) (lf 99517413499013) (lf 99517413499013)) (lf 864796144030826654) (lf 13208364209366475784230)) (node (node (lf 96217938927759) (lf 3424613) (lf 96217938927759) (lf 96217938927759)) (lf 1053944579064430754) (lf 15638077637) (lf 132507057823949)) (node (node (lf 118208171548823) (lf 9664462864) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766673) (lf 132505178579089) (lf 2007267)) (node (node (lf 86441664369572614550798350) (lf 12214255651) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 12819325083) (lf 8389369933) (lf 14020088509751603462204))) (node (node (node (lf 10134560903) (lf 3473717) (lf 10134560903) (lf 10134560903)) (node (lf 88859811084653856798556166) (lf 15436636262) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 141300197744801) (lf 66528037642341)) (node (node (lf 7674638256168252833928) (lf 3211631) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906218125) (lf 1925339) (lf 7449927759)) (node (node (lf 1677910037) (lf 13087473688) (lf 1677910037) (lf 1677910037)) (lf 3557187603) (lf 761877) (lf 8121131109)) (node (node (lf 35736342749209) (lf 1925283) (lf 35736342749209) (lf 35736342749209)) (lf 68723570810925) (lf 6376087583) (lf 210014908956734))) (node (node (node (lf 84122371432583) (lf 3506497) (lf 84122371432583) (lf 84122371432583)) (node (lf 8486322024707295297670) (lf 138552827412566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1614019) (lf 136905372803301)) (node (node (lf 29139004497941) (lf 3408249) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 13758931085) (lf 13577312605488510992464)) (node (node (lf 17044376608787) (lf 105563585773596) (lf 17044376608787) (lf 17044376608787)) (lf 11363716799950764785684) (lf 1108003719927611542) (lf 16712130775)) (node (node (lf 106113677910169) (lf 11275165736) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472861) (lf 6510321697) (lf 3293443)))) (node (node (node (node (lf 1597575) (lf 3522845) (lf 1597575) (lf 1597575)) (node (lf 29139809902597) (lf 13087719478) (lf 29139809902597) (lf 29139809902597)) (lf 4228309023) (lf 8707908163813707907236)) (node (node (lf 95118293082253) (lf 3227993) (lf 95118293082253) (lf 95118293082253)) (node (lf 1044931881915941000) (lf 16108052592) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 15503777927) (lf 1941613)) (node (node (lf 47832447000599) (lf 3539327) (lf 47832447000599) (lf 47832447000599)) (lf 62125695639569) (lf 1712209) (lf 1007733)) (node (node (lf 121506840682651) (lf 117658348077086) (lf 121506840682651) (lf 121506840682651)) (lf 1107989974220161190) (lf 9224371956933029675162) (lf 1007675))) (node (node (node (lf 11074183301) (lf 3162411) (lf 11074183301) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 12885778496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356260897) (lf 9076870068535266394278)) (node (node (lf 927837191354318991) (lf 3359079) (lf 927837191354318991) (lf 927837191354318991)) (lf 7315267629) (lf 127557309087880) (lf 132507057627309)) (node (node (lf 100615985488019) (lf 131951059927056) (lf 100615985488019) (lf 100615985488019)) (lf 132504104607913) (lf 712787) (lf 2023651)) (node (node (lf 88521357582479) (lf 1597475) (lf 88521357582479) (lf 88521357582479)) (lf 1548349) (lf 139103053652125) (lf 141304224653501))) (node (node (node (lf 11208351879) (lf 3408183) (lf 11208351879) (lf 11208351879)) (node (lf 127005338443943) (lf 16107724912) (lf 127005338443943) (lf 127005338443943)) (lf 141300197630113) (lf 13282196226605860044900)) (node (node (lf 10134659219) (lf 3408241) (lf 10134659219) (lf 10134659219)) (lf 4228259887) (lf 6241787981) (lf 132507192058063)) (node (node (lf 2214797321) (lf 126454038577176) (lf 2214797321) (lf 2214797321)) (lf 12282405043) (lf 1761367) (lf 1024117)) (node (node (lf 35736342732825) (lf 16644333688) (lf 35736342732825) (lf 35736342732825)) (lf 95509714816837451367415836) (lf 122610245099679) (lf 141304224751809))) (node (node (node (lf 10268778631) (lf 3211591) (lf 10268778631) (lf 10268778631)) (node (lf 10920688686960707141640) (lf 1925216) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1613893) (lf 136904835899561)) (node (node (lf 29139004465157) (lf 3539321) (lf 29139004465157) (lf 29139004465157)) (lf 16040583343) (lf 8707854109071898083468) (lf 13577312604388730732592)) (node (node (lf 87421711769747) (lf 10469769244) (lf 87421711769747) (lf 87421711769747)) (lf 846776247694688404) (lf 712729) (lf 16577650871)) (node (node (lf 106113677893777) (lf 138549740404776) (lf 106113677893777) (lf 106113677893777)) (lf 139100905906333) (lf 15504023779) (lf 3449251)))) (node (node (node (node (lf 1089541) (lf 3293473) (lf 1089541) (lf 1089541)) (node (lf 55528894275589) (lf 126456051843126) (lf 55528894275589) (lf 55528894275589)) (lf 106115691372719) (lf 1892455)) (node (node (lf 918828891648401540) (lf 3375457) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1417379) (lf 16913358972) (lf 1417379) (lf 1417379)) (lf 127008023044231) (lf 68727060930637)) (node (node (lf 47832447049751) (lf 9663963152) (lf 47832447049751) (lf 47832447049751)) (lf 97318524493969) (lf 53331750395921) (lf 1007699)) (node (node (lf 8117288054694580748428) (lf 15771877406) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9076653868811560468630) (lf 8389369947) (lf 16846119099))) (node (node (node (lf 1105927) (lf 3309867) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 138551351017536) (lf 30239724216359) (lf 30239724216359)) (lf 1441187619047702560) (lf 9076870067985174806694)) (node (node (lf 26940249612297) (lf 3506535) (lf 26940249612297) (lf 26940249612297)) (lf 11879686309) (lf 1695949) (lf 8855504637150434525356)) (node (node (lf 118208171532423) (lf 86871619387416) (lf 118208171532423) (lf 118208171532423)) (lf 8855301943827497320616) (lf 14430134419) (lf 2056403)) (node (node (lf 8191075032088930599054) (lf 14362632278) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 68723570860085) (lf 1826911) (lf 9445872513900345000124))) (node (node (node (lf 7305658333200028598407) (lf 3522871) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 16913031292) (lf 100617059360903) (lf 100617059360903)) (lf 9445602264933595480224) (lf 136904835916005)) (node (node (lf 10403111059) (lf 3506545) (lf 10403111059) (lf 10403111059)) (lf 7449468967) (lf 7315497029) (lf 1080995317913796814)) (node (node (lf 88520954912905) (lf 136349643374616) (lf 88520954912905) (lf 88520954912905)) (lf 12282388627) (lf 6376054807) (lf 958517)) (node (node (lf 35736342700049) (lf 100066832859176) (lf 35736342700049) (lf 35736342700049)) (lf 103916399665309) (lf 122610177917086) (lf 141304157569216))) (node (node (node (lf 92919001325701) (lf 3162443) (lf 92919001325701) (lf 92919001325701)) (node (lf 10920940892388331929608) (lf 126459138850916) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 15369609413) (lf 16175145129)) (node (node (lf 99516071190675) (lf 3391869) (lf 99516071190675) (lf 99516071190675)) (lf 35737416622121) (lf 7449747535) (lf 141303419363537)) (node (node (lf 120407060603027) (lf 15771861020) (lf 120407060603027) (lf 120407060603027)) (lf 9002857884217955877012) (lf 991329) (lf 141303956283625)) (node (node (lf 1335331) (lf 13087703092) (lf 1335331) (lf 1335331)) (lf 4362592315) (lf 59930430971941) (lf 3178761)))) (node (node (node (node (lf 4630683653) (lf 3211559) (lf 4630683653) (lf 4630683653)) (node (lf 125905692598437) (lf 136351656640566) (lf 125905692598437) (lf 125905692598437)) (lf 105015642808479) (lf 13208364209916567371814)) (node (node (lf 25840603766799) (lf 3514795) (lf 25840603766799) (lf 25840603766799)) (lf 1532079) (lf 13356277897) (lf 110016382146554406048989228)) (node (node (lf 100615582834835) (lf 100065222246416) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849681) (lf 14027448465) (lf 679987)) (node (node (lf 8117414157133615890572) (lf 11274616867) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4228341787) (lf 8389402717) (lf 14020088513050675347516))) (node (node (node (lf 1543626759) (lf 3227955) (lf 1543626759) (lf 1543626759)) (node (lf 56627600613383) (lf 1597536) (lf 56627600613383) (lf 56627600613383)) (lf 106115691421873) (lf 57731273498665)) (node (node (lf 7674566190327676371080) (lf 3342697) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11611185293) (lf 1695939) (lf 62129856897103)) (node (node (lf 7895918115861830975622) (lf 98966247473176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8855301943827363070096) (lf 680005) (lf 1728691)) (node (node (lf 1318945) (lf 15302156388) (lf 1318945) (lf 1318945)) (lf 68723839311925) (lf 6510338127) (lf 8255168575))) (node (node (node (lf 22541129293829) (lf 3375425) (lf 22541129293829) (lf 22541129293829)) (node (lf 6715398561535624495238) (lf 14362173526) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 565315) (lf 16175145191)) (node (node (lf 7748434236364146507923) (lf 3473779) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 91277957943850287122137102) (lf 15906513101) (lf 1974385)) (node (node (lf 84122707067016) (lf 10940022812) (lf 84122707067016) (lf 84122707067016)) (lf 33538661834789) (lf 122609976533143) (lf 16980549861)) (node (node (lf 88521357631641) (lf 117659019165736) (lf 88521357631641) (lf 88521357631641)) (lf 106115557138589) (lf 53332690051105) (lf 3195139))) (node (node (node (lf 10268844169) (lf 3342667) (lf 10268844169) (lf 10268844169)) (node (lf 128104447402121) (lf 136354743648356) (lf 128104447402121) (lf 128104447402121)) (lf 1026932878448541828) (lf 893035)) (node (node (lf 99516071190661) (lf 3506557) (lf 99516071190661) (lf 99516071190661)) (lf 62126769446959) (lf 14027448519) (lf 141303419314385)) (node (node (lf 981871590655615122) (lf 10603487262) (lf 981871590655615122) (lf 981871590655615122)) (lf 1396149973036711958) (lf 1549304248956272664) (lf 136905708437736)) (node (node (lf 811043) (lf 126455917625396) (lf 811043) (lf 811043)) (lf 35738356146207) (lf 107598678076771388835266596) (lf 3211543))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15dc54fc56d14b1 0xe3439983949543 0xdbc3958378871b 0xe561a7839086df) (w 0x103c551c7870f8d 0x2a9e38b87c6954b 0x233c452c8f91149 0x2aae27380969553)) (q (w 0x1ee63de87250f71 0xdca3dec0ed06cd 0x24144264aad87be 0x2ac62e18aa4955f) (w 0x2264559c8f911ed 0x139c271819c956b 0x183c393861489c7 0x103411b837c8c1f))) (q (q (w 0x206441982190526 0x1f6c3f087dd0fc6 0x9ec22846158002 0x1ccc39e862e9033) (w 0x2ae635e87c4956f 0x3460c680d102f9 0x1f1c0c6c71906fd 0x1fc448488551577)) (q (w 0x222e445888d0fde 0x45c55ec34306fd 0xd641ab8420957f 0x2b0e48289029583) (w 0x1e843e38ac591ea 0x2b263c385cb158f 0x2b2e08e81230029 0x158e2b187310ad1)))) (q (q (q (w 0x1e742b4cab3119d 0x240c3e44acd8dce 0x1d8454e4acf8fea 0x1f3c5144ad18eba) (w 0x1e0c56aca7515a7 0x2b6639687b295af 0x105620a841b054d 0x187220dc1e702c1)) (q (w 0x24144724adb8bda 0x2b3c42f4add9206 0x202a219c433159f 0x2182405c84511d6) (w 0x1c8c3c04adf91f2 0x23cc43c47818f06 0x2b860f389908f07 0x241444b4ae382c2))) (q (q (w 0x236c3904ae59206 0x1d943bf48db8fea 0x2ba6475884495cf 0x2bae3f688990bd1) (w 0x1dca576c6410dd9 0x2b8c5144aef8e22 0x2bc6246805695c7 0xdf4579caaf1081)) (q (w 0x2bde33c878095eb 0x255a57cc8f91105 0x182a57dc94d0cda 0x202c1b54afd8d4a) (w 0x94c319480b8316 0x18ca57fc48b0ed6 0x227c44e4b018916 0x2c0e56f8842913b))))) (q (q (q (q (w 0x2434582c89d0bd1 0x2c263b78390960f 0x220a585c48b0acd 0xda2441c54d15d6) (w 0x641b44aeb95ea 0x2c363ac877c95eb 0x1f12442c8eb1109 0x218421e4b0f8f0e)) (q (w 0x88c53d82a69623 0x158a589c2010436 0xff43e34b15891a 0x217a58cc787162f) (w 0x18f45344b1b920a 0x2c7e42f843a963b 0x1f14590c9030fea 0x2c960f6895a9647))) (q (q (w 0x217a593c90511e9 0x19cc3c04b29955e 0x2cb639983729657 0xa9a3ffc7ff0235) (w 0xb541be4b2f8642 0xff421d42d585b2 0x2cc60ef81b685b3 0xda2599c84d06f9)) (q (w 0x1c643e14b358686 0xdb43898362966f 0xdb648288cc86c7 0x2cee3768b39915e) (w 0x2cf63ae87591411 0x19e459fc7690efd 0x2d0e35287b89683 0x20325a2cb290875)))) (q (q (q (w 0x225443e47f18fe2 0x203614984b5106e 0x281a5a3c7670ef9 0x1df25a4c7610eb2) (w 0xd4c1b94b4b8ed2 0x2d3e33c877e969b 0x525a8c32f08a5 0xf843db4b53891a)) (q (w 0x1fac41c4b558ec2 0xd0c57548398526 0x2a9e553854c95d7 0x1dfc5abc7290acd) (w 0x239a5acc767091a 0x17f25adc84311f2 0x2b945524b5d8e3a 0x1af43e44b5f8bd2))) (q (q (w 0x2d8e0ef898296c3 0x2d9625684dd095d 0x210a5b3c2b7054d 0x294c00a4b6991f2) (w 0x1ca43db4a53939e 0x16bc35587b896d7 0x2dbe246856696db 0x2dc64aa86471299)) (q (w 0xdca5b9c58d0bad 0x92c1c64b7587da 0x2c6e58d890296ef 0x10f25bccb210f91) (w 0x18ec5664b7b9606 0x2df63c386910d7a 0x2562443c89f110d 0x11a45a94b7f8b3e)))))) (q (q (q (q (q (w 0x2e06197828e96a7 0x28a25c1c73f0acd 0x77c4c84b8583da 0x804101828a970f) (w 0x2e2e34787b89713 0x218c474c8eb11d1 0x10ec5c7c773171b 0x2e4e48288ae9723)) (q (w 0x1e343e34b959146 0x1cc439f8392972f 0x2e6e38c87c69733 0x240a41bc8370525) (w 0x2e763e2836d86da 0x2e7e33282550519 0x1eca5d0c5070db9 0x5dc2c74ba38e56))) (q (q (w 0x1aec3e445398a72 0xc8410d828e974b 0x7b407e8162974f 0x26044c680149753) (w 0x49c0958121131b 0x28ec565898e9757 0xe4a5d6cbab136e 0x8144d48baf8ede)) (q (w 0x1d845ba4bb18406 0x6b406f4b75869e 0x19dc197828c835b 0x7b41f3845a9767) (w 0x2ede5948436976b 0x23ea5dccae911f5 0x2ee43d04bbb91d6 0xc345bd8362977b)))) (q (q (q (w 0xff421b4b7b8422 0x210c3f68861177f 0x1e825e0c34306ce 0x1f3c5134bc38b4a) (w 0x2f161e483bd14ce 0x24925e3cb0306cd 0x1fc0ad4bc98616 0x2f363148ae69797)) (q (w 0x1fbc3c388fb0f41 0x1e1c3d04bcf908a 0xbd40df843c97a3 0x277c041828f02c6) (w 0xd9407082090422 0x14a44924bd386ce 0x2f5617a830b0e0e 0x9bc0df805902c5))) (q (q (w 0x1a3c5318bd5087a 0x15242fe85ff0c92 0x277c108836301c2 0x1c741a18a1104a6) (w 0x2114453823517a6 0x1fb43f7882510c2 0xefc5e888f711f6 0x2f560e985e897a7)) (q (w 0xcb437589250f82 0xa3c4b6850f05ea 0xc401780fb0962 0x41c5658163070a) (w 0x2ac44c7841b03ce 0x20c1298a110686 0x582565c2350406 0x15241b44bd780fe))))) (q (q (q (q (w 0x19242fd86010e3a 0x229c56589df0422 0x240c44c88cf108a 0x1fd43f687ef109a) (w 0x1e7447a88f711f6 0x1f4c53187870d22 0x167c3c08bd3144e 0x1d6c53389f914b6)) (q (w 0x2f343a187590eba 0x18a4234848b1292 0x1e7a3f7c5790c56 0x2abc47a48458f0e) (w 0x10dc2f387a09597 0x2134482885f11ea 0xefc3c383fd06fa 0x2b2c1be45e78ea2))) (q (q (w 0x2b2e3c383fd0f42 0x23d43fa89031545 0x2f4e3c38ac6979b 0x21345ecc3fd06f9) (w 0x2edc1be4bdb8fea 0xef41a18bb787fa 0x2b7e56f88f697bb 0x23e44124bdf886e)) (q (w 0x2f8e1388be19086 0x58a5f2c0e102bd 0x41c2ad4be781f6 0x209c475886297d3) (w 0x2fb627286b897d7 0x174a3f7c56b0fdd 0x6ec0da85050b1a 0x2f6e5ed885e8ba7)))) (q (q (q (w 0x1e5c3a04bef85b2 0x1e843f9890097e3 0x2fd60ea8bb697e7 0xf242d28bbd06c9) (w 0x2fe63c38bf78ea2 0x24da5fac3bd17e9 0x1e0c4634bfb839a 0x10ea3c1c6cd096a)) (q (w 0x2142463c1cd0806 0xdf4428c90911d6 0x238c3f04bfd8f8e 0x3006000883317ff) (w 0x209a601c3eb054d 0xf64601482791d6 0x45ff887a9807 0x23dc3d04bff896a))) (q (q (w 0xd0c1b24c058fda 0x302647b879e980f 0xdd2605c7150bf5 0x1fd45994c0d869e) (w 0x5cc2d6858e9667 0x3046358860a981f 0x304e1ac87950e81 0xdf260ac71d06f9)) (q (w 0xfbc1534c178686 0x8442fe43db87b6 0x6dc1d384209833 0x1fac3f444218376) (w 0xaec37d8bec8fd3 0x88c306828f0c22 0x107415e82a68fd7 0xd3c1ca837506e6))))))) (q (q (q (q (q (q (w 0x306e21587d697db 0x2d32446c89f1119 0x8441384b4d81f2 0xa9a60fc649183b) (w 0x4045ba4c2186aa 0x30963c3879c9847 0x2ff2613c3fd182d 0x1e4c3a04c2987fa)) (q (w 0x30b62078bfc9857 0x1152617c7870b86 0x23d43d04c318826 0x30d63ad87789867) (w 0x10da61bcbdf0f41 0x30ee1b38c399606 0x10f461ecadf0f3d 0x1e7a61fc3bf0ea2))) (q (q (w 0x1fb46044c418d32 0x310e370879e9813 0x116c22c83e30829 0x3a44b14c4583c6) (w 0x311e3ae877a81d3 0x2442c88511f5 0x114a3f0c7e30fc2 0x6e23f1c2e705c2)) (q (w 0x170c4c74c4982e2 0x14d45f84c4b8b76 0x3136347870697e3 0xe42627c4d70f39) (w 0x314610182591842 0x280a629c34f06e1 0x1fcc4164c55869e 0x315e3f98856905b)))) (q (q (q (w 0x93c1534c5986fa 0x31760b8819a98b7 0xa4a3f9c7f31095 0x8a46294c019802) (w 0x20ce419829298bf 0x12d2630c7150bf1 0xf44153487b90f6 0xfa41eb82a698c7)) (q (w 0x234e46a88d298cb 0x14dc6094c679136 0x31a61868c1e9827 0xdca635c8a51049) (w 0xaf41b94c6d805e 0x1d5c076836898df 0x3a607680e898e3 0x2c5a06ec0dd06b5))) (q (q (w 0x240c5ec835b8e32 0x2eda3fac7f5109a 0x2340cf4903875e 0x31d6359860c98e7) (w 0x263bc10b0705 0x20a23edc7dd0fb6 0x7f463847dd91aa 0xf1421b482983f2)) (q (w 0x1fb447b8bd098f3 0x31f65df8c7b90c2 0xe0a63fc3550759 0x16844b24c8187f6) (w 0x32161a183809907 0x2b22643c50f0961 0x2fcc4344c89881e 0xff43898c3697e7))))) (q (q (q (q (w 0xe4261bc787176e 0x1c643d04c8b8e56 0x210c47b8c8d86ce 0xcac06147ed8fda) (w 0x210e2dd89de8657 0x1e8a47bc16f01bd 0x212464647a38f0e 0x1092647c75111fe)) (q (w 0x208a648c16f02ea 0x21364268c93920a 0x57264ac1bf02c5 0xd0c6174c9783be) (w 0x326e1fd8c169933 0x1e7264ecc3906c9 0xf1c3cf4c9f8d22 0x20c0b14ca18d32))) (q (q (w 0x3296185843c9947 0x1dfa653c3c912cd 0xf746314ca98eba 0x1f0c1b686e898c7) (w 0x2bce57983669957 0x10ec656cb290705 0x32c60ef8ca2995f 0x32ce2e584030f8d)) (q (w 0x17ea65ac1250721 0x32e61b48cb78e3a 0x21ac475884b114e 0xda2425c90111f6) (w 0x17ec300871d0a96 0x23d442088a30f3a 0x1a4432482110ea2 0x32f617480b09977)))) (q (q (q (w 0x318a5cecb9d0dd1 0x32fe22c84550636 0x1ccc3da860306e1 0x1d743c0877d0e5a) (w 0x1ce415b83708c07 0x1f0a660c2bb0f6a 0x5ac4064cc38d7a 0xdb43764cc582d2)) (q (w 0x2422664c7c3198f 0xa642124ccb91d6 0x17bc3194ccd852a 0x229a667c7650cae) (w 0x33463cf8bbb9776 0x31b61a78c6d18a5 0x4cc669c5370acd 0x4cc5294cd58ede))) (q (q (w 0x336638a879c99af 0x2a5c6314cdb8bf2 0xf8c1534cdd87c2 0x19b425743d387a6) (w 0x1e7c59388ae87c7 0x1d342f686910c3e 0xd441178370964f 0x1541c94cdf8532)) (q (w 0x141c36d4ce180a6 0x1b1c364880c99c7 0x339e2d48bd099cb 0x33a63748b390c39) (w 0x2342675c6610efd 0x33b645986e911d6 0xe44677c2e704c5 0x187a678c73f1732)))))) (q (q (q (q (q (w 0x582676c69119da 0x33846774cf38092 0x4b42b383930722 0x1e1c35e8b2699df) (w 0x17b435e8cec964f 0x58c012837499db 0x172c5524cf581fe 0x1f2c38c838499ef)) (q (w 0x23ac46a890910a6 0x1ba23e5c8b3116a 0x1af430e4cf99552 0x116c20b83d299f7) (w 0xf4c6184cfd88b2 0x33f4194831d054e 0x33f635e86e89863 0xe1267fc7150c39))) (q (q (w 0x187c435871d10ae 0x172c67b87cb121e 0x1e923e5c40f022e 0x229a42bc54d110a) (w 0x2eec2fd488591d6 0x1d3434e820d0f4a 0x34063398a8e914f 0x1ed2681c6731409)) (q (w 0x332c4594d058d1e 0x33263c38cc89997 0x115422d83290829 0x22d646a88b49a0f) (w 0x2ec2453c3cb114d 0x33be6778d09825a 0x2f9a457cc93115d 0x27c6624c9380f2)))) (q (q (q (w 0xf242d48ac8813f 0x3436348879e9a17 0x343e2db83f31545 0x4b42b386290725) (w 0x22a646a88a89a23 0x344e0b0802302b9 0x195c68ac75b0efd 0x19743c04d178eca)) (q (w 0x346e07e836e9a33 0x318c20a82e108b1 0xc9c20a4d1d87ba 0xbca68fc45508b6) (w 0x347420a831b014e 0x347668f83dd18c6 0x104c20b8329054d 0xe3a690c45508b6))) (q (q (w 0x5c41d64d2384b2 0x17b423785fc82e3 0x8c012836e9a4b 0xe24028825e9a4f) (w 0x1a943da4d2985ce 0x34b635e861e9a57 0x18ca5b3c2e316cd 0xd445b34d2f8096)) (q (w 0xde622d837306f2 0x34c63ce85690ddd 0x34ce393873d06e1 0x34d6393873d06e9) (w 0x33123f4c7e90001 0x7040c3818b0112 0x34de2d48c88998b 0x115269cc7871a61))))) (q (q (q (q (w 0x298269dc3af07e6 0x34fe0968d3d8ada 0x1f2a6a0c25d0725 0x45c4cc47cb8d7a) (w 0x29c0dd4d43943a 0x351e1d184249a8b 0x1e826a4c4031591 0x8ac1ba4d4b8b52)) (q (w 0xbac1c74d4d8ec6 0xe5417383929a9f 0x1af42194d51869e 0x354e2f6861e8867) (w 0xe52691c76d1a45 0x35446a34d558eda 0x123c2574d47872a 0x31be63783749aaf))) (q (q (w 0x50600280030281 0x10ca6acc30d0865 0xe326adc5cb0806 0x357e11a8d5d87e6) (w 0x3586186830b125d 0xf142d4874f1a91 0x2fce5f984389a93 0x10e4434c86b10d1)) (q (w 0xb841c64d63921e 0x359e2f686229acb 0xdcc6a88bed1a8d 0xb043dc4bed869e) (w 0x244418789549ad3 0x1436054850c9ad7 0x35b6499830f1535 0x35be024804f0179)))) (q (q (q (w 0x40a6b8c0d50e81 0xe3a081c00b0006 0x332c3e44d7380a2 0x22ce47588b29aeb) (w 0xa9a475c37b1a11 0x18b26bbc3e507aa 0x359422c4d798bde 0x1d446854d65882e)) (q (w 0x24841878a329a17 0x1e1c6b18cb29af7 0x21ac40a4d7d8806 0x35fe3c38cb2902b) (w 0x2c866bf84031641 0x36063d987350c25 0xde439c86870f69 0xde61f0845506e6))) (q (q (w 0x360e01582bf045d 0x32f2555c02d1555 0x80c6944cbd809e 0x360e1008d829a53) (w 0x982132c20304c9 0x1a2436e42618406 0x1b5e34486d68dbb 0x1b6224cc4690931)) (q (w 0x11b42f846d98d12 0x14ee235853a8be3 0x97a23fc46708fd 0x80c133425f8406) (w 0x98e101826284cf 0x1ada36dc6890db5 0x1a1c35c46b78d0e 0x1ad634386b48d73)))))))) (q (q (q (q (q (q (q (w 0x8b2117c201045d 0x804118422d8402 0x8ce10082328463 0x314a5d0c6891741) (w 0x1da41ca4d858eba 0x30363ae8c0c9b0f 0x311a06ec3ab01b9 0x8045b343ab8ed2)) (q (w 0x311e3448ce296cf 0x1a8a556c0fd1559 0x19fc35046a38cfe 0x1a7e33f869e8d43) (w 0x922122c1fb0489 0x7ec123424983f6 0xd360fe834c848f 0x121223ac45f08e9))) (q (q (w 0x1a04366448588c2 0x8660fc82188d9b 0x2e7a59ac74b1669 0x1d7c63a4b9f80e2) (w 0x32d63b48cb498eb 0x33aa645c7691915 0x1d2c5754ce38eca 0x362608b8c8095d7)) (q (w 0x33026c0c75f1b01 0x1d7456b43eb87d6 0x31463b68c5095af 0x337a425c7551095) (w 0x7a468f4cc18546 0x33b631d8cec99bf 0x33c2593c63b164d 0x1dac6884cf18e62)))) (q (q (q (w 0x33963408ce49a23 0x1faa68ec1e91a39 0xdec67747eb8eba 0x18560fc861499df) (w 0x23f3c7e70001 0x1f9400047df8fbe 0x1f9641782928003 0xa4a417c8310525)) (q (w 0x20ec16f4293906a 0xd3641f834c85bf 0x12d21d0c8590741 0x21e425a483190ee) (w 0x20ee43e84b4906b 0x161225ac87f0969 0x237439045859126 0x21664708720907f))) (q (q (w 0x2042390c8df0e41 0x24141d04811920a 0x161647c85848743 0xb7a41fc8f9107d) (w 0x227c40242df91aa 0x204e44f8812900b 0x1f92407c86b101d 0x23c441847e591e2)) (q (w 0x1f7e47987de9063 0x20d2417c8f3105d 0x238c3fd483591e6 0x208647188208ff7) (w 0x21c2435c8e310d9 0x238c447486d91c6 0xd36471834c90e3 0x22ea40dc8c91035))))) (q (q (q (q (w 0x232400048779192 0xa4e46482928003 0x21ca40bc895102d 0x22544484873912a) (w 0x1f9e44a87e690f3 0x202241dc8951075 0x292c00a480990ba 0x12fe25f801490bb)) (q (w 0x52235c46b0029 0x26bc00a446788ce 0x117622e801490fb 0x52234c4690029) (w 0x12e400a446d88da 0x131626280148973 0x5243fc9dd0029 0x289400a488f9486))) (q (q (w 0x224e52b80149123 0x5244aca4f0029 0x283c00a489f9476 0x232652380149177) (w 0x5246ac9470029 0x27dc00a48dd947e 0x2386491801491bf 0x132200ac96b0029)) (q (w 0x26cc26440138026 0x2600484c891c7 0x238a007c00f0991 0x271c42e44c9938e) (w 0x17c610385f090bb 0x21f206ec20501b9 0x26c422e487d83ee 0x11b6103846c88bb)))) (q (q (q (w 0x21fa471c75d18d9 0x26fc447487f9342 0x22464d68890911f 0x2252449c9d31125) (w 0x26dc44f48959396 0x22ee4d488ba913f 0x2352464c9c31191 0x26ec46e48d59276)) (q (w 0x237e4d288de91bb 0x52470c91911c1 0x1d841f5401592be 0x23c6628838c87d7) (w 0x33ba3f5c66f0fd5 0x1c741b448f38ede 0x24161088cb891f3 0x180248ccb8f0879))) (q (q (w 0x2d741b249238422 0x100c5c849478422 0xef41df897c92d7 0xd1c1a28c00935f) (w 0x31bc012822e9367 0x22944a349dd86ea 0x294a4a3c75516d2 0x2a4c004800f0026)) (q (w 0x4a408f846693ef 0x4a408f8a52941f 0x221465b8364944b 0x1e7c48088fb0fe6) (w 0x1d4410886490d22 0x28fe3a68d0c9477 0x94c521c76d0c65 0x243c62b837e948f)))))) (q (q (q (q (q (w 0x8ca525c40f19ee 0x19945cf828b056e 0x2d6c1b34a4f84aa 0x10da52bc3430ee6) (w 0xef448c4b5b971a 0x2d6e5ad87729233 0x135c4064b5d8806 0x17ec2fe867f055e)) (q (w 0x281435e89fe971b 0x283c23484ac971f 0xdd2507c11f0252 0x2e463b0834f0442) (w 0x2e7e502864713f9 0x31461df83c512c5 0x2840d2809f0351 0x2bcc55f409f8352))) (q (q (w 0x17ea636c3fb0686 0xd9438a88471152 0x8443aa86491476 0x105c22c4cb78d22) (w 0x28ec38c8cb69973 0x32de5f582709477 0x2f2677c6bb0f89 0xdc2686c2e305da)) (q (w 0x33041a88d1f805e 0xdbc6c1819e9983 0x2acc66c85fa9b17 0x2ffa66cc74d114a) (w 0x287a5ffc5330a62 0xb0435b4d8d9562 0x1ed43db837109d2 0x3002274c72d0e66)))) (q (q (q (w 0x9c26c7c239047e 0x33041b94d91846a 0xc6c1534d9386a2 0x4243f04327864e) (w 0x1af411e861e9b2b 0x16e45cb4d978bda 0x144428a84b49b33 0x367634986e69b37)) (q (w 0x354a6cfc7370acd 0xc3421e4da1847a 0x19fc34086e89b47 0x7ec0fc82709b4b) (w 0x173c29a8c0e9b4f 0x4c406f4c0f8f26 0x5bc1a98da98a6e 0x230c3514dab81f2))) (q (q (w 0xd2c1bf4dad9076 0xe42084c1091b5f 0xd3c6d8c1390832 0x192453f4db38ede) (w 0x1e543db4db58c9a 0xf3c149885a9b6f 0x36e615b822e879f 0x1f1a6ddc4e70135)) (q (w 0x36f62b287850b6e 0x1f226dfc23d0c45 0x27da6e0c40f0b86 0x33ea6e1c5d10b9e) (w 0x122c5448cfb8bda 0x4c4484dc58902 0xdf26e3c009001e 0x147c0634dc98e32))))) (q (q (q (q (w 0x372e04680750012 0x3736052808f0179 0x26f26e7c4090f8d 0x37460fc81ff0bf6) (w 0x25ca086c10d1b29 0x42c1bf4d958916 0x375609b8b149ba7 0x225c62b8ac31575)) (q (w 0x375e2f48abb9142 0x29546ecc6910bf1 0x376e22f84651482 0x19fc342879f1529) (w 0x377e3c38a3e9bbb 0x3366348859f19b1 0x2dba6f0c6850f39 0x17442b14b6f826e))) (q (q (w 0x37963c587a09bc7 0x1a446124de78772 0x4dc5294de98e9a 0x4ec66b4deb8262) (w 0xb3c16887c499af 0x37be09c85669bdb 0x19fc41888c10d41 0x37ce10482749be3)) (q (w 0xb3c1668dc91bd9 0xc4c3f2883c9beb 0x146c41888808627 0x1dac24585608a37) (w 0x20f615786a09063 0x17ea440c34f06e5 0x1c743114df78d06 0x378633f8de09bf3)))) (q (q (q (w 0x1e9a1a6c34d107d 0xed46f24dfb855a 0x1a6c2668cda9bfb 0x37fe021862299b7) (w 0x380616882cd1aa5 0x2202701c8a911d9 0x37fa702c76107c2 0x134441e4dff8082)) (q (w 0x38262f685f89c0f 0x19fc41e88391189 0x38363c787c69c17 0x10da707c48b0c59) (w 0x19fc6fb4e11875e 0x384e1fb84369bef 0x119a630cc610f3d 0x1ab41174e158066))) (q (q (w 0x386600e82749c2f 0x24009800f111d 0x37ee1578dfa9c37 0x3876109806104f1) (w 0x337270fc76f0729 0x385266ec3e113a6 0x41c2b14e158402 0x388e09c83969c43)) (q (w 0x371a712c5b70ac5 0x12047124dc79462 0xffe1ff843a9c4b 0x23b2713c78f0f89) (w 0x4c2344e29916a 0x20ec461869e9c57 0x1b3646586cc9c5b 0x384a465c86d10f5))))))) (q (q (q (q (q (q (w 0xc0441b4e13876a 0x9643174e2f85ee 0x3c44f4e318da2 0x38ce53080130012) (w 0x38d621d8beb04ed 0x159a71bcc570705 0x38e63b7848d0276 0x10da71dc869086d)) (q (w 0x16b44fb4e3d90c6 0x4e44cd4e3f8b5e 0x390e6ba8da09c83 0x37ae6f58dc30ac5) (w 0x2abc561835b06fd 0x391621d885f06b7 0x9d2723c8af04ed 0x17b411e85fd18d6))) (q (q (w 0x39265dd85f898d7 0x18fc6d084fb0c45 0x12ba725c23d0bda 0x12042b14e4d8916) (w 0x3932728c1071c9f 0x148c4fb4e4d8cbe 0x21445584e538a3a 0x2f7e5ef8bd09cab)) (q (w 0x267272bc7950f69 0x238c1174e598b86 0x333472dc75d18a6 0x38526a3cd871a8e) (w 0x315c45c4e5d801e 0x30f661e84369cbf 0x39862df85b91075 0x398e2df85b910f5)))) (q (q (q (w 0x1f22599cb331045 0x17446e34e65921e 0x391c3114e678b9e 0x391e31f85ed047a) (w 0x201642a880502a1 0x347465f82ef18c5 0xa9a66fc1e919be 0xdc268ec329063a)) (q (w 0x116a734c2050402 0x167c51041ef83de 0x257c1ef8e689cd7 0x121c2468e2a92bf) (w 0x217c557837e9c57 0x39be23c84b09cdb 0x11bc6434e718a4a 0x2b7e56f843c990f))) (q (q (w 0x1582739c48b0ac5 0x12b273ac4870ba2 0xd6a73bcb6508fe 0x1d42574e7987fa) (w 0xbac12f4e7b8a52 0x39c212fc6330c5a 0x14a42574e7180ea 0x1a2c2f84e7d80d6)) (q (w 0x12bc01384a88be3 0x3a0623f84a89cff 0x2de2722c3fd1c89 0x32ba741c4030b86) (w 0x8f471a4e85847a 0x15745d88cf09d0f 0x347c1b9455d86f6 0x11e429284aa9763))))) (q (q (q (q (w 0xebc6824d1f80ea 0x3a2672f83829a0b 0x9ac3744e8b8c46 0x3a3646985fb1aa6) (w 0x3a3e246813b0ac5 0x12aa748c53708d5 0x11ac0248e9388fe 0x3a5e048819e9d2b)) (q (w 0x30e18f80a70185 0x218a18fc40316f1 0x2a8a74cc43b1166 0x385c1b84ae595ca) (w 0x1cb439987b51762 0x3a6e3b48ca89c2f 0x1df274ec7cf0ef9 0xffa74fc3e109d2))) (q (q (w 0x380421d43ff85fa 0x42c1fd837e9d43 0x3a9602284849d47 0x3a9e1fc824106f9) (w 0x1f9c08682430701 0x1872754c8371066 0x10f2755c4f709e6 0x92c1c74307860e)) (q (w 0x32060858c809d5b 0x60a757c3bf0f3d 0x12ec2d94eb181ae 0x1f4c3c045b38b6a) (w 0x17a2759c6730b6b 0x3f41b94eb58a2e 0x1af43c38acc9d6f 0x6dc17680ac9d73)))) (q (q (q (w 0x1e1c65540ad8372 0x3aee3488cab8d7a 0x108e211829f084d 0x109e34887871739) (w 0x58407b806f10fd 0x3fc0b14b9d82ba 0x2e7475fc0791d7b 0xde63b08378973b)) (q (w 0x2e7408e812310fd 0x1d025cec9d51d7e 0x1a943d94ec18a76 0x35dc68e8cb89d87) (w 0x3502690cd2107aa 0x234c3764d418eda 0x1c5438d88569d8b 0x3b1e443854c90af))) (q (q (w 0x34ba764c12d02b9 0x1a9c3864d2f8092 0x3b3655a85e89d97 0x3b3e1c9804902bd) (w 0xefc3488e490f4d 0x4b44eb47a78eaa 0x3b4609685649c93 0x241a12bc2570719)) (q (w 0x3b4e3c38c05980a 0x3b562d283c917a5 0x58a690c7d11a41 0x3b6607d8ed780e6) (w 0x1df274ec7591d39 0x159a76dc7590f9a 0x1bba76ec12d1732 0x1bc2354edf8a32)))))) (q (q (q (q (q (w 0x3b8e3368d149dc3 0x582772c4a50acd 0x19c0f28ee78246 0x100c2e18b609dd3) (w 0x19c09581609dd7 0x3bbe28c8eb89ddb 0x58a70bce1709d1 0xdba778c15d008e)) (q (w 0x9c0198163089a 0xdd4637822e9de7 0xba43b682629deb 0x3bde3b2877a85d3) (w 0x3be607a80fb10fd 0x3bee31687ef0c5d 0x183277ec41f1969 0x1cc0ac4eff8bde))) (q (q (w 0xb8405e4f0181f6 0x19cc3eb40bd814e 0x353e1778d4e9e07 0x361a782c25d199d) (w 0x35ce1a787691ae6 0x3bea783c05104c5 0x3c263b286570bde 0x3c2e3b286570ef5)) (q (w 0x37662f6874d1bb1 0x1b9a786c48b0951 0x1af4661836d86da 0xe3417082629e1f) (w 0x16a41e48ac69e23 0x1f12563c7570f0e 0xfa462f4f139996 0x3c560808d4c87d3)))) (q (q (q (w 0x3c5e2f6863b0bf5 0x37ee1e18dfb0879 0x3c660fd81fd06f9 0x116c22a83a716cd) (w 0x3c6e55788e4874f 0x28ea78ec3fd06fd 0xf145ef4f1f877e 0x3c862d481c307f6)) (q (w 0x243c40a840f0349 0x3852791cab10b86 0x3c961b7837306a6 0x1f12793c56b1471) (w 0x241c47a84351886 0xefc41f88db10c2 0x1e1c23284630686 0x15ac51e4c4387fa))) (q (q (w 0x2efe0ea8bbe9e53 0x16a45ef4f2b877a 0x15dc51e4f2d878a 0x3cc6244862c9e5f) (w 0xd0c1df88db1865 0x383a619c46508c6 0x15b451c4f338ed6 0x3cde07883669e6b)) (q (w 0x57279cc1e702b9 0x79c0bf4f3b83da 0x1dac2b3417f83da 0x3cfe041815e9e7b) (w 0x36fa585c76b1615 0xdba7a0c46508c2 0x39fc74043a7874e 0x3d0e3308a449d03))))) (q (q (q (q (w 0x3066232845f1831 0x3ec0cf802102b5 0x3d1624586348043 0x22b27a3c10702b5) (w 0x121c2b34f498fe6 0x3d360f28bca9e97 0x3d3e46d884106cd 0x2d1a6e9c3431ba5)) (q (w 0x3d4e3e78f518eb2 0x15327aac6611ded 0x1e1c6194f578b22 0x24045e84f599446) (w 0x3d7673684369eb7 0x2d927afc30b0875 0x3c8a7b0c48b0cc2 0x1d741b94f238396))) (q (q (w 0x2ae4665861c9ec7 0x3d9623284610d7a 0x3d026e9c40f1ba5 0x376e4ed8ddb172a) (w 0x3d9e2b080530ac9 0x58258ac12b1629 0x376c5264f6980de 0x1d3c31c86730cf2)) (q (w 0x376e3368f4314aa 0x4dc249c4930ac5 0xfec0e6843a9e87 0x3db63b3877e9ed7) (w 0x21527b2c6431ec9 0x1e6c2fc4f6f9026 0x3dc63ac877e8f37 0x18b412d85090db5)))) (q (q (q (w 0x14d4007425b8c66 0x2d942b385630a02 0x1240288767095e 0x3dd6393877e9ee7) (w 0x159a7bbc6a50c19 0x2aa43734f7980a2 0x1d446214aa98bf2 0x3dee3ae8ce29887)) (q (w 0x3df645c8c5717b1 0x1af47b286270e32 0xff411e846508c2 0xd0c3a883669ecb) (w 0x3e06036828c9eff 0xd9a7c1c3bd06cd 0x14742584f858792 0x1cdc5b54f8788fe))) (q (q (w 0x3b0e3af8ec296d7 0x1af43b98e290c39 0x6947b7837e9c53 0x2ae438787729edf) (w 0xd0c41f4f8987fa 0x3e361a183669f17 0x1dca7c7c32f0e19 0x14dc06f4f9191ca)) (q (w 0x3e4e09080f706a6 0x124a72bc6a51cad 0x17bc30844938256 0x34ae3af8d2a9f2b) (w 0x12aa7cbc083095d 0x1dac7a24f9980f2 0x31061e18c409e8b 0x33ea7cdc3431e39))))))))) (q (q (q (q (q (q (q (q (w 0x3d945114cfb8c76 0x3e7e3ae877c9f3b 0x1e027d0c2c50d71 0x198c3bf4fa39bb6) (w 0x3e9e33a87809f4b 0x3e7260cc7551831 0x27d43be8e1707c2 0x376c45888a51832)) (q (w 0x276c5228a411e82 0x283433c86610cda 0x29127a0c7810c72 0xc343764f9d9f3a) (w 0x1d647d18a0c9f53 0x234c3754f419e82 0x3e8e1df83648dd7 0x3d0436f87991835))) (q (q (w 0x3eae5c986229837 0x2c2a732cc571cc9 0x3dcc3194fad8a6e 0x1984245876704be) (w 0x3ebe083837e9ee7 0x228a7d8c5ef1ee5 0x41c2db8c1906b6 0x290458585610c92)) (q (w 0x122c7b98fb10e76 0x276c1fe8f65148a 0x306c52a8759169e 0x28e43b38a0d1492) (w 0x327c520435b9e52 0x1dfc46d875b11ea 0x29546ed87870b3e 0x1d5c1ad8a230f9e)))) (q (q (q (w 0x283423284630686 0x28e43b38f41147a 0x1f3c7ce435b9e52 0x2d3c6ed866113b6) (w 0x3d04506875d1952 0x27d47948a390ece 0x19cc654435b86b6 0x306e3b3835b149a)) (q (w 0x29543c3859f1865 0x1de43e987cd1446 0xd6c5268a3d141a 0x1f4c7ac4a238eae) (w 0x1d6452a859f0f02 0x19cc51e87571446 0x27d43b3835b149a 0x27721adca0d1836))) (q (q (w 0x3ca451c4a0d8106 0x244063435b86b6 0x75421b4a238a4e 0x1bc28084aa9837) (w 0x56a619c12b0ac6 0x3cbc5284ddb80de 0x6621adc35b1e53 0x30ea7a0c1ed01fa)) (q (w 0x6c42eb4f5983aa 0x3e7629a85649ecb 0xd6c3b78d151e51 0x3ece129828a9e53) (w 0x3cd27dac1291ed1 0x1da468a4f299e52 0xd6c7948a511e6b 0x3b3e0948ece9e53))))) (q (q (q (q (w 0x38a27dbc66d1e51 0x1d24522846508c2 0x19643348a4d0c72 0x11867db8a511e52) (w 0x1dea232c76f072d 0x175a714c7590f9a 0x14042eb4f298b0e 0x3a3c24684ab0362)) (q (w 0x98c29a806f1f6a 0xe1c3308b4f11e6 0x3ede3b7877f05ce 0x25a445585a11d8d) (w 0x117407080fb1832 0xd3c1ab815f13ea 0x159c71c88f3094a 0x4b43b7845f08c6))) (q (q (w 0x276c31c875306b6 0x2e647db83909157 0x33ac5a788ab0e7e 0xd6c096876f0efe) (w 0x15dc52884611482 0x220a455c56b1472 0x57c28781bf01c2 0x20c2cf84b102c2)) (q (w 0x23cc52a85b70cf2 0x1cac3ac85651616 0x29443a988ab0e52 0x28e43b7812d0aee) (w 0xd6c22f84630ad6 0x118651e84611482 0x2d72231c0830961 0x94c1c94883877a)))) (q (q (q (w 0x25a63948b0a9157 0x33ae013803102bd 0x1dbc024804b1db9 0x3ede25d85d69d8f) (w 0x58468a81b108fe 0x159424f849d090e 0xd5c29b8cd50722 0x3ee60968ceb0ed2)) (q (w 0x3a541c884b71ec9 0x129c39f85351732 0x12347478fb50cda 0x3ee422e8b591c72) (w 0x11844d8812d19d6 0xd6c7978a510ed2 0x38a222eca3d1e4e 0x1da477144618cba))) (q (q (w 0xd3c3b18374894f 0x88c07b83749d2b 0x20c0b04f278ec6 0x2836506815e9e5f) (w 0x158c2b284971d21 0x199c68a4e918ed6 0xb9436d4f658ede 0x88c1a883709f73)) (q (w 0x2cbe18a8b2e9f77 0x3dc27dec76d071d 0x160c25a4fbf8eca 0xcc1164fc189b6) (w 0x143628f850c9f87 0x3f160ed81cd1229 0xdfa5fdc1d917f5 0x1d745a34fc78e26)))))) (q (q (q (q (q (w 0xf9c3e887b89f93 0x39407987e89f97 0x3c00988d49f9b 0xa9a7e7c9530012) (w 0x8c1424fd18746 0x26cc1b34fd3805e 0xde63e783789367 0x2f0e3c383c91785)) (q (w 0x31ba7eac3c70f41 0xf9c3da4fd781fe 0x369a7ecc7270e6a 0x26e27edcbd9109a) (w 0xc347ed4fdd8af2 0x7f47d14fdb9392 0x3d443e4fa383f2 0x21f27efc15d1a26))) (q (q (w 0x3ba47ef811d1db2 0x3f7e61789a69db3 0x7ec093812d12fe 0x324c43e4fe183fa) (w 0x7ec61789a7023e 0x9ba7f1c04703fa 0x3f964cf87dd061e 0x21f41c0807710a6)) (q (w 0x49408e8917134e 0x11c7f1897f1db2 0x5740b1810700b2 0x7e40fe81fb03da) (w 0x214c7f289169db3 0x1641c0807300ee 0x48c0b189a710fa 0x7ec0f38125023a)))) (q (q (q (w 0x3f8e08381f903fa 0xd3c43e844d19e9 0x269c094811f1102 0x7ec7f1897f185e) (w 0x3b644ae8bf71346 0x3f8e0fc81fd0f0e 0x111c4bf8d871fbd 0x1d747f1815d03ce)) (q (w 0x3b644ae8bf71346 0x26e44e889c90f0e 0x7f40fd87cf0fa6 0x1d745f64ed983f2) (w 0x3f7e3b489c503ee 0x1d441df8c391f45 0x30bc4d38fdf1346 0x7f40fd81cd0806))) (q (q (w 0x2fdc4ae4c399356 0x5747ef81df1346 0x20fa7efc1f903fa 0x1d9c2b2852d0e9e) (w 0x2ff42db85bb136a 0x269c5ec83fd109e 0x7fc0fe81fb1fbe 0x30e44bf87871356)) (q (w 0x245c03e899e9873 0x38d27efc311061a 0x1f44bf899f0806 0x1640df81fb03ca) (w 0x1bb43e085e89fc7 0x20b444e88d90a8e 0x7ec1378e351056 0x1464041899f03f2))))) (q (q (q (q (w 0x1dfc31c8fe3122e 0x5740df87590ece 0x3840af8fdf00b2 0x20ae2b589b48f83) (w 0x27443e689c90f82 0x38476c89ab1872 0x217c21a47c19372 0x30a44d34c39955e)) (q (w 0x9ba614c97f024a 0x1dc429899f0fba 0x4744d3887d0702 0x7e40fe81fb024a) (w 0x3f8e0238059020e 0x2d166c483fb1689 0x269c08f807910f9 0x73402381fb168a))) (q (q (w 0x269a5a2cfe312fe 0x2d1472289b5025a 0x25fc4dc85c3039a 0x268a5a2c1071fc6) (w 0x10dc01283bf181a 0x243c08f886910fa 0x100c6178cb3134e 0x11c0fe81fb039a)) (q (w 0x30a47f089b50f0e 0x1e1c7f089b50b76 0x27243e689d11372 0x7f40fd8b451fbe) (w 0x3e8a5a2ced91356 0x15ac4dc4c298ea2 0x362609389b51967 0x27240f58311122d)))) (q (q (q (w 0x27441de87cd12ba 0x217c614843b086e 0xe0c4278aaf16d2 0x39160df81fb07f6) (w 0xc3421d8beb1b4d 0x18e42018b4f133e 0x1d643e6877f1392 0x21045618d7e97d7)) (q (w 0x26d45f589d11852 0x39144d38769025a 0x25fc5a28163037e 0x3b644d581071b12) (w 0x3d8c48189a69c8b 0x7f40fd87330ed2 0x26ac4dc81cd17d6 0x268c6c4897f1db2))) (q (q (w 0x3f844e849039c8a 0x38447b14beb9206 0x269c487834f10d2 0x26d42018c2f1afe) (w 0x26ac0fe81fb17d6 0x268c6c4897f1db2 0x6fc48189d11c8a 0x1f045a281631372)) (q (w 0x1da474e47c181c2 0xdcc067887c9207 0xe3c1258c0311c6 0x27140fb8d871ae6) (w 0x2d163b4875d069e 0xa325c8cfd31721 0x26e25f5c0470cf2 0x47c4da89390ae6))))))) (q (q (q (q (q (q (w 0x2e445f5887d0266 0x356433089c09723 0x19b472d4d89875e 0x27240e685c31b12) (w 0x1d743bf8edb1372 0x2e446c4c99f0ed2 0xb9c17189ab12fe 0xa5420b8d51083e)) (q (w 0x1dfa5c8c3f30ed2 0x10946c98beb0502 0xe241b887690856 0xdcc067887d026a) (w 0x300c471875d069e 0x2fae0fb89c51722 0x2fae5f589031355 0x21f42f883a91ae1))) (q (q (w 0x86c1288253054e 0x1d741a789c503ee 0x3f7449c4d718ed2 0xdcc43e80f71c23) (w 0x27145c88c0311c6 0x39161a7875d03ee 0x1af428c8b3b1aa5 0x3ba44e489171ac2)) (q (w 0x7ec70889b91db6 0x267c12e89c10c7e 0x240c21289ab137a 0xe4c6b88cc11c8a) (w 0x238c1b8876917d6 0x27145c88c0306e6 0x129c3ae834f03ee 0x100c7eb8d8883ef)))) (q (q (q (w 0x49408f897f10fa 0x26e44d585791272 0xd3c6b9875d0f9e 0x1df40fb8b451b0e) (w 0x3ab20fbc7690eba 0x1a442fd4b3b882e 0x25fc1f98cb4968b 0x242c66187c50b86)) (q (w 0x7ec35e861f116a 0x19cc4e44b9183fe 0xd3c31c8b9117d7 0x27443c38fdd1272) (w 0x1dfc4e089b903ee 0x1e725c8c7690eba 0x2ab447e895d0b4a 0x1df46e887d71152))) (q (q (w 0x27244de874d0d22 0x3a6c31c865d0cae 0x24e43c389b91722 0x1da40fb89d11fba) (w 0x1e720fbc34f0eba 0x26f43488dd11776 0x2e46096856692bb 0x27025ddcd1111e5)) (q (w 0x4a41c94cc19a5a 0x15dc4e64d1184a2 0x369a0fbc1f71a5b 0x23b43b94d71861e) (w 0x7dc4dc4d898fba 0x3846041828e83ef 0x26e2722c1c3086d 0x3ab64e68e9b8aee))))) (q (q (q (q (w 0x2f62763cec702c1 0x3e4276cc1fd03f6 0x1af45f54fa3955e 0x18e40ff81fb0c3e) (w 0x214c45a86611382 0x7f40fd810f0702 0x3f4e0fb89a70f02 0x45c2de80b50351)) (q (w 0x79c0f8897f122e 0x114c22d83f3037e 0x26e40fb89a707c2 0xc345f540b585ea) (w 0x9d46d380b51356 0x214c42a87dd1026 0x2bdc4cf81f903f6 0x3f4c49c87810c72))) (q (q (w 0xf840f38454816b 0xfcc4bf8ed91356 0x2d41c08f19022e 0x7dc4d381fd03f6) (w 0x2d1a05acfd31272 0x3ab405a89b50ec2 0x16f61d787ba816b 0x20aa409c5ef1c1d)) (q (w 0x1d84756877f0ece 0x26aa4bfc6391372 0x7ec3e787cd1fb6 0x7dc4d38d2d03fa) (w 0x2fae4bf80b51372 0x16ec696cd750c3d 0x1d9c4e089b50d7a 0x7ec33c8b4f1f7e)))) (q (q (q (w 0x267c4bf876103fe 0x1f344e489b917d6 0x269c3e789ab07fa 0x2d474d89cd03ee) (w 0x7de42887c4816b 0x3c0c3bf497f87fa 0x1d9c3ae89cd8efa 0x35d621580b517d7)) (q (w 0x25764de874d12b9 0x2572707c5b71985 0x18e44e4866d0b3e 0x1e1c3be877f0fa6) (w 0x1d9c3ae80b513a2 0x2d64dc8d751356 0x20aa6bac52f107d 0x1f0a05ac9b9016a))) (q (q (w 0x3ab2415c7870b76 0x1a446e840b5816a 0xf447dd4dd1937a 0x30a44d14e9b8ec6) (w 0x1d446e84ed9816a 0x18ba6e8c0b51346 0x19343b94f198e4e 0x2e2e1d78b8a9fa7)) (q (w 0x3f5e27682c70d6d 0x20a41b487c11271 0x268c3ab81f903fa 0x1fcc45c47c1816a) (w 0x3f7620184369fb7 0x1e8448087f31db1 0xefc3c389b90b3e 0x268c3a1875913a2)))))) (q (q (q (q (q (w 0x2d1c4da4ed9816a 0x3b6676c8fdf9966 0x1fcc1df859f1eb5 0x1f343e089d11372) (w 0x2d44d187571db2 0x3e9e3e98fa69db3 0x16d676c85b51355 0x20a605a88291345)) (q (w 0x3b66394872b11e5 0x33022dac6730b69 0x2e4c4548dd10cae 0x7fc0fd8841108e) (w 0x330631c85b51392 0x3354256847b10f9 0x27042458fb11e0a 0x26f431c864300b2))) (q (q (w 0xc346348da704de 0x7e44e281fb04d2 0x32cc4da80b51346 0x211c3ee85b51392) (w 0x2cfc61389a690fb 0x269e05a89a303f6 0x274434883bf1089 0x269c3ad8759137a)) (q (w 0x268c3ab85b51392 0x24044208aaf016a 0x21f44cf86790fe6 0x1a4468a89bc908b) (w 0x26e43c3859f0f3a 0x1e0443ec7cf13a2 0x32cc4da87670cf2 0x268c3ab85b51392)))) (q (q (q (w 0x26ac3f98901016a 0x1d9c43e49a7908a 0x16d44e48cb3136a 0x240405a89a30eae) (w 0x21f642289ab0fe6 0x26f44e886491ba1 0x16d44e4875b0eb2 0x269c4cf88471152)) (q (w 0x1d9c43e8778934f 0x21f64d38cb3136a 0x27424d3c9a71fbd 0x21f44d387cf1982) (w 0x1f04422c8451356 0x21f642288288f83 0x1f046598f511369 0x271661489d0934f))) (q (q (w 0x211405a89a3134e 0x245c0f8845a934f 0x9c46b883af05ea 0x20b433c899f06ca) (w 0x1d6c4e88dd1115a 0x7f40fd8b471d3a 0x32cc4da876703f2 0x268c3ab85b51392)) (q (w 0x1f0431c8845016a 0x24e20fdc9a71356 0x7ee42281fb1052 0x20c245846f0959) (w 0x22144cf89c10bfe 0x257447d86490c76 0x26f434887870f3a 0x27444dc875b0b3e))))) (q (q (q (q (w 0x21f449c8e9d0efe 0x26d43b381ff03f2 0x1d5c2da89c91966 0x7e60fd80b51346) (w 0x1f043bc87591389 0x21140fd81f91356 0x26d405a89a30ece 0x49c64b40b59966)) (q (w 0x7ee03b816283f3 0x3eb20fec90b16c1 0x140c36e41ff8242 0x9d22dac7050e1a) (w 0x3e8c60b47c180b2 0x21161f38b6c9053 0x3ab243ecccb1985 0x11744a240b5816a))) (q (q (w 0x1b963728e0688bb 0x359a422c7d11089 0x18f46a949178c7a 0x25163b28efa9273) (w 0x395a1f4c76307d1 0x1d745d8495d8ebe 0x268e1ef8f40933f 0x3f024d3c6611f7d)) (q (w 0x1d8c7dd49ab8cfe 0x26e63218d96936b 0x3b72491c7551245 0x7241ff49bd8ede) (w 0x27063a88bc287ff 0x13a24e2c003149d 0x19fc6d644e98e46 0x27463918e169393)))) (q (q (q (w 0x3a0a42bc71110ad 0xc47794a4f839a 0x2f0e3208f8896db 0x241248cc74b1231) (w 0x1d3463049058eaa 0x318631f8e429853 0x336a635c63f18d5 0xa5419f4c978e9a)) (q (w 0x13042ec433d867a 0x1cbc31a433f8baa 0xd4c79345d58c62 0x18c631f8da08bb3) (w 0x295a31ac0711389 0x133c64b49c58e96 0x295e3a88ed4899f 0x39da64bc7691a8d))) (q (q (w 0x29da659c4ad0062 0x24c2660c6450c96 0x294a66dc9ed0102 0x334a6a3c9ed00e2) (w 0x167425a4cd3819e 0x1d542fe4d678b26 0x39726b8c5ed0422 0x3f5c0cf4d978026)) (q (w 0x32c6ff8c009b43 0xda41b282cf0736 0x1fcc60b838104e2 0x8f41a18c57105a) (w 0xab41b24c01816a 0x20b43f98c0104e2 0x9c2600c23d0686 0x18fc70082db1666)))))))) (q (q (q (q (q (q (q (w 0x1f9a599c631047a 0xe0400f8dff0196 0x229455783690bfa 0x1d54412882316d2) (w 0x17b41bd835b0686 0x2d411e863f0422 0x1fcc57a8c009b4f 0x2bd61bd835b0686)) (q (w 0x1f9c3c4853310b1 0x6c26b86e1107a 0x22b42fe85fb171a 0x9d4138803d15ea) (w 0x20dc3f288c11b4e 0x392c1bd835b0eaa 0x17b411e863f0c46 0x1a0410883431666))) (q (q (w 0x216241ec0b50c62 0x135c6f8878b17fe 0x14c442c4b33816a 0xabc41e8b330f22) (w 0x22b42fe85fb0dc2 0xdec1ad875515ea 0x9c431886811c96 0x18fc3118275007a)) (q (w 0xda2370c5ed047a 0x1da43bd4791842e 0x2cce2bc894295eb 0x17f25c6c7cd1655) (w 0x2ffe3aa83691e92 0xb3c600cc150c3d 0x29ec70d4c1585a2 0x36b601d82449b4f)))) (q (q (q (w 0xa2a388c71111f1 0x2dca47cc06d04a2 0x14162b385650a0a 0x2dce00580030209) (w 0x5726e8c0ff1dad 0x28fa6f8c12101ee 0xd0c2f34c0b9816 0x2400988e08bcf)) (q (w 0x1bb2703c92d001e 0x241270bc2cd05ae 0xf0c3d04e1b914a 0xc1e0eb83069c87) (w 0xff41a18e6d0869 0xbb41618fd09caf 0x6e459881970332 0xdf4020811a8373))) (q (q (w 0x1542b142c386fe 0x12c2b14b3180a2 0x2b743b94e5d808e 0x331e66387c895bb) (w 0x17ec26b86951019 0x3a4a736c0b50bfa 0x2032741c00300d6 0x171605a85c50b92)) (q (w 0x3a4e48088690869 0x38a23dec3450f79 0x2d46624ead8ece 0x339605a8ce4998b) (w 0x1f6a6c7c0b51b1d 0x2d400047db816a 0x1f7e05a87de8003 0x1f823f4c0b50fd1))))) (q (q (q (q (w 0x2d43f347e1816a 0x20de05a88368fcf 0x20e204fc0b5013d 0x2d44194839816a) (w 0x1f9605a87e49067 0xa4a417c0b5105d 0x2d44064293816a 0x38be05a8e2e901b)) (q (w 0xf3a189c0b50625 0x2d470543cf816a 0x43605a810c9c17 0x26ca754c0b51d51) (w 0x2d47e649b3816a 0x3b562bc89e0816b 0x3b6a76bc90f1dd5 0xcc1194edd8ece))) (q (q (w 0xa3c25886a50d5a 0x17a2779c6770e0e 0x1b8c36188391ace 0x1b8e16886810612) (w 0xbc0fa80f514a5 0xa34147852904a2 0x1b8c54c86771de6 0x20c096815f02c2)) (q (w 0x1aec215856b14ca 0x255c54e8a1f05ea 0x1e3c55181cd0342 0x100c3e4845d0f8e) (w 0x1d9450b46e38b86 0x2a1a779cb3f0efe 0x2a2277dc6c30d8e 0x2a62782c4330cca)))) (q (q (q (w 0x294a782cf050cee 0x7d4793c0f501f6 0x2994096815f02c2 0x1dc51283929e83) (w 0x1db41298fb3156e 0x2e6c0e68c3a956f 0x100c2e187c70e1e 0xcc42b58f409e93)) (q (w 0xa3c54486bd1532 0x1aec0d088f9156e 0x1b8c7824ab792ae 0xd74215837b156e) (w 0x219c44e82090f92 0x100c2e181cd086e 0xa1417a8f048dc7 0x287c61382350516))) (q (q (w 0x2abc10485c30dc6 0x734201843710be 0x2a82371c9570106 0x3c160af8ab7825a) (w 0x3d06041812d02bd 0x3d2407685770dc5 0x69401f81a68dc7 0x3e2605a816d007f)) (q (w 0x1c3c3718ae906c9 0x100c2e18b9b0f8e 0x1b8e20181cd1c7a 0x204a71ec57713d9) (w 0x163406f48138cb2 0x159c71c84691c56 0x81c39d847b0aca 0x1a94306860f0e7a)))))) (q (q (q (q (q (w 0x339454c84cb0cd2 0x1aec4098a890d7a 0x4b43b7875f1526 0x32c08a86149f5b) (w 0x29947d68a1f1cf2 0x255c54e8a7f0ad6 0x38f4108820b0aee 0x1f243408b9b08ba)) (q (w 0x1f1c3c78d991546 0x2abc07084030b86 0x3b400e820910be 0x10dc4308b6906ca) (w 0x1c3c5cd81cd0dc6 0x3d2420185c30f8e 0xb5c3f388368c2b 0x39e461380cb022a))) (q (q (w 0x1b8e55786810b86 0x1b8c4f78f411441 0x7407082150422 0x27bc10586e29e83) (w 0x1d6c2538b4f1442 0x299c3b38f411502 0x100c3e489590ad6 0x3ab2371c01d0b86)) (q (w 0x278c4ef89eb0cda 0x1d9c3ac8b4e9e83 0x3b743378a7c9f5b 0x3ec63ac87670efe) (w 0x298c7d9c7cd15ed 0x6927a0cf411f62 0x9da066c0cb019a 0x17e2327c2190c9e)))) (q (q (q (w 0xb4432782110ca2 0x3d02168c2910d92 0x6a2327c2150416 0xb5c16e82d10072) (w 0x201c40d88770526 0xfe340803f02da 0x1fe416b806505a1 0x1f7c419881d117a)) (q (w 0x193c01f87e10fce 0x170c28a84d10a2e 0x3e2201fc7710d02 0x13dc01f84b51012) (w 0x151c2a480f10bd2 0x1c3c34086e30ad6 0x1e3c076801d0e2a 0x1f245518d990f8e))) (q (q (w 0x170c0e68811019a 0x2274076845d0806 0x218c43388a5104e 0x73421b885f10c2) (w 0x327430a8f490806 0x1f1c3878b9b039a 0x2cfa01fc4030b86 0x3b461d40cd8cc6)) (q (w 0x296c10889de82db 0xb7633c8e1085a3 0x243a27bc6dd0e0d 0x100c01f86159c76) (w 0xadc383403f839a 0x18ec696464f8582 0x1fda371c5ed0d7a 0x1f9c40e47db8fb6))))) (q (q (q (q (w 0x208412242198432 0x19bc79a42459066 0x2400788dc8fef 0x12d23fcca6f0026) (w 0xfd471748078fd2 0x305a404c437087a 0x904364840d03ee 0x1dbc09985649037)) (q (w 0x1e4c2d8481d8a6e 0xda243bc7b50f72 0x941434e118422 0x1ce45d14e2f851a) (w 0x316e1018c5a9747 0x1cfc398812d0721 0xd9c00e82189c77 0x13d4373421986ca))) (q (q (w 0x2b0c36187c31e83 0x3d2647688d311ca 0x1dac12a84970c65 0xe441258c209f13) (w 0x3232610c769071a 0x2acc5b485a901e2 0x3ec607f8d4c991b 0x3cda163c2c70131)) (q (w 0x22aa7ddc757077a 0x1da476d48ab8eda 0x9c441389089f7f 0x1af4321823d0f8a) (w 0x19b43064fc18f0e 0x3c2c5428fc10412 0x1fe27e0c68b0d0e 0x43c1bf4fcd8af2)))) (q (q (q (w 0x19843c0410f8686 0xcbc4f44fd1888a 0x34a45eb4fdf951e 0x197c33286370672) (w 0x38cc799848b0ed6 0xa6c2bd856d12a6 0x130c25e82a10d12 0x2a4c221868b098e)) (q (w 0x1d7c3da4d299fa2 0x1fe27e8c6870d1a 0x15d45304fe18aee 0x3f962bd8fce9fc7) (w 0x3f9e39187331761 0xe4a75ecd271d79 0x36442e4fe9825a 0x366778815d06e6))) (q (q (w 0x3ba411786670671 0xdc4214885d0502 0x364399876901ee 0xa6c3ae87810efa) (w 0x10fc75e82a50542 0x3da206cc443088a 0x37c442e82818256 0x364549856d1c66)) (q (w 0x131c26184bd1d7a 0x34f206cc43f0886 0x9dc02c81610256 0x8f41be88530fba) (w 0x286a75ec6450686 0x3af61f98ebd1f6a 0xd0c7b4cfa306fd 0x190408381291436))))))) (q (q (q (q (q (q (w 0xcbc0368a8f02c2 0xfcc17a8ebd13d2 0x1d2c6948a850886 0x3cba75ec0d91406) (w 0x12f42b68e330242 0x217422184c70986 0x23cc69e4feb9d7a 0x34f608f83571732)) (q (w 0x3fb60b080cf02c5 0x214c3ee827700b2 0x34f450d823d182e 0x3fac4f482630c8a) (w 0xa8417a8ebd10ba 0x34a4542844307e6 0x9da69ec0d91406 0x8f460b8ebd909a))) (q (q (w 0xbd402c828313d2 0x3af41bf4feb8c72 0x10a275ec343047a 0x5847f6885d0246) (w 0xa94150837b1fd6 0x34a4542844307e6 0x2a4c3c080d91406 0x21727f7c4451a7a)) (q (w 0x98a7f8c11f0252 0x5841c980490506 0x1da43be872b1fe2 0x2a4c3c08fef1436) (w 0x111422182a11a7a 0x3aec68042839a52 0x3a743ad8a971b4e 0x131c26184bd0efa)))) (q (q (q (w 0x15b45494d3d8c72 0x3aea69ecd3d1d77 0x29842e58d3d0f02 0x1064096838b132e) (w 0x34a4542844505ea 0xe2e22182831a26 0x2a4a69ec7590f69 0x18e43ab8af71ed2)) (q (w 0x1dc0b1802f0516 0x344c083844507e6 0xc15082670886 0x36450183430506) (w 0x3fbe694838b1436 0x3f443ab8f85152d 0x38407d8a7b12ee 0x3fac13881630422))) (q (q (w 0x2da411e82f50c72 0xdfc42987dd109e 0x3e1668981070686 0x58c53d80310c1d) (w 0x9c402c82090422 0x1e0454986451d7a 0xdfc42987dd1f0a 0xd0c7f789e9047a)) (q (w 0x344c083838b1436 0xfcc34382f50506 0x2a1421f84450886 0x36606c8a031a52) (w 0xd0c11e8be306d1 0xe2e11e8c168507 0x2f8e32086451fbd 0x2ae263bc23d18ed))))) (q (q (q (q (w 0x3e165618ebd8f0e 0x130c26380d91fc9 0x1af42134fd1897a 0x2a141f982f5084f) (w 0x1a3469e4feb9a52 0x8bc1b84d3d8d0e 0xe2c1a08a03133e 0x9dc4118aaf06fa)) (q (w 0x3fbe4f4829b047a 0x286c3b48d010ef5 0x18c2f983f31fde 0x171c6724fef93d2) (w 0xad423887c51546 0x17ec4cb8719068a 0x106463883631ae2 0x286c5b488a51586))) (q (q (w 0x9e414188251046 0x1d74501821101da 0x381c4f480631fde 0x3fac5478333065e) (w 0x3f3c1f98a4905ea 0x12f426184c701b2 0x1d346948a850bda 0x3f445498d3d152e)) (q (w 0x3f7a141c445087e 0x2a14141863b0c7e 0x7dc08742839a52 0x280c53087870d7a) (w 0x1dec50d8b130ece 0x19bc57a8a8f0c1a 0x1a1c15282a1065e 0x3647e783f30d16)))) (q (q (q (w 0x2a1425e84c3098e 0x10fc69e8a971a52 0xa0c53d875b088a 0x3f0206ccfd11526) (w 0x1d6c69e8a9707e6 0x7de336877a821f 0x1d6c0878a1b0ed2 0x1dee3338780821f)) (q (w 0x3644f4810f151e 0x3f44549828314f6 0x36617a8445087e 0x2172087c7d30ef5) (w 0x12f47f0428399aa 0x286a21fc4c70986 0x1dee11a823d071e 0x43c57ac43f1525))) (q (q (w 0x29ec3ad8af4821f 0x584095885c9627 0x15b47198fe51fda 0x16426384c3097a) (w 0x19b45494d2988f6 0x82430686131a52 0x1a2c343827104ee 0x34a64f48a8f0c86)) (q (w 0x15b4719813b0505 0x19b424e847b1526 0x131c26184bd0507 0x3aee75d8a60893b) (w 0xd3c3bd876f0ed2 0xa6c24e860d1f86 0x286c1c6868b0d0e 0x127611a89e9047a)))))) (q (q (q (q (q (w 0x3f3c3bd876f1fc5 0xa6c1168ff1069e 0xe3426384c3097a 0x8d44f4823d1436) (w 0x12f42ba8fce9f83 0x15d653084c70986 0xd044bb80e706d1 0x1dbc758877b032a)) (q (w 0x58c7e785750272 0x1d2c3b988ef0fe6 0xbc115802b1406 0xa943368a931f82) (w 0x190c26384c3097a 0x27a411e8a1b071a 0x12743058613046a 0x1a2c343805904da))) (q (q (w 0x184a073c9e9151e 0x9e4104860d0506 0x8f450d838d01ce 0xbd45898d29046a) (w 0x1a1c26384c3097a 0x2a3c32180d90d16 0x112c4f48a7b021e 0x1d9c77140e7889e)) (q (w 0x1af44158e3304db 0x2a4c3e78a970ff2 0x39c4118ac3087e 0x2a3c26384c3097a) (w 0x1892073ca7b021e 0x15dc549410f9c9e 0x127634c880c8507 0x1e022bac75b168d)))) (q (q (q (w 0x2bd40738b138cda 0x98c1c740e794f6 0x393e090815c9a53 0x33ea7e0c23d04ed) (w 0xd3c3bd4fd18902 0xad441e4fdf8ede 0xd0c1c58365080e 0x208c5c98aaf16d2)) (q (w 0x84441288a50bf6 0x34f27f1c63f0bda 0x15e47e74fe58f9e 0x11540f68feb8ff2) (w 0xf2454789770fa6 0xebc7f28a970d22 0x36426384c3097a 0xe3c78383909fdf))) (q (q (w 0x3fbc1b283411e0f 0x22942fd8fe31436 0x364150882516d2 0x1d9c31f85ed0c2e) (w 0x12f426184c71c66 0x27a4108843f1526 0x170c6554fef81ce 0x1f3c54b87f90d22)) (q (w 0x24b41998b47151e 0x4e47e7899700c6 0x286c395838d025a 0x9c411a823d0ef6) (w 0xbd41088fef04f2 0x27a4073863f01b2 0x130c2638e330ece 0x1dee21f8a93097a))))) (q (q (q (q (w 0x3f7e11e8fdf1435 0x1f3c5478ced152d 0x3f7c5a38fef8fa6 0x130c2638e330eba) (w 0x1d543bd4fdf897a 0x36417a8fdf1406 0x10fc54980e713d2 0x35cc1a78d288ef7)) (q (w 0x337469e4d298ed2 0x1e0269ec2a1152e 0x3fbc69e8ced1a02 0x185c6948a1b047a) (w 0xbd44f482a101b2 0x15b43bd4d3d81ce 0x34f669e8a931fbf 0x1fe434885bb1955))) (q (q (w 0x130c25e87d3151e 0x3a743be8a97098e 0x2a4c3b48f070e56 0x36415082f51fbe) (w 0x27a43bd863f0c2e 0x3f8c138477b81ce 0x1dec50d823d1fbf 0x34f450187550422)) (q (w 0x27a4073863f05ea 0x1dee28c8a6e81cf 0x34fc1c6881902c1 0x131c25e85b09033) (w 0xf9c34686870f66 0x34f63ac87cf1fca 0x34fe54b843f1526 0x23b4469877b15d9)))) (q (q (q (w 0x1d145f187730d7a 0xcbc5478af71526 0x131c261832d1c0e 0x34fc17a80e7097a) (w 0x17140938e328ef7 0x103434b8699132e 0x1f1467e840f080e 0x23b456188d31986)) (q (w 0x20c0b0877311ca 0x19f417a88191436 0x131c26180d91492 0x34fc3c386bd097a) (w 0x112c073832f151e 0x29ea06cc77b089e 0x38cc75c869104da 0x146466485bb0bb6))) (q (q (w 0xbd406c8a930ff2 0x131c261832d1c0e 0xcbc54786bd097a 0x298206ccd3f01ce) (w 0x9b43fc867d8ad6 0x18ec3208a7b1526 0x36426384c3097a 0x34fc3a7832f151e)) (q (w 0x130c25e8feb01ce 0x19844a240d9898e 0x130c25e86890ff2 0x1832073c68b098e) (w 0x1d643d944bd8412 0x182a34cc6870d1a 0x5723bdc60d1f86 0x15ac5374819823a)))))))))) (q (q (q (q (w 0x2a142458be394c2 0x339c66e4d3f81b2 0x1446794cdd875e 0x1d943b58eba99cf) (w 0x381e330862c99e7 0x2a1469f868919e6 0x36657a868b01b2 0x3ccc32f8665066d)) (q (w 0x1a2414d856d14c2 0x33ce06c868b0542 0x34fe551874515b9 0x29ba679ccf31525) (w 0x1a243318ebb928a 0x3aea7e1ccf30d16 0x33cc7e183370cba 0x1a2c15086890536))) (q (q (w 0x3d42344cf381b2 0x3aee0f5815b01f6 0xdf2648cc9101bd 0x315c7e1cac31736) (w 0x10ea7f2c8ef11ca 0x15927f5c403038e 0xad42fd4fef9732 0x49c0ac4ff18562)) (q (w 0x8cc01781629fe7 0x3fde096838c9feb 0x20e27fcc1390719 0x10d27fdc3b10776) (w 0x1a6454b4ffd9606 0x109e31d84268d33 0x90c36380b51355 0x2c5c1b3879f17a2)))) (q (q (q (w 0x2da45598c170f8a 0x217c4308aaf1586 0x1d5c1fe8343086a 0x109205ac3bf0f0e) (w 0x1cac1c78393024a 0xa941508769167e 0x3ffe05a8a969357 0xdc41ba80fd07e1)) (q (w 0x1dfc3b38be287e3 0x2a4c800c75d17c7 0x17847625003887e 0x76421d8b7910ca) (w 0x2a1435e82f514de 0x3b1606c8a3119e6 0x7945378c4b16f1 0xa2c7fa8767037e))) (q (q (w 0x3b144a9807d0efe 0x18ec19d8a970eb2 0xa6c36f86bd084e 0x2a1451882f50542) (w 0x36421f8a9319e6 0x3ffa762c5f32006 0x26ac3c08a1b0f9a 0x2a1451882f51492)) (q (w 0x36421f8a9319e6 0x29ba4d5d0031406 0x3fd64a98a498af2 0x26ae7628a8f1356) (w 0x2cfc762c72b071d 0xfcc1fe8a1b0ed2 0x1fff 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(16,66497856775238581711192197),(31,436884902009806879),(79,3189150858733424164177580376726053472253952017),(86,549707643026093256057979797638),(90,37782732189509659102978096),(94,52896666541324006669254792),(97,72845455265533977341075596),(102,1121530463137489065),(104,837758051981418645),(108,15772164273),(110,100067639189659),(115,16712032487),(116,98966515687445),(129,85772108734599),(132,1396149973036507155),(134,14647012062339038109700),(135,886432171444096440866301599782),(160,963870386419851397),(182,287221736446443471758726266905),(184,75564874335441879278280861),(191,8043649699386536173714),(198,1396183508611162134),(214,519992549275512371202573369491),(220,318541185977412686956187226029941211709588),(247,9445602263833278390417),(251,1153058410315284709),(252,968361341596410004),(253,761196308224704645),(254,1909588371325042750),(255,127008022667411),(268,419247151880939454853230208444748456411142),(278,810742502202318980),(279,1026915284316102788),(280,1026919682362613892),(281,1026919682631049348),(290,262460819745340580137078677510),(291,10847144907794660253702),(292,10847144912193109417990),(299,855784546259615879),(301,609139043437913678975786860679),(303,609136625549358428175966994566),(304,1035927981531660455),(305,1035923583082487942),(306,1035927981128999046),(307,1035927981531652230),(310,16711983319),(320,118208238657671),(321,16644923489),(329,1806001728584532012),(353,6288235297788053268561628361850898),(355,1067465272343003277),(360,8412679160296561352741),(362,1396146124410445839),(364,1441187618577842208),(366,1121493075581239449),(367,128452426897000134244352014),(372,9113515823514512384134),(387,11806208974138261053457),(393,277330607695589446404865884176),(399,4058707070318423572511),(403,8633945523490613641361),(405,72845455256526777146785932),(414,1080969475564830864),(415,14967029918),(422,69294061698993821638602026903304306706),(429,1491011),(433,1387141674136010772),(438,14130714927699797540944),(439,103366241058964),(444,76473745438468247414636692),(453,11437445230550093045801),(454,104465886920854),(458,1107989974220185750),(464,124826092160020613624643610),(467,633896029395852145253445492884),(469,1153058409375260853),(487,307041168527758110209454997532),(489,8633945525139679756445),(493,9335106447525364908189),(497,1121522215256899720),(500,1031424932129906845),(501,1153060604975915181),(504,5111771392894694557955879068795033),(511,1441187618040832017),(522,8633945526239057166495),(525,869282149525799048),(528,549703412597448901392638066830),(529,105565935550622),(531,4612194981816908103728),(537,279805582186631672750512930848),(543,1925241),(558,548888),(560,1139547611433148647),(561,1044949475913965721),(562,7932955736241568268438),(563,887298196832829572),(564,896305396087570564),(565,950348591616016516),(566,124804368744580),(570,1459221259950268420),(575,125358017388676),(578,1468220762757849094),(585,999917328669024391),(588,1035945575865442438),(590,20771479616327491572077834781940203566),(595,16711983287),(602,15053020595190753755202),(604,923326993851793540),(606,9003074085041039228965),(607,932334193106534532),(610,986377388634980484),(612,119860593524899),(615,114861087508177387602452557),(625,7564052382712138514580),(628,77380587620358628872519861),(635,596758434119235748101247860910),(642,9076766473644309438614),(646,8781650092015765151889),(653,277330608654923736974124138512),(668,9224371956933029240979),(669,119861130453138),(686,69521167678161807717236870),(689,122060220711062),(692,3121521),(698,140754200338647),(706,126035018123768025208995866),(729,16913244316),(730,77380144848956866029813934),(734,9335178535360133824573),(738,262472003526792244406432153644),(745,64684874009295898050478222),(746,1071984270166769830),(748,1031423831812808851),(755,4612122903329062166566),(760,15436906723),(769,9445872513349582291125),(775,1062977070777794724),(778,1724914395572043808),(792,13208364209366676987945),(794,1040456870329131143),(807,8892402627796626940069),(830,15772336225),(844,1153058409576890492),(847,13429734148748914294828),(848,13429788193594314162220),(849,13429788191944442740780),(858,1135039063399366828),(859,1080994217999302828),(860,1135039063399170220),(870,15053047628335000698926),(875,131957436235982),(876,131957436235950),(877,131957436039342),(878,131407076245678),(880,59488956659663841706005026728650768388),(881,4169428086951623770150),(882,1639378441399312433),(885,15680241429891399680048),(904,1387163114612752404),(912,15643388477438490722354),(957,604186074354943536044875022504),(960,17181909224),(961,2271904730338006202848682145497134),(968,93091568209844249846513669),(973,7220847341088565082198787138027581),(977,1711436585126035516),(979,2535581006341135292622127065735221),(988,1153060608667254972),(990,11363716799951167463449),(992,10921089541962360733732),(997,309519165813135867924619509791),(1005,1193490186344906756),(1006,3481897),(1007,1769950938648330244),(1008,1787965337157812228),(1009,1153027620096827559),(1010,1751958533056086060),(1011,1823994134176776196),(1012,1842008532686258180),(1013,5213203265182545509298726564601992),(1014,126035128903311657187844116),(1015,1121523314164293729),(1016,3514653),(1017,3547445),(1018,1860038327513047078),(1019,136904567087273),(1020,119860593524832),(1021,3252489),(1023,118477903297335521668382726),(1026,11474018942780788867080),(1027,262470492037476332790507159556),(1028,1000352269719158943043713048608),(1029,19275672069133640936976286897315938316),(1030,262470492037476332793191841836),(1031,3547421),(1032,3383583),(1033,1108016365720871127),(1034,3547423),(1035,3318049),(1036,720663361822556307),(1037,549495783079452719),(1038,122060220588179),(1040,3252519),(1043,3449129),(1044,36574286156376082949251110),(1045,1720443784515035223),(1046,3547433),(1047,1769972931565568044),(1048,127008492937426),(1049,1783483730447679532),(1050,14499618272979467206722),(1051,1819512527466643500),(1052,1842030525603495980),(1053,14942340130748496445506),(1054,886396201694690895436865437737),(1055,15385134060406556999730),(1057,963862685744357416),(1058,1139543210634780829),(1061,115154169283443240294711316),(1062,2548009),(1064,3137847),(1067,37782916805584028181168148),(1068,15938536382617843548210),(1070,129202415255684),(1076,3547457),(1077,3252549),(1078,3252551),(1080,3252569),(1081,3318087),(1083,77380587606845629356540060),(1084,3318105),(1085,14610298737421724516418),(1086,1616859344019447902),(1087,756685010740740136),(1088,1098981675453816980),(1089,299616552193046381218226233373),(1090,3449189),(1091,3514709),(1093,1544786353395785750),(1094,3514711),(1095,1026900988382969956),(1096,864771401797632064),(1097,1134987379439861884),(1098,1080944183911415920),(1102,3514721),(1103,963850593599782998),(1106,3416421),(1107,2535603289261842429467073706270749),(1108,3481957),(1109,1040432131183288470),(1111,2941225),(1113,3449191),(1114,3481959),(1117,819735405523927094),(1123,1441205211434975263),(1124,1035908187637710950),(1125,12064648055249806393410),(1129,3481969),(1130,684627416702812184),(1133,15237560107816880586802),(1134,80273342496864),(1135,810728206269186100),(1136,657604719426961424),(1137,1121499673590669445),(1140,3449209),(1141,118209782243481),(1144,8634116662475879710870),(1145,69521167673649411661299865),(1147,63475173286816934754680979),(1148,8560113501852780404871),(1153,139104932602039),(1154,881506399244266231986032812052),(1163,13208413748962578186278),(1164,36573843258872980180303901),(1169,107598382910851808959569961),(1180,13208413752811003355174),(1186,9187550532977523703905),(1187,126034354072493372836585513),(1198,9445872508951535780027),(1199,1098984424098521116),(1204,134705678311574),(1205,36574286156377731746758687),(1215,1400686561704026167),(1222,711649014467035166),(1231,1121499673456427141),(1233,8117436686676624883865),(1235,16980582631),(1237,71032951988839719163961406),(1239,1134992872366907445),(1241,419247152002633912475140212974032112369668),(1242,1031427681311695017),(1244,13208377720165559099433),(1246,968382783818088601),(1248,1711436584387518493),(1250,4464580473187998277652),(1252,307042076661112988414421516332),(1254,1135044011805802688),(1256,77380587620352029118341288),(1262,73752887527039391577047177),(1275,1117012568181407864),(1286,73752887527039390570430612),(1287,70124449775646732236947588),(1297,72845344589573134576918664),(1298,9150409303414520447096),(1309,4612194980714644938793),(1311,14020088513050473963580),(1313,8560329705973257527462),(1315,8560329705973257527465),(1316,1925145),(1317,4612077861834894598166),(1319,495449289687171103),(1321,1116972980930379896),(1323,4612122919272450531357),(1359,14362288224),(1360,1753209),(1361,210015110283326),(1362,1720443783440949279),(1363,945888952988765787550468522004),(1364,2353039321721917269672125079879748),(1365,108313439240333),(1366,9002880402216092672153),(1367,3383607),(1368,1720443783642275871),(1369,3416445),(1370,3121505),(1371,100615582834809),(1372,1720442135448969278),(1373,1589822349669490710),(1374,1396149973036736534),(1375,11437373172956055117855),(1376,864796143829500051),(1377,3383679),(1378,3137917),(1379,563001634629001245),(1380,37783211921961260960677919),(1381,309520072064607569498224345126),(1382,2535603292889062664220725840937040),(1383,176478999003198),(1384,134702322122872),(1385,1157564209166024768),(1386,1157562001754161216),(1387,9187523483335031259200),(1388,9445872512251077689564),(1389,13208364209916567396422),(1390,210564597842024),(1391,1715907196182986784),(1392,869283249036984350),(1393,5645379301272462032926),(1394,194072191680574),(1395,136905574121703),(1396,3449141),(1397,36572293687334791633207316),(1398,111225640025578959729721392),(1399,206716307046499),(1400,7932847631706153353351),(1401,11474397264393022095380),(1402,2031851),(1403,17181909161),(1404,3416405),(1405,1049422284114919448),(1406,76473561187228334476247236),(1407,8560329705974398378153),(1408,9076843046387410722982),(1409,2629941),(1410,15827743316089871400992),(1411,14130642861308592652320),(1412,968378385771675798),(1413,127008023134358),(1414,140754468937974),(1415,210015110414398),(1416,1873533183140954144),(1417,17181909221),(1418,122060220342407),(1419,1720442134173589559),(1420,1720443783441031223),(1421,3137857),(1422,1026887242541228128),(1423,1855518784765689888),(1424,4612077867332318527519),(1425,4501500985682430394400),(1426,7121168378863580069916),(1427,4612194981816908087334),(1428,2629943),(1429,17181909233),(1430,1112523260997050516),(1431,8633945523490613698722),(1432,122060220457095),(1433,105563317608512),(1434,11363739315200122454036),(1435,210014103650355),(1436,3023207),(1437,9076667379610442653865),(1438,136905640345652),(1439,136905574121655),(1440,136905573720233),(1441,9445872508951536042172),(1442,881451091183207301929778298916),(1443,140754200461527),(1444,139104663568436),(1445,140754200461495),(1446,1098981675319402643),(1447,136905708437673),(1448,9445818439365111021737),(1449,968383332164452484),(1450,9445872513898734166197),(1451,1108020212937572502),(1452,1121523864993710215),(1453,36574286156377732686512160),(1454,36574286156377732552065055),(1455,309514329740872984489537830943),(1456,1720437186975481918),(1457,6198831174628346757150),(1458,127557107761288),(1459,1053947328648847525),(1460,3416373),(1461,1153060607593439420),(1462,9482513769128321556613),(1463,1108003719927292039),(1464,8855464059666629992472),(1465,98966516703367),(1466,1139511323186667668),(1467,855784546259771542),(1468,4058707070319363227680),(1469,279804976653788186213557207060),(1470,37783212016545651845988432),(1471,1134990675491397656),(1472,8892375584755768656008),(1473,1108003719122149526),(1474,725165861937872960),(1475,725165861937872926),(1476,127554691555464),(1477,1153060607592603709),(1478,16980582641),(1479,1080990366486618164),(1480,9076766473646994022553),(1481,3383655),(1482,2941285),(1483,210013029883966),(1484,116010759012502),(1485,210013029646387),(1486,6198826672128231112744),(1487,8855464075059792781364),(1488,131407076188334),(1489,1153060608667254963),(1490,210022760693822),(1491,8560158544446727987336),(1492,869294244422164616),(1493,968358042658701342),(1494,689133764974657566),(1495,968374537145335958),(1496,1098981675319574661),(1497,1085473624411127944),(1498,9445872482559699689625),(1499,2398346975799809458208),(1500,3121461),(1501,70427862038360383542329497),(1502,11400650854583918886972),(1503,11806353092076122857501),(1504,35061247115800046077214740),(1505,115466288269738199998799927),(1506,77682671352606235182931997),(1507,11843332145867213127700),(1508,7895855029177391915049),(1509,720660063086346385),(1510,209465354469438),(1511,1391681012119601212),(1512,1711436585662906428),(1513,4612208487667383910460),(1514,106389051217826614903808017),(1515,87971199107217),(1516,1396151622304153638),(1517,1445691218205229094),(1518,2398324456701355622429),(1519,37783211921949166332772384),(1520,2531625),(1521,136905574146280),(1522,84122706968597),(1523,720662262310830213),(1524,12618253041643951898694),(1525,1135044009725001909),(1526,4990076947966727011303534261092500),(1527,2398324455052759318560),(1528,74357940935341591244529842),(1529,2535603292888287698282355087507488),(1530,29318849450111459647602717),(1531,37783433305389451108974621),(1532,4612122896731656716317),(1533,711652310518341665),(1534,4501428926438655279142),(1535,257522057164172478927826354196),(1536,886458763938104537795170590758),(1537,9335106447525834768546),(1538,14130768977492932526140),(1539,11363716799950899028004),(1540,15385147574505182167100),(1541,63145550647122476797166260155119534116),(1542,1121496924677243028),(1543,1139531116677685405),(1544,76473561146694288360972484),(1545,76473634987712128721838227),(1546,886458763716739078921877053478),(1547,1396149973036736550),(1548,13134550210372281212969),(1549,11806353092076257116189),(1550,89464348029142593159110694),(1551,89464680070535919931039782),(1552,616564868735153834017265303702),(1553,1139511323186667653),(1554,1711436585663037532),(1555,1396151622304178214),(1556,940942028867007175288410374204),(1557,76473634987712128990462130),(1558,4501428922590028939295),(1559,4612122897831168360479),(1560,633898146528692003996467200157),(1561,7933032305682778628231),(1562,1153058410315186405),(1563,37782326356633689086279712),(1564,1400655222401368112),(1565,287221736446443471758726266900),(1566,309521886338974364513270726688),(1567,37783433354935644281241632),(1568,114852565098911132782436397),(1569,4612194962023282827317),(1570,77379886400854259230040221),(1571,131957435981998),(1572,67102393593621030745907350),(1573,117658348167263),(1574,8892402627796626964589),(1575,114852565098911131373248581),(1576,810733703222796349),(1577,1098981675453816996),(1578,129204898652212),(1579,3547447),(1580,1950092727203282982),(1581,8634116660276118233255),(1582,66497856896837421320347788),(1583,9003042535651304448173),(1584,33249260523596730044178473),(1585,8633945525140149616802),(1586,8633927506343123763357),(1587,3023201),(1588,89464680070542517336350758),(1589,287233222680611878381157646344),(1590,287228385649131817761157406740),(1591,1098977826827509908),(1592,1387137825643986969),(1593,66497856775238581375606917),(1594,9335097462319832473764),(1595,93695551328666361425813529),(1596,11806479192865823260701),(1597,1445724207648047164),(1598,37783211921949166198513696),(1599,9224227824150620070042),(1600,11437274089914821238809),(1601,819740900598718518),(1602,1396146124611698710),(1603,127552476291141),(1604,37783211921961260826419231),(1605,1121531010141839510),(1606,15385147571202888736797),(1607,15790975927630359339028),(1608,4259781443474712086255924619149459),(1609,87971467567237),(1610,84122572750881),(1611,616563055420211393316076634262),(1612,4612122897831369687071),(1613,11437274089915827929119),(1614,287221736446443471758726299680),(1615,114852565098911132782731356),(1616,114852565098911132782338093),(1617,92919471218836),(1618,11806208974137992675345),(1619,7084252354570109820981),(1620,136905708339381),(1621,37783101313563761341874224),(1622,1445689568937689110),(1623,19647332212727234408218646),(1624,761195758737367188),(1625,1044960471164297352),(1626,9187334333253817720985),(1627,11843278096073809510436),(1628,9445602261084499468448),(1629,124523971655826516107239465),(1630,113260906135695),(1631,633896029395861152452834492561),(1632,1035953266741813289),(1633,1720442135448969310),(1634,3166850113202627131669033295454382120826470417),(1635,34156213156235533949059120),(1636,37783101322570959992520752),(1637,3137895),(1638,105565935476894),(1639,1121523316177813670),(1640,13171538285660035973180),(1641,1108003719121903763),(1642,118210789040275),(1643,9150553435095270719608),(1644,126035128889807458127323172),(1645,1116968032187777040),(1646,114855074157882070537240605),(1647,77379886400857008009109649),(1648,1107994922022486151),(1649,16712106215),(1650,33551491928950896100589612),(1651,91819959591047),(1652,279807698323500495343442247728),(1653,108312164221061),(1654,4612194981816907989030),(1655,210022760923198),(1656,69521019978091384634785926),(1657,15772475569),(1658,9002826357370088792197),(1659,1720443782971187231),(1660,13171484235866900856880),(1661,1612350795918647366),(1662,13577312604388730921008),(1663,13208422760010325221446),(1664,136904970150000),(1665,1121524412400402484),(1666,9445872513900344090685),(1667,633898146528692006745246269599),(1668,968374536138596406),(1669,4612077865683386621981),(1670,7047444454062500708488),(1671,210021687746685),(1672,9076622340864785719431),(1673,87971199107205),(1674,136905708339429),(1675,16711999717),(1676,140754200436967),(1677,846776246755106969),(1678,8892384591956164354210),(1679,112713230590085),(1680,76473450475217251263070368),(1681,1040435979809603759),(1682,107601666485341776404848676),(1683,103366240837765),(1684,75264118629069119181668520),(1685,9445872513900143747260),(1686,33249297426094277888819238),(1687,9076843046387410083975),(1688,2535603292889062655211326757535792),(1689,124807187701924),(1690,124806717800596),(1691,37783211899428418946850845),(1692,309520072839564499569741529136),(1693,1153027618216861757),(1694,139104932946113),(1695,563016480854884414),(1696,1040432131183132807),(1697,8855256897381701705751),(1698,67102393539577835217404049),(1699,9150242661430939549736),(1700,562997786539450397),(1701,14020088513050674954269),(1702,1031423832416747653),(1703,1108016912255041711),(1704,1107986125795221654),(1705,13208364209916567396390),(1706,1040435979809628310),(1707,1044962121102721159),(1708,279805582186631672750512873504),(1709,279805581928377254618262143007),(1710,100616455241791),(1711,100615380787239),(1712,1080943079768596521),(1713,14130498728526183006240),(1714,9445602261084432236694),(1715,15053020599040051101762),(1716,9445872497403912102053),(1717,8855121781692070961176),(1718,9298239956233342033961),(1719,6494006103054195196039),(1720,107598235332395619655786537),(1721,1121500773102297223),(1722,15385134060406557040690),(1723,9335106449725394895010),(1724,9076870068535266418886),(1725,8855301925678172479529),(1726,37782141889192951520952351),(1727,1720443782971269151),(1728,77380587570812985120686244),(1729,125355601207437),(1730,1121499673590669476),(1731,1121500773102297238),(1732,163285597847656),(1733,564567155771003225575670390932),(1734,115461566177981505834065951),(1735,2150190453584585897409895756611588),(1736,10921224649951651635236),(1737,9003038032051945513128),(1738,968383331761438748),(1739,8634058124478226407589),(1740,210013231210558),(1741,123314603042287727034376258),(1742,111225344864159682825683021),(1743,1130538760830238870),(1744,594282856124500891624589729940),(1745,11806425149670160670752),(1746,1657386792460812336),(1747,1026940575633997924),(1748,7932901679850289528979),(1749,968373436358566035),(1750,10846928735012546469897),(1751,1396149973036482579),(1752,9076766464300138512543),(1753,968380035039142047),(1754,1117018059497611305),(1755,9445872510600199241915),(1756,1026918033095172228),(1757,887303695062114436),(1758,115461677146725808306569278),(1759,108202698242201285109932073),(1760,1720435537305067551),(1761,9150589481488032718968),(1762,886440029462144617835840471141),(1763,981897982156210240),(1764,1396183508611162150),(1765,579421832369791269522193391749),(1766,435807185773826451725500874887),(1767,1720442134173540383),(1768,815239503753126021),(1769,1396146124611641369),(1770,122060220391559),(1771,240188780772685948737334542358),(1772,107599010140684363347304516),(1773,720660063086346375),(1774,1711506404651393084),(1775,1711436585461653564),(1776,1711436585663029340),(1777,968387732626989206),(1778,14020088509750529458235),(1779,14020088509750529450013),(1780,1711436585461653596),(1781,74961333834901890245099640),(1782,210014908588079),(1783,9076766473646994022559),(1784,968373436425642131),(1785,10921215642751927107592),(1786,1720545485649223727),(1787,13134604256868827963428),(1788,13208337187766832357414),(1789,940931148534666665823371108384),(1790,14020088509750529499195),(1791,13208337187768711176199),(1792,13208337187768912715823),(1793,3088741),(1794,1139516820879220884),(1795,9187586565073077551302),(1796,107598678076773038438522948),(1797,307042983687456031321362907180),(1798,210013029646395),(1799,1720497661390233703),(1800,93091568209844249846685716),(1801,1441220604597854240),(1802,108312969494662),(1803,13577312602188096593959),(1804,89464347758918367367462917),(1805,1032535084037082625523725967380),(1806,89464348029139843910148101),(1807,968378385771700374),(1808,122060220710935),(1809,74356870862035935812698271),(1810,118207567093831),(1811,210014103388219),(1812,1139547611433148648),(1813,70730204196258027511496836),(1814,2271899778577775274351287710793772),(1815,1044931881915957381),(1816,74357830281905344559374511),(1817,981902380337037398),(1818,257511175503540295367743766536),(1819,1950092727203184662),(1820,118211594346631),(1821,968389931113570457),(1822,136350716928040),(1823,9335169515514481582200),(1824,9150553435095270621214),(1825,114852565098911131373150253),(1826,11806208975238779363357),(1827,31133566412661804285370376),(1828,7932856640555278843944),(1829,13208332683068297371689),(1830,1085494518219407496),(1831,968361891083747475),(1832,122060219670551),(1833,1117025213370474616),(1834,1400688210098970655),(1835,2398346975800010866710),(1836,1134993975838253151),(1837,75264044833085625088704680),(1838,122060220211335),(1839,2941239),(1840,14942340134597927993410),(1841,14610298741271156064322),(1842,170981440864318),(1843,8228216242957416915008),(1844,134153036538019),(1845,1135007168165814326),(1846,32519705027659348935003224510071125509804759826468),(1847,1044949476517675141),(1848,127557107327109),(1849,127008492937366),(1850,1108003719927685279),(1851,1044960471164190852),(1852,1860038327513047062),(1853,1085495066833854597),(1854,1085495066833854599),(1855,127557309087877),(1856,1044960471835836614),(1857,8412652158497523376263),(1858,255035295425001063863829135382),(1859,2109625634075198725154377962881032),(1860,1616826354777767958),(1861,257522661627091298389806333974),(1862,4739395698190187053206497946864706519367958569),(1863,122060220588167),(1864,8523395679379461947524),(1865,1715907196317302832),(1866,1031424932129833108),(1867,66498484090639526938181777),(1868,1616828004515053600),(1869,1031430430090764457),(1870,139104933036225),(1871,633901773859782885016784609461),(1872,7261894951168312449307894763348000),(1873,11437274089915626545177),(1874,1468220762757849127),(1875,11437445232199360462895),(1876,3456759802610970293228846808983953707041439748),(1877,13208337187768711651407),(1878,1139547611097530583),(1879,114852565098911132446892085),(1880,981886983952621719),(1881,16712081601),(1882,106389051217826614702506001),(1883,9002857884217955819673),(1884,309520072839564499570479824976),(1885,492749102924242514252317917318),(1886,1720443784716410942),(1887,99516540985477),(1888,619044377583625478490983645330),(1889,9445872513900143747292),(1890,1108020211259728038),(1891,7932924198398115102855),(1892,968374535937269908),(1893,77380144830940816776732848),(1894,14056855885013754445856),(1895,9076622340863711936647),(1896,9076798001593969991833),(1897,1724947384545017916),(1898,11274616857),(1899,15938495843074304385055),(1900,9039940542241757790361),(1901,139104933036273),(1902,139104932995287),(1903,111225344855152483302244369),(1904,7785255666367503343748),(1905,16712122597),(1906,9076847541189870796937),(1907,720663361822457991),(1908,87421443252359),(1909,14093821435703349223455),(1910,968361891083722887),(1911,2535588436701712380481371061846033),(1912,87971199090823),(1913,1121530463203934262),(1914,73752887527039391577047172),(1915,1153058410180968679),(1916,6198813158030546354216),(1917,131956831281231),(1918,9187302805307445731481),(1919,9003074085041173471396),(1920,5903665252851260727429),(1921,1157563659411333312),(1922,824242854381551737),(1923,74357424264358147099312296),(1924,1121527164602982497),(1925,1153058410180960485),(1926,1044962121573073092),(1927,36876406948852789460844624),(1928,69520245214845237038596230),(1929,197370525368382),(1930,1031423832416821381),(1931,107598678099293235598630948),(1932,9076901597031260020902),(1933,3088695),(1934,1396151622304153622),(1935,4612194980714980483113),(1936,4612208471721982025757),(1937,37782510779022485043200017),(1938,9002898420463094104198),(1939,9150292209824074612856),(1940,122610379243678),(1941,11806353092075787296797),(1942,4612208471722451795997),(1943,92919471218838),(1944,9076870068535266394319),(1945,1071984270166999255),(1946,136904768790711),(1947,11363716799950764785693),(1948,869282149525799060),(1949,869281050014171284),(1950,1040449725517054102),(1951,92919001432212),(1952,111225344864161882050388047),(1953,999917328669073543),(1954,1071984270166909094),(1955,720660062952030231),(1956,13909394532861196697679),(1957,1108003719927685270),(1958,716156463458975889),(1959,302092432050332777926875299860),(1960,140754468937943),(1961,139104932782273),(1962,140754200461543),(1963,12544781329417321873428),(1964,2352999694038547368199193708699668),(1965,1945623766286172220),(1966,19647332235249081641074710),(1967,11806208975237504303121),(1968,1121523315238346888),(1969,1121499673456427156),(1970,1121528813736091831),(1971,1108007568553951367),(1972,36574286156376082949226518),(1973,11806353092075787255839),(1974,136905574121687),(1975,232751467765222564116929134614),(1976,139104933036264),(1977,75264266387692935362035880),(1978,136905708339427),(1979,76473561187228334476247204),(1980,9076766473646993891463),(1981,16711999669),(1982,1616828004045307942),(1983,11363757332347545362452),(1984,8560081976655523029127),(1985,93091568047714663261249556),(1986,1860055373164896318),(1987,72846340947966137193267332),(1988,8560329705974398263431),(1989,126035018222850514941829173),(1990,11363716799950899027988),(1991,77380144848956864553558185),(1992,226507516444776),(1993,968373436022988947),(1994,9003056070092773687460),(1995,1044949476048183449),(1996,936857587298803845),(1997,1396151622304178198),(1998,1108007568822427798),(1999,140754200477877),(2000,1135039063399170237),(2001,170982179242088),(2002,1121531563521925289),(2003,136905372475561),(2004,111225344864159681416273961),(2005,15237479035876762239014),(2006,139104932782249),(2007,1396198901773951026),(2008,1031423832416788613),(2009,139104932995241),(2010,100616052613255),(2011,122609372602526),(2012,131957436039345),(2013,1387144422915194909),(2014,1040435979809603750),(2015,139104932995255),(2016,89464348038150891925479432),(2017,15238406772449782194214),(2018,711647912471830561),(2019,1396180210076278806),(2020,140754200223925),(2021,9335137998564367016093),(2022,119860593524761),(2023,981897982155882520),(2024,1612398075589746789),(2025,1693419988130340905),(2026,114852565098911131373051949),(2027,131957302001805),(2028,9445872506202622533789),(2029,2941237),(2030,1441187618913255455),(2031,19275915564526235429943464183411818532),(2032,119860593524857),(2033,89767022214937607485693993),(2034,1697908740726382630),(2035,135802303979653),(2036,9076766458802244731033),(2037,1441187618107940889),(2038,87971199082632),(2039,9076798001592157913238),(2040,107598678058756990325727277),(2041,7932820615056929751176),(2042,1925272),(2043,968378385771577497),(2044,968378385771577503),(2045,15089914069593136472110),(2046,1391648023146627120),(2047,9187537022174278197311),(2048,136904970141877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2652806,get4 s2652806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2652806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29ec801c75b17c5 0x10fc5498fff1356 0x3f7a4d5c0d91462 0x18fc11e82110eaa) (w 0x3f7c8008a029fbf 0x2a1417a900314f6 0x12ba7ffc9e919e6 0xd1c6c7500180fe)) (q (w 0x4e433e5003868a 0x29bc7838393084a 0x33cc152877f0e56 0x1da415080d91356) (w 0x3ffe4d58fff1436 0x315c11e8df917b1 0x37e64728b9311de 0x1fa624287e910e9))) (q (q (w 0x39ec66a8e7d08cd 0x15c453048758952 0x39ee5378fff1526 0xfcc48c8c5508c9) (w 0x78421d89771233 0x36451882f5037e 0x246421d4c558272 0x36451882f503aa)) (q (w 0x21d4246885c9233 0x254c5e580f501f6 0xe341f9843b03b2 0x4e462a891912ee) (w 0x23bc6fc88691436 0x27a432282f5138e 0x3ffc5498cf3150a 0xcd42948a6f1462)))) (q (q (q (w 0x36414d89ab066e 0x286a43ace7b0542 0xfcc1fe89199ff2 0x40044a981d90876) (w 0x231c4cb88750902 0x1d243b988ef10d2 0xcd417a85291cf6 0x1914150829b066e)) (q (w 0x33cc54289ab13d2 0x3645188fff1526 0x1f7c3ff487594de 0x1f6e3ed80648fbf) (w 0x1a662c8859f0d31 0x1dca3ffc1d90875 0x165c3ce49ab8e8e 0x1b7c6804c558f12))) (q (q (w 0xa8406c829b066e 0x21d643a867910ea 0x100c1fe8919132d 0x49c2b1491987e6) (w 0x29bc43a82829cf7 0x1c8c39983708507 0x3fe63b78fee90eb 0x99a7ffcd8f04e1)) (q (w 0x40160b08ce7025a 0x98a803c0550931 0x3de213dc04904f6 0x1b044064f7980aa) (w 0x1dfc3b3867ca013 0x9f4805c75d0cfb 0x29bc21f8a930506 0x28c417a82d8a01b))))) (q (q (q (q (w 0x8d45ed500f81b2 0xd0c06c8a310506 0x339a5edd00d1406 0x99c5ed900f037e) (w 0xa0c67982a106f6 0x1fdc659816297b7 0x33cc13d84c30932 0x2f6c50d82510542)) (q (w 0x10fc549828304fa 0x9ec0df9005037e 0x401614182a119e6 0x322c2b281b10849) (w 0x4b459f81610e52 0x33cc13d80d9054a 0x1da4141827d0542 0x10fc5498bdb1436))) (q (q (w 0x9ec659815e854b 0x94415284990542 0x9f43fb84c319e6 0x2a4c5ed8a1b0506) (w 0x35f44cb427b887e 0x2a5c1df827b024a 0x28c417a8b3f0eb2 0x280c141827d01b2)) (q (w 0x2a4c5ed8a1b201a 0xa945309005087e 0x3404549427b9fea 0xa6c19b86df087e) (w 0x9f606c827b0542 0x29bc01f8ee9132d 0x2a5c1df8263066a 0x1da414d83371c52)))) (q (q (q (w 0xa0c150827b04c2 0x28c421f8a9319e6 0x9f4524895301b2 0x1d045a3853a84fb) (w 0x1da4345868d069e 0x9f4501875d04c2 0x98c005843f1526 0x33cc14182a104f6)) (q (w 0x1c043bf42a5898e 0x9f4501875d054a 0x1da406c829b066e 0xa0c150827b04c2) (w 0x36621f8a9319e6 0x9ee60e88af1aa5 0x20f213ecf1f152d 0xedc1088f17172a))) (q (q (w 0x1d443488a3b078e 0x2e4c7e890008507 0x143c28c88f5125a 0x18ec2cf8acd0f3a) (w 0x1d0c3ad8a7b0d22 0x2a5c3c3895317c6 0x251454286bd0f9e 0x2a3c345868914de)) (q (w 0x29bc2bc87810fa6 0x29bc3ac867c854b 0x16dc0ed85e8866b 0x49c2948565125a) (w 0x23fc44e856b14c2 0x1c8c394859f17a2 0x1f5c383850f0cfa 0x1a1c34480d90f02)))))) (q (q (q (q (q (w 0xefc01f89970ea2 0xa945188335152e 0x179a06cd00b1406 0x32c10c42a5847a) (w 0xd0c1c5836706fe 0x309c6208a3f0486 0x315c3c38751077e 0x241c559890f0fe6)) (q (w 0x29ba065c3fd1d7a 0x8d461340d981b2 0x36606c8ff4866b 0x23f45c988851d19) (w 0xcde2f688f511f6 0x27a419b859f0f39 0x3643a686390cf2 0x2a3c35e86910f0e))) (q (q (w 0x39c3be8a850fa6 0x36221fcd3d152e 0x19e44f444c39a02 0x1af43ce8337098f) (w 0x2a143c384c30d22 0x10fc3bb869901ce 0x2a5c3a680d90c72 0x131a073ca6f1a7a)) (q (w 0x330c48488b30c62 0x3642dd84c30d7a 0x1da450d8765150a 0x39c3c3876714c2) (w 0x39e5378d3d152e 0x20dc1f98e6117f9 0x10fe1d783b708a2 0x364073866d14f5)))) (q (q (q (w 0x1ba42168ab881cf 0x2acc466890b147e 0x1a444588b93116a 0x362216c7870d7a) (w 0x3fb442e44c7898e 0x25dc03f8ee91926 0x7340ea892d132e 0x280a29dc1bf03b6)) (q (w 0x2d1c7e4875904fa 0x130c26380e71462 0x9f606c866d14f6 0x24647f785b716f1) (w 0xff474c89b88b77 0x16dc598467d861a 0x1d041c98d5919e2 0x34a41a783af07e6))) (q (q (w 0x271c346829b1cb6 0x39c518868b0542 0x2a1426184c704d2 0x8d42dd429b8ece) (w 0x4b414d8a0304f6 0x14ec35e867d1436 0x9f43bb857912a6 0x29ec2b58a610ece)) (q (w 0x18e4330866d150a 0x28c4263830d01b2 0x203206cc4c301ce 0x10d2073c6950d26) (w 0x364537427d875e 0x8443aa836481b3 0xa861fe8e868537 0x2d12261ce93147d))))) (q (q (q (q (w 0x131e3a885ed0422 0x16fc29dc6c70f85 0x19f63f288c08b77 0x84e10984730bf9) (w 0x1bb2343c3f71c4d 0x1f82344c4f50d86 0x10d2345c8330476 0x160c3ce468d861a)) (q (w 0x1843f046998f12 0x217611e83828fcb 0x22be3c583b70f3d 0x2b74460c7871985) (w 0x24b618484349233 0x254e37682af0dcd 0x91e123882f103d 0x25de20083f7106d))) (q (q (w 0x18924cbccff1571 0x1c5430f49c7846a 0x280e35e8cc313d3 0xb6e16982db0c3d) (w 0xd9206cc0d915e9 0x1fcc21a8c1704d6 0x200250dc86918ae 0x1f9a161c2c30002)) (q (w 0x2f941b34a318476 0x29263b988ef0fe6 0xffe1ff85131019 0x2986237850f0955) (w 0x3d7a47bc35711ed 0x1d7c3064a6f83b6 0x2a1607987e094f7 0x2a3e41d820d106d)))) (q (q (q (w 0x1e7a549c7e712ed 0x1e2c3cf4a978d3a 0x2bd61fe87c48f17 0x2d1610883bd06c5) (w 0xa4e1e6829310b5 0xf361dd821506c5 0x354a42dc3c3152d 0x1bc4494a9784d6)) (q (w 0x3f41ef8d8a972b 0x2dd607e8b7497b7 0x2f6a5f1c3b50f15 0x2f964be8bdb83da) (w 0x33c65018d5f16c1 0xa9a679c25d0c65 0xe4c20984170406 0x3862680c0d90722))) (q (q (w 0x7413c4d298032 0x13ec373401d8032 0xbe441944fb89e6 0x82c1dd836285f3) (w 0x35663c78dce9a7b 0x15a6c5c4071c19 0xbec4194dcf814a 0x165c43d4e0d860a)) (q (w 0xc0c17c487b8b4e 0x1a94334860e85f3 0xeec1d88ffe8607 0xb343ed82749c33) (w 0x11743f0883305f2 0x9c622e8d8f04e2 0x1bba17cc7d11451 0x135e6cd84b509ae))))))) (q (q (q (q (q (q (w 0xe3a3edc3bb0869 0x1142714c2050406 0xd141384e5b8576 0x189611e862484e3) (w 0x182a027c04f05d1 0x44c6d742e98caa 0x36be359822c8227 0xa9a174c5ef05d1)) (q (w 0x36420a42a781b2 0x23c606c88f0882b 0x1faa622c0d91889 0x3641ed47eb81b2) (w 0x319606c8c6487b7 0xf4a631c0d918c5 0x36468343d381b2 0x2d9e06c8b669a0f))) (q (q (w 0x300a6bbc0d91aed 0x3645f64c0381b2 0x32fe06c8cbe97db 0xc9a004c0d90011) (w 0x364007432781b2 0x4e06c8012801f 0x337a6e5c0d91b95 0x36468e4cdf81b2)) (q (w 0x348606c8d209a3b 0x38aa618c0d91861 0x3641d34e2b81b2 0x3a1e06c8f72874f) (w 0x6e2597c0d9165d 0x3646cb41b981b2 0x308606c8c209b2f 0x252a06cc0d918b5)))) (q (q (q (w 0x7b44b74c5b95c2 0x3a6600488de9d1b 0xe341c8804f0375 0x13e1a781250832) (w 0x1bba556c7631559 0xfe441b4f73861a 0x2400988ba9fa3 0x3fd635e8fa89fdf)) (q (w 0x3a627ffc2351aa5 0x183274cc013001e 0x4016335821f0d52 0x21fa805c0f11d19) (w 0x2c92806c0090026 0x104c5974b2583ce 0x32e2807c45b08aa 0x403c1ea8d77165e))) (q (q (w 0x403e2f685fa9973 0x3e52596c7231659 0xaac21a465b8cb6 0x20da7cac3650432) (w 0x27ea808c3b10776 0xdd2809c94b01da 0x24fa80ac2050402 0x3a6074893501e2)) (q (w 0x244a80bcb8712dd 0x245280cc1df03ca 0x245680c895b03d6 0xa325b1cb6312c1) (w 0x180280dc3310cee 0x3ec46e501d8d22 0x77c4c4501f81ea 0x3ec4485021964a))))) (q (q (q (q (w 0x88c629502381ea 0x107415350258ec6 0x3d40ae5027883e 0x6e60b781b8a053) (w 0x24d407c810111a9 0x12ac33b852aa057 0x8541b2502d895a 0xd5c455502f8776)) (q (w 0x4036007900c9157 0xa9a7f7c00f1fdd 0x145c40350318826 0x19c4597828ea067) (w 0x6e274dc2231d36 0x105c81841b9823a 0x4bc09a88dca063 0x40de36287c4a06b))) (q (q (w 0xd920dcc0110371 0x312415342b38566 0x37b421a4c49a04e 0x40ee36286e8a073) (w 0x40f67178233050d 0x2a0a81fcce50f91 0x1a0411a82530c3e 0x4bc52950418d06)) (q (w 0x311c3175043826a 0x319e63386eca08b 0x2fb2823c2ef188d 0x41261a78c6f1a02) (w 0x2cee1a78b3b18c5 0x29ca825c0170fcd 0x1d745a7504d8ada 0x15ac8268769209f)))) (q (q (q (w 0x3bda826c56b13f6 0x87c63a50518cc6 0x41562b48a3ea0a7 0xa3a80dc0812035) (w 0x373282bc6770632 0x1af467f406980d2 0x346e1f68d1a9b9b 0xa9a359c6b3054d)) (q (w 0x15ac539505998ea 0x416282ec56d20b7 0xb8460189b51a66 0x19c44dac28b051e) (w 0x22ea82cc2230106 0x2b1458c505f823a 0x183427286b8a0c3 0x3e1447a50638c22))) (q (q (w 0x3f4632836e9f0b 0x419e23f84b0a0cb 0x15424c84b71f0d 0x88418c8e77051a) (w 0x3adc1ba87d718ca 0x20c5c480fd1752 0x32cc02a82669d6f 0xb74145837505c2)) (q (w 0x1d9439980830cf2 0x419a7c3c75d169e 0x419e73b84b709fe 0x26d2834c86911b1) (w 0x2fca4dac2231712 0x1e1c2d483c507fa 0x29d4509896f1452 0x20c0b081bf0ea6)))))) (q (q (q (q (q (w 0x58417a844f14d2 0x126402a8053051a 0x3e1c1108e7720ce 0x1ccc3b287eb1d6e) (w 0x2d3c0418af70e5e 0x15ac3ae854f0cf2 0x17f464386ec97e7 0xa3445288cd05ea)) (q (w 0x33ec02a88b11726 0x39dc83384810932 0x8843a985ed0d7a 0x29a45358a710412) (w 0x2bdc4da87cd1f0e 0x2fcc33c8083134e 0x4174826854f0ad6 0x321e6f6903a97e7))) (q (q (w 0x1ba275bc7651f49 0x397c6a94f878556 0xd4410d82a69f4b 0x4136632837306de) (w 0x187a034c32300d1 0x1272191c6c10482 0x15ac4a5449d8d2e 0x2fce5f986c18ade)) (q (w 0x27ea835c7151cd9 0x2fce5f9906d8ad6 0x183a837c5d51511 0x16c2838c6a708ee) (w 0x16a44b750738b0e 0x40e62009038a0eb 0x12b425884ff0931 0x234657488d08933)))) (q (q (q (w 0x1842574d0271841 0x11ec610c7230e5e 0x417a83cc22520ef 0x1204659505f8246) (w 0x41f67898d52a0f7 0x99a83fcce108d1 0xa3c145908185c2 0x42161dd8ce4a107)) (q (w 0x421e28782f50dd9 0x42262d385971019 0x1a7a68ac66f1a29 0x111c645467d8cfa) (w 0x3a342078d0aa117 0x4236291870c9a17 0x423e1008203050d 0xcd2848c66f0f01))) (q (q (w 0x1bb2849c28d155e 0x425e46690958a32 0x42660ed83110875 0x3b7a549ca930f8d) (w 0xfd47e84edf8622 0x426e2018b609fa3 0xa4a83cc67120f1 0x114a158c39b0562)) (q (w 0x427619786ad2062 0x37606e816f1d81 0x11cc760cb930dc1 0x3f8c1b48bff1082) (w 0xd0c3ab82110bda 0x42864d38972a13f 0x1b54284850b0841 0xbc42e98cce8843))))) (q (q (q (q (w 0x174e36d82eb05de 0x1b5650a86671439 0x3b02851c66d1429 0x17ec45688a3105a) (w 0x3b061a185ed0422 0xe4a210c4210ba5 0xf844e845d3819e 0x1f8c78349d18f9e)) (q (w 0x2e2c48250a5871e 0x1d5c7c5490586c6 0x429e36785d49f17 0x1c2a854c7930f6d) (w 0x5c468e50ab8d9e 0x1eb40cf417188ae 0x1eb6308860b0056 0x41aa856c6c51019))) (q (q (w 0x1f243e386c50d86 0x3ec3d6506b9ab2 0x18423d6c75f08f6 0x36be3af860b1b5e) (w 0x294a5d3c083174d 0x8ac30850af80de 0x147438650b188f6 0x1e4c68e84771b2e)) (q (w 0x29a26cbc60d0c16 0x3dda859c9e10c96 0xd547de4f778ebe 0x2e24597828ca16b) (w 0x257439a8d96a16f 0x365e352875f1a56 0x191e538864714d1 0x27525c4c0831711)))) (q (q (q (w 0x24ea85cca050c9a 0x89432d50bb9712 0x84c370465b88f6 0x214c45287dd116a) (w 0x8442f68753109e 0x243c50150bd8686 0x2e4c5618a02a17f 0x79c0928d649407)) (q (w 0x62c0458cc49acb 0x41168228632a183 0x365a861c75f14fd 0x92c81e4d978cd2) (w 0x1c143688d76a18b 0x25764ae8d1ca18f 0x3042853c489214d 0x14748554c1188ee))) (q (q (w 0x432635682a6a157 0x3cc2857c079215d 0xb843824f318d9e 0x432e85e838a85c3) (w 0x403a866c3fd0c7e 0xbac170500f8c7e 0x2c6e58d8b9a85c3 0x2ede1fe8bb7086e)) (q (w 0x34ac3bd82bd0c19 0x1a943af872d0e5e 0x25ba867c6670f9a 0x16b43dd41cf839e) (w 0x8d42ea50d18f26 0x409c0dd50d38d76 0x3bfe32a8efe8377 0x1ba286ac63f213d)))))))) (q (q (q (q (q (q (q (w 0x33e478b50d7919e 0x3ed407a88c899f3 0x58286cc15d1a26 0x1f9c80850db824a) (w 0xda41a38270a1bb 0x305a138c8231082 0xfe411b8c69109a 0x1ace3ca86b2909b)) (q (w 0x437e1c5885116c1 0x9bc05180b30875 0x2abc3ee82df10be 0x1b1411b8c2710a6) (w 0x1f9c3f090110ffa 0x1ee2051c3fd061a 0x2ce1ed87b70d66 0x1dea359c3431f75))) (q (q (w 0xbfc80842a98552 0x402635f90088ffb 0x16bc292809109dd 0xd92870c6b108ee) (w 0xd8470c420b8416 0x31ce07d8c729c33 0x1842871cffd06c5 0x2b0c5cd50e5805e)) (q (w 0x2c6e58d8c3aa1cf 0x2da4874cb9b06cd 0x10d442f88611586 0xff47fe8366a1d7) (w 0xb46dd50ed8686 0xb1e27682c69b77 0x3ec2276c76b1025 0x6148104813869e)))) (q (q (q (w 0x4086092905e9f63 0x429a82fc66920e1 0x1d6c78550718cbe 0x35c631f8d709e17) (w 0x7da612c7451849 0x1d8c85841f78eb6 0x3e363a58f8ca14f 0x3cc2718c76d1c61)) (q (w 0xabc7054f318cbe 0x3f563a88fd49c17 0x1e427e9c7451fa5 0x190467e47918eaa) (w 0x1ef63ab87bca163 0x10b27e0c6451f81 0x1d4c109442d8c76 0x32863a88ca08427))) (q (q (w 0x40ba263c63b098d 0x1d3480e502f8eaa 0x3abe3a88eaea03b 0x413264fc74d193d) (w 0x1d7c059504da02a 0x32363a88c8c8167 0x39a24ec67f0939 0x1f4484e40e78cfe)) (q (w 0x40263409008a13b 0x30525f6d01517d9 0x18fc13d4c158482 0x5b63ab816c84f7) (w 0x33e2760c63f1d81 0x8443704cf98c76 0xcde32183368dc3 0x135a04fc1c1013d))))) (q (q (q (q (w 0x37dc736445f88be 0x7600e8e1889af 0x2d363b083ed1699 0x3232034c1e100d1) (w 0x1d547f14c8d8792 0x13e0f3804e9c33 0x42f20dcc0f50371 0x1d547604e6d8c7e)) (q (w 0x117e6d2845e9d83 0x2cb2230c76508c1 0x354a7f1c3ed01fa 0x42f611a8fa91672) (w 0x3bf44c881c31ab5 0x1082877c3af1806 0x1434667825f00a2 0x17bc33087650912))) (q (q (w 0x333c02881b6a1e3 0x14e4262848f014a 0x1fe43c985ad02e6 0x26ec87081e121e2) (w 0x243c38e8c58836f 0x14e635e8b611a5a 0x432262cc56b13c1 0x43263db87b90f2a)) (q (w 0x1b4c38550f187b6 0x2cfc50946d38a3a 0x43d631d8bf2a1e7 0x210287bc63b14d1) (w 0x1e3426b4fab9f56 0x2c5c1d886c30e2a 0x192418690eb0f92 0x309c5388557046e)))) (q (q (q (w 0x2b0c45487cd1f36 0x21044238ef7155e 0xd0c866836914d6 0x1d6459f8a1307fa) (w 0x1d5c2b7856b08ba 0x407c0ae44d78422 0x26445c381251f6a 0x22941098270970f)) (q (w 0x8443ab89071586 0x172c84d42718bda 0x438e1f990e2a1d7 0x4944b7838d077a) (w 0x9c48758991170e 0x33e411a823f0d2a 0x1af41868a1304f6 0x19cc5358a71213e))) (q (q (w 0x84426b86390cc2 0x15ac536856f1296 0x407c7a342718eae 0x1204247849f0ab6) (w 0x22343e486bb0c5a 0x135e62b890f10aa 0x66a06ec17301b9 0x8242c88c751556)) (q (w 0x16dc1b4854d036e 0x213c26b8b6915f2 0xd0c3ab852f0a9e 0x1f343b284a71426) (w 0x19b43ac8ef70f5a 0x18ba0b9c46f0bde 0x309c08382350842 0x17bc3b2842b1f36)))))) (q (q (q (q (q (w 0xda43d484bc8843 0x213c0b98b6901ba 0x405c3d68daf0842 0xff4215854f1322) (w 0xebc2f787650686 0xc3487683bd12de 0x1d5c4f087cd14e2 0x1d6477b84a71426)) (q (w 0x18b206ec9fb0cda 0x315c240890f174a 0x172c55f888b0ab6 0x1d942f780dd022e) (w 0xff433689fb0a5e 0x3d5a06ec4a71426 0x1cb461087b708de 0x18920b9c7590ef2))) (q (q (w 0x190c35e90df0aaa 0x8240b987cd14e2 0x22d41b38369075e 0x213c4298b6915f2) (w 0xd0c06e8a6b0716 0x129c3368a1307fa 0x252c3ab827114d2 0x15bc29789e113f6)) (q (w 0x214487540dd8ad6 0x155c71b4173957e 0x29a2138c5391172 0x2c4c5098639213e) (w 0x3d545a58a6b0f02 0x1b822adc9e113f6 0x18923d4cb930fba 0x213c45883810ab2)))) (q (q (q (w 0x2b4c2ad488b847a 0x3763ac856b01ba 0x18fc11e82711371 0x397c312427187fa) (w 0x14e42ab85550706 0x223658984e88ab7 0x25bc1a789bb21dd 0x29843764aab96ea)) (q (w 0x2e4c45288cd0bfa 0xe4c11a8d531162 0x2374670806f0252 0x238c1b9820901ee) (w 0x1da41a78aab18a6 0x2e3453886bd0eb2 0x29864d38a6b0bda 0x1d4c53082711425))) (q (q (w 0xc344d38a6b0c86 0x9c62b58b8d14e2 0x284c11e83fd0ab5 0x190c1388a69094e) (w 0x29ac5c68a710d7a 0x3a7a138c56b134e 0x2b5c5698a290cda 0x1e644f08b8d04e2)) (q (w 0x1b04138c56b0eb2 0x48c80f40dd81ba 0x156e0ef8cb11e5e 0xa320b9c3fd02e5) (w 0xbd48494335866a 0xef47dd90ed1082 0x5cc4c8855b12de 0x20c8798ad30686))))) (q (q (q (q (w 0x29ac538867915ee 0x1d5c7d987591d6e 0x15ac06e86c113f6 0x26d487b8bf294c3) (w 0x19e40418a6b14e2 0x3adc7d9894b06ba 0x15ac06e8a611557 0x2bf206ec7590ade)) (q (w 0xad43744a618cd2 0x409c6a28c48957f 0x37606e905a95af 0x24d257ecb1b086d) (w 0x26e258dc1d503b2 0x43aa5d2c23d1d12 0x25bc4518b871586 0x29c44fd80f11ae2))) (q (q (w 0x27845348a6b15a6 0x3b6c2b5854904e2 0x1da425389a71696 0x3126360875901ba) (w 0x17bc21084d71b5d 0x29ac3b286610a9e 0x278450983fd21be 0x2092210ca7113f6)) (q (w 0x213413c9011128e 0x108453482110c92 0x1f9c0ad805900f2 0x45c08c8991202e) (w 0x50c22e81070aae 0x25bc4fd8a1314da 0x46653889e1061a 0x8ec493805b04dd)))) (q (q (q (w 0x17244c880a3036e 0x36bc26b85b70b96 0x11742a785ef0f5a 0xebc2158a6d0286) (w 0x10ec0df88530fba 0xff44fd8aaf10be 0x29c44f0830d1426 0x1d943ac8f550cc2)) (q (w 0x31a451890108147 0x190c00e41b7909a 0x6dc53480a314d6 0x395c42983610fba) (w 0x38418681191f36 0x2784536814308ba 0x29c44b789fb1426 0xbd47ef8a68803b))) (q (q (w 0x3d545da8b1314d6 0x2e3400e8a2915aa 0x3c407280f312de 0x9c44f08a1313f6) (w 0x1e64624856b0a92 0x1b043ac80dd0a5e 0x28e5578fc2803b 0x364a00ec01d20b5)) (q (w 0xe0a08cc76107b2 0x3c44b941b790a2 0xd86078897084e3 0x2ae2210c6c516f1) (w 0x172611e84d793d2 0xff43648e651d4d 0x43cc0b990168f5b 0x29c453586791946))))))) (q (q (q (q (q (q (w 0x27ec0788af715a6 0x1b042b58eb71f66 0x1d6400e80dd01c2 0x15bc2b58aaa81bb) (w 0x416c00e875901ba 0x278c31e89e4803b 0x191453540dd9982 0x1934538417393c2)) (q (w 0x15b400e4a3193c2 0x1cbc39e83909557 0x3bfc15e877a95a7 0x5ec2c742bd8bde) (w 0x2c7658e8a6a82f7 0x4132624c0f321b9 0x36dc1534c7581fa 0x1eda658c7611806))) (q (q (w 0x27fa660c7350e4e 0x25526a2ca050c82 0x22944824daf8106 0x20da482c21116d2) (w 0xec41dd89770842 0xd8c10b89b28843 0x10824d9c755079a 0x2da470d44218ffa)) (q (w 0x386e32490d71b6f 0x9e401dc03b0491 0x207c01d424998d2 0xec41dd82d3105e) (w 0x43c418e84568077 0x80c1c942d387ce 0x1ff421d4457840a 0x2bf23fec977086e)))) (q (q (q (w 0xb8c153481f87e6 0xcbc84e870c9c6f 0x39963e790509caf 0x291a744c30912ed) (w 0x26ca74fc46d08d2 0x20da217c401085e 0x10f277bc3b30782 0x4042744c4371d12)) (q (w 0x1ff63fe8e890522 0x10f2744c34506cd 0xaae1dd83630556 0x1fcc708c7551c21) (w 0x3a8e1a18ea29dff 0x3d1e2068237182d 0x3d5e18683111235 0x15a455c11f1155))) (q (q (w 0x15e24a86370a16 0x1b32052c0a5017d 0x2f841b144959072 0x57402c80e104f2) (w 0x3ff414d450b82c2 0x116c1738d768d9b 0x110412b4be188b2 0x3bc37042579aee)) (q (w 0x2da43ee88b51c22 0x3be1a1884f10a6 0x34827e1c0831765 0x195415e4ffd83ce) (w 0xa6421442bd8d4a 0x21047084429852a 0x1fcc6948e10a09b 0x3b0480788ad105a))))) (q (q (q (q (w 0xd0c3aa863f0422 0x341414d4ec1847a 0x2742682c3431d82 0x180e1f0877d0c06) (w 0x43224e8c5090e11 0x147425750519aee 0x3e5e3328f96a127 0x11aa84ec6dd0e11)) (q (w 0xcc4146509f8992 0x435e18e8d76a193 0x10ea404cef71011 0x20241fc90eb85ee) (w 0x403c135893887f3 0x197c855426b8e8e 0x24e620090ea9013 0x229485886bd04d5))) (q (q (w 0x234c4728b9311ce 0x3841b1426b91da 0x42c612e8fbca157 0x2692875c23d1405) (w 0xc247e84e699cd2 0x2b6a7e8c43d086e 0x10f2241c6bf0906 0x4032877c3c10602)) (q (w 0x3f0a28fc5250a3e 0x10443e450f18406 0x3e3e3e88f8ea1e7 0x1f9a87bcef71fa1) (w 0xd7c78b50f98f22 0x26d633889b486bf 0x43ee4a7864112a9 0x42d685b84132169)))) (q (q (q (w 0x384287ecfe50ee5 0x1c5466150ff81c2 0x39161de8e44a203 0x440e28e85230011) (w 0x32c263fc41318fd 0x28d2658cc031ad2 0x244a6b4c7cd0fa2 0xa6a489c1d503b6)) (q (w 0x7541de843d1606 0x2e5e5cb906aa20b 0x2c42835c3fd13ad 0x4b45854947928e) (w 0x122c33286329623 0x44261df8c3ca20f 0x442e3b78b57167d 0x279a886c59f14d9))) (q (q (w 0x2a346d2830d0cf2 0x41046ae4da58c72 0x1a143318a831572 0x16dc3e44d5d8c72) (w 0x41061c68ff907e6 0x16dc54186290ac5 0x1a0434287c91572 0x307c2538a78a21f)) (q (w 0x443c1f98d871402 0x279c1869041046a 0x20b45c98ac31aba 0x2a346d288d9119a) (w 0x3a7476e8b3f145e 0x4b43b786810eb2 0x29b41088cd8983f 0x188453c8a8d1162)))))) (q (q (q (q (q (w 0x2a0c4f384a70ce6 0x18e424086290cf2 0x1cac39f8b3f0ace 0x1a046c383911402) (w 0x8d4096876f0d06 0x34b46718a829abb 0x1a0434186390eee 0x1a148868c9e8eef)) (q (w 0x34b43e98a8c9a5b 0x29e45008eaf145e 0x2acc3bb8f351952 0x1a1433f87c9120e) (w 0xfcc11a876f0d02 0x1dde60f8a951aba 0x18a45418f130c41 0x12043948b3f0c72))) (q (q (w 0x1ddc2db85630aca 0x1dbc34186810d0a 0x35741f98235025a 0x2eea310cc1f152a) (w 0x2d1c3c087290cf2 0x2a546ae83870c42 0x44343ce4621983e 0x1d4482089071566)) (q (w 0x18841c9834f1402 0x1a1433f8c1f152a 0x1886096876f0d02 0x1884548857714d9) (w 0x1b3c6bc46219432 0x1a0e39485608c53 0x293a342c75d1695 0x190c6744777861a)))) (q (q (q (w 0x15e45364a19861a 0x188652f862112a2 0x12dc29186dd0c9d 0x366c2f4464f852a) (w 0x17062e085e8968f 0x2f42345c2370d15 0x2b0c4808b190bbe 0xe5a5ddc8410fe6)) (q (w 0x19243744c1f825a 0x90483e4ce98d22 0x2ee43d24d2d881a 0x1d4407885a906ce) (w 0xf4468e47a58792 0x180632486009abb 0x35e635683e50f71 0x3b126d2caab13f1))) (q (q (w 0x745324ec58e46 0x41f64528e08803b 0x44362208b771aed 0x11aa887c5070e11) (w 0x1dbc5c851119cfe 0x444e5558e329723 0x1582414c23d1051 0x1d7c3088c210e76)) (q (w 0x445e1088c6aa22b 0x1a0a56cc72315b1 0x1cb46cf46838e46 0x2b645ab87b29b3f) (w 0x162c2eb47b39b3e 0x1f2256cc5630ace 0x119a5abc5bf0d86 0x20ca88cc13b0266))))) (q (q (q (q (w 0x1ee26fdcdfb1bfa 0x2a5c2fd511b8fb2 0x241c48488a51166 0x17b446086bd1956) (w 0x247254bc6910e9a 0x10645844cab80fe 0xa6414f83389613 0x82e1e3820a853f)) (q (w 0xce639687371b79 0x158201ec03d0c45 0x15826dec7330e7e 0x130a88ec46908d6) (w 0x2842261c3fd0f0e 0x2314351511f9556 0x14546ce46a39072 0x44861de803e9b3b))) (q (q (w 0x30c2891c3c91475 0xefc01f51258fa6 0x44960f69124a24f 0xc7a894c3551a39) (w 0x75c652431f861a 0x12dc26e84f6a257 0x23e403b8e9e89bb 0x13de45582530516)) (q (w 0xa3c38180310961 0x81c31948f980f6 0x1dac2458e9f8406 0x2eec64e512d936e) (w 0x8443aa83bf0536 0x423a5ddc3fd0686 0x199c61a508f8cea 0x12144368832986b)))) (q (q (q (w 0x272c35e88c8a25f 0xa5c3ae83f0a263 0xfc61518201040a 0x270c4d086632259) (w 0x21fa899c6bd1e3e 0x19cc5c489bb1776 0x22ec4479133112a 0x1c00888eb04da)) (q (w 0x44c2899c54f001a 0x1c00889a71db6 0x44cc46f5131801a 0x224489889d307e2) (w 0x1d9c00680070022 0x26848478894a263 0x10d414d8a3f05ea 0x241c43487f31566))) (q (q (w 0xd0c1df87c5121e 0x22ec44788df07fa 0x44c4475826d07e2 0x4444887870f32) (w 0x39a214dc00d000e 0x22e413d886904fa 0xff4318823d061a 0x22ec44788c91396)) (q (w 0x23ac13689a71db6 0x274c3ac8b4f10fe 0x1c00888910536 0x9f68988767001a) (w 0xa1c841807d0675 0x80c100800d052e 0x195c831429b853a 0x1e6478f89bf0eb6))))))))) (q (q (q (q (q (q (q (q (w 0x272c1038201052e 0x4468488baa0c7 0x1092684c00d000e 0x1da471484572042) (w 0x3400380111176 0x274a151c2a3053a 0x1f344dd887f1776 0x1c0088b2b1712)) (q (w 0xfc2212c673001a 0xfc613e89b71556 0x237c44884250545 0x1c00689cf07e2) (w 0x1bc47aa44258022 0x183410187650c5e 0x81c3ad82010cce 0xe2c1218f949657))) (q (q (w 0x315c3f98c270226 0xd0c3cf890110d2 0x232415183fd0f0e 0x274c3a883bf1656) (w 0x199c306868f0d4a 0x80421289bf0eb6 0x26dc44889b1040e 0x273c1f888df04fa)) (q (w 0x44e0088007001a 0xdec30b86790535 0xa6e08989cf0546 0x315c45a890f09ad) (w 0x8f41c5864310a6 0xa8c1fe829b10fe 0xfc446f88910d7a 0x272c0088007001a)))) (q (q (q (w 0xa6e49d89cf0226 0x274a151c6631711 0xa8c43f90631556 0x237c089829b1386) (w 0x273c13e89b707e2 0x1c00888911276 0xff445d4113801a 0x1e1c56e87c484fb)) (q (w 0x15b44db429b8e8a 0xfc62bb89ba8547 0x3cc16141138226 0x2a12161c34301ca) (w 0x19e485d442581ca 0x386410887c09363 0x2eac44781610c7e 0x34003801104da))) (q (q (w 0x15ac4db47c1847a 0x30bc4c081e70f82 0x26c443f823d0686 0x26ec008800d000e) (w 0x34123e0c93b0226 0x1cb4447888b16d2 0x3d4474e8b13136e 0x1f044e987590f9e)) (q (w 0x3acc4e586bd0c86 0x1c00889b110fe 0x273c0898343001a 0x18fc54b47c187e2) (w 0x272c44789d31303 0x3acc2538e9d10fe 0x40844c685cb1362 0x81414b87691a02))))) (q (q (q (q (w 0x22ec08988eb136e 0x24ec008800d000e 0x22ec47582a2840b 0x1c1028a531276) (w 0x8163e0800d0022 0x39a214bc74915b9 0xa8e4d283e10ec2 0x342413689b9111d)) (q (w 0x2e4c561882b113e 0x272c35e8cdd11ea 0x26ec4d88eb310fe 0x273c3ae895f1cd2) (w 0xa8c4e983f10e9e 0x1c0088205134a 0x44c49d829d001a 0xfc62038e26840b))) (q (q (w 0x270c33087652089 0xa741038203040a 0x15dc529429d8af2 0x4436f829d0f83) (w 0x293a14ec00d000e 0x257e186888f8d7a 0x1872465c8cb0909 0x30924d8c61f1d4a)) (q (w 0xa8a4dfc8e71566 0x1ea442349d386ba 0x9d23d4c3431082 0x103c86f4a859c32) (w 0x1e1c82a86e89657 0x2e26348863b0d7a 0x294a5ddc20f2005 0x15b45294c258af6)))) (q (q (q (w 0x34163b5910699bb 0x2b5a14ec29d1375 0x18dc4644ad78272 0x11a42b34637846a) (w 0x1f02684c29d08d6 0x3f3c5d68d090ece 0x13143fc81d9039a 0x153c14e84b9097e)) (q (w 0x9f63b7827c9a13 0x12b22cbc5970f41 0x1a5c3ce4e298102 0x13142eb911c9cd3) (w 0x37bc3b3829d097e 0x1d9c14e846b08d2 0x2d8435d86369bdf 0x11a42368b790fea))) (q (q (w 0x10ec42f8ac3053a 0x16dc88e463787fa 0xa7418686371d4b 0x37bc45d87671a12) (w 0x1d9c14e8ea49ea3 0x238433c8e289f2b 0x21fc7ca86370622 0x1d9c6f788bb1ea2)) (q (w 0x342414e846908ce 0x49c2eb4637984a 0x3f3c23584690ace 0x131425f84b90c6e) (w 0xa5c5b048e1853a 0x1dac52988c90c82 0x23862db88e10ece 0x1c6462b8e2106fd)))))) (q (q (q (q (q (w 0xa5c5e18ab911de 0x238414e84690c82 0xa5c3b389f6852f 0x1dbc3b588bb1192) (w 0x12fc25c88e1223a 0x159a14bc29d098a 0xa5c13e8403175a 0x11a426286371f9e)) (q (w 0xa7423584b9097e 0x103c45d427d8a9e 0xa5e2a7812d175a 0x159c3b38fe114a5) (w 0x131425f846b08d2 0xa5e14b829d0972 0x18cc31682eb0db5 0x383402e87e48c6f))) (q (q (w 0x307413a8347068a 0x3f3202ec2111c22 0xa5c46a84b9098a 0x224a14bc29d097e) (w 0x15e446a47e59d3a 0x2f0e32190ea91c3 0x214c62b88b5217d 0x1f9655187e4983b)) (q (w 0x19bc464885d10fd 0x1dfc64f8da71a2e 0x2af446f875d0b3e 0x2acc74e88930f0e) (w 0x1f94487890718ae 0x11ac2348567020e 0x1d9c14b827d1b8e 0x12fc3fc8def1176)))) (q (q (q (w 0xa5e14e84c50972 0x1f9622a8b6708b5 0xa743b38ea5052d 0x12e425f8fe0852f) (w 0xa5c529829d098a 0x21742b58e3290bb 0x131425c84bf0ff2 0x26fc3b94c25853a)) (q (w 0x23243308632937f 0x11b62368235047a 0x3442684cab31bd1 0x2c82688c72b0e46) (w 0x3fc44f4da78392 0x4a444f4def81ee 0x19c44f4e0d823e 0x1dc44f4e2180e6))) (q (q (w 0xb6c7504e2980da 0x1ac05242db8bda 0x19842448e809c67 0x32960ed8ca48913) (w 0x2e4c4768aef0c45 0x2032577c8230fba 0xee41e5859b0b56 0x166e24886288773)) (q (w 0xa5415b82c10b69 0x321611e8c848b57 0x3272750c5cf1f39 0x28fa752c751077e) (w 0x23f41b28f518e32 0x3c5c45688a90fe6 0xa9a7cac7510d22 0x15827e6cd0106aa))))) (q (q (q (q (w 0x3f3e3b5862d0a12 0x141e28385090ac5 0x60a7f0c5ed17fd 0xafc6dd41838b12) (w 0x6e60ef81b8a043 0x3f820fdc02f03f5 0x3de48414fe18422 0x1c543cd4f798516)) (q (w 0x41163ac90c28f37 0x415601780d308d1 0x20da831c1c91ebd 0x42ee49c908f9cc2) (w 0x159a846c6af2119 0x32ac49f50bf8242 0x14aa861c1db03b2 0x121c004511d8a02))) (q (q (w 0x304c06c4e2b9c56 0x1dac829910711be 0x1d7c2f7865b1f12 0x18e45cf90b91a8a) (w 0x14406d911081b3 0x18dc2838fcf0a06 0x1d9c78485ef199e 0x140c24440518916)) (q (w 0x196e7038637096e 0x3db25cfc579127d 0x369406c8a071692 0x109a06cc6390dbe) (w 0x1e7a5a4cb891a76 0x11641d783f31f0a 0x1a445a482f508b6 0x2c625a4c7870e9a)))) (q (q (q (w 0x27fa609cc511da6 0x14cc41f4a97952e 0x34ee07d815a999f 0x327a6a2cf130c61) (w 0x3b4e3c38aa5158a 0x4222784c86920c5 0xc2c6d34f138d86 0x4ac09088dea0a7)) (q (w 0x441e2168cfaa173 0x170c769511193fe 0x44ce1fe86e2a263 0x1d9c89acb4f13a9) (w 0x281459e8b8f0eee 0x338c5048da51dba 0x3d4c5044777967a 0x44dc3bb89f2a26f))) (q (q (w 0x17223bbca091b4a 0x2b0c67189ff171e 0xff421d885f1726 0x281418680d9167a) (w 0x17265048da51dba 0x158c55c848119fd 0x217c2db8b931586 0x330a67fc43b16f2)) (q (w 0x20d473191378f1a 0xaa241ac86f10da 0x17b44fe86a30cda 0x1a3c41a89b10bd6) (w 0x3ea437485150a22 0x21945c98ac311a6 0x2cf450089f510be 0xc3413480d91556))))))) (q (q (q (q (q (q (w 0x28246d28edd140a 0x3e746088e2a8553 0x27f42db866d0ac6 0x1c542f585ed1986) (w 0x28143b38b3d134a 0xe5a436ca091dba 0x187411a84811706 0x42ec89b4b838c3e)) (q (w 0x145428882b5101a 0x2e4c4668fa90dd2 0x28044fa886d1706 0x10041fb83f30ece) (w 0xc3421e80d919fe 0x28246d28edd140a 0x145415a86a290db 0x2e0c7d486e90bda))) (q (q (w 0x242448588b311a6 0x1004154843d10da 0x2e3c67f83f307ee 0x3643b38a0113fe) (w 0x27c409c8a05061a 0x1ddc4c28edd0b92 0x196a154ca091b4a 0x122c58580510e76)) (q (w 0x27c409c82a90cc2 0x3b743b389a50b92 0x1ddc4c28a091b4a 0x36943b38b3d226a) (w 0x16dc29c40519412 0x27fc14b823d1baa 0x275407a80fb07fa 0x49c5e589f119c6)))) (q (q (q (w 0x24fc86d891d169e 0x76486181db12c6 0x2cf402881bf03aa 0x3b7450280d90ece) (w 0x1ddc4c28a091b4a 0x8f46e48d4480a3 0x36631888b918ae 0x1d9c0288e9d13e5)) (q (w 0x39a028ca091b4a 0x354c71386e90472 0x17345c98ac311a6 0x2de442f88650b8e) (w 0xc340e384030876 0x14602889fa852f 0x190c1fe823d0a71 0xad673c885e8553))) (q (q (w 0x300229cc5270185 0x27f22e4cc571166 0x1a44135477784da 0x21b6190823284d7) (w 0x1464187859f1a71 0x1a443a6841b1956 0x25a467149638c92 0x26142e18a9712d3)) (q (w 0x2814324805112c6 0x258e13689fd1d66 0x170c54bc59f1da5 0x49c096898513e2) (w 0x167c777891c967b 0x275431d8f2f03e2 0x2cf44b4896313fe 0x9b44fe874d0d22))))) (q (q (q (q (w 0x258e7598a0500a2 0x258c59ec56b13f1 0x300631d8e0892c7 0x114a345c3490d15) (w 0x167c0284caba252 0x243c2e4890899ff 0x3dd44a245c98f8a 0x1f4c68c4da58eca)) (q (w 0x36c63b48db09b93 0x258e5038963173d 0x26c2704c2952079 0x2e4c5618835906a) (w 0x341c18e83d29ddf 0x258e4b189fa9a0f 0x2572765c5231d95 0x2a8a4aec31d1aee))) (q (q (w 0xd6406f4d639ac6 0x166e3b5859a86b3 0x3b42174c6a705d1 0x170c5af4ed18ede) (w 0x100c57285e896bf 0x49c7ce4ae58b86 0x24fc4c2903d8ece 0x265a85dc1d9039a)) (q (w 0x265e35e8b931586 0x43f25eac51917a9 0x2b745b050c3847a 0x118e33b846295bb) (w 0x365a87ec5cf1309 0x1eda894c7d11aee 0x1cdc89ac7bb0de2 0x44de394873b1e66)))) (q (q (q (w 0x44e62e184030f91 0x44ee2e785d11d31 0x14489ec577140d 0x4c446f513f8f32) (w 0x38ac8498e98a283 0x1f444ae4e99934a 0x450e0938f4c92bb 0x18728a2ce2b0ac5)) (q (w 0x1c6c2b091478902 0xbac319471b8a5a 0x1dac24585ef0cb2 0x12aa36dc6d70db6) (w 0x63457a514980de 0x452e70a84ac831b 0xe82770c0791dc1 0x141c28643a18692))) (q (q (w 0x3ede25b8fb68a0f 0x24e23c809309dd 0x166a89fd13f13f5 0x19c052459b8caa) (w 0x2b5e0f08ad680cf 0x21b6146886d0515 0xe4a79ec4971e79 0x45363b783570266)) (q (w 0x233a8a7c40f1a7d 0x2ce4373507da0fa 0x43ac71286249673 0x4de09b9140a1d7) (w 0xc6c19383d318b9 0xf4e1fe8a6e864f 0x29be4528ab31851 0x30a631d907d0dd1)))))) (q (q (q (q (q (w 0x4ac6ed4c5d8d7a 0x426c6658cfa9bb7 0x7fc245914aa0fb 0x106e093841aa283) (w 0xae61d182b91c6d 0x4322719c5251c65 0x271c7114e3780fa 0x15942b1873f0902)) (q (w 0x123c67949c78272 0xb141b850c98eda 0xd3c2f782290c1a 0x22028a5c6590ec6) (w 0x36c6aa43a38746 0x3563b180d50746 0xea444080cf1aa9 0x1db406a8741074a))) (q (q (w 0x3563b1834f0bde 0x4412c914b054d 0xd3c2e943a381aa 0xdda1d2c76d0746) (w 0x1d8c114860d058a 0xb146a782a6858b 0x3541d1862f074a 0xd3c2f7876d0022)) (q (w 0xe8e2bc8a5881ab 0x11a21d2caa114c9 0x18b4101825d214e 0x3542f7876d0c5e) (w 0xc486484668753 0x17bc11482c50c22 0xb1606a8763069e 0x1db412e8ce11485)))) (q (q (q (w 0x33722e9c34f0bde 0x18dc30586f10756 0x11a425f889f08ce 0x1d8c2f7876d0ba6) (w 0x17bc85383a901aa 0xeac2b689ce8ba7 0x272c4db860d0de2 0xea42e98201053a)) (q (w 0x22521d4c7630bde 0x125c67943ab984a 0x1b3c35c45d38eda 0xddc306800907b2) (w 0x119c0188e1508fa 0x12a2378c7630bde 0x8ac42e88950de6 0x2fc437886110c16))) (q (q (w 0x3a7c12c82c5054e 0xd3c3b686330c5a 0xea42e980d50ec6 0x3561d4848b0bde) (w 0x30aa162c29d1395 0x11f430943a98a6a 0x317a23ec7630456 0x18ce3b1903118c6)) (q (w 0x352378c1291a81 0x2aac4a440d58cb2 0x225655589de90bb 0x26425f8cd611af5) (w 0x2d9a0e4c9270392 0x197c2564c2b86aa 0x317e23484670756 0xe0a66ec5230961))))) (q (q (q (q (w 0x1d1420787731e36 0xdcc1a98c2499e7 0x35061b787630456 0x29ee352866914f5) (w 0xa744e582070402 0x10d4157879e840f 0x31ec21a429d8786 0x30b24e5c3fd078a)) (q (w 0xc9c0634c2d8686 0x35563ac801c864f 0xb126bdc7591cc9 0x1d9c6544e65a1e2) (w 0x38360968e0c9d3f 0x40f278dc20120a9 0x274c1bc503d8b9e 0x274e103905886f3))) (q (q (w 0x3042639c1eb18e5 0x8046584c118ebe 0x22be3a888ae8403 0x2c22658c12d2215) (w 0x1d947034b098272 0x307e3b78c1e9c0f 0x3b2a314c6550c51 0x14dc85f4ecb8cd2)) (q (w 0x388e3b78e22a0ab 0x18ca71bc6751c6d 0x1d3c62a4633882e 0x32e62180ca98ab) (w 0x180a621c7d11b2d 0x1d7c15e46038eb2 0x365e3e89050857b 0x1a8a5f0c20317c1)))) (q (q (q (w 0x1d44105467f8cfe 0x1a8e2488fce8417 0x3b1a3cdc70f0f35 0x1a0424a4ec78252) (w 0x1b861a186e0892b 0x43127e7d0152091 0x3412b5015852a 0x137627284dc84af)) (q (w 0x3f82244c4b70911 0x1f4472b4fe18c7e 0xb4e3e882d29caf 0x430247cc67711f1) (w 0x37846fd41c18382 0x196e3b2865a9bc3 0x2b925c1c76f1705 0x11741614ae5839a))) (q (q (w 0x37ee32290c28587 0xba25cbcdf7172d 0x241d542e988ee 0x2b262d28ac89bef) (w 0x11a42358b911175 0x41263b3904e9723 0x413e3c485830f41 0x13ba7eec2b51fb9)) (q (w 0xe3a04ac0950d5e 0x4ac46e5051a062 0xe6c1bf50598242 0x1964580439b873a) (w 0xdba580c76b0bde 0x24471950bf81fe 0x6c00c8bfe9c67 0x386460382750f52)))))))) (q (q (q (q (q (q (q (w 0x8442f68343047a 0x2b0c67787068033 0x30f442f86390d1e 0x1d143c3843716b6) (w 0x1d160e88f5e8037 0x29723d4c67f0dcd 0x13547344c079556 0x5dc09080de99df)) (q (w 0x39a6715848d08d2 0x2b4c5bb9005054d 0xb625bbc39106aa 0x2bd27afc1d70622) (w 0x34ea802c62f0d76 0x1af406c4d3b80f2 0x430e45a86e0a183 0xe0413a885300c2))) (q (q (w 0x18631f82111c32 0x2da470880eb0dc1 0x214c45a87dd109e 0x33f63218cfc81d7) (w 0x12042f5868f1431 0x43161ab8cb49433 0x29d2878c23d04f5 0x1cac5bb510b8ad6)) (q (w 0x3fc07b889296ef 0x3d563eb8f54a297 0x2f962c885a117c9 0x32d25cac0791729) (w 0xebc5ad51518832 0x45562459000a2a7 0x224a8abc57714e9 0x41fa8acc12b0242)))) (q (q (q (w 0x456e1a780ff01ee 0x2a7237cc6f91e65 0x442c53390490aee 0x2ec0fa515d94ea) (w 0x45862c68180a2bf 0x299a5d7c34f175d 0x2e528b1d10b0502 0x442c53381631be2)) (q (w 0x299a5cad1632296 0x2fae54e910b17d6 0x1af428c8c6717a9 0x39644998d6d12fa) (w 0x79c0f881ed17ca 0x19cc5458a9b17d6 0x45744f78ce304da 0x18e453a8ad1172a))) (q (q (w 0x442c5338a9d1d3e 0x21ec5e84b95a2ae 0x2fae12990b497cb 0xed41fb8e930f15) (w 0x19846c8862e8f17 0x1aec3b98a070eca 0x27fc2fd8ce90bd6 0x20b4474888511a6)) (q (w 0x240447d88fd1712 0x1924620820d0786 0x8363c386910e9a 0x28225c4c1f117ad) (w 0x16544fd4a09a27e 0x3dcc81d84cf101a 0x229455988d31bd2 0x3f4c47388ed1e92))))) (q (q (q (q (w 0x28043c3820d0f16 0x1a443a6864913ea 0x3c32267c30d1412 0x15e44fd45958cc2) (w 0x455459e478b927e 0x1e2c4fd8519123a 0x133c50386610a1e 0x11b413b4b3d93fe)) (q (w 0x27c402c806f00f2 0x122c65881ff095a 0x1e6c237856b13f2 0x27ec2cf8d310f46) (w 0x20b433087650e9a 0x233c55988a511b2 0x1a44324830d0dde 0x281c59e878b1412))) (q (q (w 0x27ea236c9ff099e 0x28246f48a090b3e 0x23ec4748fd2899f 0x11b44f98963099e) (w 0x9ac7e9446d9412 0x9ae2368a0912c6 0x324c7f680530755 0x315440644cf82c2)) (q (w 0x33bc41d44cd899a 0xcdc4bb869909f2 0x33ec5c784271302 0x27d45008787041a) (w 0x185c348874d0dbe 0x10b41868a0908da 0x2824348874d18ba 0x9ac4f9830d08da)))) (q (q (q (w 0xed41a48f5c841b 0x109e6a78f0684d7 0x11b63a785a91395 0x3c6227cc5a918f9) (w 0x1a663318b3f04a6 0x1d6c3bcc7d70ef1 0x1dc44b180510f32 0x1e6e36f86790ece)) (q (w 0x441a4e5c07b1cdd 0x27cc0288a078902 0x1de2504c77112c6 0x2cf63b385670e52) (w 0x2cf42458a0913fd 0x1e643b88963026e 0x444209bc6df00a2 0x258c4f984810916))) (q (q (w 0x1443cd89fd0ee2 0x2cf630b90829413 0x1dc44b187270ef1 0x1de63b380510f32) (w 0xcc59e89ff0cb6 0xc03d8a09095a 0x1e6c36f867906f6 0x14dc35186369413)) (q (w 0x122c3bc8f8904fa 0x1d9c3b8896313e6 0x4f213ec6df0cf2 0x39dc85c80db00e2) (w 0x19e43b385630ac2 0x1442db8a9681b7 0x281c06d477993f6 0x261413e89ff0ef2)))))) (q (q (q (q (q (w 0x1e6c4fe8a09026e 0x1dc44b189f300a2 0x2e7a06dc67906f6 0x3cfa09bc9fb2172) (w 0x304c2bc893f01ea 0x167c09b8f9d0b6e 0x27ec4d28e2b0e9e 0x1dc44b189f300a2)) (q (w 0x9f624688df0ece 0x2e7c3bcc1df1e5d 0x167c2db8fb71826 0x27ec09b85650e9e) (w 0x1dc44b189f300a2 0x123446f85370ece 0x1ca45a7427d84fa 0x1d9c13e81370ace))) (q (q (w 0x2d7c89d8984826f 0x247429a81db0ac2 0x2d9428785292206 0x1dc44b189f31cfe) (w 0x27ec028859f0ece 0x24fc07d8f3e84fb 0x16dc2af8c130af2 0x1d3c3b8896313e6)) (q (w 0x1e6e4fd80510b3e 0xcc5af850f08c5 0xdec0938f79130a 0x122c4fd80510b3e) (w 0x1ec13e879b0aca 0x4dc33c80db140a 0x904313479b8ece 0x27ec3cd8b9e940f)))) (q (q (q (w 0x2488189ca8f37 0x42ec0e690fc9397 0x121c4e585350f36 0x1dc44b189f304fa) (w 0x36c502867913f6 0x27ea06dc13700f6 0x23e43eb413799fe 0x24fc0968f3f005e)) (q (w 0x36c4f88af70af2 0x1443cc877112c6 0x14c41a6427d93f6 0x1a6c3648ce51066) (w 0x37f43ce8e430c4e 0x241c4848ab31166 0x16dc1f987870f8e 0x20742408c8b046a))) (q (q (w 0x32466a8133229a 0x38e44ff88df0bda 0x1c9c394874315fe 0x27c43fb8b4113fa) (w 0x27d4500867901b6 0x1dc44b189f300a2 0x237a064c27d026e 0x24468f8525014a)) (q (w 0x340c25740a59f6e 0x2d7c463850f061a 0x29489d8985039a 0x24fc82a81eb00fe) (w 0x1d3c60987670af2 0x21a41e9891d026e 0x27ec2db8b19121e 0x1dc44b189f300a2))))) (q (q (q (q (w 0x2812052c0c913aa 0x129c33989fd041a 0x27ec2bc893f1962 0x2944f880c913aa) (w 0x6642758194814b 0x34ec46f816f01ea 0x1441d78c5103be 0x36e3b8896313e6)) (q (w 0x188c5518d5f13e1 0x23d45c98ac31b7e 0x18fc24680db17a2 0x3244ea81370bda) (w 0x2942af84810b6e 0x3edc3c580510e9e 0x2b6c34d8ce481b7 0x22cc6fe8e430f3a))) (q (q (w 0x2a8c48389091566 0x44ec2c089850806 0x27fc31f80db1c56 0x27cc4fa89a50916) (w 0x275409b877112c6 0x29424085b70192 0x146028874f0f0e 0x296246807f1d75)) (q (w 0x158a028c0510eed 0x148c73740db814a 0x3b842468e2b11be 0x15942b18f9d0a6e) (w 0xc2c7424137934a 0x14a4245891d13fe 0x1e408384b1095a 0xfec4fd81cd2172)))) (q (q (q (w 0x4b44f88127130a 0x8345028673026e 0x3244ea826d13fa 0x258c4f9876700a2) (w 0x8f4745427d8ee2 0x122c4ff85ed0c7e 0x3a6429a85610902 0x26141fd827d08f2)) (q (w 0x42e409389f100f2 0x19cc09b8107025a 0x9b44fe820d140a 0x1d9c3b8896313e6) (w 0x2e7c02880c913aa 0x2b7c42d405193f6 0x3263a683c30602 0xa2c15b802f0465))) (q (q (w 0x19e465987ef051a 0x14483689f8826f 0x836047832a80a3 0x1464fd80512279) (w 0x3b4213ec72b0f75 0x2ddc584432b9c76 0xd3620c876f0272 0xe0a23ac86b08e9)) (q (w 0x8f43228df91ca2 0x188e4778c5707fa 0x227a3bbc48b1f2d 0x3ba45d6815d01ee) (w 0x29623c5c98f1ba2 0x6843c5479b8aee 0x3dc7b1478b83ce 0x138404d485b86a6))))))) (q (q (q (q (q (w 0xa5418d8d0d018a 0x2fc6dd84aa8137 0x243444e85e90a1e 0x10a45318a5d16c2) (w 0x1340298eb319c6 0x7140b08c4b0252 0x29643c585a1131e 0x227c07e896d0eba)) (q (w 0x3dc71081f101fe 0x143c1f140bf87e6 0x7147698b5f14b6 0x2e244c78c4b00a6) (w 0x2e5452c85a50f16 0x1f4c3e78a1114c6 0x388405f8cbf1ae6 0x3f44b689b703e2))) (q (q (w 0x2fe07b80ff113e 0xc6e1f087cf08a9 0x1f4c22a8d5d08b1 0x25746c98d1c87c7) (w 0x138619783e10ec2 0x1f442bb860314c9 0x15dc532460394b2 0x29643018fb30f17)) (q (w 0x1e6c7598a648c07 0x204c706839490d7 0x3c41e48f8c91bf 0x2476631805091f3) (w 0x313a49fc3e100a1 0x79449244d589aa 0x41c84c8c4b1e5e 0x2d8438c837f14b2)))) (q (q (q (w 0x2194429890b1572 0x421c257496387fa 0x33ec11a8481051a 0x258c45a88d30c3e) (w 0x3644ef80830cf2 0x17b431d86bd07fa 0x1ca43988bec92c7 0x26160ef89928e63)) (q (w 0x29a24d2c56b14b5 0x3cf41d549d58af2 0x27ce6e68cc293e3 0x1a2a4fac12b1e79) (w 0x3acc4cc468b8696 0x27ee6838c4493f3 0xfcc4bc80ef182d 0xbd422d845303da))) (q (q (w 0x8f400c8fdf075e 0x29f44f58a870eaa 0x2c4c57b86390cc2 0x10fa4feceb30f02) (w 0x206c17a82af0d36 0x18fc11e8ec10032 0x1d443c383431fbe 0x10fe2b58a62855f)) (q (w 0x2a1c67187271d0e 0x2fdc4bc81ed055e 0x50c22e82690422 0x1e1c5388343151a) (w 0x28744fe87cf1536 0x1fbc14642af9d66 0x1c9c0b1865b089e 0x19e47598ce3026e))))) (q (q (q (q (w 0x170c2078a56826f 0x79c0f689f912f2 0x27f43e78a9b14e2 0x48c84149ff9d66) (w 0xdac55882091332 0x240447a87f31586 0x28741a183c91382 0x133c73b4a018ea2)) (q (w 0x38450089791926 0x36bc09b8ca31e5e 0x17cc15789eb0cf2 0x2a6c538835d0286) (w 0x28744ff89fd0f9e 0x1bc77342af9d66 0x29f4136843e93fb 0xabe7598a71055e))) (q (q (w 0x27f421fc11d0755 0x298c5648a7093ff 0x281675981211403 0x28141d582811401) (w 0x103c0288ebf1d66 0x28262b58a70940b 0xeac1408a9794c6 0x2b2675f8eb310b6)) (q (w 0xebc1ef8a0512f1 0x1d3c56480511d66 0x28160288eb3143a 0x3a741f087cf1119) (w 0x281650289f8911b 0x2a6c03789fd02c2 0x3acc1578051111a 0x5744ff8a049593)))) (q (q (q (w 0x3afc56483ab01ee 0xabc028888d1536 0x3f1c3d04a059d66 0x1e1c22e809f0796) (w 0x2d7c28b840f0b86 0x243c40a8c570b4a 0x2b2655889071566 0x379c453912f1b7d)) (q (w 0x18c43a685ed0d92 0x9b44f5863914fa 0x45453190491d3e 0x2acc4598ac91a86) (w 0x2d7c48389090a26 0x27e44bc85a51562 0x79c0f68a71125e 0x1e1c50281bf03e2))) (q (q (w 0x338c543888d1536 0x287415780510eba 0xabe7598a8d0286 0x11347b181530729) (w 0x1da4342834f088e 0x104407881c0914f 0x295c546814308ba 0x203c44e85e90a26)) (q (w 0xf244e0890111fe 0x16942e188a700a2 0x29c449789f912f2 0x6fc0f881e703da) (w 0x3acc15789031536 0x11ff 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,287233524986002379870711488553),(13,4888575750733743584399049871556640),(14,139104865665144),(16,66497856775238581711192197),(29,2150187977402460415754767190777865),(30,108202698242201282962071559),(31,436884902009806879),(39,67102504256082619969822873),(40,1474612),(43,609136323133350497794323972231),(46,3434717673673645988339221014867557638708862996),(48,2089338269688743300257584777469974),(51,62870046294220767264604295),(52,6383334645262242160775),(73,8707854109071897763973),(74,72845898136035275568423069),(77,3914977999496187675971710406951044),(79,389300641935232441916208542080267184160785),(81,1860038327311720486),(82,64987105338097116107686033),(86,549707643026093256057979797638),(89,77380587539282836839481501),(90,37782732189509659102978096),(94,52896666541324006669254792),(95,616558824216727207667691561046),(97,72845455265533977341075596),(100,37783433323410446352719904),(101,4612194981814492127285),(102,1121530463137489065),(104,837758051981418645),(106,127008962437301),(108,4058747622507218919465),(109,67103315818233075869073553),(110,1035953269896061033),(115,279807395833728110513388732462),(116,98966516727829),(117,770029838001851637697752670233),(119,93997782959210404992327709),(129,85772108734599),(132,1396149973036507155),(134,14647012062339038109700),(135,886432171444096440866301599782),(137,12886237208),(140,1139536062601142440),(155,42706500256578945725788038847244861537),(160,963870386419851397),(182,19647332235247982129446937),(184,348490686990447881973653780134568473649309),(185,1035920281392980064),(189,75566055071195379099197599),(191,8043649699386536173714),(193,995397782834733202),(198,115463853249954483406299158),(214,519992549275512371202573369491),(219,1724912745834659862),(220,8191345248066774179987),(221,549700692145365843807275499662),(224,386578382959305066761281567924922548912145),(228,711647912404721697),(231,702614322790277145),(247,9445602263833278390417),(251,140754200477925),(252,968361341596410004),(253,761199057473577093),(254,1909588371325042750),(255,127008022667411),(256,9445872497403442348197),(258,10939588632),(259,16980418723),(261,11363757328498919055401),(262,72845455256526777952116878),(265,13134550210374361489413),(268,419247151880939454853230208444748456411142),(278,810742502202318980),(279,1026915284316102788),(280,1026919682362613892),(281,1026919682631049348),(290,262460819745340580137078677510),(291,262474118076930293647676858374),(292,27041058653990799869635227655073473096724599087140),(299,76471679385118692879810695),(301,609139043437913678975786860679),(303,609136625549358428175966994566),(304,1035927981531660455),(305,1035923583082487942),(306,1035927981128999046),(307,1035927981531652230),(309,37781330218942360132517910),(310,16711983319),(312,1035913683047718933),(317,33249260523574189116170278),(318,9335178530961013309619),(320,118208238657671),(321,37783101291044110716018729),(329,307041168638452088749129302044),(331,18777576763041000126266659005983350809),(333,563016481257619518),(334,940931148534693700615275003949),(335,1080966726785761424),(336,257522660409538627833044402184),(337,139101174259764),(338,37782732329121247551463465),(339,102266259734690),(340,4169428083101386858537),(341,96725429056282854917668884),(343,1121502422302400624),(344,307041168638461097597651427356),(345,93091568245876895357747245),(346,1445707161794961430),(348,105016045478050),(350,76473450461726243993059496),(353,6287759921559154501413065342492678),(354,1966243),(355,130302598054029),(360,8412679160296561352741),(361,5132053817308941951305837886832797),(362,1396146124410445839),(364,1441187618577842208),(365,886461786031288140784654999584),(366,1121493075581239449),(367,128452426897000134244352014),(368,9445818463007429484711),(372,1099010815733571789),(380,1157564208629153856),(385,1139543212245418148),(387,11806208974138261053457),(393,277330607695589446404865884176),(397,9335174003719872618656),(399,34156213111183592139259935),(401,108203030288100962167349295),(403,36557989103176568615828316027817656456),(405,999917327528419481),(410,767592948548488515983530975285),(411,943345372953688209717109497897),(412,1720513060794449982),(414,1080969475564830864),(415,14967029918),(422,596756317871695477061476171935),(428,7748474768760792842387),(429,1491011),(431,7220825055145248243908484553678899),(432,1026906483658760213),(433,1387141674136010772),(438,14130714927699797540944),(439,103366241058964),(444,9335174003719268466836),(453,11437445230550093045801),(454,104465886920854),(458,1107989974220185750),(461,1396149423549374486),(464,124826092160020613624684570),(465,14362001433),(466,16644751446),(467,77378373745324965554774164),(468,76473634987712128990503090),(469,131951194325124),(476,309517049787010571166800003101),(486,11363649248705133256724),(487,307041168527758110209454997532),(489,11806353092075787198481),(493,1139514621251829917),(497,75264524470953387964514464),(500,1031424932129906845),(501,1153060604975915181),(504,210014103363639),(508,1000352269719158940293994381341),(511,3568263527607189246879915393821370851401130001),(522,869299742987010207),(525,968380033428299912),(528,1000289707808124493122297569312),(529,105565935550622),(530,1787965339506745350),(531,74357756485899307592335528),(532,105015575683230),(534,13245325257006199382081),(535,51177428023221085793892452638474272774),(537,279805582186631672750512930848),(543,8855153311844110745732),(555,135252212474006),(558,548888),(559,8276134276314787336632057165553712),(560,139104932995303),(561,1085481872560300185),(562,7932955736241568268438),(563,887298196832829572),(564,896305396087570564),(565,950348591616016516),(566,562985691240595485),(570,1787984032748314628),(574,8707894651364148945029),(575,125358017388676),(577,108203030288100962368938063),(578,1468220762757849094),(580,1121523316110786767),(585,999917328669024391),(586,33854018585804027250196524),(588,8560325195776425787526),(590,309519165997544756919495245870),(595,16711983287),(602,15053020595190753755202),(604,923326993851793540),(606,9003074085041039228965),(607,932334193106534532),(609,37783101282017120587538480),(610,986377388634980484),(611,107599010140683813456879657),(612,119860593524899),(614,517249969098023308741178281742587857846316),(615,8855333459677899071624),(618,14020088513050675093573),(619,945894393044345653132953894950),(622,72846340956972236466946222),(624,9335137974922249642146),(625,7564052382712138514580),(628,77380587620358628872519861),(630,130857387729111),(635,70126220757662197494333593),(636,37783211800349227144708125),(637,13577312604388730724423),(642,9076766473644309438614),(643,67103316020917599491768465),(645,3245564391574844022756722897920036),(646,8781650092015765151889),(653,277330608654923736974124138512),(655,981899629007347752),(668,72845344585069535083765900),(669,1720442134777806927),(685,761195758737367136),(686,69521167678161807717236870),(689,122060220711062),(692,3121521),(698,140754200338647),(706,126035018123768025208995866),(714,1121523315238371524),(715,14020088513050675208252),(717,1085494519158989007),(725,9445818460808271995045),(729,16913244316),(730,77380144848956866029813934),(733,1720442134777831503),(734,9335178535360133824573),(736,106389051208812818512216095),(738,262472003526792244406432153644),(740,36876296250373396186456102),(745,8560329705974398378119),(746,1071984270166769830),(748,1031423831812808851),(755,4612122903329062166566),(760,15436906723),(768,881448370989410184922258546724),(769,9335137986467927072854),(775,1062977070777794724),(778,1724914395572043808),(784,7181353014),(785,933473892936810283072366239785),(786,108202919607636518030991401),(788,9076883578784258318534),(792,13208364209366676987945),(793,8449478085502700003490),(794,1040456870329131143),(795,74357793388417197140459718),(803,1080989263015518304),(807,8892375605099149762725),(813,75264487753128169155870918),(830,277331515939669825596911108140),(831,37480722248663321169739820),(833,134705074331846),(834,140754199961781),(835,210014103412795),(836,13577312602189103489072),(837,262463237633895815541051154436),(838,11806425149670295044137),(844,9187586565073077199017),(847,13429734148748914294828),(848,13429788193594314162220),(849,8560329705974398599375),(857,1387144423049437213),(858,1135039063399366828),(859,1080994217999302828),(860,1135039063399170220),(864,1245271),(870,250083535267882063511752671273),(873,9445818460806728515759),(874,9187527987483609169974),(875,131957436235982),(876,131957436235950),(877,1080995317578129614),(878,131407076245678),(880,886454532439467932373360123908),(881,4169428086951623770150),(882,1639378441399312433),(885,15680241429891399680048),(888,1040432131183157383),(892,72846340961487382174638257),(904,1387163114612752404),(909,886439425257561279649062641747),(912,15643388477438490722354),(920,7785390790851347792020),(930,11806208975237504278545),(955,1040449725382598809),(956,761195758737367190),(957,604186074354943536044875022504),(960,17181909224),(961,2271904730338006202848682145497134),(965,136353803935830),(968,11363649242107861958661),(973,14362288214),(977,1711436585126035516),(978,4612235516959112183837),(979,2535581006341135292622127065735221),(980,500916249433740747871159991840370332123180),(982,3800452653286959759407),(985,77380587570808036982833302),(988,1153060608667254972),(990,1387141674538803225),(992,1116972980930379873),(997,309519165813135867924619509791),(1005,11806208975238309740589),(1006,3481897),(1007,212945635140021792123253735428),(1008,1787965337157812228),(1009,1153027620096827559),(1010,9445602263833949544608),(1011,1823994134176776196),(1012,25994783133581884581265412),(1013,636377351706831180215142916232),(1014,126035128903311657187844116),(1015,1121523314164293729),(1016,3514653),(1017,3547445),(1018,1860038327513047078),(1019,136904567087273),(1020,119860593524832),(1021,3252489),(1022,122113314206249757130006560),(1023,11806353092076257017881),(1026,11474018942780788867080),(1027,262470492037476332790507159556),(1028,1153054011261837488),(1029,19275672069133640936976286897315938316),(1030,262470492037476332793191841836),(1031,3547421),(1032,3383583),(1033,1031424932129742981),(1034,3547423),(1035,3318049),(1036,720663361822556307),(1037,549495783079452719),(1038,122060220588179),(1039,472928157324064742079612583956),(1040,3252519),(1043,3449129),(1044,299616552193217522953412321321),(1045,1720443784515035223),(1046,3547433),(1047,1769972931565568044),(1048,127008492937426),(1049,1783483730447679532),(1050,34897343578491753037054479002074088904417111277634),(1051,1819512527466643500),(1052,1842030525603495980),(1053,14942340130748496445506),(1054,886396201694690895436865437737),(1055,15385134060406556999730),(1057,963862685744357416),(1058,1139543210634780829),(1061,115154169283443240294711316),(1062,34155880939180379420876841),(1064,3137847),(1067,37782916805584028181168148),(1068,15938536382617843548210),(1069,1121499673456222355),(1070,139102583455768),(1076,3547457),(1077,132505514025046),(1078,574473094121388434720839237764),(1080,3252569),(1081,3318087),(1082,135802303979684),(1083,77380587606845629356540060),(1084,3318105),(1085,14610384314611744227394),(1086,1616859344019447902),(1087,756685010740740136),(1088,1098981675453816980),(1089,299616552193046381218226233373),(1090,3449189),(1091,3514709),(1093,1029999361982862476944028876841),(1094,1139547611030102197),(1095,4169428084750654242847),(1096,864771401797632064),(1097,1134987379439861884),(1098,139102583586856),(1102,3514721),(1103,963850593599782998),(1106,3416421),(1107,9187347844052901175449),(1108,3481957),(1109,1040432130579177619),(1111,1711436585125765173),(1113,3449191),(1114,3481959),(1117,819735405523927094),(1120,1720443784716410974),(1123,1441205211434975263),(1124,1035908187637710950),(1125,262470492332633250670230126598),(1128,3023157),(1129,3481969),(1130,684627416702812184),(1133,15237560107816880586802),(1134,80273342496864),(1135,74357387370869999881363542),(1136,684627416702812257),(1137,1121499673590669445),(1140,3449209),(1141,118209782243481),(1144,1040435979809554582),(1145,69521167673649411661299865),(1147,63475357754257671850197139),(1148,11363757365882650009629),(1151,1121502420893114480),(1153,139104932602039),(1154,8458398706495535807934369781587988),(1161,702640713217089569),(1162,725163654659670032),(1163,13208413748962578186278),(1164,37783396497502685583171678),(1166,869298643609600052),(1169,107598382910851808959569961),(1174,11806425149670295044141),(1180,1441187618040913952),(1183,139101174472756),(1186,9187550532977523703905),(1187,2109620683221846651329439890481184),(1193,13577312605488242360365),(1198,9335137994714264248482),(1199,4169428084750654185503),(1201,5050849875891662106667039414820919),(1204,136904701567126),(1205,36574286156377731746758687),(1211,1819512527936544812),(1215,1400686561704026167),(1216,4612194981816908365865),(1218,8412440463473493442590),(1222,711649014467035166),(1227,15237519568823499931710),(1231,1121499673456427141),(1233,8117436686676624883865),(1234,125358687682657),(1235,16980582631),(1237,206716307046501),(1239,1134992872366907445),(1240,886463599641382996314285588558),(1241,51177428023221085793878941840464576518),(1242,1139536611954204808),(1244,13208377720165559099433),(1246,968382783818088601),(1247,4612231017761222754396),(1248,1711436584387518493),(1250,4464580473187998277652),(1251,59487942833847847839469779504709042279),(1252,307042076661112988414421516332),(1253,8892375598502147072133),(1254,1135044011805802688),(1256,77380144848951916751347888),(1257,1139536611954204825),(1258,15301640217),(1262,73752887527039391577047177),(1268,13208422760010325221414),(1272,72544072541029182968316036),(1273,115465624150917801633890374),(1274,1040449725516685447),(1275,1117012568181407864),(1276,1121502420691451934),(1277,77380144655263594448150685),(1278,87971601784967),(1279,8855157818742407356548),(1280,4868308180996427056524506612097053),(1281,15237519568823500128294),(1283,108202919603130169624551471),(1284,16107044951),(1286,73752887527039390570430612),(1287,70124449775646732236947588),(1292,586852192503846489082196140073),(1293,8782570580117619737042018246213673),(1297,72845344589573134576918664),(1298,9150409303414520447096),(1304,1080956277666685024),(1309,4612194980714644938793),(1311,14020088513050473963580),(1313,8560329705973257527462),(1315,8560329705973257527465),(1316,3103580092478433690384364242116658),(1317,4612077861834894598166),(1319,495449289687171103),(1321,1116972980930379896),(1323,4612122919272450531357),(1328,9335151512112632447172),(1335,126035128867289459990233148),(1341,1139543212245663908),(1346,2109625644955272838257960854781960),(1351,17614319690372888063741565640026431525),(1353,63473111515173078955473046653166993412),(1355,16107880560),(1359,14362288224),(1360,1753209),(1361,210015110283326),(1362,1720443783440949279),(1363,945888952988765787550468522004),(1364,2353039321721917269672125079879748),(1365,2072663),(1366,8449478080004806123673),(1367,3383607),(1368,1720443783642275871),(1369,3416445),(1370,3121505),(1371,100615582834809),(1372,1720442135448969278),(1373,1589822349669490710),(1374,1396149973036736534),(1375,111225344864159680141066285),(1376,864796143829500051),(1377,3383679),(1378,3137917),(1379,563001634629001245),(1381,309520072064607569498224345126),(1382,2535603292889062664220725840937040),(1383,176478999003198),(1384,134702322122872),(1385,124807321936022),(1386,1157562001754161216),(1387,549710363957796167558068674705),(1388,9076766471447970562198),(1389,13208364209916567396422),(1390,36574286196931572561330238),(1392,869283249036984350),(1393,5645379301272462032926),(1394,4612122918174146961439),(1395,136905574121703),(1396,75262384554053699334561942),(1397,36572293687334791633207316),(1398,111225640025578959729721392),(1399,10957910972519902920742),(1400,7932847631706153353351),(1401,11474397264393022095380),(1402,1720442135247331383),(1403,17181909161),(1404,3416405),(1405,1049422284114919448),(1406,287230501269325153310246961172),(1408,127008962699430),(1409,2629941),(1410,15827743316089871400992),(1411,14130642861308592652320),(1412,968380035039117471),(1413,127008023134358),(1414,140754468937974),(1415,210015110414398),(1416,1040449725516931225),(1417,17181909221),(1418,122060220342407),(1419,1720442134173589559),(1420,1720443783441031223),(1421,702645111263600673),(1422,1035953266741813344),(1423,1855518784765689888),(1424,4612077867332318527519),(1425,4501500985682430394400),(1426,869283249036443676),(1427,4612194981816908087334),(1428,2629943),(1429,34155954856761063452778527),(1430,135802303979668),(1431,869296994543542434),(1432,122060220457095),(1433,105563317608512),(1434,11363739315200122454036),(1435,210014103650355),(1436,13245271212161739063376),(1437,74356059200793093166407842),(1439,136905574121655),(1440,136905573720233),(1441,9445872508951536042172),(1442,93091014645392451370721300),(1443,67797767473017683897890858555283095584),(1444,77378373619193386508279909),(1445,140754200461495),(1446,139100368904339),(1447,136905708437673),(1448,9445818439365111021737),(1449,968383332164452484),(1450,9445872513898734166197),(1451,1720437186572705854),(1452,1121523864993710215),(1453,36574286156377732686512160),(1454,36574286156377732552065055),(1455,37782510945682611237027871),(1456,1720437186975481918),(1457,6198831172421740118044),(1458,127557107761288),(1459,105015844151461),(1460,3416373),(1461,1153060607593439420),(1462,9482513769128321556613),(1463,1108003719927292039),(1464,8855464059666629992472),(1465,98966516703367),(1466,1139511323186667673),(1468,4058707070319363227680),(1469,279804976653788186213557207060),(1470,37783212016545651845988432),(1471,1134990675491397656),(1472,8892375584755768656008),(1473,7261635009754919340917610303512674),(1474,725165861937872960),(1475,824245053740023838),(1476,106113140965521),(1477,1153060607592603709),(1478,16980582641),(1480,64985740238497216365363254),(1481,3383655),(1482,138550613057660),(1483,520010609654045720836650860347833543065631),(1484,116010759012502),(1485,210013029646387),(1486,6198826672128231112744),(1488,131407076188334),(1489,1153060608667254963),(1490,34155954888290109269286934),(1491,8560158544446727987353),(1492,869294244422164616),(1493,968358042658701342),(1494,689133764974657566),(1495,968374537346662550),(1496,1098981675319574661),(1497,1085473624411127944),(1498,9445872482559699689625),(1499,3468280652822214918176),(1500,3121461),(1501,2150190453584401461496005454520357),(1502,11400650854583918886972),(1503,11806353092076122857501),(1504,35061247115800046077214740),(1505,15237519568273140015145),(1506,77682671352606235182931997),(1507,11843332145867213127700),(1508,7895855029177391915049),(1509,720660063086346385),(1510,209465354469438),(1511,1391681012119601212),(1512,1711436585662906428),(1513,4612208487667383910460),(1514,106389641527148872808505361),(1515,87971199107217),(1516,1396151622304153638),(1517,68916889154720540321357977),(1518,2398324456701355622429),(1519,37783211921949166332772384),(1520,9445872482559699771552),(1521,14020088509751603241019),(1522,980563363679093061755217657916),(1523,720662262310830213),(1524,12618253041643951898694),(1525,8560329687830308921480),(1526,74357940782199410422628500),(1527,2398324455052759318560),(1528,1080969473349263401),(1529,92915712581684),(1530,29318849450111459647602717),(1531,37783433305389451108974621),(1532,4612122896731656716317),(1533,711652310518341665),(1534,4501428926438655279142),(1535,257522057164172478927826354196),(1536,107598678099293235598630980),(1537,1139514621721690274),(1538,14130768977492932526140),(1539,139103657705574),(1540,15385147574505182167100),(1541,63145550647122476797166260155119534116),(1542,1121496924677243028),(1543,1139531116677685405),(1544,1139538264443338957),(1546,108210298305266000844955695),(1547,1396149973036736550),(1548,13134550210372281212969),(1549,11806353092076257116189),(1550,11474383777786751598630),(1551,7932955736241568268441),(1552,1112516666678870180),(1553,1139511323186667653),(1554,80273342496881),(1555,1396151622304178214),(1556,287236245327382478658267021360),(1557,860288146155643045),(1558,4501428922590230265887),(1559,4612122897831168360479),(1560,77380144655275139454468253),(1561,7933032305682778628231),(1562,1153058410315260133),(1563,37782326356633689086279712),(1564,1400655222401368112),(1565,287221736446443471758726266900),(1566,309521886338974364513270726688),(1567,37783433354935644281241632),(1569,9335137994714264338594),(1570,9445602257235269116061),(1571,131957435981998),(1572,2150098845719558045365482402496518),(1573,117658348167263),(1574,8892402627796626964589),(1577,1098981675453816996),(1578,208915598770267),(1579,3547447),(1580,11275001896),(1581,869283245211238424),(1583,8523125425466923597956),(1584,33249260523596730044178473),(1585,869298644079460514),(1586,851279847053607069),(1588,89464680070542517336350758),(1589,287233222680611878381157646344),(1590,287228385649131817761157406740),(1591,1098977826827509908),(1592,1387137825643986969),(1593,8117414155484079988869),(1594,9002826355171669549209),(1595,93695551328666361425813529),(1596,11806479192865823260701),(1597,1445724207648047164),(1599,9224241334949502181530),(1600,11437274089914821238809),(1601,819740900598718518),(1602,11437445226701668032534),(1603,115465993126336620609208367),(1604,37783211921961260826419231),(1605,1121531010141839510),(1606,229256563433501),(1607,15790975927630359339028),(1608,4259781443474712086255924619149459),(1609,87971467567237),(1610,84122572750881),(1611,616563055420211393316076634262),(1612,4612122897831369687071),(1613,11437274089915827929119),(1614,287221736446443471758726299680),(1615,14020088513050473963612),(1616,14020088513050473570349),(1617,92919471218836),(1618,11806353092076122742801),(1619,7084252354570109820981),(1620,136905708339381),(1621,633898145016045481903590367394),(1622,1445689568937689110),(1623,19647332212727234408218646),(1624,9187523502031695700121),(1625,1044960471164297352),(1626,9187334333253817720985),(1627,11843278096073809510436),(1628,77380587377132908953485472),(1629,124523971655826516107239465),(1630,113260906135695),(1631,77378373754332164943773841),(1632,1153060608063275196),(1633,1720442135448969310),(1634,3166850113202627131669033295454382120826470417),(1635,34156213156235533949059120),(1636,37783101322570959992520752),(1637,3137895),(1638,105565935476894),(1639,15385134060406556737555),(1640,13171538285660035973180),(1641,1108003719121903763),(1642,118210789040275),(1643,9150553435095270719608),(1644,126035128889807458127323172),(1645,1116968032187777040),(1646,1085495067304034440),(1647,9445602259984048185489),(1648,1107994922022486151),(1649,16712106215),(1650,33551491928950896100589612),(1651,91819959591047),(1653,108312164221061),(1654,4612194981816907989030),(1656,945894395627069972385255710814),(1657,37783396443427599787745302),(1658,9002826357370088792197),(1659,1720443782971187231),(1660,287236245327382478658266857508),(1661,1612350795918647366),(1662,13577312604388663361577),(1664,9076667379610442629270),(1666,1040455773166313638),(1668,1878069771674361948),(1669,3914903716443447002941727011414047),(1670,7047444454062500708488),(1671,210021687746685),(1672,1103482525362364551),(1673,87971199107205),(1674,136905708314793),(1675,16711999717),(1676,140754200436967),(1677,1139510222534189209),(1678,1085473625552068770),(1680,9335137974922383736992),(1681,1040435979809603759),(1682,107601666485341776404848676),(1683,103366240837765),(1684,10920940888539839766533),(1685,9445872513900143747260),(1686,36876296250373398803701807),(1687,9076843046387410083975),(1689,124807187701924),(1690,124806717800596),(1691,37783211899428418946850845),(1692,309520072839564499569741529136),(1693,720662262310944901),(1694,11363487112520941248532),(1695,563016480854884414),(1696,8449455562004655816817),(1698,36876296245868697047457833),(1699,9150242661430939549736),(1700,562997786539450397),(1701,14020088513050674954269),(1702,1031423832416747653),(1704,1107986125795221654),(1705,13208364209916567396390),(1706,139104664338552),(1707,1044962121102721159),(1708,210013029621791),(1709,279805581928377254618262143007),(1712,1080943079768596521),(1713,37782400143611083771740192),(1714,9445602261084432228505),(1715,15053020599040051101762),(1716,1157564208629350464),(1717,8855121781692070961176),(1719,6494006103054195196039),(1720,13134545706772720951337),(1721,1121500773102297223),(1722,15385134060406557040690),(1723,1139516821281816738),(1724,9445872508950931841197),(1725,1139547610426122409),(1726,37782141889192951520952351),(1727,1720443782971269151),(1728,77380587570812985120686244),(1729,125355601207437),(1730,1121499673590669476),(1731,1121500773102297238),(1732,163285597847656),(1733,210013029621815),(1734,115461566177981505834065951),(1735,2150190453584585897409895756611588),(1738,968383331761438748),(1739,76473561187221734990135458),(1740,210013231210558),(1741,123314603042287727034376258),(1742,111225344864159682825822285),(1743,138003139313814),(1744,594282856124500891624589729940),(1745,11806425149670160670752),(1746,1121527164670107745),(1747,4612077867332318519313),(1748,7932901679850289528979),(1749,968373436358566035),(1750,10846928735012546469897),(1752,9187446928742395822239),(1753,968380035039142047),(1754,1117018059497611305),(1755,126034501659974902867107860),(1756,1026918033095172228),(1758,122060220711091),(1759,108202698242201285109932073),(1760,1720435537305067551),(1761,9150589481488032718968),(1762,886440029462144617835840471141),(1763,981897982156210240),(1764,136905372786881),(1765,65893984233300869403254917),(1767,59847953106111429574983815),(1768,815239503753126021),(1769,1396146124611641369),(1770,122060220391559),(1771,240188780772685948737334542358),(1772,107599010140684363347304516),(1773,968361891083747463),(1774,1711506404651393084),(1775,1711436585461653564),(1776,8032775134194596154548934880378912),(1777,968387732626989206),(1778,14020088509750529458235),(1780,1711436585461653596),(1781,74961333834901890245099640),(1782,210014908588079),(1783,7896021699202881994838),(1784,968373436425642131),(1785,10921215642751927107592),(1786,1720545485649223727),(1787,8855419053362740609158),(1789,36574286151890075977703465),(1791,13208337187768711176199),(1792,13208337187768912715823),(1793,3088741),(1794,1139516820879220884),(1795,1121527164602958022),(1796,70126110063690805383864486),(1797,37480832969660160073408558),(1798,824242854582845526),(1799,1720497661390233703),(1800,11363649242107862130708),(1801,1441220604597854240),(1802,108312969494662),(1803,13577312602188096593959),(1804,10957829906074121445417),(1805,279807698323486957053413761044),(1806,89464348029139843910148101),(1807,968378385771700374),(1808,7895895594564756512854),(1809,7932955736241568268447),(1810,118207567093831),(1811,210014103388219),(1812,7895967656007152246870),(1813,981902929958592674),(1814,2271899778577775274351287710793772),(1815,1044931881915957381),(1816,8892375605650314944687),(1817,7563885733583007129735),(1818,257511175503540295367743766536),(1819,9187564009137426866321),(1820,118211594346631),(1821,968389931113570457),(1822,136350716928040),(1823,9335169515514481582200),(1824,9150553435095270621214),(1825,114852565098911131373150253),(1826,11806208975238309601309),(1827,31133566412661804285370376),(1828,7932856640555278843944),(1829,13208332683068297371689),(1830,1085494518219407496),(1831,968361891083747475),(1833,1117025213370474616),(1834,1400688210098970655),(1835,5132046386948180423032405717491874),(1836,1134993975838253151),(1837,8744625990132632494240),(1838,122060220211335),(1839,2941239),(1840,14942340134597927993410),(1841,14610298741271156064322),(1842,106114214813849),(1843,8228216242957416915008),(1844,35727262197876067590810383330254684292),(1845,1135007168165814326),(1846,11474338740137988890665),(1848,127557107327109),(1849,127008492937366),(1850,1108003719927685279),(1851,1044960471164190852),(1852,1860038327513047062),(1853,999917328065093785),(1854,1085495066833854599),(1855,127557309087877),(1856,1044960471835836614),(1857,8412652158497523376263),(1858,255035295425001063863829135382),(1859,9187519004480523124904),(1860,11363716799951167463444),(1862,869283249036984348),(1863,122060220588167),(1864,8523395679379461947524),(1866,1031424932129833108),(1867,66498484090639526938181777),(1869,8449478080004202184840),(1870,139104933036225),(1871,136904768676021),(1872,1108005919286091926),(1873,11437274089915827871769),(1874,37781330218939061262123040),(1875,11437445232199360462895),(1876,3456759802610970293228846808983953707041439748),(1877,13208337187768711651407),(1878,1139547611097530583),(1879,14020088513050138124341),(1880,981886983952621719),(1881,16712081601),(1882,106389051217826614702506001),(1883,136905574113449),(1884,309520072839564499570479824976),(1886,1720443784716410942),(1887,99516540985477),(1888,3984960646211910934569),(1889,9445872513900143747292),(1890,134702926586022),(1891,968374535937269895),(1892,968374535937269908),(1893,1153054011127603376),(1894,14056855885013754445856),(1895,9076622340863711936647),(1896,999917328870596761),(1898,11274616857),(1899,15938495843074304385055),(1900,9039940542241757790361),(1901,139104933036273),(1902,139104932995287),(1903,111225344855152483302383633),(1904,950348592085876873),(1905,16712122597),(1906,9076847541189870796937),(1908,87421443252359),(1909,14093821435703349223455),(1910,968361891083722887),(1911,4605257709405457077895853225329640073136275522),(1912,87971199090823),(1913,1121530463203934262),(1914,73752887527039391577047172),(1915,14905446628856040898589),(1916,6198813158030546354216),(1917,131956831281231),(1918,9187302805307445731481),(1919,15975335260535250034708),(1920,5903665252851260727429),(1921,1157563659411333312),(1922,824242854381551737),(1924,15975173135895862960145),(1925,140754200355045),(1927,36876406948852789460844624),(1928,69520245214845237038596230),(1929,2535581008456939921856172757729324),(1930,1031423832416821381),(1931,107598678099293235598630948),(1933,896314743211597958),(1934,1396151622304153622),(1935,4612194980714980483113),(1936,4612208471721982025757),(1937,37782510779022485043200017),(1938,9002898420463094104198),(1939,9150292209824074612856),(1940,122610379243678),(1941,11806353092075787296797),(1942,4612208471722451795997),(1943,92919471218838),(1944,1108018014988288207),(1945,1071984270166999255),(1946,136904768790711),(1947,11363716799950764785693),(1948,869282149525799060),(1949,869281050014171284),(1950,1040449725516660871),(1951,92919001432212),(1952,111225344864161882050388047),(1953,999917328669073543),(1954,1071984270166909094),(1955,1396146124611772457),(1957,1108003719927685270),(1958,716156463458975889),(1959,302092432050332777926875299860),(1960,14020088508101865996339),(1961,139104932782273),(1962,9298280543613355876544),(1963,756683909819277361),(1964,2352999694038547368199193708699668),(1965,1945623766286172220),(1966,19647332235249081641074710),(1967,11806425149669824995345),(1968,1121523315238346888),(1969,1121499673456427156),(1970,1121528813736091831),(1971,1108007568553951367),(1972,36574286156376082949226518),(1973,11806353092075787255839),(1974,136905574121687),(1975,232751467765222564116929134614),(1976,139104933036264),(1978,136905708339427),(1979,9335137996365948010660),(1980,4990047236197707014387438311473288),(1981,16711999669),(1982,1616828004045307942),(1983,11363757332347545362452),(1984,8560081976655523029127),(1985,93091568047714663261249556),(1986,1715940185089040446),(1987,111225344864161882049978405),(1989,15385134050509878386741),(1991,76473450484245892672528553),(1992,226507516444776),(1993,968373436022988947),(1994,37783101291044111051563044),(1996,936857587298803845),(1997,1396151622304178198),(1998,1108007568822427798),(1999,140754200477877),(2000,1135039063399170237),(2001,170982179242088),(2002,11474370266987869544486),(2003,136905372475561),(2004,111225344864159681416273961),(2005,11400556268545175502886),(2006,139104932782249),(2007,1396198901773951026),(2008,725165861937610782),(2009,139104932995241),(2010,100616052613255),(2011,14966956190),(2012,131957436039345),(2013,1387144422915194909),(2014,1040435979809603750),(2015,139104932995255),(2016,89464975227449398050234376),(2017,1085473624411127961),(2018,711647912471830561),(2020,140754200223925),(2021,9335137998564367016093),(2022,74356059173766546995822742),(2023,9076897063191639670932),(2024,1000352269977598010409483690016),(2026,14020088513049064284205),(2027,131957302001805),(2028,9445872506202622533789),(2029,2941237),(2030,28412155107919584207036438),(2031,3800484172986658979881),(2032,31133566403653505653219348),(2033,1139546507558756505),(2034,1697908740726382630),(2035,135802303979653),(2036,9076766458802244731033),(2037,1441187618107940889),(2038,87971199082632),(2039,981897982156128310),(2040,107598678058756990325727277),(2041,7932820615056929751176),(2042,111225344837137533896237097),(2043,968378385771577497),(2044,999917327058518166),(2045,15089914069593136472110),(2046,76473450290564167573430425),(2047,13208620918393929523301),(2048,1044949476048052369),(2049,2150190453584401461496005454520324),(2050,7748489605220487460358429744832567),(2051,1035945575865442471),(2052,279808000370424893023302664236),(2053,7121168376110975983637),(2054,981897982156013608),(2055,107598678076772488547999780),(2056,14905446628856040955950),(2057,98966247833621),(2058,70126110077203803356389545),(2059,725163659088871452),(2060,725166961448943632),(2061,132502493905041),(2062,107599010140684363212816420),(2063,707149264137011296),(2064,108312969576589),(2065,7084256873568604831808),(2066,1031427681043259561),(2067,860288145685758111),(2068,720662262310944915),(2069,6678405983748827086872),(2070,62267206873555965695885448),(2071,11363649248705133297709),(2072,869299743725289634),(2073,17614238560735380225211535125561524228),(2074,824246153117728864),(2075,1720442135448633391),(2076,14094753691269427855407),(2078,1121516718168203417),(2079,7748135512656108407471392260833324),(2080,14094280846850437333102),(2081,9150409306713055330424),(2082,139104663568484),(2083,131957435982015),(2084,136903627546793),(2085,1824030971037630470),(2086,15200572009439448866836),(2087,14020088509750731038780),(2088,74356059173768746019111074),(2089,4612077867331848757265),(2090,1108003719121936531),(2091,1085463728806461576),(2092,968358042658701408),(2093,16643981399),(2094,2031703),(2095,132506520756388),(2096,1715940183813660727),(2097,11806208975237504294929),(2098,6678505071188846551193),(2099,1044960471768170628),(2100,3023169),(2101,819747495520755752),(2103,74962182511230070920511590),(2104,132506654990502),(2105,122610379227292),(2106,85770296361053),(2107,1112516666678608005),(2108,135805055344773),(2109,1044960467875856455),(2110,34155954888307702462160927),(2111,74356280534697629862477956),(2112,1035927981732978822),(2113,70126183859670450447646854),(2114,2251602508857063349096448023543861),(2116,309517049787010571166598676524),(2117,77682671492276655691669654),(2118,9445818460806594298029),(2119,262472608284849956900372332588),(2120,140754200338601),(2121,1085495067438268552),(2122,111225344864159682556985361),(2123,124523528879920603478753297),(2124,11806425167262682431505),(2125,14093821435703147896863),(2126,633898146602645627224366383278),(2127,65894242622850078675615876),(2128,1139547605392211996),(2129,1121524412534521910),(2130,5192905994554511962466671706652840),(2131,1044961022799421573),(2132,9445872510600199495868),(2133,1387190602873348132),(2134,2292187139941215097370564656316460),(2135,1116976830026424440),(2136,1040435979809603719),(2137,1026913082138239072),(2139,8560158547195238596744),(2142,3387442211508004882837244383600681),(2143,846776246755074181),(2144,4169428086949476229161),(2145,1052338497703708889209842769924),(2146,9187334333252542603411),(2147,42540427911505465924779328036943560866),(2148,1044962122311065735),(2149,31435871794157193626296361),(2150,3800484178484351377449),(2151,76473745681695617137934504),(2152,9335151509363181977757),(2153,1044962120431427623),(2154,3800484172986658922516),(2155,9335137974922786513058),(2156,69519986856834417552441446),(2157,824246703410585736),(2158,2150098845719558045365482201071620),(2159,34155954856764911877791785),(2160,1139536613564719249),(2161,57728606233573243255816212),(2162,73753035317191153525366917),(2163,227055459876915),(2164,945879281582208854023859511316),(2165,68628656917393945017079493202494808105),(2166,35061247115800046077345812),(2167,11806208965891655467037),(2168,33249260523575288963399721),(2169,1720435537103675423),(2170,6235508460303348850740),(2171,8194885795656482901271741005561885),(2172,8215138491070938470153360337158150),(2173,8855473066865884733464),(2175,11363865441278456381481),(2176,1720437186975522910),(2177,132505782591621),(2178,250093206785087918140614320157),(2180,309521886338974364513270669344),(2181,16912449623),(2182,626455997522892336470261244054),(2183,77380144848943670346965168),(2185,1139530566855147724),(2186,626467786025548770678129852580),(2187,287233222680611878381962993672),(2188,7932987261437885997188),(2189,76473708756679522944286908),(2190,1080986520142839952),(2191,139102583701558),(2192,436884901539864605),(2193,4612194980714175078429),(2194,75264524470949538398707865),(2195,563003284097769503),(2196,9335137994714264223906),(2197,11806208974137992618001),(2198,127558852304982),(2200,37783101282034714921066527),(2201,34155954888307702126534694),(2202,76473782561672966346342588),(2203,626470506219363903182596628668),(2204,1720435537305149471),(2208,70126220901775185808523398),(2209,968361341327933585),(2210,8191336271656999207062),(2211,13208765033582005379170),(2212,936857587298803847),(2214,118209782268051),(2215,4612231011163213062175),(2216,9187347844052699832473),(2217,57126209611331801958563872),(2218,8560329699926614417553),(2220,9298127371192272715900),(2221,74356280534699279129976981),(2223,7711603811256632590492),(2224,1004404982089482395)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2652806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2413189691401 0x25e44fc83f3082e 0x3d48a883910726 0x3cbc68983ab06ae) (w 0x29f43a6876902ba 0x3acc4818a9b094e 0x27e615788ff1f6a 0x3acc4fc812d152d)) (q (w 0x3dc1d549f9855e 0xd3c75f8b411dea 0x3ed44fc80510eba 0x3acc15784a711fe) (w 0x23fe2bc8a70855f 0x299a4fcc57912a9 0x138422d4a01a216 0x23fc4aa43e187c2))) (q (q (w 0x23fe1578eb309c3 0x5c2030c23d00c1 0x1e720b8c72b0e4a 0x3ac1c547259096) (w 0x1b044a440eb8686 0x82c5dc8fd4940b 0x2a5e2b78a588417 0x374a54dc2e704cd)) (q (w 0xd0c0304ac99caa 0x19847ba8e8680c3 0xf244e24adf8ece 0x2bfe6678ea8938b) (w 0x1b241208c1505bd 0x2a9216ac40d05aa 0x2a6216fcdd310a2 0xeaa59ec8ff0aee)))) (q (q (q (w 0x2dde0ff848b2292 0x34ec0ad806f0755 0xf242d48bbc971f 0xeaa47cc74b11f2) (w 0x2e7e75f8df10502 0x2e7a5decef10755 0x2cf45384c1383ce 0x3dc0908f3e967b)) (q (w 0x313e0418e9a9883 0xd5c0ff853711e5 0xa047978d130756 0x1242554c51825a) (w 0x4cc1d54c5d80aa 0x32ac8524c678276 0x197c2458e7e98fb 0x110e2218f109957))) (q (q (w 0x333e02480470719 0x4cc88c84690951 0x197c8964ce98276 0x3474357909c99df) (w 0x12dc2099031082e 0x340e5ca895899ff 0x42fa683c1ff04c5 0x19dc5d34d1f844e)) (q (w 0x341e6838b90974f 0x3edc28e847f18b9 0x341c2468e8f15b2 0x18cc6318d1f174e) (w 0x387c5d78d511f9a 0x15b452c876f1b66 0x2a7a5d3c9bb06f6 0x252a54fcba7025a))))) (q (q (q (q (w 0x15dc54f8ba78af6 0x33fa54fc051167a 0x3176291908d0cbe 0x175c4e8c51d13a1) (w 0x20245d084aa98c7 0xcc88180090e12 0x64c1648231004a 0x1ed43c988771a42)) (q (w 0x347462e84172252 0x40c435687b90826 0x2c4447941938fa2 0x15dc5558a59174e) (w 0xd740c987290e56 0x7ca0c9cb3d153e 0x20c2518a431fb2 0x16d42948beb04a6))) (q (q (w 0x64c33b8cb91cae 0x1f448188d1d0d5a 0x105c20c8413167a 0x23ac2be893a8327) (w 0x8c64dd8aab136e 0x105c1188d770325 0x2534108900e8327 0x15dc5d342c9927a)) (q (w 0x15f65558a588827 0x5fc005811f0885 0x1cb463f8d970b12 0x114c63e8d1d0e46) (w 0x64c5a884131a42 0x23c20bfcb3d0fa2 0x1f442298329156e 0x330437a862c8887)))) (q (q (q (w 0x4fc0c7848b0f72 0x35c85881ab03e6 0x3474478835518fe 0x348422983330652) (w 0x110c3b6865f0fa2 0x1e5468e845281af 0x1f440c9817f01ae 0x14a405540d7967a)) (q (w 0x1c2c1cb81af009a 0x964404873d05e6 0x197c3b68e310da2 0xb2470189aa809b) (w 0x252a09fc94d129e 0xc74229417f8aee 0x2cf43e8819301ae 0x3743a5813e81af))) (q (q (w 0x1f440268d20827f 0xb44807404d863a 0x22942b889df14b6 0x301c2be877311ce) (w 0x29220c7c0dd0e96 0xd5c71584c500f2 0x1eac3d887410682 0x17c41d7874b0d56)) (q (w 0x1dbc096856701ba 0xe442c38ba28357 0x95c0d581af98c6 0x1dbc1958e3b025a) (w 0x4fc6b28d21031e 0x35dc026831d0fa2 0xcac09681ae827f 0x1dbc18e87d11aca)))))) (q (q (q (q (q (w 0x1fcc0788362831f 0x24d410889ab11de 0x37606e893d129a 0x1a3c06e818f1541) (w 0x64c2bd804d027e 0x35c6bb83e7075e 0x109a026ca9f167a 0x1dec382872f0e7a)) (q (w 0x19a43af86a5057a 0x1f4454f835d009a 0x35dc18e83e50326 0x444a026cb3d01ae) (w 0x7cc1a6812f098a 0x406c71780711d96 0x42dc36990151f86 0x19dc65c910d0496))) (q (q (w 0x35dc1ea831d009a 0x2a7c1ae80d707ce 0x1361188b3d0fa2 0x30fa06bc5791281) (w 0x411c31740dd8f0e 0x3343938ec5148e 0x33612986630eca 0x2844351848b0c6d)) (q (w 0x37a447a8ac31056 0x284c4a2859f0d76 0x3bcc51087270e52 0x198c3b286171af6) (w 0x33450e8d17142a 0x3343eb8af6819b 0x4fe2b58a10819b 0x3340c7c7591d6d)))) (q (q (q (w 0x1e1c4258c9e819b 0x6ae65480508327 0x28420d7c56b1425 0x7ce06681af15be) (w 0x142118cf7b00a1 0x4b44b44257992e 0xaf6555896c84b3 0x27c2164c4171a45)) (q (w 0x32c44fc431d98ce 0x7cc53886610916 0x24f2199ca0914c6 0xec13c434d8af2) (w 0x20946d1843b18d2 0xc34324821110c2 0x1984245865a8077 0xf566718727072f))) (q (q (w 0xc74612825d1731 0xc7668b83d484bb 0xd141d883f70d99 0x58c039892087ab) (w 0x1b9a213c1bf0396 0x251435d87c30bc2 0x23ec44285fb0bd6 0x33646f488cf120e)) (q (w 0x280434887870b3e 0x8443248661134e 0xccc18e89a50eaa 0x311c32d44439a2e) (w 0x15ac4ef45718cc2 0xc7406684430bc3 0x2acc60544438462 0x17ae348874d114a))))) (q (q (q (q (w 0x407c612811f1e75 0x1ab64b78e8d1926 0x17ac645888917d1 0x1ab456383c907e6) (w 0x12044c8852f0b96 0xe5c32d915114b2 0x338c393872b2192 0x28a410886490cc2)) (q (w 0x3dec02889e11e3e 0x151480e45eb94d2 0x1924108884b1bd2 0x3c4a356ca690d22) (w 0xe3c1f987c5206e 0x31c402e8341046a 0x37a435688ad0fe6 0x28ec45783c70f0e))) (q (q (w 0x36dc4258825120e 0x1a442f5894b2026 0x19245368a3d0eca 0x29a47bd80510422) (w 0x269c53a405d93c2 0xccc0f9805d0bd7 0x17606684431a2e 0x39f42948e7f11b9)) (q (w 0x2da4430912b124e 0x29d466a83bf06c6 0x19740768edd0916 0x9644a540cd8422) (w 0x29a4509805d019a 0x2c0c1b140cd9a2e 0x966076912b03e7 0x25bc64580f121c5)))) (q (q (q (w 0x414c4c88b87024a 0xefc12c894b0616 0x338c199caab2216 0x2c82221c529124e) (w 0x4940b18991037e 0x2642356cceb0062 0x3fb40df81e51afa 0x1fc4dd86ad18be)) (q (w 0x1fc0f290da8d5b 0x3140f5896e8da7 0x1b4c4c880b11a92 0x1fc25886ad05ea) (w 0xccc8648e31124e 0x252c67184890e4e 0x29a410884430cba 0x442c1df8a131a2e))) (q (q (w 0x33452c8aab00ba 0x2c60668a590ade 0x1740588dc91451 0x338c3938d048163) (w 0x1bdc23140cd84a6 0x22ac57b8e150d32 0x1d9431a86c109ee 0x33452c835d0cba)) (q (w 0x26ec509805d1a2e 0x1d940d580b113c2 0x3fba058c05d0cba 0x2b92066c51d0a46) (w 0x173c74089870a1e 0xcce2cf848b0976 0x110e02381311175 0x1cec29b8d2f1175))))))) (q (q (q (q (q (q (w 0x12242eb84430ace 0xccc0668e4d1956 0x2c432e8d170eca 0x122c36f88ff1416) (w 0x1dfa066c05d1422 0x122c06683338d06 0x17432e87651422 0x2882066c0b10ad6)) (q (w 0x33602e80cd08c2 0x1752221cd1900b9 0x1652230c6cf0922 0x371c37b889108f2) (w 0x14d44a285d31e62 0x2c432e87650e76 0x335402e84430fa6 0x3692244c0cd0916))) (q (q (w 0x38e44488e7f0dee 0x19742458cd50912 0x110c3e980cd0162 0x15ac513448980ba) (w 0x1f4c05884890923 0x2532244c05d0886 0x197457344f78af2 0x6b4862459580ba)) (q (w 0x227c4c78e0d02ba 0x33a458541ad9292 0x38416883628ba7 0x252444f81ad1156) (w 0x23d43f98ac31056 0xefc2cf87a11202 0x122468b8787224e 0x14486487430e56)))) (q (q (q (w 0x44c2e986bb0eba 0x1c9c4a286f70fa6 0x165439484430162 0x280402e865d019a) (w 0x1ca43e680cd0ba6 0x165439389450dee 0x1f4c089865d0162 0x263a0d6c05d0886)) (q (w 0x15ac1c98949024a 0x39fc50087ef224e 0x3343b281ad1956 0x14439584890f9a) (w 0x1c9c4a286f70eba 0x17432e80b10b2a 0x17605885790886 0x3ada058c4cf1965))) (q (q (w 0x2db402840cd8eba 0x9ae1fa826a835b 0x40121fac43f02b9 0x2b2c47a82351586) (w 0x14221fc78717a2 0x20c09b4443819a 0x12262b58948826f 0x3343c08d17026d)) (q (w 0x215a09bc4890cc6 0x1fcc46d836b0bea 0xf243d0890111ea 0x16563a785a901e2) (w 0x16544b78e8d099d 0x1c9c028865b0686 0x1a446718083019a 0x1e1c02e852f14d2))))) (q (q (q (q (w 0x198c4a588ff0dbe 0x29646bd8a011a2e 0x1d946544137826e 0x31b42ad8990899f) (w 0x10fc2d4854712de 0x198c3b28eb70e4e 0xefc02e83430e9e 0x252c52c8a290886)) (q (w 0x63c53a4443826e 0xefc21f418f8886 0x1c9c3318765144e 0x33402883430e86) (w 0x1d64500859f00ba 0x63c09b856b1d6e 0x3c45e28f58826f 0x104161418f8eae))) (q (q (w 0x3e6c61383690587 0xd0c1fe8c570fe6 0x21447cd443f8eae 0x159c2db81070f92) (w 0x3e6a221c3fd0ac2 0x2f444808c570586 0x1d5c1fe85e7007e 0xb0c1be455b877e)) (q (w 0x3122161c34306fe 0x3e6c1b28369022a 0xd6c62b87f3087e 0xd963ab834306f6) (w 0x311c7dc862b1c11 0x1aec24584428ba7 0x309c2a38af28bab 0x29d411a83bf1596)))) (q (q (q (w 0x1d642ea89450c5e 0x1d9475b87270e52 0x1443ab83430cc6 0x33609b805d019a) (w 0x3344a18dc90639 0x1bdc3bb431d826e 0x4dc18e8da50f02 0x174c31b431d8cc6)) (q (w 0x3a7c3b28da5063a 0x1c9c39486a31a2e 0xc7609b86631d6e 0x33618e80cd1451) (w 0x1c9c0668dc9072d 0x33609b8eb71a2e 0x2b7a09bc12b0755 0x33402e831d86f6))) (q (q (w 0x3cec08e8990872f 0x324c80f8cf711ba 0x123c746896f1586 0x196c1a185951976) (w 0x338c654872700a2 0x27843b287870cc2 0x2964297805d019a 0x37245388691072e)) (q (w 0x14be4a58d1714d2 0x1d942978e9d14e9 0xdfc34583828a5f 0x289a2cac37b06b6) (w 0xff451445d39556 0x1422eac52f00ba 0x1d941df85f59f3e 0x14bc36f87d71452)))))) (q (q (q (q (q (w 0x3c2c534462b8f32 0xc343eb862b0986 0x17406689e10dbe 0x130e2978a290f32) (w 0x1a7a315c3431435 0x230c14882f70d9a 0x136c27e883b0f06 0xa4658c87c50b06)) (q (w 0x24044878bd10f3e 0x1441a187510c56 0xd6c3b286171952 0x278453685d506f6) (w 0x28a43c3805d019a 0x130c538865d0a5e 0x160c1df81aa8b07 0x1d942618a710cba))) (q (q (w 0x142261c52f1452 0x130c2f5452f9762 0x37741488eae8987 0x18ac480890f17a2) (w 0xd0c1bd835b0f0e 0x185c148c751077e 0x175677683aa8b07 0x30e22f5c1371d21)) (q (w 0x3584693837f075e 0x33d46e881630682 0x47409183ab01fe 0x22a45cb462f820e) (w 0x17ac0908e908cb7 0x198e2b584c28bd7 0x33418e84910985 0x2c94228431d80ba)))) (q (q (q (w 0x114651d83af0792 0x2ef2345c1271bc5 0x3f41ef8df11a4e 0x280234cc1ed1752) (w 0xc741cb87651d3a 0x296c89884508d3f 0xbbc2cf856b13be 0x1c9c028857105ca)) (q (w 0x19846718ca91b4a 0x33402e876511fe 0x345c6e483970986 0x2812172c31d0d3e) (w 0x19a172c2e5072e 0xff4148406783ca 0xc766978d568523 0x133a228cf6300a1))) (q (q (w 0x130e3318a5b0cae 0xb943cc842b1ea9 0x133e3318a5b0eb6 0x17430b86df0521) (w 0x130c02884cf0f32 0xb94066866313be 0x277c3cc85828523 0xb9402e86df019a)) (q (w 0xb941fe805c8987 0x133c26181aa899f 0x8c2261c7650cba 0x277c2618a631e3e) (w 0x198c14882e5019a 0x14545474291872e 0x1c3c38a86ef0bf6 0x366458b8d8b01ce))))) (q (q (q (q (w 0x1b0c56188a511a6 0x218443286810d8a 0xd6c21d8b7910be 0xb961fe830d06f6) (w 0x3341bd8adf1401 0x3364d3829100ba 0x34bc25642918af2 0x2484f4397891e)) (q (w 0x289c1e2896c891f 0x133e0078df68987 0x133a2b8c82d1c39 0x22a439044cf8026) (w 0xee46f445838bf2 0x39821dcc787147e 0x3c24746578d2e 0x16b42d784ce891f))) (q (q (w 0x198e1d88c3a8cbb 0x334340c291152d 0x381c37b8e808d3f 0x122c34046a38cc2) (w 0xc23f83968d03 0x1e04351852a872f 0x381c74085030102 0xdec68b839704be)) (q (w 0x97e330876500ba 0x2c2c2b085cf0279 0x39dc00280090d3e 0x381c740850304be) (w 0x3340a1805d06f6 0x345c67183970e52 0x33434087650cc2 0x173c16f8990827b)))) (q (q (q (w 0x33402e8a750ff2 0x15e42db89a70462 0x122c2b08e810a02 0x198406687650d3e) (w 0x4f609e873b1a2e 0x1ec2eb81310971 0x122c7b086830406 0x1ca434f8d051616)) (q (w 0xd7475b86350e4e 0x12ec25b8d170462 0x25fc7cd413d827a 0x2b7c54b42038f0e) (w 0x4f4066805d06f6 0x1a443d2405d8522 0x78c3e989fa819b 0x7be19681ee827b))) (q (q (w 0x30f4752868f0979 0x3dfa118c3bf0ea2 0x97e3a8879f1772 0x1d441e382b30f3d) (w 0x120c69683b88523 0xace3c386bd0c76 0x133216fc3c91a95 0x3c3c60088af09f6)) (q (w 0xd6c3488cfb1a5a 0x22cc45286bd06f6 0x1d4448588d31212 0x241c55987871942) (w 0xee631d83979182 0x29bc1b3854b0f45 0x120e3a88b691566 0x422480484fb15b5)))))))) (q (q (q (q (q (q (q (w 0x1e8c5f18c550b4e 0x1e9a25dc63b0d22 0x120a25ec5ed0c76 0x120e3488ab31ea2) (w 0x14ae29b81310ac9 0x17a22d3cd0b15c1 0xcb428789250396 0x24347c084af113a)) (q (w 0x312c5588ce700a6 0x3fb44ff8bad0756 0x2bdc3e986791e5e 0x14645af46358106) (w 0x18d40f6896c8cc3 0x82416e46819292 0x18d4340844f17ee 0xd0c2bc856b1292))) (q (q (w 0x3b8c83c909104da 0x1fdc09f859f0f0e 0x292c4c8413f84da 0x169c79789ff020e) (w 0x284c52c83430d82 0x1f3c83c8a01027e 0x3acc848826d1dc6 0x451209fc0510fee)) (q (w 0x9b451346359cce 0x18d2340ca290ad6 0x4fc3404635935a 0x3acc2488a28827f) (w 0x11dc30687af1f42 0x3b8c61088750e5e 0x4fc57b90490446 0x124209fc6790eb6)))) (q (q (q (w 0x14547774681a092 0x18ec64f8acd11ea 0x1e1c2f686bd0d22 0x159409389888d3f) (w 0x8ca351c5b70b86 0x6c486290830c9e 0x159431a8f2f1122 0x49c73a8b6f1396)) (q (w 0x1ca4041805d207a 0x18d633c87670efe 0xbc287847f08c5 0x167c505908316be) (w 0x408c4b346ad8106 0x1ab464583f314ae 0x2d6479f8f2f037e 0x1dfc39486a300ba))) (q (q (w 0x420a351c7670cf2 0x4b473b84ad0066 0x3edc351812b0abe 0x20c028867900ba) (w 0x1a0424886351312 0x143c5af46a39452 0x38540178463084e 0x48450590831122)) (q (w 0x1a8c2b28f671da2 0x1f5c39486351312 0x250c57b877f0106 0x1a0424887670af2) (w 0x19e402e8a370b3e 0x174a213c13f1452 0x19e421387591eda 0x16dc3b38332884f))))) (q (q (q (q (w 0x2b542b7839714b2 0x33ec240857914da 0x23fc31d8af70cf2 0x150c6004333884e) (w 0x1e1c3488de91f16 0x2acc45285ed0ea6 0xe5c2bc8a74872f 0x1f3c47f83331162)) (q (w 0x29aa199c42715ee 0xcce02e83330af2 0xab455990891bd1 0x33ec6768b271162) (w 0x1a0c7628481046a 0x17341f984110812 0xe5e4608ebd0b6e 0x1b9c27d8e010999))) (q (q (w 0x32844578cfb0dd2 0x2acc45988d31802 0x241c484890b114a 0x29646d88991072e) (w 0x1e1c348872b0ade 0x2b5459f86bd0c76 0x284c5358a3d14da 0x19e402e83330af2)) (q (w 0x1d4c2138af711fe 0x29ac87a8a588667 0xccc02890490af2 0xcce21388ff00ba) (w 0x168c2ee8b391069 0x17b446085bb0d3e 0xe5e34887870c76 0xcce09f833313a9)))) (q (q (q (w 0x25c40f680b11945 0x23044838ab31382 0x106c02889930b86 0x20c2b58a5b2092) (w 0x1744a68a8114ee 0x2bdc3e78eb30cf2 0x3144096908a8163 0x26548988a1688c7)) (q (w 0x118c7bc82091e2e 0x3acc02e80830836 0x1a443ce88fb110a 0x1dfc394878715ee) (w 0xe5a248c6790ece 0x253c4a883978d7a 0xe5c52e44cd88ba 0x174266849114be))) (q (q (w 0x1e7447a8ac308ba 0x15ac3c388ff0d22 0x7ea248c7530b3e 0x8d4436828d089e) (w 0x28847bc840f0dc6 0x1ca42318e59133a 0x1d9c041877f0836 0x2a2c50089591a06)) (q (w 0x19e402e80b10922 0x1f3c75988ff027e 0x2c6199842715ee 0xa2c17a823519d9) (w 0x113e041867905ba 0xbd45c98fff0519 0x82478b8cf91146 0x1d3c3488083089e)))))) (q (q (q (q (q (w 0x29a44a586bd0c76 0x19e402e8a6b15aa 0x23fc57b83330162 0x33e2058c13f084e) (w 0x4fe1848695042a 0xcce5ab8d9d1069 0x211c5c98ac311a6 0x18ec2f686bd1082)) (q (w 0x113e7d28c26884f 0x20cc62b890f07e1 0x141a231c4250586 0x43e2248ce2b0ba2) (w 0x258c42e80ed0212 0xd6c1a1844f0486 0xff4555863b0d7a 0x113e3ac8b41223e))) (q (q (w 0xa346599067200d 0xebc0408b2d1fce 0x3d7c21b82f5124a 0x13361fe81d90ffe) (w 0x88483390071ced 0x19e402e82dd051a 0x39840fe42dd8106 0x33e467d8693116a)) (q (w 0x21d465982090902 0xbd421c83af1ec6 0x3f8c15e81d505ba 0x1ccc266885d0106) (w 0x17422780510efe 0x1af41ad85f30cf2 0xff45558a5f0ea6 0x21a43ac8b41223e)))) (q (q (q (w 0x3ba462541fd98ae 0x37bc15b833b2266 0x3d8c43a82cb0482 0x75421c83af1dee) (w 0x3f8c16e82bd05ea 0x1dfc39984cd10ba 0x17cc215867900ba 0x447c1fe8a5f0dbe)) (q (w 0x217215bc7591682 0x1443fe896303b2 0x447c43481fd056e 0x2aac52f87591682) (w 0x2364487833283fb 0xff421381fd1172 0x2aac7d6911f14be 0x1f5c3ac8b4106b6))) (q (q (w 0x2c421586df15ee 0x7f631d85ed0d7a 0x1441a080ff1ec5 0x10dc7cd837f075e) (w 0x734487886918ae 0x41ac4c1887f1b82 0x4b4093812113ae 0x278435e8ed5127a)) (q (w 0x1f3c3e689d913d6 0x41c02e89e513de 0x15dc4f042b780a6 0x14d42e7817a857b) (w 0xcce1ef805082f7 0x1cbc3bd85ab0c19 0x1743ad8c350cce 0xf7e62b8c168677))))) (q (q (q (q (w 0x37a2227c63b1bb1 0xe5e3a68397158a 0x276c2a784cd8b3e 0x1744f289e113ce) (w 0x13ee75989eb13c6 0x3c3c48385e51a11 0x210c35e87871056 0x18ec34884fb13be)) (q (w 0x278402e89e513c6 0x178227dceb313d6 0x13ee27d89e104da 0x85e239821717fd) (w 0x225427d8f5313dd 0x3ce227dc4fb13de 0x15b44ef4507824e 0x174e15e89ec8a87))) (q (q (w 0x1a2a31ac40f1579 0x197c7a24681890e 0x116486b84548d3f 0x1ab62438c328d47) (w 0x1b3e34a8f870bf5 0x63237ac6bb1899 0x23bc4728c571586 0xa0443f418d87fa)) (q (w 0x19c77c8bca8def 0x258448d85270122 0x27640df81d503b6 0x1dfa385c12709f6) (w 0x41ac65a872b0ce6 0x24f43858bdf07e6 0x1d444c1859f0af2 0x13ec4ec9127077e)))) (q (q (q (w 0x3a7a385c9ef0ece 0x1c2e38580510ce6 0x3fe42b180550ab9 0x278a2aec12d1da2) (w 0x279c4ed826d072e 0x27ac2a7805d13ca 0x1c2e38589ef0b3e 0x142390c7510fd9)) (q (w 0x1c2c2f040fd81fa 0x40f4340900c8e17 0x3e7c27d8f028e83 0x1423b2c7671952) (w 0x1d94028476d9b0e 0x1d063a0834c8ecb 0x13ec4ec91270ec9 0x27bc38587411306))) (q (q (w 0xd4e1a980508e17 0x1422f0c70b0bc1 0x1f446bc470b91c6 0x2eac23485628e83) (w 0x1d9600780090026 0x142113c22700a1 0xdc4028421b8436 0xdd61ba805086e3)) (q (w 0x1421cac39500a1 0xf44028437386e6 0xf761ee805087a3 0x1421bbc37700a1) (w 0x404028436f86de 0x4161ae81048203 0x14207cc0f900a1 0x3fc02840f781ee))))))) (q (q (q (q (q (q (w 0x1d763ae805081ff 0x1423b0c76100a1 0x88402847638ec6 0xd3e1a780508443) (w 0x1421a8c35100a1 0xf6402843d787ae 0x88e111805087b3 0x142114c22900a1)) (q (w 0xd74116422b8456 0x8ce1ae8232845b 0x1421f6c3ed00a1 0x2ea4028477795a2) (w 0x1e7e62980508ef7 0x1423d1cd8500a1 0x308c02847a58fd6 0x1eae63280508f4f))) (q (q (w 0x1423d8cc0d00a1 0xfac02847b59a4e 0x1f0e637805087d7 0x1423f5cc0300a1) (w 0x354402847ed97da 0x1fde67a80508fdf 0x1423fecd4d00a1 0x34cc0284809997e)) (q (w 0x20b669a80509057 0x14241acdab00a1 0x277402844e989d2 0x212e70f80509087) (w 0x142428ce0500a1 0x337c02848579102 0x21b66b9805090bb 0x14243bcebf00a1)))) (q (q (q (w 0x267c02843e987d2 0x221679280509103 0x1421d3c3a700a1 0x3e4c028488996aa) (w 0x230e78a80509157 0x1421bcc37900a1 0x283402848e39f92 0x23c64d1805091d7)) (q (w 0x142479ce9500a1 0x37c402845d98bb2 0x24ee6e8805091f7 0x1424a2c35d16e5) (w 0x204c028487590ea 0x258e5ba80509027 0x1424b4cbdb00a1 0x13c028497f9f9e))) (q (q (w 0x267e59d8050809f 0x1424d1caad00a1 0xd7407449a59d36 0x269e815805081d3) (w 0x1424d6d02500a1 0x274c02849cb965a 0x2756832805093a7 0x1424eecd1b00a1)) (q (w 0x46402849ef969a 0x27c61ae90ce8233 0x1424fdd0a700a1 0x80402849b5936a) (w 0x1a1634280508403 0x142500ce9f00a1 0x11f402846338c66 0x2816824805088fb))))) (q (q (q (q (w 0x142504cd4100a1 0x2ebc02840d581aa 0x286e5ca8050941b 0x14251fd0bf00a1) (w 0x237c0284a43a2b6 0x291e5cf805091bf 0x142453c8a700a1 0xf840284a499a06)) (q (w 0x292e609805087c3 0x1421f1c3e300a1 0x37bc02846038c06 0x2fe05f805094df) (w 0x142547cc7500a1 0xc6c02847318e62 0x2a7e68f80508637 0x14242dc85b00a1))) (q (q (w 0x313c0284aad9882 0x22364468050956f 0x142317c62f00a1 0xb7402846998d32) (w 0xb761ae833a80a3 0x29ba19dc3431e6d 0xd760ae816100de 0x58407a806f113d)) (q (w 0x26c2562cc9302ba 0x20da566c5ed0d7a 0x200408d84050816 0x1ae2000c0010fce) (w 0x18342728fa11cb6 0x296a08dc72f1842 0xfc484744059626 0x2fba205c6bd1182)))) (q (q (q (w 0x98a400c24105fe 0x5841c98ce704fe 0x220e3a5888284ff 0x9da568cec11281) (w 0x96469e83671776 0x2da4413864300c6 0x290453c8a771252 0x368c78f886110c6)) (q (w 0x12ea031c0ed077e 0x85438c83671772 0x120c46788b11f2a 0xf225dc3bf0c76) (w 0x37fc41081511b5a 0x1fcc3de89b31066 0x12ec12f8eaf1202 0x3b4348843d05fe))) (q (q (w 0x21847ca82150bda 0x18ec24188b11006 0xf5c1bb403d877e 0x16240c0415186a2) (w 0x12ee3a78d4a87af 0x12ea3dec74f0f41 0x2dda25dcab30f0e 0x3e52401c48b1f32)) (q (w 0x27024d9c3c7042a 0x30da520c5a51d9a 0x43bc4bb4a79847a 0x30f42fb8ea492ef) (w 0x1e1c3a683fd0686 0x1c844734adf877e 0x12146df47218ee6 0x2b9e59e8a3295cb)))))) (q (q (q (q (q (w 0x2e4c1be871d1b7d 0x23bc4728c5715e7 0xb1c23e80989633 0x20b40f681f107ba) (w 0x1e423d836f006a 0x442a163c22b10ee 0x15ec51a447d9556 0x1a0c6de83749557)) (q (w 0x1c8c39983749643 0xb7e3a782de964b 0x2cb62e1840f0dc5 0x388258cc23d1631) (w 0x2ce60ae816101ea 0x2a7259dc96912f5 0x68c60b4b418fa2 0x182a0d1c3430702))) (q (q (w 0xe0623b86a70cd2 0x1a9e07d80f50971 0xf3a351c7d10d45 0x315c21b8f9b0736) (w 0x298a1cdc3fd10d2 0xff48604b4d8f9a 0x2db62bc894896ab 0x21a465286d31249)) (q (w 0x167c4a487a11202 0x1e1c1df87510af2 0xa945089127131e 0x1743c54b7393be) (w 0x12c23c5cb7314ba 0x25b25b9c6692206 0x3e147574b75877a 0xe4c1c6834f07e6)))) (q (q (q (w 0x1e1c2168d53046a 0x298a216c6910d7a 0x3df44f44b779d66 0xff42e48b958e32) (w 0x27a645a89e8973f 0x1af45d1c8530b92 0x17225d4c3fd184e 0x1e922e4c23d07fa)) (q (w 0x24922ecc5d91c52 0x8c411a81db1c6e 0xff452c83430bce 0x29943ad86750f0e) (w 0x17663cc8a650bb2 0x1d6c2ec872f0efd 0xd9a2ecca650cea 0xd0c1df855b179e))) (q (q (w 0x50c0d5855b8b3e 0x1d34532867514b2 0x10e663d84388bcf 0x249454781db0986) (w 0x289c17a83310632 0x1d342f3872300a2 0x1e643eb85d914b6 0x29645328a2707fa)) (q (w 0x1d342ad8a590b3e 0x50c3eb85d914b6 0x2bdc3cc8a2714b2 0x3ecc532405194ca) (w 0x7f44e98a5a8bb3 0x299452c805d14ba 0x1de22f3c5d914c6 0xcd23bcc98f175a))))) (q (q (q (q (w 0x293c48782f518ae 0x25b483c87791b82 0x1af40fe818f14b6 0x2d3c57b808307fa) (w 0x299402e8a5d0cf2 0x35542f3834314b2 0x299c51385d914c6 0x137423f405180a2)) (q (w 0x2ba46758325031f 0x449c4c781251dfa 0x167c23784bd14c6 0x35546888a670932) (w 0x20c52d81ab0e56 0x26dc2538679169e 0x289c52c805d14ba 0x29940288a110ed2))) (q (q (w 0x28e452f84cc80a3 0x298c52c805d14ba 0x2bdc53280510fa6 0x7f65328d1514b6) (w 0x7f419ace9d14cd 0x2bda0fec05114ca 0x12f653280510f9e 0x13765328fa700a1)) (q (w 0x1445a4909114b5 0x137453184bd14ce 0x1376532805d14ba 0x48c71481fb2105) (w 0x684797811d175a 0x13743ba876900ba 0x344a0fdc1fd14ca 0x295c4b641418282)))) (q (q (q (w 0x1b47148a6f01ea 0x3c8a2ecc16102ba 0xcb41d6892502ca 0xa3485b84450896) (w 0x20c7f6889f19ce 0x103c0a085d9020e 0x1dd40fd898f1896 0x296425e8a6709ba)) (q (w 0x2844399872d00a2 0x7ee53281fd0ed2 0x2d7c435851914c5 0x12f453343ad8b4a) (w 0x25b4492898f075a 0x6fc0f681f103ce 0x7f43b48a1103f6 0x14652c8a6500a2))) (q (q (w 0x3bc52d86a505b9 0x17452e86030716 0x29943e7805113be 0x14641878cc681df) (w 0x25b20fdc6430d7a 0x217a077c1ed01de 0x3bc51383d30146 0x8f452c81fb14c6)) (q (w 0x17452e805113be 0x2e3453140a394ca 0x24940f88a270552 0x17452e840f0146) (w 0x170c02889df14ca 0x3efc50840ef94b2 0x289a0feca6501de 0x1444ef85c3063e))))))))) (q (q (q (q (q (q (q (q (w 0x299402e8a5d0d7a 0x298c48182dd94b2 0x29940778a1103fa 0x2dda077ca67037e) (w 0x25b44928a410a32 0x1e2c51381ed03e2 0x3bc0df805114ca 0x7f652c81a11896)) (q (w 0x360c6b180c11791 0x1c2c3d8809d075e 0x38340a981550352 0x1bfc3808257020e) (w 0x20542fa81ab0cce 0x289c2018aa3121e 0x6fc02889df114e 0x3bc52c81a11896))) (q (q (w 0x276532876903fa 0xb7452d863311bd 0x1da404e8a631302 0x6fc02889df136e) (w 0x29640d08c4b01de 0x7f4532805d14ba 0x16945ea8b76813b 0x7b40f8896d124a)) (q (w 0x22740d08c4b14ca 0x2745088ab1121a 0x130a0aaca5901de 0xf4c5db892503d6) (w 0x243c4348155144e 0x274508823d1562 0x29740d080ef1896 0x277c52c8a6500ba)))) (q (q (q (w 0x10e204ec1bf00a2 0x1e2c1ca83f30e9e 0x794492830b037e 0x289c261805113be) (w 0x77c4b685a503ce 0x494532876914b2 0x2972077c09d131e 0x130c0df805d14f2)) (q (w 0x3bc5088a650b4a 0x1444ef81df12da 0x2744c781e7144e 0x8f45ee40ef94b2) (w 0x42f20aac05d14ba 0x18e452d85190d7a 0x2cfc2538a630726 0x1da47df8125069e))) (q (q (w 0x289c02889df14b2 0x263c0f2892503ce 0x3bc5338d55013a 0x7f6532805d14ba) (w 0x18e43218b4d0f01 0x277c532805d14ba 0xc7e0778a6700a2 0x1c741a587e91b7d)) (q (w 0x38d45ec805b00be 0x16fc5578b93063e 0xff41e980a310be 0x28e40fe8a11047a) (w 0x6fc52c805d14ba 0x277c0f289250616 0x263c0f38a2700a2 0x29940778a67013a))))) (q (q (q (q (w 0x18e428c8ff48147 0x3efc59f88d314c6 0x55421e8a1110ca 0x299c6aa80a3077a) (w 0x25b4492830b01de 0x79c0ef81e5144e 0x29740df809d131e 0x277c52c8a6500ba)) (q (w 0x2dd4285409d80a2 0xb744c78125158a 0x129c76d82d114c6 0x144215809d13be) (w 0x298a051ca650ed2 0x277c051830d1db6 0x28e532876900a2 0x24944c781251671))) (q (q (w 0x7540ed81cd12da 0x28e04e8a590146 0x38446b8801f0dc1 0x27c43bf401f8686) (w 0x22d400f8a5b0cce 0x298c5b488a50fba 0x309c5d4884f10a6 0x29740518a11047a)) (q (w 0x1444ef8a6500ba 0x1e2c53340a39aaa 0x14452c80a301df 0x1dfc4f880ee8147) (w 0x18fc5318a5b0eb6 0x297405186390c86 0x277c52c8a6500ba 0x2e3453340a380a2)))) (q (q (q (w 0x2962077ca6514c6 0x8f40db41558b3e 0x2eb450884031562 0xd7443b81071c1a) (w 0x296402e8a5d01de 0x28c04e805113be 0x73465740ef94ca 0x25b20dbc107175a)) (q (w 0x16407e8e3503aa 0x28c04e816102ba 0x3bc1868a590c86 0x17452e89df047a) (w 0x6da0fec05114ca 0x2740fe862f0282 0x296436f80a30eba 0x277c11e80ef061a))) (q (q (w 0x2844532805d14ba 0x3be50883fd00a2 0x29943ae809d0fed 0x50605180ef069e) (w 0x1fb41c98ce714dd 0x1da41a781411c1a 0x1d74215809d01de 0xa9a051ca650146)) (q (w 0x116c1f582e3053e 0xc6c301893f017e 0x1444db83790f9e 0x29940518a27013a) (w 0x2d9c43a85f481df 0x115405f8051053e 0x289c04e8a6508b6 0x289c5328eb30146)))))) (q (q (q (q (q (w 0x27f462541418146 0x190c18785191992 0x5043e98a630d7a 0x297453780bf124a) (w 0x1444ef8a5900ba 0x29940518a27013a 0x282205fc0ef14ce 0x297c2668a5b1de2)) (q (w 0x296402e8a5d1472 0x1f4c53180bf013a 0x299c0518a2714ca 0xdbc1a887e501de) (w 0x289c04e80bf08a2 0x2ac205fca650146 0x263c5088787180a 0x299c4db8415082e))) (q (q (w 0x19b44214141875e 0x1ccc3c0875d02c6 0x15a437641b78bea 0x14643c386bd0f42) (w 0x298c17a89250c86 0x5041f184591012 0x296402e8a5d0e9e 0x299404e805113be)) (q (w 0xebc0778a6702aa 0x2fc1ee89b7123a 0x102a0a0c0a3144e 0x3ae43748515060a) (w 0x13c50883f1093a 0x16ec2db8c4b0b72 0x23f456188d31182 0x28e452f87a111ea)))) (q (q (q (w 0x5540518a2714b2 0x1af40778a670f0e 0x297402889df0c86 0x298c3a78a6500ba) (w 0x247416581410fa6 0x3bc53380bf075e 0x28c5138a65136e 0x2fe4f48852809f)) (q (w 0x3be11e8ba30715 0x46c533820917f1 0x2c4c3368ee30f9e 0x29640518a27013a) (w 0x296c3ad83430dbe 0x277c02780f121aa 0x299402e8a5d00a2 0xd9c5e28b128237))) (q (q (w 0xfcc1c5884f16d2 0xd0c86a8a5b0236 0x277c02780f10eae 0x299402e8a5d00a2) (w 0x28c4818a268237 0x129c52d414194ca 0x5045338155899a 0x17452e8a3914be)) (q (w 0x299452c811b1422 0x29940518a2716ee 0x28c5bb8a268237 0x32644c7414194ca) (w 0x26dc5da8c4514ce 0x25b40518a2714b2 0x29744ef823d0236 0x7f60288a6500ba))))) (q (q (q (q (w 0x29744ef8fdf0809 0xbd40288a6500ba 0x324c5d641fd83fa 0x326408d896d1672) (w 0x277c52c809d047a 0x17452e87cf14ce 0x289c53281fd00a2 0x195c69c409d8146)) (q (w 0x249418785191992 0x167c1058837013a 0x1d44077881b080e 0x1f3c53386bd0f0e) (w 0x28e452f834303fa 0x190c0518a2714b2 0x297402889df0282 0x552028ca6500ba))) (q (q (w 0x17452e8a3914be 0xcd452c814114ca 0x29940518a270ed2 0x2844028804e813b) (w 0x1463cd804f813a 0x58a04ec35306e5 0x1bc0af40a381fa 0x5065a88c7c8237)) (q (w 0x41ba0aac4df0d71 0x1bba0fec235047a 0x319c425429f9392 0xb762e18d5885a3) (w 0x426a171c74b1f05 0x100c30a431b960e 0x1da40d5431f9afe 0x27b42f089e0866b)))) (q (q (q (w 0x1c545c98b8286bb 0x260c09c83f31986 0x1af43e4906b2136 0x114122437993be) (w 0xeb613689ec848b 0x39ea161c0ed0585 0x13f434343e38902 0x271a1f5ce2d0cfa)) (q (w 0x21bc4d844058ede 0x389c3e2882f0e2a 0x159415b85608817 0xaf41d642b78ece) (w 0x12842778e2a857b 0xd7415e8542875b 0x11f215ec2bd112a 0xef45e0435d9a92))) (q (q (w 0x10455e443981e2 0xa0477c4041982e 0x1c5c707871a888b 0x13ec71e444b8d7a) (w 0x118c1b3449d93b2 0xd0c5d484270486 0x2d2c16589d720d6 0xebc3d783db007e)) (q (w 0x50c4ed89a113ce 0x4fc31d85e10eb2 0x276402e89e50d7a 0xaf44f1875309f6) (w 0x118c222819e88c7 0x27ac2a782bd1fae 0x27842e985e11dba 0x159c2218e48888b))))))) (q (q (q (q (q (q (w 0x24244598cfb0902 0x1e1415b85b71986 0x278c3dd87b90e6e 0x13ec4ec8767057a) (w 0x279435e87590f32 0x415437b444380ba 0x2e4c84b44638ece 0x29467d891b1eae)) (q (w 0x18ec4f089a10902 0x118c35e82bd13c6 0xfc4c181271a76 0x27942228443075e) (w 0x27ac27d89d900ba 0x27842e985e11dba 0x174c2f08edd148e 0x3d5c447444393c2))) (q (q (w 0x17844f28edd13d6 0x2d8c4ec8e3d00ba 0x110c222c1ed03d6 0x1782221c9e1030a) (w 0x15dc4f684639dba 0x27840c28444897b 0x372c741887e888b 0x223c17a8f570a3e)) (q (w 0x16b42d7848720aa 0x17843b389e50cba 0x110c4f082bd00ba 0x278471e89eb088a) (w 0x19742f08e3c888b 0x278422289830d02 0x12f44f0849d0886 0x2032221c34d13c2)))) (q (q (q (w 0x16e42df8d9d0d9e 0xde446982db0d0e 0x226c4348b931586 0x276c4f388a1112e) (w 0x278c31d85ed0ea6 0x27821bcc6bd057a 0x22941bc44438886 0x31644ef43799132)) (q (w 0x1fcc19d44438886 0x121443990f6888b 0x243c022851110d2 0x41f459685e905fe) (w 0x7542e1888f1dd6 0x3d5c0f28b9c808b 0x1af476a8b79127a 0x276c83584270d66))) (q (q (w 0x7541bc80451306 0x27644f085a113ae 0x316402e89e509f6 0xaf44f1844312c2) (w 0xd344f0449d93ce 0x11ac07f88ea897b 0x49c15b873f0a6e 0x16dc6ea84bd11c6)) (q (w 0x1acc0228983093a 0x275c8358379084e 0x278c4ed89a113ce 0x27ac02e89e5057a) (w 0x7542d08c5913be 0x110c4b084fb13b2 0x27842f087590f32 0x16dc5ea891a808b))))) (q (q (q (q (w 0xde42d0855d0da6 0x110c4b081d513be 0x1744f284fb13b2 0x27844f5834d18b2) (w 0x448412b42b7808a 0x260c2bc893d025a 0xaf44f08045056e 0x31644ef844312c2)) (q (w 0xb7a022c4fb13b2 0x1c7c38b8fbb1772 0x95e64788870a9a 0x277c022846313c1) (w 0x1164f08e3d18b2 0xdba055c0ab05e5 0x21f467d42b78442 0xbce093801c857b))) (q (q (w 0xd3687d80d516e1 0x1af45c98ac309ad 0x109e481895686f3 0x1b8a221c57712ad) (w 0x5fc2134463846a 0x255c1368488884f 0x327a235c94b0aee 0x110a244c787179a)) (q (w 0x170c2cf848911fe 0x2564235894d1296 0xfcc20c8937084e 0x109e4d680448833) (w 0x4252235c7890b2d 0x12264aa89111ad6 0x12762cf85a112f9 0x2db225ec3791045)))) (q (q (q (w 0x130e52c8771009e 0x130625b84c10b61 0x95a26bc4850579 0x2840d3425781e2) (w 0x16dc8a741a78b9a 0x171c3c144dda166 0x13ee348869b0b9a 0x453c3b9829b1632)) (q (w 0x2c84240840f137e 0x117402290b309ba 0x1d4c53680ff0286 0xb2c50d803314d2) (w 0x29c226ec8e314e6 0x93c5358b2720ae 0x16a426e8285046a 0x24fc48e84491436))) (q (q (w 0xcc0d6836f075e 0x3a342838991000e 0x57c0968a1302c6 0x201a224ca6901fe) (w 0x59c0b585cd0486 0x29ac0c48aa5122e 0x122c4078b931586 0x12043d0890111ea)) (q (w 0x132c7db8a731642 0x26447185a90f0e 0xf7422680851436 0xdbc01a83af127e) (w 0x29b400b814308ba 0x6fc3bd85071322 0x1d4c0b18e8d03e2 0x3fc0af812d1426)))))) (q (q (q (q (q (w 0x8f411b84fa806b 0x33cc4df914f0536 0x103c5348a6d2166 0x1af45384085808a) (w 0x238c53587d31a8a 0x1e1c0428a7300ba 0x1d4c0a1845d0b52 0x216022840f14d2)) (q (w 0x29cc1a090b31ed1 0x1d8449f8f5306e6 0xd411080851436 0x3a342838991081e) (w 0x4b4509810702c6 0x29a43a980ff02be 0xa3c02240358892 0x3fc1638034810b))) (q (q (w 0xdca01ac05100f2 0x237204cc761127e 0x8de028803511f6 0x22c04483a11019) (w 0x205440781a70312 0x103c3d0890111ea 0x212c2c08a130f0e 0x247422081810596)) (q (w 0x29b44dd83af07a2 0x14120c0c1bf02ca 0x16a40c089cb0a6e 0x2b8474681f1124e) (w 0x8dc2158b8503ce 0x22ac04c8a1b0e92 0xd4c0a1845d20b2 0x14401a88dd01ee)))) (q (q (q (w 0x216c22688fa8303 0x23740c08a7311c6 0x29a201ac051006a 0x2acc6f4818184da) (w 0x284c2078ebd120e 0x16a41408ae1114e 0x1f4c538869912de 0x3d4c4718a7514d6)) (q (w 0x16dc48c418980ba 0x4ac320848d0ac6 0x69e0c48a730e92 0x96c20786391a7d) (w 0x9742db873b1426 0x1dac7488f3d092e 0x2c36f81a714d6 0x29cc0958003001a))) (q (q (w 0x3cc20d3cae10312 0x125c11bcad90e76 0x11fa147c76b1e7a 0xe8635684af0cd2) (w 0xc56c850100de 0x4ac2b18fb714e2 0x12bc302847e8893 0x158c00185010d5a)) (q (w 0x453a26ec06f0256 0x19dc73b44fb82e6 0x284c03784fb134a 0x158c2db84490ede) (w 0xa3c5708003001a 0x29cc0f381a714e2 0x69e246812b0312 0x367c7db90731111))))) (q (q (q (q (w 0x11fc356428f8ac6 0x1dac2768ad90893 0x2d843e48a6b0d76 0x158c7db85b70006) (w 0x40b227dc12b091a 0xc4da847f0d5a 0x1dca282c06f091a 0x242447485051462)) (q (w 0x212c509840f09f6 0x3edc3e8844714e2 0x286c2468563051e 0x29cc3a4812b034e) (w 0x79c2158b850312 0x12aa0c4c1f115c2 0xd20d3c4e509be 0x15a0c4c0510312))) (q (q (w 0x88c02244df8e76 0x1440c482808447 0x1cfc1b94035806a 0x8144e141898e52) (w 0x3f4199836e89cb 0x3dc1a983748a17 0x150e1ee8a9e8a3f 0x15a662f8cef0755)) (q (w 0xa3a2cbc1e71fe5 0x290c096884b088e 0xa8c3b0893f10ae 0x15dc01a428f8ede) (w 0x1736818884a8b63 0x2621f0c7d107c1 0x28fa2e9c0f706a6 0x18cc42545d98456)))) (q (q (q (w 0xa8c1f08a468bc3 0x8845a98e768547 0x19dc7328b81134a 0x23c21f0caad0106) (w 0x3f419981ed074e 0x179e2c887d5093a 0x4de15b81371e7d 0x2d4c2828fb70ac5)) (q (w 0x7c407f81530756 0xa8c041841b026e 0x4de2e9893f058a 0x170c6f48ab517a9) (w 0x286c2f3897b1262 0x1a640f8899b14fe 0x106c4d2813715ce 0x10ac5028a470106))) (q (q (w 0x14401a85b1058a 0x36fa09bc05107c2 0x14161c283e19cbe 0x291c2f3c9cf1885) (w 0x17bc32c825a8c07 0x7ec5a98a890ed6 0x24c450f840f162a 0x180c0f681f1051e)) (q (w 0x294c4e7899b0b86 0x179c54c85d90ba6 0x96c525805084b7 0x4dc02280350bce) (w 0x96e2d8805114fe 0x116c22a835116cd 0xa3e0f6850b1346 0x24c222ac12d0bc1)))))))) (q (q (q (q (q (q (w 0x79c0f8899b0cc2 0x287c54c8a47037e 0x286c2cf89cf08aa 0xa0447d8a528a17) (w 0x27607b809c8ba7 0x12ba2f0c5d90ba5 0x2d7c287866916a6 0x6fc0f381571336)) (q (w 0x167c4e78455143e 0x1d8c04e85d90bc2 0x274529812b0236 0x176412d8a1b0a16) (w 0x29fc3b1803500a2 0x2acc3de411b8b62 0x79c4cd8ab1120e 0x25ec2d285d30f0e))) (q (q (w 0xebc49f8a1b0666 0x55e4e78455143e 0x46c0ab80ff058d 0x16c401a805114fe) (w 0x266c0968d8c8237 0x55e03c850702be 0x1dbc12dc12d0fdd 0x141c4cd8ab1143e)) (q (w 0x16943d088f51586 0xebc199891d12f6 0xb1e3c380ff139e 0x145c20783cb013d) (w 0x17a44988a1f0f42 0x4b440a8ab3113a 0x6fc0f8897b020e 0x57c4878907121a)))) (q (q (q (w 0x170c0ab88770ef6 0x1ed42cb859f1336 0x11743c3874d058e 0x2a4401a80510286) (w 0x40ca0abc0ff0b62 0x8ec0b3816b0142 0xe140d281a90bd2 0x243462b8815113a)) (q (w 0x8f428240a1921e 0x12c43c184810c72 0x144c28b85190956 0x366438a8dd70a1e) (w 0x16840508dc10f8e 0x7c44bd81071262 0xa8c3bd815f037e 0xd04548814308ba))) (q (q (w 0x266c20785c30132 0xb2c4288a1f0b2e 0x46444287b5054e 0x55c50d8777127e) (w 0xc00b80ff0a86 0x273c022803500a2 0x159a04cc5f30b62 0x294c09589cf16a6)) (q (w 0x1ca439f83708143 0x21d41b780f70142 0x982050c5b100a2 0x2b64578876b0ede) (w 0x106c7db84dd015e 0x294c0958b1516a6 0xa5402889cf01ee 0x17cc2d88099045e))))) (q (q (q (q (w 0x294a057c1370236 0x57a08cc1210256 0x2840288119015e 0x46c09b85b10132) (w 0x16442d08b3a815f 0x141c8b0856482af 0x79c06841679396 0x294c29b88ab02ce)) (q (w 0x2bc2e9806f03da 0x464050822f0532 0x46c2f980510132 0x174a050c5b1026e) (w 0x2b0c558899b03ce 0x1e1c3d08a1f11ea 0x24fc1ee8a1b0b9a 0x1d4c4e780a1075e))) (q (q (w 0x14404c81570232 0x16c409b811b0be6 0x7c42e94035806a 0x14408d8099006a) (w 0x175201ac1370b62 0x1f4c0f888fb1276 0x1cfc772409991c6 0x28043b3845102be)) (q (w 0x2b647db84488143 0x9b45a98563015f 0x113442d83ab0256 0x13943b38a4703ce) (w 0x238c3e9814300ba 0x3edc88e84aa81a3 0x163c1d6411b8abe 0x360c0be811b1b7a)))) (q (q (q (w 0x1ce439f83510d6a 0x176451f87b50142 0x1742728a011102 0x150c00280990286) (w 0x6b42d980ff0a0e 0x238c3e986991ea6 0x2642268a468133 0xd447187d301a2)) (q (w 0x159a01ac051026e 0x4ac0af804b0312 0x1c4c38c8c088133 0x28621b8f5d10c2) (w 0x58a068c56b0069 0x153c55041378f6a 0x6540c1896882af 0x5f623e803482cf))) (q (q (w 0x1120c1c23d0f95 0xacc11e8a691a2a 0x315c55988b3070a 0xd0448789071212) (w 0x172c552840f14d6 0x264402e8451022e 0x29cc536896f1426 0xd40a1845d01a2)) (q (w 0x45e0be8b3d1396 0x45c1a7845120b5 0x45e01a8157006a 0x360c27581ef012d) (w 0xa6447881950056 0xdbc14787e5074e 0xadc5de417d83da 0x59a0c4c85b03da)))))) (q (q (q (w 0x59e0f6836f1b06 0x6240b385d91779 0x1f54228885b06a2 0x59e08b817d03da) (w 0x59c3e78aa10039 0xd42a7811702fa 0x45e77883f4803b 0x79c09b801d03ce)) (q (w 0x2a84539401d803a 0x59e2a780d1026f 0x74759817d806a 0x15b40db8a72803b) (w 0x316c20a8459165e 0x25bc2d48c891322 0xebc01a81431426 0xb141e883dd0666))) (w 0x24fc50d874f0dbe 0x62601a856b003a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,144294014114227627264418196650797851262980),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,287233524986002379870711488553),(13,4888575750733743584399049871556640),(14,869298092444385332),(15,7261984144513478249273217291558953),(16,66497856775238581711192197),(26,106113140441140),(29,69122147955574957693191731052022145056),(30,1393954484703910892719129084686170930733645849),(31,436884902009806879),(32,1396149973036736519),(34,1376296),(38,1139516820878729328),(39,117658012811350),(40,14362550358),(43,609136323133350497794323972231),(46,2040039),(48,31133566345106709893292054),(49,2564896059278293069720472036995843641558958105),(51,7674561691126296838279),(52,6383334645262242160775),(66,1044931881580167208),(73,8707854109071897763973),(74,72845898136035275568423069),(76,74356870853012241870020660),(77,3914977999496187675971710406951044),(78,1098981673440272436),(79,389300641935232441916208542080267184160785),(80,309517653216830649460676886550),(81,720662262310830132),(82,64987105338097116107686033),(85,4827723574395753611402740665286790),(86,549707643026093256057979797638),(87,40878385811962040262354922052877607044),(88,16711491648),(89,77380587539282836839481501),(90,37782732189509659102978096),(94,52896666541324006669254792),(95,11474428817081627369510),(97,72845455265533977341075596),(100,37783433323410446352719904),(101,4612194981814492127285),(102,37783433377473433627410461),(104,106113140531252),(106,127008962437172),(107,100065759469622),(108,4058747622507218919465),(109,67103315818233075869073553),(110,4612172442924828983328),(115,279807395833728110513388732462),(116,85772107948053),(117,31133566376633007601950745),(119,33249297426074484062199849),(123,84122639949876),(124,86321663205428),(126,86321931657268),(127,84122639835188),(128,86321663090740),(129,85772108734599),(130,702643465285042229),(132,1396149973036507155),(134,14647012062339038109700),(135,886432171444096440866301599782),(137,12886237208),(139,8855157818742407331972),(140,9150553418602596302968),(141,594278624404408791621694521480),(155,16644751456),(158,9187564022331298013341),(159,287236245327359959558202499117),(160,5192905997880423038980255173238946),(168,9002853371271070253108),(170,1135039063399211180),(171,991319),(179,1116998820728332340),(182,19647332235247982129446937),(184,42540265652215639209134905175349387421),(185,1035920281392980064),(189,9224362949183750496415),(190,136352395108404),(191,10201538584),(192,136903626883168),(193,309519165813135867924619534367),(196,77378373718287973822111796),(198,1697917537020731414),(199,596757225119620143928652972164),(201,2535581007550171806211996372992020),(209,11437229052819035906075),(211,130305886830728),(213,136905708339252),(215,12214526006),(220,8191345248066774179987),(221,549700692145365843807275499662),(224,386578382959305066761281567924922548912145),(228,711647912404721697),(231,702614322790277145),(249,1445688469291827220),(251,140754200477925),(252,968361341596410004),(253,34155954870293303415611409),(254,614090199131996715687700930599),(255,127008022667411),(256,9445872497402972512308),(257,4612181450124217982998),(258,10939588632),(259,16980418723),(261,37783433282871452972195881),(262,72845455256526777952116878),(265,13134550210374361489413),(267,31435797993665151767838725),(268,419247151880939454853230208444748456411142),(269,95119098552372),(272,92919806599220),(273,125905154768936),(275,95118829854772),(276,125905692565556),(277,125905155432500),(278,774711505958502453),(279,1026915284316102788),(280,332154142371945088817990507505539889905696),(281,1026915284114505781),(283,609139345632403028643608248470),(290,262464748901864310168371920935),(291,262474118076930293647676858374),(292,27041058653990799869635227655073473096724599087140),(299,309520072064621083046221094941),(300,19647258416739891890298897),(301,9076766458802043297844),(302,594281042255989469686505963633),(303,37783433354932895636430868),(305,1035923583082487942),(306,1035927981128999046),(307,1035927981531652230),(309,4611978784842451255318),(310,16711983319),(312,1035913683047718933),(317,33249260523574189116170278),(318,9335178530961013309619),(319,4990049712076604849407683971981462),(320,118208238657671),(321,37783101291044110716018729),(328,114859316620756203868667949),(329,307041168638452088749129302044),(331,18777576763041000126266659005983350809),(333,563016481257619518),(334,940931148534693700615275003949),(335,4103505915361082502196378114310708401317216300),(336,257522660409538627833044402184),(338,37782732329121247551463465),(339,102266259734690),(340,4169428083101386858537),(341,96725429056282854917668884),(343,136902150922352),(344,307041168638461097597651427356),(346,1445707161794961430),(348,105016045478050),(350,4501514517374651056198),(353,93694924139367856106356757),(354,1966243),(356,1040437629077045423),(360,8855405533766356074548),(361,5132053817308941951305837886832797),(362,1052357243690878499665100554287),(364,1441187618577842208),(365,886461786031288140784654999584),(366,210013230948383),(367,1711436586065240093),(368,9445818463007429484711),(369,93091752515155400356765716),(370,2292169807269766153997007519555616),(372,1099010815733571789),(377,9335169481426064302200),(380,1157564208629153856),(385,1139543212245418148),(387,11806208974138261053457),(393,277330607695589446404865884176),(397,2292167330180651074158434042773535),(398,9076843046387410665607),(399,4612077867333123833887),(401,108203030288100962167349295),(403,36557989103176568615828316027817656456),(405,999917327528419481),(409,106115556941876),(410,136904768413748),(411,943345372953688209717109497897),(412,1720513060794449982),(413,11363716799950899027997),(414,1080969475564830864),(415,14967029918),(422,72542301369822399038914584),(423,12282388532),(424,12550823988),(425,12013690932),(428,7748474768760792842387),(429,1491011),(430,47833118138397),(431,7220825055145248243908484553678899),(432,1026906483658760213),(433,1387141674136010772),(434,71946615420221892529018204732533178386),(438,14130714927699797540944),(439,103365100077108),(440,1098981675118133300),(441,1098981675118002228),(442,1098976176620339252),(443,9002857882567748780084),(444,15237519568823499866150),(448,1099010815599329485),(453,11437445230550093045801),(454,104465886920854),(458,1107989974219931700),(459,2535581006945672002919285763260482),(461,71946980553112359830469520481849671702),(464,40047354606131001561414966689282449540),(465,14362001433),(466,16644751446),(468,76473634987712128990503090),(469,131951194325124),(476,309519165886922851918656495669),(486,11363649248705133256724),(487,307041168527758110209454997532),(489,11806353092075787198481),(490,3726535069304258691113),(491,995397782834741403),(492,139100906020916),(493,1139514621251829917),(494,106115557072948),(495,1950092727203307558),(496,93997819861729392307134505),(497,999917325447798855),(500,1031424931592904756),(501,4259594797532611226069142793327421635126738988),(502,139100905775156),(504,210014103363639),(508,1000352269719158940293994381341),(511,3568263527607189246879915393821370851401130001),(514,7261652348471514111895649307656295),(517,520010941839332878283232819386161406787628),(521,1245305),(522,869299742987010207),(524,869299743725125656),(525,968380033428299912),(528,1000289707808124493122297569312),(529,105565935550622),(530,1787965339506745350),(531,1031427681042202664),(532,105015575683230),(534,4989925893892019804002597745762369),(535,51177428023221085793892452638474272774),(537,279805582186631672750512930848),(540,4279937389316521852957),(543,1072082068324585489291119149080),(545,136349643186200),(546,15975402818378286931997),(549,945894397951652459648438296659),(551,13134644792563942072388),(552,1121499673254854708),(555,135252212474006),(558,548888),(559,8276134276314787336632057165553712),(560,8892375605649576943782),(561,6161721484008510701630),(562,7932955736241568268438),(563,887298196832829572),(564,896305396087570564),(565,1711436585662898236),(566,562985691240595485),(570,1787984032748314628),(574,1015895),(575,125358017388676),(577,126035128889807458127020085),(578,1468220762757849094),(580,7464520991307166001646817167876120),(583,981900731069595794),(584,539806844529100956085009957009),(585,999917328669024391),(586,33854018585804027250196524),(588,8560325195776425787526),(590,138548934877277),(595,16711983287),(602,15053020595190753755202),(604,923326993851793540),(605,229256563490845),(606,10957874943722883891238),(607,932334193106534532),(608,14832754844),(609,16711860310),(610,986377388634980484),(611,107599010140683813456879657),(612,119860593524899),(614,309519165886922851918858076226),(615,131956026753228),(618,14020088513050675093573),(619,6612367622315985079301582841561094),(623,609136322579948175583037423751),(624,16107372656),(625,7564052382712138514580),(626,15436374040),(628,77380587620358628872519732),(630,130857387729111),(635,125354526933089),(636,37783211800349227144708125),(637,945851175606695068600896323646),(643,968380033428299924),(646,8781650092015765151889),(653,277330608654923736974124138512),(655,1098968479300739124),(661,1108007568553533587),(663,1098981675117879348),(668,72845344585069535083765900),(669,1720442134777806927),(685,309520072249169588576273735704),(686,8486502191233452277913),(689,122060220711062),(692,8523053362375193296982),(696,130870057350940893143834629),(698,140754200338647),(702,16980295776),(705,2474741206379452507225104495181874),(706,126035018123768025208995866),(714,767554863178799545422083964932),(717,1085494519158989007),(723,477893520073662964226285035573),(725,9445818460808271995045),(729,16913244316),(730,77380144848956866029813934),(733,1720442134777831503),(734,9335178535360133824573),(736,106389051208812818512216095),(738,262472003526792244406432153644),(740,36876296250373396387782697),(745,74961333636718765817135156),(757,72544072572557129944342660),(760,15436906723),(762,140754200477748),(768,881448370989410184922258546724),(775,1062977070777794724),(784,7181353014),(785,933473892936810283072366239785),(786,108202919607636518030991401),(788,9076883578784258318534),(789,1072091135268264128056886992937),(792,13208364209366676987945),(794,1396146124611641366),(795,74357793388417197140459718),(803,1080989263015518304),(807,8892375605099149762725),(813,578543496755433437528938230199043586555935),(814,1139542661952815261),(817,287221736446438968159098896404),(831,37480722248663321169739820),(832,118211392823449),(833,134705074331846),(834,140754199961652),(835,210014103412795),(836,13577312602189103489072),(837,968387732626989209),(838,11806425149670295044137),(847,1085498367583903910),(848,13429788193594314162220),(849,9335137974922853499040),(851,7563894739682481840262),(854,968387732492722311),(857,1387144423049437213),(859,1080994217999302828),(864,1245271),(870,250083535267882063511752671273),(871,7464808182514804135206361469042733),(873,100615985504401),(874,9187527987483609169974),(875,131957436235982),(876,131957436235950),(877,1080995317578129614),(878,131407076245678),(881,4169428086951623770150),(882,1639378441399312433),(885,15680241429891399680048),(888,1040432131183157383),(890,8892375593002575192173),(892,72846340961487382174638257),(901,1121499673590276148),(904,1387163114612752404),(912,309521584107501461300740268052),(914,20771662175345689966629207120894263316),(920,7785390790849267400756),(928,1139543211641413805),(930,11806208975237504278545),(942,16712114228),(944,16980549684),(945,16443547700),(946,549711271832905644724637081630),(950,1121500773102043188),(955,134698496884788),(960,17181909224),(968,11363649242107861958661),(975,1098981675453677620),(977,1121499673590530100),(979,1139511321575858228),(980,500916249433740747871159991840370332123180),(981,851275997957562420),(982,3800452653286959759407),(985,77380587570808036982833302),(988,1153060608667254972),(992,1116972980930379873),(993,1098976177224319028),(1005,11806208975238309740589),(1006,3481897),(1007,212945635140021792123253735428),(1008,1787965337157812228),(1009,1153027620096827559),(1011,1823994134176776196),(1013,1139514621251829812),(1014,74357940782199408342237236),(1015,1107986125392363572),(1016,3514653),(1017,3547445),(1018,1860038327513047078),(1020,119860593524832),(1021,3252489),(1022,1031422181135917108),(1023,11806353092076257017881),(1024,34155954726156674057756704),(1025,8855477605105967595673),(1026,11474018942780788867080),(1029,19275672069133640936976286897315938316),(1030,262470492037476332793191841836),(1031,3547421),(1032,3383583),(1033,1031424930250530868),(1035,3318049),(1036,720663361822556307),(1037,549495783079452719),(1038,122060220588179),(1039,472928157324064742079612583956),(1040,3252519),(1043,3449129),(1044,299616552193217522953412321321),(1045,124807187562548),(1046,124805576818740),(1047,1769972931565568044),(1048,127008492937426),(1049,1783483730447679532),(1050,968361341596360756),(1051,1819512527466643500),(1052,1842030525603495980),(1053,14942340130748496445506),(1054,886396201694690895436865437737),(1055,15385134060406556999730),(1058,1139543210634780829),(1062,34155880939180379420876841),(1068,15938536382617843548210),(1070,9445602249538486280244),(1076,3547457),(1078,1121500773101920308),(1080,3252569),(1081,3318087),(1083,87971198967860),(1084,3318105),(1085,14610384314611744227394),(1089,36573843258872979106553885),(1090,9002898420460879396916),(1091,3514709),(1093,1029999361982862476944028876841),(1094,1139547611030102068),(1095,4169428084750654242847),(1096,864771401797632064),(1097,1134987379439861884),(1102,3514721),(1103,963850593599782998),(1106,3416421),(1107,9187347844051558932532),(1108,3481957),(1109,968358592548855860),(1111,1711436585125765173),(1113,3449191),(1114,3481959),(1117,819735405523927094),(1120,1720443784716410974),(1121,1031422181739896884),(1123,1441205211434975263),(1124,1035908187637710950),(1125,262470492332633250670230126598),(1128,3023157),(1129,3481969),(1130,684627416702812184),(1133,15237560107816880586802),(1134,80273342496864),(1136,684627416702812257),(1137,140754200223796),(1140,3449209),(1141,73752887513514847591628852),(1145,1031424930988851252),(1147,63475357754257671850197139),(1148,4612235524106072006685),(1151,16711688304),(1153,139104932602039),(1154,8458398706495535807934369781587988),(1161,702640713217089569),(1162,725163654659670032),(1163,13208413748962578186278),(1166,869298643609600052),(1169,107598382910851808959569961),(1174,11806425149670295044141),(1180,1441187618040913952),(1181,720660062750679092),(1183,139101174472756),(1186,85771907293237),(1187,2109620683221846651329439890481184),(1193,13577312605488242360365),(1198,9335137994714264248482),(1199,4169428084750654185503),(1201,1139511321576022068),(1205,36574286156377731746758687),(1211,1000352269719158944692040892445),(1215,9076897063189559279668),(1216,4612194981816908365865),(1218,8412440463473493442590),(1222,711649014467035166),(1227,15237519568823499931710),(1231,74356059200793092361044020),(1235,5608481308422950846488),(1237,206716307046501),(1239,1134992872366907445),(1241,4612194981816908029997),(1244,13208377720165559099433),(1246,968382783818088601),(1248,1711436584387518493),(1250,37783396443427600794361876),(1253,135802303709236),(1254,1135044011805802688),(1256,9445818463006825767088),(1258,6420205617060791918644),(1262,1139500876215558196),(1271,139098758209588),(1273,115465624150917801633890374),(1274,1040449725516685447),(1275,1117012568181407864),(1276,131951596798049),(1277,1044961022799028276),(1278,87971601784967),(1279,8855157818742407356548),(1280,136904768675892),(1281,15237519568823500128294),(1283,108202919603130169624551471),(1286,968374536339898420),(1287,70124449775646732236947588),(1292,586852192503846489082196140073),(1293,138548733771828),(1297,72845344589573134576918664),(1298,9150409303414520447096),(1309,4612194980714644938793),(1312,37782510954689810357551133),(1313,74356280534688833165500468),(1315,1080982118807576628),(1316,138546787024920),(1319,495449289687171103),(1321,1116972980930379896),(1323,4612122919272450531357),(1328,9335151512112632447172),(1340,309516143055693821953406476320),(1341,1139543212245663908),(1346,2109625644955272838257960854781960),(1353,63473111515173078955473046653166993412),(1355,14362083353),(1357,1035932929870848134),(1360,1753209),(1361,210015110283326),(1363,945888952988765787550468522004),(1364,2353039321721917269672125079879748),(1365,136352327270425),(1367,3383607),(1368,1720443783642275871),(1369,3416445),(1371,8449478073406662582324),(1372,1720442135448969278),(1373,1589822349669490710),(1374,1396149973036736534),(1375,111225344864159680141066285),(1376,864796143829500051),(1377,3383679),(1379,563001634629001245),(1380,4612122897831369629721),(1381,309520072064607569498224345126),(1382,886463599752063460756744224846),(1383,176478999003198),(1384,450656117465984422183696670744),(1385,124807321936022),(1386,1157562001754161216),(1387,549710363957796167558068674705),(1388,9076766471447970562198),(1389,13208364209916567396422),(1390,36574286196931572561330238),(1391,37782806134111940899151904),(1392,869283249036984350),(1393,5645379301272462032926),(1394,59489565134428437384166937531401969670),(1395,16107044928),(1397,36572293687334791633207316),(1398,111225640025578959729721392),(1399,10957910972519902920742),(1401,8377402720568368475406257415856166),(1402,1720442135247331383),(1404,3416405),(1405,1049422284114919448),(1406,287230501269325153310246961172),(1407,2556434542849423348819389030351876442676001550851616481284),(1408,127008962699430),(1409,2629941),(1410,15827743316089871400992),(1412,968380035039117471),(1413,127008023134358),(1414,140754468937974),(1415,210015110414398),(1416,1040449725516931225),(1417,17181909221),(1418,122060220342407),(1419,1720442134173589559),(1420,113945095885355379990126633),(1421,702645111263600673),(1422,1035953266741813344),(1423,1855518784765689888),(1425,4501500985682430394400),(1426,135800693096500),(1428,2629943),(1429,34155954856761063452778527),(1430,34155954888309350722748447),(1432,122060220457095),(1433,105563317608512),(1434,11363739315200122454036),(1435,210014103650355),(1439,136905574121655),(1440,9482743479098401587320),(1441,9445872508951536042172),(1442,93091014645392451370721300),(1443,67797767473017683897890858555283095584),(1444,77378373619193386508279909),(1445,140754200461495),(1449,968383332164452484),(1450,4169428086949677555753),(1451,1720437186572705854),(1452,1121523864993710215),(1453,36574286156377732686512160),(1454,36574286156377732552065055),(1455,37782510945682611237027871),(1456,1720437186975481918),(1458,127557107761288),(1459,105015844151461),(1460,3416373),(1461,1153060607593439420),(1463,1108003719927292039),(1465,8892362087702593601669),(1468,4058707070319363227680),(1469,279804976653788186213557207060),(1470,37783212016545651845988432),(1471,1134990675491397656),(1473,7261635009754919340917610303512674),(1474,725165861937872960),(1475,824245053740023838),(1476,106113140965521),(1477,1153060607592603709),(1479,72541452842130601743122578),(1480,64985740238497216365363254),(1481,3383655),(1482,37178527705277053681459238),(1483,520010609654045720836650860347833543065631),(1484,116010759012502),(1485,210013029646387),(1487,4058752127206559244326),(1488,131407076188334),(1490,34155954888290109269286934),(1491,10201538656),(1492,34155991790787105210671142),(1497,1085473624411127944),(1498,9445872482559699689625),(1499,3468280652822214918176),(1500,3121461),(1503,11806353092076122857501),(1504,35061247115800046077214740),(1505,15237519568273140015145),(1507,11843332145867213127700),(1509,720660063086346385),(1512,1711436585662906428),(1513,4612208487667383910460),(1514,106389641527148872808505361),(1515,87971199107217),(1516,1396151622304153638),(1519,37783211921949166332772384),(1520,9445872482559699771552),(1522,980563363679093061755217657916),(1523,720662262310830213),(1527,2398324455052759318560),(1528,1080969473349263401),(1529,92915712581684),(1530,29318849450111459647602717),(1533,711652310518341665),(1534,4501428926438655279142),(1543,1139531116677685405),(1544,1139538264443338957),(1546,108210298305266000844955695),(1548,13134550210372281212969),(1549,11806353092076257116189),(1550,11474383777786751598630),(1551,7932955736241568268441),(1552,1112516666678870180),(1554,80273342496881),(1555,1396151622304178214),(1556,287236245327382478658267021360),(1557,860288146155643045),(1558,4501428922590230265887),(1559,4612122897831168360479),(1560,77380144655275139454468253),(1565,287221736446443471758726266900),(1567,37783433354935644281241632),(1569,9335137994714264338594),(1573,117658348167263),(1576,1080982120351137945),(1579,3547447),(1581,869283245211238424),(1584,33249260523596730044178473),(1587,1080982120351064196),(1589,287233222680611878381157646344),(1592,1387137825643986969),(1593,8117414155484079988869),(1595,93695551328666361425813529),(1596,11806479192865823260701),(1600,11437274089914821238809),(1601,819740900598718518),(1602,11437445226701668032534),(1603,115465993126336620609208367),(1605,1121531010141839510),(1606,229256563433501),(1607,15790975927630359339028),(1608,4259781443474712086255924619149459),(1609,87971467567237),(1610,84122572750881),(1613,11437274089915827929119),(1614,287221736446443471758726299680),(1618,11806353092076122742801),(1619,7084252354570109820981),(1621,1085494518219407493),(1622,1445689568937689110),(1623,19647332212727234408218646),(1624,9187523502031695700121),(1625,1044960471164297352),(1627,11843278096073809510436),(1629,124523971655826516107239465),(1630,113260906135695),(1632,1153060608063275196),(1633,1720442135448969310),(1634,3166850113202627131669033295454382120826470417),(1636,37783101322570959992520752),(1637,3137895),(1638,105565935476894),(1639,104465886683271),(1640,13171538285660035973180),(1641,1108003719121903763),(1642,118210789040275),(1643,9150553435095270719608),(1645,1116968032187777040),(1646,1085495067304034440),(1648,1107994922022486151),(1650,33551491928950896100589612),(1651,91819959591047),(1653,108312164221061),(1654,4612194981816907989030),(1655,132506654629974),(1656,945894395627069972385255710814),(1659,1720443782971187231),(1660,287236245327382478658266857508),(1661,1612350795918647366),(1662,13577312604388663361577),(1664,9076667379610442629270),(1670,7047444454062500708488),(1671,210021687746685),(1673,87971199107205),(1680,9335137974922383736992),(1682,107601666485341776404848676),(1684,10920940888539839766533),(1685,9445872513900143747260),(1686,36876296250373398803701807),(1691,37783211899428418946850845),(1693,720662262310944901),(1694,11363487112520941248532),(1695,563016480854884414),(1699,9150242661430939549736),(1709,279805581928377254618262143007),(1712,1080943079768596521),(1715,15053020599040051101762),(1716,1157564208629350464),(1719,6494006103054195196039),(1720,13134545706772720951337),(1722,15385134060406557040690),(1723,1139516821281816738),(1727,1720443782971269151),(1728,77380587570812985120686244),(1732,163285597847656),(1733,210013029621815),(1735,2150190453584585897409895756611588),(1738,968383331761438748),(1739,76473561187221734990135458),(1740,210013231210558),(1741,123314603042287727034376258),(1742,111225344864159682825822285),(1743,138003139313814),(1744,594282856124500891624589729940),(1745,11806425149670160670752),(1747,4612077867332318519313),(1748,7932901679850289528979),(1752,9187446928742395822239),(1754,1117018059497611305),(1755,126034501659974902867107860),(1756,1026918033095172228),(1760,1720435537305067551),(1761,9150589481488032718968),(1762,886440029462144617835840471141),(1767,59847953106111429574983815),(1770,122060220391559),(1771,240188780772685948737334542358),(1773,968361891083747463),(1775,1711436585461653564),(1776,8032775134194596154548934880378912),(1778,14020088509750529458235),(1780,1711436585461653596),(1781,74961333834901890245099640),(1782,210014908588079),(1785,10921215642751927107592),(1786,1720545485649223727),(1789,36574286151890075977703465),(1797,37480832969660160073408558),(1799,1720497661390233703),(1800,11363649242107862130708),(1801,1441220604597854240),(1802,108312969494662),(1803,13577312602188096593959),(1804,10957829906074121445417),(1805,279807698323486957053413761044),(1809,7932955736241568268447),(1810,118207567093831),(1813,981902929958592674),(1817,7563885733583007129735),(1818,257511175503540295367743766536),(1821,968389931113570457),(1823,9335169515514481582200),(1824,9150553435095270621214),(1825,114852565098911131373150253),(1826,11806208975238309601309),(1827,31133566412661804285370376),(1829,13208332683068297371689),(1830,1085494518219407496),(1831,968361891083747475),(1833,1117025213370474616),(1836,1134993975838253151),(1838,122060220211335),(1839,2941239),(1840,14942340134597927993410),(1841,14610298741271156064322),(1844,35727262197876067590810383330254684292),(1845,1135007168165814326),(1846,11474338740137988890665),(1848,127557107327109),(1849,127008492937366),(1851,1044960471164190852),(1852,1860038327513047062),(1853,999917328065093785),(1854,1085495066833854599),(1855,127557309087877),(1856,1044960471835836614),(1857,8412652158497523376263),(1858,255035295425001063863829135382),(1860,11363716799951167463444),(1862,869283249036984348),(1863,122060220588167),(1864,8523395679379461947524),(1867,66498484090639526938181777),(1870,139104933036225),(1872,1108005919286091926),(1873,11437274089915827871769),(1874,37781330218939061262123040),(1875,11437445232199360462895),(1876,3456759802610970293228846808983953707041439748),(1877,13208337187768711651407),(1878,1139547611097530583),(1879,14020088513050138124341),(1880,981886983952621719),(1881,16712081601),(1882,106389051217826614702506001),(1884,309520072839564499570479824976),(1886,1720443784716410942),(1888,3984960646211910934569),(1889,9445872513900143747292),(1891,968374535937269895),(1892,968374535937269908),(1893,1153054011127603376),(1895,9076622340863711936647),(1896,999917328870596761),(1899,15938495843074304385055),(1900,9039940542241757790361),(1902,139104932995287),(1903,111225344855152483302383633),(1904,950348592085876873),(1905,16712122597),(1906,9076847541189870796937),(1908,87421443252359),(1909,14093821435703349223455),(1915,14905446628856040898589),(1917,131956831281231),(1918,9187302805307445731481),(1919,15975335260535250034708),(1920,5903665252851260727429),(1921,1157563659411333312),(1922,824242854381551737),(1924,15975173135895862960145),(1933,896314743211597958),(1934,1396151622304153622),(1935,4612194980714980483113),(1936,4612208471721982025757),(1939,9150292209824074612856),(1940,122610379243678),(1941,11806353092075787296797),(1942,4612208471722451795997),(1944,1108018014988288207),(1945,1071984270166999255),(1946,136904768790711),(1952,111225344864161882050388047),(1953,999917328669073543),(1955,1396146124611772457),(1957,1108003719927685270),(1958,716156463458975889),(1959,302092432050332777926875299860),(1961,139104932782273),(1965,1945623766286172220),(1966,19647332235249081641074710),(1970,1121528813736091831),(1973,11806353092075787255839),(1974,136905574121687),(1975,232751467765222564116929134614),(1976,139104933036264),(1979,9335137996365948010660),(1983,11363757332347545362452),(1989,15385134050509878386741),(1991,76473450484245892672528553),(1992,226507516444776),(1997,1396151622304178198),(1998,1108007568822427798),(2001,170982179242088),(2004,111225344864159681416273961),(2005,11400556268545175502886),(2007,1396198901773951026),(2008,725165861937610782),(2010,100616052613255),(2011,14966956190),(2013,1387144422915194909),(2014,1040435979809603750),(2016,89464975227449398050234376),(2017,1085473624411127961),(2018,711647912471830561),(2021,9335137998564367016093),(2022,74356059173766546995822742),(2024,1000352269977598010409483690016),(2026,14020088513049064284205),(2029,2941237),(2030,28412155107919584207036438),(2031,3800484172986658979881),(2032,31133566403653505653219348),(2034,1697908740726382630),(2036,9076766458802244731033),(2037,1441187618107940889),(2038,87971199082632),(2039,981897982156128310),(2040,107598678058756990325727277),(2041,7932820615056929751176),(2043,968378385771577497),(2044,999917327058518166),(2045,15089914069593136472110),(2046,76473450290564167573430425),(2048,1044949476048052369),(2049,2150190453584401461496005454520324),(2052,279808000370424893023302664236),(2053,7121168376110975983637),(2055,107598678076772488547999780),(2056,14905446628856040955950),(2059,725163659088871452),(2060,725166961448943632),(2063,707149264137011296),(2064,108312969576589),(2067,860288145685758111),(2068,720662262310944915),(2071,11363649248705133297709),(2072,869299743725289634),(2074,824246153117728864),(2076,14094753691269427855407),(2078,1121516718168203417),(2079,7748135512656108407471392260833324),(2080,14094280846850437333102),(2081,9150409306713055330424),(2082,139104663568484),(2085,1824030971037630470),(2086,15200572009439448866836),(2087,14020088509750731038780),(2088,74356059173768746019111074),(2090,1108003719121936531),(2092,968358042658701408),(2094,2031703),(2095,132506520756388),(2096,1715940183813660727),(2097,11806208975237504294929),(2100,3023169),(2104,132506654990502),(2105,122610379227292),(2106,85770296361053),(2107,1112516666678608005),(2109,1044960467875856455),(2110,34155954888307702462160927),(2111,74356280534697629862477956),(2112,1035927981732978822),(2114,2251602508857063349096448023543861),(2116,309517049787010571166598676524),(2121,1085495067438268552),(2122,111225344864159682556985361),(2124,11806425167262682431505),(2128,1139547605392211996),(2129,1121524412534521910),(2132,9445872510600199495868),(2133,1387190602873348132),(2134,2292187139941215097370564656316460),(2135,1116976830026424440),(2145,1052338497703708889209842769924),(2147,42540427911505465924779328036943560866),(2149,31435871794157193626296361),(2150,3800484178484351377449),(2152,9335151509363181977757),(2153,1044962120431427623),(2154,3800484172986658922516),(2156,69519986856834417552441446),(2158,2150098845719558045365482201071620),(2159,34155954856764911877791785),(2160,1139536613564719249),(2162,73753035317191153525366917),(2163,227055459876915),(2164,945879281582208854023859511316),(2165,68628656917393945017079493202494808105),(2166,35061247115800046077345812),(2167,11806208965891655467037),(2168,33249260523575288963399721),(2169,1720435537103675423),(2175,11363865441278456381481),(2176,1720437186975522910),(2177,132505782591621),(2178,250093206785087918140614320157),(2180,309521886338974364513270669344),(2183,77380144848943670346965168),(2185,1139530566855147724),(2186,626467786025548770678129852580),(2187,287233222680611878381962993672),(2189,76473708756679522944286908),(2190,1080986520142839952),(2191,139102583701558),(2192,436884901539864605),(2193,4612194980714175078429),(2194,75264524470949538398707865),(2195,563003284097769503),(2202,76473782561672966346342588),(2203,626470506219363903182596628668),(2204,1720435537305149471),(2208,70126220901775185808523398),(2209,968361341327933585),(2210,8191336271656999207062),(2211,13208765033582005379170),(2214,118209782268051),(2215,4612231011163213062175),(2216,9187347844052699832473),(2217,57126209611331801958563872),(2218,8560329699926614417553),(2220,9298127371192272715900),(2223,7711603811256632590492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2652806 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x153c2cf8c4b17a5 0x34dc4c841958e9e 0x1d3c0ca8a1312de 0x60e3218182832b) (w 0x59e01a88ff02cd 0xebc0ca41898312 0x103c49f8a1b0666 0x7401a89911426)) (q (w 0x27fa0cac0350ad6 0x11343e9815d10ee 0x4dc00e81950312 0x62601a854f01a2) (w 0x29a44c08eb314e1 0x172c02288dd1026 0x21b44c8899f023e 0x29cc8a887690eda))) (q (q (w 0x40c41648a6b0ada 0xf7401a89bb123a 0xd3c00e893f1436 0x3ed200ec0d10312) (w 0x60c0d740d1914e 0x6562b589908313 0x6520d2c1e713f9 0x286c06881a50312)) (q (w 0x309436f8035111a 0x417400e80ff01ee 0x760b38045006a 0x29fa068cbf30069) (w 0x15b4068863b0162 0x7455b80350856 0x760b38143040a 0x1bc2036c06d0089)))) (q (q (q (w 0x15ac53540d1869e 0x740be805d006a 0x2d245898a68803b 0x284c4b7912514e2) (w 0x1742728e8d14d6 0x25ba01ac56b0286 0x260402241678ad6 0x3b8c05885cb14d2)) (q (w 0x284c5388769170e 0x1f4c0b3856b14d6 0xd602e842b006a 0x1da40b3cee314d1) (w 0x23042aa8cfb1426 0xb7c47a8ac31726 0x29ac01a801d0f0e 0xd62b582af00ba))) (q (q (w 0x694649901f022d 0x50c02e84e5027a 0x4f602e8a6a822f 0x45c4b7417d8ad6) (w 0x60c4458991191a 0x10ac05880450c86 0x15ac01a85a70686 0xabc0be86bd003a)) (q (w 0x45e21580b0806b 0xa041d586a71c9d 0x17427281ed1926 0x68c0c3417d8286) (w 0x3234647884f0fe2 0x25c41b083c9038a 0xa0c53489930b3e 0x448c53b4183847a))))) (q (q (q (q (w 0x18920c1c18312e6 0x1af432188c11996 0x36540668a768313 0x159424085b70312) (w 0xeac0be853719a6 0x141c3408d13099e 0x79c0d28127207a 0xabc36f876700ba)) (q (w 0x1e1c022801d0686 0xd4027811704da 0x48481440cd8ee2 0x7b464982810756) (w 0x11413680cd0306 0x13c02e801d022e 0xabc36f8771006a 0x45e3c382de819b))) (q (q (w 0x285c50a84cd1425 0x11741368c5102fb 0x334310805d0286 0xd402782af0dbe) (w 0x170c52041838ee2 0x1464501892a832b 0x68e08b8a4111ea 0x6a64b982bd12e1)) (q (w 0x68c47a8a0314d5 0x159c24081a9022e 0x18e41c68e3b046a 0x2d2c59f85b7088e) (w 0x1e1c0588ed90aba 0x1d9c02e801d0856 0x7b40f8826d055e 0x13c0968183037e)))) (q (q (q (w 0x9b40be8771006a 0x117415780cd0c42 0xd4027805d0286 0x435402240358ee2) (w 0x31440588a811442 0x1dc423e804f04da 0x141c070805d1516 0x3d4c00e842b133a)) (q (w 0xd43b8847d009e 0x103c63040cd8dbe 0x2c45408a21008a 0x3342e1826d18a2) (w 0x1af453a86df0856 0x11f40278f531516 0x2c601a805d0ee2 0x288431d812d1705))) (q (q (w 0x370454083f30e2a 0x2b0c1368b611986 0x24cc5ea88971726 0x25f424e899d1cb2) (w 0x2c40f681e703e2 0x29d402e8a8b0d7a 0x1dc423e804f1ea6 0x11201ac2af006a)) (q (w 0x271453a40b18516 0x153c0ff8568819b 0x189422288b882fb 0x284c3a58fc3008a) (w 0x24fc1d7857b1296 0xbac35d83e712de 0x26ec6bb86d114d6 0x128c5d941838902)))))) (q (q (q (q (q (w 0x5cc58e86a51f1e 0x35dc36882eb0306 0x2c0453541739376 0x60e53886410c8e) (w 0x1fe20d1c71d1fe1 0x162c7708f3116ca 0x6a632f89bb0e76 0x6b62f68e4b15c9)) (q (w 0x6be2e885cf0ff1 0x10f41fb83011071 0x6de49c8ffb086e 0x3c9c2b5828114c9) (w 0x103c52b897b03da 0x7be00e85c3006a 0xd40f682811e4d 0x331420890e8840b))) (q (q (w 0x144c3f9880f1586 0x290448088f50a2e 0x8144bd89c10792 0x4b45c489310396) (w 0x7bc50f856b14ca 0x2a440a1845d0b3e 0x1d5c07085c3006a 0x13f424a41ef803a)) (q (w 0x8ee38c8b9b15ea 0x3ae2130c4d10cfd 0x252a141c6970b46 0x71e5fd8991038e) (w 0x52145c12d0272 0x256a00ac8dd03aa 0x252a147c1d5039a 0x1f0a0e7cb1b039e)))) (q (q (q (w 0x12481383930e46 0x572151c34f199e 0x7344c642af837e 0x3f140e442b391ba) (w 0x47c159893b0393 0xace0df81250252 0x244c49381d112dd 0x9459287ef13aa)) (q (w 0x6fc07f815900e6 0xacc21581430226 0xa8c47b88dc80e7 0x44c07e81590e62) (w 0x1da44bf42a38286 0xacc0ae42b78eba 0x3ba400a42c7837e 0x249c16380f7002b))) (q (q (w 0x2644151896f03a2 0x1cc159842b037e 0xa3c00a891283a3 0xabc03980fd01ee) (w 0x57200ac2b303a2 0x70c0e6896f01fa 0x560df82b3002a 0x1ce48881d9124d)) (q (w 0x7460eb81db1295 0x35ba0ebc0150825 0x23c46e87a316ce 0x107408080f90f56) (w 0xadc1c987ef204e 0x26ec53987690eda 0x36e43d1428f869e 0xfa404780691ade))))) (q (q (q (q (w 0x409c08089a70f56 0x1db415b83930fde 0x76408989570ed2 0x6fc215834f051e) (w 0x1cc0e381d7030a 0xe3a034c01503a2 0x409c3d58025017a 0x1f0c1b98375011a)) (q (w 0x23543ae8769011b 0xd3c0898957134e 0x404046408f830a 0x29cc81a875d0ed2) (w 0x4bc04781d91376 0x7440398069026a 0x6fc215834f038e 0x540e781d7002a))) (q (q (w 0x1a60bf8956802b 0x1fe2046c57b14e5 0x438471581af0a1a 0x1212047cc0f1376) (w 0x3ca485440bd8a22 0x3ba445d41018bae 0x49c0dc81eb1e02 0x3fbc0f58e328227)) (q (w 0x3c02097cc0f0ba2 0x5fe093813583d6 0x65c0bf816f1175 0x7ac4d4812f0d4e) (w 0x303c2e88fef0122 0x2372089d11f0226 0x3b74529812f8aee 0x1d7c530417f8756)))) (q (q (q (w 0x1742bc84e4832f 0x23743e088dd08ce 0x50c67784e483af 0x237423e88e10756) (w 0x13140bf9112851f 0x224c14784bf0972 0xa3e33b804482ff 0x5ea151c013091d)) (q (w 0x17447a1417b8f2e 0x1ce0e88072855f 0x310a0e8d00b0039 0x7847194207840e) (w 0xade00e87308567 0x4142163c74f08d5 0x115c7e642c9869e 0xcee3ab833a86c3))) (q (q (w 0x2dca162c2c50bd5 0x17486c438588f6 0xeb63648d2c874f 0x1d9204dc2ed0135) (w 0x1d5409f42ed8992 0x85e0798216827f 0xc9a1e5c1c31105 0x18fc00c41e983d2)) (q (w 0x976633825c8033 0x5c2193c7872071 0x2b04648417183c6 0x622e800087a3) (w 0x10b21f4c63b1599 0xf2412b43f58c76 0xa5e35e829684af 0x112209c74d0e49))))))) (q (q (q (q (q (q (w 0xc84022442d8cea 0xc9619280448643 0x11210ec21d0089 0xc54022421b8436) (w 0xcb61968044862b 0x112197c32f0089 0x19e402244458cde 0x113633580448893)) (q (w 0x11222ac6710089 0xcc402244578cca 0xc6618c80448663 0x11218bc3170089) (w 0x204022407d80fa 0x20e04180448103 0x11203bc0770089 0x884022407180e2))) (q (q (w 0x92e12580448443 0x112126c24d0089 0x954022424f849e 0x94e129804484ab) (w 0x11210fc21f0089 0x1ec0224225844a 0x946128804480f7 0x112143c2870089)) (q (w 0xa340224285850a 0x1161448044851b 0x98a132c26904c9 0x9a4117426384d2) (w 0x8b6134822c845f 0x19ea144c2690679 0x46c19f426984d2 0x5c620a81708237)))) (q (q (q (w 0x184430582c10459 0xcfe3ad8f6c867b 0x12b222cc0830959 0x11a4233c083051e) (w 0x50c02e84e503ae 0x75e1d5812f14a6 0x2e44234c56b113d 0x75c01a8891054a)) (q (w 0x50c02e84e51192 0x5fc0978a5311ba 0x5fc500846882ff 0x19cc0978a5311ba) (w 0x4be0978a530756 0x4bc46a857911b9 0x5fe4878d98825f 0x75e192821f0089))) (q (q (w 0x40c2152c33103e9 0x8760588fbd043a 0x3fa20aac6fd02a9 0x3b7451344698ede) (w 0x11ae57388ff146e 0x1744a780351459 0xc9418c82a688fb 0x123e6b48b42890b)) (q (w 0x125648688b713e5 0x20cc104842506d1 0xec411a8243008a 0x3a9c64d82f50612) (w 0x315c3f98f6b086e 0xd0c0e6875710d2 0x20c22a8ed707f6 0x3daa184ca511522))))) (q (q (q (q (w 0xfec186838b1652 0x9444de43098612 0x57c793848d07f7 0x1702251c083025a) (w 0xefc7bf44b98a22 0x13165e38fd0897f 0x1326041828f095d 0x4c0078009025d)) (q (w 0x2d1423a88328013 0x356c4cd400f9a7a 0xe34142904305ea 0x8b2009c251199e) (w 0x184c27782bf0056 0x11d607a812e857f 0x13467648d131d8e 0x158a26ec12d03da))) (q (q (w 0x41c2db8715228e 0x103c55e8add0f8a 0x2b0c5c988ef18ae 0x1af43a5877311ca) (w 0x94409d838c89cb 0x13be1dd892c89d7 0x122c36d85031cfd 0x29ac276825502fa)) (q (w 0x190432381830106 0x60e36f86390c9a 0x140c18e8e7f025d 0x13b432c85ef0db6) (w 0x237218ec48b0ed6 0x1dac82c82c5015e 0x2be0ff831d0916 0x140e2808ceb1005)))) (q (q (q (w 0x284a282c48b0ac6 0x142e083812d0c6a 0x2ba286c74b1f46 0x60c2868ad90a0a) (w 0x122c3b581a114e2 0x25bc1ed819c8a0b 0x1c9c6cb8a291c8a 0x1aec34f862d049e)) (q (w 0x29d428687c90c96 0x217c48787c70f0e 0x16dc794858d081e 0x29a45098aaf18ae) (w 0xb4096850b0ac2 0x2b6429a803108f6 0x1e428e9103095a 0x1dac4dd81a11956))) (q (q (w 0x93e282865f0916 0x416458581a91d21 0x122c0ff8505049e 0xe820d4c9bb0ed6) (w 0x2b6446e8ee10a3a 0x41644dd90550ace 0xe863a58dfa849f 0x29ac1d0847f08cd)) (q (w 0x284c20785b70352 0x6847db824f0ede 0xebc0e48c9c8a0b 0x3b0c3dd820905f2) (w 0x66a285c6a51eee 0x86425f83af170a 0x14cc14880970a82 0x3e2c3f98ab303ae)))))) (q (q (q (q (q (w 0x243c48382350486 0x2a8c616861b12de 0x29d43c3914f11f2 0x16dc794858d0a16) (w 0x158c6cf87230e5e 0x11ec3fc9059049e 0x119c5b2851d0a52 0x1d2c0d080830992)) (q (w 0x17cc0d48a6b147a 0x25e20783430cd2 0x103c04b86451051 0x25e0d48a6b0e96) (w 0x159c56c8ee12125 0x284c3b7812d19aa 0x26ec0d08669012e 0x38c1a38368812f))) (q (q (w 0x66e8a7899081c7 0xebc1df8b850331 0x48c08e812e83af 0x90e0ba83588433) (w 0x1c1a148c51d0991 0x2cc41314359890a 0xcfe222833e8a17 0x17453580610301)) (q (w 0x3a3c13140619296 0x71c0858e848a67 0x1c822a0c94b1322 0x3022a1c5a90e96) (w 0xa342588cbd09ce 0x149425b828f0662 0x6ae22481aa8183 0x8f408588051901)))) (q (q (q (w 0x1576224877e89cf 0x422201ecf1f0079 0x2b0c4678ded1e82 0x229467c88af0826) (w 0x1a4419b89b31976 0x29d43c38981098e 0x84486a8a131206 0x1d5c35e8a6d147a)) (q (w 0x59c02e8a6b0c86 0x50c3608a590ece 0x15ec5398a2911fe 0x315c57f416781da) (w 0x120467d88b91162 0x85c2db83b70d06 0xee41d6825f1366 0x1e1c3ab80ed0686))) (q (q (w 0x97e31d85ed0d22 0x229441f853f089d 0x102412243ad8bda 0x187430f8ebd190e) (w 0x1af445888cf120e 0xd7c1d643b98f0e 0x26cc1dc88a50906 0x17b434887870eae)) (q (w 0x284c6d889910c76 0x1cac56a8a6904be 0x11243bf878104da 0x1d9c5368a3d02ce) (w 0x23fc0a186c114b2 0x29cc02e8a6b1452 0xe7484441678af6 0x160c18282fb09ea))))) (q (q (q (q (w 0x151429e8c291552 0x17b419b8de91bbe 0x1d3c3c389810d22 0x2b5431c844914d2) (w 0x1d743be877f04da 0x1d9c53586bd02ce 0x29cc52c805d11fe 0x29b451e857b0d82)) (q (w 0x66a0b3c1431452 0x23720cdc5b7035e 0x97e6ea85630262 0x2e4c561844b11b5) (w 0x56c87f8456866f 0x2c2c39d8ee10c6e 0xc74345812714d2 0x122c3b5899115c2))) (q (q (w 0xd0c4dd81a903fe 0x60c3b988ef0fe6 0x29cc538801d0e96 0x28a40b3894b006a) (w 0xe760418ae286bf 0x13944c8812721d6 0x2e4c1af8a6b0d7a 0x743a5877311ca)) (q (w 0xd45398a710306 0xd7e0b3894b1452 0x41042db8235021d 0x1af45c98ac319e2) (w 0x6a45358f91021f 0x284c0968c5118b6 0x1d2c538818306be 0x252c01a8a73003a)))) (q (q (q (w 0x1c221afca2902ce 0xca429186af088e 0x40c471581610dba 0x3e7440e8ee1082e) (w 0x4b43b78ed10656 0x702194c4870916 0x10444078ac30a76 0x16a4563890111ea)) (q (w 0x28f462d80f105be 0x4b45c4892714da 0x13453a83c90f0e 0x25bc36f803514e6) (w 0x122c535801d09ba 0x252c1af83290b6e 0xb7e4dd8a2902ce 0x38404186450a85))) (q (q (w 0x29ac16f8ec902c2 0x29d41e4812d0916 0x1b7c01a8a73009a 0x7426e896f06be) (w 0xb7e51481671296 0x16dc71d83f3158d 0x29d416f85630ace 0xd4539801d009a)) (q (w 0x4b43b7835f0dbe 0x252c51484dd12de 0x38486a404d82ce 0x2b841ce8ddb05bf) (w 0x29cc00e8a690a0a 0x284c1af8a29006a 0x12342b18003009a 0xca60b3894b0256)))))))) (q (q (q (q (q (q (q (w 0x19a44c88b65035d 0xd4539801d012e 0x158c037835f1452 0x59c4a5812b091a) (w 0xca432f8a6a875b 0x1bc24683ad1cee 0xd7c0b3894b0006 0x49c75091028653)) (q (w 0x197c4c8812f1cfe 0x6a40ff848b0ed6 0x252c01a8a73003a 0xca41af8a2902ce) (w 0x26445708ff2875b 0x432c19780848813 0x29a458e8409081e 0x12b423d80311c2a))) (q (q (w 0x29cc00e800500f2 0x28a40b3894b006a 0xca40268a1306be 0x39da002c3ad14d6) (w 0x103c04b83a10106 0x740268a1306be 0x29ac514803514e6 0x41642b185b7075a)) (q (w 0xe860b3894b000a 0x164534846f222d 0x148c5b283810952 0xe844c8839d035e) (w 0x158c82a87230e5e 0x1d2c002905911ba 0x740268a1306be 0x59c4a5803514e6)))) (q (q (q (w 0xeb453583291452 0x214c69490c2800b 0x1024207838b15d6 0x386413a805905be) (w 0x19a411e8a690422 0x284c1af8639051e 0xd4539801d009a 0x29ac51481671296)) (q (w 0xf841c543a1875a 0xdf472f8916888f 0x111c197828d046a 0x741a1863d0bda) (w 0x3840e8815a888f 0x8241128aeb20b2 0xcbc1468085046a 0x74601a8a73003a))) (q (q (w 0x112e3228b190ee5 0x1d2c2238a6903a2 0x740268a1306be 0x59c4a5803514e6) (w 0x12041d68a6b1452 0x20a0e8c3a1000a 0x284c3a581d10896 0xd4539801d009a)) (q (w 0x29ac51481671296 0xe840028481075a 0x2bbc6f9905e83a3 0x1c8c53a85650336) (w 0x741af833d032e 0xd453986450902 0x2644093839d047a 0x29ac51481d1081e))))) (q (q (q (q (w 0x1640268a13075a 0x14dc1d08005093e 0x59c4a5807911ba 0x193c11644478652) (w 0x3a84715905f0897 0x26ec03c84470e5e 0x141d6835f003a 0x2644093839d0742)) (q (w 0x13450981d1081e 0x111e51481671296 0x1a944ae81730e09 0x25bc06682f9040e) (w 0x111c20480e1203e 0xca41af801d1376 0xe7432283a1000a 0x7442078991024e))) (q (q (w 0xeb4535804d1426 0x59c4a5803514e6 0x16420440059452 0x84470c82df04ea) (w 0x191411e800514d2 0x103c4c88127073a 0x284c1d68a6b03a2 0xd4539801d009a)) (q (w 0x1651481671296 0x8cc15383550439 0xa340588321062a 0x2a82026c45704a6) (w 0x252c01a8a73000a 0x2e62002ca2902ce 0x2c74066cb1104a6 0x59e0968a690c96)))) (q (q (q (w 0x1212066c12d0199 0x5ce234828d06aa 0x5cc11a907b122d 0x29ac0878a71051e) (w 0x4b44dd815f019a 0x59c3b988e51726 0x29a43a3815714b2 0x100c831892683a3)) (q (w 0x25bc80b81eb043b 0x5840708b4505bf 0x2a4a17cc00502be 0xdc74784730b6e) (w 0xd1c4b785fd203e 0x38445a287110e32 0x29b451e80e11a7a 0x239c45288ef0fe6))) (q (q (w 0x1d1c3b988e51586 0x1218ac211000a 0x3c45a242df85be 0x74418a815b05be) (w 0x23bc3f98869025a 0x55c52c81670ee6 0x55e0028a690e8e 0x2a8446e825108d1)) (q (w 0x3c141a780ff01ee 0x26446bf8a7482cf 0x4b40928a590afa 0x3edc12741d1800a) (w 0x39dc0d88269062b 0x3445988ce1072a 0x2a8446e876f141a 0x57c0b080ff01ee)))))) (q (q (q (q (q (w 0x1dcc4728ac303a2 0x55c1a781670c96 0x3463b88a690e8e 0x43c598831514e1) (w 0x29ac1318a430c8a 0x35450687ef02be 0x1dbc06889bb1026 0x25c27d8a7082af)) (q (w 0x249c0ad80a5203e 0x23bc434906305be 0x19141e5877312de 0x100c4dd81a914d6) (w 0x55c3a580051322 0x304715415781a2 0x16dc5388f9d0ac6 0xf2c0fa8afd0c82))) (q (q (w 0x10ac4dd8185077a 0x1d2c00289910806 0x2d4c1fd40c1837e 0x25bc07a901f01f6) (w 0x3840668a6b0182 0x55c0b3815f02c2 0x4392060c76f1376 0x41fc394873b19d6)) (q (w 0xd04768881d0ac6 0x2bf461d86390b6e 0x3843a5876f16b6 0x33ac22a861082af) (w 0xd5c2b381051e36 0xe44569872b0e7e 0xef40ab83f309d6 0x5840df81df202e)))) (q (q (q (w 0x144dd816702be 0x4160d0876f01a2 0x166c72685230ff1 0x19343228a7114d6) (w 0x11dc3348cdc82af 0x13b40878a6a83a3 0x1fe40e88a710db6 0x3a8408281570d02)) (q (w 0x306068876f0182 0x3ec538848d049d 0x29ac320815f203e 0x39140d4877312de) (w 0x1d24472885f0ede 0x144c884030182 0x29ac3228772849f 0x59e068816701aa))) (q (q (w 0x34475081570209 0x74453841058ede 0x1dcc0828183049e 0x304472874902ce) (w 0x407c0af40c181a2 0x100c722848d12de 0x4145388991012e 0x1d240b387730306)) (q (w 0x243c484886911d2 0x4b406880050182 0xef45ad40c19542 0x3463a581bf202e) (w 0x2b2082c2e312dd 0x43b40df82f5018e 0xef424d90211782 0x16cc4b781971eee))))) (q (q (q (q (w 0x37c2c780e1203e 0x26ec5a981791156 0x1d240608a13000a 0x14d46ea85630c72) (w 0x3a84399872f0e5a 0x6bc0d0868105da 0x2a840c18a7103a2 0x37c112907681bf)) (q (w 0x3a842458a6b0c8a 0x1a040d782ed0ac6 0x29c40e886390342 0x21206fcaa10306) (w 0x183c18186a902aa 0x5565358645044a 0x11ec29a84b11616 0x60c5388639070a))) (q (q (w 0x442445541679542 0x1a3c53a858d0f0e 0x308430783030aca 0x25ba127c535000a) (w 0x1d7c3528269a1a2 0x327453a83af077a 0x82411183431d4a 0x2d4c29481c9049e)) (q (w 0xff44dd84ad0962 0x1d2400280c11426 0x37c0c18a710c72 0x2c2c535864502ce) (w 0x9a2127caa10a6a 0x327453a83af077a 0x2944b742699d4a 0x9a40e1c1c30392)))) (q (q (q (w 0x181c3048343012e 0xff44dd82090446 0x9a64c88aa1000a 0x70e4c889bb0385) (w 0x161c53a81d70035 0x1cf424285651eee 0x5dc73482430e66 0x123429a8005203e)) (q (w 0x6e55089bb16a6 0x70c00d843912dd 0x141fe80970936 0x1d2413489911542) (w 0x21407e82a48037 0x9a400d815f02c2 0x2c2c5358645049e 0x284c002842b0a6a))) (q (q (w 0x74431c87490182 0x37c550818314e2 0x55c148401b82ce 0x74400d87f91c56) (w 0x2a844dd818314e2 0x1fe471590928037 0x9a47bb40979376 0x1cbc7f28a75047a)) (q (w 0x159c2db819b035e 0x1dcc1fe8563095a 0x1d240608a130036 0x14d45858a6b000a) (w 0x2a8433481d1012e 0x120458c808481bf 0x14d45858a6b07fa 0x1dcc33481d1012e))))))) (q (q (q (q (q (q (w 0x37c0e1896b05ea 0x26440608a131542 0x55e00d80050e92 0x88c59a80e506c9) (w 0x25ac60a81570412 0x50c53689910386 0x23bc3f98c570a9e 0x120458c88e51726)) (q (w 0x2c2c53583fd01be 0x19a40e880970a6a 0x1d2400d87731542 0x55e0608a13000a) (w 0x59e104843f0445 0x1e1c0bc8eaf1155 0x11ec53a868f16a6 0x59c6108f770c1a))) (q (q (w 0x68475087230e5e 0x37c2408b1902ae 0x25c29a8b0b14d6 0x50c4dd866903a2) (w 0x23bc550854f07fa 0x6c3b988e71566 0x143a480c11426 0x2d84712899681bf)) (q (w 0x7fc18e41579586 0x29c40ab8a6b02cf 0x6c3b988e501be 0x30450983fd0e92) (w 0x1ff200dcaa1000a 0x23bc62b8f1d0682 0x143407f87490ee6 0x264482c8107000a)))) (q (q (q (w 0x55206fcaa1024e 0x12b42588a710916 0x2a8482c847b0306 0x284c00d80df0c72) (w 0xebc1b7401b8182 0x26440e48fdd0352 0x49c2db91410062 0x20c44fa810720b2)) (q (w 0x12b404b85351616 0x393424585290a46 0x1431c8647163a 0x37e00d80c11426) (w 0xff40c690d30705 0x1fe20aac8ef18ae 0x2c2c2b185350a02 0x2d942578155020e))) (q (q (w 0x16520aac48b000a 0x5840838f1d0346 0xc34346843b037e 0x55422b865f14e2) (w 0x21a43a383fd14da 0x239c45288ef18ae 0x30450980df1356 0x5c002801b14d2)) (q (w 0xdbc0df915282ab 0x5de07f822102c6 0x416070901f0209 0x3445ad811121b9) (w 0x41c082815b037e 0xd0c7cd804105aa 0x1d1c1fe8a6d147a 0x23bc3f98c5711da))))) (q (q (q (q (w 0x284c4d588e51726 0x1400d8a690182 0x188c2db8fe482f3 0x29ac0bc8177047a) (w 0xff4001801702aa 0x284c06f89ab0e8e 0x1400d8a690182 0xb041eb87ba82ab)) (q (w 0x1d841bb822f0532 0xebc4938a7503ca 0x2d6c0c28745078a 0xd4c0ad81bf05be) (w 0x21a43a388ab01ee 0x55482c833911de 0x26ac4728ac307fa 0x29a40608a1301be))) (q (q (w 0x2b620bbc0050036 0x2f6439d823500ae 0x8ec3b589f5092e 0x249c0f281ad14d6) (w 0x43bc1d98873061a 0xfe449c843b0e8a 0x29b40df82df16b6 0x21a42a7874707fa)) (q (w 0x2b0c5c988ef18ae 0x284c06f89ab11ca 0x1400d8a690182 0x15e01b815520b2) (w 0x373c535865f015d 0x16dc7f28235047a 0x249c5a985631cee 0x56c07e896f0e8a)))) (q (q (q (w 0x26ec0bb88dd00ae 0x26ac477886907fa 0x29a40608a1301be 0x55482c80050036) (w 0x23bc3f9886905f2 0x6c53480df1356 0x2b6202bc15520b2 0x1dac4fa849709be)) (q (w 0x26442828562815f 0x2bc535815714e2 0x23bc62b8c27046a 0x6c53489ab11ca) (w 0xff40aa905901be 0x123400280c11426 0x1ecc14787d8815f 0x16bc5a98e77034e))) (q (q (w 0x29d44b78c0f0ff2 0x56c07084bf05c6 0x2bc0d082af01a2 0x1dc421589bb0016) (w 0x26ac47787f307fa 0x1400d8a6901be 0xd0c02b815520b2 0x1e42005c0c11426)) (q (w 0x37d4123817901e6 0x6fc5ad843b0762 0x40bc005810502b6 0x29b41a18c270082) (w 0x315c434874707fa 0x239456188ef0fe6 0x30450980df1356 0x4164002801b14d2)))))) (q (q (q (q (q (w 0x29aa005c05702aa 0xa3c22b8a7102ae 0x57c07b8b531cee 0x55482c80570016) (w 0x26ec06f89ab11ca 0x140608a1307fa 0x17e2005c01b14d2 0xb5c2e2869b09aa)) (q (w 0xe0c14e871d0692 0x315c4528ab31e3a 0x23bc473855710d2 0xff44d58d3f0536) (w 0x2a8200dc7870e8e 0x884592400b8016 0xd0c09781ab01fe 0x264442c811d0246))) (q (q (w 0x2a8c3c38cf70aa2 0x141fe8a73121e 0x21c41df8be48083 0x28f452c857f1402) (w 0x29cc0a1800514da 0x6fc63c901680af 0x15c67b804102c2 0x243c5518b0f09fa)) (q (w 0x2abc62b8ab310be 0x141fe800b109e 0x25bc1e284f880af 0x5840df8adf01fa) (w 0x29d43a6800502be 0x29c431c87810f9a 0x29cc02e8a6b0c76 0x27409740af8016)))) (q (q (q (w 0x10d426483af00a6 0x1c0c110886900a7 0xa34058804105ea 0x1d74500823514b2) (w 0x2bc0838f9b0706 0x17b400283fd00ae 0x1e043e68a750e9a 0x18ec53886390c7e)) (q (w 0x2c539805d14d6 0xc7c0188c94815f 0x283c52c89910932 0x26ec09681250252) (w 0x29cc19a83bf00ba 0x41d2060c0050016 0xfcc1288bdf203e 0xe441c980d1837e))) (q (q (w 0xefc060815f02c2 0x1da459f83350e56 0x29d43a680af1426 0x18fc53887810f9a) (w 0x17453580050c76 0x2be31c800b14e6 0xc7c43084bb202d 0x6fc00283fd086e)) (q (w 0xf1407e896e81bf 0x1d9c52c80df077e 0x143bf815f02c2 0x29a479a8a130eb6) (w 0x2c5398639015e 0x213c30c8d7481e7 0xd0c3a88f9b0406 0x1ff2082c787000a))))) (q (q (q (q (w 0x136c2e2411d81fe 0xc0405082f7176e 0x3a14135823d14f2 0x272c0df8223075e) (w 0x1ccc1fe816306ea 0x48c1ae89908143 0x33c07e812f12de 0x2964082811d0142)) (q (w 0x41c3bf87330ece 0x145368a3d01e6 0x284c3ad805d14d6 0x18e40578a691e6a) (w 0x29c2050c00b14e6 0x15f476e833f0c86 0x2bc53480a114ea 0x2c539805d14d6))) (q (q (w 0xff40778a008143 0x19b479a8a130afa 0x29ac53886bd000a 0x25dc21d40af80ba) (w 0x217c0df887905be 0x4b40878c510afe 0x29ac0a18a6d0a9e 0x14538830d00ba)) (q (w 0x2d54509857d14e6 0x1453880af14d2 0x2c539805d14d6 0x15f2057ca750142) (w 0x29d405786731d5a 0x9da057c00b14e6 0x1d9c2be40cf9046 0x1d6405784490efe)))) (q (q (q (w 0x2be0058a7314ea 0x1f5c079c4490f01 0x10ac3cc86df020b 0xbd4146411d800a) (w 0x8940974123846a 0xa340428fed19ce 0x2d411882f5037e 0x4961fe87870686)) (q (w 0x88c04286fb0c19 0x1745358a3d024a 0x2cfc5098781000a 0x29c4216877f0e5e) (w 0x2c53980af023a 0x37c1e2896e824b 0x140af816101fa 0x88402940df815e))) (q (q (w 0xa3405882f50e06 0x1041c18869046a 0xff43c080df020e 0x15c3bf876714b2) (w 0x284c02e8a6b0bda 0x29a43a68005167e 0x474538842d024a 0x1060058a73015e)) (q (w 0x154c0af80e11e9d 0xefc1a18f9b020e 0x17b43a680570082 0x1d9c52c812514d2) (w 0x29ac59f877f1426 0x10b43c3800500ba 0x29cc057811d14e2 0x48c1be40418016))))))))) (q (q (q (q (q (q (q (q (w 0xff41a180b500ae 0x29c42168005147a 0x1d743a180af023a 0x1043ad8a690bda) (w 0x2c539805d14d6 0x57c068816080a7 0x284c06083931916 0x1d0c3ae83bf00a6)) (q (w 0x10b402087230e56 0x29cc002811d14e2 0x98a020c0af0016 0xe4c1738cb300aa) (w 0x1740608c8b02be 0x3cd43b48041015e 0x2c5398b3f0e56 0x1d6c3eb8b4a80a7))) (q (q (w 0x19cc53840578cce 0x14c02b8a691e3e 0x2c53980050856 0x14e02080af0f32) (w 0x14c2fa8f030669 0x29cc002842b0ed2 0x14e05787990016 0x3f40df84f912dd)) (q (w 0x284c002815f02c2 0x15e057874f00a6 0x16a40df80a312dd 0x2acc42f8bd1086e) (w 0x41c1c1884f155e 0x8f400283fd00ae 0x17453580531426 0x1d3c0058a730082)))) (q (q (q (w 0x32b416f4057815e 0x3f40af8163020e 0x8f400283fd12de 0x17453580531426) (w 0x28e0058a730082 0x2bc05183c500ad 0x136c1f54057800a 0x413c42f8eaf053a)) (q (w 0x2b2c5578901121e 0xe2c00c862b17fa 0x15c1df87510686 0x8f42e486c90d7a) (w 0x1040298a1307fa 0x28f405080af0f0e 0x174535800514da 0x12b2005c00b14e6))) (q (q (w 0x189c2408e770066 0x1061468085046a 0xdba029c4451e69 0x29e202bc0ff0442) (w 0x144b781cf078a 0x43c1f98b1e8143 0x18e400a81390eda 0xc344c8857d066a)) (q (w 0x1f5c5348a71052e 0x3b8c31c84490ce6 0x28f43b483350d0a 0x17453580050856) (w 0x2be1868e848147 0x2c060c6c114b1 0x19cc5d28a7081a3 0x1dfc02e8a6b0892))))) (q (q (q (q (w 0xff43ae8ee314d2 0x2c4a580a31426 0x37e0688767000a 0x249c04b81e11445) (w 0x29c417a830b0ce6 0x145aa863f0542 0x25a08ec05d14d6 0x190c150412383a2)) (q (w 0x19b40918a71061a 0x2644750811d14d2 0x41c0a581490216 0x174535800501be) (w 0x6ac4a580a31426 0x37e00580d10ece 0x17453585a90141 0x52c15040a192de))) (q (q (w 0x29c4057830d0c86 0x73c0508a751dba 0x3443b381ab01be 0x29ac0518a1307fa) (w 0x2c4a5800500ba 0x2be005894b011a 0xff4005816d1295 0x3460578343000a)) (q (w 0x37e11a82090089 0x315c3f98c2718e2 0x2de4224890f05ea 0xd0c1fe82a916c2) (w 0x14dc5a9410b8d7a 0x41c00b825f0aca 0x3e6c0848ea91322 0x29b44dd8a3d1d46)))) (q (q (q (w 0x141fe800b1296 0x29ac3b380af0686 0xc34224410980ba 0x2abc42f82d90efe) (w 0x200408585b70212 0x29d43ac8edd14e2 0x3441df83bb0762 0xd0c002800b1296)) (q (w 0x1745358767015e 0x23c53440d194e6 0x99c5d482eb0c76 0x29ac1bd8005046a) (w 0x1a24191840a8213 0x1b640478a690c76 0x8240848045062e 0xd9c1b48dd50862))) (q (q (w 0x2d8438787150b6e 0x29c435e84ef1572 0x243c25f8a751dba 0x2da445a88d310be) (w 0x213c4298aaf18ae 0x73c0308abd0892 0x5240a681c700e6 0x29cc02e8a6b01a2)) (q (w 0x153c005894b14da 0x2bc1a1800507fa 0x186005894b0af6 0x29a2047c00b174d) (w 0x29c43eb803d03ee 0x142158a6d147a 0x29d43a8800b1296 0xf602e8a6b015e)))))) (q (q (q (q (q (w 0x14a44548d250961 0x9641b18927108e 0x3b400282110c7e 0x346005894b015e) (w 0x2141258033031d 0xb1c6724109851a 0x12045c98ab315b6 0x1a6c34e885f10c2)) (q (w 0x30fc21e84af0732 0x1e1c17a8703090a 0x12047d5410b877e 0x8242568363023b) (w 0xa340428109046a 0x42e2f683bf0216 0xc1c5e886c72111 0x240402083271c26))) (q (q (w 0x1fcc5c98ac310c2 0x8241b1884116d2 0x14a43818927010a 0x252c0768a6d147a) (w 0x29a406885ed0016 0x2bc00283bf0ea2 0x10f42fb81f2824b 0x12c408482f5187e)) (q (w 0x3443c0810b024a 0x1e1c4dd8a3d14d2 0x29ac3a88005077e 0x252c05780ed00ba) (w 0x1dbc01e86730016 0x23c53980611426 0x23c5398ee314ea 0xf60308a130ede)))) (q (q (q (w 0x2c4a58edd0119 0x158c09c89908213 0x12ac2248501052e 0x28f471587f9095a) (w 0x2c4a580051376 0x29ac31d80611426 0x4e45c1410b80ba 0x3fac21d899107e6)) (q (w 0x236446688691726 0x149449383110dda 0x18ec35e80050a1e 0x29ac2f6810914e2) (w 0xf42bd8a7300ba 0x2c4a580611426 0x242c820412594d2 0x264411a88b50272))) (q (q (w 0xa5c186827b19f6 0x12c425584490902 0x2bc0028a3d024a 0x174535863b0d7a) (w 0x184509857b14e6 0x29c4534800b1296 0x33ea092c03d0212 0x1204094ce111fb6)) (q (w 0x52625884ab0892 0x143c70888d11f51 0x42c1d483410292 0x2bc0768005024a) (w 0x29ac31d86bd0be2 0x4245388a6900ba 0x15ec53987590aba 0x1dbc005894b007a))))) (q (q (q (q (w 0x400a085c0611426 0x35c47f088ad0ae2 0xc3413d810b08de 0x1af431d813f0aba) (w 0x29cc02e875914d6 0x28f4534857b01da 0x252c00280af14da 0x184509876f0016)) (q (w 0x42e01e810914e2 0x319c0d78ea12289 0x4963b7847708f6 0xfcc4c885b70809) (w 0x2b0c4cb8feb13e6 0x236446688691726 0x12c4240850f1f52 0x284c005894b095a))) (q (q (w 0x190c002830d00c2 0x55c42f41498d7a 0x26442018feb0297 0x52423d812518ce) (w 0x1574535830d0c86 0x144dd805d0cda 0x284c3b7800b1296 0x1d7c0848a7100c2)) (q (w 0x252c046803d0216 0xfd4534403d8016 0x10ac53a87d703ee 0x29c402e8a6b000a) (w 0x2da42178156811b 0x8fc13c88251046 0xc3435e827b0422 0x19b40a441098c86)))) (q (q (q (w 0x15740848a69024a 0x28f4538808d0eb2 0x1dbc0578a6d1376 0x71c4a5814d029e) (w 0x1401e828b0016 0x17453580611426 0xcc2084c08f14e6 0xefc3a88a2301a2)) (q (w 0x48c53a809714d2 0x29ac0848edd0ce6 0x3a840478a7300ba 0x71c03981cf0516) (w 0x284c3b7803d037e 0x2bc005800500c2 0x3d72005c00b0182 0xd0c1fe8bc1028e))) (q (q (w 0x29d476e8a70807b 0x2de41df86bd00c3 0x3b43ab83f315fa 0x16dc02480a308ca) (w 0x1cc02e8a6b1cba 0x29cc3b385670e7e 0xc2c02580470af6 0x252c038806b124e)) (q (w 0x217a023c0050016 0x284c11e82d90fea 0x249c039830b008e 0x174038806b14d6) (w 0x144a5857b14e6 0x1bc0058e5d0b6e 0x437c03040478016 0x159450085b7016a))))))) (q (q (q (q (q (q (w 0x416451e87671dca 0x20c03f89270616 0x23740ff8a6b0a6e 0xff4023800b00f2) (w 0x36247e0404b800a 0x12c53987490c8a 0x1fc493830b00b2 0x7fc53580050106)) (q (w 0x11c005807911ba 0x18617382628097 0x1c68a6806b8722 0x12c509876f06ae) (w 0x1e446e905903fe 0x12e023800b0106 0x1c61ab813300e1 0x23e81381b30419))) (q (q (w 0x1d9c023807111b9 0x252c2bd8a7300ba 0x4a453440718096 0x25e1a0873d1822) (w 0x2be3218a03019d 0x159c7728481012d 0x2bc11a84650e7e 0x264409c81af011a)) (q (w 0x1af45bc83f30806 0x29ac3b3805914e2 0x29cc05180ed00ba 0x249c18580730af6) (w 0x12c4a5807100ea 0x2362db80050016 0x1a3c108860f14d1 0x29d41df80dd04b2)))) (q (q (q (w 0x29cc0518edd0ce6 0x1cc01380250af6 0x1c403a89270616 0x14005804b1296) (w 0x1f5c0fb8062812f 0x29cc02e842b14ea 0x249c18587570af6 0x4452031ca71000a)) (q (w 0x19b4308860f1432 0x2da407140af8eb2 0x4fc13c8d8f104a 0x29a410883d504f6) (w 0x1af43218063015e 0xc2c04b8a71011a 0x9c03a892700e6 0x1d5c0388017004a))) (q (q (w 0x1645368a3d0146 0x17453587670016 0x252c002857b14e6 0x12f413b40278096) (w 0x390a031c30d0c86 0x1b1c559883310f6 0x218408683490d92 0xb646578bef1646)) (q (w 0x4bc00b807500e6 0x28f42a080b5106a 0x2843c3804714da 0x29c476e8a750e9e) (w 0x284c1fe823d00c6 0x16402e8a6b004e 0x15ec53980050016 0x2c3a038c04b1296))))) (q (q (q (q (w 0x2acc487879d0dea 0x139c4278c570a8e 0x19cc4c881c718ee 0xff411e806314e2) (w 0x2c02c805d14d6 0x252c2bd8a73000a 0x2ff2046c74f0f0e 0x20d42b283430b6e)) (q (w 0x237429b808d0262 0xc2c49380750a52 0x1e1c050807105ea 0x18c5388edd14ea) (w 0x9c50983fd047a 0x11c0058059000a 0x29cc02e8a6b0ece 0x9e025894b0af6))) (q (q (w 0xd5c2db881f0721 0xf45098133103a 0x1cc023807b11ba 0x3b4002800b0102) (w 0x1d9c01381ab0eae 0x12c4a5857b14e6 0x11e3ac855c807b 0x6ac01e83bf14ea)) (q (w 0x15ec5398767004e 0x9e002804b1296 0x3f440c403d952e 0x2d44c8896f202e) (w 0x284c1858da708da 0x1e425388dd124e 0x1451e806f00fe 0x1745358a590016)))) (q (q (q (w 0x252c0138aa114e6 0x29d2025ca69007a 0x12e013804b0afa 0xe4a031c0270af9) (w 0x237408f835700d6 0x1da402e806f00f2 0x4dc01e894b0016 0x192c00d406b804e)) (q (w 0x156473c88228037 0x18fc72382770aaa 0x1fc493406f847a 0x174535806f0616) (w 0x1ac509801b14e6 0x252c025806314ea 0x145368a3d007a 0x9c52c800b00b2))) (q (q (w 0xf601380c08037 0x6c005c0830015 0x4204058401b807a 0x30ac146403d810a) (w 0x23ca025c38d0726 0xedc74440638446 0x12e02580b080d7 0x1be20086c9161d)) (q (w 0x1c6321823d1751 0x1d4434e82150bf5 0x1d441e3869d19a2 0x2362f7819680eb) (w 0x2ed204bc4ff221d 0x92c16440a1865e 0x212051c3dd123a 0x93402482a70436)))))) (q (q (q (q (q (w 0x114c0f384288093 0x81a057c3e508b6 0x257432a86a5218e 0x1134111860e816b) (w 0x12602482868183 0x4ba067c3c90675 0x37603680d180ee 0x42615d82c10109)) (q (w 0x42e08f80f70fd9 0x436128813b1419 0xc6402480d10109 0x113407e89d502a2) (w 0x34611187630a3e 0x4ba08fc0a90011 0x1e0088007001a 0x4252006c1ed17cd))) (q (q (w 0xae414240118622 0x15401e41238712 0x11ec0be40558162 0x122c22b808308b2) (w 0x133a092cb0104aa 0x40243d4412996ca 0x4ce0f58e968263 0x200a09bc65d0f75)) (q (w 0x4b41ca413b88de 0xe40a28000828f 0xe600e894c8003 0x28aa0a2c3b71bc9) (w 0x14a48aa40398072 0x5361df862a8293 0x329a049c0930459 0x1f44050414f877e)))) (q (q (q (w 0x288c08f80c48143 0x148400440c583c2 0x47e1988a23018a 0x44e5108113123d) (w 0x220a8c139126d 0x6d42e881910a72 0xfbc20f80a715ae 0x303c0f0813907b6)) (q (w 0x17440dd40a7800e 0x4e429080a9041a 0x359a054c00703c2 0x5562df85df036e) (w 0x149c09980670d4d 0x43cc40640678122 0x19c004413399ca 0x1c60780a9014e))) (q (q (w 0x19c2d7800880cf 0x3402033cc0f0152 0xda2053c76f025a 0x198a0b6c3670562) (w 0x4b40a84177868a 0x5e63b7804682a3 0x5f684c90690021 0x60e0bc84a312ad)) (q (w 0x60a0c6ce170489 0x49c0b041838af2 0x254c098418f83be 0x20ec7fd84c48263) (w 0x65e39487ba8323 0xdb20cdc767008d 0x20ec3478b570d86 0x2f041d784210f72))))) (q (q (q (q (w 0x16442a385e50bb6 0x2a442ce85930eae 0xacc79341a387fa 0x1a048a189f70353) (w 0x734498899b181e 0x255c3ec81a303b6 0x10ac2bc819b143e 0x2a620d1c18306b6)) (q (w 0xb0a0d1c1a30336 0xff401f84371652 0x6be2168eac835b 0x2de448782cd07bd) (w 0xff42df86cb0f92 0x90405f881a8367 0x2fe1a18ce51d4e 0x266c03e8c0f023d))) (q (q (w 0x6fc0ed81cd1262 0x6742c68560823f 0x32cc729802d0a6a 0x49472684671cee) (w 0x20c147876b0916 0x309c06f8368833b 0x6d617a8c570fe6 0x39843e48b79121e)) (q (w 0x2a2467280bf2022 0x5dc1d783bb033a 0xd0c5288a911782 0x151c041828f07fa) (w 0x1d5c2bc8957023e 0x164c2ce81a3035e 0x68c0d78a1f0b22 0x67639c827c817f)))) (q (q (q (w 0x47e0ec811f12ad 0xbf466d80c51261 0x3166078e5305ea 0x309a05fc183017d) (w 0x315c45285ff01be 0x243c48382f50bda 0x1f245bc86530d42 0x3fec67288bf118a)) (q (w 0x176c5e081770776 0x164c3ab85470a8a 0x294454886390b3a 0x37e04183fd0dbe) (w 0x5de3ab81ad1781 0x37c0d1c57912ad 0x2a447fd88bf0ca2 0x37e2a781770dbe))) (q (q (w 0x217c4cd80c50875 0x3a9c3d68aaf0b86 0x6cc41d88bd0ca2 0x287c1a183fd01be) (w 0x2a442ce85930f32 0x2fc08f86df14a2 0x6446b340c58306 0xd0c2ce85930eae)) (q (w 0x2de42a381b481bf 0x39845ab86c3121e 0x164c3ab9011101a 0xeec1fe83430b3a) (w 0x1774375411f8762 0x1b1421d8b7910ca 0x20c347811f05fe 0x15e41d789570f72)))))))) (q (q (q (q (w 0x2a442c883fd02ee 0x60c50f411f94a2 0x10ac2a787d9023e 0x31454c80bf0c72) (w 0x303c3408128823f 0x255c4cd82f3014a 0x7640e68cdb1262 0x18e4062811f03b6)) (q (w 0x253a062c007017e 0x18e43bf411f8af2 0x2fc06287590ece 0x3162d0897a817f) (w 0x2a7205fc19b017e 0x63a094c0bf0b3e 0x24cc4ac899d0102 0x2060ed81d9039a))) (q (q (w 0x4120c1c57912b1 0x64609480bf0856 0x409c15383550721 0x2e841ac41ad800e) (w 0x107481385230d5e 0x3a841c88009083e 0x1ca439585671e96 0x1d9c02e855d0272)) (q (w 0x293a0d7c007085a 0x2424459804105ea 0xeec1d88ce52272 0x16742f6899d007e) (w 0x1274540818f0b26 0x15e44ac826d0106 0x10b42cf8a551516 0x2fc094805d0322)))) (w 0x83 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17614015387373118663026591624717213700),(2,786496),(3,163),(4,14631420108),(5,10268442664),(6,869281050014056581),(7,3434459052926356048874098329712725972570243076),(8,111225344864159682557124625),(9,185592989274413466745636911236824213318702941799252000),(10,100609676443681),(12,35062649252999981638787113),(13,96),(14,12953264180),(15,7261984144513478249273217291558953),(16,66497856775238581711192197),(19,1761376),(26,16711688345),(28,1026875694917255192),(29,69122147955574957693191731052022145056),(30,70126183859667699789512744),(31,436884902009806879),(32,64984190459764303940984872),(34,8560081975006121230376),(35,139104933036072),(36,574460399773021121163970379816),(37,74357498019799896817729576),(38,571997214042831181119618457640),(39,117658012811350),(40,14362550358),(41,136904567087144),(42,70126183936238790938525736),(43,846760851511083048),(46,2040039),(48,1035932928863944745),(49,1031424929914322984),(51,626470505591958398355360653457),(52,16644243480),(53,11363757363134139375636),(54,84121834545192),(55,1720443784045010991),(56,4169428067157797150761),(57,83572547919905),(58,37783433336941040000999469),(59,84121834528808),(61,9195003944),(62,84122371432488),(64,623986765355472083696568565793),(65,10268778536),(66,1044931881580167208),(70,1139543212379906244),(71,40047516865402994296574522918041788561),(73,4787193422950786347113301072584745),(74,72845898136035275568423069),(75,9445818463005751959728),(76,74356870853012241870020660),(77,477902587829124472164515381380),(78,1098981673440272436),(79,389300641935232441916208542080267184160785),(80,9335137974920638832680),(81,74356059200793091890380840),(82,64987105338097116107686033),(83,7932969247040450429081),(84,72845713664078841734471825),(85,4827723574395753611402740665286790),(86,549707643026093256057979797638),(87,77380587377132359667523737),(88,1044926384022028328),(89,77380587539282836839481501),(90,77380587593332083373121698),(94,98531623699649384388550662),(96,8892393618947298459688),(97,72845455265533977341075596),(98,1116978477548707933),(100,37783433323410446352719904),(101,4612194981814492127285),(102,1040449723704746024),(103,1387177408398270493),(104,72846229970236628315570216),(106,127008962437172),(107,100065759469622),(108,4058747622507218919465),(109,67103315818233075869073553),(110,84122438541352),(111,1260136399559330591529116920413692162616852500),(113,11363716796101333032979),(115,279807395833728110513388732462),(116,85772107948053),(117,31133566376633007601950745),(119,33249297426074484062199849),(121,17181909032),(123,84122639949876),(124,86321663205428),(126,86321931657268),(127,84122639835188),(128,77380587606838482665177246),(129,85772108734599),(130,1135044011402723368),(132,1067480666646577192),(133,74357940782199408543555636),(134,968374534258720808),(135,124829523799403360160645223),(137,544748629277131551285159837712),(139,208915598319645),(140,9150553418602596302968),(141,72543777307527023460221064),(142,11400984111059867287590),(143,126454038577249),(145,472950223504239066627131375656),(146,1040457422433624104),(151,9798992004),(152,33615920458638984860151399100037940612634407026734),(153,519969071015459071414569056472053036974111),(154,707149264204210309),(155,626473226745220435059404144797),(157,8855477605105967243333),(158,16710942816),(159,34156213151735781605679149),(160,5192905997880423038980255173238946),(162,14020088509750529450037),(163,9076766462650870865972),(164,8892375605649576501393),(165,97024229799627759870074942),(166,1072093857232939668389298085929),(167,864776898751209525),(168,968374535332282392),(170,6490633545776819462181214918975529),(171,124829523650764230888316990),(179,1080990919531618457),(182,419248481433552829839967437467157872738324),(184,5192903521998979386630355381641373),(185,4888635183644796048922745444040744),(187,29319624258402400348839968),(188,1139547609352298536),(189,990912328974688415),(190,34156213156237182209867793),(191,237501021904958),(192,136903626883168),(193,138548666663009),(196,37783101291040263431970857),(198,500914421603254813851176703639395326296103),(199,968361341596409992),(201,2535581007550171806211996372992020),(202,37782510891624570758094877),(203,9335178530961013498044),(205,139104932782120),(206,1139540462862303411),(209,136349643374689),(210,106113543643271),(211,130305886830728),(212,614080222800575630798943821944),(213,136905706864680),(214,9076622338665963839638),(215,9187564034427335204904),(219,123624471449220305413021728),(220,8191345248066774179987),(224,386578382959305066761281567924922548912145),(231,85772108046369),(232,132506520756360),(244,4462645154196358469107155039518856),(247,58336316171197484811165727),(251,140754200477925),(252,968361341596410004),(253,34155954870293303415611409),(254,614090199131996715687700930599),(255,127008022667411),(256,9445872497402972512308),(258,7932969232745121357944),(259,1139543212245393596),(261,37783433282871452972195881),(265,13134550210374361489413),(267,3837377684773578096645),(268,87421443301508),(270,11806564778301374930975),(271,125905692565544),(272,90718635196456),(273,125905154768936),(275,95118829854772),(276,125905692565556),(277,125905155432500),(278,774709854475821097),(279,1026915284114505769),(281,1026915284114505781),(283,609139345632403028643608248470),(292,27041058653990799869635227655073473096724599087140),(293,100617059360808),(296,100616522227752),(297,127005875298344),(298,127004801294376),(299,37783211921950815801483293),(301,9076766458802043297844),(302,72544072541014339292790897),(304,37480722248666069948809260),(305,1035923583015108649),(306,1035927981061619753),(307,1035927981531652230),(310,16711983319),(312,1035913683047718933),(317,33249260523574189116170278),(319,4990049712076604849407683971981462),(320,118208238657671),(321,309520072839546484621811777613),(322,792724804889280552),(323,1044931881714614312),(324,1080969475564634153),(326,1044931881714384936),(327,16175145000),(329,307041168638452088749129302044),(335,4103505915361082502196378114310708401317216300),(337,119860929085644),(339,102266259734690),(341,96725429056282854917668884),(345,923325345322639495),(346,1445707161794961430),(347,7785350241959946649652),(348,105016045478050),(350,4501514517374651056198),(351,40546241087151246336802813209815195689),(354,8855477608954727702660),(360,8855405533766356074548),(361,5132053817308941951305837886832797),(362,1052357243690878499665100554287),(365,886461786031288140784654999584),(366,210013230948383),(368,9445818463007429484711),(370,2292169807269766153997007519555616),(372,1099010815733571789),(385,1139543212245418148),(388,337598160240456108096618418456679854546975),(393,277330607695589446404865884176),(395,97318524297256),(396,132503030849576),(397,2292167330180651074158434042773535),(398,1080990919531618450),(402,132503030833192),(405,999917327528419481),(406,106114751537192),(407,132504104607784),(409,106115556941876),(410,136904768413748),(411,68626385287509873659948683947267604530),(413,1387141674270367773),(414,604184865318429929678664278057),(415,136904567349288),(422,72542301369822399038914584),(423,12282388532),(424,12550823988),(429,1491011),(432,9076667379610174193814),(433,1387141674136010772),(439,103365100077108),(440,1098981675118133300),(441,1098981675118002228),(443,9002857882567748780084),(444,15237519568823499866150),(448,1099010815599329485),(453,11437445230550093045801),(459,2535581006945672002919285763260482),(461,71946980553112359830469520481849671702),(465,14362001433),(466,16644751446),(467,75262384500003906132295782),(469,131951194325124),(476,4638725161255366285845016373467896381522116639),(486,11363649248705133256724),(487,307041168527758110209454997532),(488,519992851986641166471959576723),(489,11806353092075787198481),(490,3726535069304258691113),(492,139100906020916),(496,93997819861729392307134505),(497,999917325447798855),(500,108210888641608759284252750),(502,139100905775156),(504,210014103363639),(511,3568263527607189246879915393821370851401130001),(514,7261652348471514111895649307656295),(521,2535603290470878943056944557228052),(522,869299742987010207),(524,869299743725125656),(525,968380033428299912),(528,1000289707808124493122297569312),(529,105565935550622),(530,1787965339506745350),(531,1031427681042202664),(537,279805582186631672750512930848),(543,1072082068324585489291119149080),(545,136349643186200),(548,16712015912),(549,596757225119516543542083625001),(550,132506789388328),(552,1121499673254854708),(554,15638241320),(555,15638257704),(556,1044943978355695656),(558,548888),(559,8276134276314787336632057165553712),(560,8892375605649576943782),(561,6161721484008510701630),(565,1121464484453072960),(570,707149264137011332),(574,136896043286552),(575,125358017388676),(578,1085469776657268776),(580,7464520991307166001646817167876120),(583,76473450452714096868393024),(584,539806844529100956085009957009),(585,999917328669024391),(586,15790921891034786676806),(590,138548934877277),(593,74961333740303757679198248),(595,16711983287),(602,15053020595190753755202),(604,106389641527147772424486943),(608,14832754844),(609,16711860310),(612,1085481872694386728),(614,309519165886922851918858076226),(616,7932924198398383562902),(619,6612367622315985079301582841561094),(622,968380035038945433),(624,16107372656),(625,7564052382712138514580),(628,77380587620358628872519732),(629,968378385771323432),(630,130857387729111),(635,125354526933089),(641,594281042551281521390485946501),(643,968380033428299924),(645,8486502191232848289833),(653,277330608654923736974124138512),(655,1098968479300739124),(661,1108007568553533587),(663,1098981675117879348),(665,69521425950584441463431209),(685,309520072249169588576273735704),(686,136905708437544),(689,122060220711062),(698,140754200338647),(706,126035018123768025208995866),(714,767554863178799545422083964932),(725,9445818460808271995045),(729,16913244316),(730,77380144848956866029813934),(733,1720442134777831503),(734,9335178535360133824573),(740,36876296250373396387782697),(745,74961333636718765817135156),(768,881448370989410184922258546724),(775,1062977070777794724),(784,7181353014),(786,108202919607636518030991401),(788,9076883578784258318534),(792,13208364209366676987945),(807,8892375605099149762725),(813,578543496755433437528938230199043586555935),(831,37480722248663321169739820),(832,118211392823449),(833,134705074331846),(835,210014103412795),(849,9335137974922853499040),(851,7563894739682481840262),(854,968387732492722311),(857,1387144423049437213),(859,1080994217999302828),(870,250083535267882063511752671273),(871,7464808182514804135206361469042733),(873,100615985504401),(874,9187527987483609169974),(875,131957436235982),(878,131407076245678),(881,4169428086951623770150),(882,1639378441399312433),(892,72846340961487382174638257),(901,1121499673590276148),(928,1139543211641413805),(942,16712114228),(944,16980549684),(945,16443547700),(955,134698496884788),(968,11363649242107861958661),(975,1098981675453677620),(979,1139511321575858228),(982,3800452653286959759407),(985,77380587570808036982833302),(1005,11806208975238309740589),(1006,3481897),(1007,212945635140021792123253735428),(1008,1787965337157812228),(1009,1153027620096827559),(1011,1823994134176776196),(1013,1139514621251829812),(1014,74357940782199408342237236),(1015,1107986125392363572),(1016,3514653),(1017,3547445),(1021,3252489),(1023,11806353092076257017881),(1029,19275672069133640936976286897315938316),(1030,262470492037476332793191841836),(1031,3547421),(1032,3383583),(1033,1031424930250530868),(1035,3318049),(1037,549495783079452719),(1038,122060220588179),(1040,3252519),(1043,3449129),(1045,124807187562548),(1046,124805576818740),(1047,1769972931565568044),(1049,1783483730447679532),(1050,968361341596360756),(1051,1819512527466643500),(1052,1842030525603495980),(1053,14942340130748496445506),(1054,886396201694690895436865437737),(1058,1139543210634780829),(1062,34155880939180379420876841),(1070,9445602249538486280244),(1076,3547457),(1078,1121500773101920308),(1081,3318087),(1083,87971198967860),(1090,9002898420460879396916),(1091,3514709),(1095,4169428084750654242847),(1102,3514721),(1106,3416421),(1108,3481957),(1109,968358592548855860),(1113,3449191),(1114,3481959),(1120,1720443784716410974),(1121,1031422181739896884),(1123,1441205211434975263),(1125,262470492332633250670230126598),(1129,3481969),(1137,140754200223796),(1141,73752887513514847591628852),(1151,16711688304),(1153,139104932602039),(1154,8458398706495535807934369781587988),(1162,725163654659670032),(1169,107598382910851808959569961),(1180,1441187618040913952),(1183,139101174472756),(1186,85771907293237),(1187,2109620683221846651329439890481184),(1193,13577312605488242360365),(1198,9335137994714264248482),(1199,4169428084750654185503),(1201,1139511321576022068),(1215,9076897063189559279668),(1216,4612194981816908365865),(1218,8412440463473493442590),(1239,1134992872366907445),(1244,13208377720165559099433),(1246,968382783818088601),(1248,1711436584387518493),(1254,1135044011805802688),(1256,9445818463006825767088),(1262,1139500876215558196),(1271,139098758209588),(1274,1040449725516685447),(1275,1117012568181407864),(1276,131951596798049),(1277,1044961022799028276),(1278,87971601784967),(1280,136904768675892),(1281,15237519568823500128294),(1283,108202919603130169624551471),(1286,968374536339898420),(1298,9150409303414520447096),(1309,4612194980714644938793),(1312,37782510954689810357551133),(1313,74356280534688833165500468),(1315,1080982118807576628),(1316,138546787024920),(1319,495449289687171103),(1321,1116972980930379896),(1323,4612122919272450531357),(1340,309516143055693821953406476320),(1341,1139543212245663908),(1346,2109625644955272838257960854781960),(1357,1035932929870848134),(1360,1753209),(1363,945888952988765787550468522004),(1365,136352327270425),(1367,3383607),(1368,1720443783642275871),(1369,3416445),(1373,1589822349669490710),(1375,111225344864159680141066285),(1377,3383679),(1379,563001634629001245),(1380,4612122897831369629721),(1383,176478999003198),(1384,450656117465984422183696670744),(1385,124807321936022),(1386,1157562001754161216),(1388,9076766471447970562198),(1395,16107044928),(1398,111225640025578959729721392),(1401,8377402720568368475406257415856166),(1404,3416405),(1405,1049422284114919448),(1409,2629941),(1410,15827743316089871400992),(1412,968380035039117471),(1413,127008023134358),(1414,140754468937974),(1416,1040449725516931225),(1418,122060220342407),(1419,1720442134173589559),(1421,702645111263600673),(1425,4501500985682430394400),(1429,34155954856761063452778527),(1430,34155954888309350722748447),(1432,122060220457095),(1433,105563317608512),(1435,210014103650355),(1439,136905574121655),(1440,9482743479098401587320),(1441,9445872508951536042172),(1442,93091014645392451370721300),(1443,67797767473017683897890858555283095584),(1445,140754200461495),(1449,968383332164452484),(1450,4169428086949677555753),(1451,1720437186572705854),(1452,1121523864993710215),(1454,36574286156377732552065055),(1455,37782510945682611237027871),(1456,1720437186975481918),(1458,127557107761288),(1460,3416373),(1461,1153060607593439420),(1463,1108003719927292039),(1468,4058707070319363227680),(1469,279804976653788186213557207060),(1470,37783212016545651845988432),(1471,1134990675491397656),(1473,7261635009754919340917610303512674),(1476,106113140965521),(1477,1153060607592603709),(1479,72541452842130601743122578),(1481,3383655),(1482,37178527705277053681459238),(1483,520010609654045720836650860347833543065631),(1485,210013029646387),(1487,4058752127206559244326),(1499,3468280652822214918176),(1500,3121461),(1503,11806353092076122857501),(1505,15237519568273140015145),(1509,720660063086346385),(1512,1711436585662906428),(1513,4612208487667383910460),(1514,106389641527148872808505361),(1515,87971199107217),(1516,1396151622304153638),(1520,9445872482559699771552),(1528,1080969473349263401),(1530,29318849450111459647602717),(1543,1139531116677685405),(1544,1139538264443338957),(1548,13134550210372281212969),(1549,11806353092076257116189),(1550,11474383777786751598630),(1551,7932955736241568268441),(1555,1396151622304178214),(1559,4612122897831168360479),(1560,77380144655275139454468253),(1576,1080982120351137945),(1579,3547447),(1587,1080982120351064196),(1589,287233222680611878381157646344),(1593,8117414155484079988869),(1601,819740900598718518),(1602,11437445226701668032534),(1605,1121531010141839510),(1609,87971467567237),(1618,11806353092076122742801),(1621,1085494518219407493),(1623,19647332212727234408218646),(1624,9187523502031695700121),(1625,1044960471164297352),(1627,11843278096073809510436),(1632,1153060608063275196),(1633,1720442135448969310),(1636,37783101322570959992520752),(1638,105565935476894),(1639,104465886683271),(1643,9150553435095270719608),(1650,33551491928950896100589612),(1651,91819959591047),(1654,4612194981816907989030),(1660,287236245327382478658266857508),(1661,1612350795918647366),(1662,13577312604388663361577),(1670,7047444454062500708488),(1671,210021687746685),(1673,87971199107205),(1680,9335137974922383736992),(1685,9445872513900143747260),(1693,720662262310944901),(1694,11363487112520941248532),(1699,9150242661430939549736),(1712,1080943079768596521),(1715,15053020599040051101762),(1716,1157564208629350464),(1720,13134545706772720951337),(1723,1139516821281816738),(1728,77380587570812985120686244),(1733,210013029621815),(1735,2150190453584585897409895756611588),(1740,210013231210558),(1741,123314603042287727034376258),(1742,111225344864159682825822285),(1743,138003139313814),(1744,594282856124500891624589729940),(1745,11806425149670160670752),(1748,7932901679850289528979),(1752,9187446928742395822239),(1754,1117018059497611305),(1755,126034501659974902867107860),(1760,1720435537305067551),(1761,9150589481488032718968),(1762,886440029462144617835840471141),(1771,240188780772685948737334542358),(1773,968361891083747463),(1776,8032775134194596154548934880378912),(1780,1711436585461653596),(1781,74961333834901890245099640),(1797,37480832969660160073408558),(1799,1720497661390233703),(1800,11363649242107862130708),(1804,10957829906074121445417),(1805,279807698323486957053413761044),(1809,7932955736241568268447),(1813,981902929958592674),(1818,257511175503540295367743766536),(1821,968389931113570457),(1823,9335169515514481582200),(1824,9150553435095270621214),(1830,1085494518219407496),(1833,1117025213370474616),(1836,1134993975838253151),(1840,14942340134597927993410),(1841,14610298741271156064322),(1845,1135007168165814326),(1846,11474338740137988890665),(1848,127557107327109),(1849,127008492937366),(1851,1044960471164190852),(1852,1860038327513047062),(1853,999917328065093785),(1854,1085495066833854599),(1856,1044960471835836614),(1857,8412652158497523376263),(1863,122060220588167),(1864,8523395679379461947524),(1870,139104933036225),(1872,1108005919286091926),(1877,13208337187768711651407),(1878,1139547611097530583),(1880,981886983952621719),(1882,106389051217826614702506001),(1886,1720443784716410942),(1888,3984960646211910934569),(1889,9445872513900143747292),(1893,1153054011127603376),(1895,9076622340863711936647),(1896,999917328870596761),(1902,139104932995287),(1903,111225344855152483302383633),(1904,950348592085876873),(1909,14093821435703349223455),(1915,14905446628856040898589),(1917,131956831281231),(1918,9187302805307445731481),(1919,15975335260535250034708),(1924,15975173135895862960145),(1933,896314743211597958),(1935,4612194980714980483113),(1936,4612208471721982025757),(1939,9150292209824074612856),(1940,122610379243678),(1941,11806353092075787296797),(1942,4612208471722451795997),(1945,1071984270166999255),(1955,1396146124611772457),(1957,1108003719927685270),(1958,716156463458975889),(1961,139104932782273),(1965,1945623766286172220),(1970,1121528813736091831),(1973,11806353092075787255839),(1975,232751467765222564116929134614),(1976,139104933036264),(1979,9335137996365948010660),(1989,15385134050509878386741),(2004,111225344864159681416273961),(2007,1396198901773951026),(2008,725165861937610782),(2011,14966956190),(2013,1387144422915194909),(2021,9335137998564367016093),(2026,14020088513049064284205),(2029,2941237),(2031,3800484172986658979881),(2038,87971199082632),(2040,107598678058756990325727277),(2043,968378385771577497),(2044,999917327058518166),(2045,15089914069593136472110),(2046,76473450290564167573430425),(2048,1044949476048052369),(2055,107598678076772488547999780),(2059,725163659088871452),(2060,725166961448943632),(2078,1121516718168203417),(2079,7748135512656108407471392260833324),(2082,139104663568484),(2085,1824030971037630470),(2086,15200572009439448866836),(2095,132506520756388),(2096,1715940183813660727),(2097,11806208975237504294929),(2104,132506654990502),(2105,122610379227292),(2110,34155954888307702462160927),(2111,74356280534697629862477956),(2114,2251602508857063349096448023543861),(2122,111225344864159682556985361),(2124,11806425167262682431505),(2128,1139547605392211996),(2129,1121524412534521910),(2133,1387190602873348132),(2134,2292187139941215097370564656316460),(2135,1116976830026424440),(2149,31435871794157193626296361),(2150,3800484178484351377449),(2152,9335151509363181977757),(2154,3800484172986658922516),(2160,1139536613564719249),(2163,227055459876915),(2167,11806208965891655467037),(2168,33249260523575288963399721),(2176,1720437186975522910),(2178,250093206785087918140614320157),(2189,76473708756679522944286908),(2190,1080986520142839952),(2192,436884901539864605),(2195,563003284097769503),(2202,76473782561672966346342588),(2203,626470506219363903182596628668),(2204,1720435537305149471),(2208,70126220901775185808523398),(2209,968361341327933585),(2214,118209782268051),(2220,9298127371192272715900),(2223,7711603811256632590492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2652806 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4132049c0950125 0x287c08383431cf2 0x11dc049905e812b 0x234c69e829e8127) (w 0xc34430886516d2 0x24c44678ede817f 0x368449181eb114a 0x2a6432485f30d1e)) (q (w 0x19244a383af2236 0x73454c830d0856 0x64618e8a7e8253 0x266c0ef8127171d) (w 0x104070854b0252 0x7fc0c885a112f6 0x167c54e857912ae 0x3dac01d41298b22))) (q (q (w 0x6ce0e6830d10c2 0x6cc6db868f2235 0x10ac0e68b7b075e 0x7fc0c886491522) (w 0x69a0c8ca991512 0x2c2c3d980091dc2 0x303c09386810fb2 0x122c09481911336)) (q (w 0x104215859103fe 0x15e44ab859f153a 0x1c54485a112f6 0x376c69d812e8253) (w 0x2c4404a8b0a8323 0x6ce32f9136812b 0x46453f847b0119 0xebc0d98b0b012a)))) (q (q (q (w 0x3932046c03f0b86 0x49c7298b0b1dc2 0x7fc046899b181e 0x1042c881290a8e) (w 0x15e44ab859f153a 0x1c54485a112f6 0x2560f58bca811b 0x3844af81f91335)) (q (w 0x2342d0897b0082 0x4a62bc89571532 0x2fc46986bf1f51 0x23205fc64310ca) (w 0x10454c830d111e 0x1a3c6e287b28367 0x6d64828e1b1162 0x1ac414a822d1b01))) (q (q (w 0x6d453f80b308ee 0x1f6469d80090d7a 0x303c0ef81270d02 0x190c09481b31336) (w 0x10ac2c88a99061a 0x255c2cf8a9d0082 0x2342d0897b0af2 0x29456c40b3800e)) (q (w 0x31cc50f81190ede 0x2034498838b09e2 0x243c17b830b18ae 0xec46729139149e) (w 0xfc20183af0776 0x1c5288a910342 0x22e41a08efe8253 0xfcc11a8b83183e))))) (q (q (q (q (w 0x17b431f8b7904f6 0xf3458181b68367 0x164c3638ce51ace 0x2c5409741b58b3a) (w 0x6d40d985b70372 0x24c40ed830b07aa 0x29fc86a8a1f00ce 0x2469d86ab0126)) (q (w 0x77c09386811ca6 0x151c094899b181e 0x294454880410b22 0x15e44ab859f153a) (w 0x16844bd859d0b26 0x42b2033c0b3011a 0x293c1dd83b11df6 0x2a1c5228a83007e))) (q (q (w 0x3d1c5ab80de811b 0x10ec42f8aaf1586 0x1a9a049c3fd061a 0x76c49591430566) (w 0xe9c0048a170126 0x253c0ef81270d02 0x2344ca8c0f0af2 0x16842ce89730a8e)) (q (w 0x104543830d0b26 0x29142cf8a8b1506 0x3b74003806700ba 0x19c02e859f1516) (w 0x4fc6c7827a811b 0x24e35e830d07aa 0x303c87084910011 0x4b426840b3800e)))) (q (q (q (w 0x339418087da81bf 0x243c0aa8d8b0f92 0x309c5578c5710be 0x3842094c23d07fa) (w 0x23343f98ac3166e 0x39846cd8fa911b2 0x6ee2bc845c8367 0x8e441b88390366)) (q (w 0x190c1ea813f04f6 0x15d20d9c30d0d7a 0x6cc2158a810fae 0x151c2a780710c42) (w 0x2e0a0e1c5930b3a 0x2e4c56181552202 0x5f446680bf07e6 0x2cc48884890a32))) (q (q (w 0x253449b89410272 0xc3444786bd0c86 0x70c2c9859d0366 0x153c03886210af2) (w 0x129c4c2417d8a8e 0x16f46d141c781be 0x1ac460880bf0e6a 0x44c00481db0a32)) (q (w 0x428c4c38681181e 0x16440be81c7142a 0x18840d9830d111e 0x16742a3854f00e2) (w 0x6ec0e187590b26 0xf540da8a4e817f 0x7ac0ef8d611332 0x15e44aa80df037e)))))) (q (q (q (q (q (w 0x29342a390d5143a 0x40fa089c0bf151a 0x243c69e81551b16 0x2abc62b8b6910be) (w 0x8f41fe8c27109e 0x44c53e84a7143a 0x164c05f8a4d151a 0x320a05fc5470b3a)) (q (w 0x6cc0388971094e 0x151c05f897512f2 0x1042c985a10b3a 0x2fe04680670b3e) (w 0x25c41a1823d17e9 0x3ab45a586670daa 0x44e36f87590f9a 0x39aa0aacedd0305))) (q (q (w 0x16742c98f650252 0x2a540aa814308ba 0xf5484241299dba 0x2674185803f149e) (w 0x37c0f581df1266 0x50c22e90cd1442 0x55476e81291502 0x320a094c59d0b26)) (q (w 0x1f340898b4b219a 0x2fc094849d0eb2 0x1042cf8067011a 0x7ac42f821c8083) (w 0x4b406f810f202e 0x190c0c280711426 0x9e020802680cf 0x20741ab808f1c45)))) (q (q (q (w 0xacc0618263025e 0x78400480911ce2 0x3a8400385290152 0x19cc3b3805d0272) (w 0xa047f6812e8083 0x28da046c0831926 0xb4a047ca290b3e 0x1c3a081e3082a)) (q (w 0x2fe5998a288153 0x1d547608b8b0031 0x253c4818ad08187 0x2fa089c94d00ba) (w 0x4a601380bf9ea6 0x4c209cc57916fd 0x2b0c46982d507e2 0x21044238aaf1726))) (q (q (w 0x4e400241318d7a 0x632002c0270252 0x280c24a82dd0d9e 0x2b0c2e186bd0bda) (w 0x1ec6a341298c76 0x1c129804d229a 0xf9c0b880a8809b 0x29ca054c0070e82)) (q (w 0x1600281398346 0x5561e48a3b14fd 0x16844bd81ed0119 0x29cc0138a35000a) (w 0x5f62e18b2a82e3 0x128415f418d9336 0x1eec39a8d9f067a 0x1a044fb84770d62))))) (q (q (q (q (w 0x7b41f385910042 0x49c3af8027146a 0x25ec54e8c0f000a 0x6d653981710b42) (w 0x287c0be81671511 0x2a640da899b09ba 0x29cc0b885a112f6 0x6d60028027146a)) (q (w 0x152c34a800118d5 0x39b410b8c8501ca 0xd0c86a90cb1d82 0x153c2f684dd143e) (w 0x2a440138a35000a 0x8442d0897b0eae 0x69c6cf81968003 0x7fc2458b0b1dc2))) (q (q (w 0x49c01082c51b86 0x25ec0f683e70b22 0x9c51a80050b42 0x1e547584021800e) (w 0x36845c787bb21a2 0x7b41f382050332 0xb408d40e583fe 0x3c9c6398079033e)) (q (w 0x1a0c2b389f50232 0x8424580e50e52 0x36d40008a890ed6 0xf9c0f681b514fe) (w 0x2a640b885a112f6 0x9c51a80050b22 0x312000ca9d14e6 0xf9c06240218142)))) (q (q (q (w 0xb651a8591091e 0x3d2c2b2858d13ed 0x31cc0e589308143 0x28408381191ede) (w 0x27d4793819902ca 0x3b04544876b16d6 0x287c20785c30686 0x2a4618868f1336)) (q (w 0xf9c4228fcb03da 0xb453f85a112f6 0x2a740008d690042 0x9c51a80050b22) (w 0x29cc2cf800714e6 0x1d9c023808e8003 0x140008035004e 0x28a42d089668043))) (q (q (w 0x140008035004e 0x2334096810e805b 0x1af40be86ed1416 0x11f401a8a330c86) (w 0x24845f885190286 0xd45198fb103d6 0x4c42ee8a02808f 0x151c86a816d1082)) (q (w 0xd0c11e80ef081a 0x1af402380df1416 0x11f422e8a330c86 0x1e640c28a2f0286) (w 0xd42ce85930eae 0x282c0618a2a808f 0x35a47568b4b0cce 0xb40478759008e))))))) (q (q (q (q (q (q (w 0xd42c88a290042 0x140a1800108fa 0x70428d4001804e 0x62c2dd816b09a6) (w 0x203c5618411030e 0x240447a8a4114ae 0xf244e087870b86 0x867508008800b)) (q (w 0x1cdc04b89d10ac1 0x2d0c6958e3f0e5a 0x1c1f386a512ba 0x8443488192804f) (w 0x11e00382a6805b 0x1faa047c0071aed 0x1c6904097800e 0x30e0038e2a8153))) (q (q (w 0x3ff2062c0071d21 0x1c0f440df800e 0x4c60038ee081cb 0xae20b2c00712b9) (w 0x1c83f4171800e 0x29600380a48327 0x1a8a0cbc0071485 0x1c42e4199800e)) (q (w 0x5060038140833f 0x2d4a06dc00701b5 0x1c06841b5800e 0x5ce003817281a3) (w 0x1212091c0070245 0x1c02441bb800e 0x2d600380b48093 0xb2003c0070145)))) (q (q (q (w 0x652016ca7f1b6a 0x3c6c30840a3838a 0x11bc2b3815f15a6 0x15343b7812d0722) (w 0x1c5c50f8e3b09d6 0x2d846618dc107e6 0x1d7c0928a890d7a 0x106c4cd85c308aa)) (q (w 0x2b0c44c8af90106 0x37040944195912e 0x2a9a094cac30d7a 0x116450f846f081e) (w 0x2a242458457009a 0x234c0ca8a7f0252 0x227457c88a51586 0x17a444c88971136))) (q (q (w 0x170c3ab8a910002 0x4e4041841b1336 0x58c0148118809b 0x7c41968b89018e) (w 0x20c28785191262 0x31e01782328053 0x71407880290099 0x25ec041841b1336)) (q (w 0x4e451a8a731532 0x4a67ed8e10809b 0x266a0b1c10f1199 0x5f431285b707c6) (w 0x43c44e8a1f0bd2 0x1bb446688d71726 0x2e2449881d3061e 0x1af432181390002))))) (q (q (q (q (w 0x49c0c68a1e832b 0x25ea0c6c139025a 0x24c20cac18d032a 0x6340ca85191712) (w 0x13454c8a890272 0x266a0caca73146a 0x7062db85c31cf6 0x79c0d28d13025d)) (q (w 0xd0c70841a5824e 0x39cc2818ad88387 0x122c3b5812d04ba 0x2b0c32d41c783fe) (w 0x103c0e18841108e 0x6944cd81c7143e 0x29fc6da82110382 0x1d5c54c8a5102ce))) (q (q (w 0x29cc51a804d01e2 0x6540ff848b12f6 0x28c4cd404d8272 0x20c014841b0147) (w 0x65654c8139146a 0x12041958625143d 0x3af42db81c107e6 0x23d45c98ac31182)) (q (w 0x190c09c89c10d7a 0x2a644bd8a89032a 0xa40d280a2832b 0x4e40ff8a351532) (w 0x2a640b381548053 0x2a740ca80290272 0xa6539897b009a 0xef40ea854f02ed)))) (q (q (q (w 0x42051c97b009b 0x55635e810f119a 0x6b4084821f0c1d 0x12c53f824b08ee) (w 0x24c40aa86390c76 0x1a0475081e513ee 0x4b43b791211336 0x2a6462881390106)) (q (w 0xa40268a1f1512 0x12e09c897b14e6 0xfcc5c1871d1f75 0x4e409686bd02ae) (w 0x217c4308b691726 0x12c1868643087a 0x2a64544804d143e 0xa44bd83bd03aa))) (q (q (w 0x370c73d404b94e6 0x115c5b291211336 0x13624581390106 0x368c4308b690d65) (w 0x4ea084c3bd03aa 0x3c42f4854d0a1e 0x39cc29685b70eae 0x4b45888af9113a)) (q (w 0x368c50f886110ce 0xef4025804d0212 0x4539802903aa 0xa654c897b0272) (w 0x12e35e81630dd9 0xa14047802f0135 0x2f840cc845b02b2 0xbe19781f100fa)))))) (q (q (q (q (q (w 0xa14047802b1a19 0x2f840cc845b0232 0xcbc0f8807d005e 0x20dc16582668057) (w 0x5a40af87e7128a 0x61c08381150222 0x21c40887f1013e 0x210442480890116)) (q (w 0xbe1a1836b1016 0x114c11980031535 0x24c401783af040e 0xac05780f10eae) (w 0x103c52b8a9d0fa2 0x2a445288001143e 0xcbc0428209051a 0x25ec0e28029051e))) (q (q (w 0x20c20d899b0b86 0x2d042d5402b8272 0x92c0af836103de 0x214015812d0ede) (w 0xa4147832f051a 0x4e4041841b1336 0x6f44cd402b946a 0xe2c642840f020e)) (q (w 0x3b0c557858920e6 0xbbc19d87931082 0x3b2c1d78e5305e2 0x81c38687050b6a) (w 0x29fc33481650d4a 0x25ec3e880f121aa 0x287c5448a350052 0xcea017ca730056)))) (q (q (q (w 0xf244e089010fe6 0x25ec50f802f153a 0xb847fb402f94e6 0x1a9410385b50882) (w 0x2a43e8866902ca 0x159c08e836a809b 0x105c0538e3b0682 0x1f63b7812d052a)) (q (w 0x1d0474784c11e51 0x8d403e836104c6 0x1f606f876f025a 0x121c220872b0201) (w 0x26f47fb83931ff2 0x3b3a043c76f025a 0x1f8c1c38263128a 0x21c03e83af0282))) (q (q (w 0x29fc108863f0bda 0x1f4405480df009a 0x3c43b78a890052 0xac017875712f6) (w 0xae09c8a3514e6 0x2c240d280d30a0d 0xac54e80051336 0x2e2449881d301e2)) (q (w 0x2944000802f025a 0xa436f897b1522 0x29cc51a8a890272 0x1abc1928706800b) (w 0x5cc12581ad0dba 0x1a04093828f0106 0x1e4225402b8ede 0xbe33481d120be))))) (q (q (q (q (w 0x10f41cf8bd11c15 0xb6c80781871836 0x22a43f888611202 0x21245b487f31726) (w 0x18fc5a28841108e 0x1d5c0178a7f0422 0x27dc265802b01e2 0x287c3b78ea11ca6)) (q (w 0x266c09386810146 0xa436f8001007e 0x7541de8a890272 0x16539800512f6) (w 0x21414682552281 0xae32f832f0106 0x2c2c72981311c99 0x7fc3b581271d42))) (q (q (w 0x41c2308ad8809b 0x2abc1be837f046a 0x3c453f81c31082 0x295c54e87d1016a) (w 0x25ec50f8343081e 0x1344cd876b0cbe 0xac539848b0382 0x4e40148005146a)) (q (w 0x4b411b8b108057 0xaa03cc48b0ed6 0x29cc4bd80792242 0xa4002804d1336) (w 0x170c18d40058272 0x3d406e4029839a 0x32015c16102ba 0xac090811901ba)))) (q (q (q (w 0x28d409c800503da 0x7040dc81b4801b 0x244072402b8b6e 0x143c28c893100fe) (w 0x15246b8867e80fb 0x5b403e89530dce 0x2f0c42088a3119a 0x38fc4fb84cb0056)) (q (w 0x6145488a9d181e 0x7b40c68d3b0686 0x190c077840d080e 0x5f44cd86810d7a) (w 0x28d426e8a1f001a 0xae3ab8139000a 0x146466482831cc1 0x1f632186bd061e))) (q (q (w 0x36c7a681a91b85 0x82c41b807d1262 0x10343ab802b0f0e 0x5f4077899b080e) (w 0xd0c0068643031a 0x451a84dd143e 0x4e40028a9114a2 0x1eca015ca990d7a)) (q (w 0x27dc07a81b5034e 0x303c0ad8d3b1c7e 0x21e0ef81270d02 0x22cc18483e914fd) (w 0x1084484851110e6 0x170c01f8eeb0052 0x2a74043899b039a 0x20c2518a1f0196)))))))) (q (q (q (q (q (q (q (w 0x4e454880010a9e 0x77c6284089800a 0x1c44478a1f1336 0x10ac3ec8089061a) (w 0x4e453980050056 0xa4a015ca891532 0x6416782ad080e 0x29fc7ef863f2196)) (q (w 0x2a743e880270eae 0x137450f81851522 0x3409c8005146a 0x37ac0178a7e804f) (w 0x38407a81b521aa 0x30bc4cd81271a76 0xd0c539802b004e 0x3426e8a1f047a))) (q (q (w 0x1451a81ed1512 0x18fc54240898272 0x370c1c08a7f0422 0x36a4056872b0e7a) (w 0x56c529805902de 0x34ec0448f4d1bb6 0x30bc4cd81270d02 0x7b40158a73004e)) (q (w 0x137450f823d0686 0x4e40068005146a 0x2d946f540279512 0x57469d80f5036a) (w 0x4e400281df024e 0x22e35290d08113 0x132473b8e530ebe 0xa3c07a80fb036a)))) (q (q (q (w 0x121c264408f8106 0x4443f040918a3a 0x145c1ff409b822a 0x2aec73c85e910be) (w 0x27e2e183fd039a 0x22e53f90450115 0x21245618887154d 0x22c3c884731082)) (q (w 0x27c08a809b084a 0xd0c5488a510b02 0xeec1d785c307fa 0x449c54e803f0762) (w 0x1cb489a40a38eae 0x6ec2b287070e46 0x138c52981750a6e 0x12c43558b1508f2))) (q (q (w 0x28c72989f70bae 0x287c00080951262 0x38fc01f83af011e 0x266c8938a9d0122) (w 0x20c00284a30112 0x23e539828f0272 0x24c428b8d9907fd 0x31cc2f4885f121e)) (q (w 0x46455d8e790736 0x20cc71f808f020e 0xebc1dd83b1153a 0x170c01f91270f5a) (w 0x2a44528800107fa 0x73450f8343030a 0x1425180891336 0x244539828f0106))))) (q (q (q (q (w 0x324c0da408f8272 0x14a40f58fed095e 0x29fc498866900fe 0x22d442f801f07a6) (w 0x2abc5b488a50fba 0x8f45ec884f10a6 0x28e09c80050686 0x4b400281df09a1)) (q (w 0x23c0518a1f0272 0x2a24539802b004e 0x22b47848930814f 0x29fc23f8d71026a) (w 0x12bc255866908de 0x1425b851d090e 0x3ad409940a98272 0x1b1c561889d1b32))) (q (q (w 0x418c527885f10ce 0x100c2e181cd0616 0x2940548ad8815b 0xec4056893100fe) (w 0x266c01f84030776 0x287c096876f014e 0x2a4452880010146 0x23c09c8a73000a)) (q (w 0x9e0138a890056 0x39da015c5c31bad 0x108408a81112096 0x70401f81cd0056) (w 0x143c5488a510002 0x9c2458139095e 0x2244cd8a7307fa 0x494066800d143e)))) (q (q (q (w 0x9c09c84570106 0xf9c09b400d9532 0x3840d3802d153a 0x27dc0b387290262) (w 0x3a845858d9f171e 0x1dac00081270d02 0x2a64013848b03fe 0x3409c800503da)) (q (w 0x22944878b96805b 0x41c1bf884f18ae 0x29fc6da8b8f0422 0x59c10281c1081e) (w 0x9c24581ff14a2 0xd0c0068a731532 0x140f68c51143e 0x1d5c016899b0272))) (q (q (w 0x21c0988b0a805b 0x922043c1ff024e 0x218c41988271042 0x231c17283bb0d8a) (w 0x266c0e6803f149e 0x3c7c1ea8a9d010e 0x70453f8db50422 0x1454881670fb2)) (q (w 0x9c24581390c2e 0x28d40068a99061a 0x3cca006ca73005a 0x16b47e58cc10de6) (w 0x211405a8e811ca6 0x197c24587d107ce 0x315c7d78ad8805b 0x2ac411a890f20e2)))))) (q (q (q (q (q (w 0x103c245876b185e 0x18a428e8e80810f 0x32aa044c65f096e 0x41c08c802b0a1e) (w 0x28d40e6808915b2 0x103c0438a9d005a 0x403c8a1f0686 0x266c245876b000a)) (q (w 0x4e4013800d009a 0x5347ad400594e6 0x10ea006c3fd077e 0x1d4400640278296) (w 0xae2bc847c801b 0xb608b8bb9019d 0x12c42878b7d09ed 0xeac03d803d0066))) (q (q (w 0x2dbc3a8837b0a56 0x2acc6f484f68067 0xcc2db8cc3120e 0xe5c4a640338f0e) (w 0x37a419b88f480f3 0x1ee3c3863b0bda 0x1ec4a68ac91325 0x1ca401987510686)) (q (w 0x1d9c02e855d04da 0x2fc0c1802b0892 0x1d5c03d81808067 0x2fc0198a6b14ea) (w 0xce3b3805d0686 0x1d9c74e81791415 0xd6c1cb8a1480f7 0x2acc1dc40878c42)))) (q (q (q (w 0x1a4403a898b011f 0x18ec2f684cd1bd2 0x1e1c0438db109ee 0xac0c1854f0c42) (w 0x1d9c2ae826d0e56 0x412015c03300f6 0x23c4c8408780f6 0x17b46f4869100ea)) (q (w 0x29a43c38db10c76 0x1cac5358a1314ea 0x21c2ae802b04da 0x153c019862100f6) (w 0x47a015c76700ba 0x66c002403380ba 0x14015842b020a 0x18c2015c4e10002))) (q (q (w 0xa4a03ac3430252 0x6434a807501e2 0x101c20681130eaa 0x3dc407781f715f6) (w 0x256432186bd0f9e 0x15e44a8894f1286 0x2b9c002876700ba 0x2b54586407b8056)) (q (w 0x143b3807b14ea 0x39846cd828280f7 0x10c05e40878b72 0x307444b8c850bd2) (w 0x7740438bc30312 0x205c439807d005a 0x206c20388371072 0x1af43c380ef0416))))) (q (q (q (q (w 0x253c11e864302fa 0x42a7857912a2 0xd0c573800500ba 0x1d441bd835b0056) (w 0x104a016c01b00f6 0x844324869101da 0x9b43c3804394ee 0x28b450b89031516)) (q (w 0x104a03dc05d08fa 0x1e203ec2110d22 0x2504481895904da 0x153c310845d1286) (w 0x1e6573807b0af2 0x2b543ac8b4b1425 0x10a03dc07914ea 0x10e02e8a17094e))) (q (q (w 0x3b4321807d14d1 0x2b9c021826d0f0e 0x252c03c807b0f0e 0x14000802d00f2) (w 0x117c300402d8056 0x3fec45288d301ce 0x218443285bf0b72 0x213417283d50d9a)) (q (w 0x1ffc10887550c92 0x2a0c4a78a7703b2 0xd6c1a1830d00e2 0x29f2021c3fd06f6) (w 0x1e64aa8a8701d6 0x29aa021c3fd0086 0x10c03c805d00e2 0x10e02e826d07fa)))) (q (q (q (w 0x2e4c5618e0f0809 0x145433f40798d7a 0x23341558fa90dd2 0x100403c885f1082) (w 0xc3459183f307ee 0x2d1a03dc6bd0c86 0x22dc434889d036e 0x1f63df8b831172)) (q (w 0x1ce0e780b300e5 0x1af438a878d00f9 0xc34321802707e6 0x3a4059848880fb) (w 0x1f403c807b119a 0x544039802707e6 0x223c2bc845d126e 0x1e6401986430d7a))) (q (q (w 0x1d9c2f981f70fae 0x10ac06b854f0c42 0x135a039c30d0086 0x39840d984b30f1a) (w 0x20cc41b886f084a 0x1e611c823f105e 0x33e409f827b0d26 0x2534108875507aa)) (q (w 0xcc35e857908ba 0x153c310830d00e6 0xac00089f90086 0x3ea2019c02d000a) (w 0x22c446783e91d56 0x1ce2f686bd0c86 0x38c60c82130125 0x21bc0398b69114a))))))) (q (q (q (q (q (q (w 0x4fc13d8239105e 0x8443aa85ed07aa 0x29ac32186bd14d2 0x153c021862100ba) (w 0xb4019826d061a 0xcc4a580050056 0x1f5a015c03314e2 0x1dfc3ac80f3006a)) (q (w 0x2622016c7670892 0x2fc420780e12286 0x190c87880ef00ea 0x4252019cae70d7a) (w 0x4ca021c92117e2 0x22d43c6878f1216 0x12ac2408cfb057a 0x170c25c85e90a1e))) (q (q (w 0x10c03f86d31312 0x35c43678d9d08de 0x43c44b88a3119a 0x190c517845d1452) (w 0x17b43aa8ae70d7a 0x282c62881bf025a 0x11f41368a2b0066 0xce01a802d0286)) (q (w 0x12d2039c26d0009 0x243c2658b571b32 0x1a0481e843f0012 0x50c22e854f0342) (w 0x734172407587fa 0x1d44ca807b8b86 0x213453586cd1ff6 0xc34541834307fa)))) (q (q (q (w 0xcc01686490422 0x2d1203ac05d150e 0x1740ef90a104e2 0x24ac28c85e880fb) (w 0x25cc43381eb113a 0x265489085c3118e 0x6fc01d8b6900fa 0x1d450b813d18a2)) (q (w 0x29dc1868f1f1516 0xcc02e8a83150e 0x1e413d403b805a 0x285435e813f07aa) (w 0x1884186814308ba 0x1d626580710a9e 0x1e621e810f10bd 0x406203ec643061a))) (q (q (w 0x1e2043c12702aa 0x31440df8087077a 0x1a0481e800900ea 0xec321830d024e) (w 0x261a03ac033005a 0x55448a4079911e 0x1f41de812d111e 0x1e40968c51037e)) (q (w 0x1c4321830d00ea 0x1d6019802d0076 0xcc01d80711425 0xac0398075005a) (w 0x25ba038c001000a 0x6fc03e83bd00ce 0x1d4038812d18a2 0x1cc01d8033005a))))) (q (q (q (q (w 0x19e00080050056 0xe4c77e81b10a15 0x25e488283410722 0x17436981df1ac2) (w 0x1c6628812d0ece 0xec40f580ad125d 0x448401f89790776 0x287462880711332)) (q (w 0xcc0a1845d219a 0x29f45388a8d005a 0x14015803b00ce 0x6a015c0730002) (w 0x1364007402d8af2 0x1ac12b818b041e 0x3a458d893506c6 0x6bc65289110082))) (q (q (w 0x449c49b855b1282 0x1fcc43489510a9e 0x2b0c0378901101e 0xefc3a887a111ea) (w 0x253c76e89590f0e 0x1b7c47f894300ba 0xac000802d1296 0x7c515400f800a)) (q (w 0x22943ee88b50cce 0x213c4298ead16d2 0x103c617837d146e 0x1745168343047a) (w 0x449c2ad89868067 0x26245b7803c8077 0x2b0c1b58ab10412 0x270448088f50fe6)))) (q (q (q (w 0xdec4b3814f01e2 0x3394503403f8686 0x5147ea8531101a 0x2acc7c588b30902) (w 0x145c48389090992 0x2ac4490850f0a26 0x6fc7d881eb16be 0x50c22e803f011a)) (q (w 0x28b43c38a2f0106 0x3d407d81b4807f 0x16dc56389670083 0x322c768815f07e6) (w 0xfc505812d1962 0x11ac5168a2b0bda 0xd436f805d0a9e 0x1d0c394833f0106))) (q (q (w 0xfe3b386730efe 0x5da033c55b1515 0x1ae4be89af03aa 0xff41cd817f013d) (w 0x57c00b847480df 0x1bc083809b16b2 0xeec1d887ad1066 0x5dc72c899d1266)) (q (w 0x204046818f03d6 0x117454a806b030a 0x1740a180670686 0x1d9c3bf87430a9e) (w 0x50c2a7855b0106 0x19cc3bf87431dba 0x25f2033c03f0ece 0x57c4ce91210082)))))) (q (q (q (q (q (w 0x288409681af1962 0x10604186731dba 0x2401e864f018d 0x49c81e8b6f02be) (w 0x50c02e854f0076 0x1ca4048833f0106 0x1d9c339877f0e86 0x322c6878ed08077)) (q (w 0x23d4561803b025a 0x1dfc3a1872917a2 0x1041df87670ce6 0x2c1201dc03f00ce) (w 0x2dc05c88b71cc2 0xc4c13a883d106e 0x647ef8e19076e 0xbc51582110c7e))) (q (q (w 0x1a0481e80090996 0x8f440d820b1312 0x50c22e83430066 0x28bc02e8a2d0076) (w 0x11ac01a87870ea2 0xe4a00cc54f0dbe 0x2d643958c8b00c2 0x1d9c02e812d167e)) (q (w 0x6450540338ce6 0x6601d8033006a 0x12c4052847b22b1 0x25f403f85292002) (w 0xf4c7958a811266 0x1f7445a885f003e 0x214c5578b69114a 0x2a2c11e8c27109e)))) (q (q (q (w 0x19cc76e805d001a 0x42aa00fc03b0032 0x247c50a91430422 0x1fcc0048ca5005e) (w 0x2404340903d10d2 0x1d441df87a1130e 0x7c5108787224e 0x17401d80330032)) (q (w 0xd451440199dba 0x2e00c800a803f 0x7c76e800d14e9 0xcc509800b0032) (w 0xac00780190016 0x2992000c001000a 0x115c54440058ade 0x254401a8a2e8017))) (q (q (w 0xff45678bbe801b 0x13c4a4400f8d7a 0x15cc00083a28033 0x15ac00c401f8036) (w 0x7c00d80010033 0x7e2b5801a8003 0x2015c2ad157d 0x1a0401040018aee)) (q (w 0x400d4021824e 0x1ab4276847e8003 0x31456c8fb70a12 0x122c3b580030256) (w 0xbe65b8f6a8007 0x29e2019c0511291 0x172201ac3c503aa 0x2abc579403b8d7a))))) (q (q (q (q (w 0x106617899a807f 0x333a01ac5a50069 0x94414380b102e2 0x4bc07b8442809f) (w 0xf6401883190092 0x304415882d012e 0x113411186a51eee 0x5ec0fa40318002)) (q (w 0x2473e81bb19ce 0x15404280b1007a 0x244092808320be 0x4068844d0446) (w 0x4bc03b803c8013 0x3442d98008807b 0xc422180010856 0x2ec88e40098066))) (q (q (w 0x15459884af16ca 0x291c01e80850162 0x147c09284550106 0x2400082230ec6) (w 0x4ba004c4430066 0x7fc4fd80210006 0x1d8c2f7876b05d2 0x102018c0010cd2)) (q (w 0x10639983410042 0x29e45e885e320c1 0x417c02083768093 0x4ba020c0010ec6) (w 0x266c41a81df1bb6 0x46404a8931015a 0xed41e180410456 0x167c11e8a91075e)))) (q (q (q (w 0x401a897b01fa 0x159c45581b4806b 0x1cec23d81190142 0x29ec82f83030e5e) (w 0x74406140418002 0x9bc5cd80590382 0x2abc561882717b2 0xf4c185885f10c6)) (q (w 0x17cc04580951262 0x8ac08c820907fa 0x159a028c0010082 0x15609781b50256) (w 0xc0c397873b08f6 0x43b1851f14f6 0x2a2401a804880b3 0xd63a7859f0062))) (q (q (w 0x8f407e83ed00a1 0x12600080311512 0xebc257809d0369 0x7d45db807f0a52) (w 0x6fc21581a10b86 0x17c3ef40518002 0xdf4137834b00b6 0x218c6578aaf104e)) (q (w 0x24c41e9830b10be 0x124028899b03ca 0x2a242e9823d037e 0xc4104822b07fa) (w 0x1d8c01a8a490082 0xd6c50f80010cd2 0x110c1d280090aee 0xd6321803a8063))))))))) (q (q (q (q (q (q (q (w 0xd411e86431729 0x2a640b38a890d7a 0x29944ab8a1f0012 0x289a004c0310aee) (w 0xc60008949003a 0x15dc4ab801d1469 0x15e42b580010012 0x1dc413680188013)) (q (w 0x1f5a004c5790012 0x66000833307da 0xdc201ac001044d 0x41b9403b8002) (w 0x12600083768083 0x3da028c00106dd 0x407f405f8002 0x19e000875c80c3))) (q (q (w 0x1d8a035c0010ec1 0x41a7406f8002 0x1ce000835080e3 0x24fa03ac0010451) (w 0x41f640778002 0x1f6000877680f3 0x1e9a03fc0010f3d 0x438540818002)) (q (w 0x22e0008096810f 0x20b2046c0010fdd 0x441a408f8002 0x24e00084e88123) (w 0x21b204bc001079d 0x443b409f8002 0x28e000852e8143 0x2212052c00108a1)))) (q (q (q (w 0x446140a78002 0x2b600088e28153 0x204a057c00111d5 0x44b140b18002) (w 0x2d6000897e8167 0x27ba05bc00113b9 0x410040b98002 0x2f60008a008177)) (q (w 0x35205fc0010fd9 0x450640c18002 0x31600081968187 0x2922063c0010669) (w 0x452340cb8002 0x33e00082b6819b 0x67a068c00101f1 0x407e40d38002))) (q (q (w 0x35e00082d081ab 0x7206dc0010445 0x41a6401d8002 0x276000809c81bb) (w 0x26206fc0010ba5 0x411040998002 0x56000801481c3 0x147a071c00104b5)) (q (w 0x421340e58002 0x18e000806281cf 0x42a02bc00100ad 0x40d540e98002) (w 0x3b6000810c81d7 0xe2003c001000d 0x40a340398002 0x26004801a8003))))) (q (q (q (q (w 0x57201fc23d007d 0x28410c812f00be 0x1d3c79040a193fa 0x26e04d859481df) (w 0x1664298816b0b09 0x20da078c78d0b8e 0x253a079c30505f6 0x113402740f58af6)) (q (w 0x3de2bb801a809f 0x1bc05880e5025d 0x1a4072c00901b6 0x31c07cc00901da) (w 0x3b40728955089a 0x15b401940c78012 0x2a6402780e48067 0x2407380db12ae))) (q (q (w 0x24063803300a6 0x3440974033805a 0x2403180710152 0x250c19f8aaa809f) (w 0x1dbc076800701ca 0x22a003c00901ce 0x2d740658151011a 0xebc3a4857b01ba)) (q (w 0x5401986df01ce 0x2407680e50ede 0x335c01181228153 0x22c125808d071e) (w 0x36c03880a9153a 0x243b7806301ce 0xe442018e408047 0x23d45618ebd07e6)))) (q (q (q (w 0x16a43b7807117a2 0x3e42bd8a8912f6 0x13c19f80230e9e 0x39c1d780c101da) (w 0x2a84011c0090066 0x4c0b88284809f 0x2c4072806d04a2 0xcc07383af01b6)) (q (w 0x240608a89002a 0x4e011804f14ca 0x4c4ab80230009 0x160048053009e) (w 0x7c0184007800e 0x160168007000a 0x2bb467e802b04c1 0x234c6d189390d0e))) (q (q (w 0x239447688691586 0xc3400a85f311de 0x1af400280090c86 0x39f40d681f4800f) (w 0x4bc0c980750502 0x2cc07480e300b2 0x1dbc038806f0162 0x2c451286690012)) (q (w 0x2a7409c842b0012 0x3d2009c0f71532 0x21a421d83f30002 0x19343b988ef000e) (w 0x1dbc00a80c10e92 0x16002830d0012 0x6b42608f291629 0x22c03f80750176)))))) (q (q (q (q (q (w 0x2cc07480e3025e 0x1dbc03780b1144a 0x10ac36f87d90012 0x1454e8a730346) (w 0x3cb44bd40058026 0x405f83f301aa 0x10ac03780b1144a 0x143a7876f002a)) (q (w 0x3dc09c800901ee 0x129c00f83a504da 0x15dc51440058012 0x1400e8007946a) (w 0x24253802d00d2 0x2632f8148800b 0x49c04880d50321 0x1840da8cb28027))) (q (q (w 0xa3c041815f00be 0x1be47264015800a 0x38401e8085011e 0x4ac090811900c2) (w 0x560418015051e 0x25c42788a51fe1 0x8f43648bb717b2 0x450439e8048803f)) (q (w 0x7fc0018f33215e 0x1c5400f8a890cbe 0xb7458b8b9b0d76 0xff453f8a912272) (w 0x614539899b0b86 0x7e002807d01aa 0x24c41cd81070129 0x231c1e989390602)))) (q (q (q (w 0x1e400f890f10d2 0x266c5398a910196 0x7e4ab80d5030a 0x26c04a80170231) (w 0xf4c49c8de11262 0x241c4348c571566 0x167c55880c9121e 0xd6c06a801f0f0e)) (q (w 0x287c1fe8a731522 0x255c00a8a7f0ea6 0x17e200bc0051336 0x23142f488c70dca) (w 0x229444e885f08e2 0x2154557883b1072 0x2f6477b83c1109e 0x8f436486c7176e))) (q (q (w 0x168407785c30ea6 0x56c0838cae803f 0x42bc0fe8cb30616 0x7fc245893103ea) (w 0x7c544865f0012 0x2c5c5cd86bb0e2a 0xd6c6cc913905ba 0x287c1fe8a7f1522)) (q (w 0x29cc4cd85c3002a 0x84a00fc00512f6 0x2404d8a890bda 0x43bc1d989311066) (w 0x229421b83d31272 0x243c483886918ae 0x266c00b897b003e 0xff453f8a9106b6))))) (q (q (q (q (w 0x255c00a8a73143e 0x77c0094017800a 0x24c40f28bd6803f 0x8e0938a1f07a6) (w 0x2f6424081c121cd 0x8c42f8aaf007e 0x5c0268a89047a 0x545398a1f07fa)) (q (w 0x4c4cd401792ae 0x6fc0ea81cd12f6 0x217c0838e788027 0x70404483d315b2) (w 0x134004848b1262 0x5c31f8a890ed6 0x4c53f8a1f002a 0x260028a7312ae))) (q (q (w 0x24c408382b52131 0xff406a81eb02be 0x2b6426087b6802b 0x24c08c81b51b3e) (w 0x5e0028057013a 0x115c00191410089 0x2edc18b8a89046a 0x5c1d7808b001e)) (q (w 0x7d407780cb00fa 0x20c066801512f6 0x29fc4cd85c300f6 0x2a6453989570026) (w 0x2a001c0050fb2 0x6d41888e77004e 0x79402f80611262 0x49c04180a102be)))) (q (q (q (w 0x122c0e0400b800a 0x2c5aa82e51512 0x4c1fe8a7f0006 0x1454c8a7312ae) (w 0x848af80848007 0x12bc5b2801501c2 0x1dac24581c11cee 0x18ec0418a89019a)) (q (w 0x2a6400186391b6a 0x29cc53f8a1f0012 0xb407b800512ae 0x1840974003800e) (w 0x4b4041815f00be 0x14cc061400781da 0x263b780e31ce6 0x1dbc05f80c50ac5))) (q (q (w 0x204097400b80d6 0x1c4ab400f8172 0xf44857815e800f 0x409680d5019e) (w 0x4e3b7895701c6 0x37c11781b11999 0x1f404580a300fe 0x38c00080710196)) (q (w 0x255c09680090ede 0xf145e94015800a 0x28d400485b7002a 0x255c00083f3025a) (w 0x4c4bd85a10ede 0x1453f8753000e 0xc07b8a73005a 0x740d14003874a))))))) (q (q (q (q (q (q (w 0xe07b8a730006 0xc261876701d5 0x12041f08382800f 0x8f42b28561020e) (w 0x1d9c03389cc8027 0x8f401740158006 0x7ac50e820917e2 0x33405980b71332)) (q (w 0x15e431f8955003e 0x3b742358a7d150e 0xc02e80150f32 0x2b6200ac005000e) (w 0x4bc0da81530926 0x4c39f80a30082 0xd435b4013813a 0x1840518051033a))) (q (q (w 0x14d41514017800a 0x4bc23f80550d5a 0x4c7db9073002e 0x170c5db83af013a) (w 0x29f42f686391332 0x2554066897903aa 0x2a1c11e83fd0af2 0x19c3b3877f0ce6)) (q (w 0x14003800300ba 0xfc6cc88ca8027 0x38d442f805b1586 0x132c5f8892f0876) (w 0x3bec009802103ca 0x18e41fe823d01b2 0x2a34526877d0fae 0x75402e8a8714fa)))) (q (q (q (w 0x15e44aa80cd12f2 0x543bf86731466 0xc0338767000e 0x33341174013800a) (w 0x5603081b100fe 0x38c05780090116 0x2874038812d0002 0x15e44aa80cd0026)) (q (w 0x1dfc3be86730fae 0xc3b3800700ce 0x4b405a4013800a 0x2340818262802f) (w 0x860a880c3016a 0x6c00188ff0025 0x25345aa894e8027 0x2aa011c0051286))) (q (q (w 0x46c2b084870dae 0x94144804702be 0x4bc05381eb006a 0x2e439f807304ca) (w 0x26421180cd016e 0x7c3eb8019014a 0xdec01180ad01aa 0x1d9c003806700ba)) (q (w 0x6600986df0006 0x100c0f581fb123d 0x3345058a170b86 0x35400f8017130e) (w 0x1b7c3b3806700ba 0x443fd8064803f 0x233473182730426 0xde437188231146))))) (q (q (q (q (w 0xfcc67c82350d26 0xdc04f82090186 0x204007803b18ce 0x13343a980cb00f2) (w 0x17b431f86bd00e2 0x25344a78941061a 0x64310801f1286 0xc033805d08ba)) (q (w 0x1400986df000e 0x8f45cf400f8af2 0x23340f280428033 0x26e45968b931312) (w 0x1af411e80191456 0x57a00cc0050dbe 0x14ac0da84a500c2 0x26542db81271cf6))) (q (q (w 0x11f453b807b05ca 0x18e406681bf0032 0x1d9c02e8023017a 0x3a0a00cc0050dbe) (w 0x6c4494850f1f6e 0x5540258263018a 0x38c00b80090186 0x2854186812d0002)) (q (w 0x190c3b380671456 0x1c00c805d019a 0x1400180130dbe 0x8e4078880c803f) (w 0x13cc28a83c10766 0xa421986e3120e 0x170c2018eeb20fa 0xc344b28c83130e)))) (q (q (q (w 0xfcc2db84628047 0x4b400080090186 0x12042db8e7a8013 0x2e4c44e8cfb17aa) (w 0x247c00888cd11ae 0x190c310802303ca 0x320c4b281bf0d7a 0x33400f80091416)) (q (w 0x117400786df0ece 0xc00380130032 0x25044af80208013 0x19c02e80091286) (w 0x4c00c800f0ece 0x9fa004c003000e 0x1f5c005808b002a 0x4b400080e3002e))) (q (q (w 0x285c05e80ad00e2 0x17400c8009129e 0xc3b3800700ce 0x15e400280130dbe) (w 0x33b473080f28003 0x34c3e780cb1302 0x24dc6ce848907e2 0x22d459688cd1216)) (q (w 0x26e435e823d1726 0xe423e800d0c7e 0x1b7c1bd857906b6 0x26002801d0856) (w 0x21c26680770195 0x11f44a0841901ae 0x10ac36f845d0072 0x140048621003a)))))) (q (w 0x1c0098001005a 0xc261801b0006 0x1b0ad6 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h42 h44 h59 h63 h64 h92 h100 h106 h112
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2652806 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3427,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4044,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u63 Z1562 63),Z2567⟩,⟨⟨(R u100 Z186 100),Z3689,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1028,Z4146,Z1028,Z1028⟩,Z1765,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z502,Z3879,Z502,Z502⟩,Z1193,(R u101 Z1986 101),Z2903⟩,⟨⟨(R Z668 u69 69),Z3962,(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1365 u28 28) u59 59),Z2276,(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3501,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z923,Z4063,Z923,Z923⟩,(R Z1601 u127 127),Z2617⟩,⟨⟨Z309,Z3764,Z309,Z309⟩,(R u85 Z1068 85),(R u100 Z1850 100),Z2777⟩,⟨⟨Z542,Z3903,Z542,Z542⟩,Z1219,Z2047,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z724,Z3982,Z724,Z724⟩,Z1470,(R u42 Z2342 42),(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3563,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z954,Z4087,Z954,Z954⟩,Z1635,Z2652⟩,⟨⟨Z402,Z3810,Z402,Z402⟩,(R u85 Z1109 85),(R u101 Z1895 101),Z2813⟩,⟨⟨Z564,Z3924,Z564,Z564⟩,Z1235,(R u44 (R u42 Z2121 42) 44),(R u121 Z2945 121)⟩,⟨⟨Z779,Z4003,Z779,Z779⟩,Z1514,Z2391,(R u63 Z3231 63)⟩⟩,⟨⟨⟨Z155,Z3615,Z155,Z155⟩,⟨Z984,Z4128,Z984,Z984⟩,(R u37 (R u1 Z1672 1) 37),(R u100 Z2681 100)⟩,⟨⟨Z459,Z3841,Z459,Z459⟩,(R u85 Z1156 85),(R u101 Z1935 101),Z2863⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z3943,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1305,(R Z2217 u108 108),(R u121 Z2979 121)⟩,⟨⟨Z805,(R Z4025 u112 112),Z805,Z805⟩,Z1539,(R u44 Z2440 44),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3449,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,Z4048,Z883,Z883⟩,(R u63 Z1569 63),Z2587⟩,⟨⟨Z261,Z3718,Z261,Z261⟩,⟨Z1038,Z4151,Z1038,Z1038⟩,(R u100 Z1797 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z515,Z3883,Z515,Z515⟩,Z1197,(R u101 Z1998 101),Z2909⟩,⟨⟨Z695,Z3966,Z695,Z695⟩,Z1384,(R u101 Z2311 101),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3512,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z927,(R Z4070 u112 112),Z927,Z927⟩,(R Z1605 u127 127),Z2630⟩,⟨⟨Z335,Z3780,Z335,Z335⟩,Z1076,(R (R u100 Z1865 100) u108 108),Z2792⟩,⟨⟨Z546,Z3910,Z546,Z546⟩,Z1223,(R u100 Z2056 100),(R u121 Z2933 121)⟩,⟨⟨Z749,Z3986,Z749,Z749⟩,(R u85 Z1488 85),(R u42 Z2348 42),Z3186⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3569,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z962,Z4092,Z962,Z962⟩,Z1646,Z2660⟩,⟨⟨Z406,Z3823,Z406,Z406⟩,Z1128,(R u101 (R Z1904 u69 69) 101),(R u63 Z2824 63)⟩,⟨⟨(R u44 Z572 44),Z3930,(R u44 Z572 44),(R u44 Z572 44)⟩,(R u57 Z1248 57),(R u44 (R u42 Z2132 42) 44),(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨Z785,Z4009,Z785,Z785⟩,Z1519,(R u63 Z2399 63),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨Z173,Z3619,Z173,Z173⟩,⟨Z989,(R Z4133 u112 112),Z989,Z989⟩,(R u101 (R u65 Z1698 65) 101),(R u100 Z2685 100)⟩,⟨⟨(R u42 Z472 42),Z3860,(R u42 Z472 42),(R u42 Z472 42)⟩,(R u85 Z1167 85),(R u101 Z1939 101),(R Z2881 u64 64)⟩,⟨⟨Z621,Z3947,Z621,Z621⟩,(R Z1312 u28 28),(R Z2221 u108 108),(R u121 Z3029 121)⟩,⟨⟨Z811,Z4029,Z811,Z811⟩,Z1543,(R Z2459 u64 64),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3460,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z4055,Z898,Z898⟩,(R u63 Z1573 63),Z2591⟩,⟨⟨Z288,Z3730,Z288,Z288⟩,⟨(R u21 Z1044 21),Z4156,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1808,Z2764⟩,⟨⟨Z524,Z3895,Z524,Z524⟩,Z1202,Z2019,(R u57 Z2916 57)⟩,⟨⟨Z705,(R Z3972 u112 112),Z705,Z705⟩,(R Z1390 u92 92),Z2329,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z933,Z4074,Z933,Z933⟩,Z1620,Z2643⟩,⟨⟨(R Z352 u69 69),Z3786,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1081 21),(R (R u100 Z1870 100) u108 108),Z2796⟩,⟨⟨Z551,Z3915,Z551,Z551⟩,Z1227,(R u57 (R u42 Z2070 42) 57),(R u121 Z2937 121)⟩,⟨⟨Z760,Z3991,Z760,Z760⟩,Z1501,(R (R Z2377 u106 106) u112 112),Z3202⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z970,Z4097,Z970,Z970⟩,(R Z1653 u92 92),(R Z2672 u36 36)⟩,⟨⟨(R u65 Z437 65),Z3828,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1133 21),(R u37 Z1908 37),Z2839⟩,⟨⟨(R Z586 u28 28),Z3934,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u121 Z1268 121),(R u44 Z2171 44),(R u57 Z2953 57)⟩,⟨⟨Z791,Z4013,Z791,Z791⟩,Z1527,Z2426,Z3305⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3645,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1011 u28 28),(R Z4137 u112 112),(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R u42 Z1729 42),(R u100 Z2689 100)⟩,⟨⟨(R u42 Z478 42),Z3866,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u85 Z1171 85),Z1958,Z2887⟩,⟨⟨Z647,Z3953,Z647,Z647⟩,(R Z1336 u92 92),(R u44 Z2229 44),Z3052⟩,⟨⟨Z820,Z4034,Z820,Z820⟩,Z1550,Z2537,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3488,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z906,Z4059,Z906,Z906⟩,Z1585,Z2595⟩,⟨⟨(R Z297 u69 69),Z3759,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1062 85),Z4162,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1817,Z2768⟩,⟨⟨Z532,Z3899,Z532,Z532⟩,Z1215,Z2031,(R u57 Z2925 57)⟩,⟨⟨Z720,Z3977,Z720,Z720⟩,Z1447,(R u42 Z2336 42),Z3158⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3525,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z943,Z4083,Z943,Z943⟩,(R Z1630 u64 64),Z2647⟩,⟨⟨Z372,Z3792,Z372,Z372⟩,(R u85 Z1104 85),(R u101 Z1890 101),Z2803⟩,⟨⟨Z557,Z3920,Z557,Z557⟩,Z1231,(R u121 Z2109 121),(R u121 Z2941 121)⟩,⟨⟨Z773,(R Z3999 u112 112),Z773,Z773⟩,Z1510,(R u63 Z2385 63),Z3208⟩⟩,⟨⟨⟨Z141,Z3589,Z141,Z141⟩,⟨Z980,(R Z4124 u112 112),Z980,Z980⟩,(R Z1657 u92 92),(R u100 Z2676 100)⟩,⟨⟨(R u65 Z446 65),Z3832,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1143 21),(R u37 Z1912 37),(R Z2854 u127 127)⟩,⟨⟨(R Z612 u92 92),Z3938,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u121 Z1280 121),(R u44 Z2179 44),(R u121 Z2973 121)⟩,⟨⟨Z796,Z4019,Z796,Z796⟩,Z1533,(R (R Z2433 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3663,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1015 u28 28),Z4142,(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R u100 Z1751 100),(R u100 Z2693 100)⟩,⟨⟨Z491,Z3875,Z491,Z491⟩,Z1188,(R u37 Z1969 37),Z2895⟩,⟨⟨Z657,Z3957,Z657,Z657⟩,(R Z1340 u92 92),(R u44 (R u42 Z2236 42) 44),(R Z3099 u108 108)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4040,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1558,Z2562,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4045,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u63 Z1563 63),Z2580⟩,⟨⟨(R u100 Z187 100),Z3708,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1034,Z4148,Z1034,Z1034⟩,Z1782,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z507 u106 106),Z3880,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1194,(R u101 Z1987 101),Z2905⟩,⟨⟨(R Z670 u69 69),Z3963,(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R Z1366 u28 28) u59 59),(R u37 Z2278 37),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3508,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z924,Z4065,Z924,Z924⟩,(R Z1602 u127 127),(R Z2618 u59 59)⟩,⟨⟨(R Z322 u5 5),Z3775,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u85 Z1069 85),(R u100 Z1851 100),Z2778⟩,⟨⟨Z543,Z3905,Z543,Z543⟩,Z1220,(R u100 Z2049 100),(R u121 Z2930 121)⟩,⟨⟨Z736,Z3983,Z736,Z736⟩,(R u85 Z1475 85),Z2343,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z956,Z4088,Z956,Z956⟩,Z1640,Z2654⟩,⟨⟨Z403,Z3816,Z403,Z403⟩,(R u85 Z1110 85),(R u101 Z1896 101),(R u63 Z2814 63)⟩,⟨⟨Z565,Z3925,Z565,Z565⟩,(R u57 Z1239 57),(R u42 Z2122 42),Z2946⟩,⟨⟨Z780,Z4004,Z780,Z780⟩,Z1515,(R u63 Z2392 63),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨Z158,Z3616,Z158,Z158⟩,⟨Z985,Z4129,Z985,Z985⟩,(R u37 (R u1 Z1677 1) 37),Z2682⟩,⟨⟨Z462,Z3854,Z462,Z462⟩,(R u85 Z1157 85),(R u101 Z1936 101),Z2869⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z3944,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,(R Z1309 u28 28),(R Z2218 u108 108),(R u121 Z2981 121)⟩,⟨⟨Z806,Z4026,Z806,Z806⟩,Z1540,(R u44 Z2442 44),Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,Z4050,Z894,Z894⟩,Z1570,Z2588⟩,⟨⟨Z262,Z3719,Z262,Z262⟩,⟨(R Z1039 u92 92),Z4152,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u100 Z1799 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z518,Z3884,Z518,Z518⟩,Z1199,(R u101 Z2000 101),Z2910⟩,⟨⟨Z697,Z3967,Z697,Z697⟩,Z1386,(R u101 Z2313 101),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3514,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z929,Z4071,Z929,Z929⟩,Z1606,Z2639⟩,⟨⟨(R Z348 u69 69),Z3782,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1077 21),(R (R u100 Z1866 100) u108 108),Z2793⟩,⟨⟨Z547,Z3911,Z547,Z547⟩,Z1224,(R Z2061 u112 112),(R u121 Z2934 121)⟩,⟨⟨Z751,Z3987,Z751,Z751⟩,(R u85 Z1490 85),Z2349,Z3193⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3570,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z967,Z4094,Z967,Z967⟩,Z1647,Z2662⟩,⟨⟨(R u1 Z408 1),Z3825,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1129,Z1905,(R u63 Z2826 63)⟩,⟨⟨(R u44 Z574 44),(R Z3931 u112 112),(R u44 Z574 44),(R u44 Z574 44)⟩,(R u57 Z1251 57),(R u42 Z2135 42),(R u57 Z2950 57)⟩,⟨⟨Z786,Z4010,Z786,Z786⟩,Z1520,(R u63 Z2401 63),(R u63 (R Z3237 u59 59) 63)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3620,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z990,(R Z4134 u112 112),Z990,Z990⟩,(R u101 (R u65 Z1703 65) 101),Z2686⟩,⟨⟨Z473,Z3861,Z473,Z473⟩,(R u85 Z1168 85),(R u101 Z1940 101),(R Z2883 u64 64)⟩,⟨⟨Z622,Z3948,Z622,Z622⟩,Z1313,(R u44 (R u42 Z2224 42) 44),(R u121 Z3039 121)⟩,⟨⟨Z814,Z4030,Z814,Z814⟩,Z1544,Z2488,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3465,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z899,(R Z4056 u112 112),Z899,Z899⟩,Z1580,Z2592⟩,⟨⟨Z291,Z3735,Z291,Z291⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4157,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1809,Z2765⟩,⟨⟨Z528,Z3896,Z528,Z528⟩,Z1206,Z2020,(R u57 Z2918 57)⟩,⟨⟨Z712,Z3973,Z712,Z712⟩,(R Z1391 u92 92),(R u42 Z2330 42),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z934,Z4075,Z934,Z934⟩,(R Z1627 u28 28),Z2644⟩,⟨⟨Z358,Z3787,Z358,Z358⟩,(R u21 Z1083 21),(R u37 Z1879 37),Z2797⟩,⟨⟨Z554,Z3916,Z554,Z554⟩,Z1228,(R u57 (R u42 Z2074 42) 57),(R u121 Z2938 121)⟩,⟨⟨Z770,Z3992,Z770,Z770⟩,Z1503,(R (R Z2378 u106 106) u112 112),Z3205⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3577,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z971,Z4098,Z971,Z971⟩,(R Z1654 u92 92),(R Z2673 u36 36)⟩,⟨⟨(R u65 Z440 65),Z3829,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1140 21),(R u37 Z1909 37),Z2842⟩,⟨⟨Z592,Z3935,Z592,Z592⟩,(R u121 Z1271 121),(R u44 Z2174 44),(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨Z792,Z4014,Z792,Z792⟩,Z1529,(R (R Z2429 u112 112) u127 127),Z3308⟩⟩,⟨⟨⟨Z178,Z3649,Z178,Z178⟩,⟨Z1012,(R Z4138 u112 112),Z1012,Z1012⟩,(R u42 Z1732 42),(R u100 Z2690 100)⟩,⟨⟨(R u42 Z479 42),Z3868,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1180,(R u37 Z1959 37),Z2888⟩,⟨⟨Z648,Z3954,Z648,Z648⟩,(R Z1337 u92 92),(R u44 Z2230 44),(R (R (R Z3074 u28 28) u59 59) u64 64)⟩,⟨⟨(R Z825 u112 112),Z4035,(R Z825 u112 112),(R Z825 u112 112)⟩,Z1553,Z2541,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3493,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z920,Z4060,Z920,Z920⟩,Z1587,Z2598⟩,⟨⟨(R Z298 u69 69),Z3761,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1064 85),Z4163,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u100 Z1845 100),Z2770⟩,⟨⟨Z534,Z3900,Z534,Z534⟩,Z1216,(R Z2034 u36 36),(R u57 Z2926 57)⟩,⟨⟨Z721,Z3978,Z721,Z721⟩,(R u21 Z1449 21),Z2339,Z3167⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3540,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z944,Z4084,Z944,Z944⟩,(R (R Z1631 u28 28) u64 64),Z2648⟩,⟨⟨Z399,Z3797,Z399,Z399⟩,(R u85 Z1106 85),(R u101 Z1891 101),Z2806⟩,⟨⟨Z558,Z3921,Z558,Z558⟩,Z1232,(R Z2112 u106 106),(R u121 Z2942 121)⟩,⟨⟨Z775,(R Z4000 u112 112),Z775,Z775⟩,Z1511,(R u63 Z2388 63),Z3209⟩⟩,⟨⟨⟨Z147,Z3602,Z147,Z147⟩,⟨Z981,Z4125,Z981,Z981⟩,(R Z1658 u92 92),Z2677⟩,⟨⟨(R u65 Z447 65),Z3833,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1144 21),(R u37 Z1913 37),(R Z2856 u127 127)⟩,⟨⟨(R Z613 u108 108),Z3940,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1282,(R Z2196 u59 59),(R u121 Z2974 121)⟩,⟨⟨Z797,Z4020,Z797,Z797⟩,Z1536,(R u44 Z2436 44),Z3317⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3665,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1021,Z4143,Z1021,Z1021⟩,(R u100 Z1754 100),Z2695⟩,⟨⟨Z496,Z3876,Z496,Z496⟩,Z1189,(R u37 Z1970 37),Z2900⟩,⟨⟨Z660,Z3958,Z660,Z660⟩,Z1341,(R u44 (R u42 Z2239 42) 44),(R Z3100 u92 92)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4041 u112 112),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1559,Z2563,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3437,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4046,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1565,Z2583⟩,⟨⟨Z247,Z3710,Z247,Z247⟩,⟨(R Z1036 u92 92),Z4149,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R Z1787 u36 36),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z510 u106 106),Z3881,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1195,(R u101 Z1995 101),Z2907⟩,⟨⟨Z671,Z3964,Z671,Z671⟩,(R Z1367 u59 59),Z2299,Z3105⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3509,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z925,Z4066,Z925,Z925⟩,(R Z1603 u127 127),(R Z2619 u59 59)⟩,⟨⟨Z331,Z3776,Z331,Z331⟩,(R u85 Z1073 85),(R u100 Z1854 100),Z2790⟩,⟨⟨Z544,Z3908,Z544,Z544⟩,Z1221,(R u100 Z2050 100),(R u121 Z2931 121)⟩,⟨⟨Z747,Z3984,Z747,Z747⟩,(R u85 Z1482 85),Z2345,Z3183⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z957,Z4089,Z957,Z957⟩,Z1641,Z2656⟩,⟨⟨Z404,Z3817,Z404,Z404⟩,(R u85 Z1111 85),(R u101 Z1898 101),(R u63 Z2815 63)⟩,⟨⟨Z567,Z3926,Z567,Z567⟩,(R u57 Z1242 57),(R u44 (R u42 Z2128 42) 44),(R u57 Z2947 57)⟩,⟨⟨Z781,Z4006,Z781,Z781⟩,Z1516,(R u63 Z2394 63),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3617,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z986,Z4130,Z986,Z986⟩,(R u37 (R u1 Z1678 1) 37),(R u100 Z2683 100)⟩,⟨⟨(R u42 Z469 42),Z3858,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u85 Z1159 85),(R u101 Z1937 101),Z2875⟩,⟨⟨Z618,Z3945,Z618,Z618⟩,(R Z1310 u28 28),(R Z2219 u108 108),(R u121 Z3027 121)⟩,⟨⟨Z808,Z4027,Z808,Z808⟩,Z1541,(R u44 Z2446 44),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z896,Z4051,Z896,Z896⟩,(R u63 Z1571 63),Z2589⟩,⟨⟨Z284,Z3722,Z284,Z284⟩,⟨(R Z1040 u92 92),Z4154,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u100 Z1800 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z520,Z3885,Z520,Z520⟩,Z1200,Z2009,Z2911⟩,⟨⟨Z698,Z3968,Z698,Z698⟩,(R Z1388 u92 92),(R u101 Z2317 101),(R u63 (R u57 Z3117 57) 63)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3515,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z930,Z4072,Z930,Z930⟩,Z1608,Z2641⟩,⟨⟨(R Z349 u69 69),Z3783,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1078 21),(R (R u100 Z1868 100) u108 108),Z2794⟩,⟨⟨Z548,Z3913,Z548,Z548⟩,Z1225,Z2064,(R u121 Z2935 121)⟩,⟨⟨Z753,Z3988,Z753,Z753⟩,Z1496,Z2365,Z3198⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z968,Z4095,Z968,Z968⟩,Z1648,Z2665⟩,⟨⟨(R u1 Z411 1),Z3826,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1130 21),(R u37 Z1906 37),Z2829⟩,⟨⟨(R u44 Z578 44),Z3932,(R u44 Z578 44),(R u44 Z578 44)⟩,Z1256,(R u42 Z2142 42),(R u57 Z2951 57)⟩,⟨⟨Z787,Z4011,Z787,Z787⟩,Z1524,(R u63 Z2402 63),Z3301⟩⟩,⟨⟨⟨Z175,Z3635,Z175,Z175⟩,⟨Z992,(R Z4135 u112 112),Z992,Z992⟩,(R u101 (R u65 Z1704 65) 101),(R u100 Z2687 100)⟩,⟨⟨(R u42 Z475 42),Z3862,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u85 Z1169 85),(R u101 Z1941 101),(R Z2884 u64 64)⟩,⟨⟨(R Z643 u5 5),Z3951,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1314 u28 28),(R u44 (R u42 Z2226 42) 44),(R u121 Z3040 121)⟩,⟨⟨Z815,Z4031,Z815,Z815⟩,Z1545,(R u57 Z2490 57),Z3331⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3467,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z901,Z4057,Z901,Z901⟩,Z1582,Z2593⟩,⟨⟨Z293,Z3756,Z293,Z293⟩,⟨(R u85 Z1060 85),Z4158,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1810,Z2766⟩,⟨⟨Z529,Z3897,Z529,Z529⟩,Z1213,Z2025,(R u57 Z2923 57)⟩,⟨⟨Z718,Z3974,Z718,Z718⟩,(R Z1392 u92 92),Z2332,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z87,Z3522,Z87,Z87⟩,⟨Z936,Z4076,Z936,Z936⟩,(R (R Z1628 u28 28) u64 64),Z2645⟩,⟨⟨Z359,Z3789,Z359,Z359⟩,(R u21 Z1085 21),(R u37 (R Z1888 u5 5) 37),Z2801⟩,⟨⟨Z555,Z3918,Z555,Z555⟩,Z1229,(R u121 Z2102 121),(R u121 Z2939 121)⟩,⟨⟨Z771,Z3997,Z771,Z771⟩,Z1504,(R (R Z2381 u106 106) u112 112),Z3206⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z972,Z4099,Z972,Z972⟩,(R Z1655 u92 92),Z2674⟩,⟨⟨(R u65 Z441 65),Z3830,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1141 21),(R u37 Z1910 37),Z2851⟩,⟨⟨Z596,Z3936,Z596,Z596⟩,(R u121 Z1274 121),(R u44 Z2175 44),(R u57 Z2955 57)⟩,⟨⟨Z793,Z4017,Z793,Z793⟩,Z1530,(R (R Z2431 u112 112) u127 127),(R (R Z3311 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3651,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1013 u28 28),(R Z4139 u112 112),(R Z1013 u28 28),(R Z1013 u28 28)⟩,(R Z1735 u36 36),Z2691⟩,⟨⟨Z486,Z3873,Z486,Z486⟩,Z1182,(R u37 Z1960 37),Z2889⟩,⟨⟨Z650,Z3955,Z650,Z650⟩,(R Z1338 u92 92),(R u44 Z2233 44),Z3083⟩,⟨⟨(R Z827 u112 112),Z4036,(R Z827 u112 112),(R Z827 u112 112)⟩,Z1554,Z2551,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3495,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z921,Z4061,Z921,Z921⟩,Z1591,(R Z2615 u59 59)⟩,⟨⟨Z300,Z3762,Z300,Z300⟩,⟨(R u85 Z1065 85),Z4165,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u100 Z1847 100),Z2771⟩,⟨⟨Z539,Z3901,Z539,Z539⟩,Z1217,(R u100 Z2043 100),(R u57 Z2927 57)⟩,⟨⟨Z722,Z3979,Z722,Z722⟩,(R u21 Z1452 21),(R u42 Z2340 42),(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3545,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z945,(R Z4085 u112 112),Z945,Z945⟩,(R (R Z1632 u28 28) u64 64),Z2649⟩,⟨⟨Z400,Z3799,Z400,Z400⟩,(R u85 Z1107 85),(R u101 Z1892 101),(R u63 Z2811 63)⟩,⟨⟨Z559,Z3922,Z559,Z559⟩,Z1233,(R u44 (R u42 Z2118 42) 44),(R u121 Z2943 121)⟩,⟨⟨Z776,Z4001,Z776,Z776⟩,Z1512,Z2389,Z3210⟩⟩,⟨⟨⟨Z149,Z3613,Z149,Z149⟩,⟨Z982,Z4126,Z982,Z982⟩,Z1659,Z2678⟩,⟨⟨(R u65 Z449 65),Z3835,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1145 21),(R u101 Z1932 101),(R Z2858 u127 127)⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z3941,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1288,Z2211,(R u121 Z2976 121)⟩,⟨⟨Z798,Z4021,Z798,Z798⟩,Z1537,Z2437,Z3318⟩⟩,⟨⟨⟨Z184,Z3668,Z184,Z184⟩,⟨Z1022,Z4144,Z1022,Z1022⟩,Z1757,Z2700⟩,⟨⟨Z497,Z3877,Z497,Z497⟩,Z1190,(R u37 Z1972 37),Z2901⟩,⟨⟨(R Z665 u69 69),Z3959,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z1363 u28 28) u59 59),(R u44 Z2242 44),(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4042,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u63 Z1560 63),Z2565,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3446,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4047,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u63 Z1566 63),Z2586⟩,⟨⟨Z258,Z3713,Z258,Z258⟩,⟨(R Z1037 u92 92),Z4150,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u100 Z1796 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z512,Z3882,Z512,Z512⟩,Z1196,(R u101 Z1996 101),Z2908⟩,⟨⟨Z694,Z3965,Z694,Z694⟩,Z1378,(R u101 Z2304 101),(R u63 (R u57 Z3106 57) 63)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3510,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,Z4069,Z926,Z926⟩,(R Z1604 u127 127),(R Z2620 u59 59)⟩,⟨⟨Z334,Z3778,Z334,Z334⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z1856 100),Z2791⟩,⟨⟨Z545,(R Z3909 u112 112),Z545,Z545⟩,Z1222,Z2053,(R u121 Z2932 121)⟩,⟨⟨Z748,Z3985,Z748,Z748⟩,(R u85 Z1487 85),(R u42 Z2346 42),(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3568,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z959,Z4090,Z959,Z959⟩,Z1642,Z2658⟩,⟨⟨Z405,Z3820,Z405,Z405⟩,(R u85 Z1112 85),(R u101 Z1901 101),(R u63 Z2823 63)⟩,⟨⟨(R u44 Z569 44),Z3927,(R u44 Z569 44),(R u44 Z569 44)⟩,(R u57 Z1245 57),(R u44 (R u42 Z2130 42) 44),(R u57 Z2948 57)⟩,⟨⟨Z783,Z4008,Z783,Z783⟩,Z1518,(R u63 Z2398 63),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨Z172,Z3618,Z172,Z172⟩,⟨Z988,Z4131,Z988,Z988⟩,(R u101 (R u65 Z1692 65) 101),Z2684⟩,⟨⟨Z471,Z3859,Z471,Z471⟩,(R u85 Z1166 85),(R u101 Z1938 101),(R Z2880 u64 64)⟩,⟨⟨Z619,Z3946,Z619,Z619⟩,(R Z1311 u28 28),(R Z2220 u108 108),(R u121 Z3028 121)⟩,⟨⟨Z809,Z4028,Z809,Z809⟩,Z1542,(R u44 Z2448 44),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3458,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z4052,Z897,Z897⟩,(R u63 Z1572 63),Z2590⟩,⟨⟨Z287,Z3727,Z287,Z287⟩,⟨(R Z1041 u92 92),Z4155,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u100 Z1801 100),Z2753⟩,⟨⟨Z522,Z3886,Z522,Z522⟩,Z1201,Z2011,(R u57 Z2915 57)⟩,⟨⟨Z701,Z3971,Z701,Z701⟩,(R Z1389 u92 92),Z2325,(R u63 (R u57 Z3118 57) 63)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z932,Z4073,Z932,Z932⟩,Z1609,Z2642⟩,⟨⟨(R Z350 u69 69),Z3784,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 Z1080 21),(R (R u100 Z1869 100) u108 108),Z2795⟩,⟨⟨Z550,Z3914,Z550,Z550⟩,Z1226,(R u57 (R u42 Z2067 42) 57),(R u121 Z2936 121)⟩,⟨⟨Z755,Z3990,Z755,Z755⟩,Z1500,Z2375,Z3199⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z969,Z4096,Z969,Z969⟩,Z1652,(R Z2668 u36 36)⟩,⟨⟨(R u65 Z434 65),Z3827,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1131 21),(R u37 Z1907 37),Z2838⟩,⟨⟨(R u44 Z583 44),Z3933,(R u44 Z583 44),(R u44 Z583 44)⟩,(R u121 Z1265 121),Z2170,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨Z789,Z4012,Z789,Z789⟩,Z1525,Z2421,Z3303⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3644,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1010 u28 28),(R Z4136 u112 112),(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1712,Z2688⟩,⟨⟨Z476,Z3864,Z476,Z476⟩,(R u85 Z1170 85),Z1957,(R Z2885 u64 64)⟩,⟨⟨Z645,(R Z3952 u112 112),Z645,Z645⟩,(R Z1335 u92 92),(R u44 (R u42 Z2227 42) 44),(R u121 Z3041 121)⟩,⟨⟨Z817,Z4032,Z817,Z817⟩,Z1546,(R u121 Z2516 121),Z3333⟩⟩⟩,⟨⟨⟨⟨Z35,Z3473,Z35,Z35⟩,⟨Z903,Z4058,Z903,Z903⟩,Z1584,Z2594⟩,⟨⟨(R Z296 u69 69),Z3758,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1061 85),Z4159,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1811,Z2767⟩,⟨⟨Z531,Z3898,Z531,Z531⟩,Z1214,Z2026,(R u57 Z2924 57)⟩,⟨⟨Z719,Z3976,Z719,Z719⟩,Z1393,(R u42 Z2335 42),(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z88,Z3524,Z88,Z88⟩,⟨Z941,Z4077,Z941,Z941⟩,(R (R Z1629 u28 28) u64 64),Z2646⟩,⟨⟨Z370,Z3791,Z370,Z370⟩,(R u85 Z1103 85),(R u101 Z1889 101),Z2802⟩,⟨⟨Z556,Z3919,Z556,Z556⟩,Z1230,(R u121 Z2106 121),(R u121 Z2940 121)⟩,⟨⟨Z772,Z3998,Z772,Z772⟩,Z1507,Z2382,Z3207⟩⟩,⟨⟨⟨Z139,Z3579,Z139,Z139⟩,⟨Z979,Z4100,Z979,Z979⟩,Z1656,Z2675⟩,⟨⟨(R u65 Z443 65),Z3831,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1142 21),(R u37 Z1911 37),(R Z2853 u127 127)⟩,⟨⟨Z602,Z3937,Z602,Z602⟩,(R u121 Z1277 121),(R u44 Z2177 44),(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨Z794,Z4018,Z794,Z794⟩,Z1532,(R (R Z2432 u112 112) u127 127),(R (R Z3314 u112 112) u127 127)⟩⟩,⟨⟨⟨Z181,Z3661,Z181,Z181⟩,⟨(R Z1014 u28 28),Z4141,(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R u100 Z1750 100),(R u100 Z2692 100)⟩,⟨⟨Z488,Z3874,Z488,Z488⟩,Z1187,(R u37 Z1961 37),Z2893⟩,⟨⟨Z651,Z3956,Z651,Z651⟩,Z1339,(R u44 (R u42 Z2235 42) 44),Z3089⟩,⟨⟨Z830,Z4037,Z830,Z830⟩,(R u63 Z1557 63),Z2554,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3500,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z922,Z4062,Z922,Z922⟩,Z1596,(R Z2616 u59 59)⟩,⟨⟨Z308,Z3763,Z308,Z308⟩,(R u85 Z1066 85),(R u100 Z1848 100),Z2776⟩,⟨⟨Z541,Z3902,Z541,Z541⟩,Z1218,(R u100 Z2044 100),(R u57 Z2928 57)⟩,⟨⟨Z723,Z3981,Z723,Z723⟩,(R u21 Z1461 21),(R u42 Z2341 42),(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3557,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z946,(R Z4086 u112 112),Z946,Z946⟩,Z1634,Z2651⟩,⟨⟨Z401,Z3800,Z401,Z401⟩,(R u85 Z1108 85),(R u101 Z1894 101),Z2812⟩,⟨⟨Z560,Z3923,Z560,Z560⟩,Z1234,(R u44 (R u42 Z2119 42) 44),(R u121 Z2944 121)⟩,⟨⟨Z777,Z4002,Z777,Z777⟩,Z1513,(R u63 Z2390 63),(R u63 Z3227 63)⟩⟩,⟨⟨⟨Z153,Z3614,Z153,Z153⟩,⟨Z983,Z4127,Z983,Z983⟩,(R u37 (R u1 Z1666 1) 37),(R u100 Z2679 100)⟩,⟨⟨Z455,Z3839,Z455,Z455⟩,Z1154,(R u101 Z1934 101),Z2859⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z3942,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1293,Z2214,(R u121 Z2977 121)⟩,⟨⟨Z804,Z4024,Z804,Z804⟩,Z1538,Z2439,Z3319⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3670,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1025,Z4145,Z1025,Z1025⟩,(R Z1763 u106 106),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z499,Z3878,Z499,Z499⟩,Z1191,(R u101 Z1985 101),Z2902⟩,⟨⟨(R Z666 u69 69),Z3961,(R Z666 u69 69),(R Z666 u69 69)⟩,(R (R Z1364 u28 28) u59 59),(R u44 (R Z2248 u36 36) 44),(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4043,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1561,Z2566,Z3424⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
