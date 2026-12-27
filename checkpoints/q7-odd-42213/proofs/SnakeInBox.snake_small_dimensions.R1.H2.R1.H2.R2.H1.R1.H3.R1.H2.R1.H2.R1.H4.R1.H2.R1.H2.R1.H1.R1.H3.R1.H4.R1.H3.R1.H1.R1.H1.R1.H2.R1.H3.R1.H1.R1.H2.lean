import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2711886 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1387141674136010772) (lf 6510321697) (lf 3490145)) (node (lf 1220629) (lf 105015911309471) (lf 68726792429645) (lf 100066027552796)) (node (lf 8191210140627843104918) (lf 5167947789) (lf 2039989) (lf 8191210140627843104918)) (node (lf 8560118009301034107016) (lf 6510272597) (lf 3350935) (lf 8560118009301034107016))) (node (node (lf 7231862348606289805445) (lf 101717107974313) (lf 13134568224772871192612) (lf 3342703)) (node (lf 30238650327047) (lf 55531042086981) (lf 69826572574823) (lf 117659958689846)) (node (lf 55528357437477) (lf 7449862223) (lf 7986667575) (lf 55528357437477)) (node (lf 11611185293) (lf 68725987057693) (lf 3522857) (lf 11611185293))) (node (node (lf 92918464454791) (lf 8389107771) (lf 66527500755045) (lf 3219847)) (node (lf 50029859676187) (lf 15503843527) (lf 1144046262788341966) (lf 131956697071716)) (node (lf 56628540153895) (lf 16174948559) (lf 14093884496544902529118) (lf 56628540153895)) (node (lf 11745419407) (lf 139103053652125) (lf 3408183) (lf 11745419407))) (node (node (lf 96217938927759) (lf 1135011022429913260) (lf 136904835915945) (lf 1277980)) (node (lf 88521223397525) (lf 127556637982856) (lf 9445818464107210014896) (lf 88521223397525)) (node (lf 1035927981531652230) (lf 1744981) (lf 141304358969569) (lf 1035927981531652230)) (node (lf 132503030849705) (lf 123710025162911) (lf 3162439) (lf 132503030849705)))) (node (node (node (lf 9798992004) (lf 11437512784544503578662) (lf 1153045214564941984) (lf 3424613)) (node (lf 46732801122309) (lf 140200551833775) (lf 139104396091621) (lf 139648446742556)) (node (lf 2214846481) (lf 15906513101) (lf 1876181) (lf 2214846481)) (node (lf 1532077) (lf 1794139) (lf 3383707) (lf 1532077))) (node (node (lf 4764917767) (lf 101717040857256) (lf 108203214782563847118798886) (lf 3539313)) (node (lf 100615985488019) (lf 14295867589) (lf 69826572574767) (lf 131953610063926)) (node (lf 55528894275589) (lf 14966972615) (lf 8523849851) (lf 55528894275589)) (node (lf 4228259887) (lf 105180088500219139439820828) (lf 3260715) (lf 4228259887))) (node (node (lf 9731907717) (lf 4094074909) (lf 66527500754985) (lf 3441021)) (node (lf 120407060603027) (lf 15503777927) (lf 1974385) (lf 131956831289446)) (node (lf 10846928735012546469894) (lf 132505178595473) (lf 14093884494345342271550) (lf 10846928735012546469894)) (node (lf 16040452239) (lf 69825498701903) (lf 3522871) (lf 16040452239))) (node (node (lf 97317584773257) (lf 8523341883) (lf 15638241449) (lf 1490998)) (node (lf 8117414157133615939732) (lf 745551) (lf 1007735) (lf 8117414157133615939732)) (node (lf 10920940888539839889416) (lf 6241820693) (lf 141303956250849) (lf 10920940888539839889416)) (node (lf 132503030833297) (lf 140202699612375) (lf 3293515) (lf 132503030833297)))) (node (node (node (lf 10000343173) (lf 105015777091751) (lf 6913040483) (lf 3408231)) (node (lf 117110136283283) (lf 1144019321196232862) (lf 139104396091565) (lf 125354929586206)) (node (lf 6509830161) (lf 15906611405) (lf 8121147495) (lf 6509830161)) (node (lf 3288703013) (lf 14967070875) (lf 3277079) (lf 3288703013))) (node (node (lf 11208302727) (lf 4228358203) (lf 131407143297191) (lf 3252619)) (node (lf 118208171532423) (lf 15369543813) (lf 13503521126143398363182) (lf 126458065109076)) (node (lf 125905692598437) (lf 16040714383) (lf 8523833403) (lf 125905692598437)) (node (lf 7449468967) (lf 121510733455517) (lf 3326257) (lf 7449468967))) (node (node (lf 86321394720901) (lf 68723570810925) (lf 66528037642281) (lf 3359103)) (node (lf 1286173) (lf 14027382981) (lf 13577312605488510992432) (lf 136355548954736)) (node (lf 100616656707719) (lf 132506252353741) (lf 140754603065566) (lf 100616656707719)) (node (lf 7583703087) (lf 69825364418591) (lf 3375425) (lf 7583703087))) (node (node (lf 7674638256168252850316) (lf 4228243487) (lf 16712016041) (lf 1867876)) (node (lf 1302559) (lf 1794255) (lf 1007699) (lf 1302559)) (node (lf 101716705222823) (lf 1761367) (lf 3162371) (lf 101716705222823)) (node (lf 3959857203) (lf 122609976598687) (lf 3391829) (lf 3959857203)))) (node (node (node (lf 13221601413) (lf 104465954168982) (lf 59930162274341) (lf 3309933)) (node (lf 117110136283269) (lf 175926021685280) (lf 1080994217999302828) (lf 139648580960286)) (node (lf 123705863938193) (lf 5436465223) (lf 8523800663) (lf 123705863938193)) (node (lf 7315234853) (lf 68725718605909) (lf 3309861) (lf 7315234853))) (node (node (lf 11208417415) (lf 12819325083) (lf 1071984270166769830) (lf 3449251)) (node (lf 963857191810515078) (lf 56630687948871) (lf 140203907735727) (lf 125358687682646)) (node (lf 1026919682631049348) (lf 62128917192721) (lf 1711436586065559612) (lf 1026919682631049348)) (node (lf 91277957943850287122137102) (lf 139103322218701) (lf 3473717) (lf 91277957943850287122137102))) (node (node (lf 112710479126669) (lf 139100906021021) (lf 136905372803303) (lf 3473791)) (node (lf 51129237020685) (lf 15637995657) (lf 141303419363537) (lf 139654620758136)) (node (lf 127005875364007) (lf 16174948497) (lf 140203706269886) (lf 127005875364007)) (node (lf 7583703081) (lf 140202833862875) (lf 3522881) (lf 7583703081))) (node (node (lf 10134659219) (lf 69823216672815) (lf 62129722662989) (lf 2064508)) (node (lf 105014166282391) (lf 6241787981) (lf 13651140118577370775602) (lf 105014166282391)) (node (lf 101716705222793) (lf 14899929238) (lf 3252619) (lf 101716705222793)) (node (lf 1482805) (lf 1843297) (lf 3342685) (lf 1482805))))) (node (node (node (node (lf 1106053) (lf 846777897163456660) (lf 12986944728738600452128) (lf 3514795)) (node (lf 29139004465171) (lf 140200551866551) (lf 68726792429613) (lf 123155772080156)) (node (lf 8191210140627843072142) (lf 7315628109) (lf 2072805) (lf 8191210140627843072142)) (node (lf 385069) (lf 8120885333) (lf 3416479) (lf 385069))) (node (node (lf 1105927) (lf 136901614297269) (lf 1062977070777794724) (lf 3375473)) (node (lf 47832447049751) (lf 55531042021381) (lf 62129856897103) (lf 123157516910646)) (node (lf 29139809902597) (lf 14027448519) (lf 2039929) (lf 29139809902597)) (node (lf 15906218149) (lf 68725718556749) (lf 3162411) (lf 15906218149))) (node (node (lf 9731907719) (lf 68723570860085) (lf 57731273498665) (lf 3375485)) (node (lf 87421711769747) (lf 13893165191) (lf 1080995317645164718) (lf 136354743648356)) (node (lf 56627600613383) (lf 14027448465) (lf 14093884496544902529086) (lf 56627600613383)) (node (lf 16040452263) (lf 1826911) (lf 3424567) (lf 16040452263))) (node (node (lf 113810124972175) (lf 1564735) (lf 15638257833) (lf 1294366)) (node (lf 103914654638235) (lf 127557309087880) (lf 8892402629997261095088) (lf 103914654638235)) (node (lf 1384489) (lf 5704933397) (lf 141304358904033) (lf 1384489)) (node (lf 132503030849681) (lf 140202833862863) (lf 3162443) (lf 132503030849681)))) (node (node (node (lf 1409359877) (lf 11437512784544503578646) (lf 9445746397716005126304) (lf 3457381)) (node (lf 10182981046450943836164) (lf 140200551833759) (lf 132507057823949) (lf 92369580261406)) (node (lf 6509830175) (lf 14832738501) (lf 1876149) (lf 6509830175)) (node (lf 1532079) (lf 6376104027) (lf 3457297) (lf 1532079))) (node (node (lf 4765048839) (lf 136351858475188) (lf 108203214755541699262988326) (lf 3359091)) (node (lf 118208171532435) (lf 15369609413) (lf 69826438291535) (lf 136351656640566)) (node (lf 10773348923201055662084) (lf 16040714439) (lf 8389615707) (lf 10773348923201055662084)) (node (lf 7449485359) (lf 123709890978005) (lf 3309867) (lf 7449485359))) (node (node (lf 11342520453) (lf 8389107765) (lf 66528037642341) (lf 3473789)) (node (lf 120409073885339) (lf 127008023109831) (lf 62129856946225) (lf 136354877866086)) (node (lf 10847144907794660253702) (lf 15101206733) (lf 141304358887647) (lf 10847144907794660253702)) (node (lf 1450033) (lf 53332689936415) (lf 3522875) (lf 1450033))) (node (node (lf 6493974569610265067656) (lf 4228309039) (lf 16712081641) (lf 1736788)) (node (lf 8117414157133615939724) (lf 181425459019852) (lf 974947) (lf 8117414157133615939724)) (node (lf 10920940892388331929608) (lf 51132995510293) (lf 1157564759124410608) (lf 10920940892388331929608)) (node (lf 132503030800529) (lf 122610245099679) (lf 3342667) (lf 132503030800529)))) (node (node (node (lf 11074084997) (lf 105015777091735) (lf 1876069) (lf 3424615)) (node (lf 99516339626117) (lf 4228358193) (lf 132507057627309) (lf 126454441230366)) (node (lf 88521357631633) (lf 15906480269) (lf 8121147479) (lf 88521357631633)) (node (lf 4094042157) (lf 122060556427418) (lf 3490077) (lf 4094042157))) (node (node (lf 13355786375) (lf 94905178124558541550665754) (lf 130857454854342) (lf 3375481)) (node (lf 118209782210711) (lf 117111747289221) (lf 140203907735783) (lf 136353669906516)) (node (lf 99517145063557) (lf 1712209) (lf 2072701) (lf 99517145063557)) (node (lf 4228243471) (lf 139103053766813) (lf 3375413) (lf 4228243471))) (node (node (lf 95117487743109) (lf 68723570810909) (lf 132506789404901) (lf 3383707)) (node (lf 18143888236565) (lf 13356277897) (lf 13577312605488510795824) (lf 138554572243056)) (node (lf 127005875314855) (lf 123709085556881) (lf 140754603065534) (lf 127005875314855)) (node (lf 3288703017) (lf 69825364353055) (lf 3408193) (lf 3288703017))) (node (node (lf 7674638256168252850312) (lf 8523341871) (lf 9150666052579048063144) (lf 1884262)) (node (lf 52229017165851) (lf 14631420108) (lf 1007667) (lf 52229017165851)) (node (lf 97318121824393) (lf 103367511432038389123694614) (lf 3187075) (lf 97318121824393)) (node (lf 3557187603) (lf 140202699579551) (lf 3490133) (lf 3557187603)))) (node (node (node (lf 11074183301) (lf 101167352037526) (lf 13134568226422340206660) (lf 3342701)) (node (lf 810733704834072708) (lf 175926021586976) (lf 1135039063399170220) (lf 125355600674856)) (node (lf 88521290514576) (lf 6376005711) (lf 8523800631) (lf 88521290514576)) (node (lf 7315365933) (lf 68725718605853) (lf 3211559) (lf 7315365933))) (node (node (lf 13355901063) (lf 104466222637210) (lf 130857387475110) (lf 3473785)) (node (lf 963870385950048390) (lf 56630687883271) (lf 140203773452495) (lf 126458199326806)) (node (lf 1368103) (lf 12396716473473078771788) (lf 1711436585126035516) (lf 1368103)) (node (lf 11879702695) (lf 123709890863261) (lf 3506485) (lf 11879702695))) (node (node (lf 95118293049477) (lf 103915996946589) (lf 16175145191) (lf 3506559)) (node (lf 51131384569877) (lf 14027366537) (lf 141303419347177) (lf 139654889193596)) (node (lf 127005875298439) (lf 132506252353681) (lf 141304359002353) (lf 127005875298439)) (node (lf 7583703057) (lf 123710025195679) (lf 3547567) (lf 7583703057))) (node (node (lf 10403094675) (lf 69823216672799) (lf 62129722662957) (lf 2080894)) (node (lf 105014032031895) (lf 7315529805) (lf 2072825) (lf 105014032031895)) (node (lf 6789194545579406164104) (lf 14430027926) (lf 3260675) (lf 6789194545579406164104)) (node (lf 1387141674136125476) (lf 6510338141) (lf 3211615) (lf 1387141674136125476))))) (node (node (node (node (lf 1204357) (lf 1499191) (lf 1153045214564942032) (lf 3375461)) (node (lf 46732801122323) (lf 140200551866527) (lf 13429734148748914294828) (lf 126454307012636)) (node (lf 1318945) (lf 14027432133) (lf 2072789) (lf 1318945)) (node (lf 163831125229612) (lf 8120967255) (lf 3514795) (lf 163831125229612))) (node (node (lf 1543577607) (lf 136901614297257) (lf 1892455) (lf 3457393)) (node (lf 47832446984199) (lf 1459212463857246212) (lf 62129856897071) (lf 125356540198966)) (node (lf 55528894308389) (lf 14966989007) (lf 206716307161192) (lf 55528894308389)) (node (lf 15906218125) (lf 68725718556701) (lf 3195179) (lf 15906218125))) (node (node (lf 11342520455) (lf 68723570860061) (lf 66528037642343) (lf 3391869)) (node (lf 102815008792731) (lf 15503909063) (lf 1144046262788145326) (lf 138553766936676)) (node (lf 56628540203047) (lf 132506252353743) (lf 14093884496544902398014) (lf 56628540203047)) (node (lf 12819226767) (lf 69825498701915) (lf 3473719) (lf 12819226767))) (node (node (lf 927837191354310790) (lf 4228341815) (lf 16175145189) (lf 1376296)) (node (lf 6936696433977169445004) (lf 127557309071496) (lf 9445818464106941382832) (lf 6936696433977169445004)) (node (lf 26940786663461) (lf 46734814781461) (lf 141304224751857) (lf 26940786663461)) (node (lf 97318390276241) (lf 123710025097375) (lf 3195211) (lf 97318390276241)))) (node (node (node (lf 2483101701) (lf 11437512780695877238806) (lf 1153045214564843680) (lf 3539301)) (node (lf 99516339626131) (lf 140200551768223) (lf 132507057823917) (lf 100066161770526)) (node (lf 2214830097) (lf 15906480325) (lf 1745077) (lf 2214830097)) (node (lf 12483674284) (lf 14967087323) (lf 3178773) (lf 12483674284))) (node (node (lf 9597689991) (lf 136351858475176) (lf 108203214782563847118569510) (lf 3391859)) (node (lf 118209782145171) (lf 13758931077) (lf 69826438291503) (lf 138550679928886)) (node (lf 99517413531813) (lf 13893165199) (lf 8389615675) (lf 99517413531813)) (node (lf 4228243495) (lf 139103322218715) (lf 3326251) (lf 4228243495))) (node (node (lf 11342585993) (lf 8389107757) (lf 62129454227497) (lf 3506557)) (node (lf 837756402579759250) (lf 127008023044231) (lf 62129856913457) (lf 138553901154406)) (node (lf 100617059377319) (lf 16174948557) (lf 141304358887615) (lf 100617059377319)) (node (lf 3288719401) (lf 69825498701855) (lf 3277119) (lf 3288719401))) (node (node (lf 7674566190327676371080) (lf 4228309023) (lf 136905372803241) (lf 1753174)) (node (lf 8117414155484147122316) (lf 1695949) (lf 974899) (lf 8117414155484147122316)) (node (lf 10920940892388331913224) (lf 12544200348022960848916) (lf 1157564759124345056) (lf 10920940892388331913224)) (node (lf 1080961229026328744) (lf 140202699612319) (lf 3178833) (lf 1080961229026328744)))) (node (node (node (lf 13221568645) (lf 101717107859607) (lf 59930430971941) (lf 3457383)) (node (lf 117108525670533) (lf 1441185969645944864) (lf 139104127590605) (lf 131951999451166)) (node (lf 123705863954589) (lf 8707854109071898083468) (lf 8121147447) (lf 123705863954589)) (node (lf 7315267629) (lf 1810525) (lf 3522845) (lf 7315267629))) (node (node (lf 10134610055) (lf 12819341499) (lf 130857454854310) (lf 3408249)) (node (lf 118209782145159) (lf 1026937276964839556) (lf 132507192058063) (lf 138552693194836)) (node (lf 125905424130181) (lf 62128917192783) (lf 1711436586065690716) (lf 125905424130181)) (node (lf 7449600047) (lf 123709890928845) (lf 3391797) (lf 7449600047))) (node (node (lf 112709673787525) (lf 68723570745373) (lf 15638257893) (lf 3408255)) (node (lf 51129505521685) (lf 15638077639) (lf 13577312605488242360368) (lf 139654083887216)) (node (lf 127004935774343) (lf 16175079633) (lf 140754602934462) (lf 127004935774343)) (node (lf 7583703085) (lf 105784551419033653416149022) (lf 3440961) (lf 7583703085))) (node (node (lf 7674638256168252833928) (lf 8523341855) (lf 1941613) (lf 1966192)) (node (lf 52229017165847) (lf 1679437) (lf 811059) (lf 52229017165847)) (node (lf 101716168335497) (lf 122609976533143) (lf 3195139) (lf 101716168335497)) (node (lf 3959873587) (lf 140202699514015) (lf 3490135) (lf 3959873587)))) (node (node (node (lf 13221666949) (lf 855785096552431766) (lf 13134568226422340206628) (lf 3211631)) (node (lf 1237015) (lf 175925887369248) (lf 1135037413527748780) (lf 136350717116456)) (node (lf 1351717) (lf 6375989319) (lf 7986798679) (lf 1351717)) (node (lf 15906250925) (lf 68725987057749) (lf 3227943) (lf 15906250925))) (node (node (lf 13356032135) (lf 1548349) (lf 1908841) (lf 3539321)) (node (lf 963870386419851398) (lf 1468220762757849094) (lf 140203773452463) (lf 136353804124246)) (node (lf 30239724216359) (lf 12396644407632502292496) (lf 1153060608667254972) (lf 30239724216359)) (node (lf 16040468655) (lf 139103322218653) (lf 3522869) (lf 16040468655))) (node (node (lf 918828892453707908) (lf 139100905971869) (lf 132506789404841) (lf 3539327)) (node (lf 85837127663781805736280084) (lf 127557309087940) (lf 141303419314353) (lf 85837127663781805736280084)) (node (lf 819750800968704134) (lf 5839167571) (lf 141304359002337) (lf 819750800968704134)) (node (lf 91882494582086001678942224) (lf 123710025162959) (lf 3227973) (lf 91882494582086001678942224))) (node (node (lf 10403111059) (lf 69823216607263) (lf 68727060930637) (lf 86871887822876)) (node (lf 105014031999119) (lf 6241755205) (lf 2040037) (lf 105014031999119)) (node (lf 8560081976655523119240) (lf 122060220711062) (lf 3293443) (lf 8560081976655523119240)) (node (lf 1387141674136125460) (lf 53332690051105) (lf 3318163) (lf 1387141674136125460))))) (node (node (node (node (lf 1204359) (lf 11437260579116744491030) (lf 1013431976714698912) (lf 3391845)) (node (lf 46732801187861) (lf 105015642808479) (lf 13429788191944442740780) (lf 138548935098396)) (node (lf 2214846493) (lf 14832771277) (lf 2072757) (lf 2214846493)) (node (lf 1433773) (lf 8120967253) (lf 3547567) (lf 1433773))) (node (node (lf 2617434119) (lf 136901614280873) (lf 108203214782563847118798918) (lf 3482023)) (node (lf 10256777031044682629126) (lf 1459221259950268420) (lf 69826572574799) (lf 126456051843126)) (node (lf 55528894341157) (lf 16040730831) (lf 140754200363192) (lf 55528894341157)) (node (lf 3288719399) (lf 68725718491165) (lf 3244331) (lf 3288719399))) (node (node (lf 92918464454789) (lf 4094074925) (lf 62129454243881) (lf 3416479)) (node (lf 120407194837147) (lf 14430036103) (lf 1144045712428351662) (lf 139653278580836)) (node (lf 56628540137479) (lf 123709085573265) (lf 14093884496544365527102) (lf 56628540137479)) (node (lf 16040583343) (lf 69825498701911) (lf 3506487) (lf 16040583343))) (node (node (lf 82209907429036952849072140) (lf 4228341791) (lf 132506789388457) (lf 1474612)) (node (lf 8117288054694580748428) (lf 647245) (lf 9445818463007429755056) (lf 8117288054694580748428)) (node (lf 10920940892388331929636) (lf 6241820741) (lf 141304224686305) (lf 10920940892388331929636)) (node (lf 132503030833321) (lf 140202833862815) (lf 3244363) (lf 132503030833321)))) (node (node (node (lf 2483200005) (lf 11437512784544503480342) (lf 1153045214430625952) (lf 3359079)) (node (lf 117108525670547) (lf 860289795624386718) (lf 139104396091597) (lf 123155906297886)) (node (lf 6509830173) (lf 13758931085) (lf 8523817079) (lf 6509830173)) (node (lf 1417261) (lf 14832853147) (lf 3211543) (lf 1417261))) (node (node (lf 10134560903) (lf 136351858458792) (lf 128108608413863) (lf 3539315)) (node (lf 100615985488007) (lf 14295801989) (lf 69826438094895) (lf 139650191573046)) (node (lf 95119098552453) (lf 16040845519) (lf 8523833435) (lf 95119098552453)) (node (lf 3154436111) (lf 123709890977949) (lf 3457327) (lf 3154436111))) (node (node (lf 756683911430455428) (lf 8389107741) (lf 66527500738601) (lf 3539325)) (node (lf 981886983952621714) (lf 1035945575865442438) (lf 13577312605488510992464) (lf 139653412798566)) (node (lf 127005338443943) (lf 14027432081) (lf 141304358756543) (lf 127005338443943)) (node (lf 3288719377) (lf 69825364451359) (lf 3350935) (lf 3288719377))) (node (node (lf 7674638247921714299016) (lf 8523341879) (lf 16175145129) (lf 1835104)) (node (lf 8117414157133615890572) (lf 1794253) (lf 1007715) (lf 8117414157133615890572)) (node (lf 92919941079177) (lf 120960574849172) (lf 1157563659344281824) (lf 92919941079177)) (node (lf 3691421747) (lf 140202699579599) (lf 3211601) (lf 3691421747)))) (node (node (node (lf 10000375941) (lf 104465954168998) (lf 57731139018789) (lf 3539303)) (node (lf 117110136348821) (lf 175926021685296) (lf 1135039063399366828) (lf 138549069316126)) (node (lf 123705863954577) (lf 1695823) (lf 8523800679) (lf 123705863954577)) (node (lf 4094009381) (lf 68725987057755) (lf 3178789) (lf 4094009381))) (node (node (lf 11208351879) (lf 12685107355) (lf 127558852591782) (lf 3424633)) (node (lf 819742003734659206) (lf 1630279) (lf 140203907735759) (lf 139652204838996)) (node (lf 99517413499013) (lf 62128917192781) (lf 1711436586065690684) (lf 99517413499013)) (node (lf 7449468943) (lf 123709890928797) (lf 3424565) (lf 7449468943))) (node (node (lf 95118293082253) (lf 103916399665309) (lf 128108608659625) (lf 3441023)) (node (lf 51131384602653) (lf 14027382921) (lf 13577312604388730732592) (lf 138555109113976)) (node (lf 100617059360903) (lf 15101206673) (lf 1153061708313116862) (lf 100617059360903)) (node (lf 3288670225) (lf 123710025195735) (lf 3473729) (lf 3288670225))) (node (node (lf 1543675923) (lf 69823216705567) (lf 68727060930661) (lf 2031736)) (node (lf 88521357615255) (lf 5436448837) (lf 679987) (lf 88521357615255)) (node (lf 101716168319113) (lf 14899929286) (lf 3227907) (lf 101716168319113)) (node (lf 3691405331) (lf 9371950412022486253726) (lf 3178845) (lf 3691405331)))) (node (node (node (lf 13221798021) (lf 104465886920854) (lf 13134550210374361710628) (lf 3285391)) (node (lf 47832446984211) (lf 1613893) (lf 1957999) (lf 116560447045686)) (node (lf 29140078370853) (lf 7449731143) (lf 7986798647) (lf 29140078370853)) (node (lf 12684992677) (lf 68725987057741) (lf 3309863) (lf 12684992677))) (node (node (lf 1122313) (lf 4094124085) (lf 62129454243941) (lf 3187075)) (node (lf 32437673631771) (lf 14430101703) (lf 140203773255855) (lf 126459138850916)) (node (lf 56628003282983) (lf 15101206735) (lf 2089087) (lf 56628003282983)) (node (lf 12819226791) (lf 121510330736797) (lf 3359031) (lf 12819226791))) (node (node (lf 87420906365063) (lf 139100905906333) (lf 16712016103) (lf 1179664)) (node (lf 85837127663781805736230924) (lf 114362498449544) (lf 9445818464107210014928) (lf 85837127663781805736230924)) (node (lf 1035923583082487942) (lf 5839151123) (lf 141304358969585) (lf 1035923583082487942)) (node (lf 97318524493969) (lf 140202833862871) (lf 3293509) (lf 97318524493969))) (node (node (lf 84672462880915) (lf 96114251522628260181950494) (lf 68727060930605) (lf 98966515908636)) (node (lf 122608365592719) (lf 7315497029) (lf 2040021) (lf 122608365592719)) (node (lf 8560118005452542083208) (lf 122060220711062) (lf 3326211) (lf 8560118005452542083208)) (node (lf 1387137825643986964) (lf 6510338081) (lf 3408225) (lf 1387137825643986964))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b76083826d0531 0x24c09b825b0405 0x24c0998202826f 0x1b7e29485448267) (w 0x392370c51b04f6 0x181a0cfc19f0342 0xfbc1bb41a18c8e 0x1b8e32985be8c0f)) (q (w 0x3b2372c6470c89 0x150a076c30f0616 0x1ec06646e78942 0xf6c17940e181c2) (w 0x23c00446e987ca 0xf8c1ec82f28dd7 0x1bbe0f7820a8ddb 0x194c32846f18146))) (q (q (w 0x58237ac6430de7 0x109a37bc1bf0422 0x194c31946f98822 0x191c2e946fb8ca2) (w 0x1bfe32085e48dfb 0x16262c4862b09f1 0x16da315c28d0319 0x1b8c2d945b78c72)) (q (w 0x1c0e25985528e03 0x862382c4710a4d 0x191c2f847078516 0x1c260a984368be3) (w 0xb1421b470b858a 0x19b438586648e1b 0x1802385c6690ce6 0x1bf42da46018c06)))) (q (q (q (w 0x196c30084028e1f 0x1994231870a8c03 0xb141bd465b8ce6 0x1c461f083788e17) (w 0xfcc389c2c706f9 0x1c5e13785448e2b 0x1742113c2270e09 0x194c32147198ca6)) (q (w 0x1c7637185d08e37 0x29a38fc46b0a4d 0x6bc104458f8b1e 0xaa41b741af8366) (w 0x1c8632986228367 0x17a22c2c5850b25 0x61417585ab0bfa 0x1c8e0a8821a8b27))) (q (q (w 0x22048c0910011 0x4b41014725858e 0x6142c085ac8e4f 0x16d432386348b5b) (w 0x1cae27a841e8e53 0xbca396c2630535 0xb8a397c3b1077e 0x16d2398c2e1060a)) (q (w 0x123c29e47338c8e 0xdea39bc3c10e6b 0x23c1b74739858e 0x19c239dc2a9077e) (w 0x63239ec6750896 0x1c64328473f8506 0x17ca3a0c29b0e33 0x108433845f38c06))))) (q (q (q (q (w 0x1d0e31c86368843 0x1d1e29287458baa 0x194c30747498536 0x1d3629785448e97) (w 0x6123a7c3b90809 0x1c8432845ab8b56 0x1c8619584c68ca3 0xbca3a8c30d09bd)) (q (w 0x103c194838d0616 0x3241c94753881a 0x1d5638e82988193 0x19222dbc5b70c91) (w 0x16dc29c47578c72 0x2423adc2010eb3 0xe8429c40918132 0x1d761df81b28133))) (q (q (w 0x41414e475f85e6 0xb1433647618396 0x1d9637186428ec7 0x190c14c84010a71) (w 0x8242df86530ba2 0x16fe294826f0a36 0x146c29c87650411 0x19a2329c52904de)) (q (w 0x822111c6670446 0x1d54104476584de 0x19123b3c51b04de 0x1da614c86fd8dfa) (w 0x1d8e3b183810cd5 0x1d8a2dfc24b0b7d 0x58c114476389fe 0x1db608586628ed7)))) (q (q (q (w 0x1dbe17586ff0c39 0x18e42e147718962 0x18c42bb45c38cae 0x1dd600085a70ee7) (w 0xbac00087730bcd 0x160c32285388ee7 0x1de60f781fa8eef 0xe4a3bdc4ef0839)) (q (w 0x1d923bec0c70766 0x13d4104477f8a36 0x1e0e0f782088f03 0x1e0a3c2c05900d9) (w 0x97c0c647878a36 0x16042bf425984b2 0x24c046800884bf 0x160630185f48aff))) (q (q (w 0x1e1a2fac5290a69 0x1da429c460384de 0x1e2638782988f0f 0x67426f478b83fa) (w 0x1484378478d89ca 0x137c3c6849c8de3 0x6ec0b8815c8f1f 0x1e4637e853682e3)) (q (w 0x92c3c9c47f0a6d 0x15e42bb80008f2b 0x15e606281008aef 0x14d23cbc4f30419) (w 0x161c2d0479985fe 0x17262c385c88b43 0x6122c3c5870b79 0x169c0c245bd8eea)))))) (q (q (q (q (q (w 0x1dd6277841a8b4f 0x6322f3c5e705d5 0x14ea12bc25b04ae 0x189c312479b8dfa) (w 0x1e7627985448c4b 0x15c400047658eca 0xfb42ac45718ae6 0x1e7e12785388ae7)) (q (w 0x83a3d0c0c705e5 0x81a3d1c52104da 0x832103c20f09da 0x9bc3c3420f83de) (w 0x92c29b47a58a52 0x1d563aa87828f4f 0x14e23d4c05700e1 0x1eb60fe87ab89e6))) (q (q (w 0x160e2c185b50c8a 0x1fa2dac1e900e1 0x1eb2322c08f0186 0x1e0a326c64d0b76) (w 0x1e240fd47af84da 0x1ec613a85448f13 0x17ea3d9c4770a69 0x9822fdc2eb0dfe)) (q (w 0x75c14e4261846e 0x150432884d08dff 0x5740df85528f6b 0x1c040fe47b7807a) (w 0x92c05187a30e03 0x19b4334866303de 0x1fc04086670cf2 0xd2c17282ad0012)))) (q (q (q (w 0xa3c27d82390dda 0x154c09d83e7017a 0x14040a781750aa2 0xf4218842f0f6e) (w 0x2f616287630cde 0x10c405e82110aa5 0x2f633d842f0a4e 0x40c080832d0f41)) (q (w 0xf84203414f8dd2 0x10c614f836e885f 0x19ec2b087630cdd 0x13ac20d40bd817a) (w 0x1ba61e887b089d7 0x7fc3d0c4f50839 0x139418484e08f47 0x138625085408613))) (q (q (w 0x2fe05f80c10b25 0xa42060c6390cad 0x2e23d8c1870312 0x3ba3dbc0050006) (w 0x1d5c30447b980ae 0xdda3dec5370f77 0xf5c1bb47bf87ba 0x1f0e056837a8f83)) (q (w 0x183a3e2c0ad0011 0x11dc21485370e36 0xf410d460f8822 0xcac262471b8076) (w 0x12ac25685928f8f 0x14a4250860e8f93 0x1f2e1e886e08c1f 0x103a3e6c4ef084d))))) (q (q (q (q (w 0x1f461dc87cf8696 0x184a304c6390c11 0x189c30a40c18182 0xd141ee840c8c2b) (w 0x1f561dd840e8fa7 0x1f5e1eb83af0811 0x182a3ecc4770a6d 0x1164293460b8c4e)) (q (w 0x18da3eec5690fb7 0x31411d46378eae 0x1f7e01984368eaf 0x1f86232835509c9) (w 0x1cfa12fc25f0001 0x1044214473f8512 0x1f9616482e28fc7 0x8723f3c3df06f1))) (q (q (w 0x13423f4c13b04c6 0x176c2ec47eb8942 0x1fb6208842a8bb3 0xb8a3f7c5290a71) (w 0x1aa3f8c35508b6 0x184a3f9c031006e 0x14a42a146138c72 0xb2616487f08c73)) (q (w 0x1a02374c5290dd1 0x15523f8c6ad049e 0x1fd6279820b04c6 0x1fde37482750e81) (w 0x1fe60c682850aa9 0x1c5238fc5690e3d 0x145c37347158162 0x1ff628785448ff7)))) (q (q (q (w 0x1ba238bc51b0e2d 0x4540a746e98a32 0x183e21f860e829f 0x1fd23fbc5190fed) (w 0x15f400047f589d2 0x15d62ba80008afb 0x612000c57b0001 0x16940c2457b8b46)) (q (w 0x6162d481848b47 0x8ca0dcc5af0371 0x178c17542338b96 0x16a62f282ea8b4b) (w 0xbaa2d7c5e905d5 0x18b427c42eb8bd6 0x13e631784f88b97 0x162a2e5c6470b95))) (q (q (w 0x189c0dc458b8c4e 0x16562ed85948373 0x1782119c5db0465 0x18fc2bd45db8c7e) (w 0x169631f85a48af7 0x168a2bac6410ae9 0x19042d445a38c82 0x1676318859c8b53)) (q (w 0x22eec6310bb9 0x187c0c240018c3e 0x177e2fe85de830b 0x16ba2bec5fd0af9) (w 0x173c2d845af8bfa 0x173e28b860e8b63 0xa722f0c1250f45 0x1cac0fd45e38e8e))))))) (q (q (q (q (q (q (w 0x9d43a445e5824a 0x17ae15780088bd3 0x17f6124824b0d0d 0x183e0f981f10b79) (w 0x179639981a10bc9 0x11941aa82b105c9 0x18243d081fa8c3f 0x14dc32786490b0e)) (q (w 0x189e092844d08ee 0x18b613680a30415 0x1f2c32e85c90415 0x144c05181ef04f6) (w 0x149439481fc8c5f 0x1d1414c463183de 0x190612485e28c7f 0x9d431fc63f0a49))) (q (q (w 0xd5423782e28c8f 0x1cae17f85928e53 0x1e8613a826d0d5d 0x1b723a4c1db0e91) (w 0x112c36446dd8e8e 0x93c33f47478882 0xd14202467f8496 0x7bc38086f08f47)) (q (w 0x182c20e46f184da 0x189c0fd84ef0b72 0x13cc23b8125089a 0x50c2de46278c4e) (w 0xcdc1754143827e 0x76414e4337866a 0x1df61f5877c8e03 0x23406180ab00fd)))) (q (q (q (w 0x2360fb820a80ff 0x172061c3e905e5 0xf342a4405d861e 0xafc30347cb84f6) (w 0xafc1f883768fff 0x200e27982089003 0x2016028804900e9 0x201e20884a1084d)) (q (w 0x1c4a404c2770a89 0x11dc20d47138162 0x203629487d89017 0x14e239cc0b10e71) (w 0x916122880f8a5a 0x2c605580b10011 0x150a3e2c0b50f89 0x200c408c1a90356))) (q (q (w 0xdda401c1a9034e 0x156c2a84813858a 0x205614585548ab7 0x203a40bc4f50855) (w 0xa4215480f8482 0x6ac0d387e28053 0xa60138028834f 0x1392215c2f70549)) (q (w 0x104420d48198966 0x207616284329037 0x2086259881f88b6 0xa623f6c5110fd9) (w 0x1dd429b482384d2 0x9041338298904b 0x1564259856e84cf 0x12cc21c48278aaa))))) (q (q (q (q (w 0x20ae059821e9053 0x20b615b83c306f9 0x9c414d482f813a 0x20ce29885429063) (w 0x121241ac4b70aa1 0x12c230cc5af0c32 0x90441146218c42 0x20de032806e9047)) (q (w 0x15142a385170961 0x9fe2e6827e9073 0xdda2e6c4b30865 0x2d41bd483b858e) (w 0x1cfc2aa483d858e 0x21062ec8298907f 0x187413485311071 0x151a30ec5a90b26))) (q (q (w 0x1c642a3c54909d2 0x1bcc2a245498536 0x1eee3dd841a8e33 0x27441cc2b706f9) (w 0x211616282e29087 0x1fe23b4c7690fdd 0x1fe62aa8551038e 0x185a423c4b30aa1)) (q (w 0x93c3c348498b92 0x1e4414c47878742 0xf241e285ae8f23 0xf241e285e68b5f) (w 0x12d41608438878b 0x213628d85429097 0x151a3b2c6f30ec9 0x2cc383484f893e)))) (q (q (q (w 0x135e23b84d68e0f 0x82a428c2bf05e5 0xb92429c5d10dc6 0xa72156c34f055a) (w 0x1e6e126847f0f36 0x2242ac34305c5 0x70c0ae48578156 0xab242cc4370866)) (q (w 0x5416e42ad8092 0xad416e401585c6 0x15440e384c290b7 0x274103485d8aaa) (w 0xb1c05a837c90bf 0x218e294854090c3 0x1c2432c4b70f1d 0x154a433c1e300c2))) (q (q (w 0xb8a434c4b9051a 0x73c418486b856e 0x69e0d3829a9063 0x147c13581450411) (w 0x21be0a3820c90db 0x10d2438c3e906ed 0x2f629f8433017a 0xf94439c33f0819)) (q (w 0x128429487b490eb 0xca416747b58a2e 0x21e623b882490ef 0x1f7a43dc5f306d9) (w 0x92c43c47df8062 0x11dc3dd853a90f3 0x12842a347bb8496 0x21fe13a83cd10fb)))))) (q (q (q (q (q (w 0x57a440c7630865 0x145c27048838072 0x202e208880a89c3 0x12842708651099d) (w 0x22160dd815e8ca3 0x150a443c35509cd 0x10fc20e48898182 0xd54206488b8822)) (q (w 0x223e1258626911b 0xdba448c3550809 0x101a449c095055e 0x102a44ac11906ae) (w 0x155a44bc56706b6 0x1fba44cc4b707c6 0x21c0fe489b849e 0x227e31a8524913b))) (q (q (w 0x123c42dc01510b5 0x10e2450c88706aa 0x161c30648a3858a 0x229e15f837a914b) (w 0xa6a429c8530531 0x127c21348a983ae 0x22b611c85549157 0x1032457c5290e2d)) (q (w 0x42c14d48b1822e 0xe41bd48b384da 0x102245bc437116b 0x9bc10548b9822a) (w 0x7bc0fe48bb83de 0x22fe12481fc917b 0x1c4a460c1ef0b95 0xd2c20348c387c2)))) (q (q (q (w 0x231e3198524918b 0x126a464c3df0809 0xf94203449b834a 0x232e1eb839287cb) (w 0xdda466c3d90725 0x118c45148cf857e 0x1e4e12687929147 0x23461dd8115080d)) (q (w 0x1352458c3e71161 0x92c29d48d383b2 0xb1445b885891ab 0xd04272485988be) (w 0x235e16082e2916f 0xb920aac15502fd 0x93c2f148d986aa 0x20d61f1883491b7))) (q (q (w 0xa6246ec28b043d 0xc3415a48df8496 0x2192470c2dd002a 0x21962b182ed068a) (w 0x63412b82850ead 0xeec02c80e68eaf 0xcac01982ce91c7 0xbaa472c2dd05ca)) (q (w 0x1c12473c3030716 0x22412f48e9844a 0xeb4465425f810a 0x23ae1a582f29197) (w 0x440bd48ed867e 0x7f2478c01b11df 0x94c04c460f8c1e 0x115c38440998a52))))) (q (q (q (q (w 0x23d60cc853a91e7 0x23de0e483310985 0x1ccc12888f503f5 0x11dc20e48f58dca) (w 0x1c8e05a872291f3 0x23ee12781070c7d 0x231a47ec1070531 0x58c11648c78dc6)) (q (w 0x23fe1e184e0845b 0xf1e29483c70a81 0x149245bc4b7116d 0x12cc05e490188a2) (w 0x10c60408430817b 0x103a481c5870c2d 0x9d414c4325864a 0x2f622c80bc920b))) (q (q (w 0x1d864438761081d 0x123e247835109cd 0x233a483c3df06ed 0xc4c24d48cf87ba) (w 0x126e22087ec8627 0x1f2a3f6c11911c5 0x10fc40347cb8a36 0x18b6290862c900f)) (q (w 0x18c2418c1091061 0x43c3c346318a2a 0x200e28d88028f0f 0x1b72323c50f0c8d) (w 0x143c2f446dd8a2a 0x1e6e0ea879a8bd3 0x201a450c5671141 0x14641e348078a2e)))) (q (q (q (w 0x112422786be878f 0x242603c837a91c7 0x3ae185830f01d5 0xc3e2088125083d) (w 0x8c403b80290b79 0x59c0ff81fb0352 0x16842c38783041a 0x50428f81ef0b92)) (q (w 0x59c0c981fa8353 0x7bc2d085870352 0x2c0ff41a98282 0x2e0f785870352) (w 0x107a0d4c55d0aa1 0x10a22dec1ff114a 0x11e420d47818f02 0x11e63bd87d88837))) (q (q (w 0x10222dfc1ef0b7d 0xeec2054325864a 0x6842f0490b86a2 0x82401380a68bc3) (w 0x1bec29240a78416 0x1b8628786e10df7 0xf84486c0ab06f1 0xbfc23d8592921f)) (q (w 0x1f0217fc41f083a 0xd1c179441f858a 0x20562ae881488f7 0x1e72388c0b30e21) (w 0x167c0a5479d89da 0x1414335459f8afa 0x19e4489c3871223 0xf3436f8677122b)))))))) (q (q (q (q (q (q (q (w 0x115440e491784ea 0x246627d8678903b 0x245c13a83cd0dbe 0x1a740928788922f) (w 0x54c22b84348d3b 0x1a740a988a288af 0x1b2c355881d0d86 0x1184440469d8d7a)) (q (w 0x19cc22f88808d7b 0x145c287851b0d3a 0x1e7424f89170a32 0x42c1e682750a8e) (w 0x1464420865c8a33 0x166228cc10b04ea 0x5222ccc12b0afa 0xbca0a4c5a70b3a))) (q (q (w 0xde21d9c3c10766 0x4940ff459d815a 0x143c28886ce8d3b 0x16942fb83a89083) (w 0x7f400785988b4b 0xc6c267459983f6 0x18cc37984a70a82 0x12c218dc63b0c4a)) (q (w 0x21c3d644b18356 0x17de3728733074a 0x22723d6c73f0ab1 0x4416f489d8492) (w 0x10d2451c2af06de 0x5043c1491788a6 0x1b9e29486e69237 0x150c36f83cf0f91)))) (q (q (q (w 0x20e641c842c923b 0x220e10b88830431 0x221afc35f0b95 0x1d9200ec01d00f6) (w 0x1ee31e86330b92 0x65e0cb819b0839 0x239a0cdc70f052d 0x1fbc0a384ab04be)) (q (w 0x150c38b81fd0a6e 0x1bcc39986e50f06 0xa5c2e885d30dc6 0x14a428b826f03de) (w 0x7cc0a145cb8496 0x205c3bf414383e2 0x18f42e485170282 0x164a387c6330e96))) (q (q (w 0x163a38bc241049a 0x14d20fbc1f70aea 0x22d22bac52b0732 0x12942c9458f807a) (w 0x1d962948536894b 0x153e10c854f06f1 0x7f410580770b31 0x1f640a381ef1236)) (q (w 0x14a412586030f26 0x1b9432e85870b92 0x1de13786e70caa 0x1f6426882930ff5) (w 0x185437286230cb2 0x128423b86110e96 0x4940fd42938a52 0x1de28b80768c47))))) (q (q (q (q (w 0x205e208812511f1 0x150245ac1f103f5 0x10ba47cc3c90956 0x74c0b6491b876e) (w 0x2a4322416d8242 0x9a613488328c8b 0x20ce295838b0a69 0x14da48fc141040d)) (q (w 0x862490c52d0486 0x64c2c949238442 0x249629484e08327 0x249e28786fb0dbd) (w 0xa62494c1d5052d 0xbe4267492b84c6 0x18d4372847d0a6a 0x1fea17cc63b0c4a))) (q (q (w 0x24b625085358f9a 0xb4e16c82d30845 0x138416cc4ef0851 0x5943c1492f8942) (w 0x6d42144165852e 0xfcc4134931835a 0x29c0008590904f 0x7bc463820a8003)) (q (w 0x10440058168814f 0x4e40be400b824a 0x1646044857682d3 0x155240ac3e71029) (w 0x7040af48c78aba 0x155a499c103006e 0x14da49ac28b0ac6 0x14b429b49378906)))) (q (q (q (w 0x49412482009273 0x91c09382009277 0x24de1268936927b 0x24fe33385070cf1) (w 0x250622d835505b9 0x139a4a1c45b05b9 0x10e2244c48908ca 0x90449c484f909e)) (q (w 0xc6418f84ce9273 0x47c1238200928b 0x14c62988808823f 0x151418f852f05d5) (w 0x114c2e642eb8a8e 0xe8c1cc85e6863f 0x202612188b48b9b 0x19e06c80d500cd))) (q (q (w 0x10b206cc4b3122d 0x27c04648b58282 0x36c06a8298811b 0x14b40fa8588813f) (w 0x162622e882881b7 0x108a414c8f50b31 0x245e2338131091a 0x7ea4a3c4110839)) (q (w 0x64414b494989e6 0x16aa0c8c1fb0b32 0x14e22ccc23f048e 0xee4179494b9292) (w 0x19840438666929b 0x25462378886929f 0xa2439f82570e4d 0x254e084865e8e4f)))))) (q (q (q (q (q (w 0x632030c06100d5 0x4aa4aac1e103ce 0xa040c6412b8b2e 0x7bc3164597850e) (w 0xca419585508c5b 0x15fc3304957859e 0x1cb60e5872c92b3 0x256e123812703f5)) (q (w 0x115a320c1db0c81 0xa5a3e3c8f30f8e 0x632258c5430962 0xa5a2bcc5970af2) (w 0x12a426848f39022 0x108c189802092bb 0x1f3625087cc8627 0x149a0aac46302a9))) (q (q (w 0x1eca4afc46d0ad2 0x176431447758eea 0x23c60b088f08c53 0x258610584f30a85) (w 0x552424c8490fc5 0xeec1794155808a 0xbfa4b2c3af12c7 0x12fc2ac42ff89de)) (q (w 0x259e0e38258897f 0x108a4b4c3bd1171 0x2532245c48b0556 0x9cc479494d875a) (w 0x7f41b4853891e7 0x25760e8895c92d7 0x15624b6c49f0871 0x20a247bc10311ee)))) (q (q (q (w 0x22243f148298e66 0x1c6e38d80089113 0x5fc4b7c1bb02c1 0x16dc46a49718302) (w 0x164a4b9c3a5113a 0x87a4bac3a30732 0xd342734977850e 0x25ee470888692f3)) (q (w 0x198245cc3e71171 0xae43b9497d874a 0xf9c44642bb8576 0x30443e4773822a) (w 0x135619c84d48183 0x25fe08881db0535 0x26060f281df0319 0xbfa4c1c27510f9))) (q (q (w 0x151c2a284a9094e 0x113c33842ff8a62 0x199422886748a8b 0x1d2c379892e930b) (w 0x12261aa8488930f 0x262636084450d7d 0x18aa4a3c443128d 0x4144954285850a)) (q (w 0x24ae2cb81028c57 0x1a322ccc57d0b31 0x46403947a18f42 0x5660ac89769317) (w 0xc52252c4a30949 0xaac1e0834f00b2 0x1e740fe43c1892a 0x17442e986f30e66))))) (q (q (q (q (w 0x66c0fe4495852e 0x1720cdc1ef04de 0x119424540198032 0x122e22d884a80bb) (w 0xc3a41ac55d1069 0x159c247430f8886 0x236290808c891f 0x22ea425c1151235)) (q (w 0x15a444648bb8a36 0x12262b384889237 0x1b9a149c43f0525 0x147c45a46e78a2e) (w 0x205e21f8816916b 0x1dca47cc51711f1 0x146c03d47738ad2 0x1c9e110872680f7))) (q (q (w 0x22824bbc517130d 0x145c49744898912 0x17de12985f69143 0x24be08283c31235) (w 0x19ba4c3c2250cd1 0x239426f498d8702 0x251e4a3829f08ea 0x21aa4c7c4fd0ce1)) (q (w 0x31c080403f807e 0x2646087866090d7 0xa361fa828d097d 0x19ca25fc4fb0ced) (w 0x265633289938892 0xf922a2c5450cc9 0xe0c25f43e5867e 0x1b1c22086ce932f)))) (q (q (q (w 0x19c422086729333 0x1d1e3a389889337 0x22ea3e3c1c70f8d 0x4a43074989813a) (w 0x178249ec93d0402 0xaa417945e18e66 0x6e00d836e933b 0x40a2f0c44f0bc1)) (q (w 0x265c488499f80c6 0x6160c2827e9343 0x198213fc7c708ad 0x7c40fe47c78492) (w 0x26961c2866e9347 0x1cf24d3c35705c9 0x13fc33549a98a12 0x225e08c88969357))) (q (q (w 0x22a320c6410cbd 0x1e0a045c5710b1a 0xbca2b8c279027a 0x17c036458d864e) (w 0xc16182858c80bf 0x10c62f284310401 0xa3a2c6c5ad0c41 0x802310c1870312)) (q (w 0xf6442348a5914a 0x6600c806e935b 0x10124d7c0790135 0x50400549b18696) (w 0x1e3439f400b8b42 0x9cc0e6829a9367 0x78e0f1818c936b 0x6124bbc14112ed))))))) (q (q (q (q (q (q (w 0x3541004185836a 0xae437c40d781ae 0x3c04541b58946 0xd0e1a188d68573) (w 0x128e33984450ce9 0x235e172803305b9 0x23f2057c0af043d 0x5dc17248fd8492)) (q (w 0x2be0ad80ae82ef 0x56e0a98221042d 0x7ea17fc74d05fd 0x166c09485a3047e) (w 0x2944ad814b0b3e 0x161c3c1808d0416 0x10da046c1ef0b92 0x1552052c2c508c6))) (q (q (w 0xf7c293814b8426 0x167e1ef88128b37 0x151a2d1c6370a49 0x8741bc82630786) (w 0x18de25a8432843b 0x100a3a6c45f0865 0x11d43d343cb8796 0x17341cd808a8807)) (q (w 0x1e9a045c5770bce 0x1bcc32785430996 0x7f40cd85b30b0e 0x15de28d852903de) (w 0x17361ed83ab080d 0x113623b844d09a1 0x146c13c81451111 0x22262ae885c8bcf)))) (q (q (q (w 0x1f411b80e30199 0x38401040e381ee 0x240c481a50346 0x20ec24c82d105ae) (w 0x38c29e850306ee 0x19b41bc807d01ee 0xd544cb82ef0726 0x861d68409080a)) (q (w 0x2442070c2490c8d 0xb642a140218042 0x68e00a800881c7 0xcfc15f88610b3a) (w 0xf7443941a587ba 0xb461eb8020846f 0x1c2c1bb83e1016d 0x12ec165843285af))) (q (q (w 0xeb61ef88c6867f 0xc7e18f803d01b1 0x1d0c30484eb0a49 0x684274889e8933) (w 0x126432488250a6e 0x16b430d84868933 0x13ae38c85d0890f 0x146238cc2490a31)) (q (w 0x92c14b48738496 0x26de03c80b8918f 0x47427984030845 0x100e125820103fa) (w 0x150a061c3ef0185 0x108e294850f0df6 0x6a21eac5fb07a9 0xe5429d41a987be))))) (q (q (q (q (w 0x106614f841906de 0x23122fdc4ab07a9 0x22400048c58776 0x164a000c1ef010a) (w 0x2142c8431d863a 0x1f3e1da87ce8b23 0x1b9a4dcc6e511a9 0xb1416b49bb84c6)) (q (w 0x126623b849885af 0x10ba46ec0b311b9 0x128421149bd86ae 0xe6429c49bf888a) (w 0x7bc12588529383 0x10cc0e184c49387 0x111c4bb49c5886e 0x944093894892ef))) (q (q (w 0xf7441d49498f2a 0x27261eb883a938f 0x5ea3fbc1090fed 0x820bdc22102a2) (w 0x24c40d349cb8aba 0x158445c41a78822 0x103c1ec88ea9173 0xc962b08409064a)) (q (w 0x1c0202fc04300bd 0x216a37ec53b0dfa 0x252a160c45f0582 0x1eac31148eb8dca) (w 0x1bfa3d5c7330dca 0x1ccc47546ff8222 0x75c084829c91d7 0x18de16586369297)))) (q (q (q (w 0x6a107c141041d 0xfac1bc401b803e 0x27361258788803f 0x7ec4e7c4f30fb1) (w 0x183430585870c96 0xdda4e8c4771116 0x1efa4e9c433065e 0xeac17947bf8596)) (q (w 0x1f407249d5876a 0xe3c06749d780f2 0x95423f853a819f 0x39c13080ee84ab) (w 0x93c086829c84c3 0xe3e1eb8378853b 0xd161a285690809 0x101a23fc2c51281))) (q (q (w 0xc842a14941876e 0x9c379808b115e 0xe9c2e8800f0106 0xa644e6878b10a6) (w 0x14a40f787670f4a 0x3e127826f0a36 0x2062041c1091151 0x814111408b8ac6)) (q (w 0x166e2cd87e68447 0x271417683270581 0xbf42d2474d8e9a 0x7260e480648ecf) (w 0x1fda40cc2750ed1 0x21441bd47f783ae 0x2c605883789153 0x1e062e486130f01)))))) (q (q (q (q (q (w 0x21724e2c119081d 0xf7c1bb82bf058a 0x2cc1bc49d98ac2 0x277621f881a93b7) (w 0x150c32e87810cad 0xf40b847818a36 0x39201ec433086a 0x13a43bb4171818a)) (q (w 0x1dde2d185f48867 0x7224efc0b306fd 0xb6c1b741c98662 0xcc633f86dc85b7) (w 0x2132191c3230c0d 0x9b448f484d84de 0x1d2c3798534923f 0x168c3f745358942))) (q (q (w 0x1bec43e49e18a1e 0xa6014886e8df7 0x10da437c2b7084d 0x131416284550386) (w 0xd5c45844c18982 0x22261ef88889163 0x278e1aa894d0809 0x12de25b83ef0ab5)) (q (w 0xdea229c4530c6d 0x2b410d42cd859a 0xa4c21f86f88ab7 0x25437546378a2e) (w 0x279609d849a812b 0x279e1eb83dd05e5 0x1fa643e87e91141 0x192450c119080d)))) (q (q (q (w 0x1b9441241c5838a 0x71c26248258342 0x27a63e2870a898b 0xcf415e85db0bd9) (w 0x1ed4015831903b6 0xa4c21486370ca2 0x104428b84a1087e 0x22149c4770a52)) (q (w 0xd3c02f42bd805e 0xacc02a831480bf 0xc661a9898a80ab 0xcf633589970cd9) (w 0x6ac26683030ee1 0x1fbc3d383210716 0x1ff42a182970a4a 0x1bcc2e986350c9e))) (q (q (w 0x143c2d987330b0e 0x1dc2266c24b0a52 0x6ac26583210716 0x143c14b87fd0a86) (w 0x18cc379863d0bb2 0x1fbc29487a70606 0x176e31a86e50496 0xb922f6c1d70539)) (q (w 0x1ed61548637869a 0x14dc25883030edd 0xe2c294850f13c2 0x18f42ec85290a72) (w 0x18cc37986350dca 0x249c190850f0a4a 0x22ac2ac44b18846 0x14da455c4ef0edf))))) (q (q (q (q (w 0x14de1268297032a 0x26c24c5c3d91395 0xef444b49b1876a 0x26f608b89bc912f) (w 0x274a0dac51d0369 0xbb416049cb8596 0x14d628b85348583 0x2a014c51f0051)) (q (w 0x1484046400b8886 0x1a4c2208690811b 0x1b3422086c493a7 0x22e1aa808a8d8b) (w 0x27ae4a781150cc5 0xbca4d6c5631359 0x1e3a45bc67b116e 0xaac17947518ea2))) (q (q (w 0x114e23f8453083e 0x27b6295838b0a71 0x6240c584c30f59 0x1ece29487b293df) (w 0x17a4f8c4550e19 0xf7c41d405f80b2 0xc8e191840c93e7 0x25822cdc5610b35)) (q (w 0x185c30a85c90cb2 0x7bc3c5496184de 0x10d424f884c93eb 0xb74185885a93ef) (w 0x1243a988d893f3 0x45e1aa8015022e 0x224a223c4470fd5 0x231442847eb876e)))) (q (q (q (w 0x31c1d7839293f7 0x17242ec8164818f 0x14943a2808282cb 0x1d923a2c26d0a2a) (w 0x1b940d08483032e 0x27f62b18890832f 0x10aa14ec1db0539 0x16ac2c985df0aea)) (q (w 0xacc1b742f785ee 0x10ae0bc89508567 0x1f520f1c1e903c5 0x10ac46c47d5822a) (w 0xb92185c30b0622 0x16d2215c2b10096 0xd6c20345b580ae 0x1c602c807092a3))) (q (q (w 0xa9a135c26b0af5 0x210c10342a78bba 0x9bc0a084490e1e 0x22822bdc63d0b92) (w 0x4243a445dd876e 0x2172387c51504da 0x94c45e42f185e2 0x1e62421c0870e93)) (q (w 0x271c179479985fa 0x12cc49a48a19392 0x1d3e2b3874e926b 0x271e2c981d10c31) (w 0x5962c381650ef1 0x1382166c2cd0011 0xed415947cd8f9a 0x21dc01988d88567))))))))) (q (q (q (q (q (q (q (q (w 0x18c2019c3550ea6 0x230c004475384a6 0x31e1ed80c690ef 0x2444988010e5d) (w 0x6e21edc713121a 0x6bc25681451006 0x32439241af84f2 0xfa41bc40c987d2)) (q (w 0x94c1d287588373 0x6ca389c84304f3 0xb0c16e41b3876a 0x7ce0f9835e8587) (w 0x44162847305c9 0xd2c1da82b31146 0xf7c41f42b3855e 0x11ce2d1876486bf))) (q (q (w 0x168e22d82c50029 0x1aea3acc25308e5 0x19b2400c5130a22 0x20fe33588038706) (w 0xe36206838d081d 0x1f14421c38f05e5 0xe3c42849c9834a 0x22424ffc0ad0f86)) (q (w 0xe0c3584a0187ae 0x66410046b18d76 0x164a0ccc2510eca 0x19aa13ec27704fa) (w 0xf427246bb870e 0x1d9610a837a807b 0x1e9a1f6c3ed10d5 0x1fdc32f486b89e6)))) (q (q (q (w 0x13142a685268fef 0x85c38484350656 0x19a40a9822508c2 0x13160fc82288657) (w 0xcae195888f0cc9 0xcac2a6c5010ccd 0x7f2195c4fd0ce2 0xf844b4470990d6)) (q (w 0xcae195891890d7 0x10c609287330861 0x10c621883950f55 0xb32195c32b0ce9) (w 0x268433c42cd8f8a 0x117c162874c92d3 0x19c444789188e9b 0x1d32501c67509fa))) (q (q (w 0x22041bb85270a96 0x117e27f845f058a 0x11dc0d086e508f1 0x33e06780e488f3) (w 0xbca072c7dd0655 0x168c05c80c70faa 0x142b483550916 0x39410a832b0006)) (q (w 0x17dc2e985ec81cb 0x19ac33386610cbe 0xd542d180b9022e 0x15a427f850101ca) (w 0xc002832b08b2 0x45e2db87ee81cb 0x394280876b0a4d 0x246419584590ad2))))) (q (q (q (q (w 0x152e112866481cb 0x39619587dd01ca 0x1407282d70175 0x2f433d40bb8006) (w 0x9d433140e58656 0x259433f876905af 0x41400483950152 0x15a4280891b080a)) (q (w 0x1e422dbc03b06aa 0x221c33f847505ae 0xb9402780690232 0xbbc1c682b5020a) (w 0x16dc00480a907ee 0x15a4280853f06aa 0xb14294803b044a 0x10dc21a8679096a))) (q (q (w 0x2ec27f84fd09f6 0x854195845901ca 0x19bc19586690fba 0xcac3ee866e809f) (w 0xe5423a876080d3 0x174c32787ef0f4e 0x14a41aa87330b0e 0x258c20740bb8496)) (q (w 0x4643fb40e5871a 0x253c33680e513d6 0xb0405d82010e16 0x92c05e867b06aa) (w 0x19ac09284fb0cf2 0x13c27e86650ce2 0x15a4280866709fe 0x89419584590cde)))) (q (q (q (w 0x149a027c66900d2 0xcac22c8669044a 0x92c475865480d3 0xcaa160c125078e) (w 0xb0433642d78fb6 0xe7433d86650ce2 0x199c27e86790cd6 0x13ec27f80690a02)) (q (w 0x13c440849f017a 0x1d92034c32b08b2 0x1c34334804f0ec6 0x1a4195845905ae) (w 0xb061c0866c80d3 0x190c37983c70cd9 0x14a4125839d0a72 0x19ac24f85010cce))) (q (q (w 0x13c44089e909fe 0x19e419584590cd2 0xb5e19580690aca 0x19ac16b85a30581) (w 0x13c44084d909fe 0x19ec034832b08b2 0x13e19580690abe 0x2712034c1d90899)) (q (w 0x1b943ba42d7877a 0x22f2195c4770342 0xc1417143c78496 0x27da182c2e10872) (w 0x194c321813b0de6 0x23221ac5290fde 0xda421a408d91e6 0x19ec05d81fd0873)))))) (q (q (q (q (q (w 0x19d41258569017a 0x199c0f789ab08c2 0x1136337804f0a02 0x28c136810510a5) (w 0x17041b489b88acb 0x168e125862d0de2 0x92c294826f0119 0x2592046c5d90a42)) (q (w 0x19ec2b0832510ea 0x7f44f58663011a 0x193c32185870de6 0x7bc0b1842511aa) (w 0x26ac33385a30496 0x22e4331408d809e 0x161c327880d0cf6 0x2341ca836903fa))) (q (q (w 0x13c0f789ab0b46 0x23623b86670496 0x22e419285650cc5 0x23433043258a42) (w 0x26ac23b89730cda 0x13c0f7844d0cde 0x236280898f0cce 0xd84046833d0cf1)) (q (w 0x9c000408d9356 0x26ac160808c8003 0x151c2e188ba811b 0xddc1bd83c3013a) (w 0x445d42c184de 0x14643f7864f0b92 0x92c28d826f0b7e 0x82c0008208889b)))) (q (q (q (w 0xa64085800183de 0xdfa104c5d90b92 0x1dc2290c8bb013a 0x220433745478642) (w 0x1f5a2b2c46112be 0xbcc330878b020a 0x10d41a883a506d2 0x19bc2b4803d1396)) (q (w 0x118410285650d7a 0x92c027826f03de 0x13ec33c85010cce 0x1fba01ec9ab011a) (w 0x161c37281fd06d2 0x127c426865d0caa 0x19e41258529007a 0x140433381ef09f6))) (q (q (w 0x15da01ec9ab009e 0x13ec33c824b0872 0x1184137803d0cea 0x140433389ab03de) (w 0x13f422f403d809e 0x21c4179873102ea 0xcfc05e82c5014a 0x1184046803d0cf6)) (q (w 0x2944ec866e814b 0x23401e867b017a 0x149c2808228807b 0x15a422c804f040a) (w 0x1532046c66f007a 0x23433a80a5911e 0x199433c84fd0ce2 0x11e2046c4fb007a))))) (q (q (q (q (w 0x1b9423b88250832 0x8a61c089aa817b 0x1f92046c66d011a 0x1dec3d3433f8fbe) (w 0x81442c808c8703 0x5201ec03d009e 0xe4182404f91da 0x1f541fb408d805e)) (q (w 0x193c1c04305880a 0x7ec2dc85870c16 0x7ac0b443818496 0x46c3108005009a) (w 0x259407c80b70dee 0xb1c3f388910aaa 0x3e61ef8377111a 0xc2c15a800312ad))) (q (q (w 0x154420288e513f2 0xaec1b9400386aa 0x171c46085810a56 0xbd404280890b82) (w 0xbcc05186f10c5a 0xf0c1f383d90cc6 0x3e4336800306ba 0x19c4432824b0822)) (q (w 0x13ec28f84fd0cf2 0x89433986690cd6 0x140433384ff007a 0x21d2001c95f0ac2) (w 0xc943318965022a 0x11dc4b986610b46 0x19b40f786750ce2 0x92c00184fd13b2)))) (q (q (q (w 0x19e42b085010cce 0x19a427f866b09f6 0x11c42b08705044a 0x28e37a880c8007) (w 0x3540fe40f9924a 0x93c0f7800f0fde 0x896125854c82d3 0xad634883e10d71)) (q (w 0x13f433880f90cf5 0xf0c001803d0ce6 0x19e411286750cf2 0x251409482f681f3) (w 0x179c32889dd1242 0x128423b88071116 0x189432b86130342 0x1b9429487950cb2))) (q (q (w 0x89621f89250caa 0x20940fe836b0a75 0x3e215dc7330dca 0x5e43f040f989f6) (w 0xca4197885b0e52 0xca17bc35505da 0xe3418589f910a2 0x221a019c355081e)) (q (w 0x1c840de8187093a 0xc2e1aa885b0f1e 0x14a43c8826f0f41 0x19e4474824b0cf6) (w 0x89c333800309f6 0x1c7c27e8033020a 0xf407c846d0ad2 0x11d418688e507c2))))))) (q (q (q (q (q (q (w 0xc2c39081bd110e 0xc2b484fb09fa 0x3e41aa846d007a 0x1d440bc88d88067) (w 0x25ea186c35509ca 0xc3426381bd0066 0x11b401e82f709fa 0x13ec1aa871f0ad2)) (q (w 0xce27f800301f2 0xf433980770a99 0x85c37989ba81f3 0x173c3ec813b0c86) (w 0x13f433386710496 0x3e44c386690a02 0x19e4294803d0ce6 0x92c3b440f989f6))) (q (q (w 0x9bc1ca84fb0cf2 0x4144c384050cce 0x246c4af8355044e 0xcc07c86750ad2) (w 0x104421f87ba8067 0xc019867a81f3 0x1b944e782ba8007 0x9bc4e1403388ee)) (q (w 0x7bc137878a844f 0xaac0bb805c8577 0x21243014177869a 0x99413542f78a2e) (w 0x185c28b892c84cb 0xf64178426b8cba 0xf7c42e430d807a 0x10fc40543258ffe)))) (q (q (q (w 0xa8c09485bc8653 0xde444987c48547 0xe361fa899e86e7 0x22a1fac8ed080d) (w 0x1434333408b88b6 0x25e04b866687ef 0x1d3a1a2c3dd0689 0xfcc3fc441986a2)) (q (w 0x43c279878a886b 0x199a21cc2490f0e 0x4b4333425b84b6 0x4de09b8666825b) (w 0x199a101c2030ccd 0x7e404d41338266 0x24e04986668137 0x199a22cc5070ccd))) (q (q (w 0x884333445f8a16 0x8be0fc822e8443 0x4e2115c1f90455 0x974333413983f2) (w 0x95e12b866684bb 0x199a03fc07f0ccd 0x248c33340918122 0x12760fc894e88c3)) (q (w 0x199a280c9590ccd 0x1c9c33345078eae 0x56e0ad86668a17 0x982286c1f9135d) (w 0x5ec333426183f2 0x15962bf866682f7 0x7120fcc1f90661 0xf3c13e40fd81fa))))) (q (q (q (q (w 0x20440c941c587a6 0xc6c26888330462 0x189431a86e508e6 0x1bcc43184230c76) (w 0x143c29282f90c66 0x1cf424c41938a52 0x1bf2118c6710cea 0x294332427d849e)) (q (w 0x13f433886750006 0xc92052c6771232 0x11dc13e43258aba 0x164c150832a84fb) (w 0x11dc372857512ea 0x95c3dc85068657 0x12663cd85928663 0x1ca2bbc07f10ed))) (q (q (w 0x95c08c81bb0382 0x23b420f82f08aff 0xbc61ef840d111a 0x274216cc4e905b1) (w 0xdea2c0c251024e 0xb1e16382df005e 0x1c222d1c8930dd5 0x1d1a2dbc7330dca)) (q (w 0x27322dcc59f0a12 0x9bc0f78791082a 0x27f22dec24b0a52 0x142433845bf87be) (w 0x9d44cd89268b8f 0x5e40b9821a8b9f 0xb9416e84e306ea 0x1504154846f093e)))) (q (q (q (w 0x10c437982f30d16 0x18d4319827508ea 0x92c292892708e6 0x5ce28785290786) (w 0x23b20bcc187106d 0x1a522a0c8a30f82 0x274c349829302e6 0x1c441b883f9056a)) (q (w 0x173c1eb83c3119e 0x279410f41738786 0x18fc31982630e96 0x1b3c4cc81070a4a) (w 0x210434486c70d32 0xa4c0b986788527 0x1cec27f85fd0cee 0xb1417a834b0a0a))) (q (q (w 0x2b44ff83df056e 0x14241fb859d0f86 0x67441b42938e22 0x101c24b811b030e) (w 0x38436d83df0b7e 0xb1418a81070d8a 0x228c00880170d0e 0x142400486970b46)) (q (w 0xa4c467883d0e22 0xfdc0d985050696 0x5e424b42b58552 0x4400b80551302) (w 0x24159811b13de 0x167c2df8373080e 0x20f4388850907be 0x14141a58293119e)))))) (q (q (q (q (q (w 0x18d202ac4ff0366 0x210423a85250b6e 0x5c16283151332 0x20428480091146) (w 0x5e615483f70496 0xc5420284db0ad5 0x4400b817305ca 0x13fc28282f50a12)) (q (w 0xad40bc82a907ee 0xa4c1a581b300aa 0x20f41498009107a 0xb1445182cc80ab) (w 0x19da0b9c34b0526 0x15627f817300aa 0x1bc26e89ef0ad5 0x101420382e50236))) (q (q (w 0x46c2b5840880df 0x1bc1aa835713de 0x5c066818b00ca 0xdbc1eb83930022) (w 0x1fac157850505e6 0x233c41e871109fe 0x20f400480550526 0x107c179406f8526)) (q (w 0x156467805500de 0x101c3678105044d 0x1b2c28a83550b7e 0x107c35383d709fe) (w 0xbf4152406f80aa 0xe0443c88d50252 0x6b42d585df08ee 0x1bbc10689491242)))) (q (q (q (w 0x17242c381a10dca 0x11dc292863d0c6a 0x1b3403787470d92 0xfdc282809d03de) (w 0x142435f836106f2 0xf5c27f86cb0a2a 0x1be02a841f0d4e 0x3362e08733078d)) (q (w 0xf84349899b0dc1 0x22ec04e83790786 0x1543538509019a 0x2041fb85050d9a) (w 0x1d4c34240cd8366 0x27cc2df85b90b46 0xfdc04080cd0d9e 0x1a9c28281b30d9a))) (q (q (w 0x1bc17940cd80aa 0x334365406f919e 0xb7a066c06f09fe 0xb142a08079057a) (w 0xaa40d980cd0e16 0x23c2037c06f0696 0x125c0c3819d0456 0x2400b82b3062a)) (q (w 0x109402a850900f2 0x13fc0d9850500de 0xd2c15482c707ee 0x1b6c3a48688819b) (w 0x1d2c37987cd0d5e 0x149431e86330b0e 0x89435541298a22 0x5ce36186d70db2))))) (q (q (q (q (w 0x10940b987470251 0x1a5422086e08253 0x1b5435486d10da6 0xf8415b81290d82) (w 0x1f9c1bc837b0786 0x15428485a3019a 0xfdc27f850500de 0xaa416381b30102)) (q (w 0x94c33e40cd8696 0x110433c86e10c62 0x1a640fc86888253 0x19a422081290db6) (w 0xb1c2d181b28253 0xc520b9c34b0552 0x4400b82e509b6 0x26c41bc80178a1a))) (q (q (w 0x141402a812907c2 0x171c2df808107ee 0x6cc1a582a9019a 0x13fc33b817300de) (w 0x2dc42580168253 0xf0c4d8837900f2 0xfdc16380cd0252 0x1541a582a90366)) (q (w 0x3dc1c982f2802f 0x33600b88cf06f2 0x10b434d81410d49 0x8ac24f89710df2) (w 0x1d2c2b584250ae6 0x14443a385250c66 0xb541c980fb0cee 0xe3c45440f786aa)))) (q (q (q (w 0x15445080b701f7 0x1e407d40b7802e 0x230c0484129802e 0x101c07b84088123) (w 0x13fc00d82f30022 0x24404d8505019a 0x233c1bc8377056e 0x4a405b88c307c2)) (q (w 0x1bc21280550a12 0x22840044011802e 0x5c0088893011e 0x22842f5836e8023) (w 0xe4a008c0170022 0xbcc1eb837900fa 0x4600b88cf0022 0x5e29285830c69))) (q (q (w 0xbca00dc5291239 0x441da83ab119e 0x4c02e88428023 0xe6c2fd40138c3e) (w 0x1564f08423124e 0x93c02a83a713c1 0x1be1f4855080ab 0x19e2048c3951129)) (q (w 0x84179409b932e 0x2072010c2370fa2 0xf7c19140b78982 0x33e06780ee819b) (w 0x14e43d383030909 0x28c37340f78496 0x1e0430a82d88147 0x9bc30184a10b8a)))))))) (q (q (q (q (q (q (q (w 0x113408b81fc8253 0x45e1ce81ef0496 0x1d52095c2650255 0xe1433641738496) (w 0xd0416141798cde 0xd3446b418b85e6 0x5e433b418b8316 0x6b61aa8940833b)) (q (w 0x260a106c5631131 0x23b420242258c02 0x5260158148844f 0x3ba11bc3a50f3d) (w 0xaea049c0510126 0x9c37742658492 0x214430340278f06 0x257418d832a8527))) (q (q (w 0x11dc29487931272 0x18ec31286350dca 0xeb44b3853c854b 0xace1de855d0352) (w 0x13dc27882791139 0x9e632685f306da 0xf7c2ae898b044d 0xaf61dc8734856b)) (q (w 0x642161c49d0cd5 0x92c380419183de 0x1f0a163c6750cf2 0x142c10b42cd85a6) (w 0xb561fb866a85a7 0x173417943158706 0x266a18dc3e50366 0xb643fd43238a12)))) (q (q (q (w 0xcae250874b0de6 0x196a1a0c9010cc9 0xdce2128205089e 0xdcc211849f103d) (w 0x19d41c1866d06e7 0xdf21dac2630727 0x2cc08a83d793f6 0x16bc33183890cde)) (q (w 0x16ac330801b0f92 0x120c12782410de6 0xf0c31984ad0902 0x108c3bb89e10cda) (w 0x266c1c189270a4a 0x143c13183b50ce6 0x254432f43898826 0x25d441181050212))) (q (q (w 0x12b42ec819707aa 0xf0c31e86350956 0x104449385250846 0x143c13186731336) (w 0xe8c1ca84130cea 0xe7433783830732 0xe241c1866d06e6 0x19b20cbc67504c6)) (q (w 0xe1c1c1866f08a6 0x240b7855a86e7 0x1740bb818b11b2 0x1f144e4838f0556) (w 0x10f44ca83550856 0xe0c336850f0a4a 0x198c041865e82df 0x10ac05980490cca))))) (q (q (q (q (w 0x218400480130c3e 0x11940d283550b3a 0x176437987fd0786 0x19b40b7863d0c66) (w 0x19c41b985290706 0x1aec33740138cea 0x98c1b081970026 0x5be12583f68027)) (q (w 0x4c33585290a72 0x62e212832282ef 0x1540ee893b0629 0x1694083810d013e) (w 0x239c30c83fd0b62 0x18fc23982970606 0x12ac0bb838b02de 0x1b9421184ad0a6e))) (q (q (w 0x18f431a85d90b0e 0x98c0c589270a4a 0x4c335850f0a52 0x14942ed83f680ab) (w 0x7ac32f409f8a1e 0x8041aa806709c6 0x16942f785450676 0x16a420984150cde)) (q (w 0x11d4181861907f6 0x1ff43d387ef13da 0x175c37986e50b16 0x12bc14b85d10ba6) (w 0x14a40c181ab036e 0x127c125843d0cea 0x5be20a85c680cf 0x1e4432780d30465)))) (q (q (q (w 0x202445f816f0f4e 0x35a069c24b03e2 0x1e9c3f780f7082a 0x19542ec86e50532) (w 0xc8430d87fd0cba 0x14a4069858d0b5a 0x19ba069c4cd0496 0x1ff41e183ff035a)) (q (w 0x1e4432181050de6 0x92c294816f0f4e 0xa6420083a881ef 0x197432a85d911d6) (w 0xba419085f90ffa 0x20242c685ad05ce 0x14a4069866101ee 0x19c125866b0cea))) (q (q (w 0x115c21040d3899a 0x65432486650c12 0x5de14b853703a6 0x27b418183210b49) (w 0x1b9447587fd0f4e 0x5dc2e885d30de6 0x19841db836f053e 0x127c125866b0a52)) (q (w 0x151c3fe41778cde 0x2064379839b074e 0x14a447e81070ba2 0x2040bb41838496) (w 0x3dc0fd820109ea 0x198c43981830cc2 0x19c069818f0b2e 0xfdc266824b0ce6)))))) (q (q (q (q (q (w 0x19d4009866b013e 0x3a2033c05504c6 0xbcc1488391046a 0x1774271832f038e) (w 0x197c130835b00b2 0x41407881090f62 0x198c1aa831a81a7 0x19bc040866101a6)) (q (w 0xe54200820101ae 0x72c082847502de 0xa5c14c87a70fde 0x197432a85d90dca) (w 0x92c26680670a86 0x15404f843d07ee 0x98c33a80130cd6 0x143c294853f0a66))) (q (q (w 0x128c13f89848027 0xa9416a40558e7a 0x12842ed845f0ce2 0x132402a84230a4a) (w 0x98c29f850f0026 0x18fc27487908027 0x19e127810700ab 0x84c3e288ef06dd)) (q (w 0xe04336811d0fce 0x19bc1db84ed0a26 0x79403386610eda 0x92c02a81090cbe) (w 0x1cfc145866304c6 0xea204fc0130cf6 0xbf4069c5ad0bf2 0x235449c81d10a56)))) (q (q (q (w 0x176437288c70f4e 0x27c292863d0c6a 0xa7c0a980550eda 0x92c31382310cca) (w 0x1cfc0c7866b07ee 0x19c423b80670992 0x4c33d828b0cc6 0x92c019405584c6)) (q (w 0xb14483866e813f 0x35e1c1866d070e 0x156009867b00aa 0x35c07bc5090cd5) (w 0x15602a80130cf6 0x1d9a06bc38301ed 0x1e9c46a83850a56 0xca40da806707ee))) (q (q (w 0x19ac06b867108ee 0xa2c33182630706 0x1b940d080130cf6 0x1494319874b0c6a) (w 0x19e02a86730a22 0x14ac17e876d01a5 0x1e9c46a863f03a2 0xd841fb824b118e)) (q (w 0x24e4068863d0bb2 0x18d4372867108ee 0x7440a440d38a4a 0x1a42688429084e) (w 0x19ac2ba82a1094a 0x11dc194893901a6 0x68410286710822 0x18cc3a586350dca))))) (q (q (q (q (w 0x1444292863b0c4a 0x25941ef889481a7 0x164c19b83170cde 0x76c0e8865f0b5a) (w 0x3de25284d1099e 0x3dc1d188d508bd 0x27020b7c9390aea 0xac21341778a56)) (q (w 0x169c27782d90b22 0x1b9440785390b06 0x19bc1ef80910496 0x744265876d0cbe) (w 0x92c463863f03b6 0x1d2c31e85d90c6a 0x19ac28885250c66 0x19c336818f08be))) (q (q (w 0x63c02a867301a6 0x4c33d828b0e7e 0x1b94335816f04c6 0x149431d86250c6a) (w 0x34c033866d0a22 0x1cfc0c780550ce6 0x98c009867b0516 0xa2c13180d30a12)) (q (w 0x4c33d873f031e 0x1982015c0550ce6 0x19cc288802b11f6 0xa2c331826300aa) (w 0x196a015c0130cf6 0x1144222873d01ae 0xae10284c90056 0x5e202ac821107d)))) (q (q (q (w 0x25542c4808b058a 0x154284854502a6 0x19e166800880ab 0x34e15887230302) (w 0x8440be804500cd 0x19ac40182b101a6 0x25540988917091a 0x19cc4ca899b0316)) (q (w 0x1cfc141843d00aa 0xac33a80130cf6 0x7241f1855080ab 0x1ea403a802d00ca) (w 0xd6c2b18057005b 0x4240e5866f0cbe 0x18fc14b81050eda 0x1984292863d0bb2))) (q (q (w 0xb2032c66311f6 0x15c1ad81190ac6 0xfdc35d402d8cc2 0xb601680678cde) (w 0x92c33188fb0cbe 0x154339851100ca 0xa2439f802b0cea 0x98c009867b0516)) (q (w 0x19ac391880281a7 0x88428583f70a02 0x78c06941318cc2 0x4c433280830cbe) (w 0x176447d80650496 0x19cc28885250c7a 0x1cfc141828904c6 0x4c33d828b0cc6))))))) (q (q (q (q (q (q (w 0x34e02a802b0cea 0x20c32f81e30059 0x18f409885d90cca 0xa24131852511f6) (w 0x1cfc14586630506 0x19d4009867b00aa 0x2084336402d8056 0x19ec01681318a26)) (q (w 0x34c01586750026 0x92c0988064805b 0x19d402a80d3005a 0xa2c144873f0056) (w 0x4e13180130cf6 0xae34f83830d41 0x1992016c08704f1 0x1d2c00540558302))) (q (q (w 0xc31386648017 0x1960bf86648007 0x34e2a9872d0611 0x2134098c3210b19) (w 0x5e6279879d02df 0x88410b814d04ad 0x60618a866c82ff 0x60e2a686770e0e)) (q (w 0xfcc4ef82b70edd 0xe0c208874b0cda 0x149433586710c66 0x144414583f708be) (w 0x19dc0c18221132a 0x60e339876d0a9a 0xe0c0c7c54d0ced 0x2cc0cbc66d05aa)))) (q (q (q (w 0x1184499821e8357 0x4141f3828b0356 0x1c20d5c1830cde 0xf641f182f306a6) (w 0x61c0e181c10f5a 0x1c610f888502be 0x57c33b82230435 0x198403882890026)) (q (w 0x6b6009818e80e3 0xd4c26186ed0ab1 0x1fcc03681e9068e 0x6d601b803100ae) (w 0x8341ad878505e5 0xc6423d8072836f 0x8ec06581b703da 0x55c12b81b5031a))) (q (q (w 0x6b410f8031006e 0x65a018c66100e2 0x42432f8031016a 0x6ac3318107127e) (w 0x1c608281830cde 0x96c02b89d7019d 0xf643d640738312 0x6f41a3835305e6)) (q (w 0x7b2065c06b00da 0x1ac03680cb06b6 0x24056819680d7 0x33e03580510197) (w 0x19bc06780490195 0xf7c3d640cb80e6 0x1bb43d640cf8f6e 0x2403e87ed02af))))) (q (q (q (q (w 0x1cc06581c9019e 0x41401880710a02 0x19840c1893f0cde 0x198c084865f020e) (w 0x1f411d40318356 0x1cc099818d0012 0xb4c10c817f029a 0x88433085010a16)) (q (w 0x794096817a80e3 0x54402082170e7e 0x197c018822100e2 0x6ac33181070212) (w 0x6140344031820a 0x189409082971272 0x18ec23c85d90dca 0x93c0ec863d0c6a))) (q (q (w 0x1984289834108ee 0x1cf433c866d0cea 0x14fc10286770ce2 0xf9c49a80f108be) (w 0x56c332803d102a 0x19aa020c0310516 0x19dc33683830fd6 0x2cc05480090082)) (q (w 0xc401e828b015e 0x1ac02c815680e3 0x254c017803500e6 0x18ec3128069093e) (w 0x144c3358341012e 0x19d449f86630706 0x2e433b86710cda 0xc422f803d020a)))) (q (q (q (w 0x10ea017c66500e2 0x12cc05c80390076 0xbe0388031005e 0x1cfc2b2812d02a9) (w 0xbc110815b0a16 0x67c101402f8062 0x84c144873f04ae 0x12ec1f185588073)) (q (w 0x198a01dc0e912ca 0xf8c17987ed12a6 0x95c25e855907b2 0x1e403e80390076) (w 0x1c40188105005e 0x19840838662805f 0xbe038802f0073 0x24c4b284bb0ab1))) (q (q (w 0x95c25e85588077 0x24fc32f80130076 0x41408486770012 0x2b41ef8031007a) (w 0x1c40178039016a 0x19ba017c0710cc6 0x1ae059803b8eda 0x1ac018803d0339)) (q (w 0x42c33e402f805e 0x2644337406b821e 0x1c42cf804080e3 0x19b2020c0310072) (w 0x19ac1c180798b3e 0xc401e867707ee 0xe0c413866c8127 0xbcc1d983bf0cd6)))))) (q (q (q (q (q (w 0x44432f838d0662 0xf433b866f0a02 0xec08283ed01a2 0xec14580af02b2) (w 0xc401780410126 0x220c40f81ec805f 0x15fc0dd81c90266 0x1241ab880500da)) (q (w 0x2b405a800900a2 0x4c10c821700e6 0x197c08284590cf2 0xec18a866d0212) (w 0x4c49f403181e2 0x140405a80418432 0x34418a866d0062 0x1c6c1be40318cc6))) (q (q (w 0x1fc10c8597026e 0xc40c080b307c2 0x1ce088866e8063 0xec020c0b30081) (w 0xc60c781810062 0xc401c80410301 0x117c2a24031831e 0x19dc38881808083)) (q (w 0x1c6018822300e2 0x3bc1dd814f13bd 0x2412b857900b6 0x40c01b81c10a02) (w 0x87c03f80d107c2 0x41400980670166 0xc411186770302 0x102033c93f00e2)))) (q (q (q (w 0xc411186770442 0x1494152893e8083 0x143c02083f70cd6 0x88c33b802f0cf6) (w 0x1c622f86710062 0x225c2b3873713cd 0x6c339409384ba 0x17d440783930902)) (q (w 0x14a449b82750a1e 0x19e449383c30122 0x19c403886750126 0x18cc37286f308be) (w 0x19ac32f85250c6a 0x143c13a83f70212 0xbc33d81810cc6 0x19c33b80390076))) (q (q (w 0xbe02080310446 0xb2c1bf82150875 0xaf2018c3dd096a 0x158c46440418ace) (w 0x1c6237866480cf 0xc3201ac03501f9 0x1cc32f40918ac2 0x24e28d857080e7)) (q (w 0x17a04bc5150ddd 0xfbc409405f8226 0x2be2878542815b 0x9a05cc56306bd) (w 0x4424440278a2a 0x33e28d89608197 0x1d62074c50f0eed 0x143c23940fd8a1e))))) (q (q (q (q (w 0x34606881f8821f 0x382088c0890545 0x92c2db40e1820e 0x4ce27488aa8243) (w 0x1bea0a6c52911e5 0x6544e3414f8a1e 0x55e28f81ae82ab 0x1992016c2530059)) (q (w 0x794332415988da 0x5ee0f3866482b7 0x1992097c12f0cc9 0x11c4332412d825a) (w 0x606233866482ff 0x19920c1c4690cc9 0x118c332418588ba 0x63e0f586648313))) (q (q (w 0x19920cac1e10cc9 0x134332419783be 0x11e0238664809b 0x1992022c0450cc9) (w 0x54c332419d8442 0x4d609a866482a7 0x1992025c04b0cc9 0x544332417582ea)) (q (w 0x5f60be866482a3 0x57a0aec16302b9 0x58c117415f82c6 0x58e0b184c4833f) (w 0x2ba00dc5170035 0x1bcc3a584ad1262 0x92c21840af8a1e 0x5720d5c5250c6a)))) (q (q (q (w 0x6c40bc415d837e 0x24dc105820703ea 0x5e6294826f109a 0x63c0a9818502f9) (w 0x6b61aa8844830b 0x6be09b828d0a0d 0x6c60bd81950319 0x169c08e859103fd)) (q (w 0x8fc09d814702fa 0x21b43d781cb03aa 0x17242c388b30532 0x7bc28f810b0bb2) (w 0xcd41e541b584da 0x4d41588312836f 0x24ec15385a6826b 0x244433c411f823e))) (q (q (w 0x13bc437837c8377 0x53c2a1809d0786 0x18f42e4827b012e 0x149431986f30e96) (w 0x24a204bc4a10a1e 0xcfc0d141bd848e 0x207422a84c1064e 0x1cbc44941a3858a)) (q (w 0x21c41d880c8837f 0x6aa064c7ff037e 0x6c427141ab889e 0x70e136863e8363) (w 0x6aa0e3c26d13e9 0xe9400b41c98a22 0x372043c249010e 0x15205fc107017e)))))))))) (q (q (q (q (w 0x163c0b040dd831e 0xf0c09d883882c3 0x1d2c37987e9043a 0x119431b41d18942) (w 0x20b429a41d38556 0x5e20eac6f310fa 0x18cc2e486e50de6 0x201a0bcc63d0c6a)) (q (w 0xde415b83c30182 0x240c40340c186f6 0xb7c0bf82b70d3a 0x1d042a141dd85ca) (w 0x8640ba821e83bf 0x165c07f85b482eb 0x1544b7806481ff 0x78612189a280cb))) (q (q (w 0x18e2023c04701b9 0xc7206ec273095a 0x150c37c88631262 0x14a428b84110f92) (w 0x120c093841c83c7 0x94424187bd03cb 0x5f6097817c83cf 0x2e31e800b0c65)) (q (w 0x1e8a0f4c07112f1 0x65426341eb87ba 0x7a603881e909be 0x139a0f6c4b5103d) (w 0x6060c0848d02f6 0x23b20fcc7d305e5 0x1bb420684090756 0xa2c47b41fb8f9e)))) (q (q (w 0x2d410d41ff87e6 0x1c1a05ac19d02a2 0x51c0c84151833a 0x64628887af04da) (w 0x6a41de83270815 0x80e1ef855d1112 0x22241d6862b0199 0x23f433040cd8aba)) (w 0x124413186630566 0x2e433c83ad102a 0x40f 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6287839156976330528628998995689493),(1,75263933868855918030454837),(5,13909308957867649703977),(7,4686035974915774218269),(8,15101255893),(9,105015642398841),(10,127557309087877),(11,309521584181288437595578474516),(12,515042602433362833698198765704),(13,7748194943147648823081680679305247),(14,108312298430598),(15,120410952949910),(16,9445872500154973216928),(19,11437526295343385714695),(20,886458763716739102561779728391),(21,963886880704634934),(22,4612100396326914007069),(23,12281348129),(24,72846304040971589140291767),(25,1032479775865302696978226315317),(26,113262516691087),(28,10604478497),(29,15033679905),(30,2040039),(31,127557308047369),(32,1139543211977056444),(34,9195020328),(35,72846340749784110129520680),(37,9195003944),(38,9731907624),(39,1044958823239434373),(42,8560118009300698333224),(46,132506520756388),(47,923325345322639495),(48,53199193144132843315757192),(50,574473698252265853157117050920),(51,9408924968811891450064),(52,13577366650333441073193),(53,86871888371745),(55,1153061708313092311),(56,16175145000),(57,15033565217),(59,4686036006804967055413),(60,140203236532310),(61,13909417040410885677094),(63,968361341596360756),(65,1441185968370737169),(67,37783396506504935760109597),(69,1148550411634614448),(70,8560329701575210754183),(72,1148554810285105371),(73,11437553313092724973609),(74,117108525670534),(75,4361032538129263103672664084357151),(76,14020097521897922011165),(77,8322211925),(79,126035128889807458127224885),(81,38388006967746293205024828),(82,16107970680),(83,36574359943352377787457558),(86,140203236450511),(87,1022576860346047418264533614639),(88,122060220391556),(90,968374534258720808),(91,9372026980363983839438),(92,9408924968811555643564),(93,765124324423195948499975774261),(94,1032506373524700886170258415676),(95,47189460025189667374672633244995002388),(96,64985297399527713002004542),(97,140202699579596),(99,123709756268701),(100,1148538315932868765),(101,76473450466227646342152368),(102,792358703498777300211867508796),(103,1616862092596797462),(104,37783396443427600794378269),(105,792359005804023688162142953504),(107,15368921175),(108,1148550411634647206),(109,124826203092707527279206455),(110,14093884498194169913391),(112,4686017987455299608605),(113,7748766872050815134043690043424806),(114,9445746390018483814557),(116,4686036011203349512284),(117,7564052382712339865754),(118,7564052382712138514580),(123,4103684240270081020109785913825478075411284012),(124,37783101291044113199169589),(125,123709488201878),(126,38388007003777839204311069),(127,4888612898608763952217470113390737),(135,4686036011203349512252),(136,31435797993682744155455493),(139,38388006895679352244461621),(143,51176819471702395435077741809009590276),(144,1878069771338424340),(148,38387564205356124442370086),(149,30225470027841188217004036),(150,95118829191208),(151,95118829854760),(152,33854018585813373099032620),(153,886442145340542829720847048774),(154,623994323909329192188529123368),(155,828757449729155124),(156,1026915284114505781),(161,31131795439656287464644612),(164,21460573363691889757585447),(165,9445881505702477226135),(166,115464222261430140369600559),(167,38387859393794253418905662),(168,9408807852127740657704),(169,127005875298344),(170,32946918338680239438643249),(171,1052364497245899770231578312751),(172,136905372803112),(173,97318390079528),(174,860287595594170409),(175,1035923583015108649),(176,1035946124010438823),(177,101717039816745),(178,130870573684141169553350697),(180,114859316629765052525092893),(182,10920940921525658525704),(183,63473212966840619965446290012455157804),(184,56826413324834500674486412),(185,37783285573811974187565088),(186,855784544581787688),(187,1711436583985127484),(188,7646782895129944035435735413088278),(189,132503030833192),(190,70124191570776442023223336),(191,16712015912),(192,9445818459157528158248),(193,15638241320),(194,72846303851792363083071528),(196,15638257704),(197,117106109390951),(199,132503030603816),(200,3568541233077613930667585919190540994719506450),(201,38388007003780588386484328),(202,132503030849576),(203,97318524297256),(204,114859316629765052390809620),(205,4685743240939995267092),(206,101717106917416),(207,136351857418281),(208,3416421),(209,9372026980363983839378),(210,1044958823038181559),(211,886461786547801479550077362208),(212,1148557009174143191),(213,64379912125497863817306153),(214,8892375605650248097928),(215,77076658781228878789648436),(216,72846562344937562891042856),(217,123709353992340),(218,589407609877630692957803610338733404258335),(219,106389641527147772424486943),(220,140202431144086),(221,1015892),(222,1441214007326711853),(223,117111814070405),(225,36574359943351278275657759),(226,4685900878472496381983),(227,2213857015963857444884),(228,64379912125489617480097833),(232,68625756456078315395662742737931534439),(233,132506520756360),(234,1022603457747123634779745738814),(238,338955801356834157816193835365467410546708),(239,38387896309803694757904416),(240,1387177408666705940),(241,520010942184180883266804128604303265316908),(242,107599010100150317097590829),(243,37783433336941040000999469),(244,5192925804921273132636621099343912),(245,9445818456959310553295),(246,132506655056079),(249,126035018231857714532098067),(251,25993934493262710520725508),(252,77380144799409572540940448),(253,1153061707440627872),(255,631421964071191466391366787222),(257,631425893449107672498221351069),(259,792358703055987880199271186485),(260,71946858836378165180739819467572682773),(263,93696104915636158239940630),(274,2576145825246059586599376893771807),(275,1153045214564942042),(276,16710901847),(277,136351858475061),(278,136351858475049),(281,130870721258093759498174490),(283,1711436586065502237),(290,1711436584052023325),(298,14020088508101261893661),(299,103915527053364),(300,139100905914525),(303,1842018980395655174),(306,4685720721840937345044),(307,1441220604194979871),(308,1720444884563640379),(309,130568674500338612504674366),(318,37783101282031962719256605),(322,140200551743647),(329,1148537766177005772),(334,1441220607818833937),(342,127557107327109),(346,1148557008301686999),(348,3099219652963989602310),(349,4685743240939995136020),(352,7932991734247697342517),(353,116558701961237),(355,11807051246225162838048),(356,1085494518889906311),(360,1153060607929049303),(363,9445872500154033217681),(365,990909030036832393),(373,1010274529158647972564272996414),(376,1153061707440644256),(379,314470019275912685748916494374),(380,113945870734198511432958029),(383,520010609877164608597405894951950753234975),(386,42540448154296152099453737660669599901),(389,42540448221151261597998151962686292172),(391,13134545706772720951337),(399,1148550411634647175),(401,126458132373609),(402,9408979020254428274903),(404,13134644792563942072388),(405,124826276857169123924754470),(414,16980295892),(417,1044962121035686024),(418,9187564039927376830671),(455,123709756727446),(470,1148557008301646014),(480,1139536613564719249),(482,1783495277937418316),(483,1387177408398270484),(491,68010268689594545123598486),(493,999917329071726749),(498,1013430876330262687),(506,1013431976714780832),(507,1744948),(513,940927525705320017646215143444),(524,1139543211977195725),(525,107598567378292548068548676),(527,127008694296791),(529,4686036011203483729982),(535,8302025743298779676831),(537,1878069772076941372),(538,1153061706769203359),(540,4612122901679660310548),(547,111225861386506744732450857),(553,1085494519159070935),(556,2072628),(559,1876020),(575,1085494518890553540),(579,37480722248663321169739820),(581,132506654990502),(583,9335137996365679403184),(586,38386863039906499495591956),(588,2535581002713951915327828619804704),(589,13208413748962578186278),(590,85767611654165),(593,131956831363177),(594,34156250045217882449068076),(600,314474553374966073163514363964),(603,1148557009375387855),(607,2072696),(618,111225344864159682556985361),(619,111225787599528250737033264),(624,14093884496544566927454),(629,11843381719552337100862),(636,15938536383717355175986),(646,702644564997996597),(652,572010483016966175),(656,93699942342885268139728949),(664,14093884494344268242975),(666,124826276857169123924820030),(676,4685968442362444513312),(677,136901614297128),(678,2039860),(679,9482774990001538523286),(690,86321663098932),(698,1711436585126027349),(699,8302003194510894465076),(701,933473892936837314568285249577),(702,222652312633348),(704,4612194981816908029997),(705,15385147558008749203476),(706,3514653),(707,3547445),(712,1787975784867209222),(713,3320765255823988736044),(714,3547421),(715,105015642783903),(716,2250741493062791380996),(717,9408961001457536655543),(718,122060220588179),(719,140203236532439),(720,3547433),(721,990909026547179654),(723,217707194990636),(725,222105241501740),(730,72845455256526777952116878),(734,38388006931716393587351584),(737,3137847),(739,1744996),(740,3547447),(741,38388006922700398239588400),(742,8302021238599640678559),(748,3547457),(752,126034981293335217824931860),(753,4464643547772372779040),(754,126034354072493372836585513),(756,4686017987454964072479),(757,117111210000518),(760,3416405),(763,1878069769794920477),(766,138548934582325),(769,1396185707164639270),(772,3449189),(775,762589200042650530362150666244),(780,33853944789827131569438764),(782,7748194939218307931000001173766188),(783,1085493419378278533),(784,105015575683230),(785,11363649245956354228265),(786,3481969),(788,3023169),(790,1396163716932083743),(791,38388007003766291043885087),(792,4464580473187998277652),(799,4464643547772507095072),(800,356563305674173427034991362077),(802,959367336615452819),(803,4686017987455769378847),(806,15790975927630359339028),(813,56080864821288),(846,11363649242107862130708),(856,1035945576267456614),(861,14228070497),(878,4464580473187998097437),(879,14093884498194169839678),(881,3383607),(882,3416445),(884,1720444885033213983),(888,3210003715043230998548),(889,3383679),(892,108203214782563847118823494),(895,1441205211099373585),(897,1153061708514517182),(901,15503909014),(903,4464621029773900242961),(904,123709488029855),(905,4612235504314862706717),(906,140202162249863),(907,4612091385279905505326),(908,572010482547023901),(909,896317493198602372),(910,2629943),(911,136905372737720),(912,1144045712428294318),(914,118210855846020),(917,32946549349750620708782124),(920,127557107761288),(921,3416373),(924,14429708423),(925,117111746961555),(926,131956697145449),(927,140200551833772),(929,3449209),(930,4464580470438279503889),(933,3383655),(936,633901471333153050184327495877),(941,37783433282875301464145940),(942,117111746961556),(943,981901830580838548),(953,9408961006405338521757),(956,1387141674270367780),(958,1139531116677685405),(959,1396185707164614694),(961,11437512784544503603238),(964,2287666510258040504352),(966,9445818464106941382829),(968,4612235516959716245536),(970,14020088513050473570349),(971,11437535333328965910550),(972,1711436586065436741),(973,563012082002665504),(975,1711436586065559581),(978,4686035995257209282592),(979,1711436586065690677),(981,126035128835757662777286697),(985,14020097521898996146268),(986,1085495067840979080),(991,127008694264015),(993,118210789040275),(994,118209782145156),(995,10469482549),(996,38387490413869084560539692),(997,14093884489946423025695),(1002,9445746390018416697501),(1009,108203214782563847118823462),(1011,140202833797270),(1013,123709353599109),(1015,1711437685778513980),(1016,1135007172124975158),(1018,93701196901639459355156502),(1023,17114521807),(1024,126458199482487),(1025,14362288213),(1027,13208440776058035019846),(1032,14093884496544902029359),(1033,15503966423),(1035,107599010140683813456879657),(1036,4686035995257209094175),(1037,13134568226422474448964),(1038,130857387729111),(1040,140203907670231),(1041,1441221708136013856),(1044,69288544829105011698689134990238826502),(1045,968378385771577503),(1047,118203875909655),(1048,175925014814737),(1050,1148557009375469775),(1051,4219251282054889266484086431613062),(1053,14899929223),(1054,14429905031),(1055,14363033721),(1058,1044962121573073032),(1059,1153061708514517214),(1062,1720444884832075831),(1063,945856316234855744563084771390),(1064,119861197504711),(1065,35665599345142918205931542),(1066,1044948926292172936),(1067,968361341193601156),(1069,8560316187478465282246),(1070,9445881515601102094542),(1071,1396198901773951014),(1072,122060220588167),(1074,77078319244940828349309135),(1075,72845455265533977341075596),(1076,1153061708514058399),(1077,9445872500154502996125),(1078,1396172513025081391),(1079,108206203191135883687157858),(1081,572025878662783007),(1085,15827720793143261036564),(1087,14093884491596093464607),(1091,9445818463007429894320),(1096,1153054010859307228),(1098,1013431976714281105),(1101,1711437685778513949),(1102,1387155418031472669),(1103,228706539716712),(1106,1607818055877165076),(1107,14430101654),(1110,1153061707239088283),(1111,1720444885033271351),(1112,1153061707440185489),(1114,108202919607636518030991401),(1115,77380144830934769194107006),(1120,126035018231857714196570165),(1121,123709487833223),(1122,1013431975707672733),(1125,1139534415481462938),(1126,1148541614803345562),(1127,15101255887),(1128,8302034746649542385821),(1129,13577312605488242360361),(1130,1711436585126035509),(1131,127557309071495),(1132,1085495068646211720),(1133,37783396506504933276909597),(1134,1148536114761744543),(1135,1441220604396478496),(1136,8744801651410431770822),(1137,1035953266741813289),(1138,8818588628804915822788),(1142,15101280465),(1146,15385147558008279416877),(1148,14093884496543895789647),(1149,37783396506504934216425501),(1151,14094316844858177626215),(1154,1441221703773716511),(1156,118210788761747),(1157,77380144799411770892746909),(1158,122060220391571),(1159,123709487833235),(1161,16979533921),(1162,8322490465),(1164,2039932),(1167,11437445226700862644246),(1171,4686036011203080994878),(1173,67102135271650004401569934),(1175,1121528813466673185),(1179,1711436586065633325),(1180,208915598770235),(1181,11363649242107258052628),(1182,93091014622874453569339398),(1183,1015860),(1185,1085494517749563588),(1186,13577312604388730724423),(1187,3969881134529877421745685483828732001161388068),(1189,1441184868859109393),(1190,139103322218702),(1197,1387164214124494893),(1202,123709890871453),(1204,1015895),(1205,940927521757234839684985036850),(1206,1044962120431878255),(1211,124826276857168573564903465),(1214,85770296336469),(1215,1441214009675595793),(1217,14093884491596093440031),(1220,1396198906136027189),(1222,15033098325),(1223,2039908),(1224,10469777441),(1225,126451958226985),(1227,16979255381),(1229,126459139006569),(1230,119861063303365),(1232,2072663),(1234,15033376855),(1235,1044958821762605192),(1236,131955690512489),(1237,2039892),(1238,1148550411634614491),(1241,633902378027517761154866208951),(1242,1441221702901375008),(1243,963857191810539654),(1246,1013430876867125393),(1247,4686036011203685048382),(1254,4611965270744698748960),(1258,123709890928846),(1261,122060220588191),(1264,4686036011203080978492),(1265,9445872508951267623118),(1267,123710025162956),(1272,127008962699430),(1276,8560316192426536075462),(1277,68010268689594547740868765),(1278,1148550411231936732),(1280,9445818456959310586071),(1281,136905304219689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2711886,get4 s2711886 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2711886 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x14f2106c8351299 0x158c25b8491129a 0x63411c88ca8423 0x10410884b905e6) (w 0x6a61d681a9096e 0x233425c88ad051d 0xf7c2b183af00de 0x8460ed84d480df)) (q (w 0x100a109c3870cdd 0x12c09a82b10102 0x167433880090306 0x19a433c809f10c2) (w 0x10ba10ac6e50cea 0x144444f421b91da 0xef43e380cc843b 0x4ac00040cd856a))) (q (q (w 0x2241b4819111ea 0x7bc3188779010a 0x19e410a824b013e 0x17642e48587019a) (w 0x1444292863d0c6a 0xdc433984a30cea 0xebc45b409f87be 0x178c24e81cb0776)) (q (w 0x5e1258395002e 0x2142e981471051 0x7bc0e388df02e6 0x1554334866304c6) (w 0x11040c080b9086a 0x144412580171336 0x83408286730cf2 0x158c448840d072a)))) (q (q (q (w 0x14fc04f835500e2 0x20fc335821307be 0x27e150841a802f 0x46417183af13f5) (w 0x4ae1ab804d112a 0x15dc2b2804b0269 0x197c38786631186 0x4d60c184c90256)) (q (w 0x27c1b389450931 0xca40d3849b0aea 0x117c33884770822 0x1d2c31282670276) (w 0x85c2ec81a10dca 0x18d4319863b0cc6 0x67401780130c7a 0x19a4339852502a2))) (q (q (w 0x21bc17141918cf2 0x11f41ab804d094a 0x5dc29d865f09de 0xa7411b824504aa) (w 0x4d433083a5049e 0x18f42ec86790306 0x18cc3a586350dca 0x3dc33041358a4a)) (q (w 0xd9c29d824d049e 0xca42ba8939013e 0x4d433884770822 0x68437286250ce6) (w 0x64429286350c76 0x1324192867907be 0x19ca07bc0170426 0x116207bc0f70a22))))) (q (q (q (q (w 0x11c08d4135802e 0x21944fc871b12ca 0x4b40c0835500e2 0x54405c819d0b3a) (w 0x158c448866905e2 0x11e1ef867506aa 0x27433087f50f3d 0x117c43287e712ca)) (q (w 0x1c42b18891072a 0x18d42e486e50cea 0x19e41ef85250c7a 0x5c09a80470a2a) (w 0xebc14982f2808f 0xf7c2b188910776 0x84c07b8046825b 0x266a023c3830cda))) (q (q (w 0x19ac023801708be 0x144428a86a6802f 0x2a6054821e808f 0x84c1c18079002d) (w 0x158c1ef8846802f 0x15c0ad807480f3 0x5c33540758226 0x12cc1f38550802f)) (q (w 0x167400440f78ac6 0x7fa021c0490086 0x2741bc41358166 0xcb40364151841e) (w 0x10c028896505be 0x252c32f889506ae 0x19c409a82b10cc6 0x205c12581050cc2)))) (q (q (q (w 0x2433c82c70bee 0x19a42ce8861019a 0x18f431a85d90342 0x84c1ef85110a4a) (w 0x10e339801708a2 0x18f42e481510ce5 0x114402185150a4a 0x19d410983df002e)) (q (w 0x183a021c3830cda 0x167c02140518b22 0xde2021c8030426 0x23ec342814110be) (w 0xf5a036c51504da 0x19c2066c3df0372 0x127c312806908be 0x4c29285590c76))) (q (q (w 0x114433986690a22 0x80c33c806987be 0x4d610980170086 0x231420f80ad05e5) (w 0x2b610983df026a 0x144401781d911b5 0x19cc33486790cc2 0x5c021845908a2)) (q (w 0x2b6109859f015a 0x19ca09ac0b30cc5 0x149431e85c9123e 0xbca0a8c4510a2a) (w 0x198c0638577035e 0x33404e822d02a2 0xf7c0218523118a 0x5c10980ad040a)))))) (q (q (q (q (q (w 0x8dc04e8796819b 0x198433c814106f2 0xf7c06683250ce6 0x18d4372863d0b92) (w 0x114405685150a4a 0x84c2cf80170426 0x167c034893e815b 0x464331865f0e8a)) (q (w 0x5c2288043022a 0x9f2034c213015a 0x117c33c8671074a 0x41400b804308b2) (w 0x19d40348661015a 0x1552021c66b1006 0x84c034c56307be 0x1c0a056c2630086))) (q (q (w 0x2b440140cd8ac6 0x5460348042815b 0x11240a880cd0d61 0x20020a8c043002e) (w 0x3360218525019a 0x36606c831f02b9 0x8f40d482070d59 0x20d44f1415b852e)) (q (w 0x1a1a0aec3df0ac6 0x13b444e815d025a 0x175439987430a4a 0x2b4021815b0ba6) (w 0xe0c336893f0426 0x13b4274896a82b7 0x1ccc37287430a4a 0x92c14b85d30baa)))) (q (q (q (w 0x7e4063806e82ef 0xbc3f8890b00d2 0x176414d8297020a 0x14cc02185630c7a) (w 0x12cc339406987be 0x1be1ef85630aae 0x1bc0098821008d 0x10c03485250a22)) (q (w 0x2b4109815b02ee 0x12cc22d878c80d3 0x334400873f06aa 0xa6c2ea87430a4a) (w 0x5dc034802b005e 0x10c2b180ad02b6 0x158c178402b8426 0x176414d81050086))) (q (q (w 0xac28a85250c7a 0xe0c33680ad0426 0x1a606c86a48057 0x2408d80490c3d) (w 0xbc414588610b3a 0x238c35383df025a 0x158c00b84490d62 0x84c01581510086)) (q (w 0x1a447689b280df 0x10f403784b3135a 0x10c2b18017089e 0x1a6109802b02a2) (w 0x1be0158993002d 0x1bc03c80d90d71 0xe0c0a88069040a 0x5c015844f0426))))) (q (q (q (q (w 0xdac100402b8086 0x92c09287ab0bca 0x10c0ae867880d3 0x1be1c1866d0426) (w 0x23740298049106d 0x233c0af80090cbe 0x16741aa8861030e 0x10c0e586690172)) (q (w 0xf7c015801703ae 0x72c021808b0426 0x197a024c02b0426 0x4b403686631162) (w 0x75c03780430ac6 0x18f42e483df0056 0x84c02485150a4a 0x84c0218079002e))) (q (q (w 0x112403c86728057 0x5c10980430056 0x1a0a00bc66b1006 0x4c2ac402b81a2) (w 0x15bc42e40438cf2 0x4428287ff0a46 0x2142024c813002e 0x6fc06487250e76)) (q (w 0x17f436e40538ffe 0x1b635686970d0e 0x19f4125806b0385 0x1b74349406f8d02) (w 0x1d2c29c81330d4e 0x18d431982630dca 0x11c03585250c7e 0x11c03783a104a6)))) (q (q (q (w 0x1a8c015868e808f 0x1562015c06d008e 0x4bc21a828509b2 0xabc02582e500ca) (w 0xac055822b0e4a 0x20ec1bb82b700a6 0x1414291807106f2 0xfdc40980170092)) (q (w 0xc8c00b402b802e 0x1552015c8130056 0x1414009804309b2 0x12c1728679002e) (w 0x20ec2ce8009055e 0x5c024850500e2 0xae00b80110056 0x5c021c5050cf1))) (q (q (w 0x19cc0e48670808f 0x204c28486790093 0xfdc00b85050056 0x18c4334402b802e) (w 0x168c41e824b0102 0xbcc00b83bf0eba 0x19601583ef07d2 0x17fc2c281b7017d)) (q (w 0x10e42c1864d04e2 0x872035c3a10496 0x1424338865b017a 0xe843cd806b0102) (w 0x19d4330824b01a2 0x5c1b8804700ca 0xfbc1f482f305ea 0x198c00b89a90056))))))) (q (q (q (q (q (q (w 0x5d2023c02b07e6 0x34447d866904c6 0x266c33986610a22 0xb74162837500a6) (w 0xaa41a685090f6a 0x11c021866300e2 0xfa417983f3002e 0x250a023c02b07de)) (q (w 0x10cc2f14053858a 0x19840ec85d30742 0x14140328675058e 0x5c02380430496) (w 0x1424029804880cb 0xbcc1548043069a 0x5c01583ef07d2 0x19d422880648093))) (q (q (w 0xf7c01d80470092 0x5c1fb802b07e6 0xb6c2d1850c8077 0xb74046804b060e) (w 0xaa4162870b05c2 0xf7c01d866e808f 0xfc4495402b8056 0x2cc1a480630b6a)) (q (w 0x9c2cc403b8226 0x24c28a826f02ca 0x152c33b40278b92 0x25fc31482108093) (w 0xa6438e800080a7 0xaec28d826f0a32 0x196026865e80c7 0x1ae428885505e5)))) (q (q (q (w 0x1f141ba804b0e61 0x5fc2a585270a9e 0xe74335406d8186 0x12fc33c867709fe) (w 0x124c39081b080df 0xa1c1408597069a 0x229c00f821905e6 0xf42a580b306f6)) (q (w 0x2294187407982b2 0x52c1bc408d824a 0x26ac33b40938a4e 0x19dc01e86728157) (w 0x2e60a08602815b 0xfd205fc5691401 0x89a061c0b3003e 0x2462b0809107be))) (q (q (w 0x9bc371898903a9 0x1be037866e8193 0x242ce80ff1055 0xab402f886702be) (w 0xec08982f300b2 0xf4059801f06b2 0x72c02a401f88d6 0x15627582988077)) (q (w 0x198c13a878909da 0x92c2948671024a 0x103c082867b0786 0xd4403384050faa) (w 0xd142b480bf05e6 0x30a066c39509fa 0x33405240c387c2 0x29603784fb0cf2))))) (q (q (q (q (w 0x15413782750d19 0x92c29486730a2e 0x103c1e181050cf6 0xd4403384050faa) (w 0x2fc29382f30a96 0xf40ac83450ad2 0x19d403b866880cf 0x19cc08a80c300ce)) (q (w 0x152c33440bf807a 0x19c413a80a28187 0x92c33a84fd0cc6 0x19c01e80bf0ce6) (w 0x28c048867a8147 0x19e403780a500ce 0x2462033c39509f6 0x19e03389ab12fa))) (q (q (w 0x19da037c355085d 0x7ac179406780ce 0x2462b3841905a2 0x149a030c19700c1) (w 0x25f433540a382fe 0x2fe1c7821a814b 0x32a066c04b02f9 0x159c168848f10a2)) (q (w 0x3460f7869c8197 0x36608583cd0449 0x18412c81710319 0x9ac1e282ea80c3) (w 0x17242c8825f0cba 0x9bc0948001028e 0x33c40340ff8a2e 0xb0406082b7013a)))) (q (q (q (w 0x3062e384a104de 0x264413240cf8cd6 0x1aa094c2c30cc2 0x134a097c04d0782) (w 0x55c000836d0e56 0x1b8c37985f10c4a 0x175c278852f0792 0x77c2a485d10ba6)) (q (w 0xce44bf8247047e 0x1cc32f806303b6 0x33c094877d025e 0x7bc033837101e2) (w 0x30413784a10a3e 0x6d2000c67702fe 0x36432e833900ca 0x5fc335866310fe))) (q (q (w 0x8f400e80ea80c7 0x24f40ee807500c2 0x3fc02f834f00b2 0x27c026806b0226) (w 0x5142d986050cbe 0x1df40648053028e 0x4a421f841105ee 0x3c4000866b0ce2)) (q (w 0x128413780c100c6 0x19dc0bf806706e2 0x19bc056867b03de 0x19ec03b86788003) (w 0x19dc000803d0ce6 0x15b406180a28003 0x633b8001097e 0x263a00ec04d134d)))))) (q (q (q (q (q (w 0x19e412580038006 0x19d433b800109f6 0xd9406d85a68003 0xa42c383c700a2) (w 0x1844327864310da 0xcc08888d50b82 0x104423b80f90b02 0x92c27e8671087e)) (q (w 0x19cc33c866b0a3e 0x13fc0f784fb007a 0xea019c67700ce 0xccc20e84d7023a) (w 0x192c17286090c4a 0x12c46a829f0c92 0x10fc208847701f2 0x21842ce86710012))) (q (q (w 0x19a42a5806d09fa 0x13ec01e86730cf2 0x4033803302fe 0x276a000c6750cee) (w 0x2019c6f311fe 0x742000c6771406 0x24ec330403b8a2e 0x233c0f440518586)) (q (w 0xf84202830b0622 0xf41aa84fd0ad2 0x47a029c46b09f6 0xb406f81230602) (w 0x2644330820103c2 0x1bfc32f801f0586 0x19ac08b866900f2 0xdc4439866309fe)))) (q (q (q (w 0x193c2ca85870bb2 0x14e432186f301ba 0x19ec28b85290496 0xf433984fb0cf2) (w 0x14c3888162803f 0x1b7a029c71f0022 0x198c13a8819125e 0x1bcc00f866f00a6)) (q (w 0x14a412585390c86 0x19cc33d86790a2e 0x427d803d00ce 0x5ec066401f8cee) (w 0x24340b081630012 0xfcc38a88690126 0x157c293803d086a 0x6400e405388d6))) (q (q (w 0xd4310804d031e 0x1f9c2aa811b02c6 0xd541ef82f10b36 0x11ac2af8527025a) (w 0x16aa00cc0530ffe 0x13e40a281270a5a 0x8244e680a10afa 0x214044836302e6)) (q (w 0x147c0e3826d10a6 0x1044125810b03de 0x57c3e2821e803b 0x98c32f84b9055a) (w 0xbcc14c894b01a6 0x24c3d583e90ba6 0x743348049107a 0x19ac338810b0496))))) (q (q (q (q (w 0x198c33786730cf2 0x149c3ff80530032 0x7c2af84ff09fa 0x19c1b884fb08d6) (w 0x60008677007a 0x663f586450011 0x1b94090836911a9 0x7e1d2802c803b)) (q (w 0x19b2016c10d001d 0x3c33440358002 0x8a433b400f8cf6 0x19da01ac66f006a) (w 0x19da001c0350006 0xcf435a404989fe 0x4336809b0092 0x12c022800880a7))) (q (q (w 0x14c1258002808b 0x50c31140038cea 0x12e2d0858702da 0x14e0d089470bc9) (w 0x7bc0fe82b90ef1 0x198c439867880b3 0x18627e867680bf 0x11ac01e800100a5)) (q (w 0x110c09286770006 0x7432a884c80a7 0x221c2728475093e 0x172c29481cb06aa) (w 0x19a4024866b0136 0xd42b485270a96 0x19b401e86730cf6 0x19dc00181590002)))) (q (q (q (w 0xbbc1dd8304803b 0x19c4185805105da 0x18423583550176 0x265c04d898d0ad2) (w 0xf433d80ab06c2 0x433680030cee 0xa7c43d401d803a 0x15441e388e50b76)) (q (w 0x1dcc1f3849d014a 0xd7427d8679007a 0x13fc335898d06aa 0x19dc00e855f08d6) (w 0xd600180010cda 0x23842c88023059d 0x72c0e788870b4e 0x41408c82950cbe))) (q (q (w 0x1744072895b0a5a 0x1b8c24e87331182 0x18b413686f10b82 0x14740f780350cc6) (w 0xf433986710822 0xd5433c824b06ba 0x13fc335898d10ca 0x13f4000866d0abe)) (q (w 0xc33b846b09f6 0x235c1674035803a 0xfc025404985ba 0x183404487e30df2) (w 0x1d44187808d093e 0x14c3088049053e 0xd4334854b0886 0x2634125835510ca)))))))) (q (q (q (q (q (q (q (w 0x13ec293866b0cf2 0x19c428e846b09fe 0x4336803d0ce6 0x19dc00e84fd0abe) (w 0x3cc11940018006 0x90c0f8853104ee 0x143c31986f30c7a 0x18ca001c5290002)) (q (w 0x7628785250192 0x18742c983fd1045 0xd629488f9072e 0x1d7a01ec41103cd) (w 0xbca01fc3f107d6 0x204c1f883eb008e 0x12e3e181a2808f 0x148409d83c3109d))) (q (q (w 0x18f42e4826f0c06 0x38a029c6330de6 0x1444256813f04e6 0x45405f40618892) (w 0xfc1ed40638166 0x19600b86b6807f 0x68a027c04f0161 0x31c1794067921e)) (q (w 0x1ae1db81b307ca 0x1b63cc84811035 0x423b844b01f9 0x1e540e284e080e7) (w 0x18cc17c86e50de6 0x11144df85250c6a 0x14a4000850f0942 0x1241ec899c80eb)))) (q (q (q (w 0x1ae08a806a8093 0x14244fe886513a9 0xb14025407780e2 0x2cc02e80fa8097) (w 0x105c334811d0ce2 0x21c389801f0eb6 0x143c33082c3014a 0x19ac015867b0a52)) (q (w 0x215a00fc0010022 0xebc428837d002a 0x7c08a88d100de 0x561aa83e11186) (w 0x198c05280391031 0x4242de8668803f 0x134022865f0f86 0x19cc25882c5035a))) (q (q (w 0x1c400a866304ea 0x4015867b0cea 0xe6400187c880bb 0x191c29284230746) (w 0x104422081e713c2 0x19ac294850f00ba 0x5433182750022 0xac33d867500e2)) (q (w 0x66430c405d8002 0xda41e987330dca 0x1542e983030732 0x143c48287911032) (w 0x1e613a80010a52 0x13409581d313cd 0x42403c408780e2 0x17433880870cbe))))) (q (q (q (q (w 0x5400f86630cd6 0x19ec008867500e2 0x7e12580010056 0x176437980af0069) (w 0xf41cf863d0c66 0x266c20889e10a4a 0x171c28480470ce6 0x143c02f83870cd6)) (q (w 0x14a4299867500e2 0x19bc000802b0cf6 0x7e336824b003e 0x66c4a681a50cd1) (w 0x21ac1f082c30122 0x44000802b0cf6 0xd606581cb0ace 0x46c24a83c30041))) (q (q (w 0x198c13a80110586 0x86000802b0cf6 0x9640f5804105e5 0xf62b382d1077a) (w 0x198412480350041 0x72c0ca818f007a 0x19e403885670196 0x19bc48980008043)) (q (w 0x19d400f80210cf2 0x414320401f8cda 0xb1421789bd0946 0x3ec1be83b90696) (w 0xac33d850f0166 0x861f084c90002 0xac25180670e79 0x17dc0108678806b)))) (q (q (q (w 0x149431886350cd2 0x4433582c3006a 0x4015867b0a1e 0x2010c6610992) (w 0x11c251403d8d76 0x19c43a181830a4a 0x143c04c80730c92 0x4336802b0cf6)) (q (w 0xf4021801f0992 0x7c33680210cde 0x8633082490cc2 0x111412481c70cb5) (w 0xac33d803901c2 0x198c330801f0002 0x19b400882c30042 0xf438c866e807b))) (q (q (w 0xac33d80210cc6 0x8633686610002 0x13a01ec0b301f5 0xf840c4841f058a) (w 0x132401a801c8083 0x454462803d0cd2 0x10433983e10042 0x19b4015867b003e)) (q (w 0x1ce404a401d8002 0x19b401086bb007e 0x76000801d0cde 0x2dc13d873d014d) (w 0x1c2c3df8669013a 0x23b442280450f86 0x143c0c4841f058a 0x1324000802b0cf6)))))) (q (q (q (q (q (w 0x19b400e8663003e 0x2254418865e806b 0x14d419583c30292 0x9d413481bd1306) (w 0x18cc1de85d90de6 0x25c29286790c7a 0x19cc25184a100ea 0xac33d850f006a)) (q (w 0x7c26480010cda 0x8600e86630042 0x6243348153086d 0x1e0a01ac66d058a) (w 0x127c09d87cb0b86 0x4287881d13e2 0x25b43e5403d84f6 0x18cc03d86f30276))) (q (q (w 0x9ec01e873d0a4a 0x143c0c482c5006a 0x19bc1e6801f0992 0x19ec00e86630042) (w 0xd6000866d0056 0x19cc2518275029d 0x8433783cd006a 0x4336802b0cf6)) (q (w 0x74331801f0992 0x236416485ea803b 0x2a200fc071008a 0xbca010c1530026) (w 0x173402683430f6a 0x3c01681050cbe 0x19a41aa853f00e2 0xdc441f801f0042)))) (q (q (q (w 0x400e89a10cf2 0x1984047806a801f 0x441f801f001e 0x3e337801d06e2) (w 0x15c02681390309 0x42401c80e70cbe 0x27544db807d020a 0x87c13a824b00aa)) (q (w 0x19a40a980130916 0x3c33183d10c5e 0x142400f8005000e 0x144c1b8866f107e) (w 0x268433c85290002 0x740008385003a 0x63c39d811a800b 0x7c43282f303f6))) (q (q (w 0x26b42b180f70116 0x5c4d2850900e2 0x44d080050cf6 0x3544114005803a) (w 0x1e1cd81e303c2 0x1ac01180811279 0x120400386610032 0x5343f787a70cc6)) (q (w 0xdc441f86e90496 0x1b9431e85870bb2 0x79431986f30e96 0x144c29286350342) (w 0xe0c0dd85290822 0x5a402c40078002 0x19a40f780290496 0x6ec29481f3000e))))) (q (q (q (q (w 0x17242e384110706 0x18d4372863d0b0e 0x62c29286330e96 0x144c1b8866f107e) (w 0x219402440078002 0x1424003867b00ee 0x19bc41f83550a0a 0x1c400e83710002)) (q (w 0x741c280050ce6 0x20409040058002 0x171c1258477017a 0xdc441f80050cea) (w 0x149431a83830376 0x1e000801d0a26 0x3e00080d70039 0x14007873d000d))) (q (q (w 0x161c03440058002 0x113c292863d0c6a 0xf4c0aa40078002 0x5dc00183030732) (w 0x149408789e1124e 0x198c22482750c8e 0x119422980150ce6 0x1412580070ce2)) (q (w 0x19ec28780110cd6 0x20a001c0010056 0xb5c331865f04ea 0x17642c3805110d6) (w 0x1422785250c7a 0xac33d850f0022 0x140c33840078002 0xc33c8567000e)))) (q (q (q (w 0x1782001c67506aa 0x1b9423b87b306d2 0x1422885250c6a 0x198a003c0010a1e) (w 0x12c339803300ea 0x132429480070ce2 0x1422885250c66 0x4015867b0a1e)) (q (w 0x197c1e18894800f 0x198c13a808305fe 0x49402883bd00c6 0x68431e85870bb2) (w 0x149431986f30c6a 0x19ec287800508a2 0x1c33c80010056 0x3e008866b0006))) (q (q (w 0xbec13a81bd090d 0x111c4698269026a 0x19cc25080610076 0x76400786710096) (w 0x1bcc3128007033e 0x18cc31d85d90e96 0x132422885250c7a 0x19ac00285230006)) (q (w 0x19ec287866f0022 0x14a001c0010056 0x2c33982c508b6 0x14338844f0a4a) (w 0x4015867b0a1e 0x18f42e480b8800f 0x114c33984490a4a 0x19ec2878005000e))))))) (q (q (q (q (q (w 0x9a003c0010056 0x161c06880850112 0x1422885250c7a 0x2da005c0010a1e) (w 0x20bc45a400f919e 0x19cc2508977041e 0x1d2c0058671001e 0x149431e86330b92)) (q (w 0x19a4003867508a2 0x19ec335850f0006 0x4002802b0022 0x6ac2e340038cde) (w 0x19b44b48513000a 0xe0008003107e 0x143c00281ab0ce1 0x1aec000802b0cf6))) (q (q (w 0x245433680010006 0x1aea002c0010006 0x400180050a12 0x60018001070a) (w 0x117a001c3c30af5 0x42a640058002 0x2e00083f6800f 0x26d4411816f115d)) (q (w 0xc493400f8a52 0xe13784490a4a 0x116200ac001026d 0x412b40178002) (w 0x76000807e8033 0xba00fc0010ac9 0x40ce40218002 0x600080b48047)))) (q (q (q (w 0x108c120824d0261 0x1e92013c4b1124e 0xa61d2824f020e 0x19aa016c0650d65) (w 0x19dc109802f8016 0x2400a85968067 0x8c059801d0432 0x1c01940018002)) (q (w 0x8e44d8660802b 0x2592019c0050ce1 0x2344037885b057e 0xd60028355022a) (w 0x19b201cc44100d9 0x19e2008c0150022 0xe42c9403b802e 0x204419083cf004e))) (q (q (w 0x9d42f48423124e 0x208c31986f30342 0x1b9449b863d0bb2 0x14a428785250c6a) (w 0x940fb403d8066 0x5ac0b3877f001a 0x5e40e6813d01ea 0xc4578027001e)) (q (w 0x16842e485d904de 0x18d437289370c7a 0x18cc379803b0a52 0x143c019844f0a4a) (w 0xe40fa801a8007 0xf407a81790416 0x24dc0d0863d0b92 0x9bc29486350dca))))) (q (q (q (q (w 0x149431986f3115e 0x8a006c50f0066 0x1c401a400f814a 0x22bc1e1800d0cc6) (w 0x1bcc33a866d002a 0x18d4372800f0c66 0x4401d850f0a4a 0x401e8662801b)) (q (w 0x3c00686690042 0x143c29286350dca 0x6336803b0022 0x154330823d01d9) (w 0x19a403e83c30052 0x9d4084870b1026 0x198c32f87c31212 0x104026804505e6))) (q (q (w 0x7b423f841f058a 0x421e899b035a 0xec294850f002a 0x4433586750cda) (w 0xc3364001800a 0xc44b240038002 0x7c004805b01de 0xdc0c6801902be)) (q (w 0x40c10c80c50382 0x45400e81011056 0xf4331813507c2 0xc33480210026) (w 0x149431a86e5001e 0x19b433a8001089e 0x5428780110076 0x1c33b40018066)))) (q (q (w 0xe8c01740018002 0xba001c48101d2 0x19dc00080098706 0x129c38b4001800e) (w 0x43c33583990952 0xc00880e90326 0x19c433b84770896 0x1400080170cf2)) (q (w 0x1c33b8009000e 0x19b2001c67b0003 0xe33b80030056 0x41c1800b0059) (w 0x386770006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h32 h44 h64 h76 h100 h122 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2711886 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1314 u28 28) u58 58),(R u44 Z2448 44),Z3762⟩,⟨Z459,Z1591,Z2770,Z3945⟩,⟨Z773,(R u37 Z1912 37),(R u122 (R u121 Z2976 121) 122),Z773⟩,⟨Z1041,(R u44 Z2224 44),Z3328,Z1041⟩⟩,⟨⟨Z87,Z1422,(R Z2566 u58 58),Z3825⟩,⟨Z529,Z1729,Z2811,Z4055⟩,⟨Z896,(R u37 Z1972 37),(R u57 Z3015 57),Z896⟩,⟨(R u85 Z1108 85),Z2345,Z3515,(R u85 Z1108 85)⟩⟩,⟨⟨Z173,(R u32 Z1504 32),Z2649,Z3868⟩,⟨Z622,(R u100 Z1797 100),(R Z2853 u117 117),Z4144⟩,⟨Z945,(R u100 Z2043 100),(R Z3232 u64 64),Z945⟩,⟨(R u85 Z1167 85),Z2375,Z3574,(R u85 Z1167 85)⟩⟩,⟨⟨Z334,(R Z1548 u96 96),Z2682,(R (R Z3918 u12 12) u76 76)⟩,⟨Z698,(R (R u100 Z1868 100) u108 108),Z2907,Z698⟩,⟨(R Z988 u81 81),Z2117,Z3296,(R Z988 u81 81)⟩,⟨Z1215,Z2415,Z3642,Z1215⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1363 u28 28),(R Z2484 u108 108),Z3778⟩,⟨Z479,Z1597,Z2790,Z3960⟩,⟨(R u32 Z785 32),(R u101 Z1934 101),(R u122 (R u121 Z2980 121) 122),(R u32 Z785 32)⟩,⟨(R u85 Z1062 85),Z2276,Z3341,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1441 u76 76) u96 96),Z2616,Z3832⟩,⟨Z550,(R u100 Z1749 100),Z2815,Z4061⟩,⟨Z903,(R u101 Z1995 101),(R u57 Z3106 57),Z903⟩,⟨(R u21 Z1131 21),Z2351,Z3522,(R u21 Z1131 21)⟩⟩,⟨⟨(R u100 Z180 100),(R u32 Z1512 32),Z2656,Z3876⟩,⟨Z651,(R u100 Z1801 100),Z2859,Z4150⟩,⟨(R Z957 u17 17),Z2047,(R Z3236 u64 64),(R Z957 u17 17)⟩,⟨(R u85 Z1171 85),Z2390,Z3579,(R u85 Z1171 85)⟩⟩,⟨⟨Z396,(R u32 Z1557 32),(R u100 Z2689 100),(R (R Z3924 u12 12) u76 76)⟩,⟨Z720,(R u37 Z1879 37),(R u57 Z2919 57),Z720⟩,⟨(R Z1013 u28 28),(R u44 Z2130 44),Z3307,(R Z1013 u28 28)⟩,⟨Z1224,Z2420,Z3668,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1372,(R u57 Z2490 57),Z3786⟩,⟨Z495,(R Z1603 u96 96),Z2794,Z3973⟩,⟨(R u32 Z797 32),(R u101 Z1939 101),(R u57 Z3001 57),(R u32 Z797 32)⟩,⟨(R u21 Z1077 21),(R u101 Z2317 101),Z3427,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1449 21),Z2639,Z3854⟩,⟨Z556,(R u100 Z1754 100),(R Z2829 u53 53),Z4117⟩,⟨Z922,(R u101 Z2000 101),(R u57 Z3118 57),Z922⟩,⟨(R u21 Z1142 21),Z2362,Z3551,(R u21 Z1142 21)⟩⟩,⟨⟨Z284,Z1518,Z2665,Z3880⟩,⟨Z671,(R u100 Z1845 100),(R Z2881 u64 64),Z4162⟩,⟨Z970,Z2051,(R (R Z3258 u123 123) u125 125),Z970⟩,⟨(R u32 Z1191 32),Z2401,Z3614,(R u32 Z1191 32)⟩⟩,⟨⟨Z403,(R u32 Z1561 32),(R u100 Z2693 100),(R (R Z3932 u12 12) u76 76)⟩,⟨Z724,(R u101 Z1895 101),(R u57 Z2924 57),Z724⟩,⟨Z1020,Z2170,Z3317,Z1020⟩,⟨(R u57 Z1242 57),Z2426,Z3708,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1390 u89 89) u123 123),Z2560,Z3816⟩,⟨Z505,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z2802 u117 117),Z3980⟩,⟨Z818,(R u37 Z1959 37),(R u57 Z3011 57),Z818⟩,⟨(R u21 Z1083 21),Z2335,Z3495,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1487 85),(R Z2645 u123 123),Z3861⟩,⟨(R Z560 u76 76),Z1782,Z2841,Z4125⟩,⟨(R Z934 u81 81),Z2031,(R (R Z3181 u58 58) u64 64),(R Z934 u81 81)⟩,⟨Z1154,Z2369,Z3568,Z1154⟩⟩,⟨⟨Z288,Z1536,Z2678,Z3884⟩,⟨Z689,(R u100 Z1854 100),Z2893,Z4166⟩,⟨Z980,(R u100 Z2056 100),(R (R Z3263 u123 123) u125 125),Z980⟩,⟨(R u32 Z1200 32),Z2411,Z3619,(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z434 65),Z1571,Z2765,(R (R Z3938 u12 12) u76 76)⟩,⟨Z756,(R u37 Z1907 37),(R (R u57 Z2929 57) u58 58),Z756⟩,⟨Z1032,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3322,Z1032⟩,⟨Z1288,Z2435,Z3749,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1335 u89 89),(R Z2459 u64 64),Z3763⟩,⟨Z465,Z1592,Z2771,Z3952⟩,⟨Z775,(R u37 Z1913 37),(R u122 (R u121 Z2977 121) 122),Z775⟩,⟨(R u21 Z1044 21),(R u44 Z2226 44),Z3331,(R u21 Z1044 21)⟩⟩,⟨⟨Z88,Z1424,(R Z2590 u113 113),Z3826⟩,⟨Z531,Z1732,Z2812,Z4056⟩,⟨Z897,(R u101 Z1985 101),Z3052,Z897⟩,⟨(R u85 Z1109 85),Z2346,Z3517,(R u85 Z1109 85)⟩⟩,⟨⟨(R u100 Z174 100),Z1507,Z2651,Z3873⟩,⟨Z645,(R u100 Z1798 100),(R Z2855 u117 117),Z4145⟩,⟨Z946,(R u100 Z2044 100),(R Z3233 u64 64),Z946⟩,⟨(R u85 Z1168 85),Z2382,Z3575,(R u85 Z1168 85)⟩⟩,⟨⟨Z335,Z1553,(R u100 Z2683 100),(R (R Z3919 u12 12) u76 76)⟩,⟨Z700,(R (R u100 Z1869 100) u108 108),Z2908,Z700⟩,⟨Z989,(R u44 Z2121 44),Z3298,Z989⟩,⟨Z1218,Z2416,Z3661,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1364 u28 28),Z2485,Z3780⟩,⟨(R Z481 u12 12),Z1598,Z2791,Z3963⟩,⟨(R u32 Z787 32),(R u101 Z1936 101),(R u122 (R u121 Z2981 121) 122),(R u32 Z787 32)⟩,⟨(R u85 Z1066 85),(R u37 Z2278 37),Z3395,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1443 u76 76) u96 96),Z2618,Z3833⟩,⟨Z551,(R u100 Z1750 100),Z2823,Z4062⟩,⟨(R Z906 u17 17),(R u101 Z1996 101),(R u57 Z3111 57),(R Z906 u17 17)⟩,⟨(R u21 Z1133 21),Z2356,Z3524,(R u21 Z1133 21)⟩⟩,⟨⟨(R u100 Z183 100),(R u32 Z1513 32),Z2658,Z3877⟩,⟨Z654,Z1808,Z2863,Z4151⟩,⟨(R Z959 u17 17),(R u100 Z2048 100),Z3245,(R Z959 u17 17)⟩,⟨Z1182,Z2391,Z3596,Z1182⟩⟩,⟨⟨Z400,(R u32 Z1558 32),(R u100 Z2690 100),(R (R Z3929 u12 12) u76 76)⟩,⟨Z721,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2920 57),Z721⟩,⟨(R Z1014 u28 28),Z2135,(R Z3312 u96 96),(R Z1014 u28 28)⟩,⟨Z1227,Z2421,Z3670,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1373,Z2541,Z3787⟩,⟨Z502,(R u32 Z1608 32),Z2795,Z3974⟩,⟨Z805,(R u101 Z1941 101),(R u57 Z3002 57),Z805⟩,⟨(R u21 Z1078 21),(R (R Z2325 u105 105) u125 125),Z3456,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1470,(R (R Z2641 u113 113) u123 123),Z3858⟩,⟨Z557,Z1756,Z2837,Z4121⟩,⟨Z923,Z2011,Z3158,Z923⟩,⟨(R u21 Z1143 21),Z2365,Z3563,(R u21 Z1143 21)⟩⟩,⟨⟨Z285,Z1519,Z2674,Z3881⟩,⟨Z672,(R u100 Z1848 100),(R Z2883 u64 64),Z4163⟩,⟨Z971,Z2052,(R (R Z3259 u123 123) u125 125),Z971⟩,⟨(R u32 Z1193 32),Z2402,Z3615,(R u32 Z1193 32)⟩⟩,⟨⟨Z404,(R u32 Z1562 32),Z2695,(R (R Z3933 u12 12) u76 76)⟩,⟨Z728,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2925 57),Z728⟩,⟨Z1021,Z2196,Z3318,Z1021⟩,⟨(R u57 Z1245 57),Z2427,Z3713,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z1391 u89 89) u123 123),(R Z2562 u58 58),Z3817⟩,⟨(R Z506 u76 76),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2803 u117 117),Z4026⟩,⟨(R (R Z824 u76 76) u96 96),(R u37 Z1960 37),(R u57 Z3012 57),(R (R Z824 u76 76) u96 96)⟩,⟨(R u21 Z1085 21),Z2339,Z3500,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1496 u89 89) u125 125),(R (R Z2646 u113 113) u123 123),Z3862⟩,⟨(R Z562 u76 76),Z1785,Z2849,Z4126⟩,⟨Z936,(R Z2032 u36 36),(R (R Z3184 u58 58) u64 64),Z936⟩,⟨(R u85 Z1156 85),Z2370,Z3569,(R u85 Z1156 85)⟩⟩,⟨⟨Z290,Z1543,(R u100 Z2679 100),Z3885⟩,⟨Z690,(R u100 Z1857 100),Z2896,Z4167⟩,⟨Z982,Z2057,Z3292,Z982⟩,⟨(R u32 Z1202 32),Z2412,Z3620,(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z437 65),Z1572,Z2766,(R (R Z3939 u12 12) u76 76)⟩,⟨Z762,(R u37 Z1908 37),(R u122 (R u121 Z2973 121) 122),Z762⟩,⟨Z1036,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3323,Z1036⟩,⟨(R (R Z1310 u28 28) u58 58),(R u44 Z2436 44),Z3752,(R (R Z1310 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1341,(R Z2482 u108 108),Z3775⟩,⟨Z469,Z1595,(R Z2776 u53 53),Z3954⟩,⟨Z777,(R u101 Z1932 101),(R u122 (R u121 Z2978 121) 122),Z777⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u44 Z2229 44),Z3337,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z90 1),Z1429,Z2594,Z3829⟩,⟨Z532,(R (R Z1734 u33 33) u36 36),Z2813,Z4057⟩,⟨Z898,(R u101 Z1986 101),(R (R (R Z3074 u28 28) u58 58) u64 64),Z898⟩,⟨(R u85 Z1112 85),Z2348,Z3519,(R u85 Z1112 85)⟩⟩,⟨⟨(R u100 Z177 100),Z1510,Z2652,Z3874⟩,⟨Z647,(R u100 Z1799 100),(R Z2856 u117 117),Z4146⟩,⟨Z954,Z2045,(R Z3234 u64 64),Z954⟩,⟨(R u85 Z1169 85),Z2385,Z3577,(R u85 Z1169 85)⟩⟩,⟨⟨(R Z352 u69 69),(R u32 Z1554 32),(R u100 Z2685 100),(R (R Z3922 u12 12) u76 76)⟩,⟨Z718,(R (R u100 Z1870 100) u108 108),Z2910,Z718⟩,⟨Z990,Z2126,Z3301,Z990⟩,⟨Z1220,Z2417,Z3663,Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1365 u28 28),(R Z2486 u108 108),Z3783⟩,⟨Z491,Z1599,Z2792,Z3965⟩,⟨(R u32 Z791 32),(R u101 Z1937 101),(R u122 (R u121 Z2982 121) 122),(R u32 Z791 32)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z2304 101),Z3412,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1445 u76 76) u96 96),Z2619,Z3835⟩,⟨Z554,(R u100 Z1751 100),Z2824,Z4063⟩,⟨Z920,(R u101 Z1997 101),(R u57 Z3112 57),Z920⟩,⟨(R u21 Z1140 21),Z2358,Z3525,(R u21 Z1140 21)⟩⟩,⟨⟨(R u100 Z186 100),(R u32 Z1515 32),Z2660,Z3878⟩,⟨(R Z665 u69 69),Z1811,Z2866,Z4152⟩,⟨Z967,(R u100 Z2049 100),Z3246,Z967⟩,⟨(R u32 Z1187 32),Z2392,Z3610,(R u32 Z1187 32)⟩⟩,⟨⟨Z401,(R u32 Z1559 32),Z2691,(R (R Z3930 u12 12) u76 76)⟩,⟨Z722,(R u101 Z1889 101),(R u57 Z2922 57),Z722⟩,⟨(R Z1015 u28 28),(R Z2142 u58 58),(R Z3314 u96 96),(R Z1015 u28 28)⟩,⟨(R Z1230 u96 96),Z2424,Z3689,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1375,Z2554,Z3789⟩,⟨Z503,(R u32 (R Z1627 u28 28) 32),Z2796,Z3977⟩,⟨Z807,Z1957,(R u57 Z3003 57),Z807⟩,⟨(R u21 Z1080 21),Z2329,Z3458,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1475 85),(R (R Z2642 u113 113) u123 123),Z3859⟩,⟨Z558,(R Z1763 u97 97),Z2838,Z4122⟩,⟨Z925,Z2019,(R (R Z3179 u58 58) u64 64),Z925⟩,⟨(R u21 Z1144 21),Z2366,Z3564,(R u21 Z1144 21)⟩⟩,⟨⟨Z286,Z1520,(R u100 Z2676 100),Z3882⟩,⟨Z684,(R u100 Z1850 100),(R Z2884 u64 64),Z4164⟩,⟨Z972,(R u100 Z2054 100),(R (R Z3260 u123 123) u125 125),Z972⟩,⟨(R u32 Z1197 32),Z2404,Z3616,(R u32 Z1197 32)⟩⟩,⟨⟨Z405,(R u32 Z1563 32),Z2753,(R (R Z3936 u12 12) u76 76)⟩,⟨Z731,Z1905,(R u57 Z2927 57),Z731⟩,⟨Z1023,Z2214,Z3319,Z1023⟩,⟨(R u57 Z1248 57),Z2428,Z3722,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1392 u123 123),(R Z2563 u58 58),Z3820⟩,⟨Z512,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2804 u117 117),Z4031⟩,⟨Z883,(R u37 Z1969 37),(R u57 Z3013 57),Z883⟩,⟨(R u85 Z1106 85),Z2341,Z3501,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1500,Z2647,Z3864⟩,⟨(R Z563 u76 76),(R (R Z1787 u33 33) u36 36),Z2850,Z4130⟩,⟨Z941,(R Z2033 u36 36),(R Z3208 u125 125),Z941⟩,⟨(R u85 Z1159 85),Z2371,Z3570,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1545,Z2680,Z3886⟩,⟨Z694,(R (R u100 Z1865 100) u108 108),Z2903,Z694⟩,⟨(R Z983 u81 81),(R u57 Z2067 57),Z3293,(R Z983 u81 81)⟩,⟨Z1205,Z2413,Z3635,Z1205⟩⟩,⟨⟨(R u65 Z443 65),Z1573,Z2767,Z3940⟩,⟨Z767,(R u37 Z1910 37),(R u122 (R u121 Z2974 121) 122),Z767⟩,⟨Z1038,(R (R Z2221 u108 108) u123 123),Z3325,Z1038⟩,⟨(R (R Z1311 u28 28) u58 58),Z2439,Z3756,(R (R Z1311 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1362 u28 28),(R Z2483 u108 108),Z3776⟩,⟨Z478,Z1596,(R Z2778 u53 53),Z3959⟩,⟨(R u32 Z780 32),(R u101 Z1933 101),(R u122 (R u121 Z2979 121) 122),(R u32 Z780 32)⟩,⟨(R u85 Z1060 85),(R u44 Z2235 44),Z3339,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1435,Z2615,Z3830⟩,⟨(R Z534 u12 12),(R (R Z1735 u33 33) u36 36),Z2814,Z4058⟩,⟨Z901,(R u101 Z1987 101),(R (R Z3103 u108 108) u123 123),Z901⟩,⟨(R u21 Z1130 21),Z2349,Z3521,(R u21 Z1130 21)⟩⟩,⟨⟨Z179,(R u32 Z1511 32),Z2654,Z3875⟩,⟨Z648,(R u100 Z1800 100),(R Z2858 u117 117),Z4147⟩,⟨Z956,Z2046,(R Z3235 u64 64),Z956⟩,⟨(R u85 Z1170 85),Z2388,Z3578,(R u85 Z1170 85)⟩⟩,⟨⟨Z377,(R u32 Z1556 32),Z2686,(R (R Z3923 u12 12) u76 76)⟩,⟨Z719,(R u37 Z1873 37),Z2911,Z719⟩,⟨(R Z1011 u28 28),(R u44 Z2128 44),Z3304,(R Z1011 u28 28)⟩,⟨Z1221,Z2418,Z3665,Z1221⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1366 u28 28),(R Z2487 u108 108),Z3784⟩,⟨Z492,(R Z1600 u96 96),Z2793,Z3972⟩,⟨(R u32 Z793 32),(R u101 Z1938 101),(R u57 Z3000 57),(R u32 Z793 32)⟩,⟨Z1076,(R u101 Z2311 101),Z3424,Z1076⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1446 u76 76) u96 96),Z2630,Z3841⟩,⟨Z555,(R u100 Z1753 100),Z2826,Z4064⟩,⟨Z921,(R u101 Z1998 101),(R u57 Z3117 57),Z921⟩,⟨(R u21 Z1141 21),Z2359,Z3540,(R u21 Z1141 21)⟩⟩,⟨⟨(R Z188 u76 76),(R u32 Z1516 32),Z2662,Z3879⟩,⟨(R Z670 u69 69),(R Z1817 u97 97),(R Z2880 u64 64),Z4153⟩,⟨Z969,(R u100 Z2050 100),Z3247,Z969⟩,⟨(R u32 Z1190 32),Z2398,Z3613,(R u32 Z1190 32)⟩⟩,⟨⟨Z402,(R u32 Z1560 32),(R u100 Z2692 100),(R (R Z3931 u12 12) u76 76)⟩,⟨Z723,(R u101 Z1891 101),(R u57 Z2923 57),Z723⟩,⟨Z1018,(R (R Z2165 u105 105) u108 108),(R Z3316 u96 96),Z1018⟩,⟨(R u57 Z1239 57),Z2425,Z3690,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z1389 u89 89) u123 123),Z2557,Z3792⟩,⟨Z504,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2801 u117 117),Z3979⟩,⟨Z812,Z1958,(R u57 Z3010 57),Z812⟩,⟨(R u21 Z1081 21),Z2332,Z3488,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1481 85),(R (R Z2644 u113 113) u123 123),Z3860⟩,⟨(R Z559 u76 76),Z1765,Z2840,Z4123⟩,⟨Z926,Z2025,(R (R Z3180 u58 58) u64 64),Z926⟩,⟨(R u21 Z1145 21),Z2368,Z3566,(R u21 Z1145 21)⟩⟩,⟨⟨Z287,Z1532,Z2677,Z3883⟩,⟨Z687,(R u100 Z1851 100),(R Z2885 u64 64),Z4165⟩,⟨Z979,(R u100 Z2055 100),(R Z3262 u123 123),Z979⟩,⟨(R u32 Z1199 32),Z2409,Z3617,(R u32 Z1199 32)⟩⟩,⟨⟨(R u1 Z408 1),Z1569,Z2764,(R (R Z3937 u12 12) u76 76)⟩,⟨Z751,(R u37 Z1906 37),(R u57 Z2928 57),Z751⟩,⟨Z1029,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3321,Z1029⟩,⟨(R u57 Z1251 57),Z2434,Z3742,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1393 u89 89) u123 123),(R Z2565 u58 58),Z3823⟩,⟨Z528,Z1712,Z2806,Z4054⟩,⟨Z894,(R u37 Z1970 37),(R u57 Z3014 57),Z894⟩,⟨(R u85 Z1107 85),Z2343,Z3505,(R u85 Z1107 85)⟩⟩,⟨⟨Z141,(R u32 Z1501 32),Z2648,Z3866⟩,⟨Z621,(R u100 Z1796 100),Z2852,Z4141⟩,⟨Z943,(R u100 Z2042 100),Z3211,Z943⟩,⟨(R u85 Z1166 85),Z2373,Z3572,(R u85 Z1166 85)⟩⟩,⟨⟨Z331,Z1546,(R u100 Z2681 100),(R (R Z3895 u12 12) u76 76)⟩,⟨Z697,(R (R u100 Z1866 100) u108 108),Z2906,Z697⟩,⟨(R Z985 u81 81),(R u57 Z2080 57),Z3295,(R Z985 u81 81)⟩,⟨Z1214,Z2414,Z3639,Z1214⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z1579,Z2768,Z3944⟩,⟨Z770,(R u37 Z1911 37),(R u122 (R u121 Z2975 121) 122),Z770⟩,⟨Z1039,(R (R Z2222 u105 105) u123 123),Z3327,Z1039⟩,⟨(R (R Z1312 u28 28) u58 58),(R u44 Z2442 44),Z3759,(R (R Z1312 u28 28) u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
