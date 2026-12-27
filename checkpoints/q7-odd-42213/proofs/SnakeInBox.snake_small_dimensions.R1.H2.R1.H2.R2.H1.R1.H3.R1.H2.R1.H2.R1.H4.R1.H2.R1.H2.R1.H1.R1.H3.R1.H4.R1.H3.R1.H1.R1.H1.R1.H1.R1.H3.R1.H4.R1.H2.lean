import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2739457 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3195245) (lf 286725) (lf 286725)) (lf 125905424130181) (lf 12101532530700077023300) (lf 136904835915977)) (node (node (lf 92918464454789) (lf 136349643374616) (lf 92918464454789) (lf 92918464454789)) (lf 11879686285) (lf 62127843418185) (lf 13577312605488510992432)) (node (node (lf 99516071190661) (lf 17046683683) (lf 99516071190661) (lf 99516071190661)) (lf 103915996881045) (lf 16711753881) (lf 2089087)) (node (node (lf 103914386186389) (lf 136352864600136) (lf 103914386186389) (lf 103914386186389)) (lf 1564735) (lf 15101321437) (lf 3227943))) (node (node (node (lf 2483101701) (lf 3506553) (lf 2483101701) (lf 2483101701)) (lf 100617059377319) (lf 1695949) (lf 909419)) (node (node (lf 112711552868493) (lf 15771861020) (lf 112711552868493) (lf 112711552868493)) (lf 16040468655) (lf 132506252353737) (lf 9445818464107210014928)) (node (node (lf 47832446984199) (lf 12080144436) (lf 47832446984199) (lf 47832446984199)) (lf 101717107859607) (lf 68725987057693) (lf 1153061708313116862)) (node (node (lf 122606218076303) (lf 136354475212896) (lf 122606218076303) (lf 122606218076303)) (lf 140200551768223) (lf 1062977070778040516) (lf 3359031))) (node (node (node (lf 7231862348606289805445) (lf 9663963152) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940892388331929636) (lf 14027432133) (lf 139104127590605)) (node (node (lf 792713258540826760) (lf 126454441230366) (lf 792713258540826760) (lf 792713258540826760)) (lf 7583703081) (lf 14161584277) (lf 1024101)) (node (node (lf 118209782210711) (lf 123157516910646) (lf 118209782210711) (lf 118209782210711)) (lf 136901614182553) (lf 16980353229) (lf 1157563659344281824)) (node (node (lf 6509813777) (lf 16644923512) (lf 6509813777) (lf 6509813777)) (lf 55530505183301) (lf 1071984270166999206) (lf 3375433))) (node (node (node (lf 22541666164743) (lf 86871619387416) (lf 22541666164743) (lf 22541666164743)) (lf 483373) (lf 5302181903) (lf 132507192058063)) (node (node (lf 7748434236364146507923) (lf 14362001443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 999917328870719638) (lf 68726792364093)) (node (node (lf 87421711769747) (lf 15436636262) (lf 87421711769747) (lf 87421711769747)) (lf 4094124085) (lf 140202833862871) (lf 3178761)) (node (lf 1351843) (lf 56630687948871) (lf 62129454227529) (lf 3490135)))) (node (node (node (node (lf 9518817198302440767492) (lf 3285391) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6641602578041397330052) (lf 12101532530700077006856) (lf 132506789388489)) (node (node (lf 110511187435657) (lf 10469269532) (lf 110511187435657) (lf 110511187435657)) (lf 15906218149) (lf 101553310987325458780586000) (lf 141303419363565)) (node (node (lf 10537312389) (lf 11274838056) (lf 10537312389) (lf 10537312389)) (lf 846776247694688404) (lf 14967087323) (lf 210015244501054)) (node (node (lf 121508719730829) (lf 125358687682646) (lf 121508719730829) (lf 121508719730829)) (lf 4228309023) (lf 17248821469) (lf 3408169))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (lf 127005875314855) (lf 1794255) (lf 2056427)) (node (node (lf 918828891648401540) (lf 139648446742556) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226767) (lf 8855446076609906966728) (lf 9445818464106941382832)) (node (node (lf 118207768879251) (lf 123157382692916) (lf 118207768879251) (lf 118207768879251)) (lf 828762948696850582) (lf 12839492374438441746460) (lf 141304359002337)) (node (node (lf 855771350710796430) (lf 15772450916) (lf 855771350710796430) (lf 855771350710796430)) (lf 516157) (lf 1062977070777794724) (lf 3522871))) (node (node (node (lf 4764917767) (lf 100065222246416) (lf 4764917767) (lf 4764917767)) (lf 97318121824421) (lf 14832738501) (lf 8855504637150434525356)) (node (node (lf 936845489248256136) (lf 139648580960286) (lf 936845489248256136) (lf 936845489248256136)) (lf 132503030849705) (lf 14832672917) (lf 25233924200)) (node (node (lf 1253401) (lf 136351656640566) (lf 1253401) (lf 1253401)) (lf 1116994424628641944) (lf 9298167940976811278492) (lf 3219847)) (node (node (lf 6509797401) (lf 136355548954736) (lf 6509797401) (lf 6509797401)) (lf 125907840344261) (lf 1908841) (lf 3162443))) (node (node (node (lf 40134925950981) (lf 98966247473176) (lf 40134925950981) (lf 40134925950981)) (lf 1532077) (lf 16040730831) (lf 132507191861423)) (node (node (lf 29138736029701) (lf 15301640227) (lf 29138736029701) (lf 29138736029701)) (lf 6863008549520194945170) (lf 1761433) (lf 141304224768189)) (node (node (lf 120409073885339) (lf 16643981379) (lf 120409073885339) (lf 120409073885339)) (lf 4094009373) (lf 140202699612375) (lf 3326229)) (node (lf 1351717) (lf 113812943986823) (lf 66528037642313) (lf 3277149)))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (lf 30239724216359) (lf 14027399365) (lf 136905372803273)) (node (node (lf 7379454317793297612932) (lf 100066027552796) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8707709976289488437388) (lf 132506252353743) (lf 141303419363537)) (node (node (lf 1237015) (lf 123156577386536) (lf 1237015) (lf 1237015)) (lf 170428463505446) (lf 16846151899) (lf 141304358887615)) (node (node (lf 990895282651873420) (lf 136353804124246) (lf 990895282651873420) (lf 990895282651873420)) (lf 69823216672799) (lf 15504023779) (lf 3522857))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (lf 127005338427527) (lf 5436448837) (lf 62129722662957)) (node (node (lf 113810124972175) (lf 98966650126366) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 1761491) (lf 2056371)) (node (node (lf 100615582834823) (lf 131953475846196) (lf 100615582834823) (lf 100615582834823)) (lf 101717107974297) (lf 14832853149) (lf 141304224751857)) (node (node (lf 999903581552427150) (lf 139653278580836) (lf 999903581552427150) (lf 999903581552427150)) (lf 1597507) (lf 1612349146718330918) (lf 3440961))) (node (node (node (lf 10134610055) (lf 117657408552976) (lf 10134610055) (lf 10134610055)) (lf 128105521160357) (lf 14832738445) (lf 69826572574823)) (node (node (lf 1812127763) (lf 12080930868) (lf 1812127763) (lf 1812127763)) (lf 132503030833297) (lf 188022797295686) (lf 17114833147)) (node (node (lf 1677893641) (lf 13423370312) (lf 1677893641) (lf 1677893641)) (lf 12685107355) (lf 69825498701911) (lf 3326211)) (node (node (lf 204817) (lf 139654620758136) (lf 204817) (lf 204817)) (lf 13758931077) (lf 57731273498665) (lf 3293515))) (node (node (node (lf 40134926082057) (lf 109961363914776) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 13893165199) (lf 140203773255855)) (node (node (lf 99516071190675) (lf 1925155) (lf 99516071190675) (lf 99516071190675)) (lf 103916265447603) (lf 1843401) (lf 141304224653501)) (node (node (lf 981886983952629915) (lf 17046683715) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100906021021) (lf 122609976598687) (lf 3408153)) (node (lf 29139809902597) (lf 118211393151111) (lf 108807751488355205487820840) (lf 3440993)))) (node (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (lf 56627600613383) (lf 647245) (lf 9150634525732254580904)) (node (node (lf 95117487743109) (lf 117658213859356) (lf 95117487743109) (lf 95117487743109)) (lf 7449600047) (lf 114912724066449) (lf 132507057660081)) (node (node (lf 47830433718279) (lf 136350717116456) (lf 47830433718279) (lf 47830433718279)) (lf 101717107957927) (lf 9224371956933029675162) (lf 140203773386943)) (node (node (lf 87421577519247) (lf 126458870415456) (lf 87421577519247) (lf 87421577519247)) (lf 140200551866527) (lf 130307766132933) (lf 3440941))) (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (lf 8486285992611741450374) (lf 7315497029) (lf 132507057823949)) (node (node (lf 113811198828687) (lf 109961766567966) (lf 113811198828687) (lf 113811198828687)) (lf 3288703017) (lf 14430134419) (lf 137454121795762)) (node (node (lf 118208171532435) (lf 12214362166) (lf 118208171532435) (lf 118208171532435)) (lf 136901614297241) (lf 15101304989) (lf 1157564759124410608)) (node (node (lf 6509813789) (lf 138553901154406) (lf 6509813789) (lf 6509813789)) (lf 1630403) (lf 128108608413863) (lf 3178821))) (node (node (node (lf 13355901063) (lf 136349106503696) (lf 13355901063) (lf 13355901063)) (lf 8560118005452542083208) (lf 5436465223) (lf 110620845065368920025317422)) (node (node (lf 10403111059) (lf 1335363) (lf 10403111059) (lf 10403111059)) (lf 1080961229026295952) (lf 1540282755446259734) (lf 17114816699)) (node (node (lf 12416393353) (lf 15033983072) (lf 12416393353) (lf 12416393353)) (lf 12550824091) (lf 69825364418639) (lf 3514795)) (node (lf 10625756948515482959888) (lf 1630279) (lf 66527500755017) (lf 3211601))) (node (node (node (lf 92918464454791) (lf 126454038577176) (lf 92918464454791) (lf 92918464454791)) (lf 7315234829) (lf 1712209) (lf 1974385)) (node (node (lf 12147925139) (lf 16643981347) (lf 12147925139) (lf 12147925139)) (lf 99517816152213) (lf 1646745) (lf 1153060609606910140)) (node (node (lf 4093878299) (lf 125357748158536) (lf 4093878299) (lf 4093878299)) (lf 139100905906333) (lf 8265145767599913156766) (lf 3522845)) (node (lf 95119098552453) (lf 7896134315035445444742) (lf 128108608659625) (lf 3457383))))) (node (node (node (node (node (lf 155655) (lf 3309933) (lf 155655) (lf 155655)) (lf 99517413499013) (lf 12101424440460528091144) (lf 136904835915945)) (node (node (lf 110510650499205) (lf 138548666662936) (lf 110510650499205) (lf 110510650499205)) (lf 15906250925) (lf 62128917192777) (lf 13577312605488242360368)) (node (node (lf 10268876933) (lf 17046986878) (lf 10268876933) (lf 10268876933)) (lf 846777897163571364) (lf 1117015867253129368) (lf 69826438225983)) (node (node (lf 103914386186381) (lf 138551887888456) (lf 103914386186381) (lf 103914386186381)) (lf 4228341815) (lf 17248821471) (lf 3309863))) (node (node (node (lf 4630585349) (lf 3539321) (lf 4630585349) (lf 4630585349)) (lf 96218610196615) (lf 1679555) (lf 1941739)) (node (node (lf 95118293049477) (lf 131951865233436) (lf 95118293049477) (lf 95118293049477)) (lf 12819226791) (lf 123709085524113) (lf 9445818464107210014896)) (node (node (lf 84022336846697872777953286) (lf 13087703092) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015642742935) (lf 12839492374438441861196) (lf 1148555359906676926)) (node (node (lf 122608365592731) (lf 138553498501216) (lf 122608365592731) (lf 122608365592731)) (lf 860289795624386718) (lf 1062977070778040484) (lf 3424567))) (node (node (node (lf 1105927) (lf 10939924496) (lf 1105927) (lf 1105927)) (lf 10920940888539839889416) (lf 14832771277) (lf 139104127590573)) (node (node (lf 936828446616682632) (lf 131951999451166) (lf 936828446616682632) (lf 936828446616682632)) (lf 62125695639569) (lf 1810629) (lf 1024053)) (node (node (lf 118209782145159) (lf 125356540198966) (lf 118209782145159) (lf 118209782145159)) (lf 833265998702641304) (lf 14832738461) (lf 3162371)) (node (node (lf 794655) (lf 16913358972) (lf 794655) (lf 794655)) (lf 55530236715013) (lf 1044962122311188646) (lf 3424585))) (node (node (node (lf 40134925950983) (lf 10200834072) (lf 40134925950983) (lf 40134925950983)) (lf 385059) (lf 100949364644900102929432590) (lf 132507192058031)) (node (node (lf 1220629) (lf 14362632278) (lf 1220629) (lf 1220629)) (lf 12550856883) (lf 1843415) (lf 1711436585126035516)) (node (node (lf 102815008792731) (lf 1925187) (lf 102815008792731) (lf 102815008792731)) (lf 4094124061) (lf 140202833862863) (lf 3211529)) (node (lf 1368227) (lf 56630687883271) (lf 66527500738633) (lf 3539287)))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (lf 8412490009117514285188) (lf 13490512069) (lf 132506789388457)) (node (node (lf 110512261177481) (lf 10940022812) (lf 110512261177481) (lf 110512261177481)) (lf 12684992653) (lf 101553901350691461298487312) (lf 132507192107217)) (node (node (lf 12147990677) (lf 13087604776) (lf 12147990677) (lf 12147990677)) (lf 846777897163456660) (lf 14832853203) (lf 1720444884026638398)) (node (node (lf 846763051944411276) (lf 126458199326806) (lf 846763051944411276) (lf 846763051944411276)) (lf 8523341879) (lf 141302345474257) (lf 3424553))) (node (node (node (lf 78582687194285503361908741) (lf 3416479) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127004935774343) (lf 1794243) (lf 1941613)) (node (node (lf 918828892453707908) (lf 10603487262) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040583343) (lf 8855378520966094717072) (lf 9445818463007429755056)) (node (node (lf 87421443301511) (lf 125356405981236) (lf 87421443301511) (lf 87421443301511)) (lf 855785096552431766) (lf 139103322218715) (lf 141304358969585)) (node (node (lf 999886538786652302) (lf 131956697071716) (lf 999886538786652302) (lf 999886538786652302)) (lf 516145) (lf 1892455) (lf 3326271))) (node (node (node (lf 10134560903) (lf 9664225296) (lf 10134560903) (lf 10134560903)) (lf 101716168335525) (lf 15906480325) (lf 9298240007368015970476)) (node (node (lf 936845489248239752) (lf 11274616867) (lf 936845489248239752) (lf 936845489248239752)) (lf 132503030849681) (lf 120960373522580) (lf 17249018041)) (node (node (lf 1677910037) (lf 138550679928886) (lf 1677910037) (lf 1677910037)) (lf 1116994424494424216) (lf 1826911) (lf 3227907)) (node (node (lf 237585) (lf 138554572243056) (lf 237585) (lf 237585)) (lf 15369576645) (lf 62129454243941) (lf 3195211))) (node (node (node (lf 22541666230281) (lf 100065759117336) (lf 22541666230281) (lf 22541666230281)) (lf 1532079) (lf 14027448463) (lf 140203773452495)) (node (node (lf 10182728842672787832836) (lf 15302156388) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1482805) (lf 15101255881) (lf 139105067180253)) (node (node (lf 102815008776339) (lf 16644595832) (lf 102815008776339) (lf 102815008776339)) (lf 8389107741) (lf 122610245099679) (lf 3211543)) (node (lf 29140078370853) (lf 127008023060679) (lf 66528037642281) (lf 3293533)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (lf 56628003282983) (lf 15638012101) (lf 136905372803241)) (node (node (lf 7379454317793767399558) (lf 10469531676) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1433647) (lf 123709085573265) (lf 141303419363505)) (node (node (lf 47830433718291) (lf 125355600674856) (lf 47830433718291) (lf 47830433718291)) (lf 170428463505430) (lf 14967070875) (lf 141304358756543)) (node (node (lf 990895282651824268) (lf 138552827412566) (lf 990895282651824268) (lf 990895282651824268)) (lf 96114251522628260181950494) (lf 8634112179769926238370) (lf 3244331))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (lf 127005875298439) (lf 6241787981) (lf 62129722466349)) (node (node (lf 113811198713999) (lf 100066161770526) (lf 113811198713999) (lf 113811198713999)) (lf 3288719401) (lf 1794259) (lf 1859795)) (node (node (lf 118207768879239) (lf 136351522422836) (lf 118207768879239) (lf 118207768879239)) (lf 136901614297269) (lf 139103053766813) (lf 141304224751841)) (node (node (lf 8191210140077751713934) (lf 15435915366) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 565315) (lf 1612345848116068390) (lf 3473729))) (node (node (node (lf 11208351879) (lf 123154966773776) (lf 11208351879) (lf 11208351879)) (lf 6789194545579406164104) (lf 15906480269) (lf 62129856897103)) (node (node (lf 10134659219) (lf 12214255651) (lf 10134659219) (lf 10134659219)) (lf 132503030800529) (lf 188022797295638) (lf 16980599003)) (node (node (lf 1261021641035644936) (lf 14362001475) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16845873339) (lf 53332690001951) (lf 3350935)) (node (node (lf 6509764625) (lf 139654889193596) (lf 6509764625) (lf 6509764625)) (lf 125907840311429) (lf 66528037642343) (lf 3342667))) (node (node (node (lf 79790579942186610048679940) (lf 117657945423896) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315267629) (lf 16040845519) (lf 8855513644349823500462)) (node (node (lf 10268876947) (lf 1925283) (lf 10268876947) (lf 10268876947)) (lf 101716973740197) (lf 2040033) (lf 141304224522429)) (node (node (lf 981886983818403986) (lf 17047249022) (lf 981886983818403986) (lf 981886983818403986)) (lf 103915996946589) (lf 140202699579551) (lf 3490073)) (node (lf 55528894308389) (lf 127007486173319) (lf 132506789404901) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (lf 88858040197222780681601030) (lf 647235) (lf 9150666052579047833768)) (node (node (lf 112709673787525) (lf 123155772080156) (lf 112709673787525) (lf 112709673787525)) (lf 11879702695) (lf 132506252353741) (lf 141303419314385)) (node (node (lf 47832447000599) (lf 138549740404776) (lf 47832447000599) (lf 47832447000599)) (lf 101717107957911) (lf 1810525) (lf 1153061709118554334)) (node (node (lf 105014032031895) (lf 15033262176) (lf 105014032031895) (lf 105014032031895)) (lf 105015642808479) (lf 130307766132901) (lf 3375413))) (node (node (node (lf 11074183301) (lf 83572547584016) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 7315628109) (lf 132507057823917)) (node (node (lf 927837191354310790) (lf 117658348077086) (lf 927837191354310790) (lf 927837191354310790)) (lf 62125695672361) (lf 14698569875) (lf 1024121)) (node (node (lf 118209782145171) (lf 13087719478) (lf 118209782145171) (lf 118209782145171)) (lf 101716973658265) (lf 139103322218701) (lf 1157564759124410592)) (node (node (lf 253977) (lf 139653412798566) (lf 253977) (lf 253977)) (lf 1728707) (lf 127008828350631) (lf 3227973))) (node (node (node (lf 13356032135) (lf 138548129792016) (lf 13356032135) (lf 13356032135)) (lf 8560118009301034123400) (lf 6376005711) (lf 110621361578709332567638062)) (node (node (lf 14161207443) (lf 1597603) (lf 14161207443) (lf 14161207443)) (lf 1080961228892078224) (lf 14967038151) (lf 16846119099)) (node (node (lf 828746454143238280) (lf 15301640259) (lf 828746454143238280) (lf 828746454143238280)) (lf 16845856923) (lf 69825364418591) (lf 3522821)) (node (lf 1335331) (lf 47834058006599) (lf 66527500754985) (lf 3359063))) (node (node (node (lf 110510650499207) (lf 10201423896) (lf 110510650499207) (lf 110510650499207)) (lf 90673421238059478307602444) (lf 53331750412361) (lf 62129856913457)) (node (node (lf 86321931657349) (lf 16644333688) (lf 86321931657349) (lf 86321931657349)) (lf 103916265447589) (lf 2039961) (lf 1153060609606779068)) (node (node (lf 4093878285) (lf 126457259802696) (lf 4093878285) (lf 4093878285)) (lf 851282596235411612) (lf 1843297) (lf 3326241)) (node (lf 125905692598437) (lf 8486466154191170060422) (lf 136905372803303) (lf 3506535))))) (node (node (node (node (node (lf 286727) (lf 3211631) (lf 286727) (lf 286727)) (lf 125906229502117) (lf 12101532526851584983048) (lf 128108608430249)) (node (node (lf 92919001325701) (lf 139648178307096) (lf 92919001325701) (lf 92919001325701)) (lf 12684992677) (lf 53331750363153) (lf 13577312604388730732592)) (node (node (lf 12147957909) (lf 98967321215016) (lf 12147957909) (lf 12147957909)) (lf 846777897163571348) (lf 1794139) (lf 210015244632158)) (node (node (lf 121508719730843) (lf 139651399532616) (lf 121508719730843) (lf 121508719730843)) (lf 8523341883) (lf 141302345490641) (lf 3326247))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (lf 127005338443943) (lf 1794253) (lf 1958123)) (node (node (lf 112710479093893) (lf 136349911810076) (lf 112710479093893) (lf 112710479093893)) (lf 11745419407) (lf 132505178546321) (lf 8892402629997261095088)) (node (node (lf 87421443301523) (lf 109963242962996) (lf 87421443301523) (lf 87421443301523)) (lf 855785096552530086) (lf 12839366271999406604316) (lf 141304359002361)) (node (node (lf 105014031999119) (lf 139653010145376) (lf 105014031999119) (lf 105014031999119)) (lf 1144019321196298414) (lf 1044961022799544484) (lf 3473719))) (node (node (node (lf 2617319431) (lf 92368640737296) (lf 2617319431) (lf 2617319431)) (lf 10920940892388331929608) (lf 15906513101) (lf 130307497500845)) (node (node (lf 7674638247921714299016) (lf 136350046027806) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7583703057) (lf 1810581) (lf 827445)) (node (node (lf 7895918115861830975622) (lf 126456051843126) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1116994424628740264) (lf 16980353181) (lf 3187075)) (node (node (lf 1946361873) (lf 17046683755) (lf 1946361873) (lf 1946361873)) (lf 11953940561512599404548) (lf 1071984270166769830) (lf 3457353))) (node (node (node (lf 22541666164741) (lf 10939990040) (lf 22541666164741) (lf 22541666164741)) (lf 10994736881380318609442) (lf 14027448519) (lf 140203907735759)) (node (node (lf 29138736029715) (lf 15033172003) (lf 29138736029715) (lf 29138736029715)) (lf 12282388627) (lf 1761481) (lf 141304224768237)) (node (node (lf 120407194837147) (lf 16107044931) (lf 120407194837147) (lf 120407194837147)) (lf 4094074925) (lf 123710025097375) (lf 3326217)) (node (lf 1466531) (lf 98531217785703672605851654) (lf 66527500738601) (lf 3440987)))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (lf 8412526040113556504708) (lf 15638012103) (lf 136904835899561)) (node (node (lf 110512261243017) (lf 92369446043676) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 132505178595529) (lf 132507192107185)) (node (node (lf 12147925125) (lf 109962437656616) (lf 12147925125) (lf 12147925125)) (lf 1499191) (lf 16846135515) (lf 141304358985967)) (node (node (lf 990878240020267148) (lf 15772336214) (lf 990878240020267148) (lf 990878240020267148)) (lf 8523341871) (lf 17248821457) (lf 3457321))) (node (node (node (lf 9463472261) (lf 3473789) (lf 9463472261) (lf 9463472261)) (lf 100617059360903) (lf 1053962173398220994) (lf 68727060930661)) (node (node (lf 87420906365063) (lf 10940039198) (lf 87420906365063) (lf 87420906365063)) (lf 16040452239) (lf 8855446076609906933904) (lf 2056419)) (node (node (lf 100615985504407) (lf 126455917625396) (lf 100615985504407) (lf 100615985504407)) (lf 855784546461073558) (lf 123709890977949) (lf 141304358969569)) (node (node (lf 999903581552459926) (lf 136354743648356) (lf 999903581552459926) (lf 999903581552459926)) (lf 499761) (lf 61029808136231) (lf 3350935))) (node (node (node (lf 11208302727) (lf 13087408144) (lf 11208302727) (lf 11208302727)) (lf 101716705222823) (lf 13758931085) (lf 9298226494919463764140)) (node (node (lf 1204243) (lf 11275624488) (lf 1204243) (lf 1204243)) (lf 97318390276241) (lf 1761367) (lf 16712016057)) (node (node (lf 13745439023113) (lf 139650191573046) (lf 13745439023113) (lf 13745439023113)) (lf 12819341499) (lf 53332690034775) (lf 3252619)) (node (node (lf 6509797393) (lf 139654083887216) (lf 6509797393) (lf 6509797393)) (lf 125907571875973) (lf 66527500755045) (lf 3244363))) (node (node (node (lf 40133852274697) (lf 10201096216) (lf 40133852274697) (lf 40133852274697)) (lf 1532067) (lf 14966972615) (lf 140203773452463)) (node (node (lf 10182836931262867980292) (lf 15435874339) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 33538661720085) (lf 14430052505) (lf 139105067180221)) (node (node (lf 837756402579759250) (lf 16912449603) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399665309) (lf 140202699612319) (lf 3326231)) (node (lf 24741763391493) (lf 127007083520135) (lf 62129453998121) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (lf 30239321546759) (lf 13490495625) (lf 132506789159081)) (node (node (lf 7379454317793767399556) (lf 13087506460) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 3288719399) (lf 132505178595473) (lf 141303419347177)) (node (node (lf 30238650343447) (lf 126455112319016) (lf 30238650343447) (lf 30238650343447)) (lf 170427993604118) (lf 14698569883) (lf 140204578824415)) (node (node (lf 1302559) (lf 139652339056726) (lf 1302559) (lf 1302559)) (lf 105015911309471) (lf 1876069) (lf 3309867))) (node (node (node (lf 10000375941) (lf 3473791) (lf 10000375941) (lf 10000375941)) (lf 6715398561535624495238) (lf 7315529805) (lf 110016824868412175078228012)) (node (node (lf 96217938911367) (lf 10603749406) (lf 96217938911367) (lf 96217938911367)) (lf 62125695688745) (lf 1728659) (lf 1859763)) (node (node (lf 118209782161559) (lf 138550545711156) (lf 118209782161559) (lf 118209782161559)) (lf 101717107875993) (lf 15101305037) (lf 141304224686305)) (node (node (lf 2080612377) (lf 131956831289446) (lf 2080612377) (lf 2080612377)) (lf 581699) (lf 13208364209916567142438) (lf 3522881))) (node (node (node (lf 13355835527) (lf 126453501706256) (lf 13355835527) (lf 13355835527)) (lf 8560118009301034123428) (lf 8707854109071898083468) (lf 69826572574799)) (node (node (lf 10403094675) (lf 12215148598) (lf 10403094675) (lf 10403094675)) (lf 1080961229026328744) (lf 188022327394326) (lf 16980598971)) (node (node (lf 10268893321) (lf 14362894422) (lf 10268893321) (lf 10268893321)) (lf 12819325083) (lf 69825498701855) (lf 3449251)) (node (lf 794649) (lf 15369543813) (lf 62129454243913) (lf 3490125))) (node (node (node (lf 79791760533807327459983364) (lf 123155503644696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315234853) (lf 16040714383) (lf 9372026984762365821102)) (node (node (lf 99516339626131) (lf 16107044899) (lf 99516339626131) (lf 99516339626131)) (lf 103915996995749) (lf 1843353) (lf 139104127525053)) (node (node (lf 981886983952621714) (lf 117661166649416) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100905971885) (lf 140202699514015) (lf 3522841)) (node (lf 55528088969221) (lf 127008023044231) (lf 136904835916005) (lf 3514795)))) (node (node (node (node (lf 873787397950718084) (lf 3449251) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811084653856798556166) (lf 745551) (lf 9150666052578913616040)) (node (node (lf 95118293082253) (lf 125354795368476) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 123709085556881) (lf 141303419314353)) (node (node (lf 47832446984211) (lf 139649252048936) (lf 47832446984211) (lf 47832446984211)) (lf 105015777091751) (lf 68725987057755) (lf 1153061709118554302)) (node (node (lf 122606218076311) (lf 15772418144) (lf 122606218076311) (lf 122606218076311)) (lf 140200551833775) (lf 128108474179749) (lf 3391797))) (node (node (node (lf 13221666949) (lf 85771570872336) (lf 13221666949) (lf 13221666949)) (lf 57727649128457) (lf 6241755149) (lf 139104396091597)) (node (node (lf 5435957257) (lf 123155906297886) (lf 5435957257) (lf 5435957257)) (lf 7583703085) (lf 1810643) (lf 991333)) (node (node (lf 100615985488007) (lf 109963377180726) (lf 100615985488007) (lf 100615985488007)) (lf 136901614280873) (lf 123709890863261) (lf 1157564759124345056)) (node (node (lf 6509813785) (lf 16107044971) (lf 6509813785) (lf 6509813785)) (lf 1859779) (lf 131407143297191) (lf 3342661))) (node (node (node (lf 7305658333200028598407) (lf 139647641436176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560118009301034107016) (lf 7449747535) (lf 110621361574202983892762670)) (node (node (lf 12013756563) (lf 13422362659) (lf 12013756563) (lf 12013756563)) (lf 12282405043) (lf 14430036119) (lf 9372081034554964132026)) (node (node (lf 1269787) (lf 15302418532) (lf 1269787) (lf 1269787)) (lf 9224227824150620029082) (lf 140202833862875) (lf 3547567)) (node (lf 303139) (lf 56630687899719) (lf 57731273269289) (lf 3424599))) (node (node (node (lf 92919001325703) (lf 15771828248) (lf 92919001325703) (lf 92919001325703)) (lf 11879686309) (lf 62127843434569) (lf 62129856716849)) (node (node (lf 99516339658901) (lf 16912449571) (lf 99516339658901) (lf 99516339658901)) (lf 103916265447573) (lf 16711950537) (lf 1139548160517701820)) (node (node (lf 6241624093) (lf 13422649416) (lf 6241624093) (lf 6241624093)) (lf 1135011022429913260) (lf 6510338129) (lf 3162407)) (node (lf 99517145063557) (lf 1646665) (lf 132506789404873) (lf 3539303))))) (node (node (node (node (node (lf 548871) (lf 3244399) (lf 548871) (lf 548871)) (lf 125906229436549) (lf 12101532530700077023240) (lf 136905372803301)) (node (node (lf 92919001391241) (lf 86871887822876) (lf 92919001391241) (lf 92919001391241)) (lf 11611185293) (lf 62127843385361) (lf 132507192107241)) (node (node (lf 99516339626117) (lf 100066832859176) (lf 99516339626117) (lf 99516339626117)) (lf 828761849185206420) (lf 1558297154291458074) (lf 210015244632126)) (node (node (lf 103914386137229) (lf 123159664394326) (lf 103914386137229) (lf 103914386137229)) (lf 4228309039) (lf 15101305041) (lf 3375401))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (lf 100616656707719) (lf 1695939) (lf 1925347)) (node (node (lf 112711552966797) (lf 138548935098396) (lf 112711552966797) (lf 112711552966797)) (lf 16040452263) (lf 132506252353681) (lf 9445818464107209818288)) (node (node (lf 100615582834835) (lf 117659824472116) (lf 100615582834835) (lf 100615582834835)) (lf 855785096552530070) (lf 12839492372788972978204) (lf 141304359002353)) (node (node (lf 122606218043535) (lf 126459138850916) (lf 122606218043535) (lf 122606218043535)) (lf 1144019321196232862) (lf 1062975421309026468) (lf 3506487))) (node (node (node (lf 2617434119) (lf 98965710602256) (lf 2617434119) (lf 2617434119)) (lf 10920940892388331913224) (lf 14027432077) (lf 9298240007368016167084)) (node (node (lf 936845489248256140) (lf 138549069316126) (lf 936845489248256140) (lf 936845489248256140)) (lf 97318524493969) (lf 1613973) (lf 2039929)) (node (node (lf 7896026202252887867526) (lf 131953610063926) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1116994424628740248) (lf 139103053652125) (lf 3195139)) (node (node (lf 237593) (lf 17047576702) (lf 237593) (lf 237593)) (lf 13758963909) (lf 1071983720075411622) (lf 3490121))) (node (node (node (lf 40133852209157) (lf 92369177608216) (lf 40133852209157) (lf 40133852209157)) (lf 1433773) (lf 14966989007) (lf 140203907735727)) (node (node (lf 29139004497941) (lf 15033720928) (lf 29139004497941) (lf 29139004497941)) (lf 12550824083) (lf 2040023) (lf 141304224768221)) (node (node (lf 102814874558611) (lf 16107724912) (lf 102814874558611) (lf 102814874558611)) (lf 4094074909) (lf 140202833862815) (lf 3178773)) (node (lf 1859747) (lf 127007486189767) (lf 57731139051561) (lf 3178845)))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 13490512009) (lf 128108474212521)) (node (node (lf 7379382255801213173892) (lf 98966515908636) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218125) (lf 114912858284177) (lf 132507192074417)) (node (node (lf 6641530511650192507012) (lf 117659019165736) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 34638307581975) (lf 14832853147) (lf 141304358985919)) (node (node (lf 990895282651873428) (lf 131955757547606) (lf 990895282651873428) (lf 990895282651873428)) (lf 8523341855) (lf 1153045214564942032) (lf 3506473))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (lf 127005875364007) (lf 1679437) (lf 62129722662989)) (node (node (lf 96217938927759) (lf 92369580261406) (lf 96217938927759) (lf 96217938927759)) (lf 8781505959783715618958) (lf 8855446076609772716176) (lf 2056403)) (node (node (lf 118208171548823) (lf 15772057652) (lf 118208171548823) (lf 118208171548823)) (lf 101717107974313) (lf 16980353243) (lf 141304358904033)) (node (node (lf 999903581552459918) (lf 138553766936676) (lf 999903581552459918) (lf 999903581552459918)) (lf 175926021685296) (lf 1612349146718330950) (lf 3375425))) (node (node (node (lf 13355786375) (lf 109960827043856) (lf 13355786375) (lf 13355786375)) (lf 101716705222821) (lf 15906611405) (lf 1957999)) (node (node (lf 1543675923) (lf 12080021539) (lf 1543675923) (lf 1543675923)) (lf 132503030833321) (lf 52232641372183) (lf 140754200363192)) (node (node (lf 1677910025) (lf 13422362691) (lf 1677910025) (lf 1677910025)) (lf 12685107379) (lf 53332690001999) (lf 3293443)) (node (node (lf 794653) (lf 138555109113976) (lf 794653) (lf 794653)) (lf 15369609413) (lf 57731273498697) (lf 3260747))) (node (node (node (lf 40134926016521) (lf 13087473688) (lf 40134926016521) (lf 40134926016521)) (lf 1053944579064430754) (lf 16040714439) (lf 131407143362735)) (node (node (lf 86321931657363) (lf 15436374118) (lf 86321931657363) (lf 86321931657363)) (lf 1387141674136010772) (lf 16711868569) (lf 141304224653533)) (node (node (lf 981871590655615122) (lf 16913031292) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021045) (lf 140202699579599) (lf 3375385)) (node (lf 55528357437477) (lf 127008023109831) (lf 66527500509225) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (lf 56628540153895) (lf 8560226109437932765320) (lf 136904835670185)) (node (node (lf 86321394720901) (lf 109961632350236) (lf 86321394720901) (lf 86321394720901)) (lf 7449468967) (lf 132505178579145) (lf 132507057856721)) (node (node (lf 47830836387863) (lf 131952670539816) (lf 47830836387863) (lf 47830836387863)) (lf 1396149973036613654) (lf 16846119067) (lf 140204578824383)) (node (node (lf 6375596055) (lf 125359358771296) (lf 6375596055) (lf 6375596055)) (lf 140200551866551) (lf 59930162274341) (lf 3326251))) (node (node (node (lf 11074117765) (lf 3506559) (lf 11074117765) (lf 11074117765)) (lf 8486322024707362447522) (lf 6241755205) (lf 139104396091621)) (node (node (lf 113810124955783) (lf 13087522846) (lf 113810124955783) (lf 113810124955783)) (lf 7583703087) (lf 14698602707) (lf 1728691)) (node (node (lf 100615985488019) (lf 139650057355316) (lf 100615985488019) (lf 100615985488019)) (lf 136901614297257) (lf 16980386013) (lf 141303956250849)) (node (node (lf 253981) (lf 136354877866086) (lf 253981) (lf 253981)) (lf 1614019) (lf 131407277777063) (lf 3547567))) (node (node (node (lf 11208417415) (lf 131951059927056) (lf 11208417415) (lf 11208417415)) (lf 8560081976655523119240) (lf 1695823) (lf 69826572574767)) (node (node (lf 14161191059) (lf 1597475) (lf 14161191059) (lf 14161191059)) (lf 1080961229026328720) (lf 1540282755446259734) (lf 17114816731)) (node (node (lf 12416393367) (lf 15033172035) (lf 12416393367) (lf 12416393367)) (lf 16845889723) (lf 69825364451415) (lf 3482023)) (node (lf 794641) (lf 8412634141899923931268) (lf 62129454243881) (lf 3359055))) (node (node (node (lf 84122371432583) (lf 125354526933016) (lf 84122371432583) (lf 84122371432583)) (lf 7315365933) (lf 8781650092566125265038) (lf 9372022478413690945710)) (node (node (lf 10537312403) (lf 16107462768) (lf 10537312403) (lf 10537312403)) (lf 103915996995733) (lf 2040009) (lf 1153060609606910172)) (node (node (lf 1286173) (lf 123158724870216) (lf 1286173) (lf 1286173)) (lf 139100905971869) (lf 9371954918371161194702) (lf 3293467)) (node (lf 99517413531813) (lf 8486466157489772093634) (lf 128108608659657) (lf 3359079)))) (node (node (node (node (lf 1409359877) (lf 3473785) (lf 1409359877) (lf 1409359877)) (lf 88859811120685952352403462) (lf 12175328519692063703106) (lf 893035)) (node (node (lf 112710479126669) (lf 126454307012636) (lf 112710479126669) (lf 112710479126669)) (lf 11879702671) (lf 132505178579089) (lf 141303419117745)) (node (node (lf 47832447049751) (lf 100067638165556) (lf 47832447049751) (lf 47832447049751)) (lf 105015777091735) (lf 68725987057741) (lf 1153061709118423230)) (node (node (lf 105014032031887) (lf 131956428636256) (lf 105014032031887) (lf 105014032031887)) (lf 140200551833759) (lf 130307497435301) (lf 3522869))) (node (node (node (lf 13221798021) (lf 86871082516496) (lf 13221798021) (lf 13221798021)) (lf 10920688686960707141640) (lf 100344827939109294114897932) (lf 139104396091565)) (node (node (lf 114910844559501) (lf 125354929586206) (lf 114910844559501) (lf 114910844559501)) (lf 3288670225) (lf 1728709) (lf 991285)) (node (node (lf 118208171532423) (lf 117659958689846) (lf 118208171532423) (lf 118208171532423)) (lf 136901614280857) (lf 139103322218653) (lf 1157564758855909600)) (node (node (lf 253969) (lf 16643981419) (lf 253969) (lf 253969)) (lf 1613893) (lf 1071984270166999238) (lf 3227975))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (lf 385069) (lf 7449731143) (lf 140203907735783)) (node (node (lf 14161240211) (lf 13423108168) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 122609976533143) (lf 2072701)) (node (node (lf 10404224882845128286226) (lf 15435874371) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1548349) (lf 123710025195679) (lf 3383707)) (node (lf 319523) (lf 47833655336967) (lf 66528037642341) (lf 3473751))) (node (node (node (lf 84122371432581) (lf 131951596797976) (lf 84122371432581) (lf 84122371432581)) (lf 12685025453) (lf 53331750395977) (lf 13577312605488510992464)) (node (node (lf 10537345173) (lf 16912769148) (lf 10537345173) (lf 10537345173)) (lf 101716973625493) (lf 16711950489) (lf 1153060608667254972)) (node (node (lf 85837127663780156267462668) (lf 131954818023496) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1135011022429847708) (lf 1585320401457348688) (lf 3211559)) (node (lf 125906229469349) (lf 44535120453641) (lf 132506789404841) (lf 3342697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc2a4eac3dd09a1 0x275e083820306e6 0xc2a4ecc2dd064d 0x62a4edc10703fa) (w 0x11da4eec285050e 0x5d42b281b100b2 0x277e135829d0542 0x1f044f0c8310fb5)) (q (w 0x16ca4f2c4d713c7 0x1d5e3ef87570ff2 0x17024f3c8310f41 0x194438349e98d6a) (w 0x7fc0fb864893d7 0x1adc260844b0612 0x64c1a8817493db 0x20cc38449ef831a))) (q (q (w 0x10b24f8c7dd0eaa 0xc4a4f9c5650abe 0x1b4437b49f5823e 0x27e6418882e93ef) (w 0x27ee0b080f50315 0x27f6092812b0039 0x47c2ad89f109a5 0xb94171817293ff)) (q (w 0x280e39289f69403 0x24c449a86371255 0x281e27c8980940b 0x13dc4384a0989f6) (w 0x16a2505ca091102 0x2492506c3cb03fe 0x20c440c4a0f89f2 0x1b4437d4a11905e)))) (q (q (q (w 0x285641887ee9427 0x1ca436883750df5 0x13d427c8976942f 0x1fe440a87de9433) (w 0x28761cf832a9437 0x168250fc39f064d 0x288e1e58a218c6e 0x170a50aca150fb5)) (q (w 0x1fd43f94a258452 0x289e36886f88fe7 0x1c22514c4f91279 0x1ca45094a2b8716) (w 0x28be2e68996945b 0x223a3b5c76b0245 0x114c37e4a31820a 0x28d6418880e9467))) (q (q (w 0x18dc37f4a378fee 0x28ee08289369473 0x107c3ca87ed0fa1 0x199c1374a3d84ca) (w 0x29061138328947f 0x3e4521c2e10609 0x291e07c801c948b 0xc2a230c46109a1)) (q (w 0x1d4c3cb4a4983ee 0x89c195479784ca 0x29361bb86fa9497 0x247a518c0ff1461) (w 0x241a527c905066a 0x293e527833b0662 0x294644683351121 0x9ba3b6c7530ed9))))) (q (q (q (q (w 0x20ac3ce4a5384fa 0x23ec4b5801c8f3b 0x21fc2ef88769057 0x29560b0801c92d7) (w 0x293252bc6d11109 0x7252cc5450da2 0x8a42e24a5b85ca 0x297e1bb830494bb)) (q (w 0x8841954a618216 0x29961cb826e94c7 0xc24533c6b70995 0x1b3a534c1ff0796) (w 0xcf43674a6b8e4a 0x7840f1825894db 0x206e40e881a94df 0x20c43fb4a718f62))) (q (q (w 0x29d631b86a094e7 0x99253bc6d30a31 0x28d441747958f2a 0x28d629f8a4c905f) (w 0xca253cc1650355 0x296e11483ed14b6 0x22de45688b70039 0x4a609781330252)) (q (w 0x238c4aa89fd1175 0xb7452f41298252 0x27f636089788267 0x21da523c10d148d) (w 0xccc4354a5f8d82 0xcfc48f4a7b90d2 0x220a53dca7b0672 0xe2c1884a7d8d86)))) (q (q (q (w 0x2a06289857694ff 0x2a0e0d881a908da 0x1ea426c875d0fc5 0x2a161e585a489b3) (w 0x2212543c6c310d1 0x21da544c5510e46 0xe045444a8b8d8a 0x1e843ed831109a2)) (q (w 0x2a360e188609513 0x1e9c3ac87e109a1 0x2a3e1c585510622 0x20cc548c81d0fb9) (w 0x2a3254ac4d11527 0x1f6c2684a978362 0x20743e147db8ebe 0xc8418e8a969533))) (q (q (w 0x2a5e1078a8f10d6 0x220c11a833d150d 0x1c84368831d0546 0x78c54b88850e36) (w 0x2a6e368871a952f 0x1e8e419881d0f45 0x2a5a54ec7090622 0x1bc41d4a978d96)) (q (w 0x1e4c40b874a953f 0xa243254aa18012 0x972551c5a10b4a 0x2a9632582830512) (w 0x132a553c37504dd 0xc1c18586b70de6 0x8a4547886a9553 0x822555c20f07b2)))))) (q (q (q (q (q (w 0x16842d286430076 0x291c43486c510ee 0x20743c54a478772 0x1a1412088110f17) (w 0x16842d2862b03d2 0x15443ed8786955b 0x7cc5548868955f 0x2ab4120887703d2)) (q (w 0x2a9e1b78aa69553 0xf645238aaf1551 0x16e402d820f03c6 0x19e4380873d0b76) (w 0x291e43382c10af6 0x2aa620087db0f81 0x219c2f68a47077e 0x2a5c36784831556))) (q (q (w 0xee41fc847108da 0x16c2de84f710e2 0x21cc2a885b907b2 0x5740d74a4789ce) (w 0x1f2c20f851d0a0e 0x196443088050e92 0x1c141c0838f071a 0x21ec3f288330e12)) (q (w 0x13420aec55110da 0x5743a4c7550fba 0x147c2bf4aab88fe 0x1d242a887f102ba) (w 0x2aac441855107b2 0x11c422b887107b2 0x16c1dc83f908da 0x1cc444188730aa2)))) (q (q (q (w 0x1b3c2d58a4710fe 0xfe4238846d152e 0x13dc27388730772 0x16e41ec805b0b7a) (w 0x1ae4387832682bb 0x1e8418a470f85ca 0xf5455147498ebe 0x154c4f284008fe3)) (q (w 0x219c08888610bda 0x120c114870f026e 0x168c0ff8a868e1f 0x17b402f8867154a) (w 0x220c3e084010806 0x21f455183bf10fe 0x9bc36c8a8893cb 0x2a1a523c87d03f6))) (q (q (w 0x168c325828d0616 0x83c0f18225148e 0x27943af887d1106 0x9023afc87f0906) (w 0x168c3ac81e90f1e 0x99c200864b0f8e 0x219c11a85ed0582 0x74387886b0ebe)) (q (w 0x1fc41df84c7097e 0x78c1ec83b91546 0x16f42dc805b041e 0x21fc241887d0b76) (w 0x1c3e16e83068b77 0x1cac44185bb14bd 0x1b3c0ae88850e4a 0x1084238846d152e))))) (q (q (q (q (w 0x21c4273887307f2 0x16c1ec83b909ee 0x13420aec5bd0b72 0x14cc28c45bb8aa2) (w 0x19042d0475f82ca 0x279632085a28fe3 0x9ba523c09f0185 0xe92543c37106f2)) (q (w 0x2a260d881ab06aa 0x3823a8c7530ea1 0xa14137475385c2 0x27641838305072a) (w 0x3d400e4a9785ba 0x2a9617186b89547 0x1fd43f04aab8db6 0x290a557c7a7155b))) (q (q (w 0xe043844a4381ea 0x9ba559c3271563 0x41c0994ab585c6 0x21a453d89d8956f) (w 0xe2c54e4ab990d6 0x2af636986b89577 0x2afe35482830d41 0xc5226dc4db0e41)) (q (w 0x1f863f087590f4e 0x93411a4ac189ae 0x7540ae424d8536 0x2b0e36c826e82bb) (w 0x1e3c562c2c10489 0x120c20387c70eb2 0x46c56047598bda 0x1f1e3fa87c69583)))) (q (q (q (w 0x9142038ac78f1e 0x1dd63ae87749593 0x1d2e3a6874b0011 0x1a8c35484450c99) (w 0x2b2e0b181ac8e9b 0xc9a566c7971019 0x2b3e0f1822f156a 0x1ae2568c2dd0605)) (q (w 0x9bc56782e306ae 0x1e42569c22f03c6 0x1d743d447918eba 0x2b56112826e8f53) (w 0x2b5e24185ed080d 0x9923aec75d0f3d 0x814568479f9542 0x2b66199870e9543))) (q (q (w 0x99256dc4830801 0xe0439142658f26 0x2b7603884048f27 0x9ba3e6c7cd083d) (w 0x204a56fc37306da 0x1ac41844813902a 0x2b8e0b2851895c3 0xc12572c6d70ada)) (q (w 0xc40484ae78076 0x2bae142830495d3 0xba23e2c8150f89 0x25c0c94aed81ba) (w 0x2bc61998ad095df 0x168a579c33313b1 0x1d0c0044af58c86 0x1f8426a47438e8a))))))) (q (q (q (q (q (q (w 0x2a8a57bc11b0e8b 0x2b7c57883050076 0x1e32551c2dd0666 0x44426b478d902a) (w 0x2b0e3148ac295f3 0x2bee36b856d0e45 0x2a8e0f1822f1545 0x1c7257ec1650859)) (q (w 0x78c1264aff8da2 0x2c061c08316849b 0x2b32581c4f707f1 0x1c2414c8659070a) (w 0x1b1445f4acd8e0a 0x2c1e1ec85ba960b 0x1f743aa88331455 0x2c262a884d70eab))) (q (q (w 0x1352585c3d50b49 0xd4c1bf4b0d8222 0xe7c3914b0f851a 0x7cc2f382429623) (w 0x2c560b0818e9627 0x264a58bc09d018d 0x25c52a4b1995ee 0x131c2618193031e)) (q (w 0x2c6e16880c694ab 0x2c7648785511239 0x2c7e25a82e50d71 0x3dc590c16101c1) (w 0x2c9625a82e51647 0x2c0a593c3990e45 0x228a581c3b909ce 0x13ec0ae4b298582)))) (q (q (q (w 0x32404f84a882bb 0x73c4534b2b8182 0x2cbe03f80c2965b 0x32406084470951) (w 0x2cce41887869663 0x1cc435447a18f42 0x27fe1c889fe966b 0x6a259bc165031d)) (q (w 0xe3c3844b3982c2 0x140628083f89677 0x2cf61ad83590d71 0x20cc40e87dd0b75) (w 0x28542bf47dd8e12 0x2cfe15280c0942b 0xdf25a0c097165d 0x1b64593437d86a2))) (q (q (w 0x2d0e142837e964f 0x2d16382882f0d01 0x14025a3c5511455 0xee426d872108da) (w 0x13fe27f89a48a03 0x1b3c19c83410469 0x78c27f85010546 0x2bdc4c344ff80b6)) (q (w 0x13f443a89410a03 0x136c390846d07f2 0x78c10782350546 0x2bde02d83b907b2) (w 0x2d2627986c31251 0x2d244418b191295 0x2c661ec820f0da2 0x1c6c23684fd07f1))))) (q (q (q (q (w 0x57457b8a6d1632 0x16c1dc85bd0b72 0x250456089869693 0x1c6c2a58b4910ea) (w 0x29b41ec820f1632 0x16e42de815d15ee 0x1b0c4d14ac189ce 0xfe427e892915ef)) (q (w 0x2bfc26d872108da 0xee4560831d0666 0x1b3c0ae85bd00b6 0xccc367431d8b72) (w 0x2b0627989a489b7 0x16f42dc84ff063a 0x11c457e431d82ba 0xee44f981b1035a))) (q (q (w 0x27ce22585a289ff 0x2b0257ec1c71151 0x6ec45e4ac182ba 0x1cb43928af69633) (w 0x2bde0ae831d1582 0x2a8c5a4c1c71135 0x16c1dc8af71252 0x1cb427d8875133a)) (q (w 0x2a8e0ae831d1582 0x21d41ec84e70a01 0x83c551894109f6 0x57418e8ac10e5a) (w 0x14062ad8b3a863b 0x17b4551c0710489 0xf742ad84d69583 0x2cee243840695ef)))) (q (q (q (w 0x3225a5c0b9035d 0x19443824b4d815e 0x20be4178682969f 0x2d461338269074d) (w 0x2d4e2fa85910b85 0x2d56006800b0289 0x9ba5abc09d0325 0xd341bf4b598cda)) (q (w 0xb745738af096b7 0x1c4035884e95cf 0x2d7e2b3871e96bb 0x9a416f820b0605) (w 0x16402d832896c3 0x2d96237867496c7 0x2d9e3408a370b5d 0x17025b4c9e30809))) (q (q (w 0x20744084b6b8b22 0x2db64078682903b 0x1fda3fcc8150ff1 0x4c411c47f79666) (w 0xc9419381e30536 0x2cce1ec85c6902b 0xc1c182834d1685 0x2dbe07e830a9687)) (q (w 0xaba3e1c81d0f85 0x8bc192481d815e 0x2dce4f0881896e3 0x134a5bac16306b9) (w 0xc41854a939526 0x58c0c74b77805e 0x17bc2ed897a96f3 0x2df631b86f896f7)))))) (q (q (q (q (q (w 0x2dfe4c783dd12fd 0x170a529c29d14a5 0x1ab438e4b81809e 0x2e1635a83029707) (w 0x225c3c6b5060d 0x17cc2e147518ea2 0x1bc2044b898b22 0x17ac2f289aa9717)) (q (w 0x2e3e1198328971b 0xe9a5c8c0af0361 0xe7453243a7869a 0x2e4e103830694cb) (w 0x1c745cac2a70649 0xca25cbc6d1073a 0x2e6616e89d90546 0x194434187c3080d))) (q (q (w 0x2e641d34b9b890e 0x2bac18343a793b2 0x2e76328868095d7 0x2e7e16082bf10ad) (w 0x6c23dac7b70f69 0x2e861cd832b054a 0x27625d1c4870d09 0xdc0c94ba594ca)) (q (w 0x2ea61ee85b2974f 0x2eae2ad8a930a01 0xe9a5d6c27d05a9 0xb741828b99152e) (w 0x20ec161887e874f 0xb745cb8aa6975f 0x13402980c09763 0x2ed602b83249767)))) (q (q (q (w 0x16825dbc5f510ed 0x16fa5dcc6390792 0x199c5614bbb8b22 0x225a5dec7210e3e) (w 0x25fa5dfc98306d6 0x287a5e0c5ef0bd6 0x169a5e1c2dd025a 0x1c7a5e2c6f70d5a)) (q (w 0x2f1e561826f0732 0x82a5e4c55b0e11 0x2f2e0f08037050e 0xba211bc1e3046d) (w 0x18a436e42e983ca 0x19de31286768dbb 0xfda339c6250ce5 0xef42c943f78772))) (q (q (w 0xfe61dc83f88b27 0x8d21ebc3b707ad 0x78c11c423583c6 0xfee1dc83fa8473) (w 0x192233ac6250ce9 0x188c32546498c46 0x191e31186468c97 0x82a326c6230c99)) (q (w 0x784104420b83c2 0x8360f0820c8413 0x2c3a1acc35915d9 0xcc45e14aed8dda) (w 0x294e0f08a52961f 0x18d25b2c62516c9 0x77c10d46358c3e 0x87e0ef821e8437))))) (q (q (q (q (w 0xf1210ec1df0439 0xed41f243c58766 0x196e310865a87cb 0x196232ec6210cb9) (w 0xccc57346598c42 0x2f0e2e78ba895cf 0x2d8257bc11715ed 0x188c4f64b6184da)) (q (w 0x296e1dc8a5a93db 0x277a230c55908c1 0x2e6454b49df853e 0x29561db8a54952f) (w 0x225cdc5d51735 0x1d1c004474f8e9e 0xae3ad802a8013 0x107a13dc79904f5))) (q (q (w 0x1f2c20f47478f92 0x1e663e7841e8eb7 0x107a3e4c7d1083d 0x1f5421f441f8fa6) (w 0x118e3eb8462887f 0x118a283c7e50a0d 0x1fd43b944639062 0x10fe3fa843e8ee7)) (q (w 0xaa3bcc7b70ef1 0x20943be402b8f6e 0x1d1e41287468efb 0x223dbc8271001) (w 0x209c3ad4009904e 0x1e0640b87808eb7 0x1efa3ddc8170f75 0x20243cc47bf902e)))) (q (q (q (w 0x1dde3f687768f33 0x1d3a3e5c7ed0fd5 0x1fb43e4474f8fda 0x1eae3d687aa8f93) (w 0x1d923c2c7ad0f09 0x1eb43b447658f5a 0x1dee3d6877a8ed3 0x72213c4270039)) (q (w 0xedc00e43bb8776 0x1eb646b801c876f 0x721d8c3b10039 0xef400e43b98772) (w 0x108e211801c877b 0x72215c42b0039 0x257400e47cf9216 0x1f4e4a8801c8fa3))) (q (q (w 0x723eac96f0039 0x259c00e47d792e6 0x1fae4aa801c8fcb 0x723f6c93b0039) (w 0x21bc00e47f592c2 0x20264ac801c9003 0x7240bc9230039 0x225400e4825909a)) (q (w 0x6e00d842c803b 0x10b2413c8db0859 0x5c21640118022 0x10b64798826802f) (w 0xd622c9c1e70b25 0x76c3d6435983ca 0xec646c83b08f5b 0x1f3a1dec1e70779)))))))) (q (q (q (q (q (q (q (w 0x23ac3e847cf919a 0x1f4e46f87d28fa3 0x1f5a3eac8ff0fa9 0x23dc3f247d79206) (w 0x1fae47187ea8fcb 0x1fd23f6c8d50fd9 0x219440047f591de 0x202647388089003)) (q (w 0x209240bc8d1102d 0x222c00e48259086 0x209e567832a803b 0x25e2418c01313bd) (w 0x82a421c5ef0bca 0x21361838aeb0062 0x4400b801b1055 0x49c1db486f9382))) (q (q (w 0xe244fa48958262 0x236e3d4831291af 0xb3c1bd48f39072 0x1bfc37b86ab0daa) (w 0x1a82485c60b0c6e 0x5a491c6390936 0x1bea49dc55d0ac6 0x25563248951851a)) (q (w 0xc9a16bc29d05ad 0x18b45d1495994ca 0xf74496462d858a 0x197c351495d924a) (w 0xaac1d149618bfe 0xe8e3688a9b0e3e 0x259e49886511259 0xb744b7c1fd060d)))) (q (q (q (w 0x177c2f4897892e7 0x17342ef89b493bf 0x25564aa86f6959f 0x2e8e35d86bd135d) (w 0x1af45e6c6bf1255 0x24942f1892a979f 0x197c11485c097a3 0x2f562a286fe97a7)) (q (w 0x1c1a5ebcbb30651 0x2f6635685c70c9e 0x2f6e14e82a90181 0xb7c5eec03b0605) (w 0x2f2c0c94b6196c2 0x10225f0c30b17bf 0x8643cf4be38906 0x1b4438f42138426))) (q (q (w 0x2f9632786808f3f 0x2d8616f8b610609 0x19245f3c6b10df9 0x2f2c04e809f0612) (w 0xb7c5ba4be98326 0x187c310868097d7 0x77c0ee824097db 0x15ac25b875e97df)) (q (w 0x4e4070475f8da6 0x200c31a4bf18972 0x15cc3cf48038f92 0x2fd62b4886e97e7) (w 0x1bea5d6c2a11759 0x9f41054bf78daa 0x2fee22680aa97f3 0x16ca5fec6510b61))))) (q (q (q (q (w 0x4341d84bff842e 0x1af44ad4c0181f2 0x301635e89889807 0x1c12603c44f0df5) (w 0x19442d74c09906a 0x4400b87d69817 0x2740604c0d938e 0x3b40a94c0f815a)) (q (w 0x304608a831281db 0xf5a609c9f90e11 0x132c2268c158072 0x26b260bc10b0326) (w 0xb741a44c198d82 0x207260dc30b0612 0x1c9c54d481d8736 0x307e1cf879e983b))) (q (q (w 0x231a610c7270f3d 0x1aa2611c9d30ae6 0x1c41214c258cbe 0xc2435886fa984f) (w 0x30ae31087049853 0x16fa616c3850e11 0x30be32f85fd07d6 0x101a618c4b10995)) (q (w 0xfc1db4c3380e2 0x30de2428408986b 0x1f4261cc22f0659 0x5c3e84c3b81f2) (w 0x1d0261ec0110036 0x30fe38f87230cbe 0x1960fa8065048d 0x1b22620c10d0fa9)))) (q (q (q (w 0x31163c68c43903e 0xcb2623c7c71041 0x42c2654c498466 0x2f7c60d4c4b8962) (w 0x30d60f08c34989b 0xcb2538ca710d91 0x45418a4c4f8282 0x314e3328a9a98a3)) (q (w 0xdd462ac63f144d 0x3166224804098af 0x31a5b0cb6104dd 0x216a62dc0b1092a) (w 0x284a62ec83d0a8a 0x83c1964a138e4e 0xacc15c879498bf 0x42c1bb8c1a8567))) (q (q (w 0x198c11785c098c3 0x31963938c5698c7 0x6c00880170fd5 0x1ab4391498d931a) (w 0x2d865538b6098cf 0x1bf2634c9f91455 0x279c1894c6b8daa 0x31be327870498db)) (q (w 0x170c2df82a704dd 0x1bec31f86ad0daa 0x1a3437c4c718dfe 0x2c424a80c28d1b) (w 0x31d636a86f898e7 0x1e7c54d82ab178d 0x2b9c1054c7798ae 0x171263cc33315a2)))))) (q (q (q (q (q (w 0x18fc37c4c7b8cc6 0x101263ec26f154e 0x5c61a4c7f877e 0x320e00883d69903) (w 0x3032642c38b0625 0x289a4e3c9c70036 0x1c943cf4c0d8e4a 0x32262378722990f)) (q (w 0xc0a645c4650951 0xc1a646c1e503c2 0x43400e4c8f8d62 0x2f2c0c54c918216) (w 0xb2c0634c938612 0x1ebe63687ae992b 0xee264bc6c1134d 0x3e46484c9981f2))) (q (q (w 0x16fc15382349923 0x189c2c94c9b8b86 0x189e5ee83048b27 0x19ca5eec7a914fd) (w 0x301c6064c9d8556 0x328628686dc993f 0x27da651c09f0325 0x31a652c63d0a82)) (q (w 0x32a61658ca7815e 0x199c655c3a10e39 0xccc5d88c78995b 0x32c61cd8b70995f) (w 0x32ce0858adf0609 0x2bc265ac0ad0181 0x2ec465786f90512 0x32be19987250da2)))) (q (q (q (w 0x32de5e586b70611 0x19d2264c4c90611 0x1b461b4cb988d2 0x244c1978942986f) (w 0x4541c483129977 0x32f61ec8402822b 0x117622e84590b5d 0x253a65fc3d90801)) (q (w 0x33061da83b30802 0x330e064802d018d 0x2f4a662c2210649 0xc742e04bd38bfe) (w 0x331e38085bf063b 0x16423684df07f1 0x332606c817489bf 0x2aa665c1210439))) (q (q (w 0x333606380c9005a 0x1bda667c7350ded 0x11941fc4cd18c6e 0x2e6e1ee8b9a99a7) (w 0x2e0266ac62b0b51 0x177c48b4b81809a 0x27844ea4cd79226 0x24342ec891499b3)) (q (w 0x33765c385a499b7 0x337e1838aeb0415 0x1bf2670c09d0195 0x12cc2654ce38c86) (w 0x28de51b85b499cb 0x168a673c6bf1209 0x245a674c63b040a 0x17ec3674ceb8bd2))))) (q (q (q (q (w 0x16fc0ae85c099db 0x33be2c885a282bb 0x1b3a678c9e109a5 0x33d63958cf38c0e) (w 0x33de07d807f02b5 0x17d467cc5910b41 0x2bc14d80c099f7 0x2e5267fc23519fb)) (q (w 0x4f43e74b958556 0x2ed45794d01826e 0x1cc46794bb585ba 0x341602b82389a07) (w 0x341e2fa859102b9 0x118a684c5f50d9d 0x278432a83db08c2 0x135c50d85ae88c3))) (q (q (w 0x1c7c5ca8ac288c7 0x2e6a685ca650e42 0x278426a4d0d80da 0x344614d82389a1f) (w 0x1bfa689c7c1080d 0xdcc5504d158a6e 0x345e0838b929543 0x63268cc13d0651)) (q (w 0x77c188419d833a 0x347608d84d49a37 0x129c201806d1095 0x347e1d983b508f2) (w 0x1ae2690c9e71031 0xe2c4b84d238b22 0x349e0ea89569a4b 0x30d2694c1d510d9)))) (q (q (q (w 0x34ae185830505c2 0x34b644981651169 0x132a697c1bd0392 0x13cc4ab4d2b9a56) (w 0x3541d84d2f9a5e 0x34ce2a887549a63 0x13ec4364d358b76 0xed468e4d2f9a5e)) (q (w 0x236e46d87e29a6f 0x6c269cc6670e41 0x34f63908d3b855a 0x2b6a698c1031a61) (w 0x2b6e1d983b50bd2 0x300469fc6bf1241 0x350e31b8c029a83 0x34b60e181cf1a59))) (q (q (w 0x145c39a8d430ded 0x2dcc3644d458a1e 0x17a46a3cd1d16e7 0x138c4a7886d12a6) (w 0x35144b284f109ea 0x34b44ab896d076a 0x3526278894e9a5b 0x163a6a5c6c90bd2)) (q (w 0x353e39a8d4d894e 0x24e26a8c4a1129d 0x1aec69789691a5a 0x1c8a696cd2f12d2) (w 0x81c4ad4d2f8da2 0x1afc49086bd0612 0x1c9c69c8c7c9aa7 0x3556368896311b2))))))) (q (q (q (q (q (q (w 0x19ac6abc3e70b7d 0xddc57783b09ab3 0x224c42581610a8a 0x6c26adc1cf03ae) (w 0x7fc1854d5d8172 0x197c38d4d5f8676 0xd441bb81729ac3 0x16ec2a889f09ac7)) (q (w 0x356c69f4d65876a 0x1aec4b64d319a62 0x22d2698cd311ab7 0x34c66988d678386) (w 0x255a6b4c4e912a5 0x2944f74d319a62 0x35b662384049ad7 0x1c82698c4f51a61))) (q (q (w 0x35c63328d6f8ac6 0x35ce00d80110761 0x35d635d853712d9 0xecc1da85ef0809) (w 0x35e61da8bfe9aef 0x35dc623cc470d91 0x132a6bbc0710bde 0x15946ae4d7b8b3e)) (q (w 0x35f62b387209abb 0x35fe33285750e41 0x34726c0c5450df9 0x1bea6c1c81913c2) (w 0x35426c2c3510a82 0x1b4451a4d1f9a3e 0xd240ff8c029aa3 0x1b1c1bb83050612)))) (q (q (q (w 0x355206ec0dd01aa 0x258c46c8c7d0742 0x20646a54d558da2 0x352e1da8d1d13c2) (w 0x224a6c3c4e312a5 0x34c443680dd038e 0x300a06ecd3f1ab6 0x36266a084cb07aa)) (q (w 0x1afc6a98d631241 0x14dc6c486b71a82 0x3746ad8d2d0762 0x376698886d1a4e) (w 0x32b2696c6c51241 0x236c69b4d318da2 0x21c0ad4d378236 0x358e0dd88b49a83))) (q (q (w 0x25a26c4c6630d49 0x34a406e8d8b89f6 0x193c2d74d8d92ae 0xd6c1aa871e9b1f) (w 0x47c26c89f486b7 0xe2c38344d98712 0x25a42798d8c93eb 0xe4460840dd81ba)) (q (w 0x304622586488723 0x168a6c6c13f09c1 0x19141044d918c6e 0x365632785c49b27) (w 0x321269ac3b51a69 0x1ab46634d978f52 0x349a6cdc71d1b33 0x367627d886d09e6))))) (q (q (q (q (w 0x1b3a3aac7550b75 0xbec2d14d9f8c1a 0x1c6c64e871e9b43 0x2a3e10b8a8e993b) (w 0x29b26d1cd3512e1 0x85c3a24da58c2e 0x259416986a89b4f 0x1214241864f1096)) (q (w 0xed420085af08f2 0xe2c3854da98766 0x2b6c2f48c469b57 0x25943938d5a9b5b) (w 0x368e6d1894f1b5a 0x25a46d184f91a51 0x13826d1c9391b3a 0x145c0b943f187e2))) (q (q (w 0x35a46944daf8daa 0x361400b4da39b46 0x4c289857502e6 0xd446aa4d858da2) (w 0x296431b8d850df2 0x36b44b889650da2 0x256c49089631a6a 0x1aec35e86bf12da)) (q (w 0x254c6b384f9129e 0x36744b480dd09d2 0x1b2269acda31272 0x356c4b44d559032) (w 0x34d669a8d289acf 0x21b46a28d4b12c9 0x1bec1a8817309ea 0x255a1a8c5371b5e)))) (q (q (q (w 0x352e69a8d4589ea 0x25c41c58d3710da 0x37400983510e52 0x255c49c8d9d12d2) (w 0x349469b40dd9a6a 0x29644b843518e52 0x34dc35f838b1242 0x3746a5886d06a2)) (q (w 0x255c49c8d9d12d2 0x34d44ab8d871a6a 0x33042f4896481bb 0x34964a784791a3e) (w 0x36744b480dd1ab5 0x25c42b3858e81bb 0x25b445a838b06a2 0x1aec6ba81150626))) (q (q (w 0x34743f187a90236 0x1f7c3e28d25076a 0xed427189531a3a 0x21b21a8c4f11272) (w 0xeea1a8c35109ea 0x5c6b947e3896a 0x31d631b8c749a4b 0x1a9a692c9631a49)) (q (w 0xa3c3254d35853a 0x352e2c885a49a6f 0x14626b9c38b075d 0x1c8228cc55d0dae) (w 0x32126bac46708d2 0x121c3414d858236 0xa343254d87858a 0x368e07983b09b3b)))))) (q (q (q (q (q (w 0x25a23d8ca990f61 0x349c1a8c35109e6 0x36be16086829a4f 0x368a6d8ca730b65) (w 0x131c1834da38206 0x127c04f80ca9b67 0x255c27d8d289b6b 0x35dc4a74d2986a2)) (q (w 0x36de30586091212 0x1b22698c7271a61 0x1c9c63b4db98b92 0x33e61e58cf898ef) (w 0x34a46ddc6bd12d1 0x349c274886c9b7b 0x370633486a29b7f 0x257c40c8a731af1))) (q (q (w 0x182c2f986c91212 0x34a44b489390b92 0x24e669489691806 0x11e439386650d41) (w 0x1f1c2dd840112e2 0x1b2440c882113c2 0xd444ab83b3076a 0x256c31b8d2912d2)) (q (w 0x7fc69f4d799b7a 0x24244af85910b46 0x18dc6bc85ef0bb2 0x34a44b48dbd12b6) (w 0x253a49cc9651272 0x21b449c8d7989f2 0x36b46bc49399a4e 0x255c6df89531272)))) (q (q (q (w 0x21b4694896906a2 0x15042978d251a4e 0x24e669489691ab6 0x359a6adc1ff19dd) (w 0x1afc4b44d679a52 0x73c4ab4d299a52 0x3f40c7435186a2 0x349c43680dd06ee)) (q (w 0x24e469489211ace 0x3741a8889281bb 0xd461988d3e81bb 0xecc1da8c470809) (w 0x25c458788b48767 0x224e06e85510aa6 0x2e4a49cc22904b1 0x1afc490810305ba))) (q (q (w 0x18ac3424c4781ba 0x55c6234d278dfa 0x37409881270762 0x29944134c479b16) (w 0x34a606e896311b2 0x25944a78dad1a89 0x16926b3c5f30bee 0x11e42c74dbd83f6)) (q (w 0x34fa6e1c54b1b7f 0x37166a288939126 0x28864b68a2112c9 0x13b44a786bb1b5a) (w 0x1aec2f58a2089db 0x13444f088190d92 0xed427689531b8a 0x13b66a28d670b22))))) (q (q (q (q (w 0x311c19a8dbd1a51 0x2422510c59101ba 0x13b66b38a2109da 0x33ec69482890b49) (w 0x13b44b483390bea 0x13b62c88c4701ba 0x13b44b88d651ad1 0x258c41383811a8a)) (q (w 0x169414480dd188e 0x3741a885910b42 0x2b6a1a8c4fb12d2 0x255c4a985bb13c6) (w 0x253c1da84f509d2 0xd442f985f712ca 0x13b44b884fb12d2 0x13b639a8a3886a3))) (q (q (w 0x1b4431b87270ded 0x2dcc44984d093c7 0x255c4a985d9076a 0x257c6bc84f509d2) (w 0x36ea1a8cd8b06a2 0xd461a8895b09f6 0x27da449c7310d9d 0x2b6e29b8a218e52)) (q (w 0xc1a5b9c2290651 0x2e941d34c47820a 0x2bac01f88951a53 0x258c46c8105188e) (w 0xcc406e82dd06a2 0x34a269fcd3f01ba 0xb74198810515d6 0x258c46c86bf1242)))) (q (q (q (w 0x34b2694cd8b01ba 0x256c69f896915b2 0x225461a8da307aa 0x23646948131024e) (w 0x224a1a8c35101ba 0x27845864d298bf6 0x7fc07883069a5b 0x314e2b18c529a7f)) (q (w 0x28326a2c3b51815 0x25944a789090c6e 0x17242e985d90bb6 0x35a61cf832c9acf) (w 0x347c39a8db714e9 0x15446a2895712ca 0x83c45a8d6912e2 0x16cc08881170c9e))) (q (q (w 0x1f1c26a84d10b5e 0x206441089e114e6 0x25b44ad8d670d92 0x21b41da86bb0d7a) (w 0x248416e895306a2 0x255a45ac0dd0d7e 0x24246b28d771a92 0xca4196832f0702)) (q (w 0xb744a9835110da 0x44406e86bf1242 0x25b42c88a2294eb 0x17ac35d895b12ca) (w 0x206436485c90bca 0x13c44ab85bb13c2 0x8a44848d77129e 0x21b406e83b514ea))))))))) (q (q (q (q (q (q (q (q (w 0x22d44af895306a2 0x354c58f83b094eb 0x256c55386d10b22 0x236435d86bd12da) (w 0x300406e82dd12c6 0x25c46b4822f0466 0x248416e811114ea 0x22d44af80dd0d7e)) (q (w 0x253c51189648763 0xd444368d770bd6 0x32c455349718b92 0x242419781ff15a2) (w 0x25b44ad859112e2 0x206436486bb0d7a 0xed41d884d513c2 0xb744a9896311b2))) (q (q (w 0x22d44af86bf1242 0xcbc18243b181ba 0x21b41d88d62916b 0x1b6c58f43b186a2) (w 0xf3c61a826f1a4a 0x23642d185a103f6 0x3492490c0dd12c6 0x18ec31c826f1556)) (q (w 0xfbc1fa86631242 0x23642c88b890b82 0x8a42ff84b112c6 0x35dc4848c0301ba) (w 0x1cea46cc35110da 0x36dc6d486a51a86 0x196c38086bd12b6 0x11e410d8785101a)))) (q (q (q (w 0x3304169864f052e 0x1f1c42585af0b66 0x2064410806d14e6 0x257c2ec86c90766) (w 0x35dc4b2890911b2 0x13944ab894f1b5a 0x1c20d83b509c6 0x21b436380dd061a)) (q (w 0x1c3a003c3b106a2 0x21b210dc32f03fe 0x16921d8c3511aee 0xe645f543b3898e) (w 0x9bc5618adf0837 0x632425c2d10596 0x19d246cc53d013e 0xb7c18149098542))) (q (q (w 0xb24351492183fe 0x254e37f8a870cc6 0x256e11282c904b5 0xa144b1c03f0411) (w 0x1ab42d189658b42 0x1cc431b8a390dee 0x97414d825892db 0x28924b8caa70602)) (q (w 0x42c1834a758b22 0x20fa555c2dd0666 0x2a325f5c1d70386 0x2a1c6354c0183aa) (w 0x17a43644c0384de 0x5c00d880098d7 0x31a660c87d0022 0x1d4a68fc283051e))))) (q (q (q (q (w 0x9ba692c4b501f2 0xe6c1ca8aa719c6 0x350e1aa817299c7 0x35162ec85e91369) (w 0xc4a6a4ca6515fd 0x358e4f38d538236 0xa346b2c34d04dd 0x94a6b3c6fb0dee)) (q (w 0x6aa6bbc037005a 0xb3412b4d799a86 0x169a6c5c08103f2 0x17e453a4da38c8a) (w 0xab423a867294eb 0x36b62a884d29b53 0x193c47085730e41 0x240445583810236))) (q (q (w 0x314468d83150b62 0x1e1c4f38a7314fe 0x23d447682c117de 0x77c2e486110c02) (w 0x18464fc85008c03 0xf745e18a1b09ad 0x36de1608bee9437 0x180c46e8a1b11d9)) (q (w 0x2e4a30bc1df0c2e 0x4c409387ad0202 0x13cc4724dbb85ba 0x13ec4314dbd83aa) (w 0x2ea26decdbd1b8b 0x2ff44764ba983be 0x18242fb8bfd91ea 0x309a6e3c5c903be)))) (q (q (q (w 0x2ff2613c1dd03be 0x309c46585f90c16 0x17240ef8dc711ba 0x206453988230f22) (w 0x25be086896e97fb 0x23e2520c1431481 0x2fba6e3cdbd0d76 0x372647a82c1188a)) (q (w 0x22226e5c6bd11d1 0xb745308dcd839e 0xcbc530cdc711fa 0x218c1988a609b9f) (w 0x315c5be8b6094c3 0x76c3938bb1172e 0x2d8636882dd11e2 0x3524476864f0b61))) (q (q (w 0x23d439385fd18ae 0x309c5f788dd0582 0x208c40c879114e6 0x23c40ed81df0d92) (w 0x232c6e388fd0b92 0x36f447c8a611b9e 0x373e5fe8dca972f 0x29845cb89010d92)) (q (w 0x29862e48dbd11f2 0x36e46e784f510c5 0x36f447c8b611202 0x29844728dc711fa) (w 0x36f447c8dc90476 0x1b2447c4b618b92 0x35225cbc5c91b7a 0x24042d88c570c9e)))))) (q (q (q (q (q (w 0x17f439a8dcf11da 0x309c16088dd11ea 0x20643c88a7317de 0xcc44318b971046) (w 0x23c40ed81df16c2 0x23f42e48dbd11f2 0x2d8653088e51b8e 0xc0c48087291761)) (q (w 0x23c40ed81ff17fa 0x23946e388fd05ba 0x2e5c6e5832f14c2 0x2d844658dbd11f2) (w 0xcbc080897294c3 0x89c0988328972f 0xcbc16e80f10f5a 0x232c5308863172e))) (q (q (w 0x86c6e54a6196c2 0x2d844658a61172f 0x1eb2530cdbd11f2 0x89c07c8b6192de) (w 0x2ff619782dd0652 0x315e0fe802f04b1 0x7dc5328bab1201 0x4f447082591156)) (q (w 0x315c3d681430096 0x298447881db0646 0xc8e0698111065e 0xc8c192805716c1) (w 0xcbc16e8bfd01a6 0x2d8635d88fc8647 0x2eaa5fec29d04a9 0xc8c5cb4c57822e)))) (q (q (q (w 0x372a191cdbd11f2 0x152c2694b979b76 0x2dae1178b6a9b73 0x201a6ddc6bd11f1) (w 0x311461347bf8f7e 0x23a431b8b60900f 0x12943528c278d7a 0xafc32788f51082)) (q (w 0x2fbc2d882b10582 0x208c40c879114e6 0x23f26e4c8f903be 0x6a511c6bb1446) (w 0x30d41e484b9157a 0x12e631b85a30b42 0x23a42c88a611445 0x23742ed88ed0bca))) (q (q (w 0x232c2f588f50bde 0x373e6de88f90646 0x90c02f810502b5 0x23e436488230f22) (w 0x373c0ee81df1b7a 0x2e5c19883231196 0x2e5e6de88f90662 0x23946e8c5510e09)) (q (w 0x2404327881913f2 0x210425286a50cbe 0x7740ef824300d6 0x2fbc16088f50562) (w 0x372447688230f22 0x218c40388dd0d92 0x232c5cb88f91b9e 0x37266de8a610646))))) (q (q (q (q (w 0x1aac6e4873516c1 0x298416088f5094a 0x201c46e8bef0562 0x2e5c431806b1082) (w 0x1b2441187910486 0x232c6e781dd03be 0x2d866de88f90646 0x37261608c2711e9)) (q (w 0x208c3c88bef16c2 0x373c6de88f90d92 0x2fba5b0c3231196 0x1b2441187911b92) (w 0x232c6e78dbd11f2 0x12e439d4dc98646 0x19845c484eb0466 0xfae1f58591185e))) (q (q (w 0x193c1f585b111d9 0x23d425286ab0d4a 0xac447881df0582 0x232c5308dbd05ba) (w 0x37246e58dcf0646 0x23744208b6111c2 0x2e5c431880700d6 0x1e445398bef0486)) (q (w 0x77c36488231032 0x232c6de88f903ba 0x29fa191cdcf0646 0x17ac6db43eb8f42) (w 0x7fc31b8cee8973 0x178c2ec88e911da 0x15843cf44eb8b92 0x29fc68d89010702)))) (q (q (q (w 0x1fe42d8480783be 0x1adc1834a618f4a 0x2e14046897096c3 0x13ac2d188dd170e) (w 0x7fc47881db0c6e 0x24041f584b883b7 0x77c39a872911ea 0x17a427588f487d7)) (q (w 0x29fc4f38d5489d7 0x2a124b8c1df11e3 0x23b4474859103fe 0x174c2ef88dd1713) (w 0x25c42e485e9172f 0x23d448083eb1196 0x1ccc39a872911f2 0x23821f5c32311a6))) (q (q (w 0x77c40383150236 0x13ac2f788ca900f 0x1b2427888dd09d7 0xfac40389e71032) (w 0xc8c46984f510c6 0xfac27988f887d7 0x321c3d48b0087d7 0x15445e189010ffa)) (q (w 0x180c30b88ed0a96 0x23a230bc1df0d9e 0x234c08d86171b3e 0xfac472833d0646) (w 0x201e27388e08c2f 0x369446e46178c2e 0x134a30bcdc50c2e 0x81457a47e18fc2))))))) (q (q (q (q (q (q (w 0x30be0ea886292e3 0xfac47286cf067e 0x1c430088dc867f 0xc543d2878d0486) (w 0x232c0ee81df0236 0x234c19f85c90c2e 0x30ba19fcdc50646 0x23841f588e509de)) (q (w 0x8ec1a4433f867e 0xc8c1c588d289df 0x13ac27288dc8c03 0x185e4f388190d92) (w 0xc8c46986011a36 0x367e19f88f911c2 0x346c455838117e5 0x185c628c1df18a2))) (q (q (w 0x234c4708d9f1202 0xcfc47c88630646 0x29640e488888c2f 0x222643183eb11ca) (w 0x2ab44448dad1201 0x185c08d83150f4e 0xfac47281df10c6 0x288a30bc32311a6)) (q (w 0x23b4444c8e90b22 0x13ac2ed85e511ba 0x23d4511c6c90b92 0x279c3c688190972) (w 0x17ac47a4a598f4a 0x2bfa511c6c91446 0x1d9403a4d9f8cbe 0x2fbc32d82bf101a)))) (q (q (q (w 0x16c42d983e10486 0x23b41f0c5db1752 0x29cc25c88f51b3e 0x288c41188190f22) (w 0x24044558bf311c2 0x346c53f83810712 0x52419d88cb14b2 0x1400081df0c2e)) (q (w 0xcfc47c826303ba 0xf8230bc32311a6 0x774002800103be 0x29cc411879104c6) (w 0x75c42040019032 0x309c3504005894a 0x193c46e8615000a 0x29cc0ef85b11752))) (q (q (w 0x76c47440059032 0x232c00285c90b9a 0x238408d88630002 0x23941c488ab17e6) (w 0x240433c861707d6 0x208c3d483150702 0xc8c469833f11f2 0x2834474400183be)) (q (w 0x173461388cb11ba 0x1b2451185c909d6 0xcfc47c8001000b 0x146908d1a8003) (w 0x234c19f88f90002 0x222446e40018646 0x1b242e484eb0d7a 0x346c4f3881903b7))))) (q (q (q (q (w 0x44768d9f0702 0x234c19f88f91202 0x76c47c40018646 0x77c53f41dd867e) (w 0x77441187a904c7 0x776000832311a6 0x98c4f388190009 0x234c00081dd11da)) (q (w 0x619f88f90646 0x177c46e8b891195 0x13ac2f581dd8ba6 0x447a86c90b92) (w 0x23d2131c33f11f2 0x208c3c880010972 0x98e19f88f904c6 0x37321f0c33f1b75))) (q (q (w 0xfac47285df86ee 0x185c0828d5e8c2f 0xf8447482631196 0x46c62888e087c3) (w 0x77c53f83151202 0x17242758b968c2f 0x185c4f388190d92 0xf8443182631196)) (q (w 0x447a832311a6 0x232a000c33f11f2 0x1cc419e88f51b6e 0x1e3440c86c911f2) (w 0x98e00087a513ce 0x77c54e8551100d 0xfac472832311a6 0x240439f833f8716)))) (q (q (q (w 0x41f5832311a6 0x15cc0d843e18cf2 0x1eb408d80ad11c2 0x41408680f910c6) (w 0x210445581ff0616 0xe041c481111196 0x346c18a84b903ae 0x23a441187a90f22)) (q (w 0x1c9447c86bd0d92 0xc8c46981df07c2 0x177c00083eb11ca 0x30ba1f0c3eb11ca) (w 0x1e4425c88cb0676 0x1c9447c86c91046 0x98c68d86011202 0x239419188d307c2))) (q (q (w 0x2402131c00107d6 0x1cc439388f911e2 0x234c0ef826311ea 0x23b2131c0010646) (w 0x23e439f800503b6 0x234a002c00107d6 0x20640028323067e 0x234c0ef8a7f13ce)) (q (w 0x772002c9010646 0x23d447c85eb0bd2 0x172400287270e4a 0x1c1a000c00104c6) (w 0x1b3a002c38b0f46 0x371c47e41db8e5a 0x89463d40018002 0x77e23783f883bb)))))) (q (q (q (q (q (w 0xf2c26542638b82 0xcfe1318a248647 0x331a1f0c3d91619 0xa3c32443eb8cbe) (w 0x130c67d44b988a6 0x177e35784ca89d7 0x46c300cd331b59 0x196e2a286fa8c2f)) (q (w 0x21c396c2c71699 0x1e8e1718b748ecb 0x233c6de86bf11f1 0x44426940018002) (w 0x201e1df8cfa8f5b 0x1aaa1f5c5fb07d5 0x1022420c63d0936 0xd44436486380be))) (q (q (w 0x21b62298d3686a3 0x367a444c3331769 0xcbc4b948ab8e4e 0x233e2e685b29197) (w 0x34fa469c5ff12b5 0x17fc0ee48dd8676 0x172e2e58c0a83bb 0x327a316c5e10c59)) (q (w 0x10a441848e18da2 0x200e30f88029063 0x254a230c55908c1 0x2c04a48e58bfe) (w 0x99c16d40938126 0x1084256409585b2 0xb8446e42d9895e 0x12b639288e085b7)))) (q (q (q (w 0x1182257c60712d9 0x17944d3446188fa 0x1abc6bd48dd8bb6 0x238637d86ff1852) (w 0x23a608583770a8a 0x19a4476c01b1901 0x94412784110d52 0x112c105864907ae)) (q (w 0x132c182826f007e 0x1b5436981e10512 0x1bfc31486af0d62 0x42c1bb8a4d1852) (w 0x2dec66d424f8a8a 0x2d7454f887084a3 0x12e625c81928823 0x1ca454d48f18dfe))) (q (q (w 0x23e63978d4c91eb 0x1bfa47ec3370d9d 0x44c26a49018896 0x184c47e495387ba) (w 0x25b61ee85ae92b7 0x54a3edc7db1031 0x26a461e49738236 0x18fc1ba86fe941b)) (q (w 0x14ac29d8a0c9447 0xa346b38bbc8a57 0x28342ae8a9b0cce 0x14ac51686f70c7a) (w 0x1b4447589a918a6 0x1f411382588a57 0x26a61ee84d48a77 0x132a52cc10d1931))))) (q (q (q (q (w 0xc5254fca590816 0xf5c2654b0d823a 0x15542a9899496f7 0x22ec2a888c88aab) (w 0x178c4bf45558aaa 0x1724efc9df1356 0x2e26156866907ee 0x1c8a5cbc66d0b89)) (q (w 0x156c2694ba98cda 0x193c1574bb5823e 0x20fc0e6888697df 0x6e40e0883c97e7) (w 0x18945ac41b997e6 0x1c9454d41c18b8e 0x2d6629f86fc8c4b 0x2fce24d853d0b1d))) (q (q (w 0x19fc34182731005 0x22d616e88b49817 0xeba5a5c3a11695 0x35923d7c38b0f5e) (w 0x6340c782a90516 0x1c2a154c1ad0356 0x155c382482f905e 0x155c2ac8a3c984f)) (q (w 0x124c0084c2f8002 0x1ca460f4c3d893a 0x314e35984ca98a3 0x84a566c0011599) (w 0x43a142138002 0x2600080088e87 0x1d2a3a8c0010ea1 0x43a7474b8002)))) (q (q (q (w 0x1e5600087948e9f 0x9923cbc0010f2d 0x451e42658002 0x600082b2947b) (w 0xace44084e91321 0x31ee27384fb10e5 0x13ec43f42b38566 0x256e398895a9903)) (q (w 0x32663a787830439 0xca264fc7990fd1 0x17e42e04cdb93d2 0x1d8268dc5910452) (w 0x120c34147618e86 0x4400b88089a43 0x107a699c99d0036 0x14cc6604d378ea2))) (q (q (w 0x158c6604d3f8a8e 0x112622489009acb 0x240612d803104a9 0x64a6cfc6b10ded) (w 0x2b52147c28f051a 0x36962e28ad583c6 0x5ca6dbc3311731 0x149206fc0df0a2a)) (q (w 0x134228ac7470fce 0x243b5452587b6 0x99c135837a8ed7 0x1f9e1978ad086f7) (w 0x36ee11583f50b85 0x36f62a7854d0f99 0xcac4ac82211569 0x4041988b92956b)))))))) (q (q (q (q (q (q (q (w 0x371e53287229b8b 0x132a6e4c32f12dd 0x83c5994dcb821a 0x13e02783f89667) (w 0x91a6e6c5f30b81 0x16c2df4dcf83e6 0x2d8c2e34dd38b82 0x36361fa8d8c9bab)) (q (w 0xc9a6ebc2170489 0x1002682c3251a0a 0xf642e24dd987ba 0x1d2608d87489bb7) (w 0x171c19683d915f1 0x283635e8a0c95f3 0x258e2d189630b41 0x270a6eec0fb02b5))) (q (q (w 0x1afc49749c38d76 0x311662282469bbf 0x208a6f0c5390b1d 0x4b41954bdd97ba) (w 0xb741924de3866a 0x379e0ea899c9bcb 0x29fa6f4c1d510f9 0x37ae41187a9042e)) (q (w 0x1d26f6c1f1048d 0x48426a40758ec2 0x27e44f5476187c6 0x37c603882469bdf) (w 0x1b226f9c1050609 0x37ac3644df59036 0x36c66d888189bef 0x154408d8a931ba1)))) (q (q (q (w 0x21f42798de69527 0x29cc4b64dd189f6 0x2c242d68a9c9bcf 0x46c1c58a930aa2) (w 0x2c260f482ee9527 0x37e624185510afd 0x37ee318862f1479 0x28aa6feccd9101d)) (q (w 0x37fe08d88f391e6 0x2a545a74e018716 0xec1044a9587ba 0x1d443de83c49c07) (w 0x7bc15c82469c0b 0xb9409b8b2283df 0xf8c4674b23896a 0xddc6ef43e38432))) (q (q (w 0x2704311862916b2 0xe1438348cf9ba2 0x71c46788a09bbf 0x134243ec87d133a) (w 0x21f44e1445988b2 0x102243ecdd11382 0x37a443e48cf80e2 0x37a6160868490fb)) (q (w 0x1d42703c2c1075d 0x992704c1130232 0xf642684e0b8cae 0x383e19789d89c1b) (w 0x1c82708c05907f1 0xe143ca4e138e82 0x13d443e4e15871a 0x29c41d7487d933a))))) (q (q (q (q (w 0x31a66348818933b 0x2d3a70bc84d02b5 0x2146ee4e1993f2 0x22841bb8d809bbb) (w 0x21f43118629039e 0x37444e089c3125e 0x18a6090874a8c47 0x37444e086bf0c45)) (q (w 0x18408c81528c47 0x21f662f824080c3 0x8e2450c56718a1 0xe7c0d88053054a) (w 0x35444dd492f9ad2 0x27064cc889f1372 0x22444548d69110d 0x26bc29589b09387))) (q (q (w 0x155c616452b932e 0x159c4974c51883e 0x317e2b388f8925f 0x37461cf872f0e41) (w 0x386e1bb853f1899 0x90c1238295043d 0x1ae0358246852b 0x22a270ec3771459)) (q (w 0x28e466883770da2 0x38862d683169c3f 0x24da711c2c50d09 0x22c449a89291142) (w 0x1ca46a84e25923e 0x21d4442885f1106 0x2c3c45e4d5190d2 0x3f419881329c4f)))) (q (q (q (w 0x389e71389408267 0x2fb2714c3310651 0x8cc2e14e2b8582 0x7c01282469c5b) (w 0x220c198894a804b 0x22443948a349c5f 0x38a2718c6d11282 0xd941774e3385ba)) (q (w 0x9cc1234e3583d6 0x38de056805c84e7 0x38e62f9865f1775 0x265c4d888a1117d) (w 0xad41324e3b9286 0x10ec31a42bb8576 0x18dc30485a88c6b 0x107c3c2821e9c7b))) (q (q (w 0x267a1edc3db07ba 0x8e271fc7290e4e 0x2c245e24e4180a6 0x2c2631b8a3906be) (w 0x2ef454d834d147d 0x2df471e81e1050a 0x1c8a51fc6230da2 0xc925dec1b108ea)) (q (w 0x1352721c1e503c6 0x197c6e64e45823a 0x18c2024dcd8b22 0x389c43a4e4787be) (w 0x392635685a09c4f 0x1682725c66d11e9 0x4741894e4d8be6 0xa401182429c9f)))))) (q (q (q (q (q (w 0x822728cb0d0ea2 0x16447264e538c86 0x24b450289311c9b 0x188c1374a059256) (w 0x209e311882684df 0x2a5a569c62315a5 0x188c3a64a978c46 0x2a1e3118a868e9b)) (q (w 0x13fa56fc62315bd 0x188c52944ff8c46 0x29963118a6494a7 0x2f1a553c623154d) (w 0x188c1d34bc78c46 0x2ec63118bb0874f 0x25625d2c6231749 0x188c00849598c46))) (q (q (w 0x5e31180168023 0x24ea00dc6230035 0x188c63b493b8c46 0x31c63118c7098ef) (w 0x320a63ec62318f9 0x188c6594c838c46 0x32be3118cae9967 0x338a685c6231a15)) (q (w 0x188c6b34ce38c46 0x35263118d489acf 0x212a472c62311c9 0x188c601484b8c46) (w 0x30f63118c3c9807 0x23b2154c6230551 0x188c6e348ed8c46 0x36963118da49b8f)))) (q (q (q (w 0x2ad256ac62315a9 0x33c3b546238c46 0xad43424ab586a2 0x1f5215ac67f0cba) (w 0x4444d44e55824a 0x24a471389a49caf 0x396600888169c4f 0x22a272dc13d0655)) (q (w 0x39764488887161e 0x250416e83310609 0xc3e18782409cbf 0x19221c3c3870f29) (w 0x284c37e8453051e 0x6c3f64e618326 0x198c40e4e638022 0x1f52732c22f0596))) (q (q (w 0x1b447304e678036 0x5c3fa4e6186ee 0x3982734c0110036 0x182c66e4e6b81fa) (w 0x5c72c4cdd83fe 0x7841834e598036 0xe7c3114e6d83ca 0x6c3e74623825a)) (q (w 0x10e433f4e6f8022 0x39ce1d08d389ce3 0xe841374e75954e 0x39e616f83a29cef) (w 0x4ac05b8d790361 0x39ee04b80409af3 0x399a6a5c5f91a95 0x1e52733c011002e))))) (q (q (q (q (w 0x1f4273ec36106ca 0x18dc2d447d1826e 0xe8469e4e7f8c16 0x3a061d087209a7b) (w 0x192251fc727147d 0x64c37e809d013e 0x2ea61d08ba89d07 0x3a1600c800f0fd9)) (q (w 0x58413780a30fd9 0x3a140c9818f02c6 0x1c8c1d08a869d0b 0x1c82743c6d103ce) (w 0x284a744c67f0c9e 0x352a73ac7271cea 0x29946624e8b83fe 0x299456f8a48998b))) (q (q (w 0x6fc41d4a49873a 0x38a61138e289d1b 0x66454382c70181 0x3a3e04b818d0326) (w 0x36a2748c0af0181 0x4c45254e938452 0xb24167826e9497 0x23545438e849d2b)) (q (w 0x3a5e0b1826e9d0b 0x2a1c0c9818f013a 0x6c474987229d33 0x4b41cf8727143a) (w 0x3a4e19a86d1183e 0x246c48388a1115d 0x3a760ff87e69d37 0x3a7e1cd839504dd)))) (q (q (q (w 0xc2c35881ff1d05 0x2412750c377060a 0x3a8e483888d0266 0x2a1c38980af0351) (w 0x172389c18f0552 0x1bf2752c223016a 0x5c00e4ea7851e 0x1bfa754c0110036)) (q (w 0x5841544eab850a 0x3abe55386fa9d5b 0x217c07a81071001 0x3ace23c84089d63) (w 0x34ca714c2dd1c51 0x1aa275ac56d0aea 0x3342250c4a10c2a 0x38fe368899f1c7e))) (q (q (w 0x1a8a75bc2e516e5 0x3ae62ff865f059e 0x398a737c0171cdd 0xb745b94e63802e) (w 0x2a1c5bc826e9d77 0x2dcc35a8a2496f3 0x28ca302c6051d7b 0x3a840fb80a90d62)) (q (w 0x276c1858193060a 0x396e1138e5a9467 0x96a750c3810361 0x4ac0ad4ebf9d2a) (w 0x4947564ec180fa 0x88c03e82529d5b 0x4dc09e88089d87 0x298c09b88009d8b))))))) (q (q (q (q (q (q (w 0x2bac5538e9f1cb6 0x219444188cb116a 0x1c1a763c86105ba 0x647564ec98cae) (w 0x378e74f8de29d5b 0x3b2e3f381f71d3d 0x94a766c39b14c5 0x3b2a767caa7053a)) (q (w 0x2d9468d4ecb954e 0x159472c4ed194ea 0x8ac7424ed38abe 0x1a2c2e24e85844a) (w 0x103c1718ebe9dab 0x1854114860516e6 0x3afe248858e8c2b 0x2b2c1374ed78e6a))) (q (q (w 0x195c3404ed99d3e 0x3a7c5438ea69db7 0x1ab435a832d0736 0x2d941cd8d3a9d4f) (w 0x134269dca250b82 0x2dcc4774b6996d2 0xf745b44edd83ca 0x3af62ff8ebc96d3)) (q (w 0x334430586371c91 0x3b7e13a86849c93 0x1f4a302ca5b0c09 0x4dc4154a5b80fa) (w 0x98c2e14ee1827a 0x1342771c60304c7 0xe044f84ee592ba 0x3b3a773c4d313e3)))) (q (q (q (w 0xeec35c4ecf8602 0x36a66d481ae9dd3 0x1854775c04f04b5 0x2d94237826f059e) (w 0x180c4f48a250556 0xca417186b50656 0x185630186ce859f 0x20aa776c1fb15e9)) (q (w 0x1702777c1250256 0x14b44374ef18cc6 0x124c24e886e9de7 0x9bc561841a9deb) (w 0x1d5e3ab8d1c8837 0x3bde164822304b5 0x3b5a77cc56510dd 0x11142c74efb8aca))) (q (q (w 0x159c77ec9550dee 0x21ba77fc6d10e52 0x1e46074f018ada 0x3c0e39a8cd0981f) (w 0x3c1631b860b0b45 0x9ba5b7c37716dd 0xa740d84f078c86 0x3c2e57a826e9e13)) (q (w 0x2f9e181862b17cd 0x2a9c4908b851e15 0x97612c825d0536 0x1fb2490c1c71149) (w 0x19b466347ed824a 0x2b7c1854f0b8c06 0x193c2e04f0d81fa 0x29bc12e4f0f8e0e))))) (q (q (q (q (w 0x195c64c425d83fe 0x2a5232bc70700ce 0x103c0ee4c998aa2 0x7dc1374f1191a6) (w 0x3c4e182830b05be 0x10c3a74f1595be 0xb346074f179012 0x3c66005820c981f)) (q (w 0x6a78dcb811dc5 0x2a2278ec52d0a7a 0x26da78fc47308ea 0x19c43914f218b8a) (w 0x3c960dd88b09e47 0xef265fc479197d 0x974782808500fa 0x3c9e0ff82db0c16))) (q (q (w 0x3bca794c66b11e9 0x16447824ef38a7a 0x3c062ba8f009e57 0x3cb61378ad51de1) (w 0x3baa46dc8db1351 0xb8c4f4846f1d2a 0x3af61148b731d7a 0x3b6a797c07d0fc9)) (q (w 0x2f942e04edb856e 0x39560958e549e63 0x3352799c3dd0b95 0x74442c4cd5877e) (w 0x3cde0b0882a9e6b 0x3b8a69bc3df1a6d 0x4ac3f64f398452 0x3cee593826e8fdb)))) (q (q (q (w 0x2dcc195871113d1 0x2d8c1dc4f3d8452 0x3cfe3018f3c96c7 0x344e1ee8d0f1a25) (w 0x27527a0c86d0325 0x2b2a50ac483142a 0xe6c1964acb8732 0x17c1ec84169e87)) (q (w 0x3d1e09383289e8b 0x25b27a4c1650319 0xcdc30a4f4b8ca2 0x36561ec8d949e9b) (w 0x378c0fd82cd04a5 0x19044374de3810e 0x2a1c4784f4f8dfa 0x3d4e1fc85c69ea3))) (q (q (w 0x2bfa1c3c383070d 0x3c127aac66d0742 0x9ba7abcf030d5a 0xcb435a82e31de2) (w 0x126c4764f599d3e 0x242c72486d30922 0x3a3a476cf031eae 0x21c46a87ed01f6)) (q (w 0x7745438c709217 0xb161628b9a98e3 0x3a3e2b685751cc5 0x2f1a7abca870df5) (w 0x1be469f86430aea 0x21943688a870df6 0x78478288f6978f 0x3c16637815c9a7f)))))) (q (q (q (q (q (w 0x3d6e4cc8d09132d 0x16fc10783d90e89 0x19bc66047458b82 0x1541fc4f5d84de) (w 0x3c7e3378f1e9ebf 0x3d861568a8316a5 0x3d8e33a82a70556 0x1b4438e84730f3d)) (q (w 0x3d8e78f8f629ecb 0x2d4a0efc1df1935 0x3d9e33a83f9054e 0x3da61ec820f16a5) (w 0xa5412387810575 0x3dae2478416852b 0x1712570cbcb15c1 0x2dd41374f6d8cc2))) (q (q (w 0x3dbe2398ed896eb 0x19d27b0c22f1ec1 0x3d8674f8f611ede 0x8227b7c08b0e59) (w 0x2d41374f71850a 0x3dd61568a829ee7 0x16923d0c7a10625 0x1692729c5a11ca6)) (q (w 0x170a1e6c3cd040e 0x17944cb405780ae 0x36444754f779222 0x7840f388cd0bca) (w 0x2e3466b4f798b92 0x335e5e0890c971b 0x3dee48e85eb1399 0x29be46f808d14dd)))) (q (q (q (w 0x21da7bec66d0b81 0x17ac4824f7f8bca 0x7fc7954f819262 0x24542f589b49e57) (w 0x6a42af8a009f07 0x8bc5ba4a018362 0x3dd42e14b75865a 0xb8c18c89e904de)) (q (w 0x258c3728b750633 0x192437e4b758b22 0x298653083149eeb 0x17ac11d8f7911ed) (w 0x4400b87d29ef3 0x174c4d34f858036 0xf9c7b64f879356 0x3e2608881b29edb))) (q (q (w 0x3df275cc63f1d71 0x1fc27bec26f15aa 0x18f435547f18792 0x3e3631f826e9f17) (w 0x1ab436a8c630dfe 0xe641374f8f8df6 0x3e4e1658b4c9f23 0x17147ac813d07f1)) (q (w 0x3e56543822f1df6 0x1a8a6abc6611aad 0x3e667788f978536 0x35223d1c7a304dd) (w 0x3e6e54383790cce 0x22127cbc2a71f2d 0x35227cec34314d6 0x2c10446878d0e))))) (q (q (q (q (w 0x3e860ea89289f3f 0x3e8e36985330df9 0x1a1a6cac20f1b29 0xe6473b46878c7e) (w 0x3e961ee8a8e9cef 0x29fc327820f0b89 0x27e42dd870b07b2 0x318c1374fa793c2)) (q (w 0x3e527d4c6ad0daa 0x3e5654383790cc6 0x30e2677c5f319dd 0x1ab47824fab9d3e) (w 0x3eb60ea88849e0b 0x2d1637f862b1689 0xb527d7c66d1a91 0xa7e06580c3053e))) (q (q (w 0xc627d8ce9f104d 0xc667d88e9f0d6a 0x3ece108874f1cf9 0x307a7dac6d51e0d) (w 0x3a7c3d14c1f9d6a 0x3e123d1c6fd0c86 0x21e27dbc56d0aea 0x3ee632786511a0e)) (q (w 0x2a1a7b1cf631a0d 0x15b47344fbb9eaa 0x3eee7dd86fa9f7b 0x1bfa7dfc44512a9) (w 0x3ed654386fb1f6a 0x3d0a7dfcfbf0ded 0x4f47b34fc1845e 0xe6c5b5832d0cde)))) (q (q (q (w 0xfe27b3c5f5045e 0x19d42e085bf0466 0x190c7558af49f87 0xa1614285a69d57) (w 0x11f4230865516d9 0x2db61df8e528cab 0x94563cac717c5 0x14fc7da4be3803e)) (q (w 0x3f1e0e3888e9f8b 0x11527e4c66d16d5 0xf242a38499013e 0x75c42c44998c82) (w 0x3ed418c8faa9f97 0x300a18cc5911d56 0x2bba61cce9f1872 0x1dc41540fb81f6))) (q (q (w 0x2d41568f5295df 0xe45fd4fab8172 0x372616e8dc897f7 0x292a6e2c2dd1b89) (w 0xcbc75d4a4b866a 0x1fb609687ec9d77 0x14ea7b6c5fd1ed9 0x15d45a5453b866a)) (q (w 0x210639a88409697 0x34fa715c5eb1c55 0x17f46ab4d3f83ce 0x31de2b98c769aaf) (w 0x375a7e6c5d31739 0xd4403a4dd78bb6 0x1dae1a8876a80eb 0x188a502c6df1409)))))))))) (q (q (q (q (q (q (w 0x2b7c20d4623866a 0x3cfe19b8f3e8837 0x3c9a78ace6d1e29 0x32347894f278676) (w 0x3e6e3938f9a9e27 0x307a343c6950d0d 0x39b454b46959142 0x307e16e8e78952f)) (q (w 0x3b1a6bcc0131af1 0xcbc5244e79865e 0x3b1e3358f1e9493 0x37ea6f1c3351bc5) (w 0xa947d5461f8c3e 0x3c7e73683a69bf7 0x2aca5c4c6631711 0xbf47674ab38d62))) (q (q (w 0x28ce1bb8a329d9f 0xf6a75ec5ff1d79 0x116c22c43db87be 0x116e1148e8488b3) (w 0x31c2566cc2b1599 0xddc5214c718bfe 0x104c77b86489d0b 0x9bc22583d7082a)) (q (w 0xa241058c8d05be 0x132c2cf8d2b0016 0xc1435886fd0d6e 0xddc085830b0a8a) (w 0x93e474824e8827 0x35e220ac5cf12d9 0x3bc75645cf8852 0x23a61538b8881df)))) (q (q (q (w 0x242a1dac3b507b5 0x2a1c3d143db825a 0x242e0f38ea68f47 0x21d24b6c1c710e1) (w 0x323644d8b89838e 0x1e7e3cf8e4b1acd 0x219a695cfad1349 0x1c44b94d7983aa)) (q (w 0x3a9e0e788a89c97 0x2662756c1cf1139 0x71c44b4ef783aa 0x3f3e1cc8c7c9f57) (w 0x1f4a7e8c1d510d5 0x22427e9c07f00ee 0x71c44e4fd5838e 0x3f660db88bc9faf))) (q (q (w 0x26d27edcc9910fd 0x22327eec5ed0bba 0x1b547c64fdf838e 0x3e3654386fb0dfe) (w 0x105a7f0c1d51349 0xcdc4354fe387d2 0x19c44374fe58682 0x34ee1148d3a9fcf)) (q (w 0x3be27f4c6b10659 0x2a1c62a4ef98abe 0x1c9c5658d3d04de 0x3fae7398f8c98ab) (w 0x38427f6c6ad0df9 0x346c53a8ebd08de 0x3af60e788a49c23 0x2e4476c4fef8266))))) (q (q (q (q (w 0x1efc32c4b919d3e 0x3fc62b38e748f7f 0x2682603cc07144d 0x3ebc5534ff383aa) (w 0x22027faca2d142e 0x5940d64ff783aa 0x73c0ea885e9ff3 0x3ff60e7885e9ff7)) (q (w 0x3ffe1f6823116a5 0x91a5f4c37717d1 0x3c047404ac7958e 0x3c8a800c8fb0836) (w 0x331a791c5750742 0x400e2c885f50cd6 0x14fc1bb8bdf1851 0x85c1ee875697bf))) (q (q (w 0x4016249858e9853 0x12e40c98ae116b1 0x2f7c39a83770a7e 0xb740968e1695c3) (w 0x3c245444bdf8662 0x385e77c858e9513 0x1e1a784c29d0e41 0x12947b74c139826)) (q (w 0x3a54110825a9edf 0x401e45a836f154e 0xade15e82b70f2d 0xfe215ecaa71e25) (w 0x210c48647978cde 0x244c2e68914a013 0x176c4cc48dd91ba 0x3dfc433500b9222)))) (q (q (q (w 0x174c2ed89169eff 0x24442f5899ea01b 0x40242f18912a01f 0x33ac66b50099086) (w 0x3de44664bc19782 0x2f746ca870a99af 0x27e44f085510b76 0x36561c58ceb9032)) (q (w 0x25962c8896519dd 0x1c9c4558eb914c9 0x3ae40f38bd29d73 0x28be517899897a7) (w 0x193c19683810e15 0x4442e185c50d6a 0x27e42dd84d307b2 0x1daa75cc55113c2))) (q (q (w 0x36542dd84d30092 0x1dae40c89e10aa2 0x1c9c6e6824912c1 0x3842124c63719de) (w 0x181619a88950c0a 0x34fc31b853f11c9 0x21e244ac7350cf2 0xaf24b0c8770b9a)) (q (w 0x9ba046c08d11a6 0x25ea5fbcaa717ee 0x269a7bcc5e30b9a 0x3de67bc89790bb2) (w 0x1702808c01b116d 0x78c0f389030cbe 0x35962ae8d64a027 0x198c469804f1b49)))))) (q (q (q (q (q (w 0x178c53748d384d6 0xef280ac5c911d6 0x405e00b801b0022 0x1bea567cacf1f0d) (w 0xaac7684f878d5a 0x24c42e9892ca033 0x2ff4192501b8d7e 0x1bc437a8bf70442)) (q (w 0x7fc2d285a903ce 0x3a741ba832f05ba 0x25fc2e9897a97fb 0x407e36289aca03b) (w 0x75450550219266 0x13cc4bb502387fa 0x1b144cb50259302 0x40a62798928a04f))) (q (q (w 0x226c2a28e651f19 0x21a2732c8bd10a6 0x12d4590502b9516 0x40b636289aa9643) (w 0x40be4e484f3133d 0x265a764cec9185d 0x40ce4d6903189e6 0x40ca81ac1bb1189)) (q (w 0x13cc48850378d8a 0x40a449950399232 0x12b2814c1d5206e 0x226c7aa8695150e) (w 0x40ee39288e7117a 0x87a81ec137102d 0x1c947dd4045808a 0x40a48154fbb8da2)))) (q (q (q (w 0x18dc27584aea053 0x31fe1ec8c7ea057 0x3ed418c831b1ecd 0x3d8218cc5f50d9e) (w 0x83c0f485c115ea 0x54c56082470222 0x17d42c887710f12 0x201a18dc5ed00e2)) (q (w 0x133c5c884050c86 0x54c0888c130a96 0x91c3c787730f8e 0x2dd4413477180e2) (w 0x2c2c403ce9f1d8a 0xea43b881e915ea 0x17d42c884cd06be 0x214c0dd88bd11ce))) (q (q (w 0x26940e3889b03a2 0x2c2c37888068ee3 0xbbc0f485a315ea 0xc6418d879d0ee2) (w 0x239c45e889b0a8a 0x17b42fa85911282 0x133416081bb038e 0x71c27989412076)) (q (w 0x4094815902f0376 0xc6e81481d509ee 0x17cc31b896509d9 0x101c2408ec88ee3) (w 0xd841d48c13099e 0x1f1c71a82ef02a6 0x1e3c3ce89f90ee6 0x1c412387890f0e))))) (q (q (q (w 0x32c23c4c5ed0582 0x4242658b790d6e 0x23ec7d88ee107aa 0x169c26381928f1f) (w 0x1e3c3218379013a 0x22844e8878903d2 0x71c4628859114a 0x1dc44e481bb03a2)) (q (w 0x268429b84f11302 0x25a44df859103aa 0x40a418d834b1292 0x14bc2a08e6e8637) (w 0xc6c0ea90388f13 0x1e762798fa08637 0xc6e18d88079266 0x4443d182671ec1))) (q (q (w 0x22142a884d31e0a 0x21d46838865099a 0x2dd62a285f509e6 0x2dd47e48725178d) (w 0x70c43081cf10be 0x1a0c40789e113f2 0xb042f684830c9e 0x40ac43a887f1a0e)) (w 0x17d427b84f310e2 0xc6c440886710d6 0x31ba052 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1819512527466668073),(2,170982581846071),(3,991299),(4,1769950938648330244),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(18,10920940892388331790341),(21,130868728892618215167950853),(34,10847144912193109417993),(39,963883583378350217),(43,8560329705973257265287),(48,10330568516986596392967),(50,89464348029139843910148101),(53,89464347790445215033270289),(58,21761550277852453192908804),(70,42041723999401497994653455265624694932),(73,900812294652559497),(74,131953274978448),(110,1491011),(111,116010960257179),(118,5679758047641222033877368202919940),(119,8191345248066774179987),(125,8117414155484079988869),(138,170427993546777),(148,689133764974657566),(153,1139511323186667673),(174,9187550532977523703905),(206,67405731727066671241920652),(220,86871888756833),(224,631419243840446821342454792354),(237,1148554809748234424),(238,1085494517078286505),(239,4848070369274782622717381442863238),(247,10920940921525658525704),(260,810742502202318980),(261,1026915284316102788),(262,1026919682631049348),(265,2150190453584585897409895756611588),(269,1031424932129874068),(270,10847144907794660253702),(271,10847144912193109417990),(282,819750800968704134),(283,1035927981531660455),(284,1035923583082487942),(292,9408979020804251230377),(294,833265998501306502),(295,140754468380829),(296,1035937876733272169),(302,76473118411300978417803400),(305,70126220951341722898841734),(306,1783483730447679532),(311,102266259734690),(313,89464532510089730620424200),(317,126941195826498353548787724),(322,8707894651363545030829),(327,1067474069576982676),(330,402913099930024543022337191212044221743110),(335,72543223797123918272233608),(340,549711874340248885204465402004),(345,8053768216),(346,61151911480016112704235382378603331625),(347,1842034377115516977),(349,14610330271413866733609),(350,76471347307691621823561876),(354,38387564200843729929641992),(359,42208039758155370701052577470511071382),(363,1080968925809049744),(364,1080987069898621072),(365,1031423831812808851),(372,837769598330101906),(391,732891937652792580756763607063),(396,1569465522324373210003231712989606548769183144280673476765),(397,5132021612429883136225857138769940),(398,75264413966151874183225470),(401,1031445275041407124),(415,4706091024657542299553403883536518),(424,548888),(428,100067639189659),(429,1153061707239088283),(445,103915929854108),(446,1135011022027194523),(451,1819512527802261548),(456,1396185707164459033),(465,77380661434346623051677854),(467,76773578771606326192816276),(472,66525352976425),(473,1044961022799282325),(474,2150158273491089243907087965470759),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,124804368744580),(482,1459221259950268420),(486,8560320698774204096645),(491,1026932878649892996),(493,5131994374424140835062396730089526),(496,188029844250711),(497,108203325431501441642864647),(498,12027736546106405347334),(501,1148554810352263394),(504,8191322758109539254407),(507,1035945575865450695),(508,963883583378350214),(509,1035945575462789254),(520,900803498021822473),(521,139100570427549),(522,13208364209366677250121),(525,77075699505508196780597405),(527,15053020595190753755202),(529,923326993851793540),(531,932334193106534532),(533,986377388634980484),(534,119860593524899),(543,129661279064764051601522700),(548,1153060606586691772),(556,188022327484495),(557,5132021624519178293435735890624566),(558,1612345848116158543),(560,15237582624165011775561),(561,33249297426092078395867158),(588,9335083938325132976273),(592,77380144857960215047700649),(598,1148557009912176828),(599,76473745654667421699965096),(604,72544293960510362747117716),(612,8154348193072454975652),(620,423386198426705951),(621,1153058409375260853),(623,122608969900183),(629,1121526065091354845),(630,9335137994716412084412),(631,1116994424628510761),(639,68009604521225754697244822),(640,210015244443679),(643,1891563526716874778),(650,262472305979671133941301526556),(652,9408852908469007302810),(658,1540282755446333513),(661,77380144812869787780415584),(669,8560113501852780404871),(682,1144031963700273247),(713,15436906723),(733,1540300898059345990),(741,13208440776058035019846),(743,8191286701271551254663),(751,138003474841748),(768,572010484828921878),(770,40047679176680256999990084763615699076),(776,227057674674207),(778,1153058409308160169),(779,572010484828921881),(783,279807395833728110513388732462),(785,77075773283475643096621209),(786,1148557009912447198),(787,846777897163571333),(788,119989097627488584571437060),(790,13577366650332836864017),(794,13429788191944442880044),(803,1135039063399366828),(804,1080994217999302828),(805,1135039063399170220),(806,1135037413527748780),(810,38387564205347329960124464),(811,34894767842419992852672233953620146715634396372998),(812,13503521126143398363182),(813,1153060609606516893),(814,13503584176538181550126),(825,1080995317645164718),(826,1144046262788145326),(827,1144045712428351662),(835,77078356138431724882682018),(838,77380587633869978248642737),(842,77380661434336727245512800),(878,1144052860663316666),(903,828762948898160788),(905,349852647469084756942318556027249520443537),(918,7674633757517367353480),(929,1751936540138848260),(930,71939646596776401702412310),(931,14352044320389790793794),(932,1860034478551121945),(933,1787965337157812228),(934,633901471333153050184327233708),(935,1823994134176776196),(936,1842008532686258180),(937,7748447747163028619411),(938,4685909895568966598711),(939,31435871731111196889497625),(940,34155733401264832295256072),(941,14499618272979467206722),(942,3547445),(943,1139531116677685405),(944,1540287703248461831),(946,7674633757517367419025),(948,3350805),(949,62644575392358892821808894919221329924),(950,3350807),(952,626470506182461410585037144232),(953,3514649),(954,3547417),(955,3318043),(956,3547421),(957,3350817),(958,3186983),(960,3252519),(962,3350823),(964,1139532215585407016),(965,3449129),(966,3481897),(967,344406966077662718896232997714567170859128),(968,3547433),(969,1148555359906676799),(970,1819512527466643500),(971,72241841081616431777702022),(972,14794766178158820032578),(974,136901277679641),(975,5192928284428645675588068839227554),(976,163281637924886),(977,5132068668962635871980456785469597),(980,3547447),(981,3350847),(982,188026622558295),(983,571990141716267030),(984,2695489),(986,3547457),(987,3219821),(989,3252549),(991,12064675088394053337134),(993,3023177),(994,3481929),(995,3514697),(996,14942340130748496445506),(997,3318109),(998,14610298737421724516418),(999,756685010740740136),(1000,68915523942520203527618660),(1001,900800198816596040),(1002,1134987379439861884),(1003,1143994578694602878),(1005,207264250781766),(1006,4685909895568966598718),(1008,423386197419933718),(1009,116009349464196),(1010,1080944183911415920),(1011,846777347407683748),(1013,963850593599782998),(1014,716156463525953590),(1016,9335097462319832735945),(1017,3514721),(1018,1035908187637710950),(1019,2941225),(1020,3481959),(1024,684627416702812184),(1025,307042076661112988414421516332),(1027,98964099989529),(1028,1008886589873487968),(1033,3481969),(1034,569509848836932697064733999257),(1035,810728206269186100),(1037,3449209),(1038,71937838568131166416920721),(1042,657604719426961424),(1043,8523251547150365327510),(1045,1116972980930379896),(1047,314470926191642825358326612016),(1048,68009752131199995640766599),(1056,9335137996365679403184),(1057,1026930674324283433),(1061,631422264494694302494345109649),(1062,68915560935102388437680265),(1073,12101681162682389569604),(1078,138554573168781),(1079,1117012568181407864),(1086,6004063715210746853849495322828836),(1092,1121500773102297223),(1097,1139547611097530552),(1098,76473450461726246408888477),(1104,1148557008301383839),(1109,1148557009375518910),(1114,846777347407683732),(1115,711649014467035166),(1125,824258248953725061),(1127,99135754491495030840434713),(1129,40047699464041621140919992578110488745),(1131,170430141227039),(1132,8301958157414907936913),(1133,3800421132488084480022),(1134,1035953269896061033),(1136,77380587539282837779161236),(1138,5192923329041194566386265514852509),(1140,596759340149382546285063635079),(1142,5192923329040936284947636555161756),(1144,633901773527669423098173825172),(1145,572008833883758614),(1146,1148557009174143198),(1148,9408924968812025708689),(1150,1153058409375260841),(1152,8560118009301034123397),(1156,1144046262788145329),(1157,5132011720999380514724000937722004),(1168,136349911810073),(1169,77380144857964065217847501),(1175,631418941572030871145016451222),(1180,70126220762173494038659208),(1181,1148541615004549255),(1192,9445872513899875238061),(1193,12618036865012607426579),(1194,77380587633869427754893516),(1196,77075810226508334890238102),(1197,1139547611097129129),(1198,8486403092793753395252),(1200,8486529178192438960152),(1201,71335183677961894102401192),(1202,596758434119240263244606505128),(1203,8855473082259450224692),(1205,8855464059666629992472),(1206,109961363914781),(1207,828761849185247365),(1208,9335097462319832539309),(1209,10330568524683177787400),(1222,981902380337037398),(1230,544992733677715504),(1236,1540287703248609302),(1248,633894820027031418338370387996),(1249,440756830163169145189180882972),(1251,1144034165945630846),(1258,1540287703718486089),(1259,828761848849604741),(1260,855785096552554646),(1261,6936804533563372576901),(1262,779213455781740692),(1263,1080989268317249641),(1264,3383639),(1265,1148557009375502556),(1266,9335097462319832735908),(1267,3383607),(1268,1071984270166614182),(1269,1720444884228038718),(1270,72544293883936524698296489),(1271,66498963570875804693971084),(1272,188579062997086),(1273,8560320698774472663204),(1274,210015244632119),(1275,1153061709319864540),(1276,3383679),(1277,6936791010669057171596),(1278,125357748363336),(1279,69824827285535),(1280,557130448407167381323044274318),(1281,1148557009912430812),(1282,76471790025011701868167220),(1283,136349710483528),(1284,10268639304),(1285,8053653528),(1286,1026940575633997945),(1287,98966314745908),(1288,3137913),(1289,1148557009375428796),(1290,34155954870293305429254217),(1291,9408979012007419617453),(1292,10268442696),(1293,31133566520765789206003734),(1294,9408668240539762811030),(1295,9408668240540568117398),(1296,1148557009039925468),(1297,9445872508950931742893),(1298,8560329705973257527465),(1299,1153061709319864508),(1300,100065826373686),(1301,210015244501047),(1302,1148557008301686972),(1303,8486529217774857560160),(1304,84122639171612),(1305,626470203544975451130223108244),(1306,9445872513899069612189),(1307,13614192579538177277990),(1308,9445872508951536042172),(1309,1143998427991883828),(1310,262470492037476332793191841836),(1311,77078356138427326098120900),(1312,7932928714643804070023),(1313,846777897163399315),(1314,103366442524819),(1315,7674768858908179153032),(1316,631407152995754114171500994708),(1317,855784545856987271),(1318,9445872513898734067869),(1319,833250047327371304),(1320,6825997952930667626524),(1321,105015844151461),(1322,59546533321462762991394950),(1323,1139548704635600920),(1324,896315842521899142),(1325,60452526669359389095264328),(1326,8781695141206178586793),(1327,125354527137816),(1328,4058752127205888016406),(1329,7010591510958125162646),(1330,1148522920622260386),(1331,120959433859220),(1332,69219120645656843797209236),(1333,1148557009912398008),(1334,1153058409375244457),(1335,8560118005452340666440),(1336,21542936680),(1337,3383655),(1338,1040457421293019305),(1339,9335052421375286984858),(1340,8191340744467146784910),(1341,1121498015665127448),(1342,138548666081304),(1343,170432825581606),(1344,9371954918370892693659),(1345,628941247698974383220349649038),(1346,1044961022799585444),(1347,1139514621251829917),(1348,76774980719650129266786446),(1349,125354526547992),(1350,86871619936280),(1351,38387195238940657773371433),(1352,3449175),(1353,4685936918815998140441),(1354,4685981958111276752969),(1355,6789226077373397647508),(1356,3449161),(1357,1153061709319880926),(1358,572008833883758630),(1359,66498668616648501276983430),(1360,8449437548707872874653),(1361,89464347903039054343880729),(1362,1126024165750956215),(1363,1139514621721690274),(1364,31435539689723368883929156),(1365,1121496924677243037),(1366,3514711),(1367,2810167),(1368,210019539738718),(1369,115461676867485035196833886),(1370,16321605477540953281576964),(1371,9334881264245931221125),(1372,75262642718388286111776792),(1373,69825297047590),(1374,1139534965237235890),(1375,9445818464106941382829),(1376,89464679944432381115809817),(1377,1148555905367113890),(1378,10920981455571303841800),(1379,2292169806059954773563903186337800),(1380,257515709381291302889053274120),(1381,9408839379524156366998),(1382,115457101750651048077934636),(1383,1080990369707925609),(1384,846777897297813668),(1385,571996610207115187458072174742),(1386,1040433780048076967),(1387,99136086609449551411879944),(1388,1121496924677243028),(1389,140204713017569),(1390,99135754459968184181399577),(1391,851279847053607069),(1392,76472970819332340091953300),(1393,75566055071195379098968221),(1394,9408830389920510238877),(1395,1121499673590669445),(1396,7379454324941129851014),(1397,828761849185280148),(1398,138004615635100),(1399,74959046177398833338679416),(1400,1121499673590669476),(1401,1121500773102297238),(1402,9335097462319832473764),(1403,103367843513964111937658905),(1404,56829324605287432133439569433671221335),(1405,1148548761561579679),(1406,139648446742553),(1407,1153061709319880894),(1408,1396220891536605206),(1409,136903023714438),(1410,125354929201182),(1411,1540340482491293783),(1412,6247616059698279057990599152410644),(1413,1044961022799282309),(1414,1396163716931960851),(1415,1148518522441425049),(1416,9408965508355497320607),(1417,89464237222577360865640456),(1418,8117414156583860076691),(1419,7674638263315883761806),(1420,123155906297881),(1421,8892267487367984693388),(1422,9371909852130196578344),(1423,137454121574547),(1424,6567757048903082606739),(1425,100615985537171),(1426,824246153520529555),(1427,1148548761762881695),(1428,1080949675764555804),(1429,4868332964281059952613237246247048),(1430,138548935098465),(1431,7674534665130284777605),(1432,594278926303840326245927731336),(1433,1071983720074371111),(1434,76473745654672370307825840),(1435,8117553784115361456276),(1436,7010478906672111837326),(1437,99136086640974748803276808),(1438,124258908332187),(1439,6494042135699504857224),(1440,7674552683927042113669),(1441,76169374120719644240347284),(1442,42540427859497473290610255070610833456),(1443,1720444883154165815),(1444,123155772080153),(1445,1148531716178305178),(1446,7674638264415529607304),(1447,1720444884228038750),(1448,139650795937950),(1449,1121523316177813670),(1450,963857191877664901),(1451,8117414164280441471121),(1452,9335178530961348853917),(1453,1135012122142802076),(1454,900799093062967305),(1455,9445881521098324426911),(1456,950360688592978068),(1457,60150848751903525773131908),(1458,1144046262788087982),(1459,34156213174255431560249392),(1460,31435871762645741338132488),(1461,8781695141208258961583),(1462,626467786025566765833172058181),(1463,9334881263145278742681),(1464,8523251547150365376687),(1465,8523224525002509721750),(1467,846777897163235461),(1468,626464157218722869561510830228),(1469,68916889231294380517785732),(1470,9445872513900143747260),(1471,8855401035659521876039),(1472,1044962122310688903),(1473,1153061708313157822),(1474,1022420481855627428),(1475,1022418282630906004),(1476,123155503644701),(1477,99135754491495030840434705),(1478,1080989266169765993),(1479,8523224525002509566087),(1480,549700692145365843257385468049),(1481,8449437547608159715461),(1482,1076461478293684399),(1483,9408884439712303276198),(1484,828762948898250902),(1485,314470925933311835585707646984),(1486,111225861386506744800010288),(1487,131951059410985),(1488,8191183131675536384150),(1489,16913301625),(1490,77075810226509984157679766),(1491,8117414159882394960005),(1492,9408965504507206557855),(1493,69824827088918),(1494,1080995314088083621),(1495,8855121781692070961176),(1496,633902378470018916152197423266),(1497,792725353370058887),(1498,1540300897387995167),(1499,9187528014424328405016),(1500,8892375604550803497161),(1501,1071984270167023814),(1502,77078245372382394145038486),(1503,1135017067729715261),(1504,1080973873006977129),(1505,13208332683068834390054),(1506,77380587570812985120686244),(1508,1720444882482872351),(1509,125355601207437),(1510,125356406153316),(1511,15302295673),(1512,8412616116501197168692),(1513,9408979020804250853545),(1514,1153060608666992797),(1515,455617249381100916695742120071),(1516,115461677079162465094197310),(1517,860283745827127432),(1518,207266465112102),(1519,68915524041608742856499348),(1520,564567155771016743521914953876),(1521,2292169806059954773563903186214917),(1522,13577880060690827116592),(1523,76472675504795624666333293),(1524,5132043909859618700460803384049809),(1525,10604380257),(1526,1657386792460812336),(1527,7010555477762455486575),(1528,7932901679850289528979),(1529,9445818456959444689053),(1530,77078171589914098054824056),(1531,77380587498728999716487330),(1532,1026918033095172228),(1533,108313439338637),(1534,76473118411307575621886121),(1535,13208337187766832390185),(1536,10604445793),(1537,76473265944715673285705885),(1538,125358687854678),(1539,9445881522749269713084),(1540,233104988815454),(1541,500916249433740747871160036878566971506754),(1542,1148557009912430780),(1543,6383334645262242160775),(1544,1080994217999245484),(1546,1026932878649893005),(1547,68916889231292180689494173),(1548,136354743689336),(1549,74960337607122626161082516),(1550,1148557009375576286),(1551,77380661434346622716108958),(1552,1148557009375445182),(1553,9298163434072474353694),(1554,77380661380308928101482672),(1555,1720444884026613847),(1556,31435871731112846156963865),(1557,210015244607582),(1558,210015244501051),(1559,2576128491667288936085707345477676),(1560,120960709066900),(1561,99135754491495030974652441),(1562,108312969494662),(1563,99135754568056224505602065),(1564,344404972235646747418931263249730726240406),(1565,8412530531066719535204),(1566,1013429776952729733),(1567,631425591586668718407550746814),(1568,9297974246605583335548),(1569,28455149672),(1570,4464580466589988847624),(1571,828761849185206425),(1572,8523251546600273789063),(1573,990910128676315293),(1574,5030602148861385268364493787955348),(1575,7932955736241568268447),(1576,8276168942867201437864657812996155),(1577,124809335308436),(1578,631425893485965097210247094422),(1579,69824827088921),(1580,66800715437450194964250757),(1581,8892262985418564313228),(1582,995374690807808016),(1583,9408924968811890991249),(1584,76473708490929757775700120),(1585,8892375605650314944687),(1586,1148557009375109293),(1587,1148548762098712766),(1588,207266465431607),(1589,206716307120201),(1590,227053312335894),(1591,210022760964190),(1592,5192923329041010049393837890355357),(1593,8892262976071775912072),(1594,9445872508951535780027),(1595,77078356138419626764943519),(1596,75264044833085625088704680),(1597,16710811672),(1598,633901773896662832675353378978),(1599,12101960436988187844616),(1600,136905304703000),(1601,8412697195593711812805),(1602,170432825581590),(1603,1148557009912316094),(1604,9408965499558397796542),(1605,8855446076609772716231),(1606,123155772538976),(1607,1130504673687797908),(1608,99515802632220),(1609,564557484106178380711255556244),(1610,8892267488467496321164),(1611,126459139039334),(1612,4685981958111478079561),(1613,70126220951332925597876358),(1614,77380661420845722727334094),(1615,12876304794493026664514),(1616,1144052860663341242),(1617,8117490733720443977873),(1618,1153061709319905485),(1619,7674638264415529607308),(1620,8892267488468435869836),(1621,9445881521099196719263),(1622,9445881521099398045855),(1623,631425893781140035533712720034),(1624,8523224525002509770911),(1625,6789217068525882196125),(1626,6493970066010503446663),(1627,68916557090809215412502669),(1628,1144046262788169902),(1629,8412548563055132721192),(1630,12101960372664677203976),(1631,12102005474083973177412),(1632,981897982155882520),(1633,936845489248256133),(1634,631405037375556281070769217698),(1635,9408961004756541432034),(1636,981886983952621719),(1637,727939573918184966781059522583),(1638,62871669684270893469147278),(1639,9335178533710866424028),(1640,9445872513900143747292),(1641,963885232645791878),(1642,1044961018638082117),(1643,1139503075641204841),(1644,1860043277261791305),(1645,71939646596753318401589398),(1646,72846230123373860933148820),(1647,68915560935102388437680260),(1648,7674638263315883761800),(1649,5132068668962635908014202881851551),(1650,120960977502356),(1651,98967321780264),(1652,8892375604550803300525),(1653,933476915841682148304714448951),(1654,1153058409979633848),(1655,1085497268072390820),(1656,227055460081686),(1657,1153058409979617464),(1658,1148554810352246968),(1659,6789108968389319204997),(1660,1062977070912282825),(1661,1121526065091354820),(1662,6457112614357020278920),(1663,450660955346230907172350394502),(1664,6752265023136403062824),(1665,1139547611097505976),(1666,69520245219352135872135336),(1667,1121527164602982497),(1668,1153058409308528824),(1669,633902377326298265033976938658),(1670,314470925933311835585707712529),(1671,227054990180374),(1672,1035925232349929606),(1673,31435871731116695655464968),(1674,1153060608667295932),(1675,8449437547608159789189),(1676,6789226075724600041607),(1677,1071983720276615337),(1678,1540278906014588953),(1679,1067467472507117710),(1680,111225344864159682557190192),(1681,1126026915805282482),(1682,99516138307731),(1683,7464553207369674258477302384558128),(1684,1139547611097522360),(1685,139653010358398),(1686,227059285286982),(1687,1148557009174118590),(1688,1148557009375060127),(1689,1008926177124515936),(1690,77380144857966262831538351),(1691,17614096576439607659686152916426702852),(1692,9445881516150320775343),(1693,42207857218949957399025034942892728470),(1694,9445881505701805940886),(1695,1139536611148849264),(1696,6789163011584847675537),(1697,981889732597473426),(1698,1080990362527146057),(1699,4464580488032411901977),(1700,77380661434355418943291554),(1701,1040457421158686884),(1702,9445818456959444811921),(1703,9335137992517187502225),(1704,45943830283361617287807000),(1705,1396163717401862169),(1706,27649843304),(1707,1085494518957596873),(1708,9408884439714182586569),(1709,8707908164913420738729),(1710,8301967182757513912470),(1711,8449455562006065258644),(1712,9445881521099398504670),(1713,1860034479021023257),(1714,9408852910117267636248),(1715,77380587633858430155210914),(1716,9408663734191356371094),(1717,544759511306613043529272934533),(1718,13909313446075121041416),(1719,9445881514501254799550),(1720,9445881516150522241214),(1721,1441221703773904944),(1722,1153061706366836926),(1723,6789194545579405975685),(1724,92369178075176),(1725,8744788136213368578196),(1726,9445881514501254660255),(1727,9445881516149314142367),(1728,1139548160517439645),(1729,1697904892972556313),(1730,1396185709312139289),(1731,13577312605488242302993),(1732,72846488539946319787458735),(1733,8560068465856640852101),(1734,8523395679382683246727),(1735,1612420065218322502),(1736,9335137996365948010660),(1737,71637304344289428509073540),(1738,113949818828330340369227831),(1739,238052790689814),(1740,9408970018003512787175),(1741,77380661416341023722627262),(1742,1135039063399170237),(1743,1153060608667254963),(1744,71335183677961894706487477),(1745,8449626711987856973988),(1746,71939646596761015184359593),(1747,3800421130838347161622),(1748,72544367756494956485927066),(1749,1720444884026638391),(1750,1540300898059345942),(1751,13577312605488242360361),(1752,1697914241036107814),(1753,887310293809905828),(1754,8892253978219175354504),(1755,824258249356419222),(1756,188031454339094),(1757,8560329705974398263431),(1758,119687567288493311217205314),(1759,1153045214564941905),(1760,77380144848956864486310063),(1761,1153045214429700177),(1762,1031424932129742981),(1763,77078245444448234050519202),(1764,100617462030469),(1765,990907379897245829),(1766,1148550411634647206),(1767,89464348029142593159110664),(1768,77077913403056559163367583),(1769,1071984270166999175),(1770,589329282504680839952236593287),(1771,89464975227449398050234376),(1772,99135754595085519656919108),(1773,1071984270166507591),(1774,6789163013784072274053),(1775,210015244632123),(1776,1153045214564843677),(1777,567031852584698718711627063441),(1778,855785096552554662),(1779,15237506058024617959497),(1780,13577312604388730732585),(1781,1697926885419704361),(1782,89464347812967061796225029),(1783,1860056472676524094),(1784,89464347903039054343864345),(1785,846777897163571353),(1786,28253823080),(1787,4686017987458655248425),(1788,106390158108042179981795401),(1789,69823804974946434722029711),(1790,1661884893657489481),(1791,4685896380920115945497),(1792,572008835561480217),(1793,810742502202318997),(1794,30225949706249592599789572),(1795,1441214007326769193),(1796,15089828501747556081668),(1797,119688342123810798424244268),(1798,188029843783767),(1799,855784546662424726),(1800,4888632711997101698080451721502882),(1801,631425591512845717163984273598),(1802,1819524075560099884),(1803,633900261816956547207403921528),(1804,1860056472676524126),(1805,5132063716900431733985938865586324),(1806,9408979012007419617437),(1807,633901773564567414844750282780),(1808,93695846661227923003334678),(1809,13577312604388730732561),(1810,54406311020664021645164574),(1811,67704494910301063121977368),(1812,6752323575429251383431),(1813,1657391190910001193),(1814,8560329705973257527431),(1815,9297992278594801811480),(1816,77078355872688551347273756),(1817,824258248752439446),(1818,1387137825308483604),(1819,59847953106111429574983815),(1820,1148550411634647238),(1821,76472970373431441928667166),(1822,9335137994714801275044),(1823,77078356084381381655658592),(1824,1035923583082487951),(1825,104465954168995),(1826,1540278906014588947),(1827,99135754523020228232028167),(1828,77380587593330983257538729),(1829,84628017435285879810891796),(1830,1085497268072390852),(1831,1396163717401862163),(1832,556753465871342752221904209435695251767302),(1833,626467786025566774630070681732),(1834,9297875169613139968124),(1835,1540314092601532489),(1836,981897982156111924),(1837,7010591510957722427527),(1838,54709649410832983379918876),(1839,67706782689426603701436470),(1840,77078356079875580388155540),(1841,981897982156128310),(1842,348491185451040395035776735152832654835728),(1843,1135026966690889852),(1844,1035947774888738918),(1845,77078356079875580388155545),(1846,101167217795220),(1848,111225344864159681416372293),(1849,9445881516150320652447),(1850,631425893485965129097560735903),(1851,1148522919883980959),(1852,453140764507470868012605882392),(1853,59243416400319521383055493),(1854,1819512527668027438),(1855,9335137994714465509540),(1856,9445881514501053210783),(1857,5132068672287477190466748827205777),(1858,1139511872942481555),(1859,631425893375307183753488752797),(1860,7464560636521141041260732609265744),(1861,1040457421158785193),(1862,83572547641368),(1863,9408843892471176093750),(1864,6494042131301458346120),(1865,77078356052833640853528729),(1866,1085469776657326242),(1867,6420241645857945133211),(1868,626464157218677831915835392145),(1869,77077322791938689929117726),(1870,1031427681043259561),(1871,860288145685758111),(1872,999886538518151231),(1873,76470756885714495001133084),(1874,59848285192545700758487175),(1875,139648446742625),(1876,981897982155915292),(1877,77380587552798587014054061),(1878,125354795368545),(1879,77380587633858429484122274),(1880,6678405983748827086872),(1881,12102005421855090442248),(1882,9408848406517640323168),(1883,8523224525001905586323),(1884,1022608598670481767612419940439),(1885,1040432131384615062),(1886,136349911810145),(1887,9445818456959444811983),(1888,6789163014883583885447),(1889,55617081744409742328144007),(1890,8264965591174996852832),(1891,8818584112558756847766),(1893,626455392838612595821153370271),(1894,6789226074075533926550),(1895,5131922579947303091869184766943368),(1896,76775645023141753464930473),(1897,8302039248048468779060),(1898,72846525433434467273851046),(1899,9335137992517187502287),(1900,549700692219197857197899096214),(1901,13577375657532561621039),(1902,6789226070776596316262),(1903,111225344837124887364870181),(1904,9150409306713055330424),(1905,616563963369094323334083297414),(1906,103371643980143588660666420),(1907,860257354125074454),(1908,75566202455965444049256580),(1909,4706048928651060985213798170566822),(1910,9335097462319832473769),(1911,9150301217023463555192),(1912,8892375605650314879142),(1913,9150598491985956544632),(1914,9150598490336890331256),(1915,126458870415385),(1916,9150598493085333971064),(1917,9335137992517053178015),(1918,633901773896658352168423375068),(1919,77078356133923176916418719),(1920,9408956492908697215096),(1921,9335178533710396661980),(1923,9335119980315284979874),(1924,9445881514501053227183),(1925,9408961000907847622825),(1926,55617266207344130883035289),(1927,115460976102903057294024766),(1928,8892371085555194519721),(1929,6936804533563708219540),(1930,6789217066326523355284),(1931,1002799137054100239357063610372),(1932,1026919682631049351),(1933,5050894465311299326956853083291785),(1934,1013431426018943123),(1935,9371774752393350267028),(1936,74962182511230070920511590),(1937,1148555357825917087),(1938,98966650126361),(1939,9335137994713458876569),(1940,9408979015306290381007),(1941,9335137995816191828137),(1942,596757225156504618829234905250),(1943,72541784865505680842326128),(1944,7464501208145847891185961022586928),(1945,108203546837467422882717769),(1946,136349106503705),(1947,74959267587872811111186552),(1948,616563963369094323335022846086),(1949,77077802650506481966006431),(1950,636378257774015576790543966358),(1951,77682892871240829436764310),(1952,76171182140351089174880404),(1953,6752310067929776644246),(1954,8560226109437797523465),(1955,6789226075724599992467),(1956,8117553768172308562060),(1957,108203546837467972772749385),(1958,1153058409308151977),(1959,5132068674705365723200650558799992),(1960,5192923328738667914012543730032788),(1961,589329282504815960586917822598),(1962,9445881522747994398879),(1963,77380587633858429014261917),(1964,4888635188480499354405059534512278),(1965,77380439942792452984569952),(1966,4848067889464883355353859535077400),(1967,963883583378350223),(1969,345768261881392586779151757732700050604129),(1970,1153061709319626942),(1972,1121523316176773159),(1973,70125335395027397794472072),(1974,1085494517682479270),(1975,8892235963271715479697),(1976,851279296895164548),(1977,6862963503626974257287),(1978,626473226597592430477972045996),(1979,8412724196295184293984),(1980,1035953272043544681),(1981,9372026945722454581353),(1982,631419546256495266526410383522),(1983,8412471985919958523928),(1984,8855247895680609230900),(1985,8855473075661977755750),(1986,981897982156275784),(1987,1153060608063275196),(1988,8191210140077751648279),(1989,77380587593332631719747760),(1990,77380587593326032367927453),(1991,5192923329041046992433677113680034),(1992,9408699760789754757279),(1993,8892267488468435869832),(1994,23112682195911747859280424135042123503594980499613),(1995,9445818463007429484711),(1996,633898146676459638312786477231),(1997,77078356138405333248000157),(1998,5132066193987849699867178853974040),(1999,810742502202318983),(2000,123157382332441),(2001,1139540462795194525),(2002,38387195238940657974698025),(2003,68627683403847412336899551091870908471),(2004,626473528865958842727098843298),(2005,109961632350233),(2006,139648178307169),(2007,633902378470208066786254225570),(2008,69822255308817260636004502),(2009,17613609734229285804599059595764219908),(2010,77380587539282836839481501),(2011,9408843892472384053320),(2012,616563356175674532110252384280),(2013,631425893781153566672284803229),(2014,77077507507122496574054502),(2015,77380587633869427754893521),(2016,8523220018653901873302),(2017,42207857218949957398989018792338055342),(2018,77380587539285585618550941),(2019,98966515908633),(2020,9408884439714383716527),(2021,136349106503777),(2022,111225861422538290866479152),(2023,42540468506039465743199196474737180831),(2024,100065759469622),(2025,7379386760500889067592),(2026,100066027552793),(2027,125354795368473),(2028,123155906297885),(2029,594257162724064806676216750104),(2030,1080990361453142057),(2031,92369446043673),(2032,139653010145305),(2033,70125372315538792245166215),(2034,1121498023382663192),(2035,77078171661973341225738360),(2036,1130507972356915350),(2037,5192928284428313593659592614863005),(2038,1139540463332327612),(2039,76473708499944103117520993),(2040,631425893485978639896442847391),(2041,136354475212825),(2042,5192928284427944672288918715408546),(2043,136349643374689),(2044,8191340761509711290518),(2045,10470228065),(2046,85772108308504),(2047,9187519006128850985095),(2048,42540468493656437207782447438632296568),(2049,1148554809681158351),(2050,9445746397716005118097),(2051,42041724001872240101597365494011297928),(2052,1026930677478531177),(2053,8486511172590022500448),(2054,1080956277666685031),(2055,8855446054064213532768),(2056,65894058146376852752597022),(2057,1085495069048594558),(2058,68915560881050945565171817),(2059,124809201172684),(2060,628946084324734182053226406057),(2061,1080990366486700137),(2062,8855473093254163800136),(2063,136354743648309),(2064,136354744139896),(2065,13489864801),(2066,109959216627784),(2067,125359358738485),(2069,76473745654668521815572648),(2070,131956697071669),(2071,131949449314400),(2072,136904499298400),(2073,125352379449440),(2074,136350046027801),(2075,125352379416629),(2078,55314997791391183054864436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739457,get4 s2739457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aa25bac07b1c6d 0xec5d34bc78cc6 0x17dc1e58a851ca6 0x247a609c5910a8a) (w 0x25444fb4e538d7e 0xf2c49249518da2 0x1af435f8bcf140a 0x39be2a2888a940b)) (q (w 0x3b2636485eb1409 0x3c160f281e30651 0x3b227b0d02d1261 0x2dd2764c6c90bde) (w 0x217a5bac23307da 0x1afc434465b8cb6 0x40a6117826e9ecf 0x40b618d81d51ecd))) (q (q (w 0x40e639a87271349 0x249281dc6bf0635 0x3b24673503f89e2 0x2e346f48f609d93) (w 0x163c31f864308f2 0x2acc194854b15a6 0x1bec31586af0d62 0x20644fc8d151f0e)) (q (w 0x2b4e29b881f1026 0xa0c30e8b810181 0x1ac435a86fd0f46 0x8cc5ba80ad0652) (w 0x64c39a8109102e 0x2c941bc809d15a6 0x3ec4423888f04ce 0x38940e881c70a6e)))) (q (q (q (w 0x3c1481d89291162 0x40b436f8111022e 0x1b1c1a585ab1d92 0x3c147d84ad38636) (w 0x25c084819296eb 0x3ec627888969ec3 0x1c481d903f1251 0x1dd48168ad302a6)) (q (w 0x16ac18d8ec91046 0x66461e80c295a7 0x2b4c673502d82ca 0x2b4e18d8e530636) (w 0x159481dc0b10361 0x16442fb8a84a07f 0x6c423380c8a083 0xf3c2d350438162))) (q (q (w 0x41044cb50458c82 0x3d9a823c1e903e6 0xb3a18dc31b15a6 0x16ac19b8f3f1dba) (w 0x1645124ad38452 0x83276ec6031e72 0x3ce612a89010512 0x4126297854110dd)) (q (w 0x3a7a825c29d04dd 0x2c644738ec51b16 0x1ad419281d110a6 0x29ac27b82cf1dba) (w 0x26844738603066e 0xc6c11484cd03aa 0x41360ea8940859f 0x1ccc7a642cf859e))))) (q (q (q (q (w 0x28947e08b64a09f 0x1bec7c386b10b82 0x12744aa50518452 0x34ec2c786ad0b22) (w 0xb1c65350539142 0x71c4528a87013e 0x21648298ef9093a 0x407a829d05103a2)) (q (w 0x23b480f50558bf2 0x13347c784f11f2a 0x413c499853711f6 0x14dc47d905291db) (w 0xcfa829d04f1142 0x424490433f8452 0x16444aa83d10996 0x3b8419f86ad0d66))) (q (q (w 0x23b42789053027a 0x23b68278537099a 0x23b2829c4810cfd 0x24cc0dd88c520aa) (w 0x242c19f48eda09e 0x415e114800b0212 0x161435a872d1f85 0x3a7c5c8832d207e)) (q (w 0x415c4158c0f00f2 0x14dc47d8229164a 0x24847e1c7350e52 0x413c0e88859099a) (w 0x19d41fc85c4a0af 0x19242c684210e5a 0x20435685910dfa 0x4f4770833f1b16)))) (q (q (q (w 0x13c40e8885920ae 0x1ca429b8229099a 0x407a6c5d04f0e6a 0x13347e1837b1da2) (w 0x1ca427881d110b2 0x413c6c589330e6a 0x1cb454389209f87 0x3f0c77080810b1a)) (q (w 0x23ec6c581d110b2 0x413c82a4d8ba09e 0x1bf401c85de9f87 0x14dc08484b90326) (w 0x24cc7e18d8aa0af 0x413c4769035209e 0x362e279894891db 0xb3e18d82cf11da))) (q (q (w 0x23b629785411d51 0x3f0e2a281d51135 0x3e82732c8e71cc9 0x80458550598d7e) (w 0x205c495905b8b22 0x417609e81370d7a 0x289282cd059059d 0x24e21dec3bd0772)) (q (w 0xef418f8e9f03f2 0x346a82fc13d026e 0x3e544475019a032 0x1cd47c784f1038e) (w 0x132a7cac53711a2 0x13fc0d4844b0302 0x27a46cf8a25055a 0x3a7c7e086b50d6e)))))) (q (q (q (q (q (w 0x14dc1148379150e 0x23448288fc70303 0x34ea27fc8a10a6e 0x211c39684ff0b0a) (w 0x3b44278804f03a2 0x16444508f9520ba 0x2f3c68d8a7508de 0x1afc79286bf099a)) (q (w 0xb4c2538bc689ff 0xb3a2c2c7351f1a 0x13fe82c831b09fe 0x1e527cac0972059) (w 0x2f3a3cac36306d2 0xb3c27f831b0bf2 0xf04240843e89ff 0x155c283443f8c5e))) (q (q (w 0x107c3179052a05b 0x11041eb462f984e 0x1ca42b3879ea0a3 0x57c283479f8da2) (w 0x1f2c3e48c2f0a52 0x1a1473e84810eee 0xeb437e862b1db6 0x1b7c1af836506c2)) (q (w 0xb3c27f8e5282bf 0xd8609e8fc0859f 0x349a1b2c0791c6d 0x3d9a1d6c35f075a) (w 0x20440044ff859e 0x417c09e81371076 0x70c192886103ae 0x2b4c43a8edd0d6a)))) (q (q (q (w 0x3f947a6904f09ee 0x8a427f88810c06 0xc6c167886b10ca 0x195c4b942cf899a) (w 0x27e41ef83171c9e 0x20646c187a90eea 0xc3406e8c6b1046 0x1614423431b8236)) (q (w 0x23440e381d1111e 0x75449485370bfe 0x1afc1c5831b1262 0x1e7a27fc23b0b56) (w 0x24a445885078a6e 0x24dc46881d50376 0x24a227fc4ff0d7e 0x14a649281d509e2))) (q (q (w 0x13fe16784ff0d7e 0x1afc4828e4b0a51 0x13fc76488230eea 0x2c5227fc2cf0b56) (w 0x180c82a458581ee 0x2de407b882a8caf 0x416c2e282250456 0x193c1ec85911dda)) (q (w 0x1b1438384d5135a 0x231427988fb0a6e 0x20e432b84f3114a 0xe2c3d387a9155a) (w 0x13fc64281bb038e 0x1d1232bc2cf0236 0x1c1c819864f0b22 0x268441c86030d8a))))) (q (q (q (q (w 0x32140ea838b0f52 0x46c67847458236 0x13fc32b87448eef 0x1e7c4e84657859e) (w 0x13cc3a2c8fb118a 0x3eea3e5c1bb0a6e 0x239c45e89a50a8a 0x71c0ea889b1342)) (q (w 0x13fc32b87cb0376 0x26946dc8c868caf 0x25ce27889808f97 0x195e27f8657100d) (w 0x1e9c3b98e4b12e5 0x235c3a247739232 0x46c3b98537190a 0xe043e547739fe6))) (q (q (w 0x279c4f08d53190a 0x25da3e5c11b0ede 0x1f2c725880789ee 0x1dcc27981d51222) (w 0x13fe27f8657059e 0x17b4202800b16d9 0x17041ec846f07f2 0x17d48158b53205e)) (q (w 0x195e1fe89970b22 0x22023b9cb471109 0x13fc3e5c8690d7e 0xd7c1b3865a92e7) (w 0x2c1e5838b528cb7 0x20cc54886c510ee 0x20e43d48a7f041e 0x25cc2798875168e)))) (q (q (q (w 0x2c5616784ff10d2 0x2db66428ccb14fd 0x12fc37d834f1a45 0x2bd46a58f7d0986) (w 0x7a436288770b22 0x1c9432d886505de 0x3d5a32dc6030da2 0x3d547fe8c878a8a)) (q (w 0x1e6c4f388d710c2 0x3e72665c6d110ca 0x332c32d86c5176e 0x22143928869061a) (w 0xb3c2798875162a 0xf5a167c4ff12e6 0x110423284ab187a 0x196e33785c689ff))) (q (q (w 0x8a41128f8d1121 0x1ab4787497383c6 0x95c02785c4962b 0x163c76b86990d16) (w 0x3a54420468b8bfe 0x19841fc8c83002a 0x1b4c2e085c30996 0x14dc35686af0daa)) (q (w 0x11a42e346998bfe 0x110427f8ad51906 0x13fe478858f06f2 0x3b5c3458f1907f1) (w 0x1a2e2ff858f1daa 0x1abc36984ff0995 0x23c47df83710d5a 0x225c27fc5370b1e))))))) (q (q (q (q (q (q (w 0x5c1fc4bb789e2 0x22441bd8ed09997 0x416c770818086f7 0x252446288fb0bf2) (w 0xcfc02c8d3a9a4f 0x34ee2fc859114ea 0x332a693c6bf1a4d 0xf3c2e185c108de)) (q (w 0x1b5436984cb15aa 0x332e2fc85910d5e 0x13c449e8d3b1171 0x102c6694bb7976e) (w 0x3d6462986a9027a 0xde463182c90cc6 0x17fc7c78c711f1a 0x2682205c5450452))) (q (q (w 0x31bc57c4cd38d7e 0x27e455886ad0d62 0x1afc4d64ab193c2 0x13c466586fa95f3) (w 0x14dc2c88eab06f6 0x383453a437b8bf2 0x332c69386fa9aa7 0x14dc2c88eab07fa)) (q (w 0x1b1457c837b0bf2 0xb3c071870101ce 0x13c46654d27899a 0x137c0c04db98a6e) (w 0x24f446f88b914ea 0xdec6938bb70bf2 0x36e437d870101ce 0x13342fc85911d56)))) (q (q (q (w 0x14dc3628af909e2 0x60662b82cf01c6 0x1a621bdc6bf1149 0x102c731469989e2) (w 0x3bec345855f085a 0x1bdc31e86fb06f2 0x133458285370d32 0xdec44a84f10376)) (q (w 0x38c29b818112e6 0x60666982cf01ce 0x3d42345c0e706f5 0x250c47588bf1962) (w 0x14dc77e86b10d8a 0x3f14133878e8d33 0x1afc4a488fb118a 0x14dc071868b0d32))) (q (q (w 0x132a345c55b0a96 0x25ce35786d31906 0x163c6cf869713d1 0x3e3411786631962) (w 0x1afc4a488fb118a 0x152c2ad868b06f6 0x14dc1a582cf01ce 0x20640a58cf08d17)) (q (w 0x39c2d588a51d92 0x2dd40888cf08d2f 0x30e257cc379120e 0x1b140ce894311d6) (w 0x25cc37684cb089a 0xde427886af0d62 0x25ce2b2853711e2 0x53461681f30529))))) (q (q (q (q (w 0x134c4a389430232 0x2554229819d16ea 0x16ac57c89730dee 0x27e461589e1171a) (w 0x38c29b88f106f2 0xb040f98df08233 0x22bc46188bf1172 0x13c434b86990232)) (q (w 0x208c3c88819171a 0x315c2d580e31d92 0x6c1db4119a03e 0xf541e7842d002e) (w 0x40d429b878e829b 0x252447d8fc504ce 0x46634b81190d7e 0x6c14ac3bb0995))) (q (q (w 0x10b400b80111906 0x1ad409e8f528d2f 0x99c6588b751df6 0x40d434cc663045e) (w 0x252447d8f8d09e2 0xdec29b84cd0d7e 0x39c1a5868b0232 0x411c1234119859e)) (q (w 0x403c160850302a2 0x1a2e48889a1133e 0x1e4434581d11cc9 0x26847648c571046) (w 0x13340c081191282 0x46616780e70b56 0x3ce20c0c2291d71 0x75408c468b8592)))) (q (q (q (w 0x1e3e1178fb48233 0x1bec088837916e9 0x6024b9cab119e2 0xf0469b4af98bfe) (w 0x177a1e0c409080e 0x29c5ac8b0587ae 0x2de482b84b90326 0x160c69d4b59950e)) (q (w 0x13c438084cd203e 0x1cfc35f8949206a 0x170a5bac1190e02 0x1ad44f4813d0f2e) (w 0x1e5e1178cb11742 0x2dc119813d00b9 0x5341db809307e6 0x161426580a3013a))) (q (q (w 0x2de435786d30326 0xeda02ec7a3150e 0xb9409e84cb07aa 0x1746588ba10d6e) (w 0x18743cb8b5880bb 0x28e2c1805d80ba 0x14dc07184cd206a 0x13c407388a511f6)) (q (w 0x2dd41a586bf1292 0xb3c08c87010e7e 0x2dc39a8cd2816f 0x15ec28140b78232) (w 0x2dd626685028233 0x140a05bc1d5016d 0x2dc7e34bb787fa 0x13fe69d84fe9873)))))) (q (q (q (q (q (w 0x132c0ce86b71f81 0x2d6437b844b08a6 0x152c7698d531562 0x31ac40c89e109fe) (w 0x133411484f1124a 0x24c429b88d10e02 0x25cc1078aa289ff 0x208c40c854b0f22)) (q (w 0x3e0402e89250582 0xd2c27889051d92 0x16ac266893109fe 0x247c46882cf01c6) (w 0x14dc4998c571162 0x1a6202ecc39016e 0x3e3420584f10696 0x133429b8c3900ba))) (q (q (w 0x247c46882cf01c6 0x3e8405b8c571162 0x1e481e405d816e 0x2bc3968b911986) (w 0x7442c68847058e 0x34ec5ac826711a2 0x38c46884f10a6e 0x22c438084cd0b06)) (q (w 0x102e0e3888f18ae 0x102c1a584f10145 0x1cfc29b81c7111e 0x1c0416780e3099a) (w 0x315c458891f11a2 0x2812051c05d016e 0x19e42d584cd176e 0x24cc02e80a30e6a)))) (q (q (q (w 0x12cc571405d816e 0x3472051c5450da6 0x27c437866f1bb6 0x2de416380af018e) (w 0x407c2c885f91dda 0x28c77a854511f6 0x2ab428088c50a96 0x32143d488390f4e)) (q (w 0x46c0e88859114a 0x216474c82251342 0x20e428088c503a2 0x151408d8c850f52) (w 0x2ab426988fb114a 0x36b408d8c850f4e 0x1afc64287a7155a 0x8547d940b78236))) (q (q (w 0x1e341768151047e 0x321416087a50f5e 0x1afc4df89c91232 0x37408d80e3016e) (w 0x39407480e7061a 0x2394112868a816f 0x17fc39a88951f1a 0x8fe08d8dac842b)) (q (w 0x268410a8771203d 0x32143d38aad047e 0x1afc47d88a50a8a 0x2de08d80e7016e) (w 0x31ac10acd631031 0x102e49885290716 0x24a429b8db91e05 0x3bb43d38aad047e))))) (q (q (q (q (w 0x17fc5e783130b22 0x13fe1c5811b099a 0x102c27f82151d91 0xd1c05b89330716) (w 0xc3416780e30b56 0x2b4c47e405d80ba 0x164481b40b78c06 0x250405b84f71dba)) (q (w 0x13340ea84f30d8e 0x2c581421580ba 0x2cd4629846507ae 0xb24778863d0c6e) (w 0x102e2fa9026868f 0x239c3638319206d 0x3a6436587968633 0x13340e8831910a6))) (q (q (w 0x39c44d854511ce 0x152c27b80e309e6 0x134c279840b0e02 0x27842798501117a) (w 0x7cc32b431993f2 0x17b45608247041e 0x4092205c9110d8e 0xb3a27fc40b09ee)) (q (w 0x54427f414b8296 0x52c18c87870f82 0x25044cf89110582 0x1b1c16784cd09e6) (w 0x40da0a5c21500ba 0x174363814b2056 0x2d4a0a5c1d5042a 0xf04203899707b2)))) (q (q (q (w 0x19ec38342159336 0x85433e87068633 0x8562ac85570632 0x39f47b085851e2d) (w 0x85218cc99b06be 0x89418c87af02a2 0x7444298e990526 0x37407280e901c6)) (q (w 0x226c2a288e7061a 0x22f43d287c501ce 0x1ea441c84d3176a 0xe2c64287a7155a) (w 0x102a072c8070236 0xb043d2878d0f8a 0x13344888071190a 0x1740a580e50236))) (q (q (w 0x13cc4cf8807059e 0x52c08d860100ba 0x31c4112834681cb 0x198c27b85fb11ca) (w 0xd0c39885451f1a 0x34a444d88e702a3 0x38c072860109e6 0xc3416780e700ba)) (q (w 0x233a072c14b0236 0x1e7402e414b8bda 0x2284443405d81ca 0x1d12072c8a91136) (w 0x27c58242158d7e 0x15140c98f611d06 0x39607288908633 0x8521a3c79f110d)))))))) (q (q (q (q (q (q (q (w 0xdec66985450376 0x85616780e700ba 0xdee3688f55190d 0x15144a88faf190d) (w 0x13345db43c18da2 0x2bc1d082ae8817 0x3a643368225058e 0x14a6335814c89ff)) (q (w 0x132a32bccb11d31 0x75410a43c7878e 0x8542798fe0842b 0x544694467b80ba) (w 0x226c47383c082a3 0x6f60de88868cfb 0x13cc07381d50cf9 0x239c1bd467d8e4a))) (q (q (w 0x15d4312468b9136 0x1c940ea868a8d33 0x226a345c0e709e6 0x10942bc41bd837a) (w 0x5477145798842 0x19b41a18c8715aa 0x16442fa8d070d9e 0x1bec1b8895109ee)) (q (w 0x1d1636887250a8a 0x25542fd901302a1 0xe8c58c85790e8a 0x6f42a286fb06e2) (w 0x1b44392867d0d16 0x38c26684f30cf6 0x85416780e700ba 0x15d42a08e5881cf)))) (q (q (q (w 0x35846568d670ada 0x1b4446887271156 0x23442838fa0837b 0x3c94073805d126e) (w 0xcc061405d81ce 0x8561eb80398072 0xeac381861f0d01 0x200a1b8c38d070a)) (q (w 0x1e045b6461f84ea 0x1d9c075467b84ca 0x382a075c3510e86 0x120434286830c66) (w 0x3aa15dc7cd0576 0x1743e54633803e 0x217c28d86568cfb 0x73c6fc88611076))) (q (q (w 0x1fbc0e186b503ae 0x3f9405b81811dba 0xff443284cd0c06 0x60618684f310ea) (w 0x18c26b80470eb1 0x2ad426943df87be 0x17b40138be28caf 0x27841ef86568d17)) (q (w 0xb0434581c30aa2 0x36bc7dc8a8a87bf 0x17b424183df101e 0x21d40c0886710fe) (w 0xc3443f80e309e6 0xb3c33e888510d2 0x279c7d3418180ba 0x21da1efc38b0aa2))))) (q (q (q (q (w 0x7c7b184090bc2 0x1f040e780eb004e 0x47c067886107be 0x180c30081110242) (w 0x21d42418885099a 0x7e435887f09e6 0x48406781cf01d5 0x219c16086010d16)) (q (w 0x13cc43a8885003e 0xb3c0c0886b10fe 0x1b1c505867d00ba 0x2a2a00fc05d0cfa) (w 0x174434895b2056 0x3ff2013c67d003e 0x7c01380eb82a2 0x19f4279887510ca))) (q (q (w 0x7e02e82cf01c6 0x3ff2013c54509fd 0x54639288650782 0x9ac4aa85790745) (w 0x15141bd8c870e8a 0x13347fe87250da2 0x13cc43a815110ca 0x3ac02e867d003e)) (q (w 0x13cc43a815110ca 0x7c33e82cf01c6 0x13d466940eb80ba 0x49c75b415181d6) (w 0xe6c7f44181866a 0xb3e47886fb1f6a 0x171c0b284730aed 0x37ec54181a90362)))) (q (q (q (w 0xb3c1bc8a871d3e 0x140445c42cf9216 0xfcc0a643a3930a 0x1b4c58a8bd90c3a) (w 0x24a427a80ea8783 0x2d4416b415182a2 0xf7e05680c285af 0x5422f0cfc104dd)) (q (w 0x3c1a0a8c0eb09f6 0xb8c50086fd1bf6 0xb8e2c8832d1fd2 0x19f607f854511e1) (w 0x190c35886d50bc1 0x225a2f0c6ff0df6 0x146c6fc868b89f2 0x222c443812d0bc2))) (q (q (w 0x2ac40f1878e8e8b 0x15443a285450df6 0x23b433286a28e8b 0x1d9e4f186370c16) (w 0x1dc631b85f312c9 0x1e0642a848512f5 0x410c0d48a810361 0x5bc1ae478f815e)) (q (w 0x132626485a682df 0x235a1ccc3991afd 0x1b44c0479793ce 0x12cc35c406d90b2) (w 0x7940f3842d0f3b 0x18fc13f86a68f3f 0x72443c47cb88ce 0x46c43047ef913e)))))) (q (q (q (q (q (w 0x199434c4895823e 0x1b441d08d668d33 0x83c0888a1a9157 0x2c4a193c325064e) (w 0x5323fbcbc30fee 0x23966688e490da6 0x130c0a686d319a1 0x18dc6838cfb0cc2)) (q (w 0x256e1ee8da691e3 0x25524b2c4fb10cd 0x38c58445798af2 0x11cc35349558996) (w 0x132a4b9c4911dae 0x2a6a500c5a71c06 0x1f2e3328d490f96 0x24da502c55d1ac1))) (q (q (w 0x2a0629b89e30d7e 0x265a558c2171785 0x2b4e4d08ab58d7a 0x214a582c5751ce5) (w 0xafc3538b09892a 0x1af44d84b138562 0x2d6635e88ea966b 0x14ae36f86bd0a55)) (q (w 0x278c70f81c71109 0x24a25b6c53709ea 0x15046994bb78d7e 0x37041374bd98a5e) (w 0x1ab436a8eed1d2a 0x21c25f1c60b0c6e 0x2dea61cc879082a 0x14640b6800d01f2)))) (q (q (q (w 0x32947f88a0d0966 0x288c5fb826b049e 0x2cd20b6cb350a6e 0xb240b684a10cce) (w 0x5b629b8a2317ee 0x128659a85631dad 0x1282506c3fb08ed 0x30540c644a18a6e)) (q (w 0x2f8c4724b7b8996 0x1d5e10b8756982b 0x19bc11883f30b8d 0x320e6a2901c98e3) (w 0x43a669c6bd1355 0x15145a44cf181a6 0x12bc3568da09a4f 0x18dc6688d031472))) (q (q (w 0x104412344af8c0e 0x10b41dd4b9f973e 0x25fc2eb897a885b 0x175448a4d379fba) (w 0x34de69b8917121a 0x2fda69dc5631e51 0x17746144d459446 0x35fc5828f909aa7)) (q (w 0x369e2ba8fbc9b43 0x14bc63e83991cd1 0x24b46d38e751ce6 0xe6665286d111de) (w 0x99c63ec2cb1999 0x205e03b88169b4f 0x3ab25efc10517bd 0x1af44cb892b049e))))) (q (q (q (q (w 0x2c147e74db98d7e 0xf926bfc6d11afe 0x16b414b845f0f7e 0x48438583110b76) (w 0xf962a88dad0716 0x21da012c0250cad 0xf9222fc1d509f2 0x16b64f389e113f2)) (q (w 0x16ee063828b1999 0x20fc41d87ed0361 0x1c2e2358467092a 0x1efe5e283010995) (w 0x278c49b81cf1c3d 0x37060e7888c93cf 0x376e35f8905049e 0x7544348cd9141d))) (q (q (w 0x24b42ed86c91032 0x279c2a88a390ee2 0x3512705cddb0d7e 0x222c42f87ed1b6e) (w 0x7540e78891110e 0x20644fc85011456 0x3e6270fc5510d92 0x335c1288d450cc2)) (q (w 0xf540a68e1f0b92 0x382c12787bf0796 0x1abc36986bf13ce 0x18dc6688a390d5a) (w 0x23b46bf888693cf 0x73c454888f1cde 0x16ea705c5450386 0x2a9c05c84950596)))) (q (q (q (w 0x39bc476888718ba 0x70c0e781d7111e 0x16ee2a085450dbe 0x2c41028da704dd) (w 0x221c62e84c9092a 0x75c4478e6f11da 0x1ab435881c3039e 0x1afc2dd8b7d18ea)) (q (w 0x1b7c4f385450a82 0x3f622ddcdb90c6e 0x226c5db88e71afe 0x19e471f854517b2) (w 0x9ba4f3c5bb1b72 0x32a44294d7f8596 0x72c0e383810e16 0x22f45898d73075e))) (q (q (w 0x20643da89f90a02 0x19a42f786c91046 0xf2c1ea814d12ee 0x2a9c3df889b17f6) (w 0x1afc494824f1446 0x18dc66886af0da6 0x269448888e71b72 0x2c4e1af85bb13ce)) (q (w 0x17bc350848d12ed 0x12546d34e1f8b92 0x22f405c81cb10a6 0x226c5db8aa7036e) (w 0x2c4c2a2854117b2 0x387a589c5bb11ce 0x369e488900b0cc2 0x72c429849518f9))))))) (q (q (q (q (q (q (w 0x27e428088bd0172 0x814364826f1032 0x369c35f89290992 0x15142a08bd91136) (w 0x31d451c86ad0d62 0x279c4d28b1316fa 0x36e431b85bb11ce 0x217c0e6883a8b77)) (q (w 0x279e35f8930839b 0x1f6a51cc2c119a5 0x24544868b1387ba 0x22bc433837b09f2) (w 0x31d6466891d111a 0x227c27c8ab1112d 0x217c1378f551cba 0x227445488871116))) (q (q (w 0x2f3c127837506de 0x2e34364881914e6 0x15f43158e8898fb 0x31d44fb88ab0a96) (w 0x233448b891d115e 0x7540e181cf18fa 0x2e34364881f1026 0xe047b248ab8b76)) (q (w 0x22a445182c1075e 0x15140e788ed111a 0x1b2441187b51156 0x22ae1af85bb171a) (w 0x31d6446824f19cd 0x224442f8bdf110d 0x35cc63ecbcf049e 0x73c6ed8cd30582)))) (q (q (q (w 0xd7c45581d50386 0x2e3436488230f6a 0x1af448948ab8b76 0x21fc33e88a299a7) (w 0x22a433e888499cf 0x2c423c8d1e8cfb 0x23b46f48649110e 0x18ac227854518ba)) (q (w 0x19f43688a270df6 0x70c0e781d719ce 0x207c40986df03aa 0x19f66698b8d0d92) (w 0x20644fc8a2b18f9 0x70c0ea85510d92 0x13e442f4c7d839e 0x146c2a28df9112e))) (q (q (w 0x22ac63e867c99cf 0xb5233ec5bb171a 0x8bc16748ab84fe 0x2e363388e80859f) (w 0x85c5304c7d954e 0x228c12789e694c3 0x17024f3c5bb039e 0x33644924d1f8546)) (q (w 0x223c1bd84f9125a 0x1afc49b88b111a2 0xdee2f586c91032 0x4ac50083d50fad) (w 0x2bc0d886ad0d5e 0xde47da80ef0dee 0x2324454885d0a8a 0x193c31587211206))))) (q (q (q (q (w 0x152c2be8daf0d0a 0x75c0e781c306f6 0xebc1c0881f1026 0x17ac36488230f6a) (w 0x7547b3835f0582 0x9942418ede86f7 0x2c34010874b00ea 0x85c6eb87610482)) (q (w 0xa4c7aa8383113e 0x222c443826f1cba 0xdd41b788a910be 0x73c0e1837b049e) (w 0x1ea40ea835103ae 0xebc40c89e10f22 0x2fb41af88230f6a 0xb04364881f1026))) (q (q (w 0xb3c4b340218bd6 0x4b427c89251a42 0x247c5188a870a8a 0x1afc45888d1111e) (w 0x1c0440f8813099a 0x1ed433e80211ae6 0xb042f586c91046 0xd7c0e181cf18ea)) (q (w 0x227a03ac9e70b76 0xb740968fc11c32 0x222c4438891154e 0x154440c8075049e) (w 0x1ed433e80211ae6 0xb042f586c91046 0xd7c0e181cf18ea 0x2d3c43c407593ce)))) (q (q (q (w 0x1d442f824f003e 0x27e401087010aa2 0x31d42f586c91032 0x19f44f381d5039e) (w 0x861278c12803f 0x1d616a82a11e11 0x1b4437d85451b81 0x13e44c24265923a)) (q (w 0x1b446f48483059f 0xdee37f86fb0c56 0x1d46f484791999 0x289c2ba862b0c86) (w 0x317445488870162 0x1b7c2a2854111da 0x1bec1bd8a5680eb 0x70c0e781d700ea))) (q (q (w 0x207c409826503aa 0x7c33e85bb0d92 0x35643c4407593ce 0x1b447c186fb0b22) (w 0x17ac7bd900d1782 0x19f42dd80750b92 0x25ea03ac9e7003e 0x996514874509f2)) (q (w 0x21c442f802110f1 0x37a4515848304ca 0x1bfc5a2862b0ca2 0x207c409881913f2) (w 0x20843f982c10386 0x7542a885eb0d92 0x7540e78ce7039e 0x17ac36488210fe6)))))) (q (q (q (q (q (w 0x7c4f380751bb6 0x414265401f8cfa 0x1d600f8ab48043 0x1b241ee82171b61) (w 0x13e47aa89771332 0x1a544a08bb7154e 0x71c0db8875117a 0x16ec807891111ce)) (q (w 0x269403a89f70c82 0x93c5db4265803e 0x7c132837b9136 0x15d463e8bb684cb) (w 0x2f6444d81b7117a 0x239c4d282650a8a 0x7c5db4265803e 0x21d40968db68707))) (q (q (w 0x25041c781c7117a 0x2a9c5388d73075e 0xd7c80788e70706 0x16ec4cf82c104ca) (w 0x7c1bd801f1222 0x2a6c2ba8fd884cb 0x207c40986810c9e 0x403c48886c90582)) (q (w 0x289c31585bb133e 0x1bec2a2889b17b2 0x7c13289a50da2 0x207c4098fcc8707) (w 0x202463886c91332 0x3e40868bf71a66 0x18ac32186410da6 0x1bfc37d8f8711c2)))) (q (q (q (w 0x1944530467d91ce 0xc5459984d68d2b 0x358a3a2c5910236 0x1a0432787450e06) (w 0x278441187a90c56 0x1b2440f88131032 0x1a5608d86951332 0x414198812d074d)) (q (w 0x28f42408a18874f 0xda41b18179205a 0x208c40d87b5075e 0x1b2422b899b12ae) (w 0x1c0e1608edb1bd2 0x21d43818df51021 0x18ac160838b0d2a 0x1c0e0828e5e8d2b))) (q (q (w 0x6c234ac6951712 0x214c5ed80b9024a 0x17c45e854b084e 0x14045158c710396) (w 0x1e444fc8999048e 0x239c41188191bd6 0x21f23a2cb890d92 0x208c74f8ec50f22)) (q (w 0x21d462b86c9117a 0x2ac3a289410e06 0x7a4102820704de 0x1ab435886d50992) (w 0x15045ec86950df2 0x1afc494867d0a36 0x99480788e702ee 0x16ec4cf82c10706))))) (q (q (q (q (w 0xdec03a801f1222 0x1254064401f803e 0x1f3c04f8077002e 0x3ec0c9858502ca) (w 0x398203ac0ff031e 0x64a07dc5450216 0x149a132cc17196e 0x1dc0ad437b993e)) (q (w 0x151425c8d808707 0x15140858be88a4f 0x132c25a87d68b77 0x25c064821500ee) (w 0xb2c65480af013e 0x21742a280ff1d32 0x85645489031192 0x2c943c78097102d))) (q (q (w 0x4b41cd82cb1952 0x22c448f85451d32 0x19f6447884711a2 0x85424f84950d2d) (w 0x70c0eb84f910ba 0x85645480ff0a8a 0x2dea34acc2b1389 0x1094259816509f2)) (q (w 0x15140e182151192 0x26f210ac8a901fe 0xb2c6c446979c56 0x1e2670484d48e8b) (w 0x151408583771899 0x7cc63089368f9f 0x4cc5e641f383d2 0x26c42a88a2b1286)))) (q (q (q (w 0x22742bd801f0e4e 0x20644fc86bd039e 0x117c42147d78d92 0x117e35e8cd30fae) (w 0x1af422f81d510ed 0x227407d8bcc88bf 0x7c363873f039e 0x117e35e845f0af6)) (q (w 0x2b5c20080690789 0x97c40147d78906 0x1f5c1ee82b50cba 0x1d1c3ad87b9100a) (w 0xec42418c0b0c42 0x207c40988210f8e 0x13e45e0425f8d92 0x16a42c8861a856b))) (q (q (w 0x18ac0f487478b4e 0x2e2c3428247077e 0x1f5e1fe82c300de 0x7023a1c7430f71) (w 0x61c6544817845e 0x1ab462987a30dfa 0x7a467741878b42 0x3a642f987449087)) (q (w 0x232442e89bb01fe 0x1d1631b88a91206 0x1f4a43ec6bf1249 0x2dd2470c1b10256) (w 0x2ea45bc49678d8e 0x1dc44ea8914937b 0x117c165807506ee 0x2434364881913c2))))))))) (q (q (q (q (q (q (q (q (w 0x3fc74c80af09f2 0x73c44688cd0a8a 0x75c42281c3115e 0x132c03f87e2938b) (w 0x8c414d814d1656 0x2ea40e08f230ada 0xf641ee89150b22 0x271439f86d10fb6)) (q (w 0x2434133826b015e 0x151407f84f91d32 0x233444688af108a 0x117c2bd801f0d8e) (w 0x75c0e781c30d92 0xdee292837a8fc7 0x33475c82330039 0x16843b5889107aa))) (q (q (w 0x227c2f985911b2a 0x14961ee88191152 0x22cc61a82331d71 0x1dac6ca85a1019a) (w 0x23042f9859119de 0x17123b5c8191192 0x1a6c74c878f0546 0x21744dd869f0d22)) (q (w 0x3fc39387451206 0x2716165878e8d3f 0x23bc42a87a31d3e 0xde41bb8771068a) (w 0x19f23b8c6371b02 0x1c2c71a81e90612 0xeac1d4865704f6 0x2b340a683d50702)))) (q (q (q (w 0x1ba426587091456 0x1dc435786b10da6 0x4440ad876b0d3e 0x1a429280ff09a6) (w 0x10241ec83dd00be 0x10f421b8e470802 0x15fc1bd84190876 0x206c36384cd0dbe)) (q (w 0x1f1c4f088230eba 0x73c0e188210fe6 0x1f8c0ea835103ae 0x1c9c34a845f0c6e) (w 0x20644fc857b003e 0x210c123427b8d92 0x13441ee83ff113e 0x1e444548c2d0002))) (q (q (w 0x27e434a89e11046 0xed220cc6c91032 0x3a6414986591b56 0x33bc47787811182) (w 0x4122824703d2 0xf741ff8745185a 0x1a5431b88230f22 0x11e4364881913f2)) (q (w 0x3fc405847f08f6 0x11fc3e4841909a2 0x70c4f0827b08f6 0x7541a881d7039e) (w 0x1a5422f86370fc6 0x27e42bd801f0e4e 0x91a000c6c91032 0x2b3403483ab03da))))) (q (q (q (q (w 0x1e4445485250e12 0x70c0ea89f91046 0x2754268841d039e 0x7b6364881913c2) (w 0x217424f8495138d 0x4cc4ae427b8e8a 0x9040f48cef128a 0x38d44068785043e)) (q (w 0xe341d580250cb2 0x1c243828a2b159a 0x208c3ae879103da 0x18dc0e181d513f2) (w 0x134c02489d5083a 0x1b2440c89e109a2 0x14144ea827b004b 0x20644f0845f0002))) (q (q (w 0x75c0e781c30d92 0x15ec00f87270fc6 0x943e484188003 0x15fc454845708fe) (w 0x428d854511da 0xd440e788210fe6 0x117c31b87e303aa 0x15ec00f87270d2a)) (q (w 0x6364881913f2 0x2c9474f8fd30f1d 0x24f413382cb025a 0x16b42a280ff1d32) (w 0x225c46f88b9109e 0x20642668001130a 0x75c0e781c30d92 0x13e42bd801f0e4e)))) (q (q (q (w 0x58403f87e48003 0x8c414d87131656 0x16440e081111e46 0xf645bf89b509a6) (w 0x99c13580af0fb6 0x1b442a280ff1d32 0x228c47b88c310ae 0x1334000873f09f2)) (q (w 0x117c2bd801f0d8e 0x70c364881913c2 0xe4a000c1d7039e 0x18d41308275061e) (w 0x201440687b70f56 0xa6426989d50cba 0xeb41bd83af083a 0x15fc6f4851b0876))) (q (q (w 0x70c36f84831a42 0xb040ea8351039e 0x1bf41bb887c804b 0x946f4862b0093) (w 0x1fcc40f88131c56 0x1e4440c89e11042 0x7b636488230f6a 0x19042c28fb711c1)) (q (w 0x11e45a080490de2 0x3a6405783a103da 0x70c46f88b9109e 0x1c04368802503ae) (w 0x1b1c2bd86790e7e 0x1fcc40f88131c56 0x1e4440c89e11042 0x165436488230f6a)))))) (q (q (q (q (q (w 0x73c34584f901fe 0x1cfc38086d1004a 0x15ec00f86c70cf2 0x204c3f180011c56) (w 0x278441087f3103e 0x208c3da87911032 0x12622f85950d92 0x30c1408f2305a9)) (q (w 0x2c424780890192 0x23b462e8887112e 0x1b4401280490a8a 0x19e4715873f0e02) (w 0x1b1c36f87e30002 0x117c2ca857b003e 0x278441187910f6a 0x204c41087f31032))) (q (q (w 0x73c0e186c9103e 0x42c7b3400183ae 0x15ec363840a8093 0x12940c3886a83db) (w 0x21c42d683cb0c12 0x1c9c31b888503da 0x300436488190cf2 0x15140eb883b10ca)) (q (w 0x61e0ea81cf10be 0x3a642598f231981 0x1b442a288650646 0x9443880490932) (w 0x1cfc43f87010da2 0x21ec42f883b030e 0x1b1c0008c0110ce 0x117c2ca857b003e)))) (q (q (q (w 0x278441187910f6a 0x204c41087f31032 0x73c0ea86c9103e 0x1a6c2d0400183ae) (w 0x17c1df80c918a6 0x2bc16584070802 0x3fc13d8e9907ba 0x240c42e80a30a8a)) (q (w 0x18dc2aa82cf1152 0x15442a584cd0e4e 0x1c8c1078b00804b 0xf7444f85910b8e) (w 0x100444883d9099e 0x97c32784391622 0x221c4518daf1bd2 0x208c3d48595111a))) (q (q (w 0x207c40988210f8e 0x153c2a8854b0d92 0x395c48a40498a9a 0x2bc1d08ba90362) (w 0x233445788451d32 0x61e07f85450da2 0x2ea40d88e571369 0x215c74c80af0742)) (q (w 0x7b636888f71186 0xeb41d7864f0f25 0x61c0f682c11b5e 0x1b7c024854501fe) (w 0x20644f088230f6a 0x1b442a5881f1026 0x42be80250e7e 0x1f1c0e181cf03ae))))) (q (q (q (q (w 0x1b1c22f86c91042 0x258a024c57b003e 0x360430d83771d0e 0x193c31582671752) (w 0x213c6d78de91d32 0x24344bf88df1172 0x1a2c2a280ff09f2 0x9439f86d10092)) (q (w 0x117c2bd801f0d8e 0x207c40988210f8e 0x75c0e781c30d92 0x96000857d0a96) (w 0x18ac6c083771ecd 0x1b44393887f1bd2 0x94433885f110a 0x73c00085510afa))) (q (q (w 0x1b2440f881303aa 0x225a000c57b003e 0x17bc0e7889f19f2 0x42e48dc10bb6) (w 0x3a8a012c45f0c6e 0x1260bb89ff0d7e 0xb2c4b1837700e9 0x211474c8267015e)) (q (w 0x247402488af03ae 0x15ec00f872719ae 0x3fc27c82510b22 0x172431b80250a8a) (w 0x3e12024c45f0002 0x1a941bb84951f46 0x99c165866312c6 0x75c45c884f1d32)))) (q (q (q (w 0xf3c02485ef0386 0x13e412885910b42 0x18dc012854501fe 0x466b85c908be) (w 0x3fec012c001056a 0x42c1bc82088093 0x1ab46298d810212 0x259c1e58e3d0b42)) (q (w 0x15ec31b80490a8a 0x9400085c908be 0x1ae417c83228093 0x61e00b83ba80eb) (w 0x1bbc03a84b50966 0x1fc42d08d59079a 0x1b442c8904101d6 0x2f0439f8f830796))) (q (q (w 0x1b1c0128049201a 0x172422f857b003e 0x269a000c00119ae 0x3512012c94315f2) (w 0x17fc7aa81bd2026 0x13e445c40498732 0x237c7db8e74837b 0x8520f6c4f9124a)) (q (w 0x93c4434215839e 0x12212fc8b1039e 0x85412f8e0b1626 0x1b2440c80010f2e) (w 0x1c9c10a40498d7e 0x3dbc74c40498092 0x22a442e854501fe 0x1e5c0e781d71192))))))) (q (q (q (q (q (q (w 0x9863938903130a 0x97c6528e0b03d9 0x98435f8797059e 0x1b2440c80010092) (w 0x3fc3b28e988093 0x12463486c883db 0x22441ed8c548093 0x9ee31188491d1e)) (q (w 0x78c46a87ed1ad1 0x254413d81e5001e 0x1c9c6528e0b04be 0x70c0e781d7042a) (w 0x85602480010d7e 0x206466c86bd0049 0x12400082150d92 0x225c07f8d40804b))) (q (q (w 0xcd409684f9109e 0x73c0eb81bd1452 0x12401282158386 0x7b444b40258002) (w 0x56a024c8df109e 0x1af44bc41ed8f5a 0x350213dc4f904bf 0x4ac1544299825a)) (q (w 0x25c0c180ef084e 0xb1c59580c108ce 0x3a6418c872d015e 0x151407f8857010e) (w 0x23dc45188c303ae 0x28ac49b42b58af6 0x223c423895d09fe 0x2aa17cc8d11162)))) (q (q (q (w 0x30406484471aee 0x2bc1638225010e 0x20f4443889f04ce 0xcec7368a33057a) (w 0x1f6c1ee86bf05f2 0x15fc28d881913f2 0x70c0e782b50906 0x1fcc000802507fa)) (q (w 0xbe60eb86c91042 0xbe617c8105179d 0x224441e8299110d 0x2fac04381ec8533) (w 0x35020f6c81913c2 0x3774412430f87b6 0x212442a812d0302 0xa640f68ec1061e))) (q (q (w 0x1fcc241857f0a36 0x293a0f6c1d71042 0x1f6c1ee81ed0d7e 0xd920f6c0010476) (w 0x221c11381311c1a 0x3fc00e8891107a 0x75c0f6810301e6 0x70c17c81cf056a)) (q (w 0x20644f0800107fa 0x9613d80250d92 0xf743488da51375 0x12543ed88e507b2) (w 0x3a64133826b0e5a 0x22a442e80ff010e 0x34fc30589e31192 0x1c9c35441ed8cf2))))) (q (q (q (q (w 0x22a424a866505a6 0x7b42a288ed18ba 0x3b920f6c60b0dbe 0x7b41c586bf19d6) (w 0x182c79381c303ae 0x1b2440c89e10002 0x7b60e783fd004a 0x151413dc33b1465)) (q (w 0x97215ac8a31262 0x227c043833b0bf2 0x24da17cc83d111e 0x257427f85f91b2a) (w 0x9ec46888b1108e 0x146c3ed83dd05f2 0x28c415a84830afe 0x7b40e181d70d7e))) (q (q (w 0x20843f98001039e 0x7b61fe80250d92 0x293c48f8e111259 0x13344ea86bf0476) (w 0xff4364881913c2 0x433c8d3f1e4e 0x215218cc1ed004a 0xc3c424437b861e)) (q (w 0x3fc18743939166 0x230c42b83350a8a 0x72187c9471146 0x378c08180f3044e) (w 0x2944443883d0532 0x3ce11d88911116 0x171416382ab0f1d 0x9c0438e9907b6)))) (q (q (q (w 0x251442485f908b6 0x9e07f88d51166 0xcd453a837b1181 0x1f6c1ec83dd004e) (w 0x15fc28d80f301fe 0x70c0eb830f0906 0x13340f681cf0632 0x20843f980010af6)) (q (w 0x1d9a013c0250d92 0x278c2a28c5d05a6 0x75c1f282cf04c2 0x73c00086df0cf2) (w 0x27844fc8025004e 0x1b2441187a91032 0x3ce2a2868a804b 0x109c095822306c9))) (q (q (w 0x119c232809701de 0x2bc1638b2b0182 0x12442780871d32 0x1a2c07f84f911be) (w 0x70c07981bd03ae 0x42bd81cf004a 0x40138215004e 0x9e209889c804b)) (q (w 0x18a2024c21b1279 0x10544d940f3823a 0x1af445f41038c42 0x9e19d8026837b) (w 0x227a0f6c6bd1285 0x85647781cf190e 0x73c19d8413110d 0xcec20942619162)))))) (q (q (q (q (q (w 0x1af4013892a859f 0x9e00086bf039e 0x1cc3b18e450011 0x3584739821480e7) (w 0x1ca10ac6d10e4e 0x1d8420084070046 0x24b2011c35107ba 0x9ec468884709fe)) (q (w 0x8c17c82150a8a 0x206441089e10f8e 0x73c0eb8a310d92 0x8ec01386bf04c2) (w 0x154c2a581490002 0x3a9a011c0250afa 0x1afc49b833b0826 0x942a880010046))) (q (q (w 0x22c474989368047 0xa642a284130726 0x293c0e781d71462 0x411d80230d7e) (w 0x942a985510a96 0x249416788968047 0x1afc0e784f9004b 0x360a011c0230002)) (q (w 0x29a4281407387ba 0x9863938fea842b 0x151408583770429 0x73c434885f01f6) (w 0x1b1c26686bf03aa 0x1dcc01180010af6 0x8c364881913f2 0xf2c20b421583aa)))) (q (q (q (w 0x183c12e427b8c1e 0xb3e35e88768533 0x331455342f98046 0xc3e16e832f06ea) (w 0x21941878e9d05f1 0x854011886b0002 0xc6607c880085f3 0xf2c02f8b6910e1)) (q (w 0x182c73f825d077e 0xcbc35e887703fe 0x21ac00086bf10d2 0xd96011887f042a) (w 0x8a419281111dcd 0xcbc1b288791d76 0x85443582dd0002 0x1afc43482f9110a))) (q (q (w 0xa6416743658046 0x21c40eb883b0116 0xb3a045c32f152a 0x21e411483252032) (w 0x22141b286790116 0x21a419782dd05f2 0x8c43580010d7e 0x8c7b3408b842a)) (q (w 0x39e472d83188533 0xe7c14c832f1b92 0x15442a9888510c2 0x21ac00086df0116) (w 0x104a011c2150046 0x1afc496408b865e 0xa663078a84842b 0x8a17cce9f1cb5))))) (q (q (q (q (w 0x1afc507402383aa 0x111422085a08633 0x24921bdc4a906cb 0x16821c9c4f90bd2) (w 0xf2c71e439998a6 0xeb679381ff10e2 0xeb443b84f91ef1 0x17642e685ab0002)) (q (w 0x29bc04643ad8046 0x1e5c40c408d820a 0xf6e35e89a6876b 0x23619d83fd0119) (w 0xf9643c85d310fd 0xcec16d8f2f04b9 0x296c12e43ff90fe 0x17a4438833b05b6))) (q (q (w 0x1ae2205c5c907fe 0x3df41b782df13da 0x13e44b044198da2 0xc647b3441d9ef2) (w 0x8c0ea82150bb2 0xeb47938878842b 0x8c000841d042a 0xf643aa421583aa)) (q (w 0x300c13586631b4a 0x24dc44785510a8a 0x34fc2c88eed0d7e 0x45e782490c6e) (w 0x73c33c80230b92 0x2272124c2151ca6 0x23420980250bc6 0x3cac17585c90676)))) (q (q (q (w 0x8541248f2b059e 0x8c00081d5039e 0x225c2f488a2804b 0x320c27c83e4811b) (w 0xc6627c89de8493 0x3fc35f83930569 0x416c27c840b011a 0x9240e785c90632)) (q (w 0x4011802503aa 0x416c820840a856b 0xad4075896b03fe 0x401281d50492) (w 0x2f1a012c0230b92 0x3aa15acd450592 0x3cac69f85a10c0a 0xc6631b859120b6))) (q (q (w 0x298c1c9ce5b0fa1 0xcbc5118d451d3e 0x89c61d82bc875b 0xf966e4832f0442) (w 0x3ac27c86bf17a1 0xef220ec2150046 0x17240c090150262 0x3ea4349868c886f)) (q (w 0x171412d90071d9e 0x4f402c804b16a2 0xc9475d8bd3077a 0x10e6114832f05ba) (w 0x10e407c8f110579 0x140c5ac8dc9065e 0xcbc6e48ebb086e 0x15ec36384cd083a)))))))) (q (q (q (q (q (w 0x9410a80230b92 0x19e410a83190002 0x8c2e48001099a 0x2ff480d4215804a) (w 0x45678c830796 0x85401280230b92 0x9c0ea896a8633 0x4062013c2150046)) (q (w 0x7fc075441d94ca 0x292a21bd04109f2 0x3aec00a80eb083a 0x3bb421b83f900b2) (w 0x346c53a859108de 0x9410a8319004e 0x133400080230b92 0x25046fb90388003))) (q (q (w 0x266400f89110047 0x2ac443b40258002 0x21c4433886b10f2 0x241c039890c804f) (w 0x71c44f4073922a 0x7b43648deb042b 0x13d4013852b00e6 0x4364881914e6)) (q (w 0x23740128735049e 0x455a4025979e 0x9601284f100e7 0x7c488900b0045) (w 0x3962011c0011332 0x163c0a6849b12aa 0x28ac158854b12e6 0x1ed43ae89f91ae6)))) (q (q (q (w 0xd7c36488231032 0x1abc36987351a2a 0x394c29b8637199e 0x9427882511502) (w 0xac44b943198046 0x208c3da87351ae6 0xf7456e441d8d92 0x251449e886b0873)) (q (w 0x20843e3841d120e 0x1efc1df814d0d92 0x94418c8b6d09ea 0xd7c35786d309e2) (w 0x14dc39a8d15199e 0x8e01286370046 0x122c1e282bf1bd9 0x1d6c3e687d90f76))) (q (q (w 0x155c20284070862 0x45db40258ab2 0x1c9c47383a68633 0x2d2220ec001003e) (w 0x1074281443b8216 0x1b2440c8611117a 0x7c81c86c7099a 0xe6220ec3190002)) (q (w 0x2ad431b83cb0c12 0x21d40e3889b0216 0x1d3c3ca43998002 0xe640e38fc2887b) (w 0xc6420e84f910ea 0xe6601180012016 0x532012c02513a9 0x241445789551df6))))) (q (q (w 0x3c0c36986af0e6a 0x3bec45c441d8a6e 0x1b4c1df814d0872 0x2802223c5371e06) (w 0x3bec4604285850a 0x3d9c142814d088e 0x1abc3698501083a 0x13b47818a810d5a)) (w 0x27e43e38bcf0c6e 0x208c40c88210eba 0xe6429b84f50d92 0x41d84a2)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139096341880919),(2,170982581846071),(3,991299),(4,1769950938648330244),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,9445872499601592754263),(16,990907379897245849),(17,76473450457196804432666711),(18,140707112580486534553945925534159150128326350333871236947219128328),(19,7261672159441520522110417695858712),(21,130868728892618215167950853),(28,936857034120347781),(34,10847144912193109417993),(36,69218382685811455291883574),(39,963883583378350217),(43,8560329705973257265287),(46,9335092931777203462169),(48,10330568516986596392967),(50,89464348029139843910148101),(53,89464347790445215033270289),(54,9150485859658302169097),(57,1139536065083678807),(58,619039238984782303666764161189),(69,1139511323186765981),(70,8855337961076086874140),(73,900812294652559497),(74,131953274978448),(81,1139532766213562525),(91,9187518997881305768086),(110,1491011),(111,116010960257179),(114,76470314042282625911210012),(115,76473081297118850762317849),(117,1139537711398584407),(118,5679758047641222033877368202919940),(119,8191345248066774179987),(121,14647106643980540108804),(125,1148557008502694045),(129,13208904643520984965193),(138,170427993546777),(140,1117010368755073121),(148,689133764974657566),(153,1139511323186667673),(165,99136086532888357612363801),(166,125908712800453),(168,1139537711398125655),(174,9187550532977523703905),(175,11596174124245554895049119026634272743867468112336104183961266309470322706),(182,348491185451032967698621113610765146767481),(183,5071142200200959281524266887250066),(192,1040432130579177619),(195,65894242622850079749456004),(206,67405731727066671241920652),(220,86871888756833),(222,125354929758238),(224,631419243840446821342454792354),(230,702645114417979416),(237,1148554809748234424),(238,1085494517078286505),(239,4848070369274782622717381442863238),(246,125356540370998),(247,10920940921525658525704),(249,42208120929869843000247819157949980709),(260,810742502202318980),(261,1026915284316102788),(262,1026919682631049348),(265,2150190453584585897409895756611588),(266,126454307012633),(269,1031424932129874068),(270,10847144907794660253702),(271,10847144912193109417990),(282,819750800968704134),(283,1035927981531660455),(284,1035923583082487942),(287,12618144956902162227225),(292,1080990362527146008),(294,833265998501306502),(295,140754468380829),(296,1035937876733272169),(302,76473118411300978417803400),(303,125357748330568),(304,631425893485965129096285642909),(305,70126220951341722898841734),(306,564567156213756615689453674644),(311,102266259734690),(313,89464532510089730620424200),(317,8449545644995675234440),(322,4787215711312213245700122248380584),(327,1067474069576982676),(330,66498151932146012046540932),(332,1031448572972048548),(335,72543223797123918272233608),(340,549711874340248885204465402004),(345,8053768216),(346,42540427911504256962016693910248956066),(347,1842034377115516977),(349,4416048466056957611287766147088211074752135209),(350,76471347307691621823561876),(354,38387564200843729929641992),(359,125354527105048),(363,9372026958370261155984),(364,1080987069898621072),(365,1031423831812808851),(369,1551058362998181242826015485847798969503076975487099306134),(372,837769598330101906),(380,55617339985315975245586567),(391,77078355904214853955690658),(396,1139533863107633239),(397,172883549261437837569455026645606103982100),(398,75264413966151874183225470),(401,1031445275041407124),(403,3854113441943198152676959230550089),(415,574474002033391393988452622470),(419,5172640916414822468984641104887836),(424,548888),(428,100067639189659),(429,1153061707239088283),(432,8523220018653901873287),(434,1044961022799651021),(440,61147063951931678592195082896741515327),(445,594281345004146902877802709192),(446,1135011022027194523),(449,6789090952341408063623),(451,1819512527802261548),(456,1396185707164459033),(457,4624859862464849272964113027334244),(460,76473450457219894176850007),(465,14094456496581216231496),(467,9371770247692936274073),(470,2854839791214862059000752446382801217788084324),(472,66525352976425),(473,1044961022799282325),(474,207263780757535),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,574474000446768720772995268740),(480,34896172977227628620782222986861373019229797736510),(482,1459221259950268420),(483,990907380501389460),(486,8560320698774204096645),(491,1026932878649892996),(493,126459139006566),(495,7674561686727914750087),(496,188029844250711),(497,108203325431501441642864647),(498,626466575402444028392106115172),(501,1148554810352263394),(504,8191322758109539254407),(507,1035945575865450695),(508,963883583378350214),(509,1035945575462789254),(511,5132043911068876561469307408482328),(517,42041703712039831843652078579980509208),(520,900803498021822473),(521,139100570427549),(522,13208364209366677250121),(524,2843689418449625819368372681184896697096282274),(525,77075699505508196780597405),(526,626470506145437293305922527319),(527,15053020595190753755202),(529,923326993851793540),(531,932334193106534532),(533,986377388634980484),(534,65894242622850078675615876),(539,9335092958718527348823),(540,812120101642940573180854870041),(541,1008905832333312025),(542,262463237855234218179547938820),(543,129661463572743782413180940),(547,29963604937621379374204361715374285166504961097753),(548,1153060606586691772),(556,188022327484495),(558,1612345848116158543),(560,15237582624165011775561),(561,33249297426092078395867158),(592,76473450448213247295209593),(598,1148557009912176828),(599,77380587629366377950445736),(604,72544293960510362747117716),(612,584376917884796147473245946020),(620,423386198426705951),(621,1153058409375260853),(623,122608969900183),(629,1121526065091354845),(630,9335137994716412084412),(631,1116994424628510761),(640,210015244443679),(643,9408979015306289889439),(650,262472305979671133941301526556),(652,9408852908469007302810),(659,76473782543651417588211860),(660,9408915964911775596741),(661,77380587593330427192877152),(669,8560113501852780404871),(700,42540427933789595410130326321989599390),(706,990895282786115731),(713,15436906723),(733,76473413554700908003303569),(741,13208440776058035019846),(743,8191286701271551254663),(751,138003474841748),(752,42540427886744549075971878885528952982),(768,572010484828921878),(776,227057674674207),(778,1153058409308160169),(779,572010484828921881),(783,307042076661112988414421516325),(786,1148557009912447198),(787,846777897163571333),(790,13577366650332836864017),(791,37272551695187691657453164375678201947836954255426),(793,1033125766064871907334),(803,1135039063399366828),(804,1080994217999302828),(805,1135039063399170220),(806,1135037413527748780),(810,38387564205347329960124464),(813,8523413689382341042342),(825,1080995317645164718),(826,1144046262788145326),(827,1144045712428351662),(829,51510160965159272984061864052852621352),(835,77078356138431724882682018),(843,1657456612388724777),(844,9408979025202968649887),(878,1144052860663316666),(897,8264988121267895533622),(903,828762948898160788),(918,7674633757517367353480),(929,1463706163987136516),(931,614090803742620131170341683364),(932,1860034478551121945),(933,1787965337157812228),(934,633901471333153050184327233708),(935,1823994134176776196),(936,1842008532686258180),(937,7748447747163028619411),(939,31435871731111196889522201),(940,34155733401264832295256072),(941,14499618272979467206722),(943,1139531116677685405),(948,3350805),(950,3350807),(954,3547417),(955,1860038328989442073),(956,3547421),(957,3350817),(958,3186983),(962,3350823),(964,123625283020393905364606980),(965,3449129),(966,3481897),(967,42207532655818064223487422192606650504),(968,3547433),(971,227054990057503),(972,14794766178158820032578),(974,137454121869490),(975,137452779569315),(976,163281637924886),(980,3547447),(982,188026622558295),(983,571990141716267030),(984,2695489),(986,3547457),(989,3252549),(991,5192923327529778987905855465693365),(993,3023177),(994,3481929),(995,3514697),(996,14942340130748496445506),(997,633902378470253115977607078050),(998,14610298737421724516418),(999,76473708702606087356129432),(1001,900800198816596040),(1002,1134987379439861884),(1003,33618195383758859511485768336414239308130097111057),(1005,207264250781766),(1006,4685909895568966598718),(1008,423386197419933718),(1010,1080944183911415920),(1011,846777347407683748),(1013,963850593599782998),(1015,1035913686403563617),(1016,9335097462319832735945),(1017,3514721),(1018,1035908187637710950),(1019,255046176679795866753950859272),(1020,3481959),(1024,684627416702812184),(1025,307042076661112988414421516332),(1027,136904230830152),(1028,1008886589873487968),(1033,3481969),(1034,569509848836932697064733999257),(1035,5172586445540940360443437576978594),(1037,3449209),(1038,71937838568131166416920721),(1043,8523251547150365327510),(1045,1116972980930379896),(1047,314470926191642825358326612016),(1048,68009752131199995640766599),(1056,9335137996365679403184),(1061,631422264494694302494345109649),(1062,68915560935102388437680265),(1073,12101681162682389569604),(1078,138554573168781),(1079,1117012568181407864),(1086,109963243364424),(1092,1121500773102297223),(1097,1139547611097530552),(1098,711652309847171095),(1104,1148557008301383839),(1109,1080967826297438376),(1114,846777347407683732),(1115,711649014467035166),(1125,824258248953725061),(1127,99135754491495030840434713),(1129,40047699464041621140919992578110488745),(1131,170430141227039),(1132,8301958157414907936913),(1133,3800421132488084480022),(1134,1035953269896061033),(1138,77380587593330983257620649),(1140,596759340149382546285063635079),(1144,77380587629366378084737121),(1145,572008833883758614),(1146,1148557009174143198),(1148,9408924968812025708689),(1150,1153058409375260841),(1152,8560118009301034123397),(1156,1144046262788145329),(1157,5132011720999380514724000937722004),(1168,136349911810073),(1169,77380144857964065217847501),(1175,631418941572030871145016451222),(1180,70126220762173494038659208),(1181,1148541615004549255),(1192,1153061709319733421),(1193,12618036865012607426579),(1196,77075810226508334890238102),(1197,3800421132487614603286),(1200,8486529178192438960152),(1202,136900472274968),(1206,109961363914781),(1207,828761849185247365),(1208,9335097462319832539309),(1222,981902380337037398),(1230,544992733677715504),(1236,1540287703248609302),(1246,347130056165898327011690464865059578552468),(1248,633894820027031418338370387996),(1249,440756830163169145189180882972),(1250,42207877481547381159018756632776679560),(1258,1540287703718486089),(1259,828761848849604741),(1260,855785096552554646),(1261,6936804533563372576901),(1262,779213455781740692),(1263,1080989268317249641),(1264,3383639),(1265,1148557009375502556),(1266,9335097462319832735908),(1268,1071984270166614182),(1269,1720444884228038718),(1271,66498963570875804693971084),(1272,188579062997086),(1273,8560320698774472663204),(1274,210015244632119),(1276,3383679),(1277,6936791010669057171596),(1278,125357748363336),(1279,69824827285535),(1281,1148557009912430812),(1282,77380661420846272550281435),(1283,136349710483528),(1284,10268639304),(1285,8053653528),(1286,4827783005190447967763901656973446),(1288,3137913),(1289,1148557009375428796),(1290,34155954870293305429254217),(1291,9408979012007419617453),(1293,31133566520765789206003734),(1294,9408668240539762811030),(1295,9408668240540568117398),(1296,1148557009039925468),(1297,9445872508950931742893),(1298,8560329705973257527465),(1301,210015244501047),(1302,1148557008301686972),(1303,8486529217774857560160),(1306,9445872513899069612189),(1307,13614192579538177277990),(1308,1080989263015059497),(1309,1143998427991883828),(1310,262470492037476332793191841836),(1311,77078356138427326098120900),(1312,7932928714643804070023),(1313,846777897163399315),(1314,103366442524819),(1315,7674768858908179153032),(1316,631407152995754114171500994708),(1318,9445872513898734067869),(1321,105015844151461),(1322,59546533321462762991394950),(1324,896315842521899142),(1326,8781695141206178586793),(1327,125354527137816),(1329,7010591510958125162646),(1330,1148522920622260386),(1331,120959433859220),(1333,1148557009912398008),(1334,1153058409375244457),(1337,3383655),(1338,1040457421293019305),(1339,9335052421375286984858),(1340,8191340744467146784910),(1341,1121498015665127448),(1342,138548666081304),(1343,170432825581606),(1345,628941247698974383220349649038),(1346,1044961022799585444),(1347,1139514621251829917),(1348,76774980719650129266786446),(1349,125354526547992),(1350,86871619936280),(1351,38387195238940657773371433),(1352,3449175),(1353,4685936918815998140441),(1354,4685981958111276752969),(1355,6789226077373397647508),(1356,3449161),(1357,1153061709319880926),(1358,572008833883758630),(1359,66498668616648501276983430),(1360,8449437548707872874653),(1361,89464347903039054343880729),(1362,1126024165750956215),(1363,1139514621721690274),(1364,31435539689723368883929156),(1365,1121496924677243037),(1366,3514711),(1367,2810167),(1368,108202661339699891323461673),(1369,115461676867485035196833886),(1370,125359358943328),(1371,9334881264245931221125),(1372,75262642718388286111776792),(1373,69825297047590),(1374,1139534965237235890),(1375,9445818464106941382829),(1376,89464679944432381115809817),(1377,1148555905367113890),(1378,10920981455571303841800),(1379,2292169806059954773563903186337800),(1380,257515709381291302889053274120),(1381,9408839379524156366998),(1383,1080990369707925609),(1384,846777897297813668),(1385,136354744500320),(1386,1040433780048076967),(1387,99136086609449551411879944),(1388,1121496924677243028),(1389,140204713017569),(1391,851279847053607069),(1392,76472970819332340091953300),(1393,75566055071195379098968221),(1394,9408830389920510238877),(1395,1121499673590669445),(1396,7379454324941129851014),(1397,828761849185280148),(1398,138004615635100),(1399,74959046177398833338679416),(1400,1121499673590669476),(1401,1121500773102297238),(1402,9335097462319832473764),(1403,103367843513964111937658905),(1405,1148548761561579679),(1406,139648446742553),(1407,1153061709319880894),(1409,136903023714438),(1410,9445881516149314019487),(1411,846826251026898296333595844695),(1412,8892339564757392293904),(1413,1044961022799282309),(1415,1148518522441425049),(1416,9408965508355497320607),(1418,115461677083684206663426110),(1419,7674638263315883761806),(1420,123155906297881),(1421,8892267487367984693388),(1422,9371909852130196578344),(1423,137454121574547),(1424,6567757048903082606739),(1425,100615985537171),(1427,1148548761762881695),(1428,1080949675764555804),(1429,4868332964281059952613237246247048),(1430,138548935098465),(1431,7674534665130284777605),(1432,594278926303840326245927731336),(1434,139653278580857),(1435,8117553784115361456276),(1436,7010478906672111837326),(1437,99136086640974748803276808),(1438,124258908332187),(1439,6494042135699504857224),(1440,7674552683927042113669),(1441,76169374120719644240347284),(1443,1720444883154165815),(1444,123155772080153),(1445,1148531716178305178),(1446,7674638264415529607304),(1448,139650795937950),(1449,1121523316177813670),(1450,963857191877664901),(1451,8117414164280441471121),(1453,1135012122142802076),(1454,900799093062967305),(1455,9445881521098324426911),(1456,950360688592978068),(1457,60150848751903525773131908),(1458,1144046262788087982),(1459,34156213174255431560249392),(1461,8781695141208258961583),(1462,77380587593330983592960126),(1463,9334881263145278742681),(1464,8523251547150365376687),(1465,8523224525002509721750),(1467,846777897163235461),(1468,626464157218722869561510830228),(1470,9445872513900143747260),(1472,1044962122310688903),(1473,1153061708313157822),(1474,1022420481855627428),(1475,1022418282630906004),(1476,123155503644701),(1478,9445881505703953555615),(1479,8523224525002509566087),(1480,549700692145365843257385468049),(1481,8449437547608159715461),(1482,1076461478293684399),(1483,9408884439712303276198),(1484,828762948898250902),(1485,314470925933311835585707646984),(1486,111225861386506744800010288),(1487,732933046185504256289761730596),(1488,8191183131675536384150),(1489,16913301625),(1490,77075810226509984157679766),(1491,8117414159882394960005),(1492,9408965504507206557855),(1493,69824827088918),(1494,1080995314088083621),(1495,8855121781692070961176),(1496,633902378470018916152197423266),(1497,792725353370058887),(1498,1540300897387995167),(1499,123157382897760),(1500,8892375604550803497161),(1501,1071984270167023814),(1502,77078245372382394145038486),(1503,1135017067729715261),(1504,1080973873006977129),(1505,13208332683068834390054),(1506,77380587570812985120686244),(1508,1720444882482872351),(1509,125355601207437),(1510,125356406153316),(1511,15302295673),(1514,1153060608666992797),(1515,455617249381100916695742120071),(1516,1139533865859792992),(1517,860283745827127432),(1518,207266465112102),(1519,8412539555860442243225),(1520,564567155771016743521914953876),(1521,633901773933556344464017268898),(1522,13577880060690827116592),(1523,76472675504795624666333293),(1527,7010555477762455486575),(1528,7932901679850289528979),(1529,9445818456959444689053),(1530,77078171589914098054824056),(1531,77380587498728999716487330),(1532,1026918033095172228),(1533,108313439338637),(1535,13208337187766832390185),(1536,10604445793),(1537,76473265944715673285705885),(1538,125358687854678),(1539,9445881522749269713084),(1540,233104988815454),(1542,1148557009912430780),(1543,6383334645262242160775),(1544,1080994217999245484),(1546,633901773933556344464889684130),(1547,68916889231292180689494173),(1548,136354743689336),(1549,74960337607122626161082516),(1550,1148557009375576286),(1551,77380661434346622716108958),(1552,1148557009375445182),(1553,9298163434072474353694),(1554,77380661380308928101482672),(1555,1720444884026613847),(1556,31435871731112846156963865),(1559,2576128491667288936085707345477676),(1560,120960709066900),(1561,99135754491495030974652441),(1562,108312969494662),(1563,99135754568056224505602065),(1564,886434588742342355112417746968),(1566,1013429776952729733),(1567,631425591586668718407550746814),(1568,9297974246605583335548),(1569,28455149672),(1570,4464580466589988847624),(1571,828761849185206425),(1572,8523251546600273789063),(1573,990910128676315293),(1575,7932955736241568268447),(1576,8276168942867201437864657812996155),(1577,124809335308436),(1579,69824827088921),(1580,66800715437450194964250757),(1581,8892262985418564313228),(1583,9408924968811890991249),(1584,76473708490929757775700120),(1585,8892375605650314944687),(1586,1148557009375109293),(1587,1148548762098712766),(1588,207266465431607),(1589,206716307120201),(1590,227053312335894),(1591,210022760964190),(1593,8892262976071775912072),(1595,77078356138419626764943519),(1596,75264044833085625088704680),(1597,16710811672),(1599,12101960436988187844616),(1600,136905304703000),(1601,1080990367828877417),(1602,170432825581590),(1603,9445872513895646904477),(1604,9408965499558397796542),(1605,8855446076609772716231),(1606,123155772538976),(1607,1130504673687797908),(1608,99515802632220),(1609,564557484106178380711255556244),(1610,8892267488467496321164),(1611,126459139039334),(1612,4685981958111478079561),(1613,70126220951332925597876358),(1614,77380661420845722727334094),(1616,1144052860663341242),(1617,8117490733720443977873),(1618,1153061709319905485),(1619,7674638264415529607308),(1620,8892267488468435869836),(1621,9445881521099196719263),(1622,9445881521099398045855),(1623,631425893781140035533712720034),(1624,8523224525002509770911),(1625,6789217068525882196125),(1626,6493970066010503446663),(1628,1144046262788169902),(1629,8412548563055132721192),(1630,12101960372664677203976),(1631,12102005474083973177412),(1632,981897982155882520),(1633,936845489248256133),(1635,9408961004756541432034),(1636,981886983952621719),(1637,42041926823505998320409206280252891284),(1638,62871669684270893469147278),(1640,9445872513900143747292),(1641,125355600846888),(1642,1044961018638082117),(1644,1860043277261791305),(1645,71939646596753318401589398),(1646,72846230123373860933148820),(1647,68915560935102388437680260),(1648,7674638263315883761800),(1649,5132068668962635908014202881851551),(1650,120960977502356),(1652,8892375604550803300525),(1654,1153058409979633848),(1655,1085497268072390820),(1656,6641530511650326749316),(1657,1153058409979617464),(1658,1148554810352246968),(1659,6789108968389319204997),(1661,1121526065091354820),(1662,6457112614357020278920),(1663,450660955346230907172350394502),(1664,6752265023136403062824),(1665,1139547611097505976),(1666,69520245219352135872135336),(1667,1121527164602982497),(1668,1153058409308528824),(1669,633902377326298265033976938658),(1670,314470925933311835585707712529),(1671,227054990180374),(1672,1035925232349929606),(1673,31435871731116695655464968),(1674,1153060608667295932),(1675,8449437547608159789189),(1676,6789226075724600041607),(1678,1540278906014588953),(1679,8781695141208057700527),(1680,111225344864159682557190192),(1681,1126026915805282482),(1682,99516138307731),(1683,1139533865858891801),(1684,1139547611097522360),(1685,139653010358398),(1686,227059285286982),(1687,1148557009174118590),(1688,1148557009375060127),(1689,1008926177124515936),(1690,77380144857966262831538351),(1691,1080990367829262441),(1692,9445881516150320775343),(1693,1148557008704381135),(1694,9445881505701805940886),(1695,1139536611148849264),(1696,6789163011584847675537),(1697,981889732597473426),(1698,77380587593326032837787810),(1699,4464580488032411901977),(1700,77380661434355418943291554),(1701,1040457421158686884),(1702,9445818456959444811921),(1703,9335137992517187502225),(1704,45943830283361617287807000),(1705,3800421132487614603289),(1706,27649843304),(1707,1085494518957596873),(1709,8707908164913420738729),(1710,8301967182757513912470),(1711,8449455562006065258644),(1712,9445881521099398504670),(1713,1860034479021023257),(1714,9408852910117267636248),(1715,77380587633858430155210914),(1716,9408663734191356371094),(1717,544759511306613043529272934533),(1718,13909313446075121041416),(1719,9445881514501254799550),(1720,9445881516150522241214),(1721,1441221703773904944),(1722,1153061706366836926),(1724,92369178075176),(1725,8744788136213368578196),(1726,9445881514501254660255),(1727,8892168410377017901201),(1728,1139548160517439645),(1729,1697904892972556313),(1730,1396185709312139289),(1731,13577312605488242302993),(1732,72846488539946319787458735),(1733,123707272921142),(1734,8523395679382683246727),(1735,1612420065218322502),(1736,9335137996365948010660),(1737,71637304344289428509073540),(1739,238052790689814),(1740,9408970018003512787175),(1741,77380661416341023722627262),(1742,1135039063399170237),(1743,1153060608667254963),(1744,77380661380295180246335647),(1745,8449626711987856973988),(1748,72544367756494956485927066),(1750,1540300898059345942),(1751,13577312605488242360361),(1753,887310293809905828),(1754,8892253978219175354504),(1755,824258249356419222),(1757,8560329705974398263431),(1758,119687567288493311217205314),(1759,1153045214564941905),(1761,1153045214429700177),(1762,1031424932129742981),(1763,77078245444448234050519202),(1764,100617462030469),(1765,990907379897245829),(1766,1148550411634647206),(1767,89464348029142593159110664),(1768,77077913403056559163367583),(1769,1071984270166999175),(1770,589329282504680839952236593287),(1772,99135754595085519656919108),(1774,6789163013784072274053),(1775,210015244632123),(1776,1153045214564843677),(1778,855785096552554662),(1779,15237506058024617959497),(1780,13577312604388730732585),(1781,1697926885419704361),(1783,1860056472676524094),(1784,89464347903039054343864345),(1785,846777897163571353),(1787,4686017987458655248425),(1788,106390158108042179981795401),(1789,69823804974946434722029711),(1790,1661884893657489481),(1791,4685896380920115945497),(1792,572008835561480217),(1793,810742502202318997),(1794,30225949706249592599789572),(1795,1441214007326769193),(1796,15089828501747556081668),(1799,855784546662424726),(1801,631425591512845717163984273598),(1802,1819524075560099884),(1803,633900261816956547207403921528),(1804,1860056472676524126),(1805,5132063716900431733985938865586324),(1806,9408979012007419617437),(1808,93695846661227923003334678),(1809,13577312604388730732561),(1810,54406311020664021645164574),(1811,67704494910301063121977368),(1812,6752323575429251383431),(1814,8560329705973257527431),(1815,9297992278594801811480),(1816,77078355872688551347273756),(1817,824258248752439446),(1819,59847953106111429574983815),(1820,1148550411634647238),(1821,76472970373431441928667166),(1822,9335137994714801275044),(1824,1035923583082487951),(1825,104465954168995),(1827,99135754523020228232028167),(1829,84628017435285879810891796),(1830,1085497268072390852),(1831,1396163717401862163),(1832,556753465871342752221904209435695251767302),(1834,9297875169613139968124),(1837,7010591510957722427527),(1838,54709649410832983379918876),(1843,1135026966690889852),(1845,77078356079875580388155545),(1846,101167217795220),(1848,111225344864159681416372293),(1850,631425893485965129097560735903),(1851,1148522919883980959),(1853,59243416400319521383055493),(1855,9335137994714465509540),(1858,1139511872942481555),(1861,1040457421158785193),(1862,83572547641368),(1864,6494042131301458346120),(1866,1085469776657326242),(1867,6420241645857945133211),(1868,626464157218677831915835392145),(1869,77077322791938689929117726),(1870,1031427681043259561),(1871,860288145685758111),(1872,999886538518151231),(1874,59848285192545700758487175),(1876,981897982155915292),(1877,77380587552798587014054061),(1878,125354795368545),(1879,77380587633858429484122274),(1880,6678405983748827086872),(1881,12102005421855090442248),(1882,9408848406517640323168),(1885,1040432131384615062),(1886,136349911810145),(1887,9445818456959444811983),(1889,55617081744409742328144007),(1890,8264965591174996852832),(1891,8818584112558756847766),(1893,626455392838612595821153370271),(1894,6789226074075533926550),(1900,549700692219197857197899096214),(1901,13577375657532561621039),(1902,616563963369094323335022846103),(1904,9150409306713055330424),(1905,616563963369094323334083297414),(1908,75566202455965444049256580),(1909,4706048928651060985213798170566822),(1910,9335097462319832473769),(1911,9150301217023463555192),(1912,8892375605650314879142),(1913,9150598491985956544632),(1914,9150598490336890331256),(1915,126458870415385),(1916,9150598493085333971064),(1917,9335137992517053178015),(1919,77078356133923176916418719),(1920,9408956492908697215096),(1921,9335178533710396661980),(1922,101167352012950),(1925,9408961000907847622825),(1926,55617266207344130883035289),(1929,6936804533563708219540),(1930,6789217066326523355284),(1933,5050894465311299326956853083291785),(1934,1013431426018943123),(1935,9371774752393350267028),(1936,74962182511230070920511590),(1937,1148555357825917087),(1939,9335137994713458876569),(1941,9335137995816191828137),(1942,596757225156504618829234905250),(1944,7464501208145847891185961022586928),(1945,108203546837467422882717769),(1946,136349106503705),(1947,74959267587872811111186552),(1949,77077802650506481966006431),(1950,636378257774015576790543966358),(1951,77682892871240829436764310),(1952,76171182140351089174880404),(1953,6752310067929776644246),(1954,8560226109437797523465),(1955,6789226075724599992467),(1956,8117553768172308562060),(1957,108203546837467972772749385),(1959,5132068674705365723200650558799992),(1965,77380439942792452984569952),(1966,4848067889464883355353859535077400),(1967,963883583378350223),(1968,990895282651799685),(1971,98966248038424),(1972,1121523316176773159),(1973,70125335395027397794472072),(1974,1085494517682479270),(1976,851279296895164548),(1977,6862963503626974257287),(1978,626473226597592430477972045996),(1979,8412724196295184293984),(1980,1035953272043544681),(1982,631419546256495266526410383522),(1983,8412471985919958523928),(1985,8855473075661977755750),(1987,1153060608063275196),(1988,8191210140077751648279),(1989,77380587593332631719747760),(1990,77380587593326032367927453),(1993,8892267488468435869832),(1994,557121078272726585324201902213),(1995,9445818463007429484711),(1997,77078356138405333248000157),(1999,810742502202318983),(2000,123157382332441),(2002,38387195238940657974698025),(2005,109961632350233),(2006,139648178307169),(2008,123705527697436),(2016,8523220018653901873302),(2018,77380587539285585618550941),(2020,9408884439714383716527),(2021,136349106503777),(2022,111225861422538290866479152),(2024,100065759469622),(2026,100066027552793),(2027,125354795368473),(2029,594257162724064806676216750104),(2031,92369446043673),(2032,139653010145305),(2033,70125372315538792245166215),(2035,77078171661973341225738360),(2036,1130507972356915350),(2038,1139540463332327612),(2039,76473708499944103117520993),(2041,136354475212825),(2042,5192928284427944672288918715408546),(2043,136349643374689),(2044,8191340761509711290518),(2045,10470228065),(2046,85772108308504),(2047,9187519006128850985095),(2048,42540468493656437207782447438632296568),(2049,1148554809681158351),(2050,9445746397716005118097),(2052,1026930677478531177),(2053,8486511172590022500448),(2054,1080956277666685031),(2055,8855446054064213532768),(2056,65894058146376852752597022),(2057,1085495069048594558),(2059,124809201172684),(2063,136354743648309),(2064,136354744139896),(2065,13489864801),(2067,125359358738485),(2068,8523233532201361793186),(2070,15495837029652341907482),(2072,136904499298400),(2074,136350046027801),(2076,1157564208629399648),(2077,8191286718314182787217),(2079,8301967182756440096913),(2080,127008962584740),(2082,1139536614974398628),(2084,1139547059999326328),(2085,860289795288826018),(2086,123157516566553),(2088,1026935627428962436),(2093,1044962122512277637),(2095,4706091014078297540169694620868744)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115e1cc84f5059d 0x1174109875118a1 0x2f0c08181ef0786 0x3f5c081c43107c6) (w 0x1c44a984391866 0x208c3c883b107ba 0x20644fc8a7313c2 0x7be36488210f8e)) (q (w 0x115c29583db04be 0x1cd4127800119a6 0x84e1288399083a 0x3fa4334829b0d4d) (w 0x22bc6808d451d3e 0x21821e1ca23119a 0x111c10a43e39df6 0x53424883c307c6))) (q (q (w 0x1b4c3df850107aa 0x13b47818b6d0d5e 0x27e43e382130c6e 0x13d436488191042) (w 0x8c128841d049e 0x13c41cc87350a6e 0xf745ff40238732 0xe660db889a8427)) (q (w 0x84c4a08e270266 0x2064539800110ea 0x140a109c2eb0d92 0x1c0418c82130292) (w 0x7c48889770e7e 0x2f0400084cd1332 0x379a109c6c70046 0x1b2440c83c38ca2)))) (q (q (q (w 0x221450b8d4887c7 0x9c61c8f330c9e 0x21dc43f886510e2 0x6ec35e8e3a804f) (w 0x97c0f7c1ef1852 0x1b2440c8a73004e 0x2f3c1278cd309ea 0x14dc0118bc10002)) (q (w 0x13d47b340278426 0x3a6c08b8d0e883b 0x111e40c86df1b06 0x111c22bcf4b1239) (w 0xf7440c8a73122e 0x228401289cc888f 0xf7449889471186 0x8640f88e04804b))) (q (q (w 0xf8c56082471c4a 0x6ec21880250582 0x30a403884391866 0x254c22386970762) (w 0x165400086df07ba 0x20644f088230f22 0x207c40988210f8e 0x84c013841d0d92)) (q (w 0xf8e43e80231782 0x21fa20ec4f510cd 0x159c430445b89ea 0x193c1c081b70e42) (w 0x18ac1af8681075e 0x217c4428adb145a 0x1ed4127853709ea 0xb0440f88131046))))) (q (q (q (q (w 0x2a546e18dae88bb 0x107422d845d0ca2 0x1b2440f88130a6e 0x91c613861e883b) (w 0xb0423e86511f9a 0x10c40e388a301ca 0x1c421c8c330376 0x107422383b11852)) (q (w 0x1e444fc87c71026 0x208c40c8821103e 0x436f83dd0d92 0x25b220ec24f0b2a) (w 0x93c20e889709ea 0x8c5e0802707c6 0x172c48e40278426 0x30ca1f1c9171226))) (q (q (w 0x254c03884390206 0x251c4618bdf10fe 0x26ac4e68ab10c22 0x27e44f088230f22) (w 0xf8c1d888210f8e 0xf74364881914e6 0x7bc0f982468207 0x26c427a888500e2)) (q (w 0x208c3c880010d8e 0xf8c5e781030582 0x2f04364881914e6 0x84c013872907ba) (w 0x37c443b41ef8046 0x10d440184f504ea 0x11847e68daf184e 0xb040f786511e66)))) (q (q (q (w 0x204c1f183b10206 0x207c3c88a7313f2 0xf7436488231032 0x1ca40118bc10dbe) (w 0x97c5e78213004e 0x29cc22b89168207 0x8640148e0483df 0x30cc56082470902)) (q (w 0xf744a980710872 0x7cc27a888483e7 0x1e442ca89cd0582 0x1f1c40c89e11046) (w 0x97e1d886c91042 0xeec5cf813d1721 0xa1c01b81e90b06 0x16140c98c1b0996))) (q (q (w 0x71c45183770216 0x1c421c83bf004a 0x230c4a3845b0292 0x14dc00086c711ee) (w 0x278441187910b2a 0xec434b88210f8e 0x7bc12f8deb0c22 0x1ca440c881f1026)) (q (w 0x762012cbc10d92 0x148c06780d102fe 0x1fa413b82790246 0x1e64401876d0ef6) (w 0x36bc21a8219083e 0x361c68785b5184e 0x11843288fcd03e6 0x18446f580250582)))))) (q (q (q (q (q (w 0x7bc34b83b104be 0x29cc4fc87c71026 0x207c3c8877913c2 0x1b2441188191042) (w 0x2f0400086df07ba 0x91a012c5950e52 0x1f6413a8489017a 0x10d422c875b1006)) (q (w 0x204c6138fcd1b5e 0x207c3c889e113f2 0xb0436488231032 0x25fc4be89850ca2) (w 0x1654012890d129e 0x1b7c01387290206 0x84c0118bc10002 0x2302013c3db004b))) (q (q (w 0x11e40dd858f0ace 0x18ac27a8de910f2 0x2f629b8adb0e52 0x94067c4f510f1) (w 0xefc5e240d18426 0x40e6f488cf0c56 0x48e6f48cd5119d 0xe341958c2f0f59)) (q (w 0x2aca0bfc381070a 0x38240af841f0aae 0xbb40a981110226 0x25140bf83af06ce) (w 0x24b40f881eb1b0a 0x19544d9895f0696 0x245403881490582 0x57c630821482bf)))) (q (q (q (w 0x83c0f481230902 0x1c462b8ac1048e 0x2f44dd80d10292 0x27e43e38813004e) (w 0x1ea43ba879113c2 0x208440f881b0f6a 0xb0436488231032 0x9448a89b512f6)) (q (w 0x2f0430d82130a6e 0x9601180010d8e 0x9400084f11221 0x2f627c8874804f) (w 0x2b92068c001004a 0x11e47f141238966 0x91c6f48d3300be 0x190425a84b30776))) (q (q (w 0x7a4103859b0c56 0x42c63086fd0646 0x24a40e3889b06ee 0xb0439f86d10d7e) (w 0x267c00f88e70d8e 0x208c3c881490002 0x4034364881f1026 0x3440398d270796)) (q (w 0x9c01180250002 0x9e51d88848047 0x8a068c13d0659 0x2662011c02509e2) (w 0x4012802309e2 0x9627a80728047 0x57e39a84a102d9 0x2f3a0b6c025059d))))) (q (q (q (q (w 0x434400417f82be 0x7be2788f7883b3 0xe2c6c18e210e0d 0x27e441187a90236) (w 0x3e415e41f19032 0x396c762880914c6 0x7ce473832f1b92 0x7cc109c39b1d95)) (q (w 0x23ac0bf41f391ce 0x5fe01180730d7a 0x2f344758dc90759 0x7c435e88bf1286) (w 0x14dc39a817f18ae 0x5b401186c900e6 0x5fc0f78a2e82ff 0x71c072417f8002))) (q (q (w 0x3f5a10ac1bb03df 0x1ca435f892b049e 0x435e89971362 0x71c451425f82da) (w 0x251c498808b04eb 0x84c1c9832a84ef 0x24ac65d8dc907ca 0x23ac45f89430d7e)) (q (w 0x97c62b81f10d7a 0x5b40bf8acf0d92 0x3c0a0bfc0230476 0x19e469f8537182a) (w 0x97e1ea88088427 0x25da109c7350425 0x9242ec8213017a 0x20241508ec2817b)))) (q (q (q (w 0x132c2b683d50e46 0xe847918bd91a66 0x9247a589a48493 0x206453981b7117a) (w 0x226c35886b70d92 0x41142098307057a 0xcec4bb899f170e 0x13e479381ff020a)) (q (w 0x239c43a892905b6 0x8c0bf80bd0d7e 0x9e627a82498002 0x1c843278dbf0cfd) (w 0x6dc43083a10ace 0x21fc635881f1026 0x1ca450b862b17ee 0x1b7c4428d5115b6))) (q (q (w 0x21a443285370002 0x1b2440c83c3050f 0x9e4278887110fe 0x2f435f82490426) (w 0x2f60bf80230002 0x3a72124c3dd1a8d 0x42c6294279861e 0xa640e3889b0a8a)) (q (w 0x250412489770796 0x24a40ff88e704f2 0x2502124c0010d7e 0x7c40f9c8bd03e6) (w 0x24a412489a518ae 0x92600086c90d7e 0xf2c73f81ff176d 0x174c2ec899f12ee))))))) (q (q (q (q (q (q (w 0x26a2124c0010492 0x26a213cc9e10236 0x38c44a64299822e 0x38940e380e50116) (w 0x436f82790532 0x396364881913c2 0x24944c28e1d112d 0x39429b81c709e2)) (q (w 0x12449240e58492 0x128c13d404989e2 0x3ec213dc925108e 0x17c0e8827b0216) (w 0x343c0e3815307b2 0x133c70c427b81c6 0xf0c024827b0b5e 0x3940f882770ca2))) (q (q (w 0x20643ba8a730d7e 0x92410986c91046 0x12605e802302fe 0x124072c4f11905) (w 0x5fc05e82490426 0x2f61ed80498046 0x402480cf1331 0x7dc17c87f4819f)) (q (w 0x2a9c15e87e701f2 0x25146e4832f1d9a 0x5fe47781110236 0x1afc49681c71381) (w 0x266436f89bb0e52 0x7c606780490002 0x227c0458c851289 0x1afc496817f038e)))) (q (q (q (w 0x1ea40f88c571182 0x8c06786c91046 0x84c072408b8092 0x1244cc808b017a) (w 0x1aa011c0010046 0x16c1fc40498586 0x2a9a035c5bf0b82 0x358a045c6f11b12)) (q (w 0x40a840bd8716 0x3f5443540cf8046 0x54635e8fd681cb 0x1cc39a824f02da) (w 0x71c445417f979e 0x22bc6808fc083e3 0x71c65888868493 0x134a13bc2dd05fa))) (q (q (w 0x141c48e427b9b86 0xd1c4544299915e 0xbb629b81bb038e 0xbb217cc2c11be1) (w 0x1172176ce6d0826 0xdc2187c8850e52 0x3f0408884d30aae 0x21941af8aa7075e)) (q (w 0x3fd21a3c2c105ba 0x2334483891d0e52 0x1b1c70d8fde86cf 0xe161bb815086e3) (w 0x1e440388a39048d 0x2b847d586c91046 0xdc41c28c1b03d2 0x945e786c702da))))) (q (q (q (q (w 0x21fa1b8c17f00e6 0xa62187c867061e 0x392c7d54299919a 0x6ec14c81ef070b) (w 0x1dd40118001061e 0xaa0f7c6c91046 0x844728806903ea 0xaec51e841f0e96)) (q (w 0x5e40bd902d087e 0x393c1b4836302fa 0x206c410838b1ae6 0x208c3c887a90f6a) (w 0xae160881f1026 0x10fc3158edb1479 0x5e40bd86fd205a 0x2c54138836302fa))) (q (q (w 0xcb41c08e9f075e 0xb74119813d068e 0x6dc430802b10d6 0x217c16084610086) (w 0x21ec438887f1002 0x2084433887710ca 0x278441187b51036 0x207c409881913f2)) (q (w 0xae363861d0d92 0x87a0bdc10b1fbd 0x1d443c1862f052e 0x11840328aa30e9e) (w 0x44c44e88a30582 0x1e440388153038e 0x204c34b881913f2 0x208c3ba8061103e)))) (q (q (q (w 0x5ec1c28fab0d92 0x43408581ef0056 0x5fc1b880e301f2 0x14dc01185ab000e) (w 0x1b244118775179e 0x342003c073004a 0x13c400340258466 0x9ac6a2400780e6)) (q (w 0x404c0af402b84da 0x2f3c01180070bfe 0xbec12b406180e6 0x12442e288d3009e) (w 0x351415a8e950cc6 0x1bec27a8865009f 0x288c0158ad50bfe 0x2fda032c7350a6e))) (q (q (w 0x1ab477884f510ca 0xac56a85ff00ca 0x19639a85371446 0xac56a85ff009d) (w 0x2352027c7351446 0x34600a81e7067e 0x13c3318f870b81 0x2f4068804f9a8a)) (q (w 0x2b5403286c91032 0x1cd451180610056 0x14dc01184cd0bfe 0x1860038bcf00e6) (w 0x44e12b82fb04b5 0xd8c240902d1479 0x1a140be817906d2 0x208c3da881b1ae6)))))) (q (q (q (q (q (w 0x57e40f88131db6 0xddc0bcc1c7110d 0x71c77f88a882fb 0x5f61bb81bb02fa) (w 0x14dc0be8a2d1669 0x5b40308bcf00e6 0x5b43648819017a 0x5f61978de480c3)) (q (w 0x25320bfc3770429 0x5fe0bf8a2d116a 0x5f47368e9f02f1 0xddc56a8fd5065e) (w 0x5e662b837506de 0x5fc0bc88b503d9 0x14dc011800100c2 0x5b40038bcf00e6))) (q (q (w 0x186114817c800f 0x5b4003810b02a1 0x1e03984f1179e 0x8c2668065019d) (w 0x1c80489df00e6 0x23ac2f188de80cb 0x288c0158ad5009e 0x4024032814900ba)) (q (w 0x8c26689df0e6a 0x1c2e480730a6e 0x1bf2003c07309e2 0xae35886b71af6) (w 0x13e37e859f0611 0x2bc23c88630181 0x33fa02ecaa70116 0xc14137823102b2)))) (q (q (q (w 0x1bf435886d5162a 0xac415f885300ba 0x17681c891111ce 0x19610880690879) (w 0x1741208247075e 0x7a41df8bfb1c8e 0x168c2d088bd1c9e 0x18dc5da838b12e2)) (q (w 0x1c2c890390be6 0x7c4cd89570046 0x1e443d487b50632 0x20644fc89e11046) (w 0x17bc36488210f8e 0xc340bb80011222 0xeec09581a880bb 0x132c10384b501be))) (q (q (w 0x15b4699814d208a 0xe847918ba91bf6 0x1644266836f154e 0x418c88e7000e) (w 0x3cea039c0230da2 0x1a043278eb51752 0x1bf431586410c86 0x1b4446b88bd00e6)) (q (w 0x1744cf873f0582 0x239c00380230d8e 0x204c41187a9003e 0x24442f786c9103e) (w 0x1760bb800112ee 0x2c7c5cc81310775 0xcc43748aa70d72 0x25043818dc505ba))))) (q (q (q (q (w 0x2022039c8e70b22 0x81c58a85850462 0x168c6c088bd16f2 0x18dc5da838b12e2) (w 0x239c2c890390be6 0xddc011800700e6 0x26f2045c0011136 0x190c46b88bd1d6a)) (q (w 0x1cfc3688d810c82 0x17444d83770116 0x208c3d488e70d8e 0x1b2440c89f913c2) (w 0xc6403989110bde 0x8c003801f12ee 0x194123405d8002 0x1962f78d730482))) (q (q (w 0xac415f8b090d49 0x393c1df8e4700ca 0x33bc1c585a103d2 0x164481c85f30cc2) (w 0x1ea43da899b12ae 0x20843e388230f22 0x97a045c5ef0d92 0x13242d385cf05c2)) (q (w 0x3c8c593826f040a 0x19ac46b88bd1d6a 0x1b9c44d808b0e7e 0x15045ec86ef0de6) (w 0x1b1c039805d0a8a 0x239c01180070b22 0x208c3d48319003e 0x25dc48885ef0d92)))) (q (q (q (w 0x1b1c26685030002 0x41421d887480bb 0x176000831900ba 0xb6c12e807d1011) (w 0x2f40f940738676 0x206420c89a518ae 0x17a403988750d92 0x7fc745899f0b46)) (q (w 0x416c77683191e56 0x239c4bb805d0bf2 0x8c00385910002 0x306c015830480bb) (w 0x1ce1ea85a68057 0x338c1e086e50b4d 0x54617f808b8702 0x17cc31b8f971de1))) (q (q (w 0x3f7c433416d8b22 0xc341a4841302f3 0x17406784f50d8e 0x21fc1608d7282fb) (w 0x2ca46b9417f850e 0x5f40bf82ed038e 0x2f0436488230f6a 0xc341a4841305d6)) (q (w 0x33c01184f50d8e 0x1cd40b6417d80ba 0xd7c553817d03db 0x17406780070046) (w 0x1b1c18683490056 0x17406784f50a6e 0x37c0d7402b800e 0xf5426984cb0a96)))))))) (q (q (q (q (q (q (q (w 0x44409b813d1002 0x21841c08dfb1f82 0xb0416e81b7075e 0x133442f887f10d6) (w 0x278441187b50b22 0x33c27a81791032 0x14dc0b68bc10d92 0x37e011800700ba)) (q (w 0x5f606783771fa9 0xbec088827b0205 0x221c4518cb11f82 0x6ec0be82dd038e) (w 0x1f1c409817901be 0x2064410881f13c2 0x14dc0b68bc10d92 0xac011800709ea))) (q (q (w 0x2a9c1bb836f06be 0x1ca06fc05d019e 0xb741244073840e 0x219c1b3890718ae) (w 0x5b61b088608207 0xb7458f81b71002 0x1c2c8885f10d6 0x221a0f9c023019e)) (q (w 0x2c7c0e3801d06c2 0x7cc0dd817d05ba 0x37c37886e900e6 0x13d42c88377154e) (w 0x8c003805d019e 0x31241dd40df8056 0xe545528d01163e 0xb7413788af0daa)))) (q (q (q (w 0xd9c483810318ae 0x8c003859110ce 0x18440b641038a6e 0x1dfc00480cd1002) (w 0x21ac2d58293008a 0x18ac2cd8f308013 0x2413786d50dfa 0x9040348063041e)) (q (w 0x21ac16082dd048e 0x8c2c8887f061e 0x20640f4853709da 0x207c40988230f22) (w 0x81c08183b10d92 0x260678007040a 0xcb42c2813d0fc9 0xb740e38e9f1146))) (q (q (w 0xb0410789471186 0x1c40dd82470486 0x208c3c881030012 0x7a410282070d92) (w 0x37c2768c1b1782 0x13d429b86c70056 0xae003805d019e 0x1dd41c281ed02fd)) (q (w 0x17bc36488230f6a 0xbac1af8aa702f2 0x38c011800709ea 0x174067802b0216) (w 0x18e0bd8866808b 0x1940f48be702bd 0x21fc02182c108c2 0xe1434b880110be))))) (q (q (q (q (w 0x1e444098e4f00c6 0x207c3da87a90eea 0x1b241c588231032 0x1142768bc103de) (w 0x1b1c18680dd0692 0x38c00384f50a6e 0xac085810d01f2 0x3752021c05d019e)) (q (w 0x21ac400822f172a 0x71c13b8890808b 0xbf455380450376 0x8c003859105ee) (w 0x33c085810d01f2 0x1784045832c808b 0x8cc0db8861027a 0x24400885f05ba))) (q (q (w 0x3e42c886c710d6 0x42c07181ef021a 0x2f04364881913f2 0xac021804509da) (w 0x14dc01180cf09ea 0xb8a004c05d000e 0x8cc16e832902a2 0x324444888870bc2)) (q (w 0x1c40a981c70222 0x27e400481bb02f6 0x1b2441188190eea 0x1142768bc103de) (w 0xac071810b0086 0x14dc2c886c7099a 0x1c02e80cf09ea 0x31840f840098046)))) (q (q (q (w 0x1b1c00481e110ca 0x2602e80cf09ea 0xc341a484131f55 0xae27a88710d8e) (w 0x1f4a021c3771f55 0x83c1968137027a 0x81410382411d3e 0x11616e88df03d2)) (q (w 0x1e440228c611f55 0xb0462b88231172 0x2f044bf89850d92 0x24f402184ed145a) (w 0x2448688710056 0x1c36380cf09ea 0x3aca004c05d0a6e 0xa8412b402b80be))) (q (q (w 0x9bc5c089e9008b 0xac666406395aa 0x20ec15880af0226 0x1ed43e381cb075e) (w 0x27fc411882110c2 0x221442f86c90716 0xae1bb835f0816 0x206436481c70119)) (q (w 0xefc0158afd017a 0xdbc56a83771d16 0x3942c885f91dda 0xeda015c377154e) (w 0x18e17082df00c6 0x86c665802b009d 0x13d48228537099a 0x17410985a30832)))))) (q (q (q (q (q (w 0x33c0ff8e8b00c6 0x242fc905b1dda 0xae01180070b22 0x18c2d186ed0d71) (w 0x17e477681ff1d16 0x1e412b40658b22 0xebc0e582b11076 0x22e36488230f6a)) (q (w 0x22c1b483630cf5 0x207c3d488131db6 0x217c364838b1046 0x21ec20583ff004e) (w 0x9e0ff82eb0476 0x2bf41c5831b04e9 0x17e411d85ab004e 0x3a74072822b01c6))) (q (q (w 0x42c26083b700ca 0x84c20c802b01f2 0x18ac7458eed20b6 0x17e42c881ff0b46) (w 0x17400480cf09ea 0x1e7a013c023000e 0x2f448186d11a76 0x3442f486c91032)) (q (w 0x13340138d3f10ca 0x16440ff90450bf2 0x17400480cf09ea 0x13a013c023000e) (w 0x18c2668ccb0086 0x14dc27a887120b6 0x3bb402e81ff11be 0x240678e8b0bf2)))) (q (q (q (w 0x9c01180070b22 0x240858faa8013 0x33c27a802710e2 0x9e27c800980ba) (w 0x2e0469983ed1ed5 0x1d425a84b30776 0x208c3c8804910a6 0x21d437786e50d92)) (q (w 0x7c488900f133e 0x10dc0f481e10002 0xf2c2d086370fe2 0x33c10385910bee) (w 0x1c01180092082 0x600484f1004e 0x1e00084fb2041 0x2c7448b8a951239))) (q (q (w 0x262668911122a 0x21e200fc1d51515 0x480f402383aa 0xae7ed8884804f) (w 0x7e003801f204d 0x220439287310055 0x10e7d088688057 0x407a003c007003e)) (q (w 0x126000801f89e6 0x1a027c4f31101 0x13cc49940498092 0x1e00080070092) (w 0x93c024c0011d79 0x17600080071342 0x13ec032cffd10e9 0x176003824f00ba))))) (q (q (q (q (w 0x17412781d51691 0x47f7405d800e 0x2a3c4a480759fee 0x1c9c4d0891913a2) (w 0x1741ee80070e62 0x165c6f4408b8002 0x1f1c40782410802 0x1ff43fd8a730f22)) (q (w 0xb041ee82171562 0x272424180751292 0x1c4d089ad1232 0x1d60458d370002) (w 0x2d22015c02b10e9 0x2504199808d8826 0x13ec015875703aa 0x34dc03a87250012))) (q (q (w 0x41ee805d0116 0x13ec0114009800e 0x244db80239332 0x72444b40098002) (w 0x13ec0ea88708057 0x244bb80011302 0x2427a88808013 0x93c45281c70002)) (q (w 0x2202003c001000e 0x13cc003405d838e 0x385438340078012 0x120423e86310f92) (w 0x20d46d78681184e 0x3ccc53987f9101e 0x27244e882c10ca2 0x26b448c89b71a6e)))) (q (q (q (w 0x1ca44b489bf1302 0x2400387330e6a 0xddc13240078002 0x475e85450216) (w 0x44d080271266 0x3ac1278ffa8013 0x1cc4013c00709f6 0x13ec075824f191a)) (q (w 0x1d60048731000e 0x22e0e781d71079 0x3aa066c4fb0011 0x22067c24f09f6) (w 0x33c6464027804e 0x1c004802709f6 0x214c2dd889a804f 0x3ac43a81d1038e))) (q (q (w 0x1d603a8007019a 0x3fec066c6cb0825 0x13ec00380eb019f 0x26004802700ea) (w 0x104c490402789e6 0x71c3e788a480eb 0x9c00380eb1102 0x1e00484f50002)) (q (w 0xa9c2de846f0ce5 0x1c843578fe909c2 0x3cfc36740098e3e 0x1a02013c603066e) (w 0x4345c940d18582 0xa24343864881bf 0x2bc460684ad0b36 0x2eea072c4db1762))))))) (q (q (q (q (q (q (w 0x1cc447841038cc2 0xb042eb8b668227 0x268c39b89ca82a3 0x5b62f68d2082bf) (w 0x268c0bdc4f11305 0x16fc02d823482fb 0xaac1d2417f8b82 0x7940f386b88397)) (q (w 0x7440dd883e83db 0x7c602d832c83df 0x7ce480808f04b5 0x6440c780350151) (w 0x171c0f19028806b 0x14c409141f58b22 0x8462ea8dd88247 0x16fa10ac4dd07f5))) (q (q (w 0xcb212ec66b07de 0x273a12fc2dd1dc2 0x1b4439f426d8d86 0x16fa13ac6ff0dfa) (w 0x373213bc5910bea 0x2c2a13dce3900b6 0x107a143c207170e 0x1aec3ea42898a3a)) (q (w 0xad624387d68533 0x336a15dc5f50b49 0x99c11788270556 0x175c51b816c85b7) (w 0xbb6069814485c7 0x24e217bc2331a31 0xef2187c3370c06 0x8a412c853b010a)))) (q (q (q (w 0x1a9212cc181066a 0x449343198c9a 0x219427d88fa8637 0xd1e31b8cee867f) (w 0x98a0f6c4b103d9 0x79e0f381e3002a 0x4131c6bb11fd 0x7b21b1c8e306c3)) (q (w 0xd8419f41ed8da2 0x6427487ea867f 0x169a1b0c015001e 0x1c9c5be43678c82) (w 0x190425c43698da2 0xdc62a38a130dfa 0xcfe432833f06c1 0xd863908d2f0e81))) (q (q (w 0xc1a1c2c1d5067d 0x78400a81e51922 0xe3636b8c9c83c3 0xe4e1c284f311cd) (w 0xd8c1c284e311cd 0x6400783931056 0x5045c84363802a 0xe4e35d882a870b)) (q (w 0x34cc0ea84e91981 0x108c213842b09c6 0x3f0454343a586c6 0x19d21d6cd9f0dfe) (w 0xf062e185bf054e 0xa621edc09d0315 0x200214cc82b0002 0x13cc69984fb03aa))))) (q (q (q (q (w 0xd8c2158423084e 0x108c1d2898d0532 0xa661b1842b084e 0xfbc35c85170035) (w 0x17cc6ce43e38b22 0x81c0398c1b0b4a 0xf962c8821b07aa 0xfee17d8aed0b4d)) (q (w 0x132c35784b31e9d 0x3ac17f82fb2092 0x349425a8b3c87ff 0x19bc0a683fe8803) (w 0x1b54369826f03ea 0x14dc39f440b91f6 0xffc37e86f90cd6 0x170c2f9859d0b36))) (q (q (w 0x2c7c41582330b8e 0x81410385910816 0xd260ff834905f6 0x97e47d8e9f04bd) (w 0x81c4158233206a 0x102e36b879c87ff 0x94e197822704a5 0x420cc6bb1105)) (q (w 0x10ae0988e28883b 0x10d627d84f31a55 0xfbc081443793a2 0x32c23580c08207) (w 0x10f631c85a08877 0x1aec4e9443f8c0e 0x26942748fac888f 0x15c64d445789c6)))) (q (q (q (w 0x150c298801080af 0x34c06c818a88b3 0x5d6287817488b7 0x12941f6807b082d) (w 0x117e2f78df088bb 0x115c4ca8001088d 0xdf40c94437886e 0x10c41e2437d831a)) (q (w 0xaee2c882ba878b 0x38da218c3d51cf5 0x2b4541878f0536 0x164418e8276888f) (w 0x115e3978c24863b 0xc6e18d86bb1269 0x118621084290a91 0x35aa1c6c4290719))) (q (q (w 0x2ea235c4250a7a 0x13dc00340bb855a 0x11f624f8f8a88f7 0x137416d8b6519b5) (w 0x11fe0b281ae85b7 0x932244c5511bfd 0x16e2df85c100b6 0x3932126c1630315)) (q (w 0x123e0a6848b8c72 0x13a443484e31f41 0x128615886a48933 0xfe205dc4750175) (w 0x1c8a25cce3904f6 0x18ec72644c99b52 0x19942b78c1c899f 0x6c40b18a5289a7)))))) (q (q (q (q (q (w 0x17cc08144ed8356 0x13fe03b83de8207 0x1b22282c69b0195 0x2fc2283c7091422) (w 0x14c4571451b82d6 0x148e2988f488a3b 0x14963648d971045 0x3292295c3d51861)) (q (w 0xaac54d453b8e4e 0x1536368871f1ace 0xd54825454f8e4e 0x15f615586748aab) (w 0x15fe2c885f91dd9 0x165e48d83411105 0x16b61a6827f2095 0x21fa2dac5ef0d91))) (q (q (w 0x220443385ef056a 0x172e20e88808b77 0x13cc27185cd90e6 0x119418c45cf89ea) (w 0xb240ee88d30842 0x139c0ae86b51966 0x57619e84f70c26 0x7761fc846d1911)) (q (w 0x399a18cc3ed1c59 0x113c325850d1aae 0x2c7c2d082050996 0xf2c82084b501f2) (w 0x164418c83cd0faa 0xc843a943ed8bee 0xcb22f0c2dd060a 0x8bc5b585e38556)))) (q (q (q (w 0x6c5dc83f88bff 0xcb42378b650276 0x1b6c00985c30b82 0x12d435c8ac306ae) (w 0x9ac00c859105ba 0x3e42f0460584d2 0x1ae459e83530c0a 0x178616e8591096a)) (q (w 0x1aec02ec05d1149 0x184607c83088c0b 0x9bc10285a3051a 0x6416e8591045e) (w 0x18ec2be461f8bc2 0x9bc17f87170b46 0x17fc19683290d72 0x6416e80d301ae))) (q (q (w 0x17042e1846f0bc2 0xc2206bc5910c3e 0x188610285a3051a 0x188e3f886d30035) (w 0x1ae43118ca1153d 0x17fc09d80db07f2 0x35c310826f1f92 0x187c2e185c108de)) (q (w 0x164400980190bc2 0x1aec4c940d785ba 0x187e1c987d48bc3 0x12cc0a6843d002d) (w 0x16419683570d72 0x9bc16e85bd07f2 0xd8c2c88c6319d2 0x81c30f443d8cc2))))) (q (q (q (q (w 0x2c2c1db45bd8466 0x136c2de461f8b4a 0x8cc30f86370d12 0x164406b843d0b86) (w 0x187c61a85a106c6 0x164421e85c30466 0x187a21ec36301ae 0x16fc11983b9040e)) (q (w 0xd8c06b85910b82 0x188e10382988b7b 0x13042d2461f8c3e 0x299435c82050c42) (w 0x17fc1968b650e2e 0x187c11985c300b2 0xd8c06b82dd0b22 0x136c1c944c18b7a))) (q (q (w 0x168431b868907da 0x10f418c83cd0796 0x35c2c885bd0982 0x164406b861e8633) (w 0x17bc6b685b481af 0xd8c06b439380e2 0x35c1fa8e2c81af 0x272a06bc5910632)) (q (w 0x299436e43198d76 0x10941ab86450c82 0x10f625b8abc87db 0x81c00883d306cd) (w 0xf4e81a888086cf 0x20ea25bc49d0191 0xad64388867056a 0x130643885bb1075)))) (q (q (q (w 0x1ef22ddcd9d0b4d 0x30cc01483c50f12 0x1e444f087c708be 0x1b2441188191042) (w 0x2d8a2dec2c10726 0xb746e283311e8e 0xbec1bb85ba8bff 0x18862fa83d28b77)) (q (w 0x21cc4c8839312e9 0x4dc1dc4393921e 0x81474f832d00b2 0xc62314c2dd040e) (w 0x17d44e483198002 0x17cc4c780d70be6 0x2f2448e462f81ae 0x27e41d782c1115e))) (q (q (w 0x1b2441188190f6a 0xe04532839b07a6 0x343c40c463184ce 0x17d42e483d30d92) (w 0x4441b185ff07b2 0xb7406b85b9065a 0x16ec0b981ae8c6b 0x18d409b83b907aa)) (q (w 0xfe4210842908e2 0xc9419684df00b2 0xb742c8826b0c62 0x17e42fa85f70b92) (w 0x17cc1b185b90bfe 0x5ce1af862f01ae 0xf941dc81370c69 0xbf402c83f90842))))))))) (q (q (q (q (q (q (q (q (w 0x17dc16e8325065a 0x2a9c2dc85ff0bea 0x16ee06b836302e6 0x1c41d787b10809) (w 0x267444089191302 0x18c416081788c63 0x81414685a7077e 0x16ec1c0834d04de)) (q (w 0x16441af817315be 0x17e42fa85f70b92 0xd8c2dc85ff07b2 0x246a0b9c62f01ae) (w 0x24640bcc0010d76 0x35c2fc85f50582 0x2ac14f45bb8c5e 0x20644f083e08c63))) (q (q (w 0xf8606b85c90d92 0x16f4441836b10bd 0x21821b5cbbf0762 0x7a43148247029e) (w 0x65c1b5810b0612 0xe044ce84d509a2 0x27840bc83e1065a 0x1b2441188190f22)) (q (w 0x172416e85950002 0x17fc1ec85f90bee 0x18bc06b83630b72 0x18820a7c5bb02e6) (w 0xd8c2dc85ff0c52 0x42c490419781ae 0x22040cb836b8612 0x17d416e8173029e)))) (q (q (q (w 0x35c1b185b90bfe 0x11c0e380ec829f 0x1a0414b821f0006 0x1ef4315877d0ed2) (w 0xa41e285a70f72 0x2b046f88c3303d2 0x1dd43c887c71026 0x1b244118821103e)) (q (w 0xe4c1608071077e 0x243c439899112ea 0x16ac2ca830d029e 0x17dc2e482eb0b22) (w 0x17fc1ec85f90bea 0x18bc06b83630b72 0x143422780108007 0x5c2023c52b00e6))) (q (q (w 0x132c2d385430c52 0xf8c28b83cf07da 0x4ec6928401065a 0x296435c80470772) (w 0xc1fa83ef0962 0xd8c16e85910b72 0x15cc0b8400381ae 0x132c2a085430dba)) (q (w 0x11e28b84b1079e 0xde4321854504e9 0x15c40fa86dd02e2 0x11c00d84730ade) (w 0x1004270851709c6 0x17d42f9813b1a4a 0x12c435c800301ae 0x3672023c59105ba))))) (q (q (q (q (w 0x1cc18486eb089e 0x15f2076c52b040e 0x171c19684730e2a 0x53e0a1823309c2) (w 0x11a076c10d01d9 0x53c07683a501f2 0xb742c884b10d72 0x11e00180d70be6)) (q (w 0x3b610283750611 0x9bc0fa822f0bc5 0x53e001836305ba 0x5ce0e881c71079) (w 0x1e343e28813056a 0x215a0cbc05d1886 0x32c2e7819703a2 0x15d439087410b1a))) (q (q (w 0x5c40a6839f0cd6 0x9fc14580910b4e 0xcc436e828d06e6 0x81457580ed0612) (w 0x34942008517029e 0x17cc2fb85c905ba 0x3406b85f90bea 0x164458f80f90026)) (q (w 0x65e20e887282e3 0x7d210fc1ef0b99 0xa5e1a9826f172a 0xd8c16e8a4515d6) (w 0x164458f80f90006 0xb041c7899c856b 0x219c43f8861110a 0x233c4bf43939102)))) (q (q (q (w 0x140c6f084791b5e 0x1ce428884cb077e 0x12d41bf86dd1942 0x20843e3835301f2) (w 0x6a1d2c81f1026 0x24721d8c6d3208a 0x92648782490a02 0x9bc00682dd074a)) (q (w 0x20644fc836306a6 0xe943649034874b 0x70433783930762 0x171c327836304de) (w 0x49c09b80030642 0x17d42fc804702e2 0x35c2e485f70be6 0xbec2c88b1f06a6))) (q (q (w 0xa2c06043a5856a 0x2441d283b184fe 0xc842e380bb001a 0x4c0018591056a) (w 0x5c40938137043e 0x17dc2fa85f9008e 0x161c31842b581ae 0x132c28185350a72)) (q (w 0xad4184859d040a 0x17d42f982dd043e 0x24409b84b5008e 0x4c2fc8171024e) (w 0x3e400680d70bee 0xa7c0f784c0856b 0x2ac3c887c71026 0x161c4118821103e)))))) (q (q (q (q (q (w 0x140c36485350a72 0x167410286210996 0xb7415a835f0612 0x11c2fa85f30b92) (w 0x49c0488137096a 0x17dc00985f902e2 0x5c607c800d01ae 0x19d215ac6d90381)) (q (w 0x14a21d2c6dd0852 0x8cc2e383a50dae 0xa341fd8073076e 0x9a4102830906e6) (w 0xd8c16e859104ce 0x5c400180d70be6 0x10240dd88b8874b 0xe8e1d1897487c3))) (q (q (w 0xf841d180710491 0x37844fc87c708f2 0xdfc40c88210726 0xc24364813d06be) (w 0xefc2ce8503076e 0x109428884cb07ca 0x53c13786dd1942 0xd8c2fc85f70b92)) (q (w 0xb7435c8171008e 0x17d42f987390b22 0x333410f424981ae 0x109c2818539027a) (w 0x11d42ce82070996 0x32e4184832d0842 0xd4c1ab82d50cea 0x171c15a824904d6)))) (q (q (q (w 0xd8c2fc85f50bee 0x11c00180d70be6 0x164416e86b902e2 0xd4c31183088493) (w 0x9242db823303ea 0x5c400180d7074a 0xcc42c882dd0d72 0x26342a084ca8493)) (q (w 0x7d4137866f029a 0x1b4c36a80ed0002 0x11c00183630492 0x9262c882dd0d72) (w 0x9bc822866f10dd 0x1b54076834903ea 0xd8c16e85910da6 0x11c4c883310006))) (q (q (w 0x97a1abc0d70bea 0x6ec21288c507ca 0x9bc2db866d0dba 0x2204001836303ea) (w 0x97a1c9c0d70bea 0x81c310882b0466 0xe941c983530612 0x17d4198824906ae)) (q (w 0xb7435c817101ae 0xa5c18242498b22 0x164435c824915d6 0x926001836305ba) (w 0x87a12fc19d1bc1 0x140c12f8cc911b2 0x36744368543088a 0x61a10fc37f0e72))))) (q (q (q (q (w 0x169c10f8367208a 0x12cc0a6836305f6 0x87e2a086fc830f 0x1aec4c98c571105) (w 0x218417c88b884bf 0x1e4412f88af1186 0x188410f86c91046 0x10dc1dd813d002e)) (q (w 0xc240f482070b36 0x2e543378331030e 0x7d40a7826f0cda 0x17dc2e482dd0b22) (w 0x17cc1b185f90bea 0x5c4023800301ae 0x61e12484b30d5e 0x40fac6bb118d))) (q (q (w 0x6ec0cb42979176 0x18840238297008e 0xdb449042f981ae 0x17d416e83ff0612) (w 0x35c2fa888101ae 0x229a1abc18702e2 0xc241b686bb038e 0x2b144c743678002)) (q (w 0x2b1443f437f921e 0x83c1bf836710ce 0x114c020805f065a 0x1e4402385f9040e) (w 0xeec03986c91046 0x9240b882dd004a 0xf3c2c885f306c6 0x368a1bfc0d70b92)))) (q (q (q (w 0x4c417c4393840a 0x19d4532832d004a 0xd8c16e82330b8e 0x108400180d70be6) (w 0xf3c1c9818704d6 0x34443f43a38b22 0x71c44c40d190ce 0x204c0688367074b)) (q (w 0x1b242e3881f0c9e 0x3a7c1b6837f0642 0xbe4184862b06ae 0x371410380731726) (w 0x9240c383a30776 0xd8c2fc85c905ba 0x11c00180d70be6 0x16441e7839302e2))) (q (q (w 0x9417e816e81a3 0x19d436c8a65064a 0x8cc1b182dd04d6 0x218412f888482df) (w 0x315c4e8424983de 0x9244c88881118a 0x41142228453018a 0x1445ca82ff0b4e)) (q (w 0x9bc484813d0096 0x171c0b781c1029e 0x41408584230466 0x17d416e80d1021a) (w 0xc06b85f306c6 0x10942108171008e 0x3462c883cf0726 0x53e00b840b0af9))))))) (q (q (q (q (q (q (w 0x71c4d28de11151 0x46d787390906 0x265448e89cd130a 0x5be364881f1026) (w 0x1b2440c89f90e0e 0xd24553836a8493 0xd8c00182dd00ea 0x35c2fa80471322)) (q (w 0x26846f088a480eb 0x1d439c81d5038e 0x11cc33584690492 0xb741c082ab029e) (w 0x3442f985f90b92 0x164411985c70c9e 0x17dc2fa80470006 0xe3c14b407581ae))) (q (q (w 0x32e4239816f0492 0x53e32790350cea 0x71c0b7c1bb110d 0x99c13581870216) (w 0x17e42f985c9029e 0x11c00185910b8e 0x9406b85f70bea 0x1d616e823300ea)) (q (w 0x53e335840b002d 0x35c2fa80750b99 0x8cc2e3814f008e 0x164416e80d10006) (w 0x11e0988b8e8007 0xe16e80030662 0xc24321836f030d 0x3714103807307ca)))) (q (q (q (w 0x3440018299021a 0x35c2fa82dd0b22 0x256478f400382e2 0x260a03ac2dd15d6) (w 0x41c14c40d18d76 0x5342d040d781ea 0x5c46c982ba82e3 0x61e2fa8591029a)) (q (w 0x926229844d19f5 0x2ebc56b87c302d9 0x5b6438887f0822 0x219c0b68bad0189) (w 0xb741a540c58c9e 0x7620b6c32d0656 0x2c3c1d341d981f2 0xa5e1e584ce84bf))) (q (q (w 0xbe621084250aed 0xbf635686d91ef9 0xe0a18ec5f50639 0x7b43f543498256) (w 0x5400780190002 0xd5e0b181ae83db 0x416a1b3d00d1f05 0x16410a436b8bf2)) (q (w 0xdbe173851a842b 0xa1a0ecc10503b1 0x17f422e4287821a 0xe0e259851c86ff) (w 0x1f2a1c7c36317c5 0x1c9407243938e4e 0xe8e006846a81cb 0x10e21d3c1090861))))) (q (q (q (q (w 0x17547a543e18bba 0xad635682b487c7 0xdc21e1c5d50785 0x39b403a43718da2) (w 0xf962ea8d1280eb 0x18a132c10b04c9 0x17644dc406383ca 0x17ac4e541e59306)) (q (w 0x2f44e943ed9236 0xfee35d894a87eb 0x28121ffc3c90915 0x163a200c72f0dae) (w 0x2992204c52d0abe 0x179448d440b86c6 0xa6c2e04431935e 0x29e221bc6ad1586))) (q (q (w 0x10e61fc801700aa 0x58422ec0110531 0x17bc48d446b82ca 0xddc0c9448b9306) (w 0x354c4bb44c18a7e 0xaec27b89871332 0x133e10383d509ce 0x250a268c7351a29)) (q (w 0x129c64a44d58d82 0x144662985a48a03 0xf1620383c50809 0x236a203c56d1ff1) (w 0x179c6e7451b8716 0x14a63a183c48a3b 0x216a295c5d71739 0x7fc49a458783a6)))) (q (q (q (w 0x2e8a2dbc6bf1746 0xec22dcc935040e 0x77461f81c1034e 0x256c10783811372) (w 0x1ac416f83150626 0x274c27c8c471306 0x44409789931b5a 0xc2c0eb885b02b6)) (q (w 0x1b1c47f85b9170e 0x208c3d4857b1236 0xbac005881913c2 0x75c42d41a78202) (w 0x69e0d3807f03bb 0x58c25d81250ea5 0x2b41378e670faa 0x3f447f80af0162))) (q (q (w 0x31a21d8c09f013a 0xaa41d089d30a96 0x23fc0c181890352 0xf643ed4189815e) (w 0x308c3ea89931c6e 0x6c46b981610a96 0x2f6c158829b0352 0x2b7c05781890182)) (q (w 0x208c3da88ff06be 0x62646380fd1caa 0x64c0c482fb0081 0x1c6a154c4430882) (w 0x13b42d683090d62 0x11a43a08a890362 0x23fc733849508ce 0x62c2d681a88977)))))) (q (q (q (q (q (w 0xd1415484bb02ca 0xc3436388ff02b6 0x231c06180c10af6 0x3162154c0ff0d92) (w 0x5941378e670406 0x62c0c987d502c6 0x12ee47f8adf13f6 0x12ec276c6bf1269)) (q (w 0x231c05680b1015e 0x62c56f84ec8977 0x12ec03f87d502c2 0x231c05680af11fe) (w 0x13b60ea88828977 0x13222dcc3f91935 0x231a264c6d702ca 0x15b438f45bb8386))) (q (q (w 0x15415745bd8dae 0x1562f982310b8a 0x12d43a981610b75 0x2cb40ee80770faa) (w 0x83c7b68e6683bb 0x72445387e10a62 0x38e408d89d30aa2 0x103c4a589931346)) (q (w 0xc19184e509e2 0x1f5410484b501f2 0xffc14b90410106 0x122c21883cb06fe) (w 0x246c2ed89b907da 0x14341708d22881f 0xf3452c8ce50faa 0x12cc1e5859111fe)))) (q (q (q (w 0x14c40e488a68a1b 0x1434104803b0646 0x105c1f38e670966 0xffc1bf840f02fa) (w 0x172482083cb052e 0x176c4dc85ef0862 0x246c1f6848b094a 0x161c24584f91106)) (q (w 0x5f624584f91106 0x122c0be84f11345 0xa5e298832282fb 0xdfe1918a9f1c05) (w 0xed60be83b50d91 0xaa21f3c4f51345 0x38da154c17d0976 0x1f5406482a308ca))) (q (q (w 0x5842aa826f1cce 0x6ac0d8835502ca 0x27c04b809d0762 0x73c42d88a70552) (w 0x55c08288ff03ae 0x38bc1da88c702b2 0xf9c27489930292 0xd5627d89cf0676)) (q (w 0x399c107846d1c6d 0x274c3ea853117ba 0x68c73b8d25031e 0x15d422343ed91fe) (w 0x58c73387d504de 0xfb40d4851302c2 0x25c04e83b10312 0x216c45382a9013e))))) (q (q (q (q (w 0x41447f81d7039e 0x231c0ac81570af6 0x264c0a48e2f076a 0x260c1f385b509d2) (w 0x273c19d891b09f2 0x56a0abc35509f6 0x69c72a818983ba 0x246c1da85b5118e)) (q (w 0x264c27c8983020a 0x273c1f3815709d2 0x37740c441a789f6 0x7760ab83e7020a) (w 0x25bc1e886b70041 0x62472a85ba8553 0x4142a181a70552 0xf9c59683e702ae))) (q (q (w 0xaa659683e68313 0x1ac40918f231ccd 0x39546d6896f13a6 0x1e5c46381dd0222) (w 0x13a44c983e713c2 0x4140d38f150312 0x18a0c4c1570552 0x16446a58307050e)) (q (w 0x2e8c2db85c903ca 0x99c0c488190d92 0x41415481a71e2a 0x55c27d89cf09f2) (w 0x23fc12f85ba80c7 0x18e1f380631296 0x1cfa0abc5451895 0x33612780cd09e2)))) (q (q (q (w 0x7a45a98c7f0575 0x1e2c1228df1041e 0x34120c4c0711532 0xb446bf41a7972a) (w 0x36bc0c4881083bb 0xb042418d070c9e 0x13cc02141898bda 0x9c26e8a748087)) (q (w 0x10e27d8042804f 0x24ca0f2c09d1635 0x10e24c80430636 0x186a12fc09f018d) (w 0xaa62d085a70402 0x3afa18dc7491031 0x1af44c843558ac6 0xed636280428763))) (q (q (w 0x33a21f3c0f91881 0xc2a1f6c5910be6 0x32a21d9cb850766 0x60e05781af0306) (w 0x1d21ffc65f1ba1 0x1aec4d7440f8662 0x20c406444318002 0x14c459b448b8926)) (q (w 0x12ee27d88768933 0x311a286c56f17e9 0xa622aac2dd0662 0xa622b7ccdf01e2) (w 0xc7207bc10901ee 0x4ec14c431d8cbe 0x18c44145878286 0x16ee000898a8b6f)))))))) (q (q (q (q (q (w 0x26222e6c001130d 0x1b0c02145e38002 0x168c1e7864a8bcb 0x17de2fa85910576) (w 0x25022fec4fb1fa1 0x16c35445ff89e6 0x188e53685e48c43 0x13b22fec5fd0bfd)) (q (w 0xc2f2462989f6 0x243a314c6290bcb 0x61c660462f8312 0x18c627d8882830f) (w 0xb6a05bcedd016d 0x8a453a80b7004e 0x9e2fa8591066e 0x263c013862f12e9))) (q (q (w 0xc31480eb10e6 0x17f427d84f709ce 0x9e2fe86290226 0xb6e4c380eb0e79) (w 0x1794314c4f31345 0x261a2f2c5fd004e 0x179427d80eb09e6 0x17f4013800309ce)) (q (w 0x1b6c2858d22804f 0x179636186288a17 0x1ad451284dd016d 0x3cf43888325016f) (w 0x180c47e8229066e 0xc9405b832a8bfb 0x2de3018229066e 0x3ac195c1d510e5)))) (q (q (q (w 0x3dd2317c73d05b6 0xaf418184c504fa 0x13cc1b1873d0c5e 0x1ad427383630b5a) (w 0x10845b28a250d5a 0x2dc2fe82ab0afa 0x9c27b88fd066e 0xd3478942bd8c06)) (q (w 0x34c5a8826f041a 0x96c02583bd026e 0xd8c15e890104aa 0x289435a8b730452) (w 0x17f405b82ab16ca 0xcdc301802709ee 0xb5c01b8b2e857b 0x554098825b077a))) (q (q (w 0xaf412c8181025a 0x11d451286b516e6 0xaac2be8b651972 0x8a419b83630bfa) (w 0xaf627b80b70c06 0x96c01b80c305ad 0x604096815516c6 0x96e114836304b2)) (q (w 0x23f42798c0105b5 0x51406988b50c06 0x13dc05b83630b5a 0x13cc04582da85af) (w 0x2040168aeb0316 0x417c74f8b63005e 0x16b416b81370336 0x11c412d88fd06c6))))) (q (q (q (q (w 0x16426e83f908ca 0x180c19b84f7016e 0x3a14279873c805b 0x2d441068337199a) (w 0x9540f983b9026e 0xd8c12d802d1202 0x2dc47e8229066e 0xfe423884650842)) (q (w 0x16427b860309ba 0x954166808e805b 0x8a419b8603061e 0x604265846113ba) (w 0x10841b183b907ae 0x962017c4f707f2 0xba045cb5503f2 0x332404583b901a6))) (q (q (w 0x29ac0ed8397073e 0xfe4214802d1b8e 0x16426e86ad0d66 0x170466d89e909be) (w 0x13dc05b82bd14ba 0xd8c01383370452 0x8945cb402d8c06 0x3d842c28298805f)) (q (w 0x23e01384d48117 0x3f4205bc73d0c45 0x139c49f4181805a 0x250427d81808337) (w 0x24fa016c4f3005a 0x252c27384f7000e 0x6060168027011e 0x31e20edc2eb0685)))) (q (q (w 0x2e3c09e8b5116b6 0x7ce16e83331112 0xa62106c6c51311 0x2b7c5738a4305ee) (w 0xb7419983631962 0x9661ce8b708453 0x83212dc1d5133d 0x3ac44142bd81d6)) (w 0x75443982d78d86 0x60419980430672 0x5b7 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979533911),(1,127008962437301),(2,170982581846071),(3,1139536063473451095),(4,633902377990552206066352316566),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,125359426043957),(16,990907379897245849),(17,136904634531942),(18,8523251546600273862791),(19,136904701681718),(21,900805693891215385),(22,1121528264114118710),(23,9408884439712303276201),(26,66498447197157976588894352),(28,936857034120347781),(33,1474612),(34,72241877799447149084442760),(35,8523224525002509590663),(36,1139547055636357207),(39,123705259655192),(42,596759038545247553771170816135),(43,70126220951332925597876375),(45,71939646596776408280121521),(46,136349912072312),(48,1040435979809628329),(49,138550613057660),(50,123155772538904),(53,71939646596776410226475208),(54,9150485859658302169097),(57,1062975421308903557),(58,828762948898046100),(69,8117414156583860052102),(70,9335061408780781355033),(71,1121523313023098934),(73,900812294652559497),(74,131953274978448),(81,1139532766213562525),(91,628949711471168441463069810813),(93,131402243891334),(94,1860056470931300377),(98,21925189782162931568489490078293553299195324579864),(102,9372085532105062654109),(103,9482766001493779873889),(104,138551887863880),(107,99516339626118),(110,1491011),(111,1031425481885761669),(114,77078356174431381488050338),(115,76473081297118850762317849),(117,1139537711398584407),(118,9335083925129450070164),(119,8191345248066774179987),(121,14647106643980540108804),(123,10537312390),(125,1148557008502694045),(129,1085494519158989007),(137,9335174030110903541857),(138,170427993546777),(140,1117010368755073121),(145,140202430685341),(148,689133764974657566),(153,1139511323186667673),(165,99136086532888357612363801),(166,125908712800453),(167,77077839584555615481380999),(168,4169459615997910106153),(171,1139528916379541661),(174,2810232856300132929046583392310570332368117857),(175,9482761497890326970464),(182,74960411403106120388247702),(183,86871887806489),(184,8707908163813708087502),(185,10470162457),(186,995397782834733202),(188,92367097618472),(189,138553565610056),(190,1134999473396588649),(191,71939646596776408078729384),(192,1121528264114225206),(193,4888610422728648514998616997470353),(195,41376907172466382130741388430533492760),(196,616563963479319867582683881497),(203,117657945710616),(205,136901412175926),(206,67405731727066671241920652),(211,72241804080033096134967464),(220,86871888756833),(222,125354929758238),(224,631419243840446821342454792354),(229,1144045709810942134),(230,702645114417979416),(236,99515802632216),(237,833265997897203765),(238,1085469776657268881),(239,4848070369274782622717381442863238),(240,101167217795100),(242,8892267487368790024334),(243,1044962121505898659),(246,140204712419449),(247,10604380185),(248,7342659925882862485639),(249,42208100649955162628384386466270380167),(250,138549069291550),(260,810742502202318980),(261,1026915284316102788),(262,125358687567925),(264,99136086636478846428848196),(265,1139543212245655721),(266,126457260597399),(269,1031424932129874068),(270,10847144907794660253702),(271,1139548160517578940),(276,9187518980838741237917),(282,819750800968704134),(283,1035927981531660455),(284,1035923583082487942),(287,12618144956902162227225),(292,1121523316177870989),(294,6936818032266821402764),(295,140754468380829),(296,1035937876733272169),(297,55315034761450421757214855),(300,9408879910273146044591),(301,131956428636185),(302,9408884439714182652111),(303,7674768869354344947854),(304,631425893485965129096285642909),(305,16912769145),(306,68916889186249586876154013),(310,138555109081141),(311,102266259734690),(313,89464532510089730620424200),(314,76473708756679523212951740),(315,1121527164602982598),(316,15237474523479364001817),(317,1148550411634647175),(322,4787215711312213245700122248380584),(323,1044961019980849285),(324,1010196854899879905402200621122),(327,1067474069576982676),(330,66498151932146012046540932),(331,8449595189539579863188),(332,9798992004),(335,72543223797123918272233608),(340,5030631864259581138656470505128069),(345,8053768216),(346,77078282306397989200248994),(347,1842034377115516977),(349,1121523316177797284),(350,76473081513325723978498101),(354,38387564200843729929641992),(359,125354527105048),(363,8523206493555462152216),(364,1080987069898621072),(365,75264487748615220792926262),(369,2292184663154700393794777030926374),(372,837769598330101906),(374,7895918115861831000198),(380,1144037465621446861),(382,77078282310919730769502370),(396,131949516423255),(397,1697904891965784089),(398,9408961006405741748350),(401,1031445275041407124),(403,3854113441943198152676959230550089),(405,117657945514070),(415,1335320),(419,1139543212379906212),(420,6789117975588439728263),(424,548888),(426,9445881516150522347727),(427,8191210155471250104462),(428,100067639189659),(429,1153061707239088283),(432,77078171666487937311948990),(433,163),(434,1044961022799651021),(435,1080990365681393769),(436,1148557009375502524),(437,127008962322565),(439,968376734893375635),(440,9408979001010155659412),(445,594281345004146902877802709192),(446,76170444013856571673182348),(447,38053614029451592594238948911829237894),(449,1126021967331451037),(450,549710363957796167558068674705),(451,1819512527802261548),(454,9445881515601102094555),(455,77380587638373577205080233),(456,1396185707164459033),(457,77078356138415229255475362),(460,123155772080159),(465,8301958157964865077381),(466,117658213859353),(467,8449347462419258081413),(470,42540427899124553931712959405897261206),(472,136353803968598),(473,8560320677882342318244),(474,1474661),(475,887298196832829572),(477,950348591616016516),(480,76775645027646455489872070),(481,15237582624166085582921),(482,812186592599971412728172576772),(483,990907380501389460),(486,8560320698774204096645),(489,136350046290040),(491,1026932878649892996),(493,6936754980772325261457),(495,7674561686727914750087),(496,99135717629532080812924953),(497,13208440776058034905161),(498,34155954825249611298553864),(499,1135006621899997308),(501,1148554810352263394),(502,1085494519158710445),(504,8191322758109539254407),(506,124830962956175188397842457),(507,1035945575865450695),(508,963883583378350214),(509,138550679904310),(511,77077913371531361771774111),(512,1148550411634614491),(515,9408825870374541697174),(516,9445746396065931976861),(517,140200551833772),(519,824258247879999636),(520,900803498021822473),(521,139100570427549),(522,13208364209366677250121),(524,138548666638360),(525,77075699505508196780597405),(526,83571004596248),(527,15053020595190753755202),(529,923326993851793540),(531,932334193106534532),(533,824258248953766023),(534,65894242622850078675615876),(536,125352446558295),(538,17047691390),(539,631425288912419899384035377314),(540,4503224832614691859438760157749398),(541,932341889620869256),(542,1139534965237276850),(543,9187564042126802657476),(547,42207532655818064186521871503011676295),(548,1153060606586691772),(555,77077913376038260135559344),(556,121509860581509),(557,846763051743076492),(558,981897982155833478),(559,89464975092337560468619289),(561,33249297426092078395867158),(565,7600977380114030616710),(573,1139547610224590935),(574,77380587593332631518183569),(575,8191340761509711290510),(580,4685909891718998056985),(581,557135586046644744229106024583),(583,8892371100950639263949),(588,986391683158745236),(592,8892402629997261094961),(598,1148557009912176828),(599,77380587629366377950445736),(603,8301958167859664371848),(604,77077913371533560258347208),(605,136904499298328),(608,9335065910729531097228),(612,631421964071223011381980946589),(615,5050887035553782858534216700076057),(616,1139543212715417788),(617,1148557009375387855),(620,423386198426705951),(621,1153058409375260853),(629,1121526065091354845),(630,138548666663009),(631,1116994424628510761),(639,7674561691126296838279),(640,8892344049661161619596),(642,77682376290318932411252872),(643,572023680109625406),(645,8523427207879213932722),(646,9408956492909435781240),(648,8560320695475333529748),(650,262472305979671133941301526556),(652,9408852908469007302810),(653,4685936913317500477462),(654,89464237222577361335427080),(657,986375740105851020),(658,572023680109305878),(659,76473782543651417588211860),(660,54500457445390403898905619738776354820),(661,111225861386506744732450857),(669,140204713058509),(678,9445881522747390787746),(679,9408979020803647176866),(682,100617461989529),(695,564556275180358766081812250756),(700,42540427933789595410130326321989599390),(702,1144046262788145343),(703,1139537714687090857),(706,990895282786115731),(707,118209782145156),(713,15436906723),(715,9298280511169976664088),(726,105016045478050),(730,206716306792489),(731,138550612819992),(732,4706091024657542326584348369027206),(733,1139537163924217958),(734,1153061707037786271),(741,136349643104280),(742,1139533865389334624),(743,1843224),(751,138003474841748),(752,138552827387990),(753,1139536064412590180),(754,138555175993397),(763,76171514195261264894460068),(767,136901412257846),(768,572010484828921878),(770,136349912072317),(776,846776247694688403),(778,1153058409308160169),(779,572010484828921881),(783,70126147164347283568476294),(784,5192893617573409778599407530746038),(786,1148557009912447198),(787,846777897163571333),(788,138555176222816),(790,13577366650332836864017),(792,138555176222744),(793,1033125766064871907334),(803,1135039063399366828),(805,1135039063399170220),(810,38387564205347329960124464),(813,8523413689382341042342),(825,1080995317645164718),(826,1144046262788145326),(827,1144045712428351662),(844,9408979025202968649887),(878,1144052860663316666),(903,828762948898160788),(918,7674633757517367353480),(931,614090803742620131170341683364),(934,633901471333153050184327233708),(935,1823994134176776196),(936,1842008532686258180),(940,34155733401264832295256072),(943,1139531116677685405),(954,3547417),(955,1860038328989442073),(962,3350823),(965,3449129),(966,3481897),(967,42207532655818064223487422192606650504),(968,3547433),(976,163281637924886),(980,3547447),(983,571990141716267030),(986,3547457),(989,3252549),(994,3481929),(995,3514697),(996,14942340130748496445506),(998,14610298737421724516418),(1006,4685909895568966598718),(1011,846777347407683748),(1013,963850593599782998),(1015,1035913686403563617),(1016,9335097462319832735945),(1017,3514721),(1019,255046176679795866753950859272),(1020,3481959),(1024,684627416702812184),(1025,307042076661112988414421516332),(1027,136904230830152),(1028,1008886589873487968),(1033,3481969),(1034,569509848836932697064733999257),(1035,5172586445540940360443437576978594),(1038,71937838568131166416920721),(1045,1116972980930379896),(1047,314470926191642825358326612016),(1056,9335137996365679403184),(1061,631422264494694302494345109649),(1062,68915560935102388437680265),(1078,138554573168781),(1079,1117012568181407864),(1092,1121500773102297223),(1097,1139547611097530552),(1098,711652309847171095),(1104,1148557008301383839),(1109,1080967826297438376),(1115,711649014467035166),(1125,824258248953725061),(1132,8301958157414907936913),(1134,1035953269896061033),(1138,77380587593330983257620649),(1140,596759340149382546285063635079),(1145,572008833883758614),(1146,1148557009174143198),(1148,9408924968812025708689),(1156,1144046262788145329),(1157,5132011720999380514724000937722004),(1168,136349911810073),(1169,77380144857964065217847501),(1175,631418941572030871145016451222),(1181,1148541615004549255),(1192,1153061709319733421),(1193,12618036865012607426579),(1196,77075810226508334890238102),(1197,3800421132487614603286),(1200,8486529178192438960152),(1202,136900472274968),(1208,9335097462319832539309),(1222,981902380337037398),(1236,1540287703248609302),(1249,440756830163169145189180882972),(1250,42207877481547381159018756632776679560),(1258,1540287703718486089),(1259,828761848849604741),(1260,855785096552554646),(1261,6936804533563372576901),(1262,779213455781740692),(1263,1080989268317249641),(1265,1148557009375502556),(1266,9335097462319832735908),(1268,1071984270166614182),(1269,1720444884228038718),(1271,66498963570875804693971084),(1272,188579062997086),(1273,8560320698774472663204),(1274,210015244632119),(1276,3383679),(1277,6936791010669057171596),(1278,125357748363336),(1279,69824827285535),(1281,1148557009912430812),(1283,136349710483528),(1284,10268639304),(1285,8053653528),(1286,4827783005190447967763901656973446),(1289,1148557009375428796),(1290,34155954870293305429254217),(1293,31133566520765789206003734),(1294,9408668240539762811030),(1295,9408668240540568117398),(1296,1148557009039925468),(1301,210015244501047),(1306,9445872513899069612189),(1311,77078356138427326098120900),(1312,7932928714643804070023),(1314,103366442524819),(1315,7674768858908179153032),(1316,631407152995754114171500994708),(1318,9445872513898734067869),(1321,105015844151461),(1322,59546533321462762991394950),(1327,125354527137816),(1330,1148522920622260386),(1331,120959433859220),(1333,1148557009912398008),(1334,1153058409375244457),(1337,3383655),(1339,9335052421375286984858),(1341,1121498015665127448),(1342,138548666081304),(1343,170432825581606),(1345,628941247698974383220349649038),(1346,1044961022799585444),(1347,1139514621251829917),(1349,125354526547992),(1350,86871619936280),(1352,3449175),(1353,4685936918815998140441),(1354,4685981958111276752969),(1355,6789226077373397647508),(1356,3449161),(1358,572008833883758630),(1360,8449437548707872874653),(1361,89464347903039054343880729),(1363,1139514621721690274),(1364,31435539689723368883929156),(1365,1121496924677243037),(1366,3514711),(1367,2810167),(1368,108202661339699891323461673),(1370,125359358943328),(1371,9334881264245931221125),(1372,75262642718388286111776792),(1373,69825297047590),(1375,9445818464106941382829),(1376,89464679944432381115809817),(1377,1148555905367113890),(1379,2292169806059954773563903186337800),(1380,257515709381291302889053274120),(1381,9408839379524156366998),(1384,846777897297813668),(1385,136354744500320),(1386,1040433780048076967),(1388,1121496924677243028),(1391,851279847053607069),(1395,1121499673590669445),(1396,7379454324941129851014),(1397,828761849185280148),(1399,74959046177398833338679416),(1400,1121499673590669476),(1401,1121500773102297238),(1402,9335097462319832473764),(1403,103367843513964111937658905),(1405,1148548761561579679),(1407,1153061709319880894),(1409,136903023714438),(1410,9445881516149314019487),(1411,846826251026898296333595844695),(1413,1044961022799282309),(1415,1148518522441425049),(1416,9408965508355497320607),(1418,115461677083684206663426110),(1419,7674638263315883761806),(1420,123155906297881),(1424,6567757048903082606739),(1425,100615985537171),(1427,1148548761762881695),(1429,4868332964281059952613237246247048),(1432,594278926303840326245927731336),(1434,139653278580857),(1436,7010478906672111837326),(1437,99136086640974748803276808),(1438,124258908332187),(1439,6494042135699504857224),(1440,7674552683927042113669),(1441,76169374120719644240347284),(1443,1720444883154165815),(1444,123155772080153),(1445,1148531716178305178),(1446,7674638264415529607304),(1449,1121523316177813670),(1450,963857191877664901),(1451,8117414164280441471121),(1454,900799093062967305),(1455,9445881521098324426911),(1456,950360688592978068),(1463,9334881263145278742681),(1467,846777897163235461),(1468,626464157218722869561510830228),(1472,1044962122310688903),(1473,1153061708313157822),(1475,1022418282630906004),(1476,123155503644701),(1478,9445881505703953555615),(1479,8523224525002509566087),(1480,549700692145365843257385468049),(1481,8449437547608159715461),(1484,828762948898250902),(1485,314470925933311835585707646984),(1488,8191183131675536384150),(1489,16913301625),(1490,77075810226509984157679766),(1491,8117414159882394960005),(1492,9408965504507206557855),(1493,69824827088918),(1496,633902378470018916152197423266),(1497,792725353370058887),(1502,77078245372382394145038486),(1505,13208332683068834390054),(1509,125355601207437),(1514,1153060608666992797),(1515,455617249381100916695742120071),(1517,860283745827127432),(1520,564567155771016743521914953876),(1522,13577880060690827116592),(1527,7010555477762455486575),(1529,9445818456959444689053),(1532,1026918033095172228),(1536,10604445793),(1537,76473265944715673285705885),(1538,125358687854678),(1539,9445881522749269713084),(1540,233104988815454),(1543,6383334645262242160775),(1544,1080994217999245484),(1547,68916889231292180689494173),(1548,136354743689336),(1549,74960337607122626161082516),(1551,77380661434346622716108958),(1552,1148557009375445182),(1560,120960709066900),(1562,108312969494662),(1563,99135754568056224505602065),(1566,1013429776952729733),(1570,4464580466589988847624),(1571,828761849185206425),(1575,7932955736241568268447),(1577,124809335308436),(1579,69824827088921),(1581,8892262985418564313228),(1583,9408924968811890991249),(1586,1148557009375109293),(1587,1148548762098712766),(1589,206716307120201),(1590,227053312335894),(1591,210022760964190),(1593,8892262976071775912072),(1595,77078356138419626764943519),(1597,16710811672),(1600,136905304703000),(1601,1080990367828877417),(1603,9445872513895646904477),(1605,8855446076609772716231),(1606,123155772538976),(1607,1130504673687797908),(1608,99515802632220),(1609,564557484106178380711255556244),(1611,126459139039334),(1612,4685981958111478079561),(1614,77380661420845722727334094),(1617,8117490733720443977873),(1618,1153061709319905485),(1619,7674638264415529607308),(1620,8892267488468435869836),(1621,9445881521099196719263),(1622,9445881521099398045855),(1623,631425893781140035533712720034),(1624,8523224525002509770911),(1625,6789217068525882196125),(1626,6493970066010503446663),(1630,12101960372664677203976),(1631,12102005474083973177412),(1632,981897982155882520),(1633,936845489248256133),(1635,9408961004756541432034),(1640,9445872513900143747292),(1644,1860043277261791305),(1646,72846230123373860933148820),(1647,68915560935102388437680260),(1648,7674638263315883761800),(1650,120960977502356),(1652,8892375604550803300525),(1654,1153058409979633848),(1656,6641530511650326749316),(1657,1153058409979617464),(1658,1148554810352246968),(1659,6789108968389319204997),(1661,1121526065091354820),(1662,6457112614357020278920),(1665,1139547611097505976),(1666,69520245219352135872135336),(1667,1121527164602982497),(1668,1153058409308528824),(1669,633902377326298265033976938658),(1670,314470925933311835585707712529),(1671,227054990180374),(1672,1035925232349929606),(1675,8449437547608159789189),(1678,1540278906014588953),(1679,8781695141208057700527),(1680,111225344864159682557190192),(1681,1126026915805282482),(1682,99516138307731),(1684,1139547611097522360),(1686,227059285286982),(1688,1148557009375060127),(1689,1008926177124515936),(1690,77380144857966262831538351),(1692,9445881516150320775343),(1694,9445881505701805940886),(1696,6789163011584847675537),(1697,981889732597473426),(1699,4464580488032411901977),(1700,77380661434355418943291554),(1702,9445818456959444811921),(1703,9335137992517187502225),(1704,45943830283361617287807000),(1705,3800421132487614603289),(1706,27649843304),(1709,8707908164913420738729),(1710,8301967182757513912470),(1711,8449455562006065258644),(1712,9445881521099398504670),(1714,9408852910117267636248),(1716,9408663734191356371094),(1719,9445881514501254799550),(1720,9445881516150522241214),(1722,1153061706366836926),(1724,92369178075176),(1726,9445881514501254660255),(1728,1139548160517439645),(1730,1396185709312139289),(1733,123707272921142),(1734,8523395679382683246727),(1735,1612420065218322502),(1736,9335137996365948010660),(1740,9408970018003512787175),(1741,77380661416341023722627262),(1742,1135039063399170237),(1743,1153060608667254963),(1744,77380661380295180246335647),(1753,887310293809905828),(1754,8892253978219175354504),(1755,824258249356419222),(1757,8560329705974398263431),(1758,119687567288493311217205314),(1762,1031424932129742981),(1763,77078245444448234050519202),(1764,100617462030469),(1765,990907379897245829),(1766,1148550411634647206),(1769,1071984270166999175),(1775,210015244632123),(1780,13577312604388730732585),(1783,1860056472676524094),(1784,89464347903039054343864345),(1785,846777897163571353),(1787,4686017987458655248425),(1788,106390158108042179981795401),(1790,1661884893657489481),(1792,572008835561480217),(1795,1441214007326769193),(1799,855784546662424726),(1801,631425591512845717163984273598),(1802,1819524075560099884),(1803,633900261816956547207403921528),(1809,13577312604388730732561),(1811,67704494910301063121977368),(1817,824258248752439446),(1819,59847953106111429574983815),(1820,1148550411634647238),(1822,9335137994714801275044),(1824,1035923583082487951),(1825,104465954168995),(1829,84628017435285879810891796),(1830,1085497268072390852),(1838,54709649410832983379918876),(1845,77078356079875580388155545),(1848,111225344864159681416372293),(1850,631425893485965129097560735903),(1851,1148522919883980959),(1853,59243416400319521383055493),(1861,1040457421158785193),(1862,83572547641368),(1864,6494042131301458346120),(1867,6420241645857945133211),(1868,626464157218677831915835392145),(1870,1031427681043259561),(1871,860288145685758111),(1872,999886538518151231),(1874,59848285192545700758487175),(1876,981897982155915292),(1877,77380587552798587014054061),(1878,125354795368545),(1879,77380587633858429484122274),(1880,6678405983748827086872),(1885,1040432131384615062),(1886,136349911810145),(1890,8264965591174996852832),(1891,8818584112558756847766),(1900,549700692219197857197899096214),(1904,9150409306713055330424),(1905,616563963369094323334083297414),(1908,75566202455965444049256580),(1909,4706048928651060985213798170566822),(1911,9150301217023463555192),(1913,9150598491985956544632),(1914,9150598490336890331256),(1915,126458870415385),(1916,9150598493085333971064),(1920,9408956492908697215096),(1922,101167352012950),(1925,9408961000907847622825),(1926,55617266207344130883035289),(1929,6936804533563708219540),(1930,6789217066326523355284),(1933,5050894465311299326956853083291785),(1934,1013431426018943123),(1935,9371774752393350267028),(1936,74962182511230070920511590),(1937,1148555357825917087),(1942,596757225156504618829234905250),(1946,136349106503705),(1947,74959267587872811111186552),(1952,76171182140351089174880404),(1953,6752310067929776644246),(1954,8560226109437797523465),(1965,77380439942792452984569952),(1966,4848067889464883355353859535077400),(1967,963883583378350223),(1972,1121523316176773159),(1976,851279296895164548),(1977,6862963503626974257287),(1979,8412724196295184293984),(1983,8412471985919958523928),(1988,8191210140077751648279),(1990,77380587593326032367927453),(1993,8892267488468435869832),(1994,557121078272726585324201902213),(1997,77078356138405333248000157),(1999,810742502202318983),(2002,38387195238940657974698025),(2016,8523220018653901873302),(2018,77380587539285585618550941),(2021,136349106503777),(2022,111225861422538290866479152),(2032,139653010145305),(2035,77078171661973341225738360),(2036,1130507972356915350),(2038,1139540463332327612),(2041,136354475212825),(2043,136349643374689),(2045,10470228065),(2046,85772108308504),(2047,9187519006128850985095),(2048,42540468493656437207782447438632296568),(2049,1148554809681158351),(2050,9445746397716005118097),(2053,8486511172590022500448),(2056,65894058146376852752597022),(2059,124809201172684),(2063,136354743648309),(2065,13489864801),(2067,125359358738485),(2072,136904499298400),(2074,136350046027801),(2077,8191286718314182787217),(2079,8301967182756440096913),(2080,127008962584740),(2084,1139547059999326328),(2086,123157516566553),(2088,1026935627428962436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739457 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6a17bc3330769 0x133463d42db89ce 0x12ea187c1d50607 0xd3601381d50d8a) (w 0x42c07c81f30531 0x3fea0f9c2dd19be 0x43403a81450452 0x13ec0f9800d0016)) (q (w 0xaca006c4f7000e 0x10c00686c703aa 0x32cc3608eac801b 0x5161b182dd04b2) (w 0x32bc0a281d50b6d 0xd34021800d06c6 0xb401382db061e 0x1b044cb400d8302))) (q (q (w 0xb74023856e828b 0x51423d89a283e7 0x4d45c44229930e 0x2adc553889b1732) (w 0x2d2216dc36315ce 0x7cc5c7887501ae 0xb7416d858719be 0x1b0431441f38452)) (q (w 0x10a0f9c99703e6 0xb40c081f3204e 0xb600684f3004e 0xb20f9c1750315) (w 0x13cc006899705ee 0x409a006c0270302 0x1b040af402d804e 0x10c19984db1a52)))) (q (q (q (w 0x9c4a08997005a 0xb600685fb0cf2 0x57e29e852d0021 0x6061f5865f1705) (w 0xb2114cadf0325 0x198c0ae402d89e6 0x13ec19e80ea82bb 0x17ec4498027000e)) (q (w 0x23c4a5800d09ee 0x9c15e408f8336 0xce42fd84db0086 0x66e047800d19da) (w 0xaf613382cb0e99 0x66c01383b5135d 0x3427385fb09b6 0x136c02186c3011e))) (q (q (w 0x66e00685fb011e 0x1d466f8cb116a9 0xb6e16e810b1966 0xcaa17bc1d50059) (w 0xce627d802d09ce 0x66c39882f70c61 0x57217bc6c3001a 0xb6c5558cb303ee)) (q (w 0x66c398802d004e 0x23c19982dd03ce 0x13ec7fd800d0bf6 0xce426682f70086) (w 0x1842006c4f7005a 0x2e1c785402785c2 0x3baa016c10b1e2a 0x8940178f23058e))))) (q (q (q (q (w 0x42c0fb8f1505fa 0xbe3018363005a 0xba047cd990e45 0x15d4047402f867a) (w 0x29c0c9408f8cd6 0x3a2c52f415d8a86 0x79e6838a5e8337 0x1b8c43b862b1ab5)) (q (w 0x217c1af85210d82 0x66c2638f151e26 0xcf430181e70cda 0x21dc316883a8337) (w 0xb443081ff005e 0x20b44098ffb0386 0x1b0c021833d0336 0xbe27b84cd10e2))) (q (q (w 0x1b7c33c857b016d 0x7fc1d940b78c06 0x21cc01780b68337 0xbe279887509ce) (w 0x185401780cf0b6d 0x16da017c4f310ea 0xbc43f88930d82 0x1bc46ce402f8c06)) (q (w 0x66c1e785a30d12 0x16446838e8b03fe 0x1854301802f10ee 0x10a017c4f310ea) (w 0x139c439802f05ae 0x2de0758c7a805f 0xd0405b86c30b2d 0x33e11d833d0086)))) (q (q (q (w 0xbe06784fb005d 0x33e36a82e71a45 0x2b5413780450b81 0x79e2798874808b) (w 0x79a16bc66b1add 0x1b047ad41e789f6 0x1b1c1fe8a0a85b7 0x217c091818685cf)) (q (w 0x70c00581cf10c2 0x1cf433582e70b72 0x15ec17583431a12 0x19e4006830d0dbe) (w 0x341c2fa8591005e 0x48c660418783ce 0x106c10285a30c8a 0x2d1c21a866b0cda))) (q (q (w 0x203c42f886113f2 0x17b469081cf0386 0x21cc006833f10e2 0x164401788670582) (w 0x79c683864f0bea 0x297c27b81870086 0x2a741078b06830f 0x2d1c2a888331522)) (q (w 0x16441f584350716 0x61c43f86c110ee 0x13ec0f3800d10e6 0xb9e4f982ba830f) (w 0x3418681df198d 0x61e181818683bf 0x12b416f850b1981 0x25c45538eaf04de)))))) (q (q (q (q (q (w 0x1c94535866d0686 0x17d468390030da2 0x13ec43b88830b22 0x79c017800d061a) (w 0xaea17bc187067e 0x12f469182f30986 0xbc684830d0686 0x29347fd42f3801a)) (q (w 0x79c0c3888305e6 0x341868d090686 0x1b547ae42f3805e 0x341c19f82f30da6) (w 0x34241a1897103ce 0x220c017800d061a 0xbce2c885f5030e 0x279467d82fb0891))) (q (q (w 0x34241a182f30c82 0x220c017800d061a 0xbce2fa8591030e 0x17b4563805f0189) (w 0x7a415683d9077e 0xf0467d887106f6 0x1fc44f282490cea 0x16442bd84210c82)) (q (w 0xb040f38d070bea 0x220c179873110fe 0x3160178867030e 0x12cc69182f50df9) (w 0x300a124c6d30a5e 0x33047fd866f0a8a 0x167c05b89710492 0x16440c38883067e)))) (q (q (q (w 0x2de0f38d070bea 0x15e23780571d8d 0x1644017800d061a 0xbf60f38d070bea) (w 0x20bc7fd854b08fd 0xc0e16084830bda 0xab41818a8510e1 0xbf466086750afa)) (q (w 0x17d42c8838b016e 0x1cc443f81c310c2 0x219c0c3888305e6 0x193c006802f086a) (w 0x2de06281e71a0e 0x21c47ff84b306fd 0xf042be82ad0606 0xe2c19f84290cea))) (q (q (w 0x70c43085f50b22 0x10d4433873110fe 0x341c327800d005e 0xbcc37782bb03ce) (w 0x220c05b8cfb0c86 0x15c66040b7830e 0x70c43080c5016e 0x21dc2c885f51a0e)) (q (w 0xbdc01781e7061a 0x70202bc4fb001a 0x1c942a640b78462 0x220c00382b2818b) (w 0x61c01786c709f6 0xbe27b80570b2a 0x15e05783a1035d 0x15c20d8adf07b5))))) (q (q (q (q (w 0x106a0c3c0f502c2 0x70602b818b013a 0x18a20f3c0110859 0xdb405b42f3828a) (w 0x2de00a8adf06e6 0x2aa17bc2c10f5d 0x2ae06480c30502 0x14b4140c01708b9)) (q (w 0xa0217ec53d1e3a 0x25c25542818036 0xc0e005846b031a 0x347219cc1d512ed) (w 0x1ea454883171ed2 0xe2c4fa88391066 0xc5e006802f0236 0xb9e2fa859105cd))) (q (q (w 0x42c56f81a31925 0x71c0dd889b117a 0x1ab435a82bd1ac2 0xc741f5865f0302) (w 0x17ec47380430e02 0x13cc01781d110a6 0x34cc0ee8c5a8303 0x324c2a18bcb02c6)) (q (w 0xaf456f82650612 0x1ab435a85910706 0x2c0a0d1c10b11ce 0x18846e985bf092a) (w 0xc340e3889b0346 0x10c67684f70bf6 0x27fc45e81d110a6 0x139c4c38181086a)))) (q (q (q (w 0x68e279800d005e 0x193c132c3170289 0x10d4700854b0346 0xbc27389870302) (w 0x60627986df001a 0x16e404884651f25 0x133c13b8dd302fe 0x193c36089970b22)) (q (w 0x22f40e8885304ca 0x604395843513fe 0x10c0a4830d1222 0xbc273898709ee) (w 0x13cc4cf85fb001a 0x3cb41a78db282ff 0xfb40cd8e8b03fe 0x1b7c17941818b22))) (q (q (w 0xcf40c0819b89e6 0x10c27988e70bf6 0x5fe279899f02fe 0x1c31b84eb095d) (w 0x18a46948731067a 0x13dc021899f02fe 0x5fe27984e7130e 0x10c365824f1691)) (q (w 0x10c046802f09e6 0x512046c02f09e6 0x71c017418183fe 0x1cf40c0802c8347) (w 0x5fc33c860314da 0x10c279808d0c52 0xb40d1889a805b 0x21b41ef402d89e6))))))) (q (q (q (q (q (q (w 0xdec0b881df1702 0x1b044cb85912006 0x60609186290cf2 0x2c640c085f50289) (w 0x74442981c71136 0x139c27b802d02fe 0x13cc017808d0c52 0xb439e82da805b)) (q (w 0x23431486790b56 0x1e82016c17f09e6 0x46c6f881818752 0xb042f6802f001a) (w 0x34cc0ae841a8347 0x99421a81230cda 0x170c2e0846f0c9e 0x1ad40c08ac1041e))) (q (q (w 0xd7c0d181e90612 0xb0458c86cd11ce 0x24440e3889b0216 0x13dc4bb802d067a) (w 0x139c4c3811b02fe 0x234314800d005e 0x305a0aec04309e6 0x11bc699854305ce)) (q (w 0xbc44f485c30932 0x60608586b50d6e 0xc241b985f70289 0x2b040f4820f0302) (w 0x18a433c802f1be2 0x244416089770bda 0x366a0c0c10b067a 0x27c0c98adf0cda)))) (q (q (q (w 0x48c0478d330a86 0xebc1c0838b086a 0x214c0c0878d0f66 0x226c085815d03a2) (w 0x244458c82c1038e 0xb419e86cb0d9a 0x13dc473817f011a 0x10c017800d09e6)) (q (w 0x104c365824e805b 0x23e0ea802e811b 0x624017402d805a 0x5fe00b81e682bb) (w 0x60627b84e712e9 0x12b437d85090501 0x6020d1c6d10e4a 0xbc0a482eb01ce))) (q (q (w 0xe047c44181805a 0xe4418883151176 0xbac073820c83bf 0x79e016802f0292) (w 0x2d4c1258f9f0469 0x11bc3378d09041b 0xaec4c686430dde 0x130c297854119f6)) (q (w 0x261c683800d061a 0xb417580e709e6 0x9960f3802f0292 0xc34237866f0419) (w 0x83601682eb001a 0x1644005836b0b71 0x19041a7814e84ef 0x19d4501854d0346))))) (q (q (q (q (w 0x17d42c88eab04de 0x12cc3698d22829f 0x5c4320898c857b 0x53c13582e9057a) (w 0x8241258ee30026 0x3424755820d04ee 0x39c471800d061a 0xbc0a4802d05d6)) (q (w 0x3baa0a7c5f50b22 0x19d448483c1054e 0x109c25a80ce841b 0x19bc5a9826f0456) (w 0x15fc100820d08de 0x1b2c3928189121e 0x238c0c083fd029e 0x263c68385f50b22))) (q (q (w 0x79c27989870226 0x52401682eb01ce 0x243a0a7c265005e 0x1e9411587c50296) (w 0x2cf406781df076e 0x10d45a9826f041e 0x11cc23784750cde 0x341c471800d2006)) (q (w 0x604089898f0906 0xbac07384f3130e 0x2c2c0178149005a 0xefc2c885f515ea) (w 0x79c0a782bb097e 0x39c0ae890e819f 0xbc0a4802d05d6 0xd3c0d186748297)))) (q (q (q (w 0x3c6c022415d84d6 0x29dc0a5815d15aa 0x33c4c682bd06b2 0xb9c15d8af5097e) (w 0x44c4c78265029e 0x17d427989871a0e 0xc3447181e70b22 0xb417580e7001a)) (q (w 0x6041fe802f0292 0x14cc2a38280801b 0x36273800c805f 0x11629785410501) (w 0x18a2016c6c30059 0x36006802d011e 0x10a016c1d50c51 0xbf40c9408f867a))) (q (q (w 0x32c05780b11156 0x25c01e80330072 0xf60ee8cc28073 0x10a067c3530db9) (w 0x15d45de41138c4e 0x53e1e385028297 0x54a0aec5752075 0x10a033c06701d2)) (q (w 0x53472640e98216 0x34d438e41538c6e 0x7544b241818cce 0x3f607e80428313) (w 0x10a0d1caf30085 0x42c11441df85c2 0xf742ec8d468217 0x1b2405e881883cf)))))) (q (q (q (q (q (w 0x8a61b98042841b 0x10a101c2030085 0xc1c02141f783ee 0x9964eb80428497) (w 0x10a13bc9d90085 0xccc02142bb860a 0x4160828042857b 0x10a16dc3090085)) (q (w 0x27ec02142e18616 0xba64ed804285cf 0x10a087c2eb021d 0x3d40214107820e) (w 0x3c6078804281eb 0x10a07cc0f90085 0x43402141018202 0xbc617f8042821b))) (q (q (w 0x10a179c33b0085 0xcbc02141fd83fa 0xc16198804285ff 0x10a16ec2dd0085) (w 0xb7c02142f585ea 0xc1e1b6804285bf 0x10a0ffc1ff0085 0x81c0214205840a)) (q (w 0xc26175834a840f 0x822185c2eb0689 0xbec021420985d6 0xc06180804285f7) (w 0x10a18ac3770085 0x2b44021431786ea 0xcbe5788042863b 0x10a198ca970085)))) (q (q (q (w 0x2b64021433395be 0xcf65bb80428677 0x10a1a0cb0f0085 0x2d0c021434395d6) (w 0xd2e5538042868b 0x10a1a6cf1f0085 0x2e94021434f9762 0xd665cc804286a7)) (q (w 0x10a1b5cb930085 0x232c021436d970e 0xdd6426804286e7 0x10a1bbcc650085) (w 0x306c021437b98ee 0xe0e60b804286ff 0x10a1c8ccb30085 0x28d402143979922))) (q (q (w 0xed644480428753 0x10a1dccbe10085 0x2a8402143bd9926 0xf1e6af80428783) (w 0x10a1edcd170085 0x349402143eb988e 0x86e10d8042884f 0x10a214c70f0085)) (q (w 0x212c021442d9556 0x93e1278042886b 0x10a224cdc90085 0x1f9c021445d9b96) (w 0x11ae6db804288c3 0x10a237cdc50085 0x4cc02144759c1e 0x11ee71980428267))))) (q (q (q (q (w 0x10a23fcc1f0085 0x3ac402144ab9cea 0x12be75d8042895b 0x10a25dce8b0085) (w 0x106c02144bd99ba 0x12fe74e80428837 0x10a263ca490085 0x397402144cf9cd6)) (q (w 0x136e786804289ab 0x10a26ecb6f0085 0x25c402144138826 0x13ae800804289bf) (w 0x39a1e6c3cd0085 0x18402140e785d6 0xa16175828480c3 0x10a07dc0fb0085))) (q (q (w 0xa1c021407380e6 0x3960728042850f 0x3aa0f0c1e10085 0xbac67840eb85d6) (w 0x142e6f980428a13 0x10a1bec2eb06f9 0xbac7b840218042 0x10ae215804285d7)) (q (w 0x10a129c2530085 0x1d40214521948a 0x14b630f804280eb 0x10a299cce90085) (w 0x76402140ed81da 0x35e06b804283b3 0x10a06fc0df0085 0x130402140038006)))) (q (q (q (w 0x18e03180428983 0x10a2b7cc8f0085 0x2d84021415782ae 0x33606680428afb) (w 0x10a2aac5550085 0x103c021457f8b6e 0xece1d98042881f 0x10a013c0270085)) (q (w 0xfb402143e787ce 0x926124804287db 0x10a0c3c1870085 0x2dc02141c18382) (w 0x2360468042816f 0x32a021c10b0085 0x4dc3f5410b893e 0x150c1404597827a))) (q (q (w 0x4480845318a62 0xb7c35c459f802e 0x2d5c20d45b78db2 0x131c03045b98666) (w 0x2b40b084228b87 0x5740d881ad10de 0xd8c1cf8ee10992 0xb7c18382da8847)) (q (w 0x17d61b685a4860f 0xbd4265844f0b4d 0xcca17ac3cf0d6e 0x169a02bc1c100ae) (w 0xb3c44041c185d6 0x113e36089ce85d7 0x1c6a2d3c1610531 0x286a2fbc6d70ad2)))))))) (q (q (q (q (q (q (q (w 0x264a08fc11f0aa6 0x64a2a9c9a309c6 0x7ac13941f383e6 0x18e430485a083d7) (w 0x1abc1c142738792 0x3a42a280cd0a4e 0x7fc2d440cd862a 0x13ec4c843c98c1e)) (q (w 0x17ee0e788988a4f 0x4a42fec1df1641 0x180e45d81050fd6 0x183e27a81c3130d) (w 0x17bc15f806f1889 0x13e41a4897510a2 0x14840f482070fd6 0x1486293810505c2))) (q (q (w 0x21441a486030bf5 0x81c27a898703ae 0x261a301c8bb020a 0x184642884f503ae) (w 0x185645d87eb0692 0x1cc22e86f50bc1 0x92c0ef861507aa 0x1484301836d0afa)) (q (w 0x148645d81050a4e 0x12f414686f50c95 0x15f41ea807308ba 0x7fc1b6824b05ea) (w 0x4a46a08610851b 0x148448783c7051a 0x13e44ba428d820a 0xa36307828c85eb)))) (q (q (q (w 0x243a1e3c2a10e45 0x18dc0b844bd82f2 0x1732290c549202e 0x1aec4d145498a6e) (w 0x12cc07482968c07 0x73627c8cc1039a 0x74c14bc6bb10b5 0x125c24686bf039a)) (q (w 0x74c42841cd894a 0x13e40e6800110e6 0x14820e6c4a509ca 0xf220e9c5450a5e) (w 0x12cc0bf43c98d7e 0x1734301417f896a 0x73424bc4e5091b 0x13c424b41cd89e2))) (q (q (w 0x134025832c892f 0x1640f844a5882e 0x18ec10285a883e3 0x5f43bb8d548a43) (w 0x10642a886370d76 0x5f627c8637092e 0x183e27286370bc1 0x18dc272817d0bc1)) (q (w 0x12ec54989b882fb 0x183c35d88830d7e 0x13e41e5863702fa 0xf2c1e4817d892e) (w 0x90c7a285b28793 0x208c40c879114e6 0x262c2ed82170d92 0xc6c36444bb921e))))) (q (q (q (q (w 0x26e218dc5db042e 0x245218dc31b0d76 0x1064000831b1526 0x7a41e484bb0002) (w 0xf2c0be8e4d0b52 0x734272860909f2 0x75420c417d892e 0x424b84f90637)) (q (w 0x1a8423981d28793 0x14ec51f872713c6 0x13c430483cb0c6e 0x5f44ca81cd0bc2) (w 0xfea0bec3c909ca 0x5f4272893f0002 0x90432784a082fb 0x3a7c0b6820f0b62))) (q (q (w 0x1e4453988bb0b2e 0x1b2441188190386 0x7a4103890f0bb6 0x18dc71e80010b76) (w 0x5f4001821b0636 0x13dc27284f906c6 0x14842628497039a 0x5b61e586090d7e)) (q (w 0x6e210dc1f10949 0x105c03d80a913de 0xeec10d83e91d3e 0x9cc1e684b502fe) (w 0xd8c629832319ca 0x14840b68497039a 0x1afc16e83cb0c12 0x3a7c10d407b82fa)))) (q (q (q (w 0x182429081cd06c6 0x1afc0be82dd0796 0x274c532821a8153 0xf9c05488c718ae) (w 0x13e41b188831326 0x182429081cd09ca 0x5f435f82dd0796 0xc047f640a980f6)) (q (w 0xf2c31b8e3d0b42 0x1ec35f816d0c12 0x1ec35d80a880f7 0x13c481189a080f7) (w 0x5b627b807b0153 0x5f610782171e41 0x3920dcc64104d9 0x80c1bf40e5857a))) (q (q (w 0xc2407441cd8666 0x1abc358814f143e 0x1ec128414f8a86 0x1cbc6b8407b91ba) (w 0x94627184bc8437 0xb6a139c20305b5 0x25c62d4301840a 0x150c651431b886a)) (q (w 0x243c2748d788647 0x5e6128891102f2 0x2462124c249068d 0x2442128c17909e6) (w 0x5e448c82510312 0x9bc102832e82f3 0x62615e83590696 0x81604b81070325)))))) (q (q (q (q (q (w 0x94639a83150dfd 0xa121e4c5652009 0x44404285829a 0xf2e27984f510e6) (w 0xf3612780011241 0xf341d8c3b11311 0x24821e5c3cb09e6 0xec40008881019a)) (q (w 0x1cd4399872909ea 0x13cc45243b18796 0xf2c0e3804e8797 0x1afc00f83b0809f) (w 0x13cc4c8401f8762 0xf2e08d851a8763 0x73c1e6c4f51341 0x3a921f3c0ff114a))) (q (q (w 0x12d41dd817f08ca 0x27c8288eef0996 0xb1c39680c1012e 0x3a640578007010e) (w 0x1f720bfc54511f6 0x1542a589d10702 0xfdc21c89e311d2 0xf64232809f1656)) (q (w 0xb1c3968ea50182 0x23ec74c80af1342 0x1dc0bf84cd0a8a 0x119424c886e80ab) (w 0xc2c04f80c9062a 0x2bc1cd8bdb053a 0xa762a288fb1d32 0x19042c881c10629)))) (q (q (q (w 0x3c041fb814d06e2 0x111c0d8815d02ca 0x3a64057829d0352 0x706005854511f6) (w 0x111c0ae89e31655 0x70471b82a30536 0x2bc1a4807700aa 0x13342a288fb1d32)) (q (w 0x205c185405582fe 0x314c18a82a919ee 0x534045882b0c82 0x6c40ae81611e02) (w 0x48c1d089e30352 0x3a64057826b04ce 0x2d020e0c54511f6 0x5842bb882b08ce))) (q (q (w 0xa760d481b102ca 0x3e944db85910b8d 0xa8c1cd82ab1292 0x2bc0e089d1053a) (w 0x13342a288fb1d32 0x75c42c805502fe 0x73c45281c3118a 0xff41f384f51342)) (q (w 0x3bc41541c182f2 0xfe4232846d1682 0x26dc1ee87dc853b 0x1ad41c082a30b8e) (w 0x3840d489d10396 0x3bc0b0854b1e02 0x25c04f882b096a 0xb1c6a083350182))))) (q (q (q (q (w 0x15414e81c1010e 0x23ec74c80af04d6 0x75c42c84cd0a8a 0x73c45281c3118a) (w 0xff41f384f51342 0x274435783c680ab 0x132c0ce80c117b6 0x25241ea80970c02)) (q (w 0x4440968eef02aa 0x3a64057817f00aa 0x229446288590a8a 0x26840e781c303ae) (w 0xf9c47d83fd09ea 0x21c044800680ab 0x2266dd8178800f 0x5e404080791055))) (q (q (w 0x4bc02a899082ab 0x4ec4004055940e 0x131c192412f9482 0x5b4438417f85ba) (w 0x70643c89610bb2 0xbfc2578449025d 0xb740e080031efe 0x70600182ce825f)) (q (w 0x81c4008b231ff5 0x70c43086bd10ee 0x107443984e310ea 0x7660ec82dd05b6) (w 0xc54032c4e300c9 0x76620e887303b2 0x3d0a14ec3151ff5 0x1862154c143045a)))) (q (q (q (w 0x15043528c310b3a 0x19dc660849f0c7a 0x15c42b582b10822 0x83c27082410486) (w 0x50c2588c4f03e2 0xaa615481e902f2 0xaa474f80ed059d 0x21843c8829d05b6)) (q (w 0x139436481c31046 0x4bc16e88650d8e 0x138c43a81c110fe 0x7640a1807505fe) (w 0x192097c41d10e6 0x1074439812f01d2 0x1cfc1278064825f 0x1b1c097867909c6))) (q (q (w 0x282a032c41d10e6 0x12fc0bc412f8d8e 0x1b1c293832a83b3 0x239214ec4f3130e) (w 0x261a154ccd1071e 0x104c1d242b183aa 0xa6409b82ec866b 0x388a1c7c3b50346)) (q (w 0x278c00f43a5890e 0x152c6a743c78a6e 0x7444fc88511456 0x13d443986c91032) (w 0x125c0bc89750bde 0xf1c4ca8c050552 0x1cd429b857b127e 0x93c1e482848553))))))) (q (q (q (q (q (q (w 0x6ec44c88511176 0x1abc36981c703a2 0x13d466888730d5a 0x18dc39a85370426) (w 0x149c602863709a2 0x16e43a08b8c8427 0x7fc0bc42858636 0x3c40ef824a83ff)) (q (w 0xb7e16f835c878f 0x3e4c21a8ce10835 0xfa635882ba86bb 0x25dc42982c31735) (w 0xb0e4cf89a51332 0x5e203dc07b06cd 0x85c564407d80fa 0xfde0fb846086cf))) (q (q (w 0xfee2b8856b1a65 0x3cda208c4e50b99 0x105e0d881ad015a 0x10e62ea85e9136d) (w 0x390c19282210665 0x302223c2ff05ba 0xa9445b809700fe 0x20541928131024e)) (q (w 0xccc2058353088e 0xc141a082dd0452 0x20fc18282dd0576 0xc3426a80fd0682) (w 0x33f2230c33f0e02 0x200420d80970062 0x12b409b833b0686 0xaf41da81a3064a)))) (q (q (q (w 0x3021dac39f05ba 0x88414d837586ea 0xf6c04b841b015e 0x4dc256880104ca) (w 0xb7450f8325027a 0x2b411c4473873e 0x15cc1c281b104ce 0x127c3a04487873e)) (q (w 0xa9c14d80c70e3a 0x150c0a78043015e 0x121c4398001029f 0x101c0ae8cc1013e) (w 0xe7c19f82dd065a 0x20c28144a19102 0x129605780970182 0x12be2ba84590339))) (q (q (w 0xf4404182fb1cf5 0x116466085030326 0xc40614459812e 0x1d040c28d7505b6) (w 0x66422c831b050a 0x409184af00ae 0x21cc2568801012e 0x12840a0813d026e)) (q (w 0xed4440847305fe 0x300441d8ffb073e 0x73c0e181d708c2 0x15e19f82dd0af6) (w 0x13cc0ccc6bb1101 0x15c43a88a10afe 0x97e24e825e850b 0xed61868ab90331))))) (q (q (q (q (w 0x8e444082bd0651 0xb741da839d0d76 0xaf413e8bd6876b 0x8a404e8881065e) (w 0x9f616e8a650d76 0x24ec0c885170e45 0x127417e8673002e 0x2ecc06182d10926)) (q (w 0x1166029804d013a 0x86c2538a47002d 0x324249801688c3 0x5a423082d5096e) (w 0x1164561826f05be 0x134029822d0666 0xb741da827d065a 0xe320b4c85f067e))) (q (q (w 0x124c25380170b1a 0x9f625b80c91276 0x99c15085171b8d 0x10c0c689ef1276) (w 0x14e400980bf093a 0x1b5c00b40bf81d2 0xb5415084771b8e 0x27404f893b11f2)) (q (w 0x14e413e80bf0186 0x14402c804b017f 0x5a442f833f0097 0x1c046a881bf1076) (w 0x21d41428861036e 0x116c0f9405180ae 0x7ce1348229013a 0x330436b855d1b8d)))) (q (q (q (w 0x30c1508493093a 0x129c16a42698182 0xcfc06080c304d2 0x158c338847684d3) (w 0xccc66082150926 0x14e40c7851909e2 0x25c40080d901b6 0x9a619f8269013e)) (q (w 0x9f643a84f10121 0x192c35e874710ed 0x1b7c16d83330a02 0xc4019833b1102) (w 0x9f404b83a30106 0x7cc43a82dd04d2 0x2cc6604033867e 0x371c134c6d71586))) (q (q (w 0x9f65aa83a30ac2 0x23641348d651b8d 0x2ec13e880101b2 0x14425681f30066) (w 0x354443a833f02d2 0x6dc42f80570e02 0xa1443081bf1076 0x200406c82de8067)) (q (w 0x7cc17483e904de 0x5fc13b84470442 0xbfc42f84ad098e 0xb340fb825280a3) (w 0x89c03c832514ca 0x20ec01982ff00a2 0xa1443081b7037e 0xfaa019c33f05ba)))))) (q (q (q (q (q (w 0x14618282dd03ee 0xd4c09384490531 0x10ac182833f00a2 0x13d445e40518066) (w 0xd0402b81b70177 0xd0405d41698066 0x94e27a80328177 0x20541928b3f1a09)) (q (w 0x25c0f9807f14ca 0x226c429880901fa 0xb74098812704a6 0x6fc1828341067e) (w 0xcc02881690176 0x4140ad405780ae 0x11ac23d8239009a 0xcc182805100ae))) (q (q (w 0x11d40578e408067 0x270c2b3839f0362 0xb741868173110e 0xcc0e381bb0e02) (w 0x15e47a81f480a3 0x15742b1825f0b3d 0xa9c0d188c500ae 0x8e4688839d054a)) (q (w 0x64a02bc2dd125e 0x8a404e853901ae 0x7bc02b832d14ca 0xb74028892f115a) (w 0x10a02bc0330376 0x29941ce809d0a72 0xb7449788ad0177 0x13402980be82d3)))) (q (q (q (w 0x15c0b4832d03e2 0xb7449781ef115a 0x14e02880330376 0x89c13280f5116d) (w 0x3c141948353098e 0x14c17f8475143e 0xcc0dd82dd00a2 0x173404f814e80a3)) (q (w 0x11d424389a11a66 0x35a420381a302ba 0x239c42988bd073e 0x52416e80511136) (w 0x71c0dd81d503a2 0x2bc1ba40518066 0xc84688823907b6 0x25c083813d05ba))) (q (q (w 0xa8470940539d8a 0xc9415e84a5086a 0x9ca02bc39f05ba 0x15c05fc41b0666) (w 0xaf44d085cd095e 0x239c16e8053064a 0x3b1404b8107073e 0x111c17440538282)) (q (w 0x3b141cf805305fe 0x14e44d8853117a 0xc9411083f70835 0xb7417f84471c86) (w 0x16f40084057873e 0x159c397821b17e6 0x163c220845c829f 0x2fa0b4c01102be))))) (q (q (q (q (w 0x35f435781690ce2 0x41c007856716be 0xabc7ca8094817f 0x81c20d83bd0172) (w 0x3c16d82030062 0x20c10a4169820e 0x25461e8f9508ee 0xccc05c82af1696)) (q (w 0x3c2b3870d02d2 0x3c8c0e6841a8107 0x2fc083800f0106 0x5242b3814f0992) (w 0x115429686468107 0x41c00783d118a6 0x24c0204095814a 0x186c04a849d0882))) (q (q (w 0xbec27880a5020e 0x57c05281930452 0xaf419080830022 0x41c02b88a105ba) (w 0x4dc14c814f0992 0x1440298567027a 0x7440ea81bb038e 0x461cf80330292)) (q (w 0x6bc61a818508b9 0xa94357856f07d2 0xc940d38d051622 0x15c14c81070022) (w 0x159c1cf813d026e 0x71c028805305ba 0x5240e881d50376 0x13c410a40118066)))) (q (q (q (w 0x124c059867108ee 0x14642cf83330ac6 0x36406d88d9031e 0x2d5445688b705da) (w 0x5fa025c8ad0096 0xbfc07483910442 0x22b416e85390096 0x14c00881ef09c6)) (q (w 0x7540dd81c700a2 0x46019814903a2 0x229c27986bb1149 0x14c00888871142) (w 0x7540dd81c700a2 0x46019814903a2 0x71c45286bb114d 0xce008800d1142))) (q (q (w 0x2204025c6bb0afd 0x34450803300a3 0x2ea42dc40338022 0x345d18c1880a7) (w 0x14a02bc8a10006 0x48c61e80390bbe 0xd8c2b3885b0a72 0xb7401280d700ae)) (q (w 0x159c1ff839f00c2 0xcc02881d11142 0x9445081370532 0x3416e812d073e) (w 0x45d140398022 0x6ec46288bb00a3 0xe40088003001a 0x220435d8d5080a7))))))))) (q (q (q (q (q (q (q (q (w 0x34380805300af 0x14e0bb857b0022 0x9bc2c0858906b5 0x99401b83b90316) (w 0x96414c84db0666 0x14c182804701fa 0x4400182dd06c6 0x1861b1839080a7)) (q (w 0x14c17f808384b2 0xb82029c01105ba 0xe74532833313ba 0x2f2c1704093863e) (w 0xb7412c833308b6 0x6406985c30006 0x1cbc206861c812b 0x319c39082b50b82))) (q (q (w 0x29600c800d0e46 0x23640f78e8d10c1 0x2942ae85630036 0xef411483330cda) (w 0x170c04980950642 0x64069812701b2 0x4400182dd00a6 0x6dc43040538072)) (q (w 0x5bc42f4093838e 0x14c27a80958126 0x162c14f40538072 0xccc39783b9067a) (w 0xc16e82591a16 0x1c8a052c0970b86 0x57c0ba866b0db2 0x2e604b82050316)))) (q (q (q (w 0x1b5c15a83ef0501 0x2e4199866d0e46 0x15a052c0a50642 0x4400687010376) (w 0x14c09a80930af6 0x299405240578072 0x7bc08383a303e6 0x15c43088ad116e)) (q (w 0x158409d8143012a 0x4401c8053026a 0x22f40dd88748073 0x75456940539802) (w 0x4401c8003001a 0x44001800d05d6 0x15c182808280af 0x221a02bc01105ba))) (q (q (w 0x389a041c1cf0386 0x5241a080830732 0x15c01c8701061a 0x24e7fd8c8c8107) (w 0xe601c80570106 0xce04a80330125 0x35c0b082730531 0x78c0d68ed90666)) (q (w 0x947e08d690ace 0x22da02bc2dd073e 0x274137820502ce 0xccc29c818f0326) (w 0x22b4119822f01ae 0x20c05d832c8107 0x15c45681ef05ba 0x15e00881bb0072))))) (q (q (q (q (w 0x15c00681c11101 0x200202bc0330022 0x20ec04e82e704e6 0x5dc43a84ad03ae) (w 0x20e19980530836 0xb9c404810704e5 0x7440ea8853013a 0x78c20d83330106)) (q (w 0xe7c0128fc11ad2 0xb74019805700a6 0x1d2012c0110072 0x22da019c30501fa) (w 0x404078801d036e 0xc14023803300ea 0x4401c80250682 0x134194401185ba))) (q (q (w 0x9635d8062803b 0x2692019ce9f04ed 0x13d400881c31756 0xe427d88c48073) (w 0x4d4293812d0222 0x20240e188b68073 0x70c2e68024808f 0x6f427a8039026a)) (q (w 0x49c023846f0072 0x103c27a812d0262 0x138c4394025820a 0x6540298039883a) (w 0x231a023c1bb004a 0x11e02386bb0826 0x25c19e8f950315 0x20e02683de80af)))) (q (q (q (w 0x1e440608b5d0485 0x1b241dd8823006e 0x83c152829b0996 0x5e4278807b15d2) (w 0x4f42238325186a 0xaec658839b03d2 0xe44591824b0662 0x65c29c80e903c2)) (q (w 0x11c0bb802505ba 0x754429404789c6 0x75c43a407b9076 0xd641c840a583a2) (w 0x14c16e81411e0a 0x123205cc025008e 0x9405c819703aa 0x294c5d94047808e))) (q (q (w 0xccc04e8809065e 0x3a7c1ca810701ea 0x68c1a6832906b2 0x2e616e88e71342) (w 0x303c5d98bf9065d 0x12b419983c1013a 0xca41ac8e9f020e 0xcfc44081a3069a)) (q (w 0x4416e80b903aa 0x1ec029804702ee 0xc9205cc025014a 0x3a7c199803119fa) (w 0xd0c15d824b012e 0xcfc25688010177 0x2ea05fc17705ba 0x7544738ec5020e)))))) (q (q (q (q (q (w 0x2e409e8137017e 0xb7402980a500f6 0xbf418140b9804a 0x1404249849d0946) (w 0x2bc08380971986 0x4f414d82990177 0xb741cd8325026e 0xa640838056817f)) (q (w 0xd8c09b813d0666 0x13cc1e94057817e 0x9402380b900ae 0x29cc5e1887080af) (w 0x83c120878709fa 0x5e419285d1057e 0xdcc74f81e910ee 0x20041a1833b06d6))) (q (q (w 0x4f409b8873095a 0x6fc43c88610282 0xcfc440883b001a 0x11c0bb802505ba) (w 0x216205fc0570172 0x15c05f81d109e6 0xd32023c0b9008e 0x11e023801101d2)) (q (w 0x2840638a530639 0x350c0d585651d52 0x5474f813d0026 0x2aa009c0ad072a) (w 0xb740098425003a 0x4e056813d0016 0x225c6358def1031 0x7625384a31146)))) (q (q (q (w 0x4c13f828b018d 0x22a444f80ad003a 0xe0404981c702e6 0x2e3c00880151d3e) (w 0x11c04a813d05ba 0x11c0498039004a 0x11c049804f004a 0x25409e8277004a)) (q (w 0x2262009c025008e 0x50413b40158002 0x25435d88a7002a 0x760e38025008e) (w 0x138c00a83970689 0x24c16e81c7003a 0xe40098025008e 0x4e01280470126))) (q (q (w 0x4c02e84f30125 0x1812009c025008e 0x760128013057a 0x7445384e30029) (w 0xaf402e81c70126 0x24a00ec0250026 0xaf402e801d0072 0x66200ec0250026)) (q (w 0xe60128013057a 0x11e29f863f04a1 0x220401c80650afd 0x4c15e80250022) (w 0x3a407680cc8073 0x7400882dd008e 0x3fa4320821e808f 0x2de46ae822d0502))))) (q (q (q (q (w 0x14fc18a80e90932 0x13e0668e9f027a 0xdfc0c780370b4d 0x14fc18a80d70982) (w 0x1cd4127404f809e 0x940088047009e 0x7400982bd05fe 0x8a4102404786c6)) (q (w 0x20aa027c4171722 0x32a419982050106 0x3bcc0278ef9013e 0x129c16e832d207e) (w 0x67c7798190809f 0x27416881e518b6 0x129c1cd8e9f0666 0x814770804e80af))) (q (q (w 0x27c77c404f80ae 0xccc0c180af0a02 0xd5c01e4065894e 0x3be481f80b11dc2) (w 0x20e253853d1de6 0x2560b080f5031d 0x15c0328083009e 0x3a40c7404f90b2)) (q (w 0x4f481f801680af 0x1941db829480cb 0x5940748193013e 0x15e04a820500ae) (w 0x3a7c04e80e90325 0x6c774405780ae 0x27c00b9017019e 0x140405d85650abe)))) (q (q (q (w 0x3a7c1658183015e 0x129c16e82290666 0x6bc18f81aa802f 0x5c29c80568037) (w 0x5e008801d008e 0xe6c74f80a70085 0x13c00b829680af 0x74400e8013057a)) (q (w 0x23ea00bc0470072 0x4c15e801704c6 0xa6c1964017808e 0x10c0ce81a1018e) (w 0xa0404f88d900ae 0xd8c16e858f0812 0x7429c83c901d2 0xaf400880470e72))) (q (q (w 0x6a027c0170026 0xa640b2855f015a 0x13c24e83030502 0x3a459184f10792) (w 0x5c39c801d0a72 0x440238013057a 0x5c14b8858802f 0x74400982bd008e)) (q (w 0xc55a40178072 0x267c328801b9332 0x268a023c2bd1342 0x31ac35d89770822) (w 0xfec0588ea0809f 0x5042a3802f0e0e 0x268418a85cd04ea 0x7431580470c06))))))) (q (q (q (q (q (q (w 0x27e401281d100f6 0x26944cf804f1032 0x5c15e89a10022 0xbe009803903aa) (w 0x204c0178fcd0035 0x267c160804f103e 0x444d282ff02f2 0x4c15e80171342)) (q (w 0x207200dc03903aa 0xc1c19981dd18de 0x2a8c0f4820f05b6 0x20643c889f908be) (w 0x125c4bb85b51046 0xbfc0bc82dd01d2 0x7415e89a111ce 0x269401281d100f6))) (q (q (w 0x75400980170022 0x141a017c01b0072 0x444d2802f0756 0x4c15e80171342) (w 0x3a62008c03903aa 0x316c1788d330a8e 0x18fc04e82d10522 0x17343af838504ce)) (q (w 0x239c15e89a1062a 0x74008854b0c06 0x268401281d100f6 0x75400982bd002e) (w 0x402a008c01b0072 0x26840088f770006 0xbfc01c81d5002e 0xf4a008c013057a)))) (q (q (q (w 0x4c15e80110d76 0x138c45d4017804a 0x6ec00b88c70002 0x4402983d30072) (w 0x460128013057a 0x24fa009c6d1180d 0x10cc28a40178002 0x760a480e68037)) (q (w 0xd52012c0a500f5 0x1084247402f8e5e 0xf6007803c8073 0x122a023c3630a59) (w 0x640c3404f8166 0x15e29b81d28033 0x12ba032c00d06c1 0x3c18d407b8212))) (q (q (w 0x20e3098178801f 0x5e2052c2cd02f1 0x7dc0bc40a783f2 0x2e630681788167) (w 0x5e205dc60b02f1 0xcdc0bc40bf8bf2 0x3361698178818f 0x5e2067c2c902f1)) (q (w 0x21c0bc40d3858e 0x2160428178810f 0x5e2040c08102f1 0x7f40bc407980f2) (w 0x36e17f817881b3 0x5e2073c22102f1 0x8940bc40ed8446 0x3d6115817881e3))))) (q (q (q (q (w 0x5e207ec1fb02f1 0x89c0bc41018402 0x4de1798178826b 0x5e2047c08f02f1) (w 0x95c0bc413b84aa 0x53e11d82368287 0x82a0afc23b0469 0x8ec10441678476)) (q (w 0x5be11d861a82d3 0xc22048c23b0121 0x8ec0ed41738476 0x5de11d830a82eb) (w 0x16920bcc1ff0b49 0xa8c0af417f8176 0xb74182850a8307 0x29404080ca830b))) (q (q (w 0x4d414c41878132 0x42e066810a826b 0x62e1d0866d00c9 0x65631c83cf0b51) (w 0x3464ba800101a1 0x7fa0cbc4f109c6 0x17bc2e481950d7e 0xc644c7419d832e)) (q (w 0x138c0cb85e9033a 0x190413681fe832f 0x27242d085a50bda 0x172421280390b22) (w 0x13c40cb8981079e 0xaac0d9419d89e6 0x19dc06a8583055a 0x43c28486a50d56)))) (q (q (q (w 0x216404f80cd18be 0x10840dd81d1118a 0x314c06ac49b1102 0x115408081ff02e2) (w 0x272424d81950c72 0x6744db84390bba 0x10842e481971302 0x13d429a83cf084a)) (q (w 0x2cea087c4f309e2 0x65e4c0885900da 0x11540cec09f00b9 0x13cc27a8535079e) (w 0xa4294419f893a 0x254c55182470432 0x1c41ee8a910f16 0x4242ef41a187c2))) (q (q (w 0x27442b38b110846 0x26dc340852b0c9e 0x2a640d041a79392 0x20440d383d28343) (w 0xb040e388a50342 0x67c31586391392 0x25244b4810f0b2a 0x260427a88811aa6)) (q (w 0x138c4c889b709e2 0x3cd42798535079e 0x43e27984f51102 0x314c08080d503fd) (w 0x2ec22a81710b52 0x1094210849b0c72 0x13cc29a83cf09ea 0x67442c40d5821e)))))) (q (q (q (q (q (w 0x3cd20cec88103a2 0x13d40ce419f813e 0x3bd479a419d89e6 0x69c0ce8454834f) (w 0x14d41e784f51102 0x2e420cec42509e6 0x26a44a4854b0222 0xf7447d8d1d13aa)) (q (w 0x6ce0698ca6835f 0x74442c86c30086 0x21b44e7805d07a6 0x10940d3819d0c82) (w 0x43c27a888111f6 0x10e29a84f301aa 0x2fc0b881b902f1 0x7413640d58842))) (q (q (w 0x10941e780d4803b 0x744c840d58b22 0x13d444084e30086 0x3a402e401d89e6) (w 0x132c277857c821f 0x21641ef88c4833b 0x3cd20dac1c5036a 0x6d445289ef07be)) (q (w 0x81c2cd82991702 0x43c265819d096a 0x109401c864110da 0x164427a888101aa) (w 0x13cc021801d0006 0x220200ec535079e 0x115427984f5033e 0x1741e78535003a)))) (q (q (q (w 0x22040d384f309ea 0x7627984f5084a 0xa6201cc0011105 0xa62021c131024e) (w 0x155206ac12b024a 0x404585410f81b2 0x4d2092c0bf0b22 0x49e50f8a1d05ca)) (q (w 0x5840b18f730531 0x200a095c1ad0362 0x177429586830902 0x7fc21441318ca2) (w 0x17cc24a8620826b 0x1334246419d8b22 0x69e27d89a1033f 0x6b6347869d0e39))) (q (q (w 0x6d615c83870621 0x3640598ec50065 0xd641a5403391ce 0x239c0198ec5065e) (w 0x6de041889281b3 0xcc06c810d0675 0x269454a855b117a 0x344cc88e701ca)) (q (w 0x13dc4bb81b7133e 0x69c08480928067 0x16a43778c5281b3 0x2e458583d50d9e) (w 0x36436289970202 0x3b1409340338066 0x15142bc80c481b3 0x2e406c81c71136))))) (q (q (q (q (w 0x239c53586d10e4a 0x13340db81a710ea 0x1e465a40d98066 0xa64052809d0213) (w 0x214c0498b231722 0x156c45e81d11d8a 0x3644d28a950a96 0x13dc4cf89770066)) (q (w 0x69c43a88e7036e 0x4ea019c00d1332 0xca06cc3250b5a 0x110c0c04033818e) (w 0x18f400986f70696 0xfc0b440138da2 0x4362f98922807f 0x197c22b8abf086d))) (q (q (w 0x26e46a9894a824f 0x27405282908277 0x21414c40fd81fa 0x2cc18e407d80fa) (w 0x261a042c0db062e 0x5040044181834e 0x107a004c573073e 0x36d41404141856e)) (q (w 0x6f6008886a8373 0x4dc14641bf83aa 0x86c2de82808383 0x2c414041c58e5e) (w 0x101c0ae8280839b 0x3f632180fc82bb 0xd2a0e9c5690501 0x161c192811301ce)))) (q (q (q (w 0x36c04289590816 0x1b441d4408585ba 0xa4422284a88227 0x76e04e80cb0876) (w 0xa020f0c18110e9 0x134c39380130bee 0x35c2a28e9883c7 0x7962258d9c81af)) (q (w 0x9ba0f7c6411441 0x2e9c16d41f18b6e 0x8a41804107820e 0x44e394811283e7) (w 0x7d638d86b103e5 0x74a0fbc56d0501 0x1c9c61084d30026 0x373413d81828027))) (q (q (w 0x576096815c8307 0x3e007807f0371 0x1cbc200810d0501 0x4fc1f8410d8cbe) (w 0x3c8c543808b027f 0x6e62a286d10962 0x1afc27481bf1281 0x48c0dc814c83a7)) (q (w 0x14c07dc0fb02ae 0xd8c0eb883b0126 0x1b1c3a086bf03aa 0x15cc029415789d2) (w 0x920abc4e902ae 0x22f42b9809301f6 0x1ea40ab8875022a 0x13a41b186c91046)))))))) (q (q (q (q (q (q (w 0x1d040e986bf1906 0x93c7fd40fb8d8e 0x13a407d86bf02af 0x39dc0528b168373) (w 0x1c7c38d80b108d2 0xa620e9c363193a 0x10620fcc0790102 0x6e60ea84e90372)) (q (w 0x940e986d10c05 0x45445e85730126 0x1ea40dc894110ea 0x320c27486c91046) (w 0x21207dc4e501f6 0x1b1c3a083630d7e 0x13a4029408581f6 0x2607d80850012))) (q (q (w 0x153c042c52f0501 0x12c07dc53b09a6 0x6e6004833f0d7e 0x6e20e9c1ed01f5) (w 0x2ec0a141b983aa 0x74c30141ed83fe 0x12a0dcc0090372 0x138c00441d38d7e)) (q (w 0x7ee52f88828013 0x62c6c680d70125 0x21d40eb883b00a6 0x1afc00484b109d2) (w 0x12e35f804b06c6 0x12c06bc14900a5 0x9c059826e83fb 0x2ce1b180f906de)))) (q (q (q (w 0x7544bb83a510a5 0x806364881f1026 0x215c4cf8c3712fd 0x304425481870402) (w 0x49422e83d1077e 0x9d431580b30532 0x7f40c58d8d0696 0x2427284b10d8e)) (q (w 0x1b2441087c70d7e 0x2ce1b180450096 0x2cc02581d50c05 0x26405280c08097) (w 0x11dc14c82d90102 0x4fc0d28e770272 0xd8c1f784e10cd6 0x12c335806503fa))) (q (q (w 0x12e258800909ca 0x348c0ef80890531 0x9742d2814d0dae 0x277c09281ff0b22) (w 0x1afc271804b0b92 0x26258800909ca 0x7c2025c09f0215 0x37342c883ed01e2)) (q (w 0x6e435f8ba306c6 0xd8c00480fb0962 0x104c049400989c6 0x15fc274806589de) (w 0x75436380090d7e 0x20635d86bf0022 0x2427486c700c9 0x4404086030d7e))))) (q (q (q (q (w 0x328a004c4e30d7e 0x1584029406581fe 0x2627480090ae6 0x322040c4e510e1) (w 0xa02044cdb5039a 0x36d404480b3892a 0xd8c1d64089819a 0x27473b812a8183)) (q (w 0xa0207dc363012e 0x1a8c356866906ca 0x14ec286410b8d56 0x3fda092c3630a9e) (w 0x2602095c30f09d2 0x4fe21c81398152 0x1b3a0c3c0bf0b45 0xfc2d0418b8172))) (q (q (w 0x18dc66886ad1b22 0x69614d814e807f 0xfe3988607007d 0x76a07ec37901f9) (w 0x5840fc82990076 0x99c74c81910212 0xd8c04e80a506f2 0x42627189a08077)) (q (w 0xa02095c4e70256 0xbe017872f17e6 0x42a025c0870095 0x3a42085ccd10c6e) (w 0x1b4c085419181a6 0xd8c74b80348217 0x6e662d886e806b 0x49626990490249)))) (q (q (q (w 0x9ba0e6c16d203d 0xd8c56141f186c6 0x8061b18a8683fb 0x2952102c3630665) (w 0xd8c1a5420986c6 0x8561b1834e8417 0x352210cc36306f5 0xd8c21a421f86c6)) (q (w 0x88e1b18c028443 0x3a7a112c3630955 0xd8c20d422786c6 0x8b61b184da8457) (w 0x3e32119c3631f89 0xd8c5bc423586c6 0x8e61b18b90846f 0x321a11dc3631f35))) (q (q (w 0xd8c74c424186c6 0x9461b18392848f 0x39da072c36301c9 0xd8c2a6425386c6) (w 0x7761b181dc84ab 0x31212bc3630b71 0xd8c0c440c586c6 0x9661b182608313)) (q (w 0x368212ec36306b9 0xd8c093425f86c6 0x3661b180d8824f 0x4a0f1c36303c5) (w 0x33dc415401386c6 0x9340f842618692 0x76a126c1910402 0x93410080a5014e)))))) (q (q (q (q (q (w 0x172052c0970322 0x1fec1388aad035e 0x26fc4f583e31c2a 0x29e440812b1322) (w 0x3dc1ea81011cf5 0x2c8c0fc813d1dc2 0x3dc07e823881ef 0x3434053885881ef)) (q (w 0x23143288ddf0282 0x2a542ac87c90ab6 0x26dc4e488811302 0x4ac4c889cf01d6) (w 0x29e4b489bf13a2 0x2a640cb80f700b9 0x152c1ee80a71066 0x231409f83cb1292))) (q (q (w 0x22044c08a950ab6 0x273c07589b71392 0x29e4e8812b1322 0x7ac11c8d2d0f0d) (w 0x4c4295805d04e2 0xb140d088591022 0xf744b480710582 0xf2c4a485590a96)) (q (w 0x2a542ad88c5027e 0x3ac4db88811302 0x29c0958991139e 0x29e4d689d11392) (w 0x1f1c4078e710421 0x16bc24087fb14e6 0x4fc1ee8651014e 0x273c07589b71302)))) (q (q (q (w 0x4ac4c889c913a2 0x4e2053c0a90d8a 0x26dc0538557152a 0x27444e489cf01d6) (w 0x29e361812b1322 0x3f9a07bc591030d 0x229411981ef0246 0x35f409581c7003e)) (q (w 0x1ca429b895104a6 0x220413681bb118a 0x29e7fb89a1014e 0x3f621084911c2d) (w 0x40629d8f0104b1 0x22209cc12b0a05 0x8ec509413d82aa 0x152c6a78f34827f))) (q (q (w 0x220405381390a6e 0x28c4374141939e 0x1fe460441879df2 0x26b429d841513a2) (w 0x126c35380bb0c9e 0x33c0c3863d1082 0x260402e823501fa 0x29c09c87350a6e)) (q (w 0x26444e780eb136e 0x65e1e981410256 0x367c00e83271359 0x3f41cd81870c7a) (w 0x8d41e987350a6e 0x5cc6a9894900ba 0x1cd44db8141032e 0x26444e780eb0a6e))))) (q (q (q (w 0x22040958981014e 0xba075c6c30272 0x29a017c5390246 0x3d7a053c0eb039a) (w 0x2aa075ca8308e2 0x1e3c12340ab8162 0x196298806481fb 0x119c71b80ef0531)) (q (w 0x3c40648b3108ca 0x2bc04380a501a6 0x166468f40a5848e 0x132c0d486b51b3e) (w 0x12d40b080e1000e 0x20bc130815b0c9e 0x29416085ed02ee 0x151407f8247015e))) (q (w 0x44442c81cf114a 0x18040eb89b7118a 0x260464c84830386 0xe2c1868551014e) (w 0x4ac4c889cf13a2 0x2a42bd873f1392 0x14b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979533911),(1,127008962437172),(2,170982581846071),(3,9335079406134445023319),(4,17114521721),(6,2040039),(7,42374030966153729232641629577207128116),(8,1499188),(9,9408979020803177168948),(10,1139528363938881564),(11,1139528365683712054),(12,77077212070959999209316404),(13,262472305979671135590703185948),(14,125909182554232),(15,139103523578070),(16,990907379897016372),(17,136904634531942),(18,15033630864),(19,103365100068916),(21,900805693891215385),(22,138555176222745),(23,9408924968812025208989),(25,76473745578080930944966696),(26,544755279439127159662150131856),(28,684615321202122776),(29,42041703699666476780890653022158463016),(30,8892267494514810273925),(31,626472924403035518565576253481),(33,100615582834820),(34,16980353230),(35,8560320698770512724020),(36,1139547055636357207),(37,8892253967773546455080),(39,68009715093584563504480391),(40,15301812311),(41,15033680024),(42,9335169481426064302200),(43,76473450466229845768126668),(45,71939646596776408280121521),(46,136349912072312),(48,828760199649271860),(49,138548733771828),(50,7600981899656576573585),(51,10330505473188882989061),(53,71939646596776410226475208),(54,9150485859658302169097),(57,1062975421308510260),(58,828762946817654836),(60,79723788034088),(61,77077248964448146896814213),(62,84122438541352),(64,118207701123096),(65,136905372803112),(66,139103053660364),(67,84122371432488),(68,72845824128356207287140392),(69,8117414156583860052102),(70,139104932306996),(71,136901613223976),(72,7379382251952721133609),(73,15033663640),(74,8117414156583860068404),(81,1139532766213562525),(82,628948502212784954369173282869),(83,136349643374645),(84,16644644984),(85,515045625780870991603714556036),(89,1085487370991141009),(91,631419243840446822990715346996),(92,136904835899432),(93,132506789388328),(94,1860056470931300377),(95,128108608659496),(96,5192923327529852774867304413634710),(98,1148557009912316124),(99,136901614297128),(102,132503030603816),(103,132503030849576),(104,117661166936136),(105,97318524297256),(106,87421443301508),(107,15033679897),(108,574461306762619314506298589224),(109,101717106917416),(110,1491011),(111,1031425481684066356),(114,1148557009911996468),(115,100617059360808),(116,10537312308),(117,628941247698978891769859793046),(118,96218475716648),(119,8191345248066774179987),(120,127005338427432),(121,14647106643980540108804),(122,127004801294376),(123,1062976521021718568),(124,10000425012),(125,77077212070959999410643085),(126,23204159841825256822261975032409735943702032031880),(128,631425893744305114520938061944),(129,1085494519158989007),(130,10268876852),(131,8117414167029220417588),(132,136353871233120),(133,5192923332063693587372126399496367),(134,9408924972111030395086),(135,824242853374230568),(137,1148557008301170740),(138,170427993546777),(140,1117010368755073121),(143,255046177048793809618980880415),(145,140202430685341),(146,9408979024653212901496),(147,633902378396466153429483135184),(148,689133764974657566),(149,1761400),(151,16710696984),(152,33615953924729705240815982872811486109187302588457),(153,1139511321576022068),(154,8449437548705657290792),(155,101715093651496),(157,623991299749632836744430034969),(158,5030634334696873759189564933472296),(159,9408979020803512656029),(161,8560081975006121230376),(162,125359358976096),(165,9408965491310919409814),(166,125908712800453),(167,1035927981531652137),(168,4169459615997910106153),(169,9335137995816192131278),(170,9150242665829321605160),(171,1153060603029102644),(174,631411082262931280449613537425),(175,819750800901324841),(179,1026915284114505769),(180,774709854475821097),(182,16175112393),(183,9150666052579047833641),(184,8707908163813708087502),(186,833265996822650921),(187,1116994424627699753),(188,8560320698773867495464),(189,138553565610056),(190,614090199131996715687700930599),(191,8892362092100640342056),(192,123159664861280),(193,77077913371533558714646569),(194,103366375186484),(196,76473745600600584188248116),(197,1153058409173942312),(200,6457076577863084343336),(202,1085495068914720932),(204,136349643415576),(205,136904499503200),(206,5192893617573372876093613952909457),(207,123153423269975),(209,1121500773102043188),(210,1035927981732978729),(211,123155570753623),(214,9408965510005503017137),(215,465547487504681314626225060976029596196889),(217,7674633752018869649448),(218,122112945239815046927032358),(219,1139547611097137192),(220,5030634334698534051731738538901624),(222,83566508015640),(223,83569393713204),(224,8449572640197643239464),(226,9408924968810817503391),(229,1144045709810942134),(233,16912424984),(236,1031427681042202664),(238,132503634845841),(239,12013690932),(240,123159664394264),(241,9408979020804720877620),(242,1135039063399112893),(243,4464575984432985858073),(246,72846230033291969760231464),(248,12483674284),(249,8449410521610939695156),(250,5192928279894399048221125321588788),(251,1148540514352070815),(252,80274080735272),(253,138553767165976),(254,140204578291884),(255,125905154768936),(257,95118829854772),(258,103915527053364),(259,125905155432500),(260,7268863929193220677766),(261,139100905914420),(262,4686017987457581506585),(265,9335137992516650082390),(266,77380661434328480975609908),(268,9408979020803176914996),(269,1148550411231813822),(270,10847144907794660253702),(271,9445881522748464226476),(272,77077913128300693647663156),(273,9335115471767049961629),(274,77078356138423477672861748),(275,105015642783903),(276,103915459944500),(277,9408623198495705374772),(278,6789185535630768283700),(282,9445872508950931685533),(283,76472675441738631336927380),(284,67102135271649454511538321),(287,12618144956902162227225),(288,1153060609606402205),(291,76472675441731484377055377),(292,76473450484245344326213684),(293,828760198978109492),(294,5131875529157981062006343208075304),(295,140754468184116),(296,9408979020802640289975),(297,140200551743647),(298,1153061709319749852),(299,631415917375805841116434145332),(301,131956428636185),(302,631422265490737414931649462324),(303,9445881516149313994911),(304,41209800226411852443926134648843935864),(310,138555109081141),(316,15237474523479364001817),(320,14631420108),(323,1044961019980455988),(324,1010196854899879905402200621122),(326,8449572657244570042420),(327,1067474069576982676),(332,9798992004),(334,16711860310),(340,76473450434696399421382742),(344,123159664312345),(345,8053768216),(350,136901614297140),(353,42207857213996080662117167804149211144),(359,125354527105048),(363,9445881510652964102334),(365,846774597487591476),(366,12282388532),(368,846777896022474804),(369,2292184663154700393794777030926374),(373,136354743910424),(378,117658012532808),(379,4685981934469159133206),(380,1144037465621446861),(381,103916265316404),(386,101717107744820),(394,139100905775156),(396,131949516423255),(401,923341288241266833),(405,117657945514070),(410,9335016372778131947545),(412,123158724673561),(417,828760199582089268),(419,1139543212379906212),(420,6789117975588439728263),(422,9371774752391269875764),(424,548888),(435,2109625638609076444636702149255176),(436,1148557009375502524),(438,1022418281489924148),(440,9408979001010155659412),(443,1148557009375043636),(446,76170443977819527712964661),(449,68916889231292180689297460),(455,616558824106055749874933071924),(467,8449347462419258081413),(472,123709420404822),(473,8560320677882342178868),(481,15237582624166085582921),(482,812186592599971412728172576772),(483,828752501658509364),(485,4685936913317500477465),(486,136349710483552),(489,136350046290040),(491,1026932878649892996),(495,7674561686727914750087),(498,34155954825249611298553864),(499,136349710721144),(500,1130506872912248884),(502,1085494519158644788),(506,124830962956175188397842457),(508,963883583378350214),(517,140200551833772),(521,139100570230836),(531,84672462872628),(534,1121496923536334900),(536,125352446558295),(541,932341889620869256),(542,1139534965237276850),(543,9187564042126802657476),(551,138555109081189),(561,33249297426092078395867158),(565,824254949345116212),(574,77380587593332631518183569),(575,77380661434346622581719092),(580,4685909891718998056985),(588,986391683158745236),(604,77077913371533560258347208),(615,77078356079875578777509940),(617,1148557009375387855),(620,423386198426705951),(622,9334881253798960111668),(623,9335097462319832473652),(629,42540468493656437207741907895025860660),(630,138548666663009),(631,1116994424628510761),(639,7674561691126296838279),(642,77682376290318932411252872),(648,8560320695475333529748),(654,89464237222577361335427080),(657,986375740105851020),(658,572023680109305878),(659,117658012811350),(664,14832746653),(665,8892375604550803234868),(669,140204713058509),(676,1139532216121892960),(681,138546787385430),(695,1130504672546816052),(702,950360687451996212),(703,138546787024920),(706,990895282786115731),(713,15436906723),(730,206716306792489),(733,1139537163924217958),(741,136349643104280),(743,1843224),(751,138003474841748),(753,1139536064412590180),(754,138555175993397),(762,70126147029240944149037108),(765,117658213949526),(766,5866771763054439981108),(767,136901412257846),(768,572010484828921878),(779,572010484828921881),(786,1148557009912447198),(788,138555176222816),(792,138555176222744),(793,1033125766064871907334),(805,1135039063399170220),(810,38387564205347329960124464),(813,8523413689382341042342),(844,9408979025202968649887),(935,1823994134176776196),(936,1842008532686258180),(940,34155733401264832295256072),(954,3547417),(962,3350823),(968,3547433),(980,3547447),(986,3547457),(989,3252549),(998,14610298737421724516418),(1015,1035913686403563617),(1017,3514721),(1019,255046176679795866753950859272),(1020,3481959),(1027,136904230830152),(1033,3481969),(1038,71937838568131166416920721),(1045,1116972980930379896),(1079,1117012568181407864),(1098,711652309847171095),(1145,572008833883758614),(1157,5132011720999380514724000937722004),(1168,136349911810073),(1192,1153061709319733421),(1197,3800421132487614603286),(1250,42207877481547381159018756632776679560),(1265,1148557009375502556),(1272,188579062997086),(1276,3383679),(1278,125357748363336),(1279,69824827285535),(1281,1148557009912430812),(1284,10268639304),(1285,8053653528),(1286,4827783005190447967763901656973446),(1290,34155954870293305429254217),(1293,31133566520765789206003734),(1301,210015244501047),(1327,125354527137816),(1331,120959433859220),(1333,1148557009912398008),(1337,3383655),(1341,1121498015665127448),(1342,138548666081304),(1343,170432825581606),(1349,125354526547992),(1350,86871619936280),(1353,4685936918815998140441),(1354,4685981958111276752969),(1356,3449161),(1364,31435539689723368883929156),(1366,3514711),(1367,2810167),(1368,108202661339699891323461673),(1370,125359358943328),(1373,69825297047590),(1375,9445818464106941382829),(1381,9408839379524156366998),(1385,136354744500320),(1399,74959046177398833338679416),(1403,103367843513964111937658905),(1405,1148548761561579679),(1407,1153061709319880894),(1410,9445881516149314019487),(1413,1044961022799282309),(1418,115461677083684206663426110),(1420,123155906297881),(1425,100615985537171),(1427,1148548761762881695),(1429,4868332964281059952613237246247048),(1434,139653278580857),(1436,7010478906672111837326),(1443,1720444883154165815),(1444,123155772080153),(1446,7674638264415529607304),(1450,963857191877664901),(1472,1044962122310688903),(1488,8191183131675536384150),(1489,16913301625),(1492,9408965504507206557855),(1514,1153060608666992797),(1522,13577880060690827116592),(1527,7010555477762455486575),(1538,125358687854678),(1548,136354743689336),(1562,108312969494662),(1577,124809335308436),(1581,8892262985418564313228),(1587,1148548762098712766),(1589,206716307120201),(1590,227053312335894),(1593,8892262976071775912072),(1597,16710811672),(1600,136905304703000),(1605,8855446076609772716231),(1611,126459139039334),(1612,4685981958111478079561),(1618,1153061709319905485),(1621,9445881521099196719263),(1622,9445881521099398045855),(1630,12101960372664677203976),(1631,12102005474083973177412),(1640,9445872513900143747292),(1644,1860043277261791305),(1650,120960977502356),(1657,1153058409979617464),(1658,1148554810352246968),(1659,6789108968389319204997),(1665,1139547611097505976),(1671,227054990180374),(1678,1540278906014588953),(1688,1148557009375060127),(1692,9445881516150320775343),(1694,9445881505701805940886),(1702,9445818456959444811921),(1705,3800421132487614603289),(1712,9445881521099398504670),(1716,9408663734191356371094),(1728,1139548160517439645),(1730,1396185709312139289),(1733,123707272921142),(1735,1612420065218322502),(1736,9335137996365948010660),(1742,1135039063399170237),(1754,8892253978219175354504),(1758,119687567288493311217205314),(1769,1071984270166999175),(1780,13577312604388730732585),(1784,89464347903039054343864345),(1787,4686017987458655248425),(1788,106390158108042179981795401),(1790,1661884893657489481),(1795,1441214007326769193),(1803,633900261816956547207403921528),(1819,59847953106111429574983815),(1820,1148550411634647238),(1829,84628017435285879810891796),(1830,1085497268072390852),(1878,125354795368545),(1886,136349911810145),(1890,8264965591174996852832),(1891,8818584112558756847766),(1904,9150409306713055330424),(1911,9150301217023463555192),(1914,9150598490336890331256),(1915,126458870415385),(1920,9408956492908697215096),(1937,1148555357825917087),(1946,136349106503705),(1952,76171182140351089174880404),(1993,8892267488468435869832),(2002,38387195238940657974698025),(2021,136349106503777),(2032,139653010145305),(2041,136354475212825),(2045,10470228065),(2046,85772108308504),(2067,125359358738485),(2072,136904499298400),(2074,136350046027801),(2077,8191286718314182787217),(2080,127008962584740),(2086,123157516566553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2739457 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1f0417786330805 0x3861ee8cd90f36 0x1e143ff85f11551 0x17141ec8abb043a) (w 0x50c0f480e1136e 0xefc1eb85950176 0x25c23c84b30996 0x3e4c04481cb0546)) (q (w 0x3f413582930322 0x334123804b010e 0x15440a481d710b2 0x4440528679061a) (w 0x15143008121023a 0x73c45289cf01fe 0x15ec4ff88c51302 0x29c4e8812b1322))) (q (q (w 0x1f40448fca8097 0x12c1af85850932 0x273c07f8545014a 0x27fc46281cf114a) (w 0x29c4e8812b1322 0x99c0b483468097 0x15141238cf7000e 0x26dc7e580ff02b6)) (q (w 0x22940258fa502ee 0x27fc08888c5039e 0x264405389810c02 0x4ac4e789d1061a) (w 0x1e36180a9014a 0x6a4289865b0aed 0x8bc05782391216 0x89c11b885901d6)))) (q (q (q (w 0x1514060828f03ae 0x4b464c89b70e7e 0x27244e881c3118a 0x3fc4c0857b1322) (w 0x73c45286c3139e 0x4ac0038949014e 0x1f603f8aee8097 0x6e2052cc730a61)) (q (w 0x148c1be82d11b6a 0x2712060c0a701fe 0x151412340e18736 0x29605280c081d7) (w 0x7c405681630351 0x25c04e882b044e 0x1f407080eb014a 0x216409680ff1646))) (q (q (w 0x29c0e181d7118a 0x15ec09580071292 0x2a40e788a50096 0x12e05080ca800f) (w 0xec07f80fb0499 0x276043854500aa 0x3fc780809f0499 0x21c2a2809d0076)) (q (w 0x23140eb885904da 0x15ec00380a70386 0x2ce201dc1cf114a 0x3ac13083a1015e) (w 0x23140eb885900aa 0xec00381770386 0x29c0e788a501fe 0x35a42208a668077))))) (q (q (q (q (w 0x2cac04f829b0186 0x52c057807d02ba 0x1540758b23073e 0x75c0e18859118a) (w 0x151436880ff0076 0x22942bd8007014e 0x22201dc26d039e 0x1c0538123010e)) (q (w 0x216401d81cf114a 0x21e0e188c503ae 0x14c204ec5450201 0x2b2c07781dd18b6) (w 0x28607f80fb04c2 0x29c03f80970149 0x231404e81d710b2 0x73c452803b0386))) (q (q (w 0x150c0c64097800e 0x2840b08f01013e 0xd2404b8eef1056 0x229400380a701fe) (w 0x75c42c803b039e 0x21c0bb81c3118a 0x9b42a2813e810f 0xec0e788a5000e)) (q (w 0x29a003c0a9010e 0x1e00389a109ea 0xee2ee83dd06cd 0x227c4548c99112d) (w 0xf2c4a040879146 0x78204ec999012f 0x13ec7fd409f9692 0x27e095809f000e)))) (q (q (q (w 0xa72050c4fb000d 0x2212052c0070256 0x149c43940a789f6 0x3be27980068183) (w 0x13ec43c409f813e 0x8e006802281fb 0x7544bb8033012d 0x363c57f40978046)) (q (w 0x22f43ef82530ff2 0x152c08d81bb09ae 0x1c9406289511282 0x269401983dd0baa) (w 0x151404b81d512ee 0x1c14e809f0046 0x13dc003802d0256 0x3140534033800e))) (q (q (w 0x13ec01240978a8a 0xa0422284530366 0x151450181230aea 0x3fe36887250482) (w 0x29c07f84fb00a5 0x8c5058c99012e 0x784003809f053a 0xcc318812b0066)) (q (w 0x1eec1e24023800e 0x1f043e680670a3a 0x155c240876f0f0e 0x2a5432a83e51a1e) (w 0xce03883dd0bae 0x18ac10f880f17c9 0x1c9450189511a1e 0x354c4a08033134a)))))) (q (q (q (q (q (w 0x175c4cd895707ba 0xb04403800d1332 0x18a42a2812b053a 0x14740984033800e) (w 0x9c41e18787101e 0xb0c2a585570472 0xb043808a950caa 0xff44cc85d712ae)) (q (w 0x193c0a8405380e2 0x280c1cf862b15fe 0xf7402989a50e4a 0x18a42a2800d1332) (w 0x45c4a088bd100e 0x75401981110236 0x1c095829d013e 0x3407e40338046))) (q (q (w 0x1a033c00700a7 0xcc5054071814e 0x18ac6fe8684812f 0x1c40628a030a96) (w 0x175c04b8c990906 0xa7404f854500ce 0x78401182c1000e 0xcc318812b0066)) (q (w 0x320412d8023800e 0x1c27980070046 0x31c36740238d86 0x19a424a8a0c8067) (w 0x22414080af00f2 0x33423e80a3046a 0x214c2a586290a8a 0x135c361889b117a)))) (q (q (q (w 0xf740e38af703a2 0x8c041812b07fa 0x8fc00689990236 0x2946c287a7155a) (w 0x5b48134067800e 0x2ab411f806712ee 0x2940118d850f4e 0x9046988b1880cf)) (q (w 0x754314889b0da2 0x1c0e380231fc2 0x33443568d9080e3 0x19e03380708113) (w 0x19a038c4f70671 0x42c66840678d86 0x9543328084812f 0x4132042c53b0c4a))) (q (q (w 0x20c01980ef00ce 0xb2033c0070046 0x1c01180670e62 0x13cc40340678d86) (w 0xa040a6843e813f 0x75427989988147 0x2f541bc803e814b 0x18dc00387310a8a)) (q (w 0x13cc44d403f8046 0x19e0038067007e 0x71c03386c52061 0x1c2f281d5000e) (w 0x2afc205406783aa 0x2a2a062c21b0cca 0x151411a80cf012e 0x8c04184fb10be))))) (q (q (q (q (w 0x73c53e8067000e 0x25e033800709f6 0x1c39880670c61 0x25e04b86c30046) (w 0xce27d803310d5 0xfe033803f1ff9 0x286c231820f17dd 0x83c40e40c787ba)) (q (w 0x59414087f70cd2 0x3840d482f900be 0x2bc06381110472 0x8d4133839b0596) (w 0x21dc0e7885f0a8a 0x15ec0118731007e 0x20ec7d2886b0bba 0x1c006887903ae))) (q (q (w 0x19c09580c10aa2 0x13ec033809714fa 0x19c546403f800e 0x29a01fc03f0142) (w 0xfe01f800700ce 0x1364430869903ed 0x30429d80850a96 0x8c395812b00ce)) (q (w 0xf740198a7d000e 0x13ec09580c100a6 0x19c01f872b0106 0x21da019c0070046) (w 0xc34362817519ea 0x14e0338023000e 0x278c1b4825100ad 0x1c3038a7d0a76)))) (q (q (q (w 0x19c029886b0046 0xcc27d80671516 0x21da011c03f000e 0x282a019c87102da) (w 0x782011c0670046 0x4ac033802309e6 0x26e2003c6bf000e 0x5445340238b76)) (q (w 0x274c0048992807f 0x261c00489a480a7 0x19e00089a280af 0x54a00bc0171295) (w 0x3140c140838206 0x12e42f9849105ae 0x244c440858e5e 0x244e640979362))) (q (q (w 0x34c5a640a1931e 0x3160008974814f 0xa22063c0ad0531 0x159c01740e18a3e) (w 0x3be35e8096805f 0x3f60c082131325 0x12442b181271ac1 0xa0207fc72f021a)) (q (w 0x37da080c4990646 0xa8c81d41038bde 0x28ac0b881f10a96 0x1bf436986d5162a) (w 0x1cc17d81290986 0x16441f683471c9a 0x214408180230be6 0xe2c0e181d71176))))))) (q (q (q (q (q (q (w 0x27e431b80fd002e 0xa3418286c91032 0x70427c80c50bde 0x1c27480630002) (w 0x11458288ba80e7 0xda44f181c30416 0x3f403989950e4e 0x1c27480630002)) (q (w 0x1cfc12785fa80e7 0x3f6003857b0e02 0x42e00383151b01 0x3f44ca86d10bf6) (w 0x207c4098de90c56 0x17bc36384830d92 0x3f6000898f018a 0x3f4086c4f50301))) (q (q (w 0x18c00081c100e6 0x1ce00384e909f2 0x4dc0ff84dd1d79 0x45e27d83cd000e) (w 0x2543318dd31869 0x1c2a283150446 0xfb41a38e4d1d7a 0x26dc46285f30b22)) (q (w 0x28247d289ff0c6e 0x3af204ac007022e 0x13ec04a89490266 0x93c75e4095800e) (w 0x254380857b0e7e 0x3ea04ac4fb000e 0xc8c0c980551e02 0x1c0828545062a)))) (q (q (q (w 0x190c791803480ab 0xc541b8805510de 0x414091810b0a8a 0x231475e80070da2) (w 0x149c04a89d10386 0x13a4039810d09f6 0x13b401ac00700c6 0x16fa031c55300ab)) (q (w 0x2ab43278d1d07b2 0x164418987a7000a 0x2ec4c181e70046 0x46c1c584cd02da) (w 0x1601a888300c6 0x31aa039c5d30a49 0x410405e89831032 0x144e580730046))) (q (q (w 0x220c031811b099a 0x1600381ff006a 0x260c07f81e70045 0x1544d1816d0176) (w 0xd44418063099a 0x5ea002c00513a6 0x174c364881904f2 0x2e040a140739346)) (q (w 0xa0c013804701ea 0x5e4225864b1b3a 0x8c2c880bf01ee 0x7fc00289cb00e6) (w 0x133402a80351106 0x2062002c00700c6 0x4ec2da808507ea 0x1544d1816d1306))))) (q (q (q (q (w 0xd44418063099a 0x832023c005061a 0x2ea410240858bd6 0x71c2b782e1007e) (w 0x37c472581e901c6 0x159c01184f11306 0x231c04289d300e6 0x208c3ba87910376)) (q (w 0x272c16085eb0d92 0xc3400284ef008e 0x133402a89a30d8e 0x1c01a888300c6) (w 0x8e0088016800b 0x1c03184cd000a 0x1ab40858092800b 0x138c31b80bb1b22))) (q (q (w 0x4439803f83fe 0x93c0494047800e 0x24363873f00ab 0x138c003800110e6) (w 0x11c031c00110e6 0xce2023c035000a 0xfa039c4e309ca 0x93c44d403f800e)) (q (w 0x75427180070e7e 0xfc00486c7038e 0xfe0238005006a 0x33c076807903d9) (w 0x1c0df4079800e 0x31427882b0810b 0x14000803f008e 0xd41548502812b)))) (q (q (q (w 0x1400086c7007e 0x2f604a83fd061a 0x33e1fe86c70231 0x163406980b50191) (w 0x3ac2c2808b03f2 0x21440748315049e 0x40e381d1002a 0x33c4c38549000e)) (q (w 0x208c3d481151176 0x2f4000898f18d6 0x11c0028035012a 0x1c01f8023007e) (w 0xfe01a8080802b 0x1c31b82490105 0xfe039803e808f 0x21e2039c0070021))) (q (q (w 0x2444280470206 0x1400381bd00c6 0xfe01a8015007e 0x104c44d404783aa) (w 0xc3436381c709de 0x1cc4a04063800e 0x11c01a84e300c6 0xfe0028015007e)) (q (w 0xcd2023c0010655 0x21cc363830d09de 0xfc0028001006a 0xfc0118007002a) (w 0x13341598005800e 0x14273810903aa 0x1cd405d8088802b 0x2e82011c00703fe)))))) (q (q (q (q (q (w 0x76406f820b1dc2 0x252446282dd01b6 0x2a541e5854b0ab6 0x27240548981136e) (w 0x8e00385370046 0x40411b81f9009d 0xc542c28209031e 0x17407480070a6e)) (q (w 0x27fc0e888c510b2 0x2fc4a4817909be 0x268401185910006 0x264401a888103aa) (w 0x1c00289cf002a 0xd405481188007 0x2482011c005002a 0x274401189a10226))) (q (q (w 0x273c01a88810006 0x172001c007000a 0x273c03984ef0826 0x1c0028003006a) (w 0xd401688828007 0x23c68140238006 0x3264097402d800e 0x784442802d10fe)) (q (w 0x23c05c84f314d6 0xfe003800d10f2 0x33cc0f08fa514f5 0x1654019873109e6) (w 0x1c01f800d10f2 0x21e464c8a0a8067 0xcc43f800d007f 0x78401a829d000a)))) (q (q (q (w 0x54011800309e6 0x22143928156800b 0x5401a81e1000a 0x1c011800309e6) (w 0x82c15180d8800b 0xb740ec8135071e 0x1c05c808f03fe 0x25dc549893c8067)) (q (w 0x18e006804f92f6 0x27438081c9010d 0xa1c27b803300c6 0x23c05c802d0826) (w 0xa74002800d006a 0x8c00184f3002a 0x1cc402a402d800e 0x1c2019c00709e6))) (q (q (w 0xe540c4405589e6 0xaf406f8ec50346 0x156c4a088bd05ba 0x267c4cc8a951aa6) (w 0xb4019805503aa 0xa74002800d006a 0x8c00184f3002a 0x93c015402d800e)) (q (w 0x1c27b89850e4a 0x754002402b813e 0x354c047818a8067 0x269439280e51282) (w 0xb401584f30066 0x5414e8023000a 0x1fba002c0070006 0x26ec4cc8725049e))))) (q (q (q (q (w 0x8c279802d000a 0x1c01a8003001a 0x1c0e088728007 0x142748198800b) (w 0x55442c40058006 0x23cc08881d702b6 0x4dc2a8838b0d76 0x41409b83c7000e)) (q (w 0x66400381ff0006 0x66200ac0050006 0xc00a81e109ea 0xa002c005099a) (w 0x1aec29340158d76 0x17f2011c00309d2 0x3b1c0ce402b800e 0x32fc2e2402d8202))) (q (q (w 0x198c1188f93077e 0xb417d82050b4a 0x9842c884f91302 0x17cc082802b00fa) (w 0x81c1d3402d800e 0x5f453f4033800e 0xc340808ec707e6 0x171423c8cbc806b)) (q (w 0x8c47c9823d077e 0x8141d785a50cc6 0xb401a835f05f6 0x15ec39d830d0be6) (w 0xe2c00186df0e02 0x9842c884f91302 0xac03e80330532 0x37a2016c007020a)))) (q (q (q (w 0x120c6fc8e070dc2 0x229401689c90bda 0x1fcc7d281cf136e 0x1ed43d48a991026) (w 0x260446288590222 0x20e44198835106e 0x2d1c35d81d711e6 0x13e44ff85510716)) (q (w 0x13d40d3402d8006 0x6640028023005a 0x7942d240058006 0xc36f80bf01ee) (w 0x82011c00703fe 0x8b4791814d0a62 0x4142b7857d0246 0x70c4628ebd000e))) (q (q (w 0x4dc0c0801513a2 0x140ff84e909ea 0x36d40594021800e 0xa6403b825d005b) (w 0x88400780d50056 0x3e0038123020a 0x8142ef866d1955 0x48c080814d0a62)) (q (w 0x70c0c04035800e 0x1c627a8063899a 0x121403782bf0075 0x21640078ebc80df) (w 0x2c2a03ec9d100de 0x6c2040c007040e 0x11b423880811dde 0x38e40c184b90be6)))))))) (q (q (q (q (q (q (q (w 0xc3403e89b70b22 0x1c446289d11302 0x20e27c84cd0302 0xc8c043cc8b1c6d) (w 0x3ec102814f07be 0x1442044c0071a7a 0x1941e7854305f6 0xa640448f010aea)) (q (w 0xcc777802b02b6 0xec0b7885900be 0x41418685ab00de 0x73c45286df0e82) (w 0x60427c89810906 0x27241608003099a 0x7d4275403b800e 0xd421085750cd6))) (q (q (w 0xec4db81d710b2 0x20c3a081cf114a 0x41400186df0302 0x1c446284cd13a2) (w 0x5415984f5000e 0x2202002c0050042 0x29a002c005002a 0x14e400c825703f2)) (q (w 0x86003856701d2 0xfa40a38059016d 0xe840578ba90362 0x3a429c801904ae) (w 0x92a00cc0070ace 0x14ca01ac1df01f2 0x8c7a0403b8d6a 0xc36f859101ee)))) (q (q (q (w 0x8e00380e903fe 0x268402cc1d50009 0x3340f64065802a 0x1b6003805f00da) (w 0x544c884e300c9 0xd6003803480e3 0xe244e881c51189 0x4f2041c3810716)) (q (w 0x1c07480270932 0xc4c55781ae804f 0xf4c02e80270452 0x26040e888590292) (w 0x2a403880070236 0x7fc0ca8083000a 0x1c00a80650176 0x1b8c00d84028113))) (q (q (w 0xf6463688290f82 0x814078806d0b8a 0x3534013868906be 0x1740e388590a72) (w 0x15642ab88c503a2 0xefc47989ff0a96 0x3fc0bf862b13a2 0x2244db859101ee)) (q (w 0xc05d81950106 0x7fc0a4830d01ba 0x1c408d8981137e 0x15ec00280150152) (w 0x8200dc00700ca 0xf2c4e881231dea 0x216429c8023136e 0x6c0e883d300ba))))) (q (q (q (q (w 0x2a403889810292 0x6e0328005002a 0x24402683f30b89 0x17047c9815e8043) (w 0x860358dd30042 0x198c33082050201 0x74442c84a70042 0x52418681bb118a)) (q (w 0x16442f9808101d2 0x26dc02c89a1099a 0x6c00280711aa6 0x1c00a80a91302) (w 0x3bd41af84988043 0x74470b885905ee 0x46c36f87010e72 0x6ec462853901d2))) (q (q (w 0x3cd2011c0071392 0x231401189d10032 0x52418684ef0376 0x846a989b7099a) (w 0xc02c89a1003a 0x1c46a989b70b22 0x2a44c0801b000a 0x540028921002a)) (q (w 0x140088948800b 0x7ca002c007002a 0x1200ac00701d2 0x139c002401b98f6) (w 0xf3c6ce85a2803b 0xc36f85f506da 0xec00a4021800e 0x5600380050c0e)))) (q (q (q (w 0x97c65686ad0145 0x1cac09180150456 0xac200ac007000a 0x6c002801d09e6) (w 0x81403c80208037 0x13ec049802501d2 0xa1c0ff80350532 0x1c002808f0172)) (q (w 0x2e40ff83b309e6 0x760038005011e 0x282c43c8fa503c1 0x354c4cc4021899a) (w 0x13cc0104023809e 0x14363800d09f6 0x8a010c01d0036 0x8424484f309ee))) (q (q (w 0x6c002800d0716 0x6940434021803a 0x3407d843b0186 0x3ff2011c0b10aea) (w 0x7840108885002a 0x256c44a84cd09e6 0x7443c86c71416 0x6c00284fb001a)) (q (w 0x10bc0118280802b 0xa640708a151b7a 0x1d4407481230056 0x194c42f803301e6) (w 0xb8c0e7805f00d2 0x5464082c10eb2 0x444090811d112a 0x85c037895b1076)))))) (q (q (q (q (q (w 0x21e444281e107ba 0x13cc27b8a0b10f6 0x374363800309f6 0x14006801b099a) (w 0xe0038021003a 0x740028d5300a9 0xc052801b0006 0x21aa001c005001a)) (q (w 0x56002800309f6 0x1400181d50bfd 0xa42024003802a 0x1f043c380690486) (w 0x1c0088002800b 0x4635d89d08007 0x80a00ac00704b9 0x1c125401b800e))) (q (q (w 0x8600382da803b 0x77a011c00701d1 0x1c16e4025800e 0xa60038314804f) (w 0xd0a015c0070409 0x1c1054033800e 0x13600382148077 0x862027c00706ed)) (q (w 0x1c1c14055800e 0x176003806080b3 0x10b2030c007084d 0x1c1104065800e) (w 0x1ae003824e80d3 0x11fa036c0070699 0x1c1124071800e 0x206003846a80f3)))) (q (q (q (w 0x232041c007099d 0x1c03a4087800e 0x226003857e80eb 0xc12045c0070825) (w 0x1c15e408d800e 0x25600381048123 0x4da047c007011d 0x1c0c2409d800e)) (q (w 0x28e003810e813f 0x78a009c0070025 0x1c08340a5800e 0x26446a98980800f) (w 0x2a631489ce814f 0x2682012c0250531 0x21d40d380af80ae 0x2d660280c08167))) (q (q (w 0x2d400184e905d5 0x1aec60c40b58006 0x2d205cc003016f 0x2ee0018ad303aa) (w 0x16205ec0031745 0x2fe00180290a8a 0x2ec14e84e70175 0x30e04380928177)) (q (w 0xc4d6800103a5 0x33e04e85ca819b 0x2ec067808b0091 0x2ec06686c10112) (w 0x222024c0bb0c2e 0x20401d40cd8002 0x2524051809f0086 0x2ec04480cd1102))))) (q (q (q (q (w 0x14201dc0b90092 0x75401d40438006 0x320404781b68077 0x1260ea803b0112) (w 0x20600184fb14bd 0x2ec30b80490076 0x33630b80ba8147 0x39c26b89f10649)) (q (w 0x1b41ee805d0222 0x269c4a18979004e 0x1b0400180230e02 0x13dc047800d0aa2) (w 0x1b040018eac80db 0x12401d80bb00da 0x18fc0b3403b8146 0x1adc0858021000e))) (q (q (w 0xa42a280bf0d5e 0x272427c8ebd0006 0x220405d800107ce 0x2ec01d80890002) (w 0x59a003c0b903aa 0x13ec43840218066 0x21e47d280848053 0x2ec27b802909f6)) (q (w 0x754003800d0076 0xa601c8880800f 0x3af200bc0171291 0x334044800100d6) (w 0x1c33c873f0176 0x178c4d740338e02 0x5a01cc003135a 0x2ec266803300e6)))) (q (q (q (w 0xce35d89ac802f 0xfa00bc0b9002d 0x754363800d09f6 0x1e00b80070176) (w 0x268c04381a70125 0x1c05d80671342 0xc00389970d82 0x1c2718988800f)) (q (w 0x13cc01c40178006 0x1aec0038017099a 0x26b42798006802f 0x1af400bc003002e) (w 0xee27180068073 0xe401d829d1321 0xfe35b80588077 0x172024c003003d))) (q (q (w 0xfe001802b007e 0x5c0038049089d 0x5e01d8039099a 0x7600180210039) (w 0x1e00384f3002d 0xc4d68431012d 0x4944e84017800e 0x8600380c11392)) (q (w 0x2ca01cc6bd002d 0x27427a808b1d7a 0x22405a80290002 0x1c421e403b800e) (w 0x134c65287190502 0x4e05280130e4e 0x114140856d00f1 0x14ec393804f04be))))))) (q (q (q (q (q (q (w 0x138c0ea80ae808b 0x1c01c89910076 0x4e02a8012809f 0x13c266801f1fe5) (w 0xc01d8039139e 0x2cd200bc0170d82 0x3ba01cc003000e 0x5a01dc003000e)) (q (w 0x1b04044404f89f6 0x13cc045809280ab 0x13c0fd8017011e 0x1660ea804f8006) (w 0x16431484f30185 0x13e00b804f0292 0x13c00b80590335 0x1af44e840178006))) (q (q (w 0x26c444284fb009f 0x8202cc0070006 0x21ca010c4cd0012 0x4505406785ea) (w 0x164044802100ce 0x8609780b9025e 0x261401c84f713a1 0x7540104067800e)) (q (w 0x1ae0018ab50043 0x84036c4f71341 0xb400a406b80d6 0x25da00ac12300d2) (w 0x2d52010c06b0042 0xe7469c803700f6 0x8c02e801d00ea 0x244013872b00ca)))) (q (q (q (w 0x13c40104027802e 0x17600480d0805b 0x19c02e84f31301 0x402010c02d0042) (w 0x75402c402b8056 0x3012016c007134a 0xa6202cc0030012 0x56403f8077006a)) (q (w 0x1dc012801c806b 0x7600b815900fe 0x177c62981ad00b5 0x13fc056844d0192) (w 0x9624f865f012a 0x132c0ee844d0195 0xa6425a806102d6 0x25406a815b004a))) (q (q (w 0x5ac0304025893e 0x13fc065829903ba 0xa0424f802508a2 0x9606a865f15f6) (w 0x12e168849f0095 0x143c03080c70355 0xf5c140856d19ca 0x25401282530096)) (q (w 0x2aa012c00301aa 0x960128421092a 0x26c0204035806a 0x14142e2404187a2) (w 0x94c0ee815f0132 0x2bec5938ba91ac2 0xfe4140856d0dae 0x12e00b800b0cbe))))) (q (q (q (q (w 0x15d40588b270079 0x1fc020804b092a 0xd632f8095006a 0x7604a801d0049) (w 0x57c0fe81ad0b89 0x12c24f8f930196 0x94c005865f07f2 0xdc00d8c73002e)) (q (w 0x2e01a801d0062 0xc016805100b1 0x231403182b28037 0x4c02a401d89f6) (w 0x21e410b811f0182 0x2184440800d0b26 0x7443b887510d6 0x2ca009c003002e))) (q (q (w 0x3c27d885903ae 0x6d4122400f800e 0x1e44002874f00be 0x48408e80150f52) (w 0x256c41d87fd14e6 0xacc0378ab107ba 0x179c0068879042e 0x21ec43a886b1102)) (q (w 0x5c1a8800f10ee 0x2c42c40058006 0x30403e81d7136e 0x13ec27480b31292) (w 0x297c003801707fa 0x4c0228089000a 0xc01680210036 0x2e393804c800b)))) (q (q (q (w 0xc046809f1746 0x26b2007c003059e 0x27c27d800b00aa 0x3ff2005c003011a) (w 0x21d444084e7004e 0xb4002800f0016 0x35c02280bc800b 0x3e27389868017)) (q (w 0x268400689991aa6 0x8400581d51282 0x1cc00b8005005a 0x1c05082b2800b) (w 0x19ac336802a8017 0x1418c800a8027 0x2c27d89c88017 0x267c0ea800510fe))) (q (q (w 0x2e2e78005800a 0x1c01c84f313a1 0x10c01d4015800a 0x7627183b08037) (w 0x354c81a800d192d 0x2482012c003002e 0x2a4012802f09e6 0x362c001857b003e)) (q (w 0x8400d84e3003a 0x1cc00280150016 0x561d08c668017 0x13cc4e480510141) (w 0xc00380050016 0x2e00d8a0a800b 0x52400480471745 0x67c02b401b8006)))))) (q (q (q (q (w 0x2a00dc0070036 0x75402b401d83aa 0xc0058051000e 0x8400e806c8043) (w 0x13c4005c00b0672 0x260427180c4803b 0x2c279801d1306 0x2c00e89fc8017)) (q (w 0xe44e8400b8006 0x25c4d6401d800e 0x3f2010c0070006 0x22415980170012) (w 0x151404140258cf2 0x40148ebd0006 0x14059801d004a 0x1c044800b07fa))) (q (q (w 0x21c27d80928003 0x3f82000c0890002 0x6c7f94005800e 0x7540074005800a) (w 0x5c6a98ef6801f 0x14006800f209a 0x6039800b0002 0x40408003016e)) (q (w 0xc0ea8144800b 0x122000c001000a 0x82002c08909c6 0x82006c007009e) (w 0xcc002400f8d82 0xfa00dc0030002 0x159c29c8019002a 0x14360801a802b)))) (q (q (q (w 0x7c02940058002 0x2600380030012 0x3400484e31321 0x3600980148013) (w 0x13340248ba30151 0xe001857b0012 0x1c0084009801e 0x2164011800c800f)) (q (w 0x71c0e888c5114a 0x252405381bb136e 0x2426680070d76 0x140a484ef0006) (w 0x5c000800b07fa 0x13cc000400380e6 0x6 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h58 h64 h106 h108 h123
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have good : Claims4 f s2739457 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3811,(R u1 Z6 1),(R u1 Z6 1)⟩,Z925,(R Z1839 u44 44),Z2681⟩,⟨⟨Z179,Z3937,Z179,Z179⟩,(R u85 Z1105 85),Z2023,(R Z2881 u64 64)⟩,⟨⟨Z499,Z4015,Z499,Z499⟩,Z1331,(R u108 Z2269 108),Z3211⟩,⟨⟨Z703,Z4111,Z703,Z703⟩,Z1553,(R u108 Z2462 108),Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R u1 Z38 1),(R u1 Z38 1)⟩,Z967,(R u101 Z1889 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z289,Z3956,Z289,Z289⟩,(R u85 Z1159 85),Z2054,Z2906⟩,⟨⟨Z532,Z4036,Z532,Z532⟩,Z1375,Z2345,(R Z3262 u123 123)⟩,⟨⟨Z765,Z4138,Z765,Z765⟩,Z1599,(R Z2588 u122 122),Z3572⟩⟩,⟨⟨⟨Z87,Z3898,Z87,Z87⟩,(R Z1011 u28 28),(R u101 Z1932 101),Z2796⟩,⟨⟨(R Z400 u80 80),Z3974,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u32 Z1200 32),(R u106 Z2152 106),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z557,Z4056,Z557,Z557⟩,Z1440,(R u106 Z2372 106),(R Z3316 u96 96)⟩,⟨⟨(R u16 Z786 16),Z4157,(R u16 Z786 16),(R u16 Z786 16)⟩,Z1724,(R Z2642 u123 123),Z3652⟩⟩,⟨⟨⟨Z149,Z3919,Z149,Z149⟩,(R u21 Z1046 21),(R u37 Z1971 37),Z2838⟩,⟨⟨Z455,Z3997,Z455,Z455⟩,(R u121 Z1271 121),(R Z2222 u123 123),Z3178⟩,⟨⟨Z645,Z4090,Z645,Z645⟩,(R u32 Z1501 32),Z2414,Z3351⟩,⟨(R u85 (R u65 Z862 65) 85),Z1782,Z2659,Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3823,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z930,(R Z1844 u44 44),Z2685⟩,⟨⟨Z185,Z3941,Z185,Z185⟩,(R u85 Z1109 85),Z2033,Z2887⟩,⟨⟨(R u106 Z503 106),Z4020,(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1339 u122 122),(R u101 Z2304 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z717,Z4125,Z717,Z717⟩,(R u32 Z1559 32),(R u108 Z2473 108),Z3509⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,Z971,(R u101 Z1895 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z296 u69 69),Z3960,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1169 85),Z2058,Z2910⟩,⟨⟨Z542,Z4041,Z542,Z542⟩,(R Z1391 u123 123),(R Z2355 u42 42),Z3293⟩,⟨⟨(R Z771 u80 80),Z4143,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u32 (R u16 Z1609 16) 32),(R Z2593 u122 122),Z3579⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3902,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1016,(R u101 Z1936 101),Z2802⟩,⟨⟨(R Z404 u80 80),Z3980,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1215,(R u106 Z2161 106),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z565,Z4062,Z565,Z565⟩,(R Z1445 u96 96),Z2379,Z3320⟩,⟨⟨(R u16 Z790 16),Z4162,(R u16 Z790 16),(R u16 Z790 16)⟩,Z1750,Z2647,Z3661⟩⟩,⟨⟨⟨Z157,Z3923,Z157,Z157⟩,(R u85 Z1062 85),(R u101 Z1987 101),Z2842⟩,⟨⟨Z473,Z4001,Z473,Z473⟩,Z1282,(R u108 (R u106 Z2253 106) 108),Z3188⟩,⟨⟨Z654,Z4097,Z654,Z654⟩,(R u32 Z1514 32),Z2420,Z3420⟩,⟨Z883,Z1798,Z2664,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,Z941,(R u108 Z1855 108),Z2690⟩,⟨⟨Z191,Z3945,Z191,Z191⟩,Z1128,Z2045,Z2893⟩,⟨⟨Z512,Z4025,Z512,Z512⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u101 Z2316 101),Z3246⟩,⟨⟨(R Z721 u80 80),Z4130,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1572,(R u121 Z2516 121),Z3515⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,Z981,(R u37 Z1906 37),Z2766⟩,⟨⟨Z335,Z3964,Z335,Z335⟩,Z1182,(R u121 (R u106 Z2093 106) 121),(R u121 Z2941 121)⟩,⟨⟨Z546,Z4046,Z546,Z546⟩,Z1423,(R u106 Z2362 106),Z3301⟩,⟨⟨(R Z775 u80 80),Z4147,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1659,(R (R Z2616 u49 49) u59 59),Z3616⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3908,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1030,(R u101 Z1940 101),Z2811⟩,⟨⟨(R u1 Z417 1),Z3984,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1224,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u121 Z3132 121)⟩,⟨⟨(R u16 Z576 16),Z4080,(R u16 Z576 16),(R u16 Z576 16)⟩,(R u85 Z1481 85),Z2388,Z3327⟩,⟨⟨(R u32 (R u16 Z794 16) 32),Z4166,(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,(R u106 Z1756 106),Z2651,Z3668⟩⟩,⟨⟨⟨Z161,Z3928,Z161,Z161⟩,Z1076,(R u101 Z1997 101),Z2852⟩,⟨⟨Z488,Z4006,Z488,Z488⟩,Z1315,(R u108 (R u106 Z2260 106) 108),Z3199⟩,⟨⟨(R Z668 u69 69),Z4101,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1536,Z2426,Z3433⟩,⟨Z897,Z1809,Z2669,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,Z946,(R u37 Z1873 37),Z2697⟩,⟨⟨Z285,Z3951,Z285,Z285⟩,(R u21 Z1144 21),Z2050,Z2901⟩,⟨⟨Z521,Z4031,Z521,Z521⟩,Z1369,Z2325,Z3257⟩,⟨⟨Z761,Z4134,Z761,Z761⟩,Z1595,Z2579,Z3530⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,Z985,(R u37 Z1911 37),Z2791⟩,⟨⟨Z346,Z3969,Z346,Z346⟩,(R u32 Z1193 32),(R u121 Z2106 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z551,Z4051,Z551,Z551⟩,Z1430,(R u106 Z2368 106),(R Z3312 u96 96)⟩,⟨⟨(R u16 Z781 16),Z4152,(R u16 Z781 16),(R u16 Z781 16)⟩,(R u101 (R u65 Z1698 65) 101),Z2630,Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3915,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1039,(R u37 Z1959 37),Z2829⟩,⟨⟨(R u65 Z443 65),Z3991,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1233 u96 96),(R (R Z2196 u41 41) u59 59),(R u121 Z3144 121)⟩,⟨⟨(R u108 Z611 108),Z4086,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u85 Z1490 85),Z2399,Z3337⟩,⟨(R u16 Z799 16),Z1765,Z2655,Z3690⟩⟩,⟨⟨⟨Z173,Z3933,Z173,Z173⟩,(R u21 Z1086 21),Z2011,Z2859⟩,⟨⟨(R u106 Z495 106),Z4011,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1322,(R u108 (R u106 Z2264 106) 108),(R Z3206 u122 122)⟩,⟨⟨(R u16 Z674 16),Z4106,(R u16 Z674 16),(R u16 Z674 16)⟩,Z1546,Z2430,Z3458⟩,⟨Z921,Z1813,Z2677,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3816,(R u1 Z9 1),(R u1 Z9 1)⟩,Z926,(R Z1840 u44 44),Z2682⟩,⟨⟨Z180,Z3938,Z180,Z180⟩,(R u85 Z1106 85),Z2028,(R Z2884 u64 64)⟩,⟨⟨(R u106 Z500 106),Z4016,(R u106 Z500 106),(R u106 Z500 106)⟩,(R Z1336 u122 122),(R u108 Z2274 108),Z3231⟩,⟨⟨Z705,Z4112,Z705,Z705⟩,(R u32 Z1554 32),(R u108 Z2467 108),Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R u1 Z39 1),(R u1 Z39 1)⟩,Z968,(R u101 Z1890 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z290,Z3957,Z290,Z290⟩,(R u85 Z1166 85),Z2055,Z2907⟩,⟨⟨Z533,Z4037,Z533,Z533⟩,Z1384,(R Z2350 u42 42),(R Z3263 u123 123)⟩,⟨⟨Z766,Z4139,Z766,Z766⟩,(R Z1600 u96 96),(R Z2589 u122 122),Z3575⟩⟩,⟨⟨⟨Z88,Z3899,Z88,Z88⟩,(R Z1013 u28 28),(R u101 Z1933 101),Z2797⟩,⟨⟨(R Z401 u80 80),Z3977,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1201,(R u108 (R u106 Z2154 106) 108),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z558,Z4057,Z558,Z558⟩,(R Z1441 u96 96),(R u106 Z2373 106),Z3317⟩,⟨⟨(R u32 (R u16 Z787 16) 32),Z4159,(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,Z1728,(R Z2644 u123 123),Z3654⟩⟩,⟨⟨⟨Z151,Z3920,Z151,Z151⟩,(R u21 Z1049 21),Z1983,Z2839⟩,⟨⟨Z459,Z3998,Z459,Z459⟩,(R u121 Z1274 121),(R u108 (R u106 Z2250 106) 108),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z647,Z4092,Z647,Z647⟩,(R u32 Z1503 32),Z2416,Z3352⟩,⟨(R u85 (R u65 Z868 65) 85),Z1785,Z2661,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,Z932,(R u108 Z1846 108),Z2686⟩,⟨⟨Z186,Z3942,Z186,Z186⟩,(R u85 Z1110 85),Z2035,Z2888⟩,⟨⟨(R u106 Z504 106),Z4021,(R u106 Z504 106),(R u106 Z504 106)⟩,(R Z1340 u122 122),(R u101 Z2307 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z718 u80 80),Z4126,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u32 Z1560 32),Z2475,Z3510⟩⟩,⟨⟨⟨Z61,Z3875,Z61,Z61⟩,Z972,(R u101 Z1898 101),Z2753⟩,⟨⟨(R Z298 u69 69),Z3961,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1170 85),Z2060,Z2911⟩,⟨⟨Z543,Z4042,Z543,Z543⟩,(R Z1392 u123 123),Z2358,Z3295⟩,⟨⟨(R Z772 u80 80),Z4144,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u32 (R u16 Z1614 16) 32),Z2594,Z3612⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3904,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1017,(R u101 Z1937 101),Z2803⟩,⟨⟨(R Z405 u80 80),Z3981,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1218,(R (R u106 Z2168 106) u122 122),(R u108 Z3097 108)⟩,⟨⟨(R u16 Z566 16),Z4063,(R u16 Z566 16),(R u16 Z566 16)⟩,(R Z1446 u96 96),Z2382,Z3321⟩,⟨⟨(R u32 (R u16 Z791 16) 32),Z4163,(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,(R u106 Z1752 106),Z2648,Z3663⟩⟩,⟨⟨⟨Z158,Z3924,Z158,Z158⟩,(R u85 Z1066 85),(R u101 Z1988 101),Z2849⟩,⟨⟨(R Z481 u42 42),Z4002,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1288,(R u108 Z2254 108),Z3192⟩,⟨⟨Z656,Z4098,Z656,Z656⟩,(R u32 Z1516 32),Z2421,Z3424⟩,⟨Z894,Z1799,Z2665,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,Z943,(R u108 Z1858 108),Z2691⟩,⟨⟨Z192,Z3947,Z192,Z192⟩,Z1129,Z2046,Z2894⟩,⟨⟨Z516,Z4026,Z516,Z516⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u101 Z2317 101),Z3247⟩,⟨⟨(R Z723 u80 80),Z4131,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1579,Z2537,Z3521⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,(R u37 Z1907 37),Z2769⟩,⟨⟨Z336,Z3965,Z336,Z336⟩,(R u32 Z1187 32),(R u121 (R u106 Z2096 106) 121),(R u121 Z2942 121)⟩,⟨⟨Z547,Z4047,Z547,Z547⟩,Z1424,Z2365,Z3302⟩,⟨⟨Z776,Z4148,Z776,Z776⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2618 u49 49) u59 59),Z3617⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3909,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1036,(R u101 Z1941 101),Z2812⟩,⟨⟨(R u65 Z434 65),Z3985,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1227,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u121 Z3137 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4083,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u85 Z1482 85),Z2389,Z3328⟩,⟨⟨(R u16 Z795 16),Z4167,(R u16 Z795 16),(R u16 Z795 16)⟩,Z1757,Z2652,Z3670⟩⟩,⟨⟨⟨Z162,Z3930,Z162,Z162⟩,(R u21 Z1080 21),(R u101 Z1998 101),Z2855⟩,⟨⟨(R u106 Z489 106),Z4008,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1316,(R u108 (R u106 Z2261 106) 108),Z3200⟩,⟨⟨(R Z669 u69 69),Z4102,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1543,Z2427,Z3437⟩,⟨Z898,Z1810,Z2674,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,Z957,(R u37 Z1878 37),Z2698⟩,⟨⟨Z286,Z3952,Z286,Z286⟩,(R u85 Z1156 85),Z2051,Z2902⟩,⟨⟨Z522,Z4032,Z522,Z522⟩,Z1370,Z2329,(R Z3258 u123 123)⟩,⟨⟨Z762,Z4135,Z762,Z762⟩,Z1596,Z2580,Z3563⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3895,(R u65 Z69 65),(R u65 Z69 65)⟩,Z989,(R u37 Z1913 37),Z2792⟩,⟨⟨(R Z352 u69 69),Z3971,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1195,(R u121 Z2109 121),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z554,Z4052,Z554,Z554⟩,Z1434,Z2369,(R Z3313 u96 96)⟩,⟨⟨(R u32 (R u16 Z783 16) 32),Z4153,(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,(R u101 (R u65 Z1703 65) 101),Z2636,Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3916,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1040,(R u37 Z1960 37),Z2830⟩,⟨⟨(R u65 Z447 65),Z3992,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1234 u96 96),(R u108 Z2201 108),(R u121 Z3150 121)⟩,⟨⟨(R Z612 u80 80),Z4087,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u85 Z1493 85),Z2401,Z3338⟩,⟨Z830,Z1770,Z2656,Z3716⟩⟩,⟨⟨⟨Z174,Z3934,Z174,Z174⟩,Z1102,Z2016,Z2866⟩,⟨⟨Z496,Z4012,Z496,Z496⟩,Z1325,(R u108 (R u106 Z2265 106) 108),(R Z3207 u122 122)⟩,⟨⟨(R u16 Z685 16),Z4107,(R u16 Z685 16),(R u16 Z685 16)⟩,(R Z1547 u96 96),Z2435,Z3475⟩,⟨Z922,Z1815,Z2678,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3820,(R u1 Z10 1),(R u1 Z10 1)⟩,Z927,(R Z1842 u44 44),Z2683⟩,⟨⟨Z181,Z3939,Z181,Z181⟩,(R u85 Z1107 85),Z2029,(R Z2885 u64 64)⟩,⟨⟨(R u106 Z501 106),Z4017,(R u106 Z501 106),(R u106 Z501 106)⟩,(R Z1337 u122 122),Z2276,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z707,Z4113,Z707,Z707⟩,(R u32 Z1557 32),Z2469,Z3506⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,Z969,(R u101 Z1891 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z291,Z3958,Z291,Z291⟩,(R u85 Z1167 85),Z2056,Z2908⟩,⟨⟨Z539,Z4038,Z539,Z539⟩,(R Z1389 u123 123),(R Z2351 u42 42),Z3291⟩,⟨⟨Z767,Z4140,Z767,Z767⟩,(R Z1601 u96 96),(R Z2591 u122 122),Z3577⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3900,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1014 u28 28),(R u101 Z1934 101),Z2798⟩,⟨⟨Z402,Z3978,Z402,Z402⟩,(R u32 Z1202 32),(R u108 (R u106 Z2156 106) 108),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z560,Z4058,Z560,Z560⟩,(R Z1442 u96 96),(R u106 Z2374 106),Z3318⟩,⟨⟨(R u16 Z788 16),Z4160,(R u16 Z788 16),(R u16 Z788 16)⟩,(R Z1737 u42 42),(R Z2645 u123 123),Z3656⟩⟩,⟨⟨⟨Z155,Z3921,Z155,Z155⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),Z2840⟩,⟨⟨Z462,Z3999,Z462,Z462⟩,(R u121 Z1277 121),(R u108 (R u106 Z2251 106) 108),Z3186⟩,⟨⟨Z648,Z4095,Z648,Z648⟩,(R u32 Z1511 32),Z2417,Z3359⟩,⟨(R u85 (R u65 Z873 65) 85),Z1788,Z2662,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,Z934,(R u108 Z1852 108),Z2688⟩,⟨⟨Z187,Z3943,Z187,Z187⟩,(R u85 Z1111 85),Z2043,Z2889⟩,⟨⟨(R u106 Z505 106),Z4022,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1341,(R u101 Z2310 101),Z3239⟩,⟨⟨(R Z719 u80 80),Z4128,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u32 Z1562 32),(R u108 Z2478 108),Z3512⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,(R u65 Z62 65),(R u65 Z62 65)⟩,Z979,(R u101 (R Z1904 u69 69) 101),Z2764⟩,⟨⟨Z331,Z3962,Z331,Z331⟩,(R u85 Z1171 85),Z2062,(R u121 Z2939 121)⟩,⟨⟨Z544,Z4043,Z544,Z544⟩,(R Z1393 u123 123),Z2359,Z3296⟩,⟨⟨(R Z773 u80 80),Z4145,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u32 (R u16 Z1620 16) 32),Z2613,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3905,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1020,(R u101 Z1938 101),Z2804⟩,⟨⟨Z406,Z3982,Z406,Z406⟩,Z1220,Z2170,(R u108 Z3098 108)⟩,⟨⟨Z567,Z4064,Z567,Z567⟩,(R u85 Z1475 85),Z2383,Z3322⟩,⟨⟨(R u16 Z792 16),Z4164,(R u16 Z792 16),(R u16 Z792 16)⟩,Z1754,Z2649,Z3665⟩⟩,⟨⟨⟨Z159,Z3926,Z159,Z159⟩,(R u85 Z1069 85),(R u101 Z1995 101),Z2850⟩,⟨⟨(R Z484 u42 42),Z4003,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1305,(R u108 Z2258 108),Z3193⟩,⟨⟨(R Z665 u69 69),Z4099,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1532,Z2424,Z3430⟩,⟨Z895,Z1801,Z2666,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,Z944,(R u108 Z1859 108),Z2692⟩,⟨⟨Z193,Z3948,Z193,Z193⟩,(R u21 Z1130 21),Z2047,Z2896⟩,⟨⟨Z518,Z4027,Z518,Z518⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u101 Z2320 101),Z3251⟩,⟨⟨Z724,Z4132,Z724,Z724⟩,Z1591,Z2541,Z3524⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R u65 Z66 65),(R u65 Z66 65)⟩,Z983,(R u37 Z1908 37),Z2778⟩,⟨⟨Z343,Z3967,Z343,Z343⟩,Z1189,(R u121 (R u106 Z2100 106) 121),(R u121 Z2943 121)⟩,⟨⟨Z548,Z4048,Z548,Z548⟩,Z1428,(R u106 Z2366 106),Z3304⟩,⟨⟨(R u16 Z778 16),Z4150,(R u16 Z778 16),(R u16 Z778 16)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2619 u59 59),Z3619⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3911,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1037,Z1957,Z2814⟩,⟨⟨(R u65 Z437 65),Z3986,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1230 u96 96),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u121 Z3138 121)⟩,⟨⟨(R u108 Z600 108),Z4084,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u85 Z1487 85),Z2392,Z3333⟩,⟨(R u32 (R u16 Z796 16) 32),(R u106 Z1758 106),Z2653,Z3677⟩⟩,⟨⟨⟨Z163,Z3931,Z163,Z163⟩,(R u21 Z1083 21),(R u101 Z2000 101),Z2856⟩,⟨⟨Z491,Z4009,Z491,Z491⟩,Z1319,(R u108 (R u106 Z2262 106) 108),Z3204⟩,⟨⟨(R Z670 u69 69),Z4104,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1544,Z2428,Z3439⟩,⟨Z899,Z1811,Z2675,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3861,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z959,(R u37 Z1879 37),Z2699⟩,⟨⟨Z287,Z3953,Z287,Z287⟩,(R u85 Z1157 85),Z2052,Z2903⟩,⟨⟨Z528,Z4033,Z528,Z528⟩,Z1372,Z2332,(R Z3259 u123 123)⟩,⟨⟨Z763,Z4136,Z763,Z763⟩,Z1597,Z2583,Z3564⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3896,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1008,(R u37 Z1914 37),Z2793⟩,⟨⟨(R u16 Z371 16),Z3972,(R u16 Z371 16),(R u16 Z371 16)⟩,(R u32 Z1197 32),(R u108 (R u106 Z2144 106) 108),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z555,Z4053,Z555,Z555⟩,Z1435,Z2370,(R Z3314 u96 96)⟩,⟨⟨(R u16 Z784 16),Z4154,(R u16 Z784 16),(R u16 Z784 16)⟩,(R u101 (R u65 Z1704 65) 101),Z2639,Z3641⟩⟩,⟨⟨⟨Z139,Z3917,Z139,Z139⟩,Z1041,(R u37 Z1961 37),Z2832⟩,⟨⟨(R u65 Z449 65),Z3993,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1265 121),(R u108 Z2205 108),Z3155⟩,⟨⟨Z618,Z4088,Z618,Z618⟩,Z1496,Z2411,Z3339⟩,⟨(R u21 (R u1 Z836 1) 21),Z1773,Z2657,Z3719⟩⟩,⟨⟨⟨Z175,Z3935,Z175,Z175⟩,(R u85 Z1103 85),Z2017,Z2869⟩,⟨⟨Z497,Z4013,Z497,Z497⟩,Z1326,(R u108 Z2266 108),(R Z3209 u122 122)⟩,⟨⟨(R u16 Z687 16),Z4108,(R u16 Z687 16),(R u16 Z687 16)⟩,(R Z1548 u96 96),(R u16 Z2444 16),Z3498⟩,⟨Z923,Z1818,Z2679,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3821,(R u1 Z11 1),(R u1 Z11 1)⟩,Z929,(R Z1843 u44 44),Z2684⟩,⟨⟨Z184,Z3940,Z184,Z184⟩,(R u85 Z1108 85),Z2030,Z2886⟩,⟨⟨Z502,Z4018,Z502,Z502⟩,(R Z1338 u122 122),(R (R Z2299 u41 41) u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z714,Z4124,Z714,Z714⟩,(R u32 Z1558 32),(R u108 Z2472 108),Z3508⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,Z970,(R u101 Z1894 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z293,Z3959,Z293,Z293⟩,(R u85 Z1168 85),Z2057,Z2909⟩,⟨⟨Z541,Z4040,Z541,Z541⟩,(R Z1390 u123 123),(R Z2354 u42 42),Z3292⟩,⟨⟨Z768,Z4141,Z768,Z768⟩,(R Z1603 u96 96),(R Z2592 u122 122),Z3578⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3901,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1015 u28 28),(R u101 Z1935 101),Z2801⟩,⟨⟨(R Z403 u80 80),Z3979,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1214,(R u108 (R u106 Z2158 106) 108),Z3052⟩,⟨⟨Z562,Z4061,Z562,Z562⟩,(R Z1443 u96 96),Z2375,Z3319⟩,⟨⟨(R u32 (R u16 Z789 16) 32),Z4161,(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,(R u106 Z1749 106),(R Z2646 u123 123),Z3658⟩⟩,⟨⟨⟨Z156,Z3922,Z156,Z156⟩,(R u85 Z1060 85),(R u101 Z1986 101),Z2841⟩,⟨⟨Z471,Z4000,Z471,Z471⟩,(R u121 Z1280 121),(R u108 (R u106 Z2252 106) 108),Z3187⟩,⟨⟨Z650,Z4096,Z650,Z650⟩,(R u32 Z1512 32),Z2418,Z3412⟩,⟨(R u85 (R u65 Z875 65) 85),Z1797,Z2663,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,Z936,(R u108 Z1853 108),Z2689⟩,⟨⟨Z189,Z3944,Z189,Z189⟩,(R u85 Z1112 85),Z2044,Z2892⟩,⟨⟨Z506,Z4024,Z506,Z506⟩,Z1358,(R u101 Z2311 101),Z3241⟩,⟨⟨(R Z720 u80 80),Z4129,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u32 Z1563 32),(R Z2485 u80 80),Z3514⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,Z980,Z1905,Z2765⟩,⟨⟨Z334,Z3963,Z334,Z334⟩,Z1180,Z2063,(R u121 Z2940 121)⟩,⟨⟨Z545,Z4045,Z545,Z545⟩,Z1422,(R u106 Z2361 106),Z3298⟩,⟨⟨(R Z774 u80 80),Z4146,(R Z774 u80 80),(R Z774 u80 80)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z2615 u49 49) u59 59),Z3614⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3906,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1026,(R u101 Z1939 101),Z2806⟩,⟨⟨(R u1 Z408 1),Z3983,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1221,Z2188,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u16 Z570 16),Z4079,(R u16 Z570 16),(R u16 Z570 16)⟩,(R u85 Z1478 85),Z2387,Z3325⟩,⟨⟨(R u32 (R u16 Z793 16) 32),Z4165,(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,(R u106 Z1755 106),Z2650,Z3666⟩⟩,⟨⟨⟨Z160,Z3927,Z160,Z160⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1996 101),Z2851⟩,⟨⟨Z486,Z4004,Z486,Z486⟩,(R (R Z1309 u25 25) u28 28),(R u108 Z2259 108),Z3198⟩,⟨⟨(R Z666 u69 69),Z4100,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1533,Z2425,Z3432⟩,⟨Z896,Z1808,Z2667,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,Z945,Z1867,Z2693⟩,⟨⟨Z284,Z3949,Z284,Z284⟩,(R u21 Z1142 21),Z2049,Z2897⟩,⟨⟨Z519,Z4030,Z519,Z519⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2322 101),Z3252⟩,⟨⟨(R u16 Z731 16),Z4133,(R u16 Z731 16),(R u16 Z731 16)⟩,Z1592,Z2560,Z3525⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R u65 Z67 65),(R u65 Z67 65)⟩,Z984,(R u37 Z1910 37),Z2790⟩,⟨⟨Z344,Z3968,Z344,Z344⟩,(R u32 Z1191 32),(R u121 Z2102 121),(R u121 Z2944 121)⟩,⟨⟨Z550,Z4049,Z550,Z550⟩,Z1429,(R u106 Z2367 106),Z3307⟩,⟨⟨(R u32 (R u16 Z780 16) 32),Z4151,(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,(R u101 (R u65 Z1692 65) 101),Z2627,Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3914,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1038,Z1958,Z2815⟩,⟨⟨(R u65 Z441 65),Z3990,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1232 u96 96),(R (R Z2195 u44 44) u59 59),(R u121 Z3143 121)⟩,⟨⟨(R u108 Z601 108),Z4085,(R u108 Z601 108),(R u108 Z601 108)⟩,(R u85 Z1488 85),Z2394,Z3335⟩,⟨(R u32 (R u16 Z797 16) 32),Z1761,Z2654,Z3680⟩⟩,⟨⟨⟨Z172,Z3932,Z172,Z172⟩,(R u21 Z1085 21),Z2009,Z2858⟩,⟨⟨(R u106 Z492 106),Z4010,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1320,(R u108 (R u106 Z2263 106) 108),(R Z3205 u122 122)⟩,⟨⟨Z671,Z4105,Z671,Z671⟩,Z1545,Z2429,Z3447⟩,⟨Z920,Z1812,Z2676,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3862,(R u1 Z37 1),(R u1 Z37 1)⟩,Z962,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z288,Z3954,Z288,Z288⟩,(R u85 Z1158 85),Z2053,Z2905⟩,⟨⟨Z531,Z4034,Z531,Z531⟩,Z1373,Z2343,(R Z3260 u123 123)⟩,⟨⟨Z764,Z4137,Z764,Z764⟩,Z1598,Z2586,Z3570⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3897,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1010 u28 28),Z1931,Z2794⟩,⟨⟨Z395,Z3973,Z395,Z395⟩,(R u32 Z1199 32),(R u108 (R u106 Z2145 106) 108),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z556,Z4055,Z556,Z556⟩,Z1436,Z2371,(R Z3315 u96 96)⟩,⟨⟨(R u32 (R u16 Z785 16) 32),Z4156,(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,Z1712,(R Z2641 u123 123),Z3645⟩⟩,⟨⟨⟨Z141,Z3918,Z141,Z141⟩,(R u21 Z1044 21),(R u37 Z1970 37),Z2837⟩,⟨⟨(R u65 Z450 65),Z3994,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1268 121),Z2214,Z3158⟩,⟨⟨(R Z639 u5 5),Z4089,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1500,Z2412,Z3341⟩,⟨(R u21 (R u1 Z842 1) 21),Z1774,Z2658,Z3721⟩⟩,⟨⟨⟨Z178,Z3936,Z178,Z178⟩,(R u85 Z1104 85),Z2022,(R Z2880 u64 64)⟩,⟨⟨(R u106 Z498 106),Z4014,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1328,(R u108 Z2268 108),(R Z3210 u122 122)⟩,⟨⟨Z696,Z4110,Z696,Z696⟩,(R Z1550 u96 96),(R (R Z2456 u44 44) u64 64),Z3500⟩,⟨Z924,Z1825,Z2680,Z3800⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
