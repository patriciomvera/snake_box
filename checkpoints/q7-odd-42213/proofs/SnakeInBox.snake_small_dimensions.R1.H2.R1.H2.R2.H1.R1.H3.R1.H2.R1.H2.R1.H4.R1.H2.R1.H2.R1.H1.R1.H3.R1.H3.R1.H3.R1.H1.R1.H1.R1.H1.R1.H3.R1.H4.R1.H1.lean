import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2720569 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117657945423896) (lf 155653) (lf 155653)) (lf 123705863954585) (lf 119311039013063) (lf 1080992019110461640)) (node (lf 7379382255801213173892) (lf 15906250925) (lf 53331750395977) (lf 9445818464106941382832)) (node (lf 117108525670547) (lf 35737953542169) (lf 1794139) (lf 3178765)) (node (lf 120407194837147) (lf 11806208975238779568160) (lf 123710025162911) (lf 3293515))) (node (node (node (lf 11074084997) (lf 1474612) (lf 11074084997) (lf 11074084997)) (lf 8265006124671624773776) (lf 1695949) (lf 139104127590605)) (node (lf 1171471) (lf 12819226791) (lf 132505178595473) (lf 208915598639164)) (node (lf 17044108140563) (lf 68723839311901) (lf 68725987057741) (lf 3244315)) (node (lf 121506840682651) (lf 55530505183301) (lf 12986944728738600452128) (lf 3293533))) (node (node (lf 13355786375) (lf 1368103) (lf 14832738501) (lf 140203907735783)) (node (lf 44533509398537) (lf 16174686383) (lf 186922681532436) (lf 141304359002305)) (node (lf 10671546515) (lf 139100905971885) (lf 139103322218701) (lf 3178801)) (node (lf 87421577519247) (lf 1026937276964839556) (lf 1876069) (lf 3309933))) (node (node (lf 84122371432583) (lf 163831125229612) (lf 14966989007) (lf 13577312605488510992464)) (node (lf 84672462880915) (lf 33538930286629) (lf 999917878962077846) (lf 3227907)) (node (lf 88520954912905) (lf 12953575599) (lf 53332690001951) (lf 3473729)) (node (lf 53330676293663) (lf 127008023044231) (lf 130857387475110) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 86871887822876) (lf 1204359) (lf 1204359)) (lf 88521223381137) (lf 128107132035269) (lf 68727060930637)) (node (lf 42333143965709) (lf 12684992653) (lf 53331750395921) (lf 2072757)) (node (lf 99516071190661) (lf 12819341499) (lf 1558297154291458074) (lf 3522833)) (node (lf 120407194820755) (lf 106115691421873) (lf 140202699612375) (lf 3375445))) (node (node (node (lf 13221601413) (lf 123159530176596) (lf 13221601413) (lf 13221601413)) (lf 55528894341157) (lf 1679437) (lf 1080994217999302828)) (node (lf 87420906365063) (lf 16040583343) (lf 132506252353741) (lf 2089087)) (node (lf 47830433718279) (lf 106115557187741) (lf 51132995575837) (lf 3522845)) (node (lf 6936696433977169445004) (lf 55531042021381) (lf 1585320401323032608) (lf 3408225))) (node (node (lf 11208417415) (lf 15503515783) (lf 1695823) (lf 140203907735727)) (node (lf 6493974569610265067656) (lf 12953460909) (lf 14564368533) (lf 141304224686305)) (node (lf 118208171532423) (lf 9298010295745849426076) (lf 121510330736797) (lf 3424565)) (node (lf 8191210140627843104910) (lf 56630687899719) (lf 1603340847951945796) (lf 3408241))) (node (node (lf 110511187370119) (lf 12483674284) (lf 16040714439) (lf 13577312605488242360368)) (node (lf 46732801122323) (lf 1387141674337476644) (lf 119311441764505) (lf 3318163)) (node (lf 972865490711134356) (lf 140200686117039) (lf 52232909938719) (lf 3178821)) (node (lf 53328528777233) (lf 1035945575865442438) (lf 62129454243913) (lf 3359103)))) (node (node (node (node (lf 2483101701) (lf 123155772080156) (lf 2483101701) (lf 2483101701)) (lf 123705863938193) (lf 7969930299079227113608) (lf 13429788193594314162220)) (node (lf 95117487743109) (lf 1433647) (lf 62128917192721) (lf 138553767657652)) (node (lf 117108525670533) (lf 1548349) (lf 122060556427418) (lf 3293463)) (node (lf 981886983818403986) (lf 141300197728433) (lf 122609976598687) (lf 3490133))) (node (node (node (lf 7231862348606289805445) (lf 1835104) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12148121765) (lf 5436448781) (lf 62129856897103)) (node (lf 96217938911367) (lf 62126769446959) (lf 123709085524113) (lf 140203773386943)) (node (lf 10268893331) (lf 139100906021021) (lf 123709890978005) (lf 3178789)) (node (lf 8117414157133615890572) (lf 117111747322053) (lf 141302345474209) (lf 3514795))) (node (node (lf 1122313) (lf 127555161342116) (lf 5436465167) (lf 1144046262788341934)) (node (lf 7674638256168252850312) (lf 132504104607917) (lf 52232641372183) (lf 1157564759124345056)) (node (lf 1253401) (lf 35738356146207) (lf 9298167940976811278492) (lf 3211577)) (node (lf 18144022470681) (lf 127007486189767) (lf 1062977070777794724) (lf 3539313))) (node (node (lf 110510650499205) (lf 3288702989) (lf 16040714383) (lf 132507192107185)) (node (lf 46730922074117) (lf 11363464596172608667668) (lf 123709622493385) (lf 3449251)) (node (lf 1269787) (lf 140200551866527) (lf 69825364353055) (lf 3408201)) (node (lf 53330676293657) (lf 12101532530700077023300) (lf 15638257893) (lf 3539327)))) (node (node (node (node (lf 2483200005) (lf 117658348077086) (lf 2483200005) (lf 2483200005)) (lf 123708011454617) (lf 8560262142083443753096) (lf 132507057823917)) (node (lf 112711552868493) (lf 11879702695) (lf 132505178595529) (lf 205617130946646)) (node (lf 7822230218758660702340) (lf 35738221977645) (lf 68725718605909) (lf 3424537)) (node (lf 85837127663781805736280084) (lf 1153027620231053472) (lf 9371954918371161129118) (lf 3359067))) (node (node (node (lf 79187223900077411688054791) (lf 1966192) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15369281669) (lf 7315496973) (lf 69826438291535)) (node (lf 1187857) (lf 11215908654132681342992) (lf 8855378520966094717072) (lf 1153061708313116862)) (node (lf 118208171548823) (lf 106115557073053) (lf 121510733455517) (lf 3244331)) (node (lf 86441664369572614550798358) (lf 125907571875973) (lf 9445746397716005191840) (lf 3457381))) (node (node (lf 40133852209157) (lf 127555161325704) (lf 7449862223) (lf 1974385)) (node (lf 1234000593027235859) (lf 16174686353) (lf 122609976533143) (lf 1157563658807279808)) (node (lf 10330428900450345582600) (lf 11732696719070832476190) (lf 69825498701915) (lf 3350935)) (node (lf 35736342749209) (lf 127007083520135) (lf 130857454854342) (lf 3187075))) (node (node (lf 10268844169) (lf 7315234853) (lf 62127843434569) (lf 141303419314353)) (node (lf 86321931657363) (lf 1556630) (lf 1008925627905638600) (lf 3383707)) (node (lf 10404369013426501156891) (lf 140200551768223) (lf 140202833862875) (lf 3162443)) (node (lf 106113677910173) (lf 12101532530700077006856) (lf 132506789388489) (lf 123154966773776))))) (node (node (node (node (node (lf 141838207991812) (lf 123155503644696) (lf 141838207991812) (lf 141838207991812)) (lf 106113677910161) (lf 114912455614601) (lf 1941613)) (node (lf 1155085) (lf 12684992677) (lf 62127843418185) (lf 9445818463007429755056)) (node (lf 86321931657349) (lf 171528109367348) (lf 6376104027) (lf 3244301)) (node (lf 102814874558611) (lf 11806208975238779502624) (lf 140202833862863) (lf 3342667))) (node (node (node (lf 13221568645) (lf 1572928) (lf 13221568645) (lf 13221568645)) (lf 8265006124671624741008) (lf 1794253) (lf 130307497500845)) (node (lf 25840603766799) (lf 11745419407) (lf 123709085556937) (lf 1711436585126035516)) (node (lf 47830433718291) (lf 68723570810925) (lf 53332555702301) (lf 3326235)) (node (lf 103914386186381) (lf 55531042054213) (lf 1585320401457348640) (lf 3211615))) (node (node (lf 10134610055) (lf 1433767) (lf 13758931085) (lf 132507192058063)) (node (lf 82209907356971112272592904) (lf 106114751783057) (lf 1531274456545656852) (lf 141304358904033)) (node (lf 118208171532435) (lf 139100905971869) (lf 123709890863261) (lf 3211569)) (node (lf 122606218043535) (lf 1630279) (lf 59930430971973) (lf 3342701))) (node (node (lf 9731907719) (lf 1433773) (lf 16040730831) (lf 13577312605488510992432)) (node (lf 1220629) (lf 33538930286613) (lf 122060220711062) (lf 3252619)) (node (lf 119307280490633) (lf 12953575583) (lf 69825498701903) (lf 3506497)) (node (lf 35736342732825) (lf 1035945575865450695) (lf 1908841) (lf 3473789)))) (node (node (node (node (lf 9798992004) (lf 98966515908636) (lf 9798992004) (lf 9798992004)) (lf 106113677893785) (lf 114912455598217) (lf 68727060930605)) (node (lf 9887797121270329483268) (lf 15906349229) (lf 62128917192777) (lf 1876181)) (node (lf 117108257235077) (lf 12685107355) (lf 14967087323) (lf 3358995)) (node (lf 837756402579759250) (lf 106115691421857) (lf 122610245099679) (lf 3391829))) (node (node (node (lf 11074183301) (lf 1736788) (lf 11074183301) (lf 11074183301)) (lf 55528894275589) (lf 5436448837) (lf 1135039063399170220)) (node (lf 113809185431687) (lf 16040452239) (lf 123709085556881) (lf 69826438225983)) (node (lf 47830836371463) (lf 139101174472891) (lf 68725718556701) (lf 3359007)) (node (lf 8117288054694580748428) (lf 11953868503918762827780) (lf 141302345490649) (lf 3440993))) (node (node (lf 13355901063) (lf 15503581351) (lf 5436465223) (lf 140203773452495)) (node (lf 7674566190327676371080) (lf 11879686289) (lf 121510330671253) (lf 141304224686273)) (node (lf 14429708439) (lf 1564735) (lf 139103053717661) (lf 3473717)) (node (lf 8191210140627843072142) (lf 47833655336967) (lf 1603340847951945764) (lf 3441009))) (node (node (lf 13490004103) (lf 1417261) (lf 13893165199) (lf 13577312604388730732592)) (node (lf 29139004497941) (lf 1387141674337476628) (lf 123709622509769) (lf 3326211)) (node (lf 972861642219094152) (lf 140200686117023) (lf 69825364451359) (lf 3227973)) (node (lf 53330676293661) (lf 1646665) (lf 62129454227529) (lf 3383707)))) (node (node (node (node (lf 4630585349) (lf 1277980) (lf 4630585349) (lf 4630585349)) (lf 123708011454621) (lf 8560226109437932765320) (lf 13429788191944442740780)) (node (lf 112709673787525) (lf 4228259887) (lf 101553901283135817486237712) (lf 1040487)) (node (lf 6641530511650192507012) (lf 35738222026805) (lf 1810525) (lf 3326231)) (node (lf 981886983952621714) (lf 869299194305052832) (lf 140202699579551) (lf 3539285))) (node (node (node (lf 1543577607) (lf 139653010145376) (lf 1543577607) (lf 1543577607)) (lf 11611185285) (lf 6241755205) (lf 62129856897071)) (node (lf 113810124955783) (lf 35737416605713) (lf 132505178546321) (lf 140754603065566)) (node (lf 118207768879251) (lf 106115557138605) (lf 139103322218715) (lf 3227941)) (node (lf 1302559) (lf 125907840344261) (lf 141302345441489) (lf 3539297))) (node (node (lf 13745036271623) (lf 1044931881714614408) (lf 6375989319) (lf 1080995317645164718)) (node (lf 7674638256168252833928) (lf 132503030833297) (lf 6376054807) (lf 1157564759124345024)) (node (lf 10330320810210796666888) (lf 69823350956079) (lf 9298154428528259072156) (lf 3309881)) (node (lf 18144022470673) (lf 113812943986823) (lf 1892455) (lf 3228023))) (node (node (lf 10268778629) (lf 7315267629) (lf 8781650092566125265038) (lf 141303419363537)) (node (lf 46732801155093) (lf 103366241058964) (lf 123709622493337) (lf 3514795)) (node (lf 17044376608787) (lf 12819226783) (lf 105785658228184424664121374) (lf 3424585)) (node (lf 53330676293649) (lf 12101424440460528091144) (lf 132506789404873) (lf 83572547584016)))) (node (node (node (node (lf 4630814725) (lf 123155906297886) (lf 4630814725) (lf 4630814725)) (lf 123708011454609) (lf 647245) (lf 139104396091597)) (node (lf 95118293049477) (lf 12819243183) (lf 114912858284177) (lf 2072701)) (node (lf 7822230220957683957892) (lf 35738221977629) (lf 53332555767885) (lf 3473689)) (node (lf 85837127663781805736230924) (lf 1153027620096835744) (lf 1843297) (lf 3178845))) (node (node (node (lf 9597689991) (lf 2064508) (lf 9597689991) (lf 9597689991)) (lf 99517413499013) (lf 14027432133) (lf 69826438291503)) (node (lf 26939175837705) (lf 11216124826914795126800) (lf 1744981) (lf 140203706269886)) (node (lf 10268893319) (lf 139101174472877) (lf 139103053766813) (lf 3260715)) (node (lf 86441664369572614550798350) (lf 117111747289221) (lf 9445746397716005126304) (lf 3539301))) (node (node (lf 40133852274697) (lf 385069) (lf 6375989263) (lf 62129722695729)) (node (lf 10134659219) (lf 132504104607889) (lf 122060287959238) (lf 3162371)) (node (lf 119307280507029) (lf 12953575611) (lf 53332690034719) (lf 3375425)) (node (lf 53328528793625) (lf 127008023109831) (lf 130857454854310) (lf 3219847))) (node (node (lf 110511187435657) (lf 7315365933) (lf 44535523123217) (lf 9445818464107210014896)) (node (lf 99516071190675) (lf 1360022) (lf 1008925627905638552) (lf 3178761)) (node (lf 10404369013426366930962) (lf 9371810785588751483038) (lf 123710025195679) (lf 3195211)) (node (lf 123705863954589) (lf 114912455614661) (lf 16175145189) (lf 1179664))))) (node (node (node (node (node (lf 1106053) (lf 126454038577176) (lf 1106053) (lf 1106053)) (lf 123705863954577) (lf 119310502125705) (lf 68727060930661)) (node (lf 15944059559941) (lf 11611185293) (lf 44535388905489) (lf 2072805)) (node (lf 99516339658901) (lf 171527639564312) (lf 6241869851) (lf 3326221)) (node (lf 120407060603027) (lf 11806208975238511067168) (lf 123710025097375) (lf 3359055))) (node (node (node (lf 10000375941) (lf 1638472) (lf 10000375941) (lf 10000375941)) (lf 1351717) (lf 1794255) (lf 139104127393965)) (node (lf 43432789811215) (lf 16040452263) (lf 132505178579145) (lf 1711436585126035516)) (node (lf 17044108140551) (lf 68723570810909) (lf 68725987057693) (lf 3440925)) (node (lf 121506840682645) (lf 46734143692805) (lf 12986944728738600452128) (lf 3318163))) (node (node (lf 11208351879) (lf 1368199) (lf 15906480269) (lf 132507192058031)) (node (lf 82209907429036952849072140) (lf 132504104607919) (lf 1531274456545656852) (lf 141304358904001)) (node (lf 14429642899) (lf 139100905906333) (lf 139103322218653) (lf 3375413)) (node (lf 8191075032088930599054) (lf 47834058006599) (lf 57731139018789) (lf 3285391))) (node (node (lf 110510650499207) (lf 1532077) (lf 14027448463) (lf 111225344864161882050265136)) (node (lf 29138736029715) (lf 31339638464533) (lf 123709622509781) (lf 3260675)) (node (lf 119307817394313) (lf 17114341567) (lf 53332689936415) (lf 3522881)) (node (lf 53328528777241) (lf 963883583378350214) (lf 62129454243941) (lf 3506557)))) (node (node (node (node (lf 1089541) (lf 116558702215196) (lf 1089541) (lf 1089541)) (lf 123705863938201) (lf 128107668971721) (lf 68726792429645)) (node (lf 9887797121271134789636) (lf 15906218125) (lf 53331750363153) (lf 1876149)) (node (lf 117110136316053) (lf 12819325083) (lf 14832853147) (lf 3391763)) (node (lf 981871590655615122) (lf 106115691323553) (lf 140202699612319) (lf 3424597))) (node (node (node (lf 13221666949) (lf 138552693194836) (lf 13221666949) (lf 13221666949)) (lf 1315079681447600132) (lf 6241787981) (lf 1957999)) (node (lf 96217938927759) (lf 1450033) (lf 132505178579089) (lf 1720444884026638398)) (node (lf 10256777031044682629126) (lf 103916399665309) (lf 105180088500219139439820828) (lf 3408159)) (node (lf 8117414157133615939732) (lf 11953940561512800755716) (lf 123710025113761) (lf 3473761))) (node (node (lf 13356032135) (lf 15503515783) (lf 6376005711) (lf 140203773452463)) (node (lf 7674638247921714299016) (lf 16174686381) (lf 990910679573102740) (lf 141304224555201)) (node (lf 14429642887) (lf 35738356244511) (lf 139103053652125) (lf 3506485)) (node (lf 8191210140077751713934) (lf 12027736550504854511622) (lf 1603338648727093284) (lf 3457393))) (node (node (lf 84122371432581) (lf 3288703013) (lf 16040845519) (lf 141303419363565)) (node (lf 46731190542357) (lf 1387139475112755220) (lf 123709622509721) (lf 3350935)) (node (lf 972865490711134344) (lf 12819325087) (lf 52232641437727) (lf 3211591)) (node (lf 35736342700049) (lf 44535120453641) (lf 1621357445551800392) (lf 3408255)))) (node (node (node (node (lf 1409392645) (lf 138548935098396) (lf 1409392645) (lf 1409392645)) (lf 106113677861009) (lf 8560262138234951729288) (lf 139104396091621)) (node (lf 95118293082253) (lf 3288719375) (lf 101553901350691461298487312) (lf 1040471)) (node (lf 7822122132367603810436) (lf 68723839311931) (lf 53332555817045) (lf 3375385)) (node (lf 1286173) (lf 1153027620231151792) (lf 140202699514015) (lf 3359063))) (node (node (node (lf 4764803079) (lf 1867876) (lf 4764803079) (lf 4764803079)) (lf 15369347237) (lf 5167947789) (lf 69826572574799)) (node (lf 927837190414786694) (lf 62126769446957) (lf 132506252353681) (lf 140754603065534)) (node (lf 87421443301511) (lf 106115557138589) (lf 123709890977949) (lf 3162411)) (node (lf 34636696870935) (lf 112713432342661) (lf 9445746397716005191888) (lf 3391845))) (node (node (lf 40133852209159) (lf 127554490237064) (lf 7449731143) (lf 1144046262788145326)) (node (lf 1204243) (lf 12953460881) (lf 1540282755446259734) (lf 1157564759124213952)) (node (lf 10330428900450345598996) (lf 69823350956063) (lf 1826911) (lf 3326265)) (node (lf 35736342749213) (lf 127008023060679) (lf 131407277777095) (lf 3252619))) (node (node (lf 110511187370117) (lf 4094009381) (lf 1712209) (lf 132507057856721)) (node (lf 46732801187861) (lf 12819161239) (lf 119311307448473) (lf 3547567)) (node (lf 32437673631771) (lf 17114325167) (lf 105785658223678075989245982) (lf 3457353)) (node (lf 88521357631641) (lf 12101532526851584983048) (lf 16175145191) (lf 85771570872336)))) (node (node (node (node (lf 9463472261) (lf 126454441230366) (lf 9463472261) (lf 9463472261)) (lf 7084274890716363292816) (lf 745551) (lf 139104396091565)) (node (lf 112710479093893) (lf 11879702671) (lf 132506252353743) (lf 208915598770268)) (node (lf 7822230220957885309060) (lf 68723839311925) (lf 68725987057749) (lf 3490073)) (node (lf 88521223397525) (lf 1613893) (lf 53332690051153) (lf 3244381))) (node (node (node (lf 10134560903) (lf 2080894) (lf 10134560903) (lf 10134560903)) (lf 125905692565637) (lf 14832771277) (lf 69826438094895)) (node (lf 44531361882121) (lf 12953460911) (lf 186923151433796) (lf 141304359002353)) (node (lf 118207768879239) (lf 139101174472861) (lf 123709890928845) (lf 3309867)) (node (lf 86441664369572614550765582) (lf 1026937276964864197) (lf 9445746397715736690848) (lf 3342697))) (node (node (lf 9739988966106397196292) (lf 483373) (lf 100949364644900102929432590) (lf 62129722499121)) (node (lf 10403094675) (lf 8855301943827497320592) (lf 122060287959190) (lf 3187075)) (node (lf 88520954929289) (lf 106115691405471) (lf 53332690001999) (lf 3408193)) (node (lf 35736342749201) (lf 118211393151111) (lf 127558852591782) (lf 3391869))) (node (node (lf 13490069641) (lf 11879686309) (lf 62128917192783) (lf 8892402629997261095088)) (node (lf 117108257235091) (lf 12752044182) (lf 977398781112287384) (lf 3211529)) (node (lf 87421711769747) (lf 1581121) (lf 123710025162959) (lf 3244363)) (node (lf 88521357598865) (lf 119310502125765) (lf 15638241481) (lf 85772107743256))))) (node (node (node (node (node (lf 1204357) (lf 1245208) (lf 1204357) (lf 1204357)) (lf 123708011454623) (lf 128106595147913) (lf 62129722662989)) (node (lf 24740957921293) (lf 15906218149) (lf 62128917192781) (lf 2072789)) (node (lf 117108525703317) (lf 4228341787) (lf 6376087579) (lf 3457297)) (node (lf 120409073885339) (lf 11806208974138999439392) (lf 140202833862815) (lf 3178833))) (node (node (node (lf 11074117765) (lf 139651399532616) (lf 11074117765) (lf 11074117765)) (lf 29140078338053) (lf 14631420108) (lf 1135039063399366828)) (node (lf 43433863667727) (lf 12819226767) (lf 114912724066449) (lf 1153060608667254972)) (node (lf 47830836387863) (lf 106115557187765) (lf 68725718556749) (lf 3490077)) (node (lf 121506840682637) (lf 55531042086981) (lf 1585320401457250336) (lf 3375457))) (node (node (lf 13355835527) (lf 1892519) (lf 8707854109071898083468) (lf 140203907735759)) (node (lf 82209907429036952849072136) (lf 132503030849681) (lf 14564368581) (lf 141304358772929)) (node (lf 10671546503) (lf 9298023808194401697964) (lf 139103053717709) (lf 3391797)) (node (lf 8191210140627843104918) (lf 56630151028807) (lf 59930162274341) (lf 3309935))) (node (node (lf 10268778631) (lf 1532079) (lf 14966972615) (lf 13577312605488510795824)) (node (lf 46730922074131) (lf 33538661720085) (lf 119311441764553) (lf 3293443)) (node (lf 720660063086346376) (lf 106115691307167) (lf 69825498701855) (lf 3547567)) (node (lf 35736342732817) (lf 1035941177416278150) (lf 57731273498697) (lf 3539325)))) (node (node (node (node (lf 872488965) (lf 117658213859356) (lf 872488965) (lf 872488965)) (lf 106113677893777) (lf 8560262142083443769540) (lf 68726792429613)) (node (lf 86321394720901) (lf 8707709976289488437388) (lf 62127843385361) (lf 1745077)) (node (lf 99516339626117) (lf 104466222637210) (lf 14967070875) (lf 3277079)) (node (lf 981886983952629915) (lf 141300197744801) (lf 140202699579599) (lf 3473749))) (node (node (node (lf 13221798021) (lf 1753174) (lf 13221798021) (lf 13221798021)) (lf 1315106069726666756) (lf 7315529805) (lf 69826572574823)) (node (lf 113810124972175) (lf 35737416622097) (lf 132506252353737) (lf 141304358887615)) (node (lf 87421443301523) (lf 139100906021045) (lf 105181121531399715726917660) (lf 3522847)) (node (lf 8117414157133615939724) (lf 11953940565911115702276) (lf 123709890961617) (lf 3490145))) (node (node (lf 7305658333200028598407) (lf 96768164659336) (lf 7449747535) (lf 1144046262788341966)) (node (lf 7674638256168252850316) (lf 106114751766673) (lf 1761367) (lf 141303419248833)) (node (lf 7895918115861830975622) (lf 69823350956091) (lf 8265136760400524181660) (lf 3522869)) (node (lf 1318945) (lf 118211393167559) (lf 13134568226422339960868) (lf 3482023))) (node (node (lf 9731907717) (lf 4094042157) (lf 14966972559) (lf 132507192107217)) (node (lf 29138736029701) (lf 1387141674136010772) (lf 119311441666201) (lf 3416479)) (node (lf 972865490711117960) (lf 17114325179) (lf 69825364418591) (lf 3227975)) (node (lf 53328528744465) (lf 57729796874249) (lf 128108608659657) (lf 3506559)))) (node (node (node (node (lf 2483134469) (lf 116558836432926) (lf 2483134469) (lf 2483134469)) (lf 123705863905425) (lf 8560262142083443769480) (lf 132507057823949)) (node (lf 112710479126669) (lf 7449485359) (lf 123709085573321) (lf 843863)) (node (lf 7822230220957885309074) (lf 68723570860085) (lf 68725987057755) (lf 3408153)) (node (lf 33537050976269) (lf 1153027620231151776) (lf 8265145767599913156766) (lf 3408215))) (node (node (node (lf 1543626759) (lf 1884262) (lf 1543626759) (lf 1543626759)) (lf 12148056197) (lf 7315628109) (lf 69826572574767)) (node (lf 927837191354310790) (lf 62126769446929) (lf 8855446076609906966728) (lf 140754602934462)) (node (lf 10671562903) (lf 139101174472885) (lf 139103053766869) (lf 3195179)) (node (lf 52231030431767) (lf 117111478853765) (lf 8302034753247350751392) (lf 3424613))) (node (node (lf 13745036271621) (lf 127555161342088) (lf 5302181903) (lf 1144045712428351662)) (node (lf 1812127763) (lf 16174817457) (lf 122610110881943) (lf 1157564758318907584)) (node (lf 10330428900450345598984) (lf 69823216607263) (lf 53332690034775) (lf 3277119)) (node (lf 53328528793629) (lf 118210990497927) (lf 131407143297191) (lf 3449251))) (node (node (lf 13490004101) (lf 3020201997) (lf 53331750412361) (lf 132507057660081)) (node (lf 46732801122309) (lf 1556646) (lf 123709622395033) (lf 3358983)) (node (lf 50029859676187) (lf 17114325151) (lf 123710025195735) (lf 3539273)) (node (lf 88521357631633) (lf 12101532530700077023240) (lf 15638257865) (lf 86871082516496)))) (node (node (node (node (lf 10000343173) (lf 1294366) (lf 10000343173) (lf 10000343173)) (lf 8264866511433774596240) (lf 181425459019852) (lf 132507057627309)) (node (lf 112711552966797) (lf 16040468655) (lf 123709085573265) (lf 208915598770236)) (node (lf 1237015) (lf 68723839311917) (lf 53332555767837) (lf 3522841)) (node (lf 103914654638235) (lf 46734412161093) (lf 1585320401457348688) (lf 3277149))) (node (node (lf 11208302727) (lf 1026919682631049348) (lf 15906513101) (lf 13503521126143398363182)) (node (lf 44533509398541) (lf 11879702673) (lf 186923151433748) (lf 141304359002337)) (node (lf 14429659287) (lf 103915996946589) (lf 123709890928797) (lf 3326251)) (node (lf 88521357615255) (lf 1026932878649892996) (lf 9445746396616225063072) (lf 3178861))) (node (node (lf 9740205138888510980100) (lf 483375) (lf 14027448519) (lf 62129454063665)) (node (lf 10403111059) (lf 1482805) (lf 118761685827734) (lf 3195139)) (node (lf 119307280507017) (lf 140200686117051) (lf 69825498701911) (lf 3440961)) (node (lf 53328528793617) (lf 127007486173319) (lf 1071984270166769830) (lf 3416479))) (node (node (lf 13490135177) (lf 12685025453) (lf 53331750412305) (lf 9445818464107209818288)) (node (lf 99516339626131) (lf 12752044182) (lf 1008925627771322520) (lf 3293449)) (node (lf 102815008792731) (lf 96716463925156082222497824) (lf 140202833862871) (lf 3260747)) (node (lf 106113677910169) (lf 110514274869385) (lf 16175145161) (lf 86871619387416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eaa206c40d096d 0xbca41fc7190fae 0x2106087823b067e 0x210e087823705e5) (w 0x211637887e10d39 0x211e1af836904d1 0x1f243dac7df0f69 0x1be43ca84d49093)) (q (w 0x135237cc1570e2a 0x3cc175484b8ac2 0x213e2c784da909b 0x1f72428c7eb0f29) (w 0x21563d488538fbe 0x21662d188578d3a 0xdd435a82a505fd 0x1a9c198834504d2))) (q (q (w 0x1b74398822e90b7 0x62a42ec0030db6 0x64a0cec19d01ba 0x217e0d581b10616) (w 0x1fa2430c13909b9 0xf3c27048638fd6 0x3ac17548658afa 0x212a434c31b10cf)) (q (w 0x1a2441d484b824e 0x21b6100816c90d7 0xd761ae836704d1 0x20921b3c1ff02d9) (w 0x201c437c83109ee 0x1d243eb872490e3 0x21d63ef875c90e7 0x1e9a43bc7db0ef5)))) (q (q (q (w 0x169c3f488798fd6 0x21f636385b890f7 0x16923a4c7d70e91 0x164c26e487f8f52) (w 0x1bcc3d785a69103 0xdac35b48838ec6 0x1b0441148858b26 0x1ad2443c83b107a)) (q (w 0xddc17e48898c82 0x22361bb82f89117 0x1ea4447c7df0f15 0x1e5643c87949123) (w 0x1e2c37787a90b51 0x224e12385dc90f3 0xe0a3d7c7b10f5d 0x21d43a348959106))) (q (q (w 0x1bbc3a382ec912f 0x226e1ea84de9133 0x1c9444ec7d70f19 0x1372392c19b0986) (w 0xf5c270489f8b02 0x1d6a451c5931143 0x14142d248a58fd6 0xb2413448a78a0e)) (q (w 0x22ae1d884cc9153 0x1c42456c1f50389 0x1bcc39346e98dd2 0x1c46343882a8de7) (w 0x107c39e87a50f01 0x1924134472784c2 0x22c63448820915f 0xe52459c24505f5))))) (q (q (q (q (w 0xf5c00548b585ae 0x22e611882f2916f 0x1cfe13086ed0e7d 0xbf245dc36505f1) (w 0x13a45ec363048a 0x1a5441e48bf848a 0x21862c988609183 0x230e20a843b082d)) (q (w 0x9a2389c6ed0e25 0x1f7c3a348c584fa 0x153430d86a6918f 0x232e3d8874c9193) (w 0x130417688cd8f22 0x2094277882e919f 0x1ee43e7878e91a3 0x23562e684c111a7))) (q (q (w 0xec42a481010999 0x236612182fc91af 0x130246dc36f04d1 0x1fa246ec6ef0f16) (w 0x21e426247e9914a 0x1e463d88790914b 0x16d246fc2d704b1 0x1cf413048e18a82)) (q (w 0x17dc12482568e7b 0x2396367868091c7 0xbea473c27d05b9 0xdd447348e9848e) (w 0x91c17e825704aa 0x23ae0c2851091cf 0x5ba476c2d70731 0x66a477c20b020a)))) (q (q (q (w 0xcf41cd48f18a4a 0x1d243f048f38416 0x1a8447ac2eb0e93 0x23e63eb87e091ef) (w 0xbc43a4c7490d41 0x23f629286a091f7 0x32247fc5491155 0x1ec0b64901811e)) (q (w 0x241643a87dc9207 0x40c0b749078702 0x242e0f087fe9213 0x784486c3550709) (w 0x24463eb8772921f 0x169c1fb89138f56 0x1bc43b983f6922b 0xcbc1a082688de3))) (q (q (w 0xd0642a86a0865f 0x1f7434f49178b52 0x1f543be47dd8dde 0x1e2c3ef87709233) (w 0x16a444884bc9237 0x60429d8510923b 0xcc41a28268923f 0x1bae37686ea9243)) (q (w 0x1bb6377878b0979 0x248e28f80f5097d 0xe5a492c8550b51 0x22442d1492786b6) (w 0x241e48386a09253 0xbac495c8970701 0x24be07984be925b 0x168a498c48b0b51)))))) (q (q (q (q (q (w 0x241434f43418682 0x24d618e83871267 0x56438fc6f50e3d 0x24e624885a6926f) (w 0x202a49dc3a30979 0x22743f0480b81da 0x24fe34e84c5127b 0x250618e87491099)) (q (w 0x250e3f28791097d 0x147418e89458d42 0x1b84001494781e6 0x5fc0e346e18dc6) (w 0x252618886a08dc7 0x3cc180831d11ed 0x252e0bf81ae91ef 0x12fa37ac6f50e9d))) (q (q (w 0x1ea43a7c6ef0f16 0x9824a7c5a9129b 0x122c4a747398e72 0x1e36422878c929f) (w 0x107a422c9430d39 0xc9c134477d8efa 0xcfc1968268864f 0x241648286a49287)) (q (w 0x1eb43e6c7cf0f99 0x254e2d4866b12a3 0x244e2d4891307e1 0x25561d185eb07e1) (w 0x255e2c681810a21 0x13024acc05102b1 0x147c452495b8746 0x257e07982ec92bb)))) (q (q (q (w 0x1c6c3bac7cf0ee9 0x202e079880a92c3 0x258e4aa896102a9 0x25960ac883f0b51) (w 0x13044b3c88f0e2d 0x1b7436d800292d3 0x1b7628f85a28db7 0x5524b5c6f512bd)) (q (w 0x12fa4b6c4bf12ce 0x1f5c38c496f92ce 0x5544b8c75f0e33 0x24aa4bac38512e7) (w 0x1e2a495c84d0696 0x1d1c175478b90ea 0x25c40ab46ef8dde 0x21d624589168e8f))) (q (q (w 0x5624bbc3770d75 0x254067497981de 0x1c7446582ea92f7 0x169a4bec1551197) (w 0x33a3cac4d50f2a 0x5f4070497f85a6 0xbaa4c1c1011303 0x1b4065474d8e9a)) (q (w 0x21e643c8922930b 0x7841a049878a3e 0x12fa4c5c31d1313 0x1d24177498d81c6) (w 0xc940eb8340931f 0x1a76302869c9323 0x264e30583230d3d 0x1e8a4c5c5611315))))) (q (q (q (q (w 0x15d62ba841f10ee 0xd1a43bc2a30191 0x1fc0b749958616 0x266615b8382932f) (w 0xc9a4cdc13f09b9 0x23d434f43278666 0x1814079831d133b 0x26862c085b6933f)) (q (w 0xe1a4d1c973070d 0x12f24d2c32103c6 0x1e3630283a30f1a 0x14ac30283a3127d) (w 0x181434f493f81da 0x1f5c3db85c8934f 0x14ac4a249a98fc2 0xc944d5c0f5128b))) (q (q (w 0x1a0421f867a935b 0x26be15180b6887f 0xfda4d8c52b097d 0x5dc39349b3891e) (w 0x259c0a949b582ea 0x1c002814e936f 0x246e48d83f89373 0x74407689b70981)) (q (w 0x1a7c47c87b69377 0x26f62be84da91f3 0x137a4dfc57709b5 0x51400549c1828a) (w 0xe6c13e82f29387 0xd942bf86b6938b 0x27262b7883c938f 0xca6194833904d1)))) (q (q (q (w 0x54a4e5c5870d6d 0x3b44a249cd92de 0x12c02682fa939f 0x274e234865493a3) (w 0x275631c863b0e4d 0xca23e5c7d70f95 0x275e1cc839b06c2 0xb141348329124d)) (q (w 0x16fa493c9d705a2 0x1a8a4ecc5410946 0x1f5c3db46a3927a 0x1f5e46985c88f6f) (w 0x16f249ec1770331 0x15f42de49db8b02 0x14d42dc49dd893a 0x28c4da49df8aee))) (q (q (w 0x1ee63e787b893c3 0x278e0b6801f02d1 0xbe23b9c7cb0ee5 0xb4413447cb823e) (w 0xe5c1cd835b06c2 0x279e12582f693cb 0xc3a4f4c35b04d1 0xd9417b49eb82fe)) (q (w 0x27be27284dc93db 0x27c600f802105e5 0x5b24e3c6c7138d 0xa6c46249f389da) (w 0x27d624783f8918b 0xe644fbc29f0d69 0x1bac00149f9908e 0x66c04389b48dd7))))))) (q (q (q (q (q (q (w 0xc9a043c1d30332 0xfc17d49fb858a 0x27f612682fa807f 0xe6c1cc8361064d) (w 0x280605681ca93ff 0xdea501c0a901a1 0xdd446d4a058612 0x281e15282f691b7)) (q (w 0xa8617c82a105f5 0x1aea504c57f09b9 0x1e2c1c14a0b8c5a 0x1d963b387648f17) (w 0xa8c0e54a0d8706 0xbf2507c37305fa 0x123c3354a118532 0x285646d82f89427))) (q (q (w 0xfd250bc4b501a5 0x2bc2394a198792 0x12bc2f984169437 0x26de4db84c4943b) (w 0x287e103835d0731 0x288619d832b04d1 0xd22511c0f51361 0x28821a4c26304ce)) (q (w 0x28441cc49f793ee 0x24141c14a1186c2 0x1d9c3974a258c0a 0x28761ec8a1c8e5f) (w 0x1daa513c34b0d6d 0x24661d6841f1232 0x2792514c1371119 0x26ba4fdc9ff13f6)))) (q (q (q (w 0x13ac4324045808a 0x22f60a388bc90cb 0x238a451c1491145 0x14944c848e380d6) (w 0xe461c889f69323 0xa373c6e70005 0x1b9400146df8dbe 0xe637b80388007)) (q (w 0x362372c70b01b1 0x1cd413040d98e1a 0x1c2e39b82608def 0x107a130c73b04c1) (w 0x1dec20f470d8ef2 0x1cde3bf841e8e6b 0x107a39dc781083d 0x1e1422e441f8f06))) (q (q (w 0x14263cc850888bb 0x1caa34cc7d30d31 0x1fac01c472b8fd6 0x1b963f586e48073) (w 0x142222ec7eb08b9 0x1f7c06c45098fd6 0x1c1e3e7870681b3 0x1ca238ec7b10e39)) (q (w 0x1d9c38447298ece 0x1bde3ec86f68e13 0x1b7a386c7d90e19 0x1f6c38546df8fb6) (w 0x1cd63ed87348e17 0x1daa399c7d50e65 0x1f543b747678faa 0x1a663ea86988ed7))))) (q (q (q (q (w 0x982001c7c50005 0x1f1439b42618f8a 0x1bfe3d286fe8e6f 0x1b9a3b7c7a50f41) (w 0x1e9439d46e78f4a 0x1c8e3ac87228e77 0x1d52382c7590e09 0xe241c847558eb2)) (q (w 0xe460348a1c8713 0x1d6618d831d1029 0x1de609d81310015 0x238c12a827d047d) (w 0x284a13ec2490bee 0x16d23bdc2b70c0a 0x1e062c1877f893a 0x2312372c1730dc9))) (q (q (w 0x95c12a82f706de 0x269a3c1c2470bea 0x1e663e4878590a6 0x2940dc89e10379) (w 0x91c2ed47a1837a 0x1ec62fd87a58c82 0xe243e2c3690731 0xb3c4f443899442)) (q (w 0x1f3e1cd83970586 0xb0c3e9c3610731 0xe5a3eac7cf1442 0x7c449843898712) (w 0x1f6e23a80d28fb3 0x13123efc7690755 0x122c1fc47eb81da 0x26be07688a491c7)))) (q (q (q (w 0x5644b3c9670989 0xb3c161826893c3 0x27de02880d293d3 0x27fe23e8487083d) (w 0x169a509c55b0b45 0x247a355c6690d56 0x1c7c3e8491f8b16 0x5f40a180e0943b)) (q (w 0x1aaa516c0ff1457 0x1c3a355c7b30fa2 0x184a001c12d0006 0xbe2387c73b0f82) (w 0x207c3e0c14b06c6 0x28c628a84bc945f 0x28ce28a85590b45 0x284a51ac5930d6d))) (q (q (w 0x4840aa4a378a2a 0x25342d14a3981ce 0x28f62c484269477 0x1042442c6c11109) (w 0xf3c4274a3f87a6 0x290e3b983f89483 0x29162c8858b084d 0xf54523c693106d)) (q (w 0x23c03880d29493 0x29360328a029497 0x293e05480950191 0x562528c4870b51) (w 0x52445049f793ee 0x294e28e85a89143 0xefa52ac3650d75 0x1382014c4430052)))))) (q (q (q (q (q (w 0x293400544438b22 0x5240054a4d9496 0x5344e14a578286 0x29661bb86b69387) (w 0x184638687bf0c21 0x124c3c3c70d0f0d 0x1efe1ea84da8927 0x1aca52dc4e709b9)) (q (w 0x1af435b4a5d8d7a 0x29861b286b694bf 0x1a82531c26f0d49 0xddc51a4a65862a) (w 0x299e0bd81ba946b 0x6f2534c3650729 0x1762535c293052a 0x9bc34f4a6d87aa))) (q (q (w 0xbc005426f8c1e 0xc541a683808c1f 0x299e14a8a66862b 0x12fa537c48d07f1) (w 0x9cc5314a7181ce 0x29ce273889a94c7 0xbfa53ac6410bbd 0xd441c24a778296)) (q (w 0x2bc25080ce94f3 0x29f623a841694f7 0x191453fc24b0bb5 0x2a0e1b083949503) (w 0x2932542c0b70199 0x1d5c1ac4a4d83ee 0x1d5e4e184dc86b3 0xf5c543c14d09bd)))) (q (q (q (w 0x12941d884109513 0x137c2c4803d084e 0x2a2e1eb8a4109b6 0xe02546c8db0d6d) (w 0x562547c7190ebe 0x218c3564a9192e2 0xe143f486ac9527 0x153429d84268fd3)) (q (w 0x2a5e0a5881e952b 0x2a6636288470d6d 0x2a6e38d877507f1 0x1b1416888470d69) (w 0x2a7e27387be953b 0x2a8624c84a5084d 0xd023a3c11f0e8d 0x19043594aa38ace))) (q (q (w 0x2a9e4998380954b 0x2aa62b185590e75 0x2aae2b185590ef9 0x2ab628f80ed1475) (w 0x2232549ca930f4d 0x18143354aaf8296 0xb4416282689563 0x2ad61e184e29567)) (q (w 0x20fc2d34ab7823e 0xf8426f483f82b2 0x2aee28e86ec9573 0x33a55ec3cf084d) (w 0xed420c42c7858e 0x182c4828386957f 0x164426d4905863e 0x19420b4ac1879e))))) (q (q (q (q (w 0x230c1e084149587 0x105c011840e958b 0x2b261e0840e958f 0x1adc35982a90ca5) (w 0xf5c0a684e09597 0x2b3e05680ce959b 0x2b4632483790d69 0x1fa2569c0a90191)) (q (w 0x29ba56ac56706aa 0xabc53c4a6f80b6 0x34400e80ce94f3 0x2b66159838695af) (w 0xbda56dc5650b4d 0x162426d4add8486 0x9e613c822c95bf 0x2b8632085f30bb1))) (q (q (w 0xf92571c5f50f49 0x1366025846709b2 0x16f236ec1eb0db9 0x194c35a4ae5892e) (w 0x11bc02180b695cf 0x1d4084816e8087 0x211c19989c488df 0xd941c443338d8e)) (q (w 0x288455987d28713 0x25124e2c9e50656 0x290c3bd49458642 0x1f5c26049e5891e) (w 0x2ba609f81689487 0xe6254ec6411539 0x1041f34aeb86ca 0x2bb626e84df0afa)))) (q (q (q (w 0x227e2768139113d 0x1a0a577c13f05f1 0x117c26d46178c2e 0x2bce37a82ee95e3) (w 0x169257ac03f02d9 0x26a43524af790aa 0x2be618e86051353 0xd0257dc9d109bd)) (q (w 0x264257ec525064a 0x223c51149918ace 0x2bfe28e85a30f52 0x1ad21c4c6c10711) (w 0x223c4914b018d82 0x1b2c4e24b038f52 0x2c16036816e938b 0x27fa583c31d0d41))) (q (q (w 0x4fc26f47058e0a 0x2c2e248866a9613 0x27e619c89f90651 0x254e15b849112a5) (w 0x24761d1848d1239 0x1374586c46707cd 0x4d40b64b0f89be 0x2c4e31786ac9623)) (q (w 0x5ba58ac3210681 0xeb258bc169007a 0x1a921d6c6db0ed2 0x7ac4c34925924a) (w 0x2c6617285cc930f 0x2c6e0f085610b4d 0x2c763c787b90b99 0x2c7e081806d02cd)))))))) (q (q (q (q (q (q (q (w 0xbe23f5c3a30fd5 0x181442b4b2189ae 0x2c8e02d89f490af 0x1f52592c4af0d05) (w 0xe8c26247d58436 0x2ca62f285ca964f 0x182449888550d49 0x298c1c348558a42)) (q (w 0x12bc2de4a63863e 0xc344624b2b89d6 0x552462c39b072e 0x1cc4844b2d92ce) (w 0x2cbe07581549213 0xbaa36ec55f0db9 0x77c49c4b31919a 0x12bc27585b49667))) (q (q (w 0x4441db84cc966b 0x2ce625a85ba966f 0x1c040454b3b8d92 0x192c1e885d8967b) (w 0x21862748860967f 0x16da5a0c09d10bd 0xbaa5a1c57d092e 0xcf43534b4581ea)) (q (w 0x2d260ff8168968f 0x17825a5c07f02d5 0x23141794b4d8c96 0x2b265638ac8918b) (w 0x2c9425784eb0c36 0x2d3e24f85bc964b 0x2d4626e846709bd 0x21ce17588730331)))) (q (q (q (w 0x7f45a9c07902cd 0x2d5e3f386a096ab 0x168a5acc1e10b45 0x12c26e4b5b83b6) (w 0x5242714b5d89b6 0x1724424866096bf 0x2d8602d81569093 0x2861a580a10395)) (q (w 0x16da5b1c3dd09c5 0x7641c04b658946 0x4cc07d80e096cf 0x2dae2bf85b496d3) (w 0x14425b6c28d0c55 0x15e42884b6f8aee 0x2dce1ea85de96e3 0x2dd615b848f0cd1))) (q (q (w 0x34a43dc87b0d59 0x2de62568b77812e 0x2b4224cc4990d01 0xf4420b4ad18d7a) (w 0x2df60f5838096f7 0x136a5bfc5610b45 0x4140d64b8187ce 0x92412a4b838416)) (q (w 0x2e1e09f8a08970b 0x9525c4c4af0831 0x2e3611c8b8b848e 0x4ec5c7c06902d9) (w 0x2e4e1b282fc9723 0x5aa5cac13f11d1 0x2c225cbc023005a 0x1fc0b64b998082))))) (q (q (q (q (w 0x59a5cec4f71737 0x6140704b9f841a 0x2e863628888830b 0xe025d1c24705ed) (w 0x1c42084ba5863a 0x2ea61b889ea974f 0x22a25d5c29f0ca9 0xb0433d4bad857a)) (q (w 0x191635389210c8a 0xb601684cb0781 0x147c49181d71251 0x2ebe28e88588783) (w 0x1fda50dc49b1435 0x242a5d8c1f303c2 0x3dc375490b83e2 0x14cc5b74bb381d2))) (q (q (w 0x646186819096df 0x2cba5dac8db0d69 0x741274b2f83a2 0x6440e2401d804e) (w 0x64619288fc804f 0x23f624681df0b4d 0x59c0b4807b09f1 0x2ee62f88892976f)) (q (w 0x2eee15584710ca5 0xd9436389f9072d 0x98c133834693f3 0x2ef61a582f8868f) (w 0x2c525dfc4390119 0xf0c26a4b158a4a 0x2a3e54781549783 0x22ca5e1c36115b9)))) (q (q (q (w 0x4ec17d4bc5829a 0x37c0a74bc7848a 0x7541c04bc9848a 0x2f360ff83969797) (w 0x16a25e7c51d097d 0xd944764bd1891a 0x176c23483e491db 0x76c5bf4bd39126)) (q (w 0x1266323849896ff 0x2f56222828d0c51 0x13e24cbc4f7132d 0x2f5e0b4816700fe) (w 0x2882528c51b14a1 0x11842df4bd98c92 0x2f6e23a85a688c3 0x5ba5eec3651601))) (q (q (w 0x4cc44d4bdf80e6 0x2f8e3268a7e97c3 0x1a0a5f2c61d0d4d 0xbea5f3c61b0952) (w 0xcf44644be9827e 0x1334345802897d7 0x14448a40298362 0x2fbe09f88ba97db)) (q (w 0x2db2021c1c30085 0x110401641c3888a 0x111635e8888805b 0x2faa444c4ef17c1) (w 0x13dc1c84b6d8d96 0x1e0636187808723 0x2e0a5a1c4eb1685 0x17ac3bd4b83866a)))))) (q (q (q (q (q (w 0x29e60ee8a788ef7 0x2a2a13ec00504f9 0x78456a4a8b89ce 0x1f5636687d495ab) (w 0x24125f0c20b13f1 0x17ac4f24905856a 0x2ab60f28aac93cb 0x1912592c6c91649)) (q (w 0x1c08e46458bea 0x1ac13e4117822e 0x9f603e87fa823b 0x107a5f5c0db09bd) (w 0x6c25f8c5150a36 0xbb25f9c6a717aa 0x246c25e4bf58456 0x1afc3594bf78746))) (q (q (w 0x2ce63618b3897f3 0xb4e30e82d30d05 0x24ec2608bb317e1 0x122c30289249767) (w 0x2ff634b883697f7 0x2ffe25784f10b69 0x9525a3c6c1168d 0x46a600c067048a)) (q (w 0x15ca08dc009000a 0x2c122b9c7350f46 0x3ec0b447358212 0x8640b747a38266) (w 0x215c49c4b0589e6 0x1a54417485783d2 0x177a601c83d1273 0x7a44044c058c9a)))) (q (q (q (w 0x77c3fa41e98fee 0x16e20f4c1e903ae 0x15fc271446188c2 0x12a42a185ba980f) (w 0x302e1b589ca9813 0x1c3a606c24713d9 0x9ce330866904e6 0x1372387c1ed15b1)) (q (w 0xf544df4ad98286 0x2e9e1db8ba6981f 0x109a0e2c2050389 0x2962608c4ab093e) (w 0x7640ab4c138d7e 0xd545b34c15824e 0x201c274882e96cf 0x3e4081800a982f))) (q (q (w 0x2d9c44b82e89833 0xdc0dd48978602 0x142c2cc40378372 0x16662f78a6c8a17) (w 0xace24982b30e4d 0x225c60dcb95100d 0x1a544178693106e 0x17d44d38838912f)) (q (w 0x1a1c2ed88351076 0x1d7442982470d16 0x20ac44b82e50702 0x1ab431681e1106e) (w 0x225e349856706aa 0x30764178c1b106d 0x78444b892d0602 0x225e349869506aa))))) (q (q (q (q (w 0x307e18080f31259 0x308612385f10bb5 0x78444b8c1f1839 0x225e349869506aa) (w 0xbba400c6971001 0x91c5234c1d844a 0x1fc612c2571847 0x1e46124c27900e)) (q (w 0x309c41288fd0ff6 0xab43f787af0ace 0xe0418088070706 0xd5444b87f10eca) (w 0x17d452348fd83c2 0x291a612c48b1072 0x30944124c278bee 0x1ebc47e85a7184e))) (q (q (w 0x7842b388970fde 0x17c36d86fa912f 0x1cf43908a668df7 0x19a2390c6e70dc2) (w 0x145451d48fd8916 0x2bd40054a678aae 0x30a64848c258ef2 0xfc2615c6eb083d)) (q (w 0x1372616c477078a 0x2f645804c2f828a 0x30c6010825097b3 0xa2c0d84c3384ae) (w 0x1e6c2964c35851a 0x6442e452d8e1a 0x174200cc2e905d6 0x155c3be423d847a)))) (q (q (q (w 0xa5c31f42e98aba 0x1e6e46d86ba8c7f 0x30aa42ec31b1689 0x14745ac4b45873e) (w 0x42c27a84cc9857 0x7c2084c37876e 0x2d7a61cc3b7099a 0xe742624b5f87c2)) (q (w 0x30f630587269877 0x5ba582c10b1609 0x40c0b34c3f8216 0x4cc07e816a9883) (w 0x311609f816c9887 0x59a436c13710d9 0xc6439f4c478272 0x312e5f88c498626))) (q (q (w 0x1c9a626cb5d1701 0x7c41c2431f863e 0x31461a582f6989f 0xbf24e5c3771395) (w 0x1341f34c53827e 0x31563198726809b 0xe8c2cf8abb0f51 0x316607986ee98af)) (q (w 0x2a441c34c5b8602 0x1aae3b286aa9523 0x256a62ec04707cd 0x9e42e44c5f81e6) (w 0x1e1c24a42798b9a 0x1e1e0a08982892b 0x16402a86df0e85 0x13ac4d049838576))))))) (q (q (q (q (q (q (w 0x318653880029343 0x1baa631c4b10b6d 0x1a7a632c1230252 0x23a41f34c67862e) (w 0x2e960f88ba498d3 0x19aa635c51b0b51 0x114c1f84c6d885a 0xd3c39e4c6f889a)) (q (w 0xd8c1cc4c7186a6 0x101c1ff85d098e7 0x101e25a867e87ff 0x18425c3c4ed170d) (w 0x17fc33d4c759466 0x31e60398c4098ef 0x2d2a63dc10b02d5 0x13bc5cd4c7d89de))) (q (q (w 0x31a663484e29737 0x19a263fc0f70dc1 0x304a640c459089a 0x1afc35b4c138b0e) (w 0x1cdc3cf852e9907 0x107620e852e8e6f 0x19aa642cc6517e1 0xf1420f4c87856e)) (q (w 0x4a40918c65075a 0xc6411482f09913 0x3236514881a9917 0x17e630a85f90d05) (w 0x9a230ac24d0bb9 0xbe4647c35b06c2 0x112c22a86609923 0x324e054804e8897)))) (q (q (q (w 0x325629385190ef9 0x325e1a683510e71 0xeb220dc41b0839 0xeb625f84c10866) (w 0x140c39b843718d9 0x3234401441d9902 0x32363268bf898db 0xcce10c8333072d)) (q (w 0x27ea64cc32705e5 0x31b441949fb8d9e 0x31b62fb840e9067 0x211a64dc0511399) (w 0x32761cb839b0592 0x17ec11a86190ba1 0x327e1958bac8c33 0xe6c1cb835b1759))) (q (q (w 0x28845d687d29943 0x9a23e9cca10656 0x19bc5f9437986f2 0x16ec353868517f2) (w 0x2cc01381ca9947 0x23a43294027826a 0x1a9c231866f02b6 0x2f22337c5bb0b72)) (q (w 0x9a418782f7037e 0x23c0184bc9942a 0x329e18e86a4994b 0x32a618983190e79) (w 0x22e2655c62d0d71 0x22e61ba88db1286 0x32b603f84f702d5 0x328a657c0ad0191))))) (q (q (q (q (w 0x248433786bf1242 0x1afc35b837517f2 0xb0416682688cdf 0x2540bf82688583) (w 0x328e49081b1035a 0x27e2658c3510e4d 0x8c464849f98426 0xdb41344cb385e6)) (q (w 0x327c6394cb586e6 0xaf41648bc8993f 0x1aca5e4c365072a 0xfa42338cb788d2) (w 0x1af430e885a9973 0x32f62fb83e89977 0x16b420884190096 0x43c0054cbf8b06))) (q (q (w 0x330e3fe8cc181fe 0x1a0625785ff0d01 0x216a662ca210729 0x331e35f8545186a) (w 0x17d432082cd0cf5 0x32845088a209993 0x33362fb88929997 0x1b341038c9f1941)) (q (w 0x19c09a8166999f 0xe6c164835c826b 0x2eb450f435d979a 0x1b341ae833b0656) (w 0x287e27b8b908657 0x2a1d2c3a51689 0x1baa5a2c141028e 0x30825c8c0e701e2)))) (q (q (q (w 0x16ea5e6cbb913a6 0x1b3c493449d893a 0x32d43718268924f 0x9d613a822e99a3) (w 0x19ba669c42d07e1 0xca266ac545041a 0x335e65089d7057a 0x331c50a4cd98416)) (q (w 0x14ac19286a2998f 0x8040b446a39446 0x274c2ed4cdb826e 0x204c076880693a7) (w 0x9a406f830e81db 0x210c1188cdd8016 0x90c122894305e6 0x20f445c82f905ee))) (q (q (w 0x2082670c82119bf 0x70c0184ce390d6 0x25443344ce58ba2 0x93c13f88da99cf) (w 0x91c5fe4ce985ee 0x8dc1798ce919d7 0x2ff2676c77900e6 0x33b66768cef91d2)) (q (w 0x2084071883d01da 0x3386071869519c2 0x33c625183b50821 0x1cda5e1cbc3064d) (w 0x147c4a64cf38866 0x22439246dd8dba 0x2792294c529074e 0x2ff2392c3a300b6)))))) (q (q (q (q (q (w 0x1fec39288250bee 0x21ac16082cb1072 0x1a3412a824f106a 0xf41b788db0462) (w 0x2c12282fb05ee 0x41407f810f100e 0x21ae34a883d19be 0x1de44f2c8b30015)) (q (w 0x33b6676810901f6 0x20ec674852b1935 0xdd446d832f0462 0x47c5fe824705ee) (w 0x2e8c5fe432f99de 0xbcc11888db1937 0xcbe40981e3065e 0x4544dc83771935))) (q (q (w 0x26e626784bb01b6 0x33b4403832f19de 0x338434a883d10d6 0x1409d8114865f) (w 0x1a5466f411581b6 0x9144f688c090d7 0x210c43580ff0016 0x21ae1978823066a)) (q (w 0x2c18780df1965 0xbdc121824504d2 0xbcc1188237191e 0x26c43c887e51292) (w 0x2526344883b0a56 0x2c08489b91181 0x252425d80db022a 0x230208ac8231026)))) (q (q (q (w 0x21ac41181151176 0x72208acce1065e 0x45441041c99776 0xadc13e8256822b) (w 0x2ea4134432f855a 0x25260f98bd090d7 0x109a4d8c0ff1301 0x78c4b649b98b0a)) (q (w 0x2ea6403881301da 0x293a5e8c58d084d 0x24c44124a4f80c6 0x204c28f8ba89967) (w 0x289615b8a249753 0xe4a5c2c5f71709 0x250c1794cdf841e 0x1b841744ce1820a))) (q (q (w 0x33d63b287d099db 0x2e12448c8911275 0xb2c5274b8580d6 0x30f63048c3c949f) (w 0x33de29a8543084d 0x12f630287d70979 0x30523ebccf50709 0x4c2604c158e3e)) (q (w 0x2a6e54d815699f3 0x335a67dc2a91241 0x192c5fc4cd78426 0x15e42c1842699fb) (w 0x2f462ca8bd099ff 0x2302680c13711d1 0x1de40b64d038d86 0x1fc10689091a0b))))) (q (q (q (q (w 0x20942cd886f1213 0x1e443f28ca690df 0xbaa3c8ca230a56 0x21bc40380f30602) (w 0x1bd43db85c90746 0xc744d387e70fc2 0x4543c888130c0a 0x340c683c8390c0a)) (q (w 0xfa2681c83b106a 0x342620a841908be 0x2ff2632cc65083d 0x1cc5c64d0b8be2) (w 0x2e36685877917fa 0xfdc1a58a0d0eed 0x77415b848f05f2 0xf0c02880790ff6))) (q (q (w 0x1a5c41b8bb91716 0x342c5c68a15046a 0x20e408a831d104a 0x28363618a29103e) (w 0xab43998c970705 0x89400b8259045e 0x1d9439482ef0336 0x7543c987490c16)) (q (w 0x3d4511852b0f22 0x1fc2fe886f1026 0x28a440f8a0d07d6 0x20e408a831d0b82) (w 0x192c1f2460b8d86 0x2ee461083e58096 0x1aea3c8c4cf17fa 0x28360e5886f9776)))) (q (q (q (w 0x91c61086af05f9 0x15ca3c8c79117fa 0x268c26a81d91902 0xf0c19788510f9a) (w 0x2ee412387450e96 0xc7408f8bfd05d6 0x1464293830101e6 0x33bc2fe811511ee)) (q (w 0x20e430588070f22 0x166c34a883d0d86 0x109a197c83b1a06 0x7644be460b8946) (w 0x32d417c4745824e 0x1e463c18bfc8e97 0x251c403877900e6 0xb7c25d8690971b))) (q (q (w 0x28644124691822a 0x2aec028807f0ee2 0x186411a839d04b2 0x1ec450a8837059a) (w 0x201c3488b8d0bf6 0x1b6441886d5128e 0xcbc1be81151076 0x18662b08988865f)) (q (w 0x254a348c56116b1 0x274400547b183e6 0x1b7607a86dc92a7 0xbda50cc8cd10b9) (w 0x2e2c1198abb91b6 0x2e36112895e96b3 0x1c9a640c5f11715 0xc944e74d038c6a))))))))) (q (q (q (q (q (q (q (q (w 0x12f61d184bc939f 0x2ff2172c2e50b95 0x208c34a883d181a 0x16a2197c32f1a17) (w 0x24a2686c1ef0922 0x343e491851f03ca 0x20d411c8c8117f9 0x1de403987911a0e)) (q (w 0x1a5441e88311076 0x341e6778823100e 0x207a371c3710dc5 0x186630c8d11826e) (w 0x1862689c6e1192d 0x20ec28e8115063a 0x262e28e898a8c33 0x23044c5888d103d))) (q (q (w 0x208c4038d070c32 0x2a4230cc1151076 0x262e0f6805b056e 0xdcc17f4a918ff6) (w 0x55462c87169a0f 0x272e4e5881e9a2b 0x23044e583010e89 0x20ec18e832f1062)) (q (w 0x454411861901e6 0x4544118619128e 0x336440946199076 0x26aa3a2c807135a) (w 0x335c65088130622 0x1d1441d49ab9076 0x1d1608a832f0c32 0x2ff24e5c4a90b7d)))) (q (q (q (w 0x161c35c8ca18c82 0x16c4e64d1786d6 0x86c40987fb0a56 0x49c47681cf0426) (w 0x3cc4608d17103e 0x346616b8c729a2f 0x54c5fb8c8907ed 0x29bc0448085114e)) (q (w 0x66c0cc805b091a 0x80c40987fb064a 0x1c7c68c81cf03f2 0x1e3c3ba87930e52) (w 0x3cc25f888f0f52 0x45468b88310a3a 0x27341f685a0810b 0x49c2b081db1096))) (q (q (w 0x21443d48085103e 0x147425f8789111e 0x4540798d171062 0x1a0465088c0810b) (w 0x155454643ed85ae 0x2f412c85a10506 0x1294341468180a2 0x7341458bd1114f)) (q (w 0x1a040a9811f142a 0x5c41ca8349016a 0xc944788199117a 0x7e410188130ff6) (w 0xb7c1b58d19039e 0x12643c987290e3e 0x223c3d48695107a 0x20c428e80f3097e))))) (q (q (q (q (w 0x17fc16b883b07da 0xf0c0288a7c816b 0x76c42589cd0b42 0x2d440f81270ac2) (w 0x1e2444788510f52 0x20c427d851d097e 0x21441285ff07da 0x20ec19784cf0976)) (q (w 0x1d1407981510c32 0x302c4604085822a 0x2e2a05ac619065e 0x2ff417785f7044a) (w 0x1bd4028805b104a 0x14ac1928793139a 0x86c40987fb1446 0x49c4d581cf0426))) (q (q (w 0x20ec19780b5103e 0x4543a280f30c32 0xb541018c72816b 0x2dfc686881f0ff6) (w 0x147425f888f0f52 0x21441c80b51062 0x45430c874501e6 0x552042c83b065e)) (q (w 0x316c38b40b583b2 0x736093897c82e3 0xe6a197c3291939 0xcba1cdc20b0652) (w 0xaf41cc432f8416 0xcbe105832f06d2 0x21441886bf1181 0x222c123860087db)))) (q (q (q (w 0x4dc34a883d0d7a 0xf2c5d944998b82 0x223c4888c2d12aa 0x122c58d87a90f56) (w 0x20f444386bd1072 0x45424c881f0d2a 0x20941d180850d36 0x301416e449987da)) (q (w 0x2e2c3ca82330786 0x30cc0e782090ac2 0x1de4614881f00e6 0x91c08f8131026e) (w 0x261c4098bfd11d2 0x1b0435e88390916 0x126434a883d110e 0x12ec1f6859b09f2))) (q (q (w 0x21434d8115099e 0xbf216ec825100e 0x30845e684998552 0x1aa44604619848e) (w 0x2ee41f288e88d03 0x1a5c41b83e59842 0x1a06340883d0e8b 0xb7616e8835099e)) (q (w 0x1302425c4910cd1 0x223c17683ad0036 0x91c5ac401b918e 0x1fc3bc8bfd0bee) (w 0x1a54677883d075b 0x7cc15b8384917b 0x428d89189357 0x223c00d84c1097e)))))) (q (q (q (q (q (w 0x201c45e82dc8037 0x1dce3b9866085bb 0x22f616582bf04d1 0x12440f988831355) (w 0x1b342af88309233 0x273634d8823110e 0xfd4241805918c9 0x13043c7877507e2)) (q (w 0x5e21d2c123074a 0x1bac06c82eb0626 0x223c39184c10752 0x65438b8bf1118e) (w 0x5445d4815512da 0x3660f8830101e6 0x1ea45fa8a5119d9 0x5e63c9888f0dea))) (q (q (w 0x130425f83a91909 0x45426980d88753 0x273416e85570aba 0x36604283ed0ac2) (w 0x1c9c269c2b10cd5 0xbac4af83130b8e 0x130407983011916 0x1674463888f0f9a)) (q (w 0x25b438b871b0a36 0x3cc06c812902aa 0x155c2ae81150602 0x20e44e682dd03e2) (w 0xfb42af883d0d7a 0x18b44bb40d9810a 0x16743e6827314fb 0x5544b6871b0a36)))) (q (q (q (w 0xc042aa80f30d36 0x7c42ab855d022a 0x158440f89cd05ba 0x157c41e86bd1072) (w 0x2d6606c808507da 0x12fc008896b0f25 0x9cc174859d0dc2 0x1ea43e4815914a2)) (q (w 0x21434d801b0e2e 0x155c2ae811501e6 0x13441d289770c5a 0x3645ac81230252) (w 0x207c41e86bd1072 0x157c2ae855703e2 0x273418083ed0ac2 0xb7407980850aaa))) (q (q (w 0x32142d14011822a 0x223c37a87a917ea 0xc0407983a90f26 0x1af4460401b83e2) (w 0x209206cc0851072 0xe8c1e1847518da 0x130426a85a7073a 0x1c7c44788510f66)) (q (w 0x5545fe87170e2a 0x544267859b09f6 0x134c39e42738976 0x130437383130b8e) (w 0x322c5fa82eb12be 0x1eb437a888f0f9a 0x11f42d387b30f52 0x7c418080f30036))))) (q (q (q (q (w 0x9cc00dc1290246 0x3cc18081f101b2 0xb741f68011022a 0x1a6c34a88868023) (w 0x46042801101b3 0x1c545dc88511781 0xc040f8815517fa 0x1a1441a42dd81e6)) (q (w 0x46042801105d3 0x20f4474856f1a21 0x155434b866f106e 0x3d4409820d0a8a) (w 0x20c44038085022a 0x1cc3c1883c874b 0x23a440f87790ade 0xfb634b88371a02))) (q (q (w 0x75440985450cdd 0x1a5441e8a29103e 0x13462aa8085039e 0x2dc447480df0315) (w 0x125c25184270ca6 0x144c41288710b6a 0x28a426084bf0746 0x1adc1b7837517f2)) (q (w 0x134e403883119aa 0x91c17a8b9d0c01 0x5b227dc259049e 0x1de406986a70b5e) (w 0x8cc1418285050e 0x1fec10b807909f6 0x1d941c182ad056e 0x204c18d84d30f26)))) (q (q (q (w 0x1adc1a588db19aa 0x20e42688695107a 0x44042811507da 0x20c42aa85c1100e) (w 0x33a43534283874a 0x23a4332815f0c06 0x18b42dd85b908ea 0x150421343a597f2)) (q (w 0x192c1d283ed8a66 0x2fe434b8ceb106e 0x13462318426874b 0x27642dc85bd0a66) (w 0x13ee418882510e2 0xcac1c489c9103d 0xa0c40388230432 0x20f2141c0851062))) (q (q (w 0x15842af881f14b2 0xa0e00885550506 0x204c0428cd51181 0x201c418811501ea) (w 0x30cc33885de8657 0x17d4322877909b2 0x2d043bc455f91d2 0x8342a28cc70262)) (q (w 0x161c2c18579084e 0x3d4409832b1182 0x201c042811501c6 0xac44da432b9062) (w 0x13541d2860708ae 0x89441c81bd0372 0x2a9439788510f9a 0x1e243c788d51486))))))) (q (q (q (q (q (q (w 0xe8c2608bfd0f26 0x7541a58bf909f6 0x304c40f8cd51026 0x4435b88db04d6) (w 0x20c419588c1010a 0x134a1d2c8070506 0x1e84396888f1942 0xe9410b87fb0a52)) (q (w 0x236c18d81d504d6 0x2fe435b88130696 0x207c008811519aa 0xcac46080851826) (w 0xe9641888070506 0x20c4412887113b1 0x134e039877888af 0x180c35388e919d2))) (q (q (w 0x2ff446a8a43044a 0x2e2a27dc3a319d6 0x23541128bfd0bee 0x17dc08d83e88a53) (w 0x32fc20c8411195a 0x128c1068529073a 0x2094438845700fe 0x15e4213854109f6)) (q (w 0x133c25d83a50b06 0x44042811505be 0x201c418832b1182 0x8641c488c08657) (w 0x201c042832b1046 0xac4331432b9062 0xcac08f8cee874b 0x30a41d684f88657)))) (q (q (q (w 0x166c26784bb0262 0x13ee5fe88e908af 0x2eca294c2b71615 0xf143d483a3111e) (w 0x1e542d388250796 0x1e0c41c8491075a 0x2ff447481cf02ba 0x45427d82090ff6)) (q (w 0x7ac49444fb9182 0x13ec40989230a3e 0xa0c4038d0b022a 0x47c5eb44fb8656) (w 0x12ec267859b01c6 0x191c63b88248adf 0x144c29d8427123a 0x32ec30e82cd1192))) (q (q (w 0xb8c44a45af868a 0x20e448c82b70922 0x325c07a88130b5e 0x4ac3708a1504d6) (w 0x8240fa87fb103e 0x3dc409856f039e 0x21408a80e901ea 0x4ae460811f0022)) (q (w 0x30a427c811d17f9 0x204c63c80f90016 0x2f5c446881f0782 0x45416f84cf0976) (w 0x230408f859b0b82 0x18746648bfc823b 0x4404284f9942a 0x216a2b7c8c1023e))))) (q (q (q (q (w 0x12fc33585130c06 0x1ea43d6888f0f9a 0x1fec15b84910b4e 0x207c1e088130412) (w 0x4740e78839111a 0x454460812b0ade 0x47608f8011010a 0x124441c84f91181)) (q (w 0x1fec44787a90b42 0x73c10a89230a3e 0x4ae66c8ccb1026 0xd760ff8c9f06b9) (w 0x47c08e812b1045 0x454141832b09f6 0x4764038011010a 0xba2095cc131181))) (q (q (w 0x21208ec085023a 0x33ca095c8310256 0x3332141c5690ada 0xa0c26a8bfd0786) (w 0x214426083a3104a 0x25b438b8715111e 0x207c09381d902aa 0x21434d81950256)) (q (w 0x45408e830101e6 0x49c4658b2e8507 0x204c18d812b103e 0x47418080f30506) (w 0x32d417f412b822a 0xcae0f882728507 0x216c30d801b1071 0x2f442a6832b023e)))) (q (q (q (w 0x1a5441e8a590aaa 0xc040798011010a 0x6e0958115023a 0x20f452c85551a1d) (w 0x4400d88130dba 0x6e08e812b022a 0x207c093856104e5 0x3cc09581f10036)) (q (w 0xba408a811d0602 0x158416e401b810a 0x19345fe412b824e 0xd945e486b51442) (w 0x5442678695107a 0x6c41187d3023a 0xe52008c0850022 0xb5c30e8085991e))) (q (q (w 0xb765e487d2823b 0x2d2195c4830e6d 0x25442d340b5824e 0x11b435b43c18cc2) (w 0x187442344f98d6a 0x15be058826889f7 0x1c9a2d0c0751881 0x13ec33d45af8c6e)) (q (w 0x111654e8641088a 0x1584447849110fd 0x207c491851f0ff6 0xd7440981cf042a) (w 0x20e4403832f0712 0x20c2197c5e3088a 0x20f419783890432 0x4434d8695110e)))))) (q (q (q (q (q (w 0x20e2197c837100e 0x22c21aec8350bd6 0x2eb412b432f865e 0x11163268b008713) (w 0x21a14fc29f0ca5 0xcba043c19b0112 0x174441a40898d2e 0x13ee4e985dc865f)) (q (w 0x133c34a82dd1079 0xbda044c08902a2 0x211c22242dd991e 0x2244608a210676) (w 0x22634b80d9106e 0x208a06cc4af0bf1 0x61c28840898112 0xd143248bb4888b))) (q (q (w 0x78c40845c79242 0xde61b883788bf3 0x340a300ccb50395 0x180c33346418c6e) (w 0x193627c8ae68c93 0x248413486250d4d 0x19961258d068c4b 0x3152337c2b11951)) (q (w 0x4dc50646718c62 0x25c223467b86ee 0x18841d9854d094e 0x188660988308767) (w 0x1b760f98883070d 0x138a396c4eb181d 0x13a44cd47a18b12 0x216e3638c0a90a3)))) (q (q (q (w 0x310a438c6c917cd 0x1b2406c487f89d2 0x21ae4a1886a81b3 0x23b244ac213124d) (w 0x159c59948cb8d8a 0x171e35e85c691ab 0xcca476c3011749 0x2401343338d8e)) (q (w 0x476365811c804f 0x293a06cc0d91649 0x1094013491983ee 0x231c2e2895e804f) (w 0x171638b888f0982 0x24760f6805b02b1 0x48c09481790751 0xac433341798aba))) (q (q (w 0x146c2ce87cd0e4e 0x5e40aa896d0e36 0x15542ae89770c5a 0xc640f88a670602) (w 0x9cc41a43a98626 0xc0409581270ac2 0x5e468a412b83e2 0x23020bcc1f10602)) (q (w 0x1302491cbfd15c6 0x5e444783a90b86 0x47c0aa82730e2e 0x20f441b82471116) (w 0x248c41c86950bca 0x2240f8801b0602 0x207a0bcc685106a 0x22441881790256))))) (q (q (q (q (w 0x15ec4dc412b900e 0x9ce31088c082f3 0x9cc40f85c50169 0x4ac2cd8685106a) (w 0x22400d88210602 0x1fc3c8412b900e 0x29d2139c8c10256 0x23a41238aa509b2)) (q (w 0x9cc41285e7106e 0x22400d85e30d7a 0xeb447442739182 0x17942f58837104a) (w 0x6c09582731072 0x6e17488c10112 0x3342095c5eb05d1 0x109a139ccb51402))) (q (q (w 0x286a1d4c4a3092e 0x5522cac5950c96 0x1a2400d45c583c6 0x5bc01684108037) (w 0x7ac0f887fc805b 0x1e4631b87e88c43 0x3cc403807f0f05 0x208441288c10036)) (q (w 0x239c41b492397fa 0x20d45eb85e50412 0x12ec2678685075a 0x178c044837d01c6) (w 0x1fc07a88130022 0x20e400d80f3100e 0x209449188c11042 0xac439f40898d12)))) (q (q (q (w 0x57422b43ad856a 0x201c41888e90f06 0x20d42f3883701e6 0x3d440988c10d0a) (w 0x22c404480110036 0x4ae095883882bb 0x226008808902ba 0x157c61986770b75)) (q (w 0x191447482470ef2 0x5763648545041a 0x57441b85e705d1 0x8344cb88250bc6) (w 0x22407a88130022 0x6c079880701c6 0x8344cb88250256 0x3d40798813100e))) (q (q (w 0x4400d80e31042 0x2aea00dc6890112 0xc4c00c4089848e 0x6c388401984ba) (w 0x31c43c8873c82bb 0x97633783130632 0x324a22bcce70b4d 0x9341ec814700ca)) (q (w 0x13e61b284f8828f 0xe122afc02b0999 0x31c4322c3810cde 0x23c08881b08cdf) (w 0x70460880ca8f07 0xa1c11f41c18302 0xd623c8c2511866 0x151c213435984c2)))))))) (q (q (q (q (q (q (q (w 0xa6c13445378a6e 0x151e25184188537 0x2f4a473c30112f9 0xd544964923848e) (w 0x24a615a8c70924f 0x70604781fb0381 0x24a61c08929070d 0x17324a8c43b077d)) (q (w 0x96c65445cd8026 0x1062337c66f1252 0x40400549298962 0xbc4136838692bf) (w 0x81459d426d8632 0x25b61088b3a92d7 0x1be24cbc3011045 0x313a1e5c0550796))) (q (q (w 0x4a41e546f998e2 0xf2e15a8c968253 0x23224dcc8eb084d 0x108c2cb49c98b8e) (w 0x7dc65145978842 0x274e09888e8939b 0x8ba268c43b09a1 0x3ac4be422f802e)) (q (w 0x1fec02d882493b3 0xcec4238bd89403 0x290e2bc8aa49437 0x33f2089c0db0225) (w 0x148c2d44a4f8b06 0x1ec20c45238902 0xd5c356407b89ea 0x299e3bc816a86af)))) (q (q (q (w 0x1fd4404813716a9 0xfc400983ae94eb 0x126c5bd43af87ee 0x3bc07286ea953b) (w 0x25e411585cc9577 0x2b9e3d78bda8b9b 0xe261c4835b05ed 0x318a580c31b1795)) (q (w 0x19c0054b0b8422 0x2cbe3658822964b 0x2cce15d86f70e81 0x1fd60f581f30fe9) (w 0x338415f8877049d 0x1e4104808f046e 0x2cee1b28ba090ef 0x2a9a552c6c31549))) (q (q (w 0x15fc54f4b59863a 0x2dfe02682fc96f7 0x136a03ac07518f5 0xd545ac4b8b89ca) (w 0x3cc0aa4b5983b2 0x2e862b285a4973b 0x2b2a5d2c1f30b4d 0x67c0c54ba98d7e)) (q (w 0xc2e0df80df0616 0xa34143819d0061 0xfec201800b04ca 0x1a1426d8b5d0c52) (w 0x37c0df830b0d4e 0x13720cecb6f09ba 0x6c4178b6f037e 0x6fe29985b90e22))))) (q (q (q (q (w 0xf9a146ccf50ccd 0x2a04134440396ba 0x19d426d8b5d07ce 0x61c0cf86a70c3a) (w 0x16d42dc842516de 0x19dc1ca41878a66 0xc2c0c586a706b6 0x16d45b784dd01be)) (q (w 0x14cc2dc8213037e 0x1a1431484b5043a 0xc2c0c586a704ca 0x16e421184dd01be) (w 0x2dbc0df85330b6a 0x8440c384b8833f 0x16e42118425033e 0x6c41785330b6a))) (q (q (w 0x12bc0ce882e830f 0x16d42dc8423030e 0x20ba0c3c01b0a66 0x1c4400d81871336) (w 0x2174466895a830f 0x288418588d8833b 0x37c634419f8716 0x2f1431482650316)) (q (w 0x67c353811d0d0a 0x187419d86a6833f 0xcee36687d2837f 0xcec1038213033d) (w 0x2dbc2bb818709d6 0x14cc21184250d9a 0xe2c56e8a20833f 0x19d60ae882e8717)))) (q (q (q (w 0x20ba33bc57914c1 0x136a0cfc15d033e 0x514648485d879e 0x3841ad818e91b3) (w 0x20f25b7c14505f2 0x23a44e38bb3948e 0xe541878bac976b 0x8cc00e828e9783)) (q (w 0xe8c4fa401d8016 0x20d43fd8839104a 0x1dc0a9871b0eea 0x93c2f180510016) (w 0x1f5408e82870f22 0x335c40587d3039e 0xbd400e86850d9a 0x1f4c5e08c8f071a))) (q (q (w 0x1b3466b8b6f031a 0x53408f819f199e 0x1a2408b838b176a 0x12ec3668cd70fa6) (w 0x11a433f401d8e22 0x7600e8806822f 0x19d208ec01b105d 0x3740c9401d803a)) (q (w 0x13ac42e40dd835e 0x15f4572418d8afa 0x86419d419f89d6 0x15f45a7401d803a) (w 0xe2e2bb81868677 0x3c40ac80130989 0x1ea444787b30e3e 0xe3629c89568027)))))) (q (q (q (q (q (w 0x124a33fc57f1905 0x382344c2af0562 0xc6c44b46cd828a 0x1f4e18e88968f23) (w 0xe5a3eac48d1229 0x36c0a743978652 0x3004039800a829f 0x202e4e9824704aa)) (q (w 0x16f242ec0731649 0x10cc66949d389da 0x181432e83ae8867 0x19762bf8bf8875f) (w 0x4fc4288b0d09bd 0xf1c1f849f589d2 0x2c362a18b6495cb 0x138a592c0e918fd))) (q (q (w 0x117c1f34b4f87ce 0x2dbe2b2859e96cb 0x274e363857f13a5 0x31c23ebc7d711f9) (w 0x147462b48fd9552 0x231c5fa4bb58916 0x2f2621e85b89783 0x15dc5e5c5310b71)) (q (w 0x2f460a5888a979b 0xe1a5e9c34b05fd 0x9ca5ecc2b703da 0x19944904bdb8296) (w 0x3c437346658d4e 0xa9432a40e781ce 0x29525f3c5dd0bb2 0x1a7a52ac6610c5a)))) (q (q (q (w 0x214c4ad85cf05ce 0xb9e1d1888f0f6a 0x9a2e7c2470bc1 0x2d72013c5850402) (w 0x86443e45858aee 0x21f6122824e8d3f 0x2a0c3c6bf030d 0x2e7a5fbc0fb0212)) (q (w 0x3cc0e64b9f820a 0x120429085a8839b 0xbe017855e9803 0x119606984650191) (w 0x13722afc2c30651 0x11dc3ca4c058b16 0x1f9c653455d8aba 0x14e42134c0b8c0a))) (q (q (w 0xf6c4de4c0f8a92 0x30862bb84dc937b 0x6a24e5c53d1395 0x64a614c0db01be) (w 0x26540d84c2d8a1a 0x79c1c349958356 0x11e41954c338642 0x2ca457987ba8657)) (q (w 0x187c45347bb8c0a 0x1084212855095e7 0x108c2a18b408aa3 0xaae15580b69653) (w 0xc845a0c355120d 0x2b2a62ac52b1887 0x15fc26d83cf07aa 0x24360ec890c98af))))) (q (q (q (q (w 0x1e32631c14b13dd 0xf845434c658a3a 0x31b62f285c898d3 0xa7c1ca4c738c0a) (w 0x1f141cd429f8d6a 0x157c3e7439b8416 0x11fc2cf455f93ae 0x100e2018ade8b3f)) (q (w 0xaaa3e2c14b09c5 0x15437042ab88e2 0x1a2c1df447180b2 0x133421d840b077f) (w 0x10ee277899a8817 0x1aea34ec8530d39 0x540ac41c98392 0x1ab24ebc0570186))) (q (q (w 0xd9a63bc56706aa 0x2af42704c798272 0x17bc15285dc98f7 0xa96327865507aa) (w 0x2ea2327c60f0829 0x2742234ba98afe 0x2972641c3b518ff 0xf3252ec6470b1e)) (q (w 0xf361f883f9006a 0xbea1fcc1f717b5 0x1b3c2034bdb828a 0x10426f42db85b6) (w 0x2d6e2b38b5a880f 0x252a5b0c1ef16c1 0xb0e16189e90652 0xc7a228c4510e4d)))) (q (q (q (w 0xc54627838706a2 0x2adc1fa431f83e2 0x252e10885b687eb 0x1e6a642c47715b5) (w 0x270c53948af915e 0x40c5944c89876e 0x2f5a64ec20d000e 0x223c4ad4bd783fe)) (q (w 0x22241ea864e993f 0x9fc14d464f89de 0x7ac58a427f8612 0xeec04984468537) (w 0x4840928d12962b 0x48409286e09943 0x32b61ec86149947 0x92e125849914fd))) (q (q (w 0x202224cc3e10c29 0xf2c1c0461583b2 0x206a53fc471070e 0x20aa65dc7f903ba) (w 0xf7c5a6411d823a 0x13d403a424d849a 0xec4252841880eb 0xa4c217872687bf)) (q (w 0x29941c383810d4a 0x84459c442f94c6 0x14c429e84269673 0x13e636084f8969b) (w 0x61a631c58118c5 0x7fc09a41878af2 0x15e62a2896c826b 0x2bc24b6c21913a5))))))) (q (q (q (q (q (q (w 0x153431249d38b1e 0x2bc60038b288c4b 0x1572139c1f704e5 0x83c16143c5878a) (w 0x21e0e980868587 0xeba0e9c6890565 0xc0443442b38cb6 0x157607988dc875f)) (q (w 0x2da32dc1011155 0xa7606980cb053a 0x70e0e18c351329 0x109a344c6c31485) (w 0x140c35048698302 0x290e2bf84da91bb 0x111a594c48118d5 0x1e6a61ac09f0c3e))) (q (q (w 0x31ae13282670ca6 0x260048145169d 0xbca433c32510cd 0x15fc5ae4b4f8212) (w 0x16045e489da997f 0xb1e25a82c693b7 0x72c23982a90ca1 0x712154c14907ba)) (q (w 0x15f42db41c582fa 0x157438b43dd893e 0x19462bd8bca88e7 0x110620784411591) (w 0x2af2564c53f166d 0x14d42884bc9961a 0x6040e44bcb8302 0x4f42778b8e8393)))) (q (q (q (w 0x13b40998a08971f 0x14642938494998f 0xe261238388892b 0x77e24881df0b51) (w 0x30ca5ffc6c317fd 0x8544814c33856e 0x1f7e38687de9207 0x294a561c3d91585)) (q (w 0xeec2664cc983e2 0x39e07384be8777 0x244e23b83c71225 0x202a4bfc09512fd) (w 0x8f2405c5f1046a 0xa041ff80810046 0x202c1288c810596 0x17c40258089046a))) (q (q (w 0x19da011c2471772 0x4945c840898d8e 0x1df4238815902ae 0x2ca46428a39083e) (w 0x164c52d43ff946e 0x13bc63c46778296 0xffe0ed83fe9017 0x2b2a5c8c53f1295)) (q (w 0x13ac5e44c81884a 0x31762358c5c9793 0x208224ec5830939 0x1a344104327864e) (w 0xcde19b88208d1b 0x20b25e6c4e51799 0x1b24470482d8a3e 0xca41618cae91c3))))) (q (q (q (q (w 0x32be112828e8587 0x332e256861b088d 0x9ec0cb8015177d 0x65e04780cc802b) (w 0x105213dc58f1479 0x2ae40054a3d9912 0x322629e83ba977f 0x21e255cc13d1571)) (q (w 0x1a45884ccf8a3a 0x4be097800a80d3 0x257a588c5891901 0x159c51d4cd18222) (w 0x15ee2bd8bca99a7 0x303a0a1c14314b5 0x50c0058b371582 0x22da0a1c4e71142))) (q (q (w 0x16e2450c58911d6 0x1372560c2130a7e 0x14f44554bcb8b12 0x1e8c5c7800a9157) (w 0x2c5c005446f88de 0x2f5c09a812e962f 0x11ba097c2f3046e 0x4cc63e413589de)) (q (w 0x4fc5cd446f81f6 0x2e6e2bf8a8c971f 0x2f5e2f983d5158d 0x2af2168c2d115e5) (w 0x13ac0a289c11842 0x22ae27888aa95e7 0x107a347c68f1041 0x8ec5a7455b8ab6)))) (q (q (q (w 0x1474292880c8477 0xd9436288b498fb 0x335e55e84e299ab 0x2132146c28d070d) (w 0x1de417c4cd98626 0xc044b98c4e99cf 0x33b6554866e92e7 0x33be2d38c9f0f51)) (q (w 0x562679c4ab0b7d 0x155c42c496992d2 0x33f647a89a68aaf 0x279a680c31d1661) (w 0x270c5df436186c2 0x159c441890e93cf 0x2efe23a8ac69107 0x249a616cc2d0351))) (q (q (w 0xf6c2ef492783b2 0x303c1dd46438c86 0xadc36e43bb884e 0x177c26884168dbb) (w 0x181435144d1882a 0x1a8e44889488bbf 0xb9a320c3190c81 0x110a173c5eb0c0a)) (q (w 0x27c458b44438272 0x23bc08283350f46 0xf442ca48918416 0x220e0f088828b2b) (w 0x25722a6c54d10bd 0xea456348ef83d6 0xf402484d092bb 0x2b1e1088cf289a3)))))) (q (q (q (q (q (w 0x2b1c4ef833b084d 0x12ac4a5433b8422 0x11e422583f09297 0x12e258bc7c90ee2) (w 0x12e643481ab011e 0x313a434c63510f5 0x2a4c2d14cf38eca 0x11dc31e887a9527)) (q (w 0x341e189892c9a07 0x342e0ab80e508e1 0x343e07987171239 0x3132688c47102ad) (w 0x154a26dc4db196e 0x10842da85bd041a 0x179457c4cb7884a 0xc943a4886695f3))) (q (q (w 0xe7463647498a56 0x2b1e2a18ac690cf 0x344e0fb8137163d 0x8f22a5c54b166d) (w 0xcd4410423d8502 0x2f3e4478bce866b 0x11725a4c1391691 0x139c32d445d878e)) (q (w 0xaac064465b8a92 0x139c59b89c29a2b 0xf3c2214d1794b6 0x2dce2f98b728887) (w 0x2d924aec72d12b9 0x2544bd80c90082 0x2374217404198ba 0x238625488e0885f)))) (q (q (q (w 0x20824bcc47112f1 0x16242014105820a 0x145c1a04403884a 0x13cc0858c888683) (w 0x6fe36581be92f7 0x34660f180eb04d9 0xd624e9c9d312d9 0x17141588307036a)) (q (w 0x1d9448289a50702 0x78c39481990e3e 0x1ca40cd4d1b8642 0x208268ec52b16ae) (w 0x8c4410433f867e 0x210642088208463 0x2082086c10d1041 0x210c41042f385e6))) (q (q (w 0x46616f81189087 0x2082087c10f1041 0x3ec41040ff81fe 0x426084882081f7) (w 0x208211bc2371041 0xb7c11f432d865a 0xd0e1a18820847f 0x20824a1c9431041)) (q (w 0xb7c1a449f193e2 0x28b651688208693 0x2082462c8c51041 0xb7c1a34b6996d2) (w 0x2e0e5c18820868f 0x20823d1c7a31041 0xb7c08d47358e6a 0xcce19988208237))))) (q (q (q (q (w 0x20825e1cbc31041 0x21ac4104cc39986 0x326664c882090d7 0x20824d8c9b11041) (w 0x22e441049fb93f6 0x338667088209173 0x44a43bc8771041 0x2e7c410411385be)) (q (w 0x265616f8994973f 0x70a660ccc11041 0x2d3c41041c385be 0x4be097882085bf) (w 0x208209ac1351041 0x8ec4104b4f97ee 0x11be23788208477 0xe5a410c8911041))) (q (q (w 0x12c49143979422 0x22462f886191772 0x2a72491c1031949 0x1442508c07d0bee) (w 0x290a0c4c5310312 0x315a521c4eb07aa 0x1a1c35f811d09d6 0x3ac3474bf79076)) (q (w 0x315e06580830336 0x11ac41b88670821 0x20d441c8c571422 0xc0434748679026) (w 0x1edc43387fb1866 0x1f9c3f087650e52 0x16dc2898b4d0d4a 0x20e441a860509e2)))) (q (q (q (w 0x208c40981e30642 0x1f2453e866290cf 0x204c19086050f0a 0x109a53ec823056e) (w 0xf441ec800b0312 0x106420b8837076e 0x87453e85e30bca 0x22ac67f84f10ff6)) (q (w 0x265c5e98b008313 0xedc005868f01be 0x106456182470a22 0x28442fb8b4d084e) (w 0x33fc27887850eba 0x208c19088351156 0x1d5c5fe882e87a3 0x13c45a684cd076e))) (q (q (w 0x181447c8c6c87b3 0xf3c65c48f98642 0x133420885b107a6 0x20dc1ec88f9073a) (w 0x624102881f07a2 0x20e4278880710ce 0x1a2c41a88ab19fe 0x6265fb88231026)) (q (w 0x282a1e8c0b904f9 0x1f241c186630696 0xc8430287850eba 0x208c15b881303c6) (w 0xe0c1a58ba287a7 0x24cc15b81e30642 0x1fec1e985e5106e 0x18144558cff07a2)))))))))) (q (q (q (q (q (q (w 0x208c4098321106a 0x265c316828c87a3 0x179434788370bb2 0xadc1e9840907f6) (w 0x12c45a687fb099a 0xf440c48475092e 0x201c409832103c6 0x18144558cff09e2)) (q (w 0x2fdc41c868b106a 0x265c49a41899046 0x208c15b81ed0c0a 0x14fc58587fb0d1e) (w 0x6244558cff09e2 0x20e43458835100e 0x1b1c530418997ee 0x6260c488ab19fe))) (q (q (w 0x2a1e8c8b91745 0xbdc42180df0092 0x2a1e9c8b905f2 0xf4c421882f0d9a) (w 0x90c0248943022a 0xf4e45c82f905ee 0xf660f682b71269 0x2a41fdc17d0015)) (q (w 0xddc5a281cb038e 0x1cc40b986da8813 0x1436286818e892f 0x2cac1d4872d1901) (w 0x16fa2ecc57f0b7a 0x13ac67b89df0c16 0x265c05a419f833e 0x2841c240b59046)))) (q (q (q (w 0xcdc41140a1818e 0x149457b8190818f 0x182e59b895e866f 0x2ffa433c4e71481) (w 0x98c54248f98afe 0x13ac5248bea92bf 0x277e4e3883d1156 0xea2508c9c71079)) (q (w 0x29f62758c39137e 0x2c53e8a491421 0x2bca508c4eb1512 0x249a4efca1113be) (w 0x20f440f8807132e 0x38c07e87591423 0x1a1c45588230cb6 0x1a3c6178af30afe))) (q (q (w 0x1d664ef8c6309d6 0x2c5445e895f0c4d 0x874635801f004a 0x345c21d85b70016) (w 0x1a2c2bf8b7b11f2 0x6342758a8918c6 0x1a1c251875913be 0x180c5ac48bd9156)) (q (w 0x944038447132e 0x20ec40f800b186e 0x208c34788bd107a 0x128c34383b11156) (w 0x277c2758a8918c6 0x31ac36944a38eb2 0x106410e80cd0cf2 0x16e233cc5b50b6e))))) (q (q (q (q (w 0x12c4635821d0da6 0x99c05b8679095e 0x144400f80250316 0x1a1c21384cd0aee) (w 0x318c5648c37076e 0x277c0c684eb1512 0x2a2400584a30eb2 0x109a133c75909d6)) (q (w 0x63425182670e5a 0x128e349883c84cf 0x14c433cc18d084d 0x2af2133c2670a7a) (w 0x3022298c5330a82 0xe3c35d453383f6 0x6c41d438f8d66 0x20dc59d88c08a7b))) (q (q (w 0x22440118b928a83 0x91c41c8bb5106a 0xfac34b88370a82 0x8e2b0853d099e) (w 0x20f43498891106d 0x133c1f5889517c2 0x14f22a0c0231062 0x150440986b3935a)) (q (w 0x17ac00845418d1a 0x20d410c89fb1072 0x177c46588388eb3 0x230410c8be11026) (w 0x150441a87590a7a 0x204a2a0c0231062 0x20e402888951376 0x442f185eb0712)))) (q (q (q (w 0x20c41d18697106e 0x150440381270046 0x133c1f586808023 0x26da008c011106a) (w 0x3b4011c1d10a56 0x5441d188431026 0x3fc01188128713 0x324411882f301c6)) (q (w 0xe8c1c4800b028a 0x8e6718bc3178a 0x83c1188c8f0725 0xb5407180ed05e6) (w 0x323c11882f28713 0x83c005839301fe 0x1b7a2a0c2d51086 0x1e2418187510dca))) (q (q (w 0x74429584c5165a 0x28041c485411026 0x338c011805900aa 0xfac1be8bc51786) (w 0x20d41d18011105e 0x291a011c1510d1a 0x22ec41e838991d2 0x8e011811f0a83)) (q (w 0x8c400580fb1931 0x3244193823b178a 0x8c403813f0542 0x1502011c011105e) (w 0x30b40d8423b827e 0xce61328339064f 0x150626f85ab09c5 0x46008823b105d)))))) (q (q (q (q (q (w 0x1084212855308c1 0x25b421e869e8477 0xfb42df44618afe 0x23d465345ab93ba) (w 0x1b1416283948bbf 0x1a063cc877a858b 0x12f628e85e90979 0x109421184b70539)) (q (w 0x40c689808f10be 0x12de1048007000a 0x28fa34fc3250ddd 0x1a1441d46e58936) (w 0x1b9603286e48ea3 0x14b23acc9c305f1 0x16da3ccc56b0ae2 0x12345d24891840a))) (q (q (w 0x22f6245887a9157 0x22f2465c3a90b69 0x21341a148bd83e2 0x3cc48e43438622) (w 0x23d618e8c5a909b 0x266a23cc4790cc1 0x4f40b348f989da 0x16141f3406180c2)) (q (w 0x15c420f4585937e 0x1b2459a456b8ad6 0x25b650e8b7492bf 0x297a4cdc14509c5) (w 0xc7421749bb8696 0x2af4427442f889a 0xd0e37a8342909f 0x172195c48b0655)))) (q (q (q (w 0x1df437e8c6f1156 0x3cc0748b250dbe 0x223c2f58a31193e 0x33ec353405d8c0e) (w 0x151435f865d0cfe 0xfc401a805c81d3 0x2fd202ec5eb0916 0x61c46540f781ee)) (q (w 0x61e275857f0d7e 0xbca1f8c577084d 0x179c58e45eb846e 0x2a303cb270746) (w 0x32437ec06f00c6 0x22e417b48ab855a 0x277e2758b0a9197 0x205250ec57f1549))) (q (q (w 0x2f7a40acc7d105a 0x24e2416c4ed0432 0x10942a74a3189da 0x123c643454f8842) (w 0x167e2b1859e947f 0x20c252fcaa10821 0x20b64178109105a 0x13b410c87a30015)) (q (w 0x1e8e417882d1062 0x20c410c84ed15e9 0x1e8e41787a3027a 0x2b12416c1ff188d) (w 0x237c3468237116e 0x11bc277807f0bfe 0x82c4628b8288df 0x1b4440a8105066a))))) (q (w 0x215a40ac5130b36 0x205440987fb0ace 0x85440f883519c6 0x22c441c8821107a) (w 0x4d403f880b0d1a 0x9ac68f09de 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3172975101312455720964),(4,8486502191234996043923),(8,869278846426882079),(9,106691098164737344025075717),(10,1207024627612819469),(12,762601289743627087817367240710),(13,16979255381),(14,16980385985),(17,869241462226059295),(19,8301967165713808564359),(20,544758907139040309621623595156),(22,4624936624419614004798504805015688),(23,990910679572848773),(27,86441664369572614550798343),(28,124824173590529663033212935),(31,10067452039),(32,569512871704852527901645709457),(33,122607224676495),(34,113260906135695),(38,1035941177416278183),(46,312068602270194414814010673113427865680632441416523780),(48,7932820611758059298951),(52,7969898751339229552775),(58,959377231817392261),(61,70125556787483128968192145),(66,1153027620096835756),(67,5760432131980570209328342092644369),(68,140202833830081),(80,29233065950162388139804532558261400851117229875208),(90,84631891314590653417201684),(99,139100905013300),(108,5132046386948807711423298992128176),(110,4462669911486872350414054800662668),(115,14943393974161282113542),(116,9408979018055069393053),(118,85772108210197),(123,11363649259700450926597),(125,84122639949876),(127,86321663205428),(130,86321931657268),(132,84122639835188),(134,117108257234996),(135,86321663090740),(137,5756068781163868618805),(138,5839167540),(139,77380144848943670346965168),(140,7822104116319625445429),(141,954848892909838389),(142,16980295892),(148,28412966823206172338888711),(149,139104327901257),(151,4543789653634978047273790648516660),(154,628946083439155338732586672180),(161,8191322759758404116637),(163,1040442025512673415),(167,7895918115861831000198),(174,2072663),(184,10367453011131249369113),(188,123710025072799),(194,986374640124461203),(195,9408979012007419896009),(196,77077876451015018109141140),(198,123709488226505),(200,1711436584387518493),(203,62870636581019528467644549),(206,250089580302831025926841802772),(207,9445746393866438967453),(223,1139543211641413805),(224,557121078272726585324201902213),(225,5111761502976050173704969630416949),(226,557140118928181498678174949518),(228,5172608729671458909241187981582493),(230,215427258723184498265894936601),(233,2271852729299684337516471925555249),(239,12987016787981905420305),(244,711654512695975969),(279,1315106069726666765),(280,11611185204),(283,11074052148),(285,633901470742758149637293736092),(286,8560320682279919001733),(287,1026915284114505781),(293,127558852403350),(294,140203236384903),(302,8194407950800876022631160120516640),(304,220455974060076),(307,123709488275657),(310,792374714829082662683344633876),(311,1711436584655921197),(313,8191129075284660371601),(314,1315106070867517444),(316,107605171312670934074556420),(317,140202699579596),(318,13490003984),(319,12819341489),(321,94569141362838),(326,2292184664665230442980263334379552),(333,563003286044024861),(334,515045321926098099812703469702),(335,633902377990588229915770339516),(336,1433750),(338,76775645059170552631640265),(340,345766766297050945559740203866483701432455),(341,131402243891334),(345,54504919637412299927791182603600052273),(352,16174760113),(353,4462608014786180301107984052879496),(354,9408924951217691918511),(355,72846082454832482526281868),(360,77380144830927622167339181),(361,77380587593332631719485585),(365,8892402629996791210129),(366,12953419942),(367,846766900167876660),(370,107598382910851808221372437),(371,126035128889805807785943093),(372,2072676),(377,103365100077108),(389,103914654621847),(394,96718677547955176494858271),(399,435582200813851956881774699419583492907033),(403,465521675725584822268471689356),(404,106115557081245),(405,37480869791098411579678748),(406,103916399468596),(407,1062977068562940004),(409,77077322904563871630131252),(410,106115556941876),(411,37782510954689810357551133),(412,477897147109524877472645136524),(413,77379554481080116186423441),(415,103915459944500),(416,4612122919274396745760),(417,130875554877051552135577625),(419,1135012671898640437),(420,1135011021691519029),(427,14093884489946221633567),(428,4648863265240255922206),(430,131956697014345),(432,15503728815),(435,7969862721992052097160),(444,140200551743647),(452,1228927),(453,9445872500154771898583),(454,1148538315798208669),(455,1148548761762930849),(456,8892371098750474723463),(459,9445602264931716276374),(461,9445881489758954430617),(466,111225344864161882050142255),(468,123709689569481),(470,1842034374364053553),(471,1387144422915022873),(473,9335083938325132976273),(477,65894427121817113412665477),(479,959378884239335556),(480,279807698323500492044639010848),(482,3579060206902842753046),(485,14610330248874213908511),(486,6653437518339196800118881595760708),(488,1148544909109788724),(489,1148504226575065140),(492,309519165960538666685891289105),(494,68010194893611054184792209),(495,72846340893926240267346056),(498,1148544913942167752),(502,139103322218702),(504,1013432526134952140),(506,812155769086766438446113415176),(508,8191322737215597158545),(509,716158662817661060),(511,871594416043331933975125155865),(513,9408875425917187055816),(515,972895727079465095),(516,77077212075464699019403396),(517,66498890031626076663390340),(518,72544146368541726703468748),(525,12839492374438441771036),(526,7464233777429549249599166499651612),(527,224306412503116),(535,63144820480370397701593151521669160992),(537,12101532537847171063878),(541,122060220735641),(543,9445818464106941358256),(544,574473095154568256077478568134),(545,7969961827575354613913),(546,999920078253678749),(549,13577312604388730724423),(552,27203819656174557982982159),(555,279807698175895012607363776544),(558,1022571721710216170903888797710),(560,77077323008161509956657305),(562,7637744768020833730696),(567,72845713686606737757642804),(568,1787969185918369801),(569,1265558229099126809),(572,111225344864161882050256969),(585,33853243727977340482420752),(586,309518863286488021993932832784),(587,10809931654726976323588),(588,127558852731015),(590,77380661380305079072579744),(593,2080871),(603,4868332968512300235693847414374533),(604,326707630253518710233325391745822972084357),(606,37783101291044113534853193),(616,574474001738252496559116836999),(617,10268893321),(620,122608969900183),(621,77380661330763833635692744),(636,140204712779969),(637,9372026980913873535142),(644,1860038329325281306),(645,9371954918371362455710),(646,995397782834741403),(657,12986944719391476154397),(660,111225344855152483302383633),(662,29017651170518961356374044),(664,9335065932723656401095),(665,77380144799411770892738717),(667,139103053717710),(670,8322211925),(672,1157548813722370198),(675,70125999545371894375547016),(677,9335025395928023670917),(678,5131989433544352968066905574359180),(679,1008927826794635420),(680,1135030266232430748),(683,37782916796576830470152224),(685,15052980065542886490143),(686,1878047778421514265),(687,1153027618217631889),(693,1837538473331490847),(695,837764099362381959),(697,38084705520614419095715870),(698,38084668604606074516504606),(700,9335137992517186986129),(701,123709756268701),(706,69521536649081426923864264),(714,9408879922918737567889),(715,1008928926440464542),(716,1071983720276877513),(719,12987079838376689000465),(720,7416311779893550694533),(725,633901773564549398249499918496),(727,314470926228473254314601037868),(738,84627205701971148200394772),(739,1148557009375174813),(742,7221231096757792288393131177746437),(743,15973802182),(748,77380661308242536896733344),(751,309517654212968340239942066196),(757,103364026212404),(764,8264843959344669401113),(768,8191129075834550403214),(771,31133566511757490439618580),(773,66498890031621679220957318),(775,108312969494662),(776,37480832969667857997201452),(778,5829873724570430832665),(779,77380144830940816776732848),(780,1144046262251462806),(784,702645111263600673),(786,9445872489157440684189),(799,13503521126143398363185),(800,2576145827663652890331965334962229),(801,8892375605649576943782),(802,1000352269977413361175225606176),(804,13577871053491706396720),(806,9445881515601101832366),(807,574474001627504458328219648134),(808,77379554476576516424859807),(813,7933059331129169125523),(814,1148557009174143191),(818,633901773380108981305433366678),(823,1000352270494138369670474276896),(824,34156250045217882449068076),(826,2072790),(827,1148536116775297183),(828,1013429777355866313),(829,77077876473537961296912537),(831,1148557008301646014),(832,37783101282021518969634833),(836,1148550411634614491),(838,1876020),(839,1744948),(840,12986944727638753157151),(844,218261514666070),(846,1878069771674361948),(847,15385147538217069944852),(849,30528956027997586176090129),(853,6510967953698156456450646360850464),(857,47834460495901),(870,118207835963539),(877,213856219611140),(878,279803768797969806450428936209),(879,216055242866692),(880,218254266122244),(881,77077212197062438848536726),(882,7969925795479465107591),(883,222652312633348),(884,3318039),(885,224851335888900),(886,229254349103172),(887,1878034033720860692),(888,15532626928410053623816),(889,3514653),(890,3547445),(891,213858904293420),(892,8194885799887391228530166235234329),(893,2656412220204165152772),(894,9799082121),(895,3318025),(898,1211530428679929937),(899,3481873),(900,3547409),(901,216057927548972),(902,213861052039244),(903,96716463916146683206115345),(904,2072660),(905,3350807),(908,3449113),(910,3514649),(911,3547417),(912,26125390024826175387184786943403835493996145197060),(913,3350811),(914,309519165702374330993159118865),(915,3320765255823988736044),(916,3547421),(917,3383583),(918,1040455223679312073),(919,3547423),(921,3252517),(922,7969714099905276977204),(923,37480242601799905253621788),(924,217707194990636),(925,222657145061452),(926,222105241501740),(927,224854020571180),(930,1148543813423792215),(931,11843489769653738348552),(932,4612068855185596981273),(933,11544027286),(934,1927573629621936148),(935,229254349103124),(936,1876092),(938,3350841),(939,122060287959172),(940,14429962372),(946,3547457),(947,3252549),(949,3252551),(951,3318109),(953,12138466567739165966416),(954,3481929),(956,10268893316),(957,111225787599526599590420497),(958,217709342736460),(959,77380144799411771899838671),(960,9408924968811891458255),(961,66498779238544706290983045),(962,1878069771674361916),(963,117108659953811),(965,12580972226334580670496),(966,4612194980716792684617),(968,4685909879623765975069),(970,29319919505397767626555414),(972,314465787703457595879319658524),(973,140203706269868),(976,1148538315932745878),(977,869278847165186100),(978,140203907678439),(983,3514721),(984,34156139369260889183625233),(986,3416421),(987,3449189),(988,3481957),(989,309519165776233357734404456468),(991,1040453574210543817),(992,14429986975),(994,122060220711071),(997,1556503),(998,3481969),(999,1153027620096704657),(1001,4686035998006323879967),(1002,257520848090801439051752808456),(1003,18777576763039185704515063686598361120),(1004,106389641527147772022104089),(1005,6493974569610130817105),(1006,229256563884092),(1007,27203930345656096844718084),(1012,314470018906806646048475709472),(1013,102762421323924269040902169),(1018,702640713217089569),(1024,117657945563160),(1034,5152356033650695584985001549865012),(1046,7932969233844632977544),(1049,1008875592206237720),(1055,240188780329855988082560630792),(1056,95118292983860),(1057,103364630192180),(1058,563009333223923732),(1059,140200686117036),(1060,34156213174255431426113604),(1061,111225344864159682556985361),(1062,693272114366997164340728242193),(1063,77077064753744478157242569),(1064,122060220833945),(1065,3416445),(1066,37783101264009320020279328),(1068,4612172460519766851616),(1069,140202833617055),(1070,10268852361),(1071,544759509646406076895413289100),(1072,1148536116774953113),(1073,3383679),(1074,1013428127551529110),(1075,1148536116775346377),(1076,314470925711982435748956061728),(1077,9408623198495705374772),(1078,1013428674085724296),(1079,9408920467961177161871),(1080,9335137996365679403184),(1081,227799103182078234648912281620),(1082,37783101264017566357487648),(1083,707149263868567604),(1084,29319845709414272392757277),(1085,38387453493361538668937248),(1086,96768030212231),(1087,968391028141875336),(1088,1148536666664984726),(1089,38386973801438484025966623),(1090,1148557007630377119),(1091,141295700901952),(1092,1040449724912705683),(1093,140198873915542),(1094,17114062998),(1095,3416405),(1096,68010268698602297355395217),(1097,15571148998),(1098,132506252222621),(1099,4685909879624235917343),(1100,1878031834496139284),(1101,1040450275608436886),(1102,3449173),(1103,123709487833241),(1104,631415919036265033522105000068),(1105,9408812373322373521543),(1106,29319845709414273399390228),(1107,77380144848956864352297136),(1108,106115355779246),(1109,5903615708856776228913),(1110,67101249760377172994998414),(1111,1148550411030315180),(1112,2072628),(1113,1228935),(1114,1153054008711561404),(1115,968384434159108228),(1116,1148522918877233204),(1117,17114341526),(1118,2576145827361679770914531582656537),(1119,891795199122014343),(1120,2080855),(1121,8560262140434176327816),(1123,3416373),(1124,9445872508949925167261),(1125,1148509174981886004),(1126,2793781),(1127,3136252768095167610900),(1128,119307279974472),(1129,2924885),(1130,12987079847173117173777),(1131,7969952819276588228755),(1132,118210453405843),(1133,17114325164),(1134,1711436584253612092),(1136,9335137992517187469517),(1137,99136086640987943144554504),(1138,72846562326919316090921136),(1139,19647258416734943349751828),(1140,1892502),(1141,999920078253432979),(1142,96718677692073663508422681),(1143,29319587432472646057697300),(1144,703187724824897537175839735820),(1145,9445872482559699689625),(1146,15385147554160794050585),(1147,4612100396326712680473),(1148,123709958054041),(1149,37782326334113491791937556),(1150,38386973868998526354579500),(1151,7969952819276588228756),(1152,53198639728292136364343429),(1153,7969898769480768733329),(1154,37783101241484723672686624),(1155,37782326356634788933599264),(1156,1013428676904329369),(1157,711652310518341665),(1158,96718751334929821528743961),(1159,96718751479049957943935007),(1160,3449161),(1161,257522661590296898781246423072),(1162,257520848090832965900962103304),(1163,4612122918174146920480),(1164,779210157246783623),(1165,12581147876616525348872),(1166,84627500890423567606513681),(1167,1139531116677685405),(1168,139100905914525),(1169,59243416400322270162124933),(1170,37782916796576829731733536),(1171,314456417236916847111884185620),(1172,70125999545369695016329352),(1173,472918787079029052231194509337),(1174,19647332235249631598215188),(1175,1531274456545533977),(1176,12987016787981905764384),(1177,176480005750844),(1178,37782916652441848634540064),(1179,15975132587005468377096),(1180,1753215),(1181,1531279404817883209),(1182,703177750965524787600768081940),(1183,37783101282028116576018457),(1184,37782326446708430479990809),(1185,103915527053364),(1186,562996687027806228),(1187,4612122914324849532953),(1188,12986944727637813633041),(1189,68010268698602297154052241),(1190,194069977014292),(1191,34155733486841473699938324),(1192,1026935627428962436),(1193,13355860100),(1194,99136086627470547662479430),(1195,1148538865956675741),(1196,10330793705214771929108),(1197,1531279404348022804),(1198,574474001996506921287833665669),(1199,76473450434700800018800841),(1200,2695449),(1201,153824413075913878830497384359270262423572),(1202,240188175866946180767973277704),(1203,1265562078530797588),(1204,25692182676224067458203656),(1205,76473450434700800018342033),(1206,84931208287541496396652561),(1207,154487558414356),(1208,2629913),(1209,1967554682499624905647561659039764),(1210,160950945523554989120541605908),(1211,140203706269855),(1212,8052809881136675453272614292832261),(1213,1013427027905290373),(1214,18135953568264067204956180),(1215,72845455256526777952116878),(1216,716158662482231443),(1217,2271810629665761341908344792809481),(1218,62870046267194771252543621),(1219,3579051200252807127069),(1220,37782510954696408232853535),(1221,279796514173050885457527865361),(1222,186926976696405),(1223,4612100382582011887636),(1224,4686035998005518393373),(1225,1711436585461260333),(1226,5111711971772292256281481385705525),(1227,105556941905945),(1228,96718234826099057001496593),(1229,122060220711059),(1230,4612172440176251281428),(1231,309519165702374326594508857369),(1232,68010194889103605864071327),(1233,160950341060645181805954252820),(1234,96718677547953526690521113),(1235,1711436585461653564),(1236,37782916828106975731023932),(1237,96718234970215894479208465),(1238,68725181423645),(1239,240188176051521727687804821529),(1240,716158662482223156),(1241,99136086640974748803276808),(1242,23576857594774246954082331),(1243,227806659411078104409348145160),(1244,8191345273908451582099),(1245,1148557009375445055),(1246,1040455223477985487),(1247,1013430327178879174),(1248,118761685827731),(1249,14429642884),(1250,139104395731104),(1251,140202833797313),(1252,9445881522748665733277),(1253,77380144799408472895103136),(1254,76472675441731484377055377),(1255,562996686222499865),(1256,1630343),(1257,77077323008161510090875033),(1258,38387490413869084560539692),(1259,5679748152584421537332547559735301),(1260,18135953568264067473416214),(1261,77379554463065167250063519),(1262,77380144799408473029337248),(1263,68010268698601747129802897),(1264,227806659411186194648897060872),(1265,972865490711134341),(1266,10067525764),(1267,1040450275607986308),(1268,106115355779217),(1269,855787295844065437),(1270,17114341542),(1271,1013431976379195542),(1272,103363288014900),(1273,8302003195060381991048),(1274,8486470664937689784454),(1275,46527199029472871310506186181634629652),(1276,140202833617053),(1277,1085491218207735860),(1278,15503376519),(1279,1837530776884428881),(1280,109960826658825),(1281,62870636594538024132477063),(1282,9371810785588952809630),(1283,16040575151),(1284,1148541614534877334),(1285,140202632265839),(1286,631421964071222995437049077910),(1287,999895335282401430),(1288,628931574226170392022874497044),(1289,12986944727639021322271),(1290,17114169494),(1291,72846082459336082153635976),(1292,12581062299976127127581),(1293,1148557009375207613),(1294,1148550411634614487),(1295,1013420427815624839),(1296,139101174472878),(1297,1531292598487392285),(1298,2535581005434108737882547497992209),(1299,140754602934335),(1300,17114063001),(1301,968361341596369043),(1302,968361341596360756),(1303,14429986846),(1304,123709622001791),(1305,12987079838376621940768),(1306,140754602877087),(1307,12986944727088862855199),(1308,84627943571735746252578835),(1309,3579091739247865233428),(1310,574474001664461023261922738312),(1311,111225344855152481691770897),(1312,1148536666665377993),(1313,1148544913673740489),(1314,122609976574111),(1315,1884287),(1316,118210990497919),(1317,62871559003799854209179781),(1318,62871559003799304453374097),(1319,1148557008704381135),(1320,12987016787981436035104),(1321,12987070831176964505632),(1322,911200946126263940520421949520),(1323,118208171532420),(1324,140754602934431),(1325,999917329072070806),(1326,1148557009375387855),(1327,72845824385085578860331144),(1328,140754602934465),(1329,940931148534558564588303261728),(1330,1711436584052072507),(1331,972861642084778116),(1332,1153061705292939440),(1333,86441664311034065799340054),(1334,1071984270166909129),(1335,99135754568056224505602065),(1336,1531274456545304595),(1337,1040449725718405270),(1338,5756073283106241740816),(1339,118210252030111),(1340,11806208971939372064785),(1341,72845418376549429549342860),(1343,435580206485018546577456777859201274888201),(1344,132506722295983),(1345,1153027620096835759),(1347,118761685827719),(1348,118761685852295),(1349,9408924963313863434375),(1350,140754602934444),(1351,160950945671164970507236982804),(1352,356560886162111034171613978644),(1353,38387453493361539474243616),(1354,139103053660317),(1355,14429642782),(1356,1148550411030372524),(1357,2109568691251464602314677927723016),(1358,70126220906301878401376392),(1359,1040453574143418569),(1360,132505782591689),(1361,38388006895682649101434911),(1363,37782916652445147639250976),(1364,1824027674583752780),(1365,1783495277937418316),(1366,436900846605934617),(1367,17114521759),(1368,111225787599528250737033264),(1369,132504104681649),(1370,122060220317767),(1371,122060219670551),(1372,1040450275608043655),(1373,1842001386330562566),(1374,981902929958609095),(1375,70125667467949770584162437),(1376,77379554490087315307241629),(1379,9445746394416463192209),(1381,9445881515601102094542),(1382,999917878962102407),(1383,62870636662092569238446220),(1384,1148557009375060127),(1385,53198639737299335484866695),(1386,38387453493345594139607071),(1387,7674638256168252850309),(1388,999917878961758355),(1389,12986944721041146249247),(1390,1556655),(1391,1148538315999994054),(1392,1148550411634417862),(1393,17114734823),(1394,99135754595081671299113028),(1395,1932159145617375264),(1396,972895727750684820),(1397,1153061705292841120),(1398,69521536635570077278847113),(1399,14429962393),(1400,68009641239055924328562821),(1401,1013428127350202515),(1402,972865490711134343),(1403,14056855885013754445856),(1404,309519165776233375327597371445),(1405,118761685434503),(1406,4612122919271846379549),(1407,37782510954692559136620573),(1409,1589824000480419869),(1410,8301994206003068993669),(1411,1711436584052072501),(1412,118761685827737),(1413,68010268698602296885616785),(1414,68010268680581851062206621),(1415,8486475169636828758150),(1416,9445881515601102069975),(1417,14093884491596093440062),(1418,71334740884036637108084869),(1419,125732454690528032190963780),(1420,107598235323370277720989717),(1421,12986944724889504325663),(1423,5903665252851260727429),(1424,122610110881982),(1425,99136086640974748669124625),(1427,12544240884268099248148),(1428,12986944723789791436832),(1430,227806659411186194648897077268),(1431,141304224686144),(1432,1535760462040702996),(1433,4132331908230449299472),(1434,77380144799411771899830473),(1435,8117540287063193264261),(1436,77077913344508114605678737),(1438,14315015698960621871108),(1439,1148545463832142025),(1440,314474552304843223513530892319),(1441,8302025743298712903840),(1442,10671546500),(1443,9408979018054733668509),(1444,7969961819875954598036),(1445,972888030699503764),(1446,123709890928846),(1447,84122639843380),(1448,118761685901462),(1449,720660063086346385),(1450,716156463458975889),(1451,237502900961340),(1452,314474552895139031673011953689),(1453,12987079838376688607257),(1454,122060287959175),(1455,1040453574142976135),(1456,84628386370167902683971601),(1457,999917328668999815),(1458,1035942826683719814),(1459,96718751334932021088870425),(1460,968358592548855860),(1461,77380661308244735987212496),(1462,1139543210634780829),(1463,12986944727638283509791),(1464,1148541614803345562),(1465,8892402627247341117606),(1466,111225344864159680946511889),(1467,62871706577752443885592712),(1468,72845344589573134576918664),(1470,96717644530288698296041501),(1471,8486430125394151063702),(1472,69521425955105635424600198),(1474,127007083233415),(1475,140202833797273),(1476,72846340934460285912645768),(1477,1013431976379195590),(1478,11363937490076602638361),(1479,118210990178457),(1480,68010268680586249578455185),(1481,140200685912214),(1482,15503909017),(1483,972885831676248197),(1484,972895727280791687),(1485,1153061707440644268),(1486,84627943571747291191779350),(1487,8301741982433502363700),(1488,106389051208812818512216095),(1489,1892542),(1491,65289853509024612403519621),(1492,77078356133924276428005582),(1493,1144046262788145329),(1494,12953534641),(1495,4612172460519766794272),(1496,711647912471830561),(1497,2080998),(1499,554661822953339893131590664337),(1500,15504023750),(1501,131957436235919),(1502,1228863),(1503,8560262138234951213137),(1504,15385039451826012979205),(1505,12953559092),(1506,1761415),(1507,1253511),(1508,557140121105158536195325821085),(1509,1148538315999994006),(1510,9445746396066402181280),(1511,1878069770600488980),(1512,140202162307231),(1513,11141300287),(1514,131957302001805),(1515,72846304000439192561197189),(1516,96718234826097957221376017),(1517,14429765779),(1518,140204713033921),(1521,140203303690415),(1522,9445872508950931800237),(1523,9372026980913873797318),(1524,14429765785),(1526,339227006414595908330892869664),(1527,140202162528409),(1528,1837521980522930254),(1529,5192923328738667914020240177209492),(1532,1148557009174143198),(1533,309519165702428384634585186336),(1534,1884247),(1536,12987070831176427577376),(1537,2080982),(1538,986407080079646870),(1539,1148541614467629206),(1541,130568600713360667660787765),(1542,17114652865),(1543,121510330744989),(1544,123709689569425),(1545,140204712927391),(1546,130869429999517197809164296),(1547,119311306506264),(1548,86321931657350),(1549,15503908888),(1550,1387199398966370324),(1551,25692072022796618007052313),(1552,1013430327178879126),(1553,1368191),(1554,972865490711101572),(1555,15638012031),(1556,6936696433976968110220),(1557,106390084249006641368277023),(1559,122060287959187),(1560,1044931881714393221),(1562,72845898136035275568423069),(1563,990909029500002437),(1565,1531332181376016404),(1566,37783101318059662709833774),(1567,7969952794534355206277),(1568,5903665252851260653701),(1569,314474552304843221312897015837),(1570,972895727750684808),(1572,1842007985816510510),(1573,240188478282967622498522669102),(1574,8486502191785355886792),(1575,96717644530288698027540505),(1576,1359935),(1577,118210252030105),(1578,314474552046588804280963293213),(1580,15384967396431199903769),(1581,15384967399180247408665),(1582,126457260597391),(1583,12544240880419003080729),(1584,6896247072203837657441439016075268),(1585,123709488275615),(1586,4612194980717128228937),(1587,1711436585125765173),(1588,127008090284167),(1589,9408920467961177292987),(1592,1819524072808636460),(1593,13134644792563942072388),(1594,479138676634410564464328488649847199858720),(1595,14093884489946423107615),(1596,7969961819875954598024),(1597,67103426741923787264565398),(1599,71334740861516989099909253),(1601,71334740861516989435453573),(1602,12986944720490987782175),(1604,8302007727800557142149),(1605,93091014645394101443600404),(1606,9408979015306290380975),(1607,12953575596),(1608,12953419926),(1609,59847953106111429574983815),(1610,1783494178157273166),(1611,1783461190794838047),(1613,1556567),(1614,8301958157964865118341),(1615,1878056575655550996),(1616,19647369056666439204921348),(1617,1787946096174227460),(1619,14020088505352482988085),(1620,1819489987679658030),(1621,1153061707239112815),(1622,127558852616327),(1623,8707709976289488240677),(1624,222852783929048802568889008159),(1625,12987408609945915719712),(1626,12819202207),(1627,5192920848324896140774745310879897),(1629,8264852992934283845665),(1630,8597146621932096512134),(1631,1148541614534877319),(1632,86321663098932),(1633,5608481308422950846488),(1634,9445872482560639369390),(1635,1148541614467260563),(1636,106390084249001693230407705),(1637,76473450412173454421926028),(1638,15503794374),(1639,37782510914157413711216669),(1640,117108525670534),(1641,38386973855492673059938324),(1642,140203907358908),(1643,8191336271656999526550),(1644,93090424349585392206782489),(1645,1013428674085724308),(1646,57430913191187503886942340),(1647,7121298999746992775313),(1648,783716505653289012),(1649,1015860),(1650,5111761501465224958596606862622853),(1651,12751937668),(1652,1148521819969716360),(1653,1368151),(1654,53171695977220067513141403911197204512),(1655,250093207855143206098196234260),(1656,68010047270111171421732997),(1657,130869798934401972212989977),(1658,3023169),(1659,123709890871453),(1660,1531270603892400133),(1662,37783101282014371540017172),(1663,140202833862860),(1664,12581242443961221947412),(1665,314466089897955954946157699104),(1666,972865490711019652),(1667,19647332230746031970844692),(1668,574473699433001609407595872390),(1669,8052809881136675453272614292865045),(1670,12987016787981905371153),(1671,1029991805052620599113290031121),(1672,983009018693441816246725296146),(1674,591788537418144567137638875270),(1676,792374714829082662683344609305),(1677,71947021164987797101634830816910712852),(1678,37782068079683264107937804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720569,get4 s2720569 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720569 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2094415878d1069 0x20bc3d181350d1e 0x4d6671868d1072 0x1a3c09a88b11029) (w 0x8c51741358f46 0x11bc412868f1056 0x8e347882f026a 0x1fea09ac48d122d)) (q (w 0x4fc150446f8e6a 0x4cc09e800a8e6b 0x20bc5f780228f47 0x17ae08485ea8047) (w 0x8c267868f025d 0x14740eb8858825f 0x204a405c5610a7a 0x20d4302880b07a6))) (q (q (w 0x20c4097868d103e 0xf4e011853d0666 0xf4e1e9868f1055 0x202e3628ab314d1) (w 0x165c287846d084d 0xd7c18786b70d6a 0x4bc41c86c51016 0xf4c1998023099e)) (q (w 0x20d2097c0231182 0x2f0c097430f8d16 0x1a60ff8068825f 0x16fa011c1150045) (w 0x20aa016c4f7005a 0x8e097810d0046 0x1a92097c567066d 0x137a199c3250a4a)))) (q (q (q (w 0x21fc005813d12a6 0xcde09f8a14827b 0x41451680610015 0x274a030c139163e) (w 0x17a441b43d389da 0xbdc121894288db 0x2014514881c8a1f 0x201c514881e8b2f)) (q (w 0x52c40045bf83c2 0x1ad61bb82f9100a 0xcfc04a8c29064d 0x210c66e432784ca) (w 0xbe42878243064e 0x1ff466188b91196 0xb2c118887c864f 0x91403182f711b6))) (q (q (w 0x7540ee87f3064e 0xc9e0e786b50ffe 0x203c19fc13f13e5 0x1ad64068811022a) (w 0x205c08a833f1031 0x338435a81d51036 0x73c13182310d1e 0x1a5c40c433f80f2)) (q (w 0xcfc19b81d50b2e 0xcde19385bf1452 0x165e40488770015 0x2c35ac8771025) (w 0xcfc50a8131066e 0xc9c5e38a290b7e 0xbd42878812866f 0x1cc16f816719d2))))) (q (q (q (q (w 0xb7e0e78109046e 0x3ec17c88b91025 0x2f1c16f800b0262 0x79c0ea87f685bf) (w 0xc9c514833705be 0xc9e237800a85bf 0x78c0ec888d1011 0x3fc005433785be)) (q (w 0x285445c82451082 0x3fe19b82f905f6 0x2d141bb850f1085 0xb7c0ec881f01fe) (w 0x3fe16f81e31026 0x3fc16fc3771745 0x1abc67b85b8866f 0x173c27e824d0d62))) (q (q (w 0x4141188953170a 0x236c347810f1982 0x3fc0e78ba31172 0x93406d83d0849b) (w 0x7543ff40db81fe 0x18543fe424d83c6 0x754409424d849a 0x36e19b881f01b6)) (q (w 0x934005810f07a1 0x36c09f8145029a 0x200a06dc0ff066e 0xb7c485881b03b2) (w 0xf42126c0ff01b6 0x93607f824d020a 0xb7e0f581e11011 0xb7c41981d51021)))) (q (q (q (w 0x36c35481511452 0x17e440142df849a 0x36c12682df0c42 0x207a06dc0ff11d2) (w 0xfa07fc81303aa 0x22fa126c0ff026e 0x204c0f387fb0152 0x287c44f83e3049a)) (q (w 0x4dc0e7802713fa 0x2d543fd402781fe 0x9c5a7881303ce 0x1d2a013c0ff026e) (w 0x260401f800b1082 0x9c0828137173e 0x205c08a88188153 0x2a403c87fb03ba))) (q (q (w 0x4140b484ed09e6 0xc9a07fc1cf004e 0x57c0e7881f03ba 0x2a407f813b0262) (w 0x5bc518883c8153 0x73c01381050152 0x2ec465d402781b6 0x2a40ea86b48153)) (q (w 0x4dc09d81310016 0x7ac2cb40db804e 0x4c405480db1036 0x36e01381370276) (w 0x1fd43fc81e71021 0x1b401082a119c2 0x9c0e7810902ce 0x260400540ff81b6)))))) (q (q (q (q (q (w 0xfe0828167007e 0x20440f38b550ff1 0x73c06d80ff007e 0x25146714115804e) (w 0x454071810d1052 0x73c40d803f1022 0xfe07f80db004e 0x3fe0f581051025)) (q (w 0x3fc0f981eb14e9 0x1845db410d807e 0x434347881f0ff6 0x73c01f81f301fe) (w 0x2d4a01fc0db004e 0x7840548811020a 0x36c01f81b303aa 0x32d2013c1cf004e))) (q (q (w 0x7040d4403f9232 0x201a030c08f13e2 0x2a6013883103e2 0x12ac2588cf70971) (w 0x23c56b82c7093e 0xa645a280ad021e 0x18206dc37305ee 0x36c4a18b45021e)) (q (w 0x207c0ec880680c3 0x9c0e7806101b7 0x9c40340618152 0x2a40f687fa8153) (w 0x2a030c06101ff 0xbe465a88411362 0x41401f82f8820b 0x3fc05481d9103e)))) (q (q (q (w 0x78c403403f80c2 0x9c01f80619026 0xfe211854c804f 0xd02054c6c316d5) (w 0xe8c2ae40ff91ba 0x4362778442820b 0xeea08ac6c30939 0x150c4a5415f8222)) (q (w 0x7062c787be8353 0x1762036c06d1245 0x13b423041d989d6 0x79e1b482c483c7) (w 0x2e6a126c20f0abd 0x99c06c42998d86 0xb1618e86ee81b3 0x12520e4c58d0391))) (q (q (w 0x145c2ab42c78a3a 0x80e10182c285bf 0xaca161c4910db9 0x2cc15442b38c12) (w 0xc9e18089268553 0x33e219bc1f112e5 0xc041ec40f181e2 0xd061be8a10867f)) (q (w 0x95a1b4c5171425 0x48423843bb85ae 0x13bc03f841487a3 0x5860b0825887b3) (w 0xca21f1c24705f9 0xd8c17e83930486 0x13ac50444438296 0xb641088a1688c3))))) (q (q (q (q (w 0x17d4129446f811e 0x2f6c0054495848e 0x1272010c021093b 0x8cc647449d80e6) (w 0x34a24fc25505ee 0x12ae04882cb00de 0x222a25cc2450015 0x3b449e450f848e)) (q (w 0x10d44d7454d9026 0xc4428d819b0862 0x3c00d80028aaf 0x1ca40cc80d70336) (w 0xcc409851f0622 0xd0c076815502b2 0x208a2aec71f02a2 0xa4405d8a2106fe))) (q (q (w 0x3c188873d0116 0xdfc17880c68177 0x155c05d827104ee 0x1c042ae81b502ea) (w 0x3c06b86db0dce 0xcc28f819b0332 0x204c076815902aa 0x1c7c37a87290686)) (q (w 0x3e18881510eca 0x16a42d3856317e1 0x4e446884e08177 0x20944688c7a818f) (w 0x6d62128421099e 0x7d409c85931419 0x30641eb8b0884e3 0x1fc277813f02d6)))) (q (q (q (w 0xd0e23e8ba085e3 0xdfe11c83b919c9 0x155e03f85ff082d 0x157629583a31351) (w 0x157e41d831d0681 0x1c821f8c57d07e1 0x28cc5ce81250242 0x243c343882b01ee)) (q (w 0x1c7c39786f50f5e 0xc043f887ef0eca 0xc4c3e9883b06aa 0x16363c888970632) (w 0x25d42d38a6b08a1 0x2722228c1bd146e 0x11f465845978d7a 0x1c5439585a708a2))) (q (q (w 0x55438f87b3146e 0x28044d9445183b6 0x11e22dcc8250ff6 0xafc56744798c62) (w 0x34c01d80ce857f 0x16fe07e81688077 0x16fa2e7c0731609 0x173c61245bf8262)) (q (w 0x17e604a8c8e8bb3 0x2a304c23904a1 0x19c09e461581f2 0x9140a682fc827b) (w 0x137c5a88b7e829b 0x1abe03c816c8c43 0x5b40b48b990c29 0x1ac64f18615827e))))))) (q (q (q (q (q (q (w 0xbb235ac0fd0015 0x303c59b42ed81ca 0x2b7c29c88a08dbb 0x2d2a29cc8670dba) (w 0x60c0704715827e 0x5a403c82208307 0x12b4066472182d6 0x1efe16c82588e57)) (q (w 0x1fce09d82451725 0x1fd62fb83d51479 0x4f23fbc3650eb1 0x127c11f413d800a) (w 0x91c12b82550592 0x30fc682423f8bee 0x1fe6233804c893f 0x962203c03d080d))) (q (q (w 0x15bc00547fd859a 0x71c0e5817d02fe 0x91c2fa82568397 0x200609888ba8adf) (w 0x942401c06315a5 0x732402c2f704fe 0x1bc3df41cd863a 0x45e22f81168f7f)) (q (w 0x22d222fc2d711e5 0x10043d0480986ca 0xf9c3d044019796 0xf9e2c4843b027e) (w 0x53221dc225049d 0x9141dd480b86ca 0x79a406c06b0bfe 0x1fe461741e78692)))) (q (q (q (w 0x127400583499382 0x19e033807302ca 0x229a0b2c5f51501 0x15f43bf449d8bfe) (w 0x140378d148eff 0x203e5f28a8c8ff3 0x20462bf8cbf1701 0x2e241da83e70aa5)) (q (w 0x155c03f83d7116e 0x331c25784eb0bfe 0x78c21343b5841a 0x20420f1c3d31622) (w 0x13945c586b908d2 0x272c21343d38afe 0x19444ee842687af 0x81e272820713b6))) (q (q (w 0x13cc10c85bf0bb1 0x27745e683d687cf 0xa1c12c43d789ca 0x11406442818502) (w 0x96412b828508ca 0x12e2142c0790596 0x2ad22a9c2fb0466 0x18c12745578aaa)) (q (w 0xddc50645bf848a 0x194637386448bb3 0x107a219c3c30865 0xc7e18f83ad875a) (w 0x32a22ec63108b9 0x2dba318c08f00de 0x161c33d46b988ee 0x151423185ba8cf7))))) (q (q (q (q (w 0x15fc35f8ba90cba 0x25c055842688c7 0x2ae608803b01a2 0x197615a80591941) (w 0x109a33dc2010cf5 0x1b0c35b4811815e 0x217462048158afe 0x202c400813f0016)) (q (w 0xcf414f48178416 0x13e61b286c109f2 0xe4c16482bd10d5 0x962360c36b03f2) (w 0x202240cca150aa6 0x2b74194481b9436 0x1b9a404c3651012 0x109a40ecca901ee))) (q (q (w 0x13bc08681391796 0x20a623e8ada9043 0x1ce2419c2b71095 0x49465186fb14f2) (w 0x203a421c0f11472 0x171c21385890a76 0x14ee35e8a5d0b2e 0x3cc1368cd91085)) (q (w 0x171e1d489a08b2f 0xed2407ca5d07d9 0x13ac25785bd196e 0x15fc3618b35101e) (w 0x16f61498358876b 0xbf42d080f90971 0x1fc1bb813702ce 0x13dc48444b983ea)))) (q (q (q (w 0x1ff611887fc8b43 0x84420b85351791 0x13ac258807d1616 0x14d44278426882f) (w 0x1b0c59a84eb0a86 0x9fc12745358afe 0xb240b0427f85ea 0x2e3c38a8a150aa6)) (q (w 0x58640084ef027e 0x34322a1c2d519bd 0xb2450a4553929a 0xdfc12c8d0902b6) (w 0x1b020adc2390772 0x56c005437f866a 0x20043f981610d0a 0xfa20adc5fd00fe))) (q (q (w 0x8643f9802d0476 0x1b1c03f81e309ee 0xb604483a913f2 0x1fc400813f1031) (w 0x58631284268113 0x52c28741e386e2 0x70446184268477 0x17dc03f84ef15be)) (q (w 0xf5466641c187aa 0xfa61ea889286e3 0xdbc42e82c10add 0x91c17d82f70262) (w 0x1b06505866086df 0x1ae03580770015 0x7dc04a82cb01a5 0x18c0a48c928e2b)))))) (q (q (q (q (q (w 0x1f6a0a4c3e10492 0x198e3318661055a 0x10043d0840501a1 0x1c448044019796) (w 0x27a45dd84011386 0x83c1b28c6b0d76 0xd9443780ca8803 0x266c2028c2e8fb7)) (q (w 0x19603880650016 0x109c04b84a70fb5 0x335a200c20f0802 0x1e6a202c4250842) (w 0x292c06582cf1776 0x126c20289c3011e 0x19610780650802 0x1cea167c14b1101))) (q (q (w 0x100651b8b29190a 0x1a82202c34d0e7a 0x10cc3be473d862e 0x10ce08f8ca309c6) (w 0x2b2a3edc05b1305 0xc5418f47f390ce 0x137c43f88b6863f 0x139c09f807f00ea)) (q (w 0x1bc1fd81aa80eb 0x2de42a4809700c6 0x12427141ab85b2 0x8e412c4049809a) (w 0x621fdc0770bfa 0x1fe435d4019934e 0x22dc46b8abc8a93 0x219c27386dd0a72)))) (q (q (q (w 0x20063628aea8ff3 0x136a026c6470099 0x13941338a1d0d86 0x203e3638ac089b7) (w 0x5bc40cc10b0015 0x73c0f4807910fe 0x2f6c4f341e989d2 0x334459084cc9087)) (q (w 0x155457e484b981e 0x102c3058112909f 0x103c2688077087a 0x139c1ea8a73082a) (w 0x17ec30b41138762 0x6ec06b817a8817 0x9d4176417b837a 0x2aac62f873308e2))) (q (q (w 0x1b2c22f41bb81e2 0x9d609f8166837b 0x7dc5bc881101a1 0x109a176c2d901a3) (w 0xb645bc80d10942 0x6b40be885c881f 0x1ffa20ac82d035b 0x90c510443d8296)) (q (w 0xd8c629839308bf 0x134611c85d08727 0x2bc4bf85910c01 0x12860fb814b0942) (w 0xd5e4ea83570e4d 0x10322c8c13f100d 0x119407c81930846 0x6c40d78c4501a6))))) (q (q (q (q (w 0x82404a8079050a 0x99415682b70ff6 0x25542ab85a68327 0x6c624587710f52) (w 0x6c43da8b19193d 0xddc1d1881f03c2 0x164434282f9106a 0x20ec41e88390602)) (q (w 0x17433542858a3a 0x24443e687af11c6 0x1d7c3b0876301ee 0x6c41c283a3118e) (w 0x1a144038193106a 0x166c2c88a15068a 0x207c0f081b30916 0x164417c83770696))) (q (q (w 0x20fc1e8845080bb 0xac41d687390aca 0x7c4245851b0a2a 0x20d408281b081ef) (w 0x3da0c9c1f10d0a 0x64c08f8337056a 0x3de07981f11a0e 0x1c640c9c7af07fd)) (q (w 0x207a0d8c75f0ec6 0x1012167c4ff059e 0x7c407981b104da 0x1ecc38b88c706a2) (w 0x1f2c0f88b9d0e3e 0x54416780f70696 0x144c25d859b00ba 0x20ec142883d1072)))) (q (q (q (w 0x18d445e405d8a3a 0x18d41e040f78ac6 0x1f5c13585ae850b 0x341c07b83ad0e96) (w 0x207c0a58bbd03e2 0x158c43440f781e6 0xf4609f843c868b 0x29142138b631831)) (q (w 0x2484342862517e6 0x7d417c837306da 0x207c36b836d923e 0x144c07b83d1100e) (w 0x146c28a859b06fa 0x3de1f5805d0d52 0x7841a283130759 0x3dc1aa88971106))) (q (q (w 0x17428d85150916 0x16ba07bc83907d6 0x4fc1b64345868a 0xd161a2887a86db) (w 0x78418c831306aa 0xdb440f8567112e 0x144c24588070dae 0x146c28a859b06fa)) (q (w 0xc041f5805d0d52 0x209a02ec83901ee 0xdc450640f7859e 0xddc0a5859303ee) (w 0x26ac67a8832859f 0x25dc31682cf0ff6 0x3dc41e881f0b26 0x165c5ce40f78b36)))))))) (q (q (q (q (q (q (q (w 0x1d9438f86f5111e 0x169c41f87b30f52 0x562189c1f101e6 0x328c447871901e2) (w 0x191419b875d0ebe 0x341c39d877d075a 0xc4a1b6c0f303e2 0x3dc1b6856508fa)) (q (w 0x1a6207bc1510976 0xa4438186530ba6 0x3144eb8359011a 0x1c242248cd904da) (w 0x116c3b2871f0dea 0x20cc22b87d10aea 0x1fec31682b70922 0x207c2c982cf0d76))) (q (q (w 0x209441e84cf032a 0x3dc1a581f101e6 0x231c11382ee811b 0xe1c4d1875d1946) (w 0x1df41d687271892 0x7c4079847d13fe 0xeb462489a2818b 0xc4c2b281b717e2)) (q (w 0x2341a68351018a 0x145407981f101ee 0x201c4cb805d0a36 0x1741be882505e2) (w 0x1fa423e83ac811b 0x341c496864110f6 0x18bc332883681ef 0x1f3433586690c06)))) (q (q (q (w 0x167467683ad0ec2 0x207c0a580f70ac6 0xdf42898d070dae 0x1aa428d85150b36) (w 0xc040f880f3011a 0x1cec3018284844f 0x1d94007866f0d4e 0xc040f885a70f66)) (q (w 0x322c1d98834801f 0x1d741fc88c7148a 0x1c9c3fd866f04d6 0xa1623e84910e76) (w 0x158c67683ad0d55 0x1b5c40f8285001e 0x89c1a78353104a 0x14542cd837d0a26))) (q (q (w 0x234354805d0a36 0x3e18081f101e6 0x3c2b3835501ed 0x145407981f10602) (w 0x201a007c08d0a36 0x3c412808d85e2 0x72a007c83900ba 0x176047809506f2)) (q (w 0x3de3b286f504d9 0x72e02881f7081d 0x103a113c5631a05 0x1fec40f8079123e) (w 0xa160e781f303c2 0x24740ac81cb0ff5 0x1cfc23b80ba8397 0x1d8c3d9826d0e4e))))) (q (q (q (q (w 0x1c5c38e871f118e 0xd5440f891f0396 0x2ee18080f3069e 0x16c3d982bb19e5) (w 0x11dc3a1883f0b4e 0x32a4393870b1552 0x2ec6838c1f0632 0x16e18080f30cb2)) (q (w 0x223c3ba81bb07ed 0x1c5c38d83c3118e 0x207c0a581cb09c2 0x146c2aa85670b3a) (w 0xa3a05dc30101e6 0xb3404f88c7171a 0x52c0e582830e2e 0x190c213830101e6))) (q (q (w 0x64a0ddc5f5048e 0x1ab43f887ef0e3e 0x6c40c9c3850c7e 0x109c30d81bb103e) (w 0x20dc2fa82470c86 0xc0432c80bb0d26 0xd4c60f82911242 0x1f1c29d883d00b6)) (q (w 0x145428d800f0e76 0x6c434981928177 0x2ec48f881f0ace 0xc0432c873b0f8e) (w 0x14ec41e805b06a6 0x89c28a851b001e 0x54427f805b06a6 0x14ec41e84bb0b36)))) (q (q (q (w 0x145428d800f104a 0x64e09f8bbc8177 0x1fc414a872f02f5 0x96c31d83570fd2) (w 0x11dc31c887a82f7 0x2e5452341bb8ac6 0x3c29d883d044f 0x30640d6827484b7)) (q (w 0xdcc4908be9048a 0x6b609f81f505f2 0x2ee05d825b100d 0x96e0f88285100d) (w 0x9d613e80d10ff5 0x1d741c3870f055a 0x2fc43938c490dde 0xc04079851b0a2a))) (q (q (w 0x1c5414142859542 0x11fc123827d0ff6 0x1ecc34985a7106e 0x35400542958ac6) (w 0x1ba409682cf848a 0x2e74638803314ee 0xa5438f80f702b2 0x1124213861b1906)) (q (w 0x52c48f8aa1050a 0xd3c1aa8353103e 0x14ec41e84cf0696 0x2ec046830101e6) (w 0xd5e007851304b6 0xdc65f88c491259 0x19f423f862d10f5 0x1d941c282ad0576)))))) (q (q (q (q (q (w 0x2a8421382950c36 0x96c32c814b123e 0x20f42b184490bfe 0xaec56a42958a76) (w 0x207c189844f08fe 0xc643858743052a 0x19641b88563125a 0x341c1f5853b107a)) (q (w 0x23418080f306ae 0xa56007825b0176 0x2a8415682af04e9 0x22dc30d8c8284eb) (w 0x13041ce8413157a 0x144019812d01aa 0x1d7c447871902b2 0x9d462783370eba))) (q (q (w 0x133c0d9891f1542 0xc0407985ff04b6 0x91c3168b7281ab 0x5ec0e9883715aa) (w 0x35440f85670626 0x144c5f887230e26 0x196428d8515032a 0x341c1f5853b107a)) (q (w 0x23418080f304b6 0x207c48f827481ab 0x1ab43f482e90b1a 0x35606a85630c7a) (w 0x2341808357052a 0x14ec41e825b0176 0x312c44b400f801e 0x64c41b881f0376)))) (q (q (q (w 0x16c4038b95035a 0x144c12d851b0a2a 0x2fc202dc53b107a 0x6ec2b3817b0e46) (w 0x2e540d68837103e 0x146c28a8195100e 0xd4c12f851304b6 0x2ee29d883d00b6)) (q (w 0x1c5c04f8caf1131 0x72c21382cd0c3a 0x190c0a5891f0506 0x24da0bdc0f3048e) (w 0x31dc43d87f107de 0x159c0d8890d052e 0x2ec079817b103e 0x14ec41e835304b6))) (q (q (w 0xba42f388371242 0x3c2f1805b0522 0x16c1808c1a80b7 0x3c17485e7106e) (w 0x11fc18c8b3280b7 0x18e443d892d0fd2 0x2ee68383710ac6 0x2a8413e82ed0ff5)) (q (w 0xc1678a7682f7 0x14c02b871f173a 0x11fc2d3883f0f66 0x109c30d8c8302f6) (w 0x2a8414284490ac6 0xd3c1aa881f123e 0x144c12d84cf0696 0xc04079853b107a))))) (q (q (q (q (w 0x64e02d8825011a 0x17b44968c490f79 0x96c32c81930176 0x3cc29d883d001e) (w 0x16c412808d0602 0x2ec1a980d48177 0x14ec046883d0602 0x16e12d805b104a)) (q (w 0x3c02d812b1049 0x17941f48836811b 0x20e400785e305d2 0x88a007c08d00b6) (w 0x16e00280b7032e 0xdc0dc81210dcd 0x1c4201bc3010c8a 0x1bd41d7400f801e))) (q (q (w 0x20dc2f2830e811b 0x204c28f87108177 0x2a1a007c00f01ab 0x305c40389f513a2) (w 0x201a095c4cf1056 0xbc4095419386de 0x64e40988070326 0x16c15182a705fd)) (q (w 0xb64256806f019a 0x1c04e885f0446 0x30d45738762800f 0x7c41a588db11da) (w 0xc5453c872680b7 0x1ecc48a8765078e 0x12b42d387fb1402 0x9a41358c3508ea)))) (q (q (q (w 0x90c122800b0306 0x179c003805b05fe 0x1a2c26484c7106a 0x7c40a8859b06fa) (w 0x155440f88250602 0x135c2c7858904f6 0x2a3a003c8371076 0x1df4219805b9a16)) (q (w 0x1c643d785cd190a 0x1d7c3b187b51222 0x148418e88ed0eba 0x27618081f10a2e) (w 0x11dc1e3856517d9 0x26c11987270062 0x109c22288af04d6 0x12417f403198fe))) (q (q (w 0x2401889c30016 0x1aec323866d0ce6 0xd2c1a8834d0d6e 0x131c41a85e7013a) (w 0x20dc0f8868b0992 0x64c003881f104a 0x147441585251026 0x3c41d85210a2e)) (q (w 0xc0402d40078a26 0x4844bc8ca28063 0x1ebc642877d0062 0x23b43af87630e32) (w 0xc618081f1063a 0x164c4bb804d17a1 0x12641e85930f8a 0x163c0af89c30c41))))))) (q (q (q (q (q (q (w 0x191c35d404d8806 0xd2c026875702be 0x207c00380310806 0x145c29088250092) (w 0x20f40c9882b1026 0x3c41d851d0a4a 0x182c47f8426800f 0x139c5458a410a72)) (q (w 0x12457180068093 0x14744158513107a 0x3c41d85251026 0x57c515800a800f) (w 0x4e455c8b51180a 0x133c4038c17020e 0x11d45e9887a8093 0x187c21f86830c5a))) (q (q (w 0x1360a58555148a 0x24441f985c307ed 0xd2c4768aa70ebe 0x1bc3fd848d14ee) (w 0x2c119849500a2 0x1342718b5f0786 0xa0c34582cd106a 0xc0412387870296)) (q (w 0x291c2fa804903e2 0x1f4c40f831d104a 0x2a243c3800a8093 0x207c02484e7166e) (w 0x1c35487d30daa 0x204c2cd837d0a26 0x20ec28e882b0a4a 0x8246224007801e)))) (q (q (q (w 0x1f2429487fb00f2 0x20d41ae86050f0a 0x133c4038c170d16 0xaca026c839063a) (w 0x325c1e384790ece 0x1f341c382b5075a 0x1eac3d687651222 0xa3202dc34d0f66)) (q (w 0x30f41d685551956 0x16a04dc8290b4e 0x16e41588370176 0xbfc4e184d702bd) (w 0x16c12386b70b12 0x1d941c383ad0892 0xd441a6809b0f66 0x225c018883d0696))) (q (q (w 0x7c441c848b063a 0x20ac412804d0602 0x26e1238a7680b7 0x2a9c04ec605061d) (w 0x20f4523809b0696 0xc0402d881f146a 0xc74412804d03e2 0x137a026c8391056)) (q (w 0x225c41e87f91386 0x29cc5d9405b89ce 0x207c0a18a570b26 0x1342738b3700b6) (w 0x20ac40980070db2 0x149418e85210a2e 0xdf4289883b0a3a 0x312003c00f0b36))))) (q (q (q (q (w 0x11f41b68351069a 0xc044b6884c801f 0x16e0798326809b 0x1ab204dc355183d) (w 0x218c2ed862d0f32 0x2d645b384370eb6 0x318c123881f06aa 0x20ac18e88070602)) (q (w 0x20dc2fa80071062 0x1c4441d81950d26 0xadc04e8934818b 0x1b4c19d87fb03da) (w 0x144c35480c51072 0x1394403830106fa 0x20ec00388311056 0x2dc455409d8e22))) (q (q (w 0x19ac0478347018b 0x2544014895711d6 0x8441ee8c1108ea 0x1f245ec87fb1722) (w 0xd7430287850eba 0x20e4266868b106a 0x15fc65f84db19a2 0x20ec18e809d107a)) (q (w 0x99c27288250e22 0x20c41be85131056 0x2764038301000e 0x20d441281051a1d) (w 0x1fec160840b093a 0x186c2548ac70662 0xe2c3bf84271192 0x25620c9c6c90602)))) (q (q (q (w 0x16041f88b7901b6 0x1fec2bc821105b2 0x201c0798301109a 0x20d41d18473032f) (w 0x64c27588250d0a 0x52c05041ad900e 0x1c6c38e87070ec6 0x7b415b884d0143)) (q (w 0x304441287fb1402 0x247c2db84750752 0x6c6180858103f6 0x1fc4156871f13ed) (w 0x25c2aa8b130fd2 0x161460884270b6e 0x1343fd821107ba 0xc042e9862f0bd2))) (q (q (w 0x92a0dcc82501e6 0x17c427d8be709b2 0x1cbc01b41bb848e 0x233c3c9822b0eca) (w 0x6ec41a83a312b6 0x9743b7852f0a0a 0x15f41f8892d0852 0xc0400388310aaa)) (q (w 0x20e434d86a901e6 0x258a01bc82506aa 0x26fc61083c3023e 0x6a42db842708ea) (w 0x258459141bb8422 0x6ea0e5c301109a 0x72c3fd821107ba 0x1a1441a835d0746)))))) (q (q (q (q (q (w 0x20940dc8837006e 0x36c0798301032a 0x20e40d8881f06aa 0x20c4403809d035a) (w 0x2dda0dcc513000e 0xadc13e87fb0422 0xfc43f483a9055a 0x199a0ddc5550aee)) (q (w 0x1f3439b842d086e 0x1fa43b085030ae2 0x277c3fd82b7121a 0x65441885130376) (w 0x17dc536422386aa 0x88c316862f106e 0x6c440f80db0372 0x20e434d88070602))) (q (q (w 0x1c418809d035a 0x266c37e41b98a26 0xfe416587150082 0x295c0e2800a8447) (w 0x2bc15481c58c62 0x12ac134424b8422 0x6bc0be817f0232 0x25c15f8921139a)) (q (w 0x247c608824b084e 0x23c005424b8422 0x2ae10884650156 0x1fa43b087cd0839) (w 0x2aa12dc355121a 0x25c21340ab8dfa 0x84460880ab01a6 0x16040e2425d8dfa)))) (q (q (q (w 0x1c5413441c583f6 0x6bc0be817f0dfa 0x2bc4908427012e 0x52460881c5015a) (w 0x282056c91f03f6 0x7b415b884d091e 0x7ec05687fb1402 0x209441c83010b02)) (q (w 0x25d408f85408143 0xf6c4cd80ab055a 0x84460885bb084e 0xa740028118815b) (w 0x25c21086fd007e 0xc0460880ad17b6 0x84412380db100e 0x1c7c6518154800b))) (q (q (w 0xf343bb87711782 0x1ce43cf876d0836 0xad415882610e16 0x316201fc32b0602) (w 0x49409088c7103a 0x96c4ba875d0c6e 0xd741d1803f121a 0x133c2808685106a)) (q (w 0x6542e988250d36 0x3cc18083551a0e 0x28406d881f1072 0x6b40dc84eb148e) (w 0x144c0038831100e 0x25c4486403f813a 0x143fd82b7109a 0x36c1aa8037007e))))) (q (q (q (q (w 0x209452380a1103e 0x6b441c81b909d6 0x65400388310a26 0x27407984bb0602) (w 0x12bc4d04005900e 0x1fec0b8884c806f 0xfe412831d0602 0xfcc356844d058d)) (q (w 0xc7462d87710fda 0xe741d1832e815b 0xa2c33e862d015a 0x5f453b81af0696) (w 0x84028800b0786 0x1c54255809509c6 0x16040a583f9048e 0xb6425a80b9104a))) (q (q (w 0xfc52381490bea 0x1c41881fb006e 0x1441d86590a26 0x3cc1a08807013a) (w 0x27418e86a9100e 0x304201fc0051076 0x20944c587fb0af6 0x16040fd819f0b76)) (q (w 0xc0400388310a26 0xc74403809d01e6 0xfc36988391076 0xfe354837d000a) (w 0xfc40f80db0135 0x274002883b063a 0x14cc2134005900e 0xfe0fd81150d86)))) (q (q (q (w 0x1afc5278c8d03c5 0x15ec2bf84630cfe 0x3044111409b83f6 0xc04412898b0ff6) (w 0x20e40fd880701e6 0xfc04d883b063a 0x171c11d857f0af6 0x274289857b03f6)) (q (w 0x1c4188005107a 0x14ec47a883a807f 0x20943fd884d0e2e 0x201c18085351672) (w 0x174c1e640ad8afe 0x118c3b6841b08ea 0x84436f879d0b76 0x1fec02c805508e2))) (q (q (w 0x1dc40e589691472 0xd7408283a30e2e 0x1a1435f8825106a 0x654267869b030e) (w 0x15fc40380f30602 0x207c06d80ad1072 0x274002883d007e 0x2be28980071062)) (q (w 0xe1c0aa865d02b1 0xb143ae87170702 0x3cc1808825022b 0x13420a4c31d100e) (w 0x20d430185fd0772 0x1fec005899f067e 0x13ac4ef8acd185e 0x20e4057883b0292))))))))) (q (q (q (q (q (q (q (q (w 0xfc40f80db015a 0x274002883d0afe 0x20c428988070602 0x327430a4005800e) (w 0x23e410684ed07e2 0x20c4002803f913e 0x4fc3584005800e 0x2b6193881e813b)) (q (w 0xc6c2bf8581107a 0x2be409880701d6 0x20c42958c631055 0x5260028813000e) (w 0x23841c5877f084d 0x5242af41718d92 0x20ec295882b09b6 0x204c40380eb02e2))) (q (q (w 0x1c4188005015e 0x1d745b341498a26 0x5c6180831b18b2 0x20f433f834b183d) (w 0x1fec4b5881f02e2 0x20ec62c8717109a 0x13ac41588250a56 0x18418d814909ca)) (q (w 0x2bc40988070602 0x144c0038831000a 0x304454888248293 0x20920b8c5b70b8e) (w 0x1d7c38c884d1492 0x5c410287fb17b2 0x20ac0a584e11842 0x3ac180831b18c6)))) (q (q (q (w 0x2be0578813100e 0x201c075831b015a 0x1c41880051026 0x2b60a488390a26) (w 0xba407583010339 0x20ac412852b1076 0x201c05684e509d6 0x1c41880051026)) (q (w 0x19fc495882a815b 0x5c6180831b0d0e 0x20ac3458cfd1069 0x20f40b8883b0a56) (w 0x3ac0a48839015a 0x20c440380610602 0x14409831b000e 0x2b610b86ae800b))) (q (q (w 0x100a0a4c2270009 0x12bc25484270d12 0x20f2054c0a90f02 0x140a4817f970e) (w 0x54a002c0071062 0x1e38b877107ea 0x52662e8b650195 0x1a9c5ea80dd17e5)) (q (w 0x52c0fc839681bb 0xaf4541419586c6 0x6b63e68648833b 0x110c4f58a0f1151) (w 0x207c0fc83630296 0x6be19e85550ace 0x20d441c848b19dd 0x110c4f58bac8373))))) (q (q (q (q (w 0x71619e81f906c6 0x91c11f8bdb00d5 0x2094102ca4703c7 0x76c07981b90447) (w 0x1a140d781c5103e 0x20ac28f8813100e 0x1441188310d0e 0xcf416b8084835f)) (q (w 0x144c0d78b2f037e 0x1a1c415851f1026 0x21600288231062 0x204c0d7cc0d09f1) (w 0x2a620dcc8230a3e 0x6e40df8b6d04f6 0x147c4098085107a 0x20c428986871056))) (q (q (w 0x207a042c0051046 0x144118567032a 0xd120dcc5251026 0x20d43028c6718a2) (w 0x214c12389930d16 0x235434987a9106e 0x207c3fd81db0922 0x208c0dc8195049a)) (q (w 0x20ac28b8521000a 0x20e429288130a3a 0x21440386d11076 0x80a0cac6a91062) (w 0x7e43c1808f00de 0x7160fc84428373 0x20943fd8a010fa9 0x91c618856e83f3)))) (q (q (q (w 0x80e34988370bea 0x270c4f2422785ae 0x2f6a113c2270477 0x208c113c2271846) (w 0x139c59b423f800a 0x6160c28abc84b7 0x16e20cac23f0329 0x1164229835d0ee6)) (q (w 0x50c0dc8575104a 0x1a2c41c84cf0366 0x1f3436041438aaa 0x152211fcb610e36) (w 0x97e10782d5011e 0x201c1b2823f0ff6 0x8fe34588350c0a 0x1c7c3da82e502a5))) (q (q (w 0x280452a87d10f92 0xfac34588350c0a 0xd7411f836504be 0x8fe3458839100e) (w 0x1fec0f78a0b0781 0x164c1b581b90286 0xd7441c848b107a 0x50e345825b104a)) (q (w 0x15943be8ca3047d 0x2094245800d0aaa 0x207c0ed883904b6 0x2e40fc41b9900e) (w 0x1c9c3a0844b0572 0x2ac414b826f0dee 0x1eb442987cd18ce 0x6e41e085a70f52)))))) (q (q (q (q (q (w 0x208c0a1881f03b6 0x145c2908807000a 0x20d43028195107a 0x20941ae88390916) (w 0x1494409868b04b6 0x21441d851d1056 0x20aa0a1c5131062 0x50c3fb41b98d16)) (q (w 0x144118195107a 0x7be36288088287 0x21441d85251026 0x65441e81431062) (w 0xca2042c0051046 0x4445b2802906c2 0x99c3ab8b8b16ba 0x50e10984e50b6e))) (q (q (w 0x1a4c41b82471085 0x6562be857702be 0x176c12883db1755 0x20dc2f882471126) (w 0x7e641e82390d26 0x270c3498619106d 0x8fe41e81f983f2 0x1d644cd8041191d)) (q (w 0xb5410984250156 0x5342fc803a8157 0x2eac304414d85aa 0x2f6c2ed83db0016) (w 0x96e12388930932 0x198c23a862f0799 0x97e047806f01a6 0x2bb2130c14d0015)))) (q (q (q (w 0x6e2137cbdb048e 0x7441d88130a56 0x6e604280051046 0x144400f8c89084d) (w 0xd6c164818b049e 0x91c4de82f7191e 0x30bc0178693106e 0x318c27285130eae)) (q (w 0x20ec409852b1056 0x2140028823003a 0x7c164824e805f 0x89417b8c89191e) (w 0x2f6c1778c690016 0xfc43498c23106e 0x269c3f386f5005e 0x20ac27281b9106a))) (q (q (w 0x204c29580eb064a 0x7441d8839107a 0x201c04280051046 0x2ac004800a805f) (w 0x96a055c213029a 0x11d4424414d8be2 0x181441b80ab0c5e 0x2ae41c801d1076)) (q (w 0x13745ed85b304c1 0x97c4e180ab048e 0x1fec3b582d5049a 0x1f2458b8b23192a) (w 0xd741d182e70ee2 0x20ac10984cf07d6 0x20d430285130286 0x14411801d1076))))) (q (q (q (q (w 0x29244df40ab9072 0x13ac5a18b0d084e 0x144c11f80ab104a 0x144118213107a) (w 0x1dc459187fa8157 0x93c1d182e705aa 0x444015801f1056 0x84c00e883b15e2)) (q (w 0x27c08c8338803f 0x270c4f38c9109ca 0x20dc1238bdb003e 0x201c41c835d0d26) (w 0x8fc11188350426 0xbc055858107e2 0x144118807107a 0x271c411401f810a))) (q (q (w 0x7e00f8085000a 0x62c185835b0729 0x109c4f7851101be 0xf5c2da877f0952) (w 0x14ac41584e5040e 0x7441d85131026 0x208c16b80850d9e 0xae44a801f000a)) (q (w 0x7c0028823010a 0x2ae57d8b0e805f 0x1a0c30f824705b9 0xb5c3678bb30bea) (w 0xfc425480051046 0xbe042801f005e 0x214017857f0055 0x7e00f80051046)))) (q (q (q (w 0x128a015c011103d 0x20dc0028823110a 0x10841af829e805f 0x2c4406e82c90c52) (w 0x20f4443839b168e 0xcf441b802f0d26 0x1c4428f88130416 0x208c41885131076)) (q (w 0xbe00f8751000a 0x2cc05886550bc1 0x58c12483e1009e 0x221409c84151832) (w 0x208c105833d0a26 0x204c015801f000a 0x1441187110a3e 0xbc00f84cf11a2))) (q (q (w 0x82c04e88311076 0x7c388851f1026 0x20ec41880051046 0xac0de80d48057) (w 0x14411801f1076 0x2ba400f402b9062 0x305c083820b005f 0x1474292882b1026)) (q (w 0x54426788310056 0xae0028823003e 0x13b409e85cf0d69 0x30643d18af4809f) (w 0x20ac29588130206 0x864276802f009e 0x7c015801d1076 0x1c42002c0051046))))))) (q (q (q (q (q (q (w 0x20d43d4888f0fd6 0x1a140f188251262 0x201c40981e5000a 0xbea00fc8311072) (w 0x1ebc659402b9386 0x6440a687e503c6 0x20e40f280050d52 0xbc4f6883c805f)) (q (w 0x20c4123801f1076 0x193200fc8071026 0x221c5ee8365140e 0xdf434d8693107a) (w 0x2092017c01f106e 0x5dc3ef404f90ea 0x66463983430852 0x1ca43db87af04f6))) (q (q (w 0x1f9c3f087e50d76 0x181412183330ca6 0x219c41a881f05ee 0x13c1f5868b0cee) (w 0x20f43fb8365001a 0x794002882b0d26 0x20e4192883701d6 0x22c2838704810b)) (q (w 0x124413b80170332 0x2bfc4c78729090e 0x2145ab8ccf1a3a 0x7c017883b064a) (w 0x20c40f28839000a 0x7e403881301d6 0x207c1a181770e19 0x10d41d586770ed2)))) (q (q (q (w 0x1ebc478819918e6 0x1f843f287290f6e 0x20f4199822b0fce 0x20d434986050f76) (w 0x20dc02783eb0d16 0x12ec07581e5000a 0xb243a5402f864a 0x334a042c1c50296)) (q (w 0x207c0ed80f3000a 0x6bc41e40b1810a 0x201c343882b0162 0x44a058c01f1062) (w 0x2a7c2fb8a450b16 0x2d8455b85b88167 0x212a05cc8250172 0xb8c0a940d58b1e))) (q (q (w 0x35417c80b9023e 0x1fec5008a6f073a 0x1eac2a1871f1222 0x13c49883110f66) (w 0xd9440580bb104a 0x76c41b8693107a 0x1441c8085103e 0x219c29c815e809f)) (q (w 0x20f43fb804f09ce 0x2092027c8370d26 0x154c3fd40b9929e 0x1a4c41e80f300ca) (w 0x1960028839106e 0x2e403285551475 0x14027882b01e6 0x21440f81db1072))))) (q (q (q (q (w 0x20d43028858809f 0x20e441e814d0ace 0x13c0ed8005181a 0x2c441d8085103e) (w 0x7e4188807003e 0x13e17e845f0729 0x3132032c14b06c6 0x323c0df854f0a16)) (q (w 0x89430388348163 0x1bc12b824f0bf6 0x13c51089c30486 0x209427f80b1072a) (w 0x87c343882b106e 0xb5c1be8b2f00ca 0x323c662404f938a 0x1f41dd82d30486))) (q (q (w 0x2c616b85ff0966 0x87c058881b009d 0xdf459789c500ca 0x2cf40cd404f85ae) (w 0x1ca4240848d0e1a 0x1f9c48b85590ac6 0x2c6192819115fa 0x10c25680930199)) (q (w 0x270c0378a6104f6 0xd940f3821f05f2 0x264441e86c51002 0x20ec16b87c1103e) (w 0x204c0758831009e 0x10e002801f100e 0xb5c1be8b2f00c9 0x18c010404f803e)))) (q (q (q (w 0x15bc4e28251043e 0x13c2fa82d7048e 0x942010c01f0086 0x1f9c37a8247183a) (w 0x8441d83250322 0x204c07580430bea 0x7c16b8831100e 0x1b34119823a8043)) (q (w 0x6940d381a1051e 0xe5464781bf0c3a 0xdf419e8b2f138a 0x10e010801f05ae) (w 0x1fec500848d12c9 0xc8c39c404f904a 0x47c1c44063862e 0x169c3d9871f02a6))) (q (q (w 0x21440f81db0ace 0x20f43fd8a01091a 0xaa032c82503de 0xa3c41b8233048e) (w 0x150c64780950d26 0xae0f7883d05ae 0x8143458a3b1055 0x2164301802b00ca)) (q (w 0x20f455183110ace 0x21440f81db03de 0x28c0614065800a 0x328c3818063002a) (w 0x2094500848d16c2 0x3bc17187fb03b6 0x543458204802b 0xac03280f31056)))))) (q (q (q (q (q (w 0x1ecc301871f0e12 0x2a8c5ad88590622 0x207c2b381db000a 0x560f7883d010a) (w 0xedc21283cf14bd 0x20ea015c6dd00ee 0x7c0108043002a 0x20ea00ac831100e)) (q (w 0x2c1c41d401f8d0e 0x1f643d488530d0e 0x208c4188839104a 0x24bc4154021800a) (w 0x1f643d4888f0042 0x208c41c8005104a 0xbc41d40219062 0xbe40380b30d0e))) (q (q (w 0x1a1c41d8d1b1815 0x20d4017881f0f22 0x3ac41c80050d16 0x2cc4497402f900e) (w 0xc6c075802f1056 0x20f2017c807000a 0x1fd42aa8ced0fe6 0x1d943d7827d0b46)) (q (w 0x1f9c3f284870922 0xc743028ca7124a 0x139c41d86d9106a 0x265c00286870d16) (w 0x20c4411883903e2 0x294455485a28087 0x1c7c3b187b30cde 0x1ea468640638e3a)))) (q (q (q (w 0x4538805f111e 0xcc37f86e9025a 0x223c0788c608003 0xcc000866f0eba) (w 0x7c40318159173a 0x3cc0f88cd301e6 0x4c4478c608003 0x1c5413940138f52)) (q (w 0x16a43fd847500bf 0xcc02880131a1a 0x164c4b78b9d02b2 0x1426781b30296) (w 0x3a031c83d01e6 0x7c452885a9146e 0x2e742cb8158801f 0x1d9438f86f5111e))) (q (q (w 0x207c00787b30f52 0x20ac079800100c6 0xfac01788130086 0x1426788390042) (w 0x5441181f1132e 0x23f2000c831100e 0x34645be85a30a46 0x1c7c46387630f66)) (q (w 0xc6c0f887170e3a 0xc06b8872801f 0x56401980590043 0x7c43c8800f0b8a) (w 0x7a007c0eb0636 0x8200fc7170d3e 0x156a010c005099e 0xbe2d185230d72))))) (q (q (q (q (w 0x1d9407b8ca116f9 0x484375802f0f66 0x56401980590042 0x7c4002801f0b8a) (w 0x265c41180eb0636 0x20f42aa89ba8043 0x133c00785a3183e 0xc6c58181f1000a)) (q (w 0x8441589471076 0x5441189971026 0x20940008831100e 0x168c21785a8801f) (w 0x1c7c42987630f66 0x29ea010c7170e3a 0x1bc2138a5700ba 0xe340fb80d10356))) (q (q (w 0x4843ed402f85b2 0xe140aa8159052e 0x2a4c3d987650e3e 0xd542b38b5b0632) (w 0x122019c1f1112e 0x1aa4343883b0daa 0xfe2021c8311046 0x155423a881f0e2a)) (q (w 0x23b42d185a9036e 0x5643ae87a900a2 0xc7402786ef02aa 0x12600281f10042) (w 0x16a43fd8475005d 0xbe2c980051292 0xe1c39e8a630b79 0x1ea43b2885311da)))) (q (q (q (w 0x140d9802f0f66 0x14ec41d831d03e2 0x6dc688402f907a 0x1ae41b480310efa) (w 0x7c401085a31802 0x1f6c65081568063 0x23b41c38a6306a2 0x1ecc3d4876510a6)) (q (w 0x394017881f0062 0x8402480e301de 0x20f429d883b063a 0x7c44cb80050086) (w 0x209432c88311046 0x27841ce8cca8043 0x2a542138051012e 0x30140fb84a1081e))) (q (q (w 0x20f4019881f0296 0x251c027883b0a76 0x8441584ff01e6 0x208c0f88997000a) (w 0x3c41286591062 0x3e40380150002 0x1a1c52d884f1075 0x863c8881f0296)) (q (w 0x14452d83df04f5 0x7c2e28159023e 0x265c2738021107a 0x7e075882303e2) (w 0x7c4158b31097d 0x208c18d8997000a 0x61200fc5ff01d6 0x2c26f81010cb6)))))))) (q (q (q (q (q (w 0x139c0158a891386 0x1be2010c01f1026 0x167c2158aa903a6 0x13142d185a91466) (w 0x1d8c3d9826d19b2 0x1c7438f88c7111e 0xae07981f10e2e 0x1d9407b8aa90df1)) (q (w 0x16a43c984890182 0xc0098a710b46 0x2e740ac805300ae 0x6cc48f817b0056) (w 0x19640f88005099e 0x251c41d80f307d6 0xc669881e8007 0x251c41d853b107a))) (q (q (w 0x14010882b01e6 0x204c41181f1132e 0x201c000800f003e 0x21a000c0151062) (w 0x123c33086370c6a 0x1bf40a2826e8007 0x11421d400f89ca 0x3c064846505de)) (q (w 0xc3fd821b05aa 0x20c3f187cd104a 0x318c40f81d10336 0x1ca440380eb0dea) (w 0x20e430286a50fce 0x400e883b064a 0xd941e94003800a 0xc41e86c7181a)))) (q (q (q (w 0x2094345883506ba 0x204a001c0011026 0x400e883b139e 0xe40380031056) (w 0x14fc27281950285 0x203a007c0030002 0x1394007883d0afe 0x20d2007c0030002)) (q (w 0x1441e878d03f2 0x20e4000801d1076 0x208c007882b104a 0x4411800313f2) (w 0x20dc0a681e28007 0x208c41e80030d26 0x174411e862a8007 0x2007c5fd07f6))) (q (q (w 0xe4118003138e 0x2ac30f85f50d05 0x1d5c64883f10b5a 0x13941eb82031386) (w 0x208c00182d70d9e 0x288c41540138002 0x1a843f0889d0026 0x22544098325000a)) (q (w 0x208c00e883b0006 0xaac16d40138002 0xa24145803b019e 0x1f3c1cc8363191e) (w 0x5636784b50436 0x4c41e83651029 0x4e41180030002 0x1dc12c860f1711))))) (q (q (q (w 0x324200fc5ff0016 0x7c579814505a2 0x4c27585ff101a 0x208c00186cf05ae) (w 0x233407340038002 0x1d3c3ae866f05d6 0x5c441e40138602 0x1c5c0ac80550026)) (q (w 0x14343882b0e9e 0x20e441283010002 0xc6c40380eb00c2 0x23ea009c0031026) (w 0xc1c39c8733045e 0x66c4d283810562 0x2414379875d0332 0x4c41d874d0dde))) (q (w 0x20e418080050b82 0xc6c40380eb00c2 0x1faa009c0031026 0xc0400287111662) (w 0xc6c40380eb104a 0x8641a80031026 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123159731961909),(1,118207701057589),(2,14429167669),(3,69124359008093287719386479119648849928),(4,8486502191234996043923),(7,623994323798536166896672473221),(8,869278846426882079),(9,72543998754047390974672949),(10,1085491218207867025),(12,517280375533245178278031942573379220029446),(13,16979255381),(14,16980385985),(15,72846082639502609317249158),(16,76472970774306788373364789),(17,12953264180),(19,4362502177),(20,544758907139040309621623595156),(22,42374254127145054174094781972322197657),(27,72846082657524706085961887),(28,124824173590529663033212935),(31,123709487816857),(32,569512871704852527901645709457),(34,113260906135695),(38,2292184663456489126837916851707921),(45,38386531012023971605635097),(46,631416521322206814367288270989),(47,67103057550305244851871880),(48,85772108046369),(51,8486470657788246958217),(52,7969898769481171411079),(53,13490077833),(54,7231862353554964619397),(58,118211795820697),(61,70125556787483128968192145),(68,77077581258067244876169369),(70,1950094376336334873),(77,77078356133921526977388701),(78,972895727750717593),(80,23112671044177022103863829175020459137589745983513),(84,9408924968811891458263),(86,1013428673683046545),(87,306290688380261538969752924923039008170037),(88,172884213550892413336200724668893332930564),(90,84631891314590653417201684),(93,126458132308073),(98,4178607229848778032986527452151857),(99,67103315980363761965514824),(108,626470506219336878835113705648),(109,86871619674145),(116,9408979018055069393053),(118,85772108210197),(125,84122639949876),(127,14020088499305101885472),(130,15385039467770274029593),(132,84122639835188),(134,968387732828315801),(135,86321663090740),(138,170159960286686545076024678638564403257364),(139,9445818463005751959728),(141,954848892909838389),(142,16980295892),(148,28412966823206172338888711),(149,1035946125217660952),(151,314474552489378214395135647773),(154,37782510945678763281874961),(158,972895731307454599),(163,1040442025512673415),(164,569512871704780454913102643334),(167,7895918115861831000198),(173,77077876473541812339351705),(174,2072663),(176,77380587489735545162416285),(178,16175128751),(188,123710025072799),(191,123709487784062),(193,842259452048605331),(195,9408979012007419896009),(196,77077876451015018109141140),(198,123709488226505),(201,344405802881449665344444808871273174573081),(203,381158292675435629526746903036194372198453),(206,140750441906351),(207,9445746393866438967453),(212,8302034751047588880529),(214,15680799877894595280944),(216,2821350558302504088943238151132765438500839449),(218,8191322756456647934024),(221,2509137402433068120333685605709561099490623520),(224,1148544913002537113),(225,5111761502976050173704969630416949),(228,631421964071209484638166966429),(229,2292169802433177314729362316271633),(230,2535516627715366454932409401204761),(236,9445881507353758081184),(239,12987016787981905420305),(244,532378598022481770165897535521),(275,132505581133951),(280,11611185204),(283,11074052148),(293,190088477602652078599229562403551464483046681646080053),(302,8302016714655625527441),(307,123709488275657),(312,631421964071191470239590359193),(313,8191129075284660371601),(316,107605171312670934074556420),(317,140202699579596),(318,13490003984),(319,860291443683680392),(320,130307698565256),(332,1148550411231879340),(333,563003286044024861),(334,515045321926098099812703469702),(335,633902377990588229915770339516),(336,1433750),(338,76775645059170552631640265),(352,16174760113),(353,34155733495837676966182929),(354,15385147543165073793044),(367,4612172460519565484064),(376,118210990153881),(377,103365100077108),(399,3568289391725673228923721456773650053750579225),(406,103916399468596),(409,14020088505352818434077),(410,106115556941876),(413,77379554481080116186423441),(415,37783101313542317509124113),(417,106389641527147772424486943),(419,1135012671898640437),(420,8486475169636828897427),(428,4648863265240255922206),(430,131956697014345),(435,7969862721992052097160),(439,140203907670169),(447,1148524018523152436),(452,1228927),(453,9445872500154771898583),(454,1148538315798208669),(455,1148548761762930849),(456,8892371098750474723463),(457,76472491059868486251831449),(461,9445881489758954430617),(466,111225344864161882050142255),(468,123709689569481),(470,34155475169369098644045873),(474,631422266302691423640610218137),(479,959378884239335556),(480,279807698323500492044639010848),(482,3579060206902842753046),(485,14610330248874213908511),(492,8560257634635324358809),(494,68010194893611054184792209),(497,15503704214),(498,1148544913942167752),(499,123709353894041),(500,127558852731081),(502,139103322218702),(512,122416726180704993461665823),(515,118761685328007),(516,77077212075464699019403396),(519,72845824132860907231518856),(523,70125999572398989697589393),(527,224306412503116),(544,574473095154568256077478568134),(558,1022572628404580881875769827342),(560,1148541614467653782),(561,631425893449107672498221351069),(562,7637744768020833730696),(566,126451421356105),(567,8892344039765556920453),(568,1787969185918369801),(585,33853243727977340482420752),(587,10809931654726976323588),(591,972894628239057032),(603,4868332968512300235693847414374533),(604,1148528416569663641),(606,37783101291044113534853193),(617,10268893321),(621,9408924968812025667797),(644,1860038329325281306),(646,995397782834741403),(647,140203235991702),(662,29017651170518961356374044),(664,9335065932723656401095),(666,9408924968811555791005),(667,139103053717710),(669,1148557009375387805),(670,8322211925),(673,869299194304897169),(675,70125999545371894375547016),(677,9335025395928023670917),(678,5760590610671907195186558450008095),(680,1135030266232430748),(686,309517654655852341340592898077),(693,1837538473331490847),(697,38084705520614419095715870),(701,123709756268701),(714,9408879922918737567889),(716,1071983720276877513),(720,123708548292761),(725,633901773564549398249499918496),(735,96768030285959),(748,77077876473537961296912534),(751,309517654212968340239942066196),(757,103364361756724),(771,31133566511757490439618580),(776,37480832969667857997201452),(807,574474001627504458328219648134),(808,53171411904632793078487695568817668100),(824,34156250045217882449068076),(826,2072790),(828,1013429777355866313),(829,9408920467961378234521),(831,1148557008301646014),(832,37783101282021518969634833),(838,1876020),(839,1744948),(840,12986944727638753157151),(846,1878069771674361948),(849,30528956027997586176090129),(857,47834460495901),(877,213856219611140),(880,218254266122244),(881,77077212197062438848536726),(882,7969925795479465107591),(886,229254349103172),(887,1878034033720860692),(888,15532626928410053623816),(890,3547445),(891,213858904293420),(893,2656412220204165152772),(902,213861052039244),(904,2072660),(906,7674624744820420255880),(912,554662426678370931948009996436),(914,309519165702374330993159118865),(916,3547421),(917,72845344589564887233036424),(918,1040455223679312073),(921,3252517),(922,14429839513),(924,217707194990636),(925,222657145061452),(930,1148543813423792215),(931,11843489769653738348552),(932,4612068855185596981273),(933,11544027286),(938,3350841),(946,3547457),(954,3481929),(956,10268893316),(957,111225787599526599590420497),(958,217709342736460),(962,1878069771674361916),(963,117108659953811),(965,12580972226334580670496),(966,4612194980716792684617),(968,4685909879623765975069),(970,29319919505397767626555414),(973,140203706269868),(976,1148538315932745878),(977,118207768879236),(978,140203907678439),(983,3514721),(984,34156139369260889183625233),(987,3449189),(988,3481957),(989,309519165776233357734404456468),(991,1085495064552153221),(998,3481969),(1006,229256563884092),(1013,102762421323924269040902169),(1022,1085495065156059188),(1025,6493974577307047788679),(1026,127556033757348),(1035,1148536115432759449),(1036,959350843269857414),(1040,9408807863675432198297),(1044,12987016787981033013279),(1056,95118292983860),(1058,563009333223923732),(1059,140200686117036),(1064,122060220833945),(1065,3416445),(1066,37783101264009320020279328),(1069,140202833617055),(1070,10268852361),(1072,1148536116774953113),(1074,1013428127551529110),(1078,1013428674085724296),(1080,9335137996365679403184),(1082,37783101264017566357487648),(1084,29319845709414272392757277),(1087,968391028141875336),(1092,1040449724912705683),(1093,140198873915542),(1094,17114062998),(1095,3416405),(1096,68010268698602297355395217),(1098,132506252222621),(1099,4685909879624235917343),(1101,1040450275608436886),(1102,3449173),(1103,123709487833241),(1105,9408812373322373521543),(1106,29319845709414273399390228),(1110,67101249760377172994998414),(1112,2072628),(1113,1228935),(1121,8560262140434176327816),(1129,2924885),(1132,118210453405843),(1133,17114325164),(1138,72846562326919316090921136),(1139,19647258416734943349751828),(1142,96718677692073663508422681),(1143,29319587432472646057697300),(1147,4612100396326712680473),(1153,7969898769480768733329),(1155,37782326356634788933599264),(1161,257522661590296898781246423072),(1163,4612122918174146920480),(1165,12581147876616525348872),(1167,1139531116677685405),(1170,37782916796576829731733536),(1172,70125999545369695016329352),(1177,176480005750844),(1178,37782916652441848634540064),(1180,1753215),(1181,1531279404817883209),(1183,37783101282028116576018457),(1184,37782326446708430479990809),(1185,103915527053364),(1187,4612122914324849532953),(1195,1148538865956675741),(1198,574474001996506921287833665669),(1199,76473450434700800018800841),(1203,1265562078530797588),(1211,140203706269855),(1213,1013427027905290373),(1214,18135953568264067204956180),(1218,62870046267194771252543621),(1219,3579051200252807127069),(1220,37782510954696408232853535),(1221,279796514173050885457527865361),(1222,186926976696405),(1223,4612100382582011887636),(1226,5111711971772292256281481385705525),(1228,96718234826099057001496593),(1230,4612172440176251281428),(1235,1711436585461653564),(1236,37782916828106975731023932),(1237,96718234970215894479208465),(1238,68725181423645),(1242,23576857594774246954082331),(1243,227806659411078104409348145160),(1244,8191345273908451582099),(1248,118761685827731),(1249,14429642884),(1260,18135953568264067473416214),(1264,227806659411186194648897060872),(1265,972865490711134341),(1267,1040450275607986308),(1272,103363288014900),(1274,8486470664937689784454),(1277,1085491218207735860),(1280,109960826658825),(1281,62870636594538024132477063),(1282,9371810785588952809630),(1290,17114169494),(1292,12581062299976127127581),(1298,2535581005434108737882547497992209),(1299,140754602934335),(1300,17114063001),(1302,968361341596360756),(1303,14429986846),(1306,140754602877087),(1307,12986944727088862855199),(1311,111225344855152481691770897),(1313,1148544913673740489),(1314,122609976574111),(1315,1884287),(1316,118210990497919),(1318,62871559003799304453374097),(1321,12987070831176964505632),(1324,140754602934431),(1326,1148557009375387855),(1330,1711436584052072507),(1331,972861642084778116),(1334,1071984270166909129),(1343,435580206485018546577456777859201274888201),(1353,38387453493361539474243616),(1355,14429642782),(1357,2109568691251464602314677927723016),(1358,70126220906301878401376392),(1360,132505782591689),(1363,37782916652445147639250976),(1366,436900846605934617),(1367,17114521759),(1368,111225787599528250737033264),(1373,1842001386330562566),(1374,981902929958609095),(1375,70125667467949770584162437),(1382,999917878962102407),(1384,1148557009375060127),(1388,999917878961758355),(1390,1556655),(1392,1148550411634417862),(1393,17114734823),(1394,99135754595081671299113028),(1399,14429962393),(1403,14056855885013754445856),(1404,309519165776233375327597371445),(1407,37782510954692559136620573),(1413,68010268698602296885616785),(1418,71334740884036637108084869),(1421,12986944724889504325663),(1427,12544240884268099248148),(1430,227806659411186194648897077268),(1439,1148545463832142025),(1440,314474552304843223513530892319),(1442,10671546500),(1444,7969961819875954598036),(1446,123709890928846),(1451,237502900961340),(1459,96718751334932021088870425),(1460,968358592548855860),(1464,1148541614803345562),(1466,111225344864159680946511889),(1468,72845344589573134576918664),(1475,140202833797273),(1479,118210990178457),(1480,68010268680586249578455185),(1482,15503909017),(1483,972885831676248197),(1491,65289853509024612403519621),(1492,77078356133924276428005582),(1495,4612172460519766794272),(1497,2080998),(1500,15504023750),(1501,131957436235919),(1502,1228863),(1503,8560262138234951213137),(1505,12953559092),(1506,1761415),(1509,1148538315999994006),(1511,1878069770600488980),(1515,72846304000439192561197189),(1516,96718234826097957221376017),(1517,14429765779),(1521,140203303690415),(1524,14429765785),(1527,140202162528409),(1532,1148557009174143198),(1533,309519165702428384634585186336),(1534,1884247),(1537,2080982),(1538,986407080079646870),(1539,1148541614467629206),(1542,17114652865),(1544,123709689569425),(1545,140204712927391),(1546,130869429999517197809164296),(1547,119311306506264),(1548,86321931657350),(1555,15638012031),(1557,106390084249006641368277023),(1559,122060287959187),(1563,990909029500002437),(1565,1531332181376016404),(1566,37783101318059662709833774),(1569,314474552304843221312897015837),(1570,972895727750684808),(1572,1842007985816510510),(1578,314474552046588804280963293213),(1582,126457260597391),(1585,123709488275615),(1586,4612194980717128228937),(1593,13134644792563942072388),(1594,479138676634410564464328488649847199858720),(1596,7969961819875954598024),(1608,12953419926),(1613,1556567),(1614,8301958157964865118341),(1619,14020088505352482988085),(1622,127558852616327),(1626,12819202207),(1630,8597146621932096512134),(1631,1148541614534877319),(1632,86321663098932),(1636,106390084249001693230407705),(1639,37782510914157413711216669),(1640,117108525670534),(1642,140203907358908),(1645,1013428674085724308),(1649,1015860),(1651,12751937668),(1653,1368151),(1656,68010047270111171421732997),(1659,123709890871453),(1663,140202833862860),(1664,12581242443961221947412),(1678,37782068079683264107937804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720569 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x8441d86050bbd 0x3ac18d8013106a 0xc18080051026 0x1fea009c839100e) (w 0x11b4125862f009a 0x201c2c080a1106e 0x40098545104a 0x20e400186a90976)) (q (w 0x48402c86508043 0x2cb44f08765024a 0x207c06d879306aa 0x3cc1d18021098a) (w 0xc0400286871056 0x20e441288070006 0x94a010c685106a 0xb2c14385d70baa))) (q (q (w 0x84446d84e308c6 0x2cb43fd8051023e 0x3cc1d181cb000e 0x3a4415810501b6) (w 0x1a1c5fc867f0136 0xd74010883d0afe 0x40028685106a 0x209440380030602)) (q (w 0x20aa003c0131072 0x312010c3011282 0x2dc433583470346 0x11d401489b90af6) (w 0x6a45c88cd1084e 0xf74369857f197e 0x2f643fd82110676 0x1f9c3f187650f9a)))) (q (q (q (w 0x20d41ae8605194e 0x84272853f0d16 0x4c003883b063a 0xdf400080051072) (w 0x209440380030602 0x4e631881e800f 0xc0400080051682 0x204c18d8061100e)) (q (w 0x15fc26d40298006 0xa60008029107a 0x14342883b0042 0xae0018007100e) (w 0x20941808a190fd5 0xa441d402f900e 0x20d4017882b0e22 0xc00288130056))) (q (q (w 0x1a2c0104029800e 0xc00286851076 0x259c0cb402b900e 0x1a1c41580f30746) (w 0xc0008807000a 0x1d945b38012805f 0x2a441e86a10fce 0x400284e50a7e)) (q (w 0xc18e88070602 0x20d4017883b0042 0x1400380290056 0x1e41288070006) (w 0x2bc0a5886507d9 0x13ac403805b103e 0x400382671056 0x20e400188130636))))) (q (q (q (q (w 0x1f417a824e8027 0x219400582cb0466 0x2b3461788db043a 0x290c0ec8ba91826) (w 0x20f42bf86bf0cfe 0x13ac001837d0026 0x362009c001000e 0x1b241c58871157a)) (q (w 0x14c4220402189d6 0xb6410e858112be 0x17fc2d586850042 0xdf400986c9095e) (w 0x1c27582670006 0x1d2441d40138002 0x99c41588130026 0xc40383010002))) (q (q (w 0x11d40d64013800e 0xe1420c85d10ec2 0xadc03b83b90472 0x2b3461787fb0016) (w 0x20dc31781bb1616 0x17f40c682a50b32 0x207c1aa80db0602 0x99c41588390362)) (q (w 0x61c41e84eb100e 0x1c00080130a8a 0x309c00340218006 0x19a45248bbe8053) (w 0x2572015c62f0bca 0x1f34015883707aa 0x2c15b83850ec2 0x2c2c5668c2f0ff6)))) (q (q (q (w 0x29b441b402b89d6 0xac0dd862d0c5e 0xd5401088350052 0x20f40d8881f01b6) (w 0xc1808545030e 0x99c41584eb100e 0x20e40098001000e 0x10441ce8af88043)) (q (w 0x33dc2fe83cf106a 0x290c5858417106e 0x12c40cf86d30afe 0x2f643fd827d0422) (w 0x20ec18e86ef0eba 0xdf400288390042 0x3cc27580030602 0x400382671056))) (q (q (w 0x64a010c013100e 0x13ac00188070a8a 0x400382671056 0xda014c0210026) (w 0x2d9c67b881f03f6 0x1a843f38765031a 0x20f4014883b063a 0x1400980210a6a)) (q (w 0x400380030602 0xb246484001900e 0x4440f81ff0726 0x208c3888001027e) (w 0x3f442e4003904a 0x4e41b38b49000f 0x42c1c7816e8027 0x137409987a310ba)))))) (q (q (q (q (q (w 0x19842d2862d0aaa 0x1f8c3f287cd0f5e 0x20d41ae86050666 0x7a4097883d0d16) (w 0x305c09e8013103e 0x40a88005099e 0x20ec412848b1026 0x20ea009c8391062)) (q (w 0x208c009882b135a 0x4ba001c0031026 0x30ec1ec401383ae 0x1a4c41b83d50bee) (w 0x142d287a9111e 0x31e440f85670e22 0x8600084ef00fe 0x34c0b780250f45))) (q (q (w 0x1fec10a82d51206 0x1fc27784750922 0x845f7883c804b 0x75c38880f5004a) (w 0x204c03f8c79103e 0x13bc41188311072 0x2a010c0010006 0x4e40ff806913c6)) (q (w 0x18b41c7402989de 0x1f242d286610aaa 0x18143c2816f0f52 0x21fc00588350216) (w 0x13bc09e868b0176 0x2015c02500fe 0xa5c4da402f82b6 0x66455886610686)))) (q (q (q (w 0xe9c39487cd0f5e 0x8a43f387e30fca 0x17943dd83331352 0x3d401788350c0a) (w 0x4c41e802b1056 0x9463c881f03ae 0x13bc411800500fe 0x20dc41c83250002)) (q (w 0x4c40f402b9026 0x7040128029107a 0x444488231072 0xc010883b0056) (w 0x1c42001c8311026 0x122c0f5800510f2 0x4e41c8831104a 0x8609f88b313e9))) (q (q (w 0x20ec0108ccf1055 0x204c0f580010026 0x20e4412848b0006 0x2e5400040139062) (w 0x1742009c013004b 0x6d2014c281046a 0x129c066402b8b1e 0xac21380b70132)) (q (w 0x98c44682210596 0x1a4c41e8a151796 0x2e3c03a816b0236 0x13bc1f5837d00fe) (w 0xc009813f106e 0x2914063402f8002 0x230c41e8791103e 0x133c03f85f70382))))) (q (q (q (q (w 0xf5400084ef07d6 0x20c40018013005e 0x1a4c0bf40039026 0xc0008013906e) (w 0x28ba001c001172a 0x8441580010022 0x45ca8001104a 0x26439540219046)) (q (w 0x311450a8221059a 0x218413d802f827e 0x101c0238a47107a 0x305c4fa885109be) (w 0xdf40018151099e 0xc6000813f0042 0x1ea42408c750b91 0x223c45289130f72))) (q (q (w 0xe8c2f382290f1e 0x1a1441a8607164e 0x20dc41286590d36 0x2c2019c83d1056) (w 0x34744c78277002e 0xc6c41e80331076 0x209441580f503d6 0x184423b8ae48067)) (q (w 0x66c2e481770872 0x1ca43ba87b90332 0xe8c2f387930f1e 0x207c3428835164e) (w 0x196434d86bd146a 0x28541358831104a 0x141c3864037827e 0x1ca404581990e02)))) (q (q (q (w 0x120423b848d002e 0x34744c78aff16ae 0x9ac01b883b199e 0x7ac41b831b142a) (w 0xcc412882b01ea 0x8409f88310062 0x1400088130006 0x4e01280010026)) (q (w 0x17fc16b80891765 0x208c00080130006 0x187c166867c802f 0x2fa4121874b0cae) (w 0x109c08681390bfe 0x4e40868c051542 0xc41e8897103e 0xc6c000801309de))) (q (q (w 0x2afc00540219026 0x228c4108ad9094a 0x1fc2ff84ef0b26 0x11401784268063) (w 0x4fc5f4802b1796 0xfac001807f0062 0xdf4000801309de 0x5e41880170042)) (q (w 0x96412b82490c9d 0x862f982d700fe 0xae27781391135 0x4c00b80211045) (w 0x20f43c880010006 0xac40f88311026 0x2b840008013002e 0x4c001801707aa))))))) (q (q (q (q (q (q (w 0x41da8bb2802f 0x4c00b82670006 0xe445eb800a8043 0x5c25780211112) (w 0x4001801309de 0x138c62e88ac8007 0x1172009c13902fa 0x5e2458565014a)) (q (w 0x143d4888f1319 0x1e40b384e91056 0x205c41140218002 0x2172015c0010006) (w 0xbe0b6816901f2 0x9c2015c02b1765 0xc6001800106ee 0x181c452839f0c25))) (q (q (w 0x312417082e30f86 0x1ecc3b289ab1332 0x17a45ba86330f62 0x122c2d487ad0f9a) (w 0xc10480208067 0x2ef401940218002 0x20c441c8837000a 0x409f8a1504d6)) (q (w 0x299407f8c3c8067 0x5c3198033063a 0x843fd8b750f62 0x1eb442987cd027e) (w 0x16a441587a90f4e 0x17a4000800509d2 0x209441c848b106e 0x2ecc018881f03c2)))) (q (q (q (w 0x4aa00bc02b1062 0x5aa010c00102a2 0x2744478067131a 0x842d487a9027e) (w 0xc440f81e1002e 0x122c0018001000a 0xac5d988251072 0x1b141cd40179062)) (q (w 0x416b8a47107a 0x582010c8230006 0x297435e891f15a2 0x1e8440181488057) (w 0x1b8c160840f00ba 0x7cc48b40318b26 0xc7401887fb091a 0x4c42e802b1076))) (q (q (w 0x7d409c85930dc6 0x844128003000a 0x20ea009c0011766 0x78409a402b8a76) (w 0x11942134031863a 0x10404a8b790f42 0xc43fd80790412 0xac09f8a15059a)) (q (w 0xc0028013103e 0x45d98021104a 0xa002c831002e 0xfc002800105e2) (w 0x601280030002 0x31ca001c91b0989 0x161d184c511a6 0x300a009c07d1251))))) (q (q (q (q (w 0x5e444840178002 0x9600089388043 0x20dc4118c0d002d 0xc634b882e8057) (w 0xae01580338002 0xde04f8623088d 0x15542b08a59103d 0x107c55d897c8077)) (q (w 0xd62020c129078a 0xe1c14982b50032 0x1d9437a885311da 0x1ecc3d481270246) (w 0xec09485a70082 0x20bc18086a90a2e 0x20e442a848b0002 0x209443a81f1063a))) (q (q (w 0x1b640f880171072 0x20ec18e859b06fa 0xac000882f02ba 0xec4174019900e) (w 0x70c2538b148077 0x51c0fb84270016 0x1061c687870b2a 0x7c43ee875d063d)) (q (w 0x11541e040438c0a 0x7c4021847d0f2a 0xd460a40438c0a 0x7c42d387950f66) (w 0xd432f8934806b 0x25f416f841f1576 0x11618e81f10602 0xd43d986fb1829)))) (q (q (q (w 0x10c022847d1052 0x3bc0728041103e 0xfac41b897d01c6 0x1a2c41a860505be) (w 0x1fec0f889471056 0xdf441d831d0586 0x20e4000882f0602 0x51c6688040806b)) (q (w 0x1fec01a8127103e 0x1494409803b0586 0xc0400b85130a42 0xc742cd837d0db2) (w 0x20ec40389471056 0xac000882f02ba 0xd641b80191072 0xab440f87871499))) (q (q (w 0x1ebc1c388130d22 0x1f943fd8765011a 0x1a9423a84910fce 0x20d43028035124a) (w 0x251c41580190d16 0x20e40ae883b063a 0x7c4000882f0602 0x6601988070056)) (q (w 0x19d201ac033106d 0x9743fd403b8002 0x24d441c82ad056e 0xe3434588350c0a) (w 0x239c07588130f0e 0x2d1458a84268083 0x189c3cd82730c96 0x3044345825d0596)))))) (q (q (q (q (q (w 0x14fc3c3838d0ff6 0xac403806103da 0x20c400b85870076 0x5c41c80410032) (w 0x6441888070602 0xac01d883b063a 0xc7418089d88083 0xc7418081148087)) (q (w 0x11c460a87e6808b 0x11e296877d0d4a 0x1f7454d875d14fd 0x181402384830742) (w 0x3941f2883506ba 0x5c2b4856d008a 0x10c25d80190602 0x2094020881f01b6))) (q (q (w 0xac01d883b063a 0x441788071072 0x24d41e58aa68087 0x1b841f288350c0a) (w 0x25f409480ef01ca 0x10440f80db0086 0xc0400b8839105e 0x20ec18e8001100e)) (q (w 0x209441b802b0076 0x49c287881e8083 0x5c4178041023e 0x10641b8001100e) (w 0x2d341d88021103d 0x2a742588013016a 0x17dc3fd827d0e2e 0x38c302833f058a)))) (q (q (q (w 0x1a2c0c484f1106a 0x20e441788370082 0xdf44038301002e 0x6441880010056) (w 0x4e019803b1076 0x8608f8377038d 0x16dc3fd89571821 0x20e441284fd1316)) (q (w 0x144c18e80f30602 0x204c0fd80170b0e 0xac40388f70a56 0x20bc009882b0a7a) (w 0xce00c88310002 0x23c0658bbb12ed 0x1fec1d4840900e2 0x239c1bb81ed0392))) (q (q (w 0x7ec2c3831d01e6 0x14f447b852b1026 0x1064188001105e 0xc7407983011339) (w 0x8e45a240438a7a 0x1c541fe82730ba2 0x17bc3fd8bb904fa 0x204c41a80430c06)) (q (w 0x239c0f688f70a56 0x20bc29e831d01e6 0x11342b940438002 0xab41e1866709aa) (w 0x5041ce8a4d0826 0x13043cb87c90c5a 0x3404162879b04e6 0x18142fb827d0e2a))))) (q (q (q (q (w 0x1fec2588b0b0086 0x20e402088e703da 0x149c07983010d52 0x6cc289831d0a32) (w 0x23dc29588130b0e 0x20c4000882f0a7a 0x10e08f85d88083 0x2c21383b9006d)) (q (w 0x2f8c6568b3f04d2 0x17c3fd40378bde 0x20d4302806b067e 0x6041d48043006e) (w 0x47c01086e302fa 0x161c0fd80330082 0x6441880171072 0x23dc29588130a26))) (q (q (w 0x20ac29e802b100e 0x66000882f0026 0x6440f80db0399 0xc04009882b0a7a) (w 0x201c000882f0056 0x943d2883c8027 0x4e01a80130bea 0x206200cc77902cd)) (q (w 0x152c533402181fa 0x33ac4454025820e 0x5c0098033826e 0xd7201ac001105e) (w 0x20e4412846d07ca 0x1c4414d883a806f 0x20e424589870ac2 0x20bc4128035103e)))) (q (q (q (w 0x2ff2020c02b0002 0x4c020804386de 0x106000882f002e 0x82403c84b70031) (w 0x20ac3fd8513020e 0x20d4632877b17f6 0x1f34018883707ca 0x207c0f08b1b0f5a)) (q (w 0xec41d831d0066 0x20bc01580170026 0x104409859b0002 0x10c41288390916) (w 0x44178013002e 0x5c02180128033 0x158401a881e8063 0x82019c001105e))) (q (q (w 0x30dc3bc8a671166 0x1b9201ac07f09ea 0xee27a80210996 0x1e6c16580910199) (w 0x2e9c234846b08ce 0x126c01d816b0ef2 0x1fc27a80350a6e 0xd40128220806b)) (q (w 0x1fc27a849f1452 0xbbc11285be804b 0x285407180210596 0x28a4110831d0e42) (w 0x1bd403f84f5093e 0x181440983330fce 0xdf400b80251076 0x20d4009859b0056)))))))) (q (q (q (q (q (q (q (w 0x1ea01ac0190d16 0xedc5d38551197a 0xd43bc813b186e 0x1f943d785a508ea) (w 0x204c11085250666 0x73c51480330002 0x181403f84f5093e 0xdf400b80251076)) (q (w 0x20e4009859b0056 0xd600c868b106a 0x30dc2898af7194d 0x5ac3fd87790922) (w 0x181401a81070412 0x127c0e780251076 0x5c1be859b00fe 0x13d401988390056))) (q (q (w 0x6434588350026 0xd60f58afe804b 0x14f418e851d1311 0xec25c881e8077) (w 0x20ac29e80351026 0x5c0098033004a 0x64000882f0056 0x66000882f0062)) (q (w 0x80466d8007093d 0x1a0441a400789e6 0x1fec388883b0d16 0x209441c849f042e) (w 0x208c409831b09e6 0x20c4009882b07ce 0x108c1df40258032 0x994286818f099a)))) (q (q (q (w 0x38434a883d142a 0x217403980fd0262 0x13cc000882f004a 0x64418882b000e) (w 0x134c24f40078026 0x13cc003820d005e 0x4c00c88311056 0x216c1f18bb2800f)) (q (w 0x4440f8363026e 0x209400980191062 0x1acc0034011800e 0x19ea012c001105e) (w 0x3062015c1370a1e 0x1bc2017c1671166 0x266441b875f0792 0x774247834b048e))) (q (q (w 0x1e43fd82f905f6 0x14f418e802f00a2 0x20c41068001105e 0xbe41280130032) (w 0x2652019c745105d 0x1fec036808f0466 0x1e343e48a3f0a26 0x20d41de87850c0a)) (q (w 0x1de464e81030066 0xdc015881f005e 0x94409820d002e 0x14f40088823063a) (w 0x209400384bb0036 0x644188001105e 0xe0a003c8390026 0x91417e834b1266))))) (q (q (q (q (w 0x127c0e7816b0042 0x4630282b700fe 0x144c2d88a271449 0x1de44bd8c3719fe) (w 0x20f4343883b0022 0x85c18d87fb0d2a 0x127c41a8823039e 0x4417868b07ce)) (q (w 0x204c03f84f71072 0x6441880070b42 0x56c01640118026 0x20c40098017181a) (w 0x4408e80070032 0xd2c3c540178002 0xe745cb8ce70986 0x862fe80288037))) (q (q (w 0x28941a58ceb05f9 0xadc00d8021106a 0x20e450a80ad0ff6 0x14f4192852b01ea) (w 0x207c34a883d03aa 0x204c27b807f10da 0x6441880070b42 0x208c000882f0026)) (q (w 0x6e008882b002e 0xee411c8547001d 0xd2c64d400f8bfa 0x2612010c1d5144a) (w 0x104410b829d08d6 0xe7401087fb0962 0x22740cd84c30106 0x329c3f387e10e52)))) (q (q (q (w 0x4ec00788350c0a 0x207c0ea801b0ef2 0xc9400b882310da 0x47429e80f50a56) (w 0x168440980111056 0x20e400384f700fe 0x644188001105e 0x441780310026)) (q (w 0x20ec00e88228003 0x3e16b88e4800f 0x46124804b0bb9 0x60c17c824306f5) (w 0x4347401397b6 0x66000868c802f 0xbca00dc0011081 0x407d401d8002))) (q (q (w 0x9600081088043 0xc12014c0010459 0x4181402b8002 0xbe00088b0805b) (w 0x338a018c0010659 0x44a140338002 0xde00089f0806b 0x2da201dc0011459)) (q (w 0x44fd40418002 0x11600082788087 0x3302023c0010669 0x408740498002) (w 0x8e00080228097 0x9a026c001046d 0x411840278002 0x14600085ea809f)))))) (q (q (q (q (q (w 0x1ff2029c00106fd 0x45e140578002 0x166037846e8003 0xd2c1aa8a9705f1) (w 0x17600b882a80b7 0x280a02fc51f0d45 0x94477800b08ea 0x7f40b380e30042)) (q (w 0x2a030c2d900f2 0x1fc0b58021004a 0x965e2813f09de 0x74186804f04d1) (w 0x14400580210082 0x2c00d8cb48043 0x2f140a5803b05f2 0x1fec03088388037))) (q (q (w 0xcc1bd805f097a 0xd418483a31026 0x940108837104a 0x20d44118bc5172a) (w 0x201c39a8aef027e 0x209201dc6a90032 0x20e449d85f514da 0x18b4302888f106e)) (q (w 0x2a4c5d787a90d26 0xd542b38c2b0a3a 0x6c017881f1076 0x10600c8835004e) (w 0x207c02fc14b0711 0x1044098aad0ace 0x17441188310076 0x13400e403b905e)))) (q (q (q (w 0x2a020c0490016 0x2f14027804d11b2 0x1814113883880c3 0x76c2b3882b175e) (w 0x8c4038a2f002e 0x64418883b106a 0x1a54017803b105e 0x18e00c88348077)) (q (w 0x5c0138c551055 0x227c01f881f1026 0x20bc40380330076 0x12bc2ff800e807f) (w 0x201c0118822801f 0x7201fc03f00cb 0x2c160804d0062 0x4a00fc049003e))) (q (q (w 0x7e024801f028a 0x7a018c5f307d1 0xec2758bc50d52 0x19e1d189e0803f) (w 0x1244e180130015 0x1d1c1504013978a 0x280418880350702 0x4c0268059003a)) (q (w 0x208c00f805b0092 0xec3548895178a 0xec44a882301b6 0x195a02cc03f02a2) (w 0x634000800f033a 0xec36780310d52 0x14ac6218823001f 0x74401d82671056))))) (q (q (q (q (w 0x14ac02e40699026 0x14ac033406b9886 0x204c0a8882b01da 0x10c10d8a01002e) (w 0x1a4412806b1046 0x207c02c881303a2 0xcc01f80630076 0x14ac02d8906807f)) (q (w 0x9c00d88130642 0x28bc63188231056 0xcc01f803b0366 0x291a01fc839105e) (w 0x12c00e803502ca 0x22543548013009a 0x2814010404b8076 0x1665e28aef0e6a))) (q (q (w 0x19e354837d100e 0x192011c02300b1 0xc4523405980ce 0x1f8444e87eb104a) (w 0x20ac190852b0d42 0xcc4098823002e 0x1cec0bb85088063 0x121423d87890ad6)) (q (w 0x3b42958003098a 0x1d543fd8a010746 0x86c412882b0ea6 0x10c00b800f005a) (w 0x204c019803106fa 0x12c02c8151103e 0x17c01d803f00c6 0x227c0114003905e)))) (q (q (q (w 0x8e01d86a9100e 0x7441b82471009 0x124412804d0bce 0x6c5e2801f0026) (w 0x178c01d86a9112a 0x14ac1d189b68027 0x204c0a8882b01da 0x96401b80808037)) (q (w 0x184000800f002a 0xec5e2803105ae 0x8c00981510bc6 0x20e4417800300c6) (w 0x8c41740038d2a 0xc840208812801f 0x1bc12740138622 0xe0c4cc82ad0ff6))) (q (q (w 0x4c4d387e70eca 0xbec5ed89c3009a 0x2f143498837048e 0xc02d8835004e) (w 0x4e019882f0032 0x5637b87310051 0x1e00980070075 0x279c01b8cf10cf1)) (q (w 0x13ac39683d51382 0x24fc4128a470076 0x20ac00e80491026 0x208c00b80610002) (w 0x4c031800f178a 0x1a5441780070006 0x1e1ba8adc8007 0xe0420087530055))))))) (q (q (q (q (q (w 0xe8c376875d0f52 0x20c441283110a3a 0x2e1c01280210696 0x20d4013880715de) (w 0x207c5e280171056 0x1c017883b155e 0x3e00c8003107a 0x13c02689c31429)) (q (w 0x72009c003107a 0x124a00fc049006a 0x10c405f8175075a 0x28dc66481990aca) (w 0x1ea439483831856 0x2f3c5ab8d1d0eba 0x20c2010c52b0642 0x861f5802108c2))) (q (q (w 0x1b0c16681170011 0x180c41c857f180e 0x179c2ae800509fe 0xd2c01088250692) (w 0x2c17d82f9142a 0x207c41a80271386 0x3c0a880ed155e 0x7c409852b0642)) (q (w 0xbc41d8bc50026 0x5c4158007105e 0x6400185d3107a 0x207c0138020800b) (w 0x54441580ed155e 0x4c00f8813001e 0x20bc017883b178a 0xbe41a58007002e)))) (q (q (q (w 0xe2004c003107a 0x29c1e3812500aa 0x1ccc39c870d0db6 0x1140b981750e62) (w 0x1ca43dc854d0332 0x1e4c3c4878f0c1a 0x179c1d187eb0aba 0x9041358009104a)) (q (w 0x20d401382fb142a 0x5440768aaf103e 0x204c2958321001e 0x20ec5e28013003e) (w 0x20ac003882f005e 0x14006883d002e 0xe92004c0190006 0x5d413b80150ce2))) (q (q (w 0x15340cc819b0b96 0xe9c39487b70f9a 0x26a43f387e10fc6 0x20e42f286050d4a) (w 0x2abc40f8835004e 0xc84007815101da 0x4c00f88130a56 0x20bc017883b178a)) (q (w 0x20f400b882b000e 0x640018005001a 0x54c05e8a528017 0x2f3c68e87170f52) (w 0x15c3fd82991062 0x9c03b85ff0f7e 0x3c0a8882b01da 0x4c00f88130642))))) (q (q (q (q (w 0x20bc017883b178a 0x1441e8007002e 0xc0058009023e 0x66424b80448017) (w 0x1e3c02a87290f72 0xe8c3f5801b0f26 0x47c00588250bce 0x14ac002800d0012)) (q (w 0x7c40980ed0642 0x20ec00781510026 0x2abc5e2881f005e 0x20ac0038027105e) (w 0xc41a883d002e 0xda002c6970032 0x91c0268255100a 0x1cc13f80508013))) (q (q (w 0x24fc412400b8ef2 0x24006c8130bee 0x2f144e1882b003e 0x20e40038835002e) (w 0x201c571802f1076 0x20f446d804f0016 0x20dc12382fb05ee 0x1fea004c0190006)) (q (w 0x17dc16588250e4a 0x53c01e8011049e 0x2b8c41c8835003a 0x20ac403802f1076) (w 0x2c1bb8009002e 0xbdc41e88db009e 0x1441b824705f6 0x32004c0190006)))) (q (q (q (w 0x20ac0048805006a 0x20ec0058807002e 0xbdc46d804f005e 0x2b8c123883905f6) (w 0x20d441e8837000e 0x1600c8003000a 0x20d2001c0031079 0xcc41c851d0d3a)) (q (w 0x1e00c805d1062 0x150c0698095108d 0x9f423a82d5041e 0x1ea40ef85a90ff6) (w 0x11c40f81db000e 0x14032882300a6 0x20c401988390a3a 0x2112003c00300ba))) (q (q (w 0x18140a8800701da 0x12f4412851d00ca 0x20dc66a88391062 0x208c0008033181a) (w 0xc02e8835000a 0x160c35b40078032 0x335400386c7053e 0x208c1b28c0d0002)) (q (w 0x50006 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h44 h58 h59 h60 h64 h91 h92 h122 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u84 := (R (R (R Z4031 u20 20) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2720569 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3930,(R u1 Z5 1),(R u1 Z5 1)⟩,Z810,Z1849,(R Z2694 u124 124)⟩,⟨Z189,(R u85 Z1106 85),Z2022,Z2910⟩,⟨Z492,Z1406,Z2276,Z3372⟩,⟨Z648,(R Z1629 u64 64),Z2415,Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4047 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,Z827,(R u101 Z1889 101),Z2796⟩,⟨Z300,(R u85 Z1166 85),Z2047,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z513,Z1516,Z2343,Z3445⟩,⟨Z701,Z1724,(R Z2457 u44 44),Z3747⟩⟩,⟨⟨(R u65 Z118 65),Z936,(R u101 Z1936 101),Z2837⟩,⟨Z372,(R u84 Z1215 84),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3294⟩,⟨(R u91 Z550 91),Z1544,Z2369,Z3545⟩,⟨Z761,(R Z1763 u97 97),Z2541,Z3816⟩⟩,⟨⟨Z172,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1986 101),(R Z2880 u64 64)⟩,⟨(R (R Z455 u89 89) u105 105),Z1299,(R Z2221 u123 123),Z3321⟩,⟨Z602,(R u91 Z1584 91),Z2389,Z3617⟩,⟨Z787,Z1811,(R (R Z2646 u113 113) u123 123),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3940,(R u65 Z25 65),(R u65 Z25 65)⟩,Z814,Z1856,Z2767⟩,⟨Z262,(R u85 Z1110 85),Z2026,(R u122 (R u121 Z2979 121) 122)⟩,⟨Z499,(R u85 Z1475 85),(R (R Z2299 u41 41) u61 61),Z3399⟩,⟨Z657,Z1634,Z2420,Z3707⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4115,(R u65 Z68 65),(R u65 Z68 65)⟩,Z901,Z1905,(R Z2802 u117 117)⟩,⟨Z331,(R u85 Z1170 85),Z2051,Z3211⟩,⟨Z521,Z1529,Z2347,Z3458⟩,⟨Z718,Z1732,(R (R Z2461 u44 44) u64 64),Z3759⟩⟩,⟨⟨(R u65 Z128 65),(R u84 Z972 84),Z1958,Z2841⟩,⟨Z400,(R u84 Z1219 84),(R u122 Z2159 122),Z3304⟩,⟨Z556,Z1551,Z2373,Z3566⟩,⟨Z774,Z1773,(R (R Z2562 u49 49) u58 58),Z3827⟩⟩,⟨⟨Z176,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1996 101),(R Z2884 u64 64)⟩,⟨Z469,(R (R Z1310 u25 25) u58 58),Z2253,Z3326⟩,⟨(R Z614 u92 92),Z1588,Z2395,Z3632⟩,⟨Z792,(R Z1817 u97 97),Z2653,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3952,(R u1 Z38 1),(R u1 Z38 1)⟩,Z818,Z1866,(R Z2777 u53 53)⟩,⟨Z285,Z1129,Z2031,(R (R u122 Z2998 122) u124 124)⟩,⟨Z503,Z1500,(R (R Z2325 u105 105) u125 125),Z3428⟩,⟨(R Z669 u69 69),Z1647,Z2426,Z3713⟩⟩,⟨⟨⟨Z87,(R (R Z4138 u60 60) u124 124),Z87,Z87⟩,(R u84 Z920 84),(R u37 Z1909 37),Z2812⟩,⟨Z343,Z1191,Z2055,Z3257⟩,⟨(R u91 Z541 91),Z1536,Z2356,Z3488⟩,⟨Z723,Z1749,Z2477,Z3763⟩⟩,⟨⟨Z141,(R (R u84 Z1037 84) u92 92),(R u37 Z1962 37),(R Z2854 u117 117)⟩,⟨Z404,Z1223,Z2188,(R Z3311 u124 124)⟩,⟨Z565,Z1561,Z2379,Z3582⟩,⟨Z778,Z1797,(R Z2590 u113 113),Z3832⟩⟩,⟨⟨Z180,(R u21 Z1079 21),(R u101 Z2000 101),Z2889⟩,⟨Z474,(R Z1314 u58 58),Z2260,Z3333⟩,⟨Z618,Z1595,Z2402,Z3653⟩,⟨Z796,(R Z1839 u44 44),(R u84 Z2677 84),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3971,(R u1 Z43 1),(R u1 Z43 1)⟩,Z822,Z1870,Z2792⟩,⟨Z289,(R u85 Z1156 85),Z2043,(R (R u59 (R Z3024 u27 27) 59) u60 60)⟩,⟨Z509,Z1511,Z2335,Z3434⟩,⟨Z694,(R Z1657 u92 92),Z2432,Z3733⟩⟩,⟨⟨⟨Z113,(R (R Z4162 u60 60) u124 124),Z113,Z113⟩,(R u84 Z925 84),(R u37 Z1915 37),Z2823⟩,⟨Z353,(R Z1203 u20 20),Z2060,(R Z3262 u123 123)⟩,⟨Z545,Z1540,Z2362,Z3521⟩,⟨Z747,Z1754,Z2484,Z3780⟩⟩,⟨⟨Z156,(R (R u84 Z1041 84) u92 92),(R u37 Z1972 37),Z2859⟩,⟨(R (R Z429 u25 25) u41 41),(R u84 Z1227 84),Z2214,(R Z3316 u124 124)⟩,⟨(R Z591 u44 44),(R Z1579 u27 27),Z2385,Z3613⟩,⟨Z783,Z1801,(R (R Z2641 u113 113) u123 123),Z3866⟩⟩,⟨⟨(R u84 Z184 84),(R u21 Z1083 21),Z2017,Z2903⟩,⟨Z486,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R Z2270 u124 124),Z3341⟩,⟨(R Z642 u5 5),Z1599,Z2411,Z3661⟩,⟨Z806,(R Z1844 u44 44),Z2685,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3931,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z811,Z1851,Z2753⟩,⟨Z247,(R u85 Z1107 85),Z2023,Z2911⟩,⟨Z496,(R (R (R Z1416 u20 20) u27 27) u60 60),(R u37 Z2278 37),Z3375⟩,⟨Z650,(R Z1630 u64 64),Z2416,Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4076 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,Z828,(R u101 Z1891 101),Z2798⟩,⟨Z308,(R u85 Z1167 85),Z2048,(R (R Z3183 u58 58) u61 61)⟩,⟨Z516,Z1518,Z2344,Z3449⟩,⟨Z705,Z1726,(R (R Z2458 u44 44) u64 64),Z3752⟩⟩,⟨⟨(R u65 Z125 65),(R u91 (R u84 Z967 84) 91),(R u101 Z1938 101),Z2838⟩,⟨Z375,Z1216,(R (R Z2142 u41 41) u58 58),Z3298⟩,⟨Z551,Z1545,Z2370,Z3546⟩,⟨Z768,Z1765,Z2553,Z3817⟩⟩,⟨⟨(R u84 Z173 84),(R u85 Z1060 85),(R u101 Z1987 101),(R Z2881 u64 64)⟩,⟨Z459,Z1300,(R (R Z2222 u105 105) u123 123),Z3322⟩,⟨Z606,(R u91 Z1585 91),Z2390,Z3618⟩,⟨Z789,(R Z1812 u97 97),Z2647,Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3944,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z815,Z1857,Z2768⟩,⟨(R Z270 u5 5),(R u85 Z1111 85),Z2028,(R u122 (R u121 Z2980 121) 122)⟩,⟨Z500,(R u85 Z1481 85),(R u101 Z2304 101),Z3401⟩,⟨(R Z665 u69 69),Z1635,Z2421,Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4121 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,Z903,(R u37 Z1906 37),(R Z2803 u117 117)⟩,⟨Z333,(R u85 Z1171 85),Z2052,Z3231⟩,⟨Z530,Z1530,Z2348,Z3460⟩,⟨Z719,(R Z1734 u33 33),Z2467,Z3760⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z980 91),(R u37 Z1959 37),Z2849⟩,⟨Z401,(R u84 Z1220 84),Z2161,Z3305⟩,⟨(R u91 Z557 91),Z1553,Z2374,Z3568⟩,⟨Z775,Z1774,(R (R Z2563 u49 49) u58 58),Z3828⟩⟩,⟨⟨(R u84 Z177 84),Z1076,(R u101 Z1997 101),(R Z2885 u64 64)⟩,⟨Z471,(R (R Z1311 u25 25) u58 58),Z2254,Z3327⟩,⟨(R Z615 u92 92),Z1589,Z2398,Z3635⟩,⟨Z793,Z1818,Z2659,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3958 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,Z819,Z1867,(R Z2778 u53 53)⟩,⟨Z286,(R u21 Z1131 21),Z2034,(R u59 (R u57 Z3010 57) 59)⟩,⟨Z506,Z1501,Z2329,Z3430⟩,⟨(R Z670 u69 69),(R Z1653 u92 92),Z2427,Z3715⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4140,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u84 Z921 84),(R u37 Z1910 37),Z2813⟩,⟨Z344,Z1196,Z2056,(R (R Z3258 u123 123) u125 125)⟩,⟨Z542,Z1537,Z2358,Z3491⟩,⟨Z724,Z1750,Z2478,Z3764⟩⟩,⟨⟨Z146,(R u84 Z1038 84),(R u37 Z1969 37),(R Z2855 u117 117)⟩,⟨Z405,Z1224,(R u59 Z2189 59),(R Z3312 u124 124)⟩,⟨(R Z587 u44 44),Z1562,Z2380,Z3586⟩,⟨Z779,Z1798,Z2594,Z3853⟩⟩,⟨⟨(R u84 Z181 84),(R u21 Z1080 21),Z2009,Z2893⟩,⟨Z475,(R (R Z1335 u89 89) u92 92),Z2262,Z3337⟩,⟨Z619,(R u91 Z1596 91),Z2406,Z3654⟩,⟨Z797,(R Z1840 u44 44),Z2679,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3972,(R u1 Z45 1),(R u1 Z45 1)⟩,Z823,(R u37 Z1873 37),Z2793⟩,⟨Z290,(R u85 Z1157 85),Z2044,Z3158⟩,⟨Z510,Z1512,Z2340,Z3436⟩,⟨Z697,(R Z1658 u92 92),Z2435,Z3742⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4165 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,Z926,(R u101 Z1932 101),Z2824⟩,⟨Z365,(R Z1205 u20 20),Z2117,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u91 Z546 91),Z1541,Z2365,Z3522⟩,⟨Z748,Z1756,Z2485,Z3783⟩⟩,⟨⟨Z159,(R u21 Z1044 21),(R u37 Z1973 37),Z2872⟩,⟨(R u65 Z434 65),Z1228,(R (R Z2217 u105 105) u123 123),Z3317⟩,⟨Z595,(R u91 Z1580 91),Z2386,Z3614⟩,⟨Z784,Z1808,(R (R Z2642 u113 113) u123 123),Z3868⟩⟩,⟨⟨Z185,(R u21 Z1085 21),Z2018,Z2907⟩,⟨Z488,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),(R Z2272 u124 124),Z3351⟩,⟨(R Z643 u5 5),Z1603,Z2412,Z3663⟩,⟨Z807,Z1845,(R u84 Z2686 84),(R (R Z3915 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3933,(R u65 Z19 65),(R u65 Z19 65)⟩,Z812,Z1853,Z2764⟩,⟨Z258,(R u85 Z1108 85),Z2024,(R u122 (R u121 Z2977 121) 122)⟩,⟨Z497,(R (R (R Z1418 u20 20) u27 27) u60 60),(R u37 Z2285 37),Z3380⟩,⟨Z651,(R Z1631 u64 64),Z2417,Z3680⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4111 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,Z883,(R u101 Z1895 101),Z2799⟩,⟨Z309,(R u85 Z1168 85),Z2049,(R (R Z3184 u58 58) u64 64)⟩,⟨Z517,Z1519,Z2345,Z3454⟩,⟨Z710,Z1727,(R Z2459 u64 64),Z3756⟩⟩,⟨⟨(R u65 Z126 65),(R u91 (R u84 Z970 84) 91),(R u101 Z1941 101),Z2839⟩,⟨Z377,Z1217,(R (R Z2143 u44 44) u58 58),Z3299⟩,⟨(R u91 Z554 91),Z1546,Z2371,Z3563⟩,⟨Z772,Z1770,Z2557,Z3823⟩⟩,⟨⟨Z174,(R u85 Z1062 85),(R u101 Z1988 101),Z2882⟩,⟨Z462,Z1302,Z2250,Z3323⟩,⟨Z609,(R u91 Z1586 91),Z2391,Z3619⟩,⟨Z790,(R Z1813 u97 97),Z2648,Z3878⟩⟩⟩,⟨⟨⟨⟨Z35,Z3950,Z35,Z35⟩,Z816,Z1861,Z2770⟩,⟨(R Z272 u5 5),(R u85 Z1112 85),Z2029,(R u122 (R u121 Z2981 121) 122)⟩,⟨Z501,(R u85 Z1487 85),(R u101 Z2311 101),Z3403⟩,⟨(R Z666 u69 69),Z1640,Z2424,Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4122,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z904 u17 17) u20 20),(R u37 Z1907 37),Z2806⟩,⟨Z334,Z1182,Z2053,(R (R Z3235 u61 61) u64 64)⟩,⟨(R Z538 u27 27),Z1532,Z2351,Z3462⟩,⟨Z720,(R Z1735 u33 33),Z2470,Z3761⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z982 91),(R u37 Z1960 37),Z2850⟩,⟨Z402,(R u84 Z1221 84),(R Z2165 u105 105),Z3306⟩,⟨(R u91 Z558 91),Z1556,Z2375,Z3569⟩,⟨Z776,(R Z1791 u33 33),(R (R Z2565 u49 49) u58 58),Z3829⟩⟩,⟨⟨Z178,(R u21 Z1077 21),(R u101 Z1998 101),Z2887⟩,⟨Z472,(R (R Z1312 u25 25) u58 58),Z2256,Z3328⟩,⟨(R Z616 u92 92),(R u91 Z1591 91),Z2400,Z3644⟩,⟨Z794,Z1825,(R (R Z2672 u20 20) u60 60),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3959,(R u1 Z40 1),(R u1 Z40 1)⟩,Z820,Z1868,Z2790⟩,⟨Z287,(R u21 Z1132 21),Z2035,(R u59 (R u57 Z3011 57) 59)⟩,⟨Z507,Z1504,Z2330,Z3432⟩,⟨Z671,(R Z1654 u92 92),Z2428,Z3716⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4145 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u84 Z922 84),(R u37 Z1912 37),Z2814⟩,⟨(R Z349 u69 69),Z1197,Z2057,(R (R Z3259 u123 123) u125 125)⟩,⟨Z543,Z1538,Z2359,Z3517⟩,⟨Z736,Z1751,Z2482,Z3776⟩⟩,⟨⟨Z150,(R (R u84 Z1039 84) u92 92),(R u37 Z1970 37),(R Z2856 u117 117)⟩,⟨Z406,(R u84 Z1225 84),(R (R Z2192 u41 41) u44 44),(R Z3313 u124 124)⟩,⟨(R Z588 u44 44),Z1563,Z2382,Z3587⟩,⟨Z780,Z1799,Z2626,Z3854⟩⟩,⟨⟨Z182,(R u21 Z1081 21),Z2011,Z2897⟩,⟨Z478,(R u91 Z1384 91),Z2264,Z3339⟩,⟨Z621,(R u91 Z1597 91),Z2408,Z3656⟩,⟨Z804,(R Z1842 u44 44),(R u84 Z2680 84),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3974,(R u65 Z62 65),(R u65 Z62 65)⟩,Z824,(R u37 Z1879 37),Z2794⟩,⟨Z291,(R u85 Z1158 85),Z2045,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z511,Z1513,Z2341,Z3437⟩,⟨Z698,Z1712,Z2437,Z3745⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4166 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,Z928,(R u101 Z1933 101),Z2826⟩,⟨Z366,(R u84 Z1213 84),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3292⟩,⟨Z547,Z1542,Z2366,Z3524⟩,⟨Z749,(R Z1759 u97 97),Z2486,Z3800⟩⟩,⟨⟨(R Z162 u20 20),(R u21 Z1046 21),Z1983,Z2875⟩,⟨(R u65 Z437 65),Z1232,(R (R Z2219 u105 105) u123 123),Z3318⟩,⟨Z596,Z1582,Z2387,Z3615⟩,⟨Z785,Z1809,(R (R Z2644 u113 113) u123 123),Z3874⟩⟩,⟨⟨(R u84 Z186 84),(R u85 Z1103 85),Z2019,Z2908⟩,⟨Z489,(R (R (R u91 Z1392 91) u92 92) u123 123),(R Z2273 u124 124),Z3352⟩,⟨Z645,Z1606,Z2413,Z3665⟩,⟨Z808,Z1846,(R u84 Z2689 84),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3937 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,Z813,Z1854,Z2765⟩,⟨Z261,(R u85 Z1109 85),Z2025,(R u122 (R u121 Z2978 121) 122)⟩,⟨Z498,(R u21 Z1461 21),(R u37 Z2291 37),Z3395⟩,⟨Z654,(R Z1632 u64 64),Z2418,Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4113,(R u65 Z67 65),(R u65 Z67 65)⟩,Z900,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2801 u117 117)⟩,⟨Z320,(R u85 Z1169 85),Z2050,(R Z3208 u125 125)⟩,⟨Z519,Z1527,Z2346,Z3456⟩,⟨Z712,Z1729,(R (R Z2460 u44 44) u64 64),Z3758⟩⟩,⟨⟨(R u65 Z127 65),(R u91 (R u84 Z971 84) 91),Z1957,Z2840⟩,⟨Z378,Z1218,(R u122 Z2157 122),Z3300⟩,⟨(R u91 Z555 91),Z1548,Z2372,Z3564⟩,⟨Z773,Z1771,Z2560,Z3824⟩⟩,⟨⟨(R u84 Z175 84),(R u85 Z1066 85),(R u101 Z1995 101),(R Z2883 u64 64)⟩,⟨Z463,Z1305,Z2251,Z3325⟩,⟨(R Z612 u92 92),Z1587,Z2392,Z3620⟩,⟨Z791,(R Z1814 u97 97),Z2650,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3951,(R u1 Z36 1),(R u1 Z36 1)⟩,Z817,Z1865,Z2771⟩,⟨Z284,Z1128,Z2030,(R u122 (R u121 Z2982 121) 122)⟩,⟨Z502,(R (R Z1496 u89 89) u125 125),(R u101 Z2317 101),Z3427⟩,⟨(R Z668 u69 69),Z1642,Z2425,Z3712⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4130 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z906 u17 17) u20 20),(R u37 Z1908 37),Z2811⟩,⟨Z335,Z1190,Z2054,Z3246⟩,⟨Z539,Z1533,Z2353,Z3467⟩,⟨Z721,(R Z1737 u33 33),Z2472,Z3762⟩⟩,⟨⟨Z139,(R (R u84 Z1036 84) u92 92),(R u37 Z1961 37),(R Z2853 u117 117)⟩,⟨Z403,Z1222,Z2170,Z3310⟩,⟨Z560,Z1557,Z2377,Z3570⟩,⟨Z777,Z1796,(R Z2567 u58 58),Z3830⟩⟩,⟨⟨(R u84 Z179 84),(R u21 Z1078 21),(R u101 Z1999 101),Z2888⟩,⟨Z473,(R (R Z1313 u25 25) u58 58),Z2258,Z3331⟩,⟨(R Z617 u92 92),(R u91 Z1592 91),Z2401,Z3645⟩,⟨Z795,Z1837,Z2676,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3970,(R u1 Z41 1),(R u1 Z41 1)⟩,Z821,Z1869,Z2791⟩,⟨Z288,(R u21 Z1133 21),Z2042,(R u59 (R u57 Z3013 57) 59)⟩,⟨Z508,Z1507,Z2332,Z3433⟩,⟨Z688,(R Z1655 u92 92),Z2430,Z3718⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4151 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u84 Z923 84),(R u37 Z1913 37),Z2815⟩,⟨(R Z352 u69 69),Z1202,Z2058,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u91 Z544 91),Z1539,Z2361,Z3519⟩,⟨Z743,Z1753,Z2483,Z3778⟩⟩,⟨⟨Z152,(R (R u84 Z1040 84) u92 92),(R u37 Z1971 37),(R Z2858 u117 117)⟩,⟨(R u1 Z417 1),(R u84 Z1226 84),Z2203,(R Z3315 u124 124)⟩,⟨(R Z590 u44 44),Z1573,Z2383,Z3610⟩,⟨Z781,Z1800,Z2639,Z3861⟩⟩,⟨⟨(R u84 Z183 84),(R u21 Z1082 21),Z2016,Z2901⟩,⟨Z479,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2267,Z3340⟩,⟨Z622,(R u91 Z1598 91),Z2409,Z3660⟩,⟨Z805,(R Z1843 u44 44),(R u84 Z2683 84),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z3978 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,Z825,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2795⟩,⟨Z293,(R u85 Z1159 85),Z2046,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z512,Z1515,Z2342,Z3439⟩,⟨Z700,Z1723,(R (R Z2456 u44 44) u64 64),Z3746⟩⟩,⟨⟨(R u65 Z117 65),(R Z934 u81 81),(R u101 Z1934 101),(R Z2829 u53 53)⟩,⟨Z369,(R u84 Z1214 84),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3293⟩,⟨(R u91 Z548 91),Z1543,Z2368,Z3525⟩,⟨Z751,(R Z1761 u97 97),Z2487,Z3810⟩⟩,⟨⟨(R Z164 u20 20),(R u21 Z1050 21),(R u101 Z1985 101),Z2878⟩,⟨(R u65 Z443 65),Z1288,(R (R Z2220 u105 105) u123 123),Z3319⟩,⟨Z600,Z1583,Z2388,Z3616⟩,⟨Z786,Z1810,(R Z2645 u123 123),Z3875⟩⟩,⟨⟨(R u84 Z187 84),(R u85 Z1104 85),Z2020,Z2909⟩,⟨Z491,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z2275 u124 124),Z3357⟩,⟨Z647,Z1627,Z2414,Z3666⟩,⟨Z809,Z1848,(R u84 Z2692 84),Z3919⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
