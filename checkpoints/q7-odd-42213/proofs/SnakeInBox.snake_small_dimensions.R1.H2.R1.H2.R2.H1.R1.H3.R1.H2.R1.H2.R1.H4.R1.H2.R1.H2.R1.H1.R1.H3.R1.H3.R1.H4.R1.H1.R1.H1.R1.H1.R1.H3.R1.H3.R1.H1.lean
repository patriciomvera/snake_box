import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2732400 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (lf 8412526037914533249156) (lf 141300197744817) (lf 136905372803301)) (node (node (lf 7379454317793297612932) (lf 125354526933016) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12684992677) (lf 1695949) (lf 9445818464106941382832)) (node (node (lf 10537312389) (lf 117659019165736) (lf 10537312389) (lf 10537312389)) (lf 1387141674136010772) (lf 1728659) (lf 3260675)) (node (node (lf 103914654638235) (lf 15772221512) (lf 103914654638235) (lf 103914654638235)) (lf 68723570860085) (lf 1008928926708973774) (lf 3326251))) (node (node (node (lf 1409392645) (lf 3211631) (lf 1409392645) (lf 1409392645)) (lf 1384489) (lf 1728707) (lf 1941613)) (node (node (lf 9961593097067841052678) (lf 125354795368476) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 12819243183) (lf 7315496973) (lf 843863)) (node (node (lf 100615985504407) (lf 12080627764) (lf 100615985504407) (lf 100615985504407)) (lf 846777897163456660) (lf 14430036119) (lf 3326221)) (node (node (lf 10551960965571011592206) (lf 131956428636256) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 139101174472891) (lf 1603338648727093284) (lf 3277117))) (node (node (node (lf 1543626759) (lf 3539321) (lf 1543626759) (lf 1543626759)) (lf 101716168319113) (lf 47834058006599) (lf 139104127393965)) (node (node (lf 6493974569610265067656) (lf 136350046027806) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695639569) (lf 6375989263) (lf 208915598770236)) (node (node (lf 153933305790484) (lf 13087801408) (lf 153933305790484) (lf 153933305790484)) (lf 101717107974297) (lf 14967070875) (lf 3375385)) (node (node (lf 106113677910173) (lf 16912449643) (lf 106113677910173) (lf 106113677910173)) (lf 1564735) (lf 131407143297191) (lf 3293509))) (node (node (node (lf 22541666164741) (lf 117657408552976) (lf 22541666164741) (lf 22541666164741)) (lf 1532077) (lf 12101532526851584983048) (lf 1080995317913600174)) (node (node (lf 12013756563) (lf 15302156388) (lf 12013756563) (lf 12013756563)) (lf 106114751733905) (lf 53331750412305) (lf 141304224751857)) (node (node (lf 102815008776339) (lf 15033983072) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 16980353181) (lf 3162407)) (node (lf 55528088969221) (lf 96114251522628260181950494) (lf 66527500738601) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1204357) (lf 1204357)) (lf 56627600613383) (lf 141300197695665) (lf 136905372803241)) (node (node (lf 9887797121271134789636) (lf 138548666662936) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906349229) (lf 1794255) (lf 2056371)) (node (node (lf 1237015) (lf 131952670539816) (lf 1237015) (lf 1237015)) (lf 1387141674136010772) (lf 1810643) (lf 3326211)) (node (node (lf 121506840682645) (lf 13422805064) (lf 121506840682645) (lf 121506840682645)) (lf 68723839311925) (lf 1585320401457348688) (lf 3244337))) (node (node (node (lf 9463472261) (lf 3408241) (lf 9463472261) (lf 9463472261)) (lf 57727649128485) (lf 55530236715013) (lf 68726792429645)) (node (node (lf 96216999387271) (lf 138548935098396) (lf 96216999387271) (lf 96216999387271)) (lf 16040452263) (lf 13758931085) (lf 25233924200)) (node (node (lf 118208171532435) (lf 109963377180726) (lf 118208171532435) (lf 118208171532435)) (lf 101717107957927) (lf 2040023) (lf 3260687)) (node (node (lf 88521357615247) (lf 15301697636) (lf 88521357615247) (lf 88521357615247)) (lf 106115557138605) (lf 125909316706469) (lf 3277119))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (lf 8560081976655523119240) (lf 127007486189767) (lf 1957999)) (node (node (lf 7674638256168252850312) (lf 12080930868) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783081) (lf 14027448463) (lf 141304224768189)) (node (node (lf 10805780631) (lf 125357211287616) (lf 10805780631) (lf 10805780631)) (lf 101717107875993) (lf 1810525) (lf 3490073)) (node (node (lf 8265006124671624773784) (lf 136355548954736) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 35738356211759) (lf 1071984270166769830) (lf 3375433))) (node (node (node (lf 40134926016521) (lf 138548129792016) (lf 40134926016521) (lf 40134926016521)) (lf 1532067) (lf 13490512009) (lf 13577312605488510992432)) (node (node (lf 29138736029715) (lf 16107462768) (lf 29138736029715) (lf 29138736029715)) (lf 7084346957107568115856) (lf 62128917192777) (lf 141303956250849)) (node (node (lf 981886983952621714) (lf 16107724912) (lf 981886983952621714) (lf 981886983952621714)) (lf 1414164371881811994) (lf 53332690034775) (lf 3309863)) (node (lf 88255274414894044026257412) (lf 106115691372703) (lf 62129453998121) (lf 3293521)))) (node (node (node (node (lf 1335431) (lf 3391845) (lf 1335431) (lf 1335431)) (lf 100616656707719) (lf 9445602264933595545760) (lf 9150634525732254580904)) (node (node (lf 95118293082253) (lf 10940022812) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 1679437) (lf 137454121795762)) (node (node (lf 17044108140551) (lf 100067638165556) (lf 17044108140551) (lf 17044108140551)) (lf 99517816152213) (lf 1810581) (lf 3514795)) (node (node (lf 8117414157133615939732) (lf 14362173526) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33538661785629) (lf 17248821409) (lf 3424565))) (node (node (node (lf 11074117765) (lf 3506545) (lf 11074117765) (lf 11074117765)) (lf 10920940888539839889416) (lf 15369576645) (lf 139104396091621)) (node (node (lf 96217938911367) (lf 100066161770526) (lf 96217938911367) (lf 96217938911367)) (lf 35737416622121) (lf 1695823) (lf 140754200363192)) (node (node (lf 118209782210711) (lf 126456051843126) (lf 118209782210711) (lf 118209782210711)) (lf 105015642742935) (lf 2039961) (lf 3195157)) (node (node (lf 122606218076303) (lf 138553766936676) (lf 122606218076303) (lf 122606218076303)) (lf 139101174472877) (lf 1062977070778040484) (lf 3440961))) (node (node (node (lf 13355835527) (lf 3539325) (lf 13355835527) (lf 13355835527)) (lf 385069) (lf 118211393151111) (lf 69826438094895)) (node (node (lf 1812111379) (lf 1335363) (lf 1812111379) (lf 1812111379)) (lf 132504104607919) (lf 16040845519) (lf 139104127525053)) (node (node (lf 10404368998033204142098) (lf 131954281152576) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184565) (lf 53332555702301) (lf 3326235)) (node (node (lf 1351843) (lf 16644030584) (lf 1351843) (lf 1351843)) (lf 69823350956079) (lf 57731273498665) (lf 3490121))) (node (node (node (lf 92919001325703) (lf 98966247473176) (lf 92919001325703) (lf 92919001325703)) (lf 4094042157) (lf 647245) (lf 132507192107185)) (node (node (lf 29139004465157) (lf 1032227) (lf 29139004465157) (lf 29139004465157)) (lf 12550840499) (lf 101553901283135817486237712) (lf 1157563659344150720)) (node (node (lf 33537050976269) (lf 16913031292) (lf 33537050976269) (lf 33537050976269)) (lf 16845889723) (lf 69825498701911) (lf 3457321)) (node (lf 99517145063557) (lf 864796144299262110) (lf 128108608659657) (lf 3391835)))) (node (node (node (node (lf 873787397950718084) (lf 3244397) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875364007) (lf 565315) (lf 1941739)) (node (node (lf 918828891648401540) (lf 13087506460) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243495) (lf 5436448781) (lf 991287)) (node (node (lf 47830433718279) (lf 123157382692916) (lf 47830433718279) (lf 47830433718279)) (lf 846777897163571364) (lf 52232641372183) (lf 3195149)) (node (node (lf 1302559) (lf 138552827412566) (lf 1302559) (lf 1302559)) (lf 95507501207548606221221916) (lf 59930430971941) (lf 3522871))) (node (node (node (lf 7231862348606289805445) (lf 3424633) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716168335525) (lf 13758931077) (lf 139104396091565)) (node (node (lf 10035389090457605734408) (lf 117658348077086) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 62125695672361) (lf 6375989319) (lf 1135045110511911098)) (node (node (lf 1253401) (lf 136351656640566) (lf 1253401) (lf 1253401)) (lf 855785096552431766) (lf 6376087579) (lf 3211543)) (node (node (lf 8191210140627843104910) (lf 15436071014) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 139100905971869) (lf 1892455) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 92368640737296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 483375) (lf 1646665) (lf 132507192058063)) (node (node (lf 12013707411) (lf 14362001443) (lf 12013707411) (lf 12013707411)) (lf 132503030833321) (lf 1712209) (lf 1139548160517701820)) (node (node (lf 102815008792731) (lf 13422362691) (lf 102815008792731) (lf 102815008792731)) (lf 7084382990303170461848) (lf 14832853149) (lf 3359007)) (node (lf 1351717) (lf 69823216607263) (lf 66528037642341) (lf 3244363))) (node (node (node (lf 110510650499205) (lf 13087473688) (lf 110510650499205) (lf 110510650499205)) (lf 7315365933) (lf 745551) (lf 9445818464107210014928)) (node (node (lf 12147925139) (lf 105564391079976) (lf 12147925139) (lf 12147925139)) (lf 12550824083) (lf 8855446076609906966728) (lf 3187075)) (node (node (lf 10478164980977407000588) (lf 123158724870216) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 35738222026805) (lf 69825498701855) (lf 3195179)) (node (lf 125906229436549) (lf 175926223028284) (lf 132506789404841) (lf 3293533))))) (node (node (node (node (node (lf 286725) (lf 3375457) (lf 286725) (lf 286725)) (lf 8412526040113556504708) (lf 141300197744801) (lf 132506789388489)) (node (node (lf 7379454317793767399558) (lf 126454038577176) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 11611185293) (lf 1679555) (lf 9445818463007429755056)) (node (node (lf 12147990677) (lf 123156577386536) (lf 12147990677) (lf 12147990677)) (lf 169328817643556) (lf 14698602707) (lf 3285391)) (node (node (lf 121506840682651) (lf 131954818023496) (lf 121506840682651) (lf 121506840682651)) (lf 68723570860061) (lf 1008928926708908190) (lf 3440943))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (lf 22542605918217) (lf 1859779) (lf 68727060930661)) (node (node (lf 9961593105863934074886) (lf 10469859356) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16040468655) (lf 14027432133) (lf 843831)) (node (node (lf 100615582834823) (lf 105565330604086) (lf 100615582834823) (lf 100615582834823)) (lf 1499191) (lf 999917328870719638) (lf 3162383)) (node (node (lf 10551960982613777399830) (lf 136354475212896) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 103916399665309) (lf 13134568226422339960868) (lf 3162431))) (node (node (node (lf 2617434119) (lf 3187075) (lf 2617434119) (lf 2617434119)) (lf 128105521160357) (lf 56630687899719) (lf 8855504637150434525356)) (node (node (lf 7674566190327676371080) (lf 138549069316126) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446929) (lf 14027448519) (lf 208915598639164)) (node (node (lf 1261021641035644936) (lf 109964048269376) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614297269) (lf 14698569883) (lf 3408153)) (node (node (lf 106113677910161) (lf 16913358972) (lf 106113677910161) (lf 106113677910161)) (lf 35738356244535) (lf 1071984270166999238) (lf 3342661))) (node (node (node (lf 40133852209157) (lf 123154966773776) (lf 40133852209157) (lf 40133852209157)) (lf 1433763) (lf 12101532530700077023240) (lf 1076488969238724782)) (node (node (lf 7748434236364146507923) (lf 15436374118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607913) (lf 53331750395977) (lf 141304224751841)) (node (node (lf 120409073901723) (lf 15301640259) (lf 120409073901723) (lf 120409073901723)) (lf 4228358203) (lf 139103053652125) (lf 3211559)) (node (lf 55528894341157) (lf 106115691405495) (lf 57731139051561) (lf 3211601)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (lf 88859811120685952352403462) (lf 141300197695649) (lf 132506789159081)) (node (node (lf 86321394720901) (lf 10201579544) (lf 86321394720901) (lf 86321394720901)) (lf 15906218125) (lf 1925327) (lf 1859795)) (node (node (lf 17044108140563) (lf 136350717116456) (lf 17044108140563) (lf 17044108140563)) (lf 1387141674136010772) (lf 1728709) (lf 3350935)) (node (node (lf 121506840682637) (lf 123159664394326) (lf 121506840682637) (lf 121506840682637)) (lf 35738221912093) (lf 193520556818524) (lf 3260721))) (node (node (node (lf 10000343173) (lf 3441009) (lf 10000343173) (lf 10000343173)) (lf 10920688686960707141640) (lf 11953832472922519257092) (lf 68726792429613)) (node (node (lf 113809185431687) (lf 10470015004) (lf 113809185431687) (lf 113809185431687)) (lf 12819226767) (lf 15906611405) (lf 17249018089)) (node (node (lf 118209782145171) (lf 117659958689846) (lf 118209782145171) (lf 118209782145171)) (lf 105015777091751) (lf 1761433) (lf 3490065)) (node (node (lf 122606352326811) (lf 15772450916) (lf 122606352326811) (lf 122606352326811)) (lf 106115557138589) (lf 128108474179749) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (lf 8560118005452542083208) (lf 127008023060679) (lf 69826572574823)) (node (node (lf 7674638256168252833928) (lf 12215148598) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524493969) (lf 14966972615) (lf 139105067180253)) (node (node (lf 10268893321) (lf 126456722931776) (lf 10268893321) (lf 10268893321)) (lf 136901614297257) (lf 68725987057755) (lf 3522841)) (node (node (lf 8265006124671490523280) (lf 138554572243056) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738356211743) (lf 1071983720075411622) (lf 3408201))) (node (node (node (lf 40134926082057) (lf 9664708624) (lf 40134926082057) (lf 40134926082057)) (lf 1053944579064430754) (lf 14027399365) (lf 13577312605488242360368)) (node (node (lf 15944596496389) (lf 16643981347) (lf 15944596496389) (lf 15944596496389)) (lf 8855301943827497320616) (lf 53331750363153) (lf 141303956250817)) (node (node (lf 1286173) (lf 16643981379) (lf 1286173) (lf 1286173)) (lf 12819341499) (lf 69825498701915) (lf 3326247)) (node (lf 99517413531813) (lf 106115691307167) (lf 66527500509225) (lf 3342673)))) (node (node (node (node (lf 1597575) (lf 3539301) (lf 1597575) (lf 1597575)) (lf 127005875314855) (lf 9445602264933595480224) (lf 9150666052578913616040)) (node (node (lf 112710479126669) (lf 92369446043676) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 5436448837) (lf 1040505)) (node (node (lf 30238650343447) (lf 105565196386356) (lf 30238650343447) (lf 30238650343447)) (lf 103916265447589) (lf 1613973) (lf 3547567)) (node (node (lf 8117414157133615939724) (lf 15772336214) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723570810925) (lf 15504023779) (lf 3473717))) (node (node (node (lf 13221601413) (lf 3539313) (lf 13221601413) (lf 13221601413)) (lf 10920940892388331929608) (lf 13490495621) (lf 132507057823949)) (node (node (lf 927837191354310790) (lf 105563719991326) (lf 927837191354310790) (lf 927837191354310790)) (lf 62125695688745) (lf 6376005711) (lf 16980599003)) (node (node (lf 118209782145159) (lf 12214689846) (lf 118209782145159) (lf 118209782145159)) (lf 855785096552530086) (lf 1794139) (lf 3277077)) (node (node (lf 7010483411371519295630) (lf 15301853284) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 139101174472861) (lf 1044961022799544484) (lf 3473729))) (node (node (node (lf 11208417415) (lf 3359103) (lf 11208417415) (lf 11208417415)) (lf 483373) (lf 127008023044231) (lf 110621361578709332567834702)) (node (node (lf 1812127763) (lf 1597603) (lf 1812127763) (lf 1812127763)) (lf 132503030849681) (lf 14966972559) (lf 1153060609606910172)) (node (node (lf 10404369013426366930962) (lf 136352327729216) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 136901614280873) (lf 68725987057693) (lf 3391773)) (node (node (lf 1368227) (lf 16912466044) (lf 1368227) (lf 1368227)) (lf 69823350956063) (lf 62129454243913) (lf 3539273))) (node (node (node (lf 110512261111943) (lf 100065759117336) (lf 110512261111943) (lf 110512261111943)) (lf 7315267629) (lf 630851) (lf 141303419363537)) (node (node (lf 10182836931262867980292) (lf 1335422) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12148170899) (lf 132505178595473) (lf 1157563658807279808)) (node (node (lf 51129237020685) (lf 1032259) (lf 51129237020685) (lf 51129237020685)) (lf 12550824091) (lf 53332690001951) (lf 3506473)) (node (lf 125906229469349) (lf 1581121) (lf 128108608659625) (lf 3178845)))) (node (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (lf 127005875298439) (lf 581699) (lf 1958123)) (node (node (lf 918828892453707908) (lf 109961632350236) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449468967) (lf 6241755205) (lf 1040487)) (node (node (lf 47832447000599) (lf 12080472116) (lf 47832447000599) (lf 47832447000599)) (lf 846777897163571348) (lf 1540282755446259734) (lf 3244301)) (node (node (lf 34636696870935) (lf 14362329174) (lf 34636696870935) (lf 34636696870935)) (lf 95509714816837451367415836) (lf 59930162274341) (lf 3359035))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (lf 101716705222823) (lf 15369543813) (lf 132507057627309)) (node (node (lf 97316510998665) (lf 123155906297886) (lf 97316510998665) (lf 97316510998665)) (lf 62126769446957) (lf 7449731143) (lf 2072701)) (node (node (lf 13745439023113) (lf 138550679928886) (lf 13745439023113) (lf 13745439023113)) (lf 855784546461073558) (lf 1558297154291458074) (lf 3227927)) (node (node (lf 8191210140627843072142) (lf 16107044971) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 139100905906333) (lf 128108608643271) (lf 3178821))) (node (node (node (lf 1122313) (lf 100065222246416) (lf 1122313) (lf 1122313)) (lf 876591) (lf 57729796874311) (lf 132507192058031)) (node (node (lf 10403111059) (lf 14362632278) (lf 10403111059) (lf 10403111059)) (lf 106114751766673) (lf 53331750412361) (lf 1153060608667254972)) (node (node (lf 120407194837147) (lf 13423370312) (lf 120407194837147) (lf 120407194837147)) (lf 9150418326558640242840) (lf 139103053766813) (lf 3522847)) (node (lf 29140078370853) (lf 96114251527134608856891438) (lf 62129454227529) (lf 3260747))) (node (node (node (lf 92919001325701) (lf 109961363914776) (lf 92919001325701) (lf 92919001325701)) (lf 11879686309) (lf 876623) (lf 9445818464107210014896)) (node (node (lf 99516071190661) (lf 11274838056) (lf 99516071190661) (lf 99516071190661)) (lf 6863008549520194945170) (lf 8265082710607389065360) (lf 3195139)) (node (node (lf 10478164998020038606868) (lf 125357748158536) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 35738222026781) (lf 105785658223678075989245982) (lf 3244331)) (node (lf 6641602578041397330052) (lf 175926223028272) (lf 136904835915977) (lf 3342685))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408225) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 141300197728441) (lf 132506789388457)) (node (node (lf 7379454317793767399556) (lf 131951596797976) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 15906218149) (lf 1794253) (lf 2056419)) (node (node (lf 12147925125) (lf 125355600674856) (lf 12147925125) (lf 12147925125)) (lf 169328817643540) (lf 14430134419) (lf 3293443)) (node (node (lf 103914386186389) (lf 136352864600136) (lf 103914386186389) (lf 103914386186389)) (lf 35738221977645) (lf 1843297) (lf 3178801))) (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (lf 26940786663433) (lf 1613893) (lf 68727060930637)) (node (node (lf 9961593105864873598982) (lf 131951865233436) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12819226791) (lf 15906513101) (lf 712759)) (node (node (lf 118209782161559) (lf 12214362166) (lf 118209782161559) (lf 118209782161559)) (lf 34638307581975) (lf 1843415) (lf 3211535)) (node (node (lf 10551960982613777399822) (lf 138553498501216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 139100906021045) (lf 128108474425541) (lf 3211583))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (lf 6789194545579406164104) (lf 47833655336967) (lf 9298240007368015970476)) (node (node (lf 7674638247921714299016) (lf 10604232734) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 91882494582086001678942224) (lf 14966989007) (lf 1711436585126035516)) (node (node (lf 153933305790472) (lf 117660629778496) (lf 153933305790472) (lf 153933305790472)) (lf 106115288719529) (lf 16846119067) (lf 3424537)) (node (node (lf 106113677893777) (lf 1032299) (lf 106113677893777) (lf 106113677893777)) (lf 35738356244511) (lf 1071984270166999206) (lf 3293511))) (node (node (node (lf 22541666230281) (lf 125353990062096) (lf 22541666230281) (lf 22541666230281)) (lf 1532079) (lf 12101532530700077006856) (lf 1974385)) (node (node (lf 1220629) (lf 1335403) (lf 1220629) (lf 1220629)) (lf 132503030800529) (lf 62127843418185) (lf 141304224751809)) (node (node (lf 981886983952629915) (lf 15302418532) (lf 981886983952629915) (lf 981886983952629915)) (lf 4094124059) (lf 9298167940976811278492) (lf 3227943)) (node (lf 55528894275589) (lf 106115691405471) (lf 66528037642313) (lf 3244369)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (lf 100617059377319) (lf 7121298999747529801888) (lf 136904835670185)) (node (node (lf 95117487743109) (lf 86871887822876) (lf 95117487743109) (lf 95117487743109)) (lf 8707709976289488437388) (lf 1794243) (lf 1859763)) (node (node (lf 30238247673875) (lf 138549740404776) (lf 30238247673875) (lf 30238247673875)) (lf 103916265447603) (lf 1728661) (lf 3416479)) (node (node (lf 6936696433977169445004) (lf 125358687682646) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723839311917) (lf 193520556818512) (lf 3309873))) (node (node (node (lf 11074084997) (lf 3457393) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331929636) (lf 11953940561512599404548) (lf 110016382146554406048989228)) (node (node (lf 96217938927759) (lf 10940039198) (lf 96217938927759) (lf 96217938927759)) (lf 16040583343) (lf 15906480269) (lf 17249018041)) (node (node (lf 100615985488007) (lf 123157516910646) (lf 100615985488007) (lf 100615985488007)) (lf 105015777091735) (lf 2040033) (lf 3522833)) (node (node (lf 105014166282391) (lf 131956697071716) (lf 105014166282391) (lf 105014166282391)) (lf 139101174472885) (lf 130307497435301) (lf 3375425))) (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034123400) (lf 127007083520135) (lf 69826572574799)) (node (node (lf 1204243) (lf 12885426211) (lf 1204243) (lf 1204243)) (lf 132503030849705) (lf 16040714439) (lf 141304224653533)) (node (node (lf 1269787) (lf 12885778496) (lf 1269787) (lf 1269787)) (lf 136901614297241) (lf 53332555816989) (lf 3277083)) (node (node (lf 303139) (lf 16107159664) (lf 303139) (lf 303139)) (lf 69823350956087) (lf 1908841) (lf 3424585))) (node (node (node (lf 92918464454791) (lf 10939990040) (lf 92918464454791) (lf 92918464454791)) (lf 1417261) (lf 13490495625) (lf 13577312604388730732592)) (node (node (lf 29139004497941) (lf 16644333688) (lf 29139004497941) (lf 29139004497941)) (lf 8855301943827497320592) (lf 62127843385361) (lf 141303956119745)) (node (node (lf 33537051025429) (lf 16644595832) (lf 33537051025429) (lf 33537051025429)) (lf 12685107355) (lf 53332690034719) (lf 3408169)) (node (lf 95119098552453) (lf 105015911309471) (lf 132506789404901) (lf 3359063)))) (node (node (node (node (lf 1335443) (lf 3178861) (lf 1335443) (lf 1335443)) (lf 127004935774343) (lf 9445602264933327044768) (lf 893035)) (node (node (lf 95118293049477) (lf 100066027552796) (lf 95118293049477) (lf 95118293049477)) (lf 3288719375) (lf 6241787981) (lf 991335)) (node (node (lf 47830836387863) (lf 109963242962996) (lf 47830836387863) (lf 47830836387863)) (lf 101716973625493) (lf 120960373522580) (lf 3383707)) (node (node (lf 8117414155484147122316) (lf 131955757547606) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723570810909) (lf 8634112179769926238370) (lf 3506485))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331913224) (lf 125907571875973) (lf 132507057823917)) (node (node (lf 10035244958226898321416) (lf 13087522846) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 62126769446959) (lf 7449747535) (lf 16980598971)) (node (node (lf 7895918115861830975622) (lf 15772074038) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 855785096552530070) (lf 6376104027) (lf 3293461)) (node (node (lf 8191075032088930599054) (lf 131956831289446) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 103915996946589) (lf 1062975421309026468) (lf 3506497))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (lf 876589) (lf 7896134315035445444742) (lf 110620845065368920025317422)) (node (node (lf 10134659219) (lf 13422362659) (lf 10134659219) (lf 10134659219)) (lf 106114751766697) (lf 16040714383) (lf 1153060609606910140)) (node (node (lf 10404369013426501148690) (lf 138551351017536) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 136901614280857) (lf 12839492372788972978204) (lf 3440925)) (node (lf 1466531) (lf 69823216705567) (lf 66527500755017) (lf 3162443))) (node (node (node (lf 84122371432581) (lf 105563317338136) (lf 84122371432581) (lf 84122371432581)) (lf 4094009381) (lf 745549) (lf 141303419363505)) (node (node (lf 99516339626131) (lf 98967321215016) (lf 99516339626131) (lf 99516339626131)) (lf 12550856883) (lf 132505178579089) (lf 1157561459784024256)) (node (node (lf 51131384569877) (lf 1597566) (lf 51131384569877) (lf 51131384569877)) (lf 16845856923) (lf 69825498701903) (lf 3522857)) (node (lf 125905424130181) (lf 35738356260913) (lf 136905372803303) (lf 3244381)))) (node (node (node (node (lf 1409359877) (lf 3342701) (lf 1409359877) (lf 1409359877)) (lf 6715398561535624495238) (lf 1614019) (lf 1925347)) (node (node (lf 17043571204103) (lf 117658213859356) (lf 17043571204103) (lf 17043571204103)) (lf 91277957943850287122137102) (lf 7315497029) (lf 1040471)) (node (node (lf 84023517546408279781031942) (lf 131953475846196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 828761849185206420) (lf 14967038151) (lf 3260685)) (node (node (lf 52231030431767) (lf 125359358771296) (lf 52231030431767) (lf 52231030431767)) (lf 106115557187765) (lf 1603340847951945796) (lf 3178813))) (node (node (node (lf 1543577607) (lf 3473785) (lf 1543577607) (lf 1543577607)) (lf 128105521160359) (lf 8412634141899923931268) (lf 139104127590605)) (node (node (lf 97317584773261) (lf 125354929586206) (lf 97317584773261) (lf 97317584773261)) (lf 35737416572945) (lf 5302181903) (lf 68726792364093)) (node (node (lf 1261021641035644936) (lf 12214845494) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115288719541) (lf 16846135515) (lf 3277079)) (node (node (lf 8191210140077751713934) (lf 16643981419) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 7084401006900703232156) (lf 128108608413863) (lf 3195205))) (node (node (node (lf 22541666164743) (lf 105562780467216) (lf 22541666164743) (lf 22541666164743)) (lf 10994736881380318609442) (lf 12101532530700077023300) (lf 132507191861423)) (node (node (lf 12013723795) (lf 15033720928) (lf 12013723795) (lf 12013723795)) (lf 132504104607917) (lf 62127843434569) (lf 69826438225983)) (node (node (lf 102814874558611) (lf 14362001475) (lf 102814874558611) (lf 102814874558611)) (lf 9150449853405433495704) (lf 16980353229) (lf 3227941)) (node (lf 55528357437477) (lf 96114251527134608856891422) (lf 62129454227497) (lf 3293515))) (node (node (node (lf 110512261111941) (lf 117657945423896) (lf 110512261111941) (lf 110512261111941)) (lf 12685025453) (lf 745539) (lf 8892402629997261095088)) (node (node (lf 12147957909) (lf 13087604776) (lf 12147957909) (lf 12147957909)) (lf 1482805) (lf 1761491) (lf 3227907)) (node (node (lf 10478164998020038606860) (lf 126457259802696) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 68723839311931) (lf 122610245099679) (lf 3260715)) (node (lf 8412526040113757855906) (lf 175926223011888) (lf 136904835915945) (lf 3162463))))) (node (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (lf 30239724216359) (lf 141300197728417) (lf 136904835899561)) (node (node (lf 9887797121270329483268) (lf 136349643374616) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992653) (lf 1695939) (lf 2056403)) (node (node (lf 6641530511650192507012) (lf 11275165736) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 169328347742228) (lf 14698569875) (lf 3318163)) (node (node (lf 121506572230797) (lf 138551887888456) (lf 121506572230797) (lf 121506572230797)) (lf 35738221977629) (lf 53332690051153) (lf 3211569))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (lf 26940786647049) (lf 55530505183301) (lf 68727060930605)) (node (node (lf 87420906365063) (lf 136349911810076) (lf 87420906365063) (lf 87420906365063)) (lf 11745419407) (lf 15906480325) (lf 2039929)) (node (node (lf 100615985488019) (lf 13087719478) (lf 100615985488019) (lf 100615985488019)) (lf 1396149973036613654) (lf 1761481) (lf 3244303)) (node (node (lf 10551960982613777367054) (lf 15033417824) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 139100906021021) (lf 130307497681093) (lf 3244351))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (lf 8560118009301034123428) (lf 98531217821735768159698950) (lf 9298226494919463764140)) (node (node (lf 7674638256168252850316) (lf 11275624488) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 91882494649641645491191824) (lf 16040730831) (lf 141304224768221)) (node (node (lf 153933305774088) (lf 123158187999296) (lf 153933305774088) (lf 153933305774088)) (lf 136902151184567) (lf 9224371956933029675162) (lf 3473689)) (node (node (lf 8264866511433774596240) (lf 1925246) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823350956091) (lf 1044962122311188646) (lf 3342663))) (node (node (node (lf 40133852274697) (lf 136349106503696) (lf 40133852274697) (lf 40133852274697)) (lf 1925295) (lf 13490512069) (lf 13577312605488510992464)) (node (node (lf 15944596496403) (lf 1925283) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607889) (lf 62128917192781) (lf 141304224686273)) (node (node (lf 981886983818403986) (lf 15436636262) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228341787) (lf 1826911) (lf 3260711)) (node (lf 88255274378863047984037892) (lf 106115691372719) (lf 66528037642281) (lf 3260753)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 9445602264933595545776) (lf 9150666052579048063176)) (node (node (lf 112709673787525) (lf 10469269532) (lf 112709673787525) (lf 112709673787525)) (lf 1433647) (lf 1053962173398220994) (lf 1728691)) (node (node (lf 47830433718291) (lf 11275321384) (lf 47830433718291) (lf 47830433718291)) (lf 103915996995749) (lf 1810629) (lf 3449251)) (node (node (lf 8117288054694580748428) (lf 126458199326806) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723839311901) (lf 193520556802128) (lf 3391797))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (lf 89464347790445215167578120) (lf 125907840344261) (lf 110016824881924623630434348)) (node (node (lf 113810124972175) (lf 92369580261406) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 8707854109071898083468) (lf 16712016057)) (node (node (lf 118208171532423) (lf 125356540198966) (lf 118208171532423) (lf 118208171532423)) (lf 101717107859607) (lf 2040009) (lf 3178773)) (node (node (lf 105014032031895) (lf 136354743648356) (lf 105014032031895) (lf 105014032031895)) (lf 106115557073053) (lf 1062977070778040516) (lf 3408193))) (node (node (node (lf 11208351879) (lf 3506557) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034107016) (lf 127008023109831) (lf 69826572574767)) (node (node (lf 1543675923) (lf 12886237248) (lf 1543675923) (lf 1543675923)) (lf 106114751783057) (lf 13893165199) (lf 141304224522429)) (node (node (lf 10404224882845128286226) (lf 15772155968) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288703145) (lf 68725987057741) (lf 3293467)) (node (node (lf 319523) (lf 138555109113976) (lf 319523) (lf 319523)) (lf 35738356146207) (lf 57731273498697) (lf 3457353))) (node (node (node (lf 110510650499207) (lf 92369177608216) (lf 110510650499207) (lf 110510650499207)) (lf 3288703013) (lf 8560226109437932765320) (lf 141303419363565)) (node (node (lf 29138736029701) (lf 16912769148) (lf 29138736029701) (lf 29138736029701)) (lf 12282405043) (lf 62128917192721) (lf 1157563659344281824)) (node (node (lf 51131384569883) (lf 16912449603) (lf 51131384569883) (lf 51131384569883)) (lf 16845873339) (lf 53332690001999) (lf 3424553)) (node (lf 125905692598437) (lf 105015642808479) (lf 136904835916005) (lf 3359067)))) (node (node (node (node (lf 1597587) (lf 3195245) (lf 1597587) (lf 1597587)) (lf 100617059360903) (lf 9445602263833815416992) (lf 909419)) (node (node (lf 112710479093893) (lf 105563585773596) (lf 112710479093893) (lf 112710479093893)) (lf 7449485359) (lf 7315529805) (lf 991319)) (node (node (lf 30238247673863) (lf 117659824472116) (lf 30238247673863) (lf 30238247673863)) (lf 103915996881045) (lf 1761367) (lf 3178765)) (node (node (lf 8117414157133615890572) (lf 136353804124246) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570745373) (lf 1876069) (lf 3522869))) (node (node (node (lf 13221798021) (lf 3408249) (lf 13221798021) (lf 13221798021)) (lf 97318121824421) (lf 15369609413) (lf 139104396091597)) (node (node (lf 10035389073414974177288) (lf 109961766567966) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 35737416605737) (lf 5436465167) (lf 16846119099)) (node (node (lf 7896026205551489900690) (lf 131953610063926) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 828762948696850582) (lf 6241869851) (lf 3162391)) (node (node (lf 8191210140627843104918) (lf 136354877866086) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971885) (lf 1062977070777794724) (lf 3522881))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (lf 385059) (lf 8486430125394151096454) (lf 110621361574202983892762670)) (node (node (lf 10403094675) (lf 13423108168) (lf 10403094675) (lf 10403094675)) (lf 97318390276241) (lf 8781650092566125265038) (lf 1153060609606779068)) (node (node (lf 87421711769747) (lf 12885934144) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184553) (lf 16980353243) (lf 3522845)) (node (lf 1859747) (lf 69823216672815) (lf 57731273269289) (lf 3195211))) (node (node (node (lf 92918464454789) (lf 10201096216) (lf 92918464454789) (lf 92918464454789)) (lf 3020201997) (lf 876621) (lf 132507057856721)) (node (node (lf 10537312403) (lf 100066832859176) (lf 10537312403) (lf 10537312403)) (lf 12282388627) (lf 132505178546321) (lf 3162371)) (node (node (lf 10478020865789331144716) (lf 117661166649416) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1548349) (lf 53332689936415) (lf 3162411)) (node (lf 125906229502117) (lf 1441187619047702576) (lf 132506789404873) (lf 3277149)))) (node (node (node (node (lf 4630585349) (lf 3162479) (lf 4630585349) (lf 4630585349)) (lf 8486285992611741450374) (lf 1630403) (lf 2056427)) (node (node (lf 25840603766799) (lf 123155772080156) (lf 25840603766799) (lf 25840603766799)) (lf 11879702695) (lf 7315628109) (lf 1040439)) (node (node (lf 100615582834835) (lf 136351522422836) (lf 100615582834835) (lf 100615582834835)) (lf 846776247694688404) (lf 14967038103) (lf 3293453)) (node (node (lf 10551816850382935736334) (lf 15772418144) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 106115557187741) (lf 1603340847951945764) (lf 3195197))) (node (node (node (lf 4764803079) (lf 3506553) (lf 4764803079) (lf 4764803079)) (lf 101716705222821) (lf 1630279) (lf 139104127590573)) (node (node (lf 97317584773257) (lf 131951999451166) (lf 97317584773257) (lf 97317584773257)) (lf 62126769446953) (lf 7449862223) (lf 208915598770268)) (node (node (lf 1261021641035644936) (lf 12885450816) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101717107974313) (lf 16846151899) (lf 3293463)) (node (node (lf 88521357631633) (lf 16644923512) (lf 88521357631633) (lf 88521357631633)) (lf 9298023808194401632412) (lf 127008828350631) (lf 3227973))) (node (node (node (lf 40133852209159) (lf 109960827043856) (lf 40133852209159) (lf 40133852209159)) (lf 1433773) (lf 12101424440460528091144) (lf 131407143362735)) (node (node (lf 14161207443) (lf 15301640227) (lf 14161207443) (lf 14161207443)) (lf 132503030833297) (lf 62128917192783) (lf 1720444884026638398)) (node (node (lf 120407060603027) (lf 14362894422) (lf 120407060603027) (lf 120407060603027)) (lf 9150449853405299277976) (lf 14832738461) (lf 3326245)) (node (lf 55528894308389) (lf 96114251527134608588390430) (lf 66527500738633) (lf 3342667))) (node (node (node (lf 7379382255801213173892) (lf 123155503644696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906250925) (lf 12175328519692063703106) (lf 9445818464107209818288)) (node (node (lf 99516339626117) (lf 109962437656616) (lf 99516339626117) (lf 99516339626117)) (lf 33538661720085) (lf 1794259) (lf 3252619)) (node (node (lf 10478164998020038557708) (lf 13422649416) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 33539064504349) (lf 122609976598687) (lf 3309867)) (node (lf 8412490009117514285188) (lf 141300197744829) (lf 128108608430249) (lf 3211615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe1c36c8561114d 0x20ec40349d586ee 0x162c4ecc74513af 0x2776177833493b7) (w 0x277e07f81f10641 0x20a4408c84b1021 0x1c543f6851a9053 0x15cc4f0c1450e82)) (q (w 0x266254809893c7 0x1fb24f2c5730a35 0x212c42449e790aa 0x1afc4f5c80513d3) (w 0x153c4f7c58b13db 0x18400249f18c52 0x1a342e249f380ba 0x65c1b6816893eb))) (q (q (w 0x215442949f7831e 0xbdc17a816693f3 0x279608a89e493f7 0x251a3b3c8230ecd) (w 0x25524fec6e50dc6 0x26964fe89a50dda 0x27f61f283eb04d5 0x27fe48f852f1229)) (q (w 0x28064a9852f1285 0x1d523a9c84b0ea5 0x1eba3aac7911076 0x1b944ab4a039096) (w 0x21143eb4a0593a6 0x282642a8802940f 0x1e42505c58d10a6 0x28144e84a0d9076)))) (q (q (q (w 0x282650487ec941f 0x202a508c2130b8d 0x16343da880b901a 0x2856501878e9427) (w 0x1ca2180c30107ee 0x21543d643f78e06 0x1ca60f5826a8e07 0x1b6250bc2d504d5)) (q (w 0x1b6a50cc5490c42 0x1c1c39f4a1b8c62 0x1cfe34486d48e0f 0x1f7250ec0fd1241) (w 0x97423f877f1002 0x2886179831a943f 0x3e400c4a2381f2 0x289e1d686d6944b))) (q (q (w 0x1e0612e870b0f01 0x28a61f482110671 0x1b5a515c2f70669 0x1a744e84a2d8772) (w 0x28c635a826a945f 0x9aa39dc8350e75 0x212c3c74a3384f6 0x23b44b68018946b)) (q (w 0x158c31b86da92db 0x28e64068794946f 0xc6a51dc2130b91 0x28fe0818a3d8772) (w 0x28f608182ef1479 0x92a381c70310a5 0x1b6a429c1d103a6 0x20ec41c4a418c42))))) (q (q (q (q (w 0x151a521c7b11073 0x1dfc12e4a458d66 0x291e081831a8eff 0x2926283815f0a8d) (w 0x22d645688b50031 0x74c0ea83371195 0x113c22489769497 0x2836506884c949b)) (q (w 0x154c1ca86c3060a 0x1b0a528c0ed149f 0x4145124a53941a 0x29562a986c2944b) (w 0x266a52bca150609 0x191c33e4a598d3e 0x21c41a1887294b7 0xd341aa891094bb))) (q (q (w 0x280c424435594ba 0xc0a52ec3f91407 0x20ec3d84a0d941a 0x29861fe8a5f8ede) (w 0x6cc26585410b01 0x10c42d945818376 0x298e35b86908863 0x294c1814a6589fe)) (q (w 0x222a529c3950aa6 0xf4c1fd4a678d3a 0x29ae41d87cc94d3 0x29be2318a6d900e) (w 0x20d437e4a718b1a 0x16cc142864494e7 0xedc1354a758b5e 0x29e641d876e94ef)))) (q (q (q (w 0x152428a4a7b9056 0x29de1d28a7694fb 0x1a7443e4a7f8636 0x29cc3ec4a818a52) (w 0x1b02539c47f000a 0x202c2c64a838c42 0x2a1e4f68588950b 0x2a2638688490d85)) (q (w 0x163c545c9eb0d85 0x1ca6394831c951b 0xc72547c43b14e9 0x2a044454a9185de) (w 0x56c2ad85469527 0x2a5e178826a952b 0xc6a54cc63d0b5d 0xeec1354a9b86ee))) (q (q (w 0x77c2d043a7874e 0x1c263858708953b 0x9aa385c2f301c5 0xc7418d83ed0502) (w 0x1a4254fc2ef13ba 0x140c35b8aa185ea 0x288607a8a209547 0x2a962ee81df0459)) (q (w 0x163a553c2f504d5 0x2aae35f8aa993d6 0x2ab60ef85e30b41 0xfe252eca5d0d85) (w 0x2ac61828aaf942a 0x162a559c4e90b1d 0x9fc33c4ab59516 0x28242c54ab78d02)))))) (q (q (q (q (q (w 0x14bc22a4ab993ca 0x2af650186c09577 0x251448b838907fa 0x188410e83470686) (w 0x1a0433c82af0476 0x1a7c4954abf83a6 0xe2453082329583 0x245c03585e9057e)) (q (w 0xd1c1a18901128a 0x2afc4ca8ac10426 0x77c48b4a61840a 0x25142d88351131a) (w 0x8cc11882bf03b2 0x118c3e887110ee6 0x191403585e909d2 0x83c3408901132a))) (q (q (w 0x130c530825f053e 0x14bc22a89770902 0x10fc20f899b1326 0x16fc2e08057040a) (w 0x1632388c5bd0d76 0x29863e6870f100e 0x1ac55fc5e914e1 0x2b1621f8ac389d2)) (q (w 0x23dc562852f1251 0x2b26352893c958f 0x15c45624acb8d3a 0x2b3634e89cc958b) (w 0x14bc22a84c30d02 0x2b461a38aca959f 0x130c340869f126d 0x2b4e20f852f08aa)))) (q (q (q (w 0xa7c569869f158d 0x15c402b81d3043a 0x278e08a89e2958f 0x1d0a56ac69d0e21) (w 0x2b5e0a386c513d2 0x24840768553071e 0x8740ac83431156 0x19e414f826b0c42)) (q (w 0x271c0e98681156e 0x1f4640687d095b3 0x8cc2318adb8ee6 0x2b7615f85e909d2) (w 0x874197832b0379 0x27343408ad9053e 0x1ac4f188c515ba 0x262426784c30996))) (q (q (w 0x243c4ab852f08aa 0x10fc20f8ad115aa 0x170402b820503a6 0x2732568c7110b7a) (w 0x84c5654ad395a6 0x1c463888ad115ab 0x51c3a5c7130e95 0x2a4c294871095a3)) (q (w 0x10541d789fc8e23 0x51256cc1c1082e 0x13bc2c64adf8212 0x16f438886b095c3) (w 0x2b8e37e80048e23 0xa7c2074ae58dfe 0x276c0a34ae7854a 0x2ba62a280e293b7))))) (q (q (q (q (w 0x26b456ec06b15b9 0x1182575c9051292 0x5640db4aed8bc6 0x2bc61bb86c295df) (w 0x298a579c0650289 0x1ac5764af58a06 0x2bde084814095db 0x2a6a57cc49d0d7d)) (q (w 0x1ac44d4a9b81ca 0x2a9c19a4afb9126 0xc6257ec1d30432 0x275c3b74aff85de) (w 0xbd41b8869093af 0x8640e9826b15fa 0x1dd638987749603 0x623ccc7130f31))) (q (q (w 0xc6c4ef8b0385e6 0x2c16107826a93bf 0x2c1e27485e908c5 0x5640c94b0980d6) (w 0x2c360ac826a9617 0x2a42389c7130f2d 0x29b42c74a918686 0x2c46274845c961f)) (q (w 0x11823bdc77b04b9 0x178c4d64b1380d6 0x1ac5838461162b 0x2c663ec847e962f) (w 0x24a258dc39d04d5 0xe8c1354b1d8d3e 0xd4c4ef83a3876a 0xc6c0f88b02876b)))) (q (q (q (w 0xdbc39449df8642 0x2422394c61f0d12 0x20b2581c4e900d6 0x2c7e404882d905e) (w 0x2732590c58f0cda 0x2a82591c9d30dc2 0x8ec135821d0d6a 0x74c3408ab7053e)) (q (w 0x2a860ad85468477 0x2ade3c7884b0e85 0x2a92592c8110f95 0x260c48a897b057e) (w 0x1dd41184aa591fe 0x1ac2f48b070fa6 0x2c9e4a188f912a2 0x202594c0350635))) (q (q (w 0xa0418d4b2b805a 0x1f3e41787ce965b 0x38417d4b2f8e8e 0x2cc6597814681c3) (w 0xfea599c34315fd 0x2cc45834b358f62 0x27642c74b3180d6 0x1bf44f94b37828e)) (q (w 0xd0c4ee4b398dfe 0x2cf631f85b09677 0x1bde37c86f70009 0x1d1c37cc82f0ee1) (w 0x20be2b98ab88ee3 0x2ae61fe8a890f5d 0xed60e983b50439 0x1d1259fc1170289))))))) (q (q (q (q (q (q (w 0x2d0e3d88b419076 0x23125a2c3fb0282 0x24aa5a3c99b13ca 0x25125a4c945068e) (w 0x2d2e4ab8529158e 0x265255dc41f1575 0x2934340890115ba 0x2d3621f84c3089e)) (q (w 0x2d345a7c5291575 0x16f42e08057040a 0x2b744c44b519526 0x10fc563890f16a7) (w 0x2b4c563c517040a 0x14bc22a84c30d02 0x8645a58b510a2e 0x15c20f829f041e))) (q (q (w 0x2b4e2de8a930b82 0xdb45a8c2890779 0x142436b86d3074e 0x107c567436d8d22) (w 0x17042de80570a2e 0x2d5655b8306959f 0x2d4a5abc063028d 0x1a745acc90f0a5e)) (q (w 0x2a4c102843f159e 0x25442748abe959f 0x15c422a84c30d02 0x23e44ab852f00d6) (w 0x107c3538acf1402 0x15c28b8a93087e 0x2c9a55fc5c10b7a 0x244c4a4852f03be)))) (q (q (q (w 0x11245a94acf91f2 0x2b3c34e8abb121e 0x1994175827b167a 0x2a4c2df8205087e) (w 0x2b4c10e83430a2e 0x16f4358805703a6 0x1a7446242eb957e 0xc02567c06b13c6)) (q (w 0xf4c0ef830181da 0x262445b897b1136 0xddc1d38acf13fe 0x14241b686d7037a) (w 0x19e411d86310d0e 0xcac194832f159a 0x2b3e15781d3043a 0x2b3c593c69d121d))) (q (q (w 0x122c26784c30996 0x145c21f841f08aa 0x16fc353852f00ae 0x2b4c10e83431526) (w 0x16f4358805703a6 0x2afe1758abf0b82 0x1a1c459836d0379 0x130c265823b13c6)) (q (w 0x14bc0358455099e 0x28044a788f912a2 0xcac19482eb157e 0x1a9c10e8343065e) (w 0x15c0e9843f083e 0x1ac454985bf0b82 0xbae28b8ad30b7a 0x1a0429784c308a9))))) (q (q (q (q (w 0x2b54175494f883e 0x2afe52c892a85d7 0x2b3e10982eb0a52 0x22e444e83d30601) (w 0x6f41bb83a703be 0x18c41b686d7131a 0x8ec33c86870a12 0x2d3456e82af132a)) (q (w 0x266c26784c30996 0x2aec4c9891712ee 0xca429489451202 0x8741a1832f0656) (w 0x2b4c175852f159e 0x15c10281d3087e 0x1ac454985bf0b82 0x2b2c55f423b8b7a))) (q (q (w 0x1ac411d83470a52 0x2b744bb423b8b7a 0xbae4a289951202 0xbaa180c1bf032d) (w 0x10fc294852f0d3a 0x8ec37086e5040a 0x24aa195c2131526 0x13a44ca436d8d3a)) (q (w 0xdb2565c9770a13 0x1a744a2436d8d3e 0xdb6294836c959f 0x1e3c182432b8656) (w 0x2b564028ad38e1a 0x1a9459ec5291335 0x2d6e352899a96a7 0x2d761958b531279)))) (q (q (q (w 0x2d625afc52f1311 0x28145918b5d0426 0x2a4c102843f0656 0x29fa11dc23b0d76) (w 0xcae0e9821d05de 0xbcc28a802f0031 0x9f418e824f0d1e 0x29fe51289df03d6)) (q (w 0x1a440f885010031 0x29fc54b8a25063a 0x122424583b50aca 0x14a429784550902) (w 0x83c1a989df0e52 0x28942df85bd0426 0xed620f81d300ae 0x2402394c6a511ed))) (q (q (w 0x29fe29489df964e 0x2a5e11d8585076a 0x1154244823b0d71 0x16ca5acc057083e) (w 0x2b1c4e54b5d8876 0xbac3888b4b158f 0x2d74323867d0de6 0x2d6434885010032)) (q (w 0x10fc1a8830d0626 0x16fc2e085bd040a 0x8ec1da81d31526 0xa7c132825f0b0a) (w 0x115426184810432 0x15c133852f083e 0xc3658e898885d7 0x1c543f6869f168d)))))) (q (q (q (q (q (w 0x10fc1868b170f92 0x59c0dc8515084a 0x1bcc1d584070aca 0x645ae86470cfa) (w 0x161418e868f05e6 0x130c2448481144a 0x1ac420f84550996 0x266c4f188c48f93)) (q (w 0x2c7621f806b0d3e 0x2d664c4869d1499 0x101c0b381b9163a 0x191c33e86f30756) (w 0x1a44280801903f2 0x132c26184890902 0xc3c358841f08aa 0x86429782eb0f92))) (q (q (w 0x99c15382a5053e 0x161454b825f04ca 0x17042df8a930476 0x1ae40e980570b7a) (w 0x115424482650476 0x15c133852f083e 0x24ac562893c82cf 0x16040c081bc85d7)) (q (w 0x278c45889e10212 0x1bac1df893d0ae2 0x1c4403582eb126e 0x59c49d89291256) (w 0x10fc20f84550996 0x161411d8a9300ae 0xa9c132825f152e 0x14a42978219054a)))) (q (q (q (w 0x2d344a78ac682cf 0x81435687111696 0x115411d85c10b7a 0x6065498057083e) (w 0x6437981f914b5 0x1ac418d832105e6 0x28942e085bd0302 0x161411d83b503a6)) (q (w 0x59c10c829f04be 0x14a422a84c30902 0x15c133852f083e 0x231456288be8303) (w 0xc3455f843f105e 0x14542a485650382 0x1a3c1798019006e 0x2b9c18d83210dd6))) (q (q (w 0x12240c08351081a 0x59c29484550902 0xa9414f82190a5e 0x74c02b8a251526) (w 0x2a5c2c2823b083e 0x6065a1814482cf 0x25dc4a2806b07fa 0x1ac52f822a84cf)) (q (w 0x8ae4ab898907fa 0x8aa175c06b0289 0x19f415782670d3a 0x42400c81f90c8e) (w 0x1a4459d86f30a02 0x9ac1ce836f06d6 0x1154240848b0986 0xa04294852f06ee))))) (q (q (q (q (w 0x2a44358831b03b2 0x59c10e834305de 0x107c51283b5152e 0x15c10281d30b0a) (w 0x2a4c2df85c10b7a 0x154c55541678476 0x8ae0778146843b 0x99e0ef85e30461)) (q (w 0x2aea186c69d1331 0x55c0c8439d80ae 0x101e1e08ab0876b 0x24f23e4c5290739) (w 0x142452648b186da 0x113c5ad4509889e 0xdb6458836d0f92 0x253e3a48a390609))) (q (q (w 0x296e0848a398282 0x1a9454bc5291289 0x25416d80c69557 0x49c0ac801904d6) (w 0x2aee1f485810372 0x107c45588c510d6 0x217a55fc05703a6 0x74c44d88b71576)) (q (w 0x132c26184cf0916 0x2b1602b841f08aa 0x227445c8abb10c1 0x2aee02b81d3083e) (w 0x9ac1d78095032d 0x6e400c81590202 0xfa42c04ac7824e 0x15c403589e08b03)))) (q (q (q (w 0x26544e689091306 0x146c504858c963b 0x188c2a48b209413 0x2b1e2f48ac70582) (w 0x243c4558abf1366 0x66402b81d3083e 0x13a42c2858107d2 0x2c862b88a08957f)) (q (w 0x240455d8ac71319 0x13a455f8b21113a 0x15c0e9843f083e 0x160408483e90332) (w 0x13bc5904abb8b0a 0x2aec5268989158a 0x122c10c8213087e 0x4240cc84cb0986))) (q (q (w 0x107c22a84cf0b02 0x1d0a55dc58500ae 0xe540a0817b0ea6 0x2c7455d80ed0aa6) (w 0x36c0848019151e 0xfa40dc8581029a 0x16f40e98585087e 0x122c24082130b7e)) (q (w 0x107c22a84cb099e 0x20bc45b41b980ae 0x122e21f850909d2 0x2c845268b091201) (w 0x1c3c3f687cd168e 0x163c40188070e2a 0x512245c43f0916 0x1ac5848509965e)))))))) (q (q (q (q (q (q (q (w 0x24042b98a088b03 0x16062748581115e 0x1d044f980e90281 0x1fb437f87150dfa) (w 0x11fc4f289e30fb2 0x25fc4ac8a4d116e 0x152c2c088ff11aa 0x12c421f848b0a9e)) (q (w 0x293408a88b68917 0x2c242b88a608b03 0x13a408a88af118a 0x2c242bc8a608dfb) (w 0x1bf44cd89011172 0x10fc245858109d2 0x22fc08a8b1c8917 0x122e21f848b132a))) (q (q (w 0x2c3a2c0ca511149 0x22ac58484e90aa6 0x227237ec90f1312 0x160437e869d14a2) (w 0x115424581b90382 0x107c37585290a5e 0x8ec5498057087e 0x31a0dcc36d0426)) (q (w 0x1a744ab448b85be 0x14a40dc89450b03 0x261c2b88ac28373 0x272c294852f1332) (w 0x28144aa890d0dd6 0x8ec549843f0372 0x2c8a0dcc36d0426 0x11244c38add061a)))) (q (q (q (w 0x2a4c0dc8205087e 0x8ec1b68213121a 0x163237ec5290f92 0x98435c46ff900a) (w 0x1d4e343861f1602 0xe242df86ad14b6 0x1bf4294839d0912 0x2a4c11d836d0372)) (q (w 0x11742ed89088f93 0xfcc5528b1715d6 0x22360ca888c905f 0xff4157867d0de5) (w 0x16143a2870f0f62 0x1614379474587e6 0x65405e8190914b 0xdd41b782e915f6))) (q (q (w 0x229433e86b904c2 0x15243108745028a 0x187c1f986c30d82 0x1ac45740bd8212) (w 0xf4c5a342e9916e 0x984323474585d2 0x229630f867d0d72 0x20bc45fcb031549)) (q (w 0x20be212843b114a 0xc0a45fca8f117d 0x22fc45285b303b2 0x20bc28a85490b1e) (w 0xabc3a281270032 0x1e440a283f907fa 0x1db43d787cb100a 0x1c3438787ed0e86))))) (q (q (q (q (w 0x211c424884d0e2a 0x10fc20f8109017a 0x2f6343861f0712 0x39405e86ad0ea5) (w 0x122426184490f92 0x8140e9839d0902 0x16fc2e085bd00ae 0x86410981670476)) (q (w 0x6e437e8a9306da 0x16cc4c640bd8a52 0x1dbc181826703b2 0x1ec4386870f0f1e) (w 0x1ac1e983f90f5e 0x81452689011172 0x1a741c485bf0b7a 0x84c21f87ed168e))) (q (q (w 0xabc541867c873b 0x1c363d6884707fa 0x17042de839d0e2a 0x1c321cec4c30712) (w 0x6fc435470d8712 0xff41e082bd0376 0x2a0c2d7470f87f2 0x21243b782671366)) (q (w 0x1ebc3d8884b1076 0x6238ac06b0712 0x49c06380c90052 0x21ac157870f037e) (w 0x2b5a387c3fd057a 0x1c3c45580ed0aa6 0xff4157867d0c42 0x26245a3806b0e2a)))) (q (q (q (w 0xe240e98205121e 0x1c3638688550fda 0x6fc0a281090375 0x25dc430889d00d6) (w 0x132c15e8a51073a 0x2a4c224844f099e 0x2124425874306da 0xabc33e86210d82)) (q (w 0x8ec1f986f30b7a 0xe242e084c30b0a 0xf0434e89010dfa 0x1c341c483f907fa) (w 0x161411d83f30de6 0x133c227844906da 0x170454984cb0986 0x107c02b85bd0b7e))) (q (q (w 0x24021cec6fd087e 0x1ac133470f8d3a 0x1a744bb898d0e2b 0x1b0431085af0e1e) (w 0x212c41d88490ede 0x1c341ce87af0f62 0x107c21f82050de6 0x17042df85bd00ae)) (q (w 0x130c265823b0b0a 0xfcc224844f099e 0x1bf41c4836d1526 0x24042b8890e873b) (w 0x29342b889888997 0x8a4181470d8892 0x132c386806b08c2 0x1b1442887b90f2e)))))) (q (q (q (q (q (w 0xabc379867d0c42 0x1f2c40283fd0b16 0x17042de843f0f5e 0x113c261823b0b0a) (w 0x1bf41c48a9307e6 0xe24544839d084a 0xbdc34842298dfa 0x2b6c133470d8a02)) (q (w 0x2b8a387c06b15da 0x278441a810f0232 0x263423f85710fb2 0x26cc46f89631352) (w 0x2622387c06b0e1e 0x11245ac47458d3a 0x112438789de8893 0x1c3400c843b0036))) (q (q (w 0x154c2a7854b017a 0x1bf41ce84250452 0x10fc0e9820506da 0x12c42df8057083e) (w 0x38a05eca93089e 0x2482114c0f702ae 0x2f41cec9170d3a 0xe7205ec44f02ce)) (q (w 0x113c0b380bd0372 0x2f4109836c817b 0x266434e89d2817b 0x8ec22780bd0e22) (w 0x59e568880e817b 0x14c402b80bd169d 0x1d603a80c2817b 0x6420dcc6e10d01)))) (q (q (q (w 0x2abc181423b82b6 0xe761ca8ab486db 0x11261ba83730d21 0x16fe31383930d81) (w 0x15ec23f8a070ffd 0x1bf615e83fc8c4f 0xefa387c3a91635 0x14b44d347118502)) (q (w 0x1dbe1a186b08ea7 0x1e3e3dc8797060d 0x51a153c2a70165 0x1ac2f482330ee2) (w 0x17a403582328f23 0x5400881348f2f 0x1a2413d83188f93 0x118a3ecc27f0daa))) (q (q (w 0x1ba435847ed89da 0x9841f846e98bea 0x164c2e347ff84be 0x1c09a482f8bde) (w 0xbbc09b48478012 0x7fc140831b05e6 0x4de42387c90402 0x2cca1dfc36b077d)) (q (w 0x25b23e4c2ef1652 0x270c38748498256 0xebc13548a5875a 0x21143de48bf873e) (w 0xc6246ac7e30f7b 0x270e13082f103fe 0x272e2318b2f027d 0x15e02a8057066d))))) (q (q (q (q (w 0x2bfc06a803512d9 0x19824efc2ef0636 0x2c9423049f3899a 0x289620f8a24940f) (w 0x20aa526c5930b89 0xf9c45f483b9076 0xc72530c415082e 0xb744fe4a9381fa)) (q (w 0x1b02552c411082e 0x42419b4aaf8c46 0xdac3884abb840a 0x1f32388c31d0636) (w 0x1f36232866d1076 0x27f241dc29f0829 0x2afe208841705b6 0xf8c1f382dd04d5))) (q (q (w 0xcca561c411082e 0xf8c1354ac58432 0xac0168320958f 0x28ce1508a3295af) (w 0x28ca56ec04d0b8d 0x105c18d832105e2 0x2bae01785b295c7 0x171a384c7090009)) (q (w 0xcca57dc5930bda 0xcda41dc3e71076 0x2b40dd4b038436 0x2c6e05380c8962f) (w 0xc7258ec36b07e1 0xaa41994b2183f2 0x277415283369653 0x277458e82a585de)))) (q (q (q (w 0x2c76596831c93bb 0xce23dbc7b90f6d 0x2a7c4ee429f853e 0x2cb6177831b054a) (w 0x2cbe025804f0181 0x2d1e4c182c110bd 0x2d2e4d682c110c9 0x16ba5a6c0530665)) (q (w 0x9aa5a7c633085e 0x26da5acc3b10742 0x164c2e14b5b8b96 0xf9c14f841496c3) (w 0x1d6e3dc875a853f 0x260a5b1c697145d 0x16d25b2c5eb0bce 0x1b525b3c6d30d0a))) (q (q (w 0xc6c57186890c32 0x7fa571c3ad0822 0x2625b4c0310506 0x13c15340998066) (w 0xa9e0e88b68809f 0x1ae217dc1d505f5 0x186c33146b98c3e 0x115e20f84568cc7)) (q (w 0x11522cac4230b29 0x107421e4455883e 0x87e0e9821e887b 0x190a330c61b0cc1) (w 0x186432246438c32 0x186630c86468c8b 0x7ea0ffc1d103fd 0x74410041fb83a2))))))) (q (q (q (q (q (q (w 0x80e0e882028403 0x3820fec1d103f9 0x74451940e186e6 0x186e30d89f286e7) (w 0x18b2317c6150c5d 0x73c105462d8c2a 0x10b620c842c8417 0x10aa223c41b088d)) (q (w 0x185c32b442b8832 0x194e30b86528c8f 0x79a32ac6170ca9 0x7340f441e7839a) (w 0x195e0968a2883d3 0x1f623e4c3430f91 0x9a44e147d9876e 0x270e0e18abe84d3))) (q (q (w 0x2a7a1cec5530739 0x1c1400249f3854a 0x1bee37d80048e0b 0x972002c7010009) (w 0x1de412e47018eee 0x9763be825c8eef 0xda214ec7830539 0x1f5423f43698f36)) (q (w 0x1df63eb847e8ef3 0x11fa3c1c7db08fd 0x1f7c23f479b8fba 0x1f563f7853a88ff) (w 0x1d6229dc7f10a75 0x21541b4475990aa 0x1f5642a87d486d3 0x1caa29dc84b0a75)))) (q (q (q (w 0x20343a4472b901a 0x1d5e3dc87568e93 0x1e8a396c7b90e59 0x210c39147a39086) (w 0x1cde42187368e47 0x1ff23b0c8430ec1 0x210c40f47b99086 0x1c0642187008faf)) (q (w 0x1c623bcc8430ef1 0x21143984719908a 0x1e7e422879e8e63 0x1bea3edc845102d) (w 0x21143bb46fb908a 0x1df6422877c8eef 0x1d923aec8350eb9 0x20d43df4765906a))) (q (q (w 0x1c76411871c8f7f 0x1f9a3c5c8230f15 0x208c00247dd9046 0x976411825c800b) (w 0x1c7a3c1c8230f05 0x200439a471f9002 0x1d3e400874e8e6b 0x1f123e0c8010f81)) (q (w 0x20043f447c59002 0x1f9e40087f88fbf 0x1e6a382c8010e09 0x1eac3af479b9002) (w 0x1d463d587508ebf 0x1c823b5c7ab0ed5 0x121c00c47218f56 0x10862108018890f))))) (q (q (q (q (w 0x6220ec41d0031 0x108c00c441f883e 0x120e24180188847 0x62246c48d0031) (w 0x259400c47ab91fa 0x1fbe4ad80188fd3 0x623f8c9410031 0x25d400c47f992e2)) (q (w 0x20064b480188ffb 0x62406c95f0031 0x259c00c4817924e 0x208e43c8018903f) (w 0x6241ac9610031 0x5c24740199132 0x210e469848e802f 0x123a006c00d091d))) (q (q (w 0x239c42140138026 0x16560eb8594891f 0x108a070c1d501c1 0xd1432b442383ae) (w 0x1eae46387aa8caf 0x1fba3f4c8e10fd1 0x233c3f847ef91ae 0x1fe647787f88fe3)) (q (w 0x20023fec8f30ff9 0x236c406480191d2 0x205e4658816901b 0x208a40fc8e3103d) (w 0x237441a482390da 0x664488018906b 0xc1a421cafd0671 0x77c181484583be)))) (q (q (q (w 0x17ac2f0897a9097 0x21e651a884a90ab 0x34009801712d9 0x20442cf4891937e) (w 0x188c50686c09133 0xa2436b48d383be 0xa8417648e18c86 0x239e52183f885db)) (q (w 0x1854139849d143d 0x24f247ec59f0b42 0x2732493c3d30796 0x26ca2ecc9b30bb2) (w 0x1b4a2efc9890bbe 0x27a455748e191c2 0x8d453d866c9283 0x256e160806509de))) (q (q (w 0x2b1a4afc5610db5 0x105c20882cf05b6 0x25961f3841492c3 0xcda4b3c4250a29) (w 0xff24b4c133165e 0xd418c497186ee 0x9a613482f112eb 0x10443ec82a104d6)) (q (w 0x65a3eccae3082e 0x1a7c4e84a0d854e 0x28ce27484649453 0x190a53dcb0f08c9) (w 0x159c2914a9f850a 0x1b5c13f8a30957f 0xeb43ec4a318db6 0xd414281fe8fb3)))))) (q (q (q (q (q (w 0x1b5c34483190636 0x9a418d4ac78db6 0xb3c135426985e2 0x43457242db85b6) (w 0x137c273847e95c7 0x2c3e34486d895fb 0x244049831f0c86 0x19b25b4c197054e)) (q (w 0x162a50cc58f1432 0xc941194b6b8ada 0x1b742c64b6d828a 0xafc1fe4b6f8cd6) (w 0x185430b866896e3 0x73c0e6822c96e7 0x15f42818a9496eb 0x4a40714a958d66))) (q (q (w 0x55c1798b778a0a 0xb6c4334b7981ea 0xb6a5bdc8ed137e 0x232e42d89351196) (w 0x24d63ba874b16d9 0x2db6407883316dd 0x47439ec0050e79 0x22525bec04316df)) (q (w 0x277a5bfc85b038a 0xfa419a49df8266 0xcf45c1c1311703 0x24e44608b8585de) (w 0x2e2637c883c970f 0x81c3bd4b8b8d52 0x179c2ee89ae971b 0x2e3e2b5858a8bcf)))) (q (q (q (w 0x2aee1168abb0281 0x163c33685491481 0xf7412c83de9483 0x24f41f488c487bb) (w 0x22ac0e2886a87bf 0x2e4e08581409723 0xc7a5cac33d15fd 0x1b5a5cbc0e503b2)) (q (w 0x9743d04b998d6a 0x2e5c11a4b9b8736 0x2e7653c8b41028e 0x14545b4828b0131) (w 0x158408186d9032e 0x65c153831e8133 0x2625b4c5610206 0x1cca04ccb690d12))) (q (q (w 0x15345c74b69800a 0x39c0758b7c971f 0x1d2c0a381450466 0x7842154b7d8eea) (w 0x2aea5cfc59d0b3e 0x2bfc18d81d901ca 0x24f255dc2ef067a 0x2e8e34c8ba18d26)) (q (w 0x21043a587751576 0x5e25d2c5e70d52 0x149c4c44ba781ce 0x13a45d5c6931753) (w 0x202c41e882d1482 0x10f25d6c6a9107e 0x129c18f8baf806e 0x1b6c28a86890a4e))))) (q (q (q (q (w 0x13f42b081030dae 0x161437a8bac9763 0x2e965d285e70cca 0x250a44dc5271135) (w 0x39c0a04bad8a4e 0x2ce43bd4bb3821a 0xfec1e183c9126a 0x2dd43db83fd0716)) (q (w 0x2ce63a58bb30eea 0x2e6a5dac527116d 0x1a644924bb784f2 0x2eee29389589773) (w 0x2e945dec6931335 0x24d40358984974b 0x2f062938984977f 0x102c37a4bc389d2))) (q (q (w 0x13f45d88a3d0132 0x15fc2be88908133 0x2aec53489528817 0x203c3db874b0eea) (w 0x290251ec5790b1a 0x1ac5be880f1066 0x2e1c37a8527130a 0x2f0c04c88a7147a)) (q (w 0x23ac2f3858513a2 0x24e4110866512d6 0x2665d289971452 0x26da51ec0e70e09) (w 0x166c3364a418d36 0x1ac2748465046a 0x25244a28bad174b 0x1dd43e8882d07fa)))) (q (q (q (w 0x210441f883d0f6e 0xeb41bb85e70d52 0x2e945e04bc38132 0x29ac41689af0bce) (w 0xff43d887b314f2 0xeb45e1899712a6 0x1ff204cc09906ee 0x2f0e4e3800d0026)) (q (w 0x1e604580790195 0xcd2037c06f1635 0x4440a24b1b867a 0x2e1442d4bc580ba) (w 0x167c46f485b8386 0x12fc33348df839a 0x2b8e08b8ae2978f 0x168419e81d915fd))) (q (q (w 0x2f2620c8963124a 0x109453ec0e514f9 0x13a423281470b1e 0x4cc3fe4bcb80d6) (w 0x2f3e2938928979b 0x202c27e8bcb1751 0x21043a5883f0fa2 0x2f4634985e70d52)) (q (w 0x2f4e58c87bf173d 0x1b6a5e8cbd11779 0x25a419a84030a22 0x7fc4b682850266) (w 0x2bfc07c8105054e 0xeb4177833d0636 0x2f5634f893892d3 0x219c4cb82af12d2))))))))) (q (q (q (q (q (q (q (q (w 0x26415f89530582 0x2f444e88bd10442 0x25bc311859c8133 0x27024b4c41912c6) (w 0x261a4b7c6150d82 0x1d2c5e58bd18a4e 0x20fc40587d11082 0x2f5e27e85e70d52)) (q (w 0x145425480330879 0x2e7a5ecc103032e 0x12fc5e94bdb8f76 0x20442c686670c2e) (w 0x188c41e882d106e 0x1d2c3e884fd1796 0x1aa441f880b1082 0x2f640e28b46897f))) (q (q (w 0x2f4a5a3c4fd0a4e 0x2d1a5eec4df0c46 0x2f744b788a306ee 0x153c25f89690cca) (w 0x15242a98bad0a96 0x25a45eb86230d7e 0x2f2c41b89e91022 0x21043a587d109fa)) (q (w 0x179c354883f1016 0x11645ec44bf857e 0x149c4bd496f968e 0x1d2c25f8b479796) (w 0x20fc40587d11082 0x13f42f380990d52 0x26c45d28bd0897f 0x20fc3e888410eea)))) (q (q (q (w 0x2f5e354883d105a 0x8d42d180610855 0x1afc2a58bd297bb 0x2e9433684df09ce) (w 0x20dc4f488110c46 0x21043ba883f0fa2 0x1aa441e882d16e6 0xe0e1c186c289bf)) (q (w 0x12fc5eb84df168d 0x1f44420874b09fa 0x20444b4883f1016 0x179c04c86a9106e) (w 0x11b405480c8897f 0x1454135880d08d6 0x1a3c17882f317b2 0xa9c0458091063e))) (q (q (w 0x40c1d581c5032e 0x1afc2a48553113a 0xb0415f8861128a 0x236c4c98221055e) (w 0x266426f898d0c46 0x27a44b484bf131a 0x179c35488371022 0x7642cf40a98132)) (q (w 0x1e4037896c88db 0xeac27e896e80df 0x202c5e58bc080f3 0x2134427874b14d6) (w 0x188c2f386bf10a2 0x265a25fc4fd135e 0x139e4c284df8a4e 0x265a430c9e90d7d))))) (q (q (q (q (w 0x2a404c89cf097e 0x229c0e28078897f 0x254c25f85490aa6 0x199416082bf10ce) (w 0x26405489cf132e 0x4a4097896c80f3 0x2126099884892df 0x261403584e90f99)) (q (w 0x40c28a8527084a 0x15242a988a709fa 0x273c3118079097e 0x26405489af132e) (w 0x96c16340798bce 0x444539409984aa 0x95607281468153 0xc8418f82ef06b9))) (q (q (w 0x514021823084b7 0x12fe3ba874b00ba 0xb1c31787db0f0d 0x1de440a862e8f9b) (w 0x1854139849714e7 0x2d1e0308230892f 0x9cc539c61514e5 0xb1c380878496e7)) (q (w 0x2f4e01285a29797 0x13c43f187bd173d 0x2f7e139862e97af 0x13c43f187db17ae) (w 0x10ac38487c297af 0xc6a5f0c419004a 0x51a5f1c2ef067a 0xba412a4be5804a)))) (q (q (q (w 0x2f5a174cb8517c6 0x125c2d1806b0926 0x3942b681d9028e 0xcf45f182e915fe) (w 0x1d2c1108bc9127a 0x12cc41b88111082 0x106457642e9875a 0x1a6417444978836)) (q (w 0xba4275898885d3 0x202c2c5858f0d26 0x29da174c6a9107e 0x166c5764bc98432) (w 0x1cdc08e84bf008a 0x18bc53988150ada 0x20fc3e8849704e6 0x1ac0a28147019e))) (q (q (w 0x189a317c8410e96 0x11b412d4be7938a 0x2f9c0ce83f906ee 0x10a439e446d8272) (w 0x204425f85a3023a 0x20fc3e88497106e 0x1ac0a28147019e 0x26e239ec8410e96)) (q (w 0x1a540e989c71792 0xf0449e82ef0676 0x76412d837707f2 0x255c236856d0e7a) (w 0x394084862f11be 0x138c24b8147028a 0x88409c898900d6 0x21043a587b700f2)))))) (q (q (q (q (q (w 0x20fc3e888371022 0x1a6434984b30d52 0x162c03c852705d2 0x1aa441f880b0b1e) (w 0x2a6054862685d3 0xba6174869313a5 0xeac206833d1279 0x4c4291462f87be)) (q (w 0x8c246fc4fd0e7b 0x185435f4bc983c2 0x73c0e6823097cf 0x18ac13886c4839f) (w 0x2fae1be86c297d3 0x2fb600086990239 0x1df406780f30ada 0x1ac24b8147028a))) (q (q (w 0x1f7c35f862909e2 0x1e341c187310e6e 0xb1c5e587870f0a 0x2f9c3e888410e96) (w 0x12cc41b89e917d2 0x1aa441f880b0b1e 0x2f3c177831e8e63 0x166c5b7804515da)) (q (w 0x39406781d903c2 0x1d2c0a381450462 0x20fc3e888410eea 0x21c5d383988e6f) (w 0x1f8c38c879f0df6 0x1ac030805d09e2 0x1c6434c87368e33 0x1b0c29c83770d7e)))) (q (q (q (w 0x21043ab82fd0c4e 0x1aa441b89e917ce 0x2b9239bc9730966 0x8c4085811103c2) (w 0x1f84278806b028a 0x1cdc2b687791632 0x2f9c42087750e96 0x25cc259883713d2)) (q (w 0x1aa441f880b0b1e 0x18a631486be8e6f 0x1cc412c82910e6d 0x27a43148be905fa) (w 0x1e32398c6a9106e 0xb1c035842b0f82 0x73412b81cf0b42 0x21043ba87310006))) (q (q (w 0x20444f4862917d2 0x3ca12bc6a9106e 0x15b4361838f17da 0x51c0a28a1f019e) (w 0x1f7c278806b092e 0x1d2c3bf87350e0e 0x12cc5f387d11082 0x20fc405858f0c52)) (q (w 0x1aa441b89e917d6 0x1cc646a84f08e0f 0x73c2d0806b0856 0xac43838003039a) (w 0x21043ba82fd04ae 0x163c31484b317d2 0x20444f4883f1016 0x3ca001c6a9106e))))) (q (q (q (q (w 0x13ac5d441cf96d2 0x1e42c786930006 0x1aa4174883f1016 0x95e0ec825a8007) (w 0x20fc40580030b15 0x2e1446240038d52 0x2f92174c93d12ae 0x33c384470780c2)) (q (w 0x89c0f08147028a 0xeb41d588a88e6f 0x1f7e1d68be28f1b 0x10aa46ac74b1081) (w 0x2b9440c4b698926 0x54e0a981a4974f 0x2d1a5e9c1e117a5 0x205440e86f70e6e))) (q (q (w 0x2f9626d8b18968f 0x2fa619e83ad15fd 0x274a39bcbc50e6d 0x12dc0514bed97d2) (w 0xb1c12983db034e 0x1c9e3d387270f12 0x1ea4163825307b5 0x28c39183f70f0a)) (q (w 0x3440d181a1096e 0x504030872715ca 0x13c21fbcbc5028a 0x255a23ac47908ea) (w 0xcf44ab472797da 0xf6a3c4c2ef066e 0x6841b3825d0f52 0x1b9c49b43db834e)))) (q (q (q (w 0x29ca3d3c93b1246 0x23f42cf8253093e 0x126c24f85a284a7 0x29ce073855491fb) (w 0x2c643c18ae50fee 0x1f3613987cc97df 0x1b5a0b9c1730111 0x2dca5f8c31f0d12)) (q (w 0x1e0440e4bf3893e 0x3ca5fac61517be 0x5cc05b4bf78a9a 0x1f3440e84c10e42) (w 0x14d424f8bdf16e6 0x255c37389cc82e7 0x1c9e393893c96e7 0x1ee42bd4bf98d32))) (q (q (w 0x73c07981110e5e 0x33c29a84710aa2 0x2fe60ec8bf897f7 0x14d45f98bd30151) (w 0x8405b4bfd819e 0x168c13981730f9a 0x12e4260846317c2 0x5140a380cf17fa)) (q (w 0x2e4c384417391fa 0x14d4313847f17de 0x2dce5b989d28983 0x5cc03287cd0b3d) (w 0x1cb43a58587138a 0x210425f883f0fa2 0x20dc4088bf911fa 0x1a6417441738d52))))))) (q (q (q (q (q (q (w 0x8c403084c10aee 0x12fc47e81730522 0x1dd43a589c517f2 0x1aa441b88111082) (w 0x69a0b9c8f112e6 0x16720d3c293052a 0x235435444c1893e 0x4245fec14511ab)) (q (w 0x2eb43c68be297ff 0x82c1184c018a9a 0x1f343b08065013a 0x2f7c0d3881507b6) (w 0x1a542cf82e904e6 0x20443ac86f911fa 0x27143a187410e8e 0x1efc3fa8554813b))) (q (q (w 0x69e5f0842b01ce 0x3945e887df1759 0x2740a2814100d6 0x2e2c118409d927a) (w 0x255c1ef8b1a85d3 0x2e4420b43db85de 0x2eb43c683150ec3 0x1d823e6c54d1802)) (q (w 0x15445d6878d067a 0x19438487cd08fe 0x2714174806b00c2 0x4241ed8bc50216) (w 0x1c1c5d38bde85d3 0x1db440885a10b3e 0x21ac27b80c48ec3 0x1ac03289cd1312)))) (q (q (q (w 0x13c3b0823100b6 0x2f1417484b108e2 0x1c9c3c48205055e 0x4241ed810b0332) (w 0x2f7a027cb73127a 0x184572859f1032 0x204437c88fd0462 0x13c08887430e8e)) (q (w 0x1e2410283db0216 0x2740848727054e 0x5cc5fc8221127a 0x1e400186930d32) (w 0x13e34988f112e6 0xfcc1108bf308d9 0x14d40a2814701ca 0x5ce22585c2813b))) (q (q (w 0x27425c84631751 0x1a4c00180790b0e 0x1f4441b88110f6e 0x21043a58227107e) (w 0x145204ec04f0d52 0xf6e21282e989fa 0x2dbc022846d95da 0x1aa441f87d10a92)) (q (w 0x11fa393c0cf01ca 0x143998bf7138a 0xbf43938bc50e6e 0x5140a380cf03c2) (w 0x1aa4420874b044e 0x20dc40882bd17ae 0xd940d247278d52 0x2b943bd83c507f2))))) (q (q (q (q (w 0x136c5d44737978a 0x1e404e858d0e4e 0x20fc40586930006 0x163204ec04f0d52) (w 0x51c04e849517f6 0xbf411381e1028a 0x21043a586930006 0x276354883f1016)) (q (w 0x168a129c53504a5 0x1ef43ed842b17be 0x1634393c4f10fc6 0x23f441f880b04a6) (w 0x18403588371022 0x1aa4420874b028a 0x2d1c3f38a728ec3 0x69c2d18bdf1036))) (q (q (w 0x184112876108f2 0x1d2c0a2814100d6 0x23f442084bf0eea 0x69e35488371022) (w 0x82a112c8fd0e4d 0x1bec3b187278d2a 0x1d861188147019e 0x89612982250b19)) (q (w 0x17dc22584f708dd 0x27344c489b910d6 0x15541bd817684a7 0x206c39087e7010e) (w 0x112e5ef8bf5103a 0x112c2d1842504a5 0x34c34a825391fa 0x21043ab857716de)))) (q (q (q (w 0x11e435488371022 0x11be39b8b6e8897 0x1a5423780d304a5 0x11ec225858d096e) (w 0x1ac09d822508f2 0x1edc15b876100b6 0x1d5c3ad87750e96 0x210425f883f1016)) (q (w 0x69c35488371022 0x16820d3c2bd0562 0x2740d382258e0e 0x1d2c349800300f2) (w 0x1aa441b88111082 0x23c44b98699009e 0x1ac231404f8d26 0x10ac31585a2813b))) (q (q (w 0x69e3c287bb058e 0x1b02129c6150b3d 0xfe2138c62b04e2 0x125c5dd42c7878e) (w 0x13f408189668897 0x73444785a10bef 0x13844e28778839b 0xbbc58d44e1816e)) (q (w 0x1d8626d84628c57 0x138404c87791752 0x10438e878b0112 0x73c3978733008a) (w 0x5140a380cf01e6 0x1d2c2a5854f05fa 0x73434988410e5a 0x1f4422588371022)))))) (q (q (q (q (q (w 0x15242a986a9107e 0x2660f0822704de 0x13862bd84f10b19 0x26044be82190745) (w 0x226c12d81d30a4e 0x1c765e782ef0676 0x1c041be83f90782 0x152c2a784e108f6)) (q (w 0x7642a48553039a 0x1f7423687b907e6 0x45c08880450d2a 0x3cc0e7872f0e66) (w 0x51c08480e5019e 0x26415e82b1028a 0x4e4137822703c2 0x1d2c3db822105fa))) (q (q (w 0x734349880b1082 0x1f4422588371022 0x15242a986a9107e 0x45e06781ce8133) (w 0x15dc39b84b70b19 0x89e3848b6f08fe 0x11b610d852712f9 0xba423dc0370839)) (q (w 0xcec23681d30e3a 0xf040818bcf05de 0x226c1f9837d07f2 0xfe435e85a288db) (w 0x1e943dd83e10856 0x10ae12987770e02 0x42c215869508d9 0x88409c8227019a)))) (q (q (q (w 0x1d2c3db854b0a9e 0x1f44225880b0eb6 0x15242a981cd107e 0x12fc41b881104a6) (w 0x89e08486a91082 0x89c270c06b028d 0x1d2c17e8225022e 0x73441f87d10896)) (q (w 0x15242a988371022 0x89e3548841097e 0x10ac5da813108d9 0x15242a981cd0a9e) (w 0xdf41e283f88857 0x163425b81a088db 0x6862368a1f0aee 0x2f3c0d086950855))) (q (q (w 0x1840e780cd01a2 0x89c0a2814100d6 0x153c11082fd0272 0x1d6c3a587b70a96) (w 0x20fc3e8844b1016 0x94c2a48553039a 0x210425f88371022 0x1af41fc41a18d52)) (q (w 0x1a640d04227864a 0x26434982b1056e 0x68603c8003009e 0x2e1442d862f1129) (w 0xa540a9442b976a 0x69c2bb82590526 0x1c2437b874d08fe 0x2eb4215810b000a))))) (q (q (q (q (w 0xbf408b814700d6 0x89412981cd055e 0x33c11281ce82a7 0xbf40a98065028e) (w 0xfdc2c64153839a 0x94c0d387790aee 0x514032806100d6 0xa4c14a819e834f)) (q (w 0x73c21580d1034e 0x1ac0308065175a 0x12fc0a981450282 0x1d6c3a582af05fa) (w 0x13ac23240d1839a 0x68434c80d082a7 0x202c22586930132 0x20dc41f88110fa2))) (q (q (w 0x152c2a986a91082 0xc2a4804f0a9e 0x1a4c4d9400380f2 0x6fc2938bd8809f) (w 0x51a04cc4fd0772 0x1d2c02e84bf172e 0x67e02e8b3e81a3 0x262001c003009d)) (q (w 0x4c3f441a18ac2 0xf820d3c00d002e 0x2e7a0e6c575033a 0x1e940e6858d09b6) (w 0x287c38087770f76 0x20fc40588371022 0xfec1b1877516ea 0x1aa442087b707fa)))) (q (q (q (w 0x226c081825a839b 0x8cc0ec806b04b3 0x4e40e68299045a 0xddc3ba83f30442) (w 0x21043db83fb07fa 0x1c045ed41cd8d52 0xa5635488371022 0xa5414c82570459)) (q (w 0x5140a0806b01ca 0xfcc1108139039a 0xddc3ba8b750e96 0xff41c683fb06c6) (w 0x73635488410f6e 0x73445185f70b39 0x153c2a585530d7a 0xff441b88110a92))) (q (q (w 0x73635488410f6e 0x77411684bf0e4d 0x1e943d487770ece 0xf8214ac77516ea) (w 0xff41b182950d26 0x1aa442087b707f6 0x82c3b587c2852b 0x18411a43f797ba)) (q (w 0x112c0e6442b83c2 0x736354883f0fa2 0x1c141cd80e71725 0x39e380877f0f3a) (w 0x23f434a806b07ed 0x77413c822d046a 0x1d2c14a8bc501ce 0xd8c5ba88371022)))))))) (q (q (q (q (q (q (q (w 0x10ac3db83fd07f6 0x39e35488410eea 0x149c07284e112fd 0x4e412981d904b6) (w 0x1ac5d442958442 0x1dd41e882990466 0x1aa442087b707f6 0xfdc22580e687ef)) (q (w 0xfcc17e81cd052a 0x1f4441b88110e96 0x1edc1fe8377107e 0xc34c86a91082) (w 0x51c021811681cf 0x7365ba8233028a 0x112c0e6806b1755 0x1d2c3ba87d10856))) (q (q (w 0x154c3548841107e 0x18ac5e7429585fa 0x10cc17443f7975a 0x4ac3ef87f11286) (w 0x10ce5e78bd10266 0x394225c8d50281 0x1ac1fb81090866 0x8145c5823287ef)) (q (w 0x10ce5ff82ef0676 0x21043a587751575 0x2eb43c684b78d52 0x1aa45c48234897f) (w 0xee4081825b03b2 0x13861108955112e 0x17de0a387710469 0x2f8c57f80e503b2)))) (q (q (q (w 0x13843c6833d0c57 0x12fe09c84bf00d6 0x225449d878d1761 0x12fe25f89230f4e) (w 0x1194270c7d1107d 0xba426d84250d52 0x51c02180e517de 0x8cc46a8549028a)) (q (w 0x2534466893f0856 0xa545d68b8b00d6 0xeb447788a48def 0xfdc1f384b70e3b) (w 0xf9c38e862a87ef 0x1bdc19e83f70866 0x15445d082950a92 0x1e414a84bf0a9a))) (q (q (w 0xf6a073c0e70006 0x1a64073429581ca 0x8d4072825681cf 0x20442d04257828e) (w 0x10ce0e0816887ef 0x12de27e81030a29 0x11ea25fca0d04b5 0x290c354447b83a2)) (q (w 0x10ac0e6462b87fa 0x1c76098833a8def 0x162c49a819d16f9 0xfec0a28b75092e) (w 0x1d2c3ba87d11016 0x1aa4420883f0f6e 0x1dd412b472780d6 0x95e11081390e96))))) (q (q (q (q (w 0x1c6c29c808702f9 0x13ac572870908fe 0x33c0ee84e309b6 0x8cc2c7858b0086) (w 0x5140a3842b046a 0x1d2c3ba87571016 0x1ac3548841107e 0x1bec0868bce82fb)) (q (w 0x8cc1cb8b8c8e5f 0x1f9427880650d86 0x1d2c0cf8bb315ca 0x162c25988410eea) (w 0xe0c41f880b0b1e 0x1cce354883713d2 0x2d239bc43f0a45 0xb9c4e640a5814a))) (q (q (w 0x76412c40b590d6 0xe343bb8299045a 0x18ac1fd8beb06ee 0x2dd43db82210272) (w 0x27a45f388410eea 0xc5d686a9106e 0x27a431484f10fc6 0x163c2c584b3106e)) (q (w 0x39c354883f1016 0xe3c315425980f2 0xe5c29c87188ecf 0x1d9c49f86c30efa) (w 0x1d5c17e82590706 0xc420877516ea 0x19427887e317ce 0x12cc41b89e90c52)))) (q (q (q (w 0x20fc405858f0b16 0x96603c80e70d52 0xa643bd873b0239 0x1edc1fd8beb126a) (w 0x8cc0218be716ea 0x5140a380cf0eea 0xddc12b47198e96 0x20dc4f488410d86)) (q (w 0x1ac12c473b8d52 0x96607380030e76 0x1cc65b484930e61 0x94c2d18299176d) (w 0x2dd441b8811045a 0x8b61b188410eea 0x15ec23b83d11735 0x1ee43ee847509e2))) (q (q (w 0x7741cd879d0f42 0x21043ba8b75045a 0x1faa116c3630966 0x126404384f10e42) (w 0x1423984f08533 0x14e40aa874d0fba 0x50414c817901a6 0x16840ec825b01ca)) (q (w 0x194398822d0716 0xddc1b1825700ba 0xbf409c862b07f6 0x1d5c3a587b70442) (w 0x10ac5ba88371022 0x162c25988410eea 0x1aa441f880b0b1e 0x7642d04005975a)))))) (q (q (q (q (q (w 0x194072873104b6 0xddc0ce82570282 0x88409c862b07f6 0x10ac41b88110f6e) (w 0x21043a584b30eea 0x142bc89570d52 0x162c2c7800300f2 0x39c354883f1016)) (q (w 0x25340be400584b2 0x95c0e683770e4e 0xbf4002806b092e 0x20fc3e8874b01ce) (w 0x21043ba842b16ea 0x18ba002c0030d52 0xc9c44a88cb16fe 0x2ee43be872f0ad6))) (q (q (w 0x88c1cc836106c6 0x1e6417e83f703ba 0x21043ba842b16ea 0x20dc4f48be707e6) (w 0x1e7c032805d0d52 0xf5c23e857a82ab 0x21043ba8b750e66 0x202c2c7858b0966)) (q (w 0x20dc4f48be7107e 0x2e3c3be41798d52 0x1ddc0bc83dd124a 0x21043ba8b750706) (w 0x12cc361839717ce 0x20fc405858b0b1e 0x5e6354883713d2 0x2e3c3bc869f1249)))) (q (q (q (w 0x1a540bc829d0ca6 0xe5c3bb83f70446 0xddc55d81550706 0x1ee43eb80a10d86) (w 0x1f8c3f087a30e46 0x174032873109e2 0x10ac5ba874b1072 0x162c25988410eea)) (q (w 0x163c3148be707e6 0x20dc4f4883f1016 0x2eec0e640a18d52 0x81c492415585fa) (w 0x2920bcc6fb0eee 0x1f8c08e84f1040e 0x2aec0bc87250e72 0xe0c361837702e2))) (q (q (w 0x10c06781dd02aa 0x5140a382350466 0x2dd4396874b0142 0x12cc42087750856) (w 0x163c3148be70b16 0x20dc4f4883f1016 0x25cc3be40a18d52 0x29603284f10fc6)) (q (w 0x51408589730151 0x2842bc856d014a 0x27a43a58be70c52 0x1dd42158b75106e) (w 0x163c2c584b31082 0x286354883f1016 0x2f3a052c3ad17a1 0x1dd43a58abb0d32))))) (q (q (q (q (w 0x28405286a91082 0x15b41038b7c8143 0x2f9c1c1847f0efe 0x2963ba823316ea) (w 0x1f4424b869916f9 0x1dd4035883f16ea 0x11fa054c6a91082 0x15b40898bed1266)) (q (w 0x1c1405280a90af2 0x33c0ec81dd0e12 0x8d411981cd0086 0x125c2718145028e) (w 0x12cc00280a100d6 0x2dd4215858f0b16 0x1dd44f487d11016 0x210441b883f0e96))) (q (q (w 0xc03c82fd0d52 0x9a4135400381ce 0x28616f82d3000b 0x13cc0da8187018d) (w 0x4bc05380130afe 0x196422784d6814b 0x2a62bf80af09e6 0x39e3cd881b0c59)) (q (w 0x13a08ec8270ca9 0x149c42a40038006 0x27640a240038006 0x1c245c7847e809f) (w 0xb1a0aac0cf022e 0xadc3bf417986fa 0xf4450f417d8562 0x17120c3c3fb071a)))) (q (q (q (w 0x2ef20cec65b0432 0x4c40640038006 0x6d64c98017001a 0x8920eec3e7081d) (w 0x34412d81cf03b2 0x204411082fd0272 0x5140a380cf0f96 0x312111c7d30e96)) (q (w 0x5a400780810166 0x12042428867037e 0x13ac12f826104f6 0x6540ff843d09b2) (w 0x88c153803708ca 0x88409c84bf04b6 0xbbc4d7896b11d6 0x1ac25b84251272))) (q (q (w 0x229c0818527130a 0xc4cb85490aa6 0x163453684648167 0x2d0453c86f68447) (w 0x5e2112c3fd0f62 0x119450f87d30f6e 0x152c2a785870aea 0x1b7c34d8654845b)) (q (w 0xa663d689f904b3 0x287c41283c702f2 0x8b411184db0f36 0xa3c11282b713a2) (w 0x1ac05983770746 0x12dc2128527130a 0x154c2a7854b114e 0x23b403c82fd0a92))))))) (q (q (q (w 0x25ac4df89bd11d6 0xc4a98997135e 0x1c1c06780f28167 0x1ac53d8145028e) (w 0xbf40b58527130a 0x5f439a880f0e96 0x163c40289e917d6 0x1b0a079c8eb137a)) (q (w 0x27a407988a7071e 0x11b2079c58f100a 0x287c3138beb1406 0xa7600189d0845b) (w 0x6dc16f82d31619 0x219c27b81bf00de 0x1c645bc813100ca 0x265c4df88ed1182))) (q (q (w 0xf041c6880513d2 0xff41c788a707f6 0xf82037c80f0f6e 0x1ac56f42c78f52) (w 0x1edc0bc8a1e85bf 0x163c53d880f084e 0x5e2193c56b0aea 0xc9a1b0cbeb1406)) (w 0x2f0450f806b09c6 0x26f447582b1056e 0x15ac2ba836112d6 0x64f))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,614087174935532993782779027481),(2,4746648404738707751562908737536162),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(39,194065480204296),(43,896317493198864519),(55,145228232430931280273789003313981798172119765873360299074104049689),(58,62870046267194771252543621),(60,614087174935496964985760063513),(76,626466576767656218830476386449),(78,99135754491495030974652441),(80,40047740021425329378978752248681873553),(82,2687558337442723568184631427095215839928000647),(84,8892371093253319286929),(89,2765602774041572489921795037230759929507553305),(90,869292043318198288),(94,1121523314164293729),(104,1072112900213184258227738714119),(112,100067639189659),(115,2271899778577775274351287710793772),(121,22655672955123042546485090141031531128322735284249),(139,163423802475829896913564516356),(142,15053047628335000698926),(155,4624919283586181550880148700717204),(169,99135754568056224505536520),(170,32154452262895812941193490371294640844812333400068),(179,194065480187912),(185,8781695141208057897161),(188,1441221708136063035),(190,122105418783587037975224354),(192,176473294159880),(195,29231449014096962615666571986243945864842736697378),(206,8892375605650314944687),(207,1261038134985170951),(208,76472970774296343214268561),(211,8634103167071704154212),(218,981902380337037398),(220,76473745654672370307825840),(230,402940847523777635378953289817359143469060),(231,163423802475829895813851561988),(238,77378373745326616365891759),(243,10773348923201055662084),(244,10773348927599370608644),(253,810742502202318980),(254,1026919682631073957),(255,1026915284316102788),(256,1026919682362613892),(257,1026919682631049348),(261,10847144912193109417990),(270,563009333559427101),(271,1035923583082487942),(273,31435650401713008532815880),(274,141574247481357169545582566470434481709064),(275,792319408096315411668995989527),(276,7748434239113395355795),(277,1261037034399662085),(278,94295812791101674847705146673582400428523327792185378),(285,66499000599473590939918484),(297,1603340298196131876),(298,153941627314184),(299,71949495784866078512481364623602425864),(300,945896811412502718155189633070),(301,614076294861681134167680811156),(302,14794766160564486242338),(307,89464237222577360865640456),(308,8412562077158187901096),(312,1711436584655921197),(330,120960708026389),(332,906269129739899884780202213422),(334,614087174935555511780915879961),(335,77378373727311667563593878),(338,828762948898250902),(339,125355601207437),(355,120897230824728158263427102),(365,8633945523490613641361),(367,1261090913690918937),(372,120960709066900),(373,1261048030589820950),(374,8855301951524280041616),(381,837769598330101906),(384,66497856770734981748236428),(390,138552827437180),(403,185595272246247844180479043518897934723202770304049177),(405,5132029041279524382573637607260294),(426,1121498015665127448),(432,572025878327337019),(436,1860020734991491098),(438,292768064666509348),(441,1053947328648847525),(462,563003286043926557),(465,8633927506343123763357),(467,9335106447525364908189),(474,66497856775239681491239059),(479,9298023809294114586780),(493,120960708673605),(495,869299739899117598),(515,860223266982633492),(517,9150589481488032718968),(526,887298196832829572),(527,896305396087570564),(528,950348591616016516),(529,124804368744580),(533,89464348029139843910148101),(534,1459221259950268420),(536,1044961022799585444),(537,65893578449967793822720146),(542,1026932878649892996),(547,12027736550504854511622),(548,124258908332187),(549,544992731194376212),(554,963883583378350214),(555,1035941177416278150),(567,8835199257175914854327859940727795836974235589589123265857106989398671364),(573,108312969494662),(575,15053020595190753755202),(577,923326993851793540),(579,932334193106534532),(581,72845455256526777146785932),(582,986377388634980484),(583,119860593524899),(587,12101519016052501323801),(603,990910128676315293),(607,337597995446056364462690448302451536887956),(608,13134550210374026240068),(613,963862685744357416),(623,136352931709014),(624,3088713),(627,136347495612488),(644,180871340670984),(669,1878052727834763290),(704,12885614656),(714,128658297356515),(735,1711436585461260333),(748,1080989263351193705),(751,1026930674659958889),(755,1117018059497611305),(763,31433842382078812268691464),(780,1135037413527748780),(781,131957435981998),(788,1711436584656273485),(789,544992733879042096),(790,13429734148748914294828),(801,1080994217999302828),(802,1135039063399170220),(803,13503584176538181550126),(810,13503521126143398363182),(811,869295344739147911),(816,131957436039342),(817,131407076245678),(860,138555311210682),(884,1121528813870391480),(891,402940847523864295413091240572738288689160),(892,3481897),(893,14499438098204019703812),(894,1441187618913329169),(895,228704928907344),(896,14352044302795457003554),(897,3137857),(898,14942159955973048942596),(900,15089733908562725355524),(901,7748447747163028619411),(902,137454121574547),(903,8633945525140149616802),(904,623979815286658158755778363540),(905,3547445),(906,89464237222577360865640473),(908,39556125372013746332893177079417684375948140683272),(910,7932955736241568268447),(911,3318029),(916,100066833129512),(917,3514641),(918,3547409),(923,999917328870326343),(926,8191322758108935544991),(927,1153060608666992819),(930,13422485576),(932,3514649),(933,3547417),(935,3318043),(936,3350811),(937,16711139424),(938,2531613),(939,3547421),(940,3383583),(941,3547423),(942,3252517),(943,3350821),(944,99135754568059523376398344),(946,3252519),(949,3350823),(951,1153058409375260853),(952,2433305),(954,3547433),(955,14499618255385133416482),(956,14352044320389790793794),(957,14610298719827390726178),(958,14499618272979467206722),(959,14905446625006743552034),(960,15089914065743839068194),(961,14794766178158820032578),(967,238047824478228),(968,34154847844943360432480276),(971,89464679944432381115809817),(973,14942340130748496445506),(981,756685010740740136),(987,3547457),(991,3252549),(992,3318085),(994,3318087),(996,1121499673590669445),(999,3481929),(1000,3514697),(1002,1860038329325281306),(1003,3187055),(1004,42540427894171886084087061399695802528),(1007,1139516820879220884),(1011,3318109),(1012,1026900988382969956),(1014,99136086640974748803276808),(1015,900800198816596040),(1020,1134987379439861884),(1022,80273342496894),(1023,105565935476894),(1024,1080944183911415920),(1029,3514721),(1030,963850593599782998),(1032,3416421),(1035,819735405523927094),(1039,1035908187637710950),(1041,684627416702812184),(1044,3023205),(1046,3481969),(1047,1121523316177813670),(1050,1008886589873487968),(1053,77378373727311667765043360),(1057,70730683699002957085638806),(1058,1387164214124421140),(1059,963857191877664901),(1060,9150553435095270719608),(1061,1387164214594281513),(1065,1044936279962443912),(1072,229256563884124),(1084,1878056573977665577),(1094,544750442628953971534915158044),(1096,1117012568181407864),(1100,1878060425221546020),(1112,16711598134),(1114,711649014467035166),(1119,8633945525139679756445),(1129,4612194980714644938793),(1130,18858582120),(1135,999917328065290399),(1136,77380587633869427754893516),(1139,207262304419900),(1171,100059920719903),(1184,1878069771674361916),(1191,154485410668564),(1197,279807093712985176152765308945),(1199,1153060608666992797),(1200,5192876272810820787439669213397137),(1202,77378373727311667630825632),(1204,13135216812939207835715),(1206,1116972980930379896),(1207,9150553421901131186296),(1208,175934544551984),(1210,6936804533563976491141),(1234,1157562001754161216),(1249,633896029395852146902847185041),(1253,257515709381291290243394338824),(1258,626473226892776309469433274421),(1259,2892073),(1260,2892057),(1261,3579091739243838603272),(1262,58035413039525011494518934),(1263,614083246185157437331795533944),(1264,3468379737509561810952),(1265,3579060201952221798408),(1266,12618009843414641926169),(1267,3383639),(1268,3416445),(1269,3121505),(1270,194072191795292),(1271,563009333559541852),(1272,563005485268844621),(1273,579411555725583813176189960340),(1274,1071984270166614182),(1275,544759509646406076895413289100),(1276,3383679),(1277,981885336094474395),(1278,8633945526239057166495),(1279,98964100153396),(1280,105561169920064),(1282,1157562001888608320),(1283,13171443683126738976776),(1284,3579091736498750930966),(1285,210562987049040),(1287,1157494381789249600),(1288,8560329705973257527465),(1289,176478126587984),(1290,2629941),(1291,70729281728435107755532450),(1292,61151627840759840220177423281523654704),(1293,9445872508951536042172),(1294,84122639777844),(1295,2150158270771006118241827568320546),(1296,846777897163399315),(1297,103366442524819),(1298,896315842521899142),(1299,9445872513898734166197),(1300,16643981367),(1301,855785096552300691),(1302,9445872513898734067869),(1303,16643981399),(1304,633901773306272447823716139170),(1305,99136086640987943144554504),(1306,3416373),(1307,9445872508949925167261),(1308,270245116378267668),(1309,8781695141206178586793),(1310,1002751380351690879196421210116),(1311,1139511872942653597),(1312,136354877923448),(1314,9335052421375286984858),(1315,846777897163571357),(1316,9224371956933029240979),(1317,101166009729078),(1318,1071984270167023782),(1319,563003283292266516),(1320,563003283292266521),(1321,563003283292323869),(1322,1711436584387575837),(1323,176475643224084),(1324,14362001463),(1325,680076532638752788),(1326,563000535318773820),(1327,2629929),(1328,5192876272810673208979631618916509),(1329,1017933926403367090),(1330,124259512311986),(1331,10201260056),(1332,1441221704109391903),(1333,3449161),(1335,13023869734385554604040),(1336,31435650401713008532832264),(1338,623994323983129723818510745796),(1339,9335106447525834768546),(1340,3449129),(1341,31435650392705809278074888),(1342,115461875015701),(1343,16711483432),(1344,136899399245848),(1345,208923115102268),(1346,235851754487888),(1347,4612172460519766851664),(1348,229256563753020),(1349,194072191664188),(1350,563003285909930044),(1351,623994323983129723818510745733),(1352,1121496924677243028),(1353,828761849185206425),(1354,1139531116677685405),(1355,136902083264576),(1356,9335097462319832735940),(1357,828761849184362517),(1358,13134550210372348321833),(1359,1080994217999302821),(1360,75566055071195379098968221),(1361,1017933926738911415),(1362,5192893616363044919269152202686623),(1363,8633900483645847994530),(1364,209463475404880),(1365,136902083084343),(1366,13134536684180303421481),(1367,1711436585461653564),(1368,292768064666509332),(1369,1585329197751697481),(1370,563003286044246076),(1371,2531609),(1372,563000535318757424),(1374,176480005750844),(1375,968389381894357087),(1376,117659959025750),(1377,5192893616363044919269153611989152),(1378,8523251547150365376687),(1379,633901773084911518939671339176),(1380,12214845527),(1381,8855401035658515103825),(1382,16107044951),(1383,117660630114368),(1384,238045945298952),(1385,229252201357332),(1386,194067829268500),(1387,846777897163235461),(1388,633896029395834128106291191965),(1389,2695465),(1390,8560329705971109666951),(1391,153941761531912),(1392,1585329197751713809),(1393,119988322814686348131360772),(1394,14647012050793696116740),(1395,9445602263833815408807),(1396,75868175800576053846638739),(1397,8560320698771720708229),(1399,67102393593621030745907350),(1400,208919893876828),(1401,1261030437330010129),(1402,1017933926738911410),(1403,153941761531924),(1404,1711436584052170821),(1405,1085494519158849702),(1406,123314603042287727034376258),(1407,846777897297813668),(1408,4746655843864697994391114873102486),(1409,8523224525002509566087),(1410,70730683680981960566825122),(1411,99136086609449551411879944),(1412,99136086609449551411879961),(1413,66497856896837421320347788),(1415,1139540462862303411),(1416,99136086640987943144570948),(1417,99135754459968184181399577),(1418,8855464037675323433001),(1419,67102393539577835217404049),(1420,14610298737421724516418),(1422,828761849185280148),(1423,3023201),(1424,8449437547608159715461),(1425,1157562001888608368),(1426,2924873),(1427,11275001896),(1428,8818399452329718202543),(1429,7379454324941129851014),(1430,579413973614125548226775007380),(1431,6494006103054195196039),(1432,34155733401264832295149588),(1433,1121499673590669476),(1434,230901804417072),(1435,3579082725447514095624),(1436,71946615464788036543690688059488313369),(1437,1121500773102297238),(1438,16711139414),(1440,3449113),(1441,2629913),(1442,2398355979149095649300),(1444,9187442420738211446838),(1445,8855464055267173736489),(1446,7010591510958326341767),(1447,8892375604550803497161),(1448,8744621485983115149468),(1449,16711139383),(1450,154484940767252),(1451,1261048029516038149),(1452,9335106449725394895010),(1453,74962182484208473156288614),(1454,1044961022799282309),(1455,16711139400),(1456,1071984270167023814),(1457,2031703),(1458,1080973869852729385),(1459,77380587570812985120686244),(1461,1585320401323122719),(1462,1069618581506773910340428619824),(1463,1744450650320982405170890815881220),(1464,1441214007528095785),(1467,7932901679850289528979),(1468,968373436358566035),(1469,9150454357554480742416),(1470,4828252907237058747977003279271566463555805192),(1472,7121271975400583717014),(1473,7932969247590541836447),(1475,74961333785352945877303326),(1479,1585336894333083677),(1482,869298094457921700),(1484,1153060607593251003),(1485,2515281252579394438835855339831324),(1486,8539359963302585398318117895217160),(1488,12214804534),(1489,1491065),(1490,500950148459321648334447408832095006826521),(1492,14429438024),(1495,1026932878649893029),(1502,14362288214),(1503,71949495804652564561130769238785859609),(1504,136353871233096),(1505,981897982155833470),(1507,111225344855152483168288847),(1508,89464348029135995417985029),(1509,2271892338242268744948661323317264),(1510,7932924193449842868350),(1513,107598382910851807147368453),(1514,136351656697976),(1521,869298094457921684),(1522,980480551227314684194674253890),(1524,1139516820879220900),(1525,1711436584052072507),(1527,1382790497486574173689316830798016512346079236),(1528,77380587498732848476881044),(1534,544992731194376200)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2732400,get4 s2732400 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2732400 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8e1fd8a5f0465 0x1d2c3ba8b7d0399 0x163c53d880f0852 0x2bc45ce438380d6) (w 0xe5e3d787b113d2 0x138c1cb818707f9 0xc9c273806b0706 0xbf42ba856b0af2)) (q (w 0x265c4b589bd11d6 0x61e1b0893905de 0x12ec27b809d1309 0x192432a867f096a) (w 0x1e0436f88270d36 0xaf415883f510ce 0x27244de88eb055e 0x3fc0c64327871a))) (q (q (w 0x30c05381b112da 0x13dc0df840b0126 0x1944c2886700de 0x1c645bc805b00d6) (w 0xc9c1fd83d31182 0x29ac45386bf0c42 0xe343db89e913f2 0x200c4038377071e)) (q (w 0x162c55a880f100a 0xa743788361030e 0x265c2c289390166 0x26bc35d80791392) (w 0x8c2037c00312a6 0x45c0f08bd3044e 0x20440cf8145028e 0x1f2c3db874b0eea)))) (q (q (q (w 0x109403584650fa6 0x229c29384b7130a 0xbf42a485530b0e 0x2a2a059c96b11d6) (w 0x2f2457240ff871e 0xf0c08683250ef6 0x1dd41fc819f028a 0x1b0c42887b70e96)) (q (w 0xa9c59580ca830f 0x12fc12d855f014a 0x229c052c1bf0206 0x23040c38377071e) (w 0x138c11685330ada 0x1ac07984d90966 0xadc43384e708b2 0x23ac15782bd0562))) (q (q (w 0x27244b589bf137a 0x2cc09c822100f2 0x26bc4cb895300de 0x2ce40e641878006) (w 0x203c214874b0eea 0x67e035858f14f6 0x6c610383c906c5 0x15b446080a10149)) (q (w 0x229c0d8822d0a66 0x219c1bb838f071a 0x12cc27184eb1572 0x1164035819f09b2) (w 0xbf4059818709ce 0x26fc4de88eb11da 0x1e44e4899712d6 0xc8c1ae8953135e))))) (q (q (q (q (w 0xc09c822100de 0x44c08681508143 0x1ec41b48b41028a 0xdf41e183f90f5a) (w 0x8941c6877e814b 0x1d44052817d0362 0x88c26d879b08fe 0xba44c2842500d6)) (q (w 0x152c45381030a4e 0xbf42a485530a9e 0x2964b589bd11d6 0x44c086814f0a75) (w 0x1ac26d81450f36 0x18a43a78527130a 0x23ac079817d01fe 0x203c3a5896b137a))) (q (q (w 0x162c40289e917d6 0x2efc1fd40b3814a 0x203c3db80b30a4e 0x26bc05080a50b16) (w 0x1bc0018953132e 0x2f02037c06f0d3e 0x265c03789af0bc6 0x1edc1fc406f8006)) (q (w 0x1f4c1e3837b0143 0x10fc2a88463143e 0x13f404c8523114e 0x15244b589bd11d6) (w 0xaf415882b710ce 0x1ac4d785e312a6 0x25c412b4099930a 0x13f429140a58f6e)))) (q (q (q (w 0x2943e98463087e 0x26bc2f185870132 0x254c2b3898500d6 0x15e4460856b0aea) (w 0x2ce537858e8133 0x155c448844f1481 0x39421282e90aba 0x2d04535814708c2)) (q (w 0x229c1bd83f90f62 0x138c50f83c70342 0x13f4291843f0166 0x178c4b589bd11d6) (w 0xadc158806b135e 0x1dfa079c2bd10ce 0xff41e383d10716 0x10c0aa40ff87f6))) (q (q (w 0x29e40a281470466 0x229c07f87b11682 0x1e6c23081a10852 0x138c3e9880f10ce) (w 0xe0c052843f09d6 0x26427e80f30a46 0x15ac2bc88c10262 0xbf42b389d10aea)) (q (w 0x254c4b589bd11d6 0x26bc2f1806f139e 0x265c49c898500d6 0xa641fc40998006) (w 0x1fcc1e3855506f6 0x1df43bc8a1f1042 0x436102823081e7 0x1f4c3ff87750676)))))) (q (q (q (q (q (w 0x76401b846103fe 0x40c25b831f084a 0x153445381a10772 0x29c424a84db01e6) (w 0x23ac1108523087e 0x178c4e7896b137a 0x15244e882ef135e 0xaf443382b70562)) (q (w 0x2e6a089c4fd12a6 0x68c1fc816f06ca 0x2d041e987590f62 0x4c40a288c10e82) (w 0x53e4de88eb0212 0x10943a5825505d1 0x5462c68223101e 0x160c18f8481175d))) (q (q (w 0x6841dc8103096e 0x3cc299854d114e 0x44c0a8849509b6 0x25ac4de88eb0b0a) (w 0xbbc4d785e3139e 0x53c15e88670a92 0x1ac4e882b1056e 0x3ce17e8953130a)) (q (w 0x10ac119804317dd 0x2d0453c8145028e 0x1fcc2aa80ff0f62 0x1ac2f187790f36) (w 0x2e741e98b3481ff 0x229c0d083b91182 0x26f447580ff0a9a 0x26bc2f189cf12d6)))) (q (q (q (w 0x13ac26d886700d6 0x294407858d092a 0x1ac4d785e301e6 0x254c4e882ef130a) (w 0x1c9425e80a281e7 0x10a402286fb08de 0x1edc2f18a7b0166 0x5140a380cf0eb6)) (q (w 0x1ac2c5880f0e96 0x20841e382588147 0x1f5207fc77d143e 0xc7c1538195029a) (w 0x2902089c3b90ac2 0x2dbc0688a770432 0x23b41e083d30676 0x178c4b589bf11d6))) (q (q (w 0x33c084893905de 0x1ac3a58145028e 0xfe40b687d481a3 0x51c3db80eb01a2) (w 0x229a068c06b0e96 0x138c07f80d10226 0xadc07280a309b6 0x27e40a382bd0562)) (q (w 0x203c401874b014a 0x2644e880f30b16 0x23ac110893905de 0x1e44cb896b137a) (w 0x178c03789cf12a6 0xc4c2806b135e 0x1653b800480df 0x1e65a087b107f1))))) (q (q (q (q (w 0x1be0018a2900dd 0x1b7a04ccb43028d 0x1c0c36f40a393f2 0x156c44840a587f6) (w 0xc26f40d18ac6 0x1192037c06f01e7 0x172a089c7470f9e 0x1a7c5c3414d889e)) (q (w 0xc03789970af2 0x40c5f1414f853a 0x154c45381558756 0xcdc0ec810c82db) (w 0x51407281090642 0xddc3a58775028e 0x5b42c58ab5101e 0x53c5ea82ef067a))) (q (q (w 0x1ac4d785e300de 0x53e14e8003130a 0xcda0b6c55d1121 0x1be4118820513be) (w 0x3940ec81470e8e 0xbbc19e87df17d2 0x53c4e78bd5075a 0x26142f1806b053a)) (q (w 0x1bc0018997135e 0x1be24888908007 0x53e17381c30825 0x31a001c0f30005) (w 0x6fc06140f38116 0x122405784f30aca 0x67e35a86d4830f 0x7fa0d0c5290005)))) (q (q (q (w 0x6c61a18aff0f92 0x8c20e6c65b0b91 0x18e436a41e18ee2 0x1182103c26b14ee) (w 0x15e455a4225884a 0x27743ff81b0844f 0x4c23d422d9676 0x95e006843c84ab)) (q (w 0x9662a9838f14b9 0x1e6a12dcabd07f1 0x2c6214cc5750ad6 0x2f0a14ec5750ad6) (w 0x200a192c9c7002e 0x17a458a40a38146 0xd763b88144864f 0x8145a08adf066d))) (q (q (w 0xd861fd83630f62 0x19b21b2c4250445 0x20b45d243698c46 0x1ec43d98a7914d6) (w 0xfe40b7858a8707 0x1d643d888070346 0x9aa0b7c7411682 0xc6216ec2dd05a2)) (q (w 0x1cda1cbc1d503a2 0x27642c643998212 0x171a1ebc1470737 0xc821eec5230d16) (w 0x2d0459a43ab8756 0xfd630e859487c3 0x1ae21fbc9750635 0x24c0cb442b8a7a))))))) (q (q (q (q (q (q (w 0xb4c05680c688db 0x40c09b8a9088df 0x8b41e98259113a 0xd0c4cd89451172) (w 0x11ce1f78ac4826f 0x11d608183a30635 0x214459d874b15bd 0x154c12c86c30782)) (q (w 0x8140f04477871e 0x764199814508fb 0x2cb454883ef0212 0x11dc44e810308ea) (w 0x264c1108139026e 0x178c035894511b6 0xd0c177898d12ee 0x4de00181a11256))) (q (q (w 0xf4c084816f0289 0x88445c822d0af2 0x25144cd897700d6 0x5be00183430342) (w 0x43619986f90219 0x140a283ef0e8e 0x2a4458e810903b2 0xd0c177822113e6)) (q (w 0x4b41528a76800b 0x414288880d158e 0x22740b7800501f2 0x4dc4cc86e1147e) (w 0x88449582ef0686 0x1ac46d89930006 0x6844c689770bc6 0x160d0899b0d3e)))) (q (q (q (w 0x1d2c3ba8b7d0ded 0xfec1e683d316da 0x265427482bf0706 0x1ac2f1899b000a) (w 0x257446c82fd12ee 0x160d08945131a 0x1209bc377148d 0x302002c0030a5e)) (q (w 0xf4c052416f814e 0x1a6c4c7422d8af2 0xe0e1a886b0854b 0x266a23bc003000a) (w 0x17d424cc98f0d36 0xc00286eb08ee 0x87444e44778342 0x14bc4bb84e902aa))) (q (q (w 0x263423b89950c46 0x87600181a1000a 0xeb43ef8511158d 0x88410e89990dca) (w 0x684001800506a2 0x1982001c1a11582 0xc4cd4005898e 0x19c0a940038342)) (q (w 0x686253843c82a7 0x1b0210ec5770b19 0x202c41f44778712 0x12d6275858c8967) (w 0x26a25bc5ad0a29 0x26e06380c90052 0x259225dc6310da5 0x2b0c1d08b5905ba))))) (q (q (q (q (w 0x12fe0258adc897b 0xe7226bc4b30b19 0x1b9c25e44df8af2 0x139e32586de897b) (w 0x7fa278caa90d89 0x14e618e84f7963a 0x16c229dc63f0db1 0x24222b1c63503ee)) (q (w 0x136406445658bca 0x15ee2fa86b08aef 0x16562e180bd0b89 0x1ac22d0c5930b61) (w 0x164c2d745a38c02 0xab4594461d8bde 0x18a610d882e8c4f 0x18be1778b4d1675))) (q (q (w 0x87a329c6e10b45 0x188c4f6421f80a6 0xe7c16d8ad88cab 0x35402987aa8def) (w 0x1652029c3350666 0x1ac2381c5ef0b26 0x2b5c06247078bde 0x270a155c2ab03fe)) (q (w 0xb6c20646f78dee 0x27ac36247198386 0x18962a786251566 0x234a362c5930d21) (w 0x3b40a047218712 0x1c96352895c8e47 0x25aa38bc717010d 0x138423047278d32)))) (q (q (q (w 0x106c2f584608e5f 0xa140fd47318832 0x1cd61d986da8e67 0x1aa239bc3b30dad) (w 0x1ac2f5873109c2 0x1ce62b086d88e63 0x5ea39dc4191539 0xc6a3a6c3050eaa)) (q (w 0x14a4392474f86a2 0xf2e1e583fa8e4b 0x25a23a8c12f0a45 0x258c2ed845d164a) (w 0x16c220cc4190836 0x18dc21e441b8626 0x19c0a247558c62 0x1d9e1c383048eb3))) (q (q (w 0x1ce2228c4510a45 0x18c40cf47718c42 0x1e261448644833f 0x24923c5ca6b0f61) (w 0xafc33547258e4a 0x1e6650586de8f1b 0x16323cec0930195 0x1c94393479f8ace)) (q (w 0x8843084725924a 0x1c9e2b9858a8c23 0x1cce2d987330b5d 0x1a5c4b547a18d16) (w 0x1e96109824a8f47 0x1e8a3d3c52b12b9 0x1b8435847a38a62 0x1e8e3d187a68f53)))))) (q (q (q (q (q (w 0x160a3d3c213066d 0x17d43d447ad890a 0x141c0af80e28f73 0x1f3619f831a8f7b) (w 0x1cc63d1873110ed 0x19823eac38907f1 0xb2450b47db8546 0x1f8601b81fa8fbb)) (q (w 0x16c43f1c5af0502 0x18c450d86d30d0a 0x164c50847e58dc2 0xecc37386da8fd7) (w 0x1fce2f286a88fe3 0x1fd628080f90e15 0x92240ac39514a9 0x206e03b81ed05ae))) (q (q (w 0x2223f5c5f30fd5 0xe3c55a40898942 0x1e40a044a18aa6 0x1ac22189e280f3) (w 0x2ce27480b2903b 0x2362412c5790b15 0x209e478869d0a52 0x23c241cc6230b3d)) (q (w 0x209e41388eb0d26 0x21560f8802b0495 0x51a42dc2191499 0x164c0b9488f80ca) (w 0x226e2a9858e82e7 0x732451c4eb0b1d 0x42429141cd841e 0x17142668454914b)))) (q (q (q (w 0x233632486669197 0x190a46cc2f50665 0x1872256c4ad0516 0x1e4c18148eb8a1e) (w 0x131c33148ef8df2 0x28da263c67b0d06 0x1e8c43b48f18766 0x18be1a1862e8f47)) (q (w 0x1e8a43bc6e711e1 0x17e40e64497892e 0x61e2408186839b 0x20e04180070109) (w 0x25b2042c6010fc9 0x28f2039c90b00e6 0x12da075c82701d6 0x1b5c36d8bf10d0e))) (q (q (w 0x12de08183b90ac2 0x197412ac01704a9 0x90c11f846b0d02 0x129c0ff8643087a) (w 0x145418d826b006e 0x1ad435981d1050a 0x1b6c30f86870d12 0x40c1dc8a2d17e2)) (q (w 0x12b40cb423f8ac2 0x79418342438db6 0x82402e823083cb 0x187e1a586b08413) (w 0x17d44a586a1152d 0x1dbc55589228f47 0x187a3d1c6e10f46 0x188c27847e58c12))))) (q (q (q (q (w 0x26ac0d344f189d2 0x18e41db86da834f 0x1c4108824a876f 0x2acc44c880480e3) (w 0x178448748f18c46 0x289423385148bc3 0x3f427b8a9288cf 0x26fc34989c689ef)) (q (w 0x15e42b9899a91fb 0x22e42b888c49247 0x1a6449e49239246 0x274434e8996924b) (w 0x24d634989a69267 0xce249dc6a51259 0x1f324a5c3e9068a 0x1a2c28a47cd85de))) (q (q (w 0x259608a81448d17 0x259e2c684950b15 0x1c2237dc8270df5 0x209c5724709904e) (w 0x1c16413870492d3 0x1e023bfc8270efd 0x209c3bd4781904e 0x1c0641387008ef7)) (q (w 0x9723bbc8270eed 0x209c5b7425d904e 0x3fe41380fe92e3 0x5f24bac827143d) (w 0x209c5e5417d904e 0x73e41381ce92fb 0x2b8a08bc827022d 0x136c4ba4827904e)))) (q (q (q (w 0x221c29589969303 0x270e298887c9357 0x26ae4d589dd8a52 0x1fda3f2c6e10fc9) (w 0x1040d247838f06 0x17c40b940418346 0x68e382877e82e7 0x17f43d4852f1595)) (q (w 0x26340ef89010696 0x2664495898f0e06 0x1ed4405858d0a52 0x1b7c324836d07f2) (w 0x1a6c34e857907a6 0x11844bb41a58d3e 0x92c297843f00b6 0x84c2fe8a6b0b92))) (q (q (w 0x1ec42cd85990696 0x77c1fc825b1202 0x1c0c4c6836d03b2 0x694294892b131e) (w 0x15e41e986df0c92 0x69634f869b0d3a 0x1d522ccc3d306d9 0x92433e86f1005e)) (q (w 0x272417285f90d02 0x261425a84e910ce 0x161410982e90a4e 0x2c023aac4d9132e) (w 0x17b42e285b10c6a 0xd7c0a289c90212 0x26ac295806b09d2 0x26bc0b98593130a)))))))) (q (q (q (q (q (q (q (w 0x15243aa890b03be 0x2d04405858b0b1a 0x7641fc87b10f6a 0x26fc49c84fd0b32) (w 0x3940d28997136e 0x1b7c32482fd07e6 0x1a6c34e857907a6 0xcda0b9c69f0d26)) (q (w 0x5cc55841a593ea 0x17cc2e2417387a6 0x24022ccc5930426 0x19f23aac98d03be) (w 0x28442b47a98cc6 0x19f2050c3d302e6 0x19aa0b9c28504f6 0x4c41a47f789d2))) (q (q (w 0x267e4cf8017001a 0x5f24dfc70908fd 0xf0e1fc83fd0786 0x6ae0ca81ab032d) (w 0x277e126802d048d 0x27b634986951371 0x16724f9c1d31609 0x9941de459d940e)) (q (w 0xcfc57f4a0384be 0x85422985c6940f 0xcd41068aa69417 0x2c82506c34b0672) (w 0x145207dc0fb0682 0x13422a4a17820a 0x28b60ef8234943f 0xcd23a8c4530ea1)))) (q (q (q (w 0xc2a10fc333043e 0x23bc11a4a3781da 0x1f842d748ef83be 0x10ec2da4a3d8b62) (w 0xbbc1a08a92947f 0xbbc1a084f69487 0x291e177833289ef 0x29361bc83850f01)) (q (w 0x8d21b1c06b06c5 0xbfc1fe4a5580d6 0x264e34e899294db 0x264a3b4c7050ed1) (w 0xc2a4c9c9c70a52 0x188c4f749c783b2 0x29ce04c83fc94df 0x8d2549c6231131))) (q (q (w 0x2a5e1fe8a5f94be 0x115a0b3c1671565 0x18c4134a9d80a2 0x23f64c988fc954f) (w 0x10b208bc025022d 0x68a4c9c7090f86 0x49c11441a384e2 0x163a114c50105ee)) (q (w 0x2aa627184650936 0x138c21384c10b1d 0x17c37d87868983 0x11923c3c2c500c6) (w 0x152c57e4aab80d6 0x1c2255cc58b0b1a 0x1b0255dc10f0232 0x2af64ba86c18702))))) (q (q (q (q (w 0x1dfa560c05508a9 0x65a561c3d1078e 0x239c3544acb8066 0x17408c814291cf) (w 0x8d4148820a95bb 0x19411a420b8462 0x2b8e33389ba95bf 0xc2a572c1590365)) (q (w 0x171a0f1c38503c6 0x74c1354aed8436 0xcd419b83e307ce 0x8c11a4af191fa) (w 0x1d8c1054aff803a 0x2c1605380589603 0xae615c82b30ef5 0x1dea586c3810605))) (q (q (w 0x2d9a58ac3c5079e 0x18c450d8377138e 0x7540e98332938f 0x21e04381769637) (w 0x2c862c985ed0b5d 0x27f2135c8fd04d5 0x23f454749fd91fa 0x210e47e8842951f)) (q (w 0xe9a56cc8fd15b1 0x23f41d143a791fa 0x29d647e8a748747 0x22fa387c8fd0e1d) (w 0x23f419548bf91fa 0x298647e8a608657 0xdca552c8fd1549 0x23f45ac437391fa)))) (q (q (q (w 0x29de47e8a76964b 0x32594c8fd1659 0x23f43ec400d91fa 0x258647e89608fb3) (w 0xb6a518c8fd1461 0x23f400942db91fa 0x5e47e80168027 0x95a103c8fd040d)) (q (w 0x23f423a425791fa 0xb7647e82dc88eb 0x1c6225ec8fd0979 0x23f437b471991fa) (w 0x1f7647e87dc8def 0x283212ac8fd04a9 0x23f44f94a0d91fa 0x191c159866c91fb))) (q (q (w 0x20ec10f49f38cce 0x2cb609683389657 0x16c259ac2bf0cd9 0x2ce630281ef0c6a) (w 0x2cee1bc83850efd 0x2cfe0ea81d10639 0x9aa1bec37d11cd 0x9aa166c2cd05b2)) (q (w 0x65c0c8809102b2 0xfb41354159874e 0x1fac4dc43ed87de 0x5c009801887df) (w 0xbdc3d34019801a 0x2d1e1f1826a9687 0x28425a6c2ef0f4d 0x17fc5acc7a70d1a)))))) (q (q (q (q (q (w 0x2da6109833296cf 0x2d1a5b6c2cd0499 0x18842ce4b4787ce 0x49c09688348b3b) (w 0x1fac30d8598906b 0x11a417a8b6c96df 0x182c1098b670f4e 0xfb4577826a96cf)) (q (w 0x7543d388e295df 0x2d662fc8b5896db 0x104a24ac49508b9 0x232c2e34b7385ba) (w 0x17125bac5fd1197 0x2c7c3354b798c36 0x2c745788b2896fb 0x29dc3884b7f85de))) (q (q (w 0x287c1264b858636 0x9ac16c8b67170f 0x2844156861b099a 0x1a3419c85fd13ea) (w 0x1ac25b3c33705ea 0x196c2e24b898bfa 0x2e3608d81409717 0x26125c8c65d0cfd)) (q (w 0x18fc1354b939566 0x2e6e0e2840c972f 0x129e2d884a70c89 0x9aa322c7b71065) (w 0xc6c19082f103d6 0x1ac21d1c3a305e3 0x3d444a4b9d8dca 0x19141fd40f5902e)))) (q (q (q (w 0xf861f081448c8b 0x51244ac0670586 0xb345c341138226 0x2d6417a89f5099a) (w 0x1722166c2130f4e 0x84c5b34b878c92 0x2e9622289be973f 0x28325d3c21316e9)) (q (w 0x2adc0a04bab87da 0x2ebe02b841e975b 0x23625d8c4cf1121 0x2c52200c7dd0802) (w 0xb0c5394bb392d2 0x2641fc4a7380ce 0x181e303861e8133 0x63a5dac11f066d))) (q (q (w 0x74c1234bb782b6 0x11a41264bb983a2 0x2e1a234c2131422 0xb2c1354b87887e) (w 0x2e2c1354bbb85ae 0xfb419d868d05ea 0x2f0e2b889d0977f 0xb8c31c8b47081d)) (q (w 0xd2c5cf4bc5868a 0x199c58f858c973f 0x2f261508a30963f 0x21ec44185fb0d61) (w 0x10fc102882e9107 0x8d43b282b89797 0xe8416d47658416 0xfa40e18961082a))))) (q (q (q (q (w 0xccc573821e979f 0x2f4632f826a95cf 0x1b54207863913f9 0x26bc2ed89c897a7) (w 0x10d40fc85b297af 0x2f665b288fe886b 0x2f6e42987dd0499 0x8ba2f0c5e11365)) (q (w 0x103419c82af040a 0xa8e151885a845f 0xcca5bccb790b8d 0x190c36c4bdd968e) (w 0x2dce4fe8b728c87 0x5c00680130fdd 0x2f8655b830a97bf 0x2a620cfc19f05b9))) (q (q (w 0xaf452f442f885e 0x156e2ad86d6857b 0x9aa192c6590649 0x17442cf4a998c72) (w 0x11ac13d86828ba3 0x18042d78a3d0b62 0x28f413d85b088d7 0x2f9e192859497c7)) (q (w 0x1a1435a819d04d5 0x2fb61f681ba97d7 0x2e5a2d0c5ed0b41 0x1740a24b978d6a) (w 0x2fbe03583d680bb 0xe9c36b8b970db5 0x2fc615a8b3a972f 0x2bfc56dcadb1465)))) (q (q (q (w 0x284c1fe401d803a 0x2fce2a0816895ff 0x3ea5fac82d1669 0xcfc5a640fb85de) (w 0x1c61a48070969b 0xbc21d1cb3f0745 0x102420042f1872e 0x10262ff84688803)) (q (w 0x2ca2234c6e71789 0x2cfc5c24b29967e 0xb362fc82cc970b 0x2882478c5db11e1) (w 0x12dc11f43b98772 0x12de02b8628847f 0x26d62f485d71369 0x1b5c36d86b51531))) (q (q (w 0x51a54cc3a71443 0x1a2419d4bc580ce 0xb342668ac097ef 0x2bba560c5990fd6) (w 0x9a2577c3ed162e 0x2b6c11a4269874a 0x29632780a4874b 0xbc256dc2b50f01)) (q (w 0x15945ec4b1794ee 0x1a3419a456596ca 0x164c3f185a096cb 0x58e0b185468fc7) (w 0x9aa2a3c12d0ff9 0x1b5a5ccca771732 0xab45b74bd98d0a 0x1a7429789d096df))))))) (q (q (q (q (q (q (w 0x2fee51a884497f3 0x1ac5ffc1470e86 0x243c4d989211803 0x1ac47a4c039312) (w 0x300e34e8c0291eb 0x25e2602c52d13a1 0x2462603c9850a5a 0x3026481899d1802)) (q (w 0x2fe65338bf91805 0x2eb60878bad060d 0xe1456180a50efd 0x260a052cbf106f2) (w 0x269a4d6c9ad1802 0x14b44d04c038d3a 0x15c44904c0b9392 0x2382606c4e917de))) (q (q (w 0x1a7449e48e18d66 0x18c44758084981f 0x2cc45e5879091d7 0x23ac5668745057e) (w 0x10fc1124bcb8a5e 0x1f3c41785b3044b 0x17dc3a3820503b2 0x17bc2c981470f22)) (q (w 0x302c15f85e900d6 0x2f2c2978c0711d6 0x1e465938b6317f2 0x16345e5c5711115) (w 0x192433588311016 0x1c0c15f85e909d2 0x21ec475887f110a 0x221c437852f0a5a)))) (q (q (q (w 0x1632335cbf90f22 0x2fec37f479196fa 0x1aec34e8a048dff 0x250c60089489063) (w 0x24bc600892896fb 0x2df437286b1068e 0x43c214876897f3 0x2b740a18a330416)) (q (w 0x1ac3a1876d0f96 0x2e723b4c1df17f6 0x2fe44888913068e 0x4545e788b69223) (w 0x1d0c447814110be 0x217e60088d717f6 0x203c2c685711365 0x1ac27481470e96))) (q (q (w 0x1b941a3885f12f6 0x24bc3b4892890bf 0x26b45be885f0e4a 0x303448e47698b9a) (w 0x24442fa8769122a 0x1da633585b90a5e 0x14b44968347128d 0x217e35d89a50d62)) (q (w 0x14bc2968c0912f1 0x27640a047698ed2 0x45445bc58d111f 0x2f3c42c49118ae6) (w 0x24441eb88af00ce 0x13a428b84cb118e 0x24242fd890311fe 0x1b943dc86b10a5a))))) (q (q (q (q (w 0x17ee47b88f9068e 0x13a41eb857112ad 0x17bc42f89511286 0x14bc2fd894300d6) (w 0xf5c2b8893c90b3 0x24dc494806b09d2 0x216437286b1068e 0x17bc42f852f11d6)) (q (w 0x17ee33585fb0ed2 0x1bfa39ac5610e69 0x13a42f788811796 0x220c358888510fe) (w 0xd1c37287b90a5a 0x21c4437887310ea 0x17ee33585b90bf6 0x19ae03584e907ad))) (q (q (w 0x2d8a37fc69d141d 0x23540a345fb8bf6 0x2c923b4c06b0bd6 0x74c19b40ad815a) (w 0x864135485983aa 0xfe45f883fa90bf 0x4040cb48719586 0x17c421848738116)) (q (w 0x131406448838b26 0x235605781bb110b 0x105e2088bc9082d 0x229a2fdc6970bf5) (w 0x187a484c9530ece 0x242648489138bfa 0x17f41a5885316cd 0x275418248538426)))) (q (q (q (w 0x51c02d885312a6 0x2db45b348538e96 0x24a610985b90696 0x203c2c5857113a2) (w 0x242436386cd10a6 0x15842a485170212 0x1b364898bc28d8f 0x2c8c2978ab31311)) (q (w 0x15c436689d10d76 0x5043a5880f0b16 0x2842363c5490d8e 0x1b362fe8ba700aa) (w 0x91c4ef82850405 0x22cc274891090a7 0x1ed41fd89511402 0x9fc1f681410e92))) (q (q (w 0xccc1e08853055e 0x1a340eb85930db2 0x14bc08486cd0d0a 0x17f43f2834b1252) (w 0xb1a459c2130a2e 0x22cc5b1425d84ba 0x5b2163c5fb0d8e 0xa84135416d8aae)) (q (w 0x75c199836b0543 0x91c366827d0d1a 0x17f41a589290a5e 0xddc18246c78426) (w 0x2bdc49442c7858e 0x1e543a48b630a2e 0x214a163c5fb058e 0x227c1fd8739055e)))))) (q (q (q (q (q (w 0x1e43a483870f6a 0x206c1f640798282 0x1e23cac8dd106a 0x211c3ff82030d8e) (w 0xf0444a88630f2a 0x1a1434685930666 0x2d9c60386cd0212 0x1f941a58c0b0a5e)) (q (w 0x268c46e89470bfa 0x17ec1098517058e 0x13a42b888b680f3 0x2d9c4ff89210212) (w 0x24643f2834b123a 0x145c03c891f1192 0x1e660785fb0426 0x8aa163c6e31225))) (q (q (w 0xb1c5b146c78e96 0xb1c2968938858f 0x244a03cc5fb00f2 0x2e22163ca2f0dca) (w 0xb1c49c83570dca 0x6203cc5fb00f2 0x662b085570aba 0x2842163c2bb1585)) (q (w 0x1e922fdc423083e 0x17ec19683ed03da 0x16623cac12d024e 0xe2c3bf459996de) (w 0xb1c1fe437b86f6 0xe443bf42c787f2 0x128c21e437f86fe 0xb1c1288b3a8717)))) (q (q (q (w 0x1a5c03c425190e2 0xed203cc6a514ce 0x9bc1fe439181ee 0x2e22137c3850616) (w 0x197c2e543b586ae 0x4c00b841c8eff 0x1f9621d8437091e 0x95c00b84210a29)) (q (w 0x95e2478013001a 0x123e0e982191531 0x119423184271749 0x206e02a8338884f) (w 0x111602f844513c1 0x2c02429c43b0839 0x13a426b46fb8df6 0x46402e44d78fe6))) (q (q (w 0x218e536823480bb 0x1d1c3a486f90f6a 0x10942ce4871828a 0x172434586d3087e) (w 0x21c22cec5e317d6 0x17744bd4871857e 0x5f244ac3271306 0x227e1fe83f9078e)) (q (w 0x21c2459c2f70ff9 0x1e92438c06b0bd2 0x1ff43458037005e 0x14bc09386cd025a) (w 0x22de2fe834b1252 0x218e3db877510c5 0x203c58485190b19 0xafc43888630fa6))))) (q (q (q (q (w 0x21c62f4806b09d2 0xecc0e08347082d 0x243c4388a0512ae 0x269c35d8517116e) (w 0x158429789890a5a 0x39447980ed1156 0xb5c4238202882f 0x84c3f5824d0f4a)) (q (w 0x21ac2fe834b1252 0x16c0358067121e 0x2e2c2ce89b29213 0x123c475825f0cb6) (w 0x273403585f51532 0x22dc20b890f1646 0x14bc4c486bb0a2e 0x23cc07688ab0ac2))) (q (q (w 0x1a7403c80e516c6 0x1d2c4848144882f 0x1634504880f087e 0x231408a85171246) (w 0xb4c32d81b88b3b 0x273443585f51532 0x136427484eb1646 0x14bc4c484170b3a)) (q (w 0x2d8c29689a70d76 0x1a74455856111e6 0x1a74564807901da 0x6e61cd814480f3) (w 0x105e3f984b31565 0x167634e80791241 0x2f920acc1bf02b1 0x22de4b3858d171e)))) (q (q (q (w 0x722cec59d14cd 0x2bfa00ec5e9004a 0x2d0a475c4e9057e 0x2d42484c349023e) (w 0xcec36b86d305ea 0x1ffc176491997ee 0x4763c0811c85db 0x2dca48ecb471085)) (q (w 0x1b5c36d86b50c72 0x1f8e2f687e2925f 0x24be2b081c1125d 0x24de1ef814f10d5) (w 0x251e43380671309 0x6824c1c6a1103d 0x1a9440b41a18012 0x145406c82fa934b))) (q (q (w 0xa444be40d98d22 0x222c40e898885f7 0x2f840a349ad918a 0x27fe1c380ed13b3) (w 0x118a39bc5610e6d 0x1acc25d45098a12 0x187432c850f0fca 0x222a500c6310e06)) (q (w 0x2a7c36a4a2f8a62 0x19dc15581c694db 0x1b545e982070c72 0x1d3c1908689054e) (w 0xe0c16e8511081e 0x8fc3ec8269158e 0xeb41a883970a62 0x81e3d183510ca6))))))))) (q (q (q (q (q (q (q (q (w 0x1d3c190868914d9 0xd44563855d0a22 0x134433f4269875a 0x2c9416e8b908557) (w 0x2c9451043838742 0xe862198194872f 0x106a33bc1df13fd 0x194c50d80850d0a)) (q (w 0x106e30086310976 0x6ea329c2e50499 0xb4459246d580a2 0x1f661d9892e8f47) (w 0x2e641e1828f06f5 0x15242a6879b076e 0x16342c5896709b6 0xede1bd83c2851f))) (q (q (w 0xf0e27185510b1d 0xf24497c2b107f5 0x15a41e1879b076e 0x23cc455828f0ade) (w 0xf44497428f938a 0xb4e169826a876f 0x8aa1e4c7830aa9 0x3c40f2406180c2)) (q (w 0xfbe1f7893c81e3 0x1e0e30a861715c5 0x118c22e801f0859 0x12ce25986a8803f) (w 0xf22497c4e91399 0x1c22510c667093e 0x163a536c0ef01d2 0x20b441f880b1442)))) (q (q (q (w 0x3e43fe4a21907a 0x151e0938546953f 0x16ba56ec5e51311 0x13e4571c4a50946) (w 0x2c0634e89b895ef 0x1d9a56ecadd1399 0x17544c4476781da 0xf8c46c45d59372)) (q (w 0x110c58948d997b6 0x2b7e1608ade9627 0x3ae0758b570e09 0x291e109833f148d) (w 0x254a51fc1f9147d 0x2cc25a1c6e10dce 0x1a845804b5190e2 0x2d9e34d89d096af))) (q (q (w 0x24ea07fc4db01fd 0x1b842fa859d0ede 0x1ed4407828e9277 0x46c0a287490e96) (w 0x243c4c4893d00d6 0x1c9434e893b145e 0x14c42ce823f0ede 0x2d5c5b186e10bea)) (q (w 0x2cd42cd8234847f 0xa3e27482bf1466 0x1be419389b3139a 0xa3a193c82d0f9e) (w 0xa3e41687cf0df2 0x2acc1bb8549158d 0xc9c3d9880907fa 0x2b241a189cd057e))))) (q (q (q (q (w 0x243c2ce888b00d6 0x2d5c11f8b631312 0x2854425459b934e 0x2d8c298859a8e4b) (w 0x46c1f0459b8d3a 0x14c45b143e1879a 0x268415f83e09097 0x1f221f0c90300d6)) (q (w 0x22ec41a821914ee 0xf041e983350666 0x24b41a182ef06c2 0x167443f806b07c2) (w 0x26842f182bf1096 0x26744bc8903134e 0x2d8c11f8b5711ba 0x20d634e87fc87c3))) (q (q (w 0x29dc19587c901f2 0x18bc58d83330432 0xcae2ce834305de 0xc9c08d87470289) (w 0x23da193c69d127a 0xc9a425c90f079a 0x1a744c4888b00d6 0x2d5c1e0832b1096)) (q (w 0xc9e1938b268657 0x299c193806b0e51 0x1ac1b043278e8a 0x1a74591888b057e) (w 0xd0c3a28b27112a 0x1674195832705de 0xf842988b570d76 0x8fe5b1859b047e)))) (q (q (q (w 0xc9e11f883116c5 0x8fc2ce82690b01 0x14c45ab8b63064e 0x14c42ce426996c6) (w 0x8fc13486e1040e 0x14b4103cb5716c6 0xcfc123423f96c6 0x26ec274878284d3)) (q (w 0xcae29489bc864f 0xd863a58863028d 0xf8648d84771299 0xfa40dd80ad029d) (w 0x53e32c8b60815b 0x2e022c0c6931389 0x1b845004729868e 0x26442c0832a9063))) (q (q (w 0x16062f487f68657 0x18b2425c1250675 0x154c278449d893a 0x148402b845490ff) (w 0x17142e383370cb2 0x93435584149177 0x1a5c4a248f786ae 0x5141cc84629207)) (q (w 0x210441f874b0fa2 0x42c08887088733 0x9dc0bb446388fe 0xec436d41778616) (w 0x4f2384c63904ef 0x1a5c46d413d929e 0x26da496c8ed1237 0xa4411a493b96ce)))))) (q (q (q (q (q (w 0xa460ef806b04ce 0x253e4ef807f0499 0x28f24bcc4cd0cfd 0x5a24cec5b10506) (w 0x217a4d0c19301ae 0x217e2c985cb03a6 0x26ee099812b0839 0xe3615b838d152d)) (q (w 0x27f2500c6f50db5 0x152c23f4a158762 0xbdc09580e2945f 0xe1c05045058a0a) (w 0x29de2f785b2947b 0x86442182ad0349 0xe240504a9784be 0x2c9e17a82dc958f))) (q (q (w 0x10425b0c4eb14e1 0x17f43d24b6d917e 0xb641f647a58696 0x1ec2fd4b6f93be) (w 0xd24109824b00e2 0x186433e40719212 0x1b3c1b583730de6 0x146c48b831b063a)) (q (w 0x248c2c5880313ce 0x1aac19985490ffe 0x1ae203dc7030d5a 0x1ac42dd870d06e2) (w 0x23d448a432d865a 0xd0c1aa892313c2 0x10fc2cd832d0666 0x2f406e84890212)))) (q (q (q (w 0x15422a84cd0e06 0xcb648981270646 0x21f448b80031201 0x10fc03d8913065a) (w 0x374261852d0212 0x1c0c21e8515017a 0x11542408009099a 0x37c06a852f00aa)) (q (w 0x1ee093853107e6 0x2f60e981d70b8d 0x2ff206ec6010e65 0x192c40f432d80d6) (w 0x75c0e985ca8693 0x205c1a68a4a86ab 0x494008800b002a 0x440058015102e))) (q (q (w 0x146e29888ec86e7 0x28222cdc2bf0f55 0x21b22ddc44309d2 0x18c42d0451b8a36) (w 0x1cce34988f28d9f 0x75c0e980111195 0x23d6295891a9197 0x16c224ac49b0929)) (q (w 0x21b248ac1d703a2 0x25d228dc51b11ea 0x180c21848f589c6 0x236a218c1d703a2) (w 0x13a444d46038d3a 0x278626184569137 0xfea322c6450fed 0x1e2e15f8b090f16))))) (q (q (q (q (w 0x2b0a36ec6dd11e5 0x23944688b738532 0x199c15d849f11e6 0x135c27486dd0fee) (w 0x1aa441e882d082e 0x54005896d0bca 0x2f1c4ba449f8022 0x23441be854f0d7a)) (q (w 0x20b429a88e711ca 0xfec15a82bb107a 0xaee35488410f6e 0x3d40a08aa7028d) (w 0x232418f8a0701ca 0x1e6c58c8b3b06f6 0x744008800b03aa 0xddc28d88e511a2))) (q (q (w 0xdee2ba88f281eb 0x19241aa834911e5 0x154424a8a21087e 0x231c15d837b01ea) (w 0x1f441fd82bf056a 0x20fc29a87b70e96 0x1aa426b84171082 0x2c00a85e511ce)) (q (w 0x13a447288d10022 0xad62cd864481eb 0x205c09888590696 0x2c00a85d30d46) (w 0x15c447942bb8022 0x15e415d88ac8693 0x203440f88f30c96 0x2c07a88ed0692)))) (q (q (q (w 0x1eaa15dc011002a 0x172c2fe843f0f16 0x4400580150b8a 0xd2628d81d703a6) (w 0x542e685fd0569 0x2f215ac0110016 0xd2432482b50c36 0x23b413186650576)) (q (w 0x1b7c479426381ea 0x23ca15ac3490c92 0x27e415a881f09ce 0x54131858d1006) (w 0x23b427480110016 0x14a440640f581ea 0x3d4294849e84c7 0x33c08c81ce856b))) (q (q (w 0x2acc0ba8871003a 0x20241fe8147028a 0xafc14787b30e8e 0x17bc3d587e900d6) (w 0x236c4658b750b9a 0x2c00a88e3056a 0x23440eb81d30022 0x3d424f851b08b2)) (q (w 0x5400582630d42 0x7607a849f0022 0x25b43d585650659 0x4244118347068a) (w 0x199419d884b1636 0x4400581d5002a 0x74467845903a6 0x2c6c1a3892c81eb))))))) (q (q (q (q (q (q (w 0x3d600e88cf01ea 0x17f421f8b090f55 0x192447185c506aa 0x27e453586df09ce) (w 0x208c2c68803100e 0x13a40eb81d306e6 0x22d447985790782 0x7446780f507d2)) (q (w 0x2c40b873311da 0x23cc30180150022 0x3d646685ca803b 0x7208cc6a50039) (w 0x464131401d8d32 0x23b400880150016 0x77c44c401d803a 0x5d6293891a8233))) (q (q (w 0x235a0e7ca830b69 0x2c4b6801d02ea 0x7920bac011002a 0x14bc46b41d5946a) (w 0x17da00ec175003a 0x14b446e4175857e 0x1a5c4b641d7803a 0x5400581d703cb)) (q (w 0xb0c1fe41d78022 0x7429288dc856b 0x5400581d7101a 0xfa419d401d8022) (w 0x4c457741d78262 0x135c0848abe8577 0x149c07287ef0896 0x108420f841d05d2)))) (q (q (q (w 0x149c5ef432d803a 0xcb42a48ab30693 0x267c354883f1016 0x123424184870a4a) (w 0x14a4448432d803a 0x121c2958823065a 0xcb600e848d0906 0x14a44b685e50691)) (q (w 0x742418487091a 0x17f42fd432d865a 0xd5634987fc8693 0x171c2e182a90cc1) (w 0xbbc387874e8553 0xdee349896c86e7 0x121c19686970369 0xdf600e848d0906))) (q (q (w 0xcb40da852f03c9 0x120c243848d17be 0xd244d24495803a 0x120c243832d036a) (w 0x6d44c1801d091a 0x12342418487065a 0x18740d34349803a 0x208a0d3c6210c46)) (q (w 0x145429880e50cd6 0x1fe40d38a870a92 0x207c15485ef047e 0x19943fe869b0ae2) (w 0x108420f841d0846 0x6d41a487ab08b2 0x14b44cf84e9065a 0x742468483090e))))) (q (q (q (q (w 0xdf44b641a7892a 0x84c30941a7834e 0x28ba0dac5cb0b86 0x279439389670882) (w 0x151400b43498ae6 0xdf62c9844f0d22 0x45e0a28117028d 0x10863fa85010891)) (q (w 0x19f224ac6a11335 0x77c5d6449f899a 0x1a844dc44e781d2 0x222c4cd80790a37) (w 0x159649085310a52 0x12522cdc6090ca5 0x151c5d544958a52 0x11d45c2460391e6))) (q (q (w 0x172409f862701ca 0x2824407843f0e96 0x192e17784eb096a 0x1724024807b0ff9) (w 0x9ac5dd8627049a 0x17f429689a706a6 0x84c1778529173e 0x24845238b4712ae)) (q (w 0x1632329c93d11e6 0x1b4407859b125e 0x3e409f87fd0e96 0x9941b582f101ca) (w 0x2624325886b0ca6 0xd4c2fe899b0a5e 0x2d1c5cf81090426 0x248c4798921148e)))) (q (q (q (w 0x269c49e86030a52 0x2e1c3c8459b8a5a 0x27342ed84e91412 0x93443582af05ca) (w 0x248c2cd805b00ce 0x2e7c30182130212 0x14bc4c488f3127a 0x14a44cd852d134e)) (q (w 0x166e49083530bfa 0x166c325cb5313a1 0x7ac4d984951372 0x222c49081f303e2) (w 0x22aa0f5c9d10a62 0x23c4239855308ea 0x7fc4e989cd108e 0x269c10385f51366))) (q (q (w 0x14b43b787071336 0xc3c14081d90a52 0x23cc5bf852f1312 0x4322cdc313062e) (w 0x145c09a874707da 0xc0048007028a 0x23cc2cb85e303fe 0xc3c189828103b2)) (q (w 0x222c084890f00d6 0x18bc38687fc821b 0x11d41358b8506de 0x164c381862706e6) (w 0xa0408689b303f2 0x2dfc2978989061e 0x24f4189831711e6 0x297a086c9d10c96)))))) (q (q (q (q (q (w 0x255c2f48b71057e 0x269c37486ed139a 0x192c49e859b021a 0x2624035837703b2) (w 0x222c4e883130a5e 0x12544dc410d921e 0x4364e8810d03ff 0x86c49e81e11719)) (q (w 0x151c19b41e1840a 0x262403581e11592 0x19bc30e41e1921e 0x1ac44d989cd0e06) (w 0x7842e685e30bd2 0x144c18a83110ffa 0x76407280f9020a 0x269c2978989121e))) (q (q (w 0x786294899b0a5a 0x2b22188c3431591 0x266c188831b05de 0x12544dc81e10a52) (w 0xd7411a41e19116 0xc5e2a7858e8627 0x1ac0dc435d89c6 0x13a448781150373)) (q (w 0x82a1b9c9a7139a 0xd242c6876b08b6 0x279c35286f9101e 0x11143a087470e96) (w 0x1ee44e9896513c6 0x1ac4b989c506e6 0x4544d389b9121e 0x78446289230622)))) (q (q (q (w 0x26244d3899b092a 0x764297852d0a52 0x113c0a741e19116 0x21ac18088aa8623) (w 0x9ec14284c68603 0x4340f0434984be 0x2744490853103d6 0xdc2d58200821b)) (q (w 0x274c1c48a8883c3 0x15244ff88ab0ac2 0xdce438817483d7 0x16ba22dc38913b1) (w 0xf7c2078b650d56 0x2c8c5cb4495868e 0x2cc422d88ab13a6 0x151c24a895713fe))) (q (q (w 0x110c40e89ad127a 0xa0430e89b90d4a 0x7ec12f827b050a 0xd428885130402) (w 0xbf40ec88f301ca 0x14a44cd852d134e 0x222c297898900d6 0x18041a44495921e)) (q (w 0x274c22d8871139a 0x7644ff88ab12be 0x131e140828500d6 0x7ac1e087af0fa9) (w 0x16bc591868b16ca 0x131c35686ab16a2 0x110c4d6893d0a8e 0x76430e89b90d4a))))) (q (q (q (q (w 0x262403585291336 0x166e142888b0a5e 0x1f4c43587b70df9 0x175c4d68b13037e) (w 0x18a2313c9891116 0x384325c9e3087e 0x56c3fe86c5118a 0x1654192815f0a8a)) (q (w 0xe2437986271372 0x1ac4d382fd0d76 0x3864ab888b1312 0x38459185e906e5) (w 0x255c4ff88ab134e 0x386445898900d6 0x56c3fe864b1189 0x21c44e6832502be))) (q (q (w 0x1654358845b06b2 0x3844af84c713a6 0x16a421b8197032a 0x1094285850f03c2) (w 0xa1414082830b36 0x14b44d382fd03f6 0x22ac24a85291336 0x1ac0ec895713fe)) (q (w 0x243c445852f1312 0xaf615e86fc81c3 0x6fc05784f30185 0x175c4d682bd10d6) (w 0x18cc0068be71372 0x145434584ff0b5e 0x10ec445898900d6 0x61c46243598c02)))) (q (q (q (w 0x1bf44b2886b030f 0x157c3d78743001a 0x27341ac81eb0ab2 0x1aec22d838910e2) (w 0x1ac4ff88ab134e 0xdca1acc88b1312 0x21403589cd136a 0xd644e985610b3a)) (q (w 0xbf4070802d0062 0x14a44cd852d134e 0x255c4ff88ab092a 0x14bc4c4806b03b2) (w 0x5a2042c90f1116 0x65c0ca84ff037e 0x25940c340e18a2a 0x15642af8743001a))) (q (q (w 0xaf443580e103d6 0xdc3908389139a 0x9841408009005a 0x7f410085e313a6) (w 0x2144d982a7040e 0x7644ab89ff1156 0x14a44cd852d05fa 0x222c297898900d6)) (q (w 0x302042c495121e 0x19ea070c0cb0992 0xa1413d8349064a 0x2b644d689b882d3) (w 0x1bac0b486af0bea 0x15642af88f1139a 0x14bc4c481d911e6 0x9ec2a485291336)))))))) (q (q (q (q (q (q (q (w 0x3b41ca89d882d3 0x7f44e981691156 0xbf40ec89b3040e 0x14a44cd852d134e) (w 0x222c297898900d6 0x24da0b4c085121e 0x13ac4e688c50d4a 0x28142c78ab30e4e)) (q (w 0x203c1858377072a 0x51c3a1874b146a 0xfcc445806b01da 0xaf637585a2830f) (w 0x273415e83471591 0xd263a5880f1566 0xaf420886ab14e9 0xf7c1a381c116ca))) (q (q (w 0x46c08a893d118a 0xddc1a481450212 0x2a2c559434980d6 0xc0c55b814486b3) (w 0xd1c15e411b8236 0x273408d893d06e7 0x274c035834906b2 0x164c1928a748237)) (q (w 0x46a1a4c7030bde 0x61c45585610abe 0x7642a4850f02d2 0x14a44cd852d134e) (w 0x243c445852f1312 0x1aac547411b810a 0x87c2a382bd1076 0xf7c0e08729068e)))) (q (q (q (w 0x1a9440e89ad127a 0x1a3c27f83491372 0x222c48785150d16 0x14a44cd852f1312) (w 0x53c27d868282d3 0x10fc2f489cd0dd6 0x4544f189b90226 0x21ac46289ad09d6)) (q (w 0xa0c0cb81c50382 0x7842d6827b0502 0x269c0b484250fc2 0x262403585291336) (w 0x53e487888b0a5e 0x18040b4c6330b5d 0x87e16788be83c3 0x21ac0e288730196))) (q (q (w 0xb4018862112b6 0x23cc3d085af15ee 0x27342f489a703b2 0x2caa15ec989121e) (w 0x26b449e83df0382 0x17bc4dc86a5103a 0x78415e86ab0d5e 0x10dc28a868b0d1e)) (q (w 0x222c487814f0902 0x266c2978989134e 0x154c0c3414f8a52 0x14542a18432830f) (w 0x2401b8195032e 0x7f410082610502 0x61c455814f054e 0x243c17e81d913a6))))) (q (q (q (q (w 0x14bc4c4852d134e 0x21424a85291336 0x2b7c435414f8236 0xd1c3e98bcf0eea) (w 0x110c4d6893d160e 0x26e44da89cd0d4a 0x1b942ce82070836 0x1ac042811b029e)) (q (w 0x14bc29489891336 0x23cc445852d134e 0x243c17e89d103b2 0x46e1c4836c810b) (w 0x2164e885310109 0x16ea0a7c9270235 0x14c44e841878ae6 0x24f448981fe840f))) (q (q (w 0x15bc26d8a0883ff 0x7fe5a981fe854f 0x14a44cd84011591 0x7fc4ab88f3046e) (w 0xaf64788988846f 0x6642068b5307bd 0x23da1a4c1c106ae 0x24f4301820d005a)) (q (w 0xa041ff88bf16a6 0x23cc0e082370692 0xaf211bc1ff12ae 0x180c0fa89b30a5e) (w 0x269c37589cd03b2 0xbdc39442bd8dda 0xaf40f685470ffa 0x154c5a9893d0cae)))) (q (q (q (w 0x1bb44d382371156 0x7fc50781ff12ae 0x146a11bc9d1010a 0xbf4294899b0b3a) (w 0x16141f986650de6 0x81c0ff82370ea6 0xaf64e8810d010a 0x84c5cf89df0a8d)) (q (w 0x26e4352893d0696 0x1824479899b0d42 0xff41578529139a 0x1ebc15e8b230712) (w 0x21411b81ff146a 0x274a0ffc9d1021a 0xbf418183890aca 0x43411b81ff03b2))) (q (q (w 0x61c5af41ff93a2 0xbf408a859d1372 0x269c35d8b231116 0x269a11bcb3d0dc6) (w 0x27344c4852d030e 0x2b2215ec6090c1a 0x16744dc82bd0c3e 0x8dc294899b022a)) (q (w 0x2144e8888b05fa 0x273211bc8c5040e 0x14b430489a7030e 0x45429789890d62) (w 0x14a41da899b1372 0xaf61ab88c51116 0x1fac4d985db1071 0x201421f88111592)))))) (q (q (q (q (q (w 0x61c4dc858d1412 0x13a444581150ae6 0x61e2978989167a 0x1bb437589a7139a) (w 0xaf646281d9057a 0x274c46281d9030d 0x80c560851a830f 0x2c541368a0d108e)) (q (w 0x3bc4b4811b0782 0x45451c844501d2 0x14bc4cd89231312 0x27340a7834b0a52) (w 0x25cc4e288f3030e 0x231444582fd03b2 0x274c15e89570712 0x2144e882370ea6))) (q (q (w 0x21608681ff040e 0x43657882f504d5 0x243a0a7c6971335 0x17542f585931416) (w 0x1ff20c3c9890b9a 0x17ac0c3890f03ea 0xdc419d41879312 0xbdc386821304d6)) (q (w 0x7bc492812b033a 0x61c2f58593121e 0x23cc4c485d515ba 0x21435485270b9a) (w 0x26243b4808483ff 0x3940f9890f0a4e 0x7fc3c78840840f 0x222c1038921046f)))) (q (q (q (w 0x2872103c0e503b2 0x7640728207046e 0x8de26b89cc840f 0xaf647989bb1745) (w 0x19f433c80b50de1 0x2d643584f30cca 0x138c29980cd137d 0x1ff402f806309b6)) (q (w 0x114c230845d04aa 0x2714291843f089e 0x27b401b842512e6 0x222c29289a7086e) (w 0x13f429389890a56 0x28dc4554349810a 0xddc1d683b31242 0xc3c181892086b3))) (q (q (w 0x1a0c364830f8d22 0x8dc2c682af09b2 0xddc1ac89570c56 0x5cc169435983b2) (w 0x134426282370cfa 0x1b6435a86b30fca 0x20fc389880b06b2 0x13f447981ff1082)) (q (w 0x14ac44585271312 0x16a429289a7010a 0x5ce2b3850f0b5a 0xabc1728a55121d) (w 0x2d626880b485a7 0x1a0c0c881c50de1 0x16342a984d91156 0x2d412a85410b16))))) (q (q (q (q (w 0x21ac4d381d905a6 0x1a9c11b89d30ace 0x159c21281530b5a 0x14fc1874191934e) (w 0xddc11b80b504aa 0x1dd4389880b0322 0x5cc0ff8841107e 0x54c43583490ace)) (q (w 0x262427e86a703b2 0x14ac44582070a4e 0x109429289a7010a 0x143c2d684370b52) (w 0xc9417c8af4816b 0x5ce57d85c311fa 0x29240af868901c5 0x5cc28e844f04aa))) (q (q (w 0x248418380ed1156 0x17ac48781f303de 0x2d42ea8add030e 0x210441f87130fa2) (w 0x16a421b850f03fe 0x149c4c484fd03b2 0x214295888b040e 0x7fc4308836816b)) (q (w 0x1524310863113a6 0x5ce05a820705d2 0x61e02f80430289 0x2d40b98b2113d9) (w 0x105c4e64173810a 0xba42a481730323 0x149c4c48207016a 0x2d629289a7010a)))) (q (q (q (w 0x51401280cf1325 0x1ac3b4820908c2 0x1814291890f087e 0x162c27189cd0ace) (w 0x1f44405858f1566 0x210441f874b0eea 0x13f40ec897303fe 0x222c29389890b2e)) (q (w 0x14944d380850a56 0x16ac17485490b9a 0xe62012c207016a 0x1fcc274856700d6) (w 0x17cc4e68237121e 0x26e2067c5cd0bda 0x13f405a80cf004a 0x14ac44585271312))) (q (q (w 0x9629289a7010a 0x21205ac12b1799 0x1a641f741738d2a 0x5cc0128521010a) (w 0x51423e85c683e7 0x243c2f5806b019e 0x5cc4dc859303e6 0x269c01281090a42)) (q (w 0x2624295888b0a4a 0x13f404281d90a4e 0x157c2ac800c804b 0x5ce29289a6819f) (w 0x145c29580031115 0x222c27b8ba283e7 0x243c28b82010006 0x25f20ffc085004a))))))) (q (q (q (w 0xa4431183811146 0x2264544880b14aa 0x20dc41f877503d6 0x1ac4e286a91082) (w 0x3b45ff41eb8a92 0x7ac4e985611156 0x149c4c4806b05d2 0x7f4136852b1116)) (q (w 0xdc01a81f31242 0x243c4d981d903fe 0x5cc04280250bc2 0x1d9c0a9830083d7) (w 0x210441f87130fa2 0x80c4ab82810d52 0x84c5a6894b1242 0x7ce01b842513da))) (q (q (w 0x1e9c19d834507e1 0x98422987fd05ee 0x160c101852304be 0x27b40f98213169a) (w 0x12a415e8699127a 0x10f44d38481090a 0x143c44589890bbe 0x13f429585270a4a)) (q (w 0x940f58513006e 0x149c2ef41f3810a 0x1e9c22988b283ff 0x158428a420196b2) (w 0x3941c488ab13a6 0x1c4c18383030ece 0x81e4ab86a91082 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8412530502476195242009),(2,131957436063918),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,139103053660188),(14,1335409),(15,812186592599971416576866459718),(18,125908511137918),(32,10551960982613777399815),(39,194065480204296),(41,470472832268456841484048564264),(43,896317493198864519),(46,1261055727171215367),(48,1261037035473543173),(55,1117012568180719693),(56,70126220757662197494333593),(57,74960817064825511073480744),(58,62870046267194771252543621),(60,76473081297118850762317849),(61,41376907135322437705855967366583164980),(65,900812294652559497),(66,11073994872),(67,47193029724323313617874886896212115460),(68,9887945740058838016004),(76,2398355985746165399560),(77,515044718053547161499015979150),(78,99135754491495030974652441),(80,4685909879624235917343),(81,1589840494832894014),(82,1000293939306801620495058313269),(84,8892371093253319286929),(86,348491185451018102745894496329701396758673),(89,34155991763780352061521928),(90,968374535333118078),(94,127558852591779),(103,121509860581509),(104,9335169515514481582200),(108,619038332069011620116506788020),(110,616566985794377865346520776836),(112,7637744768020833730696),(115,2271899778577775274351287710793772),(117,1002816059322052934992117514246),(120,1387164214124322821),(121,62870636594536924620898437),(122,7464498730753579028238997021065296),(125,1031424932129742981),(127,285857938153959657355948328153388717142769378552823852),(134,58337460022479383659036822),(137,31435023117832309941911560),(139,693267278405405726601897902086),(140,15385071003414905135145),(141,562985691710398500),(142,277332120402588641210264829996),(155,828761849185148989),(158,2213847993370768736264),(166,8781690634858913194150),(167,14362329209),(168,4462662458455910608499610438803464),(169,99135754568056224505602065),(170,106115154485405),(172,626464157218677831915835392145),(177,75566055071195379099197599),(179,34155733486834873408847880),(180,8892375604550803497156),(182,1139547059999326328),(183,53198639737299335484866695),(185,14429438048),(186,279805883348067319445595521032),(187,762656900146834892375619485716),(188,1441221708136063035),(190,14905446628855839596585),(192,176473294159880),(195,1261048030455603207),(200,8855004675460597252169),(206,8892375605650314944687),(207,633901773564567400001813487778),(208,1067478469435760787),(209,517249969057446105599272303691146228449284),(210,71939646596753318401589398),(211,80273342496881),(213,67405731857672160349945996),(216,75264044833085625088704680),(218,5030631864864080937448332884230327),(220,29319919473868719998050326),(230,1085494517078286505),(231,114856402490096809503858748),(234,1878056573507633157),(235,7932969247040450379935),(238,77378373745326616365891759),(240,9187564042126802657476),(241,11363649248705133256724),(242,1116972980930379863),(243,10773348923201055662084),(244,10773348927599370608644),(245,118208775626878),(249,118210721783934),(253,810742502202318980),(254,1026919682631073957),(255,1026938920997167209),(256,4888632707764754448215384819531902),(257,1026919682631049348),(259,4259791347295339124098191493201945),(261,6004321182859828938078344638955526),(270,1585320400517718047),(271,7121294490099111927953),(273,31435650401713008532815880),(274,12101960436988187844616),(275,4686035998008135876639),(276,100615985537171),(277,1261037034399662085),(278,4685968444011913281567),(279,3300773018942773637955567241955025748983316488),(283,8855004675460597268553),(285,66499000599473590939918484),(287,1139536063473451095),(289,5192923328738667914020240177209492),(296,122113314269304002955452469),(297,1603340298196131876),(298,981897982156251301),(299,68916889267324277317238932),(300,563003284097843229),(301,563009331411796028),(302,311992928758686608703401328670),(305,1121476580557750358),(307,89464237222577360865640456),(308,70124449861227770748911780),(309,102266259734690),(311,11807303351597028188180),(312,1711436584655921197),(315,9445872506202152771757),(327,8620303887436636415292257262182408),(328,732891939054826197901163962393),(330,120960708026389),(332,122408425186410819356295234),(334,119688342092277903713206338),(335,77378373727311667563593878),(336,860289795288826018),(337,8560329707621518287023),(338,126458199531606),(339,3579060206902843064342),(340,8855482117502896029894),(341,77380144848951916751347888),(346,1441214007528095761),(348,14610330271413866733609),(349,4503227301542266204636248473313425),(355,122113314269304002955452476),(358,4888632707463113293633383715586198),(365,869296994543485073),(366,1085473625552068770),(367,1261090913690918937),(372,120960709066900),(373,1261048030589820950),(374,8855301951524279926928),(376,6936804533563708219540),(381,277330607695589446404731625488),(390,138552827437180),(392,8892375605650516533455),(393,31433842382078812268707848),(395,1585335794821365837),(402,8892407130847169839230),(403,13577884560991651110985),(405,876630),(406,968354193227153521),(426,80273342496889),(430,1585335794821341257),(432,1072087508490764745174707019784),(433,257513593465923043311625748505),(434,59543433975688664711766024),(436,111225787599528250737033264),(441,1121528813735911607),(445,1116972980930379903),(446,4685803659969039927738732335292563),(447,14905446626656480772125),(449,5192923329041194462796328870584482),(453,1026935627428962436),(454,37782769078483210838769672),(456,8117414157133750182035),(459,77380587593326033643094178),(460,7647018130941633363885791708913672),(461,154487894032464),(462,563003286043926557),(464,36558191927280464109599749622318907532),(465,6789217066326523355284),(466,2292169806059954773563903186337800),(467,1139514621251829917),(469,7121271974300132548756),(475,1441221704109383721),(476,1139511872942481555),(479,9298023809294114586780),(481,1585320400316342301),(484,307041169708493860410606764060),(485,1441187618577842207),(491,3579091732646768836616),(493,120960708673605),(494,70126220933327874010955926),(496,14020390286112150356075),(502,860288145685758111),(506,15436906723),(507,846777897163571333),(512,77680605177708426292412578),(515,860223266982633492),(516,69823804916390844010201257),(517,9150589481488032718968),(523,544997683829112905),(524,9298185895992430764099),(526,887298196832829572),(527,896305396087570564),(528,1017916332270862483),(529,124804368744580),(531,29961965646353279914391515904291907012083186728964),(533,138555311235258),(534,1459221259950268420),(535,9335097462319832735945),(536,132506520723619),(538,8560320698774204096645),(542,1026932878649892996),(547,12027736550504854511622),(548,124258908332187),(549,544992731194376212),(552,8191322758109539254407),(554,963883583378350214),(555,1035941177416278150),(561,2150158270771006118226982751887364),(563,66498668616648501276983430),(564,626470506403660189539518193826),(565,5192913425520880274340167749632168),(566,66498484090639526938181777),(567,72845455265533977341075596),(569,8523224525002509770911),(570,6789217068525882196125),(571,1711436585125814325),(573,108312969494662),(575,15053020595190753755202),(577,923326993851793540),(579,932334193106534532),(581,72845455256526777146785932),(582,986377388634980484),(583,633901773564576422044139577501),(587,1477236208014221353),(588,15436791894),(590,13429734148748914237484),(591,72846488539933675336818864),(592,563003286044024861),(595,623994323909329235073576566948),(598,131957302001805),(601,23690420328),(602,1585320401457192977),(603,75264155698198201958285447),(605,9445872513900143747292),(606,76473450290564718738555040),(607,1044962122310688903),(608,107607384921959781167112265),(613,963862685744357416),(619,544997683829129289),(623,4686035998005518393373),(624,3088713),(627,3726634145196720463891),(632,37783101282034714921214012),(642,968374535534575763),(644,31435023117833409453539336),(668,68915560935102388437680260),(669,9335178527112722612397),(685,9445872513898667016349),(689,8892375604550803300525),(699,6493974569610265034833),(701,1153058409979633848),(704,111225344864155832655675433),(714,9187550532977523703905),(716,8855477612801408032937),(718,1139537711398584407),(720,1085497268072390820),(735,1711436585461260333),(744,13134568225872583925796),(748,1080989263351193705),(751,1026930674659958889),(755,1117018059497611305),(763,31433842382078812268691464),(765,574474000446768720772995268740),(771,1153058409173934249),(776,9150634525732254580777),(780,1135037413527748780),(781,131957435981998),(782,1121526065091354820),(783,1153058409375260841),(786,4612194978516762697788),(788,9187519006128649724039),(790,13429734148748914294828),(791,1121500773102297223),(801,626473226597592430477972045996),(802,279807698175895001061485166640),(803,13503584176538181550126),(810,1589839395522650204),(816,131957436039342),(817,131407076245678),(821,34155733495842073737371668),(827,30527775260712291088408584),(860,138555311210682),(864,1711436585125765173),(866,1126026915805282482),(867,1950087777387347973),(870,616563963369094323335022846103),(871,1139543212379906212),(874,67102725648525156399890567),(891,77378373727300121617735825),(892,3481897),(893,402911604467305548626650698080924291088388),(895,1157493282008916032),(896,1751958533056086060),(897,1121527164602982497),(898,1823994134176776196),(899,1153058409308528824),(900,9445872508950931841197),(901,7748447747163028619411),(902,137454121574547),(903,869298644079460514),(904,623979815286658158755778363540),(905,3547445),(906,89464237222577360865640473),(907,14315015698960621871108),(908,477902286077402023408285507729),(910,7932955736241568268447),(911,3318029),(912,4612194980714980483113),(913,1261037034668236822),(914,1445711009750097961),(916,9187347844052699832470),(917,3514641),(918,3547409),(919,13909313446075121041416),(920,66525352976425),(922,1153060608667033757),(923,1153060609606557853),(924,1139548160517439645),(925,13134550210372281212969),(926,8191322758108935544991),(927,1153060608666992819),(930,13422485576),(932,3514649),(933,3547417),(934,3394471154679204233236),(936,8523395679382683246727),(938,8412679160296561352741),(939,3547421),(940,1261048029516054545),(941,3547423),(942,3252517),(943,3350821),(944,99135754568059523376398344),(946,402913099930024543022337191212044221743110),(947,1387144422915022873),(948,544975689837912084),(951,1153058409375260853),(952,1139548157295960173),(954,3547433),(955,1769972931565568044),(956,14352044320389790793794),(957,1783483730447679532),(958,14499618272979467206722),(959,8523413689382341042342),(960,1842030525603495980),(961,1657456611449176144),(963,152458630924802334858062705820768063848457),(964,1135039063399170237),(966,111225344864159681416273961),(970,4706091014078297540169694620868744),(971,89464679944432381115809817),(972,4685968444013859700798),(973,14942340130748496445506),(974,62871706577752443885592712),(975,193529012559952),(977,9335137974922786513058),(978,9187518980837935972488),(979,8523224525002509721750),(980,596758434119235748101247860910),(981,756685010740740136),(982,1008928925903593630),(987,3547457),(990,8080475631340185878675),(991,3252549),(992,3318085),(994,3318087),(996,1121499673590669445),(998,846777347407683732),(999,3481929),(1000,3514697),(1002,1441220604597878837),(1003,3187055),(1004,77380587593311188155621533),(1005,131957436039345),(1006,869296994543542434),(1007,1139516820879220884),(1009,72846488535441619373424808),(1010,125908712800453),(1011,3318109),(1013,1040457421293019305),(1014,99136086640974748803276808),(1016,9335137998564367016093),(1017,206716307120201),(1018,99516138307731),(1022,80273342496894),(1023,105565935476894),(1024,1080944183911415920),(1029,3514721),(1030,963850593599782998),(1032,3416421),(1034,1711436584387518493),(1037,7342659926432953974919),(1042,1585336894333091871),(1043,14647012062339038109700),(1044,3023205),(1046,3481969),(1047,1121523316177813670),(1048,9335174030110903541857),(1050,80273342496855),(1057,8523251547150365327510),(1058,1387164214124421140),(1059,963857191877664901),(1060,9150553435095270719608),(1065,1031432627436011654),(1066,70124486754712069675851909),(1068,101167352012950),(1069,8781695141208258961583),(1071,71939609694265668510605484),(1073,1072087508490764745174706987016),(1081,8117414157133615865989),(1083,1139543210634780829),(1084,1878056573977665577),(1087,37783101282034713646039069),(1089,127008962584740),(1090,67405252188283597323616392),(1094,544750442628953971534915158044),(1095,194065480204308),(1096,1117012568181407864),(1098,1080989268317118505),(1101,12987070839973862776861),(1103,122113314269300151913250857),(1105,1585320401322975249),(1106,999917328870719511),(1112,16711598134),(1115,8032705751221024315005589015511069),(1117,4888635188482085900506085136416934),(1119,869298643609600157),(1125,1044962121505898659),(1129,4612194980714644938793),(1130,512564606734553706001419346056),(1132,70124818809623892112752776),(1135,999917328065290399),(1136,77380587588826833874542796),(1139,544992733879058492),(1141,34155733495842075348271145),(1143,31435797822528365793714184),(1144,37783101282034714921213988),(1146,17614238560735380225243086713983975468),(1153,117660630065216),(1156,1040432130579177619),(1160,3579060207449779937300),(1161,1153058409308151977),(1162,129757943210147),(1164,42540427859498684541034913448173207702),(1166,69822587354720235020370070),(1169,117658348167263),(1170,12214845561),(1172,9187518997881305768086),(1177,16644751480),(1178,15033376864),(1181,16644882552),(1184,1878069771674361916),(1187,9150485859658302169097),(1191,4706014259679983407852216439144582),(1197,279807093712985176152765308945),(1200,633883637721715641268445642897),(1202,1261055726500126728),(1203,193520556818509),(1204,1787965337157812228),(1206,1116972980930379896),(1207,9150553421901131186296),(1208,212945636025492529259076435972),(1210,262470492037476332793191841836),(1212,77380144848943670346965168),(1216,17614238560735380151456110419145769004),(1217,1035908187637710935),(1230,71335183677961894102368397),(1232,4462669911486872350414054800662668),(1237,8053768216),(1245,7932987261437885997188),(1249,136903559659544),(1251,6247616059698279057990599152410644),(1253,257515709381291290243394338824),(1258,626473226892776309469433274421),(1259,2892073),(1260,2213847999418284015624),(1261,3579091739243838603272),(1262,16710811672),(1263,8560118009301034123397),(1264,1035942826683719814),(1268,3416445),(1269,3121505),(1270,1884281),(1271,563009333559541852),(1272,563005485268844621),(1273,61151911480016112704235382378603331625),(1274,1071984270166614182),(1275,544759509646406076895413289100),(1277,981885336094474395),(1278,869299742987010207),(1280,626472622134718654160500687036),(1281,864795044384989340),(1282,1157562001888608320),(1285,8560329705974398263431),(1287,1157494381789249600),(1288,8560329705973257527465),(1289,176478126587984),(1290,9334921801041160978591),(1291,990907379897245829),(1292,61151627840759840220177423281523654704),(1293,9445872508951536042172),(1295,963883583378350217),(1297,103366442524819),(1298,896315842521899142),(1299,9445872513898734166197),(1300,16643981367),(1301,855785096552300691),(1302,89464348029142593159110664),(1304,77380587498732848208527522),(1305,99136086640987943144554504),(1306,3416373),(1309,8781695141206178586793),(1310,4685909879623765975069),(1311,1062975421308903557),(1312,136354877923448),(1313,100617461989529),(1314,9335052421375286984858),(1315,1040435979809628329),(1317,101166009729078),(1318,15089914069593136472110),(1319,563003283292266516),(1320,563003283292266521),(1321,563003283292323869),(1322,89464347903039054343864345),(1323,176475643224084),(1324,14362001463),(1325,680076532638752788),(1326,563000535318773820),(1328,633883637574137181230851162269),(1329,1017933926403367090),(1330,124259512311986),(1331,10201260056),(1332,1441221704109391903),(1333,3449161),(1334,15089733919008555704326),(1335,4612194980717128302684),(1336,31435650401713008532832264),(1337,34154847921514998585786385),(1339,9187519006130528878756),(1340,3449129),(1341,31435650392705809278074888),(1342,115461875015701),(1343,16711483432),(1344,136899399245848),(1346,235851754487888),(1347,4612172460519766851664),(1348,229256563753020),(1350,563003285909930044),(1351,76171182117838041390874757),(1352,1121496924677243028),(1353,15385147569556574478372),(1354,1139531116677685405),(1355,8560329682882506645654),(1356,77380587593326032367927453),(1357,828761849184362517),(1358,1035941177416278159),(1359,815233455163998334),(1360,75566055071195379098968221),(1361,1017933926738911415),(1362,633898145016036472503902929055),(1364,106397573658627413568462856),(1365,99135754491495030840434713),(1366,13134536684180303421481),(1367,1711436585461653564),(1368,292768064666509332),(1369,1585329197751697481),(1370,563003286044246076),(1372,1010265462141191375150966882370),(1373,15089828501747556081668),(1374,517249969098023311461261407400700556984364),(1375,968389381894357087),(1377,14905541226988472623148),(1378,8523251547150365376687),(1379,4686035998006323879967),(1381,66498188942734347585355909),(1382,16107044951),(1383,117660630114368),(1384,238045945298952),(1385,229252201357332),(1386,194067829268500),(1387,846777897163235461),(1388,77378373727307818400473245),(1389,123616834497173789994262572),(1390,1080973870188404841),(1392,1585329197751713809),(1393,1044961022799651021),(1394,57430876234641815261855886),(1395,5192866369290580309388714533339304),(1396,75868175800576053846638739),(1397,8560320698771720708229),(1398,8560329705973257527431),(1401,1261030437330010129),(1404,1711436584052170821),(1405,1085494519158849702),(1406,123314603042287727034376258),(1407,3579091732649453518896),(1408,15435874391),(1409,8523224525002509566087),(1410,59847953106111429574983815),(1412,99136086609449551411879961),(1413,66497856896837421320347788),(1414,1387177408666705956),(1415,1139540462862303411),(1416,99136086640987943144570948),(1418,14610298723676822274079),(1419,76471347307691621823561876),(1420,14610298737421724516418),(1422,828761849185280148),(1423,34156213174255431157792848),(1424,1085497268072390852),(1425,1157562001888608368),(1426,1139516821281816738),(1427,8892199938873414262946),(1428,7084378487253365866644),(1430,7010591510957521100935),(1431,6494006103054195196039),(1433,1121499673590669476),(1434,111225344855152482161532969),(1435,3579082725447514095624),(1436,1085493419445690537),(1437,14905446628856040955950),(1439,101167217795220),(1440,3449113),(1441,1157564208629350464),(1442,2398355979149095649300),(1443,869299743725289634),(1444,9187442420738211446838),(1445,8855464055267173736489),(1446,1040432131384615062),(1447,8892375604550803497161),(1448,2292152471877090238220027570757657),(1449,16711139383),(1450,154484940767252),(1451,1884247),(1453,74962182484208473156288614),(1454,1044961022799282309),(1456,31435650401709160040374280),(1457,2031703),(1458,1022421581367271574),(1459,16643981415),(1460,8523251547150365376681),(1461,1585320401323122719),(1462,633883637795502612615481524381),(1463,40047699364997350205752611991805223045),(1464,1441214007528095785),(1465,2576128492272046993798201755557932),(1467,7932901679850289528979),(1468,8855482117502895767718),(1469,9150454357554480742416),(1471,6789226077373598974100),(1473,7932969247590541836447),(1477,8892375605650314879142),(1481,106394622611933831067607132),(1482,869298094457921700),(1483,77380587539282836839481501),(1485,58337681405931764137042065),(1487,75264155630643656852258966),(1488,12214804534),(1489,1491065),(1492,14429438024),(1495,60150848751903525773131908),(1496,9150566957442246238328),(1497,2150098845719631791801134055735300),(1498,6789226075724599992467),(1499,66499000473372251483439244),(1500,1044936280432255139),(1502,14362288214),(1503,4888635188480499354405059534512278),(1504,136353871233096),(1506,1261048029516038161),(1512,8818584112559025389730),(1514,136351656697976),(1515,9150666049822886010953),(1516,1153060608063275196),(1517,70124818818631641123307656),(1518,58337460022481582682325154),(1521,71335183677961894102442152),(1524,1139516820879220900),(1525,626473528865958842727098843298),(1526,549700692145365843807275499662),(1527,29319919473868719998050324),(1529,1004404982089474194),(1530,128452537784660947901095977),(1531,1130507972356915350),(1535,3726481016211246317576),(1536,3726571094801937276948),(1537,15033172055),(1538,15100526712),(1543,12214526006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2732400 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ff411b8453157d 0x27b43d382f70402 0x7b448e42019746 0x248410383450402) (w 0x13f40ec88f3169a 0x642100cba313da 0xba450885490bf2 0xd145a383330d1a)) (q (w 0xd40f68921040e 0x80429080b503e2 0x23cc5d189ed0426 0x14ac44584fd03b2) (w 0x14944d385271312 0x940f581f303fe 0x248c55a4025810a 0x35406d818c8323))) (q (q (w 0x214012814e83d7 0x216249842c804b 0x1f920a7c59314ed 0x1a7448b41f38afa) (w 0x80627a846e83ff 0x692103c1090225 0x8262908a970c36 0xe6a083c007020d)) (q (w 0x103a11bcaf309de 0x14a40ff4281964e 0x25820ffc91f1242 0x1ae210fca61043e) (w 0xaf622486910a8a 0x67e1688b25033d 0x2c82168c2f901c5 0x163a169c7e50c66)))) (q (q (q (w 0x17c4b44301911e 0x12cc2c7430f80c6 0x4c40e081b68693 0x17408b8aaa86b3) (w 0x19bc36b405d80d6 0xf4c36f41178db2 0x1b9c0cf436d8af2 0xe6e3498920833f)) (q (w 0x1eb21dac5790b19 0x17b418843df8902 0x119401f84468623 0x6fc15d403f88ba) (w 0x15d426d85888577 0x7fe1cd81fe87df 0xe6e17b812b066d 0x25d21cbc6e7072d))) (q (q (w 0x5845bb43ff8ada 0x106e2ac8aa082c3 0x2eda083c00f020d 0xa7445b44338ab2) (w 0x111605380c68887 0xb3c16d88bf1615 0x116e21d82e8859f 0x198210ec4db0439)) (q (w 0x9f4150445d855a 0x2154548427d86d6 0x7c4109833f0bfa 0xb6c1f28ae48543) (w 0x17ac35442db837e 0x11f65b18bbc87cb 0x245c43e80ed1139 0x10e404784ae8927))))) (q (q (q (q (w 0x42c0888bb2811f 0xff40a282b7092b 0x239c42087b70e96 0x25a2259c5eb07ca) (w 0x1c02263c10b0222 0x2bb21e2c3cf078a 0x141c531444d889a 0xc6c197870a8993)) (q (w 0xab419d431b85de 0x1152197c21910b6 0x186c0958017169e 0x171c2e2833b099a) (w 0x1a441b886b7001e 0x9942c982ef0a02 0x99407c831a84cb 0x1404348844906de))) (q (q (w 0xc7a132c2ef0b26 0x7dc2d8828901f2 0xbbc2c9821904d6 0x117218dc265002a) (w 0x9ac18a85b10c6a 0x354197833b066e 0x1334132801505de 0x164c18d85c50b8e)) (q (w 0x16c4144831e862b 0x1acc00b436f83ee 0x10ac233442f885e 0x37c22a8691085e) (w 0xdbc135832f0256 0x171c2e284cd062a 0x3c00a82650636 0x232a06fc2ef0b26)))) (q (q (q (w 0x99600e88e90862 0x13fc3f281690025 0x15419d83710d22 0x9ac17785c108aa) (w 0x9942c9819d0ac6 0x79440641698cb2 0x10720f2c21b03f2 0x79218ac5b316ba)) (q (w 0x86c18a866f0ede 0x164c06f81690b8e 0xc5423d85af04ca 0x164c0b485c70436) (w 0xc520b4c26501be 0x170c10d841f03f2 0x99406f85930b8a 0xc6e0d3880083cb))) (q (q (w 0x186a1b7c31503f2 0x86c2e38055065e 0x37c177859306de 0x2032197c1e504ca) (w 0x10d444180250d3a 0x7941978169089a 0x149c0b4c0df0b26 0x19bc3b7837a83cb)) (q (w 0x12342d785c3064a 0x7e423d841f0906 0x164c06f831506de 0x17ac39783e4862b) (w 0x9a43d5432580d6 0x1dbc43688ed064a 0x19c421f84250a56 0x235c2d985c50cde)))))) (q (q (q (q (q (w 0x744748915017a 0xc5400581d103a6 0x7942c9816901be 0x37e2298aec817b) (w 0x2f62c98169017a 0x1ae200ec01d11d1 0x5a624283710c7a 0x4d20c0c18116e1)) (q (w 0xccc02b833707d2 0x2eba02bc2ef067a 0xbbc07d8341176a 0x265c192897681f7) (w 0x107a0e8c90110fa 0xfb419d8055024e 0x74e17781f903ee 0x17b42f786971391))) (q (q (w 0xf9c38741e5817a 0xcf402b8a230666 0x7944ca405785de 0x24ca0f2c0bd0bda) (w 0x7de05e85ef0d2e 0xa6c3238275058d 0x1f5c3af866903d2 0x1eec3e187c10c42)) (q (w 0x9c26e80850b6a 0x1e5c52a809d03b2 0x1edc3ba87d1105a 0x1aa4420883f107a) (w 0x25dc0e882bf084a 0x240443e8991132e 0x164c2dc859703ee 0x17bc2f885cd05fa)))) (q (q (q (w 0x16f407d843f0be6 0x79405e85ed003a 0x4013820a810b 0x1de43b187bb085a) (w 0x240c4a940018efa 0x3ec2f78057010a 0x2f42f6801d0b7a 0x14f4255800c804f)) (q (w 0x59202bc45b147e 0x14542da855f03a6 0xdf42a2843702d2 0x4ac3fa84210676) (w 0x28943488057083e 0x9c229844f09fa 0x7417785930b7a 0x1ae2013c0bd0bda))) (q (q (w 0x13f421b85150aba 0x158450040578a8a 0x5941dd863f0fbe 0x13442bf885f0d72) (w 0x15142928057002e 0x4ac3fa84210a46 0x9c05e85ef0bda 0x164c17784fd0d22)) (q (w 0x216196880080af 0xc7c36584ab0f11 0x3ee22d81f9147e 0xcec0b2c4d108b9) (w 0x4cc10d85230b96 0x3ee08280fa82d3 0x3ec04280f900ad 0x164c27e869102d2))))) (q (q (q (q (w 0x9c05e85ed05de 0x1ae42448660804f 0x2163a2897680af 0x24ca07dc6931115) (w 0x2f42f7802708fa 0x2f60998b02804f 0x26620b4c7e50b5d 0x190413b41d18d2e)) (q (w 0x285c54f851483a7 0x152c4c041e59242 0x7a64b3858b0b1a 0x5820fbc6a708f9) (w 0x13fc20d416185f2 0x9a637387d883f3 0x47213ac3e906b1 0x2cfc5bf411d8c2e))) (q (q (w 0xb1e373838284ef 0xb3a153c441054d 0x178c14742cf838a 0xbe603584b2851f) (w 0xc565a3834516d1 0x1ef218fc61507c1 0xcfc1d1432d85ee 0x3418d41cd839a)) (q (w 0xd6619e8bdc865f 0x1dea1b7c0910325 0x2ce41354371861e 0xdf6099833a86f7) (w 0xdee34682f506f5 0x28b21c1c3a70e71 0x115415443a38bc6 0x84c20488ba8553)))) (q (q (q (w 0x10241048a1e87c3 0x28443ee8bdb099a 0xd2c34682f513ea 0x7444e744098426) (w 0xcda0e8c5310a56 0x84c46c441b85de 0x10ae03589da8843 0x15a423f8afd062d)) (q (w 0x1d8218bcab90ade 0x8940a7442f8882 0x295410281d9105e 0x1ac5358a790466) (w 0x8ce1c7887e844b 0x20aa1c7c3cd07f1 0x1c0c324878d044a 0x8962f482bf09d2))) (q (q (w 0x2a721e6c0910915 0x1c3c0ff4431899e 0xeb61d681fe886b 0x6e2226c49b15f1) (w 0x156411d44678ae6 0x11f61f588be8477 0x120e27a8637095d 0x9e40b880210111)) (q (w 0x84c2cc83328043 0x40407b831a8113 0x122e3388be284f3 0xc12246c52912ed) (w 0xcf40ff44ab8702 0x4cc095831a867b 0xa061408ae6895f 0x12e02580490671))))))) (q (q (q (q (q (q (w 0xe820aac15503fd 0x15141ba85150342 0x22220d0c1950d0e 0x945ca41d183a2) (w 0xe8629686f286eb 0x53a259c6eb0cc1 0x7ec2f78593094e 0x129e02a81ba829f)) (q (w 0x227a26ec5291255 0xc3227bc3b71676 0x13fe4e9830d8a52 0x19d45dc837b07c1) (w 0x17bc0ce834b0c0e 0x206c314437b8b26 0x11ec1e085018436 0x9c0ff82f70236))) (q (q (w 0x143c446450783b2 0x49c06d89230942 0x46a06dc12b01aa 0x107406d83350782) (w 0x945638507096e 0x1f8c4ce803703b2 0x19bc35685af0b62 0x17bc2c9859506f6)) (q (w 0x1c3208dc02703fe 0x954289850b15d2 0x11ec2518ac701b6 0x1a0c3f1899d004a) (w 0x122c0ff86590b62 0x164c2ca802706f6 0x132400b40db8bde 0x18d4319826b10a6)))) (q (q (q (w 0x165432c819d01b6 0x227206dc5ef0b26 0x267401281950d3a 0x96431085b10fc6) (w 0x1f94362854504b6 0xf04289850f0a16 0x37c31480550676 0xe2432c80db0436)) (q (w 0x17bc2c9859506f6 0x36e08d802703fe 0x18d40068a6504d5 0x36c30e80dd03c2) (w 0x16541bd8659033a 0x36e01385ef0b26 0x30444e81bf1171 0x14434e8ac714a6))) (q (q (w 0x128c27d80df097e 0x267423d81d9004a 0x16bc2d8846b0d06 0xca4135882f0c6a) (w 0x1c1c06d82f705ea 0x19640ce85850236 0x164c2ca837b0916 0x36e01381ff0bde)) (q (w 0x17bc06d852904c9 0x3762988a6681b7 0x240206dc0db09fd 0x1b34494411b844a) (w 0x164c02b870c8257 0x9c0a7826104be 0xc6c30d862880af 0x4ac0a7825f00ae))))) (q (q (q (q (w 0x17bc2c98595004e 0x53e294852f01b6 0x164c24085290551 0x53c00380db0bde) (w 0x36c2f78593151e 0x4aa06dc52f029e 0xd2c10987eb0412 0x25da0a7c5ef0b26)) (q (w 0x21f44ca814f0236 0x14a401380db0b3a 0x20c445885310a5e 0x2b3a06dc8b101b6) (w 0x36c4ab811b8a52 0x53e458837301b7 0x18a45478057090d 0x164c259861b0902))) (q (q (w 0x1c1c372801d0bde 0x140422a4057868e 0x86432f82ad105e 0xd1c294852f00ae) (w 0x17bc204808880af 0x36c02b8347003a 0x17bc2c98595029e 0x167437940579162)) (q (w 0x300c4c540899316 0x53e29680db8a52 0x1484095405780ae 0xccc19c868d1422) (w 0x4ae2fe82130696 0x26544bb85db0c89 0x2242ce898d128a 0x9ec32140898de6)))) (q (q (q (w 0x22458b83190a22 0x14b4157801d0de6 0xd2c00e840104fa 0x19241e0861f0426) (w 0x1a34342845d0902 0x4ac156861b1422 0x14a42fe80570a5e 0xa0c20180c68113)) (q (w 0xdac17840c78ffe 0x354063826b0406 0x12403f85fb024e 0x2244ef8247049a) (w 0x1430f8213003a 0x1a343d3845d09aa 0x4ac156861b1422 0xd2c2fe80570a5e))) (q (q (w 0xbb401880748113 0x48c210824d0bf6 0x242409081490296 0x1a343d3808900e2) (w 0x186c00284d51422 0xd2c00e82ad08ba 0x14bc09585fd0426 0xc406182ec800b)) (q (w 0x52c5d78421049a 0x1c448481210292 0x2d12018c213003a 0x1bcc2ce887d0926) (w 0x4ac1e080718a5a 0x187c00e8401055e 0x1d610985fd0a5e 0x1d44a2859d0741)))))) (q (q (q (q (q (w 0x1e9405f80bb03d6 0x1ffc06a87cd0406 0x424423813505da 0x84c2fe861f0802) (w 0x14bc095801d04fa 0x3b427689ca80eb 0x252444b885d0bb6 0x1c443a89511286)) (q (w 0xa458e818d03fe 0x2ebc02d802b00ee 0x6bc0d6879507da 0x100413e8075024e) (w 0x187c109801d055e 0xc4084843f0782 0x148422a84c3099e 0xd2c297812b00aa))) (q (q (w 0xee41d040298bfa 0x1bca038c34b0136 0x1c42c881c90772 0x49c06383150406) (w 0x277c123894f083e 0xd2c00e80310052 0x1204095861f0426 0x148422a84cf0986)) (q (w 0xa602a852f0bfa 0xa2018c5db0165 0x1451d81a513ea 0x17f402b834b0426) (w 0x21cc1c881a6800b 0x1c61c484f08053 0x3bc0ea87cb1465 0x1d62ed80630852)))) (q (q (q (w 0x1426e8005181d 0x22614c8250800b 0x1d1c4158a6b00b9 0x13a4119828f166a) (w 0x1ac31185dd0006 0x11c584405d85fa 0x1db43e582670eca 0x11e0ef806b0bba)) (q (w 0x20b4410869d13e5 0x163422088090efa 0x26e03584e914e2 0x2ee1a6834710e9) (w 0x4b43ff83bf0361 0xbbc1a1862f1606 0x30e1f38ac4817f 0x2652063c3890d85))) (q (q (w 0x602090cacd0a52 0x2d44405858d0a32 0x26343da84e900d6 0x1c841c48b7112f6) (w 0x1464404858c826b 0x1ac5a8828f0626 0x26644c381df09d2 0x4d609a82bf1362)) (q (w 0x19b41bb86870ee1 0x20cc2b08b710a2a 0x39424987b3084a 0x5d414783a510c6) (w 0x1d544c684e900d6 0xafc09a859d12ee 0x464023413583fe 0x11e46986230702))))) (q (q (q (q (w 0x250c5a4807912aa 0x16e409a8949129a 0xd1c1a68121000a 0x2254458834303fe) (w 0x1674444411980ae 0x220405d887d0e42 0xd3409080570232 0x2ee458834303fe)) (q (w 0x1f2a08cc42f084d 0x4f20a4c3891282 0x52408c810f01d2 0x1d41c484e90bb6) (w 0xc5a087c0710a96 0x203c360866d15b6 0x1d1c3a589e9105a 0xa9c58c413d8e86))) (q (q (w 0x4ee074813b061e 0x50455d8ad5062d 0x78a0a4c0750712 0x5243a1813d146a) (w 0x18942a5810f0276 0x24341c4862300e2 0x24042ed84e900f2 0x241443788f911fe)) (q (w 0x15c05d890711f6 0xd1c1a68121000a 0x14bc458834303fe 0x284c53440718a52) (w 0xc0ff40bb8af2 0x1f24061870e821f 0x454233413b85de 0x203c5548000827b)))) (q (q (q (w 0x1d2c2b486f90f9e 0x44c0dc82a70e8e 0x258c2dc806b05d6 0x263409084e91352) (w 0x1e5a000c0570a52 0x21945a58ae113ae 0xe7445083af0e32 0x9844d982050ae2)) (q (w 0x4084891d0672 0x26c409e88bd07d2 0x26344bd807909d2 0x1c4458801d1292) (w 0xbf42948139026a 0x15c0028121112a 0x1e0c41482528003 0x13a40ef85b9008e))) (q (q (w 0x1bfc10f40478242 0x15a411b811390d2 0x3bc4e0806b0232 0x3b445481c101d2) (w 0x13a409e88c312aa 0x1d2c57981128233 0x22a40e081190fa6 0x4f4461895501da)) (q (w 0x2d540a1411389d2 0x1e420c81130233 0x13a40ef813905fa 0x77c08c411380d6) (w 0x12b40d0411980d6 0x158439b87350486 0x39424981438766 0x25144cc86e50232)))))))) (q (q (q (q (q (q (q (w 0x22c400e86a70226 0x4d4000804700e2 0x48417e85290272 0x44e02b8895000a) (w 0x266424986e50285 0x1dca08cc0e5128a 0x274c1178571150a 0x24741f481c1075e)) (q (w 0x4f44aa88a91186 0x74076811900f2 0x1ac09c889505fa 0x1be413341198212) (w 0xce442282050f26 0x4f44aa88c307d2 0x1ac09c82fd00f2 0xabc50c40798212))) (q (q (w 0xfa4394840f0d12 0x203c41983b51172 0x1b941d8899b15a2 0x1e44a28999123a) (w 0x7408981090232 0x13a40ef80711162 0x4d4000804700d6 0x48417e85290272)) (q (w 0x21402b8895000a 0x3744e140018a52 0x1e61f48b2c808f 0x14bc2948001008d) (w 0x16344f58aae8003 0x29fa023c4e90996 0x224a000c0050002 0x24341198047026e)))) (q (q (q (w 0x2414297823f11fe 0x23fa023c2ef1202 0x22bc48884e90a5e 0x14e4072805307d2) (w 0x21bc02388f90276 0xbbc00e89010a62 0x1c3c34e8374808f 0x26a029c2ef0186)) (q (w 0x15c44f789f10a96 0x25344ab89550c46 0x21649f89431292 0x13a45f78a9b11d5) (w 0x25cc02e89d28137 0x1d1404d85711366 0x742dc8053010a 0x14bc11f889505de))) (q (q (w 0x20245fa887480bb 0x188c2b8858d00a6 0x22040e8888b09d2 0x225400e805d10f6) (w 0x11c298852f047e 0x1a9c00189aa803b 0x40ff8047003a 0x1402b80710a52)) (q (w 0x14b406d81211162 0x171433a83e08003 0x3545d740038426 0x19d413e8a3b0f9a) (w 0x165a68a4705de 0x10aa00ec9131161 0x2aa414c40478af2 0xe3427b83b703d2))))) (q (q (q (q (w 0x16744bb405380d6 0x1d2c16f405d930e 0x167c45c8813177e 0x1b4c1bb86210142) (w 0x97c0ce8beb17b2 0x22742b0848f1532 0x21f42f1806b0cee 0x26343aa899b1692)) (q (w 0x53c02b859d1202 0x742fa876f03fe 0x22c4000857b069a 0x1dbc02e830d00e3) (w 0x14a41a685f51196 0x274c45880010af6 0x14a4465805d00e2 0x15ec1a685f50ede))) (q (q (w 0x17629788b10002 0x1c61c488790e85 0x99c042c1870df5 0x97204dc06b0bc6) (w 0xff40298293092a 0x202c3d98b0d0faa 0x1dcc37c8a350fa2 0x1c4175809b0eda)) (q (w 0xe344ec80e901de 0x14bc4bb85e300d6 0x25743aa8b490712 0x15c2dc8901131a) (w 0x1742bd801d029e 0x17d4458876f03fe 0x2774294832b0002 0x15ec1a68a6701ab)))) (q (q (q (w 0x35206dc0011162 0x28d458640dd8d3a 0xa4c12e876d0227 0x8ac3ea83fd0136) (w 0x178c038838d0e4a 0x139c297898900d6 0x26cc4b989c503be 0x7402b85b9121e)) (q (w 0x1dbc0ff838901aa 0x3744ab805d0bea 0x22c4000857b068e 0x1c417540dd81b6) (w 0x243c4d9852f1312 0x22c43b781ff00ae 0x35408a805d003a 0x42fa80db01ba))) (q (q (w 0x42bd834712ae 0x7606a869d1162 0x17632c844f0b91 0x2ca429c8473108d) (w 0x356177810308ea 0x400e86eb0235 0x2f4211800281b7 0x42fa82ef0542)) (q (w 0xd2c109839b003a 0x125c04d40039162 0x77c3a1876d0f96 0x202c3d9805281bb) (w 0x26c3b986f90fa2 0x2044586873b00e2 0x3a407780dd146a 0x1ac2f181df13b2)))))) (q (q (q (q (q (w 0x21f4480810f0712 0x15c2dc8529131a 0x123419580db029e 0x1ec0e6871080a7) (w 0x93402485fb01f2 0x2d3400188db000a 0x7fc17782a1148e 0x1bac370814f0bea)) (q (w 0x84c1a58001003a 0x2dbc2fd40039162 0x22e4093812d0256 0x42fa88db173e) (w 0x14a445882130696 0x36c0a78003158e 0xc29880528007 0xc29489988007))) (q (q (w 0x1a74000801d0dc2 0x14340f240038a5e 0x2a4405f85130a22 0x22c402b82fd01aa) (w 0x1ab447986eb0dc2 0x14a401282210a62 0x16000801d0006 0xac406e811304b9)) (q (w 0x1f541fe822b12ca 0x139c3928071071a 0x140ff838903be 0x26244cd806b0bc6) (w 0x27142dc852f0a52 0x15c4d986651646 0xc4ab85311116 0x16000801d0dd6)))) (q (q (q (w 0x1241f6884700fd 0xb3409582d905ca 0x14bc29482470f4a 0x1ab42fa88f3004a) (w 0x1448782130a62 0x22c4000801d0006 0xe14486188003 0xeaa002cb530001)) (q (w 0x760ff810306a2 0x2029c2c315fd 0x16fc55e40018d3e 0x1c65f9819280af) (w 0x7fa000c0010009 0x14d41e4400581fa 0x4c197407b8b1a 0x19343cc407f802e))) (q (q (w 0x162a04dc29d1632 0x19443cc40a38146 0x155c2ae807e817f 0x36e1a981fe81ab) (w 0x376281857d02c5 0x238207ec4f3058d 0x44e2ab8103890a 0x4560e282e70f39)) (q (w 0x466080843905d1 0x243a08dc3f703fd 0x48653f890b0d26 0x4ae20a87a30821) (w 0x116c21c843304ad 0x6fc067808b05d2 0x4d617981fe819f 0x9ba09bc6e70e11))))) (q (q (q (q (w 0x1394232413b81da 0xc640ff413d889a 0x52618e81fe8287 0x7fa0a5c3a903fd) (w 0x3e40ff414f8642 0x41608281fe81f3 0x7fa0b1c34f03fd 0xcfc0ff417583e2)) (q (w 0x6361a081fe8303 0xef20cac2ef03fd 0xbf41af419d85fa 0x6b617e835a834f) (w 0x80a0d7c2fd03f5 0xbf40fe41b185fa 0x73659981fe8393 0x7fa0e8ca9103fd))) (q (q (w 0x2fa40ff41d595ae 0x78e5ca81fe83c3 0x7fa0f2c62f03fd 0xbf450141eb944e) (w 0x7ee13b81fe83e3 0x246206cc2fd01b1 0xbf42ce41fd85fa 0x82651181fe8407)) (q (w 0xc7a013c02703fd 0x2ca40ff422585fa 0x41e17e81068457 0x7fa117c35903fd) (w 0x290c0ff42338836 0x8de14f8b6c83ff 0x20320edc1db0615 0xa92093c12d024e)))) (q (q (q (w 0x1ac0b3412d8002 0x8fe5a3840c82cf 0x265a129c29903d1 0x263c000825583ee) (w 0x285455242578d36 0x2772095c6e70256 0x26aa12cc9970272 0xe5456941398272)) (q (w 0x98629381f684bb 0x14bc13085271265 0x996159837e84c3 0x11da133c29b0239) (w 0x9ce1c483fd04e6 0x114213bc55f08d9 0x13840a9427b825e 0x71443941538d52))) (q (q (w 0x131a144c5610766 0x13a43cc40f181e2 0x178c5058120851f 0x1c1427b429b8b9a) (w 0x404067429f80c2 0x3fe07f858c819f 0x222c3498a81110d 0x7a410e83fe8543)) (q (w 0xa96022897083d3 0xf0c03188270885 0x1d2440581470282 0xaa60008498854f) (w 0x9662958bbd04b1 0xf2a127c24f0241 0x272415f84e91426 0x9665b18258855b))))))) (q (q (q (q (q (q (w 0x962157c69317a9 0x92c09042598a62 0xf1c15b87808497 0xedc52683f907fa) (w 0x2d1c06182808587 0x30e09b839708d2 0xa064e8828f1391 0xb362e985e5136d)) (q (w 0x256203fc44f00fd 0x44c142df8e62 0x3b400c851485db 0xd544b6401981ca) (w 0xbbe41a880d0a52 0x2962178c60b0241 0x1adc06e42f38d4a 0x49e098812681bb))) (q (q (w 0x452169c48105a5 0x178c148411589ea 0x87e0e2821e8523 0x432117c195045d) (w 0x40da410d90b2 0x39e30a80e6836b 0x14a014c1bf0051 0x6840cb405389de)) (q (w 0xbf630481208343 0x48216ac2d50241 0xb6409042d785ae 0x7b60f6812085b3) (w 0x482164c2c90241 0xb8c09042e185c2 0xc36302812085c7 0x482187c5f30241)))) (q (q (q (w 0x17fc09043138bf2 0xc5e1ab8120862b 0x48218cc3450241 0xb94090416382c6) (w 0xb2e165812085cb 0x48203bc0770241 0x5d4090406d80da 0x6060c0812082eb)) (q (w 0x48211ec23d0241 0x83c090420d841a 0x85610a8120841f 0x482109c2130241) (w 0x7d409041ef83de 0x1f603e812083eb 0x48211cc2390241 0x84409042418482))) (q (q (w 0x36e06d81208423 0x482123c2470241 0x9340904245848a 0x4861248120849b) (w 0x7220d7c221035d 0x88404141c98442 0x92611086128107 0x69a040c2210101)) (q (w 0x8840d641a78442 0x8862a58b6a835b 0x16bc2d98285035d 0xc76171824c835f) (w 0xc2a18fc2130b8d 0x73a185ca8914fa 0x73e4f4830b03b2 0xe8c58680430345))))) (q (q (q (q (w 0x1ac0ef87150522 0x84c18c83388087 0x9c417d41a387d2 0x22fa11ac2350462) (w 0x292c19c840d041a 0xc8c18c813107d2 0xbf418b86b084e3 0xbb44b642fb8dd6)) (q (w 0x482131c96d04c6 0xb94176c2130626 0xb640f7812085fb 0x9041cd82ee8617) (w 0x18d42d04241805a 0xc7618c831c862f 0x92c19981ed168d 0x2ac02c43218632))) (q (q (w 0xb5c03b80ca8157 0xc3433e4329811a 0x1acc1d9855a8657 0xcfe5a18a1a865f) (w 0x273a05cc1710171 0x5c62f185611526 0x273c121869f141d 0x2e4453817106d2)) (q (w 0x1cac419884501ca 0x1dcc3ba8377146a 0xb041d188ef0eda 0x165c27580690cca) (w 0x462034c5e303be 0x16da05cc48101a2 0x210a068c633086e 0x2d1c18c845500aa)))) (q (q (q (w 0x251c3f64055863e 0x11120b8c98510ce 0x8c0f342c1859e 0x79e0fa82468047) (w 0xce2167c1ed0489 0xc1a1a0c2110266 0x47c177430781d2 0x574168411f8246)) (q (w 0x164c0fa8b5c8247 0xbd4190415d861e 0xb5416481b104d6 0xc54109824d0496) (w 0x6360c681fa8363 0x93610983130499 0x692168c7bf0859 0x1b40b743158426))) (q (q (w 0xccc13e824682df 0xd0e26189788643 0xd0c27982ab0a45 0x10d4106822e8557) (w 0xcc0d0414b8296 0x8be26285228067 0xd16189820f1715 0x5c009800d05dd)) (q (w 0x4e0258244801b 0x16c200bc1ef062d 0x93a025c63f03de 0x25fa13fc27f050a) (w 0x4cc1194317864e 0x912119c1810422 0x2e6a13ec33104fa 0x129427c432785c2)))))) (q (q (q (q (q (w 0x24406580e1051a 0x1b40978b048197 0x8a10ac453042a 0x1d741818305155e) (w 0xe2413988e7162a 0x210438987b70bca 0x8e3f9883713d2 0x118a0f4c35d03d1)) (q (w 0x1d2c175821d06ba 0x20fc40582211082 0x886420806b0d8e 0xc6a181c0670f0d) (w 0x5ba182c06d00ee 0x33c00682ef0126 0xbba1a3c1bf0637 0x2e00a800b0022))) (q (q (w 0x4621884a708ad 0xbbc21280f705d1 0x148c21f84531622 0xd2200ac4fd095e) (w 0x1aa441f880b00f6 0xca40d480c480f7 0xd26080845a8353 0xbe21a5c3070085)) (q (w 0x1f9417442f980c2 0x12bc51582ee869b 0x1d6407784c6869f 0xf143c282c5178a) (w 0x27a41fe8273162a 0x20dc1e787b70e96 0xe2435488e71082 0xb161f4834084e7)))) (q (q (q (w 0x2c921a8c7c5007d 0x15fc5f64353841a 0x4c427980af079a 0x11fa057c00b037e) (w 0xb0e2b584e30586 0xace32782b30b01 0xa3e2ba864d051d 0x9be3db871304dd)) (q (w 0xd5600586f5172d 0x1a1432e8ae30019 0x148a1abc6830cf6 0x2a42278947040e) (w 0x261454a840b1122 0x4c41368bbe840f 0x2841fc88c11586 0x2fa1acc00b137a))) (q (q (w 0xd641c28a4d1586 0x26dc18980bf8426 0x163440787b70d36 0x15d426d87fb0fce) (w 0x25ac4de83c90aaa 0xb94057834686b3 0x13ac0a843478452 0x5464c28867128e)) (q (w 0x1ad432d83f117ed 0x2e44ea867d1092 0x174448863709ea 0x1a6c4db83130426) (w 0xb941a388c10142 0x2744299856b02a2 0xd6e295888707e6 0xde408ec2970239))))) (q (q (q (q (w 0x28405d8799070a 0xd7e460857907a6 0x138c5b389b7040e 0xd6423884910936) (w 0x2614514893906b6 0x221c27e816b0d76 0x15244e886650a56 0x1a6c05f89b686b3)) (q (w 0x1f9c2c6880f0f6e 0x24e42ba84db0ff6 0x26f434f83c90aaa 0x2a541af40bf92d6) (w 0x26dc109805d1122 0x138c514893916ce 0x274433284710922 0x149c1ac85cd130a))) (q (q (w 0x2fac3ff8bf686b7 0xfcc0cc80a113aa 0xe0a1afc00b13a2 0xbbc12f829b0d0a) (w 0xd7c4608229177e 0x2e41698849135e 0x84c02e88910c6e 0x1a7c49c8b67136e)) (q (w 0x17341ad80bf0a66 0x2744293898506b2 0x2fe005816b0d76 0x28453583511675) (w 0xa0446088070c9e 0x145c2b3840b12ce 0x12444e484e9137a 0x1f14535803e8503)))) (q (q (q (w 0x2841da80a5100e 0x1cf2052c4e90af2 0x230454a807f80fe 0x124424d8281014a) (w 0x5ac28b828f0792 0x261427e896b137a 0x1aec4e48a410b72 0x15d410a8150814b)) (q (w 0x124405c83c905de 0x26f40b586bb0a92 0x2e6295888712d6 0x8a405c840b00fd) (w 0x2941e988c1152a 0x13f45208a291272 0x160a03fc9d1017e 0x1b400a805909a6))) (q (q (w 0x4040998453042a 0x84c21282e904f2 0x1a7c3e28939007e 0x26dc3db8a6b04a2) (w 0x54434d880f100e 0x11e4299856b0b1a 0x145c4c284e900fe 0x221c4de85850a92)) (q (w 0x274405f89c90a56 0x57c28e8a44807f 0x114c13c8263069a 0xd5410785c7089e) (w 0x2f5c166815d0b26 0x149c4c2803f0b9a 0x152427e80bf1392 0xfe294858507e6))))))))) (q (q (q (q (q (q (q (q (w 0x1661c782a70f69 0xcd4106823d0f51 0x1c3455883c117ee 0x45a03fc2f707ea) (w 0xcac342866303e2 0x2c12052c30d02d2 0x1fa05cc06d0422 0x229c1c383f3014a)) (q (w 0x84c203871c80ff 0x2e417782f700fe 0x18dc27a82e5011e 0x15fc28e851f02a2) (w 0x23042b3840b0afa 0x3b402c8939147a 0x27444c285171356 0x229c4de896b070e))) (q (q (w 0x9ac106833a80ff 0x6f413689fb0892 0xfd455883c11586 0x24e409880ed070e) (w 0x12244538a3d1182 0x26f44b584b10f36 0x72c5f640a58016 0x2e600582e505b2)) (q (w 0x133405286310655 0x1cf4218845713c2 0x229c51e88c11272 0xf040e58010814b) (w 0x10f42548ab1018a 0xe1c2c283f30716 0x229c0768a3d1182 0x67436c40bf8862)))) (q (q (q (w 0xd3418586b301ba 0xba405f830d0c62 0x41c13d8211009a 0x10c405c80a5000e) (w 0x24e439e81310b0a 0xfcc4c280ed00b2 0x13f44de896b070e 0x229c4e88a3d1182)) (q (w 0xbbc17b871c814b 0x2ac427a808f0782 0x2b0c558408f82a2 0x1dc0d440b98532) (w 0x2c3c1318673050e 0x1c7452282f713ea 0x23c1e0889103fa 0x18e405c81511562))) (q (q (w 0x113c5df826d05b2 0x29418982130ea2 0x24e403f81310e7a 0x26ac29580ed00b2) (w 0xe1c4b589bd0a2e 0x28f446083f309fa 0x2c4c288a713a2 0x1c4c3b3407f8a4e)) (q (w 0x1c7c0698086811f 0x9bc128814101d6 0x18c3db874b0eae 0x16341eb880f00be) (w 0x13a41c380ed14e6 0x21c52b8088810f 0x26ac29380ed130a 0xe1c4b589bd0a2e))))) (q (q (q (q (w 0x229c03f89c913a2 0xc7c346871c80ff 0x2ac44db83c10426 0xcd2043c5cd0b9e) (w 0x1a341f6871d0472 0x26bc068816903de 0x15f42bf8637010e 0x26142e6840b0a3a)) (q (w 0x21e00581310a4e 0x203c42b83d101fd 0x9b405c808f1562 0x21c0528213177e) (w 0x261402c89390262 0x26ac293852b01da 0xe1c4b589bd0a2e 0x28f446086650b9a))) (q (q (w 0x21e00588a713a2 0x25bc1f6821303f9 0x28f402c88c11272 0x164c02589d10dea) (w 0x26141668bd702ba 0x145c4d5852701da 0x25ac4de858507e6 0x27242e688a7070e)) (q (w 0x9844c2404b8016 0x21c0254089859a 0x229c2a8854d00fe 0xfe294803f0a92) (w 0xba2025c5171355 0x13d44a383d701ca 0x18ec34184d90946 0xba203fc5670816)))) (q (q (q (w 0x7b41768087805e 0x1fc3a882630202 0x8a40988bbf05b2 0x12c34f89390426) (w 0x230427e8a410626 0x149c03fc00b158e 0xfcc2a489d10de2 0x273c2a988a70b0a)) (q (w 0x46444840a5807e 0xe2405089d08173 0x219c10a8262817f 0x159c20580530232) (w 0x113c05c82ee80a7 0x14c39e875103f2 0x4c411484fd17ee 0xc3c2d840538426))) (q (q (w 0x188c4d7859303de 0xf041f6825b0c42 0x24e4520800b00a6 0x2fc46089d10d3e) (w 0x229c05289c90712 0xfc2a489cf0aa6 0xbd419a403f8a52 0x14e00583ed04d6)) (q (w 0x29618882d31121 0x98c38a845b135d 0x3a44b8803b030e 0x184175814701ca) (w 0x25ac28b8a791682 0xadc12940bf80d6 0x5e41fe84f7076e 0x8a405f87b1100e)))))) (q (q (q (q (q (w 0x2b1c34f88c11272 0x25ac4de838913a2 0x149c28b89ab130a 0x154c2a78529114e) (w 0x7ca062c549007e 0x5f405d40d18afe 0xf242aa84db0fce 0x2ec2f4811c81bb)) (q (w 0x126c27182230f32 0x170a07fc3d308e2 0x41e37a824917b2 0xf4c116826706c5) (w 0x1d6c020820a822f 0x1063b188570eea 0x4743bb836d0d3e 0x41c33281170562))) (q (q (w 0x16144d785e303be 0x1ac1f989b7137a 0xe141bb83d3130a 0x41e4e880a106f2) (w 0x172c5cb82191271 0x2942c986f5055a 0x26dc2c283f3020e 0x1344227800b130a)) (q (w 0x11e429985370b06 0xe141bc80ff01ba 0x26f42c281990142 0x27444db88a712d6) (w 0x152406289cf0ace 0x41e01f898500d6 0x13d4072846f02b1 0x5444ec81bf0126)))) (q (q (q (w 0x2944d785e303be 0x261403588eb1392 0x27220afc00b152a 0x394289866b0906) (w 0x5a60df809304ee 0x17a44d780a51391 0x5a40a841798bc6 0x102c0af837702f2)) (q (w 0x261408388c1152a 0x273c2b389b7114e 0x149c2a4803f018a 0xafc27480ba820f) (w 0x1a7c0ef80408177 0x4744d7877706da 0x272408b80a50562 0x14cc29b81790176))) (q (q (w 0xde407f80dd08f2 0x15e405083d3070a 0x25ac4de80c513a2 0x26dc293898500d6) (w 0xd843e94041807e 0x13a417484251556 0x1ac4e48279057e 0x57c1bb81688177)) (q (w 0x2ec0a880a9001a 0x13f43a88a9502f2 0x81a054c527130a 0x15d41e484910936) (w 0x2ec054856b0b0e 0x2a543a8817913a2 0x149c4c280411182 0xfc2a489b7020e))))) (q (q (q (q (w 0x273c27e896b137a 0xa7a020c8a7018a 0x102054c7b70e96 0x2dc44e4404196ce) (w 0x26bc3a486cf0f6a 0x276433b814703b2 0x3b41c3898500d6 0xfc020893b0a4e)) (q (w 0x14a402580c5139e 0xbbc01a80ca807f 0x64c0b78157060a 0xeec12f81bf02b2) (w 0x106005809105ae 0x14a401f85251345 0x7d45758120807f 0x37c5bc82630546))) (q (q (w 0x12e109830f0b26 0x4e205dc06d05dd 0x27a402140c58a2e 0x3bc07487750e26) (w 0xf5c0dc880f100a 0xd5a021c4eb096a 0x19aa06ec4bb0c62 0x268412140ff8af2)) (q (w 0x8da083c6db095a 0x2c1f481310382 0x4761c981da822f 0xc140c980d7032d) (w 0x2d1c0f780cb0122 0x2c0e282e1064e 0x113c10c877e8197 0x18f4448869b136e)))) (q (q (q (w 0x2f6439a832f172e 0x2c2a489530766 0x130c45282ea81af 0x204c340874b098a) (w 0x4862dc85d10c22 0x4844db848f0299 0x21dc16e88910cba 0x2f6419784fd072e)) (q (w 0x1ad439a86210766 0x26bc29389850e6e 0x75c08341218016 0x2dec13c81c5165e) (w 0x12b44ad81a110ce 0x77c2f181211392 0x1ad44c280d7135e 0x1cdc29386210d12))) (q (q (w 0x15241d9832f0e6a 0x35e01f89531346 0x26ec1a1822f058d 0x271c359843b0fca) (w 0xcfc318819f0976 0x2c27e803f0a92 0x159c39e88c0820f 0x2c2433580ff087e)) (q (w 0x28d43e781071392 0x1ac0a387430e8e 0xfc4a98261130a 0x30044c2410789fa) (w 0x3b408389af0a4e 0x221c4d180d7114e 0x35e2948bd50a52 0x201c1e487cf1551))))))) (q (q (q (q (q (q (w 0x2fc2b585750e8e 0x26f42a4866b028e 0x3fc2f4806b12d6 0x1aec07f88c10452) (w 0x2614191816b1392 0x9ec13141078a4e 0x2a5411480d1069a 0x1f3c40483b51182)) (q (w 0xba422d84251466 0x13f42a4810701ca 0x261427485e900d6 0x2ab2090c9c90a4e) (w 0x109451987cb1022 0x26bc08380e505d2 0x261403585e90242 0x2f544e485490a4e))) (q (q (w 0x35c5a188871346 0x7a083c529007e 0x1cf43df87cf087e 0x23042b3829d0e8e) (w 0x13a407f866b028e 0x9844c2806b0bd2 0x13f44b589bd0b2e 0x276414c8264803f)) (q (w 0x3b4035866b0bee 0x179c0ef8527130a 0x25ac4de801f135e 0x2f5444388a701da) (w 0x272408388a70aa2 0x268c01f80d71686 0xc640ee40d78a52 0xfac20940ff8592)))) (q (q (q (w 0x3fc5ea41078382 0x2c4a983b3172e 0x2f5c2bc81508243 0x30c10f89851182) (w 0xecc18c85271706 0x2c39b86890e6a 0x254c2a4812117aa 0x9e422d40c3807e)) (q (w 0xc641f482c5069e 0x12c109839a8243 0x15e40a880890097 0xc6406581211182) (w 0x9844e483b31346 0x9e422d82ee8197 0x9ec03783c88243 0x26f42b3856b0aea))) (q (q (w 0xc6a037c4fd12d6 0x2f5209cc9fd11aa 0x2d0c4a985490196 0x32e4d1803f0186) (w 0xb8418280410271 0x7041d98391152a 0x1bc0a841398016 0x268c2a4812f0272)) (q (w 0x1be54a816b0d76 0x9e41778acb05d1 0x26145eb806e825f 0xecc0e08391025e) (w 0x2fca037c5270a92 0x84c00a81930736 0x2d1c1f189b70122 0x24e418c83270d36))))) (q (q (q (q (w 0xa240e28a6b0d3e 0x2f5c1da8151100e 0x27241d9898509d2 0x149c00588c10af2) (w 0x2d0c4a9854900de 0x32c01f89a30186 0xa2c038801480df 0xf8c2018b0f136e)) (q (w 0xd0419b869b168e 0x3c00382110266 0x149c4c289c90766 0x1acc06e400f8016) (w 0xe5c17184bb061a 0xb12038c00b1686 0x2c9429d40c38632 0x1a2417a820d04d6))) (q (q (w 0xfa40988b830672 0x1dea065c00b0632 0xf540cd837f02ee 0x131c075809b07b2) (w 0x1c8c031805f0216 0x1d2c2bc80ed07ae 0xed440787570e26 0x12c520409b89d2)) (q (w 0x1c434f89390632 0x1c601f89530a92 0x2c3c13f802b010d 0x8343078b2500a6) (w 0x30c19c834f0426 0xae1f481311706 0x149c34f89390632 0x26c4c240878016)))) (q (q (q (w 0x152404388c10a4e 0x25ac4de803f12a6 0x1bc453854d0aa2 0x272444380d700e2) (w 0xaa038c5291346 0x84c0a6402b8016 0x74c4db86491122 0x1884135869b0cce)) (q (w 0x1b6c5ec80ff0d6a 0x20b44e481030dae 0x21e00583b51012 0x3d204dc2131481) (w 0x1a3458785210c42 0xce206ec3330672 0x3fc106837714b6 0x1a7c49c8319168e))) (q (q (w 0x35c03788a701da 0xe5c09b8b43110e 0x14a44a9854900e2 0x14a44e8800b007e) (w 0xe6c03e807280df 0x1c600582130362 0x55c1c8847d036d 0x24e418c811680e7)) (q (w 0x254c2bc88c10d3e 0x35e2a988a7007e 0xc3c2c980df0241 0x26145eb815081d7) (w 0x84c1cd80eb00e2 0xc6410f869b136e 0x152406b869f1272 0x154c453803f12a6)))))) (q (q (q (q (q (w 0x1ca06bc9cf0016 0x1ce00581c10252 0x219c0908069135d 0x6b44db86f70ea2) (w 0x272427e83230d36 0x70444386ef01ae 0x23040398527130a 0x154c45385670af2)) (q (w 0x254c4d1806f139e 0x2c2a4803f0a52 0x15c31189ae80d3 0x6ec02882b30242) (w 0x4c439e884d1056 0x1a449c80bf07d2 0x704293898500e6 0x159c2ba85791182))) (q (q (w 0x26f401f89530a92 0x229c2a5854f12d6 0x27244e784fd0aa6 0x221c03786ef01ae) (w 0x6ca02bc5291346 0x1f6c08380b1030a 0x3442e582e90cc2 0x164c10d84530afe)) (q (w 0x48434d89b70ea2 0x8a40e084fd0a92 0x254c1f48553114e 0xb6a034c131007e) (w 0x219c2098029014e 0x77c469895b06ee 0x1a44d785e70c46 0x15240e083e90262)))) (q (q (q (w 0x154c453803f12a6 0xba2014c00b1392 0x1ac2f484e906ca 0x98400f898501ca) (w 0x131c3268b18803f 0x13a403a81b9163e 0x179c3118527130a 0xa4460801f135e)) (q (w 0x152402b869f1272 0x152c2a7896b137a 0x1bbc06b89c9139e 0x14a44d1888700de) (w 0x7041388bd4803f 0xfc4a985791182 0x9c2014c553114e 0x13418e40578382))) (q (q (w 0x251c5b040698422 0x3ca03ac98510ce 0x10c44f08075038a 0x91a003c007087e) (w 0xc4c109824d005a 0xc64171869b136e 0x1d40e280c0805b 0x9145a385cd0506)) (q (w 0x10fc028804d00d2 0xbbc29182110682 0xc6427e802d1092 0x2c171869f1272) (w 0x7141b740698a4e 0x1a6c5ad40a7875e 0x219c27587990c92 0x1a345f9851d014e))))) (q (q (q (q (w 0xcdc1e08b4707c6 0x212417782110682 0x15c18c8985005a 0x1a4171869f1272) (w 0xb64d185270016 0xc64016809b0735 0xb8c014869f1272 0x229c01f89530a92)) (q (w 0xa64d189cf0aa6 0xfa43a8827b0021 0xbbc34f89390e7a 0x70427e82610692) (w 0x6c1a5401180e6 0x1f4c13187750e26 0x6ec04e850900a2 0xfa4098884d087e))) (q (q (w 0x1a7c49c80bf0e7a 0x25ac4de806b0bc6 0x2f040ef88c109fa 0x7040398011135e) (w 0x159c2c385791182 0x229c01f89530a92 0x15f43a840118aa6 0x1cf2016c4fd014a)) (q (w 0x24c16040698daa 0x24e00581c109ea 0xfa4034840b02a2 0x26dc2eb869f1272) (w 0x26140e084fd005a 0xb61a4896f04c2 0x3dc03980d105d1 0xb61a4802d04c6)))) (q (q (q (w 0x6ec0ad84cf0171 0xfa4098873d04ea 0x70427e869f1272 0xbbc3a88a408137) (w 0x154c45384fd0136 0x26e2a4803f12a6 0x72401c82010105 0x6ac29388bf075e)) (q (w 0x70408080970872 0x19402140838016 0x1964338bc10087 0x102c04182ef0126) (w 0x26bc4b589bd0136 0x7c0148011005a 0x1bc4e78553114e 0x268c01f8953110e))) (q (q (w 0x362016c5290a92 0x1a24346840b0952 0x5840718073031e 0x3dc094822902ae) (w 0x254c2a481c1005a 0x13f42a988a7007e 0x14a44d1806f139e 0x7141738576805b)) (q (w 0x26dc2eb807514e2 0x1ac0288453009a 0x127a026c43f130a 0xd342d285a713c2) (w 0xba415e82dd014a 0xbdc2828123065a 0x148c026826301ee 0x13f413083491092)))))))) (q (q (q (q (q (w 0x101433f40518016 0x29c432d891d09b2 0x1164291843f000e 0x1e00583af117e) (w 0x1be4041cb0d0469 0x1d0c3a38a3513d2 0xc003810905d6 0x21cc04589f7090a)) (q (w 0x10c43381c505ce 0x254c2a4806b0bc6 0x13f44b589bd007e 0x244d781df0cca) (w 0x273c2a988a70202 0x2ec406440039782 0x136407b832d022a 0x98c04081c505ce))) (q (q (w 0x1ac2f1807514e2 0x148c4c2843f009a 0x26bc00188490a4e 0xfc4a9854900a2) (w 0x4427e8553114e 0x1a7c49c801f0052 0x273c4d18887005a 0x37a001c52900de)) (q (w 0x1a6c4db85ed0b26 0x19f2003c69f1272 0x16942d384d1098a 0xba415e82dd069a) (w 0xbdc2828123065a 0x2124003826301ee 0x1a7c49c84fd0692 0x2fcc0c740078016)))) (q (q (q (w 0x714439808b073e 0x26f403281010012 0x202c10e400992d6 0x29b437d847f0ee6) (w 0x1a6c5ff80ef01d2 0x1a7c4b589bd0076 0x1362f1806b03be 0xcb42c184d31109)) (q (w 0x134131808101ee 0x10c43381c505ce 0x21244b589bd08b2 0x221c460869f1272) (w 0x26bc0048bc11346 0x15240168003000e 0x152c2a7803f12a6 0xa40088553114e))) (q (q (w 0x221c03789cf003e 0x14a44e885291346 0x1f6c0f340038a4a 0xe6c2e2844f05de) (w 0x164c109831f01be 0x3140014007861e 0x20145598bc08007 0x100c06e400984ba)) (q (w 0xc241bb80870023 0xb84182824503b2 0x13a41cd80ed038e 0x20b4407871317ae) (w 0x274401588c11012 0x1c44c28ab30426 0x229c00183190096 0x28a449c89c9110e))))) (q (q (q (q (w 0x5940da401f9346 0x148c19b83390d1a 0x5c409f843f0212 0x26145eb89c9128e) (w 0x212458783368053 0xddc11f81ed050a 0xc1412281d90612 0x13f400f802905c2)) (q (w 0x201c3a5871314d6 0x1c44c28ab3101e 0x268c4e480030096 0xe6c44388a701da) (w 0x28a449c83190426 0x202c5c9401f8016 0x2054003884f00e2 0x273c4e483190006))) (q (q (w 0x268c5148939003e 0x32c015401f914e 0x1f4127402b8632 0x7e00f893a805b) (w 0x2607680030011 0x1a3417a8bd10b95 0xfe0058b470666 0x7b442480ab05dd)) (q (w 0xb841828245007e 0x201c3a58a6b0052 0x1c44c28ab3101e 0xc64109804b0736) (w 0x2744227869f1272 0x272400184fd01aa 0x229c4d1893b01da 0x273a00fc01f110e)))) (q (q (q (w 0x221c453801f0012 0x4ba004c9c91346 0x2f5c043800f0022 0x2904109804b0736) (w 0x201c4048a6b105a 0xac27488c1104a 0x24e418c8527130a 0xc2b089d11452)) (q (w 0x3e1d989c91346 0x4c416a82c900a5 0x22008c31900ae 0x29bc4d7400f801e) (w 0x27244e880070af2 0x230449d83190006 0x273c51489390022 0x264d18009001e))) (q (q (w 0x3e19c8353081d 0x2c18c813107d2 0x2c18c800e803f 0x18e4155816c801f) (w 0xb8c0078b47026e 0x2c27e83f31686 0x5b436880fc801f 0x91401a803705d2)) (q (w 0xc641718b25041a 0x2c007884900ee 0x2d1c19882ce8053 0x212403b8029081e) (w 0x2d0c18c82e3001e 0x7c0e3800b07e6 0x12f417183f31686 0x7c00b0632))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,118205553811509),(2,10268876852),(3,72544072604082328812576808),(4,5030631860632250115320097809014824),(5,163),(6,14631420108),(7,344406966280474434021531615017534432935976),(8,7932969247039175237672),(9,470472832268447833186288853032),(10,29963459969165131072445177346917063951515590074441),(11,1085494519158644776),(12,76472306650985532246663189),(14,1121502421094473780),(15,633901772605174573083967873064),(16,1207024627612819469),(17,2535600816102031307675343092252703),(18,1351806),(19,127008962437172),(22,70125113957525222839066664),(24,34155881083315909804212232),(25,341682879392931489153389172321178008846469),(32,42041703699666476780890653022158463016),(35,314466089824141939459288670228),(39,194065480204296),(42,315820422545363654568992668773513369501736),(44,172881056634355380324332343279085395582996),(46,8892375605649576943782),(48,1261037035473543173),(52,4503227309703179664397241121161351),(54,79723788034088),(57,67103500524384384827236499),(59,79723788017704),(60,7121271975399778410631),(61,20605488368702961860969586844804595740),(63,191584598571154016922915307303502332831093277986299944),(65,284377895766299540824219170094193011852618574971666440),(66,221519073579203887520513788786456588140807490136768516),(68,1117019159479066729),(71,1950094376336334873),(73,596753597419666449476697071751),(76,2398355985746165399560),(80,4685909879624235917343),(81,4685968444013859799102),(84,71947041400341473385902101002742546438),(86,348491185451018102745894496329701396758673),(87,72845713664078841734471825),(89,34155991763780352061521928),(90,968374535333118078),(93,657605269384101928),(94,8523364137141049639047),(95,4694644460956812705913757917386232654878457881),(97,7932969247039175057448),(98,14429659256),(99,1711436584052072501),(103,64987363763652033661509765),(104,1031446924644360351),(109,136901613223976),(111,8560329705974398378119),(112,7637744768020833730696),(115,277331515718263861816842534956),(120,8052879214241725106751337570443287),(124,10000425012),(125,10201538584),(130,10000310324),(134,7121271975400315388054),(135,8412152194057900466201),(137,1153060608935755995),(140,990910129280098437),(141,846777896961876020),(142,11363757328498583478292),(143,100615582834820),(147,824246153117728854),(149,76473450290564717329252511),(150,136903559995478),(154,12013690932),(155,1139543211641413805),(157,96725429056282854917644313),(158,940933566386292390880713711624),(161,846777896962129972),(164,828760198978109492),(165,7121294493397645951016),(167,846777896022474804),(169,36573843402999164714557457),(170,106115154288692),(174,127008962027560),(177,106115287646248),(179,34155733486834874482630676),(185,14429438048),(186,90718635196456),(192,101717106917416),(195,1261048030455603207),(198,824242854515867700),(200,7895918101014799679548),(202,12282388532),(209,8523265057397880832040),(210,71939646596753318401589398),(211,9150449853403419287593),(214,9150418326556760252457),(215,70126147164355527891656745),(230,1121499673590530100),(231,8458527445006288408157860892475445),(232,1121496923536261172),(234,846777894210412596),(240,1139516820879081524),(241,869298094457782324),(242,1121500773101920308),(244,58488567378209362339718681320772435999),(245,9445872513898734166068),(246,95118829854760),(251,1753209),(253,828762946817654836),(255,100616321048628),(257,1139537709519003701),(260,103366442246196),(262,100617059360808),(264,100616522227752),(265,127005875298344),(270,1585320400450560031),(272,62642404865037224442543075635033792537),(274,1711473419906539573),(275,4686035998008135876639),(276,100615985537171),(277,7084378487251285475380),(281,968374534258720808),(285,8080520668986331078804),(288,64986515060305552884154408),(291,8560118009300832780328),(293,8560118003803140194344),(294,72846303856306410151280680),(296,122113314269304002955452469),(298,16644751446),(299,14362337366),(300,153),(302,1878069767647240212),(304,201),(305,80273342496888),(308,9335137974920974426269),(309,102266259734690),(311,1950094376336465940),(313,1393961290185095814482701465898801829138128921),(316,131951932645510),(318,3874408231249658874001166062125096),(328,89464237222577361268318233),(330,120960708026389),(336,1245208),(338,212947147625596995554257289220),(340,16711860310),(343,16644489343),(346,1441214007528095761),(348,14610330271413866733609),(349,549710363957796167558068674705),(353,3568292112821534112499934936021202642653323305),(356,106114751782952),(357,97318524297256),(360,1787984032748314628),(362,106114751766568),(363,97318390079528),(364,132503030833192),(367,109959283499049),(369,132504104607784),(372,120960709066900),(373,1261048030589820950),(374,72846303851798961427906600),(375,9798992004),(376,132506789158952),(377,1753143),(380,381136357675003503114044331479992121942041),(381,136905372475432),(382,72846303851792363083071528),(384,3579082725447514112020),(385,18610672720312785016853357644136726537),(386,1080944184649654312),(387,1387137824704372755),(391,128108608659496),(392,1085494519158989007),(393,132506789404712),(394,71939646596753318401458216),(395,13577884612119143186529),(396,106115288719400),(397,296761951136116667320744944244273286619176),(398,72846340790326953545629736),(400,4705987024999377424435598043922472),(402,4464440867097980248089),(403,58337681405931762861875240),(404,7674624745369370665000),(414,106115288719412),(415,76473450452714096868393024),(416,7932955736791659372584),(418,1085494518957334568),(419,4888600521324323324133099059683368),(420,1031445275376590981),(430,1585335794821341257),(436,111225787599528250737033264),(440,2150116177182228783602249391816713),(446,7932955736241568268423),(460,7647018130941633363885791708913672),(462,563003286043926557),(467,1139514621251829917),(470,139101174472756),(481,1585320400316342301),(484,307041169708493860410606764060),(493,120960708673605),(494,70126220933327874010955926),(495,123160269267102),(498,206716306792489),(503,12987079838376689000521),(517,9150589481488032718968),(523,544997683829112905),(533,29319919527911915526496276),(538,869298643609600052),(542,1026932878649892996),(547,12027736550504854511622),(549,544992731194376212),(588,15436791894),(590,13429734148748914237484),(597,1387177408666705940),(602,1585320401457192977),(606,76473450290564718738555040),(608,107607384921959781167112265),(611,14647012049144898576388),(619,544997683829129289),(623,4686035998005518393373),(642,968374535534575763),(735,1711436585461260333),(748,1080989263351193705),(751,1026930674659958889),(790,13429734148748914294828),(810,1589839395522650204),(864,1711436585125765173),(871,1139543212379906212),(892,3481897),(898,1823994134176776196),(905,3547445),(906,89464237222577360865640473),(907,14315015698960621871108),(913,1261037034668236822),(918,3547409),(923,1153060609606557853),(927,1153060608666992819),(932,3514649),(933,3547417),(934,3394471154679204233236),(936,8523395679382683246727),(939,3547421),(940,1261048029516054545),(947,1387144422915022873),(948,544975689837912084),(954,3547433),(956,14352044320389790793794),(957,1783483730447679532),(972,4685968444013859700798),(975,193529012559952),(987,3547457),(1000,3514697),(1010,125908712800453),(1016,9335137998564367016093),(1029,3514721),(1032,3416421),(1034,1711436584387518493),(1042,1585336894333091871),(1046,3481969),(1060,9150553435095270719608),(1083,1139543210634780829),(1101,12987070839973862776861),(1105,1585320401322975249),(1119,869298643609600157),(1135,999917328065290399),(1139,544992733879058492),(1144,37783101282034714921213988),(1146,17614238560735380225243086713983975468),(1170,12214845561),(1177,16644751480),(1178,15033376864),(1187,9150485859658302169097),(1208,212945636025492529259076435972),(1210,262470492037476332793191841836),(1268,3416445),(1270,1884281),(1271,563009333559541852),(1278,869299742987010207),(1282,1157562001888608320),(1300,16643981367),(1304,77380587498732848208527522),(1306,3416373),(1310,4685909879623765975069),(1312,136354877923448),(1319,563003283292266516),(1320,563003283292266521),(1322,89464347903039054343864345),(1326,563000535318773820),(1332,1441221704109391903),(1333,3449161),(1334,15089733919008555704326),(1341,31435650392705809278074888),(1347,4612172460519766851664),(1350,563003285909930044),(1354,1139531116677685405),(1361,1017933926738911415),(1364,106397573658627413568462856),(1369,1585329197751697481),(1370,563003286044246076),(1388,77378373727307818400473245),(1390,1080973870188404841),(1405,1085494519158849702),(1408,15435874391),(1412,99136086609449551411879961),(1420,14610298737421724516418),(1424,1085497268072390852),(1435,3579082725447514095624),(1441,1157564208629350464),(1443,869299743725289634),(1451,1884247),(1458,1022421581367271574),(1465,2576128492272046993798201755557932),(1468,8855482117502895767718),(1473,7932969247590541836447),(1488,12214804534),(1489,1491065),(1492,14429438024),(1503,4888635188480499354405059534512278),(1506,1261048029516038161),(1514,136351656697976),(1538,15100526712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2732400 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x13ac3bc871702fd 0x15ac2ba875709c6 0x20541ce8851151a 0xc4c289d1072a) (w 0xb2014c96b137a 0x7b4136802905e2 0x834131826b0036 0x2e0c19c82f705ea)) (q (w 0xb8c09880c307d2 0x274200dc00b0632 0x273c00d88c109be 0x26dc3518939001e) (w 0x221c45380ed1346 0x7c5ea400f8012 0x274417183f31686 0x1b4120401b8012))) (q (q (w 0x93425e8247038e 0xc4c17183190426 0x274400d8bd50016 0x273a007c009001e) (w 0x229c076800f149e 0xcda007c9a3110e 0x7b442482ef0422 0x60c39f828d0a0a)) (q (w 0x4dc31c81890316 0xc6425e840f168e 0xecc5a18a291272 0x3c00482e307e6) (w 0x1564006401b8016 0x13ac59b401f8abe 0xa64c28867128e 0xae1c083930ef5)))) (q (q (q (w 0xbbc04a81ed0519 0xcd410682f7021a 0xb618c83410672 0x19244db83130629) (w 0xb41e087990d36 0x203c3a5813f0212 0x2a1c2c683770c42 0xc641718579044e)) (q (w 0x251c27580111182 0xb64c289d110ce 0xc4c10988490349 0x192414689b703da) (w 0x2d1c05180910d36 0xc6417183270782 0x274400888c10af2 0x98401640358016))) (q (q (w 0x15e44f78621006a 0x23044e8822706ee 0x2da016c0030022 0x1c6c0158021013e) (w 0x251c2758759098e 0x219c4b589bd130a 0xd4016826101de 0x203c310874b0e5a)) (q (w 0x89c41289ef06ee 0x4446085790006 0x273c514893913a2 0x221c004800f0036) (w 0x34c1b840099346 0xc040a3829306ce 0xfe409d817b07fa 0x28c2007c38701da))))) (q (q (q (q (w 0x15fc18d82cb074e 0x158454a80410576 0x273a008c00b037e 0x42c4608011018e) (w 0x94437a8705019a 0x203c3db896b137a 0x2614559880513d2 0xc4a989a31392)) (q (w 0x51c01e806313a2 0x3c45380290602 0x1edc3a587130eae 0x27242748ab3101e) (w 0x25ac4d18953130a 0x98a008c003137a 0x8a44d7808902ba 0x11446080310166))) (q (q (w 0xec02f81450222 0x1c1412889d08037 0x4407780e90036 0x1d5c00788a71272) (w 0x203c3db874b0e26 0x26144e484e91566 0x26f44b589a312a6 0x2451485270006)) (q (w 0x1644e8400f910e 0x254c1c3896b137a 0x4644388a701da 0xfe42c583c316e5) (w 0x28d43da880f0276 0xe1c3a187490e96 0x25c4069874c8037 0x5040a3803d00c6)))) (q (q (q (w 0x3b41c38a3d0036 0x26f4001851713a2 0x229c008895312d6 0x26144d188870012) (w 0x8654a83468023 0x51c14b810b0605 0x1edc3a583fb0282 0x20941c280a3101e)) (q (w 0xb605083d30af2 0x9bc2b5857511e9 0x2ad454683d1078e 0xe243618a5d10a2) (w 0xb44608021139e 0x25ac4de80030052 0x117a016c9850cca 0x1d2c5358759054a))) (q (q (w 0x228c275880f100e 0x6640108867128e 0x24e44c2896b0a2e 0x1dec26381448063) (w 0x1d2c53482970606 0xde4051880f0f6e 0xf4c2bc8825070a 0xf6c01840358142)) (q (w 0x15641a340318ac2 0x2a34275807f10ce 0xc44e786f10712 0x3bc07480351182) (w 0x26f4001802d01ca 0x19944d1895312d6 0x27445148939130a 0x221c004800f0022)))))) (q (q (q (q (q (w 0x59c4c240098a4e 0x229c0768527001f 0x244d188870006 0xa5453d40119392) (w 0x17a4274806b001e 0x221c0018561130a 0xae2016c0091346 0x23c452a813d05a2)) (q (w 0xbfc3ba89e914d6 0x203c40288070702 0x2acc53d8a8d01de 0x13a403589bd001e) (w 0xb44e789850bd2 0x444e480090006 0x3e29388871346 0x4ac0d681310159))) (q (q (w 0x2d0c46089530386 0x27444e788250036 0x1d0c3a5825d101e 0x1ac21581470ace) (w 0x26f400189850052 0x268c007800912d6 0x149c005888701da 0x11c4e84011914e)) (q (w 0x6e00582691182 0xd744ba829101cd 0x203c08e84ab0d7e 0x1d2c51a89e90df2) (w 0x15ac2ba87430e8e 0xa6035842b028e 0x1a4205855f0125 0x4c41f480cf04c6)))) (q (q (q (w 0x70427e8229015e 0x273c01489d0805b 0x26f400189850036 0x244d1888712d6) (w 0x149c008800f0cca 0xb0c4e8401b92a6 0x1ed4407858f09b6 0x10ac0a387490e96)) (q (w 0x26f4001898500d6 0x221c00d852712d6 0x148a00dc0091346 0x102c00681bb099e) (w 0xddc05f823b0abe 0xc2c78a8d100e 0x8a40cc898509fa 0x219a014c9390262))) (q (q (w 0xfa401484eb005a 0x26140728a291272 0x254c13489cf0382 0xcc21e40298016) (w 0xcfc3f882e90e6e 0x21dc2b08b430766 0x1a6c223845e805b 0x1274316847109c6)) (q (w 0x206401587c70522 0xbac08884c714da 0xe4c3a5877514d6 0x89c4f7880f100e) (w 0x1ac0778579104a 0x230401689cf13a2 0xc28b89850052 0x394332896b137a))))) (q (q (q (q (w 0x13c412402992a6 0x268c29380288057 0x163c1f782c28053 0x2fc3d888070b16) (w 0x274434f89390452 0x25ac4de80030ac2 0xb0a016c199130a 0x2ad442884db0f6e)) (q (w 0x27441c486c3151a 0x26f4001802d139e 0x2a2016c98512d6 0x2094015880f0222) (w 0x1ac01688c113a2 0x25ac4de8003130a 0x6c07480290a4e 0x244d188870022))) (q (q (w 0x9aa001c525001e 0x2c4fe40098016 0x460058ad8801f 0x22fa00dc00b0869) (w 0x2c5df40298016 0xb600582ba8057 0x9f2018c00b00a9 0x2c0a540338016)) (q (w 0x2e0058320806b 0x1042001c0c50005 0x440e082d5001e 0xe2948002801f) (w 0x171412f865f0061 0x164c187821316f2 0xde00189328063 0xa2015c2130055)))) (q (q (q (w 0x3e008800f0592 0x38401c843909f1 0xb5c194808d03da 0xaa40008b568023) (w 0x2ea001c0370006 0x1a64001402980ee 0xe609881a2806f 0x1e0188319000d)) (q (w 0xc625a85670731 0x1c8a01ec6930005 0x15b403d8b1901e2 0x231410e84d70982) (w 0x274c101899b0072 0x1d2c2748973138a 0x20dc40888410e26 0xc354883f1016))) (q (q (w 0xa5c0f488c48073 0x22ac3608667001e 0x16fc31183690dde 0x26cc01c86bb14a2) (w 0x26e435380070632 0xdc49e8973138a 0x20dc4f489cd09d2 0x20f4416883f1016)) (q (w 0x116401e8add0d52 0x12c403d40078006 0x26cc08984c1001a 0x266c00a83490232) (w 0x25cc4e289d30406 0x1f4441b881109d2 0x2b74354883f1016 0x159c455854908b2))))))) (q (q (q (q (q (q (w 0x364e6800309ae 0xc1417782790021 0x1d4411481bf005a 0x266c462886b09fa) (w 0xe2434b8023056a 0x135c4558567001a 0x1bd44ab84170ece 0x21043db8713000e)) (q (w 0x26e44e2893d0d52 0x1a9c01e8add139a 0x1a54001803708b2 0x3ec00189350006) (w 0x12e41e440078006 0x2acc55480ed0a6a 0xb7c2f5876909ae 0x2c24035880b08b2))) (q (q (w 0xc1f2883f0fa2 0x3e5d18002801b 0x13a4405879f11bd 0x20fc3e88b09087e) (w 0x7dc001800707ca 0x3c0068221118a 0x20b418b82df007a 0x17ac22c83e5107a)) (q (w 0x73a003c003000e 0xbbc118843b05fe 0x13f44b8803b030e 0x116416f85eb0a2e) (w 0x1ac3898775106e 0xf94420874b00c2 0x36001876901d2 0x1e003803d1399)))) (q (q (q (w 0x4600180ed0ed1 0x3ec00180071269 0xc0fb85250006 0x5629281f6800f) (w 0x2f2011c4eb0061 0x91c12080df0d1a 0xc4c1718319063a 0x16c17e402d8426)) (q (w 0xc65e2814710d6 0x10f421f83df07b9 0x16c0178461016a 0x54c435802105fa) (w 0x22ac0188019084a 0x944ab86cf011e 0x13f402e89d3134e 0x21043a58459005a))) (q (q (w 0xc354883f0fa2 0x26e44cd82130626 0x86292899a8033 0x1c007803d0032) (w 0x177c01286ce801f 0x26e4001845913a6 0xc003800f0d26 0x2bea007c0030d2e)) (q (w 0x8c41928205087e 0x1b3c59081d9084a 0x1dd403585eb0c62 0x21200cc3e51082) (w 0x116416f85eb00c2 0x1dd438a874b00d6 0x210438981df060e 0xdc017c00307ca))))) (q (q (q (q (w 0x26e400380191366 0xc007803d13a6 0x1d4403982ee801f 0x7c1a481af01a2) (w 0x13f418885930bda 0x574093802a8033 0x266a00fc313002e 0x19c011402d805a)) (q (w 0x2492011c83f1016 0xb60018957005a 0x8c4d981df0105 0x22ac46284fd0032) (w 0x27144ab80110442 0x17ac332899b12e6 0x2104389877500d6 0xb41f2883713d2))) (q (q (w 0x1c4cd81730006 0x6601e89b9001e 0x8c176802910d5 0xac11486a905b2) (w 0x4c445580250bbe 0x266c189845909fa 0x294401b893d003e 0x844d380031372)) (q (w 0x2455187e4803f 0xc4c01280170b66 0x24f42c983450622 0x271413986990bbe) (w 0x7c462899b12e6 0xc4dc866508b2 0x26cc5b2800c8013 0xbac01783c10452)))) (q (q (q (w 0xe2400888e71156 0x2314098874b0bd6 0xf944208037127a 0x69c4cd80090006) (w 0x1c00483f30d4e 0xc01e800f0032 0x1d2c4f4822505f2 0xb7c1f28841106e)) (q (w 0x641f983890012 0x3c001800708b2 0x1a540018697007a 0x1e00180fb0006) (w 0x1c01e8ba91335 0x2622003c0030d2e 0x14ac4cd400984c2 0xc34b8007007a))) (q (q (w 0x1e092818c8007 0x522006c0271481 0x2f52007c13501f2 0x1a6451440118646) (w 0x3e001800e802f 0x1e0018005000d 0x27b200cc0171741 0x660018019004e)) (q (w 0x6400b800d1271 0x3600c89d10006 0x429486a10931 0x424c8b01001a) (w 0x50a006c00d0a52 0xc0a440178006 0x7e001833c8033 0x3e2010c003029d)))))) (q (q (q (q (q (w 0xc08240238006 0xa60018194804f 0x732015c0030759 0xc0e8402d8006) (w 0x6e001801a805f 0x782018c00303a9 0xc0f140378006 0xee001810e8073)) (q (w 0x46a01ec00303c9 0xc0f5403f8006 0x10e00181fa8083 0x8aa022c0030411) (w 0xc0ff40478006 0x76001801c8097 0x12026c00302a9 0xc06d40058006))) (q (q (w 0x1460018162809f 0x602029c00302e9 0xc11940558006 0xe001803480af) (w 0xbba01ac3c10079 0xbba01fc045007e 0x62022c023004e 0x11a013c02700a6)) (q (w 0x9c42482ef0046 0x221c01d805500ae 0xabc0148693000e 0x268a003c255001a) (w 0xfa003c0070d26 0x14401480570006 0x268c01d80111272 0x9643498887132e)))) (q (q (q (w 0x14a4001c00d000e 0x112001c003025a 0xa003c3370422 0xf402240038d3a) (w 0xa400380428023 0x95c2928002800f 0x47c02340038d3a 0xa401382a1000a)) (q (w 0x1a544e8400580aa 0x2e8c4e840238006 0x26e201fc003007b 0x2c01840438006) (w 0x15401480530496 0x2d40fb400b8426 0x2e00183130016 0x14c07283770041))) (q (q (w 0x266c05a844b11ce 0x1a5c001810900aa 0x2c19983c10bb2 0x1540148213066e) (w 0xfcc01180050086 0x160068003007e 0x5c17780490065 0x2e02a8029001e)) (q (w 0x16001800513a1 0x24aa011c2f30a52 0x8c49885290d42 0x42000c0050002) (w 0x1c013802f0016 0x4014804f004a 0x4a000c003000a 0x6c10882c907ce))))) (q (q (q (q (w 0x9c01c800f05de 0x44ab8051004a 0x16001803f0052 0x1e44d85530ca9) (w 0x255a005c52f0009 0x12007c0030002 0x102008c00f05f6 0x8400b85110d12)) (q (w 0x450289d30056 0x940078005009e 0x444e680070006 0x9400e88ab1366) (w 0x340018005001e 0xc00589a71312 0xf2000c0050a5a 0x1a9401d40058a62))) (q (q (w 0x2e34b803a800f 0x222a004c0030011 0x269c0038003000a 0x340008003127a) (w 0x12c005888a800b 0x1e00680010006 0x39402280350131 0x2744016802f06ee)) (q (w 0x12c445806b000e 0x642000c0010006 0xf9c10b837d00f2 0xddc00d80450aa6) (w 0xe400c88ab13a6 0x255c00f804d006e 0x269c00280290002 0x60018009004a)))) (w 0xc00080151809 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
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
  intro h16 h28 h44 h59 h64 h106 h108 h122 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2732400 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,Z933,Z1641,Z2684⟩,⟨⟨Z191,Z3932,Z191,Z191⟩,(R u85 Z1107 85),(R u101 Z1889 101),Z2910⟩,⟨⟨(R u106 Z503 106),Z4024,(R u106 Z503 106),(R u106 Z503 106)⟩,(R (R Z1309 u25 25) u28 28),(R u121 (R u106 Z2100 106) 121),Z3323⟩,⟨⟨Z700,Z4109,Z700,Z700⟩,Z1507,(R Z2429 u127 127),Z3525⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3820,(R u1 Z40 1),(R u1 Z40 1)⟩,Z989,(R u101 (R u65 Z1703 65) 101),Z2753⟩,⟨⟨(R Z322 u5 5),Z3953,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u85 Z1157 85),(R u37 Z1915 37),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z544,(R Z4049 u127 127),Z544,Z544⟩,(R Z1340 u122 122),(R u108 Z2205 108),Z3380⟩,⟨⟨(R Z746 u16 16),Z4137,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1530,(R (R Z2565 u49 49) u58 58),Z3602⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3864,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1029,Z1770,Z2799⟩,⟨⟨Z400,Z3978,Z400,Z400⟩,Z1201,(R u37 Z1973 37),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4066,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1423,(R u101 Z2317 101),Z3432⟩,⟨⟨Z806,Z4158,Z806,Z806⟩,Z1553,Z2639,Z3639⟩⟩,⟨⟨⟨Z155,Z3908,Z155,Z155⟩,(R u85 Z1062 85),(R Z1842 u44 44),(R Z2856 u127 127)⟩,⟨⟨(R u65 Z449 65),Z4002,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1225,Z2020,Z3301⟩,⟨⟨Z656,Z4086,Z656,Z656⟩,Z1447,(R u106 Z2374 106),Z3498⟩,⟨Z899,Z1579,Z2662,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R u65 Z21 65),(R u65 Z21 65)⟩,Z946,Z1650,Z2691⟩,⟨⟨(R Z272 u5 5),Z3938,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1111 85),(R u101 Z1895 101),(R u121 Z2941 121)⟩,⟨⟨Z512,Z4030,Z512,Z512⟩,(R (R Z1313 u25 25) u58 58),(R u108 (R u106 Z2144 106) 108),Z3327⟩,⟨⟨Z710,(R Z4113 u127 127),Z710,Z710⟩,Z1513,(R (R Z2456 u44 44) u64 64),Z3547⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1002,Z1728,Z2770⟩,⟨⟨Z332,Z3959,Z332,Z332⟩,(R u85 Z1168 85),(R u101 Z1938 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z551,Z4053,Z551,Z551⟩,Z1369,(R u108 (R u106 Z2252 106) 108),Z3386⟩,⟨⟨Z752,Z4142,Z752,Z752⟩,Z1537,Z2577,Z3610⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1038,Z1797,Z2806⟩,⟨⟨Z404,Z3984,Z404,Z404⟩,Z1213,(R u101 Z1988 101),Z3188⟩,⟨⟨(R u108 Z598 108),Z4071,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1428,Z2329,Z3437⟩,⟨⟨Z826,Z4162,Z826,Z826⟩,Z1558,(R Z2645 u123 123),Z3652⟩⟩,⟨⟨⟨Z160,Z3916,Z160,Z160⟩,(R u85 Z1069 85),(R u108 Z1853 108),(R Z2881 u64 64)⟩,⟨⟨Z462,Z4010,Z462,Z462⟩,Z1229,Z2028,Z3307⟩,⟨⟨(R Z670 u69 69),Z4096,(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R Z1470 u25 25) u61 61),Z2383,Z3505⟩,⟨Z908,Z1585,Z2666,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3776,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,Z1655,Z2697⟩,⟨⟨Z287,Z3942,Z287,Z287⟩,(R u21 Z1130 21),Z1905,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z517,Z4034,Z517,Z517⟩,Z1322,(R u108 (R u106 Z2156 106) 108),Z3337⟩,⟨⟨Z720,Z4127,Z720,Z720⟩,Z1517,(R u108 Z2480 108),Z3566⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3831,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1013 u28 28),(R u106 Z1752 106),Z2790⟩,⟨⟨Z343,Z3965,Z343,Z343⟩,Z1187,Z1958,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z557,Z4058,Z557,Z557⟩,Z1384,(R u108 (R u106 Z2265 106) 108),Z3413⟩,⟨⟨Z765,Z4146,Z765,Z765⟩,Z1541,(R Z2589 u122 122),Z3616⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1044 21),Z1809,Z2826⟩,⟨⟨(R u1 Z411 1),Z3991,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1217,(R u101 Z1998 101),Z3204⟩,⟨⟨(R Z640 u5 5),Z4075,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1433,Z2344,Z3449⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4166 u127 127),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1562,Z2651,Z3658⟩⟩,⟨⟨⟨Z175,Z3923,Z175,Z175⟩,(R u21 Z1078 21),(R u37 Z1873 37),Z2889⟩,⟨⟨Z476,(R Z4015 u127 127),Z476,Z476⟩,(R u121 Z1268 121),Z2034,(R Z3313 u127 127)⟩,⟨⟨Z688,Z4100,Z688,Z688⟩,(R u85 Z1488 85),Z2388,Z3512⟩,⟨Z923,(R Z1603 u127 127),Z2676,Z3735⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3813,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z980,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z296 u69 69),Z3948,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1140 21),(R u37 Z1909 37),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z521,Z4041,Z521,Z521⟩,(R Z1336 u122 122),Z2188,Z3373⟩,⟨⟨Z724,Z4131,Z724,Z724⟩,Z1521,Z2554,Z3579⟩⟩,⟨⟨⟨Z87,Z3860,Z87,Z87⟩,Z1017,(R u106 Z1756 106),Z2794⟩,⟨⟨(R Z379 u16 16),Z3971,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1195,(R u37 Z1969 37),(R Z3155 u127 127)⟩,⟨⟨Z565,Z4062,Z565,Z565⟩,(R Z1392 u123 123),(R u37 Z2291 37),Z3424⟩,⟨⟨Z774,(R Z4153 u127 127),Z774,Z774⟩,Z1545,Z2594,Z3620⟩⟩,⟨⟨⟨Z139,Z3900,Z139,Z139⟩,(R u21 Z1050 21),Z1818,Z2838⟩,⟨⟨(R u65 Z440 65),Z3997,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1221,Z2011,(R Z3209 u122 122)⟩,⟨⟨Z647,Z4079,Z647,Z647⟩,Z1441,(R u106 Z2362 106),Z3460⟩,⟨Z883,Z1573,Z2658,Z3665⟩⟩,⟨⟨⟨Z180,Z3927,Z180,Z180⟩,(R u21 Z1085 21),(R u37 Z1879 37),Z2906⟩,⟨⟨(R u106 Z495 106),Z4019,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u121 Z1280 121),Z2058,Z3318⟩,⟨⟨(R Z693 u16 16),Z4105,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1501,Z2392,Z3519⟩,⟨Z929,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2680,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,(R u1 Z6 1),(R u1 Z6 1)⟩,Z934,Z1642,Z2685⟩,⟨⟨Z192,Z3933,Z192,Z192⟩,(R u85 Z1108 85),(R u101 Z1890 101),Z2911⟩,⟨⟨(R u106 Z504 106),Z4025,(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u121 Z2102 121),Z3324⟩,⟨⟨Z701,Z4110,Z701,Z701⟩,Z1510,(R Z2432 u127 127),Z3539⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,Z992,(R u101 (R u65 Z1704 65) 101),Z2764⟩,⟨⟨(R Z323 u5 5),Z3955,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1159 85),(R u101 Z1932 101),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z546,Z4050,Z546,Z546⟩,Z1341,(R Z2222 u123 123),Z3382⟩,⟨⟨(R Z747 u16 16),Z4138,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1532,(R Z2567 u58 58),Z3606⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1030,Z1773,Z2802⟩,⟨⟨Z401,Z3979,Z401,Z401⟩,Z1202,(R u101 Z1985 101),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4067,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1424,(R u101 Z2320 101),Z3433⟩,⟨⟨Z811,Z4159,Z811,Z811⟩,Z1554,(R Z2641 u123 123),Z3641⟩⟩,⟨⟨⟨Z156,Z3909,Z156,Z156⟩,(R u85 Z1065 85),(R Z1843 u44 44),(R Z2858 u127 127)⟩,⟨⟨Z455,Z4004,Z455,Z455⟩,Z1226,Z2022,Z3302⟩,⟨⟨Z660,Z4087,Z660,Z660⟩,(R u21 Z1449 21),Z2375,Z3500⟩,⟨Z901,Z1580,Z2663,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,Z962,Z1651,Z2692⟩,⟨⟨Z284,(R Z3939 u127 127),Z284,Z284⟩,(R u85 Z1112 85),(R u101 Z1896 101),(R u121 Z2942 121)⟩,⟨⟨Z513,Z4031,Z513,Z513⟩,(R (R Z1314 u28 28) u58 58),(R u108 (R u106 Z2145 106) 108),Z3328⟩,⟨⟨Z712,Z4124,Z712,Z712⟩,Z1514,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3548⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1010 u28 28),(R Z1734 u42 42),Z2771⟩,⟨⟨Z333,(R Z3960 u127 127),Z333,Z333⟩,(R u85 Z1169 85),(R u101 Z1939 101),(R u108 Z3095 108)⟩,⟨⟨Z554,Z4055,Z554,Z554⟩,Z1372,(R u108 (R u106 Z2253 106) 108),Z3397⟩,⟨⟨Z754,Z4143,Z754,Z754⟩,Z1538,Z2583,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1039,Z1799,Z2811⟩,⟨⟨Z405,Z3986,Z405,Z405⟩,Z1214,(R u101 Z1995 101),Z3192⟩,⟨⟨(R u108 Z600 108),Z4072,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1429,Z2332,Z3439⟩,⟨⟨Z829,Z4163,Z829,Z829⟩,Z1559,(R Z2646 u123 123),Z3653⟩⟩,⟨⟨⟨Z161,(R Z3917 u127 127),Z161,Z161⟩,(R u85 (R Z1075 u69 69) 85),(R u108 Z1855 108),(R Z2884 u64 64)⟩,⟨⟨Z470,Z4011,Z470,Z470⟩,Z1230,Z2029,Z3308⟩,⟨⟨Z671,Z4097,Z671,Z671⟩,(R u85 Z1475 85),Z2385,Z3506⟩,⟨Z920,Z1587,Z2667,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3783,(R u65 Z27 65),(R u65 Z27 65)⟩,Z971,Z1656,Z2699⟩,⟨⟨Z288,Z3943,Z288,Z288⟩,(R u21 Z1131 21),(R u37 Z1906 37),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z518,Z4035,Z518,Z518⟩,Z1325,(R u108 (R u106 Z2158 106) 108),Z3339⟩,⟨⟨Z721,Z4128,Z721,Z721⟩,Z1518,(R u121 Z2516 121),Z3568⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1014 u28 28),(R u106 Z1753 106),Z2791⟩,⟨⟨(R Z352 u69 69),Z3966,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1189,(R u37 Z1960 37),(R u121 Z3137 121)⟩,⟨⟨Z558,Z4059,Z558,Z558⟩,(R Z1389 u123 123),Z2276,Z3417⟩,⟨⟨Z771,(R Z4147 u127 127),Z771,Z771⟩,Z1542,(R Z2591 u122 122),Z3617⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1046 21),Z1811,Z2827⟩,⟨⟨(R u1 Z417 1),Z3992,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1218,(R u101 Z1999 101),(R Z3205 u122 122)⟩,⟨⟨(R Z643 u5 5),Z4076,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1435,Z2345,Z3452⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4167 u127 127),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1563,Z2653,Z3660⟩⟩,⟨⟨⟨Z177,Z3924,Z177,Z177⟩,(R u21 Z1080 21),(R u37 Z1874 37),Z2893⟩,⟨⟨(R Z484 u42 42),(R Z4016 u127 127),(R Z484 u42 42),(R Z484 u42 42)⟩,(R u121 Z1271 121),Z2047,(R Z3314 u127 127)⟩,⟨⟨Z689,(R Z4101 u127 127),Z689,Z689⟩,(R u85 Z1490 85),Z2389,Z3514⟩,⟨Z924,Z1606,Z2677,Z3742⟩⟩⟩,⟨⟨⟨⟨Z35,Z3816,Z35,Z35⟩,Z982,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z298 u69 69),Z3949,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1142 21),(R u37 Z1910 37),(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z522,Z4044,Z522,Z522⟩,(R Z1337 u122 122),(R (R Z2192 u41 41) u44 44),Z3375⟩,⟨⟨Z736,(R Z4132 u127 127),Z736,Z736⟩,Z1525,Z2560,Z3589⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,Z1020,(R u106 Z1758 106),Z2795⟩,⟨⟨Z391,Z3972,Z391,Z391⟩,Z1197,(R u37 Z1970 37),Z3158⟩,⟨⟨Z567,Z4063,Z567,Z567⟩,(R Z1393 u123 123),(R (R Z2299 u41 41) u61 61),Z3425⟩,⟨⟨Z775,Z4154,Z775,Z775⟩,Z1546,Z2623,Z3632⟩⟩,⟨⟨⟨Z141,Z3902,Z141,Z141⟩,(R u21 Z1052 21),Z1824,Z2839⟩,⟨⟨(R u65 Z443 65),Z3998,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1222,Z2016,(R Z3210 u122 122)⟩,⟨⟨Z648,Z4080,Z648,Z648⟩,Z1444,Z2365,Z3467⟩,⟨Z894,Z1575,Z2659,Z3666⟩⟩,⟨⟨⟨Z181,Z3928,Z181,Z181⟩,(R u85 Z1103 85),(R u37 Z1880 37),Z2907⟩,⟨⟨Z499,Z4020,Z499,Z499⟩,Z1282,Z2059,Z3319⟩,⟨⟨(R Z694 u16 16),Z4106,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1503,Z2408,Z3521⟩,⟨Z930,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2681,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3759,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z936,Z1645,Z2686⟩,⟨⟨Z193,Z3936,Z193,Z193⟩,(R u85 Z1109 85),(R u101 Z1891 101),(R u121 Z2939 121)⟩,⟨⟨(R u106 Z505 106),Z4026,(R u106 Z505 106),(R u106 Z505 106)⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u121 Z2106 121),Z3325⟩,⟨⟨Z703,Z4111,Z703,Z703⟩,Z1511,Z2435,Z3545⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,Z995,Z1712,Z2767⟩,⟨⟨(R Z326 u5 5),Z3957,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1166 85),(R u101 Z1934 101),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z548,Z4051,Z548,Z548⟩,Z1358,(R u108 (R u106 Z2250 106) 108),Z3384⟩,⟨⟨(R Z748 u16 16),Z4139,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1533,Z2570,Z3608⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1036,Z1774,Z2803⟩,⟨⟨Z402,(R Z3980 u127 127),Z402,Z402⟩,Z1205,(R u101 Z1986 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4069,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1425,(R u101 Z2322 101),Z3434⟩,⟨⟨Z817,(R Z4160 u127 127),Z817,Z817⟩,Z1556,(R Z2642 u123 123),Z3649⟩⟩,⟨⟨⟨Z158,Z3910,Z158,Z158⟩,(R u85 Z1066 85),(R Z1844 u44 44),Z2859⟩,⟨⟨Z459,Z4007,Z459,Z459⟩,Z1227,Z2023,Z3303⟩,⟨⟨(R Z668 u69 69),Z4088,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u21 Z1455 21),Z2379,Z3501⟩,⟨Z903,Z1582,Z2664,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,Z967,Z1653,Z2693⟩,⟨⟨Z285,Z3940,Z285,Z285⟩,Z1128,(R u101 Z1898 101),(R u121 Z2943 121)⟩,⟨⟨Z515,Z4032,Z515,Z515⟩,Z1315,(R u108 (R u106 Z2147 106) 108),Z3331⟩,⟨⟨Z718,Z4125,Z718,Z718⟩,Z1515,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3550⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1011 u28 28),(R Z1737 u42 42),Z2776⟩,⟨⟨Z334,Z3962,Z334,Z334⟩,(R u85 Z1170 85),(R u101 Z1941 101),(R u108 Z3097 108)⟩,⟨⟨Z555,Z4056,Z555,Z555⟩,Z1373,(R u108 (R u106 Z2261 106) 108),Z3399⟩,⟨⟨Z756,Z4144,Z756,Z756⟩,Z1539,Z2586,Z3614⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1040,Z1801,Z2814⟩,⟨⟨Z406,Z3987,Z406,Z406⟩,Z1215,(R u101 Z1996 101),Z3198⟩,⟨⟨Z618,Z4073,Z618,Z618⟩,Z1430,Z2333,Z3446⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4164 u127 127),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1560,Z2647,Z3654⟩⟩,⟨⟨⟨Z173,Z3921,Z173,Z173⟩,Z1076,(R u108 Z1859 108),(R Z2885 u64 64)⟩,⟨⟨Z471,Z4012,Z471,Z471⟩,Z1232,Z2030,Z3309⟩,⟨⟨Z677,Z4098,Z677,Z677⟩,(R u85 Z1481 85),Z2386,Z3509⟩,⟨Z921,Z1591,Z2674,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3810,(R u65 Z31 65),(R u65 Z31 65)⟩,Z972,Z1657,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z290,Z3945,Z290,Z290⟩,(R u21 Z1132 21),(R u37 Z1907 37),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z519,Z4038,Z519,Z519⟩,Z1328,(R (R u106 Z2168 106) u122 122),Z3341⟩,⟨⟨Z722,Z4129,Z722,Z722⟩,Z1519,Z2537,Z3569⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1015 u28 28),Z1754,Z2792⟩,⟨⟨(R Z374 u16 16),Z3968,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1191,(R u37 Z1961 37),(R u121 Z3138 121)⟩,⟨⟨Z560,Z4060,Z560,Z560⟩,(R Z1390 u123 123),(R u37 Z2278 37),Z3418⟩,⟨⟨Z772,Z4150,Z772,Z772⟩,Z1543,(R Z2592 u122 122),Z3618⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1048 21),Z1813,Z2829⟩,⟨⟨(R u65 Z434 65),Z3993,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1219,(R u101 Z2000 101),(R Z3206 u122 122)⟩,⟨⟨(R Z644 u5 5),Z4077,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1436,(R Z2354 u42 42),Z3454⟩,⟨(R u85 (R u65 Z873 65) 85),Z1569,Z2655,Z3661⟩⟩,⟨⟨⟨Z178,Z3925,Z178,Z178⟩,(R u21 Z1081 21),(R u37 Z1875 37),Z2894⟩,⟨⟨Z491,Z4017,Z491,Z491⟩,(R u121 Z1274 121),Z2053,(R Z3315 u127 127)⟩,⟨⟨Z690,(R Z4102 u127 127),Z690,Z690⟩,(R u85 Z1493 85),Z2390,Z3515⟩,⟨Z925,Z1608,Z2678,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3817,(R u1 Z37 1),(R u1 Z37 1)⟩,Z983,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z305,Z3951,Z305,Z305⟩,Z1154,(R u37 Z1911 37),(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z538,Z4046,Z538,Z538⟩,(R Z1338 u122 122),(R u108 Z2201 108),Z3376⟩,⟨⟨Z743,Z4133,Z743,Z743⟩,Z1527,(R (R Z2562 u49 49) u58 58),Z3598⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3862,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1024,Z1761,Z2796⟩,⟨⟨Z393,Z3973,Z393,Z393⟩,Z1199,(R u37 Z1971 37),Z3178⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4064 u127 127),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1421,(R u101 Z2310 101),Z3427⟩,⟨⟨Z776,Z4156,Z776,Z776⟩,Z1547,Z2630,Z3633⟩⟩,⟨⟨⟨Z149,Z3903,Z149,Z149⟩,(R u21 (R Z1059 u5 5) 21),(R Z1839 u44 44),Z2842⟩,⟨⟨(R u65 Z446 65),Z4000,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1223,Z2017,Z3231⟩,⟨⟨Z650,Z4083,Z650,Z650⟩,Z1445,(R u106 Z2372 106),Z3491⟩,⟨Z896,Z1576,Z2660,Z3668⟩⟩,⟨⟨⟨Z183,Z3930,Z183,Z183⟩,(R u85 Z1104 85),(R u37 Z1882 37),Z2908⟩,⟨⟨(R u106 Z501 106),Z4021,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1288,(R u121 (R u106 Z2093 106) 121),Z3321⟩,⟨⟨(R Z695 u16 16),Z4107,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1504,Z2421,Z3522⟩,⟨Z931,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2682,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,Z941,Z1648,Z2688⟩,⟨⟨(R Z270 u5 5),Z3937,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1110 85),(R u101 Z1894 101),(R u121 Z2940 121)⟩,⟨⟨Z506,Z4028,Z506,Z506⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u121 Z2109 121),Z3326⟩,⟨⟨Z706,Z4112,Z706,Z706⟩,Z1512,Z2437,Z3546⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1001,Z1724,Z2768⟩,⟨⟨Z331,Z3958,Z331,Z331⟩,(R u85 Z1167 85),(R u101 Z1937 101),Z3052⟩,⟨⟨Z550,Z4052,Z550,Z550⟩,(R (R Z1362 u25 25) u28 28),(R u108 (R u106 Z2251 106) 108),Z3385⟩,⟨⟨(R Z749 u16 16),(R Z4140 u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1536,Z2573,Z3609⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1037,Z1791,Z2804⟩,⟨⟨Z403,Z3982,Z403,Z403⟩,Z1206,(R u101 Z1987 101),Z3187⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4070,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1427,Z2325,Z3436⟩,⟨⟨Z825,(R Z4161 u127 127),Z825,Z825⟩,Z1557,(R Z2644 u123 123),Z3651⟩⟩,⟨⟨⟨Z159,Z3915,Z159,Z159⟩,(R u85 Z1068 85),(R u108 Z1846 108),(R Z2880 u64 64)⟩,⟨⟨Z460,Z4008,Z460,Z460⟩,Z1228,Z2025,Z3305⟩,⟨⟨(R Z669 u69 69),Z4090,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u21 Z1461 21),Z2382,Z3503⟩,⟨Z906,Z1584,Z2665,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,Z1654,Z2694⟩,⟨⟨Z286,Z3941,Z286,Z286⟩,Z1129,(R u101 (R Z1904 u69 69) 101),(R u121 Z2944 121)⟩,⟨⟨Z516,(R Z4033 u127 127),Z516,Z516⟩,Z1319,(R u108 (R u106 Z2154 106) 108),Z3333⟩,⟨⟨Z719,Z4126,Z719,Z719⟩,Z1516,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3564⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1012,Z1750,Z2777⟩,⟨⟨Z335,Z3963,Z335,Z335⟩,Z1182,Z1957,(R u108 Z3098 108)⟩,⟨⟨Z556,Z4057,Z556,Z556⟩,Z1375,(R u108 (R u106 Z2263 106) 108),Z3412⟩,⟨⟨Z762,Z4145,Z762,Z762⟩,Z1540,(R Z2588 u122 122),Z3615⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1041,Z1808,Z2815⟩,⟨⟨(R u1 Z408 1),Z3988,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1216,(R u101 Z1997 101),Z3200⟩,⟨⟨(R Z639 u5 5),Z4074,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1431,Z2343,Z3447⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4165,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1561,Z2650,Z3656⟩⟩,⟨⟨⟨Z174,Z3922,Z174,Z174⟩,(R u21 Z1077 21),Z1867,Z2887⟩,⟨⟨Z473,Z4014,Z473,Z473⟩,(R u121 Z1265 121),Z2031,(R Z3311 u127 127)⟩,⟨⟨Z681,Z4099,Z681,Z681⟩,(R u85 Z1482 85),Z2387,Z3510⟩,⟨Z922,Z1596,Z2675,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3811,(R u65 Z32 65),(R u65 Z32 65)⟩,Z979,Z1658,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z291,Z3946,Z291,Z291⟩,(R u21 Z1133 21),(R u37 Z1908 37),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z520,Z4040,Z520,Z520⟩,Z1331,Z2170,Z3372⟩,⟨⟨Z723,Z4130,Z723,Z723⟩,Z1520,Z2541,Z3570⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1016,(R u106 Z1755 106),Z2793⟩,⟨⟨(R Z375 u16 16),Z3969,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1193,(R u37 Z1962 37),(R u121 Z3150 121)⟩,⟨⟨Z561,Z4061,Z561,Z561⟩,(R Z1391 u123 123),(R u37 Z2285 37),Z3422⟩,⟨⟨Z773,Z4151,Z773,Z773⟩,Z1544,(R Z2593 u122 122),Z3619⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1049 21),Z1814,Z2832⟩,⟨⟨(R u65 Z437 65),Z3994,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1220,Z2009,(R Z3207 u122 122)⟩,⟨⟨Z645,(R Z4078 u127 127),Z645,Z645⟩,Z1438,(R u106 Z2361 106),Z3458⟩,⟨(R u85 (R u65 Z875 65) 85),Z1571,Z2657,Z3663⟩⟩,⟨⟨⟨Z179,Z3926,Z179,Z179⟩,(R u21 Z1082 21),(R u37 Z1876 37),Z2897⟩,⟨⟨(R u106 Z492 106),Z4018,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u121 Z1277 121),Z2056,Z3317⟩,⟨⟨(R Z692 u16 16),Z4104,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1500,Z2391,Z3517⟩,⟨Z927,(R (R Z1627 u16 16) u28 28),Z2679,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3818,(R u1 Z39 1),(R u1 Z39 1)⟩,Z985,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z308,Z3952,Z308,Z308⟩,(R u85 Z1156 85),(R u37 Z1913 37),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z541,Z4047,Z541,Z541⟩,(R Z1339 u122 122),(R u108 Z2203 108),Z3378⟩,⟨⟨(R Z745 u16 16),Z4136,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1529,(R (R Z2563 u49 49) u58 58),Z3599⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3863,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1026,Z1765,Z2797⟩,⟨⟨Z396,Z3977,Z396,Z396⟩,Z1200,(R u37 Z1972 37),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4065,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1422,(R u101 Z2316 101),Z3428⟩,⟨⟨Z805,Z4157,Z805,Z805⟩,Z1550,Z2636,Z3635⟩⟩,⟨⟨⟨Z150,Z3906,Z150,Z150⟩,(R u85 Z1060 85),(R Z1840 u44 44),Z2851⟩,⟨⟨(R u65 Z447 65),Z4001,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1224,Z2019,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z651,Z4084,Z651,Z651⟩,Z1446,(R u106 Z2373 106),Z3496⟩,⟨Z898,Z1578,Z2661,Z3670⟩⟩,⟨⟨⟨Z189,Z3931,Z189,Z189⟩,(R u85 Z1106 85),(R u37 (R Z1888 u5 5) 37),Z2909⟩,⟨⟨Z502,Z4022,Z502,Z502⟩,Z1305,(R u121 (R u106 Z2096 106) 121),Z3322⟩,⟨⟨(R Z697 u16 16),Z4108,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1506,Z2426,Z3524⟩,⟨Z932,Z1636,Z2683,Z3752⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
