import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s2475458 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 12885991488) (lf 286739) (lf 286739)) (lf 58827831894059) (lf 55530505183301) (lf 62129722712141)) (node (node (lf 139273) (lf 1187940) (lf 139273) (lf 139273)) (lf 12282405043) (lf 15906480325) (lf 1040505)) (node (node (lf 119307817394325) (lf 119859250413626) (lf 119307817394325) (lf 119307817394325)) (lf 106115288719513) (lf 16711885001) (lf 3350935)) (node (lf 12953329817) (lf 35738356244535) (lf 1153043565163249872) (lf 3490121))) (node (node (node (lf 565253) (lf 1187847) (lf 565253) (lf 565253)) (lf 3288703019) (lf 57730333745223) (lf 1135039063399416012)) (node (node (lf 10403111059) (lf 109961363914776) (lf 10403111059) (lf 10403111059)) (lf 103916265447603) (lf 8781650092566125297862) (lf 208915598770268)) (node (node (lf 102814874558611) (lf 13422461000) (lf 102814874558611) (lf 102814874558611)) (lf 9150449853405433495704) (lf 999920078253867162) (lf 3260687)) (node (lf 55528357437477) (lf 105015911309487) (lf 1603340847750348836) (lf 3514795))) (node (node (node (lf 7379382255801213173892) (lf 1106004) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707709976289488486564) (lf 1663051) (lf 16175194319)) (node (node (lf 99516339626131) (lf 11275108392) (lf 99516339626131) (lf 99516339626131)) (lf 105015642742935) (lf 14698569923) (lf 141304358887615)) (node (node (lf 10805813403) (lf 128657491050586) (lf 10805813403) (lf 10805813403)) (lf 35738222026797) (lf 16980353181) (lf 3424553)) (node (lf 100617059377319) (lf 11806208975238779568160) (lf 62129454227529) (lf 3539313))) (node (node (node (lf 385041) (lf 11274616849) (lf 385041) (lf 385041)) (lf 35737416605737) (lf 1053962173398221003) (lf 13577312605488510795824)) (node (node (lf 12282224791) (lf 138550545711156) (lf 12282224791) (lf 12282224791)) (lf 66524279136281) (lf 122060287918278) (lf 141304224751857)) (node (node (lf 10671579287) (lf 139654083887216) (lf 10671579287) (lf 10671579287)) (lf 139100906021045) (lf 14967070879) (lf 3359035)) (node (lf 89464347826477860678565896) (lf 9445602263833815416992) (lf 136905372803241) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 14630821978) (lf 1335429) (lf 1335429)) (lf 96218878664867) (lf 109964384813188) (lf 68726792478765)) (node (node (lf 1187977) (lf 16107315312) (lf 1187977) (lf 1187977)) (lf 12550856883) (lf 5436465223) (lf 1693419987324829752)) (node (node (lf 7969822190145161576596) (lf 136351925076026) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297241) (lf 1794139) (lf 3514795)) (node (lf 2885984291) (lf 69823350956079) (lf 1153043564894748832) (lf 3178833))) (node (node (node (lf 1613957) (lf 11274616839) (lf 1613957) (lf 1613957)) (lf 4094009381) (lf 99135754527527676485877828) (lf 1135039063399170220)) (node (node (lf 1220629) (lf 128653061865496) (lf 1220629) (lf 1220629)) (lf 846777897163571348) (lf 12396716465226540220432) (lf 1711436585126035516)) (node (node (lf 120407194820755) (lf 131954818023496) (lf 120407194820755) (lf 120407194820755)) (lf 1414164371881811994) (lf 1810525) (lf 3522835)) (node (lf 95119098552483) (lf 140200551866527) (lf 16040927431) (lf 3457381))) (node (node (node (lf 630801) (lf 15704342535) (lf 630801) (lf 630801)) (lf 11879702695) (lf 12175256455500821782594) (lf 17114718443)) (node (node (lf 810733704834072708) (lf 138549740404776) (lf 810733704834072708) (lf 810733704834072708)) (lf 855785096552431766) (lf 1531272257522401300) (lf 140754603065534)) (node (node (lf 10805813397) (lf 139652607492186) (lf 10805813397) (lf 10805813397)) (lf 68723570860077) (lf 1576329145188204574) (lf 3162411)) (node (lf 11745419427) (lf 106115691389105) (lf 57731139051561) (lf 3449251))) (node (node (node (lf 9961593105864873607174) (lf 12214255633) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 91882494582086001678942224) (lf 5436448837) (lf 132507192074449)) (node (node (lf 84628054252200188107210772) (lf 109963377180726) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 31339638497305) (lf 122059885166742) (lf 141304224686273)) (node (lf 14966579351) (lf 106115557138589) (lf 17114587295) (lf 3350935)) (node (lf 128104984289445) (lf 13356277955) (lf 1630363545496281162) (lf 1106053)))) (node (node (node (node (lf 1597575) (lf 15704563818) (lf 1597575) (lf 1597575)) (lf 129205167038635) (lf 13490512067) (lf 68726792429613)) (node (node (lf 1204243) (lf 16912621692) (lf 1204243) (lf 1204243)) (lf 12550824083) (lf 14027448523) (lf 140754200363224)) (node (node (lf 1269787) (lf 12885590080) (lf 1269787) (lf 1269787)) (lf 101716973658265) (lf 52232909840411) (lf 3195149)) (node (lf 12013854883) (lf 106115691405487) (lf 1859747) (lf 3424597))) (node (node (node (lf 581639) (lf 12214255623) (lf 581639) (lf 581639)) (lf 12684992683) (lf 128106595147973) (lf 62129856929839)) (node (node (lf 46732801122323) (lf 139648178307096) (lf 46732801122323) (lf 46732801122323)) (lf 1499191) (lf 16174948559) (lf 140754468831420)) (node (node (lf 981871590655615122) (lf 14630469716) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911211163) (lf 68725718556749) (lf 3408153)) (node (lf 774711505958748292) (lf 9371810785588751548590) (lf 16040648871) (lf 3391851))) (node (node (node (lf 1679505) (lf 16643981319) (lf 1679505) (lf 1679505)) (lf 12819226795) (lf 129206375243971) (lf 140203773485231)) (node (node (lf 10256632915856606773254) (lf 105565196386356) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 31339772813353) (lf 14564352151) (lf 141304359002353)) (node (node (lf 14832345237) (lf 16912449636) (lf 14832345237) (lf 14832345237)) (lf 68723839311901) (lf 14967070879) (lf 3211569)) (node (lf 1384489) (lf 141300197728441) (lf 66527500509225) (lf 3187075))) (node (node (node (lf 1302663) (lf 12886089792) (lf 1302663) (lf 1302663)) (lf 132504104607919) (lf 14027432139) (lf 8892402629997261095088)) (node (node (lf 88520954929301) (lf 128655075131446) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023593) (lf 66526426865689) (lf 17249018049)) (node (lf 35736342749209) (lf 139100905971885) (lf 14967054545) (lf 3473729)) (node (lf 6789194545579406164104) (lf 13624729795) (lf 1071986469458690250) (lf 10201636888)))) (node (node (node (node (lf 873787397950718084) (lf 16644087928) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167022243) (lf 13893165251) (lf 139104127639757)) (node (node (lf 10134659219) (lf 98966247473176) (lf 10134659219) (lf 10134659219)) (lf 1387141674337476628) (lf 16040714443) (lf 1153058409375531192)) (node (node (lf 50031738740763) (lf 131954281152576) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184553) (lf 122610379350227) (lf 3326221)) (node (lf 29139809902627) (lf 106115691372703) (lf 59930162274341) (lf 3359067))) (node (node (node (lf 1630343) (lf 12886007872) (lf 1630343) (lf 1630343)) (lf 15906250925) (lf 7969930299079227113608) (lf 140203907735787)) (node (node (lf 46732801187861) (lf 105564391079976) (lf 46732801187861) (lf 46732801187861)) (lf 105015777091735) (lf 8855378520966094717072) (lf 1153060608667254972)) (node (node (lf 1286173) (lf 16643981396) (lf 1286173) (lf 1286173)) (lf 846779546229620890) (lf 14832853149) (lf 3162395)) (node (lf 1368103) (lf 9371806279240076607646) (lf 130857454583974) (lf 3408241))) (node (node (node (lf 1679517) (lf 17046683655) (lf 1679517) (lf 1679517)) (lf 16040583343) (lf 129207314800843) (lf 1974385)) (node (node (lf 10671562903) (lf 12080414772) (lf 10671562903) (lf 10671562903)) (lf 35737953558553) (lf 14967005383) (lf 141304358969537)) (node (node (lf 6375596055) (lf 138554169589866) (lf 6375596055) (lf 6375596055)) (lf 106115557187757) (lf 17114587343) (lf 3473717)) (node (lf 89464347826477860678582308) (lf 9445602264933595545776) (lf 16712016073) (lf 3416479))) (node (node (node (lf 1695903) (lf 1187924) (lf 1695903) (lf 1695903)) (lf 132504104607913) (lf 14027432133) (lf 1859795)) (node (node (lf 101715631349911) (lf 139650191573046) (lf 101715631349911) (lf 101715631349911)) (lf 101717107974313) (lf 1777817) (lf 3195139)) (node (lf 12953329823) (lf 9298023808194401697948) (lf 14832836817) (lf 3457347)) (node (lf 8560118009301034107016) (lf 46734143692867) (lf 1071985919098699946) (lf 12214255621))))) (node (node (node (node (node (lf 548899) (lf 13422862408) (lf 548899) (lf 548899)) (lf 58827831861283) (lf 55531042054213) (lf 68726792478821)) (node (node (lf 270353) (lf 15704342545) (lf 270353) (lf 270353)) (lf 12550840499) (lf 15906611405) (lf 991287)) (node (node (lf 119309428007061) (lf 12483067962) (lf 119309428007061) (lf 119309428007061)) (lf 136902151184567) (lf 14564270233) (lf 3416479)) (node (lf 7084274890716363292816) (lf 35738356244511) (lf 999920078052524192) (lf 3539273))) (node (node (node (lf 1122437) (lf 1187975) (lf 1122437) (lf 1122437)) (lf 3020251173) (lf 48933703852101) (lf 1135039063399415980)) (node (node (lf 12013723795) (lf 10201235480) (lf 12013723795) (lf 12013723795)) (lf 103916265447573) (lf 1712209) (lf 208915598770236)) (node (node (lf 120407060603027) (lf 119860189937736) (lf 120407060603027) (lf 120407060603027)) (lf 9150449853405299277976) (lf 999920078253801626) (lf 3293455)) (node (lf 55528894308389) (lf 105015911309471) (lf 13134568226422339960868) (lf 3375461))) (node (node (node (lf 7379454313395251101828) (lf 14630838362) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719403) (lf 58829979623499) (lf 16175194287)) (node (node (lf 99516339658901) (lf 128654135607336) (lf 99516339658901) (lf 99516339658901)) (lf 855785096552530086) (lf 14698569875) (lf 141304358756543)) (node (node (lf 10537361557) (lf 131956025983066) (lf 10537361557) (lf 10537361557)) (lf 35738222026781) (lf 1135028616763637916) (lf 3457321)) (node (lf 11745435815) (lf 11806208975238511067168) (lf 62129454227497) (lf 3252619))) (node (node (node (lf 647185) (lf 11275477032) (lf 647185) (lf 647185)) (lf 62126769446957) (lf 1053962173263995074) (lf 13577312605488242360368)) (node (node (lf 6715326495144419672198) (lf 139650057355316) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953542185) (lf 122060287918230) (lf 17249050873)) (node (node (lf 12819095707) (lf 138555109113976) (lf 12819095707) (lf 12819095707)) (lf 139100906021037) (lf 140202699612367) (lf 3391803)) (node (lf 97318121824421) (lf 1597507) (lf 136904835670185) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 819205) (lf 1597573) (lf 1597573)) (lf 129204361732267) (lf 112163408068740) (lf 68727060930661)) (node (node (lf 1319057) (lf 16643981329) (lf 1319057) (lf 1319057)) (lf 12282388643) (lf 6376005711) (lf 141303956185305)) (node (node (lf 7969822186296669536392) (lf 138550948364346) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288703145) (lf 52233044189259) (lf 3547567)) (node (lf 11208532131) (lf 69823350956063) (lf 1153042465383121056) (lf 3211601))) (node (node (node (lf 73735) (lf 11275395112) (lf 73735) (lf 73735)) (lf 90673421238059478307651620) (lf 99135754527523827993837576) (lf 1957999)) (node (node (lf 29138736029715) (lf 131951596797976) (lf 29138736029715) (lf 29138736029715)) (lf 828761849185206420) (lf 14027448525) (lf 141304224653533)) (node (node (lf 120409073901723) (lf 136352864600136) (lf 120409073901723) (lf 120409073901723)) (lf 1414163272302936090) (lf 51133398294605) (lf 3227925)) (node (lf 99517145063587) (lf 140200551833775) (lf 16040927399) (lf 3506533))) (node (node (node (lf 9887797121271134814212) (lf 15704580202) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819243183) (lf 12175328513094859710530) (lf 16040943823)) (node (node (lf 810733705035423876) (lf 139649252048936) (lf 810733705035423876) (lf 810733705035423876)) (lf 855784546461073558) (lf 1531274456545656852) (lf 140754602934462)) (node (node (lf 12684894365) (lf 15704342628) (lf 12684894365) (lf 12684894365)) (lf 68723570860061) (lf 1827035) (lf 3195179)) (node (lf 12282290339) (lf 141300197744825) (lf 66528037642313) (lf 3473785))) (node (node (node (lf 1302673) (lf 12215001142) (lf 1302673) (lf 1302673)) (lf 106114751783085) (lf 7315497029) (lf 141303419347177)) (node (node (lf 84628054252196339615170568) (lf 12214501430) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524279119913) (lf 1777753) (lf 17249050817)) (node (lf 14966841503) (lf 139101174472885) (lf 14967087321) (lf 3375425)) (node (lf 128105521160357) (lf 13624713411) (lf 1630363545496281130) (lf 1187845)))) (node (node (node (node (lf 1335443) (lf 16107044869) (lf 1335443) (lf 1335443)) (lf 102816082649251) (lf 13893181639) (lf 139104396091627)) (node (node (lf 1543675923) (lf 17046683665) (lf 1543675923) (lf 1543675923)) (lf 6863008549520194945170) (lf 14966989007) (lf 140754200363192)) (node (node (lf 50029859676187) (lf 119859653066816) (lf 50029859676187) (lf 50029859676187)) (lf 136901614280873) (lf 1558297154291458122) (lf 3244301)) (node (lf 15235113123) (lf 106115691405471) (lf 15772442819) (lf 3473749))) (node (node (node (lf 1122439) (lf 12214919222) (lf 1122439) (lf 1122439)) (lf 15906218155) (lf 128107668906183) (lf 69826572574799)) (node (node (lf 29139004497941) (lf 98967321215016) (lf 29139004497941) (lf 29139004497941)) (lf 34638307581975) (lf 14027432137) (lf 140754468700348)) (node (node (lf 981886983952629915) (lf 819284) (lf 981886983952629915) (lf 981886983952629915)) (lf 855787295844221098) (lf 68725718556701) (lf 3424537)) (node (lf 810740302977712260) (lf 9371810785588751548574) (lf 130857454813382) (lf 3457387))) (node (node (node (lf 1286277) (lf 16644104312) (lf 1286277) (lf 1286277)) (lf 16040452267) (lf 129207314784459) (lf 17114718415)) (node (node (lf 100615582834835) (lf 109963242962996) (lf 100615582834835) (lf 100615582834835)) (lf 31339772813337) (lf 14967054535) (lf 17249067261)) (node (node (lf 14832607389) (lf 17046683748) (lf 14832607389) (lf 14832607389)) (lf 68723570810925) (lf 1827023) (lf 3375413)) (node (lf 26940786663461) (lf 141300197728417) (lf 16712081641) (lf 3219847))) (node (node (node (lf 1433735) (lf 13422362641) (lf 1433735) (lf 1433735)) (lf 106114751766697) (lf 13758980293) (lf 9445818464107209818288)) (node (node (lf 84122774184073) (lf 131953610063926) (lf 84122774184073) (lf 84122774184073)) (lf 66524816023577) (lf 66526426767385) (lf 17248952513)) (node (lf 35736342732825) (lf 139100905971869) (lf 17248805081) (lf 3506497)) (node (lf 8560081976655523119240) (lf 15235342531) (lf 1071986469458690218) (lf 11275378728)))) (node (node (node (node (lf 1089541) (lf 16912523388) (lf 1089541) (lf 1089541)) (lf 837765199746654370) (lf 1630403) (lf 139104127639725)) (node (node (lf 10403094675) (lf 100065759117336) (lf 10403094675) (lf 10403094675)) (lf 1387139475112755220) (lf 14966972615) (lf 1153058409375531192)) (node (node (lf 50031738707987) (lf 136352327729216) (lf 50031738707987) (lf 50031738707987)) (lf 136902151184537) (lf 122610379350219) (lf 3162383)) (node (lf 55528088969251) (lf 140200686117047) (lf 1603340847951945796) (lf 3391835))) (node (node (node (lf 40134926082057) (lf 13422362631) (lf 40134926082057) (lf 40134926082057)) (lf 12684992677) (lf 8560262138234951729288) (lf 132507192090831)) (node (node (lf 83418980732527781374738436) (lf 109962437656616) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 101717107859607) (lf 1794259) (lf 2089087)) (node (node (lf 6241361947) (lf 16912449620) (lf 6241361947) (lf 6241361947)) (lf 855786745484361882) (lf 139103053766861) (lf 3309861)) (node (lf 10846928735012479320070) (lf 1581121) (lf 130857051930790) (lf 3441009))) (node (node (node (lf 1679533) (lf 17046757502) (lf 1679533) (lf 1679533)) (lf 8781505959783715651750) (lf 129207314768067) (lf 13577312605488510992464)) (node (node (lf 12282175639) (lf 128654940913716) (lf 12282175639) (lf 12282175639)) (lf 66524816023607) (lf 14967005335) (lf 17249067249)) (node (node (lf 10805829787) (lf 139653681234026) (lf 10805829787) (lf 10805829787)) (lf 106115557187741) (lf 17114587295) (lf 3506485)) (node (lf 89464347790445215167578120) (lf 9445602264933595545760) (lf 16712016041) (lf 3441021))) (node (node (node (lf 1695919) (lf 14630469649) (lf 1695919) (lf 1695919)) (lf 7084346957107568115856) (lf 14832771277) (lf 1859763)) (node (node (lf 101715094462601) (lf 105565599039546) (lf 101715094462601) (lf 101715094462601)) (lf 101717107974297) (lf 16711885001) (lf 3219847)) (node (lf 106113677893785) (lf 9298023808194401632412) (lf 17248788697) (lf 3408201)) (node (lf 1400875) (lf 55530236715075) (lf 1941613) (lf 12214902838))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1089620) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994520702001000833058) (lf 55531042086981) (lf 59930565189709)) (node (node (lf 401425) (lf 15704662122) (lf 401425) (lf 401425)) (lf 12148170915) (lf 1695823) (lf 1040439)) (node (node (lf 6789122479188201341064) (lf 128655343566906) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107875993) (lf 16711884953) (lf 3449251)) (node (lf 1335331) (lf 69823350956091) (lf 1153043565163249824) (lf 3162443))) (node (node (node (lf 1220741) (lf 10200743943) (lf 1220741) (lf 1220741)) (lf 7315234859) (lf 57730333810761) (lf 1080994218401956012)) (node (node (lf 14161240211) (lf 119856968712216) (lf 14161240211) (lf 14161240211)) (lf 103915996881045) (lf 62127843418185) (lf 208915598639164)) (node (node (lf 120409073885339) (lf 13422592072) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 990912328639266970) (lf 3326223)) (node (lf 55528894341157) (lf 140200551866551) (lf 15638225095) (lf 3391845))) (node (node (node (lf 237585) (lf 819207) (lf 237585) (lf 237585)) (lf 4228243499) (lf 58829979639883) (lf 140203907735759)) (node (node (lf 702645114753925252) (lf 131952670539816) (lf 702645114753925252) (lf 702645114753925252)) (lf 855785096552530070) (lf 1531274456747122756) (lf 140203773386943)) (node (node (lf 12684861595) (lf 136354072559706) (lf 12684861595) (lf 12684861595)) (lf 68723839311931) (lf 1826911) (lf 3506473)) (node (lf 12282306727) (lf 11806208974138999439392) (lf 66527500738633) (lf 3408249))) (node (node (node (lf 385055) (lf 12080021521) (lf 385055) (lf 385055)) (lf 62126769446953) (lf 5167996997) (lf 13577312604388730732592)) (node (node (lf 1253401) (lf 102266795671606) (lf 1253401) (lf 1253401)) (lf 35737953542169) (lf 118761350283414) (lf 141304224751809)) (node (node (lf 14966579355) (lf 139654620758136) (lf 14966579355) (lf 14966579355)) (lf 139100906021021) (lf 140202699612319) (lf 3440955)) (node (lf 128105521160359) (lf 5033730115) (lf 1117024664621220008) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 1089636) (lf 1204359) (lf 1204359)) (lf 102815948431523) (lf 112163609419908) (lf 68727060930605)) (node (node (lf 1450129) (lf 16644186232) (lf 1450129) (lf 1450129)) (lf 12282388627) (lf 6375989323) (lf 141303956185273)) (node (node (lf 7969822190145161576584) (lf 139650460008506) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288703129) (lf 52233044189211) (lf 3383707)) (node (lf 11476967587) (lf 69823216705591) (lf 1925347) (lf 3342673))) (node (node (node (lf 188423) (lf 12080021511) (lf 188423) (lf 188423)) (lf 11879686315) (lf 99135754527527676485877768) (lf 69826572574827)) (node (node (lf 46730922074131) (lf 136349643374616) (lf 46730922074131) (lf 46730922074131)) (lf 846776247694688404) (lf 14027448521) (lf 139104127525053)) (node (node (lf 120409073868947) (lf 138551887888456) (lf 120409073868947) (lf 120409073868947)) (lf 1414164371814563866) (lf 68725718605909) (lf 3277077)) (node (lf 99517413499043) (lf 140200551833759) (lf 15637995687) (lf 3539301))) (node (node (node (lf 1286289) (lf 16107044871) (lf 1286289) (lf 1286289)) (lf 16040468655) (lf 120410416455883) (lf 16040943791)) (node (node (lf 1237015) (lf 100067638165556) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 12544200349672429617172) (lf 140203706269886)) (node (node (lf 14832378013) (lf 16107044964) (lf 14832378013) (lf 14832378013)) (lf 68723839311925) (lf 14967070927) (lf 3309867)) (node (lf 12282355879) (lf 106115557171377) (lf 66528037642281) (lf 3506553))) (node (node (node (lf 1433745) (lf 12482723857) (lf 1433745) (lf 1433745)) (lf 132503030849709) (lf 7315628109) (lf 9445818464107210014928)) (node (node (lf 84628054252200188107210760) (lf 119858981978166) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524279119897) (lf 66526426865737) (lf 17249018097)) (node (lf 8191210140627843104918) (lf 139101174472877) (lf 14967087313) (lf 3408193)) (node (lf 128104447385737) (lf 14161584323) (lf 131407546245323) (lf 1089553)))) (node (node (node (node (lf 1597587) (lf 16107217008) (lf 1597587) (lf 1597587)) (lf 129204361715875) (lf 13893181639) (lf 132507057873101)) (node (node (lf 1812111379) (lf 17046839422) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 16040730831) (lf 140754200232120)) (node (node (lf 32437539397651) (lf 12885721152) (lf 32437539397651) (lf 32437539397651)) (lf 136901614280857) (lf 1558297154291458074) (lf 3260685)) (node (lf 8338730055520019054755) (lf 140200686117051) (lf 15772442787) (lf 3490133))) (node (node (node (lf 1237127) (lf 12483354682) (lf 1237127) (lf 1237127)) (lf 11879686309) (lf 128107668906181) (lf 69826572574767)) (node (node (lf 46731190542357) (lf 100066832859176) (lf 46731190542357) (lf 46731190542357)) (lf 11437260579666835849238) (lf 16174948557) (lf 1153060608667254972)) (node (node (lf 981886983818403986) (lf 15704342612) (lf 981886983818403986) (lf 981886983818403986)) (lf 855787295844221082) (lf 14832853197) (lf 3490073)) (node (lf 810742502000967812) (lf 9371810785588751483038) (lf 130857454813350) (lf 3285391))) (node (node (node (lf 1417349) (lf 16912449543) (lf 1417349) (lf 1417349)) (lf 12819226791) (lf 120410416439491) (lf 17114718383)) (node (node (lf 10268893331) (lf 12080283700) (lf 10268893331) (lf 10268893331)) (lf 66524279136309) (lf 14967054487) (lf 141304359002305)) (node (node (lf 8117414157133615939732) (lf 131957099724906) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570810909) (lf 2089183) (lf 3391797)) (node (lf 26940786647049) (lf 106115288670369) (lf 16175145161) (lf 3375485))) (node (node (node (lf 1695879) (lf 13422960712) (lf 1695879) (lf 1695879)) (lf 132503030833321) (lf 14832738507) (lf 9445818464106941382832)) (node (node (lf 101715094462613) (lf 136351656640566) (lf 101715094462613) (lf 101715094462613)) (lf 66524279021593) (lf 1777865) (lf 3162371)) (node (lf 10805829789) (lf 7084401006900703232156) (lf 17248805073) (lf 3522881)) (node (lf 8560118005452542083208) (lf 8338874188302428700867) (lf 1071986469458493610) (lf 12080021509)))) (node (node (node (node (lf 172037) (lf 17046683653) (lf 172037) (lf 172037)) (lf 1053937981860438178) (lf 1695943) (lf 139104396091597)) (node (node (lf 12013707411) (lf 102264782405656) (lf 12013707411) (lf 12013707411)) (lf 1387141674136010772) (lf 16040714439) (lf 2072701)) (node (node (lf 10404368998033204142098) (lf 138551351017536) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614182553) (lf 122610245066907) (lf 3211535)) (node (lf 55528894275619) (lf 140200686117039) (lf 1603340847951945764) (lf 3277151))) (node (node (node (lf 110512261243017) (lf 13422878792) (lf 110512261243017) (lf 110512261243017)) (lf 15906218149) (lf 8560262142083443769480) (lf 132507192090799)) (node (node (lf 83418980840616371454885892) (lf 11274977320) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 105015642841239) (lf 1728707) (lf 1720444884026638398)) (node (node (lf 4093878293) (lf 17046683732) (lf 4093878293) (lf 4093878293)) (lf 1548349) (lf 139103053766813) (lf 3211559)) (node (lf 100616656707747) (lf 96716463925156082222497824) (lf 1908841) (lf 3457393))) (node (node (node (lf 918828892453732484) (lf 10200743953) (lf 918828892453732484) (lf 918828892453732484)) (lf 1450033) (lf 981897982156300482) (lf 13577312605488510992432)) (node (node (lf 10671546515) (lf 131953475846196) (lf 10671546515) (lf 10671546515)) (lf 31339772715033) (lf 14161600663) (lf 141304358904001)) (node (node (lf 10805829783) (lf 136355548954736) (lf 10805829783) (lf 10805829783)) (lf 139101174472891) (lf 14967070927) (lf 3522869)) (node (lf 89464347826474012186542088) (lf 9445602264933595480224) (lf 15638012073) (lf 3473789))) (node (node (node (lf 927837191354318982) (lf 14630920282) (lf 927837191354318982) (lf 927837191354318982)) (lf 8855234388183685070992) (lf 15906513101) (lf 1728691)) (node (node (lf 119309428007063) (lf 109963645616186) (lf 119309428007063) (lf 119309428007063)) (lf 136901614297269) (lf 14564270233) (lf 3227907)) (node (lf 10805813401) (lf 9298023808193998979228) (lf 17248788689) (lf 3424585)) (node (lf 58827026571307) (lf 55531042021443) (lf 62129722712165) (lf 12483338298))))) (node (node (node (node (node (lf 1204357) (lf 14630469637) (lf 1204357) (lf 1204357)) (lf 10994736874783114616866) (lf 918844288368394372) (lf 59930565189677)) (node (node (lf 663569) (lf 16107044881) (lf 663569) (lf 663569)) (lf 12148170899) (lf 5436465227) (lf 2039929)) (node (node (lf 7969714099905612644488) (lf 131953878499386) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297257) (lf 136903761928345) (lf 3482023)) (node (lf 2617548835) (lf 69823350956087) (lf 1153043565163184288) (lf 3457357))) (node (node (node (lf 1351813) (lf 10201653272) (lf 1351813) (lf 1351813)) (lf 3288703013) (lf 48933703852041) (lf 1135037413930401964)) (node (node (lf 7748434236364146507923) (lf 10201366552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846777897163571364) (lf 12396576851988690042896) (lf 1711436585126035516)) (node (node (lf 102815008776339) (lf 128656283091016) (lf 102815008776339) (lf 102815008776339)) (lf 1414164371881812010) (lf 999919527894007962) (lf 3424531)) (node (lf 88255274378863047984037892) (lf 140200551866543) (lf 15638225063) (lf 3424613))) (node (node (node (lf 368657) (lf 1106020) (lf 368657) (lf 368657)) (lf 11879702699) (lf 58829979607107) (lf 140203907735727)) (node (node (lf 810731505810817156) (lf 136350717116456) (lf 810731505810817156) (lf 810731505810817156)) (lf 828762948696850582) (lf 1531274456747122708) (lf 140754603065566)) (node (node (lf 14832345243) (lf 138553095848026) (lf 14832345243) (lf 14832345243)) (lf 68723570860085) (lf 69825364451359) (lf 3522857)) (node (lf 100617059360931) (lf 141300197744829) (lf 66527500738601) (lf 3424633))) (node (node (node (lf 647199) (lf 12080783412) (lf 647199) (lf 647199)) (lf 91880723694654925561987088) (lf 6241755211) (lf 141303419363561)) (node (node (lf 84626873552489231146975240) (lf 105565330604086) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 66524816023605) (lf 122060287819926) (lf 17249050865)) (node (node (lf 12819095703) (lf 139654889193596) (lf 12819095703) (lf 12819095703)) (lf 106115557138605) (lf 17114587343) (lf 3522875)) (node (lf 97318121808009) (lf 1450199766641705027) (lf 1925227) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 15704342533) (lf 1335431) (lf 1335431)) (lf 129204227498147) (lf 1630279) (lf 68726792429645)) (node (node (lf 1712273) (lf 16912449553) (lf 1712273) (lf 1712273)) (lf 12550824099) (lf 7449862223) (lf 141303956054201)) (node (node (lf 7969822190145161560200) (lf 109964048269376) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184565) (lf 51133398212635) (lf 3178765)) (node (lf 11476983971) (lf 106115691405495) (lf 1859779) (lf 3391829))) (node (node (node (lf 319495) (lf 12080701492) (lf 319495) (lf 319495)) (lf 11611234469) (lf 99135754527527676485861384) (lf 62129856929871)) (node (node (lf 46731190509587) (lf 138548666662936) (lf 46731190509587) (lf 46731190509587)) (lf 846777897163456660) (lf 132505178595529) (lf 140754468831452)) (node (node (lf 837756402579759250) (lf 139651399532616) (lf 837756402579759250) (lf 837756402579759250)) (lf 105016045559979) (lf 51133398294557) (lf 3162391)) (node (lf 99517413531813) (lf 7084410014100092207262) (lf 16040878247) (lf 3359083))) (node (node (node (lf 1417361) (lf 16107233392) (lf 1417361) (lf 1417361)) (lf 11745452199) (lf 129206509478091) (lf 140203773485263)) (node (node (lf 30238650327059) (lf 102266661453876) (lf 30238650327059) (lf 30238650327059)) (lf 35737953558581) (lf 14564352199) (lf 141304359002361)) (node (node (lf 12684861589) (lf 16643981412) (lf 12684861589) (lf 12684861589)) (lf 68723839311917) (lf 17114587355) (lf 3457325)) (node (lf 6715398561535624495238) (lf 106115557171361) (lf 62129453998121) (lf 3539321))) (node (node (node (lf 1695889) (lf 12885426193) (lf 1695889) (lf 1695889)) (lf 106114751783081) (lf 100344827939109294114947140) (lf 9445818464107210014896)) (node (node (lf 84628054252200188107194376) (lf 12214632502) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35737953443865) (lf 48933972287513) (lf 141303956250817)) (node (lf 1318945) (lf 139101174472861) (lf 17248805085) (lf 3440961)) (node (lf 128105521225897) (lf 15235326147) (lf 131407546245291) (lf 1187973)))) (node (node (node (node (lf 1597603) (lf 16643981317) (lf 1597603) (lf 1597603)) (lf 129205167055019) (lf 1646791) (lf 132507057873069)) (node (node (lf 1234000593027235859) (lf 92369177608216) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1387141674337476644) (lf 13893198023) (lf 136904768684216)) (node (node (lf 50031738724379) (lf 128655746220096) (lf 50031738724379) (lf 50031738724379)) (lf 106115288604825) (lf 1558297154224209946) (lf 3293453)) (node (lf 1351717) (lf 106115691372719) (lf 57731139018789) (lf 3539285))) (node (node (node (lf 1368199) (lf 12885426183) (lf 1368199) (lf 1368199)) (lf 12685025453) (lf 8560262142083443769540) (lf 16175194347)) (node (node (lf 46732801155093) (lf 102265856147496) (lf 46732801155093) (lf 46732801155093)) (lf 101717107957927) (lf 16174948553) (lf 139104060407996)) (node (node (lf 981886983952621714) (lf 16107044948) (lf 981886983952621714) (lf 981886983952621714)) (lf 855787295844155546) (lf 16980353243) (lf 3522841)) (node (lf 810742502202318980) (lf 9371810785588483047582) (lf 127558517047462) (lf 3375473))) (node (node (node (lf 1417373) (lf 16912539772) (lf 1417373) (lf 1417373)) (lf 16040452263) (lf 129206509461699) (lf 9372026984762365821102)) (node (node (lf 100615985504407) (lf 119858847760436) (lf 100615985504407) (lf 100615985504407)) (lf 35737953558569) (lf 14564253847) (lf 17249067257)) (node (node (lf 1302559) (lf 136355146301546) (lf 1302559) (lf 1302559)) (lf 106115557187765) (lf 1826975) (lf 3424565)) (node (lf 89462576903014139050622984) (lf 7121298999747529801888) (lf 16175145129) (lf 3391869))) (node (node (node (lf 1433759) (lf 688145) (lf 1433759) (lf 1433759)) (lf 132504104607917) (lf 15906480331) (lf 9445818463007429755056)) (node (node (lf 119307280507029) (lf 138550679928886) (lf 119307280507029) (lf 119307280507029)) (lf 106115288719541) (lf 2040025) (lf 3187075)) (node (lf 10805829785) (lf 9298023808194401697964) (lf 14966988961) (lf 3547567)) (node (lf 8560118009301034123400) (lf 1613893) (lf 1062978719843958954) (lf 12080685108)))) (node (node (node (node (lf 303109) (lf 17046741118) (lf 303109) (lf 303109)) (lf 1053944579064430763) (lf 1646665) (lf 139104396091565)) (node (node (lf 14161191059) (lf 105563317338136) (lf 14161191059) (lf 14161191059)) (lf 11363464596172608667668) (lf 16040845519) (lf 68726792364093)) (node (node (lf 102815008792731) (lf 139650862661696) (lf 102815008792731) (lf 102815008792731)) (lf 7084382990303170461848) (lf 999920078253867210) (lf 3244303)) (node (lf 29140078370853) (lf 140200686117023) (lf 1603338648727093284) (lf 3318163))) (node (node (node (lf 6198790635083801870468) (lf 688135) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906349229) (lf 8560262142083443753096) (lf 17114734831)) (node (node (lf 99516071190675) (lf 119858042454056) (lf 99516071190675) (lf 99516071190675)) (lf 100617327796375) (lf 1728659) (lf 141304358887647)) (node (node (lf 6241361941) (lf 14630551642) (lf 6241361941) (lf 6241361941)) (lf 35738222026805) (lf 16980353229) (lf 3408169)) (node (lf 11342766243) (lf 11806208975238779568176) (lf 66528037642341) (lf 3482023))) (node (node (node (lf 253969) (lf 10201735192) (lf 253969) (lf 253969)) (lf 62125695688745) (lf 1053955576194228418) (lf 111225344864161882050265136)) (node (node (lf 12282159251) (lf 136351522422836) (lf 12282159251) (lf 12282159251)) (lf 66524279136297) (lf 14966907031) (lf 17249067201)) (node (node (lf 12819112095) (lf 138554572243056) (lf 12819112095) (lf 12819112095)) (lf 103916399665309) (lf 17114587355) (lf 3424567)) (node (lf 89464347826477860678582280) (lf 9445602264933327044768) (lf 136905372803273) (lf 3539325))) (node (node (node (lf 1187857) (lf 819217) (lf 1187857) (lf 1187857)) (lf 8855301943827497320592) (lf 14832738501) (lf 15168323762)) (node (node (lf 101715631349909) (lf 12482936890) (lf 101715631349909) (lf 101715631349909)) (lf 106115288719529) (lf 16711884953) (lf 3293443)) (node (lf 12953329821) (lf 1564735) (lf 14564335777) (lf 3457353)) (node (lf 58827831877675) (lf 46734412161093) (lf 68727060930667) (lf 12885426181))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5616a82db11a1 0x239c4b4c2f11169 0x25b617388e692d7 0x13924b7c1c50b6d) (w 0x6fc2db497181b6 0x25d638287da92e7 0x2a405349778d42 0x1c7403449798222)) (q (w 0x25f622a83f492f7 0x1a8a4bfc41709c1 0x260e3058981869a 0xcd24b7c67b12dd) (w 0x1724c2c28306ae 0x1c3a4c3c61b0c32 0x262602586f50fa2 0x1bd4002498b800a))) (q (q (w 0x1bee37d87108deb 0x1c7638e87118096 0x1724c6c1970329 0x17cc2fc823f08ee) (w 0x26461b28986931f 0x26224c9c53b00b9 0x131a4c4c005034a 0x19fa4cac7030f1e)) (q (w 0x1c1c3d449978b1a 0x266e09685209333 0x1b1a4cec7d90f89 0x1aba4cfc6450da2) (w 0x164400c49a188ee 0x269612c807c9347 0x1f543d7c7e30f5d 0x26a631b85f8934f)))) (q (q (q (w 0x26ae0df85db0b6d 0x17e24d6c5fd0bd5 0x12744d249af8432 0x268623a89a0934b) (w 0x1b5c4d8c5050d29 0x26d6201859e9367 0x13924dbc347052d 0x176427d85b70cf2)) (q (w 0x1bb434849b9882e 0x26f627b89bb8ba6 0x26fe14082fd058d 0x19d24cec99d0ea9) (w 0x105c2db49c18c7e 0x27163e586889387 0x10ac3c0c7090f01 0x1e043a249c78f9a))) (q (q (w 0x272e18186949393 0x273600f801d0535 0x1d824e7c63f0b71 0x27343fa470d8e1a) (w 0x1fd618186928ec3 0x13a24e6c28b0031 0x1f8c3f049d18abe 0x27564cc875893a7)) (q (w 0x1e3a4ebc3130d2d 0x276e3bd89d98fb2 0x1e544eec7a10eb5 0x1efc3c949df8536) (w 0x278e26489e18f52 0x1a524f2c6e30d29 0x1c243ca49e78dca 0xa0417c82c68e13))))) (q (q (q (q (w 0x1f643aa829a93d3 0x27b61b6805c93d7 0x16d23aec70b0eb9 0x9e41f049ef8c56) (w 0xa0417b82c493e3 0x27d61ca898493e7 0x1a424fbc30f0d25 0x1f5a4fcc4f70de2)) (q (w 0x106c27449fb8fb2 0x27fe31f86c893fb 0x1a4a500c2ff0591 0x149a501c5db0632) (w 0x1d0a502c55d08b2 0xd143524a078e0e 0x282e32986c69413 0x1d0c1df87070ee1))) (q (q (w 0x283614482c48e87 0xcd2507c3610669 0x178c4eb4a118506 0x1f1c3e4876e9427) (w 0x1ce63e88738942b 0x139a3e3c7050f8d 0x177c3484a17882e 0x1cd63d087349433)) (q (w 0x187c02e47a18f9a 0x28763ec87a49437 0x152c2714a1f8ef6 0x1d563ec87549443) (w 0x1db2511c30f0d29 0xbf434a4a258eaa 0x28a62e98690944f 0x27a2515c25500f9)))) (q (q (q (w 0x105c2d949e9838a 0x28be2b38a0a945b 0xcd2518ca1d0e7d 0x16d2519c289074a) (w 0xe3c5064a35838a 0x28de4ba8790941b 0x27ca51cc9750ead 0x187450d4a3b8736)) (q (w 0x28fe4f189b4947b 0x1d1a3a0c7c90e81 0x1f3c0ee87478e16 0x290e1b586b29483) (w 0x1a5a522c41709c9 0xa044cb4a4785fa 0x292e2ec86909493 0xca2510c4bb1441))) (q (q (w 0x1c043924a4d868e 0xd5c153470180d2 0xc2c4f847258506 0x1c0c3c784c893e3) (w 0x294631f86c6949f 0x1a52529c26503c1 0x1d6414d4a55862a 0x1a5a52bc7a90e0e)) (q (w 0x13fc34b4a598bb2 0x29760e282c694b7 0x1f1252fc58d0b65 0x103c2dd4a6193b2) (w 0x29960e582c694c7 0x139a533c6410b65 0x1dfa534c5530826 0x6f4163477f8f7e)))))) (q (q (q (q (q (w 0x5342418a1a94d7 0x29b62eb86769437 0xb1a537c5d50b69 0x194c03e4a718502) (w 0x29d61b582a894e7 0x264a53bc39b0d95 0x172446249938a7a 0x17244064a799252)) (q (w 0x29e44a64a7b9006 0x24bc2e4895294f3 0x29fe41e8a7294fb 0x29fc2e7884f14e5) (w 0x29fc4158a7294ff 0x23c27b858894e7 0x190c33a4a7f8116 0x173c2e088c09503))) (q (q (w 0x22ec2e189249507 0x102a53cca791506 0x190c0e74a8388fe 0x5c20d85b30b6e) (w 0x1742a08626950b 0x10745334a878906 0x2a264d0845c94cf 0x253c2e084171255)) (q (w 0x2a3617f82c29517 0x2a3e32181c90b69 0x7da4f6c36f13d9 0x28c0714a91838a) (w 0xde402b83768147 0xfac239840a86ef 0x11ce3e8878486f3 0x2dc0d182e90535)))) (q (q (q (w 0x2a4e1c286bc8f0b 0x68c3c289d50b39 0x111c221898a952b 0x145428981170236) (w 0x281254bc1ff0406 0x25dc3d34a058976 0x100c54cc59b12ef 0x2dc14c4a9b8c06)) (q (w 0x2a7e1a686a4953b 0x1a82550c6771111 0x1bdc37a4aa38c06 0x1bde4f1859a8deb) (w 0x166a552c5c1016e 0x2aa62e28aa78806 0x131a555c6811129 0x7145464aad816e))) (q (q (w 0x2ac6341886a955f 0x12a559c1a31369 0x714165470f8e1e 0x23436889c0956b) (w 0xcfc14b49c1811e 0xcfc1e04ab785ce 0x2aee05b84c89573 0x18fc4e086270ce1)) (q (w 0x23c0468051009e 0x7cc0e28ab08c4f 0x1c7638e80689383 0x3a237cc7d30df1) (w 0x21e2059c1730166 0x7cc2ee88751552 0x1664341886b038a 0x1e940cb808d0112))))) (q (q (q (q (w 0x166c2fe888881d3 0x166a55ec5bd0bae 0x270255fc5fd0b7e 0x23404480e9157a) (w 0x3a63d28197110a 0x21e24e0c6851129 0x2af63c784eb1576 0x13ec43a840310f1)) (q (w 0x219c42f8abd1583 0x176c0fc8313063a 0x23404480e9111a 0x1b8435740e9832e) (w 0x2b405a898a957b 0x1fe41087eb00fe 0x22223f5c6030d45 0x17f455046278c4e))) (q (q (w 0x2086047808d0bf6 0x1312550c0a90555 0x22444448abd0a52 0x166c2fd86030bfa) (w 0x13ec43a88790b92 0x1e3c44284eb1582 0x2af607488630f4a 0x21d4560c4030991)) (q (w 0x166a561c4eb09ea 0x62302c605080a 0xaac1f18285050e 0x208c3f780a900fe) (w 0x65c43c86051586 0x68c433819b0342 0x1e943c788850b8e 0x3a44318abd111a)))) (q (q (q (w 0x41406d8ab080ff 0x13221f1c08b0112 0x21e420183e30152 0x1fc42f84fd10ea) (w 0x2af4446878f09d6 0x2aa427a887480ff 0xc84374862487c7 0xab414086b30d6e)) (q (w 0xb2a027c051009e 0xd841da83210b56 0x13542aa82a106d6 0x161c02788210ce6) (w 0x131444485290dce 0x2aa420185fb0bfa 0x1b403584f510ea 0x13ac047808d0116))) (q (q (w 0x219c3c7888d110a 0x65c0d1807f10f2 0x1e9455e80e910c6 0x14a437386b8809f) (w 0x17ec2fe84c51112 0x13d443a8aa90806 0x2214275804f0546 0x21e444688670f1e)) (q (w 0x218c0d18abd00fe 0xf8a027c7a501d2 0x21e402788910c06 0x2af444687a5110a) (w 0x13c17d8ab0809f 0x22340d1886700fe 0x13e0748863157a 0xefa03fc4010b35))))))) (q (q (q (q (q (q (w 0xbfc0f840e983a6 0x224341886b038a 0xbd434441d3811a 0x21ac51d80db10be) (w 0x219c3408683112a 0x74c43181a30b8e 0x7140f841d3832e 0xbc4431808d0112)) (q (w 0xa8e341886b059a 0x1a242de85bf0c4d 0x65c34088950546 0x1c0c3e281d310e2) (w 0x21aa027c4eb009e 0x13dc44641d38d0a 0xa04153404f809e 0x25d43d342a385fa))) (q (q (w 0xf8e38587748643 0x223226ac45f0a4d 0x14dc35946278d02 0x1c2e4f084cc8d73) (w 0x16ea3bac1cb0b6d 0xc4c349478f8396 0x1c143c884c69043 0x25d6261812e8e0b)) (q (w 0x131255ec3071521 0x14a42c34ac38806 0x2b1e132865c958b 0x77a564c0a50261) (w 0x68c5294acb84ca 0x163c4d14acd8076 0x29a4d1c8230fde 0x150a07ec10301fa)))) (q (q (q (w 0x2b3e028804d0a96 0x2b4606d83010219 0x2dc277870b0b45 0xc6c433885f0346) (w 0x1312385c403061e 0x784213c665084e 0x1c1c39f87b90f26 0x168c3d287a90e06)) (q (w 0x289c0e947078806 0x1c1c0d181d390ce 0xb34385887104ca 0xa5c4ea89b48e0f) (w 0xb340e9870b8346 0x1c1c2fd86b1067a 0x22242ed88631102 0x16f42ec88750ba6))) (q (q (w 0x1d7a0e9c6950d22 0x74c44647078f92 0x14a42b5856f1556 0x74e44a8acf10f2) (w 0x1a5a2b5c0b70535 0x13ec21e475f89f6 0x23c04484170bb2 0x218e27f8a548f4b)) (q (w 0x16720e9c55503a5 0x18ac3644acf8346 0x17ec3584ad386fe 0xa241994ad5867a) (w 0x106c4e6867e95af 0xc2408649cd9346 0x2b66045808901b6 0x1f863f087e30f6d))))) (q (q (q (q (w 0x1a8256dc5fb0ce5 0x1a92381c7030fae 0x182c2cd47d7868e 0x268e4d1867e95bb) (w 0x167256fc9a70bd5 0x1d5c14c4ae18bfa 0x5409684d495c7 0x2b9e2ff86a095cb)) (q (w 0x2942574c6d514ed 0x1c7c0344aeb8da2 0x197456a83be8e3f 0x13c2e08ae095db) (w 0x18fc3248889110a 0x1ea434088950d8e 0x100c26287930f7e 0x277414c404f89d6))) (q (q (w 0x13c44047958f2a 0x13d4446887910ea 0x74c294857b14fe 0x1ea63698588809f) (w 0x1ef24eec6e30b11 0x13cc34447bd8f7e 0x2a5e54b85ea95df 0x2252578c7bd0ee1)) (q (w 0x150c3d489dd0c4e 0x22c0268051009e 0x1332026c1d3011e 0x208c4e640518806) (w 0x138c06f84e10fde 0x2ac40e9804d0976 0x1ea632486c68a87 0x5420d80e309d1)))) (q (q (q (w 0x22143d48aaa939b 0x21d42e588811536 0x14a4448857b09ea 0x14dc43c854303a6) (w 0x28426a4543809a 0x1b6c52844d5802a 0x2aac2a1888903a6 0x1df63e4877c8a87)) (q (w 0x22163ed87c915c5 0xd3405b82e5153e 0x219c14089a293bb 0x217c438889113ba) (w 0x138c56c86f101be 0x14a427b8a7f10f2 0x223402684bb03a6 0x1b5c4e049a38a86))) (q (q (w 0x21ac047808b0b12 0x74c2a1888d1346 0x1f24399404f809e 0x13429b804e8a87) (w 0x13e3e487a6809b 0x1ee2399c2890cfd 0x1e42381c65b0e06 0x28dc26247918f92)) (q (w 0x182c20187a78d42 0x270613286649347 0x167a528c6cf0d8d 0xa5a4f0c4c513c2) (w 0x29fe0d1859b13aa 0x13a238dc7d10e35 0x1e542624a9b82ce 0x286627d8a189563)))))) (q (q (q (q (q (w 0x2b8e32383a70d91 0x10aa515c0371455 0x10aa50fc59b143e 0x35c16249db93b6) (w 0x53c0624af38732 0xed257ac2ab054e 0x16c1ba4af782d6 0xf1c1614af980b2)) (q (w 0x150402e43c787a2 0xe8c4d243d18a7e 0xce41d18ac895f7 0x2b26144867f0666) (w 0x2bf61328385077d 0xec23bac5910ee9 0x1721d8c3b300ee 0x147c11f81451342))) (q (q (w 0x16402b86248767 0x2c060e582ca95ff 0xb0a581c5c3158d 0x19ac57f4b05838a) (w 0x19ae0a886b70d66 0x1886310805b0c45 0xcec1998145131d 0x1a8c4fd87b88c47)) (q (w 0x1a62584c65d160f 0xa245824b0b8bc6 0x2c3e3058b08961b 0x19fa588c60b0d45) (w 0x157c3664b138976 0x2c5e10c8332962b 0x6460c8818f0665 0x2c6604d81430191)))) (q (q (q (w 0x297a58dc35d0d61 0x1bec3a84a5f882e 0x99e13386fb8096 0x196a37cc6f90009) (w 0x15fc33b4751960e 0x19de2ff86a28aff 0x1c5e025879f0e2d 0x872583c5550d95)) (q (w 0x1c6c0344b1d8466 0x2c7e20e84a08e37 0x172590c2110665 0x1aca591c6150c2e) (w 0xf6a50dc6b11436 0x1a144754b258282 0x1ec63ec87b0964f 0x10da3abc7c90ead))) (q (q (w 0x1eca21bc41709ea 0x16342dd47b38f7e 0x163432585f09653 0x10742dd4b2b88b2) (w 0x2cbe02d837c965b 0x2c621bcc02906f1 0x9c0d94b19804a 0x6c601381b08367)) (q (w 0x10320dac0270369 0xa4203440d8052 0x102e014840a880f 0x9fa0dbc027036d) (w 0x94065427f811a 0x73e01b81ce8197 0x2692071c03501c5 0xcc02049a58072))))) (q (q (q (q (w 0xfe019803e8083 0x9ea0c1c08b0305 0x23413e427b811a 0x32601280c8811b) (w 0x31a062c0250189 0x23c25c40c7804a 0xce019804284fb 0x28a021c0290811)) (q (w 0xa454140a3806a 0x12e627f8ad88813 0x2c6a392c30f0e49 0x21c2544a838dca) (w 0x26ae2c889aa8953 0x6ea253c087094d 0xb406841bb805e 0x69e00f81a681a3))) (q (q (w 0x2ea05ec01d0179 0x21413440bb803a 0x26a62c689a884d3 0x283a547c591151d) (w 0xc045794a0f8506 0x2bce1458b0095b3 0x2ca57dc03915f5 0x53c33540b385ca)) (q (w 0x2b962618ae48cd7 0x13524e6c0111399 0x22c50d44d58986 0x2a160088a849437) (w 0x26ba385c5c90e15 0x1bf400249af8b2a 0x1637f80048dfb 0x12a37fc7150095)))) (q (q (q (w 0x1c6402547138e26 0x1c5639080688097 0x25a034c72300d1 0x1c9c04b47198e52) (w 0x8ae3a7822a812f 0x11ba1f3c77907cd 0x1efc115446f8f0e 0xf9e3df83e68457)) (q (w 0x1cda237c7bf08dd 0x1ddc3b347218eee 0x1c663bb87188e47 0x1d8a393c7e30f31) (w 0x1f643cd47298fb2 0x25e3e480968e6f 0x1d22397c7d10e5d 0x1f4c3a547498fa2))) (q (q (w 0x1cae3e1872a8e97 0x1bfa37ec7c30df9 0x1ed438a46ff8f6a 0x163cf80048e2b) (w 0x12a034c79f00d1 0xd400c404b8ed2 0x1d603a8018806b 0x6201bc0370031)) (q (w 0x1c400c40398072 0x1ce039801880e3 0x623a7c8230031 0x20d400c47639086) (w 0x1da641580188ecf 0x623bbc8470031 0x20bc00c4779904e 0x1e6641e80188f0f)))))))) (q (q (q (q (q (q (q (w 0x623cdc84b0031 0x214c00c479f90b6 0x1efe42b80188f6b 0x623e1c8330031) (w 0x210400c47c99072 0x6642780188fa3 0x1f2006c00d00f9 0x4403e400f801e)) (q (w 0x1f63f4807c8023 0xfa020c0230081 0x8c019403f8046 0x1d3e3f7874e8067) (w 0x1d8a03ec7ef00f9 0x1ff43b347639012 0x1da63f987688ecf 0x1de23bbc80d0eed))) (q (q (w 0x1fdc3c347798fe2 0x1e6640187988f0f 0x1e7a3cdc8110f35 0x20643da479f903e) (w 0x1efe40d87be8f6b 0x1f223e1c7fb0f85 0x20143e847c99002 0x6640a80188fa3)) (q (w 0x2a123e9c4bd1399 0x8cc2fc47d98b1e 0xb5c1df47e38be2 0x68c14b47e98702) (w 0x6c2404c2e30fdf 0x206e15582a90476 0x208e4778309114d 0x2332413c1a3136d)))) (q (q (q (w 0x18a2415c8990612 0x16ea417c5f10fc6 0xaba419c039006e 0x4ba41ac027004a) (w 0xdc164483980b2 0x1a8a41ec293006a 0x182c41388419472 0x10cc2f24843868e)) (q (w 0xb12219c5b50b76 0x209c466484781be 0x24149484b91de 0x182c4a54293800e) (w 0x224019484f8bfe 0xabc14281b08067 0x17344a740898552 0x163c2d948538b86))) (q (q (w 0x216e142867e90af 0x273601380250555 0x213c4aa86031299 0x2a162cd8776909f) (w 0x254a580c68511c9 0x180c4a94b1b8b36 0x239a58dcb1b12b6 0x226a1c6c385071a)) (q (w 0xd42724b318d0a 0x1f8c10d4b338072 0x7242dd4b358bf2 0x94c12b8194966f) (w 0x254c2e388ca9673 0xbd401d81e09677 0x2cfe0b28130967b 0x2d06478860311dd))))) (q (q (q (q (w 0xefa5a1c2190c45 0x13925a2c381068a 0x421f9cb3307e6 0x17d25a3c5670ad2) (w 0xcfc404420b8416 0x22e417588d08beb 0xbc417388b29693 0x11fc3574b499692)) (q (w 0x2d2e4d083f50902 0x1abc359836f130d 0x8ae303822a86df 0x2a5e39387af152d) (w 0x44006800f0ec5 0xc2434a487d90fa 0x9840ff822a969b 0x1a4a115c1a10682))) (q (q (w 0xc6c34d4b4f8ba6 0x99417183be8d37 0x77c0c381ba96a3 0x36c16241bb83c2) (w 0x2d5613283be96a7 0xa625abc197156d 0x138a5acc0a9067e 0x2dc44b4b5b81b6)) (q (w 0x2d7e06d810896bb 0x253a5b0c5c91369 0x18dc2d94b638806 0x2d9e4c386b096cb) (w 0x1acc35783b30a41 0x2da60d1894e8767 0x10ba5b5c1a30b45 0x3401b4b6d8076)))) (q (q (q (w 0x289414c4b6f8022 0x26c618d89b096e3 0xe1448a4b738fe2 0x2dde27f87f096eb) (w 0x2de648b862d1231 0x2dee4a6862d1295 0x168a5bec4fb1495 0x12e442f4b7f8806)) (q (w 0x44429044b990d6 0x20404281e09703 0x72c20e8b6e9707 0x291627e8a44970b) (w 0x72c274855d16dd 0x29125c3c4bb170a 0xa343cf4b8981b6 0x1e542634b8b8516))) (q (q (w 0x2e3e0d18952971b 0x2e4648f838111f1 0x254a5c9c5f512a5 0x63c10d4b958e16) (w 0x2e662ea8a2c972f 0x2e6e294833d0d65 0x23725cec0b501dd 0x262a5cfc8db0c5a)) (q (w 0x16342da41998332 0x2e8e06d810a9743 0x1ed25d2c3210d45 0x3c3b44ba7801e) (w 0x2eae008800d1753 0x34008800f0f0d 0x894193486790ce 0x17ca112c3490d46)))))) (q (q (q (q (q (w 0x68c43f4bad83f6 0x7740d18844975f 0x16ea5d8c02b005e 0x5942924bb3839a) (w 0x2ede2df88c0976b 0x19fa5dcc03b0855 0x2ef61458bbb8b2a 0x180625286010cb5)) (q (w 0x2efe261828d0cfd 0x101a5dacbb50a3d 0x2d42203c3e90862 0x2f061c28b51867e) (w 0x1f225e1c4fb12fd 0x29625e2c28d0516 0x16f434b4a598a0e 0x2f261748a9c978f))) (q (q (w 0x25fa5e5ca390fad 0xcfc5aa497f89ea 0xbac171891a979b 0x45c295898a979f) (w 0x144e28b85130236 0x1622295c04b0f19 0xf425e8c08b011e 0xdb61b78b6706da)) (q (w 0x2b460c084f915a1 0x22c04781d30b15 0x13c2ce41d397a2 0x2ebe5d78b8297a3) (w 0x22c047804d0b0d 0x21c042866297a7 0x155c2a98b6e97ab 0xdbc2a0836c97af)))) (q (q (q (w 0xdbe174856a86db 0x170c5ecc1a315c1 0x2f761728a9c97b7 0x1f7a5afc30116bd) (w 0x182c4a747238e46 0x2d7e0c08b5e97bf 0x272a5f0c60b0cb5 0x182c3324be38de2)) (q (w 0x624111820697cb 0x20421788728447 0x100c4a84be7810e 0x2fae31b85b497d3) (w 0xd25f6c181021d 0x2cd25f7c00f0022 0xfec4c54b358cf6 0xb943ab829697e3))) (q (q (w 0x2ac14c4bf3869a 0x71418381f497eb 0x163c2c8879a97ef 0x2fee0b080e297f3) (w 0x26c25fec6df160d 0x194c3664bff8db2 0x2e32601c5671803 0xb0a5c6c3470a5a)) (q (w 0x18443514c0585fa 0x16345b2435386a6 0x26260ce898896cb 0x2c0a603c3a50665) (w 0xf123f0ca930fc2 0x1ee2604c35102e6 0x30365818c0b943a 0x303e2e1862d0b36))))) (q (q (q (q (w 0x2c72608c1a317a1 0x2c76508833904a2 0x304e19a82310675 0x1723cac7950991) (w 0x167260ac37106e6 0x16a42744c17834a 0x1b2c12c83af02ce 0x1b3c349867d14a2)) (q (w 0x1554149883506d6 0x30660b183ae94a3 0x294614982a114a1 0x203260dc64b1669) (w 0x200a60ec0190c16 0x17842ef87690e16 0x307e0058009000e 0x62610c5e30d2d))) (q (q (w 0xa043fb4c238c16 0xa843fb4c258f86 0x27842fd81a30d62 0x13143c989990b36) (w 0x309e342881e93c3 0x1fca614c4030ded 0x9943f44c2b8bb6 0x30b660f880c8fd3)) (q (w 0xa62617c7db0d45 0x27e43e448419082 0x240038299069a 0xd343f74c318016) (w 0xc6c18e88010ed2 0x2dc3f884ff0d2e 0x2c00480071862 0x1c2a3f7c80d100a)))) (q (q (q (w 0xc744008769069a 0x1fc427f86970636 0x2c0048007016e 0x30c6401880d100a) (w 0x100c0d18a7b0b3d 0x29ee40688051006 0x148427b8bfb09c5 0x14a429687630a96)) (q (w 0xc1c3bc84ef099a 0x2c0048007063a 0x1a5a3b1c8050cfa 0x1fcc3b18c3389ee) (w 0x26643848c3114f6 0x100c3f787590eb6 0x1d8e40688051006 0x1fbe27d84170875))) (q (q (w 0x1d8e01480230ec6 0x1d8e3b182cd1865 0x1de453dc2e91855 0x2c004800709fe) (w 0x8c5d14c318ec6 0xb446154ba3804a 0x29ec3f88ba30ff6 0x29ee61882cd0ec6)) (q (w 0x1d7414d81a31855 0x30ae20184cd0f2e 0x182c2ed8a7f0ed1 0x240038c1f0032) (w 0x29ec3b185bd0016 0x307e402880d0806 0x68c34f8a570b45 0x2dc27787691856))))))) (q (q (q (q (q (q (w 0xd343e48b730632 0x240038695183e 0x29ec3b185bd0016 0x2014406840309ee) (w 0x295e60887688d3f 0x182c4c087db0bb6 0x1bc437688010032 0x16f40058009000e)) (q (w 0x1d8c406869f14f7 0x1a7c2ec87988d3f 0x2c00480070ec6 0x14a42fd84268d3f) (w 0xa5c19e86b30d62 0x1d1c3ae87b903c2 0x1eac3d68a1d0e12 0x1da40d182651566))) (q (q (w 0x24005869f0f7e 0x201420185bd000e 0x109e40085d91006 0x13fc3b1c31d0d29) (w 0x30ae29486b2983f 0x1d7414c8b9b0999 0x2e6e3d587ad0e12 0x1ac4294833d1561)) (q (w 0x2e6c2cd85fb0d5e 0x307c3bc80b709de 0x2c34f87bf084e 0x100c2de80070012) (w 0x109e2ec8803100a 0xb341728b770d29 0x109c2e988149563 0x1a52213c8011562)))) (q (q (q (w 0x280c3f94ab189ee 0x1efc5cd89b50346 0x1c004800b0d3e 0x13bc05b84030b7a) (w 0x200c402842716e6 0xb3455844278bb2 0x1a42213c80d084e 0x109e2138b7389ee)) (q (w 0x7d40fc824904fd 0x2dde02a8023004e 0x109a5cdc6850ff5 0x1c34f87bf0dc6) (w 0x309a213c00b0012 0xa043fd86910dae 0x203234fc4270fee 0x2d143b689fb1622))) (q (q (w 0x2782618c34504ca 0x30c43df86b30a52 0x203440184ef0806 0x20142e980190bb2) (w 0xc543bc82a1059a 0x2400383130ed2 0x1ff418788010016 0x1fdc14087fb0506)) (q (w 0x1a7c34685bd084e 0x16d4124827a8543 0x1dce3c087728d3f 0x309a150c4f70541) (w 0x1541dd837b14a2 0xa8441a828300a6 0x109c3fb82810ff6 0x20d63788a228543))))) (q (q (q (q (w 0xa843e489e189ee 0x1fdc0058009000e 0x1a0c3fd42a1884e 0xa843da8281084f) (w 0x29460058009000e 0xa84618c6810f69 0x30d60058009000e 0x30de1d483ad0525)) (q (w 0x267a61cc1670209 0xeac1494c3b8ab2 0x109a61ec07d15c6 0xa4a61fc7670512) (w 0x1b1a149c3950736 0x30dc61e86450ace 0x207a61bca5113fe 0x1ed461b8c3d8d02))) (q (q (w 0x2c00480070542 0x310631b8b98986f 0x1ed434086db103d 0x2c00480070542) (w 0x85c2f94c37986e 0xb9c16d8c249887 0x2400382a10f6a 0x30dc60e4c258016)) (q (w 0x30760058009000e 0xa84622c6830f69 0x311e0058009000e 0x2032624c4f909c5) (w 0x6415087b50b7e 0x2c0048007186e 0x7041cb82c8986f 0x71406d82c89897)))) (q (q (q (w 0xb34340881f0526 0xbb43f88c250f92 0xa843da82eb0fe6 0x1c00582810f0e) (w 0x13c43e84c258012 0x1c15087b5189b 0x1aca627c00b0012 0x195403e4c518dd6)) (q (w 0xa4c2b485670d92 0x1a0440f86d515d2 0x2400382a10f6a 0x1f0a149c2810016) (w 0x2c0038c47184a 0x29443fb4ae98012 0x294660e86a3068e 0x1fc43e1855516b5))) (q (q (w 0x13ac6278683103e 0x1f6c3e386890d02 0x30dc33e8ae914a2 0x2400382a10f6a) (w 0x1ed43df8c3f0016 0x2c00480070542 0x2ba633e8c4894a3 0x131a60ec6d30d8d)) (q (w 0x2dc3448a610a52 0x1e1c61b82ed189e 0x1ed462387c30502 0x2c00480070542) (w 0x30d440f4a61900a 0x2ba2612ca510da6 0x1a0440f80db0aaa 0x2400382a10f6a)))))) (q (q (q (q (q (w 0x1f0c53087f10016 0x1c0058009188e 0x1acc14983748543 0x15402982a1184a) (w 0x1f0c140828914a2 0x2c0048007188e 0x1954329807c8527 0xdd605b8b8c8543)) (q (w 0xe7c36c85690d95 0x2400382a1188a 0x3112528c7fb0016 0x1c00586c70db2) (w 0x298652887fb0012 0x1f2574c6d90d91 0x2ba46224c25842e 0x240058a510ff6))) (q (q (w 0x159c03e4a51800e 0x2984528839d073e 0x29862828bec94a3 0x2ba6012802317d9) (w 0x2c00480070fa1 0x2ba618d8ae897db 0x8c25b84f5087d 0x18b44d64c358052)) (q (w 0x2d860d18b60986f 0x30fe37785df0d31 0x309a574c50515d1 0xa62528c7fb14a2) (w 0x26643ae859b15aa 0x13bc26687930f2e 0x178c40688030806 0x1a4405b831f0b7a)))) (q (q (q (w 0xa543718bed0d2a 0x1fec5288801059e 0xc7a266c4f701ca 0x1a543488ad58bb6) (w 0x142613ca51052a 0x182c354405189de 0x20542ef8c34988f 0x1c0288799188e)) (q (w 0x1f6c406800b0012 0xa643ad87570e12 0xd343fd82cf016e 0x2400584cd0f7e) (w 0x13365288801000e 0x178c40184ef1581 0x1b8c34a8691063e 0x1d6c38480e514a2))) (q (q (w 0x1bb44c180188bbf 0x1f6c2ef87bf184e 0x2c00480070eae 0x39414a8a511002) (w 0x177e27b8805016e 0xd343df86e30d65 0x2c0048007067a 0xa642ef880c984f)) (q (w 0x294440082cf184e 0x133429480b70ff6 0x178418f44cd900a 0x29460c3898a8bbf) (w 0x2400384cd1889 0x1a5a266c7fb0016 0xe0455c4c278bb6 0x67c0cc4ab9859e))))) (q (q (q (q (w 0x67e1a683be8333 0x30d610b83a70675 0xeda213c4270f69 0x27ec54f4c4784b2) (w 0x3640834c498eda 0x13e4012802302ee 0x1b5c15086c6989f 0x313c3fd86831032)) (q (w 0x207c2aa84cd0fe2 0x85c19d44cd9736 0x313e2eb85b49737 0x131a629c227077d) (w 0x14b43524c558a5a 0x128c294858098af 0x316e1b082ac98b3 0x31761498025004e))) (q (q (w 0x1e042628c59085d 0x17f454287ab0e12 0x204401d84ef0806 0x16f400c8803101a) (w 0x1a445148a4b0f52 0x2400386d70aaa 0xc543bc88050016 0x9c15583130ed2)) (q (w 0x13343fb8293004a 0x2c0048685103e 0x1fec3418819000e 0x24003842709ee) (w 0xfe44c544278016 0x1fee3058aa8899b 0x2ada4c5c4890951 0xe943fe833f01d2)))) (q (q (q (w 0xb2c06d832281d3 0x28a621382930586 0x6e4514837f01d1 0x1c3b48687084e) (w 0x1d54400800b0012 0xa543e783e30f8a 0xdec61d807c81d3 0x14c1d283ab075a)) (q (w 0xb2a03ec42700aa 0x109c14985bb09ba 0x2a164fd876c9453 0x31661df8c3b8d46) (w 0x317e132834d1611 0x318606d84f91441 0x318e18080db1419 0x13a2632c24b04fd))) (q (q (w 0x158c3664c678582 0x31940f84c698c9e 0x30f2635c1c5160a 0x31be2138c6d8736) (w 0x1a0440f839b1609 0x3092638c4270526 0x36c3f84c2598d2 0x2c14162876905ea)) (q (w 0xa4c0058009000e 0x1f22634c427059a 0x2400382f118da 0x31b663484270016) (w 0x92c2eb8c7104fd 0x1fcc0e281f103ea 0x8c0138c6918da 0x31a6166842700aa))))))))) (q (q (q (q (q (q (q (q (w 0x9c5fbc5db17ed 0x2732636c4270046 0x1b9434949cd8526 0x31ce63687f298e3) (w 0xb3421384ff1745 0x31ca5d1cc691032 0x1e1c5d1877905d2 0x1c6348819139a)) (q (w 0x2e8e166800b0012 0x174c3b48acd0031 0x31b452b4acd98da 0x1c30589830fb6) (w 0x295e406800b0012 0x16f452b8c2d1029 0x27343c3834d0d32 0x13dc00480070016))) (q (q (w 0x30b65d18801100a 0x2ddc52b85c30ed1 0x30b43768a7b0032 0x27343c38801101a) (w 0x295e00480070016 0x13243c98a071599 0x1de440180b70806 0x1a4c28285010b7a)) (q (w 0x295c3df86e30d2a 0x2400389cd0f0e 0x20144008ba30016 0x9c6354a57901a) (w 0x109c14980550046 0xe9461e4acd8cb2 0x7643b381b90586 0x1da40d182650bea)))) (q (q (q (w 0x20042138293159a 0x281c3e28755101a 0x1ed42de86890f96 0x2c004800714ae) (w 0x2acc4064acd9746 0x2acc2ea87989567 0x16f40058009000e 0x2ddc2eb87f296ef)) (q (w 0x28744028acd102a 0x1ed42de86890f8a 0x2c004800714ae 0xaac3fb4acd9746) (w 0xa4c0128acd16ef 0x180c4084acd804e 0x1fcc0e281f49023 0x1a243e28a1d1566))) (q (q (w 0x109c01180270b8a 0x1ed44028ba3101a 0x2c004800714ae 0x13d421d4a57959a) (w 0xa40118ab3882e 0x295c5bb4acd959a 0x940138acd1006 0xfec2cf4a578526)) (q (w 0x2b364e687f687f7 0x2dde37884f70d31 0x20144068b6118e5 0x1c00489cd0f0e) (w 0x100c05b89e30016 0x200c5748779100a 0x1c00589cd0f0e 0x201652b880d0012))))) (q (q (q (q (w 0x1c3da8c6f14ad 0x207a4e6c00b0012 0x295c4e6868117fa 0x2400388050f6a) (w 0x13ec61f48058016 0x20642ec8b76939b 0x20164028a570d02 0x1b2436581690541)) (q (w 0x207c1cd82c50dbe 0x295c2138293100a 0x201607082ca8543 0x9c40cc33d0559) (w 0xcfc3fb8293004a 0x2ba62bd852094af 0x2aca2b0c56109c5 0x293c20187990bba))) (q (q (w 0x8c0058009000e 0x1fcc05b880d0052 0x105c4e7881e9567 0x171434088150f32) (w 0x203434485bd0b7e 0xc1c3da81c51746 0x2400384270542 0x2acc3e249cf8016)) (q (w 0x1fba3f9c7f3139e 0x1fbe2ec80290046 0x1e6c31581b91741 0x170c5ec866303b2) (w 0x2c004800704ca 0x273e40681a31746 0x128c4e784b71029 0x1cfc0148023087e)))) (q (q (q (w 0x1d644cc89eb0f72 0x100c3cc85d90536 0xc8c00580070012 0xa8414a80e503a2) (w 0x2e8c3f981a30776 0x1e6428080b7101a 0x2c00480070806 0xa5407281d10646)) (q (w 0x20343f983bb0542 0x100c4f18b60887f 0x2dc21f84c8939f 0x2e8c3f981a313be) (w 0x1e1221fc0b7101a 0x1fce34487c50eaa 0xbfc3da87690b8e 0x1c21f87c90606))) (q (q (w 0x2e8c213800b0012 0x1ac221fc80d0542 0x16fc34449df8dd2 0x2421f87d093d7) (w 0x1b2221fc0070016 0xe1440f86490da6 0x8ac1df879b06fe 0x1f2c62e87fd14ae)) (q (w 0x171c34487cf07c6 0x2e8c17e87b5101a 0x1da417b880104c2 0xa8421f87f705f2) (w 0x2c0048007084e 0x18441a786a28457 0x200411587bf1567 0x1a243e289fb05ee)))))) (q (q (q (q (q (w 0x203417c87690b8e 0x10fc3fb82fd0f6a 0x2400382a1084e 0x29ba115cba30016) (w 0x2cf40ec87990372 0x171c0058009000e 0x12dc3384a6f901a 0xcbc5144b3d8baa)) (q (w 0xab41bd867f0be6 0x200c01d81dd0372 0x18dc537825d167a 0x1a8c2fd860b102a) (w 0x1540298025004e 0x16343e58a070526 0x1f144fd87eb0f36 0xbe43b485c70d12))) (q (q (w 0x2e8c17e87b5101a 0x109c21f87f705ee 0x2400387bf0542 0x14ac25441dd8016) (w 0x1fb400d86a50a66 0x171c34487c513f6 0xbf43da82f90ed2 0xa84213843f0fee)) (q (w 0x2e8c0058009000e 0x1f44406860f0456 0x16645b6842b0912 0x7740ea87cb0efe) (w 0x1da42e3868904ca 0xbf43da880d05f2 0x1fdc17b88011746 0x1efc1508427087e)))) (q (q (q (w 0x7560058009000e 0x17ec0ea8b3d0f31 0x99440a86370d46 0x27ec3f5879b04ba) (w 0x1da42e386890f8a 0xbf43da880d05f2 0x1fdc17b88011746 0x1efc1508427087e)) (q (w 0x7560058009000e 0x18dc2ea869f1679 0x1542fd860b102a 0x1fdc17c82f7101a) (w 0x163421382a1087e 0x2db44c5842a865f 0x14ae3c584898076 0x166419787111006))) (q (q (w 0x3024351860b0c1e 0x1fac3cd81dd03aa 0xbdc40087ed0036 0x1f2c3bf87c513f6) (w 0x171c34487cf07c6 0x1ed440682f90ed2 0x109c21f87f705fa 0x1efc1158ba30542)) (q (w 0x206400380090016 0x1fdc1498025004e 0x1b44364401b887e 0xbdc31f807d03ab) (w 0x9c15682a1084e 0x10fc3fb8293004a 0x2b4c1df40278036 0x1b4c00c82651606))))) (q (q (q (q (w 0xf8c3e587bd004e 0x1da42e386890f9e 0xbf43da880d05f2 0x2e8c0058009000e) (w 0x6c62e87fd14ae 0x10fc3fb82f71002 0x1ed461e82a1084e 0x2c004800705fa)) (q (w 0xa84213843f0fee 0x1c17e8c3080fb 0x10fc3fb800b0012 0x1b220eec2a1084e) (w 0x1e6c1bf822b8c92 0x6413285fd077e 0x77440f80270da6 0x31743fe8a5700fa))) (q (q (w 0x1a243e783e30036 0x1ed440087690b8e 0x1fdc17e82f705f2 0x2c0048007087e) (w 0x109c1508ba3101a 0x99407481d88037 0x171c34487cb140e 0x200418487b51746)) (q (w 0xc143b481a30602 0x6c3f882fb0f0e 0x2440684270542 0x3092013c0070016) (w 0x1a8a03ec427074a 0x2cfc0b2807d1022 0xdf41a68c071466 0x27fc36686d10f7e)))) (q (q (q (w 0xe9401388150c7e 0x27ec149805500a6 0x1f143aa8ab70ece 0x1ed45d185c70d12) (w 0x68c18088010612 0xbec3c383050ed2 0x109c150801b0fe2 0x1c0058009101a)) (q (w 0x16343268c42804f 0x1ed40138c3c80a7 0xa8400d87f10612 0x109c0058009000e) (w 0x9e5e589b68037 0x1de427787ef0f31 0x2c00480070612 0x1565f6801b084e))) (q (q (w 0x1a543718a7b0f7d 0x2c00480070d2e 0x6c2758055101a 0x139c2bb843880ab) (w 0x1fc406d8107082e 0x1ed427684f10f32 0x240038bed00aa 0xa401280230016)) (q (w 0x8e00d84eb084e 0x31343bc4025959a 0x9417e82fb0f6a 0x1c00d80230fee) (w 0x1e213800b0012 0x273a004c5e10d31 0xe3c586400b816e 0x1bac1b6401b85fe))))))) (q (q (q (q (q (q (w 0x10141fe89888047 0xa61a686a8804b 0x8a02ac6d30d5d 0x1a143e14023800e) (w 0x1e7c01a8037137e 0xc4c0d8407d800e 0x2cd2074c2a9055a 0x2a2407482830c92)) (q (w 0x1b3c359899302a2 0x186c039807500fa 0x1c3a7898706e6 0x596315883280fb) (w 0x7763da86810f3d 0x19242dd407d80fa 0xdc01c82938b1a 0xf8203ec07d000e))) (q (q (w 0x1c374836b1436 0x2240a886b28543 0x9dc3588007147a 0x1ba41b582a104f2) (w 0x51c09842a18e9e 0x1f0c1878c44865f 0xa86150836d85ee 0x109e1b5814d0d65)) (q (w 0xdac213836d07c1 0x4045118c44884f 0x189411e82af018a 0xa843e186b10906) (w 0xf843a7842716ce 0x29c4003836b06da 0x1c01b803506da 0x1892080c36b0d66)))) (q (q (q (w 0x1ac403e82390906 0x404150836b1486 0x406003816480fb 0x1b543cf86e51861) (w 0x1b14274407d80fa 0xa8637386ae82cb 0xdc01c85bd0b6d 0xcda1b6c0070cf6)) (q (w 0x2642213c153028e 0x1c4c3443f800e 0x1666003898e8aef 0x264a02ec00700b9) (w 0x1c4f6469f800e 0x1d3e0038a3c8d53 0x2bd23f6c007150d 0x1c59147ef800e))) (q (q (w 0x188e00386228fe3 0xfca1e8c00707a1 0x1c41943f3800e 0xe600380388fef) (w 0xda3fec0071665 0x1c03a4037800e 0x2006003883c80eb 0x1c201ac0070069)) (q (w 0x1c0394071800e 0x200e0038b4280e7 0x2dba406c007170d 0x1c5c24811800e) (w 0xece00383b2902b 0x2fba40cc00716cd 0x1c5eb481f800e 0x1e0038c149067))))) (q (q (q (q (w 0x27e155809f0fdd 0x3c008800d0ef1 0x7c2d1483d90be 0x1bcc2c549878042) (w 0x443e14989896e 0x263e435800f001a 0x19544c8c39d0d91 0x1b2a4f6c6d51327)) (q (w 0x263c2b48a1b873e 0x28a636a8a2f13da 0x16d203fc60f00fd 0x28f62eb8a338386) (w 0x295e2bb83730d65 0x1acc35783650e9d 0x1d3c1b186b094df 0x29be537854107a2))) (q (q (w 0x13842db86431065 0x5c25e83ef10ae 0x12dc21b840914e3 0x21ac2ea841709ea) (w 0x16e4124867094f7 0x154c25042498c86 0x5742734a878c82 0x2a1c4c785570b06)) (q (w 0x102c1bc84810492 0x13d421b8a7b14e2 0x12dc2ea886b082e 0x120c0a9805c8493) (w 0x29c62fe8aa690d7 0x1724ebc5db13ad 0xaac153814f047e 0x2a1e10c85f694f7)))) (q (q (q (w 0xefa544c0150189 0x17f42f44aa787c6 0xd841418332959b 0x2bd61a288e495a7) (w 0x5040d881e307ad 0xb0c1998335031e 0x15c1c782f7055e 0x2c8c0a189849647)) (q (w 0x15545e94b23871e 0x74e27b81d29667 0x29c259ac12d0a49 0xfbc2054b3d8b82) (w 0x2d0e29686a0967f 0x2a623d3c5ff0f4d 0x15545554a998c16 0x2dbe301859c96cf))) (q (q (w 0x1fba5c2c12d0671 0x2aaa5c3c2ab0132 0x7942f24ba18da6 0x2aaa0f2c5bb0b66) (w 0x74c4468ba39666 0x1b8c5d0888c9797 0x123c32d4ba19796 0x314156448b8916)) (q (w 0x1a8a247c67d097e 0x1fec444465b868a 0x2aac5d088910db6 0x171434487c5143a) (w 0x22c2c184f510ea 0x13c45d1804d011e 0x182c5a14b6796ce 0x2aac36f8b329747)))))) (q (q (q (q (q (w 0x22045b382f310e2 0x13bc4d1487190be 0x22243d288751557 0x2e8444881d30dda) (w 0x152c43e852d1102 0x21c444684f70b06 0x1b4035806f009a 0x2e84448808f0116)) (q (w 0xbbc529406b90be 0x1be2e7806d8076 0xa7a0e9c4c31335 0x15542c1429f816e) (w 0x13e4047808b009a 0x1834131865c809b 0x136026806a8117 0x12e2047c3090d2d))) (q (q (w 0x225403580e50d0a 0x13444a8627009a 0x14c41ff84c4809b 0x136026887880d7) (w 0x6c2134c6fb04d1 0x65c15344b98316 0x180c3f5859d067a 0x189e1408c048c1b)) (q (w 0x290a37dc9991389 0x176c34947a58daa 0x21c62fd8aa890bf 0xb0a43ac0130191) (w 0x30446174879837a 0x12ec4e8487d869a 0x222610c85f29103 0x6c2446c3610d6d)))) (q (q (q (w 0xb4453f4891831a 0x266e2e48c28912b 0xd1432d8a850fd1 0x27460dc89ee938b) (w 0x1fa24f7c3470d45 0xb4c14c4a53868a 0xd1c4204a7f816e 0x36c17d82c69667)) (q (w 0xe941614b678502 0xbbc0f04ba18512 0x133c3484bcb8076 0x2f5e167829697a7) (w 0x1e5a5ecc35d0d65 0x3c40847978e42 0x28ae0268a2a9023 0x1fda5f6c1c5118d))) (q (q (w 0x1340068011001e 0x3400887c897df 0x23a2602c04d001e 0xb8c3854c079346) (w 0x2fe62c68bf8982b 0x2e5a5fdc0a117f5 0xbfc6254b97849e 0x2a1e2ca8a86984b)) (q (w 0x28f259bc591166d 0x19e41f94a3d8c86 0x9600f802487e7 0x305a423c28d108d) (w 0x17f460746078c0e 0xdc01a82ca981f 0x2d1c007800d131e 0x204260bc04d0ad2))))) (q (q (q (q (w 0x3842714811809a 0x30c612b8810985b 0x102a61ec1671349 0x10f621d843d08f2) (w 0x3c008800d0f7d 0x193c3634479809a 0x28945e64c438ace 0x7041614c458bea)) (q (w 0x313606c84e29897 0x207a62ec1a317ad 0x2452634c04d001a 0x31ae30588d9153e) (w 0x1343658c3d0d8d 0x31be050812e98db 0x240a639c0b71665 0x4ba63ac9070c16))) (q (q (w 0x4be293851f028e 0x22d263bc167075d 0x22d263cc2cf05c6 0x68c45b484b9096) (w 0x11d422f4c7b9206 0x31fe27b84e098fb 0x276a640c5c11531 0x1a1446649db8076)) (q (w 0x3216116827a9907 0x1602643c68511c5 0x28dc3504c8984fa 0x32360b380a69917) (w 0x1622647c0dd00e1 0x10042144c918302 0x98c1df4429894a 0xeac4334263869e)))) (q (q (q (w 0x58463744a5875a 0x324e32a86cc98df 0x270a64ac0df0595 0x45438c49c38bba) (w 0x45638886f9015e 0x87238cc5db0b69 0x117264bc01708ae 0x2264cc49707e2)) (q (w 0x1aba004c3190dde 0x206252bc04d14ae 0x13429d853d000e 0x86e128821a8a77) (w 0x3c00680110ecd 0x95c0e74c9b809a 0x327e0a38c6e993b 0x12ec29388810a3e))) (q (q (w 0x16d2651c4991943 0x13416385b7187a 0x1340088ba8987b 0x1342bb85f29753) (w 0x5ac1d58baa994b 0x13436486c7145e 0x30c18680889757 0x329e542865a8113)) (q (w 0x32a611f823d055d 0x9f2655c6ed1431 0x11ee2c2858908f6 0x32b63648c310595) (w 0x2e9e0268011174d 0x1ac4657c23d0559 0x4c2658c04d000e 0x270c0204cb3828a)))))))) (q (q (q (q (q (q (q (w 0x31265ac04d03e2 0xd41fa840d00b2 0x8ec0da4cb78132 0x3c01c85b89973) (w 0x134408800d0022 0x190420a85b89977 0x11ac3894cbd8baa 0xa5c14d859f027a)) (q (w 0xccc0b1832e827b 0x13421f429b8672 0x10fe0268576865f 0x172235c04d0b31) (w 0x1344d2405d809a 0x10602680408aef 0x1a7a01fc04d007d 0x1343544599809a))) (q (q (w 0x1aa60268a728d3f 0x1fb23a7c04d0e9d 0x1343f847ed809a 0x188e02686228fe3) (w 0x2bea1e8c04d07a1 0x1345a349a5809a 0x46026801094e7 0x3a006c04d0019)) (q (w 0x134401400f809a 0x2036026880c9007 0xeca40ac04d1029 0x13440c43b3809a) (w 0x207e026881e9033 0x1a419c04d1065 0x1340114007809a 0x29be0268a6e8047)))) (q (q (q (w 0x21aa53dc04d14f5 0x19e44bf404d809a 0x86e198821a90d7 0x16ea198c22918a5) (w 0x19e432986cd0936 0x1fac3018ade95f7 0x29be3738a6e95bf 0x1725a3c4430e39)) (q (w 0x172629c36506c6 0x4c21acc35b06b2 0x3a65fc33902c6 0x18740034cc1842a) (w 0xa9a30ec6b30d5e 0xeac6494cc38356 0xbcc17088e6998b 0x227c16d889a85c3))) (q (q (w 0x1b4c58342e185c2 0x2c861b18b20998f 0xa5a664c6ef1431 0xce2512c3bf144a) (w 0x1ac4119829b014a 0x172052c3630cfa 0x148428f812508a6 0xda41b3805c9997)) (q (w 0x333606182a886cf 0x872667c3011419 0x91c147808d0c26 0x1740a38427066a) (w 0x4c2213c4830472 0xccc0ad82910a6e 0x53402e8233066e 0x120c372842707ba))))) (q (q (q (q (w 0xa1c142879e866f 0x184e1d286cc884f 0x73440886530ab2 0xe945d082c501ae) (w 0x139206bc2fb0502 0x36c25f8cd189f2 0x2d4c1d181cd102a 0x334e5b382fb0502)) (q (w 0x1e7c66ac4bd19a1 0x72c1d1881519a6 0x2d4c5b380db039a 0xbec140868101ae) (w 0x36c20d8cd481af 0x33560bd813299a7 0x58c082880d076a 0x2fc5c480a70066))) (q (q (w 0x72c6698037097e 0x2d9c06d81cd038a 0x35c17d828116a6 0x4c140881a81af) (w 0xa0417d82c7038a 0x1a22069c0bf01a6 0x12f42744a15942a 0xde421c4cd794e6)) (q (w 0x335a250c4ad0942 0xeb451584ad8832 0x34c0e58037058a 0xbec14082c7039a) (w 0x195463440d381ae 0xeac16140d78ca6 0x36c0694cd9839a 0x336e2968a0881a7)))) (q (q (q (w 0x1a2266eccc518d1 0x290617a803b1482 0xec34487a101d5 0x15c0d847a185ea) (w 0x207a66fc7ef018a 0x37c16081cd1806 0x16442c7803499c3 0x339613e858299c7)) (q (w 0x164673c14b02a6 0x5246724ce986f6 0x137c66e4ce580b2 0x338467185bb083a) (w 0x10ba66ec0df01ae 0x312217c42b1316 0x14a45c0498b82a2 0x13a25c0ca090652))) (q (q (w 0x2042670c1cd102a 0x337416581cd1802 0x159c4084c018502 0xb2c60081cd19d7) (w 0x13a2600c28119ba 0x32ec5f785a50cf2 0x33be0a5818299db 0x164400786531659)) (q (w 0xf8c5764cf18396 0x1a243e587cf0f7a 0x1b04354801904ca 0x1da43df862b0c7e) (w 0x13a433c84bf0fee 0xe2576c37f19ae 0x33ce20d841d001a 0x139c27582f315d9)))))) (q (q (q (q (q (w 0x9945844aed99e6 0x641a285ff19eb 0x18fc3548aed0f36 0x1f243b3862b0c92) (w 0x12fc3fb87690ef2 0x139c27484f50cf2 0x27a46788cf319ae 0x337451d80d30aaa)) (q (w 0x1aa660083ab074a 0x1d9e14082f91609 0x7523bccaa70fbd 0x12fc03841d58c7e) (w 0x2bcc2d88cd709d2 0x15a407083ad00ee 0xb2c2b486cd0f93 0xa0435483ad01c2))) (q (q (w 0x24f420189528d53 0x19043218c689477 0x2bb62fe8952954f 0x3006326864b18d1) (w 0x254c20189c715dd 0x271e2e8803b127a 0x103c20b892f09e6 0x33763b388cb05ea)) (q (w 0x33de25f84bd0f3d 0x197267ccaf309d2 0x1a243e587bd15da 0x247c4b0895b04ca) (w 0xbdc3158aa71802 0x1dd416185bb0b7a 0x24f43cf84f10396 0x232c17a8281097a)))) (q (q (q (w 0x37c67180e10ece 0x33e406f8ce30cfe 0x34c458828119ba 0x16ea576c6810d52) (w 0xb045538cdd99c6 0x72c3cf4cf981be 0xb1c25f84bd19f7 0x33ca67eccf909d2)) (q (w 0x31a41634cff801e 0x28ac14082f7072e 0xd2c1334d018732 0x1a8c300865d0402) (w 0x1f743dc89ad044a 0x266450e87af0e1a 0x29d455f89670f46 0x12f41fa8cb707ee))) (q (q (w 0xeec449881d002e 0x1a044a985fd125e 0x654139821e8c03 0x180403a81ab196a) (w 0x18ac600849912b6 0x270c61e85bb0b7a 0x7144f480df19c6 0xe5c1bf80d31196)) (q (w 0x25841c7890d1a02 0x2bb417b839919fa 0x87e35486810502 0x26b42ce81fb1319) (w 0x18ac600895b0bfa 0x72c2c882c70b76 0x13a2300c7b1143a 0xfd24c6c0df097e))))) (q (q (q (q (w 0xb0421984350932 0x163c25e84e909c2 0x1a243e2860100ea 0x1a1c2f2893d09e2) (w 0xbd40e88d01131a 0x87c2e680d31162 0xbdc1cc8cfd12c2 0x1a044a9828115da)) (q (w 0x319c61e421f8d52 0x1dd403a858f097a 0xbdc680821f131a 0x24ba10fcaed0502) (w 0x2c0c57788cb1386 0x18042fe87b90f8a 0x30044b0895b12a6 0xa040b382b919f2))) (q (q (w 0x87c48f82f315da 0x1dd42de80d31162 0x16440e585bb0c56 0x1792219c6810d52) (w 0x1806343865909ea 0x100c0af8ac50989 0x1904334892f001e 0x18044b086670baa)) (q (w 0x276449e825912a6 0x16f427586890f8a 0x139c34088b105e6 0x1dd42dd843313d2) (w 0x247c57681cb0b22 0x1a0406986a9043e 0x28741fb8abe8867 0x254c24c87c507ea)))) (q (q (q (w 0x16f4634895b0d12 0x16dc4b082591802 0xb0467c84eb0b76 0x12f427484e102ce) (w 0xbcc219879f0b1e 0x22c44c6821f123e 0x2bb434086a901a6 0x34403384a8843f)) (q (w 0x1c3c025872f0f1a 0x2942033c26504c2 0xefc0ef8bcb0452 0x2e72033c03b00ce) (w 0x271c46540d182e6 0x103c3cf80df13d2 0x105c49784f30836 0x1074680891f05e6))) (q (q (w 0x1aa44588aed043e 0x782114c68101a6 0x32d20f0c33104c2 0x6ac0b38c690496) (w 0x16440e582f913d2 0xcc6201893c84c3 0x105c219ca3b125d 0x1f2c3bf842b0d02)) (q (w 0xbcc279840f0d12 0x232c01d8d01123e 0x2bb420e822904c2 0x105c49780d31162) (w 0x17443548681043e 0x24bc11482611196 0x2bb410f841d082e 0x87e34086a901a6))))))) (q (q (q (q (q (q (w 0x17443ba8417125d 0x96400742298b7a 0x1672130c49f02d6 0x65c179c5fd181a) (w 0xbdc59c895b123e 0xb0c0b48c691802 0x254c4b0826115e6 0x16ec2ea862b093e)) (q (w 0x87c14084170eea 0x1aa411485910396 0x2a9c2f244a98d02 0x16ec1308af302d2) (w 0x199e2c881cb0eea 0x10aa397c9b51279 0x1cbc3d587810662 0x9440ca819712a6))) (q (q (w 0x137c165816b001e 0xec333840f083a 0x8a4254892f09e6 0x22c414086871196) (w 0x16440e5821f01a6 0x16ea114c6810d52 0x27a43b384df04c2 0x87c0e585910452)) (q (w 0x34008879e8453 0x5ac24f82590663 0x24f443886728953 0x322b8c5730ae2) (w 0x28742a985710496 0x17544978aef0f8a 0xb1c166860112c2 0x254c06f89e909ca)))) (q (q (q (w 0x19e42c785bd0f3e 0x22c414085bb0b72 0x8a4254816b01a6 0x15c634086a9043e) (w 0x5ac2b885531455 0x7344194571843e 0x180614082cb0ae7 0x199e1148571043e)) (q (w 0x21c61fb844107e9 0x13c3d88abf159a 0x17f458187bb0f72 0x247c4b0895b12a6) (w 0xbdc3158aa71802 0x440e682c30b76 0x1d9c46582810aa6 0x163c1148cf70ae2))) (q (q (w 0x199c0b486810d52 0x15cc64a4667843e 0xa042b886670f3e 0x1a043548229043e) (w 0x15ce26f86008ae3 0x11cc37a82030895 0x4e41f284870e1e 0x444099832d0a2e)) (q (w 0xfe4033413388d2 0x1e84077893d02e6 0x11a409980a70152 0xf8c215842d03c2) (w 0x1cdc503877f0e6a 0x1f2c3e687cf0e52 0x20743418aef0f8a 0x13cc04888591126))))) (q (q (q (q (w 0x243417a803b0ba2 0xe842a586811292 0x5ac6808cf3123e 0x24bc465857306fe) (w 0x106c20b87fd13d2 0x103c20e84d309be 0x15141148cf70ae2 0x34c35488b1043e)) (q (w 0x19ca033c6810502 0x334c67d40d38496 0x4e62fe8a948267 0x256c05b89e31679) (w 0x36c0708c011162 0x30f4557421f8806 0xf9606f8ce28453 0x2e2c16380df0f3d))) (q (q (w 0xbfc2eb82288897 0x10746344229838a 0xb0c070839719f2 0x29740194517858e) (w 0x37c5c4830115a2 0xe3c19a4571851a 0x180617f8a5c8ae7 0x162e2c5855304f9)) (q (w 0x60402c815109c6 0x32406d8b8909f2 0xe5c64a4667818e 0x2632354c28d039a) (w 0xe640068cf30aa6 0x53c354808d07ba 0x180406580570292 0x4c06f828d0ae2)))) (q (q (q (w 0x152c29043dd8cce 0x1f144ec8c551292 0x13c40a885cd0d12 0x22c406588cb05da) (w 0x37c14685710c02 0x2c64054893d11c6 0x155c6128cfe8ae3 0x138c27280330aa6)) (q (w 0x36c5c484f915a2 0x1bac4b38571018e 0x1a044b0806707ba 0xf7620d85ba818f) (w 0x112c082880d19a9 0xc046678ad90066 0x29c00a80131712 0x37c14686010d52))) (q (q (w 0x1d543c289528897 0x13c42b8c6890f8a 0x173422588b10ccf 0xa3430088cb05d6) (w 0x1a0403388e301be 0x238c17586668897 0xb1a333c0670d02 0x199c45883010266)) (q (w 0x1a0430088cb0b9a 0x18062e686668267 0x199e4a9821f0b75 0xe5c497881f083a) (w 0x232c0e28aaf1386 0x338c45884f10c02 0x238c09980db01c2 0x293a099c0670d02)))))) (q (q (q (q (w 0x18064a987c50806 0x25bc49785bd15de 0x106c33d81c51386 0x238c05b82ed1716) (w 0x1cde27880670d02 0x1cdc46585cd0ae1 0x19c47182ed09e2 0x33422b8c681127a)) (q (w 0x15c4458873781b6 0x112c0998b8b0836 0x1a044b0893d018e 0x163c25485ba818f) (w 0x2e3c520444b8f3e 0x205456c88b109e6 0x106c5c581b9039a 0x24bc2e8806711c6))) (q (q (w 0x33fa2b8c681082e 0x1f3e20e8399072e 0x181c2ce86fd0279 0x1d544ad81a307f6) (w 0x8544a980ab143a 0x2bbc12d87a10f8a 0x2a9c138818509e6 0x38440f879f1162)) (q (w 0xb2c64a8301019a 0xbac2e885710a2e 0x24bc3e78aaf1196 0x107420d84171716) (w 0x224c03388e3103a 0xb2a055c68110b2 0x3a09ec0e10732 0x16442dd86410c86)))) (q (q (q (w 0x124c56d859c87f7 0x263450e83c90796 0x1d43e281a3192a 0x16f42c78aef12a6) (w 0x32f42dc85bb125e 0xb3403388e30c82 0xc0445882ff1196 0x2ac09e83fb0a2e)) (q (w 0x337416543018d02 0xcc41cb86430d52 0x1a0409e83fb0602 0x155c274413d8156) (w 0x1904321833101c2 0x4f433d828b0b76 0x4f606380ab0d02 0x17ec4b3833d13bd))) (q (q (w 0x68c2ce8827052e 0x1f1450e875512a6 0x238c46582eb0d12 0x13ac3408b3b0d02) (w 0xa2415f890d09ca 0x71406380ab00ce 0x19ba15fc681027a 0x17ec4b3825d0dd2)) (q (w 0x281c2ce8b6f03b2 0x1a243e287cb143a 0x37c0d184e509d6 0x256c3cf89531676) (w 0x16342c785af0b4e 0x72c0dc80c70156 0x4f40e288cb05d6 0x766033868111c6)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(3,139101912670389),(4,1121528812863496361),(5,30528623955072463600427033),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,106115422937257),(17,16980467905),(18,2048733840631423137338152290746374),(19,4612100382032457539620),(20,14020088505352482988085),(25,13423149193),(26,106663500767378),(27,106663836401810),(28,109414427410578),(31,11275534473),(32,13423018121),(33,13423386818),(37,15089778950057228369924),(38,130306960498860),(39,3449189),(40,102762421323924269040869396),(41,129758144192687),(42,140204713017564),(46,13691617436),(51,12282404985),(52,14942214005766452543494),(53,12544348968460132917321),(54,732894659248600801855731433497),(55,89464679944441726964629529),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,9334926305739763105938),(63,13134644787616005333065),(68,58337607587423674300604569),(69,111225787599531549473120301),(70,1080961229026328744),(71,1121523865061089433),(75,1896029738250698771),(79,7785354760954615988376),(81,819753549076562071),(82,77380587503252942792122541),(85,9372031466369008984185),(89,84628054292744129894096918),(93,10182981046451145187346),(94,10182981059645553156114),(98,85772108734610),(99,9372026968816695566457),(100,98966516703378),(101,98966516727957),(104,693273021504083733080027897864),(105,77380144857966262831538351),(107,140203772854423),(113,819742003801809042),(116,75262569062031781549850772),(126,65591974179868388673921171),(128,1017920179286458479),(138,4828646273487268707177574572442548048733716484),(151,67103463608383188885553298),(153,628931877380079637490272444501),(156,279806791481548311084377907225),(158,9371891851481354387577),(178,9408915953364822909078),(193,864779649745649816),(200,855787295844130979),(204,12629004730224578821920678820347691012),(207,96718677547956825762471984),(211,10773348923201055662114),(216,94569275629730),(217,98967322140834),(218,98967590576290),(219,98967590600869),(221,6004321182858131837627412322263048),(231,819750800968704162),(233,999920078253678739),(234,140204713058494),(236,9371968422021539750009),(238,1144050657814397074),(240,6491103965106261146749767719919624),(242,74962256325243358968070329),(261,8781713157803979694253),(269,860282098304696475),(271,345766599190102406685944211745392841793589),(273,1342130966160039973),(274,14020939695025891532845),(276,8892348563158944071849),(277,140754603040958),(292,132504641519670),(304,131406606360739),(305,96718677764131257546375213),(307,1541621601013594069809542570573828),(308,2271818057305997054198241195851780),(317,864788446912544936),(318,1080978823360118984),(319,1080969475564880044),(329,140203504746662),(333,66801195160903945496641682),(335,93090424327065744601022489),(336,139104396083420),(337,1121499673590669476),(351,9371891851481354494073),(362,864790092622274615),(368,864791194214801465),(377,279807698286607006094296686628),(400,3121509),(407,1139541013624758459),(408,9371873826636075090046),(411,5132066195500445878982106867523752),(425,1711436584655953965),(428,112163139592379),(435,112163139592373),(438,873796744873394281),(439,11363577184513220182041),(442,309512516130751096919064748057),(443,1135012671898730676),(444,1663173),(454,864791192536604731),(472,1144019871287689398),(473,9445872498505571590354),(483,9482495752530923241638),(488,16980353196),(494,130857051906214),(497,3547457),(498,15235211415),(499,1914070528260866115),(505,1022435873541767314),(509,1085476372988846238),(515,128106796474565),(516,14832672962),(517,13691822274),(518,13691846853),(531,1144020970128171134),(532,812122821762991252885641699398),(535,6815701749346492740242112286064648),(537,139651399532613),(539,127557309112516),(542,8560262138234951712904),(543,139104127639708),(549,628940944877187627213393117310),(565,8781708649255677542556),(567,128452353245149422426865732),(569,3187019),(572,1135020367473262716),(573,77380107892409526124085408),(580,55834228730646468528063383847441866777),(581,13577312604388730855503),(583,7785372775352185880728),(592,71939277594330495391940744),(594,9408767324130752495668),(595,1513254010252525640),(596,9372022472363759386750),(598,1148531717520605334),(604,94569275646117),(614,115708633899865784369771796588578694283268),(618,70730351788226115544473747),(649,3858156880637452716452745203461301552986243076),(661,65138824701140879638390033269404278809),(669,9445872505652464279733),(673,3449113),(688,986407079744102550),(693,11363577186163292930073),(697,7121289991998452154522),(699,131404995747998),(703,77380144848956865157398689),(709,633897843891530346052263149728),(716,139103053766828),(751,616566985941798689501686956184),(762,11363649248705535975465),(768,113950630012170181433434132),(770,13134563722822712729677),(771,13134563722822712467501),(774,7708197118312872177192768889487461),(777,1148548761762881719),(782,1153060609002799285),(784,138554573168874),(785,71939757254703061325463722),(787,1121500773102297254),(813,1711436585125814331),(819,2832502288375190655021877862853432553417285685),(821,1139539364222836885),(827,1711436585461702716),(845,9445854489604351598745),(847,139101912703165),(860,140754468692156),(890,14351864145614343290884),(891,32644834507274265884655636),(892,14499438098204019703812),(893,1607851594404790328),(894,14647012050793696116740),(895,14794631044877875544068),(896,15089787958356128956422),(897,37783101322573159686963280),(898,1896066026564132884),(899,3449143),(900,3514709),(901,30528513220557679190515753),(902,3383611),(903,14315015698961427202052),(904,14499483139698522718212),(905,14610163604140780027908),(906,14794640053176776130566),(907,14942204997467551956996),(908,1121527164266946726),(909,14351918195407746891782),(910,1582216129875072045039775274549252),(911,14610172612439680614406),(912,3547417),(913,3121467),(914,1121502422638174372),(915,3383643),(916,3416379),(917,3252501),(919,107603769459202175432990756),(921,124258908332215),(922,3514649),(923,115462009970841),(924,3186971),(928,3449129),(929,10957658747848140193840),(931,3547433),(932,3186987),(933,3219755),(935,139104396091548),(936,37783101322573159686864956),(938,3416373),(939,3449141),(942,3547445),(943,136904768561336),(944,169336870731781),(945,1153058408301404313),(947,104465887043753),(948,873790697559441448),(953,2695489),(954,127556637876387),(955,106663500726372),(956,14056711752231344865328),(958,3449161),(959,3481929),(960,3514697),(962,11363649259700249501721),(963,873797294629208116),(967,1071980969417171107),(968,3449173),(970,26599504284292136235868180),(971,2793753),(972,900826588974825544),(973,1053948976305422442),(975,1144020968852832382),(976,299612924825327749171475824660),(978,1148557007965921461),(979,37783101309053563638030404),(980,140754603040990),(983,3383659),(984,3416427),(985,3481963),(986,1116999371088609400),(990,3481969),(991,1135013769598091388),(993,873798394140835894),(995,3449209),(996,1148549308901286047),(999,109414360539319),(1000,106663500726356),(1001,999906331875066008),(1003,1711436584052023349),(1004,1085495066632831144),(1008,2576145827362085630820895456452649),(1009,1071985919098699949),(1012,96718234826097957422948393),(1013,1711436585059000380),(1014,130307833176236),(1015,6789217068525211025554),(1016,132507057873052),(1017,2454429084098647435457914175037465),(1018,1153058409375342775),(1019,1071980969148563602),(1021,107599010176718108034244681),(1022,972892981253390482),(1024,480378166082176798266108428434),(1025,71939757254703061325463715),(1026,855784546461073567),(1028,11363649248705603084329),(1032,113261375971486),(1034,896316942838980766),(1036,1153060608599883932),(1037,6789217068525479542932),(1039,927837191354376338),(1040,1153058409375244457),(1041,1121498018752151576),(1043,93091900251240875556249641),(1045,9187311813598091051032),(1047,76171182144862937689981130),(1049,122607224807586),(1050,136903694753973),(1052,923340188796805266),(1054,927837191354384408),(1056,4612172440176251281428),(1057,37783101282013821784203305),(1059,104465954168979),(1061,762626076966171254961583095862),(1063,131957099831405),(1065,136347026006057),(1067,130857454584003),(1069,124258908283043),(1071,140754199969961),(1073,140754199945369),(1075,927840490963058740),(1077,15235530953),(1080,8338874186103203127365),(1082,98966986522773),(1084,7010591510958326489251),(1086,37782916828106973918961705),(1088,140202431004822),(1090,1715904447135522836),(1092,8781713157805590405283),(1094,1139540462862295221),(1096,94569476980901),(1098,267426484283500700389784068137),(1204,6715371514092491055158),(1205,7084369471803746623542),(1206,7084369445960928378933),(1207,1044943977483493545),(1208,972892981521997977),(1209,1044959371652833443),(1210,8080624266071344644251),(1211,196271215050844),(1212,7748434234164920934421),(1213,14462598659850004201478),(1214,68312389428000567644946627),(1215,14899888329),(1216,1711436585125814325),(1217,14020088508101866037301),(1218,869299194237984922),(1219,1603340847951945733),(1220,8892321554206771650720),(1221,121506236637330),(1222,122059079737491),(1223,927841590474686518),(1224,1153061708312879279),(1225,140754602696879),(1226,1878051628054650900),(1227,15772303538),(1228,3481957),(1229,32644723768261378398560276),(1230,3088693),(1231,1148557009375445199),(1232,140754468577483),(1233,37783101282031965873807433),(1234,1076469725167837367),(1235,3121515),(1236,132506923385002),(1237,136902486597795),(1238,13355951676603929239594),(1239,1071985917487964323),(1240,140754200043673),(1241,140204444156057),(1242,13134550210373489336356),(1243,11363757331797856657444),(1244,136902687899798),(1245,16712081624),(1246,2040049),(1247,1121496924677259414),(1248,111225344855152482161532969),(1249,124258304204966),(1250,37783101313542317912023081),(1252,2695465),(1253,1153058408301600951),(1254,1121528811856863416),(1255,30528623955072463600427028),(1256,127558516334631),(1257,3383679),(1258,2924853),(1259,136903694655657),(1260,3416405),(1261,844306542110895086072894922777),(1262,4612100396326712680473),(1264,16711688373),(1266,139104932790456),(1267,1139547609419489464),(1268,100617462030486),(1269,13872496541113680330808),(1270,140204712665263),(1271,1711436585125765173),(1272,77380144655277889508679840),(1273,869299193969549462),(1274,1148524020402397338),(1275,1153058409375342773),(1276,16712007873),(1277,3416445),(1278,122059885142166),(1279,140754603090110),(1280,7121298996997744017558),(1281,140754200043689),(1282,129207314800794),(1283,3481897),(1284,1711436584052072507),(1285,140754602934479),(1286,869297544769233046),(1287,1139515171880214682),(1288,855787295844245658),(1289,1121515067961417897),(1290,1445722007819452472),(1291,122060287844502),(1292,140754200436937),(1293,1153061707239137439),(1294,3416421),(1295,267426484283590779530163814408),(1296,14698610838),(1297,1153058408301600949),(1298,19647332235249631598346276),(1299,1153058408301519029),(1300,1148557006153891894),(1301,113262516822174),(1302,130857454813385),(1303,17181958351),(1304,2924841),(1305,1071984269831037097),(1306,1071984269831102633),(1307,3121493),(1308,3121461),(1310,132506319184041),(1311,257522056795314169643624857620),(1313,1153060607593291957),(1314,115462211051670),(1315,1121523865061089461),(1316,129206710624437),(1317,140754200232137),(1318,11585118262331840045082),(1321,96718677764131257345040425),(1322,1153058408301502617),(1323,1153060608600146101),(1324,136902688047257),(1325,136904768422041),(1326,828762948696875158),(1327,130857656189129),(1328,9187347844600777834632),(1329,130857051668551),(1330,828762948696826006),(1331,132506722255055),(1332,118761148981398),(1333,6789226075724801400982),(1334,9445818463005818880169),(1335,16980517051),(1336,107598567391804996419493961),(1337,140202699415726),(1338,9334921797192333541524),(1339,1153061707239137463),(1340,131954818482281),(1341,8744675526429528965284),(1342,1144024264971460649),(1343,11363577188362450542617),(1344,9445818460806795624623),(1345,1139547610761666747),(1346,3121473),(1347,1062978718233223331),(1348,107212853936277),(1349,1117002117048836201),(1350,7121298996998348021926),(1351,132506721837219),(1352,8560118013149794607240),(1353,14093884489946221781051),(1354,32644834507272614469509145),(1355,562164749229097569010686127702842412154884),(1356,4612194982366664163396),(1357,999914579286286495),(1358,11363577188362517651481),(1359,1711436584052072501),(1360,828761849185206293),(1361,1711436585059000412),(1362,2292179710789748355117882213310489),(1363,132507191459991),(1364,13134626775416519172169),(1365,37783101282031965672382489),(1366,12544200349672429494297),(1367,869299193969524905),(1368,17181909176),(1369,1711436584656052269),(1370,855784546461098134),(1371,11363739320698083385380),(1372,11806208973589176557600),(1373,12544182333623511719961),(1374,9187523484438033145992),(1375,13134626778165701025860),(1376,12544240882069075992596),(1377,12544240884268300673097),(1379,111225344864161882050142249),(1380,68312352435422232300568732),(1381,732894659248564768110910160904),(1382,13355951676603929239626),(1383,13134568226422339837993),(1384,106115154256008),(1385,1139515171880214698),(1386,75264229318541860272504984),(1387,855787295844262058),(1388,869295345343127705),(1390,13134644792564009181252),(1391,4612181473217049231402),(1392,13134590746069945851940),(1393,1153061708514156719),(1394,70730351788226115544768659),(1395,1711436585461702748),(1396,9482626373415073366170),(1397,140204713058526),(1399,13872496536163998695449),(1400,3023169),(1401,104465886896278),(1402,6863008519275973943350),(1403,9371950397727291424942),(1404,923343489412317364),(1405,1148533917349298342),(1406,792320012706673068035182886953),(1407,131957302050973),(1408,102266796236858),(1409,111225344864161881848815657),(1410,855785096552530089),(1411,17181958334),(1412,37783101322573159686701104),(1413,9445854480807251869865),(1414,855786745887121577),(1415,37783101322570960462118960),(1416,1711436585461653564),(1417,15168397490),(1418,140203706245310),(1419,8670825501939333480611),(1421,107603769945603031427776580),(1422,586854307718535750471763902618),(1423,1071978771065200842),(1424,9335110951675620638893),(1425,58337607614451320251367581),(1426,77378373754336014710841499),(1427,12214853716),(1428,130857655910566),(1429,129758144454863),(1430,130857052004518),(1431,9298082356639026282652),(1432,100065759715352),(1433,4612172439626495467540),(1434,8117553796212875288723),(1435,130855172694179),(1436,8818561578617231671459),(1437,1144006672785547369),(1438,13134590746069744394313),(1439,15235383493),(1440,1053942376752324662),(1441,1711436585126027349),(1442,96718677547955176495046704),(1443,145655974592827369775372087065332959723524),(1444,864790095776915513),(1445,77380587525766542479900867),(1446,1153058408301519001),(1447,140754200436920),(1448,96718234826099056934559785),(1449,855785096552530073),(1450,96718234826099057001693225),(1451,11363937509868415967285),(1452,11363865421487649783861),(1453,999917878626410649),(1454,6198790602642570936341),(1455,972883634666283156),(1456,13134536690777708732457),(1457,1116958683990401093),(1458,132506923630790),(1459,100617462005913),(1460,1116958681842655269),(1461,107598382910851808959569961),(1462,812120101089506725772176728089),(1463,13134644789265474297892),(1464,1445688469493293076),(1465,17181909224),(1466,864760954154901563),(1467,136904768495800),(1468,8855491103255029473344),(1469,1080992561953103972),(1470,17181909193),(1471,107598382910851810100584484),(1472,63144699026110624466972194452468629563),(1473,10920940896786378424337),(1474,8080520683831013228691),(1475,6789217068525211025559),(1476,115462211297433),(1477,1144020970262388862),(1478,309512516130751096919064748052),(1480,9371810780636921716795),(1481,93096659623805182041038889),(1482,628911624256566328760287535145),(1483,102266125508775),(1484,132507124908233),(1485,8670825501388973662362),(1487,8855491096657959706676),(1488,1148520721666203814),(1489,14020088508101866250325),(1490,196271215050812),(1491,9150512897751291936888),(1492,7600842277073078861864),(1493,9445881514498435907624),(1494,1071986469458690091),(1495,10920940896787183771665),(1496,10920940896787183771655),(1497,1071980969417171119),(1498,990912328639266975),(1499,756671265435885608),(1500,812120101089475198925517692953),(1501,129206710583459),(1502,129206710624419),(1503,124259512279187),(1504,96718751551107552183230505),(1505,136904097546441),(1506,873803893108531264),(1507,136903694680169),(1508,11363577188362316226585),(1510,792315779695403474408115183657),(1511,1116998264529788969),(1512,1896074823731028004),(1513,1153058409375490247),(1514,1657386792662138897),(1515,11363487116369903132708),(1516,1153060607593291963),(1517,13134590746069744132137),(1518,11363577191111565156377),(1519,1116961435118608493),(1520,111225787599531549473415248),(1521,136903694753975),(1522,111225787599528250737033264),(1523,12101964889459450740753),(1524,1134975281523138629),(1525,1085496718383661222),(1526,1116993324109987880),(1527,1071980969953968286),(1528,137486705382805846031427771464211859816452),(1529,15532721495754548740121),(1530,11363464596172608577555),(1531,1121496923871936648),(1532,15234908266),(1533,100065961246871),(1534,17114341566),(1535,140204444229785),(1536,131407411396759),(1537,17114456254),(1538,927847088032825408),(1539,4056932568687735245241479412228150),(1540,96718677547953526690521113),(1541,3023205),(1542,107900798860221651618373673),(1543,38387564218865824685367337),(1544,15532644956004581548073),(1545,855786745484386458),(1546,30528513220560428238020649),(1547,77077249176135473137303606),(1548,7084410014100092207259),(1549,71032029764235371092492450),(1550,140204713033950),(1551,140754199847065),(1552,1121515067961442473),(1553,72542707243241762160746597),(1555,136903694680233),(1556,32644834507274265884696596),(1557,140754468438109),(1558,999917878626410655),(1559,230905831325756),(1560,131405465313438),(1561,16712007864),(1562,9408897926320587399322),(1563,13356014728647979868202),(1564,57732997009081030029770888),(1565,176480005750844),(1566,70126036326258505030189222),(1567,9187564034978299257016),(1568,132506923581641),(1569,140754603040975),(1570,279804976653797196712353636393),(1571,9372022455321329320094),(1572,1445724206037213237),(1573,7010591510958326538409),(1574,999917878626214041),(1575,1085498367247982758),(1576,139102986444988),(1577,139101912670395),(1578,12544348970109601751060),(1579,1711436583985127484),(1580,37782916652445147639250992),(1581,9334894773945100435604),(1582,93091014645396300601139241),(1583,309519166034519324153791029289),(1584,14698340505),(1585,106115422937241),(1586,1080969476504428716),(1588,113261375897751),(1589,114855037223830736052527196),(1590,1153061707239186583),(1591,102265051635863),(1592,1139547610493231288),(1593,37782916742515490650759193),(1594,1080966173539803194),(1595,7084410014100092207255),(1596,819747495520706613),(1597,837761893560393765),(1598,1053963822665654466),(1599,136904097546438),(1600,4612194980716792586308),(1601,100067638763572),(1602,864788446912536744),(1603,139650056773684),(1604,633897843854636857904978297032),(1605,187475122028636),(1606,63475652987732343903125651),(1607,106663500832919),(1608,9445732883617782702233),(1609,140202632265903),(1610,855784546461073555),(1611,7637866384454172639403),(1612,119860459299015),(1613,927843789497942074),(1614,1076460377775333538),(1615,121508518387863),(1616,9408839397119228428474),(1617,77077839544019370745839802),(1618,9335124487216131555484),(1619,1445724207110955067),(1620,1067454278904684692),(1621,16712081609),(1622,633902376736029476273035395222),(1623,8744603467186022228116),(1624,77380587426671405947003028),(1625,981888633220063378),(1628,103915929772194),(1629,1071984268488851614),(1631,539799590273130441112164728978),(1632,1058459173606678686),(1633,6936804533563976655011),(1634,140202632208559),(1635,17114833086),(1636,136905372541121),(1637,71032583247640519694049452),(1638,6936804533563976556697),(1643,1148526769718280342),(1644,1148519072331612335),(1645,14020088496006164389947),(1647,455616644918155087181675405458),(1648,8191300225265311137942),(1649,15234949266),(1650,594278322357511427085611278485),(1651,594278322209892437400149794973),(1652,41875550195240393435299085629395517612),(1653,1148540512204284062),(1654,8781650091464398717078),(1655,864795043109781656),(1656,1148518521971695774),(1657,109413085233310),(1658,309519166034519324153791086633),(1659,139652138025086),(1664,927847638929694901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475458,get4 s2475458 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475458 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a243e28a1d0e5d 0x1a0447181a305d6 0x36c458430180ce 0xc0427584f309ca) (w 0x16f42ea892f12a6 0x71446580c70156 0x24f21e4c681027a 0x1a243e287550f0a)) (q (w 0x232c17589531676 0x13ac033868111c6 0x2b6407088b109ca 0x7641e48a671022) (w 0x4f40e681c5057e 0x2ae34080c70156 0xb2a063c5c50601 0x1dd42dc896f0952))) (q (q (w 0x984254413d838a 0xafe59e893c83b3 0xb2c0ec8b2912b6 0x171434487c5143a) (w 0x238c055891f05ce 0x175c4b081c500ce 0x31c46584e9027a 0xc0634084eb12a6)) (q (w 0x22c41e4c0b71279 0xb2419f83050532 0xa2c144844b121a 0x232c0e28301051a) (w 0x1a243e28755018e 0x2ac48f82e70b8a 0x13a4275806711c6 0x4f2063c68112a6)))) (q (q (q (w 0x2674344413d8bba 0x232c59d87f28603 0x13f4458893d027a 0x13a44a980c7125e) (w 0x238c055891f05ce 0x31e27580670d02 0x24bc2e883c90f41 0x4f6275868109ea)) (q (w 0x175c4b0821f1279 0x16dc2dd892f12a6 0x4f446581c51386 0x36c06f88b119c6) (w 0x1a0447180c7019a 0x33b2063c4eb00ce 0x10744d283a10746 0x87e2e28952827b))) (q (q (w 0x1a043b787c70d12 0x172c13443c985ce 0x1a24110824307fe 0x1c243e283270992) (w 0x1d4c3ad87550e1a 0x5cc49e80b70532 0xcfc1e483bf0782 0xdfc458813d121a)) (q (w 0x71452e82cb060a 0xb9c449881d03a2 0x19c47180ab123e 0x2e2c26984d709d6) (w 0x31c20b892f0836 0x2e4c48641738d02 0x135c165813d04d3 0x1d5420d8b8b09a6))))) (q (q (q (q (w 0x232c2e886890f8a 0x247c1738417125e 0x29a1e4c4eb11c6 0x4f40b1890d16b2) (w 0x9a21e5c41b1716 0xb1419180fd024e 0x72c40a879f0796 0x1f143aa83c9039a)) (q (w 0x5cc46585d10d12 0x135c2698b8b125e 0x13ac063841b082e 0x2ac48f82e70d0e) (w 0x31e033868111c6 0x138c0e681cb1065 0x25e419440fd818e 0xe84486833f0532))) (q (q (w 0x6520b9c37f001a 0xe84128890d16ae 0x41a134c591001e 0x7ca1e4c3050066) (w 0x1041918aef0b7a 0x2a40b783c91162 0x1db414c81970782 0x1ca419f8ab70f8e)) (q (w 0x92c0b9890d0eca 0x9a4679879f0742 0x2ac48f82e70d0e 0x24bc20e806711c6) (w 0x5ac1bf82c7082e 0x106c5c580fd0596 0x1a0406384e309ca 0x1a24276893c81fb)))) (q (q (q (w 0x3f43aa87c5043e 0xb9c2728417125e 0x1a0447180ab123e 0x1e7a07ec0c700ce) (w 0x5be20e841b04d2 0x5bc27081d90b75 0x16f434487c50eaa 0xb9c15e82b9187a)) (q (w 0x5be06f8ce301c2 0x2afc56688710f3d 0xc8c0f589531672 0x2ac03386870586) (w 0x256c31585b701b6 0x138424f8c691802 0x16ec5538961018e 0x3f407080df19c6))) (q (q (w 0xcfc54e41738d02 0x5cc144890d127a 0x1f1450e87550f62 0xb9c2db85bd0d12) (w 0x37c67180db1162 0x247c06380fd02de 0x1a0403388e30156 0x2afc5fa8bf082e7)) (q (w 0x24344ad833f0c0e 0x254c10982150852 0x20742d481ef04b6 0x13cc17388591126) (w 0x7ae2e58185081e 0x256c0cb8ae112a5 0x7ac2da8c011672 0x1d543bf87350166)))))) (q (q (q (q (q (w 0x1f143e587cd143a 0x28f44b085cb0d12 0x2e2c3cf82c30646 0x5cc20e841b18d2) (w 0xb9c34384f302de 0x19c47180ab123e 0x22c407080cd018e 0x1a0406f8ce301b6)) (q (w 0x13c449e40ab81fa 0x2ac497841702e6 0x3f434080db1162 0x20442a984e08157) (w 0x38405581cd102a 0x199a055c0c701fa 0x24f406d88b109e2 0x258433c806711c6))) (q (q (w 0x33dc0e584dd07f6 0x2ce34080e10156 0x270c465813912a5 0x25844ad80b3125e) (w 0x16ec1fd85bd1802 0x38426e88b10b6e 0x19e403388e301b6 0x2ac67b81cb127a)) (q (w 0x4cc4b040b38d02 0x1a1c4e185d50646 0xb1c49e84bf00ce 0x72c33e86790b6e) (w 0x1a0405980ab19ee 0x24bc3008688818f 0x238c07280b7018e 0xb1c166893d00ce)))) (q (q (q (w 0x139c27585b70b7a 0xb2c33c85bb03b2 0x2ac67b81cb0cfa 0x22c2063c6810166) (w 0x76427380c709f2 0x2cc16586790b76 0x2ac67b81cb0cfa 0x2e5449e40c78d02)) (q (w 0x105c49782c7059a 0x136409e890d067e 0xb2c06387cf123e 0x33dc0e5867d0166) (w 0x19c34088e30156 0x143c1fc851281fb 0x13241df82210a1a 0x1db41938329098e))) (q (q (w 0x1d5438687270e12 0x2dc14c87530eb6 0x3f446583051162 0x247c48684ed067e) (w 0x105c3e7813d125e 0xb341bf80c709b2 0x72c05982c70596 0x33dc49e8949030a)) (q (w 0x2164055867d0976 0x1a0440e88e31126 0xeb440240ab80ce 0x13c427688a08167) (w 0x338c1ee8034818f 0x2cc1658c9501ae 0x4ce2aa84e881fb 0x3f41d58cf319c6))))) (q (q (q (q (w 0x4e633c81c50166 0x5be4c685670019 0x6427586fb14e1 0x139c3cc87770f36) (w 0x194c06b86c50022 0x16dc2dd85bd0bae 0x33cc149816f0272 0x2ac05980fd0756)) (q (w 0x38406b4173838a 0x7142dd813303b3 0xe2099c67d0cf6 0xa3409981eb8836) (w 0x24720b9c0ab02e6 0x7be05b88fb171a 0xb2c10ac4df1925 0xeac32a85910b76))) (q (q (w 0x71414580b319e2 0x313a10fc0ab02e6 0x19ec09c42218c7e 0xeac6788cf302de) (w 0x7640b24139875a 0x25bc2dc867901fa 0x71420b89c30eea 0x2ac10f81658bba)) (q (w 0x96e2568010843f 0xa2c099841b1001 0x2e841cd8a8d108e 0x106c5e24269838a) (w 0x227c06d82c70266 0xb9c17681c504d2 0x2ac033821f059a 0x1e1c20d8132843f)))) (q (q (q (w 0x87c055828d0516 0x33cc2dd413380ce 0x33640ec813919e2 0x7140598a5d160a) (w 0x265c53888da84d3 0x2bcc2dd84dd11b2 0x1f141d58655143a 0x172c0b9868919e2)) (q (w 0x234c276822111ba 0xb340e280b302ca 0x19c10f813304d2 0x4e407e41658156) (w 0x71409981650b22 0x335c3e841338156 0x19ec0e285bb03b2 0x16ec32a828b051a))) (q (q (w 0x19ec146828b03d6 0x443e84165838a 0xeac679816f0ca6 0x5bc09c85ba82df) (w 0x2cc07e83ab19e6 0x16ea09cc1c502ca 0xeac32a8af3042a 0x2cc09c859119e2)) (q (w 0x19fa09cc1c502ca 0x156460e41658b22 0x1774208896e82df 0x4cc09c80aa82e7) (w 0x4e60e082c88267 0x8561d583ad0021 0x285210fc7230651 0x645e684eb0b9a))))))) (q (q (q (q (q (q (w 0x3460284e70ed2 0x7642bb8c9b19e2 0xe941d583ad094a 0x1b1c10a8b4906fe) (w 0x8865178a770d96 0x16ea134c81f19d9 0x1d42c7825b0582 0x1b046788cf304d2)) (q (w 0xb2a12dc3ab075a 0x13a466b867d006e 0x324c0ec8af303d6 0x325212dc25b0d9a) (w 0x263414686cd0b62 0xeac1d68cf284d3 0x9a6009898d04d2 0x96c363863f0441))) (q (q (w 0x2f6c3bb422184d2 0x13ac34487c5143a 0xdb43cd82eb0ffa 0x219c5d480190cfa) (w 0x1b145398c1719e2 0x15a432a863f0c92 0x17d212dc2210ace 0x16f43bb84eb0602)) (q (w 0x2fbc65d8c0507e6 0xbac64d8cf1103e 0xeac1cd84a5042a 0x96c3648bab074a) (w 0x85611085670ad2 0xa3400683ab1959 0x159c2b4821501be 0x73464a42158442)))) (q (q (q (w 0x2cda12dc28d001a 0x73416580fd09be 0xa2c0f585ba84d3 0x96c0e682690cf6) (w 0x2fba12dc5690ace 0x1afc12d8c170cf6 0x15a42b382150d86 0x2ac03386830442)) (q (w 0x17f460640678266 0x17fc62f40ab97b6 0x8562aa8aea8267 0x216a110c9d91585) (w 0x163c3e142698b22 0x1b6c36342bd8b22 0x23e4176c63f0aaa 0xc0603386810d06))) (q (q (w 0x1b1a1b6c56919d5 0xf2632a83c18aaa 0x1a0c033868111f2 0xfce20188ea8797) (w 0xfca1fdc2f116a9 0x270a1f9c68300ce 0xfcc474442990d6 0x1f6c027859b0852)) (q (w 0x16fc473860b0cb6 0x1a0c033830111e6 0x10a660e88f687e7 0xe9c47288ef07e6) (w 0xf2c3618255073a 0x1a0c34088f90caa 0x21ac2dd43f380ce 0x2a141fd444b882e))))) (q (q (q (q (w 0x1b4c47b83450fd6 0x17942da858d11e2 0x22d4479868711de 0xf2c36183f30896) (w 0xe741d388e711ca 0x1954180837f04aa 0x1a04341806711f2 0x19542aa86cc8797)) (q (w 0x19c1e5868111f2 0x182c47743cb8d06 0x6be0d782ae87e7 0xfee143828503d5) (w 0x37625f80dd09d1 0x1f1450e87fb11dd 0x23ac47b85cb15de 0x5bc44d82e111d2))) (q (q (w 0x263c06b80d509ea 0x12fc06e84e909c2 0x155418088f30796 0x19c340868311f2) (w 0x182c324842881bb 0x23cc59e8aa911e2 0x1a0c47c85550602 0x1f0a214c0670d02)) (q (w 0x19f425e82ab0356 0x233445a84f909c2 0xb3417382f105c2 0x1f2c26486890152) (w 0x10a43d589990e12 0x23e42aa88e70806 0x23cc2e580dd0d02 0x19c47584ed0602)))) (q (q (q (w 0xb9e47488ef0d06 0x23da225c52d0f4d 0x1f1466389fb1746 0x38c27889eb02ce) (w 0x1a0447c889b05c2 0x2332252c30111e6 0x12a645a860b10fa 0xf447b818b0556)) (q (w 0x5bc2dd80f301f6 0x36440f80d70942 0xb9c47785bf094a 0x12f425d803511da) (w 0xf2c27084e70cfa 0x23cc473868111f2 0x37606e82bd0602 0x37606e84f505cd))) (q (q (w 0x14a4296852111d9 0x268c27a88e881e7 0x23bc2758bfb01e6 0x23e406e8a2911ee) (w 0x134418088f30d02 0xb343f788cc857b 0x167434480b7032e 0x1f6c02787c70e0a)) (q (w 0x19f425f852d0d42 0xaf444084e911da 0x16fc30584f91136 0x28a447b84eb11de) (w 0x23cc34088f901ba 0x7f438742bd8602 0x111c37c86f512f6 0x2b405a84450886)))))) (q (q (q (q (q (w 0x1ecc26385eb0bd2 0x2b9c3ed87dd0f22 0x18ac32488f10bfe 0x13c40ab839f0d9a) (w 0x21a43fc889b01c6 0x61418088f31062 0x12fc27384bd006a 0x138425d88ed0a5a)) (q (w 0x37451488f7057a 0x1b1a0fec68111f2 0x7f406c80d70dbe 0x23e406e82bd09ce) (w 0x268c47740dd8d02 0xc0447980f303fb 0x58420b88e909da 0x37420e898f09ba))) (q (q (w 0x331c47b40f38796 0x1a0447c816701e6 0xf2c06e841d131e 0x1a0466388f881e7) (w 0x287421488ee857b 0xb8617086890f8a 0x105c47484ed0b96 0xb9e18088f301ba)) (q (w 0x23b40fec52d03f9 0x13b417384f91442 0x3cc06e841711d2 0xc0447982bd11ee) (w 0xaf634088f917fa 0x172c27184f905c1 0x3cc20b88e909da 0xaf41cf830111e6)))) (q (q (q (w 0x10744c7868111f2 0x23da079c3cb01ba 0x23b423d86d303fa 0x57c07984bb099e) (w 0x23a44c784ed057a 0xf2c06e8417083a 0x1a0447c830111e6 0x159c2b4898e81bb)) (q (w 0x3cc06e88ea81e7 0x37634088f90796 0x1b32079c4411599 0xd9c66641fd8c92) (w 0x1a0c06e42bd80ba 0x109c156406780ce 0xb861418c5a81bb 0xb9e1b8861f0d61))) (q (q (w 0xcc2180c39707bd 0x155c2a98331801e 0x109e3798c908797 0x10a60b381610675) (w 0x406080862d17f1 0x258a250c06711bd 0x176402144a580ce 0x13462ae851e895b)) (q (w 0x330a269c3790976 0x19c4b244d78626 0x143e17b82a689e3 0x322289c4bb09c1) (w 0x42e085810d0292 0x3a28bc3471129 0x148a2b8c3ad0756 0x10a2d3c16b02c6))))) (q (q (q (q (w 0x96459b45b1802e 0x10c41bc85a7001e 0x17ca269c4d30b62 0x246a2d8c25904a2) (w 0x17f44af45bf981e 0x84c0ca45c592b2 0x173634288f48b97 0x180627885d180ce)) (q (w 0x2542333c68511dd 0x24522e2c84f0b8a 0xa3c0b2468184ca 0x10c41f480428d07) (w 0x103400a88388d13 0x2c6c4b346a98086 0x1b0642786a28d7f 0x1b0e26084c300e5))) (q (q (w 0x28401a83ef0b75 0xde4292868909ca 0xde429286a9086a 0x1b0c03b825504b2) (w 0x1ba433946a989a6 0x1bee03387b48d8b 0x102a382c2f71035 0x1c8e008800d1072)) (q (w 0x1d2397c4bb0a49 0x1cba3a9c4c10986 0x1d4c268472f86f2 0xde42d3872f0e46) (w 0x1c8e1408a7489a3 0x134626986a909a1 0x1aa61f786890b75 0x246a16ac2d512d9)))) (q (q (q (w 0xb5616a88f5059e 0x149409686a900e5 0x134c12c82550d86 0x147a268c4d106f2) (w 0x19c5d344d38976 0x134c2ae86a9801a 0x12b2269c3790b4e 0x1b0e1bc851f0982)) (q (w 0x12b4397c55d0021 0xde42d384d30d86 0xc4415444d189a2 0x242459988de89a7) (w 0x1b0e63d88ce8b4f 0x13923b2c2810555 0x1a144c7476983d6 0xeba3c3c3310f0b))) (q (q (w 0x17fc4b0479b80f6 0x1dcc215479f92b6 0xa045c382c68ee7 0x1ed663785228f43) (w 0x2fba3e2cb9f11c5 0x1e7c4f747c78cae 0x1f2e486896711c6 0x13823e6c4c31669)) (q (w 0x10343f7c4350982 0x134423f86890812 0x95412c85ba8fe7 0x1a243f9816b0e5e) (w 0x134423f8b3f0812 0x1b1613b86c489a3 0x272a397c6e51361 0x2a644ae47f38dca)))))))) (q (q (q (q (q (q (q (w 0x34a3fcc94f12c6 0x19c3fc40d384b2 0x240c50489148ff3 0xd1c1a288d08ff7) (w 0x1c414680a69003 0x1c12402c16702c6 0xbe43b247058502 0x5440a982ac901b)) (q (w 0x207e03986a882a7 0x31a229cc53900b9 0x157c289483982ce 0xa4414787fc90b7) (w 0x175420648718cfe 0x25b62ec840c912b 0x240a4bcc1a311c1 0x1a1447b498f96ea))) (q (q (w 0x1afc1908aa2933b 0x1afe4a9895b12ce 0xb2a4d2c5d50085 0x83c2fb49c7839a) (w 0xe1c47249df8b2a 0x37c30049e391f6 0x16fc46349eb89ca 0x31bc27245bf929e)) (q (w 0x102c1bc80590a4a 0x179421884350812 0x17740214431934a 0x269616a84a08a4b) (w 0x10c625d85250861 0x652292c60b13dd 0x94c2fb4a098352 0x2cdc3fb4a158be2)))) (q (q (q (w 0x1a044604a2997de 0x207e2b1881e8d03 0x71e33e81c70595 0x23ea51dc1451649) (w 0x9141034a3d869a 0xda103c32b0652 0x19f41658811038e 0xa0417c82a6838f)) (q (w 0x247c3cf865a848b 0x652195c90d12ce 0x2e444864a418462 0x29460508034949f) (w 0x299e0bf8c6f0a41 0xb2232ec5ff0cb9 0x147a538c81118d2 0x29de25d8a738a96))) (q (q (w 0x2a164008a3d119d 0x20044678a9f11f5 0x16a458a4a8d8d4a 0xc540624a9d90b6) (w 0x2c3a554c2ad054e 0x182c4e24ab784ca 0x2afe190859a938b 0x20d228bc60b0a2d)) (q (w 0x1ed42714ac58a0a 0x22d45a888e68f6b 0x12b42184adb91e6 0x2b860e682c28863) (w 0x148a2e5c5cb001d 0x19fa576c12b0aa2 0x3c109833b0a3a 0x2a7228ec2830b22))))) (q (q (q (q (w 0x63c2dd4a9d89a2 0x1dc09586570676 0x1472577c59100f2 0x2bbc25d84e10aba) (w 0x175454e86fb150e 0x13441bc87cd0506 0x176434480430862 0x10d402144d18086)) (q (w 0xcea21ac40909a2 0xd3433b44d18432 0x257c31689668a3b 0x1d403887c6950f) (w 0x25e446447c780e6 0x19fc147881e92f3 0x2a7614787c6903f 0x16442e585ab1451))) (q (q (w 0x19ec40f46fb8df6 0x3a37dc5630df6 0x16442e5881f8392 0x7742ae8aef851e) (w 0x2ed428f81b70df6 0x1a2402d85dd0f9a 0x10d4205804306f2 0x19fa021c4bb0862)) (q (w 0xa3c26841dd8522 0x10c61478b1686f3 0x10a21acba50b35 0x1a144784043895a) (w 0x124c24f8672895b 0xb6c16f88b88927 0xe1c48d44d192d6 0x68c45e468991ea)))) (q (q (q (w 0x94c2dd46fb91aa 0x2afc3f547cd849e 0xfac2608a7292d7 0x13bc45340438086) (w 0xca1f5c9251266 0x15440084a738bb2 0x127c32b454d8a9a 0x2c662048042962f)) (q (w 0x146c1f78a150a99 0x1f6a28dcb190086 0xc845b74a159822 0x10c23f8894964b) (w 0xfdc2de87f9112b 0x1c123fcc0430a52 0x9045c481b3018a 0x16fc34f826b0c02))) (q (q (w 0x19c4ab895d12ca 0xfdc20685dd0f9a 0x5c00a851908fe 0x225429e83ef07d2) (w 0x1fe42cc8b190a9a 0x6ce28d855f0086 0x24cc48880ab11a9 0x9a120c8bd126a)) (q (w 0x237445581a305d2 0x23144af894d120e 0xfa623f840c84d7 0x6ce0d985d90086) (w 0x146601c803509cd 0x146e583857b10b5 0x237a2a6c38d149d 0x102a2dfc91b069a)))))) (q (q (q (q (q (w 0x101c0d9840d0fde 0x149a021c04308fe 0x6ce26080110256 0x42203c23b06f9) (w 0x18ec2f8447f88aa 0x14d429c469f88b2 0x1c160068ba68a73 0x160a15ec30d0579)) (q (w 0x14e2186c58107a6 0xf4e09681d31826 0x3a3f7c2911709 0x16623fcc3a30742) (w 0x1a244b2485b86c6 0x15ce14485728d13 0x33d244ac347064d 0x1a144794b19868a))) (q (q (w 0x228c2798920966b 0x68c5b740c7818e 0x56c0a0818289e7 0x28744fd860c8283) (w 0x1014307859a82b7 0x224611788908c1b 0x2ea259bc0070d6d 0x2141e14b3b801a)) (q (w 0xe843824b498106 0xa441e94b578746 0x1654147880296b3 0xf4c646800c9007) (w 0x116c3f143d38522 0x6041f04b758b26 0x1d422f4317862e 0x18441a486a2970b)))) (q (q (q (w 0x181c19083528693 0x21e614588788c0f 0x2e2e43b840317cd 0x148a5c6c0130189) (w 0xcd24bac51f12ea 0x27545eb4b8f84a2 0xa3c19c4b918b3e 0xf840bd874e9727)) (q (w 0x295a5cac6e90d6a 0x4b403a453b8a76 0x1fbe10887ee973b 0x10fc29e832f0d65) (w 0x9605880248a7b 0xaba5cfc0d50069 0x43e188810f03da 0x1ca0f6c8010d45))) (q (q (w 0x161a5d0c3a71006 0xeac3644ba382fe 0x3c0088776974b 0xc9c2fd8bac974f) (w 0xd144fd87290cb6 0x1a7e3f8869e9753 0xeba5d5c4750a4d 0x2d640384bad82be)) (q (w 0x120c4ba4bb58752 0x6ac157497580b2 0x308c3bb4bc58616 0x24625e5c00d001e) (w 0x1a9463a860b068a 0xdea5e6c7fb0d42 0x20ba1bdc46b0462 0x11643f14be788b2))))) (q (q (q (q (w 0x149c23a852097e3 0x328a050c0a109aa 0x1b7c50d44d5893a 0x2fd627c80e29437) (w 0x2fe648c833f11b9 0x87a3cdc0790f35 0x87e1a2865b0702 0x149a012c0b90049)) (q (w 0x38a5fec51f193e 0xcfc3854c0d802a 0x2a40cb8a3e982f 0x28fe20182a9054e) (w 0x1d925a6c5051699 0x2e9a611c1970152 0x140441a4ba7801a 0x313e3338952984b))) (q (q (w 0x31262dc4830c51 0x994512409d813a 0x31ee580890c98cf 0x2582605cc0b0b39) (w 0x2741534b35966a 0x1ac204ec23d1952 0x50c0624c8d847a 0x210c45e4c918136)) (q (w 0x325649988d5126e 0x327e16782d3113d 0x6d41f0823d0afd 0x7dc0fc818b1972) (w 0x141434d418b84f2 0x1b5c63641f98de2 0x12ec27b84e318fe 0x1a6e3cd86cc8aff)))) (q (q (q (w 0x328e64f82d91131 0x23a654c31d0d31 0x1414654408f8a0a 0x249c38588c29953) (w 0x11dc3124cad9296 0x81e04a8206996b 0xf1604180850789 0x325a026c23f0099)) (q (w 0x15541e54c9780f6 0x1c8e17b87228797 0x307216ac29505a9 0x152c2bf4cb78a9e) (w 0x328e1dd8ca28aff 0x20522a6c3250a99 0xa045914815839a 0x2d7e27c8b5e9647))) (q (q (w 0x135a3c7c5910f1d 0x187c36244d7850a 0x156e2ad8a1a8c3f 0x3282362c6511741) (w 0x13bc0054a1b8abe 0x172e14785ca8017 0x2c725d0c0111795 0x15c0444b1d8506)) (q (w 0x2f2e02d8cb08113 0x339219bc6ad066d 0x195412d46ad82a2 0x2a7633d8a9c84b7) (w 0xf4a3dac4bb0f69 0x1bcc0c543d3825a 0x16c423b8c988317 0x16ec5f782510bf2))))))) (q (q (q (q (q (q (w 0x1b240b58ca19456 0x1b1c2a7858d0ab2 0x32c632486d70ab3 0x1b9c17383d10c39) (w 0x1b1c2b48ca085cf 0x156632485588c3b 0x222591c35f1645 0xcdc541408986d2)) (q (w 0x96e1d5825a866f 0x19ca1b4c2911539 0x17d444b4a83846e 0x1f4254ec33f17ba) (w 0x3c3cc4ca1801e 0x32823ccc00d0022 0x30fa650c00d0022 0x229a283c31b0a0e))) (q (q (w 0x22c261fc91517ba 0x2265cc91f17ba 0x2c2a004c3190316 0xc1409c418b8632) (w 0x2c2e64388cc8273 0x1b142c9845b0bf1 0x6ca362c651042e 0x15945da81b388b6)) (q (w 0x1596095837900ee 0x1b14148812d1869 0x15961d485648d8b 0x216e357885b0d61) (w 0x259a5dacc130439 0x22143524c13933a 0xd401b82c6986b 0x330e51582c6997b)))) (q (q (q (w 0x103229ec53d10b5 0x36c535440d8902 0x333611d81b694d7 0x312a667c5fd1605) (w 0x10f2625c2890742 0x24da1f7c43b07de 0x2ac4644cd18482 0x2564470891d12be)) (q (w 0x149c63e852099a7 0x33561838c2098fb 0x244445182d911d5 0x336618a8a5a99af) (w 0x2eea52dc31d14b5 0x3846344bbb851e 0x2e3e5c7833899bb 0x2d4a538c3b514e1))) (q (q (w 0x330e06d83091986 0xcde372833717b1 0x15aa610c4fb1841 0xd427442d385a6) (w 0x21fc38e40358072 0x1c72672c80b108a 0x1c7640788491106 0x18a602c80570c51)) (q (w 0x60a407c0b70539 0x161c2c08aed0a0a 0xd94629847d1342 0x14dc35c885b17b2) (w 0x1e40d948498dc6 0xde403841b380ee 0x216e0d9812b16b2 0x332a441c2cf1869))))) (q (q (q (q (w 0x141408449a18a72 0x14f2084c31b0302 0x8dc199453d8dc6 0x219a576c27b045a) (w 0x2e9c3cc8ca10016 0x22ba5d3c83d1676 0x24b447088c90016 0x188a650c93b12a2)) (q (w 0x32a40204ceb842e 0x2637685e10012 0x14e42c383d50d25 0x216a1eac6ed04ee) (w 0x324419c45518aa2 0x16c29a8cca90b7 0x1bb42f08ca88a6b 0x16d424e85b68bc3))) (q (q (w 0x126424b85b29953 0x16dc61885b29997 0x33c6316893499db 0x33d62ed81c30b6d) (w 0x16dc2d982570cad 0x22c4005895299ef 0x24f449788e31196 0x33ee5bf892699f3)) (q (w 0x33f62c785910069 0xd6008800f0069 0x19fa5ecc6e517b1 0xa0c33f436986d2) (w 0x25f620c897c99ff 0x340e01b80390b6d 0x16d2682c2590cad 0x341e6768a2b0aee)))) (q (q (q (w 0x342626084c31a05 0x1f1e26084c30f8d 0x2d5648f8b551195 0xce2572cbab15c9) (w 0x125c3c74bab841a 0x192c4d74d0b8932 0x1645974d0d88b2 0x4b457281d2965f)) (q (w 0x44326882e95cb 0x341c5ac8d0308b6 0x32c27f8a2096b3 0x154403883d302ce) (w 0x15c5ac80770366 0x342429a89a119fe 0x77403843d39092 0x116c41741b38366))) (q (q (w 0x317c00c41dd8fee 0x30140088b3b1742 0x18ac326886708f2 0x134029447983ba) (w 0x74e0e987ef001a 0x19346008109174d 0x74c06481dd08f2 0x268467f80570366)) (q (w 0x176c2de88490a6a 0x32625d83d30bb2 0x32606484bb0d05 0x31fa084cb7b12a5) (w 0x74e57281b383d6 0x32606487c70192 0x3220eecb6f19f5 0x17ca064c4bb0d06)))))) (q (q (q (q (q (w 0x26821e9c2110c2e 0xf4e31b83d30976 0x3242e98d0903a6 0x4ac25d8c7c83a7) (w 0x74c00b8a8f001e 0x32606485d307a6 0x2fc43a985390a3d 0x74e68684590c96)) (q (w 0x6ca1e9cc3f1265 0x1d4c6658527025a 0x25f41b441b38192 0x21240d986210086) (w 0x6ce064875303a6 0x24da0e9c41d18fd 0x2c494436999e2 0x11e64a688ab118a))) (q (q (w 0x25420d9c6830365 0x12ec0d9453599a6 0x14141ea81408367 0x14e42c385810a46) (w 0x332c33a866d0472 0x174c37686410962 0x33f2064c0c90366 0x163433c81d315ca)) (q (w 0x16d2064c54b0192 0xcea0a0c24f04a6 0x12044b641b3976a 0x254c2e0892e87ab) (w 0x127c2d9452392c2 0x2a3c00745398936 0x1c414881b28aa3 0x3ec01f458780ee)))) (q (q (q (w 0x13ec1f784e50d2e 0x32230bc679082e 0xe9c64946218afe 0x1f1e18a8a588d07) (w 0x77445d81a311a5 0x18fc65d47ef967a 0x16e42c686568fef 0xe401b80731a06)) (q (w 0x20be32685f8806f 0x10a424ccdf1035 0xfc4676404387aa 0x173c45b43d59996) (w 0x233a4b6c8fd120e 0x22dc482890b0266 0x1a42099c8fb120e 0x30f4582497d8dc6))) (q (q (w 0x2b960e28307151f 0x28ca5acc64b17cd 0x174c3fb4a338c9a 0x158e2b18a0a8fef) (w 0xa25d0c5c31531 0xb8c44b4029910a 0x242c62288e0910b 0x2e9e48e88c912a2)) (q (w 0x4bc23f8d0b1709 0x5961458164825f 0x1a6a014c34d0051 0x70c2dc447f8ca6) (w 0x31f402c8c6e8387 0x2f6a22fcbfd08be 0x253a34dc5f513aa 0x19c4ae4b8580ce))))) (q (q (q (q (w 0x253c3018962976b 0x17044a74be792ae 0x2fc6033892b12ba 0x107423f898d025d) (w 0x1c12097c55f00f6 0x10441fa447f8aca 0x2cdc0038cae8823 0x17a44d386c08acb)) (q (w 0x125c1f88c7c931b 0x2ff60268cae934f 0x21822e3c5c71189 0x149a622c865175e) (w 0x1b7436349a7934e 0x31f60de82ca98df 0x1ec0fe858d1a0d 0x59c3664caf80ee))) (q (q (w 0x70e2ee81c29977 0x2422665c30914b1 0x176c5194cd380ce 0xd043884a338b1a) (w 0xb6e16d89688683 0x25a647e8b3d1205 0x337e4878b3d1229 0x27ec39483451701)) (q (w 0x157e2af86829703 0x231a341cb631255 0x25325b1c853176e 0x171e5b1895d0b8e) (w 0x2d8e2c881bf1951 0x8724b4c9691209 0x18fc637422f845e 0x16341d68bee976f)))) (q (q (q (w 0x73a5f7c1fd0c92 0x3401a4c6f831e 0x58c4d38880806b 0x2c52678c4bb02ce) (w 0x286a26ac4d50f36 0x12ec20e812f089a 0x1f24059412f80f2 0x54e0a98aa8889b)) (q (w 0x2d62410c5db1041 0xeb422c8b2b12ea 0x25d62c681fd17de 0x235250dcc9511fd) (w 0x2aa647f8cd7004e 0x153c4408bf509c1 0x20044674b158976 0x269c2bd84e09003))) (q (q (w 0x15ee25d854f0a42 0x242410f8cc511e9 0x17fc2bd81110abe 0x255c4b1895d1236) (w 0x1b6c36f86d300ce 0x1954363455f8a9e 0x29da2afc54f0abe 0x184c24c849d0a36)) (q (w 0xe9458a449d874a 0x127228dc41d1806 0x153c5c0449d8a9e 0x253c59e892a934f) (w 0x16f456388c70bba 0x1f743de87db009e 0x87c57988f4962b 0x4ac440890903d6))))))))) (q (q (q (q (q (q (q (q (w 0x33c408881610252 0x246c4b185ff0af6 0x1b6c36f86d312ba 0x19c38289570a9e) (w 0x33c458341298abe 0x157c2a787050252 0x4b428d412980ce 0x4a403c854f09aa)) (q (w 0x4ba095c57b0dbe 0x4a436f812b093a 0x2fba094c1290ac6 0x2e72095c1fd0756) (w 0x1d4c4d0852716ea 0x1164327854f135e 0x269c33c8ba8825f 0x4a4362847e893b))) (q (q (w 0x17ec21a447f80ce 0x16f42ee894f0d06 0x24e42c68caf0b62 0x231c2a786cd068a) (w 0x194424e876d14a6 0x1b6c4ae81290702 0x242436f891b12c6 0x23d403386d308fe)) (q (w 0x2ba4510443580ce 0x7f460c8c770976 0x11fc36f81290a9e 0x4a42a7812b086a) (w 0x153c3d481288257 0x1b6c4ba412b8256 0x1b7c3668079075e 0x32dc2a7807b0d8e)))) (q (q (q (w 0x4a4095812f0c9e 0x13c59e41298afe 0x1f6c46188c11176 0x24e2095c65b1632) (w 0x27bc466412f8d06 0x31241df443591ca 0x220a23fc34d04ca 0x25f44b3834d0a5a)) (q (w 0x2dc18c891f1292 0xc1c47c831d1162 0x127618988e3127a 0x24bc27784330991) (w 0x1c2405b854b12fe 0xcfc5ee84bb0eb6 0x24f418e88b1121a 0x32448f831311c6))) (q (q (w 0x309c24ec319093a 0x138c06c803489ab 0x22c418a89e4806b 0x13ac27684ef12ca) (w 0x1a276c92f127a 0x1ac4357851b8a7e 0x92c199454f8dc6 0x1622123c27b048e)) (q (w 0x1722afc495093e 0x160a0d7c367035e 0x158e25984390812 0xfd203ec0bf00f9) (w 0x13222bdc67b0cfa 0x176c572457f9846 0xf42328c58d0b63 0xd8e35886af06c6))))) (q (q (q (q (w 0x182c5e846c58dc6 0x270a382c1a30b86 0x36c0854753838a 0x259c537890c8217) (w 0x32e23d4c34d067e 0x29f44da48818eae 0x22042f088cb0346 0x24f44a983bb009e)) (q (w 0xf423d4c7a9083e 0x1b14441c6b30c36 0x258459e895b0dc6 0xcfc4b3890d0f52) (w 0x2594027833d069a 0x25d64a9893d00ce 0x23e448f8c5d1195 0x1b8c5a689b10ec6))) (q (q (w 0x68c2ed88ca9343 0x141447c869117ae 0x247c4ba8881169a 0x256c3ab86e30046) (w 0x13c49e8953167a 0x220456e89669103 0x254c02789610a46 0x33e2440c41f0866)) (q (w 0x247c00485d303f2 0x220420f82950f52 0xa3c5d547a989e2 0xcfc5b88ab89103) (w 0x269e34288e692eb 0x21024d7c16909c1 0x2dca4f2cb33147a 0x14b44884a3d8dda)))) (q (q (q (w 0x14b435f4a7d923a 0x22fc4cd89229573 0x24b24cdc93f1262 0x31542648add97d2) (w 0x251c301894095d3 0x2d0447b4b59927e 0x293c2a689e29683 0x1724201896a8a9b)) (q (w 0x22d447488f71682 0x25ae47588ef11e2 0x17244f1c403157d 0xccc0b18c46949f) (w 0x2bd447b4b418672 0x25ae4b58af591ce 0x259a5b8c685123d 0x1a144864b758d0a))) (q (q (w 0x2e7634288ec9703 0x10be025878d085d 0x26640d80991091 0x33fa1a0c3430681) (w 0x2f446174ba98b1a 0x1a841908b6a9757 0x2dae59e88ee8643 0x62e37885010315)) (q (w 0x2a9a5e8c14d0305 0x2a9e5228b9901b2 0x2d125ebcc9d0b6d 0xf945724b45994e) (w 0x2fa62ed828113d2 0xa1405181eb135d 0x5a467640a38502 0x95c41949af89be)))))) (q (q (q (q (q (w 0xfb442b85b712fe 0x105c21e83ef002e 0xfb627a8a1684af 0xfbe02b82111949) (w 0x1aa463488111371 0x20f46618784942f 0x19f450b879909de 0x1aa43fe85190796)) (q (w 0x44275800d001e 0x3c00680110fa2 0x146634283308797 0x3465e828914e1) (w 0x1fdc50bc011001e 0x273c3cc4a718612 0x31a440889b90eee 0x343e880b70796))) (q (q (w 0x219c41e800f0022 0x20444df8a711676 0x1fdc50b830718d2 0x1bbc2e987f48eef) (w 0x1dde3fb87870eee 0x44006800f006e 0xcf461587be806f 0x1a341df819f098e)) (q (w 0xdc132879107c6 0x2cec05b87e50fce 0xb34183883d0d7a 0xb1c661886706fe) (w 0x14643e189bf038e 0x19f43e883cb1022 0xe463484e70a8a 0xcc43bb80190202)))) (q (q (q (w 0x44006800f0ffa 0x1bc44e587848033 0x15541988019180a 0x3401c8c6909ce) (w 0x3627b800f0022 0x1aa2007c32f1105 0x10fc35b400d801a 0x6611681f28023)) (q (w 0x1ac2007c00f06c5 0xde36980550a36 0x23c201cc3710d61 0x32fc569405596d6) (w 0x2242080c28306c2 0x634074419f984e 0x8cc02e815302a2 0x1acc24182830536))) (q (q (w 0x3a20a9c3610d62 0x2f2a074c05702a2 0x206402e8b1d0136 0x120c141801301d2) (w 0x3a61b086b10d66 0x3a6074862102a5 0x546154889110b5 0x3a20a9c2fd0551)) (q (w 0x1ec1db40e98dc6 0x1b2424f86ca838f 0x2a7437d422d8f36 0xa5419f829707a6) (w 0x1acc2a088188537 0xf2e1d6800c8663 0x39427b8ad50d29 0x13bc2018aba87a7))))) (q (q (q (q (w 0x2f7453f88e6898f 0x1aa627b897c8a33 0x8c371829507a6 0x230c18388f087a7) (w 0x1e1636b86908eef 0x11ea3c3c6f10d31 0x159c0064799975a 0x1c9c3ea45698ad2)) (q (w 0x1e6e5e885808e4f 0x2d4a3dfc63f1731 0x170c45f47c385f6 0x16345f547d1927e) (w 0x1a7c21f8c5a8fcb 0x192c2c68b2b0fc6 0x157425d851f028e 0x13a20a3ca0508b2))) (q (q (w 0x190400644599066 0x14144dd46438c86 0x1f8e4ea8b608d3f 0x15ae0d182d10ad6) (w 0x1f9e0e285d70fc9 0x1fd630a84b50cd9 0x16ca3fbc4710be1 0x1cc00645ed8bda)) (q (w 0x1d9a038c07100ea 0x18b44ae40739a02 0x176c37289f680eb 0x2bfc04e86248ffb) (w 0x341ea8c1a813b 0x5ac54d43d58b1a 0x130c26080709023 0x19f414287688983)))) (q (q (q (w 0x20ce3fe86008ed3 0x8f402e84830f4a 0xa1c53a82a70182 0xf82060c36b0616) (w 0x7ac0a685b703c6 0xaa45e281af0cf6 0x290c241898b055e 0x6be375836b0616)) (q (w 0xcc404e84831485 0xc2c06081af0bae 0x2bfa04ec6eb06d6 0x3142dd864b0452) (w 0x1f3c03980df19c6 0x7144f487670e46 0x29d2039c09d0502 0x19ec2c7859100fa))) (q (q (w 0x174139831680fb 0xdac3d2848315fe 0x30f40f483e0813b 0x1d9c391824501e2) (w 0x20cc14081c513d2 0x1cc03e836b013a 0x36c4f4409d8616 0x16ec4088a2a8183)) (q (w 0x30430040f183d6 0x27436a80730ffa 0x27c40a68b94813b 0xc2c13c86e90e9e) (w 0x30e41ea41af86d6 0xf6c13781e903ce 0x58408241e387c2 0x9bc0f481e707aa))))))) (q (q (q (q (q (q (w 0x4dc22d882e820b 0xf5c10d81630772 0x1b543558155020a 0xa0c143807103c6) (w 0xaf41578bc50e46 0x10fc30d817b0186 0x1f40d7809d0c32 0x1ce185836b00e6)) (q (w 0x192c03ec64d0019 0x4161c98332813b 0x17b20bdc5db14b5 0x6be2c684771932) (w 0x22b449c84ef1255 0x78e20b80c7818e 0x1da204fc67d013d 0x14e467640a38146))) (q (q (w 0x7a611e81b083cf 0x86e27581e313d5 0x24245a18ad312c5 0x255c2fe87e1162a) (w 0x25944a288c71236 0x19c4ae894f1272 0x19346828ae105ee 0x1d4c5d985d50c56)) (q (w 0x38c05181e70f9a 0x155410d800d19c6 0x15140b4854b0aa6 0x78c27584e509c2) (w 0xb2c30040a3818e 0x7242ea864d1a0a 0x15540068ced1452 0x19e426d85530aae)))) (q (q (q (w 0x12fc25e80710cfa 0x262c5fe83d08437 0xdac3758a430d62 0x1abc23e86248453) (w 0x9161e8858114ae 0x1641868197091d 0x102c204891b0b46 0x1ef421c8ac707ee)) (q (w 0x1f6c3ee84a3009e 0x182c2968b430e06 0x12ec4a28939097a 0x574677426f929e) (w 0x102424085630d6e 0x8f459c42738816 0xaf6600800d0c4a 0x1ada185c0e10c01))) (q (q (w 0xaf2186c6b10afa 0x1254003830d0616 0x8a413984390966 0x19e4315826f12c6) (w 0x86c1f684bd00e2 0x231c01f895d0b7a 0x19f425f85d50bba 0x8a43c785cc8453)) (q (w 0x259425f84bd00e2 0x16dc0df803e8453 0x19e4114826f887a 0x8a625f84bd00e2) (w 0x72c2d58cbb01c5 0x258c58a8b4284e7 0x156c0b3891b198e 0x255c31580d70bfa))))) (q (q (q (q (w 0x9bc13982930b76 0x8a43df895d129e 0x24e44a2821b07da 0x12f403884bb0cf2) (w 0x78c0518067097e 0x22a2051c0c709d6 0x138206bc8b10c5a 0x154c0f1c4e5135e)) (q (w 0x86e2c7841b09c2 0x16440e48b390b69 0x6a400c8a088453 0x6a63798ba28033) (w 0x1332137c2191725 0x131403580b5015a 0x3152035c4ef18aa 0x217a139cb43146e))) (q (q (w 0x194c00642bd860e 0xea41d3800c8617 0xe4e5178b07061b 0x32621dccaff0d61) (w 0x58c1db43d588ea 0x12721dbc3390666 0x25bc52e43d78d1e 0x308427d849c8813)) (q (w 0x1ec1da440b8bc6 0xe845cd443980f2 0xa7e1a6829e88eb 0x133625f84bd00e1) (w 0x26c0a181470261 0x41419c8391001a 0xc3c44882a90666 0x14e6141872506ae)))) (q (q (q (w 0x139c33c84970bf1 0x193c621868f09c6 0x58c5fd800d0ace 0x58e1998339076e) (w 0x125e1418c91171d 0x17cc2fc847708b9 0x158e33c84bd0976 0x16c105862108b9)) (q (w 0x19fc0d881e90b26 0x125c15685631776 0x1ec10b833304b2 0xbf40b141e98506) (w 0x9bc10c8c910552 0x7a42c6867f099a 0x2cb20f4c5390506 0x12642fb420b8c96))) (q (q (w 0xa0c19c426f8be6 0x71e03c81c6892f 0x5760af815d0595 0x2d3224cc6e30d5d) (w 0x18f400645398dc6 0x24c05e45678c76 0x30f2049c0ed01de 0x175c5828a5d07ca)) (q (w 0xa4403840bd838a 0xf84125808c8523 0x1d0c036408d87b6 0xbbc1328345070a) (w 0x1bc44fb43e58b9e 0xae42bb84e68afb 0x15541d68695183a 0x1e6436b8b0709ee)))))) (q (q (q (q (q (w 0x15541e48393145e 0x168e5be8cc709ee 0x173606182fb0551 0x17b6142828700e1) (w 0x153a2fbc4f70f09 0x18ee52b8331009a 0x11aa1dcc3730771 0x1bac35a463d8c56)) (q (w 0x2f5c2d9464f86d6 0xc0613883008d1f 0x1aae0c086f307c1 0x1b2c1cfc39f0019) (w 0x28bc1cf8b068e87 0x534644439f9326 0x112a0a6c47b00b2 0x2324461840309de))) (q (q (w 0x230444b88bd117e 0x199a225c8c51176 0x1d040ef81b9137e 0x197462f87bb11b2) (w 0x9942e2894b0212 0x254c34e8915129a 0x1fec1a287788ed3 0x1e6648a8903131e)) (q (w 0x7a419e877918ad 0xbbc132847f11b2 0x13923bcc52d114e 0x2bcc16584cd0b5a) (w 0xdfc1c388ef0512 0x24cc29687990ef2 0x288449f89530ed2 0xbbc01d894d04ca)))) (q (q (q (w 0x139a3b4c8a7122a 0x1b5c2aa86c70b52 0xc7c5e582448ef3 0x5340c180c502ba) (w 0x19f425f84d908f6 0x1dbc3ab829a818b 0x1ccc46c89031782 0x24541778667144e)) (q (w 0x10742d280c5114e 0x1a544a9894d0b5a 0x1de43b489510dc6 0x3162f28a79124a) (w 0x28a412c82cb0ccd 0x12f425f800d0392 0x155c33c867d099a 0x31427384e50aa6))) (q (q (w 0x3162f2877912a6 0x292c4698b3d11a9 0x2a8c47084f70dc6 0x32446b415d8a16) (w 0x13c35d86bd02ba 0x2b343db89d313f6 0x2ac46f87b90f62 0x17f456387bb00ce)) (q (w 0x1aec064415d8b86 0x6840cd82048193 0x11144bd874b05e6 0x1ee43d889ad159a) (w 0x21942e185fd158e 0x5741c4838b105a 0x235a0aec0ab119e 0x237c467815d0192))))) (q (q (q (q (w 0x24ea064c0670156 0x13dc52385d915ba 0x4020aec96311ee 0xb8419c809b0286) (w 0x289a080c28306c2 0x23940cdc4f70dc6 0x3240ae81011212 0x1ec44d681fb00ce)) (q (w 0x65c60786850f72 0x2b1c3dd804f0b3a 0x25ea080c5fd0b86 0x21a4418815d8682) (w 0x222c428815c85e7 0x2194416815c8b5b 0xcf417985ad0546 0x2a8c08082010652))) (q (q (w 0x14242a3850b0a22 0x261c39489fb0156 0x1af424689ad00ce 0x119434287b713a6) (w 0x1ee43d88acd181e 0x1eec027859d032e 0x4062fe85c3158e 0x105c5e1849f03c5)) (q (w 0x1b1a0aec4fb0bb2 0x2dca0f1c6c902d6 0x29c03842f38dc2 0x244c1c28900814f) (w 0x22942b5893088cb 0x24fc49188bf11ae 0x2c474448d91da 0x233445a88eb1136)))) (q (q (q (w 0xbce2e982f28a23 0x2d1a263c4c7112d 0x7ac34745ad888a 0x2c5a143c281050e) (w 0x1e43e9436d86da 0xe4a1b6c36d0cae 0x6fc4e146e18d9e 0x328c64f88d08e97)) (q (w 0x52c2c585848ed3 0xbcc37183d10d66 0x162e36c839e8297 0x13342ed8bd31355) (w 0x1b6418f8ab08db3 0x133451785710b16 0x107407184e68b17 0x162e36b858a8f33))) (q (q (w 0x15c62b8841d0f1d 0x162c3d2c6d7160d 0x133466085628b17 0x23440f789128f6f) (w 0x1a520f7c911113e 0x1a522efc6910bbe 0x7ba15cc4e70572 0x244444f890f09de)) (q (w 0x11ec0a6818283df 0x227429680268307 0x22ca013c8a51132 0x22e23dfc8d105de) (w 0x1efe3df82e905ca 0x1efc44f88851131 0x1f4e1a68bdc8f7f 0x34429789950e61)))))))) (q (q (q (q (q (q (q (w 0x19f433c85b08ff7 0x1ff65d3895e8b63 0x20044598ab711b1 0x1db45e0480191ba) (w 0x31d43aa8943117e 0x30d44f28bdd0a5a 0x29e4400834d016e 0x7bc3fe8cf91436)) (q (w 0x11fa408c7bf06fe 0x229444c88970a5a 0x1ff440888ab1146 0x2bcc1bf813d03de) (w 0x1dd42da84dd0c56 0x12ec33c8a3d0d52 0x1efc26681cb0b16 0x57c23d48118b62))) (q (q (w 0x32417c18302bf 0x1374070878f04b2 0x10e4417868d058e 0x13340e584f70cfa) (w 0x12543cd482f8ba6 0x1a343c781830abe 0x2bcc16184dd01c2 0x13340e584f70cfa)) (q (w 0x30444a641838ba6 0xd343608c5f0fb6 0x243c0058914892b 0x16f424a8911113e) (w 0x235c08088d8892b 0x157e46d88d111ba 0x112c2af84950a69 0x18ac3718cf90b8a)))) (q (q (q (w 0x1074105878f0572 0x60c1bf882f0ff2 0x72c2d888110ba6 0x162c25d84cd0cf2) (w 0x1e43cc418389ee 0x11fc34288b48573 0x286c400852d04d6 0x15340f787fd0f7e)) (q (w 0x1234315865706f2 0x1a144b543798f7e 0x16ec0c7833b0ac6 0x2fec03b816706f2) (w 0x19f433c84e701c6 0x12fc15c84bb099a 0x162c67c85d30b7a 0x1a1428843798bb6))) (q (q (w 0x33e425d844b018a 0xc7c34a86e30b16 0x2d14467449589ee 0x11fc13285110c16) (w 0x1efc50d852d018a 0x22ea062c4bb091a 0x314414889700d6 0xf8c622876104c6)) (q (w 0x1f7c3c887410eae 0x14b4546826b0fb6 0x15340f787fd1436 0x137424a85630432) (w 0x1a5437183790b52 0x176c246831f0f7e 0x61425d85bd0ba6 0x60c15c858b099a))))) (q (q (q (q (w 0x2dfa062c4bf09ee 0x199c46985c10c16 0x9c02787570fa6 0x2cd45468aa90fb6) (w 0x9e5938b9d0a5a 0x6165978ce7080d 0x9e0f780271339 0x65c0c6818502c6)) (q (w 0x12ec519827f03e6 0x1aa451e84bf0572 0x19f40208019059a 0x19e4348858b07ae) (w 0x31434b831f037e 0x66266818309ee 0x65c0c28333004d 0x341432b81410452))) (q (q (w 0x6fc38c83d70032 0x1a4434b82cd063e 0xae40628a3d0d52 0x12fc266867d0cf2) (w 0x60c27b858b0976 0x193457984948033 0x133433c8a2904c2 0x136c26c84bf097a)) (q (w 0x642a98557001a 0x155c0f385db0ba6 0x6633c801909b2 0xe4419d8cb30665) (w 0x13bc1ba40278426 0x24a445588dd120e 0x155c23d40c59286 0x236a0b1c07902f2)))) (q (q (q (w 0x25a462787ef1086 0x2d0c06287db009e 0x3284225848d1436 0x1edc01380c58b8a) (w 0x139c15c85a9001a 0x16f425d84cd0cfa 0x3120c1c4bf01c6 0x3451480270c9a)) (q (w 0x19e40c184d90aa6 0x12fc25e84cd0cfa 0x16f45f1858b0976 0x1a5418c82cd13f2) (w 0x13dc00c86f102c6 0x6dc6668c8c804f 0x11ec1e78c50818b 0x1f3410484d907a2))) (q (q (w 0x19e400681c9032a 0x58e0b184cd0cfa 0x3140b185530571 0xc645f184bf004e) (w 0x6427b86f10d2a 0x6600c89f90ba6 0x240a013c7270a29 0x227447e88b70016)) (q (w 0x133c61340c591fe 0xc820b1c4cd1356 0x1bc44d841838c16 0x1f6a0dbc019030b) (w 0x158a0e4c9830e0a 0x3e423d41c7838e 0x1b5c4d98779145e 0x13fc07cc7850aaa)))))) (q (q (q (q (q (w 0xc2408541ef8d3e 0x2582085c4ff097e 0x7ce47981ef0d0a 0x247c4b381c912a5) (w 0x100c0c1420983de 0x1a1410441838b9e 0xcc085869f03e6 0x72447742098032)) (q (w 0x7cc10488e711ee 0x64019810b0d3e 0x82634288ca83e7 0x42c0f988b503de) (w 0x2c2a0f7c0190066 0x13fc0f7869f01f2 0x64019810b036e 0xbcc2d18c8681f3))) (q (q (w 0x2941e841ef8dc6 0xcf419f86b3121a 0x10cc4a981a31722 0x12ec2de86e30d0a) (w 0x168a052c1ef0d52 0x2dc20f7c6e305e6 0x7bc10481ef014a 0x153419e8a24814b)) (q (w 0x303c478800f0662 0x99447784030346 0x23a446688b511f2 0x42c05288eb11ce) (w 0x1b8c34a82cd0066 0x2cd40f7801909fe 0x42c07c82f303de 0x5ec00c8033036e)))) (q (q (q (w 0x29ac01940a58032 0x133433e83090216 0x155c27340f98032 0xea4006410b81b2) (w 0x7ce20d8856836f 0x16602c8aff166d 0x8262c7859100e1 0x8a6342851111dd)) (q (w 0x1acc11f8cb514ed 0x309a130c2f30d5e 0x1b8c130426b860e 0x23cc02a88e884c3) (w 0x98629b826084ff 0x19ec142c285050d 0xae62808040850f 0x7da190c4f713ad))) (q (q (w 0x288402080e3060e 0x8242ed84f71386 0x93403b8071037e 0x2d8c0df85b50cae) (w 0x8242ed812900e2 0x16dc0e2836c81c7 0x176c0f581f319ea 0x4a407180170412)) (q (w 0x28840e980a081c7 0x38c26184f70a96 0x100c2778aa48143 0x2a4411a81b481c7) (w 0x59402081b597ee 0x9362ed83071842 0x28605085db1479 0x2820aec15d1459))))) (q (q (q (q (w 0x3642b040a182f6 0x239a0bdc4bb09fe 0x1da444d88cd05ca 0x176c18381b486db) (w 0xdd632185b8836b 0x259c2918b250fd5 0x321bcc95b12a6 0x5ec05081471466)) (q (w 0x1dd4266815c828f 0x17640bdc4170c2e 0x257434288f30723 0x1b5c4ae43cf80ce) (w 0x19c4ae8b7d00ce 0xf3c66a88f287af 0xf3e033895d0d0a 0xd3454f8a391011))) (q (q (w 0x258427d83ce880f 0xf3e033895d07ae 0x7ae0f584df15e5 0x1a14479824d08f1) (w 0xf3c00c88dd126e 0xf5e033895d12c2 0x189c42381cb1091 0xf5c17e828117d2)) (q (w 0x1a14479806712ba 0x2c4c4a1444b92c2 0x23cc140893718ae 0x10ba23dc9610d0a) (w 0xf8c03f80d103c2 0x13c2a187410efa 0x221c40987db0fbe 0x100c177803b09de)))) (q (q (q (w 0x11ea03fc3cf1252 0xcf403f86c10b1a 0x1b8c4a6895f147e 0x13dc5238a270b7a) (w 0xf3c49488ab09de 0xbf4225837f126e 0x25745f488c50502 0x258434288f300ce)) (q (w 0x27844ae407f9232 0xb0467041e180ce 0x1fe0f0807e879f 0xe642db81e7079d) (w 0x1fc1eb41e18f9e 0xa2c14680f080ff 0x2d6c0b58cc30aee 0x3c627f8971083a))) (q (q (w 0x330a0f5c84703d5 0x7ac0b580f10cf6 0x13fc5ad8971083a 0x299426640f18612) (w 0xc2406d80f10cfa 0x1a14479807f01e3 0x1fe033895d12c2 0x13fc34a81eb8dae)) (q (w 0xf3e2ec87848613 0xc2418a807f014a 0x354272430989fe 0x338a104c2090b4a) (w 0x29140ae80d581aa 0x7ac348415d8bb2 0x1c2c49b41eb89fe 0x2ffc46e8bf9059a))))))) (q (q (q (q (q (w 0x1b8452a89070d2a 0x57403f89290d9e 0x23144a684ff0612 0x241a184c1eb0bb6) (w 0x1eb43ae89b70726 0x255416881a309e6 0x13fc52a855911ba 0x16f403f80f111e6)) (q (w 0x7ac2ed88c5129a 0x1fc36b830912be 0xc260198a6083d7 0x1ce1b580730d61) (w 0xa421c9c4f514d1 0x48c038428f851e 0x238c1748c728247 0x243449e88b11196))) (q (q (w 0x2efc5de80708523 0x10be0f588aa87af 0xa616c80b70051 0x22f216cca7d1225) (w 0x24b2225c8bf0a5a 0x257c464891d00da 0x4de009813680db 0x4d223dc0130261)) (q (w 0x5409840138026 0x2460488070802b 0x1c2098c28d00e1 0x4b4038409b8136) (w 0x2fe05f8070825b 0x1c206fc0df00e1 0x4840384127824e 0x486145813080e3)))) (q (q (q (w 0xa043e1413182e6 0x5ce1448474826b 0x86a146c53d04c1 0xa042e6421b897a) (w 0x11fe093858688eb 0x1352246c28b14d5 0xb9414f44958252 0xb3e1678974853f)) (q (w 0x40222cc4cd08b1 0xeec14d41018c5a 0x12fe05a87fa8537 0x2d6a261c5e71319) (w 0x5a460044d589f2 0x137e63a86a089b7 0x139e2ab80d907d9 0x176420b82570875))) (q (q (w 0xfe27d8a13007e 0x326a12bc1ef19a5 0x1b4c2b48a0b0ab6 0x95e12b89ed04ae) (w 0x1ba21dc1971541 0x152c2704511832e 0xa7a28ac4170976 0x148e46787570d86)) (q (w 0x242c29685151201 0x161229ac50112fa 0x152c27b86f114ce 0x18ac60081328a7b) (w 0x154457285b512da 0x37c07085910396 0x74c29e8b010242 0x14b4480854b1442))))) (q (w 0x86c052890d1216 0x14d427b85f70d52 0x52c21f41338a52 0xcc457c8499047e) (w 0x7bc4868c0f120a 0x23ec0e4890b0dc6 0x52e27b88b7119e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14942159955973048942596),(3,139101912670389),(4,9187564026181669257385),(5,3726625148993387438105),(6,13825851550),(7,140754468823227),(8,1139539913106489500),(9,981886984288174235),(10,981891931754954907),(12,1121512319115231384),(13,106115422937257),(17,16980467905),(18,250089580155203019694128889862),(19,1715923141249425434),(20,309517654213058414981201436697),(25,13423149193),(26,8191327261709099712665),(27,140204713017525),(28,1153060608666935469),(31,136902688022680),(32,13423018121),(33,136904835817669),(37,15089778950057228369924),(38,15906611389),(39,3449189),(40,102762421323924269040869396),(41,129758144192687),(42,107603031841645752912257078),(44,9335133493865227919517),(46,13691617436),(51,121),(52,14942214005766452543494),(53,3791296840221634264565139832245526067243171844),(54,49186547605533679750657356566578364441),(55,89464679944441726964629529),(56,873801142919995547),(57,1153060605781254313),(58,9150665994297548857451),(62,131407411789982),(63,17047617648),(68,869294245160394905),(69,111225787599531549473120301),(70,633897842784581568847280406688),(71,136904768413849),(72,13020446739),(73,46528578015425499835378633176240037896),(75,1896029738250698771),(76,55617266225360728415731863),(77,106663500800149),(78,16040943774),(79,950360688592978072),(80,136904902926505),(81,136351589793881),(82,136903359266996),(83,63475763668198435427893396),(85,34156213169750180115161129),(89,1148518522240155807),(93,10182981046451145187346),(94,1085468677548425385),(95,873797844385079445),(96,100617462030489),(98,7379535391383689314357),(99,136352864862297),(100,3651148199583492332650509724237865),(101,98966516727957),(104,693273021504083733080027897864),(105,9445818463005819003055),(106,15234965655),(107,9371999915327724838936),(110,76773947729005798654902398),(111,106664910143639),(113,34156139355743491956580377),(116,139104932552885),(120,16711606425),(121,13356357002219861401701),(124,1121512319115255988),(126,9408695262138332397730),(128,314470926080948848466913116201),(130,7121289991998116544671),(132,1144046262451822692),(133,118760544657561),(135,576945347238037414245242708116),(138,4828646273487268707177574572442548048733716484),(144,13020618931),(145,986394981894955163),(147,873801142920011931),(148,2089179),(149,318537529545647357278056378279935403892795),(150,986394983572717723),(151,136352864600133),(152,110513200980137),(153,75264192398029360336642106),(154,104465887043737),(155,981886984288190619),(156,7010587002960048496790),(158,8191250690068798955670),(160,127558516859051),(163,136903895883929),(165,338957795280096140723137831124869015175226),(166,77380107892409526124085405),(168,465521978842587035801467789464),(169,9187325326054764462228),(173,1032497610030232486351093956709),(174,136903292166297),(175,633897843854618838008507916447),(177,136903359135913),(178,14094360739),(183,140204713033935),(185,1058448729051619482),(189,1121523864054456488),(193,309519165702405862788157579305),(194,16711688345),(197,136902688121001),(200,855787295844130979),(204,12629004730224578821920678820347691012),(205,139104932520117),(207,1121515066820485285),(211,10773348923201055662114),(212,8892330563605519409309),(215,1067482319874113739),(216,94569275629730),(217,70729171052474814881349786),(218,9187302806406554730632),(219,1148531167496462510),(221,6004321182858131837627412322263048),(225,1071967225521758377),(227,628945479714160329815450108074),(228,4612194980714980483113),(231,819750800968704162),(233,136904097546447),(234,140204713058494),(236,140203773059223),(238,7221117235289283382089701510520868),(240,8560307179178692174007),(241,140754603065503),(242,74962256325243358968070329),(243,1044959373330792606),(244,75264303087504856045650072),(245,136905305038960),(246,14020390286112150356027),(247,140204713124032),(249,15973810371),(252,136904768495769),(254,140203504943294),(259,6369414459848786694576364610297875),(260,1049463522244313241),(261,129207784562854),(266,17114833137),(269,15571026115),(271,4612172442925231693850),(272,15385039471619571621961),(273,1342130966160039973),(274,14020939695025891532845),(276,7379517383583324110975),(277,140754603040958),(278,9445881497456609804470),(279,1053937981793280162),(288,70729244807920410675757140),(290,77380587588823535070912684),(291,58035376159544913910137000),(292,132504641519670),(294,9187424405246499430552),(299,140204712607802),(301,140202699317423),(304,139104932937947),(305,96718677764131257546375213),(307,1541621601013594069809542570573828),(308,14094344355),(309,136903694672041),(311,1062978719843999914),(313,4612172457220829257748),(317,864788446912544936),(318,1080978823360118984),(319,107603253436809653315608630),(322,1044959370512064680),(323,127555496992936),(326,139104932815035),(327,13020651699),(328,628929761649169814749556220012),(329,140203504746662),(333,93093486900918094309818421),(335,93091900179186579851739161),(336,139104396083420),(337,1121499673590669476),(348,136903761526921),(350,140754199961769),(351,107603769459207123638198345),(359,2398342472200383365140),(361,11363577185613537116185),(362,1116998272918429749),(364,1135026965750456384),(365,819747499278868537),(368,1139513522209980564),(371,16980517045),(374,2089201),(377,16980582641),(384,77380144655275690619691168),(388,75263011837936044373909652),(389,140203772985502),(390,140201558532283),(395,9445602263833278488729),(400,16711590057),(405,940911205944674543591858061438),(407,1139541013624758459),(408,140754468823228),(411,9335174003719872667816),(416,118779765975004035110010884),(420,1711436584656003117),(425,1711436584655953965),(428,112163139592379),(433,140754468831419),(435,112163139592373),(436,1080992561953103956),(438,864791196094103609),(439,11363577184513220182041),(442,1085495066834026654),(443,1135012671898730676),(444,628949711139100008939770052644),(445,623993719557086362710129983644),(454,864791192536604731),(456,136902688039080),(457,13893181590),(463,17181958337),(472,1144019871287689398),(473,9445872498505571590354),(475,628931575333132726761755623594),(476,9445872508402115453085),(480,17181958382),(482,1441187618913452049),(483,9482495752530923241638),(484,17181958319),(485,1148531167496429742),(487,140204444418249),(488,16980353196),(489,9335174026809078882329),(490,121510666264775),(491,8670987648569892683959),(494,130857051906214),(497,3547457),(498,2576175538828431410424475598225433),(499,1914070528260866115),(500,14832697541),(501,109961364144217),(502,14899814550),(503,9335124487216131694765),(505,819723859242360886),(509,13356146867),(515,4612140932571649712169),(516,8560181064094803370134),(517,1144051208040030334),(518,15906439365),(520,8338874188302630027459),(531,8892330561406496153753),(532,842270998262964375),(535,136905304703000),(536,1058450378654703779),(537,139651399532613),(538,114854815871939288167710774),(539,127557309112516),(540,1144028117692047546),(541,828761849184165909),(542,8560262138234951712904),(543,139104127639708),(549,981877086132871208),(550,1148549308901376159),(556,891808394939482262),(559,579423041849166354041236045975),(562,8043645209528924586047),(565,8781708649255677542556),(567,128452353245149422426865732),(569,3187019),(570,846777347407585433),(572,72542928631195542101860405),(573,981874339568910491),(575,8633950029289935356063),(580,55834228730646468528063383847441866777),(581,13577312604388730855503),(582,828762948092846233),(583,7785372775352185880728),(585,9445818463006825767088),(586,9187523504231926800510),(587,846779546430947482),(588,139104932954332),(590,76775977069031533172826238),(592,16644472884),(594,16913465468),(595,1513254010252525640),(596,3691844257058243372854155420377142),(598,128655075303530),(604,94569275646117),(607,225331686654209989168158941192),(608,14698569890),(609,72540161358351517690183740),(611,841850007206747510060953804840),(614,1728674),(616,864791195288543289),(617,6936791021115222990996),(618,122059885043865),(619,1121499673456353443),(621,131407411929239),(623,14020606462192798892090),(627,13490184345),(630,9372085510113487470681),(632,17047683198),(633,107599010113662765448470569),(643,1121528811856863385),(647,7121289989799294681252),(648,89466598585973777509982233),(649,122060489294022),(650,14698610889),(651,2535581006341135157495995430248489),(652,93094372479752616372772889),(653,139103053521077),(654,14020088508102268690485),(657,8539355011239827961607821564788761),(658,14020088508101865988149),(661,65138824701140879638390033269404278809),(668,139104932520089),(669,1153060608600137909),(673,3449113),(678,1144019870952112191),(679,139104932954293),(680,1085495067370872990),(687,39881586497194622887160601687030661161),(690,76472675576851569235566740),(691,132507192090782),(692,17114587310),(693,30528513220554930210021401),(696,1148548759682474147),(697,869298094726373530),(701,909835989534924979),(702,136904768495797),(703,841854844054084390767907340325),(716,139103053766828),(723,614074481177551579073395228692),(726,17780270328602092265278209970992627716),(728,136903359127721),(735,9150449850652828827709),(738,138554573144173),(739,136355549347945),(741,68311909709049317496742046),(744,16644489343),(751,633900564638689238027324522648),(752,136905372278937),(758,13020602547),(762,11363649248705535975465),(763,17114800360),(768,17047683254),(770,13134563722822712729677),(771,4612167960768899620909),(774,13134644787616005398605),(777,1148548761762881719),(779,1121523865799434408),(782,633902377916823782615863115967),(783,9335137999663073337517),(784,16711901371),(785,71939757254703061325463722),(787,1121500773102297254),(788,138554573168797),(797,1153060609539793077),(798,8670987632074533601391),(801,16175194270),(807,1139540462862344373),(808,1121525512113897641),(813,1711436585125814331),(814,111225787599531549674766384),(819,12214853732),(821,1139539364222836885),(827,1711436585461702716),(832,864783495015989297),(833,1117002666804420677),(836,9372062987717371166783),(839,8560307172580884021410),(845,34156102462244348481675305),(847,16712081561),(852,16980582632),(853,8892199941622528868505),(854,72543740504137260156035221),(860,140754468692156),(863,76776087758453691225178180),(864,1711499815500619836),(865,837768498012176421),(866,139104932954299),(876,140754200191145),(890,14351864145614343290884),(891,32644834507274265884655636),(892,14499438098204019703812),(893,810740298682105893),(894,14647012050793696116740),(895,14794631044877875544068),(896,15089787958356128956422),(897,37783101322573159686963280),(899,3449143),(900,3514709),(901,30528513220557679190515753),(902,3383611),(903,14315015698961427202052),(904,14499483139698522718212),(905,14610163604140780027908),(906,14794640053176776130566),(907,14942204997467551956996),(909,14351918195407746891782),(910,579387977797812130688010534940),(911,14610172612439680614406),(912,3547417),(913,1139516820879220884),(914,1121502422638174372),(916,3416379),(917,3252501),(919,139104932602009),(921,124258908332215),(922,3514649),(923,115462009970841),(924,3186971),(928,3449129),(929,9445881505703886594222),(931,3547433),(932,3186987),(933,124258304204963),(935,139104396091548),(936,37783101322573159686864956),(937,124258304319657),(938,3416373),(939,3449141),(942,3547445),(943,136904768561336),(945,1153058408301404313),(946,828762948898160788),(947,104465887043753),(953,97020134343198226938101768),(954,127556637876387),(955,9187532492732100952104),(958,3449161),(959,3481929),(960,3514697),(962,140204444549336),(963,1121523865061171384),(967,130855172759715),(968,3449173),(970,26599504284292136235868180),(971,2793753),(975,9372026982006338330733),(976,6789226077373867524248),(978,17114800318),(979,37783101309053563638030404),(980,1896155089556021301),(983,3383659),(984,3416427),(985,3481963),(986,67103500542411430606356636),(987,1071985918092099742),(990,3481969),(991,864790095777169465),(994,9372026982009962094644),(995,136902688022681),(996,1148549308901286047),(997,940911205944674543591455359102),(1000,981877085327663194),(1003,1711436584052023349),(1004,1085495066632831144),(1008,2576145827362085630820895456452649),(1009,11400542747849010880553),(1010,132506923630758),(1011,132506923229353),(1012,96718234826097957422948393),(1013,1711436585059000380),(1014,130307833176236),(1016,132507057873052),(1017,1139547609419489463),(1018,9445818464107142906061),(1019,8781713157805590585549),(1020,927846539149631651),(1025,1071985916682657955),(1026,63475763726756775992746132),(1030,824258248953856148),(1031,11363577188362316185625),(1034,109413689254046),(1036,1153060608599883932),(1037,6789217068525479542932),(1039,113260906176670),(1040,140754199945385),(1041,1121498018752151576),(1043,93091900251240875556249641),(1045,9187311813598091051032),(1050,136903694753973),(1052,113262516879511),(1056,4612172440176251281428),(1061,762626076966171254961583095862),(1063,131957099831405),(1065,136347026006057),(1071,140754199969961),(1073,140754199945369),(1077,15235530953),(1080,1017932277135982779),(1082,98966986522773),(1084,855785096552456355),(1086,37782916828106973918961705),(1088,846779545894019226),(1092,8781713157805590405283),(1094,1139540462862295221),(1096,11476992165),(1098,11585118262331840045098),(1204,107603031922750680258486330),(1209,1044959371652833443),(1211,196271215050844),(1212,9297969753449839763493),(1213,14462598659850004201478),(1214,139104932921560),(1215,14899888329),(1216,1711436585125814325),(1217,14020088508101866037301),(1218,869299194237984922),(1220,8892321554206771650720),(1224,1153061708312879279),(1227,15772303538),(1228,3481957),(1229,65893836623290890908794900),(1230,138550679953532),(1231,1148557009375445199),(1232,51180430196231512111440244049227251765),(1233,37783101282031965873807433),(1234,1116998272919437369),(1235,105565331120192),(1236,132506923385002),(1238,13355951676603929239594),(1240,140754200043673),(1242,13134550210373489336356),(1243,11363757331797856657444),(1245,16712081624),(1246,2040049),(1247,1121496924677259414),(1248,111225344855152482161532969),(1249,124258304204966),(1250,37783101282017120520429609),(1251,855784546461147286),(1252,2695465),(1253,1153058408301600951),(1254,1121528811856863416),(1256,127558516334631),(1257,3383679),(1259,136903694655657),(1260,3416405),(1261,844306542110895086072894922777),(1262,4612100396326712680473),(1263,1062978718233108643),(1264,16711688373),(1265,14056905430107817680969),(1266,58035302093306951146840084),(1267,1139547609419489464),(1268,100617462030486),(1270,140204712665263),(1271,1711436585125765173),(1273,869299193969549462),(1274,1148524020402397338),(1276,16712007873),(1277,3416445),(1278,122059885142166),(1279,140754603090110),(1280,7121298996997744017558),(1281,140754200043689),(1283,3481897),(1285,140754602934479),(1286,869297544769233046),(1287,1139515171880214682),(1288,855787295844245658),(1290,14056905430107817418793),(1292,140754200436937),(1294,3416421),(1295,267426484283590779530163814408),(1296,14698610838),(1297,1153058408301600949),(1299,1153058408301519029),(1301,113262516822174),(1302,130857454813385),(1304,2924841),(1306,1071984269831102633),(1309,9445602264933326889115),(1312,68311282479222263150575779),(1314,115462211051670),(1315,1121523865061089461),(1316,129206710624437),(1318,11585118262331840045082),(1319,14056905428457476399145),(1320,106663500800151),(1321,96718677764131257345040425),(1322,1153058408301502617),(1323,1153060608600146101),(1324,136902688047257),(1325,136904768299161),(1326,828762948696875158),(1327,130857656189129),(1328,9187347844600777834632),(1329,130857051668551),(1330,828762948696826006),(1332,118761148981398),(1334,9445818463005818880169),(1335,16980517051),(1337,136904835399817),(1340,131954818482281),(1341,8744675526429528965284),(1343,11363577188362450542617),(1344,9445818460806795624623),(1345,77380144857966262831521965),(1346,864793395117137981),(1347,9372081028500267327595),(1348,107212853936277),(1349,1117002117048836201),(1351,70126036294732757547163814),(1352,8560118013149794607240),(1353,14093884489946221781051),(1354,32644834507272614469509145),(1355,562164749229097569010686127702842412154884),(1356,4612194982366664163396),(1359,1711436584052072501),(1361,1711436585059000412),(1363,1085491769104736409),(1365,37783101282031965672382489),(1366,12544200349672429494297),(1367,869299193969524905),(1368,17181909176),(1369,1711436584656052269),(1370,855784546461098134),(1371,309519166034501308106014162985),(1372,5152356031834133709310666646134852),(1374,9187523484438033145992),(1375,1715930838636208196),(1376,12544240882069075992596),(1377,12544240884268300673097),(1378,136902151151769),(1379,111225344864161882050142249),(1380,68312352435422232300568732),(1381,732894659248564768110910160904),(1382,13355951676603929239626),(1383,13134568226422339837993),(1384,106115154256008),(1385,1139515171880214698),(1387,855787295844262058),(1388,869295345343127705),(1389,6490965342422546231178928872407093),(1390,1135017065582338117),(1391,4612181473217049231402),(1392,855785096552530095),(1393,1153061708514156719),(1394,9187523508078002978985),(1395,1711436585461702748),(1396,102767992727026588623478804),(1397,140204713058526),(1398,58035449946521208748359848),(1399,927844338582708382),(1400,3023169),(1401,104465886896278),(1402,9298023806544864845878),(1403,9371950397727291424942),(1405,1148533917349298342),(1406,792320012706673068035182886953),(1407,131957302050973),(1409,111225344864161881848815657),(1410,855785096552530089),(1412,37783101322573159686701104),(1414,855786745887121577),(1415,37783101322570960462118960),(1416,1711436585461653564),(1417,15168397490),(1420,309519166034519324153791078441),(1421,107603769945603031427776580),(1422,71637488735172821102379162),(1423,1071978771065200842),(1424,9335110951675620638893),(1425,869297544702107805),(1427,12214853716),(1428,130857655910566),(1431,1135019818925662388),(1432,100065759715352),(1433,4612172439626495467540),(1435,1139540462862434485),(1438,13134590746069744394313),(1439,15235383493),(1440,628945780359091657592909742250),(1441,1711436585126027349),(1444,1441187619047669777),(1445,77380587525766542479900867),(1446,140754199961753),(1447,140754200436920),(1448,96718234826099056934559785),(1449,855785096552530073),(1450,6491000004743129523869415578763320),(1451,9150512907099087233144),(1452,1135035763588440154),(1453,999917878626410649),(1454,6198790602642570936341),(1455,106115154256020),(1456,13134536690777708732457),(1458,132506923630790),(1459,100617462005913),(1460,1116958681842655269),(1462,812120101089506725772176728089),(1463,13134644789265474297892),(1465,17181909224),(1466,139654889177143),(1467,136904768495800),(1468,8855491103255029473344),(1469,1080992561953103972),(1470,17181909193),(1471,107598382910851810100584484),(1472,139650459451447),(1473,10920940896786378424337),(1474,2031716),(1475,6789217068525211025559),(1476,115462211297433),(1477,99139296374458968636465169),(1478,89620667891861),(1479,846779546229661850),(1483,102266125508775),(1486,119858982281306),(1487,106663500783767),(1488,4612194980716792545321),(1490,1153061708312797359),(1492,129206710657205),(1493,4612172464368527048740),(1495,10920940896787183771665),(1496,10920940896787183771655),(1497,1071980969417171119),(1498,16644964464),(1499,140203907596481),(1500,812120101089475198925517692953),(1504,96718751551107552183230505),(1507,136903694680169),(1508,11363577188362316226585),(1510,14020606465495427686492),(1511,1116998264529788969),(1514,1657386792662138897),(1516,1139547609687924923),(1517,13134590746069744132137),(1518,11363577191111565156377),(1519,1116961435118608493),(1520,111225787599531549473415248),(1521,136903694753975),(1522,111225787599528250737033264),(1523,1135043461243666541),(1524,136901480063145),(1526,1116993324109987880),(1528,136355549610089),(1529,15532721495754548740121),(1531,1121496923871936648),(1533,100065961246871),(1534,8744752085973725454484),(1536,131407411396759),(1537,17114456254),(1539,4056932568687735245241479412228150),(1540,96718677547953526690521113),(1541,1661887643107762212),(1542,878301993499820183),(1543,38387564218865824685367337),(1544,15532644956004581548073),(1545,139654889652348),(1546,30528513220560428238020649),(1547,250089580302831027576310767657),(1551,140754199847065),(1552,136902688047273),(1554,136902688121013),(1556,32644834507274265884696596),(1558,999917878626410655),(1560,131405465313438),(1561,16712007864),(1563,13356014728647979868202),(1565,176480005750844),(1566,70126036326258505030189222),(1567,93094372344652875566645301),(1568,132506923581641),(1570,10921283231934937759761),(1571,9372022455321329320094),(1573,842274297670394025),(1574,999917878626214041),(1575,17047142500),(1576,139102986444988),(1577,139101912670395),(1578,12544348970109601751060),(1579,1711436583985127484),(1580,37782916652445147639250992),(1583,309519166034519324153791029289),(1584,14698340505),(1585,106115422937241),(1586,1080969476504428716),(1587,279794096210731191758800363556),(1589,114855037223830736052527196),(1590,1153061707239186583),(1591,819750801170038951),(1592,1139547610493231288),(1594,1080966173539803194),(1595,7084410014100092207255),(1596,819747495520706613),(1597,139650460467258),(1598,7010587004609316020374),(1599,136904097546438),(1600,4612194980716792586308),(1601,100067638763572),(1602,864788446912536744),(1603,139650056773684),(1605,187475122028636),(1607,106663500832919),(1608,10403119253),(1609,140202632265903),(1611,932356736383549611),(1616,9298059832042410147964),(1618,9335124487216131555484),(1620,127558517121190),(1621,16712081609),(1622,579416390875122137171707232309),(1624,17114800363),(1626,1080994218401947820),(1632,1058459173606678686),(1635,17114833086),(1636,136905372541121),(1637,136902688039065),(1639,111225344864161332093001769),(1640,72544183117894342329352276),(1642,1121515067961434281),(1644,136904768397465),(1645,14020088496006164389947),(1646,113261980008599),(1647,107601777508084738412945472),(1648,8191300225265311137942),(1650,30226023524740091458338844),(1652,41875550195240393435299085629395517612),(1653,71939757254703061325463727),(1657,109413085233310),(1659,76775645036654204500426950),(1660,9371846808337248354430),(1663,124258908332213),(1666,9372026984762365821119),(1669,113813078073507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475458 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed229ac72f0189 0x16040a6827d08e2 0x14b4480854b03a6 0x52c37885351216) (w 0x233c29484f7014a 0x100c2e989070bb6 0x4cc2ec88fd1206 0x13243cb80ea8267)) (q (w 0x10ac0dc8a6281d7 0x1634589414b83be 0x303c29689051202 0x86c486890b0bda) (w 0x26f448385f70d52 0x4cc27b89d7116e 0x24346078904829b 0x241c37181ef14ae))) (q (q (w 0x275c45b88fb137a 0x17b458941ef89ee 0x152c270841b0b4a 0x242c29689010976) (w 0x14a4201814d03de 0x4cc27b88fb11fa 0x2784099414d9206 0x1e1463d414d829a)) (q (w 0x5342ec8501148e 0x4c432841338266 0x4ce09988fe829b 0x2e020f7c0231215) (w 0x16341eb44718d9e 0x25a46588b8087af 0x241c47f816302ba 0x22dc027831d137a)))) (q (q (q (w 0x23ec4c181c90fb6 0x26f4483890303f2 0x13fc238869082bb 0x233a0aec15d1216) (w 0x23f20aec15d19b2 0xa4467803f1556 0x23fc099890318ea 0x242c44e89bd120e)) (q (w 0xa60ae88fb0d52 0x1f6c63884df1215 0x14445b87910632 0x278446780b70ad6) (w 0x26f447f813311fa 0x240c014815d113a 0x5763788b7c80a3 0x242a014c02900a2))) (q (q (w 0x4cc37280519532 0x100c2de89bd120e 0x23fc2ec88fd1206 0x25a44d181ee82c7) (w 0x4cc26287931332 0x240c20189bd120e 0x23fc01485d911fa 0x13bc4d8889c83df)) (q (w 0x176447e88ff03de 0x1420b1c02902c6 0x26f4483813304ae 0x23f448184030b7a) (w 0x14647f80290bb2 0x100c2de81331531 0x23fc2ec88fd1206 0x7be4de89070052))))) (q (q (q (q (w 0x166c36185fb0a9d 0xefc3b7804f0b3e 0x242c3718331067a 0x1534607890503de) (w 0x16f41588051121a 0x176447e89030806 0x23ec13282d711fe 0xa42ed88b702c6)) (q (w 0x6d2014c9bd120e 0x23c14582810082 0x1462ed8ae5029a 0x239446780f10189) (w 0xc0c3c340c58052 0x58e5f4824c829b 0x242c3718a270189 0x13dc13581331532))) (q (q (w 0x23fc201802911ca 0x26f448389030b82 0x1b8c5be40c591fa 0x23ea126c0c503df) (w 0x1bc466a8a470a46 0x176447f850116fa 0x23940628ccb113a 0x31d435087db0052)) (q (w 0x9344858133137a 0x31661e82c28053 0x4ce49a8b431281 0x93652881610029) (w 0x936126816108f5 0xbdc1c78a0d130a 0x12bc33642579646 0x19c5f344718baa)))) (q (q (q (w 0x5fc13b805c895f 0x1bcc1b383db07b2 0xe5c1cc800c82ff 0x18243018ce486cf) (w 0x137e20d812087b7 0x148e33c89730999 0x138406c80d503cd 0x139206ac52309ca)) (q (w 0x26f442741e78a46 0x16e2257c69d095e 0x3229ac5d7038a 0x16ea29ec5530aae) (w 0x1e3c06f82c10b1e 0x153e2b486c68583 0x222acc6db15c6 0x155c61640098316))) (q (q (w 0x243c43e88d28ab7 0x20aa2b0c9251176 0xc7418a88b510fa 0x6dc365456381ca) (w 0x15ae2c780de836f 0x2f8a2bbc6bb00fd 0xa40f6858589ee 0x2bf22c3c8d90c16)) (q (w 0x2f8c54288d10f7e 0xc9446e88b301e2 0x128464187df07c6 0x19c27b88de8b17) (w 0x1a1421a458b8b16 0xc942c584a10b0e 0x10d646c88dd0c16 0x161e45280b71261)))))) (q (q (q (q (q (w 0xc2a035c52d00d5 0x32185c3ab075a 0x78e0b781e3174a 0xeb63638ba50ad1) (w 0x1b2436383a70ad1 0x168e305865a8b17 0xf021e7c4f7079d 0x96441c45a58dae)) (q (w 0x57e03c815e8b73 0x194c3d28569001a 0x13dc36b863f0caa 0x2d521e7c3cf0b4a) (w 0x1d5c1f1884b0d0a 0x208a2d2c7db0fbe 0x182c2e6c9530d0a 0x304c54285a503da))) (q (q (w 0x7ac07280290a9a 0x1634438454d859a 0x17de2e285a58436 0xd340d185a506f1) (w 0xde648f88e31196 0xde4342856311cd 0x15342fb85cd14f2 0x1aa434b808f14b6)) (q (w 0x13dc07280a513f2 0x1aa40478c13079e 0x7244654379879e 0x247c4a988e30a9b) (w 0xf3c0788c1303d6 0x23bc25488e68ac7 0x7ac60985630d0a 0xf3c1bc80f10b7a)))) (q (q (q (w 0x12a61bc81850bb6 0x17ec3628c170051 0x11822b1c3cf123e 0x13842d2c3f50aa6) (w 0x21c4359841b0906 0xcc435c8363081a 0x26842fa833d121a 0x158c5bf87ad0eba)) (q (w 0x238c46581a3127a 0xf3c48f8953125e 0xb3460f80a5030a 0x120e27b86e30d2a) (w 0x106c2708b4b0b49 0xa34206800f10e2 0xa3637184f706c6 0x23bc475870b11d1))) (q (q (w 0x269c19f8685116a 0x120c1468c830052 0x1a5460f82cd0412 0x16f425486e30a72) (w 0x61427b80a506f2 0x168c30589e28413 0x23bc47488f711d6 0xa42de81eb0d0a)) (q (w 0x6144d380f10dc6 0x336407884f714aa 0x2714465428d8412 0x259c48f895311f2) (w 0x176c078828d06f3 0x33640c281eb079e 0x13dc1048a550dc6 0x14b454c428d8052))))) (q (q (q (q (w 0x8640e38802881b 0x16340e3ccff099a 0x2dfc21d84ca8907 0x120a21dc90f0806) (w 0x22d402a8ac70c56 0x1ef421d868511d2 0x1f6c3ee804f0f22 0x182c14183cf0d42)) (q (w 0x1542968b9c80ab 0x7ac3338b270c42 0xa342de8315030a 0x3c41048cd90bb6) (w 0x16a4085800c80ab 0xf3c241864d0c96 0x42e0788cd909ee 0x24f42198ab91291))) (q (q (w 0x3c40858c1300aa 0x6141e7828d0c42 0x16f427b8a550dc6 0x12b202ac20919b2) (w 0xde44b042098c5a 0x238c28b8960851b 0xde64b3895311f2 0xfce2bb868507e5)) (q (w 0x247c4a9854d12c1 0x120e471843b92ce 0x12a646683cf190d 0x54a0dbc569036d) (w 0x321433841538502 0x410345178282 0x4a403f40018176 0x15362ee8a90840f)))) (q (q (q (w 0x17ca2b1c62d1599 0x10c2bd45a58c6e 0x17b4142845b0836 0x29fa021c58d1626) (w 0x155c6064285868e 0x13dc25e8c7f09ca 0x3e371800e897b 0x15ee2de84330d7d)) (q (w 0xa41bc89e10519 0x232c13086210866 0x16f4146c1290142 0x17642bd43798bb2) (w 0x1f74310832a8af7 0x2cf429689991292 0x256c4b08585127a 0x15ec2e6c92f12ce))) (q (q (w 0x24a2bdc1090bb2 0x1c44396897b02e2 0x30240d084230dfe 0x1ef41f18b6f1382) (w 0x1f743ef804f0a86 0x2a8c20084030fb6 0xec17782651742 0x249c20189348127)) (q (w 0x4cc3ed804f0b36 0xf3c08485c512b2 0x2a8c296893c8267 0x13c15f4171879e) (w 0x5c41e7892f0fb6 0x1764099862d1292 0x1fc1e781090b7a 0xf3c0998a87079e))))))) (q (q (q (q (q (q (w 0x287a099c5d90b7a 0x12ec2a58c7f081e 0x100c461803b09de 0x31842564171924e) (w 0x5c4454812912b6 0x176c2de895b06d2 0x4a408485c50bb2 0x81c09941718266)) (q (w 0xde20b8c1710c5a 0x4cc09481710af6 0xcf425e80dc8267 0x1fa420780a9032e) (w 0x10ac37b802900de 0xec27780e9123e 0x13dc4588cf9106a 0x1e043a383e300aa))) (q (q (w 0x10cc59e87ab0f5a 0x232c09985bd127a 0x17f42ec892f0bb6 0x23e44ad89610212) (w 0x33e427b8a2681bb 0x176406e86e30a72 0x3761e781330bb6 0x35c005819b0f89)) (q (w 0x230c49388f101e2 0x4cc342807f0c5a 0x1aec08485d90bb6 0x15fc2cf413381ba) (w 0xda20b8ca1d13b2 0x27e406ec0dd0266 0x68606e8b728267 0x682103c6850eed)))) (q (q (q (w 0x3c425641a18dc6 0x10060e48b7a86f3 0x2de2103c62d040d 0x37410389dd16ee) (w 0x35c31681a112b2 0xb4a103c3690d76 0x1a840d187db0eae 0xc0c2e2810911e2)) (q (w 0x37437884f70d32 0x18b406b81a112b2 0x1aec3e2820706d2 0x108c2008b788847) (w 0x18b40d08959040e 0x230a103c6bb0f8a 0x17140508b3305d2 0x14b44a086210052))) (q (q (w 0x25643e280b7040e 0x18b435d80d70342 0x13dc52340d786d2 0xde406e80d70412) (w 0x28b206bc5770c5a 0xf3c4b042078c2e 0x107440f420981ae 0x19e426685b30b6a)) (q (w 0x35c1e7895a86f3 0x35c1e784828803 0x3743548315063a 0x108e4e48aca863b) (w 0x2522241c0b71851 0x24c29685cd051a 0x18bc31881090876 0x247c449881d10b2))))) (q (q (q (q (w 0x173c49e89670f3e 0x13dc24e88cb125e 0x10040d0831d1162 0x81c10480d701ba) (w 0x35c27b862b093a 0x37461983cf01ba 0x9844b340938266 0x27843e540dd8252)) (q (w 0x14b44a486210656 0x25842ff869d0d42 0x218c458410992b6 0x14bc38786f5015a) (w 0x7fc1018467088e 0x1c244d68acd098a 0x1e8c3d586f70f5e 0x107c59e840309da))) (q (q (w 0x1b8c449881d10b2 0x4ce07480290bfa 0x256c09985d9125d 0x13bc24141338b7a) (w 0x81e02a88b08343 0x238c2ec892f0342 0x24c4a985fd0266 0x1aa42de895b12c2)) (q (w 0x42406e89671292 0xafc49740dd927a 0x25844a98c210213 0x3743ed804f12b6) (w 0x2b1c48f41338626 0x7bc084420992c2 0x258406e87db009e 0x10ca084c95b12a6)))) (q (q (q (w 0x82458d88350a02 0x17f42e1810912ce 0x24c09988cb12a6 0x1f6c027895b12c2) (w 0x42606e87dd0f7a 0x238a099cbdb12a5 0x4cc46542098f52 0xa363d487da8267)) (q (w 0xafe08488e301ba 0xafc497840b0265 0x1f6c027810911c6 0x3764b0895b01ba) (w 0xccc1d183a10019 0x4ce3e3803e8213 0x57421d42bf91c6 0x32ac28085d912fa))) (q (q (w 0x20d408542bf857e 0x1f6c27782091162 0x252429686a11346 0x196406e893d0c42) (w 0xafc49784f70c16 0x1df42c6814a8217 0xbbc3ed862b0e82 0x247c132865b1632)) (q (w 0xa4401d84ef13c2 0x24bc46585cf1162 0x24f4014865901ba 0xafc02a82bf0866) (w 0x42e305810b0cb2 0x1d64503806f040d 0x247c47181a30bea 0x3c011863b0052)))))) (q (q (q (q (q (w 0x232c08589670dc6 0x196406e82bf125e 0x26f44b040dd92a6 0x19fa06ec0dd0217) (w 0x1634620414b851e 0x183c4bb860c840f 0xa46090867e8413 0xa4415b841b1651)) (q (w 0x13dc37186950cfe 0x13342ad42918b1a 0x2bcc0e6800d09f2 0x69a15fc0db0596) (w 0xa04287431d8e76 0x176c27b84948657 0x2e22200c12901ba 0x1340694433899a))) (q (q (w 0x1bcc0c086ab07be 0x1634028404d84e2 0x218443480a100a3 0x21ba138c2e9050a) (w 0x1440fc8869059e 0x68c43080a10bb6 0xa74138885d19ca 0x11402383470532)) (q (w 0x18402f80490106 0x182c0f640a180c6 0x176c2f081f903d6 0x2984539814c83d7) (w 0xb34168886f10d2 0x7ac43088270bea 0x14143aa89fb052a 0x2a405b885d10fe)))) (q (q (q (w 0x21ec033888b0142 0x27ec3eb87550a5a 0x260c18e40a190ee 0x7c0c4842f0e2e) (w 0xa6414e82e305ca 0x4742868a92803f 0x1dac032863513a6 0x15dc28e8b510446)) (q (w 0x19654f813b070a 0x47649b8bdd085d 0x1960c48065034d 0x51e4538147127d) (w 0x112c63c8c610f7d 0xb9405d8cdb028e 0x260c032829705c6 0x1d343958739023a))) (q (q (w 0x1c5c389870f0e76 0xa5400f801d012a 0xeec0508755068e 0x26042368895044a) (w 0x1ca41c28a4d0276 0x169200fc9fb153e 0x7ec00f84af0b1a 0x26041c285fb112a)) (q (w 0x217a00fc72913f6 0x2f2414c88bf059a 0x24c41a388a50b0e 0x24fc292894280cb) (w 0x27ec03281f90ba6 0x24ca032c6f10eaa 0x15da04ac9fb18ae 0xd1c04a8525169e))))) (q (q (q (q (w 0x2ee4fd80650de2 0xa544138b5d0df5 0x4761a38299136e 0x2ec1668319012a) (w 0x1d541a38065030a 0x19416c87d680cb 0x19600f89fb0d3a 0x2dc45c81eb113d)) (q (w 0x1a641668299104e 0x24642e986ed09ee 0xa5448889150a4a 0x7c3aa89fb068e) (w 0x47405b88a6803f 0xb3418c831b0532 0x2fdc4604095868e 0x2f2402088ef032e))) (q (q (w 0x229c2808285101e 0x1bc41a381f90d32 0x229c63083f28177 0x176c4608bc913de) (w 0x27ec1a380bb0ba6 0x7c0328755012a 0x10bc5e488c480cb 0xd1c34985d30bb6)) (q (w 0x14943aa80950de2 0x19600f89fb00ca 0x228c08e82e91179 0x24dc2e981f90012) (w 0x1d544fd82950a4a 0x1944998065003e 0x24f200fc4010013 0xd1c1e7894918ae)))) (q (q (q (w 0x7e00f800913f6 0x153a032c0671289 0x24fa04ac6c9073a 0xf0205dc9330a5a) (w 0x12bc08ec6db0c72 0x25209dc9fb13de 0x257204ac6df0c92 0x4ec00f89ef17be)) (q (w 0x2e1209dc06713f6 0x27ec00f89ef0c16 0x51c09d807e828f 0x1d344da8000829b) (w 0x1c5c17485c90e5a 0xd4c463892b0dfe 0x253c3f3858d1882 0x1ca450e80670c02))) (q (q (w 0xa5c09d801f0142 0x4fc236814d003a 0x1d541a3829d0d4a 0x27ec4f784af0bce) (w 0x4fe06f80a68003 0x2da446387e717cd 0x27bc000869d0c02 0x51c4ae89fb0276)) (q (w 0x1452000c067003e 0xa344c0401f89ea 0x7e44eb891f11c6 0x3742ed892f0a0a) (w 0x4ec07188b08277 0x24bc4b389530c16 0xc8406e413b927a 0x51c09d88e2828f)))))))) (q (q (q (q (q (q (q (w 0x51e37186928277 0x176c0a3813b0215 0x13dc24e410b81ba 0x42e06e85db0216) (w 0x376085840b01b9 0x115c2f8410b89e2 0x72c0e680bf001a 0xb1a09dc58d0b56)) (q (w 0x5362c685bb1802 0x16ec27084db09c9 0x30020c2c58d0836 0xf1c4e541a781c2) (w 0xef442e886f01ee 0x1e0c39083e301da 0x3340a6840f085a 0xcf41bf81670556))) (q (q (w 0xa8c31382fd137e 0x20404180870502 0x2b0443b40f7810a 0x2e2c054877b13b2) (w 0x2e2c43941eb90e6 0x3b415983bc83db 0x7b43c1872107c6 0xc3c18a886f10ba)) (q (w 0x20404181eb0556 0x65c07b8869010a 0x3b62de85d910e6 0x21404183810779) (w 0xdac588888e8447 0x27ec1f1822310de 0x2e2c19e877b0f06 0xcf4076828310da)))) (q (q (q (w 0x3dc43485d3110e 0x16f42ec8873032e 0x2140438be481db 0x88e371833081ef) (w 0x1acc43b85290441 0x88434581848443 0x1df43dd80f7111e 0x19f42f681ed0ef6)) (q (w 0x21cc2e988870b7a 0x7ac15641858bb2 0x2e0c0768185032e 0x16f4042808103be) (w 0x184031804519ca 0x1764023804900be 0x2f52076c0671116 0x10b420785bb0c56))) (q (q (w 0x1d143a087810f76 0x1634040808701da 0x21cc2e988870b7a 0x3b6033888b0bb2) (w 0x6163a287811715 0x20407681b903be 0x11467285bd010a 0x12402f806100c6)) (q (w 0x222c2ec8873008e 0x61462240ed80ce 0x33942de81d101da 0x17c0308063008a) (w 0x176443980470092 0xf42076c0671116 0x17ec2f984990462 0x21c5ea86650c56))))) (q (q (q (q (w 0x3dc4478223010a 0x163462287410f76 0x18c0228ce50b7a 0x11c024805f00c2) (w 0x19c44585d3110e 0x1b8c31d40f783a2 0xe1c1518868830b 0x1a8c1e18197067a)) (q (w 0x1d044fd83e31706 0x19943dd87b90f82 0x20d41e7886f01ba 0x3dc0c2888f0c16) (w 0x174c44380ed09d6 0x20c04380671116 0x11467285bd010a 0x12402f806100c6))) (q (q (w 0x67c56440ed808e 0x21b415184750c42 0xb5c32d885d10d2 0x163441a886f05de) (w 0x3de351833d059a 0x67e43984eb1715 0x1bc443282e310dd 0x27ec0cf869501ee)) (q (w 0x19943dd87b90efa 0x174c2ec88870c16 0xb342de8085010e 0x18c0228ce501da) (w 0x11c024805f00c2 0x67e033888a81ef 0x217207bc88f01ee 0xb44174886901e2)))) (q (q (q (w 0x5342d48ca483d7 0x10fc56c88910276 0x1c8c0448281054e 0x2174434886506d6) (w 0xbd416f82eb10de 0xb342c681d105e2 0x2192044c0f701da 0x21bc3df8b4d18f2)) (q (w 0x222c01186e3030a 0x74407680f70112 0x3b60dc87e48113 0x77a07bc2f3033d) (w 0xf5209dcbd513a2 0x1adc2d985f10b32 0xcf42fd862b07de 0xf143328bd510da))) (q (q (w 0x1d543b887bb0bea 0x311439f8a070e82 0x744042808710ca 0x3dc44385c30b1a) (w 0x3de044802310de 0x1dc43a087bd0275 0x163404280810ede 0x61407b413b8112)) (q (w 0x51a07bc0671116 0x19c44580f7059a 0x1eea07bc87f0112 0x2243f2414d9822) (w 0x21742838872830b 0xba42e4886f1116 0x75c0ed82e305d6 0x75e0d180850102)))))) (q (q (q (q (q (w 0x17cc3f88125035d 0x28443683391352 0x6140dc81d70e7e 0x219407b888f0b1a) (w 0x1140448ce50c6e 0x12402f806100c6 0x439f4125808e 0x6e414781d710da)) (q (w 0x2d943f289a907e2 0x22467280f7111e 0x17c0308063008a 0xef2000c0470092) (w 0xdfc1ad886f05c6 0x1dc4436862308d6 0x20c39f8a070142 0x75a0c2c33d010a))) (q (q (w 0x4092818501da 0x124022804719ca 0x1634031806100be 0x219407b888f0112) (w 0x315c43b40018c6e 0x19c445862110f6 0x6e40eb873f13f6 0x3dc447833d0fca)) (q (w 0x2243f28b970112 0x1140238ce50462 0x18c030805f0092 0xf12076c00110ca) (w 0x496503877105c6 0x28340c2ca3b0499 0x222c31083030dde 0x21b41c7857300ce)))) (q (q (q (w 0x6e40eb873f0142 0x3dc44780890fca 0x21bc1a68124835f 0x63c0e781d7035e) (w 0x7443f281410372 0x3dc44780890b1a 0x21fc076800110ca 0x170c305814c8003)) (q (w 0x184031804519ca 0x221c023804900be 0x3dc44788650002 0x339430585c30cca) (w 0x21c0238001110e 0x18402f8049008a 0x3dc447808500c6 0x23c6488a108003))) (q (q (w 0xe1c436886902a6 0x2d2419e834506fe 0x3dc447813b078a 0xf3c449886f0112) (w 0x23e00089bd110e 0xbbc34b850510b9 0x170c43f40ed859a 0x221c076808f01ef)) (q (w 0x23e4378089137a 0x21ea092c0f7110d 0x67a09dc86d0c42 0x15f40cf408f811e) (w 0x60448001011e 0x1eec0278b3d10fd 0x221c04985cf0cc6 0x29644de887310ee))))) (q (q (q (q (w 0x1c740428087062a 0x124030804500be 0x19c445804700c6 0x17f443f40898002) (w 0x23e04280870cc2 0xdac44787eb19c9 0xbbc153886f067a 0x150c4fd80ef059a)) (q (w 0x20404187bb0f72 0x11402f80010e3a 0x11c031804900c2 0x506044885d0152) (w 0x1c7432c8093011d 0x124030804500be 0x221a047c04700c6 0x6be047814d937a))) (q (q (w 0x19c44580010282 0xacc07b81de8283 0x2d2419e82a310d2 0x21bc17780e7078a) (w 0x150c04280810106 0x1f041f187bb0e82 0x44de8887011e 0x21740a084eb106a)) (q (w 0x19c44580a90112 0x1dc43de81ae8113 0xc3c19e886f078a 0x22415582ad059a) (w 0x22600080671116 0x17c024804507b5 0xf12073c06300c2 0x3de1a682e31876)))) (q (q (q (w 0x27640508c550275 0x2dc27780ef0e62 0x32ac42e887310ee 0x174c040808303f2) (w 0x13c5ed887e8103 0x24c33080a18f76 0x2140438081110e 0x39c0f580f710de)) (q (w 0x11402f80010e3a 0x11c031804900c2 0x23a077c08910ca 0x11402f871d0142) (w 0x11c031804900c2 0x221c000808910ca 0x226077888f05e6 0x33945d78a3117b5))) (q (q (w 0x17c0248045008e 0x23e443806300c2 0x21ba044c089033d 0xb3434980ed0de2) (w 0x17f4605865e8143 0x16f42e988870126 0x65c04280870142 0x438e8ce50112)) (q (w 0x124030804500be 0x197a050c04700c6 0xbcc44380930bfa 0x28743dd8b6f111e) (w 0x21c5c1873f0e82 0x11402f871d010a 0x11c031804900c2 0x21c2e1814c810f))))))) (q (q (q (q (q (q (w 0x339404481970142 0x17c0308063008a 0x67c00080470092 0x21941408868810f) (w 0x222a044c2eb05be 0x286043808903d6 0x21bc0448ac51115 0x2194140886905ae)) (q (w 0x2172044c0870142 0xa04434808905ba 0x22604380a110ca 0xa042f6841b0979) (w 0xf0a050c19f010e 0x20c1c08bd515e2 0x2b144374083810a 0x221c04985cf0106))) (q (q (w 0x222c3e389bd10e6 0x21b443480a100ce 0x21c00082830502 0x172443f40838112) (w 0x2160928cc910e6 0x2241798081111d 0x214047808310ca 0x11402f80010e3a)) (q (w 0x11c031804900c2 0x67c04188650112 0x1c74055887e8103 0x124030804500be) (w 0x20c432804700c6 0x24c443808110de 0x216033888b0002 0xbcc44780e701ed)))) (q (q (q (w 0x21bc033888b010a 0x1c7404188650102 0x12402280470002 0x6031806100be) (w 0x116140836b0a1d 0x2e1c27081ab0999 0x1260988a8e808f 0x6da02fc07100b9)) (q (w 0x1b6c2ac8ae30c8a 0x222c1e7889280c3 0x1a14434406380ce 0x443084f704d6) (w 0x603180671116 0x1a82031cc0711dd 0x260c05d408198d6 0x23da040c08105b2))) (q (q (w 0xbcc4a2406380c6 0xdac35840839286 0x1e408483b6810b 0x114402e407980ee) (w 0x8641088127023e 0x2a0412589fe810f 0x19c42840898baa 0x286182848c811f)) (q (w 0x20c2055c55309a9 0x20b452380bb8d0a 0x2ea073c8450392 0x108c21540bb84d6) (w 0x2094277840305de 0x176402a883b107e 0x2ec41485c301ce 0x21644268855106e))))) (q (q (q (q (w 0x1bb437186f109ee 0xbc0158031079e 0x26d441f40bb908a 0x2ec40d1873f143a) (w 0x20a416885c901cf 0x218c418882d0ec6 0x20ec42280f109fe 0x39a076c0bb16fa)) (q (w 0x2094511882d05d2 0x20ec42285c901da 0x20a427b80bb16fa 0x3aa073c0bb1406) (w 0x20fc2778403016e 0x1b640b1882d06da 0x2114015802d1042 0x209405d8b7d1076))) (q (q (w 0x2132016c0e701da 0x1e0c3a38acb137a 0x20fc27784030856 0xb441485c905de) (w 0x3b441280e7106e 0x211405d8b7d1076 0x23c017802b0062 0x105c27e80d48057)) (q (w 0x148c4bf402d8bba 0x15aa017c4170bba 0xbfc3a984090eea 0x14f2018c4170bba) (w 0x13625b8427009a 0x2361f082390119 0x1f642728591173d 0x23e27e8aa7082e)))) (q (q (q (w 0x60427e804d1311 0x1f6105807c809b 0x2ee33980d304f5 0x254449d8add0b3d) (w 0x35625786a081a7 0x1622069cb6f01a5 0x43434c866902d2 0x39e0bb86ed0a0a)) (q (w 0x1c42075c0010e1d 0x402540ed8002 0x3be00087168097 0x1a6015800100d1) (w 0x3de01580010e29 0x43601580010e01 0x496000802b0e35 0x4ee01580010e3d))) (q (q (w 0x506015800112f5 0x1bf20a6c02b0de9 0xac37c41698056 0x160158004833f) (w 0x6be0158001152d 0x45601580010229 0x96000802b0049 0x1aa0dbc00104cd)) (q (w 0x662035c02b0002 0xd020ccc0010056 0xac2d641d78002 0xbcc4a840018002) (w 0x534075402b929a 0x60418b808c829b 0x255a046c6f10636 0xf2a03ac09300ea)))))) (q (q (q (q (q (w 0xaec05341db8756 0x163c20840a78242 0x7ae1b58c5083bf 0x7b62c6864b0bf1) (w 0x22ba110c1ab1019 0x7fc000406d80da 0x146c40c42238402 0x9ac476422594ae)) (q (w 0x8c61e780dd0d0a 0x372133c9bd1285 0x13dc11842718d0a 0xa165ce80dc8463) (w 0xa362d881650369 0x24fc4a080930191 0xace32c8231117e 0x23b404682d31149))) (q (q (w 0xcdc1e8838f0472 0xacc4898bd906ba 0x68c5ed87ad0eba 0x3c46b89311282) (w 0xbcc37180e906c6 0x22fc49f86870106 0x23619280dd0462 0x11cc10280030891)) (q (w 0x97c24380eb0e92 0x19745f0846706aa 0x26b42b18ae70cee 0x28743d787dd0f72) (w 0x2f6c30387a31332 0x22fc40387d10c5a 0x251c19280dd0462 0x248a001c93f011a)))) (q (q (q (w 0x22fc49f85c91956 0xdbc45240eb8462 0x68c2e9893103f2 0x1d7411888bf127e) (w 0x250c07584f30f5a 0x251c11888bf0006 0x244a0fcc93f011a 0x26643ee81f91302)) (q (w 0xc4a180eb09e6 0x251c11888bf127e 0xe0468b591282 0x56c0fcc2fd1739) (w 0x24c3e88b030f72 0x8c445f89bd1286 0x2345ac894701ba 0x235c141893f1282))) (q (q (w 0x2a44cd415b8006 0x20d41548c2509d6 0x56c489830f06ae 0x2d6400188d70506) (w 0x542001c08d0462 0xc3c1ab8725158a 0x5405f41518506 0x1e4648814308f6)) (q (w 0xaa41538891092e 0x4cc02a41438506 0x52a0adc8630dda 0x56c544809f0b1a) (w 0x5440a1835f054a 0x250a0a5c2310006 0x1a5c37685bd156e 0x11ac27b862b0d2a))))) (q (q (q (q (w 0x52c40d85950432 0x24fc0a1833d06be 0xa0c0468947117e 0x8c400181511226) (w 0xd7c31e8b088287 0x99462c414b867a 0x7e40a141518c16 0x6142b9414381ba)) (q (w 0x6161818a0d071e 0x72448986f1050a 0x8c445f893f1286 0x50c46b808d128e) (w 0x174c31b866e83f3 0xccc108824704bf 0x2292123c2890dda 0xefc3b78b4d17e6))) (q (q (w 0x34258867304ba 0xdfc1d183a10ace 0xd3443e85fb048e 0x251c0c2891305c6) (w 0x235c0d18003011a 0x8c445f893f0286 0xa140fc80eb0dda 0x1854378825e83f3)) (q (w 0x22940058930848f 0x22fc49f856701ce 0x8c44e680331246 0x39c2e987f481cf) (w 0x235c0018247079a 0x7e41ac86f10286 0x1f443058baa81cf 0x2344a380e71286)))) (q (q (q (w 0x24fc0a188d70346 0x7e419e8231117e 0xdf40a2817281cf 0x97c144823715da) (w 0x21f42fd81f9173a 0x7244a186ed01d6 0x22fc49f814311ae 0x39c48980030462)) (q (w 0x5ce046894701ba 0x342588a830175 0x5cc1d183a10ace 0x1bb4075887d0bf6) (w 0x244c5ce81c91286 0x50c46b81f901ce 0x24fc04689470006 0xe06e8231117e))) (q (q (w 0x544177815b1149 0x22fc49f89bd1286 0x251c00184650462 0x2361bb891301ba) (w 0x18ec4a08093199d 0x1d5c3de85f511ae 0xbbc1df876f0ee2 0x1b8c29c8265114a)) (q (w 0x24fc343808305e6 0x244c0148231117e 0x2ee00180dd08ca 0x2e7419e8003011a) (w 0x1414452408d81ba 0xa5c16682e913ce 0x68c5ed87ad0eba 0xdac01188d71282))))))))) (q (q (q (q (q (q (q (q (w 0x22fc49f86870106 0x20e046833d0462 0x1f443058a150a49 0xa411888bf127e) (w 0xc2445240e78006 0xb3417480a9139a 0x23419e89b7053a 0x8c445f893f0346)) (q (w 0x39c4a180030052 0x248a075c083128e 0x26644988b611432 0x39c4a180eb0eb2) (w 0x8c445f893f11ae 0x20c4a3808d0de2 0x251a041c08d13c2 0x1b8c0cb892307ca))) (q (q (w 0x289c151803f1226 0xa411888bf13c2 0x229427b80830006 0x37434288ed01e2) (w 0x2ec19f8912807f 0x235c07389470fe6 0x1a1447684f7007e 0x99c001802901ba)) (q (w 0x19401fc3cf0007 0x7d411a81f680cb 0x2c405c814c8107 0x2ee0a2824c811b) (w 0x1322073c24f18dd 0x2dd2075c4ef13b6 0x1e320a1c8f7079e 0x1614036404b8096)))) (q (q (q (w 0x7440a180f1137a 0x256406987ad0e8e 0x34e4a8892d0b92 0x171445784ef0ded) (w 0x24b44a889bd01e2 0x2a449d814315ba 0x25e414082fd0556 0x7442e480d3032e)) (q (w 0x34e0a1892d12a2 0x50c0698be91191 0x3c40b1814282b7 0x23240a1815b01f2) (w 0x103c22c40d381a6 0x53c5c681cd01d6 0x1d943d08b870152 0x24ec4578add0546))) (q (q (w 0x26f453c892d05fa 0xa0406986511192 0x5c439f40eb8286 0x3ac0cb858500da) (w 0xbf44de865114f2 0x50c56e89510502 0x24ec45784ef01a6 0xa2c0da406d925a)) (q (w 0x1b465080eb8ca2 0x3c406981430082 0x26741c8806d8286 0x50a069c3cf12ce) (w 0x1b427d80d304d6 0x23441c280c880db 0x18b42f3855f11b2 0x50e0f7806c81a7))))) (q (q (q (q (w 0x22e20a7c2f300a9 0x245400583d301d6 0x3ae468889f1222 0x17f40adc1a11221) (w 0x3ac48b89150b82 0x2464487804111a2 0x3ae0a7889f05e6 0x110c10181ff0299)) (q (w 0x1ebc2b189ad088e 0x30a43d180ad016a 0x17f44888cdf09de 0x246448780dd0b82) (w 0xc0a7889f0ffe 0x245c1798093079e 0x3ac48a86e30c76 0x1f8c14c40eb8052))) (q (q (w 0xf4c02887bf1172 0x244419e88d1016e 0x98435c89150a76 0x1b8c487889f01d6) (w 0x16141144051829e 0x280c1e780dd029e 0x161447540eb8dc6 0x5c61e780dd0d0a)) (q (w 0x50c02889e101d5 0xf3c138405180da 0x23a407188ea81d7 0x23cc46688ef1136) (w 0x53c17980eb01c7 0x5ce36285fb01d2 0x616310835d0309 0x234448a85c102b5)))) (q (q (q (w 0x6144878919113e 0x3a436285fb02e6 0x53c37182f300a2 0x51a028c06d0286) (w 0xbcc2de8a79060e 0x303c15e8896828f 0x100c0d088a91156 0x17ec00780dd05e6)) (q (w 0x56e1e786e30d8a 0xfe41ff80910331 0x594264806f0b1e 0x643c887410e66) (w 0xec56384bf0f76 0xb9405b82bd1182 0x229c015880b07d6 0x3a4028814f02b6))) (q (q (w 0x17ec00782f30126 0xc0a181470d8a 0xf3c03686e30c42 0x32415e88ba8057) (w 0x24c4948927124a 0xaf4120414785e6 0x24c07483bb126e 0x56e37182f3001e)) (q (w 0x236c06982bd1165 0x51c0ad802b11ba 0xeec0a180dd05e6 0x3c074832500a2) (w 0xf3c03686e30c42 0x3c34280e2801f 0xbcc07486c50bf6 0x50c0a783cf01ba)))))) (q (q (q (q (q (w 0xbcc03f400f80da 0x22ea015c06d079e 0xf4c44d40d3898e 0x1a145e080d3060e) (w 0x1d6c3aa87090eda 0x1a540a783cf01ba 0xa6a071c6e309ee 0x53c35480e30bb6)) (q (w 0x1b8c27b8695059a 0x1bec63388bc81c7 0xb340718b27060e 0xe1437184f70d2a) (w 0xf3c06e833f052a 0x1a6c06940e38052 0xa6c3ad8cad0e12 0x53c00c81630f7e))) (q (q (w 0x34e19f82950776 0x1aa414a85db0451 0xf3c06e814f01a6 0x9042ed86a881a7) (w 0x24c14a83bb01a6 0x34e01480e305e6 0x2f0446082bd189d 0x24cc61f87550eda)) (q (w 0xeec0a786e301a6 0xf3c06e8029067e 0x3c03681430056 0x40447740d380a2) (w 0xc4c07588f1116a 0xc06e8029070a 0xf3c371863b04c2 0x38e0cd86e31562)))) (q (q (q (w 0x163414882b700f9 0x156c08088db132e 0xf3c06e84a91166 0x1a540a7801911b2) (w 0xe142ed86e309ee 0x1aa41e780dd0052 0x14dc2a583b2828f 0xf3c00c81470006)) (q (w 0xac071814f0dc6 0x50c028800f01a6 0x2dc450400380da 0x3c40b1400f91a6) (w 0x1634399402b8b62 0x7f42b884cc80a3 0x13a2069c649132e 0x15c420e84cd0582))) (q (q (w 0x13a20a1c1db01c7 0x1f2426680b309be 0x7640ed800d15e6 0x1b32059c6530caa) (w 0x15a2059c0b30286 0x74265414384b6 0x139c61840218042 0x28b42db831f0c96)) (q (w 0x5742c6817b0ebe 0x51e09985d9082e 0xc7c21e80fb14d1 0x185c3af821b19ee) (w 0x176420b815d02f6 0x4cc0a38501079e 0x2cfc5978b8e81f7 0xa3c33f8437001a))))) (q (q (q (q (w 0x2fec2ba85530aae 0xbc135821b0a46 0x2df420b802d03ce 0x178c0c581330a02) (w 0x3ee655869d01f6 0xa421a826b1905 0x140409980fb01ba 0x14645984147879e)) (q (w 0xf3c06e802d04d6 0x315c3ed87570a02 0x7c01f8133150a 0x2b6a0a7c0fb028e) (w 0x1a142ec817b071a 0x1f7c1f18147029e 0xa406e8a8518ae 0xfc1e7813301f6))) (q (q (w 0x7e655815d003e 0x23a444d84ef00c5 0x37401f852d0d0a 0x18e00f869d079e) (w 0x226c30580b713c9 0x18c310868511de 0xf3c03f80dd06da 0x18e254801f00aa)) (q (w 0x13dc2ef40fb8d3e 0x18e03186ed01f6 0x7c1e7822901b9 0x26c403186f11406) (w 0x152031c0630de2 0x7c0318b4d0dda 0x104146806281f7 0x2ab20a3c01f01f6)))) (q (q (q (w 0x268c3ed88a70f22 0x20634e84790102 0x14b446c89a311b9 0x53c2c28080829f) (w 0x51c07d8063003e 0x10ba040c03f0a5a 0x13bc44c88970306 0x3ec00f808107d6)) (q (w 0x20601f852d028e 0x9cc37884eb1395 0x3c492860b0ac2 0x18c01f80811252) (w 0x7c0a38a7901f6 0x4ac05b889e801f 0xf5c25780d71666 0x10d428987bf0836))) (q (q (w 0x13dc05285850a96 0x3c31080290aee 0xf3c06e814714f2 0x3e07d8063003e) (w 0x18e20185c90b35 0x74a007c9bd001d 0x13bc48740818aa6 0x14b464040a5913e)) (q (w 0x135c26640fb8806 0x2f3419e8cff03d2 0x26f402a8c5701aa 0x51e296800f003e) (w 0x3ec26284ef1155 0x3ee29689bd0806 0x494076838b04c5 0x101425387890f16))))))) (q (q (q (q (q (q (w 0x302431a8633081a 0x9941778b031382 0x228449488bb0c16 0x275c53c802101f6) (w 0x3c1e780dd0a5a 0x268a07dc01f137a 0x3ec4878919014a 0x29629689bd003e)) (q (w 0x1cf431a83870375 0x1ac0cf808b04c6 0xec0378acb030e 0x29e4460868105de) (w 0x2454492852d0042 0x2b4010c9d7129a 0x229c2628ae907f2 0xf8c052892507d6))) (q (q (w 0x1f7c3c887410f7a 0x14b40a387db0fba 0x13dc34e83cf01ba 0x3c00f89bd00aa) (w 0x2454095894c80d7 0x9fa037c4af14f2 0x65c5c382fd0d0a 0xf3c06e804f03ba)) (q (w 0x12bc4de800f003e 0x54c3568b8c8117 0x1a1419e8af501be 0x1bc04587db0d82) (w 0x10c20d80d70bda 0xa427081d314f2 0x28842a584bb13ae 0x154035803f0c42)))) (q (q (q (w 0x1a741e780dd09ee 0x10e4de800f003e 0x10a035c9e1001d 0x292021c00f13c2) (w 0x3c27b806f93c2 0x1f7c1f187dd0f7a 0x12bc5a187db0f22 0x82045c0430b1a)) (q (w 0x229c03584f707f2 0x7c262808b124a 0x16442c78091001e 0x1f6c3a087910a5a) (w 0x1f7c1f187dd0f7a 0x10c2c684af1686 0x861e780dd137a 0x84275806f07d5))) (q (q (w 0x1f7c3c887bd07c6 0x7c5a187db0fba 0x10c2c684af001e 0x28842a5845e801f) (w 0x163c2c686790102 0x10c007803f0c42 0x26f400f805509ee 0x7e30f83d0801f)) (q (w 0x12d4258836702fd 0x284266402185ee 0x133406f84e4807f 0x105c2ea87750436) (w 0x126c0ed404389ea 0x2bac31f89ff0a6a 0x1be249899e80d7 0x23ac040c00f0005))))) (q (q (q (q (w 0x24609480648117 0x1fb2052c0bb0665 0x8c04281eb047a 0x1b7c1cf40858dd6) (w 0x1e3c1608458815b 0x3b630780ec81af 0x17a07dc47d0fed 0x21c006844f192e)) (q (w 0x1d3a02fc2170422 0x1bcc00f86b50352 0x5ac24f800c803f 0x2ec19d408784b2) (w 0x49614481090177 0x138201fc03f09a9 0x82c084412b87f6 0x2ea426681cb0432))) (q (q (w 0x11ea084c2810b1a 0xa041614145828a 0x10741ba414785ee 0x15a43238990829f) (w 0x1e720a9c6dd176e 0x30041ee40f781ee 0x2abc500812101c2 0x16340e2820b06ce)) (q (w 0x27b4505874282b7 0x27b42b4415d8daa 0x13344fe80be82c7 0x20520b2c1cb1036) (w 0x2bcc08180a7024e 0x106c09e8b530596 0x36c1448b5b09d2 0x2bcc09e878e814f)))) (q (q (q (w 0x29e06d80a7099a 0x11fc06f8ce10595 0x1ccc4cb85910b1e 0x165444441038512) (w 0x111c221814c824f 0x53606e8964827b 0x6120b9c0291211 0xac0bd417f8dca)) (q (w 0x204668417b8bb2 0x24c0bf80e90056 0xa2407c899705e6 0x2442040c17b01d2) (w 0x204036800f0b0a 0xbf428882a68127 0x1eec46a833d0e82 0x228c5638c5f1612))) (q (q (w 0x1542ff85cf04ca 0x248449a893706d2 0x13dc4dd817b001e 0x22f414480dd0126) (w 0xac040806d001e 0x644cb4093879e 0x3a6078817b0033 0x24cc448860b0295)) (q (w 0x265c2c68109013e 0x22f417e8bc704ca 0x4cc02a89370056 0xa24007809301d2) (w 0x20403684f71376 0x5ec12b80188057 0xa24015891118c6 0x204036800f0c42)))))) (q (q (q (q (q (w 0x2ec0c840198126 0x1a14045402b831e 0x64075808a80db 0x2060c6822e8033) (w 0x24e49b81511265 0x15602a86ed10c5 0x228c17789bd0125 0x3741c2813300aa)) (q (w 0xa44888345079e 0xc00788bd0032 0x2f044de893680ab 0xf3c06e80090eda) (w 0x244445e805511aa 0xc00780190052 0x9ac15c8abc80ab 0xefc12e86850116))) (q (q (w 0xd141c280e505ca 0x374004876d0bb6 0xc00c8029079e 0x1414135806c8013) (w 0xf3c06e80091146 0x154001800f1222 0x2419088d48013 0x26001800f00aa)) (q (w 0x662f582230bd1 0x572014c1430165 0x5c4004405582c6 0x4f2001c003001e) (w 0x24244ab811b022e 0xeb2004c003102e 0xc252400f8c7e 0x22e2b481fc80db)))) (q (q (q (w 0x17e2f9805f0be1 0x10a419981450675 0x87402b824c8127 0x2bcc266409f8366) (w 0x15a430940b3874a 0x2cc33f85af0177 0x2ce14483a50596 0x27e0d9809f0149)) (q (w 0x258c4ab8adf129d 0x2bec2e540a58006 0x64c33f818d02c2 0x2cc04f802b0126) (w 0xae1448129074a 0x19c052862b0175 0x4a404f809303f6 0xac19a833d0166))) (q (q (w 0x3f2015c289074a 0x494109824f0512 0xac094807b074a 0xe94144802b138e) (w 0x4a42c6861c8057 0x27e0708a648127 0x253a059c0030bc9 0xc45640bb8006)) (q (w 0x39600188de81bb 0x24aa074c0031271 0xc4b140eb8006 0x3e6001895c81e3) (w 0x255a07ec00311e9 0xc48d41178006 0x4a60018816824b 0xc8a099c003118d))))) (q (q (q (q (w 0xc54541458006 0x57600188528297 0x7920b1c003179d 0xc5f641718006) (w 0x5fe00184a082f7 0x18020c1c00305a9 0xc2e841858006 0x62e00185be830f)) (q (w 0x2d5a0c6c0030d11 0xc5f3418f8006 0x64e0018bb48323 0x4ba0ccc0030d05) (w 0xc2d3412f8006 0x31e00180c68337 0x2fc2051c0030145 0xc2e3419f8006))) (q (q (w 0xe00189a48347 0x6a606d8305058d 0x175c51a867b0179 0x4841f885f8817b) (w 0x6a412882590cf6 0x1cdc29e81c10272 0x36c05084cd09aa 0x20c6328b048273)) (q (w 0x20e0e281310a9a 0x13a2098c52700c9 0x48420d83dd010e 0x71452e82c90cf6) (w 0xf42ee8082810f 0x2842668086807b 0x190c05e408381b6 0x2860338128810f)))) (q (q (q (w 0x78a05ec5910e95 0xc1404141a98da6 0x6ce02182488107 0x11c20dac58d0415) (w 0x163403e41bb8c82 0x7062c783dc80fb 0x57a04fc28b013d 0x41403c415f82d6)) (q (w 0x7600e808c80f3 0x23a046c14301a5 0x1b44037408f805a 0x32631680c880df) (w 0x163c00b841b0d1d 0x41625d806481a7 0x1920b5c4c100c9 0x116c03241c988a6))) (q (q (w 0x74e2ae8064839b 0x1920ecc53700c9 0x115403241dd8a96 0x48e091806483c7) (w 0x192096c12d00c9 0x147c03241e58a42 0x7a6284845c80cb 0x118a0f5c50908c1)) (q (w 0x142400a41ef8a12 0x4de2848136802b 0x4a0fac50908f5 0x1b4403540138a12) (w 0x17e093805e80d7 0x23a02dc05b0ac9 0xb9c122408f9712 0xfe29e803e83ef)))))))) (q (q (q (q (q (q (w 0x7e65b382550269 0x14f40068413008d 0x7140a7404789ea 0x72c062414f8bae) (w 0xb5c09940c58b22 0xca2105c2db01fa 0x10ca108c3830232 0x8aa109c4170eea)) (q (w 0x1924369816f0126 0x5fc140808c8127 0x5be257806c811b 0x1b34649844d0019) (w 0x5ba10ec1431806 0x17f405d416f811a 0x19c111c11701f2 0x7560b7808d03aa))) (q (q (w 0x1b44037803904f5 0x76c1d5822300d6 0x75403385fb0736 0xe60bf808d02de) (w 0x76c329814301c5 0x1be34280fc80d7 0xcb40eb81190281 0x2bdc0b2408d864e)) (q (w 0x4d40fc8b6701b6 0x37a071c28105f6 0x3842dc85510382 0x27a42eb81c50872) (w 0x175404741198ece 0xab417c8890811f 0x2b4c5078c910552 0x20403c414186c2)))) (q (q (q (w 0x2e3c040407780ee 0x5ac0324081892e 0x1ae035821c8287 0x88c0c882150309) (w 0x54e0a9818482cb 0x7626583e70039 0x5be2758c4d018d 0x26a0eac1d91119)) (q (w 0x13341fa4015802a 0x26e00b858f0836 0x29b20ebc5c91771 0x1dfc0eb813304ea) (w 0x15e420784c50f26 0x156c274816f01ba 0x3ac074852909aa 0x29020b7c0e10086))) (q (q (w 0x133435881cb0476 0x2db409941d78cf2 0x1dfc25185bd0bae 0x9b43c986730cde) (w 0x31c0068643098a 0x75c26a816f01ba 0x4bc1f4809b0242 0x2ec294804301d6)) (q (w 0x7ac07483d10dce 0x17ec0c881d90a7e 0x190c339409b82ca 0x155c0c883d104da) (w 0x15b42b785fb0a7a 0xabc072409b8136 0x37454482bb0016 0x13340e080ab09d2))))) (q (q (q (q (w 0x2c7c20e8d0b03de 0x4cc074807b0a7a 0x3ac13a8237046a 0x19040dd86730176) (w 0x7641e8853f0a82 0x26c25881910dce 0x17ec15081650bf6 0x37400580ba8137)) (q (w 0x1c2c0d980ea8157 0x133c2c1412182c6 0x26c0c841658aae 0x3e36d800e8137) (w 0xb12096c12d03c9 0x3920b7cae119ba 0xbbc17481250c9e 0x50e0ec81428323))) (q (q (w 0x19204dc09b0445 0x11f413e41b383a6 0x13840df84cc8377 0x75e2a9841d036a) (w 0x2ea01ac53d0069 0x2b400141db8c16 0x322c5744003830a 0xd0c19441eb8a5a)) (q (w 0x17a409480190012 0x260b981170136 0x7be10584d10249 0x7c40b3824b0769) (w 0x6f60de8879058e 0x6f20f8c28100d5 0x13820dec2810356 0x6ca105c4e318da)))) (q (q (q (w 0x1e40fa41b383c6 0x7b203cc20d1102 0x9bc0f441e39a16 0xf6182803c83d3) (w 0x7b62c984510be1 0xe8c06f8cf309d1 0x1ccc081858f0742 0x1522081c7330b22)) (q (w 0x194c2c540f781ee 0x5ac096421d861a 0xeda096ca89171a 0x189403d8143041a) (w 0x160c23e827d0922 0x1adc141812d01fe 0x2c7202cc05906c2 0x16203dcb8d1922))) (q (q (w 0x324415384f909aa 0x11dc312805b047a 0x4140ea806503ca 0xa0c1b081dd03b2) (w 0xf442a0807880b3 0x31c262405b8d6e 0x1af40c3850b0182 0x4cc02c8ad306fe)) (q (w 0x1c244e98125181e 0x26b40fd85630f56 0x6642cd87a30f5e 0x1d404d819f01d2) (w 0x45c07c80bb029a 0x414032405980ce 0x61a032c1dd03b2 0x3940d080dd0106)))))) (w 0x2ec607813300b2 0x26c092819f0332 0x3a407c80eb022e 0x2cc067029a))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,264946674236686412472698241028),(1,12215287865),(2,1823994135250616324),(3,139101912670389),(4,4036862314470587189362001745122356192220561438),(5,3726625148993387438105),(6,13825851550),(7,17114734775),(8,1139539913106489500),(9,837759151358828635),(10,5977456734395329323099),(12,7342504655975492619816148031209476),(13,106115422937257),(14,578536517821608403127288444174172045017122),(15,76473450493247594369130684),(16,1085482422114902197),(17,16980467905),(18,3726625146794364149781),(19,1715923141249425434),(20,2089143),(21,1148556459149582519),(22,13490266265),(23,14899814569),(24,110513872101545),(25,13423149193),(26,972892982058795161),(27,140204713017525),(28,140200014356532),(30,8855342484471084818585),(31,100616992268441),(32,13423018121),(33,16174882999),(34,1139516820879220900),(35,4077219946978903937326025641492631),(36,70126036371294501303820454),(37,1517754858818732036),(38,1085478024068399257),(39,3449189),(40,129206710657207),(41,129758144192687),(42,17114833089),(44,76776124679022816479674555),(45,628950013222773787281193197659),(46,13691617436),(47,8781713157805590405275),(48,17114734779),(49,13134568224771998818345),(50,16980197466),(51,121),(52,222656339492894),(53,17114259634),(54,2064508),(55,12214853752),(56,873801142919995547),(57,1153060605781254313),(58,1080992561953177711),(59,76775423468534994893578399),(61,586854307718535750470287425685),(62,131407411462302),(63,17047617648),(64,70729097265500169579045018),(65,12282306713),(66,139101174407333),(67,1085468677548351646),(68,9445881516149381341359),(69,140203504681134),(70,52174044726973498430930992352272400388),(71,132505245655193),(72,2089050),(73,17114833131),(74,17114685633),(75,1896029738250698771),(76,55617266225360728415731863),(77,15704457325),(78,16040943774),(79,101167352012959),(80,5),(81,12147949657),(82,9298212921440498843690),(83,1071978769655718041),(85,5608350677097131712553),(86,2089153),(89,131957033337000),(93,983140),(94,13490266275),(95,873797844385079445),(98,1044936280902090915),(99,13423018073),(100,445696801706955764788168704041),(101,98966516727957),(104,693273021504083733080027897864),(105,127556436541608),(106,208922913775708),(107,8781541996827608727719),(110,10201530392),(111,106664910143639),(113,76773873933023405214597273),(114,12080578612),(115,100067035119783),(116,983124),(117,13422755912),(118,118781573954103631476391940),(119,1823999633479925764),(120,16912449656),(121,13356357002219861401701),(123,567505785085870110),(124,16107110512),(125,1071985919098757325),(126,12214796342),(128,314470926080948848466913116201),(129,122059885076663),(130,1728602),(132,1058449279075934389),(133,2080894),(134,224855362748446),(135,576945347238037414245242708116),(138,71952436469305585431718447393812955140),(139,15704457322),(140,76775681740965875916644521),(142,17114734827),(144,4888536119726639371777570693881897),(145,873787398689087578),(146,12885884992),(147,1071986469458370723),(148,983045),(149,999917878626394291),(151,13422755909),(152,999914579554418778),(153,11275272232),(154,104465887043737),(155,837759151493046363),(156,129204898570393),(157,217708537167902),(158,264946674236677399775751061508),(159,63475763690725230194671764),(160,76471568695647052710166680),(162,864792845361676440),(163,869299193969549478),(165,109409460953193),(166,17046683768),(167,1085481321932071070),(168,309519165702284252952962465833),(169,16174817462),(173,129205569773737),(174,7584161833),(175,9445813948410538483871),(177,105556941905961),(178,8117517766316143149215),(180,1787965338231652356),(181,14161297498),(183,927845989192491186),(184,8855509136350136287417),(185,12483231802),(189,100616522104872),(191,1474612),(193,105565330546741),(194,2080950),(195,1491071),(197,864790092891226173),(198,1144019870683168831),(199,927846539149631608),(200,76473265944685978753245209),(201,1966192),(204,109959216537669),(205,56221692002962723429613588),(207,16107765865),(208,32644834507272615811784729),(209,16107503721),(211,131407411601559),(212,140204713033911),(215,8376907545761727824966402764660740),(216,94569275629730),(217,990907380635557978),(218,15772278950),(219,188186230592479744849797677060),(221,1080994216724250824),(222,5152207464524449711865793783029896),(224,15973507238),(225,1071967225521758377),(227,628945479714227883809592230069),(228,129206375243866),(230,129206240960602),(231,819750800968704162),(233,14966972506),(234,1139540460647653466),(235,129207113474217),(236,16980353114),(237,68727530725485),(238,1826906),(239,945866985912697027),(240,8560307179178692174007),(241,1058459724167856291),(242,999920077649428570),(243,1044953874094694550),(244,584378731273449016470552264795),(245,623982230702984847228723175444),(246,1071986469458518211),(247,105565331456057),(248,17114259637),(249,15973810371),(250,734173611150237787),(251,9445872498505302843564),(252,100617462079641),(254,140203504943294),(259,16175161545),(260,4612154448320146350157),(261,1153061707239325906),(264,11584965141593844047903),(265,127556839202969),(266,17114833137),(269,15571026115),(270,140754602680507),(271,4612172442925231693850),(272,824258248953847956),(274,1153060608599826588),(278,9445881497456609804470),(308,14094344355),(323,127555496992936),(327,13020651699),(329,140203504746662),(335,93091900179186579851739161),(351,927845989125341337),(368,1139513522209980564),(371,16980517045),(374,2089201),(384,77380144655275690619691168),(389,140203773124791),(390,140201558532283),(405,869298094457921700),(407,1139541013624758459),(420,1711436584656003117),(433,140754468831419),(435,113262651236535),(444,130857454690462),(445,623993719557086362710129983644),(457,13893181590),(472,1144019871287689398),(476,9445872508402115453085),(480,17181958382),(484,17181958319),(488,16980353196),(497,3547457),(502,14899814550),(515,4612140932571649712169),(518,37783101295547712759570500),(536,1058450378654703779),(537,110513200840857),(539,127557309112516),(540,1144028117692047546),(543,139104127639708),(567,128452353245149422426865732),(570,846777347407585433),(580,55834228730646468528063383847441866777),(581,13577312604388730855503),(583,7785372775352185880728),(587,846779546430947482),(595,1513254010252525640),(599,15704498285),(604,94569275646117),(607,225331686654209989168158941192),(609,72540161358351517690183740),(614,1728674),(617,6936791021115222990996),(618,122059885043865),(627,13490184345),(633,107599010113662765448470569),(651,4888650045273936077623339963998376),(657,127557510414505),(658,14020088508101865988149),(661,65138824701140879638390033269404278809),(670,1826990),(685,118761350160543),(692,17114587310),(721,14020088508101866037307),(732,131405465510039),(758,13020602547),(770,13134563722822712729677),(788,138554573168797),(801,16175194270),(814,111225787599531549674766384),(821,1139539364222836885),(845,34156102462244348481675305),(897,37783101322573159686963280),(899,3449143),(900,3514709),(902,3383611),(922,3514649),(936,37783101322573159686864956),(937,124258304319657),(939,3449141),(947,104465887043753),(953,97020134343198226938101768),(954,127556637876387),(959,3481929),(960,3514697),(967,130855172759715),(968,3449173),(970,26599504284292136235868180),(979,37783101309053563638030404),(983,3383659),(984,3416427),(985,3481963),(987,1071985918092099742),(990,3481969),(1008,2576145827362085630820895456452649),(1011,132506923229353),(1014,130307833176236),(1020,927846539149631651),(1026,63475763726756775992746132),(1034,109413689254046),(1056,4612172440176251281428),(1077,15235530953),(1082,98966986522773),(1094,1139540462862295221),(1096,11476992165),(1215,14899888329),(1217,14020088508101866037301),(1228,3481957),(1233,37783101282031965873807433),(1238,13355951676603929239594),(1249,124258304204966),(1257,3383679),(1263,1062978718233108643),(1268,100617462030486),(1273,869299193969549462),(1274,1148524020402397338),(1278,122059885142166),(1294,3416421),(1301,113262516822174),(1314,115462211051670),(1316,129206710624437),(1319,14056905428457476399145),(1320,106663500800151),(1321,96718677764131257345040425),(1323,1153060608600146101),(1327,130857656189129),(1335,16980517051),(1341,8744675526429528965284),(1352,8560118013149794607240),(1353,14093884489946221781051),(1354,32644834507272614469509145),(1356,4612194982366664163396),(1369,1711436584656052269),(1370,855784546461098134),(1375,1715930838636208196),(1377,12544240884268300673097),(1382,13355951676603929239626),(1383,13134568226422339837993),(1384,106115154256008),(1385,1139515171880214698),(1387,855787295844262058),(1399,927844338582708382),(1403,9371950397727291424942),(1407,131957302050973),(1414,855786745887121577),(1415,37783101322570960462118960),(1423,1071978771065200842),(1424,9335110951675620638893),(1428,130857655910566),(1435,1139540462862434485),(1438,13134590746069744394313),(1440,628945780359091657592909742250),(1441,1711436585126027349),(1449,855785096552530073),(1455,106115154256020),(1459,100617462005913),(1463,13134644789265474297892),(1471,107598382910851810100584484),(1478,89620667891861),(1483,102266125508775),(1493,4612172464368527048740),(1497,1071980969417171119),(1534,8744752085973725454484),(1543,38387564218865824685367337),(1546,30528513220560428238020649),(1556,32644834507274265884696596),(1563,13356014728647979868202),(1571,9372022455321329320094),(1573,842274297670394025),(1577,139101912670395),(1595,7084410014100092207255),(1598,7010587004609316020374),(1607,106663500832919),(1620,127558517121190),(1626,1080994218401947820),(1632,1058459173606678686),(1635,17114833086),(1639,111225344864161332093001769),(1652,41875550195240393435299085629395517612),(1653,71939757254703061325463727),(1663,124258908332213),(1666,9372026984762365821119)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475458 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x31c561850b00c9 0x2a4c56684410106 0x274c3d78709030e 0x166c09987a30f56) (w 0x66405d8075181e 0x3ac0a6817301d2 0x1fc03381250136 0x45a02cc059033e)) (q (w 0x16602c807980ce 0xd840a084750021 0x38455a40118512 0x5bc00682bf028a) (w 0x42203fc64d0c96 0x72459b40c186c2 0x2ca07fc1d900ca 0x10642d98171161a))) (q (q (w 0x1c42f78217001a 0x10c419a8333023e 0x1634144843f065e 0x133410c8b4080e3) (w 0xd840608cff038e 0x6d2060c58d0506 0x63c325841d01ae 0x7b409f40d78742)) (q (w 0x29c62983650196 0x17c29e84cd066a 0x1c403f8053024e 0x14e2c6828901ae) (w 0x16403380c1030a 0x734091843e80bf 0x77407f826903ca 0x1c60ec810500ca)))) (q (q (q (w 0x33040a4816502e1 0xab453d81bb0bde 0x6fc0d581b5032a 0x1fe2c6867f099a) (w 0x133c03e81750b05 0x16dc2da81bb09b2 0x1fc0e580b3036a 0x6145248281099a)) (q (w 0x10fc30c83d106e6 0x1f602c858d0c36 0x19fc3db817702c9 0x3ec5cb85ed0b76) (w 0x1fe2c685f303da 0x364266801302d9 0x14f4006803502ee 0x123a009c07f0c9a))) (q (q (w 0x1adc1e88541035a 0x1dcc1df4035899a 0x9940c8803b081e 0x88405981330eea) (w 0x1c1b9853f171a 0x2d9c06e8035067a 0x61452484cd0396 0x3ac092805900fa)) (q (w 0x3a40cc819f01f2 0x86c2f6403580ce 0x294203ec4d3021e 0x34c0838161026e) (w 0x55403e80330166 0xdcc23a80c302fa 0x1c430d843f07a2 0x29e33e812a80fb))))) (q (q (q (q (w 0x5c4ef820f03d1 0x15bc053867f099a 0x1ac435b83d10a7e 0x2c7a00bc0710b1a) (w 0x154c325844f0956 0xec401f80e2814f 0x29c03f80130c9a 0x1c1b983710a7e)) (q (w 0x13ac063807d002e 0x17c02c8071006a 0x2dc1728794800f 0x61409c801381ba) (w 0x4e40c2401781ca 0x4ca00bc017018e 0x5cc072833f182a 0x1c072833f002e))) (q (q (w 0x49402c805f02e6 0x2ec074819901d6 0x44029400780ce 0x5cc1448b2107a2) (w 0x1c1bf818d070a 0x19c0a6812500b2 0x16c266897e800f 0x22340ea83630ade)) (q (w 0x6c2008c3610506 0x19421b81f50bba 0x17465a84b30902 0xa0c040823d00ee) (w 0x5e0088aff06c2 0xe4c5228aef0999 0xa9c03d80f509ce 0x4457f801705c2)))) (q (q (q (w 0x4600383610506 0x37c1298c470675 0x79c0e1828f14a2 0x17742ab853d0436) (w 0x105c27a802f017a 0x2ec0648132802f 0x64c0338125022e 0x1c0088325002e)) (q (w 0x14f401740118216 0x341200bc4170386 0xd63b380170872 0x1514029c10512fd) (w 0xd409987e10202 0x3e408b809b030e 0x4940b9838500ea 0x4403380bb029a))) (q (q (w 0x37c0f34035800e 0x2f42ee80598b1e 0x4cc0c38753082e 0x5cc01a80e50d36) (w 0x45c0a680f90176 0x4427a8067024a 0xf40994011800e 0xb940c1816301ba)) (q (w 0x7140244035824a 0x25fa01ec58d0bba 0x1e3c5d984cd0a7a 0xfb2024c58d082e) (w 0x2ca202dc049034e 0x193429e405d882e 0x1260c2804900b6 0x29bc003c0070022)))))) (q (q (q (q (q (w 0x49419f81208023 0x1c17380e480b7 0x20c009405f80ce 0xac402d84030266) (w 0x10c0758125067e 0x3a40c2805f0176 0x19c0088173000e 0x4cc02d80ba8023)) (q (w 0x31c173808301ca 0xac453781730086 0x19c00380e9030a 0x27a405940078022) (w 0x1e3c02e85b509ba 0x462c684cd0396 0x125c1d481f50029 0xf441198bfd15a6))) (q (q (w 0x2441b082830d66 0x331a009c0370da6 0x295a00ac1a90616 0x57a02dc2250a82) (w 0x8f41d7848f09ce 0x7dc1058013047e 0x155466383c90772 0x1c36982e7006e)) (q (w 0x16e369805a80bb 0x1e8c05a87af0031 0x67c06e8b3d1852 0x55c1f684f901d6) (w 0x4a41d78c7700ba 0x155405d809101d2 0x17ec07c83c9198e 0x45c1e0862b006e)))) (q (q (q (w 0x1b4c1dc801302e6 0x19c003805b05ce 0x331a009c00703e2 0x17200cc6d3043a) (w 0x1c02d801309d6 0xa0403580068027 0x13e406e40138026 0x3ac0cf815f0342)) (q (w 0x8542dc83af07da 0x8b42aa83c10792 0x1b4c0bf8cc70032 0x4c00380e90176) (w 0x1c04980670136 0x297a003c007002a 0x27c04e40138bba 0x5ba008c4cd0022))) (q (q (w 0x1bac039401586ce 0x1045484019800e 0xf7a01bc2ff0106 0x39202dc1790732) (w 0x3ac07480dd0342 0x20c00c809b033e 0x1540c2815b0062 0x6603380bb000e)) (q (w 0xda02ec055000d 0x9e40a985d70062 0x12e200cc019000e 0x640a383d904ee) (w 0xbdc022836b0dd2 0x14f400f4037800e 0xdac01b8021072e 0x2b44055401f800e))))) (q (q (q (q (w 0x10c074803301d6 0x1c0a980190266 0x7a010c06701ca 0x8401b83990c86) (w 0x12200fc00702a6 0x2a54075809b0126 0x2ec00f81a30016 0x19c07280190266)) (q (w 0x21d200fc06701d2 0x8c21982130cd6 0x1c5688b5f0066 0x19c00f80dd0032) (w 0x660038055030a 0x1c0c280850089 0x21a003c01900ba 0x1bcc13c82ff00b6))) (q (q (w 0x7e0ee80528033 0x66c0ee81050205 0x2dc00380f103d6 0x4ca010c04301ca) (w 0xb9417481250032 0x39402180c70042 0x61403380dd01d2 0x4ca010c0670136)) (q (w 0x39405d87e70016 0x84037820701d6 0x19c07480dd029a 0x190c1bc400b85da) (w 0x8627385d5011e 0x8e0ee810509c5 0x15a411c87ed0b01 0x12dc04486750cda)))) (q (q (q (w 0x18fc08e85d50a06 0x101c09240378db6 0xcc0118ad10a5a 0x3c404180db0266) (w 0x840c2800709f2 0x3a407280bb0016 0x11bc00e402180ce 0x108405c80b1027a)) (q (w 0x13140ce81a5084a 0x1e442d0859b0996 0x1a9c3ed87dd009e 0x5cc075812f068e) (w 0xdc296809b022e 0x84048811d00c2 0x3c405d80e501d2 0x1c00580670252))) (q (q (w 0x7629882088017 0x2b44180803f0065 0x1fe2010c6f30302 0x5ac218821903c6) (w 0x13cc08b402380a2 0x3c400d80230266 0x1ebc61b4033800e 0xccc3d1811703f6)) (q (w 0xe3c14480330046 0x14943518173067a 0x61400380f10c16 0x534078860b1686) (w 0xc40974023800e 0x2ec567859b0266 0x1f6c02780f10c16 0x3a400580f90046))))))) (q (q (q (q (q (q (w 0x8e03380bb01ca 0xa62019c185000e 0x13c3ab859b004a 0x62c4c18bab0fb6) (w 0x3a40728033024a 0x3c400580f90c16 0xce00380670176 0x2dc14f85970995)) (q (w 0x13d402c40378a5a 0x5ec0a589c3017a 0x68c0cf815d030a 0x19c07c80330b7a) (w 0x2b40c540338016 0x2a642ce80251082 0x1a843ed804f01ca 0x3a401980910a5a))) (q (q (w 0x3c400580f90c16 0x9600380670176 0x49401b802d01b9 0x940d1819f015a) (w 0x1a843ed87910eae 0x39401980910a5a 0x2c07c860b01d2 0x1c03380bb01e2)) (q (w 0x260c0978abe804b 0x182c0728125006a 0x2ec078800b01f2 0xa019c00700ce) (w 0x2b400380330046 0xd2011c0250066 0x8c0d1819f0062 0xc03380e50016)))) (q (q (q (w 0x175428b4003804a 0x1844076400b896e 0x960038ce88047 0x1b2019c00706f5) (w 0x1c3144035800e 0xfe00380a4806f 0x2b5a003c0070055 0x31f4266402b871e)) (q (w 0xa242ad80e10746 0x1461018168808b 0x1a82010c04d0041 0x1352013c52d004e) (w 0xa026c10503ba 0x2c2f94053852a 0xa005c58d0c6e 0xbe401e40559492))) (q (q (w 0x2fc402403d8006 0x4d45b381cb1456 0x192c0f940598006 0x7844f9816f01be) (w 0x163417b80c50022 0xe6440a40118006 0xa0416389f309d2 0x37a02dc00305ee)) (q (w 0x20c0e08041037a 0xc17c81c513d2 0x440ad80b28083 0x28a008c0030502) (w 0xe4a016c003005a 0x52023c003008e 0x16a00ac0030502 0x154c3c784cd0132))))) (q (q (q (q (w 0x6400a8641083a 0x6600182810042 0x162010c1190005 0x72c26680db13fa) (w 0x7e45b3843915ee 0x14a40d9405996a6 0x16c06280d501be 0x7c08280b30022)) (q (w 0xc00a85530502 0xc14080588023 0x17ec00584ae80b3 0x16e18880028017) (w 0xa02ec2fb0005 0xd5c001405f85f2 0x196141800280c3 0xa035c2af0005))) (q (q (w 0x1d9c001406d85ee 0x1ce4f4800280e3 0xa03bc4970005 0x4d4001407b8146) (w 0x1fe143800280fb 0xa040c9f50005 0x14c01c40038656 0xac44880028073)) (q (w 0x1b400c400380c2 0xae675808a8033 0x11462580470019 0x11627a806500be) (w 0x11e01a83450421 0x14e04880190309 0x2440a6804d00dd 0x53c0c7404d80ce)))) (q (q (q (w 0x1cc038802101c2 0x2acc025402180ce 0x1e043ee80d10912 0x743d589990e6a) (w 0xbbc01d85c900c6 0x15404d80210266 0x49405d80e90cb2 0x1ec06e809100a6)) (q (w 0x4bc0758105009a 0x19c01a80a1003e 0x162025c091030a 0x19c02e807d01ae) (w 0x8c3bf852a809b 0xec26284bf0f26 0x196406e807b05de 0x183c074804b0a5a))) (q (q (w 0xd405080bb0b92 0x3ac097804d00ce 0xe43f381330016 0x19c00c81250136) (w 0x293c099400b806a 0x14b400780210d42 0x2c02180eb01d2 0x19c05d804b0032)) (q (w 0x2e1768185006a 0x4bc206400f8326 0xd400780bb01d2 0x19c0ed401980ce) (w 0x1c2010c00f006a 0x102011c067031e 0x1c40b3809d02b6 0xe60c2803d00e6)))))) (q (q (q (q (q (w 0x6140e281b50045 0x192400940398072 0x15c01240138072 0x16c2aa806b0066) (w 0x65c054809503ae 0x2dfc26584eb00f6 0x3ac0cf812f1346 0x1f6c02787910026)) (q (w 0x1634074852d0d42 0xe432480910042 0x3c033800b0176 0xc340fe4025806a) (w 0x268c27581d70aaa 0x3a4296801301d6 0xe404880bb004a 0x4e01a800f00ce))) (q (q (w 0x1634082807f0cfd 0x12400580130166 0x4c0d180490032 0xa407e40258016) (w 0x168c3ef83e314a6 0x4cc0b98095024a 0x19c01280bb0026 0xaa019c00f006a)) (q (w 0xcc03286490b1a 0xdc0fa402b804a 0x39c0e785f300ee 0xe9c32480910b1a) (w 0x7bc0a8833d0752 0xac1bf8033074a 0x25409280130266 0x19c00580bb004a)))) (q (q (q (w 0x2ca01bc035001e 0xdc1498ca9082a 0x94019802b061a 0x4e00580130b1a) (w 0x7440db402580f2 0x441a4865d0402 0x1ebc3ee87b90bd6 0x1e8c4cc8a1d0a66)) (q (w 0x4bc59e801d1532 0x1d400f80eb033e 0xeec07480bb029a 0x3c01280a100da) (w 0x19c010800b006a 0x151409840118026 0x11041948a930222 0x1f5426189d30e1a))) (q (q (w 0x4941c285a3068a 0x1d405d81050022 0x3c0338173029a 0x8401a800b004a) (w 0x129c3a840118026 0xc41a5878d0346 0x7fc2218001021a 0x2b342a380eb0402)) (q (w 0x1ecc0d78b3d0bd6 0x1f6c3ee87d5009e 0x1214074852d1686 0x53403a806d002a) (w 0x3c0b980110176 0x2840058021006a 0x560098067004a 0x80c0ff80470011))))) (q (q (q (q (w 0x1f5401f87b30e1a 0xe142d183450fba 0x1d405d8015024a 0x4c0088173029a) (w 0xd4005802500ce 0x6c0014009801e 0x7c0cc40038012 0x19c05d814d181e)) (q (w 0x40a008c00f004a 0x44099802303a6 0x3a40018125020a 0x2b32008c0670012) (w 0xd3c1a887b10002 0x2c3c3dc83890716 0x68c1328ccf0202 0x2ec0a680750266))) (q (q (w 0xd40508025001e 0x600980670016 0x20c59e804501d5 0x3a45a187db009e) (w 0xc09280110002 0x9403380090176 0x6140108035001e 0x2001c6bb0003)) (q (w 0x151401340098122 0x2041ca81110d9a 0x40048021006a 0x5601480008023) (w 0x23200dc0ad0001 0xe0409d811b00a2 0x6c0928047043e 0x1f5438686310c5e)))) (q (q (q (w 0x3f454c83fd0c0a 0x3543ed804f002a 0x9407480bb0a5a 0x8401a80090142) (w 0x6e009800f00ce 0x16ec1bf81b90569 0x21ac36681ef019a 0x442aa802f07da)) (q (w 0x5407e801b02e6 0x3ac383862b082e 0x3543ed804f167a 0x407480bb0a5a) (w 0x4c012800f00ce 0x68a008c009006a 0x4400ac00b002e 0x1f6c0278b3d01d6))) (q (q (w 0x18ac074852d01aa 0xd403380090176 0x46009800f004a 0x3dc3c581590229) (w 0x6bc2458203094e 0x1f7c3ea841f02e6 0x2a641fe870308d2 0x89c3d989ad0486)) (q (w 0x443ee87bd0cba 0x3543ed804f16de 0x19c05d80e90a5a 0x8401280030142) (w 0x4c01a8009001e 0x44c05780968007 0x1a40778005019e 0x1c10280fd0e9a)))))))) (q (q (q (w 0xc0c48445064a 0x26b45668243044e 0x1ef43d98b6f0cba 0x1f7423483fd009e) (w 0x3543818a990fb6 0x4405d80e90a5a 0x403380a10012 0xd400780250026)) (q (w 0x1ecc07940038042 0x323c3ee83f703be 0x14b427480d50f4e 0x19540748569001a) (w 0x5405e802d0ca6 0xc2de81a30a46 0x3c00880bb082e 0x240098035004a))) (q (w 0x600580670002 0x2c000819f0031 0x12 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h59 h64 h106 h107 h112 h114 h115 h122 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475458 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3914,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1019,Z1705,Z2756⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4002 u114 114),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1246 121),(R u70 Z1950 70),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z566,Z4081,Z566,Z566⟩,Z1407,(R u112 Z2266 112),Z3328⟩,⟨(R u112 Z784 112),Z1535,(R u112 Z2482 112),Z3658⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3940,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1060 6),Z1807,(R Z2800 u114 114)⟩,⟨⟨(R u65 Z405 65),Z4020,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1296,Z2005,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z612,(R Z4102 u106 106),Z612,Z612⟩,Z1426,(R Z2325 u125 125),Z3386⟩,⟨Z858,Z1571,(R (R Z2566 u49 49) u58 58),Z3763⟩⟩,⟨⟨⟨Z189,(R Z3958 u106 106),Z189,Z189⟩,Z1105,Z1852,(R u115 Z2838 115)⟩,⟨⟨Z453,(R Z4041 u114 114),Z453,Z453⟩,Z1365,(R u121 Z2107 121),Z3246⟩,⟨⟨(R u70 Z661 70),Z4135,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1483,(R u112 Z2371 112),Z3510⟩,⟨Z929,(R Z1610 u64 64),Z2659,Z3832⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3981,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1174,(R Z1902 u69 69),(R Z2883 u64 64)⟩,⟨⟨(R u107 Z519 107),Z4061,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1385,(R (R u107 Z2217 107) u123 123),Z3301⟩,⟨⟨(R u71 Z723 71),Z4164,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1514,(R u107 Z2421 107),Z3589⟩,⟨Z977,Z1639,Z2691,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3922,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1031,(R (R Z1743 u106 106) u114 114),Z2762⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4008,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1255 121),(R u7 Z1965 7),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z576,Z4087,Z576,Z576⟩,Z1411,Z2276,Z3337⟩,⟨(R u1 Z798 1),Z1543,(R u112 Z2486 112),Z3689⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3945,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1074 6),Z1820,(R Z2805 u114 114)⟩,⟨⟨Z421,Z4027,Z421,Z421⟩,(R Z1318 u122 122),(R Z2035 u48 48),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z619,Z4109,Z619,Z619⟩,(R (R Z1451 u25 25) u61 61),Z2329,Z3410⟩,⟨Z872,Z1576,(R u115 Z2626 115),Z3780⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3969,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1142 71),(R Z1874 u5 5),(R u115 Z2843 115)⟩,⟨⟨(R Z472 u106 106),Z4046,(R Z472 u106 106),(R Z472 u106 106)⟩,(R Z1373 u123 123),(R (R Z2141 u41 41) u58 58),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z670 70),Z4139,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1490,(R (R Z2407 u43 43) u48 48),Z3517⟩,⟨(R u115 Z937 115),Z1618,Z2663,Z3861⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3985,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1186,(R u6 Z1918 6),Z2891⟩,⟨⟨Z550,Z4065,Z550,Z550⟩,Z1389,(R (R u107 Z2222 107) u123 123),Z3305⟩,⟨(R u71 Z730 71),Z1519,(R u107 Z2427 107),Z3613⟩,⟨Z990,(R u65 Z1670 65),(R (R Z2721 u49 49) u61 61),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3930,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1039,(R u115 Z1775 115),Z2771⟩,⟨⟨Z368,Z4012,Z368,Z368⟩,(R u121 Z1261 121),(R u71 Z1988 71),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z580,(R Z4091 u106 106),Z580,Z580⟩,Z1415,Z2291,Z3373⟩,⟨(R u65 Z832 65),Z1562,(R u121 (R u115 Z2529 115) 121),Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3949,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1091 70),Z1828,Z2810⟩,⟨⟨Z431,Z4031,Z431,Z431⟩,Z1322,(R u112 Z2045 112),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z628 u69 69),(R Z4114 u106 106),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1468,Z2346,Z3433⟩,⟨(R Z894 u114 114),Z1582,(R u115 Z2639 115),Z3803⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3973,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1150 71),Z1884,Z2847⟩,⟨⟨(R Z500 u43 43),Z4050,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1377,(R u107 Z2200 107),Z3292⟩,⟨⟨(R u70 Z677 70),(R Z4151 u114 114),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1497,(R u112 Z2412 112),Z3546⟩,⟨Z951,Z1626,Z2667,Z3866⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3990,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1198,(R u70 Z1935 70),Z2908⟩,⟨⟨Z554,Z4072,Z554,Z554⟩,Z1393,Z2239,(R u112 Z3309 112)⟩,⟨Z745,Z1525,(R u112 Z2466 112),Z3617⟩,⟨Z998,(R u65 Z1679 65),(R Z2747 u125 125),Z3904⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3934,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1048,(R u115 Z1784 115),Z2787⟩,⟨⟨(R u65 Z396 65),Z4016,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1292 u25 25) u58 58),(R u71 Z2000 71),(R Z3103 u123 123)⟩,⟨⟨Z596,Z4098,Z596,Z596⟩,Z1419,Z2303,Z3380⟩,⟨Z847,Z1566,Z2560,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3954,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1099 70),Z1847,Z2834⟩,⟨⟨Z440,Z4035,Z440,Z440⟩,Z1354,Z2060,(R Z3210 u122 122)⟩,⟨⟨Z633,(R Z4120 u106 106),Z633,Z633⟩,(R Z1479 u125 125),(R u112 Z2359 112),Z3441⟩,⟨Z898,Z1586,(R (R u115 Z2645 115) u123 123),Z3827⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3977,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1156 71),Z1892,Z2859⟩,⟨⟨(R u107 Z507 107),(R Z4056 u114 114),(R u107 Z507 107),(R u107 Z507 107)⟩,Z1381,(R u107 Z2207 107),Z3297⟩,⟨⟨(R u7 Z704 7),Z4160,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1509,(R u112 Z2416 112),Z3568⟩,⟨Z973,Z1635,(R u115 Z2681 115),Z3875⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3994 u106 106),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1207,(R u70 Z1944 70),(R u121 Z2942 121)⟩,⟨⟨Z559,Z4076,Z559,Z559⟩,Z1403,(R u112 (R u107 Z2256 107) 112),Z3319⟩,⟨(R u112 Z775 112),Z1530,(R u112 Z2472 112),Z3627⟩,⟨Z1003,Z1695,(R Z2752 u125 125),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3916,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1022,Z1707,Z2758⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4005,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1249 121),(R u70 Z1951 70),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z569,(R Z4083 u114 114),Z569,Z569⟩,Z1408,(R u112 Z2267 112),Z3331⟩,⟨Z786,Z1537,(R u112 Z2483 112),Z3660⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3942,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1063 6),Z1810,(R Z2801 u114 114)⟩,⟨⟨(R u65 Z408 65),(R Z4021 u106 106),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1307,Z2011,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z613,Z4104,Z613,Z613⟩,Z1427,(R Z2326 u125 125),Z3388⟩,⟨Z860,Z1572,(R Z2567 u58 58),Z3775⟩⟩,⟨⟨⟨Z190,Z3962,Z190,Z190⟩,(R u7 Z1113 7),Z1860,(R u115 Z2839 115)⟩,⟨⟨Z459,Z4043,Z459,Z459⟩,(R Z1370 u123 123),(R u121 Z2109 121),Z3247⟩,⟨⟨(R u70 Z664 70),Z4136,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1484,(R Z2380 u106 106),Z3512⟩,⟨(R u115 Z931 115),(R Z1612 u64 64),Z2660,Z3854⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3982,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1178,(R Z1903 u69 69),(R Z2884 u64 64)⟩,⟨⟨Z521,Z4062,Z521,Z521⟩,Z1386,(R (R u107 Z2219 107) u123 123),(R u112 Z3302 112)⟩,⟨⟨(R u71 Z726 71),Z4165,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1516,Z2422,Z3591⟩,⟨Z978,Z1640,Z2693,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3925 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1034,(R (R Z1744 u106 106) u114 114),Z2764⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4009,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1257 121),(R u7 Z1967 7),Z3095⟩,⟨⟨Z577,Z4088,Z577,Z577⟩,Z1412,Z2278,Z3339⟩,⟨(R u65 Z821 65),Z1544,(R u112 Z2487 112),Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3946,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1079,Z1823,Z2806⟩,⟨⟨Z424,Z4028,Z424,Z424⟩,(R Z1319 u122 122),(R u112 Z2039 112),Z3198⟩,⟨⟨Z622,Z4110,Z622,Z622⟩,(R (R Z1453 u25 25) u61 61),Z2334,Z3415⟩,⟨Z873,Z1578,(R u115 Z2627 115),Z3782⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3970,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1144 71),(R Z1875 u5 5),(R u115 Z2844 115)⟩,⟨⟨(R Z473 u106 106),Z4047,(R Z473 u106 106),(R Z473 u106 106)⟩,(R Z1374 u123 123),(R (R Z2142 u41 41) u58 58),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z673 70),(R Z4148 u114 114),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1491,(R u112 (R u107 Z2409 107) 112),Z3519⟩,⟨(R u115 Z939 115),Z1620,Z2664,Z3862⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3986,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1191,(R u6 Z1924 6),Z2896⟩,⟨⟨Z551,(R Z4066 u106 106),Z551,Z551⟩,Z1390,Z2223,(R u112 Z3306 112)⟩,⟨(R u71 Z732 71),Z1520,(R u112 Z2462 112),Z3614⟩,⟨Z992,(R u65 Z1673 65),(R (R Z2722 u49 49) u61 61),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3931,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1041,(R u107 Z1777 107),Z2781⟩,⟨⟨(R u1 Z370 1),Z4013,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1263,(R u71 Z1993 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z584,Z4093,Z584,Z584⟩,Z1416,(R (R Z2297 u41 41) u61 61),Z3375⟩,⟨(R u65 Z837 65),Z1563,(R u121 Z2531 121),Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3950,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1093 70),Z1833,Z2814⟩,⟨⟨Z433,Z4032,Z433,Z433⟩,Z1339,(R u112 Z2048 112),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z630 u69 69),(R (R Z4116 u106 106) u114 114),(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1476 u125 125),Z2348,Z3434⟩,⟨(R Z895 u114 114),Z1583,(R (R u115 Z2641 115) u123 123),Z3806⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3974,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1152 71),Z1886,(R u115 Z2849 115)⟩,⟨⟨Z503,Z4051,Z503,Z503⟩,Z1378,(R u107 Z2201 107),(R u112 Z3293 112)⟩,⟨⟨(R u70 Z679 70),(R Z4152 u114 114),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1499,(R u112 (R u107 Z2413 107) 112),Z3563⟩,⟨Z952,Z1629,(R u115 Z2678 115),Z3868⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3991,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1200,(R u70 Z1938 70),Z2909⟩,⟨⟨Z555,Z4073,Z555,Z555⟩,Z1394,Z2243,(R u112 Z3310 112)⟩,⟨Z751,Z1526,(R u112 Z2467 112),Z3618⟩,⟨Z1000,(R u65 Z1682 65),(R Z2748 u125 125),Z3906⟩⟩⟩,⟨⟨⟨⟨Z35,Z3936,Z35,Z35⟩,(R Z1051 u69 69),(R u115 (R u107 Z1786 107) 115),Z2788⟩,⟨⟨(R u65 Z399 65),Z4017,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1293 u25 25) u58 58),(R u71 Z2002 71),(R Z3104 u122 122)⟩,⟨⟨Z599,Z4099,Z599,Z599⟩,Z1420,Z2304,Z3382⟩,⟨Z849,Z1567,(R (R Z2562 u49 49) u58 58),Z3735⟩⟩,⟨⟨⟨Z161,Z3955,Z161,Z161⟩,(R u70 Z1100 70),Z1849,Z2835⟩,⟨⟨Z443,Z4036,Z443,Z443⟩,Z1356,(R u121 (R u107 Z2102 107) 121),Z3211⟩,⟨⟨(R u6 Z642 6),(R Z4121 u106 106),(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1480 u125 125),Z2363,Z3495⟩,⟨(R Z924 u51 51),Z1587,(R (R u115 Z2646 115) u123 123),Z3828⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3978,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1158,Z1895,(R Z2880 u64 64)⟩,⟨⟨(R u107 Z510 107),Z4058,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1382,(R u107 Z2209 107),(R u112 Z3298 112)⟩,⟨⟨(R u71 Z714 71),Z4161,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1510,(R u112 Z2418 112),Z3569⟩,⟨Z974,Z1636,(R u115 Z2682 115),Z3876⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3997,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1210,(R u70 Z1946 70),(R u121 Z2943 121)⟩,⟨⟨Z561,Z4077,Z561,Z561⟩,Z1404,(R u107 Z2257 107),Z3320⟩,⟨Z777,Z1531,(R u112 Z2473 112),Z3653⟩,⟨Z1004,Z1696,Z2753,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3918 u106 106),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1025 u5 5),Z1710,Z2759⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4006,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1251 121),Z1958,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z574,Z4085,Z574,Z574⟩,Z1409,(R u112 Z2268 112),Z3333⟩,⟨Z792,Z1538,(R u112 Z2484 112),Z3661⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3943,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1067 6),Z1816,(R Z2802 u114 114)⟩,⟨⟨(R u65 Z412 65),Z4023,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1312,Z2023,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z616,(R Z4106 u114 114),Z616,Z616⟩,Z1428,(R Z2327 u125 125),Z3390⟩,⟨Z863,Z1573,(R u115 Z2623 115),Z3776⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3965 u114 114),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1124 7),Z1866,Z2840⟩,⟨⟨(R Z469 u106 106),Z4044,(R Z469 u106 106),(R Z469 u106 106)⟩,(R Z1371 u123 123),(R (R Z2138 u41 41) u58 58),Z3257⟩,⟨⟨(R u70 Z667 70),Z4137,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1485,Z2382,Z3514⟩,⟨(R u115 Z933 115),(R Z1613 u64 64),Z2661,Z3859⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3983,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1181,(R u6 Z1912 6),(R Z2885 u64 64)⟩,⟨⟨Z527,Z4063,Z527,Z527⟩,Z1387,(R (R u107 Z2220 107) u123 123),Z3303⟩,⟨⟨(R u71 Z727 71),Z4166,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1517,Z2424,Z3593⟩,⟨Z986,(R u1 Z1647 1),(R Z2699 u114 114),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3926 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1035,(R (R Z1745 u106 106) u114 114),Z2768⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4010,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1258 121),(R u7 Z1973 7),Z3096⟩,⟨⟨Z578,Z4089,Z578,Z578⟩,Z1413,Z2280,Z3341⟩,⟨(R u65 Z824 65),Z1547,(R u121 (R u115 Z2525 115) 121),Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3947,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1086 70),Z1824,Z2808⟩,⟨⟨Z425,Z4029,Z425,Z425⟩,(R Z1320 u122 122),(R u112 Z2042 112),Z3204⟩,⟨⟨Z625,Z4111,Z625,Z625⟩,(R (R Z1454 u25 25) u61 61),Z2335,Z3417⟩,⟨Z876,Z1579,(R u115 Z2630 115),Z3783⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3971,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1146 71),Z1880,(R u115 Z2845 115)⟩,⟨⟨Z474,Z4048,Z474,Z474⟩,Z1375,(R Z2143 u58 58),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z674 70),(R Z4149 u114 114),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1494,(R u112 Z2410 112),Z3524⟩,⟨(R u115 Z942 115),Z1624,Z2665,Z3863⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3987,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1193,(R u6 Z1925 6),Z2906⟩,⟨⟨Z552,Z4068,Z552,Z552⟩,Z1391,Z2237,(R u112 Z3307 112)⟩,⟨Z735,Z1522,(R u112 Z2463 112),Z3615⟩,⟨Z993,(R u65 Z1675 65),Z2729,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3932,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1043,(R u115 Z1778 115),Z2782⟩,⟨⟨(R u1 Z373 1),Z4014,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1269,(R u71 Z1994 71),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z586,(R Z4095 u114 114),Z586,Z586⟩,Z1417,(R (R Z2299 u41 41) u61 61),Z3376⟩,⟨Z840,Z1564,(R u121 Z2532 121),Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3952,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1095 70),Z1839,Z2815⟩,⟨⟨Z434,Z4033,Z434,Z434⟩,(R Z1343 u25 25),(R u112 Z2051 112),(R Z3208 u125 125)⟩,⟨⟨(R Z631 u69 69),(R Z4118 u106 106),(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1477 u125 125),(R u112 Z2357 112),Z3437⟩,⟨(R Z896 u114 114),Z1584,(R (R u115 Z2642 115) u123 123),Z3823⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3975,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1153 71),Z1889,(R u115 Z2850 115)⟩,⟨⟨(R u107 Z504 107),(R Z4052 u106 106),(R u107 Z504 107),(R u107 Z504 107)⟩,Z1379,(R u107 Z2203 107),Z3294⟩,⟨⟨Z682,Z4158,Z682,Z682⟩,Z1500,(R u112 (R u107 Z2414 107) 112),Z3564⟩,⟨Z963,Z1630,(R u115 Z2679 115),Z3873⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3992,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1202,(R u70 Z1940 70),Z2910⟩,⟨⟨Z556,Z4074,Z556,Z556⟩,Z1395,(R u112 (R u107 Z2254 107) 112),Z3317⟩,⟨(R u112 Z769 112),Z1528,(R u112 Z2469 112),Z3619⟩,⟨Z1001,Z1687,(R Z2750 u125 125),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3937,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1053 u69 69),(R u115 (R u107 Z1789 107) 115),Z2793⟩,⟨⟨(R u65 Z402 65),Z4018,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1294 u25 25) u58 58),(R u71 Z2003 71),Z3158⟩,⟨⟨(R Z602 u5 5),Z4100,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1421,Z2315,Z3384⟩,⟨Z854,Z1569,(R (R Z2563 u49 49) u58 58),Z3754⟩⟩,⟨⟨⟨Z187,Z3956,Z187,Z187⟩,(R u70 Z1102 70),Z1850,Z2836⟩,⟨⟨Z446,(R Z4037 u106 106),Z446,Z446⟩,Z1360,(R u121 (R u107 Z2104 107) 121),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u6 Z650 6),(R Z4122 u106 106),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1481,Z2365,Z3500⟩,⟨Z926,Z1608,Z2647,Z3829⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3979,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1163,(R Z1900 u69 69),(R Z2881 u64 64)⟩,⟨⟨(R u107 Z513 107),Z4059,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1383,(R u107 Z2211 107),Z3299⟩,⟨⟨(R u71 Z717 71),Z4162,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1511,(R u107 Z2419 107),Z3570⟩,⟨Z975,Z1637,(R u115 Z2683 115),Z3877⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3998,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1212,(R u70 Z1947 70),(R u121 Z2944 121)⟩,⟨⟨Z563,Z4078,Z563,Z563⟩,Z1405,(R u107 Z2258 107),Z3321⟩,⟨(R u112 Z778 112),Z1533,(R u112 Z2475 112),Z3654⟩,⟨Z1008,Z1701,Z2754,Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3921,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1027 u5 5),(R Z1742 u114 114),Z2760⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4007,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1252 121),(R u7 Z1962 7),Z3052⟩,⟨⟨Z575,Z4086,Z575,Z575⟩,Z1410,Z2269,Z3335⟩,⟨(R u1 Z795 1),Z1541,(R u112 Z2485 112),Z3675⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3944,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1069 6),Z1817,(R Z2804 u114 114)⟩,⟨⟨Z417,(R Z4025 u114 114),Z417,Z417⟩,(R Z1317 u122 122),(R Z2033 u48 48),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z618,Z4108,Z618,Z618⟩,(R (R Z1450 u25 25) u61 61),(R Z2328 u125 125),Z3405⟩,⟨Z868,Z1575,(R u115 Z2624 115),Z3778⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3966 u114 114),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1139 71),Z1869,Z2841⟩,⟨⟨(R Z471 u106 106),Z4045,(R Z471 u106 106),(R Z471 u106 106)⟩,(R Z1372 u123 123),(R (R Z2140 u41 41) u58 58),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z668 70),Z4138,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1488,Z2398,Z3515⟩,⟨Z935,Z1617,Z2662,Z3860⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3984,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1184,(R u6 Z1914 6),Z2890⟩,⟨⟨Z548,Z4064,Z548,Z548⟩,Z1388,(R (R u107 Z2221 107) u123 123),(R u112 Z3304 112)⟩,⟨⟨(R u71 Z729 71),Z4167,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1518,(R u107 Z2425 107),Z3596⟩,⟨Z989,(R (R Z1661 u41 41) u49 49),Z2700,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3929,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1037,Z1746,Z2770⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4011,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1260 121),(R u7 Z1978 7),Z3097⟩,⟨⟨Z579,Z4090,Z579,Z579⟩,Z1414,Z2285,Z3372⟩,⟨(R u65 Z830 65),Z1561,(R u121 (R u115 Z2528 115) 121),Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3948,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1089 70),Z1825,Z2809⟩,⟨⟨Z428,Z4030,Z428,Z428⟩,(R Z1321 u122 122),Z2043,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z627 u69 69),Z4112,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1456,Z2336,Z3422⟩,⟨Z882,Z1581,(R u115 Z2633 115),Z3801⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3972,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1148 71),Z1881,Z2846⟩,⟨⟨Z486,Z4049,Z486,Z486⟩,Z1376,(R u107 Z2198 107),Z3291⟩,⟨⟨(R u70 Z676 70),(R Z4150 u114 114),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1496,(R u112 Z2411 112),Z3531⟩,⟨Z945,Z1625,Z2666,Z3864⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3989,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1194,Z1926,Z2907⟩,⟨⟨Z553,(R Z4070 u114 114),Z553,Z553⟩,Z1392,Z2238,Z3308⟩,⟨Z739,Z1523,(R u112 Z2464 112),Z3616⟩,⟨Z995,(R u65 Z1676 65),Z2730,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3933,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1045,(R u115 (R u107 Z1780 107) 115),Z2783⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4015,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R Z1291 u25 25) u58 58),(R u71 Z1997 71),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z590,Z4097,Z590,Z590⟩,Z1418,(R (R Z2302 u41 41) u61 61),Z3378⟩,⟨Z845,Z1565,Z2557,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3953,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1097 70),Z1846,(R u115 Z2833 115)⟩,⟨⟨Z437,Z4034,Z437,Z437⟩,Z1350,(R u112 Z2054 112),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z632 u69 69),(R Z4119 u106 106),(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1478 u125 125),(R u112 Z2358 112),Z3439⟩,⟨(R Z897 u114 114),Z1585,(R (R u115 Z2644 115) u123 123),Z3826⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3976,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1155 71),Z1890,Z2856⟩,⟨⟨Z506,Z4054,Z506,Z506⟩,Z1380,(R u107 Z2205 107),(R u112 Z3296 112)⟩,⟨⟨Z686,Z4159,Z686,Z686⟩,Z1508,(R u112 (R u107 Z2415 107) 112),Z3566⟩,⟨Z972,Z1634,(R u115 Z2680 115),Z3874⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3993 u106 106),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1204,(R u70 Z1941 70),Z2911⟩,⟨⟨Z557,Z4075,Z557,Z557⟩,Z1402,(R u112 (R u107 Z2255 107) 112),Z3318⟩,⟨(R u112 Z772 112),Z1529,(R u112 Z2470 112),Z3620⟩,⟨Z1002,Z1693,(R Z2751 u125 125),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3938,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1054 u69 69),Z1799,Z2794⟩,⟨⟨(R u65 Z403 65),Z4019,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1295 u58 58),(R u71 Z2004 71),Z3178⟩,⟨⟨Z609,Z4101,Z609,Z609⟩,Z1422,(R Z2323 u125 125),Z3385⟩,⟨Z856,Z1570,(R (R Z2565 u49 49) u58 58),Z3756⟩⟩,⟨⟨⟨Z188,(R Z3957 u106 106),Z188,Z188⟩,(R u70 Z1103 70),Z1851,(R u115 Z2837 115)⟩,⟨⟨Z450,Z4039,Z450,Z450⟩,Z1362,(R u121 (R u107 Z2106 107) 121),Z3245⟩,⟨⟨(R u6 Z651 6),(R Z4133 u114 114),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1482,(R u112 Z2369 112),Z3509⟩,⟨(R u115 Z928 115),(R Z1609 u64 64),Z2658,Z3830⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3980,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1170,(R Z1901 u69 69),Z2882⟩,⟨⟨(R u107 Z516 107),Z4060,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1384,(R u107 Z2214 107),(R u112 Z3300 112)⟩,⟨⟨(R u71 Z720 71),Z4163,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1513,(R u107 Z2420 107),Z3575⟩,⟨Z976,Z1638,Z2690,Z3879⟩⟩,⟨⟨⟨Z315,(R Z4001 u114 114),Z315,Z315⟩,Z1213,(R u70 Z1949 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z565,(R Z4079 u106 106),Z565,Z565⟩,Z1406,(R u107 Z2259 107),Z3325⟩,⟨(R u112 Z781 112),Z1534,(R u112 Z2479 112),Z3656⟩,⟨Z1013,Z1704,Z2755,Z3913⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
