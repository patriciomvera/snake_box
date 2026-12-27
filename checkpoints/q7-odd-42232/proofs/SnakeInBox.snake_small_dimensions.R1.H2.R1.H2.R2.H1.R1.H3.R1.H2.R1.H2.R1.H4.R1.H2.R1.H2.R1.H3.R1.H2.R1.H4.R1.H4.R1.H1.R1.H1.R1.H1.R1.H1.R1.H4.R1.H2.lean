import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (lf 548883) (lf 9150449853405299277976) (lf 1153045214430691536) (lf 128655343566906)) (node (lf 119309428007063) (lf 9445602264933595480224) (lf 69826572574823) (lf 119309428007063)) (node (lf 95119098552483) (lf 5436448843) (lf 17249050861) (lf 95119098552483)) (node (lf 15906218149) (lf 66526426882121) (lf 3309885) (lf 15906218149))) (node (node (lf 13691617436) (lf 35738221977629) (lf 1071984270166769830) (lf 136352864600136)) (node (lf 102814874558611) (lf 1630279) (lf 140203907735727) (lf 102814874558611)) (node (lf 56628540203047) (lf 1695823) (lf 141304359002353) (lf 56628540203047)) (node (lf 1450033) (lf 119311307448473) (lf 3252619) (lf 1450033))) (node (node (lf 1220629) (lf 35738356244535) (lf 132506789159081) (lf 1785946)) (node (lf 10537361557) (lf 963883583378350274) (lf 141303419363561) (lf 10537361557)) (node (lf 128104984289447) (lf 62128917192777) (lf 3195139) (lf 128104984289447)) (node (lf 32989107363860) (lf 53332555767885) (lf 123156577386536) (lf 32989107363860))) (node (node (lf 118207768879251) (lf 140200551866543) (lf 68727060930667) (lf 131957099724906)) (node (lf 53330676293657) (lf 8560262138234951729288) (lf 17249018041) (lf 53330676293657)) (node (lf 837765199746654370) (lf 14832803989) (lf 3293455) (lf 837765199746654370)) (node (lf 66524279136309) (lf 53332690034719) (lf 116560447045686) (lf 66524279136309)))) (node (node (node (lf 1597603) (lf 103916399583387) (lf 1153045214162190496) (lf 116561118134336)) (node (lf 6789122479188201341064) (lf 13624713411) (lf 61030076833839) (lf 6789122479188201341064)) (node (lf 94569275629730) (lf 6241755205) (lf 16980484317) (lf 94569275629730)) (node (lf 3288719399) (lf 66526963769417) (lf 3162439) (lf 3288719399))) (node (node (lf 1695903) (lf 106115557187741) (lf 62129454243913) (lf 1736788)) (node (lf 120407194820755) (lf 56630687883331) (lf 140203773485263) (lf 120407194820755)) (node (lf 127004935774371) (lf 7449731143) (lf 141304358969569) (lf 127004935774371)) (node (lf 62126769446953) (lf 1794139) (lf 100065759117336) (lf 62126769446953))) (node (node (lf 46732801155093) (lf 69823350956079) (lf 1117020816129196200) (lf 136354475212896)) (node (lf 14832607389) (lf 44535120453701) (lf 9445818464107210014896) (lf 14832607389)) (node (lf 8560118005452542083208) (lf 123709085556937) (lf 3326211) (lf 8560118005452542083208)) (node (lf 34088619008038) (lf 123709890978005) (lf 100067638165556) (lf 34088619008038))) (node (node (lf 118209782145171) (lf 7084410014100092207262) (lf 139104396091627) (lf 136355548954736)) (node (lf 1008911880453079196) (lf 12175328513094859710530) (lf 1024107) (lf 1008911880453079196)) (node (lf 3288703019) (lf 52232641372183) (lf 3277079) (lf 3288703019)) (node (lf 66524279136297) (lf 69825498701903) (lf 126456051843126) (lf 66524279136297)))) (node (node (node (lf 11275534473) (lf 855787295844155546) (lf 60480119693350) (lf 128655746220096)) (node (lf 7969822190145161576584) (lf 46734412128323) (lf 132507192090855) (lf 7969822190145161576584)) (node (lf 1368103) (lf 13758980293) (lf 8523604031) (lf 1368103)) (node (lf 7449600047) (lf 119311441764505) (lf 3195211) (lf 7449600047))) (node (node (lf 1543675923) (lf 139100906021045) (lf 57731273269289) (lf 136353669906516)) (node (lf 1946378261) (lf 118210990497987) (lf 8855513644349823500462) (lf 1946378261)) (node (lf 127005338427555) (lf 16040730831) (lf 141304358772929) (lf 127005338427555)) (node (lf 132503030833321) (lf 14765744282) (lf 1245208) (lf 132503030833321))) (node (node (lf 117110136283283) (lf 106115691405471) (lf 131407546245323) (lf 1966192)) (node (lf 10805829787) (lf 128107668906183) (lf 2039989) (lf 10805829787)) (node (lf 129204361732267) (lf 1008921229322191048) (lf 3195149) (lf 129204361732267)) (node (lf 105015642742935) (lf 121510733455565) (lf 123157382692916) (lf 105015642742935))) (node (node (lf 963870386419851410) (lf 35738356162593) (lf 139104127639725) (lf 963870386419851410)) (node (lf 11476967587) (lf 129206375243971) (lf 1040475) (lf 11476967587)) (node (lf 4094009381) (lf 14497276102) (lf 3277083) (lf 4094009381)) (node (lf 66524279119913) (lf 1843297) (lf 138550679928886) (lf 66524279119913)))) (node (node (node (lf 147339658756124) (lf 35738222026805) (lf 131407143297191) (lf 116561655005256)) (node (lf 10404368998033204142098) (lf 117111747322053) (lf 140203907735783) (lf 10404368998033204142098)) (node (lf 56628003282983) (lf 14832771277) (lf 140754603065534) (lf 56628003282983)) (node (lf 16040452267) (lf 119311441666201) (lf 3342701) (lf 16040452267))) (node (node (lf 10134659219) (lf 139101174472861) (lf 132506789404841) (lf 128657222615126)) (node (lf 4093878293) (lf 118211393151171) (lf 508967238281003056) (lf 4093878293)) (node (lf 1035923583082487970) (lf 1071971074416656582) (lf 9482770504547611443392) (lf 1035923583082487970)) (node (lf 1080969475564880040) (lf 1810525) (lf 100066832859176) (lf 1080969475564880040))) (node (node (lf 47832446984211) (lf 140200686117023) (lf 130857723322538) (lf 128658296356966)) (node (lf 12819095703) (lf 128107668906181) (lf 138555109834932) (lf 12819095703)) (node (lf 102816082649251) (lf 50583441154068) (lf 3162383) (lf 102816082649251)) (node (lf 104465886920854) (lf 139103053766813) (lf 138550545711156) (lf 104465886920854))) (node (node (lf 101715094462613) (lf 292766964886405152) (lf 1135039063399170220) (lf 101715094462613)) (node (lf 29139809902627) (lf 129207314800843) (lf 745531) (lf 29139809902627)) (node (lf 12684992683) (lf 53332287348821) (lf 3309863) (lf 12684992683)) (node (lf 101717107875993) (lf 436900847076180048) (lf 117660227125306) (lf 101717107875993))))) (node (node (node (node (lf 141841429446674) (lf 1531963) (lf 1013430876934635680) (lf 131953878499386)) (node (lf 88520954912905) (lf 4765294659) (lf 62129856897103) (lf 88520954912905)) (node (lf 99517145063587) (lf 5436448837) (lf 17249050845) (lf 99517145063587)) (node (lf 15906349229) (lf 66526963769429) (lf 3350935) (lf 15906349229))) (node (node (lf 647215) (lf 68723839311925) (lf 130857387475110) (lf 138551887888456)) (node (lf 120407060603027) (lf 47833655337027) (lf 140203773485287) (lf 120407060603027)) (node (lf 10846928735012546469922) (lf 5436465223) (lf 141304359002337) (lf 10846928735012546469922)) (node (lf 62126769446959) (lf 136903761928345) (lf 3187075) (lf 62126769446959))) (node (node (lf 29138736029715) (lf 35738356211759) (lf 136904835670185) (lf 1835104)) (node (lf 12684861595) (lf 1035941177416278210) (lf 132507192074417) (lf 12684861595)) (node (lf 128105521160357) (lf 123709085573321) (lf 3219847) (lf 128105521160357)) (node (lf 846777897163456660) (lf 68725987057749) (lf 1376296) (lf 846777897163456660))) (node (node (lf 118208171548823) (lf 140200551866527) (lf 62129722712141) (lf 136355146301546)) (node (lf 10625612834976808796184) (lf 8560262142083443769480) (lf 141303956185273) (lf 10625612834976808796184)) (node (lf 1053937981860438178) (lf 14295802005) (lf 3326223) (lf 1053937981860438178)) (node (lf 35737953558569) (lf 53332690001999) (lf 117659958689846) (lf 35737953558569)))) (node (node (node (lf 13020446866) (lf 105015911211163) (lf 1892455) (lf 117660629778496)) (node (lf 7969714099905612644488) (lf 13624729795) (lf 69826438291503) (lf 7969714099905612644488)) (node (lf 98967322140834) (lf 7315497029) (lf 16980353213) (lf 98967322140834)) (node (lf 4228259887) (lf 66526963769369) (lf 3211591) (lf 4228259887))) (node (node (lf 1695919) (lf 139101174472891) (lf 62129454243881) (lf 126458065109076)) (node (lf 120409073901723) (lf 56630687948871) (lf 140203773485231) (lf 120409073901723)) (node (lf 100617059377319) (lf 7449862223) (lf 141304358969537) (lf 100617059377319)) (node (lf 11216124826914795126824) (lf 423388948615217178) (lf 102264782405656) (lf 11216124826914795126824))) (node (node (lf 46732801187861) (lf 69823350956063) (lf 1117024664621220008) (lf 138553498501216)) (node (lf 1302559) (lf 48933166964805) (lf 8892402629997261095088) (lf 1302559)) (node (lf 8560118009301034123400) (lf 132505178579145) (lf 3350935) (lf 8560118009301034123400)) (node (lf 34088619008022) (lf 123709890977997) (lf 102266661453876) (lf 34088619008022))) (node (node (lf 118209782210711) (lf 9371810785588483047582) (lf 132507057873101) (lf 138554572243056)) (node (lf 1335331) (lf 120410416455883) (lf 1024091) (lf 1335331)) (node (lf 3288703013) (lf 51682952798278) (lf 3326231) (lf 3288703013)) (node (lf 35737953542185) (lf 69825498701855) (lf 128655075131446) (lf 35737953542185)))) (node (node (node (lf 13423149193) (lf 103366643761306) (lf 57181517430822) (lf 131954281152576)) (node (lf 7969822190145161560200) (lf 46734412161093) (lf 140203907735787) (lf 7969822190145161560200)) (node (lf 30239321546787) (lf 14832738507) (lf 69826371108926) (lf 30239321546787)) (node (lf 12819243183) (lf 123709622509769) (lf 3342685) (lf 12819243183))) (node (node (lf 1812111379) (lf 139100906021037) (lf 66528037642313) (lf 138552693194836)) (node (lf 2214830101) (lf 118211393167559) (lf 9372026984762097385646) (lf 2214830101)) (node (lf 127005875298467) (lf 13893198023) (lf 141304224686273) (lf 127005875298467)) (node (lf 132504104607917) (lf 120960977551514) (lf 128653061865496) (lf 132504104607917))) (node (node (lf 810733705035423890) (lf 140200686117051) (lf 130307900137643) (lf 2031736)) (node (lf 12819112095) (lf 128106595147913) (lf 2072789) (lf 12819112095)) (node (lf 102815948431523) (lf 1080987069898670284) (lf 3244301) (lf 102815948431523)) (node (lf 104465954168998) (lf 139103053766869) (lf 1474612) (lf 104465954168998))) (node (node (lf 1253401) (lf 292768064666533936) (lf 139104396091565) (lf 1253401)) (node (lf 11476983971) (lf 129207314784459) (lf 1040443) (lf 11476983971)) (node (lf 7315234853) (lf 14497276054) (lf 3277089) (lf 7315234853)) (node (lf 66524279119897) (lf 53332690051153) (lf 105565599039546) (lf 66524279119897)))) (node (node (node (lf 1417373) (lf 35738222026797) (lf 130857454854342) (lf 1638472)) (node (lf 10404369013426501156891) (lf 112163609419970) (lf 132507192058063) (lf 10404369013426501156891)) (node (lf 56628540153895) (lf 14832738501) (lf 17181958334) (lf 56628540153895)) (node (lf 12819226791) (lf 136903762043033) (lf 3285391) (lf 12819226791))) (node (node (lf 10403094675) (lf 7084401006900703232156) (lf 136904835915977) (lf 131955757547606)) (node (lf 6241361941) (lf 127007486173379) (lf 508967238012370992) (lf 6241361941)) (node (lf 1384489) (lf 62128917192783) (lf 9482761497348356702400) (lf 1384489)) (node (lf 1482805) (lf 53332555817045) (lf 102265856147496) (lf 1482805))) (node (node (lf 47832447049751) (lf 105015911309487) (lf 1071986469458493610) (lf 131956831289446)) (node (lf 53330676293663) (lf 128106595131529) (lf 2039929) (lf 53330676293663)) (node (lf 129204361715875) (lf 48384216432660) (lf 3211535) (lf 129204361715875)) (node (lf 1515577) (lf 9298167940976408625308) (lf 102266795671606) (lf 1515577))) (node (node (lf 119307280507029) (lf 141300197744829) (lf 1957999) (lf 119307280507029)) (node (lf 29140078338083) (lf 129207314768067) (lf 13946306041454304903226) (lf 29140078338083)) (node (lf 15906218155) (lf 66526426882133) (lf 3178801) (lf 15906218155)) (node (lf 106115288604825) (lf 436900847076180000) (lf 123157785346106) (lf 106115288604825))))) (node (node (node (node (lf 1335443) (lf 279256166205571098) (lf 1153045214430691488) (lf 136351925076026)) (node (lf 101715094446217) (lf 5033730115) (lf 62129856897071) (lf 101715094446217)) (node (lf 99517413499043) (lf 6241787981) (lf 17249050813) (lf 99517413499043)) (node (lf 8707709976289488486564) (lf 53332287332377) (lf 3178821) (lf 8707709976289488486564))) (node (node (lf 148439304618014) (lf 95509714816837451367415836) (lf 1908841) (lf 117661971955796)) (node (lf 120409073885339) (lf 56630151028807) (lf 131407411994831) (lf 120409073885339)) (node (lf 10847144907794660253730) (lf 6376005711) (lf 141304359002305) (lf 10847144907794660253730)) (node (lf 35737416605737) (lf 9150593986187843240136) (lf 3195259) (lf 35737416605737))) (node (node (lf 46732801122323) (lf 35738356211743) (lf 1117024664621465800) (lf 128657893703776)) (node (lf 14832345243) (lf 1035945575865442498) (lf 141303419347177) (lf 14832345243)) (node (lf 128105521225897) (lf 132505178595529) (lf 3227907) (lf 128105521225897)) (node (lf 1499191) (lf 53332555767837) (lf 131952670539816) (lf 1499191))) (node (node (lf 118209782161559) (lf 140200551833775) (lf 62129722712109) (lf 138554169589866)) (node (lf 864779649745649816) (lf 8560262142083443753096) (lf 1153058409375531192) (lf 864779649745649816)) (node (lf 1053944579064422562) (lf 990910679573102740) (lf 3195157) (lf 1053944579064422562)) (node (lf 35737953558553) (lf 69825498701911) (lf 123157516910646) (lf 35737953558553)))) (node (node (node (lf 145140366901257) (lf 104466222637226) (lf 61029808136231) (lf 123158187999296)) (node (lf 7969822190145161576596) (lf 111063963566275) (lf 110620845065368920025317422) (lf 7969822190145161576596)) (node (lf 98967590576290) (lf 7315628109) (lf 1153060608667254972) (lf 98967590576290)) (node (lf 4228243495) (lf 123709622509781) (lf 3227975) (lf 4228243495))) (node (node (lf 13825851550) (lf 103916399665325) (lf 66527500755017) (lf 128657088397396)) (node (lf 120409073868947) (lf 12027664488512367419458) (lf 140203773452495) (lf 120409073868947)) (node (lf 127005875314855) (lf 14027448523) (lf 141304358904033) (lf 127005875314855)) (node (lf 106114751783081) (lf 121510733373595) (lf 116558433779736) (lf 106114751783081))) (node (node (lf 10182836931263069331474) (lf 106115691405495) (lf 1925227) (lf 1884262)) (node (lf 2214846487) (lf 48933703852103) (lf 2072825) (lf 2214846487)) (node (lf 1400875) (lf 132506252353741) (lf 3227913) (lf 1400875)) (node (lf 30790016876566) (lf 139103322218715) (lf 105565196386356) (lf 30790016876566))) (node (node (lf 819742003801809042) (lf 1581121) (lf 132507057873069) (lf 138555109113976)) (node (lf 2617548835) (lf 129206509478091) (lf 1024059) (lf 2617548835)) (node (lf 4094042157) (lf 51682952798230) (lf 3162395) (lf 4094042157)) (node (lf 35737953542169) (lf 69825364418591) (lf 131953610063926) (lf 35737953542169)))) (node (node (node (lf 368669) (lf 104466155389082) (lf 495453140528185382) (lf 136352327729216)) (node (lf 1269787) (lf 1459208065542299714) (lf 132507192090831) (lf 1269787)) (node (lf 56627600613411) (lf 15906480331) (lf 141304358887615) (lf 56627600613411)) (node (lf 16040468655) (lf 136904298930391) (lf 3318163) (lf 16040468655))) (node (node (lf 1812127763) (lf 139100906021021) (lf 66528037642281) (lf 123159664394326)) (node (lf 4093911069) (lf 127007486189767) (lf 1974385) (lf 4093911069)) (node (lf 127005875364007) (lf 16040714443) (lf 141304224555201) (lf 127005875364007)) (node (lf 864788446912544936) (lf 120960977551514) (lf 138548666662936) (lf 864788446912544936))) (node (node (lf 1237015) (lf 140200686117047) (lf 131407411765419) (lf 2064508)) (node (lf 10671579287) (lf 128107132035269) (lf 2072757) (lf 10671579287)) (node (lf 129204227498147) (lf 1080987069898653896) (lf 3260685) (lf 129204227498147)) (node (lf 104465954168982) (lf 121510733455517) (lf 128654940913716) (lf 104465954168982))) (node (node (lf 18143619768341) (lf 292768064666533920) (lf 1135039063399416012) (lf 18143619768341)) (node (lf 93469629776035) (lf 120410416439491) (lf 876635) (lf 93469629776035)) (node (lf 11879686315) (lf 14430027926) (lf 3178789) (lf 11879686315)) (node (lf 66524816023593) (lf 53332690051105) (lf 109963645616186) (lf 66524816023593)))) (node (node (node (lf 1679517) (lf 68723839311931) (lf 130857454854310) (lf 128656283091016)) (node (lf 102815008792731) (lf 116561924366530) (lf 132507192058031) (lf 102815008792731)) (node (lf 56628003266595) (lf 15906611405) (lf 17114710206) (lf 56628003266595)) (node (lf 16040452263) (lf 123709622493385) (lf 3309935) (lf 16040452263))) (node (node (lf 10403111059) (lf 9298023808193998979228) (lf 128108608430249) (lf 136353804124246)) (node (lf 6241624093) (lf 127008023044291) (lf 508966138500743216) (lf 6241624093)) (node (lf 3837174995301750325284) (lf 62127843418185) (lf 3162371) (lf 3837174995301750325284)) (node (lf 33538661720085) (lf 51133398294605) (lf 105564391079976) (lf 33538661720085))) (node (node (lf 10256632915856673923090) (lf 105015911309471) (lf 129758144315562) (lf 136354877866086)) (node (lf 35736342732825) (lf 7969930299079227113608) (lf 17249018089) (lf 35736342732825)) (node (lf 129205167055019) (lf 14832836821) (lf 3244303) (lf 129205167055019)) (node (lf 35737953558581) (lf 53332690034775) (lf 105565330604086) (lf 35737953558581))) (node (node (lf 101715094462601) (lf 141300197728441) (lf 62129856929895) (lf 101715094462601)) (node (lf 29140078370853) (lf 1053955576194228418) (lf 2072701) (lf 29140078370853)) (node (lf 11879686309) (lf 53332287348809) (lf 3309873) (lf 11879686309)) (node (lf 136902151184537) (lf 436900846807679008) (lf 1523770) (lf 136902151184537))))) (node (node (node (node (lf 1597587) (lf 105016045559963) (lf 1153045214430625952) (lf 138550948364346)) (node (lf 119309428007061) (lf 13356277955) (lf 69826438324327) (lf 119309428007061)) (node (lf 99517413531813) (lf 7315529805) (lf 141304224653533) (lf 99517413531813)) (node (lf 1433647) (lf 66526426865737) (lf 3342661) (lf 1433647))) (node (node (lf 1433759) (lf 106115557187757) (lf 66528037642343) (lf 123159530176596)) (node (lf 102815008776339) (lf 56630687899719) (lf 131407411994799) (lf 102815008776339)) (node (lf 100616656707747) (lf 6375989319) (lf 141304358969585) (lf 100616656707747)) (node (lf 62126769446957) (lf 9150593986187708924056) (lf 3219847) (lf 62126769446957))) (node (node (lf 29139004497941) (lf 69823350956087) (lf 1117024664621465768) (lf 131956428636256)) (node (lf 14832345237) (lf 1646665) (lf 141303419314353) (lf 14832345237)) (node (lf 8560118009301034123428) (lf 132506252353743) (lf 3260675) (lf 8560118009301034123428)) (node (lf 34638307581975) (lf 105181121531399715726917660) (lf 138549740404776) (lf 34638307581975))) (node (node (lf 118208171532435) (lf 140200551833759) (lf 13429788191944845393964) (lf 139653681234026)) (node (lf 1008894837821505688) (lf 1663051) (lf 1040509) (lf 1008894837821505688)) (node (lf 1417261) (lf 1761367) (lf 3277077) (lf 1417261)) (node (lf 66524816023607) (lf 53332690001951) (lf 1490998) (lf 66524816023607)))) (node (node (node (lf 110512261243017) (lf 104466222637210) (lf 60480119693382) (lf 1572928)) (node (lf 7969822186296669536392) (lf 1613893) (lf 110621361574202983892762670) (lf 7969822186296669536392)) (node (lf 98967590600869) (lf 14027432139) (lf 2089087) (lf 98967590600869)) (node (lf 7449468967) (lf 119311441764553) (lf 3342663) (lf 7449468967))) (node (node (lf 1204243) (lf 103916399665309) (lf 66527500754985) (lf 131955623329876)) (node (lf 837756402579759250) (lf 12027736546106405347394) (lf 140203773452463) (lf 837756402579759250)) (node (lf 100617059360931) (lf 14027448519) (lf 141304358904001) (lf 100617059360931)) (node (lf 106114751766697) (lf 14765744330) (lf 123155503644696) (lf 106114751766697))) (node (node (lf 117108257235091) (lf 106115691405487) (lf 495455339819909162) (lf 1917034)) (node (lf 4228128799) (lf 128106595147973) (lf 2040021) (lf 4228128799)) (node (lf 102816082665643) (lf 132506252353737) (lf 3178765) (lf 102816082665643)) (node (lf 101717107859607) (lf 123709890977949) (lf 116560312827956) (lf 101717107859607))) (node (node (lf 963857191877664914) (lf 35738356260897) (lf 139104127639757) (lf 963857191877664914)) (node (lf 11208532131) (lf 120410282221763) (lf 1040491) (lf 11208532131)) (node (lf 7315267629) (lf 48384350666774) (lf 3195163) (lf 7315267629)) (node (lf 66524816023605) (lf 105785658228184424664121374) (lf 136351656640566) (lf 66524816023605)))) (node (node (node (lf 630829) (lf 1548349) (lf 131407277777095) (lf 138551351017536)) (node (lf 10404224882845128286226) (lf 117111478853827) (lf 132507192090799) (lf 10404224882845128286226)) (node (lf 30239724216359) (lf 14027432133) (lf 17181958382) (lf 30239724216359)) (node (lf 12819226795) (lf 136903762043081) (lf 3342687) (lf 12819226795))) (node (node (lf 14295127719955) (lf 139101174472877) (lf 132506789404873) (lf 1753174)) (node (lf 6241394717) (lf 127008023060679) (lf 508967238281003088) (lf 6241394717)) (node (lf 819750800968704162) (lf 16040714439) (lf 141303956250817) (lf 819750800968704162)) (node (lf 1080969475564880044) (lf 14698496154) (lf 98967321215016) (lf 1080969475564880044))) (node (node (lf 47832447000599) (lf 140200686117039) (lf 130857723322570) (lf 2080894)) (node (lf 12819095707) (lf 114912455598217) (lf 1745077) (lf 12819095707)) (node (lf 129205167038635) (lf 50583441154116) (lf 3326221) (lf 129205167038635)) (node (lf 855785096552431766) (lf 139103053766861) (lf 131953475846196) (lf 855785096552431766))) (node (node (lf 3246879176145877778452) (lf 292768064398032928) (lf 1135039063399415980) (lf 3246879176145877778452)) (node (lf 1351717) (lf 129206509461699) (lf 876603) (lf 1351717)) (node (lf 11611234469) (lf 1777753) (lf 3162407) (lf 11611234469)) (node (lf 106115288719529) (lf 53332689952801) (lf 116560715481146) (lf 106115288719529)))) (node (node (node (lf 1679533) (lf 35738221977645) (lf 127558852591782) (lf 131954818023496)) (node (lf 120407194837147) (lf 116561924391109) (lf 140203907735759) (lf 120407194837147)) (node (lf 56628540137507) (lf 8707854109071898132676) (lf 141304359002361) (lf 56628540137507)) (node (lf 16040583343) (lf 123709622493337) (lf 3342703) (lf 16040583343))) (node (node (lf 84672462880915) (lf 1564735) (lf 136905372803273) (lf 138552827412566)) (node (lf 10805813403) (lf 127008023109831) (lf 132507192107241) (lf 10805813403)) (node (lf 3837174995301750308872) (lf 62128917192781) (lf 3187075) (lf 3837174995301750308872)) (node (lf 32989107363876) (lf 51133398294557) (lf 117659019165736) (lf 32989107363876))) (node (node (lf 10256777031044749778962) (lf 140200551866551) (lf 130857655943338) (lf 138553901154406)) (node (lf 53330676293661) (lf 8560226109437932765320) (lf 17249018073) (lf 53330676293661)) (node (lf 129205167022243) (lf 14832804037) (lf 3260687) (lf 129205167022243)) (node (lf 31339772813337) (lf 53332690034767) (lf 109963377180726) (lf 31339772813337))) (node (node (lf 119307280507017) (lf 9445602264933595545776) (lf 62129856929839) (lf 119307280507017)) (node (lf 1315075283132653602) (lf 1679437) (lf 68726725247036) (lf 1315075283132653602)) (node (lf 12684992677) (lf 66526963769431) (lf 3277117) (lf 12684992677)) (node (lf 9150449853405433594024) (lf 436899747296051232) (lf 126456320278586) (lf 9150449853405433594024))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c431e83790c91 0xe0c1bd86348c63 0x18941bf86268c93 0x1942318c6310c92) (w 0x1926329864d084e 0x19be0f081e70b99 0x19bc2ee81ef0b91 0x18ac213862e8bbb)) (q (w 0x19c62ad80248cdf 0x942a085a70ab5 0x47c09086738006 0x19de17a828c8ceb) (w 0x8233cc2f9075d 0x153a237c47108de 0xbec22e467b8b46 0x14f629e80028cfb))) (q (q (w 0x154233fc47d0821 0x156c2a1c0190a86 0x156e17980208aa3 0x117c0c183150041) (w 0x8cc010431588b2 0x8d42374681846a 0x1a161eb80208d07 0x72a343c11b0391)) (q (w 0x2b41d8468980ae 0x1a36131851c8d17 0x1a3e02d80590ce9 0x127c348c5210a2d) (w 0x98c130802c8d27 0x1a5e055802c8d2b 0x2a34cc6950a39 0xb234dc2fb02be)))) (q (q (q (w 0x126c016469d833e 0x1a7e0af845e8937 0x12bc350c3370059 0x1a7619b869c8d47) (w 0x107a2c6c5a10b19 0xcac20746a5856e 0x82353c2ab06d6 0x12840164237846e)) (q (w 0x1aae1e483b08d53 0xeda356c38d06e5 0x8ac10746af85f2 0x15be2d3856e8d63) (w 0xb22b6c5a30ad9 0xadc20d46b38336 0x1ade25685168d6b 0x158a35cc0ad0429))) (q (q (w 0x103a2a5c0250a96 0x1aee2138563854e 0xb224dc49d0935 0xad420d449d895a) (w 0x1af612a851a856b 0xa72342c3d90d09 0x7dc0e946bf8636 0x8de11c823683ef)) (q (w 0x8e614483110539 0x12342b085950b39 0x1240e0448d804a 0x1b06153836a8b3b) (w 0xd6229ec53f0a79 0x153c00c453f8092 0x7bc10c81be8a9f 0x5c40b582788d87))))) (q (q (q (q (w 0x6433d85768d8b 0x15462a880248aef 0x169c2a0467b81be 0x37402380768a83) (w 0x15c12081ca808f 0x121e243841081bb 0xeda363c341096d 0xf4c1d746c985fa)) (q (w 0x1b361ee83f88d97 0xdb2367c1a90971 0xd041fc46d180ae 0x1b5608d84108da7) (w 0xe261a0838907f1 0x115a36bc47d081d 0x2b436446d98966 0x149435e46c9800e))) (q (q (w 0x15762ae80248d7b 0x1b6e0e5868f0391 0x145a369c37d0da5 0x145a36ec5210932) (w 0x147c28b46df8946 0x24c01c80708a3f 0x166c2b440398122 0x246012805d0abe)) (q (w 0x147428b82530a75 0x1b8614482fc8127 0x146a2acc5a30ab1 0xb2371c02d04ce) (w 0x99401646e584ae 0x1ba612c802c8dcf 0x98428c46eb8a36 0xb241fc46ed8942)))) (q (q (q (w 0x9040e442cb8596 0x10a423084b68ddf 0x8ea378c34108fa 0x74a11dc01d003e) (w 0x76213dc27d04f6 0x168c2c4427d8266 0x11d400f84768b13 0x834061831488eb)) (q (w 0x2fc07340c3842a 0x57c10640e781a2 0x11de0ae820c862b 0x62e0c581890391) (w 0x2a2a0c5410005 0x168e10780a7814e 0x63e0c8818f0391 0x920c8c40d0391))) (q (q (w 0x55c10645598ab2 0x11ac23680208de7 0x1bde0ab80208deb 0x1be624b84950059) (w 0x1a2237dc4530769 0xafc21141df83be 0xf6c00f823c8d13 0x7b413a46fd8192)) (q (w 0x41c0b146ff81c2 0xc4437047018206 0x1aee23e86ba8dc3 0xa023c1ed008d) (w 0x151c00145458a8a 0xe2a480028a8f 0x622a4c5550031 0x155c00c45538aa6)))))) (q (q (q (q (q (w 0x15562af80248033 0x13ea012c5610049 0x169c2b244fb8b4a 0x157e2d385908aaf) (w 0x153227dc5a709f5 0x16842a2454d8b42 0x151e2cd85468a8b 0x15522a4c59b0a91)) (q (w 0x165401245558b36 0x15862c1856a804b 0x62001c5830005 0x93435840198b06) (w 0x115c0bd845e8acb 0x9040f182728ad7 0x115c2b5847883c7 0x1186230864e8b07))) (q (q (w 0x19422c8c4350ca5 0x13a4300446188c2 0x1bd422b459589da 0x57c37a84588b37) (w 0x169609884228b43 0x169e0cc819d01e9 0x1ac619f833b0aa1 0x16e2381c15f0185)) (q (w 0x17222dcc5b703c2 0x16e62dc81e903e2 0x7c62de81f10b99 0x7c40fa81ef0b6d) (w 0x15ce2a4857283e3 0x161a2dbc4cd0ca9 0x1952001c2950006 0xd0430e45bd89a6)))) (q (q (q (w 0x46c24345c98cc2 0x16262c48584890f 0x75207ec0fd037d 0x6a413945cd80ca) (w 0x1c1e03283728e0b 0x642cc47098722 0x14fe1c2853e8b33 0x14fa385c4cd0ca5)) (q (w 0x1c2c32a470d8776 0xf141e085428e17 0x1c4626986288e1f 0x1162389c4f30cad) (w 0x1141ad471582aa 0xa4614883568e2f 0x151438cc04506b1 0x19c42a7870f0522))) (q (q (w 0x1c6e1c185590aba 0x1bfa38ec2bf0059 0xf941b646ff8432 0x153c14885408e3f) (w 0xdaa390c5590ce2 0xd41b643298652 0x1c8e2678652806b 0x87610e80e104e9)) (q (w 0x2a392c28b0015 0xec02947278146 0x4bc0e940538182 0x1ca617d800a825f) (w 0x1cae25284a70059 0xcf619e8463096d 0x334071833f0ae5 0x2a066c3fb07f2))))) (q (q (q (q (w 0xb3c14d40e3857a 0x141c1d742cf850e 0x1204326457388ae 0xc402f472d8ca2) (w 0xcfc18584b68063 0x25604a83b680bf 0x1cbe14483110535 0x106a08ac1150821)) (q (w 0xef41ab47318896 0x7b42ce43bd8526 0x1cce1bd836c8b3b 0xdba021c0430381) (w 0x6340e642a38546 0x35403647358396 0x1ce6256851c8e6f 0xedc06483130041))) (q (q (w 0x97c106473b8762 0x1cd412285588e7b 0x10d425d473f8396 0x5e410a44358352) (w 0xaac3394179841e 0xde436846738552 0x94c295851a8e83 0x1d1615386d68e87)) (q (w 0x7220f1c1a903c5 0x57422c4747848e 0x1d2e1a083fe8e93 0xffa369c3dd0da5) (w 0xdca1ffc4bb04e2 0x2e41ac474d8732 0x2cc1ac40b9817a 0x2de05c8275016e)))) (q (q (q (w 0x2e6181830506ad 0x9ca05ec5230a2d 0xd6205ac277016a 0x115410a430586f6) (w 0xdb23a7c0ab076e 0x15242bf475180b6 0x15fe19984228a93 0x139629b843f09c9)) (q (w 0x774122805b0395 0x57413082148a6f 0x9ae0cf826a8ea7 0x9d23aac15d0429) (w 0x6aa3abc22101be 0x70413c80bb0e96 0xda00ac0150442 0x5ac1394037808a))) (q (q (w 0x2ee10f81bf008b 0x3f2110c2610419 0x62413940fd843e 0x48e2bb81228313) (w 0x6222bbc0ed037d 0x130428d4189831a 0x12a428e418d8a3a 0x1d2e1ee836c8983)) (q (w 0x1da3acc5210a35 0x354037407781c2 0x129e25387488eb7 0xc9e1b7832706d9) (w 0x144a27fc22309fd 0x6fa3a4c3ed0496 0xe84045475d83c2 0x1d86141836a8ebf))))))) (q (q (q (q (q (q (w 0xfea3b1c1a70aa1 0x7223b2c0df078a 0xde43b2476783ba 0x181c37785f08ecb) (w 0x95c28c47698c2e 0x1db629284af0ed7 0x10023b7c2590a35 0xb7a1a7c34f073a)) (q (w 0x12ac28e42df8022 0x152c2cf477184c2 0x8b411780208b3f 0x1dce118820c845f) (w 0x9e23bac0ad0425 0xbec1d747778352 0xc9419584b68ef3 0xca61958328864b))) (q (q (w 0xcae2a5859707dd 0xb0a1f7c1a30ec5 0xde438f45978516 0x5b60b681aa8e3f) (w 0x123a0d5c25503ed 0x149413441f78b3e 0x167e0af8458891f 0x4222a4c5490449)) (q (w 0xdfc3a540f181e2 0x1d8e12f81d28213 0x1d6a33dc0db0cf5 0xad4016475b807a) (w 0x1cde01e8736856b 0x108a2cbc3330b2d 0x10a43a2477b8946 0x3f60f580fc8853)))) (q (q (q (w 0x1b520f5c50f0e25 0x674016442f885e 0x1b9e13386e6833b 0xdc43a2c0d90d39) (w 0x146c1ca83730a2e 0xacc1b843958a52 0x1dfe0cf84b08efb 0x145a28cc4ab0a31)) (q (w 0x99428c47818952 0x30e0ae80c28f07 0x12602481ed00ed 0xebc062831b07b5) (w 0xd4a03bc239076e 0xf6a187c32d061e 0xedc1d780c50632 0x564106430f861e))) (q (q (w 0x1a823c2c00b04c2 0x1bc432784570ee2 0x193432186510c36 0x1e1401646a18b6e) (w 0xc7435082b30562 0x31437e83db015e 0xedc1d780d5007a 0x14ac26784cd09a2)) (q (w 0x1b9c09746a186e6 0x4be016800b00da 0xb2378c4eb0c81 0x147422c80d9032e) (w 0x1e1e37885b68f0b 0x1d1628d87450a2d 0x8343c4c03d015d 0x7c189823d0762))))) (q (q (q (q (w 0x12ac0cc82fd003a 0x13b42fe423d805a 0x12c422a82150f17 0x145411e802701aa) (w 0xccc29585b709a2 0x1d143c386a10516 0x8f6266837106e6 0xc4c295c01b07b5)) (q (w 0x140a383b1021a 0x134409780110e6e 0x138426e84cf099a 0xa2c19983730e8a) (w 0x1e1417e401186e2 0x3d4087801f0302 0x44030800f0016 0x1b9c01681970326))) (q (q (w 0x8f428e80d90d66 0xccc2cb828b05ca 0x1e1c03b830f0d42 0xdc41b9874509ba) (w 0x4626784cd09a2 0xedc1d780c5015d 0x43e06c8268821b 0xbf2097c3790d99)) (q (w 0x13442e941478626 0x64e06c803e8303 0x145a11ec2590dc9 0x18404642e5893e) (w 0x294109430f809e 0x1a8606b83b089c3 0x1e22366c35d0761 0x12bc28e46e581aa)))) (q (q (q (w 0x1e1e03481d88f0b 0xec2352c43d0d49 0xbcc01083cf013e 0x2417b81628f13) (w 0x46c218841285ef 0x10c60cb81608237 0x1e3612081e70db5 0x117422b819902c1)) (q (w 0x1e3e123851282c3 0x14721bec37d0d81 0x1e46130820d0332 0xebc3c9c0c50dc9) (w 0x1e5619a83b706ea 0xdc41ba839900d9 0x1e6623784588f2f 0x1732021c1ed0085))) (q (q (w 0xf4401041ed83f2 0x294010479b87aa 0x83410781570f3b 0x1160b880448f3f) (w 0x5c611482270041 0xb20adc15b0059 0x8cc3794229893e 0xebc052855a8de7)) (q (w 0x13140c2455b8762 0xdec1b744c7898e 0x1e8612f851c86df 0xb23d1c53b0a2d) (w 0x6da3d2c4ad095e 0x5260a5814902fa 0x1a220bec4a10451 0x4ce099802d095a)))))) (q (q (q (q (q (w 0xdd20b0c2fb02c1 0x69409f406980d2 0x126c2114045808a 0x6960ce841e827f) (w 0x6de12d825d0059 0x1ac3d24229857e 0xb415c83748937 0x1e9e133802c8f4b)) (q (w 0x1ea635b86e70a35 0x1e940e8c1d10845 0x1454099871d0016 0xdd2099c26504ce) (w 0x147424d827d01c6 0x10643c340e38266 0x1c72099c0690a3a 0x1a4099826504ce))) (q (q (w 0x1a407187a880d3 0x38e133851c80d3 0x1472099c1f50e09 0xdfc1b541f58946) (w 0x1224208441987ba 0x8bc27041198232 0x84179859a8937 0x1c1611a80208a2b)) (q (w 0x193a3c3c4d30539 0x50c0c247a589d2 0x39404781ff028a 0x29420180710042) (w 0x135c1b182db0416 0xa6c1d8839d06e2 0xbac199832d0472 0x24002853b075e)))) (q (q (q (w 0x23e129825f0052 0xebc0a1c3350a2d 0x81c1d8408f811e 0xbac3c3408f811e) (w 0xf0c3214145875e 0xf0e11c83ae85b7 0x240a2808f099e 0x5161f28642811f)) (q (w 0x1e1e32a84e70cad 0x1e1a0a2c1450c6d 0x23e04783c309a6 0x199e27384e90ccd) (w 0x18fc33284290cbd 0x187415386388f53 0x188c3d4866a8f57 0x179c2dc86868cd7))) (q (q (w 0x135c32686530b86 0x10022dcc25f047e 0x11042dc47a98a5a 0xebc175829b086e) (w 0x13bc33245b98012 0x134c333c6570cce 0xf0c2dc83af05f2 0x139c32a45b9811e)) (q (w 0xa6c18883ae8f5b 0x23c00485b9087e 0x7405783b4811f 0x8e40028009053a) (w 0x18a22dcc08f0052 0x9543d142db85b6 0x1ec63c586548f5f 0x134c2cac5950ca9))))) (q (q (q (q (w 0x16e404786790f67 0x30606080ae811f 0x17f22dcc7130bf9 0x65c22c41eb83d6) (w 0x13bc3274713833e 0xb23dac65709df 0x118432a47b784c6 0x1eee0d4860e8f73)) (q (w 0x1c4c04786e1075d 0x23e04786a1005a 0xb5616a8317053d 0x3023dec3830c85) (w 0x2b4005403b8076 0xf601e806e8183 0x1efe2e981e10bcd 0x2a1e1c7b30785))) (q (q (w 0xec405683af0512 0x9a2047c3c3011e 0xe6c39b43c38056 0x171a1cdc37506e2) (w 0x19942f8865f090e 0x1996389808e890f 0x1a841d782f90059 0x2a047c665011e)) (q (w 0x35c05746658d16 0x1c3e0c3b7018a 0x1f161bd83568f87 0x23c35f82390f85) (w 0x1f1e1ab86288f87 0x1b841db47c98c62 0x2a3e5c02901ae 0xd7c3e147cd807e)))) (q (q (q (w 0x1a1c2e347c3811e 0x2a3e7c5f10cbe 0x67c28b47d181ea 0x1f561e780208fa7) (w 0x1f0600382fb0f81 0x1b3a302c4ed0c09 0x36401647d788fa 0x117417c84b28fb3)) (q (w 0x1f6e389815708b2 0x23c1af86bf011d 0xdc434e85168fbb 0xb424f83388fbf) (w 0x199a3f0c26104c6 0x1f841db820b0cfa 0x1f74144828705aa 0x1f843da47e38f86))) (q (q (w 0xb543ee82870512 0x55c22e47e18f86 0x1f8c34287e10fcb 0x1f7414487c3011e) (w 0x1f841af808e8fc3 0x18dc3e286528fc3 0xa3c1b887e38c52 0xa7c16c82870772)) (q (w 0x1f9e3ee808f0636 0x98401684ad0671 0x1f261b887c88fd3 0xa2422e820b076d) (w 0x11143f486668fd7 0xf241e9829706aa 0x23c18d87e10fce 0x1fac3e582870512)))))))) (q (q (q (q (q (q (q (w 0x42a143c7c30fba 0x81c010818509a2 0x6e41db80c50416 0x1ed4004826104a6) (w 0xc6c14f843f0886 0x1fac1448287011e 0x23c1af87c30fba 0x176437f85b4811f)) (q (w 0x42e303864b0c2e 0x179c143c2410c1d 0xc6c1d742978bfa 0x1f3a14dc72f0536) (w 0x17c430b81e90482 0x7a6303866d0b8e 0x8e21aac3d30d7d 0xd561aa83af09a6))) (q (q (w 0x171e01087150015 0x2a35fc0a30761 0x35405481d901e6 0x27c05485c68f87) (w 0x11623e5c3b10b8f 0xcd4370415b82b6 0x1f7628e83af0f9f 0x74c0ec81f90079)) (q (w 0x116201ec02d0256 0x180a095c4ab02a2 0x12cc2e3415189da 0x40407a47e1804e) (w 0x1fa60ad800a8fcf 0x1fae010812b0059 0x16a23f6c12b0041 0x11720f9c1e103e6)))) (q (q (q (w 0x1ec22d4c4570332 0x904304435586aa 0xb42d2800a8fdf 0x1fce27b864e8fe3) (w 0x17823ddc7bb0b85 0x7ec07347ef8fde 0x1faa073c27f0502 0xa9c08d41fb8e4e)) (q (w 0x2260ff80888237 0x17a42f586bb0bc5 0x1fb213fc5df0bda 0x182a140c02d0146) (w 0xa9e2df863b0eee 0x5be25d816f096d 0x177e22c819d0fa1 0x178e33c87e10761))) (q (q (w 0x7622f4c0d506e9 0x146a3bbc1d300f2 0x13b432a47d18a52 0x6e60dc81848fc3) (w 0x1b662d486790db1 0x12ca13fc27f0bdd 0x1452259c4570b52 0x57c10a45a98926)) (q (w 0x83411986668bdf 0x19941aa47eb82a6 0xb405582148ccb 0xec4188879c8fdb) (w 0x23c3ee4311875e 0x23c3f583108f3b 0xc463ce83550cca 0x2ac345817f0bbd))))) (q (q (q (q (w 0xbe40ab820d02ae 0x23c1d783b10ab6 0x11720bfc31106aa 0x1bb2104c3b50412) (w 0x1b542e143118a4e 0x53c10643558bce 0xa1e14385fc876b 0x5fe0bf8289075d)) (q (w 0x5c4108428986be 0x177e1a086228423 0xa7a311c31b053d 0x10ec14f443f887e) (w 0x22600980888877 0xa7c16c82cf06e1 0x1f8c0bf831b0512 0x5fc14483b9051e))) (q (q (w 0x843f286668ccb 0xc6c11c8077079e 0x121a3cec28902fe 0x138c32b81d70f16) (w 0x34425981390812 0x1b940578029004e 0x109403b83b7079e 0xb6416a8239011e)) (q (w 0x10fc14e8009000e 0xc6c14f86650886 0x4e63ce828902fe 0x199409c87d100ed) (w 0x1f22047c289011e 0xb6416783b9051e 0xc6c04783cd053e 0x23a09cc28902fe)))) (q (q (q (w 0xeda047c139099a 0x10ea09cc02d0156 0x19940bf831b06be 0x65c0b1408f811e) (w 0xc4c117820f0426 0x7c295417f876e 0x8e617a802c83af 0x115a144c2f50015)) (q (w 0x30a147c2f9092a 0x165c1ba40c3892e 0x30e38980c2853b 0x11da14fc3cb0fa9) (w 0x1cec10742cf8e26 0xc4c1ed42d582f2 0xedc3cd829f0192 0x2b43458179041e))) (q (q (w 0x294177802085b3 0xa3217ac3b1075e 0x5fc34542b18562 0xcdc259417f815a) (w 0xa3617d828d08ae 0xec2144c289075d 0x114c109435f8f36 0xf3e06283b68797)) (q (w 0x10261ba82d106e5 0x198432285c9096d 0xd3e1e4834e8877 0x10fe06880bf01c9) (w 0x3c2221c22b0a19 0xbcc18f40f182ee 0x114e147802c82ef 0xb223bc6850ab5)))))) (q (q (q (q (q (w 0x30c109848781ae 0x1dd40058315051e 0x11dc0ab82330cfa 0x19f4005449588d2) (w 0x1e7c37987048967 0xbcc1a5831e89c7 0x13cc24a85fc8a57 0x116224ac4ef0f5a)) (q (w 0xf4418f45c982ae 0x11ac179834b0532 0xc7e0b8879e8533 0x156a158c2fb0561) (w 0x944016434b8f36 0x5e41af446b849e 0x612322c02d0156 0x8b40d88157020e))) (q (q (w 0x199614f855a820f 0x4e224dc49b0041 0x30e17d828f0186 0x64e16c81930059) (w 0x2a422947058016 0x1e7617d856a88a7 0x1eb608081550309 0x125e016849702b5)) (q (w 0x125a0b0c00902c1 0x11b40834497851e 0xebc2cb8370820f 0x8640f782728f93) (w 0x2940cb820e8fab 0x41426347dd89c2 0x39c107415382a6 0x195a073c22b049e)))) (q (q (q (w 0x13b42da424f892a 0x7840e544958b56 0x642c983c683c3 0xf1e2b5834a8033) (w 0x138a0bbc34902ed 0x1a1423883d70fb6 0x29437d84e08693 0x164e179868089c7)) (q (w 0xc141fd80b30199 0x1382059c3e50e3e 0x55c3ba40cd82be 0x16d6167802c89c3) (w 0x19e42da46fb846e 0x1bea146c28d0bc6 0x19e411b879f04a2 0x1a0c27145b585e6))) (q (q (w 0xa32271c46f07b2 0xf3404781770d02 0x5de27985fd09c6 0x13ba146c4e303d5) (w 0x164c104417782ee 0x17f427183490a1a 0x7aa104c53909e6 0x18dc158800b09c2)) (q (w 0x1eb41c1808f0166 0x8dc0b38471035e 0xf4c1eb86850c52 0x1ce13680730772) (w 0x8241d785b503d5 0x5dc321820900e6 0x11143c386510ca6 0x1e1c146824f088e))))) (q (q (q (q (w 0xf4c29f862880e7 0x2ce2d885d30772 0x2cc0f585b50db1 0x190c03984d50412) (w 0x93c3c3844502ee 0x11c42ad81ea835f 0x1cc26a80b3035e 0x11143c381770c86)) (q (w 0x12ca039c4ef049e 0x195a059c15709c2 0x14b428b407380e6 0x16a20bbc0730926) (w 0x30c38241af83ae 0x32406687dd051e 0x30e0d780c5018e 0x18fc2fc821d0c15))) (q (q (w 0x30c3d840c58c6a 0x30e26a817700e6 0x8411787150165 0x1cc24984490a56) (w 0x115a059c0c3011e 0x336249802105e6 0x1cc06681070165 0x57c34587288167)) (q (w 0x7400d849b08ae 0x30c03984930166 0x2c22983b08167 0x1c5422b812b05f6) (w 0x30c03985a90926 0x10c40c68072819b 0x1f2c24b41078036 0x58400e80c3020e)))) (q (q (q (w 0x116405980cd0036 0x145a059c0730926 0x1cc24980b3098a 0x30e24985168167) (w 0x135c05940cd898a 0x1cc24985c88167 0x2cc29084d8820f 0x1cc249851700e6)) (q (w 0x2cc083834a8167 0x41e39380ae8167 0x148432a80b30f15 0x2ce03980c300e6) (w 0x2ce05980cd00e5 0x33613087030015 0x1cc29080b30b29 0xdc43a283728257))) (q (q (w 0x17f20b0c3770c62 0x8e417e41778fe6 0x135411d83af0d42 0x63425f84a10a1a) (w 0x183a0d7c2e50a2e 0x6142e980f70d86 0xbf400481650a16 0x1a1401680d7076e)) (q (w 0x145c0c684a107ae 0x1a1426a847305ca 0x6c42fe8165835e 0x1ec405981af0d0a) (w 0x826039812b0892 0x87632686c10c6d 0xb940c684a10fb1 0x1c6a11bc5170812))))))) (q (q (q (q (q (q (w 0x32c3538119022a 0x17dc2dd85cb016e 0x17cc2fd85f9005a 0x5940f885ff0c02) (w 0x11ec25084c3047e 0x10940b08517031a 0x13540b3844109a6 0x8dc05981af0d0a)) (q (w 0x4ac3d886930412 0xf340d740cb80e6 0x1cc09587b10196 0x13a432a40cb8166) (w 0x2cc29081158c9e 0x87430d411980e6 0xb9435485168257 0x32c0c6826302c3))) (q (q (w 0x18fa065c0730232 0x58208cc63306f6 0x94c0c6416184b2 0x32c32784f70bfa) (w 0xa3a059c0730166 0x2cc32940cb8dea 0x59629080c28167 0xf1a0a9c22d02a5)) (q (w 0xf3c33c41af85f2 0xeda065c2f90196 0xb6400541f18626 0x12843b5420984c6) (w 0x8b601d8364843b 0x40407a81410f59 0x8de12b851c8283 0x15aa11dc7af0a39)))) (q (q (q (w 0x56c0fd424f85f2 0x9b619b879483f7 0xa3614f8789075d 0x1802147c5310edd) (w 0x180c2fa85f90d76 0x9c258429f8bfe 0x7bc30742b18052 0x56c08343498ba6)) (q (w 0x19e435082f30502 0x14042b983b10ef2 0x1cc28b851d0a06 0x149428b41078f62) (w 0x115404a82048503 0x68407b8185029a 0x183c3ea82190d86 0x146c11f85d30bfa))) (q (q (w 0x1a1428185090a16 0x2563d884d500e6 0x2a401081410015 0x141428d40a9813e) (w 0x115401686a10152 0x1de41d782f308a2 0x12a43d880950762 0x25603981070956)) (q (w 0x12ac04a85250dd5 0x1ec403981070952 0x1472039c0b3088e 0xa41e1409584ca) (w 0x1ce03981768153 0x16aa083c77f0a35 0x17dc2e585f30092 0x13dc33041418bf6))))) (q (q (q (q (w 0x1ce0398652830b 0xeda0d0c5250a35 0x1dfa1a5c3af0f26 0x1a4c01643c384da) (w 0x145c1e1851a878f 0xf3e254823c8787 0x145a204c0ef0015 0x11e21e7c51b079e)) (q (w 0x1bfc2d84431863a 0x112626687b08883 0x1e2c385407380e6 0x36414e83b688a7) (w 0xa761cb802d01ae 0x147206ec1e501b9 0x8642ce40a98152 0x66184801883cb))) (q (q (w 0x146c17284a10539 0x1b9c3ac43978a2e 0x48420844738d26 0x122c28944898912) (w 0x120c338448b8492 0x12140c48410892f 0x121408e84108313 0x12ce06d83fa823b)) (q (w 0xf1418244bf87ce 0xfdc25e44c38096 0x5ae0b581730d8a 0x138625d83f704ed) (w 0x14f2271c05f0529 0x150c2a78671023a 0xbde01582f68a17 0x1c7210ec52f0439)))) (q (q (q (w 0xe441874135826a 0x14ae3e08778861f 0x33229fc38d06e1 0x7bc3ab40cd8956) (w 0x4be1dd812e8ab7 0x42024c3850091 0x35c3e14011872a 0xe5626a85d2870b)) (q (w 0x64a073c1ad01cd 0x37c00a4193815a 0x6b62168562802b 0xd622b5c04b06b1) (w 0x1ac2025c04b078a 0xe8c27243c581fa 0x95c28c41fd83fa 0x183c2ce85b08747))) (q (q (w 0x1466347867e89cb 0x58629781610a35 0xc442c9c7b70a35 0xb9629382e50a4e) (w 0x58a188c4db08a6 0x64c34d82fd0012 0x75c1ed8213018e 0xec41db83130dfa)) (q (w 0x1c2a063c0270156 0x64e32b84db09ce 0x82c22d43118622 0xedc0eb84310627) (w 0x130417c84a9075e 0x33417d845e89cf 0x4e2066c4ab02ba 0x17bc013820905f6)))))) (q (q (q (q (q (w 0x2b43a942098156 0x82401680cd819a 0x1676273845f8d2a 0xb6c2ce846109fd) (w 0xc4426d84530c1e 0xc46131820885b7 0xb6c32a4461805a 0x12e216dc5d30f0e)) (q (w 0x133416d45a98346 0x144c13884ba85b7 0x98c28d427187fa 0x16ae154840e87fb) (w 0xd061a083ef0975 0x16d612181a304ed 0xb22ddc17902c5 0x3342e4c4c10412))) (q (q (w 0xb6e26882da8b97 0x1f5a2f1c2f50015 0x183c2e1864f0856 0x16740c945ef8c9a) (w 0x167626d8453099a 0x16762ce84cd0ccd 0x16722f9c2530a35 0xb6c26d84530e86)) (q (w 0x14543a786f88b3b 0x93418f801d003e 0x7e16d84db08a6 0x1d042d881fd0255) (w 0xde42f3865707ca 0x190c16d859d003e 0x114c17287b50c52 0x3c200fc59d09b6)))) (q (q (q (w 0x7c31b40f18e02 0x4ae0ca814a803f 0xec20a5c737076d 0x119a0a3c3b7028e) (w 0x15d407f41958b32 0x16bc0f285d081ff 0x7962fd86270c1a 0xb8c170831706a5)) (q (w 0xdcc2cb814a83fb 0xe6c1db414b86e2 0xa406342db866a 0x98c10482b0818f) (w 0xa72104c0290d1a 0x98412f869d05b6 0x82426f85170a36 0x146a008c4cd0022))) (q (q (w 0x31c29383970fbe 0x1d0c26684d10022 0x4600f81930892 0x7e3dc85ef0ca1) (w 0x1a2c0ac814f0bc5 0x179c08d85c2818f 0x46e31b861b0c9a 0x1dd20a7c42b0d9d)) (q (w 0xee427f415982f6 0xcd43dc83af0c1e 0x1f443a186950952 0x4429485170892) (w 0x64c2db8181099a 0x460c9844905ca 0x5ee19a83330835 0x60620f819d0835))))) (q (q (q (q (w 0x107409880f30fd9 0x4c60d287f081e7 0xac0148239075d 0x8260bd83ae834b) (w 0x19da14ec3150015 0x1c940c042b18576 0xb6e1d783b10156 0xb416ac0ab05a9)) (q (w 0x1acc34e841c85cb 0x7c436441818302 0xbe4252869e83e3 0x58c0648774862b) (w 0x1a2a064c1d707b6 0x11620f8c0ad03e2 0x51a18bc15708da 0x16c218fc02d0156))) (q (q (w 0x77e31b85e703be 0x852082c1050935 0xdac31d43538b76 0xd4e013835286f3) (w 0x1a521cbc6850df9 0x1f4400885290d6e 0xaec20d439b8326 0x1e1401642bb895a)) (q (w 0x4400582bb0302 0xc5408a441f8326 0x440c984ad0a3e 0x1e1218ac41f005a) (w 0x147c064441f84c2 0xedc25682f905d6 0x14056868b005a 0x3260088193083e)))) (q (q (q (w 0xc5401684dd0d6d 0x64c008841f0192 0x12bc07940c98736 0x1692079c02d0d2a) (w 0x2401682c1095e 0x2ac1318352862b 0xe6e13182d486a7 0x432064c1930192)) (q (w 0x12a434a442b85f6 0x11b637f85d888cf 0x4ae016819d0255 0x73224dc4a9035d) (w 0x12b405441cd8cea 0x4e615d813889a3 0xbf40a3801d0dc9 0xe24321434b8696))) (q (q (w 0x164a1c4c6530c36 0x24c256841f0a76 0x107c17244db899e 0x94c2678093095a) (w 0x5ec01642e589b6 0xec426dc3af0156 0xb9620f82e507a6 0x107c1e484db0d55)) (q (w 0x97c256864489b7 0xb9226fc41f0f42 0x60c0ac42e589b6 0x108409b81b10996) (w 0x2b41db832d0666 0x2240ef41598016 0xd8426b85d30252 0x5640028071083a))))))))) (q (q (q (q (q (q (q (q (w 0x8fc1ea879b01d2 0xb415d8209005a 0x1474296852f04c6 0x137c17284990a2e) (w 0x4e2038c4cf083e 0x22620f829b0e5e 0x107c158839b0059 0x12b418a800a8273)) (q (w 0x1a2c05584d30126 0xc7a0acc4cf0762 0x5641e98093095a 0x4e6267841f0272) (w 0xc5409484ad0afd 0x1a2c05582390016 0x4e41e486ab075e 0x1c4267844b083e))) (q (q (w 0x1cbc36584748273 0x4e60388139011e 0x4fc0108409098d 0x8e4016833305d6) (w 0x1a2c05282070416 0xb20acc3af0762 0xe40ef41838562 0xd7401cc5d303fe)) (q (w 0x137c21c801309ae 0x5641ea80e9047e 0x145c2968253099e 0x107c038818d04c6) (w 0x7d2038c1390932 0x128c06681af0f6e 0x16f2038c0710273 0x1bbc30641598f16)))) (q (q (q (w 0x134c29d418d8bca 0x12bc3c2851704ae 0x1b1c32141af899e 0x6c63dc86510c36) (w 0x9a4096857f0059 0xec41d7851d01ae 0xaee03887b28563 0xb9628b82570a75)) (q (w 0x60218fc4af0f0a 0xebc0bd83b101ae 0x14742688180865b 0xd86219861a86bb) (w 0x19e41d881af090d 0x1ba429d439b83ea 0x1e6c1e9824f063e 0x128c28b81f5099e))) (q (q (w 0x55409b424f8736 0x35c133845906be 0x1acc0cd8439098a 0x32c160877b0836) (w 0x7d428b852b049e 0x1c615d84a300e2 0x35c16086b30ef5 0x1aac33c877903ea)) (q (w 0x1c615d80710792 0x134c01684ad0125 0xec4267841f0156 0xe4439b8374826f) (w 0xec0168365057e 0x147415880d704aa 0x17a4016403b8762 0x6bc01d84ad082e))))) (q (q (q (q (w 0xebc1d8872f026e 0xee267844b00e2 0xb9c0a6844f0875 0x2ac29d83b70422) (w 0x12b401683fd04c6 0xf44212809308f6 0xec1e9831f0f72 0xec1e98595099e)) (q (w 0x1a8c34c834a8077 0x14fc06a82bf057a 0x82209bc6ad0d56 0x1a34049802d07a6) (w 0x3ca0a6c41f099e 0x3ce1d882db0156 0x12b40c186a30261 0x98c05581788263))) (q (q (w 0x3cc3cd813102f3 0x2240a684ad03e2 0x1c409b803b083e 0x1cdc366403b82b2) (w 0xafc1ba83710722 0x107c26f868d005a 0x165401d80710932 0x1a34016403b89a6)) (q (w 0xe3406c822c8113 0x93c1e486ad0d56 0x7d409c852b0536 0x7ea079c03b00e2) (w 0xcb417980d7098a 0x14ac25183af0762 0x185a098c0cb03ea 0x1e2c325860708da)))) (q (q (q (w 0x10e40ff830f092a 0x132c26b826701a6 0x1c4c0ba800b005a 0x1bd41a884590e2a) (w 0x4c41ea879b07a2 0x14ac11f84a3099e 0x14b40b281f50272 0x1b7c079852f0196)) (q (w 0x19aa01dc0710076 0x145a038c29f09da 0x133c269853b020e 0x1472079c02b0076) (w 0x4c6250810784c2 0x3ce07984d30b2a 0x1474324847b0361 0x95c10e803b099e))) (q (q (w 0x1cf2079c0f309a6 0xcd4049413784f6 0xebc1d880ab005a 0x4e626984cf01e6) (w 0xec09c84d300e1 0xcd4269823a8273 0xe4406a802d0e6e 0x133c09c87c906ea)) (q (w 0xec1d785970762 0x13a43d5413981e6 0x10b430d414d8826 0x16f4326814d035f) (w 0x46c08080f50222 0xb417582890042 0x5f43d0851d0416 0x2ac052868b0076)))))) (q (q (q (q (q (w 0x4e41d780f30762 0x146a079c4d30b2a 0x1e842ca41018a5e 0xe4406a873702fa) (w 0x134c07987c906ea 0xebc1d885970272 0x13a421d40f38076 0x195208dc6490f72)) (q (w 0x1c8c3d280f307a6 0x1e41cf836481e7 0x74c01e81d90402 0x97c19a87cf033a) (w 0x13a42de40798f42 0xf2439783648273 0x120c15181cc829b 0x16cc0d680570086))) (q (q (w 0x10429b814d073e 0x18441c082230382 0x18e430e86610baa 0xec13f81390cb2) (w 0x2ac03c85dd0b7a 0x3cc1e486ab075e 0xe7c21f4043899e 0x1aac1e487a9080e)) (q (w 0x1bb411c41398a5a 0x4e41a6834705fa 0x2ac1e483af0a5a 0x135c02141398d56) (w 0x134c2ca80f30272 0x186c0d686368087 0x13a433641398c9a 0x133c021814d8cc6)))) (q (q (q (w 0x14c42f9404389a6 0x134c01d807102fb 0x145a038c0f30086 0x96408041ad8a62) (w 0x8740d6849f005a 0x1c6079804300e2 0x18f421481610cd1 0x1c431086630cba)) (q (w 0x14fc01d84cf0086 0x3cc1e483af0b2e 0x5d4265403b8076 0x134c3d1404388b6) (w 0xec416185e880e3 0x134c23040f38ef2 0xec080c0cd0936 0x27c37a85c68077))) (q (q (w 0x1de41d783b105e6 0x134c01d87b082eb 0x1c611b80708077 0x6b62ea84e90bb1) (w 0x77a0d8c44705bd 0x7362e985e7050e 0x74e184830307f1 0x17c20efc41f0059)) (q (w 0x17aa0fdc5d90eba 0x7ec27485d50eba 0xbd400585a701ee 0x1ddc10b853b044e) (w 0x12c43bf87910a36 0xec1d0836503be 0xcd40ce87cf0d16 0x133c2698093075e))))) (q (q (q (q (w 0x6fa0fdc3b10156 0x7cc00585a701ee 0x14ec0b881ad05de 0x1e4428d81d9042e) (w 0x1d6c0ef84b10efe 0x7ec0298365071e 0x24c19a87cf033a 0xec434580ab09a6)) (q (w 0x77e01d84cf075e 0x194c0ef83d30229 0x31c11041df899e 0x7ce13083b4818f) (w 0x77e0ac84d703bd 0x7ee199828b028d 0xccc201808305b9 0x7040d640838686))) (q (q (w 0x17740168791042e 0x1e63848078835b 0x5f403c81ad0299 0x10426784d30156) (w 0x1aac26b80530106 0xf241ce83af06ca 0x134c3d8803b03be 0x3c0bd801e80f3)) (q (w 0xb8c29880bf01ca 0xd0c19984010806 0x1e4370808f0052 0x1aac26983af08ea) (w 0xec0ef83c9073a 0x11e417d87e8803f 0x7600e801b0b06 0x1a5a038c4ab00e1)))) (q (q (q (w 0x133c00f80710cf2 0x2ba038c1590762 0x147203cc027019a 0xf4c26784ab05ca) (w 0x126c2304083803e 0xbe4086408f803e 0x23c3d840af8052 0x1c603883d30106)) (q (w 0x9c255801d00f1 0x7543c581e8803b 0xb84007808500f3 0x7d43568073058a) (w 0xc4414780d701aa 0xe741b28053005a 0x19e43bc801d099e 0x1aac01d84d30792))) (q (q (w 0x732029c01f00e2 0x1e2039c7e7024e 0xd8c3af80730402 0x101435682d70a62) (w 0x3540aa81f50806 0xa3400586a101a2 0xe74029802d0622 0x19e43bc801d099e)) (q (w 0x1aac01d84d30792 0x7626b801f00e2 0x134c00e868b0f61 0x7fa00ec0710792) (w 0x3e046875f001e 0x7200fc4370165 0x452029c1590262 0x1814336407189a6))))))) (q (q (q (q (q (q (w 0x1e60d984c880e7 0x17c4041c4ed0bb5 0x5d401640858396 0x19e4029801d0926) (w 0xbe4021408d80e2 0xf5437a802d068a 0x14c04684930f36 0x133c01d801d003e)) (q (w 0x13c007404380e2 0x15c041400f8742 0x42c0428495018a 0x99c08785dd001e) (w 0x3e28e823f01a6 0x3c1c7806706e5 0x404021800b00e6 0x14c267803b09a6))) (q (q (w 0xf5437a87150f3a 0x1e6c00e80710926 0x36428e400f811a 0x2c2e38051007e) (w 0xec14c800f0086 0xf5437a87150f3a 0x1e6c00e80710926 0x14bc03c400f811a)) (q (w 0xf543cd86f5001e 0xec267801f011a 0x3e00e80710926 0x74007852d069d) (w 0xb2c1bc400f8076 0x1f1c32183890c3e 0x7642f3401d8c62 0xaa402a868f0222)))) (q (q (q (w 0xdac399867f0556 0x193c31486370c9a 0x1c5a00fc2610ca2 0x14dc2c2867309c6) (w 0xaac0ee873f023e 0x3c314403b8552 0x10e0c685fa807f 0x1462027c1a70245)) (q (w 0x1462ff85db0d4e 0x134157876106b5 0x19c42ae85570b1a 0x16402d86d106d6) (w 0x13a431f405386da 0x1c627b85fe80cf 0x13dc2ff82a900a1 0x198427b860280a3))) (q (q (w 0x16c339836a80e7 0x7240e5811f00b2 0x18242f087ef03ce 0x16c27d867080f3) (w 0x176c1b5836d0556 0x179a041c5ff0bf2 0x21615582a90f1a 0xa046c5250745)) (q (w 0xa2c0864003823a 0x1e6428386be811f 0xa843bd8176817f 0x3c1b3863106d6) (w 0x3163c2819b083e 0x1e003808f0845 0x494022870f0e41 0x15e42a6800d0392))))) (q (q (q (q (w 0x2dc01286710aba 0x179c0f3805900ae 0xa8421282c706de 0x108c0c080eb062a) (w 0x102c0c380270016 0x12bc0cd8265047e 0x1b0a006c02b06ce 0xd64390804d01da)) (q (w 0x15542b380170782 0x9cc0b48204802f 0x5c2a740458436 0x17f40e4804501ba) (w 0x15542ac85710132 0xf8c1f381e7016e 0x3401785e7002f 0x99411f81870752))) (q (q (w 0x31432983e307ce 0x1c01f86310c86 0x1e140cd8027083e 0x183c0078367095e) (w 0x1a3c1b640078eda 0x1a12006c2a90556 0x1e32017c0c703e6 0xd9c00f404d8b56)) (q (w 0xda401d85d2803f 0x103c32186510bce 0xee32684110ac6 0x1f422381fd0271) (w 0x854037803d0102 0xa8401d876303b2 0x1ae400f864d081e 0x11ec0ce81990ee6)))) (q (q (q (w 0x9c0158649020e 0x1c0078631030e 0xfc13080cd06ce 0xee19e8340803f) (w 0x15e21a84650d61 0x1f141f9816f0e1d 0x152c338858709c6 0x8c4017406f87ce)) (q (w 0x7e00f865280fb 0x7c047c4f70bf9 0x21404140c58c9e 0x25422684fd06d6) (w 0x18c400384530956 0x143c0c3800f06ce 0x400b40838752 0x61f182410f1a))) (q (q (w 0x193404185fd0bce 0x31425580950c86 0x1c01f801f08a6 0x61c00783670c62) (w 0x1284348401f8752 0x179c0e386da8107 0x1bc1b686bd0f7e 0x1aec33f85ab0c1e)) (q (w 0x1a9c321864f08fa 0x9840d040858c9a 0x18c43248084812b 0x25430a861306ce) (w 0x3c0c380cd00fa 0x1c041801f007e 0x31627b85fa810b 0x183c1b686bd00a1)))))) (q (q (q (q (q (w 0x1aec36b85ab00de 0x31403886a708fa 0x682028c453030e 0x146028861104ae) (w 0x7c028808d0c1d 0xfc04280830c92 0x3c1b38631000e 0x180c0468184800f)) (q (w 0x20c00f80070c26 0xf9c3a84007810a 0x197c2748658803f 0x1c066811480a3) (w 0x21400387b0810b 0xec2bd8014800f 0x186412282a50ab2 0x17843cb842f0396))) (q (q (w 0xddc0f78187004e 0x11f420782a106e2 0xbfc0278278802b 0x384023813b0aee) (w 0x16b410082170d02 0x71403287630e7a 0xdc402a8377002a 0x103c20882a106ea)) (q (w 0x11f40f8819d0332 0x18bc337851d03de 0x18ac31685cf0c12 0x9c01586270c4a) (w 0x9840668007030e 0x1f420f8083012a 0x107c3264015801e 0x13e0038636808f)))) (q (q (q (w 0x1fc040812b06a9 0xdc43cb806d088a 0x192420782a106ea 0x3340f8841f004e) (w 0x98428e847b0056 0x13e0238083009e 0x37c06d8057029d 0x18ec01e82a70b7e)) (q (w 0x9c01586390c16 0x1242d8403d830e 0x19402bc60f0ba6 0x76c02a8643007a) (w 0x8543b181d9042e 0x11ec0ce8199005e 0x54023804f0f42 0xac03e80950106))) (q (q (w 0x9840668007004e 0xbe0338638802b 0xa843cb811b0ca9 0xb6420f8427081e) (w 0xbc28e802708f6 0x98400380cd008e 0x14ec09b8651002a 0x147428d819d0332)) (q (w 0x5413080270056 0x1c250851c800f 0x560bb800784c2 0xbe013842b0015) (w 0x145c0cb80bf0e25 0x56a01ec4ab0a3a 0x145c013802b0a02 0xf4017402b8956))))) (q (q (q (q (w 0x1ec400380150056 0x1ef43144007800e 0x1e0038652802b 0x99412b84dd06b9) (w 0x9c25787850a2e 0x3c00380110192 0x461b08652800f 0x147400382d50939)) (q (w 0xae2c885c2804f 0x188c0c1402f8ca2 0xeba01ec00f034a 0x108c19980478a06) (w 0x145c01e800b0252 0x98c056802d007b 0x11fc1498550809f 0x183c30d80b707ce))) (q (q (w 0x177400e86370c9e 0xbf432186530642 0xf5c11c87c702ce 0xec41db83b90d0a) (w 0x18a42258631009e 0x1b74013823f04c6 0x1b74328800f000e 0x1d9c2e9401d89aa)) (q (w 0x108408885e70c1e 0x8fc02783b703f6 0xf640bd83b2809f 0x4c01c4067814a) (w 0x19c07483a5009e 0x9c11f8263005a 0x135400e800f000e 0x156c00f803a8027)))) (q (q (q (w 0x193c30d85d30642 0x18c4321802d0c6e 0x9c11f82630c1e 0x3c00985e7000e) (w 0x1b7432886530022 0x98c003849d09aa 0x10f415a4013804e 0x44c38d401d800e)) (q (w 0x14dc23f80fd0392 0x170c2e98321016e 0x18dc2f3864f0c1e 0x18a42ee8643005a) (w 0x3c3188007047e 0x9c1318013003a 0x12f423282248073 0x14c01283f70b02))) (q (q (w 0x11fc09980b504ee 0x1eec190801f03ce 0x193c321860f0b86 0x6ec01686370bce) (w 0x102c27e86310072 0x8fc31482c70406 0x74015800f000e 0x194c01382630026)) (q (w 0x1ac201cc6dd0ca2 0x10d43b38537022e 0x170c2e9855b01fa 0x194c2f386430c1e) (w 0x7401c823f0c6e 0xee01382630026 0x4cc23184650a91 0x170c0f380b70d9e)))))))) (q (q (q (q (q (q (q (w 0x194c2f3864f0c1e 0x18c4015803b0376 0x8fc314820309fa 0x98c009801d001e) (w 0x1b743288039004e 0x9c1318007093a 0x5e434283b08027 0x1e84256802d0156)) (q (w 0x17f2009c0070026 0x4c0bb401d8482 0x9e1f1836a8027 0x156429e8059064d) (w 0x146c35b86e88057 0x4e00380130a4a 0xfba01cc4b10111 0xee25c84b70172))) (q (q (w 0xe625a80070071 0x1b5c090806f0019 0x179c23e867f0b56 0xc84321864d0d76) (w 0x18c400786290072 0x4c3248013001e 0x119425c400d896a 0x3431b4039834e)) (q (w 0x8c1f18078801b 0x1784337847d009a 0x189c31585f70c12 0x1bc3994023896a) (w 0x19fc35d81210d1e 0x13e23e86a70b56 0x1c402784f70bb5 0x109c0384053818a)))) (q (q (q (w 0x3431b802300a6 0x36009800f0c62 0x193a011c2ab004d 0x1a4c34a400d801a) (w 0x13dc2fb40278eb2 0x14e007862f004e 0x19e29083fd078d 0x1a44328406f8cb6)) (q (w 0x26c01b407188f6 0x13542eb40378986 0x1a3c33a856f006e 0x1e610183a90ce2) (w 0x1e43ac823f0db5 0x7c03884110b56 0x192200fc4890046 0x14c321801f004e))) (q (q (w 0x34037800f0c62 0x177200fc0070026 0x17b200fc01f09aa 0x34003801f00ce) (w 0x194c3278637011e 0x12fc1dc83ae801b 0x153c2b68036803f 0x130c01d84630a16)) (q (w 0x174c21380390b56 0x76402a803f003e 0x80c1d4867f0222 0x109c2588321066a) (w 0x1354321864d08f6 0x1c12f84b50f42 0x3c3188013001a 0x7e31b860f0c9e))))) (q (q (q (q (w 0x12c4013c0e30059 0x7e00f8176806f 0xde0038473006d 0x7c01b86930ca1) (w 0x363298013001a 0x179a00fc5250be5 0x193c0628629009e 0x192400f84530c9a)) (q (w 0x4c00686bd096a 0x4e31b800f0c62 0x1cc28d8259078d 0x34292801f0026) (w 0x1cd2006c115000e 0x153c2a2802b00b2 0x104402840138aa6 0x141c189402b8c92))) (q (q (w 0xb417c83af076e 0x1c346851d0a2e 0x1a543a7802c806f 0x3400380370952) (w 0xdc2e5800c806f 0xee003802c8073 0x24a01cc6950071 0x3401c84a90196)) (q (w 0x97c2e44037806e 0x15c404c80448073 0x72c02c85470026 0x1034000836a8027) (w 0x740e4804d0242 0x190c2fe81e70046 0x7632480018c9a 0x340fa81650c52)))) (q (q (q (w 0xea40078631006e 0x8e2f382810c1e 0xc141ad821b0031 0x22c2e0804103c6) (w 0xb0416882d3087a 0x37408885af0846 0x79c2fd86470086 0x17141fb84ba8033)) (q (w 0x62c08b818f04ee 0xb041b5843d002e 0x44402c84230542 0x642fe86ef0396) (w 0x59427e83a9084a 0x5e0f380b70502 0x107400cc1110391 0xa0430781e7002e))) (q (q (w 0x8fc00786310bce 0x9a4069810f0a56 0x8c1408007006e 0x7200bc00d007e) (w 0x18c401b800d02ca 0xa0430783a9001e 0x5e01f80170bce 0xea42f380010c1d)) (q (w 0x3c3188037007e 0x59400b84a30c92 0x8f40d04001801a 0x1c01340018002) (w 0xe14237845c802f 0x140c3bc401d813e 0x7600e83b68047 0x75401081f90371)))))) (q (q (q (q (q (w 0x35404f84e501ee 0x174c1d882190d86 0x59426a85030a0a 0x114435e860f0a36) (w 0x17f400e82f308aa 0x5c28d80230076 0x1c000803f006e 0x400387a7001a)) (q (w 0x1bfc2d640018c6e 0x5e31386090b9e 0x12a417c85730a2d 0x19540068001003b) (w 0x601b85fd09da 0x2bc1db80a30b35 0x194a006c2f90952 0x15c32140018002))) (q (q (w 0xd4c00481468047 0x26003802d0156 0x1dd433e87b70539 0x11dc23881570466) (w 0x260048176804f 0x10ec25b84e90bbd 0x19443dc80110c86 0x1b7c28186a0806f)) (q (w 0x1c004802d03ea 0xb428180f28077 0x24000851b000e 0xa5c220403f8076) (w 0x17f40f285d30c1e 0x116031874c8087 0x114021c4d50085 0x1c013802d007e)))) (q (q (q (w 0x2400780010342 0x44420a864c807f 0x1ac1ba82a103b2 0x1c0168649007e) (w 0x11ec004803b02ca 0x10a01fc0010a3a 0x1141338259001e 0xec06c83750586)) (q (w 0x24013803f0a56 0x9e0008007005a 0xb401383110f61 0x1cc2004c009000e) (w 0xa40308399007a 0xdc41ba84ad0d26 0x140c3454027857e 0x1c268802700da))) (q (q (w 0xdd435b85250052 0x7440008009057e 0x1ce415f84ad06ea 0x170a013c0090002) (w 0x44403f80810292 0x10441ba83710daa 0x147423d83370c9a 0x1924222801f000e)) (q (w 0x240008693004e 0x193436b8650803f 0xee34982a10c9e 0xdd402a81e10729) (w 0x179c00f823f0076 0x434980270c92 0xe643be401f8012 0x7e0048001003e))))) (q (q (q (q (w 0xee00783a70295 0x1a2c1db85030285 0xacc1ba87970e6e 0xa4000801f0076) (w 0x147200fc0270012 0x7c13683c3091e 0x43498029000e 0x11a00fc0270012)) (q (w 0x97c3d0851b066a 0x5a01dc01f0012 0xddc26a81410046 0xdd41b8805500ca) (w 0x147411f80470666 0x1af401d826d0786 0x43498027003e 0x2400e800f0012))) (q (q (w 0x7613680a8802f 0x58c0bf83970ee9 0x3c005868b03ae 0x81c39d401f800e) (w 0x20403d81530386 0x3bc036841b09b2 0x24c00f8005027e 0x60c129837506e2)) (q (w 0x1ce415f84ad0d6e 0x1dc0048029000e 0x8e0078001002e 0x44432681af0825) (w 0x6d426c810301ea 0x7c1ed831d0996 0x2cc0eb80a50416 0x24c1d783b704a6)))) (q (q (q (w 0xccc15c832f0a3a 0x1c15082b3066e 0x3c00b80090002 0x3c408240238046) (w 0xda013c22f0386 0xc6419c847b093e 0x1ec01382eb075e 0x1403687970102)) (q (w 0x1c26c8677003e 0x5c03b80090052 0x8c1b88375001e 0x1e5c01b40058002) (w 0x147416c847b093e 0x4011800504a6 0x1600b80090052 0x82c00586f50cf9))) (q (q (w 0x139c34f80a5015a 0x12a417c86af0982 0x5c004800f000a 0xac08881aa800b) (w 0xc6c3d0847b0362 0x29403283db074e 0xebc1db837506e2 0xcd419b83310a76)) (q (w 0x1e8428d8739093e 0x1c002803904be 0x3c00b80090002 0x1400b8594800b) (w 0x75c2188456800f 0x3c00382f90cf2 0x145c00e852f002e 0x4004800504da))))))) (q (q (q (q (q (q (w 0x8ec0068594800f 0x241368007002e 0x632980050002 0x3242fe87e1099a) (w 0x1952000c00f0002 0x1e94002c0010a46 0x263e9851a800f 0x67c28d4007800e)) (q (w 0x1a82006c001017a 0x428d8017879a 0x2f419a83ae803b 0x1c0168001079a) (w 0x1e940028655003a 0x76147802c800f 0x148c22f878b0009 0x1f1200fc0070002))) (q (q (w 0x16ac009830b061a 0xdac1958329064a 0x47c02d80590ce6 0x2dc3b481cb0242) (w 0x181c213824103ce 0x18fc08c86170c66 0x143c3c585f10cbe 0x1e74060401387e2)) (q (w 0x434f8665076e 0x7c2fe82f90952 0x1600284ed000e 0x146c01680170001) (w 0x5e22f800d801a 0xdd41db83930b2d 0x1e0c371401f86e6 0x36406b801e8047)))) (q (q (q (w 0x428d8009005a 0x7e00686548013 0x8c00983a30039 0x1b7c00b800d0012) (w 0x141d4800f0002 0x1400f4001800e 0x5c06181508013 0x1c00280010012)) (q (w 0x194c00380050f02 0x406484488003 0x4b43524001801e 0x1e12385e6800b) (w 0x84c10680d704d5 0x3600086408013 0x3e00d81570f31 0xfea009c1d306ad))) (q (q (w 0xadc1d3401786fe 0x1d5200dc37506e6 0x1294344401d84b6 0x116419a845c803f) (w 0x9e27a864e8047 0xdaa014c38306b1 0x16c399402b86f6 0xe61dd84b2806f)) (q (w 0xef2005c0a10015 0xb341ab403b870e 0x4443a3403d8592 0x16dc00086f0807f) (w 0x11624284968087 0xf743a58075002d 0x6dc10640178716 0xf8401c40098012))))) (q (q (q (q (w 0xcec1ef83f88073 0xa542c482ae808f 0x2e0058020809b 0x64a027c1910a25) (w 0xbc401040438086 0x57c0ab80a7013a 0xa61dd802880a3 0x1f32029c4850b51)) (q (w 0x11421a4057839e 0x1661fb8278808b 0xce01980b1012d 0x9e202dc4f10cad) (w 0x722030c273019e 0x150a031c1210486 0x12ec25c8173060e 0x1ae122867080cf))) (q (q (w 0xb417682f70015 0x2e0ae815700a2 0x4d200cc019003d 0x9f40438057014e) (w 0xaf411485cd03b2 0x7e032870706ea 0x18406f86b10089 0x6a4213818904f2)) (q (w 0x16d410f8550808b 0x1461f781dd04f2 0x1e1a02bc4670a35 0x13ac32a40018002) (w 0x194a000c0010c82 0x59400040618086 0x1be021864880db 0x42038c0430a71)))) (q (q (q (w 0x10c00d40118086 0xbe021802e8037 0x2a021c3b30c81 0xbcc320400b82be) (w 0x1d617d864080e7 0x190203bc2f90c81 0xf5c3204079879a 0x1f6055864080f7)) (q (w 0x190203fc0a50c81 0xf643204081875a 0x21606086408107 0x1902043c3b10c81) (w 0xc1c25d4089875e 0x4742a5408b8972 0xab42c5858f0a82 0x13d418082e8811b))) (q (q (w 0x158402e80350756 0xabc2c5858f0abe 0x15402440358646 0x14cc221401b8036) (w 0x17603e820e8093 0x21a047c07d010d 0x1e40444093810a 0x25e03f8042812b)) (q (w 0x22204cc0730111 0x1fc043408980ee 0x27e03b84568137 0x28629a80790a19) (w 0xc5c051c0730041 0x28c22b40a588ae 0x27e252809e8147 0x11ac01681710b45)))))) (q (q (q (q (w 0x115c03b807500e6 0xb2053c4a70b3e 0x129c252846b00ba 0x84202ec22b014e) (w 0x55c3f2846b0102 0x115a011c0230103 0x168404240a780ea 0x1aa054c07f014e)) (q (w 0x13e42fe406b8486 0x2a403e86f88157 0x10e039804300fb 0xfe4023833f0cf5) (w 0x11407f40a987f6 0x28a022c5410a7a 0xfb401b40a388de 0x23e047802c806f))) (q (q (w 0x1a0423780090b3d 0x1d4005807f010a 0x254043808900e6 0x13cc2fe84f100f2) (w 0x19c0df40098f6a 0x195a033c21f0017 0x5b413a40098012 0x1ad4037407384ee)) (q (w 0xefc2b54075884a 0x21e0048642810b 0x1fc04b83cb0a19 0x13c40518083046a) (w 0x11ec27985fd001e 0x1ed400480710cae 0x179c0a2878e80e3 0x138204ac0090cae)))) (q (w 0xf1413840ad87de 0x764096802f0b86 0x174c399876500aa 0x144c26a823f0492) (w 0x25431b81450e92 0x21c38883830ca2 0x256004865700e2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,252),(1,2292169807873454201476234265092114),(2,1040449724912951465),(3,100064081485887),(4,139654957113536),(5,7971266781933282204969798373605404),(6,2089050),(7,1139541563380555949),(8,13422698601),(9,3579091739248066994253),(10,123159530381401),(11,36573585126074031523700757),(12,71032915266509241326174263),(13,38386002170418959373672580907931181081),(14,1058448729051619482),(15,1040449723973427353),(17,4787230565080937023368633322389594),(18,222656339492894),(19,1917019),(20,544988887333380116),(21,544987237797503046),(23,16107503721),(24,10256777031044749778965),(25,1270046982769172501),(26,76334048856046549592154293301153027468536356370841623),(27,4686017978111598452767),(28,3579078226249960136735),(29,544985588395778121),(30,414377900398682183),(31,752170961121771575),(33,72846488553451071154380890),(34,1349348909256728967138474920585872441619005458),(35,4169401060405856108623),(36,9335137998564367016123),(37,436897548071247901),(38,30830486434561701509111874),(39,38387195225421062261375031),(40,2292105426830756174363578931068956),(41,4169450606599632068655),(43,1153061708380332219),(44,29319956371856070273335344),(45,2080859),(46,76473266012301005187145818),(47,4169459613798484254789),(48,120),(49,463906499505610799),(51,65300617477597448007580029013671125020),(52,140203236450487),(53,1765453939245310007),(54,17114734827),(55,16108011625),(56,1144053409680719983),(57,752701396206816400304110895136),(58,1080994766882676841),(59,129206509461594),(60,139103322218586),(61,139103053652058),(62,8892393622245230207066),(63,102814874558554),(64,4787230565081010859887823536103514),(65,139103053258842),(66,409875950307024925),(67,139654956843104),(68,129207381909594),(69,508967238012346416),(70,18777455066102359354416790106022330386),(71,990905180269953114),(72,23576045938027306682605586),(73,990898583200088154),(74,628950013370541409499192696897),(75,990902981246558298),(76,129207381893210),(77,120958829699162),(79,1062978720179544154),(80,9335115474517104230490),(81,9335124487212507562074),(82,72846562344939210748952666),(83,1071986469458436186),(84,2292152473993411493408666953302060),(85,1523803),(86,1260141845240356994588336848915121838110261276),(93,292768064398073901),(115,77380587516749996168175785),(126,35737685041193),(132,544988887333396502),(151,436899197473169488),(176,17114734785),(181,279805884528902150487884013605),(183,508967238012370989),(199,61026653888559),(202,4575283480918569091100),(245,1523839),(246,968378385771602073),(251,38085258972482823352860702),(312,2576145827361938038853908814233665),(328,414379549934592067),(359,1062978717293699247),(404,61028801634383),(420,105565196853305),(426,819747498540990567),(446,463924094242054217),(485,8744815148463807750298),(487,140754603040961),(503,34155032438498081972142108),(511,2292184663456931934276724996972607),(524,544988887333396550),(567,139104127639708),(569,140204713058487),(581,572013783833649199),(582,33854018603831621241389086),(631,1917055),(672,216058464321554),(680,2878034374362090684444),(682,220457316237342),(690,1139516821147672730),(719,1071986469458370723),(732,2080954),(824,215509513912350),(832,139101912670395),(835,463904850238169129),(838,140203705983135),(850,1040449724912836774),(856,34155733437280435375947804),(873,4169401060405856100425),(889,1139539911093215405),(891,1058458075168858268),(902,436899197338689561),(903,1769967986112372780),(904,2072660),(908,414379549934395411),(909,20106541040451789477260398259482116124),(917,131407411994782),(918,131956831412335),(944,423386749323485251),(952,140203504656559),(967,572017632124346423),(986,2081002),(989,105564391481393),(990,123153423212629),(998,873787398487720084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2176902,get4 s2176902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2176902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xe0c2e9804b0159 0xd5a056c3eb07d2 0x2b41e080af80be 0xe0c2f382470f1e) (w 0x7c00d85b0815b 0x174c27985fd015a 0x1a9401f85e68037 0x6c008802f000a)) (q (w 0x1c404a84d50692 0x2432b84d30e22 0x26a002c651010e 0x3e00780a30106) (w 0x1cb4002c0050c1d 0x87c02c401b8cae 0x7e2a883ef02de 0xfe1e0833f07fd))) (q (q (w 0x19c400f870f015d 0x14c0458194803f 0x144405d801f0346 0xe0c02583e907d6) (w 0x1ac41f78066803f 0x92c01f833b0ce2 0x7c28982710916 0xe0c32685d30096)) (q (w 0x190c00d86510c52 0x134c27e84d50692 0x1ed422680090cae 0x16307800500de) (w 0x18200dc3cb012d 0x1ec04c4005800a 0x63c027848c803f 0xdc289802b0652)))) (q (q (q (w 0xf04009402b87ca 0x20c03d86f68027 0x20c04940378426 0x1244053859f014a) (w 0x7ac3da800508d2 0xfd40188358807f 0x15a42be807301c2 0xfa41f58555004a)) (q (w 0xd641dc8092804b 0x29c2cf87cd0082 0x154012851308f6 0xac34381cb00c6) (w 0x11a403e844d096a 0x19342f387b5000a 0xfc26a83490e22 0x183c00380090c86))) (q (q (w 0x1c42003c65703d6 0x1e00480070f7a 0x8403b8083012d 0x84c12e8157005a) (w 0x2600e8681041e 0x1f4004807b0085 0x1ed400385b908d2 0x195c2788061000a)) (q (w 0x1d8401e8034800b 0x1064084812f002e 0xeec1ab835907ba 0x26013800c800f) (w 0x15c28b4017800a 0x3400b80ab0a46 0x1dc4016401d800a 0x66251868d0032))))) (q (q (q (q (w 0x42012c18f03ed 0x4c026401180ea 0xf7420c86d30ec2 0x9e1dd804706ae) (w 0x144035826f0015 0x9402f801907de 0x44287844d0816 0x17f402380270c6e)) (q (w 0x1b401c85e70ca2 0x174c04284a30816 0x190c1dd835709f2 0xd24314860f001a) (w 0x150414283aa8017 0x87c0df80fb02d6 0xf7404684128023 0x2a4148803b023e))) (q (q (w 0xcc00885510e36 0x1554338857109f2 0x11c031871906ae 0x19341dd80290072) (w 0x183c32185e70ca2 0x2c0378629010a 0x1b41a485d3001a 0x142698017002a)) (q (w 0x18da005c4d5003a 0x190c01c800700d2 0x3420587110c1e 0x2c0e2801d000a) (w 0x4c0018090800f 0xf74084837d0ec2 0xe1dd804706ae 0xa0c07c81bd0089)))) (q (q (q (w 0x44407e8413027a 0x7b40ec85c30f76 0x97c001863700ca 0x194403784f90bfa) (w 0xe4014864d038a 0x16c41dd83570e32 0x11cc00686430e1a 0x1c388800b0ba6)) (q (w 0x1400e84d50692 0x7426980150c1e 0x274237400380c2 0x8ac128850d041e) (w 0x1fc00d40058006 0x1e411580a108de 0x1ed400184f103d6 0x1cac00740078cae))) (q (q (w 0xc02e8501000a 0x8404f80808017 0x2c041807b0a12 0x55c011400b8006) (w 0x20c03d846f0042 0x1dc016400f8006 0x11bc0738005012e 0x1600780030a02)) (q (w 0x141678089011d 0xc11584f1001e 0x1627785b9000e 0x2c326848106a9) (w 0x1944002802f09e2 0x82002c5b909de 0x1594379807f003e 0x142788003049a)))))) (q (q (w 0x1632b84ef03d6 0x240018525079d 0x5840014005800a 0x1ed2003c00500b6) (w 0x122004c007001a 0xc115807d006e 0x3400485b908d2 0x8005000e)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h50 h58 h59 h61 h64 h111 h114 h122 h123 h125 h188
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1427,(R Z2482 u111 111),Z4085⟩,⟨Z563,Z1637,Z2811,Z563⟩,⟨Z872,(R u6 Z1909 6),(R u122 Z3195 122),Z872⟩,⟨(R u70 Z1102 70),Z2231,Z3603,(R u70 Z1102 70)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1493,(R Z2645 u123 123),Z4110⟩,⟨Z612,Z1746,Z2841,Z612⟩,⟨Z916,Z1958,Z3292,Z916⟩,⟨Z1163,Z2264,Z3854,Z1163⟩⟩,⟨⟨Z421,Z1535,Z2692,(R (R Z4133 u50 50) u114 114)⟩,⟨(R u70 Z664 70),(R Z1794 u67 67),Z2890,(R u70 Z664 70)⟩,⟨Z984,Z2028,Z3319,Z984⟩,⟨(R (R (R Z1292 u25 25) u58 58) u154 154),Z2340,Z4040,(R (R (R Z1292 u25 25) u58 58) u154 154)⟩⟩,⟨⟨Z504,Z1575,Z2755,Z4158⟩,⟨Z758,Z1849,(R u122 Z3091 122),Z758⟩,⟨(R Z1051 u69 69),(R u122 Z2162 122),Z3388,(R Z1051 u69 69)⟩,⟨Z1379,Z2386,Z4066,Z1379⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1462,(R Z2486 u111 111),Z4091⟩,⟨Z574,(R u65 Z1673 65),Z2819,Z574⟩,⟨(R (R Z894 u66 66) u114 114),(R u6 Z1923 6),(R u122 Z3201 122),(R (R Z894 u66 66) u114 114)⟩,⟨(R u7 Z1116 7),Z2240,Z3642,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 Z312 71),Z1510,Z2653,(R (R Z4116 u50 50) u114 114)⟩,⟨Z619,Z1760,Z2846,Z619⟩,⟨Z928,(R u7 Z1977 7),Z3296,Z928⟩,⟨Z1181,Z2276,Z4017,Z1181⟩⟩,⟨⟨Z437,Z1543,(R Z2697 u114 114),Z4144⟩,⟨(R u70 Z679 70),Z1800,Z2907,(R u70 Z679 70)⟩,⟨Z1001,Z2048,Z3327,Z1001⟩,⟨(R (R (R Z1344 u25 25) u59 59) u155 155),Z2356,Z4048,(R (R (R Z1344 u25 25) u59 59) u155 155)⟩⟩,⟨⟨Z516,Z1581,Z2781,Z4162⟩,⟨(R Z789 u72 72),(R Z1875 u5 5),(R u61 (R u57 Z3110 57) 61),(R Z789 u72 72)⟩,⟨(R u6 Z1060 6),Z2188,Z3427,(R u6 Z1060 6)⟩,⟨Z1384,Z2390,Z4071,Z1384⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z1478 u125 125),(R (R (R Z2616 u49 49) u59 59) u179 179),Z4097⟩,⟨Z578,Z1698,Z2833,Z578⟩,⟨Z898,(R u70 Z1938 70),(R u61 Z3227 61),Z898⟩,⟨(R u7 Z1130 7),Z2253,Z3663,(R u7 Z1130 7)⟩⟩,⟨⟨(R u1 Z370 1),Z1514,Z2657,Z4120⟩,⟨(R u6 Z638 6),Z1774,Z2855,(R u6 Z638 6)⟩,⟨Z937,(R u71 Z1994 71),Z3300,Z937⟩,⟨Z1202,(R (R (R Z2325 u105 105) u111 111) u125 125),(R (R Z4025 u50 50) u114 114),Z1202⟩⟩,⟨⟨Z457,Z1563,Z2729,(R (R Z4149 u50 50) u114 114)⟩,⟨(R u71 Z714 71),Z1833,(R u122 (R u121 Z2976 121) 122),(R u71 Z714 71)⟩,⟨Z1034,(R Z2059 u72 72),Z3373,Z1034⟩,⟨Z1365,Z2360,Z4055,Z1365⟩⟩,⟨⟨(R Z526 u67 67),Z1595,Z2788,(R Z526 u67 67)⟩,⟨(R u65 Z824 65),Z1884,(R u61 (R u57 Z3117 57) 61),(R u65 Z824 65)⟩,⟨(R u6 Z1074 6),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3446,(R u6 Z1074 6)⟩,⟨Z1390,Z2435,Z4075,Z1390⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1482,Z2639,Z4102⟩,⟨(R Z602 u5 5),Z1730,Z2837,(R Z602 u5 5)⟩,⟨Z905,(R u70 Z1946 70),(R (R Z3259 u123 123) u125 125),Z905⟩,⟨(R u71 Z1152 71),Z2258,Z3817,(R u71 Z1152 71)⟩⟩,⟨⟨(R u65 Z396 65),Z1523,Z2680,Z4127⟩,⟨(R u6 Z650 6),Z1783,(R (R Z2881 u64 64) u184 184),(R u6 Z650 6)⟩,⟨(R Z947 u67 67),(R Z2005 u111 111),Z3315,(R Z947 u67 67)⟩,⟨(R Z1214 u72 72),Z2329,Z4033,(R Z1214 u72 72)⟩⟩,⟨⟨Z490,Z1570,(R (R Z2748 u113 113) u125 125),Z4153⟩,⟨(R u71 Z729 71),Z1839,(R u122 (R Z2998 u114 114) 122),(R u71 Z729 71)⟩,⟨Z1041,(R (R (R Z2140 u41 41) u58 58) u170 170),Z3382,Z1041⟩,⟨(R (R Z1374 u89 89) u123 123),Z2365,Z4061,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨Z556,(R (R Z1613 u64 64) u160 160),(R Z2805 u114 114),Z556⟩,⟨Z847,Z1892,(R u61 (R u57 Z3124 57) 61),Z847⟩,⟨(R u70 Z1091 70),Z2224,Z3505,(R u70 Z1091 70)⟩,⟨Z1409,(R (R Z2456 u64 64) u176 176),Z4080,Z1409⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1428,(R Z2483 u111 111),Z4086⟩,⟨Z564,(R u1 Z1644 1),Z2812,Z564⟩,⟨Z873,(R u6 Z1918 6),(R u122 Z3196 122),Z873⟩,⟨(R u70 Z1103 70),Z2235,Z3613,(R u70 Z1103 70)⟩⟩,⟨⟨(R u7 Z297 7),Z1494,(R (R Z2646 u113 113) u123 123),Z4111⟩,⟨Z613,Z1748,Z2843,Z613⟩,⟨(R Z919 u3 3),(R u7 Z1965 7),Z3293,(R Z919 u3 3)⟩,⟨Z1172,Z2269,Z3866,Z1172⟩⟩,⟨⟨Z424,Z1539,Z2693,(R (R Z4140 u50 50) u114 114)⟩,⟨(R u70 Z667 70),(R Z1795 u67 67),Z2892,(R u70 Z667 70)⟩,⟨Z992,Z2042,Z3320,Z992⟩,⟨(R Z1316 u89 89),Z2341,(R (R Z4041 u50 50) u114 114),(R Z1316 u89 89)⟩⟩,⟨⟨Z507,Z1576,Z2756,Z4159⟩,⟨(R Z760 u8 8),Z1850,Z3096,(R Z760 u8 8)⟩,⟨(R Z1053 u69 69),(R u122 Z2163 122),Z3390,(R Z1053 u69 69)⟩,⟨Z1380,Z2387,Z4067,Z1380⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1468,Z2594,Z4092⟩,⟨Z575,(R u65 Z1679 65),Z2824,Z575⟩,⟨(R (R Z895 u66 66) u114 114),(R u6 Z1924 6),(R u122 Z3203 122),(R (R Z895 u66 66) u114 114)⟩,⟨(R u7 Z1118 7),Z2242,Z3644,(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 Z313 71),Z1511,Z2654,Z4117⟩,⟨Z622,Z1763,Z2847,Z622⟩,⟨Z929,(R u7 Z1978 7),Z3297,Z929⟩,⟨(R Z1186 u8 8),(R (R Z2298 u41 41) u173 173),Z4018,(R Z1186 u8 8)⟩⟩,⟨⟨Z440,Z1544,(R Z2699 u114 114),Z4145⟩,⟨Z686,Z1801,Z2908,Z686⟩,⟨Z1002,Z2049,Z3328,Z1002⟩,⟨(R (R (R Z1345 u25 25) u59 59) u155 155),Z2357,Z4049,(R (R (R Z1345 u25 25) u59 59) u155 155)⟩⟩,⟨⟨Z519,Z1585,Z2782,Z4163⟩,⟨Z792,Z1880,(R u61 (R u57 Z3111 57) 61),Z792⟩,⟨(R u6 Z1069 6),(R (R (R Z2191 u41 41) u59 59) u171 171),Z3430,(R u6 Z1069 6)⟩,⟨Z1386,Z2392,Z4072,Z1386⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z1479 u89 89) u125 125),(R (R (R Z2618 u49 49) u59 59) u179 179),Z4098⟩,⟨Z579,Z1704,Z2834,Z579⟩,⟨Z900,(R u70 Z1940 70),(R (R (R Z3236 u59 59) u64 64) u191 191),Z900⟩,⟨(R u71 Z1144 71),Z2254,Z3749,(R u71 Z1144 71)⟩⟩,⟨⟨(R u1 Z373 1),Z1516,Z2664,Z4121⟩,⟨(R u6 Z644 6),Z1777,Z2857,(R u6 Z644 6)⟩,⟨Z939,(R u71 Z1997 71),Z3305,Z939⟩,⟨Z1204,(R (R Z2326 u111 111) u125 125),Z4027,Z1204⟩⟩,⟨⟨(R Z468 u66 66),Z1564,Z2736,(R (R Z4150 u50 50) u114 114)⟩,⟨(R u71 Z720 71),Z1835,(R u122 (R u121 Z2978 121) 122),(R u71 Z720 71)⟩,⟨Z1035,(R Z2061 u72 72),Z3375,Z1035⟩,⟨(R (R Z1370 u89 89) u123 123),Z2361,(R (R Z4056 u50 50) u114 114),(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z527,(R (R Z1609 u64 64) u160 160),Z2794,Z527⟩,⟨(R u65 Z830 65),Z1886,(R u61 (R u57 Z3118 57) 61),(R u65 Z830 65)⟩,⟨(R u6 Z1076 6),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3472,(R u6 Z1076 6)⟩,⟨Z1391,Z2437,Z4077,Z1391⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1483,(R (R Z2641 u113 113) u123 123),(R (R Z4106 u50 50) u114 114)⟩,⟨(R Z604 u5 5),(R (R Z1742 u66 66) u114 114),Z2838,(R Z604 u5 5)⟩,⟨Z907,(R u70 Z1949 70),(R (R (R Z3260 u111 111) u123 123) u125 125),Z907⟩,⟨(R u71 Z1153 71),Z2259,Z3823,(R u71 Z1153 71)⟩⟩,⟨⟨(R u65 Z399 65),Z1528,Z2681,Z4128⟩,⟨(R u6 Z651 6),Z1784,(R (R Z2884 u64 64) u184 184),(R u6 Z651 6)⟩,⟨Z951,Z2019,Z3316,Z951⟩,⟨Z1269,Z2330,Z4034,Z1269⟩⟩,⟨⟨Z493,Z1571,(R Z2750 u125 125),Z4154⟩,⟨Z749,Z1841,Z3052,Z749⟩,⟨Z1043,(R (R (R Z2141 u41 41) u58 58) u170 170),Z3384,Z1043⟩,⟨Z1375,Z2381,Z4063,Z1375⟩⟩,⟨⟨Z557,Z1617,Z2806,Z557⟩,⟨Z850,Z1895,(R u61 Z3129 61),Z850⟩,⟨(R u70 Z1093 70),Z2226,Z3545,(R u70 Z1093 70)⟩,⟨Z1418,(R (R Z2458 u64 64) u176 176),Z4082,Z1418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1449 u25 25) u157 157),(R Z2484 u111 111),Z4087⟩,⟨Z567,(R u1 Z1647 1),Z2813,Z567⟩,⟨Z876,(R u6 Z1920 6),(R u122 Z3197 122),Z876⟩,⟨Z1105,Z2236,Z3632,Z1105⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1506,Z2647,Z4113⟩,⟨Z616,Z1752,Z2844,Z616⟩,⟨(R Z921 u3 3),(R u7 Z1967 7),Z3294,(R Z921 u3 3)⟩,⟨Z1174,Z2270,Z3867,Z1174⟩⟩,⟨⟨Z431,Z1540,(R Z2694 u114 114),Z4142⟩,⟨(R u70 Z668 70),(R Z1798 u67 67),Z2896,(R u70 Z668 70)⟩,⟨Z995,Z2043,Z3321,Z995⟩,⟨Z1322,Z2342,Z4044,Z1322⟩⟩,⟨⟨Z510,Z1578,Z2757,Z4160⟩,⟨(R Z786 u72 72),Z1851,(R Z3103 u123 123),(R Z786 u72 72)⟩,⟨(R Z1056 u69 69),(R Z2165 u105 105),Z3413,(R Z1056 u69 69)⟩,⟨Z1381,Z2388,Z4069,Z1381⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z1476 u89 89) u125 125),Z2613,Z4094⟩,⟨Z576,(R (R Z1687 u105 105) u113 113),Z2829,Z576⟩,⟨(R (R Z896 u66 66) u114 114),(R u6 Z1925 6),(R Z3208 u125 125),(R (R Z896 u66 66) u114 114)⟩,⟨(R u7 Z1127 7),Z2250,Z3645,(R u7 Z1127 7)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1512,Z2655,Z4118⟩,⟨Z625,(R Z1768 u3 3),Z2849,Z625⟩,⟨Z933,(R u71 Z1988 71),Z3298,Z933⟩,⟨Z1194,Z2311,Z4021,Z1194⟩⟩,⟨⟨(R Z442 u2 2),Z1561,Z2700,(R (R Z4147 u50 50) u114 114)⟩,⟨(R u7 Z691 7),Z1804,(R u122 (R u121 Z2973 121) 122),(R u7 Z691 7)⟩,⟨Z1004,Z2051,Z3353,Z1004⟩,⟨(R (R (R Z1346 u25 25) u59 59) u155 155),Z2358,Z4050,(R (R (R Z1346 u25 25) u59 59) u155 155)⟩⟩,⟨⟨(R Z521 u67 67),Z1587,Z2783,Z4165⟩,⟨(R u1 Z795 1),Z1881,(R u61 (R u57 Z3112 57) 61),(R u1 Z795 1)⟩,⟨(R u6 Z1071 6),(R (R (R Z2193 u41 41) u59 59) u171 171),Z3441,(R u6 Z1071 6)⟩,⟨Z1387,Z2401,Z4073,Z1387⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z1480 u89 89) u125 125),(R (R Z2619 u59 59) u179 179),Z4099⟩,⟨Z580,(R (R Z1716 u2 2) u50 50),Z2835,Z580⟩,⟨Z902,(R u70 Z1941 70),Z3246,Z902⟩,⟨(R u71 Z1146 71),Z2255,Z3756,(R u71 Z1146 71)⟩⟩,⟨⟨(R u1 Z379 1),Z1517,Z2665,Z4124⟩,⟨(R u6 Z647 6),Z1778,Z2859,(R u6 Z647 6)⟩,⟨Z942,(R u71 Z2000 71),Z3306,Z942⟩,⟨(R Z1210 u72 72),(R (R Z2327 u105 105) u125 125),Z4030,(R Z1210 u72 72)⟩⟩,⟨⟨Z474,Z1567,Z2742,(R (R Z4151 u50 50) u114 114)⟩,⟨(R u71 Z723 71),Z1837,(R u122 (R u121 Z2979 121) 122),(R u71 Z723 71)⟩,⟨Z1037,(R Z2063 u72 72),Z3376,Z1037⟩,⟨(R (R Z1371 u89 89) u123 123),Z2362,Z4058,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z528,(R (R Z1610 u64 64) u160 160),(R Z2800 u114 114),Z528⟩,⟨(R (R Z840 u89 89) u113 113),Z1889,(R u61 (R u57 Z3122 57) 61),(R (R Z840 u89 89) u113 113)⟩,⟨(R u70 Z1086 70),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3488,(R u70 Z1086 70)⟩,⟨Z1393,Z2439,Z4078,Z1393⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1485,(R (R Z2642 u113 113) u123 123),Z4108⟩,⟨Z609,(R (R Z1744 u66 66) u114 114),Z2839,Z609⟩,⟨Z911,(R u70 Z1951 70),(R (R (R Z3263 u111 111) u123 123) u125 125),Z911⟩,⟨(R u71 Z1155 71),Z2260,Z3824,(R u71 Z1155 71)⟩⟩,⟨⟨(R u65 Z405 65),Z1533,Z2683,Z4129⟩,⟨(R u6 Z653 6),Z1786,(R (R Z2885 u64 64) u184 184),(R u6 Z653 6)⟩,⟨(R Z973 u148 148),Z2023,Z3317,(R Z973 u148 148)⟩,⟨Z1286,Z2334,Z4035,Z1286⟩⟩,⟨⟨(R Z495 u3 3),Z1572,(R (R Z2751 u113 113) u125 125),Z4155⟩,⟨Z751,Z1847,(R u122 Z3089 122),Z751⟩,⟨Z1045,(R u122 Z2155 122),Z3385,Z1045⟩,⟨Z1376,Z2383,Z4064,Z1376⟩⟩,⟨⟨Z561,Z1626,Z2807,Z561⟩,⟨Z856,(R Z1901 u69 69),Z3158,Z856⟩,⟨(R u70 Z1095 70),Z2228,Z3550,(R u70 Z1095 70)⟩,⟨Z1420,(R (R Z2460 u64 64) u176 176),(R (R Z4083 u50 50) u114 114),Z1420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1457,(R Z2485 u111 111),Z4088⟩,⟨Z569,(R u65 Z1670 65),Z2817,Z569⟩,⟨Z882,(R u6 Z1921 6),Z3198,Z882⟩,⟨Z1110,Z2237,Z3641,Z1110⟩⟩,⟨⟨(R u71 Z311 71),Z1509,Z2652,Z4115⟩,⟨Z618,Z1754,Z2845,Z618⟩,⟨Z926,(R u7 Z1976 7),Z3295,Z926⟩,⟨Z1178,Z2275,Z3868,Z1178⟩⟩,⟨⟨Z433,Z1541,(R Z2695 u114 114),Z4143⟩,⟨(R u70 Z677 70),Z1799,Z2903,(R u70 Z677 70)⟩,⟨Z999,Z2045,Z3323,Z999⟩,⟨Z1339,Z2353,Z4046,Z1339⟩⟩,⟨⟨Z513,Z1579,(R Z2778 u50 50),Z4161⟩,⟨(R Z787 u72 72),Z1852,(R u61 (R u57 Z3106 57) 61),(R Z787 u72 72)⟩,⟨Z1057,Z2170,Z3417,Z1057⟩,⟨Z1382,Z2389,(R (R Z4070 u50 50) u114 114),Z1382⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1477 u89 89) u125 125),(R (R (R Z2615 u49 49) u59 59) u179 179),(R (R Z4095 u50 50) u114 114)⟩,⟨Z577,Z1693,Z2832,Z577⟩,⟨(R (R Z897 u66 66) u114 114),(R u70 Z1935 70),Z3211,(R (R Z897 u66 66) u114 114)⟩,⟨(R u7 Z1129 7),Z2251,Z3651,(R u7 Z1129 7)⟩⟩,⟨⟨Z368,Z1513,Z2656,Z4119⟩,⟨(R Z627 u69 69),(R Z1769 u3 3),Z2850,(R Z627 u69 69)⟩,⟨Z935,(R u71 Z1991 71),Z3299,Z935⟩,⟨Z1200,(R (R (R Z2323 u105 105) u111 111) u125 125),Z4024,Z1200⟩⟩,⟨⟨Z451,Z1562,(R (R Z2723 u49 49) u181 181),(R (R Z4148 u50 50) u114 114)⟩,⟨(R u7 Z694 7),Z1828,(R u122 (R u121 Z2975 121) 122),(R u7 Z694 7)⟩,⟨Z1032,Z2054,Z3372,Z1032⟩,⟨Z1356,Z2359,Z4052,Z1356⟩⟩,⟨⟨(R Z522 u67 67),Z1590,Z2787,(R Z522 u67 67)⟩,⟨(R u65 Z821 65),Z1883,(R u61 (R u57 Z3116 57) 61),(R u65 Z821 65)⟩,⟨(R u6 Z1073 6),(R (R (R Z2194 u41 41) u59 59) u171 171),Z3443,(R u6 Z1073 6)⟩,⟨Z1388,Z2406,Z4074,Z1388⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z1481,Z2626,Z4100⟩,⟨(R Z601 u5 5),Z1721,Z2836,(R Z601 u5 5)⟩,⟨Z903,(R u70 Z1944 70),(R (R (R Z3258 u111 111) u123 123) u125 125),Z903⟩,⟨(R u71 Z1150 71),Z2257,Z3757,(R u71 Z1150 71)⟩⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z1522,Z2679,(R (R Z4125 u50 50) u114 114)⟩,⟨(R u6 Z648 6),Z1780,(R (R Z2880 u64 64) u184 184),(R u6 Z648 6)⟩,⟨(R Z945 u67 67),(R u71 Z2003 71),Z3308,(R Z945 u67 67)⟩,⟨(R Z1213 u72 72),(R (R (R Z2328 u105 105) u111 111) u125 125),Z4032,(R Z1213 u72 72)⟩⟩,⟨⟨Z484,Z1569,(R (R Z2747 u113 113) u125 125),(R (R Z4152 u50 50) u114 114)⟩,⟨(R u71 Z726 71),Z1838,(R u122 (R u121 Z2982 121) 122),(R u71 Z726 71)⟩,⟨Z1039,(R (R (R Z2138 u41 41) u58 58) u170 170),Z3380,Z1039⟩,⟨(R Z1373 u123 123),Z2363,Z4059,(R Z1373 u123 123)⟩⟩,⟨⟨(R Z550 u140 140),(R (R Z1612 u64 64) u160 160),(R Z2801 u114 114),(R Z550 u140 140)⟩,⟨Z845,Z1890,(R u61 (R u57 Z3123 57) 61),Z845⟩,⟨(R u70 Z1089 70),Z2223,Z3498,(R u70 Z1089 70)⟩,⟨Z1406,Z2444,Z4079,Z1406⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1492,(R (R Z2644 u113 113) u123 123),Z4109⟩,⟨Z610,(R (R Z1745 u66 66) u114 114),Z2840,Z610⟩,⟨Z913,Z1952,Z3291,Z913⟩,⟨(R u71 Z1156 71),Z2262,Z3825,(R u71 Z1156 71)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1534,Z2690,Z4130⟩,⟨(R u70 Z661 70),Z1789,Z2886,(R u70 Z661 70)⟩,⟨(R Z977 u148 148),Z2025,Z3318,(R Z977 u148 148)⟩,⟨(R (R (R Z1291 u25 25) u58 58) u154 154),Z2336,Z4038,(R (R (R Z1291 u25 25) u58 58) u154 154)⟩⟩,⟨⟨(R Z496 u3 3),Z1573,(R (R Z2752 u113 113) u125 125),Z4156⟩,⟨Z755,Z1848,(R u122 Z3090 122),Z755⟩,⟨Z1048,(R u122 Z2160 122),Z3386,Z1048⟩,⟨Z1378,Z2384,Z4065,Z1378⟩⟩,⟨⟨Z562,Z1635,Z2810,Z562⟩,⟨(R (R Z868 u2 2) u50 50),Z1905,(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z868 u2 2) u50 50)⟩,⟨(R u70 Z1100 70),Z2229,Z3602,(R u70 Z1100 70)⟩,⟨Z1423,(R (R Z2461 u64 64) u176 176),Z4084,Z1423⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
