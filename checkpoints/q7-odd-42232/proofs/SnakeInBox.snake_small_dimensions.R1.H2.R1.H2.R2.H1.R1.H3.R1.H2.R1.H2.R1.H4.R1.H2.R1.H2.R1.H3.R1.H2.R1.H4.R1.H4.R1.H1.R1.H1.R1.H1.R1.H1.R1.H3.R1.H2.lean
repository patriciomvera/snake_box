import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3211543) (lf 286739) (lf 286739)) (node (lf 4228243499) (lf 123159530176596) (lf 4228243499) (lf 4228243499)) (lf 12175328513094859710530) (lf 61029942616103)) (node (node (lf 12282175639) (lf 3211591) (lf 12282175639) (lf 12282175639)) (lf 66524279136281) (lf 5839151171) (lf 1941613)) (node (node (lf 1269911) (lf 3285391) (lf 1269911) (lf 1269911)) (lf 106115557187757) (lf 136903762043093) (lf 8892402629997261095088)) (node (node (lf 31339370061861) (lf 102266661453876) (lf 31339370061861) (lf 31339370061861)) (lf 46734412128323) (lf 121510733455565) (lf 141304358756543))) (node (node (node (lf 630829) (lf 3195173) (lf 630829) (lf 630829)) (node (lf 132504104607917) (lf 139652339056726) (lf 132504104607917) (lf 132504104607917)) (lf 7315628109) (lf 1908841)) (node (node (lf 119307280507029) (lf 3342673) (lf 119307280507029) (lf 119307280507029)) (lf 106115288719529) (lf 14564368533) (lf 1080994218401956012)) (node (node (lf 15100813465) (lf 3375485) (lf 15100813465) (lf 15100813465)) (lf 35738356244527) (lf 136904298930329) (lf 1745077)) (node (node (lf 128105521160359) (lf 116560447045686) (lf 128105521160359) (lf 128105521160359)) (lf 56630687948871) (lf 69825498701915) (lf 141304358772929))) (node (node (node (lf 10134659219) (lf 3178801) (lf 10134659219) (lf 10134659219)) (node (lf 33538661834773) (lf 1917034) (lf 33538661834773) (lf 33538661834773)) (lf 7449747535) (lf 136904835915945)) (node (node (lf 10537361555) (lf 3359067) (lf 10537361555) (lf 10537361555)) (lf 9150449853405433594024) (lf 119311441649815) (lf 110620845065368920025317422)) (node (node (lf 11476983971) (lf 100065759117336) (lf 11476983971) (lf 11476983971)) (lf 17114325179) (lf 104576584825607806998102042) (lf 141303956185273)) (node (node (lf 10994736874783114616866) (lf 123157785346106) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 57729796874311) (lf 14967070935) (lf 3187075))) (node (node (node (lf 99516339658901) (lf 3391803) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015642742935) (lf 138555109113976) (lf 105015642742935) (lf 105015642742935)) (lf 12396644407632502292552) (lf 61030076801099)) (node (node (lf 4093878293) (lf 3228003) (lf 4093878293) (lf 4093878293)) (lf 35738222026805) (lf 48934106505241) (lf 13577312605488242360368)) (node (node (lf 56628003282983) (lf 100066832859176) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933595545776) (lf 51133398294557) (lf 1711436586065690684)) (node (node (lf 7315365933) (lf 131954281152576) (lf 7315365933) (lf 7315365933)) (lf 128107668906181) (lf 123709622460577) (lf 3178765)))) (node (node (node (node (lf 1335443) (lf 3424537) (lf 1335443) (lf 1335443)) (node (lf 7449600047) (lf 131955623329876) (lf 7449600047) (lf 7449600047)) (lf 129207314768067) (lf 13208364209916567371814)) (node (node (lf 14429642899) (lf 3408201) (lf 14429642899) (lf 14429642899)) (lf 31339638497305) (lf 102157552558725185994768402) (lf 68727060930637)) (node (node (lf 1826967) (lf 3457393) (lf 1826967) (lf 1826967)) (lf 103916399665309) (lf 123709622509721) (lf 1007715)) (node (node (lf 57728186064937) (lf 117659824472116) (lf 57728186064937) (lf 57728186064937)) (lf 112713432342723) (lf 139103053766813) (lf 140754602934462))) (node (node (node (lf 1679533) (lf 3227943) (lf 1679533) (lf 1679533)) (node (lf 131954281685164) (lf 131956025983066) (lf 131954281685164) (lf 131954281685164)) (lf 14832738507) (lf 66527500755017)) (node (node (lf 101715631349897) (lf 3391829) (lf 101715631349897) (lf 101715631349897)) (lf 136901614297257) (lf 14295802005) (lf 62129856929895)) (node (node (lf 123708011454621) (lf 3473789) (lf 123708011454621) (lf 123708011454621)) (lf 69823216705591) (lf 9150593986187843240088) (lf 8121024600)) (node (node (lf 6789194545579406164104) (lf 1490998) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118210990497987) (lf 52232909938767) (lf 141304224686273))) (node (node (node (lf 1220629) (lf 3424565) (lf 1220629) (lf 1220629)) (node (lf 11363464594523139899412) (lf 2080894) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6375989319) (lf 132506789159081)) (node (node (lf 12550627475) (lf 3277149) (lf 12550627475) (lf 12550627475)) (lf 34638710399019) (lf 118761685827734) (lf 140203773485287)) (node (node (lf 29140078338083) (lf 116558433779736) (lf 29140078338083) (lf 29140078338083)) (lf 35738356260921) (lf 122610245001371) (lf 8389615723)) (node (node (lf 129205167022243) (lf 131953878499386) (lf 129205167022243) (lf 129205167022243)) (lf 99135754527527676485877828) (lf 53332690051161) (lf 3260675))) (node (node (node (lf 954862087519248530) (lf 3162431) (lf 954862087519248530) (lf 954862087519248530)) (lf 855785096552431766) (lf 132505178579145) (lf 109412288176133265261609002)) (node (node (lf 10537361557) (lf 3408231) (lf 10537361557) (lf 10537361557)) (lf 68723570860085) (lf 53332287332377) (lf 132507192107185)) (node (node (lf 10847144907794660253730) (lf 116559507521576) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 9445602263833815416992) (lf 68725987057749) (lf 17249050845)) (node (node (lf 15906218155) (lf 116561655005256) (lf 15906218155) (lf 15906218155)) (lf 7969930299079227113608) (lf 9445746397716005126304) (lf 3293453)))) (node (node (node (node (lf 40134926082057) (lf 3195163) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416605737) (lf 119861129461846) (lf 35737416605737) (lf 35737416605737)) (lf 5436448843) (lf 131407277777063)) (node (node (lf 18143619768341) (lf 3162443) (lf 18143619768341) (lf 18143619768341)) (lf 66524816023593) (lf 12544200349672429731908) (lf 132507057873101)) (node (node (lf 53328528777241) (lf 3424627) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472877) (lf 123709622493385) (lf 811059)) (node (node (lf 89464347826477860678582280) (lf 128654940913716) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 116561655931074) (lf 139103322218653) (lf 141304359002353))) (node (node (node (lf 1204243) (lf 3424553) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 1835104) (lf 3557187619) (lf 3557187619)) (lf 15906513101) (lf 66528037642281)) (node (node (lf 7969822186296669536392) (lf 3359063) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184565) (lf 52232641372183) (lf 69826572574823)) (node (node (lf 2885984291) (lf 3383707) (lf 2885984291) (lf 2885984291)) (lf 106115691405495) (lf 52233044189211) (lf 66527433523256)) (node (node (lf 8560118009301034123400) (lf 136351656640566) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117661167575234) (lf 12913153249393756520526) (lf 141303956119745))) (node (node (node (lf 46732801155093) (lf 3359031) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 139653412798566) (lf 1499191) (lf 1499191)) (lf 1712209) (lf 1117020816129196200)) (node (node (lf 1286173) (lf 3375457) (lf 1286173) (lf 1286173)) (lf 94905178124557991190806554) (lf 53332287348821) (lf 139654017663206)) (node (node (lf 99517145063587) (lf 1245208) (lf 99517145063587) (lf 99517145063587)) (lf 11806208975238779568160) (lf 120960977551514) (lf 8523833435)) (node (node (lf 128655344099490) (lf 109964048269376) (lf 128655344099490) (lf 128655344099490)) (lf 128106595147973) (lf 53332555800657) (lf 3416479))) (node (node (node (lf 47830433718291) (lf 3408193) (lf 47830433718291) (lf 47830433718291)) (lf 31339772813353) (lf 131955422757064) (lf 131407546245323)) (node (node (lf 14832378013) (lf 3539303) (lf 14832378013) (lf 14832378013)) (lf 35738221977629) (lf 66526963769417) (lf 132507191877809)) (node (node (lf 127005875314855) (lf 1376296) (lf 127005875314855) (lf 127005875314855)) (lf 6644359235) (lf 68725718556749) (lf 2089087)) (node (node (lf 12684992677) (lf 126457259802696) (lf 12684992677) (lf 12684992677)) (lf 8560262142083443753096) (lf 6913024067) (lf 3244303)))) (node (node (node (node (lf 13423018121) (lf 3178785) (lf 13423018121) (lf 13423018121)) (node (lf 11215908654132681343016) (lf 128657222615126) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 6241787981) (lf 130857454854310)) (node (node (lf 84628054252196339615170568) (lf 3457357) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115288719541) (lf 12544200349672429617172) (lf 139104396091597)) (node (node (lf 1297089471455658008) (lf 3252619) (lf 1297089471455658008) (lf 1297089471455658008)) (lf 9298010295745849426076) (lf 119311307448473) (lf 2040021)) (node (node (lf 92919941079177) (lf 139650057355316) (lf 92919941079177) (lf 92919941079177)) (lf 47833655337027) (lf 9298167940976408625308) (lf 141304358969569))) (node (node (node (lf 5570207763) (lf 3195179) (lf 5570207763) (lf 5570207763)) (node (lf 3691405331) (lf 136354475212896) (lf 3691405331) (lf 3691405331)) (lf 8707854109071898132676) (lf 136905372803303)) (node (node (lf 50031738724379) (lf 3490135) (lf 50031738724379) (lf 50031738724379)) (lf 106115288604825) (lf 12617969311018801217558) (lf 69826438324303)) (node (node (lf 6644097059) (lf 3506559) (lf 6644097059) (lf 6644097059)) (lf 140200686117047) (lf 104576584825608357357961290) (lf 16712016089)) (node (node (lf 58827831877675) (lf 109963645616186) (lf 58827831877675) (lf 58827831877675)) (lf 44535120453701) (lf 140202833862871) (lf 9482770506747171569856))) (node (node (node (lf 86321931657363) (lf 3506487) (lf 86321931657363) (lf 86321931657363)) (node (lf 11437260579666835947558) (lf 139653681234026) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 53331750395977) (lf 61030211084363)) (node (node (lf 6241361947) (lf 3490145) (lf 6241361947) (lf 6241361947)) (lf 855787295844155546) (lf 53332287348809) (lf 62129856913489)) (node (node (lf 98967590576290) (lf 136349643374616) (lf 98967590576290) (lf 98967590576290)) (lf 141300197728441) (lf 68725987057755) (lf 8255135803)) (node (node (lf 3288703013) (lf 123158187999296) (lf 3288703013) (lf 3288703013)) (lf 119310502125705) (lf 12986944728738332016672) (lf 3547567))) (node (node (node (lf 1252047977019793426) (lf 3178821) (lf 1252047977019793426) (lf 1252047977019793426)) (lf 35737953558553) (lf 6107603027) (lf 130857723322538)) (node (node (lf 1319067) (lf 3457387) (lf 1319067) (lf 1319067)) (lf 68723570810925) (lf 103972048106303450790821912) (lf 132506789224625)) (node (node (lf 126456052383911) (lf 136350717116456) (lf 126456052383911) (lf 126456052383911)) (lf 13624729795) (lf 123709890978005) (lf 1720444884831944766)) (node (node (lf 3288719399) (lf 138551887888456) (lf 3288719399) (lf 3288719399)) (lf 58829979623499) (lf 13060772241828601151522) (lf 3178773))))) (node (node (node (node (node (lf 548883) (lf 3277079) (lf 548883) (lf 548883)) (node (lf 7449468971) (lf 1736788) (lf 7449468971) (lf 7449468971)) (lf 120410282221763) (lf 61029808365639)) (node (node (lf 14429659287) (lf 3227975) (lf 14429659287) (lf 14429659287)) (lf 35737953542185) (lf 5839151123) (lf 68727060930667)) (node (node (lf 1564827) (lf 3309935) (lf 1564827) (lf 1564827)) (lf 106115557187741) (lf 119311441764505) (lf 9445818464107209818288)) (node (node (lf 57727649128485) (lf 105565196386356) (lf 57727649128485) (lf 57727649128485)) (lf 46734412161093) (lf 139103053766869) (lf 140203773386943))) (node (node (node (lf 147339658756124) (lf 3227941) (lf 147339658756124) (lf 147339658756124)) (node (lf 132504104607913) (lf 123159932829786) (lf 132504104607913) (lf 132504104607913)) (lf 100344827939109294114947140) (lf 66528037642343)) (node (node (lf 119307817394327) (lf 3227987) (lf 119307817394327) (lf 119307817394327)) (lf 106115288719513) (lf 14832804037) (lf 1135037413930401964)) (node (node (lf 15101075617) (lf 3391869) (lf 15101075617) (lf 15101075617)) (lf 69823350956091) (lf 136903761928345) (lf 138555109834932)) (node (node (lf 128104447402121) (lf 117659958689846) (lf 128104447402121) (lf 128104447402121)) (lf 12027736546106405347394) (lf 53332690001999) (lf 141304224751857))) (node (node (node (lf 10403094675) (lf 3211569) (lf 10403094675) (lf 10403094675)) (node (lf 11363464596172608782372) (lf 1966192) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5302214727) (lf 128108608430249)) (node (node (lf 12550643867) (lf 3391835) (lf 12550643867) (lf 12550643867)) (lf 9150418326558640242840) (lf 122609976533143) (lf 132507192090855)) (node (node (lf 93469629776035) (lf 102264782405656) (lf 93469629776035) (lf 93469629776035)) (lf 17114325175) (lf 122610379350219) (lf 141303956054201)) (node (node (lf 102815948431523) (lf 1523770) (lf 102815948431523) (lf 102815948431523)) (lf 57729259970569) (lf 17114587355) (lf 3195139))) (node (node (node (lf 117108525703317) (lf 3440955) (lf 117108525703317) (lf 117108525703317)) (node (lf 104465954168998) (lf 139654620758136) (lf 104465954168998) (lf 104465954168998)) (lf 12396716465226540220488) (lf 61030076801067)) (node (node (lf 6241361941) (lf 3309923) (lf 6241361941) (lf 6241361941)) (lf 68723839311931) (lf 66526426882073) (lf 13577312604388730732592)) (node (node (lf 56628540153895) (lf 102265856147496) (lf 56628540153895) (lf 56628540153895)) (lf 9445602264933595545760) (lf 68725718605901) (lf 1711436586065559612)) (node (node (lf 11879686315) (lf 136352327729216) (lf 11879686315) (lf 11879686315)) (lf 128106595131529) (lf 9445746397716005191888) (lf 3195149)))) (node (node (node (node (lf 1597587) (lf 3490073) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 136353669906516) (lf 1450033) (lf 1450033)) (lf 119860459299010) (lf 13208337187768711561254)) (node (node (lf 118209782145171) (lf 3424585) (lf 118209782145171) (lf 118209782145171)) (lf 66524279119913) (lf 1744981) (lf 68727060930605)) (node (node (lf 1827007) (lf 3482023) (lf 1827007) (lf 1827007)) (lf 139100906021037) (lf 136903762043081) (lf 1007699)) (node (node (lf 89462576903014139050622984) (lf 123157382692916) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 117111478853827) (lf 123709890928845) (lf 1153061708313116862))) (node (node (node (lf 13691617436) (lf 3309863) (lf 13691617436) (lf 13691617436)) (node (lf 131954281685160) (lf 136354072559706) (lf 131954281685160) (lf 131954281685160)) (lf 15906480331) (lf 66527500754985)) (node (node (lf 6789122479188201341064) (lf 3424597) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297241) (lf 990910679573102740) (lf 69826572574827)) (node (node (lf 123708011454617) (lf 3506557) (lf 123708011454617) (lf 123708011454617)) (lf 69823216705583) (lf 9150562459341049888920) (lf 8121024568)) (node (node (lf 8560118009301034123428) (lf 126456051843126) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127007083520195) (lf 69825364451415) (lf 141304224555201))) (node (node (node (lf 29138736029715) (lf 3473717) (lf 29138736029715) (lf 29138736029715)) (node (lf 11363464596172608667668) (lf 128658296356966) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449731143) (lf 136904835670185)) (node (node (lf 14698111123) (lf 3342685) (lf 14698111123) (lf 14698111123)) (lf 94905178124558541550665770) (lf 999917878962077846) (lf 131957436268774)) (node (node (lf 29140078370853) (lf 117657945423896) (lf 29140078370853) (lf 29140078370853)) (lf 35738356228129) (lf 122060556427466) (lf 8389615707)) (node (node (lf 102266125508770) (lf 136351925076026) (lf 102266125508770) (lf 102266125508770)) (lf 99135754527523827993837576) (lf 53332690051153) (lf 3293443))) (node (node (node (lf 954862087519273109) (lf 3277119) (lf 954862087519273109) (lf 954862087519273109)) (lf 104465886920854) (lf 132506252353741) (lf 109411845445267746617638954)) (node (node (lf 12684861595) (lf 3424615) (lf 12684861595) (lf 12684861595)) (lf 68723570860077) (lf 66526426865737) (lf 141303419363561)) (node (node (lf 10847144912193109418018) (lf 117659019165736) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 4765294659) (lf 53332555767837) (lf 17249050813)) (node (node (lf 11879686309) (lf 117661166649416) (lf 11879686309) (lf 11879686309)) (lf 8560226109437932765320) (lf 9445746397715736690848) (lf 3326221)))) (node (node (node (node (lf 145140366901257) (lf 3244315) (lf 145140366901257) (lf 145140366901257)) (node (lf 62125695672361) (lf 123159664394326) (lf 62125695672361) (lf 62125695672361)) (lf 5167996997) (lf 128108608413863)) (node (node (lf 31337759301653) (lf 3195211) (lf 31337759301653) (lf 31337759301653)) (lf 66524816023577) (lf 12544200349672429731860) (lf 132507057873069)) (node (node (lf 53330676293661) (lf 3473779) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472861) (lf 136904298930389) (lf 679987)) (node (node (lf 89464347826477860678565896) (lf 131953475846196) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 116561924366530) (lf 9298167940976811344076) (lf 141304359002337))) (node (node (node (lf 1543675923) (lf 3457321) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 126458870415456) (lf 3557187603) (lf 3557187603)) (lf 14832738501) (lf 62129453998121)) (node (node (lf 7969822190145161576584) (lf 3408215) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973658265) (lf 12617996333166656897094) (lf 69826572574799)) (node (node (lf 6644080675) (lf 3408255) (lf 6644080675) (lf 6644080675)) (lf 12953575611) (lf 51133398278219) (lf 17249018089)) (node (node (lf 8560118009301034107016) (lf 138550679928886) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 126457260597442) (lf 123710025195735) (lf 141303419248833))) (node (node (node (lf 46732801187861) (lf 3408183) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638441930791) (lf 131957099724906) (lf 34638441930791) (lf 34638441930791)) (lf 53331750412365) (lf 1117024664621220008)) (node (node (lf 2214830107) (lf 3408225) (lf 2214830107) (lf 2214830107)) (lf 103916399583387) (lf 48934106603593) (lf 1974385)) (node (node (lf 99517413531813) (lf 126454038577176) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238511067168) (lf 122060489179290) (lf 8523833403)) (node (node (lf 1417261) (lf 116561118134336) (lf 1417261) (lf 1417261)) (lf 119311039013063) (lf 12986944728738600517712) (lf 3449251))) (node (node (node (lf 47832447000599) (lf 3440961) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813337) (lf 131956429430988) (lf 131407546245291)) (node (node (lf 12684861589) (lf 3211625) (lf 12684861589) (lf 12684861589)) (lf 68723839311925) (lf 53332287234073) (lf 141303419347177)) (node (node (lf 127005875298467) (lf 126455112319016) (lf 127005875298467) (lf 127005875298467)) (lf 6644392003) (lf 68725718556701) (lf 69826438225983)) (node (node (lf 15906218149) (lf 128656283091016) (lf 15906218149) (lf 15906218149)) (lf 1663051) (lf 6913024035) (lf 3260687)))) (node (node (node (node (lf 13423149193) (lf 3211553) (lf 13423149193) (lf 13423149193)) (node (lf 11216124826914795126824) (lf 131955757547606) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 7315529805) (lf 127558852591782)) (node (node (lf 84628054252200188107210760) (lf 3490127) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107974313) (lf 14832836821) (lf 139104396091565)) (node (node (lf 1297089473536073756) (lf 3449251) (lf 1297089473536073756) (lf 1297089473536073756)) (lf 9298023808193998979228) (lf 136903762026649) (lf 2039989)) (node (node (lf 101716705222823) (lf 102266795671606) (lf 101716705222823) (lf 101716705222823)) (lf 47834058006599) (lf 1826911) (lf 141304358969537))) (node (node (node (lf 1812127763) (lf 3244331) (lf 1812127763) (lf 1812127763)) (node (lf 3959840803) (lf 138553498501216) (lf 3959840803) (lf 3959840803)) (lf 5436465227) (lf 132506789404873)) (node (node (lf 50031738707987) (lf 3539287) (lf 50031738707987) (lf 50031738707987)) (lf 136902151184553) (lf 12617996333166656798742) (lf 69826438324271)) (node (node (lf 6644129827) (lf 3539327) (lf 6644129827) (lf 6644129827)) (lf 17114341567) (lf 104576584825608357357961242) (lf 16712016057)) (node (node (lf 32438747488291) (lf 116560715481146) (lf 32438747488291) (lf 32438747488291)) (lf 48933166964805) (lf 15101321431) (lf 9482770506746634698944))) (node (node (node (lf 99516071190675) (lf 3522871) (lf 99516071190675) (lf 99516071190675)) (node (lf 11437260579666835947542) (lf 136355548954736) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 62127843418185) (lf 61030211084331)) (node (node (lf 2214830101) (lf 3514795) (lf 2214830101) (lf 2214830101)) (lf 103366643761306) (lf 66526963769431) (lf 13577312605488510992464)) (node (node (lf 98967590600869) (lf 138548666662936) (lf 98967590600869) (lf 98967590600869)) (lf 141300197728433) (lf 53332555816989) (lf 2072701)) (node (node (lf 7315267629) (lf 1572928) (lf 7315267629) (lf 7315267629)) (lf 128106595147913) (lf 12986944727638820388896) (lf 3383707))) (node (node (node (lf 10268893331) (lf 3195205) (lf 10268893331) (lf 10268893331)) (lf 66524816023607) (lf 5704933443) (lf 1071986469458493610)) (node (node (lf 1319063) (lf 3195245) (lf 1319063) (lf 1319063)) (lf 68723570810909) (lf 103972048137830297584074776) (lf 141303419117745)) (node (node (lf 126456052375714) (lf 138549740404776) (lf 126456052375714) (lf 126456052375714)) (lf 111063963566275) (lf 123709890977997) (lf 14093884496544365527102)) (node (node (lf 4228259887) (lf 139651399532616) (lf 4228259887) (lf 4228259887)) (lf 58829979639883) (lf 1892455) (lf 3195157))))) (node (node (node (node (node (lf 548899) (lf 3375385) (lf 548899) (lf 548899)) (node (lf 4228243495) (lf 126458065109076) (lf 4228243495) (lf 4228243495)) (lf 129206375243971) (lf 61029808365607)) (node (node (lf 118209782161559) (lf 3342663) (lf 118209782161559) (lf 118209782161559)) (lf 35737953542169) (lf 6107586627) (lf 68726792478797)) (node (node (lf 1826971) (lf 3375473) (lf 1826971) (lf 1826971)) (lf 139101174472891) (lf 123709622509769) (lf 9445818464106941382832)) (node (node (lf 31338833158153) (lf 109963242962996) (lf 31338833158153) (lf 31338833158153)) (lf 1459208065542299714) (lf 121510733455517) (lf 140754603065566))) (node (node (node (lf 1417373) (lf 3309861) (lf 1417373) (lf 1417373)) (node (lf 105564995944616) (lf 1785946) (lf 105564995944616) (lf 105564995944616)) (lf 14027432139) (lf 62129454243913)) (node (node (lf 88520954912905) (lf 3277139) (lf 88520954912905) (lf 88520954912905)) (lf 136902151184567) (lf 121510330671253) (lf 1135039063399170220)) (node (node (lf 106113677893785) (lf 3416479) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956087) (lf 9150593986187843240136) (lf 2039929)) (node (node (lf 101716705222821) (lf 119858981978166) (lf 101716705222821) (lf 101716705222821)) (lf 12027736550504451858498) (lf 69825498701911) (lf 141304224751809))) (node (node (node (lf 10403111059) (lf 3375413) (lf 10403111059) (lf 10403111059)) (node (lf 11363464596172608782356) (lf 2031736) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6375989323) (lf 136905372803273)) (node (node (lf 14698127515) (lf 3440987) (lf 14698127515) (lf 14698127515)) (lf 9150449853405299277976) (lf 122060287959238) (lf 140203907735787)) (node (node (lf 1351717) (lf 105563317338136) (lf 1351717) (lf 1351717)) (lf 1144019871287689398) (lf 122610379350171) (lf 1153058409375531192)) (node (node (lf 129204227498147) (lf 126456320278586) (lf 129204227498147) (lf 129204227498147)) (lf 48933703852041) (lf 17114587351) (lf 3219847))) (node (node (node (lf 117110136316053) (lf 3522875) (lf 117110136316053) (lf 117110136316053)) (node (lf 104465954168982) (lf 139654889193596) (lf 104465954168982) (lf 104465954168982)) (lf 12396716473473078771788) (lf 58830516477995)) (node (node (lf 6241624093) (lf 3342691) (lf 6241624093) (lf 6241624093)) (lf 33539064504365) (lf 53332287332425) (lf 141303419363565)) (node (node (lf 56628540137507) (lf 105564391079976) (lf 56628540137507) (lf 56628540137507)) (lf 9445602264933595480224) (lf 68725718605853) (lf 14020088513050138345532)) (node (node (lf 11611234469) (lf 138551351017536) (lf 11611234469) (lf 11611234469)) (lf 128107668971721) (lf 8302034753247350751392) (lf 3244301)))) (node (node (node (node (lf 1597603) (lf 3522841) (lf 1597603) (lf 1597603)) (node (lf 35737416622121) (lf 138552693194836) (lf 35737416622121) (lf 35737416622121)) (lf 128656552321218) (lf 13208364209916567142438)) (node (node (lf 14429905047) (lf 3457353) (lf 14429905047) (lf 14429905047)) (lf 66524279119897) (lf 48933972369429) (lf 13429734148749316948012)) (node (node (lf 999903581619568790) (lf 3359091) (lf 999903581619568790) (lf 999903581619568790)) (lf 106115557138605) (lf 119311441666201) (lf 1007667)) (node (node (lf 89464347826477860678582308) (lf 1474612) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 117111747322053) (lf 123709890928797) (lf 140203706269886))) (node (node (node (lf 647215) (lf 3326247) (lf 647215) (lf 647215)) (node (lf 3691421747) (lf 138553095848026) (lf 3691421747) (lf 3691421747)) (lf 14027432133) (lf 57731273269289)) (node (node (lf 7969714099905612644488) (lf 3490133) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288703145) (lf 1761367) (lf 62129856929871)) (node (node (lf 1335331) (lf 3539325) (lf 1335331) (lf 1335331)) (lf 69823216672815) (lf 9150593986187708924056) (lf 8120893496)) (node (node (lf 8560081976655523119240) (lf 128655075131446) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127008023060679) (lf 69825364451407) (lf 141303956250849))) (node (node (node (lf 46732801122323) (lf 3506485) (lf 46732801122323) (lf 46732801122323)) (node (lf 103915996881045) (lf 131956831289446) (lf 103915996881045) (lf 103915996881045)) (lf 7449862223) (lf 1117024664621465800)) (node (node (lf 14698373275) (lf 3318163) (lf 14698373275) (lf 14698373275)) (lf 94905178124558541550665754) (lf 122060220711062) (lf 139654084813034)) (node (node (lf 1315075283132653602) (lf 119856968712216) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 35738222010401) (lf 122060556427418) (lf 8389615675)) (node (node (lf 128654404575394) (lf 138550948364346) (lf 128654404575394) (lf 128654404575394)) (lf 99135754527527676485877768) (lf 53332690018385) (lf 3326211))) (node (node (node (lf 1237015) (lf 3350935) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 132506252353737) (lf 109412288176133265261412394)) (node (node (lf 14832345243) (lf 3457383) (lf 14832345243) (lf 14832345243)) (lf 68723570860061) (lf 48933972287513) (lf 141303419363537)) (node (node (lf 100616656707747) (lf 119858042454056) (lf 100616656707747) (lf 100616656707747)) (lf 5033730115) (lf 68725987057741) (lf 16980484317)) (node (node (lf 12685025453) (lf 123158724870216) (lf 12685025453) (lf 12685025453)) (lf 8560262138234951729288) (lf 9445746396616225063072) (lf 3162383)))) (node (node (node (node (lf 110512261243017) (lf 3277083) (lf 110512261243017) (lf 110512261243017)) (node (lf 62126769446957) (lf 1753174) (lf 62126769446957) (lf 62126769446957)) (lf 7315497035) (lf 131407143297191)) (node (node (lf 31338296188951) (lf 3260747) (lf 31338296188951) (lf 31338296188951)) (lf 66524279021593) (lf 12544182333624451366932) (lf 139104127639757)) (node (node (lf 53330676293657) (lf 3506547) (lf 53330676293657) (lf 53330676293657)) (lf 9298023808194401697964) (lf 123709622493337) (lf 1666398938913718322)) (node (node (lf 97318121824421) (lf 136351522422836) (lf 97318121824421) (lf 97318121824421)) (lf 116561924391109) (lf 9298167940976811344028) (lf 141304359002305))) (node (node (node (lf 1812111379) (lf 3522857) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 128657893703776) (lf 3959873587) (lf 3959873587)) (lf 15906480325) (lf 66527500509225)) (node (node (lf 7969822190145161560200) (lf 3424599) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280873) (lf 103366625961301253300994070) (lf 69826572574767)) (node (node (lf 2886000675) (lf 3441023) (lf 2886000675) (lf 2886000675)) (lf 140200686117051) (lf 51133398278171) (lf 17249018073)) (node (node (lf 1400875) (lf 139650191573046) (lf 1400875) (lf 1400875)) (lf 126458200121538) (lf 140202833862875) (lf 9482770506747171700960))) (node (node (node (lf 10182836931263069331474) (lf 3424567) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 31339772698647) (lf 136355146301546) (lf 31339772698647) (lf 31339772698647)) (lf 53331750412361) (lf 1925227)) (node (node (lf 1946378261) (lf 3440993) (lf 1946378261) (lf 1946378261)) (lf 104466222637226) (lf 66526426882133) (lf 62129856946281)) (node (node (lf 94569275629730) (lf 128653061865496) (lf 94569275629730) (lf 94569275629730)) (lf 11806208974138999439392) (lf 1810525) (lf 8255266907)) (node (node (lf 3020251173) (lf 117660629778496) (lf 3020251173) (lf 3020251173)) (lf 128107132035271) (lf 12986944728738600517664) (lf 3482023))) (node (node (node (lf 47832446984211) (lf 3522881) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136309) (lf 131956429430984) (lf 131407411765419)) (node (node (lf 14832345237) (lf 3359083) (lf 14832345237) (lf 14832345237)) (lf 68723839311917) (lf 66526963769369) (lf 141303419347121)) (node (node (lf 100066833784994) (lf 128654135607336) (lf 100066833784994) (lf 100066833784994)) (lf 13356277955) (lf 105180088500219139439820828) (lf 1720444884832075870)) (node (node (lf 15906349229) (lf 131954818023496) (lf 15906349229) (lf 15906349229)) (lf 50032947060803) (lf 7181459523) (lf 3293455)))) (node (node (node (node (lf 368669) (lf 3277089) (lf 368669) (lf 368669)) (node (lf 106114751766697) (lf 136353804124246) (lf 106114751766697) (lf 106114751766697)) (lf 6241755205) (lf 1071984270166769830)) (node (node (lf 84628054252200188107194376) (lf 3178833) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 101717107974297) (lf 121510599237781) (lf 1135039063399416012)) (node (node (lf 10805813401) (lf 3187075) (lf 10805813401) (lf 10805813401)) (lf 1564735) (lf 136904298930377) (lf 2072789)) (node (node (lf 97318121824393) (lf 105565330604086) (lf 97318121824393) (lf 97318121824393)) (lf 56630687899719) (lf 53332690034775) (lf 141304358904033))) (node (node (node (lf 3422773267) (lf 3260715) (lf 3422773267) (lf 3422773267)) (node (lf 3959840787) (lf 139653010145376) (lf 3959840787) (lf 3959840787)) (lf 5436465223) (lf 132506789404841)) (node (node (lf 1270046982634954770) (lf 3178841) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 136902151184537) (lf 12617996332616565440534) (lf 69826438291535)) (node (node (lf 11208532131) (lf 92369177608216) (lf 11208532131) (lf 11208532131)) (lf 12819325111) (lf 104576584825608357357895706) (lf 16711884985)) (node (node (lf 58827026554915) (lf 117660227125306) (lf 58827026554915) (lf 58827026554915)) (lf 40136939708425) (lf 17114603743) (lf 9482761497348356702400))) (node (node (node (lf 117108257235091) (lf 3178809) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437233557518980268054) (lf 138554572243056) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 62128917192781) (lf 59930565173323)) (node (node (lf 4093911069) (lf 3162467) (lf 4093911069) (lf 4093911069)) (lf 104466155389082) (lf 53332287348761) (lf 13577312605488510992432)) (node (node (lf 1368103) (lf 139648178307096) (lf 1368103) (lf 1368103)) (lf 141300197728417) (lf 51133398294605) (lf 68726792364093)) (node (node (lf 4094009381) (lf 126456722931776) (lf 4094009381) (lf 4094009381)) (lf 128107132035269) (lf 141302345474265) (lf 3227913))) (node (node (node (lf 100615582834835) (lf 3342661) (lf 100615582834835) (lf 100615582834835)) (lf 31339772715033) (lf 5704933395) (lf 129758144315562)) (node (node (lf 1564833) (lf 3309933) (lf 1564833) (lf 1564833)) (lf 95507501207548606221221916) (lf 123709622509781) (lf 9445818464107210014928)) (node (node (lf 1384489) (lf 139649252048936) (lf 1384489) (lf 1384489)) (lf 1613893) (lf 139103322218715) (lf 14093884496544365527102)) (node (node (lf 7449485359) (lf 117661971955796) (lf 7449485359) (lf 7449485359)) (lf 58829979607107) (lf 61029942616163) (lf 3227925))))) (node (node (node (node (node (lf 141841429446674) (lf 3408153) (lf 141841429446674) (lf 141841429446674)) (node (lf 7449468967) (lf 128657088397396) (lf 7449468967) (lf 7449468967)) (lf 129207314784459) (lf 13208364209916567371846)) (node (node (lf 12282159251) (lf 3375433) (lf 12282159251) (lf 12282159251)) (lf 66524816023605) (lf 6107586579) (lf 68726792478765)) (node (node (lf 1564823) (lf 3408241) (lf 1564823) (lf 1564823)) (lf 103916399665325) (lf 136904298930391) (lf 9445818463007429755056)) (node (node (lf 57728185999397) (lf 116560312827956) (lf 57728185999397) (lf 57728185999397)) (lf 1459212463588810818) (lf 139103053766861) (lf 140754603065534))) (node (node (node (lf 1679517) (lf 3162407) (lf 1679517) (lf 1679517)) (node (lf 131953275011240) (lf 128657491050586) (lf 131953275011240) (lf 131953275011240)) (lf 13758980293) (lf 62129454243881)) (node (node (lf 101715094446217) (lf 3375445) (lf 101715094446217) (lf 101715094446217)) (lf 101717107875993) (lf 14832803989) (lf 1957999)) (node (node (lf 123705863938201) (lf 3441021) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956079) (lf 8265118743802991411352) (lf 66527500640313)) (node (node (lf 101716705222793) (lf 123157516910646) (lf 101716705222793) (lf 101716705222793)) (lf 12027736550504854511682) (lf 69825498701903) (lf 141304224686305))) (node (node (node (lf 84672462880915) (lf 3391797) (lf 84672462880915) (lf 84672462880915)) (node (lf 11363446580124630417428) (lf 2064508) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449731147) (lf 136905372803241)) (node (node (lf 120409073885339) (lf 3490139) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 122060287959190) (lf 140203907735783)) (node (node (lf 29139809902627) (lf 109961363914776) (lf 29139809902627) (lf 29139809902627)) (lf 1581121) (lf 121510733373595) (lf 8523849851)) (node (node (lf 129205167038635) (lf 128655343566906) (lf 129205167038635) (lf 129205167038635)) (lf 57730333745161) (lf 1843297) (lf 3227907))) (node (node (node (lf 810733705035423890) (lf 3277117) (lf 810733705035423890) (lf 810733705035423890)) (lf 101167352037526) (lf 123709085556937) (lf 109412288176133265261609034)) (node (node (lf 85837127663781805736280084) (lf 3359079) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064504349) (lf 66526963769429) (lf 132507192107217)) (node (node (lf 56628540203047) (lf 109962437656616) (lf 56628540203047) (lf 56628540203047)) (lf 9445602264933327044768) (lf 53332555767885) (lf 1711436585126035516)) (node (node (lf 12684992683) (lf 139650862661696) (lf 12684992683) (lf 12684992683)) (lf 8560262142083443769540) (lf 9445746397716005191840) (lf 3260685)))) (node (node (node (node (lf 13020446866) (lf 3162395) (lf 13020446866) (lf 13020446866)) (node (lf 62125695688745) (lf 139652204838996) (lf 62125695688745) (lf 62125695688745)) (lf 1679437) (lf 13208364209366475784230)) (node (node (lf 1253401) (lf 3490121) (lf 1253401) (lf 1253401)) (lf 35737953443865) (lf 51132995624981) (lf 139104396091627)) (node (node (lf 1318945) (lf 3391859) (lf 1318945) (lf 1318945)) (lf 106115557138589) (lf 136903762043033) (lf 811091)) (node (node (lf 89464347790445215167578120) (lf 126455917625396) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 112163609419970) (lf 139103322218701) (lf 141304359002361))) (node (node (node (lf 18120032302) (lf 3408169) (lf 18120032302) (lf 18120032302)) (node (lf 3959857203) (lf 139652607492186) (lf 3959857203) (lf 3959857203)) (lf 14832771277) (lf 66528037642313)) (node (node (lf 7969822190145161576596) (lf 3539285) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288703129) (lf 52232775720983) (lf 62129856929839)) (node (node (lf 2617548835) (lf 3359103) (lf 2617548835) (lf 2617548835)) (lf 11732417495893935570990) (lf 1794139) (lf 66527433523256)) (node (node (lf 8560118005452542083208) (lf 131953610063926) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127008023044291) (lf 69825364418639) (lf 141303956250817))) (node (node (node (lf 29139004497941) (lf 3522869) (lf 29139004497941) (lf 29139004497941)) (node (lf 846777897163456660) (lf 138553901154406) (lf 846777897163456660) (lf 846777897163456660)) (lf 100949364644900102929465414) (lf 1117024664621465768)) (node (node (lf 120409073868947) (lf 3342687) (lf 120409073868947) (lf 120409073868947)) (lf 94905178115550791936065562) (lf 1777753) (lf 139654084813030)) (node (node (lf 95119098552483) (lf 123155503644696) (lf 95119098552483) (lf 95119098552483)) (lf 11806208975238779568176) (lf 999920078253801626) (lf 8523833451)) (node (node (lf 128655344107691) (lf 139650460008506) (lf 128655344107691) (lf 128655344107691)) (lf 99135754527527676485861384) (lf 53332690018337) (lf 3350935))) (node (node (node (lf 30238247673875) (lf 3375425) (lf 30238247673875) (lf 30238247673875)) (lf 35737953558581) (lf 123159329734856) (lf 109412288176132714901618730)) (node (node (lf 10805813397) (lf 3506535) (lf 10805813397) (lf 10805813397)) (lf 35738221977645) (lf 66526426865689) (lf 141303419363505)) (node (node (lf 127004935774371) (lf 123156577386536) (lf 127004935774371) (lf 127004935774371)) (lf 6644342851) (lf 68725987057693) (lf 1153060608667254972)) (node (node (lf 15906250925) (lf 1638472) (lf 15906250925) (lf 15906250925)) (lf 8560262142083443769480) (lf 7181492323) (lf 3211535)))) (node (node (node (node (lf 11275534473) (lf 3490077) (lf 11275534473) (lf 11275534473)) (node (lf 62126769446953) (lf 126458199326806) (lf 62126769446953) (lf 62126769446953)) (lf 5436448837) (lf 130857454854342)) (node (node (lf 84628054252200188107210772) (lf 3342667) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 94300641436780481776779288) (lf 12544200348022960848916) (lf 139104127639725)) (node (node (lf 1297071879269613592) (lf 3539315) (lf 1297071879269613592) (lf 1297071879269613592)) (lf 9298023808194401697948) (lf 136903762026697) (lf 2072825)) (node (node (lf 101716168335525) (lf 138550545711156) (lf 101716168335525) (lf 101716168335525)) (lf 1630279) (lf 9298154428528259072156) (lf 141304358969585))) (node (node (node (lf 3422724115) (lf 3162411) (lf 3422724115) (lf 3422724115)) (node (lf 3691405347) (lf 131956428636256) (lf 3691405347) (lf 3691405347)) (lf 15906611405) (lf 13282160193960348811304)) (node (node (lf 1269787) (lf 3473751) (lf 1269787) (lf 1269787)) (lf 136901614280857) (lf 12617996333166656897046) (lf 69826438324327)) (node (node (lf 3422871587) (lf 3473791) (lf 3422871587) (lf 3422871587)) (lf 12953575607) (lf 52232909905995) (lf 17249018041)) (node (node (lf 32438613270563) (lf 105565599039546) (lf 32438613270563) (lf 32438613270563)) (lf 1646665) (lf 15101321435) (lf 9482770506747171700928))) (node (node (node (lf 10182981046451145187346) (lf 3473719) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 34638307680279) (lf 138554169589866) (lf 34638307680279) (lf 34638307680279)) (lf 62128917192783) (lf 61030211084387)) (node (node (lf 4093878299) (lf 3473761) (lf 4093878299) (lf 4093878299)) (lf 104466222637210) (lf 48934106603545) (lf 62129856946225)) (node (node (lf 98967322140834) (lf 131951596797976) (lf 98967322140834) (lf 98967322140834)) (lf 106115557171377) (lf 53332555817045) (lf 8255266875)) (node (node (lf 7315234859) (lf 119859653066816) (lf 7315234859) (lf 7315234859)) (lf 128107668906183) (lf 12986944728738600452128) (lf 3514795))) (node (node (node (lf 1252030384833749010) (lf 3547567) (lf 1252030384833749010) (lf 1252030384833749010)) (lf 35737953558569) (lf 5839167571) (lf 130857723322570)) (node (node (lf 14832607389) (lf 3391851) (lf 14832607389) (lf 14832607389)) (lf 68723839311901) (lf 66526426767385) (lf 132507057660081)) (node (node (lf 126455112851618) (lf 131952670539816) (lf 126455112851618) (lf 126455112851618)) (lf 13624713411) (lf 105181121531399715726917660) (lf 1720444884832075838)) (node (node (lf 8707709976289488486564) (lf 136352864600136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829040083011) (lf 7181459491) (lf 3326223)))) (node (node (node (node (lf 630813) (lf 3178789) (lf 630813) (lf 630813)) (node (lf 132503030833321) (lf 138552827412566) (lf 132503030833321) (lf 132503030833321)) (lf 7315497029) (lf 130857387475110)) (node (node (lf 101715094462613) (lf 3211601) (lf 101715094462613) (lf 101715094462613)) (lf 136901614297269) (lf 14564368581) (lf 1135039063399415980)) (node (node (lf 12953329817) (lf 3219847) (lf 12953329817) (lf 12953329817)) (lf 35738356244535) (lf 123709622395033) (lf 2072757)) (node (node (lf 128104984289447) (lf 109963377180726) (lf 128104984289447) (lf 128104984289447)) (lf 56630687883331) (lf 53332690034767) (lf 141304358904001))) (node (node (node (lf 5570256915) (lf 3309867) (lf 5570256915) (lf 5570256915)) (node (lf 1482805) (lf 1884262) (lf 1482805) (lf 1482805)) (lf 6376005711) (lf 136904835915977)) (node (node (lf 1270064574820999186) (lf 3277145) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 136901614182553) (lf 122610110881991) (lf 69826438291503)) (node (node (lf 11476967587) (lf 98966247473176) (lf 11476967587) (lf 11476967587)) (lf 140200551866551) (lf 104576584816600607743361050) (lf 141303956185305)) (node (node (lf 58827831861283) (lf 119859250413626) (lf 58827831861283) (lf 58827831861283)) (lf 48933703852103) (lf 140202699612375) (lf 3162371))) (node (node (node (lf 117110136283283) (lf 3359035) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437260579116744491030) (lf 139654083887216) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 62128917192777) (lf 59930565173291)) (node (node (lf 6241394717) (lf 3195235) (lf 6241394717) (lf 6241394717)) (lf 1548349) (lf 66526426882121) (lf 13577312605488510795824)) (node (node (lf 56627600613411) (lf 98967321215016) (lf 56627600613411) (lf 56627600613411)) (lf 7121298999747529801888) (lf 68725718605909) (lf 1711436586065690716)) (node (node (lf 7315234853) (lf 128655746220096) (lf 7315234853) (lf 7315234853)) (lf 114912455598217) (lf 123709890896033) (lf 3293449))) (node (node (node (lf 118207768879251) (lf 3162439) (lf 118207768879251) (lf 118207768879251)) (lf 66524279136297) (lf 6107619411) (lf 130857655943338)) (node (node (lf 1826977) (lf 3342701) (lf 1826977) (lf 1826977)) (lf 106115557187765) (lf 119311441764553) (lf 9445818464107210014896)) (node (node (lf 26940786663461) (lf 100067638165556) (lf 26940786663461) (lf 26940786663461)) (lf 46734143692867) (lf 123709890977949) (lf 141304358887615)) (node (node (lf 3154468903) (lf 119860995244116) (lf 3154468903) (lf 3154468903)) (lf 12175256455500821782594) (lf 61029942616135) (lf 3277077))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x282c50e84d11471 0x139c26a8a1294cf 0x27f426d8a0094d3 0x28c2533ca6714d2) (w 0x290a534ca1509b6 0x29ae5228a3f0c46 0x29b613a827b1305 0x29b44ce828712fd)) (q (w 0x136c26f89ec94df 0x284c27889ea94e3 0x188c5044a7194e2 0xa444b04a73940a) (w 0x267253bc99d14eb 0x188c3944a79850e 0x29f6533872c94f7 0x132253fc6230e55))) (q (q (w 0x5bc30d4a81810a 0x2a1615380b29507 0x1cb4311827b13c1 0xddc33b4a878e52) (w 0x1f4e3e989269513 0x1fba545c7ef005d 0x1c01787c3123e 0x2a3e0b28167151b)) (q (w 0x1d82548c3ad0989 0xca43bb4a9385e6 0x2a5e17f82d6952b 0x1a5634b86950055) (w 0x1a5e3f6891d1139 0x1efa54cc93110a1 0x2a6e003889d123a 0x8c3df891d0fc1)))) (q (q (q (w 0x102433e4a9d800e 0x2a863df8006953f 0x1f1601187c50fc5 0x101c0154aa38fde) (w 0x7d4215802a954b 0xaa553c6790cfe 0x1f6c4534aa98b0e 0x1f4442382449557)) (q (w 0x2ab655588b08fa3 0xb5a557c07304b5 0x33c2a64ab18666 0xd042e2878c9567) (w 0x23b648588ec956b 0x1d4547485790ae 0x2ae63c88784956f 0x1e3255dc42b0aa1))) (q (q (w 0x7240074abd8682 0x1e5c3c24abf8812 0x248449888f49583 0x2b0e361867e91eb) (w 0x2b160b786410c35 0xaa563c1c90cfd 0xba4121430d861a 0x240441e4ac9845e)) (q (w 0x2b2e27f84c8907b 0x11fc2d483a10965 0x220e48c88828b53 0xeb430d4acd8fe2) (w 0x2b4648d8934959f 0x1f5c4474ad3916a 0x2b2e1d68aca911f 0xb2c42fc7db10bd))))) (q (q (q (q (w 0x20a648c882895ab 0x133256bc5590ec5 0x24c44974ad98b7e 0x2b7649288a895b7) (w 0x22b456fc8db1099 0x22b2571c24715c3 0xc4401547d78fae 0xaec11181b095cb)) (q (w 0x213e3ec884e95cf 0x154a574c5790a99 0x24bc3bb4aeb8812 0x88c1b44aed8fb6) (w 0x2bc62e084cc95df 0x2bce27e85b9098d 0x2bd6282846d0bd5 0x131a57bc29904c9))) (q (q (w 0x16843bc4af98b36 0x2bf656d884495f7 0x1e1a491c9251245 0x24c44864aff8d8e) (w 0x20ca580c715108a 0xb8c3b147d58faa 0x2c0e14f82649067 0xd9a582c4770929)) (q (w 0x112c3ba4b078446 0xc1416b4b098966 0x204648f88109617 0x2c3601780bf0fde) (w 0x2c3e3bc844d0eed 0x21ba407c91d101d 0x183a588c8511262 0x2b443bb4b138d6e)))) (q (q (q (w 0x202e46d880a95a3 0x131a58ac69b0055 0x24944234b178b66 0x2c6e22087749633) (w 0x24ba58ecb1910e1 0x2c644034aab9556 0x2c8656d88d0963f 0x1de2591c3ad0c2d)) (q (w 0xcfc16b4b258b4a 0x2ca60b88618964f 0x22aa595c33104c9 0x1f4c4244b2d8fa6) (w 0x2cbe19c8af68fa7 0x1c1a58ac6991629 0x1f4c3b14b318d32 0x20c648d88309667))) (q (q (w 0x20d259ac6bd0ee9 0x33c16e48358fb2 0x2ce61ba83b2966f 0x22a6454892511a5) (w 0x221e4738931110d 0x1fda473c2e90599 0x233c3e7c02f0f9e 0x2cee1568aee8fef)) (q (w 0x2c6a59ec2ad160d 0xe743034b1b887e 0x1fcc480886a967f 0x1dd2435c02f065e) (w 0x24c44584b419556 0x2d1655684b29687 0x12ca45ac91b1169 0xc943bc4b4795a6)))))) (q (q (q (q (q (w 0x20ba5a5c5a51693 0x1b14560482f924a 0x2d3e56d8920969b 0x5741334b518ebe) (w 0x2d56192877696a7 0x1cb2446c90b1119 0x1d445a44b5784f6 0x2d6e143872c96b3)) (q (w 0x18625aec22306c1 0x140c2644b5f8c76 0x20be417884696c3 0x2ca423c51f0bd5) (w 0x1e225b1c2b90256 0x16245544b658672 0x3ec08383649553 0x131c1e984cc96cf))) (q (q (w 0xa24008809c96d3 0x27bc319897096d7 0x10cc1c94b6d9486 0x142c28e8a1296df) (w 0x27b428389ea96e3 0x141c50a4b7196e2 0x186a5baca3116e7 0x16443514b7782ea)) (q (w 0x1e225bcc4370056 0xa841314b7b8676 0x2b961898ae496fb 0x2a525bfc1710361) (w 0x1d8c49087db125e 0x9418a4b818e8e 0x109c1c94315862e 0x2474448431786ee)))) (q (q (q (w 0x1dee191877a9123 0x2e0e1fe83f91539 0x240a5c2c03f017d 0xbc36087f5119a) (w 0x240e02882448d83 0x12ca5c3c2f30ec5 0x1f045504b89873a 0x2a8626787288f83)) (q (w 0x11dc5c5c0510925 0x2e3e146872c971b 0x8a5c8c59b0bd1 0x190c30b47e18fc2) (w 0x2e5617083509727 0x912582c0511609 0x1adc5aa4b97809e 0x10541ff4b558e9e))) (q (q (w 0x96a1ffc66f0cd2 0x2a8c017466f845a 0x1f0e48f87c29547 0xef625c83bd0131) (w 0x2b4612c8ad110a9 0x201642889311009 0x1cc428c31f04b5 0x2e6e24087c09733)) (q (w 0x182a5cec6b70c11 0x117c3714b9f873a 0x2e8e22f86da9743 0x1dd25d2c23504b5) (w 0x1adc3034ba78b4a 0x2eae20685509753 0xd443ecc7d910e9 0x2eb6206855290eb))))) (q (q (q (q (w 0x124a5d7c1730c35 0x1aac3ba4bb188ee 0x2ed65a188449767 0x12425dbc59d0ba5) (w 0x1a9c3804bb988ee 0x2ef610b86dc9777 0x12da5dacbb50489 0x229c03987db1162)) (q (w 0x2f0603984b6977f 0x17525e1c6350e5d 0x23442ea4bc5822a 0x12dc3edc8b10fb6) (w 0x2ec2458c073022a 0xa4c3964b45968a 0x22cc492890e978f 0x22e446d88589793))) (q (q (w 0x2f362778bc69797 0x1cba5e7c0850165 0xa8c0594bd189de 0x246c4754bd3810a) (w 0x21525eac93511d7 0x2f5e49a88559236 0xc945a48bd984b2 0x2f7622f85d297b7)) (q (w 0x58c3044bdf89ca 0x2f8602882468c13 0x29ea5f1c4e91789 0x2b340174be589ce) (w 0x2ece3a78bb2959b 0x2f1a5f3c4e70e51 0x1a9c3c34bc789ea 0x2fae116824297d3)))) (q (q (q (w 0x13c45f6c62f0e51 0x1aa42f7860697df 0x2fce49188d297e3 0x1dd25fac5d50ec6) (w 0x2fe63af8bf7969e 0x19da5fdcb4f0ec5 0x24c44824bfd8d9e 0x90a482c6db125e)) (q (w 0x732497c92d109e 0x2d0c4684bff8282 0x20ce3a6883291a3 0x30063a682e90ec5) (w 0x2eb2601c8f50cd1 0x1d7a602c00b019e 0x2362603c7490d06 0x2c842ea48d991b6))) (q (q (w 0x1fc63f8802e9643 0x2ade12d8ab704b1 0xc94604cbcb04b5 0x302e03982791782) (w 0x1dda606cb470ee9 0x2b7c1224c0f8646 0x242c48448ad915a 0x304649b86e115bf)) (q (w 0x2f72609c16f0c31 0x23b445b4bdd89b2 0x305e2598607182b 0xae41af4c19873a) (w 0x30763a787769837 0x307e00580451759 0x216a610c8ed0c0d 0x13fc548485b90ee))))))) (q (q (q (q (q (q (w 0x222e48d888a9847 0x2022610cc21126d 0x24e43ba48099236 0xf32612c8b911b6) (w 0x1b243c244b18962 0x22ae48d88aa984f 0x30a63af8b2d0921 0x2e9a615c7470ebd)) (q (w 0x1e3c3c24c2d8e8e 0x30c60488bb0985f 0x200a619c22f0485 0xbc03b87f31202) (w 0x1c545e484b29007 0x30d61bb840c9793 0x13323f6c91d0fd9 0x17143c44c37820e))) (q (q (w 0x30e261dc3431873 0x8b44cd4c398682 0xd0c3c44c3d845e 0xeec1dc85d2987f) (w 0x243e48787148777 0x8d4620c31f04b1 0x10c42374c4384ee 0x311e0408264988b)) (q (w 0x13445dc4c49866e 0x189434186da9897 0xaa626c45f0d52 0x1dda627c58f0b22) (w 0x308638687111842 0x314603984e10971 0x15bc3b180dd0ba9 0x1ca2629c92711aa)))) (q (q (q (w 0x30246284c558c52 0x31660b9826a98af 0x1ddc62dc3231339 0xca41664c5d952a) (w 0x5c45be4c5f846a 0x318e0b8826298c3 0x1a7a43fc91d10fd 0x2a9a34ec69d0052)) (q (w 0x3ae16e82d501d6 0x1d8434fc923120d 0x1c12633c6dd18cb 0x27fa634c7b308da) (w 0x3340864c6b88fe 0x16fc3c64c6d8246 0x31c609e815898df 0xb52639c59b0ee9))) (q (q (w 0x1a5c0174c758392 0x1adc3ba469788c6 0x192c285874498ef 0x31ee23385e498f3) (w 0x31f63a585590ebd 0x31fe00a85230165 0x2aa640c14105a9 0x4fc0ac4c83802a)) (q (w 0x10c0748068990b 0x21ee48f887a990f 0x1d823e1c7c3000d 0x5bc0ac4c898e8e) (w 0x32365a78c069917 0x22ca632cc650db5 0x2f2c25d4c8f9246 0x8b4039827304ba))))) (q (q (q (q (w 0x324e07f83669923 0x235e484890b11ad 0x241622f89051859 0x242637f84310e09) (w 0x27fa2f0c5e10e0d 0x1a0c3b04c958ab2 0x3a64cc749192f 0x11fc25940c98192)) (q (w 0x23343f44c9b8b56 0x32416b47e98046 0x327e1bc83b0993b 0x912650c0e30489) (w 0x8a027c04f05f6 0x1d7c17d82f90ada 0xbec3b14ca38ec2 0x1e22653c56f194b))) (q (q (w 0x7a40e64ca98b72 0x1fb63f6802e9957 0xaa656c1c705a9 0x17a2657c6910d26) (w 0x11fc4fe4cb188d6 0x32d608282d69967 0x8a65bc0f905ad 0x1f8c65186870d0a)) (q (w 0x1ae401787ef123e 0x23da3f1c747194e 0x246c42447ef924a 0xb5a47bc2431093) (w 0x29f45054ca3819a 0x32ee09183629973 0xf9a65ec0150169 0x23e265fc3ad0a0a)))) (q (q (q (w 0x9cc55748f99216 0x330e00a83ee9983 0x31c2662c12506d1 0x31c60d981b103e6) (w 0x17a42f1812b0a55 0x332609e817a998f 0xc6a665c0150165 0x3dc2cc8ccd8052)) (q (w 0x4541428350999f 0x334e0f1822899a3 0x5343df891d103d 0x1efe2f885f3000e) (w 0x321261ac4271869 0x1d1c3bb4c8583ca 0x335e3a38a9299ab 0x2d6a54ac7531529))) (q (q (w 0xa8c6244cd989b6 0x31fe15f8c7e9893 0x1dea589c5ef1625 0xa345e8477b8ea6) (w 0x336e26f8c5497a3 0x1a3e3c7c7000d 0x1f2c00347c98f92 0x1e3e680068f97)) (q (w 0x8a3e6c7e70045 0x1fac01147e58fca 0x1f9e3f9802e8047 0x39a017c7f5005d) (w 0x226421140e7902e 0x113e44d844e8847 0x12223f5c8a30911 0x238c2fc4489914a)))))) (q (q (q (q (q (w 0x1fd647085f88fe7 0x17e240bc8e50bf1 0x237c2fc489991ba 0x226e48987148bf3) (w 0x1c52451c90d0e29 0x245438a48a59222 0x1c5648b871491bb 0x22e2211c90b0845)) (q (w 0x236c46348b991b6 0x39e46d80e6918f 0x2032227c8db089d 0x21dc432480d90ee) (w 0x21de49888c090cb 0x2182451c9311145 0x24944614861924a 0x230e492890e9183))) (q (q (w 0x209a452c91b1149 0x247441b4827923a 0x21a648e8868906f 0x1fea44cc91d1131) (w 0x247c41047fb923e 0x20e648f88389043 0x23ea449c91f1125 0x247c2fc48db923e)) (q (w 0x1f7648c87dc8bf3 0x208a3fec9190ff9 0x24643e348239232 0x1fae48c87ea8f8f) (w 0x22523fac9190fe9 0x24043e448959202 0x1f3648087cc8f93 0x1f7a3f3c9010fcd)))) (q (q (q (w 0x23343e547df919a 0xbe466802e8f97 0x1a416c86d1059 0x21b4011400790da) (w 0x21b61988b0a8047 0x964466cb11069d 0x8d418f827702c6 0x454147835484ef)) (q (w 0x19dc0f4867e851f 0x2386204837a91bf 0x238e4d482ab12a1 0x1a92472c6310e55) (w 0x256247dc67711be 0x240651c8a1d09ba 0x252a485cc011319 0x19e2486c4db09ea))) (q (q (w 0x1d344df490f83c6 0x22c13249118e96 0x284c271894e9227 0x1cc4d2490d921a) (w 0x15645124915929a 0x28c427a8950922f 0x246e3418a409233 0x240248ec6311489)) (q (w 0xe2c1f44901921a 0x256427989f6923f 0x13d44a349259472 0x13dc4a7493193da) (w 0x2494498c93109e2 0x2c2e5e5825c924b 0x2f2e385870d096e 0x33763a68747139d))))) (q (q (q (q (w 0x337e37586f30ced 0x290a670c3290ef1 0x2d244cd491b9236 0x2ecc4d64ce3936e) (w 0x316a672cce1135e 0x267262dc77919c2 0x338a673c3230652 0x17bc5ce4c5b98b6)) (q (w 0x1d2c3a48a26973b 0x33a608a85d699c7 0x33ae3a68749138d 0x19da676c63b0c2d) (w 0x32bc33c4cef995e 0x13c44b34cf18392 0x9fc49e4cf392de 0xa544a04cf58502))) (q (q (w 0x2a8a67accf512c2 0x3aa67bc45d08ae 0xb8c1a740eb8392 0x15645154cf9863e) (w 0x8d412c4cfb9472 0x28842ce8a2e99fb 0x16945084cff947a 0x16ac5094d018b42)) (q (w 0x33fe67f8d011446 0x26fe3a98751137d 0x34064af827512c1 0x340413f828b12fd) (w 0x340e19189da9a03 0x34164b2828b1305 0x3414148828712bd 0x341e23f84b69a0b)))) (q (q (q (w 0x2a2a684c8930801 0x206408b4d0b9022 0x343e40d81169a1b 0x2894518859d1429) (w 0x100444a881c9a23 0x1f3440e4895822e 0x200a68ac1171a27 0x17cc1d14d178656)) (q (w 0x21e443f87c11a33 0x1c5c523487f870a 0x34763e388129a37 0x230a685cd0b0179) (w 0x105c43f4d1f845e 0x124c248804d0772 0x21f21b8c371087a 0x9da003c385000e))) (q (q (w 0x134450a4277842e 0x21fe5018a31087b 0x236425983710ba5 0x348e05d8a9c9a43) (w 0x2a8a692c06d04c9 0x1c745234d278656 0x85c141834e9a53 0x34b642a8cfc9a57)) (q (w 0x27a2697c7d91275 0x27b2698c4d109b2 0x34ce6988a0109a6 0x22ac45a8d211149) (w 0x134423b89351272 0x100444887e09a43 0x294c22f89f29a6b 0x121c2428a8c9a6f)))))))) (q (q (q (q (q (q (q (w 0x2e760b18b9c9a73 0xb9469dc14b0485 0x34fe04282649a7b 0x85c1a74d418546) (w 0x3516145872c9a87 0x351e61181091595 0x176a22cc4590ba5 0x12144614d49822e)) (q (w 0x131a6a6c5f51a97 0x35462818d4f810a 0x28926a9c63513dd 0x121c3e34d558b42) (w 0x2e2e2748b8a890f 0x355e22f84f30ba5 0x1f026accbdf12ad 0x10026adc47b08fa))) (q (q (w 0x1c5c5224d5d8876 0x1445718b8a9abf 0x35861b7838495c7 0x1cb26b1cd5f148d) (w 0xa2c5018d6589ce 0x8bc69e4d6792e2 0x1f126b4c28b1a7b 0x358a2b3c56b0ace)) (q (w 0x24ea6b5cd291ace 0x35ac5184d6d90ca 0x35be36186169ad7 0x26326b8c5f31519) (w 0x35b41664d6b9ad6 0x2c361018b0c9adb 0x175a6b9c28b1489 0x1c745014d75822e)))) (q (q (q (w 0xf3e00883ce9aef 0x7041678035017d 0xb326bcc8111072 0xd926bdc24501aa) (w 0x35dc5234d7d81fe 0x3606411814c9aff 0x8bc17380530489 0x361623b84b69b07)) (q (w 0x9126c3c1c50cf1 0x36260288cd1163a 0x362e23d85f51149 0x363636d81830dbd) (w 0x363e15e82a51281 0x36464ef86ab13c1 0x364e52186ab1481 0x174a6cac6b113b9))) (q (q (w 0x1cb45224d979636 0x366e6a789b09b33 0xe0623d83810921 0x15326cecd651489) (w 0x2b3c4f74d9f816e 0xeb42644da1947e 0x36960428da38a1a 0x26d26d3c8ad1761)) (q (w 0x28826d4c9e7063e 0xb846c44dab88ee 0x1de40368af89b13 0x2be6429893304b6) (w 0x1f0a6d6c1410395 0x28d223dc47b08fa 0x36126d7ca370d56 0xe043e14db18b4a))))) (q (q (q (q (w 0x18ec59143818fc2 0x264435589929b67 0x1fb41c08a8a9b6b 0x365e2d38d968703) (w 0x206418c80d1022d 0xd8c1b387ed03da 0x1dd42e9810f0882 0x34fc4b544418baa)) (q (w 0x36e662489a89b6f 0x36f64a88dbb93b6 0x8bc174824500a2 0x249c42483230652) (w 0x36e26dfc5691802 0x36fc14489510652 0x37066dc89509b7f 0x25c41918dbf13b5))) (q (q (w 0x16bc5a38b349b7f 0x371622584b29b87 0x226a584c5af1611 0x36fc5184dc791da) (w 0x1342494dbf9ad6 0x51c23d4dc988fa 0x14c6e5c2490926 0x2a2c4088dc9017e)) (q (w 0x2124455822f05d2 0x37362b48c01124e 0x9146e7c04d017d 0x366a6e8c22f1b06) (w 0x2a2c4088dd104e2 0x299c27384e912b2 0x14bc1748dcd099e 0x300449388490916)))) (q (q (q (w 0x4c40a64d9b8ad2 0x166c6cd89709b9b 0x143c6a74d9b8b4e 0x375602982489ba7) (w 0x924249813108f5 0x2a2c40a80bf00a6 0x22ac2978dc90fce 0x80c16689271092)) (q (w 0xba4117885f0596 0x2b6c3bc85a70eee 0x375e2b48c011242 0x229441e86630381) (w 0x37440a3848d102a 0x8bc6198d3d048a 0x275241ec2031092 0x36e44ce8dd99ba6))) (q (q (w 0x20f4138828312a2 0x20f6493852f05d2 0x1d14358864512ed 0x37441d6826d12e6) (w 0x259c3f38815098a 0x1394274883d12d6 0x169c6cd8dd7099e 0x1de459282030b36)) (q (w 0x2b6c16682cb0eee 0x249c490884910be 0x8bc17485691802 0x3744166483d8a5e) (w 0x249c490884910be 0x2b544224d9b845e 0x1f8456acd3d03ae 0x30043b085710ae6)))))) (q (q (q (q (q (w 0x1f9c3f688151b36 0x1f826cdc22f05d2 0xb342b88dd1101e 0x21846c18d3d1802) (w 0x24d449988491246 0x8bc1748d9b161e 0x2fc02682489ba3 0x198c0e0801d0296)) (q (w 0x217c16682cb0276 0x249c4908849114a 0x20f45184dd7845e 0x35ac1638cdd1b7e) (w 0x45c2ec483d9492 0x20642d38dbf9636 0x235440a880f0fce 0x1cb45054ddb926a))) (q (q (w 0x2a2a6eec59b1aa2 0x24d446a881b1b7e 0x75c5c282ce9b7f 0x376c6ee8dbf0f8a) (w 0x218c191832b045e 0x62c1e380129bbb 0x212c3ea818b831a 0x52c69e81db02d6)) (q (w 0x1f9c3e68005166a 0x20543ee88290fd6 0xca401f80bf1026 0x14244403f8656) (w 0x1f3441f81c10002 0xfc16781d70fd2 0x8bc2e487750fc6 0xba43b08ca70656)))) (q (q (q (w 0x24d44318c010ada 0x146ee89a8800b 0xba43b08ca70652 0x2fa002cc010ada) (w 0x9143e68035102a 0x1a3201fc22f1a7a 0x1fa454588fd0d66 0x4e40b543c78f8a)) (q (w 0x20a43f38b350316 0x4e640988150fba 0x1fcc3ee86050315 0x62a244c02f0fe2) (w 0x205c3ef882d02d6 0xc2448b350fe6 0x76c09c80bf0002 0x1f5445183c70296))) (q (q (w 0xba401f884b108a 0x1dd41958329045e 0xb3c0eb83c68273 0x17243ba87e30272) (w 0x14bc11780051b32 0xba43b08ca70656 0x24d44318c010ada 0xec25b4005942a)) (q (w 0xb3c5a180bf0906 0x1f1469e81d7108a 0xcac1178ddb1b7e 0x4e62d288630646) (w 0x34f40c5c1471539 0x136c52243c79866 0x1d84653852f0272 0x4e6600856d05d2))))) (q (q (q (q (w 0x2542244c4db0e59 0x2912002c139000a 0x160028d9909ea 0x19743ba844f1271) (w 0x18ac1d287f30fc6 0x2a2c39584db09e2 0x15c0018039114a 0x17242e88a4509ea)) (q (w 0x1f3444087ff1b32 0x9140a387c50fd2 0x144248c331a7a 0x300465387610ada) (w 0x16195822f05d2 0x229416786650845 0xc01c8035070e 0x21f46bc80570d0a))) (q (q (w 0x1f9c3e78a8b0ffe 0x8bc17485a70b9a 0x4e627884f50656 0xd44528663059d) (w 0x1ffc6bc80570072 0x343a1c3c7e71516 0x114c35c85d71af2 0xba409c8775070e)) (q (w 0x13d4191832b045e 0x169c58d85d68273 0x1f1440d8a8b022e 0x13d4191832b0272) (w 0x20dc35c81c08273 0x1f843ba82cf1516 0x15b42e4803f0f8a 0x217c494832b0272)))) (q (q (q (w 0x24ac46c892115b6 0x51c11782451a7a 0xba449388491866 0xe9604280b08273) (w 0x268465c8d4f1291 0x24c461189528847 0x108c4d48a151aa2 0x13d426d84cf0b36)) (q (w 0x175c58d86968847 0x15bc06d84f10846 0x4e43158631003e 0x14bc6cc8a450e56) (w 0x248456d832b0652 0x2124122892b11b2 0xba41178005124e 0x25246e989fc800b))) (q (q (w 0x23f434641399342 0x197c0e044238fd2 0x114e38c8a02889f 0xfdc34285f50ccd) (w 0x2a2c3e387c51af2 0xba42d387730fe2 0x121fbc32b045e 0x354450e45d188a6)) (q (w 0x1762331c59b0b4a 0x52c124469788aa 0x20f46b985d08fbf 0x17466b582c719ba) (w 0x15a3f1c2210e0d 0x1f9c1c387ff0002 0xcc24184b6870f 0x20f422985d08fd7))))))) (q (q (q (q (q (q (w 0x1fce26d8db68ba3 0x259449e82a30e5a 0x205c27a872c902f 0x2584191831d102f) (w 0x35444b5482d8652 0x1162440c59b0b4a 0x23642ea44598ada 0x17444b849319256)) (q (w 0x2b561178ad48ba3 0x32e635d86b50d19 0x2124430803f0599 0x1ddc687c9351266) (w 0x1fa454588fd1972 0x1d842b68ad50f8a 0x169c11782e91802 0x1ddc0258b0c9973))) (q (q (w 0x2b6c12282cd0596 0x249c490884910be 0x169c11782e91972 0x329c3e9804e9ae7) (w 0x25242878af89b6f 0x32e46b989fd1246 0x36fe297822f0b4a 0x3004166856d007d)) (q (w 0x24cc424892310c2 0x36fc3bc8ddb926a 0x36fe297822f05d2 0x2484424885f1af5) (w 0x1de26bdcca7124e 0x30042b68cb91a1e 0x32e6297822f05d2 0x204c3fe8d7300ad)))) (q (q (q (w 0xb343bc8035017e 0x212442f8adb048a 0xba465c89271242 0x2e3a65cc52f045e) (w 0xba46bd4d0f89ea 0x377665c8d7b845e 0x1c644d8866312b1 0x377e38c8a448cc7)) (q (w 0x33745018ddd0516 0x1c644bc4ddd858e 0x30042e4872d1bc3 0x1ddc01a8b0c9bc7) (w 0x2b6c12282cd0596 0x249c490884910be 0x8bc17485a71bc6 0x36043f24b0d9af6))) (q (q (w 0x754098856d1bc7 0x21846198c010596 0x24d449988491246 0xba46bd8b0d0ef2) (w 0x220449e4b0d845e 0x22066f08d01051a 0x401a814d0491 0x15c6e682489bcb)) (q (w 0x378414681d71bca 0x75c3f287fd1046 0x1d8416682cb0ada 0x248c4308c01194e) (w 0x1de449a89331092 0x37744b48b0d1102 0xba41638cdd0ba2 0x20f4297822f1ad6))))) (q (q (q (q (w 0x76c41781928ba3 0x23220c9c14b1a7a 0x272417c5750f9a 0x37c071804f163e) (w 0x1d842108193105e 0x27611782e91802 0xb34122884910c5 0x2b5441780d901c6)) (q (w 0xba460087610842 0x17445184193845e 0x168e2d18a8a8ba3 0x2fa2e8c5d11491) (w 0xdcc546403b8076 0x1fb440c483d888e 0x10442eb8881822e 0x111c33083731a6a))) (q (q (w 0x11e43ba8539114a 0x9140288a250b42 0x2b6c46c8d831a7a 0x2484495884910ee) (w 0xba42b48c01124e 0x280c191832b045e 0x2c365a7877895ab 0x15642d08b1f9802)) (q (w 0x2c3c1018d9a9a6b 0x217c56d82cb0eee 0x27fc2b48c011242 0x8bc1748ad51a6a) (w 0x27bc6d28a3e95ab 0x18ac4a889a9142a 0x1cac26d84f509e2 0xca45228dcd8e5a)))) (q (q (q (w 0x1fb406d8d0c9bbb 0x37966cb85d51a1b 0x2b5656a87191bb9 0x337456a8d351449) (w 0x28c42e882c71ad6 0x205e40b896e95ab 0x229429c81331079 0x25a241ec479009a)) (q (w 0x205c4bc883d0e32 0x2b6c61982450eea 0x24844b0884910ee 0xca41958323124e) (w 0x168469a8c01063a 0x2b544b7896d0ab2 0x35ac17482c719ba 0x175a40bc5d1045e))) (q (q (w 0x207420081170822 0x2e43e787e7112e 0x1dd4223866106e6 0x2b6c46c85390a76) (w 0x248449588a510ee 0x11e42d08c01124e 0x8bc5058a2b19f6 0x15a464a4ad58656)) (q (w 0x166c6e98cfe992b 0x134469f8a109bbb 0x275c4a68ddd0882 0x22526f3c9ff134a) (w 0x12442ea85d3082e 0x254469f89a8912b 0x2e444a84d1142a 0x14ec223866106e6)))))) (q (q (q (q (q (w 0x8bc23c88a50a72 0x22562d088ab063a 0x229431f86031409 0x27f423f8d31097a) (w 0x1d14132806d010a 0x274c4a48441099e 0x16843ba88951342 0x21dc56d88d91bce)) (q (w 0x249c490892b116a 0x1d6c56a8c951802 0xc7411782c719ba 0x346425e46038656) (w 0x1fc468b87c31106 0x111c1b980bb1516 0x136445285390a76 0x110469f8a1d08fe))) (q (q (w 0x21dc56d88d90eea 0x249c490892b116a 0x26c44f189591802 0x33743ad8a2b19f6) (w 0xcac18e822f058e 0x35ac2e886030cc6 0xa0c138828b0512 0x180c38c881704da)) (q (w 0x9c413685d11ad6 0x205c14482830516 0x2d3c60046039462 0x377464a8b1e8cc7) (w 0x2694515894d0e32 0x220e1638cdd1a6a 0x28043bc855f0cc5 0x28e44a787191bba)))) (q (q (q (w 0x180c4418a23134e 0x3374138828b0512 0x205c2e882c71ad6 0x1fb442e82968c07) (w 0x14e4220844709ce 0x1dd413684791716 0x1fcc22042978b42 0x1684136828d127a)) (q (w 0x37844b2896f12da 0x2b6c46c829712d2 0x25844b288ab10ee 0xc8c49389211256) (w 0x300418e83290656 0x25bc4b685591a6a 0x33743ad88170c06 0xa5e2e882c71ad6))) (q (q (w 0x17521fac3f50a71 0xa5c52440918122 0x110640e8116852f 0x1746171811506a1) (w 0x2a8a301c42508dd 0x174c6cb82eb0836 0x1de419587630ebe 0x1fce065800e8cc7)) (q (w 0xf3214bc2971319 0x2a2a40bcb1b0896 0x75c165485d8656 0x3522441c2eb0ec2) (w 0x6d433c489599ee 0x25be1178d8892db 0x2b5611782e7172d 0x70258fcd010e59))))) (q (q (q (q (w 0x345e5458b979072 0x328268cc4210f89 0x21c2650c22f05ce 0x10c0334d3190c2) (w 0x1b404c404381d2 0x17546cb888081d3 0x35ae67b8d749a93 0x12f26bac1050aa1)) (q (w 0x15c00180330746 0x378605c853a9bbb 0x344a6f3c2e119a1 0x17542e9811708ba) (w 0x156e2ad8de09a27 0x3a6f0c4e71405 0x359c5224de9875e 0x3732694ca311a52))) (q (q (w 0x32e26b3c75319c2 0x35ec2458753000a 0x28942458753000a 0x34a46b385a1000b) (w 0x34b265ccd651406 0x25844b989270c02 0x24f46a78c231802 0x1cac2678cf30b92)) (q (w 0x25ac2cd872d1a1e 0x20b459287770ef2 0x32e46b289690ea6 0x1564002482d9a52) (w 0x20b449989231802 0x25c46b28a031a52 0x20b61458970800b 0x165228a31000a)))) (q (q (q (w 0xe3a4b9cd750a95 0x1f7a65cc37507a2 0x1de23efc22f05ca 0xb846954cf38646) (w 0x1f12695c3231a53 0x34b61448ad51a7a 0x35aa6b3c50b1521 0x2a2c3f38567103a)) (q (w 0x1aac6bc8a8a8acf 0x3540a385a10d6a 0xb343bc8777161e 0x2b6c1228c331a7a) (w 0x21c4437884910c2 0xa0c10b834f10e6 0x290c4ed832305c2 0x1d4c11787a50f46))) (q (q (w 0x1e9631f8b228f47 0x291a6b5c4770965 0x25c400282970f46 0x25be142896e8f47) (w 0x373652186b1147d 0x7026f5cbdd13dd 0x9246f6c2cf028e 0x7411780db01a6)) (q (w 0x37c63f4883e9bdf 0x174a6f9c5591801 0x10026facc0117e6 0x11fc452853906e6) (w 0x175422f845d09f2 0x37bc440445d8bae 0x22fc41c889308ba 0xfda22ec7e710ba))))))))) (q (q (q (q (q (q (q (q (w 0x1b7a025c04b028e 0x84c345884b15be 0x13e642e8d271a5a 0x22fe109868b0db9) (w 0x7026fbc1810dc1 0x37e600080350fbe 0x12ca6fdc7190009 0x16846b94dfd8902)) (q (w 0x1d4c11782891b6e 0x2b2401f8dec9ae7 0x24cc42488611bdb 0x1acc41f8775126a) (w 0x1a0c3458d270fd2 0x15b42b485591412 0xcac1748c010ec2 0x1d4c11782891b6e))) (q (q (w 0x9140288a029bff 0xa246ff89271092 0x280a6ffc2e9045e 0x2822700cc010ad2) (w 0x15b42b48d270d66 0x282435983869c07 0x38160298a02870f 0xe1e1958753070d)) (q (w 0x1f0a703c6b31485 0x381c42e8d791b16 0xba41958387009a 0x38143a98775045e) (w 0xba41178849048a 0x156441e8a02870f 0x91469e8147070e 0x21dc42f832b1592)))) (q (q (q (w 0x8bc17489271092 0x1d4c4908adb0eea 0x15bc70143879c02 0x381c2b38a42907b) (w 0x380e44085d48acf 0x1dd4191832b0acd 0x11ec42e4e058ea6 0x1d4c27288170926)) (q (w 0x22946b08496902f 0x21ee455887b08f6 0x205c43d8e0710b9 0x9240c38185028e) (w 0x280c702801f00a6 0x212444588ab107a 0x1dd411782e9124e 0x23643a9892115b6))) (q (q (w 0x1faa0c2ce011256 0x27f42418ddd09b2 0x1fec4428d3f00ae 0x1acc358885d0f9e) (w 0x15a44d08a091292 0x1fae1958329063a 0x117c4fe84831bb9 0x22142eb8d3f00ae)) (q (w 0x21743e788810ff6 0x28244a486b30d62 0xcac194831d1342 0x369452648178646) (w 0x26bc4ab89f51436 0x63a41ec6b30d7a 0x84c36c81b702d6 0x4c23182cf0d62))))) (q (q (q (q (w 0x1f7441485d7017e 0x1fc444088111142 0x139441e885d0f9e 0x379440b804d09a2) (w 0x840a587df0fd6 0xba41178185003a 0x20c4191832b0652 0x217c49388b51092)) (q (w 0x1d4c4908adb0eea 0x4e700892b11b2 0x28245d986b308b9 0x2124191832b045e) (w 0x21720c2c7530eea 0xdcc33080211a12 0x229429c85671c0e 0x1c940c284790ab6))) (q (q (w 0x21dc42f83230656 0x8bc493892b11b2 0x1d4c4908adb0eea 0x38041c380130ab2) (w 0xca41748dff1b1e 0x172c27c8a088027 0x1dcc2d3856d0ad2 0x1d4c11782891b6e)) (q (w 0x91469e804a830b 0x212447c885f1592 0x300449389291242 0x36dc2d082e9030a) (w 0x12e3a9822f0512 0x4e20c2c7d30489 0x1341fb43878ad2 0x91469e8d83028e)))) (q (q (q (w 0xba42d087531592 0x1b84521445d845e 0x51c23d84930b9a 0x13e612481870302) (w 0x26bc4ab8dd31435 0x4ec24688a48acf 0x23e419183f7112a 0x249c49588d91252)) (q (w 0xb3c19587e7103a 0x20442d0804d017e 0xba402985a710ba 0x3004490885f0ea6) (w 0xdbc24843f7845e 0x11ec3e385cd114a 0x1a2c10981b70dbe 0x14c05f82cf07ee))) (q (q (w 0x204422e84f9009a 0xcac3a9885d0fe2 0x2b7c45587730b4e 0x248442f892911f2) (w 0xba460089271092 0x16842d28567045e 0xe1c09c83290b36 0x4c2cd85a50096)) (q (w 0x240a009c3290f5e 0x34fc4ea404b8512 0x37620dbc2ab09a2 0x372c6f2859b0b4a) (w 0x25140db8d9710ba 0x212456d88d90096 0x249c490892b1156 0x274c67385691802)))))) (q (q (q (q (q (w 0xc7419583230026 0x4e1748753045e 0x8bc6db82e91bb5 0x1f4c60041b78512) (w 0x6dc6b98778870f 0x38020dbc7531a6a 0x1d4c3bc89331246 0x9c46bd8dbe87ef)) (q (w 0x1d4c69a89ff0272 0x6dc1fb85a50b36 0x2fc0a38dd48273 0x20546eb847d08f6) (w 0xbc3f38a8b107e 0x80c16689271092 0x8bc490885f0596 0x248456d8777036f))) (q (q (w 0x4e42b48c010407 0x34d417483f70b4e 0xa5c6fd80130ea6 0x164b887a3000a) (w 0x2e5a009c92310a5 0x28c209cca8b0d56 0x8bc6f64005800a 0xa5e3f4883f05d2)) (q (w 0x84c31984610dbd 0x15cc69388bf0d16 0xcac3f6889d0ae2 0x1176424824487ef) (w 0x2922227c13b089d 0xe646fe447b800a 0x13e646c85d688fb 0xe3a23dc47b1319)))) (q (q (q (w 0x353a2b3c377084e 0x30443bb456d8a1a 0x2ec40488d848b97 0x24e445588b511b2) (w 0x30c46c24091926a 0x1d822e6c8b51156 0xbae17585d78d16 0x172e35a820f0b95)) (q (w 0x2a4236cc28b11c9 0xb846a147a38a0a 0x1f7e6a789d48fbb 0x116c36d841f079d) (w 0x26a3f5c7731a4e 0x34b408d845b0962 0x1ad43f38a8b103a 0x1d4c2d787eb0eee))) (q (q (w 0x26e56a80111a7a 0xc8c3ee8d2f0ef1 0x18d4395411b8ea6 0x1f9e2848d4e8963) (w 0xd8a3f5cd4f1339 0xb9c6ea481785be 0x157454e42e7845e 0x150429c80bb0172)) (q (w 0x290c36c8a44907b 0x21ee2f788c28db3 0xf2244ac311189d 0x223c42643c98706) (w 0x4ac151836295ab 0x304635a8776972f 0x1dda618c7530656 0x227423042c98592))))) (q (q (q (q (w 0x346c36c89709a13 0x46e141811a9a5b 0x27e23fbc7f70b61 0x21742e54d2f89a6) (w 0x1f722e5c7531516 0xa1448147dd8646 0x350e09585e69207 0x24b26b0c7d711b9)) (q (w 0x21dc29c4d7390ca 0x15c46934d7b9242 0x30041758d8f8ae6 0x196c3bb4db78ea6) (w 0x62436f4dbf8596 0x4ec16741898db6 0x125c0268d79017e 0x2044117801f082e))) (q (q (w 0x14c2698dca803f 0x21741178d2708c2 0x1b7e19587ed113a 0x349c17381871bed) (w 0x30c45878d9a830f 0x30c26cdc75315b6 0x8bc6e8803f1ada 0x30c201fc2e90ea6)) (q (w 0x1f144328a8b1276 0x14c42b18565059a 0x1d4c1178c0105d6 0x36da432c5ad05d2) (w 0x14c6934d6d8fa6 0x12e41ce87f49bab 0x6ec05f803b0006 0x229443082cb059a)))) (q (q (q (w 0x30c449a8933116a 0x1f943e288151516 0x15cc2b886830f9a 0x8bc600876105d6) (w 0x80c23b82e90ea6 0xd8c0f682268077 0x51c09a818c8407 0x1acc36b86d51a2e)) (q (w 0x217c56d82cf0eea 0x36442588450faa 0xcac3a9822f1942 0xa5c2af8452826b) (w 0x24d4499884910c2 0x4d469386b30eea 0x1a2460082eb0656 0x1d4c17487610d06))) (q (q (w 0x158c69c83f4826b 0xd43e28d790f86 0x20e40e082cf01aa 0x2ecc0a386b31516) (w 0x2b241228d3d0eea 0x212442f887715b6 0x8bc09a89271242 0x4d619582e90ea6)) (q (w 0xca409a82891b79 0x2fa08dca430236 0x229209ac02d1bf2 0x51c09d8249091e) (w 0xefc24a418d9092 0x18342e584610772 0xc02688990c4e 0x1ad40ff88a5017e))))))) (q (q (q (q (q (q (w 0x4d40c681c11ab6 0x20fc44f84530abe 0x1fa43e287e1102a 0x1a2434180d90f9a) (w 0x1d8417582cb059a 0x23ac49188611802 0x24d449988ab1092 0x171c521811b0ef2)) (q (w 0x46e1748753045e 0x36fa09ac80d1175 0xfd63a98863126a 0x350a2e5c04d078d) (w 0x1b5e2aa8d030f62 0x340c3d881230bcd 0x1f562cd8c010aaa 0x15c414b8d8b078d))) (q (q (w 0x13469e8d830abe 0x8bc1748849048a 0x13ec2d58d78878f 0x1f0c45e845b1b16) (w 0x21743f68d270702 0x22ac19587531636 0x349c2d682968feb 0x1fd46c686890d06)) (q (w 0x34f40a3804d078e 0x12c6c18ac9048a 0x212456f885f15b6 0x1f5449389291242) (w 0xba43a9822f0b8e 0xa5e3b9832b0e4a 0x1b7a00fc021003d 0xfdc2308633117e)))) (q (q (q (w 0xcac3f6889d05d2 0x17dc02687c68043 0x105c00f84971b16 0x16c423b88a50042) (w 0xfdc42e88ab0ea6 0x8bc17488490ee6 0xcac3e788cf0fe2 0x116c27d8490803f)) (q (w 0xb9c3e24021882e 0x18cc63388bf0302 0x16ac23c802108c2 0x1fb444e88bd003e) (w 0x62458d885d07ee 0xa243b9832b0ea6 0x8617488491156 0x339a0c0c59b0dad))) (q (q (w 0xc8c4a88dc10fbe 0x7c0c341898652 0x1dcc2cd81890b5e 0x1a2c34488490512) (w 0x248442f8adb0042 0x1f54493892915be 0x7e2e38725052e 0x14c6f780b901cd)) (q (w 0x16b442e8d271072 0x1a2c3418181003e 0x171c4a880210d12 0xa2419587250ea6) (w 0x24a456f892b052e 0x21244908adb10be 0x114c17487d5124e 0x26a00fc11b1486))))) (q (q (q (q (w 0x21244458adf15b6 0x249c49489211012 0x16ac3198011013a 0x1d4c4a489fd13d2) (w 0x12c56a83cc8137 0x2dc44a586330022 0x133c2d78449087e 0x36dc5968380813b)) (q (w 0x34f40a3804d1b1e 0x8bc6c18ac9048a 0x2746b6832b05d2 0xba426783230136) (w 0x1a246ea40e7845e 0xfdc45f80211b96 0x212456f885f15b6 0x249c49489211156))) (q (q (w 0x2746db885d0c66 0x39c1448949128e 0x148428985070a3a 0x171c3b9801f099e) (w 0x46c39282e9045e 0x2d3c0c9401f9486 0x863a985ad161e 0x39e3a988650325)) (q (w 0x30c43bb81470271 0x2b6c5648d3d0596 0x249c490884910be 0x171c01080e70273) (w 0x861748753045e 0x3742073c8710fb9 0xb63a9802d0b5a 0x15cc2b8855f007d)))) (q (q (q (w 0x366a0c0c0211802 0x6020c3cc010abe 0x4e40108187108a 0xba43a9822f005a) (w 0x36441740218042 0xbac43282cd0d12 0x248c4308c010ec2 0xb61748753045e)) (q (w 0x25446e087eb13a9 0x18341ce84608273 0xc44c86270dc2 0xb340c681ff017e) (w 0x22944308adf0596 0x24d4499893711d6 0x2a2c35a820f1862 0x228409c85af08ee))) (q (q (w 0x8c3e287e1102a 0x15c42b986830f9a 0x30043b082eb10ca 0xba43a9822f0b8e) (w 0x9c414484530b36 0x1b8a09cc0210506 0x13ec319818f078a 0x52c34582130922)) (q (w 0x17e40e0816b06de 0x22f441488a50276 0x16ac29884791072 0x6dc54587ed0fe2) (w 0x1ddc58786ab0d62 0x2b6c16582cd1862 0x22ac4188adf10be 0x4e449389291242)))))) (q (q (q (q (q (w 0xba43a9822f0b8e 0xa2413884530e4a 0xb407340218042 0x211401f402d8136) (w 0x61c2af85710ae6 0x16ac0db403f9802 0x2b6c02587771296 0xfc49389211092)) (q (w 0x133c3a9802d013a 0x2482016c22f05d2 0x16ac01d403f95da 0x25244a58947013a) (w 0x133c3a9802d0512 0x141c28e822f05d2 0x7c01085210a26 0x171c36c811b1486))) (q (q (w 0x1ca200fcd2d08f6 0x4cc0a6402189be 0x1acc1cd8c0c805b 0x4c40ea81c08077) (w 0x2762778b8e8137 0x17b2073c01f12e1 0x1c0a08dc3650dee 0x11e429d41338442)) (q (w 0x2c54094811a8273 0x2f4208dc7a70ede 0x177c4a887070c42 0x8841b083650546) (w 0x26a408d876d189e 0xc8c18e87a713b6 0x254208dca470652 0x5ae4ed89a9172e)))) (q (q (q (w 0x313c0c0c46b0bd9 0x25441888ae50256 0x27419187a713b6 0x2d4236801a830f) (w 0xc6407b80f30bda 0x4ac151836703da 0x27944ad87b30313 0x46c04e81871366)) (q (w 0xc8c194831d058e 0x39c23d8d7f148a 0x61e2d58a148237 0x63652284cf1a89) (w 0x46a0c7c5ad0ee9 0x287208dcd1b031a 0x29120c9c4f709c2 0xeb450a41b78e56))) (q (q (w 0x18ac27183ef147e 0x2914395872d0c42 0x12c44f7420f8512 0x83a14bca450427) (w 0xa2400b829708da 0x1ecc0b5820f811e 0xca418e80e708f6 0x5ae19189db0646)) (q (w 0x5aa14bc6c30c31 0x16b459a416b831a 0x39c107847a85cf 0x83c0c48950841f) (w 0x1ecc194831d1352 0x46c3ad816b062a 0x634073847b058e 0x5ae00a83ec8237))))) (q (q (q (q (w 0x6260b882a9035d 0x63624083990971 0x83e12d820504b9 0x157c1228ae10925) (w 0xa7c131431985d2 0x3dc214802a86df 0x17921c0c54d0aa6 0xb8c13b439981f2)) (q (w 0xb5c0f382dc8737 0xf1e3e88852878b 0x17b21fbc4d71719 0xdd41da445b88da) (w 0x13ee23683ee88c3 0x135c02888ad0929 0x155c5c545ad88ee 0x216c38a45b188f2))) (q (q (w 0xe7c1d08a8c8bbf 0x18ce32283f08bf3 0x4430588870799 0x182a36bc39d0c5a) (w 0x9435146d9982a 0x1d43e346df804e 0x1b8e0b185f104ba 0x2e2a37bc2950e59)) (q (w 0x134423b8bc1155a 0x1f4645189208ee7 0x1e223eac1030aa5 0x17523eec3350f36) (w 0x23445ef47df9152 0x302a3f5c4771712 0x2ed45e047f589ae 0x202623b84d700a2)))) (q (q (q (w 0x3142414c39d17e1 0x1cfc2f248319172 0x166c2aa810f0bd2 0x2e242498b6b08a2) (w 0x2d0c3eb880b079a 0x212c422884d111a 0x188402884d708ee 0x26241cc39d0022)) (q (w 0x1d1c5c34135826a 0x221e3618db290cb 0x96244cc753181d 0x16745ee489f864a) (w 0x22fe2da8788917b 0x131a01dc5af0075 0x3845d848cf8a1a 0x10645dc48d181ca))) (q (q (w 0x1e4c3c24419882e 0xd4c06e834e951b 0x2b8626a8bb095ab 0xb52576c4790925) (w 0xc1416a4b1b85fe 0x2dc6028831896d7 0x152a5cbc67505b9 0x2e5c2a94bb58b86)) (q (w 0x219c17e4b97819a 0x11e45b842fd8f9a 0x20c6418885890cf 0x2dc60398c091781) (w 0x1fb25f8c2751ac9 0x15c43af4c0983fe 0x303626a872c9817 0xb5a5aec7a916b9)))))))) (q (q (q (q (q (q (q (w 0x1de429d831d016e 0x175a607c5a10ea2 0x1ae43f645d785f2 0x345e0ba861e982b) (w 0x1d82696c1750c31 0x19143a24d39830a 0x16ac5df4d3d8f5e 0x2efe23c84d7171a)) (q (w 0x14426b88ad1719 0x2d0c40583bc915b 0x16b41228845109a 0xef623b84d700a2) (w 0x249c249870b170d 0x91442688490fae 0xbcc028856909d2 0x213618d82d68faf))) (q (q (w 0x2e36137831f1729 0x62a5cac10f0159 0xbcc1a7418b8296 0x1d442d58bda9a8b) (w 0x16ac586886497b7 0x3512586c7470abe 0x90c12c8d6d82fe 0x24ec42488550fb2)) (q (w 0xc94116826f126a 0x15542f34d7985e6 0x3636275872c9aff 0x363e4388923170d) (w 0x18626cdc74b170d 0x1b143de4db78c7a 0x36fe2b48c009b7b 0xbbc12181d9069d)))) (q (q (q (w 0x34ee1778d3a83b3 0x124a5cac06d1729 0x1d8a6e0c4790abe 0x37462af8dcb8e96) (w 0x21ea5e0c4d71781 0x43c5c84dd78e92 0x37660198a9c9723 0x90a0fcc1f9069d)) (q (w 0x7e26edc137025e 0xce43c341f9840a 0x1d343b042058f3e 0x379649188709bbb) (w 0x319e10b82f318cd 0x37b60428509162d 0x37be15180851655 0x37de3c686eb0f11))) (q (q (w 0x1f1a130c2610999 0x6226fcc5f10be6 0x167425b41898c82 0x1e443c44dfb88fe) (w 0x1d442d587789bff 0x1f5c3898b8a9c03 0x45404b4e058ad2 0x38262d584b69c0f)) (q (w 0x2d4a37dc6fb0365 0x1adc60e4b5380da 0x382623f8e089c17 0x13322d7c5af1669) (w 0x17042634e0d8766 0x11fc2ce84b29c1f 0x18f45944e11873a 0x385636487869c27))))) (q (q (q (q (w 0x1d121c3c3871591 0x2341324e178c8e 0x386e28e8d3c9c33 0x3876150833118c5) (w 0x25e25b8b91012d 0x112625c8449096d 0x2e46236863b07d5 0x72a3b3c2f30ecd)) (q (w 0x7440fb4e1f83ca 0x388e213840a9c43 0x1dd2712c5190159 0xb62713c7510b56) (w 0x37f2714c0f701da 0x9dc4c04dfd86d6 0x263c4bf89931306 0x15ac2ea4e2b92be))) (q (q (w 0x9bc12c4e2d8226 0x22a45d84e2f845a 0x38c626880531c5a 0x17b2719c3ab001d) (w 0x2a2a71ac46d0f66 0x7f63bb8b0f03fa 0x1f6439685cf06a1 0x172439645cf925a)) (q (w 0x1c1a2e4c5cf0ec6 0x38de3d485cf8446 0x1e5471cc5c516f5 0x115406e8aa29c77) (w 0x115622c85d30baa 0xbe419788690fc1 0x14442f1432f85d2 0x13ac397486988da)))) (q (q (q (w 0x14e406c8d0a9c7b 0x16ec26245418a82 0x121a685c3ad0a0a 0x3dc0154485890a) (w 0x32c2a64487886e 0x1f82720c5c11c7f 0x1d7c3b1868905da 0x7ee0fd8c1085db)) (q (w 0xc1e18383090055 0xd3a184c1c90cf9 0x2e744e34c118fb2 0x1bfa721c99b139e) (w 0x11841f84e458446 0x8d46e34e4787de 0x392e5ea87769c93 0x15a44838923180d))) (q (q (w 0x37941a84c4d989a 0x23b449b8c2c9c9b 0x30a63418c289c9f 0x992728c0cf05b5) (w 0xd3a0d0c26b0342 0xa242d64e5383b6 0x3956204854a8b5b 0x1d8272bc325155d)) (q (w 0x2c2272cc74d05c6 0x3712584cb4315b6 0xf1c72b444d889a 0x9e402882f3045a) (w 0xfcc34086769b8b 0x15c41c184909cb7 0x397e2b987629cbb 0x2e22730c26d0e59)))))) (q (q (q (q (q (w 0x2d2a731c47f0b56 0xeca732c8b5126a 0x16845ac4e6786f2 0x24d445a8d8496b3) (w 0x36c62688db09cd3 0x1a5a702c2851c09 0x11841f746978b4e 0x323c61544618c66)) (q (w 0x169423b85690966 0x39b65f98c2a9cd7 0x30aa737c3750725 0x2fec3bb4e718ad2) (w 0x19e00580669ce7 0x2d7a660c22d1981 0xce45be4b5f8d8e 0x39d600683b096fb))) (q (q (w 0x1e1a73bc64b07e1 0x1b143cf8e79866a 0x14640328cbc9cf7 0xc7c5d24e7d8566) (w 0x39fe0048068974b 0x19e2740c16d04c5 0xc947174e838392 0x3a1e17487609d0b)) (q (w 0x2cd2541c3b11505 0x9cc12245a78b4e 0xba469c4b3580a2 0x1d1c5a54e898e9a) (w 0x21414e82669d17 0x3a3e19f82629d1b 0x174a748c5a51765 0x2faa749c5a10ab2)))) (q (q (q (w 0x312a5f5c2f304de 0xca467e4e958ad2 0x1de418e8af69d2f 0x387e09f8e1e9d33) (w 0x187a227c1d7089d 0x1d4c62f461f8d92 0x33863a98ce098bf 0x20a2173c75105cd)) (q (w 0x1d3474348298c4a 0x2ea62f78ba89d0f 0x156a6a6c7551a99 0x138c37b455b8eb2) (w 0xbae3a682ea8def 0x1f5a69dc2831a75 0x1d4c67947d7850a 0x31763a98c5c99e7))) (q (q (w 0x1b5a404c2731011 0x8bc43346d789c2 0x33963a98ce490cf 0x34d2002c7710009) (w 0x1d344414d358e9a 0x39e11f80e69107 0xc622e6c4d70b99 0x1d246144319845e)) (q (w 0x7e3b8801e9853 0xcba08dc17d0235 0x11e441e432f85f6 0x164c0138594907b) (w 0x165611688088b27 0x12404c2791cad 0x1dc40734005847e 0xc6623c831881cf))))) (q (q (q (q (w 0x46a00fc17d003d 0xbcc197411b847e 0xdc63878370865f 0x1d7a41ec7591079) (w 0x1f5c4a04e57992a 0x2342634e9b933a 0x3a7e00a81b09d3b 0x131a750c0150365)) (q (w 0x141c2dc8ea3820e 0x31366268a409d4b 0x3a963cc8ea51951 0xfb41f7842d0725) (w 0xf1c5574ea7876a 0x124c2aa8096878f 0x216456e880b1172 0x135c1398aaf10a6))) (q (q (w 0x8b423b807300a2 0x202e15e8362812f 0x5da754c1b50cfd 0x3aae15482dd0282) (w 0x381a756c0f30635 0x131a703c051050a 0x10cc2cc4eaf8106 0xc5c2a9854b01da)) (q (w 0x3ace21284729d63 0x152c076842f0b31 0x154a75aceb30aa6 0x3ae62638eb78202) (w 0x3254500855f1445 0x25447028452992b 0x1c6c518898d13b6 0x131c3cd80831d77)))) (q (q (q (w 0x289275ecd1b1156 0x366e4c689db1b36 0x174275fc1070f19 0x249a760c279063e) (w 0x1c6c3cd8d9b1d7a 0x366e38c8d1b192a 0x3aea75ec1070f11 0x270c60089271156)) (q (w 0x19d42aa82dd131a 0x20c08086cb0a9a 0x1e6c68d871b0efe 0x131c75e8d9b1d72) (w 0x3ae601285989b37 0x366e2638d9b1d7d 0x3aee1f383790769 0x260c4c082e31c55))) (q (q (w 0x3b0e3e8875e9c57 0x9bc4284ec588ee 0x2ede2688bb69d8f 0x1032548ca911b35) (w 0x8d44bf4d9b8852 0x1c6c4c64ec99302 0xfbc1ba8b6e9d97 0xaf415d80170c66)) (q (w 0x11b428e8d3d0bc6 0x111c3604ecd8c8a 0x1de43ba85390412 0x33ca360cadb10ee) (w 0x13447354ecf969e 0x2a462858a909cd7 0x11a768c5070989 0x6ba769c0890196))))))) (q (q (q (q (q (q (w 0x2d3c72c4ed582de 0x42c1324ed79132 0x2d3c5a44ed98212 0x3b6276dc7471856) (w 0x1d1c5fc4edd854a 0x32c62c800e97f3 0x1ce439985e29dbf 0x3b8e03d800e9dc3)) (q (w 0x3b96194823504bd 0x32f2773c6030df9 0x69c00b4ee9857e 0x39b42e941a788c2) (w 0x1c1437f84510d02 0x39b6083804688c3 0x1dba775c089001d 0x8842358c4f15ca))) (q (q (w 0x313a776c6ff0dfa 0xda2099c76d0266 0x19243834eef8442 0x3bce09585ea9de3) (w 0x85617a8215069d 0x391217ac827103d 0x192474f481f8f66 0x3a7e081854c904f)) (q (w 0x3a7a77ac55f1855 0x22c1354ef78216 0x2b3e3218ace9df3 0x153277dc6410c31) (w 0x101c015857f018a 0x3bfe1bc840a9dfb 0x385e15d87af1c2d 0x3c060b1862d0c15)))) (q (q (q (w 0x28b2781c1cb0cf9 0x28ba782c7470ea2 0x3c167828a650e96 0xaa783c5810aa1) (w 0x562784c58b0b1a 0x2c00483930052 0x32d60858cb49e17 0x154c786c10115b1)) (q (w 0x3c4653587289e1f 0x133c3698f138e4a 0x3c5e08382669e2b 0x3c663c3810b0f09) (w 0xfac1f38523002d 0x1fec40d4f1b8c7e 0x3c7e6f28e589e3b 0x11c2790c4e30e59))) (q (q (w 0x3c8e2f385eb085e 0x2782792c27b0e55 0x2fb2793ca5f064a 0x166c3c44bed89d6) (w 0x3cae1538d3e9e53 0x29fa796c1f102b1 0x13543944f2f850e 0x16142c0802a9e63)) (q (w 0x2f3e1538bce9e67 0xb5c0e380c70055 0x3b2c5224f3585aa 0xbf60f082fc9e6f) (w 0x3ce651c85571455 0x3cee4b8862b147d 0x2b5e297891115ad 0xaa729c1e11ca5))))) (q (q (q (q (w 0x39f2181c3030602 0xec430d4e7d821e 0x16362c68cae9e7b 0x2df279fc1e7039d) (w 0x10846ec4f4182e2 0x7641228ddb01c6 0x96412d8b871526 0x212442a89230fb2)) (q (w 0x1ddc49a89331276 0x3766179826f045a 0x3d0e2f680ff0bc5 0x3d1614982811339) (w 0x3d144a2827b1281 0x3d1e3c98ca89e8b 0x90a185c30b1959 0x2ada58ec34f163a))) (q (q (w 0x2ade42a88a50be2 0xd445c3810f1afd 0x32b61798873124e 0x76c0fe80df1a31) (w 0x35141a88cd7170e 0x1d1c4398927126a 0x17c46ec41fd85e6 0x18163a383250c0a)) (q (w 0xbd60b482f50299 0xd3c12181d902fe 0x2a920bfc2f303f2 0x7662a6854b018e) (w 0x14fa0fcc30f0619 0x20c5b1430d8abe 0x4845e7453f802a 0x14fc4ed827b1352)))) (q (q (q (w 0xa446dd453f802a 0x27bc29f897104fe 0x133c2758a151462 0x1cac3948f3117ce) (w 0x2c941a585d48a7f 0x24ac56d88d9181a 0x15a43a385a51242 0xd345908b24954b)) (q (w 0x1d8c60685a50692 0x136c3a38569154a 0x2a960b882668693 0xf225b1c33b0f0d) (w 0x1aec60a43c98832 0x305623b8bc88d77 0x4bc0ff81d505e9 0x7562db8efc825f))) (q (q (w 0x13320ffc33f0f19 0x248c63e42f58b8a 0x6bc0f582289a33 0x367a6ddc1b11aff) (w 0x376641982cd0aaa 0x2a9277ec7bd0f11 0xa6c6314f498536 0x3046608892c9e97)) (q (w 0x1e2a7a6c4091e05 0x13327a7c6c70f3e 0x3d462e2808d0c2a 0x8927a9c8230fc9) (w 0x3d5638286fd03de 0x3182045c08b0999 0x3d5e0b882a11e2e 0x2a927acc33105ad)))))) (q (q (q (q (q (w 0xcdc1354f5b8542 0xbcc1a84f5d811a 0x13bc27589469ebf 0x36de3638db69ec3) (w 0xd0c7b1c08104d1 0x32a27b3c2a71ecb 0x35cc1664f698686 0x3db61748e871ed7)) (q (w 0x23462c8de905e9 0x185477c42f58686 0xbd41a1808b0f1a 0x157c5c3408b8b8a) (w 0x354e6a9897085eb 0x1e32633c68318cd 0xfaa7b7c3430b7a 0x2e46914f71862e))) (q (q (w 0x3dce0a9824e9a47 0x211a7bac6c90f19 0x54476a484788da 0xfac212837a9dab) (w 0x11e45084f778712 0x15425dccbb90922 0x18f40d84f79986a 0x10cc2f64f7b8446)) (q (w 0x1ecc0c04f7d885a 0xa34314872e8303 0x3bce3d98ef29eff 0x41c7c0c10105b9) (w 0xac2038cee9f07 0x3e1e21b86769f0b 0x276220dc41b05f9 0x2a4c3af89d30ad2)))) (q (q (q (w 0x3e2e2b48c289f13 0x252a7c6c5691461 0x3e3e50989fd09d2 0x3e4626884d7129d) (w 0x3e444a484dd1401 0x11dc50a4f8f9f1e 0x3e4e2d28a309f23 0x1aac4824f959492)) (q (w 0x3e5e3948a44920b 0x3e5c7ccca691489 0x29a43944f9b8c42 0x3e567ca8a149f3b) (w 0x28e27cfc6211f2d 0x28527d0ca1d0b4a 0x3e2c51c4fa39f26 0x3e2e52d8a551416))) (q (q (w 0x3e963a3874914b1 0x28f450784d11441 0x29042f78a3e9f4f 0x286c2d28a369f53) (w 0x169451d4fab94be 0x1c0a7d6ca65143e 0x3e5a381c2250f72 0x1ca45314faf94ce)) (q (w 0x290435b8a3e9f63 0x3406680872a9f67 0x34143954fb5948a 0x295a7dcca451f6f) (w 0x1ca27ddc7470e9e 0x2ea27deca4514e2 0x285451f89ef073a 0x3e345014fbf9482))))) (q (q (q (q (w 0xf841e884c49f1b 0x26f423b89ba9f83 0x239e11788e69f87 0x28845288b9f13f5) (w 0x287426c8a389f8b 0x270a538ca7113ee 0x13545224fc788f6 0x3f265018a151f2e)) (q (w 0x3eec5324fcb8b66 0x3f3e00f89949f9b 0x3f4666e87531399 0x3f227e6cfa51f99) (w 0x2f545ce4fd38c42 0x28fc52089a91c16 0x3d143954fd592e2 0x3f6648d8a469faf))) (q (q (w 0x276a7edc22f1319 0x12fc1d84fdd842e 0x276c179898c9fbf 0xf441ba83909fc3) (w 0x3f965f38a309fc7 0x3f9e1ee842d0729 0x3f1a7f4c4e71461 0x246c3b04feb8e36)) (q (w 0x287423b8f8a9fdb 0x1ca45338a0b14c2 0x1d5c52b4f8b94ce 0x2912675cceb139a) (w 0xe7460a4fef9fca 0x3cc427589ea982b 0x29b453c4ff18e52 0x26c413789e294db)))) (q (q (q (w 0x33c0074a6d94da 0x13945094a798aa2 0x3fd63208d169fe7 0x7da60bc477182d) (w 0x30d42a5415782ae 0x3fe63908fc69fef 0x3fee4c682751351 0x2662020c041001d)) (q (w 0xb327fec9b504ea 0x26227ffc22f05c2 0x400e4de900181ce 0x272c4ca822f0599) (w 0x36d66da8998a00b 0x401e26f84d513d1 0x40264f484df13f9 0x272c5318fcf12f1))) (q (q (w 0x271472189629f9f 0x402e08084cc9c87 0x25ea7b6c22f1ed9 0x295c4d98a4f173a) (w 0x5fe6ed817ea01b 0x376e4d4828112a1 0x283450f8f3114c1 0x42c18b87d4a01f)) (q (w 0x40c61a8552a023 0x297413b897aa027 0x27344d989e5149e 0x405e023800ea02b) (w 0x40660a981f9049d 0x404677b84a32021 0x406e4e1883313b5 0x407617482e31305)))))))))) (q (q (q (q (q (w 0x405280fcd730595 0x40c80b501585c2 0x13544a55021820e 0x1ca47e7502389de) (w 0x301c4c84fcf94ce 0x39c4c350259326 0x287a813c9bb141e 0xaa814ca0d08ee)) (q (w 0x11ec4e7502b8afe 0x40be20487d4a05b 0x40c64e58c011329 0x3002715ce2b132d) (w 0x407e3a6901d203e 0x2ff2819cc2d1379 0x1b3c33c50358a86 0x131281cc1c7206f))) (q (q (w 0x33044ad503b8b7e 0x40f650f89971366 0xe3a809c10b2025 0x3fec395503f8c92) (w 0x10cc2518392a083 0x293435b8a52a087 0x1ac43558a4a94a7 0xc7c4ed4a4b94a6)) (q (w 0x41164e189a914a7 0x152c2da85bf1f79 0x18842b3838f0866 0x280c7988a14a08f) (w 0x412e3908fc8a093 0x2dba826c9011f2d 0x1e742f1904f8af2 0x40ec7cd50518b6a)))) (q (q (q (w 0xf841ee905107a2 0x160c5b74f9ba08e 0x273419189e4a08f 0xe3c219854aa0a3) (w 0x3e6c7fc50538ace 0x41568298eb10c92 0x2c5a681cd031385 0x413c7fb505789fa)) (q (w 0x1adc54a5055a0aa 0x27345278a571366 0xf841ee85e2a0b3 0x26a419489c2a0b7) (w 0x273419489b2a0bb 0x25642748a0aa0bf 0x2492830c9191472 0xecc522872916c2))) (q (q (w 0x4047fc863d1f7a 0x159c1c783911e0e 0xc5c6ba49258c42 0x3fe4831cb6f1f7b) (w 0x41547cd89250c92 0x252c26f8946924b 0x41542db89249f37 0x152c38e8316924b)) (q (w 0x419608084c8a0ab 0x26a2833c71f1f8d 0x268262fc9c318be 0x1c747de50698652) (w 0x24947ded04720aa 0x3b2661e8ec8924b 0x41ae80885c31bed 0x3a836c74d1385))))) (q (q (q (w 0x170c3c5506f9b0e 0x19443618676a0e3 0x41bc01550738ace 0x27647e88ba6a0eb) (w 0x272a5d3c9e713aa 0x41d283bc47b1f6e 0x1c0a83ac0c50196 0x4242db804720de)) (q (w 0x25cc20390750a9a 0x188482d90768e07 0x416c2db9076a0b7 0x1c8425487030dd6) (w 0x41cc1ee8973062e 0x1bae83589250c42 0x19242138d7520a5 0x1bae82186eb207e))) (q (w 0x38d2381c2e9059d 0xf847fc8d758246 0x101c18b8567207e 0x1bac835892512e6) (w 0xc944cd46eba086 0x925936e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1008898684031033397),(3,2804229396314603143186),(9,3121463),(15,8855247873136459685929),(16,66527433515081),(17,224855228514332),(22,1315105519970877477),(23,27179728942),(29,314473646385345361274032742473),(31,1715941285204705342),(32,106663500767381),(33,98966449619093),(37,93090424327064095132295193),(39,93091900048575593386844185),(51,878300893853974677),(69,140203236450487),(72,948291390012129210737680359449),(75,5192853994419858785923800360198169),(77,1342130966160039973),(78,66526158168089),(100,106665178579099),(115,1080956278068961333),(116,84630378686081857726087176),(117,1071985916682657955),(141,76775939702581303783628841),(151,459390804176461861),(153,633901773564607949992860713153),(154,103668635911126749116792840),(156,104576584825608357357985818),(171,584364524697841972512619298978),(181,70125667436420724566597785),(191,435612607472192712366031549903601534386215),(192,72846082657525256110481568),(194,14056689230934203318292),(195,117656267776091),(196,9187518980837935972488),(197,22972025781609006702493714),(198,12617969311018197213206),(199,14093884496544365502543),(201,1117010361305341977),(208,1049443179064270998),(211,338961285152716275955341551984706929959064),(219,16643850296),(234,1058469622188695724),(236,8670969634721742938284),(252,112163139592373),(253,14093884496544566485039),(254,126941897095516477280682037),(255,1148548761762881719),(257,633897842784590576046870692000),(258,1148550412104114359),(263,11437233557518980341782),(265,109959283408937),(266,96718677764131257546375213),(304,8191322751511396016295),(315,34155954726159423440871465),(327,96717644530287597978984473),(331,1085496718383702182),(356,115457101795691440183402539),(371,1720444883556851791),(373,1711436585461309485),(374,960756323050554002803826057260),(378,114852565098897387008041013),(382,32946032777861764011687964),(385,112163139592379),(387,112162871140533),(388,1062978718233223331),(389,1139539911093215405),(390,856692290618761535677872554010),(394,1135012671898730676),(395,14228742341),(396,309512516130751096919064748052),(407,37781736051816680814714926),(420,38388007003771790749769793),(439,1121500773102297254),(440,841829151022691322067925131317),(448,999919526484476058),(451,4612100382032457539620),(460,8302034753247350751387),(461,37783101291024319775170601),(466,65289927187904617560309896),(477,106389051217826614434390085),(478,1764780107389483911016690844114966),(482,104466155413658),(483,1764723158218520291320311362822164),(484,6896831385342657482399632679575622),(487,812120101089506725772176728089),(506,1039908020416364322709259640882),(507,12544200349122673680409),(511,60154260306527267293853995468885344298),(524,12544182334724164427853),(525,32946217245302501107204124),(529,4132561623149539852316),(542,117654254461013),(544,1801475037535109144),(548,12617969311018801291286),(550,12618072894360322195535),(551,1342132618984276011),(553,2039892),(554,58488567355925535639292487640816140332),(556,106390084249006641569701961),(557,77380144799410672119652512),(558,15532428756830967447572),(560,348489191548201950221914901586512551051352),(573,1144037462735388731),(574,12617996333166656823363),(578,218259165700130),(579,130306960498860),(580,66526963753016),(600,66525352886313),(636,15827743316089871400992),(637,72846340934460285912662152),(671,84120760549461),(672,57491585504429490480546450961665998866),(685,104575662488404121520398365),(691,13624737989),(694,999917328266616985),(710,8892398125847408255189),(713,1135030266232520916),(714,28412966877251568434323481),(721,1765464386619236398),(723,14093884496543895789647),(724,12618036867212637823055),(726,215427259018350417844965285913),(727,14093884496543895707727),(728,12544222869319833788441),(740,2535603294399629575351016874278968),(741,419242000635677957816804003973085987569685),(742,127242910916704578211946521),(743,77380144848956864553558185),(744,792319407653467451461401509913),(747,14020088513050473570349),(751,1400686560898859058),(752,633898146602654643770208157857),(764,3800421131387498938386),(769,123159329726664),(770,314474552710824718271183757351),(772,108202919607636519910039593),(783,1148547113099509926),(793,75264524574546076341141640),(817,4259959620605676836575634327325539451248533532),(823,11437260579666835972118),(842,139104127639708),(843,106390158035979637269012512),(846,138554573168874),(847,3121521),(861,213863535337579),(864,68623971450507169120554039951802196050),(875,255045269985462691974577700889),(876,12654934865557425012774),(879,138554371817629),(881,65969227092849154427492348360124604450),(885,5111781311226195039894378896703674),(891,66526292287513),(893,636374026533547846395690778760),(897,777464128104353065301918957594),(906,1945622115810689074),(947,14020088505352482988085),(953,240188780772717486579110027289),(957,14093884489946221781051),(977,1040455223880638665),(978,1121527164602867913),(991,3800475159739217780754),(992,213859441066002),(993,216058464321554),(994,216059135492124),(995,218257487577106),(996,220456510832658),(997,222655534088210),(998,220457182003228),(999,27448164398),(1000,1715938534814793778),(1001,3121461),(1002,122060489179327),(1003,37782510914149167374155801),(1004,3547457),(1005,12654903335411828588576),(1006,1148554809076883643),(1007,12581116359116990382112),(1008,213310356422684),(1009,77380144848956864553558189),(1010,217708402933788),(1011,1013431976378949785),(1012,222656205258780),(1013,2292167330180651074162833566113865),(1014,26105987118),(1015,3416427),(1016,26575749166),(1017,120409543688347),(1018,2576098778688420687774604385992729),(1019,3542202753600629358638),(1021,3219733),(1022,3252501),(1025,2877935295168946298898),(1026,2547993),(1028,93696436884977388666372121),(1029,77380439803184168842821785),(1030,3547417),(1031,3186971),(1032,3219739),(1035,9445602264933326913597),(1039,72846562344937564031951017),(1040,3219749),(1041,3252517),(1043,72845197051658138817970329),(1044,13208377722364716834889),(1046,92367097372725),(1047,29017651170518961221894172),(1048,93997192577841550112251929),(1049,1711436584052072507),(1050,3547433),(1051,3186987),(1052,420630382462007288148842747075461659303961),(1054,7017946483097062294205434597572642),(1059,77380144799411770624311449),(1060,3449141),(1062,623979815249778180857082904730),(1063,3547445),(1064,93694149362606511313272854),(1066,3449143),(1067,2941239),(1069,3547447),(1070,1765480878152605755),(1071,3383611),(1072,3416379),(1074,14020097521897586565173),(1075,309512516130751096919064748057),(1076,77380144799411771899814089),(1077,2877980340513350795310),(1078,1139516821147672730),(1082,15975173135897138233376),(1083,3383643),(1085,15385134055459090219058),(1087,123159665344601),(1088,2877980331165824024600),(1089,114859537981652103437107245),(1091,1085496718316462281),(1093,3449161),(1094,3481929),(1095,3514697),(1096,3187019),(1097,3219787),(1098,1139534415615500477),(1100,1720444884026400827),(1101,1909593318791725106),(1103,93696436785893249061896230),(1105,1860053722890649650),(1106,1896082519909613618),(1108,2892117),(1109,3449173),(1110,227807264501303328064137478169),(1112,1967626492090138552566260229922841),(1114,3449175),(1116,3514711),(1118,106389641527147773230243913),(1119,1153061707440677054),(1120,3416411),(1121,1878068121400131634),(1123,3514715),(1126,11474167581912007639088),(1127,999917328266371222),(1128,12544182334724164263965),(1131,3023201),(1132,3514721),(1133,3219821),(1134,1927607717301207090),(1135,130857655943341),(1136,1058466322244468931),(1137,136901613240344),(1138,66528037240873),(1139,94905289075240060961857562),(1141,3449191),(1142,3481959),(1146,3121515),(1147,15532428756830967447588),(1148,3481963),(1149,9298240007917838893258),(1152,1117015867252736089),(1153,93090424349585941761245209),(1154,2576175538829722871685562386538569),(1156,9445818464106941358256),(1157,1711466822836650043),(1158,1008923974476701785),(1159,1071986469458288813),(1160,119859250700411),(1161,968378385838825619),(1162,8043600154838470156311),(1163,119855156830301),(1164,123155503849561),(1165,131957099831405),(1166,136347026006057),(1167,65289853509024612403929224),(1169,3416445),(1170,7084387493899240202298),(1175,14056689230934203318308),(1176,14056855885013754511392),(1206,130857723322411),(1207,29319587364915352709799961),(1209,14765744330),(1247,119859250716795),(1317,1080992568865448047),(1321,105557344608311),(1331,1117015867253227609),(1332,123159664599129),(1333,136355549855849),(1334,9150449851756030926901),(1335,864791196093849657),(1336,1117015867253129305),(1337,8855473099851233566804),(1338,6715371514092491055158),(1339,7084369471803746623542),(1340,8117553791814291906722),(1341,66528037625944),(1342,9150593984538440835128),(1343,66528037625912),(1344,972895730301067417),(1345,70126220897290830386372771),(1346,65288746528717261354745992),(1347,8855301913036406325303),(1348,1071986469458452675),(1349,26307313710),(1350,1148557009174143198),(1351,3800380596242677555218),(1352,77078208559968388015382729),(1353,14020088513050138124341),(1354,1720444884026351671),(1355,869299194237984922),(1356,3383607),(1357,185272138743826),(1358,2804202360970796040210),(1359,1062978719374139562),(1360,14563614824),(1361,351322555464122396),(1362,1040432681274646678),(1363,1071985916615409820),(1364,139103053766828),(1365,3137877),(1366,2810197),(1367,93694961032856553415655449),(1368,106115490078874),(1369,999920078253678739),(1370,140203706212539),(1371,69953097987194788570336865873599848498),(1372,1148557009375576286),(1373,1067474072664383642),(1374,140203706269883),(1375,8670956114574864375954),(1376,1148554810352320734),(1377,1085496718316355754),(1378,1121523314097201315),(1379,1071985917487964323),(1380,11363757331797856657444),(1381,1040449725718405270),(1382,21945237550),(1383,1040449724912836774),(1384,314473646274547786197221392422),(1385,3137879),(1386,11806208975238511067165),(1387,14020363234275937181756),(1388,1148538315932745878),(1389,3383679),(1390,3416405),(1391,3481969),(1392,12544330956260780974100),(1393,1967621538214139726163142689194009),(1394,139101912703165),(1395,75264524646595421894131848),(1396,1013431976647631002),(1397,1058467972921188506),(1398,12544200351321898524692),(1399,77380144655277889710006432),(1400,120410953269398),(1401,1148541614467752086),(1402,77380144799411771564171424),(1403,869299193969549462),(1404,8438017250200515007395096481423410),(1405,14093884496543493087294),(1406,3137845),(1407,1153061708514517182),(1408,1391679361644118066),(1409,1121500773102297238),(1410,102761941686060354120359961),(1411,77380144655278989221634208),(1412,124826276897692723404488783),(1413,12654718666383810674710),(1414,314474552268048828302413512757),(1415,1720444884831821886),(1416,2629943),(1417,13208440772759499882534),(1418,139104396091548),(1419,1013430327178879126),(1420,3416373),(1421,869299194237984938),(1422,160950945671164982053787009060),(1423,819754099503210584),(1424,14130642861308592717856),(1425,1071984270166909129),(1426,14093884496543493054526),(1427,1148521271623344282),(1428,1071984270166646953),(1429,869297544769233046),(1430,3121493),(1431,1148524020133961878),(1432,77380587593332631719747760),(1433,1391681012522254396),(1434,93090424327065194845323289),(1435,986392784549527699),(1436,126457260597445),(1437,77380144655277889508679840),(1438,77380144655278989020307616),(1439,108202919607636519910301769),(1440,1535797300109885534),(1441,3383639),(1442,232760535926521445027263594516),(1443,14130629347210840129606),(1444,14093884496543291547703),(1445,115457101795684295102701623),(1446,1148554810352296158),(1447,3137917),(1448,1724947384947802204),(1449,101167350997015),(1450,14093884488297558319159),(1451,66526359593015),(1452,14093884482799194873911),(1453,66526359593013),(1454,76473450290568017609162921),(1455,1148550411634417830),(1456,968391031161823382),(1457,140754603065537),(1458,1153061707239137463),(1459,1153027620096835735),(1460,999917328803635350),(1461,1139516821349032106),(1462,131954818482281),(1463,121510263562434),(1464,1906764406487333368679663697018905),(1465,136904298930262),(1466,136903761068118),(1467,8560329690579020873890),(1468,1067481769648562348),(1469,140754602934465),(1470,1148524020133863590),(1471,70126220762173494508462216),(1472,38388006954229444257472567),(1473,32342123319906909152313362),(1474,1270064578511994907),(1475,14020088513049064382517),(1476,103366958029716727928602697),(1477,102762273749971679968665625),(1478,11806208973589176557600),(1479,66526359494681),(1480,72846304040963891955007624),(1481,1071983718397690025),(1482,7969682571958501515287),(1483,8818602135206086820027),(1484,767549120891854861372280422425),(1485,1751948089373245458),(1486,108203546810446375008264233),(1487,108202698242201286250930214),(1488,111225344855152483302449200),(1489,111225344864161882050404425),(1490,11437274092115052650518),(1491,7748509418305486816070044488679488),(1492,13208440772759567261766),(1493,8634067138824306704538),(1494,8634076146023561445530),(1495,1044962120432017571),(1496,12544200349672563974164),(1497,1720444884228071518),(1498,140202498285770),(1499,106389051208818866363474000),(1500,102766738411480520912969796),(1501,8892393620597372223599),(1502,111225344864161882050142249),(1503,314464578630037007611051024409),(1504,103366625956796554161872921),(1505,544983938322858025),(1506,106389051217826615440973849),(1507,66526963572761),(1508,302086991736597595949030228018),(1509,304561662667983292341269348374),(1510,66526158266393),(1511,65289927183393321821347976),(1512,544992735221162009),(1513,65289927228437014676447368),(1514,3137895),(1515,3137847),(1516,14130485214428430483494),(1517,314464276250909056229360156710),(1518,106389641527148872808980553),(1519,106389641527148872808964169),(1520,93090424309049696622772249),(1521,106389051217826615239647257),(1522,544997684231807061),(1523,66527433597013),(1524,140754602672239),(1525,11363757335096324431908),(1526,66528037478473),(1527,66528037576777),(1528,544988886930481205),(1529,3121505),(1530,309521885637935054162676383776),(1531,1715941285204705374),(1532,4686036005156035477596),(1533,1724947384947671100),(1534,9372026983113165684938),(1535,128654404575399),(1536,1711436584052023349),(1537,115154685819302753841463338),(1538,8634076146023561388179),(1539,1711436585461702748),(1540,213860246446119),(1541,14020088513050138288205),(1542,66526292647992),(1543,7748737179928536761279703933476946),(1544,14056711752231344865328),(1545,1071984270166532259),(1546,2474709016915747544867067721752626),(1547,2231322579063310946033274303717446),(1548,2231322579063310946033274303692873),(1549,58337681405927365620793497),(1550,1720444884026744894),(1551,8634076146023561093267),(1552,38387453524891683191767091),(1553,1040453574143418569),(1554,1544804499364626526),(1555,1153061708111864030),(1556,309519165923766793322745184324),(1557,1711437685778645084),(1558,14093884498193632993367),(1559,1148557009912447198),(1560,1720444884227678255),(1561,11363464597822077575204),(1562,15705137349),(1563,122060220711103),(1564,140754602877115),(1565,140754602877111),(1566,102266795630643),(1567,140754602934455),(1568,93694149362606511313272870),(1569,11437274092114985426982),(1570,130307161989320),(1571,104465954168985),(1572,12953510041),(1573,12544222869869724082244),(1574,70726772642437623360168009),(1575,139103322218668),(1576,103366367679854926216224793),(1577,126941823295046977894154269),(1578,66527366414409),(1579,14457017792508863779960938560026255382),(1580,1040435979809480854),(1581,115459500160690985425125470),(1582,14094177263506634424379),(1583,11585393047884370771994),(1584,1040437629546848425),(1585,1040435979876753577),(1586,309521886228302930912586891324),(1587,2535603291982257605532311179665449),(1588,72846562326919315621159088),(1589,981901272838471763),(1590,68010268694086052136575126),(1591,1148548761561784510),(1592,71637414930178279128506504),(1593,1720497661725851758),(1594,1058450378654703779),(1595,14093884496544164274270),(1596,9445854480257496055977),(1597,68010268698602297154412704),(1598,1711436585126076507),(1599,9187383865151929393302),(1600,855787295844130979),(1601,60755311598650549368701076),(1602,12080996517),(1603,116560313409685),(1604,1711437685778645052),(1605,8523206504556082290853),(1606,1724947384343814236),(1607,3121495),(1608,232759326963731764562383650841),(1609,9445737374571818320048),(1610,1008926177526521949),(1611,14020088513050474012732),(1612,1711436585461702716),(1613,12618144953603694714950),(1614,873802793932513442),(1615,117661368910023),(1616,11363613216609780801565),(1617,120409275465915),(1618,14020088513049064284189),(1619,14020088513049399828509),(1620,1153061707440644286),(1621,130307832766626),(1622,571716916287133607412077311224781967130677),(1623,132507057873052),(1624,77380144799411771899748512),(1625,963886874597425235),(1626,14966816955),(1627,104466222637217),(1628,128106796474565),(1629,9445746381771073093816),(1630,65289410679062857581273236),(1631,70126220946838673564442820),(1632,11437373172956055117849),(1633,70125667467947571359850649),(1634,77378373745326615895974041),(1635,42540326459839134726127979785744875713),(1636,126456052375717),(1637,65289410679062857581273238),(1638,9298082356639026282652),(1639,76170591772478738653487284),(1640,96717644530288698296016921),(1641,131954281685163),(1642,1720444885033402430),(1643,14020097521898660306997),(1644,544988887064780853),(1645,66527366406217),(1646,139650460000379),(1647,1157557611157856458),(1648,1720444882952609847),(1649,128657491206267),(1650,115461271264294843655635003),(1651,864791192536604731),(1652,106389051217826614904102937),(1653,138554170097787),(1654,1085498367583789254),(1655,1085498367852232860),(1656,8892402629444485013660),(1657,1720444882952659003),(1658,819747501359702073),(1659,4169401054355521896476),(1660,96718677547955176495046704),(1661,9150593986731625611357),(1662,11437260581316170539046),(1663,1144037465285902431),(1664,819754099503210600),(1665,105565599555647),(1666,864790095776915513),(1667,12617996334815991488534),(1668,14315105791298295660616),(1669,127008694264009),(1670,2877980331165823991829),(1671,66526963474457),(1672,123159933796447),(1673,58488323967010291819247395324857384984),(1674,2804193353771474190360),(1675,8781690619463535493282),(1676,1878069771338784859),(1677,2039932),(1678,155585324793874),(1679,15385134050509878419509),(1680,7768464964888094933078487689764914),(1681,27505866598602031528951835),(1682,104465954168855),(1683,38386272807148185243189276),(1684,96718234826099056934559785),(1685,96718751551107552183230505),(1686,8781695141205104722082),(1687,9298059801250782437461),(1688,2629947),(1689,1008922878186037335),(1690,38388006895682099480059957),(1691,8855491107651666583633),(1692,309521886043610281603397730324),(1693,11363487112521276825641),(1694,9187564034978299257016),(1695,968378385838825625),(1696,968380035508920473),(1697,77379554490089514531823769),(1698,96718677547956825762471984),(1699,127008023158985),(1700,4259921471595942828635844380384738257152475160),(1701,15385134050510482464818),(1702,1878059874593038386),(1703,999917878961954969),(1704,999917329071923353),(1705,109962438058089),(1706,119855291048031),(1707,106389641527148872808865817),(1708,7140002437647005208856540536709144),(1709,213860716535842),(1710,12175328514744127152194),(1711,2072696),(1712,1535794549719973938),(1713,1015928),(1714,66526963736632),(1715,1121523315708190921),(1716,11363739317399145783337),(1717,12617996333166656921670),(1718,6490680577825688097965428208623653),(1719,1085496718383702214),(1720,3800475178432660357138),(1721,3121467),(1722,8892344074404938457281),(1723,2072660),(1724,115759333264081156944863273),(1725,115154685747236362636640330),(1726,9445737374571818352816),(1727,594281343638898664397738393736),(1728,1787953244006555682),(1729,11363577187812761837597),(1730,12617996333166656921622),(1731,1071986469458256035),(1732,1967604201008222776515648196853785),(1733,15532708008047558549554),(1734,66526158331960),(1735,11843372712351337291829),(1736,8855491103255029473344),(1737,131957099847791),(1738,8486367034861421453376),(1739,945892580172179104599559045199),(1740,16643719224),(1741,128657693171906),(1742,136345952100408),(1743,122060556427291),(1744,1044953322190848072),(1745,1040449724912705686),(1746,1040449724912951449),(1747,1866199587280140699289012062797844),(1748,9371810780636921716795),(1749,1144031961552691283),(1750,102266125508775),(1751,8855491120847215517792),(1752,12618144956902162472982),(1753,1085498367583903945),(1754,9372026982009962094644),(1755,1148550411634155686),(1756,12953264182),(1757,72544109330920246581969032),(1758,636378258511961931172651204800),(1759,14020088499304699224117),(1760,12544348970109601751060),(1761,314473646016410479799841710150),(1762,314474552120465857517694918681),(1763,1616859343012642866),(1764,12544200349672429494291),(1765,1711436584052285500),(1766,131956831412335),(1767,85232591079599731799973909),(1768,1711436583985127484),(1769,1121518367435841689),(1770,2576076493047298329831722197549077),(1771,15385147566257972330546),(1772,517281374421898209943651869679310793564210),(1773,100065759666233),(1774,1711436585125773371),(1775,1745016),(1776,116556353511513),(1777,2804103279580172009500),(1778,3121473),(1779,96717644530288698228908057),(1780,1040449724778561682),(1781,106392851332676941710590039),(1782,1013430327111508121),(1783,968380035307593881),(1784,164382088986652),(1785,14020088499305101877301),(1786,309514329740872988889262284853),(1787,1148550411768807614),(1788,218259971137554),(1789,12618009845614873600022),(1790,12617996333166656790595),(1791,1148557009375445182),(1792,1720444882751512638),(1793,58487999441028388546279534619038810136),(1794,102763306790157804699557913),(1795,693275741697948407379888644118),(1796,12618144953603694714902),(1797,1720444883825385534),(1798,8486502191234593341590),(1799,120411020517526),(1800,103366958043229176145305673),(1801,1085498367583641769),(1802,1153061708111863998),(1803,1121528812863496361),(1804,118210252177591),(1805,9187564039926101582008),(1806,1040437629345521833),(1807,12483649701),(1808,584378427639960483573223686306),(1809,119860392140994),(1810,64382716206256697879199880),(1811,1720444884026613847),(1812,995399983804268701),(1813,5111761500859396944701739247140916),(1814,106389051217824416216391709),(1815,11437274093764252966950),(1816,240188780772717486579781115933),(1817,1040442028197167250),(1818,72846082657525255842046112),(1819,76473450484245892672528553),(1820,140754602877121),(1821,140204712845505),(1822,544992735221325880),(1823,122060556427411),(1824,120960977658003),(1825,7261731582377901772452075353735226),(1826,77380144857966264442167465),(1827,70126184012817579743191176),(1828,13245311737959570432055),(1829,1616862093402554430),(1830,14056711752231344865312),(1831,13245334270802993619031),(1832,986391685037899923),(1833,11806407135271785529389),(1834,1058467972988494019),(1835,114855996598637757629038689),(1836,1711436585125814331),(1837,130857655181387),(1838,102763306749625409194270793),(1839,14020088513048594579485),(1840,12416131160),(1841,103367843513966311968006217),(1842,103670075054441660649316407),(1843,126457461932231),(1844,14130629347210840154134),(1845,38388006945224995593953350),(1846,105013696430227),(1847,116561924382917),(1848,14020097521898660569173),(1849,38388007008282537538076732),(1850,117661167575203),(1851,75263602201309745218134152),(1852,1153061708312879291),(1853,1148550411902787771),(1854,7859218298442515423265),(1855,954862087989067925),(1856,855785096552456355),(1857,1071986469458370723),(1858,11437553318590417379366),(1859,1711436585125765173),(1860,37782916625420250870333460),(1861,115457101809195093984813111),(1862,968374537346662553),(1863,1148520721666203814),(1864,14093884491596361900119),(1865,106390158162085375443140688),(1866,12544348973408069525572),(1867,11437553315291949621286),(1868,945844527437150500862756339806),(1869,3894673300019213868088168278302770),(1870,122060287959223),(1871,122060556427455),(1872,70125113957525223174865049),(1873,122060287959231),(1874,140204444491991),(1875,574473699433001615455245844616),(1876,130857655943211),(1877,616563659809352240934365225114),(1878,9298023808193998979221),(1879,122060287959193),(1880,9298167941526634266821),(1881,131956429430987),(1882,76171182081805395611517137),(1883,122060489179287),(1884,9298167940976408625325),(1885,574473699433001613256356864196),(1886,140754602934423),(1887,140203706269847),(1888,96718677692073663307112473),(1889,37783433354953788840624178),(1890,309521886043781438182729097266),(1891,93694149362605961423241238),(1892,102266796671027),(1893,2039860),(1894,633900564638729786918658711745),(1895,1715941283325288507),(1896,1121520017173307590),(1897,120410952859795),(1898,70126220762172394527023240),(1899,4686036005156035239995),(1900,14966784183),(1901,38388006945223346661892151),(1902,136904164516023),(1903,69823546630451913219596438),(1904,9187528011130492125392),(1905,106663500783767),(1906,11437553315291882373142),(1907,633898146676459638312316526792),(1908,75263602169766953224446100),(1909,118210520432791),(1910,633901773564607956040913002689),(1911,77380144655277889710039200),(1912,77380144848943669944123561),(1913,72846082666532455566549145),(1914,14020097521898660520021),(1915,14765744319),(1916,968378385771577491),(1917,1121527164602491046),(1918,631425591512845709467268415678),(1919,119860459299015),(1920,108202661326181395658629161),(1921,8707921659766498492578),(1922,139654889947259),(1923,986405430141468826),(1924,123709890928812),(1925,954871434978828435),(1926,1148538315932745883),(1927,9408839397120100876486),(1928,1117024664419246168),(1929,131956831363160),(1930,126458400809073),(1931,105015709982886),(1932,17181958382),(1933,75264155603631956639121576),(1934,2367765),(1935,1445724207110955067),(1936,66526292410393),(1937,77380107905923624212168864),(1938,66527433334839),(1939,9372026958915654115383),(1940,140754602672223),(1941,968378385771602073),(1942,103915929772194),(1943,544997684231544885),(1944,66527433515093),(1945,121510733455532),(1946,8670956115124821655739),(1947,983092),(1948,9150593986731289845845),(1949,126455112474729),(1950,8560329699376322068646),(1951,128655545548971),(1952,1148544911525994665),(1953,1153045214430691536),(1954,864791194214801465),(1955,1148557008301646014),(1956,1040432131384615062),(1957,1040435979809628329),(1958,71335294313373298058428578),(1959,9408924972110560370878),(1960,9408915964910835785895),(1961,161083554103324),(1962,77380144857964063808290984),(1963,127006546518185),(1964,869298094726373530),(1965,1040437629076971670),(1966,118210453495974),(1967,96718677547956825762471968),(1968,900803496478711893),(1969,855785096552431769),(1970,1148519072331514009),(1971,1148518521636176025),(1972,1153061707440644279),(1973,115154685603103580226994202),(1974,37783433354933995416494106),(1975,140203706294455),(1976,70125519893996081396629640),(1977,6936804533563641110676),(1978,1148547113099706558),(1979,8560212598639050645640),(1980,1053963273782206618),(1981,72846303896839356083912840),(1982,9445746394416463519904),(1983,4464575984982741655577),(1984,104466155389079),(1985,12550750359),(1986,8892402629446632571036),(1987,1071985918763180234),(1988,940902137525071675266087878709),(1989,5111781310923889757479282345312324),(1990,123159530414173),(1991,1008923978503487577),(1992,14361993299),(1993,123153825914967),(1994,139653010866271),(1995,16643850328),(1996,136354475982937),(1997,7896107267044166803480),(1998,123159664599144),(1999,16644907096),(2000,9150593984532736573535),(2001,123159664648287),(2002,139653681225851),(2003,9371954913422955495513),(2004,15705358435),(2005,9372026976514685665375),(2006,9372081019710214209631),(2007,1117015867253227624),(2008,1144050653250519128),(2009,128658296529007),(2010,1116992775226982504),(2011,864790095776915560),(2012,1116998272785121384),(2013,138554169614459),(2014,139102919368898),(2015,108207494967681382668558440),(2016,1049460773398061253),(2017,963886880972759098),(2018,7261731581168385720046691635970086),(2019,1144037463138140328),(2020,136353804877928),(2021,9150598493086341038184),(2022,139654890078331),(2023,42208019498031711178003293202936037480),(2024,1144052856300494971),(2025,136355079962836),(2026,70730646769477212795895870),(2027,864791194214801512),(2028,138554573144173),(2029,12080078899),(2030,105560699969577),(2031,1004422027338637506),(2032,105565196886077),(2033,128107333345477),(2034,123153423335509),(2035,128107333427397),(2036,123153423212629),(2037,1144051209583673512),(2038,14020606488581078204476),(2039,136354475081813),(2040,963880279541088341),(2041,8265105164276175904841),(2042,75264413970655471931408546),(2043,1053964373361123525),(2044,1144037464950128808),(2045,100067638714425),(2046,9371765743541136859193),(2047,94905178138070439944429594),(2048,72543445194081598597414971),(2049,72543445221109796183203926),(2050,6369290690027802051187708329951258),(2051,954873080286224471),(2052,7896161336627974316116),(2053,122060220711067),(2054,7261726630617744612908877915062376),(2055,9298276023519174164584),(2056,14698455231),(2057,128657558905023),(2058,343044507361609152684004485632458209321013),(2059,873787398487720084),(2060,61662338072320388646641812),(2061,1711473424000327772),(2062,864790092890742843),(2063,3894668340097589801419176245870634),(2064,106665447014548),(2065,963853891261898837),(2066,114856808354486429422420020),(2067,76775644937549720843518036),(2068,1135024768069632083),(2069,1013431426891743404),(2070,9371954898027645567102),(2071,1058467972921188543),(2072,114857103286218826661691484),(2073,945850874408140733983266447418),(2074,628946084214071732561382187227),(2075,9372026983113165684906),(2076,76775645045663053290889389),(2077,1148538315999994054),(2078,767598994579597709721581092926),(2080,100067638714472),(2081,14832672962),(2082,105565600006207),(2083,1139532216458059970),(2084,117661972242536),(2085,136353804623976),(2086,1117015867252736104),(2087,1013431426891686082),(2088,9298023806541174374463),(2089,999919527222878402),(2090,1139532766281162949),(2091,1013430327111753878),(2092,945862360974778408338099003516),(2094,102266796236863),(2095,9297996782744386895935),(2096,1117015867118518361),(2097,1004423127655555266),(2098,118761685827739),(2099,1144053408606929064),(2100,7822239212209657339963),(2102,12483272827),(2104,1153061708313092286),(2106,71939794188739549450485915)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1baa81fc31712e5 0x3e3452346eb9f7a 0x3fbe7f78a029f7b 0x270a811d0231405) (w 0x29b44c6505ba03a 0x41be2d984c4a0d7 0x3de67bc81051fed 0x3de27fbc5c31fed)) (q (w 0x2dbc81f5073a086 0x3fe42e18f74a07f 0x1bac808864f207e 0x4147834ff9a0e6) (w 0x40fc2b3838f20a6 0x3c944ed438f8c86 0x389482645679352 0x153425480f90202))) (q (q (w 0x40ec75883e30c42 0x1bac32683e107a2 0x264a783cff9071e 0x1d8a81fc9c91802) (w 0x128c783504da0da 0x1b3c83a4f079d62 0x41e63108728a0ef 0x1ca283dc14f0285)) (q (w 0x41dc2a6507d89b6 0x3ac41c68f072086 0x41cc7fc838f0c9a 0x2c144ad4f078dd6) (w 0x2c1650f8a0d132e 0x26a44c682750489 0x271467089aaa0e7 0x26bc67089c8a0ff)))) (q (q (q (w 0x338283fd07f0d62 0x240439450819266 0x29142548e252107 0x418c2e0810901fe) (w 0xe3c32683e31e0e 0xe3e37586211ff2 0x3c1e4e18a951351 0x418e56d8ff99492)) (q (w 0x421613a828d1281 0x15341f083dd0731 0xe3c82785b720a6 0xe665338728871f) (w 0x16fc38e86211f5d 0x414e1c7904720aa 0xe3c1c8864320cd 0x414e1c7871d20a6))) (q (q (w 0xc5c2a890651f91 0x19341f083d10e3a 0x411c375862120a6 0x33944e143d1871e) (w 0x16cc38e8fc88dd7 0x411c310905507a2 0x8d44d4438f871e 0x339618f89d287a3)) (q (w 0x256423b82350fe9 0x287450589b113c6 0x1fd67eb89cb14c6 0x25c2823c7571481) (w 0x414e36e8fdd9fba 0x26ba672cce51341 0x218a82ac9e1063e 0x15a44fe506590aa))))) (q (q (q (q (w 0x1b143c550679426 0x421e17989b68f17 0x42264de90671801 0x702381c74d0e05) (w 0x422e16782cd0402 0x287450584d712b1 0x76c36d508da046 0x17042a641db8dc2)) (q (w 0x36544f05077a0ee 0x273481989c09b2b 0x1dd25d3cba71132 0x36ac5075033a0fe) (w 0x3e867d08a629b57 0x27344e085691375 0x3f164768fc4a0ff 0x26426d4cda9139d))) (q (q (w 0x264a847c9c701ce 0x93a848c9c901ce 0x138c4f5509384da 0x9aa0c9cf9b0326) (w 0xd9a04fc263013e 0x3f1444d4f9b8df2 0x36ac11a81630bde 0x2964528897d136a)) (q (w 0x2f5482c4a59939e 0x36543ba4bd5a01a 0x152a6cac75319e6 0xa2c3954fc58b66) (w 0x26045c389b6a0b3 0x310a84ac763203a 0x21944db4c4382c6 0x1d8c80e89cf1302)))) (q (q (q (w 0x2d3c44c509799ba 0x33743b150999066 0x3b3e7678832a137 0x279245fc799117d) (w 0x419c50f5015a02a 0x27ac7f989fca13b 0x15a45234d339a66 0x3ef645f8fbc9fe7)) (q (w 0x249c4558c4b1429 0x28c4523874d212a 0x3ef438d89c31406 0x170c3c44fbd917e) (w 0xf8481d8fbd0f36 0xe3c1be83911fc6 0xe6c4d44fbda022 0x3ef27f1c97113b6))) (q (q (w 0xe3a7dec38f0e32 0x3d0a7decfbd0e2e 0xba4025509f8e82 0x279c1cd89b4a143) (w 0x273c5288a5f12fa 0x271c3588c668737 0x273c4e48981136e 0x25fa4b1c963138a)) (q (w 0x263c4af898304ee 0x258c073901d1326 0x2f6454a439b8736 0x58c358827d0652) (w 0x263c4af893f12fe 0x390a4afc0e71326 0x23ac56d89a9152a 0xe3a4b1c9271242)))))) (q (q (q (q (q (w 0x4042a8497d8e36 0x319e84f8bd984ca 0x319c524839b17a9 0x40445fe8ceb0c42) (w 0xc5c7f38b6f1f7a 0x18fc325864507c2 0xe6e4be838f0722 0x270a5ecc2a517b1)) (q (w 0x257e5248ec912be 0x1ec42f6812b17b2 0x2dbc7de90110736 0x19141f083171fce) (w 0xe3c1c8863f0c96 0x192c4be8fc712fa 0xe467de838f0722 0x270c1cdc0e71319))) (q (q (w 0x1c641c8497d9492 0xe3e1c78717071e 0x26a41c8c32513b5 0x276c1928fd497b3) (w 0x72416e4c679352 0x3ef61798c969c87 0x3f564ee83251355 0x26ba663c7b3198d)) (q (w 0x8b44d44f279e4e 0x1a0c6018c96a13f 0x319c52446838e92 0x319e06682dc9807) (w 0x1532851ca4b0ee9 0x429e1c790a5819a 0x19f2854c109008d 0x3a169c55105a6)))) (q (q (q (w 0x71c01580f32152 0xb4c2a48e4305ba 0x42ae2a482d6a153 0x152618485491c85) (w 0x40441c790ab214d 0x3de4853854914f2 0x42a22a4d011071e 0x429c2a482d3084e)) (q (w 0xb4e7bc838f2022 0x24cc4918fed148d 0x26a43048970884f 0x29e63a78a488a93) (w 0x429e4ef8b491359 0x280a854cf8d0ec5 0xb52855c9ef09d6 0x9fc4b250ad83c6))) (q (q (w 0x2e2253bca7704f6 0x139439450af88ee 0x27b2858c9ef1462 0x42c450150b389d6) (w 0x276c5a489a8a163 0x429c5d98f26a16b 0xddc4b94bb38ef2 0x29c47cf42d385a6)) (q (w 0xe742698c169e4f 0x3e7e2678f96982f 0x2802529ca531385 0xd7a85bc9e909e2) (w 0x429a85cc2230542 0x28fa853c7750d6e 0x27bc5018a15182a 0x280c2768950982b))))) (q (q (q (q (w 0x248c85450bb93de 0x276a85ec7751266 0x290c520898d1f7a 0x2ece5d98a48a17f) (w 0x40347ec8f8d1855 0x24d449988eb1246 0x29247e686212146 0x40361ba800d1fea)) (q (w 0x27ba860c6ab1485 0x24144e050c3873a 0x400c84790911372 0x1c6c7ec902d08f6) (w 0xdbc7e34905948e 0x4034482863f02ee 0xe52482c621001a 0xf1479950038e32))) (q (q (w 0xe3c21983930a8a 0xb4a1c7c2d32022 0x312c50e500d8946 0x22ac3948a391416) (w 0x403c3a38775126a 0x15540e38aa91f62 0x2aa653385c30b36 0x2b40bb826b0fe9)) (q (w 0x1a41f083e30c92 0x1b0c38f8365072a 0x3c0c012862119be 0x190c38f8fce87c7) (w 0x16641f18bfd072a 0x3c0c01281e703c6 0x42407f900d1552 0x1a9c2db85c10b86)))) (q (q (q (w 0xdf43108a89153e 0x150c2cd84332022 0xe3c006800b05a6 0x40343108fca87c7) (w 0x1fd68068fd28a87 0xb5c7e39093036d 0x16fc1ca864902aa 0x151480886210fea)) (q (w 0x3d4012838f001a 0x40342a1859901ee 0x1dd20aac2d30866 0x248456d8be71b5e) (w 0x29145238a490ebe 0x16fc7e68a031fb2 0x18842a181551f16 0xb4c2cd855506fa))) (q (q (w 0x3fba0aad00d07c6 0x5542be900d0c42 0x310c4e8415585a6 0x26e44b389f1133e) (w 0x10cc3229002871f 0x5521f1c15505a6 0x38a448245438e32 0x943679035039a)) (q (w 0x1664006864b0c7e 0x16dc2a18393072a 0xb4c2cd84332022 0x55438b83e302aa) (w 0xc0c16c41558b86 0x150e219839487c7 0xe520aac5c102a9 0x18fc1ca45458c8a))))))) (q (q (q (q (q (q (w 0x1fd6491901a8d9f 0x2416500845f13d1 0x1312544cce71b51 0x5541ca83e11972) (w 0x2aa61698433201a 0x265266fc8651319 0x3f22714c9e305e6 0x2aa680686211552)) (q (w 0x5547c5c0cd0aa5 0x406a7d8d00d062e 0x9a45ea8a4b12c6 0x17ac3a087b11492) (w 0x40407c8bfd02ee 0x40443108eb10aa6 0x3f9c18b81550aaa 0x15141c9800d07c2))) (q (q (w 0x10cc1ca8aa90c96 0x15167d8900d05a6 0x2aa42a288bf1d61 0x151680681552022) (w 0x32e431084c51f5d 0x15142be839507c2 0x4034169843302aa 0x55438b854482ab)) (q (w 0x10cc25186ce82ab 0x5560aa8aa905a6 0xb4e85b84e72165 0x30621f0c0291d71) (w 0x399c266454589a6 0x1d062848ef28d9f 0x179a4b1c57b2055 0xb5a1f2c5e907ca)))) (q (q (q (w 0x16621c0c3c50702 0x3ccc4b180f70852 0x2acc1e282d70aa6 0x100c0154aa9819e) (w 0x2f562a6854b018e 0x1dda60cc3a906f5 0x72481b4b5196a2 0x3ae62048bfc9973)) (q (w 0x15327d7cc8f170d 0x7a416a4fb19e66 0x3f2e525877683d3 0xf2c1e6841708c9) (w 0xa2c14a893e8797 0xba411782ca88cb 0x1f3c45083ca9f9f 0x13341eb84c69143))) (q (q (w 0x1f603e800e87af 0x3f9e2b985710fc1 0x15326cfcd9f11cd 0x3cc44ea4fef8b6e) (w 0x1adc4e3500393a6 0xa4c49e500d938a 0x100c007500f8522 0x40ae19b8264a023)) (q (w 0x3d844a484f713d1 0x40d682c898ca05b 0x230a81bc57910d1 0x14142f15059845a) (w 0xc143b7508f88da 0x42ce0958846a127 0x26a272fc2fb1cbd 0x9fc50a89511a9e))))) (q (q (q (q (w 0x1cac79884cf09de 0x16cc50a50b78e52 0x188485b90c59e62 0x18845018fe512e2) (w 0x42de02e800e9fcb 0x11a41c685810871 0x3cd2863c691080e 0x102460c4f358606)) (q (w 0x40d43908fe49833 0x2aa27f2c9710c42 0xf147d850358b82 0x3f9452250c9819a) (w 0x3fc480487289fcb 0x7664b181d89fe3 0x2aa2804c4091f15 0x101c1844e6d9cda))) (q (q (w 0x43362758728a197 0x19244f786211406 0x13c439450cf9fca 0x2cea869ca3121a3) (w 0x131a86ac7b30246 0x237a86bc00f00fe 0x4ac1b448df8812 0x7140fb50d98572)) (q (w 0x347a650db829e 0x274427589d29e9b 0x1ecc0fc8360a1bb 0x291286fc223055a) (w 0x399c26250cfa19e 0x15e42d984fd1f8a 0x3f1466d8a149f8b 0x27bc86989ef147e)))) (q (q (q (w 0x433c7f286490c42 0x349e0888d2699b7 0x3a66dccdb1489 0x3f161508e811226) (w 0x268263bc74f18ed 0x214c12c4fe588ee 0x434e11788a2a19f 0x432a6bec10b1af9)) (q (w 0x119c2f150e18d22 0x3cc450150e38af6 0x439e07d85eaa1cb 0x141426283d507ae) (w 0x193431090e5142a 0xf5666d87b7148a 0x41223dbc1010a99 0x291431083d50b66))) (q (q (w 0x276c797898c87ab 0xf543908a3f1486 0x280a1eaccdb148a 0x28fc5218a3117ca) (w 0x336c824ca4517cb 0xe947cc50e987aa 0x1ca478a8065002a 0xa1c4a889a9131a)) (q (w 0x1cac136829304f6 0xf548748a4313b6 0x2914326864f0c42 0x232c2bb406599b6) (w 0x20c05943a58046 0x15de277895087ab 0x280c465c53f0e52 0x410278ac6210e42)))))) (q (q (q (q (q (w 0xa343954ded9bda 0x26346f690e992a2 0x43926f6c6211e2a 0x37b450a86210e42) (w 0x2047fd4ded948a 0x4ac05986210e56 0x43a415c80150a3e 0x1943108ded131a)) (q (w 0x336c327864d148a 0x3c5604080b29bdb 0x439651984f512a5 0x2f9c875c7211405) (w 0x37b45188a450c42 0x5408f8bd2a1db 0x1cac26789191ff6 0x193c31090ed0e52))) (q (q (w 0x19466d8a450c9a 0x18846f68f9d1bda 0xa1c4c74065948a 0x7b40d44ded93ba) (w 0x16dc1f241a983e2 0x43b62be87ab0256 0x394268fc7531a3d 0x13d449f4e51838e)) (q (w 0x13bc50050ef9316 0x2f9c4a750f189ea 0x276a879d0f11292 0x1c7c4c690ed1e5e) (w 0x26348748a43147e 0x35da797c6210e3e 0x3cbc518862117ce 0x336c3268065148a)))) (q (q (q (w 0x3cbe48c872880cb 0x3a874c79d0f09 0x1fc00750ed80b6 0x43d67c6901a80ff) (w 0x26f2879d0f30e51 0x287c84e89d51066 0x41c619d9070a1ef 0x1e123fac7f5148d)) (q (w 0x40746ee50f98d8a 0x43ee15c83669bbb 0x1b3a87ec1290bd1 0x43d452346cf87ae) (w 0x276c62189a8a1ff 0x248c87f510192e2 0x40c3678552a1ff 0x37dc367c5bf020e))) (q (q (w 0x39644e151038b7e 0xd0c6fb510593b6 0x441e75e84c69bef 0x1ca42678a670b7e) (w 0x411e82389c2a213 0x28fc50190af1429 0x276c5c3898ca217 0x443e88589eea21b)) (q (w 0x25b23abc75721a5 0x218472c82cb0d02 0x25b6171874d1246 0x3f3a869c79121f1) (w 0x10a42a94fcf8e9a 0x153407c85e8a223 0xd04554800ea227 0x310c42b8f00a22b))))) (q (q (q (q (w 0x265a88cc39d222f 0x446e5068a1f07ee 0x1ca27b6c74d1ed9 0x4396475860d21ca) (w 0x4394493904d148d 0xb7c1ac81a902ba 0x1554338821d03ee 0x154c7d881c5029e)) (q (w 0x224080800f0a9a 0x1b3c63786a70106 0x40ec60c839707b6 0x188427f83d71f82) (w 0xf6e19d87bc8353 0xed260cc0fb04c9 0x7d40f383e9153e 0x47c05a835f094a))) (q (q (w 0x133c48682b9002a 0x160410e847320f2 0x2a841f440b59e66 0xac0aa907b0346) (w 0x101c3388675001e 0xed406580c51d66 0x2d472a854d176a 0x2d60d486210f1a)) (q (w 0x2d20aac21d06bd 0x193c32687bd07b6 0x1e3205ac06519b6 0x6a657481a38206) (w 0x53c0a1819f21b5 0x1c840078315033f 0x19c433a81d50196 0x15e42a58e5515d2)))) (q (q (q (w 0x19405a87a10352 0x1e3205accdb0c9e 0x1b2c66d806507b6 0x1e320d4ccdb016a) (w 0x2ba40f3c1030d96 0x336c03280b50352 0x6a62038f86816b 0x43cc533808307ad)) (q (w 0xf5a1f4c6210e52 0xfa2486c54d0202 0xfa666d864d016a 0x276c7928f6f1351) (w 0x3f408380b2953f 0x1e843108a9e976b 0x3f5a54fc06507d2 0x131c0468f878106))) (q (q (w 0x68604081a09f83 0x3c944d08f311345 0x3f0484681a12006 0x2a7c3bf8729099e) (w 0x2d466d864f0c42 0x2d603283e90f42 0x188419d83430acd 0x2d603280b50f12)) (q (w 0x12ca0d0c6cf0f11 0x17cc3e185f90b46 0x312477e43e98be2 0x10a42a645a38686) (w 0x1160228c1f0aa6 0x7564b181d50a95 0x20ea2fcc7a116f5 0xa1c4ed46cf9b02)))))))) (q (q (q (q (q (q (q (w 0x263254fc98d1077 0x1da477b4c1f850e 0x1943c2878d1b03 0x1e543c24efd816a) (w 0x25fc5c589409f83 0x4422801c9a71342 0x1c7403286210ed2 0x67c00750db816a)) (q (w 0x67e06280cb0056 0x3bdc0cf876b0f11 0x152c20386710cea 0x2d486d854d1caa) (w 0x15320cfc0651dfa 0x1e4c2be83e501f2 0x336c032864d033e 0x67e66d864f016a))) (q (q (w 0x280a1f2cf911405 0x1dae50a864f981a 0x1934310890d0731 0x1e143b4871d19b6) (w 0x255a1ccc065016a 0x28244f089931c0e 0x1b2c1cc464d946e 0x2a321ccccdb033e)) (q (w 0x2d40cf83990d96 0x3daa05accdb00ca 0x1d341718e59063e 0x15a4762419f846a) (w 0x2d605a8a448733 0x1e22486c31f12dd 0x67c03b4a8d8f2a 0x1f9440080bf0d16)))) (q (q (q (w 0x17cc3e387c31026 0x8bc1fb80531146 0x1d8c49388ab1242 0xcc23b82e30e9a) (w 0x8d46e38f009c0f 0x3b1636590709b8f 0x1e1277ec46b03f1 0x13543984f6b8d96)) (q (w 0x268488c8968a1b7 0xe3a872c9d313d2 0x1c54476885b167e 0x43947e1438f9136) (w 0x270a1c7c38f08ee 0x3ea4675838f07a2 0x37dc3538a15147e 0x191c32286210676))) (q (q (w 0x1e5c3c287892206 0xe3e05a8719016a 0xf4650386b7141d 0x27ea38acfb31491) (w 0x26b244dc9f30d6e 0x11dc1ce89751b8e 0xf4444d900d0d6e 0x226e11a89c28d6f)) (q (w 0x2e724bace4b167d 0x26e44cf84771c92 0x25d44b389f313d2 0x3ea46758a590d6e) (w 0xcdc51f86b7895a 0x399c75b4975863a 0x141c58b89b9898a 0x1c644ba8a1493e7))))) (q (q (q (q (w 0x1914323838f13e6 0x26ea4bac621016a 0x417452c4dc7a0d2 0x12e235bcceb0d6e) (w 0x280c23b84d31a4a 0x1c5459f88ef1172 0x27bc1528fa9073a 0x1c6450a8a3f0d6e)) (q (w 0x191431089f312ea 0x1ade1c780b50c8e 0xe744748c211185 0x1c547df8d0308ee) (w 0x3ea46758a49142a 0x18844f989ef1406 0x2d435b838f0c8a 0x1ade05a8719147e))) (q (q (w 0x3faa4bac71b08f5 0x2d435b838f0c8e 0x1ade38d80b4871f 0x2d3432389c308f6) (w 0x131a52cc0b5071e 0x3e8c76749b99372 0x37de7c68d2593b6 0x3e6a724c13d001d)) (q (w 0x148405985eb020e 0x191c00d82bd0256 0x12a725c7ad0c8a 0x17c42e548399072) (w 0x229472e82451b06 0xa0c0fe88ab1092 0x254472589db1a06 0x263411782e91072)))) (q (q (q (w 0x285423b84d30e36 0x27bc50189c312e2 0x27cc5a68fd10c8e 0x2d4322838f14b2) (w 0x20e611790a08b97 0x291c05a87190b95 0x2d41c78b4d1492 0x3234748438f947e)) (q (w 0x29045188f8d142a 0x1fac50a45cb9486 0x280c5188f8d1f46 0x296669989ef1486) (w 0x2dea646c79b16c9 0x15ec2a54e4b8f36 0x30241654e91880e 0x23ac43087e10c1a))) (q (q (w 0x1a2449a89330ae6 0x226484c8c210d16 0x276c68182e31dae 0x226635889c30e9a) (w 0x2adc25c82550c19 0x68212ac8b511d6 0x19a20d0c9b90e7e 0x1fbc49b8c970592)) (q (w 0x20a447488ed1246 0x109423842c98bde 0x19a67f189c28bdf 0x2922414c22706cd) (w 0x29645244ab78d62 0x10dc3524c09948e 0x325e88d895a9843 0x27944cb905112dd)))))) (q (q (q (q (q (w 0x28345328a3b12b6 0x418c4904f9b939a 0x2ade55b8a429f7f 0x3f0e1c786b712f9) (w 0x3f4674884712225 0x134c1ce803b1131 0x27bc5248a1508ee 0x226666e8a431406)) (q (w 0x152c7f1ce672015 0xec12a500d8a9a 0xe744d48f07126a 0x2adc23b832909a6) (w 0x27bc4d48a49142a 0x9564e18cdd1406 0xe3c60487391371 0x302605a8fc30c96))) (q (q (w 0x290c4f782c91429 0x3f645248a4b1482 0xb265238ceb1386 0x2ec41e48dd50eed) (w 0x2484455888b15b6 0x258c60081d3124e 0x3b826eac4d30aaa 0xec6ea4ee188e2)) (q (w 0x2adc23b839d09a6 0x280c4f78a49142a 0x3b2c66e89c31486 0x3a447708a470077) (w 0x188460489f30592 0x2d47e1864b071e 0x12e42f88e069813 0x22d44528bb10792)))) (q (q (q (w 0x8bc49388ab1116 0x406c23b874d073a 0x263450a8f8d13b6 0x290c50189c313de) (w 0x188452383c99a66 0x34a419083e89bab 0x22d43ec804d0643 0x249c49688a51b4e)) (q (w 0x8bc26884770506 0x276c80d901d0e9a 0x26345188a151f1a 0x290c50189c312e2) (w 0xfa66ea8a470c96 0x2d44dc873f187d 0x369c04683d69b4f 0x37561a188be9b4f))) (q (q (w 0x14bc6468da707d2 0x302405a86b7071e 0x254403983bc87d3 0x1e6407e8f230a42) (w 0x276c13783c9117e 0x263450a82e91c96 0x280c4e189ef1352 0x302405a86210a5e)) (q (w 0xe3c1f486b71d92 0x392c3344da7948e 0x291c05a864b1486 0xfa4604838f1b4e) (w 0x6860d080b49b4f 0x290a703d0151399 0x1e6c7158e070cd2 0x68432583d71d7a))))) (q (q (q (q (w 0x2d460483e91b4e 0x2d438c86b7071e 0xe3e4668e2e8343 0xfa613882891281) (w 0x29220d0c1a1147d 0xc8c4b746b781ce 0x29245018a3112a2 0x23364ed89c3131a)) (q (w 0x6824b7c00b1759 0x25c205ac0b50e2e 0x10bc38341a18c5a 0x3dc0788368975b) (w 0x2eb621b8bac9813 0x30265d68c090b31 0x29226d3c2bb1f8d 0x270c692ca471a4a))) (q (q (w 0x30241118fea9c0f 0x38ae38d80b51b4e 0x3812770c5551c0d 0x143c4664e05965a) (w 0x3b8638d8ee11f87 0x270c23d82bf1199 0x1c6c77080b50e8a 0x15546924e2b9c56)) (q (w 0x3b8611787d69a4b 0x270c71587af1a49 0x11ec65e88cc9a4b 0x166407a80f11386) (w 0x26e42638eb70852 0x349438d87350e6e 0xb32692ce2b0f5e 0x24841b3885f063a)))) (q (q (q (w 0x8bc1748c010446 0x337476587af12ea 0x358c07c80b71386 0x3e346b149758e4a) (w 0x3494392854d12ea 0x38ae3538c2c92eb 0x25d638d8da712e9 0x25d450185691c0d)) (q (w 0x1edc2634da7948e 0x1c6c4ba8d251f86 0x9bc57c47b79b4e 0x1ede3db8a3092eb) (w 0x14422ec45d03f9 0x22940fe4d25850a 0x3e8c0488c2c9b4f 0x15a455b8a1512a2))) (q (q (w 0x3ad41f840919f1e 0x381e29180151d62 0x296470380911405 0x142c74e40919492) (w 0x76c1c18d2694b3 0x1ddc24c8d970bb6 0x236422f862500a2 0x26344558adf15b6)) (q (w 0x24ac4f789512176 0x242c49389291242 0x374c52c8a430d62 0x280c2b489c319ba) (w 0x381c4dc41db8f6e 0x61224cc0b50a1e 0x40fc174827300a2 0x3b244c989af12ae))))))) (q (q (q (q (q (q (w 0x1ac47df890a9327 0x280c2b481db1326 0x126452487b71386 0x1c6c7e380b50122) (w 0x28c451f8a470f6e 0x249c1f288a48123 0x10341bc8ad921ea 0x154c2a68ec90852)) (q (w 0x40c083833b0686 0x1e5c3c4871b1a36 0x2445a68fa919d6 0x249c7c888a483b7) (w 0x270a1f2c569212a 0xf9650183e51fb6 0x381c1e4862513dd 0x25c21e4ca430a5e))) (q (q (w 0x25446e483c90642 0x270c50a87d709a2 0x1c444c689db1486 0x22d43ec83e50e1e) (w 0x4254493892d1156 0x76c05a8a030ad2 0xc865188a3f20da 0x276c4c68ee112a1)) (q (w 0x143c5018a311386 0x2440ed8a911372 0x392c523871b0642 0x9cc4a240918122) (w 0xe7462b41db84de 0x9e423b8073046a 0x26a44a889ef063e 0x280c51f89db16ea)))) (q (q (q (w 0x1d14290851d0b8e 0xc8604880b50f5a 0x254452483231a49 0x1c6c80e845313b6) (w 0x14846ea8ecb045e 0xc8405a87ad0e8a 0xcec45f43218122 0xda40f985e08793)) (q (w 0x6cc09e8f2d02b2 0x2a6a1f2c2230362 0x228c03883cb0be6 0x21141bf83bd111a) (w 0x16b41448dc31096 0xe7431680110096 0x27bc524897108ee 0x1b4c5018b7512a2))) (q (q (w 0xba4117874d099e 0x1c6c1f28a3f1d96 0x148428e80190b8e 0x1eb43a283210792) (w 0xc864e18091016a 0x1c1c38286930da1 0x11b42f18963034e 0xdd482741a78f5a)) (q (w 0x178c054863307de 0xf263d6846d108e 0x25441ce8831155d 0xf2e28e852113de) (w 0x2d341ce81a713dd 0x230c45c8fa90972 0x1cc557885310b2 0x11dc1e5895109ae))))) (q (q (q (q (w 0x292224cc26d142a 0x445c0fe8fa9169a 0x27bc621839d10aa 0xafc1e4898d12e2) (w 0x11dc1e58499056e 0x26a450a831f046a 0x280c13680b513b6 0x28fc3a680910642)) (q (w 0x340c69244999386 0x228c7d48b4d1492 0x11dc117804b108a 0x238c50a898d12e2) (w 0xaa41288a0313b6 0x126414f901d0e9a 0x439a24cc9c30642 0x141c26389f308da))) (q (q (w 0x126604887ad0932 0x27bc03982e90779 0x26a450a898d12a2 0xaf44f98ec91386) (w 0x12641528ecd0562 0x1eb4190826d1406 0x11441f343218122 0xa7c4be43bd872e)) (q (w 0x9e45cc44998552 0x8bc69245ad846a 0x375404845e185c6 0x32b2316c3211132) (w 0x25444c68aaf10aa 0x8d452982bf056a 0x270c3a689a90cd2 0x32b215ac26d13b6)))) (q (q (q (w 0x8bc025831d1092 0x238c4c68971117e 0x94438d82a90932 0x2d43a2826d056a) (w 0x290c3a68a3f0122 0x270c4ed82e30642 0x21846cf8eca856b 0x1ddc84c89330aaa)) (q (w 0x1e645248ab71a06 0xc843a68091056a 0xad651f89c313b6 0x8d452982790795) (w 0x14844a889db1386 0xf2c31689a88797 0xad428e89ef0c4a 0x28fc5218a1508ee))) (q (q (w 0xad619080911406 0x1ec429082bd0e89 0xac415d839a8797 0x14742fc87451492) (w 0x392c12a42b18f62 0x18944e189a9046a 0x3f4212ac9ef1486 0x95464682c90076)) (q (w 0x270c15889ef0c4a 0xad43d88a3f1486 0xee1908091016a 0x141c26387991d79) (w 0x3954748907684ab 0x3b5c2aa86811236 0x276c5248ab72132 0x95419089c3147e)))))) (q (q (q (q (q (w 0x257a158c0910076 0x1c6c3a282a50576 0x95415887b10796 0x2d4190803b0a0e) (w 0xf240d3403b8122 0x2463d6851d0e8a 0x16b201dc03b148d 0x26844a485d11622)) (q (w 0x9e450089fd13a6 0x33944d089d31292 0x956078810c834f 0xac60ed8279127d) (w 0x1d1215ac3230bc1 0xc8629082c9857e 0x3ba21e4ca95134d 0x9cc1e344998a46))) (q (q (w 0x10741d243c780a2 0x300459683f6874b 0x120e2418b9a8ba3 0x273c51e8ee112b9) (w 0x283c4f3899914ca 0x269c6c489408bc3 0x3302316c9a112fe 0x1c1a334cde71622)) (q (w 0x16b44d0471188de 0x1ede4fe89d31292 0x425201dc7170075 0xd484548318fa2) (w 0x22362d28c769097 0x300244cc2b91d41 0x8bc2b4874d0fa2 0x121e0fa84869217)))) (q (q (q (w 0x26321bbc3771c45 0x1c940c9495f8e42 0x264e11f8a6c8327 0x2a22158c3470561) (w 0x136470849cf858e 0x239e3a688e693e7 0x17e2381c22f0e05 0x134c85745f98b7a)) (q (w 0x29b61168ec694b3 0x3bb2544c22f1d11 0x16fc7874a918f66 0x2c462ab8bb69537) (w 0x2bea186c74b0619 0x13dc7bf4afb8ea2 0x2e6e2758bc29733 0x7a252c4a51ef1))) (q (q (w 0x15ac718401f847e 0x310e3d78ecc976f 0x3ef2099c7b30265 0xe846e14c578e92) (w 0x1fae27287ea991b 0x263208dc7710235 0x8bc80f4cad8e3e 0xe3e137838e99cb)) (q (w 0x39b25d3c771174d 0x1ecc1f24d27819e 0xbb63a682ec87cb 0x344a360c7510d81) (w 0x42c3c34d1389a2 0x1b243cc8f189b13 0x192c29182c89b2f 0x1b242e287849b3f))))) (q (q (q (q (w 0xc3623c830c9b87 0xf1a6e9c5c70009 0x8fc67243c7845a 0xbb617582ec99cb) (w 0x1b8a6eac7711f8d 0xbcc69246e38be6 0x381e02984929a4b 0x124a708c11f06cd)) (q (w 0x2cc2711c0530ad6 0xa0c0a64b3188d2 0x208c02682450492 0x208e3f087e50f82) (w 0x330e28f846d1985 0x2f22718c03b1489 0x28c2725c481073e 0x270c5018f911216))) (q (q (w 0xa144a04e6d9a36 0x3a4624782449d13 0x3a8608480ff18fd 0x3b1e15e85231a79) (w 0x1bfa766cb2d0ebd 0x2922622c705188a 0x170c38b8a471bee 0x17444a84df79386)) (q (w 0x324a2e8ca471f1a 0x1ebc15d82230216 0xba4647909a9927 0x34cc5238f8d221e) (w 0x8fc649847a991f 0x17447508c8e9dc3 0x8fc23d8a030b36 0x2fdc84445d18b86)))) (q (q (q (w 0x288450d8a1f0d62 0x3b84384859b0ba2 0x1c5c4e185c31bee 0x17467188e6d147e) (w 0x323e4ed890312a1 0xf9615d83e51c2d 0x17426fbc0171c8d 0x116a2e8ce310b6e)) (q (w 0x191c164445b8a3a 0x1816302889e8593 0x38c615d864b0e89 0x24c2736c5d11489) (w 0x1fe402a4931822a 0x38b42ea87c1022a 0x2ec46fe823d0476 0x22d445288d91d2a))) (q (q (w 0x20cc493892b1156 0x13442b484770e9a 0x8f638d89968477 0x1a736ce6d1d95) (w 0x36142e980330832 0x236474a8bb114b2 0x249c49588ab116a 0x1c2417185690ec6)) (q (w 0x106626885f30be2 0x2912770c5230e89 0x5ec0d74e6d9cda 0x3bb63cf8b7a9dd3) (w 0x3c3e3a6875314c9 0x1e5c7bcc3410f11 0x2d3c4324f7f8b86 0x28344d08a0f1d16))))))))) (q (q (q (q (q (q (q (q (w 0x3a2e4fe8a0113a6 0x2afc206800d0399 0xb6c07a8d27157f 0x10a466783e10b32) (w 0x3e46066854d0aa6 0x3ef638b87251cda 0x9c0798047157d 0xb741e285510636)) (q (w 0x414084810b199e 0x1c947368fbd196a 0x8b47614abf8e2e 0xc941378da69f7b) (w 0x3aa6d3c747045a 0x1de43ba831d0d4e 0x994755826a81d7 0xf1475680469d57))) (q (q (w 0xf846104fbf996a 0x170c80491149f87 0x3f461a080cd1c86 0x4462b581110ba9) (w 0x369a2b5c5c31ef1 0x1816116826f0c0a 0x2aea7edc3c50399 0x292255dc6a51842)) (q (w 0x1c6c55f4feb8e8e 0x2d1623b8b44957f 0x33416d90e1060d 0x39c452350158392) (w 0x16943ba89331246 0x3f345248fd91496 0x27ba525ca311406 0x28fc5188a47189a)))) (q (q (q (w 0x39a463b4c4d9486 0xbf4104832e9cd3 0x39c43b18c2d164a 0x22d4491893518a6) (w 0x1d1c2d28db11166 0x103c524856909a2 0xa945958f3500da 0xd1c16382510662)) (q (w 0x8b469042fd9462 0x15a43588c2d131a 0x26a452185a50e8e 0x39b417e8a49147e) (w 0x28c45018a470e4a 0x1c5c7e88abf0e2e 0x292a17ec7251cda 0x3b12197c2fd0e2e))) (q (q (w 0x2afc17e832f0f36 0x324c5cb42fd8e36 0x1a448658f8502ee 0x98c79a80270052) (w 0x1c947368331054a 0x216c371432f957e 0x3b1c8878c151176 0x30b44a886bf0fe2)) (q (w 0x9c46468d210ee6 0x25c411687470b4a 0x11dc4c689a91492 0x1182371c56909a2) (w 0x88c3238d211c56 0x1b8c11687470b4a 0x13443d789a91492 0x1b8e7658a470ad2))))) (q (q (q (q (w 0xbf438b832f147e 0xcbe5018a31157e 0x290452485a51cd1 0x994036832f09a2) (w 0x39b455f8331054a 0xcbe5018a310e4a 0xcbc50186e31461 0x28fc55f82fd0e2e)) (q (w 0xbf43928e6d1efe 0x6143b142fd8e36 0xbf617e8a14830b 0xc6a197c4350729) (w 0x17047c8439583ea 0x1b8e68d875b05fa 0x216e65c8fc32149 0x3ada371c71b0dc5))) (q (q (w 0x22ee26284c706f2 0x280a337c26f0cdd 0xaa463c4a4b989a 0x154c6cd854c957f) (w 0x262a60ac101172f 0x28dc51d8a3518ae 0x170401d4c4d93b2 0x1b8e17e86e318f3)) (q (w 0x11ca65cd1011385 0x366e1f783ed085a 0x25226d8c22d0fad 0x251a715c4e509e6) (w 0x38ae71589e909d2 0x22ee26388bb1829 0xe12734c1450359 0x1de2736c02310fa)))) (q (q (q (w 0x2632738d0a71faa 0x36c64d489511b62 0x276a702ce0510c9 0x337c4ed4db19b62) (w 0x230c748876299bf 0x9bc57c89231632 0x3a4611682f3064a 0x15a44bf8e051281)) (q (w 0x38162b48e049d8b 0x337a7bfc2250e0d 0x43fc4994cdf8ad2 0x2caa80ecc5b1fab) (w 0x1b8c17e82a5011a 0x40d61999034a03f 0x40347e18eb9001e 0xf8a75cc2fd0dc6))) (q (q (w 0x3347c581cd0852 0x88c3238c0887c7 0x292e525903f8f5e 0x256c5f0c27317c1) (w 0x26cc11689971366 0x216c75c504f932e 0xaec806903f10b7 0x3ae617e86e30e2e)) (q (w 0x131c08083330701 0x40fe17e86e30a16 0x40fc8068eb91495 0xbf437187170576) (w 0x216a525c2fd0b82 0x216e17e85c10e2e 0x50a75cd009001d 0x72480a815b02f2)))))) (q (q (q (q (q (w 0x40341f090351d72 0xbf442d85c105fa 0x1c5c525901f0dc6 0x3c0208d2682f3) (w 0x216c0e48f8290b7 0x142c26284c70752 0xbf40bc87170b82 0x40341f083e282f3)) (q (w 0x5e438b86e305fa 0x402a1f1c6e30666 0x3417e83810766 0xf8e371833307c6) (w 0xf8a1e8c3d11409 0x22ea1f1c2fd0b82 0xbf41f1850b02f2 0x1a920bcc2fd0b82))) (q (q (w 0x2b421f1c027004a 0x14412446e384e6 0x292e27289ee90b7 0x5e617e817918f1) (w 0x3e4263cc3350f11 0x1f74693c7170e36 0xbf40bc85bf0076 0xf144b18fee82f3)) (q (w 0x3a17ec0cd067a 0x40240668aa91c86 0x8b413781848fbb 0x71c24382da9553) (w 0x8b459a4eb9a072 0x2d463a38b50966b 0x25727c8cfe51345 0x28844da89990b2a)))) (q (q (q (w 0xf1c4ad4fe5941e 0x3fbe50f8a0d132e 0x5625eac96317a9 0x121c0f4500d83e6) (w 0x78c0f682d483d3 0x1d1c7395015844a 0x322280fca491ce7 0x40d63a38779169e)) (q (w 0x620d0c1a1147d 0x1eb432383e50642 0x6860d089ee87cb 0x2f0281cc5b70fb9) (w 0x26744a2903f88ee 0xc947f7505193aa 0xe945824fef93ca 0xbbc4298add192e))) (q (q (w 0x3fbc66084d705e2 0x27944d9899712b6 0xbbe50f8a0d14ca 0x26644ae82f3078d) (w 0x283c51089e7136a 0x429475c81d485e3 0x2ef21d2c5b7019a 0xf2c6fb49998c4e)) (q (w 0x279e3d8851d1c62 0x5e217ec2fd02f1 0x24d47e543a5874a 0x285423b88a50722) (w 0x29244d48fa91f9a 0xe9417e89a9045a 0xe4638b8a031d96 0xe963d686470641))))) (q (q (q (q (w 0xc742aa82df1ce5 0x3343ee854d05b6 0x19e43538a471492 0x5e40ec81c70d26) (w 0x992582c3910e2e 0x19140484df78202 0x3f8438a8e728123 0x3f2e06683809d73)) (q (w 0xbc485285551d71 0xe946b18fcb063a 0xe44582871b0e4a 0x300a75cc2fd02f2) (w 0x24417e8eb90342 0x16dc1c88179160a 0xccc7e5409182f2 0x2460bc85b70122))) (q (q (w 0x131c06681070701 0x5e404885b30a0e 0x17442d9803a8123 0x5e43928ecb0122) (w 0xbf61588e888123 0x124c1c8c05112a1 0xec1a088be8ba3 0xee04881790b6a)) (q (w 0x28545248fa31ad5 0x430452440919406 0x50463341799482 0x36bc51e4b058c32) (w 0x319e36686169807 0x291a4c3ce8b130d 0x26326d7ca490b96 0x16544cb4e89a13e)))) (q (q (q (w 0x3eb450f89b312b6 0x3a2e1bc8f8a8b2b 0x27944d98e650965 0x39967d68a3b143e) (w 0x349a75cc8b50121 0x3012693cfcb0666 0x38bc4c54c05a222 0x287a7f7c9d9134e)) (q (w 0x333282eca3b09a2 0x41745064ccd804e 0x33c6028ab2a0bb 0x1a9c80f8d62819f) (w 0x2a9e2aa82df154e 0x3c77b831d1ca2 0x71c39290092072 0x349c38b81d9004a))) (q (q (w 0x153455382da9567 0x943ee831d019a 0x349c38b872503b2 0xbba3eecab30392) (w 0x29944d989e5064a 0x33c745800e954f 0x2ace3ee803b18ce 0x1ce479180fd1f95)) (q (w 0xec31f8d270e66 0x37a476847399566 0x30160668b969567 0x1ce639c800d0fba) (w 0x1f760e386930cf1 0xbc20ecc6c303b2 0x5d41d282ef1ce6 0xe0430d831d067a))))))) (q (q (q (q (q (q (w 0x1a9c7c580cd06f2 0xb7c0f684870dfe 0x1c6c3d685c70a5e 0x3c5ea8ab30e2e) (w 0x76406790a50aaa 0xec39c86391a4e 0xbc47f08e7285df 0xcf40ba83a5154e)) (q (w 0x3342e382d7063a 0x14bc30b861b0d4e 0x155455987170e36 0x349c0ec80cf214a) (w 0xbbc01d87390c72 0x33c0078f8b06f2 0x349c01d873903b2 0xccc5b38c6c85df))) (q (q (w 0x15ec17783030442 0x33c00790a517aa 0x349c39c81d90f5a 0x3460240cf8076) (w 0xec39c81d9019e 0x258c2a540cf9a4e 0x280c7448c8e83b3 0xfbc718801685df)) (q (w 0xbc61e587b10a3a 0x28544d48cc112a1 0x248456d8bb28703 0x2a9e2db80ce8e73) (w 0x42c5d9cfdb05b9 0x3efa5eac0cf019a 0xb5a602c1090216 0x3c2048973199e)))) (q (q (q (w 0x334602c10b180a 0x2f54553871b019e 0x3f3439c90be954f 0x1b345824739948e) (w 0x31b6066810b1c86 0x42c76c8e430e71 0x2a9c636873b019a 0x33c2cd803b0e36)) (q (w 0x3e4425947398e2e 0xc944d94aa79346 0x16dc6024c6d93ca 0x1b0c3ee8f85018e) (w 0x1ce438b871b17aa 0x2eaa063c03b019e 0x1ce638d8ccf199a 0x1ce23eed05d1cc9))) (q (q (w 0x3340858cb51c86 0x1c5c063800d0b6e 0x16dc6d740c7819e 0x1ce606785c10e2e) (w 0xeac1bd84331e69 0xec063810b12e6 0x2eae39c8409019e 0x1dd45eaceb91269)) (q (w 0x34cc5248a470e8e 0x1d1c5fd8774980b 0x287c82e8b4497f7 0x3e9c5a24ccf941a) (w 0x333c5fd8a0f1442 0x10bc3538f1b072e 0x19dc750855516de 0x101c55d806b12e6))))) (q (q (q (q (w 0xf1402480f305be 0x3c0238cb51e6a 0x16dc084859b1756 0x390c01d8717152e) (w 0x31c08580cd0e72 0x25ca079c0cf0b82 0x150e204837b0a86 0x22a65d888a917b9)) (q (w 0x297450f89f91476 0x297c45489fa93f3 0x27e45fd8a21147a 0x12416f89730aaa) (w 0x2cdc0238cb50cea 0x1a9c5018543001e 0x1c5c084859b0c2e 0x33439c8e430076))) (q (q (w 0x17040798d330216 0x30122a1c0cf0b6e 0xf8461086770d4e 0xe5c1d8837912e6) (w 0x16dc2cd80f30a86 0x33c2e087390e2e 0x1ccc39d882881e7 0x3fc0798641078a)) (q (w 0x42c066803b018e 0x1b0c5d940f3819e 0x18e400681750c32 0x16562ca8a0c8a87) (w 0xec47638fe5217a 0x1a9c16f81410c36 0x2ecc5828cb505ba 0x1c6c38b859b1f9a)))) (q (q (q (w 0x18e46498edd0a86 0x16dc2e080cd0216 0xec06380f3019e 0x1b0c7218d2c8a87) (w 0x42c0668edd0a86 0x3cc31c80c71926 0x2632063c0cf0076 0x249c42480cf85de)) (q (w 0x170c1a08fca81e7 0x41444e942ef818e 0x266c6e289428a87 0x1ce64c089bb136e) (w 0x5c41548f1718c5 0x1e6c2e18b7a8e77 0x265c3348a1e9053 0x279451d89b312b6))) (q (q (w 0x3b044d44669939a 0x4c2d648a992a2 0x269c4e0894f189a 0x1245ca40139426) (w 0x26de1798aa89287 0x414a4fcc10104d5 0x7440ab49fb96da 0x248c3b3902482af)) (q (w 0x2b023b3c9fb120e 0x2ef44b849fb8d8e 0x2db480d892915be 0x341bc8ff4947b) (w 0x1e340818b970aa6 0x2a5e1bc861694bf 0x1e340818b970aa6 0x26a40cf89c29553)))))) (q (q (q (q (q (w 0x291c7f090729577 0x2c1623787009583 0x2cde38c87bd0ad5 0x3f2a5cac11f1835) (w 0x2cde59b83350b86 0x170c59b85832149 0x2eae0668ae8966f 0x2cda5d8c33f2191)) (q (w 0x366259bc5c31756 0x29c4390898d1326 0x1b1c3c2879d0f3e 0x1c642e18bb1166e) (w 0x2ec63908fb8966f 0x2f764e68fff13c9 0x1e22602c27f1351 0xba46324c1b8206))) (q (q (w 0x29844e5899508be 0x1ca44fb8a3914b6 0x1e32626cfd919d6 0x1ef462686a70676) (w 0x29c4390871d1836 0x153438c8621166e 0x68c2a64c4d8b86 0x248c8828a468347)) (q (w 0x3d9c5374c659fb2 0x1ca439581930e42 0x1e840d18611148a 0x170c2a68c4d1836) (w 0x68e38c86530c42 0x1c640d185791e4d 0x194e38c8bb08347 0x154c00683791a2d)))) (q (q (q (w 0x2ec60818343172e 0x18f43c2879f0ca5 0x18842e181a30d8e 0x25ec5de89e48347) (w 0x65c0fb465394ba 0x3a4bdc21d06be 0x3fec3964a839506 0x2aa2667ca45189b)) (q (w 0x27ba68bc5c30346 0x3e5c5218d278c5e 0x1b1c38c8a451ca3 0x345e38c8a711a2e) (w 0x26c2732cf450e59 0x29844e589e3033e 0x5c42f285151cca 0xde4201861b08e2))) (q (q (w 0x278a541c5791506 0x1ca452d8979177a 0x17924bcca8316da 0x32c4bc84cf0bde) (w 0x3f6463280f9120e 0x1e343ce87a10d4e 0x152c05b8e9f0f12 0x345c2bc8ae90e3a)) (q (w 0x68c2e18b370e32 0x17be74f8f748347 0x3dd438c858307b5 0x17bc4bcc6c90f0a) (w 0x3ec40e281749507 0x1bcc08183430cf2 0xec430f86170c7a 0x3dd43c2902f1506))))) (q (q (q (q (w 0x2cde0d186c90b86 0x16d457481031ee9 0x19aa0d1c1a3166e 0x404574466b8e12) (w 0xf12384c5bf20ae 0x3ccc1a08b37819a 0x31643908cce977b 0x131c1d7800f099e)) (q (w 0x3a7c720810115e2 0x68c2df87190a9a 0x305424d84c69a2f 0xab480c4e41875e) (w 0x12747cb8ccf16da 0x1334262808d099e 0x3ccc3c487bd1c82 0x68c38485bf0b02))) (q (q (w 0x127668b85830e32 0x2e5c578800d1bd1 0x1c26081810712de 0x1272667c0cb172d) (w 0x16fc68b85810e12 0x18f45d8449d8346 0x12743638c6f1552 0x415a24ec1a30b7e)) (q (w 0x16fc7ba8a83020e 0x131a384c49d0346 0x1c0408386211f3e 0x32bc237867903c6) (w 0x17bc2c28f330b02 0x16fc7ba86c90e32 0x12746e187090f3a 0x29bc39641a38346)))) (q (q (q (w 0x17be5ab89dc893b 0x87c0d981f30e01 0x28fc62a89ee8e13 0x31563548a3e9763) (w 0x2ec268bc62913dd 0x68c38c8e4194e2 0x3a7e5ee89969d17 0x3ae619a879f0f11)) (q (w 0x18a44e882871309 0x2616394872d1bda 0x6ca4e8c4511775 0x2cda5ddc21f02a6) (w 0x133c4c24b37867e 0x3a2c2e181a31372 0x133c7768f10930b 0x68c38c89851372))) (q (q (w 0x26163908e8b0b86 0x34c466849b99bbe 0x79a668c995200a 0x26e42e18ae90346) (w 0x34c43ce8c1a9a63 0x26e62e189b915d2 0x18a6311862913e9 0x14546a14c1b8e52)) (q (w 0x34c614e82648a2b 0x8561758de50429 0x68c38c85bf1c81 0x68c51f45bf8b6a) (w 0x1c642df8a448347 0x350e2f88e4a8b7f 0x26aa6f6c71d1fa1 0x306c0d145ef8bde)))))))) (q (q (q (q (q (q (q (w 0x15341d98f0c8347 0xf6c3c24c1b9caa 0x32bc83a43db98de 0x152c2a68407018a) (w 0x133c0d14e419caa 0x11c457480f90bca 0x26e42bc854b080e 0x43a20d1c5bf130a)) (q (w 0x26e44c281a30d8a 0x3c420d1cddf0b7e 0x421439645bf9f32 0x294c1c04985931a) (w 0xeac1bd43819352 0x294e3108d009373 0x174a725c9011309 0x19b220bc41d082e))) (q (q (w 0x23d47f6441d8cd6 0x4292335c7490cce 0x23d65de866d8b86 0x2ef680880c50055) (w 0xf9a665c2b91995 0x56c0a186110c2a 0x56e25080431996 0x12ac26785191309)) (q (w 0x31643de815b1d17 0x3e408187890f1a 0x2ef40e78eb30202 0x152c2a687190e3a) (w 0x32c0d188f50b86 0x294a0adc5c30a9a 0x128402183e71996 0x4042a58eb31d16)))) (q (q (q (w 0x18441f544a18a9a 0x31841358c49002e 0x1e341d587bd0942 0x40c07c840d0f12) (w 0x1c6438e854b1d66 0x56c08080290346 0x15340f385c30a9a 0x56e38c8a450b86)) (q (w 0x392a250cf99163d 0x31643de84a11996 0x40c00780f90f12 0x170c61185830e32) (w 0x151c4dc849b0202 0x294e06581a302b6 0x190c25085a3002d 0x3c1d5891f07ce))) (q (q (w 0x68c61187190b06 0x170c52985531d66 0x1032250c15b0936 0x154c2c084a1001a) (w 0x12860ad85c314a6 0x154c250800b0819 0x56c2c085c314a6 0x126c26385be8943)) (q (w 0x56c2e187191d6e 0xde45cb45a38942 0x16fc55083e68b7f 0x2d42d18eb30a8e) (w 0x170c0d184a114d6 0x291438c815b11ea 0x128c7fb815b8e32 0x2eaa0adc72102b6))))) (q (q (q (q (w 0x5d2250c15b0b6a 0x188430d83ed002a 0xfb22a3ca6f0e56 0x27c1328611014e) (w 0x38a44c98d388b47 0x3b242a3899514c2 0x103400683ab0b46 0x40c2f2878d08ce)) (q (w 0x40409085f903ce 0x12402184a119d6 0x2ba428884ab0e42 0x1c640d1871d1fb2) (w 0x56c2da85790a96 0x15e42da854b186a 0xed41f3415b82b6 0x40454184c7016a))) (q (q (w 0x56c72a85191fa2 0x153438e854b1d66 0x29ac7cb44a18346 0x1c640ad8a830a8f) (w 0x128402184ab099e 0x128639085c30a9a 0x3ed22d1cfd102b5 0x151c48080151892)) (q (w 0xed481787890f7a 0xf9c1f8871914d6 0x168c05a81a308e6 0x170c4bc85810b06) (w 0x11ce250849b02b6 0x2914395908521dd 0x131c04680830a8e 0x25e4535849b08e6)))) (q (q (q (w 0x1c640ad85c30942 0x2a0c0ad44738e42 0x31246658d008937 0x1e2426387bd2106) (w 0x3bdc07c8101148a 0x1c74251849f0a9a 0x1c642e1849b14d6 0x276a239c1a308e6)) (q (w 0x25444b88fdd051e 0x391a147ca431462 0x1c84239449b802a 0x9942b38a4488e7) (w 0x2d41da83ed014e 0x4047ba8af314d6 0x10c7e885f90206 0x395438c85110956))) (q (q (w 0x2ba40d1871d0af2 0x2d60ad84730b6a 0x127e83d816d1fad 0x127c16282650acd) (w 0xf7c3d084a91c4a 0x17942f38a6b148a 0x3e408081c51eea 0x2d40ea800f1dee)) (q (w 0x15e472a87190a22 0x11cc2da8ae90346 0x2ba4065872102b6 0x2b0205ac4730b6a) (w 0x3cec7db415b9d12 0x11ce4808e64838b 0xb0224fc5ad12b1 0xb060578e25002a)))))) (q (q (q (q (q (w 0x2912250c1c51489 0x399452244a388e6 0x278c24f89b08953 0x214c73289cb143a) (w 0x1caa24fc9010fea 0x160e52285819e76 0x1ca22d1c63b19b5 0x14640b546119e76)) (q (w 0x68c27f88ba82d7 0xf9a24fc49f0feb 0x154c3c485bf0dda 0x14640668341157a) (w 0x1c640d180b50b46 0x1fd425148bb8b86 0x19b47998b371176 0x2d475c87190b86))) (q (q (w 0x1b1c75d44a38b86 0x131c3c4878d0dda 0x19b628c81010206 0x10c25584cf0951) (w 0x1c642d1854b0cda 0x68c2e1854d016a 0x1fd65c789508953 0x278c7148cd112b1)) (q (w 0x26343fa8a3914c2 0x1c74675878d063a 0x10c25584cf016e 0x168c251854b0cda) (w 0x15340d180b50e32 0x38845de48bb8b86 0x1bbc162816d032e 0x1e2413582650dca)))) (q (q (q (w 0x12a445d80cb0206 0x152c2a6866d0202 0x170c38c81a30b46 0x128c05a871d062a) (w 0x19b62e1878c8953 0x40c2dfc5bf0aa5 0x2aa4250816b0cda 0x170c38c80b50b46)) (q (w 0x129c712466d8346 0x1bb43c48ebd01fa 0x1b1c250801507e2 0x1c6405a85a30cda) (w 0x68c28c84a90b86 0x1c642e1849e894f 0x37946f3449f8e3a 0x29844f189592062))) (q (q (w 0x19b651c89951396 0x2914372c7f51319 0x13fc74e47f59202 0x68c38c849f0fea) (w 0x12a42aa84a30b86 0x1e7c3c244a3894e 0x2d477684a2894f 0x30d47c544a38b86)) (q (w 0x1e32254c4a30b86 0x1fd625185c32026 0x9aa45dc0151c49 0x3c45d849f02da) (w 0x15542508ccf2026 0x152c2a98eb701f2 0x12943fa86c7186a 0x170c05a87190952))))) (q (q (q (q (w 0x127e0d184a30716 0x127c3cf90130f11 0x1c842e180b50946 0x128611086fe893f) (w 0x170c05a86c51c81 0x17416044a3893e 0x41c239805d8a32 0xb063c680fd0686)) (q (w 0xd0c083805d0cd9 0x1763c6831d01fa 0xb0427f8089098d 0x1c746f6800f00ba) (w 0x15542e187190346 0x16146578d8711be 0x3ccc05a849f0d8a 0x3afc023405d8946))) (q (q (w 0x174007907500be 0x237c2e181a3218e 0x1b142c28caf1b0e 0x128c79980b5093e) (w 0x11c3cf84a0808f 0x128c2c28f33195e 0x1b140d187190b46 0x40da023c0b5093e)) (q (w 0x2d402385b50f3a 0x18bc52640478346 0x282202ec62913e2 0x35ac50a405f920a) (w 0x285466c89da8113 0x299c78840b59462 0x280a160c0470347 0x2f1c4a84473808e)))) (q (q (q (w 0x26ec0d38a0c893f 0x128668b8a3e834f 0x128e4e98b571341 0x8ee20c8cd90475) (w 0x10664d4827b1ac9 0x29d2252ceb31ee1 0x2d5c4d444a984f6 0x276a2d1c9db0b0b)) (q (w 0x28c2314c9a904f6 0xea460a466d9aca 0x133c169903b098e 0x237e2d187f5808e) (w 0x218447ac2e31bb1 0x8d447a49059246 0x247e7f48a0291eb 0x290c4bccd271489))) (q (q (w 0x247648e89709327 0x18c44b349959486 0xc7c4d649678c5e 0x11c53e49ad938e) (w 0x294e13d89a8938f 0x1122537c9db138e 0x11263f687c100ea 0x34c253ac1711ecd)) (q (w 0x29d449f4a838102 0x20449e4a759a0a 0x9b453a8f4b04ca 0x271c1438cac94eb) (w 0x2dea4e3ca4513b6 0x271e2e189c70f2a 0x276a55ec27b1819 0x299c2d14ae996ae))))))) (q (q (q (q (w 0x2cde1a08ca2963f 0x276c5bdcabd1351 0x2eae4e38a46971f 0x2ef64ed829112e1) (w 0x254461ac3431505 0x311a630c9db179a 0x31843728c478686 0x11c533872d04da)) (q (w 0x2914372c47314de 0x1e2436387bc94df 0x1b1c2534c618f1a 0x328e05f82ce894f) (w 0x1f1c2248075041d 0x2cda224c7e50fc2 0x11c5338c4d05fe 0xeac7714b3794de))) (q (q (w 0x3ad408f83eb1906 0x190c00a80491daa 0x22ac4b8895115c2 0x9b413f828106fa) (w 0x1cb4614892713de 0x26a4520875f17de 0x170c25380471fb2 0x28c423b8ceb0ad2)) (q (w 0x11cc5d58b37189a 0x11c53389c714de 0x29bc2538a43142a 0x3d0448e49c78b86) (w 0x271c0238a670e52 0x170c2538a4314de 0x3a2446144a794de 0x254419d8e10938f)))) (q (q (q (w 0x3cec11189a90502 0x1e7c396872904da 0x2cde664889895c3 0x11c5338ae10345) (w 0xb02570c4a714de 0x129c2e18b650f3e 0x129e5228a6f15c2 0x170c7e08abd13b5)) (q (w 0xb02537c4731352 0x170c8698a6f0d92 0xd0c7ba42c1894e 0x434c1608f1114df) (w 0x11c53384a70b86 0x5040ba42c1942a 0xec433c861f157b 0x1b2431d863d0de6))) (q (w 0x2d968768c8295c3 0x399413684a902de 0xec44ed849d0e5a 0x1ef45708d6f0c32) (w 0xcec817810701fa 0x170c7ba86c90f0a 0x11c16084a714ce 0x583)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1008898684031033397),(3,2804229396314603143186),(9,2810220604971565283114804715080958120318206017),(15,1080933733517140009),(16,66527433515081),(17,224855228514332),(22,1315105519970877477),(23,27179728942),(29,136904634491092),(31,1715941285204705342),(32,106663500767381),(33,98966449619093),(34,1053964373293457555),(35,17114554581),(37,93090424327064095132295193),(39,93091900048575593386844185),(46,1080990367828877417),(47,8855446078258770772049),(50,1144050660432199899),(51,878300893853974677),(62,873798943896707223),(63,968380583385440407),(68,12618536768420543373382),(69,140203236450487),(72,103372529531964217392562246),(75,5192853994419858785923800360198169),(77,1342130966160039973),(78,66526158168089),(79,855784545655660693),(90,1008923977161056309),(99,1144051209248342203),(100,106665178579099),(103,93095110394604895396364348),(115,1080956278068961333),(116,84630378686081857726087176),(117,115461086585174478713471070),(121,115158006602571877834752060),(136,106389051217824416216096793),(141,9150157052351189786665),(151,459390804176461861),(153,76473450493249244509110465),(154,103668635911126749116792840),(156,104576584825608357357985818),(170,58337681405931763935813792),(171,4787228079226556299447896819171490),(173,93096586134130792160239636),(181,70125556755956282309288089),(188,139654084771951),(191,435612607472192712366031549903601534386215),(192,72846082657525256110481568),(194,309521885453314471244692078612),(195,117656267776091),(196,9187518980837935972488),(197,22972025781609006702493714),(198,12617969311018197213206),(199,14093884496544365502543),(201,963880281621602393),(207,4612172442925231693850),(208,126457260343401),(209,74962256289213463377117305),(211,5111721881943174430861171079970900),(212,1071985918763294925),(219,16643850296),(226,1035933479492452473),(234,1058469622390153388),(236,1013431976647540908),(237,864774695164502069),(243,9408920470160737550491),(244,1067474620473893037),(252,112163139592373),(253,14093884496544566485039),(254,126941897095516477280682037),(255,1148548761762881719),(257,633897842784590576046870692000),(258,1148550412104114359),(263,11437233557518980341782),(265,109959283408937),(266,37783101119885884667658285),(285,2535600813079384811833132333932603),(286,138555176222772),(298,8191349768708831789206),(304,8191322751511396016295),(315,34155954726159423440871465),(327,96722921015237595484061756),(331,1085496718383702182),(344,810731500172943415),(346,38388006841624610099077145),(352,631424381959764735988615004281),(356,9445854494552153727129),(361,1008922878186299481),(371,1720444883556851791),(373,1711436585461309485),(374,14316384837784073633851),(375,136903896236219),(376,75264192573685146215563457),(378,114852565098897387008041013),(382,6715425574330449731637),(385,112163139592379),(387,112162871140533),(388,1062978718233223331),(389,1139539911093215405),(390,12765709898993914953754),(394,1135012671898730676),(395,14228742341),(396,309512516130751096919064748052),(400,9445854489604955381913),(407,130306356609221),(420,38388007003771790749769793),(439,1121500773102297254),(440,841829151022691322067925131317),(443,14631395525),(448,93699647091390703979397173),(451,4612100382032457539620),(455,19647332235249081842532390),(456,83568588398613),(458,9298226471827102138524),(460,309521886043781440931508166706),(461,1080962877890748475),(466,1121528813467279513),(477,106389051217826614434390085),(478,8560262138234816569415),(482,104466155413658),(483,26297272802366881110859801),(484,115460680734267066616119355),(485,1121523865665151129),(487,812120101089506725772176728089),(488,9371999958215322099796),(490,7969961814928219381896),(491,1049460773398061206),(493,5172638445673232115007359169552599),(496,1135030266232471725),(497,138554573168797),(498,75264524615074074403963049),(500,819738698890780713),(506,1039908020416364322709259640882),(507,12544200349122673680409),(511,60154260306527267293853995468885344298),(523,12986944728738331992133),(524,819721659145166913),(525,32946217245302501107204124),(526,13355938164705535279146),(529,4132561623149539852316),(531,14131340999524713709628),(542,117654254461013),(544,1801475037535109144),(548,31243054233247672297160975769619160027508318158876),(550,12618072894360322195535),(551,1342132618984276011),(553,2039892),(554,58488567355925535639292487640816140332),(556,106390084249006641569701961),(557,77380440019376194557911200),(558,2576175524320915724159657292742676),(560,348489191548201950221914901586512551051352),(562,810731503931039785),(569,17114554452),(573,1144037462735388731),(574,12617996333166656823363),(577,213860850753570),(578,218259165700130),(579,15906611389),(580,66526963753016),(588,9187383865151929393300),(589,574473699433001613256222384281),(590,864791196093849688),(591,83571004678209),(592,126457259958377),(593,7822284278444984041556),(594,594281344819616400200514977928),(595,9408956498957353836758),(600,66525352886313),(636,15827743316089871400992),(637,72846340934460285912662152),(650,77379554490089514330497177),(671,84120760549461),(672,57491585504429490480546450961665998866),(673,846815672224833769138912215104),(674,2231322579063310946032724413661257),(675,136355549855832),(676,108205576227017358930927714),(685,104575662488404121520398365),(691,105565331071080),(693,140754602909883),(694,999917328266616985),(699,83571004612693),(704,126455112474680),(705,136354878259256),(706,100063679021121),(710,8892398125847408255189),(713,1135030266232520916),(714,42208100588053022139081696038158827580),(721,105565331071064),(723,14093884496543895789647),(724,12618036867212637823055),(726,11437373174605591011353),(727,14093884496543895707727),(728,12544222869319833788441),(735,1053964373293850778),(740,2535603294399629575351016874278968),(741,72544183262028225055809661),(742,127242910916704578211946521),(743,77380144848956864553558185),(744,102764302891821437488349237),(747,14020088513050473570349),(751,1400686560898859058),(752,5152356028814992302041032736047230),(759,8486367065098528014424),(764,17114603713),(769,123159329726664),(770,767561212363858469187100270645),(772,108202919607636519910039593),(776,126455112474712),(783,1148547113099509926),(788,105565331071033),(790,304928228994893415754141854544432294445106),(793,75264524574546076341141640),(806,46527848185438149705185388758982918166),(807,116556353429560),(809,7464550728466248030946107084079208),(817,4259959620605676836575634327325539451248533532),(820,41875225656872440087137695958712680510),(821,4868357698597777092816961115078716),(822,123153423179832),(823,11437274093764252966934),(833,37783101322572609528234026),(842,139104127639708),(843,106390158035979637269012512),(846,138554573168874),(847,3121521),(859,1144046258022211637),(861,213863535337579),(864,8376949636931952490052127688450130),(871,1346600480524247074),(875,255045269985462691974577700889),(876,12654934865557425012774),(879,138554371817629),(881,2576168110281095460022938507722777),(882,77078171594419897242222713),(885,115461271264297046370148446),(891,66526292287513),(893,636374026533547846395690778760),(897,11585118260682169860122),(900,596759038582046463027678879880),(904,633898146602654643219580125360),(906,139653682085999),(924,35228436571512879133138696365775970362),(925,136904701305001),(928,72846082666531905810735257),(939,15237492543925791449141),(947,2676407961353707338362079494022632949710291009),(949,117661972242488),(953,240188780772717486579110027289),(957,14093884489946221781051),(965,9445881516151193452734),(977,1040455223880638665),(978,1121527164602867913),(987,767587509710569431545368182843),(991,3800475159739217780754),(992,213859441066002),(993,216058464321554),(994,216059135492124),(995,218257487577106),(996,220456510832658),(997,222655534088210),(998,220457182003228),(999,27448164398),(1000,1715938534814793778),(1001,3121461),(1002,122060489179327),(1003,37782510914149167374155801),(1004,3547457),(1005,12654903335411828588576),(1006,2832537682061970287523645012537562451717800006),(1007,12581116359116990382112),(1008,213310356422684),(1009,77380144848956864553558189),(1010,217708402933788),(1011,1013431976378949785),(1012,222656205258780),(1013,279805582297442758076450644041),(1014,26105987118),(1015,3416427),(1016,26575749166),(1017,120409543688347),(1018,631420150461132660555381678169),(1019,3542202753600629358638),(1021,3219733),(1022,3252501),(1025,2877935295168946298898),(1026,2547993),(1028,93696436884977388666372121),(1029,77380439803184168842821785),(1030,3547417),(1031,3186971),(1032,3219739),(1035,9445602264933326913597),(1039,72846562344937564031951017),(1040,3219749),(1041,419242000635677959327998158467071926878236),(1043,72845197051658138817970329),(1044,140204444442817),(1046,92367097372725),(1047,29017651170518961221894172),(1048,3894683212002009001029911754457138),(1049,1711436584052072507),(1050,3547433),(1051,3186987),(1052,93091900179183281316896793),(1053,105561236906037),(1054,7017946483097062294205434597572642),(1059,77380144799411770624311449),(1060,3449141),(1061,427444169070258131296160701311447841546259),(1062,623979815249778180857082904730),(1063,3547445),(1064,93694149362606511313272854),(1066,3449143),(1067,2941239),(1069,93090424327064095132254233),(1070,1765480878152605755),(1071,3383611),(1072,3416379),(1074,14020097521897586565173),(1075,309512516130751096919064748057),(1076,77380144799411771899814089),(1077,2877980340513350795310),(1078,1139516821147672730),(1082,15975173135897138233376),(1083,3383643),(1085,15385134055459090219058),(1087,123159665344601),(1088,2877980331165824024600),(1089,114859537981652103437107245),(1091,1085496718316462281),(1093,3449161),(1094,14093884488297558581335),(1095,3514697),(1096,3187019),(1097,3219787),(1098,1139534415615500477),(1100,70125113998057619821199513),(1101,12482699315),(1103,93696436785893249061896230),(1104,54500619714577705414151697723537342472),(1105,1860053722890649650),(1106,1896082519909613618),(1108,96720780868629033600426043),(1109,3449173),(1110,227807264501303328064137478169),(1112,1967626492090138552566260229922841),(1114,3449175),(1116,3514711),(1117,64382716246792943017574548),(1118,106389641527147773230243913),(1119,1148554809278423230),(1120,3416411),(1121,1878068121400131634),(1123,3514715),(1125,8121024597),(1126,76775054641742661075501208),(1127,999917328266371222),(1128,12544182334724164263965),(1131,3023201),(1132,3514721),(1133,3219821),(1134,1927607717301207090),(1135,5172593872577598755269691473051769),(1136,1058466322244468931),(1137,136901613240344),(1138,66528037240873),(1139,11585118262331840045082),(1141,3449191),(1142,3481959),(1146,63144699026110621331012191122962735159),(1147,15532428756830967447588),(1148,3481963),(1149,9298240007917838893258),(1152,1117015867252736089),(1153,93090424349585941761245209),(1154,8458314516293490135022326528827442),(1156,9445818464106941358256),(1157,37782547861691507384213557),(1158,29319587364913703173922841),(1159,1071986469458288813),(1160,119859250700411),(1161,968378385838825619),(1162,8043600154838470156311),(1163,119855156830301),(1164,123155503849561),(1165,131957099831405),(1166,136350717059177),(1167,123159530381401),(1169,3416445),(1170,7084387493899240202298),(1175,14056689230934203318308),(1176,115153763410032676957593625),(1185,7969682565354519453717),(1199,1744948),(1201,123709890977964),(1203,900812292571930729),(1206,1032513932520806920036964327474),(1207,8634076146023561117843),(1209,14765744330),(1210,69124237313642618940594144473237594162),(1212,136352864542825),(1213,4787126568747871563520468321624224),(1214,1144046259231162536),(1218,819754098429468760),(1219,42208100588053022139126733135822946388),(1225,136355549610089),(1226,136355549347945),(1228,111225344864161881983033385),(1238,8633913996089433268287),(1243,37783433282878050377572372),(1244,1040442578087477443),(1247,119859250716795),(1251,15385404311570182062162),(1255,1144019870682701883),(1256,8892393620595224207441),(1267,616564265748172726876153389249),(1273,12618036870511374032969),(1276,104465886920859),(1277,1148554810352263390),(1310,326704306838678756196893719971230219206721),(1317,109957673066581),(1321,100063678832697),(1324,12618036868861838139465),(1327,5172631015010460470246102477267126),(1331,1117015867253227609),(1332,123159664599129),(1333,136355549855849),(1334,11437274092114985525270),(1335,1148547113099706551),(1336,1117015867253129305),(1337,8855473099851233566804),(1338,42373828077689042798747800180724400152),(1339,864791195288543289),(1340,17046659179),(1341,66528037625944),(1342,9150593984538440835128),(1343,66528037625912),(1344,972895730301067417),(1345,104465887043737),(1346,65288746528717261354745992),(1347,8855301913036406325303),(1348,4612172439626495467540),(1349,26307313710),(1350,1148557008100139198),(1351,3800380596242677555218),(1352,76473450493255292561400001),(1353,14020088513050138124341),(1354,1720444884026351671),(1355,1071984270166810819),(1356,3383607),(1357,1148538315932778694),(1358,2804202360970796040210),(1359,105565196853305),(1360,14563614824),(1361,351322555464122396),(1362,1040432681274646678),(1363,846815672224788684759831724086),(1364,77077802704581567291572443),(1365,3137877),(1366,2810197),(1367,93694961032856553415655449),(1368,106115490078874),(1369,75264155680204696317083794),(1370,140203706212539),(1371,139654083764327),(1372,1148557009375576286),(1373,6863008519278859657242),(1374,100067035119783),(1375,9445854480257496047785),(1376,762647233610799449376683343892),(1377,1085496718316355754),(1378,1121523314097201315),(1379,1071985917487964323),(1380,11363757331797856657444),(1381,1040449725718405270),(1382,21945237550),(1383,1040449724912836774),(1384,314473646274547786197221392422),(1385,3137879),(1386,11806208975238511067165),(1387,14020363234275937181756),(1388,1148538315932745878),(1389,3383679),(1390,3416405),(1391,3481969),(1393,1967621538214139726163142689194009),(1394,139101912703165),(1395,75264524646595421894131848),(1396,105561237159991),(1397,1058467972921188506),(1398,12544200351321898524692),(1399,77380144655277889710006432),(1400,120410953269398),(1401,1148541614467752086),(1402,77380144799411771564171424),(1403,869299193969549462),(1404,8438017250200515007395096481423410),(1405,1720444883154198590),(1406,3137845),(1407,1153061708514517182),(1408,1391679361644118066),(1409,1121500773102297238),(1410,596759038729728524000725369008),(1411,77380144655278989221634208),(1412,124826276897692723404488783),(1413,12654718666383810674710),(1414,314474552268048828302413512757),(1415,1720444884831821886),(1416,12986944727088997507152),(1417,13208440772759499882534),(1418,139104396091548),(1419,1013430327178879126),(1420,3416373),(1421,869299194237984938),(1422,160950945671164982053787009060),(1423,74961665921338912087130233),(1424,14130642861308592717856),(1425,1071984270166909129),(1426,14093884496543493054526),(1427,1148521271623344282),(1428,1071984270166646953),(1429,869297544769233046),(1430,3121493),(1431,1148524020133961878),(1432,77380587593332631518388400),(1433,1391681012522254396),(1434,11363577188362450542617),(1435,4706088541220902511881684358848665),(1436,126457260597445),(1437,77380144655277889508679840),(1438,77380144655278989020307616),(1439,108202919607636519910301769),(1440,1535797300109885534),(1441,3383639),(1442,28413151358217949832331284),(1443,14130629347210840129606),(1444,14093884496543291547703),(1445,115457101795684295102701623),(1446,1148554810352296158),(1447,3137917),(1448,4686036005156035461182),(1449,101167350997015),(1450,14093884488297558319159),(1451,66526359593015),(1452,14093884482799194873911),(1453,66526359593013),(1454,76473450290568017609162921),(1455,1148550411634417830),(1456,968391031161823382),(1457,140754603065537),(1458,4077244706686494667585091468992662),(1459,1153027620096835735),(1460,999917328803635350),(1461,1139516821349032106),(1462,131954818482281),(1463,121510263562434),(1464,1906764406487333368679663697018905),(1465,136904298930262),(1466,136903761068118),(1467,8560329690579020873890),(1468,1067481769648562348),(1469,819721658474078273),(1470,1148524020133863590),(1471,70126220762173494508462216),(1472,38388006954229444257472567),(1473,32342123319906909152313362),(1474,1270064578511994907),(1475,14020088513049064382517),(1476,103366958029716727928602697),(1477,102762273749971679968665625),(1478,11806208973589176557600),(1479,864791192134148181),(1480,72846304040963891955007624),(1481,1071983718397690025),(1482,7121298999746992873625),(1483,1053964373293809818),(1484,544992184660041753),(1485,544982289055416361),(1486,108203546810446375008264233),(1487,108202698242201286250930214),(1488,111225344855152483302449200),(1489,111225344864161882050404425),(1490,11437274092115052650518),(1491,945862360605771472568673362030),(1492,13208440772759567261766),(1494,9445818460807668277424),(1495,1044962120432017571),(1496,126457259958360),(1497,1053946778960019610),(1498,972882535221764232),(1499,29319919505400516070252573),(1500,102766738411480520912969796),(1501,72846340749793457857699976),(1502,105564391546937),(1503,314464578630037007611051024409),(1504,103366625956796554161872921),(1505,544983938322858025),(1506,106389051217826615440973849),(1507,66526963572761),(1508,302086991736597595949030228018),(1509,304561662667983292341269348374),(1510,66526158266393),(1511,65289927183393321821347976),(1512,544992735221162009),(1513,65289927228437014676447368),(1514,115764019183014166433300550),(1515,3137847),(1516,105565331120191),(1517,314464276250909056229360156710),(1518,6369300595361726433589034565935130),(1519,106389641527148872808964169),(1520,93090424304546096995401753),(1521,106389051217826615239647257),(1522,1080990369440235641),(1523,66527433597013),(1524,140754602672239),(1525,11363757335096324431908),(1526,66528037478473),(1528,544988886930481205),(1529,3121505),(1530,309521885637935054162676383776),(1531,1715941285204705374),(1532,4686036005156035477596),(1533,4686036005155095937084),(1534,9372026983113165684938),(1535,128654404575399),(1536,1711436584052023349),(1537,9372026982012914884704),(1538,100063678767145),(1539,1711436585461702748),(1540,42540407629094653052096358730520002736),(1541,14020088513050138288205),(1542,66526292647992),(1543,7748737179928536761279703933476946),(1544,14056711752231344865328),(1545,1071984270166532259),(1546,1053964373293809815),(1547,272378244514564324466885304393),(1548,104465954168993),(1549,631420452913948493647214993608),(1550,1720444884026744894),(1551,98964167204921),(1552,1135039063399309484),(1553,1040453574143418569),(1554,1544804499364626526),(1555,1153061708111864030),(1557,1711437685778645084),(1558,14093884498193632993367),(1559,1148557009912447198),(1560,1720444884227678255),(1561,11363464597822077575204),(1562,140200014946457),(1563,122060220711103),(1564,140754602877115),(1565,140754602877111),(1566,102266795630643),(1567,140754602934455),(1568,93694149362606511313272870),(1569,75264524615086170307109057),(1570,77380144857964064882098352),(1571,140200082071705),(1572,12953510041),(1573,12544222869869724082244),(1574,100067638714456),(1575,139103322218668),(1576,103366367679854926216224793),(1577,126941823295046977894154269),(1578,126451421405291),(1579,14020088508102268690485),(1580,1040435979809480854),(1581,115459500160690985425125470),(1582,14094177263506634424379),(1583,11585393047884370771994),(1584,631425591512805177070622081214),(1585,1040435979876753577),(1586,15385719596536963793082),(1587,9372026982013452738758),(1588,72846562326919315621159088),(1589,981901272838471763),(1590,9298023804342151118911),(1591,1148548761561784510),(1592,71637414930178279128506504),(1593,1720497661725851758),(1594,1058450378654703779),(1595,1720444883825385566),(1596,1153061707239137467),(1597,68010268698602297154412704),(1598,1711436585126076507),(1599,9187383865151929393302),(1600,855787295844130979),(1601,60755311598650549368701076),(1602,12080996517),(1603,116560313409685),(1604,1711437685778645052),(1605,8523206504556082290853),(1606,38387896242237607397441615),(1607,93094372344644627551658034),(1608,232759326963731764562383650841),(1609,1121528813333258409),(1610,1008926177526521949),(1611,841875396936855634204349661276),(1612,1711436585461702716),(1613,12618144953603694714950),(1614,873802793932513442),(1615,117661368910023),(1616,11363613216609780801565),(1617,52177918776150750412983125186453930002),(1618,14020088513049064284189),(1619,14020088513049399828509),(1620,1153061707440644286),(1621,130307832766626),(1622,2072628),(1623,132507057873052),(1624,77380144799411771899748512),(1625,963886874597425235),(1626,14966816955),(1627,104466222637217),(1628,11437846119095173709927),(1629,9445746381771073093816),(1630,65289410679062857581273236),(1631,70126220946838673564442820),(1632,11437373172956055117849),(1633,72846340934452039373889689),(1634,77378373745326615895974041),(1635,41210956487186993291531205094705529025),(1637,65289410719595254227607702),(1638,1135019818925662388),(1639,1053964373293809811),(1641,131954281685163),(1642,1720444885033402430),(1643,14020097521898660306997),(1644,544988887064780853),(1646,139650460000379),(1647,114855037223831836369363029),(1648,1720444882952609847),(1649,128657491206267),(1650,58033051441885882312204330),(1651,864791192536604731),(1652,106389051217826614904102937),(1653,138554170097787),(1654,1085498367583789254),(1655,1085498367852232860),(1656,8892402629444485013660),(1657,1720444882952659003),(1658,819747501359702073),(1659,4169401054355521896476),(1660,96718677547955176495046704),(1661,9150593986731625611357),(1662,11437260581316170539046),(1663,1144037465285902431),(1665,105565599555647),(1666,864790095776915513),(1667,12617996334815991488534),(1668,14315105791298295660616),(1669,127008694264009),(1670,2877980331165823991829),(1671,66526963474457),(1672,123159933796447),(1673,479136349937748310583237863599672643518488),(1674,2804193353771474190360),(1675,109959283810407),(1676,1878069771338784859),(1677,2039932),(1678,155585324793874),(1679,15385156568508015271989),(1680,7768464964888094933078487689764914),(1681,27505866598602031528951835),(1682,314474552046588807580907618329),(1684,96718234826099056934559785),(1685,96718751551107552183230505),(1686,8781695141205104722082),(1687,9298059801250782437461),(1689,1008923978503880793),(1690,38388006895682099480059957),(1691,8855491107651666583633),(1692,309521886043610281603397730324),(1693,11363487112521276825641),(1694,9187564034978299257016),(1695,968378385838825625),(1696,968380035508920473),(1697,36876037950912123319640114),(1698,96718677547956825762471984),(1699,127008023158985),(1700,4259921471595942828635844380384738257152475160),(1701,15385134050510482464818),(1702,1878059874593038386),(1703,999917878961954969),(1704,999917329071923353),(1705,109962438058089),(1706,119855291048031),(1707,106389641527148872808865817),(1708,7140002437647005208856540536709144),(1709,213860716535842),(1710,12175328514744127152194),(1711,2072696),(1712,1535794549719973938),(1713,1015928),(1714,66526963736632),(1715,1121523315708190921),(1716,11363739317399145783337),(1717,12617996333166656921670),(1718,6490680577825688097965428208623653),(1719,1085496718383702214),(1720,3800475178432660357138),(1721,3121467),(1722,8892344074404938457281),(1723,2072660),(1724,115759333264081156944863273),(1725,115154685747236362636640330),(1726,1153044113106895024),(1727,594281343638898664397738393736),(1728,141304224506047),(1729,11363577187812761837597),(1730,12617996333166656921622),(1732,140754603065567),(1733,15532708008047558549554),(1734,66526158331960),(1735,11843372712351337291829),(1736,8855491103255029473344),(1737,131957099847791),(1738,115461271246285942704291899),(1739,1148554809949610209),(1740,16643719224),(1741,72544109475053028991615112),(1742,136345952100408),(1743,1153058407294771353),(1744,1044953322190848072),(1745,1040449724912705686),(1746,1040449724912951449),(1747,38388006900180751506399285),(1748,9371810782839703584831),(1749,1144031967324389459),(1750,102266125508775),(1751,76776087785534670671364308),(1752,58035154767076534862487637),(1753,1085498367583903945),(1754,9372026982009962094644),(1755,1148550411634155686),(1756,12953264182),(1757,72544109330920246581969032),(1758,636378258511961931172651204800),(1759,14020088499304699224117),(1760,12544348970109601751060),(1761,1153061708111864023),(1762,314474552120465857517694918681),(1763,7822257256847622438975),(1764,12544200349672429494291),(1765,1711436584052285500),(1766,131956831412335),(1767,85232591079599731799973909),(1768,1711436583985127484),(1769,756674562896650293),(1770,1008908583193346175),(1771,15385147566257972330546),(1773,100065759666233),(1774,14020390286112150356027),(1775,1745016),(1776,116556353511513),(1777,2804103279580172009500),(1778,3121473),(1780,1040449724778561682),(1781,106392851332676941710590039),(1783,968380035307593881),(1784,164382088986652),(1785,14020088499305101877301),(1786,309514329740872988889262284853),(1787,104465954168987),(1788,218259971137554),(1789,12618009845614873600022),(1790,12617996333166656790595),(1791,1148557009375445182),(1792,1720444882751512638),(1793,58487999441028388546279534619038810136),(1794,38388006895678801146454041),(1795,102762089264516544363667485),(1796,12618144953603694714902),(1797,1720444883825385534),(1798,8486502191234593341590),(1799,120411020517526),(1801,1085498367583641769),(1802,1153061708111863998),(1803,1121528812863496361),(1804,118210252177591),(1805,9187564039926101582008),(1806,1040437629345521833),(1807,12483649701),(1809,102762273731957281459183645),(1811,1720444884026613847),(1813,954873082366664793),(1814,106389051217824416216391709),(1815,11437274093764252966950),(1816,9445854480807251943593),(1817,1040442028197167250),(1818,72846082657525255842046112),(1819,76473450484245892672528553),(1820,140754602877121),(1821,140204712845505),(1822,544992735221325880),(1823,122060556427411),(1824,8892402629446834290907),(1825,1058450378587398298),(1826,77380144857966264442167465),(1828,106663836426386),(1830,14056711752231344865312),(1831,13245334270802993619031),(1832,1117024662405980248),(1833,11806407135271785529389),(1834,1058467972988494019),(1835,114855996598637757629038689),(1836,1711436585125814331),(1837,130857655181387),(1838,102763306749625409194270793),(1839,14020088513048594522141),(1840,12416131160),(1841,103367843513966311968006217),(1842,864791194214801496),(1843,126457461932231),(1844,8560081976655522889765),(1845,38388006945224995593953350),(1846,2804229396314603225116),(1847,116561924382917),(1848,945856920660845050928582049886),(1849,4686036005154961473596),(1850,117661167575203),(1851,75263602201309745218134152),(1852,1153061708312879291),(1853,1148550411902787771),(1854,7859218298442515423265),(1855,954862087989067925),(1856,855785096552456355),(1857,1071986469458370723),(1858,11437553318590417379366),(1859,1711436585125765173),(1860,12215287859),(1862,968374537346662553),(1863,1148520721666203814),(1864,35893516918732067089340439754902528053),(1865,106390158162085375443140688),(1866,12544348973408069525572),(1867,11437553315291949621286),(1868,945844527437150500862756339806),(1869,3894673300019213868088168278302770),(1870,122060287959223),(1871,6369300595361726685791717236916250),(1872,1121518916252016793),(1873,122060287959231),(1874,140204444491991),(1875,574473699433001615455245844616),(1876,130857655943211),(1877,75264118629071318338977942),(1878,9298023808193998979221),(1879,122060287959193),(1880,9298167941526634266821),(1882,76171182081805395611517137),(1883,122060489179287),(1886,140754602934423),(1887,140203706269847),(1888,96718677692073663307112473),(1889,37783433354953788840624178),(1890,3691844252222613935411279723765814),(1891,1121528811856863385),(1892,102266796671027),(1893,2039860),(1894,1535796200598241372),(1895,4686035996358868475963),(1896,1121520017173307590),(1897,120410952859795),(1898,70126220762172394527023240),(1899,4686036005156035239995),(1900,14966784183),(1901,38388006945223346661892151),(1903,69823546630451913219596438),(1904,9445854489603344892057),(1905,106663500783767),(1906,11437553315291882373142),(1907,633898146676459638312316526792),(1908,574473698252265855907775398024),(1909,118210520432791),(1910,140203907596481),(1911,77380144655277889710039200),(1912,77380144848943669944123561),(1913,72846082666532455566549145),(1914,14020097521898660520021),(1915,14765744319),(1916,968378385771577491),(1917,1121527164602491046),(1918,8892344068356080902325),(1919,119860459299015),(1920,108202661326181395658629161),(1921,8707921659766498492578),(1922,139654889947259),(1923,1720477324451766382),(1924,123709890928812),(1925,954871434978828435),(1927,139654889168955),(1928,1117024664419246168),(1929,131956831363160),(1930,7969822202790015082632),(1931,105015709982886),(1932,17181958382),(1933,75264155603631956639121576),(1934,2367765),(1935,1445724207110955067),(1936,66526292410393),(1937,77380107905923624212168864),(1938,66527433334839),(1940,140754602672223),(1941,968378385771602073),(1942,103915929772194),(1943,123155503849576),(1944,66527433515093),(1947,983092),(1948,9150593986731289845845),(1949,126455112474729),(1950,8560329699376322068646),(1951,128655545548971),(1952,1148544911525994665),(1953,1153045214430691536),(1954,864791194214801465),(1955,1148557008301646014),(1956,1040432131384615062),(1957,1040435979809628329),(1958,8707921669112951423148),(1959,9408924972110560370878),(1960,9408915964910835785895),(1961,161083554103324),(1962,77380144857964063808290984),(1963,127006546518185),(1964,869298094726373530),(1965,1040437629076971670),(1966,118210453495974),(1967,96718677547956825762471968),(1968,900803496478711893),(1969,855785096552431769),(1970,1148519072331514009),(1972,1153061707440644279),(1973,9445881515601370595550),(1974,4612172441275964235802),(1975,140203706294455),(1977,6936804533563641110676),(1978,1148547113099706558),(1979,8560212598639050645640),(1980,140754602934459),(1981,72846303896839356083912840),(1982,9445746394416463519904),(1983,633898146602654634422681567400),(1984,104466155389079),(1985,12550750359),(1987,7932964742889254887528),(1988,940902137525071675266087878709),(1990,123159530414173),(1991,1008923978503487577),(1992,963886880704323638),(1993,123153825914967),(1994,139653010866271),(1996,136354475982937),(1997,5152356028814992302041032736047228),(1998,123159664599144),(2000,9372063005311704694879),(2001,123159664648287),(2002,139653681225851),(2004,15705358435),(2005,9372026976514685665375),(2006,9372081019710214209631),(2007,12655029451594557562933),(2009,128658296529007),(2011,864790095776915560),(2013,138554169614459),(2014,309521886043781438182393307189),(2017,9298240007367345021140),(2018,7932973756138441334953),(2019,1144037463138140328),(2020,136353804877928),(2022,139654890078331),(2023,11585118262331840045098),(2024,1148556459216953531),(2025,136355079962836),(2026,14131340990727144865978),(2027,864791194214801512),(2028,138554573144173),(2030,105564391481393),(2031,1004422027338637506),(2032,105565196886077),(2033,8486502191234794717339),(2035,1747465381138309164),(2036,123153423212629),(2037,17046675579),(2038,14020606488581078204476),(2039,767590531287203668070379274278),(2040,963886881912594536),(2041,138544975421525),(2044,1720514708115996782),(2045,100067638714425),(2046,9371765743541136859193),(2047,94905178138070439944429594),(2048,72543445194081598597414971),(2049,6896573926458951659654898766200886),(2051,954873080286224471),(2053,122060220711067),(2054,130304208838818),(2055,756688308402659385),(2056,986401031960412306),(2057,128657558905023),(2058,864795594610581672),(2059,873787398487720084),(2061,1711473424000327772),(2062,5111721881337973624267107631841374),(2064,106665447014548),(2065,963886878691369049),(2067,76775644937549720843518036),(2068,1135024768069632083),(2069,106115221610646),(2070,954873082366861401),(2071,1058467972921188543),(2073,945858734049547451274579886174),(2074,4686036004055584063548),(2078,767598994579597709721581092926),(2079,12617996332616766644249),(2080,100067638714472),(2081,14832672962),(2082,105565600006207),(2083,15704998011),(2084,1117024664420090068),(2085,136353804623976),(2086,1711470121371533372),(2087,762647233241855545310276395044),(2089,111228259710937055728861288),(2090,8855301946572114747451),(2092,15385134050509878386741),(2093,864793395117137981),(2094,9298167937128117272665),(2095,9297996782744386895935),(2096,1117015867118518361),(2098,2580791),(2099,8265105231898758324310),(2101,1116998272919437369),(2103,1013430327178879174),(2104,1153061708313092289),(2108,15637356632),(2109,779216205366214819),(2110,66527433597015),(2111,9298167936026860560442),(2112,1873567270283206711),(2114,819738703185780789),(2115,7084387462558729584693),(2118,1117010369560379481),(2119,77380144799411771899830473),(2120,8855274923878597517424),(2121,9445872506202152771771),(2122,114855037250882571191926876),(2123,114857324674172611166445660),(2126,9298167937128117018710),(2129,115461271264321231934931038),(2132,14020534418892412371004),(2133,116561655308377),(2134,855787295844212909),(2136,1008922878186299496),(2137,77380144799411770624581785),(2138,14094177263506634522718),(2139,959373384130699413),(2140,72844901930781155238682784),(2141,116561655562329),(2145,109958075703367),(2146,8302039256290846113877),(2150,66527433498697),(2151,15347970323293260890150),(2152,66527433597001),(2153,1148557009375551710),(2154,8892344059559652270249),(2155,8191327264457073377433),(2156,77379554359467530467483801),(2157,544992735355641912),(2158,7822320312739561152576),(2159,72846082585455016682102953),(2161,77379554490088964776108233),(2165,1482836),(2166,873797844385079445),(2168,1008922872884437017),(2170,14020534418896909189245),(2171,940910600448629962464596279382),(2172,1153061708514549982),(2173,77378373754329416634466457),(2174,77379554490089513994952861),(2179,1153061707239325911),(2181,103371644043211575629905993),(2182,14020390286112150470748),(2183,103371644043211582743494744)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68c254c79f0f15 0x170c2538b1f0347 0x2c7c19d82c1008e 0x36f43c442c1808e) (w 0xce40d1478b8f1a 0x170c1608a6f0dca 0xbb20d1c4a7008e 0x2912160c2eb1fce)) (q (w 0x1c7c24e41a38346 0x170c3c487950fea 0x3be46f442eb8346 0x2347a88ad918b2) (w 0x37fc36582eb05db 0xbae2e181a318de 0x41c08185bf15b1 0xd7c0ca8ace893b))) (q (q (w 0x26141368cf5049e 0x166407b80f50e5a 0x40460a854d0806 0x2a6c57880fb0106) (w 0x31847a78e51075a 0x1fd424e82eb008e 0x68c04585c30346 0x1b2c3cf88de85d7)) (q (w 0x12743c48c6f05d6 0x992175c5c30346 0x23424e87f51cc2 0xbae0d185c305d6) (w 0xbac7ba8d811b85 0x306a253c5c30346 0x68c2e187890ed2 0x233a372c4a705d6)))) (q (q (q (w 0x1b947eb87698106 0x434c53581a3151a 0x1b9625382eb0b86 0x1b940468aa1098d) (w 0xbac25390d314d6 0x3992372c1a30b86 0x131c26783430676 0x41c56c83b30ed2)) (q (w 0xbac372902f094e 0x36da253c5c30346 0x398405546e582de 0x37a437282d30036) (w 0x101c2cc80f51da6 0x131c2a9854d0a5a 0x40c1ed8db315b2 0x3dd4364810701fa))) (q (q (w 0x170c0d184a7008e 0x1da473243db85d6 0x40bc1ed8ad90766 0x1e2c08384c7099e) (w 0x68c2e182eb094e 0xf846108f4c8dcb 0x1da456c8c1b0766 0x1fd67e880470106)) (q (w 0x1b9419d84a91e21 0x233e17585c307b6 0x43c44a484e7129d 0xcec25487f5119e) (w 0x170c0d180470dca 0xf6e1ed84a705d6 0x1e2c59780470e45 0x129c1ed8343011a))))) (q (q (q (q (w 0x68e0d185c305d6 0x3a7a175c2d31761 0xf6e491886121ea 0x1c5c0d1c1a31489) (w 0x8ae1158156894f 0x11c01d8a5f1551 0x170c254c78d0686 0x28f452146e58346)) (q (w 0x3f6463289070ca6 0x1e2e310864113b6 0x1e5c41482ef0076 0x129c37286a70346) (w 0x67c52347f5808e 0x97a467cfd91352 0x3c40ae810d00da 0x8d418f85990c36))) (q (q (w 0x31944298b970806 0x2dc2df85530a9a 0x1fd44e189db119e 0x20a4177803b0b86) (w 0x129c37289a90efe 0x1fd602381a30f2e 0x2dc467c8cf13b5 0x1fd42aa907f0a9a)) (q (w 0x20a402382ef0b86 0x1fd625381a30f2e 0x290c3b3c767148d 0xdbc08082690552) (w 0xec2e186150b7e 0x11c2538fd913b6 0x9a60d188290d4e 0x4044015873b0455)))) (q (q (q (w 0x316418a800f06f6 0x40406580c51606 0x28f4329422b8d3a 0xdbe7ec86210c82) (w 0x186c38d81710ecd 0x31944838fd906de 0xdbc38d864c86df 0x3c4086806d0102)) (q (w 0x100c6328599100e 0x8ac5cb85530a9a 0xbbc01d89db04d2 0x1a9c69981a31052) (w 0x11c25385c31d62 0x25cc64f822a84d3 0x1fd413485550a9a 0xbbc01d85c31d62))) (q (q (w 0x1e5c41484a7008e 0x8ae372877f0346 0x28c44e188a9148d 0x148c632887113b6) (w 0x18fc3cb83ab07ce 0x3f6455d8a4684d3 0x9a45cb80b713b6 0x8ac41482ef0076)) (q (w 0x11c2538eb51d62 0x9a60d187970b86 0xdbe1d5873b1e35 0xdbc60a8edf172d) (w 0x193664380ae86df 0x3ac475a836f04d1 0x1e5c023803b0b86 0x1dfc11584a70346)))))) (q (q (q (q (q (w 0x1e2c30d422b8dca 0x3b2c137825902ba 0xc742df8c6510a6 0x8d441489db0206) (w 0x1a9c4d482ef1386 0x1b1c25387890686 0xec2e1822b0f0a 0x1532134c0470346)) (q (w 0x1e2408182690aaa 0x3a6a134c5c30456 0x3b244298ecb1c5e 0x31940d380130cd2) (w 0x186c00a871b02ba 0x3ad42df83eb1e36 0x276c081831d2026 0x1e241a187850d8e))) (q (q (w 0x129c41485c30456 0xec134863f05de 0x97a009c1a3008e 0x319430d885302ba) (w 0x2b64262806d0e7e 0xc7c11a80b70b7e 0xbbc4e189db119e 0x26a424e87891052)) (q (w 0x4c25486c7094e 0x11c0d1803b0b86 0x4c24e84a905da 0x11c0d1803b0b86) (w 0xec439986168027 0x1b243c28f75205e 0x68c2e1803b0026 0x36b433c41a7808e)))) (q (q (q (w 0x1534115c3e11f86 0x40c0d3863f0c32 0x3dd436484a713f6 0xbbc2e1803b0026) (w 0x18620d3c0470346 0x1534263822b0e7e 0xbbc0818107034e 0x1e147ba89fb094e)) (q (w 0x11c01d80130d92 0x30fa009c1a30b86 0x6fc16541a38b86 0x8ae08f90fa834f) (w 0x280c12fc4d51429 0x3c92176c5a304d3 0x26844e9836f94e6 0x4c3c98a46894f))) (q (q (w 0x170e26a8a868953 0x17bc2e18a7b135d 0x3c92253c4a709aa 0x27544d18a170c46) (w 0x26ba253c4a71436 0x16d44e489e111ea 0xdbc4d045ef8026 0x248c43085ee86df)) (q (w 0x2c5a2f7c9c920aa 0x21445ab806d099e 0x8d413d85ef10a6 0x4c4e489e1135e) (w 0x16fc2ee84c48bdf 0x194e00985b50a9a 0x19a61708d831045 0x16d43c4857d1ded))))) (q (q (q (q (w 0x1b962548a470026 0x302a39fca7b13b9 0x11c32747678d12 0x294c1a18a748f17) (w 0xa4414982870f42 0x1b2c7b784a68feb 0x1e2c3fa87a10f3a 0x274a253c013008e)) (q (w 0x11c00987a1181a 0x1e84574899c8f17 0xa544a247f58026 0x3d2c541882392ca) (w 0x5c47b289449153 0x22a44c18d05051a 0x13543fa826d0686 0x1e2c00987a113a6))) (q (q (w 0x135439f8047094e 0x11c25389e113a6 0x129e00987a10f3a 0x285239fc3431e95) (w 0x316473244a7894e 0x2b6426785091bd2 0x127408080cb162e 0x194c00987a10b6a)) (q (w 0x4c3ce85b503ce 0x285a065c4a70ca6 0x1e22253cc0d14fe 0x135453d4653867e) (w 0x1f923fac9dd0f17 0x15aa454c6850d0e 0xacc034456b8196 0x25bc2bf80b3015a)))) (q (q (q (w 0x438c2f38969002a 0x133c81186311e46 0x40c08380fd1e4a 0x30fc50489a10946) (w 0x1b1c3c48347008e 0x233e00985b50f0a 0x16d43c4834316f5 0x285406588cf0026)) (q (w 0x48442389e8919f 0x2dec251902309be 0x4c2da83471ed6 0x16d448244a3808e) (w 0x211c4f548df8026 0x2d5c087894b09d6 0x9ec4388351179a 0xb8c11a831f11be))) (q (q (w 0x128c4fe89bd1346 0x16d43ad8f6b19d6 0x233c0d180470026 0xd46372856b0196) (w 0x2e3a251c5f913a5 0x11c00984a30bf2 0x128c2fc89d48947 0x32c1a881a30026)) (q (w 0xd4424e8ca886a3 0x291406580130b6a 0xd466eb90ce8197 0x3c940ae86210c31) (w 0x270c4b688531882 0x16d47ba831d0d92 0x226c13d84a90026 0x1e843c98fd113b6))))))) (q (q (q (q (q (q (w 0x127606589a90026 0x128e4e286230acd 0xdbe1b7827b094d 0xdbc4ea87f513a5) (w 0x39541d9436f9352 0x2c5c56c85050bba 0x293a253c0130b6a 0x128a254c27b14fe)) (q (w 0x4c3d087931fa2 0x214446f88528947 0x128c3a68235063e 0x129c036827b0952) (w 0x1e743d0879306de 0x1e844ed80470026 0x188c7c344a38026 0xdbc25384a31356))) (q (q (w 0x4c3ce87a1008e 0x17bc6068a1a8947 0x26bc4f0874d04f6 0x128c4e48a5d1412) (w 0x1e740658fd1093a 0x11c00987930f42 0x16d45378a3e893b 0x30d44a544a38026)) (q (w 0xa1c149878b1312 0x1274251847314fe 0x23425344738196 0x128e00985b514de) (w 0x4c3d0847313b5 0x290c065849d0946 0x399a239c0130f3a 0x2c5c56c85530a0a)))) (q (q (q (w 0x16d465481070206 0x17e41b7449d8026 0x1b4c613849d0346 0x11cc02380130b6a) (w 0x170c4d7436f8196 0x128e5048a1b149a 0x129e349890f0dfd 0x127402390f90945)) (q (w 0x68c00985b5184e 0x68e065847306de 0x68c52186c520e1 0x2914065847306de) (w 0x68e13c89588197 0x414a1b7c2ef1385 0x19047ec8c65120e 0x1e643c286a70c42))) (q (q (w 0xbbc2da871713f6 0x4c065803b1b2e 0xec4fd8a43008e 0x4c06580470b6a) (w 0x26a40ed825888e7 0x1c6c1908ec91d96 0x31940ae817510a6 0x2e5c2df800d0c36)) (q (w 0x1e64081831d13f6 0x365c38b8473117e 0x32c17785b50076 0x32a023c013008e) (w 0x30fc02342599052 0x32c00985b50f32 0x13544e9401384b2 0x4c524404793aa))))) (q (q (q (q (w 0x28547fd8c0c8197 0x12fc63342599406 0x21540fe44738026 0xa141928809093b) (w 0xbcc2af88ac8947 0x35b444f44a9850a 0x212442a87d90486 0xc9443281fd125a)) (q (w 0x363c1a744bf85e6 0x20ba1a7c2f3042e 0x320a2b5c7e5090a 0x170e03d85b5823e) (w 0x3f222eecc95148d 0x5b40d745ef94d6 0x29ac825462382a2 0x5ea372c71b0446))) (q (q (w 0x6c444c813d1892 0x20c15c80150dca 0x7e47b9802a8dcb 0x32542ab8a2c8f17) (w 0x17bc32486e48feb 0x17be28685190a46 0x2852404cc952099 0x65430d48299bf6)) (q (w 0x41c007835f0756 0x3b54051824f00f6 0x17bc32182b9002a 0xeac7bb40a18142) (w 0x2840fc807b001e 0x542f786431daa 0x55401540a18572 0xfbc1f6842d03f2)))) (q (q (q (w 0x3c65e83ab00c2 0x28403d8107023e 0x190c15c80151daa 0x2860068ea680f7) (w 0x179203dc07b0dc9 0x11dc50840a396de 0x1fd424943ed88f2 0x192c7e945ef87da)) (q (w 0x4c032407b80f6 0x20c390807a80cb 0x1b960928cbc80f7 0x1f7a3fac4791449) (w 0x287479c85ef0b3a 0x1ca45338a0b1456 0x22623efca3114d6 0x332a0a9c153043a))) (q (q (w 0x3a423c07b023e 0x11a41f583898712 0x545dd802b002a 0x1943ef48518572) (w 0x2cdc0d847df8c92 0x412244dc2b9002a 0xcdc5ca48bf8446 0x22fc44c889b049a)) (q (w 0x147c29184cf0fbe 0x2ac423850d0a32 0x1ec00a82b9023e 0x1840928c828fbf) (w 0x124a45fc07b0572 0x2444598add1fe6 0x28545018a3108ee 0x143428c851f099e)))))) (q (q (q (q (q (w 0x3ce42ce8b44919f 0x1ca45058a2b143a 0x23d631088df9462 0x226c1118a6b11bd) (w 0x233c0098b2f11ea 0x143428f84cf00f6 0x233e42385190a46 0x214444c800d1c91)) (q (w 0xae41118649104e 0x233c1cb8547117e 0x16c4238523099e 0xae43ef810f0156) (w 0x16d22a3c07b002a 0x1ec15c85470092 0x54a2dac71f0a8f 0x26e20a9c5b50c86))) (q (q (w 0x190c28c851f094a 0x3c42380150b6a 0xae400a86431daa 0x3b541c48e330b6a) (w 0x16d415c80150c86 0x54e45f81530056 0xae40a9805b0b85 0x21441d58e4882a7)) (q (w 0x226408f80ab00b6 0x3b540a982231ef6 0x1ec45f85b50c86 0x226202dc2b9002a) (w 0x88c15c8f7b1916 0x33b203dc01500b6 0x1c220a9c3eb0dda 0x3c2c0a9861507a6)))) (q (q (q (w 0x41c28c80ab00d2 0x7c44bd8369176a 0x1ec01281f303ca 0x88c7bd8899023e) (w 0x1a600a82b900b6 0x56203dc8b30121 0x2ae0d881af043a 0x12cc40180030745)) (q (w 0x1f3c44284771b0a 0x26f40cf89d482a7 0xbcc22e41e59346 0x1a342fb88c283e3) (w 0x17d434641f38462 0xe8e2dd8d4e8713 0x38ac4f684ed129d 0x11760b88ace87d7))) (q (q (w 0x16d603984dd1bf5 0x170e62e89250eed 0x1bb64d385a11349 0x1f3e1e28ead05ad) (w 0x1f7e54490871a71 0x200e2dd8507098d 0x27520f2c1e5143d 0x211e4a58a13178a)) (q (w 0x275a428c3ed18d5 0x1dd40c389a5064a 0x370452348858eee 0x22fe48a8a109133) (w 0x233e6d489cf1249 0xfb642883ed13f9 0x35aa428cdab0026 0x2b4c6b548df8b56))))) (q (q (q (q (w 0x2d6247ac5a5164a 0x45427485a11642 0x26cc5068a65145a 0x2dda482c95b13ca) (w 0x2b6c5ac490786ea 0x2544498901a921f 0x1684767492593b6 0x25960098a249263)) (q (w 0xa4112496d9492 0xbbc4d2496f88de 0xad402887391b82 0x26744bf89a109ae) (w 0x393c59f497b9282 0x26d400989a4930b 0x1f024d7c5a50b3a 0x124420f8dc903e6))) (q (q (w 0x197418641f395ba 0x15401b80351186 0x23041bf868d03e6 0x11e4248841f0e96) (w 0xc1c2430d95ba 0x7cc1c488c28007 0xc3400180550482 0x8c3ff887d11fe)) (q (w 0x38420f87e10f9a 0x37443af849103c2 0x248c56e874b08f2 0x1ec428e8e308007) (w 0x7ce49a877c81c3 0x33e2120c0831b45 0x424264430d9e3e 0x107e1d68389898a)))) (q (q (q (w 0x25bc7aa477d8a16 0x162c63d487d988a 0x26e607b859692df 0x132e28283ad0995) (w 0x241651d85dd1209 0x120624085f51185 0x7c24e4c64509f5 0x7c6192826f045a)) (q (w 0x2b9a4e4c51d1391 0x167445849cf8c8e 0x38242d58c249163 0x27a645c84b693c3) (w 0x27b6111864918d1 0x28f6236864907dd 0x29362ab847915c5 0x7f2527c1e30359))) (q (q (w 0x7bc1144a53850e 0x21ee3aa887a94bf 0x3a5a27dc51109f5 0x2282537c27f02c6) (w 0xbe46444a758022 0x1e6c71c4a878d0e 0x2b6c43b8c0e951b 0x2a8600a8e769537)) (q (w 0x280a554c8551971 0x1d1255dc2e1191e 0x389c4d14acf8f62 0x16ac2a24ad3936a) (w 0x136c2ea454588f2 0x2b8615c8b0695b3 0x2b8e31c864101cd 0x2b9e3ba82090ef1)))))))) (q (q (q (q (q (q (q (w 0x2f3a574c0831595 0x2c0e00a8d4f01fe 0x29ba583c8771241 0x380242bcb9d10ae) (w 0x28f2537c5ab168e 0x150251ec51f002a 0x8dc11c87c707fa 0x16845738454846f)) (q (w 0x115614e8d3e8473 0x24922a0c1e3044d 0x24965188a471a22 0xdcc20a81d71a45) (w 0xb2c29c87650276 0x218c4628927059a 0x2b941b1413b8e96 0x11b429548c58f56))) (q (q (w 0x28aa58fc5e90bce 0x1d1259bca0b0abe 0xa5a59fc2bd0a1e 0x332a5a3c1710c7a) (w 0xd925bbc12b0a3e 0x2e3e1818b7b8666 0x19da5ced0650595 0x1b0c3488701084a)) (q (w 0x2f1633886169757 0x6ae31e82230355 0x1cb2537c47f14dd 0x42c61b4bcf9bb6) (w 0x26fe4df877497df 0x133426383ad0a59 0x302e48c8bce8a5b 0x25764ae82811369)))) (q (q (q (w 0x6544dac6cd0c31 0xd82612c3691837 0x306e61280fd1836 0x72a612cde918cd) (w 0x157c51241cb8666 0x30d602f85d29853 0x292461bcd551461 0x10ac77f8bc4987f)) (q (w 0x282c27689f6978b 0x42341d6902d12b2 0x3176310872a9883 0x423462084cf0711) (w 0x255c2778a089883 0x318607d85e492af 0x28744ac84e113ed 0xebc1c441938326))) (q (q (w 0x27de1c583e692b3 0x293c83d4c6b8756 0x17c46a5414f829e 0x31be3d990fc949f) (w 0x31ee2ac8d7b18f9 0x3702641c1c905b5 0x322677a8b2d965a 0x28044ff805f1d25)) (q (w 0x321c3e7405f941e 0x323e7e690a29917 0x4d626b81351b09 0x2fe25f0c22d17c1) (w 0x235c2e94ca98b42 0xfdc5568bc091af 0xfde4c58a13129e 0x260c4ce87731289))))) (q (q (q (q (w 0x1ac47134aad93aa 0xb6c08182d49783 0x33265ef89ee9973 0x3346521893911b2) (w 0x245261acc351401 0x12e625984b90b3a 0x19e433f842b0815 0x1ddc5a78ddc922b)) (q (w 0x8d42ef8cfc99b7 0x33ae6bd875e8bbf 0x3d8a67cc00d1e79 0x1a246914cfd854e) (w 0x349e11287009a03 0x348a3f5c59d0fd5 0x1eac3b741bf837e 0x352e67b85d29a63))) (q (q (w 0x3556095851f0bd9 0xc4662783111ddd 0x89e1af90ad044d 0x35b6380835b0df9) (w 0x360609587b306d1 0x340c80d82e31821 0x28fa171c9db1386 0x61c5124aa99552)) (q (w 0x21e043800e830f 0x30464e180ed05ad 0x266a6c1c33b06c9 0x18b6764899d0c5a) (w 0x266e5188b251429 0x361651284791405 0x361e4d1847f1349 0xaac19f810904c9)))) (q (q (q (w 0xc7c2ef4d8f8ca6 0xe7436c8b88863f 0x2e262cd8b4c8db3 0x368e70a810b184d) (w 0x255451385b11321 0xac40ed898292ab 0x16c423c8d6083b7 0x25564aa8a068563)) (q (w 0x28ec506890d1399 0x27944ad89b3132e 0x25564aa8a34921b 0x274c4ec8b8b1289) (w 0x260e3aa8a2c928b 0x17424c8cbf31ba1 0x244484a45d187d6 0x48c2dd8f229223))) (q (q (w 0x28d65c58950940f 0x2e1a5f9c3291a69 0x34d664a8b2d965a 0x8b425fc283097d) (w 0x36a62dc87849ac3 0x29026d5c7551449 0x36ac5134dbd8eaa 0x260c52b4a279b7a)) (q (w 0x29e4520498399c6 0x185a513ca270026 0x2a5c2064a79875e 0x109c3754a978d9a) (w 0x42743558b80884f 0x338e4d18a19137a 0x169460183c91381 0x1d844908adb19c6)))))) (q (q (q (q (q (w 0x3f642138fab1f5a 0x100c54b43c99492 0x1ce44de44038026 0x3c0b789b4884f) (w 0x26d601d86410026 0x1c5c54bc0131b5d 0x19043668a789807 0x4c3668b2899c7)) (q (w 0x1b326d5c03b0c82 0x3db46da46cd8026 0x2dc0f2873919b6 0x233c0fb89630a9e) (w 0xaec0cb819b062a 0x4c0638717144e 0xbcc17e892e832f 0x1ec460d41e59526))) (q (q (w 0x51479681e51b22 0x36d47648641144e 0x76610e81d883cb 0x2a4c17e8de51a89) (w 0x82c0ec88cf1b22 0x646da81e50366 0x29242db81d1032e 0x289c06386170756)) (q (w 0x346d586cd1df6 0x100c0098ce31806 0x1a7401d8641136a 0x79638d87171fb2) (w 0x7de4678cdb084d 0x48c0ec87d506cd 0x65c0f281f70f62 0x1c5c34e8fd90e36)))) (q (q (q (w 0x36ac3208a490806 0x338c60185b7144e 0xec3668efb03a2 0x4c06389b5001a) (w 0x265c35586e2832f 0x256c52e89b320be 0x3b2438b819714ae 0x292477d815d0e36)) (q (w 0x31c01d8dab0d9a 0x306a0cbca270026 0x258c71f41d19e5a 0x3f7c63341d9843a) (w 0x2c00980e103b2 0x76615d86410e8a 0x79608580ff06c5 0x11cc005c00b199d))) (q (q (w 0xb7c0f2800a83ef 0x1cec0ec81f70792 0x31c38b8a270e8a 0x65c01d86410026) (w 0x170400541d98576 0x4c38b8daf03cb 0x7660ec87b1032e 0x38400c81d10365)) (q (w 0x74615d86410f62 0x564012806b1da5 0x359a0fbc0090e36 0x6cc00c83c98b82) (w 0x7640e88c0303ee 0xec32080130576 0x260cb80090e36 0x276c0bc8ed71385))))) (q (q (q (q (w 0x4c0638a471492 0x2600487171fb2 0x65e30c819b0e09 0x178c4918555212d) (w 0x170c2db8a471266 0x1d1439d81970d4e 0x233428e87ad08da 0x190400980c7144e)) (q (w 0x1c6c06580090076 0xfd44de41978e2e 0x37143ef88491432 0x26a417980511206) (w 0x3b244ed82fd12a2 0x252425189a083a3 0x291c0e889d313fa 0x26344678a491d92))) (q (q (w 0x33e40f5815883a3 0xaa40b8818916fe 0x289c0cb801903a2 0x190400980c70e2e) (w 0x43d20cbc71b0076 0x141c2f08f9b007e 0x3bec35386ef0e8a 0x190438b8a27032a)) (q (w 0x1c6c0cb873b119e 0x2400980c70076 0xe2428388cc807f 0x4c06381e51bd2) (w 0x7460b781958076 0x65c320803f035e 0x65a01fc03b0e36 0x74601d871b03a2)))) (q (q (q (w 0x18b4491874315f1 0x17847cd90f50e22 0x233c7648717144e 0x7661368013018e) (w 0x16cc58b80451565 0x403401481d90a0e 0x131a022c03b02b2 0x17040ecc73d182a)) (q (w 0x6c40d68045001a 0x65c39d80090c82 0x640e8871b0076 0x73c0e88142808b) (w 0x2400980c7043e 0x11400c803f034a 0xf2438d8197032a 0x153201fc03b032e))) (q (q (w 0x273c2e086152016 0x142c6048019188a 0xaec70b86410a0e 0x11601d82230f5e) (w 0x65670b83e50a4d 0x153407c810306cd 0x6540708c931812 0xaec3d78223008a)) (q (w 0x1c5c38d8009007e 0x2b82004c03b0c82 0x324c2a680f90206 0xafc3d782231812) (w 0xfe01d86410796 0xec32083cb152d 0xfe38b8009007e 0x18640b781e51849))))))) (q (q (q (q (q (q (w 0x242878e170026 0x11601d8641007e 0x24cc83f89231d0d 0x30520cac6eb17f2) (w 0x166c26284c7075e 0x291c02286a7032a 0x263470b873b1fb2 0xfc287871b1492)) (q (w 0x4c06387170796 0xfe004803b0c82 0x16cc4ac8c15162d 0x170c6328932808b) (w 0x29240cac717144e 0x1cec01f8013018e 0x20455241978076 0x3f542e141a5857e))) (q (q (w 0x20c70741cf9492 0x6940e741d18a1e 0x289c3538197074a 0xec00980c70e2e) (w 0x1ea0cbc03f0012 0x266a03dc8cf07b6 0x43da0d2ca49119e 0x21544918fef11ea)) (q (w 0x261c0d289351266 0x1ec05b854f0aaa 0x5741cb83b106f2 0x34cc46786190c2e) (w 0x407203dc0131492 0x1c6c524807b0b36 0x19040638717144e 0x240e88197007e)))) (q (q (q (w 0x193203dc0130076 0x1c6c63385bf0202 0x14841d281210b6e 0xec320801300f6) (w 0x65c5948009057e 0x2a03dc03b0c82 0x5bc1d5800f1d42 0x2e32086190c2e)) (q (w 0x289c0e783a50329 0x1cec01f80c70e2e 0xec00480131492 0xfc353800a807f) (w 0x2e01d800900f6 0xfe4d389af1345 0x25044bf82851339 0xa4388407b83b6))) (q (q (w 0x2aa063d00d02b2 0x1c64005415999f2 0x19f477f84a4832b 0x334c1148a5f0052) (w 0x130c62c41978366 0xc3c1af41a59bd2 0x76e0858d4e839f 0x244c0d241e58a1e)) (q (w 0x143c6a78a8103ca 0xbcc47b41a58556 0x2ccc12141e583fa 0x148c31f874483d7) (w 0x314c5738e0283ef 0x22ac56d8b0911a6 0xbf62d288a715ba 0x14e406a836d1539))))) (q (q (q (q (w 0x16f43c4430f8a76 0xcfc1edc7990793 0x109e24e8e2e8807 0x2b62239c5591951) (w 0x3a6206ec0dd01ca 0x3e41b140e58ea6 0x1276198886d060a 0x128e7878cdd1399)) (q (w 0x254a252d05f2079 0x325a261ca331a1e 0x24cc45589230ebe 0x2e2a293c775126a) (w 0x16844a645bf8ad2 0xd041ed45e1929e 0x193626e88b08c5b 0x280234fc69f1741))) (q (q (w 0x274a1f5ce2b07d6 0x2992355c9d708f2 0x16ac4f446cd98da 0x287c42c807309ae) (w 0x26cc506903d12b6 0x3562375c3ed145a 0x17864a3894f0bc2 0x287a377d04f1419)) (q (w 0x1c465168a3b0b3a 0x28844a580511911 0x268a39cc9891422 0x5454247d592f6) (w 0x73e15681ce8fbf 0x256a42cc10f0bc9 0x22c64a4894d1ba2 0x3a018c031001d)))) (q (q (q (w 0x304007405980b2 0x3063648676801f 0x33ba466c23f1d95 0x16dc0ea48f58d86) (w 0x446274811083ab 0x215a47bc0c91765 0x4140f3462b8c56 0x215e006890683cf)) (q (w 0xd3a483c7250235 0x1c94728434f8506 0x24be3b88c8e9227 0x2aea4a7cfbb2151) (w 0x122c2f7497b868e 0x1f763b887dc8bdf 0x109a335c6550cd5 0x8bc334442784de))) (q (q (w 0x198e3a386628cd3 0x1e1a11bc70d046d 0xefc24847878f1e 0x35cc7e743b98772) (w 0x143458143bf9d0e 0x2b740018dc08f1f 0x143c0ed8d3e8007 0xc9c3bb41db8556)) (q (w 0x5cc04346bf8d7e 0x2de46be8c6e930f 0x1c1c347869b162a 0x2626111846d0c92) (w 0xce459780fb1679 0x16ec3f349978f3e 0x26be3628f189337 0x26d609582a306cd)))))) (q (q (q (q (q (w 0x222445985a91141 0x27ca270c4e1073a 0x2bca2d4c59d0fb6 0x1f6e3cc85b91d7a) (w 0x2c4a2d4c5590b51 0x22d447584bb16a6 0xf6a444cc77126a 0x155c3f548a18686)) (q (w 0x27361d6906e8fd7 0x2b3a326c47f0c99 0xbcc6e849d3854a 0x4ac3d98ae093d3) (w 0x294e1928a529433 0x391438087b30c05 0x36b252bc63d0446 0x29763618297094e))) (q (q (w 0x3bc252fcf1704c5 0x16f47794a65843e 0x2a160918d829503 0x2a5e3cf86c71cf1) (w 0x25c414482951e6d 0xa0c79b4a9d92a2 0xa464b889db0522 0x36e2559cd11221d)) (q (w 0xa444b8898d04e2 0x22e45594abb953a 0x237669983ed11ba 0x38d255dc8cd1575) (w 0x13548754acf8a3e 0xa446248a9c9627 0x2aec522827f1352 0x1a1c551427f92e2)))) (q (q (q (w 0x290254eca410523 0x137c39646b98d72 0x2c5e3428a9c9577 0x329c46890eb1319) (w 0x248c3b18a41162e 0x2b9c46a88d31156 0x137c7c987750d72 0x1c0235cc7471462)) (q (w 0x8431089db0446 0x174c56c84510696 0x1de43ba86a70d72 0x28c43a3891b0d02) (w 0x2aec13f84df1f26 0x1f3404a84408d73 0x7841a680dd0976 0x11642e98ad90782))) (q (q (w 0x248c46c80210ec6 0x24d44998939116a 0x3e4c51887470d72 0x302a04acabb09be) (w 0xffa06ec01916fe 0x12cc3878483037a 0x176434b83c1153a 0x11f43a386bb022e)) (q (w 0x207401188970fc2 0x37404786870f9a 0x9b448d89db0446 0x15642108abb04fe) (w 0x28fc31089330fde 0x22d41db80211a2e 0x3e4c49c88d91482 0x24d404a856f09be))))) (q (q (q (q (w 0xa1c4af40219462 0x280c55d802101bb 0x8651880950ad2 0x15bc3ba86bb0fc1) (w 0x1d1c7c980950042 0x290434286871462 0x2560428aa48043 0x24cc0018af11449)) (q (w 0x3e34501891b0da6 0x185a0dec95116c2 0x1d240de87750d4e 0x166c26641bd9482) (w 0x3bf438341bd837a 0x6f43d98d810783 0x1c9c7fd89db0446 0x188448d868104f6))) (q (q (w 0x6f64a8826d1352 0x39121ffc50f0991 0x276c524879f0d8e 0xffc522827b037a) (w 0x26a4310891b0d02 0x6f64a8808312a2 0x3b2c70b826f13b5 0x30fc84043ff8a1e)) (q (w 0x270c50180031492 0x142451285dd1e9e 0x41406484cf0a06 0x405c05781030fe6) (w 0x3fec4ed90ed023e 0x26a41ff8a4504f6 0x1b4c3ad826d012a 0x246c4a88083075e)))) (q (q (q (w 0x116604184c88883 0x28c423ec4f10e59 0xeb44f784c70b76 0x2ba281c95108b2) (w 0x131c4db804901fe 0x385c7658f8d13b6 0x29141d28719057e 0x29043a489a90a06)) (q (w 0xa9c04a450392a2 0x5460a881aa812b 0x9ec7fd816f13b6 0xffc1368a450882) (w 0x116404a89a90a06 0x363450143ff92a2 0x2344d489510502 0x13144f7850909fa))) (q (q (w 0x3b4452284cd0f46 0xa0439645038b76 0x1c8a35cc9a90d2f 0x254435c833715ee) (w 0x133c28484fd148a 0x1ae63ad84c71006 0x20c4a884f70d2d 0x27bc35c808d1352)) (q (w 0x1a5e28185bb075a 0x165c4dc83191821 0x42ec0ec8051144a 0x1c644c6845304da) (w 0x1a5c522871b0e8a 0x25442f585e708d6 0x1ae404181070982 0x140c1d783ad0246))))))))) (q (q (q (q (q (q (q (q (w 0x246c3d9875b0b76 0x2c2442e83f483b3 0x21242b98a490f8a 0x12c4568013108a) (w 0x219c174822f144a 0x290434286870e92 0x9fc50a847709ae 0xa94595431992e2)) (q (w 0x4d45df806d1352 0x292451281870abe 0xc644e18a9705de 0xf9413f89710022) (w 0x26340288a15076e 0x4d6501891b0e36 0x1c1c4e183571969 0x310c70d846d0632))) (q (q (w 0x280c09a89ef01c2 0xf2c38c898d12a2 0x246c3d986810e36 0x2f0c4b8413583b2) (w 0x1ecc722835784fe 0x291423689ef09be 0x2854340891b026a 0x11b410943f583b2)) (q (w 0x130648d897104fe 0x1c1c2f682211e11 0x246c09187b30982 0x32c68844c18d02) (w 0x15a422945038b4a 0x2c7e345739462 0x1a5e009871b05de 0x157c4ed8d611e6d)))) (q (q (q (w 0x1c64501803b144a 0x1ae64b889a9148a 0x1824474871b138d 0x3ecc35c8ec70342) (w 0x25c452087491236 0x1c6401d8d851f52 0x182651f89a9148a 0x23a418e8be90a91)) (q (w 0x3a243108dd706a2 0x1b621a8c71b0e8a 0x344450a89ef0342 0x133c290850f0a46) (w 0x1824524879706a2 0x290448d89a902c6 0x28fc7d4897104fe 0x291438c803b1b0a))) (q (q (w 0x285436c89ee86a3 0x148428785231a22 0x2e7c50a4549899e 0x28c46eb8ea511d2) (w 0x27bc4e1890b045e 0x1d144c686451b1e 0x280c52085490e36 0xec6c28a3f1f52)) (q (w 0x152648d87970e32 0x22cc33484d30319 0x2146eb8845142a 0x8bc3ab89ef00da) (w 0x276c4c6864504ce 0x1a1c624871b0e8a 0x3ea45018a410d0a 0x1c6401d8d85147e))))) (q (q (q (q (w 0x3a3c4e1891b0f2e 0x230432c8538831b 0x28544f788b3182e 0x143c2918d111566) (w 0x57c0c684cf0a42 0x29043a4854902ba 0x28fc7d4897104fe 0xec512855f1b0a)) (q (w 0x6820afc7191406 0x1e5c0af86211dc2 0x4dc307415f9236 0x3a5429c830f0cb2) (w 0xdc56e88c111da 0x23745a288b3116e 0x11dc1ce8a251566 0x280c01d89ef0a06))) (q (q (w 0x148c5188f8d142a 0x133c290850f0a36 0x290434286870e92 0xa01bca3f1f52) (w 0x2f6421341378abe 0xbd20c6c9db1352 0x280c6c288a31242 0x29240098719144a)) (q (w 0x276c4c68e89031a 0xd440b182bd056e 0x3ea452087491352 0xade4b88a45147e) (w 0x2fec2cd8d4f030d 0x57a17aca490e2a 0xdc48d87970592 0x151450a415f8556)))) (q (q (q (w 0x3b1c0d089ef03b6 0x28fc7d4891b1c2e 0xec5128a03006e 0x57c38a8a490e32) (w 0xbd41798f36861f 0x157c0af830f13b6 0x1c64501803b144a 0x3b2a0afc0370e4a)) (q (w 0xec6c28a491b4e 0xb244ed87190f2e 0x57c4d482b71c2e 0x1c9448d8fa9006e) (w 0x39cc3538efa806f 0x6345ec897102ba 0x3e344ed8fe11ac2 0x1e5c3d687af1492))) (q (q (w 0x26344d486390e8a 0x11220afc91b0e36 0x22d46c588a50bee 0x2e1c5db892710aa) (w 0xade23b874904de 0x185c17e86c71491 0x35ac2e983970772 0x289400188b311a6)) (q (w 0x29043a486d30d2e 0x3e34518891b0c72 0x140c15b8a0308ee 0x28c47c68a1513de) (w 0x133c290850f0a46 0x280c4c68e8902be 0x1a1434387190e36 0x26a401b808f1482)))))) (q (q (q (q (q (w 0x18842e78f3a82bf 0xbd618c89c2856f 0x22bc595880d01d1 0x219c00884931386) (w 0x263413f897100a2 0x15145ba871b1c2e 0x42ec2fc8a490e2a 0x246c1528e1b13de)) (q (w 0x254451f8fa90b8e 0x28942af8d85006e 0x682074ca030076 0xa940748e1b07ca) (w 0x3a638d87191236 0x385c23680170c65 0x125c26790bb06fa 0x3a2445188a71b82))) (q (q (w 0x1c6c4c6805101d2 0xec5128d850abe 0xdc4a887191406 0x29043a4891b1f52) (w 0x3a431c813481d3 0x140c3b940e99236 0x3b1c3be8951142a 0x246c38d898d1462)) (q (w 0x4d60748f8d1406 0x289217ec6971b09 0x2a5c1778a490472 0x234c12282e91386) (w 0x22bc56e8adb109e 0x1441398b8b114e 0x263452086870e92 0x1c6c74482fd1f1a)))) (q (q (q (w 0x4d44f784e51236 0x3a45188a031352 0x254415e815e826b 0x2ecc4e14135826a) (w 0x23408081730632 0x3124132826312a2 0x4d415283371eae 0x8e638d898d1406)) (q (w 0xc3e3cb834315fd 0xd467d490471061 0x28fc4f9887b1165 0x1126117847f1482) (w 0x1c644a888ad1405 0xd4422489ef1d8e 0x8bc48d82c708fe 0x28c42ac898d05d2))) (q (q (w 0x112613f858086a3 0x254450184e910cd 0x146e48d8ec70e32 0x26a47d48e911491) (w 0x367c0ed841f0f2e 0x1c64501805112a2 0x142c28d89db030a 0xba411782c7208e)) (q (w 0x29222a2c91b0ab2 0xb244d4879717e6 0x152648d850f03b6 0x173e279886708a5) (w 0x15144f7854912a2 0x276c3d78e448a8b 0x1a045fd8ecf0d4e 0x15cc48d864705d2))))) (q (q (q (q (w 0xe3a2b9c5c71f26 0x57410589a9135a 0x1b1c6db86ff1c26 0x229429c8fa90cba) (w 0x1a04823847f0b3a 0x21dc49385591236 0x4c5128ad71242 0x151414289508c13)) (q (w 0x182450a45458a92 0xba411782c70a8a 0x289448d87970c8e 0x11e448545498026) (w 0x1c643638a031f52 0x1a042a489db1c8a 0x289448d87970c8e 0x16846fa45498026))) (q (q (w 0x280c0048569144a 0x1c1c38c84cf08a2 0x88c3d78e17167e 0x285448d86470d02) (w 0x262a48a490ae6 0x276c2a281951449 0x29242b98a150012 0x171c23d40098a92)) (q (w 0x11ea2a2c009047e 0x2411f85c70026 0xdc38c897a8a93 0x27ec61f4573845e) (w 0x19a41fe85390b36 0x15cc38c8a0305fa 0x212443b8a410d0a 0x249c49081df028e)))) (q (q (q (w 0x28942ac8ad703d6 0x246c16390470a92 0x25c4174822f0b8e 0x2d8a0a3c00904fe) (w 0x4c51283510d8e 0x246c3d78b3f142a 0x27ba17ec27f08f6 0x4c512851b0b9e)) (q (w 0x171c17e89510a8a 0x276c004827f047e 0xdc4a84147828e 0x9fc272886705fb) (w 0x18e432289ef0012 0xec512891b028e 0x51c31c87191406 0x1b4437f40099236))) (q (q (w 0xd4600986d0828f 0x174c2cd8b690941 0x1ca41a8870108a2 0x2364111808500ca) (w 0x24ac4ed8a15144a 0x26a44a8847708f2 0x242c6008b5b0892 0x15a42738bf1013a)) (q (w 0x24522891b0d02 0xa8481540659f52 0x3d607a859886a3 0x146e51890d113dd) (w 0x88c86a87b30781 0x2d5c7fd89db0042 0x26a448d86810e5a 0x276a010c63512e2))))))) (q (q (q (q (q (q (w 0x254400c82931ef6 0xf0613f826d1236 0x33f47a48337153d 0x9fc0b883c10102) (w 0x2a921e0c3b70e5a 0x246a2a2cc63020e 0x9b479045499c26 0xaa452282a712a2)) (q (w 0x117450a45738a8a 0x3674518445d8ae6 0x132450185050a16 0x11741d6827f1596) (w 0x1c6434b4573811a 0x27843968a25148a 0x29247d28a3109ba 0x13ec3278a448b9f))) (q (q (w 0x246c31d85cf1392 0x1b1c4a8806d142a 0x20400b86170d4e 0x117413f891b0c76) (w 0x261c13145cf8ae6 0x28c2304c337054a 0x2892307ca150912 0x29247d2896313c2)) (q (w 0x3d3c3538221099e 0x1bf42f487070bd6 0x11b43d981230212 0xcdc3048a450c1e) (w 0x9fc48d863b0d02 0x1b42b98a1508ba 0x12d2304c5cf0756 0x167423f85591f5e)))) (q (q (q (w 0x42426e8b97144a 0x289c0368a151462 0x18cc5b785e2896b 0x1eb438c81090cb3) (w 0x263425a851d08da 0x4047908a450e36 0x276c0408951002e 0x173c1cb83ab0c12)) (q (w 0x285422e827f1236 0x1c6432c44b58ae6 0x173e236851d0f5a 0x285422e827f1e41) (w 0x3c8452246098ae6 0x285413f85cf0cb3 0x117400b89510ae6 0x3df41c945cf9236))) (q (q (w 0x1eb438c863301fe 0x173c3048a450a3a 0x5c4a8891b08da 0x2a5c4ed45cf88ba) (w 0x249c46f8b871492 0x289445388ab1686 0xbbc23b85690b7e 0x289c26e891b1406)) (q (w 0x12ca334c0091386 0x1ae623f85591f5e 0x1c6c4c687190cd1 0x19642b98a151462) (w 0x117413f89510b9e 0xe5c4f78573142a 0x28c42448a448b9f 0x2419e89c28cb3))))) (q (q (q (q (w 0x1c6c155898d04ca 0x117413f8a310cb2 0x196625a8573142a 0x7de3d682ab03ed) (w 0x82c2f2855505c5 0x42c090833d1492 0xcdc30a83430e02 0x18ec340826504ce)) (q (w 0x11b425a845d04fe 0x19a648d86590a3e 0x29044e1865b1f9d 0x425c739892110be) (w 0xd0c2f28a490aaa 0x263417981210216 0x11b419e831d13b6 0x62a32dc91b0a3e))) (q (q (w 0x2c744388ca10902 0x7f41178d451092 0x270c68182e30d0a 0x7f64ed82f31482) (w 0x7b40fe80c905b1 0x8945248fa503c6 0x1bf4380879d0416 0x316413580310c2a)) (q (w 0xa74151898d0cb6 0x173c32c846d0cd2 0x25c448d863b0d02 0x15cc50a845d04fe) (w 0x23da0f1c9ef096a 0x7b631d8baf067a 0xcdc32d83431f8d 0x336451841fd88ba)))) (q (q (q (w 0x82c17142d993b6 0x1e742aa81571492 0x3c2f585e50056 0x280c1c69017020a) (w 0xf9c1f780a7181a 0xb64236851f0242 0xa8c1558315148a 0x1a044c681fd04ca)) (q (w 0x28543ad845d04fe 0x7b431d8baf0ae6 0x992053c91b096a 0x29c876829d2042) (w 0x246c31d8baf096a 0x29c3048950814f 0x246a0abc71b148a 0x2451841ed83da))) (q (q (w 0x7f648d89c91386 0x280a16ccd0f1461 0x291416c84fb05ea 0x55c4c681ed03fa) (w 0x25442b9891b0c76 0x78c22e80a7002e 0x182452240a793de 0x147c635864e82af)) (q (w 0x285422e827f08da 0x28c448d863b0ae6 0x29140ab89510912 0x15cc50a845d04fe) (w 0x27240fb801682af 0x145c2288c6a83c7 0x137408a8a030bb2 0xa944a889db19be)))))) (q (q (q (q (q (w 0x248c46c82650556 0x270c4998939067a 0x28c47c9847b185a 0x29240ab871b03c6) (w 0xeac30b86a70d8e 0x117448d863b014e 0x27bc25a8573142a 0x61c2af8bfa814f)) (q (w 0xc644e182ef144a 0xf020abca0312a2 0x78e0538a4509be 0x2ca0f6c7190471) (w 0x148415581f78242 0xedc00d81570102 0x276c179873b02af 0x1a9c053871903da))) (q (q (w 0x26343638a49095a 0x7f648d81e30e36 0x15a42df80031449 0x1b4c501869708ee) (w 0x22ac38c8a311236 0x30b426c89351266 0x292435380a71462 0x78c38d898d0d8e)) (q (w 0x280a0f1c1fd1236 0x276c2648e050a02 0x99413582a50c2a 0x28c400489c3067a) (w 0x1c6c4a8898d1006 0x2343638a49034a 0x69648d81e3142a 0x69452284f116b5)))) (q (q (q (w 0x3d6c1ab41fd814e 0x13c40f18a15011a 0x8e605381a5148a 0xb664b8827f0961) (w 0x276c0fe898d1e92 0x285404680a70472 0x7f60d28a4503c6 0x133c27b83ff12e1)) (q (w 0x99c136872d0962 0x285404680a70c2a 0x246c0d28a4503c6 0x7f451885bb099a) (w 0x6960f18a15011a 0x29a0f1c4b11489 0x5c430e41fd85b2 0x246c0d281fd0c7a))) (q (q (w 0x291431c86168473 0x8e648d81a50472 0x2632133cdd11449 0xb6638d89c30012) (w 0x18f40fe86391489 0x69430c41fd9236 0x133c4018d9885c7 0x1ee217ac08d098e)) (q (w 0xbd4518887d05b2 0x246c171817104fe 0x42c0d280a7076e 0xcdc3ad8343067a) (w 0x78c05341fd83fa 0x5c44b8826504da 0xb660fe808d04d6 0xa94401873710f9))))) (q (q (q (q (w 0x29c1db891b05b2 0x184c0b88265034a 0x8e40fe808d04d6 0x26347a5835683fb) (w 0x137c10289db16b6 0x694053891b148a 0x246c18781fd142a 0x6942a442398686)) (q (w 0xb8e38c82ee85b3 0xec430b42f5944a 0x1cdc132430f8c72 0x40545d986ff0202) (w 0x1ae218ac33d0c72 0x157c5a2431989b2 0x34340831486af 0xedc0fe82d9061e))) (q (q (w 0xc3e48d81a5014e 0x21cc45286571481 0x82c23b8d4502ae 0x1eb438c86ff1406) (w 0x270c191847b045e 0x18e44c682f3061e 0x29c48d86810e36 0x7f450a8fa5034a)) (q (w 0x9fc11c8a4913b6 0x1a14520415785b2 0x9fc0ab81e283fb 0x7b405382d912e2) (w 0x384c4b8827f03c6 0x29e48d80a7034a 0x31720abc4df0e5d 0x69648d863d04fe)))) (q (q (q (w 0x27ba0f1c27f0e55 0x136c2788a151b66 0xc50141ed9236 0x114474988d30e42) (w 0x9d4111898d0e02 0x1564396827f0502 0x26a448d86d30d02 0xe0f681a5014e)) (q (w 0x180c237842f12e5 0x88c4a8870100d2 0x246c340827f0502 0x1cb40d280a71352) (w 0xc51281ed0b8e 0x391413f872c8007 0x7b40018a490f3e 0xe0d2891b0d02))) (q (q (w 0x28c43d983f50df9 0x69448d86810006 0x1bc42358b8e8007 0x9a20f6c1230f66) (w 0x1cb426781d90982 0x3aba0ecc1a504fe 0x28544a882398b76 0xb6626784df09ee)) (q (w 0x9d41b481f91319 0x27bc16c872d04da 0x88c383846d08d6 0x1a043d9812303b2) (w 0x246c0d280a71352 0x110430a815083b3 0x9fc1408a15037a 0x1ca47fd802104da)))))))) (q (q (q (q (q (q (w 0x69405389a90e5a 0x246c00186c71492 0x27bc03489508007 0x1cb4001827f0502) (w 0x246c0d280a71352 0x280c57489ee8007 0x139c2788951142a 0xc010c4f509b6)) (q (w 0x2d5a001c1d91462 0x276c05389a90042 0xb6451840218006 0x2c4c50a41a58042) (w 0x26340d289ef1b66 0x26a448d8207084e 0x2f6466a86a713b6 0x7f454e8003014e))) (q (q (w 0x29c5ec8747161e 0x276c4d48b570006 0xd4a0d2c003014e 0x13dc25881190436) (w 0x308c07d80a2837b 0x32fc2dd846d0996 0x257a051c46d12b2 0x138c50181191ebe)) (q (w 0x27bc0518a1509aa 0x28c448d86d3037a 0x18845ab84cf0042 0x1f14421881b1e4a) (w 0x24ec3ec81fd1ca6 0x2f644d4827b034a 0x6f600189db014e 0x25444b8808307fd)))) (q (q (q (w 0x137c27b84b1142a 0x2d5c267827b1236 0xc4ed80a71352 0x330c30a882683b3) (w 0x263438089710566 0xd4c7af820b041a 0x206c34089510232 0x9ec0fe8e530f8a)) (q (w 0xc4ed80a71352 0x84518891b08da 0x3c840518a14840f 0x7644f781bd040e) (w 0x2d5c79284cf0c42 0x246c0d2893b0fb2 0x28c44ed89a904f6 0xc0538bd90042))) (q (q (w 0x24ec06f8874834b 0x37e17b8cd51ce6 0x2d24257866f12bd 0x21cc437885515b6) (w 0x1a9c380820b15aa 0x285426a8a0301be 0x18844f7846d0146 0x2d5c79281d9099e)) (q (w 0x1a043a38bd9034a 0x29c4d4827b1236 0x84518800313b6 0x246c3ce8f188007) (w 0x6962de87848147 0x292436380a31461 0xe48d80210006 0x3b2a010c7971e31))))) (q (q (q (q (w 0x8452240a38012 0x29120dec91b0006 0x2892051c0030146 0x28544338507008a) (w 0x26a41e384ed04e6 0xba438c8a03014e 0xc522871b131a 0x7660ae838e808b)) (q (w 0x25441e589db0c32 0x26344f782e9008a 0x28c518871b08da 0x26a40de8a490652) (w 0x1bfc10586fd014e 0xc52286390d02 0xbcc0ec40459236 0xf2c4ed8bd90c32))) (q (q (w 0x26a40de8a490c72 0x246c38d898d014e 0x276a051c003148a 0x22ac493886501d2) (w 0x254427680511b82 0x27bc512855f0146 0x11b450182ef131a 0x6f452487190e36)) (q (w 0x1a0437f820b0dfa 0x1144e1891b0c72 0x114a051c003148a 0x3a4c46a88ab0b62) (w 0x1dca0ecc003148a 0x280c34b85dd1f26 0x29143be8719142a 0x1d6c05389a90006)))) (q (q (q (w 0x76417a42079462 0x291410389ef09e6 0x3b2c4a88a310006 0x7665248003148a) (w 0x2914053873d02bd 0xbcc1c7415f8006 0x1d1415e89db17b2 0x263430c815d02be)) (q (w 0x270c05181d90e36 0x1bf41058451008a 0x291431c86810dfe 0x6f4524891b0006) (w 0x2482022c0a71352 0x1a5c66f8a25121e 0x6f45248a030e36 0x1ebc4ed80a71352))) (q (q (w 0x246c02287ad1462 0x291438c8003148a 0x1c6c52240458006 0x374422940a38006) (w 0x248c051898d05e6 0x289c19287771266 0x29243538003148a 0x26a448d80450d8e)) (q (w 0x1c6409a415f814e 0x28940af813593b6 0x57e0538003148a 0x291454a82e31385) (w 0x1b1c52486a70006 0x29c4d4891b008a 0x35e44c641bd82be 0x292405389a90146)))))) (q (q (q (w 0x25c448d80450d8e 0xc522815f032a 0xc5228135037a 0x2c0459a4003814e) (w 0x3c2428a4045845a 0x13ac0018bb08147 0x128486640a793de 0x1ecc00190b313de)) (q (w 0x27b40f141359236 0x246c56d87750d4e 0x9b4577827e82bf 0x24846e8872b05be) (w 0x147c5408a4902be 0x260c51280a708da 0x246c3d9875b218a 0x29e09a859b0256))) (w 0x2b8472287830da1 0x29c0afc6211e76 0x1ecc0018681026a 0x53c12b1236)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,128658363621485),(2,1008898684031033397),(3,2804229396314603143186),(4,75264265910247045510684725),(5,1121524964774281385),(7,106663500816539),(9,2089179),(15,1080933733517140009),(16,140204444623086),(17,224855228514332),(22,1315105519970877477),(23,27179728942),(24,13020446739),(27,9187532517474267275373),(29,136904634491092),(31,1008923976489754678),(32,106663500767381),(33,98966449619093),(34,302086991404529166179275022361),(35,7896161332229927804992),(37,93090424327064095132295193),(39,93091900048575593386844185),(44,873787398689071253),(45,905329640121639065),(46,1080990367828877417),(47,58491184140854552678671433657444139092),(50,579425456232362773949125713973),(51,878300893853974677),(52,72846340961473636802568345),(61,864791196094103609),(62,873798943896707223),(63,968380583385440407),(67,106664910143639),(68,12618536768420543373382),(69,140203236450487),(72,103372529531964217392562246),(74,1040449723704877209),(75,5192853994419858785923800360198169),(77,1342130966160039973),(78,66526158168089),(79,855784545655660693),(80,574473699433001615455245590664),(81,77379554490085664697450649),(83,579423947584043623466339770453),(85,574462515688425413388788842632),(90,1008923977161056309),(96,1148547663124029642),(99,5192893615759725761635405052289186),(100,106665178579099),(101,1794174),(103,93095110394604895396364348),(110,117106109063225),(111,38388006954214600984690717),(112,1121520015763841193),(114,945844527437150500862756110395),(115,1080956278068961333),(116,9187532514728172560493),(117,115461086585174478713471070),(121,115158006602571877834752060),(122,9298167940976408625301),(136,12986944728738130272281),(141,9150157052351189786665),(151,459390804176461861),(153,76473450493249244509110465),(155,126035128885296710801858584),(156,104576584825608357357985818),(157,571695147622802069226536013820290876792882),(163,633902075796053851399440351408),(167,8560068465856640999560),(168,596756921522908011636685324451),(169,465523227511554482182720107717173505802264),(170,58337681405931763935813792),(171,544992735355543608),(172,38552297644279794076473799429449891976),(173,93096586134130792160239636),(175,348489191507642099098809348198776974549097),(181,70125556755956282309288089),(188,139654084771951),(191,435612607472192712366031549903601534386215),(192,72846082657525256110481568),(194,309521885453314471244692078612),(195,119861129764959),(196,9187518980837935972488),(197,22972025781609006702493714),(198,7084369449264026656806),(199,14093884496544365502543),(201,1117010368755073113),(202,136904902926505),(203,2676409327800736136459657666555443303639449736),(207,4612172442925231693850),(208,126457260343401),(209,9150269673678358126647),(210,140754603065569),(211,777463220856599546766528233507),(212,1071985918763294925),(213,72846303896839356083912868),(219,16643850296),(223,264946674273669980859941609499),(226,1035933479492452473),(229,869299742987083938),(231,58337681374402168229200029),(232,136903896260761),(234,129207717552300),(237,136903627563161),(241,11275280488),(242,314474551308705530535108558884),(243,1148549862080168091),(244,1067474620473893037),(245,309521885453314471244692078628),(246,8892407127548030886075),(248,4686035980413466746900),(249,15495837046146291449918),(251,8302007711854148894856),(252,112163139592373),(253,14093884496544566485039),(254,128651249950797),(255,1148548761762881719),(257,633897842784590576046870692000),(258,1148550412104114359),(263,11437233557518980341782),(265,109959283408937),(266,37783101119885884667658285),(275,594269556538388465365521072288),(277,9445602264932790116505),(283,540425889951718565415544366684604522192942),(284,123709555400857),(285,2535600813079384811833132333932603),(286,138555176222772),(288,127008023060633),(298,8191349768708831789206),(300,963886880705118329),(303,117655865073749),(304,8191322751511396016295),(307,1711487713557520444),(308,117661972242521),(315,34155954726159423440871465),(319,1376313),(327,96722921015237595484061756),(328,37782953735093276574597148),(331,1085496718383702182),(344,302086991847291570088711700505),(346,38388006841624610099077145),(347,633898146602645627223493517417),(352,14316384837784073576507),(356,9445854494552153727129),(361,1008922878186299481),(369,16711901371),(371,1720444883556851791),(373,1035951073826242681),(374,963886881376223353),(375,136903896236219),(376,75264192573685146215563457),(382,9187532517472388096024),(385,112163139592379),(387,112162871140533),(388,1062978718233223331),(389,1139539911093215405),(390,37782916652443498103365680),(392,633901773564549400996802396320),(395,14228742341),(396,20771662128299736753737698717165166645),(399,302086991293772139993663725606),(400,9445854489604955381913),(407,130306356609221),(420,38388007003771790749769793),(423,309521886228221842476975431721),(424,106115154387094),(427,309513422935809798527194284052),(439,136903896236090),(440,841829151022691322067925131317),(443,14631395525),(448,93699647091390703979397173),(451,4612100382032457539620),(452,14497276102),(456,83568588398613),(458,9298226471827102138524),(460,309521886043781440931508166706),(461,1080962877890748475),(465,1013428677844066457),(466,1121528813467279513),(476,102762089251004096147169351),(477,106389051217826614434390085),(478,8560262138234816569415),(479,4612172441275964235818),(482,104466155413658),(483,26297272802366881110859801),(484,140754602959038),(485,1121523865665151129),(487,812120101089506725772176728089),(488,9371999958215322099796),(490,7969961814928219381896),(491,1049460773398061206),(493,140204444491966),(496,1135030266232471725),(497,138554573168797),(498,75264524615074074403963049),(500,819738698890780713),(501,1008922878186553433),(502,119861130461267),(507,37222724763337182764857828372394950711),(513,1148554809278161079),(523,12986944728738331992133),(524,819721659145166913),(525,32946217245302501107204124),(526,13355938164705535279146),(527,127008090284233),(529,4132561623149539852316),(531,38388006751550968015790118),(542,117654254461013),(548,15436415097),(550,12618072894360322195535),(551,1342132618984276011),(553,2039892),(554,968378385771700377),(556,118761685827737),(557,77380440019376194557911200),(560,348489191548201950221914901586512551051352),(562,810731503931039785),(569,4686036005156035502171),(573,1144037462735388731),(574,66526963638328),(576,15385134055458016354354),(577,213860850753570),(578,218259165700130),(579,15906611389),(580,66526963753016),(588,9187383865151929393300),(589,574473699433001613256222384281),(590,9445872482560438108343),(591,83571004678209),(592,126457259958377),(593,139654889685115),(594,6288170963596212021014376286773372),(595,9445818464107142906029),(596,309512516093857612069979176985),(604,6937123881317732750351399316504646),(607,314474552304843220764550643753),(609,8486511163793929453621),(624,566248469858008235470719882518267756224520),(636,15827743316089871400992),(641,1008923970785501271),(650,77379554490089514330497177),(653,123158725075048),(659,343040187005509758002845815756131605921884),(662,614088083216772623535688581270),(671,84120760549461),(672,131953275003048),(673,846815672224833769138912215104),(674,127005942538409),(675,76170813043325184521871513),(685,104575662488404121520398365),(691,105565331071080),(693,237712598167525897845615116316),(694,999917328266616985),(699,83571004612693),(704,126455112474680),(705,136354878259256),(706,100063679021121),(710,8892398125847408255189),(713,1135030266232520916),(714,42208100588053022139081696038158827580),(721,105565331071064),(723,14093884496543895789647),(724,309516143240278371676124160032),(726,11437373174605591011353),(727,14093884496543895707727),(728,12544222869319833788441),(730,12618009845614806229017),(737,115459500160690985425125486),(740,2535603294399629575351016874278968),(741,72544183262028225055809661),(742,127242910916704578211946521),(744,6896573926459615616307776925089845),(747,14020088513050473570349),(750,1135030266031145053),(751,302086991293758629194781614118),(752,58490900147504206245070864889816981528),(759,6896643254729257418459638221414420),(764,17114603713),(769,123159329726664),(770,767561212363858469187100270645),(775,123159664599096),(776,126455112474712),(783,1148547113099509926),(785,70124486763725866201800840),(788,105565331071033),(789,38387859366772102945759273),(790,140204444491963),(793,75264524574546076341141640),(806,29319845736439719253172249),(807,116556353429560),(809,1153061707239088311),(817,520014602124716410713876761506771750051868),(821,594249001847615632919595925564),(822,123153423179832),(833,37783101322572609528234026),(842,139104127639708),(846,138554573168874),(847,115154353768900028120244272),(853,981901279884894272),(859,1144046258022211637),(860,20771662128299736753742210013373931573),(861,213863535337579),(863,14093884496543895527471),(864,8376949636931952490052127688450130),(870,9372081002115880681535),(871,1346600480524247074),(875,255045269985462691974577700889),(879,138554371817629),(881,2576168110281095460022938507722777),(882,534850852614991881575043637396),(885,41875103962420862658630250237306830910),(886,8265123229804727623734),(887,762647234348669212327146389540),(891,66526292287513),(893,636374026533547846395690778760),(897,11585118260682169860122),(900,596759038582046463027678879880),(904,9298167939327274745951),(906,139653682085999),(924,42207410961357419113246918375027425365),(925,136904701305001),(927,1148544910854889641),(928,72846082666531905810735257),(939,15237492543925791449141),(947,14020088513050473832525),(948,122060220735641),(949,117661972242488),(953,240188780772717486579110027289),(957,14093884489946221781051),(958,136904701567177),(963,1148557009912447166),(965,61662338072320388378099860),(967,968384433085554841),(978,1121527164602867913),(987,767587509710569431545368182843),(991,3800475159739217780754),(992,213859441066002),(993,216058464321554),(994,216059135492124),(995,218257487577106),(996,220456510832658),(997,222655534088210),(998,220457182003228),(999,76169411041232688092758165),(1000,1715938534814793778),(1001,3121461),(1002,462825395574805715610002836139759994118198),(1003,37782510914149167374155801),(1004,3547457),(1005,1148554809278390485),(1006,343041848581148548608791911220540458287174),(1007,65289410674559257953902742),(1008,213310356422684),(1009,77380144848956864553558189),(1010,217708402933788),(1011,1013431976378949785),(1012,222656205258780),(1013,34155954870291655826251849),(1014,26105987118),(1015,3416427),(1016,26575749166),(1017,120409543688347),(1018,14630428755),(1019,3542202753600629358638),(1021,3219733),(1022,3252501),(1025,136904298913942),(1026,2547993),(1028,114856217986636072958795836),(1029,77380439803184168842821785),(1030,3547417),(1031,3186971),(1032,3219739),(1035,9445602264933326913597),(1039,72846562344937564031951017),(1040,3219749),(1041,7084306412612870471737),(1043,72845197051658138817970329),(1044,12618536770070012166166),(1046,92367097372725),(1047,29017651170518961221894172),(1049,1711436584052072507),(1050,3547433),(1051,3186987),(1052,93091900179183281316896793),(1053,105561236906037),(1054,7017946483097062294205434597572642),(1059,7139962842307603423298379156488278),(1060,3449141),(1061,427444169070258131296160701311447841546259),(1062,623979815249778180857082904730),(1063,3547445),(1064,117661972283475),(1066,3449143),(1067,8560329690030137589928),(1068,8302034753247350751265),(1069,93090424327064095132254233),(1070,1765480878152605755),(1071,3383611),(1072,3416379),(1074,14020097521897586565173),(1075,309512516130751096919064748057),(1076,77380144799411771899814089),(1077,2877980340513350795310),(1078,1139516821147672730),(1083,3383643),(1085,15385066499264851099698),(1087,123159665344601),(1088,2877980331165824024600),(1089,114859537981652103437107245),(1090,945852084367270782053177573486),(1091,1085496718316462281),(1092,3732416491513628647105602029019206),(1093,3449161),(1094,14093884488297558581335),(1095,3514697),(1096,3187019),(1097,3219787),(1098,1139534415615500477),(1100,12544920927262277804052),(1101,574473698879504701157432172697),(1103,93696436785893249061896230),(1104,140204444491959),(1105,1860053722890649650),(1106,1896082519909613618),(1108,1783494179231195164),(1109,3449173),(1112,114857251004304198411452440),(1114,3449175),(1116,3514711),(1117,64382716246792943017574548),(1118,106389641527147773230243913),(1119,8043744286523381202967),(1120,3416411),(1121,1878068121400131634),(1122,76472860044298904206246048),(1123,3514715),(1125,8121024597),(1126,2039989),(1127,1144019870952112191),(1131,13614134027244725272656),(1132,3514721),(1133,3219821),(1136,1058466322244468931),(1137,136901613240344),(1138,66528037240873),(1139,11585118262331840045082),(1141,3449191),(1142,3481959),(1146,1085496718316355740),(1148,3481963),(1149,9298240007917838893258),(1152,1117015867252736089),(1153,93090424349585941761245209),(1154,5152356028815213753045208467177596),(1155,4686017964915714072617),(1156,9445818464106941358256),(1157,37782547861691507384213557),(1158,5111721881337973624267111188856956),(1160,114855996508599304078729308),(1161,131954818097240),(1162,1071985918561763498),(1163,119855156830301),(1164,123155503849561),(1165,131957099831405),(1166,136350717059177),(1167,123159530381401),(1169,3416445),(1170,5111721883152174037452093079126104),(1175,115461714013202804663902302),(1176,38388006895682651182080059),(1185,7969682565354519453717),(1186,6896573926459320468402597370789941),(1191,940910600817609879930698440764),(1194,841869957139629289039084060778),(1195,8855392002072592121945),(1196,127008090284227),(1198,9371765728147974070329),(1202,2089050),(1203,900812292571930729),(1206,1032282),(1207,68010268680586249377489056),(1209,14765744330),(1210,69124237313642618940594144473237594162),(1212,136352864542825),(1214,1144046259231162536),(1217,138554170359931),(1218,2576175537922880915004303784730697),(1220,633901773564549390001686151337),(1224,1589839394046124092),(1225,136355549610089),(1226,136355549347945),(1227,9408924951217222099113),(1228,111225344864161881983033385),(1229,123709488029849),(1239,140754603090155),(1242,77379554359468630448930969),(1243,37783433282878050377572372),(1244,9298154428528259072189),(1247,14094294359295969312862),(1252,9187564039926101622920),(1254,8523409192380991725769),(1255,9187564022331767832712),(1256,8892393620595224207441),(1257,9187523507530461880503),(1264,38387896273764454123626518),(1267,616564265748172726876153389249),(1268,14020088496006164389941),(1270,8892402623947866644649),(1273,12618036870511374032969),(1275,70125667490469417988964547),(1276,104465886920859),(1277,1148554810352263390),(1283,77380107905920325610176705),(1292,8892344059559786389657),(1299,1917051),(1306,102764302914341634648457269),(1310,8892344063958369771673),(1317,109957673066581),(1318,240187873819958729394325061657),(1319,15385134053259261534258),(1321,126941897095547263807578165),(1323,596759038729724008855957414057),(1324,12618036868861838139465),(1326,77380144844453266469634219),(1327,12349530278),(1330,77380144848943669944098985),(1331,1117015867253227609),(1332,123159664599129),(1333,136355549855849),(1334,11437274092114985525270),(1335,4685882870672667492414),(1336,1117015867253129305),(1337,8855473099851233566804),(1338,446469076701820562752730707751217909800985),(1339,864791195288543289),(1340,1071984270166909123),(1341,66528037625944),(1342,9150593984538440835128),(1343,66528037625912),(1345,104465887043737),(1346,9445881507352281579696),(1347,14020097521898593099821),(1348,4612172439626495467540),(1349,26307313710),(1350,140204444410049),(1351,3800380596242677555218),(1352,76473450493255292561400001),(1353,14020088513050138124341),(1354,1720444884026351671),(1355,1148550411634352315),(1356,3383607),(1357,1022595298862900288690424864850),(1359,105565196853305),(1360,75263602201309745218134169),(1361,351322555464122396),(1363,846815672224788684759831724086),(1364,15533194443543337681064),(1365,3137877),(1366,35560743560554982290906414365668974656),(1367,93694961032856553415655449),(1368,106115490078874),(1370,140203706212539),(1371,139654083764327),(1372,1148557009375576286),(1373,66526292549688),(1374,100067035119783),(1375,9445854480257496047785),(1376,762647233610799449376683343892),(1377,1085496718316355754),(1378,1121523314097201315),(1379,1071985917487964323),(1380,11363757331797856657444),(1381,1040449725718405270),(1382,21945237550),(1383,72846082657517008967696537),(1384,314473646274547786197221392422),(1385,115461787683056913834795062),(1387,14020363234275937181756),(1388,106389936675054052161806368),(1389,3383679),(1390,3416405),(1391,3481969),(1392,77380144655278988214927513),(1393,9187528014422650347573),(1394,139101912703165),(1395,1720444884831944751),(1397,1058467972921188506),(1398,12544200351321898524692),(1400,120410953269398),(1401,1148541614467752086),(1402,77380144799411771564171424),(1404,8438017250200515007395096481423410),(1405,1720444883154198590),(1406,3137845),(1407,1153061708514517182),(1409,7969961824275611852953),(1410,596759038729728524000725369008),(1411,3121499),(1413,12654718666383810674710),(1414,314474552268048828302413512757),(1416,12986944727088997507152),(1418,139104396091548),(1420,3416373),(1421,869299194237984938),(1423,42540326499454122751438858546780045464),(1424,14130642861308592717856),(1425,1071984270166909129),(1426,14093884496543493054526),(1427,1148521271623344282),(1428,1071984270166646953),(1429,869297544769233046),(1430,2535603285634695990701868768993300),(1431,1148524020133961878),(1432,77380587593332631518388400),(1434,11363577188362450542617),(1435,9150566961835326505053),(1436,126457260597445),(1437,77380144655277889508679840),(1439,9445854489604284489881),(1440,1535797300109885534),(1441,3383639),(1442,28413151358217949832331284),(1443,1085496718316200105),(1444,14093884496543291547703),(1445,115457101795684295102701623),(1446,1148554810352296158),(1447,3137917),(1448,4686036005156035461182),(1450,14093884488297558319159),(1451,66526359593015),(1452,14093884482799194873911),(1453,66526359593013),(1454,76473450290568017609162921),(1455,1148550411634417830),(1457,140754603065537),(1458,4077244706686494667585091468992662),(1459,1153027620096835735),(1460,999917328803635350),(1461,1139516821349032106),(1462,131954818482281),(1464,1906764406487333368679663697018905),(1465,136904298930262),(1466,136903761068118),(1467,8301940162808614428822),(1468,1067481769648562348),(1469,9445602263834016743584),(1470,1148524020133863590),(1471,70126220762173494508462216),(1472,38388006954229444257472567),(1473,32342123319906909152313362),(1474,1270064578511994907),(1475,14020088513049064382517),(1476,1148554810352296031),(1477,102762273749971679968665625),(1478,11806208973589176557600),(1480,72846304040963891955007624),(1481,1071983718397690025),(1482,7121298999746992873625),(1484,544992184660041753),(1485,544982289055416361),(1486,93998483759847569669636138),(1489,111225344864161882050404425),(1490,11437274092115052650518),(1491,945862360605771472568673362030),(1492,13208440772759567261766),(1493,8892389116999288594608),(1494,9445818460807668277424),(1496,126457259958360),(1497,1053946778960019610),(1498,972882535221764232),(1500,102766738411480520912969796),(1501,72846340749793457857699976),(1502,105564391546937),(1503,314464578630037007611051024409),(1504,14093884491596093415511),(1506,8744815164409612288203),(1507,66526963572761),(1508,302086991736597595949030228018),(1509,304561662667983292341269348374),(1510,66526158266393),(1511,100065759666264),(1512,544992735221162009),(1513,65289927228437014676447368),(1514,115764019183014166433300550),(1515,3137847),(1516,105565331120191),(1517,314464276250909056229360156710),(1518,6369300595361726433589034565935130),(1519,106389641527148872808964169),(1520,11363577185613537116185),(1521,106389051217826615239647257),(1522,1080990369440235641),(1523,66527433597013),(1524,140754602672239),(1525,11363757335096324431908),(1526,66528037478473),(1527,14430027967),(1530,309521885637935054162676383776),(1531,1715941285204705374),(1532,4686036005156035477596),(1533,4686036005155095937084),(1534,9372026983113165684938),(1535,128654404575399),(1536,1711436584052023349),(1538,100063678767145),(1539,1711436585461702748),(1541,123157517369465),(1542,66526292647992),(1543,7748737179928536761279703933476946),(1545,1071984270166532259),(1548,104465954168993),(1550,1720444884026744894),(1551,98964167204921),(1552,1135039063399309484),(1553,1040453574143418569),(1555,1153061708111864030),(1556,119855156797525),(1557,1711437685778645084),(1558,14093884498193632993367),(1559,1148557009912447198),(1560,1720444884227678255),(1561,11363464597822077575204),(1562,7140002459411913190439479361077332),(1563,123159933083743),(1564,140754602877115),(1565,140754602877111),(1566,102266795630643),(1567,139653010899039),(1568,1117019715409215577),(1569,75264524615086170307109057),(1570,77380144857964064882098352),(1571,140200082071705),(1572,12953510041),(1573,12544222869869724082244),(1574,100067638714456),(1575,139103322218668),(1576,103366367679854926216224793),(1577,126941823295046977894154269),(1578,126451421405291),(1579,14020088508102268690485),(1580,1040435979809480854),(1581,115459500160690985425125470),(1582,15637356600),(1583,11585393047884370771994),(1584,8302034753247350751383),(1585,1040435979876753577),(1588,72846562326919315621159088),(1589,70126220906305177406480579),(1592,71637414930178279128506504),(1593,1720497661725851758),(1594,1058450378654703779),(1595,1720444883825385566),(1596,1153061707239137467),(1597,309521886043776935682881765450),(1598,1711436585126076507),(1599,9187383865151929393302),(1600,855787295844130979),(1601,1058449279075770522),(1602,12080996517),(1603,116560313409685),(1604,38388006945221697126178836),(1605,76170148920004485466980501),(1606,38387896242237607397441615),(1608,232759326963731764562383650841),(1610,1008926177526521949),(1612,1711436585461702716),(1613,12618144953603694714950),(1614,873802793932513442),(1615,117661368910023),(1616,11363613216609780801565),(1617,52177918776150750412983125186453930002),(1618,14020088513049064284189),(1619,14020088513049399828509),(1621,130307832766626),(1622,2072628),(1623,132507057873052),(1624,77380144799411771899748512),(1625,963886874597425235),(1626,14966816955),(1627,104466222637217),(1628,12617998506),(1629,9445746381771073093816),(1630,65289410679062857581273236),(1632,11437373172956055117849),(1633,72846340934452039373889689),(1634,77378373745326615895974041),(1635,41210956487186993291531205094705529025),(1636,106392851332676941710590037),(1637,65289410719595254227607702),(1638,1135019818925662388),(1640,115763502566029382159925333),(1641,131954281685163),(1642,1720444885033402430),(1643,14020097521898660306997),(1648,1720444882952609847),(1650,58033051441885882312204330),(1651,864791192536604731),(1652,106389051217826614904102937),(1653,309521886043763423784488026186),(1654,1085498367583789254),(1655,1085498367852232860),(1656,8892402629444485013660),(1657,1720444882952659003),(1658,819747501359702073),(1659,4169401054355521896476),(1661,9150593986731625611357),(1663,1144037465285902431),(1664,2535581007851923488125607714504731),(1665,105565599555647),(1666,864790095776915513),(1667,12617996334815991488534),(1668,14315105791298295660616),(1669,127008694264009),(1670,2877980331165823991829),(1672,123159933796447),(1673,479136349937748310583237863599672643518488),(1674,2804193353771474190360),(1675,109959283810407),(1676,1878069771338784859),(1677,2039932),(1678,155585324793874),(1679,15385156568508015271989),(1680,7768464964888094933078487689764914),(1681,27505866598602031528951835),(1682,314474552046588807580907618329),(1683,596759038729728515203826811048),(1684,96718234826099056934559785),(1685,96718751551107552183230505),(1686,8781695141205104722082),(1687,9298059801250782437461),(1688,9335115474518916210876),(1689,1008923978503880793),(1690,304929226524226360080290953977904792772628),(1691,8855491107651666583633),(1692,309521886043610281603397730324),(1693,11363487112521276825641),(1694,9187564034978299257016),(1696,968380035508920473),(1697,36876037950912123319640114),(1698,96718677547956825762471984),(1699,127008023158985),(1700,4259921471595942828635844380384738257152475160),(1701,7139687984254186013091721854156828),(1702,1878059874593038386),(1703,999917878961954969),(1704,999917329071923353),(1705,109962438058089),(1706,77379554481075717200683161),(1707,106389641527148872808865817),(1709,213860716535842),(1710,12175328514744127152194),(1711,2072696),(1713,1015928),(1714,66526963736632),(1716,11363739317399145783337),(1717,12617996333166656921670),(1718,72846562344937562891100349),(1719,1085496718383702214),(1720,3800475178432660357138),(1722,8892344074404938457281),(1723,2072660),(1725,115154685747236362636640330),(1726,1153044113106895024),(1727,594281343638898664397738393736),(1728,72846082535912671599263897),(1730,14631469139),(1731,981902378725433398),(1732,140754603065567),(1734,66526158331960),(1737,131957099847791),(1738,115461271246285942704291899),(1739,1148554809949610209),(1741,72544109475053028991615112),(1743,1153058407294771353),(1744,1044953322190848072),(1745,140754603040999),(1746,1040449724912951449),(1747,38388006900180751506399285),(1748,1153061708313141463),(1750,102266125508775),(1752,58035154767076534862487637),(1753,1085498367583903945),(1755,1148550411634155686),(1757,72544109330920246581969032),(1759,14020088499304699224117),(1760,12544348970109601751060),(1761,1153061708111864023),(1763,7822257256847622438975),(1764,12544200349672429494291),(1765,1711436584052285500),(1766,131956831412335),(1767,85232591079599731799973909),(1768,1711436583985127484),(1769,756674562896650293),(1770,1008908583193346175),(1773,100065759666233),(1775,1745016),(1776,116556353511513),(1777,2804103279580172009500),(1781,106392851332676941710590039),(1783,968380035307593881),(1784,164382088986652),(1785,14020088499305101877301),(1786,309514329740872988889262284853),(1787,104465954168987),(1788,218259971137554),(1789,12618009845614873600022),(1790,12617996333166656790595),(1792,1720444882751512638),(1794,38388006895678801146454041),(1795,102762089264516544363667485),(1796,12618144953603694714902),(1797,1720444883825385534),(1798,8486502191234593341590),(1802,1153061708111863998),(1803,1121528812863496361),(1804,118210252177591),(1806,1040437629345521833),(1807,12483649701),(1809,102762273731957281459183645),(1811,1720444884026613847),(1814,106389051217824416216391709),(1815,11437274093764252966950),(1816,9445854480807251943593),(1818,72846082657525255842046112),(1819,76473450484245892672528553),(1820,140754602877121),(1821,140204712845505),(1822,544992735221325880),(1824,8892402629446834290907),(1825,1058450378587398298),(1826,77380144857966264442167465),(1830,14056711752231344865312),(1835,114855996598637757629038689),(1836,1711436585125814331),(1837,130857655181387),(1838,102763306749625409194270793),(1839,14020088513048594522141),(1841,103367843513966311968006217),(1843,126457461932231),(1844,8560081976655522889765),(1845,38388006945224995593953350),(1846,2804229396314603225116),(1847,116561924382917),(1848,945856920660845050928582049886),(1849,4686036005154961473596),(1850,117661167575203),(1853,1148550411902787771),(1854,7859218298442515423265),(1855,954862087989067925),(1856,855785096552456355),(1857,1071986469458370723),(1858,11437553318590417379366),(1859,1711436585125765173),(1860,12215287859),(1862,968374537346662553),(1863,1148520721666203814),(1866,12544348973408069525572),(1867,11437553315291949621286),(1870,122060287959223),(1872,1121518916252016793),(1873,122060287959231),(1874,140204444491991),(1876,130857655943211),(1877,75264118629071318338977942),(1879,122060287959193),(1880,9298167941526634266821),(1882,76171182081805395611517137),(1883,122060489179287),(1887,140203706269847),(1888,96718677692073663307112473),(1889,37783433354953788840624178),(1890,3691844252222613935411279723765814),(1891,1121528811856863385),(1892,102266796671027),(1893,2039860),(1894,1535796200598241372),(1898,70126220762172394527023240),(1900,14966784183),(1901,38388006945223346661892151),(1905,106663500783767),(1906,11437553315291882373142),(1907,633898146676459638312316526792),(1908,574473698252265855907775398024),(1909,118210520432791),(1910,140203907596481),(1912,77380144848943669944123561),(1913,72846082666532455566549145),(1914,14020097521898660520021),(1917,1121527164602491046),(1919,119860459299015),(1920,108202661326181395658629161),(1921,8707921659766498492578),(1922,139654889947259),(1923,1720477324451766382),(1924,123709890928812),(1929,131956831363160),(1930,7969822202790015082632),(1931,105015709982886),(1932,17181958382),(1933,75264155603631956639121576),(1934,2367765),(1936,66526292410393),(1937,77380107905923624212168864),(1938,66527433334839),(1940,140754602672223),(1941,968378385771602073),(1942,103915929772194),(1943,123155503849576),(1944,66527433515093),(1947,983092),(1949,126455112474729),(1951,128655545548971),(1952,1148544911525994665),(1953,1153045214430691536),(1954,864791194214801465),(1955,1148557008301646014),(1961,161083554103324),(1962,77380144857964063808290984),(1963,127006546518185),(1964,869298094726373530),(1966,118210453495974),(1968,900803496478711893),(1972,1153061707440644279),(1980,140754602934459),(1982,9445746394416463519904),(1983,633898146602654634422681567400),(1984,104466155389079),(1985,12550750359),(1988,940902137525071675266087878709),(1990,123159530414173),(1991,1008923978503487577),(1992,963886880704323638),(1993,123153825914967),(1994,139653010866271),(1996,136354475982937),(1998,123159664599144),(2000,9372063005311704694879),(2001,123159664648287),(2002,139653681225851),(2004,15705358435),(2009,128658296529007),(2011,864790095776915560),(2014,309521886043781438182393307189),(2018,7932973756138441334953),(2019,1144037463138140328),(2023,11585118262331840045098),(2028,138554573144173),(2030,105564391481393),(2031,1004422027338637506),(2032,105565196886077),(2033,8486502191234794717339),(2036,123153423212629),(2037,17046675579),(2038,14020606488581078204476),(2040,963886881912594536),(2044,1720514708115996782),(2045,100067638714425),(2046,9371765743541136859193),(2047,94905178138070439944429594),(2048,72543445194081598597414971),(2049,6896573926458951659654898766200886),(2051,954873080286224471),(2053,122060220711067),(2054,130304208838818),(2055,756688308402659385),(2058,864795594610581672),(2059,873787398487720084),(2061,1711473424000327772),(2067,76775644937549720843518036),(2068,1135024768069632083),(2069,106115221610646),(2073,945858734049547451274579886174),(2074,4686036004055584063548),(2079,12617996332616766644249),(2080,100067638714472),(2081,14832672962),(2082,105565600006207),(2083,15704998011),(2092,15385134050509878386741),(2093,864793395117137981),(2094,9298167937128117272665),(2095,9297996782744386895935),(2096,1117015867118518361),(2099,8265105231898758324310),(2101,1116998272919437369),(2108,15637356632),(2110,66527433597015),(2114,819738703185780789),(2118,1117010369560379481),(2119,77380144799411771899830473),(2120,8855274923878597517424),(2121,9445872506202152771771),(2133,116561655308377),(2136,1008922878186299496),(2137,77380144799411770624581785),(2138,14094177263506634522718),(2139,959373384130699413),(2140,72844901930781155238682784),(2141,116561655562329),(2145,109958075703367),(2152,66527433597001),(2154,8892344059559652270249),(2155,8191327264457073377433),(2156,77379554359467530467483801),(2157,544992735355641912),(2158,7822320312739561152576),(2159,72846082585455016682102953),(2165,1482836),(2166,873797844385079445),(2170,14020534418896909189245),(2179,1153061707239325911),(2181,103371644043211575629905993),(2182,14020390286112150470748),(2183,103371644043211582743494744)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ecc095810b15c1 0x4ac0af81e31236 0x1a0448d80030f66 0xc25081e2826b) (w 0xcdc0fc904082bf 0x12840af8ae121b2 0x42cc05180290442 0x4ac0538a03026a)) (q (w 0x29e48d87b30006 0x329209ac003147d 0x13dc394415f8aca 0x3bc2053c0a712a2) (w 0x345c05341bd88da 0x1a0411181bd13de 0x29e48d87b3026a 0x11220eccf0910d1))) (q (q (w 0x6f2053c003014e 0x28520dec7b30446 0x1a0415b85c520fa 0x28c448d879f0006) (w 0x9b440b41e3814e 0x234c491872d0ec6 0x166c26d85d301fe 0x81c2e28a14840f)) (q (w 0x1e7c0f184510676 0x28942ac89831236 0x29c518875b0026 0x78c776891a83c7) (w 0x302c2a38ffa83c7 0xe8442e81a6840f 0x12ec4e187130906 0x42e40368303096e)))) (q (q (q (w 0x17640878351066e 0x136c48d845108d2 0x24e446c8861116a 0x3cec2448935040e) (w 0x15bc3e287e10006 0x31dc49989230ec6 0x3e943ad8a491f26 0x7f40538a3103c6)) (q (w 0x69e09a8a410d0e 0x1a040d386d10e01 0x78c48d82230c42 0xd7a0d3c0031e76) (w 0x1d7456c810f066e 0x236410381a705be 0x31dc244893904da 0x246c79d82231482))) (q (q (w 0x3e4c51881350006 0x29c3ad81e31492 0x29c51884db0e52 0x354407f8bd2834f) (w 0x544c682751352 0x13d450189510e42 0x1ca45f3827f099e 0x28540538a310e56)) (q (w 0x23481541e3834e 0x3cec0d38a150542 0x5aa0d3c00303c6 0x302a0b5c3a90716) (w 0x188405381a71136 0x78c48d8f3b0446 0x345c86841a78006 0x29c51881a713de))))) (q (q (q (q (w 0xc01b40a7826a 0x167471c8a14834f 0x246c0538a450f5e 0x28c20f1c013144a) (w 0x29140f1820781d2 0x3a452241e3814e 0x29c6ef40e9814e 0x28942d082068437)) (q (w 0x78c524821b0076 0x78e0538a450006 0xdc63b8aab1469 0x4d40748a311482) (w 0x289423c855f03c6 0x29c52280030076 0x430a074c98d1406 0x8b44a88bc91d8e))) (q (q (w 0x134475589a90ee6 0x38e450a8109020a 0x1944e1833518f2 0x1ebc51381351f52) (w 0x11e42af81e31236 0x280c001803b144a 0x29140748a49131a 0x16f463c4065814e)) (q (w 0x8bc3e841e38f5e 0x28c40f189c31802 0x26340748a4900ca 0x157c5138fa91236) (w 0xc01d8a2508f2 0x1c6c50180a7148a 0x291438c80a7148a 0x29642294065814e)))) (q (q (q (w 0x3ea430588ef1172 0xe7400183b70342 0x134c22940a7826a 0x29d42b78b8681d3) (w 0x10fc520820d0522 0x1b4c00886d70322 0x1944ed81fd1236 0x23bc44788e91246)) (q (w 0x3ea430588f1106a 0x9fc4b88135073a 0xbf400183b70342 0xc0748a27014e) (w 0x1c544c28a30814f 0x246c3cb87ad1492 0x64609a80031f52 0x4c52487151309))) (q (q (w 0x3ea408a85a9144a 0x1944ed81350006 0x24dc2d78a7483c7 0x2ea447788ed111e) (w 0x16f43294207873a 0x1384461822f1386 0x29240098a2508fe 0x6440f18a31040e)) (q (w 0x69c4a880111482 0x25c40d080a702c2 0xc7d4891b0da6 0x3a409a8a27076e) (w 0x5862018a48814f 0xcfc5128f290631 0x276c48d80130f2e 0x4d41ce8a2700ca)))))) (q (q (q (q (q (w 0x2922004c0091386 0x171c00485031112 0xaa4074839d095a 0x2609a8a41014e) (w 0x2d144e185ab02c1 0x114c028855f10ce 0x245188195144a 0x29c01b8951050a)) (q (w 0xe7403289db0006 0x25b2004c0e9026a 0x3b2a01bc5a50b3a 0xc6476540098012) (w 0x289c03289db006e 0x263201bc135073a 0x22cc053c71b20b2 0x246c1d2895118a2))) (q (q (w 0xe7451380031f52 0x11fc00489a9026a 0x23a201bc0371462 0xdc4b88f01014e) (w 0x289c0018fa908fe 0x244d48135073a 0xc38c803a8013 0x260048a25006f)) (q (w 0x1442af84ed1659 0x276c4a887191406 0xdc5128a2700ca 0x28540ed871b131a) (w 0x10cc7a140098012 0x1e5c61c40a788d6 0x586726876281d3 0xc7d4804508a5)))) (q (q (q (w 0x276c1798951144e 0x1164d4898d00ca 0x1c6c022847908a5 0xdc5128009034e) (w 0x19406e89da8013 0x280c3958009148a 0x245d88a44806f 0xda022c3b70006)) (q (w 0x2914250804509d6 0x2600183b70012 0x1944ed80dd0e55 0xac3688708806f) (w 0x1dc40018cbd024e 0x244f7801508da 0x5942b540459236 0x6346d38e7301be))) (q (q (w 0x3ea40fe89a917b2 0xc7d989db026a 0x3f844c68a410d0e 0x87c41340df80ca) (w 0x18c85b802b02da 0x1c8406f82a7008a 0x541f8838b071a 0x246c23685c70916)) (q (w 0x3a72022c00913de 0xea44fb40df8b76 0x63626780de824f 0x87c1a98f0910b1) (w 0x1b442dd87010416 0x2f645aa893b0fb2 0x138c50a818d1352 0x1a04236804512a2))))) (q (q (q (q (w 0x276c00489ef1236 0x3cec310877100ca 0x133c09a8a410006 0x1b4437e40458e4e) (w 0xd4c73e898c831b 0x1f640a3820b1a8a 0x26a45ec8b551276 0x4d4001891b0d02)) (q (w 0x1944ed800913de 0x24647cc8b030ee2 0x1943ad80450f72 0x1dc4392800913de) (w 0xc5208f3b0c42 0xde01b8727099e 0x276c01b80dd0e59 0x1f4058403780ca))) (q (q (w 0x330c1f8837521da 0x54311846d0a3e 0xd243c78a14808b 0x26a44c680451462) (w 0x188479d826d050e 0x246c394872d16ae 0x254400489ef0006 0x276c01b8a03179a)) (q (w 0x20c0fb407d80ca 0x285406ec015099e 0x276c5e6895109aa 0x1f42738a3100ca) (w 0xdc00489ef1406 0x369c24681f0826b 0xa9c15989a9131a 0x25440018fa9026a)))) (q (q (q (w 0x1f403289db179a 0xc22480371406 0x1f65e68950806f 0x1944ed85eb0242) (w 0x1a0453281d91406 0x27bc3ce846d0b7a 0xdc524891b0012 0x4d428f807c826b)) (q (w 0x29942de81d91406 0x276c340846d0f3a 0x27bc01b8a4900ca 0x276a03ec91b0012) (w 0x168a09ac065178e 0xdc524834300ca 0x64454185848323 0x2d6c4c6813512a2))) (q (q (w 0x1f4518806513b6 0x6462e28768826b 0x13d426d8951142a 0x27bc03e8a31026a) (w 0x112401b8a490012 0x1f679b80378006 0x276c03e80511659 0x28942af8a2700ca)) (q (w 0x2914001848b0076 0xdc6ef4065806e 0x1960328a0300fb 0x28c43d6846d0319) (w 0x1a0403e8a0309d2 0xdc52286450006 0x19400489ef1236 0x3a9450a40098ee2))))))) (q (q (q (q (q (q (w 0x280c27484d71462 0x1940048a490e32 0x2542004c037148a 0xdc5228009034e) (w 0x31ec3308ec28013 0x2ca201bc55908fe 0x16f47bc40658c82 0x4d60b1831e80fb)) (q (w 0x6364a6805113fd 0xfa449f827d12fd 0x69e17083c68343 0x33a0f1c55f1065) (w 0x2c6419d89db05c2 0xc745578853131a 0x2dcc4a882731d92 0x14842898ecb1352))) (q (q (w 0xd0c31689c307b6 0x2852067c71b07b6 0x7c66c2847f0fb6 0x67c1fe83f9037d) (w 0x3ea4354866b077e 0x290c10a8a410012 0x28920cfca3f04de 0x37c20dfc01303e2)) (q (w 0x91406d81c10d12 0x21145c682cb1526 0x5944388863124e 0x230c45288a302ce) (w 0x36e13782150bbe 0x249c7ff8d011525 0x1efa0b2c74b10c6 0x9141218a6d0066)))) (q (q (q (w 0x17cc0b2884910aa 0x19540df80db0be2 0x3a2451f8277033e 0x8540098a250e96) (w 0x1c6c4c689a904de 0xce521862d1386 0x190475283210701 0xc344938fdd10aa)) (q (w 0xcc6cb80031fda 0x3f8431689c3208a 0x4c51287990e96 0x26344ed89a904de) (w 0x270a001ca430e36 0x346a019c7590c5a 0x2e2409d40038006 0x28fc55481351f52))) (q (q (w 0x9bc7448013144a 0x3f844c689db1352 0x41144e18717148e 0x42c4fd40db92e2) (w 0xb2406d813595fe 0x28542af84a912a2 0x1e647528453037e 0x2894019898d019e)) (q (w 0x1c6c74489db0026 0x18b40018717148e 0xe1ed833b1142 0x2922019c5650fc9) (w 0x62c12340cf8006 0x15c000884a81b7 0x10e02187ce8277 0x5963f686bb031d))))) (q (q (q (q (w 0x2dfa0b3c2031369 0x1b0c33c418f8c86 0x1b0c2e08e40833f 0x17c3fa8492837f) (w 0x249c49588ab11b2 0x7c61748b348383 0x31520fbc01302f1 0x7f65218a410c7e)) (q (w 0x290c51f86a91481 0x27bc34f8c068407 0x81e4ed8217148e 0x25c41038917148d) (w 0x7f43108a431462 0x29041018fd90c82 0x81c0018178840f 0xdac56683a6840f))) (q (q (w 0x23641e683cf117a 0x301c493892b1116 0x28c4008845f0ab2 0x83600185fb0c42) (w 0x83400184f31461 0x290c35686af144a 0x176c6868898841b 0x24ac27288ab11b2)) (q (w 0x1c6472b8a03124e 0x28941a3845f0ab2 0x290c35686af1462 0x80c7ec8a27041a) (w 0x27bc10381790006 0x80c320897103fa 0x1c5c0fb8a41148e 0x2cac0808f5883ef)))) (q (q (q (w 0x229c5a18e0883fb 0x1cd43c28a48840f 0x185c53c8d931fbe 0x80c35387a503ee) (w 0x80e75f84c683ef 0x29240fb86a70b8a 0x1e6c78c41f79b26 0x30bc0858786841b)) (q (w 0xd0c76c878c842b 0x29243538f190e6e 0xdc520421b9b26 0x289c5128d111d12) (w 0x5e4009871b1a36 0x1d6c7ec81f70436 0x318a0bcca311a36 0x285210dc3430552))) (q (q (w 0x364c06781f702f2 0x315c5a78c1c819f 0x1c641c94179864a 0x27241f88375014e) (w 0x1eb4322851d002e 0x2aa40f940a788da 0x10dc7bf41f3919e 0x1a9c0f941f78052)) (q (w 0x166c65a8f551492 0xec78289b903e7 0x1c6415587170006 0x2a42f681f70bd6) (w 0x14743a280a70c66 0x87e32287ad08da 0x165c01286df1efd 0x87c7aa86c30b6e)))))) (q (q (q (q (q (w 0x2a42f685eb03ee 0x1d1423687170c66 0x29c28e86450f5a 0x7cc2f541f78e32) (w 0x272478289b90152 0x410c42b83750076 0xaac23687170006 0x19143d68745014e)) (q (w 0x7ce0fb87190a3a 0x116c0548e6f1391 0x19143d6874503e6 0x7dc38c80a70a3a) (w 0xa421a8f7e814f 0x1eb423681f7014e 0x1adc4e140a78c8a 0x7ce2d589d68153))) (q (q (w 0xeac1f890431ae9 0x11b476382f1002e 0x7de31f851d014e 0x61210fc0831005) (w 0x91e4e184a305d2 0xdf42e983bd1ad5 0x3bd2148cc4b09a2 0xbbc25142b7969e)) (q (w 0x124c50142c99e0a 0x17741f689351156 0x28b42d6836e8597 0x135c49a89e110aa) (w 0x26cc50f877700e6 0x28344f2895b0d9a 0x40fc50a42d98592 0xb860c389511352)))) (q (q (q (w 0x150a178c935116a 0x280a0f9c9d503e6 0x148c14842f585e2 0x397c3858e2285ef) (w 0x174a17ecadd1246 0x3a32186c4570b3e 0x942cb430f82ee 0x18f472243158052)) (q (w 0xa0c0988de28633 0x1dea141c2450492 0x1ad456d80bf0a62 0x315c694809b10de) (w 0x8fc163817d2122 0x53443280d90646 0x78c05f431f8262 0xc7c619828500ae))) (q (q (w 0x209441f87fd101e 0xd43f487e50fc2 0x220c58c82e90506 0x335c2108fcf045e) (w 0x218419188e701b2 0x15d20f1c92310ca 0x1446185c70a6a 0x335c210874d045e)) (q (w 0x218419188e701b2 0x22141c92310ca 0x1fa447e868d0caa 0x335c210822f1106) (w 0x218419188e701b2 0x78c369892310ca 0x248c1748dd083c7 0x177460042859406))))) (q (q (q (q (w 0xa161428a24863f 0x9120f1c1e313b5 0x8bc13682bd0722 0x6244b8432185d2) (w 0x12c00c89a9028a 0x254428e81f110b6 0xba411783cb0e8a 0x19041cd404b8f62)) (q (w 0xc8411f804b0c72 0x78c142803b1632 0x36fc518404b9406 0x1c64491804b1406) (w 0x2584139893c8097 0x29220c4c23f0342 0x12c06541a18096 0x1d6c001831e8197))) (q (q (w 0x283a0f1c0cb1246 0xba40f18a2f1ba2 0x12e065804b1246 0x78e0ef8f530059) (w 0x7c65188df31449 0x68449180cb0006 0x6864d78a428197 0x1c0a142cd23059d)) (q (w 0xc7e29a84850262 0x21846a6865f0509 0x4c49181f0850b 0x5d2190c5f903e3) (w 0x30a450143519cea 0x17dc343828486a7 0x1b140d242858e9a 0x240f881a58f3a)))) (q (q (q (w 0x230a1b5c9231d0e 0xba41178285063e 0x22a421088610e9a 0xba474387630aca) (w 0x2912142c9230e9a 0x78c461438b8196 0x1c0c100809a871b 0x1d34174822f059a)) (q (w 0x230c472802c8137 0x326404d82018a6a 0x1fa441f882510c2 0x77c2e3848b105e) (w 0x8bc74384211592 0x7c41c5883b1942 0xba419087631632 0x1a321c7c9230e9a))) (q (q (w 0x122c417838f050a 0x77c01188ff0b8e 0x328474384211592 0x20ec3a682e90ec6) (w 0x248c0f883210716 0x374450440239632 0x80405f42859452 0xa1464c809b006a)) (q (w 0x2054412883f0046 0x32840ef87cd0fd2 0xe2c41d8ac9048a 0xc8474387630842) (w 0xba4117801306d6 0x218458c89230e9a 0x8bc18f838c8047 0x1594743842110c2)))))))) (q (q (q (q (q (q (q (w 0x248c3a682e90ec6 0x924146813a8403 0x20fc00f82011866 0x1f343f487e50ffe) (w 0x37442b28b37141e 0x218458c822f0a5e 0x3a1c21085d71932 0x32c01186d30ec6)) (q (w 0xa16491874d05d2 0x328a18fc0bf11cd 0x2942190c32b089e 0xc847fe8c631bf2) (w 0x134461831f063a 0x1ffc41f813b091e 0x1f343f487e5102a 0xa2c14680e312e2))) (q (q (w 0x8fc619824904da 0x32644308b19045e 0x1d8c74384210bae 0x248c3a682e90046) (w 0x1d3472f8dce863f 0x405f432b9246 0xcac122828b029a 0x203c41b88250136)) (q (w 0x8bc72f82c10fd2 0x175c64c88611632 0x1d3417487630842 0x53618f89231d0e) (w 0x20fc4618b850135 0x1f343f481e3102a 0x175c64c8861045e 0x1d3417487630842)))) (q (q (q (w 0x1b3a1b5c9231d0e 0x364381809b0262 0x283c00f838d86d6 0x1d8c430831f029a) (w 0x1d342eb82e91932 0xa1449180230da6 0x230c19082cc829b 0x924247804d0656)) (q (w 0x2c64117801f06d6 0xba43b18e8710c2 0x1d3472f8a63050a 0x282c1608837101e) (w 0x32c0a680230da6 0x21841c6414d9246 0xba43b185d71932 0xe2c18f89230e9a))) (q (q (w 0x32842e3882e850b 0xa140be828b08f6 0x175c58c823f0716 0x8c3b18e870842) (w 0x122c491874d05d2 0x7c5244285829a 0x209411788c3005a 0x1fa441f809b0a6a)) (q (w 0x1d8c74384210aca 0x1b4c64c874d0bae 0x218449182e90046 0xa34522401f850a) (w 0x1ffc41f813b0137 0x30cc12487cd0fd2 0x122c1428565003e 0x32642eb8421029a))))) (q (q (q (q (w 0xba41178e870ec6 0x218458c89230e9a 0x4ee521801f8196 0x20fc1908dd100ad) (w 0x1f243e588150ffe 0x28fc01a85f30be2 0x220c4b88b47059e 0x108c1458ffb03ae)) (q (w 0x218411f8a451492 0x30cc00f80230196 0x1d8c07184210276 0x195458c82e90492) (w 0x230c4918e870012 0x32c04d874d045e 0x53658c82e91866 0x75c1678535017d))) (q (q (w 0x1fe43ff880f0f9a 0x3a1c2108861045e 0x248c3a682e90ec6 0x2fc04d8056817f) (w 0x32c0a6848f0072 0x1d343b180e31866 0x8bc17482491246 0x1ecc4da40399632)) (q (w 0x267450c90848137 0xa2c4b88275134e 0x46c32f8fce817f 0x21843a6822f1186) (w 0x46e4918e870196 0xca0a6c535105d 0xba43b184210402 0x248c74381df0e9a)))) (q (q (q (w 0x123c0a640338072 0x91465084230236 0x8bc483828b11ce 0x108400f88611632) (w 0x77c3a682e90ec6 0x46e01c89231d0e 0x9142478033105d 0x230c0ef85c71632)) (q (w 0x1d8c743842103c6 0x8bc01c892305d2 0x108a0a6cca10e9a 0x2c64117828d009e) (w 0x108401c81df003e 0x3a1c3a682e90ec6 0x19541c589511246 0x13e4918e870012))) (q (q (w 0x4c429a8d5b105d 0x2b8418e8fcf11ce 0x46c0f188c312e2 0x8bc2e387b30256) (w 0x1f8409d804f10c2 0xba43b1842103be 0xe44918e870e9a 0x1d8c2108de283af)) (q (w 0x3a1c0ef874d05d2 0x328a100c0391246 0xcc10080010262 0x75c002817d0067) (w 0x218411787cd102a 0x1d8c210803903be 0x248c743874d05d2 0x2fc04d8a3083af)))))) (q (q (q (q (q (w 0xb344b8831d0446 0x15bc06c8ca10236 0x8bc3b1813b03ae 0x2c64491874d05d2) (w 0xe2c027834710c2 0x77c32f868c8137 0x8040be8282817f 0x232405f88c31ab6)) (q (w 0x1fa43e687e111fa 0x3f3c473813101b2 0x218411789e30646 0x108401c81df003e) (w 0x3a1c3a682e90ec6 0x7e49180cb0136 0x8bc3e688150065 0x108401c81df10c2))) (q (q (w 0x3a1c3a682e90ec6 0x340c16640339246 0xb1c0be803301b2 0x26c3b18861045e) (w 0xce491874d05d2 0x3414002811b0299 0x1d8c58c823f1ba6 0x248c3a682e90136)) (q (w 0x8c5248033003e 0x7e28289cc800b 0x1c6c0d9813d018d 0x1ebc1118647139e) (w 0x87401540238576 0x28b464d8a1e8067 0x26e0fd82188073 0x1dbc0768ab114b9)))) (q (q (q (w 0x10941128ae50056 0x19dc37f86fd094e 0x2fe361868f0cf2 0x2b92063c3371e55) (w 0x3660de89890d32 0x41c051821d0455 0x1f2051cb770212 0x121c2f4407d8f3a)) (q (w 0x6f41118123150a 0x2f8208dc46d0b7a 0x1a24451884f03c6 0x322445388af05f6) (w 0x28ec2ee8dc1030a 0x280423c8a3704e6 0x540cb41319446 0x4f62e28eae8277))) (q (q (w 0x17146e187350405 0x2c2c25c414d8d92 0x22fc4d2894d09ba 0x1c2c3a58a311422) (w 0x137464841978e1a 0x9e45e541d78b3a 0x1c444d9807309ba 0x1ce50f8a3b13ca)) (q (w 0x65c4eb82791349 0x256a039c0730e96 0x1ce039894d0e96 0x5342ac864d1429) (w 0xc518419792a2 0x1b2410689db032e 0x31f434080c0832f 0x248c460853907e6))))) (q (q (q (q (w 0x45426e85d511a6 0x26744d389a30ab2 0x1cc0cb8d87007e 0x5740a682150026) (w 0x19430b83970c32 0xc32086c9041a 0x1ce0098a2512a2 0x28b44d981d70479)) (q (w 0x25440398a1f1476 0x185c1cb80030026 0x19430c814d02ba 0x19632086c9042a) (w 0x30d44ed82f304cd 0x22cc45a892311aa 0x37aa039cd110966 0x12cc45a8a3111aa))) (q (q (w 0x291c0398a14822b 0x4c00185dd1a66 0x19e2039c77110a2 0x4ec0cbcc85201a) (w 0x84765871b00e6 0x8540328719057e 0x18641cb816f029a 0xc364820d0c2e)) (q (w 0x1bea010c6410026 0xc5c33c8aa11c3e 0x322c3dd8cef195e 0x31fc058811d0242) (w 0x8430c816f1dc6 0x367c38c871b0e2e 0xafc2918641176a 0x18546dd4065802a)))) (q (q (q (w 0x541d580650d86 0x1eea032c2bf0c82 0x143c04187451006 0x40a43ee40738e2e) (w 0x221417785c28277 0x75e1a9910c829b 0xe450f8d2f1419 0x2dc575403983ae)) (q (w 0x32c09d8bdd0b6e 0xe417789c3119e 0x24cc45a892310c2 0x1cc1d8814d126a) (w 0x3b2c52486a70d86 0x1c5c38c82c90e36 0x9bc5ed4039872e 0x27944d98a1f045a))) (q (q (w 0x26a20f1c1d7145a 0x32c42989db1c5e 0xbbc4e188cf1ac6 0x1c6c765872503c6) (w 0x80e38b87190592 0x21544d48e8513b5 0x29240398203124e 0xb8c64a40739d96)) (q (w 0x248c06588651386 0x2a9a106c7191d96 0x214c4598e85007e 0x276c38c8ecb041a) (w 0xb245248d330276 0x3bfa09dc7170e32 0x1640ce8cef1756 0x41407f90170166))))))) (q (q (q (q (q (q (w 0x143c0e88083098e 0x1cc1d2813b14f2 0xe430c815d02de 0x8432082bf00ca) (w 0x91a01cc3970e76 0x405c0248c8b187a 0x3b2c38b810b020a 0x251202cc7190e36)) (q (w 0x22ac3ec8d450d56 0x1a047c48927125a 0x11bc08686fd063a 0x405c035802701de) (w 0x3b9a032cc450416 0x1940078cef195e 0x241402c84c70e6a 0x1c641648ecb0bba))) (q (q (w 0x1b0c3be871b00f6 0x3e38b8eeb1006 0xd140d482550b31 0xbbc2e081bf0fe6) (w 0x5bc7758803001e 0x8432086c3052e 0x3e39d87190e2e 0x405c7c680490309)) (q (w 0x1fcc61e890d20b6 0x3bac03d82c905de 0x17c02885e080b3 0x443449581c111b2) (w 0x17e1f585dd120a 0x3e340f582291cd1 0x243482d816f029e 0x17c1778059187a)))) (q (q (q (w 0x1ec1648ecb1492 0x1c64320877d0032 0x1cec01087170e36 0x3c8c39b8dba80b3) (w 0x200c77580fb02de 0x3c02c85bb0a0e 0x19041d7877d0032 0xdbc0eb400f8072)) (q (w 0x53449989230196 0x2502032c2c905b2 0x1edc74b899d1a4a 0x287a039c0cb10a6) (w 0x26cc4ad8a0d034e 0x233c61e807313ca 0x1f544d940739386 0x215445a81f31d0a))) (q (q (w 0xb8c0f189271156 0x1a9c30c815d00e6 0x1ec1648a4900ca 0x135c2d5835680cb) (w 0x25044d089a500a2 0x3c03240739346 0x1c6c76586410072 0x1c5c01087190e76)) (q (w 0x24cc4918202801f 0x1c641648a49029a 0x57439d80210e2e 0x3c30b86a70c36) (w 0x3ac447040398c82 0x143c02f80590b82 0xe43be83890a0e 0x2924320800f1ade))))) (q (q (q (q (w 0xb2439d871b1d96 0x3e38b80210e32 0x17040808aeb1dd5 0x1b8c4d9403995e2) (w 0x30f4458880920be 0x269c3768d5680b3 0x23647728941133e 0x164493892b10aa)) (q (w 0x26ca02fc5dd1386 0x249c2f08763166a 0x2b74455884f11a6 0x10e41be8491115e) (w 0xc0c3fa86730cea 0x17742c98a031f06 0x2b6c639406585be 0x1640368921099a))) (q (q (w 0x1b8c4ad405980be 0x164174905f1366 0xb5a02cc9c3187a 0x28c202fccb52016) (w 0x13342cd8b41146a 0x280c3fa805f00ca 0xe42ee8a4300b2 0x2fbc267850708ea)) (q (w 0x185c0ae86a70712 0x29245628d6f0c36 0x1c64164873b1d96 0x1df400787170042) (w 0x5bc79640398c82 0x1661ad81b10366 0x17e2ee87f50ba1 0x229c56d8c370ee9)))) (q (q (q (w 0x1c64765845300be 0x4446a540658e2e 0x2cd45f0813103ba 0x14461b89a9045a) (w 0x2b7442788d30bc2 0x17741f5805f115e 0x290c03286b508a6 0x1c641648ecb02fa)) (q (w 0x1ec479140658e2e 0x48c2dd807b8a0e 0xf94011406580ca 0x1ee091807a8047) (w 0xba4493884910b5 0x2bf43bb40ef9802 0x250207dd05f0dde 0x3ec17480ef1702))) (q (q (w 0x6bc353814508a6 0x15340b785551df6 0xaec16481011dd6 0xbbc61e89c3075e) (w 0x170438b8ecb0e32 0xe4524873b00ca 0x19043be80190046 0x3be010871b001e)) (q (w 0x3b2c06589331e0d 0x4363928d631386 0x153480b840701e9 0x18640b787f30aa6) (w 0x1ec077810d0d4e 0x8c03282ef0b82 0x292400c8039075e 0x1c6438d87170042)))))) (q (q (q (q (q (w 0x19043be800f0e76 0x7045258a308047 0xb7c5018d630ec6 0x1a9c30c819d172a) (w 0x291a01cc0490bba 0xba46b1406597f6 0x19416f8cb51386 0x2bc2cd810b0072)) (q (w 0x20c08f84c70166 0x143c3d781d10bba 0x1df40118b3f0796 0x3b2c52486410e4a) (w 0x1c5c01087190592 0x2852011c00f0576 0x14c3b182f91a26 0x291c0478a431462))) (q (q (w 0x236461a805f0926 0x24cc49c88ab1246 0x33fc2ee8775126a 0xe669982c907da) (w 0xfe54a803f0ee9 0xfc49980cb1ac5 0x1c9401c82ef1386 0x1c5c38c82c91d96)) (q (w 0x34cc0108bd48073 0x285202fc7190046 0x17745218065822a 0x1ee69982e307da) (w 0x1ec4e180cb20bd 0xe5c02f87791d96 0xd1c01c86a70c2e 0x1cec0118641001e)))) (q (q (q (w 0x8452487190592 0x224501405f8e2e 0x1c64699805f1166 0xe43538617072e) (w 0x1cec00783470046 0x3e8c32080211492 0xe601180211492 0x8741b48f2d0365)) (q (w 0x5640b7812303aa 0x26a45df895080bf 0x2854512855f00f7 0xb8c5018a470113) (w 0x1c5c38c8ecb1492 0xe41e580210e76 0x3be00780230c82 0x330207ad05f0dd5))) (q (q (w 0x25244fe89a11b8e 0x3d4027808910a6 0x2924077805f1386 0x1c5c38c871b1d96) (w 0x64010873b0046 0xaec01c87b10796 0x311201cc641001e 0x1b0c3d7822307ca)) (q (w 0x3c38d86410072 0x88c1e987048073 0x1b0c69e87af1ade 0xe400782bb0c82) (w 0x22629c818c80bf 0xfdc45588770bde 0x1d8c03989271242 0x177416b82df0b2a))))) (q (q (q (q (w 0x280c06483ed19fe 0xfcc0e58dad05c6 0x3b2c52486770cf2 0x8439d82c90e36) (w 0x3c0708f8f0e2e 0xeac1cb87190046 0x190430c816f0072 0x1ce473583f681df)) (q (w 0xb5c16f859500e6 0x1774039ca030192 0x72c6d683ed19fe 0x1a94215867f12e6) (w 0x87407786811842 0x18640b781970366 0xaec38d8ecb1492 0x8402f86410e76))) (q (q (w 0x3c0708f8f0e2e 0xeac1cb87190046 0x177429340f58072 0x19c4610897319fe) (w 0x222086c6a70d02 0x1dd449982cb1182 0x3e3c1f68cff0bba 0xfc02789328113)) (q (w 0x22417789c301f6 0x4fc086867d07e6 0x2ac0d7814f028a 0xf6407a86a70c2a) (w 0xb2438d8ecb1492 0x17c39d80230e32 0x367c38b80e10042 0x3c15d87450072)))) (q (q (q (w 0x32c252404f8c82 0xfc49a893310aa 0xbc43ba40899386 0x2241718a0319fe) (w 0x367c02786170d4e 0x1c6c7658a490c82 0x1cec01187190592 0x3c01c80e10042)) (q (w 0xb84501404f8e2e 0x270c06882008197 0xb5c0968e7f20ba 0x12464380410596) (w 0x16424c8ccb0756 0x5408f8bb51b36 0x24d449988b50196 0x19040be8cff0eea))) (q (q (w 0x38415d82c91492 0x3ac475a8aa08083 0x10417780891d42 0x10607082c91492) (w 0x22608f8ee31995 0x9c01286a501dd 0xeac30c816f0112 0x17c02086a70c2e)) (q (w 0x1c6c38c873b0046 0x1cd401087171d96 0x3c01c8641009e 0x15342038598804b) (w 0x1fcc80b81091d6e 0x34677f88fa8197 0x19fc0e580731b59 0xa40778681178a))))))))) (q (q (q (q (q (q (q (q (w 0xfb467f85dd01a2 0x3e3c012806b0196 0xe5c1d5816f0112 0x10435386170c32) (w 0x38402f804f0e6a 0x1cec00780230072 0x1c5c765871b0e32 0x3e0108a490c82)) (q (w 0x8e6e48075040d 0x32406184050055 0x27f2012c1c9038e 0xe680389eb09d6) (w 0x1064d084d51345 0x13e1d6850507dd 0x2b3a02fc05b12e1 0x42c1b1406b8256))) (q (q (w 0x147c09587b31de6 0x17e602805e80e7 0x2263d085bd2165 0x1cac4b486311411) (w 0x239450d40c9981a 0x1ca064c0c912d6 0x16c15780c908da 0x32e0fc872100be)) (q (w 0x4ac17f833306c5 0x17c62e40d1855e 0x18540a190ec81df 0x93479f86d10756) (w 0xed40068f0281eb 0x42405780f50d86 0xa40778d6d07ce 0x147c0958f7d0bd6)))) (q (q (q (w 0x1cc6aa8429086e 0xabc065846701a2 0x16c6aa858b0192 0x1ce065846700be) (w 0x1cc3d987210191 0x3522039c05f00b6 0x29f2065cae718a6 0x1cc02f87210e4a)) (q (w 0x2c9412b84b680e7 0x1cba068c7130b4a 0x322077c725132a 0x29f4390805b0112) (w 0x17c03987210e4a 0x16c120858080e7 0x40ca02fc07300be 0x19241f340738ea6))) (q (q (w 0x32627589ee8113 0x291a07ad0ab0e59 0x3a244ed8971097e 0x29a07dc98d1352) (w 0x3ea086c3a51d8e 0x150416e411186a6 0x16d4065411586ce 0x229445988d31266)) (q (w 0x1fc2065c47f1186 0x17cc69087c715ce 0x32341168d430196 0x1f92011c02308fe) (w 0x1f1c17d82f9082a 0x17cc3af87630a72 0x229449188c1149e 0xa42065c9351266))))) (q (q (q (q (w 0x4c515413191b2 0x28e450e8fa10b3a 0x50e004875e8277 0x53e4a884e31429) (w 0x227a0acc4f10e61 0x2a8a0c6cb5917ae 0x65e67484110876 0x2e8a0d3c0131a21)) (q (w 0x2c9a0d4c45f11ae 0x6320d7c33f13f2 0x153c67f418d82c6 0x2b9469841b18b36) (w 0x48477180ac8367 0x4240828eaa815b 0xde45fe4105867e 0x70656d8b4a837f))) (q (q (w 0x4c645588b50261 0x7263d8812b1015 0x1120e8c2a503f9 0x2043ef40458c92) (w 0x3e408080b283ab 0x77615c86e483af 0x78e324846907e1 0x27ba08ec11d1979)) (q (w 0x18c0ee420189be 0x69e0d38f9480c7 0x4d20eec79715fd 0x2af448a41358f2e) (w 0x186430b83ab0407 0xea103c0130d92 0x1cec01d401f803e 0x8365738a8a8417)))) (q (q (q (w 0x4c649a81311271 0x2620fbc0e103ed 0x289210ac25b100a 0x81a10cc48b1a6a) (w 0x2b9c6a542078042 0x24840e0894a8453 0x2ab45c38e051d8a 0x29245188569034e)) (q (w 0x8fc3ad848b0592 0x400c17b89a28383 0x15a40d38ce11f22 0x234c459823f0c96) (w 0x22ac245804b1266 0x3b2c5248dbf124e 0x1df4039422b9462 0x316a039c9c31492))) (q (q (w 0x142c52480731c2e 0x28943be803a80e7 0x24cc11580730b42 0x122c16489c30096) (w 0x3b2c5188a490eb6 0x24bc70b8e7080e7 0x142c70b90b48457 0x292424582c90b42)) (q (w 0x1ac46d0423d8eb6 0x3ac11e8a4302f6 0x1d6c16487750456 0x28942d0864b076e) (w 0x2924245807305de 0x8ae3be850b1462 0xafc00a817b0155 0xc24325895113b6)))))) (q (q (q (q (q (w 0x50c29c868107e6 0x23042d88b871856 0x24d449988ab1246 0xb242b4877d0456) (w 0x11e4765823f0eb6 0x1cc1778a250b42 0x5ee5188a490916 0x3ba47968c851971)) (q (w 0xafc00a848b0142 0x8fc32581c10a46 0x2860bd80731d96 0x118435382f50ee9) (w 0x88c3d78ec7099e 0x1d6c16485691c2e 0xbbc51285a10c96 0x28c4524848b00e6))) (q (q (w 0x8c51f422b82f6 0xd1c4d48a1509a2 0x1d6c16485690142 0xbbc51285a11d96) (w 0x28c4524848b00e6 0x122c2e5402382f6 0x2924115800f0143 0xc6a115c02302f6)) (q (w 0x303c1e28c8b023a 0x2b6c43b81d7176a 0x5400781431242 0x8ac0e08523057e) (w 0x289423c817b0046 0x3b2c11f807305de 0x1d6c24582c90ad2 0x3ea011ca311492)))) (q (q (q (w 0x29243ad85690e36 0x1ce2039c0231462 0x1b0c101411d9cd6 0xeac08e8009052e) (w 0x34401b411d872e 0x2b6c80189550eea 0x249c49088ab116a 0x35bc00481430e72)) (q (w 0xbbc51283ed023a 0x3b1c23d8f8f1386 0x122c16485690e36 0x8c5188a490eb6) (w 0xde0d380730c7e 0xbc429181311429 0xbbc0d3863f0ad2 0x2924011871b1baa))) (q (q (w 0x34b2039c48b1462 0x1cc3ba80eb0d4e 0xdc050871b1baa 0x1d6c24582c9034e) (w 0x1df431f80231492 0x234c1148a42806f 0x2b740ef82fb15b6 0x29346448185114e)) (q (w 0x62427480511716 0x168423c856912a2 0x13e2039c9a9045a 0x24e41968d1519ee) (w 0x2b44345868905f6 0x6345fc8bfb0eea 0x9c451f86b102c6 0x1cc0478a4312e2))))) (q (q (q (q (w 0x1c6c4d4898d045a 0x16843ad82c90ad2 0x2924245803b144a 0x3b1c38d811080e7) (w 0x2924245803b0eb6 0xb7c54d407380e6 0x1445c58185114e 0x11ec744898d1386)) (q (w 0x25c44a8827d0e36 0xb242b480731352 0x289423c8a490eb6 0x8c01b848b0076) (w 0x2f7c21140239462 0x105406b803793de 0x11e42d085390a76 0x78449c88d91182))) (q (q (w 0x50c32a87631856 0x15a452489331246 0x1ce3ad848b0592 0x28624582ef2035) (w 0x248c05080731449 0x42d2039c5691266 0x1d6c24582c90b42 0x3b2a068c0731492)) (q (w 0x25442878af904de 0x276c50a82351d82 0x248c59287d91352 0x2844e188cf125a) (w 0x1cc0688a2505de 0x1d6c24582c90ad2 0x1ce0118a311492 0x1c6c23d800f0329)))) (q (q (q (w 0x122c17789c30076 0x33c5fb81428143 0x23646648a4281a3 0x4462b48cd081d7) (w 0x16842b480eb1255 0x329c55140eb9492 0x7843598767131a 0x290c2b487631856)) (q (w 0x4443ba8ae701d6 0x16843ad848b0592 0x19ea075c71b1492 0x1bf430181750282) (w 0x1a0400786c3052e 0x1ebc31c8c2b0286 0x5d45638fc68223 0x18e400786c3052e))) (q (q (w 0x1fc411b88a4823b 0x2b9c36084470cc2 0x244d48ce108e6 0x21dc29c83f3023a) (w 0x444493892115b6 0x17ec38d80eb0da6 0x1d6c24582c90ad2 0x168423c80730046)) (q (w 0x28c452480a1144a 0x24ac0f0876280e7 0x14e463d88c70d1a 0xdfc44988db0802) (w 0x39742d384911516 0x1b4c4f78a3f09ca 0x3ecc32a8ae708f2 0x1d6c24582c90eea))))))) (q (q (q (q (q (q (w 0x28c42b48a490b42 0x122c16487751b9a 0x292451885a10eb6 0x30ac72d814281d7) (w 0x22ac43b89270a72 0x1dd435380eb114e 0x1d6c24582c90ad2 0x28c452485a108f2)) (q (w 0x35c0f0803681d7 0x14e429d84150caa 0x236461581430ec6 0x24cc49c89231182) (w 0x122c164856901d6 0x29242d084790eb6 0x28451280731462 0x35405e40238046))) (q (q (w 0x2dc7ac4037806a 0x11e42d0853b221a 0x270c16f82ef144a 0x248c460804b0ec6) (w 0x1ce2b4848b1266 0xb7c38d81d12219 0x36fc4e185690ec6 0x1d6c24582c91d96)) (q (w 0xbbc6078a248143 0xd1c66640d79492 0x1a9c35988fb10d6 0x3443bc877515ce) (w 0x168429c83f301ae 0xbbc5128a4308f2 0x1cc1288569058e 0x122c164871b1d96)))) (q (q (q (w 0x248443b8a490eb6 0x35e51880230142 0x220450a84d117e9 0x33cc2ad81db0d66) (w 0x30fc4a88a25137e 0x1cc618847b0416 0x1d6c24582c90e36 0xba449088771492)) (q (w 0x2e2c52180d71386 0x8c05089271156 0x1ce51885691d96 0x11e423d820b1449) (w 0x35c4e180730143 0x1ce011848b0e36 0x28638d848b0141 0xdcc05d85a71ae1))) (q (q (w 0x14e429d86c115ce 0x3ea451286550b42 0x11ec451873b0416 0x8bc38d82c91492) (w 0x248405088771d96 0x1d6c0258dbf1266 0x8c51885690916 0x1ce76580730da6)) (q (w 0x2b9c29c844710d5 0x248456d88770ef2 0x74416f8dd117f6 0x289423c8251068e) (w 0x28624589c305de 0x13941b684130709 0x204401b8d35092e 0x111c3f68a8b10f2))))) (q (q (q (q (w 0x21dc57385390a76 0x24845fd88ab15b6 0x122c43282f3124e 0x276c2d084790ad2) (w 0xbbc51285a10142 0x15a476580731386 0x29243ad848b0592 0x152011c0231462)) (q (w 0x14ec5f18e2d006a 0x22ac43b88d90926 0x11e449389211256 0x1e5c082865280ab) (w 0x2342e284c680e7 0x1cd461d40a18046 0xa3a050c0230142 0x28d445787d91fc2))) (q (q (w 0x289423c8a310ad2 0x2ee4c680230026 0x443a06bc74b2219 0x22cc0d3848b1a66) (w 0x3ae01189c303e2 0xaac7c7886711c5 0x3ac322874504da 0x4c512848b1d96)) (q (w 0x270c3cb80a104a2 0x1e22075c02300e6 0xa943cd81059db2 0xd0c01141118672) (w 0xaac15480ba823b 0x1c6c011811101d6 0x8c08e810481d7 0x20a2098c0eb023b)))) (q (q (q (w 0x10f46e88927116a 0x3ea20bdc26500da 0x270c4858fcf1d52 0x5ec18e833f0efe) (w 0x217c43b853907e6 0x4c47f08dd11242 0x15a438d8ecb01d6 0x28943a584791462)) (q (w 0x28408881a70026 0xdc458840eb8046 0x2854098c4d11ad6 0x1abc0dd868282f7) (w 0x22443f680370802 0xe140038879101e 0x105c5ef803506da 0x124429c853b061a))) (q (q (w 0x22ac43b88d90926 0x374449389211256 0x1e3a584790ad2 0xd60098dcb1449) (w 0x1cc4e182e91d95 0x235445a910a8313 0x122c0c48a4317be 0x69c0118a310ad2)) (q (w 0x62607584cf0142 0x6362b4899117bd 0x443c45989230069 0x28c42b4848b0312) (w 0x133c05081a70046 0x148c4f780eb0a46 0x1cc492403581d6 0x28c42b4875b0176)))))) (q (q (q (q (q (w 0xd408884cf0026 0xa7c07580230142 0x2c9a039c11d0552 0x244416f833f1bee) (w 0x15a438d80131ba2 0x4440098a251462 0x3ac03987430046 0x211c2e6895080e7)) (q (w 0x249c49588d90baa 0x133c01a811100e6 0x15a405081a701d6 0x3c6a01ac0231462) (w 0x35ac4a383970436 0x12441be88b50b9a 0x4c51284791156 0x8c493803508be))) (q (q (w 0x211c2e984510baa 0x23642458f8f034e 0x1ce51885691256 0x8c03981351485) (w 0x1ce0118111006a 0x4c5128fe11ba1 0x2334011811100e6 0xd601a80230116)) (q (w 0xd41558c470045 0x240d489ee806b 0x122c699806480e7 0x22e30b839700cb) (w 0x22d446c82911429 0x395c493892b1156 0x1df410381a70012 0x15a4245863f0a46)))) (q (q (q (w 0x4c512874b1462 0x1ca050c0350046 0x309c3538a4316da 0x15a40858f1913f6) (w 0x34cc0d380231462 0x34da05dc0a10916 0x37d41cc8c7b0cca 0x3b2419d8a1519ca)) (q (w 0x244fd8f791386 0x15a405d80210216 0x28943a584791462 0xc7401a80230026) (w 0x34cc0d38ecb0e36 0x290a010c0a10916 0x1e5c3bf87330116 0x28c42b481a70042))) (q (q (w 0x8c0098a2508f2 0x143c09e40218142 0x8601180210117 0x4c2045c08b0045) (w 0x24ac45588b511b2 0x240a18399124e 0xe5c11686170d92 0x15a40328a151352)) (q (w 0x1ca032c74b08f2 0x18843998e1517d2 0x34cc0ee8a4300ca 0x122c765808b034e) (w 0x4c5128a310ad2 0x28401080350046 0x28c438d8db08043 0x8c54680350042))))) (q (q (q (q (w 0x25443b9898c80cb 0x28c42b48a151352 0x194039c1a7006a 0x1f02010c71b0042) (w 0xbe440c80070be6 0x14c0268d13022e 0x17544598d6b073e 0x1e268856911a6)) (q (w 0x249c62985d71a25 0x234c00384931156 0x13443a584790ad2 0x14e41b68e6c800f) (w 0xbf424885d70ece 0x1c56e89231182 0x13443a584790ad2 0x22744078036800f))) (q (q (w 0x110c0bd84631216 0x14ec58883bb082e 0x21dc46c8e950a72 0x248449588ab116a) (w 0x2e1c10c86b9124e 0x28943a584790ad2 0x13440d380230026 0x19650a8ecb1462)) (q (w 0x22e4f78ec713b5 0x21ec4e18e7b1481 0x22cc74489db03e2 0x26340458a3f13e6) (w 0x4c51284791462 0x290c01a80210046 0x19650a806500e6 0x2e1c51f87eb000d)))) (q (q (q (w 0x3472003c74b0ad2 0x229448580370462 0x372429d8dfd0262 0x21dc46c84931d2a) (w 0x248449588ab116a 0x11e42b48007124e 0x28544c684d10e96 0x69c039808f00ca)) (q (w 0x8c0098a251462 0x68400440078042 0x3a44e182e90eca 0x28c42b488a5124e) (w 0x4c512874b08f2 0x19601187970da6 0x1ce7d485c51699 0x1cc03280e91879))) (q (q (w 0x1c01080350046 0x8451f4065931a 0x9dc61c89c280e7 0x290c5468fe113b6) (w 0xd401189a912e2 0x1ce039800700ca 0x36c2045c8770271 0x28c42858e311b3e)) (q (w 0x1ce0398007006a 0x143c2cd8ea31e51 0x2a347f08db1031a 0x28c403989ef1486) (w 0xd40118013144a 0x83a032c065000e 0x20042cf8a8b00f2 0x1e4536803680e7)))))))) (q (q (w 0x200440980730a76 0x17c42f987c30f8e 0x13442a88a510ee 0x26dc3eb89271242) (w 0x3a244ed80d704de 0x11e42b48a3f1352 0x2634032879b0e96 0xd40108007095a)) (q (w 0x28c40118013144a 0x1a2468440078e36 0x266417387ed0dc2 0x28fc55b83270c4e) (w 0x2b7c4b88217069e 0x21944908adb1252 0x10c9db1486 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,17114800353),(2,229256563482677),(3,136904231067733),(4,15704498285),(5,1121524964774281385),(7,136904970133673),(9,2089179),(15,9187491979034468450505),(16,23204014895143589948181993339710459667349433286709),(18,1058457525413044379),(22,1315105519970877477),(23,27179728942),(24,13020446739),(25,918840438735315100),(27,155035032051733),(28,963886881912594521),(29,136904634491092),(31,945853897755955137763760521275),(32,7896161326732369666102),(33,76169411041232688092741781),(34,596755108429326495972593049753),(35,7896161332229927804992),(37,15385706070337602936885),(39,70126220946838673564442760),(42,518636188028058958342074610293787983355956),(44,5213153742139295092640780224110728),(45,905329640121639065),(46,1080990367828877417),(47,7416460412427028340857),(49,65289853477495015019356313),(51,878300893853974677),(52,72846340961473636802568345),(53,8892344074403931758745),(61,450656118166911151893482479669),(62,140203907621051),(63,968380583385440407),(67,106664910143639),(68,72845750562080487003160745),(69,124826092304153396034314266),(72,103372529531964217392562246),(74,1040449723704877209),(75,5192853994419858785923800360198169),(77,7748633174526719900415395639951400),(78,66526158168089),(79,855784545655660693),(81,77379554449546670981324953),(83,9187564039926101573800),(84,1144046259231064117),(85,574462515688425413388788842632),(86,68010047220550132024115336),(90,1008923977161056309),(95,77380587593334282598015144),(96,1148547663124029642),(99,968380035039043737),(100,109959283679317),(101,521333357785020881043151972354977444544530),(103,136905305702511),(104,616566683746944507026657230940),(108,77380587593328782959190185),(109,51176819464274150736473667243469864978),(110,68010010358599277698293849),(111,123709555400887),(112,1121520015763841193),(114,945844527437150500862756110395),(115,1080956278068961333),(119,1080956277666545720),(121,115158006602571877834752060),(122,116561655308344),(125,76169411005200041977569372),(130,1153061705091580087),(134,1121528813467541657),(138,5192891128091366012490611881672858),(141,77380661380305077797396649),(147,70125667499479366492561603),(151,459390804176461861),(153,76473450493249244509110465),(155,126035128885296710801858584),(157,1117015867252473951),(161,1711496509650845788),(163,633902075796053851399440351408),(166,7748497027419855854985855988875374),(167,117657945710681),(168,596756921522908011636685324451),(169,465523227511554482182720107717173505802264),(170,58337681405931763935813792),(171,544992735355543608),(172,544992736026632248),(173,93096586134130792160239636),(175,14020088513048997175325),(176,309521885453336992541833625632),(178,117582129842019231404351534),(179,42540164200553539693632613789220470937),(181,70125630596977421876273305),(188,314474553079809162431691153461),(191,435612607472192712366031549903601534386215),(192,72846082657525256110481568),(194,309521885453314471244692078612),(195,119861129764959),(197,22972025781609006702493714),(199,69822882502625414641688712),(200,140202162593945),(201,1117010368755073113),(203,58487999441028388066605632011695783961),(207,1085497268340842666),(209,9150269673678358126647),(210,140203907703009),(213,72846303896839356083912868),(215,1148521271623344294),(216,76775054677783553795899487),(217,9335115474518916300993),(219,16643850296),(222,8892393616748611903657),(223,76775645045663053290987715),(226,1035933479492452473),(228,9187491964739139371161),(229,869299742987083938),(231,58337681374402168229200029),(232,1121502422705332407),(234,7969898763984284418201),(235,972878684984909960),(236,77380144799411771429953708),(241,72845750548569687986610312),(242,314474551308705530535108558884),(243,1148549862080168091),(244,1067474620473893037),(245,309521885453314471244692078628),(246,8892407127548030886075),(248,15385733098532436926517),(249,6937123890991353344450923869495360),(251,9187564043226247143617),(252,112163139592373),(253,14093884496544566485039),(254,869298094726381751),(255,1148548761762881719),(256,109959283679319),(258,1148550412104114359),(262,14463967798673120411726),(263,11437233557518980341782),(265,109959283408937),(266,1785005566613209226108088841568264),(271,136904298913945),(275,594269556538388465365521072288),(284,123709555400857),(285,2535600813079384811833132333932603),(288,127008023060633),(300,963886880705118329),(303,117655865073749),(304,8191322751511396016295),(308,117661972242521),(319,1376313),(328,479174404018094896419204732813829007401045),(331,1085496718383702182),(344,302086991847291570088711700505),(346,38388006841624610099077145),(347,14130777986340917829717),(356,1144052860529049723),(361,1008922878186299481),(371,1720444883556851791),(373,1035951073826242681),(374,963886881376223353),(375,136903896236219),(385,112163139592379),(387,112162871140533),(388,1062978718233223331),(389,1139539911093215405),(391,69521167552051121539530905),(392,633901773564549400996802396320),(394,1135028616763703469),(395,14228742341),(396,77380144857966264375058601),(407,130306356609221),(420,38388007003771790749769793),(424,7896107292886784344231),(425,119860995530845),(443,14631395525),(448,93699647091390703979397173),(451,4612100382032457539620),(458,9298226471827102138524),(461,1080962877890748475),(465,1013428677844066457),(466,1121528813467279513),(476,102762089251004096147169351),(479,4612172441275964235818),(484,140754602959038),(485,1121523865665151129),(488,9371999958215322099796),(490,7969961814928219381896),(491,1049460773398061206),(496,1135030266232471725),(497,138554573168797),(498,75264524615074074403963049),(523,12986944728738331992133),(524,819721659145166913),(525,32946217245302501107204124),(526,13355938164705535279146),(527,127008090284233),(529,4132561623149539852316),(531,38388006751550968015790118),(550,12618072894360322195535),(554,968378385771700377),(556,118761685827737),(557,77380440019376194557911200),(562,810731503931039785),(569,4686036005156035502171),(573,1144037462735388731),(574,66526963638328),(576,15385134055458016354354),(578,218259165700130),(579,15906611389),(589,574473699433001613256222384281),(590,9445872482560438108343),(591,83571004678209),(592,126457259958377),(609,8486511163793929453621),(650,77379554490089514330497177),(653,123158725075048),(662,614088083216772623535688581270),(671,84120760549461),(672,131953275003048),(674,127005942538409),(691,105565331071080),(694,999917328266616985),(699,83571004612693),(704,126455112474680),(705,136354878259256),(706,100063679021121),(710,8892398125847408255189),(721,105565331071064),(740,2535603294399629575351016874278968),(750,1135030266031145053),(751,302086991293758629194781614118),(764,17114603713),(770,767561212363858469187100270645),(775,123159664599096),(776,126455112474712),(783,1148547113099509926),(788,105565331071033),(789,38387859366772102945759273),(807,116556353429560),(809,1153061707239088311),(817,520014602124716410713876761506771750051868),(822,123153423179832),(842,139104127639708),(846,138554573168874),(861,213863535337579),(863,14093884496543895527471),(864,8376949636931952490052127688450130),(879,138554371817629),(891,66526292287513),(906,139653682085999),(925,136904701305001),(927,1148544910854889641),(928,72846082666531905810735257),(939,15237492543925791449141),(948,122060220735641),(949,117661972242488),(965,61662338072320388378099860),(967,968384433085554841),(992,213859441066002),(994,216059135492124),(995,218257487577106),(1001,3121461),(1004,3547457),(1008,213310356422684),(1009,77380144848956864553558189),(1010,217708402933788),(1011,1013431976378949785),(1014,26105987118),(1015,3416427),(1016,26575749166),(1017,120409543688347),(1019,3542202753600629358638),(1021,3219733),(1025,136904298913942),(1030,3547417),(1032,3219739),(1039,72846562344937564031951017),(1040,3219749),(1041,7084306412612870471737),(1046,92367097372725),(1049,1711436584052072507),(1052,93091900179183281316896793),(1054,7017946483097062294205434597572642),(1060,3449141),(1062,623979815249778180857082904730),(1063,3547445),(1064,117661972283475),(1066,3449143),(1070,1765480878152605755),(1071,3383611),(1072,3416379),(1074,14020097521897586565173),(1076,77380144799411771899814089),(1078,1139516821147672730),(1083,3383643),(1087,123159665344601),(1089,114859537981652103437107245),(1091,1085496718316462281),(1094,14093884488297558581335),(1096,3187019),(1098,1139534415615500477),(1100,12544920927262277804052),(1101,574473698879504701157432172697),(1105,1860053722890649650),(1106,1896082519909613618),(1109,3449173),(1114,3449175),(1117,64382716246792943017574548),(1120,3416411),(1121,1878068121400131634),(1122,76472860044298904206246048),(1125,8121024597),(1132,3514721),(1141,3449191),(1146,1085496718316355740),(1148,3481963),(1152,1117015867252736089),(1153,93090424349585941761245209),(1156,9445818464106941358256),(1161,131954818097240),(1162,1071985918561763498),(1164,123155503849561),(1166,136350717059177),(1167,123159530381401),(1169,3416445),(1176,38388006895682651182080059),(1185,7969682565354519453717),(1191,940910600817609879930698440764),(1195,8855392002072592121945),(1196,127008090284227),(1198,9371765728147974070329),(1202,2089050),(1203,900812292571930729),(1207,68010268680586249377489056),(1210,69124237313642618940594144473237594162),(1212,136352864542825),(1214,1144046259231162536),(1225,136355549610089),(1226,136355549347945),(1227,9408924951217222099113),(1229,123709488029849),(1243,37783433282878050377572372),(1244,9298154428528259072189),(1256,8892393620595224207441),(1257,9187523507530461880503),(1267,616564265748172726876153389249),(1268,14020088496006164389941),(1270,8892402623947866644649),(1276,104465886920859),(1283,77380107905920325610176705),(1292,8892344059559786389657),(1310,8892344063958369771673),(1321,126941897095547263807578165),(1323,596759038729724008855957414057),(1326,77380144844453266469634219),(1327,12349530278),(1331,1117015867253227609),(1332,123159664599129),(1333,136355549855849),(1335,4685882870672667492414),(1336,1117015867253129305),(1337,8855473099851233566804),(1339,864791195288543289),(1340,1071984270166909123),(1341,66528037625944),(1343,66528037625912),(1345,104465887043737),(1347,14020097521898593099821),(1348,4612172439626495467540),(1351,3800380596242677555218),(1352,76473450493255292561400001),(1353,14020088513050138124341),(1354,1720444884026351671),(1355,1148550411634352315),(1356,3383607),(1359,105565196853305),(1361,351322555464122396),(1364,15533194443543337681064),(1370,140203706212539),(1371,139654083764327),(1372,1148557009375576286),(1373,66526292549688),(1375,9445854480257496047785),(1376,762647233610799449376683343892),(1377,1085496718316355754),(1379,1071985917487964323),(1381,1040449725718405270),(1385,115461787683056913834795062),(1387,14020363234275937181756),(1389,3383679),(1390,3416405),(1391,3481969),(1393,9187528014422650347573),(1394,139101912703165),(1395,1720444884831944751),(1398,12544200351321898524692),(1401,1148541614467752086),(1402,77380144799411771564171424),(1405,1720444883154198590),(1407,1153061708514517182),(1410,596759038729728524000725369008),(1411,3121499),(1414,314474552268048828302413512757),(1418,139104396091548),(1420,3416373),(1421,869299194237984938),(1423,42540326499454122751438858546780045464),(1424,14130642861308592717856),(1425,1071984270166909129),(1427,1148521271623344282),(1431,1148524020133961878),(1432,77380587593332631518388400),(1436,126457260597445),(1437,77380144655277889508679840),(1441,3383639),(1444,14093884496543291547703),(1447,3137917),(1448,4686036005156035461182),(1453,66526359593013),(1454,76473450290568017609162921),(1455,1148550411634417830),(1457,140754603065537),(1458,4077244706686494667585091468992662),(1459,1153027620096835735),(1460,999917328803635350),(1461,1139516821349032106),(1464,1906764406487333368679663697018905),(1466,136903761068118),(1467,8301940162808614428822),(1468,1067481769648562348),(1469,9445602263834016743584),(1470,1148524020133863590),(1471,70126220762173494508462216),(1473,32342123319906909152313362),(1475,14020088513049064382517),(1478,11806208973589176557600),(1480,72846304040963891955007624),(1481,1071983718397690025),(1482,7121298999746992873625),(1484,544992184660041753),(1485,544982289055416361),(1486,93998483759847569669636138),(1490,11437274092115052650518),(1491,945862360605771472568673362030),(1493,8892389116999288594608),(1494,9445818460807668277424),(1496,126457259958360),(1497,1053946778960019610),(1498,972882535221764232),(1500,102766738411480520912969796),(1501,72846340749793457857699976),(1502,105564391546937),(1503,314464578630037007611051024409),(1504,14093884491596093415511),(1506,8744815164409612288203),(1507,66526963572761),(1510,66526158266393),(1511,100065759666264),(1512,544992735221162009),(1520,11363577185613537116185),(1522,1080990369440235641),(1523,66527433597013),(1525,11363757335096324431908),(1526,66528037478473),(1527,14430027967),(1530,309521885637935054162676383776),(1533,4686036005155095937084),(1535,128654404575399),(1536,1711436584052023349),(1541,123157517369465),(1542,66526292647992),(1545,1071984270166532259),(1548,104465954168993),(1551,98964167204921),(1553,1040453574143418569),(1557,1711437685778645084),(1558,14093884498193632993367),(1565,140754602877111),(1568,1117019715409215577),(1569,75264524615086170307109057),(1570,77380144857964064882098352),(1571,140200082071705),(1572,12953510041),(1574,100067638714456),(1575,139103322218668),(1577,126941823295046977894154269),(1580,1040435979809480854),(1583,11585393047884370771994),(1584,8302034753247350751383),(1588,72846562326919315621159088),(1589,70126220906305177406480579),(1592,71637414930178279128506504),(1594,1058450378654703779),(1595,1720444883825385566),(1598,1711436585126076507),(1600,855787295844130979),(1601,1058449279075770522),(1604,38388006945221697126178836),(1613,12618144953603694714950),(1614,873802793932513442),(1615,117661368910023),(1621,130307832766626),(1622,2072628),(1623,132507057873052),(1624,77380144799411771899748512),(1625,963886874597425235),(1626,14966816955),(1627,104466222637217),(1629,9445746381771073093816),(1634,77378373745326615895974041),(1635,41210956487186993291531205094705529025),(1637,65289410719595254227607702),(1638,1135019818925662388),(1641,131954281685163),(1642,1720444885033402430),(1643,14020097521898660306997),(1648,1720444882952609847),(1651,864791192536604731),(1653,309521886043763423784488026186),(1654,1085498367583789254),(1656,8892402629444485013660),(1658,819747501359702073),(1661,9150593986731625611357),(1665,105565599555647),(1667,12617996334815991488534),(1669,127008694264009),(1672,123159933796447),(1675,109959283810407),(1676,1878069771338784859),(1679,15385156568508015271989),(1681,27505866598602031528951835),(1683,596759038729728515203826811048),(1685,96718751551107552183230505),(1692,309521886043610281603397730324),(1693,11363487112521276825641),(1696,968380035508920473),(1699,127008023158985),(1703,999917878961954969),(1704,999917329071923353),(1705,109962438058089),(1706,77379554481075717200683161),(1710,12175328514744127152194),(1711,2072696),(1714,66526963736632),(1716,11363739317399145783337),(1719,1085496718383702214),(1722,8892344074404938457281),(1723,2072660),(1725,115154685747236362636640330),(1726,1153044113106895024),(1727,594281343638898664397738393736),(1728,72846082535912671599263897),(1732,140754603065567),(1734,66526158331960),(1737,131957099847791),(1738,115461271246285942704291899),(1745,140754603040999),(1746,1040449724912951449),(1747,38388006900180751506399285),(1748,1153061708313141463),(1750,102266125508775),(1753,1085498367583903945),(1755,1148550411634155686),(1760,12544348970109601751060),(1768,1711436583985127484),(1773,100065759666233),(1776,116556353511513),(1783,968380035307593881),(1789,12618009845614873600022),(1792,1720444882751512638),(1795,102762089264516544363667485),(1796,12618144953603694714902),(1797,1720444883825385534),(1798,8486502191234593341590),(1804,118210252177591),(1806,1040437629345521833),(1811,1720444884026613847),(1818,72846082657525255842046112),(1819,76473450484245892672528553),(1821,140204712845505),(1822,544992735221325880),(1825,1058450378587398298),(1836,1711436585125814331),(1839,14020088513048594522141),(1841,103367843513966311968006217),(1843,126457461932231),(1856,855785096552456355),(1857,1071986469458370723),(1859,1711436585125765173),(1860,12215287859),(1862,968374537346662553),(1863,1148520721666203814),(1867,11437553315291949621286),(1879,122060287959193),(1892,102266796671027),(1893,2039860),(1894,1535796200598241372),(1898,70126220762172394527023240),(1900,14966784183),(1901,38388006945223346661892151),(1905,106663500783767),(1909,118210520432791),(1910,140203907596481),(1913,72846082666532455566549145),(1914,14020097521898660520021),(1919,119860459299015),(1921,8707921659766498492578),(1923,1720477324451766382),(1924,123709890928812),(1929,131956831363160),(1930,7969822202790015082632),(1931,105015709982886),(1934,2367765),(1936,66526292410393),(1938,66527433334839),(1943,123155503849576),(1944,66527433515093),(1949,126455112474729),(1952,1148544911525994665),(1954,864791194214801465),(1955,1148557008301646014),(1963,127006546518185),(1966,118210453495974),(1968,900803496478711893),(1972,1153061707440644279),(1984,104466155389079),(1985,12550750359),(1990,123159530414173),(1996,136354475982937),(1998,123159664599144),(2004,15705358435),(2011,864790095776915560),(2014,309521886043781438182393307189),(2018,7932973756138441334953),(2019,1144037463138140328),(2032,105565196886077),(2033,8486502191234794717339),(2036,123153423212629),(2037,17046675579),(2040,963886881912594536),(2044,1720514708115996782),(2045,100067638714425),(2048,72543445194081598597414971),(2055,756688308402659385),(2058,864795594610581672),(2059,873787398487720084),(2067,76775644937549720843518036),(2069,106115221610646),(2074,4686036004055584063548),(2080,100067638714472),(2082,105565600006207),(2083,15704998011),(2093,864793395117137981),(2096,1117015867118518361),(2099,8265105231898758324310),(2101,1116998272919437369),(2108,15637356632),(2118,1117010369560379481),(2119,77380144799411771899830473),(2121,9445872506202152771771),(2136,1008922878186299496),(2138,14094177263506634522718),(2139,959373384130699413),(2141,116561655562329),(2154,8892344059559652270249),(2155,8191327264457073377433),(2156,77379554359467530467483801),(2157,544992735355641912),(2158,7822320312739561152576),(2159,72846082585455016682102953),(2165,1482836),(2166,873797844385079445),(2170,14020534418896909189245),(2179,1153061707239325911),(2182,14020390286112150470748)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2444153 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ea40048fbd1351 0x4045ff82dc8047 0x74413282630602 0x8c01ac2a50662) (w 0x11e43ad80030592 0x122c1778a250abe 0x5da011c0071d96 0x99413181011c86)) (q (w 0x28fa032c2a50662 0x1340c588a50be2 0x7ac207892700a6 0xb7c1818763030a) (w 0x1ce401800680a7 0xb5c16d81c70395 0x14c03981011906 0x26a4116897104e2))) (q (q (w 0xc164802300ca 0x28942af84790eb6 0x1c765848b05de 0xb2452485c70042) (w 0xedc3ad80070006 0x122c1778a250abe 0x1c28e841f1d96 0x8b419289748043)) (q (w 0x14c06f89a880a7 0x26344ed88651246 0xb24524802101c2 0x28942af851d0006) (w 0x122c003871b05de 0xa9405340218eb6 0x19143d68745157e 0xbcc07940738a3a)))) (q (q (q (w 0x276c2af848b10ca 0x3b2c086871b1492 0x1ce003800300e6 0x8403985bb1885) (w 0x122c1778a25000e 0x11b40fb89e68043 0x26e422d40798c8a 0xbbc65a80ff199a)) (q (w 0x2132050c7ad0e36 0xc5407c80f101fa 0x1e405085e30bd6 0x147423687ad0e36) (w 0x1d6c07d40a185de 0xf8c1ca40bb8abe 0xfcc05b867705ae 0x14e429d831d0d4e))) (q (q (w 0x16ac7008e2701a2 0x248456d8877142a 0x11e43ad82c9221a 0x122c1778a250abe) (w 0x34600380031492 0x122c01080a10e36 0x53206bc0070eb6 0x292439d800f019e)) (q (w 0x97403a80ca819f 0x3a24138816310aa 0x1945e089a9126a 0x28544b88023147e) (w 0x290c31f898d030e 0x11e41648a490796 0x1c6c1778a250abe 0x122c00180210142))))) (q (q (q (q (w 0x1c06b80e10eb6 0x292403d8a148047 0x1c0018a250abe 0xd431f806480eb) (w 0x1d4070851d13a6 0x1c6c06b8023131a 0x1c24582ef0042 0x84070897c8043)) (q (w 0x8e00380030e36 0x33c01d81871b29 0xb2402580a91266 0x840118a491386) (w 0x1d6c24580070006 0x26a2011c71b131a 0x240c4a880530746 0x212449182c913b6))) (q (q (w 0x416c5248dd1124e 0x1d6c001851d0e36 0x122c011801f144a 0x270c765822f000e) (w 0x3841cd40238042 0xc524871b0046 0x8e01089c3000e 0xd662185bb00f1)) (q (w 0xd400f80731449 0x7e24580070046 0x2e01d800f0015 0x7cc58682b51295) (w 0x339c00f800b144a 0x22cc01a80a70552 0x19143a28ecb0096 0x270c011810d0f5a)))) (q (q (q (w 0xc524848b0042 0x74200fc0070a3a 0x30043b189c305be 0x122c00380030592) (w 0x40aa010cecb0eb6 0x12c403809900da 0x841a982ef1386 0x3b2c028848b054a)) (q (w 0x34ac44184228043 0x19544e18d03045e 0x28942b8800905de 0x276c4f4886519ae) (w 0x397c43988631492 0xc1648ecb124e 0x8e3ad848b000e 0x1a040048a5d033d))) (q (q (w 0x270c5718a8901ce 0x2924245803b05de 0xa2402880070006 0xd64b88ecb12a2) (w 0x203404c806d1005 0x22645df88af142a 0x26a401a8a2506a6 0x249c01187b10042)) (q (w 0x1d6c00380031492 0x27bc008848b2176 0x25441448051003e 0x270a008c9711d96) (w 0x370451282ef1072 0x14400888ab1092 0x122c4a890bb12e2 0x281a008cecb003e)))))) (q (q (q (q (q (w 0x28545ba87b107ca 0x28fc3b18e631fc2 0x22ac0078b43124e 0x32242498009114e) (w 0x27bc4a890bb00a2 0x2c51284790abe 0xb2452485c70022 0x1d6c24580070006)) (q (w 0x722008cecb003e 0x44344e182df0666 0xc1648c010ec6 0x440038ecb0eb6) (w 0x122c0058a250abe 0x6fc184807e8043 0x13142638f071cce 0x1dd450a859b0746))) (q (q (w 0x844908adb1782 0x240078a3f156e 0xc1648a490d02 0x2894290801f0eb6) (w 0xe94521848b0016 0x34e2010c011000e 0x94c04d804d05f2 0x17c44208605151e)) (q (w 0x18343f68e891352 0xee40fd83a30c0e 0x2d4436d86dd142a 0x2adc31282e71782) (w 0x2154455855f08f2 0x24a456f892711d6 0x8e77a892115b6 0x26a41e5817913b5)))) (q (q (q (w 0x1cec3208d931482 0x840118a3f001e 0xc1648a4913de 0x1484765801f0eb6) (w 0x122c0058a2502fa 0x4400383a51486 0x2ed40eb81148017 0x3443d8812b057a)) (q (w 0x148476580030152 0x7c005801b000e 0x1c008821f0022 0x1c10f8010801f) (w 0xd9c37c8ef28043 0xaf40598bb50212 0x1eb429083cb0256 0xd60908f148047))) (q (q (w 0xec51280bb0556 0x8c29080031492 0x44005801b001e 0xee2458007003e) (w 0x13630c83510c2d 0x3bd44e182ef1449 0x2449989230096 0x292435386c3029a)) (q (w 0x8c765875b0592 0x122c00f800b0036 0xec31c87450556 0x4400787ad0a42) (w 0x13400380030042 0xec31c87450556 0x2c00787ad0042 0x7c00380110a42))))) (q (q (q (q (w 0x109a001ca030e36 0x1c640014007864a 0x61411980bc8007 0x2044242853b006e) (w 0x2b9c179820d0fe2 0x219449088770e8e 0x15c0a481968017 0x2f412282430a7a)) (q (w 0xbcc00580010462 0x21dc493884915ce 0x219449588d91242 0x1d1c10687fb1022) (w 0xd7c37a83628003 0x4611190d8801f 0x7e23681331c69 0x14e2010c2b91989))) (q (q (w 0x17aa011c3f90aba 0x11b428885bd0246 0xd8c3d98226806f 0x4ac14e82ff0662) (w 0x7e407e8b3a8077 0x11ac025c7b321be 0x1968078822809b 0x1d7c3b186630835)) (q (w 0x249c49a8c530ba6 0x2a039c74711aa 0x14e45fd80d5088e 0x92c38982310a76) (w 0x1f4c17981eb070e 0x2b2005c751170e 0x4246304075a16e 0x1ee361870080f3)))) (q (q (q (w 0x17a03fc0091525 0x88c6c040999892 0x146408f81d48137 0x88c15683608143) (w 0xd840948032814f 0xce3d58ae5118a 0x2a63d98cb10365 0x4a41b2810b0bd1)) (q (w 0x1a6458a8ae50b22 0x2ee37386e90f66 0xbcc213822d02fd 0x32e2e28eec817b) (w 0x1de2067c2330f8d 0x44c56d80010696 0x2fec5fa89210d7a 0x63a582f3170e))) (q (q (w 0xe38b8003148d 0x1d844c582f313b1 0x5047c040d198fa 0x35e07b831a81ab) (w 0xd2070c3390209 0x5415380e98a3e 0x4c7f58a4681d7 0x28943a58a4681e3)) (q (w 0x9433b40f181e2 0xf45c140f38cf2 0x1a1c32e88c318a6 0x230468c853b0a72) (w 0x11fc68388b3116a 0x287467d813b1472 0xc0098a2514aa 0x4b403680f10e5a))))))) (q (q (q (q (q (q (w 0xcfc06a8e8f04da 0x3de0808bb2807b 0x1c0207dc0031489 0x1cb2082ca97202a) (w 0x9b407d810d9232 0x1f419f8265054e 0xf741ef81ac8223 0x1e603c84ab08e2)) (q (w 0x2ecc0bb811103cd 0x160a088c33f04d6 0x9b4135811102da 0x446001833f04ca) (w 0x44e5188c7d148d 0x9b408ac9950e55 0x9ac07d817104ca 0x45e0018111067e))) (q (q (w 0x1b1c0ff85c50c1d 0x44407d811700fa 0x44619f826504da 0x20404689010079) (w 0x1f419f8a4701ee 0x10a01ec0030222 0x26540db4043813e 0x3a3c136803d0536)) (q (w 0xcfc08880f701aa 0x2df408a409f8006 0x20416241158006 0x133c03c40818006) (w 0x333406b87bd0e5a 0x9b408481af0ca6 0xc747833f0086 0x70c01e8cd30102)))) (q (q (q (w 0x3e0c06a8e8f027e 0x1c8c19f811101ee 0x45400180fb013e 0x3a3c136803d01f6) (w 0xcfc08880f701aa 0x298467d8538807b 0x287423f813b01e2 0x10e0018013144a)) (q (w 0x3d144d881a313c5 0x345c39540798006 0x27e324849a8103 0x276c3cf86c516c5) (w 0x1b146c48ab881ab 0x1c842ee40d78f22 0x346078875f01a2 0x285207bc0d7148d))) (q (q (w 0x9b4132806d1a0e 0x34449388b50e5a 0x7fc19f859b01ee 0xd1c3628013144a) (w 0x29a434080d701aa 0x3542c280fb034a 0x34607d81a514d2 0x34606886c51569)) (q (w 0x3de72c8c7d1381 0x354518849f1489 0x1332088c003034a 0x1e046d6867f1dfe) (w 0x30ec00984551d1a 0x17146a84115810a 0x161408a80030e46 0xefc0da8914822b))))) (q (q (q (q (w 0x345c4c6816b208a 0x1cac51f86210026 0xd1c390906b1552 0x3dc49389c30006) (w 0x247c0098a25148e 0x36b41a1826a81ef 0x2142648eff0cfe 0x4c08a84cf01ee)) (q (w 0x3543628111148a 0x1a4434080d7034a 0x3de00180d10d26 0x28c44c6823b21d5) (w 0xa1c51f89c31a22 0x29a4523872d142a 0x35406880f7148a 0xc00981a501ae))) (q (q (w 0xa5c6d68ac281ef 0x3dc6d186f3178a 0x346009869301a2 0x1ca47db872105a5) (w 0xa5c3108a45068e 0x69406a8b5f1b6e 0x9843c640f78006 0x2c1c41941118b8a)) (q (w 0x29844e58cfb0086 0x262a08ac0030026 0x416c56b89c103e2 0x45e4918013144a) (w 0x44453887290229 0x33b4310863d02ea 0x5040148eff1ade 0x35400980f71b5a)))) (q (q (q (w 0x1b1433c80d7034a 0xc06880c107e6 0x44664f861681ef 0x34436280c120f2) (w 0x14a208ac1a514d2 0x66c39081e316ca 0x41408480ff033a 0x1e345d58ccd084a)) (q (w 0xd041bb8eff193a 0x2d7c31d8ced0756 0xd1c06b81a50026 0x1b1474180c101aa) (w 0x3fe00180d101ee 0x2c1c3b14105822a 0x4145308cfb0086 0x187c0ba8b2705be))) (q (q (w 0x3fc0888c9f0c7a 0x35c0d280f10026 0x3a0c07980c107e6 0xc06886c501ee) (w 0x10e36280f7156a 0x1b142e28bef0f19 0x1b1406886768183 0xa42128d2681e7)) (q (w 0xd1c00980f31dfe 0x1b1406080d101aa 0x3041eb86508183 0x1b142e2878d020e) (w 0x1602060c0030086 0x17140ff40d194ee 0x1e3c04040f38d8a 0x28fc4c68951050e)))))) (q (q (q (q (q (w 0xb4a040ca31178e 0x3de00190610f1e 0x345c5e3878f12a1 0x28c451f8a0317ce) (w 0x247a040c0810e42 0x3ec04085850e42 0x69406a80430182 0x1b408788ba81ff)) (q (w 0x2b045d281610092 0x270c82289a91816 0x416c3958ec91a2e 0xc1a3906b01e2) (w 0x2e3400a8942820b 0x130c4f88ba5136e 0x4144e289ab131e 0x2124267891f09e2))) (q (q (w 0x214c43889270e5a 0x416c08b855915ae 0x28c40788013144a 0x291c001834720d6) (w 0x69406a808101fe 0x3ec060804301ae 0x13c40c889f08103 0x1cb4519898f0986)) (q (w 0x3ec04080f320d6 0x69406a83470086 0x64460540438006 0x41ac39580431a2e) (w 0x3ec0d280d5068e 0x3fc001808101e6 0x20660f872c8087 0x1c8452280c194d2)))) (q (q (q (w 0xc02181a501aa 0x105c1b68d5c81e7 0x1fe45dc85391122 0x248402a88ab10ee) (w 0x1cb41a68763124e 0x4dc46985d50ba6 0x28c46888b5b178e 0x291c0018a671406)) (q (w 0x17740788a250da6 0x29143b888510026 0x35c06a804301e6 0x4e0018655034a) (w 0x10e0d682b90031 0x282a02ac00314d5 0xc29540d58006 0x3ce001872281af))) (q (q (w 0x1ed207fc0030f71 0xc52d41058006 0x45e00189b0822b 0x14a208ec0030585) (w 0xc4f1412d8006 0x4ce00185248263 0x3e6209ac0032119 0xc66341398006)) (q (w 0x4f6001891c8277 0x418209fc00312f1 0xc62041498006 0x5860018192829b) (w 0x2c7a0b1c0031325 0xc296416b8006 0xe001899482eb 0x63a0bcc2d31225))))) (q (q (q (q (w 0x28920bdc1711afe 0x153c512417f8aa6 0x54321817a830b 0x3a600a80e882f7) (w 0x3ea06aca7301a9 0x3fec07d41879232 0x11e02381308313 0xb208ac9570229)) (q (w 0x10408b402d83be 0x45e0a780fa8083 0x25ba098c2ad0f15 0x1eac06c418b8a22) (w 0x63614c902a81b3 0x46a093c4ff024d 0x1464031411b8f3e 0x1a6321806880c7))) (q (q (w 0x1120c7c7ab0621 0x18bc0ac4045853a 0x8e23c802282b3 0x24c207bc0f710fd) (w 0x1d6c4a741938ab2 0x24609c8090832b 0x59209cc74b19d5 0xd6402c41658e9e)) (q (w 0x37615980dc80b3 0x65e3ad80f1170d 0x28920cdc4071449 0x15e4512419d8812) (w 0x6862bd8a24833f 0x28920d1c57d1449 0x16cc51241a58afe 0x6a62db8a24834f)))) (q (q (q (w 0x28920d6c5c11449 0x33451241af8b0e 0x3160628a24819b 0x28920dac5891449) (w 0x153451241b78fe6 0x6fe2a58a248377 0x102a0e0c5511449 0x1d5401141c38a5e)) (q (w 0x56e0ad80fa8047 0x297a01fc753007d 0x1e4c1e4417382e6 0x25dc31a89f4838f) (w 0x1ea484941c992ce 0x133c6a7887e8397 0x6be0d7802a83a3 0x6ba045c08b114d))) (q (q (w 0x10c0d541af836a 0xde420640438446 0x7e423587408357 0x133c75790ba836b) (w 0x2a440f6870683ab 0xc143b78c4f0442 0x6a40dd41d78f56 0x69401541db819a)) (q (w 0x2bb40d141a18342 0x68c0df41a58aaa 0x2e4045849083bb 0x313c2f6408b8ac2) (w 0x4242f340b98f56 0x42c05441e18166 0x78e1898b15112a 0x820f3c50912b1)))))))) (q (q (q (q (q (q (q (w 0x7d486c40218626 0x143466541eb843a 0x10c405c41ed8106 0x1a743d581eb0d42) (w 0x1db40f040b98256 0x31c20f0c12b0f56 0x820f5c0150c92 0x861118b150f52)) (q (w 0x7c63ba89d10ba5 0xac051805902a9 0xae08481070316 0x43643b7821d189d) (w 0x79c86b40598f56 0x8e2051c5090b76 0x119c57241098a12 0x1eac02c88951aaa))) (q (q (w 0x4ac0158b7680b3 0xae0318643002a 0x2862031c11f03d9 0xccc5ca415583c6) (w 0x78e52b86768317 0x79e2af8ecd1131 0x33c456380270385 0x3c5c7404027801a)) (q (w 0xa4c4a8416d82da 0x380450941c393b6 0x168451041ed95f6 0x3c944d341f38b3a) (w 0x168450941f593b2 0x1520fbce270eea 0x1cb20fdc0030e7e 0xa9c0b9414f829e)))) (q (q (q (w 0xa9c0bd41738006 0x66c06681c082f7 0x33e11880ce83ff 0x3fc2101c8530701) (w 0x2fb44f7420782c6 0x82e38e8a431406 0x3ea0eec1a703b9 0x266c4d4420b8416)) (q (w 0x836149827b12a2 0x244a10bc0cd0375 0x5ec4d442198192 0x154001827b12a2) (w 0x28547988bcd181a 0x82c4ed871d1406 0x2c8c02a421b81f6 0x107c02a421d8c42))) (q (q (w 0x82c395821f8a0a 0x69c262420b8436 0x82c106821a844f 0x612105c0fb13b6) (w 0x29fc4a9420d881a 0x1cb406a84ef022a 0x3e40dd40d58e56 0x1c7438f8258822b)) (q (w 0x107c11c90ba8437 0x1c740c4872d099e 0x3f8a114c71f0436 0x69c0ee81bb211e) (w 0x254a0eec7a70346 0x1ddc2fe89f10ed2 0x1b412d8855126a 0x8b402984c71186))))) (q (q (q (q (w 0x2f3423c898d099e 0x280c395872d1b1a 0x1c7c0c4871d064a 0x26a42dd81dd0ea2) (w 0x276c105821b0452 0x1cba0eec0fb1492 0x1584703420b9e76 0x1c54713421b88f2)) (q (w 0x266c4a8422b942a 0x20426a84ef142a 0x77438e871f1406 0x1c7c04041dd93b6) (w 0x77407d408193b6 0x26a404a895083bb 0x7760ee8a30845b 0x35dc38f8a9f1ac9))) (q (q (w 0x27720eec0fb03ba 0x8c64ec89d5111a 0x1ca211acfe91aed 0xd0c0e341fb83f6) (w 0x8de6a9872e838f 0x2a7c11cc0550e5d 0x27e236809e8477 0x1cbc79d84a10a3e)) (q (w 0x3b2482388c30406 0x1c74428823b00fa 0x7744c68a9f0ee2 0x80e1148fa90e3e) (w 0x3f43978af50941 0x16e47a38da90d96 0x77454f87930406 0x8e207ec2290e3e)))) (q (q (q (w 0x77454f80fd0026 0x441a07ec2290e3e 0x3f426782690b72 0x71c0ee87930e3a) (w 0x20207ec0fb03ba 0x35da040c0fd046a 0x20407d40fd8cda 0xb5c06186948103)) (q (w 0x20418283330ede 0x71e38f8c4c8187 0x20b20eec4791965 0x1cb4136898d0a8a) (w 0x162101c1c70e3e 0x80c78940b98172 0x87e10f81628407 0xfec332885d05a1))) (q (q (w 0x17dc41e87c51a46 0x120410d8d690046 0x2c6443088c11a3e 0x8a611785ab15ba) (w 0x20401c80b90269 0x9044f740b9899e 0x78211cc951046b 0x4d400a80590572)) (q (w 0x20438e84cf0072 0xc2c62780c283c3 0x30e04087ab0666 0x6240f0821f0e55) (w 0x41020f0c2030e3e 0x7860f080030e3e 0x409c4e184d52001 0xce19b80328477)))))) (q (q (q (q (q (w 0x1eac2f6823d88ce 0x25c2122c0810542 0xa8411e424788ca 0x163c019423d8102) (w 0xa843d5823d0bc6 0x42ea019c5bb0102 0x2e42dd80330fce 0x8ea019c203099e)) (q (w 0x4d4151871f093a 0x2e610180810f56 0x270c27780e7127d 0x1c740a640e7a04e) (w 0x91c06a423b8406 0x784019823b0e3e 0xcdc0b340d58e3a 0xcc06a812b0546))) (q (q (w 0x78404087ab0e3a 0x133c06f81348067 0x1643b6824481ab 0x354095899b0072) (w 0x166040871d099e 0x2e44cd80c301cd 0xcc38f871d00b2 0xce52481e10406)) (q (w 0xcc38e81491899 0x6b410b40598e3e 0x30e01980fc8173 0x20402f871d02f1) (w 0x30a02cc03300b2 0x280a02cc0590312 0x1c744a8898d013a 0x30e04a8f9c813b)))) (q (q (q (w 0x28fc70e80030e51 0x3566f78a6914f6 0x58c00a81730155 0xa8c0b880c30c42) (w 0x31c5348a7a8157 0x270c23d80ab147e 0xcc040809d01aa 0xcc45b5403380b2)) (q (w 0x1c7c01940598102 0x1d440fb40339486 0x17e471d860e813b 0x2ae0c480330102) (w 0x2043ca82a101c1 0x3ba055c0330156 0x2042fc8e3b14d2 0xcc4c680ab105a))) (q (q (w 0x280c5e889508067 0xca061cc490157 0xc62019c0fb0e3e 0x2043d486c30d1e) (w 0x10e0a28042818f 0xa8404a801916fd 0x2a40628b148033 0x20409181a30376)) (q (w 0x2f840ae8042818b 0x22bc54c884f1d2e 0x2e72021c63d114e 0x1f8474b82e50372) (w 0x1bc30c87c102ba 0xf0c05482150176 0x125410d81a50706 0x36431e83290086))))) (q (q (q (q (w 0x14423c87510102 0x2041828b7a80df 0x17dc037872e81ab 0x2ec30c815d0bbe) (w 0x12540d2837f0152 0x3544e183290086 0x3a244c689ef00a2 0x11e44d48a4112a2)) (q (w 0x75408480c50ea2 0x31c3d485bb0246 0x18f406c80190312 0x3ec04080330446) (w 0x280c0408e3b1492 0x62433640438e3a 0x204111863d0032 0x280c02180fb0066))) (q (q (w 0x2d9c6be81748033 0x641208b3115ca 0x18f404082230f52 0x6638e80430066) (w 0x10e091833706cd 0x25444c68b9913dd 0x20407d80d9147e 0x202037c0190066)) (q (w 0x6040d940a98196 0x8415c8509031e 0xcc03780810256 0x1284055898c8043) (w 0x2da2037c0191abe 0x1a3c71b8b671afa 0x19243d48b3115ca 0xac2055c0810446)))) (q (q (q (w 0x263451889511d12 0x2bea063c7511f52 0x28c42d085571642 0xda45ae810f063a) (w 0x88c3d480c70542 0x6401080330102 0x2b9401081491406 0x88c32487a91662)) (q (w 0xcc03780ab0102 0x19243d48146818f 0x452070c0810446 0x39e1508369035a) (w 0x6bc0738c0b01f5 0x1ea45988ae5018e 0x1a6c04082230c92 0x8403780ab01c2))) (q (q (w 0x292401980a90032 0x2ec2037c0330152 0x18c07d82d30032 0x1c74010808100de) (w 0xca45b840198e3e 0x4ac0aa80108043 0xcdc60c83668023 0x20415082230f52)) (q (w 0x29a40e380638066 0x32da037c0fb0032 0x20418280d50666 0x2043d480108153) (w 0x2ae0d480c48023 0x2542062c03300de 0x6244e189a90042 0x18c00881611d92))))))) (q (q (q (q (q (q (w 0x20403780d90032 0x3142d5847f0066 0x4638f8019142a 0x20411187a90151) (w 0x2922008c0330022 0x1bc00880198bf2 0x20b460640118102 0x11ec4c089bd1376)) (q (w 0x5dc4fc40218022 0x31d401280ed11ea 0xcc443680590396 0x4c3478021060a) (w 0x20401980110e3a 0x447e3402181f6 0x2bfc79d80c280c7 0x18c19c871d131a))) (q (q (w 0x20401987a90022 0x8840e6406381f6 0x3e413583650282 0xcc443680590202) (w 0x1ea40108063060a 0x3502010c0810066 0x1be0a481d10216 0x3b447a81771eb9)) (q (w 0x1640e58c75004a 0x18c182833110da 0xcc00880810d1e 0x32047ae40258042) (w 0x3e41b28221039a 0xc14198886d00b2 0x1ea4010802500c6 0x313438f80810066)))) (q (q (q (w 0x3ec38e8a311bc2 0x52402f82d28043 0x8638f8020804b 0x75c655810118b1) (w 0x280c5e886211e76 0xcc44368059131a 0x25444d480110102 0x8c2fa80da80b3)) (q (w 0x22bc43b8757109e 0xdf424a808b114e 0x341c1cb80711722 0x16ac11488b31936) (w 0x2f446a98d0b142a 0x13bc028822f0416 0x263450189c308f2 0x4412380170ea2))) (q (q (w 0x29044a8802100b2 0x27ba011c01112e2 0xa8c0c7806b1736 0x26344d48a03105a) (w 0x204011812b0022 0x8e00889710042 0x7c62780bb0fc5 0x1eac035846d0c76)) (q (w 0x285200fc0810256 0x354c2368097009e 0x5c4a88bd10c42 0x20401087ab0022) (w 0x7e28f801e802f 0x7c6a98e3d13dd 0xca43158a3f002e 0x32ea00bc0210022))))) (q (q (q (q (w 0x1eac008811d0666 0x84040830504a2 0x82c00f8236809f 0x13c0848a1509aa) (w 0x290450180171386 0x6240108011131a 0x444b8802304a2 0x8400c8080802f)) (q (w 0x20b46564017802e 0x5c05540198022 0x3cea00bc0fb0042 0x357c0088621017e) (w 0x42486d8a148023 0x26345018bd112a2 0x5c0088d5f0032 0xcc04080210f56))) (q (q (w 0x3c4008c71f0e3a 0x660088a46802f 0x291a00fc01101e5 0x4400b89db00fe) (w 0x8e0d384c68043 0x1b0c31e8c130145 0x7bc5bc85e28067 0x11b438286fd0b7a)) (q (w 0x1b1c009863b0a3e 0x16ec847404f8f3a 0x8bc01e89c280a3 0x166008898d1d12) (w 0x6f411182b903d5 0x1e7c1118c4480c7 0x35d2035c63d0d8e 0x1f8c78440718a22)))) (q (q (q (w 0x1ecc31d807108da 0x1aec1938cd480ff 0xc403b408182ca 0x1b044904031897a) (w 0x11fc211815f0aca 0x89203bc0170b56 0x65a045c07b03a6 0x1dc21084151af6)) (q (w 0x1fc23689db0116 0x285423f85ab0c1e 0x1cac3108d53110e 0x7c34080090caa) (w 0x5c5218a470bf6 0x2b2c50a40778022 0x2b6c3538e2716ce 0x30ac110892118d2))) (q (q (w 0x1fc2aa8f09090e 0x4452387b300e2 0x1cb46d98a6880ff 0x1fc51884730d4e) (w 0x291c39586211aa6 0xc203fc0111486 0x2042258a41004e 0x1f143f08aa31002)) (q (w 0x2b9c5a4847f148e 0x5c71386a70b56 0x34c1aa40278022 0x1594005853b0306) (w 0x380437b8d03004e 0x276c523847f0b56 0x2e00880170e56 0x15a013cd0b1429)))))) (q (q (q (q (q (w 0xd5411981191e3a 0x52c1088d3b0496 0xfe4360401d803a 0x7400585630272) (w 0x9c23f85ab0dee 0x122c2e3846d18d6 0x1cb42678a430bf6 0x1f6443b88b51092)) (q (w 0x18844908adb125a 0x276c66b89270e56 0x61a005c011148e 0x354c0058a690482) (w 0x1fc7f0872d0e56 0x291c524897100ee 0x2e008898d003e 0x1a0400486c3103d))) (q (q (w 0x2eac237401d8c7a 0x9e340800900f6 0x304c2dd8eeb098d 0xc631e89590d86) (w 0xae00f82b90055 0x1a402bcf2112a1 0x1a455d89ee80d3 0x28640858eae80d3)) (q (w 0x27bc39684f712a2 0x1a450a84fd1a16 0x11f44f74069803e 0x28c430780779a8e) (w 0x2c521801f00d2 0x40d401681e480d3 0x26a474483251b4e 0x18dc47980eb1042)))) (q (q (q (w 0x291c0be85fb076e 0x1cb408b82010022 0x285423f85ab0e56 0x445238fe113b6) (w 0x13dc029822c805b 0x27bc010872d1246 0xb427e8d0b0062 0x5c4ed8a43003e)) (q (w 0x2f1c2788238805b 0xb4518860f16b6 0x2c524806913b6 0x1c4109400b931a) (w 0x183a016c971033e 0x1cac6a980539a8e 0x7c0058a43005a 0x404235820c805b))) (q (q (w 0xc44ac80230bc6 0x58a018c1a709fa 0xae395814f0056 0x1c44f78abb1429) (w 0x1ecc018801f033e 0x183c018c01f033e 0xc451880771486 0x2c00f802d1486)) (q (w 0xc619280bc805b 0x6a40cf81150bc9 0x76a034c51108da 0x7a03dc01f033e) (w 0x20c011406980d2 0x13dc50a89510047 0x27bc39684cf09be 0x1dc05a406980d2))))) (q (q (q (q (w 0xb452180691462 0x2e005898d003e 0x2c016c13d0e55 0x1b4c20f802a80d3) (w 0x7c00580690a22 0x21243ec80bc80ef 0x42d452983251276 0x16ac0a7817b1352)) (q (w 0x1b4c4c685fb142a 0x107c00b89db0016 0x1444034801900ee 0x58c3954077803e) (w 0x1de00586d300ee 0x28c40ac805313dd 0x2c00f807700a7 0x340c7ab8f0680ef))) (q (q (w 0x67c36a877703b6 0xc44d4407f802e 0xac0bd884913b6 0x3a1c4388117124e) (w 0x26342fd80050e5a 0x87c09f80690032 0xc600586d30e56 0x14018893300fd)) (q (w 0x7c395807b1386 0x6403b800b131a 0x2c00f805300d2 0x16e4611400b9492) (w 0x13e02781170063 0x28544a885b91d5d 0x13c4f784df09ee 0x82027c72d099e)))) (q (q (q (w 0xba029c9230bf2 0x5a420e882b07f6 0x1b412e820f025e 0x17ec35381211176) (w 0x2b2017c17d12ca 0xbc6098b930756 0x229447c82430bee 0x249c49480491092)) (q (w 0x3f8401089a91a72 0xac23f801502f6 0x133c0188a15029e 0x1cac3968621027e) (w 0x290c016805310a6 0x1640048a41009e 0x2c4c68965003e 0xae0088017148e))) (q (q (w 0xb6009802d1485 0x185c00a83ab00e9 0x87426781171826 0x1cac3968621027e) (w 0x4c3648a43005a 0x2e005801f0056 0x29a40c384f10469 0x2e0058a310e5a)) (q (w 0x6f2015c4fd01bd 0xb63d980510b1a 0x226a017c4fd044d 0x345c08682230142) (w 0x7c39586211e76 0x2e2018c00b147e 0x140cb89c30aaa 0x160088a471246))))))))) (q (q (q (q (q (q (q (w 0x26a485a83250b91 0x24cc39681870f1e 0x5c4ed8a31148e 0x345c002804f8022) (w 0x292451f872b1e76 0x2c4c680c113b6 0x291c0188fe113b6 0x13c68b40058022)) (q (w 0x1cac53489231e76 0x15640c9800110ca 0x276c7f080050b42 0x7c2458a310062) (w 0x29240058a3f131a 0x12aa000c011148e 0x4a459c83b300ce 0x69c2f3851510d2))) (q (q (w 0x67c3d984fd005e 0x345c0318056800b 0x1450a872b1e76 0x40058a3f003e) (w 0x3cec0168d16800b 0x2c51f801f0e56 0x33c461402d8002 0x158c3f283fd0a66)) (q (w 0x57c0a18a870cce 0x5c00489230fde 0x7640f48ff8805f 0xc742cd8fc510d2) (w 0xbc4998e0b18ee 0x345c0de846d024e 0x290439586211e76 0x7c01687151f52)))) (q (q (q (w 0x29240058a3f131a 0x1400087b3148e 0x1634038402d8022 0x1cac79d8d17037a) (w 0x40058a3f003e 0x8ac01789328063 0xc438a8fa91482 0x26340058005005a)) (q (w 0x160088a471492 0x2fac07181df0845 0x108401589a902b6 0x248c58c819719ae) (w 0x2924369898d148e 0x7c00289db0002 0x1dda016c0110caa 0x26a419280070c02))) (q (q (w 0xb4499872b0056 0x29240058a3f131a 0x291c00289db0002 0x1e0088017003e) (w 0xff429b80cf1145 0x31dc22287f10fee 0x23e456d86670d7e 0x2401089291242)) (q (w 0x1c38a8fa91482 0x2c51f898d095a 0x276c00085c71492 0x4400b8a47000a) (w 0x133c04f8116800f 0x1cac0e2872d1a2e 0x14000800b147e 0x160658001800e))))) (q (q (q (q (w 0x27ba003c0110225 0x1c3cf8157006e 0x285423f88a5124e 0x259452380130012) (w 0x345a010c0170022 0x1c0108f3b0236 0x285423f88a5124e 0x259451f801f000a)) (q (w 0x240058fa900b2 0x5c52380010026 0x6440c340058022 0x249c452847f142a) (w 0x291c00489db1526 0x4c02c8fa9131a 0x1e00b801112ca 0x1b44e18ba51351))) (q (q (w 0x1e74579807d1ed2 0x11fc68b8a15000e 0x249c42a88a50e56 0x144ed8a930e5a) (w 0x4c02c8fa90012 0x291c00f800112ca 0x5c0058a3f131a 0x29fc52140018022)) (q (w 0x60058a3f0002 0x1d7a002c0170ec1 0x443514007802e 0x7e00885988017) (w 0x26ca010c01112b5 0x4407f402b8022 0xbe0088104805b 0x1b7a018c0170ee9)))) (q (q (q (w 0x445d340378022 0x14600883e0809f 0xf2029c0170285 0x5c0f8403d8022) (w 0x4400b81e680af 0x600080fa8023 0x277a00bc33105a9 0x9040a440598462)) (q (w 0x17aa031c87f05a6 0x1ecc23685bb0a0a 0xadc01840678246 0x1a619e8e188063) (w 0x2b4c7138a951379 0x2a7c624818880e3 0xa344a840758002 0x3ec4c680750002))) (q (q (w 0x1d60d387e68003 0x31f4003855f1401 0x267c27589a0800f 0x1ee11f800080ef) (w 0x1cb203fc7210001 0x2062c0807f01ee 0x1cb2045c50501bd 0x280c4cd895109de)) (q (w 0x2542040c08100fe 0x1cac27784a100be 0x1fc50180010e5a 0x10644ed40978102) (w 0x2f3406e8950813f 0x28c40008a030e5a 0x1cac79d84a1013e 0x1fc04b89db1406)))))) (q (q (q (q (q (w 0x1fc32740818102 0x2ca040c081142a 0x409582af0a12 0x27e19d8a18812f) (w 0x812050c0630e59 0x435400040a38d8e 0x48c0d4816a8153 0xa6c52f40ab8f66)) (q (w 0x2b2059c00102e2 0x28f476a83ab21da 0x18ec28f82b3002a 0x3e3402940ad8002) (w 0x133c22c814c816b 0x1fc04083ad0e5a 0x78a040c07f0ed6 0x1fc50140b98d86))) (q (q (w 0x18c01190ba8177 0x20407a4023899e 0x17e4035406380fe 0x1be03f806e80d7) (w 0x1bc000807f0049 0x4046818c80df 0x2f602f8bb08103 0x376c000806f0102)) (q (w 0x2ec2037c08100c6 0x2060008a6900b6 0x17642ed85a520cd 0x3b640bf40bf821e) (w 0x632060c01f01da 0x406081c10202 0x5b4043818c8183 0x1fc060819d0002)))) (q (q (q (w 0x4042cd80e4810f 0x30600081c1037e 0x2c0bf859b00ad 0x1554028801f01da) (w 0x14603f82230182 0x114419b80bf06bd 0x1440d583170112 0x24844958adb11b2)) (q (w 0x29a40fc8087016a 0x1fc4e1812d0446 0x1bc040806304da 0x3c0a028c0010c92) (w 0xa6014869102da 0x30b41e885690521 0x22ac45a8adb11b2 0x2d449389211256))) (q (q (w 0x66c01440578b4a 0x19240288a1500ae 0x18c136807f025a 0x29a45d8806f0102) (w 0xa65188a4900de 0x1bc028ca690c21 0xa544b840298052 0x3704501405792a2)) (q (w 0x22ac45a8e090126 0x1fc0398a1512a2 0x18c51881f30ab2 0xa40408a69068e) (w 0x144524807b00de 0x376c031402980de 0x453480bc80e7 0xa6014806f00e6))))) (q (q (q (q (w 0x9b411187b30085 0x26a021c02900c6 0x28640858001036a 0x2684140894880df) (w 0x19c7b08bb080e7 0x10c037807f00e6 0x19e014806304da 0x266c04590bb0c21)) (q (w 0x1ce033802900fe 0x1424095801b07a9 0x19c0398cf500be 0x4014806304da) (w 0x19e2508ff08053 0x4014805b0e42 0x12e02580008053 0x18c02180291bb5))) (q (q (w 0x10e13f80628053 0x18a014c0190052 0x17fc04840738386 0x285c1a489dc80f7) (w 0x13c03d8a33140a 0x248445a8adb1492 0x13e39490f5124e 0x1ca4250878f0385)) (q (w 0xa403f80f700c6 0x29a403f804e8103 0x13e00c80290102 0x42c042856d1c19) (w 0x1941878455001a 0x13c028800100c6 0x266c0e1400d8052 0x13e0318029001a)))) (q (q (q (w 0x1fc006804500cd 0xa40398001009e 0x345de8062801b 0x18a4031400d8052) (w 0x14606e8000809f 0x14486e827b00ed 0x11a032c07914ee 0x13a020c04104f6)) (q (w 0x3fc2006c029001a 0x151413f40299aa6 0x11e031826d001a 0xb7c490885f18bd) (w 0x40c0db8b95000e 0x48769017016e 0x11cc0188a00809f 0x1334353859b035a))) (q (q (w 0x9c02783af14f2 0x4111805b0c7a 0x40b78150804f 0xc401380188063) (w 0x2924041806304da 0x18c136806f00fe 0x82013c00d008e 0x376a010c02b0502)) (q (w 0x9e0318047004e 0x354c03f80250e51 0x11c0138cf500be 0xf52015c00100c6) (w 0x6c015812b0a12 0x9b40138cf500be 0x9e000804700c6 0x17c03180471bb5))))))) (q (q (q (q (q (q (w 0x1c2015c001008e 0x41c057404f969e 0x32bc0308125039e 0x18600082230172) (w 0x2922033c2231609 0x61400889fd14de 0xe5c18e810b0206 0x29430b800f0222)) (q (w 0x4c400f8bbb0092 0x7e403380370016 0x1840048a690c7a 0x18c136807f0266) (w 0x34013802b0032 0x3b8c057400b8002 0x242007c00121da 0xe5c05a8927116a))) (q (q (w 0x3c008c01906f6 0x1fc0998061023e 0x18c1368031004e 0x1c04216802b14ae) (w 0x2c111800d0c7a 0x93c0cc8618801f 0x405780b106ba 0x37ec67089a2803f)) (q (w 0x28c44e188b515b6 0x70400389271242 0x7c03681010362 0x2424534803121da) (w 0x10dc21582230c7a 0x640048a49001e 0x11c013813300c2 0xac03f806304da)))) (q (q (q (w 0x44000800b001a 0x184007842b065e 0x18c13680270266 0x2c006802b00fe) (w 0x2e7c68b50800f 0x248456d803f1385 0xc745ca82df032a 0x292400386a70016)) (q (w 0x1fc09980610012 0x64111806304da 0x11c013800d0056 0x1e03180471bb6) (w 0x11ac5d6810b0275 0x1c8450c809b03f2 0x1ecc111863d00b6 0x13c055400b8002))) (q (q (w 0x7e421b86a7000a 0x6f44f6807f05be 0x16000801d0152 0x10dc09180d70301) (w 0x134383804b0e42 0x2c4ae8021000a 0x18f411180070f66 0x11c006806304da)) (q (w 0xa2002c001004e 0x1467a805f0e42 0x4013804700c6 0x1603180470c52) (w 0x146a003c59b1d5d 0x4002805b00ba 0x1402a8f2e8017 0x2f3a005cf570016))))) (q (q (q (q (w 0x2c02f807f004a 0x1fc0bc400b8002 0x81a005c0050016 0x402d899b0e42) (w 0x280c2778f12801b 0x14006895100fe 0x16c10c400b8016 0x140318ddb1406)) (q (w 0x2e000807f0016 0x2a006c005040d 0x32405d400b9eae 0x1ca4000805b001f) (w 0x14008c05b02c6 0x18c0058ddb0002 0x760018f9c8017 0x1450180990431))) (q (q (w 0x18c02b800100fe 0x145f2400b8016 0x1354789401f80fe 0x280c00f899b142a) (w 0x3200fc07f000a 0x7c04a817b00fe 0x2c314800b000a 0x18c00581c300c6)) (q (w 0x16031800b177a 0x2cba005c9971e25 0x360008005011a 0x4d40028f410015) (w 0x4624807f001a 0x1ac04f82ea8017 0x402d807f000a 0x142fc8178801b)))) (q (q (q (w 0x402d800d00fe 0x2e031800b1bb6 0x2140518a690c22 0x7ec0008005165e) (w 0x14597808514d2 0x354c858400d8002 0x1fc005800d00be 0x15c00285f90002)) (q (w 0x12005c0630016 0x18a4031826d188e 0x102002c0630016 0x140e1400d80ca) (w 0x25a002c0630016 0x1c8416980390106 0x88c0c5400b8002 0x7e000800505fe))) (q (q (w 0x1ca2010c0990001 0x8400d8d530016 0x4008800b803e 0xd842a080168023) (w 0x415782ff0662 0x5c02f8178802f 0x440028721005e 0x32200bc0010016)) (q (w 0x14008803b00be 0x1c8450189130002 0x5c01d805f0016 0x5e0008011000a) (w 0x2c6c2a0811f06bd 0x415782ff066a 0x140058011002e 0x1a9c2cd8bfa8017)))))) (q (q (q (q (q (w 0x7fc37e817f0aaa 0x1406686910336 0x1416f830708d2 0xcf416b40118002) (w 0x4600280cd0022 0x2b6c518834900b1 0xb400880531242 0x280c50a8f8d1492)) (q (w 0x1c84324878f0166 0x168a008c0010016 0x440058721123e 0x151425040118002) (w 0x42c400bc0010566 0x86008801f80fe 0x8403f82d30b45 0x3fc2008c00b0022))) (q (q (w 0x1d40228021802e 0x9600080110e42 0x1c84501805104bd 0x69c0df40278002) (w 0xdd40d08317076a 0x11b451e8bbb07e2 0x5432480ad0a3e 0x400887210566)) (q (w 0x1ca4006872a802b 0x3600087210016 0x128439680230071 0x1c84005800d0c52) (w 0x4401280150002 0x1ec0a9400d8032 0x2742d5844d0412 0x24cc52481dd03da)))) (q (q (q (w 0x1ca409b8a151166 0x94407b878f1406 0x1c841db86d3011e 0x28c2008c001001a) (w 0x5605d89db0832 0x7c00880238016 0x9c2d140118046 0x4400080450016)) (q (w 0x3e0078728803f 0x267c00480071db5 0x133c01c84eb0066 0x157c39680010e42) (w 0x128400b8a030c52 0x1c84005800f13b6 0x4400f8a490002 0x2a0a003c019001a))) (q (q (w 0x260008005067a 0x3cec5018d6503e9 0x2453b80a114ee 0x36005800700fe) (w 0x1a2007c00b01a1 0x1daa008c001053a 0x2c53b800f0482 0x26003800900fe)) (q (w 0x414e84cf0069 0x1c6a9801b0e52 0x1caa006c009001a 0x346a9800b14ee) (w 0x52003c0070012 0x4c0058005007a 0x1c002807d000e 0x261598000800f))))) (q (q (q (q (w 0x2006c2ff0001 0x29c000400f8532 0x1fc0038be48003 0x5ec00b87288027) (w 0x4c005800701ee 0x724858401580fe 0x7200bc0071b4a 0x5403f8017000e)) (q (w 0x90417640158026 0x4c005800702f2 0x12009c07f002a 0x2c2b340118022) (w 0x440098007043e 0x1fc29f8a028023 0x440748020802b 0xbb4004801300fe))) (q (q (w 0x2603f80110016 0x1c00480030029 0x1e50185770007 0x1a004c8cb0175) (w 0x3c0fe400780fe 0x70a005c005001a 0xc605400f8006 0x1ecc19980008023)) (q (w 0x14006800b0022 0x60048f3b00aa 0x1c000800f0e59 0x1cb40018dda8003) (w 0x1fc0a680051c3a 0x1ca000c0030002 0x3ec02180010006 0x0)))) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h50 h58 h59 h64 h79 h103 h114 h122 h123 h125 h188
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u72 := (R u79 (R u71 Z301 71) 79)
  have u67 := (R u79 (R u71 Z308 71) 79)
  have u87 := (R u79 (R u71 Z311 71) 79)
  have u15 := (R u79 Z686 79)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3424,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1124 7),Z4115,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1875 u5 5),Z2601⟩,⟨⟨(R u79 Z506 79),Z3644,(R u79 Z506 79),(R u79 Z506 79)⟩,Z1385,(R u57 Z2078 57),Z2753⟩,⟨⟨(R u79 (R u71 Z723 71) 79),Z3823,(R u79 (R u71 Z723 71) 79),(R u79 (R u71 Z723 71) 79)⟩,Z1509,Z2252,Z2908⟩,⟨⟨Z962,Z4049,Z962,Z962⟩,Z1698,Z2360,Z3247⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3489,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1204,Z4131,Z1204,Z1204⟩,(R u6 Z1925 6),Z2647⟩,⟨⟨Z557,Z3696,Z557,Z557⟩,Z1406,(R u122 Z2159 122),(R Z2802 u114 114)⟩,⟨⟨(R u79 Z772 79),Z3873,(R u79 Z772 79),(R u79 Z772 79)⟩,Z1536,Z2268,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z986,Z4066,Z986,Z986⟩,Z1763,Z2385,Z3300⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3545,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1275,(R (R Z4148 u50 50) u114 114),Z1275,Z1275⟩,(R u7 Z1968 7),Z2682⟩,⟨⟨(R u79 Z607 79),Z3733,(R u79 Z607 79),(R u79 Z607 79)⟩,Z1423,Z2205,Z2829⟩,⟨⟨(R u65 Z830 65),Z4017,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u79 Z1576 79),Z2302,Z3096⟩,⟨⟨(R Z1027 u5 5),Z4082,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1805,(R u79 Z2421 79),Z3318⟩⟩,⟨⟨⟨Z459,Z3591,Z459,Z459⟩,⟨Z1365,Z4165,Z1365,Z1365⟩,(R Z2033 u8 8),Z2712⟩,⟨⟨(R u6 Z650 6),Z3769,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1482,Z2232,(R Z2884 u64 64)⟩,⟨⟨Z905,Z4033,Z905,Z905⟩,Z1635,Z2336,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u6 Z1077 6),Z4098,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1839,Z2479,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3434,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1130 7),Z4119,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1895,(R Z2616 u59 59)⟩,⟨⟨(R u79 Z513 79),Z3653,(R u79 Z513 79),(R u79 Z513 79)⟩,Z1389,Z2086,Z2767⟩,⟨⟨(R u79 (R u71 Z730 71) 79),Z3829,(R u79 (R u71 Z730 71) 79),(R u79 (R u71 Z730 71) 79)⟩,Z1513,Z2256,(R u57 Z2923 57)⟩,⟨⟨Z969,Z4053,Z969,Z969⟩,Z1720,Z2365,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3501,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z1213 u72 72) u87 87),Z4136,(R (R Z1213 u72 72) u87 87),(R (R Z1213 u72 72) u87 87)⟩,(R u70 Z1940 70),Z2655⟩,⟨⟨Z570,Z3708,Z570,Z570⟩,Z1410,(R u122 Z2163 122),Z2807⟩,⟨⟨Z781,Z3877,Z781,Z781⟩,Z1547,Z2272,(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z998,(R (R Z4070 u50 50) u114 114),Z998,Z998⟩,Z1774,Z2393,Z3305⟩⟩,⟨⟨⟨Z421,Z3566,Z421,Z421⟩,⟨(R Z1294 u58 58),(R (R Z4152 u50 50) u114 114),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1976 7),Z2692⟩,⟨⟨(R u79 Z618 79),Z3746,(R u79 Z618 79),(R u79 Z618 79)⟩,Z1430,(R (R Z2220 u105 105) u123 123),Z2843⟩,⟨⟨Z850,Z4021,Z850,Z850⟩,Z1588,Z2317,(R u57 Z3110 57)⟩,⟨⟨Z1048,Z4086,Z1048,Z1048⟩,Z1820,Z2436,Z3323⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3606,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1373 u123 123),Z2049,Z2722⟩,⟨⟨(R u70 Z664 70),Z3786,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1488,Z2236,Z2889⟩,⟨⟨(R Z921 u3 3),Z4037,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1639,Z2341,(R u122 Z3196 122)⟩,⟨⟨(R u70 Z1093 70),Z4102,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1847,Z2485,Z3378⟩⟩⟩,⟨⟨⟨⟨Z161,Z3443,Z161,Z161⟩,⟨Z1174,Z4123,Z1174,Z1174⟩,(R u6 Z1909 6),Z2627⟩,⟨⟨Z528,Z3661,Z528,Z528⟩,Z1393,(R Z2138 u58 58),Z2782⟩,⟨⟨Z752,Z3837,Z752,Z752⟩,Z1522,Z2260,(R u57 Z2927 57)⟩,⟨⟨Z976,Z4058,Z976,Z976⟩,(R (R Z1743 u66 66) u114 114),Z2371,Z3292⟩⟩,⟨⟨⟨Z368,Z3510,Z368,Z368⟩,⟨(R u57 Z1225 57),(R (R Z4140 u50 50) u114 114),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1947 70),Z2665⟩,⟨⟨Z577,Z3716,Z577,Z577⟩,Z1414,Z2188,Z2811⟩,⟨⟨(R u1 Z798 1),Z3881,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1561,Z2280,(R (R (R Z3078 u58 58) u64 64) u188 188)⟩,⟨⟨Z1002,Z4074,Z1002,Z1002⟩,(R (R Z1794 u67 67) u103 103),(R Z2404 u15 15),Z3309⟩⟩,⟨⟨⟨Z437,Z3572,Z437,Z437⟩,⟨Z1322,Z4157,Z1322,Z1322⟩,Z2011,(R Z2697 u114 114)⟩,⟨⟨Z633,Z3758,Z633,Z633⟩,Z1454,Z2224,(R (R Z2858 u87 87) u103 103)⟩,⟨⟨Z873,(R (R Z4025 u50 50) u114 114),Z873,Z873⟩,(R Z1610 u64 64),(R (R Z2327 u105 105) u125 125),(R u57 Z3117 57)⟩,⟨⟨(R (R Z1056 u69 69) u87 87),Z4090,(R (R Z1056 u69 69) u87 87),(R (R Z1056 u69 69) u87 87)⟩,Z1828,Z2446,Z3331⟩⟩,⟨⟨⟨Z478,Z3615,Z478,Z478⟩,Z1377,(R (R Z2060 u72 72) u103 103),Z2729⟩,⟨⟨(R u70 Z674 70),Z3792,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1493,Z2240,Z2895⟩,⟨⟨Z933,(R (R Z4041 u50 50) u114 114),Z933,Z933⟩,(R u1 Z1656 1),Z2346,Z3211⟩,⟨⟨(R u70 Z1100 70),Z4107,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1851,(R u57 Z2502 57),Z3385⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3469,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z1184 u8 8),Z4127,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R u6 Z1920 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z551,Z3675,Z551,Z551⟩,Z1402,(R Z2143 u58 58),Z2793⟩,⟨⟨(R (R Z761 u8 8) u15 15),Z3854,(R (R Z761 u8 8) u15 15),(R (R Z761 u8 8) u15 15)⟩,Z1532,Z2264,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z980,Z4062,Z980,Z980⟩,Z1748,Z2381,Z3296⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3519,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u57 Z1232 57),Z4144,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1952,Z2678⟩,⟨⟨Z590,Z3722,Z590,Z590⟩,Z1418,(R Z2194 u59 59),Z2820⟩,⟨⟨(R u1 Z808 1),Z3885,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1567,Z2297,(R u122 Z3092 122)⟩,⟨⟨Z1013,Z4078,Z1013,Z1013⟩,Z1800,Z2414,Z3313⟩⟩,⟨⟨⟨Z448,Z3578,Z448,Z448⟩,⟨(R Z1344 u59 59),Z4161,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2022,Z2703⟩,⟨⟨(R u6 Z642 6),Z3762,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1478 u125 125),Z2228,Z2865⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4029,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,Z1626,Z2332,(R u57 Z3124 57)⟩,⟨⟨(R u6 Z1069 6),Z4094,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1834,(R Z2460 u64 64),Z3339⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u15 15),Z3632,(R (R Z496 u3 3) u15 15),(R (R Z496 u3 3) u15 15)⟩,Z1381,(R u57 Z2070 57),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u79 (R u71 Z714 71) 79),Z3806,(R u79 (R u71 Z714 71) 79),(R u79 (R u71 Z714 71) 79)⟩,Z1499,Z2247,Z2904⟩,⟨⟨(R (R Z949 u67 67) u87 87),Z4045,(R (R Z949 u67 67) u87 87),(R (R Z949 u67 67) u87 87)⟩,(R u65 Z1679 65),Z2356,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u7 Z1116 7),Z4111,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1860,(R Z2511 u50 50),Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3427,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1126 7),(R (R Z4116 u50 50) u114 114),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1883,Z2606⟩,⟨⟨(R u79 Z507 79),Z3645,(R u79 Z507 79),(R u79 Z507 79)⟩,Z1386,(R u57 Z2080 57),Z2755⟩,⟨⟨(R u79 (R u71 Z726 71) 79),Z3824,(R u79 (R u71 Z726 71) 79),(R u79 (R u71 Z726 71) 79)⟩,Z1510,Z2253,Z2909⟩,⟨⟨Z964,Z4050,Z964,Z964⟩,Z1704,Z2361,Z3257⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3491,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1207,Z4132,Z1207,Z1207⟩,Z1926,Z2652⟩,⟨⟨Z560,Z3701,Z560,Z560⟩,Z1407,(R u122 Z2160 122),(R Z2804 u114 114)⟩,⟨⟨(R u79 Z775 79),Z3874,(R u79 Z775 79),(R u79 Z775 79)⟩,Z1538,Z2269,(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨Z987,Z4067,Z987,Z987⟩,(R Z1769 u3 3),Z2387,Z3301⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3546,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1291 u58 58),(R (R Z4149 u50 50) u114 114),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1971 7),Z2683⟩,⟨⟨(R u79 Z609 79),Z3735,(R u79 Z609 79),(R u79 Z609 79)⟩,Z1425,Z2214,Z2833⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4018,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u79 Z1579 79),Z2304,Z3097⟩,⟨⟨Z1035,(R (R Z4083 u50 50) u114 114),Z1035,Z1035⟩,Z1815,(R u79 Z2424 79),Z3319⟩⟩,⟨⟨⟨Z460,Z3593,Z460,Z460⟩,⟨(R (R Z1370 u89 89) u123 123),Z4166,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R Z2034 u8 8),Z2713⟩,⟨⟨(R u6 Z651 6),Z3773,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1485,Z2233,(R Z2885 u64 64)⟩,⟨⟨Z907,Z4034,Z907,Z907⟩,Z1636,Z2337,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u70 Z1086 70),Z4099,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1841,Z2482,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3437,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1163,Z4120,Z1163,Z1163⟩,(R (R Z1900 u69 69) u103 103),(R Z2618 u59 59)⟩,⟨⟨Z516,Z3654,Z516,Z516⟩,Z1390,Z2117,Z2768⟩,⟨⟨(R u79 (R u71 Z732 71) 79),Z3830,(R u79 (R u71 Z732 71) 79),(R u79 (R u71 Z732 71) 79)⟩,Z1516,Z2257,(R u57 Z2924 57)⟩,⟨⟨Z972,Z4055,Z972,Z972⟩,Z1721,Z2366,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3505,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R (R Z1214 u72 72) u87 87),Z4137,(R (R Z1214 u72 72) u87 87),(R (R Z1214 u72 72) u87 87)⟩,(R u70 Z1941 70),Z2656⟩,⟨⟨Z574,Z3710,Z574,Z574⟩,Z1411,(R Z2165 u105 105),Z2808⟩,⟨⟨Z784,Z3878,Z784,Z784⟩,Z1549,Z2273,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z999,Z4071,Z999,Z999⟩,Z1775,Z2394,Z3306⟩⟩,⟨⟨⟨Z424,Z3568,Z424,Z424⟩,⟨(R Z1295 u58 58),Z4153,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1977 7),Z2693⟩,⟨⟨(R u79 Z619 79),Z3749,(R u79 Z619 79),(R u79 Z619 79)⟩,Z1450,(R Z2221 u123 123),(R (R Z2855 u87 87) u103 103)⟩,⟨⟨Z856,Z4022,Z856,Z856⟩,Z1593,(R (R Z2323 u105 105) u125 125),(R u57 Z3111 57)⟩,⟨⟨(R (R Z1051 u69 69) u87 87),Z4087,(R (R Z1051 u69 69) u87 87),(R (R Z1051 u69 69) u87 87)⟩,Z1823,Z2437,Z3325⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3610,(R Z473 u66 66),(R Z473 u66 66)⟩,(R (R Z1374 u89 89) u123 123),Z2051,Z2723⟩,⟨⟨(R u70 Z667 70),Z3787,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1490,Z2237,Z2890⟩,⟨⟨(R Z924 u3 3),Z4038,(R Z924 u3 3),(R Z924 u3 3)⟩,(R u1 Z1644 1),Z2342,(R u122 Z3197 122)⟩,⟨⟨(R u70 Z1095 70),Z4103,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1848,Z2486,Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3445,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1176,Z4124,Z1176,Z1176⟩,(R u6 Z1912 6),Z2630⟩,⟨⟨Z530,Z3663,Z530,Z530⟩,Z1394,(R Z2140 u58 58),Z2783⟩,⟨⟨Z755,Z3839,Z755,Z755⟩,Z1523,Z2261,(R u57 Z2928 57)⟩,⟨⟨Z977,Z4059,Z977,Z977⟩,(R (R Z1744 u66 66) u114 114),Z2376,Z3293⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3512,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u57 Z1226 57),Z4141,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1949 70),Z2666⟩,⟨⟨Z578,Z3718,Z578,Z578⟩,Z1415,(R Z2191 u59 59),Z2814⟩,⟨⟨(R u1 Z802 1),Z3882,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u79 Z1563 79),Z2281,(R u122 Z3089 122)⟩,⟨⟨Z1003,Z4075,Z1003,Z1003⟩,(R (R Z1795 u67 67) u103 103),Z2409,Z3310⟩⟩,⟨⟨⟨Z440,Z3574,Z440,Z440⟩,⟨Z1327,Z4158,Z1327,Z1327⟩,Z2013,(R Z2699 u114 114)⟩,⟨⟨(R u6 Z635 6),Z3759,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1462,Z2225,Z2859⟩,⟨⟨Z882,Z4026,Z882,Z882⟩,(R Z1612 u64 64),(R (R Z2328 u105 105) u125 125),(R u57 Z3118 57)⟩,⟨⟨Z1057,Z4091,Z1057,Z1057⟩,Z1830,(R Z2456 u64 64),Z3333⟩⟩,⟨⟨⟨Z484,Z3616,Z484,Z484⟩,Z1378,(R (R Z2061 u72 72) u103 103),Z2730⟩,⟨⟨(R u70 Z676 70),Z3794,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1494,Z2241,Z2896⟩,⟨⟨Z939,Z4042,Z939,Z939⟩,(R u1 Z1659 1),Z2348,Z3231⟩,⟨⟨(R u70 Z1102 70),Z4108,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1852,(R u57 Z2503 57),Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3470,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z1186 u8 8),Z4128,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R u6 Z1921 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z552,Z3686,Z552,Z552⟩,Z1403,(R u122 Z2155 122),Z2794⟩,⟨⟨(R (R Z763 u8 8) u15 15),Z3861,(R (R Z763 u8 8) u15 15),(R (R Z763 u8 8) u15 15)⟩,Z1533,Z2265,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z982,Z4063,Z982,Z982⟩,Z1751,Z2382,Z3297⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3521,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u57 Z1234 57),Z4145,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1962 7),Z2679⟩,⟨⟨Z599,Z3724,Z599,Z599⟩,Z1419,(R Z2195 u59 59),Z2821⟩,⟨⟨(R u1 Z811 1),Z3886,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u79 Z1570 79),Z2299,(R u122 Z3093 122)⟩,⟨⟨Z1015,Z4079,Z1015,Z1015⟩,Z1801,(R u79 Z2415 79),Z3314⟩⟩,⟨⟨⟨Z450,Z3579,Z450,Z450⟩,⟨(R Z1345 u59 59),Z4162,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2023,Z2704⟩,⟨⟨(R u6 Z644 6),Z3763,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1479 u89 89) u125 125),Z2229,(R Z2880 u64 64)⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z4030,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,Z1628,Z2333,Z3158⟩,⟨⟨(R u6 Z1073 6),(R (R Z4095 u50 50) u114 114),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1835,(R Z2461 u64 64),Z3341⟩⟩,⟨⟨⟨(R u79 Z501 79),Z3633,(R u79 Z501 79),(R u79 Z501 79)⟩,Z1382,(R u57 Z2072 57),(R Z2750 u125 125)⟩,⟨⟨(R u79 (R u71 Z717 71) 79),Z3811,(R u79 (R u71 Z717 71) 79),(R u79 (R u71 Z717 71) 79)⟩,Z1500,Z2248,Z2905⟩,⟨⟨(R (R Z950 u67 67) u87 87),Z4046,(R (R Z950 u67 67) u87 87),(R (R Z950 u67 67) u87 87)⟩,(R (R Z1687 u105 105) u113 113),Z2357,(R Z3235 u64 64)⟩,⟨⟨(R u7 Z1118 7),Z4112,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1866,Z2594,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3432,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1127 7),Z4117,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1884,Z2607⟩,⟨⟨Z510,Z3651,Z510,Z510⟩,Z1387,(R u57 Z2081 57),Z2761⟩,⟨⟨(R u79 (R u71 Z727 71) 79),Z3826,(R u79 (R u71 Z727 71) 79),(R u79 (R u71 Z727 71) 79)⟩,Z1511,Z2254,Z2910⟩,⟨⟨Z965,Z4051,Z965,Z965⟩,(R (R Z1716 u2 2) u50 50),Z2362,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3495,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z1210 u72 72) u87 87),(R (R Z4133 u50 50) u114 114),(R (R Z1210 u72 72) u87 87),(R (R Z1210 u72 72) u87 87)⟩,(R u70 Z1935 70),Z2653⟩,⟨⟨Z564,Z3703,Z564,Z564⟩,Z1408,Z2161,(R Z2805 u114 114)⟩,⟨⟨Z777,Z3875,Z777,Z777⟩,Z1541,Z2270,Z3052⟩,⟨⟨Z988,Z4068,Z988,Z988⟩,(R Z1770 u3 3),Z2388,Z3303⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3563,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1292 u58 58),(R (R Z4150 u50 50) u114 114),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1973 7),Z2690⟩,⟨⟨(R u79 Z610 79),Z3737,(R u79 Z610 79),(R u79 Z610 79)⟩,Z1427,(R (R Z2217 u105 105) u123 123),Z2834⟩,⟨⟨Z845,Z4019,Z845,Z845⟩,(R Z1582 u87 87),Z2306,(R Z3103 u123 123)⟩,⟨⟨Z1037,Z4084,Z1037,Z1037⟩,Z1817,(R u79 Z2427 79),Z3320⟩⟩,⟨⟨⟨Z463,Z3596,Z463,Z463⟩,⟨(R (R Z1371 u89 89) u123 123),Z4167,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R Z2035 u8 8),Z2719⟩,⟨⟨(R u6 Z653 6),Z3774,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1486,Z2234,Z2887⟩,⟨⟨Z913,Z4035,Z913,Z913⟩,Z1637,Z2339,(R Z3183 u58 58)⟩,⟨⟨(R u70 Z1089 70),Z4100,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1842,Z2483,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3439,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1168,Z4121,Z1168,Z1168⟩,(R (R Z1901 u69 69) u103 103),(R Z2619 u59 59)⟩,⟨⟨(R u79 Z519 79),Z3656,(R u79 Z519 79),(R u79 Z519 79)⟩,Z1391,Z2121,(R Z2776 u50 50)⟩,⟨⟨(R u79 Z735 79),Z3833,(R u79 Z735 79),(R u79 Z735 79)⟩,Z1518,Z2258,(R u57 Z2925 57)⟩,⟨⟨Z973,(R (R Z4056 u50 50) u114 114),Z973,Z973⟩,Z1730,Z2368,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3506,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u57 Z1220 57),Z4138,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1944 70),Z2657⟩,⟨⟨Z575,Z3713,Z575,Z575⟩,Z1412,Z2170,Z2809⟩,⟨⟨Z792,Z3879,Z792,Z792⟩,Z1552,Z2275,(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z1000,Z4072,Z1000,Z1000⟩,Z1780,Z2396,Z3307⟩⟩,⟨⟨⟨Z431,Z3569,Z431,Z431⟩,⟨Z1312,Z4154,Z1312,Z1312⟩,(R u7 Z1978 7),(R Z2694 u114 114)⟩,⟨⟨(R u79 Z622 79),Z3756,(R u79 Z622 79),(R u79 Z622 79)⟩,Z1451,(R (R Z2222 u105 105) u123 123),(R (R Z2856 u87 87) u103 103)⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4023,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1599,(R (R Z2325 u105 105) u125 125),(R u57 Z3112 57)⟩,⟨⟨(R (R Z1053 u69 69) u87 87),Z4088,(R (R Z1053 u69 69) u87 87),(R (R Z1053 u69 69) u87 87)⟩,Z1824,Z2440,Z3327⟩⟩,⟨⟨⟨Z474,Z3613,Z474,Z474⟩,Z1375,Z2054,Z2724⟩,⟨⟨(R u70 Z668 70),Z3789,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1491,Z2238,Z2893⟩,⟨⟨Z926,Z4039,Z926,Z926⟩,(R u1 Z1647 1),Z2343,(R u122 Z3201 122)⟩,⟨⟨(R u70 Z1097 70),Z4105,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1849,Z2487,Z3382⟩⟩⟩,⟨⟨⟨⟨Z187,Z3446,Z187,Z187⟩,⟨Z1178,(R (R Z4125 u50 50) u114 114),Z1178,Z1178⟩,(R u6 Z1915 6),Z2639⟩,⟨⟨Z533,Z3666,Z533,Z533⟩,Z1395,(R Z2141 u58 58),Z2787⟩,⟨⟨Z758,Z3840,Z758,Z758⟩,Z1529,Z2262,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z978,Z4060,Z978,Z978⟩,(R (R Z1745 u66 66) u114 114),Z2378,Z3294⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3515,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u57 Z1229 57),Z4142,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1950 70),Z2667⟩,⟨⟨Z579,Z3719,Z579,Z579⟩,Z1416,Z2192,Z2815⟩,⟨⟨(R u1 Z804 1),Z3883,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1564,Z2283,(R u122 Z3090 122)⟩,⟨⟨Z1004,Z4076,Z1004,Z1004⟩,(R (R Z1798 u67 67) u103 103),Z2411,Z3311⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3575,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨Z1330,Z4159,Z1330,Z1330⟩,Z2016,Z2700⟩,⟨⟨(R u6 Z638 6),Z3760,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1476 u89 89) u125 125),Z2226,Z2860⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4027,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,(R Z1613 u64 64),Z2329,(R u57 Z3122 57)⟩,⟨⟨(R u6 Z1063 6),Z4092,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1831,(R Z2458 u64 64),Z3335⟩⟩,⟨⟨⟨Z490,Z3619,Z490,Z490⟩,Z1379,(R (R Z2062 u72 72) u103 103),Z2742⟩,⟨⟨(R u70 Z677 70),Z3801,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1496,Z2242,Z2900⟩,⟨⟨(R (R Z945 u67 67) u87 87),Z4043,(R (R Z945 u67 67) u87 87),(R (R Z945 u67 67) u87 87)⟩,(R u65 Z1670 65),Z2351,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u70 Z1103 70),Z4109,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1857,(R u57 Z2505 57),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3472,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1200,Z4129,Z1200,Z1200⟩,(R u6 Z1923 6),(R Z2645 u123 123)⟩,⟨⟨Z553,Z3689,Z553,Z553⟩,Z1404,Z2156,(R Z2800 u114 114)⟩,⟨⟨(R u79 Z766 79),Z3866,(R u79 Z766 79),(R u79 Z766 79)⟩,Z1534,Z2266,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z983,Z4064,Z983,Z983⟩,Z1754,Z2383,Z3298⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3522,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u57 Z1235 57),Z4146,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1965 7),Z2680⟩,⟨⟨(R (R Z601 u5 5) u15 15),Z3725,(R (R Z601 u5 5) u15 15),(R (R Z601 u5 5) u15 15)⟩,Z1420,(R Z2196 u59 59),Z2823⟩,⟨⟨(R u65 Z821 65),Z4015,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u79 Z1572 79),Z2300,(R u122 Z3094 122)⟩,⟨⟨Z1017,Z4080,Z1017,Z1017⟩,Z1803,(R u79 Z2418 79),Z3316⟩⟩,⟨⟨⟨Z451,Z3581,Z451,Z451⟩,⟨(R Z1346 u59 59),Z4163,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2025,Z2706⟩,⟨⟨(R u6 Z647 6),Z3765,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1480 u89 89) u125 125),Z2230,(R Z2881 u64 64)⟩,⟨⟨Z898,Z4031,Z898,Z898⟩,Z1629,Z2334,Z3178⟩,⟨⟨(R u6 Z1074 6),Z4096,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1837,Z2473,Z3353⟩⟩,⟨⟨⟨Z503,Z3641,Z503,Z503⟩,Z1383,(R u57 Z2074 57),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u79 (R u71 Z720 71) 79),Z3816,(R u79 (R u71 Z720 71) 79),(R u79 (R u71 Z720 71) 79)⟩,Z1502,Z2250,Z2906⟩,⟨⟨Z951,Z4047,Z951,Z951⟩,Z1693,Z2358,(R Z3237 u59 59)⟩,⟨⟨(R u7 Z1120 7),Z4113,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1869,Z2595,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3433,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u7 Z1129 7),Z4118,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1886,(R Z2615 u59 59)⟩,⟨⟨(R u79 Z512 79),Z3652,(R u79 Z512 79),(R u79 Z512 79)⟩,Z1388,(R u57 Z2083 57),Z2762⟩,⟨⟨(R u79 (R u71 Z729 71) 79),Z3827,(R u79 (R u71 Z729 71) 79),(R u79 (R u71 Z729 71) 79)⟩,Z1512,Z2255,Z2911⟩,⟨⟨Z966,Z4052,Z966,Z966⟩,(R (R Z1717 u2 2) u50 50),Z2363,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3498,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z1212 u72 72) u87 87),Z4135,(R (R Z1212 u72 72) u87 87),(R (R Z1212 u72 72) u87 87)⟩,(R u70 Z1938 70),Z2654⟩,⟨⟨Z567,Z3707,Z567,Z567⟩,Z1409,(R u122 Z2162 122),Z2806⟩,⟨⟨Z778,Z3876,Z778,Z778⟩,Z1543,Z2271,Z3072⟩,⟨⟨Z994,Z4069,Z994,Z994⟩,(R Z1772 u3 3),Z2390,Z3304⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3564,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1293 u58 58),(R (R Z4151 u50 50) u114 114),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1974 7),Z2691⟩,⟨⟨Z616,Z3739,Z616,Z616⟩,Z1428,(R (R Z2219 u105 105) u123 123),Z2837⟩,⟨⟨Z847,Z4020,Z847,Z847⟩,Z1587,Z2311,(R u57 Z3106 57)⟩,⟨⟨Z1039,Z4085,Z1039,Z1039⟩,Z1819,Z2435,Z3321⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3602,(R Z468 u66 66),(R Z468 u66 66)⟩,(R (R Z1372 u89 89) u123 123),Z2048,Z2721⟩,⟨⟨Z656,Z3784,Z656,Z656⟩,Z1487,Z2235,Z2888⟩,⟨⟨Z916,Z4036,Z916,Z916⟩,Z1638,Z2340,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u70 Z1091 70),Z4101,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1846,Z2484,Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3441,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1170,Z4122,Z1170,Z1170⟩,Z1905,(R Z2620 u59 59)⟩,⟨⟨Z527,Z3658,Z527,Z527⟩,Z1392,Z2124,Z2781⟩,⟨⟨Z739,Z3835,Z739,Z739⟩,Z1519,Z2259,(R u57 Z2926 57)⟩,⟨⟨Z974,Z4057,Z974,Z974⟩,(R (R Z1742 u66 66) u114 114),Z2369,Z3291⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),Z3509,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15)⟩,⟨(R u57 Z1223 57),Z4139,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1946 70),Z2664⟩,⟨⟨Z576,Z3715,Z576,Z576⟩,Z1413,Z2177,Z2810⟩,⟨⟨(R u1 Z795 1),Z3880,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1555 u15 15),Z2276,(R (R (R Z3076 u58 58) u59 59) u188 188)⟩,⟨⟨Z1001,Z4073,Z1001,Z1001⟩,Z1786,Z2399,Z3308⟩⟩,⟨⟨⟨Z433,Z3570,Z433,Z433⟩,⟨(R Z1316 u89 89),Z4156,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1979,(R Z2695 u114 114)⟩,⟨⟨Z625,Z3757,Z625,Z625⟩,Z1453,Z2223,(R (R Z2857 u87 87) u103 103)⟩,⟨⟨Z872,Z4024,Z872,Z872⟩,(R Z1609 u64 64),(R Z2326 u125 125),(R u57 Z3116 57)⟩,⟨⟨(R (R Z1054 u69 69) u87 87),Z4089,(R (R Z1054 u69 69) u87 87),(R (R Z1054 u69 69) u87 87)⟩,Z1825,Z2442,Z3328⟩⟩,⟨⟨⟨Z477,Z3614,Z477,Z477⟩,Z1376,(R (R Z2059 u72 72) u103 103),Z2726⟩,⟨⟨(R u70 Z670 70),Z3791,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1492,Z2239,Z2894⟩,⟨⟨Z928,Z4040,Z928,Z928⟩,(R u1 Z1650 1),Z2345,(R Z3208 u125 125)⟩,⟨⟨(R u70 Z1099 70),(R (R Z4106 u50 50) u114 114),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1850,(R u57 Z2499 57),Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3456,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1181,Z4126,Z1181,Z1181⟩,(R u6 Z1918 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z550,Z3670,Z550,Z550⟩,Z1400,(R Z2142 u58 58),Z2788⟩,⟨⟨(R (R Z760 u8 8) u15 15),Z3841,(R (R Z760 u8 8) u15 15),(R (R Z760 u8 8) u15 15)⟩,Z1530,Z2263,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z979,Z4061,Z979,Z979⟩,Z1746,Z2380,Z3295⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3517,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u57 Z1231 57),Z4143,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1951 70),(R Z2670 u50 50)⟩,⟨⟨Z580,Z3721,Z580,Z580⟩,Z1417,(R Z2193 u59 59),Z2817⟩,⟨⟨(R u1 Z806 1),Z3884,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u79 Z1566 79),Z2287,(R u122 Z3091 122)⟩,⟨⟨Z1009,Z4077,Z1009,Z1009⟩,Z1799,(R u79 Z2412 79),Z3312⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3577,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1334,Z4160,Z1334,Z1334⟩,Z2019,Z2701⟩,⟨⟨(R u6 Z641 6),Z3761,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1477 u89 89) u125 125),Z2227,Z2863⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4028,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,Z1624,Z2330,(R u57 Z3123 57)⟩,⟨⟨(R u6 Z1067 6),Z4093,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1833,(R Z2459 u64 64),Z3337⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u15 15),Z3620,(R (R Z495 u3 3) u15 15),(R (R Z495 u3 3) u15 15)⟩,Z1380,(R u57 Z2067 57),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z679 70),Z3803,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1497,Z2243,Z2901⟩,⟨⟨(R (R Z947 u67 67) u87 87),Z4044,(R (R Z947 u67 67) u87 87),(R (R Z947 u67 67) u87 87)⟩,(R u65 Z1673 65),Z2353,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z1105,Z4110,Z1105,Z1105⟩,Z1858,(R u57 Z2506 57),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3488,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1202,Z4130,Z1202,Z1202⟩,(R u6 Z1924 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z556,Z3690,Z556,Z556⟩,Z1405,(R u122 Z2157 122),(R Z2801 u114 114)⟩,⟨⟨(R u79 Z771 79),Z3868,(R u79 Z771 79),(R u79 Z771 79)⟩,Z1535,Z2267,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z984,Z4065,Z984,Z984⟩,Z1760,Z2384,Z3299⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3524,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1269,(R (R Z4147 u50 50) u114 114),Z1269,Z1269⟩,(R u7 Z1967 7),Z2681⟩,⟨⟨(R (R Z602 u5 5) u15 15),Z3729,(R (R Z602 u5 5) u15 15),(R (R Z602 u5 5) u15 15)⟩,Z1421,Z2201,Z2824⟩,⟨⟨(R u65 Z824 65),Z4016,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1573,Z2301,Z3095⟩,⟨⟨Z1022,Z4081,Z1022,Z1022⟩,Z1804,Z2420,Z3317⟩⟩,⟨⟨⟨Z457,Z3589,Z457,Z457⟩,⟨(R Z1348 u59 59),Z4164,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2028,Z2707⟩,⟨⟨(R u6 Z648 6),Z3767,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1481,Z2231,(R Z2883 u64 64)⟩,⟨⟨Z902,Z4032,Z902,Z902⟩,Z1634,Z2335,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u6 Z1076 6),Z4097,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1838,Z2476,Z3357⟩⟩,⟨⟨⟨Z504,Z3642,Z504,Z504⟩,Z1384,(R u57 Z2076 57),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u79 (R u71 Z721 71) 79),Z3817,(R u79 (R u71 Z721 71) 79),(R u79 (R u71 Z721 71) 79)⟩,Z1508,Z2251,Z2907⟩,⟨⟨Z952,Z4048,Z952,Z952⟩,Z1695,Z2359,Z3246⟩,⟨⟨(R u7 Z1122 7),Z4114,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1874 u5 5),Z2600,Z3417⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
