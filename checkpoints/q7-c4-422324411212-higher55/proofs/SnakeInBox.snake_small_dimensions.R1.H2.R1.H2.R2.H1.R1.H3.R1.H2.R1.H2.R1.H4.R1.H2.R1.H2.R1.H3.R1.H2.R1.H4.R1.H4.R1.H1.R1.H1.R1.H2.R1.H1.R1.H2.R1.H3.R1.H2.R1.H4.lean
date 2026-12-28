import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2174433 : Store4 := (node (node (node (node (node (lf 155653) (lf 3020251173) (lf 8855446076609906966672) (lf 3211543)) (node (lf 1433759) (lf 279253966913945622) (lf 12839352759550854397980) (lf 13422862408)) (node (lf 88520954912905) (lf 1153027620096835744) (lf 1071984270166769830) (lf 868369)) (node (lf 2751766563) (lf 58829979607107) (lf 132507057660081) (lf 15033958496))) (node (node (lf 172037) (lf 4228243499) (lf 121510330671253) (lf 3244337)) (node (lf 1812127763) (lf 66524279119913) (lf 15101321423) (lf 10200743943)) (node (lf 2214830107) (lf 5704818755) (lf 61030211084331) (lf 10201415704)) (node (lf 56627600613411) (lf 13758980293) (lf 16712007896) (lf 131955623329876))) (node (node (lf 40134926082057) (lf 106114751783081) (lf 16711885013) (lf 3162463)) (node (lf 99516339626131) (lf 106115557138605) (lf 141302345474265) (lf 1106010)) (node (lf 6375612447) (lf 12027736546106338197510) (lf 16175177901) (lf 12080070708)) (node (lf 127005338427555) (lf 6375989319) (lf 17249018081) (lf 136355548954736))) (node (node (lf 1417349) (lf 1482805) (lf 136903761928345) (lf 1187845)) (node (lf 10268893331) (lf 106115691372719) (lf 7315431461) (lf 12214255633)) (node (lf 106113677910169) (lf 40136872591368) (lf 132507192058031) (lf 126456051843126)) (node (lf 128104984289445) (lf 62128917192781) (lf 3211529) (lf 128104984289445)))) (node (node (node (lf 1204357) (lf 7315365933) (lf 5704933395) (lf 3277083)) (node (lf 1187857) (lf 12752183462) (lf 15101305037) (lf 1089626)) (node (lf 7969714099905612644488) (lf 5570601027) (lf 132506789404841) (lf 16643981329)) (node (lf 3557105701) (lf 13826089154) (lf 8892402629997261095088) (lf 16644571256))) (node (node (lf 1220741) (lf 7449600047) (lf 118761551593620) (lf 3350935)) (node (lf 84672462880915) (lf 34638710399003) (lf 53332690051105) (lf 12080021511)) (node (lf 6241394717) (lf 5704884293) (lf 495455339820105802) (lf 100066832859176)) (node (lf 56628540137507) (lf 15906513101) (lf 1941693) (lf 868442))) (node (node (lf 6198790635083801870468) (lf 132504104607917) (lf 15101272217) (lf 3244397)) (node (lf 117110136316053) (lf 12953559197) (lf 8302034753247350751392) (lf 868359)) (node (lf 6375858207) (lf 127007486189767) (lf 7584211051) (lf 12080332852)) (node (lf 8486285992611741450374) (lf 14027448519) (lf 17248821441) (lf 8486285992611741450374))) (node (node (lf 918828892453732484) (lf 270246767524986900) (lf 423388948615282762) (lf 10201636888)) (node (lf 100615985488019) (lf 106115691421873) (lf 7248314404) (lf 1572881)) (node (lf 123708011454617) (lf 128106595147973) (lf 62129789829200) (lf 1572922)) (node (lf 1044928033423917192) (lf 101553901350691461298487312) (lf 3244301) (lf 1044928033423917192)))) (node (node (node (lf 1335431) (lf 12684992677) (lf 1744981) (lf 3227941)) (node (lf 663569) (lf 104465886920854) (lf 1008927826794610844) (lf 15436128358)) (node (lf 972865490711117960) (lf 3615931174303144902723) (lf 136905372803273) (lf 100065759117336)) (node (lf 99517413499043) (lf 6241755211) (lf 811091) (lf 126457259802696))) (node (node (lf 188423) (lf 12819226791) (lf 14966907031) (lf 3260747)) (node (lf 46732801122323) (lf 279256166205636650) (lf 53332622835744) (lf 475143)) (node (lf 10805813397) (lf 117111747289283) (lf 1941613) (lf 116559507521576)) (node (lf 88859811120685952419553286) (lf 8707854109071898132676) (lf 140753327849660) (lf 15033253984))) (node (node (lf 368657) (lf 3691421747) (lf 123709622493385) (lf 3342703)) (node (lf 7822230220957683957892) (lf 34638576148527) (lf 9445746396616225063072) (lf 16643981319)) (node (lf 12819095707) (lf 15503777987) (lf 7584210991) (lf 131953475846196)) (node (lf 2066251531580122365960) (lf 14966972615) (lf 141303419248833) (lf 2066251531580122365960))) (node (node (lf 647175) (lf 12617949348) (lf 1810525) (lf 12080685108)) (node (lf 1253401) (lf 106115557105825) (lf 56631426072614) (lf 14227767313)) (node (lf 2617548835) (lf 8560262142083443769540) (lf 62129655382064) (lf 15033172026)) (node (lf 58827831894059) (lf 132505178595529) (lf 3162383) (lf 58827831894059)))) (node (node (node (lf 1597603) (lf 3288719399) (lf 46734747664404) (lf 3195179)) (node (lf 1712273) (lf 31339772715033) (lf 6510338079) (lf 16107217008)) (node (lf 10404224882845128286226) (lf 1613893) (lf 1117024664621465800) (lf 116558433779736)) (node (lf 810742502000967812) (lf 6241755205) (lf 2039929) (lf 14227816532))) (node (node (lf 1237127) (lf 11215841098488869093392) (lf 122060287819926) (lf 3162451)) (node (lf 46732801187861) (lf 1548349) (lf 123710025212065) (lf 13422362631)) (node (lf 14832345237) (lf 1630279) (lf 7584194637) (lf 11275157544)) (node (lf 100617059377319) (lf 6376005711) (lf 770110) (lf 131956831289446))) (node (node (lf 1286289) (lf 3959873587) (lf 119311307448473) (lf 57349)) (node (lf 10256524826167014998022) (lf 4228341791) (lf 811043) (lf 11274616849)) (node (lf 1318945) (lf 40136939708425) (lf 7449927759) (lf 109963377180726)) (node (lf 252227970163589128) (lf 1712209) (lf 3219847) (lf 252227970163589128))) (node (node (lf 1695889) (lf 103366241058964) (lf 51133398294605) (lf 1089594)) (node (lf 252219172996677640) (lf 1153027620231151792) (lf 130857454854342) (lf 15033171985)) (node (lf 11208532131) (lf 8560262142083443769480) (lf 141303419363537) (lf 16643981370)) (node (lf 96218878664867) (lf 132506252353741) (lf 3293455) (lf 96218878664867))))) (node (node (node (node (lf 548871) (lf 4094009387) (lf 8855446076609772716176) (lf 3227927)) (node (lf 1695903) (lf 252231819058266134) (lf 123709890928845) (lf 14227767301)) (node (lf 119307817394325) (lf 1597507) (lf 130857387475110) (lf 1187946)) (node (lf 3557072931) (lf 12175256455500821782594) (lf 132506789224625) (lf 15436611686))) (node (node (lf 303109) (lf 7449468971) (lf 120960776315076) (lf 3309873)) (node (lf 5570224147) (lf 66524279119897) (lf 15101321375) (lf 10201653272)) (node (lf 1946378261) (lf 46734412161093) (lf 59930564976683) (lf 131951596797976)) (node (lf 30239724216359) (lf 15906480331) (lf 2105581) (lf 136353669906516))) (node (node (lf 79790579942186610048679940) (lf 132504104607919) (lf 14564368537) (lf 3277151)) (node (lf 117110136283283) (lf 106115557138589) (lf 123709890961569) (lf 15033171975)) (node (lf 2080595991) (lf 13490512067) (lf 131957301805228) (lf 12886376500)) (node (lf 127005875298467) (lf 7449731143) (lf 17249018049) (lf 127005875298467))) (node (node (lf 1417373) (lf 29140480991253) (lf 9150593986187708924056) (lf 1089553)) (node (lf 100615985504407) (lf 106115691372703) (lf 7248560196) (lf 12215001142)) (node (lf 123708011454623) (lf 43985364631560) (lf 131957436039342) (lf 12214681654)) (node (lf 792726454291169416) (lf 62128917192777) (lf 3227913) (lf 792726454291169416)))) (node (node (node (lf 1335429) (lf 11879686309) (lf 6107586627) (lf 3178785)) (node (lf 139273) (lf 12752183446) (lf 15101304989) (lf 15033171973)) (node (lf 972865490711134356) (lf 6644342851) (lf 136904835915977) (lf 16644186232)) (node (lf 3557138469) (lf 1679437) (lf 9445818464107209818288) (lf 116561655005256))) (node (node (lf 1351813) (lf 11879702695) (lf 120960574849172) (lf 3227973)) (node (lf 1220629) (lf 34638576115755) (lf 53332689952801) (lf 12080701492)) (node (lf 4093878293) (lf 97926090784102505085681668) (lf 495455339820105770) (lf 11274764328)) (node (lf 56628540203047) (lf 14832738501) (lf 1810621) (lf 16107044954))) (node (node (lf 7379382255801213173892) (lf 132504104607913) (lf 16711885001) (lf 3342701)) (node (lf 117110136348821) (lf 12685058221) (lf 9445746397716005191840) (lf 1106026)) (node (lf 10805829783) (lf 15503794375) (lf 62129856929871) (lf 123157382692916)) (node (lf 8486322024707295297670) (lf 14966989007) (lf 141303956250849) (lf 8486322024707295297670))) (node (node (lf 253969) (lf 252230719546621972) (lf 423388948615282714) (lf 11274616837)) (node (lf 12282159251) (lf 106115691421857) (lf 1892455) (lf 1573009)) (node (lf 7084274890716363292816) (lf 119311039013063) (lf 62129789829168) (lf 13422362682)) (node (lf 1044931881915957384) (lf 123709085573325) (lf 3260685) (lf 1044931881915957384)))) (node (node (node (lf 1597575) (lf 15906218149) (lf 46734814781461) (lf 3211559)) (node (lf 1187977) (lf 31339772813353) (lf 1826911) (lf 868357)) (node (lf 50031738724379) (lf 13356277955) (lf 136905372803241) (lf 10201022488)) (node (lf 99517413531813) (lf 7315497035) (lf 811059) (lf 13422641224))) (node (node (lf 319495) (lf 16040452263) (lf 14899937478) (lf 3293515)) (node (lf 29139004497941) (lf 279256166205636634) (lf 53332488618016) (lf 1105978)) (node (lf 12684894365) (lf 117111747322053) (lf 7584194667) (lf 11275026472)) (node (lf 88859811120685952352403462) (lf 1695823) (lf 7449862207) (lf 131956428636256))) (node (node (lf 630801) (lf 3959857203) (lf 136904298930389) (lf 3252619)) (node (lf 1237015) (lf 34638576148511) (lf 843875) (lf 16644104312)) (node (lf 12819095703) (lf 15503843527) (lf 7449960551) (lf 136351522422836)) (node (lf 252227970163589156) (lf 16040714439) (lf 3162371) (lf 252227970163589156))) (node (node (lf 9961593105864873607174) (lf 12617949332) (lf 53332555817045) (lf 12214255621)) (node (lf 252219172996694036) (lf 141300197728433) (lf 495452590436827174) (lf 14228267092)) (node (lf 2885984291) (lf 7969930299079227113608) (lf 141303419363565) (lf 15435874362)) (node (lf 58827831861283) (lf 132506252353743) (lf 3211535) (lf 58827831861283)))) (node (node (node (lf 873787397950718084) (lf 4228259887) (lf 50583239688212) (lf 3309867)) (node (lf 1543675923) (lf 66524279136297) (lf 6376087631) (lf 16643981317)) (node (lf 10404368998033204142098) (lf 42336097181763) (lf 1117024664621465768) (lf 10201284632)) (node (lf 810742502202318980) (lf 7315497029) (lf 140754200363224) (lf 123159530176596))) (node (node (lf 1368199) (lf 11216124826914795126800) (lf 14899789974) (lf 3277139)) (node (lf 83418980732527781374738436) (lf 33539064504365) (lf 123710025179297) (lf 14227767303)) (node (lf 14832607389) (lf 56629748359235) (lf 7584194605) (lf 131952670539816)) (node (lf 127005338443943) (lf 7449747535) (lf 7382745150) (lf 136354877866086))) (node (node (lf 1417361) (lf 3691405347) (lf 136903762026649) (lf 1089543)) (node (lf 10256632915856606773254) (lf 4228309039) (lf 7181492323) (lf 11275477032)) (node (lf 53328528777241) (lf 43985364631620) (lf 7449927727) (lf 116560447045686)) (node (lf 252227970163572744) (lf 62128917192783) (lf 3227907) (lf 252227970163572744))) (node (node (lf 1302663) (lf 1499191) (lf 51133398294557) (lf 1572869)) (node (lf 88520954929301) (lf 1153027620231151776) (lf 130857454854310) (lf 15033573472)) (node (lf 93469629776035) (lf 8560262142083443753096) (lf 141303419347177) (lf 13423345736)) (node (lf 11678351531) (lf 132506252353737) (lf 3326223) (lf 11678351531))))) (node (node (node (node (lf 286739) (lf 7315267629) (lf 6107603027) (lf 3277079)) (node (lf 1695919) (lf 279253416822489110) (lf 15101305045) (lf 14228168788)) (node (lf 119307280490633) (lf 4765294659) (lf 136905372803303) (lf 16107044881)) (node (lf 29140078370853) (lf 12175328513094859710530) (lf 9445818464107210014928) (lf 1572970))) (node (node (lf 565253) (lf 4228243495) (lf 990910679573102740) (lf 3277117)) (node (lf 3025491222364862709779) (lf 66524279021593) (lf 123160269275294) (lf 11274616839)) (node (lf 4093878299) (lf 5167980613) (lf 61030076801099) (lf 136349643374616)) (node (lf 56628003282983) (lf 14027432133) (lf 2105565) (lf 15033172058))) (node (node (lf 79791760533807327459983364) (lf 106114751766697) (lf 15101272265) (lf 3318163)) (node (lf 99516339658901) (lf 12953559221) (lf 123709890896033) (lf 15435874311)) (node (lf 4228112411) (lf 127007083520195) (lf 1957999) (lf 109963242962996)) (node (lf 127005875364007) (lf 7449862223) (lf 17248952545) (lf 127005875364007))) (node (node (lf 1679517) (lf 33538661720085) (lf 52232909905995) (lf 1187973)) (node (lf 10671562903) (lf 105565935485086) (lf 7248560164) (lf 475153)) (node (lf 106113677893785) (lf 43985364615176) (lf 131407076245678) (lf 131953610063926)) (node (lf 1044931881915957412) (lf 101553310987325458780586000) (lf 3178765) (lf 1044931881915957412)))) (node (node (node (lf 1597573) (lf 12685025453) (lf 6107586579) (lf 3211553)) (node (lf 270353) (lf 12282282134) (lf 14832804045) (lf 15033475168)) (node (lf 972861642219094152) (lf 5033746499) (lf 136904835915945) (lf 92369177608216)) (node (lf 88253503491431971867082756) (lf 5436448843) (lf 9445818464106941382832) (lf 13422510152))) (node (node (lf 1613957) (lf 12819243183) (lf 14967054487) (lf 3227975)) (node (lf 29138736029715) (lf 34638576115739) (lf 53332622934096) (lf 12214255623)) (node (lf 6241361941) (lf 112713432342723) (lf 486447590205374506) (lf 12886278184)) (node (lf 88858040197222780681601030) (lf 15906480325) (lf 17248788669) (lf 16643981402))) (node (node (lf 7379454313395251101828) (lf 8855234388183685070992) (lf 14564270233) (lf 3285391)) (node (lf 6641530511650192507012) (lf 12685058205) (lf 9445746397716005126304) (lf 16107044871)) (node (lf 12819112095) (lf 13893165251) (lf 7584211047) (lf 126455917625396)) (node (lf 1384489) (lf 16040730831) (lf 141303956250817) (lf 1384489))) (node (node (lf 385041) (lf 270246767524872212) (lf 423388948615217178) (lf 11275378728)) (node (lf 12282224791) (lf 106115691323553) (lf 60480052543558) (lf 13422362641)) (node (lf 8264866511433774596240) (lf 128107132035271) (lf 508967238280806448) (lf 14227767354)) (node (lf 1044931881915941000) (lf 132505178595533) (lf 3293453) (lf 1044931881915941000)))) (node (node (node (lf 1335443) (lf 15906349229) (lf 50583239802948) (lf 3227943)) (node (lf 1319057) (lf 31339772813337) (lf 6510338139) (lf 1089642)) (node (lf 50031738740763) (lf 13624713411) (lf 132506789159081) (lf 12886147096)) (node (lf 774711505958748292) (lf 5436448837) (lf 679987) (lf 131954818023496))) (node (node (lf 581639) (lf 16040583343) (lf 14899937430) (lf 3178833)) (node (lf 46731190542357) (lf 270248416591036442) (lf 123710025212121) (lf 1572871)) (node (lf 14832378013) (lf 918844288368394372) (lf 7315742797) (lf 123156577386536)) (node (lf 100616656707747) (lf 5436465227) (lf 901214) (lf 136354475212896))) (node (node (lf 237573) (lf 3557187619) (lf 123709622493337) (lf 3187075)) (node (lf 30238247673875) (lf 4228341815) (lf 876643) (lf 10200743953)) (node (lf 14966579351) (lf 8486430125394151096454) (lf 7449960527) (lf 12214288438)) (node (lf 216195324652584968) (lf 16040845519) (lf 3187075) (lf 216195324652584968))) (node (node (lf 1302673) (lf 12148048020) (lf 53332555817037) (lf 12214902838)) (node (lf 252215324504653832) (lf 141300197728417) (lf 131407277777063) (lf 737297)) (node (lf 2886000675) (lf 8560226109437932765320) (lf 132507192107217) (lf 868410)) (node (lf 10994520702001000833058) (lf 123709085556937) (lf 3244303) (lf 10994520702001000833058)))) (node (node (node (lf 1089541) (lf 7449485359) (lf 121510599237781) (lf 3178801)) (node (lf 1812111379) (lf 66524279136281) (lf 6376087583) (lf 16644087928)) (node (lf 10604478619) (lf 4899512387) (lf 1117024664621220008) (lf 123155503644696)) (node (lf 1368103) (lf 7315628109) (lf 17181909224) (lf 126458065109076))) (node (node (lf 1630343) (lf 11216124826914660876304) (lf 15101272277) (lf 3342675)) (node (lf 99516071190675) (lf 33539064504349) (lf 123710025113761) (lf 14228185172)) (node (lf 1302559) (lf 56630151028807) (lf 13429734148749316948012) (lf 136350717116456)) (node (lf 127005875314855) (lf 6375989323) (lf 7382745150) (lf 16107044970))) (node (node (lf 1679505) (lf 3959840803) (lf 123709622395033) (lf 1106053)) (node (lf 87421443301523) (lf 4228309023) (lf 7181459523) (lf 12080021521)) (node (lf 10625473221738958618640) (lf 360328107062231048) (lf 110620845065368920025317422) (lf 12214550582)) (node (lf 97318121824421) (lf 53331750395977) (lf 3350935) (lf 97318121824421))) (node (node (lf 1433735) (lf 34638441930791) (lf 53332555767885) (lf 1572997)) (node (lf 119307280507029) (lf 9445602264933595480224) (lf 1071984270166769830) (lf 15435874321)) (node (lf 1351717) (lf 58829979623499) (lf 132507057856721) (lf 14228652116)) (node (lf 11678343330) (lf 8265082710607389065360) (lf 3195157) (lf 11678343330))))) (node (node (node (node (lf 9518817198302440767492) (lf 7315234853) (lf 5704933443) (lf 3195163)) (node (lf 927837191354318982) (lf 105015642742935) (lf 123709890928797) (lf 737285)) (node (lf 720660063086346376) (lf 5033730115) (lf 132506789404873) (lf 16107315312)) (node (lf 3020234789) (lf 113813212455107) (lf 9445818464107210014896) (lf 16107700336))) (node (node (lf 1122437) (lf 7449468967) (lf 120960776315028) (lf 3277119)) (node (lf 10134659219) (lf 34638710399019) (lf 1843297) (lf 11275395112)) (node (lf 2214830101) (lf 5704851525) (lf 61030076801067) (lf 98967321215016)) (node (lf 56628540153895) (lf 14832771277) (lf 1941725) (lf 15435874394))) (node (node (lf 110512261243017) (lf 132503030833321) (lf 16711950553) (lf 3342687)) (node (lf 117108525703317) (lf 12953559213) (lf 9445746397716005191888) (lf 15436144742)) (node (lf 6375596055) (lf 13893181639) (lf 62129856929895) (lf 116560312827956)) (node (lf 6715398561535624495238) (lf 14027448523) (lf 17248952513) (lf 6715398561535624495238))) (node (node (lf 1679533) (lf 270246767524986916) (lf 52232909905947) (lf 10200743941)) (node (lf 12282175639) (lf 105015575691422) (lf 6577225764) (lf 1187898)) (node (lf 123708011454621) (lf 114912455614661) (lf 1974385) (lf 136351656640566)) (node (lf 8560081976655523119240) (lf 101553901283135817486237712) (lf 3195149) (lf 8560081976655523119240)))) (node (node (node (lf 1204359) (lf 15906250925) (lf 12470404363979179180050) (lf 3277089)) (node (lf 401425) (lf 104465886920854) (lf 14832803997) (lf 15435874309)) (node (lf 972865490711134344) (lf 5570617411) (lf 128108608430249) (lf 98966247473176)) (node (lf 99517145063587) (lf 5167996997) (lf 9445818463007429755056) (lf 123158724870216))) (node (node (lf 73735) (lf 16040452267) (lf 14564253847) (lf 3195211)) (node (lf 46730922074131) (lf 34638576050203) (lf 53332622934048) (lf 12214919222)) (node (lf 6241624093) (lf 117111478853827) (lf 495454789460115498) (lf 109962437656616)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 15906611389) (lf 126458870415456))) (node (node (lf 237585) (lf 8855301943827497320592) (lf 16711884953) (lf 3309935)) (node (lf 7822122132367603810436) (lf 1564735) (lf 9445746397715736690848) (lf 16107233392)) (node (lf 14966595743) (lf 127007486173379) (lf 7584211023) (lf 12080463924)) (node (lf 22542605918217) (lf 14966972619) (lf 141303956119745) (lf 22542605918217))) (node (node (lf 647185) (lf 103915996881045) (lf 423388398255423514) (lf 12080021509)) (node (lf 6715326495144419672198) (lf 141300197744817) (lf 60480052543526) (lf 13422960712)) (node (lf 1335331) (lf 128107132035269) (lf 62129789599792) (lf 737338)) (node (lf 58827831877675) (lf 123709085573321) (lf 3326221) (lf 58827831877675)))) (node (node (node (lf 1597587) (lf 8707709976289488486564) (lf 50583239802900) (lf 3162411)) (node (lf 1450129) (lf 66524279136309) (lf 6510338127) (lf 16107044869)) (node (lf 50031738707987) (lf 111063963566275) (lf 136904835670185) (lf 109961363914776)) (node (lf 810740302977712260) (lf 7315529805) (lf 6577340466) (lf 136352864600136))) (node (node (lf 1122439) (lf 1450033) (lf 14497136790) (lf 3342673)) (node (lf 46732801155093) (lf 279255615845777434) (lf 141302345490653) (lf 1572999)) (node (lf 12684861589) (lf 954875284410613892) (lf 7315742765) (lf 126455112319016)) (node (lf 127004935774371) (lf 5436465223) (lf 901182) (lf 15435907174))) (node (node (lf 9887797121271134814212) (lf 3557187603) (lf 136903762026697) (lf 3219847)) (node (lf 30238650343447) (lf 4228341807) (lf 811075) (lf 10201735192)) (node (lf 14966841503) (lf 1646665) (lf 7449960495) (lf 12886392886)) (node (lf 252224121671548936) (lf 8781650092566125297862) (lf 3195139) (lf 252224121671548936))) (node (node (lf 1433745) (lf 103366241058964) (lf 53332555816989) (lf 475141)) (node (lf 252219172996694024) (lf 869299194305052832) (lf 131407143297191) (lf 1187930)) (node (lf 3615787041520735256611) (lf 8560262138234951729288) (lf 132507192107185) (lf 16107044922)) (node (lf 10994736874783114616866) (lf 132505178579145) (lf 3260687) (lf 10994736874783114616866)))) (node (node (node (lf 73733) (lf 3154468903) (lf 119311307415701) (lf 3211569)) (node (lf 5570207763) (lf 31339638497305) (lf 12913153249393756454942) (lf 1187847)) (node (lf 1286173) (lf 46734412128323) (lf 61030211084363) (lf 126454038577176)) (node (lf 30239321546787) (lf 14027432139) (lf 17181909208) (lf 14227947604))) (node (node (lf 1122313) (lf 132503030849709) (lf 14564368585) (lf 3178845)) (node (lf 117108257235091) (lf 1423171021246398492) (lf 123709890961617) (lf 737287)) (node (lf 4228128799) (lf 12027628456416746422278) (lf 16175177933) (lf 100067638165556)) (node (lf 100617059360931) (lf 7449731147) (lf 17249018097) (lf 16643981418))) (node (node (lf 1286277) (lf 3959840787) (lf 136904298930329) (lf 139269)) (node (lf 100615582834835) (lf 11732412989545260630046) (lf 7181459491) (lf 12080783412)) (node (lf 10625756950164884652048) (lf 360328107062231048) (lf 132507192058063) (lf 123157516910646)) (node (lf 128104984289447) (lf 62127843418185) (lf 3178761) (lf 128104984289447))) (node (node (lf 1695879) (lf 279253966913945638) (lf 53332555767837) (lf 13422362629)) (node (lf 119307280507017) (lf 1153027620231053472) (lf 127558852591782) (lf 15436226662)) (node (lf 29139809902627) (lf 58829979639883) (lf 132507057856689) (lf 1572954)) (node (lf 1417261) (lf 8855378520966094717072) (lf 3162391) (lf 1417261))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0e3ab82970e85 0x10da3e2c18f04e9 0x17cc03947c781ce 0x175c32b85f28f93) (w 0x6ac3e5c00700e6 0xc9c3c741a98352 0x1f361a584328357 0x18d23e7c2d50b6d)) (q (w 0x17923e8c5f10caa 0x1f4e02b85d30caa 0x174c00347d5800e 0x1f5e2ea80b10ba7) (w 0x179e02b85d90bcd 0x113421b45f38be6 0x1c0c587d28fb3 0x1f6e2eb80068fa7))) (q (q (w 0x9fa0d5c1ab0f35 0x2ac20b47dd834e 0x1c7405b874a8fbf 0x1f8e18c84e68fc3) (w 0x21a3f2c4d50a5d 0x14cc29547e7846a 0xf4c3f347e989aa 0x1fae22084348fcf)) (q (w 0x17642eb84d7000d 0x1fbe20285968fdb 0x139a3f8c4d309c9 0xa4c13547f3864e) (w 0xb1418047f584a2 0x1fe621f84368fef 0xa323fdc4050831 0x18b23fec19d01a6)))) (q (q (q (w 0xd2c27f462d8ca6 0x1fe61a587f88fff 0x9aa400c2cf051d 0x94c401c0230042) (w 0x201e2e1859c900b 0x139a30ac6530c29 0x94011880989a6 0xcf619e84ec9017)) (q (w 0x108a406c54d0b6d 0x170c2cf480f890a 0x204e16380689023 0xc0240ac54509f5) (w 0x124c2dc48178496 0xa3240dc4351033 0x12542dc481d837a 0x106c2398686903f))) (q (q (w 0x9401087fa9043 0x208e220859e8ff7 0x10ea412c4410b41 0x14342ce482786a2) (w 0x20ae19884229053 0xbea416c24b05fd 0xe1c18b482f858a 0x181e32b86069063)) (q (w 0x20ce2dc83c50b6d 0x13ca41ac3330845 0xd2c21c44f38aa6 0x20e62a08068906f) (w 0x16d241dc4930b69 0x125c25883bb8776 0x126c2aa85bc907b 0x21061188086907f))))) (q (q (q (q (w 0x19fa421c34b09f1 0x6f427d435d86ba 0x134c2a684ee8cff 0x13c626984f0908b) (w 0x1534423c4d309d9 0x20e629f88389093 0x1a3a425c53f0b1d 0x15642da480b9016)) (q (w 0x213e2a685b4909b 0x19ea428c25104d5 0xc4c1aa48538b86 0x214e429859e90ab) (w 0x1a0c01280211041 0x2086223868b0882 0x214a42bc5950831 0xf8c25848219042))) (q (q (w 0x1cc2ee85fa90a7 0xd722fdc6470bbb 0x10d421d843f0672 0x12ac254841b0d06) (w 0x94010801f0926 0x12a616a867686bb 0x1fec341843d1035 0x182c2ea8641093e)) (q (w 0xf141ae868b02be 0x197c25485b70b72 0x34c06b80f900aa 0x84410869b053a) (w 0xee41dd44a9803e 0x17fc32a860a8777 0x51c1ae80db02be 0x432c85b901f2)))) (q (q (q (w 0x15432f8021003e 0x19cc069828b059e 0x6f440540018952 0xa3400082a50cd6) (w 0x1a6c254867301a6 0x8442840019042 0x193431340558046 0xb7e03982df0bee)) (q (w 0x13ea1aec44f0b3d 0x70c14644a9833a 0x189e0ce85028957 0x13e2320c2cf0b71) (w 0xd1c21c46478abe 0x15142db46598942 0xd3e1a785030cbf 0xbe202ac29700a9))) (q (q (w 0x120c21148218496 0x21661a5843690a3 0x1fca42dc443086d 0xb14139485d8b22) (w 0x218622e84ce90bf 0xbf2431c169021d 0x1eb2432c14b02a6 0x10407c4867892a)) (q (w 0x15842c64869853e 0x21b61d5833690d7 0xebc437c48b00d1 0x191e1a9864690e3) (w 0x21ce0b3848b0995 0x21d62b081c109f5 0x7aa409c2c91025 0xe8419b4877837a)))))) (q (q (q (q (q (w 0x39c3ec4315862a 0x17e4322864e8743 0x138a327c0730aba 0x2dc13447d9864e) (w 0x174e2ea85d290f3 0x15a2eac0b7082d 0x34c21d45e58bca 0x21f62a984ee90f7)) (q (w 0x13bc43fc5530e05 0x25c04981e3033a 0x22060be870309aa 0xe0a441c0b304d1) (w 0xe4e297852b0726 0x7b2442c2510501 0x1bfc04b80930a12 0x7b2443c17d1102))) (q (q (w 0x22260be80970126 0x1bbc3ec843d0de5 0x1bfc26a88890a1e 0x17cc039488989c2) (w 0x176419087da8be7 0xf8c2a485688bb3 0xd2c1ba47db89c2 0x222e04c80930a1e)) (q (w 0x1bba2ebc6570bad 0x222437d888b0fb6 0x78a3edc3190dfe 0x1f6c3834889837a) (w 0x1f6e4408703110e 0x142427185330e0d 0x14cc271488789aa 0x171c2c7488b89aa)))) (q (q (q (w 0x138c04c80970a62 0x222c383888709aa 0x1bfc3ed87030dd6 0x16fc2ce47db9102) (w 0x14d419484e29103 0xb14375488789aa 0x1b7c0be8271111b 0x1f6e3ed86db0312)) (q (w 0x223e20384090fa9 0x1b7a448c5c50b61 0xe04237488d911a 0x25c04988889127) (w 0x22561f185689113 0x13b244bc2cf0b6d 0x135427248998aa6 0x22762a485b49137))) (q (q (w 0x13fa44fc5c90dd5 0x70c28148a18386 0x229615c82669147 0x1392453c3270829) (w 0x62413548a98a62 0x20260c488089157 0x1fda2d7c5af05f9 0x43a3fbc097012a)) (q (w 0x22be36b88ad81ce 0x22c625b87f70dd5 0x25404982a3115d 0x25404988ac915f) (w 0x22cc2ea86d69167 0x14942da48b388e2 0x94423485970e06 0x22c436f88b30dc6))))) (q (q (q (q (w 0x101425a849308e2 0x12b225ac6f70de6 0x2dc13548b187c6 0x22d622585a09167) (w 0x124245bc53109c5 0x12d602e8059096a 0x10a245cc1890fe1 0x39c42d48bb8632)) (q (w 0x22ee05588ba917b 0x1e403a84850949 0x32408844b5896a 0xa7436f86d70886) (w 0x22fe04a8093052e 0xb3c460c2b905ed 0x231606982809187 0x16d2463c2d50b71))) (q (q (w 0x16bc2c548c98aa6 0x232e2a2858a8b5f 0xb3c37585c70b5d 0x16d42dc87070a8a) (w 0x25c04a84711162 0x1bbc24a85af8132 0x1672466c6fb087e 0x233424848cf8a0a)) (q (w 0x233637b805900ba 0x226a2fac5f500e5 0x101445348d18a66 0x10f422286f30dde) (w 0x233637b8471119a 0x22be45f88af0dc5 0xbfa45fc4d30b2d 0x25c04a88d3859e)))) (q (q (q (w 0x235e462843491ab 0x1bdc24a887f0b69 0x236637f84850df6 0x10cc1a585af0ddd) (w 0x1bdc25a88d9092a 0x16be24286fb119a 0x16bc24885a5099d 0x25402c805d119a)) (q (w 0xd6a02ec4b50132 0xc9c20d435b864e 0x16be0ce82888b4b 0x1f32466c2cf1189) (w 0x17342cf48d9887e 0x2376129826691b7 0x237e014802d0855 0x1eda2f8c6550be1))) (q (q (w 0x10ea470c4d309aa 0x9443aa48e382a6 0xb421448e584a6 0xec42048e78052) (w 0x23a626987d89083 0xa2a475c3a907f9 0x33a071c2e301c6 0x23b613a8271026e)) (q (w 0x21ba172c15705c9 0x1234034486f8912 0x18c2a148ef891e 0x70c14848f180ca) (w 0x23d63e7875691e7 0x23de12c82d50565 0x163247cc1bd0511 0xbfa47dc5d107f6))))))) (q (q (q (q (q (q (w 0x145c45a48fd83be 0x23fe24a85b4916b 0x1f461f387d100e5 0x1e7c480c4951191) (w 0x14cc3cf49038f32 0x241e0558268920b 0x194c31549098572 0x165c187833e8c57)) (q (w 0x1a485c4d309da 0x59c17e45d78bae 0x243e24a889c921b 0x1632488c4470b3d) (w 0x138a489c5870752 0x19142f649158b22 0x4b413445ed80ae 0x245e24c85b8825b))) (q (q (w 0x2466114822704fd 0x13322f8c5f100e5 0x11c088491b87f2 0xd2c2228370923b) (w 0x247e023837886e3 0x24862c383cd0b1d 0x248e1ea83cb0b19 0xc02492c1650601)) (q (w 0x11c087492782ce 0xc5601683149253 0x6520cbc02b032d 0xac0cc41958056) (w 0xcd601683348333 0x72219bc02d066d 0xec0e541c98076 0x66e015819a8397)))) (q (q (q (w 0x71a127c097049d 0xe407741c78076 0x1f9e01e87e681df 0x12a0b6c09502d9) (w 0xdc024404b806e 0x5ae04a816a8093 0x342126c0970499 0xa406740d18052)) (q (w 0x33601480cc819f 0x10021ffc09907fd 0x2641fe44018132 0x100e04c840287fb) (w 0xd5201bc0370099 0xb4436404d807a 0x215601e885486ab 0x1fda436c09911d5))) (q (q (w 0x2441f348eb8b86 0xfa604883e887cf 0x112021c01f0085 0x2441f24045803e) (w 0xcae012832a87cb 0xcfa1a0c0350681 0xcc0d9433f806a 0x6c601981b08367)) (q (w 0x6ba0d6c0330359 0xc406d41af8066 0x636011818c81b7 0x2ea11cc08f0471) (w 0x2340af40bb8042 0x576046815c82bf 0x8ea11ec08f0479 0xc406c423b811e))))) (q (q (q (q (w 0x21ce2e4887281b3 0x6a2279c4db09e5 0x13543f741a98066 0x1e2ed80069257) (w 0x15a2edc5eb00ad 0x17bc02b45e98bd2 0x17ae2fb807280af 0x103a039c5f900e5)) (q (w 0x18e420745ef8c7a 0x103e31d840e8bef 0x185a2fcc6550bfd 0x19542fb45ff8caa) (w 0x17f632b85fc8bef 0x18ba30bc6570c31 0x194c2f146198cae 0x180e32986028bc7))) (q (q (w 0x1a308c6530c21 0x193431840078ca6 0x176e32685da8c5f 0x18ca2f5c64d0bd5) (w 0x191403946318c8a 0x15e314805680e7 0x6a01cc0390035 0xec00d407f80fe)) (q (w 0xf601e801a8077 0x6a03dc07b0035 0x1b0400d407d80fa 0x18ce359801a8c53) (w 0x6a31cc6a70035 0x1a8c00d463b8d8e 0x1916355801a8c7b 0x6a326c6cb0035)))) (q (q (q (w 0x1abc00d46538da6 0x195e35b801a8cab 0x6a351c6bd0035 0x3c043401b8d9e) (w 0x460088086801f 0x21a009c013010d 0xbc02140878cba 0x11601780448087)) (q (w 0x112021c08b0085 0x9c02540458116 0x12601380488097 0x21a01bc027006d) (w 0x1a2431440878cca 0x18ce33c86328c53 0x18ea31cc66d0c71 0x19a431e463b8d22))) (q (q (w 0x191633886448c7b 0x194a326c6950c99 0x19d432a46538d3a 0x195e33e86568cab) (w 0x6a32ec6850d45 0x142c2d0401b8d32 0x652351c4570ccb 0x1a9e13a82730422)) (q (w 0x1aae01e803b0a05 0x108a357c0eb0515 0xda359c4290272 0xa413a40378126) (w 0x135427146b78056 0x1d9444e87628d7b 0x231c3ab46c1918e 0x1b2e16a87568d8f)))))) (q (q (q (q (q (w 0x21f2363c6c70ed1 0xf3c1c446cf89b6 0xf401c84368713 0x1b4e28384f8879f) (w 0x21f63b388c70ef1 0x5ea0e0c1c10a05 0x5b2496c22f0466 0x1040ed492f829e)) (q (w 0xa6c3864931854a 0xa943884933853a 0x9ca499c9330e52 0x17ca49ac0cb0586) (w 0xde249bc3e107b6 0x9fa49cc3cb07a2 0x219c3da493b84b2 0x1c9c14b872890cf))) (q (q (w 0xa6c150873e927b 0xa843a1493d927a 0x11f42f9493f8e5a 0x1f2a4a0c4af107a) (w 0x1364256809d076a 0x105c235846909ae 0xb5c1dac4730b2e 0x19ac36c85b905b2)) (q (w 0x48423549438d4a 0xeec2f5860f02ba 0x101423984ad095e 0x2516305815c8243) (w 0x1b5438e81210e35 0x2dc45549478d42 0x252e19484149293 0x174c2f2894d88fa)))) (q (q (q (w 0x136405c80b10576 0x165c13588dd09ae 0x18bc307494f84a6 0x183a317c15d070a) (w 0x17d24a8c15d0bb6 0x94c2cb49538c06 0x624150894e92ab 0x1afc37a87330f5a)) (q (w 0x44314494f8d0e 0x1bde37b8013001e 0x12c24abc0d30515 0x166a4acc091011a) (w 0x115e22b895b8a16 0x167a4aec3e306c5 0x45c3ea445b88b6 0x1eac46787a692bf))) (q (q (w 0x25862da889d0aa6 0x17ca4b1c4d50b2d 0xaf44b2c2d905ae 0x16d42aa85350a6e) (w 0x14d42f349678b72 0xa024b4c4e50f92 0x11cc20b496b85aa 0x1e824b7c0b712db)) (q (w 0x1f2a4b8c79f113a 0x25ce206840b022a 0x99a4bac1a70d9d 0xa2a0c2c2bb030a) (w 0xf74256497781ce 0x110c211497988ea 0x6940d087ca92f7 0x13742058596834b))))) (q (q (q (q (w 0x25f6073843489bb 0x22ec135497f8886 0x11c423648bb89ce 0x147c15c82a90b62) (w 0x62427282670a62 0x2606150825309aa 0x9ac04f831d081d 0x6242f5859709ce)) (q (w 0x1afc37a878d09aa 0xb6416b85551302 0x94c20885b90b6a 0x62445d440f8542) (w 0x10fc150825309aa 0x17dc2f2440f881e 0x14d429b8309057a 0x139c133826b013e))) (q (q (w 0x13540c4859709ca 0x103c24a86870dea 0x103e12984110542 0x204170816d05f9) (w 0x67c10b876703fa 0x5bc0f98177032e 0x123c47780070492 0x1e243e085b10bd2)) (q (w 0x1a7438586d10e12 0x110422182b9057a 0x14c412988bb11ba 0x9427285370a6a) (w 0x65e0c484d509ce 0x10dc1e880e30949 0x1c9422180e712fe 0xa7c41187890ece)))) (q (q (q (w 0x27c0cb41fd8526 0x139c18481fd04d6 0x227426a82530b2e 0x17ca04fc40f0312) (w 0x166a0cbc6fd0d8a 0x208c3d641fd8882 0x27e207809f092a 0xa84272896711b9)) (q (w 0x16e2207c18909aa 0x155c2aa85f505b2 0x1ca2247c49511fe 0x7cc0bb459b918e) (w 0x103400381830bef 0x1354129859709ba 0x155c30a81b112cf 0x166c13d88ff091e))) (q (q (w 0x1a9433586d91202 0x27e04f8733092a 0x208c3df41b18e72 0xc161828340891f) (w 0x192a2cdc4950f51 0x1ea2325c53d00ae 0x22ec238859108d6 0x19ae13580ab084e)) (q (w 0x3dc2fa860301b5 0xcc17e8159107a 0x24c405681d7046e 0x1e4c3c287210082) (w 0x19ac221843f12b2 0xa8413382b904d6 0x1644235466b8312 0x2ac21388bb08e2)))))))) (q (q (q (q (q (q (q (w 0xe6c2f3483d84d6 0x21344c0c4e70f92 0x260e0c484d31172 0xb6416b82a90cd5) (w 0x99c2dc88c7059e 0x166c0c482a104a6 0x27e04f81b1091e 0x165c0d8c40d000d)) (q (w 0x224c003448f89ba 0x123c2ca825f055a 0x7cc2d78176891f 0x17d4247825d0302) (w 0xb6416b873f0aaa 0x16e446385b5059e 0x135436e86a90cde 0x1d243a784950e4e))) (q (q (w 0x8642f8409f813e 0x17a42f2893112ce 0x10fc29a871d0f1e 0x139424d849d0886) (w 0x1ec426a840f1176 0xa8446e82bd0576 0x62412988230f6a 0x1be439a87a50e96)) (q (w 0x27e04f86c30d16 0x1ccc24a84051285 0x1e72247c2530e62 0x11cc453459b8a0a) (w 0x174a449c4050cd7 0x25c24a1c4070812 0x16743cf85530b36 0x17544a3459b8b6a)))) (q (q (q (w 0x17522cec59f089e 0x259e2398947880a 0x166c20284730b39 0x166e2dc82d705b2) (w 0x21f44b389770e49 0x16e4167859b0f46 0x1eb44b087a88b37 0xd7438d459b8b36)) (q (w 0x21f619c88488b3b 0x22ce0c4829f1165 0x1eb424a82530b3a 0x166e2cd84950f32) (w 0x1bc4341840f0f3d 0x11d42f3440f8d76 0x103e207848e8b3b 0x14941c780b90c5d))) (q (q (w 0x105c257800300e2 0x4842cb8469082a 0x94c202847312ce 0xb5c16c89590b6a) (w 0x104c27340038b72 0x104e13580718b22 0x16641298189129e 0x103c00185258542)) (q (w 0x94c0c24003891e 0x179a207c2a1030b 0x1e62317c47f08fa 0x166c00184950a4a) (w 0x1c72001c09f091e 0xa7c247c59f089e 0x9ac05b848e8a4b 0x1cd40c4852504a6))))) (q (q (q (q (w 0x14962a487ce891f 0x27c001848f0f35 0x166e23c894a891f 0x2e405885d30bca) (w 0x103c13584d709b2 0x1b0c12981890b2e 0xa8420286f90d16 0x253e2a2883a9297)) (q (w 0x1e94247894b0f69 0x27c001879b0e6a 0xb5c15683b48007 0x125423585b9022a) (w 0x1b743a48473080a 0x1d1c3a5866f0d52 0x1e7a001c09f0006 0x624274409f9136))) (q (q (w 0x123e0c488dc876b 0x258626a855712d1 0x134c45c855b1301 0x14d429549698312) (w 0xf842b4497189aa 0xae424749818a72 0x261e0208364930b 0x2626009800f0075)) (q (w 0x9a24c5c14f05f9 0x263612982bd0172 0x13544c7c18909c9 0x264e1ae86689323) (w 0x26563c285490f0d 0x256a4cbc54d0f05 0xc9c274495b8896 0x266e1ae87209333)))) (q (q (q (w 0x18bc4cec3bb0959 0x267e305860d0be2 0xa0448c895301b1 0x101c18f841481b3) (w 0x10240588416863f 0x18bc18f800712a7 0x17c42fa87c90bca 0xc2e1858596863f)) (q (w 0x87610e822703a5 0x89e193885d0829 0x76a4d0c4d50f7d 0x75a4d1c08b011e) (w 0x7424d2c02f0066 0xf840ba80450476 0x46c25982b707ba 0x1794303862f02ba))) (q (q (w 0x1f242ef860b0c3a 0x125c10e831f0be2 0x200c2db85b90932 0x2dc0588185131a) (w 0x25020e8c25304d6 0x262210ec99f02ba 0x216218fc1c306a6 0x216607383dd889a)) (q (w 0x250605b825304d5 0x175a4cfc189053e 0x1ec2203c4070812 0x1ec24d3c7b30a92) (w 0x13640d949a98aa6 0x1fb626c87ec9357 0x165c273825d0bb1 0x141c42145d98fda)))))) (q (q (q (q (q (w 0x26be1938360935b 0x26c63a785490ea1 0x26724d9c4d50e9d 0x149c0fb499d892e) (w 0x149e150848e83ef 0x1f241dd815d0961 0x179c3e484970c1a 0x26d616b82d9030a)) (q (w 0x3d24dbc0e70219 0x6010801f0002 0x1eea00fc49312fd 0x1043c549b98aa6) (w 0x15602a86729377 0x26f636a80d301ed 0xd8a4dfc0110c71 0x28408d49c187be))) (q (q (w 0x49c4a2411b8286 0x25644ce84af0be2 0x4c0088644824f 0x10d20a1c6df001e) (w 0x9644b5494581a6 0xeec1e1836292d7 0xb6416b87c88787 0x1c542e387229387)) (q (w 0x271e4bb86a0938b 0x7424e4c2a11319 0x12ca0e8c2a10312 0x22aa4e5c091011a) (w 0xf842f349cd8156 0x5742e3860d0d9a 0x87425784ad0d6a 0xa8420789c9100a)))) (q (q (q (w 0x8762dc82d705b2 0x220a1f0c2531155 0x9aa441c253057a 0x26c45549cf82fe) (w 0xb543e780d90502 0x274e1b186ec93a3 0x80c111862f0f91 0x1ab2111c2b70566)) (q (w 0x24dc25849c7938e 0xaf409649d582ba 0xe741cc83b4825b 0x24dc25949d78bce) (w 0x183c2e3815d0f56 0x270c2f5877f0c5e 0x103c4e481d105ae 0x1ccc3cc87ad133e))) (q (q (w 0x125c34386bf0dea 0x8720aec4950932 0x1c2409041d192b2 0xb640e887ad0da2) (w 0x26d20e8c5b905ae 0x1afc37a87ad0542 0x11cc23f847d0d0e 0x9a20e8c5b903a2)) (q (w 0x94c4ea8127057a 0x16d42a785eb0c1e 0x49e2dc82d705b2 0x87635d86f10d06) (w 0x103c10e84770b39 0x171c3d0854f1386 0x1e8c3cc877d0542 0x74434186f10d76))))) (q (q (q (q (w 0x12b20e8c5b90b6a 0x270c2f3893708ea 0x103c3d0854f1106 0x1e8c3cc877d0b8e) (w 0x267c34186f10d76 0xb642da81d1053e 0x4820e8c5b905ae 0x1cc420284730baa)) (q (w 0x74436c86a50e66 0x5742dc82d905ae 0x25f43af41218006 0x252c3d2415d85aa) (w 0x4843da879b0e6a 0x27144bf87648243 0x8760c4896083a3 0x25fc15089d10eb9))) (q (q (w 0x272c35f87330e36 0x126424a849304a6 0x94c096459d892e 0x171c4bf86ca825b) (w 0x74616a89c503a2 0xa844a5c9cd084d 0x94c399871b0886 0x4842ce8471092a)) (q (w 0x267e0d3893a8b3b 0x26d63bd85c70f29 0x27263ab85c70ec9 0x270c11d803303b1) (w 0x1ae24e6c5e70c3e 0x257601a802f12ba 0x2b431f85f901b5 0x272c07c80f70902)))) (q (q (q (w 0xa8c04680530116 0x179c4c087aa8903 0x1afc3bf89c30b8e 0xc16a85b30902) (w 0x125c24c84950822 0x103c1518883100a 0x1b342e386b48903 0xd8c18283648bf3)) (q (w 0x2364316878d0082 0x154449b87a70bea 0x1dfc2e387ab0a9a 0x12042db86bf0dea) (w 0x124c0908003081e 0x201424b8499092a 0x1ccc2ce82a31106 0x2752182c867092a))) (q (q (w 0x49c2f5812d0c1e 0x153c2dc82d705b2 0x275c25641278b6a 0xb5c16c89371386) (w 0x2364362412d92b2 0x153c2a6812d12ba 0x201420785b50b72 0x1eaa240c2a11106)) (q (w 0x1ee22cec77f0b8e 0xb5c16c86cd1306 0x18fe15088050b72 0x1bac00881bf0511) (w 0x3ac1e7863f0b8e 0x10d41a3834301da 0x10fc46c88e70866 0xa84441840f059e))))))) (q (q (q (q (q (q (w 0x231c2dc89c912b2 0xf0c4bc89cc8c7f 0x167431f89b50082 0x201444189590902) (w 0xb5c2da8003081e 0x1ab2240c2a10b72 0x49a31fc6a112fe 0x2014207812792b2)) (q (w 0x74446382a10c7e 0x16e409080030902 0x6240eb41d1860a 0x18fe01780330903) (w 0x16d42dc854f025a 0xa844418805081e 0xf0e02083c2825b 0x1fe43dc85c70f05))) (q (q (w 0x12940aa83c3136a 0xece2da83b3109a 0xaa44b9817f11b9 0x12b41c6846908da) (w 0xecc4e185e708ea 0x256409685f90b3a 0xb5c20788051106 0x2722096c2a10b72)) (q (w 0xb3c46389c512ee 0xc140e8812d0b72 0x49a1c6c0030242 0x16e416788c7138e) (w 0xe34150840f100a 0xc1400181d1025a 0x227439c41278242 0x1cb42e3812d8e76)))) (q (q (q (w 0x49e1828003024e 0x1efa0e8c5550439 0x171c3e0821d913a 0xc18281270f12) (w 0x11ac1c8846e824f 0x1ecc44e87b0860b 0xe3600187810b8e 0x171c1a089c10f65)) (q (w 0x17d43c085e70c5a 0x1a2c36182d71386 0x7442db43918df2 0x220c3d884dd0722) (w 0x23643c78041081e 0x1a2c361825309d6 0xe463da82a10df2 0x21a407b80ad01b5))) (q (q (w 0x57c48583b38082 0x17ac301862d0c1e 0x94c16b85b30bea 0x220c13d86f90d86) (w 0xf0c4b485b68787 0x103c37c868b0d86 0xe443d782a11106 0x1e9424e849b0f6a)) (q (w 0xc6c1b043918926 0x179c21d85d70672 0x1f2406980d5033e 0x220c48c828104fe) (w 0x23643c78041081e 0x1be434586c304a6 0x1eba18dc7b50542 0xb543e7831b133e))))) (q (q (q (q (w 0x126c24e83910ebe 0x124c3da82a10f4a 0x1d7c0ae88d68637 0xc6c38e897f0886) (w 0x1ed4150838d0926 0xc09081270e6a 0x22743c2412184a6 0x5761e48400824f)) (q (w 0x1e1c3bf8495024d 0xc09085bf0b86 0xe3629987848637 0xa7c44181850bcd) (w 0xf0e4a4877c8723 0x1d5a2cec4070b2d 0x118433245f99276 0x201604889368ccb))) (q (q (w 0x1e02485c29f10f1 0x484001831b0b86 0xcae315832a8243 0x1f22315c443084d) (w 0x10fc21143918722 0x25a6055842a926f 0x1d0a4b9c4950e91 0x22743a749818242)) (q (w 0x171c3a8874b12e6 0x25ce09080031302 0x105a4c0c44d12f9 0x102404d80a10446) (w 0x26e12c828101b2 0x16da111c0e7051d 0x2b43f649b58aa2 0x62429c826b09ca)))) (q (q (q (w 0x13944d581d69383 0x25944e08539008a 0x103c0c4848f057a 0x270c2fa85e30c2a) (w 0x1ba435a854d0a9e 0x1e2449f87870cf6 0xd5c12985b50b92 0x16e416b82d505b2)) (q (w 0x1f3622287cc8bc7 0x26ae4e189c112c9 0x1e0a4e0c45d12f9 0x111446c843310fa) (w 0xa7c24982530786 0x270438a43c38f0e 0x17e24e0c4930d96 0x140c21c819d01ce))) (q (q (w 0x1c543c1845d0696 0x124c2db85450a9a 0xf0e3c383c31382 0xf0c2fcc2a10f11) (w 0x178e4b985e30b92 0xa84441815f0765 0x270628e84f88767 0x27160b484491159)) (q (w 0xf7c2b4839b130d 0xd8a4e3c5b312ca 0xe424e5c3bb0782 0xd8c07b83df0282) (w 0x10cc21a833901a6 0xe460208493087a 0x5042f5860f02bd 0xeca1efc0b710d2)))))) (q (q (q (q (q (w 0x153c2f586050c1e 0x231c2da82d905ae 0x1ba435a877b0b72 0x10d4251831e8c0b) (w 0x11240738291038a 0x15142a687831382 0x16e42da86c7059e 0x19f437586050e2a)) (q (w 0xc7e25387870f12 0x1dec02089cb138d 0x1df2302c6e90d6a 0x1ad43bd839107be) (w 0x20cc2db85510dd2 0x61440188830c0a 0x1e1c2fc8253094e 0xf7e224897c8723))) (q (q (w 0x181624986cb0e2a 0x183e4bf88d70ead 0x179c19184790829 0x1f24321849f080a) (w 0x25f43ab43238bd6 0x263419181470502 0x1544224860f0efa 0x1ba435a877b0e2a)) (q (w 0x200c30288330b6e 0x124c12984a7030a 0x17e418f87870722 0x25cc2f185c9063f) (w 0x1b340e887bc8723 0x61416c87050d2e 0x178e2da82a11106 0x204c43783f509a1)))) (q (q (q (w 0x5a422e82fb058e 0x1c1c16785e30e46 0x178e3e085b90d32 0x1144302c4851295) (w 0x1aec4d5460f84a6 0x6244d1826b016e 0x220c1298803030a 0x16d42a7860f053e)) (q (w 0x222a321c29f0b72 0x24dc3df88698632 0x190c4b948d7890a 0x123c15c82fa8c87) (w 0x252e150871902d2 0x2c44d285d91385 0x6244d1826b00e2 0xb3c2a7860f1296))) (q (q (w 0xa8440185b90b6a 0x14e41da460f84a6 0x1f5c2f2494b8652 0x94c0c2898d04d6) (w 0x190c307821c830b 0xe444b985e312e6 0xc6440487b8843b 0x178e242893711b2)) (q (w 0x76c0eb82190475 0x178430f80450c1f 0x2dc03880b10bb2 0x178c3d0818904d6) (w 0x1b341ab8253081e 0x124c3e082a10d2e 0x190e2a485b68bc7 0x11443ebc485084d))))) (q (q (q (q (w 0x2694468879e934b 0x94c0c4826b0156 0x26426749a58542 0xcc0c249ab812a) (w 0x11426b84d903ae 0x2dc03885e10b2e 0x252c4d1826b0bce 0x25cc4d2898d0312)) (q (w 0x103c129880306ae 0x258c3df40458542 0x235c3d189a5880a 0x8742f180450f5a) (w 0x1e1a022c25312e6 0x17e41e18127824e 0x612022c973008a 0x11e40c2c4d709b2))) (q (q (w 0x1f5c3d082270fe6 0x1c1434b86cd0f56 0x94c0c4826b0156 0x2dc3d0421d8542) (w 0x874224843d0e46 0x1e54150818904d6 0x134210ec2530f82 0x26ac04a8099096a)) (q (w 0x182c30183b28787 0x27142f885f50e42 0x1e4c36086c90e02 0xb6444e88c7094e) (w 0x16d42a785b905ae 0x22744b987bf006e 0x12d60b482fa8767 0x222a2f1c1891345)))) (q (q (q (w 0xb5c4da45f9864e 0x182e4c683228c07 0x235e048808f0add 0x2ac4d5c43d084d) (w 0x12140c489c184d6 0x165a4e3c2a104a6 0x252c1358071030a 0x200c35c878b0312)) (q (w 0xc941da418584a6 0x1f2415e85e70a72 0x94c40186bb091e 0x182c15085e3081e) (w 0x129c1e287a9093a 0x180c20782531006 0xa844e3863f0bc6 0x272e4e3879e8c17))) (q (q (w 0xc8c1dd83c106b5 0x94c40184a7131a 0xb644e5840f0542 0x271c0c2860b0b6e) (w 0xa8431f85e30c06 0x123c15387e8830b 0x3ac06643238542 0x10f443987d7086a)) (q (w 0x152419185b68c17 0x5c19a4185830a 0x108c0b480cd074a 0x21cc26584c70fae) (w 0x1fca191c485087a 0x1e8c0c487bf09aa 0x124c0c287970646 0x25cc10e89730766))))))))) (q (q (q (q (q (q (q (q (w 0x11418f80450722 0x12844c4404592e6 0x182c39441858946 0x1ce40b485490f9e) (w 0x8762e484850996 0x1ce218fc63507c9 0x874398840512c6 0x4b424984450e66)) (q (w 0x1144b9873b04a6 0xc9c4458738843b 0x4b424983230e62 0x25cc2e4821d0e5e) (w 0x11439680450e76 0x4b6229859e808b 0x234210ec5cf1221 0xf2c1ff43238312))) (q (q (w 0x127a1c8c4cb09a2 0x17042cf43b38bf6 0x1144b983e5888e 0x114e0b484ca808b) (w 0x109224fc90b0e49 0x57c07944258fc6 0x36e300860d01b6 0x74a0afc5910849)) (q (w 0x187c0d9c1b30476 0x165c3f684d90c26 0x57e2b3848502be 0x57a1f0c2a107c1) (w 0x2ac05682651306 0xb64129879907c2 0xaf415082d705aa 0x10943cf415f8576)))) (q (q (q (w 0x11c41f080ab04ca 0xefc237846d0b22 0x9962da82a90aaa 0xdf4296839d08d9) (w 0x5fc0bb81a50aba 0x1644206840b0bae 0x25942ee8651060a 0x94c0af82651386)) (q (w 0xaf416b82d90ace 0x16d415382a90576 0x16d42aa87a882bf 0x159c4c1855c82ef) (w 0x7442ee86510b6a 0xb5c16c82bd0b6a 0x171425a417f8576 0x5fa0d2c7190efa))) (q (q (w 0x2ac212417782ee 0x1644238818904d6 0xa841df846f08da 0x2ec4e785d682ff) (w 0x17f4182840d0816 0x5dc0bf89c312ca 0xaec15e82a104a6 0x57c0d285b50552)) (q (w 0x134205dc2cf0572 0x57e09882fd0b02 0x12142d88839084e 0x1a7c35d86b50b8a) (w 0xa8440141778cb6 0x94c15c81770176 0x1144b9848f059e 0x62441e40bb8542))))) (q (q (q (q (w 0x123c15082530552 0xa8405d86f10dea 0x5de12986048177 0x25c44b2417f8542) (w 0x16cc3cc879f0936 0x99634186bb0de2 0x123c15e82bb054e 0x25cc15080bb02fe)) (q (w 0x16c40af88388177 0x29c066415f8b8a 0x13440b4828b02ff 0x57c40982c907f2) (w 0x1e242e28485084e 0x1a7438587a30ece 0xb3c02289730176 0x101423540bb85aa))) (q (q (w 0x136426981b282bf 0x17642cb86130c3e 0x9ac31f80b100e2 0xa8412981891006) (w 0xb542b382bb00e3 0x6ce150848f05ae 0x1342154c1690221 0xa844c2430587f2)) (q (w 0x12d4459872487c3 0x5a424f44258b8a 0x204c24483f909a2 0x1e242e284250572) (w 0x2ec0d9869d0e16 0xb3c022825312e6 0x744215879e8177 0x268c31f83190156)))) (q (q (q (w 0x16d40c484e904d6 0x94c401840f05b2 0x25a20d9c2a11106 0x13a4132826b0632) (w 0x94c15381b30312 0x123c1508883081e 0x264439041b38542 0x14c40d981a508aa)) (q (w 0x6962e282cf0b62 0xbf40e8c24910dd 0x1214261805d0d0a 0x6962e282cf034a) (w 0x1c542d885310365 0x6943be8455090a 0x14c404f41a58b8a 0x103c03881a4813f))) (q (q (w 0x1c616b82d50ace 0x1e2421e84250f45 0x1c6167825300e2 0x1bb20d2c49b0b69) (w 0x6ce048808b06ca 0x10f43d189a50f59 0x2ec038825307c2 0x167a038c04512e6)) (q (w 0x59c17d40bb8b96 0x2ee22380ba84cb 0xf86022897300e2 0x2152212c3d310a9) (w 0x242a235c43707a2 0x126c426449f84a6 0x440098038896b 0x5de14f81768a5b)))))) (q (q (q (q (q (w 0x162a2aec333126d 0x124c2a284c703a2 0x62404f85b90b6e 0x17441e181770d0a) (w 0xa7c129894907f6 0x2b412b8268813f 0x7460de81e882ef 0x10ca2e5c43d0845)) (q (w 0x9542cb45d98882 0x60c3e945fb89b2 0x18060a7816a8bfb 0x1816272859304cd) (w 0x87e10f817503e9 0xb2e16582cd00d1 0x226a305c0c904e5 0xc843ea460d8316))) (q (q (w 0x5741bd46138652 0x13643ea415d86ee 0x164420c461f89ae 0xa401389b68ca3) (w 0x18ec40486388e5f 0x2c00485050a26 0x8ac12747d3801a 0x9c01581e903da)) (q (w 0x187c3f9406180c2 0x198c32d801d1296 0x92c0f6461f8312 0xbfa3f1c0270056) (w 0x24642db480982d2 0xb84147483d85b6 0x125c2da489b8372 0x101420b490b8a9e)))) (q (q (q (w 0x2423886291223 0x245a4a4c00d0016 0xb1413b491785b2 0xe0a4a5c0290056) (w 0x9c1544383860e 0x170c4c942a98052 0x25c622088e692d3 0x25a44b389838cba)) (q (w 0x191410e868d0d12 0x24005800d1296 0x25a624a86288d13 0x340058009118e) (w 0x1f243f6859c930b 0x5c40a3891901aa 0x16dc419828104fe 0x196c00e826b118e))) (q (q (w 0xa7416a82590cc6 0x243298645016e 0x5c64a5800d0016 0x2614346848511bd) (w 0x2c00481710cba 0x110c0864171801a 0x9c32e828101a6 0xa5c16a82590052)) (q (w 0x24006894b0c8a 0x20cc04d459d8016 0x196c00e89170b6e 0x41a04dc2d50cc6) (w 0x26c3468169118a 0x5c414b86690b3a 0x1a24329894b0c8a 0x2433c825905aa))))) (q (q (q (q (w 0xa4013800d0016 0x171c410409b8cea 0xafc2ed862482e3 0x101423885d4857f) (w 0x24006800b0c52 0x35c140459d8d0a 0x112433445db85ba 0xa040a385b88c4b)) (q (w 0x15542f8414785ba 0x2dc0c487f485bb 0x19d628987e28cb7 0x132a22fc45f0551) (w 0xeca344c0f302b2 0x16823fac5b91066 0x110c21445a18a1a 0x26e04d867c918b))) (q (q (w 0x194619386510fb1 0xbda1dbc3b707d1 0x8c40e4498582d2 0x264e116824e9323) (w 0x50609f81410b71 0x2712154c45d0551 0x19c24d2c09b004e 0x264c0f149b784ea)) (q (w 0x26da4c9c1bd11f2 0x195c4d2863d0546 0x3400580090056 0x252c33849a58052) (w 0x2c00482a30cae 0x25dc04d4671801a 0xb3c4b485b8938f 0x34005800912d3)))) (q (q (q (w 0x19c433489c71397 0x742338c9a50d1a 0x26c013802b0a1a 0x138c299864c83a3) (w 0x6c3408327134b 0x18ec26985130a2e 0x34004800b03a2 0x27363f1867c938f)) (q (w 0x271c4e6880700c1 0x18ca030c6710d3a 0x19a422f868d0636 0x18431c829f0cae) (w 0x19c434e86b70c8a 0x1860058009001a 0x26a18dc9cb0d19 0x191415186690e5e))) (q (q (w 0x19744b886530d6e 0x24006800b00c2 0x191415186690886 0x19744b886530d6e) (w 0x34005800900c2 0x117e1f9858480c3 0x1adc32283230c99 0x3400580090036)) (q (w 0xc7426b84e68ca7 0x19c626a864c8cd3 0x34005800909ce 0x110c397469d8312) (w 0x13c41ac81d692e3 0x271e2a985b686b3 0xd640ce8289059e 0x117c00143598136))))))) (q (q (q (q (q (q (w 0xb8c33c80870abe 0xe130809b05c2 0x248417f814b010d 0x6740e281d3046e) (w 0x1a44001828b0512 0x14c434a85c706b2 0x6240e686810136 0xc33884e48007)) (q (w 0x2c00481890d3a 0x194c030867d001a 0xe014802b136e 0x67431d88450035) (w 0xd660f481bd0fc6 0x2401580030cda 0x26c013800d0016 0x164c3f940038cfa))) (q (q (w 0x269222fc1891156 0x19d431d801b09a6 0x2c004800d03a2 0x14ec30f41d1864e) (w 0xed400d80b90162 0x2c00487d308be 0x74431c8327001a 0x2400686b70c8a)) (q (w 0x2c00489830016 0x1a0433e8061001a 0x25c404d41d18006 0x25cc2e388fc8c3f) (w 0x125445886790d32 0x5b446f862908e2 0x17c145828901da 0x187c35b86810136)))) (q (q (q (w 0x1a3400680090016 0x1a344b488e7087a 0x2433e88e7087a 0xe001800d0016) (w 0x106434680b70c49 0x19143148405092a 0x19f416785b91296 0xc9c006800b0012)) (q (w 0x179a30fc6810d0a 0x4a43f980db0316 0xe742c884090282 0x194420d841901e6) (w 0x9ec331801d016e 0x26dc19380610136 0x118c25380290056 0xa2c06980e70c7a))) (q (q (w 0x240e8809b0c3e 0xc342800d0016 0x1014314401d8d02 0x2c00480b70832) (w 0x18f44db8327001a 0xa4015801d0e5e 0x3400580090136 0xe34080030d0a)) (q (w 0xaa404d831b12ed 0xbfa00ec0030cfa 0xdcc04384bd0456 0xa2c14484310942) (w 0x190404d802d004e 0x12142ce402d8926 0xb8404383ef098e 0x344a586450136))))) (q (q (q (q (w 0x21e2e4800b0012 0x1a1405b89490d11 0x21c14580d30fae 0x18404d8029005a) (w 0x18f44a586450006 0x172400680090016 0xa600184450cfa 0x77c33c848f0c71)) (q (w 0xa2417d82ff0572 0x26c01482e302c6 0x24006894b0c8a 0x1724030801d0016) (w 0x3b414540298cfa 0xb633e809b05c6 0x25cc43c81df1181 0x10fc473408784a6))) (q (q (w 0xa2433c80870cba 0x18f44a586450136 0x5b400680090016 0x203431d405f80be) (w 0x25cc28a850f0036 0xb402f82cf0cf2 0xc030801d0052 0x2c004800d1296)) (q (w 0xac1ac40298cfa 0x9c006800b0012 0x2dc34240278136 0x1c404f826b08a2) (w 0x18e402289730312 0x18f433c8253004e 0x19140148807003a 0x3400580091296)))) (q (q (q (w 0xe001867d00c2 0x1332004c5090cfd 0xedc1b0400b8aea 0x117a006c041130e) (w 0x954135401d816e 0x6043ea40278306 0xc842fe4029830e 0x5d40d7402b8652)) (q (w 0x18ea02fc2b7005b 0x1862a2854d0d56 0xa3c32a82d50c65 0x16dc167803b0072) (w 0x6c001864d0a92 0xa5c128826680e3 0x26e14682e6810f 0xbe204fc13104e5))) (q (q (w 0x26e2e382c50136 0x92c124819504e1 0xec01c807d0136 0x26e00182c500f6) (w 0x27a06dc13502d9 0x26c038409f858a 0x186001806080e3 0xcd204dc20d049d)) (q (w 0xc03441d1875a 0x77e001881280d3 0x21c2127c0031071 0xc47642a98006) (w 0xd66001886e8637 0x1aaa204c00311dd 0xc01e445f8006 0xf3e00183ce807b)))))) (q (q (q (q (q (w 0x1fa01dc0030075 0xc01c407f8006 0x1ee001807a8073 0x262203ec00300f9) (w 0xc296459d8006 0x61600181848a5b 0x189a001c0030595 0xb543e7827f0a8a)) (q (w 0xfec2e884d08597 0x171c125858e8bcf 0x3c00986548bfb 0x13ea30fc6e30022) (w 0x131a312c5090376 0x1f42313c3fb08a2 0x267425681450452 0xca4193815f0b72))) (q (q (w 0x18a624a88ff082a 0x46431cc25d0b2d 0x1f2430480070fda 0x48c11485eb0bea) (w 0x16e41df8145013a 0x61208cc46902be 0x13e421984ff0ac2 0x8fc43545eb8032)) (q (w 0x55425b84a10c3e 0x121c3fc88d900d2 0xdc42f583ab06aa 0x141c1a5844507f6) (w 0x15844d6423f8dc6 0x23640aa84a10c3e 0x8ac2c444b78ff2 0xf5a280c5610a02)))) (q (q (q (w 0x10e2304c55f0942 0x187c25184c90296 0xc541d685010c12 0x8fc2f584b7066e) (w 0x1b8c1a5844506e2 0x6c211fc3fb0a0e 0x4ec03441b18816 0x1104211413b875e)) (q (w 0xb9c0418562862b 0x86c4da4371846a 0x140600b80ce896f 0x17ae14689910515) (w 0x161a304c5330a51 0x164c135461f8496 0x324213463d89ce 0x194612986e68c8b))) (q (q (w 0x194e234851f0b69 0xa8c43c80b710ad 0x9d4053831a8cab 0x198e29984e48cbb) (w 0x1bbc19386551119 0x10f422286d70de6 0x1742d882b90892 0x111c385466d8786)) (q (w 0x13a2336c3c30cda 0x1bcc37783270fb6 0x14c41e1843d088a 0x15a21e1c89f0cda) (w 0x16da336c3b9078a 0x42216dc55105b6 0x1b7a084c0ab01a6 0x19c605582690192))))) (q (q (q (q (w 0x7b40f581790331 0x19e60bc81948ceb 0x14c428887d90ddd 0x1c1c2e6858b0b1a) (w 0x26404b85450a9a 0x23542db84d30dd6 0x1b9a04cc6eb0b86 0x1d44758143008a)) (q (w 0x170c414807900ee 0x233c04c86ff0dd6 0x26437f86eb0b86 0x19f648a84148133) (w 0x332340c5c30dd5 0x1a044114685802e 0x261a04cc0990de6 0x1fda18ac3150632))) (q (q (w 0x134c27146818b46 0x14cc0be84e48d13 0x1c1c138868d89aa 0x1742d885c70e06) (w 0x1bac34086eb058a 0x19c4461828080bb 0x24c087811101a6 0x1b8c1288097012a)) (q (w 0x25404988ad115e 0x50c04c870b0dd6 0x1e403b807500ba 0xbdc46681068ce3) (w 0x21c13582b90156 0x94404b80950126 0x19c62218670810f 0xb3c37f887f0b6d)))) (q (q (q (w 0x25cc0cc828b1112 0x41c06886e7002a 0x24c02d805901ce 0x16602e83c3012a) (w 0x34c17b8909020d 0x67413f8283059e 0x5f40c486db03c6 0x25c04a8093010e)) (q (w 0x50c14b86eb0ca2 0x1e403b807500ba 0x16437180990e16 0x142438340598ce2) (w 0x1bfc371854f10ee 0x125c42688c70b6a 0xf0c37d80970126 0x180c05687ca810f))) (q (q (w 0x1c1c135866902de 0x14240be81990dde 0x198443b88890a1e 0x25c049808900b6) (w 0x16436b82a30d3e 0x1d402e814304a6 0x21c48b807900ee 0x1bec04c870b0dce)) (q (w 0x46c02f405b8786 0x1f242fa86070c2a 0xa0449d84951232 0x1b8c16a88c70f9e) (w 0x1a7c04486ff00b6 0x220c48b8253039a 0x1d402e81430546 0x16436b807900ee)))))))) (q (q (q (q (q (q (q (w 0x26438586e7010e 0x1bda02cc3c30df6 0x1dc03a8079092a 0x1c1a02dc3c30df6) (w 0xb3c2a682ff0b8e 0x25402d85b90b6a 0x1663758059012e 0xf0c02c81210dcd)) (q (w 0x1dc03a805d0286 0x944141405980f2 0x540bc831a80b7 0x17e0da828880bb) (w 0x213203ac0c904e9 0x542f54077892e 0x33203cc31b0cba 0x39c1464087802a))) (q (q (w 0x24e16a893a8113 0x210204ac0110b39 0x4422f409780b2 0x26602c800f0026) (w 0x4400780130cad 0x4c31d416f80b2 0xa0e02c8011001e 0x18921e1c43d0fad)) (q (w 0x136c44c459d8ac2 0x182626a86088c4b 0x1120cbc68f032d 0x8c015463b84c2) (w 0xa601180288057 0x18321f0c1cd07c1 0x984090460d8a6e 0x1160e680448243)))) (q (q (q (w 0xb2a1f0c26107c1 0x16404a42cb84b2 0x19460768434812b 0x7aa32bc2330129) (w 0x11c0f6465d808e 0x19a60a987e68cc3 0x10d2338c1b90511 0xe7c200468181ca)) (q (w 0x3c296439f878e 0x62439543c780b2 0x1d0412c873e8a5b 0x1a560e282888d23) (w 0x11a411483bf0c9d 0x25a1dfc5b90b6a 0xce4312464f87a2 0x1a760db81e88d33))) (q (q (w 0xa1234fc9730e81 0x16c2142c2d504b2 0x9241fc835903be 0x161602c85870b0a) (w 0xc02355c2590b2d 0x14542c746b78492 0x1b6e12c89628daf 0x1cfa36fc5d10c3d)) (q (w 0x145432e46e3853a 0x1b9e2a9874e8cbb 0x5aa375c3470865 0x153431446ef8262) (w 0x18a647f8473080a 0x1a9a379c50f0ffd 0x1bde00a828d014e 0x164241848700d1))))) (q (q (q (q (w 0xcdc03381988df7 0x3ba19bc017002a 0x1c0e21a86ff814e 0xa3427f866909f5) (w 0x4c4df466980b2 0x15cc005470780b2 0x10ec22680ee8017 0x31413945738866)) (q (w 0x133c1d383fe8e17 0x8440cc472f8996 0x1a602c80688f97 0x12a3e8c0590fcd) (w 0x164024404b80b2 0x77e02c81de8093 0xaa2127c059049d 0x1641ac42a980b2))) (q (q (w 0x102602c840886b3 0x3a009c0590025 0x164008400f80b2 0x61602c81848023) (w 0x4ea001c0590005 0xdf42f9405980b2 0x6962a781a48277 0x153e2688601098d)) (q (w 0x180638a829d0ead 0x25b23e9c0c700d1 0xb0403447d5880a 0x196404b42c18586) (w 0x224073897701c6 0x14242fe465988ba 0xb762ab82dc8fb7 0x1f8e22a86fb084d)))) (q (q (q (w 0x75a126c20b0499 0x1fb615287e78082 0x1fde152804101e9 0xc6c06780630329) (w 0x4c41ff84c88fff 0xedc1b2481380ca 0x4e406743b786c2 0xf5c1d283169073)) (q (w 0x4cc0b54387870e 0xd4c007803c87af 0x18442f4484186a2 0x157c2b083c68c23) (w 0x215e0088840909b 0x25c17083c70519 0x4c40b6486b85c6 0x21c620485b090df))) (q (q (w 0x23e243cc22d0b15 0x6f4284887f8cd2 0x22361a885029113 0x215a44cc1590961) (w 0x215e1a982e305c2 0x227e07682e30521 0x1bca456c3510079 0x1acc06648af837a)) (q (w 0x10fc37540cd8852 0x1bae22484348d67 0x2312460c11312bd 0x178402148c38192) (w 0xc0c982788bc3 0x32421383ab0812 0x191213cc4431186 0xfec43048c58886)))))) (q (q (q (q (q (w 0x23361d582c090c3 0x1c2a34ec18f0d39 0x10aa467c0690582 0x14240f548d5920e) (w 0xb8417f48df8496 0xe941d584d091cf 0xc162e8830491d7 0x23b616882d30f91)) (q (w 0x1ef2477c4d509cd 0x1efa47ec7b90d9e 0x238427349079372 0x245616082709213) (w 0x2454065819100d1 0x25262e8858a9233 0x162a4a5c0450ea5 0x1f0c3c4495f8b8e))) (q (q (w 0x25b6007801a92d3 0x25c63ba888b0eed 0xf1c075834d0079 0xf3a4c1c4350866) (w 0x1d324c3c013001e 0x10f44c146e78dce 0x262629687409307 0x1e0a4d2c5530b79)) (q (w 0x199a4dac785138e 0x252c39e40018002 0x9244af46678ef2 0x26de2e1835c9297) (w 0x21e24dcc08505cd 0x2a403d4879846a 0x26e20a8c15302a2 0x54c1e349b98106)))) (q (q (q (w 0x1ee42a987bc937f 0x15342a487b69397 0x540ca49cb9396 0x273e2a987ce939b) (w 0x1d6a4e8c2d50ec5 0x6fc1e349d585aa 0x275e14582890072 0xf3a348c8e50d21)) (q (w 0x16d21e7c437014e 0x7e40bd48e59396 0x27660c9827083f3 0x1d943a8829704d1) (w 0x1dcc463876093b7 0xa5c151871093bb 0x2786053803893bf 0x26604c81c108bd))) (q (q (w 0x6320e0c2590ecd 0x2dc20c418d8c22 0x15bc102856888bf 0x18464cb8786840b) (w 0xee01c803b051d 0x1d3a147c89d0eed 0x1d424cbc7750c76 0x1dd24f1c7770c76)) (q (w 0x132147c6c1051e 0x154c3c146c187a2 0x115432249e58f0a 0x184630885b493cf) (w 0x1ce24f4c493051d 0x162a4f5c7370aa6 0x1cb24f6c3cb07aa 0x27c63ab89ef8536))))) (q (q (q (q (w 0x27ce3a381890e61 0x1ce24fac9e50b69 0x1d3a4fbc6bd076a 0x1d6a4fbc9f70d7a) (w 0xbf24fcc731034e 0x187411d49fb898a 0x272c2db461d8be2 0x1cfc4ba872693fb)) (q (w 0xfa24ffc74f0e9a 0xd861b08363072a 0xfa615082a50e1d 0xd862ee863706c1) (w 0x17763a382970eb5 0x28063a282970eb1 0x1da206fc0df0071 0x30c2154a038d96))) (q (q (w 0x1dcc2a98774940b 0x2826435828a940f 0x282e1fd8445098d 0x21862e8816910c1) (w 0xc3e1e0830f067d 0x275a19fc3bd0705 0xd1c1a1886b0d5e 0xf0631a83e68707)) (q (w 0xec20c0c18103b5 0x25cc3b841db87ee 0x1c1e00787068763 0xc021f3c3e70959) (w 0x174440b49d782d2 0x105405c888e941b 0x94c3a5488f8836 0x1abc01d4a0f8ee2)))) (q (q (q (w 0x64c0f1403b80be 0x284e05b841a9423 0x165a50ac015019d 0xb1c2d844138826) (w 0x55c4c54a178a82 0x1a40c989149317 0x191622c8644922b 0x16c41808165049d)) (q (w 0xb843384a198b8e 0x4c409982729437 0x221614b8884943b 0x230c32288cd0c15) (w 0x23364ec80688c8b 0x105a47ac8f50ed1 0xb3c4fe4a1f8b2a 0x1d0415187129443))) (q (q (w 0x289615c85b09447 0xaa513c539111d 0x138420c402b8162 0x1794013826b1286) (w 0x59c2664a298a72 0x28b612282f69457 0x43e0a68153021d 0xaa517c8d10f0d)) (q (w 0xa4c3a9402b8172 0x28c62a9879e8527 0x1db2519c5530f25 0xa644cf49d593aa) (w 0x5f43f9499f85aa 0x28de19386bc946b 0x1a9a51aca3504e1 0x444b64a3993c2))))))) (q (q (q (q (q (q (w 0x28ee11881ca92db 0x66251ec0eb0bd5 0x1f7c1394a3f8032 0xa7c00e47df8b2a) (w 0x29063e7875e803b 0x290e2c7892107f9 0x1dec522c5331129 0x150a523c7810f0a)) (q (w 0x85402c4a498746 0xcfe1c7833e80b3 0x252a1c7c5c7142d 0x914508494b8a82) (w 0x16162e885849423 0x204a022c2610089 0x23c30e48138272 0x25862aa89608c3b))) (q (q (w 0x28a208cc0210231 0xb0c3854a178a76 0x1c2e25381208587 0x462514c0151479) (w 0x2e420b4119880a 0x292e0b082fe947b 0x11fe05c847f082d 0x247a425c3f71095)) (q (w 0x291248fc45d07f6 0x55c5254a4d8a8e 0x163443685869497 0x293e269878290db) (w 0x16ea0adc15b095d 0x4cc0b645bb859e 0xa32099c2ff05f2 0x14cc3b24a51812a)))) (q (q (q (w 0xe942004a538ec6 0x24b252ac37906ee 0xe421d4a578336 0x1c042f94a59807a) (w 0x1e722f9c6930d92 0xb840994a319462 0xe7c18b41338486 0x296e0988300873f)) (q (w 0x163a52ec2130331 0x28cc3c8420d841a 0x13ec1e984fe9467 0x13fc32b84f894bf) (w 0x29862a4879e8caf 0x298e009801114b1 0x13ea414c5c31051 0x299632b80970fa2))) (q (q (w 0x1e4a533c3670991 0x1e82534c7950a92 0x743ca4a6194c2 0x13e2535c7230e76) (w 0x42536c3d107aa 0x1ffc353487590ea 0x21fe0de887e8fff 0x15a227ec1bb09f9)) (q (w 0x84c2c44a6f8a66 0x114a123c24703da 0xe54256445388aa 0x1b8c38743998732) (w 0x178c36c458993be 0x143c27e46e38dba 0x29c626a895489fb 0x29ce3b489550e85))))) (q (q (q (q (w 0x1e5a53ac5f90ed5 0xc9c20c4a77864e 0x152e2a58a6e94f3 0x1d4253aca750ee9) (w 0x72a53dc765052e 0x298a53ec66102f2 0x12a413f4a63801e 0x1cb415287148953)) (q (w 0x3c008864c94ff 0xf1c528464d8026 0x25b6009896c94a3 0x182253bca770f45) (w 0x171431346098a92 0x2a0610980688c4f 0x2a0e1e683d5099d 0xa8c12b80ad04d5))) (q (q (w 0x63c0da81e8815b 0x6ec12081ea836b 0xb0451680688377 0x3141bc8377074a) (w 0x58403d891d068a 0x1a7422680dd02a6 0x210a06ec50f008e 0xf1c1a48379079a)) (q (w 0x11c28781bb01ba 0xb1413840dd889a 0x24721a4c18f068b 0x1a2062c0c502ca) (w 0x72c1b98a11065a 0x275a0e5c0850796 0xf1c25282410b92 0x39407380470396)))) (q (q (q (w 0xd2401c8343058a 0x113406e80c501c2 0xd2401c83430ae6 0x37607080e701ca) (w 0xddc1b98515073d 0xb1443188cd065a 0x2f4062834900e2 0x31602380dd021a)) (q (w 0x2f41a4834300e1 0x31406e8047021a 0x11c53e81ea818b 0x72e125865c81bb) (w 0x662062c44d0189 0x92c46f8661036e 0x1b4a196c047018a 0x91a1a1c3750af2))) (q (q (w 0xcdc1a184f706d6 0x54c22c810701a2 0x8445168301021e 0x2540b0832d00c6) (w 0x31412588df0cc2 0x1e1a04ac0470376 0x137c2cb410f8b86 0xcb612887ee848f)) (q (w 0x10da0adc47702b5 0x29c00b87eb0d82 0x7f2066c429019a 0xcd20fec5130b7e) (w 0x3bc2138017091a 0x21542ec40ef8dfe 0x1104077808302aa 0xcdc23587ea866f)))))) (q (q (q (q (q (w 0x272c52340cd819a 0x14342e085c30f0e 0x7f641181fd0a2e 0x1dca066c4410199) (w 0x3ba19bc7771092 0x3be21b843302aa 0x24ea0fec1fd1049 0x4e42d843438d96)) (q (w 0x32c1394349819e 0x16fc1b5c5b1049e 0x1a9c05387fe86eb 0x70c334828886ef) (w 0xf1e2a688fe873f 0x39442643cd8ec2 0xbda1eec3dd135a 0x4642da446b849a))) (q (q (w 0x101420a84170642 0x1ae4376849508e6 0xa2c0e183768233 0x256c08c43218512) (w 0x4662398405114e 0x29b432b8155086d 0x10c40aa865689bf 0x38443a803889ef)) (q (w 0x3861a8843501ca 0x145e12780cb0785 0x261a2b9c445106d 0x145447d45798022) (w 0x14541bc45c18496 0x3c52c45d987f6 0x20ec531465d8022 0x4400780610cc3)))) (q (q (q (w 0xb9c41640618026 0x17442bc84bb14a2 0x4c32e806112da 0x1842528a6280c3) (w 0x271a25dc16f00c3 0x1c40a1864d07c2 0x1c1c00780130022 0x4c00786330976)) (q (w 0xd82038c16f0022 0xe6420a41438082 0xa0c01e809882df 0x3c009801100e2) (w 0xafa007c6610a8a 0x9ac133812b0412 0x4e2fc87628023 0x1c5a01ec93914a9))) (q (q (w 0xeb42114071864e 0x16d411485b88133 0xcc02d86ac8257 0x11543eb405b8062) (w 0x9643f742298192 0x1da43bf828389aa 0x9e43be87570f0a 0x1d5c4f787c30c02)) (q (w 0x71e0bc81c6857f 0xd8622e80470bb1 0x38632380e10865 0x1c5428481430e59) (w 0x34c21a844909f6 0x124c19c8781033a 0x207c1a1896b0aae 0x51c36382cb1066))))) (q (q (q (q (w 0xafc37486b511ea 0x96450187850ace 0x1f3a0a1c7570ed2 0x1d5c3b481430a8a) (w 0x9fa0a1ca03136a 0xd2c28384ff033a 0x9640a1877b136a 0xafc3ab87691406)) (q (w 0x190c3c241438efe 0x1da436581430f0e 0x17240ef82fa8287 0x6160c2843a857f) (w 0xb2e2b0855f001d 0x3a1a1c12f142d 0x245203ec07f00fa 0x22b418b407f926a))) (q (q (w 0x1ee03d807c862f 0x1ea03ec86b11f1 0x92c0f243e1862e 0x23443d545618a12) (w 0x1f022ecc7a90af3 0x63c1f046338a92 0xebc50282c504e2 0xe8e03f83ad0746)) (q (w 0x118a1f0c15711c5 0x118e21d84350696 0x13543c983270f3d 0x5f428784e509d2) (w 0x23c450e881689d3 0xe8c1628273019e 0xdc427d464d8b46 0xdc618082fb03ba)))) (q (q (q (w 0x19760a689b914c9 0x77427d8a5f0ac5 0xdc432e82f90482 0x29c127881d09d2) (w 0x193442f82710182 0xb141d185310b46 0x29241d68316814f 0x84c0c7807b0a86)) (q (w 0xb1442f8271017a 0x9144eb40c1814e 0xc020eec0690922 0x4d450c431783c2) (w 0x92c2e3824f102e 0x29e05380c1058a 0x1e6a060c4950f1d 0x29b432b4135892a))) (q (q (w 0x84e109819486e3 0x10ca1d1c3a90a85 0x10cc250843709ee 0xf5a274c351075b) (w 0x174451543d785d6 0x156c16b85b689f7 0x158e50e816c8ab7 0x1e422d1c2cf11f1)) (w 0x3a326c7b91162 0x13640d7465782ae 0x1af89a6 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,10201006085),(1,13691756725),(3,14647012050793696116740),(4,1085498367583641769),(5,72846599242925462586622112),(6,831929559864841930209755471897),(7,13825851550),(8,2210970831215494112478684017459204),(9,819717260293251126),(13,1080970574069645424),(14,382846104058011673),(15,117110270533727),(19,30789882634260),(20,188186834760201105790816354310),(21,25692219556204164505796614),(22,10847144907794861588519),(27,13423149193),(28,106663500767378),(29,106665380077737),(30,594281344819665946943241633928),(33,145138219417609),(34,131945355190313),(36,11275534473),(37,13423018121),(38,1035941177416278210),(42,100063678734341),(43,15089778950057228369924),(44,15906611389),(45,100059316658183),(46,954862638013374616),(47,104465886945443),(48,927847637788729502),(52,13691617436),(56,900803494062628888),(57,14942214005766452543494),(58,117110136406169),(59,6913007695),(60,69521056871586679282237592),(61,13020446866),(62,1040444776573755561),(63,959378883769442473),(67,810737553594581141),(68,12282282137),(73,32439351566374),(74,596757225156414555084433989785),(75,113262516822174),(76,1067474072463122637),(77,1080969476370210990),(79,106115020103837),(83,1067480118233309353),(86,544964694386090003),(93,16712081633),(96,1008916274069856328),(98,905329640121639065),(102,75264118732661256527184024),(103,954848893111279762),(104,954862087519248530),(108,151098332143503642042877495923767377002502),(109,1008927823371681944),(110,574473698879455158262861996185),(111,873798943896707223),(112,8892375605650046779545),(113,106115154305177),(119,65289853472994166050308248),(132,7969714099904672096277),(135,141303956242544),(140,9445854489046608994389),(141,1270064574820999191),(144,123156577083445),(147,16107700318),(149,770095),(150,140754200305877),(153,633898146159757122523148566680),(154,1008922871139622996),(157,145655974592827369775372087065332959723524),(160,270367),(161,12886392953),(163,30790016974879),(168,873803341943267476),(173,436900847008587801),(174,594281344819634415148780257416),(175,423388948615307290),(181,864779649745649816),(182,1008894837821505688),(183,3579091739247865643085),(184,1085473625820594345),(187,270246767524782099),(191,810733705035440277),(192,252227970163564552),(194,8301926641564237709462),(198,1541591888941272553707278082113540),(202,94569275629730),(203,569483248557709473859642834972),(204,98967590576290),(205,98967590600869),(210,7584047183),(212,2089281327771555914135819929124868),(213,1008922878186094661),(214,10846928735012546469922),(215,1324112719359836199),(216,14647124667723489001476),(217,13422329873),(218,8560113508450185797768),(221,8560329687829772050568),(224,1116992771199557683),(227,819750800968704165),(228,1035923583082487970),(229,8892235973167320187033),(232,130305551278274),(237,72846488485888830205403332),(238,5192844092112787347067515016806553),(239,13691789501),(251,90069069184355891866329122),(252,788225053687054499),(254,16711852201),(258,62129789599789),(262,77380144848956864553525421),(265,130303403532450),(270,16711950529),(271,1342104577746755623),(273,104465886920857),(275,50583239729188),(276,123709353795737),(284,1369121227842879528),(285,1369155862660497452),(286,1369155862660481064),(287,8892371098750474960950),(291,58829375422499),(294,1080961229026295973),(295,16175177884),(306,9445746381771073093789),(316,117110136447129),(321,481935193612443703),(322,32439284318230),(327,16107618398),(329,9150395774467387613225),(340,130307229196460),(351,1013422079297962144),(352,112163139592373),(353,106115020071065),(357,132507192058014),(365,7583752239),(366,14352066847730554765318),(367,193137688850243785514731831302),(370,122608432963758),(386,72846082657525256110481568),(389,45084607799346),(391,1468225710895726663),(394,75263749797713804322480153),(395,77379849507372709350514848),(397,954862637811957906),(399,14315105791298295660616),(400,69823288358016634351583384),(401,62129588052009),(405,14647093138680357363778),(406,441402796966076469),(410,112163609419970),(411,131956830945338),(414,495452590436900937),(415,1486240109874995269),(416,1468229558850871362),(417,1260140482282957343528407238097326405056512004),(418,12953493668),(420,77379960273405543386882194),(423,1040445326463647806),(426,121510263562434),(428,15101305004),(429,46734613487686),(430,17181909145),(432,8892344063958369771673),(437,9445818454210061500597),(440,1044962122109862046),(442,9187564037178127777973),(443,7822234731155253559447),(449,905332939461943454),(451,8781650092016235233475),(452,14966939842),(454,12885827693),(455,132505916678317),(456,633897843965317322347101356192),(457,817073675336435017756311044138),(460,53332622811205),(463,127558852468899),(464,110514207645849),(465,131957301846188),(470,1044962122244227270),(472,123157383282784),(473,237713202851774099552966148102),(474,59378191736873),(475,101553901350688712183808008),(477,663631),(479,18611342128974990463307539328226426886),(480,14315177848892333588552),(481,15101239444),(483,62129319977051),(486,8486321991167492448310),(487,972886384183623829),(491,860291443482411160),(494,132506654941337),(495,123709957791897),(496,13289119903),(498,2040033),(499,831929559901816493596499083336),(500,810731503931039785),(510,1008921229322191048),(511,1080978823360118984),(512,1080987069898670284),(513,1080987069898653896),(515,14499523693536048365572),(516,14832804012),(519,544967994061987881),(521,3615944675205281366052),(530,1076486768202145989),(553,77379554490089514330497177),(555,1153058409308397769),(557,140754200207513),(559,382851052867067929),(561,74961924220797439194628246),(565,594269556538388458217621725344),(575,436895898602479645),(576,252230718942658568),(583,270248416993779753),(591,3136216740947416129561),(596,71939646596686239668559922),(597,127005875265686),(602,6912958543),(603,7583703087),(605,113261375987870),(622,58829979541554),(623,1044962122110009542),(628,1044962122244227267),(632,6912786470),(633,58830784872486),(635,1044962122109927575),(637,72846082666534654589804701),(638,8781690621113876734121),(640,954870333856481429),(651,1085497817425420469),(658,62129588101175),(659,544968544220520489),(662,92362869481509),(677,62129588273231),(679,633893310309008307953239031960),(685,6912696367),(686,120960574922953),(688,8892371081156141301924),(689,1008905833139126424),(697,1040455223880523926),(700,131948576718884),(706,8892402629997261234369),(708,819754098429468729),(717,50033483989069),(718,132506654728361),(720,136904701575337),(721,127005875314751),(722,50583239729172),(727,12752183335),(733,12818694238),(736,8892402623947866644649),(741,123709823819972),(745,14351864145614343290884),(746,414377900465627161),(747,14499438098204019703812),(748,16106864676),(749,252231819058208793),(750,7822239241349198676025),(752,215506963595273),(753,30789882683409),(754,14315015698961427202052),(755,72846082657525255842046112),(756,14610163604140780027908),(757,1035928530884771990),(758,14942204997467551956996),(759,15052948534298516406290),(760,14351918195407746891782),(761,32039412254162035220398108),(762,14610172612439680614406),(763,32342381502269645851492387),(764,62129588314185),(765,5503361059),(766,8892393620597372362921),(767,3186987),(768,864791194214801465),(769,7583785007),(770,486421748863377444),(771,3219739),(772,7584178250),(773,117110606307481),(774,7181082669),(775,91882494613610099357548552),(776,131956831944798),(777,1724175665335251888982071854546948),(778,3252519),(779,3219755),(780,3219787),(782,33852800861986789043453958),(783,77380144857966264442167465),(786,7181492294),(787,8892344075504718618825),(788,3800466178381506019334),(789,120960574496916),(790,3252551),(791,118780540864369113610452996),(792,3318091),(793,1117024657037189227),(796,53881573171235),(797,131952670105653),(798,306275564543836180),(799,30789882683399),(800,1564766),(801,7584178238),(802,959377234502000793),(803,132506722296015),(805,277331515939561721611654660100),(806,72544035579927663953559644),(807,1004412131129745566),(808,122060287697055),(809,4021872144912032161874),(810,4464494909193460293657),(811,122609372487854),(812,1013420430030463129),(813,382836208453361689),(815,1957950),(817,62129588420644),(818,136904701452441),(819,1117024661064188024),(821,436899197338927177),(822,62129655504975),(824,104465886994601),(826,8560099994902725992584),(828,94569275646117),(830,59379802611780),(831,1071984270166646953),(832,122060287500441),(834,878300893853974677),(836,7248601156),(838,11073888363),(840,12215287859),(842,127006345191599),(844,13355540583),(847,123157383282740),(849,136904701550793),(851,99517077930132),(853,53881573171255),(855,12752183443),(857,122060086567113),(859,9445818439364976681120),(862,7248633924),(871,7181492262),(875,77380144848943669944123561),(877,58829375496247),(879,72846562344937564031951017),(881,98967321247761),(883,126455917699124),(885,123709957546134),(887,864779649745617045),(889,127007083274406),(891,824258248886763667),(893,123709890928812),(895,819742003801809045),(897,8191327246312715518101),(901,92365486776373),(919,633897843965326329546490314912),(994,99517145047188),(995,118760544854169),(996,14462598659850004201478),(997,103915929772194),(998,127008694321353),(999,7382458423),(1000,131404995747998),(1001,959378882359926933),(1002,53332421550100),(1003,123709555384468),(1004,59380205264969),(1005,8892393620047616549033),(1006,3800308533151081578537),(1007,846776241922678835),(1008,8264952076524132671509),(1009,1013427025690697876),(1010,60480320782378),(1011,2693476858883266084889),(1012,62129789820970),(1014,4464440851153048338457),(1015,53882177364018),(1016,7248601124),(1017,53881774612516),(1018,29017540363932835590045702),(1019,4464440851152175808532),(1020,127007888842902),(1021,6107602949),(1022,12281241623),(1024,100616455241791),(1025,30789882757125),(1026,2292152470062705267505270049783812),(1027,16712007873),(1028,9445746381771072995481),(1029,1884165),(1030,7584145470),(1031,123709555384516),(1032,16711876801),(1033,594279229125663114352330514581),(1034,127558852329583),(1035,9445818439364976648352),(1036,1826878),(1037,14496743486),(1038,127005875314838),(1039,6510305342),(1040,9445818439365111021737),(1041,17181909205),(1043,127008492773526),(1044,136904701386921),(1045,990910679573176515),(1046,9445818439365110866080),(1047,1153027620231094432),(1048,932357836096700611),(1049,647230),(1050,990910679573176521),(1052,995412076083191954),(1054,30790016974895),(1055,58829979639870),(1056,1040440927007817886),(1058,7584145446),(1059,7382818886),(1061,9445818460806594502832),(1063,7584145502),(1064,1013428677710028996),(1065,508960090515644448),(1066,1035941177416278213),(1067,1040440928283123895),(1068,127007083389081),(1069,117111277166742),(1070,46734814814244),(1071,12953493652),(1072,8892344075503443386521),(1073,8302007716801951219848),(1074,9445602263833278406807),(1075,136354475212895),(1076,13221372011),(1077,113262651236535),(1078,633898146676441619514552549552),(1079,1008894837821472917),(1080,1153051261274652844),(1081,1013431976446140573),(1083,8560329682332281020552),(1084,9445818463005819003055),(1085,14899789847),(1086,13355589735),(1087,127558852468905),(1088,16712081640),(1089,265743167897444377),(1090,544969643463712790),(1091,7181344845),(1092,132506654793897),(1093,7584178244),(1094,130857387450534),(1095,15287846144530282596244116079808397316),(1096,1085497267669663932),(1097,53332421550153),(1098,508967238280945737),(1099,1564782),(1100,88517196365904),(1101,869295345141883030),(1102,7584178270),(1103,106115154362527),(1104,1044962120432017571),(1105,1071983718196240547),(1106,851211119455780900),(1107,50583239802953),(1108,15905603620),(1109,252230719546662932),(1110,127006948999314),(1111,127007083389097),(1112,508960090515800137),(1113,382835108740407321),(1114,16711753897),(1115,15905603652),(1116,59380540547113),(1117,65289853013548929068187684),(1118,117111277412505),(1119,6912884786),(1120,15121510078609214046209153087049875460),(1121,117111143178393),(1122,120960574726297),(1123,6308716599),(1124,7181492318),(1125,9445818463005818880111),(1127,918840439003775129),(1128,7584178212),(1129,1153027619291398207),(1130,66498779274518520949809202),(1131,7584202769),(1132,127008492921033),(1133,136905372664001),(1134,270248416993779748),(1135,8892371081156141301896),(1136,1884259),(1138,16108011614),(1139,9445602261084499468448),(1140,59380540809289),(1141,9445746394416463519904),(1142,118477608298068373619736582),(1143,7181205540),(1144,16108069021),(1145,1040435979809480854),(1147,32989308706842),(1148,127006345191593),(1150,131956831289382),(1151,7382769755),(1152,58830785093723),(1153,116555145551956),(1154,116555816738900),(1155,136354877866095),(1156,15435595812),(1157,7584096335),(1158,77379554359468630784475293),(1159,62129588412507),(1160,50583642480660),(1161,9445818464106941358256),(1163,6510043167),(1164,7859231815839272689813),(1165,77380144799411771899748512),(1167,72846340934452039373889689),(1168,9445818463007429746864),(1169,9445818460807802511536),(1170,9445602263833278390425),(1171,9445746381770938777757),(1172,7969898756287098986646),(1173,58829979689010),(1174,131403384914083),(1175,1008928922883293336),(1176,4464440855001540362265),(1177,819747501359702073),(1178,117110941851805),(1179,120960574890180),(1180,8560293671679284551816),(1181,279255616248537126),(1182,819754099503210553),(1183,864790095776915513),(1184,3136212235698521276441),(1185,14351949740946371952644),(1186,14899937303),(1187,414381199201837081),(1188,72846562344933714600403120),(1189,1085498366040219821),(1190,53332018872397),(1191,1958111),(1192,188180185373013794954013704196),(1193,50583239565331),(1194,53881573171253),(1195,12752183319),(1196,6510329873),(1197,140754200355017),(1198,109958746873863),(1199,8892402629995650359472),(1200,2251612398473254804894584372510724),(1201,7181320242),(1202,1582216135013560243774555336785924),(1203,436899197338689561),(1204,1116998272919437369),(1205,32439351566358),(1207,3579078224600491270169),(1208,16106684474),(1209,123157383282747),(1210,58830784749609),(1211,12752183449),(1212,436900847008981065),(1213,120960574849177),(1214,122060287697049),(1215,122060086370457),(1216,122059281064089),(1217,68010268667058955740266654),(1218,8301904132363603280025),(1220,98967321264165),(1221,9445737374571684036767),(1222,382838407678042141),(1223,59380205002793),(1224,1035932928931324066),(1225,594281041407439254392038260872),(1226,16107700335),(1227,131953476305002),(1228,59379332751396),(1229,140754199330840),(1230,6510313551),(1231,463903200903503897),(1232,16643981411),(1233,30789077336081),(1234,58830785069118),(1235,131956428628064),(1236,123152752238688),(1237,123709823819924),(1238,132507124949193),(1239,46734143701000),(1240,131953475838004),(1241,12080406580),(1243,16711688345),(1244,13893099702),(1245,7822320253360564019209),(1246,5608490272739909836808),(1247,113262516879511),(1248,68010194880012833792606244),(1249,14462598669197799194630),(1250,1013416031312617608),(1251,7181492286),(1252,141299458900022),(1253,16108011631),(1254,94569275629715),(1255,58830784782391),(1256,100062672183355),(1257,900763910636969992),(1258,116560447045695),(1259,9445746381770938777753),(1260,103366241132713),(1261,594266231623147861246057267220),(1262,126456051843166),(1263,819738703185780789),(1264,106663500767381),(1265,131953476305008),(1266,15436611695),(1267,1013430876733087897),(1268,16107954358),(1269,126455112392744),(1270,9445818463006825767088),(1272,864791195288543289),(1273,954862088324022309),(1274,15436611678),(1275,98967321673796),(1276,7822239234750920949799),(1277,633893310345870262656795377840),(1278,16108011582),(1279,1035927981934313524),(1280,7379517383580169338937),(1281,12886392895),(1283,15435948090),(1284,113262651170966),(1285,9445818456959444811977),(1286,8892344059559652171936),(1287,123157382692915),(1289,414377899526103065),(1290,954852741670437013),(1292,8892321541561515376793),(1293,106115154436265),(1294,12148023453),(1295,50583239548948),(1296,16108011711),(1297,810731503931047993),(1298,140753327849533),(1299,153825742445898908860540317077821078945796),(1300,126456119492755),(1303,131954281111588),(1304,126458065182804),(1305,126457259876424),(1306,846776242325332041),(1307,59380809244745),(1308,873797844787806359),(1309,1035932929870848162),(1310,414377900465627165),(1311,107214464712869),(1312,1008906379471880251),(1313,633898146602654643219580125360),(1314,508967238213836873),(1317,9445737374570878591129),(1318,508965588677959753),(1319,15436611683),(1321,131953610039350),(1323,8818354411384903893155),(1325,9445602263833278390421),(1326,130304208838818),(1327,127558852665510),(1328,131955623321684),(1330,1044962120968954014),(1331,557140121178950016089791701152),(1332,131954818015304),(1333,72542928631195542101860405),(1335,62129789821008),(1336,58829375496245),(1337,105565196664914),(1338,109958746775610),(1339,1117009269243183173),(1340,46734747705364),(1341,8855256909476933795897),(1343,864783497633407033),(1344,130305819451548),(1345,9445809449759787311264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2174433,get4 s2174433 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2174433 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa460a6814b0521 0x2b4136812f0c25 0x2dc151802709c2 0x19542ca8342815b) (w 0xa8c29d80ad0832 0x15fc18040ad816e 0x15fc52d827284db 0xd221a1c2c5049e)) (q (w 0xf4219426f84de 0xd262e485b0807b 0x1214448457f858a 0x1c603887188cab) (w 0x19760b4845d09a1 0x92412783590afd 0x171c16283010586 0x90c473466182d2))) (q (q (w 0x16c417489ec8cd3 0x1a7616386b685d3 0xfcc35bc44909a1 0x5a433480e3001e) (w 0x1a7634e835881c7 0x38e386816901c6 0x38c360c63b0e55 0x174436040e38e4e)) (q (w 0x24fc49e82a301c6 0x25cc39540e38e4e 0x52c2b140e381c6 0x4ca0a5c28b105e) (w 0x174418041338102 0xcfa363c1690d83 0x186c3188073093a 0x269219fc3bd03ea)))) (q (q (q (w 0x24ac3cd43bd85aa 0xe2318c7b10f4a 0x7438940e981d2 0x1ea365c2530eda) (w 0x743be40a98152 0x1c9a369c7150e86 0x1592383c72b04a6 0x1d1a38bc0830102)) (q (w 0x1e9a3e1c749080a 0x1c6c3b7875d133e 0x10741ba47eb8e66 0xdd62cf82c504e6) (w 0x3bc0aa86ff0851 0x208a077c433086e 0x16fc1ae41558b7e 0xd0c137831a883b))) (q (q (w 0x12441c7426f90be 0x1c6a18dc06700c6 0x1cc2214c719080a 0x1e2a3ffc733080a) (w 0x1e72412c78d080a 0x1e6241bc7a7080a 0x16544594135826a 0x6c40d085f69077)) (q (w 0x16542c8864b0bd2 0xc9410480b30eda 0x22e4273826704d6 0x20942ca85910ace) (w 0xa7c28288370a22 0x220428987ff0312 0x5543cc86bb0de2 0x1f0c14f88031076))))) (q (q (q (q (w 0x14142ca8a2904de 0x10a444085130ffe 0x2ce0aa85bf06ba 0x6243f981550efa) (w 0x209428987ff0b22 0x6860aa88810a22 0x1e40be885d0ef9 0xd7405981a10f86)) (q (w 0x144441285130b7e 0x2ce440850502aa 0xd7421482990fcd 0x144441287ff0b7e) (w 0x20dc05989f90eb6 0x55444085130a0a 0x5f41a289f28343 0x554289877d0342))) (q (q (w 0x144c3f541559102 0x101405988810a0a 0x26dc3bf40b382aa 0x2ce0aa84050166) (w 0x10442df835d0da5 0x1c9c22f870c82ab 0x16fc1ae832702aa 0x55644080b30a26)) (q (w 0x1d3439b801d0e3d 0x1da44cf8714803b 0x144c39687570f06 0x68620e88810a0a) (w 0x68403c817d1211 0x22042828513083a 0x1dec2088155064e 0x257a03cc8810a22)))) (q (q (q (w 0x259c3a241558486 0x104419380710f1a 0x1e34365874880e3 0x105403881aa8343) (w 0x10a624481de8413 0x9b222fc4c30d39 0x229c519426d8b52 0x82620882088bef)) (q (w 0x2cc288885f136e 0x9b42d884710176 0x192e03c85bf1102 0x33a365c9b700f1) (w 0x192c09c86cb1452 0x104428285130b62 0x16fc440807904da 0x7600e879084db))) (q (q (w 0x13be47085f709dd 0x1c1c50784730341 0x13bc2cb81a18822 0xe1a00ec01d11c2) (w 0x10bc01c800f0cbe 0x5ec44f82cf085a 0x740ce8289051a 0x167c05985111452)) (q (w 0x16fc33481fb0a0a 0x9b4162819b03be 0x2ec18d88810a26 0x1e44db841100f2) (w 0x138c03886308073 0x8242d881a10a62 0xa2414882eb01b6 0x144c1ae801d033a)))))) (q (q (q (q (q (w 0x16fc20880b30a22 0x220428288e100f2 0x33a00ec0390176 0x9c450e8103139a) (w 0xe400e82c510be 0x16fc2cf80bb0636 0x1e420888810a26 0x544db8838803b)) (q (w 0x167c22f831b032a 0xd0c2d8827304e2 0x104428985bf058a 0x165a00ac88100f2) (w 0x1c6348803991c2 0x2204282801d0166 0x2cc45f4015802a 0x3343ce401d8d22))) (q (q (w 0x22042888505003a 0x275449d401d802a 0x1c643b689f90532 0x220428987310eb6) (w 0x1e62df8823002a 0x1e0c05dc5bf06e9 0x141400e80790f3a 0x7620e80151102)) (q (w 0x16fc2cf84410ef9 0x3f41374079802a 0xc6c33c828d0dee 0xd0c2d8827108be) (w 0x144c42f80bb058a 0x1e42df859f1102 0x134c4aa401d803a 0x1d1c282879d0166)))) (q (q (q (w 0x543b6801d1102 0x562df859f0882 0x1bca00ec37f0275 0x14cc3d94079836e) (w 0x128c39740b38f62 0x36a05dc08302c6 0x33618082f9029a 0x33e4d38a410ee1)) (q (w 0x1eba06dc4410b41 0x10c447940fd9352 0x165a09dc6af115a 0xb34139417b84a2) (w 0x7ee24a86408343 0x43e227810f0b3d 0x932104c0c910bd 0xddc21a422d845a))) (q (q (w 0xc040b484c30972 0xd6410581930322 0x9b61628271090a 0x287a137c2530eed) (w 0x1d4442f84710156 0x9b2148c7a104de 0x194c29e426d8b92 0x139c32484950736)) (q (w 0x6c181800709ca 0x30c48c81ff0f56 0x1ecc148848d0812 0x1ddc12f825d04da) (w 0x164c366869708e2 0x9c40be885f0b2a 0x6e1378751058a 0x1392136c2ad0eed))))) (q (q (q (q (w 0x23fc136846f0a3e 0x16542c98495103e 0xb143de827102fa 0x1eac3d9826f0ea2) (w 0xa46454857e84db 0x9c40be801b04da 0x164c1378751058a 0x5a422e84c88037)) (q (w 0xc0411682fa84db 0x9be0b38390845b 0x121c4d581310721 0xd1c2268438855b) (w 0x5e00b80d086eb 0x1ea05ec0bd00f5 0x3ac03d40bf817e 0x1ee061807a81a3))) (q (q (w 0x10ca061c4850c4d 0x3ae1ff83c90942 0xe461a584450759 0xe6e2c885950825) (w 0xeb612b80b104d5 0x50624c8141095d 0x262c17e823500c1 0xaa427d816707aa)) (q (w 0x17042c78541049e 0x18612583fb0a2a 0xaa629d81871331 0xffe0c1839b0bf5) (w 0x1da2209c4611021 0x112c408421d843a 0x1074453876a883b 0x1dc43b68473080a)))) (q (q (q (w 0x10763b4876f043a 0xf1e3b983c70eed 0xf1c10ec21d0ee1 0x236c3b443c78ede) (w 0xf1c20ec41d0882 0x874239876e878f 0x1db406d83c6843b 0xf8c18a40db843a)) (q (w 0x11c406d872b0ed6 0x170c22d87130ee2 0x115c3b4821d0eda 0x1db41e387690b86) (w 0x10743bb40db843a 0x1db409680db81b6 0x173c3b4412d843a 0x1da206dc0db025a))) (q (q (w 0x1caa096c8230b86 0x201c3b4421d8646 0xf42d08048862b 0x112c4ad834b0b9e) (w 0xc9c06d8414807b 0xf1c18a850b0ed6 0x1dba06dc12d0eda 0x36c096876d080a)) (q (w 0x5a42e8882c81b7 0xc5629885b0825b 0x51a19ec5590679 0x1f1a1e3c29704a2) (w 0x2dc021441d8892 0xe741cb841b06ca 0x60c4a185df0bca 0x139c3ec81890316))))))) (q (q (q (q (q (q (w 0x10ca1cbc3270b22 0x1a21cec43d06a6 0xbec17c81670492 0x25da20dc5d10582) (w 0x11742f3442d90d6 0x113e073881c8873 0xdc222bc3a707f9 0xdc621b843301ca)) (q (w 0x36a123c25b048d 0x128c007425b92e6 0xa1c281445b8942 0xfc61f8800e88c3) (w 0x174412583fb0dad 0xfe41d5854e890f 0x128c32844af80ca 0x144625086b289df))) (q (q (w 0xc4c05e80df0219 0xfec22e891f06f6 0x1e6206fc047036a 0x24aa086c71b016e) (w 0x8d44df41b584a2 0x131c1d2842286f7 0xf3a289c0690df6 0x1fb2043c685010e)) (q (w 0x9c21e7c7f70ffa 0x10b229ec2c5045a 0x168645e897f07a2 0xcda2dfc695001d) (w 0xb8c2b143378f9e 0x29aa0a5c14b0a7a 0x14344cb45f7821e 0x9842fb85491396)))) (q (q (q (w 0x29844e5850b0a1a 0x3c42e1899a8bef 0x43e4ca810f0a92 0x17a2313c17d0689) (w 0x1c20a80b508f2 0x106426b84d9015e 0x1c8419385970552 0x1c043d487390f26)) (q (w 0x258c3de86c90d26 0x272c285850d021e 0xb144ca410f94c2 0x272c2858a69146a) (w 0x43c2fb89b10b26 0x15243d4410f94c2 0x20444ca42a98f56 0x1014530850d8882))) (q (q (w 0x110440845f78552 0x17dc286810e8c63 0x5b2087c995100e 0xc04286c14d013e) (w 0x170c16285f785f2 0xfe4241854e8c93 0xc8643583208c97 0x9c42b180810499)) (q (w 0x104c32482c50a7a 0x4dc03444138b86 0x21ac4c242118422 0x1d24022876e8ca3) (w 0x289c33e40458e66 0xf6e1ed854a8ca7 0x184a26cc4d90c71 0x152e4a9841508fe))))) (q (q (q (q (w 0x18e6044899112ed 0x187a184c3090615 0x4b44ef430b8a12 0x38c14b875f0eae) (w 0x2a33ec2610542 0x24842c6892300b2 0x5a4363800b87e6 0x42c22e80368d2b)) (q (w 0x1bec41a4107820e 0x914034410b80d2 0x8e625b82388d2f 0x178a357c32706c9) (w 0x6ca2f1c7090542 0x268a359c6ed064e 0x15bc38246cb8542 0x9c416286e88da7))) (q (q (w 0x23415280f88daf 0x14cc2b640f98116 0x43c04780910adb 0x13c03585f30ace) (w 0x144037805300da 0x1b742f180150e0a 0xc8437445e38dae 0xa7c14c86dd0dc2)) (q (w 0x1bb435186650daa 0x13fc52f833906c6 0x6740e6808b0122 0x5f4047808b03aa) (w 0x125437a41d58bc6 0x1c14087856c8533 0x23c04881d50a0a 0x1b4027806b0be6)))) (q (q (q (w 0x268c028806f00a6 0x1bc20eac5e302fa 0x32437a86f90faa 0x1b5442f86610156) (w 0x5f44d182a50dd2 0xc860ea87090bc6 0x5f419086cb0db9 0x7560ea87090bc6)) (q (w 0x13540ea86630e09 0x1ac2f985e302fa 0x1bc029806d009e 0xcbc21141d580a2) (w 0x13fe2a688d68643 0x7540cb80150e0a 0x144037804f00a6 0x2392282c06b00da))) (q (q (w 0x734371456d892a 0x1b840ce80888bc7 0x23c04581d9034e 0x13c02981d5032e) (w 0x1ac036805100de 0x2ac13a85e2834f 0x1c244d1817d01f2 0x3e60d386d50a0a)) (q (w 0x22431c81790dad 0xa8436e81d5039a 0xa9436a829b0dc2 0x3e6282870901f2) (w 0x1f8a0d3c69d0bcd 0x75606480750326 0x1c020ecc6b30de1 0x1c1413ac5710a66)))))) (q (q (q (q (q (w 0x23c04880df0a0b 0x141206fc0f90db2 0x23c04880df0a2a 0x7540ec80f90db2) (w 0x16e206fc0f90db2 0x134c4aa82b308ce 0x94c28481970dea 0x21ac15c86e50d2a)) (q (w 0x174409686c7059e 0x14c02780510496 0x1b64037806d00d6 0x37c36e86e901f2) (w 0xce428789d281bf 0x1bf40de85030cfe 0x1b6404580910a9a 0x235c0eac54501f2))) (q (q (w 0x37e06f82b38e0a 0xd640b3824f0afd 0xb140c983010bc7 0x18e62e8824b068a) (w 0x1bc421e885100fd 0x1bb40d98319064e 0x75438285450b82 0x1b620d9c0f90db2)) (q (w 0x6cc36980f90c72 0x1b5415186dd0dd2 0x37e047809101be 0x1c14047809104e9) (w 0xebc46585b68367 0x75440c84cc83ab 0x1b1c16782c107f2 0x6cc12585d1025a)))) (q (q (q (w 0x1b7436a86e902d2 0x37c3708297053a 0x1bd206fc0f90db2 0x6ce2c5854511fe) (w 0x5841d388790975 0xbe41808a191372 0x92c16285c70a7e 0x75613d80f90db2)) (q (w 0xff425d824f10f1 0xc044dc816502c2 0xb0412585c702e2 0x1b64062827b03aa) (w 0x6ca0eac0df01f2 0x93c43588cf07da 0xb0c2e381710326 0x7543708345058a))) (q (q (w 0x1be407c86d90496 0xb8c43741b381be 0xb142e381710602 0xa74370824b10be) (w 0x1b6406f81b30daa 0xd6c37641b381f2 0x25f421d844d0672 0x124c00f86f101ce)) (q (w 0xa5c37089590122 0x1b7400fc2a30daa 0x6ce06f86f90366 0x7e06f801f0df1) (w 0xb14138868d0e01 0x6cc382801f0dba 0x244357401f8dd2 0xa6425840df8116))))) (q (q (q (q (w 0x3da0d9c08d0122 0x23409686d512ae 0xacc07c86d90116 0x10f437841d5803e) (w 0x1bb43e880df0866 0xb8c243894913da 0xfcc07c86d90496 0x77c493427590d6)) (q (w 0x92c13a853f049e 0x3e436c880d0e0a 0x1b5213ac5c9059e 0x207406980f701ce) (w 0x2340ea82750dfa 0x7c07c86d90116 0x6ce37481b30df2 0x1840eac53f03bd))) (q (q (w 0x37c3784061890e 0x1444e785f284eb 0x1b40358053009e 0x1b940d986e100de) (w 0xa6437986fc8533 0x10ea14cc0f90db2 0xce42198443137a 0x24406f83630de2)) (q (w 0x1bb400f808b011a 0x256424982b38532 0xb3c09686d486b7 0x34c2dc80f70dd2) (w 0x1bc4249843d086e 0x1b6404680df0566 0xce41ad86f901f2 0x244045801f06c6)))) (q (q (q (w 0x13fc38282990dda 0x1bc0278053032e 0x13e035806d00a2 0x762028c4830609) (w 0xb5437240538532 0x10f407b80d31036 0x1b8400f808b011a 0x9d41ad86f90366)) (q (w 0x203a035c2990dda 0x22c048835f0632 0xce402982990dda 0x1ac36a844906e2) (w 0x14e027835b0df2 0x13c02985090a09 0x3e436c808f0122 0x14e1fc87da809f))) (q (q (w 0x1b8400f80930dc9 0x7e027819d0366 0x111c37688930df1 0x204445a86f10dea) (w 0x1b6400f870903fa 0x1f2a00fc6e901f2 0x13e0f581ed036e 0xf242c6406b85e6)) (q (w 0x543d6406d90da 0x145430f406f8f56 0xcc01a84f08117 0x1b342e686b4811b) (w 0x24625083de811f 0xf206fc5cf0d69 0x1b0a01ec50b0cca 0x1ad401e80df12ba)))))))) (q (q (q (q (q (q (q (w 0x23c2b3808d0d8a 0x1aea047c59f007b 0xd40478441135e 0xf44ad86b9005e) (w 0xdc201ec08d0d8a 0x23e287834b089a 0x1424287895d0d99 0x26ba06fc08d0d8a)) (q (w 0x1ac201ac02f006a 0xd1435a40f7850a 0xbc01981d702fa 0x3e431f86a881f3) (w 0x61440f86c281f3 0x2141a981c3059e 0x10b404489770d7e 0x1ab435086b501ce))) (q (q (w 0x1b1407c829b054a 0x3e601e86d1011a 0x6161a5844506f1 0x1ae445780f70d59) (w 0x1b140198031006a 0x1aec07c86a5011a 0x1ad4162860b006b 0x65e42f86b481ef)) (q (w 0x1a840cb80ab01e9 0xc6017803101ee 0x23436280df10fd 0x3d424086a481eb) (w 0x1aa402d8033005e 0x21fc356402f8062 0x1b4404686c5053a 0x9e401a4031807a)))) (q (q (q (w 0xa5c22786ac8067 0xc435080330d52 0x1b4404686c501be 0x8243544031807a) (w 0x1a9415282a10d42 0xf4368802f0062 0x172a017c6b5006a 0xd4018c6bd0632)) (q (w 0xd424286c90067 0xf6298802f0d86 0x1a9404680530d89 0xf42d881df01f2) (w 0xbc36184850b92 0xca01ec6b5006a 0x1b2401e86cd0a66 0xd401786c3090a))) (q (q (w 0xce250839c805f 0x14f201ac1690871 0x5a406285c9034e 0x1f543af803d88ba) (w 0x217c30580ab0eb6 0x46a029c2c50eba 0x16e15882b7024a 0x2361ea85030a35)) (q (w 0x37e04289b908d5 0xce41a589cb066d 0x3d622684a50866 0x1a04126815705ed) (w 0x9c406f80f50102 0x314162844d00a6 0x1134252843480a7 0x14c42f80fb02c2))))) (q (q (q (q (w 0x71c046893881bf 0x37c042834706ea 0x217c138810101f6 0xb1422680c50b32) (w 0xd1c252405380a6 0x40407d8373086a 0x1a02046c44d02c2 0x21e417380df82ae)) (q (w 0x16c41d5808d105e 0x9cc467853f07ee 0x191402985c70636 0x9c2029c2c5089a) (w 0x80c0fb408d8322 0x186c2cb88f7056e 0x36403980a30142 0x25ac41e8147078a))) (q (q (w 0x9643e788c705aa 0x14a050c01f005e 0x4d4463403d807a 0x1de2029c75b0eda) (w 0x12bc19a40a38382 0x141c1c840f58846 0x3e600f81a881ef 0x17a2080c01f0bc9)) (q (w 0x7c02b4135803e 0x65e00f85ec80af 0x1ce017801f00e5 0x69e00f802f0be1) (w 0x6a6017801f0be9 0x6ce017801f0f91 0x1a0dbc02f0ba5 0xbc2eb4007805e)))) (q (q (q (w 0xbc00f80d88383 0x71e017880481b3 0x75e00f802f12c9 0x766017801f1385) (w 0x7de00f802f12c1 0x101a0fec01f0c5d 0x7c0144203805e 0xbc0d84029805e)) (q (w 0x7c01786288363 0xbc00f83be8413 0xbc00f82dc84eb 0xbc00f88c0850b) (w 0x7c01788ec8533 0x7c017888e8567 0x7c01783b285bb 0xcde017861c85e7))) (q (q (w 0xae00f802f0055 0x420c6c01f0319 0x7c3094011803e 0x7c056435b805e) (w 0x7c19f40ad805e 0x7c16f433f805e 0xbc00e42df805e 0x7c3fa401d803e)) (q (w 0x7c1cb435f805e 0xbc3294371805e 0x7c4a84375803e 0xbc00f854a86f3) (w 0xbe0d38100803f 0x1fcc27182070319 0x6dc0804207864e 0xe5e00381a88723)))))) (q (q (q (q (q (w 0x24f439e82930ecd 0x6c423b81348527 0xa2a1cec46f08da 0x18cc3df43ab8b76) (w 0xefe29a80108767 0x1efc3a782970ec5 0x1a3c2a98692878b 0xece08783b28793)) (q (w 0xfb621983530e5d 0x5fa18fc1a7063d 0x6ca1fbc4351026 0x92406643fd8c32) (w 0x101e12785b10812 0x123429f833303b5 0xcce03d842683b7 0x193a1c2c3fd0709))) (q (q (w 0xf4438143fd82ae 0x10e631681a8885b 0x170c32481e10295 0x720a5c015068a) (w 0x19520f0c1f103de 0x157c27b44418a2e 0x26b446c87f90a0e 0xd260ef8348888f)) (q (w 0x6b60d486150359 0x1ea20d0c1390341 0x1e9c45a878d149a 0x1dfa235c59900de) (w 0x1e92235c46b1052 0x11ae235847787ca 0x1e32240c015008a 0x43c522877f0826)))) (q (q (q (w 0x54253846b0f52 0x11dc240859900de 0x43e01b89c480df 0x13e2209c88b0f65) (w 0x1b6125850900da 0x2c605880b90721 0x9ca05cc6170365 0xb0603482c10272)) (q (w 0x25a0e4c1790391 0xf461e8828d02ae 0x18da235c87d0f8d 0x69c1e0447780ae) (w 0x7bc1c843c18776 0x14ac12e838106fa 0x6ca0f7c5970a52 0xaac0e085bd093a))) (q (q (w 0x7c40f9859704be 0x14a4295837f0702 0x120e34281d08903 0x12be3c08495024d) (w 0x12ee1f2801500de 0x89a278c6070365 0x2dc39042278312 0x24043c244f78e9e)) (q (w 0x1ea227fc7810f06 0x140e3db879f0412 0x94c47088370b2d 0x16c416286e7140e) (w 0x14164e585c70822 0x1441c787d3084d 0x142e0b4848508aa 0xd6228bc24b13ad))))) (q (q (q (q (w 0xfec2f3853d9296 0x16662e3869c8a97 0x1f622cfc1691396 0xc141a4853111c2) (w 0x11242a58a330b3e 0x167e4e5854502d2 0x23844c782c30e9d 0x77c03485b10a62)) (q (w 0x281a2e0c38f0b8e 0xb142e6c6e70242 0x7342e0853f0b62 0x1ea22e0c9cb0b8e) (w 0x27ac41682cf103e 0x272c07e85c70b82 0x14144bd879c8b83 0x77c29f858b074a))) (q (q (w 0x171c2a2824b1432 0x112418245059396 0x1c2c07e81690b9f 0x16c416286e7140e) (w 0x174e4e585c70a7e 0x23844c782c30e99 0x77c03485b10a62 0x171c28289eb0ba6)) (q (w 0x28c2161c9cb071e 0x5942e0850b0b3e 0xb0c2a989cb049e 0x170424a88988a0b) (w 0xf641fc87a901fa 0x77c2e9824b0b16 0xb0c2a985050b62 0xb0e4e585c70a8a)))) (q (q (q (w 0x257c07e824b0e15 0x1b9c1d38489140e 0x272c2a282c503be 0xe6c00f45058b4e) (w 0x624281860d07fe 0x27ac1e486e70542 0x5448380fd1462 0x154c3d4401f9396)) (q (w 0x2ac20b8837080a 0x1234518801f04e6 0x7e161850508e2 0x1734160860b0635) (w 0x272c1618505003e 0xf640ac84b2803f 0x7c125858b0602 0x272c2e3854501fa))) (q (q (w 0xb0c28285a708e2 0x7c0b4869c803f 0x7e4e585c70586 0xfe41f9886b0835) (w 0xdf423c84688583 0x1a41c481da8587 0xe3c21381670d0a 0x171424284d10186)) (q (w 0x188a061c3fb08a2 0x34421b407380e6 0xd2c28388a109d2 0x28dc3d441db888a) (w 0x16943cc43898a62 0xe241a484710f1a 0x1e641fd878d07f2 0x7c401743c9821a))))))) (q (q (q (q (q (q (w 0xd361a6838683e3 0x7ba1c3c0130eb5 0xb2a0f7c59704be 0xbe440b861f029a) (w 0x267416f441b8496 0x10f415644798282 0xb8417e42ad80ca 0xf632c803c89d3)) (q (w 0x1eac2a688f90f4d 0x16d42dc82cf025a 0x20ac19945038926 0x26ac25186fe8a0b) (w 0x178a2a6c8d90ff2 0x167e1628a0d0326 0x3dc3cc87f30f19 0x1ccc4ba87a70882))) (q (q (w 0x1ea426a82c50b3e 0x116c27d459f82fa 0x1d740b382c10cd2 0x169c2e4859f049e) (w 0x15e60be87a90af2 0x163c14684f50bd5 0x1d7416083771296 0x23443d586610b3e)) (q (w 0xd6410581930322 0x5f42bc85b1090a 0xd143d485c9058a 0x133c22f84cc89eb) (w 0xb3c40c82ed05de 0xbbe32187a885db 0xb3c17685798f56 0x1eac154856e85db)))) (q (q (q (w 0x16042c2459f846e 0xbb41ec859f0b06 0x15e61f9857885db 0xf643d4854914dd) (w 0x142411387328b3f 0x1ccc28b83c8844f 0x11c411387a70fba 0x1e341c485850b62)) (q (w 0x1d2412885c907f6 0x17ba113c79909ea 0xc9418e805701aa 0x255435e860d110a) (w 0x14c412784d5023e 0x142c32a87a90e36 0xfec113878d0822 0x1eb4343859f0f56))) (q (q (w 0x15e27a874900de 0x221409184f10235 0x23dc0a386031066 0x77c1fc87ab04d2) (w 0x9443b780570572 0x1d242bc886b0eba 0xb3c03787ad09ea 0x46e16782ee80af)) (q (w 0x14f4127881909f5 0x15c08d87ab1292 0x145a02bc2ed059e 0x92c1f9894903aa) (w 0x140c266411b8b92 0xb1c0ee412382d2 0x121424583590912 0x8dc2b841d58b92))))) (q (q (q (q (w 0x77c1a483010a62 0x75409183d907d6 0x21ac0b4811b0f56 0x1d74399871b0b92) (w 0x15c14b82a10546 0x1bc3d684f50e92 0xbe40b3869680af 0x46e2e481df057e)) (q (w 0xc6401588d50f31 0x14cc445826909ca 0xbba015c7a909aa 0xaec15e83b903ae) (w 0xaa40158a6f0b6a 0x1a1c08d838b0912 0x94c3d4856700ae 0x46e27a87490ede))) (q (q (w 0x1d2408d83230e65 0x48a08dc7a909ea 0x1d74399871b03aa 0x1eb414b82a10546) (w 0x167c27a874900de 0x93a08dc11b0b92 0x174429e85b109f6 0xd242c189fa8247)) (q (w 0x7761fc85d10b0a 0x77412785811219 0x162a113c5d10246 0xfe429f84cd05e2) (w 0x174411381df0912 0x92c2938732844f 0x1dbc1fc853f0b16 0x13d43a482b903be)))) (q (q (q (w 0x1eac2e8806f0f5a 0x99412742bb8236 0x174402b853d0b62 0x99615d811b0f56) (w 0x77425e858105f9 0x89c2e882bb04ca 0x15e02b811b0f56 0x25ac2ed80d501f1)) (q (w 0x174448d834881f3 0xffc44382dc8237 0xd643cc81ff064e 0x7763438471090a) (w 0x1dbc3ed848f0e65 0x16c41a482b907f2 0x174427a874903ba 0xb8c09642278f52))) (q (q (w 0xa8c3ae87330e36 0xb2c11382970542 0x13d43a4806f0f5a 0xba408d422780ae) (w 0x4b40b481d510d6 0xa8c3ae87330e36 0x1bc3d682970542 0x9962e884f50e92)) (q (w 0x7742d882eb0235 0x1d2443583d50f52 0x9942e8805709ea 0x16c40ee87a88577) (w 0x174427a874905d6 0xc9c50941dd84ca 0x12140ea87990e36 0x75627a874908e2)))))) (q (q (q (q (q (w 0x77408d815705cd 0x75402b82350576 0x2ac1e1810c83bb 0x774129812d04d2) (w 0x7542d882b90ede 0x9942e884f50e92 0xae446e876e83ab 0x62413285d10b62)) (q (w 0x13d43a481d50e66 0x9963f9879883bb 0x1ccc0c481dd090a 0x89c3d384d303aa) (w 0x1c6a0eac4f50e92 0xa841cd85d50d8e 0x1d240c4806f0f5a 0x1e64163824909ea))) (q (q (w 0x1ccc238848506b2 0x7760ea878d090e 0x30c3b7849f0f31 0x16c432e82b90e36) (w 0x1ccc1fd85d103ba 0x1d240ea878d090e 0xf5400740c389ea 0xbf4266823502ae)) (q (w 0x93c0ef848b02ce 0x15d42bb85d10a7e 0x30e02b80c303ab 0x52410d80730471) (w 0x190c306856b0cda 0x1d243d48323113a 0x1eac02b854509ea 0x234a0eec5310186)))) (q (q (q (w 0xf642b785b7046e 0x1eac02b8545099a 0xbf210dc5c90186 0xd641638245112e) (w 0x172402b85450436 0x11606184f5008a 0x130c086894501e5 0x1c6c1518159090a)) (q (w 0x13d43a4804502d2 0xaa079c06f0f5a 0x16c415c876f04a6 0x5a438d82a301e6) (w 0x13d43a485c9008a 0x30c3d5806f0f5a 0xae02b894f03ba 0x1dfa022c3210665))) (q (q (w 0x5f42ec402b8056 0x1e9c1a9846080af 0x16dc2a287a9138e 0xa2443582cf051a) (w 0x67436740c38eba 0x17da079c7a70186 0x3c415281d3046e 0xb14015806f0f5a)) (q (w 0x6520e9c34502fa 0x74c38d88bd0636 0x70c0ce85c7068a 0x1d7406181bd0e66) (w 0x3b42b141d38056 0x7764bb828b05ee 0x3cc1a281d300ad 0x21040748a0880af))))) (q (q (q (q (w 0xd4c1a881c3038a 0x3a427987a681d3 0x30c0ce80570672 0x5f413240578eba) (w 0xb1442f827100f6 0x30e1a8878d09aa 0x1e642e3853110e1 0x6443f985d909ca)) (q (w 0x1354162827102fa 0x1e9a061c78d0186 0x1e9a061c0c30d32 0xce4061834b0c4a) (w 0x15c292876e8187 0x167400f40e98f56 0xf8428685b7001e 0x5c440b82cf1372))) (q (q (w 0x3ce01585c7058a 0x25aa0e9c493118d 0x1ccc14d81d310f6 0x9ec3b780c301e6) (w 0x3a403787ad00ae 0x30e14287ce80af 0xe4a02bc0570f51 0x6b40ba833b0c32)) (q (w 0x245c0e681d90f9e 0x1b3c31289c70ab6 0x136c4b9833d0aa6 0xc3a074c02b0f4a) (w 0x156c48b80770872 0x136c2cb84ed1192 0x1d243b782530aa6 0x1ea401587a500ae)))) (q (q (q (w 0x2b40fe85e081e7 0x62c0c1837506ca 0xf8c3f986890312 0x1ea2056c32709a6) (w 0x15c3b780f301d2 0x183423f835a81d3 0xe6c27383ad07fe 0x2552079c4d50312)) (q (w 0x1dbc3c6898d06e2 0x13540798733115e 0x1e9c01587a50d0e 0x62e02b874901d2) (w 0x1fcc086808f0f19 0x6cc1018183004e 0x1d74128883d0b2e 0x1354079818b0e66))) (q (q (w 0x1e9c01587a50d0e 0x1e6402b874901d2 0x1e9424b84990f52 0xb402d40278056) (w 0x6cc0d486070c2a 0x24c4b5883d039a 0x9443b7812105aa 0xac3d284970932)) (q (w 0xb602b874901d2 0x237c3d582a91489 0xac3d281bd0f52 0x1dba02dc0e90f4e) (w 0x12c02d80f392e6 0x1e34016875d12fe 0x124c02b802711b2 0x9e01580e90f4e))))))))) (q (q (q (q (q (q (q (q (w 0x39c11188570875 0x1d74399871b037a 0x1eb414b82a10546 0x1e9c02b874900de) (w 0x9e249802701d2 0x200402580ff12f9 0x6f43c685b900b6 0x3cc07487a7115e)) (q (w 0xb602b80270056 0xb43ae88c70edd 0xde4258402d804e 0x9c2da405b838e) (w 0x3ca013c5670552 0x53c41680570056 0x1be2e3802d02ae 0x3cc12585091245))) (q (q (w 0x1eac2e3806f094a 0xb402b802b004e 0x9e3bf80e90f4e 0x1a015c257000d) (w 0x3a016c1350306 0x1406c4057868e 0x1641982590142 0x70c35388270179)) (q (w 0xa3402e85ea80df 0x125440a85b480bb 0x1da2050c1bd0a12 0x16d43c1855903b2) (w 0x10340e08495103e 0x293c2cb40bd8816 0x280c40f40bd817a 0x1cb405e80a101b3)))) (q (q (q (w 0x28601181830312 0x2f61c0837d0721 0x26206dc0db0ef1 0x11cc3c04099875e) (w 0x2e40fa40e98efa 0x3ce08185628173 0x9a07fc3170459 0x7842944103880a)) (q (w 0x11d4236410d8a56 0x23fc0134121873a 0x60e26987ee829f 0x12ea0c5c6310975) (w 0x213a0e3c44b1022 0x543ca80270182 0x1e42060c1c707ca 0x1e3c2e180c10232))) (q (q (w 0x71c3c5802707ca 0x224c060c4bb0316 0x1f8453c41c7804e 0x9c202835d03a7) (w 0xf940e384bb0b86 0x62c3cd41c78182 0xb20ecc1c707ca 0x181430681771106)) (q (w 0x62c481879c805b 0x16c20bbc1c703b2 0x20a412d418b819a 0x62a0bbc4bb02ee) (w 0xf940bb41c78572 0x201c0a5805282ef 0x14e1f281770976 0x1ec20a5c15b03ad))))) (q (q (q (q (w 0x46432641d987ca 0x13540ec849508e6 0x170c00a8a3509a6 0x9c0608357058a) (w 0x560bb84bb00a6 0x18c400a89b70975 0x125401340158976 0x105c05a835a80a7)) (q (w 0x18043c440c1882a 0x10fc0e84119802a 0x12aa0bbc4270856 0x5428d41d981da) (w 0x7d600a851c83c3 0x1eea0fec0150a31 0x54392421b802a 0x89e00a87528447))) (q (q (w 0x1e5a116c0150f45 0x543e04235802a 0x99600a876684b7 0x1e22152c0150f7d) (w 0x5434d42a9802a 0xafe00a87b48577 0x219a16ec0150e79 0x5433342e3802a)) (q (w 0xbb600a8a7685d3 0x118a177c0151341 0x54051430f802a 0xa4e00a82928147) (w 0xf1218bc01512d1 0x54483431b802a 0x86c46482a4802b 0xce431287848643)))) (q (q (q (w 0xa8c38a80e70876 0xcce2498743062e 0xcce19988c90f09 0x1e0c151844f0e29) (w 0xc5c49f87430666 0x38e07182dc8667 0xaa219ec14d07ad 0x177411641438286)) (q (w 0xd76500823486a7 0x15721b8ca2301b5 0x15415d4375891a 0x8fe0ed823e80ab) (w 0x260a030c5c900c1 0x8c0c6437988b6 0xd6e012835a831b 0x117a04ac50f0129))) (q (q (w 0x84058437d8982 0xb0e20282c28163 0x382085c4510215 0x3ac20140e18886) (w 0x9be032826e81d7 0x1a521c4c0650c95 0x276c12d43918ba2 0xd0e2bd83428737)) (q (w 0x8f21cec5090835 0x8c44bb42398472 0x94c13442318112 0x1f1c1e8897c847b) (w 0x20242c443ad81ce 0x16240968292875f 0xf2648287a0878b 0xf46152853304b5)))))) (q (q (q (q (q (w 0x1e1a1eac43f084d 0x97414c438d871a 0x11a214cc59702be 0xba14cc2990702) (w 0x147c23681150226 0x20d2017c5550aae 0x28c2cb43d788b2 0x148c0f9812087c3)) (q (w 0x742974121856a 0xb640908113055e 0x135415d85bd05ae 0x75a00ec2530a6e) (w 0x148415a82b10226 0x89c129801d0aaa 0xafc15d82b9058a 0x9c17185370a6a))) (q (q (w 0x16ec17c401d81b6 0x14dc29a82bb005e 0x11c406d802705c6 0x14c42d884090492) (w 0xa9400e822d0b8e 0x285200ec3d10552 0x19c33c81950112 0x16c41ce81390922)) (q (w 0x171c1628273068a 0x9c2388298805f 0x171c16285b105c6 0x165412982270552) (w 0x44e15284d50576 0x1354090c7ef004d 0x14dc1e8801d0226 0x7629882a50a6a)))) (q (q (q (w 0x29c2089c5c70615 0xb9403742998206 0x25dc118808901ce 0xabe4ba826480df) (w 0x1f941c9830d0c49 0xad60d9861909aa 0x2e200ec01d01b5 0xe2400140b98442)) (q (w 0xc3629087ce85cb 0x49408a80c30201 0xaec18682b70562 0x9c16a85370a6a) (w 0x28c06d8265054a 0x30e14a82228147 0x45612182330b15 0x49625c85ab05f9))) (q (q (w 0xd241fc81150511 0x116c1708243024a 0x7405185310ba2 0x8d40818a78822b) (w 0x131c1118445016e 0x46c11383f902d2 0x174429882c503be 0x742148115003a)) (q (w 0xd6412486c1016f 0xddc1464125803a 0xd140c98a150392 0xb844a3822710be) (w 0xb2c0b482230822 0x131409182f902c6 0xd642458249024a 0x17440518471004e))))) (q (q (q (q (w 0x16c405b8115003a 0x2dc298801d0ba2 0x74298811a8147 0x10f428940b7822a) (w 0x28c1168115071e 0x7405b81670ba2 0x74051822d090a 0x3d2051c2a9003b)) (q (w 0xb2c0e2888d0462 0x10f422384ef001e 0x1074172817e816f 0x4dc21e85c5086e) (w 0xda410641158786 0x45442a810b07f6 0x10f41e18423026e 0x9a092c5c50b62))) (q (q (w 0xf4209bc4711222 0xa8407140a38146 0xf2c200416384c2 0x23640248373074e) (w 0x10fc49b88c30696 0x93c0ef8924838b 0x171c12585fd0a7e 0xd841fe81ca841b)) (q (w 0xa4c18b83c510c2 0x172426742438b12 0x25c12081eb06da 0x54c1a38431001e) (w 0x117418b816910c6 0xd5214ac293008e 0xdcc09c8421002e 0x5e22e804704da)))) (q (q (q (w 0x78c10885c901fd 0x90404b80ff83d6 0xc5c1fa83ef001e 0x23ac07f41398526) (w 0x116c04b82410b92 0x4e41b980170942 0x4444318153052a 0xa4c023831702d2)) (q (w 0x172417f401788ba 0x17241ac84d0812f 0x5a404b824501ff 0x5c149831708ba) (w 0x25a088c5890486 0x5a4072800f0482 0x11c18b845d10c6 0xfbc12180170526))) (q (q (w 0xb2a00bc2650222 0xc040458a3b02c2 0x5e42b389c902e2 0x11c125851503da) (w 0x157c04a40978396 0x1454125823301ba 0x297404b40958396 0x92c0f681790f96)) (q (w 0x162428a81cb008e 0x11e18b829304ca 0x11c53d83cd004d 0x9942c480170ebe) (w 0x9942c48293011e 0x11e321831a802f 0x162422d844907d9 0x15c204bc265002e))))))) (q (q (q (q (q (q (w 0x25c3af83e314a6 0x99453d801706ba 0x13c11b824b05e2 0xa4c18b81bb00d6) (w 0x16432f858680d7 0x376357835280b3 0x164266845307b2 0x2c167800f02ae)) (q (w 0xc5c04b83c50496 0xd7413285890526 0x1724035803f002e 0x172418b400b862e) (w 0x2040428a6480b3 0x20402c83ae8103 0xa4c18b800b0482 0x171c18b400b84ca))) (q (q (w 0x10ac082842280b3 0xc9c3ad85ad0103 0x29ec1f183650632 0x99401f858900b2) (w 0x20202cc01706ba 0xc64193875b091a 0x29ec1f1836503be 0x99401f8589062e)) (q (w 0x244a042c01706ba 0xa4c18b824b0cbe 0x20b4167831703be 0x2c3af8059010a) (w 0x2e0358293062e 0x214165824f0615 0x5840b282f50ebe 0xc5c035800b02d2)))) (q (q (q (w 0x2e13285890526 0x19d401f897b01b9 0xb1c1ec83a5074e 0xa4c125820d03be) (w 0xd741328589062e 0x124c427403f802e 0xc5c0b484490996 0xc5c2e482650b12)) (q (w 0x25ec434831a80b3 0x1643af80ad0eb6 0x9942c486730e7e 0x1663b0801706ba) (w 0x12343af80ad06a5 0xc5c0ef80590852 0xd74339873f04ca 0xfc53d8761002e))) (q (q (w 0xeba005c2650016 0x3c24982410c82 0x3fc05d84cb07d6 0x5a400b82930892) (w 0xc5c2e482650b12 0xc5c0ef82c70852 0xc241a0403f8ace 0x18b4021836506c6)) (q (w 0x180c0d381a90bbe 0x1a443aa890b122e 0x13ac01f875f07c6 0xa4c0e6856703fa) (w 0xd74132873f0546 0x9a01fc00b002e 0x10e3b0831b1202 0x26e443c86570235))))) (q (q (q (q (w 0xb24127842907f2 0x165a02cc5d103be 0x5a402c406b8d22 0x10c3af867d010b) (w 0x2c01f87650a12 0x1cfc2c48293062e 0x171c180400b84ca 0x2c18b82930496)) (q (w 0x93c32f895e807f 0x594149824b059e 0x5c418b82650b12 0xfc0ac84b307b2) (w 0x92c363875f08e2 0x162400583170526 0xa4c1258a1904ca 0xc5c13285890016))) (q (q (w 0x12dc0398238807f 0x125c2d9856f040a 0x154402d40438932 0x15c42b7853b0a72) (w 0x4a409f82f7046e 0x10c458885302b2 0x11c53d404387c6 0x10a023c265007e)) (q (w 0xc5c3af8047059e 0xa8c3398293039a 0x2c00b835d0e7e 0x5e132803f14f6) (w 0x11c16785c905f5 0xc5c005801702d2 0x2492005c2650b12 0x8544eb40178592)))) (q (q (q (w 0x1134494403f848a 0xea4034404381ca 0xd642e480ff04de 0x5a42e4803f0892) (w 0x16e1498317008f 0xd7429889b11129 0xa5c02d874b14f6 0x21143a6405b8016)) (q (w 0xa5c321827d011e 0x3fa039c2930016 0x172401f85430752 0x29ec039831a807f) (w 0xc6435e405b80b6 0xc6c487802680e7 0x25e02d825b057e 0x117401fc169007d))) (q (q (w 0x25e1498317012e 0xafc29883b31129 0x96c18b8293008e 0x11e02d8097046a) (w 0x2c2c480c3044d 0x93c2e3801680b7 0xc5c02380178496 0xf12023c05b0526)) (q (w 0x21602d8317010a 0xb5404bc0530b71 0x214056c74b0e82 0x2b2042c00b052e) (w 0xc5c042824b0d8e 0xa4c005829700b6 0x26c43e78740810b 0x2160058297010a)))))) (q (q (q (q (q (w 0xd62056c0950115 0x17244eb85b1048a 0x115447584228177 0x2c292831a8187) (w 0x37604280db04b6 0x22a021c1610085 0x11c02d80950b8e 0x22e149831701ba)) (q (w 0xb9c2d8845710f1 0x2562e382eb1372 0x9c072c4950779 0xafc18d821b0016) (w 0x3fe04280db010a 0x5a405d80590259 0x16c149831701fe 0x1baa02cc0dd008e))) (q (q (w 0xe44165837b0946 0x1424125812d0dbe 0x9c495835281ff 0x290c1d283a712f6) (w 0x92c11382510b1e 0x3fc284831b0116 0x16c02380dd00b2 0x2c04283170526)) (q (w 0x2e18b80dd0b8e 0x78c0f285150095 0x16626f8432808f 0x12342e481690185) (w 0x22e00f85b480b7 0x142402783a50101 0x25cc125808b0fb6 0x93c2d882c500b6)))) (q (q (q (w 0x125424685c700ca 0x1f6c296404f804e 0x23541d2808b04ce 0x1d0415c8691010a) (w 0x19412785b1058a 0x13c2d0848d0b8e 0xb72027c027092a 0xc641d287db076a)) (q (w 0x89c4bd8065049e 0x93c2d882c5003a 0x20624685c700ca 0x99404080e50435) (w 0x13c15280db004e 0x225411a404f8b42 0x151c12d82bf07ae 0x16c15f804f04b6))) (q (q (w 0x13e051821b091a 0x16e0b484890b9d 0xaba040c1690b31 0x1adc2c083f30ca2) (w 0xb740b480810b62 0x171402d81df0a2e 0x3c2228a8280b7 0x2061fd82fd10f2)) (q (w 0x28c1e9807306e5 0x85c0be87f080e7 0x130c0398565045e 0x9242a087170102) (w 0x28c1ac84290a7a 0x18402483fb0b8a 0x89a02dc21b00b6 0x18416e857f1172))))) (q (q (q (q (w 0x59c222854a80e7 0x16c039824f03aa 0xbb202dc21b0146 0x136c27183190b96) (w 0x23a411640738146 0x16c11a8073090a 0x8d202dc21b0146 0x10b2039c22d11d2)) (q (w 0x104c3d840818106 0x21627b84188107 0x46413c89f10551 0x12c0fe81ec8117) (w 0x171421e838881bb 0x41624289e701cb 0x1714082800306d5 0x64c53f4105890a))) (q (q (w 0x9cc13880cb00d2 0x44615480030c16 0x4660be8a2f0f09 0x26a08dc10504e2) (w 0x7f406e81e90372 0x46c08289930096 0xaa453f810b0096 0x44403280670116)) (q (w 0x19e11481050232 0x10ac18c88ef0f09 0x1234064807502fa 0x54408e40758222) (w 0xcc4068803b0152 0x19603287c50856 0x20c204dc81f0f01 0x141403d841f085e)))) (q (q (q (w 0x19c4076800f00be 0xb3c04d405f8516 0x22c013806500be 0x29fc088848d00ce) (w 0x1eba02fc2a900ea 0x6c40d440658d12 0x1d61d280ea80cf 0x1ee2648493024d)) (q (w 0x108c0b5808b80ea 0xf0c21e80cb09de 0x26e0a1860b0882 0x1cb4054c18709c9) (w 0x75c00480c98a6e 0x15544f2897902b6 0x135424a881f0a8a 0x1c543c0876911fe))) (q (q (w 0x182c000877b0f0a 0x26c013805f095e 0x64c35340098286 0x26e13b819104ee) (w 0x1c543b489790295 0x207c24a899d0ef6 0x7fc01384710f02 0x2424284090002)) (q (w 0x56c38a400980be 0x5043c285b503ee 0x3643c040dd892a 0x26305800881b3) (w 0x12142a68a0313f9 0x7e2082c4410012 0x13bc288800f037e 0x12140228191020a)))))))) (q (q (q (q (q (q (w 0x241ba8069087e 0x23402241058196 0x241ba8069087e 0x111c27f40458196) (w 0x7142878058811b 0x572085c43f0696 0x23421f810b03c2 0x9c21089d90092)) (q (w 0xdd40348105008a 0x22022c0090196 0x1022004c04507aa 0x182c02280090136) (w 0xe940b5807a8013 0xb3421e842309de 0x24001848d0286 0xe041bf8396808b))) (q (q (w 0x1a612f82ab0fca 0x2400180e50089 0x23e406481d6808b 0x23fc167815b0aaa) (w 0x135427f881f092a 0x1e1438a87810ed2 0xe2c02f80270002 0x1140a180090006)) (q (w 0x24001848d118a 0x2605c87e88007 0x109a022c8f10905 0xfec2a784d10262) (w 0x1214045842280bf 0xf0c21e84ef0dde 0x124c308407b8286 0x228a045c7f9086a)))) (q (q (q (w 0x1e61a5807914ae 0x1842046ca670865 0x5fc068806300f2 0x3c04684930116) (w 0x108c03d8511065e 0x13bc3778003090a 0x1e61e18143087a 0xf0c05f81bf0519)) (q (w 0xc4c2778091001e 0x121421e84230f8e 0x1e60a1807901ce 0x1714242845100bd) (w 0x27dc0dc81e680bf 0x664298857d0b02 0xde408a80630caa 0x64189868509a2))) (q (q (w 0x171407a86ef0096 0x1e40a184ef0786 0x121421e84230632 0x2dc02640198006) (w 0x17143e380910626 0x6421e84850846 0x93a00cc14300f2 0x17c2888125018e)) (q (w 0x641e1848503b6 0x7da00cc14300f2 0x12543c0404d825e 0x237402680dc80bf) (w 0x1e14050844f0c1a 0x1c2c129812713ea 0x1da42dc82d911fe 0x1e0406c867b0e86))))) (q (q (q (q (w 0xc00c833300be 0xaa001c2a9004e 0x15d427c401984aa 0x4c40e884d10626) (w 0x93c24287d70846 0x1d641c387648057 0x19b40a48008809b 0x2644e86430a92)) (q (w 0x1e1c3bd85f90ef9 0x7d202fc7850006 0x165c25481af039a 0x10142cd406384fe) (w 0x17ec306800880f3 0x1ee26b80b08013 0x222c1dd8329063d 0x180c16c808b8ad2))) (q (q (w 0x1da41ab84a70c86 0x26543c28787071a 0x17e02f80030efa 0x236138819306b1) (w 0x1fba048c4d50f3d 0x101420c84e704c6 0x1d8c39f832709aa 0x26e11f87590eb6)) (q (w 0x1d0c3b4840514e1 0x11da050c77d0f0a 0x3429b80b1816a 0x1e41938a370832) (w 0x1dec3968715080a 0x29fc000877d0f0a 0x129c001888900de 0x17c0ed80270ace)))) (q (q (q (w 0xc01380a10286 0x101423d8a3c801b 0x1e4306810080bf 0x87c3f2406f80be) (w 0x95c36780bd0bfe 0xffc306805f00de 0x1be2a984050b2e 0x16f416b82d900d1)) (q (w 0x632034c59709b2 0x1fcc19d847b0052 0x111429b877b0182 0xce438a84330902) (w 0x221c12f862507be 0x1a42cb84d90926 0x23842a984050cf6 0x1e0c3c280030efa))) (q (q (w 0x1da42028a7304c2 0x3447080270efa 0xd6a006c1430006 0x95c30684e700be) (w 0x101426a896304aa 0x47c1ad405f8312 0x1a6298824f09c6 0x258a006c00d0551)) (q (w 0xaac0f981b30406 0x1fa448b86030b6e 0x1e143c3876907b6 0x1df433d8781132a) (w 0x19ba050c003001a 0x18f4337405580aa 0x8601280210046 0x1406980f1061d)))))) (q (q (q (q (q (w 0x343c0400592d6 0xf9a011c027092a 0xf02012c4731126 0xb0c44984ad0282) (w 0x1df43c0878501d2 0x159c00680030256 0xe01380230142 0x3626a85370151)) (q (w 0xe12011c47d02dd 0x11a409584b5060e 0x50413a8023082a 0x8e2398495080a) (w 0x3ba050c6bd0f79 0x108c2a6833506a2 0x1214001857f0132 0x1f3c3b140a9887a))) (q (q (w 0x2d64b8888b1396 0x15fc29880a10152 0x108c18c8003118a 0xfda050c485087a) (w 0x2a6019843d11b2 0x1142d882b904d1 0x2a425186ff0ff2 0x10f421183c30156)) (q (w 0x172424286910016 0x162022c7510006 0x23ac075836706de 0x11402cc16909a2) (w 0x10f421180030b92 0x14c45124045890a 0x1ee4344839b016f 0xc641e180ab008a)))) (q (q (q (w 0x1214348843d0846 0x2a2022c0030b92 0x2d421e805913d2 0xc2e480a1008a) (w 0x10f421183190786 0x8744cb4045890a 0x13bc2df40598c76 0xc019886b087a)) (q (w 0x32c04c8a808067 0x1214001857f068a 0x21a050c43d0786 0x1344250816910aa) (w 0x108c1568075098e 0x83c17c4075887a 0x77c1a4854310d6 0x28403a83750a22))) (q (q (w 0x172424283c30066 0x84a019c0450006 0xb541af4045873e 0x16c2050c603028e) (w 0x2a629884e1114a 0x6e001801b12c5 0x1d1c26a89550011 0x162004c79f0792)) (q (w 0x6c3de4059915e 0x101435587768037 0x135401987a1004e 0x190a05ac7650f7a) (w 0x22a05cc79f13aa 0x152429985f905b6 0x22a05fc7750eaa 0x1d8c52980130a92))))) (q (q (q (w 0x15142b980628027 0x1f3c30a825901a6 0x6a400982d512d6 0x124c25380bf0c06) (w 0x5f41484013851e 0x165c3ef827108e2 0x2ea031c003058a 0xa7439c8721014e)) (q (w 0x18c26a87630536 0x126c00182c50026 0x1014013828f093a 0xcc01380b50172) (w 0x2840d280128117 0x1d3c3b18775078e 0x129c004869112c6 0x2d4019808b0016))) (w 0x27 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10201006085),(1,192),(2,38386002187750118410877250431122595870),(3,1787965338231652356),(4,8855392017465217810514),(5,12215287865),(6,7181017129),(7,13825851550),(8,269893900294860121152183107588),(9,8855477610601780289618),(10,15436021871),(11,1085497815277576345),(12,1787965339506991108),(13,16107044946),(14,132504104140909),(15,126456790458479),(16,12080054277),(17,504461438892073045),(18,831929559901816493047213047884),(19,90),(20,2804202359321729925138),(21,5192893617271178323695201018355912),(22,17946748349110790474213232848765394948),(23,596758434082315240554215432373),(24,1013430876732489835),(25,16107970773),(26,8892344074403931758745),(27,13423149193),(28,15435710514),(29,106665380077737),(30,8301940162809419735161),(31,72544293946997365177393305),(33,905329639316250777),(34,8744801653057752727717),(35,8892123369982295048344),(36,11275534473),(37,13423018121),(38,1080980472224727094),(39,69521093864160614566264939),(40,72846082639509208333557920),(41,794719),(42,12215287813),(43,110514274680990),(44,72544072477963946791149621),(45,8892366595150310211691),(46,69521056871586679282139286),(47,481935193612394537),(48,1085491218744877225),(49,1013409428538040402),(50,1035951066846068804),(51,27506124907055111494418436),(52,72846524829871841783070738),(53,100067638526034),(54,633898146676437115914522468521),(55,2170472872860861794516672948117508),(56,126456052482130),(57,954873080219271271),(58,42540164212942612599978591730902925461),(59,6913007695),(60,6107603021),(61,29924050324257314389114901),(62,1040444776573755561),(63,959378883769442473),(64,7969925794379014013077),(65,131956428505156),(66,6641512471958620094532),(67,7969885251535262384277),(68,12282282137),(69,8855477610601780781177),(70,1013431424811180201),(71,127007083274393),(72,14227890260),(73,32439351566374),(74,4888645089885820737009501208846494),(75,794686),(76,130306625151181),(77,596756922703625733694156398646),(79,106115020103837),(80,34155696584331832234270770),(81,983149),(83,1067480118233309353),(84,77379369513658995676979250),(86,633898146602515014587224760473),(88,101855136591322801206632452),(89,131956428611680),(90,131956496318576),(91,140752253198397),(92,116560447283284),(94,264946674236677399775751061508),(96,227806659927640986616747671556),(97,77379554481078466247917721),(98,905329640121639065),(102,77379517592082922199187608),(103,131956429209696),(104,106664910143639),(109,983098),(111,118760074895513),(112,8892375605650046754969),(113,98967321255976),(119,7969952816527608037528),(121,8265118725657626656917),(123,132506655137993),(124,17115392637105795601722157579104362500),(126,126458870489184),(127,72846488535439420618514585),(128,1747438439814627332),(129,696403),(131,8301791525877895577748),(132,7969714099904672096277),(134,2231332483792551035163357045030916),(135,8301935659209926705305),(137,8892402629997193863337),(144,6577365042),(145,72846562295392469431886012),(149,770095),(153,77380144794892226870501528),(154,1783467236833591300),(155,14831755284),(157,1040454122825302199),(160,6510313503),(167,901217),(170,8892402629995650359471),(175,423388948615307290),(177,92367097372725),(182,1008894837821505688),(184,1085473625820594345),(187,1067474072261640340),(189,53881573138485),(192,252227970163564552),(193,56630956433458),(194,8560329705424172949640),(197,77379960327451490110537880),(202,94569275629730),(203,1823999633479925764),(205,98967590600869),(208,14832541853),(213,1008922878186094661),(214,23576045938032805247467550),(218,481935193612410933),(219,1751936541212688388),(224,1769950939722170372),(226,594281042588165999043001360552),(227,77379960327451489305034813),(228,1035923583082487973),(233,67706487410885694845501513),(234,1085498917742452929),(236,127005875265695),(238,67706967197418981246279856),(239,13691789501),(247,2231332483792551035176003374907396),(248,2170410969208624741345917315284996),(250,131957033337000),(251,33551639295715910269239300),(253,12818587739),(259,1987886613936826247715452528852996),(260,56631359135829),(265,130303403532450),(269,15436021862),(273,10201530392),(275,12080578612),(278,14228062292),(280,12282355865),(282,13422755912),(285,1369155862660497452),(286,270248416993779732),(291,58829375463459),(294,1080961229026295973),(295,16175177884),(301,16107110512),(306,12214796342),(321,481935193612443703),(322,213862461562910),(327,16107618398),(332,58829576822837),(338,983146),(345,1765453939111059511),(346,272379151208892997842902532126),(351,15033368672),(352,8892344068356080853173),(357,132507192058014),(366,11275272232),(367,2877975834164675854366),(369,15033368671),(372,131953476305016),(375,983139),(377,3542202753600092225566),(386,72846082657525256110481568),(388,4631060530),(391,8523404690430362845334),(394,140752253845613),(400,15436021854),(401,62129588052009),(405,14647093138680357363778),(406,441402796966076469),(411,4132421980222996709406),(414,105016045346968),(415,235231277369251942769885536290),(417,1085497817962127541),(418,12953493668),(420,1062973221883183297),(422,1071978770998075587),(423,1040445326463647806),(428,15101305004),(429,3136257265096450080786),(440,98966247522361),(442,14295867593),(443,7822234731155253559447),(446,1085491220087251137),(449,905332939461943454),(455,132505916678317),(459,23576488659887275137712132),(460,53332622811205),(463,127558852468899),(464,110514207645849),(465,131957301846188),(469,100615381172318),(470,118760075092121),(472,123157383282784),(473,16107110511),(475,101553901350688712183808008),(479,269903269469962134528287080452),(481,15101239444),(487,55312820688220437656838164),(494,132506654941337),(496,100063611994194),(500,810731503931039785),(504,1085482422651699358),(511,46733002711075),(515,633898146159847200014126514328),(519,544967994061987881),(530,1076486768202145989),(544,1085491219550142645),(547,132506655039689),(551,127005875314841),(557,15101321390),(560,8781690619464139595927),(565,972878135094550631),(572,3579082716103880130606),(620,5503410211),(622,58829979541554),(628,77378373745326066140307616),(635,810731502924636181),(638,8781690621113876734121),(640,954870333856481429),(645,1085491219550183577),(649,77379554490087315307069596),(658,62129588101175),(670,8892402623949208944833),(688,8892371081156141301924),(689,1008905833139126424),(694,131956831166555),(703,1062973221883093173),(716,1085491220087054496),(718,132506654728361),(721,127005875314751),(727,12752183335),(733,12818694238),(749,252231819058208793),(757,1035928530884771990),(772,7584178250),(773,117110606307481),(774,7181082669),(775,91882494613610099357548552),(786,7181492294),(787,12953493541),(789,120960574496916),(801,7584178238),(803,132506722296015),(813,382836208453361689),(815,1957950),(816,1085491218207907993),(821,436899197338927177),(828,94569275646117),(840,12215287859),(847,123157383282740),(871,7181492262),(877,58829375496247),(899,98967321206824),(901,92365486776373),(998,127008694321353),(999,7382458423),(1002,53332421550100),(1004,59380205264969),(1005,8892393620047616549033),(1012,62129789820970),(1014,4464440851153048338457),(1016,7248601124),(1017,53881774612516),(1021,6107602949),(1029,1884165),(1035,9445818439364976648352),(1038,127005875314838),(1039,6510305342),(1040,9445818439365111021737),(1055,58829979639870),(1059,7382818886),(1061,9445818460806594502832),(1066,1035941177416278213),(1068,127007083389081),(1069,117111277166742),(1071,12953493652),(1074,9445602263833278406807),(1077,113262651236535),(1081,1013431976446140573),(1083,8560329682332281020552),(1087,127558852468905),(1089,265743167897444377),(1091,7181344845),(1093,7584178244),(1098,508967238280945737),(1101,869295345141883030),(1102,7584178270),(1107,50583239802953),(1109,252230719546662932),(1111,127007083389097),(1115,15905603652),(1117,65289853013548929068187684),(1123,6308716599),(1124,7181492318),(1128,7584178212),(1134,270248416993779748),(1136,1884259),(1138,16108011614),(1140,59380540809289),(1143,7181205540),(1144,16108069021),(1148,127006345191593),(1150,131956831289382),(1151,7382769755),(1159,62129588412507),(1174,131403384914083),(1175,1008928922883293336),(1176,4464440855001540362265),(1177,819747501359702073),(1178,117110941851805),(1184,3136212235698521276441),(1190,53332018872397),(1194,53881573171253),(1201,7181320242),(1203,436899197338689561),(1205,32439351566358),(1207,3579078224600491270169),(1209,123157383282747),(1210,58830784749609),(1213,120960574849177),(1216,122059281064089),(1220,98967321264165),(1221,9445737374571684036767),(1223,59380205002793),(1227,131953476305002),(1228,59379332751396),(1235,131956428628064),(1237,123709823819924),(1241,12080406580),(1244,13893099702),(1245,7822320253360564019209),(1248,68010194880012833792606244),(1253,16108011631),(1256,100062672183355),(1258,116560447045695),(1260,103366241132713),(1262,126456051843166),(1264,106663500767381),(1265,131953476305008),(1273,954862088324022309),(1278,16108011582),(1279,1035927981934313524),(1283,15435948090),(1285,9445818456959444811977),(1287,123157382692915),(1290,954852741670437013),(1293,106115154436265),(1296,16108011711),(1304,126458065182804),(1308,873797844787806359),(1311,107214464712869),(1317,9445737374570878591129),(1328,131955623321684),(1335,62129789821008),(1338,109958746775610),(1340,46734747705364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2174433 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1f3402680a114e9 0xa3c05c8493080a 0x2c25380130b2a 0x4e01980b50116) (w 0x2e4026c40500c5 0x4c05a88e1004e 0x4c038408b8066 0x40c05c40138116)) (q (w 0x4e01980b50026 0xcc3d081030035 0x84c01e8a148037 0x1e4c47088f1014e) (w 0x4dc53c80630afe 0x5f4468879f080a 0x9c42f83450156 0xb5c179403d8006))) (q (q (w 0x1db41dc84650292 0x29bc3048643113a 0x263cf8a610012 0x88410082ab067d) (w 0x22743f4896302e6 0x234444586090c86 0x29e43c940638a92 0x113c083407189ee)) (q (w 0x214055816901ce 0x1e4a042c32714f2 0x18c3a7808500b2 0xf400481030006) (w 0x25543ba4059894e 0x238408180630e9e 0x6c01e800900b2 0x260098033094e)))) (q (q (q (w 0x45c06a80af0149 0x3a009c259080a 0x6e01d80ed069a 0x135411e80b709c5) (w 0x15fc04c807e8067 0xd2201dc4850006 0x17240b4803f0186 0x38a01ec4850006)) (q (w 0xe8c263403f87d2 0x286c1ac845b0afe 0xc2e482c513b2 0xc50d845a80b3) (w 0xa3c02980ce80c7 0x124c00240538012 0x1646387cf05aa 0x1fa2032c1ab00c9))) (q (q (w 0x190a03fc7b1134e 0xc241ca802d054e 0x283c151808314de 0x2cc3b8874b00fe) (w 0x1a2c3d8871d134e 0x1fe2d18096805b 0x1fc016408380a6 0x53a03fc0530012)) (q (w 0x2401680859396 0x2624468402d80fe 0xb44cb897300ff 0xa8c3a3402d8012) (w 0xa8c390408b8e32 0x10c44d80568133 0x192021c0e70742 0x1ebc2358443089a))))) (q (q (q (q (w 0x13544c78735089e 0x243d880b30e96 0x260202bc02d00a6 0x22543b585b50926) (w 0x113c4e587750a66 0x19602b8053005a 0x196032807f132d 0x1944b9844f0109)) (q (w 0x15c01680530012 0x8c40e48088805b 0xb3c1a789e080af 0x23e440e807d037a) (w 0x1f647f87b080cb 0x272c0be802711a2 0x217c1a2818f00ca 0xc0048053005a))) (q (q (w 0x234404b87b080cb 0x82c0ee82cf02fa 0xb141a28065032a 0x14c004802d0006) (w 0xb3c32f846080ff 0xa2414681f50706 0x1fc0e1839f03b2 0x196029800300ca)) (q (w 0x288403f81790511 0x14c016834500ca 0x8ac126402d8006 0x31442c805680cb) (w 0x2404187b280ff 0x5d40d64083805a 0x1dc1128149056a 0x23f42b689fd11ca)))) (q (q (q (w 0x20c3de89cb0f72 0x1ecc029827b039a 0x278c03bc009005a 0x1f540134083805a) (w 0x243d981c50f42 0x26001885f0156 0x2447e8a210b5d 0x217c05583cf0f2a)) (q (w 0x1ef40be88ef0632 0xc0298083068a 0xb403b873b0e46 0x1fcc03f87948013) (w 0x5f43de87a109aa 0x20c16283450c16 0xc029802d0012 0x1e744b7871e8013))) (q (q (w 0x304388402d8f5e 0x243c12d40538eb6 0xa940138009057e 0x23c404340778012) (w 0x211c1ba83390692 0x10f41e1803d00ea 0xecc00185c9090a 0xf6004821b00ee)) (q (w 0xf4116829901b5 0xf600482a5044e 0x89c13282510241 0x8d203ac00905de) (w 0x28c03a88af0fb2 0xf601e800905de 0xf411684850061 0x2403b80a3054a)))))) (q (q (q (q (q (w 0x29c046857e8063 0xf8201ec003058a 0x1014039844500b2 0x86c01380a3045a) (w 0xc401e800905de 0xf421e803a807b 0x149413240318062 0x8d406d82a5115e)) (q (w 0xafc12d83b3112a 0xee00480a30062 0xc401d82e30641 0x227412d40318012) (w 0x113c02588768077 0x16626a8070807b 0x1ce3b1832d0e9d 0x1054196847b040d))) (q (q (w 0x26c12388870ff6 0x1d6203ac405064e 0x1cc03a874502f6 0x3fa039c40500b2) (w 0x9a03ac003002e 0x18401e81cd00e6 0x1d4001824b0a12 0x12fc21a40738062)) (q (w 0x14c405484930fb6 0x139c0fb84e50b7a 0x34c0ce856102fa 0x220c2ed896b0126) (w 0x9443b684d50c1a 0x1e7c38c89d50eb6 0x171c03986830e8e 0x1424030803d0016)))) (q (q (q (w 0xc403a80030496 0x1f6c1fc834880e7 0x1cc242843d0056 0x142400185c700c2) (w 0x259c388402b8062 0x1d12039c32d0ebe 0x164039874b0cd6 0x142401e8027080a)) (q (w 0x1f202cc0030496 0x1514013840512c6 0x16400b81130d22 0xc41258509007a) (w 0x1202cc02b0006 0x1d6c3b688c70932 0xf400580590f36 0xc428480030496))) (q (q (w 0x262c18740058056 0x13f41f8403d90ca 0x77c01e82cb0b1a 0x14047834b1096) (w 0x1424001824b0b8e 0x16f2002c02b0062 0x99417180db05aa 0x16626a807c807b)) (q (w 0x119c29a81f1056d 0x220c41f85bd021a 0x1c7416a85970c1a 0x1ce47f868b0ee2) (w 0x1d7a03ac8ff0e95 0x16403a807311fe 0x166005869100fa 0x1ce284887f004e))))) (q (q (q (q (w 0x4f40398a4b01c1 0x191c036800f0a8a 0xac00284470b3a 0xc412585c70a12) (w 0x16c15240058006 0x1014035400f8006 0x9fc41f80f88057 0x1c643b6869109ba)) (q (w 0x1e7c4ea875b0f3a 0x9c405802b0016 0x1d3a015c00511c2 0x674023405b8132) (w 0x1d343f986cf02fa 0x101401c406b8e8a 0x2554037877280db 0x92c038806b080a))) (q (q (w 0x202c202800300c2 0x11ec453406b91c2 0x189419d81b70202 0x23a429a8537080a) (w 0x97433787450e9a 0x16c1b8825304be 0xc030800f00d6 0x2a43f8405b80da)) (q (w 0x78c1be817d09ce 0x1b3c19c819d0866 0x22c3b682530c4a 0x16c3a3879f0f3a) (w 0x2384025824b0b8e 0x140188061001e 0x9c01580630006 0x16641828348801f)))) (q (q (q (w 0xc0b480170892 0x3bc04088548057 0x18c43985128097 0xf0c1c784230096) (w 0xac0078485087a 0xc01885c700c2 0x74c3c7400f800a 0xae202802d0412)) (q (w 0xac3a582090e99 0x1e6c51888fe8057 0x3c002802b005b 0x283c2cb402b804e) (w 0x10140b882cf103e 0x238400780310006 0x3c002802d000a 0x14542e3884b03be))) (q (q (w 0xc401580030496 0x283c0c1402b804e 0x10c056402d8f5e 0x9c47f802c8087) (w 0xc0158005003e 0x53c3cd402d801e 0x3c002801f005a 0xbfa00fc0030056)) (q (w 0xc164816d0b76 0x5dc51f80468057 0x15041278131050e 0x62c1808171019a) (w 0x92c1d580ed0056 0x1400a803d05c6 0xc4007801f0b8e 0xeb404a40158006))))))) (q (q (q (q (q (q (w 0xc040b881610057 0x110c027804303be 0x92c1528015002e 0x7c2e3800f000a) (w 0x16200ac0030062 0x3f438e875f0bb6 0x281a016c00b0d22 0x207c4ee88c913a2)) (q (w 0x14016849511fe 0x71a016c027001e 0x5f43f882670a62 0xa8c367819d008e) (w 0x1ebc3d8871d141e 0xc12585c70e96 0xb24497801a807b 0xbe417f828b03be))) (q (q (w 0x23fc2dc8545059e 0x92c2e3803d092a 0x140168a1b0006 0xc0188027001e) (w 0x109442d4015802a 0x18ac1d280fb0b16 0xbfc0ef85ab12f6 0x6e00185c705f2)) (q (w 0xc0442a85ab12f5 0x26e425280950866 0x110c00d80df0b8e 0x10c00d83ad0006) (w 0x92c2e380170886 0x3c00f80150006 0xaa002c031000a 0xd642b180f3018a)))) (q (q (q (w 0x9cc2d882710326 0x205c04f814d049e 0xc2e382c51042 0x1102002c031000a) (w 0x1dd2007c003058a 0xba200ac763118e 0xa2200bc009000a 0x16dc16781dd00ca)) (q (w 0x5c16283450766 0x6e00480050006 0x624001801d09c9 0xbbc00d800505ba) (w 0x514237401d844e 0x207c00882df0b2a 0x155c2aa851f0a6a 0x262426a85b5131e))) (q (q (w 0x125433b872b0eea 0x7e00281630e16 0x65c02086230c1d 0xaf43c7871d0057) (w 0x237421f84430a6a 0x1a2c45d84e5001a 0xec2016c4d50312 0x14013827b003e)) (q (w 0x76002869f003a 0x47c0d0831503dd 0x3f402e8377142a 0xd1442f82c500ae) (w 0x135400287710d16 0x9c3cd84050f62 0x6c00185c7003a 0xbc1a18044803f))))) (q (q (q (q (w 0xbe0018345000a 0x4cc0e481fb0511 0x140178057003e 0x742e38345004e) (w 0x101a00fc0030036 0xb142e3860b126a 0x7400f802f8006 0x92433c401b8036)) (q (w 0x171c002828905f2 0x760018345058a 0x1d2c3cd805f0f61 0x4200fc0050e6a) (w 0xe041cb40318732 0x11a40a08247013a 0x10143ea847902be 0x1554095881f08e6))) (q (q (w 0x263a01ec4950b6a 0x24412889f3077e 0xf43a387310eb6 0x10e0058055000a) (w 0x159c02180230f3d 0x6c00289730012 0x1dc200fc027003e 0x1cd43a587b1005a)) (q (w 0x8e0048567000a 0x1354477803109c9 0x1c2c00a80551312 0x1a440058005092a) (w 0x2c3488023004e 0x6c00f80050d3e 0x144c782dc803f 0x7c11382ef0146)))) (q (q (q (w 0xa1431a8024803f 0x23fc4a681410aaa 0x1d6c24a8473080a 0x1dc2011c75f0ec6) (w 0x963cd87b10506 0x544ea86770079 0x9424a881f118e 0x2401385670046)) (q (w 0x10141f040158036 0x54116801b004e 0x70200ac01505de 0xb4415983370302) (w 0x35c033401b85a6 0x9fc14081a3033e 0x102c20682590036 0x7c01780088037))) (q (q (w 0x20fc00d4023802a 0x5200dc2d5001a 0x125401d801f005e 0x9c01182a5057e) (w 0x4400c8620802b 0xc9418e82190476 0x1e2c27287ed1262 0x135402f818909ce)) (q (w 0x17c3874011801a 0xc9401540198e32 0x44273878b1106 0x3426a818900be) (w 0xedc05884188023 0x101444383270082 0x8400887470e8a 0x46002803f001a)))))) (q (q (q (q (q (w 0x220c26e832b0269 0x13943b6853504a6 0x13540c4805f09ce 0x24b40aa401f801a) (w 0x282c21b845b01a2 0xfec00185c9088a 0xc0c18883390e7e 0xd6c05e819b000e)) (q (w 0x11c423d838f026a 0x136412f80690182 0x1d04202888712c6 0x34010801f0e8e) (w 0xd5c26a8003000a 0x542538011002a 0x64002803f0ace 0x1c840c48940800f))) (q (q (w 0x1c3cf874f0eea 0x165a003c005007e 0x1cc426a84050e0e 0x1e00280070e72) (w 0x362cc8035021d 0xc0b480050e7e 0x94c2cc80a88033 0x17c27384e50eda)) (q (w 0x5a42e480190312 0x6600a84d50006 0x1400c800d0015 0x54001800702d2) (w 0x6400687628033 0xc0038169000a 0x343944019802a 0xc00381690032)))) (q (q (q (w 0x1d02003c015000a 0x612006c7470506 0x443ce83fb0a0e 0x3402f871912ea) (w 0x1242b38015094e 0x196c3904011800a 0x46008879f0e9e 0x9ac4b580370211)) (q (w 0x1e740c4844907ba 0x3402f876d12ea 0x440b4800b000a 0x9ec34880150006) (w 0x103c03d826a801b 0x10141ff895500f2 0x1e7c3a787750312 0x9ec0058691001a))) (q (q (w 0x6d4398400b800e 0x1c00587390e4e 0x36a003c027000a 0x8b4113840512aa) (w 0x5c00382ef004e 0x128409d8854800f 0x1442898087067a 0x16c41a482c906ea)) (q (w 0x26ac1c7850b0b92 0x1214001843d0846 0x108c18c88b70017 0x540048485087a) (w 0x10400d8962801b 0x1a444ff84470e8a 0x1d04387800d0e7e 0x19bc39389b30e9e))))) (q (q (q (q (w 0x142c01f80270ace 0x1c00180150012 0x1604274400d800a 0x59c43984d108b6) (w 0x10f4005824f0b52 0x2e00184850b92 0x22ac39c80330e55 0x2ac21186910632)) (q (w 0x344d5843d0016 0x142c01f85c9090a 0x1c00180150012 0xa7c4e0400b800a) (w 0xb740c4850b0446 0x121406d8253000a 0x96a006c003002a 0x89c152800d0646))) (q (q (w 0x14003800b05ba 0x2e31384e4800f 0x17aa006c0030b26 0x140451c853d0abe) (w 0x217c160886b142a 0xc3308005003a 0x116c09140118916 0xb1400e82c105c2)) (q (w 0xa44cc40178006 0x135c3c980790026 0x3dc3cf87210ec6 0x3401c89630b2e) (w 0x47c2988661004e 0xc0ea8017049e 0x3600a80070012 0x1d6c00d81cf0125)))) (q (q (q (w 0x1394341879f0e32 0x5c0068591080a 0x9c2bf853103aa 0x2400186610ace) (w 0x14a006c015000e 0x44b186db04be 0x1d8c00980c08033 0x400c879f0e42)) (q (w 0x25d43ce400189b2 0x3dc4dd40138eb6 0x1c643ad80130036 0x420286830f3e) (w 0x11c41ac801103fe 0x19842b38027001a 0x5400380090006 0x1db426a804c8003))) (q (q (w 0x1c01380010eea 0x7542bf4001802a 0x360018011002e 0x1cc439582830e51) (w 0x3449980010e72 0x243308027000a 0x3c0018015000e 0x600a80070012)) (q (w 0xc17780a30015 0x70002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h32 h44 h50 h52 h58 h59 h61 h63 h64 h92 h107 h114 h125 h126 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2174433 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u6 Z1063 6),Z2061,Z3424⟩,⟨(R u71 Z311 71),(R (R Z1345 u59 59) u155 155),(R Z2354 u62 62),Z3916⟩,⟨Z564,(R Z1639 u92 92),(R Z2645 u123 123),(R Z4005 u117 117)⟩,⟨(R u50 Z849 50),Z1869,Z2901,(R Z4094 u32 32)⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),(R u7 Z1124 7),Z2161,Z3547⟩,⟨(R u1 Z379 1),Z1390,(R u107 Z2413 107),Z3943⟩,⟨(R u6 Z635 6),(R u50 Z1701 50),Z2704,(R Z4027 u117 117)⟩,⟨Z902,(R u70 Z1938 70),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4119⟩⟩,⟨⟨Z161,Z1194,(R u107 Z2252 107),Z3750⟩,⟨Z453,Z1518,Z2473,(R Z3962 u109 109)⟩,⟨(R u7 Z695 7),(R Z1772 u43 43),(R u126 Z2794 126),(R Z4049 u93 93)⟩,⟨Z937,(R u7 Z1976 7),(R u126 Z3302 126),Z4162⟩⟩,⟨⟨(R u70 Z275 70),Z1269,Z2269,Z3900⟩,⟨(R u107 Z504 107),Z1565,(R u50 Z2560 50),Z3985⟩,⟨Z771,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2839,Z4071⟩,⟨Z990,Z2025,Z3352,Z990⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u6 Z1077 6),(R u57 Z2074 57),Z3446⟩,⟨Z315,(R (R (R Z1370 u89 89) u92 92) u123 123),(R u126 Z2369 126),(R Z3922 u109 109)⟩,⟨Z575,(R u1 Z1649 1),Z2680,Z4009⟩,⟨(R u50 Z860 50),(R (R (R Z1904 u69 69) u109 109) u117 117),Z2908,(R Z4099 u32 32)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u7 Z1130 7),(R (R Z2167 u105 105) u122 122),Z3613⟩,⟨(R (R Z417 u89 89) u105 105),Z1431,Z2439,Z3947⟩,⟨(R u6 Z648 6),(R u50 Z1710 50),(R (R Z2721 u61 61) u181 181),Z4033⟩,⟨Z913,(R u70 Z1947 70),(R u126 (R u125 Z3193 125) 126),(R (R Z4135 u109 109) u117 117)⟩⟩,⟨⟨Z188,Z1204,(R u107 Z2256 107),Z3813⟩,⟨Z463,(R u126 Z1523 126),Z2483,(R Z3969 u117 117)⟩,⟨(R u7 Z706 7),Z1778,(R u63 Z2808 63),(R Z4054 u109 109)⟩,⟨Z947,(R u71 Z1991 71),(R u126 Z3306 126),Z947⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z1292 u58 58) u154 154),(R (R Z2297 u61 61) u173 173),Z3904⟩,⟨Z512,Z1615,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R Z3989 u32 32)⟩,⟨Z784,Z1828,(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R Z4077 u32 32) u93 93)⟩,⟨(R Z1001 u92 92),Z2035,Z3375,(R Z1001 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u70 Z1100 70),Z2117,Z3491⟩,⟨(R u7 (R u6 Z319 6) 7),(R (R Z1374 u89 89) u123 123),(R Z2377 u109 109),Z3928⟩,⟨(R Z579 u92 92),(R Z1661 u161 161),Z2690,Z4017⟩,⟨Z876,(R u6 Z1914 6),(R u57 Z2926 57),Z4107⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1153 71),(R u107 Z2214 107),Z3666⟩,⟨Z431,(R (R Z1450 u61 61) u157 157),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3951 u93 93)⟩,⟨(R u70 Z670 70),Z1724,Z2753,Z4037⟩,⟨Z923,Z1952,(R u126 (R Z3210 u122 122) 126),(R Z4142 u117 117)⟩⟩,⟨⟨(R u6 Z256 6),(R u57 Z1220 57),Z2260,Z3825⟩,⟨Z472,Z1545,Z2487,Z3973⟩,⟨(R u71 Z726 71),(R u107 Z1786 107),(R u63 Z2815 63),Z4059⟩,⟨(R Z972 u148 148),(R u71 Z2002 71),Z3310,(R Z972 u148 148)⟩⟩,⟨⟨(R u7 Z294 7),(R (R (R Z1317 u89 89) u92 92) u122 122),Z2329,Z3908⟩,⟨Z527,Z1627,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3993⟩,⟨(R u1 Z795 1),Z1846,(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4082 u93 93)⟩,⟨Z1019,Z2043,Z3382,Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1116 7),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3519⟩,⟨(R u71 (R u70 Z345 70) 71),Z1383,(R u63 Z2392 63),Z3932⟩,⟨(R Z601 u5 5),Z1693,(R Z2694 u114 114),Z4021⟩,⟨(R Z896 u114 114),(R u6 Z1923 6),Z3052,(R Z4114 u109 109)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1184 u32 32),(R (R u107 Z2221 107) u123 123),Z3697⟩,⟨Z440,Z1481,Z2465,Z3955⟩,⟨(R u70 Z677 70),Z1746,(R u50 Z2765 50),(R Z4043 u117 117)⟩,⟨Z929,(R u7 Z1967 7),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z4154⟩⟩,⟨⟨(R u70 Z271 70),(R u57 Z1229 57),Z2264,Z3895⟩,⟨(R Z496 u43 43),(R u63 Z1550 63),(R u57 (R u50 Z2497 50) 57),Z3981⟩,⟨Z739,Z1803,(R u63 Z2823 63),Z4065⟩,⟨(R (R Z976 u52 52) u148 148),Z2011,Z3320,(R (R Z976 u52 52) u148 148)⟩⟩,⟨⟨(R u71 Z303 71),(R (R Z1321 u92 92) u122 122),Z2334,(R Z3912 u93 93)⟩,⟨(R (R Z553 u44 44) u140 140),(R Z1635 u92 92),(R (R Z2641 u113 113) u123 123),Z3999⟩,⟨(R u65 Z821 65),Z1850,Z2893,(R Z4087 u93 93)⟩,⟨Z1031,Z2051,Z3388,Z1031⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u6 Z1065 6),Z2063,Z3425⟩,⟨(R u71 Z312 71),(R (R Z1346 u59 59) u155 155),Z2366,Z3917⟩,⟨Z566,Z1640,(R (R Z2646 u113 113) u123 123),(R Z4006 u117 117)⟩,⟨(R u50 Z854 50),(R Z1874 u5 5),Z2904,(R Z4096 u32 32)⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),(R u7 Z1126 7),(R (R Z2164 u105 105) u122 122),Z3550⟩,⟨(R u1 Z383 1),Z1391,(R u107 Z2415 107),Z3944⟩,⟨(R u6 Z638 6),Z1704,Z2710,Z4028⟩,⟨Z903,(R u70 Z1941 70),(R u126 (R u125 Z3186 125) 126),Z4120⟩⟩,⟨⟨Z162,Z1198,(R u107 Z2253 107),Z3754⟩,⟨Z457,Z1519,Z2474,Z3963⟩,⟨(R u7 Z697 7),(R u107 Z1774 107),(R (R Z2802 u114 114) u117 117),(R Z4050 u32 32)⟩,⟨Z939,(R u7 Z1977 7),(R u126 Z3303 126),Z939⟩⟩,⟨⟨(R u70 Z277 70),Z1277,Z2275,Z3901⟩,⟨Z506,Z1566,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3986⟩,⟨Z775,(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z2856 u117 117) u127 127),(R Z4072 u117 117)⟩,⟨(R Z998 u92 92),Z2028,Z3353,(R Z998 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u70 Z1095 70),(R u57 Z2081 57),Z3469⟩,⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z1371 u89 89) u92 92) u123 123),(R u126 Z2371 126),Z3923⟩,⟨(R Z576 u92 92),(R u1 Z1650 1),Z2681,Z4010⟩,⟨(R u50 Z863 50),Z1905,Z2909,Z4102⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u71 Z1142 71),(R (R Z2168 u105 105) u122 122),Z3635⟩,⟨Z421,Z1439,Z2444,Z3948⟩,⟨(R u6 Z650 6),Z1715,(R (R Z2722 u61 61) u181 181),(R Z4034 u93 93)⟩,⟨Z916,(R u70 Z1949 70),(R u126 (R u125 Z3194 125) 126),(R Z4136 u109 109)⟩⟩,⟨⟨Z189,Z1207,(R u107 Z2257 107),Z3817⟩,⟨Z466,(R u126 Z1525 126),Z2484,(R Z3970 u117 117)⟩,⟨(R u71 Z717 71),(R u107 Z1780 107),Z2809,Z4055⟩,⟨Z950,(R u71 Z1993 71),Z3307,Z950⟩⟩,⟨⟨(R u7 Z285 7),(R (R Z1293 u58 58) u154 154),(R (R Z2299 u61 61) u173 173),Z3905⟩,⟨(R u107 Z516 107),Z1616,Z2594,(R Z3990 u32 32)⟩,⟨Z786,Z1830,(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4078 u93 93)⟩,⟨(R Z1002 u92 92),Z2039,Z3376,(R Z1002 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u70 Z1102 70),Z2126,Z3500⟩,⟨(R u71 (R u70 Z342 70) 71),Z1377,Z2382,(R Z3929 u117 117)⟩,⟨Z590,(R u65 Z1670 65),Z2691,(R Z4018 u93 93)⟩,⟨Z882,(R u6 Z1915 6),(R u57 Z2927 57),(R Z4108 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1155 71),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3668⟩,⟨Z433,(R (R Z1451 u61 61) u157 157),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3952 u93 93)⟩,⟨(R u70 Z673 70),Z1730,(R u50 Z2754 50),(R Z4039 u109 109)⟩,⟨Z924,Z1958,(R u63 Z3231 63),Z4143⟩⟩,⟨⟨(R u6 Z257 6),(R u57 Z1223 57),Z2261,Z3854⟩,⟨Z474,Z1546,(R u57 (R u50 Z2490 50) 57),Z3974⟩,⟨(R u71 Z729 71),(R u107 Z1789 107),(R u63 Z2817 63),Z4060⟩,⟨(R (R Z973 u52 52) u148 148),(R u71 Z2003 71),Z3317,(R (R Z973 u52 52) u148 148)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z1318 u89 89) u92 92) u122 122),Z2330,Z3909⟩,⟨(R (R Z550 u44 44) u140 140),Z1628,(R (R Z2620 u59 59) u179 179),Z3994⟩,⟨(R u1 Z798 1),Z1847,Z2887,(R Z4084 u93 93)⟩,⟨Z1022,Z2045,Z3384,Z1022⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1118 7),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3524⟩,⟨(R u1 Z370 1),Z1384,(R u63 Z2396 63),Z3933⟩,⟨(R Z602 u5 5),Z1694,(R Z2695 u114 114),(R Z4023 u109 109)⟩,⟨(R Z897 u114 114),(R u6 Z1924 6),(R (R Z3099 u122 122) u123 123),Z4115⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1187 u32 32),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3703⟩,⟨Z443,Z1486,Z2468,Z3957⟩,⟨(R u70 Z679 70),Z1749,(R u50 Z2766 50),Z4044⟩,⟨Z931,(R u7 Z1968 7),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z4155⟩⟩,⟨⟨(R u70 Z272 70),(R u57 Z1231 57),Z2265,Z3897⟩,⟨(R Z500 u43 43),(R u63 Z1552 63),(R u57 Z2499 57),Z3982⟩,⟨Z752,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u63 Z2824 63),Z4066⟩,⟨(R (R Z977 u52 52) u148 148),Z2019,Z3321,(R (R Z977 u52 52) u148 148)⟩⟩,⟨⟨(R u71 Z308 71),Z1322,Z2336,(R Z3913 u32 32)⟩,⟨Z554,(R Z1636 u92 92),(R (R Z2642 u113 113) u123 123),Z4000⟩,⟨(R (R Z840 u89 89) u113 113),Z1851,Z2896,(R Z4090 u32 32)⟩,⟨(R (R (R Z1054 u69 69) u93 93) u117 117),Z2054,Z3390,(R (R (R Z1054 u69 69) u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u6 Z1073 6),(R u57 Z2070 57),Z3427⟩,⟨(R u71 Z313 71),(R (R Z1348 u59 59) u155 155),(R u126 Z2367 126),Z3918⟩,⟨Z568,(R u1 Z1644 1),Z2678,Z4007⟩,⟨Z856,(R Z1875 u5 5),Z2906,(R (R Z4097 u32 32) u117 117)⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u7 Z1127 7),(R Z2165 u105 105),Z3602⟩,⟨(R Z391 u137 137),Z1395,(R (R Z2432 u109 109) u127 127),Z3945⟩,⟨(R u6 Z641 6),(R u50 Z1705 50),Z2712,Z4029⟩,⟨Z905,(R u70 Z1944 70),(R u126 (R u125 Z3187 125) 126),(R Z4132 u109 109)⟩⟩,⟨⟨Z163,Z1200,(R u107 Z2254 107),Z3756⟩,⟨Z459,(R u126 Z1520 126),Z2476,Z3967⟩,⟨(R u7 Z700 7),Z1775,Z2806,Z4051⟩,⟨Z942,(R u7 Z1978 7),(R u126 Z3304 126),Z942⟩⟩,⟨⟨(R u70 Z278 70),Z1286,Z2287,Z3902⟩,⟨(R u107 Z507 107),(R (R Z1584 u93 93) u127 127),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R Z3987 u93 93)⟩,⟨Z777,(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R Z2858 u117 117) u127 127),Z4073⟩,⟨(R Z999 u92 92),Z2033,Z3372,(R Z999 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u70 Z1097 70),(R u57 Z2083 57),Z3470⟩,⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z1372 u89 89) u92 92) u123 123),(R u126 Z2372 126),Z3924⟩,⟨(R Z577 u92 92),(R u1 Z1653 1),Z2682,Z4015⟩,⟨Z866,(R u6 Z1909 6),Z2910,(R Z4104 u109 109)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u71 Z1144 71),(R u107 Z2203 107),Z3645⟩,⟨Z424,Z1440,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3949⟩,⟨(R u6 Z651 6),Z1720,(R (R Z2725 u61 61) u181 181),(R Z4035 u32 32)⟩,⟨Z919,(R u70 Z1950 70),(R u126 Z3200 126),(R Z4137 u109 109)⟩⟩,⟨⟨Z190,Z1212,(R u107 Z2258 107),Z3823⟩,⟨Z468,(R u126 Z1526 126),Z2485,Z3971⟩,⟨(R u71 Z720 71),(R u107 Z1783 107),(R u63 Z2811 63),Z4057⟩,⟨Z951,(R u71 Z1994 71),Z3308,Z951⟩⟩,⟨⟨(R u7 Z286 7),(R (R Z1295 u58 58) u154 154),(R (R Z2300 u61 61) u173 173),Z3906⟩,⟨(R u107 Z519 107),Z1621,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3991⟩,⟨Z787,Z1831,(R (R Z2883 u64 64) u184 184),(R Z4079 u93 93)⟩,⟨(R Z1003 u92 92),Z2040,Z3378,(R Z1003 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u70 Z1103 70),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3501⟩,⟨(R u71 (R u70 Z343 70) 71),Z1378,(R u63 Z2385 63),(R Z3930 u117 117)⟩,⟨Z596,(R u65 Z1673 65),Z2692,(R Z4019 u32 32)⟩,⟨(R Z894 u114 114),(R u6 Z1918 6),(R u57 Z2928 57),Z4109⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1156 71),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3689⟩,⟨Z434,(R (R Z1453 u61 61) u157 157),Z2462,(R Z3953 u32 32)⟩,⟨(R u70 Z674 70),(R Z1742 u114 114),(R u50 Z2759 50),Z4040⟩,⟨Z926,(R u7 Z1962 7),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z4144⟩⟩,⟨⟨(R u6 Z258 6),(R u57 Z1225 57),Z2262,Z3866⟩,⟨Z477,(R u63 Z1547 63),(R u57 (R u50 Z2493 50) 57),Z3979⟩,⟨(R u71 Z730 71),Z1795,(R u63 Z2820 63),(R Z4063 u93 93)⟩,⟨(R (R Z974 u52 52) u148 148),(R u71 Z2004 71),Z3318,(R (R Z974 u52 52) u148 148)⟩⟩,⟨⟨(R u71 Z301 71),(R (R (R Z1319 u89 89) u92 92) u122 122),Z2331,Z3910⟩,⟨(R (R Z551 u44 44) u140 140),Z1629,Z2627,(R Z3997 u109 109)⟩,⟨(R u1 Z804 1),Z1848,Z2888,(R (R Z4085 u93 93) u117 117)⟩,⟨(R Z1025 u5 5),Z2048,Z3385,(R Z1025 u5 5)⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1120 7),Z2156,Z3545⟩,⟨(R u1 Z373 1),Z1385,(R u63 Z2398 63),Z3934⟩,⟨(R (R (R Z630 u69 69) u93 93) u109 109),(R u50 Z1696 50),(R Z2699 u114 114),Z4024⟩,⟨Z898,(R u6 Z1925 6),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4117⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1189 u32 32),(R u107 Z2250 107),Z3706⟩,⟨Z450,Z1487,Z2470,Z3958⟩,⟨Z686,Z1752,(R Z2777 u62 62),Z4045⟩,⟨Z933,(R u7 Z1973 7),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R Z4158 u117 117)⟩⟩,⟨⟨(R u70 Z273 70),(R u57 Z1234 57),Z2267,Z3898⟩,⟨Z501,(R u63 Z1553 63),(R u57 Z2505 57),Z3983⟩,⟨(R Z760 u32 32),(R (R Z1821 u44 44) u164 164),Z2829,(R Z4068 u109 109)⟩,⟨Z978,Z2022,Z3328,Z978⟩⟩,⟨⟨(R u71 Z309 71),Z1327,Z2340,(R Z3914 u32 32)⟩,⟨Z557,Z1637,(R Z2643 u113 113),Z4003⟩,⟨Z845,Z1860,Z2897,(R Z4091 u32 32)⟩,⟨(R (R (R Z1056 u69 69) u93 93) u117 117),Z2059,Z3413,(R (R (R Z1056 u69 69) u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u6 Z1076 6),(R u57 Z2072 57),Z3443⟩,⟨(R u71 (R Z314 u69 69) 71),Z1365,Z2368,(R Z3921 u109 109)⟩,⟨(R Z574 u92 92),(R u1 Z1647 1),Z2679,Z4008⟩,⟨(R u50 Z858 50),Z1879,Z2907,(R Z4098 u32 32)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u7 Z1129 7),(R (R Z2166 u105 105) u122 122),Z3610⟩,⟨(R u65 Z396 65),Z1430,Z2435,Z3946⟩,⟨(R u6 Z644 6),(R u50 Z1707 50),Z2713,Z4032⟩,⟨Z907,(R u70 Z1946 70),(R u126 (R u125 Z3192 125) 126),(R Z4134 u109 109)⟩⟩,⟨⟨Z187,Z1202,(R u107 Z2255 107),Z3757⟩,⟨Z460,(R u126 Z1522 126),Z2482,Z3968⟩,⟨(R u7 Z704 7),(R u107 Z1777 107),Z2807,Z4052⟩,⟨Z945,(R u71 Z1988 71),(R u126 Z3305 126),Z945⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1291 u58 58) u154 154),Z2289,Z3903⟩,⟨(R u107 Z510 107),(R (R Z1586 u93 93) u127 127),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),(R Z3988 u93 93)⟩,⟨Z781,Z1826,Z2859,Z4074⟩,⟨Z1000,Z2034,Z3373,Z1000⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u70 Z1099 70),(R Z2086 u43 43),Z3472⟩,⟨(R u7 (R u6 Z318 6) 7),(R (R Z1373 u92 92) u123 123),(R u126 Z2374 126),Z3927⟩,⟨(R Z578 u92 92),(R u1 Z1655 1),Z2683,Z4016⟩,⟨Z873,(R u6 Z1912 6),Z2911,Z4105⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1152 71),(R u107 Z2205 107),Z3663⟩,⟨Z425,Z1442,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3950⟩,⟨(R u6 Z653 6),Z1721,(R (R Z2726 u61 61) u181 181),Z4036⟩,⟨Z921,(R u70 Z1951 70),(R u126 Z3204 126),Z4141⟩⟩,⟨⟨(R u6 Z255 6),Z1213,(R u107 Z2259 107),Z3824⟩,⟨Z469,Z1534,Z2486,Z3972⟩,⟨(R u71 Z721 71),Z1784,(R u63 Z2814 63),(R Z4058 u117 117)⟩,⟨Z954,(R u71 Z1999 71),Z3309,Z954⟩⟩,⟨⟨(R u7 Z287 7),Z1312,(R (R Z2302 u61 61) u173 173),Z3907⟩,⟨Z521,Z1622,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3992⟩,⟨Z792,Z1837,(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R Z4081 u93 93) u109 109)⟩,⟨Z1013,Z2042,Z3380,Z1013⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1105,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3517⟩,⟨(R u71 (R u70 Z344 70) 71),Z1379,(R u63 Z2390 63),Z3931⟩,⟨Z599,(R (R Z1687 u105 105) u113 113),Z2693,Z4020⟩,⟨(R Z895 u114 114),(R u6 Z1921 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z4110⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1163,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3696⟩,⟨Z437,(R (R Z1454 u61 61) u157 157),Z2464,(R Z3954 u32 32)⟩,⟨(R u70 Z676 70),(R Z1744 u114 114),(R u50 Z2760 50),Z4042⟩,⟨Z928,(R u7 Z1965 7),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z4153 u117 117)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z1226 57),Z2263,Z3868⟩,⟨Z480,(R u63 Z1549 63),(R u57 (R u50 Z2496 50) 57),Z3980⟩,⟨(R u71 Z732 71),Z1799,(R u63 Z2821 63),(R Z4064 u32 32)⟩,⟨(R (R Z975 u52 52) u148 148),Z2005,Z3319,(R (R Z975 u52 52) u148 148)⟩⟩,⟨⟨(R u71 Z302 71),(R (R Z1320 u89 89) u122 122),Z2333,(R Z3911 u93 93)⟩,⟨(R (R Z552 u44 44) u140 140),(R Z1634 u92 92),Z2639,(R Z3998 u109 109)⟩,⟨(R Z814 u145 145),Z1849,Z2889,(R Z4086 u93 93)⟩,⟨(R Z1027 u5 5),Z2049,Z3386,(R Z1027 u5 5)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u7 Z1122 7),Z2158,Z3546⟩,⟨(R u1 Z377 1),Z1389,(R Z2404 u43 43),Z3940⟩,⟨Z633,Z1698,Z2703,Z4026⟩,⟨Z900,(R u70 Z1935 70),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z4118 u117 117)⟩⟩,⟨⟨Z141,Z1193,(R u107 Z2251 107),Z3742⟩,⟨Z451,(R (R Z1505 u32 32) u62 62),Z2472,(R Z3961 u109 109)⟩,⟨(R u7 Z694 7),(R Z1768 u43 43),(R u126 Z2793 126),Z4048⟩,⟨Z935,(R u7 Z1974 7),(R u126 Z3301 126),(R Z4159 u117 117)⟩⟩,⟨⟨(R u70 Z274 70),(R u57 Z1235 57),Z2268,Z3899⟩,⟨Z503,(R Z1555 u32 32),(R u57 Z2506 57),Z3984⟩,⟨(R Z763 u32 32),(R (R Z1822 u52 52) u164 164),Z2838,Z4069⟩,⟨Z984,Z2023,Z3351,Z984⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1344 u59 59) u155 155),Z2342,Z3915⟩,⟨Z562,(R Z1638 u92 92),(R (R Z2644 u113 113) u123 123),Z4004⟩,⟨Z847,Z1866,Z2898,(R (R Z4093 u32 32) u109 109)⟩,⟨Z1057,Z2060,Z3422,Z1057⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
