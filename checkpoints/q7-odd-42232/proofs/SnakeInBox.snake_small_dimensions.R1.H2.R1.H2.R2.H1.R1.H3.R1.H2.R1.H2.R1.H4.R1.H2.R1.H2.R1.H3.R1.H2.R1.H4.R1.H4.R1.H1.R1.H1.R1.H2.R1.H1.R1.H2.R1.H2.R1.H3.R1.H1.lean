import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2475980 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3457353) (lf 548899) (lf 548899)) (node (lf 56628540203047) (lf 15033253984) (lf 56628540203047) (lf 56628540203047)) (lf 97926090784102505085681668) (lf 1612349146651181126)) (node (node (lf 1433759) (lf 3539315) (lf 1433759) (lf 1433759)) (lf 1433647) (lf 5167996997) (lf 13503516619794991923246)) (node (node (lf 118209782161559) (lf 12885426183) (lf 118209782161559) (lf 118209782161559)) (lf 103366241058964) (lf 680003) (lf 17249018081)) (node (node (lf 12819112095) (lf 116559507521576) (lf 12819112095) (lf 12819112095)) (lf 106115557138589) (lf 123160135106764) (lf 3211553))) (node (node (node (lf 565253) (lf 3424599) (lf 565253) (lf 565253)) (lf 8486322021408760414342) (lf 56630687948871) (lf 136905372803303)) (node (node (lf 1812127763) (lf 3506557) (lf 1812127763) (lf 1812127763)) (lf 16040452263) (lf 5436465227) (lf 1657386792661942320)) (node (node (lf 10330428900450345582600) (lf 16643981319) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12282282134) (lf 52232641372183) (lf 3326211)) (node (node (lf 87045020344130017658339344) (lf 131953475846196) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 12953575599) (lf 15101321375) (lf 3522857))) (node (node (node (lf 79790579942186610048679940) (lf 3375461) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104447385737) (lf 8486466157489704943750) (lf 59930565173323)) (node (node (lf 46732801187861) (lf 12214902838) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607919) (lf 16040845519) (lf 2039929)) (node (node (lf 2080595987) (lf 14227767313) (lf 2080595987) (lf 2080595987)) (lf 31339638497305) (lf 123709622509781) (lf 3293453)) (node (node (lf 3422855203) (lf 15033172026) (lf 3422855203) (lf 3422855203)) (lf 106115691323553) (lf 123710025179297) (lf 3359031))) (node (node (node (lf 1679493) (lf 3506539) (lf 1679493) (lf 1679493)) (lf 3288703019) (lf 8560262142083443769540) (lf 7584194637)) (node (node (lf 30238247673875) (lf 16107217008) (lf 30238247673875) (lf 30238247673875)) (lf 3959840787) (lf 132505178595529) (lf 3113020)) (node (node (lf 14832378013) (lf 100065759117336) (lf 14832378013) (lf 14832378013)) (lf 35738222026805) (lf 136904298930377) (lf 3277079)) (node (node (lf 3557105701) (lf 126457259802696) (lf 3557105701) (lf 3557105701)) (lf 5570650179) (lf 811043) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1597573) (lf 1597573)) (node (lf 96218610196643) (lf 131956831289446) (lf 96218610196643) (lf 96218610196643)) (lf 117111747322053) (lf 1612349146650951718)) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 14027432139) (lf 16175194319)) (node (node (lf 6715326495144419672198) (lf 14227767303) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103366241058964) (lf 186922681647124) (lf 17248821441)) (node (node (lf 14966579351) (lf 11275157544) (lf 14966579351) (lf 14966579351)) (lf 35738356244535) (lf 1826911) (lf 3178789))) (node (node (node (lf 1613957) (lf 3359067) (lf 1613957) (lf 1613957)) (lf 31339370061861) (lf 113812943986883) (lf 136904835915945)) (node (node (lf 10134659219) (lf 1089543) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 5302214727) (lf 141303419363537)) (node (node (lf 119307280507017) (lf 11274616849) (lf 119307280507017) (lf 119307280507017)) (lf 31339772813353) (lf 1540278906820018198) (lf 3482023)) (node (node (lf 123705863954585) (lf 109963377180726) (lf 123705863954585) (lf 123705863954585)) (lf 864796144030826654) (lf 1843297) (lf 3309867))) (node (node (node (lf 7379382255801213173892) (lf 3506533) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1044928033423917192) (lf 44535120437257) (lf 13355929156955920744490)) (node (node (lf 99516071190675) (lf 13422362629) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607913) (lf 62127843434569) (lf 25233924152)) (node (node (lf 10604478619) (lf 15033171985) (lf 10604478619) (lf 10604478619)) (lf 66524816023593) (lf 123709622509769) (lf 3244303)) (node (node (lf 3422904355) (lf 16643981370) (lf 3422904355) (lf 3422904355)) (lf 141300197630113) (lf 141302345474265) (lf 3506487))) (node (node (node (lf 918828892453732484) (lf 3375473) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315267629) (lf 8560262142083443769480) (lf 16108069068)) (node (node (lf 47832447000599) (lf 1187847) (lf 47832447000599) (lf 47832447000599)) (lf 31339638579237) (lf 132506252353741) (lf 2105583)) (node (node (lf 1302559) (lf 116558433779736) (lf 1302559) (lf 1302559)) (lf 4094124085) (lf 8265118743802991411352) (lf 3473689)) (node (node (lf 99517413499043) (lf 117661971955796) (lf 99517413499043) (lf 99517413499043)) (lf 13624729795) (lf 7181459491) (lf 3522881)))) (node (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 136355548954736) (lf 127005338443943) (lf 127005338443943)) (lf 954875284611965060) (lf 128108608413863)) (node (node (lf 663569) (lf 3539321) (lf 663569) (lf 663569)) (lf 7449468967) (lf 14027432133) (lf 1080995317645164718)) (node (node (lf 1253401) (lf 15033171975) (lf 1253401) (lf 1253401)) (lf 11437260579666835947558) (lf 121510599237781) (lf 141303419248833)) (node (node (lf 35736342749213) (lf 12080070708) (lf 35736342749213) (lf 35736342749213)) (lf 35738356211743) (lf 53332690001999) (lf 3211559))) (node (node (node (lf 319495) (lf 3318163) (lf 319495) (lf 319495)) (lf 10920688686960707141640) (lf 127007486189767) (lf 132506789159081)) (node (node (lf 15944596496403) (lf 1187973) (lf 15944596496403) (lf 15944596496403)) (lf 62125695672361) (lf 7449862223) (lf 8892402629997261095088)) (node (node (lf 972865490711134356) (lf 12214255633) (lf 972865490711134356) (lf 972865490711134356)) (lf 35737953558553) (lf 122610110881943) (lf 3178761)) (node (node (lf 123708011454617) (lf 126456051843126) (lf 123708011454617) (lf 123708011454617)) (lf 11806208975238779568176) (lf 1585320401457250336) (lf 3211569))) (node (node (node (lf 630801) (lf 3424615) (lf 630801) (lf 630801)) (lf 58827831877675) (lf 1477224663142137864) (lf 62129722712109)) (node (node (lf 99516339658901) (lf 14362386518) (lf 99516339658901) (lf 99516339658901)) (lf 3691421747) (lf 62128917192781) (lf 140754200363224)) (node (node (lf 2214830101) (lf 868369) (lf 2214830101) (lf 2214830101)) (lf 33539064487963) (lf 119311441666201) (lf 3522835)) (node (node (lf 1351717) (lf 123158187999296) (lf 1351717) (lf 1351717)) (lf 9445602264933595480224) (lf 8302034753247350751392) (lf 3391803))) (node (node (node (lf 647199) (lf 3482023) (lf 647199) (lf 647199)) (lf 90673421238059478307651620) (lf 7181279307) (lf 62129856929895)) (node (node (lf 84022336846697872777953286) (lf 10201653272) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 33538930286629) (lf 8855446076609906966672) (lf 17248936127)) (node (node (lf 6375612447) (lf 10201415704) (lf 6375612447) (lf 6375612447)) (lf 35738221977629) (lf 6375956507) (lf 3277083)) (node (node (lf 1368103) (lf 131955623329876) (lf 1368103) (lf 1368103)) (lf 4899512387) (lf 7315431461) (lf 3342661)))) (node (node (node (node (lf 1089541) (lf 3490133) (lf 1089541) (lf 1089541)) (lf 127005875298467) (lf 47834058006599) (lf 1071984270166769830)) (node (node (lf 1712273) (lf 3391869) (lf 1712273) (lf 1712273)) (lf 12819243183) (lf 15906480325) (lf 1657386792662171728)) (node (node (lf 10330320810210796666888) (lf 868359) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11437260579116744491030) (lf 118761551593620) (lf 3195139)) (node (node (lf 35736342732825) (lf 117659824472116) (lf 35736342732825) (lf 35736342732825)) (lf 11732412989545260630046) (lf 123710025162959) (lf 3408169))) (node (node (node (lf 1368199) (lf 3473761) (lf 1368199) (lf 1368199)) (lf 97318121824421) (lf 127008023044291) (lf 1080992019110232232)) (node (node (lf 46732801122323) (lf 11275378728) (lf 46732801122323) (lf 46732801122323)) (lf 91882494582086001678942224) (lf 16040730831) (lf 811091)) (node (node (lf 1269787) (lf 12885426193) (lf 1269787) (lf 1269787)) (lf 66524279136281) (lf 122060287959190) (lf 3178765)) (node (node (lf 8265006124671490523280) (lf 12885426234) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 11806208974138999439392) (lf 141302345490653) (lf 3424565))) (node (node (node (lf 1417361) (lf 3359083) (lf 1417361) (lf 1417361)) (lf 10994736874783114616866) (lf 128107668906183) (lf 7315742765)) (node (node (lf 6641530511650192507012) (lf 15436128358) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959873587) (lf 101553901350691461298487312) (lf 140754200363224)) (node (node (lf 10537361557) (lf 16643981329) (lf 10537361557) (lf 10537361557)) (lf 11584834534455803985946) (lf 123709622493337) (lf 3326229)) (node (node (lf 3020202019) (lf 136352327729216) (lf 3020202019) (lf 3020202019)) (lf 4765294659) (lf 9445746396616225063072) (lf 3244351))) (node (node (node (lf 1695889) (lf 3391859) (lf 1695889) (lf 1695889)) (lf 12684992677) (lf 113813212455107) (lf 62129856897071)) (node (node (lf 100615582834835) (lf 12080701492) (lf 100615582834835) (lf 100615582834835)) (lf 11363464596172608782356) (lf 5704933395) (lf 1827007)) (node (node (lf 6375596055) (lf 100066832859176) (lf 6375596055) (lf 6375596055)) (lf 4094074925) (lf 190221015138330) (lf 3408159)) (node (node (lf 56628003282983) (lf 14362165334) (lf 56628003282983) (lf 56628003282983)) (lf 46734412161093) (lf 195720318058532) (lf 3342663))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490121) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88858040197222780681601030) (lf 131956428636256) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 112713432342723) (lf 1612349146651181094)) (node (node (lf 1695903) (lf 3252619) (lf 1695903) (lf 1695903)) (lf 3288719403) (lf 5436448837) (lf 16175194343)) (node (node (lf 100615985488019) (lf 12886007872) (lf 100615985488019) (lf 100615985488019)) (lf 12617949348) (lf 679955) (lf 17249018049)) (node (node (lf 14966595743) (lf 117659019165736) (lf 14966595743) (lf 14966595743)) (lf 105565801250972) (lf 123160135106716) (lf 3244321))) (node (node (node (lf 1122437) (lf 3473751) (lf 1122437) (lf 1122437)) (lf 8486322024707295297670) (lf 98530627489893313900199942) (lf 132506789404873)) (node (node (lf 3422740499) (lf 3539325) (lf 3422740499) (lf 3422740499)) (lf 16040583343) (lf 5436465223) (lf 1657386792527724592)) (node (node (lf 88520954929301) (lf 16644104312) (lf 88520954929301) (lf 88520954929301)) (lf 104465886920854) (lf 1540282755446358086) (lf 3350935)) (node (node (lf 87046200935750735069642768) (lf 136351522422836) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 12953575583) (lf 14967038159) (lf 3162411))) (node (node (node (lf 79791760533807327459983364) (lf 3391845) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 792726454291169416) (lf 1646665) (lf 61030076801099)) (node (node (lf 83417800140907063963435012) (lf 1089594) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751766697) (lf 8781650092566125297862) (lf 3080313)) (node (node (lf 3959676955) (lf 14228267092) (lf 3959676955) (lf 3959676955)) (lf 66524279119913) (lf 119311441764553) (lf 3326221)) (node (node (lf 2886000675) (lf 15435874362) (lf 2886000675) (lf 2886000675)) (lf 141300197744817) (lf 141302345490641) (lf 3408183))) (node (node (node (lf 1417373) (lf 3285391) (lf 1417373) (lf 1417373)) (lf 3020251173) (lf 7969930299079227113608) (lf 7584194605)) (node (node (lf 47830433718291) (lf 16643981317) (lf 47830433718291) (lf 47830433718291)) (lf 92484965266054652776169490) (lf 132506252353743) (lf 25502253116)) (node (node (lf 12684861589) (lf 10201022488) (lf 12684861589) (lf 12684861589)) (lf 35738222026797) (lf 123709622395033) (lf 3375385)) (node (node (lf 3557138469) (lf 13422641224) (lf 3557138469) (lf 3557138469)) (lf 6644392003) (lf 7181492323) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (node (lf 100616656707747) (lf 136354877866086) (lf 100616656707747) (lf 100616656707747)) (lf 918844288368394372) (lf 13208364209366475784230)) (node (node (lf 139273) (lf 3449251) (lf 139273) (lf 139273)) (lf 3154468903) (lf 13758980293) (lf 16175194287)) (node (node (lf 7895918115861830975622) (lf 14228185172) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103366241058964) (lf 1531270608053633044) (lf 141303956250849)) (node (node (lf 14966841503) (lf 131952670539816) (lf 14966841503) (lf 14966841503)) (lf 35738356244527) (lf 6510338135) (lf 3195173))) (node (node (node (lf 1105927) (lf 3391835) (lf 1105927) (lf 1105927)) (lf 26940786647049) (lf 118210990497987) (lf 128108608430249)) (node (node (lf 10403094675) (lf 1106053) (lf 10403094675) (lf 10403094675)) (lf 62125695688745) (lf 7449731147) (lf 132507191877809)) (node (node (lf 119307817394325) (lf 11275477032) (lf 119307817394325) (lf 119307817394325)) (lf 31339772813337) (lf 1540282755446259734) (lf 3514795)) (node (node (lf 123708011454623) (lf 116560447045686) (lf 123708011454623) (lf 123708011454623)) (lf 1581121) (lf 53332689952801) (lf 3457325))) (node (node (node (lf 7379454313395251101828) (lf 3539301) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1044931881915957384) (lf 1477224663142154308) (lf 1941613)) (node (node (lf 117108257235091) (lf 13422862408) (lf 117108257235091) (lf 117108257235091)) (lf 7084346957107568115856) (lf 62128917192783) (lf 25233924152)) (node (node (lf 10470252690) (lf 15033573472) (lf 10470252690) (lf 10470252690)) (lf 66524816023577) (lf 136904298930391) (lf 3260687)) (node (node (lf 87650737709102135901454371) (lf 109964048269376) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 869299194305052832) (lf 141302345474209) (lf 3522871))) (node (node (node (lf 253969) (lf 3408241) (lf 253969) (lf 253969)) (lf 4094009381) (lf 8560262142083443753096) (lf 16108069036)) (node (node (lf 30238650327059) (lf 1105937) (lf 30238650327059) (lf 30238650327059)) (lf 31339638579221) (lf 132506252353737) (lf 2105567)) (node (node (lf 2214846491) (lf 117657945423896) (lf 2214846491) (lf 2214846491)) (lf 4094124077) (lf 9150593986187843141784) (lf 3490073)) (node (node (lf 99517413531813) (lf 123159530176596) (lf 99517413531813) (lf 99517413531813)) (lf 111063963566275) (lf 7315677253) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (lf 127005875314855) (lf 1630279) (lf 131407143297191)) (node (node (lf 1187977) (lf 3187075) (lf 1187977) (lf 1187977)) (lf 7449600047) (lf 14832771277) (lf 1974385)) (node (node (lf 18143619768341) (lf 15033491552) (lf 18143619768341) (lf 18143619768341)) (lf 11437260579666835947542) (lf 120960776315076) (lf 1157561459784024256)) (node (node (lf 35736342749209) (lf 105565196386356) (lf 35736342749209) (lf 35736342749209)) (lf 34638576148527) (lf 53332690001951) (lf 3227943))) (node (node (node (lf 581639) (lf 3375457) (lf 581639) (lf 581639)) (lf 10920724715757726105608) (lf 127008023060679) (lf 136904835670185)) (node (node (lf 29138736029715) (lf 10200743941) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446957) (lf 14027448523) (lf 9445818464107209818288)) (node (node (lf 972861642219094152) (lf 12215001142) (lf 972861642219094152) (lf 972861642219094152)) (lf 66524816023607) (lf 119311441649815) (lf 3211529)) (node (node (lf 7084274890716363292816) (lf 12214681654) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11806208975238779568160) (lf 1585320401457250336) (lf 3277107))) (node (node (node (lf 368669) (lf 3457383) (lf 368669) (lf 368669)) (lf 58827831894059) (lf 128106595147973) (lf 893035)) (node (node (lf 117108525703317) (lf 15033171973) (lf 117108525703317) (lf 117108525703317)) (lf 3959857203) (lf 62128917192777) (lf 17181909224)) (node (node (lf 4093911069) (lf 1187946) (lf 4093911069) (lf 4093911069)) (lf 33539064422427) (lf 136903762043033) (lf 3178773)) (node (node (lf 29139809902627) (lf 126456722931776) (lf 29139809902627) (lf 29139809902627)) (lf 1153027620231053472) (lf 9445746397716005191840) (lf 3440955))) (node (node (node (lf 9961593105864873607174) (lf 3506545) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686309) (lf 7181295691) (lf 62129856929871)) (node (node (lf 84023517438318590189256710) (lf 11274616839) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 33538930286613) (lf 5839167571) (lf 17248805055)) (node (node (lf 4228112411) (lf 131951596797976) (lf 4228112411) (lf 4228112411)) (lf 4362575925) (lf 190221820510282) (lf 3440925)) (node (node (lf 30239321546787) (lf 136353669906516) (lf 30239321546787) (lf 30239321546787)) (lf 46734412128323) (lf 195720318304324) (lf 3162439)))) (node (node (node (node (lf 73733) (lf 3539285) (lf 73733) (lf 73733)) (lf 127005875364007) (lf 56630151028807) (lf 127558852591782)) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 15906611405) (lf 1657386792662171696)) (node (node (lf 10330428900450345598996) (lf 1106026) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 105015642742935) (lf 120960574849172) (lf 3219847)) (node (node (lf 53328528777241) (lf 123157382692916) (lf 53328528777241) (lf 53328528777241)) (lf 106115691372719) (lf 15101321431) (lf 3424553))) (node (node (node (lf 1630343) (lf 3490145) (lf 1630343) (lf 1630343)) (lf 128104447402149) (lf 127008023109831) (lf 1117020816129196200)) (node (node (lf 29139004497941) (lf 12080021509) (lf 29139004497941) (lf 29139004497941)) (lf 91882494649641645491191824) (lf 16040714443) (lf 811059)) (node (node (lf 2080612379) (lf 12886089792) (lf 2080612379) (lf 2080612379)) (lf 35737953542185) (lf 118761685827734) (lf 3195149)) (node (node (lf 1335331) (lf 13422362682) (lf 1335331) (lf 1335331)) (lf 106115691421873) (lf 123710025212065) (lf 3473717))) (node (node (node (lf 1679505) (lf 3391851) (lf 1679505) (lf 1679505)) (lf 96218878664867) (lf 128106595147913) (lf 925805)) (node (node (lf 7822122132367603810436) (lf 868357) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691405347) (lf 114912858317001) (lf 140754200363224)) (node (node (lf 12684861595) (lf 16644186232) (lf 12684861595) (lf 12684861595)) (lf 11584825526706189451290) (lf 136903762026697) (lf 3162391)) (node (node (lf 3557072931) (lf 116561655005256) (lf 3557072931) (lf 3557072931)) (lf 5033730115) (lf 843875) (lf 3309887))) (node (node (node (lf 1302663) (lf 3424627) (lf 1302663) (lf 1302663)) (lf 15906218149) (lf 13826097355) (lf 61030076833871)) (node (node (lf 118207768879251) (lf 12214255623) (lf 118207768879251) (lf 118207768879251)) (lf 11363446580124630417428) (lf 712787) (lf 16040845503)) (node (node (lf 6375858207) (lf 11274764328) (lf 6375858207) (lf 6375858207)) (lf 4094074909) (lf 1558297153620230170) (lf 3440927)) (node (node (lf 56628540153895) (lf 131955757547606) (lf 56628540153895) (lf 56628540153895)) (lf 5167980613) (lf 1892455) (lf 3375433))))) (node (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 136354475212896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 117111478853827) (lf 13208364209366475784230)) (node (node (lf 1695919) (lf 3375481) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 7315529805) (lf 132507192058063)) (node (node (lf 118209782145171) (lf 13422362631) (lf 118209782145171) (lf 118209782145171)) (lf 12617949332) (lf 1744981) (lf 17248952545)) (node (node (lf 12819095707) (lf 123156577386536) (lf 12819095707) (lf 12819095707)) (lf 103915929829532) (lf 123160135041180) (lf 3277089))) (node (node (node (lf 1220741) (lf 3490135) (lf 1220741) (lf 1220741)) (lf 1384489) (lf 98531217785703672605851654) (lf 132506789404841)) (node (node (lf 3422773267) (lf 3383707) (lf 3422773267) (lf 3422773267)) (lf 8781505959783715651750) (lf 6376005711) (lf 132507192074449)) (node (node (lf 119307280507029) (lf 10200743953) (lf 119307280507029) (lf 119307280507029)) (lf 104465886920854) (lf 12617996332616565440534) (lf 3416479)) (node (node (lf 106113677910173) (lf 12214288438) (lf 106113677910173) (lf 106113677910173)) (lf 12819292335) (lf 14967038111) (lf 3195179))) (node (node (node (lf 110512261243017) (lf 3424613) (lf 110512261243017) (lf 110512261243017)) (lf 1044931881915957412) (lf 44535120453701) (lf 13355938164705535475786)) (node (node (lf 83418980732527781374738436) (lf 12885426181) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030833321) (lf 1712209) (lf 25233924152)) (node (node (lf 3959644179) (lf 14362001425) (lf 3959644179) (lf 3959644179)) (lf 66524279119897) (lf 136903762043093) (lf 3162383)) (node (node (lf 3422871587) (lf 868410) (lf 3422871587) (lf 3422871587)) (lf 106115557105825) (lf 123710025113761) (lf 3424567))) (node (node (node (lf 1679517) (lf 3309935) (lf 1679517) (lf 1679517)) (lf 3288703013) (lf 8560226109437932765320) (lf 893005)) (node (node (lf 30238650343447) (lf 16644087928) (lf 30238650343447) (lf 30238650343447)) (lf 1482805) (lf 123709085556937) (lf 25502253116)) (node (node (lf 14832345237) (lf 105563317338136) (lf 14832345237) (lf 14832345237)) (lf 35738222026781) (lf 136904298930329) (lf 3408153)) (node (node (lf 88253503491431971867082756) (lf 131954818023496) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 13356277955) (lf 6913024067) (lf 3473729)))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (node (lf 127004935774371) (lf 16107044970) (lf 127004935774371) (lf 127004935774371)) (lf 954873085387358340) (lf 131407277777095)) (node (node (lf 270353) (lf 3473785) (lf 270353) (lf 270353)) (lf 4228243499) (lf 14832738507) (lf 16040911055)) (node (node (lf 7896026202252887867526) (lf 14362001415) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1499191) (lf 1531270608053633044) (lf 141303956250817)) (node (node (lf 8191210140627843104918) (lf 136350717116456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356244511) (lf 6510338127) (lf 3227941))) (node (node (node (lf 73735) (lf 3440987) (lf 73735) (lf 73735)) (lf 31338833158153) (lf 127007083520195) (lf 136905372803273)) (node (node (lf 84672462880915) (lf 1187845) (lf 84672462880915) (lf 84672462880915)) (lf 62126769446959) (lf 6375989319) (lf 9445818464107210014928)) (node (node (lf 720660063086346376) (lf 12080021521) (lf 720660063086346376) (lf 720660063086346376)) (lf 66524279136309) (lf 12617996332616565440534) (lf 3547567)) (node (node (lf 106113677893785) (lf 117659958689846) (lf 106113677893785) (lf 106113677893785)) (lf 35738356162593) (lf 193520556818512) (lf 3457327))) (node (node (node (lf 237585) (lf 3359079) (lf 237585) (lf 237585)) (lf 1044931881915941000) (lf 1477220814650114056) (lf 7584194667)) (node (node (lf 99516339626131) (lf 14228168788) (lf 99516339626131) (lf 99516339626131)) (lf 8855234388183685070992) (lf 53331750395977) (lf 25233924152)) (node (node (lf 2214830107) (lf 15435874321) (lf 2214830107) (lf 2214830107)) (lf 66524279021593) (lf 123709622509721) (lf 3293455)) (node (node (lf 11208532131) (lf 116561118134336) (lf 11208532131) (lf 11208532131)) (lf 1153027620231151792) (lf 123709622460577) (lf 3178809))) (node (node (node (lf 385041) (lf 3441009) (lf 385041) (lf 385041)) (lf 7315234853) (lf 1663051) (lf 15906472108)) (node (node (lf 47832446984211) (lf 1187975) (lf 47832446984211) (lf 47832446984211)) (lf 33538661834789) (lf 8265082710607389065360) (lf 2105535)) (node (node (lf 2214846487) (lf 123155503644696) (lf 2214846487) (lf 2214846487)) (lf 4094124061) (lf 9150593986187708924056) (lf 3522841)) (node (node (lf 774711505958748292) (lf 126458065109076) (lf 774711505958748292) (lf 774711505958748292)) (lf 1613893) (lf 7315677221) (lf 3178821)))) (node (node (node (node (lf 1597603) (lf 3424597) (lf 1597603) (lf 1597603)) (lf 100617059360931) (lf 47833655337027) (lf 130857454854342)) (node (node (lf 1319057) (lf 3219847) (lf 1319057) (lf 1319057)) (lf 91277957943850287122169894) (lf 15906513101) (lf 62129856946257)) (node (node (lf 13745439023113) (lf 15435874311) (lf 13745439023113) (lf 13745439023113)) (lf 11437233557518980268054) (lf 990910679573102740) (lf 3162371)) (node (node (lf 53328528793625) (lf 109963242962996) (lf 53328528793625) (lf 53328528793625)) (lf 34638576148511) (lf 6376054863) (lf 3309863))) (node (node (node (lf 1122439) (lf 3408225) (lf 1122439) (lf 1122439)) (lf 10920724719606218145800) (lf 118211393151171) (lf 1117024664621465800)) (node (node (lf 46730922074131) (lf 10201636888) (lf 46730922074131) (lf 46730922074131)) (lf 62126769446953) (lf 14027448519) (lf 9445818464106941382832)) (node (node (lf 972865490711134344) (lf 475153) (lf 972865490711134344) (lf 972865490711134344)) (lf 31339772715033) (lf 122609976533143) (lf 3227913)) (node (node (lf 8264866511433774596240) (lf 131953610063926) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11806208975238779502624) (lf 193520556703776) (lf 3375413))) (node (node (node (lf 9887797121271134814212) (lf 3506535) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 58827831861283) (lf 119311039013063) (lf 7315742797)) (node (node (lf 117110136316053) (lf 15033475168) (lf 117110136316053) (lf 117110136316053)) (lf 3557187619) (lf 101553310987325458780586000) (lf 17181909208)) (node (node (lf 4093878293) (lf 16107044881) (lf 4093878293) (lf 4093878293)) (lf 11584834534455804051498) (lf 123709622493385) (lf 3195157)) (node (node (lf 2751766563) (lf 12885770304) (lf 2751766563) (lf 2751766563)) (lf 1153027620096835744) (lf 9445746397716005126304) (lf 3522875))) (node (node (node (lf 1302673) (lf 3539313) (lf 1302673) (lf 1302673)) (lf 12685025453) (lf 7181262915) (lf 62129856929839)) (node (node (lf 84023517546408279781031942) (lf 11275395112) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 33538661720085) (lf 696403) (lf 1958111)) (node (node (lf 6375596059) (lf 136349643374616) (lf 6375596059) (lf 6375596059)) (lf 4362575917) (lf 190221820510234) (lf 3490077)) (node (node (lf 56627600613411) (lf 123159664394326) (lf 56627600613411) (lf 56627600613411)) (lf 5167947843) (lf 195720318304292) (lf 3211591)))) (node (node (node (node (lf 172037) (lf 3359063) (lf 172037) (lf 172037)) (lf 6715398561535624495238) (lf 56630687899719) (lf 1071984270166769830)) (node (node (lf 1812111379) (lf 3441021) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 8707854109071898132676) (lf 13577312605488510795824)) (node (node (lf 10330428896601853558792) (lf 16107044871) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12752183462) (lf 990910679573102740) (lf 3227907)) (node (node (lf 53330676293661) (lf 126455917625396) (lf 53330676293661) (lf 53330676293661)) (lf 106115691372703) (lf 123710025162911) (lf 3457321))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (lf 128104984289447) (lf 7896134315035445444742) (lf 1117024664621220008)) (node (node (lf 46731190542357) (lf 12080685108) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783081) (lf 14966972615) (lf 679987)) (node (node (lf 32437539397651) (lf 13422362641) (lf 32437539397651) (lf 32437539397651)) (lf 35737953542169) (lf 999917878962077846) (lf 3244301)) (node (node (lf 2617548835) (lf 14227767354) (lf 2617548835) (lf 2617548835)) (lf 106115691421857) (lf 123710025179345) (lf 3506485))) (node (node (node (lf 1286277) (lf 3441003) (lf 1286277) (lf 1286277)) (lf 11544125602) (lf 128107132035269) (lf 7584194637)) (node (node (lf 7822230220957683957892) (lf 1089642) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3691405331) (lf 123709085573325) (lf 3113068)) (node (node (lf 10805813397) (lf 92369177608216) (lf 10805813397) (lf 10805813397)) (lf 11584834533905444192282) (lf 119311307448473) (lf 3211543)) (node (node (lf 29140078370853) (lf 117661166649416) (lf 29140078370853) (lf 29140078370853)) (lf 5570601027) (lf 876643) (lf 3350935))) (node (node (node (lf 1433735) (lf 3473779) (lf 1433735) (lf 1433735)) (lf 15906349229) (lf 13691871426) (lf 61030076833839)) (node (node (lf 100615985504407) (lf 12214919222) (lf 100615985504407) (lf 100615985504407)) (lf 11363464596172608667668) (lf 5839151171) (lf 140753462083774)) (node (node (lf 86441664369572614550798358) (lf 105564391079976) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 95507501207548606221221916) (lf 123709890928845) (lf 3522847)) (node (node (lf 56628003266595) (lf 136353804124246) (lf 56628003266595) (lf 56628003266595)) (lf 5704851525) (lf 56631493189671) (lf 3408201))))) (node (node (node (node (node (lf 1335429) (lf 3342667) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 15435907174) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 117111747289283) (lf 1612345298024710182)) (node (node (lf 927837191354318982) (lf 3408249) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228259887) (lf 7315497029) (lf 132507192058031)) (node (node (lf 118209782210711) (lf 13422878792) (lf 118209782210711) (lf 118209782210711)) (lf 12148048020) (lf 186922681647172) (lf 17248952513)) (node (node (lf 12819095703) (lf 126455112319016) (lf 12819095703) (lf 12819095703)) (lf 1564735) (lf 121510263619740) (lf 3522851))) (node (node (node (lf 1351813) (lf 3539287) (lf 1351813) (lf 1351813)) (lf 26940786663461) (lf 98531217821735768159698950) (lf 136904835915977)) (node (node (lf 82814444134824463330082835) (lf 1105925) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1450033) (lf 7449747535) (lf 132507192074417)) (node (node (lf 119307817394327) (lf 10201735192) (lf 119307817394327) (lf 119307817394327)) (lf 35737953558581) (lf 1540282755446358038) (lf 3449251)) (node (node (lf 106113677910169) (lf 105565330604086) (lf 106113677910169) (lf 106113677910169)) (lf 12819292319) (lf 1008928926440472734) (lf 3244331))) (node (node (node (lf 6198790635083801870468) (lf 3457381) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560081976655523119240) (lf 40136939708425) (lf 13355938164705535475754)) (node (node (lf 83418980840616371454885892) (lf 12885991488) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132504104607917) (lf 53331750412361) (lf 25233924152)) (node (node (lf 10404224882845128286226) (lf 14362484822) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953443865) (lf 119311441764505) (lf 3211535)) (node (node (lf 6644097059) (lf 16107044922) (lf 6644097059) (lf 6644097059)) (lf 141300197728417) (lf 123709890961617) (lf 3473719))) (node (node (node (lf 1679533) (lf 3342703) (lf 1679533) (lf 1679533)) (lf 4094042157) (lf 8560262138234951729288) (lf 892973)) (node (node (lf 47830836387863) (lf 139271) (lf 47830836387863) (lf 47830836387863)) (lf 33538930286643) (lf 132505178579145) (lf 25502253116)) (node (node (lf 14832607389) (lf 109961363914776) (lf 14832607389) (lf 14832607389)) (lf 4362575931) (lf 136903761928345) (lf 3424537)) (node (node (lf 99517145063587) (lf 136352864600136) (lf 99517145063587) (lf 99517145063587)) (lf 13624713411) (lf 6913024035) (lf 3506497)))) (node (node (node (node (lf 1597575) (lf 3342673) (lf 1597575) (lf 1597575)) (node (lf 100617059377319) (lf 16643981418) (lf 100617059377319) (lf 100617059377319)) (lf 954875284410613892) (lf 131407277777063)) (node (node (lf 401425) (lf 3506553) (lf 401425) (lf 401425)) (lf 4228243495) (lf 15906480331) (lf 16040911023)) (node (node (lf 7896026205551422750854) (lf 14362402902) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 30239992635415) (lf 186922681532436) (lf 141303956119745)) (node (node (lf 1318945) (lf 100067638165556) (lf 1318945) (lf 1318945)) (lf 35738356211759) (lf 6510338079) (lf 3162407))) (node (node (node (lf 188423) (lf 3490139) (lf 188423) (lf 188423)) (lf 10920724719606218145828) (lf 118211393167559) (lf 136905372803241)) (node (node (lf 1220629) (lf 1089553) (lf 1220629) (lf 1220629)) (lf 35737416605737) (lf 7449731143) (lf 9445818464107210014896)) (node (node (lf 7969714099905612644488) (lf 12080783412) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558569) (lf 122610110881991) (lf 3383707)) (node (node (lf 123708011454621) (lf 123157516910646) (lf 123708011454621) (lf 123708011454621)) (lf 35738221944865) (lf 193520556818464) (lf 3178801))) (node (node (node (lf 368657) (lf 3408231) (lf 368657) (lf 368657)) (lf 58826892337187) (lf 1477224663142154248) (lf 7584194667)) (node (node (lf 117110136283283) (lf 14362001413) (lf 117110136283283) (lf 117110136283283)) (lf 8855301943827497320592) (lf 62127843418185) (lf 141303956185305)) (node (node (lf 1946378261) (lf 15436226662) (lf 1946378261) (lf 1946378261)) (lf 94300641405253634983526424) (lf 136903762043081) (lf 3326223)) (node (node (lf 93469629776035) (lf 117660629778496) (lf 93469629776035) (lf 93469629776035)) (lf 1153027620231151776) (lf 9445746397716005191888) (lf 3359035))) (node (node (node (lf 647185) (lf 3457393) (lf 647185) (lf 647185)) (lf 7315365933) (lf 5302231115) (lf 1957999)) (node (node (lf 47832447049751) (lf 10200743943) (lf 47832447049751) (lf 47832447049751)) (lf 33538661834773) (lf 8855378520966094717072) (lf 17248936159)) (node (node (lf 4228128799) (lf 126454038577176) (lf 4228128799) (lf 4228128799)) (lf 35738221977645) (lf 6376022091) (lf 3162395)) (node (node (lf 810742502000967812) (lf 14227947604) (lf 810742502000967812) (lf 810742502000967812)) (lf 46734143692867) (lf 6644342821) (lf 3227973)))) (node (node (node (node (lf 873787397950718084) (lf 3473749) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338427555) (lf 56629748359235) (lf 130857454854310)) (node (node (lf 1450129) (lf 3375485) (lf 1450129) (lf 1450129)) (lf 11879702695) (lf 14832738501) (lf 62129856716849)) (node (node (lf 84626873552489231146975240) (lf 15436144742) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11437260579666835849238) (lf 120960776315028) (lf 3187075)) (node (node (lf 53330676293663) (lf 116560312827956) (lf 53330676293663) (lf 53330676293663)) (lf 11732417495893935505438) (lf 6376054815) (lf 3375401))) (node (node (node (lf 1237127) (lf 3440993) (lf 1237127) (lf 1237127)) (lf 10920724719606218129416) (lf 127007486173379) (lf 1117024664621465768)) (node (node (lf 46731190509587) (lf 11274616837) (lf 46731190509587) (lf 46731190509587)) (lf 91880723694654925561987088) (lf 14966989007) (lf 9445818463007429755056)) (node (node (lf 972865490711117960) (lf 1187898) (lf 972865490711117960) (lf 972865490711117960)) (lf 66524279136297) (lf 122060287959238) (lf 3260681)) (node (node (lf 8265006124671624773776) (lf 136351656640566) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 11806208975238511067168) (lf 123710025212121) (lf 3391797))) (node (node (node (lf 1286289) (lf 3539303) (lf 1286289) (lf 1286289)) (lf 10994520702001000833058) (lf 128107132035271) (lf 7315742765)) (node (node (lf 117110136348821) (lf 15435874309) (lf 117110136348821) (lf 117110136348821)) (lf 3557187603) (lf 101553901283135817486237712) (lf 16712007896)) (node (node (lf 10478020867438799962132) (lf 16107315312) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 11584834534455804051482) (lf 136904298930389) (lf 3277077)) (node (node (lf 29140078338083) (lf 131954281152576) (lf 29140078338083) (lf 29140078338083)) (lf 1597507) (lf 9445746397715736690848) (lf 3277117))) (node (node (node (lf 1433745) (lf 3359091) (lf 1433745) (lf 1433745)) (lf 15906250925) (lf 12175328513094859710530) (lf 62129856897103)) (node (node (lf 87421443301523) (lf 12080021511) (lf 87421443301523) (lf 87421443301523)) (lf 11363464596172608782372) (lf 5704933443) (lf 1958079)) (node (node (lf 4228112407) (lf 98967321215016) (lf 4228112407) (lf 4228112407)) (lf 4362575901) (lf 190221820444698) (lf 3522845)) (node (node (lf 30239724216359) (lf 126458199326806) (lf 30239724216359) (lf 30239724216359)) (lf 5704818755) (lf 195719646969892) (lf 3227975)))) (node (node (node (node (lf 303109) (lf 3408215) (lf 303109) (lf 303109)) (lf 8486285992611741450374) (lf 56630687883331) (lf 130857387475110)) (node (node (lf 3422724115) (lf 3473789) (lf 3422724115) (lf 3422724115)) (lf 12819226791) (lf 1695823) (lf 13577312605488510795824)) (node (node (lf 10330428900450345598984) (lf 16107233392) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12752183446) (lf 1761367) (lf 3260675)) (node (node (lf 53330676293657) (lf 12080463924) (lf 53330676293657) (lf 53330676293657)) (lf 12953575607) (lf 15101321423) (lf 3506473))) (node (node (node (lf 40134926082057) (lf 3539297) (lf 40134926082057) (lf 40134926082057)) (lf 128104447402121) (lf 8486430125394151096454) (lf 61030211084363)) (node (node (lf 46732801155093) (lf 12214255621) (lf 46732801155093) (lf 46732801155093)) (lf 132503030849705) (lf 16040714439) (lf 203416228479026)) (node (node (lf 3959660571) (lf 13422960712) (lf 3959660571) (lf 3959660571)) (lf 66524816023605) (lf 122060220711062) (lf 3260685)) (node (node (lf 2885984291) (lf 14362001466) (lf 2885984291) (lf 2885984291)) (lf 141300197744829) (lf 141302345490649) (lf 3522869))) (node (node (node (lf 1417349) (lf 3457387) (lf 1417349) (lf 1417349)) (lf 1417261) (lf 128106595131529) (lf 7584194605)) (node (node (lf 1237015) (lf 16107044869) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 123709085573321) (lf 25502253116)) (node (node (lf 12684894365) (lf 98966247473176) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 136903762026649) (lf 3227927)) (node (node (lf 3020234789) (lf 123158724870216) (lf 3020234789) (lf 3020234789)) (lf 5033746499) (lf 811075) (lf 3375425))) (node (node (node (lf 1695879) (lf 3506547) (lf 1695879) (lf 1695879)) (lf 8707709976289488486564) (lf 5436448843) (lf 13503521126143398363182)) (node (node (lf 118208171548823) (lf 1105978) (lf 118208171548823) (lf 118208171548823)) (lf 103915996881045) (lf 5839151123) (lf 17249018097)) (node (node (lf 10805829783) (lf 109962437656616) (lf 10805829783) (lf 10805829783)) (lf 106115557138605) (lf 123709890928797) (lf 3178785)) (node (node (lf 56628540137507) (lf 126458870415456) (lf 56628540137507) (lf 56628540137507)) (lf 5704884293) (lf 61029808136231) (lf 3424585))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x284e19683331325 0x284c4d3833f131d 0x285e19f89a6942b 0x1462365c3330d95) (w 0x79c1834a1981aa 0x287606785189437 0x249a50fc1010a75 0x22944424a21826a)) (q (w 0x288e35f86c510ee 0x1b74512c7271139 0x28a63a38072944f 0x1cc38c88950e8d) (w 0x7fc1008a2b8006 0x28be1fe89de945b 0x1b7a518c4330a6d 0x28d632d8a3386e6))) (q (q (w 0x1f0251bc1d10be9 0x224c39c4a39914a 0xc51dc0550e2a 0x1c5638a8002947b) (w 0x1cea51fc6710c05 0x290602a873b8e36 0x78c51d47478e8e 0x1cbc4084a3b8006)) (q (w 0x1c9440985089487 0x28be51789ea948b 0xc42521ca431039 0x3a41894a4783f6) (w 0x292e39488469493 0x2bc2844a4d8be6 0x29464388852949f 0xc443018a538f8e)))) (q (q (q (w 0x3bc0768a2c94ab 0x296644d888694af 0x22943cb4a5b9086 0x19c44ff4a5d909a) (w 0xa8e151808694bf 0x225c530c8a510b1 0x1774329864494c7 0x834314861a94cb)) (q (w 0x1774326864694cf 0x1a3c25f808694d3 0xa8e25f82a294d7 0x29b640288930fd9) (w 0x14e2537c28304ad 0x177c0014a718a8a 0x1afa38dc71b0e32 0xdfc0344a7389ea))) (q (q (w 0x29de067851694eb 0x1c0453cc5650da9 0x29f62ed85f494f7 0x213253fc3fd0bed) (w 0xda417b4a81914a 0x189c30d4a8385a6 0x2a1e3278698950b 0x2a26310870b0da1)) (q (w 0x29643db4a8b8a96 0x14ea546c6c914b3 0x13d42854a8f8a86 0x148c209861a9523) (w 0x165421085229527 0x220c3fb4a9589f6 0x1b4a54bc7490fef 0x12c43004a998e1a))))) (q (q (q (q (w 0x1b3254dc4210a46 0x200a54ec729111a 0x2a7e3cf88038e56 0x2a3a54eca9d0f39) (w 0x7c41904a8f8866 0x7c00e82fa9543 0x2a961cf83249547 0x187631186830c39)) (q (w 0x1f3a553c8850d99 0x220c3c947cf8e5e 0x2aa62ed85f68f27 0x21b2555c41b0c01) (w 0x1b22556c8891116 0x2a044424aaf94b6 0x1b42559c6011563 0x292c3dd4ab58e02))) (q (q (w 0x1b4a55cc5f7156f 0x226c4094abb8e06 0x1ef255fc7fd157b 0x2b0e40c8ac1907a) (w 0x2b164238871102d 0x1cac40c4ac78a16 0x2b2e44386c69593 0x1efa566c2c90495)) (q (w 0x19bc30b47bf8e5a 0x2b4616483d4959f 0x2b4e2a0859b0a71 0x213a56ac2130641) (w 0x153c3684ad78e4a 0x2b6e1cf831e95b3 0x2b76010801d1521 0x1b5a56fc5450da9)))) (q (q (q (w 0x22643704ae18a8a 0x2b964438ae38e4a 0x226c44c4ae78d8e 0x1b4a575c88715d3) (w 0x2bbe3818aed8c52 0x21da578c4070a25 0x2bce35f87b5114a 0x1b823cec7290f39)) (q (w 0x13cc2854af586ce 0xf4a57bc021003a 0x196c53e4af98592 0x2bf631986d695f7) (w 0x2bfe39388890d89 0x2c06444888b0fc5 0x22223b7c8930edd 0x22943ef4b038e4e))) (q (q (w 0x102428947c18f82 0x2c1631686d08fbf 0x1daa583ca811065 0x226c421476b907a) (w 0x1ede44d87b69087 0x2c26395888f0d8d 0x1b42585c7b70fc1 0x1cac4504b0d8c42)) (q (w 0x20da587c8190dc2 0xa7c0434b118e4e 0x2c5621986149627 0x181a58bc2130c2d) (w 0x2c6e20e8b198bb6 0x205258ec5db0c01 0x28943dc4b1f944a 0x8400f8aa89643)))))) (q (q (q (q (q (w 0x2c965638a7e9647 0x1e6a593cb210dc1 0x1cb43d0479b9116 0x1cbc4268b188f43) (w 0x134c2284aa7954e 0x2cae32d86dc9653 0x10fa596c5890b5d 0x204c2874b2f87ca)) (q (w 0x226c41a4b318e4a 0x2c8c46b4b339026 0x13ec2c58574966b 0x2ce61b48356966f) (w 0x1d3a59dc4d30b65 0xf2a391c0730e46 0x224c3bf474f8592 0x37c56d475b8eb6))) (q (q (w 0x2cf632d86de8eff 0x10743004b3f86ce 0x8da5a1c5e31683 0x229440e4b45856a) (w 0x181c52e8232968f 0x2d26445882094bb 0x181a5a5c5530da9 0x2cd25a6c72f109a)) (q (w 0x154c36b4b4f8c4e 0x1ca442385f696a3 0xd7c3704847902e 0x221a5aac30b16a7) (w 0x194c46d4b57957a 0x2d6e2c585ae96b3 0x1b0a5aec42f0a79 0x2d7e4008729111a)))) (q (q (q (w 0x1b0a400c8711001 0x82c1904b619606 0x2d9644386c296c7 0x10bc29d4b678e4a) (w 0x8241244b698aa2 0x2db652d86c296d7 0x185a5b7c33f0d8d 0x10cc29d4b718c46)) (q (w 0x2dd62a3853a96e7 0x18525bbc6b914fd 0x10c430a4b798d06 0x2df62b185d696f7) (w 0x1ad25bfc1b10269 0x1afa5c0c68909c2 0x216443b86450ade 0x15be37288970e5e))) (q (q (w 0x216616882d31349 0x2e0e1a0803f0241 0x16c04c866d0d6d 0x1a1c35a4b8580b2) (w 0x2e2624b840e970f 0x2e2e2a7856113e9 0x185430d86870439 0x21a5c6c0150872)) (q (w 0x14fc3438685020e 0x2e3621c8b8d0c2a 0xc1a5c7c2130495 0x122c2074b91839a) (w 0x224c40243e787ce 0x201655b85f48917 0x51423a84711479 0x9542ba8573027e))))) (q (q (q (q (w 0x2b142834b9384a2 0x2e5e1fe85f3172b 0x1b745cccb671131 0x21125cec64f1737) (w 0x2e862f98b9f944e 0x2fc17c4ba387fa 0x2e9e1b986e0974b 0x14225d4c39f07a5)) (q (w 0x2eb64508bab9592 0x24ca5d5cbab111d 0x194c36e4baf9752 0x1c945d9c8991763) (w 0x2ede20e8522976b 0x17ca38ac7170e29 0xff42f94717958e 0x2eee05f85089773))) (q (q (w 0x2ee449f4bbd89e6 0x2f065138888977f 0x1525e1c3450d8d 0x18ac49f47398e72) (w 0x19345dc4bc587fa 0xb4c1b082f6978f 0x2ebc49d4bc9867e 0x25c04a833f065a)) (q (w 0x65c1c883b69797 0x2ece5d98952979b 0x90a5e7c2d10625 0x9941dc4bd183e2) (w 0x3a4294426b84d6 0x2f561af86de97a7 0x24da5ebc58b0a4d 0x1d1c0394bd985b2)))) (q (q (q (w 0x16b25edc6730e8f 0x225438c4bdd89a6 0x66405d811a8e33 0x14a4223811c97bf) (w 0x177432685f2888f 0x2f565ea830297c3 0x1afa5f1c35f0605 0x7445ea4be585b2)) (q (w 0x2fa632986de97cf 0x17ca5f5c0af060d 0xffc2f94bed8ca6 0x2f5232ac5dd0caa) (w 0x7ec3034bd58ca6 0x3a41c4831297df 0xfc420a844c97e3 0x2fd61fd85f297e7))) (q (q (w 0x1a8a5b3cb671765 0x134c34c4bf789a6 0x2896512884497f3 0x28fc4a74bfb8dca) (w 0x7c4317862912ae 0x25c0498243049a 0x2ffe113869a97fb 0x24ac2ee86710c06)) (q (w 0x24ca600c94f0ca6 0x19bc301839f03f6 0x253c60089570d66 0x254c2ee8099012e) (w 0x2ecc392886b109e 0x2d9c4ad86cf1256 0x300e16c83129803 0x250c4a583fd1651))))))) (q (q (q (q (q (q (w 0xcd4493855f0aca 0x3a4493422d845a 0x252c2a58565128e 0xc44189822717ee) (w 0xe7c49982d9045a 0x18843138957127e 0xe1c33686531802 0x16c02c86cf07a6)) (q (w 0x1ff43e18097012a 0x2ff4495893710d6 0x1c944278b6712b6 0x254c0e885dd1766) (w 0x8b65b3895b1576 0xc0a594ca2517d1 0x24bc02c80570706 0x7445fe892b03c2))) (q (q (w 0x2c7c3724bfd8bba 0x256c1168bfc9803 0x2ecc392884f16ce 0x3004284422d92a6) (w 0x21142fa4bb389e6 0x301644e8bfd8e4e 0x1fa2603c8410be9 0xff4563472d8e5a)) (q (w 0xd2c36447e99772 0x302e32989529813 0x2cea606c5dd0be9 0x86430d4b3b833e) (w 0x304610c861e981f 0x17745b6cb6d0be9 0x19bc5a0894e9827 0x25c5c286b30c42)))) (q (q (q (w 0x19b44a985dd0132 0x1b7260ac05b00b2 0x2e7c2fa4c17913a 0x254c2ee822d1833) (w 0x307627985089837 0x1ed260dcc0b1835 0x24c5c74c1f968e 0x19bc3004c21812e)) (q (w 0x30962c585ac9847 0x13cc2834c2789a6 0x24fa615c3fd1853 0x141a60ac62d182a) (w 0xad434d4c2d87fa 0x307e60f82f8985f 0x149a584cb091049 0x2d1c4424c3181d2))) (q (q (w 0x23b409b810a9867 0x30d604a809300ea 0x16ba61bc19f0b5d 0x207640e872f1066) (w 0x30e6074819f0a4e 0x2aa261dc2b50469 0x2c444444c3d83c2 0x2eba61fc5af1623)) (q (w 0x2ebe04b80950672 0x254049834b1441 0x16c02b85869443 0x148c52185069883) (w 0x310e279841d07fa 0x311640f889b10f1 0x21dc35f4c4797ca 0x20f43e448778e5e))))) (q (q (q (q (w 0x1cac4394c49904a 0xd841ab472b97ee 0x176c0ff86029897 0x2eae5d586c8989b) (w 0xcb43624c4f817e 0xbdc55b8a7e98a3 0x222c4284c5383c2 0x1f1644587c490a3)) (q (w 0x180c56bcad710f1 0x180a62ac1fb0d7e 0x31662ed8c5783f6 0x11a262dc54f0dad) (w 0x317621986270a9e 0x1b0a62fc0990126 0x31865ee8b119622 0x30b254bca9700e5))) (q (q (w 0x1ad2409c7251026 0x78453e4c638c42 0x319e0808b7498cb 0x15c02d859b0b09) (w 0x4042a3813498d3 0xccc1a58933124e 0x20ea635c0950126 0x19344a9472b8e56)) (q (w 0x1ca441c85ac98db 0x104c611472990de 0x31be16882f69847 0x31c633885e30c01) (w 0xbda639c6291255 0x2ba441a4c7583c2 0x16bc63cc6e118ef 0x2b9a63ec37318f7)))) (q (q (q (w 0x35409b4c7f86d2 0x320e32d89569903 0x2f02642ca81112d 0x32263628c878cb6) (w 0x318449f4c8b92ae 0x226436e4c619296 0x178c4a94c8d8e4a 0x2ea2647c683129e)) (q (w 0x2c6a648c097012a 0x253c495893f03f6 0x256c310862f0c5a 0x1c9442688870d86) (w 0x1b8c44b88990e5e 0xd7c35a86b30c96 0x24cc1e983d50df6 0x26404b80951922))) (q (q (w 0x2c6e5a388328df7 0x2f025c2c0971709 0x2f0635986c30c96 0x1802649cb6712b5) (w 0x67c20e85af160e 0x249c49f894b129e 0x155c3378683191e 0x1b4435a855f0ab6)) (q (w 0xc12583c099012e 0xdcc49786d50a22 0x3052288cc4106be 0x1b8444b872f109a) (w 0x2d9c4ad8b070a22 0x31042c486fb1276 0x2e9a288cc69128e 0x144237dc7251132)))))) (q (q (q (q (q (w 0x2cac4ab45118dd6 0x35461a472f8a22 0x2884499892701f2 0x3224426c3330696) (w 0x16c02b85850b6e 0x31a428889571882 0x28845b7892e9443 0x1cbc44c8725110e)) (q (w 0x28865a983ca8e5f 0x25c04a8bcb0de6 0x1c9444c872f1276 0x2c1e49786c3110e) (w 0x322a5e5c3690dc1 0x3182583cb070a22 0x35409b85b70aba 0x31042c480950126))) (q (q (w 0x16de583851112ae 0x25c04a839f1441 0x249c19c8c889443 0x16de28889570b6e) (w 0x22742db8a211265 0x24ec36188890e4e 0x1c0c64845b78e5e 0x24fc5ee894a8e4f)) (q (w 0x20d436a855b0aae 0xbda392c8990e4a 0x13ec618472f964e 0x28862ab86d49113) (w 0x255c62085890e49 0x2cac2db895b0a22 0x3202288c51112ae 0x16de04a80930abe)))) (q (q (q (w 0x191a288c6eb0a21 0x19342fa472594c6 0x2c9e231893e960f 0x42260ac64f0db9) (w 0x1d447680d5019e 0x20ee41e883a986b 0x208c43888530c01 0x1612429c41d0a46)) (q (w 0x24ea620c05700b6 0x2acc3614baf975e 0x1a0c647894f083a 0x321c3614ab38cde) (w 0x2f02634c95718c3 0x26404b8c691566 0x31042e48555127e 0x1d263a480728b93))) (q (q (w 0x2ace3618813110d 0x15c02d85c90b0d 0x2f063268c0c8b93 0x161a645c41d1639) (w 0x16c2e4895b0aae 0xbe22e4cc4100ae 0x161a40cc8191582 0x31042e489470a82)) (q (w 0x24ba2e4c05700b6 0x2d5c283484d909a 0x21c44374ac18d86 0x2eda620c6a116af) (w 0x2bd449b4c8f89f6 0x1c4444c8c919276 0x322444389571136 0x26404a85d70d8a))))) (q (q (q (q (w 0x172402b805b0b0a 0x1c044ad4c898a22 0x16142eb8c89192b 0x172404a805700b6) (w 0x2132644c5110132 0x24ec4ad833f18d6 0x322463487110e16 0x144404c80950bae)) (q (w 0x172402b805b0b0a 0x16c2c285d7192a 0x144404c809500ae 0x294441145c98b92) (w 0x16c2e48586909b 0x67c2da405780ae 0x112a634c4d30b93 0x32262698c6b87fa))) (q (q (w 0x32562ed865b1771 0x16ba3e5c7eb0f95 0x150c5184c9782a6 0x1ffe44587fe9933) (w 0x326e1d987c10625 0x1b5264ec70d0da9 0x222c3b34c9f8e06 0x211644588448ecf)) (q (w 0x1a64650cc8d10d5 0x289e51388149947 0x329e1fe8ca58a0e 0x329a40ac88b1029) (w 0x10745934ca78cb6 0x2c9e04c80930826 0x181a654c2b50d45 0x44c60e4cab83e2)))) (q (q (q (w 0x2afe55f8506995b 0x134c20e83fd0896 0x211e4238506995f 0x1d82658c2d305ed) (w 0x1cc078874b10c6 0x94014851a8e97 0x1afc62285228ec3 0x32d655b82f69967)) (q (w 0x1d12526ca4d10f9 0x2b5c30047459126 0x30c256bc41d0d7e 0x281a5f2cbe5188a) (w 0x14fa622c5db0bba 0x32d46324cb7830e 0x29345394cb583c2 0x151428b4a4d87fa))) (q (q (w 0x7841fe884694e7 0x32ee2a78b049973 0x1462616c4f51859 0x1ad265ec0250052) (w 0x2c4a15fc2bf0d16 0x178c52a4b138072 0x32fe22285ac94ab 0x1b4a43cc8790d7d)) (q (w 0xe241884cc18c5e 0x33161978cc385b2 0x13b25cbc5db172d 0xd9c4ea4495892a) (w 0x3f418f4cc7938a 0x36a665c39d1993 0x3336183830302c6 0x2a1e2698671150d)))))))) (q (q (q (q (q (q (q (w 0x14e2667c6ff0da1 0x33460ae81b70306 0x334409a845b0a75 0xefc18e4cd18202) (w 0x16cc251852299a7 0x325c3704cd58b22 0xc9266bc89d106e 0x84c18e4cd98432)) (q (w 0x337611385f499b7 0x19aa3f9c8930fe5 0x21aa334c66900ce 0x337e36f866b95d2) (w 0x176c3014ce18d36 0x1c4427586b499c7 0x339e3378ce299cb 0x3382674c63318b5))) (q (q (w 0x13142314ceb8cb6 0x193c4f74ced87da 0x2b663198ad899df 0x226644d88990dbd) (w 0x4d2678c0e912d1 0x4b2679c0450ace 0x159c36c4cf5808a 0x20842934cf78c66)) (q (w 0xc42410c4fb1116 0x1fba67cc287050a 0x1cec3d847ef9106 0xa39dc2b700aa) (w 0x337c34c47198e32 0x337e2a586d48f63 0x20e267dcae9103d 0x1ada437c86f10e2)))) (q (q (q (w 0x193c36f45cd8b9a 0x2d865b0886c99fb 0x1d0267fc6b90be5 0x1bf23a0c0551062) (w 0x1d140394d018b3e 0x226644c88868e8b 0x1ee242dc89b10b5 0x11409b47b99116)) (q (w 0x226644c86c69a07 0x292242fc87110bd 0x1142344d058656 0x1abc25c86b69a0f) (w 0x342e21d861e9a13 0x4d2686c4b50c29 0xcf41d94d0f808a 0x7942fa4d11833e))) (q (q (w 0xf9a689c6bb05b6 0x9c0f643e78052 0x7be01381ee83db 0x102a208c0290821) (w 0xa4207440b8052 0x87e01c821e881f 0x882111c0390445 0x2540db42218072)) (q (w 0xb3e04b82ce836f 0x872087c037021d 0xdc086421d8072 0x42e01b810a821b) (w 0xa8a084c0370211 0x2540da42a38076 0x29be1308a6e836b 0x6e2024c0350091))))) (q (q (q (q (w 0xd402341b9812a 0x6ce04a81b2808f 0xb32165c0970595 0x9406e42cd812e) (w 0x36e01280da81bb 0x13ba06cc02501b1 0x26427844ef8132 0x13b604c84ec89e3)) (q (w 0x1032025c0350095 0xec21f440d8052 0x10f601d843c887f 0x2e22220c03b0881) (w 0x18a46104b898052 0x2cbe01d8b2e9a2b 0x30a24ac0990929 0x24426b40c3803a))) (q (q (w 0x136604884d889af 0x10a020c01b0081 0x24426a40438036 0x1006010840089ab) (w 0x109a212c0330849 0xcc21144278066 0x81e01882068847 0x812101c0310405)) (q (w 0xbc07842058062 0x3d601780f481e3 0xada0f2c01f03c9 0x7406342b7811e) (w 0x31600e80c4818f 0x6820d1c08d0345 0x23c15c41a1811a 0xaee04782ba8573)))) (q (q (q (w 0x29aa079c02f01e5 0x19c45a14a6b8076 0x2f7e19e8bde9687 0x28b2627c345189d) (w 0xbc52b4a2d8062 0x2e360078b8c94af 0x293268bc65b1831 0x1c740014d198bba)) (q (w 0x1c7e38f80028e3b 0x152001c7210005 0x1cf402a47218e7e 0x1563a180548e7b) (w 0x29a039c74d00e5 0x1dcc0ab40a78ea2 0x1d0e3ba81568e7f 0x5f20abc77702ad))) (q (q (w 0x1de40be474d8ef6 0x5f63be817c8ea3 0x9c20e5c7870395 0x1eb414a42718f56) (w 0xb8e3d982e2852b 0x1afa3b9c87d0d7d 0x21fc35f477590f6 0x1afe44086be8eef)) (q (w 0xa52138c87104e1 0x20f4412429590e2 0x1dee41e882e8ef3 0x1db23a1c83d0e85) (w 0x1fac3ea476d8fd6 0x29e3f580a68efb 0x5f20abc7eb02ad 0x1fac0e5417d8fd6)))))) (q (q (q (q (q (w 0x1e1e45288288397 0x20aa3d5c89b0fa1 0x226c43c47ad9136 0x1dd644587748f67) (w 0x1e8a3c7c8930f1d 0x22543aa47a39126 0x1e2e44a878a8eab 0x1cd23d2c8950f49)) (q (w 0x220c3af47359106 0x1e36441878c8ebf 0x1cda38ec8830e39 0x218c38f473790c6) (w 0x1c8643187208e3f 0x1d62039c83100e5 0x1f7400147598fba 0x1563ee80548007))) (q (q (w 0x5a01bc037002d 0x229c00b407f80fe 0xae01580168fa3 0x5a01ac035002d) (w 0xec00b40398072 0x1ee03d80168077 0x5a03ec07d002d 0x23b400b47d591d6)) (q (w 0x1fae47f80168fbb 0x5a412c8f5002d 0x23c400b4829922e 0x20be47c80169057) (w 0x5a418c907002d 0x248c00b483d9236 0x21c6489801690c7 0x5a43cc8fd002d)))) (q (q (q (w 0x242c00b487b9206 0x21fe487801690fb 0x21a00bc91f002d 0x34043400b8016) (w 0x3e0078086801b 0x102043c8ab010d 0xb40214041805a 0x10604580408087)) (q (w 0x122021c08b0085 0x8c02340498046 0x12e011804a808f 0xaa3e8c0190fa1) (w 0x8c01a402b9152 0x1f5645787d4806b 0x21a3eec8b10fb9 0x230c3f540879162))) (q (q (w 0x209645c88248fd7 0x20aa414c8d91051 0x22f4417482b916a 0x20c64658830905f) (w 0x218a41ec8dd1079 0x2354438486391ca 0x21e6460887890e3 0x21f243dc8c710f5)) (q (w 0x234443f487d919a 0x5e470801690ff 0x344a440c70119bd 0x77c53e488385a2) (w 0x224e3e083b09117 0xe2419781fb0622 0xd1c1dc489585b2 0xcbc1d8489b833e))))) (q (q (q (q (w 0xcec63a48a58712 0x189c36b48a785a6 0x7b2458c55b1157 0x23ae183830504f2) (w 0x78454148ed819e 0xec01c861e91e3 0x23e659086de91eb 0x23f61b4865b11e2)) (q (w 0xc7a476c01111d9 0x59428948ff820a 0x161428949038a32 0x2582485c903120f) (w 0x2572487c347065e 0x243e48789790662 0x2802025c0930095 0x624085491394be))) (q (q (w 0x9c0128306922f 0x134c01f844e9237 0x196c3298a0c923f 0x297e2ee85f29247) (w 0x31145f64c75907a 0x337e338864497db 0x25cc4b78a8712cd 0xec01b853a9a27)) (q (w 0x1742c287609a37 0x188c30a476180c2 0x347e10b861e9a3b 0x8da690c1830369) (w 0x26ca691c34d007e 0x3a42954d258ca6 0x35c1c083048a57 0x34a65758be89a4f)))) (q (q (q (w 0x27ec4fb86710c8d 0x132c3a34d2b93f2 0xd9c1d84d2d89a2 0x12f42344d2f8712) (w 0x16940074d31896e 0xb641884d338b46 0x229e1b088a69a6b 0x34de4bb832d12f1)) (q (w 0x34dc19b8343131d 0x25f41a189929a6f 0xd2419f89769a73 0x13ec2934d399a72) (w 0x27ac2c589e89a77 0x34fe2c589989a7b 0x27b26a0c5db13ed 0xffc2834d438bb6))) (q (q (w 0x109400187f89a8b 0x1e126a3c0330952 0x35260d087858e42 0x5140d0875b01e1) (w 0x351a078c16d027e 0x9c23adc5db0bc2 0x2e4c32342718cae 0x22526a5c78714c2)) (q (w 0x159c36a4895856a 0x24404685b29a9b 0x354631386d09a9f 0x1b526a9c4d3089d) (w 0x51451e4d558abe 0xabc12882709aaf 0x1b4a138c1df06c6 0x1c7c3ab42af8c42))))))) (q (q (q (q (q (q (w 0x44c2d74d59818a 0x35762ee87b29ab7 0x2fda6afc2ab0d41 0xcec1d84d61856a) (w 0x178c4294d63856a 0x359e58d8bdc9acb 0x1f4c4168b9306a9 0x223c41d85ac8fa7)) (q (w 0x35ae59985069ad3 0x35b650684d313c5 0x140c28081431455 0x35c615a889a9adf) (w 0xbda3f9c7f30fd9 0x40418f4d7383ba 0x35de15a83b09aeb 0x28aa6bcc4cd0b59))) (q (q (w 0x1eca6bdc1f903ea 0x40429c4d7d8a02 0x47a6c0c5471aff 0x1d1a6c1c03f033e) (w 0x1b426c2c94d122a 0xf642134d878a8a 0x19241a985769b13 0x362e281871c86a7)) (q (w 0x363627b84f90e29 0xff46c7c8150a0d 0x364e0f085f89b23 0x2a360f08a8d1961) (w 0x365632e84d10d31 0xe26cbc03f08a1 0xbe26ccc00f0016 0x65c1d94d9b8182)))) (q (q (q (w 0x13cc2934d9d86c2 0x344458582f89b3f 0x159c6a84da1817e 0x23445a588b49b47) (w 0x369e2a78d509b4b 0x25c26d4c3fd0bf1 0x232a6d5c9f91696 0x141a6d6c8b51a9a)) (q (w 0x8ba1f9c4f707e6 0x141a6d7c2890522 0x283a5bbc3fd16ee 0x23c11b4db18bba) (w 0x10ec6cc4db38116 0x15445b94db58432 0x21dc6034b738202 0x36de1b08da0980f))) (q (q (w 0x1cd40fa80430465 0x2e439c873d0e2a 0x292c5bb4db98182 0x36ee3de8ac90f76) (w 0x13de27b84f90e31 0x1c6238dc5e10e35 0x2f405a873907e6 0x36f427b8baa9b7b)) (q (w 0x2c526dec7451452 0xff42264dbf8c46 0x370e0cf895e9b83 0x314a6e2c0bd0241) (w 0x29443b94c538bb6 0x13e405c85089b8f 0x2a361a18a8c89f3 0x1ab26e4c76f0e71))))) (q (q (q (q (w 0x2842934dcb896a 0x74c51e40a189fe 0x373e08081329b9b 0x37464848d5511dd) (w 0x374e2a2855f12d5 0x149a6eac0af0a2d 0x29f26ebc09b09fe 0x16ba6ecc65b17f6)) (q (w 0x37764508ddb9076 0x20926efc00d10c5 0x16445144de1801a 0x10642274de382f6) (w 0x239c0014de5898e 0x239e23b880700aa 0x2c007800d105d 0xfe42284de7925e))) (q (q (w 0xd9c0cf83b29bd3 0x37b633386de9bd7 0x36da6f7c6671115 0x354c4824db785a6) (w 0x11426a9c033005a 0x362601f844f1b12 0x8ca6f8c2150639 0x37ce016803103c2)) (q (w 0x15d26fac21b0c3d 0xd846884df7827e 0x68426887849bf3 0x6862d785ad02da) (w 0x1dd23c2c0c11839 0xd846b14dfb8bb6 0x37f63c388329ac7 0x37fe08085530269)))) (q (q (q (w 0x108a700c5671155 0x189c58a4e038fea 0x381e27985229c0b 0x354a6dbc33d1b6d) (w 0x2cf2704c8231002 0x2446964b3d86d2 0x383663b85ac9c17 0x13f42914e0f9796)) (q (w 0x384e59082f89c23 0x1f0a590cb211795 0x150c2894e1595d2 0x3866057851a9c2f) (w 0x141a70dc19d0b5d 0x121c34c4e1d89ea 0x1cb441f4e1f89a2 0x388e39a873c9c43))) (q (q (w 0x38960c7883b0b61 0x180a713cddd1795 0x34d2714c5e703ea 0x67c1db4e2b83f6) (w 0xb841ab4e2d868e 0x8cc13282ba9c5f 0xa4411a4e31846a 0x31dc36e4e338512)) (q (w 0x30746ad8d9e9c6b 0x356e40a8b491076 0x2d2440a8cad1b3d 0x38de33186de995b) (w 0x35e439c4e3986d6 0x1a8a71dc83719ae 0xdb43704e3d8562 0x1ce433086dc9c7f)))))) (q (q (q (q (q (w 0x1b5a720ce391c7e 0x15245184e438c42 0xd0c19d89d89463 0x391e2a68d7e9c8b) (w 0x364a724c35f079d 0x1eca725c3ff0cba 0xbc2944e4d8bc6 0x2642eb4e4f8066)) (q (w 0x14442ec4e51812a 0x144672880950132 0x2f82728c1e11b65 0x15c2ea4be187fa) (w 0x1a82729c0950132 0x1a6272ac091011e 0x292c3b94e5796ae 0x396e2ee87749cb3))) (q (q (w 0x2f0272ecac30a15 0x397e4228bc183c2 0x1eee3dd8a4b1781 0x174a5d2c33d1749) (w 0x2b243bb4e618362 0x1df63be88a29cc7 0x399644b87870ae5 0x1b52733c2750599)) (q (w 0x196c4c54e698e1e 0x39b672b889e9cd7 0x2fc5e18a5905f1 0x2f0e05480d894b3) (w 0x1762737c4f50ae9 0x114449e4e7189d2 0x144a739c0910116 0x12f45974e7587da)))) (q (q (q (w 0x6c409b4e778a76 0x3400780369cf3 0x28fe2f18a3e9cf7 0x28f253acd2714e9) (w 0x17dc332866707e2 0x2cc35d82d50bea 0x211417e82f70176 0x39f61b9833d0f72)) (q (w 0x2ce05982d705f1 0x14a273fc2130491 0xc5220ac4fd082a 0x28a2740c313051e) (w 0x3a162568e8382f6 0x1422743c7031695 0x2b0e1b482f91586 0x14da742ca411d09))) (q (q (w 0xcc7424e898a8a 0x37b61bc8dec9d0b 0x21c251dc1db1475 0x21c64a5800d0016) (w 0x1002745ce590be5 0x1aec17b4e8d8902 0x21143dc85f51d1f 0xddc0cc83b89d23)) (q (w 0x177472c8bc09d27 0x3a56421886a9cb3 0x39d42f94e97985e 0xcec0f08e909ceb) (w 0x2ab43624e9986e6 0xd9c44a4e9b8d32 0x3a7e3d987c29d3b 0x17ca750c4fb0ee9))))) (q (q (q (q (w 0x1102751c89d108a 0x13ac2344ea587ca 0x2fc40c850a9d4f 0x13d45dd4ea989e6) (w 0xe2474f83129d57 0x107c2108a2a9d5b 0x47c1d683169d5f 0x1e743b687cb046a)) (q (w 0xfc5e98823104e 0xc5e0fd80e9083a 0x14a41d6c84d0c0d 0x194031866c909b) (w 0x3ac606a83048cdb 0x145a606c1e31819 0x60c0db4eb38a82 0x30c45218bba9d6b))) (q (q (w 0x21dc44b4a4389e6 0x3ae632d80169d6f 0x3aee1ff83f71479 0x20a44128c531195) (w 0x14310862f0c5a 0x232a629c009000e 0x18bc3198017194e 0x3af60048007000a)) (q (w 0x1b9a75fce3517b9 0x67c1b985b518ee 0x3b0e59985ae9d83 0x18a400b8e591049) (w 0x2400380050c42 0x4cc0bf81b69cb3 0x307c6184ec5826e 0x3aa260fc4f3017e)))) (q (q (q (w 0x1de45e94ec787fa 0x3b2e2ab8cbc9d93 0xbe2452c2b51149 0x178451e48f991f2) (w 0x8c6e74ecd8bbe 0x32544144dcf804a 0x20a461e88249d9f 0x1c00286210c5e)) (q (w 0x1ae472e4c3d8012 0x7841fe8a7f05f6 0x93414b82ce9cbb 0x17c01180270492) (w 0x7846dd82fa9da3 0x177c2f087149b77 0x392c7668a7e9da7 0x78445788a90032))) (q (q (w 0x4cc07f81b69c97 0x1740128023026e 0x39a62a58e689d9b 0x326a76ac2c90499) (w 0x4dc099818f01be 0x4b264dc0250046 0x9c76a4ed7831e 0x66c2da4ed98046)) (q (w 0x1ecc2f585069db7 0x3b7657486dd157a 0x3b7e107839b0645 0x2262770c4d30b69) (w 0x154429c4ee386d2 0x3b9e0aa8c1c9dcb 0x3b9c1d981511839 0x3ba62418c289dcf))))))))) (q (q (q (q (q (q (q (q (w 0x31526cec38d1b39 0x90a775c6710bc6 0x21b445c869b054e 0x8c01387751dd6) (w 0x1d82776c64d0bc6 0x21f429b8eef8a82 0x1427d84f510fe 0x3bb2778c009000e)) (q (w 0x3bc4776c8c305b2 0x88c25f84c10cde 0x5c34688291182 0x2400380050d12) (w 0x22f2779c08711ba 0x246c45e4ef5860e 0x3bbc65e4ef7865a 0x13d42208eef90fa))) (q (q (w 0x19bc37a8eed1de2 0x1a2c00b82a1010a 0x1c347882911ba 0x23047798009000a) (w 0x3bc62a08cbc9ddb 0x13ec27a8eef10fd 0x3bbe0048007000a 0x20a42f186531499)) (q (w 0x152446584ef0d06 0x23342c385d50ba6 0x1ba402e80611de2 0x2400388dd0dea) (w 0x3bc646182d9000a 0x158c27786ab07a5 0x32f2779c5d50ba6 0x3bcc77cc5870ab2)))) (q (q (q (w 0x6ac0c68ef1021a 0xe8c04188c100c2 0x52c37a86e91dda 0xf3a086c05d000a) (w 0x17c02e891b070a 0x20ac5218ef48297 0x94013814b034e 0x1c00488cd1182)) (q (w 0x23442c588d1000a 0x2ba45aa414b91aa 0x1b1c63f8887117a 0x3bc601280271dee) (w 0xcac779c0bf1585 0x23946d2891b105e 0x23340a5851f1de2 0x230c16c810d0ec2))) (q (q (w 0x2400380050dd2 0x3bbc77683a31182 0x52e20e8bd2821b 0xdf639087d706f9) (w 0x1faa3ebc0ef0a4d 0x221c5748eed9796 0x1c0c4318ef70d8a 0x14004891b105e)) (q (w 0x2edc4144eef800e 0x159c72c8b491196 0x162c36a86d30fa6 0x2b0c05f88b51b4a) (w 0x240038019000a 0x13d41b488af1152 0x239446e8761119a 0x246c41782d118fe))))) (q (q (q (q (w 0xe1c00380050012 0x16a477786fd1186 0x23342798ebc8ec3 0x369445c86d31aaa) (w 0xcac19488e5116a 0x20bc3b087d3865a 0x1c00280091236 0x13ec77947619dde)) (q (w 0x152c2ab88d1119a 0x230c53d882b0daa 0x36960028009000e 0x1f2272cc4f51de5) (w 0x130c18984131d92 0x23442e384fb01d2 0x9428d8cbd0a82 0x396446645c78052))) (q (q (w 0x5a2e3c2d10b8e 0x142ea84e3173a 0x6c477c8009000e 0x369443185c7116a) (w 0x17403088dd08fa 0x2448d882f05a2 0x230c1c38007000a 0x1bf41d083a3010e)) (q (w 0x1863b088d51dde 0xcac4728a7b1169 0x1d8446a8061065a 0x14004891b105e) (w 0x18608688c1000e 0x23541e7818f1c4d 0x24003891b105e 0x3b2c43e410d800a)))) (q (q (q (w 0x29ec468882b183e 0xda43e9810d0b36 0x20bc461838505a2 0x17c02e87031236) (w 0x1400380090b12 0x218c77b8c7e821b 0x1c0028061021a 0x43646188c10012)) (q (w 0x3bd223ec7cb0629 0x1be40128027021a 0x8c73c406180c2 0x146443e410d804a) (w 0x20ac76388ca8b8f 0x152c2b2856111a2 0x1d860048007000a 0x32f23e9c5db1965))) (q (q (w 0xde471b4c1f8a8a 0x38de04e81469b4b 0x1cc402180bf0801 0x194c63a40438fda) (w 0x24003800511ba 0x39e610e861e98eb 0x2c1275ec62f1db1 0x15940864b058e1a)) (q (w 0x3b260f08d169d8f 0x5a6ddc0bf1b75 0x227436a870b146a 0x2400380050f72) (w 0xbe42a58061118e 0x184463832706e6 0x233405f88c105a2 0x2ef2765c54b197a)))))) (q (q (q (q (q (w 0x171c40cc0bf1032 0xb441938029004a 0xdcc4608ecb11a2 0x231c00280070012) (w 0x1dac22345c780c2 0xbe43da87bd168e 0x232c05f84f31d52 0x171c2ab8561119a)) (q (w 0x184463832706e6 0x3b2c46880e905a2 0x292446844479182 0x21f43f18c1f0f8a) (w 0xb441938da10766 0x111c46a819f1182 0x14003800906e6 0x14aa2e3c061118e))) (q (q (w 0x1c646f18a290832 0xbdc18a8415037a 0x1ee43e28b490166 0xb4445788a90032) (w 0x22745d3441581d2 0x234446584150a57 0xc9c65e8c1f0ab6 0xe3c1b9844711aa)) (q (w 0x18446385c70722 0x1ee429544159182 0x111e1b980bf05f2 0x14223841510f9) (w 0x231c1938009000e 0x105646082d100c2 0x30c22e3c3890fd5 0x2bac36547bd8b16)))) (q (q (q (w 0x1c20a8863174e 0x231c46080050012 0xfdc38e441580c2 0x378e31486d69b43) (w 0x4dc754c17f021d 0x9401180050266 0x105445a851f1d97 0x3bbe20a88b50ab2)) (q (w 0x1406f85c70625 0x231c1938009000e 0x3bc646082d100c2 0x4bc0c785c70765) (w 0x1c00283731de2 0x22d401280230012 0x1cb44428a39082a 0x230419386c71122))) (q (q (w 0x144318061118e 0x37a2778c009000e 0xeca6f4ca411dd2 0x30a2580c6c71602) (w 0x1046f44ee987de 0x3ba438c81d303ae 0x2e445788a90032 0x1edc40082f905ee)) (q (w 0x37a63648887111a 0xdbc52083f91851 0x2af445780191bd2 0x366a6f4c6c9110e) (w 0x75c17b4d9b86e2 0xfbc39e871906de 0x1294076844b07f2 0x1d1420c85230a52))))) (q (q (q (q (w 0x646f487310e6a 0x232c27988af1152 0x22145a3888d1002 0x1b2444387b71b36) (w 0x105445a8ef10ac6 0x24003800510c6 0xc9c1688eef119a 0x75e03088c71182)) (q (w 0x31aa6e6c1dd1b99 0x28a420c8523094a 0x13cc45788a903ae 0x2d1c44688011196) (w 0x3bc42b186c9110a 0x144318415116a 0x3bbc4668009000e 0x18446388c1064e))) (q (q (w 0xe44077831283af 0x37a2635c2d1064e 0x68c3c087830e6a 0x75c1c78cf9076e) (w 0x28e43968d9b18d6 0x221c44288910f6e 0x3bc42b188cb0d92 0x24003800510c6)) (q (w 0xb4403088c7064e 0x23042d48415116a 0x3b2a0d1ceef119a 0x105445a851f0aca) (w 0x142e341a38346 0x231c4608009000e 0x1bec3f041d780c2 0x21fc2a68c9a8b8f)))) (q (q (q (w 0xdcc20a88b50346 0xc9c00280070012 0x23041688061118e 0x154c76641a383ae) (w 0xc9c4618c7f11ca 0x105445a88c1118e 0x32f20ebc0610346 0x388c02046fb8a8e)) (q (w 0x1e0e31286168f03 0x2f2a63fc5470a31 0x366e4438c9b95d2 0xfe41f782631479) (w 0x30a465881c706aa 0x1dd43e7872d1dce 0x225c45188150f72 0x22a400c8bcb113a))) (q (q (w 0x3b42798361115e 0xb441938d350626 0x159c46588c10712 0x231c6cd8b6f11ca) (w 0x22d40eb88d100c2 0x326c3e141c7882a 0x22d476581c716df 0x21f20e3c1d7082a)) (q (w 0x2400381c7197a 0x1046f24d9b800a 0x1d4c3ab87450e6e 0x26c1138cf9018a) (w 0xbe469a83130762 0x200451c872d1962 0x22440ce81970f6e 0x2c04443888d110a))))))) (q (q (q (q (q (q (w 0x157443188cb0d8e 0x71c43e8d9b0abe 0x1c002838906c2 0xc9c45788a90012) (w 0x22d41688061118e 0x23440d188d5082a 0xae20d1c8c103ae 0x14c1b883b91dc2)) (q (w 0x75e1b78d72838f 0x1faa20ac4d30d41 0x2400380050346 0x1cde27a85088347) (w 0xe0a460c2d90fd5 0xc24030805f00ba 0x68c45e8025004e 0x68e0748d9e80c3))) (q (q (w 0x135a580c3ef1479 0x14a2658c5b5094a 0x2ba43f04cf99892 0xec46cdc6df1ae7) (w 0x388e3818ed09bd3 0x3b2e15a837319c1 0x175a766c29f043d 0xe9c0434ee18366)) (q (w 0xa641674ee7874a 0x231c19f8ef49dd3 0x336c77482429ddf 0xe7c0304ef18426) (w 0xc6c76b83b49de7 0x1840128023070e 0xd145aa88bc9daf 0x1eca45ec025004e)))) (q (q (q (w 0x4042ed88d109e6 0x1466d831f1052 0x2d560308009000e 0x142277bc39f19b5) (w 0x3bcc5aa86bd05d6 0x20bc1a188b9157a 0x2401380250602 0x22d45a98007000a)) (q (w 0x940138eef117a 0x39fa180c6c3110e 0x18401180270c52 0x5c64a88ca917b) (w 0x20a4421862f0c66 0x240028007117a 0x23442c58d9e96ab 0x39fe763810111aa))) (q (q (w 0xcec1a0887b116a 0x14004891b105e 0x18418f80df000e 0x1b4c37f8e229ddf) (w 0x3be62b281b69c47 0xcec45c8b551c45 0x14004891b105e 0x2d543694efb800e)) (q (w 0x3bec43d870316ab 0x3bf60038009000a 0x36b446e85dd14fd 0x44477e882503c2) (w 0x1c0c421891b105e 0x240028efb10f6 0x2d5445c4dad800e 0x1c0c6d6882b0682))))) (q (q (q (q (w 0x246c4178efb10f6 0x14004830111ca 0x22040da4b55800e 0x8f41e9817f0216) (w 0x20ac1a088b91c46 0x2448d882f00ba 0xc7c3818007000a 0x2206030839f063a)) (q (w 0xe7c18f80df1cfe 0x207c18088e500c2 0x10744264b5596aa 0x4040f888d109e6) (w 0x18418f831d01be 0x18bc7744dad8bb6 0x8c01382430492 0x3be40994e7f80be))) (q (q (w 0xe9c73f831b025a 0x17401280231cff 0x18cc4184ef980c2 0x3be47118dad1df7) (w 0x22e445a88bd1052 0x2d54463833b067a 0xc04472891b105e 0xc0600380050012)) (q (w 0x231c19d8e7f1171 0x18402e80250046 0x14004891b105e 0x154c6e74b55800e) (w 0xcf4440887a9cff 0x239448d882f1056 0xc0444e8b030d86 0x220600380050012)))) (q (q (q (w 0x2d5273fce7f00c1 0x36b44654b559de6 0x388c45e86331052 0x1c0028eef1172) (w 0x23944408b550012 0x22745a48b030d86 0x157c65e43018602 0x2d562c58ebe9103)) (q (w 0x232c46a8eef8cb6 0x307c4688cbd0ab6 0x5c3818a211df3 0xcf445c887b1d7a) (w 0x20bc440882b0682 0x2400380051236 0x4362ac810c9dfb 0x234420e8cab0491))) (q (q (w 0x15742a388cb0c6a 0x176c2fd8023004e 0x63c5ad88d09dff 0x9401181371b9e) (w 0x22d408688d500c2 0x218c48d882f068a 0x1c180887d1dfa 0x90a6e7c0050012)) (q (w 0x2344164841d1956 0x15742a38eff1196 0x223c528883b1b9e 0x9c2ed86c3111a) (w 0x22d41a188b90046 0x218c48d882f068a 0x14180887d1dfa 0x336a655c009000e)))))) (q (q (q (q (q (w 0xd0c45c80611de6 0x3bf4431891b105e 0x1c002830110fa 0x32ac4144dcf8012) (w 0x2400380051b9e 0x32ac19f88c69957 0x3bf4431891b105e 0x1c002830110fa)) (q (w 0x13ec5eb43018012 0x32ae18086cc97af 0x2448d8ba7105d 0x221c5748007000a) (w 0x1443183010d8e 0x373e4638009000e 0x155c779c7010da9 0x228441d8b5a9dfb))) (q (q (w 0x147768eff833e 0x307c4688009000e 0x20bc4638efd11aa 0x373c440882b1236) (w 0x373e0048005000e 0x111e22386bd1775 0x17401280231d89 0xe1c6db88c29e03)) (q (w 0x1d9455e84469b6f 0x36dc18f80df0236 0x231c18080bf033e 0x20bc0308dcf119a) (w 0x1c00280091236 0x205444e8eec9b6f 0x234446583fd1852 0x22d473f8f010ace)))) (q (q (q (w 0x373c46685a91b6e 0x14004891b105e 0x325477d4db7800e 0x227445e88451052) (w 0x5c47e8a351172 0xb4c3b086d918a6 0x20bc1b987011186 0x1c00280091236)) (q (w 0x373c46688c70602 0x3bc23b0cdb711aa 0x18402f8023004e 0x22d40c78cf498a7) (w 0xb4c1b08a590766 0x3ba4121831b1186 0x940118027070e 0x1cb4463806100be))) (q (q (w 0x20f252cc6931122 0x3ba63018db78ce2 0x24003800503e2 0x18d452c831d0bb6) (w 0x23340308c531052 0x1b344468a511b9e 0x1c002876110c6 0x296634983010012)) (q (w 0x29644128bc11079 0x218c36688871086 0x2400380050ec2 0x7845bb4a598602) (w 0x75c05f8db896ef 0x22bc454801905f6 0x9a411b41d783c2 0x6405f80431b72))))) (q (q (q (q (w 0xffc0f088af1152 0xdc439e404387ee 0x1c7402182fd06de 0x75c16b82d50e2a) (w 0x319455483ff07ee 0x2ddc41886231052 0x1c00c800503c2 0x10e45788a90012)) (q (w 0x1040ebc4170899 0x290439c87330e2a 0xdbe45788a90032 0x114438a87310081) (w 0x3041b7848507e6 0x76c59880b9017e 0x176c2f98a7f04da 0x1894465882907fa))) (q (q (w 0x238402188b90c62 0x231c454801914b2 0x2af44218dcf119a 0x20043ce88870f6e) (w 0x1d8443186cd111a 0xc040048007000a 0x10e07e80868033 0x9401380191de9)) (q (w 0x2a9c06f8aa08033 0x21e18080610a52 0xbd445a8ed71b59 0x176c53f8b31017e) (w 0x84c1268829054e 0x1cb45bb88b90492 0x221c4488843157a 0x8c01383fd0d9a)))) (q (q (q (w 0x2334463830100c2 0x143b088631b9e 0x9b600c8009000e 0x13cc3638c33010d) (w 0x10bc21888d11052 0x8c27084650826 0x373c46683010052 0x1c002876110c6)) (q (w 0x18217ac0190012 0xa9c1d8436f9dce 0x224445c872d049a 0x9c1c386c7151a) (w 0x1d8443183010046 0x246c41783610032 0x231c00380050012 0x10c45a43f39186))) (q (q (w 0xbe445c80bf041e 0xc7444387b7114e 0xbd41f98cab063e 0xc04030826d1062) (w 0x1d844318dcf119a 0x246c417836105a6 0x231c00380050012 0x7c455340439186)) (q (w 0x10cc1b78829063a 0x1c0028413085e 0x20f217ac0610012 0x119426286a30c9a) (w 0xa401182f507e7 0x1c0028017056a 0x8c1f942f58012 0x1400b82b50052)))))))) (q (q (q (q (q (q (q (w 0xdba014c009000e 0x37c46c831f0862 0xa42098529010e 0x18417a88d109e6) (w 0x22145a38dcf119a 0xc04366888d16ae 0x640218ed1104a 0x1c002876110c6)) (q (w 0x3bd200cc8c70012 0x9c00c88cb04da 0x177c2fb4019804a 0x177441e402987e2) (w 0x10e0048007000a 0x17d2043c65311b9 0x210c0f080870086 0x3bd418086cd110e))) (q (q (w 0x3ba2012c025004e 0x7c441480170bb6 0x22e412482131db2 0x1b344468a51004a) (w 0x240038005004e 0x6418080610046 0x960bf83d28047 0x22d2013cabb0031)) (q (w 0x13cc6dd887f1cfe 0x2448d882f0d7a 0x2392021c007000a 0x29fa011c023004e) (w 0x9e0f08e5d0d76 0x9c45c88bd1d9d 0x2fc1fe8c3d002e 0x20bc3878a21119a)))) (q (q (q (w 0x1c763882b1236 0x2a42043c009000a 0x2fc04388491592 0x20ac51088cd07fa) (w 0x20bc4658ec70e1e 0x1c00280091236 0x20ac05f850e810f 0x112c20e887f1cfe)) (q (w 0x20bc4248ac91006 0x1c00280091236 0x5c2698c9507fa 0x2445e8ebd1052) (w 0x9b646a8007000a 0x30405c865f1c95 0x30f40138d93002e 0xff40048007000a))) (q (q (w 0x9b44128043172a 0x2448d882f07fa 0x5a021c007000a 0x1c0028ebd1df2) (w 0xe74085426d8012 0x184002831d0642 0xf4c31082cc85eb 0xc6c040817f043e)) (q (w 0x17c00380050216 0x9b417a8adb00c2 0x307c4408cbd0d9e 0x14043804310fa) (w 0xc040308009000e 0x10e01188cb0032 0x21e00c8adb00c1 0x23c41e5823d1171))))) (q (q (q (q (w 0x17c02e88c3070a 0x20bc00c830100bf 0x1c00280091236 0x21c085831b02fe) (w 0x1edc00c806105ea 0xc0401186cd110e 0x1c002804310c6 0x2d1c5eb40878012)) (q (w 0x234418086cd110a 0x1c002804310c6 0x21c08688d50012 0x64030877f0032) (w 0x2402f882e810f 0x18418e8007000a 0x17418f8107036a 0x150437d891b00c2))) (q (q (w 0x184043839f197a 0x1b3444387b70032 0x1c002804310c6 0x8e18080230012) (w 0x1b34443884318e9 0x1c002804310c6 0x23341fe83010012 0xf4a011c8cb0046)) (q (w 0x146db4043852e 0x3b6202ec009000e 0x174301405f8c62 0x7c4655888d14a2) (w 0x17c00b85db063a 0xe7c66d88290046 0x14003801900c2 0x18cc711405d8012)))) (q (q (q (w 0x176011805d11ca 0x18b400b88fd0fd5 0x209448d882f1576 0x17e0048007000a) (w 0x246c46188f1105d 0x218c65588870f6e 0x8c02e882500be 0xc040048007000a)) (q (w 0x2ec17e40058032 0xb4c3f5400786f6 0x6608383248013 0x8e1b082d31969) (w 0x367a02ec03f03ad 0xe340be405f8b2e 0x39c02f40618286 0x21e05a873680bf))) (q (q (w 0x43627d858b0a45 0x1584368417d883a 0xff4563802683af 0x9b63128b16804f) (w 0x288217acb211505 0x18bc36c42fd8e1e 0xdbe083831e8603 0x9a1f9c5611609)) (q (w 0x1bee2798027817e 0x77c399c1d51479 0x7e46d786028ec3 0x8bc1348a408eff) (w 0x1cca117cd7b1452 0x149a134ca7d1116 0x8ba399c529095a 0x176c3b082690efe)))))) (q (q (q (q (q (w 0xffc1fb8a3a845f 0x1dfe2528e8284d3 0x3332034c00500d1 0x1447a482f800a) (w 0xee002803a9103 0xe2445c0051a35 0x1403f4039800a 0xde002803680ff)) (q (w 0x1f203dc00500f5 0x146cc407d800a 0x22be0028db49153 0x29d245ac0051cf5) (w 0xf647084005800a 0x22f615987469173 0x230e4fb8e2b137d 0x26844c988951321))) (q (q (w 0x22564bb899d131e 0xc42463c671133d 0x1f4a465c2d1064e 0x2c41547d385a2) (w 0x20ae493800d001e 0x17e22f6c5ed1d1d 0x21e22fcc021003e 0x24cc006800b001e)) (q (w 0x2346216861a919b 0x16bc26381530e8d 0xf320a9cd790b5a 0x1a246ac70d058e) (w 0x1c3446a83cf034a 0x23563328bf4834b 0x236627585550b9d 0x362a46ec2df0f65)))) (q (q (q (w 0x59c03448e18a02 0x151428948e58936 0x219e391886691eb 0xc0c0b1827d00d1) (w 0x3b3418f491b860e 0x19343224a218642 0x78440288a69477 0x296616486ae900b)) (q (w 0x29d62348ea508d5 0x43a541c0d50a2d 0x2a3609b81350152 0x24da171c71f05c5) (w 0x31b434d4a9186ce 0x1f0c5244aa18cde 0x166c7294aa78f66 0x152c2884aa9928e))) (q (q (w 0x2c86421881e958f 0x3052598c3291969 0x2a1c4358b7795d2 0x307e6b983b297eb) (w 0x2c1e4a9822d160d 0x3292619c8510c01 0x196c5d04c3d8c9e 0x31d632985f498a7)) (q (w 0x296e3618a5b0bed 0x20ba652c1950b5d 0x2db2655c3070152 0x2fc3f44cb58c9a) (w 0x333615a83b8997b 0x346e25284b10d31 0x8ca6c5c3670dbd 0x2af470e4d9983a2))))) (q (q (q (q (w 0x24fc1fe86cd110e 0x26404a85d10a92 0x251c2cd8057128e 0x24ec3848aa89b5b) (w 0x36b64938dad0696 0x36b44ad8701158d 0xd1c5a24ac7928e 0x30244ad4b45807e)) (q (w 0x321c38487011276 0x1c144ab4c87924e 0x1c2449d4c87990e 0x28cc74c889c9b5b) (w 0x36d606f831e9b5f 0x37c5748adb1921 0x249c61885271266 0x2d1c4438ac709e6))) (q (q (w 0x16247294db7910a 0x204a6dbcc871b6e 0x1c9c648481389e6 0x32446c8889c9923) (w 0x204c40f8c311266 0x15842ea893f0b12 0x249c04c809500ae 0x321c2888ac709e6)) (q (w 0x30245d786c69027 0x249c6db881312b6 0x1a0c6314813990e 0x2aca563c099012e) (w 0x256c2b1893f09e6 0x204c2888baf8aca 0x37c0974aa99552 0x2c9c60e8529015e)))) (q (q (q (w 0x221c55e80950126 0x1742097c885168e 0x2544a380570b36 0x4bc3614b278132) (w 0x256c2798ac0825f 0x2c9a604caa90e02 0x2ebc593c9470a9a 0x30544a94baf9026)) (q (w 0x318e365888715d2 0xd245d580af026d 0x321e27980950126 0x321c4958bc51841) (w 0x253a5e2cc631266 0xfb45d78bc5025e 0x24ec38289571812 0x13cc380895b0e12))) (q (q (w 0x4be5548813164e 0x198e33182b30d35 0x141a409c2ad1179 0x323440f43f987f2) (w 0x2aa660586dc917b 0x324a593c88715d2 0x4bc4a185110aae 0x32025d7cdad0a23)) (q (w 0xcfc493892f0ab2 0x250c04a80930696 0x1c04288412f825e 0x14443828c82925f) (w 0x24bc4ad812f1132 0x4be5d7893706ce 0x7bc31482230485 0xf9429d8c350dae))))))) (q (q (q (q (q (q (w 0x1514539840b002a 0x1dc02c805b11ea 0x16602b80970126 0x7ba288c6290c29) (w 0x24be126824b039a 0x2ebe04b80930495 0x7b25e2c65f0e71 0x7441814c09839a)) (q (w 0x17d461ac35f1843 0x318e32985dd17d2 0x390a223c33d088d 0x17c45fb4c838abe) (w 0x1ffc5ab82371b2e 0x16cc41b88390f36 0xd1c0cf82b509a6 0x188430a4c87807e))) (q (q (w 0x11a41f2840e9923 0x33fe67f85069b23 0x34126d6c01301b1 0x37c56a4d0585a2) (w 0x3a454789469b6f 0x1a0c5b84db981be 0x32d62ee8cb496e3 0x36ee5b8895712a6)) (q (w 0x189c36886e90c2d 0x373e6dd895b0ab6 0x17742f98e951541 0x24ec4a982b50cb6) (w 0x91c38183ed1256 0x189c368846b0c2e 0x26404b80930ab6 0x7446498b7112ae)))) (q (q (q (w 0x1ecc40f42479b9e 0x254c29485dd1543 0x251c30d84f30826 0x373e4a18c5f0c4e) (w 0x36f43c981df0409 0x367c39985930e92 0x23a404488ad09e6 0x36f60de812f1296)) (q (w 0x89c708c64d0d35 0x18ac337892b12a6 0x251c219861b0c3e 0x2af45ab8b471b7a) (w 0x1b34443888d110a 0x250c6e7895b1b76 0x255c2fd8e81048e 0x256a123c1f116e2))) (q (q (w 0xce449d892b15de 0x11aa6ddc331066a 0x210c58385f307da 0x254c294864d103e) (w 0x189c4a3861b0826 0x255c04c809318be 0x1aec35e8c9316e2 0x91e6dd81f1048e)) (q (w 0x193465a8b5717fd 0x1b344958953111a 0x187c4ad862b0cde 0x251c2198c5f0c36) (w 0x7c45b8895701d2 0x2f5c4a34bff9b76 0x2244363895b18be 0x91c3e487cb0ef2))))) (q (q (q (q (w 0x4bc4a58dbb17fe 0x1f261c3831c848f 0x1a6c43a872d1c5a 0xad433789530c9a) (w 0x189c49d892b0c2e 0x4bc4a587271a2a 0x21d66498b7112ae 0x91e0f882471266)) (q (w 0xd2c4958ef71275 0xd7c1824b71869a 0x46c1d98bff815e 0x223c448876b0e5a) (w 0xe7c49d86c7033e 0xc8406f831d070e 0x2dc4097894b03e2 0x36f66fc893698bf))) (q (q (w 0x373e097894b070e 0x36f60978dbd1295 0x388e09785af1295 0x112c15c8e1f1481) (w 0x12b425283b904d6 0x1cc1b08bc90962 0x1f64711817b0732 0x1e543c787930f5e)) (q (w 0x36f414782070f22 0x373c19280df17be 0x20043b5883b0e5a 0x223c44887b716ae) (w 0x67c3668887111a 0x17ec4748089115a 0xc34097894b03e2 0x379c5b88247127e)))) (q (q (q (w 0x1e403b807518be 0x81e1cf831c82f7 0x5ee0f8817b1276 0xc941c38a910765) (w 0x1dac396811f01be 0x67c366888f1122 0x2dc4097894b03e2 0x91c49f817b007e)) (q (w 0x9ae0f8820682f7 0x32a20bdc17b1276 0x1ffc436828f8cb6 0x18844ab84d3089e) (w 0x7c430f86170826 0x1c9c49d812f1296 0x256c68a892b007e 0xe66123893f02f6))) (q (q (w 0x250c057822d0a2d 0x1e6c5e38121046e 0x1a8443688450ece 0x254c26982b50bba) (w 0xe64337868312ae 0x24ac0cf8347007e 0x256c3938d151276 0x91c49f805702f6)) (q (w 0x4720bdc12f1296 0x23d44a380e91c32 0x1b1c4a183ed12b6 0x1ffc5818bc71b2e) (w 0x252c26988450ece 0xe6601f85dd025e 0x24ac4ad8629175d 0x21b458183990d8e)))))) (q (q (q (q (q (w 0x254c269864d0d32 0x252c337868312ae 0x24fc0f88057025e 0x5ec4998dbb048e) (w 0xfc639895a8733 0x1ffc581844f0d8e 0x185c0bd89331b76 0x7c41cc861f0826)) (q (w 0x252c123893f09a6 0x337435144a5825e 0x210c4a985dd0c9a 0x134c01f844f0ffa) (w 0x24ac097894b12ae 0x187c20986170c52 0x91c49f81f10732 0x12b64ab84a510da))) (q (q (w 0x17d2340c8670d01 0xada0dec5e1037a 0x1ebc0f2819b038e 0x1e443c7878b1482) (w 0x6f41328291040a 0x193465a8e9b0d46 0x200422583fb12a6 0x894443888d1086)) (q (w 0x12b44ad863d0d8e 0x12943f1883710da 0x224456895709a6 0x252c123893f0bf6) (w 0x5ec4998dbb025e 0xe6430f84130c2e 0xd6c1cb41bd83e2 0xc4c1338261013a)))) (q (q (q (w 0x38416e8d23023a 0x290438c87db03be 0x6540cd8a2900e6 0x23a404488ad033e) (w 0x1e7444387ab007e 0x1dac4428a39111a 0x4bc4a586c9111e 0x3940708a2a838f)) (q (w 0x8164748089115a 0xfc410281c7023d 0x113c22684c7099a 0x223444788010ed6) (w 0x7cc0fb803f0d92 0x1894310892b12b6 0x187c30b8413037a 0x91c49f81f10732))) (q (q (w 0x24cc6dd812f1296 0x1bfc563417b82f6 0x15c1168512837b 0x8162ee8952838f) (w 0x2ee41f681c71285 0x192c10285f50be6 0x25c04c86830d66 0x1894495834d155e)) (q (w 0x1a0c04c80970d6a 0x1b320e3c1bd12b6 0x1c1c49d834b164e 0x71e0e381bd12b6) (w 0xfc119822d0da9 0x24cc6dd870302f6 0x1e6c5b3895b0e4e 0xf541af86df113a))))) (q (q (q (q (w 0x24ac3818097012a 0x302c5b3895b15de 0x9bc1498e84812b 0x1a8c350815507f6) (w 0x365c227889b1c5a 0x200c3f2886d0242 0x1e7c3ce879b0ed6 0xfc15a8c87046a)) (q (w 0x134c04488ad068e 0x816097894b033e 0x144a116c3fd18a5 0x10f41f282479836) (w 0x375408d426780f2 0x21b44228767160e 0x99c30a866f0d32 0x250c02c894701d2))) (q (q (w 0x31b44a985dd045a 0x18a468a89331b76 0x24ec0cf82051256 0x134c5b3895b012a) (w 0x252c22181c712ae 0x1660bd8057025e 0x255c4a985dd18a5 0x24c23583ed037a)) (q (w 0x24fc313855b0132 0xb4418a409580b2 0x71e6dd86c68237 0x221451c8bd90629) (w 0x24cc6dd8db9038e 0x256c02c893f02f6 0x1014123417b812a 0x71c47687dc838f)))) (q (q (q (w 0x1a0c31186b0838f 0x2f042fa89570c96 0x7842ee8099012e 0x24ac0e38de7155e) (w 0x21d45b882190426 0x2544ad895302f6 0x15c03b807500f2 0x11aa04ac059127e)) (q (w 0x16c3138c1b1b22 0x24fc64980990126 0x20ba02cc09500b2 0x34b202dc011039a) (w 0x29a405e826504a6 0x163c39b869b0d32 0x352c40a8b5710be 0x13d444e889f112e))) (q (w 0x19c428989430dba 0x24dc4a98b0700ae 0x252c4748089115a 0x17cc1f68afb025e) (w 0x1644a785db0cb6 0x113 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725355524),(2,7859231815839809708176),(3,11363446580123690835993),(4,873787397950054451),(5,927837191354343568),(6,927837191689978000),(7,927848737300267152),(11,1080970574069645424),(12,968378385771577503),(17,32644797451640587015331881),(18,9445602264932790034583),(19,25692699261632521009700889),(20,195717969240100),(21,106663500726279),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(32,145138219417609),(33,9445602264932722991264),(35,92369178460297),(36,109961364504713),(37,13423149193),(42,15089778950057228369924),(43,1810577),(44,15503335449),(45,954862638013374616),(46,99135717566478937183559705),(47,1540278907021025305),(48,130869688253935879077486614),(52,112161730035856),(57,14942214005766452543494),(61,106663500832914),(62,106664373272722),(63,113812473921682),(67,186922681180179),(68,195722801455129),(80,1540282755445907475),(83,130869245464505973024653331),(89,11363464596172608577555),(97,10182836931263069331474),(98,10182981046451145187346),(99,10182981059645553156114),(108,810733705035423890),(109,954848893111279762),(110,954862087519248530),(120,19344990072847288154390551),(121,10256777031044749778962),(122,10256777044239291965458),(132,819742003801809042),(133,963857191877664914),(134,188022998622278),(135,963870386419851410),(141,11437233557519181594646),(151,1843345),(165,103366957998188231062380569),(169,479133691420857509088199139048465979457540),(171,15975150601404246343700),(190,1540287703919812681),(208,479136349937748302119170449579758997078020),(209,12617996332616766644249),(210,616566984871892039575341883536),(217,864779649745649816),(218,1008894837821505688),(219,1008911880453079196),(220,1008911880453062808),(222,136905372786833),(229,130869835760325128897200163),(235,1153058409375604937),(242,10773132750418941878306),(246,94569275629730),(247,98967590576290),(257,10846928735012546469922),(259,12953510054),(270,819750800968704162),(271,1035923583082487970),(272,1035927981128999074),(273,1035927981531652258),(278,62128984334409),(279,2194800032385321308686015562851482927395126465505192361988),(291,120960574849169),(308,1724175668055445663579429754945540),(309,12953509927),(310,1085498367583641769),(312,15680214383551335211049),(327,1657386790648553513),(330,128452426897000134244384806),(337,1076469725167599760),(343,140754200436967),(347,11215908654132681343016),(348,11216124826914795126824),(349,11216124835161333678124),(351,9445818460806795616425),(357,864788446912544936),(358,1080961229026328744),(359,1080969475564880044),(369,1338782651207984607975840436764676),(378,32439351549988),(382,136904298897601),(384,1153058409979510953),(395,2089303615528630529333824802070553),(425,7343088963674035350850342215983163),(439,118210252169375),(446,1541621604640814286542195166150660),(470,1544791303614152742),(499,14228742341),(505,1121528813467541697),(508,1531270608053706825),(512,11953868503918762827842),(517,112163609419970),(518,116561655931074),(519,116561924366530),(520,116561924391109),(522,13577312605487772540976),(529,12027664488512367419458),(530,12027736546106405347394),(531,12027736550504854511682),(542,963883583378350274),(543,1035941177416278210),(544,1035945575865442498),(547,1531270606912659481),(574,15975132599651529965590),(581,3187019),(586,1067476271016558792),(618,12396644407632502292552),(619,12396716465226540220488),(620,12396716473473078771788),(630,1008921229322191048),(631,1080978823360118984),(632,1080987069898670284),(635,14499523693536048365572),(636,186922681409555),(648,1121527164602728617),(661,28186255413),(695,33249445018061266141806642),(731,1121513417351569553),(739,21542477877),(740,1585320400517603353),(742,633898146602654643770208157857),(758,11363685296194319745077),(764,23891640325),(782,1085494517279801510),(810,195720251088973),(817,1657386792661819437),(820,1966317),(821,3121521),(822,1941661),(832,274854729019061305799199555590),(863,237501088940082),(869,206716306726967),(893,26297272851904277854363673),(906,14351864145614343290884),(907,3984938119419493122068),(908,14499438098204019703812),(909,1769969080590188548),(910,14647012050793696116740),(911,14794586003383372529668),(912,14794631044877875544068),(913,15089787958356128956422),(914,14056914439506498437162),(916,202866405654608),(917,13023910282176974364720),(918,3547457),(919,270246767524986916),(921,1540278906820091926),(922,3252489),(923,22817710100),(924,14315015698961427202052),(925,1541621601013594069809542570573828),(926,14610163604140780027908),(927,15495535255487798001684),(928,14942204997467551956996),(929,15827576648814569930772),(930,14351918195407746891782),(931,1582216129875072045039775274549252),(932,14610172612439680614406),(933,1582161660512826952449269436645382),(934,126940679326662691903455254),(935,8892199942722308874400),(936,125731753507048062728749078),(938,3219733),(940,3350805),(941,29923681371371338769514500),(943,3252503),(944,1541626550355567458638367574507524),(947,3449113),(949,3514649),(950,3547417),(951,3186971),(953,233103042428978),(954,231453774987314),(955,235302065684530),(956,3514711),(957,3514715),(958,3121467),(959,118478235568433871456436230),(960,188180185631259202587132502020),(961,1085498367583527078),(962,1531271707766464541),(963,3383643),(966,3252517),(969,3252519),(973,3449129),(974,3481897),(976,3547433),(977,3186987),(978,3219755),(981,3416379),(982,3416411),(984,508967238280806460),(985,229254751731762),(987,3416373),(988,3449141),(989,1391674414445535273),(990,12618009843415447429145),(991,3547445),(992,2629943),(994,3449143),(996,12282282047),(997,3547447),(999,3383611),(1000,106663500726277),(1001,31133308234820810900430901),(1002,106663500726289),(1003,12617996332616565317663),(1007,990910679573176521),(1012,3984938119419493163028),(1013,106663500726330),(1015,3252549),(1017,2679109),(1019,3252551),(1023,3449161),(1024,3481929),(1025,3514697),(1026,3984938108422833217577),(1033,18776927656597554358921924727409786884),(1034,3449173),(1036,26297272793357482698620953),(1038,188572754493472),(1040,231453506592790),(1042,873790697559441448),(1044,1035934577795940454),(1045,927837191354384408),(1047,954862637811957906),(1048,900826588974825544),(1053,3514721),(1054,106663500726378),(1057,3416421),(1058,3449189),(1059,441399498229973028),(1062,31133455808773400576704534),(1064,3449191),(1065,33249260510085932840009801),(1068,12214247475),(1069,3416427),(1071,3481963),(1073,1116999371088609400),(1079,3023201),(1080,8265069193209423577184),(1083,227055728476210),(1084,873798394140835894),(1085,873803891698974784),(1086,954869784503271508),(1087,963876983758012502),(1088,1071983717927633042),(1089,881501563540767069599198150660),(1092,1540282755446136857),(1093,972895730032459922),(1097,11474167581912007639088),(1098,594280739175979851533095764020),(1100,66527701729336),(1101,96717644530287597978984473),(1106,96718234826097957422948393),(1107,1387144423317872681),(1108,7600842276523591581840),(1109,136904701575369),(1111,571993285255278369058466283664),(1112,136904701550793),(1114,7600842271575050961040),(1116,1540282755446251587),(1118,2809964),(1120,873787397950070835),(1121,767592345487157418819263586345),(1123,810710062783586356),(1125,11437274093764252966950),(1126,927841590474686518),(1128,1044962120633442470),(1130,195719647043657),(1132,77380144799411771899814089),(1134,1878054926186668067),(1136,1787974684080390148),(1138,1067474620406661264),(1139,17613853160288775911932482322849480708),(1141,99517077930132),(1142,117110136438931),(1144,1387141124581662761),(1146,1121517267924459716),(1148,3984766966688788135956),(1150,508939197244416041),(1151,118210252169363),(1153,118761551593629),(1155,8265114239653071323292),(1157,1008925078082650308),(1159,819747501359243321),(1161,1035951067181736032),(1163,1004420374849577106),(1165,1067465274020888720),(1167,99136086609449551411879961),(1169,1966189),(1175,8560099994902725992584),(1289,864790092622274615),(1290,864791196093849657),(1291,7084369445960928378933),(1292,972894630655205529),(1293,99517145047188),(1294,972894630655205523),(1295,972895730301067417),(1296,1035928530884771990),(1297,544989436484976690),(1298,3121509),(1299,2793580),(1300,14462598659850004201478),(1301,1582191371073917402547305542893572),(1302,2089281327771555914135819929124868),(1303,1008922878186094661),(1304,1040455223880638665),(1305,208914457567285),(1306,208914793111605),(1307,195724143591522),(1308,3383607),(1309,13355951676603929215050),(1310,1541626551262151142884897198227460),(1311,1612350796187099174),(1312,14499483139698522718212),(1313,3468379745757912539161),(1314,229253879316500),(1315,93695551328666912121307177),(1316,93694961032856553415655449),(1317,3481957),(1318,486442641530626098),(1319,186926976639058),(1320,3481959),(1321,2941239),(1322,272379151208766884959312298022),(1323,2089303614319446410256819423412228),(1324,77380144857966264442167465),(1325,66527030706212),(1326,255045269358165289485008666632),(1327,195720318378052),(1328,3383659),(1329,3121515),(1330,199018987479114),(1331,1121523314097201315),(1332,1630365194897940522),(1333,1076487317890515088),(1334,2711877),(1335,1342104578082299938),(1336,1121518367436087446),(1337,1121517267924459668),(1338,574473699433001613256558190728),(1339,990910679572979859),(1340,140754200305817),(1341,16711950489),(1342,195720318345252),(1343,1603335349118509092),(1344,3383655),(1345,990910679572979865),(1346,1121523314298765478),(1347,13577312603838907949129),(1348,1121528813870391512),(1349,1121528813870391511),(1350,65289890285396626838331528),(1351,1040449725718405270),(1353,103371717906723775365963858),(1354,188023401275471),(1355,12064521930267762491398),(1356,136905372795073),(1357,108211478892380371997573199),(1358,19932323896),(1359,2695465),(1360,188572821504050),(1361,1387139475112869893),(1362,106115154362518),(1363,242662544862056434120058617881),(1364,3113105),(1365,13208364209366475857993),(1366,3088753),(1368,3088743),(1369,66526158405705),(1370,136904768757976),(1371,2924853),(1372,169881123717156),(1373,16712007873),(1374,3416405),(1375,180875367694404),(1376,66526158405700),(1377,25692699198582126226587668),(1378,2924885),(1380,3514709),(1381,27918278712),(1382,8892375584755768672392),(1383,127558852329583),(1384,9445818439364976648352),(1385,123709488275606),(1386,127005875314838),(1387,33249260510082084213694514),(1388,1153058408234557609),(1389,12953510038),(1390,22817710085),(1391,140754200223957),(1392,136904768676053),(1393,3416124),(1394,3088444),(1395,8120664120),(1396,3416445),(1397,3121529),(1398,140754200354985),(1399,136904701386921),(1400,990910679573176515),(1401,169881123831858),(1402,25501900859),(1403,186922815889413),(1404,9445818439365110866080),(1405,195720653889572),(1406,136903694819497),(1407,28253823032),(1408,115708633899865784369771796588578694283268),(1409,3449209),(1410,1121528812863561921),(1412,23019331640),(1413,2629941),(1414,1153058409979633880),(1415,2793532),(1416,2891897),(1417,927846537807249552),(1418,1071984270166909129),(1419,1071984270166646953),(1420,196819494158374),(1421,2892119),(1422,196819964190790),(1423,3121493),(1424,2924887),(1425,23891599365),(1426,29621818896386251586568212),(1428,23958741052),(1429,3113073),(1430,193529012559904),(1431,1035941177416278213),(1432,32644797429120389653872681),(1433,2892117),(1434,23892639749),(1435,190222021877786),(1436,11584834533905645584410),(1437,106389641527148871533731865),(1438,208914793062453),(1439,208914793111611),(1440,13208364209366475923529),(1441,13208377722364716834889),(1442,89464679944441726964629529),(1443,3383639),(1444,3449175),(1445,140754200223897),(1446,1860043277530087462),(1447,1603418372179566597),(1448,136904768675993),(1449,3113149),(1450,508966138031038537),(1451,3481969),(1452,892933),(1453,193520556761120),(1454,8191327264457946112150),(1455,2695289),(1456,3022969),(1457,100616656674966),(1458,3407993),(1460,968387732828266646),(1461,8560077473055761522824),(1462,66527702040612),(1463,20871340085),(1465,1040449724912951449),(1466,968391031161823382),(1467,27985322091),(1468,132506722296006),(1469,1071984270166843593),(1470,77379554490082916455153817),(1471,8302007716801951219848),(1472,9445818460806728720560),(1473,84627500836372126210662420),(1474,140753663492241),(1475,77380144830941916288123055),(1476,121510263562434),(1477,1121515617716535382),(1478,596757225156486620375187521680),(1479,8560329682332281020552),(1480,99517010829460),(1481,7017978670444667330772469918253060),(1482,196268530483268),(1483,486445390309769289),(1484,3121273),(1485,991340),(1486,8121098347),(1487,2924652),(1488,7248560196),(1489,59380205264969),(1490,93090424349585941761245209),(1491,25501900853),(1492,1153027619761291424),(1493,544982289659396116),(1494,209462670016532),(1496,3113067),(1497,486436594216566804),(1498,3416171),(1499,12618036868861838114889),(1500,1603340847549161545),(1501,1531270608053510169),(1502,1531271707766464537),(1503,13134982580128516423765),(1504,1603343596931948585),(1505,810733705035440277),(1506,117269973957713831009583108),(1509,25501851701),(1510,96717644530285399425548319),(1511,11437260579666835972118),(1512,792726454156722215),(1513,12617964804669589348377),(1514,208919357325419),(1515,188022998622230),(1517,153826075057111709574152350216366183202820),(1518,1585329197751713865),(1520,1603343596932210761),(1521,12148047933),(1522,29622150960302523693850649),(1523,208919356866597),(1524,25502244924),(1525,12148047893),(1526,195728505659460),(1527,13208332681418425950249),(1528,767549120891854861372280422425),(1529,1477228511432826888),(1530,508965588677959753),(1531,13577312604388260913200),(1532,13577312605488510935113),(1533,23958749244),(1534,231454446207012),(1535,12147204117),(1536,22885007420),(1537,11437260581316170539030),(1538,209464213651492),(1539,486442641329111076),(1540,94569275646117),(1541,1187949),(1542,1603340848152879149),(1543,1044962120432017571),(1544,1071983718196240547),(1545,66527702114340),(1546,25502294123),(1547,3440748),(1548,7248560164),(1550,186922815889428),(1551,14056711752231344865312),(1552,12617949221),(1553,1612420071593664610),(1554,193520556761168),(1555,1585329197751656521),(1556,186922815889476),(1557,186922815889481),(1558,22817710153),(1559,13577312605488510672937),(1560,12617996332616565317657),(1561,1896075923175522374),(1562,12147204133),(1563,1585320401457127449),(1564,29319919505398866802827289),(1565,89464679908407982143356936),(1566,508965587469877316),(1567,207264452165664),(1568,1914091971422060592),(1569,463922444504834121),(1570,1884259),(1571,1544788553761251383),(1572,2810167),(1573,94903075195733588503314458),(1574,1612349146650828835),(1575,544982289659371545),(1576,206716306645045),(1577,7584104516),(1578,33249260510079333622497321),(1579,13208364209366475661353),(1580,1612349146650828841),(1581,136904768676041),(1582,9187518998432739565704),(1584,991345),(1585,208931101515883),(1586,1603340847884443689),(1587,968391031162069145),(1588,12987016787980630630425),(1589,11437373174605322559519),(1591,11363464596172743024676),(1592,1612350796187099206),(1594,195720251195428),(1595,3121505),(1596,2891836),(1597,53332622671904),(1598,436900845263953952),(1599,968391031027605652),(1600,7969952806079697199240),(1601,1121528813870293145),(1602,3121511),(1603,34155733495842075348115481),(1604,12101573072443377524806),(1605,1612349146651091017),(1606,3416172),(1607,1540287703718486089),(1608,1121528814340202694),(1609,2031761),(1610,1603343596663775305),(1611,1585320401457094685),(1612,1040453574143418569),(1613,27984879669),(1614,136905372664001),(1615,16711876801),(1616,3022956),(1617,62129789829200),(1618,1585320401456848921),(1619,62128111894601),(1620,13577312604387119996969),(1621,954862637811957911),(1622,15532581896262875619353),(1623,34155954870289456668753993),(1624,871611341558262916286356455456),(1625,3615985224646304251954),(1627,999917328065355935),(1628,3615944689500274729001),(1629,1153058409979502793),(1630,32644613074284487991795737),(1631,12986944728737325310021),(1632,140754200436905),(1633,11437274092115052650534),(1634,11437274092114985426982),(1635,12885770301),(1636,104465886863513),(1637,106115154305177),(1638,96718234826097957221507104),(1639,136905372795096),(1640,38718309171841976923042819264792928400),(1641,1157531219791372454),(1642,106398090135930782821769248),(1643,230903952162845),(1644,1040435979809480854),(1645,127006345191593),(1647,109411956125732189210689610),(1648,508967238280642608),(1649,196819964190758),(1650,72846562326919315621159088),(1651,196828621234214),(1652,136903627710633),(1653,62129789435952),(1654,7969898772228406386757),(1655,116555816738900),(1656,7822104082230603603991),(1657,9187383865151929393302),(1658,7416352313939464470676),(1659,1153058407294771353),(1660,1400667318371532822),(1661,3121495),(1662,208914793455676),(1663,1603468391569072196),(1664,1153052361591742654),(1665,7969898756287098986644),(1666,11437373172956055117849),(1667,70125667467947571359850649),(1668,9445818463007429746864),(1669,1071983719337287846),(1670,1071984270166859983),(1671,7969898756287098986646),(1672,96717644530288698296016921),(1673,911196412949619837478170796056),(1675,7584104484),(1676,486447589332951090),(1677,1657386792527847503),(1678,1085498367583789254),(1679,1071983718196175011),(1680,1008928922883293336),(1682,12214706230),(1683,117110941851805),(1684,25300918332),(1685,896341132478258300384304611370),(1687,11806208973589243682864),(1688,8560293671679284551816),(1689,1004420927491260560),(1690,11437260581316170539046),(1691,819754099503210553),(1692,864790095776915513),(1693,188022797295638),(1694,1008923978503020628),(1695,963869282814124084),(1696,126458199302230),(1697,126458065084500),(1698,186922681647181),(1699,252562438029986288850331385860),(1700,1541621599501957116888347532460036),(1701,562164749229097570219685693761369778733060),(1702,140754200109209),(1703,193520556818449),(1704,1153058409308422345),(1705,1477290636524396551),(1706,140754200207513),(1707,12629004745080765877029493596563226628),(1708,1703885825068828578298268649308164),(1709,129672826749079889170309145),(1710,229255355711538),(1711,13577312605486631477289),(1712,111225344855148633401073705),(1713,96718234826099056934559785),(1714,33249408106556520653275209),(1715,1544796801105379401),(1716,207264452165712),(1717,194069507227716),(1718,1080973868846030929),(1719,1683633133582570257418299537145860),(1720,96718234970215894344867865),(1721,3121473),(1722,118210252169369),(1723,96718234826099057001693225),(1724,1585320401457225801),(1725,17115392637100354808231985657279463428),(1726,229254751608882),(1727,999917878961954969),(1728,999917329071923353),(1729,693275741144456008227447054358),(1730,4665206772184756009858194104090628),(1731,1153058409375523029),(1732,6653437517734143567478510691098649),(1733,208914457567291),(1734,14351949740946371952644),(1735,231452902572100),(1737,1603340845535633449),(1738,1657386792662081613),(1739,12101424440460393652249),(1740,10921215616363648040968),(1741,21542830140),(1742,96717644530287048760139807),(1743,1540282755446382614),(1744,119989023854011543407607812),(1745,1153058409308299417),(1746,208914793013293),(1747,1153058409308414153),(1748,1603340846676647972),(1749,1153058400918749208),(1750,878300893853974677),(1751,59377990410281),(1752,16643981411),(1753,1333096278779002897),(1754,12752183319),(1755,127005875314711),(1759,1085498367583903945),(1760,1477227411921223688),(1761,6641512467009475346465),(1762,84627943571735746118361096),(1763,197368914526258),(1764,10441199443482421362692),(1765,77380144857966264442282183),(1766,12629004730224578821920678820347691012),(1768,1153058399441846279),(1769,1121515618521759768),(1771,1540282755445858323),(1772,62129319673892),(1773,235851754487840),(1774,209463475421216),(1775,614080526323379183558149144696),(1776,510089935508051612032952303656),(1777,136904701575337),(1778,12101501009351378804744),(1779,927840490963058740),(1780,3984789487985929682992),(1781,96717644530288698228932633),(1782,25501802541),(1783,195719982325801),(1784,104465886994595),(1785,1333096279584350215),(1786,1071983718196240559),(1787,1558297153620107293),(1788,96717644530288698228908057),(1789,231454110531634),(1790,2892123),(1791,9187446923243293974664),(1792,136904701452441),(1793,14462634706242028232770),(1794,1121527164602867913),(1795,1540282755446382662),(1796,1544844630934953991),(1797,2292152470062705267505270049783812),(1798,209463475421264),(1799,436900846270636085),(1800,1657386792662163504),(1801,14056689230934203318292),(1802,3121463),(1803,990910129817329860),(1805,1585320401457127453),(1806,22817710148),(1808,2892097),(1810,1932132757338308688),(1811,436900844861300768),(1812,1612349146650714147),(1814,96717644530288697490612249),(1815,11584834534455803854867),(1816,6166585413865649138680627038830600),(1817,10920972421984172711944),(1818,2891884),(1819,10404224882845128286229),(1820,208914793062445),(1821,1039986902383313778744964022276),(1822,13577312604387119833129),(1823,25501851677),(1824,14316384831183379365892),(1826,1116998264529788969),(1827,1013431976378949785),(1828,1153027620230922301),(1830,1878059875398467634),(1831,188022327492615),(1832,1333096279584350225),(1834,202317723713553),(1835,1914091971422290000),(1836,3136212235698521391129),(1837,231454378967090),(1839,1896077572711030825),(1840,77379554490089514531823769),(1841,187473309876274),(1842,209463273996362),(1843,1080967826297438376),(1844,136904298913985),(1845,131952670515240),(1846,1715933587817988176),(1847,190221820534810),(1848,77380144799410672119685280),(1849,180333329285137),(1850,13135072691160773132386),(1851,69521462848593782441025686),(1852,71939609554645283163668642),(1854,8539075202030088999754796919472132),(1856,11437233557518980341782),(1859,136903627645081),(1860,1121518367436087494),(1861,486442641329258546),(1862,11953868503369007013954),(1864,15532644931812305838116),(1865,11806208971939439157273),(1867,13171484235866900537385),(1868,1896074821113389097),(1870,4169428067158065602601),(1871,170980635459634),(1872,231453775028274),(1873,209464213651524),(1875,72846340934460285912662152),(1876,963870386621178002),(1877,186922681409561),(1878,242661033077579106528583368726),(1879,17115575191167699038926681480905146372),(1880,117110606307481),(1881,1013430876867567764),(1882,1008928924963709084),(1883,209463542431794),(1884,1080970574069645421),(1885,1724175665335251888982071854546948),(1887,508966138031095881),(1888,3984933613069945708569),(1889,187473242865696),(1890,67707815756635976940814472),(1892,62128984072233),(1893,4169459615995359830057),(1894,1035932928931324066),(1897,1751954682080706564),(1898,8892375584755768656008),(1901,1585320400517308441),(1902,229253879316530),(1903,869295345141883030),(1904,5192853998655858968560248871420056),(1905,544994932499611701),(1906,999917328266371222),(1909,34156102471260893316792361),(1911,62128917241929),(1913,16711950552),(1915,127006546518185),(1918,16711950549),(1919,1715924790181109785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475980,get4 s2475980 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475980 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x302c5c2862d177d 0x253c2ed8c930dfe 0x250c044895700b2 0x17cc1f682468113) (w 0x22402c894f0bb6 0x16602b89530ca6 0xecc1dc82870571 0x302c5cf80588113)) (q (w 0x157406a8d0280b3 0x2561c48c028127 0x33fa04bc20b0639 0x229204ccabd1086) (w 0x2d5c654417b9ae6 0x36a41158450838f 0x24ac5258bf709a6 0x1ff4435881712ae))) (q (q (w 0x26428381bd0c52 0x13cc5cb83fd129e 0x154c2b38947127e 0x16dc36986d51286) (w 0x164493812f1296 0x329a04ccc0b1926 0x250c4a3893f09e6 0x249c2af85530ace)) (q (w 0x2272102cc9300b2 0x1b52123c1e11d22 0x99e6498957040a 0x251a143c6d51925) (w 0x157c2a989431856 0x31944248ac9050e 0x18b44a7892b127e 0x99c0de8b850c5e)))) (q (q (q (w 0x1d403c80991bce 0x324c02c892700ee 0x3a6449540999816 0x253c3388952837b) (w 0x2fdc617893f0c4e 0x1b5c605812f1296 0x1bfc4ab82b5040a 0x324c04c87031276)) (q (w 0x2e8a097cc0b1942 0x24fc4a782678bb6 0x4bc49586330c52 0x81460589430dae) (w 0x324c04c86ff12ae 0x253c2ed8e74825f 0x302c02b86d70c52 0x26437f8957040a))) (q (q (w 0x22744228c93025e 0x2aa444e81bd1552 0x24ec09785b71bce 0x324c60580990e06) (w 0x1d403c8059124e 0x1c0c6aa405780ee 0x1d638186d080b3 0x1b7a03bc47d10ad)) (q (w 0x354183407986d2 0x4be1b388a48133 0x22820dec36911f1 0x2882102c89d1ab6) (w 0xa1e4178cab0022 0xc8215cc01101b1 0xc9c63743978202 0xc12252c3730733))))) (q (q (q (q (w 0xb6472644ad815e 0x16de16c8314899b 0x226a31ec76d1035 0x1b1e15a87b70fc2) (w 0x2c4a393c00d1151 0x34440476d80ae 0x1e2e02b800b001e 0x3c43d478f96f6)) (q (w 0x1e5602b800d0016 0x26a23ecc33b11f9 0x3c41447db994e 0x1f7602b800d0016) (w 0x1dfa3f2c3db1d19 0xf8c3ad477f8122 0x1d6e1ef8d4687c7 0x28ea011c33b0045))) (q (q (w 0x235c6c2481b8bba 0x21261698e589053 0x35ea433c6711ac9 0xb4c56148758062) (w 0x22060198eae90f7 0x9a218bc32f062d 0x7c3b04269803e 0x6866a781a08ec3)) (q (w 0x16062c080650b05 0x21ea2c1c6571819 0xdc192487b89ea 0x2c46688a98072) (w 0x15c2d28d33001a 0x1c9e02b8726915b 0x1c9a474c1070a71 0x11412549278542)))) (q (q (q (w 0x24ce022824c9257 0x103a49bc1870545 0x24ee23384690922 0x83c18e493f8882) (w 0x67c7618bba9287 0x252e6e38c70928f 0x13c24a7c0ff0a71 0x4da4a9c4b30912)) (q (w 0x26724abc0fb01ba 0x314a463c9a1118e 0x176c2f9495b8bb6 0x15c00588b49477) (w 0xcc41c48dea916b 0x67c198811e9523 0x2abe32d89c69553 0x2252561c65b1341))) (q (q (w 0x22564c9899106ce 0x1b72563c1e112f5 0x2c4e2798b079d6e 0x263a593c5db0cb6) (w 0x2c1a5b3c99105b2 0x13cc5cb4b7185b2 0x2e165a4852296f7 0x37dc1b685ab0e85)) (q (w 0x1c645378145016e 0x382c51487a509ee 0x6fc13184cb0506 0x17d434c869b07ee) (w 0x228432985dd18a6 0x1e1c5ab889d108a 0x227c42f8a69112e 0xfb462942639762)))))) (q (q (q (q (q (w 0x1d0e10d861689ef 0x9223d2c54b0a6d 0x17745d04baf841a 0x2efe40a8e1c9743) (w 0x30a25e3c6b9194d 0x1ada5e4c89d102a 0x5d471b4bd98c62 0x175a0bac5790ae6)) (q (w 0x2ba459f4bdf8362 0x302e16c8d5c9807 0x24aa606c339131d 0x10bc29b492b8c62) (w 0x317e0ae81b29837 0xc92636c0130215 0x4f40534c6f820a 0x29e5208719016e))) (q (q (w 0x1d7205bc70d0601 0x15fc034413d8eaa 0x7ba3aac0570afa 0x4c008840f00ce) (w 0x106c263844e881f 0x31ce05481088ebb 0x24dc30b4c938a72 0x24de02b83210c36)) (q (w 0x32d602b800f1bc1 0x14dc29f85510211 0x11842b3804699bb 0x118602b862708ca) (w 0x33fe13c81670705 0x15c7588307000a 0x175c24984ee800b 0x34cc4314d158ba6)))) (q (q (q (w 0x15c2d285a3001a 0x34b632982669a47 0x348c2d285a30015 0x3c6ef4d2380ae) (w 0xcf40594d4780ae 0x357613c81ee9ab7 0x1263ac5dd18e9 0x57c758400581aa)) (q (w 0x3401d86189acb 0x15c393800b001e 0x361621886189af7 0x78c53e826f05ed) (w 0xdf6137837c9b23 0xa8a034c05700d1 0x15c02442a380ae 0x11e02b80468093))) (q (q (w 0x2e32535c05714d5 0x15c6684b8d80ae 0x34ce02b8d3299a3 0x2a007c057001d) (w 0x15c006400b80ae 0x22be02b88ae801b 0x239248dc0571235 0x15c0d248e580ae)) (q (w 0x69620e8cb280af 0x17745f486530e49 0x36ee23887469b73 0x2bce45385db15e5) (w 0xc726dec1e70605 0x373e1d28dc78436 0x2ade5e08ab711e1 0x35ae1fe8d6b1849))))) (q (q (q (q (w 0x37562ad862d199d 0x377e1a58339134d 0x377c4b2833312c1 0x18cc2ad86d69bbf) (w 0x1b542b386389bc3 0x13d45d54e198da6 0xe041bf80689757 0x388e14b82cc9c3f)) (q (w 0x22d2715cd330a7d 0x145a71bc68d0d1e 0xb32721c5590eaa 0x18c0f64e4b84e6) (w 0xb3a417c82f01b6 0x9ce125824904e6 0xd9c6f58ae30fc1 0xe061c081b4859f))) (q (q (w 0x3d2729c689124d 0x22bc29f40f58136 0x1a3468048af8436 0x1e2a680c21b0e4e) (w 0x21fa72cc53f0876 0x21fe007800b001a 0x342a72ec15f0365 0x342e10c800d0d1a)) (q (w 0x10e421d800b0075 0x39ee15a8ce09ceb 0x39fe34187070df9 0x169408386130a7d) (w 0x3a163c6873c9d07 0x1ad435682770595 0x3a3645a832084ef 0x3a3e1ce876d0736)))) (q (q (q (w 0xfaa6e2c1991b89 0x24dc66d4e9588da 0x3a6e10986251d33 0x13be2ec859909dd) (w 0xc922ecc4390c3d 0x62752c107073a 0x176401b4eaf874e 0x3abc1928c6f1c6e)) (q (w 0x3af621c803a98df 0x21ee05f887b1371 0xc8a3c1c6830f05 0x1a346c24ec781fa) (w 0x3c21a8e2a9b0b 0x3b3e15e82429c57 0xe9437b8e750c3d 0x144a768ceaf18de))) (q (q (w 0xc8a2dcc5bf0b72 0x3b5e69985bf841e 0x36276cc1011b02 0x306a06cc5191206) (w 0xda467e4ee78a86 0x3bb63b781469dd3 0x1e43bec77d06ad 0x14d468f4ef186d2)) (q (w 0x86e10d832518de 0x168c37c86f50f16 0x193474b46f58b4a 0x168c393478b9782) (w 0x16942d188b498df 0x31ba77acc99151e 0xf9c2324c6f8b4a 0x3be614f821c87cf))))))) (q (q (q (q (q (q (w 0x31fa6abc13f1aad 0x1c4c37e4efb81aa 0x6740cf87808e27 0x10ec07f88b48f03) (w 0xc2a780c5370a72 0x151c5414f0383d6 0x3c1e17088769e0b 0x2df2784c2e10e39)) (q (w 0x125c70f4b7d89d6 0x2ebe0f38bae9e17 0x1194786c48907d5 0x18941254f0f8806) (w 0xe6c1e94f118592 0x252a78ac2bd1e27 0x1c44738494b8bc6 0x7e433e86029ce3))) (q (q (w 0x16bc0bc811e9e2f 0x216c4274f19832a 0xe545144f1b8c8e 0x1c445ef4f1d8726) (w 0x78419d82329e3f 0x19403383849e43 0x3c963108b789e47 0x26cc4d88a87135d)) (q (w 0x2792793c9a9136a 0x25c2794ca09083a 0x1b0c5054d139a26 0x267c0f089889e57) (w 0xc0a2fbc5f717da 0x13cc4fd4f2d9c3e 0x178c3014f2f93e2 0x4d40ae80dc9e63)))) (q (q (q (w 0x2d0c4ca4f338266 0x3cd64ce8999133e 0x3259cc2d31671 0x10f279bc3a7074a) (w 0xf942064f398a5e 0x19c1c1440d88a6 0x12442084f3b80ca 0x248c36f441188ba)) (q (w 0x284e5098a1688bb 0x284c4db832713b1 0x285e0fd8a3e9427 0x271273cc6291cf1) (w 0x10d401d4f3d8bba 0x3cfe29b88b5020a 0x2c4454f418a72 0x3ba44d14f43801e))) (q (q (w 0x3ba64e48a0f1422 0xea2563cac71321 0x2fd44cf4f45810a 0x26844ce89951336) (w 0x312e1698c4a9e8f 0x272c4e98b4313ad 0x387c1844f49939e 0x26b446189829e97)) (q (w 0x3bc61698ef09187 0x304a7a6c2d91d15 0x387c1824c138ca6 0xda41b389929e9f) (w 0x614056807a9ea3 0xb647754185830e 0x2f7e3848bde9ea7 0x2f2c4d08c15133d))))) (q (q (q (q (w 0x3d5455786dc9eab 0xa7414c827e9eab 0x1b845d88cc684ff 0xa7616086b28533) (w 0x4dc4768ea90265 0x3aa645a831e91db 0xc7401b82151169 0x21645b34f57863e)) (q (w 0x14ec054888a96cf 0x73e12d81ce9eb3 0x258212dc1eb0605 0x27327adc32d068a) (w 0x2a401b4f5d8712 0x3d8616c87b29ebf 0x26aa7b1c2d9136d 0xe244da4f5d9eba))) (q (q (w 0x3a140f24f6593ae 0x280451f89fe9d0b 0x27a45db89da9ecf 0x2edc4d84f6993da) (w 0xe244614f6b9352 0x230e4df89ad139e 0x9627b6c3731371 0xa361ad8357051a)) (q (w 0xd6e4e98ccd130d 0x25a44c08d711399 0x26d47948bd2999b 0x30c44b84f6f92e6) (w 0x30c44b74f7193f2 0x12f421f4f7393ee 0x271c57a89d69eeb 0x1b74663864f1eef)))) (q (q (q (w 0x3db44c84f798dc2 0x2e9c4dc4f6d9ea2 0x3dee3708f511322 0x229a662c1fb1989) (w 0x2ae62ed81e11572 0x3df64e983891361 0x267270ace1515e9 0x3dfe4c389d3114e)) (q (w 0x30ba594cb2917d9 0x194c4ea4f818ce2 0x193c3928cfc9f07 0x1a2c383829c8e4b) (w 0x26d45218972853b 0x33f64d089fb13e2 0x3e1625b84c10d65 0x26027c3c1a312c9))) (q (q (w 0x27127c4c99703c2 0x1bec4b84f8b8ca6 0x26244fc899f13de 0x3d244ea46fb93c6) (w 0x3e3641d8bdc9e93 0x27844d48cc51395 0x20e27c7c9bb12fe 0x310626982b51882)) (q (w 0x25cc0f0834105e9 0x3e464c589c71342 0x3e4e01d80370a79 0x20f27cac5e30c0d) (w 0x7ec4d54b9d973a 0x134c4ed4f979302 0x332c7544f9993d6 0x1d143d782ba9f37)))))) (q (q (q (q (q (w 0x3e762a68f1e8577 0x17426a3c00b1a8d 0x1bf27cfc5cf078e 0x1a243594fa18d12) (w 0x3e9667d8ba69f47 0x136272bc4d31cad 0x1366226844f0906 0x3e9e1a1834d12bd)) (q (w 0x3ea61b482d306a9 0x1366391880f09b1 0x203e4cb832d1355 0x39ea7d5c0f9006d) (w 0x35b434c4fad86ce 0x146a7d7ca0d1402 0x10ac01d4fb1819e 0x3ed60f08c749f67))) (q (q (w 0x318a5bec1b116f9 0x1b82631c84315d2 0xc4303437b86f6 0x23fc7ab4fb78066) (w 0x3d5e217842b1d1e 0x18027dcc1d5046d 0x2c65a44a38946 0x135c0cb85b0996b)) (q (w 0x2b42405c80b1452 0xf527ddc7110356 0xda44e24fbd8362 0x28946f64fbf933e) (w 0x107422745838b06 0x37b6048808b128a 0x3f06048808d0b69 0x3f0e4e082d31335)))) (q (q (q (w 0x3f1604b88ff1151 0x36a7e3c1eb0485 0x3c4384fc98022 0x3f2e0578c1c90e3) (w 0x21da7e6c8111779 0x104c58c4fcf85a6 0x363478387149fa3 0x3f4e2ae8a829e0f)) (q (w 0xc127eac39b1285 0x3b3a7ebc15d02be 0x3c2c75842098412 0x1a2767cefb1fa6) (w 0xcfc4ce4f0b84b6 0x9d41214fd993a6 0x1af42844fdb84f2 0x29f413485f29fbb))) (q (q (w 0x2e41344fdf8bb6 0x6860d08d9e84d3 0x19e467182850d35 0x3cca142ca5116ae) (w 0xda7f0c0450aa2 0x3d4436f4fe381f6 0x2e665cc82989fcb 0x21434483a90df9)) (q (w 0x229c4c04fe78106 0x181c18788769fd3 0x3fae6f6893c861f 0x33144db4fed929a) (w 0xb641b48b309fdf 0x30ce619889c9663 0x26f47cb8d351355 0x3fce1d086fc9fe3))))) (q (q (q (q (w 0x3fbc5054ff58d16 0x3fde16183ca9fdf 0x3fe67978f611369 0x3ae6005800d1d71) (w 0x4d27fdcae91ef1 0x3aa27fec181030e 0x248c5cd4cc99992 0x337e2f18cde9737)) (q (w 0x3aa604180810d21 0x12fc25d83eb00fd 0x275c1b089a08977 0x40062ed899c9fff) (w 0x26ac4c78bbb12c1 0x9e40ad8068a007 0x3d160418f4482b7 0x40164fb867113f5))) (q (q (w 0x401e500819f12e1 0x27544d98cc51311 0x33144c55009940e 0x2824805c9d7136a) (w 0x25ec61789b8a01b 0x19e4675500f938e 0xe243be5011855a 0x1df616c83671b16)) (q (w 0x404e1d083a31a8d 0x21a634d8a6110d1 0x252a134c0c104d1 0xb6403b4a6185a6) (w 0x405e19489a2a02b 0x80452b80a71451 0x18043018c4d0842 0x3a2c52883ff07ee)))) (q (q (q (w 0x176c27987730d7e 0x4c08440a785b2 0x31d280dc1872033 0x407e143901d83a2) (w 0x2c92810c1cd0071 0xc1418180af03a2 0x157c4764b2587fa 0x1f0466248ed81aa)) (q (w 0x40960e88beaa047 0x2732813c2d91351 0x3d32814c9811f5a 0x3d7c4754f4d87fa) (w 0x40b610f831ca057 0x2f42817c8970dc9 0x113c1538607007a 0x26542698bf7083a))) (q (q (w 0x1ffc32d85db1336 0x74444f8b5710a2 0xf644e884515f6 0x272c3a4838d1f51) (w 0x10742578259127a 0x80c3038603147e 0x1c7438c87a70f22 0x78c3ba84fd09fe)) (q (w 0x3edc01e82d303b6 0xa143e785f915f6 0x227c44b884510a2 0x176c1128fe5113a) (w 0x224c465403d8cb6 0x1e46677902884b3 0x224e194834112c1 0x2882465ce630a0d)))))))) (q (q (q (q (q (q (q (w 0xff44654bd1820a 0x32be2798cae99df 0x3f9624d84930d6d 0xc12814c5db19dd) (w 0x40c635e8a4f949e 0x2ae055815901b5 0x56a06dc80d09ad 0x2ac18283071e76)) (q (w 0x5665e3822c8157 0x265c4f888fd1301 0xc9c195896482b7 0xf5413d85cc978f) (w 0x9340e68d5d03de 0x9a2e6c2c90496 0xcc45f840278682 0x159436d4bf185b2))) (q (q (w 0x2fc2819c70f0db7 0x178c75b47c18f82 0x2f1c198895ea06b 0x179c05a8714a06f) (w 0x1ecc60e8e410bca 0x1822720cabd15d2 0x33c44f4503994a6 0x40ee0928a2099e3)) (q (w 0x27344b48bf11355 0x3dcc4d8503d93d2 0x40fe62287b29ee7 0x3cc2820ceb71ef5) (w 0x28a2821c67d0402 0x7f430150458cee 0x65c2d741fd8cf2 0x9ca824c593208f)))) (q (q (q (w 0x412e04b820b074a 0x4136046808f0771 0x413e1698eb71795 0x1ce451481fd0e29) (w 0x9f447241fd9482 0x3ce625e8f3891cb 0x3fd2509c2e51425 0xeac81b4ff58e0e)) (q (w 0x391e2cd8e46a06f 0x6f27e3c2c31f8d 0x178c78b41bd85a6 0x3ae60078eb89e2f) (w 0x86a456c5a31159 0x6c3c0421b8d1e 0xaee04782ba8037 0x9623c0c5f91105))) (q (q (w 0x159c6684259864e 0x33462798d6a9107 0x17326b5c55d0265 0x353c0a945cd8e22) (w 0x414627a857882a7 0x86a829c68f0e85 0x23400d421b874a 0x2f460088bd08037)) (q (w 0x35aa82ac9431991 0x78c53e4d6b808a 0x30428450578cbe 0x158c2758d068183) (w 0x416642f87729a0f 0x416e27e841f1965 0x41763168567199d 0xb4c5d288a712b9))))) (q (q (q (q (w 0x18cc3694ba586c2 0x418633889eea0bf 0xe6417c81db1ab1 0x344184399864e) (w 0x2c12418c00b001e 0x289c5de4d598ace 0x125624a86aea0c7 0x312468246b58d6a)) (q (w 0x17362e680b6a0cb 0x2f72833c19f1bb9 0x1d4c061506998ee 0x16bc38a819f20d7) (w 0x22e417082df1c36 0x2bdc6148c1d1c9e 0x20545a487751076 0x13cc57a889d1142))) (q (q (w 0x1ecc5a99030a0db 0x2fc2818cabd15d2 0x692837cc311892 0x213c5f741a585b2) (w 0x41ce5f2896ca0e3 0x93412482970445 0x39043e18314a0eb 0x7ec279833501d2)) (q (w 0x41de2b28a8c9c83 0x1d220d2c5db0349 0x220438e86010cee 0x31ac3ba84fd09fe) (w 0x13f642887c505a2 0x2bf227fc2d11d6d 0xab434d4c6b8ace 0x3a5e74b8c64a0f3)))) (q (q (q (w 0x28ca83dc19b0b5d 0x198426886990cd6 0x41f616887748cc3 0x1a8248fc41d123d) (w 0xeda83fc4d31026 0x35c21c7c38f055a 0x13cc61c508186e6 0x421616e871ca107)) (q (w 0x3302843cd731135 0xb6c6d050898dfe 0x20543ba850705ba 0x2eee7318bba9b43) (w 0x6d2709ce130dc1 0xf4c1e68e6382be 0x42363b68320a117 0x2f3a5b1c10116c5))) (q (q (w 0xcbc4bb4bcf864e 0x321c4c4508f864e 0x280450689e312e2 0xc843b6831ea123) (w 0x27345e78996a127 0x277c5f08a00979f 0xcc44d550959406 0x271a84bc9cd12d2)) (q (w 0x1244278500da01a 0x267a84cc46908ce 0x18bc5a8509b8ca6 0x26bc6628984a13b) (w 0x92a84fc9c113a2 0x42346ba50a1841e 0x1c34660508d8202 0xec01b853ea147)))))) (q (q (q (q (q (w 0x24644a88746a14b 0xe6c84550a791b6 0x1c9c746508b8582 0x26d473d89789d1b) (w 0xc9c7094e7b934e 0x6c483b50a985a2 0x173436d8048a0ef 0x269a2e6c70b0c5e)) (q (w 0x191a7c3c9cf1f0e 0x12d42eb50ab8bc6 0x311460286e6a15b 0xe430d46e79246) (w 0x12fc30d50af887a 0x299c85750b18c2e 0x1852533c629087a 0x278a857c61b124e))) (q (q (w 0x3485250b39b52 0xa8c30b50b5801e 0x42ca151d0af0eda 0x9c4f250b398ea) (w 0x3cbc85bc9731316 0x1b4285cc9a113e2 0x185a85dc5bd0b86 0x148a14dc29b052e)) (q (w 0x1852797c9fb1e5e 0x27c2260c4bd0982 0x32a285ec9eb199a 0x2fec85950bf8cd6) (w 0x43067eb81b697f7 0x27326bdc6831af5 0x20bc4754f879f0e 0x3a661098e98905f)))) (q (q (q (w 0x2fba6bdc6211af5 0x7ec19a80e900ee 0x3dfc4e14077883a 0x1dc35e83169eff) (w 0xc5e58d85b280ef 0x271c3e0c7c11521 0x25cc4da8a0313f6 0x43160658518a187)) (q (w 0x145a863c5db00ed 0x6de0db815d02c2 0x42a2864c84515f5 0xcec4ae50a986e6) (w 0x43368008c52a197 0x9ca867c8fd12f9 0x177476450d18426 0x430e86189d69d93))) (q (q (w 0xeca869c6ff055d 0x84430c50d5833a 0x1eee3dd88a6a1af 0xf2a86cc653141d) (w 0xe942df50db834e 0x43761b4899c8b7f 0xb14126827b0d61 0xb140f5824ca1bf)) (q (w 0x39862ac8e60a1c3 0x438e19281f11631 0x119282dc5e520b5 0xfaa31bc637008e) (w 0x120c2d650e5885a 0x43a642d90aaa1cf 0x270a875c1951c15 0x298c22e50dda1ba))))) (q (q (q (q (w 0x30344af445d8c8a 0x28544d14a639eb6 0x321458c4a159426 0x176c61986dc981b) (w 0x39444944c338cb6 0x8541924c85925a 0x84c6c24215874a 0x27ac60e89f49eb7)) (q (w 0x425684a89eaa1db 0x27c44ed8b4313d9 0x3e644f850ef93d2 0x279465f8f2ea1e3) (w 0x435e31590d6a1e7 0x220432f81d916d9 0x107c07780ed03fa 0x197e2ee8be483fb))) (q (q (w 0x41b25b6cbe512e9 0x1d8463a50f58bb6 0x57c1c250f787ee 0xf341e98e1f04fa) (w 0x1d2e017874aa1f3 0x2e720bdc36702f5 0x338a5cec00b001a 0x176c6a281fd0cf2)) (q (w 0x29444438abd09e6 0x3bc51686c3111a 0x5440768421083e 0x30746cf8e070b5e) (w 0x223c55e8b471076 0x3be3618887110a 0x40fa0a8c95307cd 0x164c3eb41fd85b2)))) (q (q (q (w 0x275426689a687cf 0x3372266cae915ea 0x2f844e547d78856 0x26bc1c489d092a7) (w 0x32244dd50fb9382 0x1f5a644c9bd1382 0xff44f347d78026 0x43fe0cf8966a1fb)) (q (w 0x26ca4a9c95313a9 0x381a880c9c50712 0x19d46af45918b22 0x351456286549abf) (w 0x44161008ce2a207 0x441e15986510d35 0x2e722c8c4210b21 0x17745894b9d801e))) (q (q (w 0x24cc0e68222a213 0x2b061f68ac0a217 0x3fe2882c6792209 0x33d27fcc5db18c2) (w 0x2c85a510d815e 0x443e63089c6a16b 0x27fa644cc89138d 0x3fc772509fa13e)) (q (w 0x444610687829dcb 0x26aa889cbcb1339 0x1eac6254bcf979e 0x445e3bc8528a22b) (w 0x26ac6788cf92079 0x25ea678c9e9137a 0x177474f4cf9985e 0x273c4ea91199492))))))) (q (q (q (q (q (q (w 0x27c48788ca2a237 0xd9c6cd812ea23b 0x26ac4f88981025f 0x56c4de511f937a) (w 0x44860d383d282b7 0x35142c883e70e8d 0x1edc5a38d910f0a 0x221c4428843157a)) (q (w 0x1d1e279832d18a2 0x20f23c2cf511321 0x20f6007800b001a 0x32a2628c2d91cb5) (w 0x297a6c8cb57098a 0x396e327865521ee 0x27c27a8c33112e9 0x21145f047918f22))) (q (q (w 0x3eb444e898912fe 0xb6488d51239b16 0x27ca88dc9a712ca 0x5b418950fda1fa) (w 0x6f44d1512582de 0x13ec3de41bd9392 0xcf41b988188f7b 0xad42e383b09033)) (q (w 0x6c2da45c786e6 0x2af4400883508a2 0x359409b401b902e 0x38b26b2c0d70abe) (w 0x3c3a893c2a90716 0x69c67a4f0f885a 0x4c087512981ee 0x82c124512b8882)))) (q (q (q (w 0xdc087824983ce 0x214040912aa25b 0x3c0c034512b8446 0x6b42488f039c3e) (w 0x114681846908ce 0x92c3b683caa25f 0x44c60428081057a 0x92c1e5831b0445)) (q (w 0x4941835133a262 0xb642ed8b12a26b 0x2c4c32d8a109627 0x27cc4e489b713fa) (w 0x81c57286c31e56 0x2842589c23b0c62 0x2b943618f2b1bb2 0x2be41d1876c95cb))) (q (q (w 0xb243838b811256 0x44d40e88b1315ca 0x15442ae856706be 0x1c1c5684ae5824e) (w 0x2bec5908bd695a3 0x284450589fd140a 0x3be2c580ee9627 0xc12589cb9b1625)) (q (w 0x1ea572c12515ca 0x361445a80f711a2 0x1bc41d1878e91a3 0x234411c83d50796) (w 0x1145d781272262 0x1e3a1e5cae50c56 0x2f5c4fd4b219c6e 0x2f5c5024b819406))))) (q (q (q (q (w 0x2d245c08c6113fa 0x39fc5cdc6e1113a 0x84459083a30312 0x2c8631580df0496) (w 0x2c8415e823911a1 0x2ebc2b183cb06be 0x1544572862b008a 0xb245cd43cb8ace)) (q (w 0xf2c185893306be 0x4942b1856701be 0xf2e572862b0aa2 0x234621884db08c9) (w 0x2b9610882bd0495 0x2c8670f8ff700d1 0x34423484670922 0x69c03d8d03085a))) (q (q (w 0x2ebc1e580f7030e 0x43a07bc62b008a 0x32425c8b17162a 0x22d4218912f08d2) (w 0x1143158ae501ee 0xb0c89940f78796 0x3d7c2018e1f00d2 0x44b4217893a8973)) (q (w 0x540f38b6b001a 0x43c15e90a0962b 0x119c214842b116a 0x48c58a8f5f0972) (w 0x11406a80c901a2 0x4292087c0f70796 0x44ac07d842b0a6a 0x24cc12581e7041e)))) (q (q (q (w 0x44bc07b8045057a 0xf0437e420f8796 0x3e4111824b0792 0x10a425f912d0022) (w 0x83c45a842f1a62 0x1140878d03225e 0x2c4a087c0f70796 0x1d3c0e880df15fa)) (q (w 0x1a40c382ff09ca 0x29d407e907503d6 0x3dc068808301fe 0xf2c0d38d03008a) (w 0x5449f420f821e 0x3fc0d38093041e 0xf2c022810f0106 0x2e242e8409381ee))) (q (q (w 0x280a087c4e508c6 0x2e6a107ca0518c2 0x12e606f8dbd06be 0x27f45eb8b1b1849) (w 0x1cdc5eb89e8897f 0x221c4428abd168e 0x12fe10784bf0d86 0x18c400a810f0971)) (q (w 0x61c59081890c66 0x100c7868462821f 0x61c590810f1ebe 0x2c84334849c821f) (w 0x2f7c2c044b9830e 0x115c22083e90972 0x340c068810f08a6 0x11404181a70312)))))) (q (q (q (q (q (w 0x24c31880f70796 0x2d1c5958b80821f 0x1b0c443888515d2 0x162c40e8bd687d3) (w 0xfa610783e913fa 0x2a34220c18f0362 0xf2c06f8045021e 0x43e04986330c62)) (q (w 0x14647e984971e9d 0xf2c087845381aa 0x114e1e58452821f 0xf2c06f84411a05) (w 0x110604986330c62 0x2c84201842908c5 0x131404b88a920aa 0x37c02284bf073e))) (q (q (w 0x24c31986310796 0x2bc087845301f2 0x3e6220812301a2 0x2f7c1cf859f20a9) (w 0x114e1e5810f01f2 0x139445a839b1641 0x48c07c845309be 0x43c07e844101a2)) (q (w 0x22d42d18cdc81f3 0x100c7af81e70412 0x11468180d11642 0x40407f80fb0796) (w 0x3e47678093081a 0xe6e50d8036821f 0x100c1118fc700d1 0xe6e042839b002a)))) (q (q (q (w 0x100c01b81e70411 0x6b41cd88b51e06 0x3dc022810f0246 0x3e407f810101f6) (w 0x118c26d8f2c821f 0x79c10488b5085e 0x48c590439b806e 0x6b4781444181a2)) (q (w 0x11061e584411a06 0x28445058a3f141d 0x118c786844088a7 0x114087839b0856) (w 0x3e407f80fb0796 0x1224259847a821f 0x340a208c41107d6 0x88a220c0d1035a))) (q (q (w 0x1a40f58fc704fe 0x104423184031c3e 0x24c02280150856 0x3e40808ecf01ee) (w 0x14da07bc3cb0882 0x103410488b50b46 0x3dc01b839b03ce 0x3ec31880450cd2)) (q (w 0x24c07c8ecf01fe 0x169a049c10f0796 0x82400640f78a76 0x2dfc07b40f983ce) (w 0x1140498d0f034e 0x2dfc2d380f91f66 0x69c02281330192 0x284207bc0931a1e))))) (q (q (q (q (w 0x30fc3618f2b12b6 0x18cc23183ed041e 0x12f425b86310c56 0x2dfc2c480f71a62) (w 0x24c687818f008a 0x1cdc2c58ec281ef 0x43207dc9f313fa 0x2d1c39b89e90a42)) (q (w 0x221c4428c3f157a 0xfa410780fb0d86 0xe2087c63101f7 0x24cc23481cd0852) (w 0x11416484e10496 0x2bc5bf810f01f6 0x11409980c901aa 0x2bf40498d0f031e))) (q (q (w 0x7ac16189328413 0x24c5ae82088447 0x10ac7c9420981ee 0x2aec07d427f8a7a) (w 0x41d40f5806909ce 0x3b7c0c780af14ea 0x9fc01d842d001e 0x3dc10481a701f2)) (q (w 0x3245bf844101aa 0x24c68780450266 0xf2e319810e8737 0x3540578b7f0736) (w 0x82407c827f031e 0x32407b8d0f034e 0xe6e04980450266 0x426424890e100d1)))) (q (q (q (w 0xf2e1e58a7508ce 0x18ac572800f1275 0x69c022813301aa 0xe6c10480931a1e) (w 0x3e413f839b0796 0x63c0d380f70412 0x343c05780d50192 0x1140998b7f0882)) (q (w 0x100c01c40f78126 0xb24273892b08ca 0x1148708069008a 0x158c2b380fb0073) (w 0x3e407b85510aba 0x158c2b3810f008a 0x3e607b85510aba 0xaf489882ff1265))) (q (q (w 0x8260498045025a 0x139c358849908c9 0x43c125892701f6 0x3240058f03057a) (w 0x158c2b3804501f2 0x3e607b85510aba 0x9fe022910b0495 0x436a1cdc2c901f5)) (q (w 0x24cc13f82ff073a 0x158c2b3810f0736 0x20407b85510aba 0x24c02281a7025a) (w 0x3440d68cf48797 0x2b6c13f40d18126 0x159c049810f0736 0x2142a8855d0ac6))))))))) (q (q (q (q (q (q (q (q (w 0x3dc06883cb01f2 0x1b0c5588b1881f3 0x1c1c15f827e821f 0x115407d82c915b6) (w 0x159c04980f908b2 0x3dc2a8855d0ac6 0x3ee104827e81f3 0x27cc32d8a270e6d)) (q (w 0x3fe44de41ad9422 0x221c55e873713da 0x3ea0d6c1ad0d86 0x2b6c0d682c90c62) (w 0x15442ae85670126 0x3e607c818f01ee 0x33d418583c51265 0x169c37e40fb8126))) (q (q (w 0xc7c13f80850542 0x15442b183bd078e 0x24c67a81a701ee 0x3e405780fb0472) (w 0x318400b40fb860a 0x377436e41ad90c6 0x28444fe865b0b16 0x31844fd4209841e)) (q (w 0x223c41d85af0b16 0x82610782090d86 0x63c104420f8c62 0x158c049855119ea) (w 0x3e405780f70ace 0xb2407d892a8413 0x33d40c7820f0412 0x158c04980f9015e)))) (q (q (q (w 0x3e607b85670aa2 0x3ee07c862b0445 0x11407c862b1e1d 0x6b406880fb00d2) (w 0x18ac5d780f70ace 0x2a07bc0f9008a 0x3dc06491290d1a 0x11407c862b15ca)) (q (w 0x3dc06491290f1e 0x3e4022862b15ca 0x1a1424c86b081ef 0x4082104c4e711a2) (w 0x4b40648039085a 0x24cc1048727034e 0x1a407b82c91e22 0x18ac5728baf01f6))) (q (q (w 0x11404980d101f2 0x24cc10681ee8073 0x11401c82c91e22 0x11943548d1c8127) (w 0x184c22a90de81a3 0x4b406e840f01a2 0xf547fe81870aba 0x24c03182791fee)) (q (w 0x3c444998727034e 0x11457280390592 0x3460c485a68127 0x2af46d490250a15) (w 0x27c206ec3fd1086 0x159c2af89e5185a 0x3e67fe90c081ef 0x5f45048db717ad))))) (q (q (q (q (w 0x2e8207dcc6b13ca 0x162c4f28523197e 0x207c491883509f6 0x355c05282e2834f) (w 0x15d40ea848107b6 0x17d42f98def0ae6 0x227444b88450f0e 0x380450486dd160e)) (q (w 0x255407d898b034e 0x13ec2c588df123a 0x207c2ee82e5061a 0x3a6207dcc631246) (w 0x3ec50641a78c52 0x334c07c813681f7 0x1b5c11d8241063a 0x355406a855f0132))) (q (q (w 0x116c02540f99d62 0x7be3798ed6826f 0x28aa104c3d90845 0x3a42107c4170836) (w 0x5f2111c1e10cb6 0x2f12120c7fb168e 0x157c86242e38cba 0x29c47ba853a8737)) (q (w 0x36405480130797 0x2cbc74440d98a32 0x29c21f4c0830312 0x31ca201c5451cee) (w 0x166c2e743e987d2 0x103e14d8b86881b 0x25ac4fa8c37139d 0x13ec27a89e88823)))) (q (q (q (w 0x188438586d28853 0x115658f8af48883 0x245a22bcbf11381 0x20ba22cd02b0026) (w 0x25b2232c8eb0152 0x115e4e889af08ae 0x1192233d0250241 0xc7418f8469839a)) (q (w 0x122649b831c88f7 0xd52259d00713a9 0x18c2c244b984a6 0x20dc5a487bc897f) (w 0x13b403382ca89b7 0x2a0c24b85848597 0x137e2af8d651df6 0x30ec22785ff0829))) (q (q (w 0x20e43cd87ff16ae 0xfc0cf85b5106e 0x247a20ac2b509a6 0x27c76e42418482) (w 0xbbc76987b289c3 0x1c843ab84e10186 0x9bc0aa84870e72 0x13d437086dd0a0e)) (q (w 0x19120aacae9157a 0x6ca243c4730cf6 0x173c2eb816182c2 0x35d40c090c08367) (w 0x86423244e19bfe 0x1422273c31d063e 0x194471e44ed817a 0x14d40c490ae8a17)))))) (q (q (q (q (q (w 0xa6c34384948a43 0xb2c13b4495881e 0x125c2ea42cb8d6a 0x29dc085455d8922) (w 0x125c53945d18312 0xfc79045ff8a32 0x3534379831e8c27 0x19763168ea68ca3)) (q (w 0x1972354c58b1885 0x1514445465d8ac2 0x218e2ad8b048d63 0x232a454c62f1599) (w 0x21f427a83fd1182 0x20c474688cd0d62 0x3400585db0c5a 0x23066bd87dd001e))) (q (q (w 0x20ac0be907710e1 0x213442a80e90ef2 0x21fc20e84fb1632 0x18b441885db1182) (w 0x23346bd87dd03f6 0xd44548cb51d1a 0x1c9c007800d0016 0x153c49d48a99532)) (q (w 0x19bc26282769183 0x20ac0fd8ce31b2e 0x233422086db0fba 0x21f41fe88a91d1a) (w 0x3c006800b196a 0x205c40088111502 0x21f427a83fd0a0e 0x1b6e006800f0016)))) (q (q (q (w 0x2a046bd8c590fb9 0xb2c33785071022 0x3a3446684f50db6 0x21f41fe84431152) (w 0x3c006800b196a 0x20f236dc6ff1982 0x13d45cb88d18ca6 0x21f436d86210fba)) (q (w 0x1b6e007800d0016 0x23b43d980091bcd 0x1dc5f7882b109e 0x1e544668035044a) (w 0x107427d8e8d1152 0x3c36d86b110fe 0x35ec3ee800b001a 0x1dc844882480ef))) (q (q (w 0x2c006800f0bb6 0x230203bcd7b0fba 0x3c005803b006a 0x1dc418862d001a) (w 0x20c4316893a8db7 0x2c01d803500ee 0x30e2460c00d001e 0x159c415891f8b16)) (q (w 0x21c443e84f31182 0x20c432e88a90f2a 0x2c01d803500ee 0x233443f800d001e) (w 0x1dc4188dd51d1a 0x1dc35886da80ef 0x1de007800d0016 0x5a279c00d1e85))))) (q (q (q (q (w 0x153c4188077194e 0x2c358887d09ea 0x13ce279800d001e 0x197603b8159002d) (w 0x1ac6006800b001e 0xd445a909311d9 0x13cc007800d0016 0x1e543dd87ea8db7)) (q (w 0x1dc00b8059107a 0x2c11286db1bce 0x21f4415800d001e 0x34007800b0d62) (w 0x1ef456d88788d63 0x2c00788b51692 0x1b6e279887f001a 0x142c6af819517b5))) (q (q (w 0x37dc2d98d790d32 0x1b6c416883710da 0x193464387950fd6 0x1ac441e84fb0b16) (w 0x21fc3ea87d10056 0x1dc00b84d309e6 0x142e006800b001e 0x13cc2858a671049)) (q (w 0x34005800f0886 0x29445a1883c8a17 0x13cc43f817d1046 0x1dc00b850b0fba) (w 0x142e006800b001e 0x20f2358c32110f1 0x3c03b80170ce2 0x314a36dc00d0016)))) (q (q (q (w 0xd475c8ca319da 0x3400580170076 0x176c36d8077001e 0x1ac203bc50b1062) (w 0x13ec45a87271872 0x20ac279887f0b16 0x2c28588310ace 0x2332358c00d001e)) (q (w 0x1e543f58adb17ca 0x1dc2b3882b0d62 0x3c006800b0bb6 0x13ec2858831116a) (w 0x1de279887f0b16 0x20c403b8a850fb9 0x2c01d87270a16 0x21e203bc00d001e))) (q (q (w 0x3bcc43844f3954a 0xb4c579450b80ee 0x39c88a87508d63 0x50c0c9838d0b2e) (w 0x155c32e887c8db7 0x20c4006800f0016 0x1dc438850b0ac2 0xb243188ce480ef)) (q (w 0x2c01a824a8a17 0xb24393800d001e 0x241968a228497 0x22d43938aa5119a) (w 0x176c03b8d4709f6 0x1f74007800d0016 0x4b232ec24b0c4a 0x4b60d88fbd05fe))))))) (q (q (q (q (q (q (w 0x20ac19c8b0917a5 0x19746f38243025a 0x189441887dd083a 0xd4164824b0c62) (w 0x351c007800d0016 0x2a94466870900ee 0x4b627d88b50e4e 0x2c0078b9d002d)) (q (w 0x4b403b8d47001a 0x21fc2cd90a4825b 0x3c006800b025a 0x9bc0ca8152825b) (w 0x410c36e86e10b5e 0x2c3e8802b107a 0x2a94466800f001a 0x221c57488b50e4e))) (q (q (w 0x223c41d888d14a2 0x5f443f90b50b12 0x22145a3812d10e2 0x2dd4616887c82a7) (w 0x5f443f81531056 0x3c005803b116a 0x2af40968871001a 0x54e4428b47110e)) (q (w 0x21f443f80ef002d 0x9fc6b58fe10592 0x1f543e8802b0072 0x351c007800d0016) (w 0x2334096887100ee 0x17ec45a8727154a 0x21fc5968cdc81df 0x3c005803b0f7a)))) (q (q (q (w 0x2d1c4668871001a 0x92e447883b110a 0x21fc3a39105002d 0x3bc7f0887d0c62) (w 0x1f543e8802b1ad6 0x4b443880771a8e 0x22d43938aa5119a 0x379c004888d14a2)) (q (w 0x2c0a988310072 0x1bf2015c00f001a 0xf2420f8a5719ce 0x4345eb8a950782) (w 0x74443f85a70486 0x2bc09582fb1116 0x379c004832d0056 0x63c125882b0072))) (q (q (w 0x2c3ea80350fa2 0x1dc6a3800f001a 0x2a94466812d10e2 0x221c3db88b50e4e) (w 0x22145a3888d14a2 0x2b42004c1531062 0x2c37081ad06be 0x2ba403b800d001e)) (q (w 0x1ad2004c009110e 0x187438386250d06 0x2e746a3402b8592 0x1f74015801700ee) (w 0x3c005803b0012 0x1b0c393812d001a 0x222004c0771a8e 0x362c3f540178332))))) (q (q (q (q (w 0x1b0c4438ae911a2 0x243ca80771a8e 0x26006800f0016 0xd243ca833709e5) (w 0x3c00687270016 0x32d403b8d47116a 0x2ec441e40098012 0x24364888715d2)) (q (w 0x14f2004c0771a8e 0xe5c080823f026e 0x2e5a8855309c2 0x258a006cbe11365) (w 0x3e4b489611e9a 0xae5ee8b331859 0x278201acd312131 0x25bc50489ff1676))) (q (q (w 0x26cc27d8c388077 0x2ccc284408992e2 0x4ae1fe896681df 0x27c2096c4990a25) (w 0x2e947c44137a0c2 0x54e172836105ee 0x328a0d6c3a70011 0x3d6c004423f89a6)) (q (w 0x12125c3a5074e 0x165418efb092e 0x146424b81670b09 0x13d458343c19506) (w 0x13ce0e6821c8793 0x14e42eb817f0011 0x13ac2a4859b1fce 0x175c04081608c3b)))) (q (q (q (w 0x13ac2cd861d081a 0x14dc61186fc82c3 0x187638285410b36 0x1976382859b0df9) (w 0x1a235ac6831b7d 0x144c28b840901ae 0x15fc0838ee08813 0x10362068ad30b36)) (q (w 0x169421990d70011 0x67c63e47278b46 0x26844b98a030b16 0x35cc840474793f6) (w 0x25ac4cc8983174e 0x277401389e88ea3 0x25ba3cac96b1306 0x270c4e989b117e2))) (q (q (w 0x1f462ee89708f77 0x223eac4311a39 0x1b623eec6870d0a 0x126428d46d98aa6) (w 0x1fae1828f4f11ca 0x1f603f807d0011 0x1fe6938e1f1e15 0x19a48698fbb0ad5)) (q (w 0x10dc75e8ae50012 0x43941f585130092 0x1fc24c849b091e 0x79c18280cf1d62) (w 0x1ec03e456b8606 0x15ac312866880f7 0xc0c06781e700f6 0x189476a407d860a)))))) (q (q (q (q (q (w 0x35417f80490cd2 0x123c03d90e50fd6 0x1f603e807f0932 0x19a431282c90489) (w 0x3ec403e820d03ce 0x1f603f84990936 0x15b2106c18b196d 0xbfe29f85390866)) (q (w 0x1cda247c1891519 0x130485744999802 0x7b613d81ec8ad7 0x15b606b857f0a2d) (w 0x1fae29d85210a6d 0x20962058a1d00f5 0x10e429b85990fd5 0xef61de8e5c8fd7))) (q (q (w 0x20ae1d183a10011 0x1b72418c5e51af9 0x2d4580483d9cca 0x1cdc28383f9017a) (w 0x3f5c0da487189ea 0x2040c3902c90f3 0x2c7c39b487d9442 0x10a439b8f6890ff)) (q (w 0x2652445cb49102a 0x257c4cd899318d2 0x169400448a99342 0x269c5218964916b) (w 0x2792460c9cf1326 0xac4f048cd985a 0x67c761402b9412 0x1cdc5ff86e091a3)))) (q (q (q (w 0x20dc41a881515d2 0x24fe2ed8be49277 0x145a4adcd6702f9 0x34d250ec0d302ce) (w 0x2902511c2d91d3e 0x1a621fac71907ea 0x31a251c6770946 0x31e08f81210136)) (q (w 0x1dda521cc77184d 0x6240044a57a22e 0x16840044a67897a 0x29de3148b5094eb) (w 0x1ea53ac59f14e9 0x43fc4e540cd819a 0xd601a8536950b 0x16b2552c13f06ad))) (q (q (w 0x309a558c5af21d6 0x1cac6344acd9882 0x4ae09589688e57 0x179c3d981c50c0d) (w 0x2bce1608f1295cb 0x24271859f0ba9 0x2c060d88af31996 0xe7c1e781670709)) (q (w 0x19c031858682cf 0x25740d88b0102ce 0x138c7c285d680c7 0xf4c472839d0012) (w 0x15643aa82c707aa 0x6c45798b0100c6 0x388c18e406392ba 0x59e1e7839f04ea))))) (q (q (q (q (w 0x6c4031839f07a6 0x34dc1a2870912ba 0x2622031c9771a72 0x3c42ba42758ca6) (w 0x225c5a4878717ae 0x162c7138bcb113a 0x260a078c98509f6 0x25ec1cf80f11aea)) (q (w 0xcb419f8d391a6e 0x18c4bb834512ba 0xb041d083d280c7 0x17440f68caa81e3) (w 0x17142e085bb053a 0x3fd45798df10b36 0x17520f6c39f15b6 0x3cb414386ab0afa))) (q (q (w 0x87c0d581cd07a6 0x1bf473f8689124e 0xe7c18e81ed14ea 0xe16040908a83db) (w 0x16ee0d8871107a9 0x26044c483fd1879 0x21b22e0c98b12fe 0x153c45545d197fa)) (q (w 0x22ae6a18be48d57 0xf4201bc103006d 0x8c4e741038746 0x26e2580c9991306) (w 0x2b403d4b05a236 0x1e563ca8998815b 0x25ba32fc4fb0cbd 0x9c4d44b098d62)))) (q (q (q (w 0x263c4bc89ab12c2 0x265c35889cc804f 0x2c4e4de898113da 0x288a58ac4f512d1) (w 0x3aac4ca4a238712 0x141c28283fd0256 0x2c86008821e9637 0x245a596c10b0542)) (q (w 0x245e18f831d1642 0x2eda590d0291329 0x1dda1d6c41d075a 0x1d9c08f4b2f85a6) (w 0x106620c844a96bb 0x26425b5c4731b75 0x2dd64de89631d56 0x2dfe4b88eab133d))) (q (q (w 0x2e0681b8bc71325 0x1e7a599cb3318d1 0x13bc2e9479f9592 0x2dfe5bf89ee89df) (w 0x3aac4668be112cd 0x3cdc21d8c10970f 0x2e6e327823e9713 0x27344b2887b1325)) (q (w 0x22a43c28c7890f7 0x141c05f812a8f0b 0x358c4ae412b8a12 0x20c0d94b9d9bf2) (w 0x25da25ac43f096a 0x25f25d2c993068e 0x2e965d28341067a 0x2e944b290cb12bd)))))))) (q (q (q (q (q (q (q (w 0x37145228764974b 0x268442489c6948b 0x167468a4bc592e6 0x2e9a041c0830356) (w 0x88c44e487f90fe 0x2f1e19d8a3506e6 0x15a25edc4390c29 0x378a05bc0b70b9a)) (q (w 0x162c4d645cd8abe 0xcf44d34bfd935e 0x2e065c08961131e 0xf0e5c783c319b5) (w 0x1b5a600c4131d11 0x3547624c238abe 0x163c2818df6987f 0x1d1438a805514de))) (q (q (w 0x1563f687f10f46 0x156c4b98eab13e1 0x227440a8afd0ace 0x33623d1c9e50dba) (w 0xc7229acebd0a6a 0x86441747f18c22 0x20be0d3831d11fe 0x10ec6bf818b2119)) (q (w 0x14d20c5c553143e 0x35fc50f818b11fe 0x172c640418b8aa6 0x14d62a98a8309be) (w 0x229c4f884df1341 0x227440a87b9119a 0x1c044eb89c71ef2 0x262c0258b4b0e06)))) (q (q (q (w 0x137e3558b510c52 0x20ec8798c2913e1 0x228447688151692 0x12c37080fb113a) (w 0x162c4d08e011bc6 0x41022e5c4df13f6 0x30b461487a30bd6 0x229c4c585cd13e2)) (q (w 0xb9426f89fb09f6 0x22743dc881505a6 0x271c1b385cb174e 0x1c0c4eb87011406) (w 0x227440a88cc8b97 0x157c4f88af50bd7 0x275c4e385cb0ace 0x55439b45cb8e06))) (q (q (w 0x247446f8155957a 0x37223d1c9f112aa 0x1b8423f814706ea 0x1e1c44e85730aea) (w 0x118223fc811102a 0x30a41f690f319e6 0x104c0c784c508fe 0x16bc2d680df01da)) (q (w 0x2f5c79783e71c36 0x27c43d1881f106a 0x13ec088895511be 0x137c50189fb0b16) (w 0x172c36a40ed936a 0x205429589a088ff 0x11fc2b388cd01f6 0x137c4fd8d5513e2))))) (q (q (q (q (w 0x1154076447f8b96 0x27c46d18505119a 0x280c23f85cb1aaa 0x3dc6a888cc81db) (w 0x28345d8889d102a 0x3b44eb805913e2 0x3b62e58a790b96 0x40343e18ae91eed)) (q (w 0x78417a40f781da 0x271c4eb833b08ab 0x1944005447f9316 0x280c07d89fb0202) (w 0x3dc23f89a114f6 0x53c1ed8a3c8017 0x2a07bc5750ae6 0x159c64f400b98d6))) (q (q (w 0x16e46bf400b8016 0x11fe080840281f7 0x3e40be8fa51341 0x327c53d89d71406) (w 0x11fc4fd89e51412 0x3b42af86d70c72 0x33ec0be447f8016 0x29ec4eb8a03174e)) (q (w 0x27940768a09193e 0x37fa26fc55f0016 0x327c0f78eb50096 0x3ec48184bd087e) (w 0x27ec0808d7f143e 0x157c00580ed09be 0x268207dc47f1aaa 0x157c23f80fb1432)))) (q (q (q (w 0x23b429a8b4a81f7 0x125c412447f8096 0x44009839b1506 0x287403440138abe) (w 0x286c0f5807b080e 0x3542af80991d62 0x2c07d847f0026 0x4e2af80d50a32)) (q (w 0x26d402c90a913ad 0x2bc00989a101f6 0x41c207dc55f0a32 0x28321cdc5e31c9a) (w 0x268407683731652 0x275c07d83ed0026 0x1384799401380b2 0x3ee080804b17a2))) (q (q (w 0x2e9c1af83031341 0x211c44e81d10dc2 0x23342ed83fd102a 0x13d400589e51412) (w 0x275c076801313e2 0x1aa450144df993e 0x137c2a9856513f6 0x2c4f2801313e2)) (q (w 0x3522005c0ed1412 0xf9c6bc85af06d6 0x2d1c41d8cd70dc2 0x22144478b0315d2) (w 0x4e2c584fb110e 0xa5c18182391c95 0xc1a076c31d079a 0x3aa449384bb0152)))))) (q (q (q (q (q (w 0x25c11c86fd0aba 0xa5c7118a7519b6 0xdfc18e8adb078a 0x1b72054c0ed1c3e) (w 0x273a076c9e9175a 0x27dc4df89831d3a 0x25b483789f4878b 0x12ee4e089af13a2)) (q (w 0xb3a1e2c3c51359 0x271c4b989d71eca 0xcd44d344df9406 0x14ae487896512fa) (w 0x273229ac389059d 0x3a44b3455da23e 0x3dcc7b58527176e 0x26a448f89ca8b73))) (q (q (w 0x27422e5c9df12ce 0x275a328c9851d96 0x30bc4e547478e8e 0x19ac5fb47a397f2) (w 0x211e6998536904b 0x23b64bc8d611351 0x23fe4e78bc90db9 0x25ca487c4f51399)) (q (w 0x13ec48f4a1d8016 0x1d1e0058746923f 0x15fc759815d09dd 0x10bc2a8853c82bb) (w 0x10561a3841489df 0x221a29ec64f1f59 0x4dc3c8457fa062 0x274a537c9ed137a)))) (q (q (q (w 0x25bc4f08a09168a 0x440854a83930e 0x4600881088217 0x1ea064c0c900f5) (w 0x41403d40cb8196 0x1ee067807a820b 0x171a067c5e3090d 0x17ec59441098676)) (q (w 0x128e2ed84a2890f 0x29122dcc51f0b71 0x62c07d45c7817a 0x3b621480ec81f7) (w 0x366207bc01d01ed 0x2d41f7830710ea 0x1cdc2838f19015e 0x20543b3879b1076))) (q (q (w 0x13d401f889d1142 0x29162ed83ac90eb 0x27ec2c584fb17c9 0x3bf436a8a030a8a) (w 0x8b44f64b45943a 0x3c7425c4bad93c2 0xb6438e87190e92 0xb5c05c82fa8973)) (q (w 0x2f461cf83cc85f7 0x2f4457c817f0701 0xb24383839f15b6 0xd42e187a48703) (w 0x369c62e86270866 0x170e2a78afd008e 0x271c3d2c6711389 0x271c5578e969883))))) (q (q (q (q (w 0x21146108afa98b3 0x33e4670886d06be 0x310462c8991155e 0x30864e38225056a) (w 0x1a8c68d82890e89 0xf4a620c4d317f2 0x1bfc6c34c598362 0x16bc2c589bf18bb)) (q (w 0x26f42e68963033e 0x228441d8815185a 0x2c0c36189c90c52 0x258a63cc9bb113a) (w 0x104c64485cd0b92 0x134c3d8866f0c2a 0x16a43148c79138e 0x228441d87ff06e6))) (q (q (w 0x227458186c31392 0x1ec64dd89911466 0x2702581ca871389 0x26f45818c7d9dfa) (w 0x227c5ab89bb192a 0x271c51a889d108a 0x1c040eb4b039386 0xb946f08b7483af)) (q (w 0x25ec40a8b0318d6 0x271c51a8bc7113a 0x26fc77d89bc9607 0x26ec1f6817d185a) (w 0x2c0c4c88c6b1476 0x211440a8b49155e 0x29ec4e089b91386 0x29ec44e8b2a94f7)))) (q (q (q (w 0x1bfc3694a7b938e 0x29ee8448a7a9607 0x13d44e18f8b172d 0x3bca5bac9bd1376) (w 0x3bfc7bc4c898ac2 0x153c3168963137e 0x26e436a86d30ace 0x26fc0cf8b5a992b)) (q (w 0x2d6e2b3854f12c6 0x2d6c57e87a5201d 0x227c4508b571076 0x1bfc4e38aaf1ef2) (w 0x26e464489c1192a 0x2caa3d2cb751386 0x2a62102c58b040a 0x8144e38c898c5a))) (q (q (w 0x32564df8963137a 0x153c64a85611381 0x2dd43d28c9f0ace 0x1c0598a3c8f4b) (w 0x1e42187b71bde 0x14a454a80e709b1 0x107427d87fd103e 0x235401480068167)) (q (w 0x2712003c5db1086 0x207c014cae91762 0x2b7c4df4a3d82fa 0x1c0c6ea89bb147a) (w 0x18e46c389be947b 0x1c0c4bd84430482 0x28f44e3805912c6 0x327a120c9c30f4a))))))) (q (q (q (q (q (q (w 0x9044dd8a3d8ab6 0x30844bd42418f4a 0x2dd612089b91386 0x20762c5881d02f9) (w 0xa6406f8b5d1139 0x100c28c4b5d94e2 0x47c09080df015e 0x16242d788370ece)) (q (w 0x20744df854516ba 0x258c1a3819f007e 0x9044dc897b1386 0x2dd43d28dd51376) (w 0x1e945ba86ff1aaa 0x2712120c7a518fa 0x26fc27d858b10ce 0x3bf44e086d50a8a))) (q (q (w 0x42244e38de11376 0x2dd663b8c6896bb 0x29ec4b18c219656 0x271c5ae87031372) (w 0x3bf44dd89c12112 0x270c3d282411bc2 0x1e960c78dfe8483 0x2ca07dc55301f5)) (q (w 0x61c08540b39e2e 0xc7253dc31d0642 0x31f636a8b5d8dda 0x26e464ac3471875) (w 0xfac246858505fa 0x271c63e81f10c22 0x26ec6f1897b007e 0x1e6c48189631162)))) (q (q (q (w 0x434c55786dd113a 0x123612085130dae 0x123403d821916b9 0x123612086d50a32) (w 0x31b2308c21914f5 0x2d7618e8321030e 0x162c4e2864f1d7d 0x155c2a289c1137e)) (q (w 0x26ec86989c7091a 0x2862246c2411162 0x3cea246c48d0abe 0x35946408069078e) (w 0x264758804b04f2 0x22c42e6855f1aaa 0xfb479e8c52878f 0x90486989c7091a))) (q (q (w 0xad4557872a891b 0x271c4b187031372 0x3bf44e089bb21a6 0x26e2395c2411162) (w 0x26fc1208aef123e 0x1cac4bd8de30a8a 0x27044b1848d134a 0x2caa395c2411dfa)) (q (w 0x1ef440f8a1995d2 0x26fc4e090d3138e 0x12344d286d50a8a 0x258c77e872b0482) (w 0x29042418a5e8e57 0xee451483750d02 0x11fa1c7c4a7071e 0x123439585cd1c02))))) (q (q (q (q (w 0x2f1c4dc448d8482 0x1644c889c712f6 0x123412085cd1906 0x2b1c79e8d16894f) (w 0x1a061208aef091a 0x27143298b9f1f69 0x1a044e390a312f6 0x1b92340c48d1322)) (q (w 0x3db44e28653048e 0x258c34089b9067a 0x25ec2468991094e 0x1ec463c8aae848f) (w 0x9044e08ba71bc2 0x123412389911372 0x155c55a448d8d02 0x9041238629091a))) (q (q (w 0x12362ab8a88848f 0x2a62253d0d30481 0x13d45ca46818c42 0x2e8c32689c48e57) (w 0x129c4e38247137a 0x21fa123c9bb1e7a 0x189c0eb47b1817e 0x26e24b1c241048e)) (q (w 0x270455d86d716b6 0x1b74450883b12c6 0x91c31384a7155e 0x1c4457c42418482) (w 0xbb436f42478362 0x2ba43d982ed95f6 0x287a4b1c5db1086 0x2bac1bd497b8a9a)))) (q (q (q (w 0x7040f2437b8d86 0x114405f80409323 0x1cc439c84850a1e 0x7840f181db1b1a) (w 0xff435c8a5b1772 0x121624b840a88a3 0x3c7c24bc29d14e9 0x40e0d581028a1f)) (q (w 0x1ae62a0843b0a6d 0x1ab2398c7091751 0x26e638386831a1a 0x1a24dfca750df9) (w 0xf3c1e681af058e 0x25c20d7c7111c3e 0x9d419a89c18ca6 0x107427d884c938b))) (q (q (w 0x288417e846494b7 0x3cb41ea81e910f2 0x434c033837f058e 0x19c1bf80570e1a) (w 0x27e452d89e280af 0xa1c3298545140e 0x7c406f80571812 0x31141cf831d063e)) (q (w 0x1b4c64e82af0c5a 0xd3486c89230e1a 0x270413a83412136 0xd1c7c189c51a4a) (w 0x280202bc2751382 0x2d2c53c89f90d52 0x281c49186ff03d3 0x1c2c76243d58ca6)))))) (q (q (q (q (w 0x3542af8d551aca 0x278c1ea89ef0d53 0x426c869905d0096 0x27541a4833b21b2) (w 0x9d402b89230ca6 0x2716604830a87ab 0x278a52dce8f1ae9 0x194c4f74a898ca6)) (q (w 0x2ad62148cb8955f 0x35645448b4b188a 0x43643868d55155e 0x248c13a909b0686) (w 0x1c34157805707aa 0x248c84d834321b2 0x23aa563c27507aa 0x2e441034aeba076))) (q (q (w 0x32745758adb024a 0x10a46774125a1a6 0x2bac16c84a695d7 0x494692847f155e) (w 0x434c5a58a89188a 0x15c4918d590e1a 0x1b0a092cac707aa 0x194c4fc457f8afe)) (q (w 0x48c16389c495d7 0x2802091c3cf079a 0x15fc55749c58ca6 0x48c1bf8c090132) (w 0xe7c56d831d09f6 0x31144918aeb0e0e 0xcdc69283d5158e 0x15c13a812521b2)))) (q (q (q (w 0x3e14277863a8aff 0xeec1814b5b9a12 0x73452d810116b6 0xeee1cb8d751d9a) (w 0x7341dd83bf0605 0x15fc6ba83971d9a 0xf5402b89230c96 0x49486c83371a4a)) (q (w 0xf521ddcac704ea 0x436419b8d25073e 0xfaa1dfc275024a 0x26427d8aaf1582) (w 0xdfc70f8c0908f2 0x8647d584370246 0x371c004831f063a 0x248c1ea83bb1996))) (w 0x2b1c1df8d7515d6 0x436419b8d2500ae 0xf543838275024a 0x579246)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089733908562725355524),(2,972895731307683993),(3,38091535010686803119603915083987095323002527596548),(4,13825851550),(5,136905305038960),(6,13134901497741494001718),(7,524941588390090343233710792728),(8,819744752983539863),(9,62641836910519346815936149464989958148),(11,53175285961234361082316596293316878361),(12,968378385771577503),(13,6916541859394161604531291020427304),(17,3984960626420970070057),(18,9445602264932790034583),(19,524947029663407551148345409590),(20,3416122),(21,72544035579927663953559637),(26,594281344819634421196094226568),(27,873798943896756375),(28,905329640121639065),(29,7140002461225744641751078660718657),(30,37222440839321757758368531314641428534),(32,145138219417609),(33,9445602264932722991264),(35,11275534473),(36,13423018121),(37,13423149193),(42,258937625890144720587364463321172351332023497765470212),(43,11275182137),(44,136903493427353),(45,954862638013374616),(46,99135717566478937183559705),(47,1540278907021025305),(48,130869688253935879077486614),(49,810740300024061992),(52,13691617436),(57,14942214005766452543494),(58,136904768684225),(59,136903023509662),(60,208914457518133),(61,959373385405841557),(62,8744797139563191902377),(63,959378883769442473),(65,633897843965299307398567567519),(67,186922681180179),(68,55011733080098928276987969),(73,596757225156414555084433989785),(74,11437274092115052650518),(75,104465886945443),(76,117110136406169),(80,1540282755445907475),(83,1226688005017269344034630605483455217248813060),(84,633897843965195710862101749937),(85,954868686266785944),(86,873787398487720084),(89,38003034556458293749188095386080907710250575003654),(91,5050916743093555158551321071919256),(96,1531270608053510173),(97,10182836931263069331474),(98,10182981046451145187346),(99,5679758057313661730065217503830024),(100,873797844385079445),(101,959373384130699413),(102,873797844385112213),(103,1630362445917511759),(104,1008928926440472727),(108,5050889509017264529007674656194712),(109,14610325754071686414408),(110,15385399768385652932681),(118,963886875738292244),(119,194069507227668),(120,1153054008711438496),(121,10256777031044749778962),(122,10256777044239291965461),(123,470966415910875081435819283948757886042118),(124,75263897371723026096529561),(125,5050874653434450910525082240876697),(129,9445746381770938777759),(130,968380584794800279),(132,508942496181952553),(133,963859941059395735),(134,188022998622278),(135,66527366266918),(141,11437233557519181594646),(149,102766516987534226762645557),(150,1067474072463122637),(151,4169450585156202455081),(155,1080980466251391060),(158,2285845),(165,103366957998188231062380569),(168,594281344819616400200514977928),(169,6247507095281864018591558796746802),(170,15384967376637305864196),(171,15975150601404246343700),(172,7583998025),(173,8855392017468908798008),(174,5192891137763731926216213077229725),(176,5192893613643810496970165000257688),(179,633897842784590575497114878112),(186,104582487729658851066347541),(189,14056927926662658973737),(190,1540287703919812681),(194,873803341943267476),(197,1121523315238166681),(208,3925396679996650583680819887709332857296191492),(209,12617996332616766644249),(210,31133308234820811101790263),(211,136904701305001),(214,113262516953262),(215,8892344065607301841077),(217,633893310382795284248077254808),(218,1008894837821505688),(219,8265114239652265730206),(220,1008911880453062808),(222,9150395774470810173460),(227,15680241428790008881193),(229,130869835760325128897200163),(231,788225053687054499),(235,136904768757961),(242,10773132750418941878306),(244,77380439622993998554767433),(246,633898146196650610670970405016),(247,77681712126477933485564054),(254,1878127493954101303),(257,10846928735012546469922),(258,508960090045980697),(259,12953510054),(260,12027664488512367419461),(262,118210789105823),(263,17115291237433247915540746219387142148),(266,100617059328150),(269,1040454123898986671),(270,819750800968704162),(271,1035923583082487970),(272,1035927981128999074),(273,15532667449810442690601),(278,62128984334409),(279,2194800032385321308686015562851482927395126465505192361988),(287,508967238280945737),(288,2039866),(291,8892344059559786389657),(292,8560113508450185797768),(293,8560329692228892418217),(300,19647332235249081842532390),(301,103366241132713),(305,2292184664363626267430609353752580),(307,59380540809289),(308,25692219556204164505796614),(309,12953509927),(310,1085498367583641769),(312,15680214383551335211049),(313,72544109330914749023830152),(314,11275182120),(315,633898146676441610717519790248),(319,574473698879455158262861996185),(322,1914091971288031279),(323,69521056871586679282237592),(326,6369414459848786694579663816376346),(327,1657386790648553513),(330,128452426897000134244384806),(332,3113152),(333,127558852419759),(334,1085497266528592047),(337,1044962120968954014),(343,140754200436967),(347,11215908654132681343016),(348,810737553594581141),(349,277322145214811609954594832390),(351,9445818460806795616425),(357,42540184515161372647941853069813596328),(358,1080961229026328744),(359,3578961118364252438553),(369,14315182367881767813124),(374,114861087454136391231250483),(378,32439351549988),(381,11363577186163292930067),(382,136904298897601),(383,614088083216772623535688581270),(384,1153058409979510953),(391,1022646675111050293410137563159),(395,1544788004810915872),(425,7343088963674035350850342215983163),(429,6490940583621243767063377816780832),(439,118210252169375),(445,8120606749),(446,2210970833029067331860461986643972),(448,72846045642421775199707288),(450,77380144794892226870501528),(455,146465975674800982053255730972155570113872660036598985259218944004),(459,118209782268057),(460,28134843239763565523267149969287666836177953013764),(461,32342566073304170633773097),(470,31133455840301347552960550),(478,860291443482411160),(480,67707815851229712936542356),(481,77682044239927754783793288),(482,69521130699095920522174550),(483,1121523315103932569),(484,59380205264946),(485,616563660768709048951132143766),(497,3652793136153727483908),(499,12618009843415447429151),(500,41376886855392946000521438505370574997),(505,1121528813467541697),(506,7971157823259966379557825250639876),(508,1531270608053706825),(512,11953868503918762827842),(513,75264118741675603815604374),(516,8117540287063193460908),(517,112163609419970),(518,5192853996842433368176954202054808),(519,9445818460808339390639),(520,106393737231308272828137558),(522,34155954870281758744846361),(524,12101455969506814402628),(529,12027664488512367419458),(530,12027736546106405347394),(531,12027736550504854511682),(532,14363033683),(542,963883583378350274),(543,1035941177416278210),(544,136905372786913),(547,1531270606912659481),(552,3969995483858265604722155265909893866039853060),(553,13208985781440458194982),(554,32439351549993),(555,93700016026269977133449303),(556,67405510465223026581635223),(558,72539607947021556789100604),(560,75264155603631956639121576),(562,7822234731155253559447),(563,84631485346600647332667400),(564,64079746917626586810482839),(573,64080079026581604775796888),(574,15975132599651529965590),(575,75263491484806059574755481),(578,121509458256066),(579,58830784856124),(580,127558852468902),(581,3187019),(582,1121528813870391509),(583,552186547411564999231512174728),(586,633898146455076187030410559663),(587,8892393616750088421569),(588,59379332644884),(593,13578415989046484197455),(594,1387144423049437220),(595,16712081466),(598,12617949205),(601,1008911879848673313),(602,42539961376466268848423338602996957336),(604,28683162828666156985474082927229408600369316020228),(605,554661822215569208821630615634),(607,123160135041197),(608,127558852796623),(614,15385449348664692195387),(618,12396644407632502292552),(619,12396716465226540220488),(620,446469076539516715548335977590522587971590),(621,1589824000614653977),(623,72543814183013966576222264),(624,616561847342982539574571638920),(627,69823288358016634351583384),(630,1531270608053313561),(631,8191322756459869184150),(632,1080987069898670284),(633,819750800968704165),(635,13221372002),(636,186922681409555),(638,38457021964585719994547550442771019561886493491204),(639,1715925339601297461),(645,8892402623947866644649),(647,72846488508412876058796185),(648,1121527164602728617),(656,8560329704325131124887),(661,864791195288797241),(666,3578961116714783662105),(670,4169459615445604065321),(686,72543371461156198620692564),(693,1044962122109862046),(694,1013428677709832349),(695,33249445018061266141806642),(704,15034196180),(705,7181082669),(712,12618036870511105581135),(731,11437247068867953737750),(732,846820507485345317393741307986),(733,8892344059559652229273),(735,100617059377302),(736,8855392028464025059368),(737,9187559539625948684440),(739,25692699225603722379993096),(740,1585320400517603353),(741,554657590975200557618915065928),(742,1121523315103834265),(744,202867143884836),(748,1071983719337189542),(757,1716003412846182485),(758,11363685296194319745077),(763,13135117707362817556548),(764,23891640325),(767,9187451444438664585364),(776,1040449173949014168),(777,89463204168880436111786009),(782,886437914210967282435471761506),(795,5030631862445380626379100524970136),(798,2793753),(808,554655172237806841359883829301),(810,195720251088973),(814,1085498367181250750),(815,3948026617971532554265),(816,4169459609948851281973),(817,1657386792661819437),(820,1966317),(821,3121521),(822,1941661),(832,136905372786881),(852,75264524561026480023478408),(853,136904701567177),(856,3800398610091699773481),(858,132506655056073),(860,8523409194030192042191),(863,237501088940082),(867,93393688966275664114425881),(869,206716306726967),(876,1153058409375522969),(877,3210026235240391106585),(883,131956830863396),(890,127008560046263),(893,529902417262090702789010079800),(905,74962256325242260932788414),(906,14351864145614343290884),(907,3984938119419493122068),(908,14499438098204019703812),(909,1769969080590188548),(910,14647012050793696116740),(911,14794586003383372529668),(912,14794631044877875544068),(913,15089787958356128956422),(914,4169459615447818666026),(915,8781690633209645703337),(916,202866405654608),(917,23958560836),(918,3547457),(919,270246767524986916),(920,1013416031312806048),(921,1540278906820091926),(922,3252489),(923,22817710100),(924,14315015698961427202052),(925,1541621601013594069809542570573828),(926,14610163604140780027908),(927,15495535255487798001684),(928,14942204997467551956996),(929,1071984270166646959),(930,14351918195407746891782),(931,75264487717090023871774832),(932,14610172612439680614406),(933,193134968324319696343904960528),(934,126940679326662691903455254),(935,8892199942722308874400),(936,529892744674816034008373837889),(938,123709890928812),(940,3350805),(941,30830375736082308503060484),(942,12101528036446701166600),(943,3252503),(944,188186834760201105790816354310),(947,3449113),(949,3514649),(950,113262516822174),(951,3186971),(953,233103042428978),(954,231453774987314),(955,235302065684530),(956,3514711),(957,3514715),(958,486424497843789850),(959,14462675240287337824262),(960,107605171330660042675683368),(961,132506654679206),(962,72543814219048263032700980),(963,3383643),(965,4169459615445604016169),(966,3252517),(967,8781695141206379839646),(968,72543371461148498146787387),(969,3252519),(970,529902417262090702789009915986),(973,3449129),(974,3481897),(975,2793769),(976,3547433),(977,911184322289079305327239503913),(978,9187446923242824073249),(981,3416379),(982,3416411),(984,46733606690841),(985,229254751731762),(987,3416373),(988,3449141),(989,93700237387198861648117847),(990,1540284404713578521),(991,3547445),(992,3579060199205322022937),(994,3449143),(996,12282282047),(997,3547447),(999,3383611),(1000,10201358360),(1001,31133308234820810900430901),(1002,1085498367583838409),(1003,8191322753160931885214),(1004,508942495980625961),(1005,7379517346744113971254),(1006,132507192058014),(1007,990910679573176521),(1010,1459212463790161989),(1012,3984938119419493163028),(1013,8560329705424709935299),(1015,3252549),(1016,1049465720126554295),(1017,2679109),(1019,3252551),(1023,3449161),(1024,3481929),(1025,3514697),(1026,3984938108422833217577),(1029,4371425195095786384574237888934135576293146630),(1031,7822239241349198676025),(1033,18776927656597554358921924727409786884),(1034,3449173),(1036,3210116310531473555481),(1037,1630365194897940554),(1038,463924093772177440),(1040,231453506592790),(1042,14056927950304709255216),(1044,569483248557709473859642834972),(1045,13826007231),(1047,616563962963256941016599928984),(1048,229255087153202),(1053,3514721),(1054,59379936804938),(1057,3416421),(1058,3449189),(1059,972895730301165742),(1060,382838407678042137),(1062,31133455808773400576704534),(1064,3449191),(1065,33249260510085932840009801),(1068,12214247475),(1069,3416427),(1071,3481963),(1073,1121528812662235329),(1075,34156102471267492534304841),(1076,1634868794525319216),(1079,3023201),(1080,6896229737112766133370399467028484),(1082,4248538341869512517845831315296923135709937668),(1083,227055728476210),(1084,1008905833139126424),(1085,7822284277347552591928),(1086,1035928530884771999),(1087,46733606690836),(1088,2089303612203088261587729672962052),(1089,5050896939075351826470987952758933),(1092,1540282755446136857),(1093,127247928980600508943941652),(1097,819738698890780713),(1098,72544035543942852970348596),(1100,66527701729336),(1101,96717644530287597978984473),(1106,96718234826097957422948393),(1107,1387144423317872681),(1108,871582331471126761792016154676),(1109,4665479123829508071504488727765017),(1110,1004420927155716150),(1111,69823657405488098287272086),(1112,136904701550793),(1114,122609976590510),(1116,1540282755446251587),(1118,2809964),(1120,529896371968909834189607182400),(1121,767592345487634866357978972216),(1123,1080990366486618164),(1125,441399498229973042),(1126,1531355828123992149),(1128,1535780805556051993),(1130,195719647043657),(1132,77380144799411771899814089),(1134,1878054926186668067),(1136,1787974684080390148),(1138,15906611389),(1139,17613853160288775911932482322849480708),(1140,999917878961954975),(1141,99517077930132),(1142,7464421965171852275563080012275766),(1144,1387141124581662761),(1146,1121517267924459716),(1148,3984766966688788135956),(1150,508939197244416041),(1151,7896071214055475937344),(1153,118761551593629),(1155,8265114239653071323292),(1157,1008925078082650308),(1159,116561118126144),(1161,1035951067181736032),(1163,569519823581780690123967758488),(1165,130305819582628),(1167,436896996973273113),(1169,1966189),(1171,131405465313438),(1173,8892235963821471350937),(1175,8560099994902725992584),(1177,8560194570494699405465),(1179,1044962119962255526),(1181,23690911829),(1183,31133308234820810162233369),(1185,104465886994601),(1187,29319919496391667548069913),(1189,4169446102448839639090),(1191,999917878961758361),(1193,13134982605967375114304),(1195,4381532852685363513194407154344072),(1197,4169428084752600719433),(1201,15385093523612199698485),(1213,1013428126947401881),(1224,10773132754267501035557),(1244,8892393620598915981505),(1247,1153052361591603374),(1248,10201440280),(1250,15033278560),(1289,1116998272918429749),(1290,1116998272919437369),(1291,13208377722364716572713),(1292,3416177),(1293,99517145047188),(1294,136905304703000),(1295,972895730301067417),(1296,1035928530884771990),(1297,29621708139352918277414950),(1298,3121509),(1299,2793580),(1300,14462598659850004201478),(1301,1582191371073917402547305542893572),(1302,2089281327771555914135819929124868),(1303,1008922878186094661),(1304,1040455223880638665),(1305,208914457567285),(1306,208914793111605),(1307,195724143591522),(1308,3383607),(1309,195720318345284),(1310,136903493492929),(1311,1612350796187099174),(1312,14499483139698522718212),(1313,1715933586945400905),(1314,3800452665383399792678),(1315,93695551328666912121307177),(1316,93694961032856553415655449),(1317,3481957),(1318,486442641530626098),(1319,1531327239546380370),(1320,3481959),(1321,2941239),(1322,272379151208766884959312298022),(1323,3615953696699328118806),(1324,77380144857966264442167465),(1326,255045269358165289485008666632),(1327,195720318378052),(1328,34156102471260894323499061),(1329,819754098429468729),(1330,199018987479114),(1331,122608902586519),(1332,1630365194897940522),(1333,131407143297182),(1334,2711877),(1335,8855473099855998812244),(1336,1121518367436087446),(1337,1121517267924459668),(1338,15101321390),(1339,1121523315238051993),(1340,140754200305817),(1341,963870936712634520),(1342,195720318345252),(1343,1603335349118509092),(1344,3383655),(1345,6004187523420365618274496959791140),(1346,7379562404181669642273),(1347,13577312603838907949129),(1348,13422665800),(1349,1121528813870391511),(1350,65289890285396626838331528),(1351,1040449725718405270),(1352,11806353092076055748633),(1353,103371717906723775365963858),(1354,188023401275471),(1355,12064521930267762491398),(1356,136905372795073),(1357,108211478892380371997573199),(1358,19932323896),(1359,2695465),(1360,188572821504050),(1361,1387139475112869893),(1362,11584834534455804051485),(1363,242662544862056434120058617881),(1364,84628386334138555909193736),(1365,13208364209366475857993),(1366,3088753),(1367,14227972180),(1368,58488323967010290121948762367489785860),(1369,66526158405705),(1370,64685353210269411322535977),(1371,4169446078257838858281),(1372,3800335559696916586537),(1373,16712007873),(1374,3416405),(1375,180875367694404),(1377,131953475821620),(1378,2924885),(1380,3514709),(1381,27918278712),(1382,34156213124706487797030953),(1383,127558852329583),(1384,1085473625686220960),(1385,123709488275606),(1386,127005875314838),(1387,33249260510082084213694514),(1388,1153058408234557609),(1389,12953510038),(1390,22817710085),(1391,140754200223957),(1392,136904768676053),(1393,3416124),(1394,15386196902770717016099),(1395,8120664120),(1396,3416445),(1397,14362189910),(1398,140754200354985),(1399,136904701386921),(1400,990910679573176515),(1401,9445818439364641153184),(1402,25501900859),(1403,186922815889413),(1404,9445818439365110866080),(1405,195720653889572),(1406,136903694819497),(1407,28253823032),(1408,529896371895068790510588706875),(1409,16712081640),(1410,529896371968783694915120382008),(1411,59380205240370),(1412,569498360277979076865531650072),(1413,2629941),(1414,1153058409979633880),(1415,2793532),(1416,2891897),(1417,69521056912118526172102738),(1418,116558433771544),(1419,1071984270166646953),(1420,196819494158374),(1421,12544686789014216941650),(1422,196819964190790),(1423,3121493),(1424,60452932272515490540585010),(1425,23891599365),(1426,6936790977129120153673),(1427,508963388580864050),(1428,126451018399804),(1429,3113073),(1430,591804859909002772684238684311),(1431,1927594522087743541),(1432,3984960623122166751273),(1433,12581188418359020494873),(1434,23892639749),(1435,190222021877786),(1436,1414164371814653978),(1437,106389641527148871533731865),(1438,208914793062453),(1439,208914793111611),(1440,13208364209366475923529),(1441,13208377722364716834889),(1442,633900564601782195094920060983),(1443,3383639),(1444,3449175),(1445,140754200223897),(1446,1860043277530087462),(1447,1603418372179566597),(1448,136904768675993),(1449,3113149),(1450,508966138031038537),(1451,3481969),(1452,892933),(1454,963877534923276440),(1455,2695289),(1456,3022969),(1457,968374536541331609),(1458,3407993),(1459,12215287859),(1460,968387732828266646),(1461,2170403532500891916573695763595268),(1462,5030413951748947594406009198043191),(1463,20871340085),(1464,486442641329184823),(1465,1040449724912951449),(1466,14056927944255784624153),(1467,27985322091),(1468,132506722296006),(1469,486445390444011593),(1470,77380144799411770624581785),(1471,1531340433619353706),(1472,864791196094103609),(1473,84627500836372126210662420),(1474,1896067126008627270),(1475,881516075521195958084150403125),(1476,8781690628809988432035),(1477,1121515617716535382),(1478,72846340961485183151268008),(1479,8560329682332281020552),(1481,7017978670444667330772469918253060),(1483,486445390309769289),(1484,1572985),(1485,508967238213836873),(1486,6490787066965084969836955658838069),(1487,2924652),(1488,7248633924),(1489,59380205264969),(1490,864790095777169465),(1491,25501900853),(1493,66526158192660),(1494,8486457146986143203426),(1495,8560329681232299581576),(1496,3113067),(1497,486436594216566804),(1498,3416171),(1499,12618036868861838114889),(1501,3615944689498932527129),(1502,1531271707766464537),(1503,28253528132),(1504,1603343596931948585),(1505,810733705035440277),(1506,8855247886883912065080),(1507,62126769479721),(1508,209462804258884),(1509,25501851701),(1510,96717644530285399425548319),(1511,767586904509744824182049849366),(1512,1153027620096893104),(1513,12617964804669589348377),(1514,208919357325419),(1515,188022998622230),(1516,77380144848943669944123561),(1517,1071984270166909123),(1518,1585329197751713865),(1519,8302034751047790502041),(1520,1603343596932210761),(1521,12148047933),(1522,29622150960302523693850649),(1523,208919356866597),(1524,25502244924),(1525,12148047893),(1526,195728505659460),(1527,13208332681418425950249),(1528,11437373174605591011353),(1529,1477228511432826888),(1530,508965588677959753),(1531,13577312604388260913200),(1532,13577312605488510935113),(1533,900779304806744100),(1534,1008923976489754678),(1535,12147204117),(1536,1121518367436087367),(1537,229255758225467),(1538,209464213651492),(1539,486442641329111076),(1541,1878059873988993079),(1542,209463877877798),(1543,1044962120432017571),(1544,1071983718196240547),(1545,8121049124),(1546,25502294123),(1547,3440748),(1548,7248560164),(1549,999917878962151625),(1550,186922815889428),(1551,14056711752231344865312),(1552,508960089106292761),(1553,136904768659609),(1554,193520556761168),(1555,1585329197751656521),(1556,186922815889476),(1557,186922815889481),(1558,22817710153),(1559,13577312605488510672937),(1560,12617996332616565317657),(1561,62129789788230),(1562,12147204133),(1563,1585320401457127449),(1564,29319919505398866802827289),(1565,89464679908407982143356936),(1566,508965587469877316),(1567,554662427453287319175238459528),(1568,64641175501582771589385400407965171718),(1569,463922444504834121),(1570,1884259),(1571,1544788553761251383),(1572,2810167),(1573,11584848046354197815322),(1574,1612349146650828835),(1575,544982289659371545),(1576,1896074272498475063),(1577,7584104516),(1578,33249260510079333622497321),(1579,13208364209366475661353),(1580,9445746381771072995481),(1581,136904768676041),(1582,1121528813937418453),(1583,864779649745617045),(1584,991345),(1585,27985879147),(1586,1603340847884443689),(1587,968391031162069145),(1588,12987016787980630630425),(1589,136902687924377),(1590,963877533245440151),(1591,122609976328359),(1592,1612350796187099206),(1593,819742003801809045),(1594,23891632164),(1595,3121505),(1597,53332622671904),(1599,968391031027605652),(1601,1121528813870293145),(1602,1333164457022914577),(1603,34155733495842075348115481),(1604,136905372541121),(1605,1612349146651091017),(1606,3416172),(1607,1540287703718486089),(1608,1121528814340202694),(1609,67103352950425747769720981),(1610,89464679908399735604715528),(1611,1585320401457094685),(1612,1040453574143418569),(1613,27984879669),(1614,136905372664001),(1615,16711876801),(1616,3022956),(1617,62129789829200),(1618,1585320401456848921),(1619,62128111894601),(1620,13577312604387119996969),(1621,954862637811957911),(1622,15532581896262875619353),(1623,4169428084752130941001),(1624,871611341558262916286356455456),(1625,3615985224646304251954),(1629,1153058409979502793),(1630,32644613074284487991795737),(1631,12986944728737325310021),(1632,140754200436905),(1633,11437274092115052650534),(1634,11437445232199628939305),(1635,12885770301),(1636,927845989125308569),(1638,6490896017779829669019916712968252),(1639,136905372795096),(1640,436896998315655241),(1642,106398090135930782821769248),(1643,230903952162845),(1645,127006345191593),(1647,13355951675504417628234),(1648,508967238280642608),(1652,136903627710633),(1653,62129789435952),(1656,529902416966951796008255373382),(1659,1153058407294771353),(1662,594275904210571155963705688158),(1663,121508921319589),(1664,77379775864512703039332510),(1665,7969898756287098986644),(1666,11437373172956055117849),(1667,72846340934452039373889689),(1668,9445818463007429746864),(1669,8523364136590689722526),(1671,7969898756287098986646),(1672,96717644530288698296016921),(1673,111230030877639140317077528),(1674,633897843965326329546490314912),(1675,7584104484),(1676,486447589332951090),(1677,1657386792527847503),(1679,1071983718196175011),(1680,1008928922883293336),(1681,1117015317564211320),(1682,12214706230),(1683,117110941851805),(1684,25300918332),(1685,896341132478258300384304611370),(1686,58830784995401),(1687,11806208973589243682864),(1690,11437260581316170539046),(1691,819754099503210553),(1693,188022797295638),(1694,1008923978503020628),(1695,963869282814124084),(1696,126458199302230),(1697,126458065084500),(1698,186922681647181),(1701,562164749229097570219685693761369778733060),(1702,140754200109209),(1703,193520556818449),(1705,1477290636524396551),(1706,140754200207513),(1707,1541626555795991928347776360955908),(1708,1121528811856863385),(1709,11363487116369768685587),(1710,103915929772194),(1714,9187437914944326279304),(1716,207264452165712),(1718,1080973868846030929),(1719,1683633133582570257418299537145860),(1720,96718234970215894344867865),(1722,118210252169369),(1723,96718234826099057001693225),(1727,999917878961954969),(1728,999917329071923353),(1729,693275741144456008227447054358),(1732,6653437517734143567478510691098649),(1733,208914457567291),(1735,231452902572100),(1736,15680673777104894566441),(1737,1603340845535633449),(1738,1657386792662081613),(1739,12101424440460393652249),(1741,21542830140),(1742,96717644530287048760139807),(1743,1540282755446382614),(1744,1042465502581831632909718568964),(1745,1153058409308299417),(1746,208914793013293),(1747,1153058409308414153),(1749,1153058400918749208),(1750,878300893853974677),(1751,59377990410281),(1752,16643981411),(1753,1333096278779002897),(1754,12752183319),(1756,60480320667690),(1758,103366241099939),(1759,1085498367583903945),(1760,1477227411921223688),(1761,6641512467009475346465),(1763,127006345191599),(1765,77380144857966264442282183),(1766,12629004730224578821920678820347691012),(1767,15503646895),(1768,1153058399441846279),(1769,1121515618521759768),(1770,136905372639433),(1771,1540282755445858323),(1772,62129319673892),(1773,235851754487840),(1775,864791194214801465),(1776,136903493492905),(1777,136904701575337),(1778,12101501009351378804744),(1780,3984789487985929682992),(1781,96717644530288698228932633),(1782,1477298332434505745),(1783,195719982325801),(1784,104465886994595),(1785,1333096279584350215),(1786,1071983718196240559),(1787,1558297153620107293),(1789,231454110531634),(1790,2892123),(1791,9187446923243293974664),(1792,136904701452441),(1793,14462634706242028232770),(1794,1121527164602867913),(1795,1540282755446382662),(1796,1544844630934953991),(1797,2292152470062705267505270049783812),(1798,209463475421264),(1799,436900846270636085),(1800,1657386792662163504),(1801,270246767524986900),(1802,20871389243),(1803,990910129817329860),(1804,9445854494003337429145),(1805,1585320401457127453),(1806,22817710148),(1807,112163139592373),(1808,2892097),(1810,1932132757338308688),(1811,436900844861300768),(1812,1612349146650714147),(1813,968381133946601622),(1814,96717644530288697490612249),(1815,11584834534455803854867),(1816,6166585413865649138680627038830600),(1817,10920972421984172711944),(1818,2891884),(1820,208914793062445),(1821,1039986902383313778744964022276),(1823,25501851677),(1824,1260132314509230239214534713111473900394430468),(1825,1013427025690697876),(1826,1116998264529788969),(1827,123709488029849),(1828,1153027620230922301),(1829,1080961229026295973),(1830,1878059875398467634),(1831,188022327492615),(1832,1333096279584350225),(1833,132507191533726),(1834,202317723713553),(1835,15680241429891399819337),(1836,71939609662749816162336918),(1837,7220817625690774972714188800131078),(1839,1896077572711030825),(1840,77379554490089514330497177),(1841,1008910231185637528),(1843,1080967826297438376),(1844,136904298913985),(1845,131952670515240),(1846,1715933587817988176),(1847,190221820534810),(1848,72846082657525256110481568),(1849,180333329285137),(1850,8523364145386782736542),(1852,616566079247609626062098907298),(1853,594269254011695542200028332086),(1854,8539075202030088999754796919472132),(1855,1085494518689046718),(1856,11437233557518980341782),(1857,8818584116956870533279),(1858,1541591888941272553707278082113540),(1859,136903627645081),(1860,1121518367436087494),(1861,486442641329258546),(1863,113262651236535),(1864,15532644931812305838116),(1865,11806208971939439157273),(1866,108864806084683),(1869,132506654793897),(1871,170980635459634),(1872,231453775028274),(1873,209464213651524),(1874,968380035039019167),(1876,131957436235935),(1877,186922681409561),(1878,242661033077579106528583368726),(1879,118209782268063),(1880,117110606307481),(1883,209463542431794),(1885,1724175665335251888982071854546948),(1887,508966138031095881),(1888,3984933613069945708569),(1891,855784545655709849),(1892,62129588052009),(1896,1040449723704852642),(1900,64987621995568111633637529),(1901,1585320400517308441),(1902,229253879316530),(1905,544994932499611701),(1906,999917328266420377),(1907,999917329072120009),(1908,1711504213950234744),(1909,34156102471260893316792361),(1910,14351828114618972332050),(1911,62128917241929),(1912,486422848576331802),(1913,16711950552),(1914,1040449725718405294),(1915,127006546518185),(1916,860287595661549730),(1917,968391031027835033),(1918,16711950549),(1920,8523395679932774727833),(1922,990910129817165977),(1923,8377598313280522735265044985069572),(1924,119988322832710093093519364),(1930,9445602261084432310432),(1931,1612347497383321641),(1933,13245257700263278166058),(1934,118477608298068373619736582),(1935,72846082666532455566549145),(1936,10920765254751643549704),(1937,13758865588),(1938,136905372786886),(1939,111230030877652337678532662),(1940,8855473093253559672903),(1944,1612349146919657510),(1946,108207347321663501030531124),(1948,1004422027338637506),(1949,13758890173),(1950,811066),(1951,549710667369892238125945831575),(1952,67103352950426298599358622),(1954,113812339941558),(1955,8855473106453605548084),(1956,108207716328610267183710272),(1957,918840439003709588),(1960,9150269673678358126647),(1961,34156102471260893585268777),(1962,25503334580),(1963,7933005284634569138334),(1964,7969961822627082551445),(1966,7822284278442500808763),(1967,106663500767381),(1968,1878054926186668087),(1969,1116992771199557683),(1970,8855301946572114747451),(1971,13208904707843220570150),(1972,846820508001989285834708910162),(1974,12886376509),(1975,6937178365188342412731275467743314),(1976,103371053468119765910962231),(1977,846820508001854151458145681490),(1980,25503334592),(1981,25502941364),(1982,8486367065097252626491),(1983,11364230282884576247910),(1984,111225344855154132972478505),(1985,12885794880),(1986,9445818463006825767088),(1987,846815672224833769138912215104),(1989,892986),(1990,1932106369059242057),(1991,93700237423233158239027272),(1992,1080962877890953328),(1994,1612347497383510054),(1995,7822239234750920949799),(1996,8265096218101628436561),(1997,7600927857562304757913),(1998,72846082666531905810735257),(1999,68010268698602297355673789),(2000,1153054010657857726),(2001,9445818463005819134128),(2002,23018872885),(2003,810731503931039785),(2004,1414164371814653994),(2005,873798943896707223),(2006,4169459615995359879209),(2007,111230030850617539734372458),(2010,195720250826793),(2011,196819494387719),(2012,10920724719606218121224),(2014,9445746381770938777753),(2015,12080463933),(2016,23623114769),(2017,123157382692915),(2018,968380585264734377),(2020,954852741670437013),(2021,186926976655445),(2022,1855530880937140249),(2023,1860040527677186101),(2024,196825936879654),(2026,106115154436265),(2028,8486367063999016386617),(2029,851275448671584392),(2030,186922681393172),(2031,7220805245081456353340006162628614),(2033,968380583385440407),(2034,9445818460807668277424),(2036,93095110286464620551430197),(2037,1477298338944311313),(2038,1477307135977652241),(2039,767597786244073872459924201513),(2040,767586904140746849981877960760),(2041,1153052361390301359),(2042,132506050896047),(2045,27986362560),(2047,8855301945472603103291),(2048,126455917600820),(2049,102766516906484831129059382),(2050,8855473100950074122326),(2052,93700237387198862721892411),(2053,767595366990482119991082410043),(2056,508963387104264239),(2057,1117005970239119480),(2058,13245027988091489796118),(2059,9150395774467387613225),(2060,878301993499820183),(2061,878306942912757911),(2062,23892107371),(2063,881482829028062342407458586731),(2065,11843273601821239074857),(2067,900819985864548403),(2068,463917496366866482),(2069,873797844787806359),(2071,27649736764),(2072,1878100556993175634),(2073,1121523865665151129),(2074,1715930288813129778),(2075,810731500172943415),(2076,1400679964164538406),(2078,767587509710569431545368182843),(2079,229263610101810),(2080,864790091078975538),(2081,1612347497383387183),(2082,970579147049783329211019296774),(2083,1585320401457127455),(2084,1585320400987365407),(2085,72544109330919696826130568),(2086,1441187618913452049),(2087,53881573171253),(2088,190221216464922),(2089,127558852468911),(2091,1603343596663513133),(2092,199567937781810),(2093,463922444504686642),(2094,136905372541081),(2095,140754200109225),(2097,486436594216509465),(2098,12654858281820885524505),(2099,1715924790650871833),(2100,1715933586945458249),(2101,14314907603774008893458),(2102,242665567619439934396298649652),(2103,28412966863743518599733273),(2105,4543636114612141709374519868088375),(2108,13577312605488510672943),(2109,1585320401456832537),(2110,1896069324696117301),(2111,33615797800454844015770201985496790704713453584388),(2113,29319919505400516070268953),(2114,119988322814695694584037380),(2115,115153763279410692893253657),(2116,16712081577),(2119,810740296265965623),(2120,594278926082335268976580083777),(2122,13135162767551300698208),(2123,7822284278447064383545),(2125,12080488500),(2126,1121528812796190873),(2127,93700237531319549295919200),(2129,136905372475561),(2131,32039412254162035220398108),(2132,35737819324436),(2133,13355938164705535516714),(2134,77379554490087314904637600),(2136,127558852665510),(2137,1603391425755127844),(2139,594271671346753880898440675381),(2140,594275904210652220758072426608),(2141,1121523865665396945),(2142,6490965352095059700885056257687612),(2143,14056927950303568338985),(2145,72543814282098657950105712),(2147,31133049917344037327937561),(2148,231454781792292),(2150,1035926877925572660),(2151,58034637956452913020076085),(2152,594281345077780734242972835976),(2153,16712081639),(2154,96717644530288698296041501),(2156,16643981421),(2158,126455917625405),(2160,8892375578158967365768),(2161,13208724541320620466246),(2162,1040442578087477443),(2163,1585320401457225797),(2164,15385080012813586194474),(2166,12544794894100998127636),(2167,886437612163975315366561538132),(2168,8855446078258770772049),(2170,255044968012293737145289891892),(2171,59152816240729125887877446376544665606),(2172,9445800431014116835504),(2173,1008911881861857343),(2174,1117009269243183173),(2176,100062672199743),(2177,58829577011277),(2179,13577312605488443564077),(2180,486447589467267122),(2182,7416352313939464470549),(2183,16107118650),(2184,132506654679203),(2185,1711494314318413883),(2188,264945465569193279068242853913),(2190,72543814273095851909677140),(2192,9445602264932790034585),(2193,495226794768035540381689454651),(2194,11437233557518980227103),(2195,96717644530287048156061721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475980 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48e3298667214d 0x15aa092c10115a9 0x3fe29d853701fe 0x1f7400482c10d5d) (w 0x1f745ed81048777 0xf561d18e7e877f 0x13a411c823b0d6d 0x6bc18e8cab03da)) (q (w 0xb2a0d7c39f15b6 0x15c57342399532 0x15fe84e892288f3 0x27044248c5d155d) (w 0x1ade491862f0afe 0xa9c692910104b1 0x1e0c357826d03e2 0x15cc62286410d06))) (q (q (w 0x192c27d858b0eea 0x225c3c3889d1246 0xcf44e042598dc2 0x2baa2bfc57f0d6e) (w 0xda4169857f04b2 0x96649186ff0c5e 0x248c12c90a31f05 0x15fe3298a0684b3)) (q (w 0x96402b845504e9 0x11563838fa284b3 0x248a320c4f51565 0x9b449146b78d12) (w 0x22ba3c1c9230d06 0x186418d876d0b46 0x188c219820d0fba 0xefa106c923063e)))) (q (q (q (w 0x10cc607820d020e 0x2de2106c9230c46 0x248a1dfc9230c46 0x1c1435648af8d06) (w 0x13ac311864b115e 0x9641204a5b9246 0x13ec7d285229567 0x2b1e86989229583)) (q (w 0x1b344428b470219 0x296c4e28ac721b2 0x834575878300ae 0x2a241df84131512) (w 0xefe34287d4841b 0xa9c0c7870707a5 0x1e743b58235023e 0xfc364888d111e))) (q (q (w 0x15c0f8831b21b2 0x9b430f862104ea 0x40408289c117b6 0x8344918adb01be) (w 0x2702366c8af1822 0x1e0e06f81011b06 0x186631282130c31 0x1e0c29f8df51159)) (q (w 0xc34362888f0ed6 0x186402b8275041a 0x1b347c18923115e 0x1e0c64890d88f07) (w 0x1b823c1c923115e 0x187c0f88235075e 0x3e0c01f80df023e 0x2ba44bd89c10d9a))))) (q (q (q (q (w 0x1dac446879d110e 0x2a2c86c86c5111e 0x8343c189c500ae 0x248c457861904ea) (w 0xebc2cd853e875f 0x187a1d7c783138a 0x37d463746198636 0xebc30c853f0c3e)) (q (w 0xe940d643af915e 0xebe1d7843b035b 0x18664438ae90531 0x1b3637f86f50df9) (w 0x86e186821b1159 0x9b444e805715fd 0x436410d8e7f0532 0x22bc49183af0d9a))) (q (q (w 0xebe5cc90d88437 0x248c37e8e7f0dfe 0x36d429346cd915e 0x15c3648885168e) (w 0x13ec457892304da 0x2bac86c86cd0b12 0x9b411c421b8436 0x1abc25e90bb0536)) (q (w 0x188437f8f250d5a 0x248c32586cd0436 0x86e457820d0886 0x188437f8dcb1e49) (w 0xe941d38009075e 0xe7c3258923115e 0x35a4362421b8436 0x17b214dc9c50473)))) (q (q (q (w 0x2d9c44387b30f6e 0xd7c70f86c92136 0x13a457583d109f6 0x131414d865d0b8a) (w 0x1c1c73f829d0b12 0x189402b821b0c96 0xe8449182c10d0e 0x15d41f088e68537)) (q (w 0x70c07581790aee 0xd7469a831306da 0x1eac3d68a3906ae 0x1c416c8887110a) (w 0x349433286c50286 0x199c46d8f8b070e 0x429c1b68aa480e3 0x19941d18009093e))) (q (q (w 0x34d40fb8667070e 0x3e2c16c865300e2 0x221c3d5821b1a4a 0xa6c36288851472) (w 0x248c312827500ae 0x1c444df4071870e 0x248c34280710536 0x22245ac801281d7)) (q (w 0x168c7c58aeb0027 0xeac10d8d251cfe 0x3f040388885168e 0x2a24362888f1076) (w 0x248c31280570c46 0x39fa075c0eb138a 0x248c07581c38b12 0x70c49140eb80e2)))))) (q (q (q (q (q (w 0x353c009435d80e2 0x16947c589c515d6 0x1a0c3838e7f137e 0x3494075800906ba) (w 0x22145a383ab0436 0xa6c362888f1076 0x189402b86231512 0xeea009c0711246)) (q (w 0x248c32587071372 0x131411c40718026 0x2964356858900ae 0x248c325870707aa) (w 0xf52009c0710026 0x4c4e280eb8b42 0x248c34180711246 0x3e0c30c86ca8027))) (q (q (w 0x4e10d8d250026 0x248c00990d321b1 0x1c60f48a068027 0x26fc18e81ab1ca5) (w 0xb241cf8fd50e62 0x8e6271845483d3 0x1a2c275863b0d5d 0x1d54730429b853a)) (q (w 0xebe3208a8886bb 0xebc27585630a1d 0xa6a1ddc9230c96 0x29d416083a115f2) (w 0x1c4436080130c96 0x11e214dc1b11246 0xe8c0818af906be 0xb1c0d88ff50012)))) (q (q (q (w 0x156478f84e306ba 0x2abc49187110536 0x4c2bf429b8776 0xeee2758bd886bb) (w 0x1cda1eac75511b1 0x248c1ea8aaf017a 0x1c4416483ba87c3 0x245a981028a1f)) (q (w 0x3fd4388857f8472 0x8d4045837c8b8b 0x6bc69281fb05b2 0xf8462787b32136) (w 0xf5455786e109ea 0x1e742e282a7058e 0x221c4468abd15d2 0x143c13a80570d8a))) (q (q (w 0x31145ac86650c96 0x1c441d5835d0026 0x6be14d89c11246 0x240838b4115d5) (w 0x1bf435b83250cde 0x7c40fd8d25073e 0x9d402b803f046a 0x4c62282a70592)) (q (w 0x1e744918ff50e22 0x2a24361888d14a2 0xd740d7829b1382 0x1b0c4438ae90afe) (w 0x248c388864b1fea 0x166c6478aea835f 0x22145a3858906ba 0xa6e0d78a890d86))))) (q (q (q (q (w 0x6bc14d84eb092d 0x3bb20d7c9230c96 0x5b4051873906a2 0x16bc7e087b30aea) (w 0x1eb427d8527192e 0xc962d188b48537 0x20ec370826f0535 0x22144478ae9168e)) (q (w 0x2bac361826f910e 0x1994325829d064a 0x248c0098c4516b2 0xa6e2c481af138a) (w 0x20d45748e490dc1 0x147c2d385ad0306 0x38941e8437d8b12 0x11e4362835f111e))) (q (q (w 0x1a2c357863100ae 0xdf457583250582 0xa6c26284b71056 0x248c383864b0b12) (w 0x9d2160c1af138a 0x34940bf8c570e9e 0x7c42098ea50a7e 0x1bf433786030c02)) (q (w 0x4c622882b0012 0x248c7fa870706ba 0x2abc27a903086fb 0xd7c84d837d1dce) (w 0x2ba452886e11796 0x3e2c6228887111a 0xb0636180130582 0x1b0c137c58b04dd)))) (q (q (q (w 0x2d6433282c115d6 0x6bc4e28013188a 0x180425885ac8583 0x4c622841b098e) (w 0x1ab21e8c9c506ba 0xdf456886890c76 0x16b40c784c50536 0x2944360864b0b5e)) (q (w 0x1c1c447883b111a 0x2ba4370835f1246 0x1b0c1378aeb110e 0x31140d789c50582) (w 0xa6e3328b590026 0x349419c82011a69 0x1a2437e8387073e 0x3e2c71f837d214e))) (q (q (w 0xd7c14d85890b1e 0x1c1c13786e115d6 0x31145ac86651246 0x28e44438ae90026) (w 0x194c1e88667110a 0x2234528888f1076 0x2a241ae89c50d86 0x426a0d7c1af0582)) (q (w 0x3e2c1af83691d62 0x27041d78aaf0dc2 0x1b0c4438ae9035e 0x194c03841af8582) (w 0x1646ac8aaf1512 0x4364491870d0026 0x1e7c39b4071835e 0x7e40e880af0466))))))) (q (q (q (q (q (q (w 0xd7c0918303060a 0xfc43a86e11c7e 0x24ec13a80571f82 0x426c65d90891512) (w 0x163c2c5825915d6 0xd745ac86650b1a 0x1c3425380711382 0x2abc49181af21b2)) (q (w 0xd7c5928fbe80e3 0x141c40a889d0dc2 0xfcc3298a8907fa 0x2abc27a8071138a) (w 0x6bc86c8013188a 0x3bf486c40719246 0x151464f4259835e 0x27142c58aeb04df))) (q (q (w 0x6bc86c807104b2 0x2bac6218a8880e3 0xd744918e6907e6 0x6bc86c8aaf00e2) (w 0x131c02e847684b3 0x15cc2d6848b04ea 0x200441a8e3b1982 0x205c55e88150f0e)) (q (w 0xff46168dab1022 0xd745ac86651886 0x13d403889230e1a 0x27140d790d9155e) (w 0x194c4a8866704b2 0x96631686d280bb 0x6bc86c8c891245 0xa6c02e8a888537)))) (q (q (q (w 0xa6e2a28c9c80bb 0x2bac0388c8f06b9 0x6bc86c805d0536 0x1c346aa40719246) (w 0x7ec1038d248583 0x18bc303827503e2 0x2bac20e8013188a 0x436402e835d0536)) (q (w 0x294455d8923035e 0x6bc86c80711046 0x1c44318a8880e3 0x1740d790d91246) (w 0x1c655989c480bb 0x3e0a0d7c6ff1245 0x215c3d0805d0c26 0xd7420e8c450c0e))) (q (q (w 0x17da1bec01304ea 0x27046aa8aaf07fa 0x213c42181af06fa 0xd7420e8c450c0e) (w 0x2aba0d7c01305ca 0x4c13a8c45156a 0xebe37f8d5486fb 0xdf628f892306fa)) (q (w 0x131433786ff0d65 0x8dc2278b41054e 0x1c3cc87fd109e 0x192c32981e112a2) (w 0x4c6228b591246 0x3e0c1b9835d083a 0xdf44e0803f00ba 0x15c0d7803103ea))))) (q (q (q (q (w 0x3302003c35d04ea 0x1c400389230e16 0x1c6621835c800f 0x165c09181f914b9) (w 0x7442e380710b2a 0xfc5578429050e 0x270413a80570aae 0x1c2c53c8cc10daa)) (q (w 0x4c62286651246 0x107428f805d1f06 0x1c6003909b06ba 0x2abc35480f90095) (w 0x207c0cf90311382 0x271427d810d103a 0x248c003909b00e2 0x1747c18013188a))) (q (q (w 0x1e1ae841d0886 0x29445f7908904e9 0x3114491810d1046 0x34941ae841d0026) (w 0x42244914013800e 0x431c53c89c080e3 0x2714385807104ea 0x1747c189230026)) (q (w 0x1e0038d2506ba 0x248c009c6ff0da9 0x15c43a829880e3 0x3f042c6908904ea) (w 0x1ec484d893b0b5e 0x2abc4e089c5033e 0x248c2a285530a96 0x1747c1835d16b2)))) (q (q (q (w 0x1e038800715d6 0x4a02bcc1f0dc1 0xa4430040718a8a 0x1745cc40f98c0e) (w 0x48e00390d9021b 0x4ca0d7c59d11d1 0x11ac1f280c91f56 0x92427585631a0e)) (q (w 0x3b9400440c9808a 0x149a099c3251dce 0x7e627d859701ce 0x1bfc09182591511) (w 0x48e08690d91246 0x25fc4e58daf1329 0x9d60cf881c846f 0xa464d489b1134e))) (q (q (w 0xa461488efd135d 0x375414880711359 0xa461d7896121a6 0x2ce01f884f0165) (w 0x1c340be8adf1359 0x37544d48c8d103e 0x1c3415789b1135e 0xa4609182911dfa)) (q (w 0x1bf408586a70049 0x2b6c18e8917043e 0x18843868385073e 0x32748518545004b) (w 0xa441d782fd1532 0x20f43218b068217 0x18a458b42af89f6 0x1e0038b9686fb)))))) (q (q (q (q (q (w 0x292c5f0844113f5 0x27741fe8e1d102e 0x27e42ab89e90ac2 0x7ec51143d18a96) (w 0xf4400389f687c3 0x10a42b089dd13d2 0x30b21e8c54b0aae 0x23ec4d580b3157a)) (q (w 0xf964d489611262 0x162437e866f1e61 0x1dcc3bc8a510b72 0xf940fd82d90eee) (w 0x178c2fd82410852 0x18bc56b897e87cb 0x162437e866f0da6 0x17ec3bb87790b72))) (q (q (w 0xb64844897887e7 0x10a41f283f30482 0x11ec14343e58bc6 0x3f32235c97707e7) (w 0x26044ae846b1f9e 0x152c2ab84292112 0x11ae12083d10aca 0x178c7e788411f69)) (q (w 0x11ee0918b7a88f3 0x11e41f98997132a 0x11ac11282410852 0x155c2b2856107ca) (w 0x178c2d487010a96 0x21c21f2c5fb07a2 0x393437282df0cb2 0x3db40598abd15d2)))) (q (q (q (w 0x24b44cb895f132a 0x25ba235c8f71176 0x103a24bc9ed1032 0x26fc37e86210b7a) (w 0x261a253c7010d06 0x125c1a089d3016e 0x27b417282d31092 0xd7452640b792de)) (q (w 0x27b42b089e1188a 0x2f2437244978aae 0x125a1aec35d07fa 0xfcc4d84497894e) (w 0x2674844849705b2 0x155c2a583e5016e 0x9041e885610aca 0x11ec4f740b7894e))) (q (q (w 0x129c05b8a0713c6 0x2de1e885610aae 0x21c41b586590dc9 0x2af45748e4d05be) (w 0x38745628a5e87cb 0x28341f9c3fd0ca6 0x2dc4f8849793ca 0x207a05bc5570ac2)) (q (w 0x16241af852715c6 0xa847af86fd060a 0x73443e821f18da 0xc7c06f8cab0476) (w 0x1594380831d0da6 0x17ec2a585570852 0x38e443844a787a2 0x27bc4b8841d15ca))))) (q (q (q (q (w 0x24644a888db13c6 0x294440f8ae9157a 0x409c72644b19046 0x208c52884b11686) (w 0x21c44d544b1903e 0x26a44b08931117e 0x191c16c82df04a2 0x2af42f1864f1c9a)) (q (w 0x52c4d9457f90b6 0x29a0a5c9e312e2 0x7e416c856f06d6 0x24f44ed89671352) (w 0x15fc4278b431192 0x19bc0a585e30c9e 0x393c2dc85890dfa 0x1c042fd84a70962))) (q (q (w 0x155c21485610aca 0x2dc12083d10a96 0x17741fb8e8a814f 0x3a0439187f9084a) (w 0x3a419a85290e66 0x25fc49e8e4f05b2 0x26fa212c9e115da 0x373c18e86d30c1e)) (q (w 0x7e421289a9094f 0x276c4f089670c9e 0x15842b2870113c6 0xf442a585570852) (w 0x109605380b70482 0xc7c655823b08d1 0x27b2234c31d0da6 0xdfc16644b187e6)))) (q (q (q (w 0xb360d583cf07a6 0x448c4d382d91a31 0x1a3400482cd0f22 0x155c2b0866f0d1e) (w 0x2dc32786930482 0x26aa2bfc70115da 0x162461885bd87e6 0xf44234857f0dfa)) (q (w 0x155c2b2854b0852 0x155c05384b10e02 0x22258c7c3084a 0x1bf4347868d059a) (w 0x3dc45f8858913aa 0x12c450389b315da 0x29c05b86930482 0x152c21483d108d2))) (q (q (w 0x1f0c38085570aca 0x25c41f989688963 0x1f0c21284b10aff 0x1b92212c5570aca) (w 0x27b44b7887106d6 0x2732258c8d7129a 0x302c12045c592a6 0x155c2a58429084a)) (q (w 0x26a45f089aa8b8f 0x11a405b85610b8e 0x210c38085570aca 0x30ac4f74469884a) (w 0x2af423485c793c6 0xf442ab8561084a 0x207c55e85c6884b 0x1cdc5ff86e488d3)))))))) (q (q (q (q (q (q (q (w 0xb6427389aa8b8f 0x210c2ee8be10f66 0x171c4ed45ed95da 0x2af42a584290bda) (w 0x15841e884690c9e 0x207c57487010aca 0x155c12080b7084a 0x12c42f488dc8b8f)) (q (w 0x193c2e389e1122a 0x207c55e8ae908d2 0x10a42b08565084a 0x9041e8854b0aae) (w 0x2122053c0a7016e 0x25c44cf89890682 0x1c04253442593de 0x276c424896688d3))) (q (q (w 0x2adc4cb44a7932a 0x2572258c4a707e6 0x171e4bb89811092 0xcd44c744b18962) (w 0x26022f4c89312be 0x12c42f4897f07e6 0x1c042348aed084a 0x9042ab85610aca)) (q (w 0x213a212c0a7016e 0x29844cb43e587ca 0x11a620e847b13de 0x178c3278877205d) (w 0xb4c1b4846913c6 0x257c1f2899488d3 0x3cd445d892d132e 0xf9623488f7133e)))) (q (q (q (w 0x27844f690dd06b9 0x2dc053842507ca 0x10a42b085650482 0x29e1e8854b0aae) (w 0x27ea05bd0ef13dd 0x176c62343e59ede 0xf9650489b507ca 0x152c2ab84291ec1)) (q (w 0x17ca212c81f0482 0x1074645844b0d2a 0x10944d589a907fa 0x208c421880114a2) (w 0x176c2ab8561103e 0x36421800c884b 0x322c08a86950fd1 0x1ff4427844b089a))) (q (q (w 0xff420e8529001a 0x176c4d589a912c2 0x4565a1814a801b 0x2b2420f80871459) (w 0x3a43bb8a570632 0x23244ed89670b2e 0x213c7f68a9b022a 0x29c1c387c30ffa)) (q (w 0x3416c85b90bb6 0x158421483e5084a 0x9042a585570aca 0x109400682d90f66) (w 0x10a412083e50bb6 0x152c2b285610aae 0x31144918e8a801b 0x27b44d883fd05b2))))) (q (q (q (q (w 0x10a42b0800d13c2 0x362a582410aae 0xb64043cc451195 0x27844f689b107fa) (w 0x10208ac2410852 0x107416c839b17a6 0x1d2426c87350b7a 0x3e47f68a9b02f2)) (q (w 0x16e42ed841d0a52 0xcd44bf40419c9e 0xb644e58a492146 0x1044b389a917e2) (w 0x1ff440f884f0296 0x10634984290f86 0x7f20a5cf611351 0x3408a80410852))) (q (q (w 0x158405383870482 0x16a42a585570aca 0x5e461689aa82f3 0x176c0208abd0296) (w 0x15942d4800d022a 0xe1c2ab84290ac2 0x362a58241014e 0x4da020c57f12cd)) (q (w 0x3c2208acc8b08f6 0x2c1c3a4841f04aa 0x165c63886711b72 0x232449e89e32022) (w 0x10a4727811513ca 0x27b208ac367188a 0xd9c08a89e106ba 0x248c40f884f1e92)))) (q (q (q (w 0x210c6c585c4822b 0x3744d0414b95d2 0xb4c0a589f113ca 0x3764918241207e) (w 0x27844f186711a95 0x3fb42f983fd120a 0x225c422881515ee 0x2de05b8d8b113a)) (q (w 0x2dc5048bb713c9 0x207c42781151e92 0x422449180dd0ffa 0x127c1208429188a) (w 0x37631c86d2816f 0x4560918c451745 0xa1c37281d11809 0x278c011846b06ce))) (q (q (w 0x31144f0897f1396 0x407a011c1150246 0x2cc23c846b1086 0x276c4a089091302) (w 0x10401189ed13de 0x16a405b80dd0d26 0x155c21485610aca 0x1c041cf82410a96)) (q (w 0x341d283a70012 0x10a4003400d814e 0x155c4f4856113ba 0x1e2a5800d13ee) (w 0x1f444b8864d001d 0x10a42b0856512ce 0x1bea006c54b0aae 0x25da007c7952232)))))) (q (q (q (q (q (w 0x9c00783350656 0x1c0457690b9001a 0x155c21485610aca 0x1c05383870a96) (w 0x3600390d316ce 0x177440283f3132d 0x1bec10d85c7094e 0x1a341be8ba510f6)) (q (w 0xe7c1d283a70012 0x15942ab854b001a 0x1c12080a70ac2 0x8745679122801b) (w 0x10f46788015092e 0x3e49182410826 0x20400786f70c29 0x10a45828f450546))) (q (q (w 0x39e2007c3870a56 0x58c7e440238dee 0x187c2798303060e 0x15942ab80230dee) (w 0x1c380800d15da 0x35da013c0a70102 0x125c0a585c10fc2 0x248c1208cf106ce)) (q (w 0x187a020c52b160a 0x3d141d4876d0d1e 0x104209800f004e 0xe1c003844115da) (w 0x15942b08429014e 0x3e380854b0aae 0x205444e8af50481 0x1e6464a40278e6e)))) (q (q (q (w 0x27c44c0803f0296 0x90401389db12d2 0xfcc4ea40279246 0x7c401389cb139a) (w 0x11944758321015e 0x155c2b2800f0c22 0x15843808aed0a96 0x3e003800d0882)) (q (w 0xc0c013c1d12165 0x110449186e506be 0x205444e88171496 0x1c2b0800d0e6e) (w 0xd7c0e88bfa8083 0x1040578305060e 0x3422089230ac2 0xcd4553400d800e))) (q (q (w 0x26ac4c085dd05b2 0xe7c00689ef12d2 0x10a42b283d1001e 0x29c1c3854b0aae) (w 0x1c3808aed0482 0x194c58040079de6 0x2822006c9f713f2 0x2fbc4ae400f8d62)) (q (w 0x25fa020c41d17a6 0x29443da804111e2 0x2cbc3b988770ef2 0x2cc2020c5db09f6) (w 0x106020898300ba 0x2752053c4fb154d 0x124428940b78cbe 0x37603487550b9e))))) (q (q (q (q (w 0x345208ac6792089 0x52e2cd8537215a 0x5e66d682b91eb1 0x7f650e8eab1341) (w 0x1d2210dc4950595 0x3102151c5950b2e 0xadc5ee87af0b26 0x1a6435182650512)) (q (w 0x227c4508b571076 0xa2439d42b989a6 0xa2634c86a304ca 0xe7c0d8816718b1) (w 0xc66536847682cf 0x297a1aeca191069 0x34c28a439b87fa 0x1d1482489d281a7))) (q (q (w 0x1f942ad87ed193e 0x13ec5d9883d13da 0x24544a684430b16 0xc1c057830306be) (w 0x226c441896e8753 0x153c64f89d3056a 0xc1c1af83a913ee 0x1c31989870606)) (q (w 0x228c39688a11076 0xd6a1d4c6271656 0x2f34705819d06ee 0x274c19782b51952) (w 0xf464c3891511ae 0x40141f2c20512dd 0x156c2a7856713da 0xea44d883d1193e)))) (q (q (q (w 0x31d446381d103be 0x21145ab872d1f6a 0x314c44e889f1146 0x261c00389131656) (w 0x18cc33886730cea 0xea64918627188a 0x27e44b882d91c81 0x153c2b3824113de)) (q (w 0x236c48c8c9f0ab6 0x402412043d192a2 0x22743e289b307a2 0x281c31989891656) (w 0x220c4fc43d18c4e 0x25c404c89ef1766 0x26244ea82b51136 0x2bc181835f0c66))) (q (q (w 0x159c6554425860e 0x109464f8adb0ab6 0x31940e8899f07a2 0x228c422872d0bea) (w 0x1c4898b2b113a 0x18cc1d48a071312 0xea64918627188a 0x245c18f808501a1)) (q (w 0xe7c381854f0dfa 0x45a068c007193e 0xecc11583871b6a 0xc0c057835f1136) (w 0x1cb463a81d1060e 0x228c4d088450ece 0x36bc0cf8347113a 0x19bc06889d70dba))))))) (q (q (q (q (q (q (w 0x283450e800b1246 0x1c50186331316 0x16c21e8c3a90c4e 0x1fe426287230b1e) (w 0xf64211854f08c6 0x2c641f689fb0826 0x214441d85f30f7a 0x227445088451692)) (q (w 0x110c4eb86dd033e 0x280c50e8955123a 0x10a42c58be4884b 0x327c2ad854f200a) (w 0x26d40fd84250482 0x19ec0038a0307a2 0x262c50480470cfa 0xea40058a1d141a))) (q (q (w 0x189c3198c451246 0x29345a289f08753 0x1c0c12082d91246 0xea44f28a0d0bc6) (w 0x2c26f43d19412 0x26d44eb8331000e 0xf464da83d1143a 0x7c480284fb0759)) (q (w 0x162418f82070a62 0x327c1cf87030dfa 0x1612212c5e30cde 0x240c0e883031e76) (w 0x151421ec0d911ea 0x21144fd83ed18ea 0x22744f8881d1652 0x3de4696819f06ce)))) (q (q (q (w 0xf44120842513ae 0x279450480071406 0xea40058a1d141a 0x109661089d487a3) (w 0x11064f0867113c5 0x19c400384251225 0x244c5ba86dc884b 0x109621289d3000e)) (q (w 0x4046c081ef0195 0x42a4793844b96c6 0x31fc77d80af118e 0x20ec1f68c2713ee) (w 0x227c4508c5316ae 0x244c5d686dd1aaa 0x31144e9896f000e 0x11a62208923084a))) (q (q (w 0x231c854844b1365 0x27e463f8efb015e 0xfb45a48d5502fa 0x8b4629889d026e) (w 0x25c400389130dba 0x1094234867113aa 0x112e62289230882 0x327c15c854513ed)) (q (w 0x244c5d68b2b1a2e 0x11044a68915000e 0x27e2234c3ab188a 0x345c09b82b904de) (w 0x1c489822d1656 0x11a4338891912a2 0x18e4112844b0756 0xf442208923188a))))) (q (q (q (q (w 0x359461f42b98752 0x2fac39b43d18abe 0x3e6463a844b83a2 0x211440a8b571952) (w 0xf4436e889d113e 0x134c85f44698096 0x11e64b3846b9656 0x1cb463a8c351135)) (q (w 0x2cac44e88a3108a 0x11a615a846908f2 0x362423cc58f152d 0x20ec4b28c2717ba) (w 0x227445083d10ffe 0x2e8c59584d3139a 0x272c49c89010bba 0x248c02585fb08d2))) (q (q (w 0x20ec634895c88d3 0x2cac4c088a107a2 0x25fc4be85dd045a 0x31a234c04b08d2) (w 0x29043ab8a290326 0x31d474981df0e42 0x228c42287670e5a 0x2ec41fd83fd113a)) (q (w 0xd1c15a85dd18a6 0x252417280c7807e 0x18a44c2891111a6 0xf445178c5288f7) (w 0x27442ee847b12da 0x19cc33a846913be 0xae41d486290096 0x162c53889fa88f7)))) (q (q (q (w 0x47c2d780df0b12 0x227445087671076 0x17745d186dd13e2 0x280c1a3819f007e) (w 0x28744f2898b13ae 0x12564128c148923 0x264a11bc2b5046e 0x42a211bc2371d92)) (q (w 0x62c63f88ed015e 0x31a4613895d1306 0x26041f68b571076 0x8b4629889f1142) (w 0x25f44bb86dd0bba 0x266a11bc23712fe 0x125e4c289d1178e 0xea4248847b046e))) (q (q (w 0x11ee15c89230c52 0x26244ea846b1401 0xea423d8a0d13c6 0x1c15c89230c52) (w 0x13ec13789fa88d7 0x280c2c787870aea 0x11ee1208143000e 0x1b940ef836d0e81)) (q (w 0x210444b8c7511aa 0x19fc432807308f6 0x255446f891d0482 0x1b92039cba313e2) (w 0x2ba43d6885b06a6 0x11cc257844f0ffa 0x1bf21a9c4c70b1a 0xe7c56d861108b2)))))) (q (q (q (q (q (w 0x13ec5f289b508f7 0x327c2a289fb0b16 0x280c08882410e06 0x1f3c4204491800e) (w 0x12444d08fb51f52 0xd4c03982530526 0x17ec5018ba313e2 0xfc3378241000e)) (q (w 0xf6423c842680e7 0x354c6138bdd1f82 0x1ffc41d844f1b2e 0x134c60a889d1142) (w 0x440114353807e 0x2437e8e590876 0x8c05389f48047 0xe8c4d7833505b2))) (q (q (w 0x1bf41c3839f0742 0x1c08882410e06 0x109e1a08ab68047 0x26bc56d861108b1) (w 0x1c28f84fb17ca 0x23aa22cc5890222 0x347c27a8717015e 0xc9429789eb145e)) (q (w 0x327c22c89f50a8a 0xd4c01184271336 0x90400386290bf6 0x109e381847a8047) (w 0x1cc33986750045 0x27a2011c66f0c52 0x327a039c9691696 0x20ec61380731ba6)))) (q (q (q (w 0x1c0c5958ba31142 0x28bc395909480e7 0x1cc4b6805913d6 0x248c1d48023143a) (w 0x8e23580070572 0xfdc2c58d571cdd 0x2d2c4ed89dd07fe 0x2324482870300b2)) (q (w 0x1ce00389df127a 0x1cdc05a80bd1cb5 0x109c3de89a888b3 0x11644ed854513ba) (w 0x77c64f807312ce 0x2f0463a899503aa 0x211440a8b490f0e 0x2cac629889d112e))) (q (q (w 0x24144f2893d13be 0xae431483a90046 0x19bc2358241000e 0x3b6c14440238bba) (w 0x20ec02c83fb12ba 0x260468b8c5316ae 0x8b4269889f1142 0x25fc4c285dd1656)) (q (w 0x8c45b89291316 0x248c31483a9000e 0x8e23583ab0572 0x309c4f7854513f1) (w 0x228440a883b185a 0x327c50086dd113a 0x8c50689e3000e 0x8e49183a908d6))))) (q (q (q (q (w 0x27e2030c0e700c1 0x1ce3388137195e 0x263c3de8c491491 0x41943de413792be) (w 0x11044f2422d936a 0x275433889d28573 0x8b44fd43a993ae 0x137a116ca1d1406)) (q (w 0x109e4da89d70662 0x275a220c5e3160d 0x17ac7bc4459986e 0x2aec570854f13e2) (w 0x271a235c0230dae 0x1eb42b9863f1b16 0x13ec2d7883515d2 0x67c23589fb0b16))) (q (q (w 0x283450e8abb13ae 0x11ae0038a030046 0xae223cc7271931 0x8c36b854f06a6) (w 0x19cc33a80071226 0x11ee2358671130e 0x11ac67484250571 0x11ac338896f0c9e)) (q (w 0x11ac338896f08f6 0x22847c682b8884b 0x27dc36e85670b16 0x244c0118b510dae) (w 0x11ac503864f000e 0x2ba46c589c28573 0x27dc2c585af106a 0xae44b78425033e)))) (q (q (q (w 0x1c4898a070c9e 0x11aa15cc3a908d6 0x8c55d442586ba 0x27e4674898888f7) (w 0x1cb434b858b1136 0x1b8445185b50b5e 0x31a44f184b3198e 0x1094489847b0752)) (q (w 0x11ac3388971000e 0x1cc2b389e28753 0xea46118b510dae 0x19c401180071226) (w 0x2aec15c407388d6 0x30ea039c02300e6 0x146215cc44f153e 0x3e6476043a9890a))) (q (q (w 0x1572212c969139a 0x289c73a82110e6e 0x1bb4491831f031a 0x2b405780cd0372) (w 0x185c570805b0156 0x2f6c79c85530a96 0x19bc30a85331c0a 0x33603980230da6)) (q (w 0x42545bf8b870849 0x248c3c28b9f144e 0x381457080cd08d6 0x8c33785530a96) (w 0x33601186d700e6 0x278c5008c6912e1 0x2aec066418d93aa 0x7c415c40cd8046))))))))) (q (q (q (q (q (q (q (q (w 0xd1c30a86170826 0x1cc011866f007e 0x20d20dcc46b09a6 0x260c2c585b316ee) (w 0x3340cf81b91312 0x134c337807306fa 0x248c11b41b988d6 0x19cc33a807308d2)) (q (w 0x846235847b13aa 0x309c32781c71071 0x6e44b8895d12d6 0x33423584d30422) (w 0x8c0398c2306fa 0x2cfc12041b98cde 0x25245e380c6838f 0x26144b6891111a6))) (q (q (w 0x28044e886750ce6 0x308c1be846b0372 0x11ec337802300e6 0xdd40b98b6a818f) (w 0x15d42b98e2d1d26 0x2ba43d6872d0dc6 0x193c2d78835107e 0xad41a3858b09f6)) (q (w 0x27744bf8675033e 0x2414464893d12ce 0x31c4ef89e31396 0x8c3378c2306fa) (w 0x11ec066807308d6 0x386c04e8e5a818f 0x1e1c41d8c1d0aea 0x225c4508845102a)))) (q (q (q (w 0x25fc2c58c15113a 0x241449e89db13ba 0x193c24a417393c6 0x290c60a41b9856a) (w 0x6e60dc89830423 0x5cc0dc8ca713dd 0x273c10889ca82e7 0x30f20b9c17313aa)) (q (w 0x28040dcc9eb145e 0xdf4214846b02e6 0x1cc066847b018e 0x2cec4e740c78cde) (w 0x25aa0b9c9dd12d6 0x32a463489830b9a 0x227c4508b571076 0x273c269864f182a))) (q (q (w 0x8464fc89dd13ea 0x1cc066842909f6 0x115a11bc47b08d6 0x22843e2883b184e) (w 0x2ec450042b9913a 0x8dc23d85cb0572 0x222212c0c708d6 0xae4212858b182a)) (q (w 0x11ec06382370b96 0x136c61342b988d6 0xae44e889a712ca 0x11ec23580c70b96) (w 0x3bbc23542b9846e 0x2d243ad8522884b 0x20f444e82dd05b6 0xabe2c586dd055e))))) (q (q (q (q (w 0x278c46489a90c9e 0x1cc06385fb084a 0x6e2063c23708d6 0xae40638a011846) (w 0x31e2358023046e 0x8440dccca713d1 0x33411b80c713ba 0x31e23d846b00e6)) (q (w 0xc7a0dcc1b913b9 0x1e3c2168219006e 0x8c30a86170e86 0xde03980c70cde) (w 0x1bcc44f8d910985 0x22c4369829902a2 0xe9c00484311246 0x38040238037074a))) (q (q (w 0x31c03980230cde 0x258201bc46b0756 0x1cb422b8d711a5e 0xd9c44e88a30f8a) (w 0xad41d582411ef2 0x25848338c1482a3 0xaba108c9b317fa 0x22461c864f1166)) (q (w 0xa66209852c846f 0xeac295815108d5 0x38040634037806e 0x16ba01bc03700e6) (w 0x38044ae819f06ba 0x11ac01b89850b16 0xaba01bc0c700e6 0x9020a8c4fb118a)))) (q (q (q (w 0xa6423042af85b2 0x30942d784c50226 0x2d2441d83ed183a 0x22844b288ff102a) (w 0x38042c589cd113a 0x22c42148abb0dba 0x1cc06680c7006e 0x2aec4e841138046)) (q (w 0x8c01b89230226 0x22743e28456806f 0x2bbc6358a01182a 0x92e1258cda8227) (w 0x1cc23580230226 0x8da089c037018e 0x17ec63582110b16 0x22c4214824b0886))) (q (q (w 0x27540a889a68423 0x44c22185fb1246 0x31c01b824b15de 0x11ac108802300e6) (w 0x31c01b8113019a 0xe3a01bc02300e6 0x16d420886970b1e 0x211441d872d017a)) (q (w 0x227445088a301da 0xcc46f089e90dba 0x25142fd896b033e 0x27e4327890d119e) (w 0x1cc63589cf13ea 0x33401b846b018e 0x260c09782408227 0x27e432789cf0226)))))) (q (q (q (q (q (w 0x44e066803708d6 0x1cb4182835f1ae1 0x1b7407688a3015e 0x1d444b589831162) (w 0x44c4d68e010496 0x8c3278abb139e 0x27e4063807308d6 0x1c01b80cd13ea)) (q (w 0x39c0718a2a806f 0x67c1a3811e80e7 0x39e31c8ae0818f 0x2272076c05b08c9) (w 0x1b1c4534113a192 0x44c595412f86c2 0x54674784e68227 0x8460cc837700ad))) (q (q (w 0x355c38d846f1451 0x146211bc5df028a 0x371c66440cb8196 0x1c741ed81748533) (w 0x5d6390873d0ee2 0x206c324867504ad 0x1cf43d4871d07b6 0x21da12bc5dd0e82)) (q (w 0xd762f082b985be 0x10021bbc58f208d 0x2ab4351438f8fe6 0x16b2212c6c30803) (w 0x3162216c4cb0b1a 0x24c449282c9073e 0xd0c19683451252 0x115e3128a588863)))) (q (q (q (w 0xa32212c65b0849 0x2ba459e428d8f4e 0x25e4195895c88d3 0x40e2235c2e50bd2) (w 0x3e6a237ca4703f6 0xe7c7fa86fd0d12 0x396418d8ed088f7 0x12161d283a71712)) (q (w 0x28aa248c59b0cba 0x253a24ac92111c6 0x3c453a44b18a9a 0x136e08280ac89b3) (w 0xf0606a83c11d61 0x11dc09d858f0aed 0xadc3d7848b0e8a 0x17d2144c2650512))) (q (q (w 0xade420889717ce 0x139e03487550fbd 0x16ba279cc9b16c9 0x12bc21145239962) (w 0x7d671481f51632 0x109604780910849 0x25641a18a9d1ca1 0xff45af8e72895f)) (q (w 0x1004362452d927a 0x152e69486c28803 0x1bc02690a717c6 0x13c028806b00da) (w 0x244326869e8aaf 0x2ba45ea4561811e 0x13403590a710d6 0x13c037805100da))))) (q (q (q (q (w 0x1a4c01b85608acb 0x1b4026806b214e 0x1586027806f00a2 0x15942b090d312a9) (w 0x41322abc55712b2 0x15861b9833b1b36 0x1d942b2cc9b1269 0x24944a080bf0242)) (q (w 0x22c0469033091a 0x38d47e0448d8c42 0x25243878a788aff 0x24e41a089250afe) (w 0x397c43645858ac2 0x12344aa80370d3e 0x158449c808f0122 0x1ac85386530b0a))) (q (q (w 0x1bc028806d009a 0xdc11f448d809e 0x12342bf89488ac3 0x13403590a70ca6) (w 0x13c037805100da 0x24b42578557125a 0x193c200448d8aae 0x31d2200c08f0122)) (q (w 0x15fe3fe85579086 0x24b449881511271 0x24941a08335068e 0x113c49e88b11c02) (w 0x186c85884130afe 0x429c112808b0122 0x1bc026848d03a2 0x13c028806b00da)))) (q (q (q (w 0x23c045823103e2 0x1e620a8c48d03a2 0x429c0a8844f8aae 0x1bc026848d03a2) (w 0x13c028806b00da 0x19342e8869c82a3 0x5443108955006e 0x12340e8808f0122)) (q (w 0x13403590a70bba 0x13c037805100da 0x429c2278db282a3 0x144036804d00d6) (w 0x7440a8804f00de 0x304c8534151891a 0x5444ac848d03a2 0x1ac036806f009a))) (q (q (w 0x144a0a8c04f00a2 0x1e6c642444f880a 0xcec1b9904d0fc6 0x3faa246c22505ca) (w 0x45c492905d072e 0xc8418380df015e 0x7440f881fb1262 0x22c0468db3046a)) (q (w 0x1440a88829011e 0x1b4027806f009a 0x1e6c3b3892d00d6 0x45e24687e30ffe) (w 0x4134246c3671269 0x35d46f64117822e 0x1ffc39683b5070e 0x1234370889d1146))))))) (q (q (q (q (q (q (w 0x2494498905d127a 0x23408b8347065e 0x1440a88829011e 0x1b4027806f009a) (w 0x2d343fd411780d6 0xed64a28ded083a 0xed46ba829b01d9 0x89418e831f03e2)) (q (w 0x1c34369862d127a 0x1440a888290bb6 0x1b4027806f009a 0x45c49c839f00d6) (w 0x25040918ba2891b 0x24e449e83b50536 0x123449881fb022e 0x1440a888290bb6))) (q (q (w 0x1b4027806f009a 0x45c49c8c8900d6 0x24b42b287fc876b 0x18f439b448d876a) (w 0x24944a080bf1706 0x12347f68b4b0536 0xed44968c89127a 0x24e43868151011a)) (q (w 0x286443540bf822e 0x23c048865b0d46 0x2fe05f811792aa 0x36046ff8183036d) (w 0x2d5c14741838abe 0x2441a486c5111a 0x25420dbc0bf12b2 0xa3e05f89590802)))) (q (q (q (w 0xd3449881671249 0x894384828f066e 0xa3e34980bf12b2 0xed64a48b111f81) (w 0x25640db8939051e 0x2fc25741b7817e 0x24e43e483b6851f 0x7c40fd8931040e)) (q (w 0x23c045808d046a 0x13402881511052 0x1ac036804f00de 0x2244396888d0f3a) (w 0x74404c894082a3 0x25142c482311b3e 0x40423d80df03e2 0x249456d8707040e))) (q (q (w 0xd241a689311272 0xa3c4968151066e 0x2234442879d168e 0x2fc4ac808f0116) (w 0x2bca045c1b712aa 0x1b0a0a8ca750362 0x22e05f89590116 0x2fe0f6815108f5)) (q (w 0x35404c81eb1c85 0x6de296894082a3 0x3240f6c42512a9 0x7b2064c08b1252) (w 0x22c49480c90c62 0x22c4948151036e 0x24e438884308193 0x6de064892d067e))))) (q (q (q (q (w 0x1c241cf8f15137d 0x22345ab8e550cde 0x6c40db89550d86 0x324496833f1272) (w 0x26fa064c08b1252 0x19bc384839f1faa 0x7a20dbc08b1252 0x22c49482318e22)) (q (w 0x25545b086a0851f 0xd2c49c81b7051e 0x23c04880c9124a 0x175424d84548193) (w 0x3c41d18a750012 0x16ec70f84e90e22 0x6c40f682c9048e 0xccc49689251272))) (q (q (w 0x324498832d0672 0x3261da808b1252 0x84c66d862b126d 0x7b6164892a836f) (w 0x6ac08188e50ba9 0x143c16486890012 0x13ac15f8a750a16 0x1c240a542478c62)) (q (w 0xa3e2be8e708297 0x429a199c4e30011 0x1b4037804d176a 0x221c027805100d6) (w 0x45a064c0c90d8a 0x45e064895921a6 0xff427a8abf1ce5 0x2b6449e8adf1282)))) (q (q (q (w 0x256404589290e06 0x6c61643378192 0x13c028808b0122 0x1c4ac401b87fa) (w 0x33a449443398192 0xcfe06489590116 0x250419f801b1279 0xce44a483371272)) (q (w 0x196c6508bf68037 0x33a4317893d12aa 0xce44a4801b15c2 0x25640458929011e) (w 0x207449e401b8192 0x2340038c6b1292 0x3244ac808b1252 0x13402881171052))) (q (q (w 0x1ac036804f00de 0x23e492801b128a 0x1cdc1af84ad1259 0x37844a086e11d56) (w 0x207440a8ae9127a 0x162c2d88837106a 0x23404883391292 0x3244ac808b1252)) (q (w 0x13402881171052 0x1ac036804f00de 0x6e047801b128a 0x1364e890a31405) (w 0x2962027c3251e01 0x34fc4cd40518c62 0x26842358bc480d7 0x1be311840e80db)))))) (q (q (q (q (q (w 0x2132045c2db2109 0xc401780330bb6 0x1c346e8408d89f6 0xd040f0890114fe) (w 0x24144798f211be6 0xc4016862d0c5e 0x196c632408f8bb6 0x23e047891d11e6)) (q (w 0x24840188033021d 0x162c00389108123 0x12f40f7843e8193 0x24746068b2a821f) (w 0x24401880330dfe 0xcde2d18fa0822f 0xa1a19cc39f1ae9 0xc5219fcb4b15be))) (q (q (w 0xc40178335055e 0x2445a588ef0f96 0xc608b808d121a 0x7444848a7f1209) (w 0x1b5419f8adf0a9e 0x17ec479803111f6 0x215c08b808d121a 0x23dc7db884f1086)) (q (w 0x370448440318122 0x2b6448282af95be 0x45c01680330062 0x200c046890d0122) (w 0xaba018cfb710aa 0x24408b802d0066 0x2b64482808d121a 0x24408b808d121a)))) (q (q (q (w 0xabe7db88551006 0x37cc1a086d911dd 0xc415788f3011e 0x213c42b88430f42) (w 0x45c046890d1f6e 0x2412018c5db0122 0x30bc5fb866f1c0a 0xad436e889f16ae)) (q (w 0x1c4888031122a 0x1c0c480408d8cb6 0x33411f408d811a 0x1c488865b0d26) (w 0x23c6748904811f 0x2472046c08d11e6 0x2472046c08d0dfe 0x23436a408fa1a6))) (q (q (w 0x24745f089188123 0x11343fe90d31086 0x2442a2890907fa 0x369c482802d0066) (w 0x2360188915011a 0x23e018808f1229 0x13ec0648e090a49 0xbc01980071222)) (q (w 0x23c221808d121a 0x31c12588f28067 0xbc4888e0111de 0xcc4828627005a) (w 0x75c3b18031122a 0x245401989050c4e 0xbc554408f8062 0xbc5eb402d805a))))) (q (q (q (q (w 0xb470088ee805f 0x23c47d80071222 0xcc4828031122a 0x189c55d402d8ec6) (w 0x24540198905011f 0xb601689010062 0x2d1c046802f1219 0xb60038911005a)) (q (w 0x18ac219855101fd 0xc62cd8a30805f 0x221c574810d0db9 0xb449080338d86) (w 0x2362cc86b8805b 0x246384859b0ba5 0x1c240d884d916f9 0x3c638380f08193))) (q (q (w 0x275207fcef90c3d 0x153c31c410d98ea 0x272208bc6d30daa 0x2e8c4d441d79ec6) (w 0x1d542aa8408855f 0xd2e345865c8693 0xd364e8858b139d 0xed6016801b1725)) (q (w 0x29021dbc01b0e71 0x6c39e44018036 0x109600d8720881f 0x10c600d802d0e89) (w 0x1136016801b0e91 0x1156016801b1451 0x1c72246c02d0e29 0x6c6b744ad805a)))) (q (q (q (w 0xb438c44af805a 0x1366016871e897b 0x2202001c02d0005 0x6c73e44e98036) (w 0xb43bf450b805a 0x6c016822e8a1f 0xb400d8760845f 0x14b601688e08a4b)) (q (w 0x155e016801b1a95 0x98e00d802d04c5 0x1596016801b1aad 0x15fe00d802d1e39) (w 0x1616016801b1015 0x3f7a15dc02d0575 0x9a22c9c01b005a 0x3c1a134c01b005a))) (q (q (w 0x6c40945b3805a 0xb46d045bd805a 0xb400d84fc8b83 0x171600d873a89fb) (w 0x41fa1ccc02d0731 0x1d2a2e5c02d0036 0xb487b45cf8036 0x6c74245d18036)) (q (w 0xb400d8eba8bbf 0xb400d820e8bd3 0x6c0168dcc841f 0x17b60168ab08bd7) (w 0xfd600d802d07e9 0x3da171c01b05c5 0x2daa07bc02d0036 0x12e22fbc01b005a)))))))) (q (q (q (q (q (w 0x15225cc02d0036 0x45202ac02d0036 0x2ca08ac02d0036 0x1ca059c02d0036) (w 0x552039c02d0036 0xa8a0aac02d0036 0x1142151c02d0036 0x8da228c02d0036)) (q (w 0x5d211bc02d0036 0x95a0bac02d0036 0x125212bc01b005a 0x6c14444958036) (w 0xb4045401b805a 0x209c35d847c805b 0x3a419a8bd3109a 0xeda045c41d03f6))) (q (q (w 0x99415d4289891a 0x257a23ec233046a 0x183e4cc89950116 0x1dc21b8c37121a9) (w 0x176c4ff44d989b2 0x18563dd89f68c27 0x14e2187c30f0a51 0x405c4db45299fc6)) (q (w 0x27f230ccd37131a 0x21da30dca050b16 0xe7c37e463b83ae 0x19e483c463d8e0e) (w 0x4042df8d228c7f 0x190609186dc8b7f 0x283c4cf832d1365 0x94c12a80728c87)))) (q (q (q (w 0x194e0cb85bc8c93 0x26c2206c5410819 0x8b2332c96f123e 0x208a116c9a11eca) (w 0x1ca45fc466796ae 0x162c4fd467f89a6 0x2fe461789848d0f 0x1a565f887c716ae)) (q (w 0x27445fc866717ad 0x145a333c0e90d2a 0x19c25f451780f6 0x168e2d18ee6897f) (w 0x277a34ac86f17f1 0x1bcc261469d8b16 0x31b2261c1ad0de2 0x100a34fc07b10fa))) (q (q (w 0x5fc18f43e987d2 0x1a8662f81810807 0x27744ef87c11395 0x19fa353c9a912ce) (w 0x162c4b646a98c9e 0x94c12885f68d5b 0x1ace09f81430d5f 0xd1c06380f50241)) (q (w 0x1a1429040f5833e 0x36fc64c8a8f0c46 0x37dc6fe907a8a43 0x1ae619a8a468d6f) (w 0x1af45408b47061d 0x11343c98202861f 0x7140e482948407 0x21404085a6838b))))) (q (q (q (q (w 0x72618b8bb6810b 0xa5644e8bcb0481 0xc5e47a83e914e5 0xfa632d82b51bd1) (w 0x1b7a35dd0231521 0xa4c28746c1a10e 0x3a4c71683750802 0xa4e1a38c370d82)) (q (w 0x188c341806f04ed 0x1a6c02a87e480df 0x19c466f90ab1b2a 0x9de3af844c80ab) (w 0x25fa1bacb2b13f5 0x4482287c7a317f2 0x3aa459646c18746 0x417c012831d063e))) (q (q (w 0x1ab2363cd4d1576 0x2ba451780b3075e 0x277c4c28be9090e 0x1a4c316862f1402) (w 0x13a21d7c36713ea 0x3d9c39286010516 0xb8416f80231402 0x2bd444e88510eea)) (q (w 0x165c27d836711a6 0xebc50185fb13ea 0xdc675428b869a 0x18a45018985056a) (w 0x184c14543af8c42 0x9041b383af13fe 0x8c7d6428b869a 0x90431989830cb6)))) (q (q (w 0xebe7368d8a8047 0x277426980370cb6 0x9042c586870046 0x3d2011c34d0516) (w 0x9de01f912704ee 0x1cb41e88cc512d6 0x228c4f487670f8a 0x2bac0068267113a)) (w 0x27744c1804b0c82 0x1884316862f13ee 0x163c2c682410046 0x36145834d0b16))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1842008533760098308),(2,972895731307683993),(3,2040033),(4,13825851550),(5,136905305038960),(6,9187528010580199211103),(7,594280736224050376547596935209),(8,819744752983539863),(9,16712081624),(11,53175285961234361082316596293316878361),(12,968378385771577503),(13,18481908567373451606452773218849735121465593993614978814615556),(18,5050916748836395586628973665517720),(19,1603391429580521557),(20,3416122),(21,72544035579927663953559637),(22,1787965339641208836),(23,1040449724912836761),(24,127008694264009),(25,121),(26,594281344819634421196094226568),(27,16712073327),(28,905329640121639065),(29,7140002461225744641751078660718657),(30,37222440839321757758368531314641428534),(32,291314940699138994922424979110547039887410),(33,9445602264932722991264),(35,11275534473),(36,13423018121),(37,13423149193),(38,9187487447940137222208),(39,1040450275608215705),(40,77380144857966262361792681),(42,151404599881235030769198111992803584830093225169706609337411321860),(43,292768064666533920),(44,136903493427353),(45,954862638013374616),(46,1581165),(47,1540278907021025305),(48,1072084486987926497087228993561),(49,810740300024061992),(52,13691617436),(53,1008923976355536948),(54,72542264602460882864046165),(55,77380144826425671807402152),(56,136905372655829),(57,215425143324316055107249823748),(58,136904768684225),(59,136903023509662),(60,208914457518133),(61,959373385405841557),(62,8744797139563191902377),(63,959378883769442473),(65,633897843965299307398567567519),(66,123160269340847),(67,1035874649042878514),(68,55011733080098928276987969),(69,31133049957880832020783129),(70,1040455223410860239),(71,136904701452481),(72,8302025743849005523104),(73,596757225156414555084433989785),(74,11437274092115052650518),(75,104465886945443),(76,117110136406169),(80,1540282755445907475),(83,29621892593281207156228121),(84,633897843965195710862101749937),(85,954868686266785944),(86,873787398487720084),(89,8437759726030460957907546412490777),(91,58031907721236413694795801),(95,77380144799395826497921192),(96,1531270608053510173),(97,10182836931263069331474),(98,10182981046451145187346),(99,84628386334130859327799304),(100,1085491218744877209),(101,7969952814328316182681),(102,136905305546863),(103,1630362445917511759),(104,616566079136794050882308472984),(105,8117540287062857719961),(108,5050889509017264529007674656194712),(109,14610325754071686414408),(110,77379554490087315307069596),(115,75264487744112172801261736),(117,1085494518890373279),(118,7822234731155589103767),(119,194069507227668),(120,132504104591520),(121,10256777031044749778962),(122,46528618602528232640816538807477411848),(123,7017946480376647136149097739886610),(124,1612345298024710191),(125,5050874653434450910525082240876697),(127,71939609554650231502864546),(129,9445746381770938777759),(130,968380584794800279),(132,508942496181952553),(133,1121528812662169654),(134,195725955170340),(135,5213148787962098018177507938082966),(137,7584145444),(138,1765473183786131486),(139,9445854494003337814184),(141,11437233557519181594646),(145,109),(146,1040449723704877209),(149,102766516987534226762645557),(150,1067474072463122637),(151,34155733365229988767670297),(153,968391031363322009),(155,3691844252221506959610827910840370),(158,2285845),(165,72543851184606650215964832),(168,1013427026294808729),(169,6247507095281864018591558796746802),(170,229253878841348),(171,15975150601404246343700),(172,7583998025),(173,8855392017468908798008),(174,5192891137763731926216213077229725),(176,5192893613643810496970165000257688),(179,77380107905907679078711449),(185,7139938079275577347052124758589526),(186,470964421947169611955003906434253631668228),(188,65289927250953363277414549),(189,14056927926662658973737),(190,1540287703919812681),(193,616561847343077120114682962056),(194,873803341943267476),(197,1121523315238166681),(198,106393737168257878045106282),(208,3925396679996650583680819887709332857296191492),(209,12617996332616766644249),(210,31133308234820811101790263),(211,136904701305001),(214,13825990839),(215,1013428677844066463),(217,633893310382795284248077254808),(218,1008894837821505688),(219,127007083389097),(220,7896161336627437420626),(222,9150395774470810173460),(225,1085494516742864991),(226,128452426897001783578976291),(227,208923920310337),(228,255044968012293735497029197856),(229,130869835760325128897200163),(231,788225053687054499),(235,136351656640563),(242,10773132750418941878306),(244,9445818456957498351785),(246,8892235973167320187033),(247,77681712126477933485564054),(250,886463599383047497444481114147),(252,188022327074841),(254,12544907498383186198613),(257,23576045938032805247467550),(258,508960090045980697),(259,12953510054),(260,12027664488512367419461),(262,127005874823240),(263,255037713608641146354984435716),(264,292768064397877273),(266,100617059328150),(269,42540184515161372906277338194111889576),(270,819750800968704162),(271,1035923583082487970),(272,1035927981128999074),(273,15532667449810442690601),(278,5050914270235864887768794715258939),(279,32705069070835729072779648942522450199650622390276),(280,1085491218207924393),(283,2008144259600761316959651667075076),(284,8892393616749014556848),(287,508967238280945737),(288,2039866),(291,9445818456958035304617),(292,8560113508450185797768),(293,1044962120633344169),(299,4036588706510639401915147547395314026906009604),(300,140754200436937),(301,103366241132713),(305,34156213169747982433894404),(307,59380540809289),(308,382843905034723349),(309,12953509927),(310,1085498367583641769),(311,136903627808961),(312,15680214383551335211049),(313,72544109330914749023830152),(314,3800466176181677858841),(315,3568500364134485082983524328868943007387467801),(319,574473698879455158262861996185),(322,1914091971288031279),(323,69521056871586679282237592),(324,22972025741072761161400324),(326,8032611661429480801512135193804826),(327,72846082639509208333557920),(328,1121528812662079542),(329,3925366734816277656081272825838562694771449860),(330,28187762741),(332,1040444776372428953),(333,1121528812796551361),(334,1085497266528592047),(337,217709678354478),(343,7379517343996207341622),(347,226511542911074),(348,1860040527677186083),(349,33852800929542432855785502),(351,9445818460806795616425),(352,1121528812662169753),(357,42540184515161372647941853069813596328),(358,5192891137762883263381237554020511),(359,3578961118364252438553),(369,1747458785141817348),(374,114861087454136391231250483),(378,32439351549988),(381,11363577186163292930067),(382,136904298897601),(383,614088083216772623535688581270),(384,1153058409979510953),(391,124825391345890243392233523),(395,616563660916283001540808458392),(396,11990861072357764194370),(402,14967038126),(409,1085491219281592478),(411,1153054010188095678),(412,118210453495961),(415,633900564232856359858217484452),(420,1013427027637084332),(421,1085491219684376751),(422,1008923977160843328),(425,33232992071858109055844305624621195289),(429,6490940583621243767063377816780832),(430,227054654545955),(439,118210252169375),(440,96717644530288698027581469),(442,208923317157974),(443,193520556580895),(445,8120606749),(446,1121527164602605737),(448,72846045642421775199707288),(450,77380144794892226870501528),(455,12064548968361020137538),(459,118209782268057),(460,3434429106416450869539447017735310893088129028),(461,1603340848153141321),(468,8154433775210545561748),(470,31133455840301347552960550),(471,4169459615996366561339),(474,104576031423280646365470724),(475,1747438439814627332),(477,77380144848953015792959657),(478,860291443482411160),(479,132506654990537),(480,1008925078082461849),(481,77682044239927754783793288),(482,69521130699095920522174550),(483,1121523315103932569),(484,59380205264946),(485,616563660768709048951132143766),(488,75263897371727973898723464),(490,77380144799411771429953708),(496,255045269800927689547497005097),(497,3652793136153727483908),(498,69518842947002424745451605),(499,12618009843415447429151),(500,4169256928723025199145),(505,7181344841),(506,118779507625996565514174468),(508,1531270608053706825),(512,1769956437951479812),(513,104465886879903),(516,8117540287063193460908),(517,112163609419970),(518,633893310124527356417261625496),(519,1783467236833591300),(520,106393737231308272828137558),(522,34155954870281758744846361),(524,12101455969506814402628),(529,12027664488512367419458),(530,1805985234970443780),(531,72543814183013966576222233),(532,14363033683),(534,193521630584911),(536,213860246470686),(542,338959457301928132243434570787373817462821),(543,1035941177416278210),(544,486447590540984370),(547,1531270606912659481),(549,186929124122661),(550,217708537167902),(551,990910679573143747),(552,59157542643819236825736690549699870724),(553,13208985781440458194982),(554,215509513912350),(555,77380144857966264375058601),(556,106394327427995455575539737),(558,72539607947021556789100604),(560,75264155603631956639121576),(562,7822234731155253559447),(563,84631485346600647332667400),(564,229255758176309),(565,819747501359177781),(567,272377941065462161465307185193),(572,8781690628811464974505),(573,9445818455308230910105),(574,49183707667055487292404024654443036680),(575,75263491484806059574755481),(578,8781690632659889807543),(579,58830784856124),(580,127558852468902),(581,3187019),(582,1751936541212688388),(583,552186547411564999231512174728),(584,8892402627248012320951),(586,614054530138126393590352691218),(587,8265006135117655973984),(588,59379332644884),(593,13578415989046484197455),(594,1387144423049437220),(595,64080447947936330722795576),(598,1787965338231652356),(599,25088088714816723129425924),(600,1013431976378753177),(601,1008911879848673313),(602,42539961376466268848423338602996957336),(604,427412432859333708665878816354712972050436),(605,554661822215569208821630615634),(606,1769950939722170372),(607,15034196141),(608,127558852796623),(609,9482563313673166119095),(614,15385449348664692195387),(618,12396644407632502292552),(619,12396716465226540220488),(620,1274554980711415812),(621,7932973750639003910292),(623,72543814183013966576222264),(624,616561847342982539574571638920),(627,8302007727800288903324),(628,255041944849009797557095907332),(630,1531270608053313561),(631,8191322756459869184150),(632,1080987069898670284),(633,8120655925),(635,13221372002),(636,186922681409555),(638,573054283329631686129384494465157681135620),(639,1715925339601297461),(645,127242136031837597485703172),(647,911184322289327004956146630753),(648,1121527164602728617),(651,8117540287062723698850),(656,1085494518219448521),(657,106397868842561389873135648),(658,2804202359321729925138),(660,8191327264457073377433),(661,864791195288797241),(662,218258628427780),(666,3578961116714783662105),(670,4169459615445604065321),(677,8121049148),(683,8376907545761727842981900181790724),(686,72543371461156198620692564),(688,9187559474747581145161),(690,22972025808632253532823556),(693,1044962122109862046),(694,1013428677709832349),(695,33249445018061266141806642),(703,1765453939111059511),(704,15034196180),(705,7181082669),(706,65139311478969251879665820135684841518),(712,12618036870511105581135),(713,107598382906339412232339474),(721,118211795869897),(729,1022656044101626310457158811652),(731,11437247068867953737750),(732,846820507485345317393741307986),(733,8892344059559652229273),(734,279798025736176287515788148740),(735,74961629032338419833053304),(736,127254089670633744251674628),(737,9187559539625948684440),(738,188186230592479744849797677060),(739,64079710024130185939845160),(740,1585320400517603353),(741,500914421684367120500955015204799036751876),(742,1121523315103834265),(743,23576045938027306682605586),(744,881445649873154251096806621202),(748,1071983719337189542),(751,188182603630526434778720468996),(756,25692219515670119061798916),(757,188186835202940982906828505092),(758,7139687984254185805901948531187716),(763,32341532893492160984481796),(764,23891640325),(767,9187451444438664585364),(775,4340930885604441779607237277679657),(776,1040449173949014168),(778,93700237486283553022083174),(780,1116992775226982457),(781,1117015867252473951),(782,886437914210967282435471761506),(795,5030631862445380626379100524970136),(797,15238127597655289512018),(798,1085498366979743927),(799,13577312604388663500847),(800,380),(801,1116992775226474553),(804,2170433252734053109969206095568900),(808,554655172237806841359883829301),(809,2292152469157117802024758612819972),(810,195720251088973),(814,1085498367181250750),(815,3948026617971532554265),(816,4169459609948851281973),(817,1657386792661819437),(818,69519949927287232785997889),(819,304924905640784322355937394769103746949145),(820,1966317),(821,3121521),(822,1941661),(831,4169459615997507649609),(832,136905372786881),(835,1080981565830078559),(842,13023910283277224386633),(846,1008916274069823560),(847,38219645841889284573752592577504403605),(848,864791744574849173),(851,554661822510762166493689479227),(852,4169459615447751835721),(853,136904701567177),(854,1008889885790756888),(855,32341532952038406384484356),(856,3800398610091699773481),(857,3947941034184375754756),(858,132506655056073),(859,3579091733748562239513),(860,93695551328666362029875225),(861,31133418816193415965122585),(863,237501088940082),(864,1153027619291390105),(867,42540346776913477477002227229876797623),(877,3210026235240391106585),(883,131956830863396),(890,127008560046263),(905,74962256325242260932788414),(915,8781690633209645703337),(917,23958560836),(918,3547457),(919,270246767524986916),(923,22817710100),(927,15495535255487798001684),(931,75264487717090023871774832),(934,126940679326662691903455254),(936,529892744674816034008373837889),(938,123709890928812),(940,3350805),(942,12101528036446701166600),(943,3252503),(947,3449113),(951,3186971),(953,233103042428978),(954,231453774987314),(955,235302065684530),(956,3514711),(957,3514715),(958,486424497843789850),(960,107605171330660042675683368),(962,72543814219048263032700980),(963,3383643),(965,4169459615445604016169),(966,3252517),(973,3449129),(974,3481897),(976,3547433),(978,9187446923242824073249),(982,3416411),(985,229254751731762),(988,3449141),(990,1540284404713578521),(991,3547445),(994,3449143),(997,3547447),(999,3383611),(1000,10201358360),(1001,31133308234820810900430901),(1003,8191322753160931885214),(1004,508942495980625961),(1005,7379517346744113971254),(1006,132507192058014),(1010,1459212463790161989),(1013,8560329705424709935299),(1015,3252549),(1016,1049465720126554295),(1019,3252551),(1023,3449161),(1024,3481929),(1025,3514697),(1031,7822239241349198676025),(1034,3449173),(1038,463924093772177440),(1040,231453506592790),(1045,13826007231),(1047,616563962963256941016599928984),(1048,229255087153202),(1053,3514721),(1054,59379936804938),(1057,3416421),(1058,3449189),(1059,972895730301165742),(1064,3449191),(1065,33249260510085932840009801),(1068,12214247475),(1069,3416427),(1071,3481963),(1073,1121528812662235329),(1075,34156102471267492534304841),(1076,1634868794525319216),(1083,227055728476210),(1084,1008905833139126424),(1085,7822284277347552591928),(1087,46733606690836),(1093,127247928980600508943941652),(1098,72544035543942852970348596),(1100,66527701729336),(1101,96717644530287597978984473),(1106,96718234826097957422948393),(1107,1387144423317872681),(1108,871582331471126761792016154676),(1109,4665479123829508071504488727765017),(1112,136904701550793),(1116,1540282755446251587),(1118,2809964),(1120,529896371968909834189607182400),(1121,767592345487634866357978972216),(1125,441399498229973042),(1126,1531355828123992149),(1128,1535780805556051993),(1130,195719647043657),(1138,15906611389),(1141,99517077930132),(1148,3984766966688788135956),(1150,508939197244416041),(1153,118761551593629),(1155,8265114239653071323292),(1157,1008925078082650308),(1159,116561118126144),(1161,1035951067181736032),(1163,569519823581780690123967758488),(1165,130305819582628),(1169,1966189),(1171,131405465313438),(1175,8560099994902725992584),(1177,8560194570494699405465),(1183,31133308234820810162233369),(1185,104465886994601),(1187,29319919496391667548069913),(1189,4169446102448839639090),(1195,4381532852685363513194407154344072),(1197,4169428084752600719433),(1201,15385093523612199698485),(1224,10773132754267501035557),(1289,1116998272918429749),(1290,1116998272919437369),(1291,13208377722364716572713),(1293,99517145047188),(1294,136905304703000),(1295,972895730301067417),(1296,1035928530884771990),(1298,3121509),(1299,2793580),(1305,208914457567285),(1306,208914793111605),(1307,195724143591522),(1308,3383607),(1309,195720318345284),(1310,136903493492929),(1311,1612350796187099174),(1314,3800452665383399792678),(1315,93695551328666912121307177),(1316,93694961032856553415655449),(1317,3481957),(1319,1531327239546380370),(1320,3481959),(1321,2941239),(1322,272379151208766884959312298022),(1323,3615953696699328118806),(1324,77380144857966264442167465),(1327,195720318378052),(1329,819754098429468729),(1330,199018987479114),(1331,122608902586519),(1332,1630365194897940522),(1333,131407143297182),(1335,8855473099855998812244),(1336,1121518367436087446),(1338,15101321390),(1339,1121523315238051993),(1341,963870936712634520),(1342,195720318345252),(1344,3383655),(1345,6004187523420365618274496959791140),(1346,7379562404181669642273),(1347,13577312603838907949129),(1350,65289890285396626838331528),(1352,11806353092076055748633),(1353,103371717906723775365963858),(1354,188023401275471),(1356,136905372795073),(1357,108211478892380371997573199),(1360,188572821504050),(1361,1387139475112869893),(1365,13208364209366475857993),(1372,3800335559696916586537),(1373,16712007873),(1374,3416405),(1376,423386198426787893),(1377,131953475821620),(1381,27918278712),(1382,34156213124706487797030953),(1385,123709488275606),(1389,12953510038),(1390,22817710085),(1391,140754200223957),(1392,136904768676053),(1393,3416124),(1394,15386196902770717016099),(1396,3416445),(1398,140754200354985),(1399,136904701386921),(1400,990910679573176515),(1402,25501900859),(1403,186922815889413),(1404,9445818439365110866080),(1405,195720653889572),(1406,136903694819497),(1409,16712081640),(1411,59380205240370),(1412,569498360277979076865531650072),(1413,2629941),(1414,1153058409979633880),(1415,2793532),(1417,69521056912118526172102738),(1418,116558433771544),(1420,196819494158374),(1421,12544686789014216941650),(1422,196819964190790),(1423,3121493),(1424,60452932272515490540585010),(1425,23891599365),(1427,508963388580864050),(1428,126451018399804),(1429,3113073),(1431,1927594522087743541),(1433,12581188418359020494873),(1434,23892639749),(1435,190222021877786),(1436,1414164371814653978),(1439,208914793111611),(1441,13208377722364716834889),(1443,3383639),(1444,3449175),(1445,140754200223897),(1447,1603418372179566597),(1448,136904768675993),(1450,508966138031038537),(1451,3481969),(1454,963877534923276440),(1458,3407993),(1459,12215287859),(1460,968387732828266646),(1462,5030413951748947594406009198043191),(1463,20871340085),(1464,486442641329184823),(1465,1040449724912951449),(1469,486445390444011593),(1472,864791196094103609),(1474,1896067126008627270),(1477,1121515617716535382),(1478,72846340961485183151268008),(1479,8560329682332281020552),(1483,486445390309769289),(1485,508967238213836873),(1486,6490787066965084969836955658838069),(1487,2924652),(1488,7248633924),(1490,864790095777169465),(1491,25501900853),(1493,66526158192660),(1495,8560329681232299581576),(1498,3416171),(1499,12618036868861838114889),(1501,3615944689498932527129),(1502,1531271707766464537),(1503,28253528132),(1504,1603343596931948585),(1505,810733705035440277),(1507,62126769479721),(1509,25501851701),(1511,767586904509744824182049849366),(1512,1153027620096893104),(1515,188022998622230),(1517,1071984270166909123),(1518,1585329197751713865),(1519,8302034751047790502041),(1520,1603343596932210761),(1522,29622150960302523693850649),(1526,195728505659460),(1527,13208332681418425950249),(1529,1477228511432826888),(1530,508965588677959753),(1531,13577312604388260913200),(1532,13577312605488510935113),(1534,1008923976489754678),(1536,1121518367436087367),(1537,229255758225467),(1539,486442641329111076),(1543,1044962120432017571),(1546,25502294123),(1547,3440748),(1548,7248560164),(1549,999917878962151625),(1550,186922815889428),(1553,136904768659609),(1554,193520556761168),(1555,1585329197751656521),(1556,186922815889476),(1558,22817710153),(1559,13577312605488510672937),(1561,62129789788230),(1563,1585320401457127449),(1565,89464679908407982143356936),(1569,463922444504834121),(1570,1884259),(1573,11584848046354197815322),(1574,1612349146650828835),(1576,1896074272498475063),(1577,7584104516),(1578,33249260510079333622497321),(1579,13208364209366475661353),(1581,136904768676041),(1584,991345),(1585,27985879147),(1586,1603340847884443689),(1587,968391031162069145),(1588,12987016787980630630425),(1589,136902687924377),(1590,963877533245440151),(1592,1612350796187099206),(1593,819742003801809045),(1594,23891632164),(1595,3121505),(1597,53332622671904),(1599,968391031027605652),(1601,1121528813870293145),(1603,34155733495842075348115481),(1606,3416172),(1609,67103352950425747769720981),(1612,1040453574143418569),(1613,27984879669),(1615,16711876801),(1616,3022956),(1617,62129789829200),(1618,1585320401456848921),(1620,13577312604387119996969),(1621,954862637811957911),(1622,15532581896262875619353),(1625,3615985224646304251954),(1629,1153058409979502793),(1630,32644613074284487991795737),(1631,12986944728737325310021),(1632,140754200436905),(1633,11437274092115052650534),(1634,11437445232199628939305),(1638,6490896017779829669019916712968252),(1639,136905372795096),(1640,436896998315655241),(1642,106398090135930782821769248),(1643,230903952162845),(1645,127006345191593),(1647,13355951675504417628234),(1648,508967238280642608),(1652,136903627710633),(1653,62129789435952),(1659,1153058407294771353),(1662,594275904210571155963705688158),(1663,121508921319589),(1664,77379775864512703039332510),(1665,7969898756287098986644),(1666,11437373172956055117849),(1668,9445818463007429746864),(1669,8523364136590689722526),(1671,7969898756287098986646),(1672,96717644530288698296016921),(1673,111230030877639140317077528),(1677,1657386792527847503),(1680,1008928922883293336),(1683,117110941851805),(1685,896341132478258300384304611370),(1690,11437260581316170539046),(1693,188022797295638),(1694,1008923978503020628),(1696,126458199302230),(1697,126458065084500),(1698,186922681647181),(1702,140754200109209),(1706,140754200207513),(1708,1121528811856863385),(1709,11363487116369768685587),(1710,103915929772194),(1718,1080973868846030929),(1720,96718234970215894344867865),(1722,118210252169369),(1727,999917878961954969),(1728,999917329071923353),(1733,208914457567291),(1735,231452902572100),(1737,1603340845535633449),(1738,1657386792662081613),(1742,96717644530287048760139807),(1743,1540282755446382614),(1745,1153058409308299417),(1746,208914793013293),(1747,1153058409308414153),(1752,16643981411),(1756,60480320667690),(1758,103366241099939),(1761,6641512467009475346465),(1767,15503646895),(1769,1121515618521759768),(1770,136905372639433),(1771,1540282755445858323),(1772,62129319673892),(1773,235851754487840),(1775,864791194214801465),(1776,136903493492905),(1777,136904701575337),(1778,12101501009351378804744),(1781,96717644530288698228932633),(1783,195719982325801),(1784,104465886994595),(1787,1558297153620107293),(1789,231454110531634),(1790,2892123),(1792,136904701452441),(1793,14462634706242028232770),(1794,1121527164602867913),(1795,1540282755446382662),(1798,209463475421264),(1799,436900846270636085),(1800,1657386792662163504),(1801,270246767524986900),(1802,20871389243),(1803,990910129817329860),(1804,9445854494003337429145),(1805,1585320401457127453),(1806,22817710148),(1807,112163139592373),(1808,2892097),(1811,436900844861300768),(1812,1612349146650714147),(1813,968381133946601622),(1814,96717644530288697490612249),(1815,11584834534455803854867),(1816,6166585413865649138680627038830600),(1817,10920972421984172711944),(1825,1013427025690697876),(1826,1116998264529788969),(1827,123709488029849),(1829,1080961229026295973),(1830,1878059875398467634),(1835,15680241429891399819337),(1836,71939609662749816162336918),(1841,1008910231185637528),(1843,1080967826297438376),(1845,131952670515240),(1847,190221820534810),(1850,8523364145386782736542),(1853,594269254011695542200028332086),(1855,1085494518689046718),(1856,11437233557518980341782),(1857,8818584116956870533279),(1859,136903627645081),(1860,1121518367436087494),(1861,486442641329258546),(1863,113262651236535),(1864,15532644931812305838116),(1865,11806208971939439157273),(1866,108864806084683),(1869,132506654793897),(1871,170980635459634),(1872,231453775028274),(1873,209464213651524),(1877,186922681409561),(1878,242661033077579106528583368726),(1879,118209782268063),(1880,117110606307481),(1883,209463542431794),(1887,508966138031095881),(1891,855784545655709849),(1900,64987621995568111633637529),(1901,1585320400517308441),(1902,229253879316530),(1905,544994932499611701),(1906,999917328266420377),(1908,1711504213950234744),(1909,34156102471260893316792361),(1911,62128917241929),(1912,486422848576331802),(1914,1040449725718405294),(1915,127006546518185),(1916,860287595661549730),(1917,968391031027835033),(1918,16711950549),(1922,990910129817165977),(1931,1612347497383321641),(1933,13245257700263278166058),(1937,13758865588),(1938,136905372786886),(1940,8855473093253559672903),(1944,1612349146919657510),(1948,1004422027338637506),(1949,13758890173),(1950,811066),(1951,549710667369892238125945831575),(1952,67103352950426298599358622),(1954,113812339941558),(1955,8855473106453605548084),(1957,918840439003709588),(1960,9150269673678358126647),(1961,34156102471260893585268777),(1962,25503334580),(1963,7933005284634569138334),(1966,7822284278442500808763),(1972,846820508001989285834708910162),(1974,12886376509),(1977,846820508001854151458145681490),(1980,25503334592),(1981,25502941364),(1982,8486367065097252626491),(1983,11364230282884576247910),(1984,111225344855154132972478505),(1986,9445818463006825767088),(1987,846815672224833769138912215104),(1991,93700237423233158239027272),(1992,1080962877890953328),(1994,1612347497383510054),(1995,7822239234750920949799),(1998,72846082666531905810735257),(1999,68010268698602297355673789),(2003,810731503931039785),(2004,1414164371814653994),(2005,873798943896707223),(2006,4169459615995359879209),(2007,111230030850617539734372458),(2010,195720250826793),(2012,10920724719606218121224),(2014,9445746381770938777753),(2017,123157382692915),(2018,968380585264734377),(2021,186926976655445),(2023,1860040527677186101),(2024,196825936879654),(2026,106115154436265),(2028,8486367063999016386617),(2029,851275448671584392),(2030,186922681393172),(2033,968380583385440407),(2034,9445818460807668277424),(2036,93095110286464620551430197),(2039,767597786244073872459924201513),(2040,767586904140746849981877960760),(2041,1153052361390301359),(2042,132506050896047),(2045,27986362560),(2047,8855301945472603103291),(2048,126455917600820),(2049,102766516906484831129059382),(2052,93700237387198862721892411),(2053,767595366990482119991082410043),(2056,508963387104264239),(2057,1117005970239119480),(2058,13245027988091489796118),(2060,878301993499820183),(2061,878306942912757911),(2062,23892107371),(2068,463917496366866482),(2069,873797844787806359),(2074,1715930288813129778),(2075,810731500172943415),(2078,767587509710569431545368182843),(2079,229263610101810),(2080,864790091078975538),(2081,1612347497383387183),(2084,1585320400987365407),(2085,72544109330919696826130568),(2087,53881573171253),(2088,190221216464922),(2089,127558852468911),(2091,1603343596663513133),(2092,199567937781810),(2093,463922444504686642),(2094,136905372541081),(2095,140754200109225),(2097,486436594216509465),(2100,1715933586945458249),(2101,14314907603774008893458),(2102,242665567619439934396298649652),(2103,28412966863743518599733273),(2105,4543636114612141709374519868088375),(2110,1896069324696117301),(2113,29319919505400516070268953),(2116,16712081577),(2119,810740296265965623),(2120,594278926082335268976580083777),(2123,7822284278447064383545),(2126,1121528812796190873),(2127,93700237531319549295919200),(2129,136905372475561),(2132,35737819324436),(2133,13355938164705535516714),(2139,594271671346753880898440675381),(2142,6490965352095059700885056257687612),(2145,72543814282098657950105712),(2150,1035926877925572660),(2151,58034637956452913020076085),(2152,594281345077780734242972835976),(2153,16712081639),(2160,8892375578158967365768),(2161,13208724541320620466246),(2162,1040442578087477443),(2163,1585320401457225797),(2164,15385080012813586194474),(2166,12544794894100998127636),(2168,8855446078258770772049),(2170,255044968012293737145289891892),(2172,9445800431014116835504),(2173,1008911881861857343),(2174,1117009269243183173),(2177,58829577011277),(2179,13577312605488443564077),(2180,486447589467267122),(2182,7416352313939464470549),(2183,16107118650),(2184,132506654679203),(2185,1711494314318413883),(2190,72543814273095851909677140),(2193,495226794768035540381689454651),(2194,11437233557518980227103),(2195,96717644530287048156061721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475980 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8e500858b13f1 0x17743be857108b9 0x34369428b86ce 0x26142c58982801b) (w 0x27fc2c589f688bb 0xdf437883228ae3 0x92c86880490252 0x1bfc82982131bc6)) (q (w 0xa2c12041298c52 0x1bfc01b834d1246 0x340948bfd0046 0xc8e12f83828517) (w 0xc8c0f281bf1a55 0x1e34181830702c6 0x2d5c42f863f089a 0xdd432d8113113e))) (q (q (w 0x27d44fd858f0b1a 0x89400686ff069a 0xb9414585710bb6 0x2bec191899083cb) (w 0x227422688450f1a 0x58c43b86df2022 0xc0c18382b706be 0x196c17285db044a)) (q (w 0x13ec2cb85951406 0x1bfc1a681e50b16 0x7961458571001a 0x27ea15bc3670481) (w 0x376450143238226 0x74415b83230b16 0x3437f834d03ca 0x181a0f2c28b0ae2)))) (q (q (q (w 0x1dd410182d709d2 0x214427d859709fa 0x12f416b88768647 0x80c303437d87b2) (w 0x14b41be907d0ae2 0x27d42c7844d08aa 0x2c8c68d81db0646 0x21445ab8a3b15f6)) (q (w 0x227c44b9011108a 0x196c51a8373113a 0x176c0f2874700d6 0x89400686ff069a) (w 0x305a0f2c28b0ae2 0x1a1c501428b8c9e 0x193c6508c2e8647 0x11741a680370046))) (q (q (w 0x3437f832303ca 0xdf622f851483cb 0x1a6a274c037185d 0x13f634980371942) (w 0xc342b8846b0081 0x218c08586812146 0x79412082d300b2 0xdc2b7404180d6)) (q (w 0x8c09185dd0082 0x1ac12082d306d2 0x27d411f89dc8083 0x14545a1869c8a2b) (w 0x15c4327828b10a2 0xa2e0118323006e 0x1cc25680b10239 0x2fcc0ea8229076e))))) (q (q (q (q (w 0x1d9c3ff8c7511aa 0x305c01f85dd108a 0x1a7415188d30862 0x162c2cb85950d5a) (w 0x13f428a82b10556 0x156c1458aef08ba 0xdc0f28c9f00b2 0x2c601183230c9e)) (q (w 0xe1c35c86ad12d5 0x213c798866f0dfa 0x90416c8c630f86 0x11742b8810b03f6) (w 0x1c3466086811aaa 0x7942c480410162 0x112c03540418046 0x211440a8fb518ea))) (q (q (w 0x428c22e8641113a 0x10469e81e50046 0x10a47e7806a8163 0x17740208c15112e) (w 0x2c412080230646 0x74424e8f4a8217 0x17d41f680af098a 0x42c70e87371946)) (q (w 0x205442f864508da 0x177444e889f108a 0x19a42c08d3d182a 0x193c01b804103ca) (w 0x8e01180b10646 0x26843de8c9b103d 0x25cc50189fb136a 0x21ac28786508083)))) (q (q (q (w 0x3eb44c940b188d2 0xf3a058c0b112ee 0xdc429410b9cce 0x1bf42978f2483cb) (w 0x8a637f8683161a 0xaae00890192055 0xc7c56f8df108c9 0xfc06342b19696)) (q (w 0x112e0e6821e818f 0xe7c38180070d8d 0x12f470140d181a2 0x2c7462684a308cb) (w 0x1b5a234c84f10d6 0x18a41e1449d8ace 0x13f65ae902a8787 0x32f228ac3ff1851))) (q (q (w 0x944144452f89ea 0x14ba2b7c47508e2 0x25844d489ab0bba 0x40a2297c9b3131e) (w 0x16064b38969162a 0x26544cb8b331859 0x16564cd89a112be 0xfce50083f313bd)) (q (w 0x68a12cc6ff04b2 0x181e4b68023117a 0x43b4057824b11d5 0x184436e889d102a) (w 0x2e2c2b38607135e 0x14141f986d70a9e 0x181e12c8a030cb6 0x25b430390631335)))))) (q (q (q (q (q (w 0xfcc36b8b8b0ace 0x181e12c8a030cb6 0x21dc525889d05d9 0x196c4088817102a) (w 0x4ec22642ed8bb6 0x12b42c984a30aea 0x213c43588450f0e 0x404416a82d707ee)) (q (w 0x314c4b1889d112e 0x274451a8373160e 0x2ef44b68567193e 0x234c4fa802305da) (w 0x280c2ed865b07e6 0x2612176c4f504b2 0x266c4228c6515fa 0xda412045938a9e))) (q (q (w 0xbb42c9889d0dca 0x280c32d83f31336 0x70403942ed84b2 0x2d2457d8a951b3e) (w 0xfdc3ba9011108a 0x314c01182b7113a 0x2e2c4e8896d0dba 0x1b5c55d849d18b6)) (q (w 0x176c32d83f311a6 0x127627a82591406 0x32a435182b30f01 0x2034251878909aa) (w 0x21144288b57091a 0xffc16d82dd005a 0x2c1c44e889f07ee 0x234c4e886dd18a6)))) (q (q (q (w 0x176c32d83f30886 0x27fa2c9c2591406 0x27fa24ec607093a 0xfcc24e862705da) (w 0x904011907285db 0x327c08b8e191716 0x96431985930e06 0x189c27a89ff0bb6)) (q (w 0x3b208bc3f3093a 0x1c0c56d82071c32 0xad44898cea8b27 0x26bc2c989d1056e) (w 0x189c4c282ed022e 0xfcc282849d0c66 0x51a08bc2591406 0x30a0a3c09d029e))) (q (q (w 0x15d461b8e1b013a 0x20543c3883b0a12 0x13d444e88971142 0xfe407b85068187) (w 0x20543c381dd03a6 0x1cbc4ae89670172 0x251c43f889d112e 0xb4c27a8ba706e6)) (q (w 0x2e46e18c7a8173 0x13e406085ea8173 0xfbc13b895f05ea 0x141c1fc83770b1a) (w 0x20ec39680b915ba 0x228445188150ece 0x3db427a8f7b113a 0x14142e384a710f6))))) (q (q (q (q (w 0xc7c20984c28173 0x89c532860508da 0xdc4e9897d13aa 0x4ec12b40f78dfe) (w 0x163c2ba83b50282 0x26248558263037e 0x99407b8c2f130e 0x2d3c34d85f518a6)) (q (w 0x217c3c384c509a2 0x328c422885116ae 0x48c44e889f112e 0x45c01b8c450c82) (w 0x40463586ff09ea 0x2c5a88553193e 0x35fa07bcb4b0dfe 0x3dc07d8a1f021e))) (q (q (w 0x327c08085051696 0x289c09540f78aa6 0x28da09dc4f50a0a 0x5421f4141908a) (w 0x64083821f0a7e 0x2e200cc1ad0012 0x74460c40b9974a 0x1a2431e80b9067e)) (q (w 0x147c18681170032 0x48c622824101ee 0x2e200cc54f2112 0x647fa83a50562) (w 0x3dc28f830d022e 0x6684482410a9e 0x6429886f9063d 0x22740a083068033)))) (q (q (q (w 0x1e142848641015e 0x4ec62284f5144e 0x3dc2a781230032 0x2f4473183d28283) (w 0xc7c18e8107047a 0x50455d839f0c72 0x662a780f70032 0x3d1c42280271955)) (q (w 0x48c320813b113a 0x153c07b8505063e 0x2b2013c0190dfe 0x22a405780ab8156) (w 0x20ec715812b0a12 0x2274450831b102a 0xe941d38f7904e6 0x412c27a8505004e))) (q (q (w 0x3dc2a780490d9e 0x9e00c86ff0e06 0x13d409d865b216d 0x5644e5413b8f0a) (w 0xadc373414193ae 0xa1c0e88141029f 0x1bfc38180270276 0x3dc282854f0032)) (q (w 0x6431c86d68033 0xe9421a8846804f 0xc8418e8105035a 0x2bc1838a1b0476) (w 0x1b8444e88150a12 0x4ee36b84f5056e 0x16540958b1f174d 0x14140a080270276))))))) (q (q (q (q (q (q (w 0x6464f80f709ea 0x1b745d38ac2804f 0x16d4149869a8257 0x67c15a865b1a8a) (w 0x4ee4af89771176 0x111c0e9c22312b9 0x1cb40fe813b06e6 0x228c40a8b571076)) (q (w 0x4ac44e889f1142 0x4ae5d284f5022e 0x264c4be81e10225 0x4ae09589d713a6) (w 0x4ee4eb811313a5 0x4ac14381d1029e 0x14140138afd0257 0x4c00c8c9f01ee))) (q (q (w 0x2841f140198032 0x9e6a08e0715ee 0x2f74013904f0481 0x2d2440a82e50e8e) (w 0x15cc450883b113a 0x1b8444b87870aea 0x13d408b8013193e 0x173a07bc0190046)) (q (w 0x81482490110b22 0x26644c9899d1b3e 0x228441d889d1692 0xe2c0e2414f8dc2) (w 0x12340a384770cea 0x1d4c3b7848b0862 0x74409d80c30b7a 0x5ac05783db060e)))) (q (q (q (w 0x141c21690e7029a 0x227c63d8add0a12 0x228441d889d102a 0x1e1c2ba80a50ae6) (w 0x53c27a86e1112e 0x21dc05280f7061a 0x1b8444b87870aea 0x13d408b8013193e)) (q (w 0x2872052c0190046 0x311405240f788b2 0x1b84450883b01ee 0x640118013193e) (w 0x74409d40a5822e 0x5361af82b70606 0x29464f80131eda 0x1c0c82f80d0814b))) (q (q (w 0xd44622887681a3 0x22742ba82410dc2 0x30b440888150f0e 0x53e00c802309ea) (w 0xb4c6fb85b320d5 0x1dd43c3835d1bae 0x1b8444e88971116 0x2b8c40f8e07083e)) (q (w 0x13d428282410bb6 0x27744f081110046 0x159c0a788c90032 0x49c56d41c5814a) (w 0x272c1cf8703079e 0x53c0e2835f056e 0x4aa0a7c0a50ace 0x34482f86d30c5a))))) (q (q (q (q (w 0x53c28280a50ad2 0x3447bc412b8032 0x640a785050ad2 0x716052812b0dfe) (w 0x173c4b7865b0509 0x2740b58cad1b3e 0x16bc20880f7085a 0x1e1c41d85090aea)) (q (w 0x225c45088151692 0x1bfc0e2889d113e 0x53c2b480d10256 0x141400c8023014a) (w 0x6618684f5022e 0x104c313824b08c1 0x2d246568e0712ce 0x13d440a850707da))) (q (q (w 0x16bc44e801909a6 0x8c20885ad098a 0x29608b88a11076 0x333c844806f0ad1) (w 0x29407b86ff0c42 0x20ec2d684c50032 0x45c28280231142 0x327c0478568814b)) (q (w 0x141400c80a5011f 0x2948698f78814b 0x29600c8505011e 0x20bc0d6868d0909) (w 0x3aba095cdcf064a 0x1a3434780091d06 0x90470280b8829f 0x147c1868117029e)))) (q (q (q (w 0x64052812b034e 0x1c0c37e40b98a0a 0x1bd40a780b9090a 0x3a52052c019014a) (w 0x3eac2b983ed086e 0x86440a87870a0e 0xc7c18e889d112e 0x1bfc3818f790532)) (q (w 0x62c01184f50dfa 0x143a05cc019014a 0x1bb405c414f8246 0x2c891814082d7) (w 0x69c86980370246 0x2e41cf816b1b46 0x2e605280190482 0x1a340b5c1ad0531))) (q (q (w 0x2e600c80a50172 0x71644b85dd0aad 0x8fc36e88c913c6 0xdc12081230016) (w 0x13d408b8da321a6 0x64052818b0046 0x6437580b88033 0x1a047a2821a8033)) (q (w 0x53a052c6830c42 0x227c5ab8aed1b46 0x29400580371ef2 0x45c00c8da315da) (w 0x227462889e28173 0x1904091867f0fb6 0xdc05c8e870046 0x2bb412080a50016)))))) (q (q (q (q (q (w 0x6427a81171b46 0x1904335814e814b 0x29205cc629006e 0x44246b640a58dda) (w 0x6e43ed8ca305b2 0x45c00c84f50246 0x7762828693006e 0x2f6c37582170a51)) (q (w 0x2e434786d10c2e 0x1a4c2a98e87009e 0x13e08b824103ba 0x1bf426080850595) (w 0x18841148aed1576 0x13c00586ff0d06 0xd2027ce01014a 0x369c2a784330dfe))) (q (q (w 0x2d5c28740358c4e 0x1904513889f119a 0x434c08b80370246 0x2160278047006a) (w 0x259c4ca832b094d 0xdc036852f047e 0x90408b85050032 0x4472c406d8246)) (q (w 0xe8437c8f251cea 0x29634182290746 0x10e479c882b0df9 0xe8c15540b98876) (w 0x77638186fd0a7e 0xe8430f88790085 0x2e40ee83250b4a 0x327c3818047006a)))) (q (q (q (w 0x5fc72583d28087 0x241d1853f1956 0x1a34347860d064a 0x141403686d30086) (w 0x2943818047006a 0xd600c804f010a 0x10cc29b86ef0e4d 0xd2021cda70a9e)) (q (w 0x1ba4576406d8a22 0x2c6a036c06d006a 0x14cc0554085944e 0x14246f18baf015e) (w 0x10e45778a27010a 0x48c021804900da 0x13d428280350c52 0x9a42524035809e))) (q (q (w 0x141c8018c3712be 0x20543dc883b0a12 0x2304320889d1142 0x6427a811715de) (w 0x13c28280350046 0x123412784248087 0x2243a9875714d2 0x439c1ed80c3013a)) (q (w 0x15d42088e1b01ee 0x2b7428485071f0e 0x2d2442f87871076 0x227c44b88a1102a) (w 0xdc320883d113a 0x10c17290d31576 0x6427a81170246 0x13c28280350046))))) (q (q (q (q (w 0x17444ae40438c52 0x386c04e90e70112 0x3e1c2ba8411186e 0x1e1c41d85090a0e) (w 0x228442288151692 0x45c320889d112e 0xd4011801909ea 0x23c021804f0a0a)) (q (w 0xd601a804f0a0a 0xf9c17d80c1045d 0x292c3df881107fe 0x10843cc881f109e) (w 0x1dcc35f88771196 0x176c3e981e10f66 0x11ac021c2d120b6 0x8c27a811712ba))) (q (q (w 0xd44b7801912c2 0x13e4af88b312d6 0x22745958b0319f9 0x16042ed86330eea) (w 0x25bc4af82d1009e 0x8c27a850512c2 0x2eea027c019006a 0xd47b985db10b2)) (q (w 0x2d1c011801909ea 0x1b60278eab1022 0x5d48518def12ed 0x2f9459582db19fa) (w 0xd44ce90010f66 0x210c84188c11176 0x142405e80b515d2 0x141455e85070902)))) (q (q (q (w 0x68c40f87ad0ae6 0x64036898f1332 0x45c01184f5009e 0x5f40aa881e809f) (w 0x335c6d281a080db 0x3adc5d34085913a 0x26b44cc8d4105a2 0x20243b781468113)) (q (w 0x12a401384d7209e 0x15d46128cbf21ce 0x20ec0cb8c290ae6 0x31ec40a8b490f0e) (w 0x2b0444e88971142 0x13d45d3837310fe 0x9e08b80350046 0x22ec82e806d1329))) (q (q (w 0x45c0448027133a 0x44400c803509ea 0x2652013c04f0016 0x1b64ce905d1886) (w 0x25fa021c3290085 0x23244e580432146 0x10a044c4f51352 0x35644be89a7118a)) (q (w 0x1bfc27a808919ee 0x27846ac89d28087 0xff404340438086 0x310c27a89b105a2) (w 0x8c08b806d0086 0x13c0058019006a 0x30b44ee4043804e 0xb4443b8d591022)))))))) (q (q (q (q (q (q (q (w 0x26b44cc8d41139e 0x13d400580270086 0x9e0278019006a 0x26641ba8d4109fd) (w 0x13e41f14043935a 0xb5426c404f9c0e 0x5b43ba904f028e 0x2f742d788b9009e)) (q (w 0x13e45eb85730aea 0x20ec56e85091852 0x228440a8b490f0e 0x13d4595889d112e) (w 0x12a41f3844c809f 0x2d242e08285061e 0x227444f8897107a 0x4004595865b164e))) (q (q (w 0x13c4c7899d1176 0x8c01386930086 0xd400c84f5022e 0x163c23b883c804f) (w 0x11a440384550ce2 0xffc00184bd0946 0x2d5c14282dd07ee 0x2c1c62981c110a2)) (q (w 0x44c44e889f15d2 0x13d459581590cb6 0x32ec5b38b208087 0x400402189a10dfe) (w 0x45c4c7899d1176 0x147c01a801909ea 0x1dd414a4027804e 0x64622885909ea)))) (q (q (q (w 0x4022013c027006a 0x1e643cb8e4d1472 0x14d44be404f85b2 0x2dc4157406d92ba) (w 0x6427a8c450246 0x41b2043c241006a 0x18544618f870bc6 0x14143e28b492012)) (q (w 0x178c4e940898a56 0x269c4b289d517ca 0x22444e8af5139e 0x6427a81170482) (w 0x417484482e5006a 0x32ec011862d1576 0x22601386ff010e 0x27dc4678d410085))) (q (q (w 0x63c098408f935a 0x14242d780df015e 0x24fc4b9409d97ae 0x28244fd89b50016) (w 0x2c9a052c24109ea 0x8144b040ab85b2 0x2e405583e48173 0x294120808f0173)) (q (w 0x6401a80890046 0x14140dc408f822e 0x22401180a509ea 0x23c2b38019006a) (w 0x2ac3ed40c1993e 0x23c2b380c10056 0x29412084f5193e 0x6401a80890046))))) (q (q (q (q (w 0x43d40dc408f822e 0x13d428281410056 0x8c052824105ca 0x6401a80270112) (w 0x272015c08f022e 0x228440a8b491076 0x2bf47bc83c5113a 0x8c05284f50ace)) (q (w 0x45c00c80350112 0x902015c02b011e 0x22401180a50172 0xac08b8019006a) (w 0x104463b8af4813b 0x23c015809d139e 0x20d2015c0230482 0x2247bc408f9ff6))) (q (q (w 0x30c0ec813a813b 0xf6c56e87590006 0x15cc44e88150a0e 0xe27a88970f0e) (w 0x201c23b83b51b71 0xf6c56e836b0006 0x15cc44e88150a0e 0x225c3c38575028a)) (q (w 0x155c23b400389ea 0x17a41db85e10916 0xf6c6fb8add0006 0x15cc44e88150a0e) (w 0x225c3c38575028a 0x27432d80cd09ea 0x23c2d6842d09a2 0x22401382e5006a)))) (q (q (q (w 0xe12081170056 0x278c16c864f0881 0x19fa047c9a913c2 0xdc2a7808f0246) (w 0x6427a8003193e 0x45c0158089006a 0x2d3c46440038482 0x12842558ca2811f)) (q (w 0x10e2ed8042813b 0x2964e989a7118a 0x2ae4bc8043130d 0x2cac44e8815149d) (w 0x2e601384f506be 0x2ae32d8ca90155 0x306010801d0a19 0xd6c34b80431cf5))) (q (q (w 0x196c451872d0772 0x227440a80c10156 0x1b8444f8b5709ea 0x26c419789868187) (w 0x30c18381d114fa 0x211432d80ab0b56 0x2054060889f16ae 0x2bc27a86e1113a)) (q (w 0x22401a80190a12 0x327c0018afd0a3e 0x2054013802b0a9e 0x13d405c86e1113a) (w 0x153c64f80a5022e 0xac28f80350032 0x23240214003822e 0x5644d4815913c2)))))) (q (q (q (q (q (w 0xd400c81170006 0x109a001c02b0a3e 0x25cc043854f193e 0x22401580030016) (w 0x2872001c0070032 0x2f1c4e7401983a6 0x3e72013c9991306 0xae00484e30b32)) (q (w 0xd60d480fd0269 0x21e00485990365 0xeda044c09b0625 0x76c24687af002e) (w 0x142c46a83f103c6 0x176c451872d0be6 0x356c19e884518ca 0x5e1b9889d0f72))) (q (q (w 0x26e0018de11399 0x2a1c33c86770035 0x8fc5fb83fb07e2 0x1e1c04d89cb09a6) (w 0x227c44b897d16ae 0x176c32d8c5303c2 0x27444eb813b1656 0x6e4e988c5000e)) (q (w 0x107465982d30481 0x274c2ed89cf09f6 0x2ae009801a814b 0x1c01180a51395) (w 0xc4e680ab0a8a 0x273400d8dd5014b 0x11c42b940ab8006 0x6ac11c80088173)))) (q (q (q (w 0x29d41ea85d7058e 0x3062758555053a 0x27b205fc1e9017d 0x41429d40c38006) (w 0x10cc3118c0f0fd6 0x15340d88090819b 0x3362a480cc8123 0x3de1d8816f0771)) (q (w 0x3f64f984f51c99 0x3ea40a182550971 0x1f3c280850306ae 0x1b9444e88970eea) (w 0x45e47189a306d2 0x2d5c32d84e9134d 0x37544da8b2b113e 0x152098c0031356))) (q (q (w 0x15666f80cf08ea 0x26ac0988de112f1 0x196c2b041318006 0x5064d486930277) (w 0x26aa0a3c62f1845 0x11b441e41558006 0xc14889aa82b3 0x26d4098814082db)) (q (w 0x4c6003816d135e 0x3bf44d7813b1369 0x4c20a0c9a902da 0x156c0a04131993e) (w 0x80a098c1550262 0x3e62ed8b1901f2 0x5720a0ca5115ca 0x21da0aac0650a82))))) (q (q (q (q (w 0xb61fb85ef005a 0x5762fa82f10dbd 0x26447581cd040d 0x1c4405f416d81aa) (w 0xa3c70f8eb0817f 0x145a0b7c1b10ab2 0x113c28b417595e2 0x13ac382806e832f)) (q (w 0x13ac2a481b280df 0x132433b86988343 0x6a61c283248347 0x12b20d5c7d71fc5) (w 0x4045b441b385ae 0x2220dccd75035a 0x16c5104089813e 0x11c4144409f8642))) (q (q (w 0x9044e441d388ea 0x28043c5898483b3 0x77650189d11336 0x27ac4ed841512d1) (w 0x7a64e6898113e2 0x17fa0fec17f0369 0x2a8429342058a8a 0x126c096421789f6)) (q (w 0x44941c88056825b 0x31409e80f280af 0x2f3c1b880891a22 0x2264e68997064e) (w 0x17743268e570ee5 0xdc50e897112ce 0x3ce3268694818b 0x13ec3de87d10ee9)))) (q (q (q (w 0x134c542413d9692 0x275a10dc5ad0b5e 0x88e4e589d1047e 0x85a113c1231919) (w 0x15141e5421781d2 0xc0f489ec8453 0x248c001911c83d3 0x8e633289f6845f)) (q (w 0x219a11dc81f02f9 0x274c4eb89cb09f6 0x92e4e7834d13aa 0x25ac3d7803f1c61) (w 0x5dc02c841b0862 0x230c5f79043142e 0x213c08d8a471986 0x326c19487990f86))) (q (q (w 0x89412082d9061a 0x14b208dc5e303f6 0x210c7268c7503aa 0x90416c8e310f32) (w 0x1aa20bbc8cf03f6 0x200c430424f8ce2 0x5da12bc0cf0eba 0x5de218844d0f5e)) (q (w 0x50c18a87c50e99 0xb640ca80e5072a 0x19f478d8f16832b 0x95c0ca817704a6) (w 0x1aec01f824f0246 0x266423f896b066a 0x27e44ee85e30236 0x7ec1128241061a))))))) (q (q (q (q (q (q (w 0xc94600846e8237 0xb64140867d0726 0x48c11141778482 0x327c152868b049f) (w 0xc9400a822104ba 0x37c1c38a710452 0x8d418a8a47054e 0x3cc442b87a10f96)) (q (w 0x7ec112824105b2 0xc3418b84bf0a8a 0x7540864015800e 0x1e6402788430a5a) (w 0xa6c3d788c51c62 0x19c433d8431089a 0x8941208015006e 0x13e0bb830d03f6))) (q (q (w 0x4362a28c9f1395 0xfc0278c9f13a9 0xcd435d8195021a 0x15140fd82410222) (w 0x331411387c2809f 0x88a0bbc241021b 0x1c01b863900ea 0x11fc4c940758246)) (q (w 0x1d414d80ab12ca 0x1514112830d02ee 0xda027c11b009e 0x28044e880150536) (w 0x277c01f83350222 0x56120810d000e 0x11fc84f8b6f1335 0x27d400a896d00b2)))) (q (q (q (w 0x1c1868241009e 0x2a1c8044015844a 0x21b4805909f1f1e 0x182442b88510f96) (w 0x3a242098013006e 0xc3412080230a8a 0x16240fd8225000e 0x2b7c011404f802a)) (q (w 0x5402780758e06 0x2e6c4fc4015800e 0x27ec01b800713ea 0x544ee89832112) (w 0x2fe45488a1c802b 0x227c4518b570e5a 0xdc49182411b16 0x4363278222809f))) (q (q (w 0x46e01b8007049d 0x441c1ab84170ac9 0x2d5c3e78c4d18e2 0x227444f889710a2) (w 0xb641d78d8b099e 0x280c32783670712 0x46c0278a0111a6 0x1c401b80070482)) (q (w 0x1acc1ab404f84de 0x217c3e78cdf2156 0xd9c6c5889f112e 0x2b7c38189cb0712) (w 0x278c46489e50c9e 0x540388037009e 0x262a00ac24105b2 0x2612027ca1d068e))))) (q (q (q (q (w 0x31a0bbc9ff1572 0x138404f896901be 0x229c66289970262 0x22743b387b90f8a) (w 0x26044f689db15ea 0x90403889cd13d6 0x1c6001804b000e 0xad47168b5112dd)) (q (w 0x27c60187e0813f 0x274c1208f7d0c72 0x1c4504898713fe 0xfc233409f800e) (w 0x25bc5418347033e 0x274c038804b09c2 0x27844c3800713fe 0x31e3cd8767013e))) (q (q (w 0x8863f187b91efe 0x35c41ad87a512dd 0x274c12083610676 0x88e003898713fe) (w 0x31c4b788370b91 0x884111899d09c2 0x28244f084d3013e 0x12c00389d313fe)) (q (w 0xd9c44d409f80e2 0x88615a80c78482 0x138403880e703d1 0x264a111c04b000e) (w 0x53c0bb40a5814a 0x1c64d886b006e 0x151406c83ed00e2 0x3ec0f440d98482)))) (q (q (q (w 0x257a07dc071000e 0x25dc4cd8995082a 0x1c07d818301b2 0x31ea06cc09f0096) (w 0x259c07dc361033e 0x53e2c58241132a 0x107413a8ac112bd 0x389a0a7c58b029e)) (q (w 0x1c12086ff001a 0x343a889fa801b 0x53c4cc896b033e 0x267407d896e801b) (w 0x1c120800d0ae2 0x176c75b8b3e801b 0x3f0c4e8824101f7 0x53e00389f509f6))) (q (q (w 0x1c0018d5513d5 0x18b459f8a1c82ef 0x266c1e886d70096 0x27441208ae91936) (w 0x25b400189eb0abe 0x33fc1be41e9800e 0x35404c804b060a 0x308c2af800707a2)) (q (w 0x18b424b8a1c844f 0x53c50e4229800e 0x8a402581830dfe 0x1f0c84f8c23044e) (w 0x27ac2fd817703d2 0x53e003896d0006 0x32c6c0810103dd 0x43ec01e809713ea)))))) (q (q (q (q (q (w 0x1594625877d070e 0x234c4cd905703b6 0x225c3e78d550abe 0xfb42ed88d515f6) (w 0x22744228a3b07e2 0x27fc12089d1167e 0x31ac4ef865b0b9a 0xf04003800313d6)) (q (w 0x27ac2af8147143a 0x32e003896d0006 0xcec64188fd1439 0x53c4ff82271336) (w 0xc4f580cb130a 0x1c4b689d10482 0x4a60948aec8197 0x13ec06581110976))) (q (q (w 0x51e003802313ea 0x277c5db8c03103d 0xc01189eb1bc2 0x280c27d89f50482) (w 0x27d40a389ff13a2 0x10f20a3d089000e 0x21142f98afb07da 0x280c2ed86df113a)) (q (w 0x378c31789ff1246 0x27ac2a28ae11bc2 0x2744120800306ce 0x1c0a380cb0222) (w 0x13ec56f89f4828f 0x1c00189eb0dfe 0x280401b853c829f 0x27440bbca030482)))) (q (q (q (w 0x1c0a38985029e 0xc8453d84fc829f 0x1c00189ea83d3 0x23ac34f8a2083df) (w 0x156c1d689de844f 0x5de37f81768453 0x7a40f882290daa 0x266c01183e10262)) (q (w 0xd1c08885db0d62 0x32c4e88147130a 0x27fc0f78241029e 0x4c20a7c00713ea) (w 0x77432681e90cce 0x28044ef81110482 0x22c406589f5006e 0x434c0038a03028e))) (q (q (w 0x71a0eec1ef029e 0x7c461d879915d2 0x280c4ef803f03ba 0xd1c0a790d31162) (w 0x1c4e88147130a 0x2b7a065c1ef0196 0x26140f780cb02ee 0x32e00389d1028e)) (q (w 0x32c8698de10189 0x316120813105b2 0xdc617813d10d9 0x90416c86930c9a) (w 0x41bc05b413d92ba 0x4f450e40b789f6 0x434c05b896512e2 0x32c2c581310482))))) (q (q (q (q (w 0x4f405b80c4827b 0x32c2c582410262 0x192453440b789f6 0x20ec2fc8bd719aa) (w 0x21cc4228b4910b6 0x1934287886d10d6 0x1ca062c19f09f6 0x37945eb81d50552)) (q (w 0x20045a38233046a 0x4843b487630f3a 0x262c46f89e5007e 0x42440cf80c5009e) (w 0x162c00382410236 0x259a027c0370196 0x259450e895d159a 0xf5c5ae81f1009e))) (q (q (w 0x23ac01b80af00f6 0x69c86986111162 0xf1c28f80cb016e 0x42f4094903c809f) (w 0x1cb461389db1c02 0x228445187c51076 0x27c41b38af5113a 0x13c00190d3139a)) (q (w 0x32c00382410a3e 0x13c45889e8809f 0x434c2e140b78006 0x2bd205bce01016e) (w 0x90426f806d02f6 0x32c2958131000e 0x434c05b811b00db 0x2d44570812a818b)))) (q (q (q (w 0x3d7484b82ce8253 0x4a457089cd12d2 0xc065824116a2 0x4a431480c48253) (w 0x2c32d855c818b 0xc00380c507a2 0x4a4314804b21a6 0x1bb43f840c5816e)) (q (w 0x1bd42a28adf0a6e 0x12c06284e10256 0x2dc00381290c52 0x5cc60188348097) (w 0x8c1e390d313f6 0x2dc02589e9139e 0x32c00382410006 0x1abc322404b809e))) (q (q (w 0x674329404f8c8e 0xc1c67f851c816f 0x1c1e8845f1d62 0x31606a855f1846) (w 0x20744eb819f1439 0x882094c0cb12b6 0x272c4bf821b1c42 0x8c09489e512ce)) (q (w 0x25ba095c0cb000e 0x261c4f08a09190e 0x16ba09ec0cb13a6 0x32c4b4819f0046) (w 0x273457a88a11076 0x51e00380030482 0x33a462d862d2179 0x2bd4451872d028e))))))))) (q (q (q (q (q (q (q (q (w 0x90400189cd06ce 0x3cec485414f800e 0x17cc0e883ed0606 0x1b8c44e88450bea) (w 0x1b5c3168923029a 0x3114003814f0ab6 0xcc429a414d8096 0x1a9c4ad90c2829f)) (q (w 0x4c400a851f0b16 0x5ce06580070482 0x4ae0a6851f0255 0x27744c1841512d5) (w 0x1c09582230496 0x4ae065814d0096 0x67c40e80e713f5 0x4ac4eb8a1d13ca))) (q (q (w 0xc0a68a6f02e6 0x4f2073c0cb0096 0x1c073809f0ae2 0x159204fc14d0096) (w 0x120c2b9857507b6 0x16b427d84b31652 0x8c12084110b5e 0x35c1c1825f0376)) (q (w 0x1e1c5718835060e 0x227442285f9112e 0x734181835f0dca 0x1c40a3822703d2) (w 0x12c0a680cb000e 0x207a073c09f0246 0x5427d85b9099a 0x90409881470046)))) (q (q (q (w 0x53404f807101ce 0x274a095c0070096 0x1c4073812b0472 0x53402580cb013e) (w 0x2e5a073d089013f 0x243c4ea89d70c9a 0x4ae4e989cb139a 0x25a44f880f30b91)) (q (w 0xc4ed90f113de 0x39c065812b006e 0x3ce003804b029a 0x163c22282030c09) (w 0x172450485af090e 0x28ea095c19f047e 0x4ac4f089e500aa 0x11cc128825504a6))) (q (q (w 0x3ebc32286471522 0x20ec39685f91a26 0x21445ab885f0f0e 0x225c45088a3108a) (w 0xd9c6c5889d113e 0x3cc28289230236 0x8940738037188a 0x1c120814d013e)) (q (w 0xf0204fc04b0196 0x39e04f80070abe 0x248c001823f13b5 0x27c00580e7006e) (w 0x31ac53740f38196 0xc025809f01e6 0x31604f80f3018a 0x5f44f4909d00e1))))) (q (q (q (q (w 0x273457a889d1692 0x39c00189ed13b6 0x12c04f80c520ba 0x3fa2025c0cb0482) (w 0x1bfc00182410602 0x10a469e8f68813f 0xc04f85530ace 0x27e1208c9b103e)) (q (w 0x1bfc2a78cc100e1 0x22743dc809f028e 0x12c4cb824115ea 0x1c600189cd000e) (w 0xcf4038830102a5 0x1ee437f809f12d2 0x273457a82d3113a 0x12c0038241132e))) (q (q (w 0x355400640718006 0x330402580cb014a 0x375437f80130a8a 0x2c2006d0d300e2) (w 0x12c00387471246 0x4e00680370482 0x2e740f1838b0bd9 0xb4c39780191546)) (q (w 0x22743dc8ba50196 0x228c39688a11076 0x3db400682411eaa 0x35c44af40198096) (w 0x3db4065801912ee 0x12c7aa88a30e5a 0x433c4c94019801a 0x13ec3c38df70032)))) (q (q (q (w 0x8c7aa8027112e 0x4c7008ba50e8e 0x3402580070482 0x260c09789fa8027) (w 0x9044cc896b139e 0x66006804b0196 0x35c4038cddb0fcd 0x9041b0858b033e)) (q (w 0x13ec584800f0196 0x64009800d0482 0x176c6ed8b2e801f 0x13ec4c3895d033e) (w 0x162c0098241001e 0x32a007c0cb0032 0x162c03882b5018e 0x67c00689a112ee))) (q (q (w 0x32c025800f12be 0x2ac4c9400f8032 0x4c025800f0033 0x660258018801f) (w 0x44c24083db0a49 0x1c60258977219a 0x4543308663081d 0x17942f384ad097a)) (q (w 0x51403882d30eea 0x15d42b9808f0286 0x211427d895b1bee 0x1e1c44f8b57113a) (w 0x32c1208af5112e 0x12c006800b004e 0x261a013c0070046 0x64013899d0fb2)))))) (q (q (q (q (q (w 0x4c0078c230016 0x3e006804b0482 0x134c009ce0f0481 0x17342b889e1004f) (w 0x172a038c0cb000e 0x2fe46ca85f10832 0x13ec35b803705ee 0x1843dc87ff16ae)) (q (w 0x67c41b8839107e 0xec1b084d3067a 0x15c44fb89e112de 0x1c40d389d311ae) (w 0x378400680cb000e 0x267412082d3001e 0x69c006804b1412 0x2dc2d8403b801e))) (q (q (w 0x2fdc0d183fb09a6 0x2c8c32d8c5313ba 0x227442285db007a 0x326c5e5883510d6) (w 0x1c12080230036 0xc34006804b0196 0x3c01d81a71bc2 0x208c26381408037)) (q (w 0x13ec0be81c9103e 0xc8c794819f0db6 0x275c50e89e513f6 0x32c00382410036) (w 0x3784112830d001a 0x6e01d800f034e 0xf620e84fb1965 0x2664003806b0251)))) (q (q (q (w 0x2654035c04b001a 0x3c6f0803b0036 0xc4cb400f8096 0x54a00dc00f0096) (w 0x3c0a3403b8f72 0x6a04fce01011f 0x3400390f10026 0xc4f4858b013e)) (q (w 0x32ca04fc0cb001e 0x2964f6841d1a86 0x2944ed8c6b1625 0x23c00189e91a7a) (w 0x6c169809f0852 0x12c0038241001e 0xcec006815a801f 0x12c4cb89cd1302))) (q (q (w 0x3c4ed854f15fa 0x272c06c89e48037 0x23e007800d0096 0x308c0c1845b18cd) (w 0x438a04fc00f000e 0x14640bc8bc30826 0x176c62983ed1206 0x168c0d6809f1f22)) (q (w 0x1b8444e8851011e 0x3db4006800f0a8a 0xa32047c04b0bf6 0x1f3c3c384af00aa) (w 0x78c251852d10be 0x227c44b8c5303b6 0x196c820884f10d6 0x28d42ed90110226))))) (q (q (q (q (w 0x279446482d31936 0x23c6f089951396 0x32c120801b1eda 0x1b5200dc00d0096) (w 0x154c50f8d7f021e 0x4ec06540558202 0x29600d808f801a 0x237c49180170dc1)) (q (w 0x275c50e89a11ffe 0x12c120801b014a 0x373c03b4017801a 0x3a24538843b020e) (w 0x27c4007801b8dea 0x1de00b800d1412 0x308c04f80550c71 0x3dfa02ac00f001a))) (q (q (w 0x278204fc35b1616 0xcf404f8de1011e 0xd8402a896f033e 0x32c120899d13a6) (w 0x6c03b80170096 0xec3f1401b801e 0x62c0d38ba5199a 0x27344f682d306c2)) (q (w 0x5c03b801b132e 0x3c02580cb0482 0x15c044400f8006 0x265c4e6832705f2) (w 0x1f143968de11eba 0x1b8444e88a30f72 0x4c406580031eda 0x147c025800f16ce)))) (q (q (q (w 0x4244c040178482 0x12c00189f1132e 0x4c41208389001a 0x273200dc017001e) (w 0x13da00dc01b0006 0x2bc4c385190bb6 0x3db4709800b0212 0x2d9c006806d112a)) (q (w 0x423c12083890a9e 0x4c400d86ab0032 0x5e0258017001e 0x102c0a283d70731) (w 0x1f3c10285191672 0x225c00e80af0f72 0xdc437090a9113a 0x2d9c64d87e11bd6))) (q (q (w 0x151428280170096 0xc9c12083610712 0x66065800f0262 0xe240258f6d07d1) (w 0x25dc00781310482 0x3c098908f0037 0x76025800d1342 0x29dc5c0853512bd)) (q (w 0x90400c899d003a 0x3c098804b0196 0x762fd80148033 0x147c00781310032) (w 0x740984019802e 0x7600b851f001e 0xee4be832911f9 0x264c00781310482))))))) (q (q (q (q (q (q (w 0x6400689d70096 0xdc086818c80ab 0x15453b8c9b106a 0x264c4eb801d13a6) (w 0x3400382410032 0x22200bc0170096 0x42a43e2872d1b3a 0x273444e88a3064e)) (q (w 0x3db43708f5d132e 0x147c02580cb0006 0x90400b800f0262 0x6664d87e0802f) (w 0x178411b401d8482 0x39ac820877d107a 0x22dc15982ad09f6 0x22941d8898308ba))) (q (q (w 0x2d9c1b0801d1b3a 0x32c098908f0712 0x9040078007045a 0x6c006804b002e) (w 0x1c1168131211e 0x12c00b8241001e 0xec4c9401b801a 0x1c11681310036)) (q (w 0x340258017001e 0x1ac4ce401b8482 0x7666889970b9a 0x4dc635899509a6) (w 0xe2400d8b670196 0x266400781310482 0x12c00689a1002e 0x5c00e89988077)))) (q (q (q (w 0x6c635899509a6 0x12c00689a10196 0x3c098804b206e 0x2274370401d8076) (w 0xee120801d06c2 0x2d2400d86291525 0x7c427d80cb0b16 0xc9c01d87c51a6a)) (q (w 0x3c0988389003a 0x162c5c240558482 0x378403840578196 0x15c3ba85fd0186) (w 0x1c116801b16ce 0x13ec006804b002e 0xc9c01d87c51a6a 0x3c0988389003a))) (q (q (w 0x25ba02bc0550482 0x13ec02a80571bf6 0x12c1c48b671a0a 0x74120803b0f8a) (w 0x344201dc00f0262 0x4c41c4896b0032 0x904007801d06c2 0x6601d80cb002e)) (q (w 0x378400ec01513ed 0x6400189e90b9a 0x5c00781310076 0x4c4c9400f8036) (w 0x134c003834d0096 0x5c007800d13ae 0x26c4e5400d8196 0x3600d800f001a))))) (q (q (q (q (w 0x428c6f08b2b13c9 0x2f5c40f8ae9001a 0x3e6f0896701d2 0x15cc64686590bed) (w 0x2924740839513c6 0x209c3d687cb1bee 0xcd427d8bd7103e 0x25fc4b388c901d2)) (q (w 0x3c12082d90b16 0x327c006400f8262 0x3c00bc55b0027 0x32007c00d00b2) (w 0xa14039401980b2 0x2741ef82df17ae 0x2c1c619881f113e 0x3234595883d006e))) (q (q (w 0x90432d85db09f6 0x27944f088c90b16 0x428c00c89670037 0x9454c4019801a) (w 0x3c2d489670036 0x16400c851f001a 0x7145954019801a 0x13ec01b89e3041a)) (q (w 0x2794464858b0482 0x3c00c800d0d02 0x277a007c00d147a 0x3e0078017000e) (w 0x34007826f13b9 0x22ac4b4400f802e 0x5e214824113d2 0x3418f81fd07a5)))) (q (q (q (w 0x6e55d800c8033 0xee006854f193d 0x38640018023002d 0x18cc313862d0076) (w 0x1c0c003800f0036 0x153c0684017801a 0x3455d8c9f0c4e 0x1c0c00b81311a9a)) (q (w 0xc4ed4017801a 0x32007c00f002e 0x326c05940178e06 0xeac120804d130a) (w 0x25b44a5800f001a 0x28046aa84fb083a 0x266c4ff8fc313ea 0x5c001800f13d6))) (q (q (w 0x9bc4f54017800e 0xc0068017000e 0x4e2a28012802f 0x282464d8835184d) (w 0x3c120899d13ee 0x326c11d403b802e 0x3c12089a113f6 0x13670789988097)) (q (w 0x183c02090a312ed 0x326c41b9113184e 0x16e440f8b4915d2 0x3c221824109f6) (w 0x16a4011800d00b2 0x740098131002e 0x4c00784430262 0x2aec84480248083)))))) (q (q (q (q (q (w 0x256c0264055801a 0x15401d804b09a6 0x3402c82410082 0x4c2d48023001e) (w 0x428c4c0403b802e 0x27c444e884518ca 0x27bc0918a870dca 0x90464d836910d6)) (q (w 0x265c4f6800f001a 0x5e00180170076 0x26640038b551335 0x3c12088fd0cb6) (w 0x1174013403b8026 0x4c4bb800f130a 0x3d52013c03b000e 0x4e00980231c1a))) (q (q (w 0x4a01dc10b07a5 0x25b2009c00f09a6 0x266c4c2834100b2 0xbf4013800d0026) (w 0x2c7c84013801a 0x434c00b40138026 0x345778013004f 0x110c1174013802e)) (q (w 0xdc0138013001e 0x27ba009c007004e 0x3c4f880371736 0x81a00bc00713d6) (w 0x1c346608adb01da 0x11f2013c00d0026 0x215c1c983950f42 0x341d58c5714aa)))) (q (q (q (w 0x1492020c24105b2 0x2354372850306da 0x2ba481f883118ea 0x17400782411086) (w 0xe5415d404b801a 0x8cc11a8ff104ca 0x19f402587990f86 0x3e5c16c83350082)) (q (w 0x17412b80270262 0x27ac1d5824113de 0x1c4f68d430d26 0x1c346608981007e) (w 0x5c8698969001e 0x3200bc003001a 0x27a2013c0171d0e 0x27ac32d802716aa))) (q (q (w 0x2c003800f0006 0x81c7cb400b802e 0x27a44f68a4503e2 0x2d2c00180230852) (w 0x2c3868cc121a6 0x340078007002e 0x9040d280148007 0x94098802321a6)) (q (w 0x3bf454c870d1982 0x3c22182c10536 0x207a003c00d0006 0x8c0038f73207e) (w 0x9409882d921a6 0x3bf454c870d1982 0x3400182c10536 0x434c00e40078482))))) (q (q (q (q (w 0x1c3466080250262 0xb0414d8efd1532 0x34001800f0886 0x2c27d80068017) (w 0x1c2ed81e4800f 0x3bf428f8023001e 0x349c00c400b8006 0x260c103839f047a)) (q (w 0x2aec00a8adf0262 0x3c221800b0e06 0x3400980031dfa 0x41a2005c1110bf6) (w 0x27ec4fa83750516 0x110c38184fb15be 0x340018efd001e 0x2e00585fb000e))) (q (q (w 0x25b46e9828b12b5 0x1c0c02c8c9f15be 0x340018efd0886 0x3c0038a1d0bf6) (w 0x18e400d400b8016 0x110c2fd800b044a 0x1d2005c007001e 0x5600680031dfa)) (q (w 0x5e006826f0005 0x3bf44ff8eef001d 0x27dc0038a090006 0xea005c00b002e) (w 0xe7c6e78c6d02fe 0x23ac03d870315b6 0x5c003800d0c22 0x4c001800b078e)))) (q (q (q (w 0x5432f82408033 0x641e18aec8037 0x12400d81310033 0xf1c4b6800f0886) (w 0x280400b89f50016 0x3400980031dfa 0x27ec32f8a0c8037 0x904491867f143a)) (q (w 0x6c0038037002a 0x640988017001e 0x2c1e38049001a 0x3c22180130006) (w 0x1e16c8eac8007 0x2e7588cff0131 0x283c0a2813f03a5 0x3600188e31392))) (q (q (w 0xcdc007c68b0011 0x1c142ea40138cba 0x5e5128fb4802b 0x660018db9141d) (w 0x27f427d861b0ae5 0x2dec4f9401b8006 0x7600189fd13ce 0x26dc4fe8b6d1391)) (q (w 0x3d444ec40238006 0x960018ddf136e 0x2c1a005c00b1e09 0x2ba47bd402789f6) (w 0xea428b403796ca 0x1dec2ba403b80f6 0x13ec05180a10eee 0xc31a40419a76)))))))) (q (q (q (q (w 0x1360018a0a8097 0x268a02ac00312e9 0xc4f940578006 0x17600189fc80b3) (w 0x2842035c00313cd 0xc4db406d8006 0x1ce0018a0e80e3 0x238a03ac00313b1)) (q (w 0xc50240778006 0x23e001898c8113 0x1c4a04dc0031c89 0xc774409f8006) (w 0x28e0018a128143 0x3fba052c0032025 0xc31b40ab8006 0x2de00190fc8163))) (q (q (w 0x114a061c0030379 0xc6d840c58006 0x32e0018494818f 0x75a068c00305fd) (w 0xc2df40d98006 0x3b6001863a81cf 0x1862079c0030c35 0xc50a41098006)) (q (w 0x43600186428217 0x45a07ec00301f9 0x1f7413640038006 0x18e031808e821f) (w 0x16208ac1810779 0x3f640264117901e 0x4a62ce84b08237 0x91a081c7090205)))) (q (q (q (w 0x1c1c23d412b8e0e 0x7e00f85de825f 0x24a098c0210bd1 0x841fa40938c56) (w 0x4de05f83808043 0x2e209dc70902cd 0x155427340b989ea 0x5061928e58827b)) (q (w 0x120a3d10f03b1 0x165c03040058a8e 0x53604082cc80c3 0x7d20a9c70502c1) (w 0x64c03040018002 0x56e723840c80c3 0x35d20a9c54902a5 0x220b0c397053e))) (q (q (w 0x59e2a4859b1836 0x3cfa0b9c6230911 0x3e520bbc325020e 0x52a0bcc1fb202a) (w 0xcc02b414b8a9a 0x178c33d8aaa82f7 0x5c40e9857a82fb 0x95435e82e10322)) (w 0xd5c1d883b304c2 0x5c61c6814306b2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,108210888596563415215185955),(1,29910064061740436208016516541923647538),(2,118211795656857),(3,29621708139352918277414934),(4,13825851550),(5,968391030759399577),(6,540473189923569691),(7,132507191853214),(8,819744752983539863),(9,9445818456958974804126),(10,8892344075504718577824),(11,209464146173993),(12,65978080133162),(13,1558368630734782538),(14,7896161336627907362919),(15,22971509232241996432949276),(16,14499451614501533876242),(17,64684246648838611758989394),(18,105565331324985),(19,59380205281330),(20,3416122),(21,72846082634994611509248153),(22,1022658461473636684649176801284),(23,1040449724912836761),(24,127008694264009),(25,121),(26,8302007711304795758728),(27,12886376569),(28,905329640121639065),(29,7969952816527339593890),(30,3800470683630535516210),(32,1540284954939416595),(33,34155954870288906912718852),(35,11275534473),(36,13423018121),(37,131957033582792),(38,15436021862),(39,7342504655975492651341345422802948),(40,77380144857966262361792681),(42,10201530392),(43,12080578612),(44,14228062292),(45,954862638013374616),(46,14362280022),(47,1540278907021025305),(48,15975272216738140512281),(49,98967321255976),(52,13691617436),(53,13422755912),(54,16107110512),(55,8892371098750475042984),(56,12214796342),(57,983146),(58,12885884992),(59,983045),(60,208914457518133),(61,959373385405841557),(62,8744797139563191902377),(63,959378883769442473),(65,633897843965299307398567567519),(66,4683635666090844513358204062340104810030891012),(67,5192853996842433345650158764015768),(68,15033368672),(69,31133049957880832020783129),(70,1040455223410860239),(71,11275272232),(72,1013430876867403929),(73,72846303955395498699202713),(74,11437274092115052650518),(75,104465886945443),(76,117110136406169),(77,105556941905961),(78,62129655373899),(79,8855509135252101005502),(80,208923316879480),(81,105565330546741),(82,113262651236472),(83,29621892593281207156228121),(84,633897843965195710862101749937),(85,93700237342128774675128361),(86,873787398487720084),(88,594280739766361240182206038168),(89,8437759726030460957907546412490777),(91,116561655300165),(92,1558304301251207245),(95,1085491218207924405),(96,77380144848953016598470849),(97,810713910872571924),(98,1612420623429992486),(99,983139),(100,1085491218744877209),(101,36270652577777240387076114),(102,8892371098751414640823),(103,1630362445917511759),(104,69823731224007185722966166),(105,8117540287062857719961),(108,12214796339),(109,14610325754071686414408),(110,77379554490087315307069596),(115,8228216231411001270392),(117,1085494518890373279),(118,1860086709716009042),(119,194069507227668),(120,132504104591520),(121,123159664590943),(122,46528618602528232640816538807477411848),(123,11806208974138999439391),(124,886396200846194710691126198302),(125,4169428076504317124658),(126,15385539386572647751730),(127,71939609554650231502864546),(129,1013416031648350367),(130,968380584794800279),(132,100067639099449),(133,105565331554361),(134,100067638591545),(135,1085494516071604382),(137,7584145444),(138,105016045346968),(139,954863188640956473),(141,1035933479491911737),(145,109),(146,1040449723704877209),(148,123709487833241),(149,1085491218744877225),(150,130306625151181),(151,1085489568940482713),(152,3136257265096450080786),(153,968391031363322009),(155,8892199938873548415128),(157,8855450571411897516185),(158,1013427027637010588),(160,8781690628808847376534),(163,1966138),(165,72543851180094803781353625),(166,633897843965195710861967425695),(167,436884901942714393),(168,1013427026294808729),(169,72846082634999010763915416),(170,77380107905919775720145053),(171,15975150601404246343700),(172,111607678746706),(173,77379554458560468312654007),(174,14021128836866808160309),(176,118209782341785),(179,1013428127148654750),(181,127007418933401),(182,7859182270745813516441),(183,8892344070555104092313),(184,57495601966229465872865800443845140484),(185,1085494517279678630),(186,8117540287063461896354),(187,7969961814379403165847),(188,264950300829736369017030254614),(189,1474612),(190,1612347497383583817),(194,873803341943267476),(202,240188779555092749632015687705),(203,8117540287063193460898),(208,5192893613644031857899049514680472),(212,633898146159892248105363890328),(213,549710364621923990207819096215),(214,13825990839),(215,1013428677844066463),(217,14647012061241271402500),(218,1008894837821505688),(219,127007083389097),(220,118210990366873),(225,1085494516742864991),(229,130869835760325128897200163),(231,788225053687054499),(233,32341532884479464037302276),(236,983098),(246,8892235973167320187033),(252,188022327074841),(259,12953510054),(260,12027664488512367419461),(263,255037713608641146354984435716),(264,292768064397877273),(266,100617059328150),(267,3615985224644492148761),(270,819750800968704162),(271,1035923583082487970),(280,1085491218207924393),(287,508967238280945737),(292,8560113508450185797768),(301,103366241132713),(305,34156213169747982433894404),(307,59380540809289),(309,12953509927),(310,1085498367583641769),(312,15680214383551335211049),(313,72544109330914749023830152),(315,3568500364134485082983524328868943007387467801),(319,574473698879455158262861996185),(322,1914091971288031279),(327,72846082639509208333557920),(337,217709678354478),(348,1860040527677186083),(349,33852800929542432855785502),(351,9445818460806795616425),(369,1747458785141817348),(396,11990861072357764194370),(402,14967038126),(409,1085491219281592478),(411,1153054010188095678),(412,118210453495961),(420,1013427027637084332),(421,1085491219684376751),(425,33232992071858109055844305624621195289),(430,227054654545955),(439,118210252169375),(443,193520556580895),(445,8120606749),(450,77380144794892226870501528),(455,12064548968361020137538),(459,118209782268057),(461,1603340848153141321),(477,77380144848953015792959657),(479,132506654990537),(484,59380205264946),(512,1769956437951479812),(513,104465886879903),(516,8117540287063193460908),(519,1783467236833591300),(529,12027664488512367419458),(534,193521630584911),(536,213860246470686),(549,1035923583082487973),(550,217708537167902),(552,59157542643819236825736690549699870724),(554,215509513912350),(555,77380144857966264375058601),(562,212949263467218831025440440324),(572,8781690628811464974505),(582,1751936541212688388),(583,552186547411564999231512174728),(584,8892402627248012320951),(588,59379332644884),(593,13578415989046484197455),(598,1787965338231652356),(599,25088088714816723129425924),(602,42539961376466268848423338602996957336),(604,427412432859333708665878816354712972050436),(606,1769950939722170372),(618,12396644407632502292552),(621,7932973750639003910292),(630,1531270608053313561),(631,8191322756459869184150),(632,1080987069898670284),(633,8120655925),(635,13221372002),(650,186922815889485),(656,1085494518219448521),(657,106397868842561389873135648),(658,2804202359321729925138),(662,218258628427780),(677,8121049148),(683,8376907545761727842981900181790724),(690,22972025808632253532823556),(693,1044962122109862046),(694,1013428677709832349),(695,264941837943098627300719214596),(703,1765453939111059511),(705,7181082669),(706,65139311478969251879665820135684841518),(721,118211795869897),(729,1022656044101626310457158811652),(731,11437247068867953737750),(733,8892344059559652229273),(734,279798025736176287515788148740),(736,127254089670633744251674628),(738,188186230592479744849797677060),(740,1585320400517603353),(743,23576045938027306682605586),(748,1071983719337189542),(763,32341532893492160984481796),(776,1040449173949014168),(782,886437914210967282435471761506),(798,1085498366979743927),(799,13577312604388663500847),(800,380),(810,195720251088973),(814,1085498367181250750),(820,1966317),(822,1941661),(848,864791744574849173),(858,132506655056073),(864,1153027619291390105),(917,23958560836),(918,3547457),(923,22817710100),(927,15495535255487798001684),(938,123709890928812),(942,12101528036446701166600),(943,3252503),(947,3449113),(954,231453774987314),(956,3514711),(958,486424497843789850),(963,3383643),(973,3449129),(976,3547433),(982,3416411),(985,229254751731762),(994,3449143),(999,3383611),(1010,1459212463790161989),(1015,3252549),(1019,3252551),(1023,3449161),(1024,3481929),(1034,3449173),(1040,231453506592790),(1053,3514721),(1054,59379936804938),(1057,3416421),(1058,3449189),(1059,972895730301165742),(1064,3449191),(1069,3416427),(1071,3481963),(1076,1634868794525319216),(1083,227055728476210),(1084,1008905833139126424),(1100,66527701729336),(1101,96717644530287597978984473),(1128,1535780805556051993),(1130,195719647043657),(1138,15906611389),(1141,99517077930132),(1148,3984766966688788135956),(1155,8265114239653071323292),(1163,569519823581780690123967758488),(1165,130305819582628),(1171,131405465313438),(1175,8560099994902725992584),(1177,8560194570494699405465),(1185,104465886994601),(1195,4381532852685363513194407154344072),(1293,99517145047188),(1305,208914457567285),(1306,208914793111605),(1309,195720318345284),(1311,1612350796187099174),(1317,3481957),(1321,2941239),(1322,272379151208766884959312298022),(1323,3615953696699328118806),(1324,77380144857966264442167465),(1327,195720318378052),(1329,819754098429468729),(1330,199018987479114),(1331,122608902586519),(1332,1630365194897940522),(1333,131407143297182),(1338,15101321390),(1341,963870936712634520),(1342,195720318345252),(1344,3383655),(1350,65289890285396626838331528),(1357,108211478892380371997573199),(1374,3416405),(1381,27918278712),(1385,123709488275606),(1389,12953510038),(1396,3416445),(1402,25501900859),(1404,9445818439365110866080),(1411,59380205240370),(1415,2793532),(1420,196819494158374),(1429,3113073),(1434,23892639749),(1435,190222021877786),(1439,208914793111611),(1443,3383639),(1444,3449175),(1451,3481969),(1465,1040449724912951449),(1478,72846340961485183151268008),(1479,8560329682332281020552),(1483,486445390309769289),(1487,2924652),(1488,7248633924),(1493,66526158192660),(1498,3416171),(1503,28253528132),(1504,1603343596931948585),(1512,1153027620096893104),(1515,188022998622230),(1519,8302034751047790502041),(1520,1603343596932210761),(1526,195728505659460),(1529,1477228511432826888),(1530,508965588677959753),(1531,13577312604388260913200),(1539,486442641329111076),(1543,1044962120432017571),(1546,25502294123),(1547,3440748),(1550,186922815889428),(1554,193520556761168),(1555,1585329197751656521),(1561,62129789788230),(1563,1585320401457127449),(1570,1884259),(1574,1612349146650828835),(1577,7584104516),(1578,33249260510079333622497321),(1579,13208364209366475661353),(1584,991345),(1586,1603340847884443689),(1588,12987016787980630630425),(1590,963877533245440151),(1593,819742003801809045),(1594,23891632164),(1597,53332622671904),(1599,968391031027605652),(1609,67103352950425747769720981),(1612,1040453574143418569),(1613,27984879669),(1617,62129789829200),(1618,1585320401456848921),(1620,13577312604387119996969),(1645,127006345191593),(1647,13355951675504417628234),(1648,508967238280642608),(1663,121508921319589),(1664,77379775864512703039332510),(1665,7969898756287098986644),(1668,9445818463007429746864),(1669,8523364136590689722526),(1671,7969898756287098986646),(1680,1008928922883293336),(1683,117110941851805),(1693,188022797295638),(1698,186922681647181),(1710,103915929772194),(1727,999917878961954969),(1728,999917329071923353),(1733,208914457567291),(1735,231452902572100),(1737,1603340845535633449),(1743,1540282755446382614),(1758,103366241099939),(1767,15503646895),(1783,195719982325801),(1790,2892123),(1800,1657386792662163504),(1801,270246767524986900),(1802,20871389243),(1803,990910129817329860),(1812,1612349146650714147),(1815,11584834534455803854867),(1817,10920972421984172711944),(1825,1013427025690697876),(1827,123709488029849),(1830,1878059875398467634),(1847,190221820534810),(1855,1085494518689046718),(1861,486442641329258546),(1863,113262651236535),(1864,15532644931812305838116),(1865,11806208971939439157273),(1869,132506654793897),(1871,170980635459634),(1872,231453775028274),(1873,209464213651524),(1880,117110606307481),(1883,209463542431794),(1887,508966138031095881),(1891,855784545655709849),(1900,64987621995568111633637529),(1901,1585320400517308441),(1902,229253879316530),(1905,544994932499611701),(1906,999917328266420377),(1909,34156102471260893316792361),(1912,486422848576331802),(1914,1040449725718405294),(1915,127006546518185),(1916,860287595661549730),(1917,968391031027835033),(1931,1612347497383321641),(1937,13758865588),(1944,1612349146919657510),(1950,811066),(1952,67103352950426298599358622),(1961,34156102471260893585268777),(1963,7933005284634569138334),(1984,111225344855154132972478505),(1986,9445818463006825767088),(1999,68010268698602297355673789),(2003,810731503931039785),(2006,4169459615995359879209),(2012,10920724719606218121224),(2014,9445746381770938777753),(2018,968380585264734377),(2021,186926976655445),(2023,1860040527677186101),(2024,196825936879654),(2026,106115154436265),(2029,851275448671584392),(2030,186922681393172),(2034,9445818460807668277424),(2041,1153052361390301359),(2042,132506050896047),(2056,508963387104264239),(2060,878301993499820183),(2061,878306942912757911),(2062,23892107371),(2069,873797844787806359),(2074,1715930288813129778),(2081,1612347497383387183),(2084,1585320400987365407),(2088,190221216464922),(2092,199567937781810),(2102,242665567619439934396298649652),(2160,8892375578158967365768),(2162,1040442578087477443),(2164,15385080012813586194474),(2172,9445800431014116835504),(2177,58829577011277),(2182,7416352313939464470549),(2184,132506654679203),(2195,96717644530287048156061721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475980 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x5fe039864f00d9 0x18f438380bf0351 0x9b404741818672 0x28e02b80a30136) (w 0x60e03a8c370111 0x1520c5c1cb10ad 0x7fc0e5418d8682 0x6462ee825503b6)) (q (w 0x3be27a80ef186d 0x35fc29c8ee50355 0x68e46885068327 0x6962b98dfd0b5d) (w 0x3cc035803d00b9 0x1a440d6809e807b 0x4040c984ef042a 0x39c6c0409f8aa2))) (q (q (w 0x178c20e8a5681cf 0x64e19580548203 0xd2a0d3c7050df9 0x10e41f541a9835a) (w 0x6f615c85b28357 0x6b408a84e30029 0xb941a18062822b 0x124c25b84f0838b)) (q (w 0x10cc64c804708c6 0x11e2a18e171df6 0x24a0e3c4651631 0xb24150827f0d0a) (w 0x174a049c1ed0c62 0x152a09ac135091e 0x263c08689a506d2 0x342400741c980e2)))) (q (q (q (w 0x3e38382c914b2 0x72e161827d1f79 0x5ea0e6c5511a1d 0x5720ebc1c9065a) (w 0x44320aec84315d2 0x13ec6cf850901be 0x2240798ebe83bb 0x15a0f2c06b00da)) (q (w 0x64e0e48a630326 0x9320f4c12d120d 0x114318892f04f6 0x9e013805c83db) (w 0x19b4013854703d1 0x15c168864b018e 0x7b405b83ed0392 0x64c334810b0592))) (q (q (w 0x34c03441e98212 0x15640e5828f11ca 0x7a438881b10b76 0xb240f683ed016e) (w 0x4240c986690216 0x34c5d0810c81a7 0x12e2069c1d70c96 0x3bc41ca8fcf0a06)) (q (w 0x23540ed83f10aca 0x31d452f85830ce6 0x1dc0e4810d018e 0x2274422806b06d2) (w 0x196c03c88970f9e 0x75c02b81d900da 0x9540068ef08397 0x641c38a650b06))))) (q (q (q (q (w 0x6c438483d3021a 0x338411f82a70112 0xda40c9810b0396 0x1e444f885f00d6) (w 0x15c0ec806d0cb6 0x804107407983ae 0x72e62686030c02 0x154402289570399)) (q (w 0x31c01341cd82ca 0x140c0f881c683d3 0x76c58383dd0486 0x176c51d84a303a2) (w 0x4cc02682bd0226 0x2d5c0f4851f005e 0x227444f884510a2 0x1dc085865b1656))) (q (q (w 0x1b40e4805705a2 0x42403c80450886 0x242099c1d70326 0x158c0d88d03039a) (w 0x16842728bde8123 0x4d454681650b0e 0x158c3848d030122 0x212048c0450362)) (q (w 0x2af440a8b47106a 0x207c0ee40859022 0x1b8463d8ae9031e 0x3cc042873705e6) (w 0x1dc08883ab00ba 0x22408b806d00ae 0x1e40eb81330122 0x21608581090326)))) (q (q (q (w 0x147c01780430099 0x45c0488089010a 0x42c03680790266 0x75c03b81930212) (w 0x1c1c028402f8392 0xbc06981930126 0x12e2028c1090216 0x1f3c0c885030a02)) (q (w 0x225c45183950eea 0x5f43728003113a 0x13464d8369109e 0x3c0ec8625018e) (w 0x1c1c360810d0246 0x34c0c9805100d6 0x75c02b82d100ee 0x42c01782c90392))) (q (q (w 0x36f403d40038212 0x9143188048801f 0x38bc065402f8486 0x13c239800d06ca) (w 0x191c129864500ee 0x1460ec80730246 0x1e602c8b9700d5 0x1dc322856f0c8d)) (q (w 0x38a406540858246 0x954874884e8123 0x24609180cb0122 0x29ea049c58f08a9) (w 0x12c12640d38416 0x6140a441098092 0x101c0828fc5015a 0x1960328a1b0a36)))))) (q (q (q (q (q (w 0x1a2056cc3700a9 0x14b4226406982ea 0x163c2c68276821b 0x4ce2248a5e822f) (w 0x1a8a09ac2d50365 0x202417184d50b7a 0x15941518e6e8293 0x14fa0b2c3f7095a)) (q (w 0x17d20bac1f11fa2 0x6162ee865703be 0x39bc607813909b5 0x1eb40d586230866) (w 0x20d41f680b708da 0x60c0d181a5015e 0x13d403a819f01de 0x1132077c08900b2))) (q (q (w 0x3dc0a4402d805a 0x4c424682b306c6 0x6b44a140f787ee 0x24a09cc59f14ea) (w 0x16f443440938b1a 0x205439f4149809e 0x13d409f84ed017a 0xddc2168148817b)) (q (w 0x155c2c7804e8293 0x52441a883310b6 0xc9404f414989ea 0xd9405e805502c2) (w 0x19c48818149033a 0x1b403a807700e6 0x13d45cb806b0bb6 0x76204fc089009a)))) (q (q (q (w 0x416432340bd85a6 0x58422583968293 0x60e13285c482c3 0x12bc0e980930aed) (w 0x24e2808503097a 0x15fc15d8fb90979 0x4320c7c3950726 0xc4c0fb81f301ca)) (q (w 0x140c16c818f0622 0x3f3c0ec40e58a02 0xb243128b8e821b 0x221c5da89ee831f) (w 0x48c77189bc8323 0x326c79e87b28327 0x644361419d9596 0x48c17788988323))) (q (q (w 0x5ec27a819d1756 0x6740c98996833b 0xb9c5878fdc8327 0x152c4b841a385d6) (w 0xd7c6ae8933034b 0x1c1c1cf8bd1012e 0x7141a286310592 0x64c01b800302f6)) (q (w 0x43c1ce8ec68327 0x43e0c780490426 0x68c76e84511375 0x2af464d8801166a) (w 0xdec443888d1086 0x5ec0e2810f0d86 0x67401b80030326 0x2f41e4410f8322))))) (q (q (q (q (w 0x16402b8123018e 0x2682087c10f031f 0x13cc0a3419198c2 0x43e0878191028f) (w 0x6461bc81e31d21 0x63a086c0c70219 0x1c1c22b410f821e 0x166c64c418f8d06)) (q (w 0x221c64d80288327 0x56a014c17b0d8a 0x23e20adc1ad09c6 0x384a0cec519015e) (w 0x2ee1b482d30176 0xfc429681350ee9 0x17d42f9840f03b6 0x1ac05d884511aa))) (q (q (w 0x67463f854300aa 0x7640618369015e 0x2c1c27d805d00ee 0xfb402b8191017a) (w 0x227442281230be6 0xa408780c70c82 0xf6c18c87e48053 0xccc04340bb8902)) (q (w 0x4c2a081ae810f 0x6c40788a748027 0x4a401540c3825e 0x19bc0b481ca8057) (w 0x4a619b86fd0012 0x10ac2178e8f1f89 0x1b047c285a6826b 0xb243838339025e)))) (q (q (q (w 0x3c8c87c81a5025f 0x7141648bd106be 0xe7c383817b068a 0x6d20b4c0290006) (w 0x57c87c812f0806 0xb245e883d31e46 0x22744228c65011e 0x48c0ec83690dca)) (q (w 0x1c1c1cf8169009a 0x646014800302f6 0x1540738ea100b9 0x2f4047833d113a) (w 0xdc04d80750c82 0xc0878c450322 0x6320c8c17b0052 0x8c40618063038a))) (q (q (w 0x30e0bd80290006 0x225c519419d8322 0x391c02e84fb1f9e 0x76419e85e300aa) (w 0x46c03a80730246 0x5ec0c8819d006e 0x1b9208dc0290006 0x48c0ec8369002e)) (q (w 0x18c0b4805700e6 0xa4001811b1d36 0xdc34180a2802f 0x46c0148017006f) (w 0x3e9c0c68056802f 0xdc061801680c7 0x43a00bc0290236 0xde1cf8fc51db2))))))) (q (q (q (q (q (q (w 0x28e0bd8017028d 0x3fca061cfd5108d 0x14dc041800914d6 0x1c242cd8541011a) (w 0x1740fc8054811b 0x51e1538bf68237 0x3f142a181350185 0x30e0148003073e)) (q (w 0x30c03581470211 0x43c0148003006e 0x78404781d10cb6 0x5c036804d0226) (w 0x21da01bc0a300ae 0x21ac01b805d09f6 0x44c0ae889705d2 0x15c2ed865b1656))) (q (q (w 0x13400b802900da 0x23a01bc0a30112 0x28c19c80631dee 0x2ea061c0290006) (w 0x23c5e08d93013a 0x196c087850500ae 0x309c77b801700da 0x20ec061805d0036)) (q (w 0x225c45088450f0e 0xc0368b2b113a 0x28c04480170052 0x9ac51f4037806e) (w 0x213c039806d009a 0x5c02b81d91936 0x27601480030146 0x166c2a081af1e81)))) (q (q (q (w 0x23c09d80628177 0xc01b809d1dee 0xde00b80a30052 0xcf404780e700a9) (w 0x1d40bd80290136 0x18e08780370146 0x1cc05e90350141 0x13ec026817b002e)) (q (w 0x18e051806300ba 0x18c01b810b0051 0x17427d810c80c7 0x4940368a35112e) (w 0xc03a833d00aa 0x15c014809b011e 0xdc00b80630146 0x26200bc2e50007))) (q (q (w 0x3a014c00302c2 0x14dc26e84351f3e 0x166c004857d00ca 0x15040d78fd500fe) (w 0x1d54034400f8006 0xde00181eb03ce 0x4bc03f81270259 0x2fc383813715f2)) (q (w 0x15e0018adb073e 0x19bc31e8181122d 0x2640f883851e62 0xc383839f040e) (w 0x1961b686e480c7 0x6040838337124d 0x1c1c1cf820715b6 0x1400140698006))))) (q (q (q (q (w 0x324c00888ea800b 0x3741bf82c70206 0x5bc383859b15a6 0x26e001856d017e) (w 0x1c1c060827b0605 0xc2b6813d06fe 0x26e2a0809a813b 0xae0d880f10055)) (q (w 0x10d480c81a9010d 0x14dc30e84b5030e 0x1c142cd854115a6 0x3ac413c8e42810f) (w 0x28600180d50132 0x28e0d08549035d 0x2f62cd870502a6 0x4e382815b0025))) (q (q (w 0x87c225806300b5 0xc3838207070a 0x3484040812880b7 0x1c1c6938af9036a) (w 0x163c0ca40638006 0x3060d8814a8103 0x373c0c48a670ad5 0x30e3418adb0c7a)) (q (w 0xa06ac21302e5 0x1f40c7407f80fe 0xe1c0e1407d8006 0x81c0a68d0081cf) (w 0x10ec07f40f1873e 0x3fd40a080090022 0x1a0c2cd865d0056 0xae00180eb017e)))) (q (q (q (w 0x3c2075c6830921 0x3bdc078c0030e12 0x2e005800281ff 0x79c09e82c5005d) (w 0x15540cb856d0416 0xa017c00302a2 0x5b4001410382a2 0xd440e990508213)) (q (w 0x42e1b582e105be 0x7444088fcb0615 0x4360018c0710ee 0x42c0988d8f1059) (w 0xdac08682e105be 0x13d403286e506be 0x4361df816a8217 0x25c4a18177063d))) (q (q (w 0xa04bc5a3035a 0xdfc001410f83d6 0x49618380028227 0xa093c3050005) (w 0x5c1a741298612 0x35e06b8002825b 0xa097cefb0005 0xc0c00141319236)) (q (w 0x4ee12d8002826b 0x41b20a0d02b0005 0x43840014147802e 0x5e00b801e8297) (w 0xa00fc0390005 0x15b400140398812 0x54643c8002829b 0xa09bc1370005)))))) (q (q (q (q (q (w 0x26400140a98152 0x1ee03d80028133 0xa0a9c2490005 0xd2400140bf817e) (w 0x5760b7800282b7 0xa01dc03b0005 0x11c00141618302 0x11e01980768007)) (q (w 0x2aa03bc03300f1 0xcc04780291c2a 0x1e67518d8a8053 0x2be2055c35f0251) (w 0x20b42b9412982a2 0x54674587750fca 0x75400082550315 0x1fbc3fb81510a5a))) (q (q (w 0x7ec19a8081089a 0x16242d28129011e 0x19bc33d867d0dfa 0x13403985e30246) (w 0x1c40ec851f0e0e 0x154282806901b2 0x2942218089000a 0x601980470b46)) (q (w 0x1fc0338fe50071 0x24201cc2c90c62 0x14041c9885b019e 0x295442780810a06) (w 0x7ec62b833518aa 0x150c0008039011e 0x13403985e30246 0x36403881d90e0e)))) (q (q (q (w 0x224002805500d2 0x48c58340018066 0x36402680730bc6 0x5d201cc03300d2) (w 0x744092824318e6 0x18c63a83a30df2 0x2ed444e884f108a 0x1cc2f181230dba)) (q (w 0x14024806900e2 0xb24026800100d6 0xcc02380390a06 0x37bc3ae80e48073) (w 0x21143cd87c50ffe 0xcd436e8b07113a 0xe40478047007e 0x1a4c044800100d6))) (q (q (w 0x13403985e30246 0x36403881d90756 0xcc002805500d2 0x53403380dc8003) (w 0x26c2a0859b00fe 0x162000c7070002 0x1a406c80010792 0x13403985e30246)) (q (w 0x7c01e40018066 0x178c02b80d90046 0x17427d804d00e6 0x16019800101e6) (w 0x37c42a87791a75 0x1cc56d810900b6 0x1400080f300ba 0x6a01cc033009a))))) (q (q (q (q (w 0x77c0ea8b37001a 0x3643ba8c07105a 0x22402e84fb0246 0x23c01c800d8066) (w 0x13403985e3000a 0x8a002c0330002 0x1cc2f1801f026e 0x74079805d09f6)) (q (w 0x4091804d000a 0x208444e401f8066 0x3456d810b01be 0x174091807303b2) (w 0x23c019804701e6 0x178c0028059003e 0xcc000804d00e6 0x1ac06c8100800b))) (q (q (w 0x13ec039804d0256 0x2fc038805501d2 0xcc000805d000a 0x1ac2aa809c801b) (w 0x154006808f0116 0x17427d804d02ba 0x1405f80710002 0x3a7c2db400d8066)) (q (w 0xcc03881d901b2 0x23c07481fb066a 0x74064812b00aa 0x1405f8071001a) (w 0x48c000805d09f6 0xcc02680730bc6 0x162a180968003 0x14fc03d84350359)))) (q (q (q (w 0x3f6c06f820b063e 0x58c05783830232 0x16240e88135024a 0x172463d8c750266) (w 0x67c002806b0092 0x2114039800b00aa 0x228441d889d0ece 0xd9c09180890dba)) (q (w 0xcc000807503b2 0x8ac3af80f48017 0x449c44d8171089a 0xa463a8055068e) (w 0x211428f800b011e 0x1e1c3e7889d0ece 0x33c451872d112e 0x22436e889f10be))) (q (q (w 0xc34091804d00e6 0x403a81d906ce 0x32a005c033008e 0xd740a181450cfa) (w 0x13ec59b855708ea 0x2c02e80f30036 0x225c3c385e303b2 0x1b7444f885f019e)) (q (w 0x48c02680730112 0x24a005c0470066 0x4fc128825504a6 0xd9c1c4877d06aa) (w 0x178c0ec80d901da 0x33c44b87870f9e 0x13436e889f10be 0x224019804700e2)))))))) (q (q (q (q (q (q (q (w 0x1cc09180750066 0x2e01980010016 0x13c404867d0861 0x13b46a283770a46) (w 0x178c3498055033e 0x20ec44e881500ea 0x227c42f80cf1142 0x99c27a80730dba)) (q (w 0x224000800b00b2 0xcc0238123009a 0x1740798146801b 0x178c0ec800d0372) (w 0x99c035807500e6 0x224000800b00b2 0x360198123009a 0x108c33e82010c15))) (q (q (w 0x11d425e87f50b0a 0x2274428883d0172 0x228441d88970f0e 0x1b7444f885f019e) (w 0xf2416e82db09ea 0x2fb200dc0470bc6 0x163c63a9043005a 0x1d4349851f0036)) (q (w 0x22744288845112e 0x1b7444f885f019e 0x16413384f500e6 0x13404480010016) (w 0x11c00680710246 0x170406d401b8066 0x6c02e8515184a 0x13d4133800d00e2)))) (q (q (q (w 0x20ec067800b00b2 0x227c450881510be 0x48c34986dd113a 0x22402680730bc6) (w 0x222005c033008e 0x3601980f3015a 0x25200dc0a10015 0x1c4012808714a6)) (q (w 0x37c00d80bd0026 0x13403985e315a6 0x2c0ec800100ea 0x28c03b40138066) (w 0x13d444b80ed1c8e 0x48c00980590dbe 0x166c02680730bc6 0x2c38281d906ce))) (q (q (w 0x4e019800100ea 0x2a04030817d01f1 0x301c420884b05be 0x107427d85e318ea) (w 0x54352814a803f 0x4543508383034e 0x74409a812502c6 0xbc0358049003e)) (q (w 0x1cc02682250272 0x2c00080750246 0x6c02a801300ba 0x7e01981d9061a) (w 0xeec035841d01f1 0x15f408782c50262 0x1c14112801f0eaa 0x2274428830d0016))))) (q (q (q (q (w 0x18427d889706ba 0x154009805d1146 0x227c42f80cf0036 0x1d40ec83670dca) (w 0x48c02680730002 0x6640ab401f8066 0x146401080af027e 0x1ac1f684550aaa)) (q (w 0x9c40598a5f1e2e 0xb84067801f011e 0x1dd442f835d00c2 0x228c574884510a2) (w 0x1b9444e889f112e 0x48c34981d906ce 0x1d402680730bc6 0x13ec00585a90002))) (q (q (w 0x6c02a801300ba 0x1c0ec401f8066 0x6c012805501d2 0x17427d800100ea) (w 0x13403985e30026 0x1e019801f00e2 0x195478b82e102c9 0x9c43c3835d14be)) (q (w 0x225c42288510eea 0xd9c372889d113e 0x76402384fb0bc6 0x1340398123011e) (w 0x6e019805900ea 0x33fc1c1815f0029 0x2bc0928127021e 0x1d40ec83670932)))) (q (q (q (w 0x18c427582bf14ea 0x74000805d0036 0x4c091804d00b2 0xcc0058705000e) (w 0x1e3958bec8003 0x2274422901d0131 0xcc09180730dba 0x86463681408017)) (q (w 0x58456d82070312 0x434181370c7a 0x1d9c39681168027 0x67c44e88a318f6) (w 0x22436e808f00d6 0x147c0758e9b0a42 0xc3409180550002 0x2c009807506ce))) (q (q (w 0x15e200ac03303b2 0x6640278e330bee 0x6e0238347023e 0x8442ba838b0545) (w 0x6c07184ad0a4a 0x17d446a81d50aca 0x9c4035803f17e6 0x3a6c047806f068e)) (q (w 0x1e1c41d8061001a 0x1d9c3cd87ff10be 0x225c45088a3108a 0x457a889d113e) (w 0x31c091807300aa 0x2c009807503b2 0x11c00a805d09f6 0x3cc10b40138066)))))) (q (q (q (q (q (w 0xcc038805500ba 0x17d40e88124802b 0x6e01980c70246 0x76091807b173e) (w 0x7e06b8d2107a5 0x8cc37281d10155 0x212c52587a1113e 0xa5c73f801f0036)) (q (w 0x17640f88ef9043a 0x1ad4035803f003a 0x31c0918683002a 0x23c19a80d90e0e) (w 0x4c038800100fa 0x76019800b00aa 0x13ec05380e70045 0x7400fc02b00ba))) (q (q (w 0x1f406c808f066a 0x31c00580550002 0x76019801300e2 0x86044814f03b1) (w 0x7403a807100aa 0x8e01980130016 0x2b4c32e901b0075 0x29c02e81930a82)) (q (w 0x8c0ec80d90712 0x15400e8075004a 0x31c00086830016 0x76019801300e2) (w 0x484070819b0a49 0x235405783f1023a 0x1d9c00d85f514be 0xcd40918073108a)))) (q (q (q (w 0x1ac01f808900e2 0x4c06c80150d6a 0x23c0058055018e 0xcc000801d2222) (w 0x36400f8123182e 0x44440478335018e 0x4c0388001003a 0x56019800b00aa)) (q (w 0x6e019802100e9 0x2b4c32e81870021 0x3641c480a700ba 0x5403a801b03b2) (w 0x74888808f066a 0x1a0c063801300e2 0xcc000800b00aa 0x36475b8af48017))) (q (q (w 0x4601980c703b2 0x48c005839b00b1 0x4e0198073108a 0x4c03586230185) (w 0x48c00086dd113a 0x2e3408240138066 0x303c077858901a2 0x2dcc066843300aa)) (q (w 0x406a86230016 0x3200ac0330026 0x20ec0378001021a 0x35403a86dd1142) (w 0x4c00a80330002 0x2efc44e40018246 0x405b80590dba 0x6019800b0246))))) (q (q (q (q (w 0x16406380d90791 0xcc00081230016 0x4019806c8003 0x196c06c80268017) (w 0x155a009c00b0066 0x1b7413188970b1e 0x1640b384f50112 0x3f5400281d9020e)) (q (w 0x11c039817f15b6 0x5601980010016 0x134410483d9071d 0x328c6198c530996) (w 0x11c00580890086 0x19c0ad401b8066 0x19400b401d80fe 0x313444b825107fe))) (q (q (w 0x3b40a48c071d16 0x16407e84f5109e 0x6c0ec80d9003a 0x5fc221801500e2) (w 0x13403986710bc6 0x401982250a3e 0x2dc00340158016 0x1e019807300b2)) (q (w 0xdc0418c930249 0x1c2a0800f02aa 0x224384859b0182 0x5fc00a806b047e) (w 0x402680730ce2 0x2c2007c00b0066 0x328c62984c507da 0x1cc33885e302fe)))) (q (q (q (w 0xcc0058001009a 0x2b6c0dc81071eae 0x140c0424015801e 0x31d40328f5303aa) (w 0x210c574885b03b2 0x540388c57109e 0x1cc33885e302fe 0xcc007808f009a)) (q (w 0xf3200ac0010016 0x4384839f0152 0x1c419a81788037 0x37420981130036) (w 0x2b4c0aa853701be 0x76402a80070a82 0x224384859b0182 0x23c00a806b047e))) (q (q (w 0x1cc338817f001e 0x2c0008033009a 0xb8416f8084800f 0x2ba442d8e4d00ca) (w 0x7640f880c5109e 0x19c42f1817f040e 0x17427d804d00e6 0x2c0008033000e)) (q (w 0x337c2388016801f 0x217412a825100ca 0x1dd40a48c07112e 0x5fc0ec80d901da) (w 0x13403986710bc6 0x3c003805d09f6 0x5600080330016 0xcc03880d91dd5))))))) (q (q (q (q (q (q (w 0x13ec00780150016 0x134039800700ba 0x27c0ec40078066 0x1c32d800500b2) (w 0x1600580010066 0x412402081110b9d 0x3cc00684a317ae 0x20ec31f800500ba)) (q (w 0x22845a4885116ae 0x224595889d113e 0x196c186800700ea 0xcc005804d0bb6) (w 0x361d28942800b 0x340b383a706dd 0x14c09680f6801f 0x1cb424f81650f9a))) (q (q (w 0xb7c5ab8787037a 0x40441fb83ff05c2 0x227c44b88a30012 0xd41b3807901f6) (w 0x158c0ec86dd00b2 0x1d40888103008a 0x176c32d830d000e 0x16a41128443009a)) (q (w 0x3c02e84fb001a 0xcc0058047000a 0x2d5c25180ca8013 0x404403083d710a2) (w 0x227c45182e105be 0xd7c0ec807b113a 0x4ec09286dd160e 0x15540a6813d006e)))) (q (q (q (w 0x176c32d800700ea 0x15402e84fb009a 0x14007800901a6 0x32a00ac0330016) (w 0x17c54d81c1016a 0x21441428a7d183a 0xfdc42288151692 0x1b74629889d113e)) (q (w 0x15400a80590792 0x3c02e84fb0012 0x1342ed865b000a 0x1ca002c00b0066) (w 0x2cac44f8b571f02 0x1d4026865b0013 0x23c0058033000e 0x1ca002c033000a))) (q (q (w 0x1ac026808917ea 0x3e0058033000a 0x213c5748d8b03b1 0x2ec02e841d1632) (w 0x1240a9827303e2 0x196c00380750206 0x14025806b009a 0x2c019800d001e)) (q (w 0x2dc629400d8002 0x1d2007c0330016 0x34047865b0012 0x1342ed8005001e) (w 0x160058033000e 0x128c1aa81bf095d 0x21445ab87cf14fa 0x227c44b9011108a))))) (q (q (q (q (w 0xe243be80fb113a 0x76406c8b3f06ce 0x1c40038075009a 0x2c023865b000a) (w 0x1e2fd80058066 0xa004c03300e5 0x14000819308f2 0x37c5eb80888007)) (q (w 0x1741cf831f01fe 0x36400080050066 0x31c02e84fb0eea 0x60a006c0331692) (w 0x134c1a98bf71db6 0x1ac04688d50112 0x34097800300aa 0x31c63a8a5f07da))) (q (q (w 0xeac33a86730cde 0x227c5ab889d108a 0x11c32088a11076 0x24003800b0246) (w 0x1e00280010066 0x2c06384f70005 0x2cfc0ec40038066 0x2c019800700ea)) (q (w 0x3a4c2418400801b 0x61415a8ca908aa 0x154047834700c2 0x7640088099036e) (w 0x1c03a86750ce6 0x227c5ab805d09f6 0x74452f88a30e5a 0x3444e884518ea)))) (q (q (q (w 0x2c023866f0006 0x1401980090246 0x31a40978054802b 0x2284629883b07da) (w 0x2c01980c7182a 0x8640e740178012 0x1df403881af1a16 0x1d540e8825f0aca)) (q (w 0x211428981bb18ea 0xfb41fd83f10076 0x2cfc03c8439113a 0x15042cd81d90a6e) (w 0x1ac06380170112 0x11c0918033000a 0x32a00bc00b0012 0x76417080990236))) (q (q (w 0x2401986750ce6 0x7440e083f10016 0x2d243ba8c7514be 0x13ec006889d108a) (w 0x54035801700ba 0xcc0038075018e 0x3292003c1230012 0x32c04480550b1e)) (q (w 0x364170803116e6 0x19cc019800503b2 0x1ac450883b0cea 0x70462983f717c2) (w 0x211463a80c70792 0x1c02c8641113a 0x2401981230016 0x5940ef808e801b)))))) (q (q (q (q (w 0x76406c82e1036e 0x1402380330382 0xf24006805d002b 0x1ac44b87870cea) (w 0x211463a865517c2 0x31c6298641113a 0x48c019800700b2 0xa003c0090016)) (q (w 0xe0028ef50d1e 0x11c005858f04c5 0xc4044400d8012 0x13d40ec8557001a) (w 0x190400380c7112e 0x11c019800300b2 0xe0918009000a 0x224046801700e9))) (q (q (w 0xc035823f001e 0x140008007018e 0xe091800b0066 0x3cc202815921c9) (w 0x3c408486110282 0x13ec0db839f063e 0x14091800300ba 0x31c00980010066)) (q (w 0x42006c0330006 0x1d47d6808f036e 0x13ec00381d9001a 0xcc002800300ba) (w 0xf22006c1230016 0x120c001805d002a 0x1e1c0638c531946 0x38445348283112e)))) (q (q (q (w 0x22744228c7516ae 0x164320889f10be 0x240918007001a 0x142006c00b0066) (w 0x217c3e78061070e 0xfc466d825104aa 0x6444f88971146 0x2cfc03c8055011e)) (q (w 0x1d40508fad06ce 0x1ac02e800701fe 0x31c007800303ca 0x2401981d9001a) (w 0x40058123000a 0x406c8b068003 0x31c001805d09f6 0x1230066))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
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
  intro h44 h45 h46 h50 h52 h58 h59 h61 h62 h63 h64 h92 h114 h125 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u109 := (R u45 Z2276 45)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475980 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3656,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z916,(R Z4142 u117 117),Z916,Z916⟩,Z1715,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 Z311 71),Z3841,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1110,(R u6 Z1912 6),(R Z2832 u63 63)⟩,⟨⟨Z510,Z3953,Z510,Z510⟩,(R (R Z1316 u89 89) u92 92),(R u57 (R u45 Z2081 45) 57),(R u127 Z3296 127)⟩,⟨⟨(R u71 Z720 71),Z4037,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1519,(R (R Z2376 u109 109) u126 126),Z3470⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3719,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z948,Z1763,Z2678⟩,⟨⟨(R u1 Z379 1),Z3878,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1155 71),(R u7 Z1962 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z553 u44 44),Z3973,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),Z2188,Z3327⟩,⟨⟨Z760,Z4059,Z760,Z760⟩,(R u127 Z1569 127),(R u127 Z2418 127),Z3515⟩⟩,⟨⟨⟨Z162,Z3775,Z162,Z162⟩,Z993,Z1798,Z2706⟩,⟨⟨Z440,Z3910,Z440,Z440⟩,Z1198,(R u71 Z2004 71),Z3052⟩,⟨⟨(R u45 Z593 45),Z3993,(R u45 Z593 45),(R u45 Z593 45)⟩,Z1389,Z2250,Z3378⟩,⟨⟨(R u1 Z800 1),(R Z4082 u93 93),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1621,Z2468,Z3572⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3808,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1060 6),Z1846,(R u62 Z2767 62)⟩,⟨⟨Z477,Z3932,Z477,Z477⟩,(R u57 Z1235 57),Z2043,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4017,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1482,Z2266,Z3427⟩,⟨⟨(R u50 Z860 50),Z4107,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u1 Z1658 1),(R u57 (R u50 Z2497 50) 57),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z925,Z4154,Z925,Z925⟩,Z1730,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z315,Z3860,Z315,Z315⟩,(R u7 Z1120 7),(R u70 Z1935 70),(R u127 Z2840 127)⟩,⟨⟨Z521,Z3957,Z521,Z521⟩,(R (R Z1320 u89 89) u122 122),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u127 Z3300 127)⟩,⟨⟨(R u71 Z730 71),(R Z4043 u117 117),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1535,Z2382,Z3488⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3733,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z962,Z1773,Z2682⟩,⟨⟨(R u65 Z396 65),Z3897,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1168,(R u7 Z1971 7),Z2893⟩,⟨⟨Z562,Z3981,Z562,Z562⟩,Z1377,(R (R Z2194 u44 44) u59 59),Z3335⟩,⟨⟨Z772,Z4065,Z772,Z772⟩,(R Z1581 u93 93),Z2435,Z3524⟩⟩,⟨⟨⟨Z189,Z3782,Z189,Z189⟩,(R Z1001 u92 92),Z1812,(R Z2725 u61 61)⟩,⟨⟨Z450,Z3915,Z450,Z450⟩,Z1207,Z2017,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R (R (R Z630 u69 69) u93 93) u109 109),Z3999,(R (R (R Z630 u69 69) u93 93) u109 109),(R (R (R Z630 u69 69) u93 93) u109 109)⟩,Z1393,Z2254,Z3385⟩,⟨⟨(R u1 Z809 1),(R Z4087 u93 93),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1633,Z2473,Z3578⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3826,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1073 6),Z1850,(R (R (R Z2800 u114 114) u117 117) u126 126)⟩,⟨⟨Z484,Z3940,Z484,Z484⟩,Z1271,Z2051,(R u127 (R u125 Z3239 125) 127)⟩,⟨⟨Z686,Z4021,Z686,Z686⟩,(R u62 Z1488 62),Z2271,Z3436⟩,⟨⟨Z876,Z4113,Z876,Z876⟩,(R u65 Z1679 65),(R u57 Z2506 57),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,Z4162,Z931,Z931⟩,(R Z1745 u114 114),Z2630⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3864,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1129 7),(R u70 Z1944 70),(R Z2855 u117 117)⟩,⟨⟨Z527,Z3963,Z527,Z527⟩,(R Z1344 u59 59),Z2156,Z3310⟩,⟨⟨Z742,(R Z4049 u93 93),Z742,Z742⟩,Z1540,Z2387,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3756,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z974 u52 52),Z1778,Z2692⟩,⟨⟨Z422,Z3902,Z422,Z422⟩,Z1176,(R u7 Z1978 7),Z2908⟩,⟨⟨(R Z576 u92 92),Z3985,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1381,Z2203,Z3351⟩,⟨⟨Z784,Z4071,Z784,Z784⟩,(R Z1609 u64 64),(R (R Z2459 u46 46) u64 64),Z3546⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3787,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1013,(R (R Z1825 u44 44) u52 52),Z2757⟩,⟨⟨Z459,Z3920,Z459,Z459⟩,(R u57 Z1220 57),Z2025,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u6 Z644 6),(R Z4005 u117 117),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1434,Z2258,Z3410⟩,⟨⟨Z845,Z4094,Z845,Z845⟩,Z1637,Z2483,Z3591⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3830,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1079,(R u45 Z1860 45),Z2807⟩,⟨⟨Z495,Z3944,Z495,Z495⟩,Z1280,Z2061,(R u127 Z3246 127)⟩,⟨⟨(R u7 Z695 7),(R Z4027 u117 117),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1493,(R u45 Z2291 45),Z3446⟩,⟨⟨Z898,Z4119,Z898,Z898⟩,(R u50 Z1696 50),(R u50 Z2560 50),Z3641⟩⟩⟩,⟨⟨⟨⟨Z35,Z3713,Z35,Z35⟩,Z939,Z1751,(R Z2643 u113 113)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3874,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1144 71),(R u70 Z1950 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z549 u44 44),(R Z3969 u117 117),(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1348 u59 59),(R (R Z2167 u105 105) u122 122),Z3319⟩,⟨⟨Z751,Z4053,Z751,Z751⟩,(R Z1560 u63 63),Z2413,Z3509⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3761,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z978,Z1786,(R Z2696 u114 114)⟩,⟨⟨Z431,Z3906,Z431,Z431⟩,Z1186,(R u71 Z1994 71),(R u57 Z2926 57)⟩,⟨⟨Z580,Z3989,Z580,Z580⟩,Z1385,(R (R Z2219 u105 105) u123 123),Z3372⟩,⟨⟨Z791,(R Z4077 u93 93),Z791,Z791⟩,(R Z1613 u64 64),Z2464,Z3566⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3801,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1027 u5 5),Z1833,(R u62 Z2762 62)⟩,⟨⟨Z468,Z3928,Z468,Z468⟩,(R u57 Z1229 57),Z2035,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨(R u70 Z664 70),Z4009,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1452 u61 61),Z2262,Z3420⟩,⟨⟨(R u50 Z852 50),Z4099,(R u50 Z852 50),(R u50 Z852 50)⟩,(R u1 Z1644 1),Z2487,Z3609⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3835,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1100 70),Z1879,Z2813⟩,⟨⟨Z503,Z3948,Z503,Z503⟩,(R Z1292 u58 58),(R u57 Z2074 57),(R u127 (R u125 Z3253 125) 127)⟩,⟨⟨(R u7 Z704 7),Z4033,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u62 Z1499 62),(R (R (R u45 Z2301 45) u46 46) u61 61),Z3462⟩,⟨⟨Z905,(R Z4127 u117 117),Z905,Z905⟩,Z1704,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3658,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z919,Z4143,Z919,Z919⟩,Z1720,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 Z312 71),Z3854,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1113 7),(R u6 Z1918 6),(R u127 Z2837 127)⟩,⟨⟨Z512,Z3954,Z512,Z512⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),(R u57 (R u45 Z2083 45) 57),(R u127 Z3297 127)⟩,⟨⟨(R u71 Z721 71),Z4038,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1531 u93 93) u126 126),(R (R Z2378 u109 109) u126 126),Z3471⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3721,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z950,Z1768,Z2679⟩,⟨⟨(R u1 Z382 1),Z3879,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1156 71),(R u7 Z1965 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z554,Z3974,Z554,Z554⟩,(R (R Z1373 u92 92) u123 123),(R (R Z2191 u44 44) u59 59),Z3328⟩,⟨⟨Z761,Z4060,Z761,Z761⟩,(R u127 Z1570 127),(R u127 Z2425 127),Z3517⟩⟩,⟨⟨⟨Z163,Z3776,Z163,Z163⟩,(R Z998 u92 92),Z1799,Z2712⟩,⟨⟨Z442,(R Z3912 u93 93),Z442,Z442⟩,Z1200,Z2005,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u45 Z596 45),Z3994,(R u45 Z596 45),(R u45 Z596 45)⟩,Z1390,Z2251,Z3380⟩,⟨⟨(R u1 Z804 1),(R Z4084 u93 93),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1622,Z2469,Z3574⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3823,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1063 6),Z1847,(R u62 Z2768 62)⟩,⟨⟨Z478,Z3933,Z478,Z478⟩,Z1237,Z2045,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u70 Z676 70),(R Z4018 u93 93),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1483,Z2267,Z3432⟩,⟨⟨(R u50 Z863 50),(R Z4108 u117 117),(R u50 Z863 50),(R u50 Z863 50)⟩,(R u1 Z1659 1),(R u57 Z2499 57),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,Z4155,Z926,Z926⟩,(R Z1742 u114 114),(R Z2620 u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3861,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1122 7),(R u70 Z1938 70),(R u127 Z2841 127)⟩,⟨⟨Z522,Z3958,Z522,Z522⟩,(R (R Z1321 u92 92) u122 122),(R (R Z2141 u44 44) u58 58),Z3307⟩,⟨⟨(R u71 Z732 71),Z4044,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1536,(R u45 Z2383 45),Z3489⟩⟩,⟨⟨⟨Z88,Z3735,Z88,Z88⟩,Z963,Z1774,Z2683⟩,⟨⟨(R u65 Z399 65),Z3898,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1170,(R u7 Z1974 7),Z2895⟩,⟨⟨Z566,Z3982,Z566,Z566⟩,Z1378,(R (R Z2195 u44 44) u59 59),Z3337⟩,⟨⟨Z775,Z4066,Z775,Z775⟩,Z1587,Z2444,Z3531⟩⟩,⟨⟨⟨Z190,Z3783,Z190,Z190⟩,(R Z1002 u92 92),(R (R Z1820 u44 44) u52 52),Z2753⟩,⟨⟨Z451,Z3916,Z451,Z451⟩,Z1210,Z2019,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R (R (R Z631 u69 69) u93 93) u109 109),Z4000,(R (R (R Z631 u69 69) u93 93) u109 109),(R (R (R Z631 u69 69) u93 93) u109 109)⟩,Z1394,Z2255,Z3386⟩,⟨⟨Z814,Z4090,Z814,Z814⟩,(R Z1634 u92 92),Z2477,Z3579⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3827,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1074 6),Z1851,(R (R (R Z2801 u114 114) u117 117) u126 126)⟩,⟨⟨Z486,Z3941,Z486,Z486⟩,Z1272,Z2054,(R u127 (R u125 Z3240 125) 127)⟩,⟨⟨(R u7 Z688 7),Z4022,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u62 Z1490 62),Z2274,Z3437⟩,⟨⟨Z882,Z4115,Z882,Z882⟩,(R (R Z1687 u105 105) u113 113),(R u50 Z2547 50),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,Z933,Z1746,Z2639⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3866,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1130 7),(R u70 Z1946 70),Z2859⟩,⟨⟨Z528,Z3964,Z528,Z528⟩,(R Z1345 u59 59),(R (R Z2164 u105 105) u122 122),(R Z3316 u126 126)⟩,⟨⟨Z745,Z4050,Z745,Z745⟩,Z1545,Z2389,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3758,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z975 u52 52),Z1780,Z2693⟩,⟨⟨Z424,Z3903,Z424,Z424⟩,Z1178,(R u71 Z1988 71),Z2909⟩,⟨⟨(R Z577 u92 92),Z3986,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1382,Z2205,Z3352⟩,⟨⟨Z786,(R Z4072 u117 117),Z786,Z786⟩,(R Z1610 u64 64),(R (R Z2460 u44 44) u64 64),Z3559⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3789,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1019,Z1828,(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨Z460,Z3923,Z460,Z460⟩,(R u57 Z1223 57),Z2028,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u6 Z647 6),(R Z4006 u117 117),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1436,Z2259,Z3412⟩,⟨⟨Z847,Z4096,Z847,Z847⟩,(R Z1638 u92 92),Z2484,Z3593⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3831,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1095 70),(R u45 Z1866 45),Z2809⟩,⟨⟨Z496,Z3945,Z496,Z496⟩,Z1281,(R u57 Z2067 57),(R u127 Z3247 127)⟩,⟨⟨(R u7 Z700 7),Z4028,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u62 Z1494 62),(R (R (R u45 Z2297 45) u46 46) u61 61),Z3454⟩,⟨⟨Z900,Z4120,Z900,Z900⟩,Z1698,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3715,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z942,Z1752,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u1 Z370 1),Z3875,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1146 71),(R u70 Z1951 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z550 u44 44),(R Z3970 u117 117),(R Z550 u44 44),(R Z550 u44 44)⟩,Z1365,(R (R Z2168 u105 105) u122 122),Z3320⟩,⟨⟨Z752,Z4055,Z752,Z752⟩,Z1565,(R u127 Z2414 127),Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3762,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z981,Z1789,(R Z2697 u114 114)⟩,⟨⟨Z433,Z3907,Z433,Z433⟩,Z1187,(R u71 Z2000 71),(R u57 Z2927 57)⟩,⟨⟨(R u45 Z584 45),Z3990,(R u45 Z584 45),(R u45 Z584 45)⟩,Z1386,(R (R Z2220 u105 105) u123 123),Z3373⟩,⟨⟨Z792,(R Z4078 u93 93),Z792,Z792⟩,Z1615,Z2465,Z3568⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3803,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1031,Z1835,(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨Z469,(R Z3929 u117 117),Z469,Z469⟩,(R u57 Z1231 57),Z2038,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u70 Z667 70),Z4010,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1453 u61 61),Z2263,Z3422⟩,⟨⟨(R u50 Z854 50),Z4102,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u1 Z1647 1),(R u57 (R u50 Z2490 50) 57),Z3611⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3837,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1102 70),(R (R (R Z1902 u69 69) u109 109) u117 117),Z2818⟩,⟨⟨Z504,Z3949,Z504,Z504⟩,(R Z1293 u58 58),(R u57 (R u45 Z2076 45) 57),(R u127 Z3257 127)⟩,⟨⟨(R u7 Z706 7),(R Z4034 u93 93),(R u7 Z706 7),(R u7 Z706 7)⟩,(R u62 Z1500 62),(R (R u45 Z2302 45) u61 61),Z3463⟩,⟨⟨Z907,Z4128,Z907,Z907⟩,(R u50 Z1705 50),Z2594,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,Z4144,Z921,Z921⟩,Z1721,(R Z2617 u52 52)⟩,⟨⟨(R u71 Z313 71),Z3858,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1116 7),(R u6 Z1921 6),Z2838⟩,⟨⟨Z516,Z3955,Z516,Z516⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),Z2117,(R u127 Z3298 127)⟩,⟨⟨(R u71 Z726 71),Z4040,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1532 u93 93) u126 126),(R (R Z2379 u109 109) u126 126),Z3472⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3722,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z951,Z1769,Z2680⟩,⟨⟨(R u1 Z385 1),Z3881,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1158,(R u7 Z1967 7),Z2891⟩,⟨⟨Z557,Z3979,Z557,Z557⟩,(R (R Z1374 u89 89) u123 123),(R Z2192 u44 44),Z3331⟩,⟨⟨Z768,(R Z4063 u93 93),Z768,Z768⟩,(R u127 Z1578 127),(R u127 Z2427 127),Z3519⟩⟩,⟨⟨⟨Z187,Z3778,Z187,Z187⟩,(R Z999 u92 92),Z1800,(R Z2721 u61 61)⟩,⟨⟨Z443,Z3913,Z443,Z443⟩,Z1202,Z2011,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u45 Z599 45),Z3995,(R u45 Z599 45),(R u45 Z599 45)⟩,Z1391,Z2252,Z3382⟩,⟨⟨(R u1 Z806 1),(R (R Z4085 u93 93) u117 117),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1627,Z2470,Z3575⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3824,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1069 6),Z1848,(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨Z480,Z3934,Z480,Z480⟩,Z1269,Z2048,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩,⟨⟨(R u70 Z677 70),Z4019,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1484,Z2268,Z3433⟩,⟨⟨Z866,Z4109,Z866,Z866⟩,(R u65 Z1670 65),(R u57 Z2502 57),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z928,(R Z4158 u117 117),Z928,Z928⟩,(R Z1743 u114 114),Z2626⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3862,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1124 7),(R u70 Z1940 70),(R u127 Z2849 127)⟩,⟨⟨Z524,Z3959,Z524,Z524⟩,Z1322,(R (R Z2142 u46 46) u58 58),Z3308⟩,⟨⟨Z735,Z4045,Z735,Z735⟩,Z1537,(R u45 Z2384 45),Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3737,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z965,Z1775,Z2690⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3900,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1172,(R u7 Z1976 7),Z2906⟩,⟨⟨(R Z574 u92 92),Z3983,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1379,(R Z2196 u59 59),Z3339⟩,⟨⟨Z777,Z4067,Z777,Z777⟩,Z1595,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3540⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3784,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1003 u92 92),(R (R Z1823 u44 44) u52 52),(R u50 Z2754 50)⟩,⟨⟨Z453,Z3918,Z453,Z453⟩,Z1212,Z2022,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u6 Z635 6),Z4003,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1395,Z2256,Z3388⟩,⟨⟨(R u65 Z821 65),Z4091,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1635 u92 92),Z2479,Z3581⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3828,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1076 6),Z1852,(R (R (R Z2804 u114 114) u117 117) u126 126)⟩,⟨⟨Z490,Z3942,Z490,Z490⟩,Z1274,Z2059,(R u127 (R u125 Z3241 125) 127)⟩,⟨⟨(R u7 Z691 7),Z4024,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u62 Z1491 62),Z2275,Z3439⟩,⟨⟨(R Z894 u114 114),Z4117,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1693,(R u50 Z2548 50),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3710,(R u65 Z33 65),(R u65 Z33 65)⟩,Z935,Z1748,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3868,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1132,(R u70 Z1947 70),Z2862⟩,⟨⟨Z529,Z3967,Z529,Z529⟩,(R Z1346 u59 59),(R Z2165 u105 105),Z3317⟩,⟨⟨Z746,Z4051,Z746,Z746⟩,Z1546,(R u45 Z2393 45),Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3759,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z976 u52 52),Z1783,(R Z2694 u114 114)⟩,⟨⟨Z425,Z3904,Z425,Z425⟩,Z1181,(R u71 Z1991 71),Z2910⟩,⟨⟨(R Z578 u92 92),(R Z3987 u93 93),(R Z578 u92 92),(R Z578 u92 92)⟩,Z1383,Z2214,Z3353⟩,⟨⟨Z787,Z4073,Z787,Z787⟩,(R Z1611 u64 64),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3563⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3791,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1022,Z1830,(R u50 Z2759 50)⟩,⟨⟨Z463,Z3924,Z463,Z463⟩,(R u57 Z1225 57),Z2033,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u6 Z650 6),Z4007,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1450 u61 61),Z2260,Z3413⟩,⟨⟨(R u50 Z849 50),(R Z4097 u117 117),(R u50 Z849 50),(R u50 Z849 50)⟩,(R Z1639 u92 92),Z2485,Z3596⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3832,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1097 70),(R u45 Z1869 45),Z2810⟩,⟨⟨Z500,Z3946,Z500,Z500⟩,Z1286,(R u57 (R u45 Z2070 45) 57),(R u127 (R u125 Z3251 125) 127)⟩,⟨⟨(R u7 Z701 7),Z4029,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u62 Z1496 62),(R (R (R u45 Z2299 45) u46 46) u61 61),Z3456⟩,⟨⟨Z902,Z4124,Z902,Z902⟩,(R u50 Z1699 50),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3716,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z945,Z1754,(R Z2645 u123 123)⟩,⟨⟨(R u1 Z373 1),Z3876,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1150 71),Z1952,(R Z2882 u52 52)⟩,⟨⟨(R Z551 u44 44),Z3971,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),(R Z2169 u122 122),Z3321⟩,⟨⟨Z755,Z4057,Z755,Z755⟩,Z1566,Z2415,Z3512⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,Z984,Z1794,(R Z2699 u114 114)⟩,⟨⟨Z434,Z3908,Z434,Z434⟩,Z1194,(R u71 Z2002 71),(R u57 Z2928 57)⟩,⟨⟨Z586,Z3991,Z586,Z586⟩,Z1387,(R Z2221 u123 123),Z3375⟩,⟨⟨(R u1 Z795 1),(R Z4079 u93 93),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1616,Z2466,Z3569⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3805,(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R (R Z1055 u69 69) u93 93) u117 117),Z1837,(R u50 Z2765 50)⟩,⟨⟨Z472,(R Z3930 u117 117),Z472,Z472⟩,(R u57 Z1232 57),Z2039,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4015,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1454 u61 61),Z2264,Z3424⟩,⟨⟨Z856,Z4103,Z856,Z856⟩,(R u1 Z1649 1),(R u57 (R u50 Z2493 50) 57),Z3613⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3839,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1103 70),(R (R (R Z1903 u69 69) u109 109) u117 117),Z2819⟩,⟨⟨Z506,Z3950,Z506,Z506⟩,(R Z1295 u58 58),(R u57 Z2078 57),(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z709,Z4035,Z709,Z709⟩,Z1502,Z2366,Z3467⟩,⟨⟨Z911,Z4129,Z911,Z911⟩,(R u50 Z1707 50),Z2610,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z923,(R Z4153 u117 117),Z923,Z923⟩,Z1724,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3859,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1118 7),(R u6 Z1924 6),Z2839⟩,⟨⟨Z519,Z3956,Z519,Z519⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u127 Z3299 127)⟩,⟨⟨(R u71 Z729 71),Z4042,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1534,(R (R Z2380 u109 109) u126 126),Z3486⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3724,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z952,Z1772,Z2681⟩,⟨⟨Z391,Z3896,Z391,Z391⟩,Z1163,(R u7 Z1968 7),Z2892⟩,⟨⟨Z560,Z3980,Z560,Z560⟩,Z1376,(R (R Z2193 u44 44) u59 59),Z3333⟩,⟨⟨Z771,Z4064,Z771,Z771⟩,(R u127 Z1579 127),(R Z2430 u109 109),Z3521⟩⟩,⟨⟨⟨Z188,Z3780,Z188,Z188⟩,Z1000,Z1803,(R Z2722 u61 61)⟩,⟨⟨Z446,Z3914,Z446,Z446⟩,Z1204,Z2016,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z601 u5 5),Z3996,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1392,Z2253,Z3384⟩,⟨⟨(R u1 Z808 1),(R Z4086 u93 93),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1629,Z2472,Z3577⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3825,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1071 6),Z1849,(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨Z481,Z3939,Z481,Z481⟩,Z1270,Z2049,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4020,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u62 Z1485 62),Z2269,Z3434⟩,⟨⟨Z873,Z4110,Z873,Z873⟩,(R u65 Z1673 65),(R u57 Z2503 57),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3696,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z929,(R Z4159 u117 117),Z929,Z929⟩,(R Z1744 u114 114),Z2627⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3863,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1127 7),(R u70 Z1941 70),(R u127 Z2850 127)⟩,⟨⟨Z526,Z3960,Z526,Z526⟩,Z1336,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3309⟩,⟨⟨Z739,Z4048,Z739,Z739⟩,Z1539,(R u45 Z2386 45),Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3739,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z973 u52 52),Z1777,Z2691⟩,⟨⟨Z421,Z3901,Z421,Z421⟩,Z1174,(R u7 Z1977 7),Z2907⟩,⟨⟨Z575,Z3984,Z575,Z575⟩,Z1380,Z2201,Z3341⟩,⟨⟨Z781,Z4069,Z781,Z781⟩,Z1601,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3545⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3786,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1011,(R (R Z1824 u44 44) u52 52),(R u62 Z2755 62)⟩,⟨⟨Z457,Z3919,Z457,Z457⟩,Z1213,Z2023,Z3095⟩,⟨⟨(R u6 Z638 6),Z4004,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1399,Z2257,Z3390⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4092,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1636 u92 92),Z2482,Z3589⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3829,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1077 6),(R u45 Z1854 45),Z2806⟩,⟨⟨Z493,Z3943,Z493,Z493⟩,Z1275,Z2060,(R u127 Z3245 127)⟩,⟨⟨(R u7 Z694 7),Z4026,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1492,(R u45 Z2287 45),Z3441⟩,⟨⟨(R Z896 u114 114),(R Z4118 u117 117),(R Z896 u114 114),(R Z896 u114 114)⟩,Z1695,(R u50 Z2551 50),Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3712,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z937,Z1749,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3873,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1142 71),(R u70 Z1949 70),Z2869⟩,⟨⟨Z548,Z3968,Z548,Z548⟩,(R Z1347 u59 59),(R (R Z2166 u105 105) u122 122),Z3318⟩,⟨⟨Z749,Z4052,Z749,Z749⟩,(R Z1558 u63 63),(R u45 Z2395 45),Z3508⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3760,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z977 u52 52),Z1784,(R Z2695 u114 114)⟩,⟨⟨Z428,Z3905,Z428,Z428⟩,Z1184,(R u71 Z1993 71),Z2911⟩,⟨⟨(R Z579 u92 92),(R Z3988 u93 93),(R Z579 u92 92),(R Z579 u92 92)⟩,Z1384,(R (R Z2217 u105 105) u123 123),Z3355⟩,⟨⟨Z789,Z4074,Z789,Z789⟩,(R Z1612 u64 64),Z2462,Z3564⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3792,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1025 u5 5),Z1831,(R u50 Z2760 50)⟩,⟨⟨Z466,Z3927,Z466,Z466⟩,(R u57 Z1226 57),Z2034,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z656 u46 46),Z4008,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1451 u61 61),Z2261,Z3417⟩,⟨⟨Z850,Z4098,Z850,Z850⟩,Z1640,Z2486,Z3602⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3833,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1099 70),(R Z1875 u5 5),Z2812⟩,⟨⟨Z501,Z3947,Z501,Z501⟩,(R Z1291 u58 58),(R u57 Z2072 57),(R u127 (R u125 Z3252 125) 127)⟩,⟨⟨(R u7 Z703 7),Z4032,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u62 Z1497 62),(R (R (R u45 Z2300 45) u46 46) u61 61),Z3458⟩,⟨⟨Z903,Z4126,Z903,Z903⟩,(R u50 Z1701 50),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3718,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z947,Z1760,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z376 1),Z3877,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1153 71),Z1958,(R Z2883 u64 64)⟩,⟨⟨(R Z552 u44 44),Z3972,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),Z2170,Z3323⟩,⟨⟨Z758,(R Z4058 u117 117),Z758,Z758⟩,(R u127 Z1567 127),(R u127 Z2416 127),Z3514⟩⟩,⟨⟨⟨Z161,Z3764,Z161,Z161⟩,Z987,Z1795,Z2703⟩,⟨⟨Z437,Z3909,Z437,Z437⟩,Z1196,(R u71 Z2003 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u45 Z590 45),Z3992,(R u45 Z590 45),(R u45 Z590 45)⟩,Z1388,(R (R Z2222 u105 105) u123 123),Z3376⟩,⟨⟨(R u1 Z798 1),(R Z4080 u93 93),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1617,Z2467,Z3570⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3806,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1057,Z1841,(R u50 Z2766 50)⟩,⟨⟨Z474,Z3931,Z474,Z474⟩,(R u57 Z1234 57),Z2042,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u70 Z673 70),Z4016,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,Z2265,Z3425⟩,⟨⟨(R u50 Z858 50),Z4105,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u1 Z1653 1),(R u57 (R u50 Z2496 50) 57),Z3614⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3840,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1105,(R u6 Z1909 6),(R Z2831 u63 63)⟩,⟨⟨Z507,(R Z3952 u93 93),Z507,Z507⟩,Z1312,(R u57 Z2080 57),(R u127 Z3295 127)⟩,⟨⟨(R u71 Z717 71),Z4036,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1518,Z2368,Z3469⟩,⟨⟨Z913,Z4141,Z913,Z913⟩,(R u50 Z1710 50),Z2613,Z3654⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
