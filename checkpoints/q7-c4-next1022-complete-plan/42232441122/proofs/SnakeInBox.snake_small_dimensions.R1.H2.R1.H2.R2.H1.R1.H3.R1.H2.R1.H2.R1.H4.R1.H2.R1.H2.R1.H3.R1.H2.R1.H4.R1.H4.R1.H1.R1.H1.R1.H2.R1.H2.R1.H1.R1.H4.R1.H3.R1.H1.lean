import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2156026 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408231) (lf 286725) (lf 286725)) (lf 100616656707747) (lf 11806208975238779568160) (lf 1071983720075411622)) (node (node (lf 1433745) (lf 17046683653) (lf 1433745) (lf 1433745)) (lf 15906250925) (lf 128107132035269) (lf 131407411994799)) (node (node (lf 118208171532435) (lf 16107315312) (lf 118208171532435) (lf 118208171532435)) (lf 105015642841239) (lf 8855378520966094717072) (lf 16175079617)) (node (node (lf 10805829787) (lf 123157785346106) (lf 10805829787) (lf 10805829787)) (lf 855786745484361882) (lf 69825498701903) (lf 3309873))) (node (node (node (lf 172037) (lf 3375481) (lf 172037) (lf 172037)) (lf 10920724715757726105608) (lf 1450199766641705027) (lf 13355938164705535279146)) (node (node (lf 1450129) (lf 12886007872) (lf 1450129) (lf 1450129)) (lf 12819226791) (lf 120410416439491) (lf 1657386792662171696)) (node (node (lf 101715631349909) (lf 128653061865496) (lf 101715631349909) (lf 101715631349909)) (lf 66524279136297) (lf 122609976533143) (lf 3178765)) (node (node (lf 88521357631641) (lf 116561655005256) (lf 88521357631641) (lf 88521357631641)) (lf 12685107381) (lf 140202699612375) (lf 3195197))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (lf 8560118005452542083208) (lf 117111478853827) (lf 7584194667)) (node (node (lf 46732801122323) (lf 16107233392) (lf 46732801122323) (lf 46732801122323)) (lf 8855301943827363070096) (lf 15906480331) (lf 1040475)) (node (node (lf 120409073885339) (lf 136350717116456) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719513) (lf 8120885273) (lf 3227925)) (node (node (lf 11476967587) (lf 139652204838996) (lf 11476967587) (lf 11476967587)) (lf 69823350956087) (lf 15101321425) (lf 3227975))) (node (node (node (lf 1417361) (lf 13422862408) (lf 1417361) (lf 1417361)) (lf 1053937981860438178) (lf 118211393167559) (lf 62129856897103)) (node (node (lf 7822230220957683957892) (lf 12886089792) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608667668) (lf 13893198023) (lf 2089201)) (node (node (lf 12684861595) (lf 105565330604086) (lf 12684861595) (lf 12684861595)) (lf 9150449853405433495704) (lf 12765570287955624935450) (lf 3211559)) (node (node (lf 95119098552483) (lf 131956428636256) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866527) (lf 196819964190790) (lf 3162463)))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (lf 127005875314855) (lf 12953575613) (lf 136904835915977)) (node (node (lf 1695879) (lf 1187975) (lf 1695879) (lf 1695879)) (lf 1433647) (lf 8560226109437932765320) (lf 140203773452463)) (node (node (lf 7895918115861830975622) (lf 17046839422) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 855785096552530070) (lf 1744981) (lf 3195139)) (node (node (lf 10671579287) (lf 136351925076026) (lf 10671579287) (lf 10671579287)) (lf 35738222026781) (lf 69825364418591) (lf 3424565))) (node (node (node (lf 1220741) (lf 3473785) (lf 1220741) (lf 1220741)) (lf 92919941079177) (lf 13624729795) (lf 130307900334251)) (node (node (lf 1812111379) (lf 14228185172) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 981897982156300482) (lf 16175177961)) (node (node (lf 828750302635278472) (lf 98967321215016) (lf 828750302635278472) (lf 828750302635278472)) (lf 66524816023605) (lf 14430027926) (lf 3293453)) (node (node (lf 123705863954585) (lf 126457259802696) (lf 123705863954585) (lf 123705863954585)) (lf 106115557138589) (lf 140202699579599) (lf 3375425))) (node (node (node (lf 7379382255801213173892) (lf 1106053) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10994520702001000833058) (lf 954873085387358340) (lf 16175177963)) (node (node (lf 86321931657363) (lf 17046757502) (lf 86321931657363) (lf 86321931657363)) (lf 12148170899) (lf 1062963875027697860) (lf 745531)) (node (node (lf 120409073868947) (lf 105565196386356) (lf 120409073868947) (lf 120409073868947)) (lf 106115288703145) (lf 8120868937) (lf 3424537)) (node (node (lf 12013854883) (lf 128657222615126) (lf 12013854883) (lf 12013854883)) (lf 69823216672815) (lf 15772475619) (lf 3359055))) (node (node (node (lf 1679493) (lf 14362386518) (lf 1679493) (lf 1679493)) (lf 3020251173) (lf 127008023044291) (lf 69826438324327)) (node (node (lf 47832447000599) (lf 14228267092) (lf 47832447000599) (lf 47832447000599)) (lf 103915996881045) (lf 16040714439) (lf 17114800353)) (node (node (lf 846764701413228692) (lf 119858981978166) (lf 846764701413228692) (lf 846764701413228692)) (lf 105016045559963) (lf 122060489179290) (lf 3375401)) (node (node (lf 810742502000967812) (lf 131956831289446) (lf 810742502000967812) (lf 810742502000967812)) (lf 9371810785588751548590) (lf 131407277777123) (lf 3440993)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 12953559225) (lf 132506789159081)) (node (node (lf 927837191354318982) (lf 11275395112) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468967) (lf 1663051) (lf 9372026984762365821102)) (node (node (lf 18143619768341) (lf 102264782405656) (lf 18143619768341) (lf 18143619768341)) (lf 1515577) (lf 1745044) (lf 3416479)) (node (node (lf 14966579351) (lf 117660629778496) (lf 14966579351) (lf 14966579351)) (lf 11658630518499585654812) (lf 140202833862875) (lf 3359031))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (lf 128105521160359) (lf 1613893) (lf 129207851638955)) (node (node (lf 12013707411) (lf 14630838362) (lf 12013707411) (lf 12013707411)) (lf 91880723694654925561987088) (lf 5436448837) (lf 8892402629997261095088)) (node (node (lf 50029859659795) (lf 109962437656616) (lf 50029859659795) (lf 50029859659795)) (lf 66524816023593) (lf 5839167561) (lf 3244303)) (node (node (lf 7084274890716363292816) (lf 139651399532616) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12685058221) (lf 9371954918370892693662) (lf 3522881))) (node (node (node (lf 630801) (lf 10201636888) (lf 630801) (lf 630801)) (lf 102815948431523) (lf 56630687899719) (lf 15906726061)) (node (node (lf 117108525670547) (lf 11275477032) (lf 117108525670547) (lf 117108525670547)) (lf 12550824099) (lf 6375989319) (lf 2089087)) (node (node (lf 1946378261) (lf 119858847760436) (lf 1946378261) (lf 1946378261)) (lf 136901614280873) (lf 6510157849) (lf 3277083)) (node (node (lf 8338730055520019054755) (lf 123159932829786) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200686117051) (lf 15772442787) (lf 3391829))) (node (node (node (lf 918828892453732484) (lf 15033475168) (lf 918828892453732484) (lf 918828892453732484)) (lf 4094009381) (lf 8486466157489704943750) (lf 132507192090831)) (node (node (lf 84022336846697872777953286) (lf 14630920282) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 846776247694688404) (lf 62128917192781) (lf 2040049)) (node (node (lf 4228128799) (lf 131953610063926) (lf 4228128799) (lf 4228128799)) (lf 105015911276715) (lf 53332555816989) (lf 3522857)) (node (node (lf 30239724216359) (lf 136355146301546) (lf 30239724216359) (lf 30239724216359)) (lf 9371806279240076607646) (lf 131407277777063) (lf 3539297)))) (node (node (node (node (lf 1597603) (lf 3457393) (lf 1597603) (lf 1597603)) (lf 8486322024707295297670) (lf 7121298999747529801888) (lf 1080992019110232232)) (node (node (lf 401425) (lf 12214919222) (lf 401425) (lf 401425)) (lf 12819243183) (lf 129206509478091) (lf 62129856946225)) (node (node (lf 88520954929301) (lf 117657945423896) (lf 88520954929301) (lf 88520954929301)) (lf 66524279136309) (lf 1761367) (lf 3547567)) (node (node (lf 53330676293663) (lf 128655746220096) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187741) (lf 123710025162911) (lf 3506487))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (lf 128104984289417) (lf 5704851525) (lf 1071986469458493610)) (node (node (lf 801725406134829203) (lf 15436144742) (lf 801725406134829203) (lf 801725406134829203)) (lf 106114751766697) (lf 7315628109) (lf 25233924152)) (node (node (lf 102815008792731) (lf 123156577386536) (lf 102815008792731) (lf 102815008792731)) (lf 101717107974313) (lf 8120967255) (lf 3358995)) (node (node (lf 1335331) (lf 126458065109076) (lf 1335331) (lf 1335331)) (lf 35738356244535) (lf 6510321745) (lf 3227973))) (node (node (node (lf 630813) (lf 12214902838) (lf 630813) (lf 630813)) (lf 129204361715875) (lf 98530627489893313900199942) (lf 1957999)) (node (node (lf 117110136316053) (lf 12215001142) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674337476644) (lf 14027448523) (lf 17114718399)) (node (node (lf 6241361941) (lf 131953475846196) (lf 6241361941) (lf 6241361941)) (lf 136902151184537) (lf 6376104027) (lf 3195173)) (node (node (lf 3020234789) (lf 136354072559706) (lf 3020234789) (lf 3020234789)) (lf 105015911309487) (lf 23891640356) (lf 3490135))) (node (node (node (lf 385055) (lf 15704563818) (lf 385055) (lf 385055)) (lf 12684992683) (lf 128106595147973) (lf 132507192058031)) (node (node (lf 118207768879251) (lf 15436226662) (lf 118207768879251) (lf 118207768879251)) (lf 1396149973103861782) (lf 123709085573321) (lf 1974465)) (node (node (lf 4228112407) (lf 109963645616186) (lf 4228112407) (lf 4228112407)) (lf 855787295844221098) (lf 53332690034767) (lf 3326251)) (node (node (lf 56628540203047) (lf 139654620758136) (lf 56628540203047) (lf 56628540203047)) (lf 35738356228145) (lf 1071984270166999238) (lf 3457381))))) (node (node (node (node (node (lf 286739) (lf 3424615) (lf 286739) (lf 286739)) (lf 127004935774371) (lf 11806208975238511067168) (lf 136905372803303)) (node (node (lf 1695889) (lf 17046741118) (lf 1695889) (lf 1695889)) (lf 12684992677) (lf 128106595131529) (lf 140203773485263)) (node (node (lf 118209782145171) (lf 16643981329) (lf 118209782145171) (lf 118209782145171)) (lf 100617327796375) (lf 8855446076609906966672) (lf 1144050660901912768)) (node (node (lf 10805829783) (lf 126456320278586) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 69825498701855) (lf 3326257))) (node (node (node (lf 303109) (lf 3408249) (lf 303109) (lf 303109)) (lf 10920724719606218145800) (lf 13356277955) (lf 131407546245323)) (node (node (lf 1712273) (lf 13422362631) (lf 1712273) (lf 1712273)) (lf 16040452263) (lf 129206509461699) (lf 1657386792661942320)) (node (node (lf 6789122479188201341064) (lf 131951596797976) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136281) (lf 14899929286) (lf 3195149)) (node (node (lf 106113677910173) (lf 117661166649416) (lf 106113677910173) (lf 106113677910173)) (lf 12685107373) (lf 122610245099679) (lf 3277117))) (node (node (node (lf 79791760533807327459983364) (lf 3539327) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118009301034123400) (lf 117111747289283) (lf 7584194637)) (node (node (lf 46732801155093) (lf 16643981319) (lf 46732801155093) (lf 46732801155093)) (lf 12282405043) (lf 14027432133) (lf 1040443)) (node (node (lf 102815008776339) (lf 139649252048936) (lf 102815008776339) (lf 102815008776339)) (lf 101717107875993) (lf 6510256201) (lf 3211543)) (node (node (lf 12013838499) (lf 119861129461846) (lf 12013838499) (lf 12013838499)) (lf 69823350956079) (lf 15101321377) (lf 3293511))) (node (node (node (lf 1679505) (lf 14227767301) (lf 1679505) (lf 1679505)) (lf 1053944578930204834) (lf 127007486189767) (lf 62129856897071)) (node (node (lf 7822230220957885309060) (lf 13422362641) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103915996995733) (lf 14966972619) (lf 2089185)) (node (node (lf 10805813397) (lf 109963377180726) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 122610245001371) (lf 3227943)) (node (node (lf 99517145063587) (lf 136354475212896) (lf 99517145063587) (lf 99517145063587)) (lf 140200551833775) (lf 196819964190758) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 1335429) (lf 1335429)) (lf 100617059360931) (lf 12953575609) (lf 136904835915945)) (node (node (lf 1433759) (lf 10200743943) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 1044945627757707400) (lf 9372026984762366017742)) (node (node (lf 7896026202252887867526) (lf 92369177608216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 828762948696850582) (lf 5704818709) (lf 3219847)) (node (node (lf 12819095707) (lf 139650460008506) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 105784551419033653416149022) (lf 3473717))) (node (node (node (lf 1351813) (lf 3506553) (lf 1351813) (lf 1351813)) (lf 128104447402149) (lf 15235342531) (lf 130307900137643)) (node (node (lf 1234000593027235859) (lf 14362001415) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 62126769446959) (lf 1053955576194228418) (lf 16175177937)) (node (node (lf 828750302635262088) (lf 100066832859176) (lf 828750302635262088) (lf 828750302635262088)) (lf 66524279119913) (lf 122060220711062) (lf 3326221)) (node (node (lf 106113677893785) (lf 128656283091016) (lf 106113677893785) (lf 106113677893785)) (lf 12953559221) (lf 140202699579551) (lf 3408193))) (node (node (node (lf 7379454313395251101828) (lf 1187845) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10994736874783114616866) (lf 954875284410613892) (lf 132507057873101)) (node (node (lf 99516071190675) (lf 10200743953) (lf 99516071190675) (lf 99516071190675)) (lf 12550856883) (lf 1695823) (lf 1702429935492874298)) (node (node (lf 837756402579759250) (lf 109963242962996) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288703129) (lf 5704851481) (lf 3490073)) (node (node (lf 15235080355) (lf 131955757547606) (lf 15235080355) (lf 15235080355)) (lf 106115691405495) (lf 15504007363) (lf 3178833))) (node (node (node (lf 1417373) (lf 14630469637) (lf 1417373) (lf 1417373)) (lf 3288703013) (lf 127008023109831) (lf 69826438291535)) (node (node (lf 30238650327059) (lf 14362001425) (lf 30238650327059) (lf 30238650327059)) (lf 846777897163571364) (lf 16040845519) (lf 17114734817)) (node (node (lf 1302559) (lf 123157516910646) (lf 1302559) (lf 1302559)) (lf 103916399648939) (lf 14698496154) (lf 3408169)) (node (node (lf 810742502202318980) (lf 136354877866086) (lf 810742502202318980) (lf 810742502202318980)) (lf 9371810785588751548574) (lf 128108608643271) (lf 3473761)))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (lf 6715398561535624495238) (lf 12953559217) (lf 136904835670185)) (node (node (lf 1187857) (lf 12080021511) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 50032947060803) (lf 9372026984762097385646)) (node (node (lf 13745439023113) (lf 105563317338136) (lf 13745439023113) (lf 13745439023113)) (lf 35737953558581) (lf 14295793812) (lf 3449251)) (node (node (lf 14966841503) (lf 119859653066816) (lf 14966841503) (lf 14966841503)) (lf 11658617006051033448476) (lf 123710025195679) (lf 3408183))) (node (node (node (lf 188423) (lf 3195259) (lf 188423) (lf 188423)) (lf 128104984289445) (lf 5167947843) (lf 1071986469458690250)) (node (node (lf 10403111059) (lf 15033171975) (lf 10403111059) (lf 10403111059)) (lf 91882494582086001678942224) (lf 7315529805) (lf 1859763)) (node (node (lf 10404224882845128286226) (lf 116559507521576) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524816023577) (lf 8120885333) (lf 3260687)) (node (node (lf 8264866511433774596240) (lf 117661971955796) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12685058205) (lf 9371950412022486253726) (lf 3547567))) (node (node (node (lf 237573) (lf 11275378728) (lf 237573) (lf 237573)) (lf 129204227498147) (lf 56630151012419) (lf 16175177933)) (node (node (lf 117110136283283) (lf 12080021521) (lf 117110136283283) (lf 117110136283283)) (lf 12550824083) (lf 7449731143) (lf 8523735103)) (node (node (lf 2214830101) (lf 123157382692916) (lf 2214830101) (lf 2214830101)) (lf 136901614280857) (lf 8120967193) (lf 3490077)) (node (node (lf 1351717) (lf 126458467762266) (lf 1351717) (lf 1351717)) (lf 106115691372719) (lf 1053968771877191842) (lf 3490133))) (node (node (node (lf 253969) (lf 15435874309) (lf 253969) (lf 253969)) (lf 7315365933) (lf 1646665) (lf 132507192090799)) (node (node (lf 84023517438318590189256710) (lf 15033171985) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 846777897163456660) (lf 62128917192777) (lf 2040033)) (node (node (lf 6375612447) (lf 136351656640566) (lf 6375612447) (lf 6375612447)) (lf 105015911276699) (lf 12839366271999406604316) (lf 3162411)) (node (node (lf 56628003282983) (lf 139653681234026) (lf 56628003282983) (lf 56628003282983)) (lf 1581121) (lf 131407143526599) (lf 3375461)))) (node (node (node (node (lf 873787397950718084) (lf 3482023) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384489) (lf 1597507) (lf 1117020816129196200)) (node (node (lf 663569) (lf 12482723847) (lf 663569) (lf 663569)) (lf 11745452199) (lf 120410282221763) (lf 62129856716849)) (node (node (lf 101715094462613) (lf 119856968712216) (lf 101715094462613) (lf 101715094462613)) (lf 35737953558569) (lf 6376054855) (lf 3383707)) (node (node (lf 53330676293661) (lf 131954281152576) (lf 53330676293661) (lf 53330676293661)) (lf 12953559227) (lf 140202833862863) (lf 3522871))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (lf 6789194545579406164104) (lf 5704884293) (lf 1062978719843958954)) (node (node (lf 1220629) (lf 15704342535) (lf 1220629) (lf 1220629)) (lf 132504104607913) (lf 100344827939109294114947140) (lf 16712016057)) (node (node (lf 120407194837147) (lf 126455112319016) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974297) (lf 6510272537) (lf 3391763)) (node (node (lf 2617548835) (lf 128657088397396) (lf 2617548835) (lf 2617548835)) (lf 69823350956091) (lf 6510321697) (lf 3342661))) (node (node (node (lf 630829) (lf 12482723845) (lf 630829) (lf 630829)) (lf 129205167055019) (lf 113812943986883) (lf 62129856929895)) (node (node (lf 117110136348821) (lf 12482723857) (lf 117110136348821) (lf 117110136348821)) (lf 1387141674337476628) (lf 14027448519) (lf 17114587327)) (node (node (lf 85837127663781805736280084) (lf 136351522422836) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614182553) (lf 6241869899) (lf 3227941)) (node (node (lf 3557105701) (lf 139652607492186) (lf 3557105701) (lf 3557105701)) (lf 105015911309471) (lf 23891312676) (lf 3359067))) (node (node (node (lf 647215) (lf 16107217008) (lf 647215) (lf 647215)) (lf 15906218155) (lf 110514274869385) (lf 140203907735727)) (node (node (lf 100615985504407) (lf 15704342545) (lf 100615985504407) (lf 100615985504407)) (lf 1396146674501730326) (lf 123709085556937) (lf 1843393)) (node (node (lf 6375596055) (lf 116560715481146) (lf 6375596055) (lf 6375596055)) (lf 855787295844221082) (lf 69825498701915) (lf 3178801)) (node (lf 88858040197222780681601030) (lf 35738356162593) (lf 1071984270166999206) (lf 3506533))))) (node (node (node (node (node (lf 548899) (lf 3457383) (lf 548899) (lf 548899)) (lf 100617059377319) (lf 11806208974138999439392) (lf 132506789404873)) (node (node (lf 1302663) (lf 1187847) (lf 1302663) (lf 1302663)) (lf 15906218149) (lf 1044949476249747652) (lf 140203773485231)) (node (node (lf 118209782210711) (lf 16644186232) (lf 118209782210711) (lf 118209782210711)) (lf 105015642742935) (lf 8855446076609906933904) (lf 3162371)) (node (node (lf 12819112095) (lf 128655343566906) (lf 12819112095) (lf 12819112095)) (lf 35738222026805) (lf 69825364451415) (lf 3375413))) (node (node (node (lf 565253) (lf 3424633) (lf 565253) (lf 565253)) (lf 10920724719606218129416) (lf 13624713411) (lf 131407546245291)) (node (node (lf 1204243) (lf 13422878792) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 129207314800843) (lf 1657386792527724592)) (node (node (lf 720660063086346376) (lf 136349643374616) (lf 720660063086346376) (lf 720660063086346376)) (lf 35737953542185) (lf 122060220711062) (lf 3244301)) (node (node (lf 123705863954589) (lf 119860189937736) (lf 123705863954589) (lf 123705863954589)) (lf 12685107357) (lf 140202699612367) (lf 3309885))) (node (node (node (lf 110512261243017) (lf 1105925) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034107016) (lf 117111747322053) (lf 7584194605)) (node (node (lf 46732801187861) (lf 16644104312) (lf 46732801187861) (lf 46732801187861)) (lf 12550840499) (lf 15906513101) (lf 876635)) (node (node (lf 120407194820755) (lf 100067638165556) (lf 120407194820755) (lf 120407194820755)) (lf 136901614297257) (lf 8120967253) (lf 3227927)) (node (node (lf 15235063971) (lf 123159664394326) (lf 15235063971) (lf 15235063971)) (lf 69823350956063) (lf 15101206689) (lf 3342663))) (node (node (node (lf 1286277) (lf 14228168788) (lf 1286277) (lf 1286277)) (lf 1417261) (lf 127008023060679) (lf 69826572574799)) (node (node (lf 1237015) (lf 13422960712) (lf 1237015) (lf 1237015)) (lf 99517816152213) (lf 16040714443) (lf 2089153)) (node (node (lf 12684894365) (lf 116560447045686) (lf 12684894365) (lf 12684894365)) (lf 11584834534455803985946) (lf 14899962058) (lf 3309863)) (node (node (lf 99517413531813) (lf 139653010145376) (lf 99517413531813) (lf 99517413531813)) (lf 140200551833759) (lf 196819494158374) (lf 3342687)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (lf 127005338427555) (lf 12953575601) (lf 128108608430249)) (node (node (lf 1695903) (lf 10201653272) (lf 1695903) (lf 1695903)) (lf 7449485359) (lf 1044949476249747592) (lf 9372026984762366017710)) (node (node (lf 7896026205551422750854) (lf 98966247473176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 855785096552431766) (lf 1531274456545656852) (lf 3227907)) (node (node (lf 14966579355) (lf 109964048269376) (lf 14966579355) (lf 14966579355)) (lf 35738221977645) (lf 123710025195735) (lf 3506485))) (node (node (node (lf 1613957) (lf 3539321) (lf 1613957) (lf 1613957)) (lf 128104984289447) (lf 15235375299) (lf 131407411962059)) (node (node (lf 10134659219) (lf 14362402902) (lf 10134659219) (lf 10134659219)) (lf 62126769446957) (lf 1053962173398221003) (lf 16175145169)) (node (node (lf 1269787) (lf 102265856147496) (lf 1269787) (lf 1269787)) (lf 66524279119897) (lf 122060220711062) (lf 3162383)) (node (node (lf 123705863938201) (lf 131954818023496) (lf 123705863938201) (lf 123705863938201)) (lf 12953559213) (lf 8265145767599913156766) (lf 3440961))) (node (node (node (lf 237585) (lf 1089553) (lf 237585) (lf 237585)) (lf 102816082665643) (lf 954875284611965060) (lf 132507057873069)) (node (node (lf 117108257235091) (lf 10201735192) (lf 117108257235091) (lf 117108257235091)) (lf 12282388643) (lf 5436465223) (lf 1941693)) (node (node (lf 981871590655615122) (lf 116560312827956) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184565) (lf 8120868889) (lf 3162395)) (node (node (lf 12013887651) (lf 136353804124246) (lf 12013887651) (lf 12013887651)) (lf 106115691405487) (lf 15504007331) (lf 3244369))) (node (node (node (lf 1679517) (lf 14630821978) (lf 1679517) (lf 1679517)) (lf 4094042157) (lf 7896134315035445444742) (lf 69826438291503)) (node (node (lf 47832446984211) (lf 14362484822) (lf 47832446984211) (lf 47832446984211)) (lf 846777897163571348) (lf 1712209) (lf 17114734785)) (node (node (lf 2214846491) (lf 126456051843126) (lf 2214846491) (lf 2214846491)) (lf 103916399648923) (lf 122060489179290) (lf 3424553)) (node (node (lf 1368103) (lf 139653412798566) (lf 1368103) (lf 1368103)) (lf 9371810785588751483038) (lf 128108608643239) (lf 3490145)))) (node (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 12953559201) (lf 1117024664621465800)) (node (node (lf 139273) (lf 12080701492) (lf 139273) (lf 139273)) (lf 11879702699) (lf 50033081278531) (lf 1974385)) (node (node (lf 2214797335) (lf 109961363914776) (lf 2214797335) (lf 2214797335)) (lf 31339772813353) (lf 14295793812) (lf 3482023)) (node (node (lf 8191210140627843104918) (lf 123158187999296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187765) (lf 123710025162959) (lf 3424567))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (lf 128104447385737) (lf 5704818755) (lf 1071986469458690218)) (node (node (lf 12013723795) (lf 15033491552) (lf 12013723795) (lf 12013723795)) (lf 106114751783081) (lf 6241755205) (lf 1851570)) (node (node (lf 10404368998033204142098) (lf 117659019165736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279021593) (lf 5839167513) (lf 3293455)) (node (node (lf 8265006124671624773776) (lf 119860995244116) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7084401006900703232156) (lf 1843297) (lf 3391811))) (node (node (node (lf 368645) (lf 12080021509) (lf 368645) (lf 368645)) (lf 129205167038635) (lf 56630687883331) (lf 16175177901)) (node (node (lf 99516339658901) (lf 12080783412) (lf 99516339658901) (lf 99516339658901)) (lf 6863008549520194945170) (lf 7449862223) (lf 1720444884026638398)) (node (node (lf 4093911069) (lf 126455917625396) (lf 4093911069) (lf 4093911069)) (lf 106115288604825) (lf 8120770585) (lf 3490079)) (node (node (lf 3557072931) (lf 128657491050586) (lf 3557072931) (lf 3557072931)) (lf 106115691372703) (lf 7315431461) (lf 3359063))) (node (node (node (lf 385041) (lf 15436128358) (lf 385041) (lf 385041)) (lf 11879686315) (lf 44535120453701) (lf 140203907735783)) (node (node (lf 87421443301523) (lf 15033573472) (lf 87421443301523) (lf 87421443301523)) (lf 1499191) (lf 101553310987325458780586000) (lf 2040001)) (node (node (lf 2080595991) (lf 139650191573046) (lf 2080595991) (lf 2080595991)) (lf 105015911211163) (lf 1826911) (lf 3244331)) (node (node (lf 56628540153895) (lf 136355548954736) (lf 56628540153895) (lf 56628540153895)) (lf 35738356260913) (lf 127008828350631) (lf 3391845)))) (node (node (node (node (lf 1089541) (lf 3539313) (lf 1089541) (lf 1089541)) (lf 26940786663461) (lf 4765294659) (lf 1117024664621220008)) (node (node (lf 1187977) (lf 12483354682) (lf 1187977) (lf 1187977)) (lf 12819226795) (lf 129206375243971) (lf 62129722499121)) (node (node (lf 101715094462601) (lf 123155503644696) (lf 101715094462601) (lf 101715094462601)) (lf 35737953558553) (lf 52232641372183) (lf 3211529)) (node (node (lf 53330676293657) (lf 136352327729216) (lf 53330676293657) (lf 53330676293657)) (lf 103916399665325) (lf 140202833862815) (lf 3391803))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (lf 8560118009301034123428) (lf 97926090784102505085681668) (lf 1071985919098699946)) (node (node (lf 29138736029715) (lf 15704580202) (lf 29138736029715) (lf 29138736029715)) (lf 8855234388183685070992) (lf 14027432139) (lf 16712007864)) (node (node (lf 102814874558611) (lf 128654135607336) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297269) (lf 8120885321) (lf 3522835)) (node (node (lf 2885984291) (lf 131955623329876) (lf 2885984291) (lf 2885984291)) (lf 35738356211759) (lf 6510223393) (lf 3162439))) (node (node (node (lf 9887797121271134814212) (lf 12483338298) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129205167022243) (lf 118210990497987) (lf 69826572574827)) (node (node (lf 6641530511650192507012) (lf 12483436602) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387139475112755220) (lf 14966989007) (lf 140203706269886)) (node (node (lf 10805813403) (lf 139650057355316) (lf 10805813403) (lf 10805813403)) (lf 7084382990303170461848) (lf 6241869851) (lf 3309861)) (node (node (lf 3557138469) (lf 126458870415456) (lf 3557138469) (lf 3557138469)) (lf 140200551866551) (lf 195720318058532) (lf 3391835))) (node (node (node (lf 9961593105864873607174) (lf 16643981317) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686309) (lf 128107132035271) (lf 140203773485287)) (node (node (lf 118208171548823) (lf 15704662122) (lf 118208171548823) (lf 118208171548823)) (lf 101717107957927) (lf 132505178579145) (lf 16712081633)) (node (node (lf 6375858207) (lf 117660227125306) (lf 6375858207) (lf 6375858207)) (lf 855787295844155546) (lf 53332690034719) (lf 3211569)) (node (lf 88859811084653856798556166) (lf 35738221944865) (lf 1044962122311188646) (lf 3539301))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506535) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338443943) (lf 106115691421881) (lf 132506789404841)) (node (node (lf 1433735) (lf 1105937) (lf 1433735) (lf 1433735)) (lf 15906349229) (lf 936859236700815496) (lf 140203773452495)) (node (node (lf 6715326495144419672198) (lf 17046683665) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855785096552530086) (lf 8855446076609772716176) (lf 3187075)) (node (node (lf 14966595743) (lf 131953878499386) (lf 14966595743) (lf 14966595743)) (lf 35738222026797) (lf 69825364418639) (lf 3391797))) (node (node (node (lf 1122437) (lf 3449251) (lf 1122437) (lf 1122437)) (lf 101716168335525) (lf 15235326147) (lf 130307900334283)) (node (node (lf 1543675923) (lf 14227767303) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715651750) (lf 129207314768067) (lf 16175194345)) (node (node (lf 828746454143238280) (lf 139648178307096) (lf 828746454143238280) (lf 828746454143238280)) (lf 35737953542169) (lf 14899929238) (lf 3260685)) (node (node (lf 106113677910169) (lf 123158724870216) (lf 106113677910169) (lf 106113677910169)) (lf 106115557138605) (lf 140202699612319) (lf 3350935))) (node (node (node (lf 6198790635083801870468) (lf 1089543) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1400875) (lf 918844288368394372) (lf 13429734148749316948012)) (node (node (lf 83418980732527781374738436) (lf 17046683655) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12148170915) (lf 15906480325) (lf 876603)) (node (node (lf 120409073901723) (lf 102266661453876) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297241) (lf 6510256153) (lf 3277079)) (node (node (lf 11476983971) (lf 126458199326806) (lf 11476983971) (lf 11476983971)) (lf 69823216705591) (lf 123709957996704) (lf 3440973))) (node (node (node (lf 1417349) (lf 14362001413) (lf 1417349) (lf 1417349)) (lf 3288703019) (lf 118211393151171) (lf 69826572574767)) (node (node (lf 30238650343447) (lf 14227767313) (lf 30238650343447) (lf 30238650343447)) (lf 103916265447573) (lf 14966972615) (lf 17114800369)) (node (node (lf 12684861589) (lf 117659958689846) (lf 12684861589) (lf 12684861589)) (lf 105016045559979) (lf 14899962010) (lf 3326247)) (node (node (lf 774711505958748292) (lf 128658296356966) (lf 774711505958748292) (lf 774711505958748292)) (lf 7084410014100092207262) (lf 1612349146650951718) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (lf 127005875298467) (lf 12953575585) (lf 136905372803273)) (node (node (lf 1695919) (lf 11274616839) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 1044949476249731208) (lf 8855513644349823500462)) (node (node (lf 1253401) (lf 100065759117336) (lf 1253401) (lf 1253401)) (lf 855784546461073558) (lf 1745092) (lf 3350935)) (node (node (lf 12819095703) (lf 116561118134336) (lf 12819095703) (lf 12819095703)) (lf 35738221977629) (lf 123710025195727) (lf 3522869))) (node (node (node (lf 1105927) (lf 3162491) (lf 1105927) (lf 1105927)) (lf 101716168335497) (lf 1017924579749298371) (lf 131407411962027)) (node (node (lf 10403094675) (lf 14630469639) (lf 10403094675) (lf 10403094675)) (lf 62126769446953) (lf 1679437) (lf 16175145137)) (node (node (lf 50029725442067) (lf 105564391079976) (lf 50029725442067) (lf 50029725442067)) (lf 35737953443865) (lf 6510272597) (lf 3211535)) (node (node (lf 123708011454617) (lf 136352864600136) (lf 123708011454617) (lf 123708011454617)) (lf 12953559197) (lf 9371954918371161129118) (lf 3473729))) (node (node (node (lf 368657) (lf 1187973) (lf 368657) (lf 368657)) (lf 129204361732267) (lf 1630279) (lf 15906726093)) (node (node (lf 99516339626131) (lf 11274616849) (lf 99516339626131) (lf 99516339626131)) (lf 12282388627) (lf 6376005711) (lf 1933500)) (node (node (lf 1286173) (lf 117659824472116) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 8120967241) (lf 3244315)) (node (node (lf 15235113123) (lf 139652339056726) (lf 15235113123) (lf 15235113123)) (lf 106115691405471) (lf 15772442819) (lf 3342673))) (node (node (node (lf 1679533) (lf 15033171973) (lf 1679533) (lf 1679533)) (lf 7315267629) (lf 8486430125394151096454) (lf 132507192090855)) (node (node (lf 47832447049751) (lf 14630469649) (lf 47832447049751) (lf 47832447049751)) (lf 828761849185206420) (lf 62128917192783) (lf 17114603713)) (node (node (lf 2214846487) (lf 128655075131446) (lf 2214846487) (lf 2214846487)) (lf 103916399583387) (lf 53332555817045) (lf 3457321)) (node (node (lf 56627600613411) (lf 131957099724906) (lf 56627600613411) (lf 56627600613411)) (lf 9371810785588483047582) (lf 131407277777095) (lf 3514795)))) (node (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (lf 8486322021408760414342) (lf 12953460897) (lf 1117024664621465768)) (node (node (lf 270353) (lf 12214255623) (lf 270353) (lf 270353)) (lf 11879702695) (lf 120410416455883) (lf 62129856946257)) (node (node (lf 84626873552489231146975240) (lf 116558433779736) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 31339772813337) (lf 14295793812) (lf 3514795)) (node (node (lf 1318945) (lf 126456722931776) (lf 1318945) (lf 1318945)) (lf 106115557187757) (lf 140202833862871) (lf 3473719))) (node (node (node (lf 581639) (lf 3342715) (lf 581639) (lf 581639)) (lf 128105521225897) (lf 5167980613) (lf 8781713157805590528170)) (node (node (lf 12013756563) (lf 15435874311) (lf 12013756563) (lf 12013756563)) (lf 132503030849705) (lf 7315497029) (lf 2039929)) (node (node (lf 87421711769747) (lf 119858042454056) (lf 87421711769747) (lf 87421711769747)) (lf 106115288719541) (lf 6510272585) (lf 3326223)) (node (node (lf 8265006124671624741008) (lf 123159530176596) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1564735) (lf 53332689952801) (lf 3178821))) (node (node (node (lf 368669) (lf 12080685108) (lf 368669) (lf 368669)) (lf 102816082649251) (lf 56630687948871) (lf 1080994218401956012)) (node (node (lf 117108525703317) (lf 12214255633) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 100949364644900102929465414) (lf 17114718431)) (node (node (lf 4093878293) (lf 128654940913716) (lf 4093878293) (lf 4093878293)) (lf 136902151184553) (lf 1794139) (lf 3211553)) (node (node (lf 29140078370853) (lf 131956025983066) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117047) (lf 23891640388) (lf 3473751))) (node (node (node (lf 647185) (lf 15704342533) (lf 647185) (lf 647185)) (lf 11611234469) (lf 4899528773) (lf 132507192058063)) (node (node (lf 100615582834835) (lf 15435874321) (lf 100615582834835) (lf 100615582834835)) (lf 1396149973103861798) (lf 114912858317001) (lf 1974497)) (node (node (lf 6375596059) (lf 105565599039546) (lf 6375596059) (lf 6375596059)) (lf 102816351084699) (lf 53332690034775) (lf 3309867)) (node (node (lf 56628540137507) (lf 139654083887216) (lf 56628540137507) (lf 56628540137507)) (lf 35738356260897) (lf 131407143297191) (lf 3424613)))) (node (node (node (node (lf 73733) (lf 3252619) (lf 73733) (lf 73733)) (lf 10920724719606218145828) (lf 5033746499) (lf 1925227)) (node (node (lf 1319057) (lf 12885426183) (lf 1319057) (lf 1319057)) (lf 16040452267) (lf 129207314784459) (lf 1657386792662171728)) (node (node (lf 88520954912905) (lf 126454038577176) (lf 88520954912905) (lf 88520954912905)) (lf 66524816023607) (lf 1540282755446259734) (lf 3227913)) (node (node (lf 87046200935750735069642768) (lf 139650862661696) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916399665309) (lf 122610245099727) (lf 3178813))) (node (node (node (lf 1630343) (lf 3441023) (lf 1630343) (lf 1630343)) (lf 8560081976655523119240) (lf 112713432342723) (lf 1941613)) (node (node (lf 29139004465171) (lf 16107044871) (lf 29139004465171) (lf 29139004465171)) (lf 8855301943827497320592) (lf 13758980293) (lf 1040491)) (node (node (lf 120407060603027) (lf 131952670539816) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719529) (lf 5839069209) (lf 3195157)) (node (node (lf 11208532131) (lf 136353669906516) (lf 11208532131) (lf 11208532131)) (lf 35738356211743) (lf 12986944728738600452128) (lf 3211591))) (node (node (node (lf 1286289) (lf 12885991488) (lf 1286289) (lf 1286289)) (lf 837765199746654370) (lf 127007083520195) (lf 69826572574823)) (node (node (lf 7822122132367603810436) (lf 12885426193) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1387141674136010772) (lf 16040730831) (lf 2089209)) (node (node (lf 10537361557) (lf 102266795671606) (lf 10537361557) (lf 10537361557)) (lf 9150449853405433594008) (lf 6376087579) (lf 3162407)) (node (node (lf 88253503491431971867082756) (lf 128657893703776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866543) (lf 1892455) (lf 3342685))) (node (node (node (lf 1302673) (lf 16644087928) (lf 1302673) (lf 1302673)) (lf 12685025453) (lf 128106595147913) (lf 131407411994831)) (node (node (lf 118209782161559) (lf 16107044881) (lf 118209782161559) (lf 118209782161559)) (lf 105015777091751) (lf 132506252353737) (lf 16711950529)) (node (node (lf 86441664369572614550798358) (lf 119859250413626) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 846779546229620890) (lf 69825498701911) (lf 3244337)) (node (lf 96218610196643) (lf 11806208975238779568176) (lf 1071984270166769830) (lf 3359079))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26fc4e6852f13c5 0x151429989c493f7 0x26cc29c89b693fb 0x27ee4fd89fd93fa) (w 0x27fe18c831f1291 0x27fc4b083291289 0x14e429e89a69403 0x27142a789a29407)) (q (w 0xcc44954a039406 0x2582503c961140b 0x3642894a098652 0x283606c85109417) (w 0xca448e895313f6 0x283e28c86b90666 0x14a2508c2090bf9 0xd0c0944a1381fe))) (q (q (w 0x109c2128632942b 0x28663648980942f 0x1cba50dc72f00f9 0x1c03e8709106a) (w 0x287e0fb81f9143b 0xc4418c82eb12a5 0x288e23285229443 0xdea508c6b31421)) (q (w 0x1592512c2c5072a 0x28a62528a278b4a 0x28ae328864f00e1 0x28ac367836f0c71) (w 0x1afc4c089df0282 0x169427589e50d86 0x23d4438856b0aca 0x13d438787ce945b)))) (q (q (q (w 0x12c423a87798ef2 0x175c34f81f90492 0x205c17b85e10c42 0x1e443ff880b0fea) (w 0x196c38d87110e26 0x27744108823104a 0x278c51085cd0d72 0xa144b586b513c2)) (q (w 0xf7437086df0c7e 0xe8c1bc86cf076e 0x6e4168825104ca 0x5240a0801b00e2) (w 0x1afc36389e51302 0x128424b89df0ace 0x28b424884a509c6 0x22d443888f30996))) (q (q (w 0x10942874a2191ea 0x2772516c4c10956 0x10bc103844f0bca 0x7b40ed84311272) (w 0xa0415385d90bae 0x110c2874a2f8c7e 0x254c51780711463 0x1acc16882c50036)) (q (w 0x23d445a887106f2 0x28ce41887ca945f 0x95c0388a310035 0x1ffc3fa8a2f049a) (w 0x2084411871b0e22 0x168436b89c5141e 0x26544f18a2d0aca 0x2441ef86e50dbe))))) (q (q (q (q (w 0x23d445a88711442 0x5040a481470c3e 0x27ea510c6bf13ca 0x28842b285a10dbe) (w 0x1de2516c6bf13ca 0x92421d8439099a 0x17642eb869f0376 0x205c2f185e10c42)) (q (w 0x1c4c3ff880b0fea 0x208c412871b0e22 0x277418f86b91042 0x1964344899513c6) (w 0x1b744b586e50dbe 0x19541bc89e10596 0x158c038826504f6 0xf7c51684910982))) (q (q (w 0x23d443888f30512 0x27940a083630c7e 0x92651089b70d7e 0x1f427a8a330e59) (w 0x196c0fc80ef0d3e 0x173429689dd138a 0x39421d843903a2 0xbdc17c85d703da)) (q (w 0x1c4c3c887f5102e 0x208c412871b0e22 0x22cc18f86b91042 0x1b7c4f1477991e6) (w 0x25ac4ca8779145b 0x27841db83dd07a2 0x944142865506f2 0x125c00d807105a2)))) (q (q (q (w 0x16942b284e10942 0x21c412480910996 0x51c31f88f5116a 0x1afc4f281410292) (w 0x1e42124ca21136e 0x28864108779907a 0x14544fd4a2f85ee 0xca4519c2db0176)) (q (w 0xe842d0899512a6 0x9242b283830736 0x1afc4f286b70f0e 0x23d40a08a2b13be) (w 0x20c43904a3590e2 0x1c51bc05d0e0a 0x208c3888a349473 0x26544a983290d72))) (q (q (w 0x1304263839b0742 0x23d4438828700e2 0x174400d4a3582c2 0x129c31d4a3b8b9e) (w 0x1c140034a3d8b9e 0x26dc38380c1147f 0x133427a85150f96 0x107423a80bb0862)) (q (w 0x178416d85d70d3e 0x1ffc3c387f5102e 0x209438d87110e26 0xca435c88211046) (w 0x26540388953095e 0x19041cd83a30742 0x17444ee89df0cb6 0x23cc459886f0b9a)))))) (q (q (q (q (q (w 0x6e41c188f510e2 0x290632d85e288eb 0x76c49c820313ba 0x1c443ff878705b2) (w 0x1ae441088230e36 0xe844ca89530652 0x290e0f683830736 0x18ec27282a30121)) (q (w 0x74452189df0c6a 0x11d647a88b508ea 0xaa44ee8207054d 0x1a7c35286590cb6) (w 0x10c449c84c909da 0x205c16c85d703b6 0x1c4438987870fea 0x169441188250122))) (q (q (w 0x126c19485650d72 0xe844ca807112a6 0x19044f2839b0746 0x6c51e89df0d7e) (w 0x23d445a887108ea 0x51c0a48a350706 0x11d61b7816106d2 0x172432c85e313b9)) (q (w 0x1c8a51ac63b0c72 0x290e02e870b8e16 0x1f4062872f8e5e 0x145433083bf136e) (w 0x27744b585e305ee 0x2441448207040a 0x7b451a8499097e 0x22d447988b310de)))) (q (q (q (w 0x28d605d84af11ea 0x67c39188350ead 0xefc0a980c300ba 0xffc20289b712d6) (w 0xa9c1548515061e 0x126425f80910d0a 0x23d445a88f310de 0x242391c0bb095e)) (q (w 0x18e4522c6850d06 0x5340598a350e46 0x28ac36089e5116a 0x23d44e886c513be) (w 0x29144f2472390e2 0x5240a189d10d82 0x18e42e785d10036 0x23d445a88710c76))) (q (q (w 0xe8c24f8070946b 0x23d443886c113a2 0x7743918938948f 0x1eb416c82db03b6) (w 0x1c4c3c887ff0f0e 0x208c412871b0e22 0x278c19486b91042 0x279437086df13c2)) (q (w 0x742391c9d10d82 0xb64524c1ed03a6 0x1c443ff87870bc6 0x1ae441088230e36) (w 0x19f44ee8a2d0652 0x6c2e886350cb2 0x254c24e87230286 0xe8c1d0899500e2))))) (q (q (q (q (w 0xda40b0836d0736 0x23d445a88710706 0x274436089e5146a 0x27440a08a2a8e47) (w 0x13944f28a350d82 0x21c415280910d06 0x28b60c588f5116a 0x24436083df13c9)) (q (w 0x22d425384a313a2 0x1b7c4f24a4b91ea 0x742526c9d10d82 0x1c404882850542) (w 0x6c5268141094a 0x18d431e84c11496 0x23d41bc818b145a 0x293e43888b51476))) (q (q (w 0x21c40a08a2b1479 0x6c5268a5191ea 0x21c445a8a4f05a2 0x293e05d8512949b) (w 0x4e4529ca2b0d9d 0x14a252ac87111ea 0x39407689c508ba 0x1c1400380c10156)) (q (w 0x1744d387210e0e 0x14544db843b0872 0x175c0ea81dd0862 0x1c4439c87f50bb2) (w 0x1ae441088230e36 0x25ac4a9863f0632 0x21bc16582c50d9e 0x1c1620d88f31166)))) (q (q (q (w 0xde45168a4b0c79 0x22d451d812d0e0a 0x53c52689e310e2 0x1c1652a814d02be) (w 0x1fd417b8a490bb1 0x208c38d87110f22 0x18fc18f86b91042 0xf4431a896b132a)) (q (w 0xde41db8a2d07ba 0x2794382801b05a2 0x22d451d89d10d82 0x1c1652689e310e2) (w 0xde45168a2b0c69 0x504528801b05a2 0x22d44388a3b0e0a 0x10c4289470591ea))) (q (q (w 0x1c1409e8a528e73 0x1c8a382c8f510e2 0x58447a88711456 0x130403847238e0a) (w 0x21be31a863d050e 0x27945238a2b1469 0x52451d886f148a 0x1c140b08723028e)) (q (w 0x1c1647a88b510e2 0x6a391c3a5148d 0xdfc516c2d105a6 0x27442b584a70e46) (w 0x1c1445a88710d82 0xe941d18070946b 0x23d4438849d148f 0x29361d28a2a9493))))))) (q (q (q (q (q (q (w 0xb4c00d8a490c76 0xf841be838105a2 0x1c1447a88b510e2 0x2932524ca3513ca) (w 0x2924522863510e2 0x22d447a8a3513ca 0xb4c525801a94a3 0x29441bf837d05a2)) (q (w 0x27945248a450c7a 0x23d445a8871146a 0x12645234a358e0a 0x27941f083df0122) (w 0x23d445a88710e46 0x28d4359837f0702 0x293431c47238e0a 0x22d443883e1148a))) (q (q (w 0x1acc1bf838111ea 0x28d63918705146a 0x2916360856b13a1 0x1c143918a3513ca) (w 0x1c141b78a448e0b 0x1c0ee8a368e47 0x28de22289fa946b 0x13244e28451134e)) (q (w 0x64404884dd0b52 0x18bc51d86dd0172 0x23d445a88710d6a 0x291605d85e10c5f) (w 0x147c04885a91389 0x2e42ba80e50322 0x18cc51d862f0dba 0xb6c05d8a450cb2)))) (q (q (q (w 0x1c443ea87ff0f0e 0x1ae441088230e36 0xe0c47a88b510e2 0x1ad2317c9e30652) (w 0x1b7c31747d58b92 0xb6a317c7d513ba 0x254a522c7110f0e 0x293403889950c5e)) (q (w 0x21c41d2839b0742 0xdac12d825511ea 0x2794382836706de 0x169404843678e46) (w 0x1b6c1bd462f8b4e 0x143c4fd47238d66 0x139c04885ab148f 0x1fd42eb8431085e))) (q (q (w 0xc4c35c88230e22 0x254c00d899513c6 0xb4c37286df12d6 0x21c41bd82cb058a) (w 0x18cc31f88f5116a 0x1b044f287230dae 0x96c2b589d106ce 0x279436d870504ba)) (q (w 0x1c8e2b589d10d82 0x1b3c524c6290d69 0x1b721b8c3711497 0x27941b886cf0c4a) (w 0x1c8c2b689d10d82 0x292a1b8c70506ce 0x1c141b8837706ce 0x18cc275856486cf))))) (q (q (q (q (w 0xdde0fa82f686e3 0x1fe2312c0e905f1 0x20a42eb87238e2a 0x292e29889a68ff3) (w 0x159a528c1490acd 0xb72529c37b0326 0xdac35a4a558176 0x18c4315836b8d9e)) (q (w 0x1b721b3c70506ce 0x15b2382c3e10b56 0x206c4024a5786ea 0x178c52dc79714b3) (w 0x3b450f4a5d85ee 0x20e44114a5f81de 0x1ad2531c7f514c3 0x10c42ed4a658b9a))) (q (q (w 0xf841ef809094cf 0x1b3c124856694d3 0xd9c4ef86c513a2 0x1b1423a89d094d7) (w 0xb640e9836713be 0x1ae441187110f0e 0xe844a983290706 0x278436289d10ace)) (q (w 0x1b7c4f18a6b0dc2 0x1afc4f286e5132a 0x159a536c36713be 0x29ac5368a6f86da) (w 0xd9c4ef86c513a2 0x277c35f89e50dae 0x196c4ee4a6b86ce 0x1acc21486210c02)))) (q (q (q (w 0xdec25582470536 0x18fc36684c106fa 0x18bc1ef85a514d6 0x1c6c40588b511ea) (w 0x27144f18a0f1042 0x265436289d10b42 0x1b844f086df0dca 0xd9c4ef86bf13ca)) (q (w 0x12fc51942478922 0xe8c4a980710652 0x1b3c1c183a50742 0x1c443c3856b048e) (w 0x27144f18a0f1046 0x1b7c37289950b42 0x21c447a86c513a2 0xd9c4ef86bf13ca))) (q (q (w 0x92612486ce848f 0x277c36289d1048e 0x74c23a462186ce 0x1c443c3832905b2) (w 0x278c4f08a0f1046 0x1b9436f86e1132a 0x1afc4f285a1138a 0xe0c36289d1048e)) (q (w 0x277c31083a112a6 0xdb4310447586ce 0x1b72123c24708ea 0x29ac35f89e506d2) (w 0x11d61b389df048e 0x15a424b8a690db9 0xe941d1807108ea 0x274447a88b510e2)))))) (q (q (q (q (q (w 0x277c35f89e50d8a 0x11d61238a6b06ce 0x91c362856713a1 0x11d4124836713be) (w 0xd9c4ef86c513a2 0x130413d8070848f 0x129c12e801a8493 0x1c4126809086cf)) (q (w 0x5040a3849b0942 0x1c424b809088eb 0x11d400d825104ae 0x11d60a08149028e) (w 0x10b4310c5cd0035 0x202e15280908c5f 0x283e101860b0bf9 0x202a519c25d0c79))) (q (q (w 0x10e42ed480b89d2 0x29ae41e87fe94d3 0xc2a536c4650a51 0x1e1a538c2c3067a) (w 0x207c3e04a6194c2 0x29ce23285fc8f83 0xb7253ac7f50bb5 0x215642a80230042)) (q (w 0x20a23b1c81f0ec5 0x1c4453a4a779036 0x16842964a759046 0x2094413881694f3) (w 0x208253ec6a314f7 0x20f441d4a7f94d6 0x1e2a541c8211503 0xd4435e4a858e46)))) (q (q (q (w 0x1f4641c87d0950f 0x1f4a544c44f0a51 0xce418547178e2e 0x1e1c16e47d38586) (w 0x2a364118a8b9072 0x1e3a547c3ad00e1 0x19642fd478f8e32 0x29de53b876e9523)) (q (w 0x1e12549c5970a4d 0x12942b64a959502 0x1c543b74a978b3e 0x20a452c85e29533) (w 0x2a7616583089537 0x15aa54fc3a106f5 0xe6c1bd4aa1894e 0x16a40484aa38596))) (q (q (w 0x2a9e3098a86954b 0x1eb438988250d71 0x209441387ac9553 0x2ab641086b89557) (w 0x2ac641d8aaf8e36 0x20923a6c8310e99 0x20f43d44ab38e26 0x11142874ab58f22)) (q (w 0x2ae6232852a956f 0x1da23a5c7ef0e95 0x195403847698ef2 0x2aee41c87f48cab) (w 0x1ae255ec8390f0d 0x1e7c1c84a8d951a 0x2afe55e87aa8f3f 0x242560c44f0bc1))))) (q (q (q (q (w 0x11942fc4ac38542 0x2b1e55d876a958b 0x2b2616583dd06f5 0x2a72565c2090bf5) (w 0x197c2f14a9d8796 0x2b3e32f85e0959b 0x176a32ac6530ca9 0x1b52568c0250046)) (q (w 0x209c3b64ad38b02 0x1dc638c87708edb 0x179256ac29f06f1 0x1c6e556871b0ffe) (w 0x11ba556c1490701 0x1acc31a4ad78846 0x1f4387873695b3 0xe54175470f8fca))) (q (q (w 0xad420c4737858a 0x1f8641887e08fcb 0x1e8256dc4510bc1 0x29ac3f947a1906a) (w 0x2b7e54282e095bb 0x1af2570c5c90bf1 0x208c35c4ae38622 0xbda573c71115cb)) (q (w 0x7b43004ae983da 0x2bb616287d495d7 0x14aa573cae70f0d 0x2bc62ca8aef88c2) (w 0x902579c2010615 0x20a435c4af583fe 0x17e238ac76f0e2a 0xeac176476f88c6)))) (q (q (q (w 0xd540d7812895ef 0x2bee10685fa95f3 0x90a547c3af151d 0x2bfe19f8afd8412) (w 0x112a580c0b5020d 0xb6a581c425097e 0x1c1c51f4b058186 0x28fe2b288f08e0f)) (q (w 0x2c1e121820911b1 0x28fe2ba857b147d 0x172584c1db14d1 0x18fc2ec47218e42) (w 0xca41c282d89617 0x2c3e0f685e2961b 0x100a588c3850801 0xbe2589c199077e))) (q (q (w 0x101258ac3bf01de 0x1f258bc27104d6 0x20d4384472f8e5e 0x2c6632085d68e13) (w 0x179258dc43b0bad 0x18fc3674b1d83ea 0x2c861dc82f8963f 0x13cc3524b2381d2)) (q (w 0x2c9e279869e964b 0x2ca619e82c305d5 0x1ec2595c6690bc1 0x1fd42ec47198e32) (w 0x17f2388c8230e22 0x83c30047b1841e 0xc441918b06965b 0x1782583c0a1013a)))))))) (q (q (q (q (q (q (q (w 0xabc3504b2f8cb2 0x2cce1c288dc9663 0xb7259ac53311d9 0xabc1114b3783b6) (w 0x2cee0ed85da9673 0x4a44664b3d8862 0x27c04e83110666 0x213c2e58620967f)) (q (w 0x5c2e946219112 0x7dc2f14b41802a 0x2d1607f81289687 0x17243194b47919a) (w 0xc441968b469693 0x4a25a5c09f013a 0x176a5a6c0ff0682 0x2d4616e8b4f8a16))) (q (q (w 0x76c16c8a8514d1 0x2d4e413880294d3 0x209c3ca4b55907e 0x2d5e0fa85e28f2b) (w 0x12325acc0c305b9 0x2745adc4650c12 0x18fc2eb4b5d8146 0x2d862a2890496bf)) (q (w 0x1ad25b1c1db0bb1 0x3644664b659682 0xccc5a388d896cf 0x27c04e8311063e) (w 0x2da606982f0968f 0x2cba5b5c0bb0e71 0x17445194b2f889e 0x2db61db82f69467)))) (q (q (q (w 0x17825b7c5531199 0x76c16c4b718cb6 0x3fc1a3812896e7 0x233406c812a96eb) (w 0xc4418c832311aa 0x10625bbc09f013a 0xdea5bcc3b70706 0x1a4c3194b7b858a)) (q (w 0x2dfe41e881296fb 0x2b4083483b9076 0x2e0603f88890236 0x1ae25c1c53911e9) (w 0x39417c4b858652 0x2e262a288e8970f 0xb6a5c5c6410bb1 0x1c4e38980bb0f12))) (q (q (w 0x41a5c6c48711c9 0x1fc44480d901a6 0x10c40e985da971f 0x2e4e5c385269723) (w 0x23423f6c7ef0fd9 0x2382583c335160e 0x3940914b958dca 0x1cc403e4b978176)) (q (w 0xbe452f82f68e63 0x2e6e40d88189733 0x2d2e5bb8b4b11b1 0x2dde15786411649) (w 0x2e7646886130919 0x1234247844108e1 0x28c04e88890106 0x2e8652c87d6973f))))) (q (q (q (q (w 0x2c045d1c0b306f5 0x2b3c47c4ba5820e 0x2ea605b814a974f 0x24225d5c07f00be) (w 0x2e561e383b9172a 0x197447c85c911f9 0x18c41c04bad8cbe 0x233407f88d8975f)) (q (w 0xc0e18186b49763 0x1e423cdc7b30f35 0x18c42b64aaf955e 0x1d2641387489767) (w 0x1ad23fbc8270fed 0xb2c1874bb58596 0x113c2288b8c976f 0x1a925c6c0a3013a))) (q (q (w 0x19142ec4bb9855e 0x75c1c682d89777 0x2ef628c89fa83af 0x14525dfc53311d1) (w 0x175a5e0c029005a 0x12aa56ec5e115ba 0x114456e4bc3884a 0x1cb6418872c978b)) (q (w 0x14b2563cac70441 0x23140484bc7831e 0x2f2e36389c89793 0x2b0a5dbc3dd176d) (w 0x63c2934ac3807a 0x2f3e36489d4979b 0xc6c5e8c3b905ed 0xf5407d830897a7)))) (q (q (q (w 0xbac0b380de97ab 0x64c1f64bd785de 0x1b403783b497b3 0x1ec62e687b097b7) (w 0xfa61f5808b07d1 0xfae0c781930a4d 0x2f76036806b0cad 0xc1a5efc20f061d)) (q (w 0x20c43de4be18412 0x1dee22c877b0f7b 0x21ba5f1c6e5131d 0x2f961c0837902c2) (w 0x148a5f3c4a3085d 0x119c4db8be98b2a 0x245c048801b0aa6 0x219407f81050206))) (q (q (w 0x3825f5c8a911d2 0x8b420c83950732 0x24422d84f9091a 0x2f540d7801b0256) (w 0x268448b80f7008a 0x26cc4fd853d0a82 0x23a443286b717d6 0x8041028a9d1152)) (q (w 0x2fae19f82cb060e 0x2fb62cf86c11369 0x26fa5bfcb7f0ffd 0x27ea5f5cbeb0dea) (w 0x1bec4db4bef8df6 0x2fce37c89bc97e3 0x245c5fac04515f1 0x26fc4d989fb0a82)))))) (q (q (q (q (q (w 0x6040ae81b297ef 0xaa40f6823a8367 0x2fee2d086dc97f3 0x1a842f181d317f1) (w 0x1fd440c88050bb2 0x208c41488391036 0x18fc12d8a3c97f3 0x1ae42cf8bf90122)) (q (w 0x253422e83190a46 0x28ec35a82c5145a 0x1afc36089bb136a 0x197c45488e910ca) (w 0x2ff622e85229477 0x3f45f58a3b12c9 0x1bd44df80f9008a 0x2ffe37289c11366))) (q (q (w 0x26ec4da83670ac9 0x22a443286bf0d82 0x19a43ff85e286cf 0x18dc3f989bb107a) (w 0x2c0c21386ab0bb6 0xa8c245848d0862 0x6c10c845d0536 0x90c0e981ed037e)) (q (w 0x26f415d8611048a 0x219402280f917fe 0x2fac2ef89b31152 0xdf231bc6e51382) (w 0x41c2d1818906ce 0xd9e36089b51152 0xd9c3ffc2d31745 0xd9e4e0839b17d6)))) (q (q (q (w 0x2e8e0c184151749 0x1b944d9863706cd 0x18de52a812a86cf 0x90c120841703a6) (w 0x1e1c3c882fb03da 0x208c4108839107a 0x1af23c3c3190d72 0x1dfc1584a558c26)) (q (w 0x1ee4276881f0d46 0x10c420e843d090e 0x113c11d81d30bb6 0x2b3456781ed03f2) (w 0x19143fa8819100a 0x2fe441c881b0c86 0x11cc10d88231052 0x1314243477f8cbe))) (q (q (w 0x1c4367845d087e 0x1cdc0e082770036 0x253416280cb06f2 0x27043bf86b90632) (w 0x218c47489bd0dca 0x25941f988a911ce 0x29544df841717d6 0x49c0948163082a)) (q (w 0x299a5d2c865008a 0x113c41c848b0fea 0x2fe635c871b1046 0x25345ffc2c506f1) (w 0x74c14d8bf90632 0x9140f681bf0432 0x26fc5d286110486 0x22a420b841514aa))))) (q (q (q (q (w 0x4a45f589650bbe 0x105e1b389b3008a 0x2e961bd81b30831 0x26d25fcc25d06f1) (w 0x2fb436080910b46 0x14b45f6c8a911d2 0x27045448ace9803 0x201430889bd0dca)) (q (w 0xc8c35c88291036 0x26fc5f58965122e 0x1c1455286dc9807 0x7a412a837c954b) (w 0x106416282d10366 0x26ec1cd86fb174a 0x8f40e985d90c82 0x3002602c8e910ca))) (q (q (w 0x7b42278c05056a 0x20e43fa8acd159e 0x20a440d88051046 0x259448b83230d72) (w 0x1b944e08bf317d6 0x26cc37a89bf1806 0x171a1b3c41706ce 0x1374048441789f6)) (q (w 0x81c294852301fa 0x11940228243091a 0x183435e4c018c1a 0xe6c5d184189807) (w 0xd9c4dc8c0117d6 0x2e8e47488a91366 0x17f4296820717d9 0xe6c37d8ba50d66)))) (q (q (q (w 0x27046008ba311d2 0x119445488e90dca 0x26cc1b389b90c1a 0x24426e85229747) (w 0x23a402280fd091a 0x7b417d4ba59152 0x6241bd86b30bfa 0x20f43c887ff020e)) (q (w 0x245c19186b91042 0x39460189bf174a 0x11945f589651152 0x26cc1b389b90c1a) (w 0x2e965d18413056a 0x26ea552c6d71549 0x2fb44e04c0395c2 0x2e94552c52d154a))) (q (q (w 0x11944748ba3056a 0x22a44d983671372 0x196432e8c0286cf 0xbec0728aa49747) (w 0x1ae4410883d0f22 0x2ef2552c8a911d2 0x2e9630983670df6 0x10643ff81830219)) (q (w 0x2fac1b385190736 0x1e1c4df4c039152 0x2e9407289650d7a 0x28944a6810b008a) (w 0x2fac3ff810d0312 0x104c45483670a32 0x114247410b9806 0x146437a8bf68827))))))) (q (q (q (q (q (q (w 0x245a085c10b06ce 0x1140944367808a 0x7240e383788f0f 0x2fde0e081e8974b) (w 0x300e057815f01c1 0x26ea602c61313f5 0x2ec16d4c078c82 0xe0c1bc4c098706)) (q (w 0x2f8e1f98be29817 0x107415884ef0ef5 0x175c350869f03ba 0x96c1bc477b8bb2) (w 0x7e458f877a981b 0x27045668acf0cbe 0x229c37d89b717c6 0x11cc1f9821b11ce))) (q (q (w 0x208c41c87f50822 0x20a440d88051032 0x25941a4894d0d72 0xc441ab89bf17d6) (w 0x26f430689b90216 0xd5448b85410c22 0x2f8e0858357137e 0x26e44dd846515c1)) (q (w 0x2b8632c865f0cba 0x28b61bc8a3d1459 0x2fb42b284750acd 0x19044dd8a2d04b6) (w 0x22a447488650c7e 0x2b3a23ac6c1136a 0x1acc56a477b8ef6 0x119410385fd0bfe)))) (q (q (q (w 0x229c144877b1372 0x2b84239821b11ce 0x7e43bd4a2d9366 0x6242b6477b959a) (w 0x17f4083862f147b 0x2a9429681ed0ffe 0x2fb43bd89b908ca 0x1b044da8475145a)) (q (w 0x270457086fb136e 0x239c45388650dca 0x11cc1f9821b1152 0x20e43fa841106aa) (w 0x206c40288191046 0xd244a686b91052 0xd5c4df8beb12ca 0x26cc5f1810b0622))) (q (q (w 0x18be40f87b888eb 0x2fca3bdcad906f1 0x1c2c3be447588ea 0x11d2385c2b100ba) (w 0x26fc1aa89170a82 0x1a085c10b06ae 0x163429144758e12 0x1df62a789b68e13)) (q (w 0x1ca602e87e30e51 0x1df23dccb1f0d49 0x42c3fac9a10df6 0x26ca085c6f5137e) (w 0xa4417b47ff8a7a 0x153c4d042938526 0x206613d8260900b 0xde2396c72d00f9))))) (q (q (q (q (w 0x18fc350481b84aa 0x192c3268070945b 0x2b5635f89ba954b 0x1e2256cc18d06f5) (w 0x18ac2b54789904e 0x2f8e022812a95c3 0x17f25f5c4650909 0xc5c3124bed8846)) (q (w 0x245c0658a3a97e7 0x1dfc35c832317de 0xb1439b82ed046a 0xf3c1f988e710c6) (w 0xf2c4b283d11382 0x42c2058409081a 0x28ee4dc86f5137e 0x15fc072852b1365))) (q (q (w 0x1e4436a82f90aea 0x209c41e847f107e 0x1ae441288210efe 0x218c51d894d0632) (w 0x25941db83f311ce 0x26fc205840d0796 0xf444e0865f0dea 0x1bec4db89b90216)) (q (w 0x1e4623085228eff 0x1b542ba857f1366 0xc8c1b382429477 0x209456686b903da) (w 0x20fc51d43679006 0x26dc3bf8367104e 0xf3c04883b70df6 0x259445488e9079a)))) (q (q (q (w 0x1bd44df840d0796 0x27044de865f0816 0x1fd44dc810b07a2 0xd9e37c86f5137e) (w 0x26cc2e4867f1589 0x1b5435f857f1376 0x27ec60089168eff 0x209c41286b90646)) (q (w 0x18345d1877f107e 0x26fc45488e908c6 0x1724300477f8b6a 0x172433f86328feb) (w 0x1dfc4024803894a 0xf341e78091076e 0xf444e088a911d2 0xd9c20683cb12ca))) (q (q (w 0x26fc4de810b0816 0x42e37c8bf10dea 0x121a1b3c46b0c01 0xc9c20043d189ee) (w 0xb2c5f0440d833a 0x201613a82be8eff 0x2f0a412c02d1605 0xa46014827897e)) (q (w 0x6ce04f81b29477 0x7a20f3c02b03cd 0xb422641e98056 0x111e0168446889b) (w 0x852225c02d0895 0xf410c4215807a 0x85e01e82168433 0x7aa0dac09f0369)))))) (q (q (q (q (q (w 0x28415f41eb8056 0x38e01480e2857f 0x84a086c03b0219 0xec0844213807a) (w 0x41e01d81068213 0x122405c03f1015 0xe402340498072 0x6de04f81b6808f)) (q (w 0xb020d8c09f0361 0x28415e42c18142 0x38601480e0857b 0x37206fc02901bd) (w 0x28c28040dd8052 0x140e05185028a03 0x12a283c0a30a0d 0xb4224404b8072))) (q (q (w 0x11be01f846e8893 0x11c2236c03f08d9 0x28c2824471807e 0x2c0601d8b008a0b) (w 0x201256bc03f15ad 0x9dc5fb48058142 0x7e00f80429607 0x13d2021c5cd141d)) (q (w 0x9421e44f58136 0x116601b8458887b 0x7f20fdc03503f5 0xcc07841fd806a) (w 0x77e01181de81e3 0x31a158c0990561 0x25c0cf40c78042 0xace04c82b2833f)))) (q (q (q (w 0x2a7a079c03301e5 0xd045ea4a0f858a 0x2e8e1ad8786953f 0x2d925e1c2cd17bd) (w 0xd450f4b65816e 0x297e0198a5e943f 0x172003c70d000d 0x1c9402e470d8e4e)) (q (w 0x176395805c8e4b 0x1f2393c73300f9 0x1cf4055407d8e6a 0x2ae39d80aa8e57) (w 0x5fa0adc75302b5 0x1ed4210417f8eaa 0x12ee3e384ba8843 0x1b2a26bc7c909ad))) (q (q (w 0x20bc3654733906e 0x1b2e41986ca8e6b 0x56a39dc7ef0fb1 0x1fbc0bf415b8fde) (w 0x1cae3d9872a82ff 0x135a39ec83d0fb5 0x20e43ce44d7907a 0x1d5641c87dc8ea7)) (q (w 0x1082055c8390155 0x20c43af44219072 0x1dce41887728ebf 0x1cfa39ac8310e69) (w 0x20d43ac473f906a 0x1b2e41a86ca8eb3 0x1d0238fc81f0e3d 0x207c3a24741903e))))) (q (q (q (q (w 0x1d6e40f875a8e8b 0x1c32003c81f000d 0x2044393470d9022 0x1e763f187c28e4f) (w 0x1d9a03ec7e300f9 0x1e9c3c147678f4e 0x1763d3805c8f07 0x6a01dc03b0035)) (q (w 0x211400d40898112 0xbe017801a8f4f 0x6a01cc0390035 0xfc00d403d807a) (w 0x216042801a807f 0x6a043c0870035 0x222400d47b3910e 0x1f0e458801a8f6b))) (q (q (w 0x6a3e3c89d0035 0x22e400d47c99122 0x1f6e446801a8fb3 0x6a3eec8950035) (w 0x22f400d47e3914a 0x2046464801a8fdf 0x6a40fc8c50035 0x226400d482f916a)) (q (w 0x20ce450801a9063 0x6a41ac8a90035 0x230400d4837915a 0x3e00780908037) (w 0x242008c0110121 0x212404840138026 0x254018801e8123 0x1260138048803f)))) (q (q (q (w 0x12a023c027008d 0xa54402404b804e 0x20e60158b02900b 0xba3d3c01d0f4d) (w 0x9c01c402f908e 0x1ece42687b28073 0x2423dac84f0f69 0xf2c5514091909e)) (q (w 0x1f0e43687c2907b 0x1f223e3c85d0f8d 0x21d43ec47c990a6 0x1f6e42887da8fb3) (w 0x1f8a3eec8570fb9 0x21e43f747e390c2 0x204644188108fdf 0x20ba40fc87f103d))) (q (q (w 0x2164418482f90e2 0x20ce42f88329063 0x20da41ac8651069 0x21ec00d483790d2) (w 0x211655a83fe8037 0xee418d81f505ee 0x67419784049093 0x18cc13d863c909f)) (q (w 0xee418d83fe90db 0x221e1928b7290f3 0x143a444c6090d79 0x2236253849f088e) (w 0xbbc176828303cd 0xfc01e86009123 0xac01482f2912b 0x2276036814a9133))))))))) (q (q (q (q (q (q (q (q (w 0xb5401d803d0619 0x253c29c895a9143 0x14ec49248a592a6 0x20da454c9e3139a) (w 0x2462456c82f0a72 0xc22458c5390aa6 0x12a431e48b58206 0x247245cc019039a)) (q (w 0x22c645889c50a82 0x22f648d80e912d1 0x209c460c14b0ad5 0x2316288850f01b6) (w 0x2326197831b121d 0x2324495831d1215 0x12e04e804a9193 0xbb417982c703cd))) (q (q (w 0x1ad40e282ea9547 0x172c2fc4b03858e 0x22a645888a897ab 0x26ba5efc445090d) (w 0x2fbe4f189250aa2 0x2fc64d385531229 0x2fc42a785551239 0x173c35a4bef97de)) (q (w 0x22404285b097e3 0x174416386b497ef 0xac01482ee9803 0x303e04585b09807) (w 0x25d2608c4eb0d26 0x304e4a189ed163a 0x52a60ac08b0b5d 0xf1c4b04c17831a)))) (q (q (q (w 0x139c2384c198776 0x141626e85049837 0x307601f803b0a51 0x307e27384e3085d) (w 0x308631e886d04bd 0x18d2611c08f09c6 0x1802552c25d154a 0x6340a64c25841a)) (q (w 0xc8c190890a984f 0x24ac19a890e9853 0xea41764c299852 0x13bc3974c2b81b6) (w 0x9745f24c2d89e2 0x30742158528985f 0x1374273848c9863 0x16a42d580129867))) (q (q (w 0x30de1278638986b 0x30e636186c112fd 0x24aa443c385110d 0x251261dc9290632) (w 0x30ee61d83210656 0x30f6497832b1291 0x30f419883291251 0x30fe3a28730987b)) (q (w 0x1b0c620c6c913b5 0x212615788489887 0x4c00780110f85 0x1d0439248f191e2) (w 0x311e1e382f8988b 0x3126157832507fd 0x14bc625c5371341 0x313452589b6989b))))) (q (q (q (q (w 0x27bc27989aa9497 0x313e15786a2989b 0xc22628c2af109d 0xabc1ff4c5381fe) (w 0x315e07f852698ab 0x2dae2ed8b6b05b9 0x25d262ccabb157a 0x213c43c8927068e)) (q (w 0x31760ed8c5898b7 0x317e47b88b70e5d 0x203a630cc3d0d71 0xb72407c64700ba) (w 0x113c5674c63950a 0x319e33785f898cb 0x1772634c4e3104d 0x2b9c16c4c6b83b6))) (q (q (w 0x1a7a636c1db15cf 0x87a637c64309e2 0x3c01e4c7183da 0x31416d4c738026) (w 0x18d263bc38b18eb 0xb6a63cc5d104a6 0x30c2068c7b957e 0x266432e899a98fb)) (q (w 0x320632f899698ff 0xbe41498c3f01e5 0xa34148821e987f 0x25404c8224851b) (w 0x83c2358c728523 0x14b42cf8c729907 0x29b2642cc83041e 0xb3c4084c8781fe)))) (q (q (q (w 0xee44ba4c89859a 0xe1463e4c8b933e 0x32362a3892698fb 0x97a647c76b043d) (w 0x19744ef4c91838e 0x18145624c9393c2 0x255c32e8958992b 0x3266361895c992f)) (q (w 0x49a64dc32b18d9 0x31140634c9d81fe 0x327e008881e988b 0x273a650c0110f91) (w 0x443ee4ca38a72 0x329646a800f0026 0x7d4653ca2f0d71 0x27ec62b89249953))) (q (q (w 0x2ec59b4cab8a8a 0x57c05780dc995b 0x32c61058306995f 0xc401a81db0441) (w 0x32d610886009967 0x15aa65bc18d0ad5 0xe0c58f4cb9995e 0xcac6368c6b1977)) (q (w 0x32f62e886b498db 0x19744f04cbf859a 0x330e1c2840c9983 0x15923a0c741018d) (w 0x13842554cb7996e 0x14446578566998b 0x108c23c8446998f 0x332e26d85029993)))))) (q (q (q (q (q (w 0x3122666c6411331 0x1efc22c4c49870a 0x333e3048ac48f7f 0x6d2668c1ed1599) (w 0x334e093812902c6 0x30b263ec32718f9 0x12fc2b54cd58136 0x33663c482da99af)) (q (w 0x3ca39cc73918d9 0x2ec39c4c6d814e 0x2af455d81db05ba 0x1ce619586b91046) (w 0x336e361894313f2 0x13c627884b70d3d 0x336c66ec5451381 0x336e36189e513f2))) (q (q (w 0x190c322871f0e49 0x16f429b86a5003e 0x65c0cd8b45139e 0x316c0208975124e) (w 0x89443c884f080a 0x2af45cd8a990f56 0x22040ed88870f16 0xabc1928385120e)) (q (w 0x1bd44cf86f113ee 0x1b0c4f28cdb1286 0x21e625f84468b7b 0x336e2878c5b884a) (w 0x100a0f7c1ef0bc5 0x326266fc32f033a 0xb3465845bd8b7a 0x180e30186bc9963)))) (q (q (q (w 0x338619583251339 0x31ae21d864318d5 0x338e27a805d0f9d 0xa42672c1af1699) (w 0x2643514ce783b6 0x16546394ce98136 0x76c5c54ceb8b32 0x1c3e387858a9717)) (q (w 0x1a582c3271609 0x163462b4ced8182 0x6f4134824a99df 0x92e53082da837b) (w 0x143a134c0ad01b9 0x14fc4e64a618862 0x139c56b4cf18aaa 0x19bc2fd4cf38a52))) (q (q (w 0x33de0d7812a99eb 0x33e600880130075 0x122a610c6b31841 0xa3c17d4cfb808a) (w 0x5f450d4cfd85f2 0x17343f7417d89a2 0x6240834cff8b96 0x16a434386dc9a03)) (q (w 0x34161a587369a07 0x28d2633c5c918cd 0x3c4174a3583aa 0x2602683c8f50022) (w 0x91c50c4d09848e 0x32bc446856a9433 0xefc396488d8a22 0x205267ec2f919fa))))) (q (q (q (q (w 0x34365988d0b9576 0x2062687ca610bad 0x34465bd837f053a 0x1ae2689c1810b8d) (w 0x345e34f8d1594f6 0x34661bd82790701 0x291617c8a450f25 0x11c268dc27b06fd)) (q (w 0x13fc2464d1d8846 0x34860a0856a9a3f 0x1c2691c6c513e5 0x2872692c3b10766) (w 0x179250ec45508ae 0x3641764ba19742 0x34a60ee85d89a4f 0xb52695c1870369))) (q (q (w 0x2c00483ab0736 0x34be16287c69a5b 0x15aa698c52f10c9 0x1b0c42e4d3389c6) (w 0x28e269ac2c510bb 0x34c251cc43b086a 0x21a4698c8711782 0x122c665848e9a6f)) (q (w 0x1a6016802700d2 0x6d2665c6c10f85 0x34e609581270306 0x2c9269bc6f31a6d) (w 0x2c244304d3b9736 0xa40138c9c9a7b 0x350658085289a7f 0x87a6a1cc630bb9)))) (q (q (q (w 0x2d7c3674d45855e 0x21c26a3c2db0706 0x2f0443286f30a8e 0x91414b82be9a93) (w 0x19c013802b0482 0x76c6318d3c9a97 0x5bc3328c3e9a7b 0x205417c84030d46)) (q (w 0x1ff455d87790e32 0x34f40608b090fe6 0x1f2442c82af0782 0x1af4188835b068e) (w 0x217c28c884d108e 0x214436f88830dea 0x6c27984731a92 0x3437988710de2))) (q (q (w 0x2f0443280090016 0x3f40da48479a6e 0xa4013812b024e 0x211c4304b0980ca) (w 0x214458486bb00d2 0x1bc437a86f31a92 0x217444140699a6e 0x215c16286df108f)) (q (w 0x34fc41b406980d2 0x1c4638886b890bb 0x13fc2474d3783b6 0x32563378c949a7b) (w 0x1a46a6c6b9103d 0x353e006800b0012 0x21426a8c3c105ed 0xa40138115024a))))))) (q (q (q (q (q (q (w 0xd7a08ac19701ca 0xa401381251a6a 0x34d607282f500d2 0x20d26a9c25b0c69) (w 0xa42a28d558a26 0x24034881f005a 0x1f1a6abc00d0016 0x356641883bb0596)) (q (w 0x1bdc6adcd5710e1 0x357e29388369abb 0x355e6ab86fb10e1 0x20cc42b8d2d1131) (w 0x2266188831f0632 0xc32696c1af1159 0x35526b0c20507a6 0x355601680290a9a))) (q (q (w 0x240348d63903e 0x1f6c6b2c00d0016 0xaac14986a09acf 0x35ae3718d5a9ad3) (w 0x165c432853310d1 0x24034881f1782 0x35b66ad800d0016 0x240348899103d)) (q (w 0x226617a800d0016 0x170c69a812b1acd 0xfcc1e0870305f2 0x1de46ae8029004e) (w 0x1a444c8d4f1042 0x220c006800b0012 0x355c4194d359ada 0x3400580091a6a)))) (q (q (q (w 0x355e2a288709a6b 0x20cc5e088650df6 0x24034881f0782 0x220a6aec00d0016) (w 0x21926aecd5d1ad6 0x1a440f8bc10a66 0x357c006800b0012 0x1de46ae82f901ca)) (q (w 0x2444c8d4f1042 0x226669a800d0016 0x556201815507fd 0x1b5208ac1150801) (w 0x2b4a69ac6650b0e 0x170c0924ad38cca 0x214441b80ff0a4e 0xa40138d650a66))) (q (q (w 0x2c0048069103e 0x20c45e08865001a 0x24006800b1132 0xc4411d40699ab6) (w 0xc5460188569133 0xbc26a7c0690622 0x1a4014802b0756 0x35761cd83789ab7)) (q (w 0x29760fa8d4f14b9 0xc846a7ca9b0d71 0x151440f4d5f83ea 0x359e22b85e09acb) (w 0x33da423c6e5108d 0x159267bc029004e 0x2442cf8d6b894a 0xa54086814d04c2))))) (q (q (q (q (w 0xdec1bc823b0312 0xbe417d83b703da 0x2c004802b01ca 0x1a40338065004e) (w 0x211c1cd88590632 0x49c410877906aa 0x1ae41aa8029004e 0x1e8a032c8590632)) (q (w 0x2f0441a40678e1a 0x2c0068d548123 0x1943d1c7db0012 0x196006800b0012) (w 0x176a6aac35519ed 0xe443d28729096e 0xfcc426801d04e6 0x34dc16e82d902ae))) (q (q (w 0x1ae44118abb157a 0x1f241b181db0632 0x34005800900ca 0x215a00ec84710b2) (w 0x21fa00ec01d1ab6 0x358a00ec01d0dea 0x24005800d1a92 0x211e30586bc80cb)) (q (w 0xb401386111a79 0xc4c1dc8b10805b 0x2c461c78c74909b 0x207a58ac3131629) (w 0x3400580090a66 0xdfa63acbc110ca 0x1bcc63a4d3d84c2 0x96c1ef838098eb)))) (q (q (q (w 0x356e15283ee9a93 0x358e41087791725 0xc4c379881f0d72 0x340058c75106e) (w 0x1b8c44183c10012 0x35b600e885f10b2 0x220c6b6858d1995 0x2c63a88370dc6)) (q (w 0x355c63ac009001a 0x21fa665cbc110ca 0x121a665cccb0dbe 0x96c1c04d578a42) (w 0x35be1c682da9adb 0x3400580091ac9 0x21ea6b2cc7510e2 0x1f2452e865f0de2))) (q (q (w 0x2c242e4835b0fb2 0x1afc3f78d650d6a 0x1a4006800b0012 0xf0463a806510a2) (w 0x217c42c8ccb1106 0x2c0048091003a 0x3043954065801a 0x220e10385fe8e57)) (q (w 0xb6452ec26b07fd 0xf7c1bc4b09871a 0x21a463a8d309997 0xe0c08a406580ca) (w 0x1a4014802b05e2 0x19442b801d10be 0x219208ac85905f2 0x29b45e088610a96)))))) (q (q (q (q (q (w 0x7d40748875106e 0xd441a987c90fb6 0x2c004802b05de 0x215c0348029001a) (w 0xbdc17c80e500ca 0x1eb45598d4d10b2 0x340058009022a 0x21ec37e887081d3)) (q (w 0x10041ff82af033a 0xd4c1c187c90fb6 0x21fc17782f106a2 0x1e6c3d6882d0d72) (w 0x2401580e90f2a 0x1a4014800d0016 0x19442b801d10be 0x1a41888c0281d3))) (q (q (w 0x3a6074806510ae 0x1f1c08ac3a105e1 0x2401580e90772 0x1a4014800d0016) (w 0x215c00e885f10b2 0xa2c1ff401d80ca 0x1960dd82d88057 0x2142015c28f0055)) (q (w 0x21a445685411aaa 0x3a6006800b0012 0x1b7210ac2a10429 0x3fc54e428f87ba) (w 0xa6415f46fd8682 0x8245f0823b10b3 0x1a60348c0290c3 0x1c6a43acd3f0039)))) (q (q (q (w 0x414187487b889e 0x2a2e0ed8a8a9807 0x31d62e486811aa5 0x3400580090121) (w 0x14c442e88508123 0x3400580090a96 0xd1c43a485d803a 0x151c2978851106e)) (q (w 0x74006800b0012 0x34c437988709a63 0x2d3c5454d4d8122 0x76c35c88231576) (w 0x20dc69f83430f92 0x1534428801d0a66 0x246a6881f0122 0x3a2048c00d0016))) (q (q (w 0x20cc4298851193a 0x24194832b065a 0xa4013800d0016 0x20ca013c311003a) (w 0xc9c014c8710dfe 0x21d443287db1a62 0x3400580091782 0x3a6013887f0622)) (q (w 0x24193853b0051 0x9c43f800d0016 0x352a014c0e910d2 0xc94429802d0c26) (w 0x1f8c4388cf710be 0x2f04432885d1a62 0x9c43f802910a2 0x2c00480910622))))) (q (q (q (q (w 0x1a442b4027801a 0x1e8c40f4029804e 0x215c014833d0676 0x340058009004e) (w 0xcfc1864009803a 0x360ea82dc8017 0x7619f83cb0efd 0x9e0f9828d0bc5)) (q (w 0xa621d84351469 0x19743ec87f50fdd 0xf401f86590cbe 0x1b52016c0091022) (w 0x1fba034c589078a 0x1b0c3e340918d7e 0xbc419c81e681d3 0x283c418815f061a))) (q (q (w 0xf401d83b70782 0x7ce00483a1058a 0x5041bf862b0ad1 0x1b5436085750f86) (w 0x2443288a2b03e6 0x1b0c3e382c50742 0x22b20f9c0090f6a 0x1bec146c009183a)) (q (w 0x162437a881e8b13 0x204416280e88b13 0x1f8c69d87ae8dff 0x20bc281848719be) (w 0xbc406d844b0de6 0x1f6c3e481e7055e 0xe4044835306a2 0x241d9801b007e)))) (q (q (q (w 0x57c50780e88eff 0xf0437f877f05da 0x20442c483ef1066 0x194431f8085010e) (w 0x28ac1d986490c9e 0xf453888310f6a 0x79a074c0090076 0x1bfe17682f106a2)) (q (w 0x49a074c6df01d1 0x39c3ed834f01aa 0x2cc415687c919aa 0xbc3d38d170d42) (w 0x2e6c0a7803b0072 0x2418f86b91052 0x12a42d088ac81cf 0x39c32c8c210dba))) (q (q (w 0x2e6c3bc8d6905f2 0xc7c35c88291042 0x20bc41983e70772 0x21c04486e30dca) (w 0x20c416287c7010a 0x1f623bfc0090586 0x1e8e32c865f112a 0x1f1c3bf86c31021)) (q (w 0x6c327863f058a 0x207c3da8a2b0c92 0x6a3bfc00901d2 0x1f6a016c649005a) (w 0x74c17880d50aa6 0xecc371882f0bb2 0xc7c35c88231576 0x1ed4515863f005a)))))))) (q (q (q (q (q (q (q (w 0x243bf80e9103e 0x208454081f2805b 0x7ce40885891066 0xccc17680d50fb5) (w 0x1fd43ec48518622 0x1ae40f986590cbe 0x214401e803f1022 0x192400d85891066)) (q (w 0xecc074881f0efe 0x7ce00487b51456 0xcec1578cdf0fb5 0xc3c18587c9076e) (w 0x2401e803b0fa6 0x1c840738cfc90a7 0x31bc27782ab055a 0x20c40168d170d42))) (q (q (w 0x1b8c419882f10a6 0xbc3d987a70b12 0x1ed4515814f0c7e 0x192400d80e9103e) (w 0x1de44148b9b0efe 0x2441687191042 0x172433e8600805b 0x214401686b8805f)) (q (w 0x28ac1d985891066 0x1dfc074881f0f6a 0x244016c1f30012 0x3a618c8ae681cf) (w 0x20441d580e70d9d 0x243d140e78dca 0x1626360881083e7 0x52a3bfc3c11ab1)))) (q (q (q (w 0x159c53787a382c2 0x1ece146881e8f4f 0x2282428c6f70de2 0xeac20484110736) (w 0x30742d844118012 0x214e00480850112 0xb8c3ee832905b5 0x1eca42bc3830176)) (q (w 0x1b3c3d388530dbe 0x1b523d9c009010a 0x7cc3bf8857152a 0x1bcc408881f0a22) (w 0x1e9c2ba87b30dc6 0x214400d86b3010a 0x2436784111066 0x2af41948ae48f4f))) (q (q (w 0x144417188570fba 0x1ece13f82be85c7 0x104441982e3103d 0x1b7c2c442e38d9e) (w 0xb8e3d387c305c6 0x1f6a208c0091839 0x28ac28880d70a82 0x14b441b82e30f6a)) (q (w 0x1626004803b007e 0x24440886e30519 0x170440f85890f4f 0x22435585030de6) (w 0x337a2c4c00905c6 0x20bc3e482af0efe 0x1bcc30988331022 0x150440f86f50dbe))))) (q (q (q (q (w 0x6c2eb87fd0e32 0x1f6c2c4848d0d52 0x18fc01f803901ae 0x10c460e88370a22) (w 0xb8c28784c7088e 0x34bc06e46ab8012 0x6d440881290d86 0x1bd436f86f30d76)) (q (w 0x24042803b0072 0x1dfc3d3881e8eff 0x1aac5158589091a 0x144428784c7088e) (w 0xb8c01f80390f6a 0x131c22342e38012 0x1aae0048a4c8b13 0x21ba3bfc0091455))) (q (q (w 0x2403847a78012 0x926004824880e3 0x19523e1c009151d 0x245eb46558012) (w 0x215e0048be490a3 0x225242ec0091861 0x2401f485f8012 0xf6004803c807f)) (q (w 0xea044c0090111 0x24042403b8012 0x21960048bf6810b 0x30ba043c009010d) (w 0x2455248698012 0x21c60048c8490df 0x320a43ac00918e5 0x2467c487f8012)))) (q (q (q (w 0x22860048cea912b 0x1cba004c0091a49 0x21244a342ad855a 0x25544a289591292) (w 0x59c06e4a2b9252 0x293618982f6946b 0x44009800f0fb5 0x34cc2b347db919a)) (q (w 0x1ae45318b18951f 0x9401185dc94c7 0x29b40c881068bbb 0x4c4184a959446) (w 0x2a9646c8011001e 0x17ea572c45f0bf9 0x5740a64ae7840e 0x2f061628d26969f))) (q (q (w 0xabc35c8a7b0d41 0xd441a9804694f7 0xb44169883097af 0xa1e143807097cb) (w 0xe7e1ce839f00e1 0xa1a5fbc2c505d6 0xa1e17782eb02ce 0x37a60ec25d0c75)) (q (w 0x8541844c21802e 0x285c43c4c2f8616 0x2ffe1d08bfe90f3 0x3292618c3af0efd) (w 0x4ac47080d90652 0x23d42a088cd0df6 0x20c35c83110a72 0x27c04e808100fe)))))) (q (q (q (q (q (w 0x1f43b281fa98e7 0x1b5403484570786 0x197c5668acf0436 0x171c48086170aea) (w 0x28c04f80930dee 0x20a452c85df110a 0x176c0dd88211502 0xf044728431091a)) (q (w 0x1b542278451171a 0x15d432f8acd159e 0x27437b85c71202 0x1bec47080a3013e) (w 0x20a452c88231576 0x123a228c8211502 0x11425c6c48d1a3a 0x31cc5df44518d6e))) (q (q (w 0x183457f445188a2 0xca419588e111a2 0x3640668ca5021a 0x2334472812b0252) (w 0x14cc2a0853d11d2 0x1fc04186b90622 0x28404f809d0102 0x80c11f4aff8a32)) (q (w 0x74c0ed88d10c1a 0x10c422087b50bb6 0x274288850f019a 0x2efe4118abb0142) (w 0x23945df8a0d11a9 0x150429e88e9119a 0x23c25dfcaff0a66 0x11445c14c738d82)))) (q (q (q (w 0x90c19588d088a3 0x3643da820f194a 0x4a409580ad021a 0x20c1888b07119a) (w 0x27c04e808100fe 0x171c47a4b078142 0x27c2ba857f1907 0x2b40864c858146)) (q (w 0x1b3a64ec12b0252 0x18fc2b5863b06de 0x10c422385d7084a 0x23c446e88fd0a1e) (w 0x18c36086c30d7e 0x33ae040807f0106 0xf261e486670da9 0x11462288bbf11f1))) (q (q (w 0xfba333cba50425 0x23441bc823f0412 0xca41c28d3711ba 0x1b84354890511c2) (w 0x18fc32b86f10df2 0x27403f80630d9e 0x98435983830142 0xb5c0f485c90102)) (q (w 0x111a5dfc0610b9a 0x23a42878cf7884e 0x33f668585d699f3 0x13cc21c8d258d3e) (w 0x34c60a4856a9a5f 0x23c40a48baf0ad5 0x20c36a86c1076e 0x1ed4359808100fe))))) (q (q (q (q (w 0x1ed2699c5d10b9e 0x12ac2b385d10166 0x15ec51f842b11e2 0x23b447a85230a4e) (w 0x18c2ba8c850b8e 0x27c040807f0106 0x34cc46e457b8146 0x2eb435f88fd0d86)) (q (w 0x17ac2278ba6947f 0x28c04e848f090e 0x2eb6213844a974f 0x2e9c52c8841147d) (w 0x1b7c4844ba78af6 0x14245d68ba7190b 0x1bcc47a4d3380c6 0x34ce69988e50a86))) (q (q (w 0x34cc69dc6f11201 0x34fe2d785269a67 0x32125cec44f1739 0x2e72642c8fd0d7e) (w 0x2d4c2ed8acf03b6 0x15ec51f883f0fee 0x34c65286df1212 0x23e464285d10f6a)) (q (w 0x274040807f0106 0x240428884310146 0x143c21384470de2 0x15ee0318d3311d2) (w 0x23445c581db15bd 0x7a42fa8bbf047e 0x34c2468311194a 0x1884304888911fa)))) (q (q (q (w 0x111c2bd85c90b9a 0x109c05d86f11202 0x34cc474850f0a22 0x1fc030808300c6) (w 0x28c050809d0102 0x28fe1c182e08af7 0x33e256fc6eb1705 0x15ec48280630a92)) (q (w 0x5241bf4b9d91ca 0x2c1c5318900977f 0x109c2188b9f0dc2 0x1464031850f19ee) (w 0x15ec48284511212 0x240455d8b18960f 0x10c457f86051046 0x2414031850f19ee))) (q (q (w 0x298a57fcb070af6 0x27448086171132 0x22662bd89050142 0x174c0e281cb15be) (w 0x11444848b0715fe 0x109c218857b120a 0x231256fc8fd0a1e 0x235437b85af0742)) (q (w 0x18fc0ed86cf0dc2 0x1fc04185d70bb6 0x2352462c50f0862 0x1ae4195833516ce) (w 0x234446287231052 0x7140e588990c22 0x148c05686210f6a 0x15ec48284790a52))))))) (q (q (q (q (q (w 0x143c67b84270862 0x23b447e851100c6 0x1b84484462195be 0x2d1c47048999656) (w 0x296441486b90df2 0x119447c844f1132 0x33dc051809d091a 0x15ec48280630a1e)) (q (w 0x23163208adc9133 0x23e444c89010cb6 0x1884246844f08ca 0x28c04e8adf11da) (w 0x18c2878cf70862 0x8c4184462191fa 0x2af46a34899861e 0x2b7e35c88231576))) (q (q (w 0x34c4668ca5065a 0x18842e887b5019a 0x10c421385110176 0x20403f80830a1e) (w 0xffa310c57b120a 0x18fc34c86cf0706 0x9be13783fe95ff 0x24143108b3511d1)) (q (w 0x10ac2374b078af6 0x2cd62a28c829657 0x2cd25a3c54511e9 0x188447480a3013e) (w 0x2e2259ac57b120a 0x15ee2bd89050c42 0x2d9e17780ad10a1 0x24244808ba71739)))) (q (q (q (w 0x15ec47a85970dee 0x18c3108bad166a 0x2ec4476457b960e 0x188618f8b3f0666) (w 0x23b4583c58d18e5 0x1fc04185c708a2 0x28e051809f0102 0x2c7a228cbb511b9)) (q (w 0x1de43124b1f8742 0x28e0518908966b 0x159259fc2af0809 0xf043124b89894e) (w 0x241437180a28c4b 0x135434f40a38de6 0xb443da44cf899e 0x2f8226ac0b71756))) (q (q (w 0x29c41f74b9d867e 0xab615582ac973f 0x3825d3c3470d79 0x17c0958129015a) (w 0x23525d5c09f013a 0x2ec605d82db01b2 0x144406e80b10d69 0x2a9c30986bd06b6)) (q (w 0x8ea639c57b00be 0x1af40f4860b0432 0x108c2948b81171e 0x143c28884470032) (w 0x274040806100c6 0x14dc47640638142 0x23d463988e500c6 0x151c47a40638146))))) (q (q (q (q (w 0x2e0603188e90146 0xba41d08c910475 0x190447e86350d9e 0x1a4c32f8d2f0c7e) (w 0x2a9c30588e511f2 0xd6c0958bab150e 0x18c4748b81119a 0x27404080610106)) (q (w 0x1b442bd80a1013e 0x18e34a80a311ea 0x197c47c860d1589 0x2d1a5c0c57b0cb2) (w 0x2e3e4828b478146 0x33aa5c1c0a31705 0x15ec5c188ed1702 0x15fc29388ec9703))) (q (q (w 0xbe436a80e50aea 0xf045c788e91702 0x1de454088231576 0x241418f86b91042) (w 0x236403180a311ea 0x7425c0cd3b00c7 0x20a40e98a59161e 0xe0c47c86b901d2)) (q (w 0x18d41bc8ca50cde 0x13543da825d17fe 0x15942b384a70292 0x23f446e88f10c92) (w 0x1afc36186c10aea 0xfbc2bd80830daa 0x204368807f07e6 0x135646c831f0782)))) (q (q (q (w 0x2e04482831f1562 0x2ac6031890111b2 0x181c2fd81ed1aa1 0x10a42374b0f8af6) (w 0x1ed40a4825e88df 0x52a5c0c08100c2 0x17c5c0801504ba 0x30241bd405f80fe)) (q (w 0x1ed465282d30172 0x2374072825d141e 0x129c02f86c305f2 0x15ec32486330c6a) (w 0xf0436883f307de 0x20c46c86c111e2 0x19a447e807f0102 0x208c55e8b0f11f2))) (w 0xc7c35c88210ef2 0x18c4808ab10cb2 0x5f91b2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696116740),(4,112162871091344),(5,7121298996997744017558),(6,1387139475112747028),(7,927837191354343568),(8,927837191689978000),(9,927848737300267152),(13,1080970574069645424),(14,1040437629345521833),(15,145140366901257),(19,108209781791902498289950756),(20,1724175668055445663579429754945540),(21,11806208974138999431207),(22,8744815143515535458450),(23,1148547113099509926),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,1121523314097201315),(35,92369178460297),(36,109961364504713),(37,13423149193),(46,15089778950057228369924),(47,6715376030890419232833),(49,6715376030890419167297),(50,11363464596172608692259),(51,11695578040494670872580),(52,14093884489945752018975),(56,112161730035856),(62,14942214005766452543494),(66,106663500832914),(67,106664373272722),(68,113812473921682),(72,1053948976305422463),(81,1843345),(85,1878015339741216787),(99,10182981046451145187346),(110,810733705035423890),(111,954848893111279762),(112,954862087519248530),(113,954862087519273109),(115,873804442729988242),(116,544968543952085028),(120,10256632915856673923090),(121,10256777031044749778962),(131,819742003801809042),(132,963857191877664914),(133,954869236425367636),(134,963870386419851410),(138,842272648067317908),(170,11806208975238511067165),(173,129660688624812113319378964),(190,118478235523397875182731270),(191,129660762420795607546544150),(207,10625756950164884652056),(216,864779649745649816),(217,123156108107928),(218,1008911880453079196),(219,1008911880453079192),(222,1342130966160039973),(235,11363487114170745593897),(239,10773132750418941878306),(243,94569275629730),(244,98967590576290),(245,98967590600869),(247,1612349146650714147),(249,68311466874590560183525487),(253,10846928735012546469922),(254,10847144907794660253730),(265,819750800968704162),(266,1035932928931324066),(267,1035927981128999074),(268,1035927981531652258),(291,15033917536),(292,1067464723593920656),(293,1697890048626040852),(308,810733705035440277),(311,96718087252146467325280301),(323,71636381912510701283606672),(326,1008912980031717497),(327,1148548761762881719),(328,1333096278779002897),(329,1396176911138742319),(342,18776927656597554358921924727409786884),(344,11215908654132681343016),(345,11216124826914795126824),(350,1080961229026328744),(351,1080969475564880044),(352,1080969475564863656),(369,959373385271623826),(385,124257096229015),(435,8781690634858913194150),(437,129757540212907),(440,8707921672962852905162),(443,11437445230550160171049),(463,918838240383246480),(484,14093884491595489140783),(488,7637875394953573073032),(500,1144019871287689398),(501,14429970591),(518,96717644530288698296016921),(520,118210520432786),(521,8560226109437798326425),(523,1013431975708008608),(528,1878041731241902147),(542,11953868503918762827842),(547,112163609419970),(548,116561655931074),(549,116561924366530),(550,116561924391109),(552,124257096048698),(556,12027664488512367419458),(566,963883583378350274),(567,1035941177617612999),(568,1035945575865442498),(570,14499438098204019703812),(605,126941195970631135958483012),(615,1657386792527847503),(618,945859034509930246034061901889),(619,124825649582289029129912390),(632,13577312605487772573765),(634,12396644407632502292552),(640,1080978823360118984),(641,1080987069898670284),(642,1080987070838218952),(643,1080987069898653896),(701,1859729),(708,130305551278274),(734,1144037462735388731),(750,23891640325),(769,136905372786872),(784,653088472194097209),(786,93696436884977388733521945),(791,3252549),(795,762626680691143751380490428452),(810,132507057225872),(819,57430913249739798144680103),(853,1067482316988178576),(869,1769983929903431738),(894,968380035307593881),(895,75262569062031781549850772),(898,1148548761293119647),(899,14351864145614343290884),(900,123709756727494),(901,1541621601013594069809542570573828),(902,14794631044877875544068),(903,1947346557762028715567063146561542),(904,66527701696548),(905,1896097360766238773),(906,19932323896),(907,3514709),(908,3547457),(909,544992184458739750),(911,3252489),(912,14315015698961427202052),(913,3481957),(914,14610163604140780027908),(915,14794640053176776130566),(916,14942204997467551956996),(917,15975263202939601338387),(918,14351918195407746891782),(919,1582216129875072045039775274549252),(920,14610172612439680614406),(921,1837537924313989178),(922,1751969531393949754),(923,869297544769216676),(924,117106108964905),(925,3514711),(926,3383643),(927,3219733),(928,14647093112288856678418),(930,3252503),(932,3449113),(933,3514649),(934,3186971),(937,3416379),(938,3416411),(940,3219749),(941,3252517),(943,3186983),(945,3252519),(947,3350823),(948,2548009),(950,3449129),(951,8781695141208057831625),(952,3547433),(953,3186987),(956,3383607),(957,71939794188723605458084010),(958,1008922872884396105),(959,130307899752592),(961,3350833),(963,7416419872882147139734),(964,3449141),(967,3547445),(968,122060220784841),(970,3449143),(973,3547447),(974,3318087),(975,14314961665113761087516),(976,3219773),(977,851282594758877330),(979,71939757254702510428618896),(984,1044962120432017571),(985,1080969476370210990),(988,1657428024549310512),(990,3187015),(991,14462634706242028232770),(992,3252551),(993,112163139592336),(995,873800593164091450),(996,873790697559441448),(1000,3416405),(1001,824258248953872534),(1002,15772475570),(1004,1035934577795940454),(1005,927837191354384408),(1006,873797294629208116),(1008,3187039),(1009,900826588974825544),(1010,58337681405931764070031520),(1014,3514721),(1015,1053948976305422442),(1018,1071985919434211494),(1019,3449189),(1020,25300926532),(1023,963886876610691145),(1025,1062978720179642575),(1026,131954281685163),(1029,1076469725167599760),(1031,277331515939561721611654660100),(1032,1144020968852832382),(1036,1067481766225600674),(1037,8670825501939333480621),(1039,1116999371088609400),(1042,14228742341),(1043,128656686538949),(1047,1008912980031717472),(1048,873798394140835894),(1049,873803891698974784),(1050,954869784503271508),(1051,963876983758012502),(1052,12080996517),(1053,3137905),(1054,106115422937242),(1058,11474167581912007639088),(1059,136904701313193),(1060,34155954726159423440871465),(1062,11806208973589176557600),(1063,96717644530287597978984473),(1064,64079857656643871470452882),(1065,9371954918369550155922),(1066,169336870731781),(1067,589330491430527478378198810768),(1068,1080969476504428716),(1070,1022435323785953426),(1071,8781690634857503539346),(1072,39881525585590512148580508407468163208),(1074,76775054691294352141205650),(1076,589330491430527478378198753424),(1078,1071985919098699949),(1079,596759038692807993911825105040),(1080,4685778901167257960827671687643280),(1082,7600842276523591581840),(1084,8781713157804047007941),(1085,896282853212880934),(1087,571993285255278369058466283664),(1089,8781695141206178521257),(1091,1387144423317872681),(1092,136904701452472),(1094,8670956120073295003800),(1096,6789217068525479542932),(1098,7600842271575050961040),(1100,8597038522895112151190),(1102,923340188796805266),(1104,68010305569549354142023824),(1106,1117015867252965428),(1108,136354475983000),(1110,8265105222005637136505),(1112,123159664853113),(1114,7932955736791659724947),(1116,589330491430653589614870552739),(1118,8043600154838470156311),(1120,8080583733674698309778),(1122,4169459615448154292292),(1124,819747501359243321),(1144,981897980142665818),(1277,136354475983060),(1278,123159665344633),(1279,864790092622274615),(1280,864791196093849657),(1281,123159665246329),(1282,6715371514092491055158),(1283,7084369471803746623542),(1284,7084369445960928378933),(1285,117111143178393),(1286,14295670937),(1287,104466155479194),(1288,8560329690579088072873),(1289,118210789040281),(1290,6752269527285920612488),(1291,1071986469458452675),(1292,15033172059),(1293,14462598659850004201478),(1294,17115575191167699038926681480905146372),(1295,2089281327771555914135819929124868),(1296,3088695),(1297,127008492937417),(1298,869299194237984922),(1299,140202431078602),(1300,140203504918735),(1301,4868347815329774526725513747595316),(1302,1657454962584436784),(1303,1697891148137685030),(1304,14295867587),(1305,1071985917487964323),(1306,851279295821291666),(1307,9150593984537971728581),(1308,1724175665335251888982071854546948),(1309,116560313409685),(1310,999919527356784791),(1311,11364045560524539461652),(1312,1612350796187099174),(1313,14499483139698522718212),(1314,18740564065547416613601300),(1315,136354475983044),(1316,130307899932843),(1317,123159531028567),(1318,11437274093764252966950),(1319,14295793685),(1320,122060489056403),(1321,8080520683831013138586),(1322,136902688047273),(1323,8191340768108928786603),(1324,3481959),(1325,2941239),(1326,96716463925156082222473253),(1327,2089303614319446410256819423412228),(1328,1744965),(1329,544997684500004920),(1330,15503605923),(1331,23892369444),(1332,3136275288292529184809),(1333,3383655),(1334,127008023060630),(1335,999919526484598963),(1336,1121496924677259414),(1337,8560329705974398525606),(1338,25300598820),(1339,3088681),(1340,1148538315932745878),(1341,36574175502958527894716457),(1342,1697919189308276784),(1343,3088743),(1344,3383679),(1345,3137913),(1346,2924853),(1347,136904768397481),(1348,14429634631),(1349,1878031834496180244),(1350,544966344794472468),(1351,14698537114),(1352,1044962122310926447),(1353,140202833797270),(1354,8523364146486831153298),(1355,1058466323385409690),(1356,3481897),(1357,207265324654630),(1358,869297544769233046),(1359,869295345343127705),(1360,129207314702490),(1361,6936804533563573993620),(1362,927841590474686518),(1363,136902688022697),(1364,21542936632),(1365,3088705),(1366,8080529691030267969683),(1367,20871847992),(1369,3449209),(1370,2629943),(1371,14295867593),(1372,1040453574143320214),(1373,3416421),(1374,3416373),(1375,2629941),(1376,196825936937063),(1377,927846537807249552),(1378,8781695141208057897161),(1379,13171227492750291402760),(1380,1148521271623344282),(1381,8781695141208057634985),(1382,1612358493171146790),(1383,1612358493171146822),(1384,2916357),(1385,14093884491595690663998),(1386,128657088569428),(1387,1035941177416278213),(1388,8228103644170304241823),(1389,1612349146651091017),(1390,495455339551440964),(1391,544972942065704980),(1392,1067482319001313434),(1393,16712007737),(1394,8560329705973458952358),(1395,8781695141208057569449),(1396,1396207697866981431),(1397,1071983720075411495),(1398,129208119943349),(1399,999917328669417622),(1400,1013428127551529110),(1401,6789226075724801400982),(1402,70124486727690471777525896),(1403,869295895300423828),(1404,8301904120816382165128),(1405,8781695141208057569443),(1406,70126220762173494508462216),(1407,96718235033290478719582264),(1408,819753549076562071),(1409,103366442524835),(1410,11363577191111565156377),(1411,68010305569566946797797503),(1412,96725429056287803458363437),(1413,23892697124),(1414,11363739320698083385380),(1416,11363577191111296720925),(1417,96717644530285399425548319),(1418,11437373174605322559519),(1419,11806208971939237896224),(1420,195720653922372),(1421,195720318197837),(1422,1612345296145539113),(1423,12550840429),(1424,11437274092115052650518),(1425,93694961046369001632358425),(1426,13577312604388260913200),(1427,13577312605488510935113),(1428,1121499673590669476),(1429,1035952722691031239),(1430,8781690634857772146851),(1431,196828622020711),(1432,13577312605488510672937),(1433,837749249646501941),(1434,15237402452140289875993),(1435,1387139475112796180),(1436,89464679908407982143356936),(1437,195717633581097),(1438,195726290624553),(1439,96718234826097957221507104),(1440,128658297348243),(1441,1612349146650828835),(1442,7932928714642595979400),(1443,9731776597),(1444,1071986469458731210),(1445,7933059298138450763829),(1446,7932969247039242313864),(1447,981873240057274514),(1448,13135468935899433574436),(1449,3449191),(1450,3137895),(1451,1612349146650828841),(1452,11363577186163292930073),(1453,9187518998432739565704),(1454,1121523315238314129),(1455,23892697156),(1456,136349173424213),(1457,195720317935657),(1458,128658296758419),(1459,64079857656643871470452887),(1460,7859159751647963676819),(1461,13135469006268177752100),(1462,1396220891603853350),(1463,83572615487585),(1464,1612350796187099206),(1465,1387141674337476649),(1466,9187446923243293974664),(1467,111225344850645033773703209),(1468,7121271971551084273725),(1469,855787295844245658),(1470,5152326321881675633144491138433198),(1471,3023207),(1474,206716306726965),(1475,1396198901773959223),(1476,129207516225731),(1477,1603343596931948585),(1478,70126184003807081819349128),(1480,23892369573),(1481,11437981243018859446327),(1482,79718821355575),(1483,6789122479187260792853),(1484,421967250557172199599835668075926960259076),(1485,3481969),(1486,8523265061247782371497),(1487,5152348591502575220045060232167574),(1488,188573156950054),(1489,9187383865151929393302),(1490,855787295844130979),(1491,136904768413849),(1492,837767947586076827),(1494,124808798503109),(1495,71032767638504118662086810),(1496,93095147112434513056596024),(1497,8670992153819391287450),(1498,15168135351),(1499,1148520721598955670),(1500,13577312604387119996969),(1501,195720653414436),(1502,136354475966551),(1503,8080520683831013228691),(1504,7859159754946901352601),(1505,1040435979809480854),(1506,4058770141606545268804),(1507,999917328065355935),(1508,9150512897751291920504),(1509,128657222451259),(1510,122060220653727),(1511,128657491050555),(1512,11437274092115052650534),(1513,11437274092114985426982),(1514,1071984270166769859),(1515,1121498024188706953),(1516,9371950397727291424942),(1517,923343489412317364),(1518,131957302050973),(1519,7859249836836194402440),(1520,8523251547150365376681),(1521,7416419872882147139732),(1522,873801144262352950),(1523,8670987641972017627331),(1524,123709488226502),(1525,8560329699926614810820),(1526,8560329705973190516902),(1527,136354475868312),(1528,15772180658),(1529,11437373172956055117849),(1530,8301940162808614428822),(1531,7527113856371033145488),(1532,8670825501939333480611),(1533,1148548761561784510),(1534,122060220735683),(1535,104466155479210),(1536,15772065955),(1537,7932955736241568268447),(1538,8597191662327154942121),(1539,1053958868621434964),(1541,855786745484361789),(1542,8670825501939333480623),(1543,9371954918370892693679),(1544,76775645059171102991573206),(1545,108208232837426736717086790),(1546,9371954918371161129135),(1547,1004404981955256466),(1548,864791192536604731),(1549,1035950524204638402),(1550,8707921672961711890595),(1551,1017936125225369795),(1552,954870333856481429),(1553,71939757254721204609564834),(1554,8781690634857772081315),(1555,1004422574141300882),(1556,819747501359702073),(1557,7859182271295569412253),(1558,18777313034753681551403172248500092932),(1559,69520023853916902279889046),(1560,1067482317256630416),(1561,1044957722989633672),(1562,9408843898519362584720),(1563,8781713157803979694253),(1564,14631256191),(1565,819754099503210553),(1566,864790095776915513),(1567,3456766605433942619774236396733917710283571206),(1568,139652607492155),(1569,17047437371),(1570,1703910586891928834940339568640004),(1571,11437553315291949621270),(1572,96718234826099056934559785),(1573,954873078675595348),(1574,8855491107651666583633),(1575,13577312605486631624745),(1576,96718234970215894344867865),(1577,7932955736791659724953),(1578,96718234826099057001693225),(1579,122060220588185),(1580,1878118146360385572),(1581,13624737989),(1582,1878118146360385577),(1583,4665206772184756009858194104090628),(1584,1693459025088544889),(1585,1607815856853909524),(1586,1612398076529352807),(1587,1085496718383702214),(1588,128657827389637),(1589,13134590733973505613865),(1590,10256777031044749778965),(1591,1657386792662081613),(1592,10921224623563372568612),(1594,1062978720179380399),(1595,11363577187812761837597),(1596,1071986469458256035),(1597,1445688469493293076),(1598,29319587364915352709799961),(1599,8855491103255029473344),(1600,8486367034861421453376),(1603,1040449724912951449),(1604,1144020970262388862),(1605,9371810780636921716795),(1606,1143997876692328533),(1607,15347943297296510533668),(1608,837765199746654375),(1609,8855491120847215517792),(1610,8892389116449197318345),(1611,8855491096657959706676),(1612,139650056806452),(1613,66524480446505),(1614,64684320570944889677881480),(1615,614080526323379183558149144696),(1616,510089935508051612032952303656),(1617,1144031961552986209),(1618,927840490963058740),(1619,544969643530838054),(1620,4464575970687949660201),(1621,614085967522756268043616821272),(1622,1387190602604912681),(1623,98966449619093),(1624,855785096552505507),(1625,1333096279584350215),(1626,8781690634857772146863),(1627,14698496159),(1628,986399381149384853),(1629,892989),(1630,15772041379),(1631,15772082339),(1632,8855446031523554091104),(1633,96717644530288698228908057),(1634,1053954476615459010),(1635,999919528095154328),(1636,128106796474565),(1637,9408686257138100986026),(1638,1053947873505157184),(1639,9187550532427432255689),(1640,1612380484343308391),(1641,67706930276892741375017096),(1642,2292152470062705267505270049783812),(1643,120410282172570),(1644,1896048432230342676),(1645,14295851208),(1646,1144030862041358433),(1647,96717644530288697490612249),(1648,1116998264529788969),(1649,1947311891813782304171306845863940),(1650,8302003213204337139848),(1651,1333096279584350225),(1652,202317723713553),(1654,982950083301467676342885597188),(1655,1013430327111508121),(1656,136353803739161),(1657,8486506694834220736662),(1658,8892389116999288766630),(1659,124808261599429),(1661,8560194582591139291289),(1662,24764055620),(1663,1053969321632612458),(1664,819740354534367378),(1665,1148544913002586302),(1666,869297544567750809),(1667,8265069193209423577184),(1668,15033172026),(1669,3023205),(1670,13171484235866900537385),(1671,23892500588),(1672,586854307718535750471763902618),(1673,1013431975908991131),(1674,24764162104),(1675,4464621033075992297528),(1676,855786745484386458),(1677,8744603470484557111450),(1678,1035945575865442501),(1679,8892375602350102462600),(1680,120410080764061),(1681,139653681234011),(1682,508967238280806468),(1683,7859159753297432559769),(1684,195720317935661),(1685,1008928924963709084),(1686,529896976837566951284274249849),(1687,4169459615997507575881),(1688,120410080764051),(1690,14093884491595019575358),(1691,544994932298260521),(1692,67706930276891641863372936),(1694,579412764798963876194101248154),(1695,76775054668776904565440662),(1696,7932991764488898461848),(1697,3984802995485806985236),(1698,89464679908407982143356964),(1700,9408897926320587399322),(1703,544996034964029478),(1704,11437553318590484504614),(1707,67405547480326508163293320),(1709,9372022455321329320094),(1710,869299194237960362),(1711,544996034964021289),(1712,7121271975400382472342),(1713,13909844948895939362871),(1715,1612349146651091023),(1716,911217564834510601242796285999),(1717,129207516225743),(1718,8670825501388973662362),(1719,11363487114170745593876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2156026,get4 s2156026 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2156026 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x240402f86f11209 0x329c482405f80c6 0x197c0fa89010de2 0x17c468831b0782) (w 0x1924367406391b2 0x237447e87b58742 0x3a2558c6c30d7e 0x32940ed8d371976)) (q (w 0x20403f80831562 0x236402f88d10636 0xfcc36889050e06 0x2c944724ab18146) (w 0x2aec2fd88150c12 0x18fc36685d90cce 0x28c47a857b0102 0x23443788901055e))) (q (q (w 0x199c1b586348ccf 0x329436181db11ba 0xfcc1f7857b0106 0x234404086d100fe) (w 0xb1435a436b80be 0xdac36188dd0ccf 0x1bc4480865d11fa 0x23e432c857b1562)) (q (w 0x1e8450d406380c6 0x7640ed81f10726 0x2a042ec8d5115a6 0x204c36187f70f2a) (w 0x1b3c31f86a1102e 0x100c1ff81990706 0x23d4442809302aa 0x236418d83c10146)))) (q (q (q (w 0x17c46882af00c6 0x23945ae88ec83b3 0x1a8c36a84f30afe 0x1ebc3d48b9b1502) (w 0x28c47a82af03b2 0x17c46888d90782 0x766378890100c6 0x178c404879b1aa1)) (q (w 0x1c821b5c31b03ea 0x1cb40aa87a18c8a 0x7c41578b3118de 0x354448085810b06) (w 0x1de438c84d50daa 0x20844168b9b1502 0x76448286b91052 0xc6c031836b11f2))) (q (q (w 0x23641e0805f11a2 0x23d444280931096 0x1b0c228405f8146 0xcc435c40638af6) (w 0x17e031805e83b3 0x23d435c85390c41 0x9b415940638146 0xace16186b483e3)) (q (w 0x114602f86f511c1 0x241226ac01701b9 0x28c47a845116de 0x106416183f08c43) (w 0x18841a58d271782 0x28404f808100fe 0x17c47083ab0da2 0x23d42288b608c43))))) (q (q (q (q (w 0x188631088e90146 0x14e44748b4b11d9 0x28c47a85450d72 0x18846528451120a) (w 0x204e041808100fe 0x3945d88b7905f1 0x27c04e81290256 0x76c5b548e58142)) (q (w 0x2364472835511a2 0x23a44768b4d1696 0x27c04e85450a72 0x17c47080a311ea) (w 0x18846528451120a 0x2aec041808100fe 0x20843bc8823157a 0x154c47a405f9026))) (q (q (w 0x241402f88cd0146 0x154c482405f88a2 0x18860dd85d888a3 0x1142409c4410a1d) (w 0x242405188f50dbe 0x3645f1445180be 0x80418348e5869e 0x151450688e891db)) (q (w 0x114446680a311ea 0x23f612e863491f3 0x1b3c558c63f1a1d 0x2c9666a86a4961f) (w 0x18c4118abb161d 0x2424372890511c2 0x2ec42884b0f80be 0x11444668b0f0706)))) (q (q (q (w 0x23840318823157a 0x24243728311120a 0x2b042434b0f80be 0x2c3c5a388e89583) (w 0x19c1c948e9920a 0xe4e58586ce80cf 0x74c58688d505d2 0x7b4072823b0246)) (q (w 0x2745ca82f705f2 0x114446680a1013e 0x1de44118abd1576 0xc7c47480631042) (w 0x242437288e1120a 0xe841c94b0b80be 0x2ec16e88d50727 0x27c17c80e50246))) (q (q (w 0x2af455d8451119a 0x18c41087791046 0x1b944708905063e 0x2c2c46e805f1212) (w 0x284474823b03a6 0xe843674b0f813a 0x208c55d8392968f 0x242437288e100c6)) (q (w 0x2d2e0e9890500be 0x20e407482d11815 0xedc5a58ca503d2 0x20c11d81d3161e) (w 0x274040807f00c2 0x237447489050142 0x30b43dc40a19616 0xb6c1c1838f07ea)))))) (q (q (q (q (q (w 0x39409180bb1ade 0x274049884b05f6 0x28c47a8885013e 0x1b844808451119a) (w 0x20a45cd8823157a 0x23a403188210ef2 0x2840f68905063e 0x1b9447083bf077a)) (q (w 0xbaa049c05f1212 0x23541d082c51696 0x2c2c46e88e90126 0x1de405081ed05ee) (w 0x241418f80631042 0x17c48486e511c2 0x28647c89048127 0x76c17c8b9705b9))) (q (q (w 0x1fc04180a1194a 0x233404f809d0102 0x1de44118abd08a2 0xc7c47480631042) (w 0x242437288e1120a 0x28e04988d100be 0x27c04e81db0c6d 0x208c55e8451119a)) (q (w 0x241418f88e900c6 0x1b94470809311a2 0x79a091c05f1212 0xb1417586378382) (w 0x48c46a83a117fe 0x28c1db83b911ba 0x1b9447080610126 0x186474805f1212)))) (q (q (q (w 0x1ad41658b3305b5 0x208c55e857b0176 0xca403088d900c6 0x20403f80a1194a) (w 0x1b9447089050106 0x274095805f1212 0x23a422888cd013e 0x17e02f89090dbe)) (q (w 0x84a030c1ed1521 0x9b410f40638392 0xf04526407f84e2 0x144405685268103) (w 0x2d9c00a8c2e8107 0x372049c2c310a2 0xcec185409d802a 0xc1a04fc2c301fe))) (q (q (w 0xb62050c2cb07ba 0xf1c17b40a38626 0x114600888748247 0x217a2bdc05f1585) (w 0x17c00780130022 0x20ca3b7c76f0f73 0x17c008800f0026 0x3c00987d89097)) (q (w 0x123a43ac05f0022 0x33fa442c48b09b6 0x2cc68048cd8b92 0x11be270846e91a3) (w 0x358246ac29b1921 0x174460e48d9867e 0x23862e68c2491bb 0x308a0bec03702f9))))) (q (q (q (q (w 0xc940eb48e989d6 0x21ce4398c5e83af 0x34da45cc6b31171 0x151c65548f58656) (w 0x240601b8a1c91f3 0x1a32011c0230051 0x1c2014c68b011e 0x22d2345c05f02be)) (q (w 0xc74312468d859e 0x22d628488f88c4b 0xc3a47cc547123d 0x3c552803d0076) (w 0x17c2d58c350022 0x114602f8450920b 0x1142484c1050a4d 0x1141214a1d8546))) (q (q (w 0x2b0e02282449523 0x112a585c18f1015 0x2c3e245848d0986 0x1cac0114b3388e2) (w 0x58c02281269697 0xc1a5a6c1b5036e 0x3f42934b5d840a 0x136425e850296c3)) (q (w 0x23e647c89dc96d7 0x3c44a4b6f9372 0x2cc0a54b7980be 0xf9e0c783e69703) (w 0x2e0e18983251255 0x2c825c7c1db1259 0x80c1204b958626 0x2eae0cc8cd4972f)))) (q (q (q (w 0x255a5d8c1010109 0x35a43964c098d7e 0x7dc0ef4c0b8e42 0x13bc34f4c1d83ea) (w 0x309636289569847 0x4a2616c3231289 0x18445484c5f969a 0x31ce0a0837e9523)) (q (w 0x2572641c18b0acd 0x64c6414c858d82 0x32ae0b181b09923 0x2e02675c6bf12b9) (w 0x1a2436e4b818312 0x33fe081830e99f3 0x982539c60d14e5 0x246a680c0190946))) (q (q (w 0xa7412f4d338a8e 0x14bc4e14d378ba2 0x18cc69b86389a77 0x351e2a389109a6f) (w 0x24b26a5c44f0a55 0xa7c12f4d4d9abe 0xb26a9c63b0c66 0x355602f800f0026)) (q (w 0x178a6acc3c10da9 0x84a5aac6d516aa 0x1cb43cf4d618546 0x5e413683f502ae) (w 0x87c16c82dd09a6 0x179417b82fb004e 0x1de43b8878f0bc6 0x176c3f987fd14d6))))))) (q (q (q (q (q (q (w 0x5e618a81f503b6 0x2b62269cac70bb5 0xa7c36e479f8326 0x41a563c3df06f2) (w 0x2c2c2fd4ad9815a 0x2c2e02f830b0bfa 0x328602f80131941 0x17c038849b0ac9)) (q (w 0x17c3bf86349acb 0x35c630484849adf 0x2a8a6b9c73f0ead 0xe7a6bac0d50696) (w 0xf044cd439f80be 0x169c5e44d7793ee 0x327a5e4c05f0b4a 0xbc264fc05f0026))) (q (q (w 0xd0c6294d79850a 0xe040b0814c9af7 0x13a45bc8ac7053e 0x40c08286dd0a46) (w 0x35f61658a930b2e 0x18e26bfc28303d1 0xd0c5a24d818c92 0x4401f85fe968b)) (q (w 0x17c228800f0026 0x361623185fe9b07 0xb626c3c6050cee 0x36260ee85d904e6) (w 0x176c0ab84b70e49 0x1aaa6c5c2d905ba 0x17c3bf46ab80be 0x1e9e02f87a68eff)))) (q (q (q (w 0x202a038c05f00e1 0x17c024480b80be 0x11e02f80468093 0x1f0a124c05f0491) (w 0x17c32a47c380be 0x215e02f88568cab 0x4a61ac05f1869 0x17c007401380be)) (q (w 0x4602f8010801f 0x21ba434c05f10d1 0x17c438486f80be 0x21fe02f887e90e3) (w 0x228244ac05f1129 0x17c00448a180be 0x2fde02f8bf68013 0x2f5a143c05f050d))) (q (q (w 0x17c6184bd780be 0x30c6066851080bf 0x36364a386e31931 0x1b8c675cceb12ad) (w 0x36341d186cf0efe 0x144422280d70d16 0x9441bc4d8d8a1e 0x149c4524d8f8746)) (q (w 0x1b7c64c4d918d6e 0x305c6c68d9112b6 0x30c406b89471702 0x9c452e4d8d8a22) (w 0x9be139826e84e3 0x1c2139c6c1139d 0x36461d28a5d8746 0xe661cc839700e1))))) (q (q (q (q (w 0x364e1bf818b0299 0x253a6cac2590021 0x18fc5934d97970a 0x366e0f182ea9b33) (w 0xabc66f4d9d8706 0x1b1c362897e99bf 0xccc19189609b3f 0x244c18f890e9b43)) (q (w 0xd1435e4da19b42 0x206a6d2c6131b47 0xd14023481b8746 0x2afc16c4da7868e) (w 0x127c0384da987fe 0x36ae2b385650282 0x1c26d6c4c700e1 0x15ea1d3c3a9074e))) (q (q (w 0x3fc6298a9f15e2 0xc2a578c2c3013e 0xd0454e4daf8412 0x18cc0e7825e953b) (w 0xb1c4084db18c72 0x70c11f4db38592 0x30d429641c38392 0x36de5cd86a49b6b)) (q (w 0x36e6343868916f1 0x11b26ddc3e3060d 0x18342ff4dbd89b6 0x17342e5803a9b7f) (w 0x58c28085c69b83 0xce45ae4dc380da 0x9f415f4b5d8586 0x14b26e2c2430482)))) (q (q (q (w 0x371e6c187b90bd6 0x372616183391b5d 0x4c0078011106d 0x37360b281b09b97) (w 0x1734008868706cd 0x3c01f4dcf841e 0x2f826e8c46908d6 0x14b26e9c2c30672)) (q (w 0x37562d581050bee 0x2de23adc75b0e49 0xc2a6ebc6810cfe 0xb0c19b83d316f2) (w 0x14b26ecc3d50af6 0xa940084ddb8206 0x20426eec4eb0326 0x18026efc00f0026))) (q (q (w 0xf946014de188d2 0x15342a489149807 0x37046f0803a9bc7 0x300c1878cff1b72) (w 0x379e0828db89bcb 0xc326f4c469007d 0x1a1c6c24deb81f6 0x4c2338db49b0b)) (q (w 0x37b60e788189b6b 0x2846306845f1421 0xc3a6f7c2050619 0xd041864df1840a) (w 0xe3c202434181fe 0x37d616680849be7 0x18026fbc8951b8d 0x2242e58db5060a)))))) (q (q (q (q (q (w 0x1b646e78dd11bee 0x14b236cc3e307ca 0x1b746f38bc31bd2 0x17dc67f46d98db2) (w 0x17de6ed82cf0dba 0x17dc1f183e51ba1 0x17de36c80151bb6 0xb3c007821119fd)) (q (w 0x379429088e08db3 0x18026dac211061e 0x36d435982cd1bd2 0x16ac2d486d90422) (w 0x241435987b88db3 0x16a436d86d70db2 0x34322fbc5f70b56 0xb8a482cb8b0c82))) (q (q (w 0x11426dac2cf059a 0x16a45bc4dcf8b52 0x376e5118a6d0b56 0x36fa6e7c5ab1b9d) (w 0xcc462a4dbf88ca 0x2eae5d584029bcb 0x11ac6f3c0fd16f1 0xbca6fbc5230a4e)) (q (w 0x19f45624df983ca 0x1acc1774dfb8b92 0x37fe33e86dc9bfb 0xbc25cbc1e3172d) (w 0x209c2b54e019b66 0xb1408a4e03951e 0x377e0088dde822b 0x273a702c5990b2a)))) (q (q (q (w 0x151429989e50b1a 0x76c19282209c0f 0x624059810c9c13 0x31ce1cf8c729c17) (w 0x32ba706ca1f05ed 0x23343ec4e0f858a 0x7ce0f9865f0cba 0x1b3a708c3a500e1)) (q (w 0x36443674e1386d2 0x26cc2a389189c2b 0x14d448e4e17938a 0x14ec4db4e198a5e) (w 0x385e70b8e19122e 0x37a70ccad51381 0x386e17582f1069e 0x38762cf858f13f5))) (q (q (w 0x387e367839b0e05 0x38864f886bf13f1 0x328e4f28ca313f1 0x2702711ce13151d) (w 0x38964e789e50a5e 0x15aa713c2d10d69 0x279a714c8251c26 0x38b64f68e2b8d7e)) (q (w 0xbaa5aac1f516a9 0xd446cd4e2f86a2 0x38c635f89f09b37 0x349a719ca750d71) (w 0x16942b44e358696 0x52c70e85689c6f 0x5400c844b00da 0x1bd4711808d104a))))) (q (q (q (q (w 0x1b40a58e3707da 0x6400a844b104a 0x3876711808f011a 0xbaa71bc4790a45) (w 0x1f0c3674e39866e 0x278463e89229c77 0x38f64c3899b12b2 0x38271fcc7d12b5)) (q (w 0x3906093812902c6 0x72630081c90d69 0x278a721c1e303a1 0x280c4d789cd0a6e) (w 0x391e0af814a9c8b 0x545478e498a22 0x38767118e1d011a 0x15a2460c0151181))) (q (q (w 0x2304711c1930316 0x381e70389c09183 0x112c412806d1181 0xa7431a48c18032) (w 0x15344884e4b854a 0x2642726c98912f6 0xdaa727c93503b2 0x26f44dc89330cba)) (q (w 0x39464dd8965131e 0x298a729c6bf13dd 0x267c4fb8975063e 0x395e4fc8e5593e6) (w 0x249272ccda10d71 0x38a44604e5b8a6a 0xf7c1f080109183 0x547248e029cbb)))) (q (q (q (w 0x392a460c08b1182 0x23064608e498ba2 0x27dc4ba831914c5 0x23040084e5f93e6) (w 0x380a460ce1d1922 0x39244608e619c26 0x230670e8c910022 0x387623c84230891)) (q (w 0x26ea724c5331375 0x2792731c9ab0a92 0x2704732c9b10a86 0x39a629485b09ccf) (w 0x27da723c0af1c8d 0x27ca58cc9f31632 0x2612735c98b0d8e 0x39be3618e6d8d7e))) (q (q (w 0x5845c04e6b9cd6 0x273c29989f89ce3 0x159436d8e6a9ce7 0x22742254e75904a) (w 0x2bda44ec013001e 0x15244d14e778586 0x27fc5044e798a66 0x25cc189899c9413)) (q (w 0x2c444074a099412 0x38a67148e749cf7 0x2712520c1f51481 0x3c00d4e758a86) (w 0x15ac0a488529cfb 0x3a061a782ec9cff 0x26144c48a63130d 0x3a1605981089d07)))))))) (q (q (q (q (q (q (q (w 0x11b623c842308d9 0x2de40818467007d 0x1042743c5270a46 0x3a262cf8013001e) (w 0x3a2e4ba831912b9 0xbba5c7cb8f128d 0x391c2884e8d8586 0x38a46488e031d1f)) (q (w 0x209c21280889c53 0x38a67308e289d23 0x2442730c6bf1331 0x2572749c97d0a82) (w 0x1ffc4d04c97992e 0x3a5636189f88fff 0x1a443dc4e979312 0x3a6e29988349d33))) (q (q (w 0x273a5b4c2c916d1 0x34c274ec9b10a7a 0x159274fc00f09c6 0x2042750ca511d22) (w 0x30dc69b40918122 0x22742b54ea3854a 0x1bc69b4ea5904a 0x159447484eb175a)) (q (w 0x20947118ea31d4a 0x34de12586b8975b 0xb6c4a34e2392ba 0x1ae44118abd0d86) (w 0xc4474b8ea59c46 0xe0c1f4830b1d4f 0x2ec15086cf1c76 0x1bcc28880ad01a6)))) (q (q (q (w 0x159c29486db0b62 0x11e42888e47015a 0x21e4359849f010e 0xa947258ea3142e) (w 0x38a45d68c91011e 0x3a3c2b348799182 0x392e00788ac942f 0x285c20486db07d9)) (q (w 0x2eb464888790d9e 0x15aa204ce291182 0x1ae21bac63906ea 0x15044934879863e) (w 0x335c03848c1939e 0x1b3c1d183a506d2 0xe7c17844098812 0x335e0088e4a975b))) (q (q (w 0xfc25e4cbc90026 0x2e404243f1811e 0x392e19d8e8c9c53 0x3a3e2a685331231) (w 0xfc2751c3391d19 0xcec06f43f1811a 0x2702754c2f105d6 0x1042755c97b0d86)) (q (w 0x1802756c2c70592 0x167c2bd8013054a 0x32344e04eaf8326 0x16f44c54eb193ca) (w 0x300416480849d67 0xc846544eb58d6a 0x3ade25286929953 0x148a5d6c2c51759))))) (q (q (q (q (w 0x1fe435c4eb98b42 0x1acc2e88e289d77 0xb4c16884109c53 0x18442234ebd8d6a) (w 0x3b0666e89e49d7f 0x18ea761c5451271 0xb2c69e4ec584aa 0x19a44f74d3d87b2)) (q (w 0x19744f3466993d2 0x209a334c6690cbe 0x3b1e2b28a17011a 0x2f22764c00f0295) (w 0x15925e4c5a50b4e 0x2e3c2ed4ecb98b6 0x25e42a789809d9b 0x27fc50489449d9f))) (q (q (w 0x24942a389be93ff 0x32c42084ed193c6 0x168c294868d16f2 0x11441874cb18b3e) (w 0x262244ac00f112a 0x14f448a4ed38d86 0x3b1c41249199232 0x6347234ed58aca)) (q (w 0x3b6670185111daf 0x39aa1e3c3c712c9 0x16847224edb8dc2 0x31e40424edd8b22) (w 0x285c34580af1dbf 0x19bc5a44ee18ace 0x15aa5a4cc5b0c36 0xea771c5651dae)))) (q (q (q (w 0x14a435a81030ba2 0x51476f80709dcb 0x94c31d4edf8276 0x365431a4ee78ba2) (w 0x2b42084ee98ba2 0xcac7194eeb8a52 0x2cc0478e689c67 0x15ac65b8db1182e)) (q (w 0x2094036806f0aca 0xf044af4db18896 0x3344544e6992ee 0xed463c8eeb10ca) (w 0x14440048ee102ce 0x1a9c37b8db1088a 0x11e437086f90d9e 0x1442432cedb1692))) (q (q (w 0x12fc2248b499dc6 0x21964328ebf0c22 0x209a6d8c5bd1cd9 0x3b647634e6d89ca) (w 0x3b6e0f282ea9d8f 0x3bb636e8e6d0ac9 0xc1c18783431d09 0x354a44ac895040a)) (q (w 0x1bc31d8cb71b2a 0x1724401844b104a 0x180412788d49aa7 0x168c5bc8dd70c6a) (w 0x1724401852314da 0x18d414d87b89d0b 0x200c2d386d7005e 0x3b22777cdff0b92)))))) (q (q (q (q (q (w 0x15ac0368681031a 0x316c2238ecb0c66 0x3b2630688030b92 0x2126fac2cf1be9) (w 0x93c31a4ef1828a 0x22c3494ef38d0a 0x144450b8ee11deb 0x3b7a77bc565094a)) (q (w 0x74277cc08b0d26 0x1a1461b4efb83fe 0x18e4047825e986f 0x14a460885b104bf) (w 0x32dc5c08c17002a 0x2094036806f0ad6 0x3bec0434efd8896 0x78411d4efb849e))) (q (q (w 0x3c0636189829dff 0x197c781c6c3130d 0x60450b4f059e02 0x159c24088250b8e) (w 0x3c1e2c88ecb0aca 0x3c2618c832d121d 0x1a0431a829b0c01 0xa7c31d4f0b8b92)) (q (w 0xd241774f0d8c66 0x3c4636389f09e1f 0x98c15385ed0d69 0x1a245d482c111c2) (w 0x1b4037860d0dca 0x11b42258449113a 0x209c2b58ee30a22 0x219420485a50b42)))) (q (q (q (w 0xeac6d842639daa 0x14a436787031ce6 0x1b4306856b1702 0x11244128e1d1c32) (w 0x98e13188650896 0x98a44ec6bf12dd 0x2d940a542639d8e 0x112c412806d0ad6)) (q (w 0x98e76a82631db2 0x3b5413185911cd5 0x3a1477785b084c7 0x3b2430e8a1708f2) (w 0x219420488031aa6 0x16844fd4d5384c6 0x20942b28efd1b63 0x39ce056803a9c3b))) (q (q (w 0x1f745c2831f0495 0x22a2125c8331062 0x3b661258e859862 0x226476c8e85103d) (w 0x3ba46b786b31ce6 0x2a3c2d086d704f2 0x391c0b38703076a 0xe0c71d80090176)) (q (w 0x1b3c2228511142e 0x185430b84791c3a 0x98c43284091aa6 0x3a4c36188c09aa7) (w 0x273472d89be9183 0x170c09288c11c3b 0x15ac7718b810b1a 0x209403684830aca))))) (q (q (q (q (w 0x354c783844b0892 0x327c64d8ca08b87 0x3b24785800f194a 0x163c2c6846d0706) (w 0x1444771849f0012 0x1b3c1318d53142e 0x3a9c11d48c18b86 0x36847524c9b943a)) (q (w 0x226474b824b1862 0x3ba46b78e730d66 0x9e446086171936 0x24241827f0506) (w 0x59c24f8c5b00e2 0x163c28880bb1dc6 0x1b3c50b86fb0706 0x98c6a98f070b86))) (q (q (w 0x2402125c8650812 0x17845ca81f901da 0x1e1452c87790bc6 0x25cc4ce82db0f16) (w 0x240c4c489eb139a 0xc441a18d3710fa 0x2146c681290372 0x6240a28caf0cb2)) (q (w 0x159c77086170302 0x10242d38eef1d72 0x24664816b10ca 0x1b3c1c184830f86) (w 0x2ec0468827093e 0x32dc4128c5b0a22 0x344c2b342638496 0x120413187030b26)))) (q (q (q (w 0x127c62d86cf0f86 0x92c0468cb7104e 0x238442f424b90ca 0x3c444c442638f72) (w 0x170e3ad81de8903 0x1d6e4d98c4b136d 0x1c2116c22d0831 0x1e16007813f1de6)) (q (w 0x3a3c4d98541122d 0x31444c748659c3a 0x25ca460c9171266 0x209a470c99d1092) (w 0x312e2b3856b0b4a 0x3146252858f0ac9 0x31442c98ef90acd 0x159c738852a98a3))) (q (q (w 0x27ac47089f49937 0x326a470c9891282 0xce41754c9b8b1a 0x32044cd4d138586) (w 0x2574194899e9903 0xdc625283709aa7 0x14b270ec0d70a21 0xf044bb4e5b8312)) (q (w 0x28f60c88a3c9ce3 0x3a3e4c183bb132d 0xea645cc8b1315 0x2e042b34e938166) (w 0x33c42a089a29d4b 0x46c18749199232 0x36d435a4cf1860e 0x3a9e2c685649b6b))))))) (q (q (q (q (q (q (w 0x2f4a764c0fb16f1 0x14cc4be4bd383ea 0x2ea2770c97b1db3 0x37a5d4c56b196e) (w 0x3bbe17882eb06a6 0x292c4d18e751365 0x25ec297897c9497 0x7144484e759302)) (q (w 0xcf474686b51de7 0x1b7c1254e8d8586 0x3c341b88b7c9df3 0x3bf60468e4696fb) (w 0x3c1e7718e03104e 0x25d2785c65f0bcd 0x27dc4a1899f1092 0xc1a424c98b13da))) (q (q (w 0x197c1b54f138422 0x5412f8b649e2b 0x32dc6088c170b62 0x303a12fc5650ad6) (w 0x28f40844c0f811e 0x3b8c7798dfc8213 0x1aec22486130d6a 0xecc00484bf1752)) (q (w 0x12fc5a4824b0d9e 0x30ba51ec6cf0012 0x16c463c8df50322 0x257a608ccb11822) (w 0x236c496898302f2 0x304451585bd1136 0x59c77b84e300e2 0x3b1c30986091dc6)))) (q (q (q (w 0x332422584470a22 0x1bd41c18a3d17b6 0x1b3c35d86f10de6 0x1024218824b1df2) (w 0x18cc78686928497 0x28f629989c69457 0x76449e4c119372 0x92a60bc9f11332)) (q (w 0xe5471a4ef3968e 0x9741c04ef7858a 0x266459f893c9df3 0x35dc4b84b3f93de) (w 0x2240428e989aef 0x5e44ba4f17810e 0x241c463894312ba 0x3c6e1688f169e33))) (q (q (w 0x2f2278ec6bf1021 0x2f262c885a1010e 0x1734008868904c5 0x16842d2846d1792) (w 0x1734713446d9dda 0x139c27586009c4f 0x11b471380909e3f 0x102470181470292)) (q (w 0x76c719446d8496 0x207c3ee87c91c67 0x3c8e16986b49e43 0x36ac792c3a30d9d) (w 0x3c8c7904f278496 0xb8c35a4f218862 0x3c8c790860d0892 0x11b42e4824b1de6))))) (q (q (q (q (w 0x3ca60a383809e43 0x3c84168825d0022 0x1024236880318ea 0xc34418446d8496) (w 0xec01e83110632 0x25bc1e089989007 0x12fc0a080709e43 0x2f22795c5650ace)) (q (w 0x92c7508c691a62 0x31a469887ef1e3a 0x1c23f7c24b1d42 0xde41d18a37946e) (w 0x16942c8801104ae 0x185423c8eb91dda 0x1fbc168846d0812 0x92c6258141028e))) (q (q (w 0x363c79545918dc2 0x2192625c2d11793 0x382c15382371c82 0x1634008889503fe) (w 0xb4470f80150b1e 0xdbc24180290c2e 0x32dc1d18071088a 0x31a42b581410c2a)) (q (w 0x11b43f785911896 0x1b3c12584091de6 0x22560e58cf0846f 0x1fbc16884091791) (w 0x381c4fc4bc98496 0x255c59d893c9897 0x31844118abb0d7e 0x1c42228c4b1c62)))) (q (q (q (w 0x1b3c21883a30736 0x11b42c88ef30c36 0x2f24634856b0282 0x7fc15345918496) (w 0x442cf8e449677 0x1bdc35386af1676 0x164430886cf06de 0x2f24634856b196e)) (q (w 0x8dc3f7824b0812 0x3be22c8cf27046f 0xdbc31d46af85a2 0xb445fc47ef8ad6) (w 0x1fbc25f8d909793 0x1acc2b18bae8fdf 0x76c0748830975f 0xf401d87c9061e))) (q (q (w 0x2ebc698881f0fba 0x1f761c187ef0d66 0x2fe646e85630d5d 0x16445fc8ef30fb9) (w 0x1b3c204824b046e 0xdbc35386388fbb 0x1f7475f84bf0ad6 0x1a9e12582370d9e)) (q (w 0xdbc31c86d70d25 0x34c42b580870112 0x1a9c36787ef175e 0x92c204859117f2) (w 0x39fa11bc23708da 0x1c436f86f3097e 0x10245fc83a50746 0x3c9c36782370496)))))) (q (q (q (q (q (w 0x272429a892088db 0x272429b89de8b23 0x14dc4e746a79356 0x1afc12389b10fbb) (w 0x1642353c4450d4e 0x38b478c8e510d7e 0x3842418613024e 0x10c408686a70892)) (q (w 0x16461d1807106c6 0x190432d8cfd0d45 0x3562353c9f709e6 0x266433486a31076) (w 0x27cc4b78c4d13de 0x27b435389b08fdf 0x184c12387ef0d7e 0x4415382a90582))) (q (q (w 0xa418385910b3e 0x1ad44298a650396 0x1b7c35d86f10de6 0xdb41b786f50746) (w 0x34c42b58cb70282 0x1024218857518d2 0x11b411b824b1de6 0xe8c79542378d9e)) (q (w 0x8de12586cf046e 0x32dc1b88f0d0025 0xc7c190892e8497 0x15244d34371940e) (w 0xf044ce44098a8a 0xe7c1bc446d92e6 0x1b3c2218a5c8b23 0x25340ed89328d4f)))) (q (q (q (w 0xa6c14f86008fdf 0x190432e8d2e9077 0x10243be89a0934f 0x14c429a89148813) (w 0x292a3bec9c91376 0x13ac3484a078c26 0x1ad41b687a294bb 0xdb6367856b196e)) (q (w 0xdb2084c3470211 0x8dc00b8425084e 0x5e60bc8972846f 0x2632212c2c31d51) (w 0x24c44d4896317a6 0x14dc4d849a992f2 0x263c482894c94cb 0x2f4a5d7c9331376))) (q (q (w 0x25d44c58a4114b6 0x27b44a189f3133e 0x1136304844c9483 0x2fe601f803b0a55) (w 0x312e4d5854f13bd 0x2eb416282770b21 0x24cc0fa89648b23 0x261435f898a996f)) (q (w 0x363e60c8c8a99fb 0x2502716c0091d51 0x230c48189eb02f2 0x4c0a3856c82f3) (w 0xd361a688909ca3 0x2dec1bf829d04c1 0x3aa625080129cff 0x3a250c4a10111))))) (q (q (q (q (w 0xb2c5f24ebf87b2 0x372c29e87e297cb 0x3bb60088013001e 0x1c264fc00f193d) (w 0x159c2b281410936 0x3be622e842e9de7 0x425dfc2d3177d 0xb441c082a7028e)) (q (w 0xf6c1ec80109e1b 0x12862508a269e3b 0x27e2513ce9f14a1 0x9ec1bc446d88da) (w 0xc844af4397872e 0xcd44864e9f925a 0x36c28a4f278656 0x253418c89649e57))) (q (q (w 0x392672489c89e5b 0x282e4fd8a0b1151 0x3cbe4e585331379 0x1492798c0f70075) (w 0x1b0c67e45258b1a 0x277c626869e99fb 0x14cc4c84c4d93de 0x1b0c4bd4f33931e)) (q (w 0x3cde06985149e6b 0x3ce619883331215 0x3cee4bc854912f5 0x268279ec54513bd) (w 0x378e6f189170aaa 0x6040d8c15d0361 0x3141c782e09e7f 0x1b3c05d8a3e9e83)))) (q (q (q (w 0x33b416e4a3f8a2a 0x23d40f781d71b16 0x10d44148a59157a 0x1ae44118abb0bb6) (w 0x10020f7c1db0656 0x36243234ced871e 0x191e195872d101a 0x191c1e2826f1cf5)) (q (w 0x1c6455e81ef0cd6 0x296454c8027105a 0x176c47a84b71052 0xcac35c88231576) (w 0x1be44cc41ef83b6 0x2af451f89bb03de 0x18fc35c82371046 0x24f447a81db0656))) (q (q (w 0x22ec43b89e712ae 0x7be34a86bf11f6 0x18da137c4c7046d 0x2d7c11b463784ee) (w 0x2d1c4c246478862 0x7bc35f86a90d86 0x203624f84c883df 0x28fe01b80350bc9)) (q (w 0x175a5afc25500e1 0x1b0c68444b98972 0x263a6c5c5451a13 0x1b0c4964e7b8df2) (w 0xde40a08b5e9e87 0x243674b5f86f6 0x2d7c40d8e109e8b 0x3d1e2de89809c23))))))))) (q (q (q (q (q (q (q (q (w 0x192424f84fd0991 0x3d2626685e089fb 0x203a7a5c6491e89 0x75c2ed838f096e) (w 0x208c55d8abd05b2 0x39ec47a833103b2 0x218c7a5894d0fde 0x187c34a8d8b11ce)) (q (w 0x1bdc324823709fa 0x12de0078ca083af 0x1bdc0eb8ec31265 0x100a0ebc1ef0c36) (w 0x232a407c0970132 0x7c1124ca18aa6 0x3b0e06d85109cf7 0x19247a5c2370a1d))) (q (q (w 0x3be20ebc1ef03ae 0x327a0f7c5cf094e 0x327a77cc3db07b2 0x359a7a6c3cd079e) (w 0xb444344d678cd6 0x96c00748698ba2 0x295c31c4f4f8b46 0xf6464f84a50ce2)) (q (w 0x142c16e463987b6 0x7d45268793157a 0x27ac4b9846d02f2 0x33840ed899d137e) (w 0x18e470841799282 0x256c1b181790596 0x186c11b84fd1e8a 0x19c41ba446d83ae)))) (q (q (q (w 0x64c1ec8c9f094a 0x11b40bc82cb1c22 0x13f41b18f4512b6 0x3b4c30d81d7046e) (w 0x26220bcc6f903ae 0x59c36180710746 0x13f40bc86cf0a2a 0x38c411b81d70c36)) (q (w 0x1924718417983ae 0x1ffa0bcc1d702f2 0x31cc03841d79cf2 0x127c46e4375858a) (w 0x2fe407c852688db 0x186e04484aa89fb 0xbaa31cc06503f5 0x1ffe1ce81e5058a))) (q (q (w 0x1022476c2cd11d9 0x8dc30886f70a1e 0xdfa52bc1790c92 0xe8c12a8ec50d66) (w 0x3b163248e1498e7 0x3b14356c6ad1019 0x3d127a8c649046e 0x1ab632482370d5a)) (q (w 0x295e52b8f511da5 0x3d4630886f70811 0x18447a88cdb0ac9 0x16340eb4f5182f2) (w 0x1aa47a54f538812 0x5e47a886111ea6 0x3d465a08f2282f3 0x5e652b81791c61))))) (q (q (q (q (w 0x295e1a481e50475 0x341a7a9c01501bd 0x9341bc4d078026 0x3d5e14e837a9eab) (w 0x15ac2718f4d06f5 0xb441bf4f4d8282 0x76c30889429eb3 0x2af42a482d91362)) (q (w 0x25746a986b91046 0x3d7629989ce9eb7 0x1b3a66eccdd13f1 0xe147ad4f5f8d52) (w 0x27044c5899f12ba 0x337437b89e49eb7 0x36443298f4a99bb 0x194e0bc8cdd1ebe))) (q (q (w 0x1ab632986ad1cd5 0x2aec32385151eb5 0x1ae469b88230176 0x27e4356895d1aa6) (w 0x5e47af86530706 0x194e2a989e482f3 0x26c2356c54513f1 0xe6c7354cdd8a92)) (q (w 0x5e637c81789eb7 0x3ada7afc553124d 0x17447738c791df6 0x3ab427e8287002a) (w 0x3ab2143c1e503de 0x5941764c7997fa 0x11f4291416582c6 0x3bee12e81d09d6f)))) (q (q (q (w 0x15ca7b0c31905f1 0x271a2b9c05d0fbe 0x27023efc9dd0a72 0x21b46d54f638a66) (w 0xa741e78a269ecb 0xb4c0a48bbf06f6 0xa1c3458e80944f 0x159c753849f0012)) (q (w 0xa1e1a7858d18f2 0xbac26081e500e1 0x39ac1d08b470282 0x159c753834f050e) (w 0x248a143c58d18f2 0x2fe27b3c9bd0a9a 0x1a2c09f82f103c6 0x247a286510efe))) (q (q (w 0x159c75381ef093e 0x21427b4c58d18f2 0x2d0421585d3038a 0x214635a83390a46) (w 0x29642278acf13cd 0x234441485250d7e 0x3d9c7b488511cb2 0x159c7538825050e)) (q (w 0x143a143c58d18f2 0xa1e143858d1c6e 0x2482428c503090d 0x2d0635f8d090aa6) (w 0xa1c7b3c1790e05 0xa1e0bc86150c2e 0x3da674080d50efd 0x1b3a7b5c3a1168e)))))) (q (q (q (q (q (w 0x13ec4064f699ed2 0x3dbe00486cd1edb 0xd3c06a81ad17c5 0x8dc7b786ce9ee3) (w 0x31946084f6f8efe 0x13ec53584871e5e 0x7942ec80710fe6 0xb1467e4c6583a6)) (q (w 0x36b46324cfd85d6 0x1b3c31f8cfd03ca 0x125c24d847098cb 0x125c36684c8892f) (w 0x2427d8045090e 0x3dbc632800904de 0x9be1a780451ee2 0x9742c785931aa9))) (q (q (w 0x38441ba8dab053a 0x1b47a2806b058a 0x540a48d10892f 0x9bc4324c659c36) (w 0xa1c0bc86150c2e 0x1c8c4148e5884df 0x195c0f286471a26 0x8dc2228f6f0d9a)) (q (w 0x2834288850f01b6 0x5e430a861704de 0x4aa137c1790e06 0x1b3c3bf80d50356) (w 0xa1e1a483ab008a 0xdd60a08ae106e9 0x33c77184a701cd 0x193c3bf865106ea)))) (q (q (q (w 0x3502067c3ab0d9e 0x3ab463c845d0b46 0x78c0678af71cee 0xb1c06747238692) (w 0x1c8c1d582eb05e6 0x3b0c4fd82870692 0x185c30a86cf0efe 0x9bc1d586fb02f2)) (q (w 0x11745b28852819f 0x1304243856b0aca 0x78c03884c5098e 0x10a4243428783ca) (w 0x3ab4391cb6b104a 0xa1c68282eb1752 0x2f740228349141a 0x1c42638a0a90a7))) (q (q (w 0x1c8c0734ae183ca 0xb245d482c701b2 0x2b8468282eb05e6 0x1143678bdd10a6) (w 0x1c8e1d586fb0692 0x143a11ac235050d 0x2ea416380df1d22 0x1cdc17582f30592)) (q (w 0x39aa11ac349046a 0x2f7411a8ae10e6e 0x33c11ac7230d9e 0x9bc1d583490df6) (w 0x33e0bc86150c2e 0x9be3818f711edd 0x130463c8edb0cad 0x3b4a143cea70b1a))))) (q (q (q (q (w 0x18543818f6f092e 0x33c71880cf02f2 0x193c1ba8ed285e7 0xeac36786510efe) (w 0x33e06782f31c62 0xbce4c0854512f5 0x3cba24bc77f0d9d 0x36ac0b4858d01ae)) (q (w 0x3c0c0d6806b0282 0xe1469b4723892e 0xb2c1ec8b5e8e6f 0x214e0948c9d16f2) (w 0x2b0632f86471581 0x20a455d8a591822 0x214c18886b91046 0x163c2c980d70b82))) (q (q (w 0x5046d581690b1a 0x6b4035806d008a 0x1a7c2768ac090a7 0x2aec5cd8a5915c3) (w 0x2d9632f88231052 0x2ea64a68533129d 0x2ea65d48b851e65 0x1ae45d48cef13fd)) (q (w 0x1140678b651753 0x30460bc86150c2e 0x214c67ecf011c3a 0x1c8c24b86cf0c7e) (w 0x1c8e0bc86150c2e 0x1c0a429c3c11ec1 0x3c0a391c1790e46 0x3c0a682cf6d1b22)))) (q (q (q (w 0x3642682cd050d56 0x34143814d41893e 0x1ae44118abb0c8e 0x18544cd89590652) (w 0x341639180cf02f2 0x11541e08a5f1ec1 0x251c4be895f1ace 0x326c1a186c312ee)) (q (w 0x2b3c0f6844f0476 0x1de45688ce9159a 0x208455d8b9b14b2 0x9fc14188231052) (w 0x257a52fcba90cbe 0x1b0c4bb894710a6 0x214e35c88210ef2 0x494188834301ca))) (q (q (w 0xed40d681670256 0x36442878f0114be 0x11406782371eda 0x185468287230c2e) (w 0x1aac67e4a5f82f2 0x1c8c52f863f0efe 0x9fc11d47239a0a 0x1c8c3814a5f8506)) (q (w 0x129c043472382f2 0x96c1bf82d10ad6 0x163c2c980c9193e 0x6b40a08dab02d2) (w 0x2d4c5cd8ae09753 0x2b8641f88410fee 0x1dfc3288ba91da5 0x5e439187030d9e))))))) (q (q (q (q (q (q (w 0x326e6c88ed29753 0x3b4a67ec2371eda 0x2ea43818cfd0d56 0x1c8e0bc86150e46) (w 0xa045d4c2010475 0x27fc32b8091050a 0x1ae422284410622 0x30445b28c310a1e)) (q (w 0x33c3918e53008a 0x18fc0bc86150c2e 0x1c8c3678e2b0123 0x263c2a2899499fb) (w 0x5e467e87029a0b 0x13ec6c8898499fb 0x2aec52c8ac10d86 0x255c5c288231052))) (q (q (w 0x143c60886411332 0x394c0228091046e 0x33f430b80cf0e46 0x1c8c71581790c2a) (w 0x1c8c71881790e06 0x35c2a289bc8123 0x1b3c3bf81ab0256 0x1bec4f08355008a)) (q (w 0x3b8c20a8be28e47 0x1c8c1cd87c3093e 0x18540488e5306aa 0x355a20ac1790c2e) (w 0x140c2b58567104a 0x57c4fd8723952e 0x6ac095812901ae 0x114367864f0efe)))) (q (q (q (w 0x185404886fb06aa 0x14a2560c1790c2e 0x11f412f856b1702 0x17c24f82370992) (w 0xe6c3e183ad075e 0x185404886fb1582 0x1afc4ef43ad82f2 0xeb47ad86ce9583)) (q (w 0x334411d4c118122 0x1fcc15c828514d6 0x143c22286470cae 0x114560854515aa) (w 0xeb460886fb06aa 0x185c30a8091082a 0x2e04093441582f2 0xebc24f856b1dc6))) (q (q (w 0x114367839b0f86 0x57c39143af86aa 0x6ac095812901ae 0x1141d7864f0efe) (w 0x1bec3ef86fb06aa 0x185404884151c56 0x862048c1790c2e 0x38c21d7c29b038e)) (q (w 0x3932048c091075a 0x15344de43ad8d86 0x1c8e12a8bbe882b 0x1f7e4a985531219) (w 0x159c0d88eb70b8d 0x7bc7b6858d18a2 0x2cc3d141b1846e 0x1c0a608c5670a4e))))) (q (q (q (q (w 0x5e430a80910362 0x14a477288d08363 0x2df42b5847d0d66 0x6c471d849f101a) (w 0x2440bc861503de 0x36441d641b1846e 0x1c0a1d6c50f0d9e 0x8dc71d83ad1eda)) (q (w 0xeb60bc86150122 0x127c7b68e1f04bd 0x6c41d6806d00de 0x6c611b81790c2a) (w 0x26da12fc6bf1241 0x2b521d6c5530a9a 0x247212fc25f0a9a 0x143c12f447d8a8a))) (q (q (w 0xeb423e891684bf 0x8dc0d8825e88fb 0x1334671425f8122 0x2d9419986b8901b) (w 0x143c37d84831292 0x24343ef854d129a 0x143c20a4b6592b2 0x1ae44118abb0c8e)) (q (w 0x203220ac923065a 0x1a7c56781dd0962 0x2b442ec85d719d2 0x20a455d8b9b14b2) (w 0x244a406c65f1046 0x1ae45c2832d0df6 0x16d420a880d16fb 0x1dfc0a78b6508e6)))) (q (q (q (w 0x33c048825f0c7e 0x278220ac1790c2a 0x5e404889230aa6 0x14bc22c4c51882a) (w 0x10743dd87c5087a 0x2b3c0ee84ef00ba 0x175c674869f09e2 0x2e6c52c8ad10bb2)) (q (w 0x208c414880d1576 0xc0477244f18cbe 0x11e471b8cb10a52 0x3c2423e850f0882) (w 0x13c435c88b10622 0x53c5b2841518a2 0x24412f863f0efe 0x5e430a8473019e))) (q (q (w 0x13c66578e02882b 0xac418f83bf1731 0x1cb43c181fb08b2 0x1f2c3e7875f0f7a) (w 0xa2c26684f5083a 0x28fc5678acd03aa 0x17642eb86a10d3e 0x15c026805300b2)) (q (w 0x2aec5cd8a590ef2 0x208c4148821101a 0x86c2da8e5316fa 0x10543348c090c7e) (w 0x24430b847304be 0x14e0bc8615019e 0x143a158ccaf0a21 0x14c23e851109e2)))))) (q (q (q (q (q (w 0x14e0678091082a 0x18fc2a68d0f1371 0xcb435c88231576 0x33c0488955123e) (w 0x1b3a029c05304be 0x185411b8f6d1936 0x3b4a12fc05302f2 0x1aba20ac58d1b56)) (q (w 0x1b0c36a8989076e 0x159c40f8ae10aea 0x32bc06884830882 0x105443285110a1e) (w 0x97c31f877f0ca2 0x197c06780910c2a 0x14c4f5817913ea 0x176401185d6819f))) (q (q (w 0x38ec24f8ee284bf 0xb4425382e2882b 0x5045138f4d0ad6 0x151c4df8ed31b56) (w 0x1dfc328870300be 0x249406789e30362 0x38c402981790122 0x3db470a405380a6)) (q (w 0x5bc0cf4091846e 0x25d44268b95019f 0x1d5c29989cf19de 0x30412f86431486) (w 0xe1463b8d891c46 0x241c08780911316 0x27042da88c71102 0x2af455d8d530a1e)))) (q (q (q (w 0x1c6441087791046 0x3d144ae8b85105a 0x27dc4cf82371eda 0x262c1c28e228363) (w 0x249c04880c309e3 0x3d144ae8d530362 0x8dc2878f6d1382 0x15344e04091933e)) (q (w 0x185c1378ec3124e 0x14c4fc80910efe 0x1cca0d8c1790c2a 0x30402e8d37070a) (w 0x143c4e0825f0876 0x77455d86470bae 0x354c5c287111046 0x1dfc0a781b112ba))) (q (q (w 0x155c30f80910c7e 0x231c44089070c2a 0x14c4cf817913f2 0x6c65a38e6a8123) (w 0x1cb40fd8b1508b1 0x13d43e5875f0f7a 0x2dc4155826f899a 0x2e6c52c87790d42)) (q (w 0x20840ea843b086a 0x298c6a78d171052 0x25746a98b850e22 0x8dc28789c10362) (w 0x16d4463890708e6 0x27cc32d8641133e 0xd3c1438f5c8363 0x1c440e98c64850f))))) (q (q (q (q (w 0xb1414389270666 0x27dc4f986410742 0x27e473589c117ba 0xccc5314287933e) (w 0x143c5068431124e 0x267c4fb89f9050e 0x1074137428793e6 0x1de43508b710556)) (q (w 0x7542588b9b14b2 0x353c68b88291042 0x354c5c2871114c6 0x196c0d8828712ba) (w 0x267c04889f30c82 0x185423986170436 0x27dc4fc88c7120e 0x16d402989ed02f2))) (q (q (w 0x30401140918df6 0x6c60488f668047 0x2440298ec113f1 0x145470f841484df) (w 0x2440bc823704de 0xa2c350426f8362 0x29645cd86630bc6 0x270470e8f5e850f)) (q (w 0x27e4137877f0a8a 0x9be029809113ca 0x18541d583490469 0x185c04881b104de) (w 0x3d2c4e0423582f2 0x14c04889e50d5a 0xb2c1e583968517 0x131c7838e5f0cae)))) (q (q (q (w 0xa2c288850f0862 0x1ab44e0823512ba 0x2444f281b104de 0x14e0bc805313f2) (w 0xea048c5a109f9 0x2ecc5df417981f2 0x129c12541b18292 0x391c28a42358b9e)) (q (w 0x9be37080528497 0xa2e1ef8869010d 0x148a20ac5a11799 0x25ca30fc56508de) (w 0x12947b246ad97a6 0x92e12585668e67 0x159c28a818b1c8d 0x32dc17b89648f07))) (q (q (w 0x22c652d8b1c901b 0x1062356c6ad13d5 0x1a3c36e4a278572 0x2b861638e4295a3) (w 0x149a58acde70a4d 0x2d962b38b1d8312 0x2df60c2818f0251 0x1e167748785010d)) (q (w 0x171a5cac4611d71 0x1d5c0cf4b99835a 0x234045868e833f 0x127c3bf8ede8eaf) (w 0x285c5c485650276 0x32f40444bb38ace 0x149c0818b790602 0x344a628ce3703de)))))))) (q (q (q (q (q (q (q (w 0x31444fd4c6583ca 0x185436e83e307ca 0x31460298bb304de 0x304774863f04bd) (w 0xe144878d370122 0x25144b08c7d1622 0x25ac4b2889711ae 0xf9c1db808f05f2)) (q (w 0x149c5fd841501ca 0x27fc4fd8e3703de 0x2ecc137861505e6 0x208c55e8abb00a6) (w 0x159a1f3c8210ef2 0x149c600803b0166 0x2b8264dce3703de 0x4fc016801103fe))) (q (q (w 0x1dfc313862b0276 0x28a42b2849f1e8a 0x31441f385671712 0x326c4ff43e780a6) (w 0x1ae423e89fb18ae 0x9bc30a83e71766 0x12d625a84b887cf 0x12e67a2849f0c65)) (q (w 0xf9e02986e507cd 0x2fe2487c547121d 0x4045bc49ff83de 0x291a080c52713fe) (w 0x1b3c05b87a316ca 0x18b431186b5046e 0x1b8c1f385670aca 0x2de137861700a6)))) (q (q (q (w 0x2fea1f3c3e50db9 0xf8c36e4415882a 0x30445ee86ce8f47 0x159c29384151702) (w 0x14c76a850f13f6 0x25ba4ffc26f016e 0x12aa570c999063e 0x2e04036852308ba)) (q (w 0xec46324c518a4e 0x314450b89fa8763 0x18542b3856509ca 0x9bc05b89ff0eae) (w 0x277c0ce8920816f 0x25c45e9893e8eaf 0x2da49fc9e91336 0x327a05bc0530dc6))) (q (q (w 0x27ea1f3c3e70f46 0x1b7464186cf1822 0x14c3718bb30c4e 0x176401182da8c4f) (w 0x2aec55e89ff8bae 0x18fc17c814f0f26 0x24477480e51702 0x327a048c4150a4e)) (q (w 0x27ea20acedf0f0a 0xe1463e89250122 0x240c461895b1412 0x2e245d989bf13c6) (w 0x1b8c1f389730772 0x28a42b3899d1312 0xbc2048c0b700a6 0x2440af82c703c6))))) (q (q (q (q (w 0x1dfc366813f103e 0x185c05b8627082a 0x159c5148b8904de 0x2460298565093e) (w 0xf9e07680c11489 0x24602986e50121 0x2622011c0c50045 0x24478844158d8e)) (q (w 0x31f2048c0b71312 0x37d444c46278772 0x1ea653587a88f0b 0xaac0fc83ff0bc6) (w 0x1c9421080069133 0x2af40518c770baa 0x226448085e11002 0xee428789bf07ce))) (q (q (w 0x6e43c289731412 0x5140c48491103e 0x2e242b385651922 0x196448188c310fa) (w 0x1a143418c9f02d6 0x18fc11b86430c8a 0x26244ce895b070a 0x185c4fa8b65139a)) (q (w 0x1a0c64f89eb04de 0x2dc04880530d0a 0x30040808a0a8843 0x1b8c11b86830d0a) (w 0x3bc42b3449180a6 0x12442104a0b9712 0x24413786150c7e 0x2af463b87248843)))) (q (q (q (w 0x10d421d8801000e 0xf9c4808add0bc2 0x143c1dc8899137e 0x8dc4b98a0904ca) (w 0x188c0dc878500e2 0x282c09d8189093e 0x2e242b385651922 0x196448188c310fa)) (q (w 0x1a143418c9f02d6 0x27344ce895b070a 0x185c4c489f516ca 0x1a0c64f89eb04de) (w 0x2dc04880530d0a 0x300450542658842 0x1a143418c9f04ca 0x120405b809100a6))) (q (q (w 0x1b940294091816e 0xf1c4bd40918122 0x99600b8106816f 0x1ad461785cf1ce5) (w 0xcf460082c31d1a 0xf1e55a8bd284df 0x26021f3cf0113d9 0x2dfc5ab44218a5e)) (q (w 0x9fc17844919662 0xfa415382c104fa 0x39cc3168631069a 0x1ad42b28101042e) (w 0x149c71b826f1802 0x148c22e846118f2 0x26c2080c6190122 0x224210bc9c10872)))))) (q (q (q (q (q (w 0x184c30f434d9ce6 0x1e160088e7c8c63 0x2246334865b13e5 0x27da44cc08d1de9) (w 0x150c4bc49019e06 0x2de40078e40948b 0x21164228a4c956b 0x320460c857f16a9)) (q (w 0x267c4c88961125e 0x2d96361897496ab 0x1e5c52c8acd1c49 0x2dfe5b281f517a6) (w 0x2d545bf86c31285 0x25ac78a899496ab 0x2d545bfc9e51272 0x257c78a897696ab))) (q (q (w 0x2d565aa898b125a 0x1bd4379890104de 0x40604886f10202 0x19045988d0b0bb1) (w 0x19045984b8193e6 0x4060808e6a9767 0x3046255806d1d49 0x292a60cc6310121)) (q (w 0x1b0c73a4c518de6 0x2443098c5098cb 0x4061f381011832 0x306604886f10c31) (w 0x24460c860f1201 0x16f4210897c98a3 0x16f44c144219d56 0x1ad42e88c109903)))) (q (q (q (w 0x10a4270803f059a 0x149c08185650a46 0x320c37984209907 0x281c210c1010122) (w 0x1084309861f0122 0x108604886f30122 0x314464086f516a9 0x4040488c190c1e)) (q (w 0x281e0488a070842 0x3c544804b558c3e 0x24b44af89771902 0x1bd47598c198b7a) (w 0x10840808b550c1e 0x35dc71e41018122 0x18c40804421937a 0x2443798091140e))) (q (q (w 0x18c60818c2e8203 0x26f2049c33d0125 0x19044ab4a079c7a 0x24d448289c896ab) (w 0x402628c94f1322 0x3c1a048c0910dbe 0x143c0af82370efe 0x24604885110ace)) (q (w 0x37a080c35b0d79 0x244a0afc0af02be 0x337a640c9910a6a 0x14d448843c7878e) (w 0x2c8e18e8b229907 0x24f264dcc8d13c9 0x34ba534c9ab14d2 0x151c4914cb18c82))))) (q (q (q (q (w 0x257463e899e9247 0x2e0c4064cb7924e 0x281a406c98f129a 0x2632503c99b0776) (w 0x2e0e4ca89991962 0x1af2668c4c10cad 0x1b7c7124ce386a6 0x281e503898699fb)) (q (w 0x159a632cc6519f9 0x369c08e8cfd91a2 0x15945b58825091e 0x187c37985270d7a) (w 0x24437886f318ca 0x344e0fc85e29a17 0x19b61e1866d0da9 0x178a68bc6611435))) (q (q (w 0x3712697c6630056 0x3556476820107c6 0x355e04b80990809 0x2b0a2dbc5b70805) (w 0x6045a74ac386aa 0x34060478d00969f 0x24626d3c5971c09 0xcdc73b49198d6e)) (q (w 0x282616b8a08866f 0x21ba6c7c3631b1d 0x84443f486f8ba2 0x2cb62e68b2c90ff) (w 0x22426cdc2c71b35 0xae452b48918bbe 0xa2e342828a94af 0x21c245ac5b51169)))) (q (q (q (w 0xf746be48718422 0x36b62d085649afb 0x3aba578c33b15e1 0x1bc2c84dc58b96) (w 0x34461628d108b23 0x371a6bac06b1ae9 0x17340e44dc796f2 0x1b6634486d88393)) (q (w 0x3c6a6f3c2c51cfd 0xb3c3184df58d66 0x36365068d8c8c63 0x1c2422c3131089) (w 0x3b1c287437586ea 0x302e2ee8c0a9c0b 0xbe407780ed1c19 0x3be1678cfe81db))) (q (q (w 0x38a2448c6951121 0x11a46e24cff8b9e 0x31ce3288c729b8b 0x1b621d4c3a91ae9) (w 0x168c74446d987c6 0x37d61698df49aeb 0x29ea318c0150c61 0xb0c7164a7b8662)) (q (w 0x34a63228d289c1b 0x221a711c4c50a05 0xe1449988c1157e 0x2bfc2eb48c1931e) (w 0x1f8a55fcabb0e32 0x38a600780130022 0x32c2715c52f1329 0x1bcc6324e2d8cb6))))))) (q (q (q (q (q (w 0x4fe09f816898cb 0x37ba632cc6513f5 0x19042484def8686 0x90414b82189c63) (w 0x40470b4297848a 0x129c31e4e378c26 0x96c14585cf1c7b 0x129c728428b8d0a)) (q (w 0x393630981009c87 0x3522715ce2b1321 0xa2e14582d30292 0x2cfe49e8325167d) (w 0x253c4a6852f12a5 0x127c698803a9a93 0x38445f8830911da 0x25941db82cb068a))) (q (q (w 0x3b2728cd590daa 0x259272fc3c10626 0x359c22a8e5f1b46 0x20fc3ca8b53159e) (w 0x184c35f89bb1ca2 0x15fc4c788e710c6 0x2d8a6d1c9bd0cbe 0xe3c6d44b639a1a)) (q (w 0x1eec396805d078a 0x359c20e843d0f6e 0x2d4c2ed8027159e 0xabc19287f70eda) (w 0x197c5b186450c86 0x33540cd8df2804f 0x20fc35180690cda 0x191401387ad102e)))) (q (q (q (w 0x1fbc19282af16c6 0x1d6c2398da31266 0x27044de857f0cbe 0x239c45389b7131e) (w 0x31944d989b910c6 0x14bc3adc6f10dbe 0x27223dbcc65048e 0x38dc4d147bb8d7e)) (q (w 0x1c745ac801e9347 0x31ac1128f411486 0x24d419281db055e 0x1db43c48d291346) (w 0x272c47588670fee 0x11b4698883696b3 0x1b5241bce11093e 0x2fc441b83b70b6e))) (q (q (w 0x1a8c4b3863f0596 0xc94157836b16c6 0x20fc4d18c51126a 0x31945ac87ad102e) (w 0x273c32f89c50eb6 0x1edc4e589c70dbe 0x1edc4e285430de2 0x35243ad8e2b0eb6)) (q (w 0x1d6e22a85e08b6f 0x100a3dbc2cb060d 0x98241bc3bd0556 0x193c1ba49a39a32) (w 0x199c2db4375968e 0xec5cf466798ca 0x206c01e8087010a 0xb141d083750e46))))) (q (q (q (q (w 0x199c2e785d106eb 0x1b7c2dbcc650b6e 0x1c8e33486d48ccf 0x27164ee8b7f13c1) (w 0x38642978ac11c49 0x224424846678cce 0x199e36f86668923 0x199c4e785b70f75)) (q (w 0x14a22dbc6f50dbe 0x3fc5da859f1656 0x34843bf466798ae 0x1044560c4a7046a) (w 0xc2a5acc2d105a6 0xc2a5bfc03b007a 0xf6c54b8b9f8af6 0x2dfc34681490206))) (q (q (w 0x2ed41a28bf10ba2 0x2d6435a4c518596 0x364424f8d3098cb 0x96c2d183ee9a1b) (w 0x34345df81b106f6 0x173c2e884110292 0x16dc6288c650d66 0x2a5c7a78bbe98a3)) (q (w 0x3e40a48d0d0a4e 0x1ad45f885d10822 0x7cc1b54bbf96b2 0x2f943e488330fb2) (w 0x323456082d305a2 0x1ad45da89c51246 0x173c20841f3977e 0x3d3c0d847d98ba2)))) (q (w 0x5246868a9706fe 0x7cc0d8c6b30fb2 0x167c78e8c2e83e7 0x315c07f834718a6) (w 0x31440f947d98596 0x1f38b6e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14647012050793696116740),(4,13691756725),(5,7121298996997744017558),(6,1387139475112747028),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,1040437629345521833),(15,145140366901257),(17,25692219556204164505796614),(19,315041202859329414375763903804414431039788253496524804),(20,1144046262788374758),(21,11806208974138999431207),(22,8744815143515535458450),(23,1148547113099509926),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,1121523314097201315),(35,11275534473),(36,13423018121),(37,13423149193),(41,1144050660432199899),(46,15089778950057228369924),(47,130307900055741),(48,1044962122310475815),(49,819753550150434983),(50,11363464596172608692259),(51,188185324230183448801647394820),(52,14093884489945752018975),(56,13691617436),(62,14942214005766452543494),(63,10920747242002669969446),(64,11437553318590417379366),(65,122060220833939),(66,106663500832914),(67,106664373272722),(68,113812473921682),(72,1049465171914481850),(73,616563660620990963579046101144),(78,810737553594581141),(79,968374537346662553),(80,1148520721666203814),(81,11363487116369903132708),(85,1878015339741216787),(91,7822257256847622438975),(99,10182981046451145187346),(103,10625756950164750401559),(110,810733705035423890),(111,954848893111279762),(112,954862087519248530),(113,954862087519273109),(115,873804442729988242),(116,544968543952085028),(118,51509674140279809521464314950674677764),(119,968378385771577491),(120,10256632915856673923090),(121,10256777031044749778962),(128,136904768299161),(131,819742003801809042),(132,616560336148859570236603687058),(133,954869236425367636),(134,963870386419851410),(138,102816485245076),(145,11437553315291949621286),(159,8080520668986196787347),(170,11806208975238511067165),(173,129660688624812113319378964),(175,116558635663509),(178,828761849185181853),(188,968380583385440407),(190,14462675234789779685392),(191,129660762420795607546544150),(207,14462679717496471388184),(216,1058470721700421819),(217,123156108107928),(218,1008911880453079196),(219,1008911880453079192),(222,1342130966160039973),(225,8560095491302897246344),(228,130857387475107),(235,117661972889721),(236,206716306726953),(239,10773132750418941878306),(243,94569275629730),(244,98967590576290),(245,98967590600869),(247,8670956121172873871555),(248,11216124833512066236456),(249,345768261881402490601697518213049563439189),(253,10846928735012546469922),(254,10847144907794660253730),(265,819750800968704162),(266,1035932928931324066),(267,1144030867007455301),(268,1035927981531652258),(278,576938395988393139866659250336),(282,129758144454851),(283,129758010237125),(291,15033917536),(292,130305752391836),(293,8191340774156578275486),(303,881445952104505549421138804742),(305,589329282504779927391449628818),(306,878301993499820183),(308,810733705035440277),(311,9187537021075908370600),(312,11806208975238511042597),(313,139652338770006),(323,1914091971288031279),(325,1148547112294113455),(326,1008912980031717497),(327,1148548761762881719),(328,1333096278779002897),(329,1396176911138742319),(331,574473698252265855907775398024),(342,18776927656597554358921924727409786884),(344,117110069223576),(345,15168102581),(350,1080961229026328744),(351,1080969475564880044),(352,1080969475564863656),(369,959373385271623826),(377,1008922877246775354),(385,124257096229015),(411,106115154485396),(416,7932969250889076621465),(422,58639691468378040452792471),(435,8781690634858913194150),(437,4685968447310448222249),(438,1062973771571871890),(440,864791195288543289),(442,5152348604499560857127143765090466),(443,11437445230550160171049),(457,195725620584484),(459,8744625990132565426349),(460,112163139592379),(463,112162871140533),(467,112163139592373),(468,869294245160394905),(470,123159530381337),(471,126456052408487),(472,100617462063273),(483,2292167330179581027882624524558361),(484,14093884491595489140783),(488,7637875394953573073032),(499,139653413290086),(500,1144019871287689398),(501,14429970591),(504,1144028117624897718),(516,123159531028601),(518,96717644530288698296016921),(520,118210520432786),(521,8560226109437798326425),(522,136351925076075),(523,1013431975708008608),(528,42207857199137173118275053908074365040),(530,64080005239605309669081234),(542,11953868503918762827842),(547,112163609419970),(548,116561655931074),(549,116561924366530),(550,9187528014428355788997),(552,113261375971486),(556,12027664488512367419458),(566,8707921669113622519971),(567,126457461932231),(568,1035945575865442498),(570,14499438098204019703812),(574,123159530635385),(576,136355146842232),(584,628944266286871241502801453097),(587,15772123292),(592,1148538315395580050),(602,23891517517),(603,927837192025522216),(604,8781713157805590667445),(605,126941195970631135958483012),(615,1657386792527847503),(617,2509009418146170568712),(618,878300893853974677),(619,124825649582289029129912390),(632,5152192607428449456281044767907860),(634,12396644407632502292552),(638,999917327796682905),(640,1080978823360118984),(641,1080987069898670284),(642,1080987070838218952),(643,1080987069898653896),(658,1013430327111630998),(697,237712598388855283939478208516),(701,113262516822174),(708,130305551278274),(712,855786745685713044),(731,9187514499781652824276),(734,1144037462735388731),(737,1541591888941272553707278082113540),(750,23891640325),(763,1148544913002389558),(769,136905372786872),(781,8633995072433504403602),(783,1035949974784499912),(784,195720317820963),(786,11437553330685716389913),(787,29319587364913703173922841),(791,3252549),(792,8486470648993630453907),(795,11476992165),(796,6247710084803767866956607194988583),(803,195728707903685),(809,1144037459111125017),(810,16175177884),(819,69521315270129345927504025),(820,1080992568865448047),(822,14093884486097931083823),(837,112161730027669),(838,968378385838825619),(851,8707822577826521374876),(853,130307900022971),(854,767597786244073872459924201513),(855,1058450378587398298),(869,1769983929903431738),(876,9408879931715770310831),(894,968380035307593881),(895,75262569062031781549850772),(898,1148548761293119647),(899,14351864145614343290884),(900,123709756727494),(901,1541621601013594069809542570573828),(902,14794631044877875544068),(903,1947346557762028715567063146561542),(904,66527701696548),(905,1896097360766238773),(906,19932323896),(907,3514709),(908,3547457),(909,544992184458739750),(911,3252489),(912,14315015698961427202052),(913,115461271264321231934701630),(914,14610163604140780027908),(915,14794640053176776130566),(916,14942204997467551956996),(917,15975263202939601338387),(918,14351918195407746891782),(919,1582216129875072045039775274549252),(920,14610172612439680614406),(921,71939757254720655659229371),(922,1751969531393949754),(923,4464404832252842123284),(924,117106108964905),(925,3514711),(926,3383643),(927,3219733),(928,14647093112288856678418),(930,3252503),(932,3449113),(933,3514649),(934,3186971),(937,3416379),(938,3416411),(939,8634085116382598930465),(940,3219749),(941,1612349146651091011),(943,3186983),(945,3252519),(947,3350823),(948,2548009),(950,3449129),(951,71939646596776409353797790),(952,3547433),(953,3186987),(956,3383607),(957,71939794188723605458084010),(958,8634040113377983004778),(959,15906726044),(961,8191340774156578316474),(962,8855365003568129228912),(963,7416419872882147139734),(964,3449141),(967,3547445),(968,122060220784841),(970,3449143),(973,3547447),(974,3318087),(975,1004406083547447455),(976,117269973957713831009583108),(977,1148548761762848943),(979,8781708649255677542556),(980,2941249),(984,1044962120432017571),(985,1080969476370210990),(986,132506923262133),(987,855786745887121574),(988,8781690634858308944030),(989,128657222787158),(990,3187015),(991,14462634706242028232770),(992,3252551),(993,13691789501),(995,873800593164091450),(996,873790697559441448),(1000,3416405),(1001,824258248953872534),(1002,15772475570),(1004,616563660879389499098597228697),(1005,927837191354384408),(1006,1144031961552789577),(1007,1008905282779029556),(1008,3187039),(1009,900826588974825544),(1010,58337681405931764070031520),(1014,3514721),(1015,954862088324022309),(1018,1071985919434211494),(1019,3449189),(1020,25300926532),(1023,842274297536159913),(1025,58639912743720936706351157),(1026,131954281685163),(1029,131404995747998),(1030,6288071921743829599745534606344254),(1031,1441187619047669777),(1032,1144020968852832382),(1033,14295834819),(1036,1067481766225600674),(1037,1058450378587521197),(1039,1116999371088609400),(1042,14228742341),(1043,128656686538949),(1047,1008912980031717472),(1048,873798394140835894),(1050,954869784503271508),(1051,96718234826095758131191840),(1052,12080996517),(1053,1040455772025512107),(1054,106115422937242),(1058,19647332235249081842532390),(1059,136904701313193),(1060,5152326320066700285549632944062524),(1061,927847088032825408),(1062,11806208973589176557600),(1063,96717644530287597978984473),(1064,594278926303858354391889772680),(1065,475425196851623666408200011798),(1066,169336870731781),(1067,71939757254703061325463722),(1068,1080969476504428716),(1070,1022435323785953426),(1071,8781690634857503539346),(1072,39881525585590512148580508407468163208),(1074,136353804877976),(1076,1071985916682657955),(1078,1071985919098699949),(1079,8892402629444485013660),(1080,69823546725023656029962390),(1081,569483248557709473859642834972),(1082,1035941175671111782),(1084,206716306726967),(1085,896282853212880934),(1087,8523364145387386757278),(1089,8781695141206178521257),(1090,1044948926493917320),(1091,1387144423317872681),(1092,136904701452472),(1094,8670956120073295003800),(1096,1144042955796766823),(1098,68613550850134814577860757),(1100,1144046262788341919),(1102,128655075303478),(1104,8302039254095380144290),(1106,1117015867252965428),(1108,136354475983000),(1110,8265105222005637136505),(1112,1400676113659125801),(1114,1117014765660282965),(1116,71939757218683061540380835),(1118,8043600154838470156311),(1120,4300346255729732458875301422129205),(1122,4169459615448154292292),(1124,819747501359243321),(1126,127008827916394),(1128,100065961246871),(1130,102266125508775),(1132,869295345141883030),(1134,1062978718233223331),(1136,5030631862444790263005949436297276),(1138,7859218298442515480729),(1140,8670987650768714547362),(1142,855785096552456355),(1144,981897980142665818),(1146,66527701671977),(1148,1035951069798907989),(1150,8781713157805590405283),(1152,139654084378736),(1154,4169459615445604016169),(1156,122060220588191),(1159,819738701575397430),(1164,117661167190137),(1169,1080947480969617493),(1183,767595368392479713289621602363),(1233,579413369261873683508621492378),(1235,4685981960310501318729),(1236,767592344971126034494074978376),(1250,628946083992661243187493666912),(1277,136354475983060),(1278,123159665344633),(1279,59156893062007421431880459747261022214),(1280,864791196093849657),(1281,123159665246329),(1282,6715371514092491055158),(1283,4868332966094153579178642782543984),(1284,1116998272918429749),(1285,1058467972920918175),(1286,14295670937),(1287,104466155479194),(1288,8523301092793580413097),(1289,118210789040281),(1290,6752269527285920612488),(1291,999919528095203486),(1292,15033172059),(1293,14462598659850004201478),(1294,131405465313438),(1295,2089281327771555914135819929124868),(1296,3088695),(1297,127008492937417),(1298,869299194237984922),(1299,58337681405931763935813792),(1300,140203504918735),(1301,628946084214071732561583390922),(1302,1657454962584436784),(1303,1697891148137685030),(1304,14295867587),(1305,1071985917487964323),(1306,851279295821291666),(1307,74961665921332865108639900),(1308,1724175665335251888982071854546948),(1309,116560313409685),(1310,1035945570160394325),(1311,24025817095),(1312,5152311464786228860986334154571889),(1313,14499483139698522718212),(1314,900822186565738554),(1315,136354475983044),(1316,130307899932843),(1317,123159665344712),(1318,11437274093764252966950),(1319,14295793685),(1320,122060489056403),(1321,8080520683831013138586),(1322,136902688047273),(1323,7121258459103539544200),(1324,3481959),(1325,2941239),(1326,9372026984762365960366),(1327,6973698017312745242760),(1328,1744965),(1329,544997684500004920),(1330,1144024264971395159),(1331,23892369444),(1332,579416390875122137171707232309),(1333,3383655),(1334,127008023060630),(1335,999919526484598963),(1336,1121496924677259414),(1337,8523413693780588830886),(1338,25300598820),(1339,3088681),(1340,1148538315932745878),(1341,4464621033075992174633),(1342,1697919189308276784),(1343,3088743),(1344,3383679),(1345,3137913),(1346,2924853),(1347,136904768397481),(1348,14429634631),(1349,1878031834496180244),(1350,544966344794472468),(1351,14698537114),(1352,72845197051658138817970329),(1353,140202833797270),(1354,8523364146486831153298),(1356,3481897),(1357,207265324654630),(1358,869297544701878422),(1359,869295345343127705),(1360,129207314702490),(1361,6936804533563573993620),(1362,927841590474686518),(1363,136902688022697),(1364,21542936632),(1365,3088705),(1366,8080529691030267969683),(1367,20871847992),(1368,23892697301),(1369,3449209),(1370,524948843125923952685883793544),(1371,14295867593),(1372,1040453574143320214),(1373,3416421),(1374,3416373),(1375,1072182108707298240758859415608),(1376,129207314702523),(1377,70125113998057619821199513),(1378,8781695141208057897161),(1379,9408839380075791401135),(1380,1148521271623344282),(1381,8781695141208057634985),(1382,1612358493171146790),(1383,1612358493171146822),(1384,631421964218832994419017760942),(1385,14093884491595690663998),(1386,128657088569428),(1387,1035941177416278213),(1388,819742003801809045),(1389,1612349146651091017),(1390,495455339551440964),(1391,544972942065704980),(1392,8633941017688204460089),(1393,16712007737),(1394,8560329705973458952358),(1395,8781695141208057569449),(1396,1396207697866981431),(1397,1071983720075411495),(1398,129208119943349),(1399,999917328669417622),(1400,68010010358604226440372377),(1401,6789226075724801400982),(1402,70124486727690471777525896),(1403,869295895300423828),(1404,8301904120816382165128),(1405,8781695141208057569443),(1406,70126220762173494508462216),(1407,96718235033290478719582264),(1408,819753549076562071),(1409,103366442524835),(1410,11363577191111565156377),(1411,68010305569566946797797503),(1412,96725429056287803458363437),(1413,574474002033287802400930152614),(1414,11363739320698083385380),(1415,8560244123836442230920),(1416,11363577191111296720925),(1417,96717644530285399425548319),(1418,999917328602087577),(1419,11806208971939237896224),(1420,13135225826743652696132),(1421,195720318197837),(1422,122060220391579),(1423,12550840429),(1424,11437274092115052650518),(1425,11437373174605591011353),(1426,500914421643802292225601091979132369158148),(1427,13577312605488510935113),(1428,1121499673590669476),(1429,1035952722691031239),(1430,1071983718196240547),(1431,196828622020711),(1432,13577312605488510672937),(1433,574473699359205628662618013832),(1434,15237402452140289875993),(1435,1387139475112796180),(1436,89464679908407982143356936),(1437,71938096822548198619160739),(1438,195726290624553),(1439,53173988189115484340536926669763944480),(1440,1053965468308594809),(1441,1612349146650828835),(1442,7932924203346387214472),(1443,15839223989),(1444,120410819084474),(1445,71946189447526627066582140965877841926),(1446,554657893206664477826278998166),(1447,119857573224594),(1448,13135468935899433574436),(1449,3449191),(1450,1053941276435390516),(1451,1612349146650828841),(1452,1058466323385245875),(1453,9187518998432739565704),(1454,855784546662473897),(1455,71032472495102539003814066),(1456,122060220391577),(1457,4169459615995359830057),(1458,139650191024182),(1459,64079857656643871470452887),(1460,959370086870974611),(1461,131956429430987),(1462,1396220891603853350),(1463,1035951073825849446),(1464,1612350796187099206),(1465,1387141674337476649),(1466,9187446923243293974664),(1467,111225344850645033773703209),(1468,113261375897751),(1469,855787295844245658),(1470,860288694569083016),(1471,7158165463548002844818),(1472,628944266766509109265677230116),(1473,579423645611018770628639105088),(1474,206716306726965),(1475,1396198901773959223),(1476,129207516225731),(1477,1603343596931948585),(1478,70126184003807081819349128),(1479,837768498012176421),(1480,23892369573),(1481,11437981243018859446327),(1482,1148538315932819657),(1483,70126220762172394527023240),(1484,1013431975908974745),(1485,3481969),(1486,8523265061247782371497),(1487,62266727195152508242870422),(1488,188573156950054),(1489,9187383865151929393302),(1490,855787295844130979),(1491,136904768413849),(1492,55617340003330373889319048),(1493,29231292870764793461572785248373097691872525074436),(1494,918837140468826260),(1495,579420018538358008603005010004),(1496,968380583385489559),(1497,13577312605488443564073),(1498,15168135351),(1499,1148520721598955670),(1500,13577312604387119996969),(1501,195720653414436),(1502,136354475966551),(1504,7859159754946901352601),(1505,1040435979809480854),(1506,4058770141606545268804),(1507,999917328065355935),(1508,1058450378654703779),(1509,128657222451259),(1510,122060220653727),(1511,128657491050555),(1512,11437274092115052650534),(1513,11437445232199628939305),(1514,1071984270166769859),(1515,136901614280841),(1516,9371950397727291424942),(1517,923343489412317364),(1518,131957302050973),(1519,7859249836836194402440),(1520,8523251547150365376681),(1521,7416419872882147139732),(1523,8670987641972017627331),(1524,123709488226502),(1525,8560329699926614810820),(1526,8560329705973190516902),(1527,136354475868312),(1528,15772180658),(1529,11437373172956055117849),(1530,8301940162808614428822),(1531,918837140670292132),(1532,999917327796682898),(1533,1148548761561784510),(1534,122060220735683),(1535,104466155479210),(1536,15772065955),(1537,9408807852129016660127),(1538,8597191662327154942121),(1539,1053958868621434964),(1540,128654941085748),(1541,2256099855298882340245098690839372538149239665133755695110),(1542,8670825501939333480623),(1543,1144037465621446831),(1544,579423041849148337993459122327),(1545,108208232837426736717086790),(1546,9371954918371161129135),(1547,13873068564792917426282),(1548,42207857213996080367158461094388105343),(1549,1035950524204638402),(1550,88255385108873683681992741),(1551,1017936125225369795),(1552,954870333856481429),(1553,13577312605488510935119),(1554,128654940790836),(1555,1004422574141300882),(1556,819747501359702073),(1557,7859182271295569412253),(1558,6715425557287482589209),(1559,69520023853916902279889046),(1560,14295441555),(1561,1044957722989633672),(1562,1148540514955976878),(1563,9408902456310104449197),(1564,14631256191),(1565,819754099503210553),(1566,864790095776915513),(1567,3456766605433942619774236396733917710283571206),(1568,139652607492155),(1569,17047437371),(1570,1703910586891928834940339568640004),(1571,11437553315291949621270),(1572,96718234826099056934559785),(1573,1053965471529771114),(1574,911196413097301902847384584298),(1575,13577312605486631624745),(1576,42208039768063728194515757310997389481),(1577,7932955736791659724953),(1578,96718234826099057001693225),(1579,122060220588185),(1580,1878118146360385572),(1581,13624737989),(1582,1878118146360385577),(1583,4543757461148995402351227949990024),(1584,1693459025088544889),(1585,1607815856853909524),(1587,1085496718383702214),(1588,128657827389637),(1589,13134590733973505613865),(1590,10256777031044749778965),(1591,1657386792662081613),(1592,10921224623563372568612),(1593,1058456975657246874),(1594,1062978720179380399),(1595,11363577187812761837597),(1596,999917328266600627),(1597,1445688469493293076),(1598,29319587364915352709799961),(1599,8855491103255029473344),(1600,963875883574796352),(1601,837753099413790778),(1602,139650057068596),(1603,1040449724912951449),(1604,1144020970262388862),(1605,9371810782839703584831),(1606,1143997876692328533),(1607,15347943297296510533668),(1608,14698406047),(1609,8855491120847215517792),(1610,8892389116449197318345),(1611,9372026982009962094644),(1612,139650056806452),(1613,1144037460855996501),(1614,64684320570944889677881480),(1615,1117005968963780728),(1616,83571004678161),(1617,1144050659828088958),(1618,927840490963058740),(1619,544969643530838054),(1620,544992183921860649),(1621,864779649745617045),(1622,1387190602604912681),(1623,98966449619093),(1624,4169459615447751761993),(1625,1333096279584350215),(1626,8781690634857772146863),(1627,5152207462709880134071768723210299),(1628,986399381149384853),(1629,892989),(1630,15772041379),(1631,15772082339),(1632,8855446031523554091104),(1633,96717644530288698228908057),(1634,1053954476615459010),(1635,999919528095154328),(1636,128106796474565),(1637,9408686257138100986026),(1638,1053947873505157184),(1639,9187550532427432255689),(1640,1080994218401947820),(1641,67706930276892741375017096),(1642,2292152470062705267505270049783812),(1643,67707742032730969016090745),(1644,1896048432230342676),(1645,14295851208),(1646,1144024264971591765),(1647,96718234970215894479085593),(1648,1116998264529788969),(1649,136904768397465),(1650,8302003213204337139848),(1651,1333096279584350225),(1652,202317723713553),(1653,139653681676340),(1654,96716463925153882997784605),(1655,1013430327111508121),(1656,7010587004609114611861),(1657,8486506694834220736662),(1658,8892389116999288766630),(1659,124808261599429),(1660,1148544913472209071),(1661,8560194582591139291289),(1662,999919526014550167),(1663,8670992119180412764308),(1664,932356736383549611),(1665,1148544913002586302),(1666,1008922877649428544),(1667,1008919577906888800),(1668,15033426016),(1669,9187514498682141180090),(1671,23892500588),(1672,71637488735172821102379162),(1673,1612349146650828847),(1674,24764162104),(1675,970579147049783329211019296774),(1677,8744603470484557111450),(1678,1035945575865442501),(1679,8892375602350102462600),(1681,139653681234011),(1682,508967238280806468),(1683,7859159753297432559769),(1684,195720653479981),(1685,1008928924963709084),(1686,529896976837566951284274249849),(1687,886461786363329514319882158127),(1688,120410080764051),(1689,981868288160776277),(1690,14093884491595019575358),(1691,544968544019193876),(1692,67706930276891641863372936),(1693,981902373021237333),(1694,579413671530262612657850040474),(1695,76775054668776904565440662),(1696,1058466322579955899),(1697,3984802995485806985236),(1698,89464679908407982143356964),(1699,837753100084879418),(1701,122060220317767),(1702,56221249263085057997226039),(1703,544996034964029478),(1704,11437553318590484504614),(1705,9371810779537410564153),(1706,5172608730274814856774245351186568),(1707,1441187618913452049),(1708,14093884489946221781047),(1709,9372022455321329320094),(1710,869299194237960362),(1711,544996034964021289),(1712,1076460377775333538),(1713,13909844948895939362871),(1714,999919526887129244),(1715,1612358492499927119),(1716,911217564834510601242796285999),(1717,129207516225743),(1718,8670825501388973662362),(1719,1071985919098437788),(1720,9187518994583979081924),(1721,2367765),(1722,1004423127856693410),(1723,9372026958920352137279),(1724,8744603467186022228116),(1725,7932955736241568293017),(1726,9408852907369227051191),(1727,103915929772194),(1728,1085498367852232874),(1729,8781695141206715383966),(1730,9408884439712907468966),(1731,1085494517682479270),(1732,1603450795893104685),(1733,123153826127957),(1734,7859218301190354968628),(1735,1144019870682701883),(1736,13691756731),(1737,539799590273130441112164728978),(1738,1058459173606678686),(1739,13872915412714007478337),(1740,13577871053491706536009),(1741,1121499673456353443),(1742,6789217068525546659901),(1743,14631256171),(1744,864791194214801465),(1746,136902688039081),(1747,1013432526134689918),(1748,19647332235249631598346276),(1749,1058467972921122988),(1750,140202431144138),(1751,8523224525002509721750),(1752,9408956493459728589012),(1753,1144020970128171134),(1754,124259109716151),(1755,1914091971287842864),(1756,1148549312122437783),(1757,9408668240540568248486),(1758,963885232645791938),(1759,8781690628810659405990),(1760,127008827957394),(1761,72543851211623300177567893),(1762,8523400185181669712063),(1763,71939609662749818309951646),(1764,1040432131384615062),(1765,963883581633183830),(1766,864795043109781656),(1767,1148540514955804839),(1768,8523364145386782736542),(1769,1040435979809628329),(1770,77077839584549566758051999),(1771,1076489519061254295),(1772,927847638929694901),(1773,1148544913002537134),(1774,131406606360739),(1775,1144027566728003710),(1776,8781690634858913095846),(1777,116561655562361),(1778,96718530190178667869995049),(1779,70729097265500169176367258),(1780,1040449724778561682),(1781,7010591510957521100953),(1782,1067481769782395051),(1783,7010587002960048496790),(1784,7010587004609718722710),(1786,76775645036653652596973747),(1787,1040453574143099033),(1788,6936804533563641110676),(1789,9408897951063156121801),(1790,1022418282630906004),(1791,1148547113099706558),(1792,76773947729005798654902398),(1793,128657558904986),(1794,128657559036090),(1795,9371950412572107194489),(1796,10920765254751643549704),(1797,117659959255191),(1798,64080595535415668374732946),(1799,842271547012087957),(1801,129755191402651),(1802,15839363259),(1803,123159665344664),(1804,139653681938516),(1805,524943402849046212464709173394),(1806,14295474329),(1807,9372063014109274964155),(1808,139654621642872),(1809,1080994217730908366),(1810,1144037465017450622),(1811,15503679651),(1812,927851486079336520),(1814,4169446102449846394953),(1815,9187325324955051434148),(1816,34156213169751279626805289),(1817,66525017317417),(1818,7859182273494592667801),(1820,7121289989799294681252),(1821,15839363265),(1822,8781708649257691013290),(1823,5030483276391110641668763513479193),(1824,64079857652126527008161928),(1825,71032583243129772234465454),(1826,136354475983048),(1827,102265185853589),(1828,1053959974776938602),(1829,824258248618221716),(1830,136902687924377),(1831,13872915419314231648342),(1833,131957099847792),(1834,628946084140091075087777603652),(1835,628948502213280389916307472452),(1836,1693459025222631545),(1837,999917328065093787),(1838,1148531167496462499),(1839,421971238565700394553513316454088336080900),(1840,128655746392128),(1841,1053958874460004458),(1842,1144037464077221973),(1843,1144037464883134590),(1844,7084387493899240202298),(1845,17047568570),(1846,131407344656581),(1847,15704998015),(1848,7084387463658375430199),(1849,106663500767381),(1850,1008923978503766074),(1852,117661166936149),(1853,732940295017623062850151153688),(1856,6936791021115222990996),(1857,74962256307206961366515768),(1858,1117015867253235859),(1859,8191322743263917785246),(1861,9371765743541136859193),(1862,1121496924677275796),(1863,8486367067297953923135),(1865,106663500800151),(1866,139654620708923),(1867,139654621249656),(1868,628946084140266739667870007454),(1869,7822293274650800496727),(1870,1144031966519083129),(1871,6863008542919232012345),(1872,8634076146023091626146),(1873,824258248953856148),(1875,123709756727498),(1876,986399931912011934),(1880,1144037464882741374),(1881,9371954898027645567102),(1882,1058470170266607775),(1884,140202431144134),(1885,66527701794872),(1886,124259243933883),(1887,7600918848713782444179),(1888,1144037464882528377),(1889,14295670941),(1890,132506923401403),(1891,1053962723623739578),(1892,927842140230459543),(1893,122060489162949),(1894,13134919548979213008954),(1895,1008916280177008698),(1896,1117015867118518392),(1899,122608030015637),(1900,963872582959538234),(1901,6936804533563976687785),(1902,1148554259388391624),(1904,963886880973070394),(1905,120410080755861),(1906,8670938097428045684914),(1907,1062978718233108643),(1908,8781713157804248031390),(1909,968382784556253333),(1910,7896134315033767428217),(1911,616558219569349973360910762130),(1913,999919526887252140),(1915,959372836052836505),(1916,9150512907099087233144),(1917,71032730672951778725888163),(1918,113811936993429),(1919,55617081735402543207702664),(1921,131953878622320),(1922,1080990366889402479),(1924,819738703185780789),(1925,13208440776058034765862),(1926,4827755765672994872631162500858019),(1927,7121258461852318597268),(1929,8523251547150365376687),(1930,4685981958109330333737),(1931,628946084140266739667064602770),(1932,628928552723350185825186381882),(1934,927846539149631651),(1935,1040455773703495846),(1936,8633941017688607113279),(1937,15168135315),(1938,15839223981),(1939,810731503931039785),(1940,8080529691030267969695),(1941,117111143178397),(1942,7822239241349198676025),(1943,1080981572541161584),(1944,873798943896707223),(1945,963886881375723584),(1946,116560715833428),(1947,117111143178387),(1948,756688308402659385),(1949,954873084648562746),(1950,1053965466228047957),(1951,105563922063512),(1953,102265856712744),(1954,15839363253),(1955,9371954898027645567072),(1956,1612349146651041871),(1957,129758010237141),(1960,128658297020563),(1961,954852741670437013),(1962,7010609527555859275949),(1963,6936818042713390014618),(1964,846779545692692634),(1968,11437526295343385714710),(1969,1144030862041358423),(1972,8670816490891183988889),(1973,8670811987291556618393),(1976,8301940156211544694937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2156026 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2592419c0ff15e5 0x24cc0d8836b176a 0x26f44e0865f18a2 0x16dc0f989b9131e) (w 0x1b3c24d8d908363 0x1afc79041f386da 0x243c4b5436d8e46 0x2e6c35f8c4c921f)) (q (w 0x2a5e334836d1082 0x27dc4d88e2d13e5 0x2a5a579c9ed13ca 0x15d40f98bbf8c7e) (w 0x1ad416884110c3e 0xd6c35e86130cce 0x19044b84be58b6e 0xc4c17c4c5192de))) (q (q (w 0x2d565aa895898cb 0x31925c1cb831335 0xe046288b55076e 0x20fc3ca8563152e) (w 0x258a54bc57506da 0x25b44b589711c5a 0x2564716894a9a1b 0x3466632895512a6)) (q (w 0x1b3c31f8c4d1a1a 0x8e459d83b706d2 0x28ec0a081b50256 0x39454b8b830ad6) (w 0x210429487951736 0xdb40088b2b107e 0x187c2ba859f0b46 0x2e0c01485d3039e)))) (q (q (q (w 0x8e63598af30cd2 0xda636784c91b21 0x313468683c11a31 0x1e545cd83690c7e) (w 0x14141b6883f1082 0x217429180e50aea 0x6421684270856 0x2e0c3338be50472)) (q (w 0x1af43098af30cd2 0x8e60d885b706b6 0x35945a38575177d 0x38bc20880d503ca) (w 0xb141d08b031d02 0x184c3338af30472 0x6c42db835b0d7a 0x25c4482892a8473))) (q (q (w 0x10b64a2896f12c2 0x24f2282c3a11605 0x10b435f89e706d6 0x2ecc49d46678cd2) (w 0x199c730492b93d2 0x2d1a4f4c3530ccf 0x141417581e7050a 0x27a433382c50742)) (q (w 0x224471845058fb2 0x27dc4ba894313e6 0x1f6428289ed133e 0x38640d885b70472) (w 0x150c4d542398362 0x35d2282c6bf13be 0x199e2cf85a30022 0x184c70c850515e5))))) (q (q (q (q (w 0x14160d883450d7a 0x3c341bc827f0581 0x73c30f84611e3a 0x148c21584110396) (w 0x24820e7cbb50596 0x1afc4ef89ab0aa2 0x178c3d48b3e8583 0x19a44f389570eae)) (q (w 0xde41c18e610d7e 0x1edc0f6829b17fe 0x2c3a3abc3d90596 0xc3a3d4c48b084e) (w 0x1ea23dbc85d0396 0x2ed416087570d76 0x1d5e2db8667008e 0x2e044ae81d30125))) (q (q (w 0x250c4f98891120a 0x24e4f6899f13ee 0x24a3eccbaf1379 0xf643db85210eae) (w 0x2ed428281cf0cce 0x6c401485b70596 0x33f429340298472 0x2b3c49189e08127)) (q (w 0x2b3c4de41cf91f2 0x20fc5a981cf1372 0x279a0e7ceb106da 0x2e6c2f089971256) (w 0xdb441f884116a6 0x113c0e745058cd2 0x15d42d181070a52 0x16dc11c80290126)))) (q (q (q (w 0x2bcc4e040298362 0x6c47a880288127 0x11bc595863c8053 0x37bc294829d054a) (w 0x1b0c52241b181fe 0x255463e8982839f 0x342211cce8f123e 0x3ac40e7cf35039e)) (q (w 0x342c2cf86670362 0x21a0d8c5b70052 0xfb414e82a51c7a 0xc3435982cd059e) (w 0x1544488446f8616 0x16f43abc98112f2 0x6c41378619174e 0x82c01e41b18052))) (q (q (w 0x14a4237863108ba 0x351a01ec0ff068e 0x369401e826f0b7a 0xa468585a30cce) (w 0x25ea237c5b70362 0x281c237894d1182 0x9bc2d18667007a 0x16dc0d88da51a16)) (q (w 0xa41378f470052 0x9bc75981b11b4a 0x39ac01481b11b4a 0x186435e403d8052) (w 0x73e0e78e668363 0x73a237c5431361 0x8e44cb41cf8052 0x1b0c73486d48473)))))) (q (q (q (q (q (w 0x330c4bd46679e0a 0x2dc4c78917129a 0x254c1c28b048f6f 0x26044db8995123a) (w 0x270465b89e49183 0x39c247cc98b1916 0x243c495c2f9188e 0x2b3c227852901ca)) (q (w 0x230457187b70472 0x1e243ca8b530e32 0x23e4333883f1086 0x184c5538e4d0842) (w 0x342c2ba85b7039e 0x20320e7c03d0052 0x3b3205bc9b9016e 0x1fdc05b84390b7a))) (q (q (w 0x199c41f87951352 0x342c2ba861919c6 0x2de0e7803d0052 0x2dc75983530361) (w 0x257a05bc1cf0052 0x6c64bb892d06d6 0x65c294847f0251 0xabc623840301ca)) (q (w 0x24ec4b689830636 0x6c211cc9971d1e 0x8e4210c65f0d86 0x210c38c883f0f2a) (w 0x24fc4c342398cce 0xd4c35e82390873 0x199c41f87951832 0xf40148d0b0aea)))) (q (q (q (w 0x8e605b85b7039e 0x113c0e98eeb1c01 0x191c2f2821f03de 0x1e5c55d8a9914b2) (w 0xe0c60086bd0f26 0x2f4c18d82af03ea 0x250c4248a4106a6 0x27b44cf89f712ea)) (q (w 0x2dc11c898b1d66 0x73c01e80290b6e 0x24ec66f891e816f 0x7be4ee89971d1e) (w 0x123424584c30a05 0x10e421081ee8473 0x20fc42187950e32 0xa468585750cce))) (q (q (w 0x7be0e7803d016e 0x25d44a183c7124d 0x322c4f6899f13ee 0x2dc4e281ef1316) (w 0xa6014803d039e 0xf62a18551122d 0xf44d085471229 0x2de1688cbc807b)) (q (w 0xdfa014c6f10051 0x2f4c49c41cf9eae 0x7be4c0899512d6 0xadc1e3c2050485) (w 0xd1c5cf8c528843 0x1bd4014443981fe 0x22ec47d872e8053 0x1b7c014447f90ee))))) (q (q (q (q (w 0x22c0468e428b6f 0x16de37985b68c8f 0x1afc4dd8a6912ad 0x93477980868e5f) (w 0x7a2126ca5104ae 0x18dc77747b7850a 0x2dec1bc81410292 0xb4c556480d858a)) (q (w 0x21261d0880c9087 0x17f214ac29506f1 0x17e2274c5fb09d2 0x17e243bc4e509c2) (w 0x51c47cc5fd143a 0x269c3f148fb8852 0x204400d882f106a 0x1f8e2e685cb119a))) (q (q (w 0x29bc417c6510d9d 0x37d2487c6b51b56 0x1ad42b2856711f6 0x2456640898e91f7) (w 0x16dc305890f11f5 0xe45b58488923f 0x29442b28ea1007e 0x247c2e585cd0b92)) (q (w 0x12262db860b1496 0x91c3be86bf1919 0x1974491491f8fb2 0x33044f24923991a) (w 0x19744e049239246 0x247c3be8923137a 0x1aec07081270efb 0x23ec16281411c16)))) (q (q (q (w 0x16dc5da86b50ace 0x243c244804b14a2 0x71c7948d828913 0x23ea48fc5fb041a) (w 0x16dc48784890c12 0x23ee730899e8913 0x1df2487cc9313c9 0x35c2491c1b5024a)) (q (w 0x3a843f1803f16d6 0x17342e58a510aca 0x122449dc5b70b92 0x17e415186908913) (w 0x21a4044493f8bfa 0x2686528867f1712 0x25744f989051285 0xc1c2728108920b))) (q (q (w 0x4261078b2d1786 0x27044d8854b124d 0x49448a88c90e5e 0xe0c1d281b501c2) (w 0x10c0258601174a 0x37d40448109021a 0x23452885b71342 0x28ec49140e18912)) (q (w 0x38427285690282 0x42408680430096 0x16dc4d08df50112 0x2124244808d14a2) (w 0x122404485b70086 0x1b345d240e194a2 0x4ac3be484989d2 0x2124305804b0d76))))))) (q (q (q (q (q (q (w 0x2345ee81b51476 0xe846cd880c8efb 0x13841b485690efa 0x22422480e11b7a) (w 0x16dc24489a114a2 0x234754856481c3 0x12240708369811e 0x24f4157884481c3)) (q (w 0x255c4cc89ef1e42 0x267a216c42d0d7e 0x2d1c21689f7120a 0xe0c6b8844b098e) (w 0x2240848ba50086 0x118c52883691bea 0x19fc32c84e903da 0x384304876f09be))) (q (q (w 0x12242db808f011a 0x173452880888087 0x16dc24480430b96 0xb446f485228087) (w 0x17345fc40e18d6a 0x294407081098b96 0x2fe2021c5b70086 0x10a070c0130022)) (q (w 0x10a401f40438dea 0x15942b3814711f2 0x10e378804286d3 0xdce35a83730acd) (w 0x10a216c2a50d21 0x17ea021c93b06e6 0xdce47c857b1016 0x11264cf8c551285)))) (q (q (q (w 0x292a244c25106fd 0xbfc35e45698c12 0x1bc402142ff8bfe 0x95432686348087) (w 0x10e37980428c9b 0x182c35a8bb500c5 0x3c7c27384eb0bf2 0x1a4602185b7011e)) (q (w 0x23e23bec9a30701 0x203637985b11bd2 0x113224dc49b0ad5 0x158c0f9842f098e) (w 0x36420f9c5b71e46 0x20ec0f9837d0936 0x1bcc2d88de91b8a 0x3c8c4068f171d32))) (q (q (w 0x16c20f9c5b70086 0x10c0f986f316b2 0x117c52541f38d6a 0x16dc7918085127e) (w 0x1a440f985a30b26 0x21455085690086 0x7cc2c985a3028e 0x16dc79186910086)) (q (w 0x17e20f9c5b71c4e 0x7ca226c4e709d6 0x29944f241f38de2 0x214169877c8937) (w 0x210c04346918116 0x210a406ca5d053e 0x360c2ff80870536 0x10b42ff480d901a))))) (q (q (q (q (w 0xfba406c80d0af6 0x2240a4877d05fe 0x10c406808f09d6 0x17242e685cb0d66) (w 0x26c217fc5b703e6 0x27944fb89f31962 0x250a3ecc7d90e5e 0x267c4f989b116ee)) (q (w 0x336440b872f13ee 0xd6c3ec8c97121e 0xb9c0b3831101c6 0x2e435e83830176) (w 0x5242328521039e 0x139c01f8d830b62 0x10c37982ff0be6 0x17242e685cb0d66))) (q (q (w 0x1df2071c5b703e6 0xb0475842e787de 0x17ac2e4852901f2 0x16dc30481f30fc6) (w 0x1acc02182e7181e 0x1f8c0a485c90b9a 0x38c30481f30de6 0x15a42db42c18b6e)) (q (w 0x3ba173c0e30de6 0xb04173859f1d7e 0x18242f686f30fc6 0x16dc0f9804301c6) (w 0x1a42071c6f10dea 0x172407181470326 0x10c0f985cb0b9a 0xf7c67c40438b6e)))) (q (q (q (w 0xb0636f804281c7 0x247a0b2c1650369 0xb440088e5d0d12 0xd4c44442e78b9a) (w 0x25f4641897a85ff 0x17b63408ae68ad3 0x341a2f9c3510ffd 0x2442344cdcb0a76)) (q (w 0x2fc2397c97d0a76 0xb5600b801905aa 0x1df60da81630a21 0x1f662d285a70025) (w 0xdfa3f1cd1d0471 0xb145d6839d04ee 0x20360cd8400873b 0x1282421cc110ac9))) (q (q (w 0x159452888770b9a 0x211616882e28943 0x186c36e84c11c25 0x211435a85cd0bd2) (w 0x17a652881471d52 0xe7230dc6df1c89 0x169c3dc439d81a6 0x1e0c36e47b98b4a)) (q (w 0x21de61e8d369093 0x37fa464c6e30c35 0x17a23c1cecb0f06 0x16842b3856501c6) (w 0x21262d088488bd3 0x21242f78e5b142d 0x15942b38c5b0bd2 0x360a2f4c8c90b42)))))) (q (q (q (q (q (w 0x168407187050942 0xda40a382e68943 0x1a1c52881090ace 0x23242f485a10942) (w 0x316c58e824a8213 0x16842b381090aca 0x1c146e341099192 0x17242d080e30e66)) (q (w 0x23242d087830cfa 0x1b7c76e41098212 0x95c72e83788497 0x186a12bc2d10022) (w 0x426084824b0c3e 0x92e1b782490d9d 0x3c92084c6e30211 0x5142b642e78ca2))) (q (q (w 0x34c412b8086828b 0x204c55b84ab1b22 0xda62d385a50212 0xdbe2e585cd010d) (w 0x16841b487d919ad 0xda670285a70b4a 0x10ba250cbdb0d9d 0x246bc45e988be)) (q (w 0xdbc57d461b9e8a 0x207c6c882568e0b 0x10542d385a51a62 0x110436f836913e2) (w 0x143c6348109088a 0x1ae431f87f886d3 0x1b946c88a010d9e 0x39b41478431156e)))) (q (q (q (w 0xda42b281090a1e 0x1e0e3c888a88e67 0x2b743bc845501d9 0x27ac2eb865b0fe6) (w 0x7244b98a09076e 0x13841478379139a 0x364442284cb0f22 0x3a844138e6d0496)) (q (w 0x2adc0a084310882 0x1b94287856514a2 0x240c43e81090ace 0x256c4f889f50c82) (w 0x3b61b487330dbe 0x3d52125c24d1995 0x1e0c255424d87be 0xda436f8565141a))) (q (q (w 0x42428784450882 0xd543c340ed81da 0x143c0768ec6851f 0x30b448640ed8dc6) (w 0x28044ad43699e12 0xd7c11e44559412 0x217c23c8704847b 0x172433e82630f72)) (q (w 0xe223cc5a70b4a 0x8dc36b87e31dd2 0x16942d08e1d0efe 0x3b422084790b4e) (w 0x168428788a90212 0x332413144798dbe 0x19f45148c9106e6 0x11040768dff0b92))))) (q (q (q (q (w 0x52a131c109088a 0x331a0a5c07105ce 0x1114076814b1c3a 0x11e42b3850f0212) (w 0x34dc02288e08297 0x149c05d8a090fc6 0x2442b385111b1a 0x32fc36783830562)) (q (w 0x4ec04281890efe 0x159c372814b028e 0x11e4131844101da 0x35ac36f81090a1e) (w 0x3a1409dc0ed08f2 0x14420a5c6df0b42 0x52c09d8567015e 0x6dc09f877e8277))) (q (q (w 0x1b947a280091862 0x169c23c813f81a6 0x424287844501da 0x78c1b0414b8276) (w 0xb1c65f82f105da 0x28343bf802d01b6 0x1b7c3728f450012 0x3b40848441088a)) (q (w 0x4fa016c50f0276 0x52c01680151416 0x42428784450276 0x233a016c6e301da) (w 0xc3a076c8d319ce 0x4261f1820b059a 0x1b7209dc045047d 0x8246c2413f87c2)))) (q (q (q (w 0x98e02281248297 0x220a016c6e10059 0xb46d842e78c1a 0x12ae363897688f3) (w 0x11e22d0c02d13f5 0xabc73d44798dbe 0xffc13383648b4b 0xb45de4267870e)) (q (w 0xb141d0824a870f 0x169e18f8a048497 0x1c162f0844f0a45 0x2e1432d882914b2) (w 0x26ec4a6898f137a 0xa2c1c389b31372 0x92c07186e10dca 0x1c12399c02d08f2))) (q (q (w 0xf7c5fd865908f2 0x1ccc2a282468e0b 0xe1c5e5897c8e67 0x117442147838e66) (w 0xb42048eb90a4e 0x11e404787330f06 0x1e1e79e89ba8f07 0x18044fd84650811)) (q (w 0xb467c85c90542 0x1ee623c87830d0a 0x21e23eccb89010d 0x263c4b2831f1ac6) (w 0x15144c047f9805a 0x16845fd83b70ff2 0x1e0c37286850f46 0x25b240fc4790e66)))))))) (q (q (q (q (q (q (q (w 0xe144ff48499726 0x203c5c98897128a 0x1c6441087791576 0x1ae44118abd105a) (w 0x1c2c0758b2490bf 0x175c694825f0876 0x25844a482f91952 0xa2442f889f11be)) (q (w 0x1de44148b9b1576 0x208c55e88551042 0x1022385ca010d72 0x7bc46081c3008a) (w 0x2af43bc88490e16 0x280435c88231042 0x18fc0a786b51802 0xb42e88ee91ade))) (q (q (w 0x1e8c372808b011e 0xa7414c83b70122 0x1c2e23c868517f6 0x151429380f91239) (w 0x1fe438587d90a9a 0x1ee42d08bfb076e 0x1e0c37286850f46 0x1c2e40f84790e66)) (q (w 0x1fe4385854513c1 0x1e8c2d08bfb076e 0x1b843c186850dca 0x424043470b88f2) (w 0x2592084c08f1086 0x1c12399c98f10f2 0xe1c4f589cd14b2 0x1c1623c80e30e16)))) (q (q (q (w 0x20240728b4b0145 0x2dc456e85270706 0x21c227812d04ae 0x26bc5fe85230ace) (w 0x230c04586411c5a 0x196c0478a511206 0x27d44f5828b13e2 0x38c4b9802d137e)) (q (w 0x2824382878b1622 0x26744e686e113c6 0x92c4ad83870dca 0xb438589bf08f2) (w 0x95e2a389248497 0x92c165830f01fe 0x23c1ef86dd143a 0xb44df89e30116))) (q (q (w 0x1c2c23c8387139a 0xa2e38584810497 0xbc2328543135d 0x1a145fd82a1137e) (w 0xa2c30f8481805a 0x11e44f18387139a 0x22c4356461f8e16 0x95a32dc9eb12e6)) (q (w 0x123c32d8941008a 0x113c2b28b6b104a 0x1204048802d137e 0x92c4ce89890516) (w 0x1c2c4f18387139a 0x148c30f84790dc2 0xe1c38589cd08f2 0x42421485228123))))) (q (q (q (q (w 0x1a1450e80ef0aca 0x23c04887a307c6 0x11e41c389cd0116 0x1b7c372870b0496) (w 0x173410184e88123 0x42629988aa81df 0xbda125c79d0eb9 0x327a0fcc1f9077a)) (q (w 0x98209fc68f027e 0x5545d5425784ee 0x1abc52880848517 0x327c32383e1028e) (w 0x71c10943879452 0xef63318d12838f 0x2772070c00f01c1 0xb420441ef83de))) (q (q (w 0x18b40a28bf88903 0x11f20a2ceb51802 0x1684070802d16c2 0x1202070c4790122) (w 0x38607085a1172a 0x159a240c31f0e35 0x13a62358c9f028e 0x4fc7168461135d)) (q (w 0xb44df84e913d6 0x148c4fa838713e2 0x168404884790dc2 0x300a09fc0e113c6) (w 0x4fc20a43879baa 0x2fea20ac0e113e2 0x38fa274cc9f179a 0x2d8422e8925028a)))) (q (q (q (w 0x26fc2748543135e 0x26741dc8c9f005a 0x13a64b989890dca 0x5144ce862712b5) (w 0x129c4928bfb0dca 0x29e46d680fd031e 0xb44df897309d2 0x26fa0a2cc9f1312)) (q (w 0x5144f1802d116a 0x278c2d0809108f2 0xb620a813f01c2 0x105401684a51b59) (w 0x21e2016c6df0b42 0xb2048c5e114fe 0xcd4489402d8dc6 0x13b45dc40e1925e))) (q (q (w 0x5160098784827f 0x1c0a18ec31d1249 0x2afc4164415805a 0x27c457088791046) (w 0x227463f865d0782 0x2a0c6ac44799cae 0x27c44cc84e990f2 0x395c44e84790d7e)) (q (w 0x15d4016850f0862 0x11e472989f688f3 0xb47034479805a 0x163472486bf0b43) (w 0xb47108479082a 0x11e6299898e882b 0x25ac30fc54512c9 0x18b65308a628c4f)))))) (q (q (q (q (q (w 0x3a2c1918a0d124d 0xb44ba89f30c5a 0x248477b89568c5b 0xc8c18c8e6f0d7e) (w 0x39bc5588e1e8c8f 0xb435c88231576 0x227420a862d0c8e 0x1afc4fb462d8c5a)) (q (w 0x18b631689ef005a 0x1e1a323c8f51279 0x168631685a10d7e 0x38842d086fb0829) (w 0x5bc17c4415805a 0x35344c145a182e2 0x357a316c6690d86 0x18b44a189ed1122))) (q (q (w 0x2de434288b88c5b 0x16a42d580b50076 0x1c205ac5230a52 0xbb45fb80db050a) (w 0x14ec493465b858a 0x11c400b810c8d1f 0x78c100824088e3 0x11c2356c03b021a)) (q (w 0x11c610c808f0116 0x130c1d38df900e1 0x2f8c246848b0356 0x1062382c355008a) (w 0x22c15a82430af6 0xc1410c470b811e 0x1c2e38582430832 0x1d7610382b50485)))) (q (q (q (w 0x1e0e1d38a2700e1 0x354246848b0986 0x69c0428be308be 0x1145cb80f5031e) (w 0x43207ac60d06aa 0x137c3d48acb158a 0x1c1424680d90196 0x1d7407a8b7908c6)) (q (w 0x3d61aa80450c1a 0xe9c03882b90e15 0x2c3a26fce73087e 0x2bd400886ad08c2) (w 0xf1a385c01903c6 0x2de408683c7856a 0x137c245845b08ba 0x35408c870b1ce6))) (q (q (w 0xd5402280d90196 0x14845fc44df81ea 0x81423880f908ba 0xad4561824303c6) (w 0x1c1407a8355008a 0xa5c0f28a3688e3 0x1ab4247801501ee 0x2de4230845b09b6)) (q (w 0x6bc0d58aa708e2 0x11426f8be30e0a 0x1b3a238c0f506aa 0x7941748071098a) (w 0x1140468b8d052e 0x35407e80f501f6 0xd5423881a717c6 0x137c00c8b3289bf))))) (q (q (q (q (w 0x23407e81a711ca 0x11c607a804508e2 0x78c16383ab1c35 0x184c20b89fa89bf) (w 0x3540c787830322 0x11c41aa81a717c6 0x1ab60168052831f 0x3274382c1af13f5)) (q (w 0x184c1aa8045031e 0x2f8a0c7ca0d08e2 0x11c430983550e0a 0x116c1e84705941a) (w 0x1c420c843f1bb2 0x109473981e50466 0x35408c83ab09be 0x63c07b8a0d0e0a))) (q (q (w 0x63e022835508e2 0xd5406a81ab17c5 0x295c21f80708467 0x23c26e8219090e) (w 0x86437d85ae8433 0x1b9407e80ff008a 0x3e426f803b08ba 0x1ab40c78a0d0466)) (q (w 0x148c07a84710c26 0x8cc26f803b08ba 0xee0c78a0d01f2 0x184427b8e230d9d) (w 0x3d621f848b090e 0x79415c8c051585 0x2be429580f500e2 0x8cc26f80e70756)))) (q (q (q (w 0xec09380cb01b2 0x39aa0c7c04506aa 0x8ec151829b0c7a 0x2d3c507842b0852) (w 0x116c00982b50dca 0x137c073828f034e 0x49c06580d90466 0xf4602283550076)) (q (w 0x10ac1e882e50d69 0x36411984df01ce 0x1141aa81270196 0xec147840f0076) (w 0x14c0f2829685cb 0xb9401680291aca 0x117c22d801311b2 0xa3c0d38af9031e))) (q (q (w 0x36411984df01ce 0xd5401d81270196 0xb42d84029808a 0x117422d80538b5a) (w 0x1ab437285ae831f 0x383430686130432 0x1c40f282b91586 0x39c014818f01ea)) (q (w 0x8cc57c83ab09be 0xd5409380cb01b2 0xec14781a7008a 0xee06580e68053) (w 0x145a073c6b3085d 0x63e00480f5888a 0x170a10cca1913a1 0x1a84310826b043a))))))) (q (q (q (q (q (q (w 0x107422c421d8bb2 0x88408982dc8467 0x1de43b8878f05f6 0x2112089c7f30ffa) (w 0x3934493426b85a6 0x267c1c28cc30892 0xb9605d8510851f 0x1eb43c4835585b6)) (q (w 0x27dc1c2828f07a3 0x2794188899f1916 0x1bcc35e86f50de2 0x36cc4ae8c891316) (w 0x31a20ec4410d6a 0xb7439f80a70716 0x1e3c38e82fb05b2 0x31643fe801f0f26))) (q (q (w 0x7d42ed84d30226 0x250c4f681db062a 0x142420e86130c12 0x25d44c5843108e6) (w 0x1ad46d9895d1912 0x190c3d0401f8882 0x29b405685108227 0x2b64288438b952a)) (q (w 0x64456b8522883b 0x149a212c41d011a 0x32e4288442f99e6 0x7a4181823a887f) (w 0x111c67b82bf0032 0x12406e806d00d6 0x16bc04785110206 0x1bcc37a86df0de2)))) (q (q (q (w 0x10bc21281050d76 0x184c62d843f0c16 0x112606e85108607 0xc0c2918cc900da) (w 0x182c21784250206 0x2d1c1f643038c26 0xfc263808f11da 0xfb6664842315ae)) (q (w 0x16bc476808f17b1 0x110c11b8b4716fe 0x1c2238c2c3098e 0x11c400484d39db6) (w 0xb0c379851101b6 0x40c08283ed0a46 0x184c35d860b085e 0x109418186df0dea))) (q (q (w 0x143c3058613085e 0xfb6620898a8607 0x11c616a8ee70821 0x12221f6cc3907d9) (w 0x1b044ea448985a2 0x332428744df8d7e 0x11dc2f045ad80de 0x205c3fb8b530bae)) (q (w 0x27cc44886410d3e 0x31cc238447789e6 0x1dfc61385af09c6 0x1ac3bf8f4b00d6) (w 0x26c423b89ec88e3 0x266223bc9f713ca 0x19046288f2118ca 0xf0463245b196aa))))) (q (q (q (q (w 0x252c4c689630b87 0x16c62d88b268e0b 0x266c4ac8c6512e1 0x170c4b5470b9aee) (w 0x1c2c2d88953132a 0x21043ca8b9b0e0a 0x11dc334836d107e 0x3e407e857508e2)) (q (w 0x16b4294852301ca 0xdb636f86f30dea 0x3492238c0b70941 0x27cc27988910c82) (w 0x27dc4f289b113da 0x8dc208847109be 0x33403884c70886 0x143c288843101ae))) (q (q (w 0x1bcc37a86df06da 0x3fc217850e86db 0xc0c506836d08e3 0xc0e37886130c16) (w 0xdb62878425085d 0x112220ec1910839 0x2f72212c41d0106 0x70c36786b50ba2)) (q (w 0x39cc56c808b057e 0x1ac2888083146a 0x1074291847b084a 0xdb422086f50de2) (w 0x40454386bd068a 0x73c1f741c38606 0x10965ac8d9116be 0x10be4c38acf1305)))) (q (q (q (w 0x20fc5a984498d86 0x31ec14744778cce 0x25744c58c8b070a 0x11dc4fb899f13ca) (w 0x2ec6578c69084a 0x1b7c288843f0b46 0xdb422286f30dea 0x1c4c3d644258aea)) (q (w 0x7c1c2828f19fe 0x27944ae898b1916 0x149c0c689f7133e 0xdb4294844f08ee) (w 0xdea00fc5270aea 0x7c135cd9104d6 0xfac22284410dea 0x113c21285af031a))) (q (q (w 0x118436f85270de6 0x39aa00fc36d0a52 0xfac0c6801f04d6 0x113c23084250b5e) (w 0x11140e185290a4e 0xc4437986f10882 0x1af41a2836d0dbe 0x143c1818101150e)) (q (w 0x37400a81e8803f 0x2fb20e1c06d00de 0x89c0e1844719ee 0x14a420e85228387) (w 0x8fc2fa86b483d3 0x2c42d7808b057e 0x1b403780dd0106 0x7a4211846b088e)))))) (q (q (q (q (q (w 0x144462d843f0386 0x2a1c37a86f10a1e 0x1bcc00f838b0092 0x40436f86bd068a) (w 0x1544493401f8606 0x25a41e089928107 0x40645e89c281bb 0x39a20e1c6c312bd)) (q (w 0x356a113cc8b1b1e 0xa3e1bf83790316 0x246a15fc6c312fd 0xdb649383038d82) (w 0x25a21c5cd8716f1 0x37b220ec975005a 0x1a2c1bf81cf0c52 0xe7e359839f175a))) (q (q (w 0x592212cd610bf9 0xb0c5ba8c53030a 0x64447c416586a6 0x201411d443f8a42) (w 0x352c04844779072 0xbe436a80e50aea 0x9546b7447b8782 0x181424644a180d6)) (q (w 0xe477688ad09fe 0x44009800f007e 0x13fc29488ac89e7 0xfc01c8b79091a) (w 0x327c0088013001e 0x2fe45838da68b5b 0x38a42a78d071dda 0x16b40098011001e)))) (q (q (q (w 0x1b046d345ad993e 0x3c2e1cbf90b63 0x12da2fac0110026 0x17d477686111c66) (w 0x10c44788a0d194a 0x15042e18dca8beb 0x4c00785f50fb6 0x121a2fac8f10022)) (q (w 0x170c776460b89fe 0xfc01c85f50c16 0x23c40088013001e 0x4400786ad051a) (w 0xa362d68c9f0026 0x2de4146852909e5 0x44009800f007e 0x16c4478428d993e))) (q (q (w 0x341c6e5852517f2 0xa3441a85450a66 0x4c007803f16f2 0x34b2146cc9f0022) (w 0xcd43ed81290a52 0x3c01f803916f2 0x13ce18880110026 0x22b42a08af90fb5)) (q (w 0x3c01c8b791b96 0x14a4292c0130022 0xfc5bc84f30f92 0x13ce0088013001e) (w 0x49c6e580d91d35 0xccc65287db0a52 0xc44279884b0652 0x3c01f803916f2))))) (q (q (q (q (w 0x195a279c0110026 0x8ec222877f050a 0xabc3e4850f0d9e 0x100420183830552) (w 0xedc35c882d0e32 0x4a41868197035a 0x6c01c8b7908a2 0x22b477684f3051a)) (q (w 0x4c0078533106a 0x372c2a087db0022 0x23346da4451993e 0x4c00d8b8b0c2e) (w 0x16b625b8011001e 0x76c2d68a670915 0x329435c88231576 0x11441a1833b096e))) (q (q (w 0x13cc146803f0072 0x3c29988351dda 0x15043ed80110026 0xa364258c9f1b96) (w 0xfbc3bf881906f1 0x1f1c17186e30d9e 0x35c69b8383070a 0x22b427985110176)) (q (w 0x4c0078533106a 0x372c2a087db0022 0xa36146884b193e 0x12dc0928abd1959) (w 0x1ae429281af1046 0x1f6c5068ca5051a 0x22b42998541106a 0x4c01c8b791b96)))) (q (q (q (w 0x327c2798011001e 0x4400780130822 0x114627d8bde851b 0x1042279c6c11bbd) (w 0x1496009800f0022 0x38a22d6c60f1a3d 0xe401f8531161e 0x3c41a85251b96)) (q (w 0x2d422d8c0110026 0x1dac2e1cabb157a 0x21d40ed81f5043e 0x12dc15785b10c12) (w 0xd6c4258aa5194a 0xc441ac834706a6 0x16b400d85350fb6 0x14bc68385311c52))) (q (q (w 0xa3441a85251b96 0x3c0098039007e 0x13cc478401b8022 0x2ad417f85b70dd2) (w 0x341c71487db0036 0x372c29785310a6a 0x3c01c88350a4a 0x6e14680110026)) (q (w 0xf043ca87ad0805 0x6d43748ddf1aa2 0x4a4093819702c6 0x44007803916f2) (w 0x58e1f9828d0026 0x2de437485290d11 0x44009800f007e 0x3c546ef4359851a))))))))) (q (q (q (q (q (q (q (q (w 0x7d40b187db06b2 0x184c25b831b055e 0xa3444488750d7a 0x20c41718b7e82c7) (w 0x44007801b02c6 0x1bd4425401b8026 0x8e200dc28d0036 0xe400d86bb0de6)) (q (w 0x44009800f007e 0xa3200dc695051a 0x372c29b8d070de6 0x4c008800f0822) (w 0xa32007c01b1c52 0x3e00781450de2 0x4627f86110919 0x4e16086c11325))) (q (q (w 0x288c00dcc330471 0x398201cc4650c12 0x267c28880db0efe 0x4c5a386f50dbe) (w 0x4e37a86df133e 0x26d201fcd9317fd 0x24a0a2c6c11a76 0x2954423881117e2)) (q (w 0xe8401f40939b36 0x24c31b403f858a 0xbb406a80cb007e 0xd4c1758bc10582) (w 0x1b7c37982c50742 0x5346f340938de2 0x1ad442e85cf01fa 0x16bc5fc4163858a)))) (q (q (q (w 0xb040b18089010a 0xbb406580d51782 0x3a0b1c2c506a6 0x2160448087010a) (w 0x1bcc0b181450125 0xbac0e082770dbe 0x2f0416080cb007e 0xe841a982ed01aa)) (q (w 0x1bcc0498d09058a 0x250c24889ec810f 0x15d4282897513ee 0x1f8c11c8527089e) (w 0x1ad467b808f06de 0x51c468850f07de 0x4c023833d0d76 0x196c5ff837f007e))) (q (q (w 0x1ac328827b0be6 0x21c16283a100de 0x1bc436f86f50de6 0x1a2a009cb470c7e) (w 0x2262878511098e 0x143a049cec30efd 0x1bc40498657098e 0x12a2009c013168e)) (q (w 0x2f741f7863d011e 0x640e2818b00da 0x2ffc1bf828f007e 0xe84142863703ce) (w 0x197c4eb403f858a 0x1ad2049c6d50d82 0x3bbc036806b073e 0xe841a8833d007e))))) (q (q (q (q (w 0x1bc436f86f5058a 0xfe00982c1168e 0x270a0a2c53b0605 0x29241bf416384e6) (w 0xbb406f815f17ba 0xe845a38013007e 0x4e3788087058a 0xfe0a286c113a1)) (q (w 0x283c05785910dfd 0x4c00a82c50742 0x3cdc1ba8c68815f 0x1bd40218a511a62) (w 0x4c00b80150dbe 0xfc34789e48087 0x1bcc36f8043010e 0xfe02186df02c6))) (q (q (w 0xdfc04780b31a7d 0xfac746863707de 0xe840698b69003e 0x1b7c37a86f3058a) (w 0x10e05780130086 0x1bfc06fc06f0c35 0x4c00a82c50742 0x58e13d8b46828b)) (q (w 0x58c6f385c916dd 0x10c0a2815f06fe 0x5437980870742 0xfc16280130d6a) (w 0xdfc0b18de6807f 0x2a1a0b1c2c50742 0x29c413782eb0456 0x58c16285df067a)))) (q (q (q (w 0x514056801502be 0xe840438013007e 0xfbc3cf852682c7 0x2b40e78e1702c6) (w 0xb141d0814502be 0x1b7c37a86f3010e 0xfba043c0af0026 0x111c0a187e3011e)) (q (w 0x1aec0378513073a 0xbb437f833d17ae 0x2bc04380d30086 0x5400b803f0bbe) (w 0x1bd436f86f10026 0x4e1d082c50de6 0xfe4c98887126d 0x225a021c3e5001d))) (q (q (w 0x21e019803505f6 0x2be2d585a9001d 0x3fc5a281871699 0x18f20a2c04518ae) (w 0x52c007416391aa 0x264a0a5c3e307ca 0x1b0c364899f005a 0xb640ab8c44838b)) (q (w 0xe0ea8003001a 0x42006c1bf0425 0xcec6294011808a 0x3b8c707856a8457) (w 0x143c28886b518b6 0x8f609d823c84e7 0x3a13bc5c919e9 0x8fa171c6790cee)))))) (q (q (q (q (q (w 0x12f4319423f9072 0x19bc2e4864b0d62 0xcf62a789b08607 0x39bc58c435193ca) (w 0x134a1a9c8231576 0xd661a48c2b074e 0x2f1a1b7cf63139d 0xec57b43758326)) (q (w 0xee35985cb0b9a 0x37a430083750af5 0xe7e1e7800e873b 0xde21f2c681001d) (w 0x1b244bd43eb879e 0x26fc2a589ae8823 0x1194248cde3124a 0x58c01744b790ca))) (q (q (w 0x23e20b1c5c90cfa 0x8a46fe444d889a 0x2c3c2ff8047045e 0x12f630282e3089a) (w 0x3a0c1a98e591d29 0x2427d8beb0862 0x10b42d7829f0702 0x36fc2758db9001e)) (q (w 0xbc47878311045e 0x2cc08182c916ce 0x11342e480ad097a 0x14a40c88b0f008e) (w 0x12dc43284910a46 0xe047354353802e 0x36e4007842d053e 0xd4c1148dbf09d6)))) (q (q (q (w 0x113458785c9008e 0x2b425e80b30592 0x148c2948191002e 0x8a625b88650922) (w 0xd842038a251cd5 0x14a435a834d0b92 0x13742e08502869b 0x79c037844b090e)) (q (w 0x12f4164801505e2 0x148c0c88017015a 0x3c7a056c529008e 0x2b21a9c00f0426) (w 0x2cc1648015069a 0x12dc2948103002e 0x1244114860d10ca 0x2ce23e8ed0815b))) (q (q (w 0x8a61b6854d1c31 0x27e43618bff1311 0x1814340842d0452 0x41c226883b196a) (w 0x165c056800f1b82 0x148c0c8858d0b2a 0x124443284b70a52 0x14fc4d740ad8166)) (q (w 0x41e48c89cd124a 0x8a6294843f0a45 0x172c23485230b2a 0x365434082a6869b) (w 0x1212106c00f041a 0x3d621b0c45f0882 0x2f4c4c5436d84ba 0x27b44cf89751286))))) (q (q (q (q (w 0x32bc1cc837a880f 0x10b62878511088a 0x2692068c0d10109 0x1afc4ea443f94aa) (w 0x12de34280ae88fb 0xf7e1f083df001d 0x211a25ec5431349 0x62c1f744d386b6)) (q (w 0x25420c5c37f06f2 0x34f41bd44dd990a 0x34a4322821c89e7 0x1bcc7268c9a843b) (w 0x279429d89ce8a07 0x1bcc1ad8505924e 0x1af428189c1003e 0x273c24d85038c26))) (q (q (w 0x14961ec8d6c8937 0x3a29fccaf06f5 0x130425445918326 0xd9a2d6c6350c7a) (w 0x139431d43678cfe 0xb141bf45b18c6a 0x11d42198a428bbf 0x19847a4869e8be7)) (q (w 0x6140c1830e8beb 0x181622e8a128307 0x3a305c3251515 0x37aa309c6710ce6) (w 0x644007461b8686 0xb4e16980848c53 0x166e2cd859d001d 0x167606a833b05d9)))) (q (q (q (w 0xb2616382c90109 0x17e200dc01b0a45 0x3d0c4a14425884a 0xaf22fcc3d70796) (w 0xde214ac2cb052a 0xb2c20c829504ea 0xaf637d8c3c852b 0xa545a780f70611)) (q (w 0x16f4496839b107a 0x24b207bc5f90dca 0x24dc07b82cb0d92 0x2f2411a880281ef) (w 0x1afc49e42358efe 0x8d40168943052b 0xe6c41e81410292 0x3dc01685bd125a))) (q (q (w 0x30f461d83110bf2 0xaf4494832d1216 0x21c207bcc3d0df2 0xb0c04f80ff153e) (w 0x236c44d807c846b 0x288c2758228857b 0x1212114c60908ca 0x2f3c4c2444b8896)) (q (w 0x348c4ed45f99b3e 0xb42fc464589be 0x2e605c80848bf3 0x192e4c983bb12fd) (w 0x25a22fcc5f91cd5 0x29ca32dc95f0d92 0x1a1400746718406 0xf046d446738d06))))))) (q (q (q (q (q (q (w 0x19e636f86448cef 0xc9432081db1a85 0x33ac35f894313ee 0x176c1928c628d07) (w 0x33ac341893d03b6 0x2e8c6d2810c8d07 0x1afc4e485371356 0x6d4341801f0936)) (q (w 0x5040a48147195e 0x14442188e030176 0x91c16086f10a1e 0x1bd447d80130de6) (w 0x43633c802d1cd6 0x59c14182e90769 0xa0e2348bd4848f 0x19e60368bdd1e89))) (q (q (w 0x1a0e2e585cd0109 0x2572114c2291589 0xdca344c9490782 0x14845e1468f8326) (w 0xb3c1ce45219bd2 0x64c21c880b059a 0xe76509846b18ae 0x10e2290c68d0a41)) (q (w 0x14840c9839d0d66 0xd1c62b8a1308d6 0x17ac07c8528873b 0x3e46e044398d06) (w 0x1824536822901f3 0x17ae533850e8a43 0x43428880d7092d 0x6d2358c3830d07)))) (q (q (q (w 0x4a40938b7d01ae 0xecc55146ff8612 0x1c1618a8c5c8767 0x125a385c0d91c95) (w 0x59472047138706 0x3fc1a3804b0c62 0x18c606c833682cb 0x1acc18581cb185d)) (q (w 0x172443681628e3b 0x3c33f876e82c7 0xb4e16882d28e7f 0x1a3634688ed0109) (w 0x1cfa11cc67f0471 0x197c5ab45ed8bda 0x1d7612d82a68e7f 0x25123b7cc350a45))) (q (q (w 0x11450a46898d12 0x5600a814c8f07 0x21200bc0170299 0xb3c04240a5814a) (w 0x2c60588084829b 0x2120a4c1490109 0x33404240cb8196 0x3260648084819b)) (q (w 0x212081c1030109 0x4dc04241438286 0x4f609e8084826f 0x532042c0d30109) (w 0x53650880d3859a 0x1492115c2c30455 0xb46be42cf8596 0x7ce01681f28a4b))))) (q (q (q (q (w 0x1a422cec2c30b39 0xb3441946918286 0x58e33e81628f0b 0x3b922fbc2f50bed) (w 0xb5c43b478b81a6 0x19de18986768f3b 0x59205ac02d0169 0x1a543164165873a)) (q (w 0x87602d821c8c5b 0x136e28084db17d1 0x39ca3d0c1911bad 0x214a3d1c5cb0b9a) (w 0x44c5dc47a99402 0x2c4c0aa828b0e5a 0x7542f9428b855e 0xb722f9c5d90bae))) (q (q (w 0xd0c0a247b98182 0x166407e8ab8828b 0x1f2661c898a8f8f 0x148a137c26f0219) (w 0x1824232801b0b82 0x1706553804716b6 0x22823ecc5531221 0x1f6e04f8c57040a)) (q (w 0xc3a3f1c6c11315 0x25da3fcc209029a 0x302a401c31f0df6 0x25ec51c843b01d6) (w 0x9c421886211e56 0x1c642eb892b1aa2 0x20b455d8b9b0ef2 0x1c4441188291042)))) (q (q (q (w 0x18fc3bf814f0d72 0x172432c86650972 0x25dc11386671ab2 0x226c37b86fb130e) (w 0x200c17a885b11b6 0x260461c86d11cd6 0x188447a81fc8973 0x1de438c8d5115fe)) (q (w 0x208c410882d1576 0x7f632f83c10d72 0x3ac0b78ced0be5 0x1d843b282bd15fe) (w 0x216c46d889b03fa 0x20b438c86650782 0x1ae44118abb1a52 0xbd44c383c90f52))) (q (q (w 0x12e44a389811006 0x1bdc1e086d507e6 0x38ec381416f9302 0x244424f80d70efe) (w 0x1adc2a98b490a22 0x1b0c3688e6b0b6a 0x2aec68741fd9872 0x244419986b91046)) (q (w 0x25dc31f877f1c3a 0x3d144a342bd8df6 0x3b8c69b849f0793 0xca41e444b98176) (w 0x144477184b9093e 0x1b3c1c186fb12ee 0x30e40fe8981057a 0x7f636186d11cd6)))))) (q (q (q (q (q (w 0x1b0c61c858d1db1 0xf2632f847a857b 0x288c677898312be 0x3cec299891112fa) (w 0x2a043bc82bd0a9a 0x261c19486b91042 0x25ec37d86f712ee 0x3d144a386f31312)) (q (w 0x3aea15ec6c31872 0x10ec605447b8652 0x9c44bd817b099e 0x89c0fe816f1256) (w 0x257c46d889b1316 0x2a044148b9b0e22 0x20b438c88210ef2 0x1ae44118abb0bae))) (q (q (w 0x200c371898712ee 0x16d44af86f31312 0x1dfc0a786490c7e 0x25f4677891082df) (w 0x7f44bd85330a9a 0x1b8c4c58c390c92 0x1bcc4c4416f82de 0xaf20b7c6fb02de)) (q (w 0x3b82138c2d717b6 0x251c7a2849f1d4e 0x1bdc0fe86cf04e2 0x5bc37d86f31312) (w 0x1b8c4c5416f9872 0x17e20b7c5f902de 0x28342db42718b92 0x9140228c5a857b)))) (q (q (q (w 0x91c1da823704fe 0x143c2888b490efe 0x38741ad810d0d06 0x16dc15e86f5048f) (w 0x12e60b7898084ff 0x133e2db86df0f91 0x6c413f801f0e5d 0x1bcc4c086f51306)) (q (w 0x1eb442741b1899e 0x125c01389110706 0xabc4a38b8f019a 0x24b4137844101a2) (w 0x25e46d2850f0a22 0x216c46d889b0a6e 0x260437a89770a12 0x133c0868cbf0de6))) (q (q (w 0x9e4c1865f0362 0x1fcc2278a6b085d 0x2e3c25385db0f16 0x143c1378b490862) (w 0x6c4013897d003e 0x197c3f1897f021a 0x262c2678983130e 0x147a013c6df0de2)) (q (w 0x119438441b181ca 0x8a6304822884ff 0x1d5a217c87f061d 0x133e01388890de6) (w 0x14ec4be80390ead 0x24444c080270d2a 0xe437889868073 0x28340b784cf17ae))))) (q (q (q (q (w 0x2e3c3588676899f 0x261c15784cf128e 0x9c269892d0de2 0x262a267c97712be) (w 0x133e37a84cf0dbe 0x25f437985371301 0xd1c1ce888912f2 0xe2267c027099e)) (q (w 0x11c37889870de6 0x14ec4c04039899e 0x244400f897d0de6 0x39d401cc039099e) (w 0x29144bd44cf8de6 0x1bcc01cc9810072 0x133c01385210ccb 0x8bc1388a72899f))) (q (q (w 0x1994232801b008e 0x133c37880270de6 0x14ec25c401b8d7a 0x133c488801b12fa) (w 0x5bc30480388037 0x8e200dc0270036 0xe742328ccf008e 0x183435640278c12)) (q (w 0x3a4c0c480168073 0x5c0c48014802f 0xf4c1ea800e802f 0x3f407c844c808f) (w 0x3a07cc5290a46 0x18020c4c5950b32 0x2cb408183050b96 0x11742208cfa845f)))) (q (q (q (w 0x9c606681268473 0x2422182c33b1a4d 0x16543c843d38b32 0x2bc3c88b1487ab) (w 0x7fc0bc8c5e889b 0xadc04580451522 0x12e62e5810283ff 0x6a267c5c91769)) (q (w 0x198c68b46658d86 0x1ac62e48ebc8ccf 0x3baa384c7850fb5 0x2512397c4d5013a) (w 0x2524494895506d6 0x8a413981f286d7 0x1b0436189510036 0x4341b581f38b92))) (q (q (w 0x1b9c11b84dc84e7 0x143c35e86190d52 0x1b7c4ae423786ba 0x1af430789591e2a) (w 0xd744a4823706d7 0x8de494894512aa 0x24a226ec53b12a5 0xd744a2894906d6)) (q (w 0x152c4a5436b92aa 0x8dc4a6890d06d6 0xdae37484dc846f 0x1b044a882c10cc9) (w 0xb06284836b12ba 0x1b044a8888d1811 0x25341b5888912ba 0x254a160c90d0582)))))))) (q (q (q (q (q (q (w 0x22244a586e90aa2 0xd74301436b921a 0x13740f98c9689bb 0x253c1b5895d04e6) (w 0x7ce1ae82370582 0x254c13f85551295 0x7cc4ad890d0aa6 0x252211bc951129e)) (q (w 0x2434016895d0c4a 0x20b40ec4273928a 0x254411b82730f36 0x7cc4ad89491252) (w 0x1b8c3ef4237990a 0x7cc4ad823704e7 0x7cc139895a846f 0x9cc3448ca884e7))) (q (q (w 0x7cc4ad823712aa 0x3a0f9c9451252 0xf4c62b88d90b2a 0x183457e423781fe) (w 0xb060a38a5284e7 0x159c2b584e3001d 0x18f2160c2c1039e 0x3c745778ddd09c6)) (q (w 0x314c617871d04ba 0x304a1aec2cb01fe 0xdae4148a590892 0x36a2224c89113d9) (w 0x19744ea44dd870a 0xf64007454b93ae 0x12a2301c37907b6 0x183e31a863b09ca)))) (q (q (q (w 0xa3a32ecc430035 0x20c4f2428f8c06 0x3992041c9b10de6 0x35c3bf46658de6) (w 0x1df41a9812b18ea 0x14a421281910d76 0x3af405b84690a46 0x13721a9c5c90dea)) (q (w 0x76c1a9801b044e 0x25744ba83150de6 0x27dc157810d141a 0x250c37a899f0de2) (w 0x76c3828c8e89bb 0x13744f681f5062a 0x1bd44fb899f055e 0x28344ae89430de2))) (q (q (w 0x12c04186651382 0xe7423844dd92ea 0x20c33289c109ba 0x1bcc4f289b10fba) (w 0x35c3bf86a68107 0x1972238c5110a1e 0x27da26ec2bd0026 0x1e543d686f119be)) (q (w 0x249c0098407044e 0x27944a1826f09ba 0x9be37a899f0de6 0x1bcc04182ff0a09) (w 0x1bc42e0440784de 0x20c137840705fe 0x101e3798e2484df 0x63444386af0035))))) (q (q (q (q (w 0x1dac2958abd0d1e 0x7b450e8d4501fa 0x17f4212867f1d62 0x101c2328027158a) (w 0x20c30481db0de6 0x250c37a899f064a 0x17244fb826f12ba 0xbf45724027821a)) (q (w 0x117c21242fd9b6a 0x16f400d80b705a6 0x9c44486b505fa 0x9bc379810d0b92) (w 0x1ad2013c0830c12 0x1bc401342fd85a6 0xc9437a899e804f 0x1096285860a880f))) (q (q (w 0x3c640fa821f0ed6 0xabc4ae81db12ea 0xd7471244dd9286 0x1bd44cf84dd068e) (w 0x101c6218eb3191a 0x20c37889f7021a 0x27b44a1826f12ba 0x16dc37989e51382)) (q (w 0x3442884407804e 0xb2c5f88497197e 0xb842228a4e89bb 0x25d426e83831b22) (w 0x351444381f50036 0xc940ed87710f1e 0x1bd44cf810d13ee 0x9c4f684070106)))) (q (q (q (w 0x9e4a1826f12ba 0x76c01387fd0bd5 0x101c4a1826f12ba 0x350416040278de2) (w 0x183a041c1490ad6 0xc22137c0190ba2 0xe42160cf131d92 0x1c943d2871f0b4a)) (q (w 0x76c1958bbb0e52 0xe463cf819485c3 0xb0c04f821518a5 0x2704281846e842b) (w 0x9a203c9e5004e 0x9a203c407003e 0x9e37984070936 0x3252203cab700e1))) (q (q (w 0xb241ac446f8b92 0x3c25186328937 0x17c410782110196 0x375c18544a38b92) (w 0x232a26ec5c90c02 0x14cc281c8e701b2 0x1e8429445058a82 0x142e23486010a46)) (q (w 0x1f54164850511d6 0x7b410d80ed0b92 0x169604c80950446 0x144a285c5c90a15) (w 0x238c47385c18882 0x142c475853d0a66 0x2aac6ab450b8592 0x142c3ea45eb8d72)))))) (q (q (q (q (w 0x3b411181ed0b4a 0x2a6410d8099012a 0x236a285c6b91052 0xe7446f8353110e) (w 0x239c46588eb0dea 0x23cc2a185510a6e 0x1dac55e86f30436 0x12c47188d301da)) (q (w 0x86c28589030c12 0x239c50688ca86a7 0x23cc2a185510b4b 0x2ca446b45f18de6) (w 0x238c2f883528c1f 0xd4e28589030c12 0x17c6475852f11cd 0xc9432ec6f511bd))) (q (q (w 0x1972332c353064b 0xe742f8465d8636 0x237c19788cb141a 0x197446b88f30dea) (w 0x17c61a9866511a6 0x128c26e85ef1add 0xbac3bf8a9f0c6e 0xeac19b83a90586)) (q (w 0x237c46588d711a6 0xcc419a83210656 0xd4c18885c90436 0x240c37985f086a7) (w 0x1c54673435386a6 0x1376481832b0947 0x2a6411181ed04ed 0x26404a86b91052)))) (q (q (q (w 0x1be446f833106a6 0x88a2f7c6f11206 0x234a030cce900c2 0xc8419588d70566) (w 0x1a92159c5c90a16 0x205c285cd571976 0x3b454c876d0f5e 0x23fc10d80990136)) (q (w 0x240c37a88df0bde 0xee430745f18566 0x1c64148840303a6 0x1a9440b881d0eda) (w 0x25c04d86cf0c7e 0x183e00988db0132 0x1ebc3b68b9b00c1 0x172404c80950f5a))) (q (w 0xe0c307406186a6 0x23fc2f880611aae 0x240c37a88df0bde 0xacc4818ae30566) (w 0x29dc148406186a6 0xd4e19582b38d72 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,51176981748309780735517639422895063044),(3,14647012050793696116740),(4,13691756725),(5,7121298996997744017558),(6,819750800968704165),(7,13825851550),(8,8892344063958369771673),(9,16711639221),(10,981874339568910491),(11,119857237680279),(13,16711630906),(14,1040437629345521833),(15,136903627808937),(17,25692219556204164505796614),(19,17047691390),(20,905329640121639065),(21,11806208974138999431207),(22,2089179),(23,1148547113099509926),(28,1117020815391006889),(29,8523418185284447543449),(30,116561655562337),(31,93095331755526077289029685),(33,1148531167496429742),(35,113262651236535),(36,13423018121),(37,13423149193),(41,1008928926440472734),(46,15089778950057228369924),(47,130307900055741),(48,129208118747153),(49,819753550150434983),(50,11363464596172608692259),(51,188185324230183448801647394820),(52,14093884489945752018975),(56,13691617436),(62,14942214005766452543494),(63,10920747242002669969446),(64,11437553318590417379366),(65,8670956109627062108322),(66,959373385405841557),(67,170436516577287),(68,130306423488667),(72,4464607518426269229111),(73,115461271192207011437330494),(78,810737553594581141),(79,968374537346662553),(80,1148520721666203814),(81,11363487116369903132708),(82,13020446739),(85,1878015339741216787),(86,1117019715409453208),(87,140202699579566),(88,106664641708181),(89,136354475966616),(90,77077691938533336736612531),(91,15772115107),(92,7158138430403755819156),(99,10182981046451145187346),(100,873787398689071253),(101,873797844385079445),(102,959373384130699413),(103,10625756950164750401559),(104,959373384130732181),(105,13020618931),(110,8043645207329901330495),(111,99517749108884),(112,7084306412612870471737),(113,1148544913472184495),(115,909835989534924979),(116,544968543952085028),(118,1333164457022914577),(119,1044962121035882659),(120,10256632915856673923090),(121,10256777031044749778962),(122,117111747322004),(123,810740300024061992),(124,1044962121572991129),(128,8043744286523381202967),(129,968380584794800279),(131,136353804779672),(132,117655865040903),(133,954869236425367636),(134,2040042),(137,14315182367881767813124),(138,102816485245076),(145,11437553315291949621286),(155,873787398823321755),(157,70125113921492577663877273),(158,873801142919995547),(159,13577744952702005682217),(161,873801142920011931),(162,67707778903700019390783641),(164,986394983572717723),(165,77077581330124838779936937),(166,1040442027123564713),(170,11806208975238511067165),(173,129660688624812113319378964),(175,116558635663509),(177,9408897950511454011578),(178,5050874653434450910525082240876697),(183,15101018170),(188,968380583385440407),(190,14462675234789779685392),(191,129660762420795607546544150),(193,824256599485063327),(196,123710025162926),(197,628931575333132726761755623594),(199,959377234233565332),(207,14462679717496471388184),(216,1540314091997552710),(217,123156108107928),(218,1008911880453079196),(219,1008911880453079192),(222,1342130966160039973),(225,102266796236854),(226,12885426235),(227,819750801170038951),(228,130857387475107),(231,846779546229661850),(235,117661972889721),(236,206716306726953),(239,10773132750418941878306),(243,94569275629730),(244,968391031162060952),(245,98967590600869),(247,767592345856569750032133455968),(248,11216124833512066236456),(249,7084369478403971285044),(252,11437445232199427612719),(253,10846928735012546469922),(254,1080981021040566393),(255,40047537165146781218752798092462203033),(262,71032915225967506482290846),(265,819750800968704162),(266,569517404623305290145739325593),(267,1144030867007455301),(268,15034171488),(270,7464808181607998797261232524099588),(275,1144019870952112191),(276,1121523315976626377),(277,968378385771700377),(278,576938395988393139866659250336),(279,71939609631215274062962839),(281,12027664488512367419461),(282,69823546725029154662031513),(283,8302003213204337270937),(284,70125630596977421876273305),(286,41210773886070370195046334872392351908),(287,70124339158242581575680136),(291,616560336111921046642465513625),(292,130305752391836),(293,2679077),(294,9408686257138100986029),(299,1053937981793280162),(303,881445952104505549421138804742),(305,7416352313939464470676),(306,878301993499820183),(307,792376528217839109524144103450),(308,810733705035440277),(309,7859231816389632680090),(311,8707921668563799457955),(312,64382458059931005006037128),(313,69822882502625414641688712),(315,1085496718383702182),(319,1040455223679312073),(321,1071984270166909123),(323,1914091971288031279),(325,2256072898905785700608135625170750344762764851147006066692),(326,136353267695774),(327,628945780875618506605378027690),(328,1333096278779002897),(329,1396176911138742319),(330,128654135779368),(331,574473698252265855907775398024),(342,18776927656597554358921924727409786884),(344,117110069223576),(345,544966343989166097),(350,1121522765750771865),(351,119859250716762),(352,69823066997088299727077529),(356,13020602547),(359,1058448729051619482),(361,13020651699),(362,1058453127299514548),(368,266417865569217863180886218741043876209406529759215620),(369,132507192058014),(370,1744917),(371,8781690621113876734121),(377,1008922877246775354),(382,15168192699),(383,1121523314298626201),(385,8892389116999288594608),(386,7859159752747676745881),(398,9150269673678358126647),(402,1121427646853750801),(411,106115154485396),(414,1144024264971591777),(416,7932969250889076621465),(422,1044962122244219075),(424,1144037464077222009),(425,544964694721724433),(426,1387225787245461557),(428,7859231815839272812713),(430,4766935774263393062232304699900057),(432,8560329698827103183043),(435,8671010170416655884454),(436,819754098429468729),(437,933483565266195341788210069574),(438,1058449279075770522),(439,1144031967324389497),(440,864791195288543289),(441,8560329705973794463902),(442,118210789105823),(443,11437445230550160171049),(451,77077839584549566758142111),(453,72846303932862655343345815),(456,470474041341850404305524441238),(457,195725620584484),(459,8744625990132565426349),(460,112163139592379),(462,1121523315238166681),(463,927847638929727662),(467,112163139592373),(468,869294245160394905),(470,123159530381337),(471,126456052408487),(472,100617462063273),(473,6789217065226944618644),(478,1612350795918270511),(483,70124818809623892515430536),(484,63476924878059469701095522684021178423),(488,1445772582401278005),(489,123709488029855),(490,123709488226505),(495,140201558532283),(498,1076489519061647518),(499,139653413290086),(500,1144019871287689398),(501,7121289991998116544671),(502,17047437498),(504,1144028117624897718),(515,117111478648988),(516,123159531028601),(518,96717644530288698296016921),(520,116560715538516),(521,8560226109437798326425),(522,9150666053128334041270),(523,1013431975708008608),(526,100064014581814),(528,72846340749794557503545480),(530,15384967401379606208553),(534,527423212379306631420561473688),(535,571993285255309899204398399638),(540,1049465722005807257),(542,11953868503918762827842),(543,9187460434592535363656),(547,112163609419970),(548,9371999958209550753903),(549,70125519893996631152443586),(550,1148536115969769625),(552,8301994212603360493704),(554,1116998272919437369),(556,12027664488512367419458),(566,8707921669113622519971),(567,1085496718316462281),(568,1058463023508185241),(570,14499438098204019703812),(571,594269254085536595229594140808),(572,954868682239696960),(573,544994933103665205),(574,128657491222618),(575,579387977797812130688010534940),(576,4464575975086600151078),(580,846779545894019226),(584,136353670561944),(587,15772123292),(589,7859231816389833957545),(592,1071985919098577069),(593,544966344794513425),(597,105565599391808),(602,23891517517),(603,1148549312391405783),(604,8523418197379008184471),(605,126941195970631135958483012),(606,981894676439842901),(615,129208119943351),(617,136904701190297),(618,878300893853974677),(619,124825649582289029129912390),(621,8855450583508270547144),(622,136342998949905),(623,15705260159),(628,4686017990756586233911),(632,5152192607428449456281044767907860),(633,579412764798986396391261356186),(634,12396644407632502292552),(638,999917327796682905),(640,1080978823360118984),(641,815233451807670289),(642,815233454291214353),(643,1080987069898653896),(645,911220587148933537026166620177),(656,1121523315238314137),(658,1148541614467539127),(671,57430913249738698901356693),(677,8855491117548680634458),(692,963886880973324346),(697,237712598388855283939478208516),(701,113262516822174),(708,130305551278274),(712,122609372487854),(717,140202833862830),(718,846777347407585433),(720,1396146674501689375),(722,99511439654929),(723,819747499278868537),(726,71939757254718455763452074),(728,1062978719843999914),(731,136904634491092),(734,1144037462735388731),(736,117111478837396),(737,1878047777616207908),(750,23891640325),(751,846779546430947482),(756,8523413686633763471555),(757,544971293066723345),(758,71032952232065437472727198),(761,65305546098163960627262069445190795268),(762,13578415989046484197455),(763,140203236450487),(764,1917114),(769,7600905337914900496554),(770,968384433890975897),(773,1878036782298505236),(777,132507192090782),(781,7010586999661312336025),(783,954863184681639990),(784,195720317820963),(786,11437553330685716389913),(787,1008922876978339894),(788,122609372348567),(790,628944270603760671259657904183),(791,3252549),(792,959372835784401049),(795,11476992165),(796,6247710084803767866956607194988583),(802,17047568602),(803,8633832897761170505781),(805,8043645209528924586047),(806,8892402629447102455981),(809,1144037459111125017),(810,16175177884),(813,119859251167286),(819,118478899786350502980222982),(820,1080992568865448047),(822,14093884486097931083823),(824,8523413693780588830883),(825,140203773485214),(827,38385793119740276307787812),(828,131957100290205),(833,136903493386393),(837,112161730027669),(838,7932973754488771240105),(840,8633950029289935356063),(851,8707822577826521374876),(853,130307900022971),(854,136355080093915),(856,1058472920455069883),(869,1769983929903431738),(876,9408879931715770310831),(894,968380035307593881),(895,4543787171709938314539215428436104),(899,14351864145614343290884),(900,68010010282037535082619033),(901,959367338091905177),(902,14794631044877875544068),(903,1947346557762028715567063146561542),(904,66527701696548),(905,15771861053),(906,19932323896),(907,3514709),(908,3547457),(909,544992184458739750),(912,14315015698961427202052),(913,115461271264321231934701630),(914,14610163604140780027908),(915,14794640053176776130566),(916,14942204997467551956996),(917,15975263202939601338387),(918,14351918195407746891782),(919,7932991763387843281045),(920,14610172612439680614406),(921,13872906412115916431444),(922,1751969531393949754),(923,4464404832252842123284),(924,117106108964905),(925,3514711),(926,3383643),(927,13208440776058034642985),(928,14647093112288856678418),(930,3252503),(932,3449113),(933,3514649),(934,3186971),(937,3416379),(938,3416411),(940,3219749),(941,1612349146651091011),(942,71939757092571824734462118),(943,3186983),(945,3252519),(947,3350823),(948,2548009),(950,3449129),(951,1148536115768615086),(952,3547433),(953,3186987),(956,3383607),(957,71939794188723605458084010),(958,1008923427405570206),(959,15906726044),(961,7416415369282519769238),(962,7932928714643200041113),(963,1053965472335077482),(964,3449141),(967,3547445),(968,122060220784841),(970,3449143),(973,3547447),(974,7084306395566346510356),(975,1004406083547447455),(977,127008827957397),(979,8781708649255677542556),(984,1044962120432017571),(985,1080969476370210990),(986,132506923262133),(987,130304208838818),(988,11363577186163292930067),(989,128657222787158),(990,3187015),(991,14462634706242028232770),(992,3252551),(993,13691789501),(995,8523409190180961378457),(1000,3416405),(1001,824258248953872534),(1002,15772475570),(1004,837753101695590458),(1005,68010010277532835138257049),(1007,1008905282779029556),(1008,3187039),(1010,58337681405931764070031520),(1014,3514721),(1015,954862088324022309),(1018,1071985919434211494),(1019,3449189),(1020,8523301090044801261718),(1023,842274297536159913),(1026,131954281685163),(1030,96717644530288698296041501),(1031,1441187619047669777),(1033,14295834819),(1037,1058450378587521197),(1042,14228742341),(1043,128656686538949),(1047,15772123309),(1051,96718234826095758131191840),(1052,12080996517),(1053,1040455772025512107),(1054,106115422937242),(1059,136904701313193),(1062,11806208973589176557600),(1064,594278926303858354391889772680),(1067,71939757254703061325463722),(1068,1080969476504428716),(1072,39881525585590512148580508407468163208),(1074,136353804877976),(1076,1071985916682657955),(1079,8892402629444485013660),(1081,569483248557709473859642834972),(1084,206716306726967),(1085,896282853212880934),(1090,1044948926493917320),(1096,1144042955796766823),(1098,68613550850134814577860757),(1100,1144046262788341919),(1102,128655075303478),(1104,8302039254095380144290),(1106,1117015867252965428),(1108,136354475983000),(1122,4169459615448154292292),(1132,869295345141883030),(1134,1062978718233223331),(1140,8670987650768714547362),(1142,855785096552456355),(1144,981897980142665818),(1146,66527701671977),(1149,139653681774656),(1150,8781713157805590405283),(1152,139654084378736),(1164,117661167190137),(1277,136354475983060),(1278,123159665344633),(1281,123159665246329),(1284,1116998272918429749),(1286,14295670937),(1287,104466155479194),(1289,118210789040281),(1292,15033172059),(1293,14462598659850004201478),(1294,131405465313438),(1295,2089281327771555914135819929124868),(1296,3088695),(1297,127008492937417),(1298,869299194237984922),(1299,58337681405931763935813792),(1301,628946084214071732561583390922),(1302,1657454962584436784),(1303,1697891148137685030),(1304,14295867587),(1305,1071985917487964323),(1308,1724175665335251888982071854546948),(1309,116560313409685),(1310,1035945570160394325),(1311,24025817095),(1313,14499483139698522718212),(1315,136354475983044),(1318,11437274093764252966950),(1322,136902688047273),(1324,3481959),(1325,2941239),(1327,6973698017312745242760),(1328,1744965),(1329,544997684500004920),(1331,23892369444),(1334,127008023060630),(1337,8523413693780588830886),(1338,25300598820),(1341,4464621033075992174633),(1342,1697919189308276784),(1344,3383679),(1346,2924853),(1348,14429634631),(1350,544966344794472468),(1351,14698537114),(1353,140202833797270),(1356,3481897),(1357,207265324654630),(1358,869297544701878422),(1364,21542936632),(1365,3088705),(1367,20871847992),(1369,3449209),(1371,14295867593),(1372,1040453574143320214),(1373,3416421),(1374,3416373),(1376,129207314702523),(1379,9408839380075791401135),(1380,1148521271623344282),(1382,1612358493171146790),(1383,1612358493171146822),(1384,631421964218832994419017760942),(1385,14093884491595690663998),(1386,128657088569428),(1387,1035941177416278213),(1389,1612349146651091017),(1391,544972942065704980),(1392,8633941017688204460089),(1396,1396207697866981431),(1397,1071983720075411495),(1398,129208119943349),(1399,999917328669417622),(1400,68010010358604226440372377),(1403,869295895300423828),(1407,96718235033290478719582264),(1408,819753549076562071),(1412,96725429056287803458363437),(1413,574474002033287802400930152614),(1414,11363739320698083385380),(1416,11363577191111296720925),(1417,96717644530285399425548319),(1419,11806208971939237896224),(1421,195720318197837),(1423,12550840429),(1424,11437274092115052650518),(1425,11437373174605591011353),(1431,196828622020711),(1432,13577312605488510672937),(1434,15237402452140289875993),(1435,1387139475112796180),(1436,89464679908407982143356936),(1438,195726290624553),(1440,1053965468308594809),(1441,1612349146650828835),(1443,15839223989),(1449,3449191),(1450,1080992565509857332),(1451,1612349146650828841),(1454,855784546662473897),(1457,4169459615995359830057),(1458,139650191024182),(1461,131956429430987),(1462,1396220891603853350),(1465,1387141674337476649),(1470,860288694569083016),(1474,206716306726965),(1475,1396198901773959223),(1477,1603343596931948585),(1478,70126184003807081819349128),(1480,23892369573),(1484,1013431975908974745),(1485,3481969),(1486,8523265061247782371497),(1488,188573156950054),(1491,136904768413849),(1492,55617340003330373889319048),(1496,968380583385489559),(1497,13577312605488443564073),(1498,15168135351),(1499,1148520721598955670),(1500,13577312604387119996969),(1504,7859159754946901352601),(1506,4058770141606545268804),(1508,1058450378654703779),(1512,11437274092115052650534),(1516,9371950397727291424942),(1517,923343489412317364),(1518,131957302050973),(1520,8523251547150365376681),(1521,7416419872882147139732),(1523,8670987641972017627331),(1525,8560329699926614810820),(1527,136354475868312),(1528,15772180658),(1529,11437373172956055117849),(1530,8301940162808614428822),(1534,122060220735683),(1535,104466155479210),(1536,15772065955),(1539,1053958868621434964),(1542,8670825501939333480623),(1546,9371954918371161129135),(1547,13873068564792917426282),(1549,1035950524204638402),(1550,88255385108873683681992741),(1551,1017936125225369795),(1552,954870333856481429),(1553,13577312605488510935119),(1554,128654940790836),(1556,819747501359702073),(1557,7859182271295569412253),(1561,1044957722989633672),(1563,9408902456310104449197),(1564,14631256191),(1566,864790095776915513),(1567,3456766605433942619774236396733917710283571206),(1572,96718234826099056934559785),(1573,1053965471529771114),(1575,13577312605486631624745),(1579,122060220588185),(1580,1878118146360385572),(1581,13624737989),(1584,1693459025088544889),(1586,11437274093764252966934),(1587,1085496718383702214),(1588,128657827389637),(1589,13134590733973505613865),(1590,10256777031044749778965),(1591,1657386792662081613),(1592,10921224623563372568612),(1594,1062978720179380399),(1595,11363577187812761837597),(1596,999917328266600627),(1602,139650057068596),(1603,1040449724912951449),(1612,139650056806452),(1616,83571004678161),(1617,1144050659828088958),(1619,544969643530838054),(1620,544992183921860649),(1621,864779649745617045),(1623,98966449619093),(1625,1333096279584350215),(1631,15772082339),(1634,1053954476615459010),(1638,1053947873505157184),(1640,1080994218401947820),(1641,67706930276892741375017096),(1642,2292152470062705267505270049783812),(1645,14295851208),(1646,1144024264971591765),(1648,1116998264529788969),(1650,8302003213204337139848),(1652,202317723713553),(1653,139653681676340),(1655,1013430327111508121),(1656,7010587004609114611861),(1659,124808261599429),(1660,1148544913472209071),(1664,932356736383549611),(1665,1148544913002586302),(1666,1008922877649428544),(1668,15033426016),(1672,71637488735172821102379162),(1674,24764162104),(1677,8744603470484557111450),(1681,139653681234011),(1684,195720653479981),(1685,1008928924963709084),(1687,886461786363329514319882158127),(1689,981868288160776277),(1690,14093884491595019575358),(1691,544968544019193876),(1692,67706930276891641863372936),(1693,981902373021237333),(1698,89464679908407982143356964),(1703,544996034964029478),(1705,9371810779537410564153),(1706,5172608730274814856774245351186568),(1707,1441187618913452049),(1708,14093884489946221781047),(1709,9372022455321329320094),(1710,869299194237960362),(1715,1612358492499927119),(1716,911217564834510601242796285999),(1719,1071985919098437788),(1721,2367765),(1725,7932955736241568293017),(1727,103915929772194),(1728,1085498367852232874),(1732,1603450795893104685),(1733,123153826127957),(1736,13691756731),(1739,13872915412714007478337),(1740,13577871053491706536009),(1742,6789217068525546659901),(1744,864791194214801465),(1747,1013432526134689918),(1751,8523224525002509721750),(1755,1914091971287842864),(1756,1148549312122437783),(1757,9408668240540568248486),(1759,8781690628810659405990),(1761,72543851211623300177567893),(1764,1040432131384615062),(1766,864795043109781656),(1767,1148540514955804839),(1768,8523364145386782736542),(1769,1040435979809628329),(1771,1076489519061254295),(1773,1148544913002537134),(1776,8781690634858913095846),(1778,96718530190178667869995049),(1783,7010587002960048496790),(1784,7010587004609718722710),(1787,1040453574143099033),(1789,9408897951063156121801),(1796,10920765254751643549704),(1797,117659959255191),(1802,15839363259),(1806,14295474329),(1807,9372063014109274964155),(1818,7859182273494592667801),(1820,7121289989799294681252),(1826,136354475983048),(1827,102265185853589),(1830,136902687924377),(1831,13872915419314231648342),(1833,131957099847792),(1834,628946084140091075087777603652),(1836,1693459025222631545),(1839,421971238565700394553513316454088336080900),(1841,1053958874460004458),(1849,106663500767381),(1852,117661166936149),(1856,6936791021115222990996),(1859,8191322743263917785246),(1861,9371765743541136859193),(1865,106663500800151),(1867,139654621249656),(1870,1144031966519083129),(1871,6863008542919232012345),(1873,824258248953856148),(1885,66527701794872),(1888,1144037464882528377),(1889,14295670941),(1890,132506923401403),(1895,1008916280177008698),(1899,122608030015637),(1908,8781713157804248031390),(1915,959372836052836505),(1916,9150512907099087233144),(1917,71032730672951778725888163),(1918,113811936993429),(1919,55617081735402543207702664),(1921,131953878622320),(1925,13208440776058034765862),(1930,4685981958109330333737),(1934,927846539149631651),(1935,1040455773703495846),(1939,810731503931039785),(1942,7822239241349198676025),(1943,1080981572541161584),(1944,873798943896707223),(1945,963886881375723584),(1946,116560715833428),(1948,756688308402659385),(1949,954873084648562746),(1951,105563922063512),(1954,15839363253),(1961,954852741670437013),(1968,11437526295343385714710),(1972,8670816490891183988889),(1973,8670811987291556618393),(1976,8301940156211544694937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2156026 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16962a285530b49 0x3d41d345ef91e6 0xeac2f588de81eb 0x17c617883a78706) (w 0x140e2a485550a05 0x23cc13f86c511dd 0x23ac06c88e70a8a 0x183e28188e30a0a)) (q (w 0x232c08b80e514d9 0x1ae4415874b0c1e 0x1414475850311c6 0x25404b85f10176) (w 0x134039806108fe 0x13c03b805100ea 0x23ac57888e28be3 0x169447985050a06))) (q (q (w 0x237c46582ef0a07 0xc84198833511ae 0x16962f882ef8622 0x1842d2810d1205) (w 0x17c6030810c8b4b 0x169426ec8d309ba 0x183e35f89068b4b 0x237c4658503066d)) (q (w 0xc84198833511ae 0x240c2d281d30566 0xd4c46942b38be2 0x240c2d281d30566) (w 0xb0c46b42b38be2 0xd4e195832111a6 0xacc03082c50bf1 0x1b04483406189ba)))) (q (q (q (w 0x13760fa88d68567 0x236a281c6c111dd 0x17c600985a58d86 0x17c4469832501d9) (w 0x33a440b876d0436 0x21cc37888ff0cbe 0x1dc026805100c2 0x3b60398075009e)) (q (w 0x3b4192c6df120d 0x17c62a388e681db 0x3b448183310945 0xbac19d8ca08cbb) (w 0xcc42f583830ccb 0x23cc16180ed1206 0x240c198829103a6 0x7622f5c8d301da))) (q (q (w 0x3b44818a991052 0x88c2f584dc8d13 0x254198865d0d12 0x14403088730132) (w 0x1d40278077009a 0x1376076890300e6 0x241c26e86e511bd 0x241a26ec9070dc6)) (q (w 0x240a2f5c8ff0dc2 0x38e2251c0ed0946 0x199232ec2c30756 0x235c161829103a6) (w 0x3b4481822303ea 0x1844398099012a 0x13c03b804d00a2 0x234c1d3807300ea))))) (q (q (q (q (w 0x1c5407689030946 0x23ca0fac0ed1206 0x33a20fac1f50dee 0xa4632f82239a2a) (w 0x21cc076890311fe 0x1dc026805100c2 0x13740398075009e 0x6fc17741f583ea)) (q (w 0x18410d809f042a 0xcac46983530622 0xcd4465832111ae 0x186076890303ea) (w 0x239c47180f50609 0x23ac299853d0a0a 0x235c46f88cb00c2 0xc84198833511a6))) (q (q (w 0x240c0fa83530656 0x204c069406181da 0xae41008efe813f 0x11040388e7301db) (w 0xae477f40f5888a 0x35c07a850e837f 0x1145fa81af0256 0x235c07ac061119e)) (q (w 0x238c01488d30632 0x14cc29e88cb11ce 0xc4403088cf0a82 0x11c5ae88d28257) (w 0x232c2ca832d051a 0x11741e98a130a46 0x23ac35b8061119e 0x2adc24d41af8256)))) (q (q (q (w 0xcb42a688d311ce 0x33920fac061119e 0x6bc0fa88cb008a 0x4ac4758061119e) (w 0x234c01488ca835f 0x6bc46b83190646 0x234a0d7c061119e 0x8dc46b8319141a)) (q (w 0x15542a488cb11ce 0x4ac47581af11c6 0x239a095c061119e 0x23ac29985050a22) (w 0x232c46b88d30e12 0x237c199831f0652 0xc4403088cf0256 0x6be2d289068257))) (q (q (w 0x23aa0fac12b0bdd 0x117413842158a72 0x3fc3c28a13008a 0x151447588e311ce) (w 0x232c46b85390a9e 0x7d4469832d0632 0x23cc1888061119e 0x1c242f7412b8256)) (q (w 0x7d603088cf0672 0x23ac2998a0d11cd 0xb9408b41f583ea 0x39440787ad0e92) (w 0xedc02387d311be 0xf540078b5d040a 0x239c47188eb07a6 0x15342aa854111e6)))))) (q (q (q (q (q (w 0x25c0fa88cb0aa6 0x184467812b012a 0x315c2738046812b 0x45e07f8d7b0a52) (w 0x233c29c88eb1942 0xf5c0d741f580c2 0x228474341af8796 0xc1c4768105040a)) (q (w 0xa3603088cf0612 0x232c47380f511c5 0x23ac2a085330a7a 0x7d447981af051a) (w 0x3d603088cf067e 0x14f4473809f11c5 0x236445041af8a66 0x7d607f8c570682))) (q (q (w 0x1554473881311c5 0x23aa146c8cb0a9a 0x18446781af03ea 0x6be069828d059a) (w 0x238c29e823711d5 0x233c0d7830117ea 0x6be069828d00c2 0x153c475860511c5)) (q (w 0xa340d788f30a72 0x23aa07ac0f501a6 0x14e446588e3028a 0x233c47985530a9e) (w 0xaca0d7c0f500c2 0x33bc4778c570b2e 0xf446ab41f5835e 0x254469812b070a)))) (q (q (q (w 0x144211bc0f511be 0x2aa46ab83830a7e 0x8dc46d82cb07b2 0x238c1ea83d3001e) (w 0x232c2a6855511ce 0x237c04a812b03ea 0x1ae20d7c1af01ea 0x9ec04441f58256)) (q (w 0xb2c1bc837b046f 0xe141db88db0d9e 0x1c646ab84030706 0x26404b81f5105a) (w 0x237c04a88d30256 0x23ac29988e701ea 0x4f40384095835e 0x197c53e86b881eb))) (q (q (w 0x21e4555880e835f 0xa460958290851b 0x25446b812b0519 0x241a15cc8df051b) (w 0x1be437288ff0522 0xbbe1c186ce859b 0x20b45cd87190a15 0x26404d86b91052)) (q (w 0xc0647f88df0256 0xd061e086e3120d 0xa321a9c6f70601 0xe9e04a88d70782) (w 0x19ec153834f047d 0x8e422681ff056e 0x14e446588eb008a 0xedc2a288e70aa6))))) (q (q (q (q (w 0x25c41687190806 0xc04308812b0132 0xe9c4838061119e 0xb3446f835311e6) (w 0x1bac30741f583ea 0x23dc306827708fe 0x1cc03088cf03ea 0x1dc0288075009a)) (q (w 0x19046db41ff809e 0x172435c847f1052 0x13404d804f0bf6 0x1dc03a807300a2) (w 0x23dc306812b0132 0x8fe03088cf03ea 0x1964111c12b0445 0x7fe0ff88ff047e))) (q (q (w 0xdd448386910b49 0x88c47f82e30cea 0x17242e685cb0cb2 0x23ac5398dbf08ca) (w 0x23dc0ff88f30a72 0x7d603088cf03ea 0x7fe0fa854f11c5 0x8fe0fa853d11c5)) (q (w 0x26404b83c10805 0x9de04a88d70256 0x241a153c58d0a05 0x1c0446f83c10dd6) (w 0x2541a088d6856f 0x1bbc0d78906859b 0xadc47f82cd11be 0x235c09580990136)))) (q (q (q (w 0x21cc0ff88f3012a 0x13c03b804d00a2 0x23fa04dc07300ea 0x1bbc48382910e02) (w 0x14443981ff11e6 0x1d40278077009a 0x26e04d82b900e6 0x2a4c29382a7120d)) (q (w 0x100c3d68795170e 0x235c0958099012e 0x38c6fb41af812a 0xee448388db0b2e) (w 0x25446b81af0782 0x8fc0ff88f311d6 0x1554465409b8136 0x7d447188df0136))) (q (q (w 0x26e0ff88f30df6 0x2b3448386e50601 0x38e34a809b03da 0x1b8c6e7821511e5) (w 0x4ac5b6809b0dba 0x81c0f6809511ae 0x6be04d8061119e 0x25446b8ae90135)) (q (w 0x6bc48386d30256 0x88c32c80e311ee 0x20843bc882914b2 0xe42071c12b0d72) (w 0x4f41e781a31762 0x23ac1418dd105a6 0x1c438088f30a72 0x80c103864d0732))))))) (q (q (q (q (q (q (w 0x319c33785c90136 0x233c30382bb0606 0x1bb448341a380c2 0x4ac0d188db0246) (w 0x26c0f6809511ae 0x9dc0d789068247 0x1de4337812311be 0x1ae441687191042)) (q (w 0x48e07188ff0256 0xe0c1db86490ef5 0x2f446ab828d11b6 0x1c64410877911ae) (w 0x38c47f86b9105a 0x353c32c8095075e 0x26c0f6812310e6 0x1d403b804d0256))) (q (q (w 0x256027805100e6 0x237c07186f911fd 0x38c2f54095812a 0x13404a847f0d7e) (w 0x144039807500ee 0xc94481404d809e 0xf4479404f809a 0x394379801f14da)) (q (w 0x1e5431282f911d6 0x235c1e084030f5a 0xd5c1a288cb11be 0x26404b831106b6) (w 0x184467804d1206 0x211c467403d809e 0x134481803d00c2 0x1343798902807b)))) (q (q (q (w 0x18452a88ce809f 0x238a028c04d1206 0x23cc47380510a86 0x184467801f009e) (w 0x23ca027c04d1206 0x232c00f85f10de6 0x184467804f06b6 0xaca027c04d1206)) (q (w 0xf42db88ef0dd2 0x23ca028c04d1206 0x239c47580510a5e 0x14ec4794051809e) (w 0x13436f890280e7 0x1bcc03940758566 0x13c475804d1206 0x11c423680cc809f))) (q (q (w 0x91c6c886cd0a22 0x13c46582bd0d06 0x1d447786f5021a 0x240c03088cf00a2) (w 0x37da01ec03d009a 0x1edc31a404d815e 0x1bc44ec404f9072 0x180c0c5405193ae)) (q (w 0x1c2030c08b011a 0x9540a18139093a 0x2fc40a1407384ba 0x1d61f0837b1792) (w 0xbb203bc139092d 0xce46e48b0b0f46 0x25616182091ba6 0x22ca04bc6f5113d))))) (q (q (q (q (w 0xdc28f40998de6 0x231c459857f0066 0xdc785409b805a 0x1bc445f40e3806a) (w 0x26c3eb8a5901c6 0x26e379802d118e 0x18fc4498b471135 0x227c2eb8b850d86)) (q (w 0x20a428786fb0862 0x200452c88a71576 0x22fc32f85e70212 0x146401a80370dee) (w 0x26c461802d118e 0x38c29c88b281c7 0x231a04dc09b1186 0x1cec28f85850dc6))) (q (q (w 0x14e44598a3f100e 0x26c4578033006e 0x9c37488b281c7 0x147a091c5850aee) (w 0x38c46181231742 0x22bc01a8033006e 0x1b0c44d409b8136 0x1b7c463801301c7)) (q (w 0x150c45141239126 0x7c1a288a714aa 0x3824040888f112e 0x1dc43cd889f1166) (w 0x2b3440486f50de6 0x231c09186f1117e 0x22ac01a80310dbe 0xca438d40818136)))) (q (q (q (w 0x2044618035006e 0xd401b871a8247 0x34a095c0811186 0x45e509811708ba) (w 0x1bec459854f1146 0x204461809b1156 0xcac4458897111e 0x227c095832d0632)) (q (w 0x48e04088c30246 0x28344598545114d 0xcc4445888f0e12 0xdc38d83110666) (w 0x224c04088c3006a 0x26c455889f0246 0x26c24088968137 0x230c01a8037113e))) (q (q (w 0x228a04dc6fb0102 0x2834445412b8a9e 0x22cc2a28553114e 0x224c04088c30136) (w 0xd0c3c240818246 0x48e2ca8c568137 0xbea09cc6c91135 0x1544445418b8066)) (q (w 0x8a445186f31166 0x20445b810d0b92 0x2ce43b482fa8347 0x134c44b888f0636) (w 0x22fc44f81a3073a 0xc401986f10dea 0x68e04088b7006a 0x2620d7c6c1115d)))))) (q (q (q (q (q (w 0x2660d188ab0a6e 0x222c379853b1165 0x18240d188ab174e 0x20445b80991146) (w 0x231c2bf851e83eb 0xbec3cc873b0dbe 0x222c17f88930626 0x225c37988b30a76)) (q (w 0xd4019803703ea 0x68c4558081116e 0xde04b80991146 0x229c01b85331185) (w 0x183423280f8812f 0x288c2a488a28133 0x230c04088b70b2e 0x25c45588a7006e))) (q (q (w 0x22dc306812a812f 0x3e601b88c30102 0x229c01b85451185 0x62a04bc0971166) (w 0x4ae01a88210ef2 0x8bc296859f035d 0x2ce423588bf05c6 0xf641ed889f001e)) (q (w 0x22dc01a80310796 0x8ac056418b8102 0xdc04088b70316 0x20a454c8097118e) (w 0x231c071812b112e 0x32cc44940ad812e 0x1ae44148a99015a 0x6ba056c0371186)))) (q (q (q (w 0x222c449889f046a 0xcd41958331112e 0x20445b80ad0642 0x25c46380371186) (w 0x229c01b88c30212 0x228c04c8108812f 0x230c04088b70a92 0x25c44788a7006e)) (q (w 0x2b63d884b8812f 0x229c04b854d1115 0x29ca04bc0371186 0x8245368465015a) (w 0x2b604088b70c1a 0x17f42e486bf1175 0x20445b860d0412 0xd0c2a0888a8213))) (q (q (w 0x53401b88c31b5e 0x2b44558081116e 0xdc2a088c28257 0x1734585418b9156) (w 0xd0c1608f310347 0x117c095818b1116 0x534056810908c6 0x20445b82090c1a)) (q (w 0x3fc29e88aa815b 0x222a084c0371186 0x2b445181090aaa 0x228a084c0371186) (w 0x230c056812b8aaa 0xb2c07140ad806e 0x2b444583431b5e 0x2b604088b70212))))) (q (q (q (q (w 0x88444981d30e15 0x1ae44148a991966 0xdc46180350062 0x15044458031812e) (w 0x230c056888f0662 0xcc401840e3806e 0xdc46180ad111e 0x7d62a9888a8213)) (q (w 0x42601b88c30212 0x6ba0ffc031111d 0x4ac04088b704fe 0x42445981ff1116) (w 0x223c19880e31156 0x2b601b88c3015a 0xb445785250271 0x132071c0ad118e))) (q (q (w 0x20445b8c570db2 0x230c07188b303ea 0x13605688c7006e 0x53418340e38316) (w 0x8241a1860d0296 0x14f44518031111e 0x20445b80371186 0x13445580ad118e)) (q (w 0x224a018c0e31116 0x222c0188329141a 0x25c01b88c301c6 0xc7c55780868063) (w 0xdc4618031112e 0x153c04c88a28063 0x18dc08a404d9156 0x2abc17d40ad97fe)))) (q (q (q (w 0xcc06c8337112e 0x25c01b88c3006a 0x230c0fa8031113e 0x321c4514033806e) (w 0x14e42a7888b1156 0x230c04088b70aa6 0x14e40264035806e 0xdc4618081116e)) (q (w 0x32cc44781f5009b 0xd404387971532 0xdc46180331126 0x224c1d580948067) (w 0x22dc191832d112e 0x227c01b88c30102 0x13444540358062 0x225a01ac0f9006a))) (q (q (w 0xc8444588930c62 0xd444783350656 0x25c01b88c30066 0x22ca019c031113e) (w 0xc444f80330df6 0x34409b81688063 0x151437d89388067 0xd60148a0d1266)) (q (w 0xde16480d90b81 0xb1474f86e516c9 0x13601a83210052 0x2064b58e350c3d) (w 0xc8437d804d0756 0x1bec0404035806a 0x70a040c3ab009b 0xb44ba8081058a)))))))) (q (q (q (q (q (q (q (w 0x204162865a8103 0x38d2026c3ab009a 0xdc57b4081806e 0x27f4043c34b01b2) (w 0xea424b40978df6 0x18b448040e38756 0x16bc0f688e91e3e 0x39407e877905f6)) (q (w 0x117435c85291042 0xb1416382c918f2 0xeac36740f98d66 0xbac0e987108213) (w 0xd2c31f83ab006a 0x106414086568257 0x16bc60f83f1098e 0x31e422e852901fa))) (q (q (w 0x4ac35982c50592 0x25c37283ab01c6 0x426084834b0052 0x7045ff836b0d71) (w 0x119422e840f0196 0xd42d7852b089e 0x69c01480970dca 0x2bdc08c83ab05d6)) (q (w 0x1802065c1090696 0x30cc27586170076 0x23c2308aef001a 0xbac08f81190196) (w 0xa41a586b715ee 0x3e408483ab012e 0x25c372804d006a 0x1052006c6f90052)))) (q (q (q (w 0x334201ac6f901c6 0x1b3c0718565050a 0x1adc01a8c7905d6 0x25c1d580290696) (w 0x1bec006c00d0df2 0xee1b383e4806b 0x13630685c90bd9 0x16b404580190425)) (q (w 0x25e31e84e30b5e 0x25e04b883b038d 0x1c82065c03d143d 0xf452140e3807a) (w 0x42601e872481f3 0x1ca202ec03d00b9 0xf43864119807a 0xc401e807c8257))) (q (q (w 0xc401e872680fb 0xf4018872c826f 0xc401e87308273 0xc401e8a1a8297) (w 0x6be01887068317 0x11d2003c031000d 0xf461f41c38062 0xc466a41f58062)) (q (w 0x5f601e817c83ff 0x1c3a033c03d00cd 0x97a101c03d0062 0x15ca109c03d0062) (w 0xc40114215807a 0xf41564023807a 0xf472f42218062 0xc401e8a388447))))) (q (q (q (q (w 0xe01e80028453 0x872089c03d0225 0xc4145421d807a 0xc42f94235807a) (w 0xf4333423f807a 0xf417040318062 0x91e09c80e2807b 0x9a071c1af01c5)) (q (w 0xe3c406425f8d82 0x27e46a789ec84ef 0xcfc02387e484ff 0x1c24490428b811e) (w 0x14cc2a689df1392 0x25fa146c3390a8a 0x2c02148c95117fe 0x80452f42a78322))) (q (q (w 0x10e1f18042855b 0x17a2159c1790249 0x38743bf42b78b96 0xaee04285108573) (w 0x3a8a15ec2c30609 0x16a43c842c183c6 0xb36069830e858f 0xb860a5876303f5)) (q (w 0x9a073c0e705a5 0x1bcc4e842e38d86 0x12f2180c54705ff 0x2744180891b1c9a) (w 0x14dc21f43018de6 0x270c29d891b06b6 0x26d4379801f13a2 0x1bd40b2401f8602)))) (q (q (q (w 0x7c23985471236 0x27520b2c5090b6a 0xd1c15f86bf06ba 0x34cc013801f073a) (w 0x59669d8165134a 0x269429785211385 0x151c4e9891b0a86 0x24dc37a89931e2a)) (q (w 0x14400f816512d2 0x8d20b2c0270d6e 0x1c6440a8ad31ad2 0x1ff455d8a810ef2) (w 0x1b3c31f85d90fe6 0xabc33b8383071a 0x264c06e81db062a 0x30e400986f512a2))) (q (q (w 0x7c4b4893710d6 0x43426786b700a2 0x2dc79842359872 0x186428784830dfe) (w 0x1bc437a8ba7068e 0x3852180c2cb17e2 0x15444d2850f088a 0x2d8c31f83011236)) (q (w 0x274c78a865f12d2 0x4c4c98951046a 0x43461c86f500a2 0x1adc2da8165136a) (w 0xbfc013801f126e 0x15144da40138dbe 0x1461a18be2803f 0x1c406682ad0d9d)))))) (q (q (q (q (q (w 0x1c0c22284410caa 0xd0c288850f1c3a 0x2a3c0294165808a 0x1440ae81a10ace) (w 0x69c0b2405381ae 0x1adc454802d13f6 0xf1c0da415d9406 0x1141a1815d001e)) (q (w 0xe44fd88a900a6 0xc1a0aec6b71406 0x8141218299013e 0x111427b848e82cb) (w 0x90413e82428343 0x8047988270836b 0x1c44428441036a 0x68602283430342))) (q (q (w 0x57400780fb0f05 0x14c01c81650342 0x280c022834313f6 0x122a01cc6b71152) (w 0x2294220832910f6 0x69c06c80cd1322 0x49c4e381ed0402 0x3ec3fc861b0252)) (q (w 0x1141a189fb16fa 0x14e35b88a91406 0xa6469c809f19e1 0x3c1028243056a) (w 0x57602283430342 0x1adc4548e1d13f5 0x280c029815c82cb 0x59435b89fb1152)))) (q (q (q (w 0x34e40768f3080a7 0x2722076c343024e 0x2644137832914c6 0x8ec0df82750502) (w 0x334452820103c2 0x110403880ed01b2 0xd0c4fd8431088a 0xe435b88a9008a)) (q (w 0x14c30889cb02ca 0x1adc52340399406 0x2cdc45240398072 0x22a44fd80bb01b2) (w 0x208c55e83310d6e 0x1ce449a405383b2 0x3b635b803913f6 0x280c07680871149))) (q (q (w 0x21e35b89fb1152 0x1ae44118abb1679 0x27ec4548a0d114a 0x21c4c883310d6e) (w 0x144a076c039126a 0x1adc4fd80ed00a6 0xe449a80871322 0x14e0ed8a8c8073)) (q (w 0x259c218831915bd 0x21e28785110176 0x3a040e98a751c9d 0x144c218800905e2) (w 0x364289844501b2 0x21c4528037001a 0x22a44fd8a030072 0x3cc4185400d8d6e))))) (q (q (q (q (w 0x342465140398686 0x21e35b800d0a72 0x14e4043802d0431 0xcac029400d801a) (w 0x18fc2188eba80a7 0x298c4fb40878a1e 0x21c36740ed93e6 0x49e0668510810f)) (q (w 0x2f9a0aec5cf0ba2 0x73435a416588ce 0x110c25f80cd0c76 0x1b3c28785110f86) (w 0xfb20aec2b902ba 0x5745f741a78dca 0x2b20dfc6fb0dea 0x30ac06d83590816))) (q (q (w 0x387c162877f0c9e 0x1b9437d86f50df2 0x30406280e2815b 0x5860b0801681c7) (w 0x1efa0e3c29b038d 0x17845a185f50386 0x15ea0f0c801102a 0x1743e742018326)) (q (w 0x8660aa805d89ea 0x97a11ac4250bb5 0x544099426f8dbe 0x1b6405741338152) (w 0x6a407d812882a3 0x6a605382f881f7 0x9c64ab80c31241 0x103408480a70e81)))) (q (q (q (w 0x20843bc8b091ec2 0x2af416d882d0e32 0x67a13ac31f1046 0x5c4202419f81f2) (w 0x1a64018817187fe 0xefc2d0840084fb 0x20b438c88210ef2 0x38679c80e0855b)) (q (w 0x20e56082d30105 0x144422280d100e1 0x139450e40d18a1e 0xad631d86351132) (w 0x270a168c2d11df5 0xbfe00989d90a66 0x276a180c5331369 0x2762181c6c30dc2))) (q (q (w 0x275a18ac013170a 0x1444b443038606 0x29c05e8b211236 0x10cc21b8007134a) (w 0x1dcc08c81130bae 0xca443587770eea 0x29e00989d90176 0x4ac08984330bad)) (q (w 0x1d3c3a8874d000e 0xd940b680a9026a 0x21ac0ea80a7037a 0x1b1c0cb8153070a) (w 0xffc62489370556 0x2aec1818b090802 0x1c6441087790ea6 0xca41c282db105a))))))) (q (q (q (q (q (q (w 0xc544118abd161a 0x2762053c01313b2 0x142054c0130a9e 0xe1455e82db0176) (w 0x65c00989d90652 0x1b8c4e8819d1236 0x192c4ed83b912d2 0x208c1b183f3014e)) (q (w 0x2a44d2803f062a 0x192c4ed86e313a2 0x208c55e836307e6 0x246a01fc0a7062a) (w 0x27640068553028a 0x153c4d289d10026 0xfc20282af126e 0x1c6418186e313a2))) (q (q (w 0x27641948385105a 0xee44b483150026 0xfcc053864b13b6 0x18a4187403f86c6) (w 0x14627582090d02 0xb3c6f8816106f1 0x19140288693053e 0x14634a82cb09d6)) (q (w 0xb3c1bc8161061d 0x29e165829f0546 0x2a61c083a5002d 0x154c48d40bd86f2) (w 0x26d4040891a8233 0x153c2a28553134a 0x2692095c01313b2 0x283448d41358a9e)))) (q (q (q (w 0x58600989d90666 0xaea0b6c2e90a21 0x1ae44ec419d9462 0xf341cf41bd8026) (w 0x126468080f48547 0x96c12a8073001e 0x3d62aa891a80e7 0xa940c984eb001d)) (q (w 0xc0e152859085d3 0x283c1c18b7312a1 0x3c49b818d0f3e 0x25a416580a700a2) (w 0x208455e8a811ab2 0x1bec4c981bd1046 0xfb427586590aea 0x1bdc4eb89db09be))) (q (q (w 0xb2c7b540518dae 0x25a449b89511236 0xc7c19883290666 0x276c1f684df00a2) (w 0x264c00989d90dae 0x21e44c940518df6 0x29e00989d90df6 0x25fa18ac83f1566)) (q (w 0x276a190c951007e 0xc0c02843238dc6 0x12c4033405189d6 0x53c03f85d711ea) (w 0x18fc3bf8bb91bca 0x7b41048633126e 0x27544e987f50b92 0x2a0438c86bf0126))))) (q (q (q (q (w 0x20b455d8b9b1532 0x1ae441188291042 0x4c4ec89db10d6 0x58418040678d2a) (w 0x4c4ec832912a2 0x15d403386fb1326 0x1bec4c9836300a2 0x1fe37b89d680cf)) (q (w 0x270c27184e700ce 0x6244788bd907de 0x64c1db86fb0b36 0x5861ec82be80cf) (w 0x274c2e48de10b59 0xc0e6ac80930a96 0x16cc0b08969062a 0xa7437b86db13b6))) (q (q (w 0x64c033808f0542 0x15d437d8993076e 0x96c2a5406780a2 0x20845408d590606) (w 0x6240288575014e 0x1bec4c983c10b2a 0x6f2053c59713b6 0xa44526879b105a)) (q (w 0xf0405381ed0536 0x276c0c48067063e 0x264c00989d90b2e 0x2e12053c3630df6) (w 0x274c148865f1536 0x27640f682110536 0x5861b189930026 0xc3c05e825b08f9)))) (q (q (q (w 0x29c4b482cb02c2 0x165c4ed818900ce 0x276c15f89d70df6 0x180a053c6f70b2e) (w 0x332054c2cb0152 0x2cd448d80bd88e2 0x2ed44b480dd0a22 0x19c43480a71386)) (q (w 0x1b0c4bf80510b92 0x1afc4ea83010df6 0x29c4e181bd1042 0x25420b0c01313b2) (w 0xca44b489371ba6 0x4c4ec831f0662 0x1bec4c9806702c2 0x64e0ed895082c3))) (q (q (w 0x6f6434881b01a1 0x110435f89d51872 0x19c028809f0a1e 0x270c29e89a50602) (w 0x25a400989d9014e 0x5844e9865f09d2 0x1bec4c9801313b2 0x1bdc19189d70aea)) (q (w 0x19e40982ba80a3 0xe0c24b81a50099 0x1c6435f840113aa 0x1ae44ed882d01ba) (w 0x1442e381970dc6 0x1bec4c98969063e 0x21a053c01313b2 0x276437d8993063e)))))) (q (q (q (q (q (w 0x1da0b0c3830026 0x654361897f1b22 0x19c027823c80ef 0x23c410682070d02) (w 0x5841ff82a900ee 0x13ec27c80510b8a 0x27542e4882d0e32 0x25a418f86b90d7e)) (q (w 0x1bec4c980a701ba 0x2542027c01313b2 0x2c84632897f141e 0x37402780e51c16) (w 0x20843bc86e313b6 0xc7c0288a230d72 0x276437d899312d2 0x18fc09f404f8026))) (q (q (w 0xe0c0cb86cf0b8e 0x14406e8de50806 0x4c4ec8969063e 0xc8c37d8993055e) (w 0x20a44168b9b0e32 0xc7c37b89d70d72 0x276437d899312d2 0x13c03bc9370026)) (q (w 0x2fcc48d404f936a 0x1dfc76182b912a2 0x270c19186bf13aa 0x1de41db80511446) (w 0x25a418f86b91042 0x4c4ec86fb1326 0xfbc0c28416814f 0x27543678c751b22)))) (q (q (q (w 0x1b8c4ed83e90d7e 0x13c05386fb00a2 0x183403b404f936a 0xe8404a404f809e) (w 0x3cfc0e788f080ef 0x97401940958306 0x195c038804d17e2 0x20e409d8095082e)) (q (w 0x1bec301880504f6 0x824306809f00a2 0xe465585108067 0x13e407785c706c2) (w 0x824306809f011a 0x25401986ce812b 0x183403b86fb00a2 0x60c2098dcc8067))) (q (q (w 0x364420b844509f6 0x27c02886fb0066 0x68a019c2090c1a 0x25440338dd30672) (w 0x824019897f007e 0x27c37d89930c1a 0x351403381928067 0x20a454c81ed041e)) (q (w 0x4c4ec83310d72 0x2e2c3ea89d480ef 0x25649b89d712a2 0x6f430084631e39) (w 0x18fc35086590a96 0x6404f89d7168e 0x25415f80670b9a 0x20a455d8b9b00ee))))) (q (q (q (q (w 0xcc435c82af1046 0xc8c04f8033126e 0x264c00989d913ae 0x1bdc02789b50df6) (w 0x13e37186448067 0x59c06d836d0641 0x11ec4a840678d16 0x19c28b82c10862)) (q (w 0x342033c01313b2 0x29ec49b40779026 0x276c32f807700ce 0x264c327877f0dc6) (w 0x18fc00989d90df6 0x13c328804f13ae 0x3d141d1832080cf 0x264c037806b092e))) (q (q (w 0x2a46f740958df6 0x3c74349809d03d6 0xad4272851703a2 0x97446e84450f4e) (w 0x25fc5a38d91074a 0x276c36785d10d86 0x25404f86e300ee 0x1bdc02789d300ce)) (q (w 0x270a027c033136a 0x24417c83c90a3a 0x2a0406e865f09d2 0xc7c35c88210ef2) (w 0x4c4ec899312d2 0x1fc37d832300cf 0xce01989d3009e 0x12bc0888153033d)))) (q (q (q (w 0x364420082db055a 0x1c644118abd0706 0x20843bc8c65105a 0x145c2388446809f) (w 0x370a04ac06d01ae 0x144429589d308d6 0x125c04a81010792 0x31944bf80e5009e)) (q (w 0x16d4435803f1a52 0x1a5417a803300a2 0x26d43bc88231576 0x208454086bf13aa) (w 0xf0403f831f0d72 0x1bec4c9801313b2 0x13c7618950809f 0x2d1c61c40a7936a))) (q (q (w 0x13c4a880a70efe 0x3d2027c6bf13aa 0x4c4ec83a1060a 0x25a41658033134a) (w 0x1b0c4bf89b5009e 0x175c53089b4814f 0x208c55d86cf0c7e 0x29c4a883290d72)) (q (w 0x4c4ec86fb1326 0x315c39785108153 0x2b3c56d844f1386 0x13c4b480510cbe) (w 0x29644da86f713ae 0x254419486b91052 0x264c01989a5014e 0xe9400989d90df6))))))))) (q (q (q (q (q (q (q (q (w 0xce361897f0152 0xcc4e984cf0c89 0x25fc02789690da2 0xe842fc40338d86) (w 0xce0198322809f 0x175416e40a785fe 0x4c2a489d88153 0x14451189a50066)) (q (w 0x74c1c940d1814e 0x3be2a6891a81bb 0xbd4068806713a5 0x19e4ed86fb00fe) (w 0xcc0288c5701dd 0x19c4b4801313b2 0x2692019c6e3014e 0x27642a7800d1446))) (q (q (w 0x14601989d10026 0x174400c82fd057d 0x9642d6406793b6 0x246c163844d0d0a) (w 0x153c2a9800d134a 0xcc4e8801313b2 0x19e03385d10032 0x4aa03fc117126d)) (q (w 0x29e01989d10756 0xbc4176834903cd 0xbea068c395058a 0x2ff40bc40cb8196) (w 0xcac03f896881df 0x154c35c891b0632 0x29c4a8803313a2 0x191203fc01313b2)))) (q (q (q (w 0x15d429140f58dca 0x64416582648203 0x10b416985230a52 0x2a040808093076e) (w 0x29c0ae807f1042 0x69c37289db0df2 0x113c00680f5037e 0x4c4ec80330bc2)) (q (w 0x275c37289db0cbe 0x1fc00640938df2 0x6fc0498a591052 0x4c4ec803301ea) (w 0x276401989d1003e 0x7b4653407f8026 0x17241db82a306ce 0x50c12d88f08127))) (q (q (w 0x2f24169837b06f2 0x4146eb8de081eb 0x11c5ce800b01a6 0x2e2e4820906ce) (w 0x11e03f805113a5 0x2764019853913a1 0x366431940518026 0x13427584e3134a)) (q (w 0x172401989d10b5e 0xa0c118822c8203 0x14a2082c4690c02 0x2340c880f508d2) (w 0xc641f6839b0126 0x1afc4ea800b12d2 0x27644ed80a712a2 0x274c02386e50026))))) (q (q (q (q (w 0x44602889c300fe 0x20a40888b9b0201 0x2c4b483190d72 0x29c4a886bf13aa) (w 0x1444e186e513b6 0x276403f89d3008e 0x13409a41018026 0xcc4e8801313b2)) (q (w 0x3d2026c07f13a6 0x1340468187020a 0x1b0c4bf839b0126 0x172400589690632) (w 0x254408086590a96 0x276c00989d9014e 0x11c02889c30dca 0x2e34a807f13a6))) (q (q (w 0x11a42fe8a6d0c39 0x1e7c07a883d00c6 0x2341e7818d0322 0x276c34a82bf0736) (w 0x11c02889c30dca 0x2aec5c589d50b92 0x276419586b91046 0x254400589370026)) (q (w 0x13603f89d3014e 0x13ac78f8bb5012d 0x172402685af08d6 0x208c55d8b8b13aa) (w 0x24dc15f832b0d72 0x29c4a880330016 0x1b944ed801313b2 0x274c02380511386)))) (q (q (q (w 0x1be44eb400b80fe 0x23c60a400b8016 0xcc02386e50016 0x2b2400b83088017) (w 0xb1419d83dd0b3a 0x3fc2d48aee802f 0x14a2023c22b0086 0x2e144c9404d82f2)) (q (w 0x14600989d90016 0x308a031c5d111f9 0x283408c407f8cc2 0x4c4ec803313a2) (w 0x176458b8228811b 0x2744046801e8127 0x7e00989d90066 0xcc3068dfb0019))) (q (q (w 0x275409a801313b2 0x4c4ec803313a2 0xb640ab8112811b 0x14e0ed88f500a6) (w 0x1cd4029808d126d 0x208c55e86d1007e 0x7c4a8832900a2 0x4c4ec800b1326)) (q (w 0x143c4da408d90d6 0x175c21880978a8a 0x254402888231576 0x276401989d1003e) (w 0x5f42df40a78026 0x9f40ac869d0bc2 0x66c16d8d2f080a 0x29c089838f04ee)))))) (q (q (q (q (q (w 0x1cd4365808d13a6 0xcc4e8803f10d6 0x2af400589930652 0x1fb44148a591046) (w 0x14441687191056 0x2764368801f12a2 0x25c4e8408d8026 0x10c400989d90066)) (q (w 0x264c194808d14c6 0x254400989d90016 0x1b844eb408d803e 0x6043be408d811a) (w 0x3340bc82630172 0x24dc308823905a6 0x19c3818c5903b6 0x344da89a51236))) (q (q (w 0x19142a2854f0aa6 0x1444bf8823011a 0x7c4a8803f0652 0xcc4e8800b1326) (w 0x1442005c01313b2 0x9c4fc4013817a 0x9e00d8988803f 0x101441b838d048d)) (q (w 0x1002019c2210626 0x2a01fc199078a 0x97c00540518d82 0x25e2e882d080cf) (w 0x1b7c03380b70105 0x70412b4067821a 0xb4137808c8107 0x6e033801b05c6)))) (q (q (q (w 0x148c033c2a70a51 0x1ac06a83b2814f 0x31e422e8066817b 0xb404640678592) (w 0x34dc38980ec81ab 0x143c05d80d70862 0x1a54493801f0a22 0xf6444a40f592ba)) (q (w 0x1c0c2888da7019a 0x3fc5da8a9d0856 0x6c1658c571426 0x283474580f48203) (w 0x249c00f86950202 0x40635c801e81eb 0x35c16d865505dd 0x208c55e85110176))) (q (q (w 0xc7c506895d0202 0x1be44cf8927003e 0xc3a07ac0f513ee 0x49c16581cb1e3a) (w 0x3fc5da84e70856 0x3d44ba8c571426 0xdbc00f40f5924e 0xc7c5178878820b)) (q (w 0x2e606480b8821b 0x36844b9831d1339 0x1b6c60641118036 0x2ff42254119815e) (w 0xb32093c40908c2 0x4ae230845d0086 0x6c05981450811 0x4ee00d8616826b))))) (q (q (q (q (w 0x185209fc01b0c39 0x6c4f541438036 0x56600d892482af 0x26fa0b0c01b12b5) (w 0x6c4fd417d8036 0x60e00d89cc8303 0x27d20c2c01b135d 0x6c4b941878036)) (q (w 0x64600d835e831b 0x1c0a0c9c01b13e1 0x6c4ce41958036 0x68e00d887c833f) (w 0x25020d2c01b13c5 0x6c45441a78036 0x70600d8bee837b 0x387a0e5c01b19c1))) (q (q (w 0x6c72241d18036 0x81e00d8ca283d7 0x305a106c01b1d2d 0x6c432420f8036) (w 0x8b600d8a088423 0x3be2118c01b0d59 0x6c05942398036 0x8f600d84908167)) (q (w 0x9fa083c01b020d 0x6c22a42578036 0x2e60bc80b88037 0x9a0bcc0ff1bdd) (w 0x1afc0c942598d86 0x3fc1a1830a84bf 0x34c214863c84c7 0x98c14e82a50d66)))) (q (q (q (w 0x284c0c482051bde 0x2f82132c0ff18ae 0x53413981b510b2 0x51400641b58412) (w 0x9ce2b6800a84df 0x11a46f082e90a59 0x36bc18686b301a6 0x153c4a5427d8412)) (q (w 0x254c61e801b028a 0x9fe4a48333121a 0x36bc0da84210715 0x320a6c14d0c1a) (w 0x9bc00d427f84fe 0xca41968913187a 0x1594005426f84fe 0x9bc2a7898c8507))) (q (q (w 0x9be13f8329132a 0x8066bd820104c5 0x6d6022860d0369 0x532131c0ff04f9) (w 0x26420a6c209008a 0x244c13182098a7a 0x30f44a48311065a 0x3ec0a642638036)) (q (w 0x98c4c6414d808a 0x30f400d8311029a 0x2524196891304de 0x267c05084aa829b) (w 0x266410283110d7e 0x232050c01b187a 0x3cca046c02d0d8a 0x8c402842638a1e))))))) (q (q (q (q (q (q (w 0x354c18382990486 0x1140a683111b76 0x25241968913040a 0x11e2028c01b187a) (w 0x34c4c882630882 0x9bc050826500a2 0x30f44a4832d1226 0x3dc0d340518036)) (q (w 0x3de6a9801e8143 0x7a118cecf004d 0x3cec01342439d16 0x9f6625819284c7) (w 0x64a13fcf2d02f9 0x1f7c0b0429195c2 0xa6e17980268533 0x19c214ecf33033d))) (q (q (w 0x97403942a18b9a 0x26e04d87da80e7 0xea12ec2cb0c05 0x173c0b2403b8b92) (w 0x96012822882cb 0xe2030c3eb00c1 0x84071403981a6 0x5e01680168043)) (q (w 0x7a016c1350301 0x1ccc0be40e39caa 0x8a626d8506826b 0x7a01bc03700cd) (w 0x177411f40679d3a 0x60008002847f 0x2a001c0550439 0x129c0054055893e)))) (q (q (q (w 0xa9e2cf800a843b 0x2a15ac4a50015 0x163c00542bb8b1a 0xb062c9800a857f) (w 0x2a166c5a30015 0x5040054147828e 0xb462b1800a8283 0x2a0a4c1490015)) (q (w 0x15ac00542d98ace 0xb8e2ab84a88017 0x52174c5570959 0x15c00140158aae) (w 0x11dc6c8825c8007 0x11424384fb09f2 0x113c509829c80af 0x6c4a4832d1226))) (q (q (w 0x1afc15c899885df 0x1b8c6c8899f0d9e 0x113c22881c512ee 0x244c61e804504de) (w 0x7161778949065a 0x267a177c6c10505 0xbd617782f38dc6 0x121c22d84e11836)) (q (w 0x266217ec51909f2 0x35415a8891118a 0xbfc36082f285ff 0xbcc2cd82f485e7) (w 0xafa17ac9971336 0xbd44cf82ef0d82 0x10c44cb899b05e6 0x11407d800f05fa))))) (q (q (q (q (w 0xbce0c48c5685df 0x71402882ef1322 0x6c0a6826f0622 0x25241968913187a) (w 0x244c179820880a3 0x14429e898c838b 0x99402188fa8413 0x23c104899102f2)) (q (w 0x30f400d826f038a 0x26344a4832d1226 0x146414e405180a2 0x23c5cc81a0811f) (w 0x13fc5c6845b1836 0x263430880450022 0x244c02885190a7a 0x30f40a68949065a))) (q (q (w 0xaea008c26f0036 0x99462b89990d8a 0xcb448980111322 0x2524137801b187a) (w 0x6243c8800e8023 0x1a8425986a280a3 0x63418d81a6811f 0x309406a414d8b4e)) (q (w 0xb8c2e7863482f3 0x19440578c37049e 0x2adc02180770dba 0x1da0d0c0d5058e) (w 0x2adc05b8d91105e 0x5842a2894d038b 0x252c371895302f2 0x153c06a86c9128e)))) (q (q (q (w 0x5e6371895302c2 0x3f417d8db915d5 0xe1c00740fd81ca 0x54468186dd19f2) (w 0x93e60389bc8413 0x544235822f0a59 0x266a021c0430d0e 0x2340c94151999a)) (q (w 0x66c0cc8246811b 0x91e35f801e845f 0xbbe2e685cb0199 0xb62179c25f003d) (w 0xbd663488271dfa 0xbf61418ed70015 0xbfe16682a7001d 0xbb417883390c6d))) (q (q (w 0xe845ff8a0f02be 0x22c041806085e3 0x177c0e780828117 0x64c04682468107) (w 0x3be07785268603 0x9a021c0430411 0x10a46624209870a 0xc1618b81588607)) (q (w 0xb62183c6c50325 0x38540fe43098292 0xc360a0800a8617 0x6a18ac6fb0035) (w 0x151413f43178dca 0x9fe0c6831512d6 0x90c13f815d1139 0xc5c0c683690036)))))) (q (q (q (q (q (w 0x1b24361841c84ff 0x154141431592be 0xc6e0a082d8862f 0x5a4064821d0015) (w 0x3212064c14106da 0x5e464c431d82f2 0xc8406489468643 0x1dfc02f81ab063a)) (q (w 0x33ac13f83190036 0xc7613f831902f2 0x17c0d5c1ab0191 0x1b040c980270efe) (w 0xc7400d86bf0d86 0x1b24013405f8486 0x6c372805e8487 0xda4182816080bf))) (q (q (w 0x1b3a02fc05f04fe 0x6c36189470736 0xc640bc895d00be 0x154038427f84fe) (w 0xc66319864d060b 0x21bc18c85cf09f9 0xc1618286328633 0xc7612d86850c69)) (q (w 0x1b9437d81d10419 0x17e13f801b00be 0xc8610e85cf0c65 0x6e00d86f900bd) (w 0x504190886f0291 0xc8e15a828280bf 0x7aa192c6d10329 0xc940fe82a3054e)))) (q (q (q (w 0x288c006432b8d82 0x50424b866904fa 0xb6436a86bf03fa 0x148c4e4432d8d82) (w 0xcd626083030d7e 0xcd424b814103f9 0xcd636782d90506 0xcd219bccdb0505)) (q (w 0xcd636085750afe 0x9aa19cc6bf04f9 0x193c0a0830d043a 0x1b3c1958339092e) (w 0xcd40fe832d0d82 0x874151826a8657 0x193c0a0830d09c6 0xdf2135c6cf092e))) (q (q (w 0xada124c00b0492 0x8dc6ae82d30882 0xade367824905a2 0xadc15182a70019) (w 0xcac135872317ba 0x1b3c19a832d03fa 0x7f2153c6c1064a 0xa9e19282a70736)) (q (w 0x30dc25b8ee900ed 0xade2d580af058e 0x1c428881670d9d 0x9dc13a42d18cae) (w 0x9d6194882d0e32 0x31a13bc57d0315 0xb6c5aa40c78352 0xe0c3618985168e))))) (q (q (q (q (w 0x208c55e863f0d9e 0x6a637b83010d72 0x32bc00584bf0a1d 0xe845e043258a22) (w 0xcb650681108657 0x2c3ff8089168d 0x69c2878c5b05fa 0x144406c8159065e)) (q (w 0x7c360819f0622 0x2f43718d38866b 0xcbc025815901b2 0x12e0cf83110436) (w 0x35540428bf1060d 0x41c02185110286 0x35416183110092 0xcd402581a70dc2))) (q (q (w 0xbb2021ca0d065a 0x36c203404b831e 0x10c1d882c30096 0xaf2025c311065a) (w 0xcbc0ac80d9031e 0xcb4021804b034e 0x50c1224043833e 0x794070404b8092)) (q (w 0xbb417580db00e2 0xb0c1888009057a 0x672042c043065a 0xaf417580e103c6) (w 0x10c19682c30622 0x5b60b680d9810a 0x12c12082050f65 0xb0c43080490286)))) (q (q (q (w 0x101c02480d90dee 0xc44196804301c2 0x5b4042806d00de 0x12e36080668087) (w 0x250a021ca0d0085 0x3602033c99f0662 0x2adc0e040d98c26 0x10e0428a0d0086)) (q (w 0xf7c0578ddb15a1 0x962042c2c7049a 0x7c1808649168e 0x2240b440e18dc2) (w 0x125c32881b701b6 0xe841628b4700ea 0x5a412180d482d3 0x28340708301032a))) (q (q (w 0x5a6600819c81c3 0x24360805505f9 0x144406d84970742 0xc0407086e3003e) (w 0x64c370824681b7 0xbca070c08d032a 0x7a070c0e10dc6 0x108c0f4416d8d82)) (q (w 0x63e28786cf0b12 0x348a0cec4c30451 0x10c04341b78d82 0xbd4287404381b6) (w 0x195436740db85fa 0x18400a41e5832a 0xb62030c2510912 0x12820f4c00b18d2)))))))) (q (q (q (q (q (q (w 0x8a616280750ce6 0x9064c58b23139d 0x10a06dc0db0a21 0x9044ba404f809e) (w 0x22120c99f124e 0x26021804f02d2 0xb62021c6c101d9 0x13e28882bb195e)) (q (w 0xc320b4c3251b21 0x7f4120424599b6 0x240278106848f 0x9461c18d36849b) (w 0x6dc12642ed8d9e 0xbd639b898a849b 0x50c14b879d03e5 0x111c6bf8bdb0d62))) (q (q (w 0xe0c0b384d5013a 0x1240048191031e 0x41c288850f0176 0x1b040274049849a) (w 0x12400f81070287 0x7a2024c6f70012 0x41e2878511195e 0x73a0c7c009036e)) (q (w 0x3c123816905a6 0x2c16c82b50582 0x143c2888441195e 0x1de40c780490012) (w 0xdb403580768323 0x27403b406b892e 0x32bc03581670746 0x2084360819080d7)))) (q (q (q (w 0x1ac28841679cb2 0x20843bc81670482 0x63c02480091cb2 0xb4468d86ce82cf) (w 0x10a0c7cd9105a6 0x2428784310036 0x257417a899e8087 0x2ec021806b0d82)) (q (w 0x6c0b38511009e 0xb6a021c0490012 0x144405d806b0412 0x1e4c55e86bf0326) (w 0x59e0b081590c4a 0x7c0b381430305 0x6c021819f031a 0x10e37b80490012))) (q (q (w 0x10c435f81a90bad 0x6c288850f0176 0x298407140498012 0x208c55d804901c7) (w 0x126004801b0d72 0x15428888dd0199 0x1dfc6c886c10287 0x59e04a8471092e)) (q (w 0x646024804303fa 0x125c1c182e51a6d 0x35cc0634095812a 0x213469b8153019e) (w 0x89c4c58c65070a 0x25744cf8975012a 0x20b43bc87190322 0x16d428486b91042))))) (q (q (q (q (w 0x10c08780090036 0x33dc31d40498092 0x2f6c1da827918b6 0x97c0b38258812b) (w 0x1260248043003e 0x25624b877f0129 0x21a024c6f70091 0x12400d8ab71b22)) (q (w 0x1b0406d40878012 0x1dfc1854087810e 0x21c2888ab701ae 0x3852043c0430092) (w 0x125a063cab70572 0x144405d80d704a2 0x6c043895d01c6 0xbcc043c0430012))) (q (q (w 0x10c0638258819f 0x33c043801f0092 0xb6444c8e468087 0x16c417182bb1446) (w 0x1744129863b0c6a 0x2adc03880c70efe 0x143c22080cd01ae 0x1bdc02140498a22)) (q (w 0xac41bf40438dc6 0x21e165807104f6 0x1454657809d09e5 0xb2c043806f098e) (w 0x21e194801080df 0x33e0b48245092d 0x25744cf80f709e1 0x972087c1fd01c7)))) (q (q (q (w 0x34da0a9c6cf046e 0x50c47d8ceb0652 0xe0c6c886cd0886 0xcdc00582bf02a6) (w 0x316c28880bb0012 0x59e48c850f0086 0x59a0c8c2ef1769 0x3dc076404b8096)) (q (w 0x12c17e80950d82 0x143c06b843118b6 0x12e48c80090a22 0x33c3678bdd00dd) (w 0x1be00f86c102d2 0x1b3c35381431b21 0x2f1431f83010d82 0x64421881570cbe))) (q (q (w 0x1bc288850f01ae 0x60c0c3801f030a 0x12c00f804304b2 0x32bc0c7404b8012) (w 0x143c220844500d6 0x12345d4813a80d7 0x171c1818121023e 0xa0427c82bf0506)) (q (w 0xb440a98061050a 0x35c0668191031e 0x3644367806b018e 0x11042228511013e) (w 0x2ec08740618a1e 0x1444021800900c2 0x24030820d0096 0x6d2025c0430096)))))) (q (q (q (q (w 0x10bc2e9406f8686 0x9a439783d9059e 0x171c0368189013a 0x2ed40ce842719ee) (w 0x143c1e982cb00c2 0x38a030c511195e 0x2ec0b680090d82 0xf4c6558061009e)) (q (w 0x24021804b0a22 0x4fc1778372809f 0x1242fc406195ae 0xf6462b820100c2) (w 0x1444066820b19e2 0x34c1e98123001e 0x13c2878a130846 0x1b8c37b80430096))) (q (q (w 0x184a024c1eb0087 0x2c025c05f028e 0x10c19c404f80aa 0x192402a8e1480bf) (w 0x17c12d819501b2 0x12419b82cd05fe 0x194c07a405f8086 0x10c02f8061803e)) (q (w 0x10c03086c10092 0x316c17e405f8092 0x1b0402f85110a1e 0x17c1a8801e80bf) (w 0x13c6c8405f8086 0x1860ca86490d9e 0x14446c880d703c9 0x10c0064095956e)))) (q (q (w 0x18404a8106813b 0x1b0402f80430012 0x186021820700bf 0x2794030855301e9) (w 0x17e02f801f0086 0x1b0c32482ed128d 0x36c28880bb03fa 0x24021826f00be)) (w 0x18602f82590d82 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,762596454446163486473525157912),(1,13578406981847363199015),(3,1787965338231652356),(4,14295761077),(5,13557252186),(6,15034138745),(7,13825851550),(8,864790092622331961),(9,1058463022971109529),(10,734173611150237787),(11,9408686257138436579481),(13,12215287865),(14,1040437629345521833),(15,17046683768),(16,25692477869176789232009237),(17,382843905034723349),(18,3136257265096450080786),(19,12483231802),(20,905329640121639065),(21,11806208974138999431207),(22,8265096213708280242297),(23,1148547113099509926),(24,1765473183786131486),(25,435580206586457830787699883951266627551236),(26,7416460412427028340857),(27,7933059328928870998195),(28,7158160952250988773529),(29,8818602140153620512926),(30,32521712105617414939073024748662582545093570527236),(31,96718751479049958212435999),(33,15101239488),(35,9408807862024956977305),(36,117662039998656),(37,8892393622245230207066),(38,968382784556253337),(39,8892393622246438428762),(40,1013428127148654750),(41,960734562238186423153659813892),(42,129206375243866),(43,21925033667418303841316604366341754015352737808537),(46,237708971168674597677161480196),(47,139652272488635),(48,139652272488575),(49,1071986469458370723),(50,11363464596172608692259),(51,9371810772940340797497),(52,14093884489945752018975),(53,72543408395179492270866581),(55,72544072477968894795260057),(56,13691617436),(57,1058457525413044379),(58,9408897926870947217567),(59,117111478648994),(62,222656339492894),(63,13577312604388663763023),(64,7859218305040860487833),(65,70729097265500169579045018),(66,5172608730880126393372894230364333),(67,864790092622274613),(68,130306423488667),(69,76775423468534994893578399),(70,17114677368),(71,1657386792661917744),(72,4464607518426269229111),(73,3969968224714411839194638180356043738552877060),(75,1058448727910678691),(76,1040449724912836761),(77,8302003207706644914329),(78,117662039933049),(80,98967321255976),(81,11363487116369903132708),(82,13020446739),(83,968382783751086232),(84,11363685279701376868372),(85,1878015339741216787),(86,1058463023373967541),(87,140202699579566),(88,106664641708181),(89,15034122392),(90,77077691938533336736612531),(91,15772115107),(92,64986920942716722097635481),(94,828761848514060441),(99,1058463023910838425),(100,71031328720392280591245402),(101,51509674117993261667902205147517960196),(104,7121285485099551572116),(106,2089050),(110,195725620584613),(111,99517749108884),(112,15705047160),(115,909835989534859443),(116,544968543952085028),(118,76775645036595923336593464),(119,999917328266444953),(120,10256632915856673923090),(121,10256777031044749778962),(123,1144019870549000249),(124,1769956437951479812),(125,8301863596116719902856),(126,51512757423111031642626292230807552055),(128,206725232705592),(129,968380584794800279),(130,139652339761278),(132,1783467236833591300),(133,954869236425367636),(134,544971293200932902),(136,105565331324985),(137,1747458785141817348),(138,102816485245076),(139,7933005281335363051673),(140,77077691974568180398383282),(147,4706073692288103432160015514435705),(149,77076954005717243785429142),(153,1270046982769172501),(154,1693470021010243668),(155,220457316237342),(156,213860246470686),(157,131957033582760),(158,873801142919995547),(160,102814874558554),(162,67707778903700019390783641),(163,102815008776282),(164,873801142919979098),(165,217708537167902),(166,100066832949305),(168,1080992566315163712),(170,11806208975238511067165),(171,15436021862),(172,10201530392),(173,129660688624812113319378964),(174,129206912032921),(175,116558635663509),(176,12080578612),(177,9408897950511454011578),(178,1058464123825193155),(182,17046634587),(183,15101018170),(184,11806208974138999439391),(188,17114234932),(190,14228062292),(191,129660762420795607546544150),(192,15034138836),(193,14362280022),(194,13422755912),(195,16107110512),(196,123710025162926),(197,215509513912350),(198,12214796342),(201,15704457322),(202,139654084690112),(207,12885884992),(208,631421359792749116309301026978),(209,983045),(210,15033368672),(211,11275272232),(213,71031513192351460721107034),(215,1751936541212688388),(216,1540314091997552710),(217,123156108107928),(222,15034138776),(223,129206912090305),(224,15034024088),(225,1769950939722170372),(226,129206912098491),(227,100067035119783),(228,130857387475107),(229,105556941905961),(231,846779546229661850),(232,1144046262586966203),(235,117661972889721),(236,206716306726953),(239,10773132750418941878306),(240,566248636133214547722942521167604653113348),(243,94569275629730),(247,767592345856569750032133455968),(248,11216124833512066236456),(250,51509836397080758508655971240012611602),(252,11437445232199427612719),(253,10846928735012546469922),(254,1080981021040566393),(255,279803768318201326599764410372),(257,29017724957496355705962526),(263,1693482115638034538),(264,14363033752),(265,13134568215973757943826),(266,29017651170514561027768324),(267,1144030867007455301),(268,3568249913653813016475691937403954669386301444),(270,129206240960602),(272,279798025736176287515788148740),(273,51510160957727098944520668512461955076),(275,1144019870952112191),(276,77077691988064135806361773),(277,968378385771700377),(278,105565330546741),(279,240183944479044117070688296964),(280,123158725607482),(281,12027664488512367419461),(282,126043651159447278675370020),(284,927846539149631608),(286,14228717720),(287,118790096345335697382801426),(289,12483231835),(292,71635865421694332984049754),(293,2679077),(295,1080992567657341012),(299,9371981886635362418726),(300,12483289208),(303,15704514680),(305,116561655840826),(306,8670983142769429913753),(307,792376528217839109524144103450),(309,71032620109589174594003034),(311,1008911881727844409),(312,8633886957998994792469),(313,122059347935322),(314,513165915857813178208147481761662129053700),(315,14462684255185053270062),(318,128657894473834),(319,100067638714425),(321,14899822682),(323,1914091971288031279),(325,7121289989798891954336),(326,70728912771031233823850581),(327,628945780875618506605378027690),(328,1053947878135644217),(329,1396176911138742319),(330,128654135779368),(332,123157383151668),(333,123159530913850),(334,117661972824128),(336,1040449724912836771),(337,113262651236539),(339,945858733828308089343031648318),(342,13909137798541888380959),(345,64986920870658028279595144),(346,129206509461594),(347,631420755329875338892049727689),(349,123710025162842),(350,959370087005331609),(351,123710025097306),(352,123710024704090),(355,140202162643145),(356,13020602547),(359,1058448729051619482),(360,1080992567725228204),(361,13020651699),(362,1058453127299514548),(364,14899429466),(368,23576045938032805247467550),(369,927853687049044059),(371,8781690621113876734121),(372,1053955576194228315),(376,64080079044597103669428376),(377,17047568504),(383,122609976328282),(384,1917048),(386,71939794188743395593388122),(388,999905782454829146),(390,111063225049178),(394,12483739702),(395,129207516110938),(396,40047821170884990894712681814885081178),(397,122058341326938),(398,9408902456311715160239),(400,1071986469458436186),(401,129207516127322),(405,959369537316626585),(414,1144024264971591777),(422,1044962122244219075),(426,1387225787245461557),(428,7859231815839272812713),(438,1058449279075770522),(439,1144031967324389497),(440,864791195288543289),(443,11437445230550160171049),(459,8744625990132565426349),(470,123159530381337),(478,1612350795918270511),(484,63476924878059469701095522684021178423),(495,140201558532283),(499,139653413290086),(516,123159531028601),(520,116560715538516),(540,1049465722005807257),(542,11953868503918762827842),(548,9371999958209550753903),(556,12027664488512367419458),(567,1085496718316462281),(571,594269254085536595229594140808),(587,15772123292),(592,1071985919098577069),(602,23891517517),(605,126941195970631135958483012),(619,124825649582289029129912390),(628,4686017990756586233911),(634,12396644407632502292552),(640,1080978823360118984),(692,963886880973324346),(718,846777347407585433),(720,1396146674501689375),(734,1144037462735388731),(737,1878047777616207908),(762,13578415989046484197455),(763,140203236450487),(764,1917114),(773,1878036782298505236),(784,195720317820963),(786,11437553330685716389913),(787,1008922876978339894),(791,3252549),(795,11476992165),(796,6247710084803767866956607194988583),(803,8633832897761170505781),(809,1144037459111125017),(814,106115154485412),(820,1080992568865448047),(822,14093884486097931083823),(825,140203773485214),(828,131957100290205),(837,112161730027669),(838,7932973754488771240105),(853,130307900022971),(894,968380035307593881),(904,66527701696548),(907,3514709),(908,3547457),(917,15975263202939601338387),(925,3514711),(926,3383643),(927,13208440776058034642985),(930,3252503),(934,3186971),(937,3416379),(938,3416411),(940,3219749),(941,1612349146651091011),(942,71939757092571824734462118),(943,3186983),(947,3350823),(951,1148536115768615086),(956,3383607),(959,15906726044),(963,1053965472335077482),(964,3449141),(967,3547445),(970,3449143),(975,1004406083547447455),(986,132506923262133),(988,11363577186163292930067),(989,128657222787158),(990,3187015),(992,3252551),(995,8523409190180961378457),(1000,3416405),(1002,15772475570),(1004,837753101695590458),(1008,3187039),(1014,3514721),(1015,954862088324022309),(1018,1071985919434211494),(1019,3449189),(1037,1058450378587521197),(1042,14228742341),(1054,106115422937242),(1064,594278926303858354391889772680),(1067,71939757254703061325463722),(1084,206716306726967),(1142,855785096552456355),(1146,66527701671977),(1164,117661167190137),(1289,118210789040281),(1292,15033172059),(1296,3088695),(1297,127008492937417),(1298,869299194237984922),(1299,58337681405931763935813792),(1301,628946084214071732561583390922),(1302,1657454962584436784),(1305,1071985917487964323),(1309,116560313409685),(1310,1035945570160394325),(1324,3481959),(1325,2941239),(1328,1744965),(1331,23892369444),(1334,127008023060630),(1344,3383679),(1346,2924853),(1348,14429634631),(1356,3481897),(1369,3449209),(1371,14295867593),(1372,1040453574143320214),(1373,3416421),(1374,3416373),(1379,9408839380075791401135),(1382,1612358493171146790),(1383,1612358493171146822),(1386,128657088569428),(1398,129208119943349),(1407,96718235033290478719582264),(1414,11363739320698083385380),(1416,11363577191111296720925),(1417,96717644530285399425548319),(1421,195720318197837),(1423,12550840429),(1424,11437274092115052650518),(1431,196828622020711),(1432,13577312605488510672937),(1440,1053965468308594809),(1441,1612349146650828835),(1443,15839223989),(1449,3449191),(1450,1080992565509857332),(1451,1612349146650828841),(1461,131956429430987),(1474,206716306726965),(1477,1603343596931948585),(1480,23892369573),(1485,3481969),(1496,968380583385489559),(1497,13577312605488443564073),(1499,1148520721598955670),(1508,1058450378654703779),(1512,11437274092115052650534),(1518,131957302050973),(1525,8560329699926614810820),(1550,88255385108873683681992741),(1552,954870333856481429),(1556,819747501359702073),(1563,9408902456310104449197),(1566,864790095776915513),(1575,13577312605486631624745),(1584,1693459025088544889),(1586,11437274093764252966934),(1589,13134590733973505613865),(1590,10256777031044749778965),(1591,1657386792662081613),(1592,10921224623563372568612),(1594,1062978720179380399),(1595,11363577187812761837597),(1596,999917328266600627),(1620,544992183921860649),(1623,98966449619093),(1631,15772082339),(1640,1080994218401947820),(1641,67706930276892741375017096),(1646,1144024264971591765),(1666,1008922877649428544),(1668,15033426016),(1672,71637488735172821102379162),(1684,195720653479981),(1685,1008928924963709084),(1690,14093884491595019575358),(1698,89464679908407982143356964),(1703,544996034964029478),(1708,14093884489946221781047),(1709,9372022455321329320094),(1710,869299194237960362),(1715,1612358492499927119),(1719,1071985919098437788),(1732,1603450795893104685),(1733,123153826127957),(1736,13691756731),(1739,13872915412714007478337),(1742,6789217068525546659901),(1783,7010587002960048496790),(1802,15839363259),(1833,131957099847792),(1841,1053958874460004458),(1852,117661166936149),(1856,6936791021115222990996),(1865,106663500800151),(1888,1144037464882528377),(1890,132506923401403),(1908,8781713157804248031390),(1915,959372836052836505),(1921,131953878622320),(1939,810731503931039785),(1943,1080981572541161584),(1946,116560715833428),(1954,15839363253),(1961,954852741670437013),(1968,11437526295343385714710),(1972,8670816490891183988889),(1976,8301940156211544694937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2156026 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4044118abd06a9 0x25744c5899f070a 0x17c030800901ee 0x1861c7811280bf) (w 0x2740de80c70119 0x12602f80430092 0x9f2009c0b70025 0x3540e080130d8a)) (q (w 0x39a009c04300be 0x214169844108ba 0x1b8406a82d105d2 0x71455b8d91058e) (w 0x4e02f80490026 0x1261de8a5b03f1 0x17e2042c13b0909 0x1384171408d8026))) (q (q (w 0x7246b7863d00da 0x172433e80d5039a 0x2c4288406d8faa 0xb542e486b500da) (w 0x234004801300be 0x1b42fb800c80db 0x18f2036c05f0086 0x1ad40e680b5165e)) (q (w 0x35455b82e30ba2 0x2ec40074095858e 0x194415b8c370a4e 0xb1c04a82e300ee) (w 0x8c403bc0d5156e 0x296406a86c91306 0x23416a86b91052 0x10c137805f013a)))) (q (q (q (w 0x236009800900da 0x68422e86850edd 0x25e40068cbf00ee 0x20a452c89830a9e) (w 0x2342fc86b91432 0x354009826f00da 0x1b24004804300be 0x4c121805f01aa)) (q (w 0xc22004c05f01aa 0xa0a009cc211ea6 0x171c262850109b2 0x1b3c00480130242) (w 0x3442009c6790742 0x75a021cf5302be 0x85c076405f8012 0x240eb82f280db))) (q (q (w 0xa1400982ea80ef 0xa0c260865701be 0xe8403b82bb168e 0x8ac1784013858a) (w 0x4e362801280ef 0x2435f80f700d9 0xbcc0048e630026 0x1b615d82828027)) (q (w 0x125a009c0130bf1 0xb6402a81411b22 0x1b0415d808d80da 0x26b42a489bc812b) (w 0x5041b6409d8012 0x8746c880710612 0x32204fc28300aa 0x31d46b786ab035a))))) (q (q (q (q (w 0x1894007891704b6 0x128404f82c1057e 0x26cc3608f350b92 0x1de432f89b90cb2) (w 0x2d615d809e8163 0x196425080b78d82 0x3cd432f89b90b92 0x2c643c88210162)) (q (w 0x3c12d83d910ad 0xb2c04f82c1057e 0x1dfc18240c78942 0x259436080c68193) (w 0x196432f89b90b92 0x8f41328932818f 0x31c79a40cd83b2 0x1b0c0b740b18162))) (q (q (w 0x2473c80b0818f 0x1a92058c013013a 0x33e08984f50442 0x34e498826512c5) (w 0x152443c81d9047a 0x36604a80c681af 0x3852058c0130162 0x51c13980550c46)) (q (w 0x36e340867f001e 0x172406d84a1013d 0x1b042ba808c81bf 0x2360048f350daa) (w 0x2acc43c80cd12c9 0x2402f808d107e 0x17602e86a2811b 0xb4c3bf828f00c5)))) (q (q (q (w 0x1cc0a081491b22 0xb641918055043a 0x1b040b7857500da 0x208454086c30daa) (w 0x23400481d701ae 0x34a046c0130162 0x2c635c88790662 0x19fc06d82c1001d)) (q (w 0x206c05b40cd8d02 0x34e00489650596 0x252c15781db18e1 0x2a644988c3d061e) (w 0xb2c13280ff0456 0x152405889631052 0xedc00480d3047a 0x24131805f0782))) (q (q (w 0x2341dd809d0026 0x242a4898e80bf 0x270202fc05f131a 0x17e004805f19ba) (w 0x3d12046c31f17a1 0xb4a04ec06d00aa 0x96c0e7863d043a 0x32400783a50282)) (q (w 0x33416082bf0942 0x1b04058c5c901be 0x61429881828193 0x336004805f02fa) (w 0x3ba205bc651016d 0x5241698379054a 0xe8c12a8147001e 0xaec16c8323043a)))))) (q (q (q (q (q (w 0x9c05b806d016a 0x7c00986c10d86 0x33a009c0cd00be 0x14cc56a405f8f96) (w 0x241b780090f76 0xfd403240b585e6 0x1de1628076816f 0x2fac00a860d03cd)) (q (w 0x334427d84c700da 0x20c142808b00e2 0x2d1c5ee83a1058a 0x10c08d8a6c802b) (w 0x2f7400a811505d6 0x561d082c5168e 0x1ae4107828d0521 0x1f043e640439376))) (q (q (w 0x10ec041c23309ea 0x175c34f8acf0bea 0x20a455d8b9b14b2 0x26ec4f380431046) (w 0x11cc2da80090d7e 0x19a4729825f0a32 0x2400980b5002a 0x356c1c04043963e)) (q (w 0xb4c7498103053e 0x6241a6852905ce 0x288c150860d0b32 0x191c4ab408b88ca) (w 0xb72066c25f0d7e 0x17fc300843904e2 0x13b45338486819f 0x1040678659189e)))) (q (q (q (w 0x76c6a2822503da 0x394c320893d055e 0x2aec55e8b9b1532 0x318461e88231052) (w 0xc040a8824f16aa 0x106232808b019a 0x11640fd87670f89 0x2b3c2fa83c9086a)) (q (w 0xa1c54087790bae 0x75455d8b9b14b2 0x353c41188291042 0x255c0438b850e22) (w 0x2b5435f899913ce 0x33410d86690a32 0x1042398e5304be 0x2400980b50086))) (q (q (w 0x15345098920819b 0x2b3c1e4844f12de 0x1de4729864113ce 0x20a44108a591502) (w 0x93c5aa80870d72 0x104066830102a2 0x4c05a80090086 0x77c12582328083)) (q (w 0xc5d985e10bea 0x6ec55d8b9b14b2 0x3b412b88231052 0x190400f86b90e22) (w 0x27b44fb844913e6 0x249c04d89748087 0x10c0338333063e 0x11cc00482d7002a))))) (q (q (q (q (w 0x7c05a85190026 0x20a00ac041133e 0x27b434f85e10bea 0x22c5cd8a590892) (w 0x3b44a188290876 0x257407b88f50d72 0x27044fb8641002a 0x1464020801f13e6)) (q (w 0x11cc2da8009016a 0x3a00ac5f90026 0x27c0e7879f057e 0x2d1c24b86510282) (w 0x5436083a1058a 0x10e0048f2e8083 0x20e00480c91371 0x28f204dc5331b2d))) (q (q (w 0x20c32f86c10162 0x20e02180150cbe 0xb84310806100c9 0x2af455d813900a6) (w 0x862029c6b91046 0xf0c15586a3011e 0x359c3ad822300a6 0x1a405889b91a9e)) (q (w 0x1de438c8d290d82 0x2aec5cd8a591502 0x208c4148821105a 0x1044a680870d72) (w 0x16d400488631366 0x10c00a801308e6 0x80c27440618106 0x1f84089405380a6)))) (q (q (q (w 0x14c33682870b16 0x1422c40539a9e 0x44c3af87bd03f6 0x1cac2018213055e) (w 0x5dc0bd81731ec2 0x14c03c83c50daa 0x353c52c85e10e32 0x1d7c1fa8638800b)) (q (w 0x13a436a8c4f0d46 0x17d426884cd0226 0x17846a7800500f6 0x1b0458880b1138e) (w 0x14cc433894f010e 0x2e6c52c8a810ef2 0x20844168abb157a 0x16d404d88231052))) (q (q (w 0x10c00a801308e6 0xa7402080610106 0x3240ab40058012 0x5400281870cbe) (w 0x14e03781a68087 0x4e407c81131635 0x23c02e40618316 0x10ec32185d680bb)) (q (w 0x2d4c28d85e080cb 0xaac336805d102e 0x2af46948b1100c2 0x176a037c0691576) (w 0xabc21882e10376 0x1a8c27d80550992 0x53c27a877f00e2 0x16d4694806100b2))))))) (q (q (q (q (q (q (w 0x15609c87cb08e6 0x2cc435080b705c1 0x1ff43c78b110226 0x1b541db881b00aa) (w 0x1a436081390a36 0x5541c6805c80ab 0x1541e182ab0056 0x1d6c111818d0596)) (q (w 0x200440a85e1159a 0x16d403787930f56 0x1b04058815708e6 0x1754350402b8346) (w 0x30416d850d07ea 0x8543a180f10f72 0x147c0328b1101f2 0x1cec40b85351a52))) (q (q (w 0x2d4c55d87d1157a 0x115c6ac8801100e 0xac2c38d351ace 0x55c03481a30b6a) (w 0x3a015c6c10162 0x81402ac5750646 0xaa41fc823b0daa 0x2b345a988170d46)) (q (w 0xb7c0e981d503f6 0x1641c780c509ea 0x4e403087650f96 0x34a4189831100fa) (w 0xa2402a866c80cb 0x2aec55e806480ab 0x28aa032c0690d82 0xafc0a4877f0b9e)))) (q (q (q (w 0x2094141800b061a 0x7b417080570372 0x20042f08acd089e 0x11cc2da800900ca) (w 0x72c18980b100d2 0x8b402280fb00aa 0x4c00a86c10622 0x37bc39d81b08017)) (q (w 0x115c11c800f100e 0x2c26585871ace 0x5640d3804501f6 0xc44193822d0396) (w 0x1b0405881570056 0x67c0d180150026 0x584004817d030e 0x72c02981588017))) (q (q (w 0xae0cf8327045a 0x8ea029c0c90029 0xd0c02280571722 0xaa415781a70422) (w 0x11cc2da8b1100ba 0x34a43c4800902fa 0x7b42f0844f0fee 0x88c0c68187159a)) (q (w 0x67c0b087951ace 0x60c5a981570eb6 0x173c01c40558346 0x74c31f80970c76) (w 0x10c441285db0bae 0x69c022805708ee 0xc4419381cb02b2 0x1540b0819f0012))))) (q (q (q (q (w 0x113c0f68223031a 0x1784566875b1ace 0x2d4c5cd805302ae 0x20fc42087f70f2a) (w 0x10c02081610016 0x68c0cf81870306 0x1600a8013000a 0x2e0888f710299)) (q (w 0x17a002c005018d 0xe609c806100b6 0x1600480050209 0x10620181f10801) (w 0x52021c1db0469 0x31c029c005012a 0x14202bc9f700ab 0x14603b83db07b2))) (q (q (w 0x1f1c02dc54d124d 0x35140f686010076 0x22c4ae894303b6 0x15c23285c915da) (w 0x1435c88291532 0x244e08013002a 0x2d1c4ae403b80a6 0x27040a78b110efe)) (q (w 0x942eb405d8012 0x9b40fb80eb0d32 0xab408682f90806 0x17401c83bf0b42) (w 0x2aec23985b50cc2 0x1de45cd8823157a 0x220441687191042 0x27b44ba83bd1382)))) (q (q (q (w 0x20a452c80570076 0x4c00a80090d72 0xd3c02d402580a6 0xb141d080dd05d6) (w 0x17600489c11576 0x17e17c80e50a51 0x190c01082db07ea 0x13342fa84530d46)) (q (w 0x1de45cd8823157a 0x17842278b431042 0x19635c882914b2 0x19401c83bf00bd) (w 0x250c02e895d1622 0x17845ab8003089e 0x25d41de802504ae 0x2aec02b84730b6a))) (q (q (w 0x29645cd8823157a 0x1ae441087791052 0x244e088810026 0x14c01d89ed000a) (w 0x96132805a8007 0x31ac0b880c30079 0x944a182af0c16 0x1444ae8b110072)) (q (w 0x11cc2da86610cc6 0x2e6c4118abd1576 0x20b438c88291532 0x270444083630d72) (w 0x284c02d402593da 0xc01285e1089e 0x14c4e0803b13da 0x1ae44148a5900ae)))))) (q (q (q (q (q (w 0x4c00a80050012 0x1fd2012c0c70007 0x31dc60e403b88ca 0xe60c580390eb2) (w 0xab407583890125 0x175c2ec80390b42 0xb640968aff04ce 0x7dc33086c90576)) (q (w 0x1964149803b13da 0x2aec02b84730b6a 0x2e6c4118753157a 0x220441687191052) (w 0x7b459082271382 0x944c5897517a2 0x1ae441087790006 0x4c00a80050012))) (q (q (w 0xec34081888073 0x1b2415d403d9572 0x27b42f0844f0a56 0x3940f68039007a) (w 0x29644ba8b2117a2 0x1ae441087791052 0x262c0098015000a 0x40a01cc003004a)) (q (w 0x1b4293821d197e 0x262c364803d8576 0x5400280390006 0x2544bb4003804a) (w 0x267c00a80050d86 0x1b0404e40038006 0x9fc00580258efe 0x54002801312ea)))) (q (q (q (w 0x249a005c003063e 0x2c06c806704ca 0xc00280150666 0xdc47b880248017) (w 0xf2008c0110222 0x2c4cf80110d82 0x4c00a80050006 0xc02a801e8007)) (q (w 0x1602282b28007 0x2b52001c6f70005 0xc0ca400b8012 0x4e0018d088023) (w 0x2e00985450015 0x1f411787810081 0x4e2a28012802b 0xc004800b1d81))) (q (q (w 0x160c00a400b85e6 0x87405240158b02 0x3644079827306da 0x4dc25785530e8e) (w 0x16042bf8583002a 0x5641687190aea 0xfc17f8383039d 0x29405c81f50632)) (q (w 0x19ac190806305a6 0x362400a86d50cb2 0x1c640fc82f906ee 0x2aec55e8a810ef2) (w 0x25344118821105a 0x26dc4b289b9026a 0xeb4059869510c6 0x60423785191d82))))) (q (q (q (q (w 0x192402580090812 0x4400587b504de 0x247608d8b0006 0x189c76083c10006) (w 0xa6a00ac0090006 0x341400a80258d86 0x5600180091d82 0x3c03882b50619)) (q (w 0xdec1bf83db04aa 0x13c16782cb1b22 0x3cd201cc6490096 0x2c00a80390012) (w 0x2476080130022 0x3b1400840138006 0x2c324804f0016 0x4c00f82590022))) (q (q (w 0x254c02189388017 0x3b02008cabb136e 0x2c00180090d82 0xbc2001c00b02da) (w 0x241d083dd002e 0x602005c2c30006 0x4e00180090dc6 0x1e1a00ac6e30005)) (q (w 0x35400480150d8a 0x32a449940178006 0x288404640399372 0xec14d81ed10f2) (w 0x604204867d15da 0x1b8c00486271a0a 0x49a01ec003002e 0x1a2c5b58e810276)))) (q (q (q (w 0xdb451984990452 0x2b1c077800f0ba2 0xb1403a86730232 0x102405986e10742) (w 0x2400b86e30302 0x100201fc03d0006 0x65c0778c791b3a 0x11466981290b56)) (q (w 0x151401c4041869e 0x2c84072804103de 0x1c6401f829b0772 0x21e4410882d0ef2) (w 0x60420480b3007a 0x1b8c6828627063e 0x102201cc0090006 0x4c00a80b3008e))) (q (q (w 0x4e00180090072 0x2c121403981c2 0xf62bc82768017 0x35bc243811d0179) (w 0x14a40e38b6b104a 0x119404c803b02c6 0x1b84576867d0b92 0x150c0c281810166)) (q (w 0xc01c86e3034a 0xee009800902fa 0x2dac4128f690109 0x3bc0078a3308c2) (w 0x1d43398119158e 0x2cc37083a1058a 0x6942a181850302 0x5f400180390dc6)))))))) (q (q (q (q (q (q (q (w 0x90c01d80130012 0xe6009800301aa 0xe4001800b01a9 0xe34051400b8026) (w 0xff413a401383ba 0x3f4294403987f6 0x1dba01dc5c908ca 0x25c05285cf063a)) (q (w 0x10f400385db03a6 0x18fc227845303da 0xc403f84d70bc6 0x3a003c62f0066) (w 0x14a423083df0eba 0x43415480e503da 0xefc589817f0ce6 0x424000800702d6))) (q (q (w 0x16ec2dc857101f2 0x12d42ae855b0ab2 0x20ac410847301aa 0x1c644148a591736) (w 0x2af455d8d29105a 0x1a8a003c8791046 0xf401885bf0072 0x1fb44148b9b01f2)) (q (w 0x2142019c1ff1056 0x25c052845d02ca 0x1f0422c85e503da 0x10c4219823f008a) (w 0xc40e987ef0296 0x31bc38885f50bae 0x146401984af0c86 0x2e6c4db886308e6)))) (q (q (q (w 0x2aec694882914b2 0x1de40fc8823137a 0x242018c8791042 0x319434d80e51512) (w 0x6641df8b130b7e 0x20843bc80d50afa 0x20b438c882b0fda 0x34ac002403390f2)) (q (w 0xbec0f6809701de 0x70c3a2841b18da 0x2ec28c818b0296 0x15e427785be800b) (w 0x74c3f780bf000a 0xe3c00080e905b6 0xc402c814f0336 0x35420880070066))) (q (q (w 0x1fb44db8863075a 0x26f455d8d291056 0x26e40fc8823157a 0x2cc0c084090076) (w 0x20843bc826f02f2 0x668286e110f2 0x189c00085451431 0xc06a8009002e)) (q (w 0x2eda000c00b002a 0x2c346a2829b03da 0x15143f78933137a 0x20a455e8a990022) (w 0x1b8407f86b91046 0x2cc0c08d05005a 0x5e4004826f0002 0x600a80030016))))) (q (q (q (q (w 0x166948a850025 0xc02003c1db0b85 0x1dac10f81ed005e 0x69c0ed82af000e) (w 0x67c015809908ca 0x460c38543030a 0x8c07581310155 0x2aec2ec85d70426)) (q (w 0x173c227804c8027 0x2bc5a9831d0bc2 0x18c58980ef0f5a 0x4c31f86970d3a) (w 0x15f40cc86730b7e 0x2c4406a856f02d6 0x12542b04017957a 0xb6c0ea81330042))) (q (q (w 0x28ec09240238146 0x96c632837d01ca 0x3bc40b80af0f2a 0xff41fb8bc90d46) (w 0xae0cb81790706 0x190c089874d0045 0xac16d80c10426 0x15e433085bf07be)) (q (w 0x5c03081ff0996 0x2aec69487550ade 0x1b2455e8b110092 0x158200bc0d502f2) (w 0x7dc0d785e1083e 0x44c34c817501d6 0x4c58982f905ee 0x1d542b7857d077e)))) (q (q (q (w 0x1432009cabd1622 0x31bc22980210152 0x19842fa85e11686 0x2e6c38c801300c2) (w 0x1fac3f8879516a6 0x9c02280170fd2 0x1c58886c9034e 0x6c36280490326)) (q (w 0x3542b781a3031a 0x1f440be8543030a 0x5e455d8d29157a 0x10c0d3400782ae) (w 0x5e455d8007028a 0x6140c080b3033e 0x1e0d2817d0a86 0x124c0608c6d0195))) (q (q (w 0x1c5c21d84bb0a1a 0x1fdc07c81130e8a 0x62c09c814b0ff6 0x4e2b7806103fe) (w 0x107c3f9873d0ac1 0x3ac2f081e10426 0xbe434d869d02ea 0x6641df8b130b7e)) (q (w 0x1eac3c9856f0afa 0x17a00bc8010fce 0x178435183fb089e 0x4c2bc86610b7e) (w 0x15bc0d1801703fe 0x20043f3879301aa 0x160028049102a 0x16fc34e869b03c1)))))) (q (q (q (q (q (w 0x14342af812f086a 0x10143c6871702b6 0x66c062838f1622 0x5e40c6801b000a) (w 0x55c06a856f0346 0x14a2002c7e70f56 0xabc10f81ed0256 0x3fc0d381cb03b6)) (q (w 0x1c3b58005028a 0x67c0bc81870022 0x14bc2a381810166 0x6940be8543030a) (w 0x2400a80010dc2 0x1bec000c0030016 0x1679380a08007 0x1b04135831b092d))) (q (q (w 0x1442003c0010736 0xdc1ac400980d6 0x7f2005c001156e 0x704006800b0012) (w 0x11a405340098006 0xb4c1518d5c8017 0xc3410e82b50c56 0x41cd86cf092e)) (q (w 0x4e36185688023 0x2600480030165 0x289440d815f01a1 0x2ca00ac001058a) (w 0xc5a08003000e 0x5e3ec8980800f 0x1c0fe40218b7a 0x1ad400582c88047)))) (q (q (q (w 0x1cfc1f3400b8b92 0x2964361892d0016 0x4c61486b91052 0xc00380210046) (w 0x3c0c00383150012 0x1e00385f9000e 0x26000839b0355 0x1b04004877f03a1)) (q (w 0xe5a004c003000e 0x143c044844105a6 0x153c5ee82491356 0xa9c36786bf076e) (w 0x2e000839b0006 0x1b0400585450215 0x20845408d090002 0x2400d80030d72))) (q (q (w 0xd477b84088017 0xc000800b0027 0x23d44ab400b800e 0xa5436786bf0c7e) (w 0x2c00980010736 0x2400380030002 0x1c01281fd000f 0x6fc00040078006)) (q (w 0x6fc220813c8013 0xe6c5e484970a2a 0x2e000883d0796 0x19a41548a2d03a1) (w 0xe6c19f801d0832 0x2482009c0010796 0xa5414c85531716 0x20a455d8b9b0026))))) (q (q (q (q (w 0x34240d986b91046 0x441e8caf0016 0x2462009c003000e 0x195c3468515088a) (w 0x289c13081d10032 0x4c18880050516 0x32bc0d98d5d0016 0xe6c1e5883d0596)) (q (w 0x7f400380030002 0x18cc2758316800b 0x3c3bf80710b9e 0x2e0a381410292) (w 0xa2c51388ed04c1 0x20f416581b31aba 0x419f839b0796 0x14059400f8bf2))) (q (q (w 0x1cc00540058006 0x2f2440d8d5d04b6 0xe6c1e5883d0596 0x7f4005c6c10002) (w 0x2c14d4013800e 0x1b0c0098003000e 0x437e800c8017 0x17e400280070006)) (q (w 0x2b400a40058016 0x78c00b80010796 0x3572009c0010cba 0x5c00ac0010796) (w 0xb0c00180130c6e 0x1c00080050cba 0x167424b40138d86 0x4c00380010756)))) (q (q (q (w 0xc0074013800a 0x17e2007c0070026 0x3c00ac637002a 0x1416180010cba) (w 0x52007c013000e 0xb0c00184090052 0x3c15e80130cba 0x400283ab000e)) (q (w 0x140058e52800b 0x140018652800b 0x2e0028927000f 0x2c760815d0001) (w 0x3b02007c0050006 0x6c00780ed14c2 0x2a007c0050006 0x32009c00102ba))) (q (q (w 0x23d44a1833d022e 0x400989f30c82 0x27dc4ae800313ca 0x3b04005800f000a) (w 0x17e2005c0050006 0xd2c040832b0012 0x2c1d58007124e 0xc76080050002)) (q (w 0x1b940004003800a 0x4412c40038006 0x4372801f0d82 0x1b9417940058006) (w 0xe0018001000a 0x186f90001 0x0 0x0))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h50 h52 h58 h59 h61 h64 h105 h110 h114 h122 h123 h126 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2156026 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R u1 Z6 1),(R u1 Z6 1)⟩,Z926,(R Z1610 u64 64),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z302 71),Z3937,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1099 70),Z1837,Z2845⟩,⟨⟨Z513,Z4008,Z513,Z513⟩,Z1360,Z2060,(R u128 Z3310 128)⟩,⟨⟨(R u71 Z714 71),Z4082,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1480 u125 125),Z2390,Z3550⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3858,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z975 u52 52),(R (R Z1661 u41 41) u49 49),(R Z2723 u49 49)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3954,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1153 71),Z1889,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z565,Z4027,Z565,Z565⟩,Z1384,Z2214,Z3372⟩,⟨⟨Z766,Z4102,Z766,Z766⟩,(R u126 Z1514 126),Z2420,Z3599⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,Z1001,Z1721,(R u50 Z2754 50)⟩,⟨⟨Z431,Z3972,Z431,Z431⟩,Z1215,(R u70 Z1941 70),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z616,Z4045,Z616,Z616⟩,Z1407,(R u44 Z2233 44),Z3415⟩,⟨⟨(R u65 Z824 65),Z4122,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1541,(R u128 Z2469 128),Z3645⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3916,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1053 u69 69),Z1777,Z2812⟩,⟨⟨Z472,Z3990,Z472,Z472⟩,(R Z1295 u58 58),(R u71 Z1997 71),(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨(R u70 Z667 70),Z4064,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1426,(R Z2298 u41 41),Z3500⟩,⟨⟨Z872,Z4143,Z872,Z872⟩,Z1576,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,Z933,(R u128 Z1617 128),Z2681⟩,⟨⟨(R u71 Z310 71),Z3942,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1110,Z1848,Z2850⟩,⟨⟨Z522,Z4014,Z522,Z522⟩,(R Z1371 u123 123),Z2117,Z3319⟩,⟨⟨(R u71 Z723 71),Z4087,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1484,Z2401,Z3566⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3862,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z980,(R u65 Z1679 65),Z2733⟩,⟨⟨(R u1 Z373 1),Z3958,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1163,(R Z1900 u69 69),(R u128 Z2896 128)⟩,⟨⟨(R Z578 u108 108),Z4032,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1388,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3378⟩,⟨⟨Z772,Z4107,Z772,Z772⟩,Z1519,Z2425,Z3614⟩⟩,⟨⟨⟨Z189,Z3898,Z189,Z189⟩,(R Z1025 u5 5),(R Z1743 u114 114),(R u126 Z2781 126)⟩,⟨⟨Z448,Z3978,Z448,Z448⟩,(R u121 Z1252 121),(R Z1952 u110 110),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z625,Z4050,Z625,Z625⟩,Z1412,(R u44 Z2237 44),Z3434⟩,⟨⟨(R u65 Z832 65),Z4127,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1552,(R u121 Z2525 121),Z3680⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3920,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1063 6),Z1786,Z2817⟩,⟨⟨Z484,Z3994,Z484,Z484⟩,Z1312,(R u71 Z2003 71),(R u128 Z3296 128)⟩,⟨⟨(R Z682 u110 110),Z4068,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1457,(R (R Z2326 u110 110) u125 125),Z3508⟩,⟨⟨(R Z896 u114 114),Z4154,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1582,Z2621,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,Z942,(R u128 Z1626 128),Z2692⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3946,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1129 7),Z1852,Z2856⟩,⟨⟨Z528,Z4018,Z528,Z528⟩,Z1375,(R (R (R (R Z2166 u105 105) u108 108) u110 110) u122 122),Z3331⟩,⟨⟨(R u71 Z730 71),Z4092,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1505 u62 62),Z2411,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z986,Z1693,Z2745⟩,⟨⟨(R u65 Z402 65),Z3962,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1184,(R u6 Z1918 6),Z2908⟩,⟨⟨Z593,Z4036,Z593,Z593⟩,Z1393,(R u44 Z2225 44),Z3385⟩,⟨⟨Z786,Z4112,Z786,Z786⟩,(R u126 Z1525 126),Z2433,Z3619⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3904,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1035,Z1754,(R u126 Z2788 126)⟩,⟨⟨Z454,Z3982,Z454,Z454⟩,(R u121 Z1260 121),(R u7 Z1976 7),Z3211⟩,⟨⟨(R u6 Z638 6),Z4054,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1416,(R u44 Z2241 44),Z3446⟩,⟨⟨Z840,Z4132,Z840,Z840⟩,Z1564,(R u121 Z2532 121),Z3708⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3924,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1074 6),Z1798,Z2835⟩,⟨⟨Z495,Z3998,Z495,Z495⟩,(R Z1320 u122 122),Z2025,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨(R u7 Z694 7),Z4073,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1465,Z2333,Z3515⟩,⟨⟨Z903,Z4159,Z903,Z903⟩,Z1586,Z2627,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3829,(R u65 Z33 65),(R u65 Z33 65)⟩,Z950,Z1634,(R Z2696 u114 114)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3950,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1144 71),Z1881,Z2863⟩,⟨⟨Z554,Z4022,Z554,Z554⟩,Z1379,Z2170,Z3339⟩,⟨⟨Z749,Z4097,Z749,Z749⟩,Z1510,Z2415,Z3578⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z996,(R u50 Z1707 50),(R Z2750 u125 125)⟩,⟨⟨(R Z417 u105 105),Z3968,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1200,(R u6 Z1925 6),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z609,Z4040,Z609,Z609⟩,Z1403,(R u44 Z2229 44),Z3401⟩,⟨⟨Z792,Z4117,Z792,Z792⟩,Z1535,(R u44 Z2446 44),Z3635⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3910,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1043,Z1768,Z2806⟩,⟨⟨Z463,Z3986,Z463,Z463⟩,(R (R Z1291 u25 25) u58 58),(R u71 Z1988 71),(R u128 Z3246 128)⟩,⟨⟨(R u6 Z651 6),Z4059,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1420,(R u61 Z2279 61),Z3489⟩,⟨⟨(R u50 Z858 50),Z4137,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1571,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3722⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3930,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1091 70),Z1828,Z2839⟩,⟨⟨Z504,Z4004,Z504,Z504⟩,(R (R Z1345 u25 25) u59 59),Z2042,(R u128 (R u126 Z3305 126) 128)⟩,⟨⟨(R u7 Z703 7),Z4078,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1476 u125 125),Z2384,Z3525⟩,⟨⟨Z916,Z4166,Z916,Z916⟩,Z1592,(R Z2641 u123 123),Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R u1 Z15 1),(R u1 Z15 1)⟩,Z928,(R Z1612 u64 64),Z2678⟩,⟨⟨(R u71 Z303 71),Z3938,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1100 70),Z1841,Z2846⟩,⟨⟨Z516,Z4009,Z516,Z516⟩,Z1362,Z2061,(R u128 Z3315 128)⟩,⟨⟨(R u71 Z717 71),Z4084,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,Z2392,Z3551⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3859,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z976 u52 52),(R u65 Z1670 65),Z2729⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3955,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1155 71),Z1890,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z574,Z4028,Z574,Z574⟩,Z1385,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3373⟩,⟨⟨Z768,Z4103,Z768,Z768⟩,(R u126 Z1516 126),Z2421,Z3602⟩⟩,⟨⟨⟨Z163,Z3886,Z163,Z163⟩,Z1002,Z1724,(R u50 Z2765 50)⟩,⟨⟨Z437,Z3973,Z437,Z437⟩,(R u121 Z1246 121),(R u70 Z1944 70),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z618,Z4047,Z618,Z618⟩,Z1409,(R u44 Z2234 44),Z3424⟩,⟨⟨(R u65 Z826 65),Z4123,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1543,(R u128 Z2471 128),Z3649⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3917,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1055 u69 69),Z1778,Z2813⟩,⟨⟨Z473,Z3991,Z473,Z473⟩,Z1301,(R u71 Z1999 71),(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨(R u70 Z670 70),Z4065,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,Z2317,Z3501⟩,⟨⟨Z873,Z4144,Z873,Z873⟩,Z1578,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R u65 Z22 65),(R u65 Z22 65)⟩,Z935,(R u128 Z1620 128),Z2682⟩,⟨⟨(R u71 Z311 71),Z3943,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1116 7),(R Z1849 u108 108),Z2853⟩,⟨⟨Z524,Z4015,Z524,Z524⟩,(R Z1372 u123 123),(R u44 Z2132 44),Z3320⟩,⟨⟨(R u71 Z726 71),Z4089,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,Z2404,Z3568⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3863,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z981,(R u65 Z1682 65),Z2736⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3959,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1172,(R Z1901 u69 69),(R u128 Z2899 128)⟩,⟨⟨(R Z579 u108 108),Z4033,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1390,(R (R Z2221 u108 108) u123 123),Z3380⟩,⟨⟨Z777,Z4108,Z777,Z777⟩,(R u126 Z1520 126),Z2427,Z3615⟩⟩,⟨⟨⟨Z190,Z3900,Z190,Z190⟩,(R Z1027 u5 5),(R Z1744 u114 114),Z2782⟩,⟨⟨Z450,Z3979,Z450,Z450⟩,(R u121 Z1255 121),Z1958,(R (R u61 Z3129 61) u62 62)⟩,⟨⟨(R Z627 u69 69),Z4051,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1413,(R u44 Z2238 44),Z3437⟩,⟨⟨(R u65 Z834 65),Z4128,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1561,(R u121 Z2528 121),Z3689⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3921,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1069 6),Z1789,Z2823⟩,⟨⟨Z486,Z3995,Z486,Z486⟩,(R Z1317 u122 122),(R u71 Z2004 71),(R u128 Z3298 128)⟩,⟨⟨Z686,Z4069,Z686,Z686⟩,Z1459,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3509⟩,⟨⟨(R Z897 u114 114),Z4155,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1583,Z2623,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,Z945,(R u128 Z1628 128),Z2693⟩,⟨⟨Z315,Z3947,Z315,Z315⟩,(R u7 Z1130 7),Z1857,Z2857⟩,⟨⟨Z529,Z4019,Z529,Z529⟩,Z1376,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3333⟩,⟨⟨(R u71 Z732 71),Z4093,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1506 u62 62),Z2412,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3867,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z990,(R u50 Z1699 50),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z405 65),Z3963,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1186,(R u6 Z1921 6),(R u121 Z2943 121)⟩,⟨⟨(R Z601 u5 5),Z4037,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1394,(R u44 Z2226 44),Z3386⟩,⟨⟨Z787,Z4113,Z787,Z787⟩,(R u126 Z1526 126),Z2434,Z3620⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3906,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1037,Z1758,(R u126 Z2793 126)⟩,⟨⟨Z457,Z3983,Z457,Z457⟩,(R u121 Z1261 121),(R u7 Z1977 7),(R u61 Z3226 61)⟩,⟨⟨(R u6 Z644 6),Z4055,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1417,(R u44 Z2242 44),Z3456⟩,⟨⟨Z845,Z4134,Z845,Z845⟩,Z1565,(R Z2537 u114 114),Z3713⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3927,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1077 6),Z1799,Z2836⟩,⟨⟨Z496,Z3999,Z496,Z496⟩,(R Z1321 u122 122),Z2028,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨(R u7 Z695 7),Z4074,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1466,(R Z2353 u62 62),Z3517⟩,⟨⟨Z905,Z4161,Z905,Z905⟩,Z1587,Z2632,Z3775⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3830,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z951,Z1640,(R Z2697 u114 114)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3951,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1148 71),Z1883,Z2869⟩,⟨⟨Z556,Z4023,Z556,Z556⟩,Z1380,(R u44 Z2175 44),Z3341⟩,⟨⟨Z755,Z4098,Z755,Z755⟩,(R u126 Z1511 126),Z2416,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z998,(R u50 Z1710 50),(R Z2751 u125 125)⟩,⟨⟨Z421,Z3969,Z421,Z421⟩,Z1207,Z1926,(R u128 Z3096 128)⟩,⟨⟨Z610,Z4042,Z610,Z610⟩,Z1404,(R u44 Z2230 44),Z3403⟩,⟨⟨(R u1 Z795 1),Z4118,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1538,(R u44 Z2448 44),Z3641⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3911,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1045,Z1773,Z2807⟩,⟨⟨Z466,Z3987,Z466,Z466⟩,(R (R Z1292 u25 25) u58 58),(R u71 Z1991 71),(R u128 Z3247 128)⟩,⟨⟨Z656,Z4060,Z656,Z656⟩,Z1421,(R u61 Z2284 61),Z3491⟩,⟨⟨(R u50 Z860 50),Z4139,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1572,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3733⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3932,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1093 70),Z1829,Z2841⟩,⟨⟨Z506,Z4005,Z506,Z506⟩,(R (R Z1346 u25 25) u59 59),Z2048,(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨(R u7 Z704 7),Z4079,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1477 u125 125),Z2385,Z3545⟩,⟨Z919,Z1595,(R Z2642 u123 123),Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3789,(R u1 Z17 1),(R u1 Z17 1)⟩,Z929,(R Z1613 u64 64),Z2679⟩,⟨⟨(R u71 Z308 71),Z3940,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1102 70),(R Z1846 u108 108),Z2847⟩,⟨⟨Z519,Z4010,Z519,Z519⟩,Z1365,Z2062,Z3317⟩,⟨⟨(R u71 Z720 71),Z4085,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1482,Z2394,Z3563⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3860,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z977 u52 52),(R u65 Z1673 65),Z2730⟩,⟨⟨Z368,Z3956,Z368,Z368⟩,(R u71 Z1156 71),Z1892,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z575 u108 108),Z4029,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1386,(R (R Z2218 u105 105) u108 108),Z3375⟩,⟨⟨Z769,Z4104,Z769,Z769⟩,(R u126 Z1517 126),Z2422,Z3603⟩⟩,⟨⟨⟨Z187,Z3896,Z187,Z187⟩,Z1003,Z1730,(R u50 Z2766 50)⟩,⟨⟨Z440,Z3974,Z440,Z440⟩,(R u121 Z1249 121),(R u70 Z1947 70),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z619,Z4048,Z619,Z619⟩,Z1410,(R u44 Z2235 44),Z3425⟩,⟨⟨(R u65 Z828 65),Z4124,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1544,(R u128 Z2481 128),Z3651⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3918,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1057,Z1780,Z2814⟩,⟨⟨Z474,Z3992,Z474,Z474⟩,Z1303,(R u71 Z2000 71),(R u128 (R u126 Z3294 126) 128)⟩,⟨⟨(R u70 Z673 70),Z4066,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1449 u25 25),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3505⟩,⟨⟨Z882,Z4146,Z882,Z882⟩,Z1579,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,Z937,(R u128 Z1622 128),Z2683⟩,⟨⟨(R u71 Z312 71),Z3944,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1120 7),(R Z1850 u108 108),Z2854⟩,⟨⟨Z526,Z4016,Z526,Z526⟩,(R Z1373 u123 123),(R (R Z2142 u41 41) u58 58),Z3321⟩,⟨⟨(R u71 Z727 71),Z4090,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1492,Z2409,Z3569⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3864,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z984,(R u65 Z1685 65),Z2738⟩,⟨⟨(R u65 Z396 65),Z3960,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1178,(R Z1902 u69 69),(R u128 Z2902 128)⟩,⟨⟨Z580,Z4034,Z580,Z580⟩,Z1391,(R (R Z2222 u105 105) u123 123),Z3382⟩,⟨⟨Z778,Z4109,Z778,Z778⟩,(R u126 Z1522 126),Z2430,Z3616⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3901,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1032,(R Z1745 u114 114),Z2783⟩,⟨⟨Z451,Z3980,Z451,Z451⟩,(R u121 Z1257 121),(R u7 Z1965 7),(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨(R Z628 u69 69),Z4052,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1414,(R u44 Z2239 44),Z3441⟩,⟨⟨(R u65 Z835 65),Z4129,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1562,(R u121 Z2529 121),Z3691⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3922,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1071 6),Z1794,Z2824⟩,⟨⟨Z490,Z3996,Z490,Z490⟩,(R Z1318 u122 122),Z2011,(R u128 Z3299 128)⟩,⟨⟨(R u7 Z688 7),Z4071,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1460,(R (R Z2328 u105 105) u125 125),Z3510⟩,⟨⟨Z898,Z4157,Z898,Z898⟩,Z1584,Z2624,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,Z947,(R u128 Z1629 128),(R Z2694 u114 114)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3948,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1139 71),Z1863,Z2859⟩,⟨⟨(R u44 Z534 44),Z4020,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1377,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3335⟩,⟨⟨Z735,Z4094,Z735,Z735⟩,Z1508,Z2413,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z993,(R u50 Z1701 50),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z408 65),Z3964,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1194,(R u6 Z1923 6),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z602 u5 5),Z4038,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1395,(R u44 Z2227 44),Z3388⟩,⟨⟨Z789,Z4114,Z789,Z789⟩,Z1528,Z2435,Z3623⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3907,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1039,Z1760,(R u126 Z2794 126)⟩,⟨⟨Z459,Z3984,Z459,Z459⟩,Z1263,(R u7 Z1978 7),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4057,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1418,(R u44 Z2243 44),Z3465⟩,⟨⟨(R u50 Z854 50),Z4135,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1566,(R u50 Z2560 50),Z3716⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3928,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1086 70),Z1800,Z2837⟩,⟨⟨Z501,Z4000,Z501,Z501⟩,Z1322,Z2033,(R u128 (R u126 Z3303 126) 128)⟩,⟨⟨(R u7 Z697 7),Z4076,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1468,Z2382,Z3521⟩,⟨⟨Z907,Z4162,Z907,Z907⟩,Z1589,Z2636,Z3776⟩⟩⟩,⟨⟨⟨⟨Z35,Z3832,Z35,Z35⟩,Z952,(R u1 Z1644 1),(R Z2699 u114 114)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3952,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1150 71),Z1884,Z2875⟩,⟨⟨Z561,Z4024,Z561,Z561⟩,Z1381,Z2188,Z3352⟩,⟨⟨Z758,Z4099,Z758,Z758⟩,Z1512,Z2418,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z999,Z1715,(R Z2752 u125 125)⟩,⟨⟨Z424,Z3970,Z424,Z424⟩,Z1212,(R u70 Z1935 70),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z612,Z4043,Z612,Z612⟩,Z1405,(R u44 Z2231 44),Z3410⟩,⟨⟨(R u1 Z798 1),Z4119,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1539,(R u44 Z2453 44),Z3642⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3912,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1048,Z1774,Z2808⟩,⟨⟨Z468,Z3988,Z468,Z468⟩,(R (R Z1293 u25 25) u58 58),(R u71 Z1993 71),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z661 70),Z4062,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1422,(R u61 Z2286 61),Z3495⟩,⟨⟨(R u50 Z863 50),Z4141,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1573,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3735⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3933,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1095 70),Z1831,Z2843⟩,⟨⟨Z507,Z4006,Z507,Z507⟩,Z1350,Z2049,(R u128 Z3307 128)⟩,⟨⟨(R u7 Z706 7),Z4080,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1478 u125 125),Z2386,Z3546⟩,⟨Z921,Z1601,(R Z2644 u123 123),Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3791,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z931,Z1614,Z2680⟩,⟨⟨(R u71 Z309 71),Z3941,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1103 70),(R Z1847 u108 108),Z2849⟩,⟨⟨Z521,Z4013,Z521,Z521⟩,(R Z1370 u123 123),Z2063,Z3318⟩,⟨⟨(R u71 Z721 71),Z4086,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1483,Z2399,Z3564⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3861,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z979,(R u65 Z1676 65),Z2732⟩,⟨⟨(R u1 Z370 1),Z3957,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1158,Z1895,(R u128 Z2890 128)⟩,⟨⟨(R Z577 u108 108),Z4031,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1387,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3376⟩,⟨⟨Z771,Z4105,Z771,Z771⟩,Z1518,Z2424,Z3613⟩⟩,⟨⟨⟨Z188,Z3897,Z188,Z188⟩,Z1004,(R Z1742 u114 114),(R Z2777 u62 62)⟩,⟨⟨Z443,Z3977,Z443,Z443⟩,(R u121 Z1251 121),(R u70 Z1950 70),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z622,Z4049,Z622,Z622⟩,Z1411,(R u44 Z2236 44),Z3427⟩,⟨⟨(R u65 Z830 65),Z4126,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1547,(R (R Z2483 u108 108) u110 110),Z3674⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3919,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1060 6),Z1783,Z2815⟩,⟨⟨Z480,Z3993,Z480,Z480⟩,Z1307,(R u71 Z2002 71),(R u128 Z3295 128)⟩,⟨⟨(R u70 Z676 70),Z4067,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1456,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3506⟩,⟨⟨(R Z894 u114 114),Z4153,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1581,(R (R Z2619 u52 52) u59 59),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,Z939,(R u128 Z1623 128),Z2690⟩,⟨⟨(R u71 Z313 71),Z3945,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1127 7),(R Z1851 u108 108),Z2855⟩,⟨⟨Z527,Z4017,Z527,Z527⟩,(R Z1374 u123 123),(R (R (R (R Z2164 u105 105) u108 108) u110 110) u122 122),Z3328⟩,⟨⟨(R u71 Z729 71),Z4091,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1493,Z2410,Z3570⟩⟩,⟨⟨⟨Z88,Z3865,Z88,Z88⟩,Z985,(R Z1687 u105 105),Z2739⟩,⟨⟨(R u65 Z399 65),Z3961,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1181,Z1905,(R u128 Z2903 128)⟩,⟨⟨Z587,Z4035,Z587,Z587⟩,Z1392,(R u44 Z2224 44),Z3384⟩,⟨⟨Z784,Z4110,Z784,Z784⟩,(R u126 Z1523 126),Z2432,Z3617⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3902,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1034,Z1746,(R u126 Z2787 126)⟩,⟨⟨Z453,Z3981,Z453,Z453⟩,(R u121 Z1258 121),(R u7 Z1967 7),(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z633,Z4053,Z633,Z633⟩,Z1415,(R u44 Z2240 44),Z3445⟩,⟨⟨(R u65 Z837 65),Z4131,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1563,(R u121 Z2531 121),Z3696⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3923,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1073 6),Z1795,Z2833⟩,⟨⟨Z493,Z3997,Z493,Z493⟩,(R Z1319 u122 122),Z2019,(R u128 Z3300 128)⟩,⟨⟨(R u7 Z691 7),Z4072,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1462,Z2330,Z3512⟩,⟨⟨Z902,Z4158,Z902,Z902⟩,Z1585,Z2626,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,Z948,(R u128 Z1633 128),(R Z2695 u114 114)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3949,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1142 71),Z1880,Z2862⟩,⟨⟨Z548,Z4021,Z548,Z548⟩,Z1378,(R (R (R Z2169 u108 108) u110 110) u122 122),Z3337⟩,⟨⟨Z739,Z4096,Z739,Z739⟩,Z1509,Z2414,Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3872,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z995,(R u50 Z1705 50),Z2749⟩,⟨⟨(R u65 Z411 65),Z3967,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1196,(R u6 Z1924 6),Z3052⟩,⟨⟨Z607,Z4039,Z607,Z607⟩,Z1402,(R u44 Z2228 44),Z3390⟩,⟨⟨Z790,Z4115,Z790,Z790⟩,Z1534,Z2444,Z3632⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3908,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1041,Z1763,(R Z2802 u114 114)⟩,⟨⟨Z460,Z3985,Z460,Z460⟩,Z1269,Z1979,(R u128 Z3245 128)⟩,⟨⟨(R u6 Z650 6),Z4058,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1419,Z2276,Z3470⟩,⟨⟨Z856,Z4136,Z856,Z856⟩,Z1567,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3721⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3929,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1089 70),(R u44 Z1801 44),Z2838⟩,⟨⟨Z503,Z4003,Z503,Z503⟩,(R (R Z1344 u25 25) u59 59),Z2038,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R u7 Z701 7),Z4077,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1471,Z2383,Z3524⟩,⟨⟨Z913,Z4164,Z913,Z913⟩,Z1590,Z2639,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3854,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z973 u52 52),(R u1 Z1653 1),Z2700⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3953,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1152 71),Z1886,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z564,Z4026,Z564,Z564⟩,Z1382,(R (R Z2196 u41 41) u59 59),Z3353⟩,⟨⟨Z761,Z4101,Z761,Z761⟩,Z1513,Z2419,Z3598⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3883,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1000,Z1720,Z2753⟩,⟨⟨Z427,Z3971,Z427,Z427⟩,Z1213,(R u70 Z1938 70),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z613,Z4044,Z613,Z613⟩,Z1406,(R u44 Z2232 44),Z3413⟩,⟨⟨(R u65 Z821 65),Z4120,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1540,(R Z2459 u64 64),Z3644⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3914,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1051 u69 69),Z1775,Z2811⟩,⟨⟨Z469,Z3989,Z469,Z469⟩,(R (R Z1294 u25 25) u58 58),(R u71 Z1994 71),(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨(R u70 Z664 70),Z4063,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1424,(R u61 Z2292 61),Z3498⟩,⟨⟨Z866,Z4142,Z866,Z866⟩,Z1575,Z2594,Z3749⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3934,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1097 70),Z1835,Z2844⟩,⟨⟨Z510,Z4007,Z510,Z510⟩,Z1353,Z2054,(R u128 Z3309 128)⟩,⟨⟨Z709,Z4081,Z709,Z709⟩,(R Z1479 u125 125),Z2388,Z3547⟩,⟨Z925,(R Z1609 u64 64),(R Z2645 u123 123),Z3784⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
