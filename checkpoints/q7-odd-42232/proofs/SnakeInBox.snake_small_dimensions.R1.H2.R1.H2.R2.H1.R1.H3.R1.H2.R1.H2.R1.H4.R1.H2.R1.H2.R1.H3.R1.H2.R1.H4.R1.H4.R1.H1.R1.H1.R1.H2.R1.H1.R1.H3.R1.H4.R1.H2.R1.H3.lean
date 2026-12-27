import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2473926 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 109963242962996) (lf 286739) (lf 286739)) (lf 11879702699) (lf 12544200348022960848916) (lf 141304224522429)) (node (node (lf 401425) (lf 136354475212896) (lf 401425) (lf 401425)) (lf 16711622837) (lf 123709890928845) (lf 3178801)) (node (lf 2214830101) (lf 1597507) (lf 1612349146651181094) (lf 3359083)) (node (lf 15503515811) (lf 5167996997) (lf 7584211051) (lf 15704563818))) (node (node (node (lf 565253) (lf 126456051843126) (lf 565253) (lf 565253)) (lf 3691421747) (lf 122060220711062) (lf 3187075)) (node (lf 84672462880915) (lf 8389107771) (lf 6510338079) (lf 3350935)) (node (lf 2080595991) (lf 117111478853827) (lf 136905372803273) (lf 3473779)) (node (lf 15637881009) (lf 6376005711) (lf 132507192058063) (lf 12483354682))) (node (node (node (lf 630801) (lf 117661166649416) (lf 630801) (lf 630801)) (lf 11363446580124630417428) (lf 52232909905995) (lf 3260685)) (node (lf 47832447049751) (lf 139100905971885) (lf 1004422578034032798) (lf 3178833)) (node (lf 1318945) (lf 127007083520195) (lf 13355938164155175485482) (lf 3473789)) (node (lf 1053937981860438178) (lf 62127843434573) (lf 8892402629997261095088) (lf 16643981319))) (node (node (node (lf 253959) (lf 119861129461846) (lf 253959) (lf 253959)) (lf 104465954168982) (lf 51133398294557) (lf 3244315)) (node (lf 101165808402580) (lf 4228341791) (lf 843875) (lf 3318163)) (node (lf 1351717) (lf 128107132035271) (lf 68727060930605) (lf 12214902838)) (node (lf 12685025453) (lf 5839167571) (lf 2072811) (lf 14630469649)))) (node (node (node (node (lf 1335429) (lf 123157382692916) (lf 1335429) (lf 1335429)) (lf 12819226795) (lf 14295793812) (lf 25636487230)) (node (node (lf 1450129) (lf 136354877866086) (lf 1450129) (lf 1450129)) (lf 34638710399019) (lf 139103322218653) (lf 3391797)) (node (lf 10805813403) (lf 5033746499) (lf 131407143297191) (lf 3178861)) (node (lf 100617059360931) (lf 6241755205) (lf 62129856897071) (lf 16644087928))) (node (node (node (lf 1613957) (lf 138550679928886) (lf 1613957) (lf 1613957)) (lf 3959873587) (lf 6510272585) (lf 3293443)) (node (lf 10182836931262867980292) (lf 4094074925) (lf 6376054863) (lf 3522881)) (node (lf 6375596055) (lf 954873085387358340) (lf 1117024664621465800) (lf 3375481)) (node (lf 1044936279761125512) (lf 6375989319) (lf 1080995317913600174) (lf 14228185172))) (node (node (node (lf 9887797121271134814212) (lf 128656283091016) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 103366442524820) (lf 12765570287955625000986) (lf 3211535)) (node (lf 14429642899) (lf 1135011022429913244) (lf 53332690051105) (lf 3490133)) (node (lf 123705863954589) (lf 127008023044291) (lf 68727060930667) (lf 3408255)) (node (lf 4094009387) (lf 62128917192777) (lf 811091) (lf 12080021521))) (node (node (node (lf 1302673) (lf 131955757547606) (lf 1302673) (lf 1302673)) (lf 1515577) (lf 68725987057741) (lf 3195173)) (node (lf 1269787) (lf 105015911309471) (lf 7181492323) (lf 3514795)) (node (lf 11611185315) (lf 936859236700815496) (lf 139104396091627) (lf 13422862408)) (node (lf 8707709976289488486564) (lf 6107619411) (lf 1925307) (lf 15435874321)))) (node (node (node (node (lf 1597575) (lf 136351522422836) (lf 1597575) (lf 1597575)) (lf 1450033) (lf 6376054855) (lf 141304224751857)) (node (node (lf 3422724115) (lf 138554169589866) (lf 3422724115) (lf 3422724115)) (lf 11584834534455803985946) (lf 9298167940976811278492) (lf 3424567)) (node (lf 14832378013) (lf 13624729795) (lf 1071984270166769830) (lf 3375473)) (node (lf 8486322024707295297670) (lf 14027432133) (lf 61030076833839) (lf 1187847))) (node (node (node (lf 581639) (lf 119859250413626) (lf 581639) (lf 581639)) (lf 3959840787) (lf 8120967253) (lf 3449251)) (node (lf 117110136283283) (lf 8389107741) (lf 123710025195727) (lf 3342661)) (node (lf 12819112095) (lf 56629748359235) (lf 59930565173291) (lf 3473785)) (node (lf 58827831877675) (lf 14966989007) (lf 1657386792662171696) (lf 14630838362))) (node (node (node (lf 1286277) (lf 117661971955796) (lf 1286277) (lf 1286277)) (lf 1499191) (lf 999920078253801626) (lf 3326223)) (node (lf 118209782145171) (lf 4228341815) (lf 123710025212113) (lf 3178841)) (node (lf 2617548835) (lf 8486466157489704943750) (lf 7315742797) (lf 1105925)) (node (lf 7315267629) (lf 132505178595529) (lf 2039929) (lf 12482723857))) (node (node (node (lf 1433735) (lf 126458467762266) (lf 1433735) (lf 1433735)) (lf 8120639541) (lf 105180088500219139439820828) (lf 3211559)) (node (lf 10404368998033204142098) (lf 4228358193) (lf 7315677221) (lf 3457381)) (node (lf 1368103) (lf 1663051) (lf 139104127639725) (lf 14362386518)) (node (lf 4228259887) (lf 1744981) (lf 68726792364093) (lf 16107044881)))) (node (node (node (node (lf 873787397950718084) (lf 116560447045686) (lf 873787397950718084) (lf 873787397950718084)) (lf 132503030849709) (lf 14899929286) (lf 141304157634800)) (node (lf 5570256915) (lf 1548349) (lf 6510338139) (lf 3359035)) (node (lf 1302559) (lf 5167980613) (lf 16175145191) (lf 3482023)) (node (lf 15637815463) (lf 15906480325) (lf 7449927727) (lf 12080701492))) (node (node (node (lf 1630343) (lf 131953878499386) (lf 1630343) (lf 1630343)) (lf 29140480991253) (lf 1794139) (lf 3383707)) (node (lf 117110136348821) (lf 103916399665309) (lf 122610245099727) (lf 3162443)) (node (lf 12819095703) (lf 56630687948871) (lf 58830516477995) (lf 3375485)) (node (lf 10994736874783114616866) (lf 16040714439) (lf 132507057856721) (lf 15436144742))) (node (node (node (lf 918828892453732484) (lf 128657088397396) (lf 918828892453732484) (lf 918828892453732484)) (lf 11437260579666835849238) (lf 68725987057755) (lf 3277077)) (node (lf 12416376981) (lf 516143) (lf 1153045214564941984) (lf 3490139)) (node (lf 3422871587) (lf 5436416071) (lf 8389533805) (lf 1089553)) (node (lf 11879686315) (lf 132506252353737) (lf 140754200363192) (lf 14227767313))) (node (node (node (lf 1695919) (lf 138553095848026) (lf 1695919) (lf 1695919)) (lf 1515703) (lf 123709890977949) (lf 3195179)) (node (lf 2214830107) (lf 1441185969646010400) (lf 195720318058532) (lf 3424615)) (node (lf 10846928735012479320070) (lf 12175256455500821782594) (lf 1135039063399415980) (lf 15033475168)) (node (lf 7449468971) (lf 51132995624981) (lf 17249050861) (lf 16912449553))))) (node (node (node (node (node (lf 548899) (lf 116560312827956) (lf 548899) (lf 548899)) (lf 11879702695) (lf 121510330671253) (lf 1153060608667254972)) (node (node (lf 663569) (lf 138553498501216) (lf 663569) (lf 663569)) (lf 16711622837) (lf 139103322218709) (lf 3211569)) (node (lf 6241394717) (lf 4765294659) (lf 1612345298024710182) (lf 3391851)) (node (lf 12282355879) (lf 7315497035) (lf 62129856929871) (lf 16107044869))) (node (node (node (lf 1122437) (lf 128655075131446) (lf 1122437) (lf 1122437)) (lf 3959857203) (lf 6510272597) (lf 3195139)) (node (lf 1220629) (lf 68723570860085) (lf 6376087639) (lf 3375425)) (node (lf 4228112411) (lf 117111747289283) (lf 16712081641) (lf 3506547)) (node (lf 828759099600830600) (lf 7449747535) (lf 132507192058031) (lf 13422362631))) (node (node (node (lf 368669) (lf 119860189937736) (lf 368669) (lf 368669)) (lf 11363464594523139899412) (lf 52232909905947) (lf 3293453)) (node (lf 10256777031044682629126) (lf 139100905971869) (lf 1843297) (lf 3342673)) (node (lf 6509830175) (lf 118211393167559) (lf 1071986469458493610) (lf 3539325)) (node (lf 1417261) (lf 62127843434569) (lf 9445818464107209818288) (lf 16644104312))) (node (node (node (lf 385031) (lf 123159664394326) (lf 385031) (lf 385031)) (lf 101167352037526) (lf 68725718605901) (lf 3277083)) (node (lf 101165137297544) (lf 4228309039) (lf 876643) (lf 3342687)) (node (lf 3557072931) (lf 114912455614601) (lf 8389501005) (lf 12482723845)) (node (lf 12684992677) (lf 6107603027) (lf 2072795) (lf 14630920282)))) (node (node (node (node (lf 1597573) (lf 126455917625396) (lf 1597573) (lf 1597573)) (lf 12819226791) (lf 120960574849172) (lf 25636356158)) (node (node (lf 1712273) (lf 138553901154406) (lf 1712273) (lf 1712273)) (lf 33539064422427) (lf 139103053717709) (lf 3424565)) (node (lf 10537361557) (lf 5570617411) (lf 130857454854342) (lf 3285391)) (node (lf 127005338427555) (lf 7315628109) (lf 7584211023) (lf 16912449541))) (node (node (node (lf 1105927) (lf 109963645616186) (lf 1105927) (lf 1105927)) (lf 3691405347) (lf 8120967255) (lf 3326211)) (node (lf 10182981046450943836164) (lf 4094074909) (lf 6376054815) (lf 3547567)) (node (lf 6375858207) (lf 954875284410613892) (lf 1925227) (lf 3408249)) (node (lf 1044936280432230536) (lf 7449731143) (lf 1076488969238724782) (lf 14362001415))) (node (node (node (lf 1286289) (lf 131954818023496) (lf 1286289) (lf 1286289)) (lf 101167217803412) (lf 12765570287955624935450) (lf 3244303)) (node (lf 12282224791) (lf 1135011022429847708) (lf 6510338081) (lf 3359063)) (node (lf 15100813471) (lf 127008023109831) (lf 62129722712141) (lf 3441023)) (node (lf 7315234859) (lf 101553310987325458780586000) (lf 811059) (lf 12080783412))) (node (node (node (lf 1433745) (lf 136353804124246) (lf 1433745) (lf 1433745)) (lf 3825655861) (lf 68725987057693) (lf 3227941)) (node (lf 50031738724379) (lf 105015844192430) (lf 6913024067) (lf 3375461)) (node (lf 12148056227) (lf 1044945627757707400) (lf 132507057873101) (lf 14227767301)) (node (lf 1433647) (lf 5839151123) (lf 1794235) (lf 15436226662)))) (node (node (node (node (lf 1335443) (lf 138550545711156) (lf 1335443) (lf 1335443)) (lf 7583703087) (lf 6376054807) (lf 141304224751841)) (node (node (lf 5570207763) (lf 136355548954736) (lf 5570207763) (lf 5570207763)) (lf 11584825526706189451290) (lf 9298154428528259072156) (lf 3473719)) (node (lf 12684861589) (lf 1613893) (lf 130857387475110) (lf 3408241)) (node (lf 15637733541) (lf 14832771277) (lf 7449960527) (lf 1105937))) (node (node (node (lf 1122439) (lf 123157785346106) (lf 1122439) (lf 1122439)) (lf 1482805) (lf 8120868937) (lf 3482023)) (node (lf 12147990677) (lf 68723570810925) (lf 123710025195679) (lf 3211591)) (node (lf 14966595743) (lf 56630151028807) (lf 59930564976683) (lf 3539321)) (node (lf 58827831894059) (lf 16040730831) (lf 1657386792661942320) (lf 15033171975))) (node (node (node (lf 1417373) (lf 119860995244116) (lf 1417373) (lf 1417373)) (lf 11437260579666835947558) (lf 1810525) (lf 3178773)) (node (lf 118209782210711) (lf 4228341791) (lf 141302345490653) (lf 3359067)) (node (lf 2885984291) (lf 1646665) (lf 7315742765) (lf 1089543)) (node (lf 4094009381) (lf 132506252353743) (lf 25233924152) (lf 12483436602))) (node (node (node (lf 1695879) (lf 128657491050586) (lf 1695879) (lf 1695879)) (lf 12416639157) (lf 123709890978005) (lf 3227943)) (node (lf 102815008776339) (lf 4228259873) (lf 195720318304324) (lf 3506533)) (node (lf 56628003266595) (lf 58829979623499) (lf 139104396091597) (lf 14630469637)) (node (lf 7449485359) (lf 6241820755) (lf 208915598770268) (lf 16107315312)))) (node (node (node (node (lf 1089541) (lf 117659958689846) (lf 1089541) (lf 1089541)) (lf 16174686383) (lf 14899929238) (lf 141304157634784)) (node (lf 10134659219) (lf 4094124085) (lf 53332690034719) (lf 3391803)) (node (lf 2214846491) (lf 5704851525) (lf 136904835915977) (lf 3359091)) (node (lf 15637880999) (lf 1695823) (lf 110620845065368920025317422) (lf 12214255623))) (node (node (node (lf 1646729) (lf 136351925076026) (lf 1646729) (lf 1646729)) (lf 33538661720085) (lf 51133398278219) (lf 3178765)) (node (lf 7822230220957683957892) (lf 139100906021045) (lf 122610245099679) (lf 3195211)) (node (lf 14966579351) (lf 98530627489893313900199942) (lf 13355938164705535475786) (lf 3391869)) (node (lf 96218878664867) (lf 16040845519) (lf 141303419314385) (lf 15704342535))) (node (node (node (lf 253969) (lf 131955623329876) (lf 253969) (lf 253969)) (lf 11437260579116744491030) (lf 53332555816989) (lf 3211543)) (node (lf 12416458901) (lf 516127) (lf 9445746397716005126304) (lf 3539291)) (node (lf 6644129827) (lf 5436416069) (lf 7584194637) (lf 1187973)) (node (lf 11611234469) (lf 8265082710607389065360) (lf 17181909176) (lf 14228267092))) (node (node (node (lf 927837191354318982) (lf 126458870415456) (lf 927837191354318982) (lf 927837191354318982)) (lf 16711622839) (lf 121510733455565) (lf 3244331)) (node (lf 1946378261) (lf 1441185969645944864) (lf 1892455) (lf 3457383)) (node (lf 10847144907794593103878) (lf 12175328513094859710530) (lf 1135037413930401964) (lf 15435874309)) (node (lf 4228243495) (lf 46734814781461) (lf 17249050845) (lf 16912621692))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117659824472116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819243183) (lf 14765695172) (lf 7449862207)) (node (node (lf 1187977) (lf 128658296356966) (lf 1187977) (lf 1187977)) (lf 2039993) (lf 123709890928797) (lf 3309873)) (node (lf 6241361941) (lf 5033730115) (lf 13208364209366475784230) (lf 3441003)) (node (lf 15503581351) (lf 5436448837) (lf 7584211047) (lf 16107217008))) (node (node (node (lf 1220741) (lf 131953610063926) (lf 1220741) (lf 1220741)) (lf 3557187619) (lf 5839167561) (lf 3219847)) (node (lf 46732801122323) (lf 68723570860077) (lf 6376087631) (lf 3408193)) (node (lf 6375596059) (lf 117111747322053) (lf 16175145161) (lf 3539315)) (node (lf 1044936280432230564) (lf 5302214727) (lf 131407411994831) (lf 13422878792))) (node (node (node (lf 630813) (lf 123158724870216) (lf 630813) (lf 630813)) (lf 11363464596172608667668) (lf 50033349713947) (lf 3326221)) (node (lf 10671546515) (lf 851282596235411612) (lf 6510338141) (lf 3391829)) (node (lf 6509830173) (lf 127007486189767) (lf 1941613) (lf 3359103)) (node (lf 3288703019) (lf 62127843418185) (lf 9445818464106941382832) (lf 16912449543))) (node (node (node (lf 385055) (lf 126458199326806) (lf 385055) (lf 385055)) (lf 855785096552431766) (lf 68725718605853) (lf 3178785)) (node (lf 101165808402568) (lf 4228309023) (lf 811075) (lf 3375457)) (node (lf 3557138469) (lf 128107132035269) (lf 8389500973) (lf 12483338298)) (node (lf 15906218149) (lf 5704933443) (lf 2072763) (lf 15033171985)))) (node (node (node (node (lf 1204359) (lf 128654940913716) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 120960574849172) (lf 210014103650366)) (node (node (lf 1543675923) (lf 131957099724906) (lf 1543675923) (lf 1543675923)) (lf 11584834534455804051498) (lf 139103053717661) (lf 3359031)) (node (lf 10805813397) (lf 13356277955) (lf 130857454854310) (lf 3309935)) (node (lf 127005875298467) (lf 13758980293) (lf 7584210991) (lf 16912523388))) (node (node (node (lf 188423) (lf 116560715481146) (lf 188423) (lf 188423)) (lf 3691405331) (lf 8120885321) (lf 3350935)) (node (lf 12147925139) (lf 8389107765) (lf 105784551419033653416149022) (lf 3178821)) (node (lf 10805829787) (lf 954875284611965060) (lf 61030211084363) (lf 3424633)) (node (lf 1044936280432214152) (lf 7449862223) (lf 1974385) (lf 14362402902))) (node (node (node (lf 1417361) (lf 136352864600136) (lf 1417361) (lf 1417361)) (lf 103366241058964) (lf 12765570287405265141786) (lf 3260687)) (node (lf 14429708439) (lf 1135011022027194524) (lf 6510321697) (lf 3424599)) (node (lf 15100813469) (lf 7896134315035445444742) (lf 62129722712109) (lf 3473791)) (node (lf 3288703013) (lf 114912858317001) (lf 679987) (lf 12214255633))) (node (node (node (lf 1695889) (lf 138552827412566) (lf 1695889) (lf 1695889)) (lf 66524279136309) (lf 68725718556749) (lf 3309861)) (node (lf 50031738740763) (lf 105015844192414) (lf 7181459523) (lf 3391845)) (node (lf 12148121765) (lf 1044949476249747592) (lf 132507057873069) (lf 14228168788)) (node (lf 3288719403) (lf 6107586627) (lf 138554170359994) (lf 15704342545)))) (node (node (node (node (lf 1597587) (lf 102266795671606) (lf 1597587) (lf 1597587)) (lf 7583703085) (lf 12617996332616565440534) (lf 141304224686305)) (node (node (lf 1812127763) (lf 138554572243056) (lf 1812127763) (lf 1812127763)) (lf 11584834533905444192282) (lf 9298167940976408625308) (lf 3506487)) (node (lf 14832345237) (lf 5167947843) (lf 136905372803303) (lf 3441009)) (node (lf 12416589991) (lf 15906513101) (lf 7449960495) (lf 1187975))) (node (node (node (lf 1237127) (lf 126456320278586) (lf 1237127) (lf 1237127)) (lf 33538661834789) (lf 8120967241) (lf 3514795)) (node (lf 14295474325) (lf 68723570810909) (lf 123710025162959) (lf 3227975)) (node (lf 10671579287) (lf 56630687899719) (lf 61030076801067) (lf 3187075)) (node (lf 58827831861283) (lf 13893198023) (lf 1657386792527724592) (lf 15033491552))) (node (node (node (lf 1679517) (lf 123159530176596) (lf 1679517) (lf 1679517)) (lf 11437260579666835947542) (lf 53332555817045) (lf 3195157)) (node (lf 7896026205551422750854) (lf 516155) (lf 1153045214564942032) (lf 3391835)) (node (lf 3422855203) (lf 44535120453701) (lf 68726792478797) (lf 139269)) (node (lf 7315234853) (lf 123709085556937) (lf 141303956185273) (lf 13422362641))) (node (node (node (lf 1433759) (lf 131956025983066) (lf 1433759) (lf 1433759)) (lf 12416639157) (lf 123709890977997) (lf 3309863)) (node (lf 120409073901723) (lf 4094042145) (lf 195720318304292) (lf 3359079)) (node (lf 56628540137507) (lf 58829979639883) (lf 139104396091565) (lf 14630821978)) (node (lf 3154468903) (lf 5704933445) (lf 208915598770236) (lf 16643981329)))) (node (node (node (node (lf 172037) (lf 119858981978166) (lf 172037) (lf 172037)) (lf 16174686381) (lf 14430027926) (lf 141304157569248)) (node (lf 10403094675) (lf 4094124077) (lf 6510338135) (lf 3440955)) (node (lf 4228128799) (lf 5704884293) (lf 16712016103) (lf 3391859)) (node (lf 15637733513) (lf 5436465227) (lf 132507192090855) (lf 12214919222))) (node (node (node (lf 237585) (lf 138550948364346) (lf 237585) (lf 237585)) (lf 11363464596172608782372) (lf 51133398278171) (lf 3195149)) (node (lf 1237015) (lf 139100906021037) (lf 1008928926708908190) (lf 3293515)) (node (lf 14966841503) (lf 113812943986883) (lf 13355938164705535475754) (lf 3416479)) (node (lf 129204227498147) (lf 8781650092566125297862) (lf 9445818464107210014928) (lf 16107044871))) (node (node (node (lf 385041) (lf 136353669906516) (lf 385041) (lf 385041)) (lf 105015777091751) (lf 51133398294605) (lf 3227927)) (node (lf 828750302433935496) (lf 4228341815) (lf 1153045214564843680) (lf 3277149)) (node (lf 11476967587) (lf 114912455614661) (lf 7584194605) (lf 12080021509)) (node (lf 12684992683) (lf 8855378520966094717072) (lf 16712007864) (lf 14362001425))) (node (node (node (lf 1187857) (lf 128657893703776) (lf 1187857) (lf 1187857)) (lf 16711622839) (lf 139103053766869) (lf 3260715)) (node (lf 4093878299) (lf 1441185969377509408) (lf 61029808365607) (lf 3506535)) (node (lf 11745419427) (lf 981897982156300482) (lf 1957999) (lf 15436128358)) (node (lf 7449468967) (lf 6241820741) (lf 16980484317) (lf 100067638165556))))) (node (node (node (node (node (lf 1204357) (lf 119858847760436) (lf 1204357) (lf 1204357)) (lf 16040468655) (lf 14765695124) (lf 25636487262)) (node (node (lf 1319057) (lf 131956831289446) (lf 1319057) (lf 1319057)) (lf 1531963) (lf 139103322218701) (lf 3375413)) (node (lf 6241624093) (lf 5570601027) (lf 131407277777063) (lf 3457387)) (node (lf 15503646887) (lf 6241787981) (lf 62129856897103) (lf 16643981317))) (node (node (node (lf 1351813) (lf 136351656640566) (lf 1351813) (lf 1351813)) (lf 3557187603) (lf 8120885333) (lf 3227907)) (node (lf 46732801187861) (lf 68723570860061) (lf 6376087583) (lf 3440961)) (node (lf 4228112407) (lf 918844288368394372) (lf 16712016073) (lf 3252619)) (node (lf 1044931881714614408) (lf 6375989323) (lf 131407411994799) (lf 14227767303))) (node (node (node (lf 630829) (lf 126457259802696) (lf 630829) (lf 630829)) (lf 103366442524836) (lf 12765570287955625001034) (lf 3162383)) (node (lf 12282159251) (lf 1135011022429913260) (lf 53332690051153) (lf 3424597)) (node (lf 10625756950164884652048) (lf 127008023060679) (lf 7584194667) (lf 3383707)) (node (lf 3020251173) (lf 62128917192781) (lf 9445818463007429755056) (lf 16912539772))) (node (node (node (lf 9961593105864873607174) (lf 128657222615126) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 104465886920854) (lf 68725987057749) (lf 3178789)) (node (lf 101165808386184) (lf 105015911309487) (lf 811043) (lf 3408225)) (node (lf 10773132750418740527108) (lf 128106595131529) (lf 110016824881924623630434348) (lf 13422362629)) (node (lf 15906349229) (lf 5704933395) (lf 1925339) (lf 15033573472)))) (node (node (node (node (lf 1335431) (lf 131953475846196) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 1761367) (lf 210014103650366)) (node (node (lf 1812111379) (lf 136355146301546) (lf 1812111379) (lf 1812111379)) (lf 11584834534455804051482) (lf 8265136760400524181660) (lf 3408183)) (node (lf 12684894365) (lf 13624713411) (lf 127558852591782) (lf 3342703)) (node (lf 127005875364007) (lf 14832738507) (lf 7449960551) (lf 139271))) (node (node (node (lf 319495) (lf 117660227125306) (lf 319495) (lf 319495)) (lf 3959840803) (lf 6510256201) (lf 3416479)) (node (lf 14295408787) (lf 8389107757) (lf 123710025195735) (lf 3195205)) (node (lf 10805829783) (lf 1630279) (lf 61030211084331) (lf 3449251)) (node (lf 1400875) (lf 14027448519) (lf 1657386792662171728) (lf 14630469639))) (node (node (node (lf 1679505) (lf 138551887888456) (lf 1679505) (lf 1679505)) (lf 846777897163456660) (lf 14967087323) (lf 3293455)) (node (lf 14429905047) (lf 1564735) (lf 12986944728738600452128) (lf 3490135)) (node (lf 1008894837821505680) (lf 8486430125394151096454) (lf 8389501035) (lf 3539327)) (node (lf 4094042157) (lf 123709085573321) (lf 203416228479026) (lf 12215001142))) (node (node (node (lf 1302663) (lf 123159932829786) (lf 1302663) (lf 1302663)) (lf 8120639543) (lf 68725718556701) (lf 3326245)) (node (lf 50031738707987) (lf 105015844126878) (lf 7181459491) (lf 3424613)) (node (lf 810742502000967812) (lf 1044949476249731208) (lf 139104127639757) (lf 14362001413)) (node (lf 3288719399) (lf 6107586579) (lf 2072701) (lf 15704662122)))) (node (node (node (node (lf 1597603) (lf 109963377180726) (lf 1597603) (lf 1597603)) (lf 11216124826914795126800) (lf 122609976533143) (lf 141303956250849)) (node (node (lf 5570224147) (lf 138555109113976) (lf 5570224147) (lf 5570224147)) (lf 855787295844155546) (lf 1826911) (lf 3522871)) (node (lf 14832607389) (lf 5704818755) (lf 132506789404873) (lf 3457393)) (node (lf 11879637129) (lf 14832738501) (lf 7449927759) (lf 12080021511))) (node (node (node (lf 1368199) (lf 128655343566906) (lf 1368199) (lf 1368199)) (lf 33538661834773) (lf 1549304248956272712) (lf 3547567)) (node (lf 14295670933) (lf 103916399665325) (lf 123710025162911) (lf 3342663)) (node (lf 12819095707) (lf 56630687883331) (lf 61030076604459) (lf 3219847)) (node (lf 10994520702001000833058) (lf 14966972615) (lf 141303419347177) (lf 15435874311))) (node (node (node (lf 1679533) (lf 126458065109076) (lf 1679533) (lf 1679533)) (lf 11437233557518980268054) (lf 53332555817037) (lf 3227925)) (node (lf 10134659209) (lf 516151) (lf 1013431976714698912) (lf 3440987)) (node (lf 2886000675) (lf 4899528773) (lf 68726792478765) (lf 1187845)) (node (lf 7315365933) (lf 132506252353741) (lf 17181909224) (lf 13422960712))) (node (node (node (lf 1695903) (lf 136354072559706) (lf 1695903) (lf 1695903)) (lf 136901614297269) (lf 139103322218715) (lf 3162411)) (node (lf 837756402579759250) (lf 1441185969646010416) (lf 195719646969892) (lf 3408231)) (node (lf 56628540203047) (lf 58829979607107) (lf 1135039063399416012) (lf 15033171973)) (node (lf 4228243499) (lf 5704933397) (lf 208915598639164) (lf 16644186232)))) (node (node (node (node (lf 303109) (lf 123157516910646) (lf 303109) (lf 303109)) (lf 1080961229026328720) (lf 122060220711062) (lf 3162371)) (node (lf 10403111059) (lf 4094124061) (lf 6510338127) (lf 3522875)) (node (lf 6375612447) (lf 97926090784102505085681668) (lf 15638257865) (lf 3424627)) (node (lf 15637717129) (lf 5436465223) (lf 132507192090799) (lf 12482723847))) (node (node (node (lf 368657) (lf 116561655005256) (lf 368657) (lf 368657)) (lf 11363464596172608782356) (lf 51133398212635) (lf 3244301)) (node (lf 47832446984211) (lf 139100906021021) (lf 1008928926440472734) (lf 3342667)) (node (lf 8191210140627843104918) (lf 118210990497987) (lf 13355929156955920744490) (lf 3441021)) (node (lf 129204361715875) (lf 1712209) (lf 9445818464107210014896) (lf 16107233392))) (node (node (node (lf 647185) (lf 138552693194836) (lf 647185) (lf 647185)) (lf 104465954168998) (lf 68725718605909) (lf 3195163)) (node (lf 87970997764232) (lf 4228341807) (lf 1153045214430625952) (lf 3277151)) (node (lf 93469629776035) (lf 128106595147973) (lf 68727060930637) (lf 12080685108)) (node (lf 11879686309) (lf 8855446076609906966672) (lf 140754200363192) (lf 14362484822))) (node (node (node (lf 270353) (lf 131956428636256) (lf 270353) (lf 270353)) (lf 1515701) (lf 121510733455517) (lf 3309867)) (node (lf 6241361947) (lf 1441184869865881632) (lf 1612349146651181126) (lf 3539303)) (node (lf 12282290339) (lf 1053955576194228418) (lf 62129856929895) (lf 15704342533)) (node (lf 7449600047) (lf 6241820693) (lf 16980353213) (lf 102266661453876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x217443584231101 0x10c421388629133 0x214421588549137 0x1ff244cc8991136) (w 0x206a44ec26f04e2 0x211244fc817085a 0x2102450c42b085a 0x22864508863086a)) (q (w 0x92a451c0b70811 0x2c420448a582d6 0x22a6067841c914f 0x1ca2455c27901c9) (w 0x173c2e9871b0e8e 0x1cfa457c26f115b 0x22ce2f988b18c62 0x192245ac64900cd))) (q (q (w 0x1403386230e6e 0x22e60ba8177116f 0x106245dc31b1089 0xab42fa48bd868e) (w 0x1822460c559117f 0x15bc02c48c385ba 0x1d1c346456f8ae2 0x18ea462c7290ae3)) (q (w 0x14024861f0e6a 0x187e30f8004918f 0x18f2464c57f0a01 0x192431ec0490c4a) (w 0x232e20c88988c93 0x1bc245dc8bb10a9 0x233e27988cd8c66 0x1caa468c7190df5)))) (q (q (q (w 0x235637688d38e7a 0x1c0246bc20f00f5 0x14ec380c7390e8e 0x2366271854f117e) (w 0x236e271854f0a75 0x237627185470a79 0x1ab246bc3b911ad 0x6da46fc6b90e6a)) (q (w 0x139400248e183da 0x173a312c6250c46 0x138427a48e387c6 0x239e18d84f691cb) (w 0x19f2474c7470de9 0x175a33ec6630e16 0xf8c3b548eb8c2e 0x234e469868891db))) (q (q (w 0x1d2a35ac7270d69 0x1072477c6cd0e5e 0x18e434c48f1868e 0x19ce39386728d33) (w 0x13fa479c4e109ed 0x1cbc38a48f58666 0x23a439448f78e5a 0x23ee3a3874491f3)) (q (w 0x23fe30488fd8e52 0x1b12480c2810bb9 0x18d436446c58e7a 0x240e13982628d93) (w 0x182a482c4bb0841 0x18bc37b49078932 0x242e39e873a9213 0x17da486c3230809))))) (q (q (q (q (w 0x9dc130490f8542 0x18e438885b09223 0x1d1430549138e8a 0x23f430549158c72) (w 0x197e39b865e922f 0x246630583ad0c11 0x174a48dc5271201 0x1a9a48ec6310e5a)) (q (w 0x174a48fc72d0e5e 0x248e31c89218e52 0x249e30489258e8a 0x1cb2494c9250c15) (w 0x1d1c351492b8c62 0xc94202492d8d1a 0x24c61a3841e925f 0x23fe2e9858511fd))) (q (q (w 0x1bb2499c57500b1 0x12bc20d49358e7a 0x24e64928606926f 0x1cf4344493b892e) (w 0xe8e1d18606927b 0x176a49fc93d0d49 0xcbc27f494184ee 0x251628a85d69287)) (q (w 0x1b924a3c20b00f5 0x142a372c60711f6 0x12743054949868e 0x25360c3850c9297) (w 0x253e27085850a01 0x13fa4a8c4e10a05 0x25562c2895389c2 0x24ca4abc8b10d15)))) (q (q (q (w 0x7c47949338ae6 0x255c2fb48f38042 0x916156824512b3 0x181a4adc8fb0dd5) (w 0x1bd44a8495d8b2e 0x17ca4afc9210c72 0xc341a749618ab2 0x2596479877a92c7)) (q (w 0x19424b3c2a3051d 0x1b8c316c0670c5a 0xe8e1d083a28ca3 0xa84371c5590be9) (w 0x25ae19a84fe92d3 0x18cc3a6496d89d2 0x1baa319c6f10c12 0xa0c2ed46f191d2))) (q (q (w 0x1b2e3a386ca91d3 0x182a366c72f0d99 0x25c624e896f85ae 0x17cc4b9c8fb0e71) (w 0x25de0b8826292eb 0x161431c87450c1d 0xa0c2ec49798dd6 0x25f639585d292f7)) (q (w 0xb5c304497f8c5e 0x260e2a7877e9303 0x142a344c97f0d11 0xd0c20f497f8b42) (w 0x5fc1314985896a 0x26260be81a8930f 0x16f24c5c4270ed5 0x21da103c5c7040e)))))) (q (q (q (q (q (w 0xcaa4c6c5e30932 0xd2c4bf498f872e 0x168c0c5850c92ff 0x264e0c381aa9323) (w 0xb1e1648053058d 0xb26187838d0655 0x231a35cc7350d71 0x3ac077837706e6)) (q (w 0x6c40da8449088e 0x193c370870c932b 0x1bba386c0670b36 0xc6c4cbc4f31166) (w 0x266e15685f69333 0x187a4cec54f0be5 0x1886113861f8c42 0x1cb24cfc31b09e5))) (q (q (w 0x18ec024472d9166 0x22ce0c382668c77 0x267a4d0c51f0a15 0xa6c11e49a38a8e) (w 0xbe24d2c2710446 0x163c4c049a78536 0x14f41c183789353 0x88412a43838a82)) (q (w 0x192632480669357 0x13ca311c7370c45 0x26be27189ad8a8e 0x92a4d8c54f0be9) (w 0xc7427949b38146 0x9524dac4e30aa2 0xc6427949b785a2 0x14024ddc5511373)))) (q (q (q (w 0xf242d749bd8b1e 0x22c645886ee937f 0x127430349c19362 0x13fa4e2c5811387) (w 0x272619a89c78b1e 0x241a31bc6370d51 0x1f4c3f186a985aa 0x13d2483c5e50bc6)) (q (w 0x1bb427a49cb89c6 0x143a376c72b0c5e 0x27243f549cd831a 0x9ec13149c98a2a) (w 0x27462d585c2939f 0x264a4e9c5810c0d 0x2756044808504f6 0x181c2bd857d0b81))) (q (q (w 0x224027804d0c22 0x109c3fb49d78116 0x276e21287d693b3 0x26c06a894113b1) (w 0x27763ef80690f2a 0x1e5406a827501cd 0x277e043808500d2 0x39a4f0c4270fbd)) (q (w 0x27744f087f70506 0x9524eec087010a 0xcac1b449e185ae 0x1054212832f0fae) (w 0x278434a86350d9e 0x5404d80e704d2 0x1d6c3e780d50442 0x2140348795009e))))) (q (q (q (q (w 0x1f7c1f0808b010e 0x39a31ac0bd0fb6 0x18d4063827d0176 0x21c042804b0eb6) (w 0x125c26989dd0f96 0x1f6c3ef89d90fb6 0x1a5621187e68c6b 0x18d63ef87db0c6a)) (q (w 0x2776189832f06d1 0x1f5c28d835106d1 0x13c3ad832b084a 0x22c042806d0f2a) (w 0x276a4f0c7db0fbe 0x13c3ad832b06de 0x27843ed808b010a 0xa0c06f80bb002a))) (q (q (w 0x21c042804b0eb6 0x21c07286350fbe 0x1f7c4ec80850c6a 0x9a407246358fb6) (w 0x173a4ecc087010a 0xa3a38dc6390e36 0x5d428049e18536 0x12bc24949e389c2)) (q (w 0x18d4027804b092a 0x279e06780e493cb 0x27a6043808504ea 0x248431c874512dd) (w 0x27a43e7826f092e 0x17943e946358c6a 0x18e43a2860b05aa 0x279424b82711242)))) (q (q (q (w 0x1fba31ac6350f96 0x27962a389218bc2 0x1d2c4f4c72f0df1 0x1a46397869093d7) (w 0x242438e49ed8e96 0x27be14285da9213 0x18d626986350fee 0xdb24f8c5d30fed)) (q (w 0x22c04283470a36 0x27d62a284f293e7 0x1be4318874b0c0d 0x27de2c286068c63) (w 0x13c025844f091d 0x10d43eb46358c6a 0x9bc4f387ce93f3 0x27ee043808504d2))) (q (q (w 0x13fa4fec2210479 0x12f24ffc57f09d2 0x1b4034847d0906 0x9f40724a018c6a) (w 0x21c0428a03819e 0x1b9e48586e6940b 0x274c503c5e90fdd 0x134c22784bc9413)) (q (w 0x1a413d85db1417 0x27ec2e94a0d80da 0x258439d862f0e56 0x282416a87d2941f) (w 0x282631c87450c16 0x17dc508c91d0e7d 0x1fdc2298a0e9427 0x283e50087fb141a))))))) (q (q (q (q (q (q (w 0x170a50ac72d0ba5 0x17cc2be85451416 0x18bc3a2873b0c0e 0x1a4394872b0c72) (w 0x114c045808900da 0x1fcc50087fb092e 0x25cc3034a0f941e 0x27c250cc5f3142f)) (q (w 0x17da4f8ca0f141a 0x27ec4f84a0f92e6 0x39a4f8ca0d0fee 0x9b43e58a0d816e) (w 0x286e043808504d2 0x1d1431c873912c1 0x287e3a38710943b 0x288e2d78a218e8a))) (q (q (w 0x1a45054a258c0e 0xab45074a0b80da 0x1f3c47487cb12de 0x174c2ac872c944f) (w 0x15f42a285c28e5b 0x1d1439d86070be6 0x1ca439586390c5e 0x28a604580890ba6)) (q (w 0x28a6514872d0fe5 0x114c1348a270fee 0x27c450087fb092e 0x286c5144a279416) (w 0x1fec31a849708a6 0x282c4f887cf1402 0x27c42ed87f693e3 0x13024f8ca0b144e)))) (q (q (q (w 0x1b403484bf08e6 0x17ca31ac9f10c6a 0x1f9a317c62f0e76 0x1ce42f949f18856) (w 0x175a31cc6f50c72 0x2dc4ef4a018a46 0x9bc4ec87cf018e 0x282e13885d293bf)) (q (w 0x17da50dc2a30bed 0x256411e4a278e7e 0x2141418a0c92b3 0x9f42ed4a0d810e) (w 0x28ae21887da9453 0x14f2516ca111335 0x10ac3ef47018e02 0x28c61b487d6945f))) (q (q (w 0x13da519c5490be5 0x1bec27f4a3582c2 0x192c03346fb8e32 0x28de19a89528c97) (w 0x1f2a51cc2d50c11 0x1c6438b49df93be 0x28ee2c287f28e2f 0x1f4a51ec57d0c11)) (q (w 0x17cc487854f140e 0x174c395873d0e76 0x28fe3fd8453140f 0xb5c0af81870f9d) (w 0x13d430481af02c2 0x1fbc271858111ba 0x102404d80190bd2 0x13c4f98349064e))))) (q (q (q (q (w 0x14320d7c75b0f2a 0x642be851d0302 0x102416a809b0c12 0xd240d783270fa6) (w 0x1d144aa87eb13e6 0x1d1c37786f90e0e 0x1d0439c872f0e32 0x156419785f30e7e)) (q (w 0x185c20d87f30832 0x1e542298a3f0fee 0x124426e87fb0eb6 0x22c043804b009e) (w 0x17a43e941af8c6a 0x17cc50487388eb7 0x185c3f985590946 0x281c3fb49f38ff6))) (q (q (w 0x114c0d787df13e6 0x124426e87e30ff6 0x22c043804b009e 0x27ec4ef41af8c6a) (w 0x185c3fb89df84e2 0x2dc13887ca940f 0x6bc134808501ce 0x28343e54a09810e)) (q (w 0x255428e87ea947f 0x1f7c20c85dd065e 0x1be450487f713e6 0x15642f9873f0e5e) (w 0x6bc1348a070fe6 0x114c3fd849109ba 0x22c043804b009e 0x25520d7c7e30c6a)))) (q (q (q (w 0x17ec0d749f38c62 0x1b44a289d0940f 0x2746045808900d6 0x265420c83e90fbd) (w 0x1c0c4aa853d065e 0x1cbc39e86f90daa 0x1d5c4e9874b0e92 0x151c271879100fa)) (q (w 0xf245124a098b02 0x28243f5851b0fae 0x27443f985470b02 0x17f42eb87d30fde) (w 0x114c24c85e50bc2 0x120c3f387e30c6a 0x1fba2feca07035e 0x15f42c785c30ad2))) (q (q (w 0x1f7a4e8c08b0112 0x13fc197842b0832 0x181c3a5872f0df2 0x18d424c89d10df3) (w 0x6bc24187e70fc6 0x17f43fb87eb09c2 0xc841a849d1940e 0x1e54036836d06de)) (q (w 0x27c23cac08b010a 0x17f43fb81af0906 0x10641a389f893e3 0x18d44e889f10fbe) (w 0x1fdc0d784830fce 0x22f451749d18bfa 0x1be24f8c4350fae 0x27c43f584e10b0a)))))) (q (q (q (q (q (w 0x1fdc4e887f30932 0x6bc24187e70bfa 0x13720d7c6350fc6 0x6bc24784930bf6) (w 0x22c043804b009e 0xb3c30441af8c6a 0x11f451587e6891f 0x106a249c1af08ee)) (q (w 0x179c3f745fd8c6a 0x2746067841a8df3 0x27c62708559133d 0x1f3a503c5590b5d) (w 0x1aac34b4a09819e 0x1cfc34882548d2f 0x28ae4878229144b 0x1f4a346c9230d19))) (q (q (w 0x9bc51589238bd6 0x1f3c3fd81af08a6 0x28ac05e85fc9457 0x17f416e89228bfb) (w 0x27422fec7cf035e 0x1f7c24985fd0c6a 0x156431c89548927 0x124c50287f68bfb)) (q (w 0x9ac5124a2b8fbe 0x1be2512c2211336 0x1822517c7f30b02 0x1fcc16b8a2f143a) (w 0x114c24a84dd0c2e 0x22c043804b009e 0x6bc51587cf0ff6 0x287631a84930fee)))) (q (q (q (w 0x28742498a0d0fed 0x1f4c16e8a248927 0xb5c5124a1d8bd6 0x124c50e87ca945f) (w 0x18d4229841b017a 0x1f3c3fd87df035e 0x1bec3a644939456 0x28762f181ae8df7)) (q (w 0x1cbc37744938926 0xb5c4ea87ce9457 0x1d1c2c087450c12 0x152422985f30e72) (w 0x1fbc50e87fb0fe6 0x1f9c24e89d68e8b 0x266c51f49d78c2e 0x275c3a4873d0e76))) (q (q (w 0x175c3a28617092a 0x13c2298a1d0ff6 0x1f9a3a2c4930096 0x1f6c23989d78852) (w 0x1cbc37784f30636 0x6bc22985f30e7e 0x151c27187fb0926 0x287423b89d6943b)) (q (w 0x145428d87f30fae 0x124c0d787ef0e8a 0x16bc31787128e8b 0x1d142f381ae8c5f) (w 0x1b1e39786c68e8b 0x275e045808709b9 0x124c22983350bf9 0x28763a287eb0fe6))))) (q (q (q (q (w 0x1cbc18986ef09e5 0x17cc197873f06d2 0x1f5c27085590bfa 0x114c30b87f3143a) (w 0x1d143f5808b010a 0x1be62bf86f88ddf 0x13c24a86ef09b9 0x18d404580870096)) (q (w 0x25843fd46ef8ff6 0xcd4518496188a6 0x28760458085065e 0x1bdc39e873b12c1) (w 0x1d143f584e109fe 0x287418989968e77 0x1fec27085590e76 0x114c24987450fd6))) (q (q (w 0x25860b885028e77 0x1d143f586f90e75 0x14843ca46f9835e 0x170431c89c88e77) (w 0x1fbc2bd85ab0a9e 0x1b402784e10bce 0x22c044806b009a 0x1cec3eb87fb0fd6)) (q (w 0x1d142498453081e 0x1be43f981af0dde 0x124c23b86948c73 0x6bc31c847d0fb6) (w 0x1bbe111823c8c73 0x11cc37cc4270fb5 0x94014840a8e8b 0x13fc37884f28817)))) (q (q (q (w 0xdfe187837e8de3 0x191a467c8cf0e41 0x242427f46478e6a 0x2212484c3350b9e) (w 0x238a4e4c4e109c6 0x2052467c31b119e 0xb12471c2230442 0xa42044a1d83c2)) (q (w 0xdc4a34a31804a 0x1c7638e85ce928f 0x28fe11482d104a5 0x20da1cac39507b5) (w 0x4f41774a418542 0x15402b82c49487 0x121c2448058948b 0x12342458058890f))) (q (q (w 0x122e51188c28913 0xbaa523c4ab0c15 0x106a175c2ed00ea 0x99a176c139027a) (w 0xb741474a49831a 0x61c12f4a4b8452 0x15dc02b8578949b 0x15e627085008aef)) (q (w 0x177a527c3e910a5 0x287c37a4a518a4e 0x287e29385dc8deb 0x181c529c4970831) (w 0x295e2c7860694ab 0x17a40e04a598932 0x296e4b985f48383 0x17ca52ec03b06dd)))))))) (q (q (q (q (q (q (q (w 0xec0724a5f88b2 0x298e197836c94c3 0x2ea0aec15d02dd 0x2162532c09d0216) (w 0x1cdc3574a678a8e 0x29a6051823e8d5f 0x2682311c6230009 0x10a441f49a1868e)) (q (w 0xf2451189c294d7 0x288e22c88529387 0x29b641f843510a9 0x2142537c5490be9) (w 0x1b843214a71885a 0x128430546438092 0x94a53ac2e514e7 0x17da53bc1ff03fa))) (q (q (w 0x19a53cc46b056a 0x15b402c46478c8e 0xfa4428456b8ad6 0x1c0e39e87028adb) (w 0x1a2a53dc4a310a5 0x29f611e868b8e5e 0x135a53fc03b01cd 0x1c643834a81892e)) (q (w 0x1c6601d81aa8e0f 0x20fa541c03b06d9 0xd542d74a7194e2 0x16fc1d985c686ab) (w 0x123e492848e8767 0x13d2542c1d9043d 0x2a1e2e5822b02ce 0xdfa164c0290591)))) (q (q (q (w 0x94532437f871a 0x5be013816e94cb 0xc9a196c0290659 0xa419543278052) (w 0x64601b81908657 0x87a0a7c087029d 0xd406a421f8112 0x235e01c88d681ab)) (q (w 0x2ea470c1c511c1 0x22c1ee40bb804a 0xf7e04583de87bb 0xca21edc08b07b5) (w 0xe41a743298052 0xd3601c834c869f 0x263a1a8c03906a1 0x14744ea498f8052))) (q (q (w 0x258e01c896293ab 0x2a121cac08b0729 0x76c0ae4a858112 0x2a600e80a882bb) (w 0xc7a1e5c0830795 0xc419d431f8042 0x5e601781788677 0x59a0bdc02f02f5)) (q (w 0x740554167803e 0x51e03f81468157 0x30a10bc081042d 0xa1453040c3805a) (w 0x2a261428a5094c3 0x22e24b6c57f12d9 0x138437848b9805e 0x233e27188ce8de3))))) (q (q (q (q (w 0x12313c6270009 0x18ac00246298c52 0x18ae3208048800b 0x12231fc63f0091) (w 0x193403340498c8a 0x19e32780668c83 0x173a322c7210b9d 0x1c8c2e7464d8e3e)) (q (w 0x173e39285ce8c9f 0x1b62367c6e90d9d 0x1aac34f46d98dd2 0x1aae3a386d28d3f) (w 0x1b5234dc73d0d35 0x1cf438e46d38e7a 0x1936397864c8dab 0x195233bc7350ced))) (q (q (w 0x1cdc33446558e6e 0x19e639b86788cd3 0x195a35dc7370d75 0x1c9c32e46578e4e) (w 0x19ae393866a8cbb 0x18aa313c7270c4d 0x1c2c320462b8e16 0x1af637086bc8c83)) (q (w 0x19a314c6e10c51 0x1a8433740678dc2 0x1635080048cdf 0x62024c6a10091) (w 0x1cc00c4035806a 0x1a863a8801880e7 0x62015c02b0031 0xdc00c40338066)))) (q (q (q (w 0xe601c8018806f 0x62037c06f0031 0x1e4c00c407180e2 0x1ba63d880188dc3) (w 0x62385c7a10031 0x1e6400c471d8f72 0x1c863d280188e3f 0x62391c7c30031)) (q (w 0x1f1c00c47258f6a 0x1cbe3ce80188e4f 0x6239ac7a90031 0x1efc00c47378f5a) (w 0x36006807a8033 0x1ea007c00f00f5 0x80454240118022 0x576013815c80f7))) (q (q (w 0xaa100c01b0d41 0x8c019402b8ea6 0x1a863ac86e08067 0x1c2a370c7750dd1) (w 0x1df438e46e98eca 0x1c763af871e8e17 0x1c8a38fc7690e41 0x1de439247218f12)) (q (w 0x1c963c687268e47 0x1cd2393c7610e5d 0x1dc439b472f8eda 0x663c280188e6b) (w 0x177239bc221150d 0xdc289473d8a36 0x15407b47478072 0x1da64ab85f48ea3)))))) (q (q (q (q (q (w 0x2024402842b1021 0x1c8c21587348eeb 0x1e3606882608f0b 0x1e4e20481150809) (w 0x1e6601380250495 0x22323cec2dd0c15 0x13ca3d0c5590a9e 0x25bc40a47a589c6)) (q (w 0x1eb62a784f28f53 0x15fc29d47b19392 0x1ee616a860a8f6b 0x13a44de47a98f52) (w 0x1f0e1db83508f7f 0x1f1e01c80350839 0x208a0c5c18b0a25 0xedc1b649bd8a9e))) (q (q (w 0x8a41294a858762 0x26364c68880950f 0x2a2e24c849d10c1 0x2a2c43784a310c5) (w 0x2a3e2708864951b 0x138442b4a918daa 0x2a5636a87489527 0x1b5254bc65d0c95)) (q (w 0x3c3704a998446 0x1f8e3f18011001a 0x231a54dc0950899 0x1d243dc4a9d81de) (w 0x1ee41148a94953f 0xb8416f86489543 0x2a96215886c9547 0x29aa553c26b047d)))) (q (q (q (w 0x10944224aa98846 0x18ea554caa910aa 0xf244244aab8d72 0x3b445b4aad911a) (w 0x982557c3ef07da 0x4ec25e4ab1819e 0x22f447889490776 0x2ad61f686d49567)) (q (w 0x1edc32444ed89da 0xb843054ab78fd2 0x2aee06788f09573 0x189a55ec5e110e5) (w 0x2f420d4abf87de 0x178443e4ac1892e 0xf941f3861e9587 0x17241fd84f6958b))) (q (q (w 0x10c442943fb8482 0x21ec2c2887e958f 0x2b2e34f874e9593 0x142a566c5811185) (w 0x2b3e1a385170b3a 0xf1e2ad83c70b5d 0x2b46008800d006d 0xbe2569c3e10c99)) (q (w 0x8fa56ac29b0286 0x138c433493f927e 0x3c433e81b895af 0x2b6618d84f88cfb) (w 0x1f7a56dc4cb05f1 0x2b7e3e78add940a 0x95453b8a970185 0x2b86271888e952f))))) (q (q (q (q (w 0x6360c6834b15a1 0x1d2412a8ac10c15 0x12744fb4ae38d1e 0xf941f3862293ef) (w 0x191c332814695cb 0x163c43e40f981f2 0x1896273862495cf 0x2522574c3470a25)) (q (w 0x10c440449498a2e 0x2bb6271880c95d7 0x1912577c5e31025 0x14d40dc4af191a2) (w 0x2bce21587c08a6b 0x6e257ac0cf01c5 0x274443545318a62 0x222257bc497093a))) (q (q (w 0x22c42fa4af98b1e 0x2bf64858ae295f7 0x1c8257bcaf7104d 0x18ac36e4aff801e) (w 0x1a2c34e447188e2 0x48404a80f08dbb 0x2c0e4b9860a9603 0x288a582c11101cd)) (q (w 0x3c38e4a2388ce 0x1c763e5800d0022 0x17d2583c49713a1 0x2c2e1528b098aca) (w 0x3c2586c4c50f71 0x2c3e14682910462 0x292a588c229136d 0x72c1464b139602)))) (q (q (q (w 0x18f258ac2a50bea 0x62412f4b178716 0x2c662f088668313 0x144a58dc9d11041) (w 0x3ac2244b1d831e 0xf142a585ae963f 0x152e22d8b1e878b 0xc9a58fc32f1151)) (q (w 0xf7a590c30d06be 0x13843264b23875e 0x2c9e359833a964b 0x2ca60518453080d) (w 0x165c19986fb12b9 0x255e4ab823e8df7 0x14c2595c68b047d 0x234061415b82b6))) (q (q (w 0x1b9e37384ce8a63 0xe36187838d064d 0x8c41474b2d880a 0x2cc621a8800965f) (w 0x158615285610be9 0x2cce23582a70bed 0x217a266c4cd05f1 0x178c43a4b358866)) (q (w 0x3ac22e88c6966f 0x2ce6226844701de 0x1b5259dc42710b5 0x16043044b3d89d2) (w 0x2d062418406967f 0x21c045863509bd 0x1db4241840c8c6b 0x275a014c0250052))))))) (q (q (q (q (q (q (w 0xc6c4d7440d8c6a 0x275e2c686088c6b 0x2042d94b4385be 0x23343224b458106) (w 0x2d264ad89d2968f 0x12d45684b4b935e 0x1b041e54b4d896e 0x274c2c28884969f)) (q (w 0x19442564b518c0e 0x2d4e23984068ca3 0x111a5aac69f0e85 0x2a8a5abc7390d56) (w 0x286a5acc46308ca 0x2d6e485840708a6 0x6e25aec0ff08e1 0x8fa5afc153038e))) (q (q (w 0x2d7c14648d391a6 0x2d8e1f1844896c3 0x258a5b2c4a50c0d 0x2da620e8b67876e) (w 0x25725b5c59d0a19 0x4401a4b6d894a 0x125c26a4b6f801e 0x2dce24184d496e3)) (q (w 0x95a464c4e91191 0x22d25bac25503f6 0x16c25bbc3a90256 0x7ec0f8894f0dea) (w 0x101237ac5850ab2 0x17cc18987d908a6 0x28ac48584f313e2 0x15645a287150e26)))) (q (q (q (w 0x18f45bb49f189c2 0xc6408386f516f3 0x17cc2fa860903a6 0x23ec47284f311e6) (w 0x1c4c3888a2b1216 0x161427085590e2a 0xd642d743198062 0x27c42c285590632)) (q (w 0xd5427943198b0a 0x1d2c3a68a2b0e2e 0x13842ac83190c0e 0x22fc0b343198b0a) (w 0xe2408386430cda 0x17d45a281d302a2 0x13cc479894f0be6 0x27a4485871711ca))) (q (q (w 0x1d2c3a4874d1456 0xd562c284e10ab2 0xe1419d849d0795 0xf2a1acc3a90606) (w 0x1d042f98387098e 0x1adc1ac84f3119a 0x16bc323862d0d82 0x4ac2708559168a)) (q (w 0xc6401886090dea 0x16141aa86070752 0xe1e0188b7886b3 0xe2435783fd063d) (w 0x1acc208833a8cdb 0x13cc2f983030cda 0x1c543898a2b1216 0x156418c83a906b2))))) (q (q (q (q (w 0x16141aa860709c2 0x1b0c1ad83ca8633 0x74c02483a3098e 0x17d45a285af020e) (w 0x24d4485871511ca 0x1bdc4f480210712 0xc6427f86f10bfa 0x13842c283550c0e)) (q (w 0x89436a43198ab2 0xacc584435589ce 0x3c006872286b3 0x2d1c279435b8fce) (w 0xc7e1c0831e8823 0x13d42fec5cb0479 0x1c4a336ca2b0d16 0x55c0db46af926a))) (q (q (w 0x23dc2e946b383ea 0x1b5434746b78b5e 0x1cfc51584f28deb 0xd4618683508e47) (w 0x95247bc3d906d9 0x16237ac2d10dea 0x22da160c2c10586 0x922161c3370672)) (q (w 0x5944e549f1816e 0x2d16099814e9613 0x1ce206ec0cb01b9 0xc5c4634b478e36) (w 0x2c8c1b74b79863a 0x4bc0a74b2386d6 0x17d25bdc0e701c6 0x1da411f4b7d8e7e)))) (q (q (q (w 0x940118af48ed3 0xc6428e877c96ff 0x2400386170032 0x139c30f477d8016) (w 0x199c0b34b8189ca 0x109c2564667958a 0x1cba256c6410dbe 0x1bb42e946df9462)) (q (w 0x28c62e987208ddb 0x37a562c2d704a5 0x50405e80250046 0x119c205872e9707) (w 0x2c004800708a6 0xb8c53b8608970b 0x84c53b85b0970f 0x162c24f86069713))) (q (q (w 0x2e0e5c182f89717 0x2b52539c2e114e5 0xc141bc42d385a6 0x2e3623685f295ab) (w 0x24003800b0dbd 0x2e165c28778971f 0x182a5c8c3890be5 0x2e4e17282550252)) (q (w 0x23725cac5930c8d 0x17943744b978b02 0x19425ccc29b0e4a 0x17725cdc60b1232) (w 0x4bc06a4b9d8a3a 0x8c00380e301ce 0xa143c44b9f804a 0x114c3b0826b145a)))))) (q (q (q (q (q (w 0x1c942078b9f0816 0x2400383f10052 0xb444d34ba18016 0x109c39049a784d6) (w 0x1db40058009000e 0xab417b4ba19742 0x103c1428b9e9747 0x2c0c4cd4b9f9742)) (q (w 0x5ea5d0c45f0946 0x138c37a4ba58ce6 0x1e0437080bd07c6 0x17842f1841b0eca) (w 0x1cd4110826b0bca 0x1c0058009173e 0x2ce237ac7610052 0xa3427781c70a72))) (q (q (w 0x1b4c27686d50dde 0xa6c571893d0d36 0x17942f087650f02 0x9ac3ac87530036) (w 0x125c3b082d70442 0x12bc370802907c6 0x245cf87350dea 0x1922014c0070016)) (q (w 0xe2c08181f3023e 0x182c304891903aa 0x266c11e8ba305f2 0x24f4353874b117e) (w 0x6c34786911216 0x6e15687590ea6 0x24645c9808d152d 0x1a2c47d823f0c12)))) (q (q (q (w 0x50417c86a70d46 0x6c12a80bd01be 0x1d4c012802305ae 0x1d84110826b0eb2) (w 0xa439282ad173e 0x6e00380090016 0xa63b0826b1705 0xa2276c3a909fd)) (q (w 0x17dc51287430c6e 0xb5c00d82ad170a 0x178c37040298ec2 0x1a443a5860b0932) (w 0x8c06f80bd04aa 0x53c110826b004a 0xb5c00d877900a2 0x2c01487250ec2))) (q (q (w 0x106a014c0070012 0x9401180df168a 0x6c01480cd00a2 0x6c21187788047) (w 0x2436f80230ee2 0xbda00dc0070016 0xaa411e8023839a 0x14630b89448053)) (q (w 0x9c0e6c2810495 0xaa600d875f004a 0x9c12682991705 0x95400d875f004a) (w 0x117c2fb44ef8ec2 0x24ac1548a308a73 0x2400384ef0d4e 0x7343c444ef8016))))) (q (q (q (q (w 0x13bc34b87330ba6 0x6c3af8025004e 0x1d7c1348798839b 0x7360e684ef8036) (w 0x7360e682d70ec1 0x9401382bb0499 0x8a42f586e88577 0x2c00380090ec2)) (q (w 0x102c3b6845f0dc2 0x1ba415d872508a6 0x2400581cd0452 0x6c3af8761000e) (w 0x174c15487888817 0x102c2fb873f1256 0x1ba415d872509de 0x2400581cd0452))) (q (q (w 0x93414c8761000e 0x6c3af8025004e 0x9605484008037 0x1b52013c08d118d) (w 0xbda054c22d07ce 0x54411e41cd83de 0x7ec0e6423d82b2 0x9360678936839b)) (q (w 0x182a154c205043d 0x6a08ec11d023e 0x128c305411f96fe 0x102e16d86488577) (w 0x25da277c32f12bd 0x163c30446a3817a 0x1b8618c80188dbf 0x17da377c4a70c15)))) (q (q (q (w 0x253237ac2b108ca 0x128c4e947538a32 0x159415785f48eb3 0x1d8629188ea8ebf) (w 0x1c923b2c27d0035 0x17742ed86130efa 0x1d940058009000e 0x1cd413e811e8ecb)) (q (w 0x2c00480070846 0x1d943bc411f8036 0x2dfa08fcb8f023e 0x6c213873504f2) (w 0x1c08f8721171e 0x982003c00b0012 0x894120400981a6 0x15f4289400b82c6))) (q (q (w 0x47e25186068037 0x1f7a390c42d0e3d 0x1c2b747658852 0x16600380588adf) (w 0x15aa3b6c0071265 0x1c243456b800e 0x12260038488890f 0xe23a3c0070e8d)) (q (w 0x1c3e34039800e 0xde00380368ee3 0xd2039c00700e5 0x1c0374035800e) (w 0x1c6003807080df 0x6323bcc00715a1 0x1c5b7418d800e 0x1e060038b4c8efb))))))))) (q (q (q (q (q (q (q (q (w 0x1922003c0070581 0x9ac12942c1842a 0x23544d747898442 0x8ac31347998ba6) (w 0x7c27c47c78152 0x7cc45a48c78042 0x23563048919023a 0x24ce3a1863715b5)) (q (w 0x24ce49984c50bed 0x3c00680110e4d 0x158c4dc47278f9e 0x25160c2850c926f) (w 0x13da4bbc3d909a9 0x17f6515868b0bfa 0x17ac096810901ed 0xfb455f410988a2))) (q (q (w 0x157c153863a9373 0x2402512c5f30bee 0x7c44eb4a318a3a 0xadc15c805893af) (w 0xae62a3853a856f 0x1c7255fc2a11029 0x9a407380b704e2 0x1ac034806d0ba6)) (q (w 0x5e2568c087010a 0xd441b74adb8cea 0xb544914b3986da 0x135c24b84c10c16) (w 0x22c043806900da 0x248e39488fb081e 0x1d164918745035d 0x1be63a28ad10df1)))) (q (q (q (w 0x1d1627b85cb0481 0x1f9a491c0b7080d 0xaea37cc42b0df2 0x2662568c3e9152a) (w 0x1abc279499988ce 0x1abe1e4831b0b5e 0x2d3630983190ff5 0x17ca5b7c49d0c61)) (q (w 0x15644cb4b7f88be 0x28ce22f8a329707 0x17ca5c2c4630be5 0x153c27a4b8f8ac6) (w 0x99c0cd8260973f 0x2ea60e882f6974f 0x9bc4ec8a090fbd 0x24ac2e986f913b3))) (q (q (w 0x24844e98a098e96 0x1be43ef49218fe6 0x6ba5d6c4af1757 0x2eb426b4baf88ee) (w 0x245a5d6c08b010e 0x2a044904bb185aa 0x1fdc0438baf0116 0x248620686150c26)) (q (w 0x16ba540c5811471 0x17d25d7c3a1075a 0x2d343f54bb38542 0xb642cc8608969b) (w 0x16341718608976b 0x28f61678a3c976f 0x962109c2130581 0x243c3ad42c184de))))) (q (q (q (q (w 0x1b425787e308be 0x24843fd806b00d2 0x21c31c808b09ae 0xa0c39e89da8eb7) (w 0x2ee613e85dc93b7 0x39c072809b0175 0x2eee04380850096 0x28cc3f74bbd850a)) (q (w 0x1b4257875b0fc6 0x24843fd806b00d2 0x21c31c808b09ae 0x242c20686170fe6) (w 0x1f7c4ed8b4c8eb7 0x1fcc30587490eb6 0x125c5de840d0c2e 0xfc431c808b09ae))) (q (q (w 0x17ac260475b810e 0xb543e787d3140a 0x18e426b875b05ae 0x22c043806900da) (w 0x1b1c18984008eb7 0x25bc3eb874b06d2 0x33c20b87cf0866 0x21407380e50146)) (q (w 0x1be43ef808b010e 0x28243fb49db892e 0x4c0e04a098eb6 0xb3453280bb052e) (w 0x33c13a87d301be 0x182c3e782cf05aa 0xf8c4ed8a0912de 0x135c3f1849708be)))) (q (q (q (w 0x1be43ef8493175a 0x1a4026804b00da 0x22c043808500d6 0x1fdc49087fb07e2) (w 0x11bc2fb404b8eb6 0x6ba166c2b10383 0x6be02587db08e6 0x124e23284630c79)) (q (w 0x1fec4fd8a11117d 0x1b405b871d1242 0x12c3ed806b00d2 0x6bc02587db080e) (w 0x185c3fb854f1756 0x17a43f785810fe6 0x1d6e20689210ff6 0xab44edc221047d))) (q (q (w 0x27ec49d84d69413 0x22c04386f90fbe 0x29a237cc75b035e 0x6bc56f84070442) (w 0x12c3ed8a0d0e3a 0x24ee036806b00d2 0x1fcc3a4890b1181 0x283438e840d0c2e)) (q (w 0x1ac034804b0fb6 0x181c49087fb00da 0x6bc04584d7092e 0x27545a649fb810e) (w 0x1fdc3ad89fa9467 0x277c3ed46f98df2 0x2a9c38e475b8096 0x1ac3e78229141a)))))) (q (q (q (q (q (w 0x13045a980a30542 0x1a2c0368069081e 0x24843fd860b0e96 0x12c3ed84d7092e) (w 0xb5404381af0116 0x1fca4efc6f90fa6 0x103620686171466 0x9ac38e49df93be)) (q (w 0x1ac034806d016e 0x1d2c345893b0f9e 0x101c20687cf0f3a 0x21c26b849713be) (w 0x6bc02587db0116 0x1fec37c87d30542 0x1d6c48e404b9242 0x1ee2025c04b0fee))) (q (q (w 0x135c24b804b0e96 0x1f4c0d7808b010e 0x40c17c404b8df2 0x103614285dc835f) (w 0x6440d146f98a4e 0x2dc2ee816f0a3a 0x5c186841d01b2 0x13c2028407064e)) (q (w 0x224042806b009a 0x1be43eb87650c72 0x1aba0c8c04b0fce 0x1fac2c284e113ca) (w 0x246c30e851d0fae 0xa145dd88e91202 0x12c3f381910fb6 0x26843f541918b5a)))) (q (q (q (w 0x1f9a31cc57d0b0a 0x27e23adc04b12e2 0x1f9c3ad87df0c72 0x23ec16b86090096) (w 0x1fdc13785d30e52 0x1d6e4c087ce8c73 0x6463e781910c71 0x18e616b826f124d)) (q (w 0x1e240b882850355 0x1d963488089010a 0x1f2a34ac04b0d29 0xb5c3a587651202) (w 0x6443f985230f9e 0x1d963e782d70c12 0x1fdc13789250eb5 0x186a3adc7cf0eca))) (q (q (w 0x14642e285c10bf2 0x17e6025808b0112 0x17142e085690c35 0x15a6025808b0112) (w 0x1f9a3b2c49912dd 0x18ea3e5c04b120e 0x191c49982af0562 0x1fec49b8a7512de)) (q (w 0x15a429287d70f96 0x165c2cc858f0fde 0x1d5c2fc87eb09c2 0x174416b879100fa) (w 0x1ca447d872b126a 0x1d6c2be826f0ba6 0x1f9c3e781910fe6 0x25d43b2407d8096))))) (q (q (q (q (w 0x179c3f1456988b2 0x15142bd87fb0ad2 0x148c2e285c10c22 0x1d6c2be807d0fee) (w 0x1b402781910fe6 0x2240358069009a 0x1f3c02587e70116 0x13e2ae863a809b)) (q (w 0x1fbc3f184591339 0x1a403685e90bd6 0x1f602587e700d6 0x13d414c8161048d) (w 0x2262a784e31362 0x24ac2e9842b13b1 0x12c3f386090e96 0x1344ea87f70117))) (q (q (w 0x1fdc502804c8323 0x149c3ca45f98116 0x1f5c3ef86950fb6 0x1fdc2fc87df0852) (w 0x12c3f381910116 0x1f424c8a168117 0x17942f587fb0fc6 0x1f9c035806900da)) (q (w 0x22c16a87d30096 0x1ae16d860a80d3 0x73c10b406d8942 0x21c04288aa80fb) (w 0x1fdc21587df019e 0x216026804b0fce 0x1cf43f5873b1475 0x108c3eb87db04fa)))) (q (q (q (w 0x1f9c56e840f0852 0x13403480850096 0x13650786088097 0x15e2034c9e912c1) (w 0x2162cc860903f6 0x21e273815109e9 0x85a045c22104ad 0x54617c82ff03e2)) (q (w 0x64613f80b714fd 0x95a0f8c17f04bd 0x13844cc45f9817e 0x1cee16b87888d2b) (w 0x92a39ec2a30be9 0x1d6e05b875784fe 0x1da23c8c49f12b9 0x33c48147698546))) (q (q (w 0x1f2e13589fc8f2b 0x251a3bcc00f0ef1 0x61c44447cf8096 0x1f5e09d82668fa7) (w 0x34008800f0e8d 0x4438547478096 0x1c2e025800f001a 0x1f6e1b583af06dd)) (q (w 0xc7a0adc1cb02b5 0xc45bb41cb860a 0xc7e27489c6860b 0x2ada15cc4e30571) (w 0xc416147df8ef6 0x1f1e2e587c68587 0x1ec23f1c5531611 0x12c3bc47b18a56))))))) (q (q (q (q (q (q (w 0x1f9e069841a8ef3 0x235a3f5c20d0ef1 0xe4419547ef8272 0x1c923f9c36b06da) (w 0x12c0078011001a 0x43401d80e28e4b 0x60c12f47f7829e 0x235e57889fe8ff7)) (q (w 0x2e0a483c0cd0835 0x10bc423491d8636 0x215422f886e9243 0x138427949279446) (w 0x12c006877c9267 0x27e04f80f69277 0x17ca4a3c5591071 0x9ac4db4961968e))) (q (q (w 0x1ffc11487fc9333 0x271e19a86f0936f 0x1eb24eac4251001 0x25cc3dc47ad89c6) (w 0x1bc24efcbb313b3 0x285c4ce49e58b1e 0x27ee3a4860e93f3 0x27fe16e89fd8daa)) (q (w 0x1bc2502c18f0a19 0x6040d44a0d8636 0x28e44b98bb29447 0x28ee18c880e9467) (w 0x29962f9897312dd 0x96a062c0c500dd 0x230a534c2dd0452 0x10bc4044a758e92)))) (q (q (q (w 0x2ade0e28216954f 0x201256ec4331001 0xec1b44adf884e 0x2bc629285c686d3) (w 0xbda584c42d1009 0x20025a6c2af042a 0x28445d94b099612 0x1c66292871896ef)) (q (w 0x2eae25a83430831 0xdf204fc135013d 0x27da188c3b50622 0x196a1bec8d10e9a) (w 0x4437446558caa 0x1ba6025800f001a 0x18344fbc9eb0af1 0x12042428058975b))) (q (q (w 0x1fbc2864bbb8096 0x1fbe02582630a1e 0x79e0f381e5049d 0x2ef60f181170595) (w 0xada5dfc9f10496 0x4457f42b78096 0x9e45584aff8096 0x5be0f1816e9783)) (q (w 0x2efa5cfc4e3173d 0x43c4f84bbf816e 0x11fc23d80589787 0x9e44f3447b8096) (w 0x16841a2851093cf 0x12c2b74bc58a2e 0x16602580588adf 0x15aa3b6c04b0ed9))))) (q (q (q (q (w 0x12c243456b8096 0x12260258488890f 0x32008c04b0021 0x12c007400d8096) (w 0x636025818c801f 0x1e023bec04b0ef9 0x12c00347818096 0x12e47e8a38800f)) (q (w 0x160431948fd8ba6 0x8e0e980228c67 0x1c325d4c1d71751 0x1c02386c6091232) (w 0x1c0627189b10a9e 0x1625e3c3730c91 0x136215ec2bf057a 0x24ac50542bf8b76))) (q (q (w 0x6fc00744d98e96 0x16ee50885f4837f 0x191c45a84931449 0x15843058919094e) (w 0x23ec5a1872b1216 0x191c51244938e52 0x1586170856116b2 0x124c2b0858b16c9)) (q (w 0x1ca448588fb1686 0x18c43df44938e56 0x63c12f45618b1e 0x4141c58026944b) (w 0x22fc014823f047a 0x18dc12982551336 0x1d3c34586911216 0x884304874b0e92)))) (q (q (q (w 0x2ee2013c2ad04d6 0x40c58b4b598a4e 0x22fc4cd81d111aa 0x1cfc3a58ba305f2) (w 0x9a58bc2ad0d4e 0x9e16b84fd09d6 0x98a5e4c9850f9d 0x16545ca4bcb830e)) (q (w 0x133e37284ce972b 0x101a372c21b0b81 0x77c10f4bcd9776 0x2f2a10fc1ab0352) (w 0x3c39a4bcf84e6 0x293239ac011001a 0x19ac31f4bd184e6 0x16842d1893a97a7))) (q (q (w 0x169c2d2893a97ab 0x2f6610285c297af 0xe25edc2ad05f1 0x32c1324bdd8692) (w 0x2f86269840497bf 0x5425f1c18304c9 0x3ac54e4be58d0a 0x2f9e4518818953b)) (q (w 0x1c127c16d049d 0x2dc20383970912 0x28444604be99146 0xe441ee4beb84e2) (w 0x288e0b58a2297db 0x140246bc4e911ad 0x23e42e945918b22 0x117c43848f98af2)))))) (q (q (q (q (q (w 0x22e41294bef9116 0x2034137879897e3 0x2fce40887fd101e 0x219a5fac42d1001) (w 0x21fa5fbc869135e 0x2fee4498bf98862 0x2ff642c8b4b10b5 0x2ffe44a8b4b1121)) (q (w 0x300625c84b11131 0x21ea601c7a109f1 0x256c2794c058632 0x1ca447d8b50980f) (w 0x21ac24e88809813 0x13cc4ad89c49817 0x21b444888830a8e 0xcd442549c5912a))) (q (q (w 0xdf44b64c0d910e 0x21b444888831116 0x21a424e887e92db 0x21ec24e8864981f) (w 0x220a609c3191823 0x279260ac86d093a 0x221c4468869181a 0xa0412349e58f42)) (q (w 0x27946038b50982f 0x225260cc9c90f42 0x170a4b6c84f12da 0x135444c4c1b8c36) (w 0x2be657c888e983b 0x225c36f895b0f61 0x225a60fc88f1112 0xbba610c88f0f5a)))) (q (q (q (w 0x17ac611c07900ee 0x309e1af8418984b 0x30a641783e11059 0x38c072810d0175) (w 0x30ae4d788908177 0x13ca4b3c22312cd 0x30ac44a4c2d8f42 0x2202616cc2d1857)) (q (w 0x2284426886b0852 0x42e08580f6985f 0x57a618c3191071 0x30ce00787cf0412) (w 0x30d609e813708a1 0x5c1944c339866 0x245648a86ea986f 0xb3c61cc9c909ee))) (q (q (w 0x62c61dc49702c2 0x11442f3800f041e 0x154619801301ee 0xc4c19582c9186a) (w 0x309461b835f002e 0x303c2c28c10986b 0x225261bc60b0c12 0x30f63d088910a8e)) (q (w 0x30b63a58a2b1859 0x31064e48c3f8c16 0x306a61ac5eb1869 0x2ffa60dc205041e) (w 0x182c3a58a2b1806 0x178c0b082cf1836 0x62c1a684af0a3a 0x30cc07b8451092e))))) (q (q (q (q (w 0xc4c19380550722 0x83c03a80170026 0x62a07bcc2506fe 0x3de10780f706be) (w 0x62e228810b080d 0x62c07b83131875 0x57c0098c2506fe 0x30d403a820b0412)) (q (w 0x179c1bf40f78bce 0x62e09e813708a2 0x30940c580f7001d 0x213c216886c81ef) (w 0x306e13789249807 0xca207bc5eb01ed 0xb2a612c35f061a 0x2162619c05500ae))) (q (q (w 0x14941964c35884e 0xd941c8832c9877 0xcb400a87509887 0x10cc42c47518652) (w 0x109c4364c459092 0x31143d88c4790be 0x114424b84af122a 0xb2430d85250ea2)) (q (w 0x312618985e3183e 0x312e42f84311105 0x310c1678c490b85 0x83c289820500ea) (w 0x3072624cc250416 0x30fa60ec6190832 0x178c1678c1d092e 0x82c10785131392)))) (q (q (q (w 0x313618c8892983b 0x310c1898c491839 0x33c25f4c1d984a 0x175422882eb04c6) (w 0x14842e187510c2e 0x1d403c8c430592 0x3074105820f040a 0x22544d1884e9893)) (q (w 0x13cc3d0889110be 0x1d442288497122a 0x272403a82c9059e 0x3094105820f0a26) (w 0x17d24d1c3130bc6 0x26b444a4c4f8f42 0x149c4d14c519122 0x27146098c0e9347))) (q (q (w 0x31244d14c539392 0x27408549a3983a 0x30760b081a28217 0x109c44789ad1125) (w 0x182c3a58a2b17ee 0x224427189c4935b 0xb245218450938b 0x10c44194c499346)) (q (w 0x4dc1774c55905a 0x308209bc9a31892 0x182c3a5892b0ba6 0x10cc4204915922a) (w 0x9ac41349a3884e 0x10bc4314c2184e2 0x315e00680189893 0xf6a09bc5eb026d)))))))) (q (q (q (q (q (q (q (w 0x9221edc3650722 0x1e6441c4c5984fe 0x222a62dc8371076 0x317e4488c5d8b1e) (w 0x144c1a6c30d0699 0x1144085840698c3 0x1e403a837f18c7 0x1dc0c5437f826e)) (q (w 0x14544b188a88317 0x12fc2e1861b0a42 0x145c6304c6587b6 0x35c60e8c3898c3) (w 0x9a4203831304c6 0x1e41898c61122a 0x319425784970416 0xdfc16782eb00f2))) (q (q (w 0x62c177820f040a 0x245206bc523026e 0x144c20b826304d2 0x307628e84970626) (w 0xc8420e80d100e1 0x28a42944c3986be 0x187425f8c1d1872 0xd7c1a64c1d80f2)) (q (w 0x30e42898c409873 0x125c06b8c1d095e 0x1e4107820b06fe 0xb3c18982ef05d6) (w 0x35e09b818b01ee 0x3de008800d0ee1 0x20cc41c849d1695 0x30da09bc837105e)))) (q (q (q (w 0x35a0c5c9c9185a 0xc8461740d78bc6 0x30762c7860e86ff 0x1b7a06bc5eb01ad) (w 0x278254ac4e9152a 0x27ac18f49e18446 0x21a46068414985b 0x2044111828e98c3)) (q (w 0x161441c4c659076 0x16a43a34c67906a 0x31a6213872e8e8f 0x2222635c9eb0dbd) (w 0x35a626c897189a 0x9bc2e940d78bce 0x242c2f98c5098db 0xe5c61d4c6f926a))) (q (q (w 0x265a638c0d71877 0xc4c2298c71187a 0x309410585131392 0x225a638c0d7041e) (w 0x31ce42f886d084e 0x31c6612841918e2 0x30f44cbc9c9132d 0xcb42938c7098eb)) (q (w 0x219a638c0d7072e 0x153c63bc859084e 0x145c1678c1f132e 0x303c4d7887c98f3) (w 0x44098861909ba 0x182424e857d077a 0x28ac47d8bf70c16 0x30f42f9873f0e72))))) (q (q (q (q (w 0x114c63982cf18f2 0xcb463885270832 0xb246128c43131e 0xb2618980d7072e) (w 0x44448a826901cd 0xb3c2578495022a 0x2c0c2f94115892e 0x12fc26985c3187a)) (q (w 0x125c22982cf022a 0x8141078079027a 0x4542928bfe822b 0x25e44454115892e) (w 0x272463a889518a2 0xb3c08a85210a36 0x271208ac49708a6 0x12e4290851b18ea))) (q (q (w 0x4540088c010962 0x114c18982c9027a 0xcb41b3898f1886 0x4562f180d7072e) (w 0xb2644b8b831125 0x220a1decc3d18dd 0x1d042f98495954a 0x30f416484f3119a)) (q (w 0xb2428989c88593 0x82c107861b0b86 0x28ac51a44dd840a 0xb1c3a581e912f3) (w 0xb3c30e8941186e 0xbac4e482050412 0xc9c26e85210a36 0x11ec23e84530626)))) (q (q (q (w 0xf6c1cb8b210832 0x35c08a847300f2 0x148c30e8a2883d3 0xc84617820985d6) (w 0x106423e847303d2 0x35c1cb8b21022a 0x10642398c2e83d3 0x35c1cb8b21022a)) (q (w 0x4e409880de858f 0x35c0f4840305de 0x7a608a82c706ce 0x45423e84730411) (w 0x2f6208ac1e901ae 0x113c08a41e9841e 0x2c8420c40d781ae 0x35e2f380d6822b))) (q (q (w 0x215a104c2750495 0x220a125c8590dbe 0x162163c84f086a 0x4e449d42eb88f2) (w 0x205c21a881e86cf 0x22544ce888c88f3 0x24d43a087130b62 0xc9a26ec4f3119a)) (q (w 0x17ac06b451b8a42 0x221c2c7888c81af 0x16142c08884938b 0x10c443e49c5938a) (w 0x11cc4c74a3590b2 0x2f6623e898e9607 0x20ec41382dd183d 0x114404f841a981f)))))) (q (q (q (q (q (w 0xe341938055072e 0xb5441b4c51984e 0x20ec16a8c1e98df 0x31c62c78a38983f) (w 0x30ba63ac2d51079 0x20d2628c52518a2 0x4b46314c7985aa 0xe4463dc45109ae)) (q (w 0x2c0c1c683270652 0x2262628cc510a4a 0x26f43d24c7d984e 0x1eb441b4c7f9046) (w 0x20a42c788c28f5b 0x320641e888b1122 0x1eb2641c36509a9 0x20a23d6cc7f05ba))) (q (q (w 0x20ca642c83d05ba 0x30ba643c82b086a 0x1eb43054c899782 0x1ca449a88fb1902) (w 0x30843fe4c818e56 0x174c4918c8b84de 0x14646448c0f1902 0x113c24b83130652)) (q (w 0x1d2c4bc82469903 0x32024bcc7a91866 0x30ce62880d70a4a 0x1e3449d81890ee1) (w 0x62625c84bb083a 0x343be877904cd 0x322613c825e9903 0x2e9c49d8c8d8306)))) (q (q (q (w 0x1eb2647c4b10966 0x174c642872b126a 0x256c3d24c91922a 0x225c413854f0f3a) (w 0x227a649c83b111e 0x227e6078c9104de 0x35c1898c8f0a32 0x314461984af092e)) (q (w 0x1ec462e86069867 0x1cac394893511f6 0x245648a85d318de 0x2062619c5251865) (w 0x178c6194c5185ba 0x238e47189b69867 0x1dc24dbc9eb1471 0xa4a62ec41d0136))) (q (q (w 0xb5c40a4c8f8546 0x30ce2f38c32992b 0x97a64bc6191905 0x207a06cc26701b2) (w 0x21fa64cc8190862 0x303c2188c05980a 0x303e24b8bfd17fe 0x2fec60f8c090ba5)) (q (w 0x62444c4bfb84d2 0x125c5fe8c0f17f6 0x301c30341899196 0x325c24b8c07938a) (w 0x30f418981891813 0xca428f89c9184a 0x16a40c085128313 0x1dc03a8c3900de))))) (q (q (q (q (w 0x101c631841b013a 0x624228809f08a2 0xc9c02a8529071a 0x2760678ba680ab) (w 0x248c04fcc2117e5 0x125c04e8c931922 0x16a64ad87ac813b 0xc4c02a809d185d)) (q (w 0xc6441240558312 0x62c16a8136813b 0x62e48a8c1e826f 0x1640b481bb02bd) (w 0x26c3be817d016a 0x107425d84b918ba 0xc9420381370832 0xc4c02a835f0a3e))) (q (q (w 0x9e452640558312 0x24ac6368c7e8137 0x324c303874b1456 0x614289857d0136) (w 0x12bc5ff87471872 0x31ec24b84b30962 0x4de294838d0626 0x10620bec3270722)) (q (w 0x5b412341bb895e 0x147c4e48c088e8f 0x30f4189805502fa 0x1d2452a40558312) (w 0x27244e282c9077a 0x2c0c59083270a3e 0xc4c02a8453072e 0x320202acc3301ae)))) (q (q (q (w 0x5a40af417d991a 0x1c2c00786e08313 0x152164c00d0e4a 0x2d2c41240558bce) (w 0x2d2c41c46e19046 0x26b437082dd106e 0x1df646985d28dc3 0x209a3d6c2290da9)) (q (w 0x178c02a48d38452 0x24565e9816680ab 0x256e4288a6b10a9 0x6e21b2c36509ad) (w 0xa4e149828f03ee 0x7462d981d10b5d 0x101a123c273048d 0x4d422849ad816a))) (q (q (w 0x1cf440541358276 0x163c63c4a55906a 0x21ea535c60b18de 0x20aa5e9c8570862) (w 0x243c41c4bff85aa 0x17dc2f98a410a92 0x3096065893a9813 0x30ce15082ad0ffd)) (q (w 0x20b461cc427105d 0x31fe2c28a3898bb 0x320648789731471 0x21424ecc9d9121d) (w 0x2aa4624c8411892 0x1dc1d88c629553 0x27b412d4c6387ba 0x27b62578c7a84b7))))))) (q (q (q (q (q (q (w 0xca602a85270651 0x2792646c52700a9 0x30fc63a8c790632 0x27b424b85e71392) (w 0xe34193839118f6 0xca45818313191a 0x137c06d85da93db 0x27b428d86170722)) (q (w 0x1541948b531606 0xca651587a481b7 0x36e02a851d01b5 0x306228dc61d13dd) (w 0x25b64b689e51826 0x148c06d851b00a9 0x219206dc5e300aa 0x21924f6c847085a))) (q (q (w 0x304e42b8b03884e 0x1ec260cc0850c91 0x17ac06d49c19382 0x3236381853c987f) (w 0x2092648c2d71041 0x16044894c9385ae 0xb5c411491393a6 0x223c4e08896992f)) (q (w 0x32764e286069937 0x327e4328429108d 0x170a650c96f1045 0x144a1d8c3b10776) (w 0x328e2d185c30406 0x2112652c433102d 0x209a653c4310866 0x274c6494ca985ae)))) (q (q (q (w 0x1e92655c60b1942 0x151c44788931692 0x1aba5a4c88f1126 0x181a656c4e30b02) (w 0x33c04f4a6b94d6 0x2d2449c841d1246 0x9a43fd409f8626 0x125c28c818b113e)) (q (w 0x12c42598011095e 0x17ac2f380d70626 0x29b244fc525187e 0x25e41964a6d994e) (w 0x22845588c8b1246 0x272460f818b04d2 0x420c5c313092e 0x12e425d83db1946))) (q (q (w 0x186c0c58c2f061a 0x30fc2f585e701ae 0x4da0c5c525113e 0x12c42f3832307ba) (w 0x2ff44d18b48826f 0x179c24b8313026e 0x5f43704137895e 0x147c18985e71392)) (q (w 0x12cc09b832117fa 0x125c18984b1095e 0x329c5fe41378bce 0x144c2be8b49013e) (w 0x12e425d8011030a 0x125c1868529185e 0x2fec3fd409f8626 0x179c24b8bfd181e))))) (q (q (q (q (w 0x226425d80110a3e 0x4dc04f83211802 0x35c18985e70316 0x27e2f185eb187e) (w 0x27c08482bf09ad 0x4de61f8015061e 0x42e08584070ea1 0x42c09a8905185d)) (q (w 0xc3c2f5830d08a2 0x62e1908c7c82fb 0x30fc04f813702fa 0x1dc5f684d6826f) (w 0x17ac00a81090216 0x4241b2830f08a2 0x224203bc015061e 0x1064617410b89c6))) (q (q (w 0x62c03b830d02fb 0x30fc04f813700ee 0x181c2c78ca080ef 0x4de2918076813f) (w 0x13ca0c5c9c9180d 0x14744b642bf9392 0xf6e217887e86cb 0x213c42f8cad1105)) (q (w 0x14740c543dd9122 0x62e24b8c3d0626 0xf7661e83dd1129 0xf7462085a91939) (w 0x179c0c580768b53 0x318c26b4137826e 0xc8420c832306ca 0x54084830d0626)))) (q (q (q (w 0x62e291830f0bd6 0x4260848c4309ad 0x14745d38c530b51 0xc4c3a88135120a) (w 0x148c0c581090a4e 0x178c09b84510bd6 0xc3c18680770bce 0x1de06b8c3f002a)) (q (w 0x9c449c40d7889e 0x4d6239837e8213 0x4de423843310ad 0x1520c5c5210659) (w 0x1dc23985eb06fe 0xe401a841e80ab 0x212421a887c861f 0xe5c08a805486cb))) (q (q (w 0x156291807701ae 0x17ac06d832112d9 0x15459084190bce 0x11f406b83970626) (w 0x223a02ac07708e6 0x9c4508437f986a 0xdfe1bf8866889f 0x16a642a83c9107d)) (q (w 0x20dc41a89a91029 0x1d4615688108dc3 0x265c623489f9936 0x1da482cc4d187a) (w 0x309c48280551876 0x35c22983130bce 0x15403b8397065a 0x137417889c0920b)))))) (q (q (q (q (q (w 0x1d243048c7518de 0x30f44e489c5077a 0xc4c2f585e708a6 0x1dc1cb89050316) (w 0x2c84465405580aa 0x1562f180548317 0xdfc2f983290e7d 0xcb428b8c3d18e6)) (q (w 0xc3420c81350626 0x114c2f385eb01b6 0x15406b8077072e 0x35c1cb818a81b7) (w 0x1dc06d847d08ee 0x223a03bc0550a3a 0x224206bc889063e 0x1fb43dd877f162e))) (q (q (w 0x4d6239840481b7 0x1cd20c5c47505d5 0x3c008800d0e42 0xbc60068afe85d7) (w 0x21b2194c9750c11 0x21121bfc84f066a 0xef6427883f08ce 0x324226ec9c50c11)) (q (w 0x182c3038c930b0a 0x205c2198be68e43 0x241623989229197 0x25b615182230519) (w 0x25d6401826d1031 0x25e6400826d102d 0x11cc404826d103d 0x10d42198975080a)))) (q (q (q (w 0xc7a4bac5d312f2 0x2ebc1d4871513d2 0x265e59d886892f3 0x1d32063c0c70069) (w 0x28e43704aff8e0e 0x48404a88b89677 0x48611489e11332 0x223443e8aad0b5d)) (q (w 0x2ab651c882c9173 0x2d2641a858f106d 0x2e9e41584331059 0x25da529c32f14a5) (w 0x18543014be78c2a 0x2fee15582f897db 0x2225fec5e50fa1 0xe1a600c9351216))) (q (q (w 0x1b7c0e98389020e 0x26744d8831f010a 0x234447d8b9f0f62 0x1cc439489351216) (w 0x2aac56a43878e56 0xe240e98107074a 0x2e7c3d889b111b6 0x242c3a58a2b13f2)) (q (w 0xe9630387490e06 0x222a46dc3a715a9 0x158c2794aab8bc6 0xb342054c07863a) (w 0xc4c4fa8054981f 0x2e3e2348b8e93eb 0x24d460fc9f51145 0xad40e04c278e56))))) (q (q (q (q (w 0xbc1d484ac8383 0x1814095857909fe 0x23ec39888d1010a 0x140a256c4e10e52) (w 0x24ca61ac031005e 0x242c49a85631722 0xac40d785f69723 0x1ccc31b872b1216)) (q (w 0x30ee1c584f2835f 0x30fe23582b10bed 0x127c25088b50c7a 0xe7e1cf84fe9883) (w 0x310e24b84191829 0x314e03f808105f9 0x23ec3af80851881 0x1ca44858b9111a2))) (q (q (w 0x1922631c72b0e62 0xb9c1784c7394f2 0xce427f4c7d85d2 0xb6460743398b2e) (w 0x326e39f8b17181f 0x163c51985eb1075 0x225c447854f1112 0x181c4f580d69943)) (q (w 0x163c3fa8787074a 0x328206bc889111e 0x11f420249eb8bce 0x29c64d18a709943) (w 0x213a227c44f1335 0x32443044b35966a 0x25ac1d486509947 0x181409582d909fe)))) (q (q (q (w 0x11c439881af11a2 0x9c44cd85630ba6 0x20aa653c4e1117e 0x243c41a4cad921e) (w 0xc3c064841a995f 0x242c4ce8c44861f 0x25d64e889749963 0x12b436f4cb394e2)) (q (w 0x202c40688030f92 0x311265ac72911f6 0x8bc1464cb78a9e 0x19dc3358b5f02ce) (w 0x18fc256808511ce 0x221442488370c76 0x153c2f887ed0efe 0x23ec39888d10d36))) (q (q (w 0x1cac49a8c070e52 0xe1c42444ad88de 0x231c4cf87d5108e 0x12b63958935095a) (w 0x21643ec876b070d 0x32c425685f190ae 0x12b611989c90e56 0x2744465cc6d1195)) (q (w 0x125c21c84ad14e2 0x22fa256c4c30386 0x1cac65a890b196e 0x10e426184ad1966) (w 0x2122256ca6d092e 0xe1c4234c078866 0x153c463899f0faa 0x267e3958935180e)))))))))) (q (q (q (q (w 0x21f43bb87e5070d 0x267c2f84c0790f6 0x232c64545f19392 0x174c5388a6d049a) (w 0x232c2f88b349197 0x17c62f3852500ee 0x11d419685eb0959 0x2cd453684d50316)) (q (w 0x14942f885b70b72 0x31ca0c5c5e7092e 0xcb6603849f0942 0x242c1f884c3194d) (w 0x1dfc3dd87ed0e56 0x1284599864888eb 0x21409a8c07093e 0x1dfc44288371722))) (q (q (w 0x1cac48587ed0f76 0x1ca447d873111a2 0x12b65d986e0893f 0x2e4404284750659) (w 0x1dfc4428849101a 0x1cac48587ed0f76 0x1ca447d873111a2 0x20dc585849e865b)) (q (w 0x12b223ac72b1216 0x26c40b08299048e 0x24d423a854f173e 0x1ca447d872b1216) (w 0x20dc585832c88eb 0xcb6395890b0a4a 0x1b7c29e82890fa1 0x23ec381858f070e)))) (q (q (q (w 0x231c48589b10e52 0x295439589350a9e 0x17ac23a832d0a9e 0x24d44fa890b0872) (w 0x2032144c9c90e56 0x25d4617432d84e2 0x1494451840508e6 0x31ec0be4387892e)) (q (w 0x1d042f984530bd6 0xe342a285b9119a 0xe1c02a8b2113ea 0x272424b852500ae) (w 0x1541cc857a82fb 0xa240be847b080a 0x13d202ac18b0bce 0xb743598553038e))) (q (q (w 0x19cc1c1815702f2 0x4ac32586790d76 0x7ec1d483050662 0x23ec3df831f0dbe) (w 0x1ca449a870311a2 0x322a0bec72b0e62 0x21b4441890513a2 0x5f42e9842d086a)) (w 0x222c448884f18be 0x10e402a87c50ff2 0x179c4e484970a4a 0x558316)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,139101912670389),(4,968378385838825631),(5,1387139475112747028),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,127006881923183),(17,1441185969377484837),(18,6896702635951683641015367725449234),(19,2535556246027495007352437556166660),(20,96725429042773705840017453),(21,106663500726279),(25,106663500726409),(26,106663500767378),(27,106663836401810),(28,109414427410578),(36,15089778950057228369924),(37,25300942907),(38,563010432735363132),(39,117269973957713831009583108),(40,136905372786913),(42,623996742093027874257706623071),(44,13691617436),(51,14942214005766452543494),(52,1896107259256913990),(53,25636356127),(54,25636380703),(55,106663500832914),(56,106664373272722),(57,113812473921682),(59,129758010237125),(61,16107577515),(62,1369155863465828398),(66,210030746722351),(67,195720317820963),(68,14021128878653820608619),(69,11437233557519181594646),(77,15503704247),(78,1080963974516498486),(79,1720503712730636382),(84,1878054926387961875),(85,1243039678521843730),(93,7822248248550400082056),(97,1252047977422446610),(98,106663500832919),(99,106664910143639),(106,963870386419851410),(107,74962034928230146727723098),(108,104465886920853),(109,126946509272449804040339509),(110,6789226065828525539464),(123,968387181260587166),(124,237708063293524588113007083526),(132,66527836225589),(133,138554169589859),(138,1049460773398085829),(142,25635856415),(143,210014103625815),(144,3501638963419682434022504760086342791531200516),(154,123709756711108),(155,1035944475950522470),(163,1297089471455674396),(167,123156108132508),(168,96725281694003296756662304),(173,1342132618984276011),(174,12080996517),(179,1315079681447600162),(183,103915929772194),(188,1324087980348203042),(189,1324114368627269666),(196,95119165669539),(198,69823399079013472785457310),(200,117111478722720),(215,1697925783156621341),(221,123709756727494),(223,1058459173606678686),(224,1711436583582212125),(229,1459212463790161989),(230,1441184869865873447),(232,1657386792661942317),(243,1067454278904684692),(244,9445818463005819003055),(248,104465954168995),(256,106663500726277),(259,9445818463007429755055),(260,100617461989524),(265,2292105426830165765949484571869188),(267,1369155862660497452),(271,8855482091660882788488),(286,11363464596172608692259),(290,4612100380382988632084),(291,103366375415972),(293,14094366441084967092286),(294,123709756727479),(295,846777897163530388),(301,14130485213878339026966),(329,6369414459848786694579663816376346),(340,131954214576300),(347,112162871140533),(348,1630365194897940554),(349,210012828524606),(350,139101912670395),(351,1603410125640269892),(352,11437526295343385591830),(353,2089303612203088261587729672962052),(355,1135030264822464633),(356,76171182108818195604684958),(358,208915598581789),(361,11806353088777319522335),(373,7896134315033767428217),(374,14429970591),(376,1117005968963780728),(386,14462675234789779685392),(391,122060220678306),(392,119860459299015),(396,8389533799),(399,196819762864198),(403,112163609419970),(404,563010433809350718),(405,116561924366530),(406,1053941276972236857),(412,1612345298024849487),(413,12027664488512367419458),(422,963883583378350277),(423,1035941177416278210),(424,1035945575865442501),(426,229253677752355),(428,208915598319661),(429,8265069193209423577184),(434,1053965471529771114),(435,113262516879511),(436,114362699792580),(446,1616854395545985111),(447,9298122893429356421191),(449,7343049350197241128486661276581930),(458,1067476271016558792),(463,13208364209366475874383),(465,25636249679),(466,4665263727099113608598516486242308),(472,9445818463006825767088),(473,9445818463007429746864),(478,9298167936027800084552),(482,13577312605488443662409),(483,1657386792662081613),(485,12396644407632502292552),(493,1080987063388119113),(494,76171182126842490926989436),(495,1080987069898670284),(509,881506398395621404264207106084),(517,1582216135013080628428638888443908),(518,2040040),(520,486442641329258546),(551,68727597662261),(568,1947341606001797778061369811271684),(572,1008916279908573238),(573,121510733455532),(579,139103322218668),(580,139103053717676),(581,4169459615996366512183),(583,105011481526328),(585,933444572722413705096765423620),(586,1135030265761988729),(614,11806353107469419905080),(615,4058720597063177469984),(620,25703686197),(622,1720507014756220990),(630,13208364209366475989071),(631,896282853212880934),(653,138555177173216),(664,1252047977422446613),(666,90069069184355891866329122),(668,1711436583985127484),(677,104575662488404121520398365),(688,58830785069094),(692,563009333559517239),(693,132507057873052),(694,963886874597425235),(695,139104127639708),(696,3383607),(699,138554573168874),(700,196819964190758),(712,13208350698567593484326),(724,8265096218101628436561),(733,563016481123041336),(743,237501088940082),(764,93694961005834405559975955),(766,15532464787827211018276),(783,14351864145614343290884),(784,117570471166459236979884036),(785,14499438098204019703812),(786,1769969080590188548),(787,14647012050793696116740),(788,14942159955973048942596),(789,14794631044877875544068),(790,15089787958356128956422),(791,4612194985665668808784),(792,24092983390),(793,196270409736254),(794,1603343596932210761),(795,3547457),(796,8121073719),(797,14315015698961427202052),(798,14499483139698522718212),(799,14610163604140780027908),(800,14794640053176776130566),(801,14942204997467551956996),(802,233103042428978),(803,14351918195407746891782),(804,1582216129875072045039775274549252),(805,14610172612439680614406),(806,231453774987314),(807,235302065684530),(808,1947346557762028715567063146561542),(810,2285845),(811,3252501),(814,3252503),(815,3219739),(819,210474893807931212680870805508),(820,3219749),(821,3252517),(822,15532644931812305838116),(823,3350821),(825,3252519),(827,3186987),(828,3219755),(830,17614096474918247351157474233877225490),(836,20737630264),(837,3449141),(838,20871847992),(840,3449143),(842,4612172463818503004233),(843,3547447),(844,3383611),(845,3416379),(847,3547451),(848,106663500726289),(849,101167350997015),(852,210013231210555),(853,3383643),(855,34156213174252132622835785),(857,1342104577746755623),(858,3252551),(859,4464621033075992297528),(860,3187019),(861,3219787),(862,3318091),(866,3416405),(867,3449173),(868,3514709),(869,3383639),(870,3449175),(871,3514711),(873,3416411),(874,229254751731762),(876,3514715),(878,2580789),(879,210013902397502),(881,208915598811196),(882,8892402629997261095087),(883,14056855885013754445856),(884,927843789497942074),(886,544994935116857380),(887,210012828319775),(888,495455339551440964),(890,208915598630941),(892,2040009),(893,463924643997802569),(896,563010433741979690),(897,3416427),(899,3481963),(901,1035941175671111782),(902,7748157799204035661956604951134214),(907,3481969),(908,1085478023464353958),(909,227055728476210),(910,927840490963058740),(911,900826588974825544),(912,1720507014487392350),(913,209464213651524),(914,1135020367473262716),(915,927841590474686518),(918,563016481458847800),(919,954869784503271508),(922,963883581633183830),(923,107605171330660042675683332),(925,170427993727014),(926,1711436585125765173),(930,107605761446326966176481300),(931,103366442524845),(936,1116991672023973949),(937,132507124949175),(939,12148048020),(940,1720437187243892823),(941,14295670948),(943,25502392365),(944,16712081633),(946,210013231210551),(948,37782916625420250870333460),(950,139104396091548),(952,118210520432786),(954,1117015867252965428),(956,113261375971486),(958,4464382312605236477972),(960,8302039254095380144290),(962,8265105222005637136505),(964,1396149973036736550),(966,968378385838825619),(968,210013633912911),(969,14295793821),(970,118209782390950),(972,544997684500004920),(974,210013029621815),(976,131957099831405),(978,195720318378052),(980,210019204644958),(982,1878054926186668087),(984,1603407919570575428),(986,109411956125732189210689610),(988,25636356155),(991,196819762864166),(993,1035950524204638402),(995,1032561981787847661557481783300),(997,1387141674270367780),(999,113262516822174),(1001,1116993324109987942),(1003,1004407182790541471),(1005,1044948926493917320),(1007,569483248557709473859642834972),(1009,195720250826797),(1011,122060220588191),(1013,131405465313438),(1015,8560329686730864517286),(1017,8560244123836442230920),(1019,8265046669712856170646),(1021,104465954169007),(1100,136354475983060),(1101,123159664599125),(1102,100067638714425),(1103,623996741834759918932791853124),(1104,123159665246329),(1105,14295793845),(1106,101167217795220),(1107,117111143178387),(1108,14430027959),(1109,100616052588680),(1110,544989436484976690),(1111,544989436484968498),(1112,3121509),(1113,127006345191574),(1114,14462598659850004201478),(1115,1582191371073917402547305542893572),(1116,911196413097301902847384584298),(1117,1008922878186094661),(1118,127008492937417),(1119,208915598770229),(1120,208915598811189),(1121,210014103363639),(1122,3088695),(1123,23891640325),(1124,1612350796187099174),(1127,3984978655114875707442),(1128,3481959),(1129,1116992771199557683),(1130,118488823913956090365214726),(1131,4169446102448839639090),(1132,563010433742094389),(1133,12175278980096028401733),(1134,1630365194897940522),(1135,2711877),(1136,1342104578082299938),(1137,102266796671027),(1138,195720318345252),(1139,1603335349118509092),(1140,17181909173),(1141,136905372795105),(1142,116554340130821),(1143,3137879),(1144,127008023060630),(1145,23891599365),(1146,13208364209366475857993),(1147,8892375602350102462600),(1148,544996034964029478),(1149,3383679),(1150,66527835938872),(1151,544997684231520312),(1152,16712007861),(1153,100617462005910),(1154,123709756711093),(1155,14899929247),(1156,33249260510082084213694514),(1157,3416445),(1158,120960574922947),(1159,208915598639163),(1160,1121500773102297238),(1161,508966138702184496),(1162,188182603630512922330168164356),(1163,25300811838),(1164,25636233278),(1165,16711753909),(1166,4612194979067525242953),(1167,3088705),(1168,1035937872303890517),(1169,14765695157),(1170,25703686200),(1171,1008926177526521949),(1172,66526762221624),(1173,3449209),(1174,2629943),(1175,120960574922953),(1176,1040453574143320214),(1177,195720318345284),(1178,3416421),(1179,1603350193397932105),(1180,66527836225592),(1181,113261375897751),(1182,3416373),(1183,11843079942089057124372),(1184,140754199961781),(1185,1612398075388420194),(1186,130857454854319),(1187,1080966173539803194),(1188,1085498367583903945),(1189,210013231177790),(1190,130857454854327),(1191,196820165517350),(1192,196819494158374),(1193,196819964190790),(1194,196820165517382),(1195,14056689230934203318292),(1196,37782326334113491792052260),(1197,1008923978503880788),(1198,210013633888335),(1199,544992184458739750),(1200,4612172461069388365874),(1201,1035941177416278213),(1202,23892639749),(1203,11585118262331840045082),(1204,208915598811195),(1205,13208364209366475923529),(1206,11585118262331840045098),(1207,25636356151),(1208,210013231177783),(1209,3137917),(1211,9445818456959444811977),(1212,4169450608248899756111),(1213,140754200363189),(1214,27918278712),(1215,1085495069049020623),(1216,25636487223),(1217,128651249950725),(1218,1013428127551529110),(1219,101167352012950),(1220,8560118008750942740616),(1221,116556353429509),(1222,1139547060199948383),(1223,121510263562434),(1224,1085495069048692899),(1225,8560329682882506653832),(1226,470968576149796767899684002923542193684484),(1227,1080981572541161584),(1228,11437247068318063804438),(1229,208915598639157),(1230,208915598762076),(1232,130857387614409),(1233,117661166936149),(1234,1387175209643450404),(1235,1441184320042999840),(1236,210013902397495),(1237,11437260579666835972118),(1238,14765695133),(1239,195720653922372),(1240,208915598762044),(1241,101167217803285),(1242,195720251088973),(1243,24092983355),(1244,14647124667723489001476),(1245,1603340297793282121),(1246,1053942376752324662),(1247,13577312605488510935113),(1248,1035896640953155644),(1249,4169459615997507592265),(1250,131957100691567),(1251,4058770141606545268804),(1252,15705358435),(1253,195720318378020),(1254,1044962120432017571),(1255,136901479940246),(1256,14899929271),(1257,210014305083486),(1258,900818887359766580),(1259,210014304608303),(1260,68725785722939),(1261,11363464596172743024660),(1262,936859232539041861),(1263,68726725263419),(1264,1414164371814653978),(1265,1612349146650828835),(1266,594281949503896141944503271492),(1267,118209782218888),(1268,3449191),(1269,1135043460976042104),(1270,1035945575462150246),(1271,2097401),(1272,117110606332085),(1273,508967237945376838),(1274,13135131245652913725538),(1275,210563859537958),(1276,563010433742258268),(1277,228705801322558),(1278,4058725100662133604402),(1279,33249076024624198285975602),(1280,17181909233),(1281,1121514516997472392),(1282,1071984270166646959),(1283,1657393389933281360),(1284,11363757330148522106900),(1285,25233924149),(1286,4058770141606411051078),(1287,210564866080828),(1288,25569468472),(1289,563016480049299512),(1290,563016481123303480),(1291,25569378398),(1292,563010433809367132),(1293,1711436584052023349),(1294,851282596235452572),(1295,16711753912),(1296,3137905),(1297,8560329682882372329608),(1298,1040435979876753583),(1299,230905831194684),(1300,17181909175),(1301,3449189),(1302,563016480049266741),(1303,563000534647611414),(1304,16711999669),(1305,68726859595835),(1306,1053965472335077482),(1307,1612349146651091017),(1308,25636487227),(1309,1080962875004870708),(1310,25637544127),(1311,1396148323836420134),(1312,1053944575775555645),(1313,122608365813934),(1314,112712626946228),(1315,210012559884319),(1316,1040435979809480854),(1317,1414163272303042586),(1318,127006345199799),(1319,981901272838471763),(1320,140754200109240),(1321,14429184071),(1323,210013902397534),(1324,1720433888440623195),(1325,210564866211900),(1326,127557309112516),(1327,1711436585126076507),(1328,136902687850646),(1329,1044949476249239623),(1330,563009333358198839),(1331,1053958868621434964),(1332,1396148323769171990),(1333,1720503715952541790),(1334,123159531028601),(1335,1711436585461702716),(1336,117661972889721),(1337,210013230948383),(1338,228705801035831),(1339,11437481256048577101871),(1340,1711436584387518493),(1341,981901273375367252),(1342,15532428756830967447588),(1343,110513267933332),(1344,210014305083451),(1345,127557309112518),(1346,1044957722989633672),(1347,11437260581316170539046),(1348,17181909193),(1349,119861129519199),(1350,123159933796447),(1351,126458199302230),(1352,15385620503041577467954),(1353,126458065084500),(1354,481941790480908338),(1355,3456766605433942619774236396823993001365864454),(1356,1878054926186668085),(1357,104575551794423932041486355),(1358,15121510078609214046209153087049875460),(1359,27918057531),(1360,441404446032224311),(1361,1582216135013560243774555336785924),(1362,1135024762164027489),(1363,1008905278282342452),(1364,123159665344712),(1365,126458535051366),(1366,1720491618371223636),(1367,15121652085187000624538223610226065412),(1368,118210252177591),(1369,8560329704875088339145),(1370,1878054926790713394),(1371,1369155862660497451),(1372,210013029621791),(1373,127008023060663),(1374,139102851514458),(1375,837769594638147638),(1376,14429184023),(1377,139103254167648),(1378,1396146674501828646),(1379,981901275120279642),(1380,1080990369439408224),(1381,3137851),(1382,1720437187243630647),(1383,1085496718316462281),(1384,441402797100351538),(1385,1896069325031907378),(1386,12175256455500821782597),(1387,128657222557782),(1388,1603340846676647972),(1389,1819483939358957602),(1390,900818889641467956),(1391,963869284424654900),(1392,136355146301539),(1393,15348659377334850609202),(1394,14499523693536048365572),(1395,1053965465556934752),(1396,1071983719337238694),(1397,1008905280698359860),(1398,128654940856372),(1399,120408603852852),(1400,9445818463005819084976),(1401,136345952116743),(1402,968375087236546696),(1403,1116958684795887670),(1404,1117021365884354671),(1405,196271215050812),(1406,14057387292175181996082),(1407,3137899),(1408,1270064574820999191),(1409,1035945570160394325),(1410,995396683255939208),(1411,14429904991),(1412,963880283500650548),(1413,208915598368813),(1414,210013231226939),(1415,6369374840931900075437192479227932),(1416,1396148323836420118),(1417,777511577262185825678112555031),(1418,114859537981652103437107245),(1419,1039907414219230883934222991364),(1420,139102583078998),(1421,1035949974515138614),(1422,1071983718196240559),(1423,14429904967),(1424,128106796474565),(1425,72544109475046431921832072),(1426,231454110531634),(1427,14462634706242028232770),(1428,14294949909),(1429,15532428756830967447572),(1430,120960574906568),(1431,11584834534455803854867),(1432,900818889641566260),(1433,1711436584387567645),(1434,1135023667752697977),(1435,139104327958618),(1436,70126184003807081819349128),(1437,14094366441083223064686),(1438,1878059875398467634),(1439,210014305083454),(1440,139103322153108),(1441,210014304690223),(1442,123160268906652),(1443,209463542431794),(1444,1053968769125048378),(1445,62129588387908),(1446,11806479219254102523949),(1447,14315105791298295660616),(1448,1720503715951943774),(1449,123709756711060),(1450,3121467),(1451,14056842373115293614154),(1452,16711753911),(1453,15385543905566645510197),(1454,1947341606001797778061369744162820),(1455,1342130966160039973),(1456,6369414459848860486064506487029797),(1457,12765570287955625025562),(1458,210014103625807),(1459,1035950523265114309),(1460,8486506694834220736662),(1461,1085496718383702182),(1462,210013633863759),(1463,197369719955543),(1464,1153045214430625887),(1465,9445872500154973200592),(1466,11437233557518980341782),(1467,563016481123033144),(1468,1724175665335251888982071854546948),(1469,1008907482070941832),(1470,230905831325756),(1471,1711436585126027349),(1472,1751954682080706564),(1473,563012082405703748),(1474,1711436585126027341),(1475,14094708618988599263279),(1476,911217564834510596294926811183),(1477,210014305001551),(1478,1711436585125978189),(1479,208915598680141),(1480,229256563843149),(1481,14094708618988599263263),(1482,14352066847730554765318),(1483,199019188805674),(1484,7158066364011610873909),(1485,7748118180286484955518932774682630),(1486,16711999672),(1487,195721459228708),(1488,4612095893827939188789),(1489,11806479191216153337904),(1490,1787985130246430754),(1491,954873084648562746),(1492,1441211808303480877),(1493,123709488226505),(1494,495452590168326182),(1495,1657386792527847503),(1496,25300811835),(1497,208915598770235),(1498,25636429871),(1499,210014304657455),(1500,16712007863),(1501,123709890928812),(1502,1135028614817333413),(1503,9298154425777735008437),(1504,14429962423),(1505,959367887847694493),(1506,1085494517682479270),(1507,145655974592827369775372087065332959723524),(1508,68010010358603125854814358),(1509,127005942538390),(1510,123709353722004),(1511,127005875413142),(1512,127006345191605),(1513,1035951073825595494),(1514,1085498917339250839),(1515,1076489519061254295),(1516,1139532216458059970),(1517,11806479191216153337888),(1518,1040449724778561682),(1519,855785096552431775),(1520,1157548814259364036),(1521,855785096552505494),(1522,122113314201720868131143712),(1523,9335137992517187502281),(1524,139102516609205),(1525,68727597834293),(1526,9335137998564702781628),(1527,9298194960917522522197),(1528,3456755715068729765043245875887660757487321092),(1529,74962256307204769859534900),(1530,900818889641484340),(1531,13135162773048992120900),(1532,1080987063992320085),(1533,11806195461140892614685),(1534,16979017745),(1535,109963645616191),(1536,1878102211830980715),(1537,1135024767264325753),(1538,1080990369439522912),(1540,14020606488585171869788),(1541,1117015867252473951),(1542,8855473093253559672903),(1543,63140865311457343957919810942190796804),(1544,1035951073959657567),(1545,1035945576267456614),(1546,1135030265761988703),(1547,136901815607460),(1548,520010941697286677950813439790964336017412),(1549,25703686199),(1550,1720433888440598590),(1551,107602995164388670314029154),(1552,136351656124469),(1553,13893099706),(1554,113261980008599),(1555,113949855717365473481236578),(1556,963886880972759098),(1557,13135216819544397938756),(1558,210563658211398),(1559,136354475983048),(1560,1080966173539754042),(1561,102266662002749),(1562,196819494387719),(1563,14094393462683537686590),(1564,963872582959538234),(1565,1603335349655412804),(1566,138554573144173),(1567,208915598680093),(1568,63140865341173042835425738520096980996),(1569,1135030264688246879),(1570,1053958874460004458),(1571,1135024768069632121),(1572,1008923978503880790),(1573,1135030265627771001),(1574,1135043461647220856),(1575,1711499815500619836),(1576,954863182198333499),(1577,175926021652497),(1578,1008922877246775354),(1579,72543150109230114912059504),(1580,12617949332),(1581,74962256307206961366515768),(1582,963886880973070394),(1583,1135035764393869423),(1584,6937178365188859002608141187301398),(1585,933444572353505865011547914244),(1586,777501304935034428973220593690),(1587,1080990366889271354),(1588,7822293274650800496727),(1589,197369518678078),(1590,25233924151),(1591,128655343566911),(1592,210013902397499),(1594,138550948364351),(1595,1053959974776938602),(1596,126456320278591),(1598,9150512907099087233144),(1599,210014305050683),(1600,68726859464763),(1601,77379849651506592546889925),(1602,1135009372893577279),(1603,1008916280177008698),(1604,12752183462),(1606,15385080012813586153514),(1607,94905288791508336031121434),(1608,126456051843135),(1609,131953610063935),(1610,102266795712570),(1611,128655075131455),(1612,1008922876978339894),(1613,571695147338808715857160814558268467757060),(1614,1720507014756221022),(1615,1035945575461994593),(1616,139102919499972),(1617,1720501513707438182),(1618,900819989153095734),(1620,136351656640575),(1621,1720507014755827806),(1622,14020426318207704072264),(1623,14020561426196525269084),(1625,930998013006223356013441351801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473926,get4 s2473926 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473926 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5f63f188b106b1 0x32ca02ac05513d5 0x2f920c5ca71095e 0xb6c23880670206) (w 0x58c14941fb9336 0x7ee15681fa8513 0x30b21c3ca2b183d 0xe362c78607074a)) (q (w 0xe963b387d51092 0x219c3b787dd0719 0xea60818150871b 0x27b41d2842d0719) (w 0x934411438d9806 0x163c5a482dd06ca 0x62a1b2c6070c16 0x9a45368c450112))) (q (q (w 0xd5c18f40898ba6 0x2241c3832d0f62 0x24ac48589f50ba6 0x1d2c3a48a2b13d2) (w 0xe342f589c906ca 0x149402a85e7074a 0x153c4ef40898872 0x17ac0448885106a)) (q (w 0x1012044c0550bce 0x11cc3a58a2b13ea 0x317c59a82c70c0e 0x1542f389c90112) (w 0x35c44b40898a4a 0x10e402a85e70112 0x20cc111880880ab 0x20bc11188048113)))) (q (q (q (w 0xa6c13882f681af 0x1562f180548317 0x24d449e83fb0da9 0xcb6008835a858f) (w 0x1c6a1abc37108a1 0xcbc4a8435b8446 0xdc604980aa86cb 0xe1e434831910d9)) (q (w 0xe3642d831910bd 0x9342f389c51675 0x15439488fb074b 0x3024636882887f7) (w 0x114c485824d0bce 0x11d43a483a488eb 0xe9602a8c4d07f6 0xd8626a83610831))) (q (q (w 0x17ac30c8529074a 0x43c12443a580aa 0x109c1c343fb821a 0xe3462683a508eb) (w 0x31fc41e43a580aa 0x934432449f912a 0x1cb413784271042 0x114c1b08c12895b)) (q (w 0x221c4458857095a 0x18646268529074a 0x2fac405436180aa 0xe321d2c8871116) (w 0xd842578c1308ea 0x4d21b0c055189a 0x7ea23ac4731906 0x2e4431b8b170ebe))))) (q (q (q (q (w 0x24ac2cb85991216 0x174c49c872b0e66 0x1e0c3de880f04e2 0x4220fdc3190fe2) (w 0x7ec44a88130b0a 0xe941f884c30872 0xd8423a8497120a 0x15430c8c4d0a52)) (q (w 0x312c18c8bf88213 0x31340848bd3071a 0x138461341fb80aa 0x2dc01d8af486c3) (w 0x209423ac387074b 0x174c636842b04d2 0x102a256c31906c2 0x25743af8a79010a))) (q (q (w 0x2e4446888fb162e 0x1ca44958c631216 0x9c42e9872b0e62 0x1ef443f84ad101e) (w 0x102e18c87f10f06 0x10ac13484751051 0x220c1b085d318da 0x310c30343618816)) (q (w 0x234447d8955065e 0x204c50587310e52 0x102c44a858506c2 0x16bc2c68c4086c3) (w 0x1d7c2f984c708d2 0x1cac398890b0e2e 0x31b458d440b8ab2 0x1fa424b8c110816)))) (q (q (q (w 0x21ec445877b0f6e 0x163416d87de8817 0x2e2c305846908d6 0x23ec3af85f30c0e) (w 0x156439587291216 0x21941d2880a88eb 0x10ac13482711042 0x102c23a85d318da)) (q (w 0xd84443888b10f6 0x3134294810903f6 0x9b44d5405580aa 0x7ee2f389c48213) (w 0x248a1b0c5e7189d 0x79c23d43a588a6 0x2cc0a68a7e83cf 0x9c4405440b84fe))) (q (q (w 0x28e44c0881488eb 0x12b656f880288f7 0x19fc0bc8b5f0f95 0x55c0fa86290cea) (w 0xc2c632828d0132 0x193434d894f12aa 0x1d2c3a4868b13d2 0x20ec16a82231472)) (q (w 0x138440887c10f0e 0x178c02a41f58b0a 0x15e40f785b080ab 0x7be46887170b12) (w 0xc2e42783bd1959 0x215a1dec433109d 0xa844a344c788ce 0x392294c5f30bee)))))) (q (q (q (q (q (w 0x206a2dbc1310272 0x31b42dcc819084e 0x186614d877c8be3 0x135a370c4e90f69) (w 0x10b441747b1829a 0x138440547b59056 0x1f461c48c3a8f97 0xbe40f6811b0cf9)) (q (w 0x15fc15c467d85ee 0x9bc41148cb90ae 0x251e569886a919b 0x278437080e906ad) (w 0x173c322869f0e0e 0x163c42c43578446 0x267e628882c92eb 0x21644ba854f1465))) (q (q (w 0x21b24f5c85f105a 0x148c02a49ed8832 0x2b4e212882a94ab 0x27924d9c1611365) (w 0xc641c6884b0636 0x179c52a80550a4e 0x1094293884e93cb 0x279442f886d00aa)) (q (w 0x212c34a887e93cb 0x315a57ac319071a 0x1dc4514b1b801e 0x225259ac5e70aee) (w 0x2bd41ee4b3b8b0a 0x2cec50643dd987a 0x283257ac85f109e 0xc6442d884b138a)))) (q (q (q (w 0x179c1978c3d15ea 0x149c52a89e50832 0x10a443f49e580aa 0x10a44004a0d9096) (w 0x486168812095eb 0x4d403b85e70aed 0x1dc09a851a9717 0x279452a85e70aee)) (q (w 0x3405d49e580aa 0x2a8c30440bb9276 0x16bc08382a50786 0x1d244e08b83078a) (w 0x211c600831b0e26 0x1dec4e485270502 0x152442b87e90f6e 0x222c2f38885138a))) (q (q (w 0x279441a8a55110e 0x149c42343c380aa 0x29bc39f8a2b0c6a 0x179c44288870546) (w 0x295402a83c31016 0x27944458857106a 0xf1652a8b350787 0x1c5c1e481fb0b5d)) (q (w 0x1cf42938741108e 0x2e2c43d83c51016 0x221c41a80550ab2 0x29544f2888b0786) (w 0xdf61be8a3683f7 0x20320fdc5e303f5 0x7ec2ee43c38a8e 0x152613b85dc878b))))) (q (q (q (q (w 0x1ee44e0ca990e91 0x2cac58b49e587c2 0x2cae3268b1694df 0x220a1e2c2850789) (w 0x2d741474b35980a 0xe3442b4b5d962a 0x2cec4db89549717 0xa142ec49b7912a)) (q (w 0x8fc1ad86868bb3 0x1abe2a386ae97a7 0xb5451c8acb13c1 0x221435788469597) (w 0x175a357c87b110e 0x23c14945d78c26 0x2fe624e8a5697cb 0x300e16c85990c19))) (q (q (w 0x301603f808105fd 0x236a56ac38115a9 0x63c0c648db8702 0x301e1118c8e831b) (w 0x266223fc47f1359 0x88c3b449998442 0x26b613c80e08ed3 0x199a164c0110591)) (q (w 0x231c39b4667803e 0x235604088d48e6f 0x2fc2013c02f004d 0x2fe12a80c1017e) (w 0x2392060c27f17d1 0x22625f4c55d02ca 0xf645314bf1878a 0x5c42ac88930a06)))) (q (q (q (w 0x9a40b0803b0352 0x109411f8243109a 0x23442fa890f07fe 0x1c6c32287390d0e) (w 0x21741f0888903f6 0xa6c5f8822310d6 0x298e1e2883b112e 0x298a541c3d91505)) (q (w 0x298e1e2888909c2 0x185421289771099 0xb541ab4c0988ee 0x11dc41d88890a8e) (w 0x8cc0fa43579126 0xd5c449883b0536 0x21741f088891812 0x2fc453183c510d6))) (q (q (w 0x7d61e2888909c2 0x28021abc5230b7d 0x3c39746118c22 0x44007871e9403) (w 0xfe411f471f801a 0x4ec0998a6094c7 0xec2938a85097e 0x280225fc1f51552)) (q (w 0x1e72500c00d0022 0x30c441e4a6192e6 0x17141ca85be97e3 0x242c34d8b5c872b) (w 0x277c3dc838b0e92 0x217c14d89d905aa 0x171611187d90ed6 0x81a1abc21b06ad))))))) (q (q (q (q (q (q (w 0x81e30b852107b2 0x90c31f81530c4d 0xf941fc8b15051a 0x1934485869b07ce) (w 0x1ee43a587490d16 0xb5414d846d08de 0x1dbc3d5886d13b2 0x10e42e289e50fba)) (q (w 0x12fc24b82230986 0x238a1f2c5e303ea 0x22fc39f864d04fa 0x81c29085450bbe) (w 0x30c441e82330c2e 0x20b42f18ad3107a 0xf944178c290dd2 0x7d425f84b10966))) (q (q (w 0x21944f2883487cb 0x7d424b83e510ae 0x9e0138ac487cb 0x25b4321867f02b5) (w 0x1d24485869b162a 0x277c305846d08de 0x222c0f58c7913b2 0x13843bd87e90e16)) (q (w 0x130c24b84390b8a 0x178c2e584b10966 0x171427088348b8b 0x7d60fa84bf07ca) (w 0x1514407820713a9 0x125c57789df0632 0x12cc258871d1016 0xf9640283c51006)))) (q (q (q (w 0x185c2cf854506ad 0x217c4f5838d13be 0x12cc2588a01092e 0x205a1c6c5e3078a) (w 0x277c2128545040e 0xf8455087271052 0x12cc24b86171282 0x81e1c683c50962)) (q (w 0x1d2448582a106c1 0x246c42743618f72 0x125c103842506c2 0x81e270838d078a) (w 0x185c433859f06ad 0x277c1c385450a9e 0x125c103886d0e6a 0x178c1e284b10966))) (q (q (w 0x179c442420787ca 0xf1424b89df0a9e 0x25ea103c2071556 0x30c456985210c2e) (w 0x178c41a882f107a 0x81e10387ff105a 0x20a21abc4e11541 0x25cc4d8409d813a)) (q (w 0xb5c1358b2a86c3 0x18dc17e438d8442 0x9ac013838c87cb 0x84c2d940278442) (w 0x149c10f44b18792 0x148c2ee44b38502 0x167e4e2860c897f 0x17da116c22d0c4d))))) (q (q (q (q (w 0xdc13145c592ae 0x1f3c13146e9806a 0x255e06789868e17 0x325a4c3ca0f0e41) (w 0x167c648859f14ae 0x208c2a388248b3f 0x26ae13589aa93ab 0xc7a1e1c3c3101d)) (q (w 0xb9c3fd49df98d6 0xf744e286ae8ff7 0x29421eecb8b1392 0x179c1ee46af84f6) (w 0xf762f1861d0d5e 0xc2a357c92110ad 0x1c843a4890b085e 0x125c1ee8b8b166a))) (q (q (w 0x1be42f185eb078a 0xdac1c883de8617 0x3244305439186da 0x298c2fb409f813e) (w 0x2b8c485893d0daa 0x88415682d704d6 0x27962a7880c87bb 0xc2c4f5c5230819)) (q (w 0x86c0c181aa8617 0x9f43858ab09403 0x1fb4324470b819e 0x215a324c77f0f76) (w 0x28ec409477f92ea 0x9ac2e249759016 0x2744104a0f8442 0x26064e289809477)))) (q (q (q (w 0x2192528c11d05f1 0x1f3c1304387870e 0x20d24e7c27b139e 0x7d41034a6397e2) (w 0x7d618585d10bd6 0x2422103c1e10b8d 0x153c64b4aab87c2 0x2bbe212880495a7)) (q (w 0x14f252dca5b0c15 0x17ac1e24b1589d2 0x7d618581f5095e 0x273a185c27b0ff5) (w 0x142a185c30b1276 0x21621e2c50f0fd6 0xd2c20c47fb8b02 0xdc01c850e939f))) (q (q (w 0x14ec57f8608806f 0x16042a384e315ff 0x1fee3fd885a9657 0x142e1db83bb0a15) (w 0x3a5aec2d71051 0x1a444d549919322 0xfee1fd814e97e3 0x2a1e41c8a871049)) (q (w 0x9ec604c7ef1499 0x169c4a24c13830e 0x9544968bda928b 0x307e4688950925b) (w 0xa0c45180770bb9 0x248c05b828303ce 0x309e057840883cf 0x283a614c111080d)))))) (q (q (q (q (q (w 0xd441c84a0f855a 0x30b657a880486a3 0x1df20c2c1850a21 0x153c44b4c3b855a) (w 0x26c441b4c41911e 0x312e13888009887 0x314610e816d0359 0x98262bc435109d)) (q (w 0x17341474c6384ea 0x31ce51b882e98d7 0x20aa63dca3710c5 0x237c56a4c7398e6) (w 0x1c0c58a48df8396 0x2254370888a95ab 0x22744084c7f9122 0x254c4454c839842))) (q (q (w 0x323e01d8b389917 0x324613c803b1401 0x69a44fc89f112d 0xec06f4ca78076) (w 0x16a62d4885a995b 0x1ca20c2c51f0309 0x9a45f1435b86b6 0xa7614e863c97c7)) (q (w 0x207a658cc6d1031 0x32c6658843118da 0x1eaa659c31b1099 0x32c6314cb5884e) (w 0x15e60bb857898c7 0x85610a854d0b61 0x257a2a6c5890af1 0x14744bd457984de)))) (q (q (q (w 0x2e362af8b8c92f7 0x32de42d84331095 0x32e62aa85570c7d 0x206207cc11b01f1) (w 0x4458d4ca5994a 0xf3e1e78a5c9637 0x1b0a52eccb310b9 0x19be1e581670cde)) (q (w 0x2042361c5810571 0x2c5a3b4c83b0ed2 0x2e740fa4cbb8d22 0x2e7265fc285197b) (w 0x26e42384cc1850a 0x8d415a86d50c7e 0x138c4ce89b10fa2 0x2e7c0b187e31216))) (q (q (w 0x5fc0d44235926a 0xd406a899d82d6 0x3541a187f281ab 0x5c0b58989001e) (w 0xf8c1f08860802f 0x1fce2188b3481ab 0x224c44488c9111d 0x330e2db83fa9193)) (q (w 0x39a609c51d1825 0x64c0cf825f1986 0x9f405b875b0bba 0x64e1568a6e81cf) (w 0x21e4441845510bd 0x156c027419f924e 0x249e5b4841a809f 0x10123a3c74700b1))))) (q (q (q (q (w 0xbcc2674a6f8bf6 0x207c24c83c91226 0x325c40e881713aa 0xbce30482d71926) (w 0x133e02b8b2114dd 0x151c4ea8c971355 0xb5c4d543c38786 0x275640088171227)) (q (w 0x20921e1c3c3137d 0x29be649880f1356 0x244e4048913103d 0x1c5c4ea8a6f0786) (w 0x167c3a5874d0d22 0x2f424b85e1138a 0x184c267841d0832 0x167c26282f2899f))) (q (q (w 0x244c1e1871111f6 0x328a179c9c513aa 0x125c20c832f09fe 0x1a44468874b0b3e) (w 0x29ba1e1c9c50d26 0x17844e483c305e6 0x2f402c839900ee 0x10142038927016a)) (q (w 0xbce30984cf0912 0x280c176819d04c9 0x1e4c6508b45097a 0x27444548927076e) (w 0x147406082f3019e 0x184c30885270baa 0x255441a42ed93de 0x24fc4d342f39072)))) (q (q (q (w 0xbb420643c38536 0xb5c5f8874a899f 0x8841e1459f92de 0x1a4e06a8a4e8787) (w 0x21ca388c2d71039 0x20a2489c8790a9e 0x310c41e493f937a 0x275616a8c94937b)) (q (w 0x35634980d510a1 0x2402349cabf1051 0x23ec3b245158a2a 0x29be5e2893a949f) (w 0xa7255fc49910f1 0x23ec3d4429d853e 0x12644ec4b458e72 0x14e029849096d3))) (q (q (w 0x2df2248c5eb105d 0x2dbc4b5466d8cda 0xdf62c2837c92d7 0x23c44a480cd17a9) (w 0x2ac409883fa96df 0x10721fdc2831406 0x280e28583c50276 0x2df620b813b0789)) (q (w 0x33406489910069 0x32400b8038806b 0x5e01d827f019a 0x1ee0ae807b0345) (w 0x27bc2ee85230c39 0xf6420e878482bb 0xe4019893b06da 0xbc40078011001a)))))))) (q (q (q (q (q (q (q (w 0x2f5420e82ea97ab 0x4400680391276 0x3da5eac2f1001e 0x149417540f7801e) (w 0xbae5ea82f101ee 0x38c39a80b718d1 0x9a4138871d083a 0x3401c80331276)) (q (w 0x2e625eac00f0022 0x1ccc31b82f917b6 0x2dc167871d0ba6 0x39407182650282) (w 0x2f54019893b0ef2 0x4400684270e5e 0x9e41788735001e 0x1df461d8b9897b7))) (q (q (w 0x23043924b998146 0x1cac4858b991682 0xbac00c82210ba6 0x109c397878517aa) (w 0x1cd40078011001a 0x2e665ed872705e2 0x114c241872d0e49 0x2e6438e4bdb9246)) (q (w 0x1e14213872f17b6 0x4417580190e6a 0xbc45ea800f001a 0x3c00680110ee2) (w 0xbae29088f68033 0x2ea178c2850031 0x1c7c17582f10966 0x1cd42118425065a)))) (q (q (q (w 0xcc3bc872f01ee 0x3c008800d0072 0x287c00c40bb8032 0xbae544801881ef) (w 0xe442eb80370591 0xcc07b82eb0baa 0x3c008800d0072 0x6201bc5ad0032)) (q (w 0x64a01cc2f10bb6 0x3de16b826b0442 0x44007800d0dd1 0x28c07b871c8593) (w 0xac49d80e3016e 0x3435080330402 0x1c9c05d8011001e 0xcb430987250592))) (q (q (w 0x1c7c17880390852 0x643b88735006e 0xae006800f0022 0x38c0868761029d) (w 0x34019893b01ca 0x2c6c00c8011001e 0x3600c82850056 0x3e1ec852506d9)) (q (w 0x2c5a008c1d9034d 0x2e3431e402b84e2 0xde2a388488067 0x24041fd819d0f29) (w 0x2ee2ac8a5e8073 0x1cc038806f0019 0x1c6568880480df 0x18ba039c3e91211))))) (q (q (q (q (w 0xa4a086c3c908b2 0x80633c862301de 0x7fe30381ff0c15 0xb4017808b0f35) (w 0xbae06688f08593 0x33c4f381330fed 0x1c6a178c03b13a2 0x29a427e81751372)) (q (w 0x248a196c2290ae2 0xcfc00b4391977e 0xfee592874a802f 0x3a259c3e312c1) (w 0x2b04588400f8076 0x175e49287a889fb 0x23ec2b884fd0f39 0x3344c88bdc89fb))) (q (q (w 0x25fc20c841b0192 0x33613a8ab08193 0x32317c4a310f1 0x2daa2d1c5a30b42) (w 0x2982350c1870a32 0x224a374c5f30946 0x169c006471d8b02 0x126442245a58b4a)) (q (w 0x1c9624c8a608e3f 0x10621e2c50b0789 0x151c35b450b9406 0x2e424284068e4f) (w 0x10745be84188173 0xc9c453806e8e5f 0x106425a872e8e6b 0x20ea3b8c3490e5f)))) (q (q (q (w 0x6223bcc8971902 0x2ad2008c1690022 0xc442a1418989d6 0x1e7441943118bce) (w 0xb7c30444eb903e 0x17a464e47858b32 0x30344a847f78c2e 0x80445a48a78632)) (q (w 0xa3c1468125038e 0x71e5a18919167e 0x210a100c4991431 0xd5431348f7943e) (w 0x24ee21788429213 0x193447382390801 0x211a4c8ca2b0d8e 0x279e425884f0632))) (q (q (w 0x10040b080a30ead 0x1d5e51586c709ee 0x125c16b89d10139 0x25d204ec6070c12) (w 0x280e18d89910eae 0x118402786211229 0x15742ad83311406 0x13cc27b8c8b02aa)) (q (w 0x1d2c51589e90c9a 0x222c2c284e1013a 0xe1c3c587f90f8a 0xf8c18d85ad0c26) (w 0xcc4313409d973a 0x245431f8955044e 0x55422a84610fca 0x1d5c4c88aa68c43)))))) (q (q (q (q (q (w 0x13cc2ae855b0c42 0x27a461a831b11ce 0xf8c3268a2b11e6 0x45c203455b89c2) (w 0xc5431e4117816a 0x1b8c43a43158c46 0x1343a4845f1216 0xb34019455d8c12)) (q (w 0xce353873f169a 0x188627084e702f5 0xe7e2c3839f0b5d 0x99a371cb570be5) (w 0x28a2097c131025e 0x4cc26a47578c26 0x1a040a8499189be 0x280e13c8bde82a3))) (q (q (w 0x286613987ef17a1 0x29860c385191811 0x2a261db813b0019 0x922553c4a30c1d) (w 0x2c12124c0b304ea 0x120c5f640b38166 0x21245ff8b3e956b 0x128c3dc4b059096)) (q (w 0x2c6e41c887510d2 0x1af403384a711b5 0x1af61d381b70cfe 0x2c9643284a310e1) (w 0x1ba5a6c2dd1839 0xaec40240a18142 0x2df616a883096af 0x2e3640383e31005)))) (q (q (q (w 0x2e6642183e3107d 0x2efe43883e310ad 0x1aa2554c3f11551 0xdd45e34bd591f6) (w 0x2f6e069841e978f 0x209224fc49f1115 0x2f7e308887f0eae 0x203a140c2811149)) (q (w 0x1442452c8250b3e 0x2bec27c4bed8b46 0x16bc1e488de95f7 0x1c0c38a88df98fe) (w 0x255437886f713d2 0x125c4bc8419065e 0x317c44883f10872 0x1bc62f188951116))) (q (q (w 0x1c0c38b839f11bd 0x1d2c3a4874d13d2 0x317c4488b511696 0x305238ac8951116) (w 0xfc421c87150de2 0x2cd461e89c90bc6 0x270c44346f18bc6 0x27244e289e712d6)) (q (w 0x294c18f4715987a 0x22e44df888714ae 0x23ec61e89c513ce 0x1d0439c89e90e2e) (w 0x101422985f30e7e 0x30f43788715070e 0x1dc2f18135166a 0x178c2bb840d0a4e))))) (q (q (q (q (w 0x1d842bbccc1197e 0x1c56573887a8de3 0x152a45cc0b716f5 0x124470849b07de) (w 0x1ac433b86470c3e 0x105c52440498d5a 0x4f4385449b97ba 0x19de454834b13a2)) (q (w 0x22a433b878d0935 0x3da24dc27d13a2 0x29f233bc99b1652 0x2232356cb17055a) (w 0x184c1ed478d8bd2 0x104e209860a87b7 0x271246fc1fb10e9 0x32ec3c448e18bd2))) (q (q (w 0x25ae2f48c308f13 0x21d2100c4590401 0x2f844e849798bce 0x114c4ec896a9387) (w 0x270c43484a3080a 0x2254443813510ea 0x229a4b5ccc113de 0x1b344f484150d46)) (q (w 0x25e41f482bb0e96 0x221c19a883905aa 0x128c46f46a39096 0x249a351c6a3092e) (w 0x17a435148a7819e 0x177444a88a710d2 0x1a8e37c8cc104fa 0x1a8c61e89c5138d)))) (q (q (q (w 0x21a4189884b110e 0x1a8e66086f9114e 0x212c351842917bd 0x1be4453886904a2) (w 0x2dc10446a39982 0x33043fb8b1a8413 0xc7c4b5888c914f 0x128c453874b13d2)) (q (w 0x28343ab813510ea 0xcd420786a31452 0x1be44258cc1110e 0x1774176861c8eaf) (w 0x21a451489c304fa 0x1cd2176c6a30eae 0x546138923072e 0x45c02c40138026))) (q (q (w 0xa040b6806f0646 0x2dc141875b13e2 0x2dc20486f90026 0x566498ad08027) (w 0x203c1768a0f1049 0x5443a41178026 0x22542678ca110d2 0xbb44128221022e)) (q (w 0x138420480a308a6 0x203c2028cc1110e 0x184c5b940158026 0x106443f8963075e) (w 0x19dc24b8499112a 0x2b8c05e890b114a 0x1fc43de8783124e 0xb5c407826b0442))))))) (q (q (q (q (q (q (w 0xfec15d4117904a 0x45c434828187d2 0xb5c4078221110e 0xbb437c8cc1104a) (w 0x225208bc0150026 0x2d4c05180f70bc6 0xc8e3f887bd0f06 0x17621d7c117166d)) (q (w 0x21d419183af0c3a 0x2094009880f022e 0x2c5c44a432385da 0x13844fa856f1456) (w 0x324c19180770aee 0x9ac08b887508fe 0x2094009880f002a 0x1fc43de878305da))) (q (q (w 0x21a200accc1110e 0x23ec5d0860b160e 0x1a4401388250e72 0x221c22f899b0e7e) (w 0x33040fa887507c6 0x22543de801510b6 0x318203bc7830fe2 0x2ac405e88690946)) (q (w 0x9f403b82cf04c2 0x1a443668027104a 0x1ef43c1899b0e7e 0xf8c37c88870fe2) (w 0x21d442d889508be 0x1de660801503ea 0x128c20a88ef0fed 0x33c30e8869066a)))) (q (q (q (w 0x244441c8941017a 0x221c16782d51926 0x21d41f186f91096 0x5442d8cc103ea) (w 0x274208bc077101e 0xc8e38582ed896a 0x117c4ec883905d2 0x21d42128869019a)) (q (w 0x212c00a885b03ea 0x18745838cc10df2 0x1dc40788951282 0x5442d842510d2) (w 0x32e203bc6f91096 0x1d2419882b10f8e 0x277c54a804d0652 0x1e0c44689c509ba))) (q (q (w 0x13644387f10f7a 0x243c640832d0e71 0xcb42cc864a865b 0x2f42f488391902) (w 0x125c25284a70836 0x21a43f887bd0f06 0x20940268887084a 0x225422f811700ee)) (q (w 0x216c0fa887507c6 0x330437c884b002a 0x27642f48838865b 0x1dc412804d065a) (w 0xf8c37c884b022e 0x21d442d889508be 0x136660801503ea 0x1be442583db13dd))))) (q (q (q (q (w 0x56026801510b6 0x1ff2026cbef10ad 0x1ee4633407785ae 0xec45541178c0e) (w 0x2b6056806e865b 0x1ba057c0af00dd 0x3cc03740d181a2 0x1be058806e81e7)) (q (w 0x2272058c48317cd 0x9ac1e1433597c6 0xe7e270839e875f 0x1e221e1c2211259) (w 0xd1c39743db84d6 0x1cf45aa896c87f7 0x13cc0b183148833 0x5ea18ac62509ea))) (q (q (w 0x1734163456f8cea 0x9e417842c78b92 0x105c00d86068cef 0xb64304401b892e) (w 0x291a351c58d082f 0x2e4460c470b85b6 0x40e08181508e5f 0x1e544e881830f01)) (q (w 0xeb40f9864682a3 0x58c16383548e6b 0x1d5e24c8116858f 0x30c23c0c1e703e9) (w 0x20f40ae87838ec2 0x1e2614288350bc6 0x20f43e3c61313dd 0x87a3c1c8350f06)))) (q (q (q (w 0x149c1b5835100f2 0xa1441a8c730076 0x156c416421f8f06 0x87c37c84cf1056) (w 0xbcc4a7832f02e2 0x1d2c4f488390b0a 0x1e0c41986110eae 0x298c41a87891062)) (q (w 0x177a10fc285097e 0x9ec0ae42f38c2e 0x149e2f3883086a3 0x6ea2adc0bd0829) (w 0x149c41b41bb868e 0x1634323804e8a4f 0xf2410984b10b6a 0x87e660821e8427))) (q (q (w 0x20ea258c4971179 0x14e22dac21f18aa 0x129c03545df855a 0x1d5e16b802a80d7) (w 0x2e4a3c1c59711e9 0x1523c4c26d0442 0x165c27647f78a3e 0xe5c19344ed92ba)) (q (w 0x2bc2446c3490b2f 0xf442de489d843a 0x153c42448a58a2e 0x22ae2a78858914f) (w 0x221246fc54f10cd 0x153c2b287ed0e5e 0x23be2a7887c8fdb 0x192247ac42d11bd)))))) (q (q (q (q (q (w 0xd2324c54f0aca 0x1e8201ac3490696 0x153c442491193d6 0x16fc1d985aa924f) (w 0x6141b185c08767 0x342d182051402 0x145c5268bcb0272 0x151413c8187178a)) (q (w 0xf441b643638f42 0xd8e1b188a687a3 0x1442f78c41085a 0x10a447740518f42) (w 0xd8a028c05106c6 0x17bc4888c41086a 0x99c134848e86c7 0x34c2be850904c6))) (q (q (w 0x31042d1805111be 0x123e2f787a11222 0xd8c47784b717b5 0x1e842d1805111be) (w 0x61c2884363891e 0x12dc006448f8a32 0x14643d04509896a 0xd8e1b1818f0a1a)) (q (w 0xd8c006813d0fcd 0x1f9a1b1c8a90696 0x1ca447d860b092e 0x9a42f78c410ba6) (w 0x126c1b180d304c2 0x24b606782668b7f 0x22a42df818d831a 0x63445445bf86c6)))) (q (q (q (w 0x14e4455418d86c6 0x2842f580af1226 0xab416a89bd01e6 0x1cac48580cd13ca) (w 0x9a42f78c410ba6 0x16fc24d80d304c2 0xd8c0c680d31492 0x237a050c8a90692)) (q (w 0x229a028c0a100a2 0x10ac21a88df1292 0x12dc48340a18f42 0x168a079c42d11be) (w 0x28446f88a705d6 0x2863d0842b086a 0x10b400c89cf11bd 0x28447785d101e6))) (q (q (w 0x636482891281e7 0x237c21382bb1156 0x279407988a71292 0x7ac03181fd07b6) (w 0x28447789830f42 0x17bc49f896f092e 0x14456986090afa 0x10cc48288aa80c7)) (q (w 0xf0c4a489e5114e 0x47409488df1226 0x18c324870b094e 0x23bc13785630f42) (w 0x24fc4b789190142 0x2b4c304857d0bde 0x174324406380a2 0x158c48c806300b6))))) (q (q (q (q (w 0xbf2031c05115a6 0x306c03140a1842e 0x18e02885ef127e 0x2b4c03181af18d9) (w 0x17bc028893f04de 0x1446608c4080a3 0x18e49380518bde 0x18c61a89830fd9)) (q (w 0x38a079c0511392 0x2d9c45441eb815e 0x9c44f289d11146 0x2444620835300a2) (w 0x9d44f842eb8bde 0x244447a8c4086c7 0xb6c52843c38bde 0x140c0fe84fe8b7f))) (q (q (w 0x12bc4e8809e8fdb 0x11ac48988ef0ca2 0xf415885f708ca 0xf0c20785630c92) (w 0x1e0c61a872b1216 0x1444e4873111a2 0x17bc39488fb176a 0x129c0c648df80c6)) (q (w 0xb6c015860b13ca 0x237c47d805b00c2 0x23bc4c187291256 0x310421988ab086a) (w 0x24fa030c5ef1222 0x1842e98c6d05d6 0x31041e184331156 0x248a030c5ef1222)))) (q (q (q (w 0x2f0c6288b7b1776 0x27940c8803b016e 0x174c13482710a4a 0x63603088a70f42) (w 0x38a0c8c4b70fcd 0xdbc18680ad018e 0xec4ce83d91506 0x9c449f89e505d7)) (q (w 0x1e842f7826904de 0x621e1c061114e 0x2b40a5816b1312 0xec00b80e301ca) (w 0x174a00bc33f0686 0x22ac21888ef0786 0x229c3d08525031a 0x26a406d401980c2))) (q (q (w 0x9fc49f8ad313ca 0x24ac03185ef04f2 0x63600c872911f6 0x192432380430205) (w 0x266c602802b05b6 0x158c3d085ad055a 0x1cac485892b1306 0x30d45da87330c6e)) (q (w 0x1444e4806309da 0x1ca447d873111a2 0x11ac509402b8032 0xbac32488ef0562) (w 0x158c3d08ad305b6 0x13b45da8061114e 0x234402889c900c6 0x6439488fb0e62))))))))) (q (q (q (q (q (q (q (q (w 0xae0c6802b13ca 0x1924341811d0141 0x314c0d78ba90c7a 0x260c2b187a10b5a) (w 0x23ec5da87330c6e 0xac03180190e52 0x234402889c909da 0x6439488fb0e62)) (q (w 0x30fc324402b80c6 0x242c2b1879100da 0x1ca447d8bb50e56 0xaa030c0630032) (w 0xae03088ef0786 0x244c03586f501e5 0x23ec015805509da 0x1cc4394890b11a2))) (q (q (w 0x27242f780190e56 0x662e8806300a2 0x170a015c27f1171 0x3102028c2ff0422) (w 0x1562f780191222 0x2b72030ca21023d 0x243a031c8070376 0x88c03940a188be)) (q (w 0x21c4050885680e7 0x3ce10783668143 0x88416b8afd117d 0x5413585590207) (w 0x28ec0c88322831b 0x14744ba818d0377 0x48451d418d881a 0x27a434d88a9129e)))) (q (q (q (w 0xcbc19983310d22 0x127c4db874b0e92 0x1e2c3fc884f1116 0x25d400a821f031a) (w 0x26aa0c6c40d0a3a 0x22a405e8a3b16ba 0x222c4aa832f083a 0xc2a107c9e90d22)) (q (w 0xc2e0c889d1096a 0x1c843a588c1041d 0x83e4858015092e 0x1d2c59f85e901b5) (w 0x106c05e89ab0d22 0x25d41358015041e 0x6341858a3b05ae 0xb5c571840d0a3a))) (q (q (w 0xc2c51d822104d6 0x103428e8975031a 0x63651880db8f8e 0x15742c2804d1239) (w 0x21e2107c2d50542 0x276309840f013a 0x71a185c95702a1 0x261c57d88fb0d32)) (q (w 0x156427384e50e72 0x21c4050804d0636 0x16143db877b0fd2 0x274150820f0aba) (w 0x7d400a89e705aa 0xc2c51d82291716 0x36c47486130506 0xca2050c21f031a))))) (q (q (q (q (w 0xc642ac804d11c2 0x27416b85eb002a 0x2e2c1858a3b13ce 0x23a43098283002a) (w 0x13605085eb01b6 0x27656c89b30801 0x132050c5e910e5 0x13606d89010a3a)) (q (w 0x228c26984810229 0x23a4480804d1246 0x2e5c448404d81b6 0x129449c40db912a) (w 0x147c4a641158b16 0x2ac0008be4831b 0x191c5ca8b64838f 0x147c4c9420f80d6))) (q (q (w 0xcc618d87a48647 0x271219fcb3b1115 0x165c20443679982 0x1e403a84c08787) (w 0x18603085b280f3 0x2dfa240ca7b10a1 0x126443f449f92e6 0xc64438455d90ea)) (q (w 0x2cd42ae8499157e 0x100404786248abb 0xc5c1bd45979706 0x22d435d85970702) (w 0x182c0ff858b0246 0x23ec39f86c70c0e 0x11242ac85f30e72 0x165e18c88788703)))) (q (q (q (w 0x16ce1c38b250946 0x14a2324c5e90f51 0x30941304683968a 0x8bc38d4261944a) (w 0xa8450946f589ce 0x1f9e2328a128f43 0x1e3c3aa84e51211 0x301a3f4c2230daa)) (q (w 0x198433d80f102b6 0x16c01e869b0fd2 0x1b54485873d00ba 0x13c412146618446) (w 0x24f436a8661014a 0xa8c22f890b0e7a 0x9b43e646618446 0xfe43ee823f049a))) (q (q (w 0xa8c111866107c2 0x1f8423387e5127a 0x32fc3fa424d88be 0xfc422f87e1049a) (w 0x1f62126c90b1436 0xa4a330c24d16b6 0x1f8421e89b90cf6 0x6427886d50bce)) (q (w 0x242c39e85f71362 0x58c3c787550d36 0x1984051803f0486 0x198649e82a30446) (w 0x9a43e682f306a1 0x101c051823f075e 0x88c4cd84530a46 0x24f448582a30bde)))))) (q (q (q (q (q (w 0x1f6433087f500fe 0x23043f8407f849a 0x5203fc90b00fe 0x9364f5890b1182) (w 0x22da179c06501e1 0x21821d7c7c10f0e 0x2d7c4b64661884e 0x259c179815a8cf7)) (q (w 0x1b54078812312da 0x1a6c11183f9014a 0x70415185f70e7a 0x71c149845f1216) (w 0x190c33186590cfe 0x88c1ac83550c56 0xe2c00e807f0d36 0xa8c2fb81050e7a))) (q (q (w 0x24f415182431216 0x242c39e80550a56 0xd64315415b8446 0x1cf41c5807f0cb2) (w 0x2ac48582a30bee 0x740ad83f90126 0x90c48585f7020a 0x24e49e82230546)) (q (w 0x3c403281230cf5 0x88c4d882930132 0x19fc31586630d36 0xe2c03f801f0c86) (w 0x1cf40ea82a30bee 0x1b5421e80931216 0x259c0a980ff09e2 0x1a6c11182d512da)))) (q (q (q (w 0x1cf415185f70126 0x18744bd40659216 0xa6460b407f8a2a 0x1ce427a85f502c2) (w 0x2eec49740938dd6 0x158c321409980b2 0x3fe2fb85f30562 0x3fc23284630c85)) (q (w 0x416037840681ff 0x98a091cc5f1915 0x1f620adc51317ae 0x2f5a0e3c427016e) (w 0x5c45b541d581a6 0xa4e1568c048487 0x182179c3190fbd 0x1862c280810106))) (q (q (w 0x2063ad816d1799 0x1f7421381c70fb2 0x9c43e687c90616 0x202041c26904de) (w 0xbc43ea4081816e 0x10ac21a87dd038f 0x20c3f2826f0f9a 0x10d40e3408384d2)) (q (w 0x71e139830b0fca 0x109c3f280810fb1 0x71e0e387dd0856 0x1fe2178c0830ba5) (w 0x3014149829b17fa 0x20c17887330c6e 0x314a0e3c1c70f92 0x1f340418c6d123e))))) (q (q (q (q (w 0x71c3e682d7038e 0x71e05e89308107 0x2e7404182850fe9 0x1f52149c0830fea) (w 0xa4c17942f1885e 0xfc02f803d0082 0x1fe2179c05b00ba 0x1fd21aac7f10632)) (q (w 0xd521c5c0830bb6 0xa4c3ef86130c2e 0xfc02f803d0082 0x20c3fa805b00ba) (w 0x287c3fa43558716 0x1f943ec82f10106 0x133c0ae42f186aa 0x1fd41aa82f10717))) (q (q (w 0x20c3fa82850106 0xa4c03087de85e3 0xfc02f803d0082 0xbc43ee805b00ba) (w 0x20c3fa86110fe2 0xf42f187e0807b 0xf417987f8807b 0xf425f87f0807b)) (q (w 0xf604187f5050a 0xfe4ba891b13cd 0x21b2020c6bf06f5 0xc2457f405b8c5e) (w 0x286202ec58f13be 0x8ac116405f830e 0x20e04087b280c3 0x8b6213842b0f4e)))) (q (q (q (w 0x254446887311415 0xc411687970527 0x128c20a422d805e 0x178c3d782f187d2) (w 0x1b3c01683190f8a 0xc401789510dfa 0x1b3c01682f085e7 0xc401789510dfa)) (q (w 0x4d421487b285e3 0x1e9c17887af13ea 0x1ef429087a3084a 0x254437b893505e6) (w 0xc411687c109c2 0x96a09ac4fb005e 0xbc016896f05ae 0x1ef418c87c4845b))) (q (q (w 0x8b43cd425b8bc6 0xc420a85cd1772 0x1ecc24e8135005a 0x2ee44b8879a845b) (w 0x1ecc11686cd0e96 0x23ac12d422d826a 0x1e5a09ac135045a 0x257c491822d84e2)) (q (w 0x4d43e0802f0062 0x109c3d3425b88e6 0x96e09a87c104b6 0x1f0412d842b0f65) (w 0xbc43d74135826a 0x28e43cf4135826a 0x1f1446885e50e9a 0xbc18c8585129e))))))) (q (q (q (q (q (q (w 0x12642f587ae84b7 0x1d3451c8607043e 0xbc018850511a2 0x29542a442f189c2) (w 0x1aa453487af0f36 0x1a5c3a685e90f3e 0xbc01686ff11a2 0x163c3dd895109f6)) (q (w 0x1ef430b87b305e2 0xbc018879704b6 0x1cec1a8879a805b 0xc44a886ff0d2e) (w 0xb43088617005e 0x287c21787a284b7 0x1e6c267827b0f4e 0x184c34b87b30e76))) (q (q (w 0xc644a787c50dfe 0xbc016825b0f7a 0xa4a016c1350f56 0xb43e0802f0062) (w 0xbc018895e84b7 0x1e6c185861a8527 0x257c3e0826904de 0x4d43d5802f0062)) (q (w 0x1f042f7825b0f2e 0x10c43d342f1805a 0x9a418580c10f66 0x1f04017803112be) (w 0x1f1412d8797005a 0x96e09a87ab05e2 0xc412d85790f35 0xb601687c1005e)))) (q (q (q (w 0x307a12dc4350f45 0x8b2178c02f0062 0xcd2116c7cf0f2a 0x33c006822d019a) (w 0x8b2179c1350f56 0x22a41a18ab1027a 0x1eac149826913a2 0xbcc4af422d826a)) (q (w 0x1ecc4e88191096a 0xc411687a3086a 0xbe09a87ab005e 0x31b2018c27912ad) (w 0xbc3cd82f10e62 0xb4474802f8f82 0xb42ed41358f2e 0x9ec164402d805e))) (q (q (w 0x1a5c017802d04d2 0x138409a8c350dfe 0xbe1a3850a805b 0x4d60168cc10f6d) (w 0x96a116c51f005d 0x1f0401687b70a3e 0x2aec536425b826a 0x1e8c1168cb48527)) (q (w 0x1f0401687b70866 0x143a178c7a7026a 0xb43db851f030e 0x9e43f7826085e7) (w 0x61c28f82f3068a 0x1eaa130c02d0f6e 0x4d43e080cf085a 0x2f2a130c2610f46))))) (q (q (q (q (w 0x1edc13082f384f2 0x1a341644261805a 0x1f04130879b04de 0x4d45794261826a) (w 0x228c4468922826b 0x4d43d5822d0a16 0xbc401687b704b6 0xbc413087970106)) (q (w 0x20e25a89ce805b 0x23ec35589d30701 0x156437185f30e72 0xf4016845f07c6) (w 0xa5407e8b00826b 0x72429a425b851a 0x19fc36a8a4b052a 0x2a5c0338097012a))) (q (q (w 0x2c445c38b93075a 0x8a4461879d05ba 0x25601e802d0d36 0x20ec4448357104d) (w 0x986469883a812f 0xc42164c51707f5 0x2652178c543071e 0x18ea184c02d007a)) (q (w 0xf431e4311807a 0xd0e01e863e866b 0x18aa1aac03d0c85 0xf40334357807a) (w 0xf43204067805a 0xf43164381805a 0xb4323438f805a 0xf432543f9807a)))) (q (q (q (w 0xf445a4415805a 0xb430f449d805a 0x12fe0168626896b 0x1416016803d155d) (w 0x12287c02d0c45 0xb43144005805a 0xb401e8a968a43 0x11c601e84708a6b)) (q (w 0x152601e802d1545 0x2b922bcc02d0c49 0xf416145db805a 0xc1601e83048587) (w 0x26e230fc02d11a9 0xb42494623805a 0xf45ca4493807a 0xb45c04625805a))) (q (q (w 0xf40168b168c4f 0xb401e8a9c8c53 0xf4016870c8c57 0xb401e8c0e8c5b) (w 0xf401686508c5f 0x18f601686668c77 0x18fe016803d1935 0x9a090c03d0241)) (q (w 0xe32013c02d007a 0x2fa1c6c03d005a 0xf448a40bf807a 0xb401e80f88c83) (w 0xf4016823481f3 0xb401e8192846b 0xb401e80f68327 0xb401e8b7881ef)))))) (q (q (q (q (q (w 0xce01e80328c87 0xa72027c03d009d 0xf435e429d807a 0xb43564647805a) (w 0xf41ed464b807a 0xb439743db805a 0xb439a4651807a 0xb418a4659807a)) (q (w 0xf41094315807a 0xb45e34213805a 0xf40244667807a 0xf41074049805a) (w 0xf45cd420f805a 0xf43ab467b805a 0xf41d7468d805a 0xf601e80fe875f))) (q (q (w 0x322a016c02d00c1 0x16c19f837f0c62 0x16cc43a405b9116 0x2012030c3870946) (w 0x3fe3b7886d01ee 0xc421bfc3f90621 0x116c1a145b3896a 0x18c6226844b0c46)) (q (w 0xc4234bc54b0ccd 0x1c6a2aac5570aaa 0x26c444b455784c2 0x1ab638e888e8d57) (w 0x11c235ec0550be5 0x1b3e1c486cd820e 0x109c43e830b10cd 0x1ab2371c2730862)))) (q (q (q (w 0x179441846ad86ce 0x168c502800c8dfb 0x2f458846ff92fe 0xfe45a7470d883a) (w 0x19c34282168e3b 0x1cd635d849c8e5f 0x93a39ec1b50c55 0x15c029424f84fe)) (q (w 0x1224300824e80a7 0x1ad420a424f816e 0x1ad62f386f08c03 0x199e0d981b10ccd) (w 0x37a3aac6590621 0x5e23abc14b018a 0x18223c7c4150ce6 0x2e74438479793ee))) (q (q (w 0x21d414288790632 0x24ea3cdc7c70ec2 0x1e6e3cd886f0df2 0xc6443084cf10f1) (w 0x21c414288f706fa 0x103429188751982 0x21bc30985968f3f 0x21c429188750f3e)) (q (w 0x184e4f78cc1081a 0x184e309879b10a5 0x210a3cdc58b0939 0x1494175479f8866) (w 0x1e8e13c8a7e85d7 0x35c43682710325 0x178c16a80a30eea 0x32c41780e30056))))) (q (q (q (q (w 0x226423f876f0bd6 0x22842e882790076 0x174444c847f029e 0x6ac102825e8f4f) (w 0xf341b747ab8306 0x77c0d543cd864a 0x31c0f541a98352 0x1f6c19081a902fe)) (q (w 0xec13c83cd00b2 0x34065832c83bf 0x1fdc3d581df0f4e 0xec13c889908fe) (w 0xdaa0f5c5d11142 0x1dd4190827109de 0x5c40bf80b7015e 0x22cc50180e310ca))) (q (q (w 0x9e444c85b70196 0xdae2e888a10076 0x6ac10280d916f5 0x9e40ef800d0306) (w 0x30a43d140d98076 0x17444508899016a 0x22841b580d88357 0x3660d585d11132)) (q (w 0x57a1b5c27916f5 0x5fc0b481a303b2 0xc8402c836b015e 0xec13c8899064a) (w 0x76645081ab0ba2 0x5fc0b4807b02bd 0x151c58c407b84f2 0x1240e5436b90d2)))) (q (q (q (w 0x1b8458a83c70b62 0xe7c58c80498afe 0xc041b5893303de 0x1014244807b018e) (w 0x2fa405d800b10da 0x1b4c381871711a2 0x1cc449a890b127a 0x9c4505832d0e56)) (q (w 0xec3b78353029e 0x28c431886910c2 0x14358400b816e 0x1dd203dc1630396) (w 0x226444d80b70016 0x21940d581eb0ba2 0x228406c85250a3e 0x174444c840903b2))) (q (q (w 0x180419d400b83b2 0x23e44af85870b12 0x2bc3ba830104e2 0x38c0b8817f016e) (w 0x4642db80cb1406 0x147c43488650016 0x9e401d80d90a4a 0x22841a985d11132)) (q (w 0x31e2f4882e8017 0x327206cc5e5105d 0x1fdc28f85e1151a 0x1fdc43080bb10da) (w 0x1cac394890b11f6 0x9b42e888690ba6 0x38e29288631036 0x5840d381710e75)))))))) (q (q (q (q (q (q (q (w 0x1ca449e85710482 0x9b411085d30e56 0xf7c08cc21d0076 0xdbc3ed839300b2) (w 0xec202879301c6 0x38e40d84090146 0x2ec0a7c5e110d9 0x174c433872b1216)) (q (w 0x1fdc43488610f32 0xc4c13685d10a4a 0x24cc2ac814e8357 0x174c433872b126a) (w 0x9b418988690f32 0x123461d886c829f 0x1640e5c0b5080e 0x6ac192814f0232))) (q (q (w 0x466431822104da 0x14c2e282a30921 0x53e229822110da 0x3620ecc34507a1) (w 0x293c34340d98536 0x218406c823f03d7 0x218c190814f17b2 0x88413681cb00b2)) (q (w 0x4206cc3251036 0x36420380af0302 0xc8419281cb00b2 0x88413681ab0076) (w 0x206c08c886510c6 0x1ca42b88ac48023 0x88413681710ba6 0x5044d380c681b3)))) (q (q (q (w 0x2f44cc80c68233 0x15c431b8119195a 0x174c43387290e66 0xc4c40d826d0f32) (w 0x17041ae8510818f 0x1a2c4d2882e8233 0x4c4096874b052e 0x31416b80df0c12)) (q (w 0x5bc08c857d0b46 0x5840f281db02d2 0x31c434821d034e 0xc8440d823301b2) (w 0x28ba062c51f0076 0x4444368cad017a 0x206c06280590912 0x3162038453064a))) (q (q (w 0x49c298865d0829 0x94c0458a770756 0x2344110850311f2 0x174c39485710e62) (w 0x284c436408b84da 0x5c4653821d0912 0x101c11d84530116 0x24d427b81610022)) (q (w 0x219454785d30e56 0xc4c40d826d018a 0x28c008408b8a4a 0x22c06388688023) (w 0x1a12008c0e30022 0x2cc015408b86aa 0xae491803b04fe 0x228400580110eea))))) (q (q (q (q (w 0x2b0a005c5d11132 0xac450401189c6 0x29fa059c5d11132 0x1252062c0b50222) (w 0x114c44c8489145a 0x1744059877504e2 0x3661388244818f 0x90406fc5e50111)) (q (w 0x58406c84950d12 0x1dd4138800b0856 0x6b206cc5d10166 0x1b52071c525043a) (w 0x1cac27083e901be 0x174c43d886f00a6 0x38c591851f0fee 0x10ac138845301b2))) (q (q (w 0x28c05987750016 0x2dec20180c700ae 0x228401d8899018a 0x23ec20940538ba2) (w 0x266c39c82d7145e 0x17440598775092a 0x22ba02bc00b08a6 0x2cc3ba82210022)) (q (w 0x15c23e886f07d2 0x22640298279103e 0x46005842b0ba2 0x138c029c2d515a1) (w 0x179443e80891066 0x10ac059886f0bc2 0x282a02bc5e30016 0x21f43bb82350e56)))) (q (q (q (w 0x5fc3a484ea818b 0x20cc546815f00ca 0x3142f385e9037a 0x101419080af02d2) (w 0x226c02b8495080e 0x10ac00880b30eea 0x22842e888990016 0x2d400884068017)) (q (w 0x2c450832500b2 0x4420285d11132 0xf12005c5d11132 0x4645e83470976) (w 0x15e4228c7b10f5 0x2fa059c26f1049 0x1cac39481890ae2 0x2a3428e81fa817f))) (q (q (w 0x17ac54640c5892e 0x14842b740c5818a 0x31606285d8818f 0x3142f789eb0c39) (w 0x36633c849c818b 0x278c1cf82150091 0x1c1c0f783030db2 0x193c20886f70e26)) (q (w 0x138436a864511ae 0xe7c2878b268093 0x1bdc389895313c6 0x38e09e87ce81bf) (w 0x1be402686b500b5 0x1874660840d0a46 0x16e206852313de 0x22a424b832f13e5)))))) (q (q (q (q (q (w 0x1894188411193a2 0x49e60981f48233 0xddc1b981b10b65 0x4c62f2805a825b) (w 0xf8c22286c310b1 0x1d2c3a4864d0e06 0x53e1118a391596 0x21ea0b0c7c700b5)) (q (w 0x2e0c27085dd0a3a 0x117c1f882831176 0x69e2f7807e82df 0x184c0b789eb10fd) (w 0x5be1f881a703ea 0xf7432584f10205 0x1ddc16b822104d6 0x207a081c16f1012))) (q (q (w 0x17bc554810306a2 0x17a435e41038df2 0x5be23387491216 0x87a0d3c3770059) (w 0x119c24c89d902de 0x30cc28a852882df 0xfc42fb81f50bd6 0x6ac0b786128357)) (q (w 0x5be23387491216 0x5bc2178765102d 0x3c432f849c835b 0x72e2178102837b) (w 0x2b8c135807f1001 0x17bc40b88410452 0x17ac4ea821f03ea 0x2754485894b0396)))) (q (q (q (w 0x6b430985eb0356 0x40c1f8846702de 0x285c35e407f8df2 0x1d9c09a410386ce) (w 0x49e1f88126826b 0x1fe03f85ef06a1 0x40a0b7cb471335 0x1d8403f41ab8bd2)) (q (w 0x20040268aee835b 0x72e03f81ad0df2 0x2e743d481f500c1 0xfc412682850e92) (w 0x1fc0e5804d0bde 0x18439041db8df2 0x1ce414288fb173a 0x1340ed85eb1182))) (q (q (w 0x1be42f7807f002a 0x72e03f87610396 0x304c4f38425070d 0x1fc5148617009a) (w 0x72e0e586f90bde 0x32e0a580cb01c9 0x128c08185e90d05 0x396309845f035a)) (q (w 0xe1a081c08d04a9 0x6b42f780e5173a 0xa0c65e81cb0506 0x28ca072c1cb07e2) (w 0xaea0edc1ad06ce 0x179c0ed41e5893e 0x79430985eb043e 0x49c07241db8ab2))))) (q (q (q (q (w 0x128c2128134824f 0x10945ff41358df2 0x76c09a86130bd6 0x4d60d680150df2) (w 0x1cfc51586c70139 0x184c06a8b7f08be 0x210409385590636 0x39413b813510d2)) (q (w 0x6b40e586f907e2 0x6b437c807f009a 0x27616b881880ff 0x3560358b6d07f1) (w 0x1fc2f787611715 0x49e16b83da81cb 0x327416b81bb00c1 0x1d8409ac6f109ba))) (q (q (w 0x15445f873911f6 0x9343a441ad8bde 0x179c03085e9022e 0x1d840d685ef009a) (w 0x117422340618df2 0x8845ba411786e6 0x6ee0308160835b 0x13320e5c5e91109)) (q (w 0x25ba0edc74f0c6e 0x9bc16b81db098a 0x1dc4068841c83f7 0x3461a38517139a) (w 0x188a10ec46d0669 0xf8c59e423b91da 0x330451d424190ba 0x207a122c5ef0b5a)))) (q (q (q (w 0x206403f8161085e 0x93437c8816849b 0x133c1be881a849b 0x6ec40f82451052) (w 0x2e7441288171042 0x17541268523143e 0x20a2122c9ef081a 0x114c12783131706)) (q (w 0x208427089230812 0x17542918b9d104a 0x93405b89ef081a 0x93412287fc849b) (w 0x25443f6878e848b 0x1984429424d89c2 0x207440380810616 0x174c636826904e2))) (q (q (w 0x21da13bc61310ee 0x207214bc6130cc2 0x21dc134826f0616 0x21dc2e983018c26) (w 0xfdc01343038c26 0x1a3434586911412 0xc2e02a88be804f 0x9c42e98bb11061)) (q (w 0x85a18dc61310ee 0x132c18d43258d02 0x184c50588768637 0x27840fc80f8865b) (w 0xa6c111869b051a 0x85c021814681f3 0x19640f986650d02 0xc6c07c86a505ee))))))) (q (q (q (q (w 0x28e414d8271023a 0x2df426c89190f72 0x3e63098877050e 0x49404780fb0379) (w 0x8fc14689e103f2 0x1a9c352868b0d36 0xbe20a3c29b0446 0x1ee448c814701f2)) (q (w 0x136451c829b04e2 0x184c43b828716fa 0xf042c1872681f3 0x3c433183570702) (w 0x46c04781ed0cfa 0x1dcc14689e102a6 0xbdc01489a50d36 0x24f411f810101f2))) (q (q (w 0x18dc17c82230e56 0x21dc138832d0e66 0x210a047c29b0c26 0x19dc00540f1886a) (w 0x210c309887701f3 0x21bc3098877086a 0xa1c5be808e8203 0x46e043817a811f)) (q (w 0x6f6043822b04a5 0x27420f6cba50829 0x9c443b431b8a12 0x10b4421432d8c26) (w 0xcb619688068677 0xd1627084ed0ca1 0x21dc078802b0659 0x21bc563886f0c26)))) (q (q (q (w 0x1982078c61310ee 0xcb430988770602 0x2434082430181e2 0xc04040885286a3) (w 0x21da078c32d01e2 0xcd2180c6130ba6 0x3c4180432d8ac6 0xd5605088308603)) (q (w 0x1b521abc221170d 0x245c13b435d87d6 0x21da13bc2cf092e 0x1bf21b5c6131252) (w 0x2ec42e9437d811e 0x63c00d82668727 0x17a4439858f10e2 0x1ca43888b7d11f6))) (w 0x125c2e9893906d6 0x184c43b850904ee 0x1b81e2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1842008533760098308),(3,139101912670389),(4,968378385838825631),(5,15034138745),(6,13825851550),(7,132506252288198),(8,1044962121841565897),(9,16711852213),(10,16712073328),(11,5030612053893853089734692974297269),(12,128651250049133),(13,1013432526336352346),(17,1441185969377484837),(18,6896702635951683641015367725449234),(19,309521583627800527199827042308),(20,96725429042773705840017453),(21,123159598145717),(22,1787965339641208836),(23,127558852731081),(24,14429905059),(25,1039988414573691540150365388804),(26,8892375605649576878231),(27,1053952271551668296),(28,1121519466947469493),(30,14943574136288721600516),(31,9298280541413660229684),(32,15053020588593549762626),(36,10323082001655184067703725111446899328007765639172),(37,25300942907),(38,1121528263711842504),(39,1747458785141817348),(40,6491004971315210995288227581460512),(41,441402797100326962),(42,15704498285),(43,108207347366707195227783264),(44,13691617436),(45,16913473660),(46,3984978661712817840190),(47,127558852468917),(48,1121522766152966197),(49,571996308160109676049000472628),(50,229256563482677),(51,222656339492894),(52,1896107259256913990),(53,25636331551),(54,25636380703),(55,959373385405841557),(56,64684172618651991707910194),(57,272377942098610451025874083893),(59,100067638239284),(60,122610177982639),(61,1703908119475843823665015987257348),(62,1369155863465828398),(63,16711131221),(64,15101239477),(65,127008694264015),(66,210030746722351),(67,195720317820963),(68,1008908583192756275),(69,1373639670742876164),(71,119852807708725),(73,15201238612558077591650),(74,1032557456617149014059281473570),(75,74961887156150509528399954),(76,1013427027637010588),(77,15503704247),(78,116560447045695),(79,1720503715952509022),(80,119859317653594),(84,1878054926387961875),(85,1243039678521843730),(86,106664775925909),(87,117111008805013),(88,9335137992517187444937),(89,1080963974248136761),(92,123709353795741),(93,1711436585461620827),(95,62641958614884720797132731964388163588),(96,16980287669),(97,1252047977422446610),(98,1121519466879885407),(99,30830043577577799233454084),(100,1085495069049077975),(101,1013411083510341768),(102,118210252169397),(104,8892371098751414640823),(106,1752110268680986670),(107,963872586918969395),(108,164382223220766),(109,13356577748428912558122),(110,6789226065828525539464),(111,566248636133214547722942521167604653113348),(113,122609372487847),(114,1121522766153678973),(115,1121519466813251765),(120,14630469689),(121,131405465510039),(123,562980193548009476),(124,123158792691833),(127,9298122882431689613332),(128,123159933542490),(129,93694038668630720082255891),(130,990909029030469794),(132,11437526295343385714710),(133,138554169589859),(134,37783101322573159217193033),(136,968374532782800999),(138,544997683426353208),(139,104576031423285595912945741),(140,33551639439835496391606276),(141,13135405898152121057319),(142,25635856415),(143,210014103625815),(144,52178486636574304610812633009831075844),(145,13209003792540432826438),(147,562980193548156932),(150,2170443155347414701820859834843140),(151,100616455331999),(152,16711639164),(154,115461714053738500114399457),(155,1035944475950522470),(163,6510928334176216541603665642192949),(167,579420015623457154498596134965),(168,1013428125940752546),(173,71032915189935411398230174),(174,138555177042104),(176,16711950460),(179,1315079681447600162),(183,4612127421773908451378),(188,1324087980348203042),(189,1324114368627269666),(190,68726657818669),(194,1071983718397690031),(196,1878057675569782834),(197,11806461176817845182512),(198,130857387499703),(200,123709488029855),(201,37781219511453021240459268),(207,1135030266031145053),(211,119989835609852520901795844),(212,1044936280230903944),(213,9187559515430652199004),(214,11437233557519181668374),(215,1697925783156621341),(221,136904634540085),(222,107605835413450544845873187),(223,1058459173606678686),(224,1711436583582212125),(227,1040453574143320087),(229,126456387420262),(230,1441184869865873447),(232,1657386792661942317),(234,8818602140153620652183),(236,8892375605649040023688),(237,14130642860756823408696),(239,8560248630734805721244),(242,4612172457220762148926),(243,136903896244405),(244,9445818463005819003055),(245,169881056796727),(246,3763487097099068391454),(247,1914091971288031279),(248,104465954168995),(250,136904634491092),(253,544988887467393079),(255,25636356143),(256,563010433809391707),(259,77380144848956864553525421),(260,117110270763172),(263,1752110268949422126),(265,7464206537912022371998677720072196),(266,1657386792662163501),(267,1369155862660497452),(270,118781573882037241345441796),(271,16711630906),(278,15503909065),(282,126035128862781461175377924),(285,1788045606406217762),(286,11363464596172608692259),(288,1032516953986783234313620774962),(289,1085496718383702055),(290,16711598134),(291,103366375415972),(292,103366375415965),(293,14094366441084967092286),(294,108202661236107752769863710),(295,1157564207287935157),(301,777511577262194832877031866391),(304,1116994974384062515),(315,1013432526336155738),(320,463920795237204018),(324,52178243255081260602010120081843200026),(329,8523404686582072402041),(331,119861129461845),(334,1769956439092584452),(340,131954214576300),(347,112162871140533),(348,1630365194897940554),(349,210012828524606),(350,139101912670395),(351,1603410125640269892),(352,11437526295343385591830),(353,255041944849009797557095907332),(355,1878047777616207907),(356,1085494518890553545),(358,208915598581789),(361,11806353088777319522335),(373,8892344063957430362293),(374,123709488226487),(376,8781713157805254959274),(377,15503646870),(384,25234718810),(385,13872964973206938493018),(386,1765463285496799278),(388,7017978670445036409790575547867140),(389,208922913775669),(391,122060220678306),(392,1747438439814627332),(394,973128469260990032959909281796),(396,8389533799),(397,123709488029870),(399,196819762864198),(401,8523301086746266435720),(402,1747458231359619116),(403,112163609419970),(404,563010433809350718),(405,116561924366530),(406,14499703851815465615364),(408,1603340848153141321),(410,1769956437951479812),(412,1612345298024849487),(413,981894678050455639),(415,1135039062928752751),(417,1783467236833591300),(418,8458710699116233602738718129750020),(422,963883583378350277),(423,1035941177416278210),(424,990909029768667298),(426,119853881704506),(427,14094708618988599287855),(428,208915598319661),(429,1697910941091848245),(430,1878054926522138643),(432,210564866203708),(433,117110606323893),(434,196825936879654),(435,136905305702511),(436,114362699792580),(440,1243039682212888597),(446,139102851383349),(447,23576857594774246886965252),(448,220457316237342),(449,7343049350197241128486661276581930),(451,1135039062929490006),(453,1121519466947715256),(454,4612127416274538373124),(455,224855362748446),(456,1135024216569479349),(457,66526762197048),(458,633898146676441619514552549552),(465,25636249679),(466,14295670877),(468,792373507637423628018109480989),(471,614054530138126393590352691218),(472,9445818463006825767088),(473,633898146602663654818626011310),(478,1135017065582633045),(481,995412629060599956),(483,1657386792662081613),(485,12396644407632502292552),(487,1044958822501261508),(498,1950092727270375456),(508,213860246470686),(509,1044962122244219081),(517,123708548489373),(520,486442641329258546),(522,217708537167902),(523,25636487215),(524,4612172441275964235818),(551,68727597662261),(568,237712598388891330329757057028),(570,1035926878462722105),(572,1008916279908573238),(573,210019204644974),(576,981902380738797652),(579,139103322218668),(581,4169459615996366512183),(583,1085498367583764663),(585,13909408043658937589764),(589,136904701567159),(590,215509513912350),(591,1724947384008138837),(598,963886880570417204),(600,127008023060575),(601,37782916801080430097506354),(602,1751936541212688388),(607,1787965338231652356),(611,8486457105753718923357),(615,139104932782293),(620,25703686197),(622,1720507014756220990),(630,1720571877149917263),(638,1860104847563882551),(642,225330175238654026754770034692),(644,123710025162926),(645,127558852731078),(647,1769950939722170372),(653,138555177173216),(656,1823994135250616324),(659,102261695660090),(660,1711499812279394396),(666,51509836397080758508655971241354838034),(668,1711436583985127484),(676,23576857671343687828996100),(677,104575662488404121520398365),(678,1612350795918270511),(682,14315236411082597957636),(683,124830741298040616528920658),(685,12618253041643951898694),(686,9298240003519054299231),(688,58830785069094),(692,563009333559517239),(693,132507057873052),(694,963886874597425235),(696,3383607),(699,136905305702619),(700,216060678782980),(712,13208350698567593484326),(715,1135026960448938074),(719,51680737927190),(721,132507192058014),(722,131407411994782),(724,8855446078258770772049),(729,22972025741072761161400324),(730,123159530913850),(732,963886880704634934),(733,563016481123041336),(735,1720550983542964255),(738,37782326334113491792052244),(743,237501088940082),(747,837769594369982520),(749,1769961388371099652),(751,1711436583985127477),(760,1693471121864048761),(764,93694961005834405559975955),(766,15532464787827211018276),(776,16980582641),(777,16711893082),(780,4464377809005609107476),(783,1765621064811290657),(784,161634853437479),(785,1787979085415464964),(786,213862461562910),(787,213861655527428),(788,15495828005958063661060),(789,225328059175747842285173432324),(790,115456548321307236879417374),(791,940872211925049781172272726020),(792,57491078444189398967406892503074553860),(793,196270409736254),(794,1603343596932210761),(795,3547457),(796,8121073719),(797,29017724957496355705962526),(798,3136320319889950941218),(799,8518921544236074624317300536606724),(800,22971509232240346964131844),(801,25692219515670119061798916),(802,233103042428978),(803,235231277369251942769885536290),(804,210022492979294),(805,37781219511453021240590340),(806,231453774987314),(807,235302065684530),(808,69293758047160185673788709002958569476),(810,2285845),(811,3252501),(812,1751961284318208030),(815,3219739),(819,264946674236744958718098243588),(820,3219749),(821,3252517),(822,4612172440176251281444),(823,1947311891813782304175705966288930),(825,3252519),(827,123159732363447),(828,3219755),(829,115455957953430488042815518),(837,3449141),(838,15495828038393589571588),(840,3449143),(841,1135009372893061174),(842,4612172463818503004233),(843,3858174576317636185872762697997317640739340292),(844,3383611),(845,3416379),(847,3547451),(848,132506923622583),(849,25636511791),(852,210013231210555),(853,14020660539472852377660),(854,131957099790447),(855,1035944475950366817),(857,1342104577746755623),(859,4464621033075992297528),(860,3187019),(861,3219787),(862,208922913775708),(865,199019188805706),(866,3416405),(867,3449173),(868,3514709),(869,3383639),(870,237712598388891330330898038788),(871,237712598388891326482607341572),(873,3416411),(874,229254751731762),(876,3514715),(878,2580789),(879,210013902397502),(881,8633900484741802311765),(882,8892402629997261095087),(883,14056855885013754445856),(884,37782916774058282308821047),(886,544994935116857380),(887,210012828319775),(890,227054654545955),(892,2040009),(893,463924643997802569),(894,139102851383354),(895,8892375605649576747166),(896,563010433741979690),(897,3416427),(899,3481963),(901,25636298783),(902,11437949708475417690167),(904,119858981978175),(906,1053968771675185248),(907,3481969),(908,1085478023464353958),(909,227055728476210),(910,29017208394613598349279262),(911,1008916274069856328),(913,209464213651524),(914,1715924790449496119),(918,563016481458847800),(919,4132421980222996709406),(922,181974409265182),(923,13135396890949712240684),(925,170427993727014),(926,2170443155649904483204641665015812),(930,107605761446326966176481300),(931,918837690426106012),(936,1116991672023973949),(937,132507124949175),(938,274851403513696068247367155716),(939,8301908620568121475208),(940,1720437187243892823),(941,14295670948),(943,25502392365),(944,16712081633),(948,614074481177551579073395228692),(950,139104396091548),(952,1044962122244219075),(956,9298276008119837245532),(958,4464382312605236477972),(959,1053968770869878868),(960,136904634491061),(961,1612345298024783945),(962,210013633601583),(964,14094708654722727190559),(966,131953945608298),(967,2877935295169953021982),(968,210013633912911),(970,118209782390950),(971,60480052248614),(972,544997684500004920),(973,1765473183785664542),(974,210013029621815),(975,981894678050455637),(976,563016480049291320),(978,195720318378052),(980,210019204644958),(982,1878054926186668087),(984,1013431976714698909),(986,963880283903303738),(988,25636356155),(991,196819762864166),(993,1035950524204638402),(997,126455917600820),(999,113262516822174),(1000,195719647174733),(1001,1116993324109987942),(1003,1004407182790541471),(1009,195720250826797),(1011,4612231004014105788445),(1013,131405465313438),(1017,9298240003519053504597),(1021,1080992567657357396),(1100,136354475983060),(1102,9445818463005819084973),(1103,76171477274750966666559556),(1105,14295793845),(1106,77380144857966264375173321),(1108,14430027959),(1110,544989436484976690),(1112,3121509),(1113,127006345191574),(1118,127008492937417),(1119,208915598770229),(1120,208915598811189),(1121,210014103363639),(1122,3088695),(1123,23891640325),(1124,108208011521562439939194918),(1125,109416273132223097295503434),(1126,1053942376483864633),(1127,3984978655114875707442),(1128,3481959),(1132,563010433742094389),(1133,1486240109874995269),(1134,1630365194897940522),(1137,102266796671027),(1138,195720318345252),(1139,1603335349118509092),(1140,17181909173),(1144,127008023060630),(1145,23891599365),(1148,544996034964029478),(1149,3383679),(1150,66527835938872),(1151,544997684231520312),(1153,100617462005910),(1157,3416445),(1159,208915598639163),(1164,25636233278),(1165,16711753909),(1168,1035937872303890517),(1169,14765695157),(1170,25703686200),(1173,3449209),(1174,118210252169382),(1176,1040453574143320214),(1177,195720318345284),(1178,3416421),(1179,1603350193397932105),(1180,66527836225592),(1182,3416373),(1185,1612398075388420194),(1186,129208187412655),(1187,127248593063336578107744306),(1188,1085498367583903945),(1189,210013231177790),(1196,37782326334113491792052260),(1197,1008923978503880788),(1200,4612172461069388365874),(1201,1035941177416278213),(1202,23892639749),(1204,208915598811195),(1207,25636356151),(1208,210013231177783),(1210,1135039062929211444),(1211,9445818456959444811977),(1214,27918278712),(1216,1720507014756220983),(1218,1013428127551529110),(1221,116556353429509),(1222,1139547060199948383),(1223,121510263562434),(1224,1153045214430625951),(1227,1080981572541161584),(1229,208915598639157),(1231,954865387798429759),(1232,130857387614409),(1233,117661166936149),(1234,1387175209643450404),(1235,1441184320042999840),(1237,1396149973036736534),(1238,100616052588692),(1239,195720653922372),(1240,208915598762044),(1242,195720251088973),(1245,1603340297793282121),(1247,13577312605488510935113),(1248,1724932538856071221),(1250,131957100691567),(1252,15705358435),(1253,195720318378020),(1256,14899929271),(1257,210014305083486),(1258,12483739711),(1259,210014304608303),(1260,68725785722939),(1261,11363464596172743024660),(1262,936859232539041861),(1263,58830784872510),(1264,1414164371814653978),(1265,1612349146650828835),(1267,1135039062929375304),(1268,3449191),(1269,2040049),(1270,1135029165176619094),(1271,2097401),(1276,563010433742258268),(1277,228705801322558),(1278,4058725100662133604402),(1279,33249076024624198285975602),(1280,8892375579808905945224),(1281,104465886920863),(1283,1657393389933281360),(1285,25233924149),(1288,25569468472),(1289,563016480049299512),(1290,563016481123303480),(1294,851282596235452572),(1297,8560329682882372329608),(1299,230905831194684),(1301,3449189),(1304,16711999669),(1305,68726859595835),(1306,1053965472335077482),(1307,1612349146651091017),(1308,25636487227),(1309,1135039062929227830),(1310,25637544127),(1311,1396148323836420134),(1312,1053944575775555645),(1313,122608365813934),(1314,112712626946228),(1317,1414163272303042586),(1318,127006345199799),(1323,210013902397534),(1324,1720433888440623195),(1325,563009333357953084),(1326,1117009269243183173),(1327,1711436585126076507),(1328,132506654802103),(1329,1135039062929260602),(1330,563009333358198839),(1331,1053958868621434964),(1333,1720503715952541790),(1334,123159531028601),(1335,72846303932862655343345815),(1336,117661972889721),(1337,210013230948383),(1338,228705801035831),(1340,1711436584387518493),(1344,210014305083451),(1345,1085495068646252742),(1346,1044957722989633672),(1347,767595366769121160316886384678),(1348,122608902586519),(1349,119861129519199),(1350,123159933796447),(1351,126458199302230),(1352,15385620503041577467954),(1353,126458065084500),(1356,1878054926186668085),(1357,104575551794423932041486355),(1359,27918057531),(1360,441404446032224311),(1362,1135024762164027489),(1363,1720435536902676542),(1365,33249260510082084415021106),(1366,1720491618371223636),(1368,118210252177591),(1369,8560329704875088339145),(1370,9335137998564702724284),(1371,1369155862660497451),(1372,210013029621791),(1373,127008023060663),(1374,139102851514458),(1376,14429184023),(1379,981901275120279642),(1380,1080990369439408224),(1381,60477099384858),(1382,1720437187243630647),(1383,1085496718316462281),(1384,441402797100351538),(1386,15385080012813586194474),(1387,128657222557782),(1389,1819483939358957602),(1391,963869284424654900),(1392,136355146301539),(1396,1071983719337238694),(1397,1008905280698359860),(1398,128654940856372),(1402,900818888030871604),(1403,1116958684795887670),(1404,1117021365884354671),(1409,1035945570160394325),(1410,14094393464880950100040),(1411,14429904991),(1412,963880283500650548),(1413,208915598368813),(1414,210013231226939),(1415,6369374840931900075437192479227932),(1416,1396148323836420118),(1417,777511577262185825678112555031),(1418,13355938164705535516714),(1422,1071983718196240559),(1423,14429904967),(1424,128106796474565),(1429,62129588224062),(1430,120960574906568),(1431,11584834534455803854867),(1432,900818889641566260),(1433,1711436584387567645),(1434,1135039062929571936),(1436,70126184003807081819349128),(1437,1135039055815106663),(1439,210014305083454),(1440,139103322153108),(1441,210014304690223),(1443,209463542431794),(1444,1053968769125048378),(1445,62129588387908),(1446,14093794414105383624759),(1451,14094276341596508635188),(1452,16711753911),(1454,138550679928895),(1455,1342130966160039973),(1456,6369414459848860486064506487029797),(1457,12765570287955625025562),(1460,563003285910020155),(1463,132506655056073),(1464,1153045214430625887),(1467,563016481123033144),(1471,1711436585126027349),(1474,1711436585126027341),(1475,14094708618988599263279),(1476,911217564834510596294926811183),(1477,1135039062929473620),(1478,981901279079587892),(1479,208915598680141),(1480,229256563843149),(1481,14094708618988599263263),(1484,981901280421765192),(1487,195721459228708),(1488,4612095893827939188789),(1489,11806479191216153337904),(1491,954873084648562746),(1492,1441211808303480877),(1493,123709488226505),(1494,495452590168326182),(1495,1657386792527847503),(1497,208915598770235),(1498,25636429871),(1499,210014304657455),(1501,123709890928812),(1502,1135028614817333413),(1503,1035947775290556499),(1504,14429962423),(1508,68010010358603125854814358),(1509,127005942538390),(1510,123709353722004),(1511,127005875413142),(1512,127006345191605),(1513,242661032893111665791353634836),(1514,227055661441083),(1525,68727597834293),(1526,8892375605648435757214),(1529,74962256307204769859534900),(1530,900818889641484340),(1531,13135162773048992120900),(1532,1720433888440623191),(1533,11806195461140892614685),(1535,109963645616191),(1536,1878102211830980715),(1537,210013633888303),(1539,11585118260682169860122),(1541,1117015867252473951),(1544,1035951073959657567),(1545,16711999671),(1546,1135030265761988703),(1552,136351656124469),(1553,13893099706),(1557,13135216819544397938756),(1558,963880283500453940),(1559,136354475983048),(1561,102266662002749),(1563,14094393462683537686590),(1564,963872582959538234),(1566,138554573144173),(1568,1135043461243666541),(1570,1053958874460004458),(1571,1135024768069632121),(1572,1008923978503880790),(1573,900818889641361465),(1574,1135043461647220856),(1575,1711499815500619836),(1576,8892375579808771711112),(1579,1135017065582633057),(1580,12617949332),(1581,74962256307206961366515768),(1582,963886880973070394),(1583,1135035764393869423),(1585,104465887043743),(1586,777501304935034428973220593690),(1589,11584929111147557642266),(1590,25233924151),(1591,128655343566911),(1592,210013902397499),(1594,138550948364351),(1595,1053959974776938602),(1596,126456320278591),(1598,9150512907099087233144),(1601,136351657132089),(1602,1135009372893577279),(1603,1008916280177008698),(1604,12752183462),(1606,15385080012813586153514),(1607,8560325195777231667401),(1608,1085495067035492527),(1612,1008922876978339894),(1614,1720507014756221022),(1615,1035945575461994593),(1618,954873084380127286),(1620,136351656640575),(1621,1720507014755827806),(1623,14020561426196525269084),(1624,1693476619422187641),(1625,1117002666804420677),(1627,1080980472224227440),(1632,2040039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2473926 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ec3dc89d306a9 0x174c43a84970e52 0x63e309887701e2 0xd560478081100d) (w 0x109c42985e51062 0x184c43b801b10c2 0xcec430436b90f2 0xcee30988770036)) (q (w 0x1ee44188a570141 0x125c180872911f6 0x17a400c8a5a8143 0xab445988310e22) (w 0x2a0c4038a89011e 0x145c21388530102 0xdac19d80a110e2 0x6c430818f00f2))) (q (q (w 0x184c43b849704ee 0x26c436787a48037 0x1dcc43980190d7a 0x242c3af861310ee) (w 0x130c2e9872b126a 0x17a4078861310ee 0x1e627189ba8033 0x214a050c29906c5)) (q (w 0x179443c40f186aa 0x20c400c80f11062 0x71c4d5401981e2 0x1a34013869110e2) (w 0x10cc430884305ae 0x6400d8773084e 0x9e309887704de 0x9e013837d10f1)))) (q (q (q (w 0x8440b8827f0e31 0x47409482fd0582 0x25244388bb50cf6 0xb5c304896f0afa) (w 0x15c447d826f0986 0xc0c39986370e52 0x10cc421842710c2 0x201c00c861310ee)) (q (w 0x2182013c875004e 0x6c43b842713a2 0x184c013881d0032 0x3c614b8018804f) (w 0x1b5420a8231097d 0x22f43cf41298dea 0x21dc00c80f10036 0x165c013418f8c26))) (q (q (w 0x17940e3c18f10e2 0x8c31e86d484ef 0x24d42b88637037a 0x1bb439587290e66) (w 0x9bc1688c6d0452 0x8cc30988770032 0x20c40c7887109c2 0x274440e401984ee)) (q (w 0x66078801b0032 0x9c00c85471579 0x9dc4184019838e 0x6600c8807011e) (w 0x230a00dc34b17d9 0x89c25f40278c4a 0x63e05b8c5881e3 0x2c320e3c3a51425))))) (q (q (q (q (w 0x14d20edc2d503b6 0x246411480950002 0xcd40e28b0e8003 0xb5430f82f50cbe) (w 0x214c0158842812b 0x23c4038431086a 0x184c43b801910de 0x1c1248746811f)) (q (w 0xe5c15b818e838b 0x23c41889231146 0x21dc00c886f158e 0x24408142498c26) (w 0x23e04786fc8123 0x5e40ab80030705 0xb0c113835c8207 0x23c227887882f3))) (q (q (w 0x184c43b8249100e 0x7ec080881c84ef 0x21dc00c886f04ee 0x23c43c82ad0c26) (w 0x16ca00cc249100e 0x20ea047c37706e6 0xb6c17c4101843e 0x23ec04941fb8286)) (q (w 0x1d844ba81350127 0x15460980611392 0x202209ac5ef0bd2 0x92652f85f5055a) (w 0x157459a84590355 0x304c09a85ef0032 0x4d62f5813113d6 0x30a0d5c2011669)))) (q (q (q (w 0x1fc09842018caa 0xa5e2f5801884ef 0x15a201bc42f006d 0x914308805b00aa) (w 0x4c2168c5e9026a 0x17ac00c883f021a 0x216c533836710aa 0x1ec465410d8bd2)) (q (w 0x24d4381893311ca 0x1241f683ef01be 0xd4c48d88030442 0xd9c42d8a67021a) (w 0x4d4122885505a2 0x1dac2f58019081e 0x330442b85e910b2 0x3940b0404984ee))) (q (q (w 0x126660804900f7 0x1341a98061007d 0xfe267805b0ec2 0x16c02a8cc10355) (w 0x15dc00c85e906ce 0x330401f89eb0bd2 0x202a01fc049099e 0x296c00c82ad03ce)) (q (w 0x304443d82d70ad2 0x153c01f8135048a 0x3304442861100b6 0x23a440540498bd2) (w 0x16c02480610c2e 0x25d2024ccc10c22 0x179403089810126 0x272409a824502c2)))))) (q (q (q (q (q (w 0x221402488870a8e 0x211a026c5e91982 0x1d3438b86f9137e 0x221c2a38367193a) (w 0x30442f488850092 0x3304026887b007e 0x179418c805a8093 0x30f2024c0150092)) (q (w 0x6da026c5e90bca 0x27ac024409381b2 0x27e43b0819e8093 0x17ac01f877f0902) (w 0x16c0248cc110b2 0x1246608b8b0bd2 0x25d201fc2770bca 0x1260b085ef00c2))) (q (q (w 0x122030c5e70031 0x1263b080811982 0x1ea06cccc10375 0x12406c88031462) (w 0xa42024c16100fe 0xa140ae407b81da 0xe4122407f8092 0x1d2c32682290112)) (q (w 0x13841f18ac91472 0x21ec0fa88550032 0xfc10f8cc1099e 0x36603f86110092) (w 0x30dc3a589e900ad 0xfc10f82d51592 0x36403f86f90c22 0xe2a02bccc10092)))) (q (q (q (w 0x178c546407f8092 0x37e2f1801881b3 0x39629e86670a75 0x112a01bc03714cd) (w 0x256a086c63108ae 0x12402b8c490846 0x1be4024803901ce 0xa0c024815c8073)) (q (w 0x27bc127892281cf 0x2a4c27089208263 0x14020810c826b 0x1bec0e883c70a0a) (w 0x16a42c2854d13c6 0xf8c5cc8bbf0ed6 0x4d455083ed07de 0x39c30880150262))) (q (q (w 0x1d344f486d30e2e 0x9143d4874b0e92 0x1be400c84990072 0x14ac66080570f02) (w 0x1601f821f0092 0xe438f8aa10489 0x64024803f043e 0x7d45cc80051392)) (q (w 0x122a020ccc10026 0x87c01c8245006e 0x140098367007e 0x5402b80410792) (w 0x2a7a002c9eb0df2 0x18ac086401380ca 0x15c6608c9e806f 0x3ac109403996b2))))) (q (q (q (q (w 0x2b2c3c183c701da 0x1062c28841151e 0x1042148bff0501 0x28ac4f4871711e6) (w 0x2a2c3dc874b0e9a 0x27bc30e85e30032 0x2d644f580570092 0x87c11180391826)) (q (w 0x30b44f58015007e 0xe6002805716b2 0x216c020c5850221 0x9ec01c89eb00fe) (w 0xe413e807e81cf 0x1fc24d885680ff 0x248203fc03901ce 0x304c4f580150082))) (q (q (w 0x2d6401c807f00ae 0x124267851a8073 0x3304357404193d6 0x1fe02086f900ae) (w 0x2e3419988f30241 0x140432684ff1732 0x27a434d8189026a 0x1d2c3a48a2b0d22)) (q (w 0x126400a87a90b0a 0x1447189eb00ae 0x6401c82450df2 0x10403f84fb03ea) (w 0x2bd200ac03f043e 0x5440280570df2 0x5040704041800a 0x1d3c1428637134e)))) (q (q (q (w 0x1a2c11f80a30f3a 0x87c58880bd0536 0x1401f88e30d22 0xe4122804104d6) (w 0x31406c805a800b 0x1600a8049000a 0x17dc00c85e300b5 0x269c35487b90992)) (q (w 0x14353873f0e96 0xfc10f829b00ae 0x1601c82450082 0x2ef200acb2d0a85) (w 0x63c3ad80c1056e 0x23a01cc8a3072e 0x20ec44780ef01d6 0x1c3a01fc0050f0e))) (q (q (w 0x1c044474041871e 0x227a024c005112e 0x1541244057800a 0x88405f8a9080b7) (w 0xc4203fc72b09f6 0x149464740bf81d6 0xe601c8922818b 0x41206cc67714d9)) (q (w 0x30ba037c06f0786 0x1dba073c0050056 0xfe2082c76b084e 0x2262090c06d03fe) (w 0x2adc1464131800a 0x18dc340826105f6 0x1d0c1fc89d10d32 0x125c26584a10e72))))))) (q (q (q (q (q (q (w 0xa8448783ad0b32 0x20ec3bc89d905aa 0x213456788890bd2 0x21742338131085e) (w 0x142d68881112e 0x5760028888826b 0x21720b0c0051021 0x144354189800a)) (q (w 0x67e002884c831f 0x186a0d5c005112d 0x1444941b7800a 0x74600288268377) (w 0x1e1a0f3c005111d 0x1444041f5800a 0x87e002898c8427 0x1f4a122c00515ed))) (q (q (w 0x145f94249800a 0x9ae0028c2e849f 0x319213bc00518b5 0x14626427b800a) (w 0xa060028c2084fb 0x32a2141c0050ea1 0x144a34285800a 0xb460028c7c856f)) (q (w 0x32ca17ac0051881 0x1452e42fb800a 0xc0e00287688603 0x5a199c0051191) (w 0x145704017800a 0x25e00280968677 0x9821aac005075d 0x142ab4261800a)))) (q (q (q (w 0xd9e00286aa86bb 0x320a1b5c0051815 0x141204373800a 0x160028af88483) (w 0x33c1bec27904c5 0x202421588048707 0xe2c33b8b308717 0xe0a1c5c80906e6)) (q (w 0x274428483978306 0x6a41548a4c873f 0x29ba0d4c1870646 0x147c5e581a91402) (w 0xc8e22880188553 0x38e5e080e30705 0x6a21c5c2710715 0x2f2a0d4c03b0a3e))) (q (q (w 0xec15443ab819e 0x168c3a942a9830e 0xec06582a8875f 0xf062908ada8553) (w 0x79a1e1cc870201 0x2e9c08043c5988a 0xf2646681e6878f 0x5721e6cc470355)) (q (w 0x262c0fa43d188ea 0xf762dc81d087b7 0x4c2059c0b30375 0x9e41d540e781ce) (w 0xf7e2928c908757 0x2292018c03102a1 0x145c0ec41518b42 0x71613a81c483b3))))) (q (q (q (q (w 0x190a1f7c01f0c81 0x9d417544038042 0x45e1f1811685d7 0x7d206cc0d90261) (w 0x445594105820a 0x102622c8b688023 0xd5a18ac8c70629 0x9fc00b426d84da)) (q (w 0xd5e25c8018802f 0x62206c4730031 0x12bc00c441388ee 0x10a625d80188847) (w 0x12f200cc0f50031 0x10e42f640f58872 0x10e621c84c08857 0x82e3ca820b0199))) (q (q (w 0x6e28c81870035 0x14e2227c22317a5 0x1642228c3e3168e 0x2c2222bc4e9039a) (w 0x151c0dd445d8756 0x8bc315447383ce 0x11d636986d516c6 0x1b4c23a8377088d)) (q (w 0x404117803e88eb 0x6d41f6862a88ef 0x1b4c14689e10612 0x1aa223ec2230d36) (w 0xb5423e847f8e92 0x40423f821288fb 0x14bc21e89fc8903 0x120434d828d13c2)))) (q (q (q (w 0x7d40b0822308fa 0x154c2a884e30426 0x31aa21ec10105aa 0x1b4c34d854b01d6) (w 0x14bc03d862488fb 0x1226076849c80f7 0x17fc21ec9230879 0x179406f821f0532)) (q (w 0x3b4075837e8917 0x164c2ca852d0896 0x6d41f680368897 0xa5201bc541088e) (w 0x582222c5cd088a 0x11dc146829b06c6 0x1114550844903a2 0x1c0c22580370a66))) (q (q (w 0x114c240869b0da6 0x40416a848b0c06 0x15142f2821f01be 0x1544271821303ea) (w 0xde0f382f50aa6 0xa1c224847713f9 0xb5434d84450da6 0x23a224c2130932)) (q (w 0x10fc14a8231045e 0x14cc222854b0892 0x79c2a984e303ea 0x1a6c16a82130932) (w 0xa2c21e408f8da6 0x23c2a081b5021a 0x79c2a984e303ea 0x1b4c14382130932)))))) (q (q (q (q (q (w 0xdc17a85fb0e06 0x11342e68294806f 0x116c19a849d01da 0x1654297852d0896) (w 0x1b4c34d84990b26 0x154c2a881f5006e 0xde16a821303ce 0xa3414a829d0911)) (q (w 0x84c01b847e811f 0x5843a98280806f 0x5140a1837e821b 0xa2e2f281008287) (w 0xde17a8189006e 0x5840e8837313b5 0xbd401b80de853b 0xdfe13089fe806f))) (q (q (w 0x1a6c147873d0519 0x183c4fe874907da 0x115423a874887db 0x7d410f80df0f72) (w 0x10f627185cd0426 0x79a21fc3f10261 0x1a5c223443d887a 0x27f436b82df05c2)) (q (w 0xb7e1f184550c9a 0x37a222c42f033d 0x84c0fa800505be 0xbd401b843d09c6) (w 0xb7e0f385510aa6 0x74455083e301bd 0x2aec222443d89c6 0x10f621e843f0426)))) (q (q (q (w 0xd5e21483570019 0xbd401b843d05bd 0xde17a821f03ce 0x84c2178b6f033d) (w 0xb7e3128608843f 0x4345fd443d80da 0x15f42ca81430622 0x7d43048919087a)) (q (w 0xdc145410d82c2 0x7dc049403785ea 0xce40b981028127 0x5ce27487bf13c6) (w 0x101c089889d0131 0x18542418ab507b2 0xdc2a282f508e6 0x15c4386818e887b))) (q (q (w 0xc9c34383e9061a 0xdcc522829d089e 0x40414c81d102c2 0x120c20380a3016e) (w 0x120c202843f8bca 0xcec23980df156a 0x10f401b854505ea 0x183c25283f8887b)) (q (w 0x3ac29781b30622 0x1d2c147828d01da 0x14bc46140eb8d3a 0xc42224c64d0e96) (w 0xa3407e80ed004e 0x15440fa8449052a 0x1d2c2e7869f0aa6 0x37c16e83e30c9a))))) (q (q (q (q (w 0x6240e881e70676 0xbd41308101087a 0x3f6212819e804f 0x9c02a85e50355) (w 0xf4c1dd85bc804f 0x112624182f4887b 0xdb61b683b91671 0x9a1dcc449006d)) (q (w 0xb54145445593a2 0x1b5c223852d13fa 0x195c01244478c9a 0xf8414f83430806) (w 0xa4403d80be88b7 0x1b6c363869f08b6 0x183c297844b0dae 0x88c118822f0e92))) (q (q (w 0x179408082d508ea 0x15442a984a3088e 0x7d417a833b0826 0xf84229803703ce) (w 0xee40c48455031e 0x2fe14b810080f7 0x27ea148c1ab13b2 0x179408082d508ea)) (q (w 0x114c20982908773 0x88c63181608523 0xcec22385e50202 0x114c21c813d05ea) (w 0xa440c4818f07c2 0xdc013807b092e 0x15441dc429183ce 0x15f42d1815d09d2)))) (q (q (q (w 0x121c0e182190b86 0x142425b83e305ea 0x15140c482910846 0x125c22981e703ea) (w 0xdc03d84d109a6 0x11d203dc0370892 0x183c3a486d3022e 0xa2c148c3e305aa)) (q (w 0xee627481c303ea 0xee425182ed031d 0x121c2418189000a 0x5740f3841308a6) (w 0xdc013807b05ea 0x111e212818e8773 0xee40a8819f05da 0xbd430a84830312))) (q (q (w 0x9c01b854500f6 0x168428c85bc80f7 0x2644006415187a6 0x185403d81510436) (w 0x1f5a1dcc545006e 0x141c09784db027a 0xee42e185c70b46 0x1ec01b8615004e)) (q (w 0x97407043b98a8a 0x1d4a070c8b306fa 0x38413c8a4d01e6 0xf5c02c810f0226) (w 0x180c0a880270772 0x151403d80370c2a 0x146413c81a481c3 0x3840f181e10492)))))))) (q (q (q (q (q (q (q (w 0x1854301802709f6 0x38603d8545006e 0x2c74590820b1489 0x64400685a30dfe) (w 0x1934075410f880a 0x7d419d85510aa6 0x3ae0b0822303ce 0x54600685a31639)) (q (w 0x3aa070c0e105e9 0xa640c783e91246 0x37c03d86150c06 0x179408082d50a8a) (w 0x81a075c03705ea 0x258c04c83d906be 0x2d0420281131152 0x3ac0d2c6150c06))) (q (q (w 0xbd4070807b0a8a 0x10e2075c027006e 0x81e26a80df125a 0xf640f480750406) (w 0x83410342038c2a 0xf640f482030b86 0x63a03ac0750c2a 0x40411183831556)) (q (w 0x80e0b0818909d2 0x67c10182d11911 0x1d60c1854500ea 0x9cc1eb81e904bd) (w 0x1d40c18615000e 0x180c0ae81e701d6 0x142a2807b0c2a 0x384013803705ea)))) (q (q (q (w 0x66c0ce80ca80eb 0x170c1eb82bd0406 0x3400281e70766 0x67c01380750b56) (w 0x1ec30a860302ba 0x151401b80e105ea 0x6540cb80dc8197 0x16410181490226)) (q (w 0x97a06ec1e1057a 0x16f417481a10332 0x32c06e83d7148a 0x79c301815d033e) (w 0x142a2807b0c2a 0xbd403a85ab001a 0x32e0708027006e 0x3761ec85250b79))) (q (q (w 0x40406f8073031d 0x58406585e5034a 0x67c00281e709d2 0x1d401385ab01ba) (w 0xdc17a861500f6 0x1ce070815d0a8a 0x664481813904bd 0xf5c2e185bd0342)) (q (w 0x342d58073000e 0x180c01380e100ea 0x1ec17a80370c2a 0x10f426a40078a8a) (w 0x1352039c3d30332 0x9cc12f80730762 0x18542f28c2307a6 0x88c5b883ec80e7))))) (q (q (q (q (w 0x179406f810105aa 0x15440ae84e903ea 0x180c14c81e70aa6 0x5841e980050c2a) (w 0x38417a800700e6 0x151401b802700f6 0x9e2518290800f 0x402003c00708e5)) (q (w 0x8b409840378bd2 0x275c0b1864680e7 0x13d43f1853d0d86 0x1c1c2d889d31186) (w 0x104438987490dd6 0x88436a871b0c8a 0x139c0e983ee80eb 0x193203dc4f309f2))) (q (q (w 0x19ec07784430af2 0x1b9a065c125093a 0x1e6a070ca7908d6 0x18435640eb8b1a) (w 0x14243b8830e8227 0xcea092c50d0302 0x19453a41498bc2 0x2e3c45889368303)) (q (w 0x16640bb87968307 0x17a40f3417785c6 0x65e22f84b2832b 0xde20ccc1b50529) (w 0x66e29f853d0b26 0xfc14f8b2f06a9 0x14ec0fa80e506ea 0x79c003853d0366)))) (q (q (q (w 0x10940c4403f8202 0x101418040e5833e 0x1c27484110626 0x27440c7419d8a56) (w 0x6ce24b84a30343 0x7d408082610522 0x6d4253803e83c3 0x7d408082d50522)) (q (w 0x14ac003853b06ee 0x1a743828b150bca 0x114c29580070c9a 0x120c0c483e30386) (w 0x121c2c784e90826 0x17940e181e0807f 0x114c274858f007e 0x121c24181890826))) (q (q (w 0x63c2be8aa6807f 0x145c1ec82c90b7a 0x1d2c3758331033e 0x1c19d864d0e36) (w 0x121c2ba86150a56 0x104c241818907c6 0xb74130803f02ba 0x6d62f2810103a2)) (q (w 0x13441ec80e50341 0x9c0c740e58906 0x86418d402783ea 0x171c2de857d004e) (w 0x62420984530c2a 0x121c2ba81c30906 0xcec0da85e50202 0x14640da80e50a56)))))) (q (q (q (q (q (w 0x2b52013c03f02ba 0x183c14887490362 0x125c4bb403f85aa 0x9c30a819d169a) (w 0x7441bf810081cb 0x14ec096853c833b 0x4b6295800703ea 0x24e2055c0910155)) (q (w 0x28dc0ae41a18932 0x9bc23c41b5800a 0x4e410282ee83c3 0x5fc0f882630346) (w 0x68e1a8805882ff 0x1ee463787591071 0x20ba0f4c4a30576 0x7a443388691502))) (q (q (w 0x7c624c8a6a83d3 0x80e38a8639103d 0x20ca102c2d51071 0x24c46e420785aa) (w 0x9dc47186188127 0x30412783730bca 0x2d0405184050626 0x1d2106c5e10906)) (q (w 0xcec5958b4b0882 0x6ec0f380070d5a 0x3040b081d10bc2 0xa1406f84050626) (w 0x137203ac483041a 0x1dc5ab420d8962 0x1c657680708433 0x1db455a82990ef9)))) (q (q (q (w 0x238c1b980a3016a 0x101c124c5e50182 0x37c2f0848300e2 0x275406085e511c6) (w 0x2c42038c0750bca 0x107405e85d3118a 0x92418687fd0ffe 0x29142028373064e)) (q (w 0x101c05a876d156a 0x1c406085e50906 0xcec21f407180ea 0x101405a876d156a) (w 0x178406f8071080e 0x57a038c48300ea 0xec42e180af0fd6 0x7740f183211682))) (q (q (w 0x2ad420282c5143a 0x137c0a6814b0eda 0x18542f280b107b2 0x120c060807100ea) (w 0x174c2168c4a80e3 0x1d6515892b17ee 0x178403a874b03d1 0x101418985e501be)) (q (w 0x2b4203ac4830182 0x88c0c780df0292 0x40416a80c102c2 0x5fa03ac0750bca) (w 0xec13c809902d2 0xc842f280b5015e 0x1c403a8b41080a 0x9e40d440758906))))) (q (q (q (q (w 0x1c41cf80748133 0xcec111805280eb 0x14e0b0818f0202 0x212441584e3089d) (w 0x2ad414c80a3085a 0x2c245a080b50eda 0xfa406085e50bc2 0x1df2057c07501be)) (q (w 0x2c2413880af01ae 0xa6405185e50182 0x2d0405a876d156a 0x179406f805300ea) (w 0x372057c0c10bc2 0x52c3b684390776 0x2c41ec84df029a 0x2bc06f86150906))) (q (q (w 0x43c55a40af80ea 0x2d4186834f0eda 0x2d042f288a905da 0x1c403a8483080a) (w 0x2d43b640b1815e 0x120c0688bab034a 0x1d405780b11682 0x7ac0e8407180e2)) (q (w 0x1c41354075853a 0x2c61c98832815f 0x110c30f85791531 0xa3c0c582f901de) (w 0x1ccc34d88fb0c6e 0xa6c2e9872b0e52 0x2244198809040e 0x2d61c584990eee)))) (q (q (q (w 0x2c2068c38b0bae 0x37c1c580b5086a 0x37606080710bca 0x37441589250d51) (w 0x37c1c580b50162 0x2d606080710bca 0x23405582d30401 0x167c348847d0c6e)) (q (w 0x1d43a587490e9e 0x58414d87a903a2 0x1d624c810105aa 0x28c11f8bd50d0d) (w 0xedc07a8133135a 0x1d445480cf13a2 0x1c4109840f07e2 0x58408082230536))) (q (q (w 0x1a4132408d8182 0x1aa4270813d0e96 0x57419783b701ea 0xeac45480cf13a2) (w 0x84c046826906e6 0x1c406f80b50202 0x1a62f280af0182 0x2782046c0710015)) (q (w 0x1cac34d86d50886 0x81c43d84e10ba6 0x22f404488331012 0x2261c584970932) (w 0x932051c38b0161 0x17840f840ab865e 0x22405187a91576 0x1a42f2808d01be))))))) (q (q (q (q (q (q (w 0xe2c49280c100e2 0x14a044c0c100e2 0x2242f280df0bc2 0xdcc03a40538182) (w 0x14c20780df0cee 0x3041f880890426 0x14e2f2806900e2 0x31a027c2ab009d)) (q (w 0x86c1ca4069839a 0x1d611280f080e3 0x16045d7812b0125 0x6ea044c9d3167e) (w 0x2ab2046c053196e 0x24d458285810c6a 0x24e39488fb0e56 0x9c440c80311005))) (q (q (w 0x2002051c5d30c72 0x18e413888170062 0x174c2c080a30866 0x1e92049c09314e2) (w 0x62417d82d50c66 0x23404980070202 0x14c1e285e500a6 0x106020859a811b)) (q (w 0x24e12986210da9 0x232057c05314e1 0x130c33d408d8bc2 0x2d62f4882c8163) (w 0x2062060c053132d 0xf22063c7fb0c72 0x37642c85d30dc6 0x1c72077c2c70111)))) (q (q (q (w 0x1adc3cc83a3063a 0x3c44e8837281e3 0x327435182db092e 0xdca078c9c50c12) (w 0x24ac2e983d10222 0x271426180f10e96 0x9a415480b281e3 0x7a435c88da8167)) (q (w 0x1c0c47d86c10d86 0x1ca41d083850796 0x24e43cc86b70e56 0x31a07ac5810ba6) (w 0x26440d410f8132 0x160431c810f084e 0x23402980c118ee 0x193404c82608183))) (q (q (w 0x4041f08a390e96 0x624356833b031e 0x179404680530182 0xf544ee89328183) (w 0xec0e28a2b13be 0x215c063874b05aa 0x27140298aad105a 0x28e461c40c78a8e)) (q (w 0x250c1b4410f938a 0x16bc1898865077e 0x27a438b89af084e 0x43c3a5874d1456) (w 0x265c4e48547018e 0x372063c053138a 0x14c06388370096 0x8c41e0404b938a))))) (q (q (q (q (w 0x7bc1998229045e 0x1d2c3a689e9056e 0x40416a8a3900ba 0x79c0dd818902ba) (w 0x271402581f5000e 0x23402980c11392 0x9c4256404b8bca 0x265c1a9854701ea)) (q (w 0xf844e0405d98ee 0x63c0b081011472 0x1740c486ad0676 0x23426180530096) (w 0x24ac051404b8bca 0x1763fd8aad0e96 0x271441c84b10f71 0x24ac05985d28147))) (q (q (w 0x28e4e280a30e96 0x28c31c80311049 0x2cfc16780cc8167 0x19ba060c58108f6) (w 0x16bc10a839d02a6 0x272c36180c791ba 0x28ac3818717136a 0x3043a587490e9a)) (q (w 0x30611985810a8e 0x1ca447d820d0f71 0x30441b8c6f01ba 0xd4c261805d0166) (w 0x30613888fc8167 0x28e40788390146 0x61406ec5091179 0x3d62be89c5068e)))) (q (q (q (w 0xd4c2a3822d01e1 0x30441b40a38146 0x17407a80a3101a 0x31c27a405d8166) (w 0x28ac3818717136a 0x2cac3a587490e9a 0x130c11982d51472 0x6ec0f3800706a6)) (q (w 0x40419d86ad0312 0x2342f2804b00ba 0x53c06f40a380a6 0xcec08080a302c2) (w 0x12c02e81bb0d5a 0x178404680530bca 0x21c027823c8097 0x24f449a83f90f1e))) (q (q (w 0xa02027c5d30e56 0x1f417c405d8132 0x2c7406e407d85fa 0x7544984087868e) (w 0x169c284408d810e 0xc6a043c087011a 0x38a046cbc105ce 0x28e06789d1130a)) (q (w 0x1db2059c42313a1 0x18542be85bd0816 0x17c2060c52507b2 0x304304874b1256) (w 0x2bc2f289d500a6 0x263c26f40c18096 0x3c0a5836f0682 0x31e28b83d90076)))))) (q (q (q (q (q (w 0xd042de85730655 0xec00785a306de 0x145c1ec8615018e 0x31e057804b00a6) (w 0x21941f182d700fd 0x12943b788511036 0x23ec04f82190946 0x27a03fc3730e52)) (q (w 0xf6430a84d5092e 0x1ca447d804b015e 0xdcc2e9807f0826 0x178402980c1018e) (w 0x2e1c271862c80ff 0x8ec2218198813f 0x165411484150daa 0x2be34d8859105a))) (q (q (w 0xf8c36a8229078d 0x172c04f40af815e 0x1ea448c806b015e 0x1ca447d857108f6) (w 0x174c13784fb0e56 0xb2465285ad04de 0x1fc02580df00a6 0x2d2203fc5e513aa)) (q (w 0x92c23d83e30f5a 0x2754395872911f6 0x179402980df0ba6 0x27e137807f1392) (w 0xcbc219800f102d 0x2064411882113be 0x27540258053013e 0x1fe2f0807f0bca)))) (q (q (q (w 0x113423080ed0231 0x23c0d885370612 0x67408b85930b2a 0x98408081f50946) (w 0x1a7c36c80df07c2 0x9841f085cf0c9e 0xb24467819e811f 0x37c0f38189000e)) (q (w 0x1794130808f031e 0xa1402981890096 0x23e03f833b03ce 0xf8c120874901c9) (w 0x1794080826101be 0x624025808f02ba 0x1fc0f381d100a6 0x9a4530407f8bc2))) (q (q (w 0x1fc1d580c6811f 0x2be1758a70813f 0x31c443240c18062 0x29ac2518867105e) (w 0x12c02980c0818f 0x249455640c180fe 0x376401877f04e2 0x1d2c326842701ad)) (q (w 0x174a063c3e3018e 0x202c1e8883506b6 0x234458f831e81af 0x28c40040e58e62) (w 0x20da051c5d304e2 0x1cac072880d1532 0x31c21980d70146 0xc6a051c3e31392))))) (q (q (q (q (w 0x35e43280c787be 0x14c06080a301b9 0x179406f809f00fe 0xa6c5b089a4813f) (w 0x178404f40a38446 0x1d24381812c813f 0x183c230822f0462 0x1c0fa803f13fa)) (q (w 0xf8c0f384e905aa 0x168c3b685bc807f 0x145c26f814b029a 0x63c212819f07b2) (w 0x1fc1d581890c2a 0x12c0f3802700a6 0x6cc01f4027813e 0x1406f85e50202))) (q (q (w 0x62403f802702ba 0x9e2f08053013e 0x1c0c077403f8016 0x23ec39887170e56) (w 0x8b4536404b8e52 0x27e06c820280ff 0x30663680d9103d 0x1d7206ec2850c11)) (q (w 0x8400e801f0e8a 0x154c01184f4803b 0x5c41b28420803f 0x218a010c795019e) (w 0x14c24c84a300fe 0x126404f80df004e 0x8e013805301be 0x20fa01fc293007d)))) (q (q (q (w 0x2062039c43500e6 0x27e3bf863901b2 0x215c40c82930015 0x9c52b896f00a6) (w 0x207a072c72911f6 0x23ec4b78053007e 0x10c443d80270e52 0x1ca447d8a5701ca)) (q (w 0x8c0298a35004e 0x1cc04f4023804e 0x14c060403f90aa 0xfc2188023004e) (w 0xd5a011c02700a6 0x4c2010c0210416 0x2a84145403f843e 0x6241f1849903a2))) (q (q (w 0x19dc013821300a6 0x4c4217819f004e 0x84c0c4833b01be 0x8e01380530046) (w 0xbe2013cb930cf5 0x8a029c145053e 0x24ac65840238bc2 0x27e1378c9880e7)) (q (w 0x6b2060c3d90189 0x30e32d849d0186 0x212a06fc3e30ad9 0x265c42d8433045a) (w 0x4628f801081cb 0x24d42a387e30095 0x188c31d404b8e56 0x2dbc53640ed882a))))))))) (q (q (q (q (q (q (q (q (w 0x3c621188bc81df 0x10cc4028b6f1001 0x9e415440f5884e 0x446211841a821f) (w 0x9b416b81970cf5 0x43c1ee82210f12 0x1cfc39c869111f6 0xf3456b854f117e)) (q (w 0x109c2618a7118ee 0x65c08841178046 0x205c01a82210233 0x138c28c83ab0a16) (w 0x2dbc42783c500aa 0x8c07a8433022e 0x4b6346881a822f 0x167428c89450249))) (q (q (w 0xab41ff8a12824b 0xf3435083dd01fe 0x109c07a8271022e 0x3d608b81250046) (w 0x8d403280b510b1 0x9c405ac5d30e56 0x3d43b5880310be 0xef207ac0230986)) (q (w 0x28f450140ff8046 0x45e0c383af0ea6 0x63c212810f033d 0xe32087c0f50312) (w 0x8c0d581f50676 0xa145d080608267 0xf8408781d10266 0x6240b081ab031e)))) (q (q (q (w 0x462087c02301ea 0x49401a80070676 0x74411085190a16 0x5840d5810f0756) (w 0xd601180f50312 0x15435e83fd09e5 0x242c49a88130f96 0x35418840f58046)) (q (w 0x14e45bf81d7059a 0x2e4447d80f500c2 0x5dc39587291216 0xe7c1b987fd0ba6) (w 0x202c56f88130eba 0x3a07ac023006a 0xf32055c2210156 0x13b431f410f8046))) (q (q (w 0x2c0c08cc4e11722 0x234447d896506b2 0x1ca449589351216 0x43c2e9872b0e62) (w 0x4ce07a8271006a 0x20a4067806b0221 0x138427682210156 0x1e2406140ab8046)) (q (w 0x176c21189d11052 0x2ac36a83e307ce 0x234447d857109da 0x1cac3988729058e) (w 0x1e2c20782710ba6 0x8c445802309c2 0x35c34688208157 0x25941ac8119081e))))) (q (q (q (q (w 0x24d448588d111f6 0x1cac39887291256 0x2ac13880350ba6 0x2ae01a80f50266) (w 0x205a061c433108d 0x13b43288789011a 0xd6449a896509c2 0x10cc1e3890b0382)) (q (w 0x19446888fb0ae2 0x29c439587310e52 0x2ac07f80c31416 0x200a046c03501ea) (w 0x130c05a40ab84e2 0x2ac011885f0ed6 0x19b2046c08d1006 0x1712055c2b302ca))) (q (q (w 0x2d615a846f014e 0x289a061c3cf0189 0xffc11c82370bfa 0x1a06bc0230356) (w 0x58411181010bd2 0x100422f829681eb 0x3d427986f30d92 0x13840c481ab01ae)) (q (w 0x88c08085cd02ba 0x30a06bc02302c2 0x1b4421b840f0a4a 0x35c1898317096a) (w 0xd4c0c481f50986 0x584113822507b2 0x15a061c035011a 0x6ac141845100c2)))) (q (q (q (w 0x2340ae84e10312 0x35e01180c3006a 0x35c1fa83fd02dd 0x13840c481610356) (w 0x30c046803502ba 0xfdc0b740c38046 0xfcc38d40d787fe 0x35c11f85c50d0e)) (q (w 0x8c0b081ab0506 0x8841cf81d081eb 0x67c212818f01ea 0x13840c481610186) (w 0x30e046803502ba 0xc4c01185e900ad 0x404292803b06de 0x23401a81610446))) (q (q (w 0x18bc13d40f587b2 0x79c23680e90bd2 0xd644cd898f0646 0xcf41da845106ce) (w 0x1a7439f839b150a 0x3c15b80c506de 0xa0c29280c70076 0x6ac0fa83d901ea)) (q (w 0x574270818902c2 0x30c1b9808d006a 0xe7c0c740358046 0xdcc01a819f084a) (w 0xd604681890186 0x138411080d701ed 0x8b406c887b1932 0x10c43bb88830262)))))) (q (q (q (q (q (w 0x23601a8aeb0046 0x1942061cb6f0261 0xd6453c879100da 0x1ca448588d111f6) (w 0x215c2e9872b0e62 0x217c42a876b0186 0xd404688030046 0xd453680350716)) (q (w 0xd401f8188811b 0x19dc0c7403f811a 0x1a545fc80dd033e 0x1c01f815d000a) (w 0x1ce447d813503ce 0x5840c484671336 0x23401a82130356 0xeac4d140358046))) (q (q (w 0x109c0318804807f 0xd4407872d08be 0xfa031c0231026 0x18c13483730552) (w 0x23ec540804a807f 0x21c1de404b8e52 0x174c0258891021e 0x8c01a8271112a)) (q (w 0x1e2448c81ec8097 0x12c4148b5d0e76 0xb1c47d85710d46 0x22542e9872b0e52) (w 0xfc13884fb006a 0x177c078404b8046 0x2fac2138869196e 0x9c42e9872b1216)))) (q (q (q (w 0xfe01a803f0096 0x13b416b82db009d 0x23e430484e1176a 0x234419f88951116) (w 0x259439488fb0e62 0x9c42e9872b126a 0x221a025c02312ea 0x2fac48583590232)) (q (w 0x234447d89650096 0x1cc4394892b126a 0x25d413885d30e56 0xfe01a803f0046) (w 0x200c42f8beb10b5 0x8c01a803f0097 0xfc03f8130807f 0xfc01187f2809f))) (q (q (w 0xd40258035009e 0x2dfc05f403f8046 0x6240b0890b00ca 0x6ac01a81bb0ab2) (w 0x281a025c023007e 0x13e24e80eb0746 0xc5418e80a50801 0x143a031c21d066a)) (q (w 0x2d42008227062e 0x176c031846f014e 0x1a8c2df804e80c7 0x28ac363806300ff) (w 0x19b439f816302ca 0x1c4c3a482831182 0x5840fa804b0d4a 0xd40dd85590312))))) (q (q (q (q (w 0x12e011803f0356 0x18e0cf83ab088d 0xd40c4816100ba 0x9f40258373007e) (w 0xd60118035007e 0x1c6c0cd843b0a7d 0x1ae4001815502a6 0x1f44083831107de)) (q (w 0x15435e8b9f1362 0x1d7c350880d15da 0x1ca449a890b0e06 0x1d7440985d30e56) (w 0x13a001c023101e 0x1a8c01fc06b066a 0x1d7440984630ebe 0x1cc438b872b1216))) (q (q (w 0x12e011872911f6 0x41c02582971865 0x174c395890b0bea 0x204c00185590e5a) (w 0x18402a40038046 0x17614b87fe8097 0x9540fe815902f5 0x19d420d80bd0582)) (q (w 0x25bc304803d092e 0x23ec2b8875f0432 0x174c39587291216 0x1ff43ae881309f6) (w 0xe001802300ee 0x242c0258bb300b9 0x8c40985d30e56 0x181454d40038006)))) (q (q (q (w 0xdec310825304ae 0x105435d85790ce6 0x172c2728b93009e 0x2e7c37685b10b92) (w 0x24d42ac81d3039e 0x1cc438b872b0da6 0x1ca447d8bb70ae2 0xfc39684630ba6)) (q (w 0x1cc438b811508c6 0x41c39488fb176e 0x174c395890b0bea 0x83a01fc72d0ab2) (w 0x12e0358625082e 0x25bc2be87531051 0x174c39488fb1272 0x125c064404f8046))) (q (q (w 0xcbc2ad404f809e 0x2d740c3848f04ce 0x47c15d857d059e 0x1b2c47d83e90946) (w 0x1464027405d8046 0x2254394805d10da 0x4b2027c5d30046 0x15435086490946)) (q (w 0x24d400e88fb117e 0xc2a00ec93d1216 0x76485801d024a 0x20e415685e9189d) (w 0x1a842f480d080bb 0x19402e801d00b6 0x1cac394892b1216 0x762e9804f0006))))))) (q (q (q (q (q (q (w 0x252027c02318ad 0x10c02380290dba 0x7cc32c8681042e 0x51c0c585bf05f2) (w 0x136451c87b91232 0x20f463a82230536 0x7414b80230f16 0x4bc09f40298006)) (q (w 0x64069842905d2 0x18402a85ba8033 0x2a023c2971866 0x1c4006405b96de) (w 0x61c00c85a30036 0x11c01440198a32 0x6345ae401b803a 0x8c08f82bb0afa))) (q (q (w 0x741fd886c803b 0x147c2e9872911f6 0x6c0018beb0046 0x21b41d58828803b) (w 0x2b0408440298046 0x21b401482d712de 0x23ec001884f085a 0x742e987290ae2)) (q (w 0x118c50a401d8046 0x2fac00140298abe 0x7600d801d008f 0x315c01189a11549) (w 0x7444181a10afa 0x6c0018beb0046 0x20f463a80a28007 0x4ac39a401d8046)))) (q (q (q (w 0x2cfc0fb83a711b6 0x30ac06d86c313a6 0x18401185ad1122 0x24d4381872911f6) (w 0xc02ec5d30e56 0x11c00d40038036 0xac43f340038006 0x1ca447d80d50622)) (q (w 0x5cc0bc401b8ba6 0x10543398703023e 0xc1435d89ed09da 0x182419784970256) (w 0x317c44881231272 0x1cc4468872b0f16 0x222c2e9872911f6 0x17a400e40478046))) (q (q (w 0x204c03580670cfe 0x13b4042869b127a 0x184011852b09c2 0x23ec39888d10e56) (w 0x21402385d30e52 0x1cc439488d111f6 0x222c27088130ba6 0x1bba00ec0230006)) (q (w 0x13b45c886510a92 0x11e4858b0b09c2 0x1cac02382a70fcd 0x1ca447d873111a2) (w 0x74c27a40718ba6 0x20d203bc5650bea 0x242c03289b10396 0x25f4001880b055a))))) (q (q (q (q (w 0xea45094087803a 0xd1403382b10d0a 0x23627084ed010a 0xb6c0d7808b00f9) (w 0x1ccc31b808d023a 0x138449a890b00ee 0x2344042872b1722 0x174c39488fb0e62)) (q (w 0x2594045c5ad00fb 0x21c2e9872b126a 0x298a043c01d0006 0x259411a80650396) (w 0x130c2e9872b126a 0x1e32046c02307e2 0x8d40328a630632 0x174c395893512ca))) (q (q (w 0x8c04683f10986 0xd400e808712ea 0x1efa00ec0230006 0x224462f8a590206) (w 0x1054339838f0d7e 0x236011888b09da 0x242c1ac8a790ca1 0x30544e88b5c812b)) (q (w 0x2cec49c8609092e 0x1384276806d012a 0x1cc44688975166a 0x24d44b2872911f6) (w 0x21c00e85d30e56 0x298a04ac0230006 0x221c03280bb052e 0x1cac48580951116)))) (q (q (q (w 0x21c59a89750ba6 0xe011801d0006 0xa2200ec5650659 0x17144ac869901f6) (w 0x7453c846b0e72 0x21e15182230aca 0x1a6460380fb06e1 0x1cfc39c8b5f0c9a)) (q (w 0x21c2fa83030cda 0x19c24e86570cfe 0x13b40428a73082a 0x19415186f70e92) (w 0x6ac0fa81010446 0x21e01184e102c2 0x21453981630f1d 0x1d2433684ed0f7e))) (q (q (w 0x19415181810dee 0x1acc646409589c2 0x28e52b85610e92 0x15ea052c0231079) (w 0x8c16540a78046 0x30e011886c816b 0x220a063c023109d 0x8c44540c98046)) (q (w 0x34e011889481a3 0x6aa06bc02310bd 0x8c41440db8046 0x3a601181b681bb) (w 0x1e2a078c0231121 0x8c63a40f58046 0x40e0118c8481f7 0x317a083c02304f9)))))) (q (q (q (q (q (w 0x8c60a41098046 0x4560118b8a8223 0x28ea08cc02312e9 0x8c085411d8046) (w 0x47e01183868217 0x279a091c0230d25 0x8c1c8412b8046 0x4be0118b5c825b)) (q (w 0xd9a099c0231779 0x8c02441358046 0x15e01180568093 0x10aa09ec02314c5) (w 0x163c04a40238046 0x36c08080870a9e 0xb94129408782c2 0x2562c680eb0236))) (q (q (w 0xd645c78a790669 0xefc31b8050827f 0xc4409f80e10e86 0x4840a1849d0afa) (w 0x1b43c88c030c0e 0x1462b185650a8a 0x214070c64714ad 0x1ce40b189e911f6)) (q (w 0x5f446c87010e7e 0x1402b88bf0cda 0xa1c2f4800703ce 0xd41f8815d010e) (w 0xc06d828302c2 0x9140488534810f 0x1ee434783ad0326 0x88c0328a3905aa)))) (q (q (q (w 0x51603680db03ea 0x181c0e8857d0ea5 0xa14086414792de 0x22f40cf80190306) (w 0x18dc0a384970932 0xcec45f817d0e86 0x4042f4800703ce 0x103c0b080db028a)) (q (w 0xc10980e9010e 0x4d40ca81008033 0x36c043c90b00ca 0x4343a48018821b) (w 0xc06d828302c2 0xfac23489608033 0xcdc161814300ea 0x27a431b824d05fe))) (q (q (w 0x1d0c0b28163042e 0x22fc33686810e7e 0x7fc0288121082a 0x16b43c8806d12de) (w 0x7345d6405189c2 0x7ec24e82d90b32 0x242c31b8339027e 0x1d2c3a4874f13d2)) (q (w 0xa12028c4e100a2 0x84c4a582cf0136 0x4360ae8075831e 0x14408680870e91) (w 0x7d400c836b031e 0x36c141821302c2 0x74200cc0e90006 0x19cc08d81270756))))) (q (q (q (q (w 0x67c4df858b082a 0x28ac18c81f50022 0x18dc0fd87410e2e 0x23ec35182130e86) (w 0x1564460873f0e72 0x1ce447d807501b6 0xa0c0b081bb1182 0xc00c810701b6)) (q (w 0x7cc0b283248023 0x182432585bf0cb2 0x1a943a4860b1746 0x66111806505aa) (w 0x1bdc3a4845701c1 0x236402481630d4a 0x15c055866d046a 0xfc400381e7000a))) (q (q (w 0x130c0b081f5006a 0x57406d82830022 0x6408085e90006 0x36c0fa82830b5a) (w 0x1ec200cc00302c2 0xec06281df150a 0x45a024c3d90a4a 0x1a840f382350e92)) (q (w 0x58400c84c307e2 0xd400881f501b6 0x90c09340518006 0x1a202bc1f501b6) (w 0x8d41c686a5060e 0x1c0f3833b09e6 0x14640b1809100ae 0x18a43258a2b0d22)))) (q (q (q (w 0xa14110812701ee 0x6427d805103a2 0x5840fa803507e2 0x36c14180110986) (w 0x2cfc0dc40118006 0x6635182d50832 0x40438380890329 0x1c5c03f86790032)) (q (w 0x23ec3a186370e82 0x19b40b188c10e72 0x6ec2ac80ab0506 0x4400180db02c2) (w 0x6607781308023 0x1462aa8b850621 0x2202bc49f0c0d 0xaec061400985d2))) (q (q (w 0xe2c008406581f6 0x2ccc539834480d3 0xedc07140759216 0x441b989d11152) (w 0x79c1b08bf880ff 0xa0c00981010bd2 0x63c109816101b6 0x1fc034815d06d6)) (q (w 0x1a613880108027 0x14940ef84850091 0xd45fa80498182 0x1fc402801306e6) (w 0x182043c01100d2 0x138416a822315a2 0x1fc0c78161006e 0x1bda01bc08702ba)))))))) (q (q (q (q (q (w 0xdc0f381b5046a 0xd41f88049033e 0x36c00984c306e6 0x4403f818f03ea) (w 0xdcc047808702c2 0x12ac55c40138022 0x17cc22f8854806b 0xb84377403794be)) (q (w 0x4c03481188093 0x117203fc013020e 0x1a400183730132 0x1822001c07f0026) (w 0x1ce425188fb0226 0xb3c2ac88c114b6 0xdcc1d5818f149a 0xa0c0dd801104d2))) (q (q (w 0x1fc00180db02c2 0x4611980038026 0x4f441a87630115 0x21ec3bb80468027) (w 0x116423288d111f6 0x284c39587310e52 0xac00140478ba6 0x9cc600852680d3)) (q (w 0x1dc03a407f8006 0x24d4600888510fa 0x1844e480031216 0xc49a896504e6) (w 0x284023407f80fe 0x1cc4468807f0786 0x174c395872911f6 0x182023c00300d2)))) (q (q (q (w 0x1c0c128808d0d52 0x29cc39888d10e56 0x2942e9872911f6 0x1ca446888fb010a) (w 0x32427085d30e62 0x1e82023c04701a2 0x4c034c003074a 0x1824539800080ff)) (q (w 0x1cac39488fb0ae2 0x32406e81030ba6 0x103c023807f014a 0x18402a82be8003) (w 0x24d420684050626 0x11e00085d30e56 0x118c5d483350c3d 0xb5417b82f908ca))) (q (q (w 0x242c150890f1766 0x18dc39488fb0e56 0x1cac49a89650e66 0x11e00980470ba6) (w 0x5b40b58bbb0345 0x70c397407f8006 0x2d42df88ff05ee 0x1fc123829901f6)) (q (w 0x1e1439986370172 0x1ca447d84ed014a 0x174c39888d109c2 0x5d4076407f8006) (w 0x1e7451f8b930daa 0x13b403f80dd0452 0x234447d85710f0a 0x174c39587310e52))))) (q (q (q (q (w 0x29407a84c3081e 0x402380d109c2 0x21ec2638cae8003 0x16d40388020808f) (w 0x11c001873111a2 0x1cac49a890b12ca 0x35a010c0010ba6 0x8406480478862)) (q (w 0x6c05940218002 0x1dc4b28b910042 0x21439589351216 0x1cc4468872911f6) (w 0xbda00dc4e10ba6 0x1ee451c85bf0eaa 0x242c47d86371616 0x1ca439981af08da))) (q (q (w 0xa842e987a10e56 0x31e403fc8570043 0x400d877b106a 0x1143e880248037) (w 0x8c42878567062e 0x1b5424e86530e12 0xf8c02480d50dea 0x35c07a8ba900c2)) (q (w 0x18dc39586c5126a 0x234427687850e66 0x1b7c47f84e10e62 0x1ca447d8a390212) (w 0x9600880d10ba6 0x1841f180490251 0x4240128933062e 0x1e1427680fb1472)))) (q (q (q (w 0x1ca449a88d111f6 0x3d42e9872b0e62 0x138400080d7014a 0x6e00d802581a2) (w 0x20644cf8229004d 0x21403880750042 0x23ec2b889651616 0x1ca449a890b11a2)) (q (w 0x103c2e9872b0e62 0x9400989d50002 0x1dec03f40278036 0x27540008013004e) (w 0x248a000c01b004a 0xac40e34013881a 0x4417870b068a 0x24d4485807712ca))) (q (q (w 0x138439888d10e56 0xc2e9872911f6 0xb542df80b08037 0x6ba012c8630542) (w 0xa9c0e3402785aa 0x1d40128035068a 0x18dc000801b00e2 0x242c03b89650e66)) (w 0x2344042872b126a 0x1ca447d84e10e62 0xdc0030ba6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1035946124278439992),(1,180),(2,128658296471663),(3,15704457325),(4,968376736571383967),(5,15034138745),(6,13825851550),(7,132506252288198),(8,53),(9,123709353795674),(10,71939794188740099810328746),(11,70125999540872143038898357),(12,1085494518823420025),(13,69521093778554836103258168),(14,1769983380348436484),(15,107606204343848211021496365),(16,37783396357863056567894020),(17,15704997979),(18,63477127699679020753878398468989845550),(19,1697925782955294749),(20,4612231016110814240824),(21,123159598145717),(22,1787965339641208836),(23,127558852731081),(24,123709488029877),(25,1039988414573691540150365388804),(26,210012559859743),(27,14020534418892412256347),(28,1745077),(30,14943574136288721600516),(31,37783396483979788851535876),(32,33854018603831621241389086),(35,116556555034721),(37,213880648065115),(38,16107659373),(39,109959485268065),(40,960756323050486436711566114820),(41,11806353090426788315165),(42,15704498285),(43,4612181473766335537237),(44,13691617436),(45,1085494518823329913),(46,558512881831460920),(47,127558852468917),(48,1925210),(49,1040441477367267413),(50,1720492717882966107),(51,222656339492894),(52,959335448227307576),(53,25636331551),(54,25636380703),(55,959376684813295778),(56,37783396438943792779165700),(57,1896138602653859961),(58,8458710699116233602767857134174212),(59,1711563579859943469),(60,195720251023433),(61,107598382784732876981567516),(62,4612231015561863561220),(64,15101239477),(65,127008694264015),(66,210030746722351),(73,8458532416406176789513740864602158),(74,533621908266118859498283306634959928090674),(75,8486340043500696617042),(76,131956899127479),(77,15503704247),(78,116560447045695),(79,1008922876978339897),(81,6044430441341785766748164249305132),(82,12483264570),(83,130307833036972),(84,1878054926387961875),(86,106664775925909),(87,72846082630501457846509689),(92,123709353795741),(93,1711436585461620827),(95,8053801018),(99,13422788680),(100,15033401440),(101,4694826831700014356546041214558493111505608708),(102,118210252169397),(104,15436054630),(105,16107143280),(107,14228095060),(108,123159530889337),(109,1015928),(110,12214829110),(111,117661971996755),(114,1080990918389997680),(115,15034138805),(117,215511863255070),(120,15704490090),(121,131405465510039),(122,1015813),(124,123158792691833),(125,12483264575),(126,109959216554069),(127,109959485268053),(128,12483231802),(129,102266796212287),(130,14363033605),(131,16108011640),(132,128658296504431),(133,15704490083),(135,14363033724),(136,123159664623711),(138,131956832108628),(142,131956831862838),(143,131956832125014),(145,102266795696182),(146,1085496718316544215),(149,131956832010312),(150,117110472114357),(151,12214829119),(152,15034138836),(153,121508719968421),(155,1035944475950522470),(168,8892371088304913178782),(173,71032915189935411398230174),(174,15436021862),(179,1315079681447600162),(187,6912663599),(196,14228062292),(199,14362280022),(200,123709488029855),(203,4612172461069321281586),(207,13422755912),(211,119989835609852520901795844),(215,1697925783156621341),(221,16107110512),(222,107605835413450544845873187),(223,1058459173606678686),(232,12214796342),(236,1085494517682479240),(237,436900295172644920),(240,1008916279908573241),(242,4612172457220762148926),(243,15704457322),(250,983045),(258,131953878499391),(260,117110270763172),(261,118209782390959),(265,15033368672),(278,15503909065),(301,777511577262194832877031866391),(304,102266796179507),(331,1531994),(340,1040455222471098551),(347,15533122346360974778418),(348,1630365194897940554),(349,210012828524606),(352,11437526295343385591830),(358,208915598581789),(367,1752110268949184542),(373,1085491218744795317),(376,8781713157805254959274),(377,15503646870),(384,116561655300165),(392,1747438439814627332),(404,563010433809350718),(408,1603340848153141321),(413,15704457315),(417,1783467236833591300),(418,8458710699116233602738718129750020),(422,963883583378350277),(430,15237848374478392541266),(433,117110606323893),(438,72241878047169870420320392),(448,220457316237342),(449,14429905062),(459,14429905071),(463,15101255863),(466,14295670877),(469,15503909047),(482,128657089167466),(493,14227791877),(494,117661972742198),(498,1950092727270375456),(503,2804139310576214229020),(513,3136257265096450080786),(516,68725987041339),(517,123708548489373),(522,217708537167902),(546,109959216635989),(552,4612127421224354021426),(568,237712598388891330329757057028),(573,210019204644974),(585,13909408043658937589764),(590,215509513912350),(638,1860104847563882551),(644,123710025162926),(660,1711499812279394396),(676,23576857671343687828996100),(693,132507057873052),(696,3383607),(721,132507192058014),(722,131407411994782),(764,93694961005834405559975955),(784,161634853437479),(785,1787979085415464964),(787,213861655527428),(794,1603343596932210761),(795,3547457),(806,231453774987314),(820,3219749),(821,3252517),(825,3252519),(828,3219755),(844,3383611),(845,3416379),(848,132506923622583),(854,131957099790447),(862,208922913775708),(870,237712598388891330330898038788),(882,8892402629997261095087),(884,37782916774058282308821047),(890,227054654545955),(899,3481963),(901,25636298783),(907,3481969),(913,209464213651524),(914,1715924790449496119),(923,13135396890949712240684),(939,8301908620568121475208),(943,25502392365),(970,118209782390950),(974,210013029621815),(976,563016480049291320),(978,195720318378052),(980,210019204644958),(986,963880283903303738),(988,25636356155),(993,1035950524204638402),(999,113262516822174),(1110,544989436484976690),(1118,127008492937417),(1121,210014103363639),(1123,23891640325),(1128,3481959),(1139,1603335349118509092),(1144,127008023060630),(1149,3383679),(1151,544997684231520312),(1157,3416445),(1164,25636233278),(1169,14765695157),(1170,25703686200),(1173,3449209),(1178,3416421),(1202,23892639749),(1204,208915598811195),(1207,25636356151),(1208,210013231177783),(1214,27918278712),(1223,121510263562434),(1227,1080981572541161584),(1232,130857387614409),(1256,14899929271),(1258,12483739711),(1263,58830784872510),(1276,563010433742258268),(1288,25569468472),(1290,563016481123303480),(1297,8560329682882372329608),(1301,3449189),(1305,68726859595835),(1308,25636487227),(1311,1396148323836420134),(1312,1053944575775555645),(1313,122608365813934),(1317,1414163272303042586),(1323,210013902397534),(1330,563009333358198839),(1334,123159531028601),(1336,117661972889721),(1347,767595366769121160316886384678),(1368,118210252177591),(1382,1720437187243630647),(1396,1071983719337238694),(1411,14429904991),(1413,208915598368813),(1416,1396148323836420118),(1417,777511577262185825678112555031),(1441,210014304690223),(1463,132506655056073),(1467,563016481123033144),(1471,1711436585126027349),(1476,911217564834510596294926811183),(1481,14094708618988599263263),(1497,208915598770235),(1499,210014304657455),(1508,68010010358603125854814358),(1510,123709353722004),(1511,127005875413142),(1512,127006345191605),(1553,13893099706),(1576,8892375579808771711112),(1582,963886880973070394),(1590,25233924151),(1596,126456320278591),(1618,954873084380127286),(1621,1720507014755827806),(1627,1080980472224227440)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2473926 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x9401a80270689 0x6c62e807100ea 0x18dc4b28077010a 0x24d448588d111f6) (w 0x1cac39887290e66 0x6e00084e10ba6 0x2ecc15d856308e1 0x76c48588fb1616)) (q (w 0x843958729004e 0x8615085d30f42 0x1dec41a8c7910ca 0x42200dc0010036) (w 0x23ec51c806500c2 0x6c05285d30e52 0xcc441540018002 0x78c5e6401b905a))) (q (q (w 0xc05b820906c6 0x3240158046804b 0xd621980d6804f 0x14a2022c9230005) (w 0x16c0004047874a 0x16e04080028093 0x362d186e50019 0x1d5a009c0130005)) (q (w 0x7641a0800d015a 0x9fc01d800f1446 0x3600183d90a2e 0x15aa038c0490002) (w 0xc03880490816 0xdbc1cc80a680eb 0xf6413f803b18a2 0x1c403a80778006)))) (q (q (q (w 0x12602480010a2e 0x216a038cb7718b9 0x11a03ac82d0926 0x1242e9872b1216) (w 0x147c02f40478006 0x814010405f8006 0x12441c804910d2 0x12404c80008043)) (q (w 0x2a1c4b4881480ff 0x5c448585710582 0x174c574872b0e52 0x23c405e813b0b4a) (w 0x1fc4ea8049117a 0x11c03880858002 0x21c2ac8020810f 0x860238085020a))) (q (q (w 0x22f424b89251955 0x8403f80490002 0x1fc023807080ff 0x52010c02100aa) (w 0xd2403781bf05e2 0x2e40c8856b02a2 0x56001859d0106 0xbda023c6a10001)) (q (w 0x7cc05e82590246 0x125c020841b03fa 0x11ec3d4891900d6 0x1ccc47d85710c6e) (w 0x11c4ea85d30e52 0x16b4030852b09f6 0x1a43da40418002 0x10453880210082))))) (q (q (q (q (w 0x1dac03a40418042 0x14a4229845f008a 0x174c395890b00c2 0xe9435e40418082) (w 0x11650880030082 0x17d452082a10035 0x25f402a89351216 0x6e02280410042)) (q (w 0x1e4188854905bd 0x184078810b003e 0x32424c806d00a6 0x7e48c87b901ea) (w 0x13f406e80150045 0x400f801300ca 0x18dc395893501f6 0x174c39488fb0e66))) (q (q (w 0x6c0528049018e 0x6c02480c7006a 0x402e80d28003 0x2c1c3dc40158036) (w 0x1ca447d801500ca 0x5600d80a50ba6 0x6e40e480431625 0x7e114825b02ae)) (q (w 0x110c31181570529 0x19d433f801f0126 0xe0403384150cc6 0x28fc5888b931232) (w 0x40c1148acd0f3a 0x15c45a1801501ba 0x1cac394869b11f6 0x34c05280f50ba6)))) (q (q (q (w 0xa000c01b0002 0x290c4e840158072 0x2c001820b019a 0x6e00180810017) (w 0x7e00180310015 0x7c00d80af0015 0xc4538400b8006 0x401581e08037)) (q (w 0x27c000401f8006 0x8e13780dc8043 0x5a00fc01f0041 0x5e001800f0a4a) (w 0x5c010c26f1949 0x400f805b006b 0xe60738002803f 0x4020c26f07b9))) (q (q (w 0x2c00f803900b6 0x4134812c8017 0x15ac03b401f8006 0xc28c840b001a) (w 0xe6219812a801b 0x452021c0ff01ad 0x5406c4045884e 0xc4213811e808f)) (q (w 0x540058115008e 0x4cc20240318006 0x126001820906c6 0x3cc289834d14e2) (w 0x61c5e88bcf1846 0x2c01883ab0132 0x9bc08e40318006 0x2e00080310016)))))) (q (q (q (q (q (w 0x4018822d0041 0xc4020801f0016 0x102000c01f0002 0xa5c000400b806a) (w 0x8b44b88850803f 0x1f4394885711f6 0x215440c826f18da 0xc6001802b0ed6)) (q (w 0x27c3bb807d10f5 0xc42d684310032 0xc07c802b0b5a 0x6400a8a6c8033) (w 0x34419789de8033 0xbac006800f025e 0x8441f2402b8006 0xb5c2e087330282))) (q (q (w 0xf741b685d309ae 0x20400b80410f86 0x3c186800d05d6 0x1641ec836f0732) (w 0x9fc01d8c510816 0xc344c780030a4a 0xf6401d836f001e 0x6400180810a4a)) (q (w 0xc040801a801f 0x4dc4b2807c8037 0xc62e9872b126a 0x231c232804b00a1) (w 0x49402a86bd078a 0x242c47d875f0062 0x174c3958729126a 0x2042d68a710016)))) (q (q (q (w 0x6400780030036 0xc013800b803e 0x3e00580c9009e 0x2c01585e901e1) (w 0x35c07f8001001e 0xc005800f0102 0x33c0048bc88017 0xc13a87951562)) (q (w 0xdc039873e801f 0x6e13f80028033 0x59a013c2750005 0x441f7402b8022) (w 0xe17580028063 0x2008c01100f5 0x6401ac00b009a 0x6600a801f008e))) (q (q (w 0x9bc50a403780b6 0xd2c01c81148077 0x243e78509083e 0xe0c55880cf072e) (w 0x2c0008027001e 0xea000c0370032 0x45408e800988be 0xdc00080350016)) (q (w 0x9bc01f4039803e 0x422f876b1032 0x2c01c822d196e 0x285200fc01f006e) (w 0xdc116801f0042 0x601a80390002 0x7e000800b132d 0x62010c045023d))))) (q (q (q (q (w 0x2c0104025804a 0x8600c805b0002 0x401ac2a914e1 0x8400d80190026) (w 0x6400980e48037 0x156401cc00b0042 0xb618b802c8077 0xe24334802b09f1)) (q (w 0x182438586cd01d6 0x15c40de85f50ebe 0x1ca449a890b11f6 0x9bc6368a150e56) (w 0x1dac4288819013a 0x6400980010986 0x4e01c803b0036 0x441a1802d0129))) (q (q (w 0x17d43af86090ce2 0x242c47d85710066 0x1ca4495846d126a 0x31b450a81af0e56) (w 0x1dbc40d826f05ae 0x109c01084fb0002 0x6c01d80390026 0x6402d801e8023)) (q (w 0xd400c40138ab2 0x9401380210002 0x206c00488508033 0x6400980110002) (w 0x189c31085f88013 0x9bc39b88ad1712 0x15c43988717126a 0x242c2fa82af0e52)))) (q (q (q (w 0x406f8c6d0e56 0xd0c339866b0622 0x1cac48585f5055e 0xf6c00f802918da) (w 0x20641378a1508ca 0xdc00484270032 0x362000c0110026 0x54000810f073e)) (q (w 0x268400a80428013 0x23fc06886090afa 0x34c39488fb025e 0x400480230ba6) (w 0x16c087400b8016 0x3744b7800b0222 0x8c2e9872911f6 0x182a000c0010012))) (q (q (w 0x36a004c4a705ca 0x40fa400b8002 0x79c00289f88023 0x182009c0010016) (w 0x2c08082130812 0x1451940198002 0x6e000800b000e 0x6600081010032)) (q (w 0x1144030401f80b6 0x574270839f04c2 0x64080801b0542 0x4005801f0312) (w 0x400180fc8037 0x740fc849c8007 0x2ecc166828d08f6 0x12ac254869d0e96))))))) (q (q (q (q (q (w 0xd7404b82b70e72 0x63c1f0800304c2 0xa840ae84e10036 0x62400c810105aa) (w 0x40058011003e 0x2c3918bb28007 0x6e14b80028033 0x116424c85e90025)) (q (w 0x400182130036 0x100c27b40138016 0x2a411582cd0062 0x158c515864d1216) (w 0x29943a587490aca 0xe7c0e884e112de 0x40c4845f07c6 0xac473401f8016))) (q (q (w 0x1cfc2288a2b0456 0x159400e82cd0562 0x2dfa00ec0110016 0x1274335801d0e46) (w 0x67c1808177082a 0x4005818909c2 0x7c25384a5002e 0x16c1cf81d1052e)) (q (w 0x4009800302ba 0xf433f80a28027 0x295c3a4890b0ebe 0x17a40f38007000a) (w 0xc143815d09c2 0x4c0c7801b0946 0xe000800b0022 0x145c00a802f0261)))) (q (q (q (w 0x62410984450006 0x2fa002c001002a 0x184003833b0032 0x540018b6f0602) (w 0x3400140138002 0x4c0c780fd000a 0x4e00080150312 0xc0028125000d)) (q (w 0x49400140078002 0x1e940f34017800a 0x17cc39f8a2b002e 0x117c5b78301000e) (w 0x5400181890026 0x67a003c00b0002 0x1c0c78425001a 0x5400180050312))) (q (q (w 0x40dd40038002 0xc08340058006 0x156400540078002 0xd34024400d800a) (w 0x4e40ad8c230756 0xbcc04d8187004e 0x2ea009c00700be 0x5e002800b0e4a)) (q (w 0x74400b805b0425 0x408080610026 0x62402f80628027 0x6e200cc001000e) (w 0x19e45258295054a 0x2448c80eb0196 0x2edc461879d0dea 0x98416e80170dd2))))) (q (q (q (w 0x23ec34c801903a2 0x117c5bf873f0e72 0x404009818907c6 0x2c030800d0a56) (w 0x17a400080050022 0x2400081e68013 0x4043568a328027 0x2c00080030012)) (q (w 0x6614b8017801a 0x67c24c800f0425 0x28ac47d86350c1a 0x79439f8739031e) (w 0xb3c00a818916fe 0x5c35680190136 0x1c00280130002 0xc004800d0016))) (q (w 0xae40d38196800f 0x2dfc3a087070676 0xca417184a7082a 0x15c25281d108be) (w 0x1c35680150312 0x2c00980110032 0x240008005001a 0x6)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h50 h52 h58 h59 h61 h63 h64 h76 h84 h96 h114 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u20 := (R u84 Z951 84)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473926 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4051,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1139 71),(R Z2142 u58 58),Z3200⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4144,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u84 Z1416 84),Z2366,Z3545⟩,⟨(R u6 Z644 6),Z1640,(R (R Z2616 u52 52) u59 59),Z3801⟩,⟨(R u84 Z928 84),(R u6 Z1912 6),(R u63 Z2808 63),Z3930⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4071,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u57 Z1220 57),(R (R Z2222 u105 105) u123 123),Z3318⟩,⟨(R (R Z417 u89 89) u105 105),(R u32 Z1485 32),(R u63 Z2392 63),Z3613⟩,⟨(R u7 Z697 7),Z1721,Z2690,Z3839⟩,⟨(R u84 Z995 84),(R u7 Z1967 7),Z2838,Z3952⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4103,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1293 u58 58),Z2287,Z3376⟩,⟨Z493,Z1525,(R Z2434 u127 127),Z3689⟩,⟨Z739,Z1775,(R Z2726 u61 61),Z3877⟩,⟨(R Z1053 u69 69),Z2014,Z2908,Z3973⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4123,(R u7 Z292 7),(R u7 Z292 7)⟩,(R (R Z1371 u89 89) u123 123),Z2336,Z3445⟩,⟨(R (R u76 Z576 76) u108 108),(R u63 Z1550 63),(R u57 (R u50 Z2490 50) 57),Z3756⟩,⟨Z845,Z1831,Z2768,Z3910⟩,⟨(R u70 Z1097 70),(R u57 Z2067 57),(R u125 (R u121 Z3136 121) 125),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4055,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1150 71),(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4155,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1430,Z2371,Z3564⟩,⟨(R u70 Z661 70),(R u1 Z1653 1),Z2639,Z3810⟩,⟨Z935,(R u6 Z1923 6),Z2813,Z3934⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4075,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u57 Z1229 57),(R u44 Z2228 44),Z3325⟩,⟨(R Z442 u12 12),(R u32 Z1492 32),(R u63 Z2399 63),Z3619⟩,⟨(R u7 Z704 7),(R Z1743 u114 114),(R Z2694 u114 114),Z3858⟩,⟨(R u84 Z1001 84),(R u7 Z1976 7),(R Z2856 u127 127),Z3958⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4108,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1318 u89 89) u122 122),(R Z2299 u61 61),Z3384⟩,⟨(R u76 Z504 76),(R Z1530 u96 96),Z2439,Z3713⟩,⟨Z769,Z1786,Z2755,Z3882⟩,⟨(R u6 Z1065 6),Z2028,(R u57 Z2926 57),Z3983⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4128,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1375,Z2343,Z3489⟩,⟨Z580,Z1572,(R u57 Z2499 57),Z3763⟩,⟨(R u84 Z872 84),(R Z1847 u108 108),Z2781,Z3916⟩,⟨Z1105,(R u57 Z2076 57),(R u125 (R u121 Z3149 121) 125),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4060,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1163,(R u44 Z2175 44),Z3301⟩,⟨⟨(R u1 Z376 1),Z4160,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1452 u61 61),Z2379,Z3575⟩,⟨(R u70 Z674 70),(R u65 Z1679 65),(R Z2645 u123 123),Z3826⟩,⟨Z950,(R u70 Z1944 70),Z2819,Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4081,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1235 57),(R u44 Z2235 44),Z3333⟩,⟨Z457,(R u32 Z1497 32),Z2410,Z3641⟩,⟨(R u71 Z720 71),Z1749,Z2707,Z3862⟩,⟨Z1013,(R u71 Z1993 71),(R (R Z2881 u52 52) u64 64),Z3962⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4113,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1322,(R Z2324 u105 105),Z3390⟩,⟨Z516,(R u32 Z1535 32),Z2463,Z3725⟩,⟨(R u1 Z795 1),Z1798,(R u50 Z2759 50),Z3896⟩,⟨(R u6 Z1073 6),Z2043,Z3052,Z3987⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4134,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u32 Z1388 32),Z2351,Z3500⟩,⟨(R Z602 u5 5),(R u32 Z1589 32),(R u50 Z2548 50),Z3780⟩,⟨Z898,Z1852,Z2788,Z3920⟩,⟨(R u7 Z1118 7),Z2117,Z3178,Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4066,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1193,(R (R (R Z2217 u105 105) u108 108) u123 123),(R (R Z3312 u96 96) u127 127)⟩,⟨(R u1 Z386 1),Z1481,(R u63 Z2385 63),Z3589⟩,⟨Z686,(R u50 Z1705 50),(R u84 Z2680 84),Z3830⟩,⟨(R u84 Z984 84),(R u70 Z1950 70),(R u63 Z2824 63),Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4086,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1277,Z2276,Z3341⟩,⟨Z466,Z1513,Z2419,Z3661⟩,⟨(R u71 Z729 71),Z1763,Z2719,Z3873⟩,⟨(R Z1027 u5 5),(R u71 Z2003 71),Z2897,Z3968⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4118,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1347 u59 59),Z2332,Z3417⟩,⟨(R u76 Z556 76),(R u63 (R u32 Z1543 32) 63),(R Z2484 u108 108),Z3739⟩,⟨(R u1 Z806 1),(R u44 Z1804 44),(R u50 Z2764 50),Z3901⟩,⟨(R u70 Z1086 70),Z2054,(R (R Z3100 u122 122) u123 123),Z3993⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4138,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u84 (R u76 Z1409 76) 84),Z2359,Z3519⟩,⟨(R u6 Z635 6),(R (R u32 Z1610 32) u64 64),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3787⟩,⟨(R Z919 u20 20),(R Z1874 u5 5),(R Z2801 u114 114),Z3924⟩,⟨(R u7 Z1126 7),Z2124,(R u125 Z3186 125),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4052,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1142 71),Z2161,(R Z3210 u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4145,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u76 Z1417 76),Z2367,Z3546⟩,⟨(R u6 Z648 6),(R u1 Z1644 1),(R (R Z2618 u52 52) u59 59),Z3803⟩,⟨(R u84 Z929 84),(R u6 Z1915 6),Z2809,Z3931⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4072,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u57 Z1223 57),(R u44 Z2224 44),Z3319⟩,⟨Z421,Z1488,(R u63 Z2394 63),Z3614⟩,⟨(R u7 Z700 7),Z1724,(R u84 Z2691 84),Z3840⟩,⟨(R u84 Z998 84),(R u7 Z1968 7),Z2839,Z3955⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4104,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1294 u58 58),Z2289,Z3378⟩,⟨(R Z496 u12 12),Z1526,Z2435,Z3696⟩,⟨(R u32 Z749 32),Z1777,(R Z2749 u113 113),Z3879⟩,⟨Z1057,Z2017,Z2909,Z3974⟩⟩,⟨⟨⟨(R u7 Z293 7),Z4124,(R u7 Z293 7),(R u7 Z293 7)⟩,(R (R Z1372 u89 89) u123 123),Z2337,Z3446⟩,⟨(R (R u76 Z577 76) u108 108),(R u63 Z1552 63),(R u57 (R u50 Z2493 50) 57),Z3757⟩,⟨(R u50 Z854 50),Z1832,(R u50 Z2770 50),Z3911⟩,⟨(R u70 Z1100 70),(R u57 Z2070 57),(R u125 (R u121 Z3137 121) 125),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4057,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1153 71),(R (R Z2168 u105 105) u122 122),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4156,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1436,Z2372,Z3566⟩,⟨(R u70 Z664 70),(R u1 Z1655 1),(R (R Z2641 u113 113) u123 123),Z3823⟩,⟨Z937,(R u6 Z1925 6),(R u63 Z2814 63),Z3935⟩⟩,⟨⟨⟨Z88,Z4078,Z88,Z88⟩,(R u57 Z1231 57),(R u44 Z2229 44),Z3327⟩,⟨(R Z443 u12 12),(R u32 Z1493 32),(R u63 Z2401 63),Z3620⟩,⟨(R u7 Z706 7),(R Z1744 u114 114),Z2700,Z3859⟩,⟨(R u84 Z1002 84),(R u7 Z1977 7),(R Z2858 u127 127),Z3959⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4109,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z1319 u89 89) u122 122),(R Z2300 u61 61),Z3385⟩,⟨(R u76 Z506 76),(R Z1531 u96 96),(R u44 Z2442 44),Z3716⟩,⟨(R u76 Z772 76),Z1789,Z2756,Z3883⟩,⟨(R u6 Z1067 6),Z2033,(R u57 Z2927 57),Z3984⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4129,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u32 Z1376 32),Z2345,Z3491⟩,⟨Z590,(R (R Z1582 u96 96) u127 127),(R u57 Z2502 57),Z3775⟩,⟨(R u84 Z873 84),(R Z1849 u108 108),Z2782,Z3917⟩,⟨Z1110,(R u57 Z2080 57),(R u125 (R u121 Z3150 121) 125),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4061,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1172 32),(R u44 Z2177 44),Z3302⟩,⟨⟨(R u1 Z377 1),Z4162,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1453 u61 61),Z2380,Z3577⟩,⟨(R u70 Z676 70),Z1693,(R (R Z2646 u113 113) u123 123),Z3827⟩,⟨(R u84 Z981 84),(R u70 Z1946 70),(R u63 Z2820 63),Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4082,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1269,(R u44 Z2237 44),Z3335⟩,⟨(R u76 Z459 76),Z1499,Z2412,Z3644⟩,⟨(R u71 Z721 71),Z1752,Z2710,Z3864⟩,⟨Z1019,(R u71 Z1994 71),(R (R Z2884 u52 52) u64 64),Z3963⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4114,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1344 u59 59),Z2329,Z3412⟩,⟨Z519,(R u32 Z1537 32),Z2464,Z3733⟩,⟨(R u1 Z798 1),Z1799,(R u50 Z2760 50),Z3897⟩,⟨(R u6 Z1074 6),Z2045,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3988⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4135,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u84 Z1403 84),Z2356,Z3501⟩,⟨Z618,(R u32 Z1595 32),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3782⟩,⟨Z911,Z1860,Z2793,Z3921⟩,⟨(R u7 Z1120 7),(R u44 Z2118 44),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4008⟩⟩⟩,⟨⟨⟨⟨Z35,Z4067,Z35,Z35⟩,(R u84 Z1196 84),(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R Z3313 u96 96) u127 127)⟩,⟨(R u65 Z396 65),(R u32 Z1482 32),Z2386,Z3591⟩,⟨(R u7 Z688 7),(R u50 Z1707 50),Z2681,Z3833⟩,⟨(R u84 Z986 84),Z1958,Z2829,Z3949⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z4087,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,Z1286,Z2281,Z3372⟩,⟨Z472,Z1514,Z2421,Z3663⟩,⟨(R u71 Z730 71),Z1768,(R Z2721 u61 61),Z3874⟩,⟨Z1031,(R u71 Z2004 71),Z2902,Z3969⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4119,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1348 u59 59),Z2333,Z3424⟩,⟨(R u76 Z565 76),(R u63 (R u32 Z1544 32) 63),Z2485,Z3741⟩,⟨(R u1 Z811 1),(R u44 Z1810 44),(R u50 Z2765 50),Z3902⟩,⟨(R u70 Z1089 70),Z2059,(R (R (R Z3101 u108 108) u122 122) u123 123),Z3994⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4141,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u84 Z1410 84),Z2360,Z3521⟩,⟨(R u6 Z638 6),(R (R u32 Z1611 32) u64 64),Z2594,Z3789⟩,⟨(R Z921 u20 20),(R Z1875 u5 5),(R Z2804 u114 114),Z3927⟩,⟨(R u7 Z1127 7),Z2126,(R u125 Z3187 125),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4053,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1144 71),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u63 Z3231 63)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4153,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u84 (R u76 Z1421 76) 84),Z2368,Z3550⟩,⟨(R u6 Z651 6),(R u1 Z1647 1),(R Z2620 u59 59),Z3805⟩,⟨(R u84 Z931 84),(R u6 Z1918 6),(R u63 Z2811 63),Z3932⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4073,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u57 Z1225 57),(R u44 Z2225 44),Z3320⟩,⟨Z431,Z1490,(R u63 Z2396 63),Z3615⟩,⟨(R u7 Z701 7),Z1730,(R u84 Z2692 84),Z3841⟩,⟨(R u84 Z999 84),(R u7 Z1971 7),Z2844,Z3956⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4105,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1295 u58 58),Z2294,Z3380⟩,⟨(R u76 Z501 76),(R Z1528 u96 96),(R u44 Z2436 44),Z3708⟩,⟨(R u32 Z755 32),Z1778,Z2753,Z3880⟩,⟨(R u6 Z1060 6),Z2023,Z2910,Z3975⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4126,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1373 u123 123),Z2339,Z3469⟩,⟨(R (R u76 Z578 76) u108 108),(R u63 Z1553 63),(R u57 (R u50 Z2496 50) 57),Z3758⟩,⟨(R u50 Z863 50),Z1837,(R u50 Z2771 50),Z3912⟩,⟨(R u70 Z1102 70),(R u57 Z2072 57),(R u125 (R u121 Z3138 121) 125),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4058,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1155 71),(R (R Z2169 u108 108) u122 122),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u1 Z370 1),Z4158,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1450 u61 61),Z2374,Z3572⟩,⟨(R u70 Z670 70),(R u65 Z1670 65),(R (R Z2642 u113 113) u123 123),Z3824⟩,⟨Z939,(R u70 Z1938 70),(R u63 Z2815 63),Z3936⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4079,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1232 57),(R u44 Z2231 44),Z3328⟩,⟨(R u76 Z450 76),(R u32 Z1494 32),Z2404,Z3632⟩,⟨(R u71 Z714 71),(R Z1745 u114 114),Z2703,Z3860⟩,⟨(R u84 Z1003 84),(R u7 Z1978 7),Z2859,Z3960⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4110,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R Z1320 u89 89) u122 122),(R Z2302 u61 61),Z3386⟩,⟨(R u76 Z507 76),(R Z1533 u96 96),(R u44 Z2448 44),Z3719⟩,⟨(R u76 Z778 76),Z1794,Z2757,Z3884⟩,⟨(R u6 Z1069 6),Z2038,(R u57 Z2928 57),Z3985⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4130,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1379,Z2346,Z3495⟩,⟨Z596,(R (R Z1583 u96 96) u127 127),(R u57 Z2505 57),Z3776⟩,⟨(R u84 Z882 84),(R Z1850 u108 108),Z2783,Z3918⟩,⟨(R u7 Z1113 7),(R u57 Z2081 57),(R (R u125 Z3155 125) u127 127),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4063,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1178 32),(R Z2196 u59 59),Z3304⟩,⟨⟨(R u1 Z379 1),Z4163,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1454 u61 61),Z2381,Z3578⟩,⟨(R u70 Z677 70),(R u50 Z1699 50),Z2678,Z3828⟩,⟨(R u84 Z982 84),(R u70 Z1947 70),(R u63 Z2821 63),Z3942⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4084,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1274,(R u44 Z2240 44),Z3337⟩,⟨(R u76 Z460 76),Z1500,Z2413,Z3645⟩,⟨(R u71 Z723 71),Z1754,Z2713,Z3866⟩,⟨Z1022,(R u71 Z1997 71),(R (R Z2885 u52 52) u64 64),Z3964⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4115,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1345 u59 59),Z2330,Z3413⟩,⟨Z526,(R u63 (R u32 Z1538 32) 63),(R Z2482 u108 108),Z3735⟩,⟨(R u1 Z800 1),Z1800,Z2761,Z3899⟩,⟨(R u6 Z1076 6),Z2048,Z3096,Z3991⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4136,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u76 Z1404 76),Z2357,Z3505⟩,⟨Z622,(R u32 Z1601 32),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3784⟩,⟨Z913,Z1866,Z2794,Z3922⟩,⟨(R u7 Z1122 7),(R u44 Z2119 44),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4068,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u84 Z1202 84),(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R Z3314 u96 96) u127 127)⟩,⟨(R u65 Z399 65),(R u32 Z1483 32),(R u63 Z2388 63),Z3593⟩,⟨(R u7 Z694 7),(R u50 Z1710 50),(R u84 Z2682 84),Z3835⟩,⟨(R u84 Z987 84),(R u7 Z1962 7),Z2833,Z3950⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4088,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1291 u58 58),Z2283,Z3373⟩,⟨Z474,Z1516,(R Z2432 u127 127),Z3668⟩,⟨(R u71 Z732 71),Z1773,(R Z2722 u61 61),Z3875⟩,⟨Z1037,Z2005,Z2906,Z3971⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4120,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1353,Z2334,Z3425⟩,⟨(R u76 Z574 76),(R u63 Z1547 63),(R Z2486 u108 108),Z3746⟩,⟨(R u65 Z824 65),Z1826,(R u50 Z2766 50),Z3907⟩,⟨(R u70 Z1091 70),Z2060,(R (R (R Z3102 u108 108) u122 122) u123 123),Z3995⟩⟩,⟨⟨⟨Z315,Z4142,Z315,Z315⟩,(R u76 Z1411 76),Z2361,Z3522⟩,⟨(R u6 Z641 6),(R (R u32 Z1612 32) u64 64),Z2607,Z3791⟩,⟨(R u84 Z925 84),(R Z1900 u69 69),Z2806,Z3928⟩,⟨(R u7 Z1129 7),(R u44 Z2128 44),(R u125 Z3192 125),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4054,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1146 71),(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4154,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1428,Z2369,Z3563⟩,⟨(R u6 Z653 6),(R u1 Z1649 1),Z2627,Z3806⟩,⟨(R u84 Z933 84),(R u6 Z1920 6),Z2812,Z3933⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4074,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u57 Z1226 57),(R u44 Z2226 44),Z3321⟩,⟨Z440,Z1491,(R u63 Z2398 63),Z3616⟩,⟨(R u7 Z703 7),(R Z1742 u114 114),(R u84 Z2693 84),Z3854⟩,⟨(R u84 Z1000 84),(R u7 Z1973 7),Z2845,Z3957⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4107,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R Z1317 u89 89) u122 122),(R Z2297 u61 61),Z3382⟩,⟨(R u76 Z503 76),(R Z1529 u96 96),Z2437,Z3710⟩,⟨(R Z761 u12 12),Z1780,(R u50 Z2754 50),Z3881⟩,⟨(R u6 Z1063 6),Z2025,Z2911,Z3976⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4127,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1374 u89 89) u123 123),Z2341,Z3488⟩,⟨(R (R u76 Z579 76) u108 108),Z1571,(R u57 (R u50 Z2497 50) 57),Z3759⟩,⟨(R Z866 u20 20),Z1841,Z2777,Z3915⟩,⟨(R u70 Z1103 70),(R u57 Z2074 57),(R u125 (R u121 Z3148 121) 125),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4059,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1156 71),Z2170,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R u1 Z373 1),Z4159,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1451 u61 61),Z2377,Z3574⟩,⟨(R u70 Z673 70),(R u65 Z1673 65),(R (R Z2644 u113 113) u123 123),Z3825⟩,⟨Z942,(R u70 Z1940 70),(R u63 Z2817 63),Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4080,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1234 57),(R u44 Z2234 44),Z3331⟩,⟨(R u76 Z451 76),(R u32 Z1496 32),Z2409,Z3633⟩,⟨(R u71 Z717 71),Z1746,Z2704,Z3861⟩,⟨Z1004,(R u71 Z1991 71),(R (R Z2880 u52 52) u64 64),Z3961⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4111,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1321 u122 122),(R u125 Z2305 125),Z3388⟩,⟨(R u76 Z510 76),Z1534,(R Z2459 u64 64),Z3722⟩,⟨(R Z789 u96 96),Z1795,(R u50 Z2758 50),Z3886⟩,⟨(R u6 Z1071 6),Z2042,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3986⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4132,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u32 Z1382 32),Z2348,Z3496⟩,⟨Z599,(R (R Z1584 u96 96) u127 127),(R u57 Z2506 57),Z3778⟩,⟨(R Z896 u114 114),(R Z1851 u108 108),Z2787,Z3919⟩,⟨(R u7 Z1116 7),(R u57 Z2083 57),Z3158,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4065,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1186 u20 20),Z2214,Z3307⟩,⟨⟨(R u1 Z383 1),Z4165,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1475 u89 89),Z2382,Z3579⟩,⟨(R u70 Z679 70),(R u50 Z1701 50),Z2679,Z3829⟩,⟨(R u84 Z983 84),(R u70 Z1949 70),(R u63 Z2823 63),Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4085,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1275,(R u44 (R Z2248 u12 12) 44),Z3339⟩,⟨(R u76 Z463 76),Z1512,Z2415,Z3651⟩,⟨(R u71 Z726 71),Z1760,Z2716,Z3868⟩,⟨(R Z1025 u5 5),(R u71 Z2002 71),Z2896,Z3967⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4117,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1346 u59 59),Z2331,Z3415⟩,⟨(R u76 Z555 76),(R u63 (R u32 Z1541 32) 63),(R Z2483 u108 108),Z3737⟩,⟨(R u1 Z804 1),(R u44 Z1801 44),Z2762,Z3900⟩,⟨(R u6 Z1077 6),Z2051,(R (R (R Z3099 u108 108) u122 122) u123 123),Z3992⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4137,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1405,Z2358,Z3517⟩,⟨(R Z627 u69 69),(R (R u32 Z1609 32) u64 64),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3786⟩,⟨Z916,Z1869,(R Z2800 u114 114),Z3923⟩,⟨(R u7 Z1124 7),(R u44 Z2121 44),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4069,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1213 u96 96),(R (R Z2221 u108 108) u123 123),Z3317⟩,⟨(R u65 Z405 65),(R u32 Z1484 32),(R u63 Z2390 63),Z3596⟩,⟨(R u7 Z695 7),Z1715,(R u84 Z2683 84),Z3837⟩,⟨(R u84 Z993 84),(R u7 Z1965 7),Z2836,Z3951⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4102,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1292 u58 58),Z2285,Z3375⟩,⟨Z490,Z1517,(R Z2433 u127 127),Z3670⟩,⟨Z735,Z1774,(R Z2725 u61 61),Z3876⟩,⟨Z1043,Z2011,Z2907,Z3972⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4121,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1370 u89 89) u123 123),Z2335,Z3443⟩,⟨(R (R u76 Z575 76) u108 108),(R u63 Z1549 63),(R Z2487 u108 108),Z3754⟩,⟨(R (R Z840 u89 89) u113 113),Z1828,Z2767,Z3908⟩,⟨(R u70 Z1095 70),Z2061,(R (R Z3103 u108 108) u123 123),Z3996⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4143,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u84 (R u76 Z1415 76) 84),Z2362,Z3524⟩,⟨(R u6 Z642 6),(R (R u32 Z1613 32) u64 64),(R (R Z2615 u52 52) u59 59),Z3792⟩,⟨(R u84 Z926 84),(R Z1901 u69 69),Z2807,Z3929⟩,⟨(R u7 Z1130 7),(R u44 Z2130 44),(R u125 Z3194 125),Z4049⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
