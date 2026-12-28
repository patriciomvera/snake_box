import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2456132 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391851) (lf 155653) (lf 155653)) (lf 58827831894059) (lf 0x73835c18e0c3) (lf 0x77039c1c40a6)) (node (node (lf 1695889) (lf 2031749) (lf 1695889) (lf 1695889)) (lf 3557187603) (lf 16040845519) (lf 0x7f83bc1ce0af)) (node (node (lf 48932092846103) (lf 17046839422) (lf 48932092846103) (lf 48932092846103)) (lf 12416639145) (lf 53332287348809) (lf 3350935)) (node (node (lf 15100813469) (lf 0x7303200cc048) (lf 15100813469) (lf 15100813469)) (lf 12819292319) (lf 0x70837c1ae0cf) (lf 3359031))) (node (node (node (lf 0xc2051024810c084) (lf 3219847) (lf 0xc2051024810c084) (lf 0xc2051024810c084)) (lf 3020251173) (lf 0xd80648318188088) (lf 0x2d406e035818809402a)) (node (node (lf 1543675923) (lf 13422878792) (lf 1543675923) (lf 1543675923)) (lf 33538930286643) (lf 5704933395) (lf 2007267)) (node (node (lf 0x6d827c13a09b) (lf 0x5b02a006c028) (lf 0x6d827c13a09b) (lf 0x6d827c13a09b)) (lf 0x27403e01e00ec06401a) (lf 0xe006c83581a80c8) (lf 3211535)) (node (node (lf 29139809902627) (lf 0x7503580d4056) (lf 29139809902627) (lf 29139809902627)) (lf 12685090977) (lf 0x1fc0e006f835819c09e) (lf 3277119))) (node (node (node (lf 1368199) (lf 1105925) (lf 1368199) (lf 1368199)) (lf 3154468903) (lf 0xda06703301960c2) (lf 68726792478797)) (node (node (lf 46732801155093) (lf 16912539772) (lf 46732801155093) (lf 46732801155093)) (lf 0x1e80bc05c02d41640a4) (lf 1744981) (lf 16712106168)) (node (node (lf 12684861595) (lf 0x6b02d00ac034) (lf 12684861595) (lf 12684861595)) (lf 33539064504349) (lf 6510305357) (lf 3473689)) (node (node (lf 56628540137507) (lf 16644882534) (lf 56628540137507) (lf 56628540137507)) (lf 13356277955) (lf 0xe106f03601a00a0) (lf 3227987))) (node (node (node (lf 1417373) (lf 12483338298) (lf 1417373) (lf 1417373)) (lf 16040583343) (lf 6376005711) (lf 69826438291535)) (node (node (lf 47832447049751) (lf 14228267092) (lf 47832447049751) (lf 47832447049751)) (lf 0x5f82dc14e097) (lf 0x2ac05e02c015c0a4046) (lf 0xbf01fc0dc03e)) (node (node (lf 12819112095) (lf 16644489270) (lf 12819112095) (lf 12819112095)) (lf 16980091053) (lf 53332690034775) (lf 3309863)) (node (lf 0x1cc0ae054029c144086) (lf 0xd40660314184084) (lf 893027) (lf 3277149)))) (node (node (node (node (lf 286739) (lf 3211631) (lf 286739) (lf 286739)) (lf 0x5d82bc15a0ab) (lf 0x1cc0d6064031c184086) (lf 843849)) (node (node (lf 1433759) (lf 17046741118) (lf 1433759) (lf 1433759)) (lf 3959840787) (lf 0x68833c19a0c9) (lf 16040730801)) (node (node (lf 0x4600b0038010006402c014) (lf 12482723864) (lf 0x4600b0038010006402c014) (lf 0x4600b0038010006402c014)) (lf 16711622837) (lf 48933972287513) (lf 3514795)) (node (node (lf 2886000675) (lf 0x7f03200fc048) (lf 2886000675) (lf 2886000675)) (lf 0x5f82ec16e0af) (lf 0x7f83841be09f) (lf 3506487))) (node (node (node (lf 303109) (lf 3441021) (lf 303109) (lf 303109)) (lf 7315234853) (lf 58829174300739) (lf 0x7783ac1c60ab)) (node (node (lf 5570256915) (lf 14362402902) (lf 5570256915) (lf 5570256915)) (lf 29140480991253) (lf 6107586627) (lf 1859763)) (node (node (lf 0x5d827c136093) (lf 0x6b02a00ac028) (lf 0x5d827c136093) (lf 0x5d827c136093)) (lf 0x5e82ec15609b) (lf 0xf807003641a80c8) (lf 3326223)) (node (node (lf 3557138469) (lf 0x7003680c005a) (lf 3557138469) (lf 3557138469)) (lf 0x5f02f01700b0) (lf 6510338129) (lf 3178821))) (node (node (node (lf 0x420090028008002400c004) (lf 1187845) (lf 0x420090028008002400c004) (lf 0x420090028008002400c004)) (lf 7449468967) (lf 7315497035) (lf 16980484331)) (node (node (lf 0x6a82d412a093) (lf 1187864) (lf 0x6a82d412a093) (lf 0x6a82d412a093)) (lf 0x1e80bc05c02d4148094) (lf 5704818709) (lf 0x7c83d01b00b8)) (node (node (lf 0xbc0500274134094) (lf 0x7502d00d4034) (lf 0xbc0500274134094) (lf 0xbc0500274134094)) (lf 68723570810909) (lf 8389353549) (lf 3195163)) (node (node (lf 0x4980cc036017009c044006) (lf 0x7e03a80f806a) (lf 0x4980cc036017009c044006) (lf 0x4980cc036017009c044006)) (lf 15235342531) (lf 876643) (lf 3424597))) (node (node (node (lf 253969) (lf 14228168788) (lf 253969) (lf 253969)) (lf 11879702701) (lf 6375989319) (lf 17114718443)) (node (node (lf 0x5b827c12e093) (lf 14630920282) (lf 0x5b827c12e093) (lf 0x5b827c12e093)) (lf 0xbe05c02dc14c096) (lf 0x2ac05e02c015c08c016) (lf 17114710206)) (node (node (lf 14966579355) (lf 0x6a02e80a803a) (lf 14966579355) (lf 14966579355)) (lf 34638576148527) (lf 69825498701903) (lf 3195179)) (node (lf 0x4a00700300148098048008) (lf 56630687899719) (lf 7315677221) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (lf 0x7582ec15a0ab) (lf 4899528773) (lf 1925227)) (node (node (lf 139273) (lf 11275395112) (lf 139273) (lf 139273)) (lf 12148170899) (lf 14027432137) (lf 0x7703b01a00b0)) (node (node (lf 1269787) (lf 14630469656) (lf 1269787) (lf 1269787)) (lf 34638710399027) (lf 0x7c83641ae0d5) (lf 3227913)) (node (node (lf 11208532131) (lf 0x7303500cc054) (lf 11208532131) (lf 11208532131)) (lf 0x7f82fc17609f) (lf 0x7f837c1b60cf) (lf 3359035))) (node (node (node (lf 1351813) (lf 3359103) (lf 1351813) (lf 1351813)) (lf 15906218155) (lf 0x6d833c19a0cb) (lf 0xee07603ac1c40aa)) (node (node (lf 10403111059) (lf 15033491552) (lf 10403111059) (lf 10403111059)) (lf 0x26803c01c00d4064014) (lf 14698586323) (lf 16712114389)) (node (node (lf 0xba04f0270136092) (lf 0x7502a00d4028) (lf 0xba04f0270136092) (lf 0xba04f0270136092)) (lf 0x5d82cc15609b) (lf 6107586587) (lf 3277077)) (node (node (lf 99517413531813) (lf 0x7e03680f805a) (lf 99517413531813) (lf 99517413531813)) (lf 0x5e02e01600a0) (lf 0x70837c1b20d1) (lf 3424585))) (node (node (node (lf 368657) (lf 1089560) (lf 368657) (lf 368657)) (lf 11879702695) (lf 14027432139) (lf 0x7e83b41d60ad)) (node (node (lf 0xd405a027012a084) (lf 12080783412) (lf 0xd405a027012a084) (lf 0xd405a027012a084)) (lf 34638307680279) (lf 0xd806a8348188094) (lf 0x7e83d41da0bd)) (node (node (lf 2080595991) (lf 0x5d02d8074036) (lf 2080595991) (lf 2080595991)) (lf 12685107373) (lf 6510256157) (lf 3211553)) (node (node (lf 0x5b82bc1520a7) (lf 0x7f03f00fc07c) (lf 0x5b82bc1520a7) (lf 0x5b82bc1520a7)) (lf 5704851525) (lf 6913024067) (lf 3359063))) (node (node (node (lf 385031) (lf 14630821978) (lf 385031) (lf 385031)) (lf 11879686313) (lf 14027448519) (lf 16040911055)) (node (node (lf 0xb604f025c124086) (lf 15436226662) (lf 0xb604f025c124086) (lf 0xb604f025c124086)) (lf 31339772813337) (lf 0xde06c035c1a40c6) (lf 3187075)) (node (node (lf 0x1bc0be050027c134096) (lf 0x7302e80cc03a) (lf 0x1bc0be050027c134096) (lf 0x1bc0be050027c134096)) (lf 69823216672815) (lf 69825364451407) (lf 3457327)) (node (lf 0xb00548298148088) (lf 0x5180ac04e024011c084006) (lf 0x1640360188088024) (lf 3375461)))) (node (node (node (node (lf 1597575) (lf 3539315) (lf 1597575) (lf 1597575)) (lf 0x7582ec1560a3) (lf 0x68832418e089) (lf 61030076801067)) (node (node (lf 1319057) (lf 12214919222) (lf 1319057) (lf 1319057)) (lf 12550824099) (lf 1728595) (lf 811091)) (node (node (lf 0x23403a00f0070036012) (lf 2031640) (lf 0x23403a00f0070036012) (lf 0x23403a00f0070036012)) (lf 33539064422427) (lf 0x7083641aa0c9) (lf 3260685)) (node (node (lf 15235080355) (lf 0x7f03500fc054) (lf 15235080355) (lf 15235080355)) (lf 12819341473) (lf 0x1fc0e006f83681ac0ce) (lf 3522875))) (node (node (node (lf 319495) (lf 3473791) (lf 319495) (lf 319495)) (lf 15906218149) (lf 0x6d833c1960c3) (lf 1941613)) (node (node (lf 1220629) (lf 15704580202) (lf 1220629) (lf 1220629)) (lf 0x5e82d41660a5) (lf 14430134467) (lf 16443416757)) (node (node (lf 237595) (lf 0x5b02d006c034) (lf 237595) (lf 237595)) (lf 0xbc05d82c815409a) (lf 0x6f036c19409a) (lf 3277079)) (node (node (lf 1368103) (lf 16644833376) (lf 1368103) (lf 1368103)) (lf 6644342851) (lf 0x7083781b00d0) (lf 3244363))) (node (node (node (lf 368669) (lf 12080685108) (lf 368669) (lf 368669)) (lf 12819226795) (lf 15906513101) (lf 1957999)) (node (node (lf 30238650343447) (lf 12483436602) (lf 30238650343447) (lf 30238650343447)) (lf 0x26c03e01c00dc064016) (lf 0xf406c0354188094) (lf 16980476092)) (node (node (lf 6375596055) (lf 0x6d02d80b4036) (lf 6375596055) (lf 6375596055)) (lf 0x5e82ec16a09d) (lf 8389304349) (lf 3195173)) (node (lf 0x7382bc14e0a3) (lf 0x6a832418a0c3) (lf 15504007331) (lf 3490135))) (node (node (node (lf 647215) (lf 15436128358) (lf 647215) (lf 647215)) (lf 1466419) (lf 14966972619) (lf 0x7f83bc1d60e7)) (node (node (lf 18143619768341) (lf 2031761) (lf 18143619768341) (lf 18143619768341)) (lf 0x13801c80d0050018) (lf 1777753) (lf 3252619)) (node (node (lf 0x2400600108078038010) (lf 0x6a03200a8048) (lf 0x2400600108078038010) (lf 0x2400600108078038010)) (lf 12819325103) (lf 0x70837c1b60d7) (lf 3424565)) (node (lf 1400875) (lf 0x6b833c1920c7) (lf 0x2cc06e033818808c026) (lf 3408231))))) (node (node (node (node (node (lf 286725) (lf 3441003) (lf 286725) (lf 286725)) (lf 58827831861283) (lf 0x73835c19e0c7) (lf 0x73838818c0a6)) (node (node (lf 1302663) (lf 16912449541) (lf 1302663) (lf 1302663)) (lf 3959873587) (lf 0x1dc0de068033c1940c6) (lf 0x1fc0ef075039819c0ae)) (node (node (lf 48932092846101) (lf 11274616856) (lf 48932092846101) (lf 48932092846101)) (lf 16711622839) (lf 53332287348761) (lf 3416479)) (node (node (lf 0xe00508278138090) (lf 0x7503200d4048) (lf 0xe00508278138090) (lf 0xe00508278138090)) (lf 17114325175) (lf 0x7f83841be0d7) (lf 3408183))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (lf 4094009387) (lf 0xd8068032418c088) (lf 0x7783b41d60cb)) (node (node (lf 1812111379) (lf 14227767303) (lf 1812111379) (lf 1812111379)) (lf 31339638579237) (lf 6107619411) (lf 2007251)) (node (node (lf 0x5d8274136093) (lf 0x5d02a0074028) (lf 0x5d8274136093) (lf 0x5d8274136093)) (lf 0x27403c01d80c805401a) (lf 0xf807003641ac0d4) (lf 3244303)) (node (node (lf 3557072931) (lf 16644751446) (lf 3557072931) (lf 3557072931)) (lf 12685025441) (lf 0x1fc0df06d035819c09e) (lf 3350935))) (node (node (node (lf 1630343) (lf 1089543) (lf 1630343) (lf 1630343)) (lf 4228243499) (lf 0xea06703301960c2) (lf 68726792478765)) (node (node (lf 46732801187861) (lf 17046683655) (lf 46732801187861) (lf 46732801187861)) (lf 0x1e80bc05c02d4164094) (lf 5704933445) (lf 0x7c83d01b00b8)) (node (node (lf 10805813397) (lf 0x6d02d00b4034) (lf 10805813397) (lf 10805813397)) (lf 68723570860085) (lf 8389402715) (lf 3490073)) (node (node (lf 56628540203047) (lf 0x7e03980f8066) (lf 56628540203047) (lf 56628540203047)) (lf 13624713411) (lf 0x7083601a00a0) (lf 3342675))) (node (node (node (lf 1679517) (lf 13422362629) (lf 1679517) (lf 1679517)) (lf 0x1dc0be05802bc1540a6) (lf 7449747535) (lf 69826438291503)) (node (node (lf 0x45806c01e00c005c024006) (lf 14362001425) (lf 0x45806c01e00c005c024006) (lf 0x45806c01e00c005c024006)) (lf 0xbe05c02dc1640a6) (lf 0x5580bc05802b814808c016) (lf 0xbf01fc0bc03e)) (node (node (lf 14966595743) (lf 0x7e02d80f8036) (lf 14966595743) (lf 14966595743)) (lf 16980091037) (lf 69825498701915) (lf 3408169)) (node (lf 0x1cc0b6057029c144086) (lf 1630279) (lf 811077) (lf 3342685)))) (node (node (node (node (lf 548899) (lf 3285391) (lf 548899) (lf 548899)) (lf 0x7582bc15a0ab) (lf 0x1cc0d6067032018e086) (lf 843817)) (node (node (lf 1695903) (lf 196615) (lf 1695903) (lf 1695903)) (lf 12282405043) (lf 14027448525) (lf 15906513073)) (node (node (lf 0x4600b003800c8058028008) (lf 13422362648) (lf 0x4600b003800c8058028008) (lf 0x4600b003800c8058028008)) (lf 0x7c82e416a0a9) (lf 53332287234073) (lf 3547567)) (node (node (lf 3422904355) (lf 0x6b03500ac054) (lf 3422904355) (lf 3422904355)) (lf 0x5f82ec16e09f) (lf 0x6f836c1ae0cf) (lf 3522871))) (node (node (node (lf 565253) (lf 3473789) (lf 565253) (lf 565253)) (lf 11879686315) (lf 58829979607107) (lf 0x7783ac1960ab)) (node (node (lf 10134659219) (lf 14630469639) (lf 10134659219) (lf 10134659219)) (lf 33538930286629) (lf 6107586579) (lf 1728691)) (node (node (lf 0x6d827c136093) (lf 0x6d02a00b4028) (lf 0x6d827c136093) (lf 0x6d827c136093)) (lf 0x5f82ec1660ab) (lf 1794139) (lf 3178773)) (node (node (lf 0x49006802c0140094044004) (lf 0x7303680cc05a) (lf 0x49006802c0140094044004) (lf 0x49006802c0140094044004)) (lf 0x5f02f01700a0) (lf 6510338081) (lf 3195205))) (node (node (node (lf 0xa8048022410c084) (lf 1089553) (lf 0xa8048022410c084) (lf 0xa8048022410c084)) (lf 7449600047) (lf 663629) (lf 15906726093)) (node (node (lf 0x6a82d413a095) (lf 11274616849) (lf 0x6a82d413a095) (lf 0x6a82d413a095)) (lf 1499191) (lf 0x2a805802a8148088014) (lf 2072701)) (node (node (lf 1302559) (lf 16644472884) (lf 1302559) (lf 1302559)) (lf 0x27803d01d00d005801c) (lf 8389353501) (lf 3244315)) (node (node (lf 96218610196643) (lf 0x7f03a80fc06a) (lf 96218610196643) (lf 96218610196643)) (lf 0x1c40d206503181880c3) (lf 811075) (lf 3473749))) (node (node (node (lf 385041) (lf 14362001413) (lf 385041) (lf 385041)) (lf 11879702697) (lf 7449731143) (lf 16040943823)) (node (node (lf 0x6b827c12e093) (lf 15033171985) (lf 0x6b827c12e093) (lf 0x6b827c12e093)) (lf 0xbe05b82c814c096) (lf 0x6f83641ae0c7) (lf 17114579134)) (node (node (lf 12819095703) (lf 0x6b02e80ac03a) (lf 12819095703) (lf 12819095703)) (lf 69823216705591) (lf 69825498701855) (lf 3244331)) (node (lf 97318121824421) (lf 47834057990211) (lf 892997) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (lf 0x5d82bc1560a3) (lf 0x5200b00500248118088008) (lf 61030211084331)) (node (node (lf 270353) (lf 12080021511) (lf 270353) (lf 270353)) (lf 12550856883) (lf 15101206733) (lf 0x7703b01a00b0)) (node (node (lf 32437673631771) (lf 15033171992) (lf 32437673631771) (lf 32437673631771)) (lf 34638710399019) (lf 0x7083641ae0c9) (lf 3178765)) (node (node (lf 11476967587) (lf 0x7503500d4054) (lf 11476967587) (lf 11476967587)) (lf 0x7f82fc16e0af) (lf 0x7f837c1b609f) (lf 3391803))) (node (node (node (lf 1613957) (lf 3383707) (lf 1613957) (lf 1613957)) (lf 11879686309) (lf 0x6d83341960c3) (lf 0xee07603ac1940aa)) (node (node (lf 12013723795) (lf 15435874311) (lf 12013723795) (lf 12013723795)) (lf 0x26803801a80c8048014) (lf 14295916739) (lf 16712114357)) (node (node (lf 0xda04f0270136092) (lf 16644374568) (lf 0xda04f0270136092) (lf 0xda04f0270136092)) (lf 0xbe05e02ec1640aa) (lf 0x2b405e02d814809401a) (lf 3162391)) (node (node (lf 0xac0540294144084) (lf 0x7f03680fc05a) (lf 0xac0540294144084) (lf 0xac0540294144084)) (lf 1597507) (lf 0x70837c1b20a1) (lf 3457353))) (node (node (node (lf 630801) (lf 11274616837) (lf 630801) (lf 630801)) (lf 12819243183) (lf 13758980293) (lf 16980484301)) (node (node (lf 1237015) (lf 12214255633) (lf 1237015) (lf 1237015)) (lf 30239992635415) (lf 0xf406c03541a4094) (lf 16980541676)) (node (node (lf 4228112411) (lf 0x6402d8090036) (lf 4228112411) (lf 4228112411)) (lf 12685107357) (lf 8389402701) (lf 3277089)) (node (lf 0x7382bc1520a7) (lf 5704884293) (lf 7181459523) (lf 3408215))) (node (node (node (lf 647175) (lf 15033171973) (lf 647175) (lf 647175)) (lf 11879686313) (lf 14966989007) (lf 16040911023)) (node (node (lf 0xd604f025c124086) (lf 15704342545) (lf 0xd604f025c124086) (lf 0xd604f025c124086)) (lf 31339772715033) (lf 0xde06c035c1a4096) (lf 3195139)) (node (node (lf 1318945) (lf 16644522042) (lf 1318945) (lf 1318945)) (lf 69823216672799) (lf 69825364418639) (lf 3178801)) (node (lf 0xb80548298148088) (lf 0x5180cc04e024011c084006) (lf 1892455) (lf 3391845)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 0xba05702b01560a2) (lf 0x6c83441920c5) (lf 0x2d406e03601ac0c404a)) (node (node (lf 1450129) (lf 12482723847) (lf 1450129) (lf 1450129)) (lf 12550824083) (lf 5839167571) (lf 811059)) (node (node (lf 0x23405a00f0070036012) (lf 16912449560) (lf 0x23405a00f0070036012) (lf 0x23405a00f0070036012)) (lf 34638576050203) (lf 0x7c83841b20d5) (lf 3293453)) (node (node (lf 15235113123) (lf 0x6d03580b4056) (lf 15235113123) (lf 15235113123)) (lf 12819308721) (lf 0x1c00df06d035819c09e) (lf 3277117))) (node (node (node (lf 581639) (lf 3506559) (lf 581639) (lf 581639)) (lf 15906349229) (lf 0x75833c1960c3) (lf 8389501035)) (node (node (lf 29138736029715) (lf 2031623) (lf 29138736029715) (lf 29138736029715)) (lf 99517816152213) (lf 14430134419) (lf 0xfc07c03d41a80b4)) (node (node (lf 237589) (lf 0x5d02d0074034) (lf 237589) (lf 237589)) (lf 0xbe05d82c815409a) (lf 0x6d834819409a) (lf 3375385)) (node (node (lf 30239321546787) (lf 0x7e03800f8060) (lf 30239321546787) (lf 30239321546787)) (lf 5033746499) (lf 0xe106f03601a00a0) (lf 3342667))) (node (node (node (lf 0x21804c0160070020004) (lf 12214255621) (lf 0x21804c0160070020004) (lf 0x21804c0160070020004)) (lf 16040452267) (lf 15906480325) (lf 69826438324327)) (node (node (lf 47830836387863) (lf 13422362641) (lf 47830836387863) (lf 47830836387863)) (lf 0x26c03801b80c804c016) (lf 1761367) (lf 2089087)) (node (node (lf 6375858207) (lf 0x7002d80c0036) (lf 6375858207) (lf 6375858207)) (lf 12685058221) (lf 0x2b806002d015009801c) (lf 3211559)) (node (lf 0x7382dc14e0a3) (lf 0x6a833418a0c3) (lf 15772442819) (lf 3539287))) (node (node (node (lf 0x21c04e0170078020006) (lf 15704342533) (lf 0x21c04e0170078020006) (lf 0x21c04e0170078020006)) (lf 3691421747) (lf 16040714443) (lf 0x7783ac1ce0cf)) (node (node (lf 31337759301653) (lf 16912449553) (lf 31337759301653) (lf 31337759301653)) (lf 12416639157) (lf 53332287348821) (lf 3260675)) (node (node (lf 10805829789) (lf 0x6b03200ac048) (lf 10805829789) (lf 10805829789)) (lf 12819325087) (lf 0x70837c1b60cf) (lf 3473717)) (node (lf 58827026571307) (lf 0x73833c1920c7) (lf 0x77839c1c60a7) (lf 3424615))))) (node (node (node (node (node (lf 155655) (lf 3457387) (lf 155655) (lf 155655)) (lf 0x25403a01700b0056022) (lf 0x1ac0ce064031c184086) (lf 0x77039c18c0a6)) (node (node (lf 1433735) (lf 16912523388) (lf 1433735) (lf 1433735)) (lf 3691405331) (lf 53331750412361) (lf 16040960209)) (node (node (lf 0x46007002000c8058028008) (lf 12080021528) (lf 0x46007002000c8058028008) (lf 0x46007002000c8058028008)) (lf 0x7c82e416e0a9) (lf 48934106505241) (lf 3449251)) (node (node (lf 1335331) (lf 16644636744) (lf 1335331) (lf 1335331)) (lf 17114325167) (lf 0x70837c1ae09f) (lf 3424567))) (node (node (node (lf 73733) (lf 3391869) (lf 73733) (lf 73733)) (lf 7315234859) (lf 0xd80680324188088) (lf 0x7783b41d60ab)) (node (node (lf 5570207763) (lf 14228185172) (lf 5570207763) (lf 5570207763)) (lf 31339638579221) (lf 5839151171) (lf 2007219)) (node (node (lf 0x6d8274136093) (lf 0x6402a0090028) (lf 0x6d8274136093) (lf 0x6d8274136093)) (lf 0x27403e01d80c805401a) (lf 0xf806c83581a80c8) (lf 3260687)) (node (node (lf 29140078370853) (lf 0x7e03580f8056) (lf 29140078370853) (lf 29140078370853)) (lf 12416589985) (lf 1843297) (lf 3547567))) (node (node (node (lf 1122313) (lf 1106053) (lf 1122313) (lf 1122313)) (lf 7449468971) (lf 1679437) (lf 8389501005)) (node (node (lf 0x4500a801c00c0054024004) (lf 17046757502) (lf 0x4500a801c00c0054024004) (lf 0x4500a801c00c0054024004)) (lf 0x1e80b805a82c8148094) (lf 5704933397) (lf 0x7c83d01b00b8)) (node (node (lf 12684894365) (lf 0x7002d00c0034) (lf 12684894365) (lf 12684894365)) (lf 68723570860077) (lf 6510305309) (lf 3522841)) (node (node (lf 0x49806c02e014009c044006) (lf 0x7f03980fc066) (lf 0x49806c02e014009c044006) (lf 0x49806c02e014009c044006)) (lf 15235326147) (lf 1859683) (lf 3375445))) (node (node (node (lf 1679533) (lf 13422862408) (lf 1679533) (lf 1679533)) (lf 26941189365801) (lf 5302214727) (lf 0x2dc06f035019809c02e)) (node (node (lf 0x4580ac01e00c005c024006) (lf 14362484822) (lf 0x4580ac01e00c005c024006) (lf 0x4580ac01e00c005c024006)) (lf 0xbe05c02dc164096) (lf 0x2ac05e02c015c0a4016) (lf 0x17e03f81b80bc03e)) (node (node (lf 10671579287) (lf 0x7f02d80fc036) (lf 10671579287) (lf 10671579287)) (lf 0x1f80bd05d02d015809c) (lf 53332690001999) (lf 3457321)) (node (lf 1384489) (lf 47833655337027) (lf 811045) (lf 3318163)))) (node (node (node (node (lf 0x204042011004800c004) (lf 3482023) (lf 0x204042011004800c004) (lf 0x204042011004800c004)) (lf 0x5d82b41560a3) (lf 0x1cc0d6067031c184086) (lf 6912811049)) (node (node (lf 1695919) (lf 1105944) (lf 1695919) (lf 1695919)) (lf 12550840499) (lf 14027448521) (lf 15973843152)) (node (node (lf 0x4600b0038010006402c008) (lf 14227767320) (lf 0x4600b0038010006402c008) (lf 0x4600b0038010006402c008)) (lf 16711622825) (lf 0x7083641ae0d5) (lf 3383707)) (node (node (lf 6644129827) (lf 0x6d03500b4054) (lf 6644129827) (lf 6644129827)) (lf 0x7f82fc1760b7) (lf 0x7f837c1b60d7) (lf 3178809))) (node (node (node (lf 1122437) (lf 3506557) (lf 1122437) (lf 1122437)) (lf 11611234469) (lf 0x29405a0270130096042) (lf 0x75838c1960ab)) (node (node (lf 10403094675) (lf 14630838362) (lf 10403094675) (lf 10403094675)) (lf 0x4d007803801a80c8048014) (lf 0x5480b405602a014c084012) (lf 0x7a03881a40b2)) (node (node (lf 0x6d82ec13e09b) (lf 0x7002a00c0028) (lf 0x6d82ec13e09b) (lf 0x6d82ec13e09b)) (lf 0x5f82ec16609b) (lf 6376087579) (lf 3195157)) (node (node (lf 99517145063587) (lf 0x7503680d405a) (lf 99517145063587) (lf 99517145063587)) (lf 0x5f02f01600a0) (lf 6510288929) (lf 3342661))) (node (node (node (lf 0xc8048022410c084) (lf 1187973) (lf 0xc8048022410c084) (lf 0xc8048022410c084)) (lf 0x4b80dc03e01800bc054026) (lf 630853) (lf 15906726061)) (node (node (lf 0xb404e0254124084) (lf 11275477032) (lf 0xb404e0254124084) (lf 0xb404e0254124084)) (lf 34638441930775) (lf 0x6c835418a095) (lf 8389500989)) (node (node (lf 2214846491) (lf 0x7e02d00f8034) (lf 2214846491) (lf 2214846491)) (lf 0x27807c01e80e805801c) (lf 6510256205) (lf 3277083)) (node (node (lf 0x5b82a414e0a3) (lf 16913465468) (lf 0x5b82a414e0a3) (lf 0x5b82a414e0a3)) (lf 1613893) (lf 811043) (lf 3490133))) (node (node (node (lf 647185) (lf 14362386518) (lf 647185) (lf 647185)) (lf 11879702697) (lf 7449862223) (lf 16040943791)) (node (node (lf 0x6b82dc12e093) (lf 15033573472) (lf 0x6b82dc12e093) (lf 0x6b82dc12e093)) (lf 1515577) (lf 0x6f83641ae097) (lf 0x7f83b81bc0be)) (node (node (lf 14966579351) (lf 0x6d02e80b403a) (lf 14966579351) (lf 14966579351)) (lf 69823216705583) (lf 52232909938767) (lf 3260715)) (node (lf 0x1700b00548298148088) (lf 56630687883331) (lf 892965) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (lf 0x7582bc1560a3) (lf 0x68832418e0c5) (lf 59930565173291)) (node (node (lf 663569) (lf 12080701492) (lf 663569) (lf 663569)) (lf 12282388643) (lf 15101206729) (lf 15973613744)) (node (node (lf 50031738724379) (lf 15435874328) (lf 50031738724379) (lf 50031738724379)) (lf 33539064487979) (lf 0x7c83841b20d7) (lf 3195149)) (node (node (lf 11476983971) (lf 16644735060) (lf 11476983971) (lf 11476983971)) (lf 0x1fc0bf05d02d815c09e) (lf 0x7f837c1ae0cf) (lf 3440955))) (node (node (node (lf 73735) (lf 3408255) (lf 73735) (lf 73735)) (lf 12685025453) (lf 0x7583341960c3) (lf 0xec07583881940aa)) (node (node (lf 14161207443) (lf 15436144742) (lf 14161207443) (lf 14161207443)) (lf 0x26803c01a80c8048014) (lf 14295916691) (lf 16980549845)) (node (node (lf 1286173) (lf 0x7e02a00f8028) (lf 1286173) (lf 1286173)) (lf 0xbe05e02ec16409a) (lf 0x6f036c1a40ca) (lf 3211543)) (node (node (lf 0xb40560294144084) (lf 0x7303800cc060) (lf 0xb40560294144084) (lf 0xb40560294144084)) (lf 5033730115) (lf 0x70837c1a20a1) (lf 3162443))) (node (node (node (lf 237573) (lf 11275378728) (lf 237573) (lf 237573)) (lf 16040468655) (lf 15906480331) (lf 16980484269)) (node (node (lf 30238247673875) (lf 12215001142) (lf 30238247673875) (lf 30238247673875)) (lf 34638307581975) (lf 0x1e80d806a8348188094) (lf 0x7e83d01d80bc)) (node (node (lf 6375596059) (lf 0x6a02d80a8036) (lf 6375596059) (lf 6375596059)) (lf 16980091067) (lf 8389402653) (lf 3457315)) (node (lf 0x7382dc1520a7) (lf 0x5100a804c0240114084004) (lf 15772475619) (lf 3424599))) (node (node (node (lf 385055) (lf 15033475168) (lf 385055) (lf 385055)) (lf 1450157) (lf 16040730831) (lf 17114718415)) (node (node (lf 0xd605b025c124086) (lf 15704662122) (lf 0xd605b025c124086) (lf 0xd605b025c124086)) (lf 31339638497305) (lf 0xd806b834818c096) (lf 3219847)) (node (node (lf 53328528793625) (lf 0x7e02e80f803a) (lf 53328528793625) (lf 53328528793625)) (lf 0x27c03f01d00d805c01e) (lf 69825364418591) (lf 3375413)) (node (lf 0xb805802a414c088) (lf 0x6b832418e0c3) (lf 7449927751) (lf 3424613)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (lf 0xea05702b01560a2) (lf 0xd8068032418c0c4) (lf 0x2d406e03601ac0c402a)) (node (node (lf 1712273) (lf 12483354682) (lf 1712273) (lf 1712273)) (lf 0x1740b605a02cc144092) (lf 6107603027) (lf 679987)) (node (node (lf 87421711769747) (lf 17046683672) (lf 87421711769747) (lf 87421711769747)) (lf 32439015923739) (lf 0x7c83641aa0c9) (lf 3326221)) (node (node (lf 0x1c40b205502981480a3) (lf 0x7003580c0056) (lf 0x1c40b205502981480a3) (lf 0x1c40b205502981480a3)) (lf 12819308705) (lf 0x1fc0e006f83681ac09e) (lf 3162431))) (node (node (node (lf 1122439) (lf 3539327) (lf 1122439) (lf 1122439)) (lf 1433647) (lf 0x75836c19e0cb) (lf 7315742797)) (node (node (lf 46732801122323) (lf 2031751) (lf 46732801122323) (lf 46732801122323)) (lf 0x5e82d414a095) (lf 14698569923) (lf 0x7c83d41b20b9)) (node (node (lf 10805813403) (lf 0x6402d0090034) (lf 10805813403) (lf 10805813403)) (lf 1548349) (lf 0xde06d834819409a) (lf 3408153)) (node (node (lf 30239724216359) (lf 0x7f03800fc060) (lf 30239724216359) (lf 30239724216359)) (lf 5570617411) (lf 0x7083781b00a0) (lf 3211601))) (node (node (node (lf 1417361) (lf 12214902838) (lf 1417361) (lf 1417361)) (lf 12819226791) (lf 0xec06803341940c4) (lf 69826438324303)) (node (node (lf 47832447000599) (lf 13422960712) (lf 47832447000599) (lf 47832447000599)) (lf 0x26c03e01b80c804c016) (lf 47834326425623) (lf 69826438225983)) (node (node (lf 10805829787) (lf 0x7302d80cc036) (lf 10805829787) (lf 10805829787)) (lf 12685058205) (lf 0x2b807c02d015009801c) (lf 3227943)) (node (lf 0x7382dc15e0a7) (lf 0x6a83341920c5) (lf 15772442787) (lf 3391835))) (node (node (node (lf 1302673) (lf 15704563818) (lf 1302673) (lf 1302673)) (lf 3959857203) (lf 14966972615) (lf 0x7783ac1ce0af)) (node (node (lf 31338296188951) (lf 16912621692) (lf 31338296188951) (lf 31338296188951)) (lf 0x5c82dc16a0a9) (lf 48934106603593) (lf 3285391)) (node (node (lf 0x70828413e09d) (lf 0x6d03200b4048) (lf 0x70828413e09d) (lf 0x70828413e09d)) (lf 17114325179) (lf 0x7f83841be0db) (lf 3506485)) (node (lf 32438613270563) (lf 0x73835c1920c7) (lf 0x77839c18e0a7) (lf 3457383))))) (node (node (node (node (node (lf 548871) (lf 3539307) (lf 548871) (lf 548871)) (lf 0x25406a01700b0056022) (lf 0x1cc0ce064031c184086) (lf 0xee073838818c0a6)) (node (node (lf 1695879) (lf 17046683653) (lf 1695879) (lf 1695879)) (lf 3959840803) (lf 0x2a00510270130090010) (lf 16040960177)) (node (node (lf 0x4600b002000c8058028008) (lf 12214255640) (lf 0x4600b002000c8058028008) (lf 0x4600b002000c8058028008)) (lf 12416622761) (lf 53332287332377) (lf 3482023)) (node (node (lf 2885984291) (lf 0x7e03200f8048) (lf 2885984291) (lf 2885984291)) (lf 17114325151) (lf 0x7f83841be0cf) (lf 3473719))) (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (lf 4094009381) (lf 1663051) (lf 0x7683ac1c60ab)) (node (node (lf 1812127763) (lf 14362001415) (lf 1812127763) (lf 1812127763)) (lf 33538661834789) (lf 5839151123) (lf 1859795)) (node (node (lf 0x6d82ec13a09b) (lf 0x6a02a00a8028) (lf 0x6d82ec13a09b) (lf 0x6d82ec13a09b)) (lf 0x5e82ec1660ab) (lf 0xf807003641ac0c8) (lf 3293455)) (node (node (lf 3557105701) (lf 0x7f03580fc056) (lf 3557105701) (lf 3557105701)) (lf 0xbe05e02e01600a0) (lf 6510338137) (lf 3490115))) (node (node (node (lf 40134926082057) (lf 139269) (lf 40134926082057) (lf 40134926082057)) (lf 4228243495) (lf 5167996997) (lf 8389500973)) (node (node (lf 0x6a827412a093) (lf 196625) (lf 0x6a827412a093) (lf 0x6a827412a093)) (lf 0x1e80bc05a82c8148094) (lf 5973385237) (lf 16711876792)) (node (node (lf 12684861589) (lf 0x7302d00cc034) (lf 12684861589) (lf 12684861589)) (lf 68723570810925) (lf 8389353557) (lf 3162395)) (node (node (lf 0x4980cc02e014009c044006) (lf 16644915306) (lf 0x4980cc02e014009c044006) (lf 0x4980cc02e014009c044006)) (lf 13624729795) (lf 843875) (lf 3391829))) (node (node (node (lf 0xcc0560270120084) (lf 14227767301) (lf 0xcc0560270120084) (lf 0xcc0560270120084)) (lf 0x13001880b8058010) (lf 6375989323) (lf 16040943847)) (node (node (lf 0x4580ac03600f005c024006) (lf 14630469649) (lf 0x4580ac03600f005c024006) (lf 0x4580ac03600f005c024006)) (lf 0xb805b82c814c096) (lf 0x2ac05802b814808c016) (lf 17114710238)) (node (node (lf 12819095707) (lf 0x6402e809003a) (lf 12819095707) (lf 12819095707)) (lf 1564735) (lf 69825498701911) (lf 3162411)) (node (lf 2751782949) (lf 47834058006599) (lf 7315677253) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (lf 0x7582b41560a3) (lf 1646665) (lf 598057)) (node (node (lf 0xce0570278120086) (lf 11274616839) (lf 0xce0570278120086) (lf 0xce0570278120086)) (lf 12148170915) (lf 15101206735) (lf 15973843120)) (node (node (lf 0x4600b00380100064028008) (lf 14362001432) (lf 0x4600b00380100064028008) (lf 0x4600b00380100064028008)) (lf 1531963) (lf 0x6c835c1aa0c9) (lf 3178761)) (node (node (lf 0x4880c40320150098048023) (lf 0x7003500c0054) (lf 0x4880c40320150098048023) (lf 0x4880c40320150098048023)) (lf 0x7f82fc1760af) (lf 0x6f836c1ae09f) (lf 3309881))) (node (node (node (lf 1220741) (lf 3539325) (lf 1220741) (lf 1220741)) (lf 12684992683) (lf 0x6783341960c3) (lf 0xee07603ac1c40ca)) (node (node (lf 14161191059) (lf 15033171975) (lf 14161191059) (lf 14161191059)) (lf 0x26803c01c00d4064024) (lf 14430150867) (lf 16980582645)) (node (node (lf 0x6d82ec136093) (lf 0x7302a00cc028) (lf 0x6d82ec136093) (lf 0x6d82ec136093)) (lf 0x5f82ec15609b) (lf 6107586635) (lf 3227925)) (node (node (lf 99517413499043) (lf 16644784218) (lf 99517413499043) (lf 99517413499043)) (lf 0x5f02e01600a0) (lf 0x2c006102f01600a0020) (lf 3342663))) (node (node (node (lf 237585) (lf 196613) (lf 237585) (lf 237585)) (lf 11879702699) (lf 893005) (lf 0x7e83b41d60cd)) (node (node (lf 0xd404e0254124084) (lf 12080021521) (lf 0xd404e0254124084) (lf 0xd404e0254124084)) (lf 31339772698647) (lf 0xf406c03541a40c4) (lf 0xbe01f40d803c)) (node (node (lf 4228128799) (lf 0x7f02d00fc034) (lf 4228128799) (lf 4228128799)) (lf 12685107381) (lf 8389402709) (lf 3178785)) (node (node (lf 0x7382a414e0a3) (lf 17047683198) (lf 0x7382a414e0a3) (lf 0x7382a414e0a3)) (lf 5704818755) (lf 7181492323) (lf 3539285))) (node (node (node (lf 253959) (lf 14630469637) (lf 253959) (lf 253959)) (lf 1450159) (lf 14027448523) (lf 17114718439)) (node (node (lf 0x6b82dc13e097) (lf 15435874321) (lf 0x6b82dc13e097) (lf 0x6b82dc13e097)) (lf 31339772813353) (lf 0x6f835c18e097) (lf 3162371)) (node (node (lf 14966841503) (lf 0x7002e80c003a) (lf 14966841503) (lf 14966841503)) (lf 69823216705567) (lf 69825364451415) (lf 3309867)) (node (lf 0xb805802a414c0a4) (lf 56630687948871) (lf 565285) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (lf 0x7582ec15e0ab) (lf 0x6c83441920c7) (lf 59930564976683)) (node (node (lf 1187977) (lf 12214255623) (lf 1187977) (lf 1187977)) (lf 12282388627) (lf 0x1c00d10670330190090) (lf 15839396016)) (node (node (lf 50031738740763) (lf 15704342552) (lf 50031738740763) (lf 50031738740763)) (lf 33539064487963) (lf 0x7c83641ae0c9) (lf 3244301)) (node (node (lf 12013854883) (lf 0x7e03500f8054) (lf 12013854883) (lf 12013854883)) (lf 12819341497) (lf 0x7f837c1ae09f) (lf 3473723))) (node (node (node (lf 188423) (lf 3441023) (lf 188423) (lf 188423)) (lf 12684992677) (lf 0x75836c19a0cb) (lf 0xee07583881940aa)) (node (node (lf 0x1a40b204d0258128093) (lf 15704342535) (lf 0x1a40b204d0258128093) (lf 0x1a40b204d0258128093)) (lf 0x26803c01c00d4048014) (lf 14698602707) (lf 16980549813)) (node (node (lf 1946378261) (lf 0x7f02a00fc028) (lf 1946378261) (lf 1946378261)) (lf 0xbe05e02ec15409a) (lf 0x6f036c1a409a) (lf 3227927)) (node (node (lf 0xb405602a014a084) (lf 0x7503800d4060) (lf 0xb405602a014a084) (lf 0xb405602a014a084)) (lf 5570601027) (lf 0x7083641a20a1) (lf 3195211))) (node (node (node (lf 368645) (lf 12080021509) (lf 368645) (lf 368645)) (lf 11745452199) (lf 14027432133) (lf 0xfc07683a81980ac)) (node (node (lf 47830433718291) (lf 12482723857) (lf 47830433718291) (lf 47830433718291)) (lf 0x26c03e01c00dc064026) (lf 0xf406a8348188094) (lf 16980541628)) (node (node (lf 4228112407) (lf 0x6b02d80ac036) (lf 4228112407) (lf 4228112407)) (lf 0x5e82ec16a0ad) (lf 8389304397) (lf 3522851)) (node (lf 0x5b82bc14e0a3) (lf 0x66832418a0c3) (lf 15504007363) (lf 3473751))) (node (node (node (lf 647199) (lf 15435874309) (lf 647199) (lf 647199)) (lf 1450153) (lf 13893198023) (lf 17114718383)) (node (node (lf 0xd605b027812e086) (lf 2031633) (lf 0xd605b027812e086) (lf 0xd605b027812e086)) (lf 0x13801c80d8050018) (lf 0xde06b834818c096) (lf 3227907)) (node (node (lf 0x24002100f0070030010) (lf 0x7f02e80fc03a) (lf 0x24002100f0070030010) (lf 0x24002100f0070030010)) (lf 12819325111) (lf 0x5780c005f02d015809c01e) (lf 3391797)) (node (lf 0xb805802a4148088) (lf 0x73832418e0c3) (lf 7449927719) (lf 3457381)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 0xd00648318188088) (lf 0x2d406c035818809402a)) (node (node (lf 1204243) (lf 13422362631) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 5704933443) (lf 0xb901880a4032)) (node (node (lf 0x5d827c13a09b) (lf 98967321215016) (lf 0x5d827c13a09b) (lf 0x5d827c13a09b)) (lf 0x27403e01e00ec06402a) (lf 0x7c83841b20c9) (lf 3162383)) (node (node (lf 1351717) (lf 0x7303580cc056) (lf 1351717) (lf 1351717)) (lf 12685090993) (lf 0x1fc0e006f836819c09e) (lf 3244351))) (node (node (node (lf 1237127) (lf 57349) (lf 1237127) (lf 1237127)) (lf 7449485359) (lf 0x75836c1960c3) (lf 7315742765)) (node (node (lf 29139004497941) (lf 16912449543) (lf 29139004497941) (lf 29139004497941)) (lf 0x1780b805a82c8148094) (lf 14698569875) (lf 16712106200)) (node (node (lf 10537361557) (lf 0x6a02d00a8034) (lf 10537361557) (lf 10537361557)) (lf 33539064504365) (lf 6510305365) (lf 3424537)) (node (node (lf 56628540153895) (lf 0x7503980d4066) (lf 56628540153895) (lf 56628540153895)) (lf 0x5080c40520250118088043) (lf 0x7083781a00a0) (lf 3162451))) (node (node (node (lf 1679505) (lf 12482723845) (lf 1679505) (lf 1679505)) (lf 16040452263) (lf 1695823) (lf 69826438324271)) (node (node (lf 47832446984211) (lf 14227767313) (lf 47832446984211) (lf 47832446984211)) (lf 0x5c82dc14e097) (lf 52232641372183) (lf 0xbf01fc0dc05e)) (node (node (lf 10805829783) (lf 0x7502d80d4036) (lf 10805829783) (lf 10805829783)) (lf 16980091061) (lf 1826911) (lf 3260711)) (node (lf 0x16c0ae054029c144086) (lf 0xcc0640314184084) (lf 0xea073038c1840a2) (lf 3490139))) (node (node (node (lf 1433745) (lf 2031621) (lf 1433745) (lf 1433745)) (lf 3557187619) (lf 16040714439) (lf 0x7f83bc1ce0cf)) (node (node (lf 48930482233367) (lf 17046683665) (lf 48930482233367) (lf 48930482233367)) (lf 0x7c82e416e0b5) (lf 48934106603545) (lf 3326211)) (node (node (lf 15100813471) (lf 0x7003200c0048) (lf 15100813471) (lf 15100813471)) (lf 12819292335) (lf 0x70837c1b609f) (lf 3522869)) (node (lf 58827831877675) (lf 0x73833c18e0c3) (lf 0x77039c1c40c6) (lf 3359083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fc098807d00cd 0x26e24e9c02f015a 0x27564ca89a309f6 0xff44ebc1d50c05) (w 0x276e0e7860293b3 0x277625c84bb0041 0x277e1e283c30c5d 0x1ea4f0c7051051)) (q (w 0x208439049e38e42 0x2796006807b0de6 0x13c20e1c1c10386 0xdac37049e787fa) (w 0x275e35489d693d3 0x27ae146834f0669 0x27b621e85910a69 0x1946328864f00cd))) (q (q (w 0x1e024f7c65500cd 0x207c38949f19066 0x344f9c05b0dde 0x176c21f863493eb) (w 0x1bbe377800c93ef 0x27e602d86f50e29 0x9740ce49fb8e42 0x8ec22a806693fb)) (q (w 0x27ca4ffc6310c6e 0x1ab24f9c00d0352 0x1ddc1584a018baa 0x37416c4a038e06) (w 0x281e0d3892c940b 0x14da504c7070fed 0x20343fe4a0b825e 0x38406f81c28ffb)))) (q (q (q (w 0x283633a86e681c3 0x1ba2507c4550da5 0x8c40334a11871e 0x17243104a1388aa) (w 0x285e130808e942b 0x1ffe41188330ffd 0x28662e4863b0c35 0x23a50dc6670c6d)) (q (w 0x86431b4a1d8ce2 0x285e23f8a16943f 0x1ea63da881f0f51 0x1ed6257851109e5) (w 0x288613e8343055d 0x1d343b6c80b0ed9 0xc0008119040a 0x13d2511c05700aa))) (q (q (w 0xff428b86030d4e 0x289e28a86be944b 0x28a614582ff05cd 0x1a52515c35f0761) (w 0x143c27a4a2d8cde 0x12742654a2f895e 0x180c2e2869e9463 0x180a519c4e107c6)) (q (w 0xc243604a3587fa 0x28943078862946f 0x374435887f1473 0x28ee43b81b901a6) (w 0x28f63ea881d106d 0x1c343e8880f1465 0x28a442b82ad0eea 0x39c2b684a310fe))))) (q (q (q (q (w 0x1c8c39c811b00f6 0x1bd437c86fd0e92 0x7243ad875d0ebe 0x20fc43b8a3b10b6) (w 0xa401380030002 0x3f40698055108e 0xc6418e81b901fe 0x182c0a882411446)) (q (w 0xc661598856855b 0xff4517431d8612 0x1d7618186c28adb 0x288e01480270565) (w 0x1c343c84a3384fa 0x215a51fc31f1477 0xc743604a419466 0x6fc51c8876863b))) (q (q (w 0x28e60dc887f01a6 0x20fc03c860b0391 0xc0c36040038006 0x220c0e4c6af00f3) (w 0x1ec123831f0686 0x1dd438687910006 0x1d7c08c827d1466 0x1be437e87490e46)) (q (w 0x1cdc39c88570dea 0x216c0738a290e6a 0x20fc435887f1472 0x34c02a88470002) (w 0xab40dc80fd02a2 0xa5c14a80208007 0x1afa156c8410046 0x1a9436046fd8a36)))) (q (q (q (w 0xc0c51cc2e70ebf 0x1ac403c4a438372 0x216c521887e948b 0xe069800301ba) (w 0x1f1a521c8331061 0x1fbc3be4a47904e 0x1fdc40687ca9493 0x1c243e647cb8996)) (q (w 0xa2c17e82e69497 0xd861b08066949b 0x7d2527c30d0d81 0x294e1868a5184ee) (w 0x1b1c28b804d14a1 0x2104011887f061a 0xc42981b91092 0x1c2c3bf4a5590d6))) (q (q (w 0x1dfe331807a8e17 0x295e38688310dc1 0x6e443f83051471 0x295406e885b10a6) (w 0x1e2001c0d30006 0xe1c3764a398d4a 0x13dc20185fd011e 0x23a52ac8491082)) (q (w 0x210452a85950b2e 0x9dc1d84a559092 0x296e13b83ae94b3 0x297614582fb05c9) (w 0x13cc52fc6a30d7d 0xdf44f545838b06 0x298e4f8877494c3 0x9c13d82b305ae)))))) (q (q (q (q (q (w 0x145c35f4a658052 0x29a63598a3694cf 0x1afa535ca6510ae 0x29be3588a6d8a22) (w 0x1d7c1724a7190ce 0x29d6182838314e7 0x28c601580271461 0x1ed4288847d09e9)) (q (w 0x1c343e28a3110ce 0x1ec33186e51062 0xe044ee808f08be 0x28a452e81d1039a) (w 0x21044238023107e 0x19843bf4a779092 0x1dd438688310dca 0x29dc42b827d0566))) (q (q (w 0x29d444381790ac6 0x211c0148027107e 0x10044eb477f80aa 0xab60ea82e7055a) (w 0x1dfe182877f10ee 0xebc14a825103c1 0xc0c1c182e505d2 0x1b1253ac1731082)) (q (w 0x1afa53bc6b305fe 0x29ee4338a798d62 0x1df438487cd1462 0x29dc42b827d0566) (w 0x29f601480270a2a 0x33c53fc5110d85 0x64416082c506ba 0x297412e81e10036)))) (q (q (q (w 0x8c1458a290d66 0x99a540c3031082 0x1d8c37281e90cc6 0x1ddc38687031062) (w 0x215c13e82b30eea 0x29f443985631502 0x942f98a75110e 0x15c4238029004e)) (q (w 0x77452a4a7590a6 0xe0c17282e90d56 0x8fc0f44a558606 0x1c0c41887630dca) (w 0x28c43e287c70e1a 0x1ec27a851110ce 0x2774047845f0806 0x29740ee81db0702))) (q (q (w 0x94011883f1452 0x212442088470052 0x99a4eeca55110e 0x1d8c37281e9047e) (w 0x1ddc38687031062 0x215c13e82b30eea 0x2954443856313ba 0x214c53a887702f2)) (q (w 0xa401380250efe 0x1dfe02b8055108e 0x29fa156c3050559 0x1dfc08d49dd8d62) (w 0x1dcc3a487230232 0x1bc437a86f90e9e 0x39c39987350e6e 0x441f8a6b10b6))))) (q (q (q (q (w 0x3f40a880d300aa 0x21ac43f800301fe 0x1cce41388248df3 0x1dfe25b858d0a6d) (w 0x29c2412c66f0dd1 0x1df438487cd1462 0x21bc53488570566 0x1dfe01480270efe)) (q (w 0x1abc433854f1105 0x99c0f44a298d62 0x1d8c5148a4f10a6 0x1dcc3bb81790e06) (w 0x215c37882b30e9e 0x217c08c89eb0e8e 0x1dfc443836b06e2 0x9c012800105a2))) (q (q (w 0x15c02a88470052 0x3fc07e81510222 0x219a001c3670006 0x1c243e68a3114fe) (w 0xacc3a4877d0236 0x215c37a82790d4a 0xc0c52e873505ca 0x21fc001885b01ce)) (q (w 0xa40138001107e 0x3f40a880d300aa 0x1be41b3886b01fe 0x15e1ed84ce8007) (w 0x99e2c5843d0a79 0xb9237cc7070ec9 0x132a3b1c28b05fe 0xac01387738936)))) (q (q (q (w 0x295628d86c48eff 0xbfc535c6b30d81 0x1bf635886fc85ff 0x1c243e6877f10ce) (w 0xa4c1724a718efa 0x1c3441886e294eb 0x6440f581b294fb 0xec416082e70466)) (q (w 0xd7c14586b705f6 0x29c415941eb8046 0x9c0f5885704fa 0x288442b41eb8052) (w 0x29c60148a7105fe 0x46443f81eb1106 0x5e43a786f10e8e 0x15442380010b4a))) (q (q (w 0xcd20f5c85b02e6 0xc0c539474f86aa 0x29f653e877494e7 0x14743624a7f8566) (w 0xc0c51486c09503 0x7ac439887f1507 0xa4c3a741eb90b6 0xc06e81ea8e9f)) (q (w 0x54406980fd01fe 0x3f641087488007 0x3fe03d811b0e42 0x219a0f5c28d0669) (w 0x1a7443f84cb0f6a 0x2a1637182d70abe 0x11b6371846d0dc1 0x1afa543c1bf10a5))))))) (q (q (q (q (q (q (w 0x1acc35f4a898d5e 0x1d1e40f87469517 0x21ca546c4f914f1 0x2a3443385070b06) (w 0xf74267458389f2 0x2a3e32d85f8951b 0x1afc3598a6510ad 0x20c43e38a8494cb)) (q (w 0x1cf438687030f02 0x9c012810f0e76 0x1fbc3a147c78056 0x404532887e950b) (w 0x2984443410189f2 0xa0c42b885f0f8e 0x1c343c082d704f6 0x9c012810f0e76))) (q (q (w 0x1f1e41387f28f03 0xbc442b8a6b10fd 0x34c080878105da 0x215a080c0030222) (w 0x157c361830914fe 0xa401387b50d62 0x21dc1868a868f03 0x14244318a250d8e)) (q (w 0x13e40dc878110ce 0x160c43f478190fe 0xc622c1c781110e 0xc6601480270d66) (w 0x21bc3c0c57909e5 0x1fce2658a310932 0xc6401480270639 0x1c0c3bb887f063b)))) (q (q (q (w 0xb4c2c1810f0e7a 0x9c0128101059e 0x1dda080c00301a6 0x182c43b42cf904e) (w 0xc3427a885307fa 0xb4e35f86c70d46 0x21cc43386b1144d 0xb4c431850b0a12)) (q (w 0x1ddc18e42d389f2 0xb4c087873d0e06 0x1b7a2c1c027004a 0x160c43f446388c6) (w 0x216c08082cd05a2 0x406435800301a6 0x11f412e8381011d 0x13cc27a82e705ca))) (q (q (w 0xb3636186a30d4a 0x212442084f90606 0x21fc080886b01a6 0x21cc29f886685a3) (w 0x29dc2c1c5150a22 0x1c0c3bb8a3310ae 0x9c012810f0e7a 0x28ce12e808e9463)) (q (w 0xb3642488410599 0xb4451882ed0b06 0x464435800301a6 0x1cd437a87490236) (w 0x20fc08082cb01ce 0x21fc02a81510002 0x466167873c8203 0x9c012810f056e))))) (q (q (q (q (w 0x290c3f442d18052 0x75452645838dbe 0x21261fe85fe9083 0x1a52518c67f0dcd) (w 0x29ec43f4a4d88fe 0x3fa532c4f909fe 0x1b842b9856f047e 0x211c000883f0dc6)) (q (w 0x159c3714a7780aa 0xa4c1c6833494f7 0x29fe0ea8600871b 0x21dc43d88530baa) (w 0x924331865f03d2 0x1d2437a872100f6 0x15cc2b786590236 0x20fc3718a770dc2))) (q (q (w 0x211c01480250002 0xddc53a400180aa 0x1c34418800080ab 0x1d0438387650e76) (w 0x60128027021e 0xc0c18b83190d81 0x4443838d10be 0xbfc42b82d1067a)) (q (w 0x43c39e87030eee 0x60888027004a 0x2a0218bc77f10cd 0x1ac418b43198d62) (w 0xc5e17687c50d82 0x126c43b85c70d3d 0x1ac4173886703aa 0x9f442986c10d4a)))) (q (q (q (w 0x203c535885705ea 0x15442f83170e1a 0x216c532800105da 0x544001810101ba) (w 0x27843bc400181a6 0x41b38a728007 0x40406e885b01a6 0x4061c18a5c8003)) (q (w 0x1a5a1c6c65313dd 0x443f46f58ca6 0x21ac06982d28003 0x1c0e27c86be85a7) (w 0xb323a0c6610dbd 0xb4c43f47498606 0x1b7c32c869485a7 0x1dde38688310ecb))) (q (q (w 0xb4a3bfc12f0675 0x9c3f942d394ca 0xf0420347f38056 0x21cc51486be908f) (w 0x1df438487cd0fe6 0x9ec53c88670566 0x2a2c3a4885710b6 0xb4c0698029004e)) (q (w 0x1c143ca474990d6 0xadc13e87790642 0xd7c1aa885710be 0x153c44186d7067a) (w 0x219c5148029004e 0x1fce28a88730a22 0xc74184827b10ad 0x1fdc2f8431d8d82)))))) (q (q (q (q (q (w 0x132c3bd86990e0e 0xd7c31c8857056e 0x220c36b86d3067a 0xac01480270a9e) (w 0x1d8c520885e8e0f 0xc7442d830300aa 0x1c1c3e687090efa 0x219c3f983671452)) (q (w 0x1d2428a851110e6 0x21ac169800101a6 0x1acc1788856863b 0xbb416686c310b6) (w 0x1c1e17686c0859b 0x214c156860910ed 0x215c17882f510b6 0x145c43187070d66))) (q (q (w 0x21ac069831d059a 0xb3625b8780855b 0xab406e807910b5 0x2a0c5388872863b) (w 0x217c18e86af1106 0xb4c069830300aa 0xc7615680dd10b6 0xd9c384c3430641)) (q (w 0x29ea3a4c2e51106 0xbb4535476386ce 0x1abc3a44781863a 0x215c13e86c10d4a) (w 0x217c38687910f02 0xc741768055062e 0x216c169800101a6 0x1ca2000c2ad01ba)))) (q (q (q (w 0x1f9c156c07b0e02 0xc1c13b83a685a7 0xa341a782c0862f 0xe9e1838a58863b) (w 0x1b5a380c30714b5 0x118a394c35f0d6e 0x202c3d0446188c2 0x118e03d83750e4a)) (q (w 0x1f42000c00110fd 0x20743ea47499066 0x1e4651e84e08f03 0x208a3d0c6690dcd) (w 0x442747d19486 0x1fce1b58a7a8fcf 0x17fa3fbc28d1401 0x20343d9485b8ce2))) (q (q (w 0x217e13881f68f67 0x278634b82550d19 0x28724f7c2770751 0x16042dc4a1d8ce6) (w 0x29061fd85fe9453 0x1a5252cc3830dd5 0x1a52532c675091a 0xeb2535c47b08de)) (q (w 0x13da538c15f02d6 0x2492539c4f3082e 0x24ba53ac6090c16 0x29d453bc9810c1e) (w 0x269c28889989503 0xbd4023810e9507 0x2a461b186d6950f 0x1b4c32a865300ce))))) (q (q (q (q (w 0x2a4e30788648cab 0x17c04e86570d2d 0x19cc34a405d80ba 0x145c28f899c952b) (w 0x25fc28a897a952f 0x19cc0ef4a97952e 0x7c20085ff0c06 0x19c4077808e9533)) (q (w 0x2a642ff84f70ce6 0x216a54dc4b90802 0xc04171485b8806 0x19cc0ec8600953b) (w 0xd861b18360953f 0xc04550c1d503e9 0x2a9605980f09547 0xad4176833d0761))) (q (q (w 0x1ad436b4aa78566 0xd8432986d29553 0x14da555c6b51552 0x114c1f04aad8962) (w 0x12dc1334aaf8786 0x2ac606082b084cf 0x138202ec09b00b9 0x1bc43774ab387d2)) (q (w 0xf8c1e6841e8ddf 0x1a52378c4e10996 0x196455ac09d0136 0x17435788f8956f) (w 0x27404d869680bb 0x1c4e389805a9573 0x28b255dc55f0a6d 0x1dca516c09d0136)))) (q (q (q (w 0x112421647738182 0xb6a224c6210c3a 0x27ec03d4abd81ba 0x1bce41086f293f7) (w 0x1b3a55fc2830d3d 0x12943774ac18c76 0xeb41aa88d89587 0x1b0246cc36706d6)) (q (w 0x2342562c8f900ba 0xc3418488cd034e 0x17c2562c8f9158a 0x159c36f47cb8f96) (w 0x2b260ed8602958f 0x1b02565c1db0c0d 0xc141734acd8616 0x183c52788cc959f))) (q (q (w 0x2352569c05d15a3 0x2b4c46e4ad58606 0x1f143ea86f095a7 0x20c441b870d0e0a) (w 0x1bc624d809d012e 0x1bc404e809b0ec9 0x240428f88ed0ace 0x2b4c27c851d11c2)) (q (w 0x1c163a487748de3 0x37413d82b309ca 0xc1418588d511a2 0x23c4176860b119a) (w 0x17427c8a2d0d82 0x238424d88c9158a 0x1c363788ad30a3a 0x9ec1598a6305b1)))))))) (q (q (q (q (q (q (q (w 0xc2c46a88d101ba 0xd9c30588cd060a 0x1b0437588f105da 0x1bc4386855f145a) (w 0x1764648ac500ba 0x1392378c7050561 0x69c159470581ba 0x1f4c41388108e1b)) (q (w 0x6c00e85de8fab 0x1f643f787888bbf 0x1fee40e87fa9063 0x20dc3c2c81d0f09) (w 0x2b5e06082b295a7 0x108a56cc5170d89 0x27404b83fd0a2e 0x2b6e314833a812f))) (q (q (w 0x14f256ec1950439 0x1aac21f89f70662 0x1ffe3ff861c93ef 0x1fb256fc4af13cd) (w 0x182447847ed8fde 0x1c8e391807a95c3 0x38616c80e105ad 0x28aa571c9f10f89)) (q (w 0x28ae04d80990612 0xac2572c83105b1 0x13c23e6c7cd1492 0x73c3004a49895e) (w 0x26c04c88d895cf 0x236456a83ae91b3 0x236604d809906ce 0x1a4a56ac66f0dcd)))) (q (q (q (w 0x1e943c54ae98cce 0x2bae06482c28f17 0x1ec256fc50f15bd 0x182c46647b1903a) (w 0x1cfe40e873e95db 0x1f643f7883b0dbd 0x1fd640e87f495df 0x1f22578c2930d59)) (q (w 0x199c2ff47c9903a 0x2bd613e82ae95e7 0x2bde017803309ad 0x2be634f87d509c1) (w 0x2bee01781470719 0x1c7a57ec3c30885 0x1f54382471f903e 0x50429d47d5957e))) (q (q (w 0x171c2e489be957f 0x2c06304897895ff 0x25ea581c16b09ed 0x22f40474b058c12) (w 0x12bc28884d2960f 0x9f413d89509613 0x46608c82b09617 0x2c36017803309a9)) (q (w 0x2c3e13686770d29 0x28ca508c6771421 0x204434f4a338082 0x2c4622c84969023) (w 0xb141608147019d 0x37428284e69627 0x2b262ec8ac8962b 0x2c5e1b985750dc5))))) (q (q (q (q (w 0x2c660b5816f0f69 0x8ec0a08a0f00cd 0x1b5c5568b1b8a6a 0xdac1904b1d8962) (w 0x7541714b1f8506 0xccc0a089fe9643 0x125434a4b238676 0x2c9e251898c964b)) (q (w 0x60a594c4f90d8d 0x2cae1d783a9028a 0xc0402a815f14b5 0x147c13b8b2a94b7) (w 0x296c363860912f2 0xb8c0ea8991132a 0x296e180829311c2 0x60a595c1730b5d))) (q (q (w 0x13c2596c15d027a 0x6440da4b2f87ea 0x2cce1fa84f49663 0x1b7a59ac2190665) (w 0x145c3634b378cb6 0x13cc25d81329673 0x6e416d4b3b859a 0xabc53182da967b)) (q (w 0x7dc0fa819f0372 0x1acc18e4a6384f6 0x19641f185fe863b 0x65c0ca8332967f) (w 0x2d060c981b4832f 0x1fbc0f787891679 0x43419d87431682 0x1a9428f8045165a)))) (q (q (q (w 0x1b0459486c714c6 0xcf406e88e110d2 0x9ec1d7817306a2 0xea41a7893f05e2) (w 0x1d0e52d8955121a 0x1eaa52dc3550da9 0x1bcc00647ab9042 0x298e0c083ac8de7)) (q (w 0x7da16ac2d50211 0x2cf6026833b1682 0xbc416d883109d1 0xeba5a0c27b01ba) (w 0x116434a4b4382c6 0x16dc34b44598d1e 0x2d1e2a1898c968b 0x1c6e02d87e50e35))) (q (q (w 0x2d2605f83490561 0xdcc5a5c56b0dc5 0x92c12482d6969b 0xd1c2a9805a969f) (w 0x8725a8c6cf0692 0x1c7c03d4b538462 0x1ade35b86d48e3f 0x2d56325864d00cd)) (q (w 0x16fa5abc0bb0211 0x5a419a4b598926 0x190c320805a96b7 0x1c84410871516a2) (w 0x19062aa865d00f6 0xea438ac30d1329 0x1d0e3a1898a8e43 0xd4c1a8845900cd)))))) (q (q (q (q (q (w 0x1c8647088690e42 0x20025a8c13d0755 0x20743bc4801904e 0xc3459c87428ef3) (w 0x1c8613b87208e87 0x26525aec3710dc1 0x203440247438e86 0x1d0e13b8742900b)) (q (w 0xd4450e815d1679 0xea41d786a50d66 0x2384434830d149e 0x18244c88721114a) (w 0x9dc4ca874312f2 0x1d0e1788a048e43 0x1a5a50ec7051219 0x1a5259ec68f08ea))) (q (q (w 0x14d45afc48108e6 0x29ac3518543131a 0xde41bd808f0d82 0x1c8413b88a511c2) (w 0x1abc4ca4b61932a 0x2d844cb83550dae 0x1b5632486d496c3 0x2cc238ac71516c1)) (q (w 0x1340fb81f50472 0x1b1c59e86b30a3e 0x265413b830d0d82 0x23c4348715131e) (w 0x2294470837906f6 0xd5436b47158e42 0x2abe0198aae8e43 0x2cb257ec45315f9)))) (q (q (q (w 0xc40d94b2d8132 0x6d601881b48367 0xf821efc03307bd 0x1040f043e18066) (w 0x78e02081e283c3 0x3420dbc031036d 0x1040ef40d1805e 0x3d601f80f483bf)) (q (w 0x3ca07bc03f01ed 0xfc07840f3807e 0x285e0218a1681e3 0x1320c1c0990305) (w 0xf4025404d807a 0x33e01780ce8097 0x125a066c02f0199 0x10c2034497813a))) (q (q (w 0x102e021840a880f 0x1012204c0430811 0x10c20644058086 0x2a9601f8aa4881b) (w 0x2c22423c043108d 0x2745884b098d62 0xc76184831c9623 0x121a024c0250091)) (q (w 0xac1ea4487812a 0xfce01d83f287ab 0x7121f8c03b07e1 0xe40e341c58072) (w 0x38e01b80e2838f 0x6aa073c03701cd 0x9c06241ab8052 0x5e60498178818b))))) (q (q (q (q (w 0x286a0bbc09302ed 0xdc0724a1b8baa 0x2a7e2ec8a9e81cb 0x2a3a566c6b31599) (w 0xe40e14a8f8b9e 0x2a6600c8a988387 0x287a54dc0191535 0x1bdc0064a1f8bba)) (q (w 0x1bee37d800c8def 0x16a006c6ff0019 0x1c5c02d46ff8e32 0x16e38e805a8e2f) (w 0x1ea38cc72500f5 0x1d5c0c7407b8e4e 0x63e3aa818e8e3b 0xefa126c7710499))) (q (q (w 0x1f0425643bf8f4e 0x1c9e3e184ac8e4b 0x1a7a256c7bf0959 0x203c34f4755902a) (w 0x1dc6409869e8eaf 0x1a7a3d3c8170d3d 0x20340c7469f9032 0x936406824c831f)) (q (w 0x1f7a3dfc7ef0fb1 0x1fbc1df47c18fde 0x1d163d28744877f 0x1c723ccc7a50f31) (w 0x20cc3ab471d8f4a 0x1e4e41387928eaf 0x20423d2c8270fb9 0x20743b847c3904e)))) (q (q (q (w 0x1d9e40f87668ee3 0x12b23cec81f0f39 0x208439644ad903e 0x1d6641087588e5b) (w 0x1eda3b4c8210ed1 0x206c38847b79042 0x1cbe40d872e8e23 0x1bda39bc81b0e6d)) (q (w 0x206c39246f79036 0x1bee40586fa8e4b 0x1c6237fc80b0dfd 0x1f9403d47199016) (w 0x363d1800c80f7 0x8202dc7a300b5 0x21c010403f807e 0xf601e8020810f))) (q (q (w 0x82020c0410041 0x20c01040438086 0x21604280208107 0x823d1c8ad0041) (w 0x224401047d9913a 0x1f7e45a80208fbb 0x823f2c88d0041 0x228401047ef912a)) (q (w 0x203645c80209017 0x82407c8c50041 0x22c40104811917a 0x205646080209027) (w 0x8240bc8990041 0x22a40104819914a 0x5600a808e8043 0x23a00bc017011d))))))) (q (q (q (q (q (q (w 0x211404740198032 0x24401a8048811f 0x136016804c8093 0xf2025c02d0095) (w 0x2134047403d805a 0x1d3e1bb874e811f 0x1f623d1c8710f45 0x21543ee47d990c2)) (q (w 0x1f7e43c87de8fbb 0x1fba3f2c8510fc9 0x219440547ef90b2 0x203643e880c9017) (w 0x2042407c889101d 0x21d440948119102 0x205644288149027 0x206240bc85d102d))) (q (q (w 0x21b4010481990d2 0x206e2eb8a988043 0x18da40ec5d71535 0x6ca40fc62f0462) (w 0x208616282c3046e 0xb6a413c1a71441 0x10430344dd89ba 0x10417448338086)) (q (w 0x2462422c29d007e 0x21f64dc89a30a06 0x22363d185431025 0xb92448c22b0c61) (w 0x209c49c489581da 0x63e0c787869133 0x1ab23c3c5d70bfd 0x168244ec4b30bb6)))) (q (q (q (w 0x1662450c0870106 0x1ab22ccc59d0116 0xb122cec5dd051e 0x1682452c031005e) (w 0xdac37148a98112 0x20403e85a0915b 0x22d60b481309163 0x26b245cc63b1395)) (q (w 0x13d245ec9b70a86 0x86a460c043007e 0x18ba462c637103e 0x2d543184a9996aa) (w 0x97c0ce4a9b8432 0x58c0c1419d84b6 0x26f42a189b29663 0x2d8e31d895e96c3))) (q (q (w 0xb0a5b2c0dd09d1 0x2d9e35c80cb06ba 0x2c8a20dc41b0d21 0x150c4d74b698432) (w 0xb5a5b6c9b916d7 0x15844d94b6f8506 0x266a5b8c9bd134e 0x26725b9c5630ace)) (q (w 0x2dc45b989a90ade 0x251429f894296e3 0x14fc4954b73927e 0x14fc4d74b75924e) (w 0x2de64ca89b916ef 0x1c325bdc33f13e9 0x19e44db470d8182 0x15844c54b7d936a))))) (q (q (q (q (w 0x25025bfc98f131a 0x25145c0c9430ac2 0x2e162e389909707 0x1c4a5c3c60b1381) (w 0x2f419f86ef0a9a 0x2bd42e585cd0186 0x9f416787c30566 0x2e2e03c89589713)) (q (w 0x2e2441a8b8d915a 0x69c47388ab10de 0x1abc383849b0d5e 0x26a449589b11336) (w 0x2e225c7cb711366 0x229c471886b0e0e 0x2e4e29f899c9723 0x11941f9800d0f5d))) (q (q (w 0x1bfc3a943f38076 0xcf436b4b9582ee 0xb3c3838b9795ea 0x116c36947078d5e) (w 0x1b5a5ccca0f0796 0xa5c4228b9906c2 0xb9435486ab052a 0x34c4ad88458606)) (q (w 0x138427288ad07c6 0x1abc38387d3106a 0x26f44dd887511da 0x12745b88b930a7e) (w 0x1f0c41a4b99834e 0x244a5cec8ad1737 0x243a5cfc4ff09f6 0x2e7c4ce8ba18a0e)))) (q (q (q (w 0x1e44904b999732 0x2e6429f892c9747 0x21144aa4b8f971e 0x139445683e301a6) (w 0x23843e9883509c2 0x1abc4c684a310d2 0x1b5c1b18650908b 0x2e964c98b998da6)) (q (w 0x21143e18ba78b92 0x2634251886911c2 0x140c48648458d5e 0x262c4cb88451753) (w 0x2dc45c78999131e 0x1e449c484584fa 0x2dca5d5c8ad171f 0x14fc4b64845908a))) (q (q (w 0x21145d6c96f12d2 0x1c1a422cb790dd6 0x14fc4dd892d034e 0x14fc4de4707906a) (w 0x1c1e38386e3175f 0x1c1e383853f1289 0x20d45c482f51221 0x24ac4a186e3034e)) (q (w 0x26a443788ab11ce 0x1c1e24d87071366 0x69c24e8b911069 0x25044ce86e30d5e) (w 0x269c4d289291336 0x1dc2383cb710e0e 0x9f43578837174e 0x24fc4cb86e30946)))))) (q (q (q (q (q (w 0x2664434898d1316 0x1c1e5b8870711c2 0x2de25c8c27d0f85 0x2df2383cbad0e0e) (w 0xad25bec5c70b92 0x18e419e85f10992 0x282438586d30dae 0x2df4264c7550d3e)) (q (w 0x1b9c0d3827d16fb 0x26ec49689450d5e 0x3044814ba78936 0x2e9e29f8ba69763) (w 0x17244d586791359 0x1abc37384c90b8e 0x26c40d3827d0993 0x126c5d3892b1286))) (q (q (w 0x2e4e5c9899a974f 0x19e44c94ba7974e 0x2ece2e385c91322 0x1efc1c18a1d12a9) (w 0x9f43738bb30f4e 0x26344c5893f0946 0x2a244dd4a1d974e 0x26925d3c4f909f6)) (q (w 0x2e9e27c8ba71512 0x2e9c4c78ba91315 0x1e8a50ecb79143a 0x23a400c8015002e) (w 0x1b9c0d38b7c96f3 0x9f44dd892d0d5e 0x26c40d384c896fb 0x126c5be85611256)))) (q (q (q (w 0x13265c18b9304fa 0x26bc4dc85611345 0x2eb450e8b7f0992 0x132642283670e0e) (w 0x20d452288ad12b5 0x2e644db85c90f86 0x21d4476894504fa 0x1c1e35889bd1376)) (q (w 0x25604a80930b5d 0x257c42e88d51731 0x1724358807906d6 0x24045cc89ca908b) (w 0x1ac442289cb9112 0x1e44b148458b92 0x27445bec36b143b 0x312422c6b1108a))) (q (q (w 0xad457a80a105ea 0x15142a08713067e 0x1c6438f873104fa 0xec1b686df08d6) (w 0x1c5a5bfc157012a 0xacc062833f0e5e 0xbbc38280df15ea 0x15142a0807912ca)) (q (w 0x1f9c0d3827d0946 0x13943f38b7f01bf 0x1dd43df8835012a 0x1e9c3e18af90fd2) (w 0x1ac426088450eae 0x21160d3827d0946 0x245c46488511731 0x1bcc39a80e296ff))))) (q (q (q (q (w 0x28417782f5022e 0xcf415a8af50642 0x139401d87e70dae 0x1de43c0879309c2) (w 0x1ac453d8837106a 0x172c0d3827d0946 0x19243694b838b9a 0x1ac45c189ca9727)) (q (w 0x2dec57a4b838b92 0x13945bdc2f501ae 0x20dc3bc87811236 0x23ec44189d114f6) (w 0x172c2e68b83117e 0x15042a281a70946 0x139437180de9707 0x1dd43df8835012a))) (q (q (w 0x1d5c3d387c30fd2 0x128c35884c11706 0x24c206fc84504fa 0x233435885c91732) (w 0x2154555484590aa 0x37e06f8935119a 0x21642e48b991291 0xdac5c74b8391a2)) (q (w 0xc0c1724b8f8d62 0xa0c0698939174f 0x1e043b884e504f2 0x2e0c5c78a7b106e) (w 0x1ac406f894f129a 0x1ac45bf40df8946 0xec3f38b7b0b92 0x150427084e5012a)))) (q (q (q (w 0x1de43c087ed0a8a 0x128c53d88371076 0x69c2e685cb06ce 0x21142e486b11396) (w 0x211603c89648fcf 0x1b8c358891d0e0a 0x1e9c3e187bf106a 0xd9c251827d0fce)) (q (w 0x197c100824c8fcf 0x1bdc391871704ca 0x36c49e83e507ce 0xb9c482851d0372) (w 0x2e6418189490d86 0x234442b88590d62 0x150406988cf1126 0xa0c14489390a8a))) (q (q (w 0x13842728279050e 0x20dc41c87810ee2 0x253c48f8a7b1706 0xd9c25186b10fce) (w 0x15045bd891a849b 0x13942e585cd0a8a 0x20dc3bc87810ee2 0x274413e81a714f6)) (q (w 0x22fc47d8883126a 0x37c1b3824d129a 0x2e6a06fc4a30e0e 0x1c0c06f424d8506) (w 0x1bec39840df8d62 0x6ec06e8341018a 0xb5c16c8af50566 0x29144ac836b05de))))))))) (q (q (q (q (q (q (q (q (w 0x1e143b884a5094e 0x17245c688370ef2 0x69c13e8b99135a 0x24ac47489431362) (w 0x26cc43788ab10e2 0x37e35884c101be 0x996456807912ad 0xcfc37b85410e2d)) (q (w 0xb5c57a81bb0682 0x29144ab836b05de 0x1e143b884ab0952 0x172413288370ef2) (w 0x69c13e8b991342 0x229c4cd8941133a 0x24a443588e511c6 0x37c43689a7134a))) (q (q (w 0x2aaa06fcb710d62 0x27ea132c8f91102 0x2732143c36f06da 0xc3c26480df04ca) (w 0x11c424b40df8b32 0xa2623f840484cb 0xb62255c8350dbd 0x22b450e44c986d6)) (q (w 0xcfc0d282ae8a83 0x23bc45989fa8a8b 0x2c3447c8aaa8df7 0x261425786b50a1e) (w 0x1c1e35a8a6d0c1e 0x37c3838a6f1399 0x1ad453689328e0f 0x1c1e06f8707126a)))) (q (q (q (w 0x25e23f3c6b51731 0x1afc28b886b8c1e 0x1724438c7c3093a 0x2e92474c83504fa) (w 0x2e22477c8e110d2 0x25447780c11116 0x20d434c86bf09f2 0xacc511883b0fda)) (q (w 0x21c441b877904fa 0x21c60d3883504fa 0x21c417a853f1219 0x183c4be487191d2) (w 0x23be35f851711d3 0x272e24f84a10ddd 0x23ba438c87111dd 0x2652438c8710ac6))) (q (q (w 0x21c643888ef96ee 0x21c643886af11dd 0x1abc456807912a9 0x14fc4ca48ef8a7e) (w 0x1abc5c648ef91de 0x25f2477c8ef135e 0x2a145bbca8714ce 0x69c17a82b30efa)) (q (w 0x169c2d584c51222 0x2dda5bdc56304fa 0xbd40608b890e7a 0x69c47388ab10de) (w 0x158c2d385ab1222 0x26344d786af16f6 0x21c643888ef0ac6 0x265c477c53f1361))))) (q (q (q (q (w 0x9f42a2487190e2 0x15442a689f88a8b 0x37c4388b7496ef 0x14fc4cc40df8e0e) (w 0x37e38380df1366 0x244a438c2f51225 0x21c413e82b30182 0x2e4c4db4b75834e)) (q (w 0x2dd43ba87570b92 0x2dd649686af04fa 0x26ea5bdc7991079 0x263c4d4849d16ea) (w 0x37c4dc870701be 0x29f206fc70716e6 0xbb403382b111b2 0x1b0c05c814708b6))) (q (q (w 0x2bdc2888b09099e 0x1c1e11d833d0d5e 0xf7c03383c3157d 0x134c26b851d08b6) (w 0x8ec25886af15ee 0x14ec05688b494fb 0x29f40a38067141e 0x8ec2588af7163a)) (q (w 0x22d635786d70da6 0x29f653d8b7b0641 0x22c455688d90222 0x1abc36b833d11ca) (w 0x2afe23c8afc9163 0x2c2438389d31575 0x8ec45a805f1162 0xc3c25886d70da6)))) (q (q (q (w 0x195202fc6af04fa 0x14da383c86911c2 0x22c636b86d31636 0x2432383c6af0e0d) (w 0x91407f49d385ea 0x17e02f87069577 0x17c48088b51331 0xb6450e405f861e)) (q (w 0x3e6358827d01f2 0x112c02d87e30ab9 0x112e44188fb0b5e 0x258a07cc0f91235) (w 0xd9c1b583ab0606 0xcfc225817301f2 0x2bd4159833d0682 0x20ec3bc87850fda))) (q (q (w 0x1c0c0d3827d106e 0x150449a89970d62 0x246a07cc9970d62 0x3e649a80f905ea) (w 0x3e42b38a6d1349 0x17c4cb89d10d62 0x2bd202fc0df0a56 0x23e432a40f9834e)) (q (w 0x265425886b515ee 0x1506051811a8897 0x157600c80150081 0x2732381c1630759) (w 0x17e06f805f0896 0x9f41a080c30561 0x1c1e24d87708897 0x23343f1c6af0ca9)))))) (q (q (q (q (q (w 0x126c2724a1d90aa 0x177410786309637 0x127c2e98770841f 0x2dce28b8424963b) (w 0x30435788510ca9 0x1abc36b4b758566 0x2dec19e80f896f7 0x287436f88370ef2)) (q (w 0x2dfe0a882d881f3 0x2e5a5c1c1a71439 0x2e2635788370ef2 0x2e5a5c6c6af0da5) (w 0x17244d04b8f8d5e 0x22c424c84b70eae 0x2e343578a910ca2 0x22c603c885c8ca3))) (q (q (w 0x9f45c787750ca2 0x1b844f488d90d5e 0x157c2b38b831712 0x1de45ba40f981f2) (w 0x1952328c27d106e 0x194445686af1162 0x20dc3bc8af48ca3 0x236436b86e3067a)) (q (w 0x2a4a328c6af0ca2 0x1abc3f1886d14ce 0x69c3288567156e 0x1b0207cca1d01f2) (w 0x3e417686518d5e 0x22c65bb89e281f3 0x24621dcc3b90f85 0x287615988d98182)))) (q (q (q (w 0x2a4613e88370ef2 0x1b6432f8649138d 0x2bd45bb833d13c6 0x23dc45d887f0a8a) (w 0xcfc12289fa956f 0x1dd451d8321064a 0x153429b8111156e 0x22ec43f827d0aa2)) (q (w 0x9f450e4ab791ee 0x268c25b8ab6943b 0x29ec2af85690ad6 0x69c54886e30dc2) (w 0x2dd62838918956f 0x10dc1b086490db1 0x44419181ff138e 0x22c419f85370a6a))) (q (q (w 0x12dc50e87751476 0x157c2b485671346 0x23e4440887f04fa 0x271a5c1c8f71176) (w 0x178c3ab4b898b92 0x7f419145e38996 0x127c250811b0dee 0x22c402c833f0bc6)) (q (w 0x1c8c43f827d11b2 0x23dc45d89e301fa 0x1dd43be8a4b1476 0x1660d3852b143a) (w 0x18bc21b83610db1 0x27044e386490baa 0x196402c87410cba 0x69c5488b830dbe))))) (q (q (q (q (w 0xdb45ba88f91102 0x3e44998ab706de 0x3f61e884ca80b3 0x7f60ed84030ab9) (w 0x3e42f1c2f51231 0x16607c893300b2 0x1abc48088890ca9 0x126c4d340f9939e)) (q (w 0x37c02c80f891b3 0x65410d405980be 0x258c5a788b081f3 0x1b842b5856900f2) (w 0x23ec45f8b7d0dc6 0x290c4f8833f1106 0x30413e82b30eea 0x2cac1d54a1d85ea))) (q (q (w 0x22c4181856908c2 0xdbc1b5836d12c6 0x220c47d88bf06ce 0x11c42489869523) (w 0x8fc12489c303d2 0x15a432c88b10cc6 0x1b8c37089a50ad6 0x28743508a9114f6)) (q (w 0x1df437c8a430fda 0x9f4159877b0eea 0x141c44188fb117e 0xcfc19e80c105ea) (w 0x11e42ae41e9834e 0x14ec29b81db02da 0xd9430581411386 0xeac1d7823504a2)))) (q (q (q (w 0xb94069810902e6 0x1e435186a505c6 0xd9c1b589630606 0xbd447e8885061e) (w 0x39e05380e6847f 0x261c069851709e5 0x12dc2d58a870212 0x29ec37189a50abe)) (q (w 0x1dd45218507047e 0x7a4158877d150a 0x30413e82f5139a 0x127c25086f28213) (w 0x2744084891a83d3 0x37c02f8059126a 0x21d43f189b880b3 0x16602c89bb11da))) (q (q (w 0x195202fc5671635 0x37e35788d110b2 0x252a084c5c91291 0x16602c894d01be) (w 0x209a06fc54f1371 0x926414823f8ef2 0xcfe2b987910e81 0x5e45438a970d8d)) (q (w 0x21cc32389f90ea2 0x1df4542830311d6 0x1be61a1827d0562 0x126c3ab85e70995) (w 0x1b3c2ab85590df2 0x1df43858a4b105e 0x244c06082b10eea 0x2ca4496827d0686))))))) (q (q (q (q (q (q (w 0x24b44ad88710606 0xdbc1b580df0a9e 0x2f408d45e780b2 0x1be613e844b0562) (w 0xc823c8c0c30569 0x208c3bc8a3b0df2 0x1dd23f1c27d1052 0x15141128885947e)) (q (w 0x155c2ac87131163 0x1c7c3a687e30d9e 0x1f8e13e83430e32 0x155c37c87470e25) (w 0x1e4c22585450642 0x1be641b88350ef2 0x9f41a187e308da 0x21cc457852b10e2))) (q (q (w 0x1e523f1c92d11d6 0x91418f8a1d847e 0x1b8251fc27d0686 0x9f41a18a3f0df2) (w 0x1f8c43888eb10e6 0xc8237cc92d0a56 0x9f41a18155143a 0x287611f88368fc7)) (q (w 0x21c43f18a878dc6 0x179c2a7892d0df2 0xbd448e45e780b2 0x179c2a789bc8df3) (w 0x5dc2d745e780b2 0x1fac3a889e308c2 0x191c4fc47e3906e 0x28c3a6811a9523)))) (q (q (q (w 0x9f42a282b10dfe 0x129c05384e4952f 0x15140d089f4956f 0x190436f4b2995ea) (w 0x278c3b78569040e 0x6844fc871b0646 0xd0c57a8545152e 0x15541b6836f04fa)) (q (w 0x2cae41b87950aa6 0x89419181111559 0x15a44f18b4f93f2 0xdbc13e83430abe) (w 0x2a43ab4b7586da 0x7e4191811b0bc2 0x1d044e085d50c62 0x27e437f89e30e9a))) (q (q (w 0xdb41b7852b04fa 0x1b7c32c87950c72 0x19044e38647106e 0xdbc4ca8b750dbe) (w 0x1b3c2a9855506da 0x1dd441b87950686 0x21fc45d852b1656 0x178612488f7047e)) (q (w 0x81c4538613158d 0x228c19187671612 0x2a5c0d087130172 0x2bd42a282b11656) (w 0xdb41b7827d1446 0x1b3c2aa88370f2a 0x2cae41485530686 0x278c486884f169d))))) (q (q (q (q (w 0x9f41a1855f0ad2 0x2a425a7c36d06de 0x154c1a186cf0aaa 0x2d3c3f1884f1523) (w 0x15543ca836d06de 0x20a42a983430d9e 0x39c5ab4b4f9116 0x27e411283230236)) (q (w 0x278c168874d0e72 0x15a42b385ab0e32 0xdb41b5836f04fa 0x114420b849681cf) (w 0x17fc346862f0d8e 0x117c3a089910baa 0x2a444f147198cb2 0x1c6239cc36d06de))) (q (q (w 0x1c664aa89930606 0x1a3428e8437092d 0x25742ea86bf0c5e 0x1c643588a4512be) (w 0x190439c845f0e82 0x18e41b6836b06de 0x1b7c32c83430d9e 0x94000810a92bf)) (q (w 0x39c4af4a91804e 0xd0c36785550a56 0x229a073ca910aa6 0x2e42d58b0909d2) (w 0xd4451810b021a 0x2d3c073803b006e 0x1dd43be8749150a 0x1e5441488371656)))) (q (q (q (w 0x185410340e78a56 0x154c5ca85ae8c2b 0x243a230c56908c2 0x8fc073495f8a22) (w 0x237c52288d281cf 0x1c62073c36b01ce 0xdbc39c864114f2 0x1b3c31c836d0e33)) (q (w 0xdac44586df0686 0xdac38c4739909e 0xd0c367863906da 0x408247198dbe) (w 0x2c22548c027004a 0x228c45381050172 0x2a4438c8037006a 0x16b454287390a06))) (q (q (w 0x20dc595877d0b4e 0x8fc27c852b1052 0x1b0a082c5e101ce 0x234c11fc3030d62) (w 0x39c27c810511be 0x13a2073c36b0bc2 0x1cc423580c50142 0xad44fc86ff13c6)) (q (w 0x16ba082c1a70c8e 0x1d444f18177090a 0x11ae32d89c082ef 0x1642f385e301cd) (w 0x27e423089e28b5b 0x28425384e488c3 0x17864e980e68143 0x5da082c5670209)))))) (q (q (q (q (q (w 0x1de43c081050b06 0x154c32389f90fc6 0x9f41a185550d9e 0x213c463836d06de) (w 0x28406241058ace 0x5dc0d2872d056a 0x1fb42a9855508c2 0x20b43bc87811486)) (q (w 0x159c08288291046 0x257c463884f1216 0x9f41a1875d0a3a 0x1ac4445836d06de) (w 0x2861b582f5120e 0x1ac405084f90d91 0x39c17685ad0bc2 0x24ca050c5e700b2))) (q (q (w 0x2844938921148a 0x22c2050c5e706d6 0x2a5c19040e784fa 0x20dc41a87790f26) (w 0x27e44f18a3f0dc2 0xd0c367855301ce 0x4162b4856b04fa 0xc7c37080bb1575)) (q (w 0x28ec52182b10642 0x41441488230ef2 0x15a42b5827d0686 0x1b8c486855502ef) (w 0x237c433852b143a 0xef437b41a59146 0x5440d084e909ca 0x2adc062811b056a)))) (q (q (q (w 0x6964e981a4877b 0x213a230c8bb0209 0x16ac23082d185a2 0x121a230c3430b4e) (w 0x121e2d7810d008e 0x14ac47b8461150d 0x1c47b817688c3 0x81c30c87710e4a)) (q (w 0x1d34397876d018a 0x9142b5811b0e96 0x1b8437181a10146 0xac4190831f14f6) (w 0x290c5118af50a8a 0x20a441187791476 0x14ac13e834308c2 0x43439f8794800f))) (q (q (w 0x1d3408d888b0642 0x1bfc0028037006a 0x154c2aa827d020a 0x15ac1a186cf01ce) (w 0x432002c5ab0b4e 0x231c05c80d30232 0x2444718b090f6a 0x9f41a182d1000a)) (q (w 0x16ac2d385670abe 0x53424380c4800b 0x1ef4397807702a2 0x2544fc8717152e) (w 0x2e405184d309f2 0x1fb451182b10642 0x20ec39f87790f26 0x143718837106a))))) (q (q (q (q (w 0xd0c367855301ce 0x924358855504fa 0x12c42958555000e 0x257c3614005834a) (w 0x1e2b389190d62 0x31208cc0171021 0x1cbc0d382b50146 0x53643f88f70e2e)) (q (w 0x1bfc397874d0779 0x257c04a884f0e2e 0x1ac444586c309f2 0x1b3c2a98225029a) (w 0x14ac13e83430aaa 0x1fb4190831f0e66 0x20ec3bc87810f26 0x1c3718837106a))) (q (q (w 0x69400282ed05ea 0x24ca002c27d0686 0x1e2b3892914de 0x46c5608075040d) (w 0x1c6c37f876f0e9a 0x8840c380a30aa6 0x2bd41588321063e 0x20d43bc87330f26)) (q (w 0x155400386e3106e 0x214c465827d0686 0x53600b87dc800f 0x1ac448182f11745) (w 0x1449380071266 0x179c29580590142 0x156c37f87e0800b 0x263c52289b8800f)))) (q (q (q (w 0x1e52050c36b12b6 0x4ec19082b10ef2 0x113c07380070272 0x39e13e83430d9e) (w 0x28c51f815501fd 0x1b84371846d026e 0x28ec52182b10642 0x39c41488230ef2)) (q (w 0x21cc457827d0686 0x24b4050887111d6 0x179c2958059000a 0x185c1df87a6800b) (w 0x28612182070c2a 0x1382073c153152d 0x1ec43c084130b52 0x28407383230f2a))) (q (q (w 0x11c59484a507ca 0xf3448e89890176 0x135c4d384f90a3a 0x2e43b78b0909a6) (w 0x151415881a10e36 0x230c443827d15ea 0x104a050c6b111fe 0x432073c48507ce)) (q (w 0x39a07fc157029e 0x2112073c9e30bd6 0x11c07f80e706d2 0x13e4541851d1312) (w 0x221c4fc891d14f2 0x266435888ff1186 0x1df43d98a850c8e 0x1b3c2a980a10ef6)))))))) (q (q (q (q (q (q (q (w 0x273c29583430aaa 0x9244cc89370962 0x1449b89bd00b2 0x29c08d40a18bce) (w 0x5d42a040a782a2 0x2624023810d0216 0x247453c84f90a3a 0x154c37f874d014e)) (q (w 0xc8418f86cf044a 0x1c2c51d8a85105e 0x273c41387750efa 0x1641a180a10aaa) (w 0x221c4de852b04fa 0x144cc893711fe 0x1449b86f90bce 0x2862a78b46800b))) (q (q (w 0x2dac35885431715 0x1b8a073c0a106d6 0x1c2c521882f020a 0x22ac47388270eea) (w 0x39c2aa854310de 0x263a073c00500b2 0x256c4dc8547148a 0x1b8a07fc9a906d6)) (q (w 0x28ec52183210a5a 0x26a407f88270eea 0x9f402c834301ce 0x150c49540e7800a) (w 0x16407380ff925a 0x150c48840e7800a 0x39c17a800500b2 0x3fc07382f51226)))) (q (q (q (w 0x145b0800500b2 0x5c3f7400580b2 0x39e46880150032 0x251207fc451092d) (w 0x191c36741058a9e 0x4e6002894a826f 0x25020a7c2830991 0x2eac358856714da)) (q (w 0x24fc09c86b1128a 0x1402c894f020a 0xdbc1b689e282eb 0x686522893e82ef) (w 0xd143678225063d 0x1974214861a834b 0x278c36682070ba6 0x6f419083250dde))) (q (q (w 0x36406a80a70376 0x241417982d916de 0x27e438987470ece 0x24e4141836b034a) (w 0x20042a985550342 0x20d43c287330f26 0x14ac09c8175106e 0x224c42b8945123e)) (q (w 0x1644a78105119e 0x150c4a14139800a 0x16400289450272 0x16609f84d6800b) (w 0x4e609f80ad0199 0x18020bac1d705c5 0x5a429d41a183ba 0x9262008786834b))))) (q (q (q (q (w 0xa54168c5dd0d59 0xdb61b58a0486d3 0x13820d2c1a50a69 0x129427043bd8936) (w 0xe00182b0877f 0x1852209c2f51561 0x143c267418d831a 0xf941df4429895e)) (q (w 0xf963888716877f 0x11861e1845307bd 0x1392242c1bf16dd 0xa540ba40e381c6) (w 0x121e307891e82eb 0x183c49e44c9927a 0x150628989e68a5b 0x1e422a2c0c10995))) (q (q (w 0x1f0a2adc27d0682 0x1a8c27845838b9e 0x16a625784d28b4f 0x16ae04c809d0b85) (w 0xbc01984d910d1 0x16be28f86be8b5b 0x249a169c2d30aed 0x292c3d345778936)) (q (w 0x131c07145e18996 0x1b1a071c49b017a 0x30408544c78606 0x61c11082068bc7) (w 0x185605580cc8bcf 0x8fa30cc4930b85 0x11f4423423f8a36 0x123c51446c989ea)))) (q (q (q (w 0xbc01984d88d9b 0x1c4633386008df3 0x1c6600b8019007d 0x16e2214c3dd0851) (w 0x1aa446247258abe 0x2ec14082b08e5b 0x75418281f28e5f 0xb6412382da8e73)) (q (w 0x11a40ad89e28edb 0x1ec60b280f08f23 0x1e4601d89f90f21 0x1ece2e6827f0f85) (w 0x2bca09bc347026d 0x68c4f947bd8baa 0x1f8e35185368fc3 0x23b400b80151025))) (q (q (w 0x20b63528a5a8fdb 0x812417c44707a9 0xcea120c2410312 0x1e0a117c335045e) (w 0x213e16c88459406 0x2714433c60b126d 0x22c624a85c2910f 0x108a462c3c10819)) (q (w 0x1f3426548d1892a 0x1f3624d84ff0182 0x257e16d8ae30995 0x151624d84ff0a89) (w 0x195a4f3c78b0d3d 0x16a24f9c06300c2 0x22d43d145a98a1a 0x1c1458d84a31032)))))) (q (q (q (q (q (w 0x37416c87890f7e 0x21340098011001e 0xd7c1aa829c8f13 0x1f7214ec011001e) (w 0xa7436b484d9526 0x22d623c853a853b 0xa763528a390539 0xa74501c54f1029)) (q (w 0x21a400780110026 0x21d435286ab15ee 0xf4c1e789f4853b 0x287630487de93eb) (w 0x23a511c37d0dd5 0x69c3ee4a298cea 0x30437887049477 0x205a378c49b09fe))) (q (q (w 0x4c35282f100f2 0x28fe428800f0022 0x1f941798acd10a9 0x28fc42c828b10ba) (w 0x28fe00780110026 0x2c323afc3090ebd 0x296e35586a50a36 0x1c2c1868a3b0565)) (q (w 0x21941e884cb0f9e 0x30435f86c10a3e 0x1d7c3f787e509fe 0x28fc52d88690936) (w 0x44007886d053a 0xa7613c86a50026 0x23a3afc27703ed 0x1ba42cb8595070a)))) (q (q (q (w 0x2a4c18688549477 0x1a9435f86c10a2e 0x1734377429d853a 0x19cc0ef4a3f8b96) (w 0x2a2a52dc5ff0c06 0x19dc5144a838a2a 0x5bc0b483369453 0x3c14e8810950f)) (q (w 0x1d7a14ec0130022 0x21223afc02d0062 0x2bdc40c4a918cce 0x4c008800f0a9e) (w 0x2a5e10b86309527 0xba2558c1a9055d 0x98a55bc1d106fe 0x2d2a55dc1d304d6))) (q (q (w 0xd3c1994ae386de 0x1e8c251886c95e7 0x2c3618482c495ef 0xbb417788a510b1) (w 0xd7c16348a5853a 0x2ca614e802f0062 0x3c2c9859715ed 0x1baa57bc0130022)) (q (w 0x28a457b8b2b870e 0xbc0188b0c95ef 0x19bc43c402f853a 0xc340f9429d837e) (w 0xb6c0dc829d10aa 0xbc3f7827b05e2 0x4c008800f0062 0x205214ec0dd005a))))) (q (q (q (q (w 0x1e2c14e86af111a 0x1f9428187050fb6 0x164c2cb887510da 0x3c375855f0b12) (w 0xa761c380130022 0xcea586c5890dd5 0xa744084b478c56 0x3c42e8a2915ee)) (q (w 0x14f214ec0130022 0xd2a514c12d168e 0x1b9a1a5c6ff0f36 0x140c3c44af7853a) (w 0x23c2c3887510a2 0xd9c1be8385070e 0x28ec436855f0dd2 0x4c59487ef04f6))) (q (q (w 0x444088011001e 0xa7457b800f0026 0x14fc43a478990ba 0x23c2c885870f46) (w 0x1ba44348385070e 0x4400787890d6a 0x1e2614e8af70026 0x4400786af1021)) (q (w 0x293c42a4a3b8026 0x1e2451d8881114a 0xa74374478990ba 0x10b61da842c853b) (w 0x2232452c6570d19 0x4c00885910b0e 0xe141c3808f001e 0x2bdc3c48815053a)))) (q (q (q (w 0xa760098011001e 0x153c40c86b11021 0x3c009801110ea 0x2a4c25888188f13) (w 0x4c008800f0a9e 0x28ee1788850911b 0x150c3d187891119 0x4c008800f10ea)) (q (w 0x1e0c16788268f13 0x289c43680dd05b2 0x3c3ee8a3b0506 0x23a446c0130022) (w 0x216c30085850ce6 0x6fc010887909e6 0xb5c06980dd0372 0x209c3ba89f105b2))) (q (q (w 0xa0c44686a10d46 0xc343ee87e51476 0x1b1c0098011001e 0x213a047c88906d6) (w 0x21a43f280dd0182 0x23c28a851b10da 0xa0c0098011001e 0x28ec1a1888906d6)) (q (w 0x4c008800f1022 0x2204359802e811f 0x21743c4808f10b2 0x16b2017c861053a) (w 0x4400788190a36 0x2112047c6af0026 0x30436b82d9067a 0x145443687e501ba))))))) (q (q (q (q (q (w 0xa0c51d808f1512 0x2ca43f7886106d6 0x4400780130d5e 0x16b65278004811f) (w 0x22240478b2910c2 0x2054357885d053a 0x3c0088013005e 0x440078810805f)) (q (w 0x1e6a017c02f0026 0x135a047c34d0dfe 0x144c212434d8962 0xce019802d092a) (w 0x3661b980d905b1 0xdcc16c81590dc5 0xdce32e871e82b3 0x199c3c4c1df0c01))) (q (q (w 0xc343af479b842e 0x213e30588550ebf 0xb32001c0030d9d 0x8443a87a30a2a) (w 0x34c06e854f0a8e 0x3c3ba89f105b6 0x11b23d1c0130022 0x1d4c4f1817905aa)) (q (w 0x153c2ab86ff13f2 0x4dc00181bd0692 0x212c42180230f46 0x20a43be8a851486) (w 0x1dd44f880d90ef2 0xbc406081a70566 0x1e6c318402384f6 0x18ec40686670baa)))) (q (q (q (w 0x1d7c3ee80230c72 0xa74444884f10f2 0xbc440831d0fde 0x4400780130062) (w 0x2d02011c85110ba 0x142442841bd87d2 0x141c0198874853b 0x4414e880b0fca)) (q (w 0x2142019c013001e 0x8c019886d09fe 0x14743af884c8047 0x3c00986b10df2) (w 0x220401188190022 0x8e008800f0026 0x2dea019c5151511 0x8c40a829d86aa))) (q (q (w 0x44007802f1102 0x85c31b40238026 0xb5612b8630805f 0x1812236c60f0fb9) (w 0x13fc38246f983a6 0xa1425087c28ea7 0x14d4240862e850b 0x1e6e24d84e68ebf)) (q (w 0x8c01680310e71 0x10f4335862e805b 0x128c2b084e48063 0x210e3588a548f47) (w 0x1392425c48f0d19 0x196c370484d8ade 0x3c0168a1c909f 0x220423680130022))))) (q (q (q (q (w 0x21940098011001e 0x11b6251884c805b 0xeba16ac25f05a9 0x1944408484d84a2) (w 0x4c008800f102a 0x21a42a7887490a3 0x2044363851d0a3e 0xb40098011001e)) (q (w 0xb540f0402d90a2 0x214607782ea85ab 0x204242ac40709ed 0x4c008800f0606) (w 0x16fa007c02d0046 0x59407940118d0a 0x175433e8a968027 0xb628f86c68047))) (q (q (w 0xaca408c30105d1 0x139242cc1a304fe 0x107a234c4e708d2 0xf3c3f0485d892a) (w 0x15bc36f43d387a6 0x218622d83de8fc3 0x19a432c00f13fd 0x3c5094067801e)) (q (w 0x1956007865490d3 0x2aaa1b0c00f06c1 0x3c1c6486d801e 0x21d60078b12871b) (w 0x2c8a43cc00f16a9 0x3c4194881801e 0x10e00780429067 0x102444c00f1181)))) (q (q (w 0x3c0434041801e 0xfe007803e810f 0x2a62041c00f0105 0x3c450488d801e) (w 0x21600780849143 0x2a6a460c00f16d1 0x3c2ae49ff801e 0x7f600781fc8abb)) (q (w 0x1c623f3c00f0fcd 0x2bc43a400f801e 0x12144b54719858a 0x37448a4485933e) (w 0x121416b82d9037e 0x6400a87e485b3 0x3f2c8c9002e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1677910021),(1,0x1f40d803c01c00d4064014),(2,0xfe07002d015003b),(3,0x3001680a804c0160070020004),(6,0x332042011004800c004),(7,0x19c0ae04f025c124090),(8,0xef07683841bc0a0),(9,0x6b026c12e092),(10,0xce0570278126090),(11,0xce057028c13c090),(12,0xce06182b813c090),(16,0xd60610288124056),(17,0xec075839c1760af),(22,0x7c83841920b8),(23,0x1dc0eb07103281760af),(24,0xec07583881b60cf),(25,0x7e83e41c20d7),(30,0x610288124089),(31,0x61028812e092),(32,0x61029c144092),(33,0x638308144092),(36,0x840120050009),(37,11275468937),(38,13422952585),(42,0x5d82e016e096),(43,0x1e80d806a834819a0c3),(44,0x1e80d5069031013a09b),(45,0x33204c0160070020004),(46,0x1f20ea06c82440ae014),(47,0x5580fe06102c015c0aa016),(51,0x6602b0138090),(60,16712106167),(61,0x32a04e0170078020006),(65,0x61028813e092),(66,0x6102bc144092),(67,0x678308144092),(71,0x3e013007a03a0160070020004),(74,0x16003081780b0011),(75,0xf9073835c192091),(80,0x6d03500fa061),(83,0x11a02d0070036017),(98,0x22805400e006002a012),(102,98966516703378),(103,0x6a027012a092),(104,0x6a02d0138095),(108,0x4d80fe03801b80c803e019),(111,0x7c03800fa055),(112,0x9b019c0ae04e02100f8070037019004000c004),(113,0x2ac11602f015c0aa03601a8078030015),(114,0x22c05600f006002e012),(115,0xce05a02b813c034),(120,0x5b027812e092),(121,0x6b027812e092),(122,0x6b02d812e092),(123,0x6b02d813c097),(124,0xba05702b01560a7),(126,0x2a805802a8148092014),(127,0xe006883381960c8),(128,0x7f82dc16a096),(130,0xe005a01f40aa034),(132,0x7502d00c6034),(140,0x3e019c0c20570278124090),(155,0xbe01f406a02d),(156,12080865429),(166,0x67030815c0a804f0248120028),(167,0x26c07f01d80e006e016),(172,0x5f826c07f01c00dc06401f),(186,0xbe05c02dc15e0a3),(187,0x6200fe04e01f80ec020006),(188,0x120030008403c01c),(193,0x70028413c09c),(198,0x25406d03180b805802b),(199,0x4dc0c40320150098048023),(203,0xbe05e02ec14e0a3),(206,0x1de0e205902bc1480a3),(208,0xee073838816e0af),(210,0x6d834819409f),(213,0x24803401600a004a022),(217,94569275629730),(218,98967590576290),(219,98967590600869),(222,0x6702f01600ae04901b80d404c019),(225,0x67027010806e02700f0048020004),(226,0x24c03601700a004e022),(227,0x24c06601700a004e022),(228,16980582583),(239,0xb605702a014e0a2),(240,0xe605702a014e0a2),(241,0xe605b02b814e0a2),(244,0x312055029808800c004),(245,0xbe05e02ec16a09a),(254,0x73835c18e0b7057029c13c090),(263,0xee07603ac15a0a3),(279,0xbe05d82c815a09a),(287,0x7c83841aa0b7),(288,0x12a01d00b0056027),(292,0x77039c1ae0c3),(294,0x17f0310148076037),(306,0xe006883301900c7),(307,0xeb06d835c19e09a),(322,0x1a1031015406e013),(323,0xfe04e02600fc07602c00e004000c004),(324,0xef06b032018e0c2),(334,16980582587),(342,0x33204e0170078020006),(358,0xe106d83601ae096),(359,3416373),(360,0xf407583481640a3),(361,0x6002f81680ac04e0170078020006),(362,0x3b01d60e607102a014e0a2),(364,0x136073035817403e01c00dc064029),(383,16711606453),(395,0xbe05e02d41520a0),(396,0x7c83541920b8),(398,0x7c82ec16a0a4),(415,0x1fc0ce05802b814809e046),(421,0x2600f40740340160070020004),(422,0xf406d8354188094),(432,0x7e833017a090),(436,0xf4075834816e0a3),(438,0x9b01fc0ae03b01c00dc064019),(441,0xc281fc0de06b0170078020006),(454,0x7e83b4138090),(467,0x5e02d41520a0),(476,0x1a10290114086032),(478,0x2ac05e02c015c0aa046),(479,0x2ac05e02c015c092043),(489,0x5502280d404a01c009004000c004),(490,0x288054026012008a042),(495,0x66032018a0c2),(496,0x6a033018a0c2),(498,0x21204c0160070020004),(504,0x28c056027012008e042),(505,0x33012c0900470210088024004),(514,0xd6067032018e0c2),(515,0xe6067032018e0c2),(516,0xe606b032018e0c2),(517,0xe606b03381900c7),(518,0xe606b033818e0c2),(521,0x4d00aa03c01a80c8052019),(525,0x1dc0ec06c832418a0b0),(532,0xf406b835419a0c9),(534,0x29405a0270130096045),(548,0x16a0a501b80d606202d013808402a),(549,0x26805501d80e006a01d),(556,15973589168),(560,13624737989),(561,0x2700fc0740360170078020006),(564,0x2ac05802b814809e016),(565,0xf807301fc0de06b),(566,0x2ac07f02d81600ae016),(578,0x136073035817405601f00e006e029),(579,98967321387060),(587,0xe006883381980c8),(597,0xd001fc0dc05e),(598,0x6140b405602a014c084012),(611,16711876791),(612,0x6402d0150034),(622,0x9b015c0a604701c00dc064026),(662,0x6402d0068029),(672,0x1ce0e106f035c1a40c9),(674,0x2a805702a811006a019),(685,0x26805501d80d404801d),(686,0x19c0ae053828813c090),(694,0xe706b8354192096),(699,0xd4054015c0a6028),(705,0x1a1035819c0a4032),(716,0xfe070037c1b40d6),(718,0xf4075834816a0a3),(723,0xf506f03601ae0c6),(724,0xf4070835c1aa094),(725,15101264017),(726,0x1fc0f907a038016803b),(727,0x7c83d01c20c9),(751,0x7503981c6093),(752,0x1880b00550290110064014),(753,0x8c01600aa03801a806402c008),(755,0x12a03500b8056025),(778,98966516719765),(780,0x70836019a0a0),(800,0xbe01fc0fa06f035818406a02e00f004000c004),(808,16980582584),(810,16980541584),(847,0xd801880a4032),(859,0x7e83b01780b5),(868,0x73037c1b00d7069032018a096),(870,0x7083601ae0cf),(874,0x7e83d01d60bc),(887,0x30a042011004800c004),(888,0x5e02b815407803801b80d4064019),(889,0x312042011004800c004),(890,0x7e834019a0b0),(891,0x31a042011004800c004),(892,0xee073831815e0a9),(893,0xe6033013809802e0160078038004),(894,16711950549),(895,0x32204c0160070020004),(896,0x5f02d41520a0),(897,0xdf05f02f016009f),(898,0x5580bc05802b814806e019),(899,0x1a5031015c0aa032),(900,0x4e80fa03e01d80d406401a),(901,3547445),(902,0x4d00aa03801a80c8052019),(904,0x75839c1c40a6),(905,0x30804c0160070020004),(906,0x6a02ec152054),(907,0x31804c0160070020004),(908,0x3d01a80d305c02d41640a4),(909,0x32a04c0160070020004),(910,0x6c40c40320150098048023),(911,0x30a04e0170078020006),(912,16980541627),(913,0x31804e0170078020006),(914,0x7083601a005f),(915,0x6600b405602a014c084012),(916,2072757),(918,0x3b81d60ca05d02cc15c0a2),(919,0x26803c01c00d4032013),(921,3416445),(923,3252503),(924,0x1f20e705b82a4148088),(927,3449113),(928,0x17e03f819c0bc04f),(929,0x4d80ae03e01b80d4064019),(930,3547417),(931,3186971),(932,3383639),(935,0x7e82ec16e09a),(937,0x5580bc05702a814806e019),(938,0xd401880a4032),(939,0xce81880a4032),(940,3219749),(942,0x7c83d01b00b7),(943,0x3b01d60e206d834819e0ca),(945,0x17e05f81fc0c2057),(946,0x17e06802c00fe05e),(947,3186987),(948,3219755),(950,0x26c03801b80c805e016),(952,0xd281880a4032),(953,0x5500b005702a811006a019),(955,0x19d06802c00fe05e),(956,3449141),(959,0x1b60be05d82c8154093),(960,3449175),(962,3449143),(963,0x77039c18c0c3),(964,0x3b81ce0e205b02b81500a2),(965,3547447),(968,0x5f026011c07e02e0160070020004),(969,3416379),(972,3547451),(973,0x2ac05802b815408c016),(974,3187007),(976,17114685662),(977,0x2ac06102d81600ae016),(978,3416411),(979,0xd601880a4032),(980,2711877),(981,3219781),(984,0x5b026c12e092),(985,0xd0814806a023),(986,0xf906f035c1aa096),(987,3219787),(990,15772475590),(991,3514711),(992,3514715),(993,0xd081880a4032),(995,3416421),(996,3449173),(997,0x3601880b00550290110048014),(998,0x2b815408803c01c00d4064019),(1000,3137917),(1002,0x3101780b005702900ec06e019),(1004,0xc205d028812403a),(1006,0xc20540288124028),(1007,0xe60610288124066),(1008,0x17e03f81b80b6057),(1009,0x7a83781b609a),(1010,0x6702b813c018),(1011,0x7e83ac1aa090),(1014,0x1c00ce06102b813c060),(1015,0xc205a0288124034),(1017,0x2fc07f030815c076037),(1018,3449189),(1019,0x1e80eb07383481760b5),(1021,3449191),(1022,3481959),(1023,0x2fa06e03601ac0c402a),(1024,3416427),(1026,3481963),(1029,0xc80610288124048),(1030,0xea061028812406a),(1031,0xfe061028812407e),(1032,0xbe05b82a414c096),(1033,0xe00610288124060),(1034,0xfc061028812407c),(1035,0xc205b0288124036),(1036,0xd40610288124054),(1037,0xe706b830c16c0a8),(1038,0x1ce0de06b830c150090),(1039,0xee07583881940ad),(1040,0x3d01700b505902a0144094),(1042,17114652862),(1043,0x26807d01d80e006a029),(1046,0x7e83b01760b3),(1047,0x288054025812008a042),(1048,2810167),(1049,0x1dc0e70710308144092),(1056,0xe705b82d4152096),(1057,0x7c83841aa0b8),(1058,0x26e03c01c00d4064014),(1059,0xe6067032018e0c5),(1060,0xee07383881ae0c9),(1061,0x7703b01c20cf),(1062,0xbe05c02bc14e0a0),(1063,0x17e03f81ac0ce03e),(1064,0x1ae0be05b82c814c09f),(1066,0x7303781ae0d20670320184096),(1068,0x13401c00d4046014),(1069,0x7383881ae0cf),(1070,0xe10648318188088),(1071,0xb805682a4148088),(1072,0x76832018a0c2),(1074,0x3b81d60e205e82a8138090),(1075,0x7f02a00fc067),(1076,0xed06582ac138090),(1077,0x6a03200a8029),(1078,16980287632),(1080,0xe003000e406a029),(1082,0x3d01a80b805a82c8148092),(1084,0x7683ac138090),(1086,0x7c03801ac059),(1088,0x7703ac1c40be05d82c8154090),(1090,0x26a03e01e00ec06402a),(1091,0x7f039815007e),(1092,0x1b00d70690308144092),(1094,0x1dc0eb0710328138090),(1096,0x1dc0ec07583881620ad),(1098,0x1ae0be05c02dc164093),(1100,0x9a02d816807d01d80e006c029),(1102,0xf407583541860b2),(1104,0x3f81c00df06b0308144092),(1106,0x1f80ee07503401980ac),(1108,0x1fc0e006f835819c0af),(1110,0x17e03f8178076037),(1112,0x7083601920a0),(1114,0xdf06d834819e09a),(1116,0xfe07501f80fa06d),(1118,0xea07003680fa06a),(1120,0x7703ac1c40be05d82c8146090),(1122,0xe606b033818e0c5),(1128,0xe106c032418c088),(1132,0xfe06b01f80aa053),(1140,0x6d03200b4029),(1143,0xfc06d01f00c2055),(1199,0xb00550290110070037019009802c014),(1253,0x30a055029808800c004),(1257,0xd402a00e406a029),(1258,0xf807003581a8059),(1259,0xe706302dc1660a9),(1260,0x1ce0e206b832416e0a9),(1261,0xe707103181520a3),(1262,0x7c835c1aa0b8),(1263,0xee07603ac18a0c3),(1264,15839396015),(1265,0x31004e0170078020006),(1266,0x4e02100b804401e009004000c004),(1267,0x9b81880a4032),(1268,0x17e03f81b8076037),(1269,0x5f02ec16a09a),(1270,0xff075836c1a40cf),(1271,0x5f02f01700a9),(1272,3383607),(1273,0x7e03b41d409d),(1274,0x5502280b004401c009004000c004),(1275,0x3b01d60de06d830c1760b3),(1276,0x31204c0160070020004),(1277,0x4e02600b805801e00e004000c004),(1278,0x38817e0b205782a81480a3),(1279,0x3b81d60e205d828c138090),(1280,0xf4075839c1a40b2),(1281,0x1f80c205102480c2055),(1282,0x4d80ae03e01c00dc064019),(1283,0xe0054018006a025),(1284,3481957),(1285,0xde06d8348176093),(1286,17114579151),(1287,0x7e83d019a0cb),(1288,17114292399),(1290,0x16a03701ac09402a),(1291,0xef06382fc13c090),(1292,0x16a03e81b80d604a),(1293,0x75839c1940aa),(1295,0xee07583281760a3),(1296,0x26807d01d80e006a024),(1297,17114579131),(1298,0x1f20e706b832414c096),(1299,0x7c83d01c20d7),(1300,0xef07583781b60d205f02ec16409f),(1301,0x7e83e416a091),(1302,17114652817),(1303,0xd706a832418c096),(1304,0x7f839c1bc0cf),(1305,0xce05f829c13c090),(1306,0xe7071035c1920a6),(1307,16712106165),(1308,16711606451),(1310,3137879),(1311,0x185031804800c004),(1312,0xee073838819e0c9),(1313,3383679),(1314,16711852215),(1315,3416405),(1316,0xde06c035c1aa0c6),(1317,3514709),(1318,0x68033c18e0b0),(1319,16712106153),(1320,0x5c02a414c088),(1321,0x7c82a414c088),(1323,0xce81fc0dc03e),(1324,17114579127),(1325,0x1ce0e206302d81500a2),(1326,0x5f02dc16a096),(1327,16711876819),(1328,0x7f82ec16a09a),(1329,0xe105f02f016009d),(1330,0x7f833c1920b0),(1331,0x7c83d01ae0c9),(1332,2039989),(1333,13893198000),(1334,0x7c83d01ae0d5),(1335,16711868629),(1336,0x5e02c013e097),(1337,0x1bc0d70690344192096),(1338,13423149159),(1339,0x730320150066),(1340,16711876821),(1341,0x17e03f81840ae03e),(1342,0x3f81840ae03e01e00ec06401a),(1343,0xee073838816e0a9),(1344,15436677288),(1345,0x7c83841ae0b5),(1346,3514649),(1347,0xdf05e02ec15409f),(1349,16711876789),(1350,0x1e80d806a834819a0c9),(1351,0x2cc07f035819c08c026),(1352,0xeb07383881ae0c9),(1354,0x7383401600af),(1358,0xbe05b82c81520a6),(1359,15503581347),(1360,0x1ce0b805b82c0152088),(1361,0xe705b82c0152088),(1362,0x5b02cc13c097),(1363,0x4d01600a001a80c8048014),(1364,16980287676),(1366,0x6f036c1aa09a),(1367,14228742341),(1368,0x26803c01c00d406402d),(1369,0x5580ce05e02c015c0a4049),(1370,1949841),(1371,0xb805b82bc152096),(1372,1933457),(1373,0x1dc0e705f02bc1540a9),(1374,0x4d80ae03801b80c804c019),(1375,0x75037c1960c5),(1376,0xbe01f40d603c),(1377,0x6140ae053011004800c004),(1378,15704662053),(1379,0x17e03f81b80c2057),(1380,0x73831816e0a3),(1381,0x1dc0e7071031816e0a3),(1382,16711590057),(1383,0x1f20b705902a414c096),(1384,0x7c83d0122049),(1385,3137847),(1386,17114652894),(1387,0x4d00aa03801a80c8048019),(1388,0xf907a035c1920b8),(1389,0x3bc1d60e305f02ec16409a),(1390,0xea05702b01560a7),(1391,0xe706f035c1aa0c9),(1392,15436226633),(1393,0x17e03f818407601f),(1394,0x2ae03e01c00dc064016),(1395,0xee07383881520a3),(1396,0xec075839c1a00b0),(1397,0x3d01aa0bc05c02d4164093),(1398,11275477095),(1399,0xab81fc0dc05e),(1400,0xf407103481760b7),(1401,0xbe05d82d41640aa),(1402,0x26803c01d80e006a024),(1404,0x1880bc05802b814808c032),(1405,0xfd07682f412a090),(1406,0x7503381960c5),(1407,15705358435),(1408,0x6a03200ce054),(1409,0x1bc0d7069031817e09f),(1410,0x6b03200ce056),(1411,0xf806702b813c090),(1412,0x7c835c1aa094),(1413,0x5d02d806a033),(1414,0x7f838417c09f),(1415,0x7f834015e0a9),(1416,0xed070034419c0c8),(1418,0x5580ae052024811806e019),(1419,0x17e03f815c06e01f),(1420,0xf906b835417e09f),(1421,0x2ac05e02c015c0aa016),(1422,0x1a50358154086032),(1423,0x27407f01e00ec06e01a),(1424,0x1ce0be05c02dc1640a9),(1426,0x7703841920b0),(1427,0xda06a015c0a8053),(1429,17114579103),(1430,15033704603),(1431,0x1bc0d806b83481920c3),(1432,0x70037c14209c),(1433,0x1b00d70690324186096),(1434,0x1d60be05e02ec1640a3),(1435,0x17e03f81ac0ce05e),(1436,0x7c835c1920b8),(1437,0x7083781b00d704f0270136096),(1438,15839387824),(1439,0x7383880de047),(1440,0x2f01600ae04601b80d404c019),(1441,0xdf05f02e016009f),(1442,0xec07083641600a1),(1444,0x4d00fa03801a80c803a019),(1446,0x17e03f818406e01f),(1448,0xbe05e02e013a09b),(1449,0xed07502b81560a2),(1452,0x70837819a0a0),(1453,0x1be0be05e02ec16409f),(1454,0x17e03f81b806e02f),(1455,14966972592),(1457,0xea05b01f40da036),(1458,0x5580bc05802b811806e019),(1459,0xd505c02d416409d),(1462,0x7c03801b407d),(1463,0x26c03e01d80e006e026),(1464,0xfe07003681ac05f),(1465,0x1f20d70680324188088),(1467,0x31206102a80b0020004),(1468,0xda06702b813c05a),(1471,0x4d807c03801b80c803e01b),(1472,0x1b40d605a01840be034),(1474,0x7303500c6054),(1475,16644882473),(1476,16644915299),(1480,0x1a10310148076035),(1481,16980541675),(1486,0x1fc0c405e02900ec06e032),(1487,0x7001640ae055),(1488,0xd603081640ac055),(1491,0xf905f02dc164096),(1495,0xfe07001f80b6055),(1496,0xa802a80d4050015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456132,get4 s2456132 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456132 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d625888b51559 0xafe16486a5057d 0xa3439683c70bfd 0xa442ea828f1066) (w 0x1cb613b86968593 0x5c00a8019102d 0xe14374481791aa 0x165c59548d58d02)) (q (w 0xdd43ce87129427 0x18023cec343068e 0x14642dc4a1d83a6 0x14442674a3b892a) (w 0x20ea52ac4af0d62 0xc2c025483b8f82 0x8e44fe88808617 0x19a4fec5dd0c46))) (q (q (w 0x18d21acc35706b2 0x1a7426e4a898432 0x2a4e18286c089bb 0x109254bc2770d1d) (w 0x1ef2462c423118a 0x2cc3564a9987c6 0x65c0ef40b3816a 0x2a6e3e98704816b)) (q (w 0x1f0c555c7831409 0x2c4e28a85aa95ef 0xf7a591c3c510c1 0x15f45bc43c5878a) (w 0x2042a7854711da 0xb92594c07f00fa 0x1ddc3f84b478602 0x23d456285c90be2)))) (q (q (q (w 0x240431c809d0136 0xbd43e6477787a2 0x157c324877691eb 0x2ae404e80990b7e) (w 0x146c470851f11ba 0x28b45704ab98b56 0x16ac28f88dd1572 0x10fc29a4a2d91f2)) (q (w 0x239458988f89573 0x282e25f8a0a958b 0x1392570c3011641 0x1ab2589c0db0aea) (w 0x1ef43bb4b4b897a 0x237455988f10d2e 0x13841f188f90a3e 0x13fc04d88370f02))) (q (q (w 0x157c2d5849b1192 0x1b6c04e80990b7e 0x16fc2af8765158a 0x26e04e809b0132) (w 0x24045168b2911f9 0x27404c85bf0136 0x26e0ab84e48133 0x146c47c409d8dc6)) (q (w 0x26604c88e10b56 0x2aca0abc01b0261 0x101a2d5c4a30ade 0x25c4724765878e) (w 0x17e27d805e812f 0x23b23bbc30d15d9 0x1b02472c0990a9e 0x239447e86af0eee))))) (q (q (q (q (w 0x237402e80968eef 0x199c464860f0182 0x39c4668ab50d7e 0x2043578a2b149e) (w 0x1ddc478807f00fa 0x1742a788fc80bb 0x29e202ec09911da 0x174470807d8a3a)) (q (w 0x20600e80cc80ff 0x2b4204bc27b0e85 0x238403f88dd0d62 0x101202ec8f900ba) (w 0x27c45b7407f803e 0x9ec16d40998eea 0x1d0e1be86e8819b 0x18c23bbc1cd05c5))) (q (q (w 0x64c0d948c98432 0x137626e8704919b 0x1d0246ec3430d9d 0xbc415848e18ad2) (w 0xd0c00148e58182 0x23b600e81308007 0x23c62748a3d14f5 0xb8a47cc36b16dd)) (q (w 0xb6a47ec2fb0706 0x1d143e749018506 0x274402f89a48e8b 0x5c2ae47cf932e) (w 0x27c602e8a328abb 0x28ae49981d51381 0x28b64b186af12c1 0x5400c80171065)))) (q (q (q (w 0x2c4009483380ba 0x20ce52088328027 0x5c00a80190fbd 0x2c43d84a3380ba) (w 0x1d9623b87648f63 0x63207cc25701f1 0xed4417418d844a 0xed61808ab6844b)) (q (w 0x2872417c5dd1511 0xeec1f94a898ce6 0x1bee43b86fa87e7 0x12378c2f10de1) (w 0xa41e94ab58db6 0x38e06080e287a7 0x19a3cec3490f39 0x225255bc05d027e))) (q (q (w 0x9ec3784895852e 0x2ad614f8ab48de3 0x13ca2aec05d0ab9 0x97c2ae4ac581de) (w 0x2bb6305892895a3 0xf82594c16b142d 0x2d3e210842308ae 0x20525aac60b1269)) (q (w 0x17400b8019002a 0x161c2c48677102b 0x2d5e35786e90dd6 0x161c0b783851029) (w 0x18244c34b618d5e 0x21164228a0496d3 0x9841c386751029 0x1abc5ab8b610dce)))))) (q (q (q (q (q (w 0x2d861fc85a696af 0x3825b5c0971235 0x1a7c1f783ed0f16 0x38624d84fb15f2) (w 0x2dae34f878b16d5 0x1b9c2ca89a50936 0xe1c1c288150cea 0xd9c1c18a2d04f6)) (q (w 0x1acc4a686b1132e 0x23ba516c6af0b8e 0x120433b88150b26 0x265c51686e90dd6) (w 0x2d5c4dd89c30d62 0x85c44048ef8d5e 0x220602e86a50d42 0x26a2516c1d105c5))) (q (q (w 0x286050898f0a8e 0x3e02e8015001d 0x14d25abc0b10261 0x22644904b758d46) (w 0x2dee1fe85a69133 0x2df649d82831271 0x17025c1c53d1285 0x2e2e28f86c7073a)) (q (w 0x2e2c5c6c6091279 0x11d63388475128e 0x286421385471705 0x1a8c2e48755100a) (w 0x1abc4a686b1127e 0x18244a34b838d66 0x2e0c4a48667171f 0x1ac4359893f0936)))) (q (q (q (w 0x12545c54b838cb2 0x24ec1418b83127a 0x59c1c0837b1272 0x1acc130847501ce) (w 0x2e0e28f85b888eb 0x19cc5c74b8b892a 0x2e5e3388b8e972b 0x17040bf8b9501ce)) (q (w 0x9540fa8a80972b 0x2e5c0738ad10ce6 0x5fc2df4b99927a 0x1af40268b991737) (w 0x1acc5c5893d172a 0xc342434b9580ba 0x19cc073817f075e 0x2e3c3598b8b127a))) (q (q (w 0x11d45cb8b950d12 0x11d63598b8b127a 0x1a2621e843f0809 0x147c5cac30d0d8d) (w 0x182c49e891f172f 0x2e6635989470c12 0x2e8e19983151275 0x250c2bf867301cd)) (q (w 0x25342408b990a8e 0x1ac4359893f0d5e 0x2e962a389429733 0x1abc4a686b1127e) (w 0x12542964ba98d66 0x2a24128891f0d2a 0x11f45d4857f01ce 0x1acc35086010bfe))))) (q (q (q (q (w 0x12545c6452d9732 0x25342bf8ba49753 0x1acc358893f0d5e 0x2e962bd8ba49757) (w 0x9bc5d28bab01cd 0x1ac449f8ba90d2a 0x14b44a386af129a 0x39a296cb990d66)) (q (w 0x151c49f4b99870a 0x1acc357894d0d62 0xebc0a28864974b 0xb8c12b82510752) (w 0x1a8445689390606 0x1acc440893b0d4a 0x9bc3474ba980ba 0x24e43a989049757))) (q (q (w 0x19a5d6c49b0606 0x1a840a088650416 0x9a4033420b80ba 0x2eb41d583a90302) (w 0x14d421b820b00ba 0x14b45d289430a6e 0x1a8c35986b1127e 0x212105c8370f02)) (q (w 0x49c097806713fa 0x9a602e843f086e 0x1f0c19285cd040d 0xdfc3b789390506) (w 0x9a449d83450e36 0x96431886390d9e 0x1ccc3c9820b06ce 0x215c35286a1106a)))) (q (q (q (w 0x15642ab823d119e 0x44429a86af129a 0x14b45d289430a6e 0x1acc358893f0936) (w 0x2ea2105c6110d46 0x253c10586e306ce 0x82e359852d0dce 0x286432d8601128d)) (q (w 0x27c437188351002 0x1abc4a686a106ce 0x7e45d145cd8d66 0x2004560861f067a) (w 0x20dc41a87710e66 0x253431d85c90d4a 0x110a432c6b30d5e 0x18041e3825108b2))) (q (q (w 0x1b7c32d89470bfe 0x82c4a485cd10ca 0x2e944a18535084e 0x24fc24d86a30d42) (w 0x14b4373894f0d62 0x2e3a105c08d0d66 0x110c49e83c70bfe 0x94434a8459092a)) (q (w 0x1736359808d0d42 0x49c48f8869152d 0x14dc49d860b0666 0x20ac560833d0622) (w 0x286440188050ee2 0x18044a3865b109e 0x1a9435186a10b9a 0x250c358893f0936))))))) (q (q (q (q (q (q (w 0x1b9c4a7820b0ade 0x25344a485c90a5a 0x17421386b30d5e 0x2e0a105c6b3128a) (w 0xf1c22184050922 0x151c4a1853508ee 0x1a8432d89470bfe 0x2534358893f0d46)) (q (w 0x253c4a484db0d5e 0x1736359852d0dce 0x10c4043820d00cd 0xccc10580e70872) (w 0x24ec0968127025e 0x20ac560833d0622 0xd9c40188050ee2 0x126c35286e11432))) (q (q (w 0x1844373894f0b4a 0x14d421385370b92 0x1abc4a685471286 0x14b435986b1127e) (w 0x18442e6805d0d46 0x1c4c3b382048417 0x9140c583150446 0x14d4213861f1432)) (q (w 0x155c2a385591286 0x1dc439988011582 0x18ec1058837106a 0x233c42b86a30b92) (w 0x14b4358893f0936 0x62e35986af129a 0x9840ce82370665 0x1fbc10a82690c62)))) (q (q (q (w 0x10dc21f80e700ce 0x4b435286a1087a 0x82e02e812f024e 0x1a8c2a385351285) (w 0x1abc4a686b1127e 0x11f44f8420d8d66 0x5bc35086010bfe 0x153c2968944848b)) (q (w 0x1abc4a686b1127e 0x20d437242698d66 0x212426443118f86 0xc5635986a11512) (w 0x182449e84950b71 0x250428a8315128e 0xc5635982690316 0x13c2264c2691715))) (q (q (w 0x13245c6452d8a2a 0x1acc18a8673128e 0x2534358893f020a 0x253218ac6b30d5e) (w 0x1ac449f86af0a9e 0x57c2de45cd8d66 0x216c28a80e709e6 0xc5413486a30d42)) (q (w 0x11d40c543158d66 0x1acc13483151282 0x2e3c35985cd128a 0x24fa0c5c6b3127a) (w 0x62a18ac6b10a9e 0x1ac449f81050992 0x41635986af129a 0x1a4a0c5c1d11539))))) (q (q (q (q (w 0x1742da818110f2 0x5b40b782e488eb 0x173618184c98d4a 0x1d9e1b5828305b9) (w 0x215e35286a31451 0x21961b5828315c9 0x3fa434c83513d1 0x10f44a140ff88de)) (q (w 0x1ac449f8547041a 0x4144a486af129a 0x2e3a4fec2690d66 0x2e2c49e4a298d66) (w 0x1acc13489451452 0x2534358893f0a9e 0x1012514c6b30d5e 0x27f44a283c71716))) (q (q (w 0x1abc4a6854f041a 0x24fc26d8a290f7a 0x4144a482690d62 0xbb45b74ae58d66) (w 0x20dc28a87850d8e 0x24e4456800506d6 0x2a2444081dd1276 0x1e844a789f101ce)) (q (w 0x199c30081b904d2 0x250442d81051292 0x28a435986a115ca 0x22240e784869707) (w 0x9a435184f301d6 0x24f43de84010c02 0x28a433386a11092 0x2b944a081051292)))) (q (q (q (w 0x2512243cb830d66 0x25042438515062a 0x1acc357894d15ca 0x11041058536862b) (w 0xf1c228822b01f2 0x1a8c31786310d1e 0x1a84333860104d2 0x4144a487bd08e2)) (q (w 0x1fba105c6b31452 0x48409280e7153e 0x1a8c1e384410a6e 0x28a43de847104d2) (w 0x4144a4864b10f2 0x82c106805d0d66 0x5f42e0412584d2 0x158c4a089450a2a))) (q (q (w 0x48429b417d8ade 0x253c351817d1286 0x21e418a82690f42 0x28a433381250d1a) (w 0x17435981051292 0x5f44fe80e682fb 0x1804092869504a2 0x28a408289490cce)) (q (w 0x20a082c6a10d66 0xd8436c40eb81d6 0x49602e868d0926 0x2d7a0bec3871731) (w 0xfe4278420b84ee 0x8ae0938338841b 0x2d5a134c4770bfd 0x74079431582ca)))))) (q (q (q (q (q (w 0x11dc1e38440890f 0x5400c87d88b83 0x5c23f7c05d002e 0x14641ef49fd81ea) (w 0x2d6a514c4d309ae 0x2ac0784ae582de 0x180c594860096af 0x532594c05d05ce)) (q (w 0xd620a6c05d0032 0x6fc4da435980ba 0x116c26b4b5b92b6 0x16442c98b069707) (w 0x6408c4b0780ba 0x8dc0da411980ba 0x5c0218604846f 0x1742ae80150032))) (q (q (w 0x19c41fd8604971f 0x19e02e80669733 0x13250bc05d142d 0x174025404d80ba) (w 0x195602e86548097 0x21b21b0c05d06c1 0x1741c6486d80ba 0x207602e881c871b)) (q (w 0x21e257dc05d15f5 0x17400c487980ba 0x5602e80148033 0x223200bc05d002d) (w 0x174460488d80ba 0x27fe02e89fe9183 0x1f9a0fec05d03f9 0x17418547e780ba)))) (q (q (q (w 0xc2e1f48af880bb 0x1724560863b0ffd 0xd4c1a880668fff 0x85610a80169747) (w 0x180a586c3871619 0xb02144c6010512 0x14445244ba5835a 0x49c21b80669753)) (q (w 0x12c45568bad8a6a 0x2eb65d685369767 0x29540a3845b00cd 0xd6c0334bb59612) (w 0x754173435b86ba 0x2ee61c386e8976f 0x2be21b9c65f06e5 0x6a40474bbb8936))) (q (q (w 0x1bc42a785510a9a 0x11c4202408f95ae 0x18040ee8832977b 0x33c03081b2977f) (w 0x175c01f487590ea 0x12c2114bc18bb2 0x2f161ae81829787 0x10bc24184570795)) (q (w 0x7740fe84f6885f 0x5400b8020978f 0x540214bc98032 0x2c825e5c4010806) (w 0x3a5e6c28b05fa 0x2f2a5e7c6710ce6 0x3c1734bd1802e 0x27c414582fb06fe))))) (q (q (q (q (w 0x644074bd38702 0x2ca4570480f802a 0x2f5e0768bc097ab 0x2f525ecc3610db1) (w 0xcd25edc1d50602 0xdfc5e84bdd86ee 0x275a5e8c4030702 0x143c1064bdf87ee)) (q (w 0x2f8e33b86e897c3 0x3a15fc1b1057d 0x14ea5f2c66b0cda 0x2f9e25888b515fa) (w 0x13763e9878309b9 0x203a5f4c4570b85 0x12f455c480f802e 0x18c03283649573))) (q (q (w 0x21e41ac822a97d7 0x8ae14686310c96 0x2fb603384371119 0x2e864ce8ba11315) (w 0x2e7c4868503131d 0x159c4dc4b9f9742 0x17643564ba19346 0x26942b389ba97df)) (q (w 0x2d544e14bf193a2 0x11ae23589c697e7 0xb025fac6b90581 0x24b25fbc35b05f6) (w 0x173c4c84b5b96b6 0x9f43844bf99326 0x2fee09f81308e13 0x2fdc06581af00cd)))) (q (q (q (w 0x59c29c41af852a 0x9643184bf782de 0x182c4934bfd84c2 0x5a600c99117ff) (w 0x1012601c38f0722 0x18244e244eb89d6 0xe742e14c059312 0x2b45fd439d8d86)) (q (w 0x301e002896897f7 0x302625e84bf010d 0x2222605c3c10809 0x30362c58019002a) (w 0x303e57e83c3010d 0x269a608c65b0dc9 0xc82609c98909fa 0x30564b9894b04fa))) (q (q (w 0x12164ab84851251 0x13da4abcc131331 0x303c29a4c138f62 0x12dc6064c0f9416) (w 0x305e1ac82c6981b 0xb0a1cac08d0729 0xd6c1614c1985f6 0xe5604583949837)) (q (w 0x307614782911111 0x307e4cb849b1349 0x6fc2b385010379 0x259c4b8896b1212) (w 0x254449189771276 0xa3460b41bd92de 0x30861088634982f 0xeb2611c3090585)))))))) (q (q (q (q (q (q (q (w 0x540984c25965a 0x30a60d3894c984f 0x24ca615c4610a69 0x258a616c9850c1e) (w 0x2652617c97506d6 0x141e4dc89190a0e 0x2552618c16917f5 0x75c0074c3386d6)) (q (w 0x75e17282e3007e 0x20a585cb0b16f9 0x4840958067041e 0x177410a8630841f) (w 0x13d40558888842b 0x30d61a1832296fb 0x2bf261bc17f1161 0x6c45fa4c3988f6))) (q (q (w 0x4ae09580829877 0x265c4a687731235 0x23744a54c3d934a 0x25c4456895c987f) (w 0x18bc12d86349883 0xb1618382c49887 0xfa622c54f1369 0xa0c4b04c478156)) (q (w 0x26742a7898a9893 0x25604a88ea9897 0x31364a98ab312b9 0x81a5a8c14116a1) (w 0x313e19183210486 0x268c4ca84ff1231 0x25143b9891298a3 0x2452629c98f133a)))) (q (q (q (w 0x204262ac99f0e0a 0x1d7a408c03f0082 0x23644cc475f887a 0x315e0b2853891b3) (w 0x315a5d0cba1139d 0x153c4b44c5782da 0xfa62cc97512de 0xc5429b40b18162)) (q (w 0x23744a34c5b8302 0x157400782e898bb 0x311662289c298bf 0x2642625cc4b1349) (w 0x7741714c61988a 0x22a604688a898c7 0x264a0dec0050379 0x86419d4c658a9e))) (q (q (w 0x30a6614893498cf 0x31a623e84810c0d 0x319a635c12d0675 0xca431a4c678532) (w 0xa6459a43298a76 0x31b61988634966b 0x6943af8c430031 0x1204349475f897a)) (q (w 0x18244e04c6f88e6 0x126c5594c71930a 0x24fc0d3892698e7 0x255455e890c98eb) (w 0x31de2e489c8957b 0x24c263cc26f0759 0xea263dc9830c1e 0x26da63ec333049e))))) (q (q (q (q (w 0x183c49a4c6598ca 0x62640c98718ff 0x62641c57b0afe 0x1ab2642c58b0b1e) (w 0x2e8c19b4c878516 0xce412c821c9913 0x149c26741eb83d6 0x31e61bc8c789917)) (q (w 0x215600c800f10a9 0x13da440c66d1101 0x5408c4c8d8eca 0x323e17682e28233) (w 0x14d4093843300cd 0x2832648c4bd0a6e 0xa4c5ee4c938b22 0xd44118833297bb))) (q (q (w 0x325e2ba86e4992b 0x32661a1827d063d 0xb4e47188a705a5 0xb9241cc8051071) (w 0xfd40214c9b97a6 0x144c2dc4c9d81da 0xd5436c4c9f892a 0x119e233842c9943)) (q (w 0x19a466c22d1199 0x22540eb4ca38422 0xa2c1fc83f517a6 0x49c65141d785f6) (w 0xa1a651c3350666 0xa1c3714ca58aaa 0x540a64ca78e82 0xa341ac8ca29953)))) (q (q (q (w 0xe2c1c481189957 0x177414c88c0995b 0x163c10b80149183 0xa6c50582670676) (w 0x10dc4174267825e 0x176c21f881e995f 0x5c3368214903f 0x1c4a10ac5dd0062)) (q (w 0xd143674cb1826e 0xa3416043458c8e 0x32ce35c83570362 0x9dc183835b0751) (w 0x32961a28ca4996b 0x328a154c2a90995 0x1ae46454ca39746 0x1dde14a87769917))) (q (q (w 0x32de1b0830113dd 0x32e64bd856712fd 0x32ee4b7827d1289 0x32f63bb88951021) (w 0x32dc4b04cbf8602 0x1ab265bc36706d6 0x7b22efc5df0536 0xeb20f6c3070362)) (q (w 0x1fb2660cba306f2 0x10dc5ec47ed8032 0xd8c6134cc38c92 0x14ec0d283291886) (w 0x19240188cc30db2 0xc632a86a30d42 0x2bec0a08be70699 0x2aa45c986d3071a)))))) (q (q (q (q (q (w 0x19b423a43298d6a 0x9f43ab447584de 0x96612c83349553 0xc42381c16f0e05) (w 0x268c1d6849b06ce 0x2bee2af85790302 0x32ba5f3c2990671 0x2940624c438c96)) (q (w 0xde461283349987 0x2cbc60e4cc586aa 0x50c0a282c2965f 0x331e0978086983b) (w 0x2062255cb910955 0xe446018019002a 0x33262c686e69807 0x1d7e2ed843f0ebd))) (q (q (w 0x1ba2665c1810b7d 0x31944e44ccd8726 0x31960d388ca9393 0xd365568bfb0699) (w 0x309e0ae813d184d 0x333e33b83850dd9 0x33461c283871029 0x1d5a60dc3071835)) (q (w 0x2064141849b0b8e 0x5c5e48015102e 0xe1c3f78a330032 0x5040334cd384c2) (w 0x335e23d844299ab 0x46266cc7071345 0xb6a66dc385070e 0x249a66ec0dd05e6)))) (q (q (q (w 0x24d266fc9790c1a 0x2622670c9870c1a 0x25a2671c9830cb6 0x740784c339866) (w 0x15de2bb892899cb 0x339e27e85051219 0x24a2674c7bf0f4d 0x311c4104ceb8c1e)) (q (w 0x33be12e81e299db 0x14dc29a87651825 0x18244b34cf1896e 0x33d6204848299e7) (w 0x241e17782f5120d 0x248a67bc60b1259 0x1abc5c94cf98c16 0x33f6002897099f7))) (q (q (w 0x33fe4c4860f126d 0x14491860b19f9 0x171c17780e09a03 0x258c49a8bf1129a) (w 0x2c2c44188bf11f6 0x340e4e889a5185e 0x29d2682ca7519f9 0x4fc0674d078a2e)) (q (w 0xd9c53e40cf815a 0x26646038277075e 0x316413e854f0686 0xbd413b8934827f) (w 0x35c1e98ad7154e 0x1f143ba87cf0ee6 0x3045c887570fa6 0x246c2e385510936))))) (q (q (q (q (w 0x4fc45f88fb132e 0x3164625827d165a 0x1a8c08285370222 0x1b1c27c8a690d82) (w 0x38617880e0827f 0x10f423d846f1149 0x1845a8837f001e 0x13dc077831500c6)) (q (w 0x14dc29a8cf10eca 0x1dce36384b70a2e 0x4fe3b9813f18c1 0x1143a88179020d) (w 0x9dc0fb89f901ae 0x24b40cf81a907a6 0x3045898413056a 0x15642ab891318a6))) (q (q (w 0x1cf43e987c50eea 0x171c24d8b910eae 0x25144ce8cbb0686 0x263c4b789b5137a) (w 0x26ec43988af11d6 0x1b1c27c8773027e 0x153c681404594d2 0x1ec429b413f980e)) (q (w 0x12dc683817989e6 0xdac04c413f827e 0x256c5ad88270133 0x25bc4de8945125a) (w 0xc0c67e813f1376 0x29a402282ed061a 0x18c0988536808b 0x5400c8b7519ae)))) (q (q (q (w 0x1bac1c381318d46 0x1b9c33b87a11926 0x323429e413f808a 0x145c42a816702d6) (w 0x209c0a64751896e 0x334c00a87ef0eea 0xc34668838702fa 0xbb43a88a590612)) (q (w 0x19dc09f86c10d7e 0x11437386eb1926 0x4fe6798970808b 0x97434a85b7075d) (w 0x7dc0c881e304be 0x29d40a6c27703ea 0x114363851f009a 0x147c026814d14ee))) (q (q (w 0x2d120bec0450d8e 0x8dc0da83b10472 0x9dc0fa81f70322 0x26041e888f484bb) (w 0x24bc4c88915133e 0x9f41a1825d14ea 0x5f403c8a69020a 0x1b1c28a851f009a)) (q (w 0x1b1c28f813f008a 0x18244a9417d808a 0x248c30789668b6f 0x2e2c1868a808ea3) (w 0x1f320bec04502fa 0x1dce141834305e2 0x270c0228b8b16d1 0x2b4c04b404582fa))))))) (q (q (q (q (q (q (w 0x2554619890d0fe6 0x5f64cc898f127e 0x1f3606082f11089 0x7d2422c4a71585) (w 0x1d1c08d485595a2 0xac455487748e8f 0x23d63578654914b 0x2cf424b4045808a)) (q (w 0x33dc4da4a778d2e 0x13cc64e84f094fb 0x31544ae4aa78a2e 0x28e0518c4e9587) (w 0x1baa589c567166d 0x10b25a2cc9319b6 0x11f4275442d888e 0x119e223846689d7))) (q (q (w 0x7f24ffc5dd13fd 0x12c429d41fd83ba 0x2f862578be096eb 0x2ed2565c5d91595) (w 0x9f461a4bb58476 0x7b613881ec980f 0x2cba619c4fd18e5 0x9f40014b2f8d56)) (q (w 0x6be35c81ae8007 0x31f20f5c28d03d5 0xfbc19f4c3586f2 0x314e5cf8c52867f) (w 0x23a135c26b1989 0x163c606408f85e2 0x1f3613d87cc981b 0x2eea320c65f0c81)))) (q (q (q (w 0x273c5d084ab0bea 0x268c24d827d168a 0x124437a44ab9382 0x265425589728deb) (w 0x27042e3804513aa 0x17bc15a44ab808a 0x1f1448c80c10a8a 0x268c24d87570eea)) (q (w 0x9f44e68343132a 0x31ce1d1869698ab 0x186c2df86390db2 0x261432d8427092a) (w 0x273c4e385351006 0xc435187710c12 0xc624d8655168a 0x315263ec8050ea9))) (q (q (w 0x268c4ca89c10062 0x12ac022897304fa 0x12ae1d286968063 0x1144e085c70061) (w 0x12941f68af88063 0x8d611a869287db 0x202a62ac0171031 0x323600a8019002e)) (q (w 0x315600a801918a9 0x1f5264ec38517c5 0xe0c62f4cbb8936 0x315465d88170606) (w 0x164c64e8bc90fca 0x32ee5cf855f0b22 0x2a4c5af85cd0b41 0x262c0be800504ee))))) (q (q (q (q (w 0x30bc070896282fb 0x23ec45f89d11236 0x38613e854f1106 0x26ec4ad83430de1) (w 0x38662580e11226 0xbd42d0820b1269 0xf4c03c8ad70b9a 0x1f3c61e855101ae)) (q (w 0x1d5c3e9870b0f8a 0x22fc48d8b910d3e 0x9f414f854f11f6 0xf4a105c49b173e) (w 0xad42a280d70ab2 0x1f4c38587c51636 0x2e441a1869f0eae 0x23ac48989bb0182))) (q (q (w 0x157c24d820b115e 0x3846258b9f04fa 0x23d42af8cbb02fa 0xc447a8c59053e) (w 0x264447a8c4481c3 0x2c4434740e181c2 0x33ec57f417d8d2a 0x16840b78b428417)) (q (w 0x1736186827716be 0x38410585c718c1 0x278624a89e081c3 0x2c4628f8b9517fd) (w 0x976186825d1729 0x29d6588804d14ea 0x125445884ab0d8d 0x227c65344ab8a3e)))) (q (q (q (w 0x12ac4c488db10c6 0x237409b85570c72 0x1f0c41188350ab2 0x9f424d86090eae) (w 0x147c5ca8aec8957 0x13412e8cea90c7 0xa7c255886312f6 0x2e5402588c48957)) (q (w 0x2c4628f849510c7 0x157c14f84ab14e9 0x2c444c344ab8afa 0x126c3d387bf1866) (w 0xa7c53a84ab134a 0xc4070857b0abe 0x147c45844ab84fa 0x12ae47a84aa94eb))) (q (q (w 0xb8c0e8860d1245 0x9e4585830306fe 0x259c1f484fd1776 0x1fbc4b5829f1622) (w 0x15fc2af84ab12d2 0x12ae01880e10af6 0x24544c083d10a89 0x9f43d38a4b1622)) (q (w 0x26444cf849b12e2 0xc4070857b0956 0x2bfc23a83ae8957 0x1bc44ae830306fe) (w 0x26442af826f122a 0x270c1a18a33133e 0x15ec2bf820b0b8e 0x82c2e389708417)))))) (q (q (q (q (q (w 0x38601880e10956 0x2f8a105c54f1399 0x12ae2c88b0719b6 0x2582105c20b1371) (w 0x24cc1b3836b168e 0x1a942fa860b0dca 0x17c10580d30caa 0x2e445dd87d3106a)) (q (w 0xc42af84ab139e 0x26544d1849b1382 0x27544dc897304fa 0x3844e085c701c2) (w 0xad40f381c480bf 0x1cdc1f780e30bf2 0x1c6c38b82870ec2 0x155c2ac81ff0406))) (q (q (w 0x271c30e836b06de 0x196433686390dca 0x9bc24a8b250d2e 0x8f445d88f710fe) (w 0x1d5c3ba88350ff2 0x1f4c619898504fa 0x27341a1849b1722 0x15fc2bd81190abe)) (q (w 0x2bea071c57d139e 0x1a5c32c838d0da2 0x19541378495164a 0x273c2bf857b0232) (w 0x30cc4c280e30afa 0x2e4466c87d31006 0x268c24d89c10abe 0x25cc02f85c704fa)))) (q (q (q (w 0xc407089951382 0x17e1c98be28063 0x16442c98c9d01cd 0x38c2e6800481c7) (w 0xc2a071c0451276 0x29a407141c58506 0x25741268c4081c7 0xc407141e792e2)) (q (w 0x82e2558b4481c7 0x2732126c2831739 0x252c4ca80df0e52 0x2312018c0e30062) (w 0x147c24a86c700ba 0x251c5888b8c80bb 0x2c0206fc0450af6 0x171c0e240e380ba))) (q (q (w 0x7164ab898912ca 0x171c24d824d0b6d 0x15f42af849b038a 0x716022857b00ba) (w 0x11d41d8845906b5 0x2c12185c26f0cda 0x1142bd805d038a 0x16cc4268c5e80bb)) (q (w 0x1d741458bd305c6 0x17407141c58612 0x1142bf857b038a 0xc2c57f81e680bb) (w 0x267c51989c50936 0xc242af805d1322 0x15fc2bd81c50afa 0x171c126405d808a))))) (q (q (q (q (w 0x7162ed8b4a81c7 0x1b7c1b386591181 0xe3c60141e78dc6 0xe3e1498ace8617) (w 0xc2c62a85930dd5 0x1baa185ca111926 0xb8a1c9c5930722 0x8bc10e457d8526)) (q (w 0x19b410b822a8b6f 0xce462183588e6f 0x8ac3358017025a 0xa342ee82190e6e) (w 0xd6611285f08457 0x1cde21e8c090a75 0x1d4c3e982cf011d 0x246c047c27b0936))) (q (q (w 0x215a3b0c8fb12c6 0x2fb416a8be50b9a 0x192c65780790d42 0xb94651806300ca) (w 0xddc14983030afa 0x2fc43b042d58062 0x1d862a7894d1106 0xb5447a8031061e)) (q (w 0xb545278cf685ab 0x215e38a8bfe909b 0xec2426c031109a 0x1841a8812d0306) (w 0xc342e68bad0a6e 0xb5467b48c584ee 0x318442686a3118a 0x23145ff803111ea)))) (q (q (q (w 0xc4630884d0d46 0x22a456e42d591ea 0x1e43f1833b045e 0xc0c172857d0026) (w 0xc416a829306ee 0x139c1a38790909b 0x23945028b490eda 0x111c17880dd0e0a)) (q (w 0x1f1450c8c531226 0x1e0c3e988050e16 0x160c3aa869f0eae 0x196c5ca827b09f2) (w 0x26dc4dd8a7d12b6 0x251443988eb137a 0x215c57f849b0ec2 0x23d4018830f109a))) (q (q (w 0xb5647a8c6105aa 0xe4c40a854f0fd9 0xb541858c9d1926 0xc653488f50062) (w 0x312a16ac6a30d81 0xb9a018c03111ea 0x14d2185c03f0082 0x111e25b84f10eca)) (q (w 0x28b23b0c14701a1 0x30323b2c2930712 0x1e462c5858f002e 0x163c276855d071d) (w 0xc1459c438f8b16 0x5e625b8178909b 0x1e441828765071d 0xb421c7c3050eca))))))))) (q (q (q (q (q (q (q (q (w 0x9b40fa42d18532 0x1b3c31d89c88f23 0x22240788b3290af 0x2316077800e90e7) (w 0x261a491c63b1291 0x33844e149498c1e 0x2576306893c92af 0x240a4c4c60d12fd)) (q (w 0x19b401749d58c1a 0xbe2ed843f190a 0x215a12cc2590671 0x18244e14a2d8fa2) (w 0x9b40e881f494fb 0x204421c8534959f 0xe3c3b287770aba 0xddc44a857d096e))) (q (q (w 0xc4181805501de 0xcec59683ae871f 0x7843b2c25104ae 0x15f425b8af10332) (w 0xe3c14983030062 0x5d400b41e186ee 0x2a0428b8aa716c2 0xc425b805501de)) (q (w 0xe3c1bb81e10606 0x162c3b28c5e83c3 0x3bc2be829303c2 0xddc018830300aa) (w 0xe3e1788ad683c3 0x34605b835301a1 0xc42bec30d1671 0x1d9601881e119e2)))) (q (q (q (w 0x95c0e582370665 0x7d40fb89f10aba 0x2ce41868277009a 0x1a943b2858b0b1e) (w 0x2b34018830d149e 0x1d9667880308397 0x20463ee860f1015 0x162c13383790029)) (q (w 0xb4440842678b1e 0x5c1bc8880912b 0x99c44a88111103 0x1d942c5858f005e) (w 0x72c0f08031096e 0x2a9e0db819c912b 0x12dc27987b10fc5 0x99c440888895bb))) (q (q (w 0x2b742c5858f005e 0x12dc44a851714ce 0x13da017c1e10062 0x27ea133c043007e) (w 0x21ee43d88b711e6 0x1f7a3b2c1e10ec9 0x1f7640587dd0c1a 0x5405b876104b1)) (q (w 0x1b7a3b0c29b025e 0x202e60287df945a 0xccc32c8881867a 0x9bc109819904c6) (w 0xa6400b86ad06f2 0xcf4612833684c7 0xde432c825b1016 0x1f74642826f02fa))))) (q (q (q (q (w 0x177c2c58bf304c6 0x1d942af858f096e 0xc40e588f5005e 0xcec12d817c84c7) (w 0x4bc00a837904de 0x6740be45df8d4a 0x84c1998351036e 0x67600b837904de)) (q (w 0xcca0dbc5df0fb9 0x5f432c825b1102 0x6dc642837904de 0x1a943598bf3033a) (w 0x162c2c782630d42 0x72c01887650abe 0x5e2017c02f11ea 0xc4017851703c2))) (q (q (w 0xc4533802e82f3 0x96427780d0833b 0x740978015169e 0x3462c7858b096e) (w 0x2e8c1a88aa708b1 0x84c1bc826f0666 0x12c0688873002e 0x67435086a50d66)) (q (w 0x145c0bc858b0b1e 0x12dc0f081cb005e 0x183c654402f8062 0xad20bccc8d01a3) (w 0x29a4682419d8182 0xc4533802f149e 0x5f40268854836f 0x34140e5c30d04ee)))) (q (q (q (w 0xbc022858f0b16 0x7860db86b30062 0x78428b8b951a01 0xc401781b70d66) (w 0x16345118044805f 0x2392017c031005e 0x1340fb403184f6 0x253c378891c808b)) (q (w 0x6de4cc89a712ca 0x32320f0c2390369 0x2da44e142138c1e 0xd463e886ce84c7) (w 0x536186814d1729 0x5e212ec04d04b9 0x1b022c6c57b0afe 0x2a022efc5bf074a))) (q (q (w 0x1f46017876584ba 0x23323eec0cf13d5 0x1340678339029a 0xc2416187dd06ee) (w 0x1f44146831d069e 0x17409f414d805e 0xbc0a680e101be 0x37e14d877e80bb)) (q (w 0x1872070c49b0ea5 0x16bc02e413f8b9e 0x147c431405d805e 0xbc513805c829b) (w 0xc76671898080bb 0x174359825d005d 0x1d4e0178b8b1502 0x15ec58886b30ec9)))))) (q (q (q (q (q (w 0x17602e802f0ea6 0x111a3a9c12d0fc5 0x15e428a8b8b0af2 0x180a02ec02f00ba) (w 0x9a2223c60108fe 0x2b442ff426988f6 0x31ac5c747658c06 0x76630081d9032a)) (q (w 0x96e12b825b0c01 0x99e2eb85d904cd 0x1dfe02080430c05 0x258c48d86f11299) (w 0x10a378cbf1134a 0x14dc0968765078e 0x1743bf84bd0a6a 0xe844fe47d19416))) (q (q (w 0x1f8c19a80790d82 0xa6454f8017025a 0x1f76505805d0fa2 0x17644098a031031) (w 0xb5429a480b8bae 0x21c0cb8695073e 0x9a42ff83ff08e2 0x202c3ee8671088e)) (q (w 0x65e14e8a0b00ba 0x2a7c5f78753002d 0x99c42d87d10532 0x1745058197096e) (w 0x186c41c86e0832f 0x27c450b860084cf 0x12fc3bf42d58eca 0xdec16a47dd897a)))) (q (q (q (w 0x331a409c19700ba 0x9a42ff853d07fe 0x1743ee88130ce2 0xe6c29086c690ab) (w 0x20cc2ff8bbd0d2a 0x204c045867110b6 0x65c42a801f153e 0x282c405419780ba)) (q (w 0x65e02e829d032e 0x65419c83970675 0x1afc28f84050c06 0x14dc35184b70d82) (w 0xa6454f8017025a 0x65c02e87d1003e 0x202e55e898a8fa3 0x147c2118b950095))) (q (q (w 0x14b6201852c9027 0x1a5429a86a30bbd 0x1f44338848f04d2 0x21a2efc19700ba) (w 0x20c0bc47d19416 0x293c3e88a0b010a 0x175c2ec86bf0a3e 0x1740cb85df0d42)) (q (w 0x11f424085fe832f 0x1f462d886be8bbf 0x94612a82510c01 0x15fc64180150efd) (w 0x16de2db833a84ab 0x21562d08bcb0ec9 0x2bc206fc25b01bd 0x330212dc3030992))))) (q (q (q (q (w 0x2a5422c85b58b6a 0x952431c67304de 0x9562ef8863002e 0xb5442a80df1021) (w 0x16841fe81cb0802 0x65c2ef876504aa 0x2a7c00b40df80ba 0x65c2ef80df0397)) (q (w 0x148435f40df80ba 0x199c1fb85b70d4a 0x7c0ef86010c06 0x20c14d85b684ab) (w 0x1bc44cb42d58112 0xcf40db87df0de3 0xa640ec8ae50cb2 0x177c14e855f05aa))) (q (q (w 0x173412d825514d2 0x15fc2c7812d02de 0x17406f8089032e 0x199c6338788836f) (w 0x4b4044825b036e 0x1742c785cd02de 0x6de0cb80df0afe 0x196437887ff1391)) (q (w 0x319c0ec833d03f2 0x1f7403c8ae50676 0x5bc0db86a30d56 0x37c2bf858f025a) (w 0x17414e85df14d2 0x20e431040df832e 0x293c431858c836f 0x1a840cb86bf0a3e)))) (q (q (q (w 0x20420ecc05d01be 0x2f044508041144a 0x2e62020c5d90bae 0x1684454852103be) (w 0x162c276876084ab 0x29a435f804104aa 0x1a840cb81d9149e 0x17406f85d90d4e)) (q (w 0x10606f86a100f2 0x104096816f05a9 0x37c2eb85d90baa 0x2e3a020c05d032e) (w 0x284464980df8cde 0x1041c9804100ba 0x76643a8820832f 0x95613483c70ec9))) (q (q (w 0x96e0ea830517a9 0x2caa14ec67d1439 0x183451943938b26 0x293c6548c8d01be) (w 0x1ac4649807d193a 0x2c8c31b43938726 0x13b6230863308c2 0x1ccc3c084dd16c9)) (q (w 0xa545f7458d9052 0x1bc614c8bee8cfb 0x10123b0c5d70d59 0x8b419c47898bae) (w 0xd5e1468c1706ae 0x110c29b80630629 0x18ec4e647dd8a6a 0x1e2430247df938e))))))) (q (q (q (q (q (q (w 0x30b434081d30c02 0xe4c2c98591171e 0x4c41a647898cde 0x19bc3c486e68263) (w 0xd343378cc8869b 0x7dc11c8690869b 0xe4c638478984e6 0x1340f8434d869a)) (q (w 0x9cc0d881f683e3 0x1ffe304898484e7 0x18cc22b824f0d21 0xfb2127c46107be) (w 0x21e410743ed8ba2 0x14d429b84370242 0xfdc1e5420f9572 0x8943d4842c8ba3))) (q (q (w 0x20465c389328f53 0x333c41cc3930955 0x218e41c8a2290ab 0x14dc37581670261) (w 0x218c37386750962 0x195a098c83910aa 0x1234532868d04ea 0xf7429a8c3915fa)) (q (w 0xd3419484b10262 0xe4c08c41319072 0x19a4107885513da 0x4c625881311072) (w 0x2462107c5c91551 0x5141b243298faa 0xebc5d1835b0476 0x175414e434d8752)))) (q (q (q (w 0x12ac06f805c86cb 0x4c42c88593193a 0xe4e2e48af881bf 0x12ae27983fd0a51) (w 0x2032294c3d11309 0x1fbc073849b041e 0x2f2400a8019002e 0x15962b283bc841f)) (q (w 0xec01b879b114d 0x15961f785648b23 0x2082116c22d0439 0x2b522c9c6a10bb2) (w 0x6440f140df81be 0x1e6e0ca81de83c7 0x14da078c01b01e1 0x1efc273480d825a))) (q (q (w 0x20e61e3840489cf 0x82c09880df00b9 0x4c634086e681bf 0x82e32688910d1d) (w 0x252a294c5291329 0x24e2001c9730006 0x2472340c95111ba 0xafc03348558062)) (q (w 0x122420f42bf86b6 0x74c3c8441f87f6 0x127424d899a8913 0x7b60f680668f23) (w 0x166e2cd80df0b41 0x168635486ab0795 0x7d40f982710369 0x21ce134844290c7))))) (q (q (q (q (w 0x96a43ac5d504b5 0x265a440c6a50d42 0x2844d889bb0a7e 0x22565ca8a809123) (w 0x1e8e06e85030f45 0x22c0b688471751 0x12bc36487b49143 0x30ec03346c98a22)) (q (w 0x22864508b569153 0x2c9a466c2511529 0x183c4a948e58f22 0x23a449548f39242) (w 0x254e1e8898691d3 0x27264d8863b1359 0x258a45cc8b913a1 0x1e444c549ed96c6))) (q (q (w 0x77c302479191ca 0x236406f879091cb 0x267424d898e91b3 0x27f6307897e93f7) (w 0x280e41b8785029d 0x266c6488a0b0041 0x762010c9a50a86 0x2672055c8210156)) (q (w 0x150c4cd40218042 0x2fba0ecc99d134a 0x183c4814821851e 0x23fa505c90b1337) (w 0x32ca50bc8e701be 0x2f5c12d4a1d860e 0x13d2516c28b1082 0x1a8c2ef876502da)))) (q (q (q (w 0xff453385a70d42 0x5b43b245a78a2e 0x153c4e844ef89de 0x78c0fb45df9332) (w 0x29963588a4e83c7 0x174e25285d30f85 0x134a553c6590c09 0x12bc4444ab98d6a)) (q (w 0x2af628f88d09113 0x3c2ae8a250425 0x1444444400f9952 0xc0c51c830a8427) (w 0xc2e00c8017002a 0x12743c185c71721 0x1740df8b7905ae 0x32a4177827b1466))) (q (q (w 0xc2c40b880f06d6 0x5c00c80151032 0x2b5c10787749113 0x1ef40d387e5001e) (w 0x9ec14f80431112 0xc2c40b8ca905de 0x6400a88190fb2 0x209c40a400f802e)) (q (w 0x25c3c182cf0caa 0x1ac41098bc90fca 0x543ec836b001e 0xbbc40780170032) (w 0x3e18588171952 0x1fb2107c07d02f1 0x10c01e8abd0a7e 0x5c00c80151032)))))) (q (q (q (q (q (w 0x3c107804116f2 0x29a4073400f82f2 0x5401e8a53001e 0x3e2ae8019002e) (w 0x5401e8a5301a1 0x1062ae8019002e 0x1f43f6853f1031 0xf40208c8d157a)) (q (w 0x5c00c80150086 0x3e00780df16f2 0x56236856f15dd 0x46200bc2771649) (w 0x14644684019801e 0x190c1a386ce807b 0x10e509800e8083 0x133c269845b156d))) (q (q (w 0x39e22d84ce81a3 0x46636f824b0dc5 0xdc01c80cd112d 0x83e2ea888c82f3) (w 0x1362109c5d50e21 0x278a125c4d10d46 0x1492185c177192e 0x13462df85bd092a)) (q (w 0x136633986710031 0x2a4c02681e303e9 0x75410941e38d62 0x2e8c1bd83ac83eb) (w 0x192c249868c8a4b 0x190e090853a8abb 0x192c3488451041d 0xb22107c66700c6)))) (q (q (q (w 0x1dfa388cc1b0cce 0x12d425982c5035a 0x1c42162c6b90d56 0x1ae4162829d1706) (w 0x1340f942c58baa 0xb241e585d10bfa 0x175414e86ab08aa 0x19c026885e853b)) (q (w 0x17fa164c45b07b2 0x1341fb85d10c46 0xa74033827103ee 0x1754183877f0592) (w 0xa3c35580cb0192 0xd32138c2c50576 0x6214ec3b102c2 0x952042c087010a))) (q (q (w 0x9cc02685d1053a 0x1aac183835b00ce 0xa4414786a90efe 0x21b4138827713e6) (w 0x135c15d8044810f 0x9dc04384550ba2 0x1dfc35586b9060e 0x21e148828f0d52)) (q (w 0x27cc15f82bb0591 0x9c4436808708b6 0x1aa414782910efe 0xd6c4544087860e) (w 0x1d82138c30716ce 0x9ce04386b90966 0x9cc041c0830109 0x9ce5e98bcc810b))))) (q (q (q (q (w 0x1ae406484b509ad 0xb1613b81ee853b 0x214164c1cf035a 0x9c422d829d060e) (w 0x5bc5814085810e 0xa7625584f6810f 0x12ae25f84bd0105 0x273c4d18015135d)) (q (w 0x12fe1bd8018897b 0x1c62388c37b0665 0x134a38cc6a30d56 0x26123b0c6b90196) (w 0x1dfe4d189190a0a 0x1f6627a84ef09e1 0x175c20084f10b02 0x1fb61ec841c8fcb))) (q (q (w 0x60a407c21917cd 0x9ec1c74815983a 0x205e1aa8332871f 0x20a40ccba30669) (w 0x1abc52740c7818e 0x165e2cb801890bf 0x152444c9d7176d 0x5bc00c488d8602)) (q (w 0x22a637386e91422 0x12ee25d84b90105 0x18c431b84550881 0x18c423d863491a3) (w 0x1b844e749d78d4e 0x1b3c509c8231486 0x289619e8367139a 0x2c6428e81e30379)))) (q (q (q (w 0x2e8c1cb86c71122 0x441c08a2506ba 0x1a1c32c863917ee 0x208a0dec16102de) (w 0x18e462e435d94ae 0xc244e04a2592e2 0xdec1d8835d144a 0x584343865906ce)) (q (w 0x440658890944b 0x5bc0b3814917ee 0x279c5b740cb82c2 0xc3467c4a338506) (w 0x237448f4a3992e6 0x30fa52bc60b0c72 0xd7431c8a57061a 0xdec1d880cb1472))) (q (q (w 0x584343865906ce 0x6432581bd144a 0x21e4311866d0cd6 0x32e33486670c92) (w 0xd76336866b097d 0x24dc1868a1311b9 0x27141b3894f0c16 0xe9c433497792ee)) (q (w 0x27141d8835d12ee 0x1a1c32c86390196 0x6432581bd02c2 0x21e4311866d0cd6) (w 0x32e33486670c92 0x182c49a830d1399 0x32c4e181610762 0x188c3348019037a)))))))) (q (q (q (q (q (q (q (w 0x19b433586670d0e 0x32e32588790c92 0x6f6335866d0031 0x273c4b286b11525) (w 0x1764144435d85e2 0x1345504289803e 0x219e4408a928c47 0xfec0264977939e)) (q (w 0x2f3c3028a5104e6 0xbf44208bcd02d6 0x78434842fd83aa 0x9b456781ef0832) (w 0x7543028b990032 0x1e240da81f284db 0x3b41368bbd009a 0x2f3c5e085d90c0a))) (q (q (w 0x2c845db816b1652 0x139c3d341f383aa 0x10145de8a4c84db 0xa6e14d808289cf) (w 0x166a2c4c5890031 0x161c2c447898902 0xa3c14880828b0f 0xa460b7859a851f)) (q (w 0x37417988650e09 0x159c06f894e8b13 0x2962420c9411702 0x1e2437448658b0e) (w 0x271631d8930929f 0x1f62432c05f10c9 0xdac60847d98902 0xfe074803e9427)))) (q (q (q (w 0x3a600c859b199d 0x18142ff819903bd 0x2f8c2c386ea8333 0x2de05b8082944b) (w 0x1a0a12ac5d704a9 0x26aa51cc08b0112 0x128c4be892b0c1a 0x24ac24e8926949b)) (q (w 0x24ac2b7893694af 0x2ade13e87a6926f 0x28d2086c73f0219 0x16545064a35839e) (w 0x297e28a8a5e95bb 0x96e35586a704b5 0x297c47a84b71121 0x183c4964a5f895e))) (q (q (w 0x2bee307892695df 0x28c409883910031 0x176404141318dd6 0x23447243918bae) (w 0x2a8411981b491cb 0x19f402682338e72 0x19f6182888115b2 0x163c2fe8c130a6d)) (q (w 0x13400c817d14a6 0x2e5428a851710b6 0x2a2444086a304ee 0x17f602e8a4f0d42) (w 0x1ce65ca825d0a41 0x29ac1d781670031 0x173429b8535165a 0x2a242fe8739172e))))) (q (q (q (q (w 0xc3413b86a10d46 0x17406f8a69149e 0xb3429687dc8b9b 0x14b635185790fca) (w 0x16322fec48d0845 0xc1411947dd8a06 0x6d40328a768467 0x136430241b583c2)) (q (w 0x218e1448862860b 0x28c648982f112b5 0xe4253bca650b99 0x5f21c8c6a915d6) (w 0x9dc28e81e3011a 0x17320f1c30d172a 0x19ec4194aa18dfa 0xa6414d467b8032))) (q (q (w 0x13dc28984068533 0x177c4de429b89e6 0x2acc06e890a95b3 0x2ace5618c4d09ca) (w 0x203a059c0b301e9 0x249a07ac145027a 0x3ca09ec92b0a8e 0x6c09940f38036)) (q (w 0x7600e81328037 0x20a04fc09f0105 0x2b40414133852e 0xa5e25a8082815b) (w 0x20a057c0af0105 0x3b4041412f825e 0x4a6094808281db 0x20a08ec11d0105)))) (q (q (q (w 0x32404141238246 0x32614a81328107 0x322099c4b3052d 0x5b43a9429797be) (w 0x12d64fb82988967 0x303a25cc4b90fc9 0x12ec5be47538956 0xb5609482d48fcb)) (q (w 0xdb22b2c4fb0ac9 0xa3c67642838506 0x27de47a8cb686db 0x23c2127c66d049d) (w 0x136c559466d8ace 0x2ace09986ac91e3 0x5560aa815b1829 0x2b0e2eb85d9188d))) (q (q (w 0x2bae14080bd0565 0x2bf64ba86af12e5 0x1b2c4b986b118b1 0x1ce43a84afd95fa) (w 0x2bf44a88303005a 0x1ce626d86b10d66 0x16e446681630fdd 0x147c24a8a7507f6)) (q (w 0x1a840258751157a 0x29d60ed803e8fdf 0x1c0c1d682610031 0x2bf666581810902) (w 0x125400b8697071a 0xc041d44b0184ee 0x57c5e24b038706 0xe0c0808b030e02)))))) (q (q (q (q (q (w 0x18244b84b0584ee 0x151c47a8974960f 0x2c4602e896d12d2 0x2a02016c3030059) (w 0x14745ca4b199526 0x2c44583896719f2 0x1fbc2d7497192e2 0x1d423f7c971172e)) (q (w 0x2c1e3f786c7061a 0x257a588ca4f0ea1 0x1d4443183d10372 0xbc406e8b110d7a) (w 0x136c4b889511616 0x1344b384fd0936 0x1af649d89090182 0x1af4165873900f1))) (q (q (w 0x16f235ec7ef160e 0x1ce62bc851518b6 0x25d42a3896d059a 0x25ac28a803314be) (w 0x42a019c96f0d7a 0xca35ec4cb0e8a 0x23d462c403394d2 0xce26080330b4a)) (q (w 0x2c423a2c1d510c5 0x25a23a8c6b10a3a 0x25a43a8803314f2 0x167404140338066) (w 0x1fbe0b580f28ea3 0x8ca148c4790521 0x28b433e4863809a 0x242601989728cfb)))) (q (q (q (w 0x125446684d91065 0x1464458493b8d42 0x1a8c3ec8b7a9163 0x1f66350884907fa) (w 0x2546109820b01f1 0xb8a4afc6670d42 0x100c27849679652 0x105460549698a1a)) (q (w 0x59400e4415899e 0x59400d401d8162 0x19bc3a1401d803a 0x596246868c8163) (w 0x19a4b5c5870dd9 0xeac1d4818104ea 0x18ec48b496d86b6 0x25be4e282f3122f))) (q (q (w 0x25bc49a82f31235 0xbd417f894c92df 0x27b449a891b0fbe 0x41403c497192de) (w 0x245c4e282f50fbe 0x25be4b789ed12e2 0x624b8c28b1935 0x260a583c37f0702)) (q (w 0x18ec4c94b118c76 0x268631d89a09647 0x26da04ec5750139 0x26de2b385758c76) (w 0x21ee31d864710f5 0x276e35389db0975 0x2c9e26c8bab0031 0x3b2594c5810b0a))))) (q (q (q (q (w 0x2c9a599c4d90492 0xca425c4d91096 0x29a40cb85cd000a 0x28f45634b3981be) (w 0x18041f1865916ca 0x77c16a85d714b6 0x2d1604486cb13da 0x19643c28837158d)) (q (w 0x10140dc85ff019a 0x2d1400f82890bb2 0x29a4491808b06f6 0x27b44d080dd12de) (w 0x101636580b11172 0xe6c1cf80b50c09 0x1a34347808d08e2 0x18e420284d9164e))) (q (q (w 0x2b4e56987f2968b 0x18ec63d4b478506 0x153c5328b229697 0x2d8e2a78b22969f) (w 0x1231dc63b137d 0xa7c2d28b6781be 0x29bc4d04b4f969e 0x2d3c2a189c896d3)) (q (w 0x2cf43414b4f8d96 0x10643484b3d8d1e 0x13641298acf0df2 0x2c845db816b0032) (w 0xc040ea8b99052e 0x153c2ba42538c72 0x15b427a8b230a26 0x10661fe8ac90976)))) (q (q (q (w 0x2b2420c80ef1665 0x59400c441987fa 0x18e426c860503ba 0x1f7c18c8b3883bb) (w 0x15d428180151392 0x272218cc6cb1172 0x3144557801518ae 0xc6455e803d10ba)) (q (w 0x22e448b80d31342 0x196433782df0d96 0x12c2eb87870c06 0x94c56481dd007e) (w 0x29d417140158832 0x2c1c0648303164e 0xfec36586390fbe 0x1f7a00ac01507ee))) (q (q (w 0xf8201ec6cb1716 0x64212816317d2 0x1f7c4f0851f0dfa 0x18e43658495007a) (w 0x2d8a01ec2530096 0xf43ef857500fa 0x1f7a01ecb110d96 0xb520eec6cb14d2)) (q (w 0x1b2c3ef42df8716 0x10660258abc8633 0xcc149838b174d 0xc645348419000a) (w 0xfdc3c387650cde 0x54129803d0bae 0x18e40b240159622 0x5600a86711622))))))) (q (q (q (q (q (q (w 0x2d2a01ec60f1389 0x2204360416584ba 0x54433803c84a7 0x75430240158632) (w 0x16042c28018807b 0xb842eb86068633 0x14d2170cacb01da 0x27aa20cc47d08ee)) (q (w 0x123400c4477825a 0x29d62a38b228c0b 0x1f7c06f89c90dfa 0x29a44914aaf8d96) (w 0x2af636587df169e 0x22a609884731151 0x15d44548abd0065 0x1f7c31c868d155e))) (q (q (w 0x14b44e448a98d96 0x26842a38a270a2a 0xc3c00a89ed0f9a 0x248c1a186fd1646) (w 0x245c36587df14d2 0x22e41b58abd0aea 0x1b2c00a89ed1152 0x289e2a389c88a5b)) (q (w 0xcc37e8b23032e 0x2abe36587df0a5a 0x1b044d089b71689 0x27240cb86b114de) (w 0x54588850b0a86 0x142e2ba86cb0fbe 0x1f7c03e8b391121 0x29dc2854abd8d96)))) (q (q (q (w 0x1f7c55e85431392 0x22e448b85750d96 0x14b40198aaf0d96 0x142e36588a90fbe) (w 0x29bc2ba87a31341 0x27b43c08a750dfa 0x14b636587df002a 0x21ec53785591645)) (q (w 0x1f842b883711342 0x14b441b86df0dc2 0x1f7c32289c9122e 0x22e426c814b0cb2) (w 0x544f6850b0cde 0x26dc4d0452d8d96 0xcc0cb86fd14de 0x19643ef89e90dbe))) (q (q (w 0x27b4285866f1172 0x21ee29686cb002a 0x268427c89b70809 0x1453786bf0066) (w 0x22e426c8a6900fa 0x1ac400a850b0cde 0x1b2c3ef86fd0aea 0x10143868b22880b)) (q (w 0x14b453b896f138a 0x9ec43d88370ef2 0x27b43ef8a691246 0x5648b86cb002a) (w 0x10e64e8add0085 0x101613786770d1d 0x1a5a285c0150c75 0x165a296c277092a))))) (q (q (q (q (w 0x2b3454045958b2a 0x2684491810514ce 0xcc00a8561169e 0x27243ef855f1446) (w 0x2c422cbc6cb01be 0x165c2ba8b8b0c12 0x1b2c3ef855f0a16 0x22e42b38b688b2f)) (q (w 0x18ee36587df0b2e 0x1c365ca860b1389 0x142c31d85750a36 0x59231dc6cb0fbe) (w 0x15d44d08b8b1506 0x1744e485630ade 0x157c2cb88b90c76 0x59636587df002a))) (q (q (w 0x288a2bacb9704b9 0x289a2cbca110b0e 0x1b2c3ef801500ba 0x1474386463b9646) (w 0x1b2c3ef863b0a16 0x1f7c00a88948e1b 0x294a43dc70d0d96 0x18345a089c50372)) (q (w 0x13e40ee892302ca 0x26841f4804d122e 0x1f7c31d887b0a22 0x142c3868b110d96) (w 0x59458c89ec82cb 0x1f7c31d86b10e1a 0x2b1200ac0150d96 0xfd43f641658b0a)))) (q (q (q (w 0x293c03e88f283bb 0x18ee522850b8d62 0x20a441b8b4d0c81 0x1fb62eb80ec8e1b) (w 0x21ee48880c11319 0x22a64d685471325 0x241c48282f31271 0x642c38a0c9173)) (q (w 0x245e63b8b6a91e7 0xe1e1c2838711e5 0x1b9a479c17f0031 0x2752122c6e9048a) (w 0x261a491c3e9162a 0x1dd44918925104e 0x293455b87570f7e 0x161a491caed0b8e))) (q (q (w 0x1ba41c2c6e7070a 0x19de33b85869273 0x24e433b83870dd5 0x16e422b84ce870f) (w 0x51c19b467780ce 0x33941ef84d492df 0x65c01944d596ae 0x1d7c0974993800a)) (q (w 0x8ac21b864b0a76 0x2d92115c4b11956 0x1ab24d0c3e90a0a 0x2405149ad8d62) (w 0x1aac26740a3818a 0x199c31849b78d4a 0x264c53b80a0938b 0x145428880a114d2)))))) (q (q (q (q (w 0x27261a180309327 0x2bda4eac51b1515 0x27b625182f104f6 0x28362eb85d90105) (w 0x17642eb80830b25 0x27b448945938d52 0x26744ad89a9128a 0x28461228a4e93db)) (q (w 0x35e06d80d713c9 0xf042d786b107c1 0x36e28f84250846 0x18c431a847b0881) (w 0x1afc61b893a87c3 0x59c00d44238a3e 0x11ee211888682cf 0x33fa443c17f0a49))) (q (q (w 0x5b426a447b88f6 0x14443588ba909ea 0x1f42ef44d5895e 0x33fc23d89bd11ea) (w 0x177e14c86ac88f7 0x2da49dc51f1515 0x12ac0a38643087e 0x6942cd85348c87)) (q (w 0x15b40b680f0937b 0x2afc29d40f195be 0x11ea3a9c4ab0ea6 0x4bc19c4a27949e) (w 0xede1db83b894eb 0x231c17a8aa11195 0xee61a1827d0562 0x23dc1dc80c1118d)))) (w 0x153c2a388eb11ce 0x3b9859e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1677910021),(1,0x3e01740b403e81b0070014),(2,0xfe07002d015003b),(3,0x3001680a804c0160070020004),(6,0x332042011004800c004),(7,0x7c833815c09e),(8,0xef07683841bc0a0),(9,14362566807),(10,15704498285),(11,0x7703841920a9),(12,13825851550),(13,0xda051827813809b),(14,0x6d0270136097),(16,0x7e03801bc0d605d82b0144056),(17,0xec075839c1760af),(22,0x7c83841920b7),(23,0xf907303801b60d4),(24,0x26805501e00dc06a019),(25,16711630906),(30,0xee073831816e0a9),(31,0xc205b828813e097),(32,0x17c03e81ac06a02d),(33,17114800343),(34,0xc805c02c01520a4),(36,0x840120050009),(37,1376393),(38,1638537),(42,0x5d82e016e096),(43,0x1e80d806a834819a0c3),(44,0x1e80d5069031013a09b),(45,0x33204c0160070020004),(46,0x7c83981b60d4),(47,17114259631),(51,13691617436),(60,16712106167),(61,0x32a04e0170078020006),(62,16711852233),(63,0xd6067032018e0a3),(64,0x6182d0138095),(65,0xd506102d4144095),(66,0xed073835416a0a9),(67,0xd7069031817e09f),(71,0xc205e02b815407403701a8064020004),(74,0x16007001780b0011),(75,0x26c05701f00dc06a019),(76,0x26a07f01d80e006e026),(77,0x5580bc05802b814807e01f),(78,0x5f82ac07f02c015c0a401f),(79,13020446739),(80,0x7003681a807d),(81,0x9d04a822806a02a00f00760320160070030015),(83,0x11a02d0070036017),(85,0x7a03501700b505902a0144097),(86,0x610288136095),(87,0x698308144095),(88,17114652859),(89,0xf4071035816c097),(90,0x2f81780bb05b02b81500a7),(91,0x3481840b2051026812c094),(98,0x22805400e006002a012),(99,0xd5061028813a095),(100,13020618931),(101,0x7783b41d60bf),(102,0x26c03801b80d404c016),(103,14228349077),(104,0x3d01da0d806a834815809b),(107,0xae04e02100b804401900b804000c004),(108,0x4d80fe03801b80c803e019),(109,0x1f20e10680330192088),(111,2089179),(112,0x2ac05e02b815406e019),(113,0xfe06702f0148076037),(114,0x22c05600f006002e012),(115,0x1e80ed06c03541a40cd),(116,0xff070035819c09e),(117,0xd7061028813e097),(118,0xd706102dc144097),(120,0x1ce0d706a832416c0a3),(121,0x6b028c13c097),(122,0xeb05d828c14209d),(123,0x6b02d813c097),(124,0x5d02b01560a7),(126,0x2a805802a8148092014),(127,0x7003441960c8),(128,0x7f82dc16a096),(130,16712114228),(132,0x7502d00c6034),(134,0x6940b0038010006402c008),(140,0xbf01fc0bc02f),(142,0xc2051027c13a09b),(145,0xc205d828813a09b),(146,0x7e83b81d80e1),(148,0xc205d828813e09b),(149,0xdb061028813e09b),(151,0xdb06102ec14409b),(152,0x7f839c1bc0bb),(153,14295916706),(155,0xbe01f406a02d),(156,12080865429),(158,0xda06a02a00fa028),(159,0x2d406e03601ac0ce02a),(166,0x3e41cc0e106b034019c0c9),(167,0x26c07f01d80e006e016),(170,0x4e81f00ba05a017c07801f),(171,0xba051827813809b),(172,0x5f826c07f01c00dc06401f),(178,0x1c20d806b834816e09f),(179,0xda05f828c13809b),(186,0xbe05c02dc15e0a3),(187,0x6200fe04e01f80ec020006),(188,0x13605b00e006a007),(190,0xee07003381900b0),(193,0x70028413c09c),(197,0xbe05b82c815e0a9),(198,0x12a036818c05c02b),(199,0x4dc0c40320150098048023),(203,0x7c836c1a80bb),(204,0x1dc0e706302d815c0a8),(206,0x4d00aa03c01a80c8048019),(208,0xee073838816e0af),(210,0x6d834819409f),(213,0x24803401600a004a022),(215,0x1aa0cc05b82d4146095),(217,94569275629730),(218,0x1c00c805a02c014a0a2),(219,0x2fe06e035818809402a),(222,16040943774),(225,0x67027010806e02700f0048020004),(226,0xf4075836c1860b2),(227,0x24c06601700a004e022),(228,16980582583),(229,0x73833814609e),(235,0x1ae0c906382dc16a09e),(236,0xfc07003681ac056),(238,0x1b00d706a83401920c3),(239,0xb605702a014e0a2),(240,0x7682d014a0a2),(241,0x1f20ee07303801aa0a9),(243,0x2fc0eb05d828c0fe05e),(244,0x312055029808800c004),(245,0x3a81780bb05a82b014409a),(246,0x1980b50548298138088),(248,0xc805802a414c0a4),(249,0x39c1840b805b82d01640a9),(250,0x75839c16e0a9),(254,0x1ce0d706382dc14e09e),(261,0x7703ac1c40ad),(262,0x1bc0d806b834819e0c9),(263,0x75839c19a0b0),(265,15772475558),(266,0xec075836c14609e),(274,0x14402a012c090045),(277,0x1d60db06a82f81760b5),(278,0xea05702ac14a0a2),(279,0xbe05d82c815a09a),(281,0x3e41ce0b705a02a4144088),(282,0xee076034017a0ad),(283,0x5e82d014a0a2),(287,0x7c83841aa0b7),(288,0x12a01d00b0056027),(290,0x7f83d41dc0e7),(292,0x77039c1ae0c3),(293,0x6c0354188094),(294,0xfe06202f0148076037),(295,0x1d80eb06403141840af),(296,0x7383881620af),(297,0xf907382e016e0a9),(298,0x73832c18609e),(300,0xbc05d82c815e09a),(301,0xf9073834c16e0a9),(302,0xf907083201680a9),(305,0x7e039819007c),(306,0xe006883301900c7),(307,0x1fc0dc06c035818809403e),(308,0x73838819e0cb),(309,0x1fa0e005d82c815e0a9),(310,0x1880b00570290118064016),(312,0xd506602d41640a9),(313,0xe706702dc16a0a9),(321,0x4d80fe05701d80e006e019),(322,0x1a1031015406e013),(323,0xfe04e02600fc07602c00e004000c004),(324,0xe706b032014c0a3),(327,13020602547),(328,0xe006f83581960bf),(331,0xe706482dc1660a9),(332,13020651699),(333,0x7303841bc0d70690338184096),(334,0x7c039c1c00de06b83501a4096),(340,0xaa01600aa05202200d4066025),(342,0x33204e0170078020006),(351,0x1980b805a82a4138094),(354,0x5c02a414c0a4),(356,0xe705c02d41520a3),(358,0xe106d83601ae096),(359,3416373),(360,0xf407583481760a3),(361,0x6b01800be05a02b013805c01e),(362,0x1d40c205f02ec14409f),(364,0x136073035817403e01c00dc064029),(367,0x1d40c205d82dc14409f),(368,0x3b81ce0d706302fc16e097),(382,0x7382dc16a0a9),(383,16711606453),(386,0x73831814c09e),(389,0x31017e03f81b80ae04e01d80b8020006),(392,0x1fc0dc06202f014807c032),(394,0x5d0270136097),(395,0xbe05e02d41520a0),(396,0x70837c1ae0ae),(398,0x1fc0ea07303200de048),(404,0x7c01880bc05802b8148076037),(415,0xfe06702c015c0a404f),(418,0xbe01f407602d),(421,0x2600f40740340160070020004),(422,0x1f80ed06602f81700b0),(424,0xbf81f40d803c),(427,0x3d01980bb05a82b4134094),(428,0xb205100d806202a012c090024),(429,13691756725),(430,0x3f81aa0a903f00e406a019),(432,16980213949),(434,0x75839c15e0a9),(436,0xf4075834816e0a3),(438,0x3d01840b805a82a0144097),(441,0x6140fe06f0358078020006),(450,0x7f83b81c20bf),(451,2089185),(454,16980484252),(455,0x26805501b80d4048019),(456,0x3d01ce0e306a82f01700b5),(457,0x1ac0bc05802b814808c032),(458,0xfe06782fc1740b6),(462,0x1f20f407083601a00bf),(467,0x5e02d41520a0),(474,0x5b82bc152096),(475,0xd08114086032),(476,0x34207d02a80ec06a011),(478,0x2ac05e02c015c0aa046),(479,0x2ac05e02c015c092043),(482,0x7183301900c5),(489,0x2a811406a02500e0048020006),(490,0x288054026012008a042),(495,0x66032018a0c2),(496,0x3b01d60e206d03301840aa),(498,0x21204c0160070020004),(502,0xce05e02c015c086032),(504,0x28c056027012008e042),(505,0x1980960480238088024004),(514,17114693807),(515,0xe6067032018e0c2),(516,0xe606b032018e0c2),(517,0xe606b03381900c7),(518,0xe606b033818e0c2),(521,0x4d00aa03c01a80c8052019),(522,0x7a03601ac0d5069034419c0c7),(524,0x6d834819e0c7),(525,0x1dc0ec06c832418a0b0),(527,0x1ce0cf0668324188088),(529,0x7c839c1c20c9),(532,0xf406b835419a0c9),(534,0x14a02d0138096045),(535,0x7703881bc0d2067833418c0c3),(547,0x73838819e0a6),(548,0x16a0a501b80d606202d013808402a),(549,0x26805501d80e006a01d),(556,15973589168),(560,13624737989),(561,0x2700fc0740360170078020006),(563,0x14a02f8168096045),(564,0x2ac05802b814809e016),(565,0xf807503980fe06f),(566,0x2ac07f02d81600ae016),(570,0xeb070837c15e0a1),(571,0xdb05f02ec16a09f),(573,0x7f03e415007e),(578,0x13607303581740b6054015807c038),(579,0x6b030c13c097),(580,0xe705c02bc152088),(587,0xe006883381980c8),(597,14698569890),(598,0x6140b405602a014c084012),(601,0xf506d82ec13e097),(602,0x1d80eb06f036c1760b3),(604,0xe707083601ae0c3),(605,14430134434),(606,0x3f81f00da06b01b80b0016),(607,0x6702fc1760ae),(611,16711876791),(612,0xf506f82e016e09f),(616,0x1f00e106f03581a80a0),(618,0x3e41ae0d5066032018c0b6),(620,16040911006),(622,0x1a002f01600ae04701c00dc04c019),(627,0xd6064031c1840b0),(629,0xdf06c832018e0c2),(630,0xee075832018a0aa),(631,0x1ce0e206f835c19c097),(643,0x7c03801a8059),(645,0x7c835416c036),(658,0xcc05d82c014009f),(660,0x7c0350190045),(662,0x7603841920a9),(672,0x1ce0e106f035c1a40c9),(674,0x2a805702a811006a019),(685,0x26805501d80d404801d),(686,0x7703ac1c20cd),(690,0x2ac067030815c0aa04f),(694,0xe706b8354192096),(698,0x7c83841680a9),(699,0xd606a02a00a6028),(702,0x7c835c1920a9),(705,0x1a1035819c0a4032),(707,0x7f83841be0ae),(708,0x7f02f01600ae05201d80dc052019),(710,0xbe81780b005701c00dc04c019),(712,0x15606b01600aa007),(713,0x1ce0e306a82e016a0a8),(714,0x7f837c1ae0ae),(715,17114603707),(716,0xfe070037c1b40d6),(717,0xe006f835819c09e),(718,0xf4075834816a0a3),(720,0xca06303101860b3),(723,0x7c839c1ae0c9),(724,0xf4070835c1aa094),(725,0x5580fe06702d81600ae049),(726,0x1fc0f907a038016803b),(727,0x7c83d01c20c9),(730,0x3841be0d106602ec1600af),(731,0x3a817c0bb05902b814409a),(736,0x6d03301960c7),(742,0x7c836c1a80a9),(744,0x39c1c40d206503241880c3),(745,0x1a1035815c086032),(751,0xf407103481840bb),(752,0x1880b00550290110064014),(753,0x8c01600aa03801a806402c008),(755,0x12a03500b8056025),(766,0xd8067832418c088),(770,0x68832415c09e),(778,98966516719765),(780,0x70836019a0a0),(785,0x1ce0c805c02dc1600a9),(797,16711852086),(800,0x5f00fe07d03781ac0c203500f004000c004),(801,0xeb06d82f41640a204f8274134096),(808,16980582584),(810,2072820),(822,0x1fc0c205802b811807c016),(827,0x7a03841bc0d806a834815809c),(829,0x1d60e7071032415c09e),(830,0x1f20e706b834816e0a9),(832,0x5f01740b605a01f40d8036),(836,0x1d60db06b032c1900c7),(847,0xd801880a4032),(859,0x7e83b01780b5),(862,0x5802a814808803800c8058028008),(868,0x3e41cc0d706a832018a096),(870,0x7083601ae0cf),(874,0x7e83d01d60bc),(887,0x30a042011004800c004),(888,0xf407383481760a3),(889,0x312042011004800c004),(890,0x7e83341920b0),(891,0x31a042011004800c004),(892,0xee073831815e0a9),(893,0x73019809c04c01700b003c01c),(894,16711950549),(895,0x32204c0160070020004),(896,0x5f02d41520a0),(897,0x6f82f016009f),(898,0x5580bc05802b814806e019),(899,0x1a5031015c0aa032),(900,0x27407d01f00ec06a01a),(901,3547445),(902,0x6900fe07d03781ac0c203701a804000c004),(904,0xbc05d82c815409f),(905,0x30804c0160070020004),(906,0x6a02ec152054),(907,0x31804c0160070020004),(908,0xd406982e016a0a4),(909,0x32a04c0160070020004),(910,0x6c40c40320150098048023),(911,0x30a04e0170078020006),(912,16980541627),(913,0x31804e0170078020006),(914,0x7083601a005f),(915,0x6600b405602a014c084012),(916,2072757),(918,15839396009),(919,0x26803c01c00d4032013),(921,3416445),(923,0xeb06d833c14409a),(924,0x3e41c20db06b8348174097),(927,3449113),(928,0x17e03f819c0bc04f),(929,17114710203),(930,0x7383581900b805b82d0152088),(931,0x30a05a00f0070036012),(932,3383639),(935,0x7e82ec16e09a),(936,0x3d01d60d5069030816a095),(937,0x1d40db06282ec14409a),(938,0xd401880a4032),(939,0xce81880a4032),(940,3219749),(942,0x7c83d01b00b7),(943,0x7603ac1b60c3),(944,0xd806a834816a09d),(945,0x17e05f81fc0c2057),(946,0xe7071033818c09e),(947,0x26c07f01d80dc04c016),(948,3219755),(950,0x26c03801b80c805e016),(952,0xd281880a4032),(953,0x3e815c0aa04401d80dc06a019),(955,0xbe05c02dc1520a3),(956,3449141),(959,0x7c0358190059),(960,3449175),(962,3449143),(963,0x77039c18c0c3),(964,0xef070037c1ac09e),(965,3547447),(968,0x6d03581a8053),(969,3416379),(972,3547451),(973,0xb605702ac1500a7),(974,0xfa04c01f80f406c0350170078020004),(976,17114685662),(977,0x2ac06102d815c06e019),(978,3416411),(979,0xd601880a4032),(980,0xb4054027012c090045),(981,3219781),(984,12215083159),(985,0xd0814806a023),(986,0xf906f035c1aa096),(987,3219787),(990,15772475590),(991,3514711),(992,3514715),(993,0xd081880a4032),(995,3416421),(996,3449173),(997,0x3601880b00550290110048014),(998,0x15c0aa03e01e00dc06a019),(999,0xab03f81f80d606a01f00c2016),(1000,0xf907a03841be0d1),(1002,0x3101780b005702900ec06e019),(1004,0xf507383601ae0c9),(1006,0xbe81840bc05701c00dc04c019),(1007,0x7e03e01d406d),(1008,0x17e03f81b80b6057),(1009,0x7a83781b609a),(1010,0x1b00d70630308144095),(1011,16980467925),(1014,0x1ce0e306b82dc144097),(1015,0x6b02fc146097),(1017,0x2fc07f030815c076037),(1018,3449189),(1019,0x1e80eb07383481760b5),(1021,3449191),(1022,3481959),(1023,16644636775),(1024,3416427),(1026,3481963),(1029,0x9b03581a80b602a00e0064026),(1030,0xde06d834817609f),(1031,0xeb05e02ec14609a),(1032,16644882600),(1033,0xf907083401920c6),(1034,0x3d01c00b805a82c814209e),(1035,0xfd05f02ec1640aa),(1036,0xcc05f02ec16409a),(1037,0xe706b830c16c0a8),(1038,0xe706f035c1860a8),(1039,0xee075836c1860ad),(1040,0xf4073834816a0a3),(1042,17114652862),(1043,0x26807d01d80e006a029),(1046,0x7e83b01760b3),(1047,0xec07583281760a3),(1048,2810167),(1049,0x1dc0e7071032415c09e),(1052,0xd6067032c1900c7),(1053,3137883),(1056,0xd605a01840be034),(1057,0x7c83841aa0b8),(1058,0x30a057029808800c004),(1059,0xe6067032018e0c5),(1060,0xee07383881ae0c9),(1061,0x76039c1c209e),(1062,0xf906b832416e0a9),(1063,0x17e03f81ac0ce03e),(1064,0x1ae0be05b82c814c09f),(1066,0x4d01fc07e02a80f006e035),(1067,0x5f01f80ea07003500fa03c),(1068,0x13401c00d4046014),(1069,0x7383881ae0cf),(1070,0xe10648318188088),(1071,16980582569),(1072,0x76832018a0c2),(1073,0x3e41ce0c805b82d01520a2),(1074,17114603703),(1075,0x7c839c16e0a9),(1076,0x1a003f81b8076037),(1077,0x6a03200a8029),(1078,2072789),(1080,0xe003000e406a029),(1081,0x1d40e707103301960c2),(1082,0x1f20eb07382dc1640a9),(1084,15906726044),(1085,0xda06a016806a015),(1086,0x7c03801ac059),(1088,0xf907a839c16e0a9),(1090,0x26a03e01e00ec06402a),(1091,0xe106602ec16009f),(1092,0x1ce0c605c02dc152096),(1094,0x5d82dc152096),(1096,0x7e03801b40d4),(1098,0x7c83981b00c8),(1100,0x9a02d81680a803e80ec070036),(1102,0xf407583541860b2),(1104,0xf9073035c1aa0c806282d812e095),(1106,0x31014807803b01c00d4064014),(1108,0xea06d03500fa06a),(1110,0x17e03f8178076037),(1112,0x7083541920a0),(1114,0x6d835419e09a),(1116,0x5b02d0072029),(1118,0xea07003680fa06a),(1120,0xee07582f81760a3),(1122,0xd706702dc15c097),(1124,0x1dc0ec07583881760a3),(1126,0x7383881a00af),(1128,0x3b81d60e206d03381840aa),(1130,17114652847),(1132,0x6b03500fc053),(1134,0x17c03e81b0076035),(1136,0x17e03f819c0c204f),(1138,0x3b81ce0cf06302d81500a2),(1140,0x6d032015005a),(1142,0xc305d027813809b),(1143,0xff07c83d41cc07c),(1144,0xab03981900b602f01600ae052),(1145,0x70833815c0a1),(1146,2072825),(1148,0x26c07f01d80e006e026),(1150,0xff05b82d41640a6),(1152,0x26c03b01c00dc04c016),(1155,0x5b00e406a029),(1156,1523770),(1163,0xfc07501f00ae05201f00dc06a032),(1169,0x7e03981b40d606402a00ce03b01c00dc06a032),(1179,0x1fc0da054017c0ae028),(1180,17114710241),(1181,0x7c83841920b5),(1188,0x7e03200f8029),(1191,0x1fe0e006f835817c09e),(1192,0x1dc0eb07383881740ab),(1193,0xfc06401f00aa045),(1195,0xfc073032015007c),(1198,0xc805a019c068029),(1199,0xf5075839c1740ab),(1203,0x1ce0e205c02dc1640a6),(1204,0x39c1c20de06b83541a40cf),(1205,0xff077038417c0ae),(1206,0xe106602f81700b5),(1207,0x17c0bb0550274134095),(1208,0xce05c02dc16a096),(1211,0xfe07382dc15207e),(1220,0xe0064019c0c0029),(1225,0xfe07c83641ae07d),(1229,11274887192),(1232,0x5580ce05e02b812406e019),(1238,0xf907103541a40b2),(1243,0x6c03541880b3),(1246,0x1c00db06b034819c0ca),(1250,0xec075839c1c40aa),(1252,0x4d00fa05501d80dc06a019),(1253,0x30a055029808800c004),(1257,0xd402a00e406a029),(1258,0x7c83841aa0b5),(1259,0xec075834c19e0aa),(1260,0x1ce0e206b832416e0a9),(1261,0xe706b834c18c0a9),(1262,0x7c835c1aa0b8),(1263,0xee07603ac18a0c3),(1264,0x7603841920af),(1265,0x31004e0170078020006),(1266,0x4e02100b804401e009004000c004),(1267,0x9b81880a4032),(1268,0x17e03f81b8076037),(1269,0x5f02ec16a09a),(1270,0x7003681ac0b605a01880c003e),(1271,0x5f02f01700a9),(1272,0x6702fc14e09e),(1273,0x7e03b41d409d),(1274,0x5502280b004401c009004000c004),(1275,0x1fa0cc05481fc07e03b),(1276,0x31204c0160070020004),(1277,0xe006b03500c0053),(1278,0x7003200c0029),(1279,0xee07582ec14609c),(1280,0xf4075839c1a40b2),(1281,0x2fe07f01d80e006e016),(1282,0x4d80ae03e01c00dc064019),(1283,0xe0054018006a025),(1284,3481957),(1285,13423149080),(1286,0xe7071835416a095),(1287,0x7e83d019a0cb),(1288,0xff07c83b81ce0a9),(1289,0x5f80fe06b0338178076037),(1290,0x16a03701ac09402a),(1291,8456454161),(1292,0x16a03e81b80d604a),(1293,0x75839c1940aa),(1294,0xd505d82d415a0a9),(1295,0xee07583281760a3),(1296,0x26807d01d80e006a024),(1297,17114579131),(1298,17114603710),(1299,0x7f03e41e807e),(1300,0x3d01c20d50690330184094),(1301,0xf805b829c0cc028),(1302,0x1f20e706b82dc16a0a9),(1303,0xd706a832418c096),(1304,0xe005b0180072035),(1305,0x1880a403e01d80e006e026),(1306,0x1ce0e206b83241520a3),(1307,16712106165),(1308,0xfe07783a81cc09f),(1309,0x7083781aa0c9),(1310,3137879),(1311,0x185031804800c004),(1312,0xee073838819e0c9),(1313,3383679),(1314,16711852215),(1315,3416405),(1316,0xde06c035c1aa0c6),(1317,3514709),(1318,0x1cc0da06402a00ae053),(1319,16712106153),(1320,0x5c02a414c088),(1321,0x7c82a414c088),(1322,0x7c835c1aa0c4),(1323,0xda06a02a00a6028),(1324,17114579127),(1325,0x1ce0e206302d81500a2),(1326,0x5f02dc16a096),(1327,16711868627),(1328,0x7f82ec16a09a),(1329,0xe105f02f016009d),(1330,16711852201),(1331,0x7c83d01ae0c9),(1332,2039989),(1333,13893198000),(1334,0x7c83d01ae0d5),(1335,16711868629),(1336,0x5e02c013e097),(1337,0x1bc0d70690344192096),(1338,0x36c1840bc05d82c81540a2),(1339,16711901353),(1340,16711876821),(1341,0x17e03f81840ae03e),(1342,0x7e03980f8049),(1343,0xee073838816e0a9),(1344,15436677288),(1346,3514649),(1347,0xdf05e02ec15409f),(1348,0x73838815e0a9),(1349,16711876789),(1350,0x1e80d806a834819a0c9),(1351,0x2cc07f035819c08c026),(1352,0xeb07383881ae0c9),(1353,0x7c83d016e0a9),(1354,0x7383401600af),(1355,15973843113),(1356,15772475463),(1357,0x6800bc05802b814806e019),(1358,0xbe05b82c81520a6),(1359,15503581347),(1360,0x7c83841b60a9),(1361,0xe705b82c0152088),(1362,0x5b02cc13c097),(1363,0x73831814c06f),(1364,0x19d0310148076035),(1365,0x6800ae03e01c00dc064019),(1366,0x6f036c1aa09a),(1368,0x26803c01c00d406402d),(1369,0xf407103541640a2),(1370,0xe005401fc076035),(1371,0x1ac0310148076035),(1372,0xfd06c03541a4094),(1373,0x1dc0e705f02bc1540a9),(1376,0xbe01f40d603c),(1377,0x73838c12e095),(1379,0x17e03f81b80c2057),(1380,0x73831816e0a3),(1381,0xee073831816e0a3),(1382,16711590057),(1383,0xb805b82bc152088),(1384,0x77833814e09e),(1385,0x26e07f030815c076037),(1386,17114652894),(1387,0x4d00aa03801a80c8048019),(1388,0xfe07e03801a807e),(1389,0x3bc1d60e305f02ec16409a),(1390,17114521807),(1391,0xe706f035c1aa0c9),(1392,0xe705f02dc1640a9),(1393,0x17e03f818407601f),(1394,0xdf05e02ec16409f),(1395,0xee07383881520a3),(1396,0xec075839c1a00b0),(1397,0x26805501c00d4048013),(1398,0x6b02a00ce056),(1399,0x7002a00c0049),(1400,0xf407103481760b7),(1401,0xbe05d82d41640aa),(1402,0x26803c01d80e006a024),(1403,0x31015c0a403e01c00dc064019),(1404,0x1880bc05802b814808c032),(1405,0x6a02a00a8049),(1406,0x1de0e106802f016009d),(1407,15705358435),(1408,0xfd07083241780a9),(1409,0xff05e02dc1600a9),(1410,0xff07002dc16a0a9),(1411,13825990839),(1412,0x7c835c1aa094),(1413,0x5d02d8168033),(1414,17114603679),(1415,0x7f834015e0a9),(1417,0x2fc07f035819c0c2057),(1419,0x17e03f815c06e01f),(1421,0x2ac05e02c015c0aa016),(1422,0x1a50358154086032),(1423,0x27407f01e00ec06e01a),(1426,0x7703841920b0),(1428,0xec07383841be0d7),(1429,17114579103),(1430,15033704603),(1431,0x1bc0d806b832416a0b3),(1432,0x70037c14209c),(1434,0xeb05f02f01760a3),(1435,0x17e03f81ac0ce05e),(1436,0x7c83801b60d4),(1437,0x7083781b00d704f0270136096),(1438,0x1fc0ec07503981600ae),(1439,0x7383880de047),(1440,0x2f01600ae04601b80d404c019),(1441,0xdf05f02e016009f),(1443,0x1fc0c205701d80e006e019),(1444,0x4d00fa03801a80c803a019),(1446,0x17e03f818406e01f),(1448,0x5f02e013a09b),(1449,0xed07502b81560a2),(1450,0x7e02a00f8067),(1452,0x70837819a0a0),(1453,0x1cc0e005b02a00c0027),(1454,0x17e03f81b806e02f),(1455,14966972592),(1456,0x1ea0de06c035c19e0c9),(1458,0x5580bc05802b811806e019),(1459,0xe006d82d015003b),(1462,0x7c03801b407d),(1463,0x26c03e01d80e006e026),(1464,0xfe07003681ac05f),(1465,0x1f20d70680324188088),(1466,0x6d835419409a),(1467,0x31206102a80b0020004),(1471,0x4d807c03801b80c803e01b),(1474,0x7303500c6054),(1476,16644915299),(1477,0x7c83841bc0c9),(1480,0x1a10310148076035),(1481,16980541675),(1482,16711876777),(1483,0x7c83841920a9),(1484,0x73833c1920a6),(1485,0x7083781a009f),(1487,0x7003581a8059),(1488,0xfe07c03801ac05f),(1489,13691756731),(1490,0x3d01780b805a82c81520a3),(1495,0xfe07001f80b6055),(1496,0xa802a80d4050015),(1497,0x1d60de06d83541760ac),(1498,0xf9076835c1aa0bd),(1500,17114710175),(1502,0xd6068832018e0c2),(1503,0x1dc0e7071032416e09e),(1505,0xd8068032418c0a8),(1507,0x7383781ae0d205b829c13c096),(1509,0x1ce0d706382b814409e),(1512,0xe706b831c17e0b7),(1514,0x39c1c40b805b82c81520a6),(1516,16980476108),(1517,0xe707102dc1640a9),(1518,0x5e02ec16e09a),(1520,0xde06b835419e0c9),(1524,0xe106c033418a0a0),(1525,0xfc06682f41740b4),(1527,0xf407383481640a3),(1528,0x1fc0fc07003580f805f),(1530,0x1aa0bc05c02d41640a4),(1532,0xea07303500c6054),(1533,0x5d0278136095),(1534,0xec075838817e0af),(1535,0x6a02a00ce054),(1536,0x730350150054),(1539,0x27407d01d80d405401a),(1546,0x4e81f00ba05a00f807801a),(1548,0x1e80bc05b82d4164094),(1551,0xfc06b03500f8053),(1552,0x1d80eb07103281760ad),(1553,0x1f20f405e02d4164094),(1554,0xe005f02f016009b),(1555,0xce05d02b814209b),(1556,0xfc05a02a00f8025),(1557,0xde06d83481900c5),(1560,0x6f82e8136095),(1562,0xbc05d82e01640af),(1563,0x70836019209f),(1566,0xaa03f01ac0d405a01f00b0044),(1571,0x61028812e095),(1572,0x7c02d8076033),(1575,0x13a09501a807803b01900b004401a),(1576,0x7c03581a8059),(1585,0x1ce0be05c02dc1640af),(1586,92362533806097),(1587,0xeb05f02ec14609a),(1588,0xe7071037c19e0a6),(1590,0x3b01d60e206502ec16609b),(1591,0x76037c19e0b0),(1592,16644882632),(1593,0x76034017a0a1),(1594,0xd405a02a00a8025),(1595,0x7e03a80f8063),(1596,0x5e02ec15e0a0),(1597,0x75032015006a),(1598,0xb581880a4032),(1599,0x7e02a00f8049),(1600,0x7e032015007c),(1603,0xf4071034816e0b5),(1604,0xcc05f02ec15409a),(1605,0x7c03801ac0d506903201880b5),(1607,0xbe05b82c814c039),(1610,0xed05f02ec1640ad),(1612,0x27407d01f00ec06a02a),(1614,2089135),(1615,0x7083781ae0c9),(1616,16980476091),(1618,0x5f00fe07d030813809803f01d804000c004),(1622,0xf806702fc1760b7),(1624,0xc205f00fa04c01a8070020004),(1626,0x6602f816a0a9),(1628,0x1c00d606401fc0be048),(1630,0x1ae0c205f02e016e0a9),(1631,0xd706102f816e0a9),(1633,0x2280540298070030015),(1637,0x7083781a009d),(1638,0x7f83b816e0af),(1639,17114579119),(1640,0xff07e033817e07c),(1642,0x6602f415809b),(1644,0x34a0f806b01880aa032),(1646,0x4d80ae03701900a404c019),(1647,0xd406402a00ce054),(1651,0x6a01640ae049),(1652,0xab81880a4032),(1655,0xe605f82d814e0a2),(1658,0xee07303781ac0d006783281900c2),(1659,0x7002a00ce060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456132 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x293c46382f51195 0x14740224a838d62 0x1165ca830d04ee 0x2a0c510819f18ca) (w 0xee446f88f7059e 0x2a0e30880148773 0x2bd24e2c5d51389 0x2e5463a813d13a6)) (q (w 0xb3c1a1829f1326 0x2e5209ec49d0f22 0x1e443058a571326 0x1b6c13e85c70f86) (w 0x26442a389aa93a7 0xbb412949d393a6 0x104c15889591256 0x9f4488887b1392))) (q (q (w 0x94e167898d0686 0x257c31b855d0b81 0x172445486670f7a 0x4f436086a10f86) (w 0x1b6c129827d061e 0x2ec463a413d93a6 0xac4510829f104e 0xc34129c34304fa)) (q (w 0xb3c09e887b85da 0x3f4492413d8142 0x104c12e80fd8aee 0x13e4523829f0182) (w 0xd0c36385150a3e 0x15de167887b04fa 0x15dc485825d1335 0xa7c43d86c70a3e)))) (q (q (q (w 0xbd44934577859e 0xa7c2ba890d04a6 0x18c22bbc577059e 0x215c31c866712a2) (w 0xd0c365830f11ba 0x4f402e87330aee 0x21ec2ea885690f7 0x4f402e83430d96)) (q (w 0x46a09ec7330aee 0x215e2f3857780ea 0x21ee1788a031159 0x215a454c0451241) (w 0xdac1268c990152 0xdbc1038c9890af 0xda404f811b00ea 0x14dc2af88571152))) (q (q (w 0x1dbc3a68c4f0222 0x68c2f4871b0dfe 0x9f40cf8029034e 0x150c35883b90f26) (w 0x4dc308844f0aaa 0xd0c3af813d0962 0x81e39988dd0c72 0x12040ab821b09d9)) (q (w 0x1944de8b75034a 0x11841278c2b00c6 0x2c24269851d07be 0x81c15a80b909ae) (w 0x9f418784b10ebe 0x18e409e86b1059e 0x1ccc46e80150686 0x2564549892a82af))))) (q (q (q (q (w 0xad405182f105ea 0xb3c1a1827d15ea 0x81e35884c10f26 0x67c0d380451255) (w 0x1bfc3b78731040e 0x4dc0ab886f0e36 0x15542a1813d0772 0x237400a8611089e)) (q (w 0x11449641578e66 0x28c2103c19f034e 0x2bd4438892d1526 0xb3c1a18157040e) (w 0x240a0abc13d0d62 0xa7c45c892105e2 0x55c37e813c840f 0x28840cf8044827b))) (q (q (w 0xb3c48e847b06ba 0x37c02e8045827a 0x86e06f804482af 0x11ec4bb885512c9) (w 0x55c10d899901be 0x4f4167834301be 0x1b2c1c3889082af 0x151c4cc421b82ae)) (q (w 0x55c09e821b1366 0x3a2022c045027b 0x18cc276847914aa 0xd9c0b78c9903f2) (w 0x1f43d086690dd2 0x1e4c09e8639070e 0x11439988dd002a 0x3a606f8b6d008b)))) (q (q (q (w 0x19a41c2840512d5 0x3a602289c701d2 0x1254128807f03bd 0x1a3c30085ff091e) (w 0x21fc4f2407f8d1a 0x16c420a41579176 0xea45f5834c8437 0x18e454180e8849f)) (q (w 0x632074c73311ba 0x54c64c87090aee 0x131405e87c30236 0x156446e879304fa) (w 0x28c62785470e66 0x1c6c3a687310ede 0x9f409b87b30dfe 0x113c01383b90f26))) (q (q (w 0x1ccc1a1813b11ba 0x18441678343056a 0x9f439988dd002a 0x22ec51f8cb08147) (w 0xee43e180a30176 0x23742278027008a 0xd0c15a87330276 0x1bfa051c2cf04fa)) (q (w 0x113c1dc8731026e 0xed20a9c73311ba 0x8542cd801901da 0x52c3af8537116a) (w 0x1c08d89af0b4a 0x265424c81110a62 0x17e20c6c6ff0e9a 0x23841f788370ff6)))))) (q (q (q (q (q (w 0x1c4c34c8007095a 0x6f431842158cc2 0x16a428686a102ca 0x8542958b6d097a) (w 0x7e400581890cc2 0xc846038c4f050e 0x1c6c4e0876f031a 0x2584499813703ea)) (q (w 0xbd445d89cf132a 0x314178810301f6 0x126426280a502a6 0x1e4c00a86110146) (w 0x2bd407480450772 0x113c31c80b9004e 0xad4399813b11ba 0x2e167827d0686))) (q (q (w 0x14b400c804d159d 0x2c1c1d7824f02fe 0x19ac00a40a384ee 0x1ccc46e86390d1a) (w 0x15e44d140c5891e 0x28a43e187e3094a 0xa437b83b30b96 0x7c207dc4b11176)) (q (w 0x19644e08b2503a6 0x1e1441b86e51426 0x55406c80190bce 0x1dac08d814b00ea) (w 0x15244d780fb0e96 0x67c14f830f088a 0x44405c893304ee 0x2c7c1b58c99030e)))) (q (q (q (w 0x3044ca879312c2 0x24645a4872f0562 0x11400580c5059e 0x1f0a03ac34304fa) (w 0x1c37b85310b96 0x61c11080750e2e 0x258458f836b1932 0x2c01483b90f26)) (q (w 0x1cbc5a488bb0b4a 0xd0c13e82b10182 0x1e0228919059e 0x1a03ac3010145) (w 0x24cc03a896105e2 0x314365829f061e 0x2c0d380451232 0x29c0aa887a800f))) (q (q (w 0xc3c58f80a90236 0x1d340228793053e 0x113c11483b90dfe 0xa439988dd0686) (w 0x27c0c640758016 0x68c560875f189e 0xc040f781cd0fbe 0x9dc3e1807512c2)) (q (w 0x1dbc0d389330bd2 0x14ac2a785550e36 0x9f448c8b6d1372 0xa40cf83b90f26) (w 0x113c00582290c72 0x1b2c00388dd0686 0x273c003c733008a 0x6d2005c04501d2))))) (q (q (q (q (w 0x294c56681f70322 0x2b62014c30d04ee 0x289a03ac47b10be 0x11ea03ac0750d62) (w 0x97204fc0751542 0x28e23d8075159a 0x1d40518b9708f5 0x28e546806680eb)) (q (w 0x2fd2053c075139d 0x2a6183834f051a 0x9c205cc5d51521 0xa2c60c40c5851e) (w 0x1a342288bd881d3 0x175433386490c5e 0x765a8801c81f7 0x2542b3899311c5))) (q (q (w 0x40e27c88eb11fe 0x1f409dc54f11bd 0x108c47a88eb11f6 0x54e47b860f11b6) (w 0x1bea0aac3d9099d 0x13c02981530c16 0x1a4035805100da 0x14614588fc809f)) (q (w 0x14e06483d9136d 0x285a034c67104e5 0xd82035c5610ace 0x1b62968b010ca6) (w 0x5c33a8b9b0031 0x54e24a8b0f0b0e 0x16e20c3c48f0031 0x61a0c4c48f16be)))) (q (q (q (w 0x61e1d6869502fe 0x13c465866f1421 0x9120c6c8ff11ee 0x23d447b41918cde) (w 0xc344ee813a836b 0x23ec02788cb11ee 0x65c39c413b836a 0x151c47382cd096e)) (q (w 0x14540da88fb0982 0x85647b813b11d6 0x23ac10a86fd11bd 0x23ea09dc8f70276) (w 0x231a10ac1b50a8e 0x235c1a1836b0f9a 0x237c10a88e7032e 0x6d447d818d11ee))) (q (q (w 0x1faa10ac13b11c6 0x40c06e82f1021a 0x1bf436288c709f2 0x24c18682150d62) (w 0x13c46588f70122 0x6d447d818d0db6 0x234a048c13b11c6 0x232c47b809110ce)) (q (w 0x29a44674091809e 0x23da048c8f70122 0x151c46f809394f2 0x237a081c1b511f6) (w 0x23dc081851b0a8e 0x23aa081c1b511f6 0x6d447d81030a86 0x2b1c32c81e28207))))))) (q (q (q (q (q (q (w 0x140c04a87e91486 0x13c46588eb00d6 0x285c463813b11c6 0x24408188e700ba) (w 0x146c049404f91ee 0x40c473805d009e 0x122027c8f70122 0x96027802507ca)) (q (w 0x2d02035c6b11565 0x19e450840918a06 0x25612286c08127 0x134081c25d0051) (w 0x105c34a410d8d66 0x199c36387bd04ee 0x26ba086c10d061a 0xd7c35b413b91ea))) (q (q (w 0x182c3968932831b 0x23d424880fb1382 0x31c20dac3610c92 0x6d436c41e391ea) (w 0x3ee32480fb03c6 0x222a0dac8411289 0xdc01d84e90a06 0x37c46188af0ace)) (q (w 0x224c115803283c7 0xdc01d8b410ece 0x85606f88c30072 0xd9c10a8079112d) (w 0x22dc4458a7b0a06 0x1ff43c58837151e 0x78c3eb87db0f02 0xe401d88af0ace)))) (q (q (q (w 0x17435880df1186 0x1bf402e41e38be6 0x78e45d85f303c6 0x158403a8387115d) (w 0x2e5c44742158ade 0x886304860b113e 0x22bc47a8543117d 0x22ec0f188ab0442)) (q (w 0x22fc2a788a283c7 0x296402f85948443 0x1b9c5fe859480bf 0x15f444742298dd2) (w 0x229c304860b113e 0x223a0f1c8bb03c6 0x22cc2d3889f0c1e 0x2b34081422b83c6))) (q (q (w 0x22cc2d3804d0456 0x29a4449410383c6 0xf4435e80c10457 0x13f424d8035006e) (w 0x93e08188a71146 0xbc44478745112d 0x22cc534889305ea 0x103c026810303c6)) (q (w 0x93e445824f05da 0x1e744048ac10cc9 0x224c09b8b4113f2 0x2b1c4458a690aaa) (w 0x1e0439988370aa6 0x159c274866d0fa6 0x1bc01b883f0076 0x22fc03980710072))))) (q (q (q (q (w 0x1bf4457850111ea 0x40c453824f03c6 0x11444d4039809e 0x1f4c18480b11126) (w 0x22ac251821509c6 0xe446180df0d82 0x1bf445f88af0a02 0x22cc01b803b11ea)) (q (w 0x1ac408188a703c6 0x1f444f4039849e 0xbb40bc40458072 0x1e2c11086510392) (w 0x228c27d83bd0fb6 0x230c2b3803b008a 0x8ac08188a7115e 0x1f429f88a28077))) (q (q (w 0x22bc01d80df1156 0x42a01dc039113e 0x222c48380c109fe 0x223c44984c71146) (w 0x2e5c49d851f0dfa 0xd401b873b0076 0xe444f8103114e 0x164427f888a806b)) (q (w 0x229c01a87491146 0xd601d86fd0206 0xde1fe89db0a81 0x1fb201cc4d9177d) (w 0xc044ec88891592 0x333c00c403b87fa 0x13640bf88b0808b 0xd445d406f802e)))) (q (q (q (w 0x11656e8044806b 0x1c62eb85d901d5 0x1ce31b847911a1 0x25cc4e080e312c1) (w 0x31244b940e3939e 0xb9c3f782e28207 0x70e02781c282f3 0x72602780350c81)) (q (w 0x27e20f1c04f0e25 0x13c38b4215809e 0x16e027805a8443 0x1bfa115c04f0e35) (w 0x13c03d424f809e 0x13c156407b806a 0xd438f4251806a 0x13c39142ad809e))) (q (q (w 0x13c4f142cd806a 0xd43774309806a 0xd7e01a86f686bb 0x321b4c0350de5) (w 0xd4143400d806a 0x13c0bb4287809e 0x13c5bb4177806a 0xe1601a89ca86df)) (q (w 0xf4a0f4c03503d1 0xdca1dcc035009e 0xd2a1b9c035009e 0xd4652434b809e) (w 0xd442243d1809e 0x23e027808e87a7 0xf9601a804f13e9 0xc2e02780350615)))))) (q (q (q (q (q (w 0xfbe01a804f08c5 0x101601a804f0e19 0xd601a804f01ad 0x9b2027c04f02ad) (w 0x24c406e85050b9e 0x293430683e91206 0x25c41889a081af 0x24dc48f8903124a)) (q (w 0xd740f141579252 0x25042518942882b 0x113e1af82cc882f 0x78a231c5431225) (w 0x37c4d7447b8e8e 0x26e44d18ba10ac2 0x12f608187568903 0x14ea262c3830dd9))) (q (q (w 0x2e8a271c4ab025e 0x8740d28a870866 0x87600f80890962 0x10dc633864300cd) (w 0x8be0968335045e 0x1b7a27dcac11399 0x273c4e38b89036e 0x14c651c868c836f)) (q (w 0x14c43008659036d 0x114422a84270abe 0x7e4045844301be 0xcec16a819b032a) (w 0x20340b781a5025a 0x66c4d684b10532 0x20340b7833b05aa 0x65614c812d0962)))) (q (q (q (w 0x5b40cdc22f0349 0x65414c84b102de 0x16da0b7c12d155a 0x1a94259837b0336) (w 0x7c09680890962 0x10fc0d2419582de 0x2020cdc16f0962 0x1d4c26b821d00c2)) (q (w 0x5bc00f812d0962 0x66c1bd8477032a 0x2a20b7c12d155a 0x5b45524195835a) (w 0x13640d080188337 0x73c14441a590b6 0x87630689b4836f 0x8be4bd860d133d))) (q (q (w 0x4ca10ec21d12fd 0x175c2e841b7836e 0x110e04184d28513 0x5e20eec50f03b9) (w 0x22843644179852a 0x15b433884ee88a3 0x166a23bc84915be 0x2bca259c08d0112)) (q (w 0x168414c44ef851a 0x1ba4148862e8a63 0x29542288b088523 0x2244534857488a3) (w 0x22422bbc13b14ca 0x4ee09d85a50982 0x263403e857711d1 0x108c4d5413b8276))))) (q (q (q (q (w 0x24ac307860b12fa 0x745ee45778aee 0x76181805506ee 0x123c24988870031) (w 0x15dc4d4457d8d26 0x15de4d7813b8276 0x134a2c3c3fb0bf9 0x2f522c8c6a10d4e)) (q (w 0x166e180829703aa 0x8d2098c13116e1 0x12d43198a7501fe 0x6f43268211103e) (w 0x5bc2588bb305a2 0x1d406f813a81ff 0x24a411ac5670ac2 0x8d44cf44b5925a))) (q (q (w 0x1ac40504235936a 0x159e3078cb88ac3 0x2f605e80c30829 0x3fa061c7690611) (w 0x157c0cb86b100fa 0x16b207fc6db16e2 0xcc36d841594d2 0x293a07fc0ff0d62)) (q (w 0xcc5348005021a 0x1e845b8802f032e 0x1e8403a80ff0abe 0x1f42b3402f8abe) (w 0x293c06f8075096a 0x81c49140ff8d62 0x2b5452782cb046a 0x1ac4365807d0c76)))) (q (q (q (w 0x2dc4511803304fa 0x28dc07f81b50abe 0x182c11a40ff8d62 0x158452784b515aa) (w 0x43603a80df0abe 0x43436d8b3916e1 0xe6c5af40ff81fe 0x19bc412809519a2)) (q (w 0x4364ab809595aa 0x2a4c4b1827b122d 0x2094049824506ce 0x10c4d284a30cde) (w 0x2b344a680df0276 0x24e4c38a7d021a 0x1afa086c2570f35 0x224204ac09511de))) (q (q (w 0xe1c06f80950a3a 0x2b4c0a740938126 0x6d61b981e2812b 0x24d4307807d130d) (w 0x2e5463f423594ca 0x4ec24e85e0848b 0x265c4e1805d0b8e 0x9144c34257846a)) (q (w 0x291c5348c3c848b 0x24c4e8846d0fa6 0x258c4d280dd046a 0x17344d8446d9236) (w 0x265c4a9851508da 0xa412284f9046a 0x9164c38c7f009a 0x261c11a85cd18fd)))))))) (q (q (q (q (q (q (q (w 0x261c5168a7c88db 0x12d61228949126a 0x19f428480c104ad 0x265c4a989871236) (w 0x297c13e8245046a 0x252449a84b5129a 0x2aa43e28c3c84af 0x4ec24e8953129a)) (q (w 0x269427e846d18ee 0x261c11a899704ae 0x2fbc431425794d2 0x29a4131888104b6) (w 0x91412b89750526 0x8ca12bc98718fe 0x320453e8875052a 0x9144c3804d14d2))) (q (q (w 0x4a419a423384ae 0x25d419e801c848b 0x12741678b91056e 0x7611a89970276) (w 0x224212bc58116c1 0x2d5212dc23500ba 0x270c12d851f172a 0x29dc448425b8466)) (q (w 0x8cc12d8423046a 0x13fc2c4808e84c7 0x138454c8c76852b 0xacc3ba87490eae) (w 0x34c3e987ce88db 0x25d40cb8055003a 0xc0c236869b04fa 0x30a417a829512c6)))) (q (q (q (w 0x26ec5f88263126a 0x269460f84ff0846 0x220c48d85a70182 0x2534119899713a2) (w 0x24c11a825b14d2 0x2bba02ac8f5003b 0xa6026897f0052 0x1362049ca4f1501)) (q (w 0x1a942ff82e50702 0x256c03c83030d42 0x34c1f189130e0a 0x1f4c5cf8b1b077a) (w 0x29a40198945027a 0x27ec07f899d032e 0x4f626080a10982 0x4f4260805d0141))) (q (q (w 0x26d44268cf68143 0xa405085170fb2 0xe3c5ca8a06827b 0x256c13d87570eea) (w 0x4ec24e8913027a 0x1f6402e89b50b8e 0x28428b84c1020a 0xa40508a670052)) (q (w 0x28651e80e08053 0x253a014c54f0051 0x13da070c6eb0992 0x116c4f0413d85c2) (w 0x109406dc0db0032 0x2e545c5804b0b0a 0x147c24a8a6704ae 0x11f40a642338052))))) (q (q (q (q (w 0x12542118b8b1026 0x8ce0148233029b 0x16042c280db16e5 0x2e5c5c5814d0096) (w 0x1a2450d40db892a 0x84c3de820b01f2 0x16fa07cc5d50cce 0x13ac5de84e7074a)) (q (w 0x1f4429c414d8a2a 0x77c04488cd11da 0x27cc0a6801f078e 0x1b042ff860100fe) (w 0x1fe35f851501f2 0x1de452189e91131 0x2bda0a6c8291046 0x24144a0836b0936))) (q (q (w 0x2c2c46e86810212 0x17143834235802a 0x22b40ac807f05a6 0x196432e865f1132) (w 0x5343bc87851486 0x31ec11a88291046 0x2c2c28a82ed01f2 0x65c35f86c10066)) (q (w 0x1b2c2d2852b00ba 0xa41c3807504ba 0x4ea03fc2330982 0x1fe03f80f98a8e) (w 0x4ee45c8207123d 0x271203fc07900fd 0x1454263414d92be 0x94c209820701fa)))) (q (q (q (w 0x8cc01487c90ef2 0x65c019834304fa 0x1fc08280c10982 0x18e40a6801481fb) (w 0x17403f810511ba 0x53626081970066 0x3f420985091249 0xcc1a1827d0466)) (q (w 0x1fc08284c1032e 0x282c0a688290ef2 0xa203fc0f90466 0x29a403f823304ba) (w 0x1fe13488388053 0x124c2478b0712d9 0x9ec3b640f985f6 0x12ec07684f481fb))) (q (q (w 0x144c1fe8ac90972 0x6044f881ec829b 0x32d41ad83a702c2 0x29620f6c48f0926) (w 0x142c4aa4207929e 0x8ce47a89630052 0x1f4288807f1435 0x4343de85d50d7e)) (q (w 0x1ae43fb407f8426 0x2a5c0b084d8846b 0x58613b83a9074e 0xcec45a82170031) (w 0x5bc3af8299025e 0x4cc35c844284a7 0xf74063806684af 0x96e09984cf09a6)))))) (q (q (q (q (q (w 0x6b4637813301cd 0x1ae41d482c1160e 0x976145827104ee 0x6b415e813309a5) (w 0x15c12b42638d72 0x1ddc02bc6b90266 0x18642dc825d0732 0x976145827101f2)) (q (w 0x2354586867f0031 0x191410a42699272 0x9dc18383a8852b 0xb4e1bc84be8583) (w 0xb8636c8ccb0719 0x4941c6868b14c5 0xe8c349412585c2 0xd8424986530b7e))) (q (q (w 0x3540e14125824a 0x2f620e1c14f01b2 0xd8457e42e196b2 0x1a143438653071a) (w 0x1ae40aa82568747 0x55412d43a58266 0x50400d41558266 0x96e59a8c6702d2)) (q (w 0xef617d828b05c5 0x1652022cb2b0089 0x6ca022c045193a 0xa3416382c3060e) (w 0x1a1c41641b3869e 0x1ba43c48ae50e06 0xb1e1aa837d0dd6 0xd7a1e3c8d50b29)))) (q (q (q (w 0x11341ea44138502 0x110e0068726884b 0xb540768bc705d5 0x2bc450085d90bae) (w 0x177446442d58526 0x11b604084d6889b 0x1c5225ac02900a9 0x12fe47a801d0052)) (q (w 0x131e03c86af1121 0xb443544e1832e 0x74014892709c2 0x291425f80790d5e) (w 0x13ae3d485f089c3 0x12c4168873705a5 0x114c26b44f58d62 0x13f628d85ba88a7))) (q (q (w 0x308c40780af0ea1 0x1ac4146889d069e 0x1f42458cf4815f 0xe742cc44ff8f6a) (w 0x1ac422e84cd0fca 0x19c27f847308fa 0x3da063c0c7188e 0x18a406380b71612)) (q (w 0x175410886270c5a 0x1ac414c85df0672 0x13d41bd82d30266 0x18da063c4e106fa) (w 0x176c21d832b0cd6 0x3de16986b1113a 0x277428d854313d9 0x31c2e283970d86))))) (q (q (q (q (w 0x1f9c00e80f70bbe 0x15dc1b386b109c2 0x2be09980af09ea 0x2bc407835310f1) (w 0x31c4eb82d2818f 0x1ac405782d10432 0x1e9441a81e6815f 0x11bc27e8b710a66)) (q (w 0x44450f8073084e 0x12642ee889d065e 0xcb416980f50aee 0x12c403a80af02ce) (w 0x1ac416884af06fa 0x59c03183e10196 0xcbc16885dd0962 0x1ac4057832d113a))) (q (q (w 0x1f427684d680e7 0xcbc169866b018f 0x1ac444e8133015a 0x1ce057832d00e6) (w 0x230409986b1018d 0x4e44b740af80e6 0x1cc14682990102 0x2b419d40c7815e)) (q (w 0x2bc06380cb913a 0x2be03988c10d62 0x22d427183310389 0x5bc5d9801908f2) (w 0x1662063c2170422 0x115c20484830dd2 0x164426b851b0a3a 0x4a400c862d018e)))) (q (q (q (w 0x48c0338b09042e 0x227405680af0422 0x1ac2ea81330d62 0x1b0a07ac0731182) (w 0x33a427240f78742 0x251413d81398946 0x27ac0b3c54303b2 0x3d42e2823301a6)) (q (w 0x15dc03584e109f2 0x1cc46080af018e 0x144400e802f0d62 0x59c11941c58a36) (w 0xbc2bb84e109f2 0x59e28d8511003a 0x86628d80dd08c5 0x8644cf8a4f15d9))) (q (q (w 0x71405b875102ce 0x3d42e281330466 0x1ac2ea84e1113a 0x230405780c70aee) (w 0x144400e86b100e6 0x5c400740b791ea 0x2fa42cc41678906 0x10243a180f702ce)) (q (w 0xf1422b8c4708a2 0x2dc26784d302aa 0x175431680f5066a 0x4cc270889d00d6) (w 0x2bc06382170422 0x1ae35880731182 0x1e2c16d854316b5 0x128c47882190fb6))))))) (q (q (q (q (q (q (w 0x1a2c1d482ed0042 0x5ec30380190906 0x19c527814903be 0xf6c1e183c113be) (w 0x9e42bb82170466 0x7401784e10662 0x13e43a185990fce 0xc9c37e8a790a3a)) (q (w 0x31c03586a90532 0x230405782110d62 0xffc049402180e6 0x4cc01084d68127) (w 0x8635880731182 0x6421d80930a61 0x1334040814302e2 0x29e428e80b30042))) (q (q (w 0x13843a186fd0b32 0x1cc46080c7042e 0xa6414686a90d62 0x86057806b0662) (w 0x133a049c59902e1 0xf0426a40af93be 0x39c26780b787b2 0xa640108511015e)) (q (w 0x1384460813300d6 0x342010c0730d62 0x2ed419b887900c2 0x144401080730c4a) (w 0x3082030c6b1095e 0x1ae35482990786 0x8442678b090196 0x12bc168851100e6)))) (q (q (q (w 0x31b2057c0610d62 0x2b444e85db086a 0x22741468080815b 0x32e3588b09018f) (w 0x34614c8adb0bbd 0x19c58480ad0196 0xb440108073015e 0x18603086b1095e)) (q (w 0x14442678063016d 0x342056c6b1095e 0xb4403080ad0246 0x1cc35884e1095e) (w 0x5ec0de40618042 0x18d444e83270292 0x1cc01080d10bb6 0xf0c26b40ad8d62))) (q (q (w 0x1cc01080d1015a 0x19e404940ad8d62 0x146c28e840b0032 0x18429884cf08fe) (w 0x1cc01080d1113a 0x133435f40938d62 0x2cc10b862b0126 0x51c0a1833704a6)) (q (w 0xb4403084e1015a 0x1cc01080d10bb6 0x34406380938d62 0x2b635880730042) (w 0x135c1ed806b00cd 0x34444e8093015a 0x1ae35880730042 0x1ac426b81470101))))) (q (q (q (q (w 0x24c1ed8c888127 0xa340358625066e 0x8403980d1113a 0x47c0de406b8d62) (w 0x24e43c802100d6 0x11b2056c83b0dbd 0x24c31a83c3051a 0x1ac444e83310bb6)) (q (w 0x18d41e1805900d6 0x22742ed83310126 0x6f202cc06b0d62 0xb4403580590252) (w 0x16f202cc0210d62 0x6c0ae825b0a36 0x319c2588b350282 0x6e03980590266))) (q (q (w 0x196421380ad0a65 0x79a035c075005e 0x20ba049c63906a2 0x1e8403a809300d6) (w 0x184010801d005e 0xcf412d85770932 0x319c2588b350222 0x6c03980590266)) (q (w 0x23d4448401b8fce 0x18da010c01b032e 0x2ffa017c10d0b82 0x16602a80290036) (w 0x15742ff802f0c01 0x1644c885d50cce 0xa400d84e1032e 0x6c38a802100aa)))) (q (q (q (w 0x2bea00dc0550052 0x263a010c9790e2a 0x23d4211801d0a86 0x12d40cb85770042) (w 0xbe2af81308043 0x8202cc6fd0041 0x1e8c494406194ca 0x86409c406b9206)) (q (w 0x29bc01784f903b2 0x172401086b10d7e 0x8cc13d801b117a 0x29a42a1894509c2) (w 0x14ac02c88f5003a 0x24b403e89fc805f 0x3c20c830480e7 0x9bc1cd839f016a))) (q (q (w 0x5bc258806109c2 0x3e01086b10d82 0x1a540be847111c9 0x184270807d001e) (w 0x136435884b10de2 0xbc2bb802102de 0x299425f400f80b2 0xa40078c010043)) (q (w 0xbe53788f5003a 0x8b202cc0c30409 0x1f44ae40618326 0x29a44a3893f123e) (w 0xa4082800f149e 0x24fa049c8f5003a 0x36c66f40ad8dfa 0x154014800f1322)))))) (q (q (q (q (q (w 0xc3442140af8dfa 0x15401480af0e2a 0x24b403e8988815f 0x2bc00789b5131e) (w 0x23d400e80290042 0x27c18e8ac68167 0x160c41b8a4d01be 0xb6c26e89830f0a)) (q (w 0x140c06e80910c1a 0x8413d800f0036 0x2bc47a801d01fe 0x24c17780b3005e) (w 0x1f42708233037e 0x244306890a8123 0x1e0c405409180fa 0x65c3c88bf90f86))) (q (q (w 0xbc00d81bf0122 0x74014827b001e 0x138411982ef11ea 0x150c2bb40918126) (w 0x20dc2028ac6816f 0x3f40dd844e8187 0xbbc13d80cd01b2 0xefc05d83e70f0a)) (q (w 0x1cfc3c0810b16ca 0x2dc06f809f0186 0x2454280804701ba 0x21dc4c8807d1302) (w 0x8cc1778091137e 0x24c00784e10036 0x23d400e80ff0052 0x11e059802f015e)))) (q (q (q (w 0x37c04f87810185 0x249448180d71342 0x24c4493885300fa 0x3c00d8047125e) (w 0x84270823304f6 0x7407f80930052 0x2cc01780af11ea 0x24a403e822e8037)) (q (w 0x74014801b1316 0x3c017802111ea 0xfd40cd8a2e801f 0x15da00dc28f165e) (w 0x33342ca402181be 0x2c3e9402f8dce 0x37c04a809e808f 0x72048c00f0066))) (q (q (w 0x15dc47a80938a86 0x242c06e82f30122 0x1f41198a65124a 0x2aaa048c6b100f2) (w 0x24f41b582ed0016 0x8cc361890b1616 0x8fc4ea851b00ea 0x1f44bf838700aa)) (q (w 0x1ac400780330122 0x2561868ab48123 0x2443588a6d12f5 0x36c002407d80fa) (w 0xcc28b8b951516 0x2e141264091801e 0x36c00e8b710052 0x1d4007803311ea))))) (q (q (q (q (w 0x8cc048805d0f22 0x1abc2d78414813f 0x24fa057c00f0066 0x1fcc41a800b14d2) (w 0x1d40078033131e 0x108c03e80291316 0x8cc04f80af003a 0x2a7204fc07d0122)) (q (w 0x75414b88350ec6 0xcc49f80050016 0x2444c58075001e 0x74014802d131e) (w 0x24653483030ca2 0x3c019802d0009 0x2e5c263402d85fe 0x27c048805d005a))) (q (q (w 0x11c382402d80fa 0x3fc4c5890d127e 0x2e7c00780330052 0x2364534838700aa) (w 0xb403e80450db6 0xb8c12f8594808f 0x1a9407086eb005e 0x8cc181838300f2)) (q (w 0xb60168387008e 0x1f401684b512f1 0xbc41868484805b 0x243c11986c306d6) (w 0x262c358823f0a36 0x2c3c1838700ea 0xbe007803300aa 0xc341b582d902ad)))) (q (q (q (w 0x8fc361823305da 0x1e0c13e840f0d62 0x12d401785ab09f2 0x15400587d30aee) (w 0xe1c03a800f0066 0xb42d58ce7005a 0xcc02a800b0fa6 0x1d425a802f001e)) (q (w 0x23c2023c577070e 0x264411f89150a0a 0xbc251856f008e 0x3c019800b0fa6) (w 0x12d42bb802d081e 0xbe1c3807500aa 0x103c10e8a4f1259 0x12d44c786b1005a))) (q (q (w 0x11c01780ac808f 0x103c44a402f896a 0x1142023c515005a 0x1ac43ae802d081e) (w 0xbc023898f0a22 0x23d42bb8093096a 0xcc28d8004805f 0x1ac452780df001e)) (q (w 0x1ac435f802f00ba 0x2b52017c02f00ba 0x69c0354047878e 0x20a43bc80731442) (w 0xcc00588dd0fa6 0xbb437e8a6f001e 0x1fc00a82330d82 0x74358802f00f2))))))))) (q (q (q (q (q (q (q (q (w 0x4243ea405591ea 0x1544a08417120a 0x13e400780330a56 0x1e403f82330d7e) (w 0x23d400e80ff0d62 0x156537802f0dfa 0x1bf402a8b670aed 0x1ac4527800f0066)) (q (w 0x3c04a803280ab 0x103c4c98520801f 0x1d400786c7005a 0x23d400e8029127e) (w 0x15d457d400f80aa 0x23d400e8029005a 0x10c007401d80aa 0xb420786bf0a42))) (q (q (w 0x3a014c01d00aa 0xbc00e80290322 0xa64122400f94d2 0x115c20d8496803b) (w 0x37c5b689cc8053 0x3c3ff402d801e 0xce3348938805f 0x25844d1832912e5)) (q (w 0x37c05b4043801e 0x1b9c114829080ab 0x192401986690d42 0xcc016405d9726) (w 0x3c43e402d80ba 0x17600785068067 0x2702035c00f1021 0x3c48c4073801e)))) (q (q (q (w 0x1e6007894a80eb 0x268a03ec00f1329 0x3c293407f801e 0x24e00789848123) (w 0x1aea04ac00f1399 0x3c4b0409f801e 0x2be00789c6815b 0x21fa059c00f0a45)) (q (w 0x3c4dc40b7801e 0x31e00789328187 0x3142065c00f1455 0x3c60a40cd801e) (w 0x35e0078c8a81a3 0x32b206cc00f19b1 0x3c3ef40db801e 0x386007852881bf))) (q (q (w 0x1dfa001c00f0005 0x3c26840f5801e 0x3f60078b8881ef 0x13a071c00f01c5) (w 0x3c14e404f801e 0x40e007810281ff 0x13ea082c00f0979 0x3c2404109801e)) (q (w 0x3e007846a823f 0x1e45680071069 0x29fc1e486a903e5 0x14f42bb4123807a) (w 0x4c629c85768253 0x28d2091c4d90245 0xc1c15f41418bb2 0x5263388a40828f))))) (q (q (q (q (w 0x25c20aac6a10721 0x12bc4b4415785f6 0x59e35a86d282bb 0xb1a0b7c4af036d) (w 0xdfc0c5417b8b2e 0x62e032835682fb 0x2c12015c02b07c9 0x175433d419190ca)) (q (w 0x600080348327 0x28a013c0270179 0x3240f940358a32 0x2f6239821a8147) (w 0x81a064c30704b9 0x154c1e841978706 0x58618381608337 0x15da0dbc4b10aed))) (q (q (w 0x12ac2bb41c5896e 0x79e21b857683b3 0x15da0f9c43f0aed 0x162c2bb42058862) (w 0x84621e8576840f 0x15da10cc5790aed 0x15fc2bb421b8af6 0x8a62c78576843b)) (q (w 0x15da116c4330aed 0x49c2bb412d825a 0x4860908576824f 0x15da117c4390aed) (w 0x4ac2bb412f825e 0x8ce29b85768257 0x15da11fc5350aed 0x14ac22042458a76)))) (q (q (q (w 0x96e295859e84a7 0x57212ec52b0b45 0x1140bd415d8b02 0x6e287801a82f7) (w 0x259a13cc1d30609 0x2292148c5d903b6 0x11e4129429784fa 0x18c431b801f0c9e)) (q (w 0x31a086c10d03be 0x14fc01041df8c16 0x21b403e429d8186 0xa7606f829d057f) (w 0x8ca163c60900e5 0x175c09785b70966 0x2c4c0398af10bb2 0xa4c06180af00fe))) (q (q (w 0x8fc618824485a3 0xb1e163809285b3 0xb6e19186170a65 0xa1a171c60f018d) (w 0xbfe191831f022a 0x37a181c7990649 0x63403c42bf857e 0x912186c27d060b)) (q (w 0x60a18ec3250222 0x1b4c35282e501de 0xd9c4fb83af00c6 0xc720c1c30104ee) (w 0x1e4c4008621084e 0x80c0c186e5106a 0x78a18ec5c903be 0xc74191c3850aa2)))))) (q (q (q (q (q (w 0x18e424c849b00fe 0x30c31f853f0c7a 0x1544143431d816e 0x30c05b807f0aca) (w 0xca617a8074864f 0x1efc193818303bd 0x1e418e8ab70622 0xc340078073031a)) (q (w 0x29c15f86390c7a 0x2bc2e4863f053a 0x70438e431d81be 0xc9e2e482030346) (w 0xe140f185ed0ab5 0x18f405b8079064e 0xdac188883d0c7e 0x172450988370ef2))) (q (q (w 0x3c18e818d015a 0xafc18680a700e6 0x18e405780df053a 0xc9e31c818c863b) (w 0x1e4c2ad847b0649 0x52c41b88350ef2 0xcae32c84d90dca 0x4ec0dd818f16dd)) (q (w 0xcac54b80ad018e 0x80c0d1824d093a 0xdac2e480b70012 0x78a004c079015a) (w 0xa141ae831f0682 0x20dc41a8b1d0f26 0x1e2c5bf8324831f 0xe143b8869f0f2a)))) (q (q (q (w 0x6ee10a81e30612 0x6ec1a088850ab5 0x2a5c063813b034e 0x1b9432c865d0cbe) (w 0xdac2e480b7031e 0x4ee0048079015a 0x44c0e380e505b9 0x112c58f803105de)) (q (w 0x1de43c287930682 0x20d439a875b03c6 0x126c0f48385106e 0x184c18886e50942) (w 0x1e4004813b0402 0x18e4056836b064e 0x18fc31e85c9016e 0xc42004c5f3014e))) (q (q (w 0x39606180b70646 0x392089c60f0125 0x29c31f863d0b92 0x132a072c2030c26) (w 0x6743be8a4b0bd6 0x130403a805d0182 0x18f406180b70646 0x60c06381a70c7e)) (q (w 0xfac013413b8c72 0x1c2c2a882b5050e 0x126c1c981a70d3e 0x2b8403f8b9f018e) (w 0xc4c36986a50276 0x18e410180e506ce 0x18f42e480c3016e 0x2426080a70c7e))))) (q (q (q (q (w 0x15442328286804f 0x1dc41888803142a 0x1fc5cf849b0726 0x29c2e480c3016e) (w 0x3bc07f40e58982 0x1b4c35081a50452 0x14fc09dc4c1038a 0x30a0c7c0c30c72)) (q (w 0x63c072419d8a7e 0x9c004863f0c7a 0x6ee424811281cb 0x71e18f833d0db1) (w 0xa1c18481510649 0x1efc2a88b1b042a 0x126c3b88ab70f2a 0x197c0c7807f173e))) (q (q (w 0x2dc01380e50cba 0x18fc31e85c90186 0x2600484c1014e 0x9e11482070031) (w 0xc3418e80090609 0x2bc06f829d057e 0x68c2ad40098c72 0x2dc184804f042a)) (q (w 0x31c13b8b3c81cb 0x1284072823d0c16 0x1cc3bc8771163a 0x4a20a8c0af0b92) (w 0xc943108111084e 0x2b40c18004831f 0x54441b884f06d6 0x15a42b580af00e6)))) (q (q (q (w 0x1e408f80c3014e 0xdac09d80ac82a3 0x34408882328277 0x80418482150682) (w 0x71418780af016e 0xd040da40d180f2 0x200c068831f031e 0x71405780b70f2a)) (q (w 0x128407240d180f2 0x172432f8771163a 0x1eec22440e58ef2 0x68c3cb800d100a) (w 0x17241a0855b063e 0x201a006c49f0942 0x1d34224811b0606 0x3402d824f0f76))) (q (q (w 0x1dc42e484a1093e 0x3941b783090402 0x54409d80d10ef2 0x15ac2b4818d00f2) (w 0x242af811f0ac6 0x30c05b8639061a 0x37c31f863d0b92 0xafc057829d014e)) (q (w 0x3631c8ca08013 0x2606f80091212 0x1ca006c00d01bd 0x18438840d18c16) (w 0x30403a40618112 0x46e097833a81cb 0x337202cc24300b1 0x9c119413b837e))))))) (q (q (q (q (q (q (w 0x60e13b81f082a3 0x206c40e82290349 0x18e40b380de831b 0x1b942b882ac82cf) (w 0x454309820103c6 0x20dc190831f022e 0x184c4f441158f2a 0x1d208bc771106e)) (q (w 0x11403c807f012e 0x1e2c08b80a70e52 0x1e6431c81c70d3e 0x289405340978d3e) (w 0x25a08bc36706d6 0x8ca04bc117093a 0x184c08883110abe 0x1a7c3cc831f163e))) (q (q (w 0x494339829a8223 0x8b41028315184e 0xb8411f82330732 0x44424d807f0432) (w 0x1b645ec833d06c6 0x8436980a70d46 0x18e407e8117012e 0x59c03e80ad015e)) (q (w 0x25e00481031212 0x37a088c2f100e9 0xdc41564097812e 0x360068096822f) (w 0x25e247821b0b7d 0x5fc11981c501ed 0x1a4a0b3c12d043a 0xa5a0c7c26f04be)))) (q (q (q (w 0x63c36986a5191e 0xd541b089090926 0xdfc03a80c1067a 0x1ca403c886d00fa) (w 0xc6424e86d9036b 0x71e436807d0432 0xbfc08a831b05b5 0x4562af845f0436)) (q (w 0x1d417680c1052d 0x6d408a80190992 0x1a7c3b887c10f32 0x242413e8ab70da6) (w 0x126c36c833d06aa 0x1f403c81c700fe 0x18fc053886d0e52 0x37c07e88650c7a))) (q (q (w 0x3405780b70c72 0x124c639400d8012 0x18e406f836105c2 0x37a004c00d0012) (w 0x2600486390db2 0xb92006c12f0465 0x8fa06fcc63118a 0x8fa08ac499093a)) (q (w 0x71e10881b58436 0xaac3d683d50be1 0x154c2aa84a500b6 0x1ccc3e181370d9e) (w 0x1e20f4c54f0f8e 0x72088c0ad0222 0xb4c00c801d9746 0x18bc10881f303ce))))) (q (q (q (q (w 0x8e01185d5089a 0x21a20f8c21105a5 0x1764573423d8016 0x83c1328ae88487) (w 0x176c317424d8f7a 0x27fc097425f83e6 0x4ca12fc12704be 0x99635c86ab174a)) (q (w 0x1ae41478ba50105 0x287c0318252850b 0xbaa129c01f13fe 0xa641bb81db01e6) (w 0x283c66a4297803e 0x1b5c11d823f0466 0xf64144423b8da6 0x1cc03681de8513))) (q (q (w 0x2f0a14ec073005e 0x144c33984950df2 0x76c0bc42ab87fa 0x26e0ad809a857f) (w 0x5e20adc22d0105 0x5e62578133039a 0x6d216dc05700cd 0x89430f41b5845e)) (q (w 0x8be50686ac844b 0xb7626b84610489 0x97e12f812d0379 0x13da0f3c1e7048a) (w 0xe241c580ed1796 0x176457882d50bae 0x9fc20942d595e2 0xf04342878685cb)))) (q (q (q (w 0x133c0a188610b86 0x50e1c686b51572 0x8fa006c1d90019 0x87400c42eb838a) (w 0xbc60e2854085df 0x13c217fc21b0031 0xb7a181c1c50432 0x6842ff883307ee)) (q (w 0x4b410e823285bf 0x96417f8232860b 0xc141c686d1024e 0x69217fc7210d46) (w 0x139a0d2c1d510a2 0xaa42f8430d8bae 0xaa63e38a470f86 0x32c0d2844701b5))) (q (q (w 0x534049860f018e 0x7aa06dc5f30526 0x5363d88c470316 0x16420c5cc7d0c39) (w 0xf8c55341a59586 0x8be257822e83d7 0x13c2189c2991929 0xc562af8563038a)) (q (w 0x37a18dc377102d 0x31a400c40df960e 0x19e42ea8bb9021a 0x43656a88d50042) (w 0xc763338649152d 0x6e41b381151465 0x18040c3890910e6 0xe8c36885250492)))))) (q (q (q (q (q (w 0x5fc2df82e10926 0x2a2442d83190032 0x45618e82770d42 0x6e42f8819f0305) (w 0x61e3aa8a331412 0x126424e82190475 0x1c84484836b030e 0x444056827b022a)) (q (w 0xc74004807900da 0x188a023c047014e 0x3f402341158602 0x45418e807d01c2) (w 0xe32023c27700da 0x5fc11982e10242 0x61e16983ac8243 0x50c396849317b1))) (q (q (w 0x1b4023850d095e 0x3fc3d88232808f 0x50e0e28a89004e 0x14fc0a186a10ca9) (w 0x9dc08a80c300fa 0x3540854115808e 0xe3c0d483b9004a 0x1c2c2a685510996)) (q (w 0x1e9c34f8a4b150a 0x1f206ac0c104f6 0x1c0c07f410b833a 0x1be430240ff94e2) (w 0xd8407f84d90d2a 0x5041fe86f50976 0x21b40238277022a 0x5fc1c083ae808f)))) (q (q (q (w 0x456023829c81ff 0x29ca0a1c047058d 0x1a8c0de8a710e06 0x192436a8a970e5a) (w 0x67613b86f506c2 0x2f62085c1150215 0x1b9211dc2770dea 0x20d416b81c30ad2)) (q (w 0x78a0e1c36b0f06 0x216411383850a9a 0x30416780310566 0x9ac0a8403184f6) (w 0x70a0a8c1c5024e 0x2b406a849f0062 0x30c05b81e50222 0x1e413e800f00e6))) (q (q (w 0x9c59682328063 0x714180817d0762 0x1f4018807481ab 0x3544848aff00ba) (w 0x42c36b86a502a2 0x9dc37a8361081e 0x67411d838d026a 0x29c02381150286)) (q (w 0xc6394886d008a 0x162023c56f0271 0x11a442c82b10446 0x1f4c385809b06d6) (w 0x1f0c34f8af70316 0x1f406680c10936 0x1fc03a80dd04f6 0x9f439480788137))))) (q (q (q (q (w 0xd9c1bb83111212 0x47c37a836113de 0x196c304829d0126 0x3ec05782770be6) (w 0xc04018807f0936 0xe0411b83a881ab 0x1ca40518123003e 0x35403980cb058a)) (q (w 0x3f413b81e50602 0x32e436807d01f6 0x1d403c87d5011d 0x30c08f8b9f0e52) (w 0x1fc03e849b016e 0x1d2047c0ad0062 0x9ec3d38a4b0a8a 0x1b439480e100f2))) (q (q (w 0x126c06580ad011e 0x3ec07e886d00fa 0x482047c03100fe 0xbfc36c40cb843a) (w 0x35639086a506aa 0x29641c18b43032d 0xc413b8301014e 0x84053410b811e)) (q (w 0x2ebc4cc4115811e 0x10a090c86d005a 0x3f40bd886d173e 0x128c01880a7023e) (w 0x23c08581150242 0x21b429f898a8217 0x42c4d3899d0042 0xb1a018c08f0062)))) (q (q (q (w 0x1b404780a704d2 0x2cc21040318062 0x17c404983cd0096 0xe4c3f883e30c1e) (w 0x2bc004827d1552 0xc406381a701f6 0x1fc24d8b9f023e 0x3282036c86d00fa)) (q (w 0x23e3a78127071a 0x2b24114812b0465 0x5241fe8765031a 0x242403680d10226) (w 0x195435086a3011e 0x1f2036c031018e 0x1b4436808f8a7e 0x3ec03c80fd0186))) (q (q (w 0x49c1c6406d8e52 0x19543528ca1066a 0x216c16940b386aa 0x2ce32a86a10166) (w 0x61432c83f30c35 0x183c52d85ff15d6 0x1a7c1f188030e16 0x47c24d8af90ee2)) (q (w 0x195435080b300fe 0x30c05b8111011e 0x3f400481a704f6 0x31c057860b00e6) (w 0x2b403e80790062 0x6e404c408f80da 0xff403a8603071e 0x1f40d3860f0126)))))))) (q (q (q (q (q (q (w 0x2be459f83108133 0x26403f811f0936 0x24241b586550d42 0x3f43058073011e) (w 0x9ec01880c70222 0x1f403c806d015a 0x662047c0fb014e 0x2354337839307c6)) (q (w 0x114039807f023e 0xc406380af0c16 0x1e403680ad04f6 0x26408680d08133) (w 0x1b40478021093a 0x17403e8031018e 0x24a02ec72910da 0x182c307807308ee))) (q (q (w 0x640bf83aa80db 0x1a8c065408f85a6 0x2b5c03a40998caa 0x69c13e8aa90eea) (w 0x5a414b8b528167 0x1d3c18d80db024a 0x1c8435286a106ee 0xe340c08c790746)) (q (w 0xb4c05a40cb86aa 0x17fc300809307f6 0x60463c80cb0c1e 0x328435083a3071a) (w 0x2cc48483550e42 0xc4063805d053a 0xc40638329093a 0x1fa05ac07d00f2)))) (q (q (q (w 0x31c059849b0376 0x242432a86a10062 0x26414e84d901aa 0x3f405a832900ba) (w 0xc4063807900fa 0xc6394886d01f6 0x3da02ec2771545 0x5fc2a38099843a)) (q (w 0x151c0b340b589b2 0x116c484841f0032 0x9d413786570166 0x125405a86950d1a) (w 0x31c17a860f0126 0x126c03a80950096 0xc407e807d00fe 0xc0407f81228167))) (q (q (w 0x151c10e40b584ee 0xfc08e817f02e2 0x1a340ed819310f2 0x2c1c1fb82130342) (w 0x24c0a485ff092a 0x2cc30785d50cce 0x1e403e80b5018e 0xbba059c031012a)) (q (w 0x19c0c08ccb012e 0x2c942ae820b04de 0x32e33385d5092a 0x1f0c57b86dd1535) (w 0x2405780fd0136 0x1fc24d8075019a 0x32a04dc27b00fa 0x25430780930a8e))))) (q (q (q (q (w 0xd4c0c340d18062 0x3543b9890881ab 0x21e4070848f0302 0x9dc54b80170d2a) (w 0x26c33380d1018e 0x1d4053807f015a 0x44404a807900fa 0xbc204dc0310166)) (q (w 0x151c18140b38432 0x8640e282d481a3 0xc404a85470006 0x31a06dc0790182) (w 0x27c06d82f5016a 0x1d403e80790136 0x144c06840b58062 0x72c09740d187fa))) (q (q (w 0x8cc0b38a6b04aa 0x8640e28277047e 0x30408885470006 0x344049860f018e) (w 0x2d403c809b012a 0xc403a807d0012 0x24c0fa82e2816b 0x177c00140d18172)) (q (w 0x2a5c12484bb0c72 0x44430780c70486 0x199c05c809301a2 0x1d406080b50baa) (w 0x26c04a807900fa 0x1f204dc031013e 0x8404a809f8a8e 0x13ca04dc0310136)))) (q (q (q (w 0xc6205ac219038a 0x125464f85c308ea 0x21e412f40d18a26 0x9408740db824e) (w 0x11140b9873d0182 0xd341d782a900ea 0x9dc1bb83010c72 0x1a74063840f0a5a)) (q (w 0x9ec056827d1212 0xc413f82810056 0x182c2e380950ab2 0x1e404d807300fa) (w 0x39415b40c18062 0x6a409b88290ef2 0x1e404a80c1068e 0x178a060c03100fa))) (q (q (w 0x91c2fc807509be 0xc2433181190dc2 0x2742ab8215004a 0x1f0c39e87d30ff2) (w 0x36424d833f106e 0x1cc2e380b700fe 0x2542ac80a7081e 0x86464f40258062)) (q (w 0x1f404a8547013b 0x1e401280e18062 0x26c039860b00fa 0x130c2f840258182) (w 0x1dec3ba8a090eae 0x191c1a381a9055e 0x1e404a80c1004a 0x26c03985c700fa)))))) (q (q (q (w 0xac3e540258062 0x18e4296402b8ab2 0x31c2e380950056 0xae01880730c16) (w 0x7ec03b83750dc9 0x286409f842d08ce 0x1de3238803106e 0x1cfc08380d31119)) (q (w 0x2bc32c82cb00ee 0xbdc1d781bd02e6 0xddc00b827702ce 0x242416582ed012a) (w 0x151c0248031018e 0x1e7c3dc870f0f1a 0x1f2c1e782e506ba 0xa94305802b0c8e))) (q (q (w 0x9f413f82810546 0x1f404a80b70d3a 0x29c20780730b8e 0xddc484402b8062) (w 0xd0c13b83a90093 0x17842f782b5067a 0x25430580c701ca 0xc42e387570eea)) (w 0x444176807d00f2 0xef 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,0x15c09c0420170088032017),(1,0x1740b403e81b0070014),(2,0xfe07002d015003b),(3,0xfe07d02f00ec06e035),(4,1917037),(5,0xd081f4076035),(6,0xde06102ec14405a),(7,0x7503980fe06f),(8,0xef07683841bc0a0),(9,14362566807),(10,15704498285),(11,0x7703841920a9),(12,13825851550),(13,0x1ae0d506482d816a0b3),(14,0x1980c205f02ec14409f),(16,2089050),(17,0x1dc0ec075839c17605a),(18,0x3f81c20d406482d00b0038),(19,0x6f835c15c05a),(20,0x7703b01c00d9068833818a0b0),(21,0x1fc0e607083501920b702c00e406a033),(22,2089195),(23,1638503),(24,253),(25,15034138713),(26,0x3d01c20d5069032415809c),(27,0x1ce0e106f035c1920a9),(28,0xe7071032416e09e),(29,0xe706b832416e0a9),(30,0xee073831816e0a9),(31,0xc205b828813e097),(32,0x17c03e81ac06a02d),(33,0x3581740b603101780b0052),(34,2089175),(35,0x1fc0c405b02c015c064016),(36,12819292218),(37,1376393),(38,1638537),(39,0x9c042017008803c012),(40,0x7f82dc16a0a6),(41,0xd806a832416e0b3),(42,17113784417),(43,0xd806a833416a0a2),(44,0x13807e03a01600ac04401e),(45,0x19902600b0038004),(46,0x7382dc152088),(47,17114521783),(48,0x1d40bc05d82c814a09f),(51,13691617436),(52,0xef07382dc16a0a9),(53,1884328),(54,0x71035c1aa029),(55,0xe707083541920a9),(56,0xe7071835c13e097),(57,1884262),(58,24),(59,0x35016806702c0148072032),(60,1474612),(61,0xca813805c01e),(62,1736788),(63,1753174),(64,0x6182d0138095),(65,0xd506102d4144095),(66,0xed073835416a0a9),(67,0xd7069031817e09f),(71,0x1c20ce05e02ec1700ae),(72,0x7003641ac0c8),(73,1638472),(74,2064508),(75,0x70833c14005a),(76,0x1c20d606a028013e05a),(77,0x7383841a80b4),(78,0x70835c19205a),(79,14228103259),(80,0x2fe05e02b815406e019),(81,0x1ce0c205c02dc1680a9),(83,2080894),(84,0xd505d82d41520a4),(85,0x7a03501700b505902a0144097),(86,1490998),(87,1917034),(88,17114652859),(89,0xe7070835c19205a),(90,0xe106c035c12c05a),(91,5),(92,0x75839c1ae0c9),(94,0x7a03841be0d606a83481a20c7),(97,1835104),(98,0xd5066030816a0a9),(99,1376296),(100,0x1c20d806a82dc16a0a9),(101,0xeb073838419205a),(102,14363033689),(103,14228349077),(104,0x7583841ae0c9),(106,0xce05d82c014009d),(107,0x3801ac0d506903201880b5),(108,0x1a506b01880aa032),(109,0x7582ec13605a),(111,0x1ce0d706702e016e0b2),(112,0x70835c1a80c9),(113,0x1fc0e605d02d80bc052),(115,0x1e80ed06c03541a40cd),(116,0xf405e02dc16a094),(117,0xd7061028813e097),(118,0xd706102dc144097),(120,0x1ce0d706a832416c0a3),(121,0x6b028c13c097),(122,14362935385),(124,0x70834416e0b5),(126,1917027),(127,0xe105c02dc16009f),(128,0x7f82dc16a096),(129,12483739699),(130,0x19d05d02d80c4052),(132,0xbe03f00d603c),(136,12215287865),(137,1638441),(139,0x30a07f02700fc06e01e),(140,0xbf01fc0bc02f),(141,0x30817c0bb05902a814405a),(143,15034138719),(148,0xde069032813405a),(150,0x5d827c13605a),(151,0xc205d828813605a),(152,0x6f032813405a),(153,14295916706),(155,0xbe01f406a02d),(156,0x1880bc05b02c015c064016),(157,0x4d80ce05701b80c8052019),(158,0x77039c1bc0d7069031817e0b7),(159,0x2d406e03601ac0ce02a),(160,0xe706b83241520a3),(163,0xcc05a82a4138094),(164,0x73838819e0c9),(166,0xf407503081780bb05b02d4144097),(167,0x26c07f01d80e006e016),(169,0x7f83841920a9),(170,0x1ce0e306a82f01700b5),(171,0x6702dc16a096),(172,0x5f826c07f01c00dc06401f),(173,0x35419a0cb05a828812a05a),(174,0xe7070835c1aa0cf),(176,0xec07382f016a0a9),(178,0x1c20d806b834816e09f),(179,0xe106a02ec13e05a),(183,0xe706a834c1900a9),(186,0xbe05c02dc15e0a3),(187,0x18803f813807e03b),(188,0xd506982e016e0a9),(190,0x5b82c815e0a9),(193,0x6402a414c0a4),(196,0x70836019e0b0),(197,0x1b80d806b031014806402a),(199,0x76034015e0a7),(200,0x7f82dc16a0a9),(202,0xd505d82d41520a3),(205,0xbe01fc0fa06102700fc076004),(210,0xe707183601aa097),(213,0x24803401600a004a022),(215,0x1aa0cc05b82d4146095),(217,0x1e80bb05a82b0144094),(218,0xe1069033c18605a),(219,14295916634),(222,16040943774),(226,14430134362),(227,0xeb070834819e05a),(228,0x17c03f81f40de06b03080d403c004),(235,0x1ae0c906382dc16a09e),(236,14161297498),(238,0xd706a83401920c3),(239,1376359),(240,0x7682d014a0a2),(241,0x18402600b0038004),(243,0x1d80eb069033417605a),(244,0x6840fa06c03101840ae04801c80d4064004),(245,0x7382980de047),(246,0xe106882d4152088),(248,0xeb06582fc17605a),(249,0x75832c18605a),(254,0x1ce0d706382dc14e09e),(258,0x67833419605a),(259,0x6f835c19e05a),(262,0x1bc0d806b834819e0c9),(263,0x75839c19a0b0),(264,0x75833c19605a),(266,0x18902600b0038004),(268,0x70837c1ae05a),(269,0x70837c19e05a),(272,0x18c02600b0038004),(274,0x16a0a201b00d606202a012008a02a),(277,0x19502600b0038004),(278,0x66832c18605a),(279,0x3d01ce0d706a82d4164095),(281,0x6f034813405a),(282,0x1d60e706a83481760b5),(283,0x5e82d014a0a2),(286,0xfe07d03700ec06e035),(287,0x6f034819405a),(288,0x12a01d00b0056027),(289,0x77039c1520a3),(290,0x69032813405a),(292,0x77039c1ae0c3),(293,0x6c0354188094),(294,0x1d80eb07383801900b0),(295,0x19102600b0038004),(296,0xcc813805c01e),(297,0x1dc0eb06702ec14605b),(298,0x73832c18609e),(299,0xd806a830816a0a2),(300,0xbc05d82c815e09a),(301,0x1fc0e006f833813c05b),(302,0x1fc0df06b033813c05b),(305,0x1b00d505e82d41520a5),(306,0x1aa0d305e02e016a0a9),(307,0x1fc0dc06c035818809403e),(308,17114652897),(310,0x1880b00570290118064016),(312,0xd506602d41640a9),(313,0xe706702dc16a0a9),(316,0xe706302bc15209e),(321,0x4d80fe05701d80e006e019),(322,0x3541840bc05c02d4152095),(323,0x3f813809803f01d80b0038004),(324,0x1ce0d506903281920c3),(327,13020602547),(328,0xe705c02dc1640a3),(330,0x31207d03680b0038004),(331,0x1ce0d605d82dc14609e),(332,13020651699),(333,0x7303841bc0d70690338184096),(341,0xe7070835c1920af),(342,0xc2813805c01e),(351,0xe706b02e016e0a3),(352,0x5f02f016a0a9),(355,1884360),(356,0xe705c02d41520a3),(358,0xc6013805c01e),(360,0x5f81e80ea07003581a40be05d82dc0fe05a),(361,13825990843),(364,0xd206502e812a05a),(365,0x1b00d505a82b014409c),(366,0x3d01aa0d2064026812805a),(367,0x7703a81ce0e206482ec16e0a2),(369,1376329),(370,0x18d02100d4066004),(373,0x6f035c19405a),(375,0xe106f833815c05a),(382,0x7382dc16a0a9),(385,0xe106c035c18c05a),(386,0xe106902ec13e05a),(388,0xc4013805c01e),(389,0xc405f80fe06e02b813807602e),(390,0x1ce0e306b032018e0b0),(392,0x1fc0dc06202f014807c032),(393,0xed06102f81760ad),(394,0x1b00d706301fc0c205f),(395,0xbe05e02d41520a0),(396,0x70837c1ae0ae),(404,3825639465),(418,0xbe01f407602d),(421,0x13007a03a01a00b0038004),(428,0xb205100d806202a012c090024),(429,13691756725),(430,0x1850210088024004),(431,0x18d0210088024004),(434,0x75839c15e0a9),(436,0x1890210088024004),(438,0x3d01840b805a82a0144097),(441,0x18503f81bc0d601e),(458,0xfe06782fc1740b6),(466,0xd806a832416a0a2),(467,0x5e02d41520a0),(474,0x5b82bc152096),(475,0xd08114086032),(478,0x5f02dc16a0a6),(489,0x18502b814c044004),(490,0x288054026012008a042),(495,0x66032018a0c2),(502,0xce05e02c015c086032),(503,0x9c03f01d00d805c01e),(504,0x28c056027012008e042),(515,0xe6067032018e0c2),(518,0xe606b033818e0c2),(527,0x1ce0cf0668324188088),(530,0x14402a012008a042),(532,0xf406b835419a0c9),(534,0x14a02d0138096045),(535,0x7703881bc0d2067833418c0c3),(545,0x2d01580a80530210088024004),(553,0x1e80d50690334196094),(556,15973589168),(571,0xe7071035c1aa0c9),(579,0x6b030c13c097),(580,0xe705c02bc152088),(598,0x6140b405602a014c084012),(604,0xe707083601ae0c3),(605,14430134434),(610,0x7f83b81bc0b7),(620,16040911006),(629,0x16403601880b4054027012c090024),(631,0x5f02ec16a0aa),(662,0x7603841920a9),(694,0xe706b8354192096),(702,0x1dc0ec07082ec1600ae),(707,0xe706c033c192088),(710,0xbe81780b005701c00dc04c019),(713,0x1ce0e306a82e016a0a8),(715,17114603707),(717,0xe7071032416e0a9),(718,0xf4075834816a0a3),(730,0x3841be0d106602ec1600af),(745,0x1a1035815c086032),(778,98966516719765),(780,0x70836019a0a0),(827,0x7a03841bc0d806a834815809c),(870,0x7083601ae0cf),(896,0x5f02d41520a0),(908,0xd406982e016a0a4),(914,0x7083601a005f),(921,3416445),(928,0x17e03f819c0bc04f),(940,3219749),(944,0xd806a834816a09d),(947,0x26c07f01d80dc04c016),(952,0xd281880a4032),(956,3449141),(960,3449175),(962,3449143),(980,0xb4054027012c090045),(981,3219781),(984,12215083159),(987,3219787),(990,15772475590),(993,0xd081880a4032),(1006,0xbe81840bc05701c00dc04c019),(1008,0x17e03f81b80b6057),(1017,0x2fc07f030815c076037),(1018,3449189),(1021,3449191),(1024,3416427),(1026,3481963),(1034,0x3d01c00b805a82c814209e),(1036,0xcc05f02ec16409a),(1040,0xf4073834816a0a3),(1043,0x26807d01d80e006a029),(1059,0xe6067032018e0c5),(1061,0x76039c1c209e),(1063,0x17e03f81ac0ce03e),(1068,0x13401c00d4046014),(1069,0x7383881ae0cf),(1070,0xe10648318188088),(1074,17114603703),(1084,15906726044),(1112,0x7083541920a0),(1134,0x17c03e81b0076035),(1136,0x17e03f819c0c204f),(1145,0x70833815c0a1),(1148,0x26c07f01d80e006e026),(1152,0x26c03b01c00dc04c016),(1156,1523770),(1206,0xe106602f81700b5),(1267,0x9b81880a4032),(1272,0x6702fc14e09e),(1273,0x7e03b41d409d),(1282,0x4d80ae03e01c00dc064019),(1286,0xe7071835416a095),(1289,0x5f80fe06b0338178076037),(1292,0x16a03e81b80d604a),(1294,0xd505d82d415a0a9),(1296,0x26807d01d80e006a024),(1303,0xd706a832418c096),(1309,0x7083781aa0c9),(1313,3383679),(1316,0xde06c035c1aa0c6),(1320,0x5c02a414c088),(1324,17114579127),(1326,0x5f02dc16a096),(1328,0x7f82ec16a09a),(1333,13893198000),(1344,15436677288),(1351,0x2cc07f035819c08c026),(1354,0x7383401600af),(1355,15973843113),(1358,0xbe05b82c81520a6),(1359,15503581347),(1362,0x5b02cc13c097),(1368,0x26803c01c00d406402d),(1373,0x1dc0e705f02bc1540a9),(1379,0x17e03f81b80c2057),(1381,0xee073831816e0a3),(1384,0x77833814e09e),(1391,0xe706f035c1aa0c9),(1393,0x17e03f818407601f),(1403,0x31015c0a403e01c00dc064019),(1409,0xff05e02dc1600a9),(1411,13825990839),(1417,0x2fc07f035819c0c2057),(1419,0x17e03f815c06e01f),(1426,0x7703841920b0),(1428,0xec07383841be0d7),(1432,0x70037c14209c),(1435,0x17e03f81ac0ce05e),(1437,0x7083781b00d704f0270136096),(1443,0x1fc0c205701d80e006e019),(1444,0x4d00fa03801a80c803a019),(1446,0x17e03f818406e01f),(1454,0x17e03f81b806e02f),(1458,0x5580bc05802b811806e019),(1484,0x73833c1920a6),(1489,13691756731),(1505,0xd8068032418c0a8),(1509,0x1ce0d706382b814409e),(1512,0xe706b831c17e0b7),(1517,0xe707102dc1640a9),(1520,0xde06b835419e0c9),(1533,0x5d0278136095),(1554,0xe005f02f016009b),(1562,0xbc05d82e01640af),(1563,0x70836019209f),(1571,0x61028812e095),(1603,0xf4071034816e0b5),(1604,0xcc05f02ec15409a),(1615,0x7083781ae0c9),(1626,0x6602f816a0a9),(1630,0x1ae0c205f02e016e0a9),(1631,0xd706102f816e0a9),(1633,0x2280540298070030015),(1655,0xe605f82d814e0a2)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456132 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3b400c837f02e9 0xc0c05a83f507f2 0x127403f851302ca 0xac03b84990936) (w 0x1e401282ed0222 0x9604d807300fa 0xc401085470129 0x1cc017807d004a)) (q (w 0x62456840258136 0x9dc1808a9d01fe 0x832015c377002e 0x73456883190976) (w 0xc0407f81ef03a2 0x2cea03bc277002e 0x3061998c89154a 0xbc01280e10199))) (q (q (w 0x8a012c09b00e6 0x175c05140238cce 0x13402e409b8b36 0x26e180809a80bb) (w 0xc404a854f0185 0x9601280a380fa 0x161c592826f0031 0x146461b804b09b2)) (q (w 0x26e04d805c81c3 0x356247818101a9 0x12e42b680eb09b1 0x692072c0170282) (w 0x3ae23b856d0a1e 0x52072c51901c9 0x3d207bc639049a 0x1854125406f80de)))) (q (q (q (w 0x1004249818107be 0x1f0a07dc5b90b7a 0x68c2f282a707a6 0x18e40118014820f) (w 0x1660d180588047 0x15b40388279004d 0x1c623b8adf07fa 0x6f2085c1b90305)) (q (w 0x43628c8017186e 0x1032087c50d0605 0x92c23f89f30102 0x125400b852d083a) (w 0x45601880250a32 0xddc18a83f51979 0x844094411d8602 0x48e32581e68243))) (q (q (w 0xcd414c81f30489 0x49609180db1746 0x211c20380810495 0x16e451d8181091e) (w 0x143408782190b7a 0x4940f882448103 0x1f0a093c1b701b6 0x884215852f05ca)) (q (w 0x152c020861b0a92 0x5600a87331002 0x482020c6470529 0x49406d82d3040e) (w 0xc432b40db895e 0x25601880948243 0x422092c03113e5 0x9dc07b40318062))))) (q (q (q (q (w 0x34096825481ef 0x73c0138233047e 0x31c038818303a6 0x36257819f034e) (w 0xa1c18486630dc1 0x20d402088e115c6 0x1914323800b0aaa 0x36c2a180948213)) (q (w 0x25405b81091212 0xd9c65f80ac8213 0x2c41a86e3000e 0x2f845834129812a) (w 0x17dc47c412b997e 0x4b60058783047a 0x110c01383b30255 0x13a095c4db0982))) (q (q (w 0x4ac2b184a90232 0x2b418081ef03a2 0x28840cf81a3025a 0x238457187790ee2) (w 0x237405d88351052 0x2424001827d0016 0x171c03c8095016e 0x31c13b86090126)) (q (w 0x36a001c0750c16 0x25408480030a86 0xdc4056404f80f2 0x213c2b5811d0612) (w 0xfc205dc8e1166e 0x90454784650776 0x1fec400813f1432 0x1ebc05d8837106a)))) (q (q (q (w 0x8ac02d82150ede 0x2dc09b85530aaa 0xc3c04984db012a 0x17c40d480588177) (w 0x2cdc42787a90ad6 0x290c09f8a1911c2 0x20ac41187f5100a 0x150c18780bb1052)) (q (w 0x24057800f0006 0x24c063850f009e 0x17cc2e386090c16 0x30c03c80950982) (w 0x3dc0634003814e 0x242ea80b900da 0x1c4085404f812a 0x26c056854311f2))) (q (q (w 0x2884413819f018e 0x1e0c46e88290ef2 0x1e404a80250016 0x83c00e8bca80b3) (w 0x94c063827706ca 0x216c036824905a6 0x175433387bd01b6 0x1b842b48116803b)) (q (w 0x1b65a681c90dbe 0xacc05283b70959 0x1fd43bc87710be2 0x340368837106a) (w 0x4dc2a9855503c6 0x136c04a80b70982 0x111440c400d84f6 0x90c0f18299025e)))))) (q (q (q (q (q (w 0xd9c32c83730492 0xab2036c6e30dbe 0x15a4038c37316ba 0x1d2036c06d03c6) (w 0x2ac2052c0951692 0x154c052806d068e 0x1de43c28a4302b2 0x2dc00688291046)) (q (w 0x2b42a1827b012a 0x2bc03c80950136 0x164484801d01fa 0x1cc06180a7009e) (w 0x24a006c0250006 0x34063860f01d6 0xe012800300e6 0x2b2006c543024d))) (q (q (w 0x25400380050136 0x8a002c0a700f2 0x2882003c0950a86 0xfb43bc80010346) (w 0x1d4019882909d2 0x46436f819b0bea 0x1f4c41a88e10dc6 0x25405b827d0016)) (q (w 0x1fc08f80a70186 0x30c00680948003 0xd62000c0011212 0x78c02d81070f5a) (w 0x200401881371432 0x154c2aa87f50e66 0x3c5898837106a 0x18240008009015e)))) (q (q (q (w 0x2dc26080730b8e 0x1fc05380c3012a 0x183c16f80928003 0xb4414b80c70d42) (w 0x52c58b80ad0136 0x2dc2a181c9036e 0x3405786e306ce 0x1fc002890900f2)) (q (w 0x196401280950186 0x76053811f0dbe 0x187c2eb81f90235 0x150c14987a905be) (w 0x183c14b85f10126 0xfbc063814b034e 0x9426082cb0136 0x2bc4848079012a))) (q (q (w 0x1f72011c36701fa 0xd2430f8cc30482 0x17c4157842d068e 0x1dbc1af81a310b2) (w 0x1294253872b0f76 0x1c4166825100f6 0x9ec58b87710a86 0x1de44028023015a)) (q (w 0x74414882b0fea 0x46436f86590cba 0x2bc05b84c10dc6 0x2424003800d01fa) (w 0x1fc03c8001000a 0x30c0538003023e 0x89200ec025012a 0x31c199860f03f2))))) (q (q (q (q (w 0x130404d83770526 0x10445b24023804a 0xacc66183d50a06 0x2b413d87c30ba6) (w 0x1cc408385f10046 0x16c12781e30f5a 0x4dc2a98555067a 0x1e0439988010062)) (q (w 0x20dc41a87f50ef2 0x3405780fd003a 0x40028909000e 0x25405b80250982) (w 0x1fc08f80c300f2 0x30c04a80550006 0xc0c07d80b48003 0x9428682190166))) (q (q (w 0x1a5406a88788007 0x163338277152e 0xea407f80f3046d 0xc0458381ef05d2) (w 0xc040400784ee 0xb4c1894003804a 0x86c1ec83dd00ce 0x28ec29681150302)) (q (w 0x7600180251162 0xdac3c18a0500e9 0x8e13d80950016 0x8c41698abb0031) (w 0x116434a8121091e 0x242418284d91096 0x9dc04d80ad0046 0x1fc01281b700f2)))) (q (q (q (w 0x15f2001c0010006 0x302011c08d0cd6 0x645d180670412 0x16e40c0817f0926) (w 0x16d2027c6cd0b7a 0x2a7c0f040558926 0x13cc0c183191652 0x53c47c80d30372)) (q (w 0x12bc04d80e5015a 0x1e0c01280010a1a 0x16604a80790016 0x9dc18c80551529) (w 0xb4c286809b009e 0x1d202ac02502ba 0x1e400587830506 0x1c9436f405b812a))) (q (q (w 0x2c41a80170cb2 0xaa036c495012a 0x1b448482930a32 0x182c06380a700f2) (w 0x1cc30480930a32 0x1fa015c001004a 0x1f842af8367009e 0x5441a86df109e)) (q (w 0x196408680af003a 0x31c2e380b7002e 0x182404985190c16 0x4b44848001004a) (w 0x29c039802b015a 0x1a00ac09500f2 0x384089400795a2 0x16403f401d818e))))))) (q (q (q (q (q (q (w 0xae04d80ad00b6 0x1fc06e806f008d 0x15407e800300ea 0x9ec0158909000a) (w 0x9400e809b015a 0x54053800100f2 0x40a9802e8007 0x1630580c70006)) (q (w 0x4002826900e5 0x2c1c1d740018006 0xdc5e14003812e 0x1624a851307fa) (w 0x96a00ac0dd0271 0x2c1c65f402b81de 0x5f201bc3f507f2 0x143c524802700a6))) (q (q (w 0x31c088802f006e 0x1e4000807505ea 0x32fc0948048804f 0x2924246802a808f) (w 0xdc28781dd145e 0x9c2b18047005e 0x9403a82f5018e 0x29c03c80010222)) (q (w 0x482013c0c300e6 0x1dc20e845b0472 0x1254068852d006e 0x31c012802f0a1a) (w 0x44403c807505ea 0x9e01380730002 0x17c415a80bf0081 0x1dc425383690346)))) (q (q (q (w 0x20a421287f50ef2 0x1d040bb819b0f56 0xd0c1f688350dc6 0x2e2e3827d0016) (w 0x1ccc0f482a10061 0x2bc0048b13106a 0x2540058909001a 0x18242e384c1016e)) (q (w 0x1e40008073004a 0x1fc08f80750066 0x2e01380a70186 0x44413b80ff000d) (w 0x14640c4800105da 0xbd40638277002e 0x9403c800100ea 0x2c0138073005e))) (q (q (w 0x5145988a58800f 0x31c13b8b03075e 0xbb41c180730c16 0x2e0008111000e) (w 0x1c00088650221 0xca403c40078016 0x1c088809b018e 0x1e14f80018002)) (q (w 0x2e00086b90851 0x1b343498ad103dd 0x124c073826302fe 0x1ae465a82c10e02) (w 0x9dc183850d095e 0x6b416d40258002 0xc62013c0010362 0x1940738677031e))))) (q (q (q (q (w 0x1d8435c83bd12da 0x3e417d84af0a1a 0x1b34583402b8002 0xc0a015c50d0056) (w 0x714289816503ae 0x146406440378002 0x428c83a48083 0x11740ad84d6808f)) (q (w 0x25b404b8b068093 0x417d80630302 0x14e0c88000809f 0xe41fb803f02ad) (w 0xa442ea87bd0292 0xe6000828b05f6 0x1600282ab0631 0x107a02ac17f0131))) (q (q (w 0x9d4033801908b6 0x212c592812504de 0x22412e405989b2 0x6b438c405b811a) (w 0x4f2031c00103b2 0x321c000406597a2 0x13dc1c081fc80cf 0xbec14582e714ba)) (q (w 0x164c033406d8002 0x1be00086b905f6 0xb6200dc01b0001 0x135c1428071845a) (w 0x1ae4145827107ba 0x20a03bc00102f2 0xaf40f781cd00e2 0x9dc1ee84d700ee)))) (q (q (q (w 0xa2c13881790d72 0x33c11940718002 0x297203bc001028e 0x8fa03cc0e90732) (w 0x1ee0278077040a 0x327c3668847099d 0x86435c850d021e 0x312040c001038a)) (q (w 0x27c400f817f0c32 0x940f7839519de 0x12bc2868761004e 0x2c1a012c00104ee) (w 0x13c65a80770436 0x7c06240278002 0x1464296804701ce 0x7e0db80010d72))) (q (q (w 0xe9c1ca826111e5 0x13e000835b196a 0x6242dc805b0d05 0x125400b8519021a) (w 0x86c177405b84ee 0x134c1ee81ae80ef 0x6dc28c8047099e 0x2044c0010d72)) (q (w 0x114c09840418082 0x3cc0098487188e 0x1e2046c0010d72 0x64102813117f6) (w 0xc2d9808d076a 0xac35c827701fe 0xa2c13880c902f2 0xec02e40038002)))))) (q (q (q (q (q (w 0x414580de8077 0x1e617e800080bb 0x1be15f813300dd 0x1a401e8b990619) (w 0x7545ed827704e6 0x10ba01ec0010516 0x2ac076896d0d42 0x2b2c25d806d00ca)) (q (w 0x17433884030b02 0x4145802b0076 0xf5c1fb885c8077 0xe040ab896d007e) (w 0x401c80590116 0xfe16480008073 0x176338848b0d21 0x20c12b802909ad))) (q (q (w 0x1ae425d82490d22 0x1ab2014c00100ba 0x9dc13880290bf6 0x404286b90976) (w 0x21c0b183168053 0x216c200801909ee 0xa4354828f0572 0xc5a02ec0010976)) (q (w 0xae4552816b02be 0xa6000805d0052 0x12441ee85430091 0x12600081330d72) (w 0x214024835b02c1 0x35a024c001007e 0x134a02ec00108ae 0x435c82710576)))) (q (q (q (w 0x196000816f00ae 0xd3c530837d1849 0xbaa034c00104ee 0x1ae4000406d8432) (w 0x21e18380008107 0x2045c34f0001 0xb0c000408d851a 0x26600381aa812f)) (q (w 0x204dc00705f1 0xe9c00040a585f6 0x2ce08080008157 0x205ac3170001) (w 0xdb400040b98b3a 0x1e003834a8177 0x205fca1d0001 0x21400040c184e2))) (q (q (w 0x3160aa8000810b 0x2064c5930001 0x14400040a98152 0x33e277800080a3) (w 0x2068c8210001 0x65400040d3941a 0x35e0b0800081ab 0x206dc1b30001)) (q (w 0x7b400040df874a 0x396160800081c3 0x202bc0570001 0x8d400040e7902a) (w 0x3ae142800081d3 0x2076c2650001 0x53400040ef845e 0x2340db86ac8003))))) (q (q (q (q (w 0x20c16e40f38106 0x2fc06d40f7836e 0x85c06740f98106 0x21e401140cf86f2) (w 0x2ac13b808f0302 0x23e04280d68047 0x3442eb812f01ed 0x20c04680f301de)) (q (w 0x2f402e40d7895e 0x11741e58289047e 0x15c07584cd045a 0x35406080f9018a) (w 0x20c046808b010e 0x1dc1194057836e 0xb4a02ec08d04b2 0x354072812f036a))) (q (q (w 0x17604581b700ba 0x33c04580870045 0x2f6116823e8047 0x77c01780a500e1) (w 0x153c03e407180e6 0x28a067c0c3018b 0x2c060407180e2 0x2e039802f0036)) (q (w 0x23e43b380dd0135 0x8ac1ae878f0382 0x154c1a2855503c6 0x20d425387850e66) (w 0x1fcc1f680e3106e 0x2c03f8033023e 0x30c053807303ca 0x1c408180ad1212)))) (q (q (q (w 0x1cc0ef8095016e 0x1824275400b8146 0x99c22f88370fea 0x157c1b382d30dc6) (w 0x18407380bd016a 0x3ac0578009001e 0x30404b819f0246 0x171c05380870152)) (q (w 0x1304045808d00e6 0x77c00581b70106 0x25406180c500e6 0xc0448a808017) (w 0x11c0174003814a 0x6dc04180730172 0x28ec163401b8016 0x7c06340478abe))) (q (q (w 0x1e14304813b0126 0x2bc0238a13106e 0xc05681030036 0x1d405380731212) (w 0xe005808100fe 0x1cc001805d03bd 0xdc01740038016 0x1dc03d80188037)) (q (w 0x29413b80ff00c6 0xed400982448033 0x14b401384550032 0x18c00d86090126) (w 0x2c03981df014a 0x1ec414d40138006 0x1b40e3823303e6 0x24a00cc1c50432)))))))) (q (q (q (q (q (w 0x6f4136801707d2 0x1d4066805501ba 0x171c00c807f0936 0xc03e800b00e6) (w 0x660098103015a 0x2c039809d005d 0x26421685f08037 0x15cc18587590f6e)) (q (w 0x1fc40ff82030402 0x4140c583110c36 0x36424d8803106e 0x24007801b00fe) (w 0x171c0f28019015e 0x40c001807d00e6 0x242400980ad06d6 0x2603981df014e))) (q (q (w 0xb4c03b8a6b047d 0x9dc0728c3500c6 0x77c045808d010e 0x1cc00580030012) (w 0x262a180c28007 0x92005c0950006 0x1cc0ef802b010e 0x10401740138016)) (q (w 0x10c02d80f48033 0x2c03985c70032 0x4c03f856f0946 0x27c0358003014e) (w 0xba009c0950006 0x20c05f80ed006a 0x327a00cc0870116 0x284372401b8b02)))) (q (q (q (w 0xbc00d807f0ade 0xb4c056801900fa 0x60403a836706ee 0x8c05580e5001e) (w 0x77c04580a700e6 0x1cc001800b0026 0x10a005c0450007 0x173c03480530066)) (q (w 0x128c039802d015e 0x47c001802100fe 0x3e03981df0016 0x242408189e71201) (w 0x6fc1798597015a 0x54c03a80c701ba 0x3c43280ad005e 0x84005807f0946))) (q (q (w 0xc01680af0b9e 0x244032400380e6 0x122452881f70052 0x1e401f8049009a) (w 0xc061808704ee 0x12bc033400b812a 0xc05280c90106 0x2c00180a500de)) (q (w 0x143c07880de801f 0x4e06380030226 0xbcc0098b4700fd 0x29c03a800f015a) (w 0x2c06380c31212 0x1a5c249804e8017 0x9dc03c8085152e 0xa009c00b0006))))) (q (q (q (q (w 0x2e009800b003a 0x3442b685d70001 0x3a404180d701e6 0x3c0458009095e) (w 0x604a80030016 0x36a004c08500ad 0x20c07980d101a6 0x1554003821f036e)) (q (w 0x2bc18785530062 0xc00580c3001a 0x2b1a003c095016e 0x290c0dc84e903d6) (w 0x20a4411858d0f02 0x47c06180a7000e 0xbcc03f80dd0066 0x2c0008009018e))) (q (q (w 0x1d400780ad0006 0x604a80c30a86 0x22c00e808f0005 0x6000800b0006) (w 0x5b40ed84870175 0x17c0598051014a 0xc3378053098a 0x52003c0010106)) (q (w 0x1d403f811f0066 0x3f40108045015a 0x40588103005a 0xc13480070006) (w 0x25406780018002 0x12c01c8112800f 0xec01e82bf018e 0x2600180a5000e)))) (q (q (q (w 0x1a5426c817f0021 0x86413b80e10d2e 0xb8c0018005009a 0x1c00180050126) (w 0x2e02a84d8800b 0xc0028001002e 0xdac57b400d800e 0x1640b389090206)) (q (w 0x34063804b05e6 0x29c00180cb01fa 0x1c00480ad0042 0x1f4002807f0936) (w 0x1a52004c0750002 0xc13b80e10016 0x24c02682e30002 0x151c00380050012))) (w 0x4a800100fa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

set_option maxRecDepth 65536 in
private def yy_s2437642 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 0x7003580c0056) (lf 286727) (lf 286727)) (lf 12819226791) (lf 14295916691) (lf 3293453)) (node (lf 139273) (lf 31339772813337) (lf 8389353549) (lf 3490145)) (node (lf 0x6d827c13a09b) (lf 0x5f82ec16e0af) (lf 15772442819) (lf 17046683653)) (node (lf 0xac0540294144084) (lf 0x6d83341960c3) (lf 16040960209) (lf 14630469656))) (node (node (node (lf 73733) (lf 17047535742) (lf 73733) (lf 73733)) (lf 3959873587) (lf 0x1e80d806a8348188094) (lf 3178785)) (node (lf 14161191059) (lf 0xbe05e02ec16409a) (lf 69825498701903) (lf 3375481)) (node (lf 12684861595) (lf 1597507) (lf 0x77039c18c0a6) (lf 14362001415)) (node (lf 92919941079177) (lf 15906480331) (lf 1859763) (lf 16912810108))) (node (node (lf 1122313) (lf 33538661834789) (lf 1777753) (lf 3424567)) (node (lf 0x6a82d412a093) (lf 12685107357) (lf 0x6f836c1ae0cf) (lf 1089543)) (node (lf 14966579355) (lf 0x6a832418a0c3) (lf 68726792478797) (lf 1376401)) (node (lf 0x7582bc1560a3) (lf 14966989007) (lf 0x7e83d01d80bc) (lf 0x6b02d80ac036))) (node (node (lf 385041) (lf 0x1e80bc05a82c8148094) (lf 0x7003641ac0c8) (lf 3162443)) (node (lf 0x6b82dc12e093) (lf 69823216705591) (lf 0x70837c1a20a1) (lf 1638405)) (node (lf 6644129827) (lf 0x1ac0ce064031c184086) (lf 16040943847) (lf 15033573472)) (node (lf 15906218149) (lf 15101206729) (lf 3219847) (lf 14228717652)))) (node (node (node (node (lf 0x204042011004800c004) (lf 0x7f03580fc056) (lf 0x204042011004800c004) (lf 0x204042011004800c004)) (lf 11879702697) (lf 14698569923) (lf 3244303)) (node (lf 1319057) (lf 12416639157) (lf 6510256157) (lf 3391851)) (node (lf 0x6d827c136093) (lf 0x7f82fc17609f) (lf 7315677221) (lf 196615)) (node (lf 0x5b82a414e0a3) (lf 0x75833c1960c3) (lf 0x7703b01a00b0) (lf 16912449560))) (node (node (lf 1122437) (lf 3959840787) (lf 47834326425623) (lf 3391779)) (node (lf 14161240211) (lf 1548349) (lf 69825364418639) (lf 3506553)) (node (lf 1302559) (lf 6644359235) (lf 61030076801067) (lf 15033171975)) (node (lf 0xb00548298148088) (lf 0xec06803341940c4) (lf 16980549813) (lf 13423247412))) (node (node (lf 237585) (lf 0x26803801a80c8048014) (lf 6510288983) (lf 3391803)) (node (lf 30238247673875) (lf 0x7e82f41760ad) (lf 0x7f837c1b609f) (lf 1089553)) (node (lf 0x1bc0be050027c134096) (lf 0xd40660314184084) (lf 16980484331) (lf 12215001142)) (node (lf 0xea05702b01560a2) (lf 14966972615) (lf 0xbf01fc0dc03e) (lf 0x7502d80d4036))) (node (node (lf 0x21c04e0170078020006) (lf 0x26c03e01c00dc064026) (lf 6376087579) (lf 3391829)) (node (lf 0xd605b025c124086) (lf 69823216672799) (lf 0x7083781a00a0) (lf 14362001413)) (node (lf 15235063971) (lf 0xd8068032418c0c4) (lf 17114718439) (lf 15704662122)) (node (lf 3154468903) (lf 6107603027) (lf 3416479) (lf 1884360)))) (node (node (node (node (lf 1204359) (lf 0x7e03680f805a) (lf 1204359) (lf 1204359)) (lf 11879686313) (lf 5704933397) (lf 3277077)) (node (lf 1812111379) (lf 0x5c82d81680a8) (lf 8389304349) (lf 3309935)) (node (lf 0xda04f0270136092) (lf 12819341473) (lf 7315431461) (lf 12080021511)) (node (lf 0x7382dc1520a7) (lf 0xea06703301960c2) (lf 811091) (lf 12483625018))) (node (node (lf 73735) (lf 12148170899) (lf 0x2ac05e02c015c08c016) (lf 3195179)) (node (lf 46730922074131) (lf 68723570860077) (lf 0x70837c1b60cf) (lf 3391869)) (node (lf 4228112407) (lf 15235326147) (lf 0x7783b41d60cb) (lf 15704342535)) (node (lf 1400875) (lf 5302214727) (lf 2072701) (lf 0x7002d00c0034))) (node (node (lf 0x21804c0160070020004) (lf 99517816152213) (lf 5973385241) (lf 3277119)) (node (lf 47832447000599) (lf 16980091061) (lf 0x1c00df06d035819c09e) (lf 1376261)) (node (lf 0x2400600108078038010) (lf 0x6b832418e0c3) (lf 0x7e83b41d60ad) (lf 1638545)) (node (lf 4094009381) (lf 0x1500288138098010) (lf 17114710238) (lf 0x6a02e80a803a))) (node (node (lf 1302663) (lf 0x26c03e01b80c804c016) (lf 0x6f036c1a40ca) (lf 3408215)) (node (lf 0x4600b0038010006402c014) (lf 12819325103) (lf 876643) (lf 15033171973)) (node (lf 12013887651) (lf 0xd80680324188088) (lf 17114718383) (lf 17046839422)) (node (lf 7449468967) (lf 5839151171) (lf 3383707) (lf 0x6b03500ac054)))) (node (node (node (node (lf 1597587) (lf 0x7e03800f8060) (lf 1597587) (lf 1597587)) (lf 3691421747) (lf 0x6c835418a095) (lf 3408153)) (node (lf 5570256915) (lf 0x27403e01e00ec06401a) (lf 53332690034767) (lf 3424627)) (node (lf 237589) (lf 0x5f02f01700a0) (lf 0x77839c18e0a7) (lf 1638407)) (node (lf 0x7382dc15e0a7) (lf 630853) (lf 2007267) (lf 14631108698))) (node (node (lf 1122439) (lf 12550824099) (lf 0xde06c035c1a4096) (lf 3424565)) (node (lf 46732801187861) (lf 0x27803d01d00d005801c) (lf 0x7f83841be0d7) (lf 3359103)) (node (lf 12819112095) (lf 5704818755) (lf 0xec07583881940aa) (lf 17046757502)) (node (lf 0x5d82b41560a3) (lf 7449731143) (lf 16980541676) (lf 0x7f02d00fc034))) (node (node (lf 1679517) (lf 0x1780b805a82c8148094) (lf 0x7083641ae0c9) (lf 3178821)) (node (lf 0x4580ac01e00c005c024006) (lf 0x7e82f416a09d) (lf 1843297) (lf 12214255621)) (node (lf 0xe00508278138090) (lf 0x73835c1920c7) (lf 1957999) (lf 14362484822)) (node (lf 12684992683) (lf 15101206735) (lf 0x7f83b81bc0be) (lf 15436562490))) (node (node (lf 1695903) (lf 0xb805b82c814c096) (lf 0xde06d834819409a) (lf 3162463)) (node (lf 1269787) (lf 12819292319) (lf 7181459491) (lf 15704342533)) (node (lf 3557072931) (lf 0x29405a0270130096042) (lf 0x7f83bc1d60cf) (lf 12482723864)) (node (lf 16040468655) (lf 0x5480b405602a014c084012) (lf 3178765) (lf 0x7503500d4054))))) (node (node (node (node (node (lf 286739) (lf 15436791894) (lf 286739) (lf 286739)) (lf 16040452263) (lf 14698602707) (lf 3326221)) (node (lf 270353) (lf 3825655861) (lf 8389353501) (lf 3514795)) (node (lf 0x5d8274136093) (lf 0x5f82ec16e09f) (lf 15772442787) (lf 17046741118)) (node (lf 0xb40560294144084) (lf 0x7583341960c3) (lf 16040960177) (lf 15033171992))) (node (node (node (lf 172037) (lf 0x7e03a80f806a) (lf 172037) (lf 172037)) (lf 3691405347) (lf 0xf406a8348188094) (lf 3211553)) (node (lf 10403111059) (lf 0xbe05e02ec15409a) (lf 69825498701855) (lf 3408249)) (node (lf 10805813397) (lf 4765294659) (lf 0xee073838818c0a6) (lf 14362402902)) (node (lf 0x5c82a414e089) (lf 14027432133) (lf 1728691) (lf 17047027838))) (node (node (lf 0x108008002400c004) (lf 29140480991253) (lf 53332287348821) (lf 3506487)) (node (lf 0x6a82d413a095) (lf 16980091067) (lf 0x7f837c1b60d7) (lf 1106053)) (node (lf 12819095703) (lf 0x6a833418a0c3) (lf 68726792478765) (lf 12080021521)) (node (lf 0x7582ec15e0ab) (lf 13893198023) (lf 2089087) (lf 0x6d02d80b4036))) (node (node (lf 647185) (lf 0x1e80bc05c02d4148094) (lf 0x7003641a80c8) (lf 3178833)) (node (lf 0x6b82dc13e097) (lf 69823216705583) (lf 0x7083781b00d0) (lf 1638533)) (node (lf 0x4880c40320150098048023) (lf 0x6c83441920c7) (lf 17114718443) (lf 1884177)) (node (lf 15906349229) (lf 0x1c00d10670330190090) (lf 3227907) (lf 14362935382)))) (node (node (node (node (lf 1204357) (lf 0x7003680c005a) (lf 1204357) (lf 1204357)) (lf 11879702697) (lf 14698569875) (lf 3260687)) (node (lf 1450129) (lf 0x5c82dc16a0a9) (lf 8389402701) (lf 3457387)) (node (lf 0x6d82ec13e09b) (lf 0x7f82fc16e0af) (lf 6644342821) (lf 1105944)) (node (lf 0x7382a414e0a3) (lf 0x75836c19e0cb) (lf 0x7703b01a00b0) (lf 17046683672))) (node (node (lf 1220741) (lf 12282405043) (lf 0x2ac05e02c015c0a4046) (lf 3211559)) (node (lf 0x1a40b204d0258128093) (lf 33539064504365) (lf 69825364418591) (lf 3187075)) (node (lf 4228128799) (lf 5570650179) (lf 0x2d406e03601ac0c404a) (lf 15033491552)) (node (lf 0xb80548298148088) (lf 1695823) (lf 16443416757) (lf 0x6a02d00a8034))) (node (node (lf 368657) (lf 0x26803c01a80c8048014) (lf 53332287348761) (lf 3277117)) (node (lf 47830433718291) (lf 0x7e82f417609d) (lf 0x7f837c1ae0cf) (lf 1187973)) (node (lf 1318945) (lf 0xd4066032018a084) (lf 15906726093) (lf 12482723857)) (node (lf 3020251173) (lf 16040714439) (lf 0xbf01fc0bc03e) (lf 0x7e02d80f8036))) (node (node (lf 1302673) (lf 0x26c03e01c00dc064016) (lf 6107586635) (lf 3424597)) (node (lf 0xd605b027812e086) (lf 0x27c03f01d00d805c01e) (lf 0xe106f03601a00a0) (lf 14362386518)) (node (lf 11476983971) (lf 0xd00648318188088) (lf 16040911055) (lf 16912449553)) (node (lf 4228243499) (lf 5704933443) (lf 3449251) (lf 15705112682)))) (node (node (node (node (lf 1335431) (lf 0x7f03680fc05a) (lf 1335431) (lf 1335431)) (lf 1450157) (lf 5973385237) (lf 3211543)) (node (lf 5570207763) (lf 1531963) (lf 0x2b806002d015009801c) (lf 3482023)) (node (lf 1286173) (lf 12685090977) (lf 0x1640360188088024) (lf 12080701492)) (node (lf 0x5b82bc14e0a3) (lf 1679437) (lf 811059) (lf 1638568))) (node (node (lf 188423) (lf 12550856883) (lf 0x6f835c1a6097) (lf 3309867)) (node (lf 46732801122323) (lf 68723570860061) (lf 0x7f83841be0db) (lf 3416479)) (node (lf 6375596055) (lf 13624729795) (lf 0x7683ac1960ab) (lf 16912449543)) (node (lf 0x25403a01700b0056022) (lf 6375989323) (lf 8389500989) (lf 15436513332))) (node (node (lf 1417361) (lf 0x5e82e416a0a5) (lf 6510288921) (lf 3309887)) (node (lf 47832446984211) (lf 16980091053) (lf 0x1fc0e006f83681ac09e) (lf 1376389)) (node (lf 10805829789) (lf 0x73832418e0c3) (lf 16980484301) (lf 14227767313)) (node (lf 7315234853) (lf 0x68833c19a0c9) (lf 17114710206) (lf 0x6b02e80ac03a))) (node (node (lf 1433735) (lf 0x5f82dc14e097) (lf 0x6f036c1a409a) (lf 3424599)) (node (lf 0x4600b003800c8058028008) (lf 12819325087) (lf 811075) (lf 15033475168)) (node (lf 15235113123) (lf 1663051) (lf 0x7f83bc1d60e7) (lf 1376280)) (node (lf 7449600047) (lf 5839151123) (lf 3178761) (lf 0x6d03500b4054)))) (node (node (node (node (lf 1597603) (lf 0x7f03800fc060) (lf 1597603) (lf 1597603)) (lf 3959857203) (lf 0xf406c03541a40c4) (lf 3490073)) (node (lf 10134659219) (lf 0x27403c01d80c805401a) (lf 69825498701915) (lf 3506547)) (node (lf 499741) (lf 0x5f02f01600a0) (lf 0x77039c1c40c6) (lf 1638535)) (node (lf 0x16c0ae054029c144086) (lf 893005) (lf 2007251) (lf 15033761888))) (node (node (lf 1237127) (lf 12550824083) (lf 0xd806b834818c096) (lf 3522869)) (node (lf 0x4500a801c00c0054024004) (lf 0x27807c01e80e805801c) (lf 0x70837c1ae09f) (lf 3383707)) (node (lf 14966595743) (lf 5704884293) (lf 0xee07583881940aa) (lf 196625)) (node (lf 0x7582b41560a3) (lf 7449862223) (lf 0x7e83d01d80bc) (lf 0x5d02d8074036))) (node (node (lf 1679533) (lf 0x1e80bc05c02d41640a4) (lf 0x7083641aa0c9) (lf 3227973)) (node (lf 0x4580ac03600f005c024006) (lf 0x1f80bd05d02d015809c) (lf 6510338137) (lf 12214902838)) (node (lf 2617548835) (lf 0x73833c18e0c3) (lf 69826438324303) (lf 14630469649)) (node (lf 15906218155) (lf 0x70834419a0c9) (lf 3162371) (lf 0x7502e80d403a))) (node (node (lf 1695919) (lf 0xbe05c02dc14c096) (lf 6510305365) (lf 3318163)) (node (lf 0x23405a00f0070036012) (lf 17114325175) (lf 15772475619) (lf 15704563818)) (node (lf 3557138469) (lf 0x6783341960c3) (lf 0x7f83bc1ce0cf) (lf 1638424)) (node (lf 11745452199) (lf 14430150867) (lf 3195149) (lf 0x7e03500f8054))))) (node (node (node (node (node (lf 548883) (lf 0x7503580d4056) (lf 548883) (lf 548883)) (lf 16040583343) (lf 14430134467) (lf 3162383)) (node (lf 663569) (lf 3825655833) (lf 6510256205) (lf 3391845)) (node (lf 0x6d82ec13a09b) (lf 0x7f82fc1760b7) (lf 0xea073038c1840a2) (lf 1187847)) (node (lf 1368103) (lf 0x75836c19a0cb) (lf 15973843152) (lf 1884184))) (node (node (node (lf 303109) (lf 0x7f03a80fc06a) (lf 303109) (lf 303109)) (lf 3691405331) (lf 0xf406c0354188094) (lf 3244321)) (node (lf 12013723795) (lf 0xbc05d82c815409a) (lf 69825364451415) (lf 3424633)) (node (lf 12684894365) (lf 5033730115) (lf 1925227) (lf 14630469639)) (node (lf 0x1700b00548298148088) (lf 15906513101) (lf 0x7a03881a40b2) (lf 0x5b02d006c034))) (node (node (lf 0xa8048022410c084) (lf 0x26803c01c00d4064024) (lf 5973401685) (lf 3522871)) (node (lf 0xd404e0254124084) (lf 0x5e82ec16a0ad) (lf 0x6f836c1ae09f) (lf 139269)) (node (lf 14966579351) (lf 0x6a83341920c5) (lf 8389501005) (lf 12080783412)) (node (lf 0x7582ec1560a3) (lf 14966972619) (lf 69826438225983) (lf 0x7002d80c0036))) (node (node (lf 385055) (lf 1499191) (lf 1794139) (lf 3342673)) (node (lf 0xb604f025c124086) (lf 69823216705567) (lf 0xe106f03601a00a0) (lf 14227767301)) (node (lf 11208532131) (lf 0x68832418e089) (lf 16040943823) (lf 1884305)) (node (lf 0x1d80bc05802b41540a4) (lf 1728595) (lf 3326211) (lf 14631370842)))) (node (node (node (node (lf 1335429) (lf 15436824666) (lf 1335429) (lf 1335429)) (lf 1450159) (lf 0x1b40d606a034c184092) (lf 3293455)) (node (lf 1712273) (lf 12416639145) (lf 8389402653) (lf 3211631)) (node (lf 0x6d82ec136093) (lf 0x7f82fc16e09f) (lf 892965) (lf 1376263)) (node (lf 0x5b82bc1520a7) (lf 0x75836c1960c3) (lf 15973613744) (lf 12080971828))) (node (node (lf 1351813) (lf 12550840499) (lf 0x2ac05e02c015c0a4016) (lf 3227943)) (node (lf 1220629) (lf 33539064504349) (lf 0x5780c005f02d015809c01e) (lf 3219847)) (node (lf 4228112411) (lf 13356277955) (lf 0x2d406e03601ac0c402a) (lf 1884167)) (node (lf 0xb805802a414c088) (lf 6376005711) (lf 0x7e03d41a80b4) (lf 0x6b02d00ac034))) (node (node (lf 630801) (lf 0x26803c01c00d4048014) (lf 5973401625) (lf 3162431)) (node (lf 30238650343447) (lf 12685058221) (lf 0x7f837c1ae09f) (lf 196613)) (node (lf 53328528793625) (lf 1630279) (lf 15906726061) (lf 12483436602)) (node (lf 4094009387) (lf 16040845519) (lf 0x17e03f81b80bc03e) (lf 0x7f02d80fc036))) (node (node (lf 1433745) (lf 0x26c03801b80c804c016) (lf 6107586587) (lf 3490133)) (node (lf 18143619768341) (lf 0x27c07e01f80e805c01e) (lf 0x7083601a00a0) (lf 14630469637)) (node (lf 12013854883) (lf 0xd80648318188088) (lf 16040911023) (lf 16912621692)) (node (lf 7449468971) (lf 5704933395) (lf 3514795) (lf 16913072252)))) (node (node (node (node (lf 1597575) (lf 15436873824) (lf 1597575) (lf 1597575)) (lf 1450153) (lf 5704818709) (lf 3227927)) (node (lf 1812127763) (lf 34638710399019) (lf 1826911) (lf 3359091)) (node (lf 237595) (lf 0xbe05e02e01600a0) (lf 0x77839c1c60c7) (lf 12214255623)) (node (lf 0x7382bc14e0a3) (lf 5167996997) (lf 679987) (lf 14228455508))) (node (node (lf 319495) (lf 12282388643) (lf 0x6f835c18e097) (lf 3375413)) (node (lf 29139004497941) (lf 68723570810925) (lf 0x70837c1b609f) (lf 3441021)) (node (lf 10805829787) (lf 0x1c40d206503181880c3) (lf 0xee07603ac1c40ca) (lf 16912539772)) (node (lf 0x25406a01700b0056022) (lf 7449731147) (lf 0xbe01f40d803c) (lf 0x7502d00d4034))) (node (node (lf 1679505) (lf 0x5e82e416a095) (lf 0x7083641ae0d5) (lf 3350935)) (node (lf 47832447049751) (lf 16980091037) (lf 0x1fc0e006f836819c09e) (lf 12080021509)) (node (lf 15100813471) (lf 0x6b833c1920c7) (lf 16980484269) (lf 14228267092)) (node (lf 11879686315) (lf 14027448525) (lf 17114579134) (lf 0x6d02e80b403a))) (node (node (lf 1695879) (lf 0xbe05c02dc1640a6) (lf 0x6f036c19409a) (lf 3490135)) (node (lf 0x4600b0038010006402c008) (lf 17114325179) (lf 811043) (lf 1884165)) (node (lf 0x1c40b205502981480a3) (lf 58829979623499) (lf 0x7783ac1ce0cf) (lf 12080021528)) (node (lf 11879702695) (lf 6107586627) (lf 3211529) (lf 0x7003500c0054)))) (node (node (node (node (lf 0xc2051024810c084) (lf 15705358442) (lf 0xc2051024810c084) (lf 0xc2051024810c084)) (lf 3557187619) (lf 0xd806a8348188094) (lf 3195163)) (node (lf 10403094675) (lf 0x27403e01d80c805401a) (lf 53332690001999) (lf 3539315)) (node (lf 10805813403) (lf 0x5f02e01600a0) (lf 0x77039c1c40a6) (lf 14227767303)) (node (lf 0x1cc0ae054029c144086) (lf 14027432139) (lf 2007219) (lf 1884328))) (node (node (lf 1368199) (lf 0x1740b605a02cc144092) (lf 0xde06c035c18c096) (lf 3359031)) (node (lf 99516339626131) (lf 12685107381) (lf 0x7f83841be0cf) (lf 3408255)) (node (lf 10671579287) (lf 0x2880540260114084004) (lf 1941613) (lf 1187864)) (node (lf 0x7582ec15a0ab) (lf 14027448523) (lf 16980541628) (lf 13423263798))) (node (node (lf 0xcc0560270120084) (lf 0x1e80bc05c02d4164094) (lf 0x7003641ac0d4) (lf 3162439)) (node (lf 0x5b827c12e093) (lf 1564735) (lf 6510338081) (lf 12482723845)) (node (lf 2885984291) (lf 0x73835c18e0c3) (lf 69826438324271) (lf 14630920282)) (node (lf 11879686309) (lf 14027432137) (lf 3187075) (lf 0x7e02e80f803a))) (node (node (lf 0xce0570278120086) (lf 0xbe05b82c814c096) (lf 8389402715) (lf 3342687)) (node (lf 87421711769747) (lf 17114325167) (lf 15504007363) (lf 16912449541)) (node (lf 99517145063587) (lf 0x6d833c19a0cb) (lf 0x7f83bc1ce0af) (lf 14227767320)) (node (lf 12819226795) (lf 14698586323) (lf 3244301) (lf 0x7f03500fc054))))) (node (node (node (node (node (lf 548899) (lf 0x7e03580f8056) (lf 548899) (lf 548899)) (lf 0x1dc0be05802bc1540a6) (lf 14430134419) (lf 3211535)) (node (lf 1187977) (lf 3825639449) (lf 8389402709) (lf 3359083)) (node (lf 0x5d827c136093) (lf 0x7f82fc1760af) (lf 811045) (lf 1187975)) (node (lf 0x126017009c044006) (lf 0x6d833c1960c3) (lf 15973843120) (lf 15704342552))) (node (node (node (lf 565253) (lf 0x7f03f00fc07c) (lf 565253) (lf 565253)) (lf 3959840803) (lf 1761367) (lf 3277089)) (node (lf 14161207443) (lf 0xbe05d82c815409a) (lf 69825364451407) (lf 3449251)) (node (lf 12684861589) (lf 5033746499) (lf 59930565173291) (lf 14630838362)) (node (lf 0xb805802a414c0a4) (lf 15906480325) (lf 16980549845) (lf 0x5d02d0074034))) (node (node (lf 0xc8048022410c084) (lf 0x26803c01c00d4064014) (lf 48934106603545) (lf 3359035)) (node (lf 1237015) (lf 0x5e82ec16a09d) (lf 0x7f837c1b60cf) (lf 1187845)) (node (lf 14966841503) (lf 0xcc0640314184084) (lf 8389500973) (lf 12214255633)) (node (lf 0xba05702b01560a2) (lf 16040714443) (lf 0xbf01fc0dc05e) (lf 15436529718))) (node (node (lf 647199) (lf 34638307680279) (lf 6376087635) (lf 3277139)) (node (lf 0xd604f025c124086) (lf 69823216672815) (lf 0x7083781b00a0) (lf 14228168788)) (node (lf 11476967587) (lf 0x6c83441920c5) (lf 16040943791) (lf 15704342545)) (node (lf 1433647) (lf 5839167571) (lf 3350935) (lf 15034024032)))) (node (node (node (node (lf 1597573) (lf 0x7503680d405a) (lf 1597573) (lf 1597573)) (lf 11879686313) (lf 1744981) (lf 3326223)) (node (lf 1204243) (lf 12416622761) (lf 8389304397) (lf 3285391)) (node (lf 0xba04f0270136092) (lf 0x1fc0bf05d02d815c09e) (lf 565285) (lf 1376391)) (node (lf 0x7382bc1520a7) (lf 0xda06703301960c2) (lf 15839396016) (lf 12215189558))) (node (node (lf 1613957) (lf 12148170915) (lf 0x2ac05802b814808c016) (lf 3162411)) (node (lf 29138736029715) (lf 68723570860085) (lf 0x70837c1b60d7) (lf 3375485)) (node (lf 6375596059) (lf 13624713411) (lf 0x2d406c035818809402a) (lf 1884295)) (node (lf 0xb805802a4148088) (lf 7449747535) (lf 25233653816) (lf 0x6d02d00b4034))) (node (node (lf 237573) (lf 0x5e82d41660a5) (lf 6510288981) (lf 3211583)) (node (lf 47830836387863) (lf 12685058205) (lf 0x1fc0e006f83681ac0ce) (lf 1089560)) (node (lf 0x24002100f0070030010) (lf 0x146027011c084006) (lf 0x7e83b41d60cd) (lf 1638417)) (node (lf 7315234859) (lf 0x1dc0de068033c1940c6) (lf 0x17e03f81b80bc03e) (lf 13423296570))) (node (node (lf 1695889) (lf 0x26c03e01c00dc04c016) (lf 0x6d834c19609b) (lf 3359063)) (node (lf 31337759301653) (lf 12819325111) (lf 1859683) (lf 14630821978)) (node (lf 15235080355) (lf 0xd8068032418c088) (lf 17114718415) (lf 17046683665)) (node (lf 4228243495) (lf 6107619411) (lf 3547567) (lf 17047289982)))) (node (node (node (node (lf 1335443) (lf 0x7503800d4060) (lf 1335443) (lf 1335443)) (lf 1466419) (lf 0x2a805802a8148088014) (lf 3277079)) (node (lf 5570224147) (lf 0x27403e01e00ec06402a) (lf 53332690034775) (lf 3391859)) (node (lf 270365) (lf 0x5f02f01700b0) (lf 0x77839c1c60a7) (lf 12482723847)) (node (lf 0x7382dc14e0a3) (lf 630859) (lf 0xb901880a4032) (lf 14362673238))) (node (node (lf 581639) (lf 12282388627) (lf 0xde06c035c1a40c6) (lf 3391797)) (node (lf 46732801155093) (lf 68723570810909) (lf 0x70837c1ae0cf) (lf 3473789)) (node (lf 10805829783) (lf 1613893) (lf 0xee07603ac1c40aa) (lf 17046683655)) (node (lf 0x5d82bc15a0ab) (lf 6375989319) (lf 0x7e83d41da0bd) (lf 0x7e02d00f8034))) (node (node (lf 1417373) (lf 0x5e82d414a095) (lf 0x6c835c1aa0c9) (lf 3547567)) (node (lf 0x45806c01e00c005c024006) (lf 0x7e82f416a0ad) (lf 0x1fc0e006f835819c09e) (lf 12080685108)) (node (lf 15100813469) (lf 0x73833c1920c7) (lf 0xfc07683a81980ac) (lf 14362001425)) (node (lf 11611234469) (lf 14027448521) (lf 0x7f83b81bc0be) (lf 0x7002e80c003a))) (node (node (lf 1433759) (lf 0xbe05c02dc164096) (lf 0x6d834819409a) (lf 3277149)) (node (lf 0x4600b00380100064028008) (lf 12819292335) (lf 7181459523) (lf 1884293)) (node (lf 1351717) (lf 58829979607107) (lf 0x7783ac1ce0af) (lf 12214255640)) (node (lf 12819243183) (lf 6107586579) (lf 3227913) (lf 15436775508)))) (node (node (node (node (lf 1089541) (lf 16913318012) (lf 1089541) (lf 1089541)) (lf 3557187603) (lf 0xf406c03541a4094) (lf 3277083)) (node (lf 12013707411) (lf 0xbe05e02ec1640aa) (lf 69825498701911) (lf 3252619)) (node (lf 10537361557) (lf 0x5e02e01600a0) (lf 0x73838818c0a6) (lf 14228185172)) (node (lf 97318121824421) (lf 13758980293) (lf 1859795) (lf 15704850538))) (node (node (lf 1630343) (lf 1482805) (lf 0xde06b834818c096) (lf 3408183)) (node (lf 0x6a827412a093) (lf 12685107373) (lf 0x7f83841be09f) (lf 3441023)) (node (lf 12819095707) (lf 0x66832418a0c3) (lf 8389501035) (lf 1376273)) (node (lf 0x5d82bc1560a3) (lf 14027448519) (lf 16980476092) (lf 0x6a02d80a8036))) (node (node (lf 253969) (lf 0x1e80b805a82c8148094) (lf 0x6c83581a80c8) (lf 3342663)) (node (lf 0x6b827c12e093) (lf 34638576148511) (lf 0x2c006102f01600a0020) (lf 12483338298)) (node (lf 2886000675) (lf 0x73835c19e0c7) (lf 0x16e03781a809c02e) (lf 15033171985)) (node (lf 12684992677) (lf 15101206733) (lf 3195139) (lf 0x7f02e80fc03a))) (node (node (lf 1187857) (lf 1515577) (lf 8389353557) (lf 3440993)) (node (lf 0x5d827c13a09b) (lf 17114325151) (lf 15504007331) (lf 16912523388)) (node (lf 99517413531813) (lf 0x75833c19a0cb) (lf 0x1fc0ef075039819c0ae) (lf 14362001432)) (node (lf 16040452267) (lf 14295916739) (lf 3260685) (lf 0x6d03580b4056))))))
set_option maxRecDepth 65536 in
private def yy_prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20a622784451001 0x20a43f884490fe9 0x20ae0c8851e9053 0x62c28f482d86b2) (w 0x1014203801c905f 0x20ce35d86a09063 0x181a41ac60700d1 0x2403485df0d5a)) (q (w 0x20e61ac8436906f 0x20aa41dc2e10b91 0xaf4150482b8b42 0x131c238483d845a) (w 0x153c02e483f8716 0x155402e454f8aa2 0x210635d863c8aa3 0x1aac2fc48438d42))) (q (q (w 0x24422c0510bb6 0x176e2ed8008908f 0x212602885e10bf5 0xe8402e484b8c0e) (w 0x213629b853b03c6 0x213e11c823b0039 0x2116004817b1089 0x9aa428c4fb0b49)) (q (w 0x434239485381a2 0x215e1e285d090ab 0x1ec242cc4010b49 0x1a8a42dc783016e) (w 0x15bc2e8485d8d66 0x21861d085b890bf 0x1f2431c3070ba5 0x1aec3434865840a)))) (q (q (q (w 0x14aa433c6af0d0f 0x14ea295c4f10a7e 0x15ac03e48698ac2 0x21b60e2853a90d7) (w 0x22432c3cb10c9 0x17862f085df09e6 0x21be10d82af0489 0x18da438c2d1063d)) (q (w 0x15a42c6487390ba 0xfec22b843a90eb 0x21e61f4841690ef 0x147a438c28910e1) (w 0x1a9c35f487b86b2 0xd6443b487d8ce6 0x94011824890ff 0x191a441c21b1103))) (q (q (w 0x1a7c31646478be2 0x8dc11a801c8c5b 0x221e35d86b8910b 0x1acc33448898d42) (w 0x19b62f6866c9117 0x2236115828b04f1 0x172447c8890b5d 0x1a8c2d742d385a6)) (q (w 0x6b2449c5e91123 0x17bc31d4895842a 0x18ee44986368bdf 0x85418f48978492) (w 0x226e35085ae9133 0x10e244ec2150639 0x227e1fd84550972 0x9da450c3e109d5))))) (q (q (q (q (w 0x10e2451c22b0512 0x126c2e548a5892a 0x22a617a883c914f 0x21e6013802310f1) (w 0x174a455c6b30d61 0xd0c20d48ad8ad2 0x22be11982768687 0x22c621583b90b8d)) (q (w 0x22ce11982c30541 0x3ec30386ad0c39 0x8b4150461d80d2 0x172c1dd85c8916b) (w 0x17ae2f586a4916f 0x22e643b83590de9 0x1b8245dc3450835 0x22f637288b99172))) (q (q (w 0xd6421e48bf88a2 0x230e341861a9183 0x10e2342c6b30d09 0x21e41f286ed095e) (w 0x1acc31b48c5882e 0x17b435485ae918f 0xebc2e345ed8c36 0x232625084df075f)) (q (w 0x1862100c20100f9 0x8407b824d118e 0x223230cc0250046 0x64437a48cb8322) (w 0x1b4436a888d119b 0x146a467c287111b 0xf2c2c648d186b2 0x235624f85ca91a7)))) (q (q (q (w 0x228a457c2ef115d 0x154c2a848d785f6 0x23662a9858e8aa3 0x22fe37480c7117d) (w 0x236e2e385590b19 0x231245fc44d117d 0x105a462c0270046 0xabc14c48dd8b2a)) (q (w 0x227c46286e491bf 0x1a42f3860e918b 0xc52307c67d0bcf 0x96a33ec28f042a) (w 0x1b82470c22d057a 0xa3c36848e388b2 0xb8436e82bd0632 0x21e445e48e585ba))) (q (q (w 0x18842ee8679095a 0x172c1dd84dd02a2 0x1ae433488e50b92 0x1a8435185f10bd2) (w 0x52c02786c50b5e 0x31c06685ed01ee 0x8c14288bf0dd2 0xa3c44c404f8042)) (q (w 0x13e02786d4819b 0x121c37288b90dd1 0x19a447188c48bdb 0x2272334c6a30bd2) (w 0x19a42d74679851e 0xa1437485ed0de2 0xb442d485bc8bdb 0x1c042f686fd0cd3)))))) (q (q (q (q (q (w 0x31c45f86d5009e 0xeb61d683ae809f 0xa2413c88cd0da1 0x31c44643af8456) (w 0x225a027c04f0db2 0x17b601280230432 0x1b42362c287117e 0x220c36e88af051a)) (q (w 0xa1c449863710f3 0x22fc02786c50db2 0x21e436a404f818e 0x1a8c2f48637075e) (w 0x1b6445f80c70b5e 0x19421d7c04f01a2 0x1a4175860b0d1e 0x1b6446783ae8ca3))) (q (q (w 0x13e063804f01a2 0x19ca1d7c6bb0cdd 0x15842c246738d4e 0x21e644386ae8d8b) (w 0x19be2f8866f0855 0x1472441c2e111a9 0xd34291488d8ad2 0x225e2b5851a9127)) (q (w 0xc5a44cc20f035d 0x15b4435489d842a 0x22e625b84e290d7 0x175245ec3570a35) (w 0xf5c2c648bf85f6 0xef42c648c58ade 0x50c18d48cd878e 0xd8c21f48cf826e)))) (q (q (q (w 0xb542de43638872 0x16e42aa855300ba 0x238e2ab858e8aab 0x23960298055011a) (w 0x66a473c56d0b19 0xd7428d851f0ada 0x38c03e48e98036 0x146c21f856d0ad6)) (q (w 0x23ae202835d11d2 0x9d244bc35f112d 0x65428e48ed851a 0xb5416948ef8ada) (w 0x23c60c881ac85a7 0x29407248f3851a 0x23d62d385bc814b 0x23d416985530b71))) (q (q (w 0xff423948f78b4e 0x1986355866091f3 0x157c306867b0d21 0x22c47248fb80d2) (w 0xb74154831a91cb 0x176e2ee85da91fb 0x1d422eec33706d5 0x24063ac88ff88b2)) (q (w 0x240e0d681910e91 0x1cf4482c2870b5d 0x22c044831a920f 0x5dc0d482909213) (w 0xa041348249030a 0x22c043873d016e 0x1d143a6821b0c7a 0x163a148c6370e92))))) (q (q (q (q (w 0x217414846378a7a 0x1d2418f82830b5e 0x17243b882f505f6 0x1d14220808b0112) (w 0x1632148c6b905ba 0xa442ac808d0116 0x16a43a289071066 0x110448485a70eaa)) (q (w 0x20ce28784168523 0x163a148c29111c9 0x14242ec08d0116 0x16dc42e45f98bf2) (w 0x21d2148c8e50522 0x1d122dbc08d0116 0x8641354875851e 0x212e425806891cb))) (q (q (w 0x234043835906d5 0x177e35685de920f 0x9fc136821910e9 0x171c2ac851a90eb) (w 0xd2424a83311213 0x115c1ac8907087e 0x165c3ac83e50ea2 0x1d1439e821901a2)) (q (w 0x13c402a86cb051e 0x1a842f886b90d2e 0x31c220827f0b5e 0x1a842f8863d10ea) (w 0x9fc3a484410b5e 0x6bc3b485b70ee2 0x21c0d481850322 0x17c63b281770116)))) (q (q (q (w 0x1d9231ec53f0b69 0x17c43a049078b6e 0x242e1f885da8be3 0x1d040d7827f0b5d) (w 0x1a8c0bb808b010e 0x17a622085f10bd2 0x16922f8c49f0b8d 0x6bc3a045058a0a)) (q (w 0x954486c08b010e 0x18ec126490f84ae 0x11044878745050e 0x16f415480ad0bd2) (w 0x65c28f463b8522 0x24460cb8522921f 0x240a489c5590b8d 0x22c043827f050a))) (q (q (w 0x5360a684de9207 0x154029863b11c5 0x18ee39e808d0116 0x10b2471c5590b11) (w 0xebc350491581a2 0x19c43598696922f 0x19d434186428ce3 0x22c04488709233)) (q (w 0x1906353864090e3 0x2dc124491b8d7e 0x247e16e85d2923b 0x24863b084530e79) (w 0x248e3a088f30ec9 0x14b2492c3ef1229 0xd643b2486790ce 0x24a61fd8838924f))))))) (q (q (q (q (q (q (w 0x1d02340c6830d01 0x241c3b849039206 0x1d244388744920f 0x21c639e8285050e) (w 0x1032304c60900d1 0x9aa206c0170036 0xfec21b492b9232 0x24be0c5851c925b)) (q (w 0x1742498c44d0e79 0x1c1c44249338ad2 0x15842c548858d96 0x191632b8644926b) (w 0x24a232bc0c104b9 0x8cc2d2492988ae 0x24e62b985d0926f 0x146a335c6a70cd5))) (q (q (w 0x86c122493b8ac2 0x182c3478616927b 0x1dc206bc06901ae 0xbc21145b78b6e) (w 0x19c4215493f8056 0x49c2a846718b2e 0xcbc1c849418056 0x250e3558604865f)) (q (w 0x10fa4a2c4f11039 0x8643dd49478286 0x15c42c649498436 0x15c4431494b8416) (w 0x80601e820090c7 0xf8a34bc6970b2d 0x49c062494d874a 0x2192093c25f04b6)))) (q (q (q (w 0x13fc487494f8606 0xba425585ca921f 0x254e0cb827c92a3 0x255611082e10531) (w 0x19724abc19104e9 0x484426465d8d56 0x171a426c2a7053e 0x256635286a70d7e)) (q (w 0x1fca4adc3e10b19 0x15242d6495d87de 0x9d40c887f692bf 0x1df24b0c28d0466) (w 0x5624b1c7f1089a 0x10da4b2c135023a 0x71414f496786a2 0x25ae4b282a092d3))) (q (q (w 0x1741ee86370b69 0xb0c16082bf0ff6 0x61413646378552 0x167c417883092db) (w 0xb0409d81589063 0x16d24b7c317063a 0x146a4b8c6b30d62 0x213e427897386a6)) (q (w 0x25d60b6816b053d 0x10c24bbc1670305 0xd3421848939126 0x15642e2889292f3) (w 0x25ee154829e9127 0x196a4bec1c3053d 0x25ac18d465b8d3e 0x177e2ef800892d7))))) (q (q (q (q (w 0x18de3aa86e70c6d 0x3cc07a80b502a1 0x1aac31385f30086 0x1a430586050d1e) (w 0x10c22f9c49f0952 0x344140826d1232 0xe942c646058432 0x11f43f943a58b0e)) (q (w 0x14433d86009233 0x25fe08c82468c03 0x2d605a82b7048d 0xba44c0c4a30b95) (w 0x7cc0f882689307 0xad42458050930b 0x1a24c3c5b5056e 0x153402e49439286))) (q (q (w 0x2bc07849898a96 0x26361ef84e89317 0xa824c7c1410541 0x25c43514991826a) (w 0x17ec29f898692e3 0x260c03486070d5a 0x1acc35386b10d7e 0x114c2d786a30d4a)) (q (w 0x9fc147877d0f56 0x1ac63a986e50e3a 0x261c2a1854100a1 0x1a430386ad0bf6) (w 0x213a2a0c48d0ab6 0x256c4b545fb8b42 0x1fdc2fd87550c0f 0x1f84373871f0ab2)))) (q (q (q (w 0x25ae1d2805c909f 0x1b9c42782c1057e 0x1812427c5590eaa 0x8544274605893e) (w 0x1a263598688909f 0x181a31cc6a70c71 0x1d5437387f70bf6 0x17c22fdc2150e3e)) (q (w 0x1fc44148607911e 0xb044b548298fea 0x17ec15f87550dce 0x17222fdc7e1042a) (w 0x1afc30d85f305ce 0x256435386830956 0x3442d786a50d52 0x1b9438e87f112c6))) (q (q (w 0x1df43df85f38ea6 0xd64418843e8c37 0x1ff4467813b0be6 0x1d54373856910d6) (w 0x25843df831b0e3e 0x1df413f85fb109e 0x1fdc44e828f0f56 0x25c42d745f3842a)) (q (w 0x1fdc2b485fa8dcb 0x25bc09b843e92d7 0x20a41ac883102b2 0x213c38f87550dce) (w 0x25843df82830582 0x1ff42f982bd0f56 0x20a618e87f712d6 0x186c1ac845906d1)))))) (q (q (q (q (q (w 0x1743fb884f07b6 0xafc3aa86e70582 0x1eac4b087bf0506 0x17cc4b587fd057a) (w 0x1ac43fa43db9052 0xecc173849509ce 0x17242e383130882 0x1ae41ed85af0a56)) (q (w 0x1aec1d386a50d16 0x1abc2c786a70d26 0xf743fc86b50d6e 0x25ac3fe85610c6e) (w 0x213c4b087bf0506 0xb0402e87f70bf6 0x1fec15f87550dce 0x17cc15e87ab0586))) (q (q (w 0xece349868a8627 0xc4e3f082150625 0x148a1edc28110a5 0xf042c645f389f6) (w 0x15242dd45fb879a 0x186e1af85228b77 0x21ac2c683d70fc1 0xbcc03e87f7042a)) (q (w 0xc4c38f875505e2 0x18de16185bc8627 0x2452345c23312ad 0xe7c1974693889a) (w 0xe7e0448964865f 0x60a0c0c02d0301 0xbc1a54183805a 0xd1e01783468697)))) (q (q (q (w 0x6721a4c02f0691 0xf40cd419d807a 0x3a601d80e88337 0x39a075c03b01d5) (w 0xec07240e78076 0x1a9601f886481cb 0x11a0acc08902b1 0xe402240478072)) (q (w 0x31601580c4808b 0xd821f1c08d07c5 0xec0524361807e 0x1ac6046894c814b) (w 0x10a35cc1d712ed 0x2141e840438042 0xcf6013833c87a3 0x61a1a7c037069d))) (q (q (w 0xcc06d4187806a 0x2ee01180ba81b7 0x53a0a8c08302a1 0x13ec434414f8106) (w 0x36601980d89053 0x23ba2f6c2830bd9 0x8d44a9483189fe 0x219601f894e909f)) (q (w 0x23aa434c01511d1 0x140c436486b802a 0x178e2f1800890db 0x142004c5e50011) (w 0x17f402845e58bfe 0x14630180508bfb 0x1a22ffc60b00d1 0x18a40b140698c1a))))) (q (q (q (q (w 0xfe633383f882c7 0x165a301c6950b2d 0x1a6c2cb460b8d32 0x165e34e85968c1b) (w 0x180a314c6830ce9 0x1acc32446038d76 0x58e35981628c93 0x182a333c6b30d2d)) (q (w 0x1aac317460b8d4e 0x1936355864c8c5f 0x17da318c6ad0c61 0x1a7c30a45f78d3e) (w 0x178e34f85e28c2b 0x17fa2f2c68f0bc9 0x19ec03445ff8d1e 0x2632a800880d3))) (q (q (w 0x72028c65500a1 0x1d400e403b8076 0xe601c801c80eb 0x7201ec03d0039) (w 0x1c400e403f807e 0x1ce039801c80e3 0x7232ac7070039 0x1c3c00e46758e4e)) (q (w 0x1a0e397801c8cf7 0x72347c70b0039 0x1c6c00e46958e26 0x1a6639c801c8d2f) (w 0x7234dc72b0039 0x1c7c00e469d8e6a 0x76391801c8d3f 0x1f2008c01100f9)))) (q (q (q (w 0x5403e40138026 0x1f6361807c802b 0xc604080310085 0x112021c029008d) (w 0xb435c40458052 0xe60148038808f 0x1f232ac6cb0ca9 0xbbc459407d8d96)) (q (w 0x19d637786748d4f 0x1a0a33dc6d30cf5 0x1b3c34746838dee 0x1a5636b86948d1f) (w 0x1a6234bc6e30d2d 0x1bcc34d46998e06 0x1a7637f869c8d37 0x7234fc6e70d3d))) (q (q (w 0x13f4434401d8dd6 0x1ab627e886a8d57 0x76e29a81db0a75 0x97c12e81df0301) (w 0x10a6214826c83bf 0x1ace01f803d0a45 0x1ae6015802f0839 0x1aee33a847d0d35)) (q (w 0x1b0e34d84490039 0x1b2e22484530efd 0x9da0eac1d50a6d 0x8c442c46ef81c2) (w 0x5c41c7853a8dff 0x11343c147078036 0x1f0a365c6cb1002 0x146a385c78101a2)))))))) (q (q (q (q (q (q (q (w 0x114c3bd470f89fa 0x51407347138fce 0xffc28085a48e37 0x134c03c84ce8e3f) (w 0x140c11785a4899f 0xb4015825e89a7 0x1c9e17085ca8e47 0x3aa395c53f1049)) (q (w 0xec21d40eb828a 0x76c0e3472f807e 0x262429a47358a76 0x7144c485368e73) (w 0x7fc101817490b3 0x21ae29f87c890d3 0x22ce3c782850ee5 0x972474c0d10861))) (q (q (w 0x23ae2d580c3059e 0x1e5a1b3c3670b11 0x23be2d7879b0892 0xdba4a6c1c51099) (w 0x9a24a7c3c10792 0x125c40949538442 0x1ffa4b0c81b1012 0x20024b2c49b093e)) (q (w 0x25844b2880b094a 0x2324242884a92c3 0x1e5423d879892d7 0x1eb24b8c79b12df) (w 0x197a4bbc7af092e 0xdc1d8834f0012 0x53c2f286268013 0x185630a86088763)))) (q (q (q (w 0x16e42de82d50a9d 0x189e23d881a85ab 0x19d24c3c0b70ee5 0x1d7400a80110026) (w 0x21404184de8ebb 0x26562a485b89327 0x199a16ac2d50f3d 0x1b4c16a499789e2)) (q (w 0xb5627885a70e82 0x31c28d85a104ed 0x10b43ce827f069a 0x1e3c22488ef0ce2) (w 0x1c9c2e382dd0ab2 0x18a430186a10b96 0xfbc33386bd0c1a 0x212a477c7a30436))) (q (q (w 0x1e624ccc2e505c6 0x25843cd82d511de 0x25c43d087970f1a 0x23be1df83e285ab) (w 0x9aa4b8c3cb06c1 0x19bc350499b85c2 0xf340a284d48cdf 0x2676494887f11a2)) (q (w 0x212a4a7c045129d 0x13524cfc7630e5a 0x24a443f8145129e 0x1d043c9879d08ae) (w 0xfdc2f142d585aa 0xfac1f685da87ef 0x12242428848929f 0x1e6c16a896e9343))))) (q (q (q (q (w 0x198e33183d085ab 0x155230ec1ed0c39 0xff449f896f8e82 0x157a4d1c7950b4e) (w 0x4401e49a58d22 0x4ec18d49a7802a 0xb544d187a09353 0xab405c82469347)) (q (w 0x15243cf49ab8436 0x26be1f3842c935b 0x14da4b7c6d312dd 0x20120ddc5030376) (w 0x268431149b189e2 0x261430a80d88c47 0x268441a461584d6 0x128c25082e31367))) (q (q (w 0x1a8444385c70b92 0x26b24dac44f0b5e 0xaa42df89b30ab6 0x188c0a780b7048e) (w 0x172c17282e312d6 0x1a0435088870436 0x26d446389ab0d52 0x113c2d786a302f6)) (q (w 0x53e39f86d10e1a 0x20d407c81ed0539 0x12842e289a108e6 0x166c0a784950946) (w 0x86c0bd89b512de 0x192438686d10e7e 0x53e22785af0d46 0x231c0a789870491)))) (q (q (q (w 0x86c22785af0d46 0x7b60f6884a829f 0x188e0cb835f134d 0x53c4b5c2870ee5) (w 0x8d411b8698829f 0x261e1f3880892df 0x268c16a814f0f45 0x172c06388a4829f)) (q (w 0xb5631f86bd04d6 0x36a0e3c16b038d 0xfb42ef40db812a 0x53c3d048a587d6) (w 0x127c4d7414f8f36 0x178627a85e09343 0x1e324d1c4f10f69 0x121c3cd414f829e))) (q (q (w 0x22c625488b09357 0x17e2294c5290369 0x1c1fc49ad8a8e 0x36c4c540078006) (w 0x21240e7829b01f6 0x20d430c861f0c2e 0x128424f84dd0bfe 0xb8c17082e50436)) (q (w 0x8402780f281b7 0x149c0da44dd8046 0x122c1d884de8a4f 0x212441a84a1075a) (w 0xa6c0bc81b48763 0x187c317854101f6 0x36c2f285f90b8e 0x91c24581d3015e)))))) (q (q (q (q (q (w 0x230c24685b5127a 0x22ac4638649110e 0x16bc35186a10d52 0x86c157877308a6) (w 0x1b4439f82e305ca 0x53c232896b0e1a 0xb8e2f686d881b7 0x7b22ffc4531209)) (q (w 0x24f414b85c903a6 0x1a844638649110e 0x136c2d7821b0d46 0x1cfc15785b50916) (w 0x128c246870d0da2 0x24430e41ed8942 0x91c14c82970b92 0x1abc31c8647110e))) (q (q (w 0x128c25081ed0d6a 0x1c3439f821b055e 0x1940da41ed891a 0x18cc30f80fb0c7a) (w 0x24424586010bca 0xa6414b81cb02ba 0x22ac324893d048e 0x172c35f86bd0c72)) (q (w 0x86c157848d03da 0x19ea0f6c6d10e7e 0x25ac0f644db8026 0x36e232814f01b6) (w 0x7b624985e50ced 0x3d206dc0db0f35 0x1e8a095c1310256 0x121c48c40db81b6)))) (q (q (q (w 0xa6423485ca8927 0x1a8c3508649110e 0x1e6c23e879888d3 0x202206dc0db029e) (w 0x4c34a414f8892 0x185e3a28011002a 0x1ec230cc39d07c5 0x151c2da4677890e)) (q (w 0x2466110899a8db3 0xac42da81cf052d 0x36e06d878c9317 0x264a156c2ad12fd) (w 0x18724bfc6a90d02 0xa6414b80b3025e 0xab2097c21b048e 0x25fc2d742ad8436))) (q (q (w 0x25fe0cc851c8c3b 0x1c3a4cdc14108ed 0x140c2d249b586ba 0xb8442949b7846a) (w 0x102c11b85a49373 0x26f62ff87729377 0x199a4cdc99b08e1 0xf9c21549bf914a)) (q (w 0x16d424589ac9383 0x10aa4d6c2af091a 0xff44b049c387e2 0x58429349c587f6) (w 0xfec22b841a82c3 0x17de2fb85fc8a4f 0x105a41cc4591071 0x57c0da49c7816e))))) (q (q (q (q (w 0x27262cd843682bf 0x107a4e5c4f10c05 0x23427649cd87f6 0x109437349cf8112) (w 0x182a4e8c02b005e 0x180a305c6bf09e2 0x183c25649d38bc2 0x183e4e98834895b)) (q (w 0x3ca4e9c3e70f29 0x245c2d749d5816e 0x72c0da49d7885a 0x11144d741cb82ba) (w 0x2414439824693b3 0x13b2439c451016e 0xf6445c49db87be 0xac01784249173))) (q (q (w 0x27762b0851c884b 0x277e00980150075 0x1cd2293c3450a4d 0x87c12347358b42) (w 0x7bc13640af815e 0x4f407249e184d6 0x13d410e866693c7 0x1b6615a86d893cb)) (q (w 0x211249dc4fb1275 0x4434d484582f2 0xcf234dc7610026 0x7641534395872a) (w 0x127447449e78542 0xf84276449d8896 0xf9c22389c693d3 0xb5c16c805c938f)))) (q (q (q (w 0x16402b855685af 0x273622a89cc85b3 0x2c16882c30479 0xf1423b423d801a) (w 0xcec19c884693d7 0x27b617a85d4908f 0x1f24f7c215035d 0x174c26684cb05fa)) (q (w 0x27be4f786d293e3 0xdc24f9c4510d9d 0x27ba4fac6f307c2 0x22b24f7c029005a) (w 0x16041b549f785f6 0x27e637b88d106b2 0x1b9a4fdc56111a1 0x110421089f393e6))) (q (q (w 0x168c2ce802f0056 0x27f6146867a8843 0x2c4f785bd047a 0x8f62ce800f001a) (w 0x105a4ffc4150491 0x5e44a786030a16 0x1b6405b85f90492 0x2c14786950d1e)) (q (w 0x1b04007800d003e 0x2d4247827f0d92 0x1b4c14786950d1e 0x1a8444588ab118e) (w 0x8f434e85af0d46 0x168c2ce893f0dce 0x3c006800b042e 0x8f621089ef04fe))))))) (q (q (q (q (q (q (w 0x2c243893f0d3d 0x14da210c00f001a 0x26142e446d38386 0xbdc13d4a0185ce) (w 0xabc3724a03831a 0x63c1048206940b 0x281e1438872840f 0xa7a4c0c2e51301)) (q (w 0x1c8c36b4a09857a 0x1c8e11e827f0506 0xac01682d104c1 0x180c3504a0b847a) (w 0x283e14286ce941b 0x1752508c2ff0ba9 0x15a43414a13897e 0x2856007800d0016))) (q (q (w 0xae62f2864b0571 0x174250bc84104d9 0x148437b4a19942a 0x165c3228269030a) (w 0x131c375867507de 0xbfc03e84cb0792 0x16942e984ef05fa 0x282c34a8219047a)) (q (w 0x247c006800b001e 0x191636d8a19142a 0x1bde068892b1229 0x1f425e86c30d1e) (w 0x174c16e82fd05fe 0x1a5410c864507ca 0x1254007800d1416 0x28644f886eb0016)))) (q (q (q (w 0x1bca322c6db142a 0x131c25e867508f6 0x1b9c17e82ff00fa 0x2c32285a70ba6) (w 0x285450c800f001a 0x16a414186948c8b 0x1c8c007800d0016 0x174a322c6db0c8a)) (q (w 0x12f435d46c3942a 0x2c007800d098e 0x1b0c17e82ff00fa 0x2c50c86450d3a) (w 0x250a03ec00f001a 0x9a424585f903d2 0x262c14b8983116e 0x19244438841091a))) (q (q (w 0x16bc35186a11156 0x9fc154868f08a6 0x2c016825f04c2 0xac007800d003e) (w 0x88411e86c90d82 0x121c37341e985c2 0x1b7c36d81e90b56 0x11ca0f4c07d0e06)) (q (w 0x1c9c14c849501f2 0x88435788870c8e 0x72a322c59b05c2 0x91414b85c9130a) (w 0x231c32488871082 0x16bc31786a30d42 0x1104141863d135a 0x1914243869f0d72))))) (q (q (q (q (w 0x884364801f0b36 0x1bcc23e8675055e 0x2c007800d05c2 0x10841fe869e8c8b) (w 0x3c006800b090e 0x1ae614086ce8843 0x11f433a86450841 0x2c37981e90d2a)) (q (w 0x1b7c36d800f001a 0x7b20f4c07d0e06 0x11a4156839b025e 0x262c2e48727116e) (w 0x22ac4638649110e 0x1b942d786a30d42 0x88436486c1003e 0x1072097c2af05c2))) (q (q (w 0x104c34f84250b36 0xac007800d0016 0x17e2209c441005e 0x4cc4a1839b022a) (w 0x261414c898b0b6a 0x172439388b704d6 0x221c42086470d6a 0x104c12386350c72)) (q (w 0x7c15786b9025e 0xb8411086c90d82 0x27ca08ac4d90e06 0xa3c33d412f8b56) (w 0x4bc210c25f0827 0x3c006800b005a 0x1082097c23d0056 0x3c006800b005a)))) (q (q (q (w 0x57a210c23d0056 0x17e20afc2970c7a 0x1b9c0af82b3091e 0x250c31984210b56) (w 0x9a44c2813300d2 0x172439388b704d6 0x192444388411316 0x16bc35186a11156)) (q (w 0x1b24360801f025e 0x1c0c50782e10442 0x1b6c03e81150dae 0x108a08ac6df03d2) (w 0x1a844438727138a 0x169c50586950bfe 0xac007800d0016 0x4be38184d9005e))) (q (q (w 0x26fa0afc5a91415 0x261406488350bc2 0x9ac134815b0266 0x92439385c9116e) (w 0x1a8446388871082 0x1b0400f89050d46 0xa1417082210d92 0x1b9c00fc0b708a2)) (q (w 0x3c0af86950b4e 0x1c0a0adc00d0016 0x340058695003e 0x3c34e815f001e) (w 0x1a4a00fc00b001a 0x9ac25286430c52 0xf941fe80d10cea 0x274422a893f0dd6)))))) (q (q (q (q (q (w 0x7c34f812f0de6 0xb84110828502b6 0x34005869d0e06 0x11142d7401f801e) (w 0x45400f86ce825f 0x7e36d807d0dbe 0x92203ec3fd0845 0x143c12441158a0e)) (q (w 0x165c33685ef082e 0x27e434b415b8c1a 0xa4007800d0016 0x56c1f3801d005e) (w 0x16642a486fb09e2 0x3400585bd0b7e 0x1b9c05b8451001e 0x1a74161868f11ea))) (q (q (w 0x7c007800d0016 0x57e36d82830432 0x16bc2ff844113e9 0xdc20f4c02f0052) (w 0xbc01483e108b2 0x1a7c22b841c8567 0x1bcc35d84870806 0x9b4068801d0566)) (q (w 0x1a3c0f486a11082 0xb410a81a9030a 0xa4007800d0016 0xa0c10c802f0056) (w 0x9b40c288928053 0x16bc48b842e805f 0x1b6c01486e283d3 0x4cc2e5402982be)))) (q (q (q (w 0x250a099c2e904d6 0xa433d415f8ab6 0xa6007800d0016 0x1b5c15e841304b1) (w 0x34005802d0052 0x7c11e802b001e 0xa624b8692803f 0x1482015c1c3054d)) (q (w 0xb74456402d831e 0xace25e85d0847b 0xba611283ed0ccd 0x14d21f6c2fb0ba5) (w 0x10ba209c471079a 0x125c216441d87ce 0x12942e5442187de 0x11a618285d2884b))) (q (q (w 0x27f2287c3d90b09 0x7c007800d0016 0x1604274400b93de 0x3e09e8110801b) (w 0x1b4a00fc13d01cd 0x3c231cc4fb0aee 0xa3413d40f181a2 0x5e410e824884f7)) (q (w 0xa34177868a8c87 0x10bc1db842c8c8b 0x191e1f0836a876f 0xcee19d83391089) (w 0x23da345c22d061d 0x171a32ac00b0caa 0xe9c1a34695894a 0x153e005854e8d3b))))) (q (q (q (q (w 0x155202ec00b00b9 0x2c16945558016 0x1a7e00588f685a7 0x49a2a8c00b0aa1) (w 0x2c4c441278016 0x1aee005884c8d73 0xfa359c00b0d65 0x2c397403f8016)) (q (w 0xf6005803c8d83 0xea03ac00b00e9 0x2c038403b8016 0x1b0e005873880e3) (w 0x2532039c00b00e5 0x2c42c46c98016 0x1b4e00589a68d9f 0x277a311c00b0c45))) (q (q (w 0x2c16b46d78016 0xb5e19189c28017 0x28612f80a1024d 0x4c00a80110d1d) (w 0x29c38d468f8e7a 0xff44f588f8814f 0xba411185e28db7 0x98c2ce82588dbf)) (q (w 0x1cd4199851a84b3 0x13ec11786b3045a 0x8542c742638462 0x15f417e85d28dc7) (w 0xbac32685f88dcf 0x1472375c2af056a 0x116c27146f3831e 0x47408846fb87c2)))) (q (q (q (w 0xfd61fa83f6823b 0xd3a1fbc5090ccd 0x127c2e3842b0772 0xb14163805c8e07) (w 0x1c6e0e28538858f 0x10a2391c0190189 0x8542c344298b2a 0x1cd6481873c8e5f)) (q (w 0x125424f84e50ec1 0x1d0239cc08d0112 0x1d24442827d0322 0x172c16e873d11d2) (w 0x221c1d78431018e 0xcb439a85af0d42 0x21c1b78371069a 0x1d4439c8765011a))) (q (q (w 0x1ce60c2851e86e3 0x66a1b8c93106e1 0xcc41a3484592ea 0xcc61988348868f) (w 0x11fc3b084b30eb9 0x1b4035806f090e 0x213627d87648967 0x167c211841b0c76)) (q (w 0x238c2e3463b8b32 0x241c046808b093e 0x1a1444385130a7a 0x240c2d786a30d42) (w 0x1cf442685e90eca 0x116c22b87610eb2 0xd1c19b84ef0882 0x241a19bc0550c76))))))))) (q (q (q (q (q (q (q (q (w 0xdba1b8c33706e2 0x21c1b88759124e 0x15431d8347011a 0x2dc46e4337866e) (w 0x49a1a3c28710e6 0x16321b8c25f0136 0x21c3a8836b0a2a 0xcdc198808d0116)) (q (w 0x244a02ac76500aa 0x15241484331910e 0x3da148c85d139e 0x177c08b85f50062) (w 0x93432183390676 0x1cf406580b7082e 0x1104382807f0d8e 0x1a8c463888b07ce))) (q (q (w 0x16f415486a91186 0x11041d7842d0522 0x2242748495139e 0x11042d783e7011a) (w 0x110444d407f939e 0x45e22d875081ef 0x273c07b807f0eaa 0x1fc168874480ff)) (q (w 0x273c48082910b7a 0xe34238407f90e2 0x22447f84e481ef 0x1d72126c759011a) (w 0x1bc12684af08fe 0x1fc3b6806d00d6 0x102c42a424d8eb2 0xebc44388b08523)))) (q (q (q (w 0x13be1468956866f 0x16bc07785dd082d 0x103c046808708be 0xf9c39e8447084e) (w 0x17ac216842b069a 0x111c35f866b0ce6 0x12544e783e70e7a 0x934046808909d2)) (q (w 0x224274849511b6 0x1db2077c08d0116 0x3bc3b8807f0966 0x1fe046808909d2) (w 0x3be2e581310859 0x1fc3aa8117139d 0x45e22189a080ff 0x4c603f84870ec1))) (q (q (w 0x912126c21907b5 0x8ac34543db8c6a 0x1db2221c06d00d6 0x2482098c6690262) (w 0x98c2d2444780fe 0x16ac02a87650ac2 0x1d8423e875d07fa 0x1bc334876d00fe)) (q (w 0x4c43aa806b00da 0x19f422185a48967 0x1da431e82a90e82 0x170c02a80890966) (w 0x1d741fe88ab0b56 0x1db403f876108fa 0x1ac036806f0cd2 0x248a044c1310eaa))))) (q (q (q (q (w 0x1d92098c08b010e 0x22435185af0e6a 0x17fc39e4089888e 0x22430b807f0ec2) (w 0x1fe037806d00d6 0xd642b085e906dd 0x21d4068875911a2 0x5dc48681a9030a)) (q (w 0x154046808b010e 0x1d0403f86a11082 0x4c43a487510eca 0x21fc3ac40558e7a) (w 0xa7a046c0c701a2 0x6a40c180470472 0xb7417081850e9a 0x1d54046826b04da))) (q (q (w 0x154122891d0552 0x1d2439e89030432 0x4c43a087650ea2 0x1a8c35088c71082) (w 0x1bc044861700fe 0x21c036806b00a6 0x9b2029c5b70116 0x14c3b240558432)) (q (w 0x1ae17a85d280a7 0x62413a406d8ac6 0x1fe0e2853680df 0x16d2043c1670301) (w 0xb741354089855e 0x2dc14082468117 0x10c443e88d4811b 0x8cc18282748263)))) (q (q (q (w 0x110e170895284d7 0x1fec4138117100d 0x12ce00986d2888f 0x1aca100c0530401) (w 0x14c00880150026 0x7e051801e8b6f 0x1a0a2eec8bd0b6d 0x14c0098011002a)) (q (w 0x17d605189e28bd3 0x5820e3c1fb038d 0xc941ca4161839e 0xc961468a02839f) (w 0x1c6a1cac5730be5 0x16ac37f45f38a06 0x18d62b686f28c2f 0x267a004c3270011))) (q (q (w 0x168438343278dea 0x19ae2e180da8c77 0xd1a19dc0250675 0xadc375434788a2) (w 0x1a2e2c986de8d07 0x19aa359c2370ddd 0x158c402466b847e 0x14c25946c78a7e)) (q (w 0x1b4e07184388967 0x1a9236fc2030965 0xe8c1a446eb8286 0x27221a4c36d06de) (w 0x15e42e8436d86aa 0x16640e186ba8af3 0x9d235dc0530b3a 0x11fc40546ef831a)))))) (q (q (q (q (q (w 0x1b5a249c4930fea 0x174236bc0530022 0x1bfe02985d50dd6 0x11c2382c0a3021d) (w 0x8843d247078b36 0x554274471b8f4e 0x1cf610685868e6b 0x173a3a0c3c90401)) (q (w 0x23b22e7c6670d7a 0x1ae42c54745831a 0x138602984e102ae 0x9c6170822104e1) (w 0x1c21dec3bd0c31 0xb4c2df40df81be 0x1866029858507be 0x17ea3a4c4530ee9))) (q (q (w 0xa143d2474d842a 0x1d561e1851a8ea3 0x722382c13d0e09 0xe3a1c4c01b0712) (w 0x263a3acc3c30666 0x26c0724761828e 0x147c375851c81cb 0x136a375c05304f2)) (q (w 0x14da26dc053002a 0xb1a3b2c0530a9e 0xe9c21142c780a6 0x174c36f827c8ed3) (w 0x4c01f85208edb 0x14c2598011002a 0x21361ab85208ee3 0x283409748558ad6)))) (q (q (q (w 0x14c2a7485987ce 0x176029805c8a9f 0x10a352c0530d49 0x14c022404380a6) (w 0x15560298554808b 0x1a7a169c05305a5 0x14c2a8469f80a6 0x1ab602986ac8aa3)) (q (w 0x1ae242ec0531281 0x14c43246b980a6 0x56029801490cb 0x4a008c0530021) (w 0x14c361401380a6 0x1b2602986c88d87 0x188a367c0530d9d 0x14c005462380a6))) (q (q (w 0x172445b88fa8017 0x21c6142877e80a7 0x1e5c0c482ef04e9 0x10041ff801d0b46) (w 0x1f02439c27f07f6 0x21c61fd887310e2 0x15ec2ec83c90a45 0x228436548738b3e)) (q (w 0x21a436b8145026e 0x11041fd85a30b3e 0xa9c090800e90d3 0x16bc4348167053e) (w 0x21c41fe85a3109e 0x65c28e83cb06c2 0x74401890f0b3e 0x21941fd840107fe))))) (q (q (q (q (w 0x167c0cb890f0a3a 0x200c20083ff003a 0xbcc352400f87f6 0x200c2cf851d0a3e) (w 0x62c3cb486587f6 0x200c20083ff003a 0x180c1ed486987f6 0xa7c3d682a90432)) (q (w 0xf6e0bb816702fa 0x13c431e853f10cd 0xb2c2a885b890cf 0x166c1548867100e) (w 0x1b2a43ac3fb0ab2 0x4d402e83dd09ca 0x21d4150876101fe 0xf6c0ba81b10372))) (q (q (w 0x1584009880509e2 0xf2c1b087970c6a 0x21a428e851f10ca 0x3c3e085af0882) (w 0x168c1f2859f1006 0xfec20083ff003a 0x18dc403400f90e2 0x166c296853f026b)) (q (w 0x71440284f10362 0xfec20083ff003a 0x156428e88028373 0x1a8c344859f0372) (w 0xffc00e816b001e 0x4a0dcc3fb0802 0x200409f83070566 0xaa423e82a5053e)))) (q (q (q (w 0x215c1c742b38c7a 0x201429b854b10da 0x1ffc2d1859f0566 0x16d4184897a8567) (w 0x15bc2b886c70026 0x741fe85a30566 0x22ac1fd840107fe 0x4d40dc800f0d46)) (q (w 0x200a09ac3fb0b36 0x201429e85370ac2 0x1f8a159c63d0b6a 0x27141fd84e708b6) (w 0xb7408e85cb092a 0xaa4152829f027e 0x167c34f88070566 0x1a8c45584010b46))) (q (q (w 0x6e400786a1110e 0xfec09a880907fa 0xb2c164805c801f 0xb0415f805c823b) (w 0x6e60e08012826b 0x167c434888d1005 0xbfc50941c187f6 0x884305883a8567)) (q (w 0x202400787d307ca 0x158440285590382 0x200c2cf88690a3a 0xbe4476400f87f6) (w 0x15ac00985a30f2e 0x20c42cf88690a3a 0x10041ff801d1006 0x3e1fd800f0f82))))))) (q (q (q (q (q (q (w 0x70628e89710a3d 0x96a005c5530015 0x2c2dc42bf82fa 0x71a005c8f50b4e) (w 0x167c29d81db83b6 0xb3c166805c8583 0xb2e22889048593 0x174a166c19104f1)) (q (w 0x15740af43cb85fe 0xf6e18285d882bf 0x1772272c3bf06c1 0x602305c51d0332) (w 0x49e09380c500ae 0x1b1e27f84fd0075 0x56242bc04506dd 0xe8c19a4865859e))) (q (q (w 0x10fa1bdc37b079e 0x72434c1990c46 0x7600a80110026 0xd741af8011007d) (w 0x8ac145895690e3 0x21f62b485d690eb 0x22162b5856d0dad 0x224e2bb85750dad)) (q (w 0x9e244dc01310e1 0x8ac14482f70dae 0x1a62450c2f90402 0x13ba34cc011002a) (w 0x38436348b18dd6 0xb4c2df48db90fe 0x64414688b091bb 0x23de17782a091c7)))) (q (q (q (w 0x226a47dc35d0a45 0x226e1af82f905ee 0x23fe07182f904f9 0x2132480c4510ef5) (w 0xd4c415484d8af6 0x241e2b885d29207 0xa9c3b081d90391 0x19520ecc1410466)) (q (w 0x148232ac237046a 0x5fc12c490d86b2 0x16642d0825e84b3 0x247e2b985d89227) (w 0xcfc1b5839d0669 0x1b6c19784769243 0x4c34c46db87fa 0x3de20480f68d33))) (q (q (w 0x248e02c805b05b5 0x249e0a1813d054d 0x16920a7c14f1035 0x127c401492b89fe) (w 0x127c40c4931902a 0x96a49fc827100e 0x5b42d249418b56 0x86c46f416d8a46)) (q (w 0x253608f810e91bf 0x25c610281fd0a6d 0xc1e18383090025 0x1e2a4bdc1bf02e9) (w 0x2744a6498988a6 0x262e27887da929b 0x98226ec4dd0d99 0x112440346cd858e))))) (q (q (q (q (w 0x1ec187498f9032 0x267e164825c861f 0x268622884450efd 0x1f4c4d3c0d10ef1) (w 0xc3e03c830e935b 0x1b0611782310d81 0x26fe3fd83e7100d 0xc6a366c22d0d99)) (q (w 0xb843e549c3873e 0x5044a649c98fba 0x1c6e4a4871a939f 0x42402e81bb00e1) (w 0xabc14d41bb8202 0x27460aa89e89293 0x1ec24efc3c7065d 0x5fc4a049e38112))) (q (q (w 0x426084807093d7 0x27be3ec87270f8d 0x27c614182870eed 0x27ce29a81ff0a71) (w 0x205212fc28f04bd 0x26c01d49f5890e 0x200424387f093f3 0x220644086d493fb)) (q (w 0x6d2501c10100b9 0x6d614d829903d6 0x1e1214cc9a112c5 0x3ea4b1c803122a) (w 0x127c3e949a1825a 0xf413d4a0b8fae 0xe2c2094a0d8076 0x261e4c387fc8827)))) (q (q (q (w 0x1f743eb84870fa1 0x28e051803a941f 0x284e3bd844d0fc5 0x207a32ac6550b49) (w 0x27f440349f593ea 0x28660cc8274942b 0x1fe24bdc97b0025 0x6540094a1b890e)) (q (w 0x65611c84ff12f6 0x28761e483cd0a45 0x25a250fc84100a9 0x27cc00a49698472) (w 0x27ce204899b0826 0x28861e083cd0b15 0x152511c5ad0b49 0x14fc3ed4a2581a2))) (q (q (w 0x28a62788822944f 0x205a515c20d0635 0x121c3df4a1b9436 0x8ac2d24a2d8f8a) (w 0xa8e09a82a2945f 0x722518c337064d 0x22d645a82a503fa 0x28ce3f0844f0fcd)) (q (w 0x1aea515c2f11455 0x25c44be46bb8ace 0x4141c0805c92fb 0x28d6204847308e2) (w 0x1f9a51bc4c710bd 0x28ee3f08a39890e 0x4d447bc23311ed 0xabc10d8296947b)))))) (q (q (q (q (q (w 0x29064508276947f 0x138a480c9010fc1 0x16fa521c3e108b2 0x75c0434a458586) (w 0x291e06d87d6810f 0x532524c4530e75 0x2124332883507a2 0x8e4364405180a2)) (q (w 0x5fc0f2414d8a06 0x7961628211037a 0xf462a382b10b69 0xb140bf822d04b5) (w 0x15340f246658b56 0xa3c164831683cb 0x90c20b46c9842a 0x1be11a806e8487))) (q (q (w 0x292e3eb821b0f61 0x1ace03786b31419 0x5fc0d24a0d851a 0x5c06241a5851e) (w 0x1a6e00a869a949b 0x1f2527c3e70f7d 0x154442e81210db6 0x169c47a89950b72)) (q (w 0x8342b384e08db7 0x217610d860289c3 0x26a20fec1fd0541 0x8e415248f5828e) (w 0x29460ab80cc9353 0xb0c17889c30541 0x1b064b386c094a7 0x259e091812504b9)))) (q (q (q (w 0x23920bac1c502e9 0x114c3c448e58506 0x1d243d84a559032 0x114c22887f48e93) (w 0x130e26185d094af 0x27ce280838d13e5 0x13a226dc01109b5 0x286c4114a5982ae)) (q (w 0x23e44a6807c9047 0x15c417e85d680fb 0x286e1078314929b 0x1724cfc28f133d) (w 0xf1c1c84a5b8242 0x274e4e9879694bb 0x1e5a52fc6290c19 0x47c0624a61822e))) (q (q (w 0x43c239409d813a 0x543838a5d00b2 0xbfc062c59b0022 0x242a087ca370baa) (w 0x258c3e3411f87e6 0x24604881b48e0f 0xe22053c433014d 0x140c367438980f6)) (q (w 0x188e0cc86228867 0x2522367c4ff1221 0x83c0d2490b8436 0x1b062d186c0834b) (w 0x762488c23912f5 0x13fc0b641d980ee 0x19562d3865482db 0x294a45ac22d1169))))) (q (q (q (q (w 0x112438142098412 0x1464c980508e07 0x15020ecc14703b1 0xf7446c45418aba) (w 0x54009869691b3 0xbf448346978022 0x1e2c48a87cc9293 0x1634358858692c7)) (q (w 0x241e18589068d63 0x7224bdc0b70f15 0xe9c1a549e793ce 0x8cc18086ee8697) (w 0x294e10581ac8ddf 0x29762da853f1045 0x1ed2531c0e30dad 0x7f41524a658a7e))) (q (q (w 0x82c0c681ac83fb 0xa06140891c94cf 0x8643db87cb0f12 0x1aea534c7b70f96) (w 0xec21f46bb85e2 0x1d9c4254a6b807e 0x2323b3c6f90e62 0x293c3e0408d8432)) (q (w 0x293e02181ae9097 0x6fc0db8a3500e5 0x7840c141bf8522 0x1d561e387548523) (w 0x1b7e28f86df0a35 0x28d60fd81ff0a39 0x29ae00a801314d5 0xf601e803f0a3d)))) (q (q (q (w 0x1b7c10086a50a39 0xf1c1e186ce8d4b 0x29be0b5851c94db 0x1ee43e6824d0f15) (w 0xf3428d424d9012 0x7d428e4a718792 0x279c15341f583f2 0x20c6418801283f3)) (q (w 0x1dc038823b03f1 0x29ce2b4877093cf 0x1b7a093c12703bd 0x1bca53ac7550666) (w 0x269c3dd45778aee 0x13f42d246f38fa6 0x29de27e8360934f 0x1b3416281d70549))) (q (q (w 0x16438242c5845a 0x1b36238839108e6 0x1f5a53cc5a70c6d 0x29dc29049e393c6) (w 0x1e4c2be818f0a3a 0x15a426484c70ee2 0x1f6062807c94ef 0x3162b48a770ba1)) (q (w 0x130a2dbc2ff0b6d 0x1622062c0c50ad2 0x130e10881af03c2 0x6ba062c0c50fd1) (w 0xa6a0bfc21102fe 0x1ae40dd42119342 0x11c423983850202 0xd4c19a40f781ee)))))))) (q (q (q (q (q (q (q (w 0x27c43a887748377 0x1f2c1438a248537 0x1d4640387890f6e 0x9f247cca0311f1) (w 0x64e1858193046a 0x25244d0ca730bd1 0x2534263c4c9098e 0x280e26389ec8993)) (q (w 0x1f2426c1911099 0xff423985d5027e 0x132450185d10ade 0x84c2ab407d898e) (w 0xcbc1eb88c50b0a 0x1f41a2847113be 0x131c06286db07fa 0x3163b885e880fb))) (q (q (w 0x31209fc0f50e75 0x158c07b84c9107e 0x1f61fe807d098e 0xb240f1812505b5) (w 0x3de18b831d026a 0x35a092c4fb0aed 0x1f43fb42db8066 0x10e41ac846280fb)) (q (w 0x176c06983b6865f 0x107439043b79286 0x216220ec0370066 0x75c0e445d58432) (w 0x155408785d083af 0x43e26484c713da 0x1b6e2cc84ff03bd 0x178c1db80d313c1)))) (q (q (q (w 0x17521dbc5fd0bf2 0x1dc627885d58506 0x1f241fc4c71265 0x1f641f810f13ea) (w 0x131c03e85630bb1 0x17660b5819a821f 0x247c2b984fb0b6d 0x16de03e84c9098e)) (q (w 0x16dc08782ff0bd1 0x131c2bc410f8992 0x29aa03ec07d021e 0x62c446410f8022) (w 0x1df42278782898f 0xccc1b0457994ae 0x1f415985e88b6f 0x1f651b883f0992))) (q (q (w 0x7562a681d50b0d 0x16ba264c1b30a5d 0x61429045e9850a 0xa61f78028907f) (w 0x14ea446c07d0fa9 0x168431d85370742 0x96402e463b82e2 0xf4c1b542598592)) (q (w 0x63c52949df86ae 0xb2450d805c9407 0xfa41f387fe944b 0x245e48b89d8946f) (w 0x135a0d2c1a500b9 0x1622268c4d100fa 0xf744ef856b074e 0x35c002834e89af))))) (q (q (q (q (w 0x197c1f389af0856 0x51426840058bce 0x1e9c302877881af 0x1f7c3e987bb0fae) (w 0x13e627c8666869f 0x204440c847b0ff5 0x27ac02e44938926 0x7d60fa88e68bcf)) (q (w 0x1ffa302ca3712b9 0x14fc407465f8e16 0x1cac413470b9022 0x254c4d6826e8e57) (w 0x21ae43587ca84df 0x18163028a370fe1 0x1fd2473c98700fa 0x1f2a4a9c80107ce))) (q (q (w 0x26c093495d945a 0xd6c387412783be 0x201c23e87fe83bf 0x8bc495435b9002) (w 0x1f3403e87c29257 0x1dba4c3c49f092e 0x19924d7c75b00fa 0x3c20f4665851e)) (q (w 0x1654143824693d7 0x10d40a286de946f 0x1ff42438826886b 0x230622c88c094a7) (w 0x19ea48bc917025d 0x13dc333467b912a 0x6f43b244f787e2 0x12cc33d476580ae)))) (q (q (q (w 0x5400980110072 0x112c347467b84fe 0xdbc1f0869b003a 0x54008803f0072) (w 0x21dc34b84410026 0xe436b86970692 0x4c00a8011007e 0x169c20f403f8882)) (q (w 0x1b5e24a87268d1f 0x163a52bc21512b5 0xa3c34b83e10522 0x4401c81ad0352) (w 0x8542598013002a 0x3162ac80c48073 0x1a84443849b0b8e 0x268434c803f0b5e))) (q (q (w 0x17020d6c0390d36 0x100c08744b38a9e 0x171c24a849f003a 0x16bc35088870cea) (w 0x268434c81ad007e 0x4400980390d36 0x4633d80c5002a 0x36a009c6671121)) (q (w 0x4426d40159146 0x150c15a85b4803b 0xfe1d3841a8073 0x1f02062c44d0b5d) (w 0x172a087c7cd0d2a 0x1c520d6c5c703e6 0xd6019803500aa 0xc2c186884d0039)))))) (q (q (q (q (q (w 0x2294191841683e7 0x5940cd430b8bbe 0x66e2b488d082cb 0xc363e982210f81) (w 0x2492191c88f0e4d 0xb400e44db889a 0x132c26683590bbf 0x19ee27d86c28ceb)) (q (w 0x20a234bc4fb13b9 0x1b41e28a1d03b6 0x1b627d856b1272 0x13a427383e108bd) (w 0x15b42b5801c83b7 0x1a660c8869689cf 0x15842c683e10fdd 0x152c1ef85848d37))) (q (q (w 0x1a6e10a869a8d87 0x19ea426c1850d2d 0x1642a58589073a 0x165450b467b8ac2) (w 0x34406281e90d42 0x1e2c3658809050a 0x1a6c34c87cd11a2 0x146c1a68697030a)) (q (w 0x1a6e3f7856109f6 0x223e3e682850f15 0x22464cf856104c5 0xffc12f817d0079) (w 0x24962d585a30802 0x24942bb87691121 0x6aa3b4c4fb0b56 0xcd40dd85190086)))) (q (q (q (w 0x15dc2d183a104c6 0x10c44c426389f6 0x14661d3834100ba 0x6ec298c5310a35) (w 0x83c0d7804306a6 0xf428c826300ba 0x30c06084fb051e 0x1da4128822f0b46)) (q (w 0xc7c09c80f6841f 0x1d4039801c84c7 0x6ec1318a7480e7 0xb2402e817f0086) (w 0x168401e85a3051e 0x85416c8231045e 0x293a03ac69f041e 0xe840dd842304a2))) (q (q (w 0x16ac147821500ea 0x8bc2d0803d0b46 0x94428c40758462 0x1d41d382d904b2) (w 0x8c401e820f0d3e 0xf614785a1045e 0xa3c47582c90bcd 0x16ac1ff89a680eb)) (q (w 0x1c4039420f807a 0x21d2039c20f00e3 0x1004211420f9142 0x69a131c5ab0182) (w 0x14660c5817d042a 0xe9c131828f00e6 0x251a01ec03d00ea 0xcbc21f4073828e))))) (q (q (q (q (w 0x102c204807084c7 0x1026179801c865f 0x14c2205c2f3053d 0x14c627d83a10eb2) (w 0x15de14c83591201 0x2862cd85a30141 0x6022f3ca710dbd 0x68448941e183c2)) (q (w 0xd2429080450346 0x6404d84e70bce 0x240421b843b028a 0x26e22085770532) (w 0x51404d86c70bcd 0x15dc220843b086e 0x62c022409b8532 0x1c42cf83490a3e))) (q (q (w 0x240404d8407080a 0x26e22082990aee 0x68e2d580c3083d 0xd2621d8435086d) (w 0xd742bbc437096e 0xd041b4475989fa 0x22460e289a88ed3 0xa020acc96702b1)) (q (w 0xb0c14f42818432 0x2fe05f80709133 0xb32266c4cd0039 0xc0401548a19056) (w 0x22be14688ae8057 0x101e203840500e1 0xe3a492c3c30a75 0x251e29b853b0742)))) (q (q (q (w 0xa9230dc5750c35 0x159c00e4967845a 0x13fc0e045678aca 0x10c47841c18036) (w 0x147c1a987ee9343 0x10a4d3c19109fa 0x148444a820f06ae 0x232c43a8143110a)) (q (w 0x16224d4c1910516 0x299c0d383650522 0x148442a801d0416 0x60c0d549dd8322) (w 0x277427280430986 0x1b1c27f852101c2 0xb340a186eb110a 0xa340c1c19112ae))) (q (q (w 0x6ae4d3896f1352 0xd861b084e511a5 0x7211dc23b00e1 0xf3426844c3897e) (w 0x12f625e84c289cb 0x1c205ec0bd00e1 0x1342117c22f0462 0x1f43dc4231828e)) (q (w 0x130e3d68977093e 0x1e32363c4bd117d 0x14fc3cf488592d6 0x1b1e48386c6917f) (w 0x20fa01dc0dd0075 0x2ac03840dd869a 0x1e4410d878c8157 0x241e4a2866691a7))))))) (q (q (q (q (q (q (w 0x25be3e083ef0f85 0x217a4bbc18b10f5 0xb0428e485f8996 0x12e42e842c190da) (w 0x13f427f8070934f 0xdbe1eb836e93bb 0x261e3e289870f81 0x277250bc4e70a41)) (q (w 0x1a9232bc5a10cae 0xb3c18a49dd828e 0x179c1398868859f 0x21a644d82f90a3e) (w 0x157a527c35d0691 0x1772033c06500ce 0x8ea2afc01d0aea 0x111419b423b8472))) (q (q (w 0x19bc0974a6b87ce 0x1e12337c3e7088a 0x1c2539c8150bfe 0x206a4dbc9bb136e) (w 0x1c7c03849bb94a6 0xa3c16746178c2e 0x39e00b80e6859f 0x3a200bc0170221)) (q (w 0x6408840e98032 0x23e04780708033 0x1c2088c23700e1 0x2a403842378802) (w 0x27e04f80708153 0x1c2086c10d00e1 0x41c03840e181c2 0x3f607e8070820f)))) (q (q (q (w 0x1c2081c10300e1 0x8d408840718182 0x4461ff82368183 0xaa11bc9030181) (w 0x10143ac402b8466 0x100608389e687ff 0x4c2202c2211371 0x109c3834131893e)) (q (w 0x15de22c85768e0f 0x1d6627e84ff13f1 0x16742cc88e30fb1 0x2782481c7bb0f22) (w 0x188431289430d16 0x105c078833902a2 0x222c142844507ce 0x10542f0851281e3))) (q (q (w 0x1b940e880f10162 0x12a4255849f0a8e 0x21043518685122e 0x4bc35488c30d42) (w 0xa14248848f1092 0x1b743a58717088a 0x2c621389ad0ef2 0xb9c13781f10b91)) (q (w 0x221c42080b1106a 0x245c35084ab0952 0x26b43a58717025e 0x1f743bc8285084e) (w 0x3c614287788163 0x81400841518f76 0x55c1e688f50636 0x295c2c7855114b2))))) (q (q (q (q (w 0xc5a0f8c21507c2 0x2192137c2fb051a 0x235c1378679026e 0x1f7a137c21505f6) (w 0xce62508499111a 0x10560c8823704f9 0xd3a24cc88712a1 0x146c28e834d030a)) (q (w 0x12a62698070869f 0x26da269c14301cd 0xf14118451d89f6 0x16742cc88e28bc3) (w 0x18963dd87910c43 0xf840fa84e70bb9 0x177233cc59903eb 0x166437385690796))) (q (q (w 0x3c607885ae8bbb 0x17c42d58559069d 0x16643ee84870fa2 0x3c4350888704ca) (w 0x1f4c22485dd0fbe 0x24221a7c6250fae 0x169c3e889c1069a 0x1a8444383af069e)) (q (w 0x1f5c224849f01e2 0x1f7c31287d30b32 0x158430c40f18bba 0x216427887db12be) (w 0x169c0a8871b0fa2 0x116c4f441518b52 0x54405887d1069f 0x9943e9867902aa)))) (q (q (q (w 0x3c42ee87df0c4a 0x3c628589fe8163 0xd642cd85990aed 0x9b4190868a82a3) (w 0x98c3ea80c70d9a 0x125419c849b0c12 0x21042e485c705ce 0x1f4435186a1110e)) (q (w 0x114c14284570b5e 0x1de43ef83490252 0x27ec0cd889709ce 0x166c36e874b0e2e) (w 0x147c0c288d10ab2 0x54448187d706b2 0x2c63ec85990162 0x4ca0a8c8890849))) (q (q (w 0x1f3a0cdc2830432 0x1bac13a40b18162 0x11541af843685cf 0x28c09e80188673) (w 0x28c09e80168147 0x1ad42f585ae8147 0x1ae2b4806a8693 0x175a285c3d70b09)) (q (w 0x84c02e451f897a 0xb2418c831702ae 0x175e29f87868aef 0x29022eec8bf0f41) (w 0xbe400e46098456 0x14fc3f5461985ee 0x19e629f87f88c4b 0x3ba345c53f1009)))))) (q (q (q (q (q (w 0x14fc40b40ef8956 0x1d9a36ec49f0d9b 0x162238bc53f0a8e 0x20bc2034767842a) (w 0x88c27c482f8b3e 0x139c39e801c89f3 0xbfe17f887c8e7b 0x143e273850f0e79)) (q (w 0x207239ec91b1105 0x11f438548658a7e 0x1314260801c90fb 0xb41b285889113) (w 0x7427381f714ce 0x8dc4ab82cd0286 0xa340fbc19110aa 0x25642d742cd8a7a))) (q (q (w 0x16c416685dc86cb 0x112430342cd8c4a 0x22360c885208c0f 0x235e25b84bb0039) (w 0x38413984fd0a45 0xf0c23842738d9e 0x42c41e49038792 0x13fc44b88309213)) (q (w 0x20c627389b5021a 0x6fe00e84d1037d 0x21541eb87671089 0x20c40df807b0c4a) (w 0x8b415e883d053e 0x14f428784e7059a 0x23a42a383b0837f 0xd44c987170772)))) (q (q (q (w 0x1264340848d035a 0x1aa44438841075e 0x181c2f685af0d42 0x1b342a286dd0892) (w 0x16c443582830e56 0xf741de84768a8b 0x8ec15081350b0a 0x1a2c20189b51062)) (q (w 0xb340df8a650a8a 0x1f429e850f09ce 0x742858624837f 0x14f427381bf05e2) (w 0xc8c14285d6837f 0x1b3443586dd0892 0x721dec5b10e56 0xb42c4854787ae))) (q (q (w 0xd642ee84e7042a 0x289c1de868b0b62 0x14f4287807d037e 0x16c443e8625059a) (w 0x6fe29e850f0d9a 0x299444485450d15 0xbcc085890908e6 0x24a4312454580ee)) (q (w 0x289c1de868b098a 0x121c33c83fd0a8a 0x16c42e1847d0e16 0x6fe26c81bf059a) (w 0x6fc395807d10f9 0x12fc17f41bf8b62 0x163c1f08624859b 0xbfe29e88bf042a))))) (q (q (q (q (w 0x6fe17f81bf0d99 0x161a17fc4bd0ba1 0x21921dec20d0ae2 0xf842c741bf837e) (w 0x132c26644bf842a 0x218c25e89ec8997 0x151625d86d2899b 0x15022c3c3510ed1)) (q (w 0x170e35a86bf1306 0x1fca2ebc4fd01c1 0x14122f6c781016e 0x55400e45058152) (w 0x174417e84bc8c4b 0x12f233cc5d305fb 0xe8c20d45718ae2 0x242345c05d09c6))) (q (q (w 0x106a048c0bb0006 0x2082366c59d0b46 0x2aa369c7a30d36 0x13fc03846dd817a) (w 0x19d4494470b89fa 0x13f403886da8e2f 0x21d2395c5a109fe 0x32c41b41f383e6)) (q (w 0x8644b640cb819e 0xc0c180801c819f 0x8ec2d24301853e 0x1864481843e8ecf) (w 0xa3419282771112 0x20c60c881a68ed3 0x20de11582891281 0x1c92422c71f00e1)))) (q (q (q (w 0x281c39d486380fa 0x21ba432c2af0436 0x1474193450d8a1a 0x12402582830e8e) (w 0x18c030805f009a 0x6fc4f9850d07fa 0x1d4c46388ab0112 0x1424044404990ca)) (q (w 0xfbc4e687568097 0x86c437804b0cce 0x1d7c46388650ea6 0x22ac024875b08fa) (w 0x12e143873a8093 0x14f404440498092 0x1d3a024c8ab0092 0x1da43a3404d897e))) (q (q (w 0x15c07c870512aa 0xa4c44488f908e6 0x241439d405f80ee 0x112426f867f0bd6) (w 0xe1402f8757093e 0x20c04282af1336 0xb843a3405f8ebe 0x6c40fd829711da)) (q (w 0x442b389710a6e 0x1d6c4d7841300be 0x1924026875f08fa 0x16742cd85990e7e) (w 0x22415781bf0a7a 0x22ac10d88650ea6 0x2b402582468023 0xabc10d80110092)))))))))) (q (q (q (q (q (w 0x14940df4011918e 0x13603280fa8093 0x1cba02fca7113b9 0x6fc2b1879b0a7a) (w 0x186455808908fa 0x6c429b84fb1019 0x19242e982dd147e 0x2240df85630a7a)) (q (w 0x18603e88ab00c2 0x11b41fa815d1215 0x216143878680c7 0x158c17e83bd0a3d) (w 0xb3428740f980c2 0x5ec2fe8063120e 0x21443784810906 0x3e440787310df2))) (q (q (w 0x4432488c70436 0x3da042c06100fa 0x10da07bc3171246 0x12e422a889f0dfe) (w 0x22ac024808881f3 0x14f40248084852f 0x28fa024c8ab0112 0x18c1fb40858396)) (q (w 0x22ac04486490436 0x237c026816080c7 0x199c07d812d147e 0x192410d84110166) (w 0x11fc45584910112 0x18443198091036a 0x27942f286010c3e 0x44324821b0db2)))) (q (q (q (w 0x464044839b0046 0xabc12588ab055e 0x2240df8525118e 0x24f4143821b1156) (w 0x1792026c8c7055e 0xe6c00886110db2 0x2ea0b0c8ab0112 0x10440498161050e)) (q (w 0x464011893d009a 0x231c10d82af0496 0x740218a66809b 0xc7407b8155097e) (w 0x6fa05dc2150c32 0x22429e85850aca 0x17f207bc3d91156 0x94008848300c6))) (q (q (w 0x22ac04481d30736 0xa5c0da4063809a 0x7b4031846d0002 0x192446382470822) (w 0x74c300863309b2 0x2241cd85090cce 0x13401288ab055e 0x2212000c21b0022)) (q (w 0x8fc13f89f10176 0x2ec15680008177 0x3dc46385b10526 0x2ee14688308003) (w 0x1a8407d88871301 0x18cc2ff8179036a 0x179430081ed0c3e 0x231c10d8287016a))))) (q (q (w 0x74c01280110c92 0x224157839b009a 0x3843b440b59156 0x178c33383f10efe) (w 0x12340bc85090bfa 0x23c05a87090f06 0xa3406081a70312 0x940bb80110436)) (w 0x8541cd804d03a6 0x27cc292866b08ca 0x4044853d037e 0x23e1fe840f1156))))
set_option maxRecDepth 65536 in
private def yy_delta0 : List (Nat × Nat) := [(0,0x1a107081f4076035),(2,0xab01780b005702a813806c02e00f0060020006),(3,0x32005a02b01500a6023),(4,0x4b0238088024004),(5,16980287669),(6,0xef07683841bc0a0),(7,14295916630),(8,0x1a103e80ec06a011),(9,0x6202c0148070032),(10,0x3f81c00be05b82a012c03b),(11,0xda051827813809b),(12,0xda061827813809b),(14,13825851550),(15,14362566807),(20,0x2ac06102d815c06e019),(21,0xeb05d82dc15e09a),(22,0xee073831815e0a9),(23,0x15609b039c1c407f03781600ae03f01c00dc064016),(24,2162697),(26,0x13605b00e006a007),(28,0x17c03e81ac06a02d),(29,0xc205b828813e097),(30,0xed073835416a0a9),(31,0x1e80ed06c03541a40cd),(33,1638537),(34,1376393),(35,12080996517),(36,0x1a107f81f4076035),(37,3825639441),(38,0x1a103e80ec06a024),(39,1677910021),(40,0xb001840bc058027013005c02c00e006400c004),(41,0xbf01fc0d403e0170078020006),(42,0x26c03801b80d404c016),(46,13691617436),(47,0x7383881be0bf),(48,0x3420ff07001f4076035),(49,0x34207d02d80ec06a006),(51,0xb701bc0d401f),(52,0x32a04e0170078020006),(53,17114652859),(54,0x7f83ac1ce0cf),(55,0xbe05c02dc1520a3),(56,0xd506102d4144095),(57,0xd7069031817e09f),(58,0xd506602d41640a9),(62,2089179),(63,0x1dc0ec07583881760a3),(66,0x13a09501f40d403e01d80d405c025),(67,11476992165),(68,0x17c03e81b0076035),(69,0x26c0bf01c00dc064016),(70,0x26805501e00dc06a019),(71,0xd0836c1aa0b703f81f4076035),(72,0x9d04a822806a02a00f00760320160070030015),(77,0x73835016a059),(78,14228349077),(79,0x6102cc144095),(80,0xd406982e016a0a4),(81,0x6d0270136097),(82,0x5b02cc13c097),(83,14967005335),(84,0x69830814409b),(85,0x3481840b2051026812c094),(87,0x26803c01c00d4032013),(88,16443195450),(90,0x34207f03e81a80b405401d80d4032012),(93,0xe705b82c01520a4),(94,0xc205a828813a095),(95,0xd5061028813a095),(96,13020618931),(98,0xbc015c070019),(101,0xae04e02100b804401900b804000c004),(102,0x5e02d41520a0),(103,0x26c0a701c00dc06a016),(107,0xe006f835819c097),(108,0x22c05600f006002e012),(109,0xfe07002d015003b),(110,0x77039c08e027),(111,0xd7061028813e097),(112,0xd706102dc144097),(114,0x5b027812e095),(115,0x6b028c13c097),(116,0x6b030c16c097),(117,0x6f835816c097),(119,0x5f82ac07f02c015c0a401f),(120,0x4d00c605502280e006a032),(124,0xff070835c1aa0d2),(126,0xc2051027c13a09b),(129,0xc205d828813a09b),(131,0xc205d828813e09b),(132,0xdb061028813e09b),(134,0xdb06102ec14409b),(135,0x5f81fc0d605b01b80b6036),(136,14295916706),(138,0x26806301c00d4064014),(139,0x2ac07f030815c0aa016),(142,0x7e833017a0bb),(143,0x30a057029808800c004),(146,0x75839c15e0a9),(147,0x7a03501700b505902a0144097),(149,0x4600b003f01c007c032008),(151,0xbc015c0aa038),(152,0x1fc0c205802b811807c016),(153,0x5f826c07f01c00dc06401f),(154,13691756731),(159,0x4600b00380100058022008),(166,0xee07582f81760a3),(167,0xfe07003580fc059),(168,0x17903f816c0ae03e),(172,0x3d01c00b805a82c814209e),(173,0x3101600aa05201c00d4064014),(175,0x6140fe06f0358078020006),(177,0x6840c40320150098048023),(178,0xb605702a014e0a5),(182,0x1e80ee073834818c0a3),(186,0x3ac1c40bb05902981480a3),(191,0xb805a82b4152088),(192,94569275629730),(193,0x39c1840b805b82d01640a9),(195,0x9300b804e022),(201,0xff05b82bc146096),(202,0x1ce0ce05d829014609e),(205,0x2fc13603f80dc06a01f),(206,0xe605702a014e0a2),(209,0xd806a834816a09d),(210,0x1980b50548298138088),(213,0xfe07382dc15207e),(214,0xbf01fc0bc02f),(218,0x13a09501a807803b01900b004401a),(220,0xeb06702ac14609e),(221,0x39c1c40d206503241880c3),(223,15704498285),(224,0xe706b032014c0a3),(227,0x5d02b01560a7),(231,0xa20150096045),(234,0x7703ac1c40ad),(235,0xea05702ac14a0a2),(236,0x1d40df05d82dc14409f),(237,0xe106f03581a80a0),(239,0x77039c19e0c3),(240,0x7682a014a0a2),(242,0xeb05d82d415a0a9),(244,0xb00570290118070016),(246,0x3001680a804c0160070020004),(248,0xfd07083241780a9),(249,0x1fe0e706482dc16a0a9),(250,0xe7071038419209e),(251,0x1d80e706482e016e0a9),(252,0x3a817c0bb05902b814409a),(254,0xbc05d82c815e09a),(256,0x6702fc14e09e),(259,0x1dc0e705f02bc1540a9),(260,0x1fa0e005d82c815e0a9),(263,0xe706702dc16a0a9),(264,0x27411a02d00fc07803b01900a8038012),(279,13020602547),(280,0xe006f835819c0bf),(283,0xe706482dc1660a9),(285,13020651699),(286,17114652735),(289,0xaa01600aa05202200d4066025),(294,0x4d81fc0d605b02d00fc03e),(300,0x1980b805a82a4138094),(303,0x1e80b505902a4148094),(305,0x39c1c00de06b83501a4096),(309,0xff05d82e016e0a6),(311,0xff07002dc16a0a9),(312,0x26c07f01d80dc04c016),(313,0x3b81ce0d706302fc16e097),(317,0xbe05b82a414c096),(320,0x26805501b80d4048019),(328,0x7682d014a0a2),(332,14363033689),(333,12215287865),(337,0xcc05f02ec15409a),(342,0x13401d80e006a01d),(345,17114603679),(348,0x2600f40740340160070020004),(351,0x3d01780b805a82c81520a3),(352,0x3b81d60e7071034c1940a3),(354,0x3d01980bb05a82b4134094),(355,0x6602f41760b5),(356,13691756725),(357,0xbc015406a019),(359,0x17c0b505802a414009d),(361,16980213949),(362,0x1a006c035c1a407f01f00e006e032),(363,0x2ac05e02c015c08a043),(364,0x7e03b41d409d),(365,0x2700d805c01e00c005c024010),(369,0x5b016006a005),(371,0x1ce0e205c02dc1640a6),(372,0x1a1031015406e013),(383,0x7f83b81c20ae),(384,0x19c0bc05d82dc1640aa),(387,0xff06702fc1760a3),(389,0x31215402c015408e02200a004800c004),(390,0xd605d02d80ac033),(391,0xfe06782fc1740b6),(393,0x6a02ec152054),(401,0xfe05e02c00ec070037),(402,0x5b82bc152096),(403,0x39809c04c01700b003c01c),(407,14698569890),(408,0xce83bc0fe05e),(411,0x33a07f02c015c0a404f),(412,0x39c1c20de06b83541a40cf),(413,0x2a811406a02500e0048020006),(414,0x14402a013008a042),(417,0x1e80d806a834819a0c3),(419,0x2a805502200f006a019),(420,25569198136),(421,0x7683501900c5),(423,0x7083541920a0),(429,0xfc07003681ac056),(432,0xd6064031c1840b0),(433,0x1bc0d70690344192096),(434,0x7f03701780b0038),(435,0x1dc0ec06c832418a0b0),(438,0x1ea0de06c035c19e0c9),(439,0xd8067832418c088),(440,0x3d01a80b805a82c8148097),(445,0x7703881bc0d2067833418c0c3),(452,0xcf065830c1580ab),(458,0xff075839c18c0a6),(463,15033704603),(466,15973589168),(470,0xbf01fc0a204f),(471,3383639),(472,0x5f82c007f03e81840b004c01700b003c01c00c004000c004),(473,3481963),(475,0x15609b01600ae052026010807003701900b004401e00e004000c004),(485,17114710175),(488,0xbe01f407602d),(493,0xff07703781760b7),(497,0xe006883381980c8),(502,17114710199),(508,0x6400b405602a014c084012),(511,0xe707083601ae0c3),(512,0x1d40c205f02ec14409f),(514,0x4d80fe05701d80e006e019),(515,14430134434),(516,0x6702fc1760ae),(517,0xbc05d82c815409f),(518,0xda06b03501a60a3),(522,0x1ce0c905f02dc152096),(526,0x15606b01600aa007),(528,0x2ac06102d81600ae016),(530,0x17e03f816c0ae03e),(532,0x4d80ae05302380e006e026),(537,0xee07582ec14609c),(538,0x1ce0e206f835c19c097),(545,0x26c07f01d80e006e026),(547,0xab03f81f80d606a01f00c2016),(564,0x7f83b81760b7),(585,0x7e03801b40d4),(588,0x19d03f815c06e01f),(590,0x5580c2057027811806e019),(596,0x3d01d60d5069030816a095),(598,0x6002f81680ac04e0170078020006),(601,0xfd07a03ac17809c),(606,0x7f83841be0ae),(607,0x7603841920a9),(609,0xd605a01840be034),(611,0xff07383881520a3),(612,0x2d412a03601ac0c404a01d00b8058022),(613,0x7f837c1ae0ae),(614,17114603707),(615,0xfe070037c1b40d6),(616,0xe006f835819c09e),(617,0x6b02fc146097),(619,0x1ce0cf0668324160088),(621,0x2ac05e02d815c06e019),(622,0x8c0160070005),(624,0xeb070837c15e0a1),(626,0xef070037c1ac09e),(627,16040911006),(631,0xe705f02dc1640a9),(635,0x1a1035815c086032),(636,0x1a1035814806e023),(642,0x3d01d40e606102c814409b),(645,0x7703b019e0c9),(647,0x76039c1c209e),(652,0xe705c02d41520a3),(659,0xf406b835419a0c9),(660,0x4a80de06301700b0056022),(661,0x16a03e81b80d604a),(664,0xed075839c1b40cb),(672,0x5f00fe07d03781ac0c203500f004000c004),(674,0x1c20d806b834816e09f),(675,0x68832415c09e),(679,0x7e83b41d609c),(680,16980484252),(682,2072820),(687,0x1d60e7071032415c09e),(691,16040943774),(696,0x7f83bc1c20df),(699,0xe106602f81700b5),(700,15034122329),(707,0x1b00d706a83401920c3),(715,0xd801880a4032),(731,0xd6067032c1900c7),(733,0x7e83d01d60bc),(737,0x6900fe07d03781ac0c203701a804000c004),(743,0x1fc0dc06202f014807c032),(746,0x6202b815406e035),(747,0x1ce0e306b82dc144097),(748,0xb605702ac1500a7),(749,0x30a042011004800c004),(750,0x7e03a815006d),(751,0x1dc0e7067031815209e),(752,0xe006f83581960bf),(753,0x31a042011004800c004),(754,0x32204c0160070020004),(755,0xe7071037c18c09e),(756,0xbc016006e019),(757,3449209),(758,0xda06a016806a015),(759,3547445),(760,0x17e03f81b80c2057),(761,0xec07583281760a3),(762,12215083159),(763,0x21204c0160070020004),(764,0x30804c0160070020004),(765,14966972592),(766,0x31804c0160070020004),(767,0xbc018406a019),(768,0x32a04c0160070020004),(769,0xce81880a4032),(770,0x6d03581a8053),(771,0x7f03701840ae038),(772,0xce05c02dc16a096),(773,0x1dc0e7071032416e09e),(774,0xd601880a4032),(775,0x33a05202700c805c01e009004000c004),(778,0x136037815809c03e01c00dc06401e00c0048020006),(779,0x3d01d60e206a82d41640a2),(780,13825990839),(781,0x1d60e7071035c19e0a6),(782,0x6102f0160070011),(784,0x7a839c16e0a9),(785,0x1ce0d706382dc14e09e),(786,0x70833815c0a1),(787,0xfe07001f80b6055),(788,3514711),(790,3252519),(791,3186987),(792,3219755),(794,0x73838815e0a9),(795,16980541627),(796,0xec075839c1760af),(797,0x1dc0eb06d03381660a3),(798,0xbe01f40d603c),(800,3449143),(801,0x13401c00d4046014),(802,0x7382ec16e0a9),(803,0xe10648318188088),(804,3416379),(806,3187007),(808,0x2700fc0740360170078020006),(810,0x1fa0e206a83481840b7),(811,0x3d01ce0e306a82f01700b5),(813,3252549),(814,3187015),(815,0xda06b02d80b4017),(816,3187019),(817,0xc2014409c04c),(818,0xd505d82d415a0a9),(819,0xd081880a4032),(820,2072757),(821,0xe005401fc076035),(822,3514709),(823,0x5e02b815408c038),(824,0x1880bc05802b814808c032),(825,3449175),(826,0x3fc1dc0e706f835c1920a9),(827,0xe005a01f40aa034),(828,17114710241),(829,0x75839c19a0b0),(830,0xbe05e02d41520a0),(832,3514721),(833,0xfa04c01f80f406c0350170078020004),(834,3416421),(835,3383659),(836,3416427),(837,0x7a03841bc0d806a834815809c),(839,0xfd06c03541a4094),(841,0x2ac05e02b814806e019),(842,0x17e03f81b80b6057),(843,15772475558),(844,0x75839c16e0a9),(845,0xfe075839c15207e),(846,0x76832018a0c2),(847,2072789),(850,0xe7071033817e09e),(851,0x7e82ec16e09a),(853,0xe706b830c16c0a8),(854,0xe706f035c1860a8),(856,0xee07003381900b0),(857,0x1ae0c205f02e016e0a9),(860,15906726044),(861,0x7a83ac1760af),(864,0x1bc0d806b832416a0b3),(865,0x7703ac1c20cd),(866,0x7603ac1ce0d0),(867,17114603703),(868,0x6602f816a0a9),(869,15034138713),(870,0x6c03541880b3),(871,0xee073831816e0a3),(873,17047576702),(875,0x17e06f81fc076037),(876,0xbe01f406a02d),(877,0x39c1c60b805a82c8150094),(878,0x69030816a0b20510274134096),(879,0xe7071033818c09e),(881,15839396009),(882,0x7d0360160078038),(883,17114652847),(885,0x39c1c40bf05c02dc1640a6),(887,0xbb05c02dc15e0a9),(889,0xd605d02d8074017),(891,0x5e02c015c0a403e01c00dc064019),(893,0x7083781aa0c9),(897,0xbf055828c07f030815c0a4042),(899,0x5581cc0b602f01600ae052),(901,0xe7071835416a095),(903,0x77039c18c0c3),(905,15034024025),(907,0x3fc1dc0e706b83541920a9),(909,0x5d02d8168033),(911,0xf407583541860b2),(913,0x6a030c138095),(915,0x17e03f8178076037),(917,0x1ce0e306a82e016a0a8),(919,15973843113),(922,0x7083781a009f),(924,0x73838818c027),(926,0x26e07f030815c076037),(928,0xdf06382fc14e09e),(930,0xbe05b82c815e0a9),(932,0x7002d00b2034),(934,14966972585),(936,0x4d81f80d605b02d00f8026),(938,0x73838819e0cb),(940,0x73838c12e095),(942,0xda06702b813c05a),(944,0xdf05e02ec16409f),(946,0x1fa0ee07583881760ad),(947,0xf407103481840bb),(950,0x3fc19c0be05b82c813c096),(952,0x6b02b815406e035),(1041,0xfc07503801a806a),(1044,0x75839c1940aa),(1045,0xe706302dc1660a9),(1046,0x1ce0e206b832416e0a9),(1047,0xe706b834c18c0a9),(1049,0x2a805802a814804a014),(1050,0x31004e0170078020006),(1051,0xd505e02dc16a0a4),(1052,0x1ce0e106f035c1a40c9),(1053,0x17e03f81b8076037),(1054,0x5f02ec16a09a),(1055,0x77039c18c027),(1056,3383607),(1057,3088695),(1058,0x3d01d60d505a82c8144095),(1059,0x5502280b004401c009004000c004),(1060,0x31204c0160070020004),(1061,0xd606a02d80a6036),(1062,15772475431),(1063,0xe705f02dc146096),(1064,0xf4075839c1a40b2),(1065,0x4d80ae03e01c00dc064019),(1066,0x73833c1920a6),(1067,0xd8068032418c0a8),(1068,0x6202b8154070032),(1069,0xe005a01800aa015),(1070,0x19d0310148076035),(1071,17114521807),(1072,0x7e83d019a0cb),(1073,17113497607),(1075,0x7d03701ac07802a),(1076,0x1ce0e206b834817e0b7),(1078,0xee07583281760a3),(1080,0x1ce0d706382b814409e),(1081,0x1fe0e7069833c17c0a6),(1082,0xe705f02dc16a0a9),(1083,0xd706a832418c096),(1084,3137917),(1085,0xe7071035c1920a6),(1087,0xe706b8354192096),(1088,0x13405a00e0064005),(1089,0x2fc07f030815c076037),(1090,12080971833),(1091,3383679),(1092,0x6f836c1ae0ae),(1093,3416405),(1094,0xee073831816e0a9),(1095,0x7f02d80fc039),(1096,0xeb05e02ec14609a),(1097,0xef075839c13c097),(1098,0x5c02a414c088),(1099,0x7383881ae0cf),(1100,0xfd05f02ec1640aa),(1101,0xe706b831c17e0b7),(1102,0x5f02f01700a9),(1104,0x1ce0c605c02dc152096),(1105,0x5f02dc16a096),(1106,0x312055029808800c004),(1107,0x17e03f81840b603e),(1108,0x7f82ec16a09a),(1109,3416445),(1110,17114652862),(1111,0x5d82dc152096),(1112,0x39c1c40b805b82c81520a6),(1113,12215189561),(1114,0x3a81780bb05a82b014409a),(1115,0xbf01fc09e03e),(1116,0x7083601ae0cf),(1117,0x1e80d806a834819a0c9),(1118,0xee073838819e0c9),(1120,0x1ce0e106f035c192096),(1121,3514649),(1122,0x7f833c1920b0),(1123,3416373),(1124,0x5f82c007f030816009e020),(1125,0xe705b82d4152096),(1126,13893198000),(1127,0x5e02c013e097),(1128,0xee07383881ae0c9),(1129,0x5d02d0150033),(1130,0x17e03f81840ae03e),(1131,0x70837c1ae0ae),(1132,0x7e83341920b0),(1133,0x1ce0e306b83541920b7),(1134,16980476108),(1135,0x27407d01f00ec06a01a),(1136,0xf405d82e016a0a4),(1137,0xe707102dc1640a9),(1138,0x13601f00dc06a016),(1139,0x6b03500fc053),(1140,0x5580bc05802b811806e019),(1141,0xd505c02d416409d),(1142,0xbe05b82c81520a6),(1143,0xe006883301900c7),(1144,0x1ce0b805b82c0152088),(1145,0xe705b82c0152088),(1146,0x6f82f016009f),(1147,0x5e02ec16e09a),(1149,0x1dc0e7071035c1860a6),(1150,96767761178685),(1151,0xd705b82c814c09f),(1152,14228717657),(1154,0xbc016006a019),(1158,0xee073835c1920a6),(1159,0x73831816e0a3),(1160,0x38819c0bb053029014609e),(1161,0xe305c02d4148094),(1162,0x5580bc05802b814806e019),(1163,0x5e02b8154070016),(1164,0x26c07f01d80e006e016),(1166,0x4d00aa03801a80c8048019),(1167,0xff075839c1bc0be),(1168,0x3881a40cd0648318186088),(1170,0x1dc0eb071033c18e0aa),(1171,0xbb05902a813e097),(1172,0xe706f035c1aa0c9),(1173,0xf4073834816a0a3),(1174,0xde06c035c1aa0c6),(1175,0xee07383881520a3),(1176,0xe607003580fe05f),(1177,17114652894),(1178,0xec075839c1a00b0),(1179,0xf407103481760b7),(1180,0x7f83ac1ce0de),(1181,15772475590),(1183,0x1fc0fc07003580f805f),(1184,0x1aa0bc05c02d41640a4),(1185,0x30a04e0170078020006),(1186,15705358435),(1187,0x3b81d60e206d03381840aa),(1188,2089135),(1189,0x7f834015e0a9),(1190,17114579119),(1191,0x30a055029808800c004),(1193,0xe006b03500c0053),(1194,0x27407f01e00ec06e01a),(1197,0x7703841920b0),(1198,0xfc070035016c036),(1200,0xfe07003681ac05f),(1201,0xab03f816c07e02f01600ae052),(1202,0xda06b01fc0c205f),(1203,0xbc05d82d415409a),(1204,0xeb05f02f01760a3),(1205,11274756149),(1207,0xda06b02d80a6036),(1208,0xec075838817e0af),(1209,0xee07383881920c3),(1210,0xbe05e02ec14e0a3),(1211,0x1ce0e206b83241520a3),(1212,0x2ac0c702f01600ae016),(1213,0xfe03f015406a015),(1214,0x3b01d60e205e02ec1640af),(1215,0xee073838816e0af),(1216,0x17e03f818407601f),(1217,0x17e03f818406e01f),(1218,0x26c06f01c00dc06402f),(1219,0xe006b02d80be036),(1220,0x7f01f80c2059),(1221,0x7502e80c603a),(1222,0x70837819a0a0),(1223,0xfc07003580f8059),(1224,0x17c0bc05d82c814209f),(1226,16980541675),(1227,0xd081ac0a4032),(1228,0xfe04e02600fc07602c00e004000c004),(1230,0x7f039c1c40e006d035c1aa0c9),(1231,0x1e80cc05a82c8152094),(1232,0x1ce0c805c02dc1600a9),(1233,0x7502d00c6034),(1234,0x19403781a809c02e),(1235,0x7f83b81c20d7),(1236,0x7382dc16a0a9),(1237,0x7002a00fa055),(1238,0xd605d00e806e017),(1239,8456454161),(1240,0x7503580c6056),(1241,0x6102a813805c02c00f004000c004),(1242,0x77039c1ae0c3),(1245,0xfe07e03801a807e),(1246,0xbc02a00c2035),(1247,0xfc06b03500f8053),(1248,0x2ac05e02c015c0aa046),(1249,0xe005f02f016009b),(1250,0xfe07003541a605f),(1251,0x2a805702a811006a019),(1252,0x1f80ba05b01fc0f803f),(1253,0xce81ac0a4032),(1254,0xf4070835c1aa094),(1255,0x6f82e8136095),(1256,0x70836019209f),(1257,0x6b0350150053),(1258,0x8c01600aa03801a806402c008),(1259,0xbc05802b8148070016),(1260,0x15602f015c0aa016),(1261,0x70836019a0a0),(1263,0x1ce0cf0668324188088),(1264,0x26c03801b80c805e016),(1265,0x5f01c00ba05a01f40d8060),(1266,0xd0814806a023),(1269,0xf406c0354128056),(1271,0x2fc0e605d02d80fe05e),(1272,12214280245),(1274,0x7e03981c0055),(1275,17114652855),(1276,0x61028812e095),(1277,0xeb07383881ae0c9),(1278,0xe006b03500fa056),(1280,0x5f826c07f01c00dc06402f),(1281,0xe705c02bc152088),(1282,0xfa06c02c00ec070035),(1283,0x5501e00d4064019),(1284,0xbe05d82d41640aa),(1285,0x1c00d605d01fc0be03a),(1286,0xd706102f816e0a9),(1287,0xfc070035017403a),(1288,17114579103),(1289,14362935385),(1290,0xfc07003581a8056),(1291,0x73831814c09e),(1292,0x1ce0be05c02dc1640af),(1293,0x17c0bc05c02b41520a0),(1294,0xe7071037c19e0a6),(1295,0x33a03801b80d404c016),(1296,0x76037c19e0b0),(1297,0x1f80e206a03481680b2),(1298,0x33017c0b805a82a414009c),(1300,0x7e03a80f8063),(1301,0x5e02ec15e0a0),(1302,0xe006a02d80fa036),(1303,0xf4071034816e0b5),(1304,0x6741cc07f02c015c0a404c01700b003c01c),(1305,0x700350190059),(1306,0x73838815e0ab),(1307,0x26805301e00d4032014),(1308,0x7003200fa055),(1309,0x70035019007d),(1310,0x6602ec16e09a),(1311,0x27407d01f00ec06a02a),(1313,0x7083781ae0c9),(1314,16980476091),(1315,0x1fc0e005d02d0150060),(1316,6510288913),(1317,0xe005d02d00c0033),(1318,0x6a028c138095),(1319,0x39c1c40d806b834819c0c3),(1320,0xe105e02d415209d),(1322,0x7e03800f8059),(1323,0x7703841920a9),(1324,0x7083781a009d),(1325,0x6602f415809b),(1326,0x5f01f80ea07003500fa03c),(1327,0xab81880a4032),(1328,0x5581ac0a803f81840aa016),(1329,0xd706702dc15c097),(1332,0x4d01f80b605a01f00aa024),(1333,0x19d03f815c0aa04f),(1334,0xe7067832c16e0a3),(1335,0xee07383881560a3),(1336,0x7383881be0cf),(1337,0xbc03981c0035),(1340,16980287675)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready0 : fits4 (runProg 6 (evenMask 217) (yy_s2437642,get4 yy_s2437642 0) yy_prog0).1 yy_delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank0 : Store4 := carry4 6 yy_s2437642 yy_delta0
set_option maxRecDepth 65536 in
private def yy_prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199c04880930169 0x180428486110c66 0x27c412382ad0bca 0x231c10d840f011e) (w 0x74c01280110c92 0x1194157839b009a 0x22ac04481bf0a4a 0xa1c05780b4811f)) (q (w 0x24646382af0efa 0x24424383470f05 0x6fc292808f0a22 0x4044804d1116) (w 0x23e23288ab055e 0xa1c057863d0169 0x124c20788c70f02 0x24645582af0b62))) (q (q (w 0x24423e872900c5 0x212000c001011e 0x26407d8065025a 0x192410d863d036a) (w 0x180431985e50c3e 0xabc1cd8011004a 0x134455808903a6 0x237c0ae846d00c7)) (q (w 0x1960268649147e 0xab4042c2870f15 0x23e0248001118e 0x116c4e884e71041) (w 0x295c3c580b70ffa 0x231c10d82470fde 0x2140248001055e 0x842042c0490002)))) (q (q (q (w 0x194031800302ba 0x1794284861f0cce 0x11f404481d30736 0x22ac157821b1036) (w 0x13401280110c92 0x21404780490002 0x4602480010f46 0x2502012c8bb00b9)) (q (w 0x12614782bd045a 0x27ea026c5670b15 0x8bc03a406389f6 0x16141ce88dc80cb) (w 0x13ec2b085490a6a 0x23e06880f4810b 0x1b32048c3410835 0x83a049c0c10682))) (q (q (w 0x215402140998ad6 0x1d8c0c8820f11e2 0x9fc39d82850e8e 0x1d0a057c73f042a) (w 0x101a025c0af0096 0x2be1b8843702fa 0x2d624b849f135d 0x64427788550c31)) (q (w 0x3de39f87630e9e 0x1cfc3a782370ec5 0x31c09f40f781ee 0x466025861c81f7) (w 0x20c04740b5816a 0x3dc3a3804b0102 0x40e081805c811f 0x12fc0f8855305a5))))) (q (q (q (q (w 0x15bc39a801c825b 0xf844a584bd14ae 0x15a44a582fe827f 0x295c39f415d87c2) (w 0x13ac25d875682c3 0x23020bbc441089a 0x3d424a8757018e 0x221c46185c7011e)) (q (w 0x5dc2d786a10d52 0x5842ac81550e76 0xf8402580810106 0x1cfc3b1815d0ede) (w 0x23c2738a56811f 0x2d2047c73f0ec6 0x125419140b58892 0x21fc21f874b0af2))) (q (q (w 0x1cc06f876f0802 0x13fc27e84e70ad2 0x24341ac859f09f6 0x1d7c05a875710f6) (w 0x1d1c0258763011e 0x72047c74f01ee 0x17ec27140f587b2 0x11041b240f787b2)) (q (w 0x160400684ed092a 0x23f42e4400d8ab2 0x1a8445588870b6a 0x55407a415d8d46) (w 0x1cfa07ac31b0b1a 0x16ba0b0c74f025a 0x5540ae873b02ee 0x1dbc2ac84e70a7a)))) (q (q (q (w 0x85409f8a57097e 0x1cfc1f081610ed6 0x5863b1874f0096 0x24a424a8a490231) (w 0x5843af80b50eae 0x10fa0bbc74f0ec6 0x1aa424a88c301f6 0x1d4c22785af0232)) (q (w 0x1d5c203835902ee 0x12c0408083016a 0x1cfc3b1818b0e9e 0x12e0b0875f011e) (w 0x12c01085f70061 0x20ec4c385c68043 0x1ac41df858c8063 0x3fc1c1805c8103))) (q (q (w 0x20e0e281bd020e 0x972047c4c30f61 0xa2c46586eb0eb2 0x2d6115819110ea) (w 0x172c0d682670c1d 0x2764069888714d6 0x1c22069c04b075e 0x25c426540fb8896)) (q (w 0x1cda08cc5d30ba2 0x10c4210849f10c6 0xce07d8033006e 0xde38882870e11) (w 0x20e207dc2850e11 0x182a0b0c359105e 0x111420e417789ce 0x12ec27341b58e42)))))) (q (q (q (q (q (w 0x1c640e5c16114ae 0x1cb435083af036a 0x295a0e9c70d0e3a 0xa1438c87150132) (w 0x74c16585af0e22 0x1c24228870d0e5a 0x19a414841d38e3a 0x2ec14681f7121e)) (q (w 0x19a438840bb842a 0x2ec38a8285006a 0x1c641ac84870e66 0x1a8442083af036a) (w 0x74c39487090e3a 0x83a01ac72d0e1a 0x1c5405dc19110aa 0x16bc38882850e32))) (q (q (w 0x1c3439680350596 0xd638e870908a2 0x20b4450890f0bad 0xd20dac359051a) (w 0x253400e41d38d3e 0x16bc229870883e3 0x139c0aa834e8423 0xd4396824794ae)) (q (w 0x844394824b8e32 0x92c38642118e1a 0x1a841d780328497 0xce12587290422) (w 0x171c2ac802d0e19 0x1c9403e88890e6e 0x844350888708fa 0x74c399824b0e52)))) (q (q (q (w 0x1c84494849506b2 0xd439687190066 0x7da01bc0370067 0x1c64396870d007a) (w 0xd401b803304fe 0xd407d8714806b 0x1d6436d40338066 0xa740e68528806b)) (q (w 0x254319866712aa 0xeec30a8069012e 0xb8448c8a010266 0x1924110883b0e4e) (w 0x7c201bc04b0066 0x168401a409590be 0x13f427f80de806b 0x14ec1e2894681f7))) (q (q (w 0x7c64f7882083a7 0x84613c84d304e9 0x92e02580330a81 0x2122133c04b0bf1) (w 0x12c2fe428b8096 0xa5e02586008523 0x1a214ec04b0bc9 0x250a034c0330096)) (q (w 0x20d2156c04b0066 0x176a157c0330096 0xcc2f142cd8066 0xcc025861485fb) (w 0xcc02583b085ff 0x7b602581ec868f 0xd3e02580331331 0xd9602580331365))))) (q (q (q (q (w 0x22921b8c033129d 0x12c19d43838066 0x12c341433b8066 0xcc025815e8737) (w 0x12c019805282bf 0x12c01984ac80a7 0x1460198050873b 0x47a15cc04b0571)) (q (w 0x12c16d411f8066 0xcc02583b685b7 0xcc02588468763 0xcc0258004876f) (w 0xc2e019830a800b 0xeee019804b0ca1 0xef6019804b0b85 0x12e019804b0195))) (q (q (w 0x99a019c03301a5 0xb3413340cb855a 0x95c12a81ae81a7 0xefe2d0897284ab) (w 0x7f20f6c11b03d9 0x113440143c5858e 0x5f402443f58f0a 0x1ea404487ce87ef)) (q (w 0x10060a280a48113 0x225c273897f0039 0x4440c581c08827 0x6ee27e81ba8383) (w 0x107627d85750a75 0x161a218c071083d 0x8d4108444b88ae 0x11b60a387408423)))) (q (q (q (w 0x24a443f856b0869 0x8b4504443591a2 0x174c2f08534895b 0x4c61a681308973) (w 0x287a1b7c35706dd 0x167c20f44bd818e 0x64445844c38b32 0x179a269c28d046e)) (q (w 0x14264948359098a 0x20610a80810a35 0x2ce05980b901a5 0xaba05cc1210145) (w 0xc240fc450d8c62 0x7ec2ec430980ee 0x147639e89188a23 0xeb61d682ad0cc5))) (q (q (w 0xdb228fc1070541 0x2dc3bd436d896e 0x280c00e45298f52 0x9ce139843e8a77) (w 0x20722a0c7550b6d 0x18642bb45878ab6 0x167e14483df07b2 0x207c2dbc47d1029)) (q (w 0x101c070843a8b87 0x11641ac890f07fe 0x1ae42b385848877 0x55c10081a48ba7) (w 0x1b2416480cd0272 0x1e220d2c3d907be 0x1c6a100c7cb0bd2 0x2e4e5800b14f2))))))) (q (q (q (q (q (q (w 0x1f1403e847d0f85 0x175c00587ca8baf 0x2e3e4807d12de 0x334397813909cd) (w 0x19209cc215062e 0x158433d8075077e 0x16ac21843bf842a 0x101c21f44318222)) (q (w 0x8e40ba45d786b2 0xcdc24780ca82eb 0x2032065c5af0d42 0x203c3e187990d32) (w 0x8e6122863d0432 0x176640584530f01 0x185a2edc0b9053d 0xa1c3c045e18b56))) (q (q (w 0x1e022f2c7af0bc7 0x2ec3e145e7850a 0x17943f2880d0bce 0x44401f40bb8f32) (w 0x96c30c817d1442 0x1d410a85ab062e 0xd0c21845e58456 0x1bc1a1c5ab0222)) (q (w 0x276c27185e50622 0xc4611580750b3e 0xc540ac81370c11 0x566144822b0c32) (w 0x1b9c159857b0039 0x55c35c42b38cf2 0x8541478316862b 0x102617884088af7)))) (q (q (q (w 0xdfc1c481031479 0x4a40cd801d0f86 0x40a2f2c1c3037a 0x20c00e837f0712) (w 0x1e62041c1c3037a 0x2802081c7e514ae 0x263446e437f8432 0x1f9425f87988713)) (q (w 0x554273880c8bd3 0xf3400e45f78206 0xc6c2748205028e 0x154c2a882d302ae) (w 0x322a9c5810b06 0x40c2f480bb0bee 0x342b88812801b 0x17dc274400d8206))) (q (q (w 0x40c2f48581001a 0x1e64446880c801b 0x203448687e48207 0x2e605c82a68ae3) (w 0x10c22c1c2330602 0x24608885ab0122 0xf6a2f4c9271125 0x1ac3ea45f78ad2)) (q (w 0x5060a083088bf3 0x51c0b58a1d0371 0x21fc3f241b983a6 0x62c2884309828a) (w 0xf2450e81d30d9e 0x6c18484d5079a 0x62e00684cf0a06 0x2104184ca0100a5))))) (q (q (q (q (w 0x16bc25186a1110e 0x2ec006880b0646 0x1f921e4c22105c2 0x144600686cb1252) (w 0x1a8c00882890f5d 0x275a2fec27f0b5e 0x19541f2800f138a 0x7142f44601801a)) (q (w 0x20442fe87d5029a 0x31c13a827f0c02 0x6c11a884f032e 0x17a60c585110a06) (w 0xf243ea85610299 0x18ec2d2414d8a4a 0x1ffc00781850c36 0x221c42088830886))) (q (q (w 0x17f6006880b0a06 0x14442f4814d0f85 0x1baa0a6c8130316 0x179c3e18235032e) (w 0x1564367418b84fe 0x271421585cd069a 0x6c32a83e5001e 0x10ae46a800e846b)) (q (w 0x1d9c3ea85610bf9 0xebc11a87c30856 0x62c2d786a1110e 0x202c40985030036) (w 0x169c0a682dd001a 0x17e02f85108317 0x62e0a685030316 0xabc3e182191309)))) (q (q (q (w 0x122c3ea828b05de 0x1ebc00086d9091a 0x3440586ed0b56 0x226c36740018176) (w 0x1d9c3ea83c90f86 0x258425189c50002 0x17242e588b70ab2 0x1a8c35088871082)) (q (w 0x2ec02f85af0692 0x53416e818b1022 0x6c006880b1026 0x18ea000c5030a4a) (w 0x21440b68171124a 0xe5202fc5730a06 0xc1c43681850786 0x18442087d504d2))) (q (q (w 0x16bc10c86a30d42 0x16ac40887af0176 0x1f0c2b9800d0b4e 0x428882dd13ee) (w 0x15cc281851a80c3 0x29bc4a3414d8002 0x15cc281801b0786 0x17c0a682c10002)) (q (w 0x42b9850300c2 0x15cc281801b0372 0x29bc0e9405f8002 0x42b9805f123e) (w 0x5a000c5030036 0x440640178242 0xb7413d87988003 0xa24115827480bf)))))) (q (q (q (q (q (w 0xb442d485ba80c3 0x5b62d48636829b 0x10d20b8c00d0bb1 0x124c15485ab0cae) (w 0x1a8c455828f0c7a 0x3405d81710b5e 0x1f9440686691022 0x284404a418b8f32)) (q (w 0x2544a484ca812b 0x150c15886e4812b 0xa3c01e81388373 0x124c3cc82a903a7) (w 0x16bc35188ab0c7a 0x3436588110176 0x1e6211ac18b101a 0x20342d482d1016a))) (q (q (w 0x210404588ac84d3 0x16bc28e86a11026 0x8843c0865f050a 0x5b43ea82690f86) (w 0x1b2c3ff880b046a 0x22e406800d0316 0x5b6045814d101d 0x22c40786990f31)) (q (w 0x430b418b901a 0x13ec00684930b56 0x5c41e487d5045a 0x62c3e1816d1026) (w 0x1d720b6c08b101e 0x5b4373806d0796 0x22e045880f0ac2 0x98412e828f0301)))) (q (q (q (w 0x20320b6c2bd045a 0xd7c28d408b8116 0x5c627d84090aea 0xa7c08381c30eb9) (w 0x41e4b4823b0542 0x1a84420873900a9 0x10fc22080c70b5e 0x101c14184fb086e)) (q (w 0xd74083418b92d2 0x1ebc0b8818b06be 0x5c6161880d0116 0x62e3e186450f31) (w 0x202c4b2849502e2 0x23ea11ac80d001a 0x9ec06080e31126 0x64430d861909de))) (q (q (w 0x14443f9426989f6 0x9d6006880b089e 0x128c3ea82e10611 0x34405881302e2) (w 0x16bc3508841110e 0x2034292849504ea 0xb0604587af0432 0x1f0c3ea82690cd5)) (q (w 0x24e440982c1046a 0x203404587af001a 0x24e44b04235892a 0x1254406800d046a) (w 0x1e640da87e4846b 0x17b43214269901a 0x280433382af0706 0x13c413487c30432))))) (q (q (q (q (w 0x221c35188c70dda 0x1ebc2d786a11082 0x203c160c7f30116 0x204c25084a3046a) (w 0x3449989611016 0x1a7c406849504ea 0x1a7c16042358176 0x203c2e3819b0ab6)) (q (w 0x1f0c19187d502e2 0x1a84443884104d2 0x22c3d780bb0b5e 0x24cc4098275046a) (w 0x18140194171901a 0x8d4376869f0fe6 0xa0c2d786a10932 0x5c43ff808b0f5e))) (q (q (w 0x2034499881304ea 0x8dc3f242698f86 0x202c46a82dd09de 0x20aa11bc80d001a) (w 0x17c27780c712f2 0x19cc406819105ba 0x4c202fc2370d7e 0x13bc13d882b018e)) (q (w 0x21543f241318322 0x64402f81310c32 0x5c43ff82690f32 0x202c13a89331026) (w 0x17e11a880d001a 0x1a84420865f11c9 0x202c22482830b5e 0x27dc04587af0f86)))) (q (q (q (w 0x3402f8427099e 0x109c267823d101a 0x4c602f880d001a 0x1f920b8c6e70995) (w 0xc8c3e1423780c6 0xb0c14684530faa 0x85447a831d0f02 0x51c09d85e30f32)) (q (w 0x22c3d7800d1016 0x1ffc0b88813046a 0x8d6406805f0262 0x8d426a874d0f31) (w 0x4c43ff8171001a 0x17e202fc80d00be 0x133c2d786a30022 0x203404587af0d96))) (q (q (w 0x3402f88110176 0x1e640c785708263 0x203409884cb0afa 0x21dc25e86a082e3) (w 0x121c3c087f30bfe 0x40c0c287e50f86 0x13541af83cd0ae2 0x1ebc405813102e2)) (q (w 0x204405d880d0116 0x203a081c00d00be 0x133c2e38063077a 0x221c3ea806b1026) (w 0x1a8c35085eb0022 0x10543e187810bfe 0x202c37687990fca 0x2044406808b0f5e)))))))) (q (q (q (q (q (q (q (w 0x51c24a800d00be 0x171a081c103028a 0x1a8445588870496 0xbd448f41318d46) (w 0x34245880a828f 0x25820b8c05f1022 0x1a8444381ad046e 0x443ea81471026)) (q (w 0x40c13a85af0d46 0x204400680bb101a 0x8d604587af00be 0x5e4063818700a9) (w 0x1d740a582390292 0xeac46482dd05d6 0x194c11a82af00a6 0xa4414b828b0c5a))) (q (q (w 0x1aa434088c70dda 0x5c4455848d0a4a 0x20c31c85b31016 0x124c00085370bca) (w 0x14d435088871082 0x204c27d85610a7a 0x1a8c00887d5028e 0x203408182750b5e)) (q (w 0x17c408800d0176 0x22ac36c808b0f5e 0x40c13a85af0d46 0x1ebc40880bb101a) (w 0x148a02ac05f0116 0x52419980c7019e 0xb743ae81070296 0xabc02983ab1192)))) (q (q (q (w 0x23dc3e182191402 0x14d429b80830bca 0x1a8442088870c72 0x13ec29286a90d02) (w 0xaa424980010ac2 0x1542da82b50516 0x1f540a3848d1026 0x22ac04587af0022)) (q (w 0x40c13a85af0d46 0x17c40880bb101a 0x1bb40b8800d1016 0x128c03385c68003) (w 0x2034298800080cf 0x5244da80e88107 0x41c00e814b01fe 0xeac46482dd04ca))) (q (q (w 0x8d415780530736 0x19c04188290386 0xa2c34880010d72 0x16d415482b5052e) (w 0x12342b0817100aa 0x1bb429281471026 0x1a8444388ab1016 0x443ea86a90d02)) (q (w 0x40c13a85af0d46 0x204400680bb101a 0x604587af00be 0x15609884a1055d) (w 0x221c02a89830315 0xa2c00887d50d42 0x1bb4407848b0072 0x22c3d78001091a))))) (q (q (q (q (w 0x9d42d786a31156 0x204405d880d0206 0x6006880b00be 0x221c000837f0315) (w 0x443ea86a11082 0x40c13a85af0d46 0x22c3d780bb101a 0x204a000c05f1022)) (q (w 0x203408180011266 0x3610f82fc8003 0x131a01cc3990679 0xc17f405f89fe) (w 0xe45b8221006e 0x16ba01bc50300fd 0xdd4069407f9312 0x140c0ba408386ee))) (q (q (w 0x5ac05c89748117 0xfbc52f842c8173 0x33e28681b28177 0x2074c16703ad) (w 0x944422410388fa 0xd442008876820f 0x2098c22f0d82 0x8ec28f414780fa)) (q (w 0xa7c00b82a68297 0x10842b48814802f 0xd6c063807d0002 0x9fc2d786a1075e) (w 0x1f418280b904d6 0x249c00b41718466 0x72402b80a2802f 0xd9c1f140a383f2)))) (q (q (q (w 0x5042fb41758746 0x1f402b81418032 0x15e182884f0466 0x72414f81210281) (w 0x213c0fc80a900ae 0x1e74119830500fa 0x5bc035819c80af 0xc1413e80570b4a)) (q (w 0x176a02bc8af0466 0x1e1a051c1f90146 0x6fc372844d10ce 0x1f405c88ec8153) (w 0xf6a0a0c3050466 0x4f4488856f014e 0x5c0b985a502ce 0xc1402b80a30172))) (q (q (w 0x1e7209ec23300fa 0x2a43d0416790e6 0x74071840d001e 0x29c1ed855902ce) (w 0x5cc2d281410362 0xa84154827f002e 0x28c05c826b027a 0x8cc03e830500ae)) (q (w 0x1db40ff8582801f 0xc14119807d08d2 0xfb200bc07700f6 0x1ec182858303fe) (w 0x6202bc00f00fa 0xa7c15385050242 0x9f40c981fb0332 0x1f4007807700ae)))))) (q (q (q (q (q (w 0x672007c3050466 0x8cc182827d115e 0x6243ce4057802e 0x8cc182827d00ae) (w 0x764538801c80af 0x213c0cc856907b6 0xc14119827d00ae 0x39a007c00f0b32)) (q (w 0x28c1ed81450996 0x1f4182800f002e 0x1b2c0b840578466 0x15c2b7801d01c6) (w 0x8cc03e80170146 0x3e00784cd060a 0xec200bc5630cf1 0x134202bc4f309ea))) (q (q (w 0x158c499806d0796 0x40a036c095002e 0x1b440f807d80fa 0x1b600b806d102a) (w 0x16642e881190971 0x26542a480170ac6 0x2f4511401780da 0x146a036c09f017e)) (q (w 0x11f43d8409f8a82 0xbdc00a40a38f6e 0xa143c24015864a 0x2a62d780a78f8e) (w 0x2e62d78a730e91 0x205ec4790001 0x5c34d40bf88ea 0x40e27f897681cf)))) (q (q (q (w 0x96208cc45906d9 0x15ac45e4121851e 0x5062cc8656827b 0x18220a2c56b0a15) (w 0xfec19c41678512 0x5c6119830082df 0x1d120c5c3fb0381 0x16c162419385ee)) (q (w 0x9e01383b68333 0x9ba0cec28f1449 0x13ec2af41c18d8e 0x12e027804a83af) (w 0x92011c0230165 0x3040c1402588b6 0x2ce284899c809f 0x12a2060c28f0621))) (q (q (w 0x16c452e41838b56 0x4e6147813883b3 0x15a0fcc28306fd 0xff400040578b26) (w 0x7fe201800083f7 0x211ac32f0001 0xe340004237870a 0x8f61be80008473)) (q (w 0x2125c4c10001 0x12bc00042598716 0x9ae258800084d3 0x2137c4b50001) (w 0xe040004275898a 0xa5e23780008507 0x2085c10b0001 0x4040004105820a))))) (q (q (q (q (w 0xa7e1c380008203 0x2086c10d0001 0x11cc00041098212 0xb062388000854f) (w 0xe3a000c4770001 0x119400c42c588ca 0xb4623284d48033 0x4c20b7c4b702dd)) (q (w 0x164c078413188ae 0x15e2c8805681e3 0x741aa8119015d 0x285a057c45911ae) (w 0x65c1734119831e 0x4fc3d4418f89fe 0x11ec3d542e78f1a 0xb9c3d881470d3e))) (q (q (w 0xb9e0a382e70146 0x1fea17bc7490b5d 0x217ec8070cde 0x7217fc2c1139e) (w 0x102a180c2750496 0x3a203bc07701d2 0x33a074c96703fa 0xc0415340cf83d6)) (q (w 0x1ab413a8412860b 0x168c15343078d56 0xc46085826f0542 0xc961ec826b09d1) (w 0x55415381ff03b5 0x162a197c10b04de 0x139a101c20d0406 0xf842c2433382aa)))) (q (q (q (w 0x286453182768673 0xd2620482a084ef 0x3e3e5800f0fb9 0xb021adc1050001) (w 0x1721b3c25904d6 0xb021b6c535046e 0x4d40a54375892a 0x8e411b8409003a)) (q (w 0x13ec01b853504b2 0xa7432540378c72 0x52e24484850576 0x24d215dc4ff125d) (w 0xdde49d867b11de 0xdf611c85010a69 0x4141be84330219 0xdfe11b853886fb))) (q (q (w 0x16ac11782bf00e1 0x14b42ad8378857f 0x16416243798a5e 0x6e00d843310da) (w 0x296a162c2590581 0x78c16082a710c2 0x16ba0f1c5b90b7a 0xb442b43818d96)) (q (w 0xd6422c856d07c2 0xe160cb82108707 0x8421c3c28300e1 0xfec08882118312) (w 0x1c7c0c182608717 0x229c21288008307 0x125c24d8808871b 0x171c24d8800871f))))))) (q (q (q (q (q (q (w 0x73c29743958d2a 0xe8e536841c839f 0xec63bc80290fa5 0x6a207cc3fb01f1) (w 0x42c2b3418d831a 0x8dc00081a986fa 0x15242e0811d06fb 0xee403489a4876f)) (q (w 0xef608282a080d3 0x1c3a006c21d0019 0x1a74276832d0b02 0x169c347841b0246) (w 0x41444841238aa2 0xdb62a7836c865b 0x35625580d5122d 0xca1e1c26f0039))) (q (q (w 0x7fc41c43c987ce 0x5460a8812e8797 0xf660ff8269086d 0xa9a05fc391017d) (w 0xd821c8c10b04de 0x90c289436189fa 0x90e342888b0cce 0x98a171c2e30da9)) (q (w 0x1a844208919018e 0xeb407684de87b7 0x8a411382db0616 0x199c24282af0776) (w 0xf9c07781171382 0x6b41d7888b089e 0x2dc4194117910e 0x89e463888b123a)))) (q (q (q (w 0x7402e825906b5 0xa9411a8303037a 0x8cc08e88910542 0x17cc11a402b8056) (w 0x6a4015823706fa 0x1d84268402b8a92 0x8e0118114823b 0xca08ac7590985)) (q (w 0x6f63d587ad094a 0x16fc15080ff0a9d 0x1eb2114c2c305e6 0x8ea152c7ab07ce) (w 0x4c403a42db92e6 0x26b401787d28263 0x1a841d788410646 0xcb411a402f8b5e))) (q (q (w 0xbce16183b70966 0x8a41ad82590039 0x16742cd854f0412 0x96408e422985e6) (w 0xb0c082835b054e 0x476179859d0b36 0xc0e191849507b5 0x72185c47b0fa1)) (q (w 0xb14196c2a70216 0x4743b2836c858b 0xb14180876109ca 0x16642cd859d12fa) (w 0x200208ec22905e6 0x8a63e2878309b6 0xf9c44389830065 0x7fc18082c48067))))) (q (q (q (q (w 0x476161811c85e7 0x125424d81ff086d 0x281c155836486db 0xa1c3d542ab8436) (w 0xbbc44c43658efa 0xede30c8276875b 0x7221ddc28713a9 0x1bc44c839f1436)) (q (w 0xbbc35382330dde 0xa8a037c28d0586 0x152439743db820a 0xa344d043e38ac2) (w 0xff627887ea87db 0x14a43de821902b5 0xa6c1f483fd0f52 0xe2408085508803))) (q (q (w 0xc6a080c155054e 0x4021c4c2c30812 0x235c00e89010802 0x16642cd8635112e) (w 0x85409683ed07c6 0x100648084008807 0x100413481ff03c5 0x4b41f683e30806)) (q (w 0x78e09687e1042a 0x48c37183df11b9 0x4b40f1845507f6 0x98c2fa82a68247) (w 0x78e0ff86350602 0x78e0f185990aa9 0xfa410c852902b5 0x100423d87c48803)))) (q (q (q (w 0x78c1fe87a90536 0x28cc10a83ed07c6 0x3ca0f1c7e10246 0x5ec19d80210192) (w 0x121424484170502 0x165c33688c30bde 0x32605b82190c1a 0x3ce46788f504c5)) (q (w 0x139c2c6802d0a8d 0x236420382d301e6 0x8540f1810306b2 0xc72016c69f0246) (w 0x1fa2079c15505f2 0x78e0168123825a 0xd8a140c02d0fd1 0x166c2b388cf11ea))) (q (q (w 0x15242dd872f0dc6 0xc7610a88d905a6 0x20543e380c90f09 0x251414d87b30193) (w 0xa1c0ad433b87d2 0x1ec4525878310b6 0xfa419d806f08f6 0x1fdc016894503c6)) (q (w 0xc740f18579005a 0x236446e406f8502 0x1214133433b842a 0x92432181d106e2) (w 0x86405b88c7011a 0x4141048304811b 0xe7c153430583fe 0xa340c9831f0602)))))) (q (q (q (q (q (w 0x2343c2436383fe 0x1a8c33387b30f8e 0x251440a82e30172 0x1c6c14d85510226) (w 0x167418283630fee 0xb4c2bc806f0b7a 0xcec2a8821511b2 0xb40f18281063a)) (q (w 0x2ea016c6690d3e 0xb8437b406f894a 0x17ec46680bc811b 0x227418f8619073e) (w 0xa3410a88d905a6 0x238c3f485550b36 0x2ee2aa85990b3a 0x1fda089c6210aa9))) (q (q (w 0x1a7c05d881508f6 0x44c09180bb8226 0x78e24f83228227 0xa0636589531096) (w 0xc8c3ec847b0239 0x1fdc22288151262 0xb41f188030d3e 0xf8c14d87c70246)) (q (w 0xa08ec113029a 0x210441d8a010556 0x1a8425184a1110e 0x1fc41c083230d46) (w 0xa9414082e10dd2 0xa6c36589531096 0x1f240f188168007 0x1c6c14d801309e2)))) (q (q (q (w 0x48c4d880128247 0x1b2c38d80b10006 0x17543d940038536 0x146a009c9450f8e) (w 0x4bc1a686a10662 0x56a091c49f0cde 0xa6c01686cb10b6 0x1f1433487b10432)) (q (w 0x48c40b84f10226 0x4c1f385990536 0xb42aa80030626 0x44c08e86690d3e) (w 0x10244c8801c8027 0x202091c2c30712 0x200c091856b027a 0x167400182090026))) (q (q (w 0xb42aa869f0b32 0x44c334811d042a 0x1f2419187da8007 0x18fc22187bc8027) (w 0x40613781008103 0x1fa431a80f7003a 0x1a7c2cc859b08be 0x4b410a802d0aaa)) (q (w 0x297c383414d8006 0x20437941e3928a 0xfbc509806f0cce 0x1e1a037c71b0536) (w 0x262c27887c9011a 0xc6a040c71b0536 0x1b8c16e83df05a6 0x15642a981550b9e))))) (q (q (q (q (w 0xd340c28521142e 0x78c040867100de 0x44c50982150e36 0x474001812d005a) (w 0x1f8c0a684a507de 0xc0968669005a 0x18d407b812280df 0x18dc2ce8599042a)) (q (w 0x1bc53c845f0fd2 0xe0168003025a 0x56a037c1470da5 0x13c43e6821912f6) (w 0x1ff4473806f104a 0x53c34f829b0f72 0xc01681470cd2 0x189c3fe406f8176))) (q (q (w 0x258a040c69f002e 0x864278860d0c52 0x1f3441287b9071e 0x1bc04083ef1036) (w 0xb436580bb0006 0x251406487f6811b 0x24cc47a801c8193 0x231416980c90dce)) (q (w 0xa6c1f7821511b2 0xb9c34f802d0d96 0x2ec0378081011a 0x1d34118406f8006) (w 0x1bc3f48933115a 0x1fc2037c02d011a 0x20040a3869f08f6 0xb4334806f1012)))) (q (q (q (w 0xacc3f4402d8006 0xb409680030fde 0x9d408482a68007 0xd6436f8307121e) (w 0x36c058402d827a 0xc015855500df 0x36c185402b802e 0x29140018a470006)) (q (w 0x1a7c00b85490056 0xc06d87908057 0xbec456879c8103 0x722040c0030102) (w 0x28ac18d816b0426 0xeb400f839f04fa 0xb0c17786a70466 0x1e72046c02b0102))) (q (q (w 0x25d447f8911112e 0xc6c10981c902e6 0xeb41cf80471456 0xb0c17786a70466) (w 0xc046802b0102 0xc3cd402b8cd2 0x206001879c808f 0x11c001847b0f29)) (q (w 0x2362a48a44808f 0x291415081050aa1 0x2ee16185550b3a 0x20405d88970811) (w 0x15542cc80db0162 0x2060018047028e 0x1e3c3c687710f2d 0xac04080030f3e))))))))) (q (q (q (q (q (q (q (q (w 0x1ba015c0030f2a 0x51c2aa802b011a 0x19a434f8003008e 0x154407f801c8057) (w 0x1e4c5228a35027a 0x1a9c1d685990f3a 0x56c10b88d30c6e 0x13c41f48451016e)) (q (w 0x1e3c3c687950ee6 0x11e00188850f3e 0x56a037c1550631 0x1dcc040c451016e) (w 0x1e54278821907d2 0x99414d879f0f1a 0x402023c003008e 0x1e4a046c5550b36))) (q (q (w 0x1664046879d03ea 0xac00180470aaa 0xc042879c8057 0xe334869f0056) (w 0x295c0798515142d 0x8540c884d3051a 0x11e00185dc8057 0x124410e821f004d)) (q (w 0x1dcc046c081010b 0x1b9435182b50486 0x13c43d089d30b5e 0xac02380030532) (w 0x1e5401588850f3e 0x23ca023c02b0f1a 0x10c3c980bb842a 0xc3d04047808e)))) (q (q (q (w 0x32423f87948193 0xec0aa814904de 0x65c0eb86b901fa 0x25fc2c2861906a6) (w 0xf8409e851b0d2e 0x1e4c34c856109f6 0x76a023c0470d32 0x2429740fd84de)) (q (w 0x88c34482b9039a 0x7a43518221044a 0x124437285af10b2 0x1e940df80d1091e) (w 0x1eac3ba87ad054a 0x1edc36a89a30f6a 0x3fe001829b0532 0x1e244df82190101))) (q (q (w 0x40600187cb1452 0xdc420b80f10119 0x231c44580b70c86 0x1dda046c5af0d46) (w 0x2343c3877f0ee2 0xad415b848f04ce 0x6fc14d86e505c6 0x3c614d82990202)) (q (w 0x1e5450283130fa1 0x4063fc87fb0a7e 0xa6c14c80ff01e2 0xc540ed40f18006) (w 0x10143d38561006e 0x1a840de84951082 0x3442d780d5122e 0x1dd43d682a50f4a))))) (q (q (q (q (w 0xa6436a87b90f56 0x35602380f10536 0xc3d08a570fd9 0x296419283c281ff) (w 0x754106805d02ae 0x13ec1f0895b0d86 0x66c02b41138ac2 0x1ef43f1848f0baa)) (q (w 0x221c171847f0226 0x124435083af1082 0x16bc35188ab0db2 0x158407f82990536) (w 0x15e06a804701e2 0x3c402b80e70f45 0xc4c3ca4057808e 0x16bc35180110fa2))) (q (q (w 0x35402b87fb01e3 0xc023829b0532 0x11c21d87a8808f 0x35600187ec80af) (w 0x123c26e808d04cd 0x1aa415a82b71186 0x6fc14389050dca 0x3fe21d80d50ef6)) (q (w 0x10ec07f86990f25 0x10ec48080570fc2 0x9a41e54057808e 0x1edc23f87a901ff) (w 0x47602387ab0006 0xfa413488390fd9 0x1e2410c808107ca 0x48e00187cb1452)))) (q (q (q (w 0x99c41c808d0ef5 0x11fc247826903fe 0xb8c37282b5056e 0x23614d8123037e) (w 0x24041ac847f07b1 0x11c091808d0882 0x23608e80570536 0x48e00180630fd9)) (q (w 0x2041b8848f04cd 0x169410b891d0a0e 0x1b64248864303fe 0x1a8c45588c708fe) (w 0x2dc14d82e30b5e 0x16b4091877b09f6 0x18c480811d00ae 0x2060018047011a))) (q (q (w 0x2402046c0030201 0x4063ca808d0396 0x20408080630fc1 0x11c02b829b023a) (w 0x190c1f580d2808f 0x231c1748667091e 0x86c0ad40578432 0x1e243ee8287016e)) (q (w 0xfa423f80031452 0x133400b82e70103 0x269c14c40d3828e 0xd9404641018ad2) (w 0x40400b82e701a6 0x7fc21c4047808e 0x3bc065408d84d2 0x16bc35083af110e)))))) (q (q (q (q (q (w 0x159c0a9815c8197 0x295c29e86b90ab2 0x1eca069c4bf042a 0xc40f4101808e) (w 0x271c36c8084823b 0x1a8c44588ab044e 0x200c14380c507ce 0x21614c811d0f0a)) (q (w 0x290c27684e111ad 0x632091c45907c2 0xeec0b4820b0082 0xd5406380e1003a) (w 0x2342a2893706a2 0x11fc3ec81ff07b2 0x1a8c35480111186 0x1e743c284510596))) (q (q (w 0x15a020c459023a 0xad415b80d3128a 0x8641658a070d46 0x208437a87c7016e) (w 0xa6c08e879d0f0a 0x11c2d680850082 0x11c3f480030202 0x41435c81a88083)) (q (w 0x2de2288784810b 0x11c020813f0f39 0x11c3fb80470fd2 0xc33b87b68083) (w 0xc4d587a0808f 0x1f7432287ca8203 0x121c42d412d8006 0x1b642488027082e)))) (q (q (q (w 0x87410f8101025a 0x11c2ca821b0432 0x16bc35188ab1116 0x123c01140278082) (w 0x104080402389e6 0xca402580048203 0x199c0198a6b01de 0x111c17e81ad13ca)) (q (w 0x1a8c49f89bf100e 0x16bc35083af110e 0x160018819104e 0x281c0bd83030295) (w 0x20bc3c487cb14d2 0x20640028359036a 0x231c4408047104e 0x40402085af0d46))) (q (q (w 0xda002c003004e 0x216450a40338ac2 0x13d4011404b8006 0x28b420880568047) (w 0x8c333804b036a 0x40400284910db2 0x22ac46380271102 0x10402385af0d46)) (q (w 0x5c0358080800b 0x1040238005028e 0x27d2002c0410af2 0x10400280238006) (w 0x1fec07887aa800b 0x1042bc80050006 0x134c27e804e800b 0xa1c13f8785004f))))) (q (q (q (q (w 0x104023829b12d6 0x9c3fb4047800a 0xa6c02387ab12d6 0x201a002c00504fe) (w 0x260c37e893f0792 0xc40c8827110e 0xc00287ec808f 0x10602080051472)) (q (w 0x1ac42c683c10ba1 0x2ea025c569042a 0x143f0404f8086 0xa3401340058082) (w 0x256c106801c804f 0x274402284e706de 0x9c027404188b6 0xc2202bc78d004f))) (q (q (w 0x1e9c38d82e10266 0x6fc29f8561006e 0x221c3d287b70a7a 0x1cba040c0031082) (w 0x14f40df80bb8ac2 0xc12380a281e3 0x21fc06f84e68147 0x40652b810307fe)) (q (w 0x1e3400280a30f51 0x40e29982a28147 0x20425f86a105ed 0xae2040c7a90a7a) (w 0x52641d852d039a 0x7440e681cf0a25 0x5240af865904ce 0x1420787b51346)))) (q (q (q (w 0x6b403441498daa 0x1eb404788e90c0e 0x260c0a4852500c6 0x1a143448887075e) (w 0x16bc37286a30d42 0x1ec43a4848b091a 0x1dd43db8005048e 0x1e9404080030f52)) (q (w 0x1e3402b87b90146 0x10423e879a80af 0x1400187a10f26 0x1ad42f589bc80d3) (w 0x21fc22b81148103 0xa4403808f886a 0x9c3e580050f12 0x402014c0031032))) (q (q (w 0x1a5440340a388b6 0xc52b80a30ab2 0x221c1d787ed0052 0xc03480050d42) (w 0x113405188068053 0x16bc3f6878914aa 0xc03480050052 0x40622687888053)) (q (w 0x55c39786b90fd5 0x171c18d855902be 0xabc1d584a70812 0xa2c13381f90336) (w 0x91c37080890f7a 0x3c42da84810552 0x120c0028027042a 0x1a8442088870293))))))) (q (q (q (q (q (q (w 0x52e35188ab0db2 0x53629e8377037d 0xe342e2847d0451 0x1a841d78887072a) (w 0x11f43f34153804e 0x52c0028153011e 0x52e014805700d2 0x21c446b80df0871)) (q (w 0x158449d81250576 0x91c509412587fe 0x221c36c814882a7 0x4d407a41499082) (w 0x15640d883a5040e 0x13c410a852b0a5e 0xb843e7846b01eb 0x52445582d505ba))) (q (q (w 0x86407886870c06 0x1fac27880270f7a 0x1405183fb024a 0x81c0db85568293) (w 0x139c287801d074a 0xaa4204831b02aa 0x52435785b50112 0xfec051816f024a)) (q (w 0x1410a80f102a6 0x28e2d780030882 0x2ce059811510fd 0x28c36584410e26) (w 0xa40348057000a 0x1fba014c14b0b5e 0x206a051c005048e 0x28c001882708fa)))) (q (q (q (w 0x2ca014c0690052 0x1043c9406988ae 0xdc3c840a3800a 0xde29e81bf0ac2) (w 0x127c32d82d70071 0x46c1cc81ed0522 0x90408f86668073 0x1c0a059c1790a0e)) (q (w 0x2cc289859109e6 0xe424582670cba 0x1a1436887970f36 0x1b6435083af110e) (w 0x1a8c45585b50236 0x32401b86cb0b5e 0xa402b8005081e 0xf6a01bc0a301b6))) (q (q (w 0x152c35c82f10386 0x1e4a01cc03305e6 0xde01b8005011e 0x28e29e8033037d) (w 0xc00282470fd9 0x55c35c850e81b7 0x3d418d83110fd6 0xe5c3bd885305ba)) (q (w 0x16d404482a903da 0x22ac34488410db2 0x85426c86a30d42 0x16ba07ac2190dc2) (w 0x1f8c3de80f51426 0x2fa07ac247081e 0x23427185f507be 0x5bc22a812507fe))))) (q (q (q (q (w 0x9c07880f504d2 0x23606d800503f6 0x14bc2ad8179019d 0x2fe278852b0a26) (w 0x1e243a880dd11d1 0x156400188070f96 0x221c42083af0b8e 0x1b2c49f85af0d42)) (q (w 0xc02067c003004e 0xd6443f80fb0232 0x1fb406dc4351252 0xdc0468005019e) (w 0x33e00180570052 0x1eec2f8802f11a9 0x1f5c3e98a0b0e36 0x9c0df80a309f6))) (q (q (w 0x1b2c2d786a1110e 0x9b44268816805f 0x1e0c42980d1017e 0xe6401387c50432) (w 0x20040f6819b072e 0xb8c002840f0f8a 0x221c3448685004e 0x16d436c86a11082)) (q (w 0x1a8c4558011005e 0x2fe04686cb0b5e 0x172c0d6812b0735 0xef206ec9870eee) (w 0x13ec01986b905b6 0xee424e87d3100a 0x22dc2e382dd0ab2 0xd1c15680550942)))) (q (q (q (w 0x8406e898303f2 0x1a841d78841110e 0xaa435486811186 0x9c171828b04ce) (w 0x4401785b5056e 0x1b2c2d786a31156 0xd6c082810281bb 0x2014019854b0d72)) (q (w 0xb741dc849d0fa6 0x15425088b70b8e 0x260c0fc8347055a 0x99c14580dd0f7a) (w 0x16d415b80bf0916 0xebc34086d9005e 0x22ac00888871082 0xb8c35186a10d52))) (q (q (w 0x140fd86cb0b5e 0x1faa017c027011a 0xa2c02a80890072 0x8644c181f91102) (w 0x1b64245848d0f7a 0x22ac46388871082 0x36c01386a30d42 0x1c4c2d74033800a)) (q (w 0x36c0a687e70066 0x2340028215005e 0xdc0148057019e 0x91c019c7a3005f) (w 0xde01787ef000a 0xbb40f781eb02c5 0x193416680b30256 0x84133878b049a)))))) (q (q (q (q (q (w 0x13dc33383f30916 0x210446182b5056e 0x281437284f10432 0x53c35186a10d52) (w 0x6fc41287cd1012 0x39c0d580db00fe 0xa402b80050066 0xdc40d8701104e)) (q (w 0xbc3f78003005e 0xc07c88068043 0x1a8408085ae8053 0x1f7401483ef10ba) (w 0x5c5148147099a 0x15a439740298006 0x217410c800e805f 0x16bc35186a10cce))) (q (q (w 0x1c5c403898f07de 0x28a406480290fda 0x51c0028569002e 0x3e001802105ce) (w 0x278a014c2b30041 0x5c0df847d00d6 0x2043cd4033828e 0x8417380290066)) (q (w 0x1c5c3894037801e 0x1ad42f585af0d96 0x8400285690066 0x3e00780370052) (w 0x18bc26440218f3a 0x207a014c2670106 0xa2019c003001e 0x1b64241821f0902)))) (q (q (q (w 0x1a2400889e50cce 0x256a014c1bf1156 0x1af434a87e90ab2 0xde4a283ef0052) (w 0x256c1cb85590a55 0x1b642da87e903da 0x6fc26c88ab0d12 0x3c1fa85ae8073)) (q (w 0x12940d6803680af 0x1a8c3508039110e 0x208440e880300ae 0x1420786f50f66) (w 0x8410a8033001e 0x79c2358028806f 0x3dc2ac857f0a56 0x251434487e912b6))) (q (q (w 0x171c24a86fa8053 0x1af43f4895b0ab2 0x8410a80330052 0x1bd4002803708aa) (w 0x3c40e88210f66 0x9a437d87e88053 0xdc00780050052 0x48c06980568053)) (q (w 0x208401480210fd2 0x1fa2010c033001e 0x3c010879d027e 0x221c0778a308043) (w 0x16cc2894029875e 0x47c0bc8245067a 0xa42c8859507e2 0x6b414882670cb6))))) (q (q (q (q (w 0x221c246848b0db2 0x1a8434288ab118e 0x1b2c40185af0d46 0xa637a88151262) (w 0xc8414682ef0d65 0x1bd410c800d0f8e 0xbcc35d89ea801b 0x141c23e8249015a)) (q (w 0xa440068667128a 0x122c24686d90fb2 0x1bd445588c70022 0x1fa422b879d084e) (w 0xde35180b8801b 0x1ecc0148815001a 0x14207800f0042 0xa841548a36801b))) (q (q (w 0xc84464823b01da 0x25c06c83f908a6 0xb74175808504da 0x1540298327103a) (w 0x193c309829d0b2a 0x21043ec86f50516 0xe635486810d42 0x14fc297832b06f1)) (q (w 0xe405c40538b22 0x61c0d9805300ce 0xa2c346862b0d12 0x4413386610c5e) (w 0x34463847d000e 0x2054245848d053a 0x109c45586d90dea 0x3c01087b30052)))) (q (q (q (w 0x1aca003c005081e 0xa34177836d06a2 0x280442180b88073 0x1c0d680390f8e) (w 0x1e7400887d90b2a 0x205400687e908ae 0x3c01087b30052 0x2e2002c005081e)) (q (w 0x8400286bf0bd6 0x3c4108037001e 0x2f2002c0330042 0x7f4204830104b2) (w 0xdf2003c0850542 0x170c0a3400d8a96 0xc0078021000a 0x3e00187dc800b))) (q (q (w 0x209a008c003100d 0xc40c40218006 0xce00187fa8053 0x1f2a01bc0030f11) (w 0xc37e40398006 0x15600182d880a7 0x283a02bc0031391 0xc49f40678006)) (q (w 0x206001882280ff 0x2572041c0031451 0xc4dd40898006 0x25e0018200811b) (w 0x2952036c00300d9 0x1ae439740038006 0x96411d8348815b 0x2ce04280bd0472)))))))) (q (q (q (q (q (q (w 0xc0444b81ff0659 0x116427540b98c6a 0x2f60aa83e10976 0x11641ac816110ad) (w 0x20ec3e940bf87c2 0x1e12067c10f0d2a 0x34e3d98005050e 0xd441aa86191419)) (q (w 0xc04049819281b3 0x24e06c8457125a 0x34c14d80271109 0xb942e54005800a) (w 0xd9c00e40278956 0x11fc3fa40d38722 0x8fc00240db88fa 0xb441e0836881bb))) (q (q (w 0xd1443b892d01c6 0x8ac03a80d90126 0x1e743f4800508ae 0x142d5852681cf) (w 0x1407387e90262 0x112c03240e78f3a 0x1fa401283e100b6 0x39c22a81a30b56)) (q (w 0x235a032c00507f6 0x16c01f868b0406 0x68c2d580610aee 0x167c14483fb08aa) (w 0x22e430c403f800a 0x1e7201fc455007e 0x9641e7406180ca 0x39e24387f680cb)))) (q (q (q (w 0x474076c061102a 0x14f402681be81df 0x142cf828901e6 0x2bc46b843c809b) (w 0x64c22c80d9017a 0xa24115879d0fd2 0x2be03080ef000a 0x280445b81330739)) (q (w 0x884443884103e2 0x2f63ec87c705c2 0x2f205bc0b70fed 0x2dc2d786a108fe) (w 0x2bc03084270fee 0x47441080ed09b2 0xc9c2a5858680c3 0xf4401381ad0b12))) (q (q (w 0x123445588870ab2 0x24c435186a10c0e 0x1e1401280c5102a 0x1d41ee805b0726) (w 0x7ec3ce87e9042a 0x8ac47585ab1006 0x16da013c0050512 0x1d41c5805b004a)) (q (w 0x23ac013879d0fd2 0x14144822b0b56 0x29640aa85d2804f 0x125440e859f09d2) (w 0x32c2e585c90aba 0xcdc1e88491069e 0x1a8440a88ab110e 0x121c22283e70d46))))) (q (q (q (q (w 0x9c3fb812f091e 0x1f6437a88211006 0x242013c00500c2 0x101202dc00508b6) (w 0x1e14057c0c51086 0x1843ec87c71006 0x9e08e8821004e 0x1861d483870845)) (q (w 0x55c2bb83250c31 0x166002828900b2 0x1e743f4813f0b6d 0x1fda013c027028e) (w 0xec43eb40b788fe 0x9c08e40bd8f76 0x31646d8434804f 0x4f40c081dd02b1))) (q (q (w 0x16ac05a8141106e 0x141158289031e 0x14f436281be8197 0xaa416486e507ba) (w 0x1406286cb0196 0xd3441f842881db 0x171c48a88e90ab2 0x1de450587bb0fa6)) (q (w 0x220c3bf40ef8fbe 0x3ce3c587830eee 0x280414588b7055d 0x2604245848d05c2) (w 0x20043e0830d07a2 0x221c35188ab1012 0x1b2c2d786a11082 0x4c1df878e81eb)))) (q (q (q (w 0x12340d680510ab6 0x261c1e880310916 0x1a8c45587cd0f8a 0xebc07780f30d02) (w 0x137435088871082 0x1b2c2d786a91186 0x1401380ed011e 0x14bc1da82ae8027)) (q (w 0x6e414a828b0a5a 0x209424585b509e2 0xb7c24686d3037e 0x2bc42989e11036) (w 0x3d400980d10442 0x230c26e80ef01e6 0x1a244438841075e 0x1a8c35086a91156))) (q (q (w 0x3b404786cb0b5e 0x16640164013804e 0x175c1258166805b 0x101c06d802d024e) (w 0x8ac144818f036a 0xec0b3402d800a 0x24ec09e817706a6 0x8ac144818f09f6)) (q (w 0x188405a4031800a 0x35c1534051800a 0x1141b78167003e 0x16d411a82a900a2) (w 0xa240c781bf01b6 0xc4016845d0456 0x1a8c455802d800a 0x146002809b0b5e)))))) (q (q (q (q (w 0x36c05ac1ff0605 0x9c0468067145a 0x9c02885790b5e 0x2bc51640678026) (w 0x3bc07980f5011a 0xebc46184dd00ce 0x1a8435488871082 0x4c02885790b5e)) (q (w 0x9c4fb8013804e 0x8a4233899680a3 0x11f405e8221102e 0x1a8c35083af0016) (w 0x51c04786cb0b5e 0x4c00b802700a2 0x2e009814701b6 0x96c0b381e10289))) (q (q (w 0x8ac144818f024e 0xbe40374013800a 0xaa4009859902ee 0xa2401881bf0dca) (w 0xac020843b0532 0x4e0058027000a 0x14020803d097d 0x2fc1c188d680a3)) (q (w 0x1f4436b87be80cf 0x55c23f81db0ffa 0x158408983390d72 0x332037c06700a2) (w 0x2360028a570666 0x277a057c15501f9 0x84c02e801d074e 0x143c4ad8055041a)))) (q (q (w 0x57c06740bd89ce 0x12043fc82670ffa 0x2f409480af08fe 0x23402287910562) (w 0x6fc372811b0552 0x1aa446184dd00ce 0x16bc350888700de 0x2c00980510136)) (w 0x9c1598005004e 0xb8016 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def yy_delta1 : List (Nat × Nat) := [(0,0x69032813405a),(1,15033401433),(2,180),(3,0x3ac1ae0d205e02ec16405a),(4,0x4b0238088024004),(5,0x6482e80fa038),(6,0xeb069033417605a),(7,12483264570),(8,14362312790),(10,0x1fc0e005b82bc12c03b),(11,2089195),(12,0xc304f027013605b),(13,0x1dc0eb06702ec14605b),(14,13825851550),(15,14362566807),(16,17046683772),(17,15436873813),(18,0x3d01c20d5069032415809c),(19,15436562488),(20,15033401440),(21,0xe7070832416e0a9),(22,0x5f01ce0e006a032416e07d),(23,0x7f83b01ce0a9),(24,0x75839c1920b7),(25,14228095060),(26,0x1ce0e305c02d4150097),(27,1015832),(28,12214829110),(29,0xc205b828813e097),(30,0xed073835416a0a9),(31,0x70835c1aa0b7),(32,0xe707083541920a8),(33,1638537),(34,1376393),(35,0x6741fc0e006b01f00aa037),(36,0xd505d82d41520a4),(37,0xff07383801900a9),(38,0xe105b82c00fa06d),(39,0x73832016e0a9),(40,0x7383841aa0c9),(41,1015813),(42,15906717853),(43,0xba05b01fc0f803f),(44,0x7082dc13a05a),(45,0x7083541920a2),(46,13691617436),(47,0x7f839c1520a3),(48,0x1e80ec06a83481a00cd06202d414405a),(49,0x75839c1ae0c9),(50,0x3b81d60de068033c18c05a),(51,0x7383841ae0c9),(52,0x1fc0e7070035c1aa0c9),(53,17114652859),(54,0x1c40d2061028813a095),(56,0xd506102d4144095),(57,0xd7069031817e09f),(58,0xd506602d41640a9),(59,0x1d40bc05d82c814a09f),(62,17113784417),(63,0xfe07003580f805f),(64,0x7503801a806a),(65,15704490083),(66,0x7582ec13605a),(67,11476992165),(68,0x70035016c036),(69,0xeb05d82981480a3),(70,0xe707083241780a9),(71,0x73835c1aa0c9),(72,0xd806a832416a0a2),(73,0x1ae0d506482dc15205a),(74,2089175),(75,0xbc02d80f8058),(76,0xef07382dc16a0a9),(77,0x73835016a059),(78,14228349077),(79,0x1dc0e707103581960c8),(80,0xd406982e016a0a4),(81,0xe705d81f40da05a),(82,0x5b02cc13c097),(83,15436529721),(84,0xbc039816c058),(85,0x3481840b2051026812c094),(86,0x7703ac15209c),(87,0xe106b035013e05a),(88,16443195450),(89,0x1d60de06902f017605a),(90,0x5e41ce0e006b83500fe05a02c00ec070037),(91,0x7303500fa05b),(92,0x1ce0e206b82ec15205a),(93,0x7603ac1ce0a9),(94,0x1d40e7070832413c088),(96,0x1c20d806a82dc16a0a9),(98,0xe706b83541920b7),(100,1376380),(101,0x1ce0e006a83241780b7),(102,0x5e02d41520a0),(103,0xbf03f81ac0ba05b01fc0dc05b),(105,0x1d60e106902ec15c05a),(106,1638524),(108,0xd7064831c16e0a9),(109,0x7003500fa05b),(110,53),(111,0xd7061028813e097),(112,0xd706102dc144097),(114,0x5b027812e095),(115,0x7303500fa061),(116,0x3a81780bb05a82c814a09a),(117,0x6f835816c097),(120,0x7382a40fa06d),(125,0xe7071835c13e097),(127,0xe7070835c19205a),(131,0x3d01d60d505a8294144095),(132,0xc2051027c13605a),(133,0x5d827c13605a),(134,0xc205d828813605a),(136,14295916706),(137,0xeb073838419205a),(139,0x1a10ce85800fe06203081780ae05502700fc06c004),(142,1884284),(144,0xcc05a82a4138094),(147,0x7a03501700b505902a0144097),(150,0xe705481f0074036),(154,13691756731),(156,0xec07382f016a0a9),(158,0x73838819e0c9),(163,2089050),(168,0xfe05b02b815407c038),(178,0xb605702a014e0a5),(179,0x6702dc16a096),(182,0x1e80bb05a82b0144094),(184,0xce05e02ec16e0aa),(186,0x7703b01c00d9068833818a0b0),(191,0xb805a82b4152088),(193,0x7a03ac1aa0d205e02d41640a4),(197,0xe706a834c1900a9),(199,0xe705c02dc1640a3),(201,0x5b82c815e0a9),(202,0x1ce0ce05d829014609e),(204,0x1e80bb05a82b4134094),(206,0x1980be05a82a414009c),(210,0xe106882d4152088),(218,0xe706b832416e0a9),(221,0x1ce0d206503241880c3),(223,15704498285),(224,0x7f82dc16a0a9),(227,0x5d02b01560a7),(233,0xe706a82f016a0a9),(236,0x2f80ea07003500fa03c),(239,0x77039c19e0c3),(242,0xeb05d82d415a0a9),(249,0x1fe0e706482dc16a0a9),(251,0x1d80e706482e016e0a9),(253,14295916634),(254,0xbc05d82c815e09a),(255,14430134362),(263,0xe706702dc16a0a9),(264,0xd605c02dc1520a3),(276,0x5581c00d605b01800bc05b),(279,13020602547),(282,14161297498),(283,0x75833419605a),(286,0x67833419605a),(293,0x6f835c19e05a),(298,0x17a0b505802a412a088),(303,0x1e80b505902a4148094),(305,0x39c1c00de06b83501a4096),(309,0x70837c19e05a),(312,0x26c07f01d80dc04c016),(313,0x77039c1bc0d7069031817e0b7),(314,0x6f835c13e05a),(315,0x39c1ae0ce05f02e016e0b2),(317,0xbe05b82a414c096),(321,0x66832c18605a),(331,0x69832c13605a),(335,0x67832c18605a),(339,0x6f034813405a),(345,17114652897),(348,0x13007a03a01a00b0038004),(349,0x77039c1520a3),(351,0x3541840bc05c02d4152095),(352,0x6f034819405a),(354,0x1d60de06902ec15c05a),(355,0x6602f41760b5),(356,13691756725),(359,0x17c0b505802a414009d),(372,0x1a1031015406e013),(383,0xd206502e812a05a),(384,0x6f835c15c05a),(391,0xfe06782fc1740b6),(393,0x6a02ec152054),(401,0xfe05e02c00ec070037),(407,0xe106a02ec13e05a),(417,0xd806a833416a0a2),(421,0x7683501900c5),(432,0x1ce0e306b032018e0b0),(439,0xe706c033c192088),(442,0x6903280be05a),(445,0x7703881bc0d2067833418c0c3),(447,0x1d80eb071033415405a),(450,0xe706b02e016e0a3),(453,0xd506982e016e0a9),(463,15033704603),(465,0x1d60e706782dc1540a3),(471,3383639),(473,3481963),(475,0x1ce0d706702e016e0b2),(482,0x1980bb05a82c815e09a),(502,0xe706402dc1600a9),(507,0xd505d82d41520a3),(515,14430134434),(516,13825990843),(526,0xeb073833c1940aa),(536,0xd806a830816a0a2),(549,0xd706a83401920c3),(566,0x6f831c17e0a7),(598,0x5f02ec16a0aa),(607,0x7603841920a9),(619,0x1ce0cf0668324160088),(627,16040911006),(636,0x1a1035814806e023),(652,0xe705c02d41520a3),(661,0x16a03e81b80d604a),(669,0x1ce0ce05c02a413c088),(699,0xe106602f81700b5),(700,15034122329),(701,0x5f02f016a0a9),(731,0x7303800fa05b),(751,0x1dc0e7067031815209e),(752,0x1d60e206a82d41640a2),(780,13825990839),(785,0x1ce0d706382dc14e09e),(786,0x70833815c0a1),(794,0x73838815e0a9),(800,3449143),(802,0x7382ec16e0a9),(803,0xe10648318188088),(818,0xd505d82d415a0a9),(819,0xd081880a4032),(825,3449175),(826,0x3fc1dc0e706f835c1920a9),(830,0xbe05e02d41520a0),(832,3514721),(836,3416427),(841,0x2ac05e02b814806e019),(850,0xe7071033817e09e),(860,15906726044),(867,17114603703),(868,0x6602f816a0a9),(869,15034138713),(871,0xee073831816e0a3),(878,0x69030816a0b20510274134096),(879,0xe7071033818c09e),(882,0x7d0360160078038),(901,0xe7071835416a095),(905,15034024025),(913,0x6a030c138095),(917,0x1ce0e306a82e016a0a8),(919,15973843113),(922,0x7083781a009f),(1044,0x75839c1940aa),(1054,0x5f02ec16a09a),(1066,0x73833c1920a6),(1068,0x6202b8154070032),(1076,0x1ce0e206b834817e0b7),(1080,0x1ce0d706382b814409e),(1084,3137917),(1085,0xe7071035c1920a6),(1091,3383679),(1094,0xee073831816e0a9),(1095,0x7f02d80fc039),(1096,0xeb05e02ec14609a),(1098,0x5c02a414c088),(1099,0x7383881ae0cf),(1101,0xe706b831c17e0b7),(1105,0x5f02dc16a096),(1108,0x7f82ec16a09a),(1113,12215189561),(1114,0x3a81780bb05a82b014409a),(1128,0xee07383881ae0c9),(1130,0x17e03f81840ae03e),(1131,0x70837c1ae0ae),(1136,0xf405d82e016a0a4),(1137,0xe707102dc1640a9),(1141,0xd505c02d416409d),(1147,0x5e02ec16e09a),(1152,14228717657),(1161,0xe305c02d4148094),(1168,0x3881a40cd0648318186088),(1172,0xe706f035c1aa0c9),(1173,0xf4073834816a0a3),(1181,15772475590),(1193,0xe006b03500c0053),(1197,0x7703841920b0),(1203,0xbc05d82d415409a),(1204,0xeb05f02f01760a3),(1231,0x1e80cc05a82c8152094),(1236,0x7382dc16a0a9),(1242,0x77039c1ae0c3),(1249,0xe005f02f016009b),(1254,0xf4070835c1aa094),(1261,0x70836019a0a0),(1276,0x61028812e095),(1278,0xe006b03500fa056),(1281,0xe705c02bc152088),(1289,14362935385),(1302,0xe006a02d80fa036),(1303,0xf4071034816e0b5),(1309,0x70035019007d),(1318,0x6a028c138095),(1319,0x39c1c40d806b834819c0c3),(1320,0xe105e02d415209d),(1323,0x7703841920a9),(1328,0x5581ac0a803f81840aa016),(1333,0x19d03f815c0aa04f)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready1 : fits4 (runProg 6 (evenMask 217) (yy_bank0,get4 yy_bank0 0) yy_prog1).1 yy_delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank1 : Store4 := carry4 6 yy_s2437642 yy_delta1
set_option maxRecDepth 65536 in
private def yy_prog2 : Prog := (q (q (q (q (q (q (q (w 0x1411a817d0141 0xd141e983a88027 0x8ac1078075047a 0x1b4056406f800a) (w 0x8bc06f81090156 0xaec49d89b510e2 0x7fc2b084fb0c6a 0x2c0138793000a)) (q (w 0x158401e872e80db 0x27c41440a1800a 0x15340218895038e 0x158427d828f0176) (w 0x14036800b004e 0x1e4a036c00b0f26 0x27e013800b0176 0x2c01380a10f25))) (q (q (w 0x1452880da8143 0x1ae416480a10f26 0x1b4005809f0a96 0x74c013406d800a) (w 0x2734389409f800a 0x27c15482550dca 0x1b40df800b0086 0x27e00282150b56)) (q (w 0x284c37282a90271 0xf403681bf013e 0x1e4c00280270016 0xc3c29d409f8016) (w 0x3342bd804302aa 0x240437282a91476 0x1b40df800b07da 0x854013828f013e)))) (q (q (q (w 0x226c139406d800a 0x2c0368792813f 0x286517800480db 0x228c21f82f90c45) (w 0x14144822b04f2 0x1401e802e8157 0x1e4c159804a805f 0x2e036800b004e)) (q (w 0x8ac44b886904ed 0x282025c0050512 0xa24037806d8e56 0x1be00281fb0b56) (w 0xc8c24a892900fd 0x8403780390006 0x10625f804080df 0x1cac1c281110141))) (q (q (w 0x16ac14480c503ee 0xc19140a1800a 0x1bc24d80a10072 0x3c01380410052) (w 0x1b2001c00b0042 0x10600285ab0512 0x9c001803d0191 0x2aa001c0050016)) (q (w 0x35200ac0150602 0x52001c00b0006 0x8d402581b5006a 0x141158289031e) (w 0x23545358116802b 0x20c00a801100fe 0x8402982650062 0x11a01ac8870052))))) (q (q (q (q (w 0x1a0401a8039016a 0x16bc35186a10d52 0xd601980210af2 0xe4015c02b0191) (w 0x20c00888590442 0xcc01a811301fe 0xa623d8028806b 0x15c03381510021)) (q (w 0x9c01a80290056 0xc0198021001e 0xe00580d50016 0x35400281f30191) (w 0xfbc04a80108043 0x101c21b402b828e 0xda01ac3590cea 0x17c01a8011089a))) (q (q (w 0x1a8c2d780c90882 0x20c2b4802b0cce 0xe411080d5002e 0x3c01380030042) (w 0xd141b440038016 0x192005c07507ba 0x29344fc400f8aca 0x1541d0829f0242)) (q (w 0x3c10a8589079e 0xf1c160400f800a 0x38c00e83d7001e 0x7fc0498301087e) (w 0x1406c822b0326 0x1422b800a801f 0x8ac06c800f01b6 0x2e3ce87e9000a)))) (q (q (q (w 0x3e3e282850f05 0x2c008c0a70005 0x5e14182fe8017 0x1d41a28423057e) (w 0x141c585ab0456 0x62400b80708043 0x108c0108257034e 0xe2c2d58215068a)) (q (w 0x5e002822b00ea 0x5c23082110685 0x39c002822b00ea 0x2054005800304fe) (w 0x2e00885b70f3a 0x14090809d054d 0x8411e82c08043 0xa143be402780b2))) (q (q (w 0xd623f802b8f7e 0xc13f80170fd1 0x841358618802f 0x8600280590d92) (w 0x1abc44383750b8d 0x14e00982a90b6a 0x15ec30c826b004d 0x4c01083a100a6)) (q (w 0x1452b8559097e 0x85402680170fd2 0x2c410800304fe 0x30422d87e8802f) (w 0x2c00b80b7000a 0xc3c10286248017 0x1416486c9019a 0xc00580a6802f)))))) (q (q (q (q (q (w 0x12a005c11d0f3a 0x3141fd804f0e56 0x13a010c00504fe 0x11fc00a4027836a) (w 0x9c01087910f2a 0x9c3c980030016 0x8ac1db40158016 0x540644021800a)) (q (w 0x1200ac00b004e 0x444020404b9352 0xc025827f070a 0xd82020c00b002a) (w 0x83c04c888d10aa 0x8ac0c888e3042a 0x29843ca404b800a 0x1ad40b38673018e))) (q (q (w 0x14025802d06de 0x1e6c22e80450f26 0x10400580150096 0x2c00a804b0192) (w 0x2c00a804b0f46 0x15dc2cc837a802b 0x2ac04f812701c2 0xd7c25b86cf080e)) (q (w 0xfc01380210ad6 0x191a010c0050456 0x15dc01d833f06a6 0x2f403c82f902ce) (w 0x1143c980050062 0x54010804b070a 0x56005800304fe 0x92a010c5190009)))) (q (q (q (w 0x139c2ef402788fe 0xb423f8274805b 0xda013c359004e 0x98a018c039050a) (w 0x135a013c407004e 0x1664489899f0342 0x1e409e885501ca 0x1f2201bc005042a)) (q (w 0xecc29580b104e2 0x1adc1b9825f0c82 0x7640dd81a10d6a 0xaa40c2833f1242) (w 0x21ec2ac819d0e46 0x3ec4da82cf0cfa 0xb40a180df026e 0x85401380c7006e))) (q (q (w 0xc413f8021080e 0xc015806306b2 0x11fc1804027800a 0x14ac23e8816805b) (w 0x1adc1b982830766 0xaa419f81d90376 0x4dc167867d033a 0x1564039802d04c6)) (q (w 0x18d446888970dbe 0xac01385a1045e 0x8541ac806300d2 0x223c13f8021080e) (w 0xc00a80310016 0xf542c44027800a 0x5d421140378ad6 0x26d42c480710862))))) (q (q (q (q (w 0x1401b85ab080e 0xdc28b85a4806f 0x16ac203821500ea 0x19f201bc005007a) (w 0x7421f80730276 0x8bc127889706ba 0x1420380370b42 0x50c09b867c8077)) (q (w 0xec01b824f014a 0xb41314037800a 0xb421b403b880e 0x3ec527402d86be) (w 0x7401d840701be 0xdc231802b005a 0x10c44a8a03035e 0x842038215004e))) (q (q (w 0x54018800b04fe 0x1cd427340278006 0x694501858d11ae 0x85401380670086) (w 0x14005800304fe 0x9e00180151166 0xf741a2847d00c1 0xb600281110b56)) (q (w 0xf401682c90271 0x12016c0050042 0x121c01540378dba 0x5400780310057) (w 0xc4007802d0006 0x2c00a800304fe 0xee43c80ce805b 0x16ac03a8251083d)))) (q (q (q (w 0x140c58343000a 0x10c23081af0056 0x5401680d5001e 0x9fc0108215004e) (w 0x2ba015c00b0006 0x156427385b50076 0x23452b80510552 0x117c4ed402d81e2)) (q (w 0x139c00b803d02aa 0x10c0d2858d0b1e 0xac4478031005a 0x540058003042a) (w 0xa005c005004e 0x2e00580151166 0x2a00ac4950b95 0x4400bc0050382))) (q (q (w 0xc401a800b005e 0xc00b800b028e 0x32403e879a8023 0x22cc36380110016) (w 0xe00580110006 0x7fc15e822d000d 0xbd44e14007800a 0x1410a82bd1152)) (q (w 0x11c47b80388017 0xc15e8007010a 0x152c1bf4011800a 0x7144488503058e) (w 0xf1200bc005010a 0x8d400080d3046e 0x141168085002e 0x5e2d580048003))))))) (q (q (q (q (q (q (w 0x12013c28f0009 0xaf4002402b84a6 0xbe1168004805b 0x12018c25d0009) (w 0x20f4002403584c2 0xee06180048073 0x1201fc8a30009 0x238400240418cfa)) (q (w 0x13647580048097 0x12027c8b50009 0x37415c405383ca 0x15e0bf800480ab) (w 0x1202cc1990009 0x1d4002405f8cca 0xf601e800480c3 0x12032c9670009))) (q (q (w 0x1c400240678136 0x126024800480d3 0x12036c4ad0009 0x1c2c002406f9256) (w 0x1ce1fb800480e3 0x1203ac1390009 0x244002407982da 0x1fe2bd800480fb)) (q (w 0x12041c1070009 0x60c00240918bc2 0x1607480048127 0xc017800d00c1) (w 0x67c18b409583f6 0xbbc47b801f04f6 0xc0138049005a 0xbc40e1806c8133)))) (q (q (q (w 0x2004252881a8137 0x21c049409f8452 0x34042813500ca 0x3600b802f03f6) (w 0x24e365808f0e25 0x5c1fd806f0121 0xf403a406f89f6 0xd201ec003005a)) (q (w 0xd5c0b2836b0832 0x5c42a836f07ae 0xc04a800c806b 0x16c1b7801a801b) (w 0x5c200dc56108b6 0xe141d1808b0056 0x13ec04881c5032e 0xae001802f00de))) (q (q (w 0x27f404486930f05 0xb140698953092a 0x16e001809b090e 0x25a414b841d0811) (w 0xb411a81c51122 0x1d619780bc80df 0x1cc024808300f1 0x14e001801700a6)) (q (w 0x13f4025810d0009 0x9c05c80210b32 0xb02041c02d005e 0xb7400a40898506) (w 0x6402080891042 0xb40278077073e 0x2a435088870092 0x1a422586cb0132))))) (q (q (q (q (w 0x2c03083dd00f2 0x17c0398111004a 0x1fa40178027009a 0x1e740298003002e) (w 0x23dc00f803e8017 0x56001802d05de 0x6600580230fed 0xf1c23f80130581)) (q (w 0x256c03f8409079a 0x2c3fb87e90032 0x9c001802d023a 0x2005c79d042a) (w 0x2a000c00308fe 0x1c02d4019807a 0x7e35083af0006 0x13e421782e90011))) (q (q (w 0x254c278852f01a2 0x7c04180811002 0x15434483af039a 0x16bc37286a30d42) (w 0x28b43c1800f0de2 0xa4c243848f0922 0x28c322831300ce 0x9c009800b0006)) (q (w 0xc404e80048013 0xc016802f0096 0x23400c8008800b 0x26001802d0016) (w 0x11f435083af013d 0x11fc004400f8b5e 0x2600180190626 0x3ac2368335006d)))) (q (q (q (w 0x19435c834b0a66 0x21405d80b30072 0xb401784fb000e 0x10c44a80210c8a) (w 0x9c00980030016 0x139c0ef86a4800f 0x1dc086806d0b32 0x1c02781c9000a)) (q (w 0x84001802d005e 0x6bc02b800b1406 0x1610a80270086 0xc189800908fe) (w 0x1b2c00740078032 0xac00688b30036 0x2c03180450006 0x7a004c0070f26))) (q (q (w 0x42d7800f00de 0x18c00180151166 0x1e5400580670f26 0x72000c0070012) (w 0xe4036810b036e 0x248414f805d0812 0x106403481bb06a6 0xc00580710076)) (q (w 0xd04086400983f6 0x2403c842300b2 0x7ec001801700fa 0x7f401a84088013) (w 0x32c022802f0072 0xb43c9800b00a2 0x21c036400d8006 0x2c0018409032a)))))) (q (q (q (w 0x4c03d80348027 0x3c004800d0216 0x32c459808f0126 0xc017802d00a2) (w 0x1c3c980450016 0x11fc03a879a8013 0x1e4c0228003090e 0x243ca800b0002)) (q (w 0x2c001806b000e 0x11c00880828003 0x19c04680970d42 0x191400c80050066) (w 0x414980c9025a 0xc005806b005a 0x3540468028800b 0xb406480190066))) (w 0x1400080030016 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready2 : (runProg 6 (evenMask 217) (yy_bank1,get4 yy_bank1 0) yy_prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  intro h32 h46 h50 h52 h58 h59 h61 h64 h76 h96 h114 h120 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u110 := (R u46 Z2329 46)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  let occ := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h60 : occ 60
  · have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
    have u51 := (R u60 (R u52 (R u50 Z2649 50) 52) 60)
    have u56 := (R u60 (R u52 (R u50 Z2658 50) 52) 60)
    have u36 := (R u60 (R u52 (R u50 Z2661 50) 52) 60)
    have u20 := (R u60 (R u52 (R u50 Z2662 50) 52) 60)
    have u124 := (R u60 Z3052 60)
    have good : Claims4 f yy_s2437642 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4124,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u71 Z1153 71),(R u121 Z2100 121),Z3378⟩,⟨(R u7 (R u6 Z316 6) 7),Z1378,(R u46 Z2337 46),Z3762⟩,⟨Z610,Z1571,(R u121 Z2531 121),Z3937⟩,⟨(R Z894 u114 114),Z1883,(R u120 Z2888 120),(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4157 u51 51),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u57 Z1229 57),Z2167,Z3469⟩,⟨(R u65 Z403 65),(R Z1477 u125 125),Z2390,Z3858⟩,⟨(R u70 Z667 70),Z1640,(R (R Z2645 u116 116) u123 123),Z3959⟩,⟨Z980,(R u70 Z1941 70),(R u121 Z2943 121),(R Z4046 u20 20)⟩⟩,⟨⟨Z141,Z1274,Z2223,Z3575⟩,⟨Z457,(R u96 Z1510 96),Z2419,Z3897⟩,⟨(R u71 Z727 71),Z1721,Z2761,(R Z3982 u20 20)⟩,⟨Z1043,(R u71 Z1993 71),(R (R Z3209 u110 110) u125 125),Z4067⟩⟩,⟨⟨(R u7 Z286 7),Z1320,(R (R Z2274 u76 76) u124 124),Z3661⟩,⟨Z516,Z1547,Z2470,(R Z3915 u36 36)⟩,⟨(R u1 Z811 1),Z1794,(R u120 Z2833 120),Z4000⟩,⟨(R u70 Z1102 70),(R u120 Z2054 120),Z3320,(R Z4102 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4131,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u96 Z1194 96),(R u121 Z2107 121),Z3385⟩,⟨(R u71 (R u70 Z343 70) 71),(R u96 Z1402 96),(R u46 Z2342 46),Z3803⟩,⟨Z619,Z1576,(R u50 Z2548 50),(R Z3943 u76 76)⟩,⟨Z926,Z1890,(R u120 (R Z2908 u116 116) 120),(R Z4030 u76 76)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z1235 57),Z2185,Z3479⟩,⟨(R u65 Z412 65),Z1481,Z2399,Z3863⟩,⟨Z686,(R u1 Z1656 1),Z2713,Z3963⟩,⟨(R Z1000 u116 116),(R Z1952 u110 110),(R u121 Z2979 121),(R Z4051 u36 36)⟩⟩,⟨⟨(R u6 Z255 6),(R Z1293 u58 58),(R u60 Z2229 60),Z3591⟩,⟨Z477,Z1516,Z2424,Z3901⟩,⟨Z735,(R Z1744 u114 114),(R u120 Z2781 120),Z3986⟩,⟨(R Z1053 u69 69),(R u71 Z2002 71),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4072⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1344 u59 59),(R u46 Z2280 46),Z3708⟩,⟨(R Z524 u76 76),Z1553,(R (R Z2485 u110 110) u128 128),Z3919⟩,⟨(R u65 Z828 65),(R Z1846 u116 116),(R u120 Z2837 120),Z4006⟩,⟨(R u7 Z1122 7),(R u57 Z2070 57),Z3331,(R (R Z4107 u36 36) u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4138,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u120 Z1202 120),(R u46 Z2124 46),Z3417⟩,⟨(R u1 Z373 1),(R (R Z1425 u76 76) u124 124),(R u46 Z2348 46),Z3824⟩,⟨(R Z628 u69 69),(R u96 Z1616 96),(R u50 Z2560 50),Z3947⟩,⟨Z933,(R Z1901 u69 69),(R u57 Z2926 57),(R Z4034 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z1252 121),(R Z2195 u59 59),Z3519⟩,⟨Z425,Z1490,Z2410,Z3874⟩,⟨(R u7 Z703 7),(R u65 Z1676 65),Z2729,Z3969⟩,⟨Z1004,(R u7 Z1971 7),Z3158,Z4055⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1303,(R u60 Z2239 60),Z3610⟩,⟨Z484,(R u96 Z1520 96),Z2430,(R Z3905 u20 20)⟩,⟨(R Z763 u32 32),Z1774,Z2788,(R Z3992 u36 36)⟩,⟨(R u6 Z1074 6),(R (R Z2034 u36 36) u56 56),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4079⟩⟩,⟨⟨(R u71 Z308 71),(R Z1348 u59 59),(R (R Z2323 u110 110) u125 125),Z3718⟩,⟨Z550,(R u96 Z1562 96),(R u57 (R u50 Z2493 50) 57),Z3923⟩,⟨(R u65 Z835 65),(R Z1851 u116 116),(R u120 Z2841 120),Z4014⟩,⟨(R u7 Z1129 7),(R u57 Z2078 57),Z3341,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4145,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1220 57),Z2158,Z3433⟩,⟨(R u1 Z386 1),(R Z1451 u61 61),Z2384,Z3837⟩,⟨(R u46 (R u6 Z651 6) 46),(R (R u96 Z1636 96) u128 128),Z2639,(R Z3955 u36 36)⟩,⟨Z942,(R u46 (R u6 Z1923 6) 46),(R u121 Z2932 121),(R Z4039 u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z1260 121),(R Z2219 u123 123),Z3566⟩,⟨Z440,(R Z1502 u32 32),Z2414,Z3880⟩,⟨(R u71 Z720 71),(R u50 Z1701 50),(R Z2751 u125 125),Z3978⟩,⟨Z1035,(R u7 Z1977 7),(R (R (R Z3205 u110 110) u125 125) u128 128),Z4062⟩⟩,⟨⟨(R u70 Z278 70),Z1316,Z2254,Z3632⟩,⟨Z496,Z1526,Z2435,Z3909⟩,⟨(R Z787 u76 76),Z1780,Z2806,Z3996⟩,⟨(R u70 Z1091 70),(R u120 Z2045 120),(R (R Z3263 u123 123) u125 125),(R Z4084 u51 51)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1372 u123 123),(R Z2328 u125 125),Z3750⟩,⟨Z580,(R u96 Z1566 96),(R u57 Z2506 57),Z3929⟩,⟨(R u50 Z854 50),(R Z1874 u5 5),Z2846,(R Z4018 u76 76)⟩,⟨(R u71 Z1146 71),Z2086,Z3372,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4126 u51 51),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1155 71),(R u121 Z2102 121),Z3380⟩,⟨(R u7 (R u6 Z317 6) 7),(R u60 Z1379 60),(R u46 Z2339 46),Z3763⟩,⟨Z612,Z1572,(R u121 Z2532 121),Z3938⟩,⟨(R Z896 u114 114),Z1884,(R u120 Z2889 120),(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4160,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u57 Z1231 57),(R Z2168 u110 110),Z3470⟩,⟨(R u65 Z405 65),(R Z1478 u125 125),Z2392,Z3859⟩,⟨(R u70 Z670 70),(R u1 Z1644 1),(R Z2646 u123 123),Z3960⟩,⟨Z985,(R u70 Z1944 70),(R u121 Z2944 121),(R Z4047 u20 20)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1277,Z2224,Z3578⟩,⟨Z466,(R u96 Z1511 96),Z2420,Z3898⟩,⟨(R u71 Z729 71),Z1724,Z2762,Z3983⟩,⟨Z1045,(R u71 Z1997 71),Z3211,Z4068⟩⟩,⟨⟨(R u7 Z287 7),Z1321,(R (R Z2275 u76 76) u124 124),Z3689⟩,⟨Z519,Z1549,(R (R Z2482 u110 110) u128 128),(R Z3916 u36 36)⟩,⟨Z814,Z1830,(R u120 Z2834 120),(R Z4003 u51 51)⟩,⟨(R u70 Z1103 70),Z2059,Z3321,(R Z4103 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4132,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u120 Z1196 120),(R u121 Z2109 121),Z3386⟩,⟨(R u71 (R u70 Z344 70) 71),Z1403,(R u46 Z2343 46),Z3806⟩,⟨Z622,Z1578,(R u50 Z2551 50),(R Z3944 u76 76)⟩,⟨Z928,Z1892,(R (R u120 Z2909 120) u128 128),(R Z4031 u76 76)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z1246 121),(R Z2191 u59 59),Z3500⟩,⟨Z417,Z1486,Z2401,Z3866⟩,⟨(R u7 Z694 7),(R u1 Z1658 1),(R Z2721 u61 61),Z3964⟩,⟨(R Z1001 u116 116),Z1958,(R u121 Z2982 121),Z4052⟩⟩,⟨⟨(R u6 Z256 6),(R Z1294 u58 58),Z2230,Z3602⟩,⟨Z478,Z1517,Z2425,Z3902⟩,⟨Z739,(R Z1745 u114 114),(R u120 Z2782 120),Z3987⟩,⟨(R u6 Z1063 6),(R u71 Z2003 71),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4075⟩⟩,⟨⟨(R u71 Z301 71),(R Z1345 u59 59),(R u46 Z2281 46),Z3710⟩,⟨(R Z525 u76 76),(R Z1555 u32 32),(R Z2486 u128 128),Z3920⟩,⟨(R u65 Z830 65),(R Z1848 u116 116),(R u120 Z2838 120),Z4011⟩,⟨(R u7 Z1124 7),(R u57 Z2072 57),Z3333,(R Z4108 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4139,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u120 (R u96 Z1204 96) 120),(R u46 Z2130 46),Z3424⟩,⟨(R u1 Z377 1),Z1428,(R u46 Z2351 46),Z3830⟩,⟨Z633,(R u96 Z1625 96),(R (R u50 Z2566 50) u58 58),Z3948⟩,⟨Z935,Z1905,(R u57 Z2927 57),(R (R Z4036 u20 20) u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z1255 121),Z2209,Z3524⟩,⟨Z431,Z1491,Z2411,Z3875⟩,⟨(R u7 Z704 7),(R u65 Z1679 65),Z2736,Z3975⟩,⟨(R Z1025 u5 5),(R u7 Z1973 7),(R u46 Z3178 46),(R Z4057 u51 51)⟩⟩,⟨⟨(R u70 Z272 70),Z1306,(R u60 Z2242 60),Z3611⟩,⟨Z490,(R u96 Z1522 96),Z2431,(R Z3906 u20 20)⟩,⟨(R u96 Z768 96),Z1775,(R u120 Z2793 120),Z3993⟩,⟨(R u6 Z1076 6),Z2038,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4080⟩⟩,⟨⟨(R u71 Z309 71),Z1365,(R (R Z2325 u110 110) u125 125),Z3719⟩,⟨Z551,(R u96 Z1563 96),(R u57 (R u50 Z2496 50) 57),Z3924⟩,⟨(R u65 Z837 65),Z1852,Z2843,(R (R Z4015 u20 20) u76 76)⟩,⟨(R u7 Z1130 7),(R u57 Z2080 57),Z3351,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4146,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1223 57),(R Z2164 u110 110),Z3437⟩,⟨(R u65 Z396 65),(R Z1453 u61 61),Z2385,Z3840⟩,⟨(R u46 (R u6 Z653 6) 46),(R (R u96 Z1637 96) u128 128),(R (R Z2641 u116 116) u123 123),(R Z3956 u36 36)⟩,⟨Z945,(R u46 (R u6 Z1925 6) 46),(R u121 Z2933 121),(R Z4040 u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z1261 121),(R Z2220 u123 123),Z3570⟩,⟨Z443,(R Z1505 u32 32),Z2415,Z3881⟩,⟨(R u71 Z721 71),(R u50 Z1710 50),(R Z2752 u125 125),(R Z3979 u76 76)⟩,⟨Z1037,(R u7 Z1978 7),(R (R Z3206 u125 125) u128 128),Z4063⟩⟩,⟨⟨(R u70 Z279 70),Z1317,Z2260,Z3635⟩,⟨Z500,Z1532,(R u46 Z2436 46),Z3910⟩,⟨(R u1 Z795 1),Z1784,Z2820,Z3997⟩,⟨(R u70 Z1093 70),Z2048,Z3317,Z4085⟩⟩,⟨⟨(R u71 Z313 71),(R Z1373 u123 123),(R u46 Z2330 46),Z3756⟩,⟨(R Z602 u5 5),(R u96 Z1567 96),(R u121 Z2525 121),Z3930⟩,⟨(R u50 Z863 50),Z1879,Z2849,(R (R Z4020 u36 36) u76 76)⟩,⟨(R u71 Z1148 71),(R u121 Z2093 121),Z3373,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4127,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1156 71),(R u121 Z2104 121),Z3382⟩,⟨(R u7 (R u6 Z319 6) 7),(R u60 Z1385 60),(R u46 Z2340 46),Z3776⟩,⟨Z616,Z1573,(R Z2537 u114 114),Z3940⟩,⟨Z898,Z1886,(R (R u120 (R Z2906 u116 116) 120) u128 128),(R (R Z4026 u51 51) u76 76)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4161,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u57 Z1232 57),(R Z2169 u110 110),Z3471⟩,⟨(R u65 Z408 65),(R Z1479 u125 125),Z2394,Z3860⟩,⟨(R u70 Z673 70),(R u1 Z1647 1),Z2700,Z3961⟩,⟨Z998,(R u70 Z1947 70),(R (R (R u121 Z2945 121) u123 123) u125 125),Z4048⟩⟩,⟨⟨(R Z188 u76 76),(R Z1291 u58 58),(R u60 Z2226 60),Z3579⟩,⟨(R Z469 u76 76),Z1512,Z2421,Z3899⟩,⟨(R u71 Z730 71),Z1730,(R u50 Z2770 50),Z3984⟩,⟨Z1048,(R u71 Z1999 71),Z3231,Z4069⟩⟩,⟨⟨(R u7 Z295 7),Z1322,Z2276,Z3696⟩,⟨(R Z521 u76 76),Z1550,(R Z2483 u110 110),Z3917⟩,⟨(R u65 Z821 65),Z1832,(R u120 Z2835 120),(R Z4004 u51 51)⟩,⟨Z1105,Z2064,Z3327,(R Z4104 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4134 u51 51),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u120 (R u96 Z1198 96) 120),Z2112,Z3388⟩,⟨(R u71 (R u70 Z345 70) 71),(R u96 Z1406 96),(R u46 Z2345 46),Z3820⟩,⟨Z625,Z1579,(R u52 (R u50 Z2554 50) 52),(R Z3945 u20 20)⟩,⟨Z929,Z1895,(R (R u120 (R Z2910 u116 116) 120) u128 128),(R Z4032 u20 20)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z1249 121),(R Z2193 u59 59),Z3501⟩,⟨Z421,Z1487,Z2404,Z3868⟩,⟨(R u7 Z700 7),(R u65 Z1670 65),(R Z2722 u61 61),(R Z3967 u51 51)⟩,⟨(R Z1002 u116 116),(R u7 Z1967 7),(R (R Z2998 u114 114) u124 124),Z4053⟩⟩,⟨⟨(R u6 Z257 6),(R Z1295 u58 58),(R u60 Z2233 60),Z3606⟩,⟨Z480,(R u96 Z1518 96),Z2427,(R Z3903 u76 76)⟩,⟨Z746,Z1746,(R u120 Z2783 120),Z3988⟩,⟨(R u6 Z1065 6),(R u71 Z2004 71),(R (R Z3236 u59 59) u64 64),Z4076⟩⟩,⟨⟨(R u71 Z302 71),(R Z1346 u59 59),(R u46 Z2283 46),Z3713⟩,⟨Z528,(R Z1558 u32 32),(R (R Z2487 u110 110) u128 128),Z3921⟩,⟨(R u65 Z832 65),(R Z1849 u116 116),(R u120 Z2839 120),Z4012⟩,⟨(R u7 Z1126 7),(R u57 Z2074 57),Z3337,(R Z4111 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4141 u51 51),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u120 (R u96 Z1207 96) 120),(R u46 Z2135 46),Z3425⟩,⟨(R u1 Z379 1),Z1430,Z2382,Z3833⟩,⟨(R u46 (R u6 Z642 6) 46),(R u96 Z1634 96),Z2632,Z3949⟩,⟨Z937,(R u6 Z1912 6),(R u57 Z2928 57),(R Z4037 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z1257 121),Z2214,Z3563⟩,⟨Z433,Z1499,Z2412,Z3876⟩,⟨(R u71 Z714 71),Z1687,(R Z2747 u125 125),Z3976⟩,⟨(R Z1027 u5 5),(R u7 Z1974 7),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4058⟩⟩,⟨⟨(R u70 Z273 70),Z1307,Z2250,Z3613⟩,⟨Z493,(R u96 Z1523 96),Z2432,Z3907⟩,⟨(R u96 Z775 96),Z1777,(R u120 Z2794 120),Z3994⟩,⟨(R u70 Z1086 70),(R u120 Z2040 120),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4081⟩⟩,⟨⟨(R u71 Z310 71),(R Z1370 u123 123),(R (R Z2326 u110 110) u125 125),Z3722⟩,⟨Z552,(R u96 Z1564 96),(R u57 (R u50 Z2497 50) 57),(R Z3927 u51 51)⟩,⟨Z840,Z1860,Z2844,(R Z4016 u76 76)⟩,⟨(R u71 Z1142 71),(R u57 Z2081 57),Z3352,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4153 u51 51),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1225 57),(R Z2165 u110 110),Z3443⟩,⟨(R u65 Z399 65),(R Z1454 u61 61),Z2387,Z3841⟩,⟨(R u70 Z661 70),(R (R u96 Z1638 96) u128 128),(R (R Z2642 u116 116) u123 123),Z3957⟩,⟨Z947,(R u70 Z1935 70),(R u121 Z2934 121),(R (R Z4042 u20 20) u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1263,(R Z2221 u123 123),Z3572⟩,⟨Z453,(R u96 Z1508 96),Z2416,Z3882⟩,⟨(R u71 Z723 71),(R Z1715 u36 36),Z2753,(R Z3980 u76 76)⟩,⟨Z1039,(R u71 Z1988 71),(R (R (R Z3207 u110 110) u125 125) u128 128),(R Z4065 u36 36)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1318,(R (R Z2272 u76 76) u124 124),Z3642⟩,⟨Z512,Z1534,(R u46 Z2439 46),Z3911⟩,⟨(R u1 Z798 1),Z1786,Z2821,Z3998⟩,⟨(R u70 Z1095 70),(R u120 Z2049 120),Z3318,Z4088⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1374 u123 123),(R u46 Z2332 46),Z3757⟩,⟨Z607,(R u96 Z1569 96),(R u121 Z2528 121),Z3935⟩,⟨Z873,Z1880,Z2850,(R Z4021 u76 76)⟩,⟨(R u71 Z1150 71),(R u121 Z2096 121),Z3375,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4130,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1158,(R u121 Z2106 121),Z3384⟩,⟨(R u71 (R u70 Z342 70) 71),(R u60 Z1391 60),(R u46 Z2341 46),Z3801⟩,⟨Z618,Z1575,(R u52 (R u50 Z2545 50) 52),Z3942⟩,⟨(R (R Z921 u20 20) u51 51),Z1889,(R (R u120 (R Z2907 u116 116) 120) u128 128),(R Z4027 u76 76)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4167,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u57 Z1234 57),Z2170,Z3472⟩,⟨(R u65 Z409 65),(R Z1480 u125 125),Z2396,Z3861⟩,⟨(R u70 Z676 70),(R u1 Z1653 1),Z2707,Z3962⟩,⟨(R Z999 u116 116),(R u70 Z1950 70),(R u121 Z2978 121),Z4049⟩⟩,⟨⟨(R Z189 u76 76),(R Z1292 u58 58),Z2227,Z3589⟩,⟨Z474,Z1513,Z2422,Z3900⟩,⟨(R u71 Z732 71),(R Z1742 u114 114),(R u50 Z2771 50),Z3985⟩,⟨(R Z1051 u69 69),(R u71 Z2000 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4071 u51 51)⟩⟩,⟨⟨(R u7 Z296 7),Z1334,(R u46 Z2277 46),Z3703⟩,⟨(R Z522 u76 76),Z1552,(R (R Z2484 u110 110) u128 128),Z3918⟩,⟨(R u65 Z824 65),Z1836,(R u120 Z2836 120),Z4005⟩,⟨Z1110,(R u57 Z2067 57),Z3328,(R Z4105 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4135,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 Z1200 96),Z2117,Z3390⟩,⟨Z368,(R u96 Z1412 96),(R u46 Z2346 46),Z3823⟩,⟨(R Z627 u69 69),Z1586,(R u52 (R u50 Z2557 50) 52),(R Z3946 u20 20)⟩,⟨Z931,(R Z1900 u69 69),(R (R u120 (R Z2911 u116 116) 120) u128 128),(R Z4033 u20 20)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z1251 121),(R Z2194 u59 59),Z3517⟩,⟨Z424,Z1488,Z2409,Z3873⟩,⟨(R u7 Z701 7),(R u65 Z1673 65),(R Z2725 u61 61),(R Z3968 u51 51)⟩,⟨(R Z1003 u116 116),(R u7 Z1968 7),(R (R u60 (R (R Z3075 u58 58) u59 59) 60) u64 64),Z4054⟩⟩,⟨⟨(R u6 Z258 6),Z1300,(R u60 Z2235 60),Z3608⟩,⟨Z481,(R u96 Z1519 96),Z2429,(R Z3904 u76 76)⟩,⟨(R Z760 u32 32),(R (R Z1769 u36 36) u51 51),Z2787,(R Z3991 u36 36)⟩,⟨(R u6 Z1067 6),Z2005,(R (R Z3237 u59 59) u61 61),(R Z4078 u36 36)⟩⟩,⟨⟨(R u71 Z303 71),(R Z1347 u59 59),Z2320,Z3716⟩,⟨Z530,(R u96 Z1561 96),Z2488,Z3922⟩,⟨(R u65 Z834 65),(R Z1850 u116 116),(R u120 Z2840 120),Z4013⟩,⟨(R u7 Z1127 7),(R u57 Z2076 57),Z3339,(R Z4112 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1216,(R Z2141 u58 58),Z3427⟩,⟨(R u1 Z383 1),(R Z1450 u61 61),Z2383,Z3835⟩,⟨(R u46 (R u6 Z648 6) 46),(R (R u96 Z1635 96) u128 128),Z2633,Z3951⟩,⟨Z939,(R u46 (R u6 Z1914 6) 46),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z4038 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z1258 121),(R Z2217 u123 123),Z3564⟩,⟨Z437,Z1500,Z2413,Z3877⟩,⟨(R u71 Z717 71),Z1693,(R Z2748 u125 125),Z3977⟩,⟨Z1032,(R u7 Z1976 7),Z3202,Z4061⟩⟩,⟨⟨(R u70 Z277 70),Z1312,Z2251,Z3620⟩,⟨Z495,Z1525,Z2433,Z3908⟩,⟨(R u96 Z781 96),Z1778,(R Z2804 u114 114),Z3995⟩,⟨(R u70 Z1089 70),(R u120 Z2043 120),(R (R Z3262 u123 123) u128 128),Z4082⟩⟩,⟨⟨(R u71 Z311 71),(R Z1371 u123 123),(R (R Z2327 u110 110) u125 125),Z3746⟩,⟨Z553,(R u96 Z1565 96),(R u57 Z2505 57),(R Z3928 u51 51)⟩,⟨Z845,Z1869,Z2845,(R Z4017 u76 76)⟩,⟨(R u71 Z1144 71),(R u57 Z2083 57),Z3353,(R Z4117 u51 51)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4156 u51 51),Z35,Z35⟩,(R u57 Z1226 57),(R Z2166 u110 110),Z3446⟩,⟨(R u65 Z402 65),(R Z1476 u125 125),Z2388,Z3854⟩,⟨(R u70 Z664 70),(R (R u96 Z1639 96) u128 128),(R (R Z2644 u116 116) u123 123),Z3958⟩,⟨Z978,(R u70 Z1938 70),(R u121 Z2942 121),(R Z4043 u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1269,(R Z2222 u123 123),Z3574⟩,⟨Z454,(R u96 Z1509 96),Z2418,Z3883⟩,⟨(R u71 Z726 71),Z1720,(R u50 Z2758 50),(R Z3981 u20 20)⟩,⟨Z1041,(R u71 Z1991 71),(R (R (R Z3208 u110 110) u125 125) u128 128),Z4066⟩⟩,⟨⟨(R u7 Z285 7),Z1319,(R (R Z2273 u76 76) u124 124),Z3651⟩,⟨Z513,Z1546,(R Z2460 u64 64),Z3912⟩,⟨(R u1 Z804 1),Z1789,(R (R Z2829 u51 51) u56 56),Z3999⟩,⟨(R u70 Z1100 70),(R u120 Z2051 120),Z3319,Z4089⟩⟩,⟨⟨Z315,Z1375,(R u46 Z2335 46),Z3760⟩,⟨Z609,(R u96 Z1570 96),(R u121 Z2529 121),Z3936⟩,⟨Z882,Z1881,Z2858,(R Z4022 u76 76)⟩,⟨(R u71 Z1152 71),(R u121 Z2098 121),Z3376,Z4123⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f yy_bank0 := spliceBase (depth:=6) (n:=217) (p:=yy_prog0) (a:=yy_delta0) baseGood baseGood yy_ready0
    have checked1 : Good4 f yy_bank1 := spliceBase (depth:=6) (n:=217) (p:=yy_prog1) (a:=yy_delta1) baseGood checked0 yy_ready1
    exact refute (finish_target 6 217 checked1 yy_prog2 yy_ready2)
  · have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
    have u56 := (R u120 Z2859 120)
    have good : Claims4 f s2456132 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1019,Z1786,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u71 Z303 71),(R Z3934 u60 60),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1226 57),(R u71 Z2004 71),Z2850⟩,⟨⟨Z537,Z4014,Z537,Z537⟩,(R u96 Z1406 96),Z2228,Z3328⟩,⟨⟨(R u96 Z781 96),Z4107,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1566 96),Z2413,Z3572⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3868,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1063 6),(R Z1849 u116 116),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z370 1),Z3956,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1270,(R u57 Z2074 57),(R u121 Z2932 121)⟩,⟨⟨Z610,Z4033,Z610,Z610⟩,(R Z1451 u61 61),(R Z2271 u76 76),Z3384⟩,⟨⟨Z847,Z4127,Z847,Z847⟩,(R u96 Z1625 96),Z2433,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3896,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1122 7),(R Z1900 u69 69),Z2761⟩,⟨⟨Z437,Z3976,Z437,Z437⟩,Z1317,Z2117,(R (R (R Z3100 u116 116) u123 123) u128 128)⟩,⟨⟨(R u70 Z667 70),Z4053,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1487,(R u46 Z2331 46),Z3436⟩,⟨⟨Z913,(R Z4155 u60 60),Z913,Z913⟩,(R u65 Z1670 65),(R Z2486 u128 128),Z3701⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3912,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1156 71),(R u7 Z1967 7),Z2823⟩,⟨⟨Z493,Z3994,Z493,Z493⟩,Z1365,(R Z2191 u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z720 71),(R Z4074 u60 60),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1522 96),Z2383,Z3505⟩,⟨Z947,(R Z1744 u114 114),(R u52 (R u50 Z2542 50) 52),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3820,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1032,Z1796,(R u52 (R u50 Z2650 50) 52)⟩,⟨⟨(R u71 Z311 71),Z3938,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1235 57),Z2038,(R u120 Z2895 120)⟩,⟨⟨Z550,(R Z4018 u76 76),Z550,Z550⟩,(R u96 Z1414 96),Z2238,Z3337⟩,⟨⟨(R u1 Z804 1),Z4112,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1571,Z2418,Z3578⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3876,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1076 6),Z1864,Z2739⟩,⟨⟨(R u1 Z386 1),Z3960,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1277,(R u57 Z2081 57),(R u121 Z2943 121)⟩,⟨⟨Z618,Z4038,Z618,Z618⟩,Z1462,(R Z2275 u76 76),Z3390⟩,⟨⟨(R u50 Z863 50),Z4132,(R u50 Z863 50),(R u50 Z863 50)⟩,(R (R u96 Z1635 96) u128 128),(R u46 Z2437 46),Z3632⟩⟩,⟨⟨⟨Z164,Z3900,Z164,Z164⟩,(R u7 Z1129 7),(R u6 Z1915 6),(R u120 Z2781 120)⟩,⟨⟨Z457,(R Z3980 u76 76),Z457,Z457⟩,Z1321,(R u46 Z2135 46),(R (R Z3104 u116 116) u128 128)⟩,⟨⟨(R Z682 u110 110),Z4058,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1500,(R u46 Z2337 46),Z3443⟩,⟨⟨Z924,Z4160,Z924,Z924⟩,(R u65 Z1682 65),(R u57 (R u50 Z2493 50) 57),Z3710⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3918,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u96 Z1191 96),(R u7 Z1976 7),(R u120 Z2834 120)⟩,⟨⟨Z512,Z3998,Z512,Z512⟩,(R Z1373 u123 123),(R Z2195 u59 59),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z727 71),Z4079,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1545,Z2390,Z3519⟩,⟨Z972,Z1754,(R u50 Z2548 50),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1039,(R u52 Z1802 52),Z2700⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3946,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1252 121),(R u120 Z2049 120),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z580,(R Z4023 u76 76),Z580,Z580⟩,Z1429,Z2252,Z3353⟩,⟨⟨(R u65 Z821 65),Z4117,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1576,Z2422,Z3589⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3880,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1093 70),Z1880,(R Z2748 u125 125)⟩,⟨⟨(R u65 Z405 65),Z3964,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1292 u58 58),(R u121 Z2096 121),(R u121 Z2975 121)⟩,⟨⟨(R Z627 u69 69),Z4043,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1471,(R u46 Z2283 46),Z3417⟩,⟨⟨Z882,Z4138,Z882,Z882⟩,(R (R u96 Z1639 96) u128 128),Z2466,Z3654⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3904 u76 76),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1142 71),(R u70 Z1935 70),Z2788⟩,⟨⟨(R Z473 u76 76),Z3984,(R Z473 u76 76),(R Z473 u76 76)⟩,Z1334,(R Z2165 u110 110),Z3202⟩,⟨⟨(R u7 Z697 7),Z4063,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1509 96),(R u46 Z2342 46),Z3470⟩,⟨⟨Z929,Z4167,Z929,Z929⟩,(R u50 Z1707 50),(R u57 Z2502 57),Z3716⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3922,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u96 Z1200 96),(R u71 Z1991 71),(R u120 Z2838 120)⟩,⟨⟨(R Z521 u76 76),Z4004,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1378,(R Z2217 u123 123),Z3318⟩,⟨⟨Z735,Z4084,Z735,Z735⟩,Z1552,Z2396,Z3540⟩,⟨(R Z1000 u116 116),Z1768,(R (R u50 Z2566 50) u58 58),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3841,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1048,Z1832,Z2713⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3950,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1260 121),Z2064,(R u57 Z2926 57)⟩,⟨⟨(R Z601 u5 5),(R (R Z4029 u60 60) u76 76),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1436,Z2260,Z3376⟩,⟨⟨(R u65 Z834 65),Z4122,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1616 96),Z2429,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3884,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1102 70),Z1889,Z2753⟩,⟨⟨Z421,Z3970,Z421,Z421⟩,Z1300,(R u121 Z2104 121),(R u121 Z2982 121)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z4048,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R Z1479 u125 125),(R (R Z2326 u110 110) u125 125),Z3427⟩,⟨⟨Z898,(R Z4144 u60 60),Z898,Z898⟩,(R u1 Z1650 1),(R (R Z2482 u110 110) u128 128),Z3665⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3908,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1150 71),(R u70 Z1947 70),Z2806⟩,⟨⟨Z480,Z3988,Z480,Z480⟩,(R Z1345 u59 59),(R Z2169 u110 110),(R (R (R Z3208 u110 110) u125 125) u128 128)⟩,⟨⟨(R u7 Z704 7),Z4068,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1513,(R u46 Z2348 46),Z3489⟩,⟨Z937,Z1721,(R u121 Z2529 121),Z3722⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3928,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1216,(R u71 Z1999 71),Z2843⟩,⟨⟨Z528,(R Z4010 u60 60),Z528,Z528⟩,(R (R Z1401 u32 32) u60 60),Z2223,Z3322⟩,⟨⟨(R Z763 u32 32),Z4102,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u96 Z1562 96),Z2409,Z3566⟩,⟨Z1004,Z1777,(R Z2620 u59 59),Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1022,Z1789,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u71 Z308 71),Z3935,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1229 57),Z2005,Z2858⟩,⟨⟨Z543,(R Z4015 u76 76),Z543,Z543⟩,(R u96 Z1408 96),Z2230,Z3331⟩,⟨⟨(R Z787 u76 76),Z4108,(R Z787 u76 76),(R Z787 u76 76)⟩,(R u96 Z1567 96),Z2414,Z3574⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,(R u6 Z1065 6),(R Z1850 u116 116),Z2729⟩,⟨⟨(R u1 Z373 1),Z3957,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1271,(R u57 Z2076 57),(R u121 Z2933 121)⟩,⟨⟨Z612,Z4034,Z612,Z612⟩,(R Z1453 u61 61),(R Z2272 u76 76),Z3385⟩,⟨⟨(R u50 Z854 50),(R Z4129 u60 60),(R u50 Z854 50),(R u50 Z854 50)⟩,(R u96 Z1627 96),Z2434,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3897,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1124 7),(R Z1901 u69 69),Z2762⟩,⟨⟨Z440,Z3977,Z440,Z440⟩,Z1318,(R u46 Z2122 46),(R (R Z3101 u123 123) u128 128)⟩,⟨⟨(R u70 Z670 70),Z4054,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1488,(R u46 Z2332 46),Z3437⟩,⟨⟨Z916,Z4156,Z916,Z916⟩,(R u65 Z1673 65),(R (R Z2487 u110 110) u128 128),Z3706⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3915,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1158,(R u7 Z1968 7),Z2824⟩,⟨⟨Z495,Z3995,Z495,Z495⟩,(R Z1370 u123 123),Z2192,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4075,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1523 96),Z2385,Z3509⟩,⟨Z950,Z1746,(R u52 (R u50 Z2544 50) 52),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1034,Z1797,(R u52 (R u50 Z2651 50) 52)⟩,⟨⟨(R u71 Z312 71),(R Z3943 u76 76),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1246 121),(R u120 Z2040 120),(R u120 Z2901 120)⟩,⟨⟨Z551,(R Z4020 u76 76),Z551,Z551⟩,Z1416,Z2241,Z3339⟩,⟨⟨(R u1 Z809 1),Z4113,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1572,Z2419,Z3579⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3877,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1086 70),Z1869,Z2742⟩,⟨⟨(R u65 Z396 65),Z3961,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1280,(R u57 Z2083 57),(R u121 Z2944 121)⟩,⟨⟨Z619,Z4039,Z619,Z619⟩,Z1465,Z2276,Z3412⟩,⟨⟨Z866,Z4134,Z866,Z866⟩,(R (R u96 Z1636 96) u128 128),(R u46 Z2439 46),Z3633⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3901,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u7 Z1130 7),(R u46 (R u6 Z1920 6) 46),(R u120 Z2782 120)⟩,⟨⟨Z466,Z3981,Z466,Z466⟩,Z1322,(R Z2141 u58 58),Z3158⟩,⟨⟨Z686,(R Z4060 u60 60),Z686,Z686⟩,(R Z1502 u32 32),(R u46 Z2339 46),Z3445⟩,⟨⟨Z925,Z4161,Z925,Z925⟩,Z1687,(R u57 (R u50 Z2496 50) 57),Z3712⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3919,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u96 Z1194 96),(R u7 Z1977 7),(R u120 Z2835 120)⟩,⟨⟨Z513,Z3999,Z513,Z513⟩,(R Z1374 u123 123),Z2201,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z729 71),Z4080,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1547,Z2392,Z3521⟩,⟨Z978,Z1757,(R u52 (R u50 Z2553 50) 52),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1041,Z1821,Z2704⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3947,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1255 121),(R u120 Z2051 120),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z583,(R Z4024 u76 76),Z583,Z583⟩,Z1430,Z2254,Z3372⟩,⟨⟨(R u65 Z824 65),Z4118,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1578,Z2424,Z3591⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3881,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1095 70),Z1883,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z408 65),Z3967,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1293 u58 58),(R u121 Z2098 121),(R u121 Z2976 121)⟩,⟨⟨(R Z628 u69 69),(R Z4045 u60 60),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1476 u125 125),(R Z2302 u61 61),Z3422⟩,⟨⟨(R Z894 u114 114),Z4139,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1640,Z2468,Z3656⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3905,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1144 71),(R u70 Z1938 70),(R u120 Z2793 120)⟩,⟨⟨Z474,Z3985,Z474,Z474⟩,Z1336,(R Z2166 u110 110),(R (R (R Z3205 u110 110) u125 125) u128 128)⟩,⟨⟨(R u7 Z700 7),Z4065,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1510 96),(R u46 Z2343 46),Z3472⟩,⟨Z931,(R u50 Z1710 50),(R u57 Z2505 57),Z3718⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3923,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u120 Z1202 120),(R u71 Z1993 71),(R u120 Z2839 120)⟩,⟨⟨(R Z522 u76 76),Z4005,(R Z522 u76 76),(R Z522 u76 76)⟩,Z1383,(R Z2219 u123 123),Z3319⟩,⟨⟨Z739,(R Z4087 u60 60),Z739,Z739⟩,Z1553,Z2399,Z3545⟩,⟨(R Z1001 u116 116),Z1769,Z2594,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1051 u69 69),Z1836,(R Z2721 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3951,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1261 121),(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨⟨(R Z602 u5 5),(R Z4030 u76 76),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1442,Z2261,Z3378⟩,⟨⟨(R u65 Z837 65),Z4123,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1618 96),Z2430,Z3602⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3885,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1103 70),Z1890,(R u50 Z2758 50)⟩,⟨⟨Z424,(R Z3973 u60 60),Z424,Z424⟩,Z1303,(R u121 Z2106 121),(R Z2998 u114 114)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z4049,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R Z1480 u125 125),(R (R Z2327 u110 110) u125 125),Z3432⟩,⟨⟨Z900,Z4145,Z900,Z900⟩,(R u1 Z1653 1),(R Z2483 u110 110),Z3670⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3909,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1152 71),(R u70 Z1950 70),Z2817⟩,⟨⟨Z481,Z3991,Z481,Z481⟩,(R Z1346 u59 59),Z2170,Z3211⟩,⟨⟨(R u7 Z706 7),Z4069,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1518 96),(R u46 Z2351 46),Z3500⟩,⟨Z939,Z1724,(R u121 Z2531 121),Z3724⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3929,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1220 57),(R u71 Z2000 71),Z2844⟩,⟨⟨Z530,Z4011,Z530,Z530⟩,(R u96 Z1402 96),Z2224,Z3323⟩,⟨⟨(R u96 Z768 96),Z4103,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1563 96),Z2410,Z3568⟩,⟨Z1008,Z1778,Z2633,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3806,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1025 u5 5),Z1794,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u71 Z309 71),Z3936,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1232 57),Z2016,(R u120 Z2888 120)⟩,⟨⟨Z548,(R Z4016 u76 76),Z548,Z548⟩,Z1410,Z2232,Z3333⟩,⟨⟨Z792,(R Z4110 u60 60),Z792,Z792⟩,(R u96 Z1569 96),Z2415,Z3575⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3874,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1067 6),(R Z1851 u116 116),Z2730⟩,⟨⟨(R u1 Z377 1),Z3958,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1272,(R u57 Z2078 57),(R u121 Z2934 121)⟩,⟨⟨Z613,Z4036,Z613,Z613⟩,(R Z1454 u61 61),(R Z2273 u76 76),Z3386⟩,⟨⟨Z856,Z4130,Z856,Z856⟩,(R u96 Z1630 96),Z2435,Z3620⟩⟩,⟨⟨⟨Z141,Z3898,Z141,Z141⟩,(R u7 Z1126 7),Z1905,(R u50 Z2770 50)⟩,⟨⟨Z443,Z3978,Z443,Z443⟩,Z1319,(R u46 Z2124 46),(R (R Z3102 u116 116) u123 123)⟩,⟨⟨(R u70 Z673 70),Z4055,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1490,(R u46 Z2333 46),Z3439⟩,⟨⟨Z919,Z4157,Z919,Z919⟩,(R u65 Z1676 65),Z2488,Z3707⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3916,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1164,(R u7 Z1971 7),(R Z2829 u56 56)⟩,⟨⟨Z496,Z3996,Z496,Z496⟩,(R Z1371 u123 123),(R Z2193 u59 59),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 Z723 71),Z4076,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1532,Z2387,Z3512⟩,⟨Z951,Z1748,(R u52 (R u50 Z2545 50) 52),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3830,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1035,Z1798,(R u52 Z2657 52)⟩,⟨⟨(R u71 Z313 71),(R Z3944 u76 76),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1249 121),(R u120 Z2043 120),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z552,(R Z4021 u76 76),Z552,Z552⟩,(R u96 Z1419 96),Z2250,Z3341⟩,⟨⟨(R u1 Z811 1),Z4114,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1573,Z2420,Z3581⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3878,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1089 70),(R Z1874 u5 5),Z2745⟩,⟨⟨(R u65 Z399 65),Z3962,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1290,Z2086,(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨Z622,Z4040,Z622,Z622⟩,Z1466,(R u46 Z2280 46),Z3413⟩,⟨⟨Z873,Z4135,Z873,Z873⟩,(R (R u96 Z1637 96) u128 128),(R u46 Z2448 46),Z3641⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3902,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1132,(R u46 (R u6 Z1923 6) 46),(R u120 Z2783 120)⟩,⟨⟨(R Z468 u76 76),Z3982,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1328,Z2158,(R u46 Z3178 46)⟩,⟨⟨(R u7 Z688 7),Z4061,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1505 u32 32),(R u46 Z2340 46),Z3446⟩,⟨⟨Z926,(R Z4165 u60 60),Z926,Z926⟩,Z1693,(R u57 (R u50 Z2497 50) 57),Z3713⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3920,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u120 Z1196 120),(R u7 Z1978 7),(R u120 Z2836 120)⟩,⟨⟨Z516,Z4000,Z516,Z516⟩,Z1375,Z2203,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u71 Z730 71),Z4081,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1549,Z2393,Z3522⟩,⟨Z998,Z1760,(R u52 (R u50 Z2554 50) 52),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1043,Z1826,Z2707⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3948,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1257 121),(R u120 Z2054 120),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z590,(R Z4026 u76 76),Z590,Z590⟩,Z1433,Z2255,Z3373⟩,⟨⟨(R u65 Z830 65),(R Z4120 u60 60),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1586,Z2425,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3882,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1097 70),Z1884,(R Z2751 u125 125)⟩,⟨⟨(R u65 Z409 65),Z3968,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1294 u58 58),(R u121 Z2100 121),(R u121 Z2978 121)⟩,⟨⟨Z633,Z4046,Z633,Z633⟩,(R Z1477 u125 125),(R (R Z2323 u110 110) u125 125),Z3424⟩,⟨⟨(R Z896 u114 114),Z4141,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u1 Z1647 1),Z2470,Z3661⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3906,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u71 Z1146 71),(R u70 Z1941 70),(R u120 Z2794 120)⟩,⟨⟨Z477,Z3986,Z477,Z477⟩,Z1339,Z2167,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u7 Z701 7),Z4066,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1511 96),(R u46 Z2345 46),Z3483⟩,⟨Z933,Z1715,(R u121 Z2525 121),Z3719⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3924,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u120 (R u96 Z1204 96) 120),(R u71 Z1994 71),(R u120 Z2840 120)⟩,⟨⟨(R Z524 u76 76),Z4006,(R Z524 u76 76),(R Z524 u76 76)⟩,Z1389,(R Z2220 u123 123),Z3320⟩,⟨⟨Z746,Z4088,Z746,Z746⟩,(R Z1555 u32 32),Z2401,Z3563⟩,⟨(R Z1002 u116 116),Z1774,(R u52 Z2600 52),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1053 u69 69),(R Z1846 u116 116),(R Z2722 u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3952,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1263,(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨⟨Z607,(R Z4031 u76 76),Z607,Z607⟩,Z1445,Z2263,Z3380⟩,⟨⟨Z840,Z4124,Z840,Z840⟩,(R u96 Z1619 96),Z2431,Z3606⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3886,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1110,Z1892,(R u50 Z2759 50)⟩,⟨⟨Z431,(R Z3974 u60 60),Z431,Z431⟩,Z1312,(R u121 Z2107 121),Z3094⟩,⟨⟨(R u70 Z661 70),Z4051,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1481,(R Z2328 u125 125),Z3433⟩,⟨⟨Z903,Z4146,Z903,Z903⟩,(R u1 Z1655 1),(R (R Z2484 u110 110) u128 128),Z3690⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3910,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1153 71),(R Z1952 u110 110),Z2820⟩,⟨⟨Z484,Z3992,Z484,Z484⟩,(R Z1348 u59 59),Z2185,Z3231⟩,⟨⟨(R u71 Z714 71),Z4071,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1519 96),(R u46 Z2354 46),Z3501⟩,⟨Z942,Z1730,(R u121 Z2532 121),Z3735⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3930,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1223 57),(R u71 Z2002 71),Z2845⟩,⟨⟨Z533,Z4012,Z533,Z533⟩,Z1403,Z2225,Z3324⟩,⟨⟨Z769,Z4104,Z769,Z769⟩,(R u96 Z1564 96),Z2411,Z3569⟩,⟨Z1009,Z1780,Z2639,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3809,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1027 u5 5),Z1795,(R Z2646 u123 123)⟩,⟨⟨(R u71 Z310 71),Z3937,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1234 57),(R Z2034 u56 56),(R u120 Z2889 120)⟩,⟨⟨Z549,(R Z4017 u76 76),Z549,Z549⟩,(R u96 Z1412 96),Z2236,Z3335⟩,⟨⟨(R u1 Z798 1),Z4111,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1570 96),Z2416,Z3577⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3875,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1074 6),Z1852,Z2733⟩,⟨⟨(R u1 Z379 1),Z3959,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1274,(R u57 Z2080 57),(R u121 Z2942 121)⟩,⟨⟨Z616,Z4037,Z616,Z616⟩,Z1459,(R Z2274 u76 76),Z3388⟩,⟨⟨(R u50 Z860 50),Z4131,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u96 Z1634 96),(R u46 Z2436 46),Z3629⟩⟩,⟨⟨⟨Z161,Z3899,Z161,Z161⟩,(R u7 Z1127 7),(R u6 Z1912 6),(R u50 Z2771 50)⟩,⟨⟨Z454,(R Z3979 u76 76),Z454,Z454⟩,Z1320,(R u46 Z2130 46),(R (R (R Z3103 u116 116) u123 123) u128 128)⟩,⟨⟨(R u70 Z676 70),Z4057,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1499,(R u46 Z2335 46),Z3441⟩,⟨⟨Z921,(R Z4159 u60 60),Z921,Z921⟩,(R u65 Z1679 65),(R u57 (R u50 Z2490 50) 57),Z3708⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3917,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1187 u32 32) u56 56),(R u7 Z1973 7),(R u120 Z2833 120)⟩,⟨⟨Z500,Z3997,Z500,Z500⟩,(R Z1372 u123 123),(R Z2194 u59 59),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z726 71),Z4078,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1534,Z2388,Z3517⟩,⟨(R u52 Z955 52),Z1751,(R u50 Z2547 50),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1037,Z1799,(R u52 (R u50 Z2663 50) 52)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3945,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1251 121),(R u120 Z2045 120),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z553,(R Z4022 u76 76),Z553,Z553⟩,Z1428,Z2251,Z3351⟩,⟨⟨Z814,Z4115,Z814,Z814⟩,Z1575,Z2421,Z3586⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3879,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1091 70),Z1879,(R Z2747 u125 125)⟩,⟨⟨(R u65 Z403 65),Z3963,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1291 u58 58),(R u121 Z2093 121),(R u121 Z2973 121)⟩,⟨⟨Z625,Z4042,Z625,Z625⟩,Z1468,(R u46 Z2281 46),Z3415⟩,⟨⟨Z876,(R Z4137 u60 60),Z876,Z876⟩,(R (R u96 Z1638 96) u128 128),(R Z2460 u64 64),Z3651⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3903 u76 76),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1139 71),(R u46 (R u6 Z1925 6) 46),Z2787⟩,⟨⟨(R Z469 u76 76),Z3983,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1330,(R Z2164 u110 110),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4062,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1508 96),(R u46 Z2341 46),Z3469⟩,⟨⟨Z928,(R Z4166 u60 60),Z928,Z928⟩,(R u50 Z1701 50),(R u57 Z2499 57),Z3715⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3921,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u120 (R u96 Z1198 96) 120),(R u71 Z1988 71),(R u120 Z2837 120)⟩,⟨⟨Z519,Z4003,Z519,Z519⟩,Z1377,Z2214,Z3317⟩,⟨⟨(R u71 Z732 71),Z4082,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1550,Z2394,Z3524⟩,⟨(R Z999 u116 116),Z1763,(R u52 (R u50 Z2557 50) 52),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1045,Z1830,Z2710⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3949,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1258 121),Z2059,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z596,(R Z4027 u76 76),Z596,Z596⟩,Z1434,Z2257,Z3375⟩,⟨⟨(R u65 Z832 65),Z4121,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1614 96),Z2427,Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3883,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1100 70),Z1886,(R Z2752 u125 125)⟩,⟨⟨Z417,Z3969,Z417,Z417⟩,(R Z1295 u58 58),(R u121 Z2102 121),(R u121 Z2979 121)⟩,⟨⟨(R u6 Z638 6),Z4047,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1478 u125 125),(R (R Z2325 u110 110) u125 125),Z3425⟩,⟨⟨(R Z897 u114 114),Z4142,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u1 Z1649 1),Z2479,Z3663⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3907,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1148 71),(R u70 Z1944 70),(R Z2804 u114 114)⟩,⟨⟨Z478,Z3987,Z478,Z478⟩,(R Z1344 u59 59),(R Z2168 u110 110),(R (R (R Z3207 u110 110) u125 125) u128 128)⟩,⟨⟨(R u7 Z703 7),Z4067,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1512,(R u46 Z2346 46),Z3486⟩,⟨Z935,Z1720,(R u121 Z2528 121),Z3721⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3927,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u120 (R u96 Z1207 96) 120),(R u71 Z1997 71),(R u120 Z2841 120)⟩,⟨⟨(R Z525 u76 76),(R Z4009 u60 60),(R Z525 u76 76),(R Z525 u76 76)⟩,(R (R Z1400 u32 32) u60 60),(R Z2222 u123 123),Z3321⟩,⟨⟨(R Z760 u32 32),Z4089,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1561 96),Z2404,Z3564⟩,⟨(R Z1003 u116 116),Z1775,(R u52 Z2601 52),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1057,(R Z1848 u116 116),(R Z2725 u61 61)⟩,⟨⟨Z368,Z3955,Z368,Z368⟩,Z1269,(R u57 Z2072 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z609,Z4032,Z609,Z609⟩,(R Z1450 u61 61),Z2266,Z3382⟩,⟨⟨Z845,Z4126,Z845,Z845⟩,(R u96 Z1624 96),Z2432,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3895,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1120 7),Z1895,(R u50 Z2760 50)⟩,⟨⟨Z433,Z3975,Z433,Z433⟩,Z1316,(R u121 Z2109 121),(R (R (R Z3099 u116 116) u123 123) u128 128)⟩,⟨⟨(R u70 Z664 70),Z4052,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1486,(R u46 Z2330 46),Z3434⟩,⟨⟨Z907,Z4153,Z907,Z907⟩,Z1661,(R (R Z2485 u110 110) u128 128),Z3697⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3911,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1155 71),Z1958,Z2821⟩,⟨⟨Z490,Z3993,Z490,Z490⟩,Z1356,Z2188,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4072,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1520 96),Z2382,Z3503⟩,⟨Z945,(R Z1742 u114 114),(R Z2537 u114 114),Z3739⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3933 u60 60),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1225 57),(R u71 Z2003 71),Z2849⟩,⟨⟨Z534,Z4013,Z534,Z534⟩,Z1405,Z2227,Z3327⟩,⟨⟨(R u96 Z775 96),Z4105,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1565 96),Z2412,Z3570⟩,⟨Z1013,Z1784,(R (R Z2641 u116 116) u123 123),Z3801⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
    have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
    have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
    exact refute (finish_target 6 217 checked2 prog3 ready3)
