import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2475983 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3473791) (lf 286725) (lf 286725)) (lf 7315234859) (lf 58829979607107) (lf 69826438324271)) (node (node (lf 1433735) (lf 11275477032) (lf 1433735) (lf 1433735)) (lf 33538661834789) (lf 5839167571) (lf 25502253116)) (node (node (lf 32437673631771) (lf 131953878499386) (lf 32437673631771) (lf 32437673631771)) (lf 11584834534455804051498) (lf 6241820749) (lf 3522851)) (node (lf 810742502000967812) (lf 6644359235) (lf 131407277777063) (lf 3359063))) (node (node (node (lf 1089541) (lf 12483338298) (lf 1089541) (lf 1089541)) (lf 8707709976289488486564) (lf 6241787981) (lf 140203773485231)) (node (node (lf 5570207763) (lf 15436226662) (lf 5570207763) (lf 5570207763)) (lf 1499191) (lf 6241820693) (lf 17249067257)) (node (node (lf 6241361941) (lf 136353669906516) (lf 6241361941) (lf 6241361941)) (lf 12685107357) (lf 69825364418591) (lf 3211569)) (node (lf 100617059377319) (lf 117111478853827) (lf 1117024664621465800) (lf 3375461))) (node (node (node (lf 1630343) (lf 16644087928) (lf 1630343) (lf 1630343)) (lf 16040452267) (lf 6376005711) (lf 132507192074449)) (node (node (lf 14295408787) (lf 126455112319016) (lf 14295408787) (lf 14295408787)) (lf 1515577) (lf 47834326425623) (lf 3350935)) (node (node (lf 10671579287) (lf 139653412798566) (lf 10671579287) (lf 10671579287)) (lf 12819325103) (lf 17248805085) (lf 3277113)) (node (lf 10920688686960707141640) (lf 118210990497987) (lf 7584194667) (lf 3285391))) (node (node (node (lf 1417373) (lf 14228185172) (lf 1417373) (lf 1417373)) (lf 132503030833321) (lf 16040845519) (lf 203416228479026)) (node (node (lf 12282224791) (lf 102266795671606) (lf 12282224791) (lf 12282224791)) (lf 16711622839) (lf 52233044189211) (lf 3211535)) (node (lf 11476983971) (lf 12819308721) (lf 7181459491) (lf 3227973)) (node (lf 1400875) (lf 5436416069) (lf 131957302050988) (lf 3449251)))) (node (node (node (node (lf 548899) (lf 1089543) (lf 548899) (lf 548899)) (lf 7315234853) (lf 129206509478091) (lf 110621361574202983892762670)) (node (node (lf 1695919) (lf 12215001142) (lf 1695919) (lf 1695919)) (lf 33538930286613) (lf 6107619411) (lf 208914457788476)) (node (node (lf 50031738707987) (lf 117661166649416) (lf 50031738707987) (lf 50031738707987)) (lf 855787295844155546) (lf 14832853197) (lf 3211559)) (node (lf 56627600613411) (lf 13624713411) (lf 1071984270166769830) (lf 3342681))) (node (node (node (lf 565253) (lf 14228168788) (lf 565253) (lf 565253)) (lf 4228259887) (lf 14027432139) (lf 8855513644349823500462)) (node (node (lf 82814444134824463330082835) (lf 16107315312) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 34638441930775) (lf 14765695172) (lf 2105599)) (node (node (lf 14832345237) (lf 128657222615126) (lf 14832345237) (lf 14832345237)) (lf 851282596235411612) (lf 17114587355) (lf 3375413)) (node (lf 127005338427555) (lf 954873085387358340) (lf 1117024664621220008) (lf 3506533))) (node (node (node (lf 237585) (lf 1187847) (lf 237585) (lf 237585)) (lf 8781505959783715651750) (lf 7449731147) (lf 141303419347153)) (node (node (lf 14295670933) (lf 139649252048936) (lf 14295670933) (lf 14295670933)) (lf 66524279119913) (lf 14899929238) (lf 3514795)) (node (node (lf 14966841503) (lf 136355548954736) (lf 14966841503) (lf 14966841503)) (lf 12819292319) (lf 14899970256) (lf 3506491)) (node (lf 101716168335525) (lf 127008023060679) (lf 7315742797) (lf 3441009))) (node (node (node (lf 253969) (lf 14630838362) (lf 253969) (lf 253969)) (lf 3691421747) (lf 62127843418185) (lf 17181909176)) (node (node (lf 118208171532435) (lf 119858981978166) (lf 118208171532435) (lf 118208171532435)) (lf 12416622761) (lf 12765570287955625000986) (lf 3326223)) (node (lf 2751766563) (lf 17248526513) (lf 195720318304324) (lf 3457353)) (node (lf 10994520702001000833058) (lf 128107132035271) (lf 62129856929895) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 1187973) (lf 1597573) (lf 1597573)) (lf 12684992683) (lf 1053955576194228418) (lf 132507192090799)) (node (node (lf 270353) (lf 13422960712) (lf 270353) (lf 270353)) (lf 11363446580124630417428) (lf 6107586579) (lf 210015244632126)) (node (node (lf 102815008776339) (lf 131954818023496) (lf 102815008776339) (lf 102815008776339)) (lf 4094124085) (lf 995415378645057692) (lf 3424553)) (node (lf 56628540137507) (lf 4899512387) (lf 132506789404841) (lf 3490139))) (node (node (node (lf 1613957) (lf 14630821978) (lf 1613957) (lf 1613957)) (lf 7449468967) (lf 14832771277) (lf 62129856946225)) (node (node (lf 1220629) (lf 17046839422) (lf 1220629) (lf 1220629)) (lf 11437260579666835849238) (lf 120960574849172) (lf 2105585)) (node (node (lf 6375612447) (lf 126458467762266) (lf 6375612447) (lf 6375612447)) (lf 69823216705591) (lf 14967038111) (lf 3506485)) (node (lf 8486285992611741450374) (lf 56629748359235) (lf 59930565173291) (lf 3424615))) (node (node (node (lf 630813) (lf 12080021511) (lf 630813) (lf 630813)) (lf 11215841098488869093392) (lf 14027448523) (lf 9445818464107210014896)) (node (node (lf 30238650327059) (lf 116560312827956) (lf 30238650327059) (lf 30238650327059)) (lf 101717107974313) (lf 5839167561) (lf 3211529)) (node (lf 2885984291) (lf 105015911309487) (lf 17181671632) (lf 3277117)) (node (lf 128104984289445) (lf 7896134315035445444742) (lf 7584194605) (lf 3391859))) (node (node (node (lf 647175) (lf 15704580202) (lf 647175) (lf 647175)) (lf 3959873587) (lf 132505178595533) (lf 2089179)) (node (node (lf 10134659209) (lf 136351656640566) (lf 10134659209) (lf 10134659209)) (lf 2039993) (lf 14967087323) (lf 3277077)) (node (lf 3557105701) (lf 140750240579760) (lf 195720318058532) (lf 3293515)) (node (lf 129205167055019) (lf 936859236700815496) (lf 69826572574823) (lf 3441021)))) (node (node (node (node (lf 1335443) (lf 12080685108) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 5167996997) (lf 140203907735759)) (node (node (lf 1450129) (lf 14362484822) (lf 1450129) (lf 1450129)) (lf 103366442524820) (lf 51132995625029) (lf 17249067231)) (node (node (lf 1946378261) (lf 119860995244116) (lf 1946378261) (lf 1946378261)) (lf 4094074909) (lf 52232909938719) (lf 3195179)) (node (lf 88859811120685952352403462) (lf 5704851525) (lf 136905372803273) (lf 3277151))) (node (node (node (lf 581639) (lf 15704563818) (lf 581639) (lf 581639)) (lf 12819243183) (lf 15906611405) (lf 1657386792527724592)) (node (node (lf 46732801187861) (lf 109962437656616) (lf 46732801187861) (lf 46732801187861)) (lf 104465954168982) (lf 6376054855) (lf 3219847)) (node (node (lf 4228112407) (lf 139652607492186) (lf 4228112407) (lf 4228112407)) (lf 69823216672799) (lf 140202699579599) (lf 3424567)) (node (lf 31338833174565) (lf 56630687948871) (lf 13355938164705535279146) (lf 3359083))) (node (node (node (lf 1417361) (lf 12482723847) (lf 1417361) (lf 1417361)) (lf 11879702697) (lf 13893198023) (lf 9445818463007429755056)) (node (node (lf 10256777044239291965446) (lf 128654940913716) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 1515703) (lf 189121772027976) (lf 3260685)) (node (lf 6644129827) (lf 140200551833759) (lf 811043) (lf 3350935)) (node (lf 8560118009301034123428) (lf 44535120453701) (lf 892973) (lf 3252619))) (node (node (node (lf 1302673) (lf 16644104312) (lf 1302673) (lf 1302673)) (lf 3959840787) (lf 14027432137) (lf 1794235)) (node (node (lf 12349259924) (lf 117660227125306) (lf 12349259924) (lf 12349259924)) (lf 34638710399003) (lf 6241869909) (lf 3244315)) (node (lf 99517145063587) (lf 4765294659) (lf 1612349146651181094) (lf 3342673)) (node (lf 1053944579064430763) (lf 1663051) (lf 69826572574767) (lf 3359103))))) (node (node (node (node (node (lf 286727) (lf 3506559) (lf 286727) (lf 286727)) (lf 3288703013) (lf 12175256455500821782594) (lf 69826438291535)) (node (node (lf 1695879) (lf 12080021521) (lf 1695879) (lf 1695879)) (lf 33538661834773) (lf 6107603027) (lf 25502122044)) (node (node (lf 50029725442067) (lf 136351925076026) (lf 50029725442067) (lf 50029725442067)) (lf 11584834534455804051482) (lf 6241820701) (lf 3178789)) (node (lf 810742502202318980) (lf 5570650179) (lf 130857454854342) (lf 3424599))) (node (node (node (lf 73733) (lf 13422362629) (lf 73733) (lf 73733)) (lf 1433647) (lf 6241755205) (lf 140203773452495)) (node (node (lf 1812127763) (lf 15704342545) (lf 1812127763) (lf 1812127763)) (lf 34638441930803) (lf 5704818709) (lf 17249067257)) (node (node (lf 6241624093) (lf 139652204838996) (lf 6241624093) (lf 6241624093)) (lf 103916399665309) (lf 12913148743045081579550) (lf 3244337)) (node (lf 127005338443943) (lf 117111747289283) (lf 1117024664621465768) (lf 3391845))) (node (node (node (lf 9740205138888510980100) (lf 17046683653) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12819226791) (lf 7449747535) (lf 132507191877809)) (node (node (lf 117110136283283) (lf 128654135607336) (lf 117110136283283) (lf 117110136283283)) (lf 31339772813353) (lf 12617996332616565440534) (lf 3416479)) (node (node (lf 12819095707) (lf 131957099724906) (lf 12819095707) (lf 12819095707)) (lf 12819325087) (lf 17248805073) (lf 3359035)) (node (lf 10920724715757726105608) (lf 127007083520195) (lf 7584194667) (lf 3309935))) (node (node (node (lf 1679517) (lf 14362001415) (lf 1679517) (lf 1679517)) (lf 16174686381) (lf 8781650092566125297862) (lf 2039929)) (node (node (lf 14429708439) (lf 109963377180726) (lf 14429708439) (lf 14429708439)) (lf 12416622761) (lf 51133398278171) (lf 3244303)) (node (lf 93469629776035) (lf 17248542905) (lf 7315677253) (lf 3342661)) (node (lf 58827831877675) (lf 44535120437257) (lf 130307833036972) (lf 3473785)))) (node (node (node (node (lf 9518817198302440767492) (lf 139269) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315365933) (lf 129206375243971) (lf 132507192090855)) (node (node (lf 927837191354318982) (lf 12482723857) (lf 927837191354318982) (lf 927837191354318982)) (lf 31339638464533) (lf 5839151171) (lf 2089087)) (node (node (lf 10404224882845128286226) (lf 119860189937736) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1548349) (lf 14832853149) (lf 3227943)) (node (lf 30239724216359) (lf 13624729795) (lf 130857387475110) (lf 3359067))) (node (node (node (lf 1122437) (lf 14362001413) (lf 1122437) (lf 1122437)) (lf 7449485359) (lf 13758980293) (lf 9372026984762365821102)) (node (node (lf 10134659219) (lf 16643981329) (lf 10134659219) (lf 10134659219)) (lf 11437260579666835947558) (lf 120960574849172) (lf 17249018097)) (node (node (lf 14832607389) (lf 131955757547606) (lf 14832607389) (lf 14832607389)) (lf 1564735) (lf 14967070879) (lf 3391797)) (node (lf 127005875298467) (lf 954875284410613892) (lf 1925227) (lf 3539301))) (node (node (node (lf 368657) (lf 1187975) (lf 368657) (lf 368657)) (lf 1450033) (lf 6375989319) (lf 141303419314385)) (node (node (lf 117110136348821) (lf 100067638165556) (lf 117110136348821) (lf 117110136348821)) (lf 1405154423445291048) (lf 14430027926) (lf 3547567)) (node (node (lf 999903581552459926) (lf 139654083887216) (lf 999903581552459926) (lf 999903581552459926)) (lf 17114325175) (lf 17181688028) (lf 3522875)) (node (lf 128104447402149) (lf 127007486173379) (lf 7315742765) (lf 3457393))) (node (node (node (lf 385041) (lf 15435874311) (lf 385041) (lf 385041)) (lf 3959857203) (lf 12396576851988690042896) (lf 16712007864)) (node (node (lf 118209782145171) (lf 126456051843126) (lf 118209782145171) (lf 118209782145171)) (lf 16711622837) (lf 12765570287955624935450) (lf 3473683)) (node (lf 3557072931) (lf 104466222612656) (lf 195720318304292) (lf 3162443)) (node (lf 10994736874783114616866) (lf 128107132035269) (lf 69826572574827) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 11274616837) (lf 1204359) (lf 1204359)) (lf 15906218155) (lf 1053962173398221003) (lf 140203907735783)) (node (node (lf 401425) (lf 14227767313) (lf 401425) (lf 401425)) (lf 11363464594523139899412) (lf 1744981) (lf 210015244501054)) (node (node (lf 837756402579759250) (lf 136352864600136) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094124077) (lf 1826911) (lf 3457321)) (node (lf 56628540203047) (lf 5167947843) (lf 136904835915977) (lf 3178845))) (node (node (node (lf 73735) (lf 15435874309) (lf 73735) (lf 73735)) (lf 7449600047) (lf 15906513101) (lf 1657386792662171728)) (node (node (lf 29139004465171) (lf 98967321215016) (lf 29139004465171) (lf 29139004465171)) (lf 11437260579116744491030) (lf 1761367) (lf 3162371)) (node (node (lf 2080595991) (lf 128657491050586) (lf 2080595991) (lf 2080595991)) (lf 69823216705583) (lf 17114587343) (lf 3522869)) (node (lf 8486322024707295297670) (lf 56630151028807) (lf 61030076801067) (lf 3457383))) (node (node (node (lf 630829) (lf 12080701492) (lf 630829) (lf 630829)) (lf 11216124826914795126800) (lf 14027448519) (lf 8892402629997261095088)) (node (node (lf 47832446984211) (lf 117659824472116) (lf 47832446984211) (lf 47832446984211)) (lf 12416639157) (lf 8120885333) (lf 3178765)) (node (lf 3422855203) (lf 105015911309471) (lf 843875) (lf 3162431)) (node (lf 128105521160357) (lf 8486430125394151096454) (lf 7584194637) (lf 3424627))) (node (node (node (lf 385055) (lf 16107044871) (lf 385055) (lf 385055)) (lf 3691405347) (lf 14027448521) (lf 2089147)) (node (node (lf 12416376981) (lf 139650191573046) (lf 12416376981) (lf 12416376981)) (lf 16711622825) (lf 14967070875) (lf 3227927)) (node (lf 3557138469) (lf 140750240546992) (lf 1892455) (lf 3342667)) (node (lf 129205167022243) (lf 1044945627757707400) (lf 62129856897103) (lf 3473789)))) (node (node (node (node (lf 1597587) (lf 12214255621) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 6241755211) (lf 140203907735727)) (node (node (lf 1712273) (lf 14630469649) (lf 1712273) (lf 1712273)) (lf 101167217803412) (lf 51132995624981) (lf 141304358756543)) (node (node (lf 4093878299) (lf 126458065109076) (lf 4093878299) (lf 4093878299)) (lf 11658617006051033448476) (lf 69825364451407) (lf 3244331)) (node (lf 96218610196643) (lf 5704884293) (lf 136905372803241) (lf 3318163))) (node (node (node (lf 1122439) (lf 16107044869) (lf 1122439) (lf 1122439)) (lf 16040468655) (lf 1695823) (lf 141303419363565)) (node (node (lf 10182981046450943836164) (lf 116559507521576) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 101167352037526) (lf 6376054807) (lf 3227907)) (node (node (lf 6375596055) (lf 128658296356966) (lf 6375596055) (lf 6375596055)) (lf 11732412989545260630046) (lf 140202699579551) (lf 3473719)) (node (lf 31339370061861) (lf 98530627489893313900199942) (lf 13355938164155175485482) (lf 3391851))) (node (node (node (lf 1679505) (lf 13422362631) (lf 1679505) (lf 1679505)) (lf 132503030849705) (lf 16040714443) (lf 811091)) (node (node (lf 10671546515) (lf 131953475846196) (lf 10671546515) (lf 10671546515)) (lf 16711622839) (lf 189124053745748) (lf 3293453)) (node (lf 87650737709102135901454371) (lf 9371806279240076607646) (lf 7181492323) (lf 3547567)) (node (lf 8560118005452542083208) (lf 4899528773) (lf 132507057873101) (lf 3375481))) (node (node (node (lf 1433745) (lf 17046683655) (lf 1433745) (lf 1433745)) (lf 1482805) (lf 16174948557) (lf 139653681987770)) (node (node (lf 101165137297544) (lf 119859250413626) (lf 101165137297544) (lf 101165137297544)) (lf 33539064487979) (lf 51133398294557) (lf 3277083)) (node (lf 99517413499043) (lf 5033730115) (lf 1612345298024710182) (lf 3391829)) (node (lf 1417261) (lf 50033081294923) (lf 69826438324327) (lf 3383707))))) (node (node (node (node (node (lf 286739) (lf 3539327) (lf 286739) (lf 286739)) (lf 4094042157) (lf 12175328513094859710530) (lf 69826438291503)) (node (node (lf 1433759) (lf 12080783412) (lf 1433759) (lf 1433759)) (lf 29140480991253) (lf 5704933443) (lf 208914457788476)) (node (node (lf 50031738724379) (lf 139650460008506) (lf 50031738724379) (lf 50031738724379)) (lf 11584825526706189451290) (lf 12839352759550854397980) (lf 3195173)) (node (lf 1368103) (lf 6644392003) (lf 130857454854310) (lf 3490135))) (node (node (node (lf 172037) (lf 13422862408) (lf 172037) (lf 172037)) (lf 3288719403) (lf 7315497029) (lf 9372026984762366017742)) (node (node (lf 5570224147) (lf 15704662122) (lf 5570224147) (lf 5570224147)) (lf 31339772796967) (lf 12544200348022960848916) (lf 17249067249)) (node (node (lf 10537361557) (lf 119861129461846) (lf 10537361557) (lf 10537361557)) (lf 12685058221) (lf 14967070935) (lf 3309873)) (node (lf 127005875314855) (lf 117111747322053) (lf 1080992019110232232) (lf 3424613))) (node (node (node (lf 13490266249) (lf 17046741118) (lf 13490266249) (lf 13490266249)) (lf 16040452263) (lf 5302214727) (lf 141303419347177)) (node (node (lf 12147990677) (lf 131952670539816) (lf 12147990677) (lf 12147990677)) (lf 66524279136309) (lf 122609976533143) (lf 3449251)) (node (node (lf 12819095703) (lf 136355146301546) (lf 12819095703) (lf 12819095703)) (lf 17114325179) (lf 17248788689) (lf 3391803)) (node (lf 10920724719606218145800) (lf 118211393167559) (lf 62129722712141) (lf 3375473))) (node (node (node (lf 1679533) (lf 14362402902) (lf 1679533) (lf 1679533)) (lf 16174686377) (lf 1712209) (lf 25233924152)) (node (node (lf 14429905047) (lf 116560447045686) (lf 14429905047) (lf 14429905047)) (lf 1515701) (lf 52232909905947) (lf 3260687)) (node (lf 1351717) (lf 17248542897) (lf 7315677221) (lf 3211591)) (node (lf 58827831894059) (lf 12101424440460528091144) (lf 131957301805228) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 1187845) (lf 1204357) (lf 1204357)) (lf 11879686315) (lf 129206509461699) (lf 140203907735787)) (node (node (lf 1187857) (lf 12483436602) (lf 1187857) (lf 1187857)) (lf 11363464596172608782372) (lf 5839151123) (lf 69826438225983)) (node (node (lf 10404368998033204142098) (lf 126457259802696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33539064504365) (lf 14832804045) (lf 3309863)) (node (lf 56628003282983) (lf 111063963566275) (lf 136905372803303) (lf 3391835))) (node (node (node (lf 1220741) (lf 14362386518) (lf 1220741) (lf 1220741)) (lf 4228243499) (lf 14832738507) (lf 9372022478413690945710)) (node (node (lf 10403094675) (lf 16644186232) (lf 10403094675) (lf 10403094675)) (lf 11437260579666835947542) (lf 14765695124) (lf 17249018097)) (node (node (lf 1302559) (lf 136353804124246) (lf 1302559) (lf 1302559)) (lf 34638576148527) (lf 14967038159) (lf 3424565)) (node (lf 127005875364007) (lf 954875284611965060) (lf 61030211084363) (lf 3359079))) (node (node (node (lf 630801) (lf 11274616839) (lf 630801) (lf 630801)) (lf 62125695688745) (lf 7449731143) (lf 132506789224625)) (node (node (lf 7822230220957683957892) (lf 102266661453876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1405189058262908968) (lf 122060220711062) (lf 3383707)) (node (node (lf 1297054836638056464) (lf 139654620758136) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 17114325167) (lf 140752388325584) (lf 3178813)) (node (lf 128104984289447) (lf 127008023044291) (lf 925805) (lf 3482023))) (node (node (node (lf 647185) (lf 15436144742) (lf 647185) (lf 647185)) (lf 3557187619) (lf 114912858317001) (lf 140754200363192)) (node (node (lf 118209782210711) (lf 128655075131446) (lf 118209782210711) (lf 118209782210711)) (lf 1515689) (lf 12765561280206010400794) (lf 3490067)) (node (lf 29140078370853) (lf 1153025970829459632) (lf 195719646969892) (lf 3195211)) (node (lf 129204227498147) (lf 128106595131529) (lf 62129856929871) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 11275378728) (lf 1335431) (lf 1335431)) (lf 11879686309) (lf 1053962173263995074) (lf 132507192058063)) (node (node (lf 663569) (lf 14228267092) (lf 663569) (lf 663569)) (lf 103915996881045) (lf 5704933445) (lf 1720444884026638398)) (node (node (lf 981871590655615122) (lf 139651399532616) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094124061) (lf 52232909938767) (lf 3522857)) (node (lf 88858040197222780681601030) (lf 5704818755) (lf 136904835915945) (lf 3195229))) (node (node (node (lf 188423) (lf 15436128358) (lf 188423) (lf 188423)) (lf 11879702699) (lf 14832738501) (lf 1657386792662171696)) (node (node (lf 46731190509587) (lf 100066832859176) (lf 46731190509587) (lf 46731190509587)) (lf 105015642742935) (lf 6376054867) (lf 3187075)) (node (node (lf 4228112411) (lf 131956025983066) (lf 4228112411) (lf 4228112411)) (lf 69823216705567) (lf 17114587295) (lf 3359031)) (node (lf 1384489) (lf 56630687899719) (lf 13355938164705535475786) (lf 3506535))) (node (node (node (lf 9887797121271134814212) (lf 12214255623) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11216124826914660876304) (lf 14966989007) (lf 9445818464107209818288)) (node (node (lf 10256632915856606773254) (lf 119858847760436) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 136901614297269) (lf 8120885321) (lf 3195149)) (node (lf 2886000675) (lf 140200551866551) (lf 876643) (lf 3277119)) (node (lf 128104447385737) (lf 8486466157489704943750) (lf 7584194605) (lf 3473779))) (node (node (node (lf 647199) (lf 16107233392) (lf 647199) (lf 647199)) (lf 3691405331) (lf 132505178595529) (lf 1925339)) (node (node (lf 101165137297544) (lf 109963645616186) (lf 101165137297544) (lf 101165137297544)) (lf 1531963) (lf 999920078253801626) (lf 3277079)) (node (lf 88253503491431971867082756) (lf 140750106329264) (lf 61029808136231) (lf 3178833)) (node (lf 837765199746654370) (lf 1044949476249747592) (lf 62129856897071) (lf 3506557)))) (node (node (node (node (lf 1597603) (lf 12214902838) (lf 1597603) (lf 1597603)) (lf 15906218149) (lf 7315497035) (lf 131407411994831)) (node (node (lf 1543675923) (lf 14630920282) (lf 1543675923) (lf 1543675923)) (lf 103366241058964) (lf 46734814781461) (lf 140203773386943)) (node (node (lf 6241361947) (lf 128657088397396) (lf 6241361947) (lf 6241361947)) (lf 12685107381) (lf 69825364451359) (lf 3309867)) (node (lf 100616656707747) (lf 97926090784102505085681668) (lf 132506789159081) (lf 3342687))) (node (node (node (lf 1237127) (lf 16107217008) (lf 1237127) (lf 1237127)) (lf 11745452199) (lf 5436465227) (lf 132507192107217)) (node (node (lf 10182981059645553156100) (lf 117659019165736) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 855785096552431766) (lf 52232641470535) (lf 3293443)) (node (node (lf 6375858207) (lf 131956831289446) (lf 6375858207) (lf 6375858207)) (lf 11732696719070832476190) (lf 9371950412022486253726) (lf 3522871)) (node (lf 26940786647049) (lf 98531217785703672605851654) (lf 1071986469458493610) (lf 3441003))) (node (node (node (lf 1286277) (lf 13422878792) (lf 1286277) (lf 1286277)) (lf 16174686383) (lf 14966972615) (lf 811059)) (node (node (lf 12282159251) (lf 136351522422836) (lf 12282159251) (lf 12282159251)) (lf 12416639145) (lf 189124053729352) (lf 3326221)) (node (lf 11208532131) (lf 12819341489) (lf 6913024067) (lf 3178821)) (node (lf 8560118009301034123400) (lf 40136939708425) (lf 132507057873069) (lf 3408249))) (node (node (node (lf 1695889) (lf 17046757502) (lf 1695889) (lf 1695889)) (lf 33538930286643) (lf 16174948553) (lf 7315628093)) (node (node (lf 12349259912) (lf 126456320278586) (lf 12349259912) (lf 12349259912)) (lf 34638576115755) (lf 6241869901) (lf 3408159)) (node (lf 99517413531813) (lf 5033746499) (lf 1612349146650951718) (lf 3424597)) (node (lf 3020251173) (lf 58829979623499) (lf 61030076833871) (lf 3408255))))) (node (node (node (node (node (lf 548883) (lf 1105925) (lf 548883) (lf 548883)) (lf 4094009381) (lf 113813212455107) (lf 110620845065368920025317422)) (node (node (lf 1695903) (lf 12214255633) (lf 1695903) (lf 1695903)) (lf 33538930286629) (lf 5704933395) (lf 208914457788476)) (node (node (lf 50031738740763) (lf 116561655005256) (lf 50031738740763) (lf 50031738740763)) (lf 11584834533905444192282) (lf 14832853205) (lf 3227941)) (node (lf 30239321546787) (lf 13356277955) (lf 127558852591782) (lf 3227993))) (node (node (node (lf 303109) (lf 14227767301) (lf 303109) (lf 303109)) (lf 3288719399) (lf 7315628109) (lf 9372026984762366017710)) (node (node (lf 5570256915) (lf 16107044881) (lf 5570256915) (lf 5570256915)) (lf 34638441930791) (lf 121510330671253) (lf 17249067249)) (node (node (lf 12684861589) (lf 126458199326806) (lf 12684861589) (lf 12684861589)) (lf 12685058205) (lf 14967070927) (lf 3326257)) (node (lf 100617059360931) (lf 918844288368394372) (lf 1117020816129196200) (lf 3457381))) (node (node (node (lf 7379454313395251101828) (lf 139271) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040583343) (lf 6375989323) (lf 132507057856721)) (node (node (lf 14295474325) (lf 136350717116456) (lf 14295474325) (lf 14295474325)) (lf 66524279136297) (lf 14899929286) (lf 3482023)) (node (node (lf 14966579351) (lf 139653681234026) (lf 14966579351) (lf 14966579351)) (lf 12819292335) (lf 140752388325584) (lf 3440955)) (node (lf 10920724719606218129416) (lf 127007486189767) (lf 893035) (lf 3408241))) (node (node (node (lf 918828892453732484) (lf 14630469639) (lf 918828892453732484) (lf 918828892453732484)) (lf 8855234388183685070992) (lf 62127843434569) (lf 17181909224)) (node (node (lf 100615985488019) (lf 117659958689846) (lf 100615985488019) (lf 100615985488019)) (lf 16711622837) (lf 12765570287955625001034) (lf 3293455)) (node (lf 29139809902627) (lf 17248526521) (lf 7315431461) (lf 3227975)) (node (lf 58827831861283) (lf 128106595147973) (lf 1957999) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 1089553) (lf 1335429) (lf 1335429)) (lf 11611234469) (lf 981897982156300482) (lf 132507192090831)) (node (node (lf 139273) (lf 13422362641) (lf 139273) (lf 139273)) (lf 11363464596172608782356) (lf 6107586627) (lf 210015244632158)) (node (node (lf 102815008792731) (lf 128656283091016) (lf 102815008792731) (lf 102815008792731)) (lf 33539064504349) (lf 14832803997) (lf 3408169)) (node (lf 56628540153895) (lf 1613893) (lf 132506789404873) (lf 3440987))) (node (node (node (lf 1351813) (lf 14630469637) (lf 1351813) (lf 1351813)) (lf 4228243495) (lf 14027432133) (lf 1974385)) (node (node (lf 10403111059) (lf 17046683665) (lf 10403111059) (lf 10403111059)) (lf 11437233557518980268054) (lf 14295793812) (lf 2105593)) (node (node (lf 4228128799) (lf 139652339056726) (lf 4228128799) (lf 4228128799)) (lf 34638576148511) (lf 17114587351) (lf 3473717)) (node (lf 6715398561535624495238) (lf 1630279) (lf 61030211084331) (lf 3408231))) (node (node (node (lf 368669) (lf 11275395112) (lf 368669) (lf 368669)) (lf 62125695672361) (lf 7449862223) (lf 9445818464107210014928)) (node (node (lf 1237015) (lf 109963242962996) (lf 1237015) (lf 1237015)) (lf 12416639157) (lf 122060220711062) (lf 3178761)) (node (lf 2617548835) (lf 17114325151) (lf 17181688016) (lf 3195197)) (node (lf 128105521160359) (lf 127008023109831) (lf 7584194637) (lf 3359091))) (node (node (node (lf 253959) (lf 15704342535) (lf 253959) (lf 253959)) (lf 3557187603) (lf 14027448525) (lf 2089195)) (node (node (lf 7896026205551422750854) (lf 131953610063926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16711622825) (lf 12765570287405265141786) (lf 3227925)) (node (lf 3020234789) (lf 140750240579768) (lf 1603340847549022244) (lf 3244363)) (node (lf 129204361715875) (lf 1044949476249747652) (lf 62129856929839) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 12080021509) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 1679437) (lf 132507192058031)) (node (node (lf 1187977) (lf 14362001425) (lf 1187977) (lf 1187977)) (lf 103366442524836) (lf 5704933397) (lf 1720444884026638398)) (node (node (lf 1286173) (lf 117661971955796) (lf 1286173) (lf 1286173)) (lf 4094074925) (lf 69825364451415) (lf 3162411)) (node (lf 88859811084653856798556166) (lf 5167980613) (lf 128108608430249) (lf 3277149))) (node (node (node (lf 319495) (lf 15704342533) (lf 319495) (lf 319495)) (lf 11879702695) (lf 15906480325) (lf 1657386792661942320)) (node (node (lf 46732801122323) (lf 102265856147496) (lf 46732801122323) (lf 46732801122323)) (lf 104465954168998) (lf 5839151175) (lf 3195139)) (node (node (lf 6375596059) (lf 136354072559706) (lf 6375596059) (lf 6375596059)) (lf 69823216672815) (lf 122610245099727) (lf 3408183)) (node (lf 26940786663461) (lf 56630687883331) (lf 13355938164705535475754) (lf 3539303))) (node (node (node (lf 1286289) (lf 12214919222) (lf 1286289) (lf 1286289)) (lf 11879702701) (lf 16040730831) (lf 9445818464106941382832)) (node (node (lf 10256777031044682629126) (lf 126455917625396) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12416639145) (lf 8120868937) (lf 3244301)) (node (lf 6644097059) (lf 140200551833775) (lf 811075) (lf 3309887)) (node (lf 6789194545579406164104) (lf 1646665) (lf 893005) (lf 3539315))) (node (node (node (lf 9961593105864873607174) (lf 16643981319) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959840803) (lf 16174948559) (lf 1925307)) (node (node (lf 10067542152) (lf 116560715481146) (lf 10067542152) (lf 10067542152)) (lf 34638710399019) (lf 1810525) (lf 3195163)) (node (lf 95119098552483) (lf 1597507) (lf 1612349146651181126) (lf 3211601)) (node (lf 1053937981860438178) (lf 1044949476249731208) (lf 69826572574799) (lf 3539325)))) (node (node (node (node (lf 873787397950718084) (lf 12482723845) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906349229) (lf 5436448837) (lf 131407411994799)) (node (node (lf 1812111379) (lf 15435874321) (lf 1812111379) (lf 1812111379)) (lf 846777897163456660) (lf 6241820741) (lf 1153061708313116862)) (node (node (lf 4093878293) (lf 131955623329876) (lf 4093878293) (lf 4093878293)) (lf 12685107373) (lf 69825364418639) (lf 3178801)) (node (lf 127004935774371) (lf 112713432342723) (lf 136904835670185) (lf 3514795))) (node (node (node (lf 1368199) (lf 16643981317) (lf 1368199) (lf 1368199)) (lf 12819226795) (lf 5436465223) (lf 141303419363561)) (node (node (lf 12147925139) (lf 119858042454056) (lf 12147925139) (lf 12147925139)) (lf 104465886920854) (lf 52232641470487) (lf 3326211)) (node (node (lf 86441664369572614550798358) (lf 136354877866086) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819325111) (lf 14967087313) (lf 3178809)) (node (lf 10920724719606218145828) (lf 113812943986883) (lf 1941613) (lf 3457387))) (node (node (node (lf 1679493) (lf 14227767303) (lf 1679493) (lf 1679493)) (lf 11879686313) (lf 16040714439) (lf 679987)) (node (node (lf 14429642899) (lf 139650057355316) (lf 14429642899) (lf 14429642899)) (lf 136901614297257) (lf 1794139) (lf 3162383)) (node (lf 11476967587) (lf 17248542909) (lf 7181459523) (lf 3195205)) (node (lf 8560118009301034107016) (lf 5436416071) (lf 131957302051020) (lf 3424633))) (node (node (node (lf 1302663) (lf 11274616849) (lf 1302663) (lf 1302663)) (lf 31339638579237) (lf 8855378520966094717072) (lf 25502253148)) (node (node (lf 12349243528) (lf 128655343566906) (lf 12349243528) (lf 12349243528)) (lf 34638576115739) (lf 6241869853) (lf 3211553)) (node (lf 774711505958748292) (lf 5570617411) (lf 131407277777095) (lf 3490133)) (node (lf 4094009387) (lf 58829979639883) (lf 69826438324303) (lf 3441023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x253e47184d511cd 0x132a4a8c0c9095d 0xb7407e495381ca 0x25560d0808b012e) (w 0x19fc4abc6c50fe1 0x256e370807692b3 0x1dc35b87e90dc1 0x6440c9895d8016)) (q (w 0x25861e484c692bf 0x1cd24b1c3310d21 0xaac3ed89658ff6 0x1acc3f386d292cf) (w 0x25ae005896980aa 0x15e2359c6b30015 0x1ae436a496d8bd2 0x1b844b8c05512df))) (q (q (w 0x2c0b989688dc3 0x2dc35b800a92d3 0x63c15549738d72 0x1e9e36387a692eb) (w 0x2c414849778ad2 0x25ee3e687b292f3 0x1e8c4bec7ef0fb9 0x26062aa85ba92ff)) (q (w 0x1ee24c1c2470115 0x26163f587b98ff6 0x261e2aa85c70b69 0x16da4c4c6150115) (w 0x260a4c5c5550b82 0x155c005445f88be 0x198235cc6b90d6e 0xc9403349838906)))) (q (q (q (w 0x263e06184ac931b 0x15b24c8c5530ad5 0x1fec3d649938732 0x9ac188828c932b) (w 0x26663558666932f 0x153a4bec97d0e55 0x1d9a4cdc6a90a5e 0x267637187678fb2)) (q (w 0x1ffa4cfc3c90b0d 0xf2426549a18fc2 0x269616d86689347 0x269e01380250521) (w 0xd4404549a984d6 0xafc406880706a6 0x1d0e366874286a7 0x1f8a385c7d90e15))) (q (q (w 0x154c2b649ab8f9a 0x1f7436187a3135b 0x26c61d98576935f 0x26ce3ef87e10f91) (w 0x26543ed49b58c6e 0x26e63fd87f8936f 0x1cba4ddc6910fb6 0xa442b689bd8f4e)) (q (w 0x1fbc3bd49bf8aa6 0x1b26364877e8ef7 0x1f743f7872b0521 0x270634988428eff) (w 0xdd2399c6cb0e65 0x26ac38949c384ca 0x271629784c89357 0xae24e3c47d0a9d))))) (q (q (q (q (w 0x1b0c3d749c9859e 0x273628986929397 0x199a4e7c5310991 0x1fbc3f649d18d5e) (w 0x7da4eac7dd13a7 0x1b1c38949d782be 0x276e4bd857a93b3 0x1fe436687c50c69)) (q (w 0x277e132837293bb 0x26424f0c5f70d1d 0x1fa437b49e38b9a 0x1a4c22786908def) (w 0x279e3ef866493cb 0x1f6c33249e98d8a 0x27b63fc86cd13d7 0x1b143ef49ef8d22))) (q (q (w 0x14341d284a893e3 0x27d61e484cc93e7 0x1a424fbc5990ccd 0x17c44dd49a19342) (w 0x1fbc3d149bb8cca 0x27ee29284c893f3 0x144c4fec9ed0d1d 0x28063f7872a93ff)) (q (w 0x19a23bfc77f0cc9 0x110c3474a0385ce 0xb5616a8668940b 0x22a503c58d0ccd) (w 0xf242c14a098486 0x28364fc870e9417 0xae2507c1a50b09 0x17c42bc4a11867e)))) (q (q (q (w 0x154c2bd4a138aa6 0x15da50bc3b5142b 0x286e2f88a198aa6 0x272250ec9570e59) (w 0x9c4d64a1f8696 0x1e842b64a218052 0x70a511c7f90d9a 0x26e43d04a25830a)) (q (w 0x1c463f08710944f 0x1c52514c6030d1d 0x1eb450a46cb8d96 0xa4238ac9eb0d9a) (w 0x173433f4a2b84d2 0x28be5108832945b 0x1ba2518c3110605 0x1e74360c0770d82))) (q (q (w 0x1e7618e82968dd3 0x277a519c2e31385 0x11045024a3585c6 0x28de2e68680940b) (w 0x28e62ad83b50aed 0x1d523a7c7e90e9d 0x1dc19d86e50f82 0x28ee4ca87a08eab)) (q (w 0x1e0251ec2eb0cd5 0x1f843c147818ff6 0x2906357883e947f 0x206a521c2f10cd1) (w 0x2916134881f1422 0x290641f8a411485 0x19fc523c9b90fd5 0x292e3ee86649493)))))) (q (q (q (q (q (w 0x6142c54a4d8d86 0x2936526872a949f 0xb7440d82690efd 0x6141a9881a94a3) (w 0x26a40e18269103e 0x1b1c39587130522 0x19943ee87e30d86 0x33c01380250046)) (q (w 0xd544e043539482 0x61440d82bf0656 0x26a40e18269103e 0x1fe439587130522) (w 0x1f8c36686c30d8e 0x8c33287db0fba 0x29040678027004a 0x207e30a858286ab))) (q (q (w 0x25561a389550579 0x270616080cf01f9 0x14b4529c3c50999 0x1da63e6876894ab) (w 0x3f252bc19b03b5 0x2966067804505d2 0x9c01282c114a1 0x26a45224a519482)) (q (w 0x294407e49a98522 0x1140678a59102e 0x9c01289a8948b 0x32407c49a9819e) (w 0x296617480cf14a3 0x290452c84d7104d 0x290252cca451046 0x1cac36187dd0cca)))) (q (q (q (w 0x296440b82ed1352 0x14c44aa808a9353 0x206c26584c908ba 0x205c17689a9058a) (w 0x33c406880714b2 0x135441549559482 0x29144118a4112aa 0x1b1c3f1866492ab)) (q (w 0x29160e189a98e26 0x204c0138023031e 0x289252cca4112aa 0x1f8c36382bb0e26) (w 0x8c52c86651036 0x204c52080cf004e 0x185c4c446c792aa 0x205c16986c68e27))) (q (q (w 0xf1452c83531036 0x33c4d184cb1066 0x22a1a9c9551026 0x27241a4834714aa) (w 0xb1c164881b102e 0x33c406880706a6 0xd4e4aa88131482 0xb941aac355102d)) (q (w 0x270426480fd0a26 0x201c0108353008e 0x255440980cf101a 0x134c528882686a7) (w 0xd4c4158a41019e 0x12ec1aa86c785ca 0x255440983531056 0xd561e3858286a7))))) (q (q (q (q (w 0xd4c16486c7102d 0xd4e52089551026 0x23ca363c2ed01f9 0x9a413588e10ce6) (w 0x255630b8656900f 0x178a4c4c4350755 0xf3c40f49c18872 0x289616b82b6903f)) (q (w 0x296630b81a90b09 0x296e16b81a503b9 0x1fac36687f912c5 0x10ac1d54a5d8d06) (w 0x1f9c3b54a5f8712 0x10041fe896a8ed7 0x13a427381050212 0x1f0a530c1e303ce))) (q (q (w 0x1dc30386e70f36 0x15a44ac87a48c0f 0x29961a5837294c7 0x171c33f4a679112) (w 0x1ace35a86b294d3 0x1f7a35ac3990ad1 0x1b4c02a495992b2 0x2641628a668da7)) (q (w 0x29ae13482ac94cf 0x1ada370c6e100ed 0x17042b446b78fd2 0x1a02537c55514db) (w 0xe6c2b44a718b8e 0x15ea539c5550b92 0xc2c5384a75831e 0x122c3594a77853a)))) (q (q (q (w 0x29ee1cb856894f3 0x1e9253ec5fb0af1 0x29fe343895792ae 0x29c2540c1b70c69) (w 0x17ec2bb4a8392ae 0x2a1e3d0856a950b 0x15aa544c5550ad5 0x2a2e3ee86c30f46)) (q (w 0x1a3a546c1ab0b15 0x134c4564a8f8bd6 0x2a4e26888909523 0x2ac07782d51521) (w 0xb5644c80791096 0x3fa54ac4d31131 0xb5454a88ad05d6 0x19cc44642d5812e))) (q (q (w 0x2ac17880fe952b 0x25c03c884b01de 0xb8406680fe952f 0x15c4088a9701ba) (w 0x22542a082d5012e 0xb5644a88991522 0xfc254bc1710521 0x1344448859307aa)) (q (w 0x212c02d88110756 0x226404d809700fa 0xfdc5494a99912a 0x25c02d88110756) (w 0x6c54c88950136 0x204417580f7019a 0xb5444c809700ae 0x2a6618586829527))))))) (q (q (q (q (q (q (w 0x25c16a8a9301f9 0xb5644a88991522 0x2a4636687cf0cc1 0x2a4e2a981910af1) (w 0x16c02b85250a21 0x39407e42d585aa 0x3f254dc0970582 0x25c54ec0e505b2)) (q (w 0x2a863f087b0953f 0x1f8439c4aa38ffe 0x15e44e587d0954b 0x15e24e5c18f0cc2) (w 0x267403b4aa7831e 0x2aa62df8568933b 0x1ec436287ff0d1d 0x2ab61c783f09557))) (q (q (w 0x15da557c1711321 0x28b2558c5e90ab6 0x71a559c6c30fda 0x19dc4524ab58d96) (w 0x22842df8aae956f 0x264333858d0caa 0x27a43f846678136 0x199255cc68313d3)) (q (w 0x291c3474abb92b2 0x1a0a55fc67f157b 0x32407f4ac1948e 0xb0416288851587) (w 0x1fec3e24ac5812e 0x18cc564c7f9158f 0x29d62a98a749597 0x256633285cd12b1)))) (q (q (q (w 0x19fc2f385bf0ca9 0x1b0c3fc87ed0d1e 0x19943ed87dd0d9a 0x22a2566c09b0132) (w 0x2b365668acf92b2 0x13dc16082f1115a 0x150429788b10a26 0x13dc5628acc95a3)) (q (w 0x14bc45882d50a26 0x2a7e2a08a9f1112 0x2b4454f86691159 0x141c29e4a9f8a82) (w 0x2a7c16a807d00f2 0x163c2a988a0959b 0x1b0c3f6867e95a3 0x2b4426a889095a7))) (q (q (w 0x2b4604d80990cae 0x1834450855b1149 0x2a52568cad10c26 0x2b443e7866104e2) (w 0xb641b947cf8912 0x2b4604c834b152b 0x1b343e785291139 0x19cc19447cf8fd6)) (q (w 0x26402c805706e2 0xbbc333888095ab 0x1f3c36288ad0f4a 0xc441ba86870fe2) (w 0x195444683290b7e 0x221456a869d068a 0x26c04c805900ae 0x2202333cad11112))))) (q (q (q (q (w 0x135416388910b3a 0x63c50b46c58cca 0x166445088811122 0x1b14456858d0b36) (w 0x1b3436187ad0fba 0x16fc34287eb0fda 0x1a7418586570caa 0x199c172837306ea)) (q (w 0x26c04c8ad11112 0x1b343f5867e8ccf 0x13dc33346858f5a 0x15045668a9f1132) (w 0xb042a08a668ccf 0xdaa34ecacd0cca 0xb04533869b1532 0x1fb456684f70132))) (q (q (w 0x221434e87dd0d86 0x1a7618886828d37 0x13dc34d8667159d 0x32417280fe8ccf) (w 0x199c361c0970d37 0x1a8c52142d585aa 0x2b3416a88ad0ccf 0x1a8e3f8868285ab)) (q (w 0x2562362c5cd0ad1 0x26142db46cd89ee 0x261605884ae8f9f 0x195250bc5c30cfd) (w 0x1b8c03b4a678bce 0x2a661da8a188dc7 0x131a54fc7cd0f95 0xcac15b4acd879a)))) (q (q (q (w 0x2b1454d8888959f 0x223655b888c9537 0x256455bc6b11151 0xb5427b809b0a9e) (w 0x2b5635788ac95a3 0xb5404d854f15a2 0x145c35488b095a3 0x129c1f883af0986)) (q (w 0x224407e80ff019e 0xb0404b848909aa 0x19fc3f887e10f06 0x22a427b889d0b9a) (w 0x26c2a78ad10d62 0x2a6c44c478385aa 0x153c56a8ad10f06 0x2a5a3c1c2d50136))) (q (q (w 0x1e0c2884a9784d2 0x132202bc05700b6 0x2acc3d7478385aa 0x5e40eb81850afa) (w 0x37c44883c1003e 0x2254440888509ae 0xb0456282c7058a 0x25c408884b0cca)) (q (w 0x20462f883af0132 0x1fb450b86751149 0x222440887dd0fde 0x212e354854e9023) (w 0x204445882d50136 0x15c16a84f7098e 0x135c44a47838f06 0x22444448959158a)))))) (q (q (q (q (q (w 0x1e0c45084c70792 0x13223c1c2d509ee 0xb543c1881181ca 0x154c2e686b48f07) (w 0x2ace2e686329537 0x2ada39ec75b0e79 0x26c2a747838f06 0x1e0e3c182d515a3)) (q (w 0x226256bc5e71431 0x1a1450d47838f06 0x1abc2a746858b9a 0x1e0c456809b15b3) (w 0x1ab4501478385aa 0x2b763568a0695b7 0x225256fc7e10f49 0x1e942b483990a0e))) (q (q (w 0x13dc33f87f10fc2 0x22442e0855500ae 0x27442c685931152 0x2b4c3e34ae1914a) (w 0x19d402b4ad38c66 0x1f843be4ae195c2 0x13dc1da86848efb 0x228445888a90f06)) (q (w 0x1e942b44ae395c2 0x1fc41f887e1071e 0x1734342867f075e 0x22a457188910aa6) (w 0x13dc35086ab1162 0x2b84450809b012e 0x2b8616a809b0a9e 0x1bd2571c26b0519)))) (q (q (q (w 0x1dc06a86e50f82 0x141c269889481ab 0x22b402bc78300ae 0xc425846f595c2) (w 0x28ec2b44ae1805a 0xe242084a3b8aee 0x2b964de828c8823 0x1b7a4bbc9770fa9)) (q (w 0x155449d46df8fce 0x2b945574ae78aa6 0x25dc4c14ae982e2 0x9a447049778732) (w 0xc4257498384d6 0x186c32b4aeb805a 0xfc504425b84b6 0x1f463e886609413))) (q (q (w 0x2bb649c867311f5 0x2bbe33886791209 0x2bc61a480e10571 0x2bce1b3835f056d) (w 0x258a57ac97d0519 0x14843494af79596 0x6ac15f4af98672 0x9c4198830295f7)) (q (w 0x2bfe0d282b695fb 0x15ac2b885570739 0xb1419f88e49603 0x177c03285e09607) (w 0x234418e836a8bbf 0x1f1a2f0c2c1058a 0x18d4582c68113a6 0x2c262a98578960f))))) (q (q (q (q (w 0x2c2e358847d0cad 0x332586c4891231 0xdac587c31d0642 0xefc23983f5039a) (w 0x2bc400f80ff0116 0x135448380dd008a 0x225441480e5122e 0x6740d08a1110c2)) (q (w 0x19b2588c2d7056e 0x1abc3364b138b3e 0x7341b94b158b3e 0xb5c15b86af0cda) (w 0x2b1e56387ac962f 0x2c465888b171241 0x75a58bc30b0d01 0x15ac31a81650496))) (q (q (w 0x1fbc3fd87a30f8a 0xfc258cc7af0f5a 0x18cc1c78b1b88ca 0x1f343d287cb0ad2) (w 0x1a3c3ff88010fc2 0x2c6450d83af0972 0x135448380450b9a 0x154c2f88921122e)) (q (w 0x2c7e358891e963b 0x1b1a590c4d5120d 0xebc58d4b23808a 0x15a450d8633071e) (w 0x1f343d287b10f96 0x154c3ff88010fc2 0x66c58c4b1b8be2 0xf0450d808b003e)))) (q (q (q (w 0x144c26383af078a 0x11406f8b1b0d1e 0x2c662f8855301c6 0x594125818503ad) (w 0x1ecc2b586350af2 0x1fbc3e687a30f96 0x2c6e2a987dd0fc6 0x225441485cd1631)) (q (w 0x248c48b8b1990c2 0x1eb42bc4b258ce6 0x1e8448e87fb0bf6 0x297c324856d0b7a) (w 0x9141f983f5071e 0x7c0d983c1047a 0x7740b2818502ba 0x247c132859d03be))) (q (q (w 0x20a402280df164a 0x154c2b9891710c2 0x1eb633989231622 0x1a3c592c513098d) (w 0xc741b74b27875e 0x199416288d11653 0x2c4447285cd1636 0x5740c04b2b8be2)) (q (w 0x77c0ee831d063e 0x247c132859d06da 0x248441480451656 0x1eb43398923162a) (w 0x92c185836c8f5b 0x2c562e686350d02 0x76c0b2897901fd 0x1cac39a82af030a)))))))) (q (q (q (q (q (q (q (w 0x1f743ed87ef0ff6 0x1cae162866504d2 0x1f6431b872304a1 0xe741f8876108ca) (w 0x5942b6838f06f2 0x6140c983af03ae 0x1f2c3d98a131436 0x1f342e785d10f46)) (q (w 0x1f743f18b1b0fde 0x17c42a983d7036a 0x1e8e02280fc8e6b 0x1e8a3d9c6731245) (w 0x144c34747a38f5a 0x25e633b891c8f5b 0x17ec3474b1b8b82 0x2cb623c85489657))) (q (q (w 0x131c07184550115 0x7741fa81a30996 0x22542cb83c9008a 0x245c3d1891b10c2) (w 0x22c22a84c6965f 0x225402280e307ea 0x246c2cb83c910c2 0x2cbc12c89170f46)) (q (w 0x1e8c48d83c90996 0x179c2c147a3922e 0x178439a8664965f 0x23944498827008a) (w 0x247c2cb891b1622 0x1cd62cf89210b3a 0x1cd4598c6a91245 0x2cc42598b1c8e6b)))) (q (q (q (w 0x246c48f8735039a 0x1e8c2cb859f0b3a 0x1cd60558b0e839b 0x20a402280ff06d6) (w 0xc2433b81f6961f 0x1e72598c019015e 0x2cce184867713ae 0x2394335872b1241)) (q (w 0x234402281cd019e 0x2cc407781411666 0x21843d184b31622 0x2c3c12c825f06d2) (w 0x1cae5238680839b 0x18e20e6c1cd1645 0x57c0c044438886 0x3fc39a836e8f47))) (q (q (w 0x2c8c0e680451052 0x1cd63f4875e839b 0x1d7e11482270555 0x1c82587c7d90ec1) (w 0x25be128805512de 0x2cc606783af0999 0x73235bc6b70015 0x17ac4bc41cd85da)) (q (w 0x2a3c5238a1692f3 0x2c1658286329667 0x286a59ac2ef0cd1 0x1e943d8856907b2) (w 0x1abc59a4b378fc2 0x2ce62cd866c966b 0x195a59dc3e10c65 0x1a0259ec6510866))))) (q (q (q (q (w 0x1fb451b4b3f8b86 0x17844f44b418fde 0x23941b5830b0d02 0x178633b891d0b86) (w 0x23443f082c513cd 0x74431a879d0f92 0x24742e185e10496 0x2c4447289790cee)) (q (w 0x2cd435489231242 0x18d4102825083a3 0x135448b49e78d02 0x1543cd86da9687) (w 0x444074814a8db7 0x67c045801f0a62 0x16141e783cd0346 0x179c2f8891b0b06))) (q (q (w 0x3a643088951052 0x13241e780e30115 0x144c509891b098e 0x1994348868f054e) (w 0x1fec3d887df0ff2 0x18d43e487c50fc2 0x22542f0824b04b2 0x248458888e510c2)) (q (w 0x1aa44918b3501d2 0x284a074c5cd03a2 0x1fe43328691054e 0x1f843fd87b10fbe) (w 0xa3a088c7c90f8a 0x3a45a1414b8242 0x2cd449081cd120e 0x8c415540e985da)))) (q (q (q (w 0xc6434141cd8466 0x3a60748b1e83a3 0x1b7c03b45e19652 0x1ece4bc87b28dbf) (w 0x1fbc3f680e91629 0x1f8c3e687cb0fba 0x178446882c50cca 0x2c444728b351242)) (q (w 0x277c48f45e18f66 0x19a074c0e90bc2 0x3a22f0c5db0bba 0x122448b40e985da) (w 0x1eee3f787ba8f67 0x1cb23fcc5171231 0x11407f472d8fc2 0x1efe3e687be9623))) (q (q (w 0x75458e8b1901f9 0xd14491879d0396 0x246c35780e906c6 0x234416289ee8397) (w 0xcfc472832b0396 0x248c2f886af1242 0x72e48d80e9068a 0x6140eac04503b9)) (q (w 0x72c4d087b11426 0x17c41b183650656 0x3a41a28923123e 0x2cdc31941cb9236) (w 0x173434881110ffe 0x247c2f881cb120e 0x23941a289230656 0x1abc49080e9067e)))))) (q (q (q (q (q (w 0xfd20e5c91b0aa6 0x1ac40e54365808a 0x9a4143875e8397 0x1d8418d89e71602) (w 0x1fa43ec87510e42 0x1b6436a86d70f82 0x48c31a820500aa 0x1b562e6867f0d02)) (q (w 0x1b543b0c4210c65 0x1ce43f687cb0cfe 0x1f843f787cd0f4a 0x1a443ff87fd1002) (w 0xf5c1e38597165e 0x17340da8893104e 0xd144bc89228dab 0x14b42a4473981d2))) (q (q (w 0x135427b8465122e 0x1fb43e5867f0c66 0x1ff440087ef0f9a 0x1b5448387390d22) (w 0x22c19582f50b9a 0x218444a83410686 0xcfc47283451246 0x3a435789210396)) (q (w 0x2d0c48341cb923e 0x72e35881ca8dab 0x286c1ecc3d90c65 0x1e943d887cb0ad2) (w 0x1ffc40087e10f9a 0x248c2f8832b0d22 0x2c6c2a980e9068a 0x1e9458989068f4b)))) (q (q (q (w 0x18d23d2c1cb05de 0xc742e683750496 0x1f7c3328b0311a2 0x1a4408887ff0fc2) (w 0x17c419f88e50656 0x247c07483451246 0xb044f741119236 0xcac3d289210222)) (q (w 0x248c48f85f10396 0x44648d80e9068a 0x1e9632884570cb1 0x1ec623084550cad) (w 0xdd23efc2ef1671 0x178448e49798642 0x20a42f385fb0caa 0xc7451949a1912a))) (q (q (w 0x279e0748b0311a2 0xcac4bc89a113dd 0x11dc13283451246 0x3a41a083430116) (w 0xbb44f38861112a 0x246c0e587df1242 0x11942a841118222 0x173433f863309ee)) (q (w 0x1fbc3e687ed0f96 0x1ce434887fd1002 0x3a41a289230656 0xf3c2c547398396) (w 0x1ce639c891e8f97 0x164432b84530b05 0x44439c82650e26 0xd041a1808b0396))))) (q (q (q (q (w 0x3a60748861112a 0x2bb2088c03114bd 0x10ac20841cb95de 0x5fe017817e8823) (w 0xeb20c0c02f0301 0xc41d343ad8062 0xeae01883aa874f 0x6ca0d8c03f0361)) (q (w 0xbc0c141b3807e 0x3be01e80ee8307 0x117a0d7c03f035d 0x264133445f8082) (w 0x33601680cc84cf 0x11a23fc09b08fd 0xc41d440478076 0xf4e02083d28753))) (q (q (w 0xf521e8c04107a1 0xc44c443d58082 0x1ce610787a28e27 0x10a05ec0250179) (w 0x25423540238046 0xe76014839c8087 0xeea1dec0390779 0xdc0cc43bb8072)) (q (w 0x65601b81948333 0x3620cbc037032d 0x9c0ba40d9806a 0x946049825082eb) (w 0x53205dc0250175 0x24c12a40918122 0x94e0498252829b 0x2bc206bc03501ad)))) (q (q (q (w 0xbcc589425585b2 0x1e8e2f48a3888d7 0x28ea3e6c03712bd 0x1aec00547df8aa6) (w 0x1af635e800a8d77 0x152005c6bf0015 0x1b5c02a46bf8db2 0x15636e80548daf)) (q (w 0x1da36cc6e500ed 0x1bac05440778dce 0x2a637680a88dbb 0x56a09fc6fd027d) (w 0x1f54330415b8e02 0x1b9e3e986608dcb 0x1e12330c7d70cc1 0x1e7c3c846eb8f3e))) (q (q (w 0x2a63cf80a88ddb 0x56a37ec75b0e95 0x1fec3c5415b8eb6 0x1d163f787448e03) (w 0x1f423a5c7ef0f19 0x1f84373475b8fde 0x1c5e3f387168dcf 0x1c123a9c7e70ea5)) (q (w 0x1fa438c47058fd2 0x1db63f4876c8e33 0x1bba3c2c7e90f29 0x1f6437946ef8fb2) (w 0x1c1e3ec87068de7 0x1aea3c3c7d90f0d 0x1f0435f46bb8fb2 0x1b663e086d88d7f))))))) (q (q (q (q (q (q (w 0x1af23b8c79b0ee1 0x1e6c03b46bd8f36 0x1c9e3ac872680ef 0x152005c7590015) (w 0xf400f40558eb2 0x20e041801e807b 0x7a01dc03b003d 0x10400f403f807e)) (q (w 0x1fe03f801e8083 0x7a040c081003d 0x213c00f475990d2 0x1e36436801e8f17) (w 0x7a3c8c853003d 0x21c400f479590ba 0x1e7e43e801e8f37 0x7a3e0c879003d))) (q (q (w 0x218400f47d190ae 0x1f56432801e8fa7 0x22a00fc875003d 0x5404540138026) (w 0x5e00b808a802b 0x8e04780330045 0x1ce2023c02b008d 0xac01d408b805e)) (q (w 0x1ce641887588077 0x1e323acc8150f15 0x20643c8478b906a 0x1e4641287948f1b) (w 0x1e7a3cac8390f35 0x21043e0479b908a 0x1f0640e87d08f3f 0x1f523e8c8290fa5)))) (q (q (q (w 0x20f400f47d3905a 0x1f560b78990803f 0xa6c14c821b02fd 0x1f660b889968faf) (w 0x162a260c4c1055d 0x44a3f0c041007e 0x287434047e780c6 0xc442e687d90fd3)) (q (w 0x1fbe07582b88fdb 0x231c48187ed11b9 0x210445680668ff7 0x209604b8046902b) (w 0xfc2414c3a107e1 0x29d44794831874a 0x1a4a41ac8c91282 0x171c4a148398662))) (q (q (w 0x15542b4483d8b9a 0x214e2e38568909f 0x213c4a3485795ce 0x21862f485b490bb) (w 0x20e44778a8f11d9 0x21a62e3894690cb 0x156c53e485d90ba 0x21c622e83d490db)) (q (w 0x21d6020803d0995 0x162a43cc58f0b05 0x9140b1487d8352 0x171c476495f8482) (w 0x32c193829892f3 0x14e429d80169313 0x279e13882aa9343 0x27be45982c51169))))) (q (q (q (q (w 0x27bc16382c91195 0x257250dc66513df 0x1bdc4ad4a3b8ab2 0x28ee2ab8a3a94bf) (w 0x1d6c53ac5531235 0x2bb63ad87fc94fb 0x352581c6f30dc5 0x297c08540d58666)) (q (w 0x1ee453085b694bf 0x9ac3ad4b138e02 0x4c00a8738962b 0xef239cc89d002e) (w 0xccc347844d133a 0x28c277489d8072 0x2c6637786d6933b 0x199258dc10912d5))) (q (q (w 0xccc3704b1d8592 0x1ff43474b1f866a 0x2cbe19882ac9653 0x257259bc76b0da5) (w 0x2ce6248848f020e 0x6625a1c18f10d9 0x2d160e381c5029e 0x5b6186816d0519)) (q (w 0x27f2186c0e50571 0x6244ae4b478bf6 0x123c3ad4b49831a 0x2d3613186549697) (w 0x2d3e44f886b0dc1 0x268a5a8c3350d25 0x11243704b5381ca 0x2d5e24886ba96ab)))) (q (q (q (w 0x144c5acc0cf0991 0x2d7607280f896b7 0x2d7e24284870d65 0x15b25b0c9bd0521) (w 0x1276148865b093a 0x258a0b6c26b02d9 0x182c2c14b638bd6 0x2d9e0b8857096cb)) (q (w 0x29360b88a4d15c5 0x4322e4c5c90b6d 0x1c640f58305013e 0x4c01f4b698dee) (w 0x2e41474b6b802e 0x1b9a5b6c26b061e 0x157c3734b6f8902 0x15544944b71890a))) (q (q (w 0x2dd61cc857096e7 0xab40e68b0301ad 0x8ac11881be9607 0x2dde2aa89448463) (w 0x2de60478093038d 0x2dee0d583cf16d5 0x6ac267853716d5 0x2a44543453796f6)) (q (w 0x2df6240892e950f 0x1ff41568b5b0d25 0xcd406a4b7f8e6e 0x2e060b081f481ab) (w 0x2e0e24284870d6d 0x162a35cc5590d71 0x1db44ad4b858792 0x2e262c78a0a970f)))))) (q (q (q (q (q (w 0x2e2e46c85eb11b5 0x2e3646d85f111ad 0xc125c7c55511b1 0x2e41494b9183d6) (w 0x16ce2d981ea9727 0x4325cac2c91499 0xa3c35f809f0df6 0x7aa5cbc26b02da)) (q (w 0x204449645b18b62 0x2e6e2fd893e9733 0x25125cec2630cb1 0x5c41494b9f8cea) (w 0x2e8e4ab86809743 0x1e7a58ccb190175 0x543ac4ba5802a 0x141435f8796974f))) (q (q (w 0x2ea609a8b968f2f 0x2eae09980a30219 0x1dcc02a88470015 0x291c349400b880a) (w 0xc0c2708692975b 0x1f743ed87451372 0x5c00a878c975f 0x20423c6c8850026)) (q (w 0x28ec37348858a26 0x139c08482ff0892 0x1fc43f5870109d2 0x63c4b386649477) (w 0x2ec62ec868092cf 0x9c45974bb38626 0x2ed62ec87d4965f 0x2ede19a833312b5)))) (q (q (q (w 0xc4c34082010601 0x1f8c4bd857c9773 0x9ac187814a9777 0x2efe0d382b6977b) (w 0xcc01b81710385 0x2f0e0d6858a9783 0x13ba1dec3bd0985 0x13a25e2c4e90836)) (q (w 0x17143194bc7820a 0x275434e45c588d2 0x28ee2448a3a93ab 0x2f261c383e7074d) (w 0xe725e5c7650775 0xc4451b4bcd8bae 0xc140b381ea979f 0x1b6c33a88a297a3))) (q (q (w 0x2f4e2fc81eb0e3a 0x20e444e80d50985 0xa4a44ec693066a 0x18da5eac025004e) (w 0x2ea45e84bd78376 0x28741474ba9932e 0x287650e869c97a3 0x230a5ecc81110a9)) (q (w 0x2f6e4628a8f0cea 0xc445a0cb410ff9 0xc441358ba897bb 0x1a4a5d4c6db0e3a) (w 0x2f861888bdf9682 0x25022d8c1590b61 0x2c42584be38aa6 0x2f961888b948963))))) (q (q (q (q (w 0x1cd44b8816f1601 0xe2421583a697cf 0x26425f5c4a917d3 0x2a0650985cd1502) (w 0xc4c5f6c5d50d01 0x2fc6125836a97df 0x2e4a5f9c4790aa1 0x247a5c9c26b061e)) (q (w 0x156c3ad4bf589a6 0x70c113825297ef 0x2fee0118bf9838e 0x15425fec5eb0d21) (w 0xb56568809b05aa 0x2482568c4d31641 0xb641b74b2189a2 0x30060b88b7897ff))) (q (q (w 0x1a42601c39914dd 0x301e1998c058bf2 0x302604a80930c6d 0x22ea605c7a70dc9) (w 0x289c5474c0d89a6 0x2daa608ca6f181f 0x22e2609c5310a5a 0x1abc5214c1589aa)) (q (w 0x1ba63748522982f 0x2d7260cc5070959 0x2f944a44b5d85b2 0x19944d581c49837) (w 0x26ae04780931156 0x1ccc3f286650ff5 0x2ef45b447e585ea 0xa3c4e987450d3a)))) (q (q (q (w 0x1fda60ec26b0622 0x30743844c1f8dfa 0x26ac33281990fba 0x265c0b3816d1156) (w 0x1fac38084e69357 0x199427c89d4983b 0x2c7a4eac8ab1126 0x2e82610c4fd09fe)) (q (w 0x13725d0c31104d6 0x2c407f804707ae 0x17dc37187871742 0x2d0419983350d1e) (w 0x22b416083110926 0x1fb416488ab10ee 0x140c2808b1e89bb 0x22723c3c69d17de))) (q (q (w 0x28fc37384c30702 0x11c1eb87870fe2 0x2c405b80ff01aa 0x1a3c2f885f71742) (w 0x130a06ac48104d6 0x18dc182843f1756 0x9ac0b381bb03d6 0x1c7425084f90526)) (q (w 0x17dc35f86db0df6 0x1e1c28185010b86 0x2a7c34e868117de 0x200451f89d30e8a) (w 0x120406a87ff0ffa 0xc4413584dd1242 0x22b441f82c30582 0x1fb416488ab10ee))))))))) (q (q (q (q (q (q (q (q (w 0x1fdc51b40d58666 0x2f7c18880d50e66 0x2d1206acc1b0622 0x1b5c58f870b0066) (w 0x1a045de85d30c62 0x1f8c4e989d90d3a 0xcc418886650fba 0x5b413589a70666)) (q (w 0xbd43fd85f70be2 0x12b427b869c8703 0x27543ee84dd93a6 0xe0445589ab0cca) (w 0xcd43478a8f0be2 0xa3c05883330662 0xe0613583110fca 0x2ea427c84ad1241))) (q (q (w 0x13dc5de85d30b86 0x199434e86811156 0x1ff44f889d30e8a 0x5b405883810ffe) (w 0x9ac3f289a7051e 0x23c20b6c3330622 0xb04164892d061a 0x2f7c195833102da)) (q (w 0x3561888c1b01aa 0x5b618085af0d21 0x2ea438b84e11721 0x2f543468c090da6) (w 0xe065de826b0622 0x4dc5cb8bd31135 0xc041818691175e 0x174c2e181670702)))) (q (q (q (w 0x2f541468c07177a 0x26e434e868117de 0x274c5008745153e 0x19943ee87e30fb6) (w 0x59e188826b0592 0x306c0b382f50ff5 0x15242328ab28703 0x16ba318c4f70b5f)) (q (w 0xc122d7c9210a0e 0x2dc5b4810d02b2 0x9ac028841f094a 0x134402147178dee) (w 0xccc19a86df0eea 0x2dc42b089728f0f 0x1e1c20f8717094a 0x142c284881503f6))) (q (q (w 0x20fc13584650a92 0x24dc3be8333066a 0x120443b88ab176e 0x2c7c5eb8b928ac3) (w 0x158431985d30baa 0x18c42d784811522 0x24dc408892d0a3e 0x20fc289831104d6)) (q (w 0x23c434688ab10ee 0x1fcc54f87f10662 0x59c5e787eb0e86 0x1cb449685171836) (w 0xe045e787f11022 0x59c289833111e2 0x201460345619836 0xc0c4b886fd12b6))))) (q (q (q (q (w 0x2fbc27084fd09fe 0x146c188826b0d3a 0x17ac5cf45af8a3a 0x2f3c3f589b90d22) (w 0x175660d8167126e 0x23c42ea85171731 0x144c2b083810586 0x35606a8c1b02ce)) (q (w 0x18e20b3c6af1349 0xe0604a80930b9a 0x5b63a387ff02d9 0x1e5a2b0c6af0a8d) (w 0x16bc18185d3023a 0x1d1434e868117de 0x16be188826b13a6 0x231206acc1701a9))) (q (q (w 0x135445e45d5979e 0x18c641288b9153a 0x308427e81731601 0x1cd44098bdb117e) (w 0x21fc34785f7176e 0x1c5e46285cd109a 0x1c5c5ed8a3b117d 0x1e2431883d709b2)) (q (w 0x26e434785f70d82 0x17543f887eb15be 0xcd4426881310fe 0x231419888b50666) (w 0x2d4c45e44d9918e 0x1a3c2f888c109a6 0x2f3c3f589b90c62 0xcc445a88c509b2)))) (q (q (q (w 0x173446244d9918e 0x15242328b050bab 0x22fc60688c50a0e 0xc4440888bd0a2e) (w 0x1a342898331116a 0x22d40b388c709b2 0x7f40f544d98662 0x46405d463182a2)) (q (w 0x1c743188293013e 0x4dc36c80770de2 0x1cb43a183010606 0x17ac5e787f10fd6) (w 0x1ff4603869113ca 0xc441358be10b5e 0x466426881310fe 0x1b9a2d7c97d051d))) (q (q (w 0x2dc08684830d72 0x1c7431882931726 0x1b6403b895b0df6 0x1d0c1808303026e) (w 0x2f3c3f887eb0e5a 0x301c34889e50bd6 0x9ac08c8bdd0d26 0x2134409887f0622)) (q (w 0x46606a88c509b2 0x13a226cc47b0aa1 0xb6407f46c18906 0x3fc23e80468e2f) (w 0xca409581270aa2 0x11e16c8373042e 0x1a3a3c3c38f0961 0xe3c25447e58a36)))))) (q (q (q (q (q (w 0x1fee160836e8fdb 0x1fec5268bff11e1 0x1ac418883310656 0x182c2c247fb8232) (w 0x2e5402388f0900b 0xc44198832b05aa 0x46417a87fb0d62 0x5400b803c808f)) (q (w 0x20562ad896c8ff7 0x256a44ec9891319 0x25ce225896d827a 0x18d24bec2e50f39) (w 0x8bc1148a13158e 0x12a24c6c5f10b9a 0xe3c44989a589ee 0x15a454d867f134f))) (q (q (w 0x1f243e38adf13a6 0x26ae2a985cd1812 0x26344b9c97112e5 0x1a4410383970246) (w 0x15a4510867f0d02 0x2b7c4e989b91322 0x17343e487c70f8a 0x275601c85f10aa6)) (q (w 0x275451dc3df0c65 0x17c44d585f10b9a 0x2a7c1ec85689357 0x1a3c3ff880115be) (w 0x17c42a985cd1356 0x89c091896e87b3 0x302431a82070846 0x284c540867f0d02)))) (q (q (q (w 0x2a7c4c885691442 0x200456f8aa113a6 0x154c2e687ff0ffa 0x107c02149ab8be2) (w 0x108402149d58896 0x15a43d387f30cfe 0x18cc36f877513aa 0x4f42a985cd1812)) (q (w 0xf6401c8691131a 0x17c44d5868f0896 0x25ce01c8972931b 0x108c39a849f0739) (w 0x1d9425c83ba93ab 0x15a433f837913aa 0x1f243e38adf13a6 0x17341ec844b131a))) (q (q (w 0x17c44d5868f0aa6 0x1de41f0804286f3 0x48c1038055140a 0x26443408c090c66) (w 0x108c4fc89d30f92 0x1a143d78aa10052 0x26ac1bc85770fbe 0xde62e685530be2)) (q (w 0xf662ac826d0eb5 0x2b3a342c3171761 0x5ac4b44779830a 0x156413686e692d3) (w 0x26ae6058568931b 0xa321cec4190739 0x1cb42b589d58cba 0x2f9c3bb4a1395be))))) (q (q (q (q (w 0x26cc3324a3f8086 0x2322540c633149b 0x1d6c39b4a9b82e2 0x2d0656f8568958f) (w 0xe1c1ea4b458fe2 0x2dc6064829896d3 0x5cc54442eb85d6 0x2e4e54887ea9723)) (q (w 0x2e561cd839512d5 0x1a025cbc6af1405 0x1fa41474b998fe2 0x2b965728b668fd3) (w 0x1aca4dfc171137d 0x148a5cfc5570ab2 0x148e36c879909a6 0x3d23cccaeb0fa1))) (q (q (w 0x2a2c3324ba1828a 0x1d6a5d4c1711517 0x2b843e84bb18932 0x2f4e25787d095c3) (w 0x2f5619b81cd0d21 0xb401582c101fd 0x6841a382bc97af 0x2f7612c824897b7)) (q (w 0x156c4e54bdf8346 0xb9c14d49cb8bd2 0x152c575851085cf 0xb401782e695d7) (w 0x342698bd285cf 0xc40168011001e 0x1afc3a8831a8063 0x17c3388aea8ea3)))) (q (q (q (w 0x20b202ec6a900ba 0x199c3cf852f0062 0x34007801100ba 0x1761bd84028063) (w 0x17e016802b01fd 0x3427b84a115c1 0x2c0a416c011001e 0xc0c04e81330976)) (q (w 0x1d0c156883913ca 0x1fc43f58aa51372 0x2024416869d14ba 0xc441988271101e) (w 0x109c08e86d2813b 0x1a74340813b0dbe 0xab40e683031772 0x1fc4348883913ca))) (q (q (w 0x1cb44dc89650e86 0x2f5c04e828f0e52 0x203c40480210622 0x86422833104e2) (w 0x12ec06784c90fa5 0x259441c82ad0a26 0x44007800d1372 0x2764f5833104e2)) (q (w 0x272099c5010cfd 0x2074018884517ae 0x2741738840813b 0xc440e80211032) (w 0xbc402f40219042 0x3400887988063 0xbb402f409d801e 0xb9e18b8bec80bf))))))) (q (q (q (q (q (q (w 0x1f74500882d0521 0xb140b882690cca 0x171c33b87948977 0x19fc008800f001a) (w 0xb1433287dd13a6 0x42e04f810a8f33 0x19fa25dc4bb0f31 0x175c5b387998846)) (q (w 0xab409d86929013 0x1124277480f8672 0x17c25d87589043 0x2074008800f001a) (w 0xc7414e405f8042 0xb4017805f1032 0xc442040218042 0x279437440218042))) (q (q (w 0x1654335402d8d26 0x17e2258576805f 0x1c8a25dc4f90d05 0x121c3ad47598e16) (w 0x1c240ca481984ea 0x20b627b867e903b 0x27ea420c2430361 0x394508484581ca)) (q (w 0x1a4a4fdc2d913d7 0x2bfa097c12f0262 0x145c34941318696 0x2bae23b864e95c3) (w 0x2ee61c885570ad9 0x28a25e9c5fb0d21 0x14743494bd78a3e 0x2f9e27f868297c3)))) (q (q (q (w 0x2a3a5f6c63d0a99 0x28744cb4bff8a2e 0x28762cd8998932f 0x2a72605c6af0cd1) (w 0x8426987d30056 0x34018879f013a 0xa42006c011001e 0x2bfa007c16b04da)) (q (w 0x25aa008c2d7067e 0x8c42bc402182d2 0x1f54010402b831a 0xe544b440219322) (w 0x11044b640318736 0x9a457a8664813b 0x83c0fa4969858a 0x2bd62f3858a92db))) (q (q (w 0x1e4260dc5170d1d 0x10dc1d3479189aa 0x19e00680669847 0x1f822f0c00d0bc1) (w 0x3402047e1801a 0x21d600688748083 0x20a01fc00d007d 0x3401e4083801a)) (q (w 0x1fe006807e807b 0x14da040c00d0101 0x345b54537801a 0x2dee0068b7a96d7) (w 0x304a3fdc00d0ff5 0x3444e4c13801a 0xaac2f38a4e801b 0x29ba44ec33112c6))))) (q (q (q (q (w 0x15c24bfc66512fe 0x1542527c029004e 0x1f02612c47d0d62 0x222400a8013002e) (w 0x29ee2eb8a7a8f83 0x151a613c1a30b09 0x27542b64c2988fa 0x297a615cadf0e5a)) (q (w 0x13bc2738135023a 0x30b6296846294bf 0x123c5ab4c2f8c2a 0x10e4095806696af) (w 0x23ac1bc88f29863 0x18aa310c61f0c42 0x30ce123835b010e 0x1d6a401c6ed1005))) (q (q (w 0xc543694c358aca 0x30de33f86830ba6 0x23fa602c2291809 0x30e647089051686) (w 0x16d2260c65f0981 0x9943284c3b8b82 0x30fe1678298987b 0x19dc11a89d7052d)) (q (w 0x30fc092830906d6 0x275e19f82cf00c2 0xb5435883791151 0x310e38681949883) (w 0x2da61fa8b6907ed 0xb24440859714b5 0x324060878d01de 0x225444880ff01fa)))) (q (q (q (w 0x199416084d309aa 0x25c03d807900fa 0x220252dc4b30132 0xdac3cb82ed1012) (w 0x19fc195830b0632 0x173434286930d02 0x1b0c358878d1152 0x1ec03c880d00fa)) (q (w 0x134c44a8099011a 0x15b432e82908133 0x220606484ac8d87 0x1f744e989f90131) (w 0x144c52d87db1372 0x26c2a4853d09be 0x1a2c259807d00f2 0x3f405580ee8133))) (q (q (w 0x17e434a4a5b81fe 0x1bd404c4c45866e 0x26662088a105aa 0x2bb62448aed15c1) (w 0x19fa574c2c315d1 0x17345314c4189f2 0x31262e3856a988f 0x73e15f81cf0571)) (q (w 0x152429280991131 0x113c3194c4b8136 0x17346204c4d8882 0x312c4548739189f) (w 0x1ec03c807d184a 0xb5c57f4c518f06 0x17e419b869098a7 0x1e0c297854898ab)))))) (q (q (q (q (q (w 0x22b4269809b1132 0x19aa350c2d50d42 0x140c341466b85c2 0x2a3c41c888c8f07) (w 0x2a742898889111b 0x26402b88990a92 0x1abc35888ad1152 0x19fc3f589b905aa)) (q (w 0x26c04b85010bae 0x129262bc6a11162 0x3f405884c5155a 0x2ab604d809701fe) (w 0x1a3c622831916a9 0x203c34182e709ce 0x274c3a589b912ca 0x1e343ee87db04d2))) (q (q (w 0x1f416082e50cca 0x23403d8079101a 0x1fc4628408d9092 0x120c0468aad0efa) (w 0x144c39c888909f2 0x15246258891153a 0x26402b84d71132 0x1abc35888ad1152)) (q (w 0x1ec03c807d05aa 0x1a84458809b012e 0x13f44b8405798ae 0x26e4446408d89fe) (w 0x222456286650fb6 0x152444c8513153a 0x22c445688a909aa 0x25c35486af0d62)))) (q (q (q (w 0x1bd402b88950136 0x1a642a4409985aa 0x1a6616a86f50136 0x16f42c586771701) (w 0x1a3c20788a50bce 0xf244dc8829151e 0x19942f288a10fb6 0x16402d862f06f2)) (q (w 0x14f4289809700f6 0x1f403c88b11896 0x1bd404d85490d32 0x15c44a80991122) (w 0x222202cc2d5156e 0x14f402c8ac5153a 0x1f434c88b11896 0x22542a4809700f2))) (q (q (w 0x2b5437a809b00ae 0xe2c1e9405785aa 0x7740ae818080b3 0x1744369405b83be) (w 0x1ee0ae817e80f3 0x15ac1858165052d 0x1f62e3855514e2 0x27da04bcac10d21)) (q (w 0x2a8c34a40998d5a 0x1a441178b088137 0xd2c51242d58c0a 0x15640a7856a8d2b) (w 0x1a8613482ae8d33 0x1bd62a987ed0ad1 0x1ce617480c91621 0x5fa3f6c0e5143d))))) (q (q (q (q (w 0x26f4571480d82be 0x20a6161817116ce 0x21261038205037d 0x1fa2444c3110d01) (w 0xb4c15d488d8622 0xcc44f3489181ca 0xb3c1a582b6912b 0x22862f98bca9133)) (q (w 0x2822452c01516d5 0x543f048a980ae 0x22b602b8013002e 0x5c3c5435586aa) (w 0x1e2e02b80150026 0x22c61f9845307ed 0x1620afc15f12d9 0x8f45c0405988b2))) (q (q (w 0x16c610085b092db 0x2f6a1cec37b0739 0x25404e49f785ae 0x28262ad8a84813b) (w 0x2d3a542c5551875 0xb245d44aad9066 0x2b1601b8b48956f 0xc208cc27b0231)) (q (w 0x6d40234031804e 0x28fe04a8a3e808f 0x189631280890c4d 0x215a313c5cb1721) (w 0x6d406a48578b56 0x11e13d804681ab 0x229244ec2711139 0x3b426448a580ae)))) (q (q (q (w 0x91612288a495ab 0x117a571c04503bd 0x10bc1d54b49828a 0xf545a7c3f307ea) (w 0x2dae0d082b696ab 0x3fa5c0c0e30991 0x15a25c8c0df019a 0x4c3fd4ba98aa6)) (q (w 0x17344804bdb80ae 0x312e0b888b69877 0x232a5c9cb930cfd 0x1f7a628c8cd04e2) (w 0x15544294c57876a 0x6b416d82b690a7 0x8cc224860698b3 0x1c04349868f09ce))) (q (q (w 0x17ec3ef4c5b9372 0x1a4c09c84c298bb 0x11744544c5f8a42 0x2af655e8a6898c3) (w 0x318e3ad87fd0d2d 0x6b42c24c658662 0x31a61cc87de98cf 0x2892635c19f03b5)) (q (w 0xde446d4c6d8342 0x31c606d807e98df 0x31ce19882710565 0x233a63ac4650c65) (w 0x134c4694c7789ae 0x31ee131837498f3 0x31f61a7834d0f19 0x42a63fc59d0cb1)))))))) (q (q (q (q (q (q (q (w 0x42e27684e7026e 0x5d2640c4d511a5 0x30f2641c18f0322 0x12542b64c858d62) (w 0x233c0228a5a990f 0x322646e88d309aa 0x23620eac59d03a9 0xf142634c8b8bf6)) (q (w 0x323e60888d8991b 0x30ba648c32b1399 0x1522617c3cf08ee 0x267a324c54b0c92) (w 0xe2c207499f8b2e 0x143c033438b88b2 0x161222cc0570a1a 0x15c15d85871692))) (q (q (w 0x15c00b8ba69693 0x18ee31d8bec974f 0x2fb606282e50531 0x3602b800d16e1) (w 0x152c2a7843108fd 0x544d0879e9927 0x1e7e02b853b0a72 0x1e7c29d85390025)) (q (w 0x1184546479f80ae 0x5c5d249a188ba 0xb741864ba580ae 0x325e10d8180992b) (w 0x1b8a624c5551891 0x1622080c6d70202 0x163c30a8589878e 0x121424387cc9933)))) (q (q (q (w 0x327610587509937 0x117a033c05700cd 0x15c2f0445f80ae 0x5e02b80168bc3) (w 0x52009c0570025 0x15c29b401580ae 0x2dee02b8b7a8a6f 0x304a3fdc0570ff5)) (q (w 0x15c6184c1380ae 0x1a444f2860680af 0x30c619f82b68c0f 0x155453885c70f9d) (w 0x32861fe86e0993f 0x328e190831f00cd 0x52325c64b0a95 0x23461b41ef83de))) (q (q (w 0x279428e86df12b6 0x1f744e98bef0d26 0x2363ed89b9180e 0x2fbc61086df186d) (w 0x17dc3f24c21866a 0x26e4603808d1842 0x2363ee87db13a6 0x16da3f2c4770aa1)) (q (w 0x1ff43dd86e705f6 0x143c2f04c218ffe 0x17ec555886c994b 0x329e0d682b69557) (w 0x19a01fc19d007d 0xc940334ca9818e 0x29544544cab864e 0x2244072830d04aa))))) (q (q (q (q (w 0x32b60d282ba94ab 0x2842657c0c50531 0x8dc1334cb185b2 0x32d617680f89967) (w 0x3f20bfc17f053d 0x11642564cb7904a 0x32ee10a82669973 0x32f62c281ad06a9)) (q (w 0x133a5b5c2d116d5 0x1f4a65fc1ad16f6 0x1f4e00b8013002a 0xf341e780130081) (w 0xb461688afe9983 0x184c661c6a70d3d 0x1c1e38386d6998b 0x331e30a861717b5))) (q (q (w 0x332630f861d17b5 0xaea660c0151981 0x22a4167834717b6 0x97c0fc4ccb8692) (w 0x4c00b879a83f3 0x333611c86548f37 0xb5c2c88b4918a5 0xf342c54ccf834a)) (q (w 0xd241a38cc099a3 0x334401e4cc1879e 0x33561e6804099a7 0x75a2c4c6230b11) (w 0x68415e462384b2 0x33661888b3e99af 0x336e07282d90579 0xc444448c1f0605)))) (q (q (q (w 0x337e12181ae99bb 0x2f6a58dc1051635 0x13241e78ce181c6 0x5f414f4ce3898e) (w 0x339e13c8a9099cb 0x11fa674c4351955 0x5e46354ceb885e 0x19c6558cae98d7)) (q (w 0x33b6214838c995f 0x33be132859103b9 0x964678c34706e5 0x136635884d899e7) (w 0x256a3cdc0150f35 0x24ba196c32d065e 0x199267ac4d30a4a 0x153a67bcb09136e))) (q (q (w 0x1941944cf98d62 0x13e44984cfb80c6 0x17042aa89aa99fb 0x50405780ee99ff) (w 0x340e21087969a03 0x233a682c67f0c66 0x29bc4944d0789aa 0x304448f4a6f9256)) (q (w 0x15c2684c923123a 0x289c2b44d0b907a 0x1554687c6931a1b 0x2442688c94b1286) (w 0x24ac62e893d076a 0x20f44a5893d1286 0x344e56f856c98bb 0x215a5cdcb9b1289)))))) (q (q (q (q (q (w 0x251449f8bd3144e 0x345e2e38ab69a2b 0x195268cc2e516e1 0x25121b0c36306c2) (w 0x5c44614d1b90a6 0x34762b6885711b2 0x344a68fc7ff0d25 0x13d2689cd1f15ce)) (q (w 0x18c68fc1130a4e 0x44400c801d0756 0x131a690c679010e 0x120447b4d2387ce) (w 0xb3c14b4d2591f2 0x24aa694ccab1a4f 0x15e2695c91f0902 0xc444144d2d8ab6))) (q (q (w 0x34be1358a309053 0x347a698c83d0ad1 0x641d380630856 0x10ae0438679003a) (w 0x7e60b181f903ad 0x13d2092c1250225 0x116e54689a108b6 0x32a24d0c6b11851)) (q (w 0x67416b81f902ee 0x32a64d085a283f3 0x32a268fc3791201 0x149c25681f902ce) (w 0x64256812508b6 0x2241ad8089010e 0xf9c1d28675010e 0x3484338842b07da)))) (q (q (q (w 0x8fc0b141f98cf2 0x13d2215c0151152 0x10ac22dc1490286 0x32a600e83a88857) (w 0x64089852909e9 0x1a4c332894c9a43 0x1e843d389b90fc6 0x345668a894c9a67)) (q (w 0x1a4c67accf51245 0x144c2b687a11372 0x2b9c0b28d359a2a 0x34e635886549a6f) (w 0x34da69acae71a69 0x60a69bc01510fa 0xcac69b859f172e 0x1a4a69bc015048e))) (q (q (w 0x348469b4a239446 0x6408984f50cea 0x116c031842b00ca 0x741c783ab0222) (w 0x116e0fc8ca907ce 0x205206ac0d511b9 0x21740c787a1132a 0x25044a3894b11e6)) (q (w 0x2b7c6984ca99192 0x2b9c65486930ffe 0x116e33c845a9a43 0x19540c1835f1a31) (w 0x34c611c82470b22 0x23cc46f831112d1 0x342a69bcaef129a 0x34dc34987ff15be))))) (q (q (q (q (w 0x16a40bc81d30576 0x594121832b1a62 0x1654064818283a7 0xf4426284ad03a6) (w 0x44c27a851310fa 0x18c032842f0856 0x7400c838f074e 0x19c4123808508b6)) (q (w 0x21f20e9c1f90822 0x74e12381d307ce 0x34da698c4d5125d 0x169c0bc83471446) (w 0x5942898ae70656 0xc2c17588de9a77 0x1e9c3f98a711112 0x2bbc4a38c490b8e))) (q (q (w 0x144c1958d1302ca 0x13d42158d3b02ca 0xe3c1d380630226 0x21422d801d0032) (w 0x74c0fc84110ce2 0x13d409284ac80c7 0xd1c0648d368227 0x5942898ae71446)) (q (w 0x25fa175c4ad0656 0x251c4a588f3058a 0x19c41c782ea8857 0x7e4208811303a6) (w 0x90c11f81630032 0x32a2175c45b010a 0xcac5114aef868e 0x1664577851315ce)))) (q (q (q (w 0x58c0b282eb0b3e 0x10440e980630226 0x116c0fc8019071e 0x19c411f8243010a) (w 0x19d420840638cea 0x44e0a4814309ea 0x7e408980630029 0xe1c1d440638cf2)) (q (w 0x134c48e41d387ce 0xd7c217865483f3 0xbae11c82471956 0x91c2d383eb1a71) (w 0x10bc1d6445b8472 0x6c3f34a2387d6 0x2472577c3a9075a 0x34e2654c90f09ae))) (q (q (w 0x344e12382391446 0x34d61958d350a91 0x154269bc3791291 0x5940eb836386c6) (w 0x16842d183ed1a6a 0x8e4511838f1a26 0x90c123858b0ce2 0x1ab432a4d1383a6)) (q (w 0x344c12382391446 0x34ee41e86809a6b 0x34822b0ca230ac1 0xe3c2b08513166a) (w 0x162c6898d35068e 0x91c0e9832b0ce2 0x49407f45618486 0x12044e54d13815e))))))) (q (q (q (q (q (q (w 0x198269ac2711a43 0x492330ca310dfa 0x10ac46f40ad815a 0x134c4a64125929a) (w 0x29b44a4442b925e 0x2b7c53784d3128a 0x28c621586930ffe 0x22a45ed83630575)) (q (w 0x5241ad8a230a4e 0x149c00b4a6d8ce2 0x44453684f49a7b 0xd8415d4a6d8ac2) (w 0x1f5a1b0cbdb0c5a 0x18fc2a347d7859e 0x1674420836108c6 0xd86338835b0b1e))) (q (q (w 0x5c00987e70755 0xd8c68982ba8c7f 0xd6c1b086250b02 0x118c27986710286) (w 0x13cc57783ed0c7e 0x4440318a6d0286 0x50e2b08a2303a6 0x1ffc4f886651a35)) (q (w 0xd86699885d0d26 0xfb626984d71211 0x24543d089950f45 0x252c42e892f1282) (w 0x304400f44f3928e 0x1e6c00b80130f2a 0x50e33c81428ac3 0x162c1e8c38707a1)))) (q (q (q (w 0x13d405684ac8c7f 0x22404284110f47 0x21c08947e78286 0x18fe2c7863e8227) (w 0x21d21e8c3e707a1 0x2502536c0170026 0x24bc48a886918ae 0x30a45f487a298af)) (q (w 0x344e0a186b10226 0x1e542aa85c71a1d 0x149c3cd80170026 0xe3c1a38d130a26) (w 0x19c408980630656 0x1e6e1e8858a8f2b 0x343e47982c511bd 0xbac4a782c51911))) (q (q (w 0x34541b082c106ea 0x169c11c832b071e 0x19541f5879b0a26 0x1f9c11c85250d62) (w 0xd6c04482470486 0xbae08986710f2a 0xbaa3cacc8b11ad 0x2372175c6b11486)) (q (w 0x240c4a2894919b2 0x104422885488f37 0x2332208c1130f46 0x149c2b04c4b9896) (w 0xe3c1a384110a26 0x13544a644118226 0x323a2b0c92f122a 0xd846858d3b050e))))) (q (q (q (q (w 0x1ff44e987ff15be 0x15844408c8b8d26 0xe3c289883d1a22 0x263c6458124991f) (w 0x344464783a10102 0x263e289883d071e 0xbbc1b183eb0b49 0x263c357858b0cd2)) (q (w 0x90c3f3852507a2 0x10441ad8c330112 0x18c195867105d6 0x18e33c81430226) (w 0x44e47f85c31201 0x50e48a84d1125d 0xbae47c811911a5 0x240c46e826b0605))) (q (q (w 0xd8e5c588de85df 0x231a0a1c1431245 0x356481894d01aa 0x22da208c62b1159) (w 0x33723f3c8fd1872 0x34d446b498f84d6 0x232c46c88d11166 0x24025c5c8db119a)) (q (w 0x238447e88b71396 0x260c08c88ff1a4a 0x30cc5c588d29867 0x23cc1358d209717) (w 0x232446f8941125e 0x24144a389231296 0xc440b688889867 0x30e65e988fd04d6)))) (q (q (q (w 0x323e4a68d0f0cc9 0x33664a68d37127d 0x116a031c67500c5 0x90c2c583ad0b3a) (w 0x18c21a824703a6 0x116c41e8a6288b7 0x162c573838f09ee 0x18c12381d30486)) (q (w 0x298e5738a6288b7 0x116c2cc8cdd907a 0x13dc12382430b16 0x10d41d681d3071e) (w 0x134c494445b80c6 0x171c689c91d1a17 0x163c1958d1514c6 0x5c1a481ae9a37))) (q (q (w 0x1a442f384630b16 0x165c56f89b910ba 0x19fc53187f10fd6 0x741958d1b107a) (w 0x2b64263867109ee 0x288c38983ad08b6 0x18c21a811103a6 0x2eb421541af871e)) (q (w 0x195441e8d090cfe 0x13dc19585250a82 0x116e11c82470a26 0x116c2cc859319b9) (w 0x6bc0a48d3d09ee 0x1c4c511838f0ce2 0x6be0318435075a 0x346222dc08906b5)))))) (q (q (q (q (q (w 0x32ac14c485d9956 0x18c28381ae94c7 0x6be1238ccc80c7 0xa6a031c67500c5) (w 0x9c44e54ad985a6 0x116e043845a975b 0x333646d8a1711b1 0x4644684d1b8d3a)) (q (w 0x19fa690c8f71246 0x19a089cd1b0226 0xb1c4b34d1b8a16 0x240c34e88dc9a4b) (w 0x34d60a28bda9a67 0x882362c6c51295 0xe9a69bc23f0472 0x17ec4a14d3d8b32))) (q (q (w 0x17ac49d4d3f927a 0x1c4a69fcd3f0be2 0x97432a4d418a0e 0x23c41988d149a87) (w 0x10bc2a44d159206 0x25e44274d45874e 0x214c47f4d4791da 0x35141f5854690a7)) (q (w 0x214a6a2cd410d62 0x18fa429cd470662 0xafa31fc617035a 0x1fee00987fb114a) (w 0x31b45ed463f8c7e 0x18fc2d38d49839e 0x18fe29285270a56 0x19943ee89f910a5)))) (q (q (q (w 0x22044f7436186c2 0x289c4274d4b86c2 0x23c42e38839144f 0x352c6a6c903128a) (w 0x185c12e8d389a97 0x144c6a585609a9f 0x22046444d518a4a 0xd84160894f058a)) (q (w 0x1644644c5611a2a 0xe3c1d4863f1aa2 0x14ac6a0851300c6 0x18fe3388d450a4a) (w 0x309268acbdb0571 0x239231fc63f1a82 0xb9407e4d458662 0xf40d38bda9aa3))) (q (q (w 0x31420d3c2b9056e 0x26bc33249839306 0x259e1988966935f 0x18fa628c3110609) (w 0xd9c2a8463f8cea 0x526a9c29b053a 0x21f42a4852b0a4e 0x354c05f87e18fc2)) (q (w 0x162c03d871307d6 0x1942d185a907ce 0xfac2a443ab8756 0xd826aac5a91aa7) (w 0x10ac0d680d513de 0x149c2928d09115a 0xeac6aa85130a56 0xf9c2d1838f0b16))))) (q (q (q (q (w 0x30821d5c7130b52 0x134c48189450aaa 0x274c5378d3b0902 0x1a3c3ff87fd15be) (w 0x144c2928d090856 0x16a441e838f1aa6 0xeae1d585e70e26 0xbaa456c0df0079)) (q (w 0x354690842b09a6 0xfac1f387e085d7 0x2040bd81628fc3 0x1524293862b0482) (w 0x30c03387e10b02 0x168c6a08c190196 0x16a41d583a507d6 0x4966a581248187))) (q (q (w 0x14ac2938411035a 0x16a41c78d530a26 0x3cc15b417b8b46 0x144c09280f3857e) (w 0x350460c817b0a92 0x16a41f5838f0186 0x18fc03186710756 0x49624089aa8187)) (q (w 0x1a3a0bdca230a91 0x10ac120cd3f1a1a 0x5ec28985251a12 0x165c573883d071e) (w 0xfa15fc6710752 0xfe0e78a250156 0x24521d4c37911dd 0x346464543ab89aa)))) (q (q (q (w 0x214c3408d110616 0x1ffc3fe8adf13a6 0x179c62985610d1e 0x10441e881a30b16) (w 0x144c29585270a4a 0x168441e838f0a92 0x10461d3842f07a3 0xa5a315c525098d)) (q (w 0x12dc3ef47e182fa 0x23cc13885e919fe 0x252c4a38941125e 0x144c120883d120a) (w 0x2b9c01f862b1aa6 0x10441f38597095a 0xafc338883d071e 0x18fc03180c31a82))) (q (q (w 0x30e4ab8888807f 0x236a15fcc6d0ff5 0x1b121f3c9010d3a 0x5dc0eb441197c6) (w 0x23f441c88ea8c7f 0x23bc41c89008d8b 0xfa362c6c50be2 0x3044477403f8cea)) (q (w 0x304448047df91da 0x28c43ef833111fe 0x2ac01e47fb8856 0x16be2d786648157) (w 0x5d2429c27111e1 0x49c1b847078e0e 0x28c6306869e944b 0xc14181822d03d5)))))))))) (q (q (w 0x2f8e10b8328860b 0x259e13882c712cd 0x1a3a608ca8f1201 0x2df449146c58d8a) (w 0x2be057803c96fb 0x306647f811911b1 0x322e480811911b5 0x23fa67fc5251a45)) (q (w 0x18d2432c8651822 0x144c2a54c118b86 0x230c4b388ec9a1b 0x303445e496791fe) (w 0x23dc26988f8981b 0x20a62e688289a23 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,17613853160288775911932482322849480708),(6,117111680073909),(7,1387139475112747028),(8,127006143865001),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,1080970574069645424),(16,484580037162635844347011856612615077806084),(17,17717329929),(21,886454532439454422123831173156),(22,7748194932568920649095976520384518),(23,136904701313193),(24,210470662604424519479910858758),(29,106663500726409),(30,106663500767378),(31,74962108728768922662748346),(32,109414427410578),(33,1513254010252525640),(35,9150157052351189786665),(42,15089778950057228369924),(43,130306960498860),(44,126457461932231),(45,70124486750212318741995656),(46,12175256455500821782597),(47,13208364209366475989071),(49,1062977619862528191),(51,13691617436),(59,14942214005766452543494),(60,117269973957713831009583108),(61,94569275646117),(62,1711563583820046443),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,12080996517),(70,933445177185323512411352776708),(72,158331889238044),(75,572017631990104124),(76,16712081609),(77,1616862092597116990),(78,14462675240287337824262),(84,129660319644891343849947155),(85,106663500767381),(86,102265185853589),(87,106663500800151),(93,1243039678521843730),(94,1243039680132513813),(97,196270073798709),(102,954862087519248530),(106,76775940211555689762717816),(107,1252047977422446610),(108,1252047979033116695),(116,116560783286356),(119,963870386419851410),(121,104465886920853),(128,65798368007487139863547262943834980356),(133,7018411948854286449054533474811925),(136,14228742341),(137,14020606488585172320348),(140,1080956278068961333),(146,3984938120519206076466),(151,210015244001311),(152,1148544910922014889),(153,208914457731149),(159,125731753507048062728749078),(161,1144031967324995710),(165,93090719474970923953963037),(166,1369155862660481064),(173,130869835760325128897200163),(175,102266259726501),(179,2039991),(182,1039908020416364322709259640882),(186,10773132750418941878306),(189,1049460773733695685),(191,56826302738952798155849876),(192,98967590576290),(193,98967590600869),(202,10846928735012546469922),(203,10847144907794660253730),(204,10847144912193109418018),(211,62266837902639098355761298),(215,9445818463005819003055),(216,1035923583082487970),(217,1035927981531652258),(229,8456454202),(230,11437481256048577101871),(231,1049443179064270998),(232,208913383727133),(233,128107333345477),(234,8892235968219987648678),(247,1058459173606678686),(252,1053958869158281303),(280,10920972421984172711972),(288,594281949503504278197575073860),(290,131405465313438),(296,1369121227842879528),(297,1369155862660497452),(298,1499295),(301,77380661380308926557708457),(307,1080961229026328744),(351,927845989125267614),(360,1040435979809628329),(362,1720571878760570927),(371,208914793013293),(373,628948502213190328919145218216),(375,777501304935034428973220593690),(386,6369414459848786694579663816376346),(390,118210252177591),(406,118477608298068373619736582),(425,188421),(426,8781695141206379839646),(432,42208019483164944730317928501348958264),(433,9372026982009962094644),(434,1044949476249747625),(444,8523751527),(448,24696987665),(453,119860459299015),(462,1459212463790161989),(467,112163609419970),(468,1080963974650716214),(469,1144024264971591767),(470,116561924391109),(477,12027664488512367419458),(478,56831109137904124992277285376623132694),(488,190088020883395858539125787256680535331430236679520425),(489,1035941177416278210),(490,1035945575865442498),(492,229253677752355),(499,14020606462196490043484),(502,117661166936149),(520,13135225826743384260676),(533,1144050659156279381),(545,13577312606038266601520),(556,14832804012),(557,1144028117624897718),(559,131404995747998),(565,140754200109225),(575,1080978823360118984),(590,881506398395621404264207106084),(600,120960574849045),(605,208913316880444),(608,93694961127440391994794022),(620,16175038669),(622,1878118152534450229),(633,628946084140262229470769823812),(657,2454406797853283582677597009608710),(667,571994494771393794046346641558),(688,1144050659156885630),(708,9408884439712907468966),(727,4464382312605236477972),(728,1342132618984276011),(729,90069069184355891866329122),(738,13577312605488443662409),(740,13355938164155175510058),(746,131952670515240),(751,16108069098),(752,132507057873052),(771,63473212942080005790860637184259653638),(784,8818602113212900843574),(785,6789190041979778793608),(786,1144046262788374758),(787,195720250826797),(789,14698602694),(792,1342130966160039973),(797,1085498917742428380),(799,55617081735402543207702664),(804,132507057766620),(805,1085495618200895697),(816,29621708125842119193935898),(819,2089209),(821,16712007863),(834,25501802541),(842,140200014848166),(844,195720317820963),(845,14295670920),(846,208913383776309),(848,11437233557519181594646),(849,28186476604),(857,14351864145614343290884),(858,1603340847549161545),(859,14499438098204019703812),(860,1769969080590188548),(861,14647012050793696116740),(862,14942159955973048942596),(863,14794631044877875544068),(864,12765570287955625025562),(865,107605761446326966176481300),(866,115461271246282647860666462),(867,11342626952),(868,3514709),(869,3547433),(870,121504155967544),(873,14315015698961427202052),(874,963886881912594516),(875,14610163604140780027908),(876,14794640053176776130566),(877,14942204997467551956996),(878,128149162370373057381564435),(879,14351918195407746891782),(880,1582216129875072045039775274549252),(881,14610172612439680614406),(882,233103042428978),(883,231453774987314),(884,235235811468354868127023104006),(885,3514711),(886,3514715),(887,3252501),(889,3252503),(890,1603402427918024807),(891,3219739),(894,3547451),(896,3383643),(898,3219749),(899,1541591888941272553707278082113540),(901,3252519),(904,3449129),(905,121510263562434),(906,544992184458739750),(907,12282134664),(908,3219755),(915,3350833),(917,25703579708),(918,3449141),(921,3547445),(922,3219781),(924,117111478722729),(926,3547447),(929,3383611),(930,3416379),(933,3416411),(935,3219773),(936,188185324230183448801647394820),(937,3187007),(938,193137688850243785514731831302),(940,2498855),(941,229254751731762),(943,11437233557518980358191),(944,13577312605488510902349),(947,3252551),(948,3481929),(949,3187019),(950,3219787),(952,3318091),(956,101167351193639),(957,3416405),(958,3449173),(959,4464364296557258113044),(960,3383639),(961,208912914022429),(962,3219805),(963,120960573808661),(965,1035941175671111782),(966,927840490963058740),(968,7379571416881771257943),(970,8634112153374935605300),(971,230284051237417362433687814148),(972,208914457665605),(973,114857103529442897447780472),(974,102816686710948),(975,9408956492909435535480),(977,67103500542409781338914974),(978,9445818463007429746864),(979,3481957),(982,210021687222382),(984,9445818460807802511536),(985,963886874597425235),(988,3383659),(989,3416427),(991,3481963),(992,927841590474686518),(997,1071983719337287846),(998,2089281327771555914135819929124868),(999,14056914439506498437162),(1000,954869784503271508),(1001,963883581633183830),(1002,1603340847884378153),(1003,824258248886730900),(1004,1387141124581662761),(1007,72544183072829204031111222),(1008,846777897163530409),(1010,140753663393999),(1011,886441843551989962457528729658),(1012,3984766966688788135956),(1014,140202162446517),(1015,968378385838825619),(1020,8043735249083731468372),(1021,345768095727900536770029436772633652404292),(1025,3137883),(1026,1085496718383702182),(1027,100064014278707),(1028,1711563576638349353),(1030,94569476980901),(1031,115463853326510728799469599),(1032,14899929271),(1034,1612350796187099174),(1036,1878054926387961875),(1038,14462490573459618586658),(1039,1085495069049020623),(1040,104576178997238185388007450),(1042,13423149193),(1044,4169270437872304300073),(1046,25503178860),(1048,7859249836836194402440),(1050,108208232837426736717086790),(1052,1720444882952609847),(1054,16108044397),(1056,1035932928931324066),(1058,14698602679),(1060,10920747242002669969446),(1061,17114579152),(1063,195720318378052),(1065,1116992771199557683),(1067,195728505659460),(1070,14295859381),(1072,109411956125732189210689610),(1074,115461271264297046370148446),(1076,139653681234029),(1078,1612358492768493606),(1080,1035950524204638402),(1082,118210520432786),(1084,1085498367583789254),(1086,1071983718196175011),(1088,14765695157),(1090,14429904991),(1092,208914457518133),(1094,3984762463089160765460),(1096,118209782390950),(1098,11437553315291949621286),(1100,140200014946470),(1102,945879890288338208386951086135),(1104,970579147049783351204070875202),(1106,113261375971486),(1108,113262516822174),(1110,118210520432791),(1112,1044948926493917320),(1191,963880283634868278),(1192,14295793845),(1193,14430027959),(1194,77380144830941916288123055),(1195,3121509),(1196,66528037535800),(1197,14462598659850004201478),(1198,1582191371073917402547305542893572),(1199,131403384914083),(1200,127008492937417),(1201,1720444884026351671),(1202,3383607),(1203,579412160151541566304198410343),(1204,544968543952085028),(1205,1541626551262151142884897198227460),(1206,102266125508775),(1207,188181697009966716149051817988),(1208,14499483139698522718212),(1209,1927017100693637863179502787624964),(1210,93695551328666912121307177),(1211,3984938122718229372978),(1212,128655075156022),(1213,3481959),(1214,12550840484),(1215,544997684500004920),(1216,1630363545428901930),(1217,102266796671027),(1218,14295793685),(1219,199018987479114),(1220,117110337872029),(1221,1630365194897940522),(1222,231452701007907),(1223,486422848576331802),(1224,195720318345252),(1225,1603335349118509092),(1226,3383655),(1227,414363605069635620),(1228,16712081640),(1229,17114521808),(1230,104575551794423932041486355),(1231,1040449724912836774),(1232,132506051117257),(1233,127008023060630),(1234,14295793757),(1235,51132928401425),(1236,19932323896),(1237,486442641329258546),(1238,195719982514212),(1239,544992184324522020),(1240,13208364209366475857993),(1241,3088753),(1242,1697919189308276784),(1243,3088743),(1244,3383679),(1245,4686017992406457630776),(1246,2924853),(1247,31132348864501445294366740),(1248,130307833176236),(1249,1153054008375967913),(1250,17114521750),(1251,140753663410377),(1252,104465887043734),(1253,34156102471260893316792361),(1254,210021687222334),(1255,14429708438),(1256,2040040),(1257,3416445),(1258,11363640238757300838436),(1259,846779546565255325),(1260,3481897),(1261,1914086473058533414),(1262,1724940787072729136),(1263,1153054008510185641),(1264,1720444884227965007),(1265,195720653889572),(1266,210015244378174),(1267,11437260581316170539046),(1268,25569468472),(1269,118210050850999),(1270,25703686200),(1271,819754099503210553),(1272,3449209),(1273,14295867593),(1274,1040453574143320214),(1275,100617059377302),(1276,3416421),(1277,14429937847),(1278,572023680512278584),(1279,1004372544013058104),(1280,3416373),(1281,17181909173),(1282,210015244394575),(1283,140754200436967),(1284,1612358492768493638),(1285,1071984270166909129),(1286,2924841),(1287,1071984270166646953),(1288,102816686727318),(1289,15532644931812305838116),(1290,196819494158374),(1291,208914793455708),(1292,196819964190790),(1293,1693453527530406009),(1294,16712081577),(1295,140200014946454),(1296,23891599365),(1297,128107333427397),(1298,1153025970023932053),(1299,210563725353028),(1300,1720444883556876367),(1301,11363446581224343371796),(1302,25502294108),(1303,23892639749),(1304,9445881516151193452734),(1305,1153054008375943337),(1306,1153054008510161065),(1307,25502294076),(1308,13208364211565834723401),(1309,13577312605488510738503),(1310,16712007861),(1311,59152836520664360950450671564995395588),(1312,983045),(1313,2097401),(1314,4464364289959383040008),(1315,3137917),(1316,25703579740),(1317,27918278712),(1318,24764162104),(1319,23891640325),(1320,117110337872022),(1321,999917328669417622),(1322,968384433152778421),(1323,70124486727690471777525896),(1324,1085495069048692899),(1325,963871487542149256),(1326,4685968441262798757943),(1327,3858156880637391879129872562009310750438457350),(1328,470968576149796767899684002923542193684484),(1329,112162535547028),(1330,1153061704688918704),(1331,9445818463005818880111),(1332,25502244956),(1333,11437260579666835972118),(1334,968387181260587166),(1335,13135162773048992120900),(1336,25502244924),(1337,195720251088973),(1338,126458065084500),(1339,1711467375210168427),(1340,117571246064808974679588868),(1341,195719647043657),(1342,15385620501941931622450),(1343,196270074069052),(1344,4464621033075992297528),(1345,23958741052),(1346,1630365194897940554),(1347,486442641329111076),(1348,195720318378020),(1349,544994935116857380),(1350,1071983718196240547),(1351,1720444884228071518),(1352,227055728476210),(1353,1612349146650828835),(1354,140750240538800),(1355,11363446581224343412756),(1356,1612349146651091017),(1357,1144006672784990245),(1358,14429905032),(1359,3481969),(1360,3449191),(1361,3137895),(1362,3449143),(1363,13208364209366475661353),(1364,195728975347780),(1365,572015983461122086),(1366,569483248557709473859642834972),(1367,1603340847884443689),(1368,1612350796187099206),(1369,202317723713616),(1370,15975132595802635272200),(1371,544994935116832809),(1372,66526627987512),(1373,66527701991480),(1374,572017632996999260),(1375,572017633064108124),(1376,25703448636),(1377,117110337872008),(1378,2089281327771039405301756061679620),(1379,170980635459634),(1380,3137905),(1381,1724940787072729168),(1382,127008492937411),(1383,101167352037439),(1384,116561655308375),(1385,508967238280904784),(1386,122060220588191),(1387,196828621234246),(1388,100617461989524),(1389,16712081589),(1390,16712081639),(1391,3449189),(1392,1720444882751512638),(1393,8560194574893215719588),(1394,267415602438437107638873694244),(1395,15705358435),(1396,32644797429120389653872681),(1397,9445818464107210014927),(1398,4685914397519326462002),(1399,7822320315492702863515),(1400,12349530271),(1401,141299929243814),(1402,127006881923183),(1403,38387564232380472663433271),(1404,1720444882482815007),(1405,1040435979809480854),(1406,11585127268431583174682),(1407,1040435979876753577),(1408,881511234947454604767563907076),(1409,3456766605433942619774236396823993001365864454),(1410,508967238280806460),(1411,508967238280642608),(1412,196819964190758),(1413,1085498367650898096),(1414,981901272838471763),(1415,3252549),(1416,110513268007060),(1417,37726237701609613682603340368872850858710633857028),(1418,1878054926186668085),(1419,25502916716),(1420,207996897813956154959459385348),(1421,15121510078609214046209153087049875460),(1422,206716306628649),(1423,21103076649220553042591711637287256068),(1424,1117009263874203721),(1425,13490266262),(1426,14430027871),(1427,1720493263679242311),(1428,228706942304350),(1429,1720444883825385566),(1430,122060556312777),(1431,11437553315291949621270),(1432,122060219670551),(1433,572019282264440924),(1434,2039977),(1435,12212086874558538317828),(1436,15121652085187000624538223610226065412),(1437,13577312605488510738501),(1438,9445818464106941358256),(1439,208914793455676),(1440,231454446207044),(1441,13208440772759499759657),(1442,209464213651524),(1443,4686017989107923009592),(1444,8560329686730864517286),(1445,1878054926790713394),(1446,9445818464107209818285),(1447,8560244123836442230920),(1448,1720444882952609823),(1449,127008023060663),(1450,574473699359205628662618013832),(1451,14647124667723489001476),(1452,14899929111),(1453,14429184023),(1454,14429905044),(1455,14351949740946371952644),(1456,13171227499348166475796),(1457,14093884491596361588791),(1458,1085496718383702214),(1459,1603340845535633449),(1460,70126184003807081819349128),(1461,855784546662473897),(1462,11363577187812761837597),(1463,1896069325031907378),(1464,117110606332085),(1465,128657222557782),(1466,1603340846676647972),(1467,136355146301539),(1468,1333096278779002897),(1469,69823399079013472785457310),(1470,1144031967324389459),(1471,125736217911864370571698226),(1472,14899929247),(1473,14499523693536048365572),(1474,1071983719337238694),(1475,12212095882857438904326),(1476,1085498367583903945),(1477,39881586526911834102874981430835085439),(1478,8855473082259450224692),(1479,128654940856372),(1480,64987585052534868943233160),(1481,486442642000461874),(1482,1724175665335251888982071854546948),(1483,2039989),(1484,28186607676),(1485,9150639029325103300719),(1486,9445818463007429755053),(1487,1751954682080706564),(1488,860288694569042056),(1489,23958749244),(1490,9150512897751291936888),(1491,7600842277073078861864),(1492,195720318345284),(1493,1270064574820999191),(1494,34156102471260893585268777),(1495,933445176447453751115191377970),(1496,15385025961370243866674),(1497,25501851693),(1498,195719982325801),(1499,118479416146543790858043398),(1500,195717969240100),(1501,1697917539570991142),(1502,11363613216609780801565),(1503,855785096552505507),(1504,1333096279584350215),(1505,1071983718196240559),(1506,12765570287405265166362),(1507,104575551798932480008347677),(1508,128106796474565),(1509,14462634706242028232770),(1510,11953981098307493601346),(1511,208914793062453),(1512,14056689230934203318292),(1513,1720444883825385534),(1514,115463853326510728799469615),(1515,1720444883556819023),(1516,122060219531271),(1517,113261375897751),(1518,8781505959233624285350),(1519,8781690615065019236521),(1520,1720444882751307807),(1521,851282596235452572),(1522,66524413337641),(1523,208913316675613),(1524,13624737989),(1525,120960574906568),(1526,12617949341),(1527,208914793062445),(1528,104466222612529),(1529,140752253984969),(1530,1080980466922553431),(1531,1878059875398467634),(1532,752757008528485587979675664392),(1533,6166585459806601243530703592038436),(1534,1720444884228071486),(1535,14093884491596361850967),(1536,1333096279584350225),(1537,1603343596932210761),(1538,1720444884227596335),(1539,1720444884227678255),(1540,202317723713553),(1541,2039992),(1542,963886879765110824),(1543,1607854893543809118),(1544,1657386792662163504),(1545,1004420926081917090),(1546,900812292571717672),(1547,249),(1548,72544183090872744565268586),(1549,1720444884026613847),(1550,14056842373115293614154),(1551,3121467),(1552,948295319537619351837998555195),(1553,130305551278274),(1554,16175038665),(1555,1071984270166581417),(1556,1153054010657964233),(1557,15532464787827211018276),(1558,8781618567368733704390),(1559,1085494518219399370),(1560,102816686727334),(1561,345766766378200390712891476132107337924734),(1562,1878060973500547109),(1563,960756322607697007355940175876),(1564,8519557934580154811990903322296373),(1565,131953878474810),(1566,9445818464107210014889),(1567,103366375415956),(1568,208914457780309),(1569,14905212431228647825442),(1570,14093884491595489140783),(1571,62128984391748),(1572,23891632164),(1573,837768498012176421),(1574,1657386792527847503),(1575,208914793324629),(1576,11584821019808027197466),(1577,127006345191593),(1578,1720444884227645487),(1579,628944270603886789641745842244),(1580,1121523313560445103),(1581,4605276765550311644441555680910001317462802438),(1582,628946084140262229470769709124),(1583,115465033918148490453106719),(1584,1004412131129745566),(1585,38387453497865138430525490),(1586,314470019054511214022663528498),(1587,1071984270166646959),(1588,4058770141606411051078),(1589,70126220762172394527023240),(1590,104465886994601),(1591,1080962875139088436),(1592,106663500832919),(1593,11437553315291882373142),(1594,1657439569421647980),(1595,900818889641467956),(1596,963869284424654900),(1597,1153054008375967917),(1598,1148531167496405044),(1599,77380144848943669944123561),(1600,963869284424556596),(1601,88255385108873683681992741),(1602,1085498367919587497),(1603,1603335349118591012),(1604,190088020816488176265545980349337470952405811975667780),(1605,8855274923878597517424),(1606,122060220784841),(1607,13873095594086592053374),(1608,210021687746687),(1609,1153053460902035656),(1610,118210252169385),(1611,103915929772194),(1612,1085494517682479270),(1613,2089298664070889265111775794298884),(1614,269893900405549592242462785540),(1615,60480320667690),(1616,145655974592827369775372087065332959723524),(1617,13691756731),(1618,1085497818096574677),(1619,1040435979876753583),(1620,1053958874460004458),(1621,13691756725),(1622,1040432681274646678),(1623,112162535547052),(1624,12550856854),(1625,1080961228892078247),(1626,11342626964),(1627,109963512184982),(1628,14295597204),(1629,1080961229026295973),(1630,8781695141206379913374),(1631,69823657405488098287272086),(1632,1040449724778799287),(1633,1148550412104351934),(1634,1148550411634589886),(1635,1085498917339250839),(1636,1076489519061254295),(1637,113262516953269),(1638,14020606488584768946228),(1639,132506654793897),(1640,1071983719337189542),(1641,71939609631197679930499218),(1642,1040449724778561682),(1643,7010591510958125162646),(1644,1144050660901961848),(1645,118210252169382),(1646,1080992568865161284),(1647,860287595661549730),(1648,118211325837463),(1649,127008492937390),(1650,6936804533563641110676),(1651,1860040527677186067),(1652,121509256863925),(1653,1080978823360086213),(1654,941365035351441603),(1655,8892371076208338976904),(1656,1153022671958966447),(1657,1153022671958958249),(1658,9371950412572107194489),(1659,544996034964029478),(1660,16175055056),(1661,112712626946228),(1662,1035947767908507733),(1663,1049459124130619589),(1664,117659959255191),(1665,230284051237439880431824666628),(1666,517290344499817235260082441842393050382340),(1667,900818889641484340),(1668,76775645036643200524779588),(1669,1053959968669909077),(1670,17181671519),(1671,9371765743541136859193),(1672,963886880973070394),(1673,1053959974776938602),(1674,7600914343464887763102),(1675,544994385361018921),(1676,14295728309),(1677,121510733381804),(1678,107603032057855374235811908),(1679,1080966173673971770),(1682,4464575970687882510377),(1683,103366375415972),(1684,112162468438180),(1685,1080981572541087827),(1686,1612349146919657510),(1687,1414164371814653978),(1688,1144031961552986185),(1689,14020642490993509072988),(1690,113262516879511),(1691,8707723493685574607012),(1692,1085498367919390896),(1693,208923317321788),(1694,9187564044324349452482),(1695,1080992568865448047),(1696,121510733324482),(1697,9445818464107209818287),(1698,7822239212209657339963),(1699,1603410122418716726),(1700,8597110584337776320670),(1701,345768095606171416524787968716080797171780),(1702,614088988509004592535862755396),(1703,1085497268072218799),(1704,12147933320),(1705,1049460773733605573)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475983,get4 s2475983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11fc04384550f45 0x34862f8857c8f47 0x23ca691c6af0aa1 0x252c46488df1052) (w 0xfac6914829920a 0x16926aac03f1a82 0x2cd601f8d55166a 0x34f4355842f0aa1)) (q (w 0x1aae01f8d41166a 0x306259acadf109d 0x20a64148865144e 0x20f42898b9702ce) (w 0x10bc33a854910cb 0x164c2c68595074e 0x19c41c78d410d56 0x1ab4521403f807e))) (q (q (w 0x289e58b82968d57 0x249a4a7c94f11e1 0x249a58bc90d09aa 0x1b8260cc91b09a6) (w 0x2a0c42b4d3d85aa 0x35064e98d3a9507 0xfa6aac31d1a31 0x1ac42a34d578cf2)) (q (w 0x170c3e78b3e9ab3 0x1174230858a8f9f 0x2a3c2f589dc9ab7 0x23b40b889689abb) (w 0x357e4a288d91186 0x350a541ca831289 0x1a3a6a1c61b0d4e 0xb041b94d619a7e)))) (q (q (q (w 0x34e42f389fd1ac7 0x118432a4d658d62 0x135c4714d6788aa 0x2524607884e9ad3) (w 0x25144a485c1128a 0x23440b888ba981f 0x185c5e18d4a9ad7 0x352e2898527002e)) (q (w 0x32262d38c6d1911 0x32242c88d4b0ac1 0x19c42898387071e 0x14ac00b85250cea) (w 0x35946a645618a4e 0x169c2f38d4918ae 0x15845118d4f1a72 0x144c031838f04ba))) (q (q (w 0x19c429286790cea 0x355c293852b002e 0xb1c4724561984a 0x322616982b698af) (w 0x11fc1e84d49835a 0x16a433886750746 0xfb460743d18a4e 0xe3c1e88d090856)) (q (w 0x19c429286750a26 0x168c15f87fa87a3 0xe3c33a867115ce 0xd841638c0c857f) (w 0x34242158c0f0fbe 0xafc2cb82eb1a92 0x5c1e883a11a12 0xe3c29385250a56))))) (q (q (q (q (w 0x158433a86710a26 0xafe33c8d5700c6 0x1522175c5c711fd 0xf4615f83618c96) (w 0x2b605684ad15dd 0x2b40438ceb0a91 0x354c1c484f50cf2 0x2b66ab82bf07a2)) (q (w 0x9741b842bf8d56 0x213c5b388c287a3 0x10ac42788d88857 0x2b9c12081428857) (w 0x90657385688287 0x5a27ac5931049 0x348a2b0c5270a56 0x2241d083a308fe))) (q (q (w 0x20f4414464b8ac2 0x1f7e2d28c59172e 0xe3c3ef85950285 0x167c4324143907a) (w 0x144c1c785250286 0x2b4031864b0ac2 0x19e415f8d570cea 0x1e8c2a440638ce2)) (q (w 0xe2433c83a10746 0x2b4031817b0d56 0x2b627880639aae 0x237448183111505) (w 0x5ee55e88d88287 0xafe48684d71235 0xeb21c4cb450d11 0xf426644f18b26)))) (q (q (q (w 0x141c03145618082 0x24a40fc89448b27 0x16560c78d2c83f3 0x33e2325c2551a29) (w 0x33742c980ad1446 0x18c27b838f0cea 0x19fc59a87f08b27 0xeb42c7883d03f2)) (q (w 0xe1c2638507071e 0x13dc33a8679007e 0x164c0568063086a 0xfc28384f0807f) (w 0xfe03184350b26 0x18e49f8a091289 0x2b636f871f04a5 0xf420fcc5070951))) (q (q (w 0x142468d44f18682 0x4c3c887d28d13 0x2e923c8c015002e 0xb9465747a38026) (w 0x1fee4e98b3e8fbf 0x1a42414c3c10719 0x11c432a48659492 0x292630c865488e3)) (q (w 0x30e2541cd3f0d21 0x11c45a4aef808e 0x259c2fd8c3912c6 0x2304577893a92cf) (w 0x2d0c459496792ce 0x259c46c88d71196 0x274c4bd89b90fce 0x1f743f187db13e2)))))) (q (q (q (q (q (w 0xb1c47047e79436 0x1db45db4967916e 0x2cd6283888095df 0x2d16188826b0601) (w 0x14945d2c50706c1 0x234416288e4981b 0x233c16288e2981f 0x135c0fc8c0e9873)) (q (w 0x282262cc6651872 0x313422587c91542 0x2fd65fa892a99bb 0x1b4a675c0dd0079) (w 0x2002684c5030a02 0x258c4774d1b8f7e 0x17ec47f4d239202 0x135c47b4d4991fa))) (q (q (w 0x11ec0334d4b91ea 0x1ac4344854a9a9b 0x355e66582b89aa7 0x11dc6558ccb06d9) (w 0x1ac4167847b0c9a 0x24f443689429acb 0x35be2928d129adb 0x1fee3fe8c210ff5)) (q (w 0x2a8454f8a3b1561 0x28ee2f487f10fe6 0x1f9a610c1711891 0x11f467c47e78cf2) (w 0x2fda6b9c5131ae3 0x35ac62582fb0932 0x31245348a710b6e 0x274c3dd85c71a3a)))) (q (q (q (w 0xb0456742fb93f2 0x21b43328bd3030a 0x2b3e3d787dd0ffa 0x2b9c2fd867905f6) (w 0x345c46b42fb8fce 0x2b9c17d87e79182 0x112c09e86e885f7 0x25ec4fe85770d22)) (q (w 0x19943ed89b90fc6 0x2d3434485469897 0x1ac423e85251a2f 0x35d42f38c4a9aeb) (w 0x342c625c4df0966 0x1f8c4ec897b0056 0x2adc0b886650b7e 0x2364461891d0592))) (q (q (w 0xbec451886f1276 0xebc592402b95ce 0x1ff45938a0885f7 0x172592c5fb0f5e) (w 0x1d8c3b5805500da 0x81c091839d0eba 0x29a453889870846 0x1eec68e8c491442)) (q (w 0x234a1cec9f913a6 0x1a3c25c88bd156e 0x1ebc3fe8b251412 0x137c2fd85c7073a) (w 0x1f9c2498ae707ae 0x141c614439d95ce 0x2c9628987e78d62 0x28043ec867911fd))))) (q (q (q (q (w 0x230c16486650fba 0x169c015839d11b2 0x2e0c134875a8057 0x2e43ab800f0676) (w 0x25cc03b895b16da 0x29cc5e9813d045e 0x27e450089b90c4e 0x21b433287dd0fb6)) (q (w 0x164a1ceca090896 0x2602593ccab086e 0x9e417e8ac506fa 0x12f41bf83ba958b) (w 0x2b143ad44bd8896 0x1d5c3b3833b097a 0x63401b80770dc6 0x4f422587bb031e))) (q (q (w 0x221c167807c958b 0x33dc0c789fd158a 0x27e451089d30bf6 0x1f8c4bd8a090fba) (w 0x19943ed89b917a6 0x27e44e9807c958b 0x3122567cacf16db 0x16ea5c1c86d0372)) (q (w 0xeec372837d05fa 0x1d5c3b3833b097a 0xe409e80770dc6 0x1db43b2433b8896) (w 0x17241be83bb0806 0x12e419d822d1302 0x48c3cb433b8896 0x29a45388423093e)))) (q (q (q (w 0x274c5108857176a 0xcea1ddc4df13f2 0x2e0c3d087a70f72 0x1ebc3fe8a0917a6) (w 0x2b9c1eb84df0776 0x312219dc2c70bf6 0x2aac3ff81b915be 0x221a0dcc5fb0d1e)) (q (w 0xb040dc833b159e 0x2b9c1eb8ac5058e 0x108c09189728373 0x282416a8bd3040e) (w 0x312442b8a6914e2 0x27e44e9897b1372 0xcee3ee87e30fb6 0xebc25c84c71179))) (q (q (w 0xb045b687af1412 0x21fc409833b0cca 0x2cdc02e43bb8a26 0x108c1038123088a) (w 0x312442b8a71130e 0x274c3ff8adf157a 0x12f634787fd0f76 0x1a3c3ff8aa11412)) (q (w 0x204c43f83bb0b77 0x169c26f85fb0372 0x111c02e41b98056 0x29a427b89a08777) (w 0x30622e4c51313a6 0x23ac4088757966a 0x1d962898665058e 0x17263b285c90fb9))))))) (q (q (q (q (q (q (w 0xe3c24f89511235 0x27e44e9885714d2 0x346459389508ecb 0xcac475830d1832) (w 0x199434982c1058e 0x17243b287dd0ffa 0xac2d381b91182 0xe6c2eb85688373)) (q (w 0x16fc41685468b93 0x1ac423e89d31896 0x228c26989290ecb 0x25ec16a851310de) (w 0x24a23dcc91d0fc6 0xb1c47684d31022 0x1ee6289891d0f72 0x25ce163881111d9))) (q (q (w 0x1ee64618b350f71 0x23b44088b251a25 0x144c4618665058e 0x1f6c4dc87b89343) (w 0x2b9c2d389a10fba 0x1ee60dc893b0056 0x181468585250ec9 0x1d96451886f0d1e)) (q (w 0x30941b785091955 0x1f7435887650582 0x344a3b2c6930656 0x25ce3328d6f12e6) (w 0x1f6c4dc87651239 0x83c406476592e6 0x24ec5738764901b 0x2aa42c947659186)))) (q (q (q (w 0x27e44a88593871e 0x2c9c5b849738fba 0x25cc33282c112a2 0xac0dc87b90eca) (w 0x1e0a015c5a715ce 0x112c29141b98632 0x4f45848577006e 0x1f8c4bd82d50d1a)) (q (w 0x148e2a987db1372 0x1d9601c80370af5 0x27e42eb87991751 0x109c2b4478393a6) (w 0x6343028b088f33 0xae33a802a8f73 0xf0466587ef034d 0x22f20d3c2cf078a))) (q (q (w 0x8bc0df497389a6 0x268611886910452 0x1a4a510c4d3112d 0x15da554ca29163e) (w 0x4c5d3443f887e 0x2af633b88fc9557 0xee630183b90aed 0x29a41ca85030041)) (q (w 0x274c40c88570b92 0x154c5a187af13f2 0x1de45e940218b8e 0x2db43d787fd10da) (w 0x251401088f1059e 0x20fc43b88ab127e 0x23740618aae8043 0x24fc33c89030042))))) (q (q (q (q (w 0x24844a285c7118e 0x1a3c55180628043 0x17ec455883f097a 0x82061c93f128a) (w 0x19d406185130fce 0x8601585a709be 0x1b52015c4a30521 0x37c26444bd87da)) (q (w 0xbb41ba45618ac2 0x5dc0f682208dab 0x7b63588a3282ef 0x1de625e881118b1) (w 0x2344441852317a5 0x1f6c4dc88d711b2 0x1f9e2e38ca88a47 0x1943588cab0da9))) (q (q (w 0xe7447e426184c2 0x23fc47b88591116 0x293c4448681050e 0x274c4bd87e70ad6) (w 0x1f743f1852313f2 0x144c26f82610ef2 0x354c130c67915ce 0x144c010859d007e)) (q (w 0xeb4130439d8cea 0x191c2a386890a12 0x842ce839d0c8a 0x2e92130c6750a26) (w 0x23c2130c2610a26 0x258c0c2832b056e 0x1ebc3fe886d0d22 0x19e448182e316da)))) (q (q (q (w 0x1a121cec93f0bf6 0x100a1d6c62712ae 0x16d4348844b15de 0x2a843df89b900c6) (w 0xe443f887f30fd6 0x240c0a18889072e 0x17ec1ce88dd0cf2 0x154c33a89450b8e)) (q (w 0x21dc455893f1226 0x842ce84df04c2 0x1ac4655836c80c7 0x1de20a1c26505c6) (w 0x16ea130c4bd0a4a 0x223c487836d8bf6 0x225c1b6439d9046 0xe7426a89291056))) (q (q (w 0x2114476436d962e 0x1a4c2fd8d490662 0x1f4130439d8d1e 0x303433282c11952) (w 0x2b7c4f889d30b26 0x2b9c1ce87ff0ffa 0x18c33a836d0cf2 0x1f626f80210b3a)) (q (w 0x243426b8c0d1235 0x18c33a836d00fa 0x8626f80210b3a 0x1ffc56f85930951) (w 0x30a03ec68f0a0e 0x137c03186750042 0x23e413588d28043 0xb8c0be81d680c7)))))) (q (q (q (q (q (w 0x280424e875a8187 0xd041b8426193f2 0x321c548436d9946 0xa3439787290f4e) (w 0x2a421cec1710592 0x5241b8444b84d6 0x148e26b8922893b 0x1aca2c9c4d71229)) (q (w 0x12643ad827904ee 0x148c48a45bb872a 0x19162ce85928a47 0x98c36a8d710b4d) (w 0x1ac428486891956 0x2d7c67386b28ef3 0xe7432288c88fcf 0x1de446f831104d6))) (q (q (w 0x24144a08553129a 0xe7601089230cf2 0x19143588c290b4d 0xe740108923129a) (w 0x141c612439d974a 0x25342d38cf50c8b 0x34c23bcc021073a 0x24541ce894d0a4a)) (q (w 0x8601087790b3a 0x24aa1cec0a10175 0xde448f477986f2 0x7ce0f981629033) (w 0x250a436c2c514d5 0x229c19d89578cea 0x8419dc3791076 0x2a8e33a8d3e94d7)))) (q (q (q (w 0x255a562c6791a45 0x2b144abc7fd16da 0x23bc16288db1546 0x19945fa82c1108a) (w 0x841bc8cd914d6 0x26e433a8d6094d7 0x255c3474ac58fb6 0x23bc16288db1546)) (q (w 0x19945fa82c1108a 0x8466c8a6b158a 0x33fc0fc495786f2 0x2b1633a8d3a94d7) (w 0x274c3ad88db04fa 0x12d42bb87af166a 0x2a8c53587790972 0xde42a9833b0cca))) (q (q (w 0xcec551807c8677 0x8466c85a112ae 0x66c311407d8aa6 0x15241f581f88337) (w 0x19e447e433b8a0e 0x11942a443eb92c6 0x2a7c33f863309ee 0xfac3fe880113a6)) (q (w 0x24f442288eb1546 0xfae49e85cd0a26 0x3062311c4d31235 0xcee28983eb0676) (w 0x20042a48a9f18e9 0x2a8c55f868f09ee 0x1d5c1f5c525127a 0x336449e85cd0676))))) (q (q (q (q (w 0x1d5e010807d0b42 0x1a0434281231a09 0x20044e98a9f0cfe 0x134c551868f0ffa) (w 0xfac493875711ae 0x20cc49e85cd0676 0x168426f807d113e 0x346203ec02119b2)) (q (w 0xcee4a8888119d2 0xa5a1f5c4f71101 0x16ec36947578616 0x19fc10385030ea2) (w 0x17242ddc9d30d02 0x22bc13d8a6b1246 0x10442e6887b1086 0x252c4fc89e30aa6))) (q (q (w 0x842d0807d1282 0x108c5d8879692af 0x1a0433f83190502 0x237c535c17313a6) (w 0x108c2dd87969547 0x1a0433f82070246 0x22bc26f827b13a6 0x17342a9887b1086)) (q (w 0x1f744fc89e30822 0x1f44a080211296 0x27e420889e31546 0x210c45784df0fba) (w 0x252c2e689410aa6 0x32ba2ddc02100fa 0x13dc0be854908f2 0x2282513c67f144e)))) (q (q (q (w 0x9d42bc8a150d6e 0xe543738153054a 0x2b7c20889e3092a 0x210c1eb8a270fe2) (w 0x17344a0855310f6 0x24bc52a88f31296 0x24bc4ab87af0582 0x2cd44918cf509a6)) (q (w 0x1f42dd86650b46 0xa9601085a119b2 0x27e42088a6b13c5 0x154c42188af09be) (w 0x237c4a585cd1282 0x228644481ca8823 0x15dc35b85f51039 0x12dc246848b142a))) (q (q (w 0x278c0b5827f0dce 0x210c45087f115be 0x1ebc2e6855310f6 0xb14422892f0822) (w 0x199415288df191e 0x168c0da84df0b76 0x844a5894119b2 0x85c0eb402180fa)) (q (w 0x2c54594407d8436 0xc605b8030854b 0x17d458482270c69 0x82208c97b153e) (w 0xbb41b940218ce2 0x17d616487d88b77 0x2076138831115d1 0x228630d834d0d3d)))))))) (q (q (q (q (q (q (q (w 0xdaa1f3ca2d07cd 0xb8c531495784be 0xb8c0bc829e944f 0x298e67084c8853f) (w 0x73a535c14501f9 0x239a0e7cd1501c2 0x2182551c8e509a6 0x154c46b48618ab6)) (q (w 0x1e662118798957f 0x1e8a567cb6f1259 0xc2574c34d069e 0xb0c46e40318172) (w 0x2c2623d8caa95df 0x2432592c79511bd 0x351447b4b2789a2 0x23442e3881c9653))) (q (q (w 0x23dc48e88e51176 0x1ab45218020903b 0x1e844c94b378042 0x347c4824b6f9522) (w 0x2e962e68ad29707 0x13ca5d3cb970041 0x13ce49189150732 0x2064488839918b9)) (q (w 0x2452279c4f306f2 0x251a5d8c9230732 0x17925e9cd3f0bd2 0x2e2c6194c0d8872) (w 0x34ac1bc8b7c9717 0x30ce645894a9833 0x1a1a0b3c1670041 0x19d45c54c4b8fd6)))) (q (q (q (w 0x59e0b38ba7166e 0x1abc26383e90a9d 0x840b38b370b4a 0x2cdc33a84f282cf) (w 0x13ce01081670b3e 0x247c4888d3f18d1 0x31a448a45a59296 0x16941bc8bd31246)) (q (w 0x131c33a83af107a 0x59c2cf8b3709e6 0x7e20b3c6710042 0xfe33a85df007e) (w 0x24320b3c167166e 0x2b7c60181190b3e 0x24f41888b3f0fe2 0x2e9c46b86751276))) (q (q (w 0x23f459b80211282 0xfc33881671236 0x10c432c403f966e 0x206449141678872) (w 0xfe01f89d083f3 0x1ca2279c48d14f1 0xc122d2c28f0896 0xbb45714a79813e)) (q (w 0x15e10f805695c7 0xeea02ec41900b9 0xd1c63643bb8832 0x228635388a0966f) (w 0x20425bdc1ad16f5 0xb5c6794b8b8a5e 0x2f4e1358c50974f 0x14da061c25f0185))))) (q (q (q (q (w 0x9ac4464537835a 0x29561698a54911b 0x73a056c0930159 0x293c58041cf85d2) (w 0x28fe5278a3e9603 0x2fb2191c32313ad 0x2dac0e749d7864e 0x2dae5f78c36839f)) (q (w 0xd923fdc5c30ff5 0x271c489436588fa 0x248449686b109a2 0x15a424f868697db) (w 0x1fac5f689490b9a 0x12041888a910f42 0x2fb6135892d1242 0x240a61bc7bf0dc9))) (q (q (w 0x24fc2a9803f17da 0x543e84bed807e 0x20e2628c013002e 0xb6c40e4c59948e) (w 0x2c2c3368a1d0c22 0xb6e12e86af0b32 0xdcc412834714b5 0xb6c4e882f10b36)) (q (w 0x248c40c825d0d5e 0xd1c51242db98a2 0x3745ed80cd04ba 0x209452d80ff01fa) (w 0x274417880990b36 0xbc613d80998d5e 0x20ec4538aa91295 0x1a1428085cd10e6)))) (q (q (q (w 0x1ff434e81b91112 0x3064548875b0fd6 0x144c16d82f104d6 0x9ec29585270a52) (w 0x26468f42db97da 0x14ac16d890504f6 0xb6e5f685290a4e 0x1a4c21385f7163d)) (q (w 0xa9434181b905ce 0x20cc435893d1112 0x1fac58a87fd113e 0xc444a0826b1522) (w 0x120413d809911fa 0x144c16d891b124e 0x2fb429485270a56 0x264235811885b7))) (q (q (w 0x2c9c4a086af04f6 0x14ac2a9891b124e 0x23f2178c5290a4e 0x2fb416d82f10aa6) (w 0xbc616e8cd685b7 0x77c0ed82370365 0x14ac04c8c6e88d7 0x14a446f88d70a4e)) (q (w 0x8e41b74099807e 0x7e448d452986ea 0x9d613a86ba83f3 0xaea2cccbd10d05) (w 0x125c147459b9152 0x20660768bda8cdb 0x77240ec5c711b1 0x166c18649d18342)))))) (q (q (q (q (q (w 0x1b822cdc0e505c2 0x1b8641b886f1146 0x287646b8c6f11bd 0x23cc512c3a911d5) (w 0x1de63bc89269553 0x23f2593c5c31ab9 0x2e5c04c4bd19706 0x266331867905b6)) (q (w 0xc2c16dc72b0d25 0x149433c803e8e57 0x179c04b403f8132 0x2fb6651836e8133) (w 0x160a229c4530a9d 0x247260cc587048a 0xf3c2634c518bd6 0x31a65238b3e98bb))) (q (q (w 0x15542da8d1b0d21 0x16122e0c5eb0b82 0x117e60c88a908be 0x243a1e5c3cb0719) (w 0x1612636c9110bd6 0x314448f4c6f82c2 0x8ec11b858498a3 0x1174230858298eb)) (q (w 0x2b06560868e990f 0x23ba52cca590029 0x309a645c90113ce 0x25ec50a4c278c3e) (w 0x32be2e68b04991f 0x25123f4c9850fd1 0x95c1b549858b8e 0x7241104257863e)))) (q (q (q (w 0xbc20e4c25f06d6 0x2f8c1b9422186ae 0xc4446b42f186de 0x335e1e1838c97c7) (w 0x24025f1cbe311f9 0x2da2670c8db0622 0x300443f4ce7808a 0x6942c44ce99106)) (q (w 0x33ce2aa844a8b13 0x244a0bac70502e9 0x134c43147058732 0x341610781f699ff) (w 0x342e47782c511b5 0x345647382c511a5 0x2daa518c6a71461 0x1f725b5cbef1a12))) (q (q (w 0x4ca684c6651a82 0x135c48841338ba6 0x134c4724d1b923e 0x348e6b488e49a3b) (w 0x33d2695c7051241 0x17ac5424d318ce2 0x240c44688dc9a83 0x238444488ca911b)) (q (w 0x23ec44488d49a8b 0x65c3ac82509a93 0x53e0a782270406 0x334a017c2f3005d) (w 0x120c49c42f381be 0x115c230854e8eb3 0x1b5c5ab879699a7 0x1e6414083190eb6))))) (q (q (q (q (w 0x274c2aa8a6914e2 0x27e4624816b0c4e 0x2bfc0d28b488c4f 0x5e40ce81da9aa7) (w 0x35a601e80ef1abb 0x19a3bcc779125d 0x2c42672ccab19ca 0x22a41b54d6f85da)) (q (w 0x224042825903ba 0xdac15a81b29aeb 0x7726bacd7503ba 0x19a6bbc1a304b2) (w 0x10bc6bcccab12ae 0xf0c06283f507e6 0x36c0a2807f1622 0x165c176804518d6))) (q (q (w 0x283c50580ee81b7 0x35bc1fa80bf08ae 0x35dc06d8bdb078e 0x36e17680450b2e) (w 0x32ac033825f1ae9 0x2d3a217c0ab073e 0x295c00a8d69078a 0x2742507c01d02f2)) (q (w 0xf045ed80ef04b2 0x2ac21783f3077e 0x32405f80c5141e 0x2c4406d82ed008a) (w 0x11e4033442f85da 0x2da4070846b02fa 0x36c062808701c6 0x10bc1768b11008a)))) (q (q (q (w 0x274400e8b5493a3 0x10bc04380e30e72 0x1522217c0db008a 0x1ce623c83f10e26) (w 0x274624184811249 0x35e40a3801d0e71 0x11e41f84a57828a 0x35e452b80ab073e)) (q (w 0x51c2a44a57828a 0x2da6269877896ab 0x212c635c1f919b2 0x2c440628a5707d2) (w 0x36c1768045028e 0x296c217859f0b3a 0x289a1f4c2ed008a 0x3242578881086a))) (q (q (w 0xfc21f4c3e9095f 0x14cc0e743bf877e 0x36c635884b0696 0xfa4257859f0b3a) (w 0xd1c6bc41cf885e 0x73c239847917b6 0xfa40708d6f018a 0x14e426341cf85da)) (q (w 0x2f6c296873887d3 0xe7c05581790336 0x11458880c51af2 0x10bc0e980e305da) (w 0xa5a39cc1cf0676 0xf141f8846d1956 0xf40bc819b17b6 0xbb40628d78944f))))))) (q (q (q (q (q (q (w 0x251252bc2ed1622 0x31ae4a4893f102a 0xf041f88ced14ad 0xbb40228739144e) (w 0x1ce60e780e301be 0xe3421484510825 0x31458844139446 0x34dc0d9445185da)) (q (w 0x32ac033817d0186 0xf0420983f1073e 0x167c0108045003a 0x39419d80db085e) (w 0x30b2209c451039e 0x66c5ed83e90c4a 0x5e451181d30222 0x177c209803d144e))) (q (q (w 0x37c2ce82ed008a 0x36c0e7833b01c6 0xfa206dc739085e 0x4461a68bdb078a) (w 0x20a20e9c67706b5 0x19c01e839f0816 0x90c0eb80c302f2 0x11408881d304b2)) (q (w 0x37c22880e505da 0x1ce406d81cf01c6 0x26dc50a40c39646 0x2b8c0cf818081b7) (w 0x30c13282ed19de 0x29ac0e44111808a 0x44410e820f0436 0x9946778ae3114a)))) (q (q (q (w 0x44602282ed1aee 0x6061d883b312b9 0x7260b885cd1425 0x1e20e7c1a5133d) (w 0x1f8403340798b9e 0x107408d8c9c83a7 0x1a520ebc67f0d06 0x31d44aa420f8342)) (q (w 0xec64e88b0c873f 0x245a1e2c5c71265 0x19c41d8c3b113a2 0x79418043e996fa) (w 0x104e5098b988817 0x10be44d8671115d 0x268c5c480e3198d 0x167e18584ba88a3))) (q (q (w 0x321c60c81470995 0x13140a38c188b9f 0x37c52c803c8c4b 0x283c020473981c6) (w 0x11417480e301be 0x20a62868b2c8fc3 0x1e4423e858f07e9 0x5c00980410076)) (q (w 0x11f41fa48a5802a 0x5c00980410076 0x132c3c84955802a 0x4c0208bdb12aa) (w 0x25563d18015002e 0x26ba4cfc01514d9 0x167455582c902e2 0x22043c6899f0f22))))) (q (q (q (q (w 0x129c07b499f871e 0x5c009803b17b6 0x1e2e3c5899f002a 0xfc24cfc8750fa5) (w 0x21d43c849af88fa 0x10401d878b135e 0x1e8c00a80170026 0x132c452478b92aa)) (q (w 0x4c0208bdb0f16 0x1063d18015002e 0x1043e884d3133d 0x1e8c00a80170026) (w 0xec5ed80fc8083 0xb0400a80170026 0xec5ed86c68f17 0x1e4600b80150026))) (q (q (w 0x1f02452c6cd1101 0x280416c80b1152e 0x1f7455580fd01ee 0x22943c686650f22) (w 0x2f6c3e984d30fa2 0x5c020801f0076 0x1e8c3c580150026 0x54009801710ea)) (q (w 0x5623c88308027 0x4a00bc0c701ed 0x1abc009401f9486 0x16745854013803e) (w 0x16741fa401f84ca 0x7fc0f5403b88fa 0x2252020c30715fa 0xa5a3c5c2c7031e)))) (q (q (q (w 0x1fc009478d901a 0x4a03fc0830102 0x424182408186b2 0x1e4617689de8107) (w 0x8ce34782330d25 0xd401b86a110a9 0x14ec29c80128f47 0xd642c480128a77)) (q (w 0x47c58c435986ae 0x5ac002800f051a 0x254421a800c801f 0xf043f0400d9102) (w 0x16262418b92851b 0x2cba01dc0450075 0x12fc59747d196b6 0x12fe4dc89651072))) (q (q (w 0x26e44b287d11071 0x1a94297869e8fa3 0x38c52c8cd48fa7 0x207c26384c901be) (w 0x1f86169830c81bf 0x203647c827111cd 0xe1420e82011635 0xc04273868702b2)) (q (w 0x1d1c3c787f10606 0x8061e3887882b3 0x133a1c2c18f0e29 0x185400944cf9826) (w 0x13e449c481f8c2e 0x164440248319246 0x25b44024875834a 0x328c1a1837090f3)))))) (q (q (q (q (q (w 0x267e13286d492ab 0x193a4d7c6810616 0x16f24dbc5db08f6 0x241243cc67710f2) (w 0x134c49149d18cee 0x21e2507c92f13bf 0x1942ed86530852 0x145c62c44298c16)) (q (w 0x23449246538cfe 0x20ac49788f91256 0x74a43cc863112e 0x74e17189891956) (w 0x10de21b84390951 0x332c168498983a6 0x164413281d89447 0x290e2f58948944f))) (q (q (w 0x4a52bc14501f1 0x187c0094a6d8686 0x296a555c61d152f 0x321c60c4ae3828e) (w 0x173e2e784c6961b 0x32e065850f0959 0x143e2658625098d 0x1612312c3cd0b9d)) (q (w 0x15224afc1a912be 0x187c1244b198a62 0x6a600981a903de 0x9261a7834d0025) (w 0x16f22aec55d1695 0x1a421c5c6750716 0x3582199c6050666 0xf6435d4b2d8cee)))) (q (q (q (w 0x24441bc890c9697 0x31c09584ac96b7 0x1f2e30e87ca895b 0x2b1e1388ac713cd) (w 0xe4e35b839312e1 0x2df62a98559032d 0x10fe2f9843f0c65 0x4a2f9cc1d0cfd)) (q (w 0x4a308c60f0c22 0x4a5c4c45d028e 0x7842de4b998a6a 0xdd411c826697b7) (w 0x14cc5cc4c1386de 0x200e40184e69733 0x33c260cc1050605 0x309465b4c1d84ba))) (q (q (w 0x30743f2801301c2 0x25ce18689728fcb 0x26469c4c2d8692 0xcac1a5835d1192) (w 0x13dc185805712e6 0x30b400984770fca 0x144c67c4973983a 0x1fac4dc8693190f)) (q (w 0xcfc46488b70d3a 0x25cc1b7832b0696 0x11dc3f284f71166 0x22ec60e8c2d0026) (w 0x11dc6b3854e92e7 0xdcc02b83490026 0x25cc22c826306ea 0x22da3f2cc1d0fca))))) (q (q (q (q (w 0xd2c19f88c90232 0x30b665982b692e7 0xdbc4b98217842e 0x22cc3f2897306e6) (w 0x32c406e81148fcb 0x834184867904aa 0x3761b58c2d00c2 0x22fc4618c6917fd)) (q (w 0x37418586790cee 0x22dc4b9830d117a 0x231435488c90232 0xb044f787e50d62) (w 0xde446041199166 0xc362e388c2841b 0x9743f2c34d06e5 0x39412a853692e7))) (q (q (w 0x1ac41ba45379122 0x1dc28e83ba985b 0x111c0f4871d0ee2 0xeee3ac892283d3) (w 0x237a01ec0e70079 0xdc2073c90504d6 0x9ac4594759869e 0x2ca44914771916e)) (q (w 0x22fc24188ba9653 0x2bc6578801298d3 0x160a650c3ff1941 0x2e8c2b84cb3879a) (w 0x2cac17d8a089747 0x33542628afa85f7 0x2c3415a8cbe9413 0x161e66083490b0e)))) (q (q (q (w 0xf3c40881490b35 0x1fbc504459b92a6 0xb8440889530b36 0x166e33b894285c3) (w 0x1fbe1348171150d 0x282603080c71971 0x32ea57dc0c915b1 0x12642b442398472)) (q (w 0x1caa24cc65b0cfe 0x9344ee472b8656 0xcac1b7424d980e 0xdd411c836e93bb) (w 0x32de67e891a8473 0x22ea1eac01d07a9 0x3ba65cc8bf09f2 0x6408a40ef8032))) (q (q (w 0x45600d81148033 0x1fa00dc01b0199 0x30403f40bf817e 0x1fe075807e8183) (w 0x354a066c553087d 0x51c66440eb85ae 0x10fe1e485ce85af 0x1adc371832d0815)) (q (w 0x1542196c2710d76 0x307c5a2440b8d52 0x4f41774c1f9112 0x5ac1c94cbb826e) (w 0xe4e35c856b0ad2 0x98632d865f04c1 0x32fe13780b70521 0x144c2628af50d1d))))))))) (q (q (q (q (q (q (q (q (w 0x2bd626988f6898b 0x27d2663c7831a79 0x310266ac53101c6 0x2dd2676c8f71876) (w 0x131a2e8c5d102de 0x9841ec4cef8a5e 0xf24315426182d6 0x147e28f89e099e3)) (q (w 0x25824f0cab50f55 0x1ac43c84ab58a26 0x278c14086809a7b 0x154c4fc89d30eb6) (w 0xc640a58ab89aa7 0x26c20a5c269058a 0x9a44074d618c06 0xb142d74d69858a))) (q (q (w 0x305c48188e11306 0x4bc04845af919a 0x4be5a482b68123 0x17e514860300bd) (w 0x1b4c03c81730ae1 0x33e46a18b9880f3 0x29963548a649453 0x2be05781410229)) (q (w 0x6605781410031 0x8f40b08d050f39 0x284415b80190612 0xc7419182cf067e) (w 0x163c23a864e8033 0x4565cc869e815f 0x5063588cab06dd 0x58604486190229)))) (q (q (q (w 0x4a11ecccb0fc1 0x2612191c3470692 0x243a3cec2c90d56 0x171c48e4d058b8e) (w 0xc343ce881c9aeb 0x2b6c41e479d907a 0x171c4944adb8f3a 0x35ee22c84aa9af3)) (q (w 0x35f61928cab074a 0x34146ba8b710192 0x2b6c4c284d509a6 0x35fe6bc82c10f3a) (w 0x1e946b38a530b4d 0x36041ae82969b03 0x21040ae823d01ca 0xa5a6c0c8910fc2))) (q (q (w 0x21040ae8d8106be 0x16fc6bf87e11122 0xb1c4bc82c1107a 0x1e741868adb130a) (w 0x39466084ca9083 0x3606358883c9aff 0x11c6655835d08e1 0x35d26c1c4d51af1)) (q (w 0x34142388b7109ae 0x16fc6658d81015e 0x1e7412a881f0582 0x2b6c4c282c712f2) (w 0x332e41e8841061a 0x4c10084d51a09 0x332c3f08ca71af2 0x25e44208255103e))))) (q (q (q (q (w 0x1e7456d8985058e 0x1e7641e82c1061a 0x1ac423b85271a2d 0x171c2ec86e09083) (w 0xf341e7873895b7 0x4c12e86508e73 0xd3c6624ccb903e 0x207c5758cca9a2f)) (q (w 0x2e841b74aeb8d62 0x2e861728cab018a 0x2ae2665c26308b1 0x1e943164d818f3a) (w 0x1a9c524462d8ca2 0x11d623a83f49493 0x20f42c7881f0b05 0x2964675458381c2))) (q (q (w 0x160c1e383c301c2 0xae22c1c83d0b1e 0xb642c18a598646 0x185410045839a0a) (w 0x20f468285830403 0x20f456e898509aa 0x14b429880128b07 0xad615a858a95bb)) (q (w 0x35fc4a98b7b19b5 0x160c6bc4d7f84aa 0x5c44d045839afe 0x17fc1b688fe9aff) (w 0x26e412e883913fa 0x20f435886650fb6 0x361633c82ea86db 0xdb4198851b078a)))) (q (q (q (w 0x26e42c1897913ca 0x16443ce86650fb6 0x20f42df8d4f08f6 0x2074172814086db) (w 0x11ec1b68adb0296 0x25e42eb85bf1a9e 0x1f7450082230b06 0x20f42c8879d0cca)) (q (w 0xdb643786068297 0x353c23d8cab06e1 0x52c6b4881d0d62 0x19943ed89b912ca) (w 0x1e742c189790b7e 0x52e41e825d0b22 0x163c68287d31b05 0x21a230bc83d0c2e))) (q (q (w 0xdb20a5c6170296 0x2b6c024831502da 0x27941758271101e 0x1f6c4f889b912ca) (w 0xd041a688690cca 0x18bc111814b0656 0x160c4bc85730bae 0x52e41e85910f3a)) (q (w 0x13ac27483830015 0xc540aa80d10276 0xc1c4f382ad0cfa 0x1d143a589650606) (w 0x1d413887dd0fb6 0x19c41e28665020e 0x25e42eb812d06b6 0x176441b82eb0656)))))) (q (q (q (q (q (w 0x1b8418a8c188017 0xd3c1e280130876 0x176419585d70ce2 0x1d4303886880eb) (w 0x228c00589e70316 0xbac13885c710de 0x160c4bc85730c5e 0x25944dc87dd0e8a)) (q (w 0x1e740a586650fb6 0xcac41e8591061a 0x20746aa8ca88017 0xf1203acbd504d2) (w 0x20f42df851d1082 0x228c03a836c81a3 0x160c4bc85730c5e 0xcac34980d112ca))) (q (q (w 0x21a41a1881f0026 0x1f6c4dc800b0ce6 0x1e742c7814b0cca 0x2e2e3883d0b22) (w 0x30bc20a842d0a8d 0x144c28b8d79159a 0x34641e8477078a 0xfe42448c2f1af1)) (q (w 0x2ae408d84eb09d2 0x1a4c19c8adb09fe 0x45443480d10466 0x160c4bc85d70d62) (w 0x1f6c4dc87dd0e96 0x16443ce814b0cca 0x185421d83c50016 0x180403a40d1907a)))) (q (q (q (w 0xcdc138869105d6 0x19342a7407597aa 0x13fc55c830b06e2 0x146c358807515b6) (w 0x175c2898cc510d2 0x25944dc858312f2 0x1e742c786650fb6 0xf14005883d0b22)) (q (w 0x52c0688013025a 0x10144378b868277 0x13a41c184490b5a 0x13fc55c811b09d6) (w 0x2d5c62d41558092 0x357c134800f0cfa 0x1b5c6ba8d55103a 0x17fc41b85d909ae))) (q (q (w 0x55456d806d00e2 0x8cc4fe883905d6 0x25e42b985d70c5e 0x1d2c50086630b06) (w 0x19943ed89b90fba 0x16443ce858f1a0a 0x4c09683c5107a 0x1c609d814b01a2)) (q (w 0x21a430986a70229 0x2c41e814b00e2 0xdb41988d848017 0x1d42b9862f025a) (w 0x2594005867110d2 0x1e7433287db1372 0x25e441e858f0b22 0x1c62e388a30b06))))) (q (q (q (q (w 0x1c440f88410025 0x20f42df814b0016 0x20f42df8aeb0017 0x34629a8d1680e3) (w 0x43c1848c6f03ed 0xcac19882eb1946 0x34443480750c0e 0x19943ed89b912ca)) (q (w 0x171c033886f1146 0x1e7423e847b04c6 0x1ac461e864f0ca2 0x15cc41e862f0b7e) (w 0x214005858312f2 0x255203ac071025a 0x153c358864308f6 0x258c34782eb0a26))) (q (q (w 0x1ac42f387db1372 0x1e74332410f907a 0x20f43098869021e 0x160c4bc807100ea) (w 0x43e2988b8080eb 0x11f468284d51af2 0x1ac403a82650cb2 0x20f4038800b0b7e)) (q (w 0x2c50389848017 0x261441e86ad107a 0x276c39d400b8016 0x1d623b8a4880e3) (w 0x186c23e85a70ca1 0x11642a5413b9a86 0x5b626b8d048297 0x62e41e86b1138e)))) (q (q (q (w 0x7de29284d31af1 0x7c56d879d02a9 0x139c2f381350892 0x1a3c34982330d82) (w 0x175c41e89b90e02 0x1e720aac48309f2 0x199418582c11386 0x5543f587db0976)) (q (w 0x5b423e8a2910d2 0x1ac42df81f7078a 0x5560c58513107a 0x32ac0b6c2c51039) (w 0x6bc4f8847b0cca 0x1a4c4bc80130ffe 0x1b5419583230292 0x144c13287911ace))) (q (q (w 0x21a42df883d0d62 0x4c0a380168317 0x1944131825d00ce 0x11f423b85a7104a) (w 0x116200bc6b108f6 0x5c2a881f7969a 0x62c3ce89fd0bce 0x5546ba866310d2)) (q (w 0x20f400586b10a26 0x1e4409d40178b7e 0x5c5cc825d069a 0x1ac4331800b0b7e) (w 0xc2c6c04017907a 0x4c1a787590f22 0x13dc0a582631142 0x5c2a58cf908ee))))))) (q (q (q (q (q (q (w 0x5546ba883d0d62 0xc2c12383708277 0x169c55c86510c5a 0x198c41e85bf0f3a) (w 0x5b455c418b8016 0xc8c1858cab12f2 0x4ec0c587910daa 0x19413184f708ee)) (q (w 0x271c0a5854b19f2 0x1ac40aa8d75002e 0x13fc0e84017907a 0x99423e8c7e8277) (w 0x30407d41558d62 0x2614355883c82db 0x2dc20e8c0170317 0x14c456a42eb85a6))) (q (q (w 0x2fc67580fa861b 0x11f41b283f7070e 0x3f207dc0451aba 0x298a146c045051a) (w 0x28721b2c53b191a 0x2dfa170c68b05c2 0xcc435786690582 0xbd417089831196)) (q (w 0x268c41242e193a6 0x237450d80e5153a 0x27c43458a1d05c2 0x33c463b42e18fe2) (w 0x28744688c4111aa 0x237446d85cd0d16 0x18e40de83e486db 0x108c23483af0ae2)))) (q (q (q (w 0x1da446a87970c56 0x1f8c04689f9153e 0x220c42888170fba 0x286a0dec4930b9a) (w 0x209446781bd153a 0x2d4c50d41bd9166 0x6f467888d5011a 0x214440b88dd06da)) (q (w 0x2ecc3458a1d1106 0x17343408315145a 0x6f660b88db05c2 0x34d2170cc0311c9) (w 0x114c649436d848e 0x311a1c3c52f098e 0x19dc49943c589f2 0x11260c287ca882b))) (q (q (w 0x114e2fb851b13f9 0x145628a85190dc5 0x146605d800514f1 0xdba2c1c239052d) (w 0xd2c16c8a95042e 0x27dc2968012842f 0x16b6072830d1022 0x4c4ab81a100f9)) (q (w 0xe64427407d8646 0x180606384aa8343 0x185e49a85eb1265 0x18ae04480850a79) (w 0x245a316c23706d5 0x13e448e46438ff2 0x291c620464d9266 0x129404f86b88cb3))))) (q (q (q (q (w 0xe5420246ad988e 0x256c3b686ad0832 0x1a4c11985f7026a 0x26e43f8877d0d1e) (w 0x13a42e6867f0fd6 0x173467e867e8d5b 0xfec4ad46af86f2 0x155c0848b1b0d72)) (q (w 0x86c093806687f7 0x2076653864a8ff3 0x156441bc2771521 0x21a64d986389083) (w 0x82187c30f0609 0xb1c46449798b22 0x277a4d1c8f3130b 0x19c460b894d0a0e))) (q (q (w 0x11ac00e8b4e9367 0x1140be82e9051a 0x5f4687895882fb 0x248c26b8915108a) (w 0x8427b86890a0e 0x24bc4a58c17129a 0x2aea0bec6711366 0x42c252428d89ee)) (q (w 0x42e4b8841d084a 0x107603280610a21 0x30b41b98057035d 0x2ae20d7c25d0d62) (w 0x155c5a5442589fe 0x9ac3ad88471016 0x4342d88bd288d7 0x1d1423586f90e36)))) (q (q (q (w 0x222403580690092 0x11ae135875b13a6 0x11ac05b85650525 0x274c4448a010eb6) (w 0x11ae135831109f2 0xa3c42282c5110d 0x11ac240849b112e 0x226c500831104d6)) (q (w 0xbc43f446b89f2 0xc44135829302e2 0x19aa344c493007e 0xb0c44380ff09ea) (w 0xbc43f87d90582 0xfc34480b11402 0x13e444d846b1156 0x274c34e84931402))) (q (q (w 0xbc26e8892805f 0xfe2c88c3c805f 0xc12235c4d5111d 0x138c5ab84dd8e36) (w 0x15943ad86751136 0x22243418a7103a2 0x211c405874513a6 0x2c4025829302d6)) (q (w 0x2804188826b005e 0x13d61bc88ae805f 0x742335c9d3179d 0x1cc08646898b56) (w 0x222433781d08d3b 0x5445e946f993a6 0x192a405c4e316ae 0xd2c450869f0c32)))))) (q (q (q (q (q (w 0x20fc4ae464b85b2 0x11dc22f484790ee 0x26ce4b98b9892bb 0x1a264e986891111) (w 0x4ae09584570a99 0x247a22bc4d31249 0x2d124edc9350976 0x202c61a4a078c62)) (q (w 0x1a0c444874504d6 0x16c2405c9d30622 0x4d45a28d2f0d3a 0x126c05b875b021a) (w 0x1a0c444874504d6 0x13e44e981b90622 0x1bc438e8519060a 0xf6435f86db0df6))) (q (q (w 0xbc3a2826b0d0a 0x4844448427004a 0xa4c4e983110d06 0x7442d58a010622) (w 0x146613589d31112 0xbc37886850d7d 0xc443418889084e 0x126c05080bb13a6)) (q (w 0x1a0c09080250a32 0x9ac188829313a6 0x1ac454a40a19402 0x462090c2650177) (w 0x146613d82c91a7a 0x195c3d880570c75 0x30b42d8c4770f4a 0x13fc40586d68c77)))) (q (q (q (w 0x1a0c2138027005e 0x274c44482090622 0x28042fa469d8142 0xc34483048f63) (w 0x126c3cb869d09c6 0x1c743a28a01051e 0x15943ad82090db6 0xc443418889084e)) (q (w 0xbc050802713a6 0xc44562400384d6 0x21cc34e893513a6 0x1bc5af46898cd6) (w 0x29c2718797021a 0xcac5a28d2f02a2 0xc3ad81190f22 0x9ec35887b10aca))) (q (q (w 0x1b4c344874504d6 0x82401786bf0df6 0x22241888683084e 0xe050802713a6) (w 0x4340398135140d 0x9ac5388305014e 0x1c7435f86fb0e8a 0x109c01780270db6)) (q (w 0x222410483110d06 0x1462037c0a113a6 0x4745de83030656 0x9ac34186890006) (w 0x1d1450089d30622 0x1ac419582f08007 0x4745de83030582 0x9ac13d82f5022e))))) (q (q (q (q (w 0x25243a28a010622 0xe72086cc170cd6 0xb34147875b0936 0x9ac19881710aca) (w 0x1afc3a086f11402 0x8240178003021a 0x22241888683084e 0x4d6050802713a6)) (q (w 0x1594405806f0eb5 0x1b5c60b887704d6 0x2841048027005e 0x22241888683084e) (w 0x4d45a2815113a6 0x274c1888683021a 0xe00180a10e8a 0x1612037c5070a95))) (q (q (w 0xcac090410d96f6 0x4745de83031a1e 0xc44135827b0d06 0x25343a28a0113a6) (w 0x19ac001894b182e 0x29ec4b5411d8df2 0x24544a085530aba 0x25e42ce85911272)) (q (w 0x4d643d802713f2 0xc0c104c32b1a79 0x19ac001894b0e8a 0xbc6188826b0df2) (w 0x18ec0ec8a571151 0x5ac09a82ed1a7a 0x99408e802f02e6 0xbc404f80b10d62)))) (q (q (q (w 0x252c500826b051e 0x2840b28c170cd6 0xbc637c80030622 0x7f449c81090269) (w 0x2d14697897902a2 0x484191832b0c76 0x1ac417882c11a1e 0xbc3a2826b04f6)) (q (w 0x47460b894d0142 0x19ac001894b04ca 0x17d446440a18df2 0x1be4001894d0142) (w 0x2612050ca01182e 0x204467888f302fa 0x134c26b892f122a 0x256428389231a62))) (q (q (w 0x13dc60b894d1296 0x4d61728c2c823b 0x34a20a8cc0504a1 0x19dc4b6815f00ca) (w 0x2fc009840d0b7a 0x5f62c081ab035a 0x6b62c58cc90575 0x134c0fec0c91125)) (q (w 0x335454b858a8577 0x224c26b888f0792 0xaec44b87cb0192 0x7140c281b519d2) (w 0x132a178c093011e 0xf342c584c705ae 0x19945d78ab885af 0x22bc138889b0662)))))))) (q (q (q (q (q (q (w 0x19dc337888b0cea 0x594178829d0616 0xa760da8ce916f2 0x223c26a8891112d) (w 0x3b466442f18b1e 0xf242c584cb073b 0x225c15d8ad8884f 0x221c17885a9084e)) (q (w 0x2de414e818502ca 0x1f8c4ec8ce9038a 0x24c04786630cca 0x1f241c0429d836a) (w 0x16344538ce90e22 0x2e5c0da829d1156 0x222a14ec29d1156 0xb0460543818cee))) (q (q (w 0x21145104427853a 0xbac44984f91136 0x126e340867f0616 0x1784412817d0e2d) (w 0x18e4453858f05e2 0x25424d87f3153e 0x356a178c2550126 0x33e4009871702fa)) (q (w 0x1ac46b28c1d104a 0x16fc2e688a70b1e 0x220c4eb825505e2 0x22ac16382c9110e) (w 0xa7416081b5084e 0xb244d48c0082fb 0x5f4402429d9156 0x24c04781c085e3)))) (q (q (q (w 0xbc1c0442782e2 0xbc40c284270e1e 0x21a4332402f9106 0xe0619182b685e3) (w 0xb0c0c2812f110d 0x1c4460081c10582 0x5f4049808f0f92 0x173431c888302e2)) (q (w 0x24c04a802f114e 0x2c3466484cc805f 0x225c1e48a0b19aa 0xb0e455889309a6) (w 0x109e1728d7d16e1 0xb0c21f88970576 0x1a6c44942c39156 0xb0c447882509ae))) (q (q (w 0x18dc45342c39156 0x24c04a85e70c16 0xbc51e82c28937 0x29da017c1b502fa) (w 0x1b8433287dd13a6 0x134035804900d2 0x5f6017804b00da 0x222a0fec4d703f9)) (q (w 0x120c3ad827112fa 0x224c4438cf11136 0xaec44b80c91122 0x7140c281fd111e) (w 0x19943ee87e313b2 0x24c047817d0aaa 0x124034802f0dc2 0x12c036804d00d6))))) (q (q (q (q (w 0x225c52a888e82fb 0xa6c161c2bb03fa 0x5f416082c7110e 0x132e60b88aa82fb) (w 0x305c14e417d82fa 0xbc20bec17d1106 0xa7604980950b86 0x5c46108a0d16f1)) (q (w 0xe0444342f18592 0x70416082c7030a 0xe06049808f16f2 0x13544538c99111d) (w 0xd2c44b88af17fa 0xadc44883810656 0xb041638185110e 0x26e43658b790382))) (q (q (w 0x312444187a10f56 0x1b84049808f05e2 0x22ac0be8165005e 0x1ac0368049182e) (w 0xbe025804d00d2 0x13d20bec673115d 0x1340178aad0cce 0x1ac025806d0092)) (q (w 0xbc635588a700d2 0x22ac14e866f1145 0x85c443429d85e2 0x6d4354829d058e) (w 0x22bc31782f11156 0x2f94339888a853b 0xe0645782f11156 0x6140c78899110d)))) (q (q (q (w 0x2ab4049808f038a 0x1b4024804d005e 0x22bc034806b0096 0xe0444187e313b2) (w 0x59457d889289eb 0x61444b81c109a6 0x221c50f889901ca 0xe0444184f5058e)) (q (w 0x24c04787e313b2 0x70645782f11156 0xe063258c1d1731 0xb0416388870d4e) (w 0x229c45781c10cca 0x70617888ab053a 0x302214ec2cf0701 0x13d62f88381949a))) (q (q (w 0x2ab417888ab114e 0x1b4024804d005e 0x704034806b0096 0x225c44289fc8abb) (w 0x27640e2818f110e 0x22ac0e086650fc6 0x2ab4049808f05e2 0x1b4024804d005e)) (q (w 0x1596034806b0096 0x1ac403789c715a1 0x1594037c5171136 0x7042ae89fd0a26) (w 0x226a2b2c2f11156 0x1354244888f0c8a 0xaf444980cf0986 0x336c44b82d909a6)))))) (q (q (q (q (q (w 0x1f6c3c0832b0d1a 0x15d40c78887030a 0x1f8c4ec81c50aca 0x22ac0e0855d0cca) (w 0x2ab4049808f05e2 0x1b4024804d005e 0xaf6034806b0096 0xaf4349851300dd)) (q (w 0x157433287db1372 0x1be0e082f11156 0x27ac4418be51115 0xb6403788971122) (w 0x7140c78887030a 0x22ac33287e313b2 0x2ab4049808f05e2 0x1b4024804d005e))) (q (q (w 0xbe034806b0096 0x220c037c2c316b9 0xbc16388870592 0xbaa047c2f11156) (w 0x224c44781c19afa 0x225c26984d50576 0xb1c4418887011e 0xbc4455802f0592)) (q (w 0x97c0ce863e805f 0xe941d080670156 0xaee12f863e811f 0x541fb859710e1) (w 0xaec033882908f2 0x5604780ab033a 0x3fc063808f0951 0xbc43f80451646)))) (q (q (q (w 0x1f423983be8157 0x23c00a80ab08b2 0xb14063888701c2 0x114591888301fe) (w 0x1354449888f0186 0xbc43f84b309a6 0x11454e40158582 0x225c017887f00fb)) (q (w 0x30c441408f802a 0x21fc0478887058a 0x1434672408f805e 0x220c0fe88810196) (w 0x224c2d68887058a 0x225c047888f09ae 0xb04017887f002a 0xd2c1078114802b))) (q (q (w 0xcac51a408f8d52 0x1ac43ed89b90d22 0x10e453380968157 0x12bc44941fd89ee) (w 0x21fc037889709a6 0x1734434406f805e 0x24c04a82bb8cca 0xb0e45382bd802a)) (q (w 0xbae017887f199e 0x149c44b84891135 0x11dc58a8cf90a5a 0x154c4dd88a71496) (w 0x222c45782eb155a 0xcac19f834b0646 0x1240378883002a 0x134034806b00da))))) (q (q (q (q (w 0x48443f406f8096 0x1be03782c3005e 0xdba090c0150cc9 0x26d433242c385da) (w 0x5427a42eb8be2 0x75617681d485e3 0x5140a5825f0b75 0xbb45918a5b028e)) (q (w 0x258c45743bf808a 0x5c61e85e70c1a 0x7640b289910b7e 0x2844dc888305c6) (w 0x221c3ee87db13f2 0xbc43f826500de 0x229c2ce81210d62 0xaf6017887f057a))) (q (q (w 0x21fc0eac26503a9 0x17c40be44f5805e 0x19943f18a9f0c6e 0xaf444584f5114e) (w 0x5f600a8093012a 0x4c3ac80570a99 0x7c0aa82650c32 0x167423e825b1732)) (q (w 0x227c2cb858484b7 0x5f6017887f02fa 0x179c15ec0150701 0x5f627a88a702fa) (w 0x34f443f438188d6 0xe1a235c32b005e 0xbac45744f58d52 0x25423588a709ea)))) (q (q (q (w 0xe0444b80150126 0x1b4024804d155a 0x5f4034806b0096 0x11ae28684d885d7) (w 0x220c4c180a116fd 0x11ac6518cab1116 0xbc44538265185a 0x1bc4438015115e)) (q (w 0xbc6017887f05da 0x228407184770025 0x14bc4e284f51096 0x2ab41c0889705e2) (w 0x12c0368049009a 0x135c449806900d6 0x5f6175817d111e 0x229c6248165144d))) (q (q (w 0x179c24d82bd0dc2 0x1a402680490096 0xbb40be806d00d6 0x1f744fc802f10fe) (w 0x5f42c287e3153e 0xaec45341218242 0x2540be81210b22 0x54017887f0126)) (w 0x5f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,229256697700405),(5,15705366637),(6,14295695541),(7,51176981748309780735544665969199808516),(8,127006143865001),(9,13825851550),(10,8120639505),(11,15704465517),(12,1053962172122980533),(13,954870335467126933),(15,132507124703401),(16,136355080093915),(17,17717329929),(21,93090424367598141247471652),(22,7748194932568920649095976520384518),(23,11141062673),(24,25692219556204164505796614),(29,132504641650857),(30,873798943896756375),(31,9445818464107210006697),(32,427444169171670179918881985759796162478106),(33,1513254010252525640),(35,9150157052351189786665),(42,15089778950057228369924),(43,15906611389),(44,126457461932231),(45,70124486750212318741995656),(46,1486237360290619461),(47,14094924830806597451855),(49,963872586918969395),(51,13691617436),(55,12281913361),(56,1400676115538296870),(58,1148550411970011312),(59,14942214005766452543494),(60,7870456373679777930733653311225860),(61,94569275646117),(62,118210990366889),(63,968380584794800279),(64,1148531167496429742),(65,52178243255090629814032643203130474515),(69,12080996517),(70,933445177185323512411352776708),(71,140203705950377),(72,1720533395853025308),(75,572017631990104124),(76,1076430136104435772),(77,1616862092597116990),(78,14462675240287337824262),(80,27984879669),(84,129660319644891343849947155),(85,13909930498604342960238),(86,33852800861986789043453958),(87,77380144857966264375173321),(93,132503903330480),(94,1243039680132513813),(95,106664775925909),(96,117111008805013),(97,13490364585),(101,14295670941),(102,13578415989046484197455),(104,140203907670175),(106,76775940211555689762717816),(107,1252047977422446610),(108,1252047979033116695),(109,207264854622246),(110,72542559786405306744365224),(111,1085495069049077975),(115,1144016572014116915),(116,116560783286356),(117,127558852468905),(119,963870386755453079),(121,104465886920853),(125,72846340826356301461627049),(128,65798368007487139863547262943834980356),(133,294109122221592782737569204216000457737448975597961220),(134,71939646596770361905701022),(135,1761439),(136,8892375605648972914857),(137,14020606488585172320348),(138,1153061708312854702),(140,810740300024061992),(142,1144046261580292222),(146,3984938120519206076466),(149,9445809448109915742365),(151,1044962119492493478),(152,1148544910922014889),(153,208914793275469),(154,132503769096368),(157,208913316618269),(159,125731753507048062728749078),(160,1085479673134514357),(161,1085479673134489769),(165,140752388268204),(166,1369155862660481064),(167,459394102711345189),(168,115463631965613179963539496),(170,132506990485673),(172,38365521994784986798818936510933061535148403638276),(173,130869835760325128897200163),(175,102266259726501),(176,1153061708514320574),(179,9445818460807668277424),(182,7859186774893921484936),(186,14499375053308271304738),(187,71335294173751263377039523),(189,70728801847339974283460660),(191,56826302738952798155849876),(192,17115291237433247915540746219387142148),(193,98967590600869),(197,15704457325),(202,10846928735012546469922),(203,10847144907794660253730),(204,10847144912193109418018),(205,6789190041979644567688),(208,1603340848153141321),(211,7933005284633898033310),(212,71032915225967506482290846),(214,71032915189935411398230174),(215,1085489020191309999),(216,1035923583082487970),(217,1035927981531652258),(220,208912913965085),(222,72543482087569746016297012),(224,959377233830912148),(228,15532667449810442690601),(229,8456454202),(230,11437481256048577101871),(231,1040449724912951465),(232,1917037),(233,117111680049321),(234,132504641413286),(235,940862237918012993818287276036),(244,172879228499638258845803380607088704225286),(246,132503769096361),(247,1058459173606678686),(249,1058448727910678691),(251,77380144857966263704133840),(252,1144046262184214612),(254,5192893612434589484400611940614204),(256,132506654990537),(260,16174620735),(262,1035920281795698728),(263,140200014897321),(267,1153061708447015080),(272,1148518522038853782),(280,10920972421984172711972),(281,210015244501039),(284,9445813933016301764773),(286,118211325911221),(288,1603410125640269892),(290,131405465313438),(292,17114448063),(294,38387564232380471254048809),(296,1369121227842879528),(297,1369155862660497452),(298,1499295),(299,855786745887056045),(301,1153061708514271401),(304,1878047777616207907),(307,1080961229026328744),(314,119988322814695694584037380),(326,121504155926584),(334,1153061708514123957),(335,846776247090700436),(338,38387453497865138430500917),(346,8781690619464139595927),(351,1035944475950522470),(353,140750240579753),(360,1040435979809628329),(362,1720571878760570927),(363,1058472920455078054),(365,572016532612694076),(368,107602220184906511168380982),(371,208914793013293),(375,777501304935034428973220593690),(377,8781690628808310538391),(381,14094924879186719760487),(386,6369414459848786694579663816376346),(390,14429905055),(391,52178243255080958149180773441946755098),(401,13825990839),(406,28683162828666156985474082927229408600369316020228),(409,1720444883556589615),(413,1745077),(425,188421),(426,8781695141206379839646),(428,77077581330124838779936937),(432,132506789331164),(433,9372026982009962094644),(434,140202162593966),(438,131405465510039),(444,8523751527),(450,4464575975085996171305),(451,1153061708447277256),(452,486442642000347196),(453,8781713157804114108586),(457,65305546098163960627262069445190795268),(462,8818602140153620652183),(463,9445818460808339390639),(467,112163609419970),(468,1080963974650716214),(469,1144024264971591767),(470,7181082669),(472,119861130461267),(476,13208440770560141221967),(477,1144034166347645011),(478,56831109137904124992277285376623132694),(479,9445696853171026444457),(482,508960640070230084),(485,1040445326933655747),(488,1153054008510218415),(489,1035941177416278210),(490,1035945575865442467),(492,229253677752355),(499,1711499812279844956),(500,117661972283475),(501,14295670877),(502,117661166936149),(509,1104010762571534303660703532665869193321693188),(517,17114562768),(520,1914091971288031279),(521,486421748863377444),(522,119859317653594),(526,121510666338477),(530,544985586717884445),(531,117111478722708),(532,8892389116999288594608),(533,13135135721761327120452),(535,8456454161),(539,15906545869),(543,127558852731081),(545,13577312606038266601520),(548,1058472920455176231),(549,1860040527677186101),(552,132506655056073),(553,4686017992405652463672),(555,981902374631850069),(556,14832804012),(557,1144028117624897718),(559,1044962120968954014),(565,16174981325),(568,633898146676459624566206472373),(570,8892375592454497812616),(575,1080978823360118984),(588,1711563578718986323),(590,1153044112771252383),(598,14295736477),(599,14295670953),(600,120960574849045),(605,208913316880444),(606,117661972889721),(607,124826276740063985788190775),(608,93694961127440391994794022),(610,115460939173380065542201471),(613,983057),(615,7932991760090046677142),(620,16175038669),(622,8032611661429480801512135193804826),(632,1153054008375992495),(633,14351958748145626693636),(634,140203840430280),(647,1044962121573056710),(650,119687161433097691044380678),(652,1085471971921567797),(655,1720444884227907663),(657,1144030867007455353),(660,140750106329263),(667,1040451924875731125),(669,140202699579566),(688,122060220678306),(705,9445813933016301871272),(707,1044962121572933815),(708,3984938123268387938354),(713,1144024264971591765),(714,13208364211565834461225),(716,3394471156330082484244),(717,131953945608298),(719,208919893598293),(722,242661032893111665791353634836),(726,14429905065),(727,6863008549512208138260),(728,9445818460806728622256),(729,90069069184355891866329122),(733,140750240481449),(736,572019282264277054),(738,13577312605488443662409),(740,195719647109197),(743,127558852731078),(744,13134590733973237112873),(746,131952670515240),(751,16108069098),(752,132507057873052),(761,3984920108869878431818),(768,120960574849181),(771,63473212942080005790860637184259653638),(776,132507192090782),(779,8855491117548680634458),(784,8818602113212900843574),(785,1035944470648766551),(786,127558852731075),(787,126034464676388372138213380),(789,1144036915530088623),(790,855787295642869927),(792,1342130966160039973),(797,9445818460806728581296),(801,8043744303014377939028),(804,132507057766620),(805,1153061708514443447),(806,1053962173800071261),(809,38387379683865596896174135),(812,210563725221973),(816,29621708125842119193935898),(821,229255758176309),(822,93090424430650735255265330),(834,25501802541),(842,140200014848166),(844,195720317820963),(845,14295670920),(848,11437233557519181594646),(849,28186476604),(853,2040049),(854,31606389158426126326706818863045473357092729438212),(855,14020561443788845621333),(857,14351864145614343290884),(858,1603340847549161545),(859,14499438098204019703812),(860,1769969080590188548),(861,14647012050793696116740),(862,14942159955973048942596),(864,12765570287955625025562),(865,107605761446326966176481300),(866,115461271246282647860666462),(867,11342626952),(868,3514709),(870,121504155967544),(873,14315015698961427202052),(874,140750106263721),(875,14610163604140780027908),(876,14794640053176776130566),(877,14942204997467551956996),(878,128149162370373057381564435),(879,14351918195407746891782),(880,579387977797812130688010534940),(881,14610172612439680614406),(882,233103042428978),(883,231453774987314),(884,235235811468354868127023104006),(885,3514711),(886,3514715),(887,3252501),(889,3252503),(890,1603402427918024807),(891,3219739),(894,3547451),(896,3383643),(898,1117002666804420677),(899,1541591888941272553707278082113540),(901,3252519),(905,121510263562434),(906,544992184458739750),(907,12282134664),(908,3219755),(915,3350833),(917,860291441200300126),(918,3449141),(921,3547445),(922,3219781),(924,8892375605649576878231),(926,3547447),(929,3383611),(930,3416379),(933,3416411),(935,3219773),(936,188185324230183448801647394820),(937,3187007),(938,193137688850243785514731831302),(939,101167217803325),(941,229254751731762),(943,11437233557518980358191),(944,13577312605488510902349),(946,196819494387719),(947,3252551),(948,3481929),(949,3187019),(950,3219787),(952,837768498012119080),(956,1144046262184230998),(957,3416405),(958,3449173),(959,4464364296557258113044),(960,3383639),(961,27985240141),(962,3219805),(963,120960573808661),(965,93696437038120666986373161),(966,846777897163514024),(970,8634112153374935605300),(971,230284051237417362433687814148),(972,195719647174733),(973,114857103529442897447780472),(974,128654135631929),(975,9408956492909435535480),(977,1396215943801511943),(978,9445818463007429746864),(979,3481957),(982,210021687222382),(985,963886874597425235),(988,1612358492499599401),(989,3416427),(991,3481963),(992,927841590474686518),(997,1058472920455176358),(998,2089281327771555914135819929124868),(999,4169459615447818666026),(1000,15237978948626922537015),(1001,1148550412104294590),(1002,1603340847884378153),(1003,824258248886730900),(1004,1387141124581662761),(1007,13691691180),(1008,118210252169397),(1010,1153061704688861359),(1011,8377598313280522735265044985069572),(1012,64382531504577646560714802),(1014,140202162446517),(1015,3984938117768413618217),(1020,112162870960277),(1021,115758816687716191296962619),(1025,14130629349410131820618),(1027,100064014278707),(1028,1711563576638349353),(1030,963872587053187123),(1031,115463853326510728799469599),(1032,14899929271),(1034,1612350796187099174),(1036,968387181864665239),(1038,1040444776372437175),(1039,132507192058014),(1040,104576178997238185388007450),(1042,13423149193),(1044,122060086550729),(1046,25503178860),(1048,1144034166347645021),(1050,108208232837426736717086790),(1051,1860040527677186083),(1052,1720444882952609847),(1054,16108044397),(1056,227054654545955),(1059,5030334710891531416292169246457872),(1060,10920747242002669969446),(1061,17114579152),(1063,195720318378052),(1065,1116992771199557683),(1067,195728505659460),(1070,14295859381),(1072,13355951675504417628234),(1074,572017633064091710),(1078,11437526295343385714710),(1082,1085496718316200105),(1084,113950630525652015867445334),(1086,1071983718196175011),(1088,14765695157),(1092,208914457518133),(1094,74960263815616339657555988),(1096,118209782390950),(1098,11437553315291949621286),(1100,140200014946470),(1102,945879890288338208386951086135),(1104,140203907596463),(1106,959366234553327672),(1108,113262516822174),(1110,118210520432791),(1112,1044948926493917320),(1191,1117010368755318838),(1192,14295793845),(1193,14430027959),(1194,1153033667343679647),(1195,855787295642853545),(1196,66528037535800),(1197,14462598659850004201478),(1198,8892375605649174159518),(1199,1044962118888358051),(1200,127008492937417),(1201,1720444884026351671),(1202,3383607),(1203,6863008542919232012345),(1204,544968543952085028),(1206,102266125508775),(1207,188181697009966716149051817988),(1208,14499483139698522718212),(1209,1153061708514132143),(1210,93695551328666912121307177),(1211,3984938122718229372978),(1213,3481959),(1215,544997684500004920),(1216,1630363545428901930),(1217,102266796671027),(1219,199018987479114),(1220,130306423562409),(1221,1630365194897940522),(1222,231452701007907),(1223,486422848576331802),(1224,195720318345252),(1225,1603335349118509092),(1226,3383655),(1227,414363605069635620),(1228,16712081640),(1229,17114521808),(1230,104575551794423932041486355),(1231,140753663131817),(1232,115463336817676664395079716),(1233,9371765736944067092537),(1234,14295793757),(1235,51132928401425),(1237,486442641329258546),(1238,195719982514212),(1239,1711508612063764588),(1240,13208364209366475857993),(1241,1153061708514451640),(1243,9445818464107142906061),(1244,3383679),(1245,4686017992406457630776),(1246,2924853),(1247,31132348864501445294366740),(1248,130307833176236),(1249,1153054008375967913),(1250,17114521750),(1251,140753663410377),(1252,104465887043734),(1253,34156102471260893316792361),(1254,210021687222334),(1255,14429708438),(1256,139653748342842),(1257,3416445),(1258,11363640238757300838436),(1260,3481897),(1261,14020606479790823571516),(1262,140750106329151),(1263,1144030862041358423),(1264,13171227496598783426568),(1265,195720653889572),(1266,210015244378174),(1267,11437260581316170539046),(1268,25569468472),(1270,25703686200),(1271,819754099503210553),(1272,3449209),(1273,14295867593),(1274,1040453574143320214),(1275,100617059377302),(1276,3416421),(1277,14429937847),(1278,572023680512278584),(1279,1004372544013058104),(1280,3416373),(1281,17181909173),(1282,210015244394575),(1284,1745053),(1287,1144031967324389497),(1288,102816686727318),(1289,15532644931812305838116),(1290,196819494158374),(1291,208914793455708),(1292,196819964190790),(1294,1144046262183952436),(1297,1040444775902650537),(1298,1080990366620966966),(1300,140203907711184),(1301,11363446581224343371796),(1302,25502294108),(1303,23892639749),(1304,1148550411903025342),(1305,1153054008375943337),(1307,25502294076),(1308,13208364211565834723401),(1309,14056927950305380589641),(1311,7220805239338911248834310493773852),(1312,983045),(1313,9150665994297548857451),(1314,4464364289959383040008),(1316,9408924974858400030896),(1317,27918278712),(1319,23891640325),(1320,117110337872022),(1321,999917328669417622),(1322,118210990366901),(1324,113262047191190),(1325,963871487542149256),(1326,4685968441262798757943),(1327,3858156880637391879129872562009310750438457350),(1328,470968576149796767899684002923542193684484),(1329,122060220776622),(1330,140200082071728),(1332,25502244956),(1333,105015709786248),(1334,113262516986030),(1335,13135162773048992120900),(1336,25502244924),(1337,195720251088973),(1338,126458065084500),(1341,195719647043657),(1342,15385620501941931622450),(1343,196270074069052),(1344,4464621033075992297528),(1345,14094393464882962882622),(1346,1630365194897940554),(1347,486442641329111076),(1348,195720318378020),(1349,544994935116857380),(1350,1071983718196240547),(1351,1720444884228071518),(1352,227055728476210),(1353,1612349146650828835),(1354,140750240538800),(1355,1076489519061647518),(1356,1612349146651091017),(1357,1144006672784990245),(1358,14429905032),(1359,3481969),(1360,3449191),(1361,963886880704634934),(1362,3449143),(1363,13208364209366475661353),(1364,1144046262183968822),(1365,131407411994782),(1367,1603340847884443689),(1368,1612350796187099206),(1369,202317723713616),(1370,127008023060575),(1371,544994935116832809),(1372,66526627987512),(1373,66527701991480),(1374,129208052138042),(1375,126455917600820),(1376,572017632124567612),(1377,117110337872008),(1379,29621708125842119395303462),(1380,3137905),(1381,1724940787072729168),(1383,127248593063336578107744306),(1385,508967238280904784),(1387,196828621234246),(1390,14967038126),(1391,3449189),(1392,1720444882751512638),(1393,8228211728362002112648),(1394,267415602438437107638873694244),(1395,15705358435),(1396,1148554258247311480),(1397,1085497268139516062),(1398,4685914397519326462002),(1399,9150395774467387613225),(1400,113262047191214),(1401,141299929243814),(1402,954865383704813626),(1403,38387564232380472663433271),(1404,1720444882482815007),(1405,117110270763172),(1406,11585127268431583174682),(1407,1040435979876753577),(1408,107606351922296704683540516),(1409,3456766605433942619774236396823993001365864454),(1410,508967238280806460),(1411,508967238280642608),(1412,132505178448053),(1413,1085498367650898096),(1415,3252549),(1416,110513268007060),(1417,37726237701609613682603340368872850858710633857028),(1419,1035945575462150246),(1420,120960709165215),(1421,15121510078609214046209153087049875460),(1422,206716306628649),(1423,21103076649220553042591711637287256068),(1424,1117009263874203721),(1425,13490266262),(1426,9371999958213174616116),(1427,572019282264440880),(1428,9371900854832250650687),(1429,1720444883825385566),(1430,14094393462681053945950),(1431,11437553315291949621270),(1432,122060219670551),(1433,572019282264440924),(1434,14698586293),(1435,12282355881),(1436,15121652085187000624538223610226065412),(1437,13577312605488510738501),(1438,9445818464106941358256),(1439,208914793455676),(1440,231454446207044),(1441,13208440772759499759657),(1442,1414164371814653994),(1443,4686017989107923009592),(1444,8560329686730864517286),(1446,9445818464107209818285),(1448,1720444882952609823),(1449,127008023060663),(1450,120960239001751),(1451,14647124667723489001476),(1452,14899929111),(1453,1080990367828926536),(1454,14429905044),(1455,14351949740946371952644),(1456,13171227499348166475796),(1457,14093884491596361588791),(1458,1085496718383702214),(1459,1603340845535633449),(1460,9372026979813220622421),(1461,117279824537068540302327812),(1462,229260523905131),(1463,3615944689500274704420),(1464,117110606332085),(1465,128657222557782),(1466,1603340846676647972),(1467,136355146301539),(1470,1324112719359836199),(1472,14899929247),(1473,1144046259230531642),(1474,1071983719337238694),(1476,122608902586519),(1477,17114521783),(1478,8855473082259450224692),(1479,128654940856372),(1480,64987585052534868943233160),(1481,486442642000461874),(1482,1724175665335251888982071854546948),(1484,17114587310),(1485,9150639029325103300719),(1486,9445818463007429755053),(1487,1751954682080706564),(1488,9445651799579747917960),(1489,59378191794212),(1490,62129789698128),(1491,140749770711209),(1492,195720318345284),(1493,1270064574820999191),(1494,34156102471260893585268777),(1496,1144030867007455301),(1497,25501851693),(1498,195719982325801),(1499,118479416146543790858043398),(1500,195717969240100),(1501,1697917539570991142),(1503,855785096552505507),(1504,1333096279584350215),(1505,1071983718196240559),(1506,12765570287405265166362),(1507,104575551798932480008347677),(1508,128106796474565),(1509,14462634706242028232770),(1510,11953981098307493601346),(1511,208914793062453),(1512,1144046262184001594),(1514,115463853326510728799469615),(1515,1720444883556819023),(1516,122060219531271),(1517,1071986469458493483),(1518,8781505959233624285350),(1519,8781690615065019236521),(1520,1720444882751307807),(1521,1035930180957028413),(1522,66524413337641),(1523,208913316675613),(1524,13624737989),(1525,120960574906568),(1526,1153033667545096376),(1527,208914793062445),(1528,104466222612529),(1529,140752253984969),(1530,1080981572541161584),(1531,1878059875398467634),(1532,752757008528485587979675664392),(1533,6166585459806601243530703592038436),(1534,1720444884228071486),(1535,14093884491596361850967),(1537,1603343596932210761),(1538,1720444884227596335),(1539,1720444884227678255),(1542,131957301944492),(1543,7822239241349198676025),(1544,1657386792662163504),(1545,9445813933016301797544),(1546,900812292571717672),(1547,249),(1549,1720444884026613847),(1550,1153054008107524271),(1551,486422848576331818),(1552,195720250826793),(1553,130305551278274),(1554,16175038665),(1555,1058473471284469929),(1556,1153054010657964233),(1557,15532464787827211018276),(1558,132503769120944),(1560,102816686727334),(1561,9372026955621683495024),(1563,199567937781810),(1564,7379517383580169338937),(1565,131953878474810),(1566,9445818464107210014889),(1567,103366375415956),(1568,208914457780309),(1569,14905212431228647825442),(1570,14093884491595489140783),(1571,62128984391748),(1572,23891632164),(1573,226506643832892),(1574,1657386792527847503),(1575,208914793324629),(1576,8855491114250145751124),(1577,127006345191593),(1578,1720444884227645487),(1579,7822239208911122407465),(1580,1715941283325239351),(1581,4605276765550311644441555680910001317462802438),(1582,127008492937423),(1583,115465033918148490453106719),(1584,1004412131129745566),(1585,38387453497865138430525490),(1586,314470019054511214022663528498),(1587,1071984270166646959),(1588,981901278274281512),(1589,108208011521562439939194918),(1590,8855491107653075984456),(1592,106663500832919),(1593,11437553315291882373142),(1594,127558852419759),(1595,900818889641467956),(1596,963869284424654900),(1597,1153054008375967917),(1598,1148531167496405044),(1600,963869284424556596),(1601,88255385108873683681992741),(1602,1085498367919587497),(1603,16174940255),(1604,104465887043750),(1605,767595366769121160316886384678),(1606,122060220784841),(1607,233653133688870),(1608,210021687746687),(1609,1153053460902035656),(1610,118210252169385),(1611,103915929772194),(1613,2089298664070889265111775794298884),(1614,269893900405549592242462785540),(1615,60480320667690),(1616,17780270328602092265278209970992627716),(1617,13691756731),(1618,1085497818096574677),(1619,1040435979876753583),(1620,1053958874460004458),(1621,13691756725),(1622,1040432681274646678),(1623,62129789599804),(1624,12550856854),(1625,1071984270166909123),(1626,11342626964),(1627,1035947775290556509),(1628,981901278274363432),(1629,777501304935034428975435186207),(1630,8781695141206379913374),(1631,11363577186163292930067),(1632,1040449724778799287),(1633,1148550412104351934),(1634,1148550411634589886),(1635,4650225384835819051416242140555970131907362820),(1637,132505983951025),(1638,14020606488584768946228),(1639,132506654793897),(1640,1071983719337189542),(1641,17181827279),(1642,127008023060639),(1643,1040442578087477443),(1644,1144050660901961848),(1645,118210252169382),(1646,38387564223372725196677199),(1647,860287595661549730),(1648,1080966177230815293),(1649,127008492937390),(1650,7527100343922078220436),(1651,70126184003807081819349161),(1653,106664910143639),(1654,14020606476490543685690),(1655,17114521798),(1656,127008291610825),(1657,1860045475479511093),(1658,9371950412572107194489),(1659,544996034964029478),(1660,16175055056),(1661,112712626946228),(1663,117655865040903),(1664,117659959255191),(1665,230284051237439880431824666628),(1667,900818889641484340),(1668,1080992561550032952),(1669,8855256909476933795897),(1670,17181671519),(1671,9371765743541136859193),(1672,963886880973070394),(1673,1053959974776938602),(1674,7896026217644036898873),(1676,14295728309),(1677,1080980472224227440),(1678,954863184681558070),(1679,1080966173673971770),(1680,13208440776058034765862),(1681,954873084380127286),(1682,4464575970687882510377),(1683,103366375415972),(1685,1117009269243183173),(1686,1612349146919657510),(1689,14020642490993509072988),(1691,8707723493685574607012),(1692,1085498367919390896),(1693,208923317321788),(1694,16174792873),(1695,1080992568865448047),(1696,1630372891680661578),(1698,14020363265617588748342),(1699,1603410122418716726),(1700,14020507383004687859802),(1701,954873084648562746),(1702,132505178308764),(1703,1085497268072218799),(1704,12147933320),(1705,15385093523612199698485),(1706,14295720117),(1707,927842690590482582),(1708,132506051117264),(1712,13208440770560141156425),(1713,140750240481337),(1715,9445818463006825767088),(1716,115463853326546462927396895),(1717,954862088324022309),(1718,108207716346633456886612006),(1719,13490266260),(1720,16175055049),(1721,16174882911),(1723,8560329682881969725576),(1725,117111143104660),(1727,115463336817676664797782057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19bc4458895115d 0x61403788870cee 0x19943ed8965005e 0x271444b4093802a) (w 0x22bc21780cf0912 0x9c444a82af0eb6 0x1bc44380151116 0x1b842aa802f030a)) (q (w 0x1a4035806d0092 0x269a017c04b009a 0x74453485691882 0x155401786791136) (w 0x274c4b280930dc2 0x19943ee87db13f2 0x1ac0368049002a 0x132c025804d00d2))) (q (q (w 0x77c0cf8c96802b 0x2c8a017c36903ba 0x12ec47d404998e2 0x163c1cf404b91ee) (w 0x1a617c8692809b 0x120c3a5877b0215 0x1012035c0150dee 0x1294276837b14d2)) (q (w 0x1ac028811f0236 0x1d2c3bd895b0eda 0x12ec10584f90906 0x19943ee89d31882) (w 0x1ae00a851b0a3a 0x2992036c27304e9 0xbb41df814b04be 0x198c2b985a30d52)))) (q (q (q (w 0x144c28b887b1ae2 0x28543da86eb0986 0x1354269885b10be 0x198c01088670912) (w 0x15cc01b80350072 0x173455740218966 0x1be3558873109a 0x84049cc1710ed)) (q (w 0x26641bc88728043 0x256338887b0042 0x19c4085c37910f5 0x2004643868e823f) (w 0x216c23e8a1912f6 0x19c443d803909aa 0x47c439809510ee 0x17ec33a886e812b))) (q (q (w 0x256338887b012a 0x47e01b80391429 0x183423e86a50c9d 0x16fc2e681d110e6) (w 0x9f45b888508243 0xb04340875b0616 0x154c09089d30cca 0x1f8c261851710f6)) (q (w 0x1ebc3da897b0dd6 0x217c26a885b023e 0x12cc01a803919fe 0x25443384890042) (w 0x2eec33240218126 0x24e01b80390be2 0x25601b80391a41 0x42a08fc6b110e5))))) (q (q (q (q (w 0x2f62085c11f0d52 0xe4647411f858e 0x14c42a54121806e 0x336c11b8a9482fb) (w 0x218c08580130646 0x2044186852d0042 0x2132105c02110c6 0xb1c65188511466)) (q (w 0x31cc42c8665058a 0xdc01a873b0fc6 0xc744e1423790aa 0xb141638851109a) (w 0x31cc42c86650582 0xd4090873b0fc6 0x82c42a810b006e 0x355426b885e8243))) (q (q (w 0x31cc061885910b6 0xb1c39e8851109a 0x25404987b7058a 0x82c42a812110e6) (w 0x218a049c037006a 0x21ec0858021070e 0x21ba04ac3d70126 0x2142090cab10cde)) (q (w 0x1994162820b8186 0xaee4fb853a84eb 0x215415ec0e50992 0x218c049887b04ea) (w 0xdc01c80db0042 0x48204ac09510b6 0x36e01c87e312f6 0xb1c42887ed10a9)))) (q (q (q (w 0x213433281218592 0x36c0108863012a 0x256049887b10e6 0x36e07282bb0c95) (w 0x25444fc838f10ad 0x25dc3b2885f0f5e 0x216442d81d104e2 0xb1442886730186)) (q (w 0x219c2b980db10aa 0x19bc437855b0ce2 0x36e01088630216 0x218c06d81211099) (w 0x19cc42c40db8042 0xdc01a82af04e2 0x36c5c5807110aa 0x254337886f0ab6))) (q (q (w 0xdc01c809310f6 0x8643b802110c6 0x1c6428810b1406 0x24e010810b0cd1) (w 0x24c16082df0f45 0x1d943db873d0042 0x27e4038806f00e2 0x154c01087650f5e)) (q (w 0x1aa414e82168043 0x305c269887680df 0x165c21f407190be 0x258426b885a8127) (w 0x21dc010886b0a5e 0x1c4431885f182e 0xc74172836a80e3 0xac442c88510656)))))) (q (q (q (q (q (w 0x21ec01a8c730d42 0x92c3ed896500e2 0xdc3f189d9038a 0x1d5c25d40358066) (w 0x14dc433407190be 0x8443582cf00e2 0x70c0b287dd13a6 0xcc01b87e313b2)) (q (w 0x214201ac03510aa 0x1f8c4ec80351782 0xd660b88770cca 0x2241e781ab099d) (w 0x2144072823d1122 0xd416382c910aa 0x305c43b802110d6 0x217c60b887719fe))) (q (q (w 0x1c640f8cbc806b 0x24c67f409584aa 0x8443584d710b6 0x213442f8c1710ee) (w 0x13544314035806a 0x305c43b80e501b7 0x165c1ac82b68217 0x2912090c1a505ba)) (q (w 0x21dc01b80330592 0x2284009423d982e 0x21ac068852f18ba 0x159c1f242758042) (w 0x27643b4867f0386 0x1f743f184f713a6 0x47c5e486650952 0xdc0198039098e)))) (q (q (q (w 0x47e01a8c1710ee 0xf945e18769046d 0x14fc254838f1792 0x353c232847b023e) (w 0x305c43b80330072 0x9d443d80350d62 0x2bac2c8884d103e 0xe6010886b10b6)) (q (w 0x21ac08fc52d18b9 0xe400941c38042 0x21dc06d810f0386 0x8f201cc85b182e) (w 0xe443941c382e2 0xb142d688548073 0x1e8a11bcc1710ee 0x2844b288590022))) (q (q (w 0x8f633287dd0fb6 0x21ac0e1884d046e 0x70e60b88770042 0x21dc16482371099) (w 0x220401a4237982e 0x70c42886cd04eb 0x2092158cc1710ee 0x14340648ac319ca)) (q (w 0xd40e188510196 0x9d401c82b10582 0x21dc06d81c310a2 0x1a6a01cc85b182e) (w 0xe401a8989104a 0x1e8c0858cb08073 0x199442c87db12ca 0x305c43b82c917ca))))) (q (q (q (q (w 0x8411e886a8197 0x36a085cc1710ee 0x305c43b810b046e 0x36c065884c81b7) (w 0xe642d803910a2 0x32e60b866510ed 0x82a06dc49d0a9d 0x2202085c0390216)) (q (w 0x274c01a81c3905a 0x21345e088510fba 0x32c3f189d90216 0x163c3058b0a8417) (w 0x21ac00b85cd10e6 0xe460b88770042 0xcc0e2824b0416 0x32c3f189d9006e))) (q (q (w 0x215200bc10b109a 0x30c42682c70382 0x5c01c80350192 0x3ca019cc1710ee) (w 0x165c58881a51692 0xb24162884d10aa 0x84435803310a2 0xb0401c8c1710ee)) (q (w 0x3242134017802e 0x33e40d78adc8043 0x316445b403388fa 0xd6185831d0976) (w 0x150445f841d1826 0xde45d85130a4a 0xc042f38bdb1185 0x29744dc874317fa)))) (q (q (q (w 0x22dc3f582710662 0xc7402b84bb085a 0xe627b830b1956 0x17c4065c9611181) (w 0x42e4dc88b512c6 0x17ac0e0c6771185 0x30c1728033118a 0x92c60881c0838b)) (q (w 0x714348832b06d6 0x30c1728033118a 0x274c50b81c0838b 0x42c4b381c50f8e) (w 0xe401b84f71372 0x22f401988c5117e 0x8445d82e509a6 0x19fa01bc0c3116a))) (q (q (w 0x13dc01b87eb0baa 0xb9426988bd0066 0xde06180211176 0xdc01cccf10419) (w 0x134c45e8033118a 0x30c17280211176 0x11e46558c12806f 0x19c44cd86a9083a)) (q (w 0xb9401980371192 0x8445d84d3117a 0x14bc2a540378186 0x32ac294410b8d52) (w 0x154429684790026 0x5f6172854b02fa 0x230c2df83f90b79 0x1d2c50b867f09ce))))))) (q (q (q (q (q (q (w 0x8fc34987fd13a6 0x20e20e2c32b048e 0x16f445b83f91006 0x19dc4b3420b8cee) (w 0x31043f589b91072 0x82e45a820b0b7e 0x8d41058b271185 0xb941b5824b0476)) (q (w 0x14c42968013038a 0x22fc6348cb90a26 0x134c45e810b1192 0x22ec01b8c25118a) (w 0x144c01a80c30042 0x22f401b810b1192 0x22d401088bb09a6 0x32a01ac0c3117e))) (q (q (w 0x309401a88c506f2 0x22f401b810b1192 0x30c01088bb09a6 0x231408588c90072) (w 0x134c45e8037184a 0xd606180211176 0x14f201bc41d1825 0xcc5cc845b0292)) (q (w 0x309467c81af06de 0x86460940398d62 0xcc55140cb86ea 0x26cc4e341c5984a) (w 0x143468e420b8d52 0xdbc65584790816 0x2e64297834d11ce 0xda106c6a905ca)))) (q (q (q (w 0x152c23c8cab1a32 0x1aa4105820d1096 0xb1c06182e50ce2 0x32ac2c14235806a) (w 0xb942a789c708f2 0x10742a842378186 0x5243e084550a4e 0x8e4609836f1a6e)) (q (w 0x25b45c2423b8196 0x23ac47685bd1546 0x2b042f385f10bd6 0x154427b8439085a) (w 0x32ac18e832508f2 0xb94061823b0616 0x144c163823511e6 0x8de01a862f046e))) (q (q (w 0xcec11b81c511dd 0x71601a82c705ca 0x26e43808a8f0d59 0x17342f9867f0fd6) (w 0x5400b84f90906 0x2a8c29288e9046f 0x206c289833b11ca 0x1ac4477823511e6)) (q (w 0x8ee01a82c7038a 0x8f6477881b046d 0x8d413accf11551 0xd416381c50d62) (w 0xac411e88e88563 0x1ac411a88f31546 0xd416388e5038a 0x239c4b08aa8847b))))) (q (q (q (q (w 0x1ac411a88f30a2e 0xd4163823b038a 0x14242a4423d847a 0x9d455142b188f2) (w 0x8d411e88e904eb 0xd416381c50d62 0x34644148caa806b 0x9d201ac23b006a)) (q (w 0x13dc6128671166a 0x13e419d88e4838b 0x23ba0e2c1c511d2 0xd4612823592b2) (w 0x1514609423b838a 0x33e411a423d88fa 0x30c11d841d047a 0x71455c830b1a32))) (q (q (w 0x75a11ac2e5006a 0x139c27488f300d2 0x206c13d8513041a 0x26e43ee874b13a6) (w 0x239424186650fb6 0x71455c830b1a32 0x23a411a8015006a 0x34646b8827480d3)) (q (w 0xd40e28ab90616 0x2a8a106c0690ce2 0x3464034820d0a4a 0xd40e28ab90616) (w 0x11f40d78c2480d3 0x83659a8cf4838b 0x26e441c86791a21 0xd410686650fb6)))) (q (q (q (w 0x8362898b3500d2 0xc04183811b1755 0x55c0fd85b3046b 0x1bec38e8a9100ce) (w 0x1b6403b84bf018a 0x33c4f2802d01f2 0xcc44b1880f0477 0x34441388b2f112a)) (q (w 0x26e43ee874509be 0x88c33287db12ca 0x5400b82e50cf2 0xd41588b35141e) (w 0x258a111c20d00d2 0x2f5419888950476 0xb941388a0f165e 0x25944dc874509be))) (q (q (w 0x1f746888015002e 0x19e411dc6650fb6 0x2034407423d825a 0x19e411d811d15f2) (w 0x8f400984730a92 0x1f6c4dc89650446 0x2cd403480350cca 0x47610682b11ae2)) (q (w 0x252c106c4f912b1 0x2462111c9391246 0x88c2698b2915c2 0x8ee3ed89b910f2) (w 0x2ffc4ac86770c99 0x1f6c4dc891f1232 0x24aa11ec4d30cca 0x8f448b8925189e)))))) (q (q (q (q (q (w 0x1f744e9823b0446 0x10743ef423d8cca 0xd411e8c2504eb 0x8f66558d19023a) (w 0x24bc4938b471251 0x246c5a3891c8563 0x19dc15884d31246 0xd0c0098461015e)) (q (w 0x143401a831d06de 0x153c28985510872 0xb940e2823d08f2 0xe41858ab8838b) (w 0x47401a82e5038a 0x8f423c855109ee 0x199418e823a8073 0x154428680391826))) (q (q (w 0x47401a80c305ca 0xe611e847900ca 0x315408d806b0d81 0x20ac492892b193a) (w 0x5400b8ab909a6 0x327408d84e8838b 0x71441386431232 0x541d88ab90cfe)) (q (w 0x1f743a589d3141e 0x46e33287db1372 0x1434332823b05ea 0x1a401a827b09ee) (w 0x1ac411e8417023a 0x1a4c41841c58072 0xc741b5811b0656 0x1f6c11d89b905ea)))) (q (q (q (w 0xcec172827b0cca 0x1524289862b04ce 0x11e401c86b1038a 0x47411e8065082e) (w 0xe603480350186 0x34dc08dcb990a95 0x8e4065836f083a 0x1a0a065c6711826)) (q (w 0x274c23c840b09ee 0x32c3ee830b1956 0xb94354820b0cca 0x5fa010c0210186) (w 0x8401c40cb817e 0x7fc2d94021806a 0x1c743ad8afd060e 0x2c0c03b80a50146))) (q (q (w 0x2cbc5ea880f089e 0x9c44b188390662 0xe600a80170e8a 0x28e47e8385116d) (w 0x203c22780051605 0x258c41c83310072 0x259441a80a304e2 0x1f8c3ed897b1372)) (q (w 0x5400b86650fba 0x4761f783af0147 0x2fe05f88ad01f1 0xebc1e486790145) (w 0x12cc03480350186 0x1a4a0bfc6710042 0x38c07c41c593ba 0x8e6353897283ff))))) (q (q (q (q (w 0x47211dc3311375 0x12cc06184350b46 0x8423c899b0cc6 0x349208ec03500d2) (w 0x20c4274827105f2 0x24e448289410776 0x1d2c4dc86c51192 0x20c211ec7dd0fb6)) (q (w 0x8f44dc8ab90d8a 0x152428986650fb6 0x30c23c899b023a 0x8419d8069006a) (w 0x20c411d8cb6823b 0x274c55c89db0096 0x152211dc6650fba 0x8ec11e851304ea))) (q (q (w 0x266c08e80c30cca 0xd403480210676 0x14fc2a1817c8477 0xb9401b817c847b) (w 0x2cba01bc33b0186 0x88c5e880a31662 0x259411e80370d52 0x32ac11d86650fb6)) (q (w 0x1a401a80c3023a 0x28e010833b0966 0x1aa019c0331849 0x231449a893d0f72) (w 0x2cb435780171076 0x1f6c4e9897b1372 0x7e433287dd0fc6 0xcec01a80c30446)))) (q (q (q (w 0xc7401b86a905ea 0x8417280330146 0x14940bf84c6806f 0x18b201bc021006e) (w 0x179c2c5887d19be 0xb94061803513fa 0x88c01b80210792 0x2584289852d0026)) (q (w 0xb94019833b006a 0x8401b8cf119aa 0x259444e804a80d7 0x1f743ed89d31372) (w 0x33c41e482230cca 0xd4035830b063a 0xb94019833b00d2 0x33bc01ac021006e))) (q (q (w 0x8601080370792 0xfba01bc7cb152d 0x214c481404b8b3a 0x1ae624894480d3) (w 0x28e2de842d0715 0x1f32005c00b1575 0x54530411d802a 0x54369417d802e)) (q (w 0x88e00a897082ff 0x15211dc0150dad 0x5436d4055802a 0x5c00a8076847b) (w 0x5400b86de80ef 0x5c00a86e284cf 0x5c00a895a84eb 0xade00b86b28563)))))))) (q (q (q (q (q (q (q (w 0x2ce215dc0170d75 0x1ada16fc017002a 0x5c35e42eb802e 0x5c00a8b0285e3) (w 0xc0600a879685f3 0xd6600a8017163d 0xdee00b8015176d 0x2d7a1c0c0170d71)) (q (w 0x5c04e4385802e 0xe1e00b8b56813b 0xe7e00b80151625 0xec600b801514bd) (w 0xeee00b801518b5 0x32721f2c0151935 0x5c08043ef802a 0x5c0464101802a))) (q (q (w 0x5c5cf408d802a 0x5c00a8b1a8817 0x5400b8606883b 0x5400b86e8884f) (w 0x2b600b80ac885f 0xc221fc0150ea1 0x1f9a018c015002e 0x544b7444f802e)) (q (w 0x116e00b84f288ab 0x1c1a230c01516d5 0x5c313449b802a 0x540eb449d802a) (w 0x5c00a8b9483af 0x5c00a81588977 0x5c00a818082b3 0x3e00a800e8303)))) (q (q (q (w 0x7a600b801503d1 0x132e00a8017198d 0x13b600b80150ea9 0xe4e00a80170725) (w 0x13ce00a80171941 0xcb600b80150659 0xb600b80150059 0x340a03cc01500f1)) (q (w 0x5428a4529802a 0x541fd4515802e 0x5442343fb802e 0x5e00b806c802b) (w 0x5fa036c26702fd 0x20e40eb4537856e 0x1fc43ff84e909ce 0xaec13a41d78f1e))) (q (q (w 0x231c57788f08a77 0x1a4548453d93de 0x394110879e8a87 0x151652189448443) (w 0x15764a68cf71281 0x23b22b2c1d10cfd 0x159e4a288d9058a 0x81c2bac1230601)) (q (w 0x151660b85448b03 0x160e26383cf1925 0x1636467888911e9 0x1eec2bb844510c1) (w 0x1a3c3ff87fd1542 0x11162ad85f119ba 0x5fa040c3570101 0x52463043578ed6))))) (q (q (q (q (w 0xf4c00e81b28b47 0x13ca043c087010a 0x6520f2c1e503c6 0x11521e9c2750e16) (w 0x19bc49944f38ebe 0x17562fb82b08b67 0x3082126c5f90499 0x3ea2fac7d9137a)) (q (w 0xb7458840fb8b3a 0xe9423683f68bf7 0x76c10a81dc88db 0x674675816c83bb) (w 0x19c45883a103ba 0x5b602282dd08da 0x1dfa0cec67711f1 0xe1c3ad421582e2))) (q (q (w 0x31c6b7446d8476 0x11d61e384748c0f 0x154210ac2c90429 0x25fc4a5461988fa) (w 0xd3c2dd4627928e 0x18b627b85648b77 0x18de05b80b90a6d 0xac231fc4fd02fd)) (q (w 0x4a414c46438e32 0x6c214cc0671956 0xbac5e5415d82ba 0x1f1c50c8a93019a) (w 0x102c2b640cd8f5e 0xff40f185368363 0xc541ac46458802 0x198e33b85648c9b)))) (q (q (q (w 0x8da00bc401002d 0x158c25246678a2e 0x1ca43988a910d92 0x14b467c45638522) (w 0x3f2296c01308ee 0xaec3b7466981c2 0x22540c380388d13 0x1f6c4b289b90fba)) (q (w 0x11dc19181408d37 0x1c9234ec2cf08f6 0x15c52446ab80ee 0xd341a7801306ba) (w 0x1ab633b893a869f 0x1f74335808d11a9 0xdbc35880dc8cd7 0x1abe169831d067e))) (q (q (w 0x1ace490848317ed 0x2d1408381e70659 0x1d0c24784910606 0x1a1c3f887eb0dce) (w 0x1ade41f88dd0622 0x115e60b8457126d 0x15d235cca550041 0x15543cc875b0932)) (q (w 0x27e42e6882f142e 0x1a640cb46bb93a6 0x1a6413982aa8d7b 0x1a6617a81ca84e7) (w 0x30b235fc4571231 0x2b7440846c584ca 0x22fc2d686be8d97 0x24dc16288e90592)))))) (q (q (q (q (q (w 0x314c49846bf982e 0xcac69e89350be2 0x2e6449c868f0d26 0x77403346d38a26) (w 0x1142cb86071052 0x1b5c26a890a8daf 0x249460b8937034a 0x299449c46d98b5a)) (q (w 0x24d4033837904be 0x242c6b886071052 0x24dc36c893109aa 0x1b662d68925182e) (w 0x1b64369820f0c55 0x1a02107c5ad0ffa 0x1b4e2b5862b850e 0x274c4fc85530b9a))) (q (q (w 0x2bfc4988d3d126a 0x83c05088fb067e 0xb0416488bf0d7e 0x305c49b82c511d2) (w 0x17c265420f91aa 0x179c05546bf8aa6 0x249435c890a8157 0x305c49b84d309ae)) (q (w 0x301c13384608db3 0x1b6e4128a9c88c3 0x217236fc6d9041d 0x12bc48c46e388d6) (w 0x2fca374c20f0dbe 0x2094655845915e6 0x2b0c61f821b00f6 0x23a410dc0c915f6)))) (q (q (q (w 0x246437488bf058e 0x24dc160820f0dbe 0xb3c10d420f982e 0x86c36c89188437) (w 0x6633b80188db3 0x1b7e60b8665126d 0x2a3c19c8c4d085d 0x19dc49985c317fa)) (q (w 0xe5413b844e8dd3 0xc040bf86bb087e 0x29a409182070f32 0x2cfc4bf85551892) (w 0x274c4fc87db105e 0x24dc10786650fba 0x16ce13d85b3182e 0x1aee2d983791271))) (q (q (w 0x147c00980ed1249 0x274c4dc84610876 0x199448c87dd0fb6 0xb4465389c90436) (w 0x83c417832b066a 0x3b61678c17126e 0x27943ff89f10dbd 0x12bc10d42d1841e)) (q (w 0x274c41784611232 0x1f6c4dc82d10fba 0x24c4076820f0cca 0x24e460b89370d76) (w 0xad4267421b8b66 0xc8c66087cb151a 0x148449287e1068e 0x1a4c2f386170436))))) (q (q (q (q (w 0x26e431780ed0d22 0x1aec49886650fb6 0x24dc2d98939041e 0x6447d40ed982e) (w 0x2a7c374401981da 0x644748c550fc6 0x83c33287db1372 0x16cc49c8c17126e)) (q (w 0x14c22b850481db 0x2aec34081230636 0x83c33287dd13a6 0x173413d8c17126e) (w 0x2be4133874d0f26 0x315407684b30a3e 0x1f6c4dc801911d2 0x305c49b820f0cca))) (q (q (w 0x3b647d85b31272 0xb9452884611231 0x2cbc4f2880f019e 0x274c417833104e2) (w 0x1f6c4b289b90fba 0x16cc49c820f0cca 0x644748c17126e 0x11dc67c401981da)) (q (w 0x86e35a858081db 0x305c49b82a10041 0xb462eb8222856b 0x24d412e8add19f1) (w 0x2e8403343478032 0x1ac423b847b0026 0xad4412825d04c6 0x115e00c893504ca)))) (q (q (q (w 0x249460b84d5126d 0xad44858457068e 0x11ec2df8d38856b 0xd1e1858cab0d02) (w 0x274c15a8457826a 0x305c49b86650fba 0xad600c8935041e 0xcac35882e506dd)) (q (w 0xc7400c89350d22 0xad42f3896311f6 0x83c60b893713da 0xad436c88e8856b) (w 0x2ac1a381ec856b 0x1f744e982b504ca 0x83c60b89370cca 0x24e2055c019126a))) (q (q (w 0x31220f6c0ab0cde 0x7442b28a710436 0x29ec4e9882f1266 0x83c33287dd13f2) (w 0x7b410dcc17126e 0x24e412d890b0aa6 0x6449a86b10156 0x195c4ae814283db)) (q (w 0x184c0688591167a 0x1ac413281ed1262 0x2ac49c8019126a 0x32ac1a683d08287) (w 0x1ac423b847b0026 0x86e2aa821a83db 0x1ac432b858f1216 0x7b433789330c26))))))) (q (q (q (q (q (q (w 0x24d4055893901a2 0x13dc00542b58032 0xad412e8b990a9a 0x24dc33780d103da) (w 0x2ac49c820f182e 0x34600c89350d62 0xcac1a289e711f5 0x179c696893283db)) (q (w 0x115a15ac69f1462 0xad45cc861b04ba 0x274c4bd896503da 0x19943ee87e30fb6) (w 0x22fc0688931031e 0x24e414e88e90286 0x83c60b89370156 0x6600c89350d62))) (q (q (w 0x1b7a055c34114d9 0x19dc47d40d1841e 0x35220f6c66b0287 0x3443ee89d30ce6) (w 0x24cc2e180191272 0x111c1ab8402853b 0x16dc2dc855f0836 0x88c04e8a80856b)) (q (w 0xc6415a822d0ec2 0x2cfc50b8bfd151e 0x1eec54f89b905ce 0x1f743f187db13a6) (w 0x170c14e80d10c2e 0x6446a882f1266 0x305c49b820f0c5e 0x20bc0f680d0845b)))) (q (q (q (w 0x8b20f6c22d0032 0x7b449c422d8cde 0x2c7449b422d845a 0xa7600c88d5182e) (w 0x284610841511f5 0x22fc14e87dd13f2 0x24d400c88d5003e 0x2840a1422d845a)) (q (w 0x6446a80d10fba 0x50e10d893281a3 0x346116890b01a2 0x1a4409e822f085d) (w 0x15dc1d9869913fa 0x26e447d8a391a5a 0x1f8c3ed80a112f6 0x24dc00c88d50fba))) (q (q (w 0x83c06885e7182e 0x305c49b86650ab6 0x9a45ea421b841e 0x24c410d8932845b) (w 0x86e06886130c1a 0x2a6416a805f085d 0x8be348813d0aa6 0x8bc498860b0285)) (q (w 0x1f8c3ed897b1372 0x86c49c866513fa 0x24dc06885e7041e 0x5241ad4143982e) (w 0x1a644ff85468437 0x11f435880d10bce 0x242c0aa88bf0592 0x24dc00c88d50286))))) (q (q (q (q (w 0x1f7405088fb182e 0xb24332801911aa 0x50c4858155117e 0x305c49b801911aa) (w 0x55458e88be845f 0x6446a81431216 0x23ea0a1cc17126e 0x1f744e980a10cc6)) (q (w 0x13dc00c88d50286 0x2aec49b4143845e 0x83c0a185bf182e 0x305c4fe8936845f) (w 0xa76068820f0bce 0xa7449c861b1731 0x13dc2a380d10a26 0x1ac40a1863d045e))) (q (q (w 0xb6440e40d181a2 0x3440f689348287 0x2841078a4a81a3 0x24dc00c88d50396) (w 0x2a2a00cc0d1182e 0xc8c62940d182ca 0xaea0d2c1a50f96 0x14e452941cb84de)) (q (w 0x2063f0808101ca 0x9c401c800505f1 0xff429b400593ca 0x305c4a640398802) (w 0x83e60b890283db 0x16f2117c3df0985 0x6214ec439085a 0x19d400c42b58cf2)))) (q (q (q (w 0x16dc0f285b485f3 0xd1e338801883cb 0x29621abc55907f5 0x3944a9881108ba) (w 0x53e0db814e8767 0x349a0dbcbeb0b79 0xe21efc30b02ca 0x240c4a28109020a)) (q (w 0x4a1fdcc17107e 0x1a942a644158c36 0x305c64f89448873 0x230c55b88d8888f) (w 0x19943ee87bb0b6e 0xaec391445795ce 0x24b4590891288bb 0x305c4a744cf982e))) (q (q (w 0x14e62ce8ce68a6f 0x157e41384d31055 0x16a22c0cc170b4d 0x305c2d045a7982e) (w 0x16a660b893e8b43 0x24822d9cc1711b9 0x305c49645b9982e 0x185e60b89128c1b)) (q (w 0x23c230dcc171291 0x305c4a2463d982e 0x19ae60b88c68cc7 0x352023cc17008d) (w 0x305c69940d5982e 0x19d660b879a8ce3 0x3362177cc1705dd 0x305c5744679982e)))))) (q (q (q (q (q (w 0x1a7e60b8ace8d33 0x34aa35acc170e09 0x305c44646bb982e 0x1b7e60b8c6a8db3) (w 0x2dda374cc171975 0x305c03546eb982e 0x5660b801480d7 0x882034cc1700d1)) (q (w 0x305c2a14221982e 0x157660b855c8a87 0x159a29ecc170a79 0x305c3594567982e) (w 0x1ade60b86b68d67 0x1ff2378cc171735 0x32b2001c8390006 0xbc462146f981ca))) (q (q (w 0x46608c866a85e3 0x198a37dcb170b51 0x343c0f647059952 0x1c466a5820e8e0f) (w 0x185a391cc0f0b71 0x345430647319872 0x1cf6551863c8e77 0x95a16ec2dd0df1)) (q (w 0x15c1b742578682 0x2be30a80ae8df3 0x96a30ac2cf1aad 0x1a9c325425b8d4e) (w 0x3ae2cb80ea8c97 0x50a23ac58f08e9 0x9c24d41438646 0x12ee01484ba8937)))) (q (q (q (w 0x3ea088c5970221 0x1aa410b40fb85a6 0x18de0128636842f 0x2bc22afc55f1481) (w 0xd7c238474185b2 0x2562c7809488e3 0x18ea1f3c2f507cd 0xc4c326463b8d62)) (q (w 0x37616c80dc8c9b 0xba1c9ca4f0725 0xb14116402f86ce 0x6000800e845b) (w 0x62007c43103f9 0x142400c41fd8a0e 0x10c6285801886cf 0x62283c5250031))) (q (q (w 0x14ac00c45098a4e 0x103e26f840e8033 0x19ea285c4df0a21 0xcfc06e44df89be) (w 0x6136800081bb 0x5321abc10706ad 0x19740ac414d82a2 0x5663f5888882a3)) (q (w 0x90e44882430fc1 0x1692097c1ab025d 0x49c07c451184d6 0x117207cc2ed06ea) (w 0x123c24882511036 0x1b9c0f181e70d2a 0x1fc43e78185044e 0x156c2f48815160e))))) (q (q (q (q (w 0x89e1a385c3167e 0x4c3548cd3011d 0x89a047cb3704aa 0xb2408c87af0622) (w 0x159c162867311c2 0x19bc13d87dd0cca 0x464047868b100e 0x9ec3ee86650592)) (q (w 0xd2c3538160844f 0x260c5c78a9082c3 0x12243ed866f0ce6 0x13dc085445d868e) (w 0x234c3378ccd0a4b 0x1f744e9862f08ba 0x23e047821688bb 0x1aa41a682591ac5))) (q (q (w 0x19942d945278a7a 0x233c26a85b28a57 0x3b463e425b84b6 0x96c469852f1a7a) (w 0x16cc22e866481db 0x2714469425b91b6 0x33c5c7875b0912 0x11761a3866f055a)) (q (w 0x33142f3859511ad 0x19bc46c852f0fa6 0x12245c7875a8b2b 0x1174195859511a6) (w 0x11761a3866f1166 0x259422e86731305 0x1f743f187db12f6 0x96c46580ed0a56)))) (q (q (q (w 0x96e239884a81db 0x234222ecc7d1a0e 0x358c269825f0296 0x149c5cc853d0d52) (w 0x117407688d30b66 0x3b42938b9911a6 0x96c27a814b8b66 0x96e63e834d1732)) (q (w 0xd3c4cf853d01d9 0x1aa412d84770a9a 0x96e1a68b9918fa 0x43c08a8cd30025) (w 0x1aa4076814b0a4e 0x34f429e40ed84b6 0x4c12e8a948297 0x1aa4076834b02c2))) (q (q (w 0x3b404780ed04aa 0x156c2fe89b081db 0x96e0498c7882c3 0xd3633185c30c35) (w 0x1b6083810500d9 0x319222ec3870475 0x6440ad452b80d2 0x56e2aa81e702d6)) (q (w 0x20422cac673041d 0x116408d42218442 0x46e358826304ba 0x1696655847b19f1) (w 0x152a2e1c4d10c2d 0x14242a645fd8a0e 0x10c4033467b88ee 0xf341c6443186ce))))))))) (q (q (q (q (q (q (q (q (w 0x1a5615a820e871b 0x18603280610a15 0x1832227c837089d 0x170c306474d89a2) (w 0x329c40c82b88b87 0x9ec16481188573 0xec2d181d48ea3 0x1d5629e814b1ae2)) (q (w 0x9243abc3a90e0d 0x129c00d87128eb3 0x1142a483f10252 0xfc623987588037) (w 0x23ac1f8899b0ead 0x1b1c0a28a5b0126 0xfc6160853d008a 0x129e2938b991095))) (q (q (w 0x4a421a850b0861 0x296c5c48b550dae 0x35dc0ee83f507ee 0xea447585970126) (w 0x77602280ff0d8e 0x67c1e1804914b5 0x2aa41d4c0450126 0x6e02280ff0036)) (q (w 0x6c0a38add14b5 0x289200dc0450d8e 0x1c1c0ee801b0346 0x1d5429e82c1094e) (w 0x7760d18aa88037 0x1cf21fac7551551 0x67c1f980490742 0x4c07183f50b2e)))) (q (q (q (w 0x6c239875503ba 0x12629e80450d8e 0x1241d483d50365 0x1b1c0ee801301c6) (w 0x1d5400d8473008a 0x1c8a024c53d0582 0x1b5c39e41b389a6 0x1143638a5b028e)) (q (w 0x1d5429e82c11552 0x2892024c68b0092 0x1d5429e80490126 0x49c65183288093) (w 0x1aa46b1836f04be 0xfc423c804911e6 0xb043aa801b01fe 0x238200dc53d008a))) (q (q (w 0x2b742a740498142 0x135431c873b08ca 0x173434087f3153e 0x49e00d87310c7a) (w 0x77629b8add0a95 0xf5607e8ae30a95 0x13dc02b80990ca1 0x2b7467140998616)) (q (w 0x13541fac73b07e3 0x10d600d87310c7a 0x179c5d183e11609 0x1cc41af8bdf0b9a) (w 0x129e29e830b0036 0x216042808908bd 0x52c6b184a71a15 0x7640b2808b010a))))) (q (q (q (q (w 0xb0421a82590346 0x1a4a0b2c63d0a7a 0x26405087fd1a1a 0x924055870711c2) (w 0x146435885b10656 0x14f4132863d1196 0x28ec33785668133 0x342c55485cd146e)) (q (w 0x18f40b288eb0132 0x266185801b0e62 0x1c1c2c18c911ac5 0x28a0b2c01b09ea) (w 0x5942a084c70afe 0x15c22c825f0422 0x30465a40a38a7a 0x18840d48cd1098a))) (q (q (w 0x2b741b4835f0346 0x47c2a48b190aa2 0x11fc33b8cfa82cb 0x26e429e80a302ca) (w 0x13d4383811f0fd6 0x135439d84d711ca 0x18f4398830b146e 0x2aca051c62f0036)) (q (w 0x351c2f5816587c2 0x13d438380a30ace 0x2b7c54f84d50e76 0x1cc451b87f10fe6) (w 0x18bc2d0863d0616 0x1c8a051c0990036 0xd3c21c435f89ae 0x149c5cc824908ee)))) (q (q (q (w 0x1ff41a08048869f 0x126195869303ba 0x232c024851306c1 0x139401640498d62) (w 0x1a4c26a8303026e 0x23844dc87431522 0x328c3f586051306 0x13dc0078683012e)) (q (w 0xcac1a787070092 0x23ac2a985190d62 0x28c47782650b22 0x232c29e830b0132) (w 0x12600d87310c7a 0x14f404cc2c10d89 0xc4447040a38092 0xdbc1258345024e))) (q (q (w 0xb0435485270daa 0x342c02488cb0a7a 0x2a2093c63d0146 0x19741c0828b0206) (w 0xf842b48ba30cb6 0x2b7c26a802d01b2 0xc6434087f10fea 0x53431c84690446)) (q (w 0x99c38f82b10b9a 0x17e44f282750de6 0x12c414940a98d22 0x239432e845901b3) (w 0x1cb41c783990ad6 0x5cc3f88ba315be 0x40e0fd8685062e 0x19fc01683190c7d)))))) (q (q (q (q (q (w 0x1f1c4e984d5146e 0x14f40da82670152 0x1cc42e681031036 0x17e44f288cb0036) (w 0x342c09387070d22 0x2382054c63d0146 0x4dc4c781038cee 0x232c5fe85670152)) (q (w 0x342c2e681270e0e 0x159a054c63d0146 0x135c6a2849d0cee 0x206c05487fd13a6) (w 0x173400d87311196 0x2a631e80a31a16 0xf840558bf10c71 0x2a7c2b888e1023e))) (q (q (w 0x2004143831115be 0x1a4c16d85370ffe 0xb0455485cd0152 0x12400d87311196) (w 0x28c68581270e0e 0xfc429b40a98c7a 0xcac1b582591552 0x12405181270152)) (q (w 0x6e00d853d0582 0x99461e87a50829 0x328c10740498d4e 0x28e195833106d6) (w 0x2a628b84f91665 0x49e12f821f0da9 0x15c20eec43308fd 0xe5c390855902ea)))) (q (q (q (w 0x81422a814d14f6 0x334461184a882eb 0x13dc58c80130346 0xc0e08f85bf0cfe) (w 0x20e41a7c6771199 0x3b446f85490a26 0x22b4454816286d3 0x131c26483cd028a)) (q (w 0x84c09389570a82 0xda402b8c0d043a 0x77418187eb1372 0x135c39d8723023e) (w 0x177c16085e709aa 0x14f40768731143a 0x255a0b1c01b058a 0x15c60688650656))) (q (q (w 0xda109c5bf09ee 0x47c1818b19048a 0x18cc39d872308ca 0x274c54f84d509ae) (w 0x16fc39887fd1002 0x328c4ab40378a7a 0x23342a484330bca 0x1a444b185130656)) (q (w 0x28742ef80370d1e 0x3b446f81630426 0x14f4685801b058a 0x255c2f240378582) (w 0x152c2a4802f08f2 0x255c60641638b2e 0x29ac0a3816300ae 0x24c0228b2314b6))))) (q (q (q (q (w 0x3b401b8a1d02c7 0x6c29e82c1058a 0x27e44e986d2806f 0x91633b820e8427) (w 0x35040b5868900b9 0x27e43dd8ba90ad6 0x24c2d48445019a 0x120424384850c1a)) (q (w 0x19e202ec3d71482 0x14f401b82c102c6 0x177a066c5df0cde 0x134439141638cde) (w 0xda632982448607 0xf6c18b81731745 0xaa413384c302fe 0x2b8457c851f188a))) (q (q (w 0x145c24489b90f02 0x11541f0863887b7 0x15c40b2c1650bf2 0x1f143428681050e) (w 0x13fc1ed87a10fd6 0x186c520836909fa 0x10562fc825087b7 0x15c45ba83970ae9)) (q (w 0x1a1433f8681050e 0x362219c7a10fd6 0x1cb40fd8317181a 0x3662df867f0fe2) (w 0x99c00a80b302fd 0x15ac14985591482 0x1a043f88adf0e5a 0x99c520817f0632)))) (q (q (q (w 0x13c28280d88167 0x1ad41cb83910166 0x185c2df838f0d76 0x18e2059c2670f26) (w 0x53411187c708d2 0x15c418b831913f2 0x29042df80b31746 0x99c38f82b10c2e)) (q (w 0x8ba059c61b0a3e 0xe0406982b30d1a 0x123400a40d38cb6 0x18e406986e70916) (w 0x1fc43f98b07153e 0x5cc3408197029a 0x1c2c059828702d6 0x99c13a82b10e3e))) (q (q (w 0x1e0457c851f18aa 0xf6c21989b912ca 0x29042df85df06f2 0x183430b82690c36) (w 0x6d400d85b3019a 0xdc0b187070a7a 0x17dc565851e8167 0x190c0f540d388ce)) (q (w 0x31544f28137131a 0x307c3fe82db0fe2 0x2841888bcf131e 0xdac05180ab041e) (w 0x7ec032825f043e 0x10dc2f240658b7e 0xdaa051c11f00ca 0x83c18582590156))))))) (q (q (q (q (q (q (w 0x2c645e786810026 0x311c3d384f70fe6 0x30206cc65b0ad2 0x1a4c16b832b0352) (w 0x4c28982590346 0x47c58c85490956 0x47c0ee80d88353 0x14f416086791356)) (q (w 0x16cc134861b0b7e 0x58c06680370036 0x28c30d40d98166 0x20e412240a38b56) (w 0x19460685490a26 0x8be2d5861b03ba 0x15244e98c410a0d 0x1941178c0d0ffa))) (q (q (w 0x28c391811f03ba 0x16fc00d853d0582 0x33401b861b0b66 0x16ac05981630e0e) (w 0x274c315857080cb 0x1ffc3fe8adf045f 0x8be4fc822e85af 0x196c2a980650b51)) (q (w 0x3032032c03701b2 0x18e40d4814d03f6 0x84c39387c70ffa 0x136c32d81dd0f12) (w 0x6d416080a3023e 0x19e4259861b0b7e 0xe3c35d86b507c2 0x185c2d9801b00ca)))) (q (q (q (w 0x58c0598707006e 0xde2ef853d019a 0x167402d821d03bd 0x1804033405b808a) (w 0x30b4093846b00ae 0x16c1c786bb0d62 0xb0429e803704ca 0x11ac504806680cb)) (q (w 0x120c2a989aa8147 0x3bc04285070b52 0xd6c45481d9192e 0x11dc32380f90cde) (w 0x19c2f18ca30292 0x16fc26c86490aa2 0x15c35881271a7a 0x28c3918265185a))) (q (q (w 0x9a416086b1024e 0x14f401b801b0b66 0x81c24d406580ca 0x2162b485710ab2) (w 0x1ac409380a306bd 0x99402d80650e62 0xde29e82c1006e 0x1c8c3aa84d70e61)) (q (w 0x1cec0498a1c80cb 0x1c8c26b873109a6 0xb1429e80ed00ca 0x2fa42de40658036) (w 0x1a04108824703a2 0x152c4e9832915ba 0x13dc3fe84ad0952 0x135404b86910e76))))) (q (q (q (q (w 0x1cc4195846b1946 0x1d540a586b1185a 0x237c01b82c104ca 0x14f400d82c501da) (w 0x1eb42a440a380ca 0x1fac23280b39372 0x342c2e68681160a 0xb1407688df0146)) (q (w 0x95c46640cd8036 0x33427b845914ba 0x3b446f80650582 0xdaa066c01b058a) (w 0x25c466832b063e 0x25e27b845914ba 0x3662a48465195d 0x237c22c825f012d))) (q (q (w 0x33456e409781da 0x342c26a873b01b2 0xb1403280970146 0x336160853d0036) (w 0x2c1452d846516a9 0x2c8c50e85cd0126 0x25c0668731008a 0x6c16280ed0582)) (q (w 0x28c68580650a7a 0x28e56e8a62812f 0x42427283810dcd 0x33609b82b1005a) (w 0x23341988afd1072 0x1d0c26a86771306 0x1a043f887eb1372 0x17dc2cb87310b9a)))) (q (q (q (w 0x342c1b18b8d0bf2 0x205c29e80ed11be 0x36604b801b058a 0x164254853f098d) (w 0x19c10885bd17d2 0x34e4616846b095a 0x9942f380370582 0x3642c887950b3a)) (q (w 0x6c16280ed11be 0x19439d80970a7a 0x3642ce873109aa 0x309c05140598a7a) (w 0x1cc426a873b023e 0x1646428363171a 0x237c01b80970bce 0x14f400d82c501da))) (q (q (w 0xefc017895681b3 0x51c0a2882900ce 0x2c8c04980ef94b6 0x2e3406c80450c0e) (w 0x237c01b82c1190a 0x14f400d82c501da 0x16404b85e700ca 0x196153869080b3)) (q (w 0x14f402c830b0131 0x1960328d2c812f 0xb1407680971439 0x61436b40998036) (w 0x296c06781470566 0x135439880451646 0xcc404c82c111a6 0x9c429e80ed11be)))))) (q (q (q (q (q (w 0x366552801b058a 0xe3c1d384170109 0x28b42e684f70952 0x68c1b5824719a2) (w 0x24c08f80a304b2 0x1ff456f89d301b2 0xc2c0da82c10ffe 0x16418a853d0132)) (q (w 0x36600d82c51a16 0x5dc0f78459036d 0xf3407188ad04b2 0x47c26384c90146) (w 0x2b8417c41278126 0xd8c289812711a6 0x36434888390bce 0x26402c830b006e))) (q (q (w 0xb1407688df0662 0x25e04b801b0a7a 0x96c39840d986be 0x6c162809901b2) (w 0x25e04b87230a7a 0x1140498a6b14b5 0xfcc1d081b281b3 0x76c0cf83a918e2)) (q (w 0x296c68083090116 0x24c4698b2301b2 0xc2c16080450b2e 0x233429e809900b2) (w 0x22e00d82c5012e 0x320206ccc410569 0x1cc2093c0ab023e 0x9641fa808b09aa)))) (q (q (q (w 0x14f4160812706d6 0x233404c80590616 0x1cc400d82c5012e 0x17e42ea40598116) (w 0x2b7431285608117 0x1645d2861a812f 0x1aec0588d7a8133 0x80c03c8293071e)) (q (w 0x94402781fb062e 0x1dc13386350e4a 0xce456f872d153e 0x21943f887f3066e) (w 0x119c23485cd0cfe 0x290429e81b50132 0x186c00d85b304d2 0x13e38380590c2e))) (q (q (w 0x1e617380b30fd5 0x1a440a683390d55 0x2c1c3f589b918aa 0x27434840998d02) (w 0xb5a059cc550d1e 0xc6411180b307c2 0x119c23480790132 0x13dc30b8a4108ca)) (q (w 0x1b7415d40798b9a 0x15d411d84e10552 0x196c2ac868f0d22 0x26e45ba8bb9072e) (w 0x2a7c56f822f0426 0xc643e487c70f8a 0x18cc1448287062e 0x6d42e68079160a))))) (q (q (q (q (w 0x16cc1348a410a7a 0x16430b861b0036 0x25a027c04f0e0e 0xbe203cc585033e) (w 0x186c2e6860d07b6 0x1fc204bc1b50c2e 0x263c3fe82db019a 0xcc40508311179e)) (q (w 0x25c2598677041e 0x15142fc85f70b9a 0x290429e8707009e 0x186c00d85b304d2) (w 0x1244196404f80b2 0x10744c7832f0896 0x17b453d816b0722 0x1bac624884f075a))) (q (q (w 0x290400d866f0ace 0x185c188804f068e 0x1fac3a187f115be 0x83c30d85cd1112) (w 0x263a04bc0590b66 0x261c1d681e707f6 0xdcc2b384470656 0x2c1c12586a90cde)) (q (w 0x13c1a382c1012e 0x22243f987bf0622 0x16cc107861b0b9a 0x64c0c0409780b2) (w 0x26654985790aee 0x13e0278673012d 0x25e0228b911645 0x17630d848300b9)))) (q (q (q (w 0x183400d836905f1 0x16430d85cd00b2 0x1c8c27c82f88167 0xbc4ab80670c0e) (w 0x152423c86790b2e 0x51c05984f70a96 0xb045918a5b028a 0x1a2c29e804f008a)) (q (w 0x24c33c402f80b2 0x1a2c027853d005e 0x4a404b402f80b2 0x1fc415a8674812f) (w 0x9a402e80a90dce 0x159c30d801b0b66 0xbc37585450316 0x1a2c33c80930c1a))) (q (q (w 0xbe02c853d009e 0x165c02280ef1645 0x16e402ec6070126 0xb043458679005e) (w 0xbe02c804f0a7a 0xefc1b282590fc9 0x13c29e82c10d52 0x2a602c802f03da)) (q (w 0x25e58880970215 0x142c29a84791095 0x25c1ea8a5b0252 0xd1c02286a91622) (w 0x13c01781ed0152 0xbe02c853d0582 0x25e01782c10065 0x84c3d787fd00c9)))))))) (q (q (q (q (q (q (w 0x159c2d9801b0ab6 0x16437885a90316 0xdb44e740658e0e 0x34f4642863b103e) (w 0x194054c59104ca 0xbc01b853d0582 0x21c32081d880cb 0x133467c8cfb0ff2)) (q (w 0xdb4298834303fe 0x1b1413286110c1e 0x42433040879a7a 0x35c63940b38922) (w 0x9d41bb86f3023a 0x2642de8605081e 0xbbc5a2810703c2 0x1ebc6b087371482))) (q (q (w 0x3be2d9820f0142 0xac434385d90445 0x49e083810509c6 0x9d463986f301ad) (w 0x269427540d7823a 0x8fc2de83f917d2 0x35c096851d0026 0x35e24784b3024e)) (q (w 0x35c03986050131 0x1fdc53d84830b72 0x1bf456f86e70dda 0x2cc07787470e92) (w 0xcac25982691482 0x2843d78d610e6e 0x185c2a985b3041e 0x11ec23b8ca305f2)))) (q (q (q (w 0x34f418580871a72 0x19405485a90d8a 0x16401b82c10e0e 0x14f401782650036) (w 0x123c1964065812e 0x1b9c3a1815b0922 0x1fc43f587f7065e 0x58429286870d6e)) (q (w 0x16a405083110f5e 0x12410785910dd6 0x16ec33985670316 0x1941a3866f0d4e) (w 0x290401b80970c2e 0x6c02c85b304d2 0x12629e802f04ca 0x99403a86991a79))) (q (q (w 0x1c1c28b800280cb 0x6c2d9802f00ca 0x124306853d006e 0x11ac651401b80b2) (w 0x134436285b900cb 0xb040aa860d0c2e 0x83c29e8037005e 0x6e02c80490036)) (q (w 0xd9c67d867b0155 0x343434b40738d62 0xcac35887070bce 0x328c10780a10ffa) (w 0xd1c69e85b300e6 0xb0429e86c50036 0x1bc203ac059005e 0xfc2d48a9905f2))))) (q (q (q (q (w 0x1c1c024860d00ea 0xdc0aa86170d62 0x328c10780a10f5e 0xd1c69e85b300e6) (w 0xb0429e86c50036 0xc0a01fc059005e 0x55430b803f03fa 0x183401780370a7a)) (q (w 0x6e00d804900b2 0x1622017c2f90cc5 0x32ac63d403789f2 0x30a201fc3670862) (w 0x14ac10740498a26 0x13ec0be40598c7a 0x1e3c19a85b703ca 0x1b943738c630f7e))) (q (q (w 0x120c2d5818b1482 0x19142db40738b72 0x16ac0c58a410b6a 0x197c17f84e880eb) (w 0x15ac13f8664810f 0x25e56f89f10dce 0x2666128ccb1529 0x2a63788a990b51)) (q (w 0x14ea059cd6d1295 0xbf44c0840107fe 0x5bc58040d784f2 0x2404679894281df) (w 0x49e1d78ad6823b 0x107438d830f0475 0x72a094c26b070e 0x2ec4313413784da)))) (q (q (q (w 0x23bc17088ec828f 0x4f4217414b91c6 0x58600c801282b7 0x25820b1c67711ed) (w 0xf943ad417795ba 0x23bc6458271101e 0x5da0bec9011076 0x27d20bbc3c91786)) (q (w 0x2b720c0c177073a 0x5de0bb81810c3e 0x1b2a0c0c507098d 0x20420cfcc9506a2) (w 0x155448e41a98a0e 0x6de5ea84268367 0x107427d85150d81 0x72e1ca84bb0576))) (q (q (w 0x766500866d0eb5 0x9401386c3102d 0x5bc2b540258052 0xb2013c5550b96) (w 0x27842b54029901e 0x76e61b85b6805b 0x2ff20eec4830f65 0x1b2a0efc91d1652)) (q (w 0x24c48841e1974e 0x2fd4049c91f09ae 0x80e26a891083cb 0x2072002c00512c5) (w 0x57444842118646 0xc8c15c415d8486 0x2ae0558370843b 0x492117c34906e5)))))) (q (q (q (q (w 0x15aa092c5b90d76 0x156c039423f8ab2 0x1ce33185a90de2 0xca121c169037d) (w 0x309430b424785b2 0x966225859484af 0x2582055c3210155 0x333c335425b8a0e)) (q (w 0x234c22888ce8513 0x1d42153c4d309ae 0x1322154c01b199e 0x11d408842d78a0e) (w 0x171c55b88bd008a 0x134c25e8d1316e6 0xb8601b82d68223 0x173c471873904d2))) (q (q (w 0x2adc45c859105ba 0x114438281d10aaa 0x44615384d70222 0x8b61168d7f1169) (w 0x182c2c88c2700f1 0x5fc25d81b080f3 0x1a140dc8809197e 0x27e44e98a0104c2)) (q (w 0x6c60b88b1d0fba 0x20ac0d8801f1179 0xaa4088860b097a 0x22e2177c4d3054e) (w 0x114403c88230362 0xa9c15484d705de 0x58c48e41118222 0x19943ee849d0142)))) (w 0x209c46882a902c7 0x1118222 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,93090387505635191219912739),(1,572008833682432053),(2,69293757928318545738040662075149574174),(5,1053969314518630456),(6,14295695541),(7,633898146049130697424906993724),(8,127006143865001),(9,13825851550),(10,36270652577777240387076114),(11,119989835609852520901795844),(12,14966579290),(13,12215287865),(15,132507124703401),(16,110513133887609),(17,17717329929),(18,1603450804214628357),(19,195720250761257),(20,63476924660170838931535364402050383918),(21,93090424367598141247471652),(22,32644612943661404952756232),(23,8053932122),(24,382843905034723349),(25,132505581199544),(26,1144024818485993593),(27,486442641933377586),(28,264946674236677399775751061508),(29,132504641650857),(30,873798943896756375),(31,9445818454757871099994),(32,427444169171670179918881985759796162478106),(33,1513254010252525640),(35,571991791252185129),(36,1153054010523590751),(37,8892267502764704694441),(38,9445818460257040015535),(39,1080973873946984505),(42,1842014031989407748),(43,15906611389),(44,460568705424967415047150878802),(45,72846525293797038355775657),(46,69823325301044927494783145),(47,14094924830806597451855),(48,121510263365723),(49,963872586918969395),(50,132505446883515),(51,13691617436),(52,102266796179507),(53,195728774201380),(54,225328664007592532174134534148),(55,140200014946472),(56,8892375605648637223070),(57,4746653363750316607183817321963570),(58,60150000970799032473778193407108415506),(59,222656339492894),(60,1085496718316462249),(61,94569275646117),(62,118210990366889),(63,968380584794800279),(64,1148536115969843381),(65,52178243255090629814032643203130474515),(66,881445951772531728233001189404),(67,104575551798932478733279283),(69,1765480880501809182),(70,13909417050858192330756),(71,17114726583),(72,1720533395853025308),(73,72544072541030283754807408),(74,132506654941367),(75,15532703504998559531061),(76,9445818450360965513399),(77,1616862092597116990),(78,1765463286167887918),(80,27984879669),(81,14430093486),(84,108207494967633548543713353),(85,1153034766855307421),(86,4132421980222996709406),(87,9445818463007362638025),(89,108208232882491324453748774),(93,132503903330480),(94,1243039680132513813),(95,968380584862064802),(96,117111008805013),(97,13490364585),(101,58639839055843078547243170),(102,4694826836850772840212590222060745470091943940),(104,743160466218172472),(105,4685981960859585994825),(106,9372026955621683495032),(107,492747146356904089408856137920646027132932),(108,208919759519829),(109,1153035866434044063),(110,1080967277212786856),(111,1085495069049077975),(115,1144016572014116915),(116,116560783286356),(117,127007083389097),(118,17114234932),(119,881511234947454604767563980841),(121,104465886920853),(124,1153018272972775574),(125,1085478023397286057),(128,980472087971674499862600310788),(129,129204830552118),(133,17114562775),(134,71939646596770361905701022),(135,1761439),(136,1085494518017851513),(137,14020606488585172320348),(138,1153061708312854702),(140,98967321255976),(141,140203907522737),(142,124830446366310417776132149),(143,15503909071),(144,1148544912062865577),(146,64080447677696165569814578),(147,196828622020711),(148,427412266969547655196163672719884716097540),(149,9445809448109915742365),(151,1044962119492493475),(152,1148544910922014889),(153,208914793275469),(154,132503769096368),(155,1787965339506991108),(157,208913316618269),(159,125731753507048062728749078),(160,1085479673134514357),(161,15503835319),(163,628946084140181156975929663544),(165,107603253436816251594129462),(166,14094681636423095124008),(167,56078381670437),(168,69786477970019380880001220268119252996),(170,132506990485673),(172,226506643562549),(173,3505286745255513153582),(174,8486470648443740422309),(175,102266259726501),(176,122609372348506),(177,7821964468991008612356),(178,500916747894234206990978278207344506798084),(179,9445818460807668277424),(182,70125556782979528468537500),(186,4259926916113529550485711671367271839837683716),(187,1058472920455127223),(189,70728801847339974283460660),(190,312071342385230579708064942380381913906495712605487160),(191,1747438439814627332),(192,14430027866),(193,98967590600869),(197,15704457325),(202,10846928735012546469922),(203,10847144907794660253730),(204,10847144912193109418018),(205,6789190041979644567688),(206,129206978265146),(207,118210050842793),(208,1603340848153141321),(210,1058472920454979753),(211,7933005284633898033310),(212,14429904986),(214,71032915189935411398230174),(215,1085489020191309999),(216,4464494902595920666628),(217,128657088340052),(219,520002966816173987934971126534882799796254),(220,208912913965085),(222,72543482087569746016297012),(224,102815612354600),(225,208921504948332),(226,14094465497185146363998),(228,15532667449810442690601),(229,3858152796584435672251392558029353611125997572),(230,11437481256048577101871),(231,1040449724912951465),(232,1917037),(233,117111680049321),(234,132504641413286),(235,8518926498716831436373667839639556),(236,126034132639502495969091634),(237,33249445018061265269309482),(238,117661971996755),(239,7748509412864877779840153089351764),(240,140751918260393),(242,8855477603454082293872),(244,2576101250941131395784070798860322),(246,17046683768),(247,1058459173606678686),(249,1058448727910678691),(251,77380144857966263704133840),(252,1144046262184214612),(254,14832803930),(255,118209849319572),(256,132506654990537),(257,1080973869852786775),(260,16174620735),(261,140203907424440),(262,544997683426402360),(263,12483231802),(264,127007418941623),(265,1878060424818532405),(266,544964695325745172),(267,140203840168104),(269,9371950397177200033966),(270,1040449725248503991),(272,1148536114761769080),(273,1769956437951479812),(275,15348839553759364046901),(278,63476925078622380529403831587313197103),(279,1153022671958966431),(280,10920972421984172711972),(281,210015244501039),(282,777511577262194832877031866391),(283,4685981953163273084932),(284,140203907285167),(285,1783467236833591300),(286,1823999633479925764),(287,195720317796387),(288,1603410125640269892),(289,10920724719606218145827),(290,15771566138),(291,132505581199543),(292,17114448063),(294,4685981960857706684457),(296,1369121227842879528),(297,1369155862660497452),(298,1499295),(299,132505916080200),(300,15238159088766344118325),(301,127008023060570),(304,1878047777616207907),(307,213860246470686),(313,107605835413450544845873187),(314,217708537167902),(324,1085494516071202856),(326,121504155926584),(332,995407680184426668),(334,1071985918763180202),(335,846776247090700436),(338,38387453497865138430500917),(344,215509513912350),(346,1531994),(347,1751936541212688388),(348,8523364149236147355831),(349,1787965338231652356),(350,140202162446505),(351,1035944475950522470),(353,140750240579753),(360,1769974579893338116),(362,1720571878760570927),(363,14429634650),(365,572016532612694076),(366,127008022913193),(367,225330175238654026754770034692),(368,7932775551019418034226),(371,208914793013293),(373,1769950939722170372),(376,163424407381515613989675089924),(377,8781690628808310538391),(380,1925210),(381,14094924879186719760487),(384,28110846098317549125206020),(386,6369414459848786694579663816376346),(390,14429905055),(401,13825990839),(409,1720444883556589615),(413,1745077),(419,2089050),(422,131957099790445),(423,129204696334388),(425,188421),(426,8781695141206379839646),(427,245139633608178875969919213572),(428,314460346836157933512206548996),(432,132506789331164),(435,14832738394),(444,8523751527),(445,1765480878152605755),(448,216060678782980),(450,1751946989861617668),(451,1787979085415464964),(452,486442642000347196),(453,8781713157804114108586),(454,1040449724980166851),(457,118790096345335697382801426),(463,562164749229097570219685738814962668101636),(469,1144024264971591767),(472,57491017589530227767376192838092308498),(473,14429913271),(476,13208440770560141221967),(477,68623971425746554798507030023783464990),(478,56831109137904124992277285376623132694),(482,508960640070230084),(485,1040445326933655747),(488,1153054008510218415),(489,23576045938032805247467550),(492,229253677752355),(495,100617461145637),(499,1711499811876470843),(500,117661972283475),(501,14295670877),(502,117661166936149),(503,32946032764349315459284996),(504,15503909038),(517,213861655527428),(520,1914091971288031279),(521,486421748863377444),(522,91883048272674323580682280),(530,544985586717884445),(532,8892389116999288594608),(533,13135135721761327120452),(535,3505286745255513014302),(536,14832468058),(543,22971841336692315527544836),(545,13577312606038266601520),(548,1058472920455176231),(549,1860040527677186101),(551,1022656044101626319253721800708),(552,132506655056073),(553,4686017992405652463672),(554,22971398560786952654913540),(555,4746653354080422687793224968765482),(556,14832804012),(557,1751948089373245444),(558,27506124898046812728033284),(559,1044962120968954014),(560,7748821341412359110730761220898820),(565,16174981325),(566,8458007468476313027856074497294340),(568,72846562344923817854869685),(588,1711563578718986323),(589,22971509232241996432949276),(590,1878059874123161604),(599,14295670953),(600,120960574849045),(605,3136257265096450080786),(606,117661972889721),(607,124826276740063985788190775),(608,93694961127440391994794022),(613,69293758047160790136698516317545922564),(615,117661972889720),(620,16175038669),(622,8032611661429480801512135193804826),(623,139653681725531),(630,2877975834164675854366),(632,1153054008375992495),(633,51509126438461276576852143461451923460),(634,140203840430280),(643,14967038042),(644,14966972506),(647,1044962121573056710),(648,29621708116834920140546068),(655,1720444884227907663),(657,1144030867007455353),(660,28110846098320297904275460),(662,132505580978334),(668,72846267097939997462438057),(673,15237848374478392541266),(674,1080992561953177711),(686,9371981886635362418726),(687,14363033605),(689,2211010453457959771250509704626196),(690,25503285340),(698,28110846098317550266187780),(704,128108541313192),(707,1044962121572933815),(710,14020426318211395190856),(713,1144024264971591765),(714,17113743418),(716,3394471156330082484244),(717,131953945608298),(719,208919893598293),(721,122608902725799),(722,132506050863285),(723,131957033337000),(724,15436021862),(726,14429905065),(727,6863008549512208138260),(729,12080578612),(732,14228062292),(736,572019282264277054),(737,117661166927957),(738,13577312605488443662409),(740,195719647109197),(743,127558852731078),(744,13134590733973237112873),(752,132507057873052),(761,3984920108869878431818),(762,481917599480193065),(765,110513200898196),(766,140752254066778),(771,117111478624413),(774,14362280022),(776,132507192090782),(778,113261980065942),(779,13422755912),(780,140753663393993),(781,16107110512),(785,1035944470648766551),(786,127558852731075),(790,25503285469),(792,1342130966160039973),(795,25692477869176789232009237),(798,12214796342),(805,140203907596471),(806,38386272807148185377529860),(809,38387379683865596896174135),(812,210563725221973),(817,15704457322),(819,4685981951513737207812),(820,101167351980168),(821,11275272232),(824,1711470125062750300),(828,139654084739192),(829,1153054010523639898),(834,25501802541),(842,8053801018),(845,113945944359015529247596585),(846,132505178398901),(847,15533122346360974778418),(848,11437233557519181594646),(849,28186476604),(853,167680758104094),(854,126456387420262),(855,102816619602088),(857,126038338654803130382508082),(860,118210990350457),(861,116561655300165),(862,107605245117662175701565479),(863,8458710699116307389715012967956484),(864,12765570287955625025562),(866,132503769120937),(868,3514709),(869,14429905070),(870,121504155967544),(874,140750106263721),(876,6862999509330825773076),(877,118210923258024),(879,13208949749344904347686),(880,579387977797812130688010534940),(881,16174981301),(883,231453774987314),(884,94907539839257720167825439),(885,15704457315),(887,3252501),(888,1053968765165699183),(890,1603402427918024807),(891,3219739),(892,1153051811567354040),(893,126458200129638),(896,3383643),(898,128657089167466),(901,3252519),(904,116561655840826),(905,121510263562434),(906,544992184458739750),(907,12282134664),(908,3219755),(917,860291441200300126),(918,3449141),(921,3547445),(922,3219781),(924,8892375605649576878231),(928,13825925294),(929,3383611),(930,3416379),(933,3416411),(934,117655797932105),(935,3219773),(936,92367097372725),(937,3187007),(941,229254751731762),(947,3252551),(949,3187019),(950,3219787),(952,837768498012119080),(956,1144046262184230998),(958,3449173),(960,3383639),(961,27985240141),(962,3219805),(963,120960573808661),(965,93696437038120666986373161),(966,846777897163514024),(970,8634112153374935605300),(972,195719647174733),(974,128654135631929),(979,3481957),(989,3416427),(991,3481963),(997,1058472920455176358),(1000,15237978948626922537015),(1002,1603340847884378153),(1003,824258248886730900),(1004,1387141124581662761),(1012,64382531504577646560714802),(1015,3984938117768413618217),(1021,115758816687716191296962619),(1028,1711563576638349353),(1031,115463853326510728799469599),(1039,132507192058014),(1040,104576178997238185388007450),(1042,13423149193),(1050,108208232837426736717086790),(1052,1720444882952609847),(1054,16108044397),(1056,227054654545955),(1060,10920747242002669969446),(1061,17114579152),(1067,195728505659460),(1072,13355951675504417628234),(1074,572017633064091710),(1078,11437526295343385714710),(1082,1085496718316200105),(1088,14765695157),(1092,208914457518133),(1098,11437553315291949621286),(1100,140200014946470),(1104,140203907596463),(1106,959366234553327672),(1110,118210520432791),(1194,1153033667343679647),(1196,66528037535800),(1199,1044962118888358051),(1200,127008492937417),(1201,1720444884026351671),(1202,3383607),(1204,544968543952085028),(1206,102266125508775),(1210,93695551328666912121307177),(1211,3984938122718229372978),(1213,3481959),(1217,102266796671027),(1219,199018987479114),(1220,130306423562409),(1221,1630365194897940522),(1222,231452701007907),(1224,195720318345252),(1225,1603335349118509092),(1226,3383655),(1227,414363605069635620),(1230,104575551794423932041486355),(1231,140753663131817),(1232,115463336817676664395079716),(1233,9371765736944067092537),(1237,486442641329258546),(1238,195719982514212),(1239,1711508612063764588),(1243,9445818464107142906061),(1244,3383679),(1247,31132348864501445294366740),(1248,130307833176236),(1251,140753663410377),(1252,104465887043734),(1253,34156102471260893316792361),(1254,210021687222334),(1256,139653748342842),(1257,3416445),(1258,11363640238757300838436),(1260,3481897),(1263,1144030862041358423),(1265,195720653889572),(1266,210015244378174),(1268,25569468472),(1272,3449209),(1273,14295867593),(1276,3416421),(1277,14429937847),(1278,572023680512278584),(1280,3416373),(1282,210015244394575),(1287,1144031967324389497),(1288,102816686727318),(1289,15532644931812305838116),(1290,196819494158374),(1292,196819964190790),(1294,1144046262183952436),(1297,1040444775902650537),(1300,140203907711184),(1301,11363446581224343371796),(1303,23892639749),(1311,7220805239338911248834310493773852),(1312,983045),(1319,23891640325),(1322,118210990366901),(1333,105015709786248),(1335,13135162773048992120900),(1337,195720251088973),(1338,126458065084500),(1341,195719647043657),(1342,15385620501941931622450),(1343,196270074069052),(1345,14094393464882962882622),(1346,1630365194897940554),(1347,486442641329111076),(1348,195720318378020),(1349,544994935116857380),(1350,1071983718196240547),(1351,1720444884228071518),(1352,227055728476210),(1353,1612349146650828835),(1354,140750240538800),(1357,1144006672784990245),(1358,14429905032),(1359,3481969),(1362,3449143),(1363,13208364209366475661353),(1364,1144046262183968822),(1365,131407411994782),(1367,1603340847884443689),(1369,202317723713616),(1370,127008023060575),(1371,544994935116832809),(1372,66526627987512),(1373,66527701991480),(1374,129208052138042),(1375,126455917600820),(1376,572017632124567612),(1379,29621708125842119395303462),(1380,3137905),(1385,508967238280904784),(1390,14967038126),(1391,3449189),(1392,1720444882751512638),(1394,267415602438437107638873694244),(1395,15705358435),(1397,1085497268139516062),(1398,4685914397519326462002),(1402,954865383704813626),(1403,38387564232380472663433271),(1405,117110270763172),(1408,107606351922296704683540516),(1411,508967238280642608),(1412,132505178448053),(1415,3252549),(1425,13490266262),(1426,9371999958213174616116),(1428,9371900854832250650687),(1429,1720444883825385566),(1430,14094393462681053945950),(1431,11437553315291949621270),(1433,572019282264440924),(1435,12282355881),(1437,13577312605488510738501),(1438,9445818464106941358256),(1440,231454446207044),(1441,13208440772759499759657),(1442,1414164371814653994),(1446,9445818464107209818285),(1448,1720444882952609823),(1449,127008023060663),(1452,14899929111),(1453,1080990367828926536),(1454,14429905044),(1456,13171227499348166475796),(1457,14093884491596361588791),(1458,1085496718383702214),(1459,1603340845535633449),(1460,9372026979813220622421),(1462,229260523905131),(1463,3615944689500274704420),(1465,128657222557782),(1466,1603340846676647972),(1470,1324112719359836199),(1472,14899929247),(1473,1144046259230531642),(1477,17114521783),(1479,128654940856372),(1481,486442642000461874),(1484,17114587310),(1486,9445818463007429755053),(1491,140749770711209),(1492,195720318345284),(1494,34156102471260893585268777),(1497,25501851693),(1498,195719982325801),(1500,195717969240100),(1503,855785096552505507),(1506,12765570287405265166362),(1507,104575551798932480008347677),(1510,11953981098307493601346),(1511,208914793062453),(1512,1144046262184001594),(1514,115463853326510728799469615),(1515,1720444883556819023),(1518,8781505959233624285350),(1520,1720444882751307807),(1521,1035930180957028413),(1522,66524413337641),(1523,208913316675613),(1526,1153033667545096376),(1527,208914793062445),(1530,1080981572541161584),(1531,1878059875398467634),(1532,752757008528485587979675664392),(1533,6166585459806601243530703592038436),(1534,1720444884228071486),(1535,14093884491596361850967),(1537,1603343596932210761),(1538,1720444884227596335),(1539,1720444884227678255),(1544,1657386792662163504),(1546,900812292571717672),(1549,1720444884026613847),(1550,1153054008107524271),(1552,195720250826793),(1554,16175038665),(1556,1153054010657964233),(1557,15532464787827211018276),(1558,132503769120944),(1560,102816686727334),(1561,9372026955621683495024),(1565,131953878474810),(1568,208914457780309),(1571,62128984391748),(1572,23891632164),(1573,226506643832892),(1575,208914793324629),(1576,8855491114250145751124),(1577,127006345191593),(1578,1720444884227645487),(1579,7822239208911122407465),(1583,115465033918148490453106719),(1587,1071984270166646959),(1590,8855491107653075984456),(1593,11437553315291882373142),(1594,127558852419759),(1595,900818889641467956),(1596,963869284424654900),(1601,88255385108873683681992741),(1602,1085498367919587497),(1604,104465887043750),(1606,122060220784841),(1608,210021687746687),(1617,13691756731),(1618,1085497818096574677),(1621,13691756725),(1625,1071984270166909123),(1626,11342626964),(1631,11363577186163292930067),(1633,1148550412104351934),(1639,132506654793897),(1640,1071983719337189542),(1641,17181827279),(1643,1040442578087477443),(1648,1080966177230815293),(1653,106664910143639),(1654,14020606476490543685690),(1659,544996034964029478),(1667,900818889641484340),(1668,1080992561550032952),(1672,963886880973070394),(1673,1053959974776938602),(1676,14295728309),(1677,1080980472224227440),(1679,1080966173673971770),(1681,954873084380127286),(1692,1085498367919390896),(1693,208923317321788),(1694,16174792873),(1695,1080992568865448047),(1702,132505178308764),(1703,1085497268072218799),(1704,12147933320),(1705,15385093523612199698485),(1706,14295720117),(1708,132506051117264),(1715,9445818463006825767088),(1716,115463853326546462927396895),(1717,954862088324022309),(1720,16175055049),(1721,16174882911),(1723,8560329682881969725576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e6410c89c10a8d 0x11f402686570c9e 0x1a94309866f0b1e 0x112c39487d8809b) (w 0xcfc37c80ae854f 0x1ac461282d90286 0xc442258c4a815f 0x309405784f7041e)) (q (w 0x176418b8ae4815f 0x1bac05742a982e2 0x2be08885b30316 0x182c633825506a9) (w 0x185c2c78481015e 0x4442dc860d09a2 0xae015856e815f 0xc2c4cf866b02e2))) (q (q (w 0x1ac461284f70d0e 0x2a443d087eb0e52 0xbbe134818b0dd6 0x2a443d087290055) (w 0xcc439681508057 0xac12283110fb2 0x193c27b85130b7e 0x1ac46128d7105f2)) (q (w 0x11f42c785b91482 0x5c4305863d04d2 0x185c24081ed0cd6 0x7c2dc860d09a2) (w 0x6c31e82ef0c16 0x12042688617015e 0x4442dc85b30c1a 0x2be16e86da8057)))) (q (q (q (w 0x5462eb86370ac5 0x38c35084490025 0x83c07b84f1019e 0x27543ec80b10616) (w 0x25943648733094a 0x2d9c3d087a90f56 0x9a4154817102a2 0x17f207bc5570ab2)) (q (w 0x1ac407b84f709f2 0x19ac0b88b6f104a 0x1bac228861704d2 0x9a4228861716de) (w 0x264a07bc66b02e2 0x3dc32d849716c2 0x9a430b866b02e2 0x3de22880af0c7a))) (q (q (w 0x1ce40c586eb05c1 0x3dc2c885cf00f2 0x2bc00d863d04d2 0x16cc01584510d76) (w 0xe22015c1110b72 0x1bac10786bb0622 0x19cc02684f90316 0x16e401583470cde)) (q (w 0x15a2015c1110b66 0x2afc0e88565093e 0x75a057c9d313f2 0x13e424188171ae6) (w 0x1f744f880af05f2 0x91c00d88cb0cca 0x31dc46f802b18f2 0x7c6698538815f))))) (q (q (q (q (w 0x6c426988bd0d62 0x19943ee89f9145e 0x168c69e40f788fa 0x1d446b8803b03aa) (w 0x44401580f68223 0x1c4c61240f7815e 0x11401d83f70782 0x54623e88c10b3a)) (q (w 0xec3b889fb1169 0x6543ad8715075e 0x132c38683851ad2 0xb5402f823d02fe) (w 0x6c40a885530f06 0x259451786850372 0x274c130897b1372 0x1f743f187db13f2))) (q (q (w 0xee088802b0cca 0x12ec0cf8a9b0ad9 0x1d6c134826f11e6 0x6e4482817f070a) (w 0x28413085c90d0a 0x19943ee89f913a6 0x5464a085531086 0x2bc07b81110076)) (q (w 0x135c486403b8056 0x35a44fd88e281ef 0x28bc2a9805f0996 0x274c0dc868513f2) (w 0x259426b8711122a 0x1f6c050897b1372 0x65625e87dd0fc6 0x6c3a886b103c1)))) (q (q (q (w 0x12f407b81950cca 0xee01580af0076 0x74407681111575 0xec1a384f90cde) (w 0xc442518510815f 0x6c4c187111356 0x74425e8b8b0ce6 0xd1c24180ed015e)) (q (w 0xac01d866f15ce 0x2be08888d08077 0xec415b837d18bd 0x4ec570817f0996) (w 0x1e0c050874b0a2e 0xf6416a89d30d0a 0x446413816281ef 0x2be01d88d1015e))) (q (q (w 0x6c0b1c5ad0ea1 0x234425e8111032b 0x104a01dc03b015e 0x1662057c31702e6) (w 0x44618c85030172 0x16e13282ed00b5 0x1a8a0cfc26b0b29 0x128414282831856)) (q (w 0x83c33b818a83ab 0x7862d981d784d6 0x1b2425284f90569 0x7540f085690f52) (w 0x197c2d485530b72 0x7562d9826b041e 0x19ac12581710059 0x1ac419f8d3d152a)))))) (q (q (q (q (q (w 0x9a431e826b041e 0xadc36781d70046 0x16e452081d5072a 0x9b41eb85a90aa6) (w 0xac01d85b304de 0x1e8424b8a908047 0x154c0b889ad137e 0x16e02d8154805b)) (q (w 0x16e42d9802d0cd6 0x8c015803b0b52 0x7c093804a83ab 0x1ca414881710cd6) (w 0x128c3ad8a910f5e 0x16cc0ea838f092a 0xac2d485530b72 0x8e011847d0076))) (q (q (w 0x9a410789fb0c79 0xab431e404b84d6 0x49e65a8b5d019e 0x2a4442b8483005d) (w 0xa3c39787290f4e 0x76439b81270162 0x34f44cf832b0616 0x1ac4025802d0cd6)) (q (w 0x18342d485530b66 0x1aec2dc861709a2 0x8e01d802b0046 0x19dc0c58a7f00d5) (w 0x9fc23e855109ee 0x9ac10786b104fa 0xb601d85b30046 0x128c149830b0389)))) (q (q (q (w 0x2a443d087290ada 0x183434f84810ffe 0x5c46b880330a26 0x1ac416085a90aa6) (w 0x16c335820b03da 0xec2dc85b30056 0xae01680230582 0xb63588c1d0d95)) (q (w 0xac30b84d10c1a 0x16e401182c10036 0x96c63c40238076 0x8c46d895909f2) (w 0x1f40de88cc8057 0x6c26988d313f6 0x237c63b80230056 0x29ba015c023143a))) (q (q (w 0x13e424f89f905f2 0x2fd433289590fba 0x2312017c4d30046 0x256441d80930362) (w 0x8c017825b09f2 0x3ac3a8402f8056 0xac017803b8036 0x1c442e680d8805f)) (q (w 0x1f744e980a11a36 0x8c017802b0cca 0x1d4416e83ec8097 0xac011804b009e) (w 0x22c31a402f805e 0x1734099822308aa 0x35a45ea86bf127a 0x1f8c4bd8a9f0362))))) (q (q (q (q (w 0x1a143ed89651372 0x19943ee89d30372 0x27ec554815104d2 0x2842698bd10ef2) (w 0x19943ee89f9145e 0x1d4403e8b688097 0x8c017802b0036 0x8c017802b0096)) (q (w 0x12c0b1804e80d7 0xbc0158023097a 0x4743f5402b80d6 0x8c27c89590226) (w 0x19bc1a3848301da 0x1d42017c02b0ce6 0x12e160801b0262 0x13e01580ed005e))) (q (q (w 0x454194812b0c51 0x2e9c1b7825f1732 0x19bc339834b152a 0xb0400d875100d7) (w 0x3b4011804f005e 0x13ba015c02b0d52 0x1014017c09f0a3a 0xac43b5804f842a)) (q (w 0x19742ab840b08a6 0xc04111817f0cb6 0x248c4048ab71342 0x3a433788bb1ad6) (w 0x1a0447b891d0632 0x12744ec89b90d0a 0x27e44e9874b0142 0x19943ee87e30fb6)))) (q (q (q (w 0x23442e6882712b2 0x135401d890680fb 0x6c3a882dd122e 0x2344011891f00fa) (w 0x284113407d8056 0x2adc45d80e911ee 0x1f453a891b03f2 0xac468891f0b9a)) (q (w 0x310434a402b8046 0x16e42d989d30142 0xac011861b0b9a 0x24e5e7869480fb) (w 0xac40458a051565 0xc5c0b98a1281b3 0x173462080928227 0x2d9c65f84ba8127))) (q (q (w 0x41c09f411582e2 0x33c04886e9066a 0xe4c65a86ff01b2 0xc4460380b1016e) (w 0x19ac008820f0db2 0x1f1c2e685b3022a 0x4433540918ffa 0xc6405c81c90db2)) (q (w 0x24205cc5cd0b66 0x44c3968adf131a 0x120c05c85b30b9a 0x2e60e786ba8123) (w 0x2c45ae85fb0b85 0x24415a86d901aa 0x1d0c3f881ed0b9a 0x186c03e80930fd6))))))) (q (q (q (q (q (q (w 0xac2d985b90046 0x121c05b84a48123 0x88c1c985010736 0x203c62a811101b2) (w 0x44c048863d04d2 0x24c3f88adf0efa 0x17342dc85b31482 0xac0f680230c36)) (q (w 0x1f43fe87c70e6e 0x19bc375825880fb 0x13e433f87eb0906 0x17342dc807d068e) (w 0xac2d980230c36 0x145c072860c80fb 0x290406a82371422 0x7b400d82c10c36))) (q (q (w 0x2dd414584a48123 0x24407586170d76 0x2b7c2e6848309f2 0x6c04987f10efa) (w 0x16cc2dc80230c36 0xad406a40918056 0x1bac0d2874c816f 0x16e40758a910c2e)) (q (w 0x396008820f04d6 0x12042b480b90c19 0x24405b80e50cb6 0x24c3f887eb15be) (w 0x186c2e685b90b66 0x246015801b0046 0x24e30b82dd0e99 0x2e61a58c53042d)))) (q (q (q (w 0x1f400d80230122 0xc433986d880fb 0x19fc3f88adf13c6 0x154c2e685b3188e) (w 0x16e41a384f90b52 0x88434f40318c36 0x278c557827f0cd6 0x173433f87f115be)) (q (w 0xd1c27c85a90aa6 0x19e4018801b0b72 0xac2d9861b00fa 0x163c32740238046) (w 0x2a74469402b88fa 0xc6467882509aa 0x16fc0e8860b0056 0x4a03ec8db0d62))) (q (q (w 0x81c180409184ba 0x396091856b0f32 0x2aec27b8c250061 0x236c66788db00fa) (w 0x71c1f18a3e8063 0x81c12785710c72 0x276454f87dd13f2 0x13f421f86650fc6)) (q (w 0x1a040918453011a 0x173433287dd13a6 0x205c17c807d92b2 0x27e40728b8f0926) (w 0x19943ee89d30d02 0x22cc03e89590b9a 0xc40118493102e 0x44466411191be))))) (q (q (q (q (w 0x233a089c817011a 0x14a431c80eb02ea 0x6d409185cd102e 0x444668c070626) (w 0x44408985cd0d02 0x27e44e98a9f1372 0x19943ee87e30fb6 0x8c249803112b2)) (q (w 0x19dc2d7403191be 0x1bbc26a80bd0d36 0x13fc612823b119e 0x205c24984f70cfa) (w 0x2f646d88b31196 0xd3a088c69b07dd 0x233c26a8111062a 0x16fc40b86b10056))) (q (q (w 0x2f455c88db0c16 0x8c0e885d90bae 0x199401888cb11be 0x1a6c21f40bd9166) (w 0x334406084aa8223 0x6140f9838f0c16 0x60c2b888cd11b2 0x81c5d980271092)) (q (w 0x1354469811103f6 0x13f427f8c25119e 0x2f455d868109ee 0x232c46f88170046) (w 0x1f744e989f90062 0x22cc33287e313b2 0x203c0db402791b6 0xbe40e840bd8662)))) (q (q (q (w 0x39417c8b8e8183 0x27e440b80230926 0x1f744e986811576 0x9c088c0c10cca) (w 0xcc411a8b2e804f 0x141402981eb0636 0x1bdc38c874f0f0a 0x15542ac880f01b2)) (q (w 0x48c2e680e50cba 0x1f8c54f874513f2 0x1f6c4dc8c5512ca 0x205c46f807d0227) (w 0x1f744e985cd0d02 0x9c4ac88b30cca 0xc446580230926 0x7443058c84804f))) (q (q (w 0x9c08ac5910b7e 0x2f541398196824f 0x1c241388331112a 0x1f744fc8223087e) (w 0x19943ed89651372 0x19c23b80aa8257 0x236430584290cae 0x81c5d98c49119a)) (q (w 0x1ac4340812b03f6 0x13f427f89f913a6 0x15cc3328abb0fba 0x237c1328127102e) (w 0x16440da80311196 0x2ae08888db004e 0xaac157868d1339 0xe04385840516fa)))))) (q (q (q (q (q (w 0x203c06c82750eda 0x18d432d865d0aae 0x81c1028c491516 0x1f743a589f90b9a) (w 0x31544b287e3153e 0x13f433287db1372 0x114c27e812b12b2 0x1f744e986810246)) (q (w 0x4464ac85cd0cca 0x1f744e981130d01 0x4444ac85cd0cca 0x232c01381b50156) (w 0x124c40b88df0062 0x1162013c5730046 0x163c612847d173a 0x2c438b40318d62))) (q (q (w 0x44633b88b68157 0x94c0df80010331 0x444000c1711342 0x28411e870d0e4a) (w 0x4ec0e885d90bae 0x28044ec89b9004a 0x1f8c3ed89f913a6 0x8c24986650fba)) (q (w 0x44e15080270ae6 0xac41c3851b0775 0x25a46b481870cfa 0x28040b88001037e) (w 0x25944dc87e313b2 0x1c3411185c70fb6 0x8f439282530476 0x1f744e9813b0bae)))) (q (q (q (w 0x444093c5d90cca 0x940e880a1045a 0x28044ec89b912ca 0x1f743f187db13f2) (w 0x8c24986650226 0x27f2088c0270ae6 0xac404f851b1042 0x196c2058d691456)) (q (w 0x5c455b80011342 0x1f8c4ec874b1402 0x88c3ed89651372 0x8f4392870d02fe) (w 0x293c27e89d30d0a 0x13fc33287dd13f2 0x70445b40019576 0x284527849d0002))) (q (q (w 0x124c33287dd13f2 0x9c01181110ae6 0x251c5f289d08223 0x19943ee89f91842) (w 0x12c410a41139192 0x444089412b871e 0x13c40514111804e 0xc2c36a40a38d62)) (q (w 0x99435881150d02 0x44c2cd89008227 0x8c2498025093a 0x274c0508a0113f2) (w 0x44601381110fba 0x26ba089c6771a75 0x5b400941318d62 0x11402e8d7701c2))))) (q (q (q (q (w 0x8c17686071646 0x1760888664808b 0x386332849d0fb9 0x15d44048c151179) (w 0x1a14060867f0d02 0x27e44e98a01004a 0x124c61286650fba 0x30ca088c02303fa)) (q (w 0x44209fc05d056a 0x7f409f86b10bfa 0x446011805d004e 0x4c206fc50701bd) (w 0x45433287dd13a6 0x28415a89008263 0x44409886650fba 0x4aa02ec02700ba))) (q (q (w 0x5c420a41118cba 0x10c5808ab30c72 0x8ec3928777161e 0x293c27e823d0446) (w 0x27e422985cd12b2 0xb9c09d87e3153e 0x4ae33287dd13a6 0x17401380230926)) (q (w 0x165c022413187ae 0xc34555810c808b 0x1b840178214821b 0x196c32e840b080a) (w 0x5c455b83911342 0x27643a588c30856 0x1dac3ed89b90fc6 0x4ec4fc8a4f02fe)))) (q (q (q (w 0xbe33287dd13a6 0x1974205804f04cd 0x2adc4d08bb90cb6 0x1f8c4ec874b02e2) (w 0x27e452787db1372 0x13e3b586650fba 0x22c0868d691169 0x22f431a811f0a1e)) (q (w 0xbc26a804f029a 0x1274111817f0e42 0x25640958a4f09fa 0x27e422984930b9a) (w 0x25944dc87e3153e 0x274c173813b0fb6 0x2aea017c6650fba 0xba027c5d309fa))) (q (q (w 0x4c401380230b4e 0x23b2017c05d0c5e 0x239a086c8ff0022 0x40a098c8f90022) (w 0x35a40868131034a 0x1c840a686350116 0x293c24e84d50446 0x8c24985cd0256)) (q (w 0x26e43f18a9f13f2 0x4ec05087db12ca 0x19943ee89d305ce 0x6d402e804f004e) (w 0x108c215402f805e 0x34ec2b28a4f0aea 0x18bc0118493107a 0x1f744e982e713f2)))))))) (q (q (q (q (q (q (q (w 0x17401382f90cca 0x203c3554103805e 0x4342fc85f7029a 0x19742108ab30c72) (w 0x34ec0728575093a 0x26e44b28a4f05ce 0x27e44e980a1153e 0x19943ee87e30fb6)) (q (w 0x18bc41e81b512b2 0x17401380230926 0xbc17c8103005e 0x2d9c0888ab6805f) (w 0x1154221860881cb 0x40e11e87c3039a 0x9a408184f30c69 0x394464801111e6))) (q (q (w 0x256427b85cd0ae6 0x27e42498843093a 0x1f6c4b287e3153e 0x28448289d305ce) (w 0xcf2072c6650fba 0xaac35087530272 0x4412888f30e3e 0x232432e822b029e)) (q (w 0x1e6455986390ae2 0x39421084231012 0xb9c34089050632 0x274c0508a9f12ca) (w 0x1f743f187db13f2 0xbc2e689590cca 0x15cc011802700ba 0x19bc33988fe804f)))) (q (q (q (w 0x4740ac402f893a 0x284017405d9202 0x1f744fc8a01004a 0x3b401184930cca) (w 0x36c40f4025804e 0x116410f82190cae 0x163c23e8c250062 0x23d42aa82a6804f)) (q (w 0x122426a88b9121e 0x23e42fa8928805f 0x98c6b34031917a 0x26422c83230bba) (w 0x186206dcd71184a 0x3294072c47d03ee 0x255430841038c32 0x14342ee826301ca))) (q (q (w 0x7a2072c61908b2 0x1a044c3869105ee 0x1eec4dc8ba90faa 0x6340c489f913a6) (w 0x27f422b87dd0fb6 0x22cc3ca866519ee 0x9446f88d711b2 0x1274461410d83a2)) (q (w 0x199455b87dd1026 0x124c08681d115ce 0x2732086c0250046 0x7f41758c2906f6) (w 0x446244848b091a 0x1ac46b88c910131 0x25943c588cb1372 0x19943ed8d071166))))) (q (q (q (q (w 0x237c50e802311a6 0x40a08ec02511ae 0x184436d81038d62 0x232c08e8023061a) (w 0x259450e810d0f16 0x235c33287db1166 0x4341a788df004a 0xad40938000823b)) (q (w 0x230447e81711342 0x631780a10926 0x12243ad826f01ed 0x1f8c4bd82f90aa6) (w 0x28bc3ed87811372 0x2840ce87dd13f2 0x42a9897b00be 0x1f6c4dc89f9145e))) (q (q (w 0x19943ee87e313b2 0x1f740508abc8003 0x11dc04840f78cca 0x1ac4308864f0ca2) (w 0x152c09d81fc8123 0x1a1409685310996 0xa04236412793a6 0x1a0408b830102d6)) (q (w 0x16fc2f08abb1322 0x184408185810122 0x154c02f8783024e 0x124c358800101ee) (w 0x1f6c4dc87e312f6 0x274c34289f9145e 0x9401186650fba 0x28433b8bd08003)))) (q (q (q (w 0x47433287dd0002 0x2fea000c025021a 0x4dc36887210722 0x4ec3ad82230476) (w 0x274c40486850912 0x5c44d689e30aa6 0xc3441a40f793f2 0x160448a809107ba)) (q (w 0x24bc39080e517f2 0xad409d80f70446 0x1f8c4bd89d90d62 0x2844828685145e) (w 0x16fc4d689d31012 0x5c44f1894b155e 0x1f744fc89411192 0x9401180010cca))) (q (q (w 0x552000c11d021a 0x3963588619194a 0x20cc46b80e11275 0x38601280230926) (w 0x13dc3ee89f90de9 0x8c0708abb0cca 0x1944cf40e183a2 0x135402d891480cb)) (q (w 0x196358806480b7 0x401180a111fa 0x19943ee802511ae 0x132c1ac8be081ef) (w 0x2ecc2a9805f0f06 0xc54212410393a6 0x1f8c4bd87dd0206 0x40e33287db1372)))))) (q (q (q (q (q (w 0x176434082070ad5 0x40c03288cc821b 0x14741048692822f 0x17c08b813b0996) (w 0x1f6c4dc87e312f6 0x1f744fc89d3021a 0x28bc17c85530cca 0x8c33287dd13f2)) (q (w 0x3dc0708001004a 0x2840328904822f 0x49e2478128823b 0x1e9c3a18a9114f6) (w 0xa3c0fd872f0e52 0x32d407c80b100ce 0x21b415580cf0322 0x260c185832b120a))) (q (q (w 0x11ac69e806511e6 0x39448a85ad133e 0x47439b805b125e 0x413286b10046) (w 0x3dc2a980e10b56 0xbe408b88df1086 0x1ab45e8400181c2 0x27e4517849d0142)) (q (w 0x16e24986650fba 0x2845e883790b35 0x1f744fc8a2f093a 0x38602d84930cca) (w 0x5ac091845d0ae9 0x354c4f186810f32 0x1a144fc85cd12b2 0x154c33287dd13a6)))) (q (q (q (w 0x394070894a81cb 0x1f744fc8a2f00b6 0x124c0008a1d0cca 0x24ea000c0250046) (w 0x19943ee849d0cde 0x22da02dc4931066 0x27e40508aaf0ce6 0x1a1c27b8c2481c3)) (q (w 0x9ac18886e70fe2 0xb6447040f78aa6 0x3dc45b87ef0416 0x12243378553005e) (w 0xc2017c673068e 0xbe337802f0ce6 0x323408d85810cad 0x179c661824908ee))) (q (q (w 0x14bc26383af1432 0x16c07087af005e 0xbe33781d10d4a 0x9245cc84771095) (w 0xc61768d3d0472 0x8c01280ed005e 0x394480402f8002 0x19cc4fc80a1145e)) (q (w 0x16c01786650fba 0x8c249800101da 0x130438a4001804a 0x7340c9855c804b) (w 0x16e2ec82d0805f 0xe441c381370dcd 0x15ac2b4823b02d6 0x2f72070cadf14f6))))) (q (q (q (q (w 0x68c30f834103e2 0x3de667863c81cb 0x1fa207cc32b18a5 0x45e339820f0622) (w 0x2e4c1c382df09b9 0xe3c08b411b84d6 0xac208bc5b30ad2 0x17c16a835917c2)) (q (w 0x154c05087af0ffa 0x290427f805b048a 0x4762d485d70bb2 0x5ac3738743024d) (w 0x9ac4cb87f10fd6 0x16cc520820f0ce2 0x154c08e86770253 0x17642d585b30b52))) (q (q (w 0x47600082f90bae 0x16c28e82310561 0x13fc349869113ca 0x265c023870f0ffa) (w 0x19ac12281710142 0xbe408e80790257 0x16cc52085cd0c36 0x1e64093411d8002)) (q (w 0x2b7c37387430236 0x17c16a817302d6 0x1ff420987f10fd6 0x28418888890f5e) (w 0x19aa08dc55304d6 0x104c2d4817100f2 0x16ac52083110236 0x42d982f9048a)))) (q (q (q (w 0x1f4431e4079823a 0x3545e781a50fd6 0x186c0f685b3041e 0x7b403c86790cee) (w 0xbec2d440798002 0x198c24e87fd0f5e 0x46e24985b31482 0x5c43e880f70cd5)) (q (w 0xc4444484130fd6 0x83a08ec0010b66 0x408e812780ca 0xc2c051412d8046) (w 0x4b433581710826 0x46c08f811d041e 0x8c00085b30316 0x5c418c84128147))) (q (q (w 0x1c7c2e2814d0446 0x2744b082670c2e 0x144c220813d0452 0x2a3c5fe86351566) (w 0x28c30d86790a8a 0x2bc24e87c70ffa 0x124c03c818b0cc6 0x7b42d98a410046)) (q (w 0x180c1ac40798002 0x9ac15284ff15da 0x16cc520820f0252 0x19dc24485170aa6) (w 0x18342ec85d705f2 0x27600085a90b56 0xaec38d81010609 0x122c2468617072e))))))) (q (q (q (q (q (q (w 0x1b9c3a181110ad2 0xee416a816b15be 0x1ff420987f10fd6 0x28418888890f5e) (w 0x2bc2a98a4104d6 0x16a404e81270147 0x8c2d985ab0d62 0x317a080c0010c1a)) (q (w 0xb5409b84ed076e 0x2a4411d8ae117ae 0xc644dc89950f02 0x2abc3f784130f42) (w 0x2904080866b02e2 0xad424480af0aa6 0x16a404e80a3041e 0x8c2d985ab0d62))) (q (q (w 0x2d02080c0010c1a 0x19fc2f987f10832 0x145c244810109fa 0x274051820f056a) (w 0x16cc01185a90aa6 0x1ac42d580010c1a 0x290408a812a813b 0x18f402382888147)) (q (w 0x16cc188800305b6 0x145c05182450007 0x18342d9809d05f2 0x1c6404140478002) (w 0x2b84373837b0702 0x147c0b582f90912 0x1fac3fe84130e86 0x2f3c05083110fe2)))) (q (q (q (w 0x1834520820f04d6 0x186c2e680af0b56 0x16cc0f68079008e 0x147c1de40478002) (w 0x11a04ec9b90f02 0x12430b40478cee 0x198c2d480a91656 0x19ac25f80f68093)) (q (w 0x1fc43f581710dce 0x9ac18888890826 0x19401140a38b66 0x124051869480cb) (w 0x1ebc0c586eb03fa 0x2904331849d0ffa 0x8c24980010b66 0xe41d840498d62))) (q (q (w 0xc64136826f0e02 0x30842098a870f42 0x83c032866b02e2 0x8cc37885ff0006) (w 0x145c2448ae11836 0x62c05786eb0092 0x2904331849d0ffa 0x8c24980010b66)) (q (w 0x5340da80b68007 0x148460282670e3e 0x2ffc547851f0c6a 0x1ff4001861b0a8a) (w 0x198c057849d0f8e 0x1e430680470316 0x16cc52080230926 0x2fb2001c00103da))))) (q (q (q (q (w 0xe619f846b05b2 0x67c0118adf022d 0x19bc2d9818b0dd6 0x1652023c0010006) (w 0x16cc02387f11112 0x4001866f0316 0x35c42788adc8007 0x196434740478d62)) (q (w 0xb6411c8b988093 0x43c29640658c96 0xf4203cc52f1142 0x15c2998b990492) (w 0x11f46128d711452 0xb041d940a38d4e 0x2f9a057c0030036 0x15c69c40b7862a))) (q (q (w 0xc8c23b8cd30aa2 0xc00d8d3d133e 0x1d4407bc6b104ca 0x1ac406d41018006) (w 0x13dc592817a81b7 0x13544678c2501b6 0x237c05788d30036 0x43e08080230006)) (q (w 0x144c28b81fd0a95 0x234c46f8023021e 0x40635880af0202 0xcac28986f10d2d) (w 0x1ac404c8d7101b6 0x24406385e08133 0x1604054866901fe 0x1ff404c8617104a)))) (q (q (q (w 0xe410780a10f5e 0xc00d82c10046 0x40430681ed0b66 0xe607b86b1015e) (w 0xe400180650035 0x154402b8c2c8073 0x19c23b8263169a 0x19a4063881f0026)) (q (w 0x9c235882501fe 0x1ac41608023183a 0xc00d8039199e 0xe63a88000804f) (w 0x2ca02bc52116a1 0x1960da83d305f2 0x1e9c2b58bcd0ad9 0x240b582930e5e))) (q (q (w 0x15c13a8b0f00ca 0x1ebc3fe83b905aa 0x2f44670826b0142 0x154c011849311b6) (w 0xad4013894b127a 0x24442fd80b1058a 0x6c0ca892b09aa 0x2601388db0002)) (q (w 0x1fc4444813b00b5 0x2bb4373860306f6 0x145c2a9826b054a 0x274c08940658912) (w 0x1ff45964067804e 0x9f403340918a2e 0x19468f80910eb6 0x20ec4a580090912)))))) (q (q (q (q (q (w 0x654495893d0aa6 0x26013800111b6 0x122441e867300b9 0x24ac00483470cde) (w 0x9c46d8001032a 0x2601388db0072 0xf4a01cc1a90035 0x12e42be857702ae)) (q (w 0x1a3c19980570a3e 0x1de405087af0ffa 0x9c01c85f11706 0xb24004801b0542) (w 0x285201cc3470002 0x122c246816b05e2 0x1b9c20889e3096e 0x22243f887f315be))) (q (q (w 0x6a449785530b9a 0x39c42180a10f5e 0x6c1508039120a 0xd1c00082c90012) (w 0x1761bc80088073 0x84a01cc2b50071 0x9c0508c3b0aa6 0x19e113877880cb)) (q (w 0x154c2e68a9102b1 0x1224113890501ce 0xe4013806500ce 0x400d805d02c6) (w 0xa1c54340658012 0x25c3f8868104fa 0x24bc24485530b9a 0x19402e89fb0ce6)))) (q (q (q (w 0x24000801b0072 0xe40768a1c8073 0x1a3404e4039804e 0xe4c0538b45000e) (w 0x17ac02883050c62 0x53431c86350086 0x2c4149817302d6 0x1dd438e8767019e)) (q (w 0xac459185fb0e3e 0x1bec133807704ea 0x15c56f872d0e86 0x1fac26a851f180e) (w 0x2f3c3e387fd0fe2 0x23f45f1826b0142 0x1d442d689270592 0x173400088d70036))) (q (q (w 0x13b2003c0090072 0x2cb45418c050a42 0x1f1c3fe86350a3e 0x20cc49d8d3f093a) (w 0xbd42e68493124e 0x1462d682a105f2 0x9c048849d0d59 0x16b449388d71066)) (q (w 0x8c00380510926 0x235c3a88009004e 0x1e01c80010036 0x1c4a086a900d5) (w 0x6c01c88d70ea2 0x1e01380010582 0x6c003811f0439 0x24aa004c0010582))))) (q (q (q (q (w 0x17ac59d40398406 0x2f82028c92914de 0x1564041405d866a 0x2b7c18880e10726) (w 0x1e1c2b840658e32 0x7ec0b984590526 0xc140b5823e80cf 0x1c640338065020a)) (q (w 0x16ac17c805d01b2 0x2b7c396874300a2 0x1ff43f887eb180e 0xc442e68bcf0f8e) (w 0x4c403189090142 0xe401182a11056 0x14601380070022 0x1ff454884b5151d))) (q (q (w 0x28413587eb0aaa 0x20f447a858d121e 0xb6a031c4d5004e 0x23d42e6831101f2) (w 0xbe428b84d50022 0x4401c805100c6 0x9c003803b0ea2 0xe6000801b0012)) (q (w 0x234c6838045000d 0x14242398548808b 0x18e0fe821100a3 0x6ec5708ac90c71) (w 0x10ec0218b0106b2 0x15410887770ec6 0xf9c27f84fd0446 0x9c4fc89d31766)))) (q (q (q (w 0x18c1eb85cd0926 0x10e00382c10036 0xf9c34084fd0c99 0xd5c2734065804e) (w 0x13f45e280871726 0x14c07740678446 0x19c27f8bc680a7 0x2b7c380805300cf)) (q (w 0x1cd403287f10fd6 0x147c02b8ae101b2 0x93402187c70ffa 0x12241eb85cd0926) (w 0xb0400d80630a2e 0x101c66b4043800e 0x6ac6518ceb074a 0x2844618814301ba))) (q (q (w 0x6c1608043119a 0x9c46d8817000e 0x1140118d070232 0x4004803911a6) (w 0x24bc01d83aa8073 0x24000803911be 0x12c0004009800e 0x6003800901da)) (q (w 0x1e2e9846915a5 0x173454a824b160d 0x198c2f486a90696 0xc4430d85a90cde) (w 0x9c33c8673041e 0x42d980030036 0x301c02b82668013 0x1cfc05080d30ffa))))))))) (q (q (q (q (q (q (q (q (w 0x3ac166820f0c2e 0xa842d981b50022 0x7b400480030036 0x186c2e680af0c1a) (w 0xf2a008c001004e 0x6ac67583a3080e 0x50c6188a111946 0x400880d501ba)) (q (w 0xc00d80090582 0x2405c8023004e 0x601380030036 0x57457d400384f6) (w 0x74412040098002 0x7f4254838f05f2 0x1994008c7dd13f2 0x8e3718bd08037))) (q (q (w 0x11bc2a440278002 0x74c56e80130a1a 0xe6000830d166e 0x6c08187d111d5) (w 0x28bc3ed8039004e 0x6e33287dd13f2 0x1bd201cc6e30001 0xee4ac85cd09ee)) (q (w 0x250401d80391295 0x19943ee89f90036 0x23aa004c0090037 0x9c08188c10d36) (w 0x27e451784b30022 0x2400d86650fba 0x9d412182ba8023 0x11341bf80a5015a)))) (q (q (q (w 0xabc553875b065e 0x63c5da8975005e 0x20d401d82710aa6 0x250447989051192) (w 0x259451780090022 0x1f6c4fc89d912f6 0x6c33287dd0fc6 0x5fc24c844e8013)) (q (w 0x2ea418a8575072a 0x4343ed8abb0d02 0x1f744fc855313a6 0x135c5ad40118cca) (w 0x9e06080108037 0xb45e8402f8206 0x60201dc001059e 0x10e000830d034e))) (q (q (w 0x28bc3c1802f0075 0xbe33287dd13f2 0x16fc0e886110ca9 0x2aec27c80108077) (w 0x19943ee89f90b92 0x8bc01d40118aa6 0x434e86b1059e 0x1734016894a808b)) (q (w 0xbc49189050022 0x19943ee89f9145e 0xbe00082cf0012 0x12e00082cf0059) (w 0x24f40468043057d 0x250441986650096 0xbe004802f11fa 0x1c42021c80f085d))))) (q (q (q (q (w 0x152a031c001006a 0x141c35882e5007e 0x2403140658002 0x9c4014406b805e) (w 0x192014c8e51652 0x1f744fc8a2f0206 0xcc455440838cca 0x40c014808302fa)) (q (w 0x28bc16a805f00d6 0x27e44bd89b912ca 0x19943ee87e30fb6 0x24259855306f2) (w 0x27940214029805e 0xd415f404397aa 0x24014805f8002 0x120c0324029805e))) (q (q (w 0x17343ee894b0eb6 0x154c00882710cca 0x248c421890511e6 0xbc00480291282) (w 0x259402188388013 0x4619882711372 0x2f4447c803915e9 0x1e0c01340298012)) (q (w 0x1f744fc8a2f0206 0x1a02013c0290cca 0x252c2e689e307be 0x1f744fc89d30072) (w 0x277c00080270cca 0xbe0048027125e 0x1f745b682f91275 0x10e00082cf0cca)))) (q (q (q (w 0x24f449d80db1219 0x1f740468b6d09aa 0x249c41982cf0cca 0x249c31180430002) (w 0x24014802f1282 0x40fe88808053 0x28bc0818022805f 0xbc33287dd13f2)) (q (w 0xd437d40238002 0x401480090046 0x8c013805e8047 0x3044c840238052) (w 0x64422d87031906 0x25940868489004a 0x1f6c4fc89d30eb6 0x154c13886650fba))) (q (q (w 0x210c497890511e6 0xa400480231282 0xcec00040098006 0x1f7419880048047) (w 0x348c3ed89651372 0x17425982e50066 0x433287db1372 0x29542d686da800b)) (q (w 0x23447740258002 0x354400040279036 0xc086843e8053 0x17e18a86868087) (w 0x2403c80a30979 0xa34440406b8072 0x2db447f40838002 0x74404140918002)))))) (q (q (q (q (q (w 0x2041c0090cde 0x13fc02140818102 0x30ec2a989590d02 0x27e451789d311fa) (w 0xd1c02786650fba 0x2092027c06b0012 0x32417280ff095e 0x220400040978002)) (q (w 0x84061806e8133 0x286004809d8002 0x296337862d0215 0x834472827114f9) (w 0x1f744e980a507d2 0x23c68d804f0cca 0x20c00483470d16 0x1852004c0a100d6))) (q (q (w 0x80403883c3007a 0x163c167812f16ca 0x254004403d8002 0x2010c0010042) (w 0x6b4684404f895e 0x2bec185832500f6 0xf1c12a80c31a32 0x1ae00082e50422)) (q (w 0x13e4491808d11ed 0xbe45fa85cd1576 0x845a986650abe 0x13dc02840718012) (w 0xb9410881d11576 0x14600080350012 0x248c03dc08d123d 0x1f7427c8091104e)))) (q (q (q (w 0x74402886651576 0xd4172806b00e2 0x8600080210012 0x9c0468353165d) (w 0x1461068922804f 0x1ae491807b11ed 0x2f2010c09d0041 0x1ee477807184e2)) (q (w 0x23dc09983990109 0x1a04091890111ea 0x20e61d80030cfe 0x248c47b807111c9) (w 0x164a038c0090ae6 0x25940388063000a 0x16ac33287db1372 0x19bc01180210096))) (q (q (w 0x12f2038c2f90c5e 0x1c603880210072 0x15cc4a5807b1201 0x1b3404c407b8012) (w 0x240d285ab00f6 0x19943ed89651372 0x9a046c66f00e2 0x1ec02887db12ca)) (q (w 0x25944dc82f90b56 0x19bc013c6650fb6 0x6d40d2808d0106 0x19943ee89d313f2) (w 0x146004802100e2 0xae403f861d1965 0xb3c09785871392 0x9c67640838002))))) (q (q (q (q (w 0x1f744e982f90046 0x1442d380830cca 0x19bc00480710042 0x16f40af8afa804f) (w 0x2cdc0e9861d0812 0x14600089891446 0x26e42d588a500f5 0x1c433287db12ca)) (q (w 0x19bc000800900a2 0x1460138021097a 0xb3c09780c90fad 0x8402885a70012) (w 0x293a028c00100e2 0x17340e140838b9a 0x274c2d5805100f6 0x1f6c4b289b90fba))) (q (q (w 0x19bc00080710cca 0x9e0138021097a 0x10a028c82700d5 0x48c47f85550f32) (w 0x74452785650d02 0x9c1f585648087 0x1b12035c9e90002 0x1f744e986810616)) (q (w 0xb8c01381d10cca 0x141c1b040718002 0x248a03dc4f701be 0x1ec27c8a9d000a) (w 0x24035800b104a 0x1f744e989f90086 0x9c01080710cca 0x35640628d4c800b)))) (q (q (q (w 0x4c0a2801901ea 0x974131867b06de 0x435882e5026a 0x8400284bc8013) (w 0x940a5400580d6 0x12f40a384b30022 0x274c3ed89f90086 0x1ac01086650fba)) (q (w 0x142005c005004e 0x1994035800b09f2 0x9c0e880051576 0x2e27f805e800b) (w 0x434138816908d9 0x209c45d88e51892 0x27e44e981b3123a 0x1f7427f84f909fa))) (q (q (w 0x7443328abb0e22 0x840028347004e 0x8403c84bc8023 0x342010c06b000a) (w 0xc2c27c82970366 0x40e88d091576 0x41a382e30087 0x44167804280a3)) (q (w 0x1ac0108051068e 0x160008027000a 0x33aa008c4f50979 0xc8c3a08615177e) (w 0x169436240218002 0x6bc26c40278002 0x5241ad8cab08f6 0x469e86c5004e))))))) (q (q (q (q (q (q (w 0xb04021c025004f 0x3c26c4051800a 0xdcc1858cab0656 0x38c296825d06ea) (w 0x268c01a882501fa 0x141608051004a 0x12f2007c0010d62 0x3c06180518dc6)) (q (w 0xd4028405f8002 0x1ae284816080a3 0x10c465582630269 0x3074035854d06ce) (w 0x1c6000869d0d62 0x356203dc0050582 0x1ac21880091612 0x26000825d04c6))) (q (q (w 0x4007807b00a1 0x30b4022872a80f7 0x18414c40458176 0x3222046c0010dc6) (w 0x2b042f385bd12da 0x23e000830b06ba 0xd24308878d0b79 0x234216808f06de)) (q (w 0x1ac416085bf0f3a 0x4371806109ee 0x1b9c0478ae68123 0xcac043836f0df2) (w 0xfe44dc87010d26 0x17cc68887f10fd6 0x77402280910cfe 0x271c28980050582)))) (q (q (q (w 0x309403084f70d62 0x17c50780010dc6 0x403d800f0dc6 0x400786e3097a) (w 0x116000800f00a2 0x17e30885e10ca9 0xb0401680950979 0x11601c8045000a)) (q (w 0x400282c10019 0x1ee0e98000801b 0x59c40f81491ab1 0x1b14655847b167a) (w 0x1ac413285911a7a 0x11402840878002 0x12f2007c001001e 0x40618025095e))) (q (q (w 0x1465ad8914808b 0x3c0fc80c309ae 0x88a047c001009e 0x2ecc33f80b709fa) (w 0x1af45ac82b28123 0x2443f88adf154a 0x17404580770e1a 0x9c42e6851305f2)) (q (w 0x2394349869113ca 0x15cc0da88271652 0x7940228063180e 0x266047800f009e) (w 0x1c6408487430081 0x22c2ac83810fd6 0xbe402e80371882 0x1734138833112c6))))) (q (q (q (q (w 0x26426b882311c6 0x18c60380c30b56 0x23c02781e5008a 0x238a04cc001001e) (w 0x77c38284d716c6 0x11403180c30132 0x23c027800f03ca 0x59404240998002)) (q (w 0x19fc340831509fa 0x2fbc04189070b9a 0xa7a042cc4f0006 0xc2c0bc819b01e2) (w 0xf3c69d8013115a 0xb5c17c8b81079a 0x2a7c04285070302 0x1ff44008adf13a6))) (q (q (w 0x18c0f280990ffe 0x1140da80050582 0x3c061808f009e 0x30c02785230002) (w 0x13c06184bd0002 0x134c0fc40458002 0x1ae400d89a280c7 0x7e40318779004a)) (q (w 0x34022800f000a 0xbe42b2401b8002 0x18e035854909ee 0x174158805b0121) (w 0x2c02042c0b7180e 0x28fc58786390376 0x173433f84fd0476 0x2b7c54f80831176)))) (q (q (q (w 0x209c04287ff1002 0x2fbc03180b7189e 0x2fd421d8089008a 0x11cc1eb8d11001e) (w 0x844012800d097a 0x18e00d80050582 0x314460881bb1511 0x21645d85cd123a)) (q (w 0x134c599815b17f9 0x13dc17c80851a26 0x10ec044806b0a92 0x21625e847317ea) (w 0x14c28b806715c1 0x301c04189170b9a 0x32ac065405383ba 0x2a34231840d0812))) (q (q (w 0x19e00082110c3a 0x2ff42f580d7006d 0x1840338d1316e6 0x8dc42085130a92) (w 0xb2c02984d30b9a 0x99c158873f0eba 0x301c04281dd00ba 0x1efc4dc87010106)) (q (w 0x1fcc3f58adf153e 0x11cc1e380630fe2 0x12f45fa8d1107ae 0xa84022800f001a) (w 0xb04108843b004a 0x283c001801b000a 0xdaa029c00d004a 0x117c63a895f052a)))))) (q (q (q (q (q (w 0x38c08f80010026 0x189401480ff017e 0x209400282c10036 0x11402980350b4e) (w 0xd425e8001001e 0x3e000800d00a6 0x238a009cc571175 0x3a00dc8b9058e)) (q (w 0x4400740318062 0x40618031009e 0x4c26b801a8023 0x14006806f013a) (w 0x160008011001e 0x14172831d0d89 0x1abc01a400d8002 0x4002800d0ce6))) (q (q (w 0x13c4071852c801f 0xc7425e86b10052 0x209400080051aaa 0x12006c00d001e) (w 0x3941f8400f856a 0x3425e84d700a2 0x146aa80e90186 0xa8c01b40118002)) (q (w 0x7444ac88650aaa 0x24544718c6d121e 0x12f426b801113f6 0x3a400784f91a36) (w 0x3406180051aaa 0x1aa416140118002 0x1418e8011068a 0x4c03e40118002)))) (q (q (q (w 0xc41388bb1246 0x135c00d89588027 0x3c68d801309f2 0x146aa86af006a) (w 0x19cc000800d0022 0xb940004005800a 0x3e1748000801b 0x2008c2d30001)) (q (w 0xa6c0004013863a 0xc614b80008037 0x201ac3270001 0x355400040459956) (w 0xe001849a80a3 0x2029c0fb0001 0x504000405d88e2 0x19e09a800080c7))) (q (q (w 0x2037c8990001 0x1abc000407d8532 0x601f80008107 0xfe28e83390d25) (w 0x1c2042c0051481 0x3c01380718022 0x41da82568113 0x2b1c3d782c10af6)) (q (w 0x19430684810eb6 0xcc4044866b031e 0x83c038863d00d2 0x1ac42d4855303da) (w 0xad400280390b72 0x185c02d89768003 0x414083801f0562 0x1b042f386030c0a))))) (q (q (q (q (w 0x1e3c27c820f00b2 0x120c2a980690dce 0x10a00fc005010a 0x14c30b400f801e) (w 0x183428b84d1003e 0x16e42d481ed001e 0x3e00280010072 0x33c01988250051)) (q (w 0x2b1c39b82c118e6 0x1a4198818f0eb6 0x154c0f680250c7a 0x16e4241820f0b52) (w 0x3c33580010072 0x174079401f800a 0x74010801b0062 0xa740fa815f12da))) (q (q (w 0x1ac40088c1d011a 0x6c2ed807c8037 0x954308401b8022 0x2c25d401b8036) (w 0x1e843f58bb510ae 0x1bc41cf827904ee 0x7b4331818b00e6 0x16e424184f90aa6)) (q (w 0x7600280850b52 0x1ac42a880610035 0x1b4360401b88fa 0x18143c78bb50b92) (w 0x16434f87a10c06 0x7400d80690a86 0x183428b84d10c2e 0x120c007866b003e)))) (q (q (q (w 0x83c01c85b909f2 0x42d4855303da 0x267a007c005010a 0x11a00dc0130d62) (w 0x2d0c31e401d8026 0x1e84006802d132a 0x19dc331818b0342 0x19ac0f6801d0c2e)) (q (w 0x16e42d4800f0036 0x2d0a00ec0050072 0xdbc31e832b0136 0x19ac009800d0106) (w 0x19dc33186f1000a 0x6c00e860d0a2e 0x16a400086b1001e 0xdd2000c00503da))) (q (q (w 0x1cdc12e89d30b3e 0x33c0718c730a5a 0x3e358800d0052 0x1a401180370b71) (w 0x62c1a386731716 0x433786630ab6 0x133a00dc0050b52 0x400d80230146)) (q (w 0x6e04a8001800a 0x35c461281af00d5 0x49200ec00d08fa 0x6401d805f0dd6) (w 0x1a423d83671ab2 0x19c0098035008a 0x21c00e88250012 0x1c40118001001a)))))))) (w 0x14032860d0d62 0x16e4025874c8013 0x40c5803d0c2e 0xcc0050046)))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1974502),(1,2804103279580172009500),(2,121),(3,508967237207040073),(4,1974362),(5,1711427238136078365),(6,185),(7,4888593069805109035455907644235814),(8,1515703),(9,1548475),(10,36270652577777240387076114),(11,119989835609852520901795844),(12,16174735469),(13,16174882999),(17,213),(19,9372031459221579415721),(20,1228936),(21,9445818464107210006729),(23,1744986),(27,486442641933377586),(30,1085496718316347575),(31,1720444882751250463),(32,427444169171670179918881985759796162478106),(36,4685968450061173743701),(38,140203907670217),(39,1745065),(40,1745083),(42,1842014031989407748),(43,1720444882482847775),(44,460568705424967415047150878802),(48,121510263365723),(49,132504842911928),(52,102266796179507),(55,17114259622),(58,60150000970799032473778193407108415506),(59,222656339492894),(60,17114734807),(61,14295859369),(63,968380584794800279),(64,140202162593975),(66,5),(69,1765480880501809182),(73,8523296582595943268437),(75,1745096),(85,12282036245),(102,4694826836850772840212590222060745470091943940),(117,127007083389097),(138,132506654679149),(144,1148544912062865577),(187,1058472920455127223),(191,1747438439814627332),(197,15704457325),(208,1603340848153141321),(212,14429904986),(215,1085489020191309999),(229,3858152796584435672251392558029353611125997572),(237,33249445018061265269309482),(246,17046683768),(247,1058459173606678686),(255,118209849319572),(263,12483231802),(269,9371950397177200033966),(283,4685981953163273084932),(294,4685981960857706684457),(307,213860246470686),(314,217708537167902),(346,1531994),(350,140202162446505),(377,8781690628808310538391),(380,1925210),(419,2089050),(422,131957099790445),(453,8781713157804114108586),(454,1040449724980166851),(482,508960640070230084),(552,132506655056073),(560,7748821341412359110730761220898820),(623,139653681725531),(634,140203840430280),(655,1720444884227907663),(662,132505580978334),(673,15237848374478392541266),(674,1080992561953177711),(690,25503285340),(724,15436021862),(732,14228062292),(736,572019282264277054),(744,13134590733973237112873),(774,14362280022),(779,13422755912),(781,16107110512),(792,1342130966160039973),(798,12214796342),(809,38387379683865596896174135),(817,15704457322),(819,4685981951513737207812),(821,11275272232),(828,139654084739192),(842,8053801018),(857,126038338654803130382508082),(861,116561655300165),(866,132503769120937),(879,13208949749344904347686),(883,231453774987314),(885,15704457315),(896,3383643),(908,3219755),(929,3383611),(934,117655797932105),(958,3449173),(989,3416427),(991,3481963),(997,1058472920455176358),(1021,115758816687716191296962619),(1042,13423149193),(1052,1720444882952609847),(1056,227054654545955),(1072,13355951675504417628234),(1074,572017633064091710),(1082,1085496718316200105),(1201,1720444884026351671),(1221,1630365194897940522),(1237,486442641329258546),(1243,9445818464107142906061),(1244,3383679),(1248,130307833176236),(1253,34156102471260893316792361),(1257,3416445),(1266,210015244378174),(1273,14295867593),(1276,3416421),(1288,102816686727318),(1333,105015709786248),(1337,195720251088973),(1346,1630365194897940554),(1347,486442641329111076),(1353,1612349146650828835),(1359,3481969),(1363,13208364209366475661353),(1370,127008023060575),(1385,508967238280904784),(1391,3449189),(1397,1085497268139516062),(1403,38387564232380472663433271),(1449,127008023060663),(1457,14093884491596361588791),(1466,1603340846676647972),(1494,34156102471260893585268777),(1497,25501851693),(1531,1878059875398467634),(1534,1720444884228071486),(1535,14093884491596361850967),(1537,1603343596932210761),(1544,1657386792662163504),(1554,16175038665),(1558,132503769120944),(1560,102816686727334),(1568,208914457780309),(1571,62128984391748),(1572,23891632164),(1578,1720444884227645487),(1693,208923317321788),(1694,16174792873),(1703,1085497268072218799),(1720,16175055049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475983 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x209435d80ab0949 0x120c0008875007a 0x8c2dc800909f2 0x6842dc401d800a) (w 0x198c56f80190046 0x76002877d003a 0x1fc400e801b0c2d 0x16e400484f90cfe)) (q (w 0x6600280190046 0x353c0f7847b0715 0x14b43e5858b05e6 0xa400780e3030a) (w 0x18f400480230b72 0x209433781ed0032 0x19dc10786b10056 0x408a860b0b7e))) (q (q (w 0x16e43a680050316 0x16fc358802b0c2e 0x8c000818b0c16 0xd04013400f800a) (w 0x7fc412852d1a7a 0x4228800d01fe 0x2094535852c8037 0x30b41b786c504ba)) (q (w 0x1df43f886870616 0x1aec00d80b1094a 0x34358845100f2 0x2427c84830002) (w 0x3c00c80230b72 0x86c031400f800a 0x643058677136e 0x1346b8858f0d62)))) (q (q (q (w 0x185c23e8c25035e 0x3c30685b909a2 0x140118001001a 0xdbc00980588037) (w 0x2bac01581490bce 0x7b400d86eb1382 0x35c402680610a26 0x3430b8c250b1e)) (q (w 0x24241800109a2 0x183400c80230b72 0x600286b1001e 0x2600080050c35) (w 0x3600080050cf1 0x19cc034400f8cde 0x664f9807a8027 0x78c1cd800b0005))) (q (q (w 0x2a1c4d58a930fd6 0x120c3d7854303b6 0x1a400c85b90d66 0xaf431e8673041e) (w 0x156c1a6800d068e 0x16a400786630bd2 0x240008005036a 0x66000800d09ea)) (q (w 0x1d200dc0810019 0x2c5d681690922 0x274c3dd820f1892 0x2a9c3d7867313f2) (w 0x341a3801b0c7a 0x198c2f4855b069a 0x6433585a9001e 0x13d40008009000a))))) (q (q (q (q (w 0x1d200cc001001a 0x2fdc005827904ee 0x1b7c3d789d30f76 0x19cc037820f030a) (w 0x198c2f4855b069a 0x183424485a9001e 0x1400683470032 0xa00dc0090002)) (q (w 0x78c005886107fa 0x2a1c3f587bd03ce 0x1a42a186e703b6 0x17a42ad834d041e) (w 0x12242d4800f0cc6 0x341a380190c1a 0x400280090036 0xe00681b50ce6))) (q (q (w 0x1431e80131395 0xc335400b8012 0x1834244801b0016 0x198c00683470032) (w 0xe00285a9001e 0x242dc86bb0789 0x1734004400b800a 0x16e40758092801b)) (q (w 0x102007c0050006 0x279404580cd0e32 0x258c41c8841007e 0x1a4198865318aa) (w 0x26e43a1800f0c7a 0x13e462087f10fd6 0x83c02785b90906 0xbe40f6800d0b56)))) (q (q (q (w 0x19dc0028009010a 0x5dc001400f8cde 0x18f455a88388027 0x1fac4dc820f0026) (w 0x16e42e682f91882 0x1400181ed0046 0x199c30640138012 0x16e40f682f90026)) (q (w 0x1400480850046 0x18c434683068027 0x2d40bf871d000e 0x99c03b8015013e) (w 0x14742e88b75094a 0x2b7c3be87430a36 0x155c2ac8237049a 0x2c3f887eb0cba))) (q (q (w 0xbe424184f91882 0x16e400986170d76 0x19ac2d5820f0046 0x240f685cd001e) (w 0x19bc33b8005010a 0x1c0028662800f 0x1efc17e85b6801f 0x11843f887f30dce)) (q (w 0x1fec28f805717fa 0x7b42a2860d0902 0x24042800f001a 0x6a40008007000a) (w 0x83c375802f0b72 0x1c26f8007000a 0x1fa00ac2b50027 0x2ffc1fc860d071a)))))) (q (q (q (q (w 0xe3c3df89b9150a 0x310462387f30fd6 0x5402885b909f2 0x446188a110356) (w 0x1bac00981ed0a8a 0x2400780050006 0x460008007001a 0x1dcc201843d15ed)) (q (w 0x34ec5d9831500aa 0x17044e983830836 0xcc43fe87fb10ca 0x18f40f6854516c6) (w 0x3c00086eb0022 0x2140068009000a 0x4e0028695000e 0x1bac5428017006d))) (q (q (w 0x9d462087f30f7e 0x13e443283370a3a 0x16e4024851b0c7a 0x4c00885450046) (w 0x34007808503da 0x400380050012 0x1a2008c3470003 0x19cc002800316a6)) (q (w 0x1bac01b8c030c2e 0x13e42b287f115be 0x3400480230b72 0x3c0038001000a) (w 0x5bc33540138022 0x1a413c81210396 0x440028153041e 0xe0008003010a)))) (q (q (q (w 0xdc009860d0ce6 0x185c3f587010bde 0x2b7c6248a731806 0x13e462385650fe2) (w 0x4401185b90dd6 0x340038001000a 0xda00ac00f0012 0x107c009860d0006)) (q (w 0x1c043758c4715a6 0x30444c582250fd6 0x1fc456f8c49153e 0x13e42b287f30f7e) (w 0x4400a80230b72 0x24002800f001a 0x60008673000e 0x437580970015))) (q (w 0x380050022 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h50 h52 h58 h59 h61 h62 h64 h76 h96 h112 h114 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u80 := (R u112 (R u96 (R u76 Z784 76) 96) 112)
  have u32 := (R u96 Z1587 96)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475983 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3884,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u6 Z1067 6),Z1869,Z2821⟩,⟨⟨(R u71 Z309 71),Z3982,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1274,(R u57 Z2067 57),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z583,Z4086,Z583,Z583⟩,(R Z1450 u61 61),(R u62 Z2346 62),Z3486⟩,⟨(R Z896 u114 114),(R u1 Z1656 1),Z2627,Z3716⟩⟩,⟨⟨⟨Z35,Z3912,Z35,Z35⟩,Z1105,(R u6 Z1920 6),Z2847⟩,⟨⟨(R u1 Z377 1),Z4004,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1322,(R u44 Z2130 44),(R u112 Z3296 112)⟩,⟨⟨(R u6 Z651 6),Z4120,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1510 96),Z2401,Z3546⟩,⟨Z929,Z1721,(R Z2694 u114 114),Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3934,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1152 71),(R u7 Z1967 7),Z2891⟩,⟨⟨(R u76 Z451 76),Z4042,(R u76 Z451 76),(R u76 Z451 76)⟩,Z1375,Z2185,Z3328⟩,⟨⟨(R u71 Z723 71),Z4157,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1562 96),(R u112 Z2464 112),Z3585⟩,⟨(R Z974 u52 52),Z1774,(R u50 Z2754 50),Z3823⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3958,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1202,(R u71 Z2004 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u76 Z506 76),Z4063,(R u76 Z506 76),(R u76 Z506 76)⟩,(R u76 Z1411 76),Z2280,Z3384⟩,⟨(R u65 Z830 65),(R u96 Z1618 96),(R u57 Z2506 57),Z3635⟩,⟨Z1004,(R u44 Z1810 44),(R (R Z2801 u114 114) u126 126),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3897,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1076 6),Z1881,Z2832⟩,⟨⟨(R u71 Z313 71),Z3986,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1281,(R u57 Z2076 57),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z599,Z4103,Z599,Z599⟩,(R Z1475 u89 89),(R u112 Z2357 112),Z3500⟩,⟨Z902,(R u65 Z1673 65),(R Z2645 u123 123),Z3732⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3918,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1118 7),(R u70 Z1935 70),Z2855⟩,⟨⟨Z391,Z4008,Z391,Z391⟩,Z1328,(R (R (R Z2164 u105 105) u108 108) u122 122),(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u70 Z677 70),Z4127,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1532 u126 126),(R u112 Z2411 112),Z3563⟩,⟨Z937,(R Z1743 u114 114),(R Z2699 u114 114),Z3782⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3940,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1158,(R u7 Z1974 7),Z2899⟩,⟨⟨(R u76 Z463 76),Z4047,(R u76 Z463 76),(R u76 Z463 76)⟩,Z1390,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3337⟩,⟨⟨(R u71 Z732 71),Z4162,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1566 96),(R u112 (R (R Z2483 u80 80) u108 108) 112),Z3595⟩,⟨Z979,Z1780,(R u50 Z2759 50),Z3828⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3962,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1220 57),Z2023,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z513,Z4068,Z513,Z513⟩,(R u76 Z1415 76),(R Z2299 u61 61),Z3390⟩,⟨(R u50 Z849 50),(R u96 Z1628 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3656⟩,⟨(R Z1025 u5 5),Z1831,Z2807,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3902,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1091 70),(R Z1901 u69 69),Z2836⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3992,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1293 u58 58),(R u57 Z2083 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z618,Z4109,Z618,Z618⟩,(R u62 Z1488 62),(R Z2380 u126 126),Z3510⟩,⟨Z913,(R u50 Z1696 50),Z2680,Z3739⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3922,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1129 7),(R u70 Z1946 70),Z2863⟩,⟨⟨Z421,Z4014,Z421,Z421⟩,(R Z1347 u59 59),(R (R Z2168 u105 105) u122 122),(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u7 Z695 7),Z4134,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1547,(R u112 Z2415 112),Z3569⟩,⟨Z947,Z1749,Z2707,Z3787⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3947,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1184 u32 32),(R u71 Z1988 71),Z2907⟩,⟨⟨Z486,Z4052,Z486,Z486⟩,Z1403,(R u44 Z2225 44),Z3352⟩,⟨(R u1 Z798 1),Z1571,(R u112 (R (R Z2487 u80 80) u108 108) 112),Z3602⟩,⟨Z990,Z1794,(R u50 Z2766 50),Z3835⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3970,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u57 Z1229 57),Z2040,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R u76 Z555 76),Z4074,(R u76 Z555 76),(R u76 Z555 76)⟩,(R u96 (R u76 Z1420 76) 96),(R u125 Z2305 125),Z3417⟩,⟨(R u50 Z860 50),(R u96 (R Z1637 u80 80) 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3668⟩,⟨Z1045,(R Z1847 u108 108),Z2811,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3908,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1099 70),(R u6 Z1912 6),Z2840⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3996,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1318 u89 89) u122 122),Z2122,(R u125 Z3240 125)⟩,⟨⟨(R u6 Z638 6),Z4114,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u62 Z1500 62),Z2395,Z3519⟩,⟨Z924,(R u50 Z1707 50),Z2690,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3930,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1144 71),(R u70 Z1951 70),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z440,Z4036,Z440,Z440⟩,(R (R Z1371 u89 89) u123 123),(R u44 Z2175 44),Z3320⟩,⟨⟨(R u7 Z703 7),Z4139,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1553,Z2425,Z3575⟩,⟨Z953,Z1763,(R Z2724 u61 61),Z3801⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3951,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u96 Z1194 96),(R u71 Z1997 71),Z2911⟩,⟨⟨(R Z499 u12 12),Z4058,(R Z499 u12 12),(R Z499 u12 12)⟩,(R u96 (R u76 Z1407 76) 96),(R (R u44 (R Z2245 u12 12) 44) u48 48),Z3376⟩,⟨(R u1 Z811 1),Z1579,(R u57 (R u50 Z2497 50) 57),Z3613⟩,⟨Z999,Z1800,(R u62 (R u50 Z2771 50) 62),Z3854⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3974,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1235 57),(R u112 Z2048 112),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R (R (R u76 Z576 76) u80 80) u108 108),Z4080,(R (R (R u76 Z576 76) u80 80) u108 108),(R (R (R u76 Z576 76) u80 80) u108 108)⟩,Z1431,(R u62 Z2335 62),Z3445⟩,⟨Z873,(R u1 Z1644 1),(R (R Z2616 u52 52) u59 59),Z3696⟩,⟨(R Z1054 u69 69),Z1852,Z2815,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3885,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u6 Z1069 6),(R Z1874 u5 5),Z2823⟩,⟨⟨(R u71 Z310 71),Z3983,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1275,(R u57 Z2070 57),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z587,Z4087,Z587,Z587⟩,(R Z1451 u61 61),(R u62 Z2348 62),Z3488⟩,⟨(R Z897 u114 114),(R u1 Z1658 1),(R (R Z2641 u113 113) u123 123),Z3719⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3915,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1110,(R u6 Z1923 6),Z2849⟩,⟨⟨(R u1 Z379 1),Z4005,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1323,(R u44 Z2132 44),(R u96 Z3297 96)⟩,⟨⟨(R u6 Z653 6),Z4122,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1513,(R Z2404 u48 48),Z3547⟩,⟨Z931,Z1724,(R Z2695 u114 114),Z3776⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3937,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u71 Z1153 71),(R u7 Z1968 7),Z2895⟩,⟨⟨Z457,Z4043,Z457,Z457⟩,Z1377,(R Z2196 u59 59),Z3331⟩,⟨⟨(R u71 Z726 71),Z4158,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1563 96),(R u112 Z2469 112),Z3589⟩,⟨(R Z975 u52 52),Z1775,(R u62 Z2755 62),Z3824⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3959,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u96 Z1204 96),Z2005,Z3052⟩,⟨⟨(R u76 Z507 76),Z4065,(R u76 Z507 76),(R u76 Z507 76)⟩,(R u96 Z1412 96),Z2283,Z3385⟩,⟨(R (R Z840 u89 89) u113 113),(R u96 Z1620 96),(R u50 Z2547 50),Z3641⟩,⟨Z1013,Z1812,(R (R Z2804 u114 114) u126 126),Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3899,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1077 6),Z1884,Z2833⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3987,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1283,(R u57 Z2078 57),Z3211⟩,⟨⟨(R Z601 u5 5),Z4104,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1481,(R u112 Z2359 112),Z3501⟩,⟨Z903,(R u65 Z1679 65),(R (R Z2646 u113 113) u123 123),Z3733⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3919,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1120 7),(R u70 Z1938 70),Z2856⟩,⟨⟨(R u65 Z396 65),Z4009,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1344 u59 59),(R (R Z2165 u105 105) u108 108),(R u112 Z3307 112)⟩,⟨⟨(R u70 Z679 70),Z4128,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1534,(R u112 Z2412 112),Z3564⟩,⟨Z939,(R Z1744 u114 114),Z2700,Z3783⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3942,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1163,(R u7 Z1976 7),Z2902⟩,⟨⟨Z466,Z4048,Z466,Z466⟩,(R (R Z1396 u12 12) u32 32),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3339⟩,⟨⟨(R Z735 u80 80),Z4164,(R Z735 u80 80),(R Z735 u80 80)⟩,(R u96 Z1567 96),(R u112 (R (R Z2484 u80 80) u108 108) 112),Z3596⟩,⟨Z981,Z1784,(R u50 Z2760 50),Z3829⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3967,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1223 57),(R Z2033 u48 48),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z516,Z4071,Z516,Z516⟩,(R u76 Z1417 76),(R Z2300 u61 61),Z3407⟩,⟨(R u50 Z854 50),(R u96 (R Z1634 u80 80) 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3661⟩,⟨(R Z1027 u5 5),Z1837,Z2808,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3905,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1093 70),(R Z1902 u69 69),Z2837⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3993,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1294 u58 58),Z2117,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z627 u69 69),Z4110,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u62 Z1490 62),Z2382,Z3512⟩,⟨Z916,(R u50 Z1699 50),Z2681,Z3742⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3927,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1130 7),(R u70 Z1947 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z427,Z4032,Z427,Z427⟩,(R Z1348 u59 59),Z2170,Z3317⟩,⟨⟨(R u7 Z697 7),Z4135,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1549,(R u112 Z2416 112),Z3570⟩,⟨Z950,Z1752,Z2713,Z3789⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3948,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1187 u32 32),(R u71 Z1991 71),Z2908⟩,⟨⟨Z490,Z4053,Z490,Z490⟩,(R u76 Z1404 76),(R u44 Z2226 44),Z3372⟩,⟨(R u1 Z800 1),Z1572,(R u57 (R u50 Z2490 50) 57),Z3606⟩,⟨Z992,Z1795,(R u62 Z2767 62),Z3837⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3971,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1231 57),(R u112 Z2042 112),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R u76 Z556 76),Z4076,(R u76 Z556 76),(R u76 Z556 76)⟩,(R u76 Z1421 76),(R u125 Z2318 125),Z3425⟩,⟨(R u50 Z863 50),(R u96 (R Z1638 u80 80) 96),Z2594,Z3670⟩,⟨Z1048,(R Z1849 u108 108),Z2812,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3909,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1100 70),(R u6 Z1914 6),Z2841⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3997,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1319 u89 89) u122 122),Z2124,Z3247⟩,⟨⟨(R u6 Z641 6),Z4117,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1502 u32 32),Z2396,Z3521⟩,⟨Z925,(R u50 Z1710 50),Z2691,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3931,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1146 71),Z1958,Z2887⟩,⟨⟨(R Z443 u12 12),Z4037,(R Z443 u12 12),(R Z443 u12 12)⟩,(R (R Z1372 u89 89) u123 123),(R u44 Z2177 44),Z3321⟩,⟨⟨(R u7 Z704 7),Z4153,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1555 u32 32),Z2427,Z3577⟩,⟨Z962,Z1768,(R Z2726 u61 61),Z3803⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3955,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1196,(R u71 Z2000 71),(R u57 Z2926 57)⟩,⟨⟨(R u76 Z501 76),Z4059,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u96 Z1408 96),(R (R u44 (R Z2246 u12 12) 44) u48 48),Z3378⟩,⟨Z814,Z1586,(R u57 Z2499 57),Z3620⟩,⟨Z1001,(R u44 Z1801 44),Z2782,Z3858⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3977,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1269,(R u112 Z2051 112),(R (R u125 Z3155 125) u126 126)⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z4081,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,Z1433,Z2336,Z3446⟩,⟨Z876,(R u1 Z1647 1),(R (R Z2618 u52 52) u59 59),Z3708⟩,⟨Z1057,Z1854,Z2817,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3886,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1071 6),(R Z1875 u5 5),Z2824⟩,⟨⟨(R u71 Z311 71),Z3984,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1277,(R u57 Z2072 57),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z590,Z4089,Z590,Z590⟩,(R Z1453 u61 61),(R Z2351 u48 48),Z3489⟩,⟨Z898,(R u1 Z1659 1),(R (R Z2642 u113 113) u123 123),Z3722⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3916,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1113 7),(R u6 Z1924 6),Z2853⟩,⟨⟨(R u1 Z383 1),Z4006,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1324,(R Z2142 u58 58),(R u112 Z3298 112)⟩,⟨⟨(R u70 Z664 70),Z4123,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1518 96),(R u112 Z2409 112),Z3550⟩,⟨Z933,Z1730,(R Z2696 u114 114),Z3778⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3938,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u71 Z1155 71),(R u7 Z1971 7),Z2896⟩,⟨⟨(R u76 Z459 76),Z4044,(R u76 Z459 76),(R u76 Z459 76)⟩,Z1379,Z2214,Z3333⟩,⟨⟨(R u71 Z729 71),Z4159,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1564 96),(R u112 Z2475 112),Z3591⟩,⟨(R Z976 u52 52),Z1777,Z2756,Z3826⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3960,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u96 Z1207 96),Z2011,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u76 Z510 76),Z4066,(R u76 Z510 76),(R u76 Z510 76)⟩,(R u96 (R u76 Z1413 76) 96),Z2289,Z3386⟩,⟨Z845,(R u96 Z1622 96),(R u50 Z2548 50),Z3644⟩,⟨Z1019,(R Z1822 u52 52),(R (R Z2805 u114 114) u126 126),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3900,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1086 70),Z1890,Z2834⟩,⟨⟨Z315,Z3988,Z315,Z315⟩,(R Z1291 u58 58),(R u57 Z2080 57),Z3231⟩,⟨⟨(R Z602 u5 5),Z4107,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1486,(R u112 Z2366 112),Z3505⟩,⟨Z905,(R (R Z1687 u105 105) u113 113),Z2678,Z3735⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3920,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1124 7),(R u70 Z1940 70),Z2858⟩,⟨⟨(R u65 Z399 65),Z4010,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1345 u59 59),(R (R (R Z2166 u105 105) u108 108) u122 122),(R u96 Z3308 96)⟩,⟨⟨Z686,Z4129,Z686,Z686⟩,Z1545,(R u112 Z2413 112),Z3566⟩,⟨Z942,(R Z1745 u114 114),Z2703,Z3784⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3945,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1170,(R u7 Z1977 7),Z2904⟩,⟨⟨Z472,Z4049,Z472,Z472⟩,(R (R Z1400 u12 12) u32 32),(R (R Z2221 u108 108) u123 123),Z3341⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z4166,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,(R u96 Z1569 96),(R u112 (R Z2485 u80 80) 112),Z3598⟩,⟨Z984,Z1786,(R u62 (R u50 Z2764 50) 62),Z3830⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3968,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1225 57),Z2038,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z519,Z4072,Z519,Z519⟩,(R u96 (R u76 Z1418 76) 96),(R Z2301 u61 61),Z3408⟩,⟨Z856,(R u96 Z1635 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3663⟩,⟨Z1037,Z1841,Z2809,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3906,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1095 70),(R Z1903 u69 69),Z2838⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3994,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1312,(R u44 Z2119 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z628 u69 69),Z4112,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u62 Z1491 62),Z2393,Z3515⟩,⟨Z919,(R u50 Z1701 50),Z2682,Z3743⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3928,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1139 71),(R u70 Z1949 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z428,Z4033,Z428,Z428⟩,Z1365,(R u44 Z2171 44),Z3318⟩,⟨⟨(R u7 Z700 7),Z4136,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1550,(R u112 Z2418 112),Z3572⟩,⟨Z951,Z1754,(R Z2721 u61 61),Z3791⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3949,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1189 u32 32),(R u71 Z1993 71),Z2909⟩,⟨⟨(R Z495 u12 12),Z4054,(R Z495 u12 12),(R Z495 u12 12)⟩,Z1405,(R u44 Z2231 44),Z3373⟩,⟨(R u1 Z804 1),Z1573,(R u57 (R u50 Z2493 50) 57),Z3610⟩,⟨Z993,Z1798,(R u62 Z2768 62),Z3839⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3972,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1232 57),Z2043,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R (R u76 Z574 76) u80 80),Z4078,(R (R u76 Z574 76) u80 80),(R (R u76 Z574 76) u80 80)⟩,Z1428,(R Z2324 u105 105),Z3427⟩,⟨Z866,(R u96 (R Z1639 u80 80) 96),Z2613,Z3689⟩,⟨(R Z1051 u69 69),(R Z1850 u108 108),Z2813,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3910,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1102 70),(R u6 Z1915 6),Z2844⟩,⟨⟨(R u1 Z370 1),Z3998,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1320 u89 89) u122 122),Z2126,Z3257⟩,⟨⟨(R u6 Z642 6),Z4118,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1508 96),Z2398,Z3524⟩,⟨Z926,Z1715,Z2692,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3932,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1148 71),(R u7 Z1962 7),Z2888⟩,⟨⟨(R Z447 u12 12),Z4038,(R Z447 u12 12),(R Z447 u12 12)⟩,(R Z1373 u123 123),Z2181,Z3325⟩,⟨⟨(R u7 Z706 7),Z4154,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1558 u32 32),Z2434,Z3579⟩,⟨Z963,Z1769,(R Z2749 u113 113),Z3805⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3956,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u96 Z1198 96),(R u71 Z2002 71),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z503 76),Z4060,(R u76 Z503 76),(R u76 Z503 76)⟩,(R u76 Z1409 76),(R (R u44 (R Z2249 u12 12) 44) u48 48),Z3380⟩,⟨(R u65 Z821 65),(R u96 Z1615 96),(R u57 Z2502 57),Z3632⟩,⟨Z1002,Z1803,Z2783,Z3859⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3978,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1270,(R u112 Z2054 112),(R u62 Z3178 62)⟩,⟨⟨(R (R (R u76 Z578 76) u80 80) u108 108),Z4084,(R (R (R u76 Z578 76) u80 80) u108 108),(R (R (R u76 Z578 76) u80 80) u108 108)⟩,Z1439,(R u62 Z2337 62),Z3462⟩,⟨Z882,(R u1 Z1653 1),(R (R Z2619 u52 52) u59 59),Z3710⟩,⟨(R u6 Z1063 6),Z1860,Z2818,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3896,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1074 6),Z1879,Z2829⟩,⟨⟨(R u71 Z312 71),Z3985,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1280,(R u57 Z2074 57),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨Z596,Z4102,Z596,Z596⟩,(R Z1454 u61 61),(R u112 Z2356 112),Z3491⟩,⟨Z900,(R u65 Z1670 65),(R (R Z2644 u113 113) u123 123),Z3727⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3917,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1116 7),(R u6 Z1925 6),Z2854⟩,⟨⟨(R u1 Z386 1),Z4007,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1327,Z2161,(R u96 Z3299 96)⟩,⟨⟨(R u70 Z676 70),Z4126,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1519 96),(R u112 Z2410 112),Z3551⟩,⟨Z935,(R Z1742 u114 114),(R Z2697 u114 114),Z3780⟩⟩,⟨⟨⟨Z190,Z3939,Z190,Z190⟩,(R u71 Z1156 71),(R u7 Z1973 7),Z2897⟩,⟨⟨(R u76 Z460 76),Z4045,(R u76 Z460 76),(R u76 Z460 76)⟩,Z1384,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3335⟩,⟨⟨(R u71 Z730 71),Z4161,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1565 96),(R u112 (R Z2482 u108 108) 112),Z3593⟩,⟨(R Z977 u52 52),Z1778,(R u62 (R u50 Z2758 50) 62),Z3827⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3961,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1212,Z2017,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z512,Z4067,Z512,Z512⟩,(R u96 Z1414 96),(R Z2297 u61 61),Z3388⟩,⟨Z847,(R u96 Z1626 96),(R u50 Z2560 50),Z3645⟩,⟨Z1022,Z1828,Z2806,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3901,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1089 70),(R Z1900 u69 69),Z2835⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3991,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1292 u58 58),(R u57 Z2081 57),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z609,Z4108,Z609,Z609⟩,Z1487,(R u112 Z2368 112),Z3509⟩,⟨Z907,Z1693,Z2679,Z3737⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3921,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1127 7),(R u70 Z1944 70),Z2859⟩,⟨⟨(R u65 Z405 65),Z4013,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1346 u59 59),(R (R (R Z2167 u105 105) u108 108) u122 122),(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u7 Z694 7),Z4131,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1546,(R u112 Z2414 112),Z3568⟩,⟨Z945,Z1746,Z2704,Z3786⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3946,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1176,(R u7 Z1978 7),Z2906⟩,⟨⟨Z474,Z4051,Z474,Z474⟩,(R u96 Z1402 96),(R (R Z2222 u105 105) u123 123),Z3351⟩,⟨(R u1 Z795 1),(R u96 Z1570 96),(R u112 (R (R Z2486 u80 80) u108 108) 112),Z3599⟩,⟨Z986,Z1789,(R u50 Z2765 50),Z3833⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3969,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u57 Z1226 57),(R u112 Z2039 112),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z526,Z4073,Z526,Z526⟩,(R u96 Z1419 96),(R Z2302 u61 61),Z3415⟩,⟨(R u50 Z858 50),(R u96 (R Z1636 u80 80) 96),(R (R u50 Z2566 50) u58 58),Z3665⟩,⟨Z1043,(R Z1846 u108 108),Z2810,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3907,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1097 70),Z1905,Z2839⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3995,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1317 u89 89) u122 122),(R u44 Z2121 44),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z633,Z4113,Z633,Z633⟩,(R u62 Z1499 62),Z2394,Z3517⟩,⟨Z921,(R u50 Z1705 50),Z2683,Z3746⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3929,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1142 71),(R u70 Z1950 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z431,Z4034,Z431,Z431⟩,(R (R Z1370 u89 89) u123 123),(R u44 Z2172 44),Z3319⟩,⟨⟨(R u7 Z701 7),Z4137,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1552,Z2419,Z3574⟩,⟨Z952,Z1760,(R Z2722 u61 61),Z3792⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3950,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u96 Z1191 96),(R u71 Z1994 71),Z2910⟩,⟨⟨(R Z496 u12 12),Z4057,(R Z496 u12 12),(R Z496 u12 12)⟩,(R u96 Z1406 96),(R u44 Z2237 44),Z3375⟩,⟨(R u1 Z808 1),Z1578,(R u57 (R u50 Z2496 50) 57),Z3611⟩,⟨Z998,Z1799,(R u62 (R u50 Z2770 50) 62),Z3841⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3973,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1234 57),(R u112 Z2045 112),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R (R (R u76 Z575 76) u80 80) u108 108),Z4079,(R (R (R u76 Z575 76) u80 80) u108 108),(R (R (R u76 Z575 76) u80 80) u108 108)⟩,Z1430,Z2329,Z3443⟩,⟨Z872,Z1640,(R (R Z2615 u52 52) u59 59),Z3690⟩,⟨(R Z1053 u69 69),(R Z1851 u108 108),Z2814,Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3911,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1103 70),(R u6 Z1918 6),Z2845⟩,⟨⟨(R u1 Z373 1),Z4003,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1321 u122 122),(R u44 Z2128 44),(R Z3262 u123 123)⟩,⟨⟨(R u6 Z650 6),Z4119,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1509 96),Z2399,Z3545⟩,⟨Z928,Z1720,Z2693,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3933,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1150 71),(R u7 Z1965 7),Z2890⟩,⟨⟨(R u76 Z450 76),Z4039,(R u76 Z450 76),(R u76 Z450 76)⟩,(R (R Z1374 u89 89) u123 123),Z2183,Z3327⟩,⟨⟨Z709,Z4155,Z709,Z709⟩,(R u96 Z1561 96),(R u112 Z2463 112),Z3581⟩,⟨(R Z973 u52 52),Z1773,Z2753,Z3806⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3957,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u96 Z1200 96),(R u71 Z2003 71),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z504 76),Z4062,(R u76 Z504 76),(R u76 Z504 76)⟩,Z1410,Z2276,Z3382⟩,⟨(R u65 Z824 65),(R u96 Z1617 96),(R u57 Z2505 57),Z3633⟩,⟨Z1003,(R u44 Z1804 44),(R (R Z2800 u114 114) u126 126),Z3860⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3981,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1271,Z2060,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R (R (R u76 Z579 76) u80 80) u108 108),Z4085,(R (R (R u76 Z579 76) u80 80) u108 108),(R (R (R u76 Z579 76) u80 80) u108 108)⟩,Z1440,(R u62 Z2339 62),Z3470⟩,⟨(R Z894 u114 114),(R u1 Z1655 1),Z2626,Z3713⟩,⟨(R u6 Z1065 6),Z1866,Z2820,Z3883⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
