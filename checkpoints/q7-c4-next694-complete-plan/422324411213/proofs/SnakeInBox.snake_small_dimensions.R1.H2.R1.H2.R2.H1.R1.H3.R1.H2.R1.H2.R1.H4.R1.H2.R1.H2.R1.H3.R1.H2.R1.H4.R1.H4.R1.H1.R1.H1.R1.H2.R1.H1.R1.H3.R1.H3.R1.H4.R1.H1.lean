import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 136350717116456) (lf 548883) (lf 548883)) (lf 7449485359) (lf 1744981) (lf 3260675)) (node (node (lf 139273) (lf 16913219674) (lf 139273) (lf 139273)) (lf 31339772813337) (lf 123709890928845) (lf 3375425)) (node (lf 4093878293) (lf 4228309039) (lf 1071984270166769830) (lf 3252619)) (node (lf 56628540137507) (lf 58829979623499) (lf 1080995317645164718) (lf 15435874311))) (node (node (node (lf 303109) (lf 116560447045686) (lf 303109) (lf 303109)) (lf 8781505959783715651750) (lf 122060220711062) (lf 3211535)) (node (lf 10403111059) (lf 8120639513) (lf 6376087631) (lf 3211601)) (node (lf 6375858207) (lf 5033746499) (lf 1117024664621220008) (lf 3506559)) (node (lf 1384489) (lf 14832771277) (lf 9445818464107210014896) (lf 12215001142))) (node (node (node (lf 756683911430455428) (lf 131953878499386) (lf 756683911430455428) (lf 756683911430455428)) (lf 3557187603) (lf 8120868889) (lf 3457315)) (node (lf 17044108140563) (lf 855787295844155546) (lf 141302345490653) (lf 3490145)) (node (lf 6509830169) (lf 954875284410613892) (lf 7315742765) (lf 14362386518)) (node (lf 8560118005452542083208) (lf 14966989007) (lf 140754200363192) (lf 15704662122))) (node (node (node (lf 918828892453732484) (lf 128657088397396) (lf 918828892453732484) (lf 918828892453732484)) (lf 103366241058964) (lf 14967070923) (lf 3375413)) (node (lf 50029859676187) (lf 851282596235411612) (lf 7315677221) (lf 3457387)) (node (lf 29140078370853) (lf 8486430125394151096454) (lf 62129856897071) (lf 11274616839)) (node (lf 3020251173) (lf 123709085556937) (lf 25636356158) (lf 15435874328)))) (node (node (node (node (lf 1335429) (lf 109963242962996) (lf 1335429) (lf 1335429)) (lf 4228243495) (lf 14765695124) (lf 3449251)) (node (node (lf 1187977) (lf 136354475212896) (lf 1187977) (lf 1187977)) (lf 8120639543) (lf 139103322218653) (lf 3522881)) (node (lf 10537361557) (lf 105015844192430) (lf 132506789404841) (lf 3449251)) (node (lf 100616656707747) (lf 12175328513094859710530) (lf 1657386792662171696) (lf 16107233392))) (node (node (node (lf 1351813) (lf 126456051843126) (lf 1351813) (lf 1351813)) (lf 7583703085) (lf 5839167513) (lf 3326223)) (node (lf 46732801122323) (lf 136901614297257) (lf 123710025195727) (lf 3424597)) (node (lf 12819112095) (lf 13624729795) (lf 59930564976683) (lf 1089553)) (node (lf 10920724715757726105608) (lf 8707854109071898132676) (lf 9445818463007429755056) (lf 13422960712))) (node (node (node (lf 630801) (lf 117661166649416) (lf 630801) (lf 630801)) (lf 92484965266054652776169490) (lf 8120770585) (lf 3375401)) (node (lf 47832447000599) (lf 4094124061) (lf 1153045214564941984) (lf 3424613)) (node (lf 2885984291) (lf 56630687883331) (lf 139104396091627) (lf 15436128358)) (node (lf 58827831894059) (lf 14966972615) (lf 1925339) (lf 16644186232))) (node (node (node (lf 9961593105864873607174) (lf 119861129461846) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11437233557518980268054) (lf 53332555817037) (lf 3506485)) (node (lf 50031738707987) (lf 1135011022027194524) (lf 195720318058532) (lf 3375473)) (node (lf 88253503491431971867082756) (lf 40136939708425) (lf 61030076833839) (lf 12214919222)) (node (lf 15906218155) (lf 8855378520966094717072) (lf 141304224751857) (lf 2064408)))) (node (node (node (node (lf 1597575) (lf 123157382692916) (lf 1597575) (lf 1597575)) (lf 11879702695) (lf 1761367) (lf 3227913)) (node (node (lf 1543675923) (lf 136354877866086) (lf 1543675923) (lf 1543675923)) (lf 3825639465) (lf 9298154428528259072156) (lf 3162439)) (node (lf 12684861589) (lf 1441185969646010416) (lf 136905372803273) (lf 3187075)) (node (lf 127005875314855) (lf 5436448843) (lf 141303419363561) (lf 2064519))) (node (node (node (lf 319495) (lf 16912924726) (lf 319495) (lf 319495)) (lf 132503030849705) (lf 8120885321) (lf 3277077)) (node (lf 83417800140907063963435012) (lf 1531963) (lf 122610245099727) (lf 3391835)) (node (lf 14966579355) (lf 5704884293) (lf 13355938164705535475754) (lf 12080021509)) (node (lf 128104447402149) (lf 7449747535) (lf 203416228479026) (lf 14362484822))) (node (node (node (lf 9887797121271134814212) (lf 128656283091016) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11363446580124630417428) (lf 52232909905947) (lf 3522857)) (node (lf 118209782210711) (lf 4094074909) (lf 843875) (lf 3408231)) (node (lf 87650737709102135901454371) (lf 127007083520195) (lf 139104396091565) (lf 16643981317)) (node (lf 96218878664867) (lf 1712209) (lf 17249050861) (lf 12080021528))) (node (node (node (lf 1302663) (lf 131955757547606) (lf 1302663) (lf 1302663)) (lf 101717107859607) (lf 12839366271999003951132) (lf 3424567)) (node (lf 120407194820755) (lf 516155) (lf 1612345298024710182) (lf 3482023)) (node (lf 774711505958748292) (lf 128107132035269) (lf 7449927727) (lf 13422878792)) (node (lf 12684992677) (lf 6107603027) (lf 141304157634800) (lf 109962437656616)))) (node (node (node (node (lf 873787397950718084) (lf 136351522422836) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040452267) (lf 14899929286) (lf 3260685)) (node (node (lf 3422773267) (lf 16913350762) (lf 3422773267) (lf 3422773267)) (lf 66524279119913) (lf 6510338135) (lf 3195211)) (node (lf 4228128799) (lf 1441184869865881632) (lf 1117024664621465800) (lf 3383707)) (node (lf 127005875364007) (lf 7315497029) (lf 132507057660081) (lf 11275477032))) (node (node (node (lf 1368199) (lf 119859250413626) (lf 1368199) (lf 1368199)) (lf 1080961228892078224) (lf 8120967253) (lf 3244315)) (node (lf 810733704834072708) (lf 11584834534455804051482) (lf 1004422578034032798) (lf 3277149)) (node (lf 2214846489) (lf 117111747322053) (lf 1941613) (lf 12483338298)) (node (lf 101716705222793) (lf 7449731143) (lf 17181909224) (lf 15033573472))) (node (node (node (lf 1417349) (lf 117661971955796) (lf 1417349) (lf 1417349)) (lf 103915996881045) (lf 12765570287955624935450) (lf 3309867)) (node (lf 2214797335) (lf 139100906021037) (lf 7181492323) (lf 3539303)) (node (lf 1351717) (lf 118211393151171) (lf 62129856929895) (lf 1187847)) (node (lf 129204361715875) (lf 101553901283135817486237712) (lf 141304224522429) (lf 14227767320))) (node (node (node (lf 1695903) (lf 126458467762266) (lf 1695903) (lf 1695903)) (lf 104465886920854) (lf 123709890977949) (lf 3391803)) (node (lf 1946378261) (lf 516127) (lf 128108608413863) (lf 3424627)) (node (lf 56627600613411) (lf 1044945627757707400) (lf 132507192058031) (lf 14362402902)) (node (lf 1433647) (lf 5839151171) (lf 3187075) (lf 123156577386536))))) (node (node (node (node (node (lf 548899) (lf 16912810024) (lf 548899) (lf 548899)) (lf 3154468903) (lf 12544200348022960848916) (lf 3326211)) (node (node (lf 270353) (lf 126458870415456) (lf 270353) (lf 270353)) (lf 66524279136309) (lf 139103322218709) (lf 3408193)) (node (lf 6241361941) (lf 4228309023) (lf 130857387475110) (lf 3375481)) (node (lf 56628540203047) (lf 58829979639883) (lf 1076488969238724782) (lf 15436144742))) (node (node (node (lf 565253) (lf 117659958689846) (lf 565253) (lf 565253)) (lf 1450033) (lf 6510272597) (lf 3244303)) (node (lf 84672462880915) (lf 66524279021593) (lf 6376087583) (lf 3342673)) (node (lf 86441664369572614550798358) (lf 5570617411) (lf 1925227) (lf 3539327)) (node (lf 26940786663461) (lf 14832738501) (lf 8892402629997261095088) (lf 12482723857))) (node (node (node (lf 900799099506311300) (lf 136351925076026) (lf 900799099506311300) (lf 900799099506311300)) (lf 3959873587) (lf 8120967241) (lf 3326245)) (node (lf 47830433718291) (lf 1548349) (lf 141302345490641) (lf 3514795)) (node (lf 88521290514576) (lf 954875284611965060) (lf 7584194637) (lf 15033171973)) (node (lf 8560118009301034123400) (lf 16040730831) (lf 2072811) (lf 16107044881))) (node (node (node (lf 253969) (lf 131955623329876) (lf 253969) (lf 253969)) (lf 1499191) (lf 999920078253801626) (lf 3391797)) (node (lf 50031738724379) (lf 1135011022429913260) (lf 195720318304324) (lf 3342701)) (node (lf 3020234789) (lf 8486466157489704943750) (lf 7584211023) (lf 11275395112)) (node (lf 3288703013) (lf 132506252353741) (lf 210014103650366) (lf 15704342552)))) (node (node (node (node (lf 1597573) (lf 116560312827956) (lf 1597573) (lf 1597573)) (lf 7449468967) (lf 14295793812) (lf 3482023)) (node (node (lf 1319057) (lf 16913268832) (lf 1319057) (lf 1319057)) (lf 31339772715033) (lf 139103053717709) (lf 3547567)) (node (lf 10805813397) (lf 105015844192414) (lf 136904835915977) (lf 3473785)) (node (lf 127004935774371) (lf 120410416455883) (lf 13577312605488510795824) (lf 16643981319))) (node (node (node (lf 1613957) (lf 128655075131446) (lf 1613957) (lf 1613957)) (lf 7583703081) (lf 6510272585) (lf 3490067)) (node (lf 29139004497941) (lf 136901614280873) (lf 123710025195679) (lf 3473749)) (node (lf 14966595743) (lf 1613893) (lf 61030076801067) (lf 1089560)) (node (lf 10920724719606218145800) (lf 5436465227) (lf 811091) (lf 14227767313))) (node (node (node (lf 368669) (lf 119860189937736) (lf 368669) (lf 368669)) (lf 1482805) (lf 1794139) (lf 3408169)) (node (lf 100615985488019) (lf 33539064504365) (lf 9445746397716005126304) (lf 3457381)) (node (lf 2886000675) (lf 56630687948871) (lf 132507057873101) (lf 15704342533)) (node (lf 58827831861283) (lf 16040714439) (lf 1925307) (lf 2064401))) (node (node (node (lf 1302673) (lf 123159664394326) (lf 1302673) (lf 1302673)) (lf 11437260579666835849238) (lf 53332555816989) (lf 3522869)) (node (lf 10404224882845128286226) (lf 1564735) (lf 1892455) (lf 3408241)) (node (lf 99517145063587) (lf 114912455614661) (lf 7449960527) (lf 12482723847)) (node (lf 11879686309) (lf 8855446076609906966672) (lf 141304224751841) (lf 98967321215016)))) (node (node (node (node (lf 1335443) (lf 126455917625396) (lf 1335443) (lf 1335443)) (lf 12819243183) (lf 52232641470535) (lf 3178765)) (node (node (lf 1812111379) (lf 16913317990) (lf 1812111379) (lf 1812111379)) (lf 3825639449) (lf 1826911) (lf 3211591)) (node (lf 14832345237) (lf 1441185969646010400) (lf 136905372803241) (lf 3219847)) (node (lf 100617059360931) (lf 5167996997) (lf 132507192074417) (lf 196625))) (node (node (node (lf 581639) (lf 109963645616186) (lf 581639) (lf 581639)) (lf 132503030833321) (lf 5839069209) (lf 3424537)) (node (lf 83418980732527781374738436) (lf 33539064422427) (lf 122610245099679) (lf 3440987)) (node (lf 12819095703) (lf 97926090784102505085681668) (lf 13355929156955920744490) (lf 12080685108)) (node (lf 128104984289447) (lf 5302214727) (lf 2039929) (lf 14630469649))) (node (node (node (lf 1286289) (lf 131954818023496) (lf 1286289) (lf 1286289)) (lf 11363464596172608667668) (lf 50033349713947) (lf 3162411)) (node (lf 819742003734659206) (lf 103916399665325) (lf 876643) (lf 3424615)) (node (lf 11208532131) (lf 118211393167559) (lf 1135039063399416012) (lf 16644087928)) (node (lf 102815948431523) (lf 62128917192781) (lf 17249050845) (lf 12214255640))) (node (node (node (lf 1433735) (lf 136353804124246) (lf 1433735) (lf 1433735)) (lf 104465954168998) (lf 123709890978005) (lf 3473719)) (node (lf 837756402579759250) (lf 4228309023) (lf 13208364209366475784230) (lf 3539313)) (node (lf 810742502000967812) (lf 114912455598217) (lf 110620845065368920025317422) (lf 14227767303)) (node (lf 15906218149) (lf 5704933443) (lf 141304157634784) (lf 116559507521576)))) (node (node (node (node (lf 1089541) (lf 16912908340) (lf 1089541) (lf 1089541)) (lf 12819226791) (lf 14899929238) (lf 3293453)) (node (node (lf 82814444134824463330082835) (lf 136355548954736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 66524279119897) (lf 6510338079) (lf 3244363)) (node (lf 6375612447) (lf 1597507) (lf 1117024664621465768) (lf 3408255)) (node (lf 6715398561535624495238) (lf 7315628109) (lf 141303419314385) (lf 12080021521))) (node (node (node (lf 1630343) (lf 123157785346106) (lf 1630343) (lf 1630343)) (lf 3691421747) (lf 6510256153) (lf 3277083)) (node (lf 954848892909928580) (lf 11584834534455803985946) (lf 1843297) (lf 3318163)) (node (lf 6509830175) (lf 7822338331541218279556) (lf 7584194667) (lf 13422862408)) (node (lf 128105521225897) (lf 7449862223) (lf 140754200363192) (lf 15435874321))) (node (node (node (lf 1417373) (lf 119860995244116) (lf 1417373) (lf 1417373)) (lf 103366442524836) (lf 12765561280206010400794) (lf 3178801)) (node (lf 2214797333) (lf 139100906021021) (lf 6913024067) (lf 3359083)) (node (lf 29139809902627) (lf 127008023044291) (lf 7584211051) (lf 1187975)) (node (lf 1053944578930204834) (lf 123709085573321) (lf 1153060608667254972) (lf 14362001432))) (node (node (node (lf 1695919) (lf 128657491050586) (lf 1695919) (lf 1695919)) (lf 1515577) (lf 121510733455565) (lf 3440955)) (node (lf 4093878299) (lf 4228341815) (lf 130857454854342) (lf 3473779)) (node (lf 56628003282983) (lf 1044949476249747592) (lf 131407411994831) (lf 14630469639)) (node (lf 3288719403) (lf 5839151123) (lf 3195139) (lf 126455112319016))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 100067638165556) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228243499) (lf 121510330671253) (lf 3350935)) (node (node (lf 401425) (lf 128657893703776) (lf 401425) (lf 401425)) (lf 3825655849) (lf 123709890928797) (lf 3440961)) (node (lf 6241624093) (lf 105015911309487) (lf 136905372803303) (lf 3408249)) (node (lf 88858040197222780681601030) (lf 58829979607107) (lf 1974385) (lf 15704342535))) (node (node (node (lf 1122437) (lf 119858981978166) (lf 1122437) (lf 1122437)) (lf 3288719401) (lf 5839167561) (lf 3260687)) (node (lf 1220629) (lf 101717107974313) (lf 105784551419033653416149022) (lf 3375445)) (node (lf 10805829787) (lf 13356277955) (lf 61030211084363) (lf 1089543)) (node (lf 31338833174565) (lf 15906480325) (lf 9445818464107209818288) (lf 12483436602))) (node (node (node (lf 237585) (lf 16912957498) (lf 237585) (lf 237585)) (lf 3959840803) (lf 6510157849) (lf 3211559)) (node (lf 30238650343447) (lf 4094124085) (lf 1153045214564942032) (lf 3375461)) (node (lf 1335331) (lf 1630279) (lf 7584194605) (lf 15033475168)) (node (lf 8560118009301034107016) (lf 13893198023) (lf 2072795) (lf 16107315312))) (node (node (node (lf 385041) (lf 136353669906516) (lf 385041) (lf 385041)) (lf 11437260579666835947558) (lf 1810525) (lf 3424565)) (node (lf 50029859659795) (lf 1135011022429913244) (lf 195720318304292) (lf 3285391)) (node (lf 3557105701) (lf 1646665) (lf 7584210991) (lf 12080021511)) (node (lf 7315365933) (lf 132506252353737) (lf 210014103650366) (lf 16107044888)))) (node (node (node (node (lf 1204359) (lf 117659824472116) (lf 1204359) (lf 1204359)) (lf 7449600047) (lf 120960574849172) (lf 3547567)) (node (node (lf 1450129) (lf 128658296356966) (lf 1450129) (lf 1450129)) (lf 66524279136297) (lf 139103053717661) (lf 3178821)) (node (lf 12684894365) (lf 105015844126878) (lf 136904835915945) (lf 3506553)) (node (lf 100617059377319) (lf 981897982156300482) (lf 13577312605488510795824) (lf 16644104312))) (node (node (node (lf 73735) (lf 131953610063926) (lf 73735) (lf 73735)) (lf 91882494582086001678942224) (lf 8120967255) (lf 3178773)) (node (lf 46732801155093) (lf 101717040857256) (lf 123710025162959) (lf 3359063)) (node (lf 10671579287) (lf 5704818755) (lf 61030076604459) (lf 11274616837)) (node (lf 10920724719606218129416) (lf 5436465223) (lf 811059) (lf 14228267092))) (node (node (node (lf 630813) (lf 123158724870216) (lf 630813) (lf 630813)) (lf 11363464596172608782372) (lf 51133398212635) (lf 3424553)) (node (lf 118208171532435) (lf 33539064504349) (lf 1153045214564843680) (lf 3539301)) (node (lf 3422871587) (lf 98530627489893313900199942) (lf 132507057873069) (lf 16107044869)) (node (lf 10994520702001000833058) (lf 16040845519) (lf 1794235) (lf 2064529))) (node (node (node (lf 1433745) (lf 126458199326806) (lf 1433745) (lf 1433745)) (lf 11437260579116744491030) (lf 51133398294605) (lf 3359031)) (node (lf 10404368998033204142098) (lf 4228341815) (lf 1612349146651181126) (lf 3441009)) (node (lf 99517413499043) (lf 128106595147973) (lf 7449960495) (lf 12483354682)) (node (lf 12685025453) (lf 8855446076609772716176) (lf 141304224686305) (lf 100066832859176)))) (node (node (node (node (lf 1597587) (lf 128654940913716) (lf 1597587) (lf 1597587)) (lf 16040468655) (lf 12617996332616565440534) (lf 3195149)) (node (node (lf 3422724115) (lf 131957099724906) (lf 3422724115) (lf 3422724115)) (lf 8120639541) (lf 6510338139) (lf 3227975)) (node (lf 14832607389) (lf 1441185969645944864) (lf 132506789159081) (lf 3416479)) (node (lf 127005338427555) (lf 7315497035) (lf 141303419363537) (lf 1187864))) (node (node (node (lf 1122439) (lf 116560715481146) (lf 1122439) (lf 1122439)) (lf 797232803100295312) (lf 8120885273) (lf 3490073)) (node (lf 117110136283283) (lf 34638576115755) (lf 1008928926708908190) (lf 3490139)) (node (lf 14966579351) (lf 117111478853827) (lf 13355938164155175485482) (lf 12214902838)) (node (lf 101716168335497) (lf 6375989323) (lf 25233924152) (lf 14630920282))) (node (node (node (lf 1417361) (lf 136352864600136) (lf 1417361) (lf 1417361)) (lf 103916265447573) (lf 12765570287955625001034) (lf 3195179)) (node (lf 963857191810515078) (lf 103916399665309) (lf 811075) (lf 3457383)) (node (lf 11476983971) (lf 127007486189767) (lf 1135039063399415980) (lf 2064389)) (node (lf 129204227498147) (lf 62128917192777) (lf 17249050813) (lf 12482723864))) (node (node (node (lf 1695879) (lf 16913186902) (lf 1695879) (lf 1695879)) (lf 104465954168982) (lf 123709890977997) (lf 3522871)) (node (lf 981871590655615122) (lf 516151) (lf 131407277777095) (lf 3359091)) (node (lf 810742502202318980) (lf 1044949476249747652) (lf 132507192090855) (lf 14228185172)) (node (lf 15906349229) (lf 5704933395) (lf 141304157569248) (lf 117659019165736)))) (node (node (node (node (lf 73733) (lf 102266795671606) (lf 73733) (lf 73733)) (lf 16040452263) (lf 14430027926) (lf 3326221)) (node (node (lf 10134659219) (lf 16913399920) (lf 10134659219) (lf 10134659219)) (lf 3825541145) (lf 6376087639) (lf 3293515)) (node (lf 6375596059) (lf 4765294659) (lf 1080992019110232232) (lf 3441023)) (node (lf 8486285992611741450374) (lf 13758980293) (lf 141303419314353) (lf 12080783412))) (node (node (node (lf 40134926082057) (lf 126456320278586) (lf 40134926082057) (lf 40134926082057)) (lf 3959857203) (lf 8120868937) (lf 3490079)) (node (lf 7822230220957683957892) (lf 11584825526706189451290) (lf 12986944728738600452128) (lf 3342687)) (node (lf 2214830105) (lf 918844288368394372) (lf 62129722712109) (lf 14227767301)) (node (lf 6789194545579406164104) (lf 14027448523) (lf 17181909176) (lf 15436226662))) (node (node (node (lf 1679517) (lf 123159530176596) (lf 1679517) (lf 1679517)) (lf 103366442524820) (lf 12765570287405265141786) (lf 3309873)) (node (lf 2214797321) (lf 139100905971885) (lf 6913024035) (lf 3391851)) (node (lf 2751766563) (lf 127008023109831) (lf 7584211047) (lf 196615)) (node (lf 1417261) (lf 132505178595529) (lf 25636487262) (lf 14630469656))) (node (node (node (lf 927837191354318982) (lf 131956025983066) (lf 927837191354318982) (lf 927837191354318982)) (lf 3825655861) (lf 139103053766869) (lf 3522875)) (node (lf 2214830101) (lf 4228341807) (lf 130857454854310) (lf 3506547)) (node (lf 56628540153895) (lf 1044949476249731208) (lf 131407411994799) (lf 15033171975)) (node (lf 3288719399) (lf 6107586627) (lf 3219847) (lf 128654135607336))))) (node (node (node (node (node (lf 1204357) (lf 102266661453876) (lf 1204357) (lf 1204357)) (lf 7449468971) (lf 14765695172) (lf 3416479)) (node (node (lf 663569) (lf 131956428636256) (lf 663569) (lf 663569)) (lf 3825655833) (lf 139103322218701) (lf 3473729)) (node (lf 10805813403) (lf 105015911309471) (lf 132506789404873) (lf 3424633)) (node (lf 88859811120685952352403462) (lf 12175256455500821782594) (lf 1657386792662171728) (lf 16107044871))) (node (node (node (lf 1220741) (lf 123157516910646) (lf 1220741) (lf 1220741)) (lf 3288703017) (lf 8120885333) (lf 3293455)) (node (lf 29138736029715) (lf 136901614297269) (lf 123710025195735) (lf 3391829)) (node (lf 10805829783) (lf 13624713411) (lf 61030211084331) (lf 1187845)) (node (lf 10920724719606218145828) (lf 15906611405) (lf 9445818464106941382832) (lf 13422362641))) (node (node (node (lf 368657) (lf 116561655005256) (lf 368657) (lf 368657)) (lf 3959840787) (lf 8120967193) (lf 3227943)) (node (lf 47830836387863) (lf 4094124077) (lf 1013431976714698912) (lf 3391845)) (node (lf 2617548835) (lf 56630687899719) (lf 13429734148749316948012) (lf 15435874309)) (node (lf 58827831877675) (lf 16040714443) (lf 2072763) (lf 16643981329))) (node (node (node (lf 647185) (lf 16913170516) (lf 647185) (lf 647185)) (lf 11437260579666835947542) (lf 53332555817045) (lf 3473717)) (node (lf 50031738740763) (lf 1135011022429847708) (lf 195719646969892) (lf 3309935)) (node (lf 3557138469) (lf 4899528773) (lf 7449960551) (lf 12214255623)) (node (lf 11879686315) (lf 8265082710607389065360) (lf 210014103650366) (lf 16643981336)))) (node (node (node (node (lf 1335431) (lf 119858847760436) (lf 1335431) (lf 1335431)) (lf 11879702699) (lf 120960574849172) (lf 3383707)) (node (node (lf 1712273) (lf 131956831289446) (lf 1712273) (lf 1712273)) (lf 66524279136281) (lf 8265136760400524181660) (lf 3342661)) (node (lf 14832378013) (lf 4094042145) (lf 128108608430249) (lf 3539321)) (node (lf 127005338443943) (lf 1053955576194228418) (lf 1657386792661942320) (lf 2064391))) (node (node (node (lf 188423) (lf 136351656640566) (lf 188423) (lf 188423)) (lf 132503030849709) (lf 6510272537) (lf 3227925)) (node (lf 46732801187861) (lf 136351858475176) (lf 123710025162911) (lf 3490135)) (node (lf 12819095707) (lf 5704851525) (lf 13355938164705535475786) (lf 11275378728)) (node (lf 101716168335525) (lf 6376005711) (lf 679987) (lf 14362001425))) (node (node (node (lf 630829) (lf 126457259802696) (lf 630829) (lf 630829)) (lf 11363464596172608782356) (lf 52232909905995) (lf 3457321)) (node (lf 118209782145171) (lf 4094074925) (lf 1153045214430625952) (lf 3359079)) (node (lf 6644129827) (lf 118210990497987) (lf 139104396091597) (lf 16107217008)) (node (lf 10994736874783114616866) (lf 8781650092566125297862) (lf 138554170359994) (lf 11274616856))) (node (node (node (lf 1695889) (lf 128657222615126) (lf 1695889) (lf 1695889)) (lf 105015777091751) (lf 51133398294557) (lf 3408183)) (node (lf 87421711769747) (lf 4228341791) (lf 1612349146651181094) (lf 3457393)) (node (lf 99517413531813) (lf 110514274869385) (lf 7449927759) (lf 13422362631)) (node (lf 15906250925) (lf 5839167571) (lf 141303956250849) (lf 102265856147496)))) (node (node (node (node (lf 1597603) (lf 131953475846196) (lf 1597603) (lf 1597603)) (lf 12819226795) (lf 122609976533143) (lf 3244301)) (node (node (lf 5570224147) (lf 136355146301546) (lf 5570224147) (lf 5570224147)) (lf 31339638497305) (lf 53332690034719) (lf 3162443)) (node (lf 2214846491) (lf 1441185969377509408) (lf 136904835670185) (lf 3359103)) (node (lf 127005875298467) (lf 7315529805) (lf 132507057856721) (lf 11274616849))) (node (node (node (lf 1237127) (lf 117660227125306) (lf 1237127) (lf 1237127)) (lf 1080961229026328720) (lf 6510256201) (lf 3195163)) (node (lf 117110136348821) (lf 11584834534455804051498) (lf 1008928926440472734) (lf 3539291)) (node (lf 14966841503) (lf 117111747289283) (lf 1071986469458493610) (lf 12482723845)) (node (lf 128105521160359) (lf 6375989319) (lf 141303956185273) (lf 15033171985))) (node (node (node (lf 1679505) (lf 16913072200) (lf 1679505) (lf 1679505)) (lf 101716973625493) (lf 12765570287955625000986) (lf 3244331)) (node (lf 18143619768341) (lf 139100906021045) (lf 811043) (lf 3506535)) (node (lf 93469629776035) (lf 127008023060679) (lf 1957999) (lf 2064517)) (node (lf 102816082649251) (lf 101553310987325458780586000) (lf 16980484317) (lf 13422362648))) (node (node (node (lf 1433759) (lf 123159932829786) (lf 1433759) (lf 1433759)) (lf 101167352037526) (lf 139103322218715) (lf 3359035)) (node (lf 2214830107) (lf 516143) (lf 131407277777063) (lf 3391859)) (node (lf 1368103) (lf 936859236700815496) (lf 132507192058063) (lf 14362001415)) (node (lf 8707709976289488486564) (lf 6107619411) (lf 3162371) (lf 119858042454056)))) (node (node (node (node (lf 172037) (lf 109963377180726) (lf 172037) (lf 172037)) (lf 16040583343) (lf 122060220711062) (lf 3162383)) (node (node (lf 10403094675) (lf 16913465464) (lf 10403094675) (lf 10403094675)) (lf 8120639529) (lf 52232909938719) (lf 3178833)) (node (lf 6375596055) (lf 5033730115) (lf 1117020816129196200) (lf 3473791)) (node (lf 8486322024707295297670) (lf 14027432133) (lf 9445818464107210014928) (lf 12214255633))) (node (node (node (lf 79791760533807327459983364) (lf 128655343566906) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3557187619) (lf 5704851481) (lf 3522847)) (node (lf 1237015) (lf 11584834533905444192282) (lf 123710025212113) (lf 3375457)) (node (lf 6509830173) (lf 954873085387358340) (lf 7315742797) (lf 14228168788)) (node (lf 8560081976655523119240) (lf 14027448519) (lf 16712007864) (lf 15704342545))) (node (node (node (lf 1679533) (lf 126458065109076) (lf 1679533) (lf 1679533)) (lf 101167217803412) (lf 14967087323) (lf 3195187)) (node (lf 84626873552489231146975240) (lf 139100905971869) (lf 7181459523) (lf 3441003)) (node (lf 3557072931) (lf 7896134315035445444742) (lf 62129856897103) (lf 1105944)) (node (lf 3288703019) (lf 132506252353743) (lf 25636487230) (lf 15033171992))) (node (node (node (lf 1187857) (lf 136354072559706) (lf 1187857) (lf 1187857)) (lf 31339772813353) (lf 121510733455517) (lf 3350935)) (node (lf 4093911069) (lf 4228341791) (lf 127558852591782) (lf 3539315)) (node (lf 56628003266595) (lf 50033081294923) (lf 1080995317913600174) (lf 15033491552)) (node (lf 4228259887) (lf 6107586579) (lf 3227907) (lf 131952670539816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x219443984231111 0x10e4213886a9143 0x2164216885c9147 0x208a450c8a11146) (w 0x2132451c81f0862 0x2122452c42d0862 0x2296452886b0886 0x1882453c62100d1)) (q (w 0x1403485fb0e26 0x22ae1ab84189153 0x1a7a456c2fb0bbd 0x1a41eb861f0e22) (w 0x22c60ac84e4915f 0x1c0c459c7190cd9 0x184a45bc265116b 0x1402885f70e22))) (q (q (w 0x17de2fb80049173 0x185602885fd0c29 0x106445048bb8c42 0x22fe0be8264917b) (w 0x1b2a460c0c904cd 0x231627188c38c16 0x1b52463c0a504a1 0x232e33988c98de2)) (q (w 0x1c12466c26509de 0x234636388cf8e2a 0x14d2324c7190c91 0x87c03e48d389a6) (w 0x1b6e38c86da91ab 0x235e269853b0a61 0x1a3246ac3cb11a9 0x73234bc6970e22)))) (q (q (q (w 0x35c13341fb83f6 0x1a04338824f0626 0x1c7430786090cc2 0x1206bc23b0e2e) (w 0x17f62fe85fb09aa 0x139246cc3f10b61 0xcbc27348db89a2 0x237e38c86ce91bb)) (q (w 0x23861ab850b09fd 0x9da471c5ef0b71 0xfc439e48e5854e 0x233e467866291cf) (w 0x13fa34ac7010d29 0x1c2438e48e986ae 0x23b61a2841c91d7 0x19da477c3570839))) (q (q (w 0x1c0432346778c1e 0x23c6378870a8c8f 0x1bb2479c4d109cd 0x1c0a47ac7070e12) (w 0x1c6438b48f791be 0x177c47dc70311f3 0x23fe461866691fb 0x1344128890189ce)) (q (w 0x241615585be9207 0x9da353c7150d4d 0x198c1284907854a 0x19aa484c7050e2a) (w 0x12cc210466b8c1a 0x23c6478864e8843 0x1b42485c4950bc1 0x22cc330490d8c0e))))) (q (q (q (q (w 0x2446257841a921f 0x1bd2489c337080d 0x24562d886610e32 0x9d248bc60b0c9d) (w 0x23242774919854e 0x1ba42c4491b8e16 0x178248ec7170c1e 0x178248fc60f0e2e)) (q (w 0x247c330492191f6 0x18de38986369247 0x188603480ed0c42 0x24962f083bb0bbd) (w 0x16d2493c5171209 0x1a12494c6090e0e 0x16d2495c7070e12 0x24be307892d8e06))) (q (q (w 0x24ce2ef89318e2e 0x1c1a49ac9310bc1 0xce420347078c12 0x24e61ab841e926f) (w 0x177a49dc5110b71 0x157447e493d91d6 0x1b0c31a48fd8b6a 0x24fe2a880608c6b)) (q (w 0x17724a0c7150d8d 0x1c5433149439262 0x242648485b4928b 0x1a0a1d8c3b10bb9) (w 0xa9c2de4947928a 0x252e28285b89293 0x1afa4a6c21b00f9 0xd5c27d46bf91f2)))) (q (q (q (w 0x254624c85e0929f 0x13ba4a9c19109f9 0x13c24aac4d10aba 0x1344276495789a2) (w 0x24fa4adc55d12b3 0x84479493f8a9e 0x23e4362495d8046 0x1936384864c92bf)) (q (w 0x19424b0c56f0bb9 0x1b3c4ab46518c1a 0xd82496c92d0c1e 0x25743a34963864a) (w 0x25964af85dc92bb 0x1af403486050c51 0xec61d783b08c0b 0x1364314c34709d9))) (q (q (w 0x237e46f86c48d7b 0x1ab24b3c22b0359 0xbd42f046ad8e32 0x25724b5c49912d3) (w 0x9ec2df495d8a16 0x25be13d85bc92db 0x157430787170bcd 0x1c142da49718d8a)) (q (w 0xbd42ef49738c0e 0x25de17d895092eb 0x1772331c9730cc5 0x1c2c2da49738aae) (w 0x13ea327c64f0c16 0x125443f497986aa 0xe8c1a0497b8b8a 0x13fc2bc819a92fb)))))) (q (q (q (q (q (w 0x25fe00b835b09f6 0x13f219dc3a30675 0x70a4c0c579032a 0x16c17141c38322) (w 0xe741a042e385ca 0xbc42f142e5864e 0x261647f84e49307 0x3a41c283811171)) (q (w 0x72c22b845501c6 0x1aec3734987838e 0x15ce03485730c4e 0x17da373c0ad049d) (w 0x184c02845f78bf2 0x184e28784fa8bf3 0xa5411e82c50499 0x262e16283129313))) (q (q (w 0xc5a055c0ab049d 0xe1a179c13b05e6 0x263629a8531072a 0x1a24c7c23b04cd) (w 0x50418c48bb9176 0x17ee38985fa9323 0x134c4c9c53b09c5 0x99449e8670932b)) (q (w 0x14fc19884e2932f 0x5f4278499989a6 0x267617682669337 0x159c277499f8192) (w 0x268e1ea85869343 0x17724d2c2a704b5 0x1b2427249a78932 0x156c4d349a98c12)))) (q (q (q (w 0x26b62b384ec9357 0x1c5c30786c509c9 0x18363068688935f 0x242a344c7230626) (w 0x1e943da89b185e2 0x13924d9c5c70b8a 0x1b1c27249b589a6 0x1772303c7050c0e)) (q (w 0x13fa363c55b135e 0x65c28149af832e 0x16ee15585ba936f 0x1b1a4dcc5830b49) (w 0x1772363c4d30a76 0xaa40e149bb8ab6 0x16220e1c08d0112 0x10a43ca49bd8456))) (q (q (w 0xdda4dfc7ad0f62 0x6aa4e0c32b068a 0xbd413541ab8456 0x27160b282529387) (w 0x16c24e3c2a10f29 0xae24e4c60f0dea 0x60427749cb858a 0x11043ca49cd89a2)) (q (w 0x10fc3ca49cf8f5a 0x274e2e187c093a3 0x142c4e8c9d10f51 0x1c2436949d58b72) (w 0x13bc4ecc71d13af 0x1ea24edc55d0bc6 0x276c3e28511087e 0x1e640be82f509a2))))) (q (q (q (q (w 0x252415587a10f2a 0x19c6384867093b7 0x270427649dd8e3a 0x182435286d30806) (w 0x177438b871d0c1e 0x23c0448795015a 0x243437b460f8aba 0x1614307851c8d4b)) (q (w 0x183e0d087bd09a2 0x1aac20180ad0f29 0xcbc46e86cb0c16 0x183c3e285110f52) (w 0x182e3de84d102ca 0x182c3cc851713a1 0x27543de89db0f3a 0x273c3e485bd0b72))) (q (q (w 0x130425387b507e2 0x26fc3d6849308ca 0x183e0be84ee8c17 0xdea355c0ad04a1) (w 0x224365c3570a16 0x14e4271490d811e 0x182438e85dc937f 0x15742ee46098da6)) (q (w 0x14c22f848e9383 0x169a305c60b00ae 0x23c04685e90a0a 0x274622187a8939f) (w 0x102a4eac16511b5 0x9324edc0a50656 0x2fc47649df8476 0x2786223879491db)))) (q (q (q (w 0x278e2ac84d909d9 0x12d24f2c1650499 0x1bc035847d0906 0x16d2305c7cd0c16) (w 0x27843dc49c7938e 0x1c6638c86e893c3 0x279e2c387178e2e 0x27406949e98bba)) (q (w 0x1bd23adc06b0eb6 0x19262d881a90c92 0x16e237ac42d0f71 0xa542da49eb8a26) (w 0x27be217879493db 0x1ec24f8c0bf04cd 0xd144cd49f3885a 0x27de0ac84e693eb))) (q (q (w 0x13b2360c6c30d81 0x1a236ac6f10daa 0x14ec4da46238c46 0x27ee1a3895893f3) (w 0x1bba4fec2f10bbd 0x279c4dd46ef8de2 0x62c27e49ff8ab6 0x280e2e987cc9403)) (q (w 0x16c42ee88eb0df1 0x1bc4a589b891d7 0x26e6047808d00da 0x261c20c83f70f61) (w 0x1b744ad8531068a 0x1c2438a86d30d62 0x1c9c4dd871d0e36 0x14ec269875900fe))))))) (q (q (q (q (q (q (w 0xf544f4407f8ab6 0x1fc3de850b0f52 0x26e43e2853b0ab6 0x175c2dc87a50f82) (w 0x119424a85c70b86 0x120c3dc87b50c16 0x1a1a03fca030f9a 0x27c420d45d78dde)) (q (w 0x16942a487c08e4f 0x23c04685570ace 0x10b420c87b08a93 0x1c2436984ed068a) (w 0x15243acc5dd0e3a 0x1ee43da860b092a 0x1ef426887cd0906 0x26e6501807f0f92))) (q (q (w 0x1f243e684830de9 0xd5c4e846f580fe 0x26e437a87b10832 0x1f3424187b90c16) (w 0x27ca37ac07f0f92 0x26e622187a91156 0x1d624f4c3450831 0x26e43de84d10aba)) (q (w 0x1f2437a87c5092a 0x1f3424187b900fe 0x133203fc60b0f6a 0x1fc24784910ba6) (w 0x23c045805300ae 0xbac2ef40538c16 0x123e345867480ff 0x1c7a248c92f0cd9)))) (q (q (q (w 0x1c24319466d8daa 0x1f342e280528c67 0x1b2638486c88ceb 0x1332354c7090d51) (w 0x93236ac08f0116 0x237c27146f5847a 0xc9c1c7475989da 0x237e47f824c8f6b)) (q (w 0x187a462c8c50df5 0x1a94276461f8e22 0x2232352c3470b62 0x2752497c4d109a6) (w 0x236246fc16511be 0x2072462c32f118a 0x102a46cc23d0476 0x25324dcc0270056))) (q (q (w 0x1364466494d8072 0x1bde37b85b0919b 0x27c612182ed04c9 0x44405d49f3850a) (w 0xc32501c25f04b6 0x17c1704a05826e 0x12240304a0780ba 0x122c0304487890e)) (q (w 0xbc41884489891a 0x1fe4443883b0456 0x24f649e86d2891b 0x19b62d6866d0bbd) (w 0xc2618580770611 0xc2e09981370835 0x13ba504c19704f1 0x9ca369c7090da6))))) (q (q (q (q (w 0x1c443484a0b8322 0x154c02f85548d23 0x155626884ee8aa7 0x1062506c3f710b5) (w 0x10d43ec4a0f895a 0x1c643674a1190b2 0xd141e883768d9f 0x145c2df47198656)) (q (w 0x177424984189427 0x217250bc345142b 0x159c2ee4a19888e 0x131a50ec4951437) (w 0x29412743e187c2 0x7fc0fe8264943f 0x17ee2fd80049443 0x2562511c3570c25))) (q (q (w 0x28643ec4a17942e 0x289628985c09433 0x269e1ea89e7134d 0x279e42384490fb1) (w 0x186e02886bb0c35 0x82e106820b04c9 0x18230fc61f00d1 0x1b722a5c54b0a9a)) (q (w 0x1c2433246dd8e2a 0x289e24984c68ccb 0x13fa370c6f10dc1 0xa044604a29864a) (w 0x28b638b85de9457 0xc4a174c05f05d1 0x8da517c1410526 0xac17241e783ce)))) (q (q (q (w 0x1ed61ce87b485cb 0x5ca0b8c02902e1 0xac1a141738052 0xcf6015833c8687) (w 0x6721a0c02b0681 0xe40cf419d8072 0x5d60148174833f 0x66a11bc08d046d)) (q (w 0xdc06a419b8072 0x34e01b80d281ab 0x7ea46ac03b11a9 0xd402141fb83be) (w 0x10601a80408087 0x8e20a1c08b0285 0x23411a4239811a 0x2f601380bc846b))) (q (q (w 0x2e205dc0270175 0x23c1f440b9804e 0xfae04783ea87d3 0xfb21f3c08f07cd) (w 0xac19f43ed811e 0xd8601d8360867f 0xd8a1afc03b06bd 0xac4be43638076)) (q (w 0x70e28681c292fb 0x258a19dc02b0675 0x2340f349638076 0x2c600f80b083cf) (w 0xfa1ecc08707b1 0x21c1eb401d803a 0xcce0118332807f 0x61a1a6c0330699)))))) (q (q (q (q (q (w 0xc40c241878062 0x5a60108168830b 0x8b2059c01f0165 0x156435e422d810a) (w 0x1af6008897e87af 0x35a3acc4d10eb1 0x134c46240d78502 0x17fe2ff8004918b)) (q (w 0x12300c6010009 0x186402840058c06 0x185e30b80508c07 0x1a2028c61d00a1) (w 0x189c03446198c4a 0x26e315809a80d3 0x48a30ec63d0245 0x19040a841238c7e))) (q (q (w 0x92632f824882a3 0x16c2312c6fb0b61 0x1bf42d846278df2 0x16c637f85b08c57) (w 0x1aba0a8c6f102a1 0x1b0c35a463d8d86 0x26e361809a8c7f 0x19f230ec6c30c39)) (q (w 0x1a2c09146418d16 0x197e38a86788247 0x1bda33cc7150d61 0x1c24313467d8e2a) (w 0x194e38886528c4f 0x1a6232ac7130ca9 0x1c4c124468b8e26 0x184638086108493)))) (q (q (q (w 0x17fa317c7010c5d 0x1b9430045ff8e02 0x180e37286028c03 0x1a7230cc6e50c31) (w 0x1aec03446998d76 0x190e33f864280d3 0x142002c67f0009 0xdc00c40518cfe)) (q (w 0x1d603a8018806f 0x6201ac0350031 0xec00c40398072 0x1c603880188077) (w 0x62039c0730031 0x1d8c00c467f8eda 0x1abe3c180188d3b 0x62358c75f0031))) (q (q (w 0x1e3400c46b58ee2 0x1b0e3bf80188d77 0x62372c7910031 0x1dd400c46f18ed2) (w 0x1be63bc80188def 0x1f200cc7890031 0x3c03e400d801a 0x46008807c801f)) (q (w 0x76040802d0039 0x102021c0250085 0x83c0f34041804a 0xd6012803480fb) (w 0x1a720f3c7390cfd 0x1d24357420f8e5e 0x1a7639586b08cff 0x1aea357c73b0d69))))) (q (q (q (q (w 0x1d1436146b18ea6 0x1aee3ab86e48d6b 0x1bda361c7350de1 0x1d0437c46e58e7e) (w 0x663a780188de3 0xc6237bc16311b5 0x279237cc141053a 0x16fa37dc23d0522)) (q (w 0x7c40b846fd8a16 0x2d437fc25f04ba 0xec01c85028e03 0x1c4602e80f28e13) (w 0x2224439842f0fcd 0x1c0600987008e27 0x1c5621684470fb5 0x101a39cc0cf04e9))) (q (q (w 0x1f7a3a0c40b0226 0x1c5638a886b086a 0x1d5e14e82850fa5 0x1d5c3f682870f9d) (w 0x1c4e38a87128eaf 0x21523afc33506ed 0x1d8e44487e7088a 0x1da642684470fad)) (q (w 0x1da422184490fbd 0x4d406a47638ec6 0x1d403884b68ed3 0xa4013825e8edb) (w 0x1dd603b84b68ee3 0x138a3bcc2fb0bc1 0x25a440e477f89a6 0x1e262ac852e8f07)))) (q (q (q (w 0x1e3641689bb1055 0xbc42f047918ef2 0x26823c1c78311b7 0x50425e497f89b2) (w 0xec01b841c9343 0x28ce0ca85029463 0x28d610c821d02ad 0x28de147828d0f9d)) (q (w 0x28dc3f682a30fa5 0x1fe44c887ce946f 0xf041e4837a9323 0x102c192841c9473) (w 0x28f612182649477 0x21a24bdc97b1111 0x21aa51fc4950932 0x28fe51f8877093a))) (q (q (w 0x1fb237dc2c50df5 0x2012141c7eb0506 0xa0e141828d0532 0x290614f82950fd5) (w 0x290e17889230df5 0x1c6a522c4d10cf9 0x29263bc8a478cfa 0x292e21484230fbd)) (q (w 0x292c435843b0fb5 0x216421787d89497 0x1bda525ca4b10ba 0x8f433e46f78a82) (w 0x293e2478264949b 0x16e2528c5051105 0x170c3fe4a538a16 0x22e252bc4d314ab)))))))) (q (q (q (q (q (q (q (w 0x14144094a5981d2 0x26ec2b3881714b7 0x1c6c46d4a5d8bba 0x8f45218a570cfa) (w 0x10bc3e84a5787ee 0x295e52b881114bf 0x298640d8a431005 0x18043184a5794ae)) (q (w 0x290c40746018166 0x2032318ca570fee 0x28fc31887f51486 0x295e14c85b48c63) (w 0x2142216c42d10e9 0x159c4754a638b86 0x18bc31c48eb89b2 0x24c08b80ed0166))) (q (q (w 0xae4517831301ee 0xa4418840f7849e 0x183439141178456 0x299e4a88a2f14cb) (w 0x1be2534c17d12fd 0x58412646f98456 0x8ac18841618596 0x200408b889a8597)) (q (w 0x29b6162824e94d7 0x29be0bd81791151 0x17fc0e5815b02a1 0x29bc27785690c46) (w 0x136433e83ff07fa 0x19f20a8c8c9047a 0x94226fc4df07fa 0x25044a284e713b6)))) (q (q (q (w 0x1c1426981650ad3 0x276e14c823d0b6a 0x1eee3dd87811175 0x14ec1ea855b0b0d) (w 0x22ac4a5884b10fa 0x1b4437589ad10f2 0x16f41a2827b0ad2 0x21fc26981650832)) (q (w 0x276c5218493092a 0x125452149db847a 0x276e4ed863094e3 0x2642539c4470f9d) (w 0x9ec0c281fd058a 0x107432280bf133a 0x13b40af83450bf6 0x275c2b4860d12fe))) (q (q (w 0x1c7438d87230ce2 0x23ac2ee83ff07fa 0x1d84396823d0ace 0x27fa475c27b09a6) (w 0x1fc43ff853b07aa 0x23ac3fd8a531296 0x125453988010b7a 0x23ae31889db0fee)) (q (w 0x200a4c8ca410b69 0x1fa24edc8eb14aa 0x29ce42b89ff888a 0x29d644085c310f5) (w 0x1b8a53bca43092a 0x276a2a3c54700a2 0x296a371c8eb14ee 0x8ac0d1881712fe))))) (q (q (q (q (w 0x9ec3e88141062e 0x1c8c306871d13ae 0x23ae24a8a5d05e2 0x204c40483671359) (w 0x139c40b85051276 0x23ac2dc84d30d8e 0x297438e86c913ae 0xd9e24a85bd0b72)) (q (w 0x1b1e178829f1269 0x2062475c3ff0bfd 0x12543f583670d8e 0xd9c2e1881486cf) (w 0xd9e371881b101e 0x177c246856714a1 0x1b1e15882f1058a 0x124c371c0bf0835))) (q (q (w 0x1a0c38d86c693b7 0x1fe40b284d30ad2 0x2212363c27b047a 0x16e43638a518b86) (w 0x134c2b446c78b7a 0x16d438285c3110a 0x8f436388890532 0x222c3fc881102ca)) (q (w 0x28bc3e7436786ce 0xb142f087230c1a 0x2b43e746c785e2 0x1fcc21d87ce94b7) (w 0x216c21d87dc94bb 0x1f9a53bca43092a 0x8f40b04a798876 0x297253dc29902c3)))) (q (q (q (w 0x221a52ec36714ee 0x1f7a53bc8830aba 0x25bc11e8251015a 0x294c4264a7d82ca) (w 0x134444187df087e 0x8f453e86611392 0x19043914a7d8ff2 0x21dc1f88a7c94ff)) (q (w 0x29f61b38a5d10ba 0xd5c283857509f5 0x150c42688871503 0x17e419884e9087a) (w 0x2a444188850bee 0x135c26884d3015e 0x19f453d825109aa 0x16d43828941128a))) (q (q (w 0x1d0c3be823d02ca 0x222414c83f10f6e 0x21743fc887714fa 0x2a61b3863114ba) (w 0x2044405843b0fa1 0x1022054c3670152 0x81c31040af88fa 0x1886222885686cf)) (q (w 0x8f417882c501ed 0x1c6c32f871d0cca 0x1fa207bc7230c1a 0xb144a28683145e) (w 0x171440182f10df6 0x29420446318152 0x29f60b284e894bb 0x198e0b286630de9)))))) (q (q (q (q (q (w 0x2a0e269853f0a61 0xf4e2a183d30b0d 0x3b2542c5c91131 0x19540e782bd0126) (w 0x3401c42bd8c6e 0x251c1274a878022 0x2a2e0568a2f1513 0x225a546c43b0e55)) (q (w 0x2140d64a8f89a6 0xd745434a918102 0xb145454a93832e 0x99c4ed85e09517) (w 0x270254ac66f0e36 0xfd42fd49c18932 0x10ec3f443f387e6 0x221c2ad888487eb))) (q (q (w 0x2a662b38884952f 0x2a431885c51115 0x17f626b85fc8c63 0x253a54dc3570a05) (w 0x156c40b4a9d8a0e 0x15744094a9f902a 0x134c40a4aa1902e 0x2a962e2881a9547)) (q (w 0x1892054c0a90c62 0x10e453c46319192 0x2a9e14c866294f3 0xd9a554c5671121) (w 0x3c3584367814e 0x2ab6007820e9557 0xc4a557c6650cf5 0x22dc2da4ab18282)))) (q (q (q (w 0x91c07648b782fa 0x2672559c2b70576 0x8f4545499d8486 0x8f416680aa9517) (w 0x2ad632a81ce8157 0x17143ee4ab7914e 0x2aee2e287f69573 0x28f255cc4951571)) (q (w 0x22d60be85b5116a 0x2ae62238ab90fd1 0x28bc15c865f0d05 0x227a55ec23d058a) (w 0x2ae655c8abf92f6 0x2b06084809f0171 0x6a2561c19304e5 0x2b16016803102ca))) (q (q (w 0x1fa2563c1990a05 0x2ae446d4ac9888e 0x2b2e45587629573 0x2942566c0e308ad) (w 0x16d4382870b02a2 0x1d0c3be8acb1106 0x128444482990f6e 0x124c2e288770946)) (q (w 0x1fe446d85c5147e 0x3da0a8cab91116 0x295c3e740f78522 0x54438e8707088e) (w 0x28be1628a2e9573 0x11ac5664acb85e2 0x2ae45218800959b 0x2b3c55c8abe959f))))) (q (q (q (q (w 0x1fe452b88889573 0x54438e87071572 0x219453c888882a3 0xe3e1e2838e94af) (w 0xc94231805d0b92 0x10242038ac10172 0xc941b6833c94f3 0x93c1b382b69573)) (q (w 0x1a0c332865f0156 0xb145658abd0d0a 0x1e3c225823d052e 0x126c49285df0f96) (w 0x18821b3c7e90bc2 0x3dc1b34abf91de 0x100422582f10b8a 0x93c05380ec81ef))) (q (q (w 0x1864332863b0156 0x2b2c55e85650d0a 0x1dec3d9887d058a 0x177c49284950936) (w 0x17a4178823d0bc2 0xefc1f540ab852e 0x1c8c3068aca86cf 0x2a40a880ab0937)) (q (w 0x178424a87dc8157 0x73a30cc0ab05e2 0x18b432985f709be 0x24c0ad80b38166) (w 0xadc0b0813f044a 0xc4412786f50572 0xbc416282910626 0x8f443e87870e9a)))) (q (q (q (w 0xb1408b44df8cbe 0x183426f811785e2 0x1c7438d87230cca 0x2a42f480ab0c32) (w 0x2ca055c40102a2 0x56c07180e9044a 0xadc15c8acb0622 0x183437a824f02c2)) (q (w 0x1c6c39186650cbe 0xb1414885e10e3a 0x1d54440849505e2 0x100407b80ab0f1e) (w 0x1a4c1a640ab847a 0x3de538887c8167 0x1dec3d982bd114d 0x47424a85650ab6))) (q (q (w 0x177c49280f902b6 0x1bd40b082b90bc2 0x199432f88f9049e 0xc4434286830d02) (w 0xbc416282910456 0x8f42f485c501ee 0xaf6285894e81ef 0x2ac07b83f510cd)) (q (w 0x1b1c055c1510152 0x3dc24a8aba81ef 0x2a2a055c0ab1006 0x111442940f78526) (w 0x102404e8a7889bf 0x156c55a46198836 0x56c08e8207114e 0x17840adc9250bbe))))))) (q (q (q (q (q (q (w 0x58437a82b9056e 0x1a04332865f11f2 0xa4424686850d06 0x17a444382f1058a) (w 0x1edc3be823d0562 0x544055888b0ff2 0x56446340ab8152 0x1236162866282a3)) (q (w 0x203a316c2f11561 0x204231dc4950b8a 0x1f440558819088e 0xe7419e46638156) (w 0x5e4277439d864e 0x5f451e44dd89ba 0xa740a083168d27 0x1fac11587d10d8f))) (q (q (w 0xbc42f087230c1a 0x231e12382b88e9b 0x205c31d874d1021 0x2a440d86630bd2) (w 0x16fa054c0ab1022 0x186420c463b8a0a 0x198e1628a6a8c33 0x12323a6c8ab10e9)) (q (w 0xb14165448d8532 0xae40ad82b694d7 0x197c47c81610dea 0x1a1434186810cca) (w 0x1a0c2da866282b7 0x58633589450e1e 0x29aa331c4490fd1 0x136433e46f585e2)))) (q (q (q (w 0x29e62ad85de94e3 0x582545c4830811 0x58614886fb05e2 0x22c047860b099d) (w 0x42c267460b8daa 0x2ac60b28a908dab 0x177a55dc32f1329 0x2b3e17e8abd8aca)) (q (w 0x2b4604380850b1d 0x29aa569c8c30c49 0x257c4dd415b82b6 0x2b5e3fe8ad5932a) (w 0x2ada56cc69f007d 0xae40af8167023a 0x251432f8989056e 0xb1411e85b50e0a))) (q (q (w 0x2b3c2ef89250ab6 0x290417889310bc2 0x1e5c3b088010ffe 0x1574446416182c2) (w 0x27e255bc5dd1376 0x181425249f982ca 0x181636489f8894b 0x215a56dc4730811)) (q (w 0xc9419e4add884a 0x102c2408ab895bf 0x53c55a4ae18812 0x89c4e488a70a56) (w 0x177c1888451040e 0x23e434182b70572 0x1bec33089450cee 0x171443e84a10946))))) (q (q (q (q (w 0xbc43e18787047a 0x2e2295c291058a 0x106c264809d0216 0x2b8e2f584831516) (w 0x1bec4a286830de9 0x14ae29585eb12de 0xbc4162829102b5 0x14ac3c787cb113a)) (q (w 0x58411e80a91486 0x2a2c52d87f282b7 0x17ac4b7824f014a 0x8f42f0871d0cca) (w 0x1b9a295c2c505e2 0x296c12746e78526 0x2ad237ac2c5047a 0xc44453855b0452))) (q (q (w 0xadc56785df029e 0x19dc47c89c90d06 0xfc437a8661128a 0x12743fa8ae30fe6) (w 0x25bc3fb84a10946 0x8f42e282f1058a 0x124c2f587610f2e 0x56c40187ff0a56)) (q (w 0x73a0a7c0a902c2 0x93a0adc14903c2 0x56c15b4161919e 0x120c239888082b7) (w 0x7861e68582839f 0x115a295c09d0171 0x12842ee46f587e2 0x25be2cb84ce919f)))) (q (q (q (w 0x21ca52dc32b080d 0x258a55ac4490866 0x13f2567c41d0792 0x12844b04ae38aea) (w 0x3c008803695cb 0x2ba624984c495cf 0x2bae0538241049d 0x2bb61db8121114d)) (q (w 0x19f2577c2a704e5 0x1ad2578c4d7047e 0x1ad63dc800f001a 0xcca569cad309c5) (w 0x4ac0a143338726 0x260c38b89bc95e7 0x2bde2d6824c95eb 0x26f457cc9410dd5))) (q (q (w 0x134c2ad84e315f7 0x80c0a581cc95fb 0x161c47a85b48407 0x2bfe33e866e91eb) (w 0xdea1b1c32506c5 0xb7c0304b0187ca 0xd2c4544b0385ba 0x14441be4b058692)) (q (w 0x2c260b389b4960f 0x22e2585c43b0e7d 0xdf245cc331065a 0x69a1b3c37906ce) (w 0x84411b41a78456 0x9401481c1038a 0x10fc39d405980b2 0x2c3622386b08423)))))) (q (q (q (q (q (w 0x16d2587c9b90dc9 0xdf2303c1650c0e 0x16d4358437d87ca 0x2c4e17a82649623) (w 0x177a06cc0d90e55 0xc42105c3010416 0xc4a07fc31701fe 0x1dc439940d981b2)) (q (w 0xa3448d85b48603 0x110439f491b82fa 0x1ac439589b9162b 0x2c662478268962f) (w 0x2c3a58dc31f070d 0x2c7600480070016 0x2c7e18180c504cd 0x1782590c09301d5))) (q (q (w 0x47e1818267023e 0x140a181c56b0c3d 0x156c46b419b8336 0x2c9621f872a9647) (w 0x16e415685170421 0x1c35d85eb0b7a 0x1cfc125800b0012 0x171c0f342119372)) (q (w 0x2400382c50d76 0x26e45854b278016 0x2c34108c2110e8a 0x2c2e0058009000e) (w 0x1c0138a8b0d75 0x2c2c3a2800b0012 0x2c3617a87349617 0x8443588b0b1629)))) (q (q (q (w 0x8460058009000e 0x1caa585c50d0b7d 0x14541be42118422 0x262a1bec02b004a) (w 0x19ba4c5c27d05da 0x5f45274a45948a 0xedc2764a4f8b62 0x9340f18310962b)) (q (w 0xf542c741e3859e 0x17bc4a54b298456 0x8ac3a4874f1657 0xb0c107831102fa) (w 0xa412f82610556 0x9c0058009000e 0x2cb610887330e6a 0xa413082c301b1))) (q (q (w 0x99c1088733004e 0x17a44a540d98e6a 0x1cec21f873e965f 0x1d2437888e11372) (w 0x83c34e817d0192 0x1c014825f0556 0x1ccc013800b0012 0x9940bb82670422)) (q (w 0x1a143838b110e6a 0x2c004800701b2 0xfcc06d840281b3 0x23cc271815d0736) (w 0xee445386150662 0x1c9400d84f109de 0x19fc2688b0f0e52 0x1d1459685ef1296))))) (q (q (q (q (w 0x4e40a0813d0e9e 0xc44112822b044e 0xb0c107869d0626 0x1d4c12f82610556) (w 0x2324342870f0b6a 0x19c424789410d4e 0xa406c866f0ce6 0x9c0058009000e)) (q (w 0x1dc206cc2110e66 0x364108873304f6 0xb5c13040d9961a 0x79c35d80270052) (w 0x1ccc39a80d90486 0x1c004800b0422 0x5340a3824c804f 0x36610d819c8053))) (q (q (w 0x178206dc213046d 0x6f208cc1190236 0x46e0c88a0b01b6 0x17da09ec49d0bc1) (w 0x1c9400d8241047e 0x83e2b385de83cf 0x17e2108c4a30bc1 0x6c1cc832d03ce)) (q (w 0x8f446f401b8e52 0xb4400d41e7858a 0x23cc129825103ca 0x5944a0894513aa) (w 0x39c17781228037 0xb3c0b3825283cb 0x941ab837882cf 0x26ea012c50b0056)))) (q (q (q (w 0x37418c402b893a 0x24ec00c822b035a 0x1a0c59386bb0bd6 0x9433f801b0c96) (w 0x10a405686af0de2 0x24003869d087e 0x6e0b28b1d0016 0x1abc1be851700b1)) (q (w 0x6c39782a9164a 0x240038a8d0e8a 0x6e58e80270016 0x6c35884410e55) (w 0x2c0048007163a 0x1c149869c8037 0x6e00d800b0012 0xa9c58b40258602))) (q (q (w 0x1c00d8733004a 0x1e013800b0012 0x5c2004c2a91449 0x2e12e82610556) (w 0x8da00dc5570a05 0x12742ee402583da 0x16621587b0804f 0x24fa030c00700c1)) (q (w 0x1c50140dd800e 0xbbe003854a844f 0x1222180c007090d 0x1c384437d800e) (w 0xee003803a8773 0xe21f9c0071461 0x1c03a4039800e 0xde003803680eb))))))))) (q (q (q (q (q (q (q (q (w 0x1db2038c00700e1 0x1c0394487800e 0x12260038a8680e7 0x2b9a2a5c0071525) (w 0x1c581464b800e 0x21b43498836800f 0x1a9e08880b88d27 0x99611d827d04c9)) (q (w 0x3c008800d0d39 0x23444ca469d8f2a 0x138457b46b18b6a 0x8c01084e889c3) (w 0x46410088a68e13 0x34a392c5df124a 0x1ca645588ef026a 0x3c00680110d85))) (q (q (w 0x63c27e472b8f42 0x1cce1f284c48e5f 0x12b439585791539 0x1cae47788ab026a) (w 0x1734092810701e5 0xff4475473588c6 0xe9c08a80608e77 0x1cfe1558040874f)) (q (w 0x2af23a2c50d1209 0x7d403041ff83fe 0xb4c16a80608e93 0x96c088874885ab) (w 0x5405d474984be 0x9d2089c1130676 0x14ba19dc27701b2 0x261437d474f8a76)))) (q (q (q (w 0x16b4128475382ca 0x291c09e476d89ce 0x19bc460477187ee 0x2be427148df8cfa) (w 0x23ae1ea832f0b0e 0x24fe13c81b704e9 0x261612f809d044d 0x26e638e8707138d)) (q (w 0x271e3e289d31376 0x25ca029c47700a5 0xbc4490497391f2 0x230617a88c09407) (w 0x14c0478a27138d 0x17b42f587c90116 0xeec2c340538c16 0xa744b3408b875e))) (q (q (w 0xbe409143af807a 0x182e144826a8247 0x93a0d5c03d0355 0x14c3e649678476) (w 0x106c2e284b480a7 0x10bc3d884090eb6 0x145c2dc85f50f2a 0x14c3dc806b00de)) (q (w 0x1d6c20e406f8cea 0x101c204833d064a 0x1ea402c867500ae 0x161402987b900de) (w 0x14c21d87b880af 0x15e3ca80570f5a 0x155c2ae8a230f79 0x14c4b587b880b3))))) (q (q (q (q (w 0x1ec402c89d080df 0x177c02987b900de 0x16d438188f905ea 0x1e8202cc7c90512) (w 0x15c02c406f92ea 0xa2449940578f42 0x1aac3ca405985ea 0x9940bb81bf02b2)) (q (w 0x234044827d0476 0x24123adc6710cca 0x54420449338a26 0x1d6c0bb87ad037e) (w 0x22413e823b04ca 0x19c43328675011a 0x224482879c8113 0x144c3d082f50e3a))) (q (q (w 0xbd42ef80570f8a 0x24c403740898f42 0x2243e4828900df 0x12544b440898f42) (w 0x14c4d987b882a3 0x1c0c47c86758f9a 0x1d6e3d082890b6a 0x144c2d385e90f99)) (q (w 0x2242ab875b0f92 0x23c04680570f8a 0x2260be86d280af 0x156c046ca2d1379) (w 0x1f142f48548811f 0x156c4e945498aba 0x15243de89cf0f8a 0x1c7438385b50f92)))) (q (q (q (w 0x1e6414285570cea 0x19d63e687a100ae 0x170c046853b0f81 0x1e8417a8b2f0f8a) (w 0x19d43e680570f32 0x5f449e84ee811b 0x17e2369c2f509a2 0x1bc3e4475b8a8a)) (q (w 0x19d436987bd011a 0x1e8402b8799050a 0x1be02980a880af 0x16f2046c29f0b69) (w 0x65c0b8825b0baa 0xc3403782a704e6 0x1ac02a85c70f4a 0x1c1c04687c900da))) (q (q (w 0x15c0d085df0e3a 0x1be0a9817080ab 0x56412d467584e6 0x15602a87cc8f43) (w 0x1f243d6c9b90bbd 0x15c02a87990386 0x2b2c577879c80ab 0x1b403587a5061a)) (q (w 0x1f32035c0530f72 0x5dc035806d8b8e 0x1c8c4eb860d09de 0x15c3ca85df0e3a) (w 0x1f2402a87bd09a2 0x1b43d240558f5a 0x178202ac05505e2 0x14c4f0405785f2)))))) (q (q (q (q (q (w 0x15243e6406b8f92 0x11143d4890d0f7a 0x14c3dc87b10f2a 0x14e02987b913de) (w 0x1b6583836306f5 0xcea0e1c645030d 0x14c035436381aa 0x5405c405380aa)) (q (w 0x1ae11d8a2a80ab 0x15c42ef82090aa9 0x135c0a384e48413 0x152611d8268828f) (w 0x89a322c335080d 0x16f20a9c01302a6 0x62413947958556 0x1e7658c86d88f33))) (q (q (w 0x106a3d2c2f504c9 0xcea3d4c409013a 0x1eb611389850026 0x6b23d8c0130171) (w 0x277a3dcc03d053a 0x3c24447bd84fa 0x1f06029894c8913 0x1f1640081911121)) (q (w 0xee23e4c13504f1 0x14c0068011001e 0x19fa486c9790f9b 0x14c007800d0022) (w 0xcce18f83328cff 0x26b24a6c03315d9 0xa440f3496b89b2 0x1d3e269874e83cf)))) (q (q (q (w 0x181a3ddc7470f75 0xc453746078532 0x2616125814e92f3 0x2c224d6c0331609) (w 0xa1c46049b38a82 0x2ae12580aa9183 0x53a4dcc53b15f9 0x14c244414f8342)) (q (w 0x271e068841a8913 0xde210ec21d0911 0x4cc46a49cf8656 0x4400686ba93a3) (w 0x1fa24e9c053001e 0x245437d49df8852 0x1bec4a38a6a93c3 0x28961f8891493df))) (q (q (w 0x278a513c18d04e5 0x3432546318c62 0x28407949e380a6 0x9f414887ec9457) (w 0x28c60b287ee945b 0x29ae40382431009 0x19f4537c71b0bcd 0x1f42546c2fb150f)) (q (w 0xcbc3ac4a93887e 0x2b9e1a2896a957b 0x9b617d824304d9 0x1b402981b90081) (w 0x6e6066807080db 0x2c82576c5150b51 0x2bde22d8455023a 0x106257cc5671029))))) (q (q (q (q (w 0x50a57ec4ad06a6 0x4b45154b038216 0x2c1600a80d49457 0x23a2583c0cf04f1) (w 0x143427e48e98a1e 0xf14194838c9613 0x232438f89c0871b 0x17944ec85549383)) (q (w 0x12042428060961b 0x2740694b0f80a6 0x13f258bc41b1623 0x14c13b84ff13a2) (w 0x14c0088aac93a3 0x7c408a82e6955b 0xb5602982d4822b 0xfa258cc5ef1275))) (q (q (w 0x2c7626484cd0742 0x2aae02980111555 0x1820f9c1f304c1 0x11ee029847f08f6) (w 0x18223fc13d1101 0x14c46a406180a6 0x10e029804291ab 0x372020c0530081)) (q (w 0x14c17740dd80a6 0xc06029830085df 0x421bec05306f9 0x14c006401180a6) (w 0x3e029800e801b 0x192a2a5c0530a95 0x14c003464b80a6 0x1d260298748800f)))) (q (q (q (w 0xe9a39fc0530e7d 0x97c141405380a6 0x23ec4fe43a784f6 0x24942b94b218b6a) (w 0xabc12d45738bbe 0x2c9e1c088ba964b 0x2cb616d82d900c1 0x27b22cdc59b0991)) (q (w 0x3a4f6c71d0e0e 0x134448a41d983b2 0x8ac36349158df6 0x159c304897e965f) (w 0x2cc60cc82728c13 0x2cce2678af30989 0x2cd615082890fa5 0x2cde28b82a90b7d))) (q (q (w 0x1402181c56d0605 0x6644864b398a1e 0x16c0b8490d89fa 0x289a113c2270176) (w 0x3c3784b3b854a 0x50a378c011001a 0x3401d410d821a 0x282a59ec35b06ba)) (q (w 0x15ec4f14b3f854a 0x2bec2724b418afa 0x84c2d24b438a76 0x22ac1e0875e968b) (w 0x2d1e1ad85028ebf 0x2d26220843d0fad 0x101a5a5c41704f1 0x1d0405c4b4d8982))))))) (q (q (q (q (q (q (w 0x66458347418816 0x14ec57d4b4f801a 0xd5c59c4afb93f2 0x29660718a589673) (w 0x18c25a8c39f07d1 0xe8c267463189b2 0x23dc2da4b53873e 0xa440d448f78aaa)) (q (w 0x2c0c26341a982ca 0x11cc1f28adb16ab 0x205414486b096af 0x2d6640c8805102e) (w 0x218a5adc99510dd 0x22625aec86115aa 0x269a5afc89d15aa 0x257c27149a78ab6))) (q (q (w 0x1c7436484e896c3 0x224a5b1c5e109d3 0x26aa5b2c8990c12 0x222c29d84e312be) (w 0x26ae44e88751132 0x222c44989c107ad 0x2cba1ebc8751132 0x12644434b6794ca)) (q (w 0x12644364b6990e2 0x12644454b6b9106 0xf5c44e4b6d90ea 0x1b2427343d790ae) (w 0x2dc626288a096df 0x1782554caa9112d 0x24bc5b74b738e3a 0x1e41864b6f96e6)))) (q (q (q (w 0x2dd62e68b7380f6 0x1f925bbc36d0831 0x210440b888701ee 0x204c51787e096f3) (w 0x13ba5bdc883107a 0x5c19e4b7d89b2 0x22744ca889896ff 0x21cc2158888932b)) (q (w 0x2112452c8a510aa 0x4240794b818152 0x2ae05588448213 0x3c3e0821702ad) (w 0x4dc09784629707 0xcfa5c1cb83170b 0x247c3624b87802e 0xbac5b7491f89ce))) (q (q (w 0x247a5b7c49302b2 0x24bc0ac891f8926 0x2e2e497891e9713 0xbac0078a331711) (w 0x118c2e4800f043e 0x1745c1801301e6 0xcac1a082e5170a 0x2dd45c3836d002e)) (q (w 0x2e160a788189707 0x177c5b4855d16d5 0x2343fa4b6b8bc2 0x21cc21487e6970f) (w 0x226429d889c9713 0x1c743648994971b 0x124c5c8c5e1171f 0x2e0e2e68b829727))))) (q (q (q (q (w 0x2d7a5cac1d702ad 0xd7c25387630a0a 0x118c2e284931466 0xcac19e805d01e6) (w 0x87c03b80170026 0x28ca5cbcb750f6a 0x2e5e10f8b9706da 0x2e6623181090811)) (q (w 0x2e645cb832b16dd 0x55c0098b750f6a 0x2e0c03b821b042e 0x2e0e2fa85bc96df) (w 0x1ed25b7c5c916dd 0x4dc09784630b92 0x21cc21987e6972f 0x10cc3f44b9990aa))) (q (q (w 0x2e7642b8b9b90ea 0x2dd45cb8b6f001d 0xc9419f4b6f8b9a 0x17c1734b7586da) (w 0x109c4334b9f80ba 0x129c38e8707170e 0x171444f84930bc2 0x2e8639a84c6970f)) (q (w 0x14542d285f3170e 0xd041a1801506e2 0x9825d1c5c505ca 0x28ac04f890702e2) (w 0x1e845c54ba581e6 0x2e942318b87054a 0xe7c5cf85a50be6 0xcac5d1805d00be)))) (q (q (q (w 0x1dc1728b6f05d6 0x87c28185c50426 0x1e861848b750436 0x2e1e1b8839f0685) (w 0xcfc1a180150e21 0x206c37d88028e23 0x16d43828945108a 0x21d25c5c89f1482)) (q (w 0x118c2538867084e 0x17cc5c585150e22 0x2e8e2e2889f05ca 0x2e9643384391115) (w 0x2e1c2d287a11745 0x1e8610f821300ee 0x2e4c2f8841916e1 0xcac3d085c505d6))) (q (q (w 0x1f523d0cb75170e 0x20d441d8b718876 0x2e7c0b8825b0152 0xd0c2f785b700be) (w 0x2dbc28885130b4a 0x171410f8213170e 0x24bc4d54b6f8f42 0x1cd405082769747)) (q (w 0x2e8c26284c70b6e 0x22725d1c4630832 0x2e8a4c9c8991326 0xb94175832b1726) (w 0x87c28185c5170e 0x2dbc1848b750436 0x27c08447a18f42 0x226426989aa8213)))))) (q (q (q (q (q (w 0xb9450284629357 0x4bc1864b6f8f42 0x227a097c7a116de 0x178438e87070b6a) (w 0x6600680188f43 0x121a0cdc50d0335 0x12c4450448787e6 0x4be2e6812e96df)) (q (w 0xf9e1b8839f07cd 0x20fc42186b11081 0x2e8e2b388929727 0xc941af4ba79132) (w 0x10225d5c5031753 0x1ed45d6c4630212 0x2ebe097807b00ee 0x1f8a5cbc079172d))) (q (q (w 0x2ec64288885088a 0x1444539ca731115 0x17ce1f385a50be6 0x3525d5c5071755) (w 0x9ec2048277013a 0x129c249821b0f42 0xbac184807b0be6 0xc3410f8213175e)) (q (w 0x2112097c12f172e 0x144c2f7894914c2 0x1ec18485f3025e 0x2ebc2498213043e) (w 0x2272097cb97061a 0x298644c88031372 0x2ea25d9c2a90b79 0xcac5af4ba986da)))) (q (q (q (w 0xc345d78493025e 0xd6401d412f972e 0x106c20c89e3019e 0x4400683f286b3) (w 0x2be657c8812972f 0x20ec420849915a9 0x2daa5d7c83f106e 0x28c44034b8f971e)) (q (w 0x4be2e2812e976b 0x179a5dbc3351149 0x17340974bb98ace 0x272e11e89ca825f) (w 0x2eee41b89851019 0x1a4e41186930fe9 0x2114401814f1035 0x20f42ae8840829f))) (q (q (w 0x210c5c28800977b 0x2efe2bf87cc970b 0x20c44498a691005 0x27420e4bc19132) (w 0x27641074bc38812 0x4be2e4812e978b 0x264a5e3c2890b69 0x109c44f4bc99282)) (q (w 0x2f364338bcb90ea 0x29825e7cb750832 0xcac5e785110a2e 0x298609783a30686) (w 0x18243d081a5123d 0x141c28a88931006 0xbac44c8b5f09a6 0x25c444941a58926))))) (q (q (q (q (w 0x142c497889d1326 0x124c17581a50a22 0xe8c1a1832b14c2 0x222a0d2c5c5025e) (w 0x27da48fc89f085a 0xb8c38e81f70d92 0xbac2fa894916d6 0xc244978213042e)) (q (w 0xcf438985110a16 0x106423d847d0656 0x69423983a31572 0x16dc1b14217825e) (w 0x2eca171c5130b4a 0xc24171851d0bea 0x5c19a8503114a 0x84c1f38217002a))) (q (q (w 0x1ec03b821f0436 0x69420c847d08e6 0x85e09783a31572 0x2ae420c84730e25) (w 0x86e0d2812f0746 0xc2409988e51701 0x144c28280d9061a 0xaa4281851c81b3)) (q (w 0x1e42de857f04de 0x36418683090bea 0x11f4239833d002e 0x4bc1d18ab9034a) (w 0x252206cc21b042e 0x2e0418482178bea 0x86c06c85110a2e 0x4bc0d2847d08e6)))) (q (q (q (w 0x69610f8b4481b3 0x366097845f01b1 0x200a097cab90831 0x20c4449889f116a) (w 0x172406c421b908a 0x9be5c4886481b3 0xb8e22084270fb5 0x217a1b1c2a504bd)) (q (w 0x2ec13043e7841e 0xf9e1f388608177 0x11ee41a89851015 0x1f6223cc47900c1) (w 0xa3445b48b5888a 0x25c609989e2916f 0x206c418806b0fd1 0x144419e499390ea))) (q (q (w 0x3662e680d893ef 0x298644785671129 0x29842ae855b1119 0x2d1603c87b494c3) (w 0x20c414682ed0435 0x86e422889f1006 0x206a146c47312f9 0x28ac20d4b8982ca)) (q (w 0x1741d18bb388c6 0x2f3e5bb839d067a 0x27f25e8c2f1107d 0xbc44224bd38ace) (w 0x2f3e5e7871297ab 0xe41e780f10019 0x282427c84f70332 0x9e413a81b70a3e)))))))) (q (q (q (q (q (q (q (w 0x118c02e839f1456 0x50a0dbc39d067a 0xb9402e8463024a 0x2d145ab43cf8682) (w 0x2e2c20480b50e6a 0xdc428a84c7079e 0x4945d641b7836e 0xe7c1e7c463098e)) (q (w 0xa341ce833d067e 0x141c28a821a9413 0x2f3c14681b71412 0x2ddc45041b781b2) (w 0x20c42b388ac8437 0x282642288931132 0x13125a2cb770e25 0xbec4184b5786e2))) (q (q (w 0x23e45044b8b908a 0x2e7c05d4bcf8e06 0x139c2ee815915f2 0x1c14381894111f2) (w 0x17449780ab0b6a 0xdc5618a5704f6 0x12cc20e80cf0c96 0xd0438984930962)) (q (w 0x74403040bb8656 0x56457c8157016e 0x250447c84e70bba 0x2ac2da87050e06) (w 0x9ec44f892f0656 0x192c01b8ac30326 0x12c4259841d019e 0x2ec19c84090e26)))) (q (q (q (w 0x16d2055c45f0926 0x2ee44f8bcf146e 0xdb428385150156 0x2ae0db80d90ec6) (w 0x1ce44f18ac307e5 0x2b0e25884b3083a 0x2eae2bc81991755 0x34325848904f1)) (q (w 0x25cc11044899756 0x4c2da81db0e06 0x9cc13d8769113e 0x24fc4f18231031a) (w 0x12ac244851f0926 0x1e820edc4a70952 0x192e51b84899716 0x227a4afc95f0efd))) (q (q (w 0x10c43eb464b8c96 0x228c14784318fb6 0x76c147c89f0912 0x124c06c833d00be) (w 0x76e0db80ab094e 0x1c0c47c8ba30bb9 0x1e863d085b517a2 0x9ec52086750f59)) (q (w 0x124c1a0805f0f42 0x1c0406a82748ceb 0x19d43d0827b1482 0x227c25584a70926) (w 0x76c28385150176 0x2ae06c81b70156 0x2aa0dbc2fb1041 0x2f444a840ab8b8a))))) (q (q (q (q (w 0x29aa0edc86f110a 0x27644fe467591b2 0x107404e83f28e03 0x236617a881c9147) (w 0x118a055c5c90155 0x28cc4a8c00f16de 0x982079c3b901e6 0x17c0b88973973e)) (q (w 0x22842598b7682e3 0x5c400980f3146f 0xd0402e82e512fa 0x3ce28d852106da) (w 0x28cc51b810912a1 0xdb4172897d0772 0x4c45188a092a3 0xdb428d80f312a2))) (q (q (w 0x12a400740f38a42 0xee45198ba10956 0x124c5e58b5c9143 0x4c04f88a308c6) (w 0xcac07989731142 0x1bc172897d06e2 0x146c290836d0a06 0x2e4a079c34100be)) (q (w 0x65c5c280a9074e 0x2eba05ec3b9017a 0x228c1d349518152 0x124c0678b850912) (w 0x4c4a88b77083a 0x1bc02e832b017a 0x146c290836d0a06 0x11ea05ec34100be)))) (q (q (q (w 0x2ddc1d3cb8505c6 0xa0c244447b8a42 0x12a43e68199170a 0x2f423d84930956) (w 0xdb428d850301e6 0x86c29040bd8a42 0x56427485dc81e7 0x124c5c6848702ae)) (q (w 0x2740b842838656 0x12dc20e82830026 0xf342bf80770432 0xd04290836d01e6) (w 0x146c05e84f70aae 0x5c62f88b5681e7 0x5c4141c49316bd 0x25f4290832b01e6))) (q (q (w 0xdc583864a81e7 0x12c42498bbf146a 0xdb45bb841d0966 0xe9c28d84f70a42) (w 0x17c05e80f302ea 0x26dc1dc40bd8682 0xe9e5a2852081e7 0x28d21dcc7290e25)) (q (w 0x9cc2bf803704ae 0x3cc27b83cd04f2 0x117c20480b50772 0x14841b6851b074e) (w 0x11840b840f3817a 0xe9e1b8836d1142 0x55a1dcc3c70f69 0x15fc10c807302da)))))) (q (q (q (q (q (w 0x13dc1dc83cf0952 0x2dc05a8061074e 0x146c079828d15b6 0x148405e833906e2) (w 0x5d402d80b881e7 0x2744518a33146a 0x12c422f89e30812 0x25445bb841d0966)) (q (w 0x14841b6851b0656 0x192a079c0f3017a 0x12ac2548bbf0332 0x146c29081710926) (w 0x9e404e87688433 0xf3c24984a70c96 0x2b6c10c85030772 0xdb428d80f3051a))) (q (q (w 0x36405e852106e2 0x2741b140bd8156 0x9cc0d881890072 0x22f2079c93f054a) (w 0x2d842ee41b18506 0x5c42498a610433 0x2e3419581b102e3 0xcfc287892f16ea)) (q (w 0x15fc0c585028363 0x1e403b8ba900e2 0x10245d6841b013e 0x6c42318a2b08c6) (w 0xcf402e8519073a 0x2cfc5a780b8813f 0x227c59a848886c7 0x17425984b106c6)))) (q (q (q (w 0x146420488a50926 0x27e0d8833d013e 0xd8e5c782f1175d 0x9ec1d3c7a1113d) (w 0x55a23dc4931586 0x11ec588448783a2 0xd8c20c841d0966 0x27c1b6850f0812)) (q (w 0x2cca04fc1b10656 0xcf402e839f0be2 0xd8e25384188363 0x5c223dc16f04b5) (w 0x27c0d8850f125e 0x285204fcb8d0656 0x298448f8bc90e36 0x2ae419e850f125e))) (q (q (w 0x2f404f83a3051a 0x27e05580d90656 0x20a2055cac91115 0x210205ec83d0ef2) (w 0x2f42ae882d0ef2 0x27e2e4809e817b 0x5c64158ad51059 0xda0d8c2af0dfd)) (q (w 0x5842da4489813a 0x12de121867c82c3 0x27a290c243105d 0xdc4263409f8b8a) (w 0x9bc1718a108be3 0x1f6437c87f284df 0x1be621987e485c7 0x21023b4c2a504b5))))) (q (q (q (q (w 0x2f42ee47a19376 0x4d40968462817b 0x247e178883c8f9b 0x118a050c0a1006d) (w 0x261440a493f8926 0x261440b4951907e 0x2c0c26449739082 0x28562538b769423)) (q (w 0x1e463c887a1107d 0x247a3d0c3c906c1 0x28ce2f08bd10ace 0x212251bc2f11065) (w 0x10c62188ab5086a 0x29064418bd31075 0x27665e089d91411 0x27f24f9c17d13e5))) (q (q (w 0x240437d4a098aba 0x20a2480c4d102ca 0x10cc3ea4a6b85da 0x2b0e4198ab5906e) (w 0x2b263fd86fb1025 0x21d4583c42f0fd1 0x2d3e2db8b32968b 0x2eb25aec609123d)) (q (w 0x2d7e1f480790782 0x12c458883610839 0x2d525b0cbb30966 0x1ed42308079077a) (w 0x1fac3078804877b 0x1be637c887088c3 0x96a5aac4a7079d 0xa9c577806f173e)))) (q (q (q (w 0x17244ec4b6f80be 0x3641a08b6f16eb 0x27c19f850b0a2e 0x17d44a48b74970b) (w 0x25445ae8b9096eb 0x5dc51584630926 0x2d3c2e4827304ea 0x36419585c913b2)) (q (w 0x1741728b8712fa 0x142c28b85110682 0x2e045c2809f067e 0x27c19f8517170a) (w 0xf3c249821884eb 0x2e344978a61077a 0xa341b8832b0b92 0x1c6a10cc27515b6))) (q (q (w 0x2f545c842e58ad2 0xf3c249833f8b92 0x8641ce833d073e 0x86613a828d0656) (w 0xd0602e839f1665 0xa3410c89f70bde 0x13a43c14219813e 0x22840398a3502b2)) (q (w 0x124c5c68b6f016a 0xf3c25484ab177e 0x2cc21decadb0b92 0x257c4a844e9969e) (w 0x2e3428684e90f06 0x2efc1de85050b92 0x124c25484ab1752 0xe7c2e483cf16aa))))))) (q (q (q (q (q (q (w 0x14341ce833d00ba 0xa3410c850b0a0a 0x27c13a80d90656 0x27c28b8b748433) (w 0x1574369428d8432 0x22744018831077b 0xa345c043cf9126 0xa3604f85170432)) (q (w 0x17240798b6107ad 0x1741d1851d0812 0xcfa079c39d067a 0x3cc2048ac1127e) (w 0xa341ce833d0746 0x86413a80d90656 0x1bc57789d881e7 0x1be2e485b704b6))) (q (q (w 0x1724037894913b1 0x27dc289805f173e 0x67403d877480df 0x4c04e846304f2) (w 0x17244ec80b91582 0xd845e180b8851b 0x10241468bb30962 0xe7402e83a300de)) (q (w 0x3cc288851313ee 0x86404f827501b2 0x1fd44dc886e80df 0x2262079cb690932) (w 0x1e4438e86c90efe 0x26e4442428d971a 0xa345b480f30ff2 0x1724079c5f51292)))) (q (q (q (w 0x2bbc2e4828c8933 0xfcc2498bbf032a 0x12645d984b30962 0xcac20480b50b92) (w 0x1741d185050a1a 0xa36285839d067a 0x201c24cc55b15f5 0x2a44a889730fde)) (q (w 0x143414684b18b92 0x9d410c806f0a0a 0x1be2e2809f01b2 0x3a10cc29f1285) (w 0x2343fe4275972a 0x224c2b38218851b 0x1ba10cc89f1006 0xbd441444b38b9a))) (q (q (w 0x15a617a882c89d3 0x200a3bac55b1139 0x74c0ab48a19712 0x257e22087e2927f) (w 0x24764dd855b1239 0x16924bec2f51055 0x25a44154a2b846a 0xf041e685a4969f)) (q (w 0x2d764b4883096ab 0x20ba21ec43d103d 0x26ec2b44b6185ea 0x1fca2b4c5e1169e) (w 0x23aa5a7c80b02ca 0x1772475c4d30ab6 0x2b1c3254a339466 0x124c25480110af2))))) (q (q (q (q (w 0x9ec513464b8a12 0x192c28f83a7051e 0x12ac00884a70926 0x172419280d90952) (w 0x2d92147c4b30b9a 0x2ec13d827302ee 0xa3c2838515074e 0x17342e4849301b2)) (q (w 0x227a147c7630177 0x2ec1478335174a 0x172414140bb8966 0x2ee2e2832b0176) (w 0x2ec39a859b098d 0xa0e2598015064e 0xa3e08484090e21 0xa3c3e684211149))) (q (q (w 0xc9c2e6832508c6 0x86e19a821a874f 0x12cc05d8283074e 0x1e45a884c68507) (w 0x173400a8735051e 0x1cd42f8832708c6 0x2262147c015064e 0x106445243a789a6)) (q (w 0xa3c10d828f064a 0x2ee25980bb0506 0x139c45089491781 0x275c364892f0a26) (w 0x1414519871d0a0a 0x173424985ef0656 0x86e2e285c90176 0x16740ce807b0be5)))) (q (q (q (w 0x2e044a48aef0b22 0x1734282851313b2 0x12cc00b85c90436 0x86e2e280bb01b2) (w 0xa0e3bf8a7d0ff9 0xa0e141877f1029 0xa3e5c6871d0d92 0x222a210c50d07ad)) (q (w 0x226442b886711d6 0xfd61fa888a8b23 0x12ac008459b90ce 0xf342bf44a98952) (w 0x20cc4d3883a8b3b 0x2a45dd895112e6 0xcac4d545f1971a 0x124c195833e8be7))) (q (q (w 0x2e342c8889c867f 0x173410d833e8b23 0xcfe4de88028437 0x1f340ce827913b1) (w 0x17345d6864b80ee 0x14142898327002e 0x22943258710914b 0x118c28885130a0a)) (q (w 0x192e19380170b9a 0x12c2388cb5f098d 0x1f342bf819b1232 0x14745d6807900ee) (w 0x106419b87110842 0x5439a8325066a 0x192c19380170b9a 0x1cd45c384c68337)))))) (q (q (q (q (q (w 0x16445bb85f28843 0x86c325819b0842 0xc9c05d85c90b8a 0x2ee06c84b3002a) (w 0x11cc5db40d988be 0x213c4f9881e8337 0xd0a10dc8330fe2 0x142c1a143278a22)) (q (w 0x17345db809e8843 0xe8c09780bb08e6 0x276204fc0bb01b2 0x17345c086ff054e) (w 0x144c4fb80170b92 0x11cc23e84050746 0xf5a04fc09f0176 0x17242e6806f066a))) (q (q (w 0xe8c04f8ab90832 0x2ec239847d01b2 0x1fcc0be8820813f 0x208c0be8b7c825f) (w 0xf5e3fa886d10de 0x3641a18b7704dd 0xd0e04f80bb0746 0x2f2438d8bd50bbd)) (q (w 0x17342e4892f14c2 0xe8c1a183270656 0x22f204fc09f0176 0x171404f43279572) (w 0x10640cd8bcc813f 0x2ec2e6806f064a 0xe8c193406f81b2 0x1bc23e847701b2)))) (q (q (q (w 0x3cc2f8406f8176 0x11cc20c85cd0b92 0x14342108ab908fa 0x27c037850b0a0a) (w 0xcac05d83a301b2 0x2264107889280df 0x2ee4c8870311f2 0x1fe44428a69104d)) (q (w 0x3ce239840681b3 0x2aaa0cdc47508f1 0x232c5894327801a 0xd0e0be8a690476) (w 0x25aa210ca610bbd 0x22c1db86ed13ae 0x11d626d84ec8117 0x20d223cc6e10e3d))) (q (q (w 0x159c41f44b193fa 0xa843e744b3907a 0x2d244f344db853e 0x33c1a7803a8b23) (w 0x80c1c388d2869f 0x14fc32a868b063a 0x181c1db894d09ce 0x228415882f71366)) (q (w 0x2e9c40d897f12d6 0x22645ea88030432 0x1b7446487cb1126 0x2644382870b1282) (w 0x2ee497844b0176 0x14bc29a85410405 0x61248001070e 0x50a101c5ed0e65))))) (q (q (q (q (w 0x176a083c125020e 0x171405d41258bda 0x1a2c32a80008177 0x8661588bd48003) (w 0x9264fe85cd0f45 0xedc20983230699 0x13c0e68a828647 0xc8c33e82190002)) (q (w 0x253431186550d2a 0x4841db86dd0062 0x250c125844b0492 0x23dc0bc817d02f6) (w 0x23244b587050ace 0x1c0c47c820f0e16 0x171c3d140018b6a 0xa7c2e280008433))) (q (q (w 0x200a000c92f06ca 0x2ec28f80010b8a 0x2ee1da8b1a8003 0x4124c5c51125) (w 0xc8e4af88608003 0x27e19589bf013d 0x1f8c07984471109 0xa343828941013e)) (q (w 0x649780010646 0xa36019803109e1 0x15521c3c4410fd1 0x20bdc17b0ae2) (w 0x1a7c1ec40018b92 0x17c61d684ec876f 0xc5a2f9c00d1559 0x12f2325c083010a)))) (q (q (q (w 0x4ee45383d90276 0xf662b7834b09d9 0x62e28001113d 0x11ea09dc6a10275) (w 0x198c42b42d385a6 0x227c00085150d2b 0x20ec11e88108003 0xb1414a83108e23)) (q (w 0x62e280008e6b 0x293a35ac0110d69 0x8f44e447cd8486 0x22f61a28956914b) (w 0x234e44e8a091089 0x1f921b8c3711665 0x285407948eb8882 0x27e04f80f291ef))) (q (q (w 0x257e44f838710cd 0x25ce3f4843510e9 0x227c28c895f11ee 0x2ac44f40018002) (w 0x25d440e40018002 0x7b40de48f793fa 0x10e43ef495f83e2 0x25d650c84398882)) (q (w 0x2344c689041d 0x7f42c440018b8a 0x232437785610aaa 0x219c214887483fb) (w 0x58616281608aab 0x1da22b0c4d90f11 0x1564438478982de 0x27cc3fe49a790da)))))))))) (q (q (q (q (w 0x1ffa4d5c88d1056 0x223c4dfc82d13e6 0x21044de87ee93b3 0x1b6e36d86e893cf) (w 0x21ba4fbc56710c1 0x6dc41a4a098ace 0x285600a80d2836f 0x28664338add10e9)) (q (w 0x21d2527c9e91579 0x18a41a28a7d8832 0x27f438e89d712d6 0x211444c8857174e) (w 0x224c000892f0a22 0x2a0e0be826c8c53 0x18a2555c4330f9d 0x1b3c30746298b92))) (q (q (w 0x2f5404746cf937a 0x200c2e48b8d1132 0x421288570a2e 0x219c43a8629113a) (w 0x7ac0f68260955b 0x1eb615387ac96a3 0x5643d68a831061 0x1b644a0848f09ca)) (q (w 0x2fc1a289590da2 0x172420d8b8d0832 0x157442280011006 0x1344314889d155a) (w 0x17245c68a4e8f5b 0x15743d6851710ae 0x4556889d10ce 0x3c00c47ad8c52)))) (q (q (q (w 0x1bc07982168033 0x2bba10bc5c90aa6 0x18a410b419d833a 0x18a41e780010f5a) (w 0x1bc0798b82842f 0x1eb431485c90aa6 0x85e00082170556 0x3da2aac5550fd1)) (q (w 0x222c3f4881b17aa 0x22723d6c84510ce 0x85c0a74a4f8aba 0x293c55e4a838c52) (w 0x2862556c86710ae 0x28660008a830a2e 0x17241a28b8d1559 0x145c3148a190832))) (q (q (w 0x278250cc0011506 0x27c44549e1847a 0x256c36889c11282 0x215c43a84d1068e) (w 0x27e50c8629113a 0x154a4e0c8cb00d5 0x2e04079806f0b92 0x85c314809f0a2e)) (q (w 0x1d02000c0011432 0x154c037840b013a 0x106c10b86290b92 0x1a4a000ca190002) (w 0x224a04fc3d71196 0x14ec04740018002 0x85e29d89bc811f 0x1ebc5eb1291))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9298208478321528496314),(2,15089733908562725355524),(3,139101912670389),(4,1153058409979240617),(5,9187325324954648723604),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,8855365003568129228912),(13,127006881923183),(14,145140366901257),(18,131954080358574),(19,210014103625815),(20,11363464596172608692259),(21,1720437187243892823),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(31,12396644407632502292552),(32,1376393),(33,1638537),(40,15089778950057228369924),(41,130306960498860),(42,107214464581781),(43,25636356127),(44,8121073719),(48,13691617436),(52,14942214005766452543494),(53,11437373172956055117849),(54,41377110003993685955890780302894112945),(55,129758010237125),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,16107577515),(63,25637150830),(68,15532653962653879164969),(69,4169450608248899756111),(70,25233924137),(71,62129588125737),(77,129660319644891343849947155),(79,38884584360812187746760210341031297080),(80,106663500800151),(84,123157383282747),(85,16913268857),(87,139102919499924),(88,10182836931263069331474),(89,14462634706242028232770),(92,98966516703378),(93,12175278980096028401733),(94,14094393462680987287646),(105,100066162565266),(106,117658348609682),(107,14130485216627453763609),(108,108207494940642190570610784),(109,131954214576300),(110,139104396091548),(121,123709756711108),(123,3579051190356799823897),(127,1441185969377509405),(131,1319067),(132,102265185853589),(134,12684894366),(137,995412079304810645),(138,1135028614817333413),(139,1441214007125385257),(140,25635856415),(141,594281041112291349212685435016),(143,14094708618988599263263),(145,15975303723791711158294),(146,9335137998564702781628),(151,7822239234750920949799),(157,4371425195095786384578469203107781320043003910),(158,210012828524606),(161,10805821596),(163,195720317820963),(167,1135039059976421544),(168,210013231210551),(169,954864288220373155),(173,6369414459848860486064506487029797),(176,4464377809005609107476),(179,1387139475112828948),(180,10773132750418941878306),(184,8855491097755256389686),(185,98967590576290),(186,98967590600869),(189,196819493969961),(194,10846928735012546469922),(195,10847144912193109418018),(205,123709890977964),(206,616563659809334224336228516002),(207,1035927981531652258),(210,9445818463005819003055),(211,10920981429183024775204),(212,1333094629511577608),(213,89464679944436779162320921),(216,9150404815209196961940),(219,954865387798429759),(220,968380583385489559),(225,14462706750640181534754),(231,123709890928730),(236,1058459173606678686),(237,14094366437786567262314),(240,1076488969238864046),(241,96725429042773705840017453),(242,130869688371029469389119510),(243,486445388564701225),(249,1067456477927940244),(253,1342104578082299938),(254,1914091971288031279),(255,210014304608303),(257,9335137992517187502281),(260,210030746722351),(261,14094708618988599263279),(263,210013902397502),(264,210012828319775),(267,1657386792662163497),(268,16979017745),(269,93700237423229859704143944),(270,131405465313438),(275,64079857656638373778071698),(278,11216124826914795126824),(282,97318457409704),(283,131953275027628),(284,131953275011240),(292,15436832870),(306,1396149973036736550),(310,1396148323769171990),(311,16644751572),(314,7600900822769125843102),(321,13135135721761327120452),(326,196819494387719),(327,115763945468106458602471492),(350,1121527164602867913),(357,11806425148020893351977),(361,842274297536159913),(362,112162871140533),(369,96721887745324453141839932),(370,115762505982459697112170532),(372,1135019818724262044),(375,132507057873052),(377,11806353087127984930847),(384,139103322218668),(385,14352066847730554765318),(388,12819316918),(389,14429970591),(401,128657088520298),(403,1117005968963780728),(409,1459212463790161989),(413,8486331036854419472534),(414,112163609419970),(415,13577938637722888290412),(416,1153045214430601413),(417,3948067133325480206377),(422,12027664488512367419458),(423,7933005284633897877655),(428,8191322743263917785246),(431,963883583378350274),(432,1035941177416278210),(433,123709756727494),(435,72544109475046431921832072),(440,77379849651505491760160924),(446,139103053717676),(451,16912425045),(454,119860459299015),(455,1053954476615459010),(462,13624737989),(467,16913350755),(471,10920981438528873594905),(472,25636249679),(475,14315177848892333588552),(476,131407344656581),(478,62129319632937),(487,1135039062929227944),(489,1657386792662081613),(491,1139547610023387317),(492,1612345298024849487),(496,8302034753246612496544),(499,14094366441084967092286),(500,1080978823360118984),(501,1080987069898670284),(502,1080987069898653896),(505,118210520432786),(506,16913268821),(528,1720507014756220990),(534,138552827388001),(536,136353804779641),(540,15033376853),(542,900819989153095734),(560,886420080894709274208111444020),(570,1612349146650951747),(572,3137899),(573,846777897163530409),(575,1720513610751074366),(579,788225053687054499),(580,106663500767381),(582,66524413337641),(583,3547447),(584,20871847992),(588,62129588052009),(589,1724931987556704281),(594,1947346557762028715567063146561542),(596,1013432526403297454),(600,1720491618371223636),(601,1053968769125048378),(603,1878054926186668087),(621,11275280441),(622,1612349146650714147),(623,1080973869248684057),(624,11363685296194319745077),(628,126456051843135),(656,1116992771199557683),(661,98966516719765),(675,277331515939561721611654660100),(676,11437233557519181594646),(677,69823399079013472785457310),(681,138554573168874),(682,16913187028),(688,13355951675504417628234),(692,1720507014755827806),(697,7748157799204035661956604951134214),(712,14228717689),(717,16913268948),(718,1080995317913739438),(728,237501088940082),(733,1153058409375244457),(747,3023169),(760,13208364209366475874383),(761,927837192025522216),(763,14351864145614343290884),(764,14315015698961427202052),(765,14499438098204019703812),(766,1769969080590188548),(767,14647012050793696116740),(768,1703885825068828578298268649308164),(769,14794631044877875544068),(770,1896077572711030825),(771,544994935116832809),(772,58830785069094),(773,11437526295343385591830),(774,3547457),(775,13208364209366475661353),(776,3252489),(777,1071983718397690025),(778,14499483139698522718212),(779,14610163604140780027908),(780,8191345281056015818932),(781,14942204997467551956996),(782,129660762420795607546544150),(783,14351918195407746891782),(784,138551887667225),(785,14610172612439680614406),(786,233103042428978),(787,231453774987314),(788,76171219015830337924849850),(789,235302065684530),(790,11806353089327276687385),(791,3252501),(792,4169446102448839639090),(793,3449113),(794,3514649),(795,3219739),(797,136905372786872),(798,3514711),(799,3514715),(800,3547451),(801,3350821),(802,120960574890179),(803,3252519),(804,242661032745497172557686931464),(805,175926021652497),(806,3449129),(807,19932323896),(808,3547433),(809,3186987),(810,3219755),(815,3416379),(817,16912425033),(818,3449141),(821,3547445),(822,495452588557713459),(824,3449143),(826,102266796671027),(827,3383611),(828,3416411),(830,229254751731762),(831,1035941175671111782),(836,3948067136624350658592),(837,3219787),(840,3187015),(842,16913072249),(843,2711877),(844,3318091),(846,113261375897624),(850,33249260510082084213694514),(851,103915929641106),(852,3449173),(853,93090424309049696622772249),(854,3383639),(855,900826588974825544),(856,544997684500004920),(858,1008919577906888800),(861,138551485546642),(862,72846340961481333518287016),(863,3137889),(864,3514721),(865,873798394140835894),(867,11806353090426049994777),(868,3449189),(869,9187518998432739565704),(871,34156213174254881468768297),(873,60480052191273),(874,9445746396615687774357),(877,3023211),(878,3416427),(880,3481963),(881,14899929111),(882,954869784503271508),(883,11363577188362316300313),(887,3481969),(888,963883581633183830),(890,12765570287955625025562),(891,1603340298128564265),(892,131955757547593),(893,169328750534697),(894,136904701452472),(895,828761848514101396),(896,24092983355),(899,3449209),(900,23891640325),(904,1008908583192756275),(905,16644833494),(906,15034138745),(907,3137905),(908,905298297328558149),(914,118488823913956090365214726),(915,93699942342810496584310834),(916,1040449724912943250),(917,72846304040971588737613878),(919,1071984270166581417),(921,9445818456959444811977),(922,11806461176817845182512),(924,968378385838825619),(925,14647124667723489001476),(927,136901614280841),(928,117111143170194),(930,136904701288617),(932,1067465274222354596),(934,1135034114590187606),(935,1630365194897940554),(937,486442639785631785),(939,12215189561),(940,495455339551440964),(941,117269973957713831009583108),(943,571993285771895304358878273672),(945,16644833480),(948,846777347407683748),(950,107605761446326966176481300),(952,441402797100351538),(954,138554572136555),(956,210013029621815),(959,195720318378052),(961,210019204644958),(964,846777347407716521),(966,14094393464879741386806),(968,14094393464880010543198),(970,140754199945385),(972,855785096552456355),(974,13245014476742516326422),(976,1035950523265114306),(978,170427993727014),(980,999920077985456275),(982,1135030265628278964),(984,98966986522773),(986,128656686538949),(988,10920801280799883427865),(989,569483248557709473859642834972),(990,1387141674270367780),(992,113262516822174),(994,9150409311109021220904),(996,1004407182790541471),(998,255045269800914178748614893609),(1104,138550546071589),(1105,968382784556253333),(1106,1860040527677186101),(1107,14462598659850004201478),(1108,1582191371073917402547305542893572),(1109,127008492937417),(1110,210014103363639),(1111,1947311891813782304172406491709446),(1112,195724143591522),(1113,3383607),(1114,116554742792265),(1115,4464575970687882510377),(1116,1724175665335251888982071854546948),(1117,1582216129875072045039775274549252),(1118,196825936879654),(1119,93695551328666912121307177),(1120,1396163716932059161),(1121,3481957),(1122,3984978655114875707442),(1123,11584834534455803854867),(1124,3481959),(1125,2941239),(1126,272379151208766884959312298022),(1127,210014103625807),(1128,3088741),(1129,1720513612228280423),(1130,131404995747998),(1131,1630365194897940522),(1132,102266795712570),(1133,25636356155),(1134,1603335349118509092),(1135,242662544862056434120058617881),(1136,1121523315238314150),(1137,136905372795105),(1138,1121496924677259414),(1139,116554340130821),(1140,1040449724912836774),(1141,131949516423253),(1142,14428987415),(1143,127008023060630),(1144,3088681),(1145,195719982514212),(1146,4464621033075992297528),(1147,210019204644974),(1148,3383679),(1149,3137913),(1150,544997684231520312),(1151,2924853),(1152,463908148974362665),(1153,31132348864501445294325780),(1154,136904768397481),(1155,824258248953872534),(1156,4464364296557258113044),(1157,210013231210558),(1158,8781695141206379913374),(1159,2548021),(1160,123709487833238),(1161,120960574922947),(1162,3800398606792762212393),(1163,3481897),(1164,1121500773102297238),(1165,4464607518428148195369),(1166,508966138702184496),(1167,126456320278591),(1168,25300811838),(1169,20737409086),(1170,25636233278),(1171,136902688022697),(1172,28253823032),(1173,3088705),(1174,544992184458739750),(1175,15705358435),(1176,25703686200),(1177,136905372377257),(1178,66526762221624),(1179,120960574922953),(1180,1040453574143320214),(1181,140754200436937),(1182,24092983358),(1183,842268249215500451),(1184,3416421),(1185,66527836225592),(1186,3416373),(1187,2629941),(1188,140754199961781),(1189,140754200436967),(1190,14462675234789779685392),(1191,1071984270166909129),(1192,8855491099960051826794),(1193,1071984270166646953),(1194,196820165517350),(1195,196819494158374),(1196,196819964190790),(1197,196820165517382),(1198,1603418372179566597),(1199,6973698017312745242760),(1200,210013633888335),(1201,1035941177416278213),(1202,23958765662),(1203,11363464596172743024660),(1204,25636356151),(1205,196819762864198),(1206,16712007737),(1207,77380144853461015077814432),(1208,113262516879511),(1209,16913186937),(1210,15034122361),(1211,1720428389808431159),(1212,2089281327771039405301756061679620),(1213,1139547060199948383),(1214,128655075131455),(1215,196819762864166),(1216,1085495069048692899),(1217,210014103650363),(1218,131952670105653),(1219,470968576149796767899684002923542193684484),(1220,1387175209643450404),(1221,1441184320042999840),(1222,7343049350197241128486661276581930),(1223,11437260579666835972118),(1224,206720266993785),(1225,11438116350465978826814),(1226,1603420021917040708),(1227,4058562950183015301158),(1228,195720251088973),(1229,13208332681418425950249),(1230,1396148323836420118),(1231,93694961019345754533543961),(1232,12986944728738600452121),(1233,13577312605488510935113),(1234,1121499673590669476),(1235,8855473100950074122326),(1236,231454446207012),(1237,93700385132288238238384187),(1238,2089303612203088261587729672962052),(1239,1044962120432017571),(1240,210013231210555),(1241,195720250826797),(1242,195720318378020),(1243,1071983718196240547),(1244,62129588174889),(1245,210014305083486),(1246,1657386792662171689),(1247,93700606277036640299704379),(1248,13245154092179591176217),(1249,1396146674501730326),(1250,11363464596172608708628),(1251,122060220588191),(1252,227055728476210),(1253,1414164371814653978),(1254,1612349146650828835),(1255,1044945627757215813),(1256,8560329686730864517286),(1257,138552290951326),(1258,1603340847884443689),(1259,3449191),(1260,93700606493217122753052731),(1261,14429184023),(1262,3137847),(1263,16912146517),(1264,441397847418904617),(1265,113261375897751),(1266,11363464596172608782377),(1267,111230030679463161708249146),(1268,14899929159),(1269,140754200436905),(1270,25703686197),(1271,4169243416274607185961),(1272,1396148323836420134),(1273,1396172513293557801),(1274,13208765029733311635497),(1275,1053958868487168084),(1276,1603343596931948585),(1277,1612349146651091017),(1278,25636487227),(1279,16912228425),(1280,1071984270166532259),(1281,25300811835),(1282,122608365813934),(1283,112712626946228),(1284,1053959967998795862),(1285,1040435979876753577),(1286,981901272838471763),(1287,123709488226502),(1288,9445746397716004716693),(1289,136902688047273),(1290,107214598815895),(1291,1720571884666208359),(1293,210013902397534),(1294,1720433888440623195),(1295,11363865418738669363250),(1296,11437233557518980358191),(1297,1071983719337238697),(1298,1391666167034847282),(1299,855785096552505513),(1300,1044962120365007014),(1301,633898146676459625114821296296),(1302,100066832883765),(1303,11806353090426788290585),(1304,837761893560393765),(1305,1720503715952541790),(1306,131403384914083),(1307,109963645616191),(1308,1044957722989633672),(1309,968391030960472212),(1310,11437260581316170539046),(1311,123159933796447),(1312,14094348423386178084960),(1313,51681006362665),(1314,170980971003954),(1315,210563054059570),(1316,3615985221895981555762),(1317,15034138836),(1318,1878054926186668085),(1319,138554572136551),(1320,139103254167648),(1321,140754200355017),(1322,139099496071208),(1323,136354475966584),(1324,15121510078609214046209153087049875460),(1325,14765695045),(1326,14765694997),(1327,98962556772404),(1328,131957100691567),(1329,139101643554888),(1330,3137857),(1331,3579060197556121673753),(1332,1612347497383387177),(1333,1035927976698961979),(1334,11363460092572981411860),(1335,228705801322558),(1336,1878059875398467634),(1337,16913268936),(1338,14630600794),(1339,1080990369439408224),(1340,210014305083454),(1341,11363739317399145783337),(1342,138553364889686),(1343,3137851),(1344,1085496718316462281),(1346,16913227882),(1347,4058725100662133604402),(1348,11843079942089057124372),(1349,139103322153108),(1350,33249076024624198285975602),(1351,136355146301539),(1352,1333096278779002897),(1353,98961751351348),(1354,15348659377334850609202),(1355,1080992568462663776),(1356,1053965465556934752),(1357,1071983719337238694),(1358,1085498367583903945),(1359,1080992565509873716),(1360,1080990366486618164),(1361,128654940856372),(1362,14698315828),(1363,544968544220520489),(1364,1117021365884354671),(1365,92364815802408),(1367,2580789),(1368,1333096279584350225),(1369,6369374840931900075437192479227932),(1370,117660227018810),(1371,1720503715951943774),(1372,128106796474565),(1373,1603343596932210761),(1375,9298199462871103709209),(1376,12080865429),(1377,117661167468602),(1378,1333096279584350215),(1379,1071983718196240559),(1380,11364230276286700634171),(1381,1441205211032363033),(1382,104575662488404121520398365),(1383,8486506694834220736662),(1384,202317723713553),(1385,486442641329258546),(1386,62129588387908),(1387,8633832893362184159272),(1388,14315105791298295660616),(1389,123709756711060),(1390,138551887585365),(1391,112163609436357),(1392,1049462422531268756),(1393,1085496718383702182),(1394,210013633863759),(1395,196825936912487),(1396,1153045214430625887),(1397,11363464596172608577555),(1398,77380144848943669944123561),(1399,1121500773102297254),(1400,229253677752355),(1401,14966595740),(1402,4169459615997306036265),(1403,7018411948854286449054533474811925),(1404,1053968768722395188),(1405,508967238213476393),(1406,123709488226505),(1407,170980635459634),(1408,8892375602350102462600),(1409,10805821589),(1410,117660831694999),(1411,16912228439),(1412,1121527164602491046),(1413,136904701313193),(1414,495452590168326182),(1415,123709890928812),(1416,100066162565269),(1417,1396146674501828646),(1418,13208364209366475989071),(1419,999917326991343765),(1420,136905372737737),(1421,12175256455500821782597),(1422,77380107905923623541080224),(1423,11437233557518980210713),(1424,66527835938872),(1425,199019188805674),(1426,9150431837357589463204),(1427,145655974592827369775372087065332959723524),(1428,13577312605487772540969),(1429,136905372786913),(1430,139101912670395),(1431,11806425167262480932889),(1432,1040435979876753583),(1433,1153045214430625948),(1434,12214804537),(1435,136902688039081),(1436,8781690628810659405990),(1437,855784546662473897),(1438,8523364145386782736542),(1439,1040435979809628329),(1440,1076489519061254295),(1441,4169459615447818510372),(1442,16913186913),(1443,1071983719337189542),(1444,13422764117),(1445,8228216240208503824550),(1446,1157548814259364036),(1447,954862088324022309),(1448,99517682000020),(1449,1153045213423902880),(1450,9445818463006825767088),(1451,77379849651506592546889925),(1452,74962256307204769859534900),(1453,13135135740449333624900),(1454,210023633829982),(1456,136351656640575),(1457,486440441366429732),(1459,14130714920549884436505),(1461,14094393462683537686590),(1462,138553499238495),(1464,102261091639354),(1465,13893099706),(1468,72543814155991266615795774),(1469,96722552080352823563042878),(1471,112163609419939),(1472,1135030263883399336),(1473,1135044011402985656),(1478,138554573144173),(1481,74962256307206961366515768),(1483,968387181260587166),(1484,136353804779640),(1485,16913186889),(1486,16913187016),(1491,138554170458223),(1496,128657894473834),(1498,837768498012176421),(1500,1720433888440598590),(1502,1080990366889271354),(1506,197369518678078),(1507,25233924151),(1512,128655343566911),(1514,16912957503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438096 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218a000c5c50001 0x14ec40a469396f2 0x201c57d883e9433 0x3dc40d4a838fde) (w 0x42df40f78fd2 0x2af64ce87ec955b 0x1c6a5afc2a70b7d 0x2d961f788db149a)) (q (w 0x19cc46489e909e1 0x20c440189f302fa 0x134442282a70556 0x21144338bd501ee) (w 0x224c4458a4b155a 0xa9c15583ce81ef 0x169c2a68582955b 0x1e403b806d0b52))) (q (q (w 0x1314087819b0286 0x1b62f783e5099a 0x50a0cdc4290fa9 0xa1c4cf454d824e) (w 0x1b42e04b698486 0x1b643a8add0bde 0x293440d8aad0b7d 0x403688d30e36)) (q (w 0x224c268884501ee 0x1b6433887507de 0x2274527870112b5 0x211400088e30b83) (w 0x1b420c83451126 0xa1c3e8406d81ee 0x232c53440f784fa 0x93c45286608e03)))) (q (q (q (w 0x232e2f485b8914b 0x1062349c2f10d25 0x19f21a7c41b069e 0x29fc4e54a69925e) (w 0x16e253fc2f113fa 0x17140364aad8bd6 0xc56116831480db 0xc6604180850631)) (q (w 0x44a029c1f500a5 0xe4c58d4113880a 0x10c62d9843083eb 0x152a05dc3930175) (w 0xd4c3af43938332 0xd0e14883428a97 0x9ba392c0850e49 0x144c465475f80da))) (q (q (w 0x1b9c37d87ce95bb 0x1bea58dc2c5047a 0x57c3004b6f928e 0x180613e87bd049e) (w 0x34008800f0d5d 0x1bec48789f28d5f 0x219c5b288748f7b 0x1d7e2e2875f0926)) (q (w 0x1d7c41b819b1069 0x171426888928337 0x90c524419b8336 0x243e2e288668ebf) (w 0x25241f7875f1061 0x243c03684930bde 0x163c2a1803e9493 0x1a8411589bd16cb))))) (q (q (q (q (w 0xd2449385fb1006 0x227452785c10696 0x9143aa878f10ae 0x189c3778425048e) (w 0x292446d871d0e3e 0xfbc03684930976 0x171443a84d1121e 0x2112124c249154a)) (q (w 0xa14589434b8b8a 0x926124834a921f 0x20c21a4c34908e9 0xd2e44988030da6) (w 0x1fca23aca610bc9 0xcfc44e46d3811e 0xd2e5d3834a867f 0xe601b803904ed))) (q (q (w 0x13a423a8a1b12f9 0x9f44c7447588ea 0x263e50c881689d3 0xa1613e82850fd5) (w 0x286644782170ff5 0x289a4b5cbc512d5 0x28644464a27860a 0x1c7c4eb86ef12b2)) (q (w 0x11d653084750e3a 0x206c44e8afb1005 0x11143ea4a499132 0x2462552c83b1066) (w 0x1b9a48cc8e50f82 0x21743ef8811058a 0xbd41334b759076 0x27664ec884096ef)))) (q (q (q (w 0xdec1bc839f07d5 0x22d621b88b486f3 0x22d4423843b0fad 0x1f7a5bcc84d116b) (w 0x2de65bc88b5087e 0x16a42cf82150469 0x17342e287ac842b 0x200c4f988308f5b)) (q (w 0x27cc3fc4b7d908a 0x1e0a5c2c83b104e 0x166a5c3cb7d13ba 0xa043554b898b8a) (w 0x5d60ba8a348503 0x1d2c3c287bf1175 0x1efe4fb885e8e97 0x92208cc1190625))) (q (q (w 0x66e5c485cd0336 0x1fa2124c1ed0b51 0x22ee4338857087e 0x2274401808f1131) (w 0x2e3e26c85309717 0x66c25385cd00d9 0xf1427d406d9712 0x87427d419b878e)) (q (w 0x156c430421d89fe 0x2e262fa85b8878b 0x1062211c42310dd 0x11e42ef4b9186ba) (w 0x14ec26984798a5e 0x235427e4b958ab6 0xba23e0c21d0f82 0xdac26342e980ba)))))) (q (q (q (q (q (w 0x235617a8b8a86d7 0x2e7e429855b10a1 0x218a46ac8d51061 0x10fc42943c5878a) (w 0xf3427d4ba18fca 0x1e9440d43c98792 0x2e9617a88309747 0x13a24c0c981001d)) (q (w 0x89c37f4ba98ce2 0xaa44e88a0a844f 0xd7c10e4a0b8322 0x1cbe2be872e86bf) (w 0xa2c064879d1335 0x16e23cec34702fa 0x11144274bab8a2e 0x2ebe564883c975b))) (q (q (w 0x1f5a169c2ab05a5 0x10bc4114bb38856 0x1f845d68882976f 0x2eee217886e975b) (w 0x20225dfc2910f9d 0x2f0640887d1088a 0x200c42289ef1035 0x2f0e09f831293df)) (q (w 0x200a5e2c18f0a01 0x215a5e4c81b0c0e 0x23441414bcb8886 0xccc34b81f491a3) (w 0x1a5e36e8b8e83eb 0x226444e85611125 0x2f3e4ac8892979b 0x2f12029c05303e5)))) (q (q (q (w 0x143439741f38a1e 0x2f1616386148e5f 0x2f4e41d82ed104d 0x16225ebc32f10a9) (w 0x1f6229ec2290a7a 0x2f6642e880b145e 0x10625edca6b16f5 0x14342dd4bdd8796)) (q (w 0x10f621e88208b77 0x1f9a00cc0110031 0x1b2455d4bdf850e 0x2f5e5eb886497c3) (w 0xfc0b486430d45 0x190e2ad874e82d3 0xa6c12080a704a1 0xfc41f788688537))) (q (q (w 0x26f438b89fc97c7 0x282e2868a0a97cb 0x103e0038339081d 0x17e24e7c345139d) (w 0x94c12085f705a2 0x2f9e4a2867d15e2 0x2204445846710cd 0x2fae0c888e897d3)) (q (w 0x2ce23adc5430eb5 0x12d451c83cd036a 0x22ac04e80cd015e 0x1072057c72911de) (w 0x27400a841b0f42 0xcf2066c40b0e82 0x34c20480150916 0x258c20c47a19622))))) (q (q (q (q (w 0x2ce63d08079026a 0x2ce4567cacf0835 0xaac1548bed819a 0x2eac2dc85bd0a1a) (w 0x28be5328a2e97df 0x220c409883d0bc6 0x2f4458645e3923e 0x178c3f04bd18c12)) (q (w 0x5dc2e18a6117a2 0x5c2e38173037a 0x17402d833d046e 0x178e06780430172) (w 0x1ec2f185d30811 0x17ac56e8493096a 0x2ce40688bef0b6e 0x145c2e2850d159e))) (q (q (w 0x122c05c84088bc7 0x178c20c8ab900ba 0x14345678b39019e 0x171c18645e38a2e) (w 0x258c01d807b0f32 0x1ec5024bd1864a 0x171c01c84b50f32 0x28161d2833700de)) (q (w 0x2814003847b00c1 0x10642f58409016e 0x2b3c06780d117a2 0x2fbc28b85b70a1a) (w 0xdf42ec847a940b 0x2b3c59c85e3140a 0x14345f785b70a2e 0x17642e984068bb3)))) (q (q (q (w 0xbd427445d997de 0x20722f1c811104e 0x281640287d31596 0x19c430685e316ee) (w 0x298447b871d0e46 0x2b742e185c70cea 0xaa413d8bef0bd6 0x2fc2ec89050b7e)) (q (w 0x2ce609a8b108bc7 0x20f2502ca05104d 0x2f6a5e8c84112b6 0x275c3068bd109da) (w 0x1e0c530871d0e46 0x124c2e1892f0b8e 0x178c20e841b068a 0xaa45f785eb15ba))) (q (q (w 0x178e2ec89050b7e 0x262e1628a891315 0x17c05c801302e5 0x28a419e4a8980ba) (w 0x1e820d7c1af1512 0x1e8620e8419026a 0x19c43068b131409 0x19d42b4871d0e46)) (q (w 0x6fc0bb85c70b86 0x124c25a8077046e 0x17402f80b90f52 0x1e84192835d067a) (w 0x101c20485c5035e 0x10c13d890515ba 0xaa42f585e3015e 0x2be2ec8bef0b7e))))))) (q (q (q (q (q (q (w 0x19c43c189db16ed 0x6be34088f90d0a 0x2be5f785d3015d 0x1a042e9c8f916b9) (w 0x19c438e8b5c8bb3 0x88c0df81771626 0xbd4128831702b2 0x1fa441881410476)) (q (w 0x17645e080431116 0x2bc2df827b014a 0x17642e986608bb3 0x17419e45d3815e) (w 0x2743a080b9064a 0x174c24984190836 0x34c09a84188173 0xcf400a83251476))) (q (q (w 0x174e204840b0746 0x6bc56540b98172 0x1fa4418881b108a 0x125441241af9116) (w 0x2ea438e45d9904e 0x17722f1c96905ea 0x8ec4c547a9949e 0x258c03c8b109317)) (q (w 0x2f8c5064a05959e 0x28a617a8824941b 0x23da51dc3e30429 0x236256ec6710e3a) (w 0x2f8c42c48d985e2 0x2de442e4859941a 0x10345bf800a90bb 0x154406e854f016e)))) (q (q (q (w 0x1f72005c5e90bb6 0x1882206c869085e 0x27411347298e52 0x2da441d409d8dfe) (w 0x25a2113c8270fbe 0x125444046bf8d7e 0x2d761648bc4941b 0x176a5bbc4451095)) (q (w 0x1a9e2418a8b0d4e 0x1314266810f0285 0x87409a841c821f 0x4d410e44cd8792) (w 0xf0c1bd421d882e 0x2dc54543c386f2 0x12041f04b7f81ba 0x222c3948b4487c3))) (q (q (w 0xab2394c7e91656 0x222a394c729016a 0x2ea64a58b450bde 0x20c440d823b035d) (w 0x178c05f8abe835f 0x222c0d785cd141a 0x206c13d87e911c6 0x20c428287290556)) (q (w 0x2fc24985e2957f 0x238c05c88ef1156 0x20c4155881b1752 0x1afc4d048e38a0a) (w 0x22ac365849307a2 0x1af420583a3067a 0x20c44718abf0082 0x2d142df87e908ca))))) (q (q (q (q (w 0x232445e43d19116 0x2df424986730832 0x200c418817d170e 0x2d14449834b0b96) (w 0x2a14440434b9116 0x19c438e8151041e 0x20c444582f51746 0x11a41bf84588d7b)) (q (w 0x18e4311861701d6 0x1cec06282cf05a2 0x178c06b8679012e 0x28340a88a950cfa) (w 0x1f2c3c787551102 0x173411d827d05ea 0xac435e81810306 0x222c3f48b45035e))) (q (q (w 0x1344418881b04fa 0x16fc28985f4812f 0x16e447185f4818b 0x25c4498b0b0a1a) (w 0xaac4998b82812f 0x294c5394097812e 0x1ca420440d78bea 0x35c282863b07a2)) (q (w 0x25e2cd80970696 0x2e5a062c0c50b79 0xfcc37840d7801e 0x44006869d086a) (w 0x2c02075c327001e 0x10a434e41838a22 0x3437280d70de2 0x17ca06bc00f0022)))) (q (q (q (w 0x19fc2df8517077a 0x1b0a0d7c0eb0dfa 0x3c00681af0072 0x2d5c20340398022) (w 0x10bc34e41af8906 0x1bc425c81af0d6a 0x16e44f1803b083a 0x1714008800f001a)) (q (w 0x3435d80d701d6 0x274a06bc011001e 0x35c2db8379155a 0x3401d80350072) (w 0x1614075800f0022 0x1bc4219869c8073 0x44007800d07e6 0x1ad201cc0390d5e))) (q (q (w 0x10cc21786af0306 0xfcc378803b006a 0x34007801101d6 0x3634e80390032) (w 0x19a2007c23d1229 0x30c0538aeb0136 0x4611e83f701d2 0x265c38e85ad0111)) (q (w 0x8da00cc17d0bbe 0x15c4277403583de 0x9042ff89790c46 0xde201cc5ad047e) (w 0x142c455803b9472 0x1c4006408986ae 0x1022038c07500e6 0x10fc419407386fa)))))) (q (q (q (q (q (w 0x29e37d87f680eb 0xb141268b1b169d 0x10fc3e940d78496 0x95400540eb903e) (w 0x120c54585bd0017 0x16e428880eb1042 0xcac48140eb8bd6 0x120c5458407014a)) (q (w 0xfdc352418382ca 0x14142868984835f 0x177410685e083df 0xc42a48766841b) (w 0x1b545994237805e 0x258c00a8740859f 0x276c4ce432786c2 0xde659a89288697))) (q (q (w 0x22cc1a5c34b0ef1 0x2cd4248437f91f2 0x13fc0bb899687a3 0x2dc03043f38aae) (w 0x10a620384090672 0x124641b82431045 0x13fe2bc85770019 0x152638188f90f21)) (q (w 0x21522bcc55b1135 0x16443f38865087e 0x15ec2be800c8b23 0x133626684188af7) (w 0x1f8a2f1c97514ad 0x2f742bf45f38ab6 0x10222bfca350b3a 0x131a2cec0b7090a)))) (q (q (q (w 0x19a6257841b024e 0x10c45cc467f801a 0x107410e84188863 0x74c16a82c08d3b) (w 0x12b434e41d380be 0x1abe1ad82d58832 0x1ad60ca8a3509f9 0x6540ec857d0441)) (q (w 0x10d44384195801a 0xcd41ba41d98fca 0xe3429b437586a2 0xbf42ef46bb8b92) (w 0x4cc0ce42fd8ae2 0x676153833b00ee 0xa0235ec7a91125 0x2c2444142818476))) (q (q (w 0x9942ab855d02ee 0xbd447c88b30bbe 0x1b0e2ae80268d7f 0x247446b898703f5) (w 0x195c34d83890a76 0x2b4404c83b30bfe 0x1b7437786f508aa 0x53438d871f0cf2)) (q (w 0x256c313828d0bba 0x275c1f889550aba 0x134419683310046 0x1041e184fa8133) (w 0x2de20a6c50b06ae 0x2bfc51e43899276 0x17c42c343c38486 0x49c13c455f8abe))))) (q (q (q (q (w 0x16bc5f341278252 0x59c1288399065a 0x25044a289d509ce 0x4a6148816509a2) (w 0x4ae267812b0989 0x16fc2de85110be9 0x101c3da846282cf 0x17c624e85e6865b)) (q (w 0x1fcc410812f121d 0x1a6e2e189f68caf 0x1b1a01dc03b0831 0x1b1e17889b114ca) (w 0x2ae2092c4830249 0x26a437646e596a6 0x1ca62698b428de3 0x1a6403484a30175))) (q (q (w 0x1a661da81cd0cb2 0x1ca40b1815d0399 0x1d3c1c188a70caa 0x26f437586dd11ae) (w 0xbe43b2879b0a76 0x57657d808f05ee 0x201c0ae85cd101d 0xf3434e415d95f6)) (q (w 0x58e28583571156 0x73640289e50fd9 0x73445f824f0fd5 0x21e20e6c675175e) (w 0x2ee232ac86d093a 0x54443d469d85f6 0xda394c82b110a 0x28c03840378196)))) (q (q (q (w 0x32e17888388147 0x1f8412185670d49 0x1f543ed87e30fae 0x203c1f8880a8d4b) (w 0x1bec4a38aca8e83 0x1f7421f885a8f23 0x28bc4b447a99096 0x21ac3ed880d1046)) (q (w 0x1fb245ec8d9106e 0x202a471c8051486 0x20d43f9885f001e 0x1fc4007884e9207) (w 0x21b2487c8091066 0x20dc40687f5001e 0x243c2128902922b 0x171442c89150a22))) (q (q (w 0x171c46585130a0a 0x134433a862490b3 0x29c41c49299192 0x251449483f7101e) (w 0x120c52e40a78da2 0x198424787f9039a 0xb144e485b10856 0x1fac1fb82ed050a)) (q (w 0x19d44cd87f70fde 0x171c053834709a2 0x144c28285c510b2 0xfdc00740a79196) (w 0x20143f6881d104a 0x232c2e28513014e 0x170c49740a78b8e 0x2ebc1fb86611392)))))))) (q (q (q (q (q (q (q (w 0x171428980a710f2 0x171c33a88cb0a0a 0x1fd43de886c814f 0x29c41b880d1046) (w 0x171c46585050a26 0x86c1fb8a44814f 0x29c424884b109e 0x141428985c70cea)) (q (w 0x29e2e288cb0a22 0x207c427834314c5 0x23ca0e6c8090fe2 0x266c0b281a906d2) (w 0x19bc4a084d102fa 0xd0e33988c9122e 0xbd42f3856714a9 0x1c7446585130686))) (q (q (w 0x171c40e43438ce2 0x7341a187ed0df6 0x232c28985050a22 0x2be20e6c66f128a) (w 0x23240e684610b86 0x232c28285130ce6 0x171c40341cd89a2 0x144c3f5880513e6)) (q (w 0x2b9c20e43439196 0x1ff434e871d13ae 0x2fc2e387ef0b86 0x144c17a84e9117e) (w 0x28b4053823b1196 0x2072053c8cb0a26 0x144c05385c711c6 0x29e0e683431196)))) (q (q (q (w 0x1fec2e38a431079 0x144c28280a71026 0x10cc3ee40a79196 0x21e20e6c3f71096) (w 0x1fdc3ee88250f3a 0x16bc2d583f71096 0x183c2e18a088687 0x20dc4f986731192)) (q (w 0xda641187f510da 0x1e8409a8b110815 0x1fda230c419083a 0x1c744cd80d902a2) (w 0x36633986711192 0x22fc3d0c96b0ff9 0x23642d785ab01b2 0x120c0058a8a8f7b))) (q (q (w 0x2eb2005c8cb0a22 0x25ac41547bd8f7a 0xd1400587bd1052 0x23642de827b08c2) (w 0xd0c1b48bed0b86 0x144c2d585c70b8a 0x17a446585110a0a 0x60c222886a8687)) (q (w 0x1fd443687db101a 0x9ec0e685af1092 0x144428285130b7a 0x25242f485c51196) (w 0x28aa0c1c5e90686 0xf2c1df805f0a9e 0x7361938ab900f6 0x28cc4038a3105c9))))) (q (q (q (q (w 0x9ec2d785ab0152 0x73420c84930b86 0x252406685c70b7a 0x232c28985050a22) (w 0xb961a181830bd2 0x2a2c3538b0312dd 0x34417283278906 0x25240668acf019e)) (q (w 0x232c28885050306 0x1f720c1c5e90686 0x1fca172c7d907e2 0x211a1a1c7f707e2) (w 0x217a1e5c84b07e2 0x272a2a7c87907e2 0x1bdc29f84dd14b2 0x27dc46188c90cee))) (q (q (w 0x170c333866110c2 0x20d406b82f10ea6 0x1dcc42d83fd0b8e 0x16bc2d5873d0f56) (w 0xb9414b85050a9e 0x144c2e281830686 0x23fc35546779196 0xa5c0b2867711ba)) (q (w 0x144c1a185af0b56 0xb9446585110796 0x1d02172c5c50306 0x60c2f482e51292) (w 0x1a6c30742e58b8a 0x16ac32b86731192 0x144c41083430b5e 0x14142e281830a9e)))) (q (q (q (w 0x1ea2172c2e51196 0x232c28885c50306 0x1f520c1c2e507e2 0x2a4c21f800f0b8e) (w 0x10fc3e742e58306 0xb96465851305ca 0xb941a1c43f0fc1 0xd0a172c8cb0a0a)) (q (w 0x17a41c4434389a2 0x1f343ea43898802 0x9ec21f87e10f9e 0xd0c1c480eb0b7a) (w 0x141428985e911b2 0xb942e381831196 0x3ae17285e91292 0x243c4a487cd103d))) (q (q (w 0x17a42e38833146e 0x141442784d10306 0x3ac3f887d7053a 0x3ae46585130a22) (w 0x5f4172c03d0c91 0x1f7424e87da8687 0x594053827f0686 0x134433a81830b8a)) (q (w 0x232c282851117da 0x1f443ce880c8687 0x2fb426886750686 0xd0e46585110a0a) (w 0x32413f8aff04d1 0xd0c42488090fae 0x134433a818302fa 0x232c282851117da)))))) (q (q (q (q (q (w 0x9a655587f48193 0x2fb428980c90fe2 0x32646585050a22 0x207c41184330fa5) (w 0x14442828bed0192 0xa5c17240c99196 0x1f644058b4f025e 0x134406488470fe6)) (q (w 0x60c46585110a26 0x29a064c67501d6 0x32442f8bed0caa 0x171446585110a0a) (w 0xf0a053c5c701d6 0x4bc268828b036e 0x1fcc41087d9106a 0x3ac0c188cb0a26))) (q (q (w 0x1c7c0a840c98b8e 0x266c51e88c91072 0x3645c287a102fa 0x236413d800b068a) (w 0x144428985bd08c2 0x170c49785c70b8a 0x14142f480a70192 0x10cc24840d99196)) (q (w 0x24bc4cd86d114d2 0x20dc17d83c2825f 0x1a94145812f068e 0x364134817d125e) (w 0x170c0c185110a26 0x3662e388cb0a0a 0x86c3f8870110a1 0x171c288851301b2)))) (q (q (q (w 0x36646585050b86 0x25ac1b4834508c1 0x207c3e9882b0866 0x170c49788d901b2) (w 0x144428285130192 0x220a064c5c71196 0x213c2de800b088a 0x3ac42f87e10a22)) (q (w 0x232c28285e9014e 0x2524487400b8192 0x144428285130bd2 0x29e00581831196) (w 0x3262f489490015 0x10cc3e7800f0fa1 0x60c05380c9122a 0x36646585130a0a))) (q (q (w 0x135c2fe82250385 0x16c400881a90f72 0x19ac162823d122e 0xf40b282970cce) (w 0x1fec3f08ac91026 0x245406c87470f02 0x60c46585050a26 0x29c064800b04c6)) (q (w 0x21e4007880e8023 0x144c06480110fee 0x60c2e288cb0a0a 0x462e380a7156a) (w 0x2a4259896509cd 0x18240d186c6807b 0x5943e888151022 0x1fba01ec03d176a))))) (q (q (q (q (w 0xf601e80a78152 0x326407800f1071 0x29c064892f0079 0x73420c83270926) (w 0x2b3c06780d10b86 0x144c48180cd0656 0x171446585110a0a 0x2c00880eb0306)) (q (w 0x220a01ec5c70bd2 0x2b2c06780d1064e 0x25140668683159e 0x1f8441e8ac91026) (w 0x144c2e3803d10be 0x3ac46585110a0a 0x25242f4800b0022 0x2c9a005c00b0bd2))) (q (q (w 0x62c47440118706 0x29e45a885c807b 0x326149829d0fd5 0x3260648bbf0fa1) (w 0x205a06cc9ef1139 0x224a075c815011e 0x1d43ea412f91a6 0xbd400c4183906a)) (q (w 0x6627587eb1542 0x4440f8825905c1 0x6de1ad84fa8347 0x1fc20e1c43b1075) (w 0x29e40ed41cd811e 0x86e349884083b7 0x264a112c74500d9 0x22ea134c71d0ce2)))) (q (q (q (w 0x1b43d684a71156 0x1552112c5c5044a 0x253a112c2250b8a 0x63c584416382c6) (w 0xf24255835e84ff 0x2b041ce84630952 0x25c56d80f308e6 0x2c2c15485c50e8a)) (q (w 0x1862170c2250a1a 0x143405c84a708e6 0x2e658582a90e8a 0x89405c827f05c1) (w 0xf6c1ee85f48173 0xd5428081b506f6 0xb862e28096836b 0xb8423984ab0659))) (q (q (w 0x62c1a8807101e2 0x6d400684fd09f6 0x14342dc80b904fe 0x89458582a90b8a) (w 0x236413485688173 0x118c2e68493094e 0x11cc2f78ac10772 0x17143a28adb01e6)) (q (w 0x14342dc8b0b0552 0x171404b80b9044a 0x201205ccb0b0552 0x3c607b87d30526) (w 0x2f342c383d503e9 0x275c36e86ed01ef 0xd144ad87590da2 0x112c249808b0832))))))) (q (q (q (q (q (q (w 0x224c5d388990802 0x3da045c5c5113a 0x275c36e86ef0abe 0x2b5438e871b0e3e) (w 0x224c5d38899156e 0x22c5b640f7913a 0x1714200844b01ee 0x129c48286188117)) (q (w 0x104c56940f788e6 0x2e9c4498ad50eb2 0x2e344978899113a 0x2e34497808a836b) (w 0x2e22045c5c51116 0x6d443a41f58b8a 0x7d407980f70656 0xaa440d88310476))) (q (q (w 0x89405c85bf0556 0x3cc04540f78b8a 0x17142a980f700de 0x220a045c0b9044a) (w 0xffc56640b99532 0x17dc02881fb092e 0x1a3434786530c3e 0x6d60578b8881ef)) (q (w 0x58a0fac5c90115 0x4dc3e041638a16 0xd5c1f9894e83f7 0xfc443142258a16) (w 0x1ce43cc807084d3 0x2df44ee812e84ff 0x8ac363412f9126 0x21e43fd87e11106)))) (q (q (q (w 0x2ef2170c88f107a 0x21d2172c5dd11b6 0x283435e43278866 0x293c5d285de865b) (w 0x35600980d48687 0x3d2069c01301a5 0x5407a40138026 0x33e0678070802b)) (q (w 0x1c2077c0ef00e1 0x120c1014071816a 0x3d6121899e816b 0x262a101c71116e9) (w 0x1344367434784fa 0xd7e268855e86a3 0x283a1b4cbdb1079 0x28a1c4c3e9077e))) (q (q (w 0xb5201bc03701de 0x6c2ee40ef86ae 0x177a16ac493082e 0xee62b2839d85ee) (w 0xd5c01d84c30831 0xee52986cb0a16 0x187a1dfc9270082 0xb921ddc3bb0402)) (q (w 0xf0450843c3892a 0x20721e4c3e900f2 0x1fbc5418351054e 0xd4641f85590a76) (w 0x21021eacb711069 0x249c58c87ef077a 0x145c5568844877b 0x27243308281176a))))) (q (q (q (q (w 0x20cc1de88070cea 0x134413181c3087e 0x20f441a883907e2 0x20ca0e1c7d500da) (w 0x10ec41d843f1632 0x150c4574281906a 0x8ac4de84a30b1e 0xa0442082e50aba)) (q (w 0x1bac38d817b15ca 0x2cdc3f781290da2 0x20e439b87a30ed6 0x70c40e806d107a) (w 0x2b421d843f1066 0x4a63ea8835100e 0x20ec09483d71089 0x20743ea88350876))) (q (q (w 0x145c56141298386 0x4a441e8351015e 0x16e42de85c31082 0x170c41f41c38bd6) (w 0x2bc4f3853b0503 0x15743ea842f106e 0x1bbc41d88451082 0x20ec09483c30e3e)) (q (w 0x4a641e88450386 0x20e20e1c42f106d 0x4a642281290b8a 0x21121a8c2a90189) (w 0x4a609483bd8016 0xd8a1e1c0bf0829 0x2240e1436386ae 0x161409481a10082)))) (q (q (q (w 0x21020e1c83b0faa 0xe7c1c443bd877a 0xf6e203859d1666 0x55a1f4c5eb1089) (w 0x2c3c2e7816d03aa 0xfa455243f381e6 0x4a415389490dfa 0x2a941f485bc8827)) (q (w 0x2a921f4c1290dfa 0x161421788370112 0xef43ea883b0252 0x20fa1dec3e90e7e) (w 0x104c2e188d9011e 0x21041f482ab0fde 0x211409483bd1656 0x142c55681c2877b))) (q (q (w 0x2c42083af1066 0x211432887d50252 0x21044fc82808387 0x70c36688450016) (w 0x2ed43f783bd100e 0x10bc41d41c3877a 0x1f540578837155a 0x70e09481c30a1a)) (q (w 0x2112140c4931155 0x1d441a41c38386 0xf5203ac7d50386 0x294a0e1c83b0386) (w 0x1d40e183af8bd6 0x15a03ac8450252 0x274413940578946 0x25842b78b148253)))))) (q (q (q (q (q (w 0x28409680148387 0x540968012802b 0x5627f85a28027 0x1022050c0a900e9) (w 0xf741bd412d8902 0x14240c88500877b 0x12b4257800c87ab 0xfa61f28aec87bb)) (q (w 0x2cca209c06f01e5 0x124602e83e30746 0x28145678b390831 0x46224bc409080e) (w 0x12bc4e3411985f2 0x13ee38b80268953 0x14344a944fd937a 0x157e21f880a8a9f))) (q (q (w 0xcac2e589b91029 0x207a2b2c807080e 0x8f40d7456f896e 0x1ffc007888e835f) (w 0x17a61fb88de801f 0x27a10fc21f12e1 0x6204fc86f134e 0x664098805050a)) (q (w 0x2e2a30cc5cb1719 0x153426346498b96 0x173a2a6c59d0836 0x2d8a0cac309032a) (w 0x2e34110815905d6 0x6542e581d704ea 0x143427a84f90472 0x105c1b0800d1232)))) (q (q (q (w 0x153424984ad095e 0xe94204841300e2 0xc9402f8481073e 0x6562f5832b1572) (w 0x13e403881d307e5 0x75e58785eb06b6 0x29841438add1339 0x1f429b42219062)) (q (w 0x6f41108581006a 0x5bc00b8075033e 0x14743f4836105a6 0x1e403b830b03ae) (w 0x17ac2db8043162e 0x106c00980bf161e 0x3cc240838d0b3a 0x6340c48358806b))) (q (q (w 0xfca03cc47b12be 0x340eb8071060a 0x14745c8835b09f2 0x4c01a84a900f2) (w 0x3cc203841b161e 0x16dc0ca8b4d0816 0xd62f5859d0086 0x245c42b81ab1005)) (q (w 0x1fa4418826b0ce6 0x23641f98177113a 0x1c458b830b03a6 0xcf405f80130816) (w 0x13042408b0f0836 0x2d7c2f5859d08e6 0x1abc48285bf04f6 0xe7c35a867e8027))))) (q (q (q (q (w 0x102419e825700e2 0x1abc1ae8013080e 0x2352009c0350b7e 0x172c5af85eb120a) (w 0x2d7c4828013025e 0x33a009c5eb006a 0x5bc0b58061066e 0x63459d8213037a)) (q (w 0x2cc410f8502806b 0x2d7c01a851d0332 0x342048b11054e 0x12b425784c1169a) (w 0x10c0098419083a 0xcf420540138b3a 0x12bc01acb11142a 0xfca03cc419083a))) (q (q (w 0x102c0388257127e 0x1e455c835b09f2 0x120458784830a3a 0x16f41ed89490556) (w 0xab2009c0130b72 0x16e400980cd0a1a 0x8ec3c640f38b7a 0x205a097c16504a2)) (q (w 0x23e4335812f0aca 0x4be14186c50d9a 0x2e340978ad70ffd 0x22745918898825f) (w 0xac42e5812e832b 0x44c1a08ab8825f 0x362079c5b901e6 0x1b9420340d98906)))) (q (q (q (w 0x9e4175830501b2 0x13e458e800d082e 0x12a428e8b0306ba 0x4c57080f30552) (w 0x3662de827b0b72 0x2c0c2678b530711 0x228a079c4070812 0xb520cfc0550f62)) (q (w 0xcac563857d051e 0x1214241819f0816 0xaa4138851d01e6 0x10742dc85bd0026) (w 0x106425784ad001a 0x2c4409640f381b2 0x107425780f300f2 0x292206cc0d90832))) (q (q (w 0x147456385570afa 0x93c4a3831081e7 0x8f416282f10526 0x206c3f480750446) (w 0x3cc513818d037a 0x3ce05280430b6e 0x26e4096c5cb1131 0xaa444e8803029e)) (q (w 0x5c0b980f30b7e 0x16c0068b11067a 0x67c25684af00ba 0x3642f58419083a) (w 0x4c20484070656 0x9e42db81fa81e7 0x67e256839304ee 0x294203832b025d))))))))) (q (q (q (q (q (q (q (q (w 0x17ac0cf814f0812 0x32420d84931222 0x1ec42448acf01b2 0x1024009833d00ba) (w 0x4be20380f3064a 0x1c743328a6d1035 0xb0403a86750ad2 0x3c40df80db00fa)) (q (w 0x1434505872f031e 0x24442498b3d025e 0x1ec4244841b159e 0x17402f8a8905d2) (w 0x2b040798325067a 0x10c2038409014a 0x1f600980d90bd6 0x10642958adf0815))) (q (q (w 0x130424084850836 0x1f600980d900fa 0x250a06cc3790e39 0x254a06dc5630942) (w 0x165428040f38a1e 0x23bc1ab837b04e2 0x1f42198870825f 0x187c18188ce831f)) (q (w 0xcbc3bf419f80ae 0x298457d888c8357 0xf5c40985c3111e 0x224a0e9cb370ff6) (w 0x104c2df41d7949e 0x8862858a6083f7 0x1f3a111c4450fb9 0x226211cc7f1088a)))) (q (q (q (w 0x111454b42518eea 0x225422285f284af 0x2142110c22110a2 0x792138c7e3087e) (w 0x156c13841e5818e 0x298428583c51742 0x21f42ad887a84e3 0xa0e2e3895084eb)) (q (w 0x19c43f180f51055 0x236c54f871d1292 0x12742e380751486 0x1f42de886f04f6) (w 0x142c11088850bd6 0x9c412885c504ea 0x3d6530850d0ffa 0x1f942858257173d))) (q (q (w 0x63c53080f50ab6 0x2e7c07a855b0fca 0x3d61388a610a16 0x155c15e8437173d) (w 0x3d45308aad152e 0x2ab454b8423078a 0x63e2ad80f5078a 0x21bc59781b50ff9)) (q (w 0x25f4391842f0c1a 0x156c5d842218e52 0x9440448bba84a3 0x2ab454b85f30082) (w 0x153c07a855b14c2 0x2ab454b85f30442 0x3d42ab85c5031e 0x156c44c855b14c2))))) (q (q (q (q (w 0x63e24d89b08113 0x214c43881b50299 0x10ec222842f078a 0x298407a8aad152e) (w 0x226044889d0fca 0x3d643b842b1095 0x1d20a6cb071115 0x17d452942218b8e)) (q (w 0x31c06188a884a3 0x664c280188187 0x1faa12bc4fb0b1d 0x170c17882c501d6) (w 0x1fac30682ca84e3 0xbc44fe89850e46 0x3a138c55d04e2 0x3e43e881704d2))) (q (q (w 0x9ec00c827103a5 0x16e42858075001e 0x4441b8400f9632 0x120c2ed8a8b080e) (w 0xf8c2408b328033 0x107409a803483a7 0x283444540358832 0x21d424e888084d3)) (q (w 0x9d64f485c084e3 0x54c57782eb0c91 0xa9c1a7827500ea 0x1b41388893079e) (w 0xbdc49e42758926 0x1bd2143c17b0ae2 0x187c30a846f01c2 0xeb401f869f0d42)))) (q (q (q (w 0xa1c2c785430a8a 0x224c5e7822b137a 0x1e3c3e588031102 0x275c33c86ef0eaa) (w 0x177438e871b0e3e 0x219c13a889d03ae 0x9d625d836500da 0x166c13a83bf0aa9)) (q (w 0x23bc09a80d284eb 0x1b9c3f240d39156 0x9ec50f413590c6 0x22a2147c5bf0812) (w 0x24da156c78b0ea2 0x102215ec061161e 0x2e9c5e742c180e2 0xb4e21a87928597))) (q (q (w 0xba62da892b0631 0x2d02182c4490f25 0x26943cf430981a2 0xa8e15187928617) (w 0x1f1c14c864f1561 0x16d44788a90865f 0xd3e2e187ca8683 0xba613082c305d1)) (q (w 0x1e4c06f80bf11dd 0x1e9c2da870d0c6a 0x29416987af060a 0xa8c040808305d2) (w 0xba6161831885a7 0x21c182c53b0b19 0x1d2c2c28089010a 0x124032804500c6)))))) (q (q (q (q (q (w 0xc2a1adc04700ce 0x183432582e905da 0x1e8c1ad829d0de6 0xd3c00585c70f86) (w 0x1e4c3e582d30f8e 0xd6c30286ec85a7 0x19402280630e96 0x1e6c02380670092)) (q (w 0x2c3e1834f05a6 0xb4c3cd832f0f96 0x14ec378858a85a7 0x25b428287c30112) (w 0xb4c0ac8085010e 0x18c1a7874b09a6 0x19c0248065008a 0x22418242e9808e))) (q (q (w 0x1bb43e5800b0f86 0x2140438a910c9a 0x19402280630e96 0xba402380670092) (w 0xba61a782d302b2 0xb4c0ac82a30681 0x95a0acc2e90f8e 0x21e2ae8085010e)) (q (w 0x86203fc07f15dd 0x1e7c03f879b130a 0x13444aa860f02ee 0x23e437689d70342) (w 0x1f0c2ae8ad10dd2 0x5643dd87cb0016 0x11c03380450092 0x1f1a03fc06300ca)))) (q (q (q (w 0x27f447d807f0b6a 0x170c3d1874b0ace 0x1240ac87bb0b8e 0x1940238067008a) (w 0x1f1c15187cb00c6 0xa843c9407f80fe 0x97c08a825c82b3 0x37c05284091516)) (q (w 0x2fc32586850c66 0x2cec0c682eb120e 0x12a457e800d144e 0x1edc3d587a70f5e) (w 0x111c2208449086a 0x56404080830f26 0x20603f8797054a 0x1f2a06fc1590b69))) (q (q (w 0x183418c82c50432 0x1e6c0ac80df0e1e 0x24ac32540818102 0x2043cf8159178e) (w 0x206040879f05ea 0x2bc47088b50f6d 0x9943d78177155a 0xc5c34286711182)) (q (w 0x1e4c3cf82f50476 0x9ec15582a90f36 0x1f1c28680850106 0x2c2c03f87970102) (w 0x1fc3cb80810f8e 0x37e21b87a6810b 0x1f1a042c0850f95 0x1f2a08ac0810b7a))))) (q (q (q (q (w 0x45404087c70bd6 0x1fc5098796822b 0x1eac06f80810f8e 0x31206fc1150f6e) (w 0x45406f80c5815e 0x2043e3807f0f2e 0x2b41a3821881bf 0x1e7c3e580af0f56)) (q (w 0xaac154879b0f26 0x1fc3cb808301be 0x1eea03fc0810f8e 0x1140248085010e) (w 0x18c032804700ce 0x2c3e1807f0f5e 0x1eca022c0810f8e 0x1163e580450b8a))) (q (q (w 0x11e40d892710ad 0x12643e800b10fd 0x1d72031c4350eb9 0x1963b08ac5052e) (w 0x1dec1fb849d0829 0x18f4017878f0b8a 0xcc01889570dae 0x18e031878a80cf)) (q (w 0x171c38f89fd0ed5 0x15744aa878f1192 0x17343bd407f8062 0x27f42ee8075092a) (w 0xcc27988c90e3e 0x2d7a040c4d10062 0x124c3bd87670c52 0x1dac46d89b104da)))) (q (q (q (w 0x2324247871f0b96 0x13ac018802f0db2 0x159c3c289570016 0x1e1c2f7877d0102) (w 0xc4019876500fe 0x1d841a8876680ff 0x194424781a90f4a 0xb401989570db2)) (q (w 0x1fc00585ef0062 0x284c21b876e8103 0x1d9c05782a90ee6 0x1df40d487a50ec2) (w 0x1b642f58651091e 0x2043c389550f1e 0x1ddc018802d00fe 0xa843ae402d80ce))) (q (q (w 0x11243ae40678f16 0xcc033892c80ff 0xb4019c78b0062 0x19e223875c805b) (w 0xc4017828b1385 0x1d9a040c75d091e 0xb43b080811292 0xcc3b2828d0db2)) (q (w 0xcc01687650f2a 0xcc01685bc8103 0x9ec1548236805b 0x1b642478033005a) (w 0x2040328081051a 0x134414686d90ca2 0xce2f5878e805b 0xcc032c4450ef9))))))) (q (q (q (q (q (q (w 0x58c3b740338eba 0xce01687810066 0x1dcc4a5807d00c9 0xcc529876f087e) (w 0xce3ae802d0f02 0xcc3bb84330eb9 0x1e041d7878e80cb 0x196032876f005a)) (q (w 0x1d74032842f0ef9 0x2432019c0330eee 0x2fac3c0406589fe 0x10d43c54081805a) (w 0x2043ae87770066 0x20403f876e8103 0x1dba03fc0330f16 0xcc03140818892))) (q (q (w 0xcc033878a80c7 0x66400d894280cf 0x22ac57e8493001a 0x1e04019878b06ae) (w 0x1d7404084a9005a 0x18c3bb80670efa 0x1e2c03f8761053e 0x1e2c1e8801b8066)) (q (w 0xbd4305402d8066 0x1d9c018802f005a 0x6e019878b0036 0x210a016ca5b0efd) (w 0x124419e402f8a42 0xce58784288063 0x3ba018c031080d 0x1144c340638a0e)))) (q (q (q (w 0x1144bc40678036 0x20602285f880ff 0x185a041c0450c29 0x1140284085808a) (w 0x21e022861a80a3 0x1a2056c0450c05 0x187a034c01b008a 0x188a06fc0450036)) (q (w 0x229a08ac01b008a 0x17da0acc01b008a 0x6c2ff41a98036 0x8de00d85fa8433) (w 0x17f2002c01b0009 0x1144d642658036 0xa36022894c84db 0x1cea14bc01b0e49))) (q (q (w 0x114181429f8036 0x11452c42a38036 0x6c2b942d38036 0x6c25242e9808a) (w 0x11409d4303808a 0x1142a3413b8036 0xc2e00d8600860b 0xc6600d80451171)) (q (w 0xe6022801b0071 0x2d72197c0450eb5 0x11434c4341808a 0x6c1dd43478036) (w 0x6c008434f808a 0x11407b4011808a 0x1140cf40f78036 0x114061419f8036))))) (q (q (q (q (w 0x114156401b8036 0x30e06f8080808b 0x2f0a156c1a90101 0x86408a435b85a2) (w 0x1f6c222884886bb 0xa7c235808486c3 0x225a1b8c45d08b2 0x29844a143798af2)) (q (w 0xde6044837886f7 0xe3620e80bf1339 0x25a1c9c0df15b1 0x2c4a1d2c5b90bde) (w 0x8b21ddc15113ba 0x4ea1e8c0690cba 0xe441d584450106 0x1a2c0ac413b9342))) (q (q (w 0x104e52f880c87e7 0x13f220ac1cb05a5 0x31c30e44178aba 0xd34070813905f2) (w 0x1a8434880df0106 0x8a41c8803f0d3e 0x15742c481fd0b0e 0x31e19083b30dde)) (q (w 0xd61d18ab90069 0x386038819d1609 0x2eca0cec5ef1291 0x71c0084229885e) (w 0x2dfc092434d8392 0x141c2bb821c8723 0x87654e88ab11de 0xe8e08a86470309)))) (q (q (q (w 0x21dc28b8aad1101 0x1f7421f843b1096 0x21a449380f48847 0x3d42f5888081eb) (w 0x88c43b40f58f2a 0x212c07a89330026 0x4e211885b124e 0x17ac057840d10ed)) (q (w 0x3d6211885b1102 0x3d42dc422393d6 0x1f745d58b76881b 0x28a44e0443781ea) (w 0x157415489fb104a 0x21dc03e85bd10d2 0x10342868879086e 0x212c3ee822310fa))) (q (q (w 0x4c40780f51756 0x2202009c42310b6 0x23c53a40f58b8e 0x3d400987f70196) (w 0x4c02488808027 0x3dc19940138b66 0x15845c783d30b12 0x59448440498ab2)) (q (w 0x3de1aa83bc81eb 0x3d2111c6b1110d 0x1b5406e40f58532 0x10d43f1429987ca) (w 0x7660ec86b110de 0x170c203832b0532 0xa662e887150906 0x170c203832b03b1)))))) (q (q (q (q (q (w 0xd5638a8483024a 0x16cc1aa82990861 0x26f44d187f08533 0xef60448a4886ab) (w 0x1221e9c5cb1089 0x18fc4e6835f0a7a 0x1bac37081fd063a 0x18c43158ad30da2)) (q (w 0x126268867d0c4a 0x27341af82370165 0x2ce36886eb12b2 0x1b20fec2c500e9) (w 0x172c0a7423786c6 0x53c2e583bc86bf 0x53c2f78b8086c7 0x222c03e8326877b))) (q (q (w 0x10363f4836513fe 0x7ec1e782a71491 0x75c0fa85c90aa6 0x101c22f800083eb) (w 0x154c5af806f0b9a 0x62e481f5012e 0x600085cd029d 0x7d400085f51755)) (q (w 0x222a000c40d10ae 0x25a037c07d088a 0x7d65ce807d06a2 0x275c27488ed12b1) (w 0x1dc438e88750ce2 0x20c45d283430476 0x7d41b28b37008e 0x4c44984d103ae)))) (q (q (q (w 0x14435140478002 0x2f5436380ff007e 0x150c1d685cb00ea 0x26f42c78545171a) (w 0x1c7c39186ef0c1a 0xd1420c84930bba 0x400981d70eaa 0x200c14e889d0456)) (q (w 0x2b62028c7e9008e 0x26f42c780df0a86 0x1bb41968ae500ae 0x75c46489d70e3e) (w 0x224c143889d0456 0x39409c812283eb 0xfc34f80df0352 0x1c8c1cb801b085e))) (q (q (w 0x95c20b83d90692 0x14443a82710d86 0x1d540fa895909ba 0x4c26881d70fd2) (w 0x4143889d0456 0x602388031126 0x2e7428e807d1711 0x6023800106ca)) (q (w 0x7f200dc14d10e9 0x73c045828f0b96 0x251438e813d08fe 0x8ec035866f0ce2) (w 0x282c40d8831174a 0x43f4850d0e8a 0x11fa01fc01b10ea 0x2da4338871d0b92))))) (q (q (q (q (w 0x2e9441887e900ea 0x215a023c8750b96 0x11c46a40518866 0x1bf40284047807e) (w 0x1fa40238363054e 0xfe01f88750002 0xec3f4806f10ad 0x11e01f80010082)) (q (w 0x14345c4816300f9 0x6000803f008e 0xfe00085050749 0x37c1db404784c6) (w 0x2ea400040518762 0x16fc097862080d7 0x11c418806b0b72 0x14143f481a10082))) (q (q (w 0x11e0008b2b1116 0x20201fca0b007d 0x11c401406b8546 0x1734506403f807e) (w 0x14445af893b077a 0x11e25d800106a2 0x275c47989cf12b1 0x2e9c50d871d0d92)) (q (w 0x2e0445085cb1132 0x104288804716be 0x12ec222835110ae 0x401f88930fd2) (w 0x172c50d8898808f 0x19ac24986fb108a 0x1b14366841911f2 0xcac24888f31572)))) (q (q (q (w 0x206c2dc8893019a 0xfc49d819d1142 0x222c2f780091006 0x215c1938001008e) (w 0x11c44585ef1276 0x27d2004c0010fd2 0x120433980791192 0x125c26880971626)) (q (w 0x1fa414588571736 0x20c401f889302fa 0x1b8c13540478012 0x1b64586848f0926) (w 0x21142e5899b174e 0xa2c0be80470486 0x20c426887e91006 0x1e41a28ba51126))) (q (q (w 0xfc24b80970902 0x144c42b8b9b0012 0xfe0048001074a 0x2400085110749) (w 0x2645d8001807e 0x21d400089df10cd 0x8ac34f8b64807f 0x177425180df137a)) (q (w 0x1bac38d81c302f6 0x2752023c4d10da2 0x53c02389410c32 0x12ec1b2889303ae) (w 0x200c01f82370026 0x2413a881b113a 0xfc00481630002 0x13445238342808f)))))))) (q (q (q (q (q (q (w 0x1bc112889280df 0x20c45d2823b04fa 0x219c11b801307e2 0x11c493881b0002) (w 0x11c59b8009007e 0x2cdc004403f8012 0x1c741f88626808f 0x1b419684d10026)) (q (w 0x222c00088671126 0x11c418823b007e 0x11e00489271036 0x2284364809911e5) (w 0x4c5f4871d04ea 0x1b41968269008e 0xfc44582511126 0x240008867113a))) (q (q (w 0x2c64000859a807f 0x1fb2000c009007e 0x26ac29d8be50ebe 0x179c38e867113b2) (w 0x2649783f7093a 0x23c38480c70f9d 0x286423a86430a76 0x1b744ec89ab0dde)) (q (w 0x1c7c39086c90ce2 0xfe2f3871d0e36 0x23c20f80bf1579 0x275c4ad89ab068a) (w 0x23644fe871d0ce2 0x1ffc380882c808f 0x11e0238895137e 0x1fec447808f1119)))) (q (q (q (w 0x27c01f8493008e 0x1d446c80890012 0x12ec00585c70b86 0x145c2e2801306ca) (w 0x17ac2de827b155a 0xbc40ae4009875e 0x12642ad852301d6 0x145c14183d70016)) (q (w 0x170c00483d7155a 0x14e400c403f8016 0x171c03a800f03ce 0x2c01f888f102e) (w 0x17ac2de83af0b8a 0x241eb8aad0a2e 0x2614110400f8002 0x241eb800f0fd6))) (q (q (w 0x455685170016 0xe040e382ac8013 0x171c000400f870a 0xfe21f88608033) (w 0x4d2023c43f10c5 0x2a1a037c863144a 0x1f443883f7093a 0x225400984d300de)) (q (w 0x170c00580890b8a 0x8f417880010012 0x1be00c8075058a 0x218203cc1ef1559) (w 0x1b741f884530c86 0x29fc38e871b0c4e 0x24bc045c23d13fa 0x2242e2801300f2))))) (q (q (q (q (w 0x1e603a800b0b86 0x230c47c813d16b5 0x29412786670cc2 0x16f4204832b04f6) (w 0x120c00985c3080e 0x1bc03c85c500fa 0x400485eb0016 0x1d4162823d05e2)) (q (w 0xf6c37c406f8032 0x17ac00588530906 0x1f9440b8853008e 0x1bc00480010016) (w 0x1f8c55d87d8808f 0xfc5f086d280f3 0x22b438e86c900f2 0x2c044807505e2))) (q (q (w 0x1fb201fc2ab0b86 0xaac01f882b011e 0x16f42e1807505e2 0x1f4201fc3d70bd6) (w 0x73201fc03f0abe 0x214403a82f10b76 0x15ba03cc5eb0b86 0x1364107871b1292)) (q (w 0x21441e58079109e 0xfc40485c30b8a 0xfe03a82f10bd6 0x1e6167839f0791) (w 0xfc24184070812 0x2400c806f008e 0x26000800b0bd6 0x56201fc0510979)))) (q (q (q (w 0x43a023c0ed0c6e 0x28ea028c00d095a 0x244133406f80be 0xe04236845480fb) (w 0x1abc067841c8123 0x25e1ab8507135e 0x29c204cc8e7053d 0x22204fc86507e2)) (q (w 0x10ec41340bf8b86 0x31e41087d30012 0x31c3e980af176d 0x2441340c79062) (w 0x2d9c46d40c7818e 0x1fb43e9881d11b2 0x171441840c7818e 0x17642e380c681cb))) (q (q (w 0x20b4004882701ca 0x168a063c8310016 0xa843ee40e58aea 0x4c43f85b501d7) (w 0x48e22087dc81db 0x47404980f9008d 0x93c15b89cb040e 0x1a1434186650cbe)) (q (w 0x1f72023c2c5047a 0x3ac43f411d888e 0x96420440eb8026 0x4d648982c0825f) (w 0x2c420a6c43510d1 0x22ac4778409095e 0x5360a687dc829f 0x1f720aec01310fe)))))) (q (q (q (q (q (w 0x19f20bdc84b0892 0x2484076419d87f6 0x21fa076c2eb0926 0x16d20d4c013126a) (w 0xb5413c41cd9406 0x21ec2b388790332 0x28a406588f90b96 0x16d44a181a90e06)) (q (w 0x21fc1ee80ed0926 0x168a076c0eb0026 0x5720d4c5a10986 0x191416040ed81da) (w 0x3b4455814c82bb 0x22020a6c01310fe 0x3b6076885b016a 0x171c06580eb11f9))) (q (q (w 0x21f4440801310fe 0x5ec0a6887901da 0x21fc091801310fe 0xf9408740cb8026) (w 0x32c08e887681d7 0x22b2009c01310fe 0x77c55940cb8546 0xa5c18786370106)) (q (w 0x25403e40ed85e2 0x52c001898c80fb 0x9040ce4003830a 0x54c19d411d84da) (w 0x404197412384ee 0x59430380f5049a 0x40611981f681eb 0x5361c283810559)))) (q (q (q (w 0x94a0bdc0751085 0x1da200fc01f0042 0x42c20440219162 0x189c26987e28217) (w 0x4a0c2c3f7085e 0x2c000419d8b9a 0x125c01a80cc83bf 0xd62de85b90556)) (q (w 0x282066c5c90025 0x39c15d40a18032 0x1d41788b2e83cf 0x2405341ef8032) (w 0x7d61148360814f 0x1f7a0fbc08f14a1 0x282c11341fb8012 0x170c0ed871d0ce2))) (q (q (w 0x1d4178800b110e 0x4004886b0032 0x19c438e8b6a83b7 0x21ac00c8bd3044e) (w 0x21320edc1db0012 0x21ac0fd8433166e 0x76e0ef800903b6 0x204415486bf018d)) (q (w 0x80c330800b110e 0x240ed8001015e 0x3120fec2ab0032 0x284c42e40c58012) (w 0x240ed81fd018a 0x22429d8be483b7 0x221c00c8075110a 0x80e2e1800083fb))))) (q (q (q (q (w 0x240ed87f903fa 0x38419d41fd8c76 0x4e406f40e18dfe 0xc5c07f832f075a) (w 0x18344ad89bd0b1e 0x1c7c39189d70dde 0x29dc11589fd0e3a 0x220c14381df110e)) (q (w 0x1fe414e874303fa 0x2417881fb03b6 0x28fa0fdc01900ea 0x1fe20fec0010b8a) (w 0x77c44381db03ee 0x4004801917a6 0x45a0fbc1fb054e 0x221c00c807516de))) (q (q (w 0x2440887f903be 0x1bb208bc1db03ee 0x14ec04489bd030a 0x6403a82430b0a) (w 0x1bf43f282a7018e 0x1f8c3e787d703be 0x45c217842b0e8a 0x20c2c2030026)) (q (w 0x6160c281db8b8a 0x1b1c0fbc5c50025 0x21c400c80750456 0x1fd43ed81170016) (w 0x6160c280010e8a 0x7ee298834d0a5d 0x2cbc34386ef042d 0xd5429d8bb0840f)))) (q (q (q (w 0x1ba447c8982842f 0x85e0098495042e 0xefc08b80090b8a 0x40c280af0016) (w 0x42e1801900ea 0x45c1df88b48443 0x8840c280010016 0x1f941df84de8443)) (q (w 0x400581170442 0x11a422c4185830a 0x2c05f422186e2 0x183a05fc001030a) (w 0x4497800b0112 0x2fc45f86731192 0x1d406382430406 0x6446c87570032))) (q (q (w 0x138c199874e830b 0x2cc34789410dba 0x1241fe83ff000a 0x14ec46681810bd2) (w 0xbb40ef80890ffe 0x61439687cf0ffa 0x24bc1b281170eae 0x31c12180bf0406)) (w 0x16493801900ea 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2064633),(1,4036884102509738602490587085209888001314062375),(2,75263048681882942261911636),(3,139101912670389),(4,2040033),(5,16980582641),(6,13825851550),(7,2170443155347414701820859834843140),(8,264946674236686412472698241028),(9,1785946),(10,72846488539946319787458718),(12,2039995),(13,16913268950),(14,145140366901257),(15,1387141674337476613),(16,107601334745731960293654626),(18,131954080358574),(19,210014103625815),(20,11363464596172608692259),(21,1720437187243892823),(22,1603402427918024811),(23,1116994974384062515),(24,77380144799410671918317762),(25,1013427027637084332),(26,633900564232856376352167084201),(27,7158160948402228273300),(28,7261357677331879491531564296421380),(29,9187559539625948684424),(30,1040449724912836771),(31,520009944958878572860203923088322085519390),(32,1376393),(33,1638537),(34,614054530138126393590352691218),(35,6510928334176216541603665642192949),(40,9445746393866908844190),(41,1067474619869798548),(42,107214464581781),(43,25636331551),(44,8121073719),(48,13691617436),(49,1085494518890553545),(50,8892375605648637223070),(51,7017978670445036409790575547867140),(52,222656339492894),(53,33551639439835496391606276),(54,136904634491092),(55,77380144848956865694507176),(56,959373385405841557),(57,139102516510868),(58,16711630906),(60,77380107905922523626774677),(62,11437260579666835709971),(63,255039224581425708654999519236),(64,1747438439814627332),(65,1769956437951479812),(66,1783467236833591300),(67,1823999633479925764),(68,136905305702511),(69,579420015623457154498596134965),(70,25233924137),(71,62129588125737),(72,104576031423285595912945741),(75,8892371098751414640823),(76,1788045606406217762),(77,129660319644891343849947155),(78,7822248249101363986583),(79,1032516953986783234313620774962),(80,136904231518376),(81,873787398487720084),(83,16711844040),(84,123157383282747),(85,16913268857),(86,1805985234970443780),(87,1139547609352544425),(88,10182836931263069331474),(90,9335137992517187444937),(92,1053968771675185248),(93,1486240109874995269),(94,14094393462680987287646),(95,16711999669),(97,23576857594774246886965252),(98,1121514519010934953),(99,16711598134),(100,12080971833),(101,14353287323231518646302),(102,1925210),(103,968380584794800279),(105,1040449724912943267),(106,117658684211351),(107,93095110286450876052054066),(108,25704185977),(109,544997683426353208),(110,139104396091548),(111,213860246470686),(112,5050889508412727701610329181323426),(114,72846488553457669969150128),(117,9445818456959444656286),(118,63477005698197458394547529224875638788),(119,1044962122244219081),(120,12215287865),(121,1071983718397567145),(122,64473805077341989827605427143385096196),(123,8892375605649040023688),(127,1441185969377509405),(128,72846488341756047795757220),(131,1319067),(132,102265185853589),(133,120960574562461),(134,12684894366),(135,1153045214564843678),(137,121509458256021),(138,217708537167902),(139,2039904),(140,1720550983542964255),(141,594281041112291349212685435016),(142,69288098611140460453352136186829979652),(143,14094708618988599263263),(145,69521056876091379293683862),(146,9335137998564702724284),(147,100616455331999),(148,1044962119492493478),(149,1153045214430625951),(150,16912965738),(151,990909028694925477),(154,990909029768667298),(157,479136183784248837468310853114639421743108),(158,210012828524606),(161,10805821596),(163,195720317820963),(166,264946674236677399775751061508),(167,69823768108488133954838710),(168,210013231210551),(169,954864288220373155),(172,215509513912350),(173,6369414459848860486064506487029797),(174,990909029500231842),(176,4464377809005609107476),(177,136904701567177),(179,1135044010329055416),(180,15952379017738504635807383276040265762),(184,8855491097755256389686),(185,98967590576290),(186,8818354411384903893155),(189,12483231802),(193,116561655840826),(195,10847144912193109418018),(199,436899195593859097),(202,1630441619681263658),(205,127558852665547),(206,1531994),(207,1752110268949422126),(209,103916332425365),(210,9445818463005819003055),(211,10920981429183024775204),(212,72846562344937564032196784),(213,1603340848153141321),(215,272377942098610451025874083893),(216,9150404815209196961940),(218,75264487753124319992651945),(219,1071984270166909123),(220,968380583385489559),(225,1720571877149917263),(230,66526762197048),(231,123709890928730),(233,9445818456958840709276),(235,138554573111407),(236,8855491115349254373432),(237,2040027),(239,2040049),(240,1076488969238864046),(241,96725429042773705840017453),(242,1072084487135599528868707557401),(243,94904034426425971558400031),(247,11807037665610245152793),(249,8781690621113876734121),(250,14362935393),(251,2072666),(253,60149798141751235799932432834730622980),(254,136904231796831),(255,210014304608303),(257,2040043),(259,34156213169747980890480665),(260,210030746722351),(261,14094708618988599263279),(262,25636356143),(263,210013902397502),(264,210012828319775),(266,77380144848956864553386152),(267,4746638510285927352860452638695483),(268,1787965338231652356),(269,8855446078257832034416),(270,132506655056073),(271,131405465510039),(272,7017953911644213732114844082192388),(273,72543813863217157588418616),(278,11216124826914795126824),(282,97318457409704),(284,109962437861416),(292,77380144848956864553525421),(306,216060678782980),(311,16644751572),(319,7932973754488771240105),(320,127008023060575),(322,98967321255991),(323,6912598057),(326,1765463285496799278),(332,76472454256458927711395896),(333,11363739314099469885459),(335,1787979085415464964),(337,213862461562910),(350,1013427027637010588),(357,1612427220769095750),(361,225328059175747842285173432324),(368,72544035688077832658157670),(369,96721887745324453141839932),(370,1720507014487425118),(372,115456548321307236879417374),(375,132507057873052),(377,11806353087127984930847),(382,210013633601583),(384,139103322218668),(385,29017724957496355705962526),(386,33853944816841030470172676),(388,8818602140153620652183),(389,419241834279339531873953099711918366670852),(394,6491123774564630662586285318012960),(396,25692219515670119061798916),(401,128657088520298),(407,1747458785141817348),(414,112163609419970),(415,13577938677308997877868),(416,1769956439092584452),(419,235231277369251942769885536290),(421,14094708706400042156087),(423,1751961284318208030),(428,8191322743263917785246),(429,11806353090426586963997),(430,23576488659887275137712132),(431,1135039063264755880),(435,72544109475046431921832072),(436,96722552080352823697899622),(437,68010268698594050414518432),(442,8560329698827103183043),(444,131957099790447),(445,8855491124145347608632),(446,139103053717676),(447,1860104847563882551),(451,16912425045),(452,8855450583508270547144),(454,11437949708475417690167),(455,1053954476615459010),(456,9335137992516583260341),(457,29017208394613598349279262),(462,25636487215),(465,23576045938032805247467550),(467,16913350755),(472,25636249679),(476,25636511791),(477,3579078208655760703526),(481,12618253041643951898694),(482,1080992567657357396),(488,33852800861986789043535902),(489,16913358906),(490,8892402627246200119465),(492,1612345298024849487),(494,123710025162926),(496,8302034749398321799328),(499,14094366441084967092286),(500,77380144848953015792959657),(501,1080987069898670284),(502,1080987069898653896),(505,181974409265182),(506,16913268821),(519,76472675617394961736442004),(521,117659824562228),(522,2170443155649904483204641665015812),(528,1720507014756220990),(532,990909029500231852),(534,138552827388001),(536,16644751560),(540,15033376853),(542,954873084380127286),(560,9335020892328329527478),(572,4058770143806306730046),(579,788225053687054499),(582,66524413337641),(583,3547447),(596,123709488029855),(600,1720491618371223636),(601,1053968769125048378),(603,1878054926186668087),(614,127558852731078),(621,11275280441),(622,1612349146650714147),(624,11363685296194319745077),(639,132507192058014),(661,98966516719765),(670,1657386792662163501),(676,13909926024142915027038),(677,69823399142077063520346248),(701,131407411994782),(703,8855513644348816523427),(712,16644735176),(718,123709353795741),(728,237501088940082),(745,968391031296278676),(747,3023169),(753,16644833492),(760,1720435536902676542),(772,58830785069094),(774,3547457),(776,3252489),(777,1071983718397690025),(786,233103042428978),(787,231453774987314),(789,235302065684530),(790,11806353089327276687385),(791,3252501),(792,4169446102448839639090),(799,3514715),(800,3547451),(801,199019188805706),(803,3252519),(815,3416379),(817,16912425033),(818,3449141),(820,1013430876867526815),(822,495452588557713459),(824,3449143),(826,102266796671027),(828,3416411),(830,229254751731762),(836,3948067136624350658592),(837,3219787),(842,16913072249),(843,15385080012813586194474),(846,14093794414105383624759),(852,3449173),(854,3383639),(856,544997684500004920),(861,8781713157804114108586),(864,3514721),(868,3449189),(877,3023211),(878,3416427),(880,3481963),(883,11363577188362316300313),(887,3481969),(890,12765570287955625025562),(891,1603340298128564265),(899,3449209),(904,1008908583192756275),(905,16644833494),(906,15034138745),(908,905298297328558149),(915,93699942342810496584310834),(917,72846304040971588737613878),(921,9445818456959444811977),(922,11806461176817845182512),(932,1067465274222354596),(934,1135034114590187606),(937,486442639785631785),(939,12215189561),(943,441404446032224311),(945,16644833480),(948,846777347407683748),(950,107605761446326966176481300),(952,441402797100351538),(954,138554572136555),(956,210013029621815),(961,210019204644958),(964,846777347407716521),(968,436881603005063193),(972,855785096552456355),(986,128656686538949),(991,1053968770869878868),(994,9150409311109021220904),(996,1004407182790541471),(1104,138550546071589),(1106,242661032893111665791353634836),(1109,127008492937417),(1110,210014103363639),(1113,3383607),(1115,4464575970687882510377),(1118,67707741942652379801043030),(1122,3984978655114875707442),(1123,11584834534455803854867),(1124,3481959),(1128,13909898972857128288324),(1131,1630365194897940522),(1132,12483739711),(1133,25636356155),(1138,1121496924677259414),(1141,131949516423253),(1143,127008023060630),(1145,195719982514212),(1146,4464621033075992297528),(1147,210019204644974),(1148,3383679),(1149,3137913),(1150,544997684231520312),(1152,463908148974362665),(1155,824258248953872534),(1157,210013231210558),(1163,3481897),(1165,4464607518428148195369),(1166,508966138702184496),(1167,126456320278591),(1169,20737409086),(1170,25636233278),(1171,136902688022697),(1175,15705358435),(1176,25703686200),(1179,120960574922953),(1180,1040453574143320214),(1184,3416421),(1185,66527836225592),(1186,3416373),(1192,8855491099960051826794),(1194,196820165517350),(1196,196819964190790),(1198,1603418372179566597),(1201,1035941177416278213),(1203,11363464596172743024660),(1205,58830784872510),(1209,16913186937),(1211,1720428389808431159),(1213,1139547060199948383),(1215,196819762864166),(1216,8892375605648972603550),(1217,210014103650363),(1220,1387175209643450404),(1223,1080992565509857332),(1224,206720266993785),(1226,1603420021917040708),(1227,4058562950183015301158),(1228,195720251088973),(1237,93700385132288238238384187),(1240,210013231210555),(1241,195720250826797),(1242,195720318378020),(1243,1071983718196240547),(1245,210014305083486),(1246,1657386792662171689),(1250,11363464596172608708628),(1252,227055728476210),(1253,1414164371814653978),(1254,1612349146650828835),(1259,3449191),(1260,93700606493219322716291184),(1264,441397847418904617),(1268,14899929159),(1270,25703686197),(1272,1396148323836420134),(1278,25636487227),(1280,1071984270166532259),(1283,112712626946228),(1285,136904701305001),(1291,1720571884666208359),(1292,111230030877621545312542822),(1294,1720433888440623195),(1296,11437233557518980358191),(1297,1071983719337238697),(1305,1720503715952541790),(1312,14094348423386178084960),(1317,15034138836),(1318,1878054926186668085),(1328,131957100691567),(1331,3579060197556121673753),(1333,1035927976698961979),(1335,228705801322558),(1340,210014305083454),(1341,11363739317399145783337),(1342,138553364889686),(1344,1085496718316462281),(1347,4058725100662133604402),(1349,139103322153108),(1350,33249076024624198285975602),(1351,136355146301539),(1357,1071983719337238694),(1361,128654940856372),(1363,544968544220520489),(1364,1117021365884354671),(1367,2580789),(1379,1071983718196240559),(1381,1441205211032363033),(1382,104575662488404121520398365),(1385,486442641329258546),(1386,62129588387908),(1393,1085496718383702182),(1396,1153045214430625887),(1399,1121500773102297254),(1400,229253677752355),(1401,14966595740),(1402,4169459615997306036265),(1403,7018411948854286449054533474811925),(1406,123709488226505),(1409,10805821589),(1414,495452590168326182),(1415,123709890928812),(1419,999917326991343765),(1423,11437233557518980210713),(1424,66527835938872),(1426,9150431837357589463204),(1428,13577312605487772540969),(1430,139101912670395),(1433,1153045214430625948),(1434,12214804537),(1435,136902688039081),(1439,1040435979809628329),(1443,1071983719337189542),(1444,13422764117),(1445,8228216240208503824550),(1448,99517682000020),(1450,9445818463006825767088),(1451,77379849651506592546889925),(1452,74962256307204769859534900),(1455,136904768413877),(1456,136351656640575),(1465,13893099706),(1469,96722552080352823563042878),(1478,138554573144173),(1479,13355938164705535516714),(1481,74962256307206961366515768),(1482,62129588224062),(1490,16912924735),(1491,138554170458223),(1495,11364230279586041364582),(1507,25233924151),(1508,9297969753449638494306),(1509,138551887863905),(1514,16912957503),(1515,1117009269243183173),(1516,96722330665377438542315579),(1519,136347495374903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438096 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26f4024c5d703dd 0x2c04488630a76 0x21843ec87f30002 0x382059c203022e) (w 0x4cc25a841901aa 0xd144728aef16e6 0x275c27784ed02ee 0x6424a82e50e3a)) (q (w 0x2fc49781170012 0x80c04482a70896 0x2cc5af851101ab 0x138a002c005124e) (w 0x18c429d85870e32 0x22402089ab13b2 0x189c37680010016 0x16c424789c90d8a))) (q (q (w 0x24bc00c80750486 0xfc410180c7017e 0x249c0ed8013000a 0xc841d9835c8167) (w 0x257437a845501ce 0x91c33686c90cf2 0xb94543871d0e36 0x16fc18681f9092a)) (q (w 0x54c57782eb0266 0x2cdc091809d028a 0x2c04480b3054e 0x100423383f10002) (w 0x1d40ed8013000a 0x80c49781170032 0x12450c4005817e 0x45c0058089111e)))) (q (q (q (w 0x2fc3fd8203111a 0x249c153800902ce 0x12605f80050fc2 0x22340448207111d) (w 0x29ac49387fb03be 0x1d400287e10092 0x80c05f81170032 0x352024c0a7000b)) (q (w 0x171400980490016 0x2fc004801905c2 0x8e2024c5c50016 0x23644cb82e102fa) (w 0x2c04481170012 0x80c2e28005017e 0x12406382430eae 0x2e000801900ea))) (q (q (w 0x14024c1f5022d 0x2ce06280a6813b 0x27205fc6db03f5 0x1400582ab0166) (w 0x2e00480a1000b 0x12204ec2d30441 0x299a024c00b166e 0x199406b40a185e2)) (q (w 0x4c0c787d88167 0x1d4062880b00da 0x1427581170032 0x31600582a90092) (w 0x205c50587910ffd 0x6403a888f0fca 0x3140ef8005022e 0x170c044821681ab))))) (q (q (q (q (w 0x45c00c80750b8a 0x282c020803b0012 0xee000804903be 0x199400080af175d) (w 0x2400c8b7b0d0a 0x6401d891f000a 0xee06a80c50092 0x32417180b30d09)) (q (w 0x217c11e82c51416 0x31406a803b1016 0x1408b801900ea 0xec20080a68077) (w 0xec59b80a88077 0x14004801900ea 0x13441f88a868077 0x18341b48bd90aba))) (q (q (w 0x4c24a80bd0e46 0x236433a811700da 0x1410d803b00ea 0x58c0ef80190012) (w 0x2428b81b48093 0x1d4054804903be 0x12600280090032 0x6403a837f0cc1)) (q (w 0x174a036c03b018e 0x9f4036824f014a 0x19d40638075058a 0x12400280190076) (w 0x19c447c834a80db 0x6403a86850d02 0x2ca2054c03b018e 0x20544c78aa3017e)))) (q (q (q (w 0x205c39881170112 0x6403a800503be 0x3fc2e280130b86 0x8ac00080a905e6) (w 0xbb408b82850fd6 0xec063801900ea 0x12440481df102e 0x14340da4001800a)) (q (w 0x2403688130002 0xd2000c1df000a 0x13ac00580af0bea 0xec0ef80090002) (w 0x12405340018092 0x104c08b40018002 0x2932005c0050002 0x100418583f909aa))) (q (q (w 0x1c8c306835b1496 0x2405089770e36 0x1f400f81170002 0x19c40028675049e) (w 0x1d4162866505da 0xec063827d0032 0x2445e400b8016 0x2c01d80050032)) (q (w 0x400481fd0002 0x26c40ed80128003 0x1d408b80010e3a 0x38c0a640018032) (w 0x1d44421889701d2 0x421840058002 0x2cd45ef882e8013 0x38c040400b8002)))))) (q (q (q (q (q (w 0x7e00085e28033 0x227c422848d1005 0x438940358002 0x12602181be8077) (w 0x146a036c0010a3d 0x428c40758002 0x226000889080fb 0x2062050c0010fcd)) (q (w 0x443240a78002 0x2be00088728153 0x227a059c00110a9 0x444d40bd8002) (w 0x316000882e817f 0x1d42063c001112d 0x444440c98002 0x35e000880081ab))) (q (q (w 0x25ea070c001055d 0x43b140e98002 0x45e00087c481ff 0x2c92091c00116b1) (w 0x413741538002 0x59e0008b9282c7 0x2f5a0bec00116c1 0x42c841858002)) (q (w 0x6d60008a8e831f 0xba022c0010089 0x40d8402f8002 0x27e000809e8363) (w 0x9e2000c0011551 0xa843e841db819e 0x118c00941df852a 0x7d6245893683df)))) (q (q (q (w 0x3da0fcc0970e55 0xf741ac40f78a0e 0x8e011831883fb 0x2f2048c3f10121) (w 0x1a5405e42039792 0x85e1c483ec840f 0x7920e9c05d03a5 0x44c03c41e5893e)) (q (w 0x44e1c5801280f3 0x4a10dc4770025 0x12ac0094225894e 0x4e23e8012844f) (w 0x173a114c44b0969 0x112c25c42378896 0x4e609c81e48473 0x2292094c5070251))) (q (q (w 0x14ec05f41e5847a 0x9141694241818e 0x94633c867d0dea 0x19e4128838508a9) (w 0x5ec122800484a3 0x96638d89b084af 0x79e29381e70545 0x30a131c0e702b1)) (q (w 0x149422c80e701c6 0x272061c56b0ada 0x14d422a81cb07fa 0x16bc22982be813b) (w 0x115c12b8a8684cf 0x197c13386790562 0x95e06a849505e2 0xafc12382450299))))) (q (q (q (q (w 0x99c5668257089a 0x150426980c90a52 0xbc406a8495018e 0xc5212bc6790cbe) (w 0x2843168141053a 0x88404382b30cba 0x2740e481cb08d6 0x1c8c30682570a6a)) (q (w 0x14ec26980c90bca 0x125406385410a7e 0x1b7433c82f101aa 0x11742d782be810f) (w 0x11ac041815901ce 0x15b429385250186 0x19e432f84950ad6 0x150429f80c9010e))) (q (q (w 0x20e17880d5018e 0xadc15f834104c5 0x3540418258810f 0x2762e3817a8107) (w 0x259a041c0bd0106 0x95e05380c501e2 0x20e05e808303ed 0xada12cc02f1519)) (q (w 0xff432f82b9082a 0x98e2f38a870e36 0xa133c3f103ed 0x25fc4e683d902fe) (w 0x444579400389b2 0x4941f284cf0812 0x90405a85ed0906 0x5fe0418539017a)))) (q (q (q (w 0xc94459838d015d 0x79419e866107ee 0x29c0788a0704ae 0x7960bd82c3018a) (w 0x79412bc1d3000d 0x120c2f68409014a 0x49424184070b8e 0x6d412081e583ee)) (q (w 0x5fc0418539017a 0x179c25080de82ff 0x38c29381c90102 0x1c7415c82b701ce) (w 0x149c45640e38cf6 0x202134c6270e3a 0xadc07d80e70196 0x14fc0648269057e))) (q (q (w 0x1c742d886410a82 0x7dc17d83f10c4e 0x2a406280c7036a 0x32e017817b02fe) (w 0x2f207dc329071d 0x171c05e40cb8196 0xf342cf40cb8196 0x120c05e417f87be)) (q (w 0x2d5c1e383a884d3 0x9b6134808284d7 0x63a04bc097031d 0x2f425485ed01d6) (w 0x9be13680cb0106 0x149454382f10139 0x27631386b308aa 0x18bc20181390161))))))) (q (q (q (q (q (q (w 0xd04042802302b2 0x62011c3ef0592 0x190401182bb03ce 0x30c35986b70d52) (w 0x179c293856d0ad6 0x8f412382450e36 0x171c0bd82f104a2 0x14fc2a0849d013a)) (q (w 0x32405e81b50436 0xfbc2328083018e 0x9b4054826f015e 0xbc41288a6e8033) (w 0x136429f85c702f6 0x16942ab84ff0112 0x2f418081dd045e 0x8941ee84af07e2))) (q (q (w 0x32429c80a902c6 0x13042498465018e 0x9a40418019097e 0x24412840198106) (w 0xbc42f3871b0cf2 0x1094057402387e2 0x7b42848234810b 0xf7c2bb85a50b3e)) (q (w 0x2d2c563409d80f6 0x66405984c5010a 0x8d42838593034a 0x17b400c80cb042a) (w 0x32042c5390106 0x27404282310256 0x20c2f680190bb6 0x4dc3e440858a72)))) (q (q (q (w 0x13fc27b81270996 0x32c04285a50b52 0x14e400c80830bda 0xf94200818e810b) (w 0x122042c083010a 0x35c08b83e90a12 0x5ec05381b513c2 0xb640f882dd03da)) (q (w 0x176c06584eb010a 0x6429c80830bda 0x2d1c018404984ce 0x12a400684ff0332) (w 0x189c0714085843a 0x3240da853f0a82 0xb0c053823d018e 0x2bc1fb817b05e2))) (q (q (w 0x176c04e85c7010a 0x7dc06580190bda 0x20c29c80490152 0x176c02480a904ae) (w 0x6404185390bda 0x10cc0504049817a 0x2bc11c80b50166 0x21604180bd03ee)) (q (w 0x17b420e82570a55 0x92204eca8b0222 0x258c15e83e506da 0x2a2c2038111013a) (w 0x214058c5ed0bb6 0x2f402480190a72 0x43426740858106 0x17b41f280770bb6))))) (q (q (q (q (w 0x5ec48080a6816b 0x1b40378b2d000e 0x30e2f6808901ae 0x1b9c33280e303ed) (w 0x8f417880a90192 0x38e05080a702f6 0x2cb416d83e31665 0xb0c2a0853f01c6)) (q (w 0x43629c85ed0bb6 0xa941f181a504e5 0x4340c685ed000e 0x21405a81850186) (w 0x17b42ed80c700ee 0x20c05e85390032 0x38a03bc0490196 0x16941f18085965a))) (q (q (w 0x31c16185410a7e 0x17b42ed80770b06 0x20c02480bd0032 0xb0c04240b58a72) (w 0x6ec0d98272810b 0xf8c503859f060e 0x61406180b5010a 0x31c2a0853f0bb6)) (q (w 0x3429c80190bda 0x20c05e80770b06 0x8d2042c0490196 0x16942cf81ed0a2a) (w 0x6bc05740b587ca 0x171c058817b03ee 0x31c26c80a7010a 0x160c05a80b30002)))) (q (q (q (w 0x17b400c85db00ee 0x22429c8083017a 0x4cc13940858092 0x8d40dd81b3120e) (w 0xb741f185a50b3e 0x342c18085000e 0x176c065804900ee 0x6405e80830bda)) (q (w 0x5fc26240778a72 0x1312042c3df0366 0xa94139808516aa 0x9ac2d2408587be) (w 0x1bc11a806d16aa 0x1c16e8b73010a 0x1ec2f685db0b8e 0x2ba4131406d87be))) (q (q (w 0x7dc0bd82f1047a 0x22426c80c90b8e 0xb0c06385410a7e 0xf7c00085ed0bb6) (w 0x2f403b806d014e 0x20c06580190092 0x127401140198a72 0x1b600c82408093)) (q (w 0xddc1d083c107d5 0x101c1ab88ab0082 0x7fc0af834680df 0x13944d985310c86) (w 0x1b842c489bb115a 0x2b4c375871b0d8a 0x8ec33e89c90c4a 0x1ee0e582be80ef)))))) (q (q (q (q (q (w 0x1416488c70089 0x14bc06481fb0706 0x31c03685310392 0x1094054404582f6) (w 0x2b435c40838166 0xcac2038184810b 0x148c03684d915a6 0x2c6241818e815b)) (q (w 0x8c0e584a30089 0xe14064817b05e2 0x171c291806d0a5e 0x189c33d86df171e) (w 0x774232852300da 0x86c24180a907e2 0x2d6180856709b2 0x127405784a9021d))) (q (q (w 0x5ec01780230926 0x2d42e381dd0192 0x13642b380b107ca 0x2a410d84650bda) (w 0x17c2058c3010906 0x18c2cf80af0aae 0x6ac059850707ca 0x189c4e4871d0d8a)) (q (w 0x17b4291806d036a 0x2a41f883010aa2 0x2c4044821b0906 0x5ec06282fb005e) (w 0x25c05740b58b8e 0x20e24183e50106 0x25c0648049015d 0x11942f6859f0aae)))) (q (q (q (w 0x77424180a90436 0x2c404483010aa2 0x6d405a85c702f6 0x2c404480830a46) (w 0x141c0c74049816a 0x120c05880890092 0x1c6c0e386968093 0x8e17885e70046)) (q (w 0x2b434e84930e65 0x5ea041c0490bda 0x14c2056c0c504b2 0x1b4064852f001e) (w 0x88c442400f8a46 0x2d624a89428163 0x1ca061c4110011 0x9ec12f825d03e2))) (q (q (w 0x4cc109830c80e7 0x624065c277037a 0x38e19b813504fe 0x32e0c480cb0f31) (w 0x1c0d180e3080d 0x28414e80d704f6 0x45a071c00b00e6 0x182086c1770c12)) (q (w 0x1e240b5810f826a 0x2dc13d80e304b6 0x1cc050829d01ae 0xb743c440738016) (w 0xdf42e3807281c7 0x10c14e80d701c6 0x30c057800b0142 0x30e207825c80e7))))) (q (q (q (q (w 0x30c05b81f500c1 0x2c03980e306fa 0xa74050407384f6 0x712039c07301ae) (w 0x4d2061c04300fa 0x17b40e940e382d6 0x176c05b80dc8223 0x17b4088800704ba)) (q (w 0x136a08bc48304f6 0x96c05b806102de 0x1cc13d800704ba 0x96c07184da824f) (w 0x120c093807304f6 0x7040c6802481c7 0x46c021807d0186 0xaf402180e3022e))) (q (q (w 0x9ec005807309b6 0x4bc093805d00be 0x3fa005c0e30906 0x2e093800b03ea) (w 0x14cc0a582b30441 0xb1c1648a210022 0x50458f862d062e 0xbc0bd83bb0142)) (q (w 0x1b7430685c703ee 0x1c6c39186710cf2 0x2c24985e10e3a 0xbd40da806d0192) (w 0x4606a80c7018a 0x1e0c38e86710e4d 0x2c2e380e9005e 0xec00880c505ea)))) (q (q (q (w 0x3741f281e48023 0x120c2f6859d1666 0x31a012c1b50022 0x44241806d005a) (w 0x2fc53c871d0d92 0x31c06282f5004a 0x30404d40118b86 0x14022824707fe)) (q (w 0xe1432f86dd029a 0x2940a281dd0592 0x1a2423c871b0e42 0x28cc204815d0852) (w 0x32410e80890002 0x5ec17880c700da 0x171c0fb80e90076 0x35405081410016))) (q (q (w 0x1a002c0ff036a 0x1b24010402583ea 0x2bd4010c71d01ae 0x171c074817b1306) (w 0x1b40088379036a 0x3fc0128005017e 0x17b412b8390800b 0x23c0104025800a)) (q (w 0x171c0bd82f113fa 0xde405f806d018e 0x23c06b4021836a 0x95409a80cb05e2) (w 0x1c05f8a8b0346 0x31c02182d702f6 0x4400280250042 0x8416e82df057a)))))))) (q (q (q (q (q (q (q (w 0x160028011004a 0x1c8416486c10275 0x2874143868908f2 0x1b406480890002) (w 0xbc424a8141018e 0x7742e3817b043a 0x35405080ff0b0a 0xb740da878901ae)) (q (w 0x1194241801306fa 0xec0058011000a 0x2472010c0050906 0x8ac00980c7092a) (w 0x8405f878901ae 0x354008837d05ba 0x170c03680050906 0x242c05c88f6800b))) (q (q (w 0xc94230401191b2 0x5c42a48bc68043 0xe7c3348b170926 0x171c2308325067a) (w 0x2a2c1c884070656 0x96004800501fe 0x59a016c39f042d 0x131c2498045839a)) (q (w 0x101c0a1832b005a 0xe4454580b70952 0x171c01280050016 0x125451940258012) (w 0x170c01280fe80bb 0x9840b781b0804b 0x2e402c882680bf 0x9840b6805e80b3)))) (q (q (q (w 0x9424180fe80bf 0x1ce2d7845a804b 0x1f6002800b0531 0x53c46c80d90841) (w 0xe4400280250906 0x340c984868137 0x171c04d84a915fa 0x184241815d02da)) (q (w 0x2dc012807d03ea 0x2c424a837a8137 0x168c0f084188163 0x7440df837306de) (w 0x1454119810102aa 0x34c0a980b101ba 0xcac0fb80050016 0x7d4030815d02da))) (q (q (w 0x26c012807d080e 0xd5c4db40b9816e 0x2212058c57f0162 0x23e4060c05d1482) (w 0x2c410e85b50e06 0x7dc195816d0172 0x2c2e3840702ba 0x1f40fa8061000a)) (q (w 0x2c6012809b016e 0xd5c037850f0999 0x298405a805880df 0x94002800b00de) (w 0x1c0c47c801080b3 0x16410e85c70b6a 0x26c03e80050016 0x2c42028013004a))))) (q (q (q (q (w 0x1bc03a83668023 0x23e42e380c080b3 0x16410e85b50e06 0x101400887890082) (w 0x18404d80b10026 0x2c05b807d03ea 0xea002c025000a 0x1022005c0051516)) (q (w 0x4c41144011800a 0x107420d80a306a6 0x98402f816d019e 0xdf4005840b066a) (w 0x1454580110026 0x1e2002c5c3004a 0x122c54584070baa 0xaf2005c005000e))) (q (q (w 0x2a008c2df05ba 0x1400380110222 0x1400381f501fe 0x1e178883a800b) (w 0x171c0b3867502c1 0xcac002812301e2 0x120c54580a5080e 0x113c03b400b8b86)) (q (w 0xde40da8b9515aa 0x170c05f80c700da 0xcac00280a7018a 0x2c0be81f7080e) (w 0x84018400b8906 0x2424184070bda 0x42c26740118016 0x17b4009c3e51666)))) (q (q (q (w 0x2e24180110016 0x142e181df03b1 0x4624184070656 0x198447c813d03ed) (w 0x2940508293049e 0x8f416282f1014e 0x440bd80a7015e 0x460028a8b0b8e)) (q (w 0xcac0ef85c30089 0x248c1274021800a 0xa4c11e82c505e2 0x9605380a102f6) (w 0xb426384930042 0x171c2418407014a 0x4454584a91606 0xb92010c0050016))) (q (q (w 0x124c016c5b511f6 0x26da01dc8ef0836 0x1161ab803d02ea 0xb202cc36b0831) (w 0x14ac067805b008a 0x124c01281df0076 0x2bf419a800d00b2 0x101c05285c70042)) (q (w 0x12a458180050906 0x360088a8b0016 0x462f684830025 0x6fa004c00d0012) (w 0x23444c84013831a 0x14e42cb85990026 0x27402d812502e6 0xc9402a84cf03fa)))))) (q (q (q (q (q (w 0xc45818043002e 0x12a454585ed0b86 0x101c195800d0016 0x4e00284830012) (w 0x4342cb8599037d 0x1d4c092817301ae 0x6d404e805b0926 0x64053817b018e)) (q (w 0xc9402a84cf0992 0x2c0c0218013002e 0x17b42e180050062 0x12a4545800d0b8e) (w 0x120c00484070016 0x20ea004c00d0022 0x2407f400b839a 0x4614980a0801b))) (q (q (w 0x272a009c0090e29 0x1c1432f867d08a2 0x1c44184d10b6a 0x22ac388883b1022) (w 0x1e0ef8493092a 0x152a005c1df0015 0x184c11480cf0082 0x22ac1ab80d1136e)) (q (w 0x170c02e401791de 0x17743c18557002e 0x4c0fb80070016 0x14004800d0b8e) (w 0x1e00281df1262 0x1c8c3068acb0141 0xbc40fb84950bc2 0x1c053817b01aa)))) (q (q (q (w 0x162e38009000a 0x63a003c2d1065d 0xcc41c94009800a 0x2e47a86b10762) (w 0x177c1dc82f903be 0x1c1c0ef85b4801b 0xa843f240138e3a 0x8600281628033)) (q (w 0x1c1c2da82a10fb1 0xf14012c4b10e3a 0x210414088da805b 0x642da403194c2) (w 0x66018871d0e0e 0xbe400582a10fa9 0x156c1dc89fd14f2 0x5240b4400b8a76))) (q (q (w 0x235c2c3853d0756 0x26d404686430063 0x1c1c36e86ef1332 0x1c7438d871f0d92) (w 0x92c2ad853b0016 0x12ec01688eb0646 0x77c590400b86ca 0x6642080190077)) (q (w 0x7cc021c3dd1155 0x156c1ab8951008b 0x3202ac55714c2 0xd9425d80130a76) (w 0x20fa006c01900aa 0x6402a800d0076 0x112005c00b005a 0xc4272400d86ae))))) (q (q (q (q (w 0x1b2436e86ef1332 0x23c38e871b0e3e 0x92c17889fd172a 0x31c03683650976) (w 0x6d41bc80a9017e 0x171c010800b02f6 0x7da009c0050012 0x5ec00980a70116)) (q (w 0x2c05f8379036a 0x2400285c70042 0x1c01440098b86 0x37c07a83a3028e) (w 0x16d438289451282 0x245c0c381a6800f 0x594382870b15e2 0x2b1c021400b8522))) (q (q (w 0xc2449c401386ae 0x15f41ee40198026 0x1062009c0130032 0x134c1744019844a) (w 0x114403d40298416 0x90c08a867d0132 0x197c43088350ada 0x19f41218182805b)) (q (w 0xa2016c02d07e2 0x249402b802d0b5a 0x23e445988f70f06 0xa2427587050e06) (w 0x10f42c282890b6a 0x240fb800500c6 0xa62e388d90042 0x23dc1f884b70965)))) (q (q (q (w 0x1c1438188f907ce 0x140fb85b511b2 0xa24014892f0b8e 0x20a406c820e805b) (w 0x171c46c802d1056 0x1aa014c5c30052 0x19c22e846f01ce 0x15b404381c70a5a)) (q (w 0x127405680910ad6 0xfbc017817b0192 0x18ac320863f03ee 0xb601783ef0b62) (w 0x1b403188c50165 0x2bc0fb80c70152 0x242e3802f005a 0x31c0be80050152))) (q (q (w 0x20a016c029036a 0x7dc1f8809f0e36 0x2242e3817b005e 0x140548009005a) (w 0x170c01480c7018a 0x1404b80208053 0x92010c0290012 0x87c2d340258f7e)) (q (w 0x107413985150462 0xd1413d84db02ee 0x159c4b58943161a 0x14424984ad0fc6) (w 0x1f541f280eb05e2 0x11042548b490fc2 0x17b4002802502c6 0x171c01080290012))))))) (q (q (q (q (q (q (w 0xb140ad8988804b 0x170c0124029847a 0x1c6c36e800e804b 0x179c2378245048e) (w 0x1b40648023150e 0xfc406384d905e2 0x13141f2818e801f 0x171c0bd800f0926)) (q (w 0x84044800103ee 0x242f680c70092 0x170c00280250152 0x4002801e8003) (w 0x45414f83028003 0x2611288aa800b 0x219a007c001070d 0x3e00780218002))) (q (q (w 0x3c011c0010179 0xb600087e8804b 0xfa017c0011035 0x13fa018c20d0886) (w 0x11c201dc8ef0372 0x414129403f810a 0x433140438206 0x1d54021803e808b)) (q (w 0xe740cf403f8002 0x1d5418280810546 0xd72024c00100ae 0x115c18f82f70942) (w 0x16bc11f80730626 0x139c04a80f901fa 0xb4427089c5049a 0x25043aa803f0092)))) (q (q (q (w 0x18343828679128a 0x1c0c47c80570e1e 0x4b201fc0010b6a 0x862028c0010a82) (w 0x2bdc22d86390126 0x1db42d584d709aa 0xe641cd839509ce 0x1254018404d809a)) (q (w 0x12401f813f0086 0x1b0402b804d00a2 0x25044a2867911f2 0x1c14381870d0562) (w 0x200c45085b5006a 0xbc01284010eaa 0x172c01a40318002 0xc40178203074e))) (q (q (w 0xec00640318002 0x14241f28375007a 0xd141e1400d8d2a 0x2e940c883d504f2) (w 0x9c09e855705d6 0x1ab447c83f7093a 0x4006403b8002 0x6dc50081da801b)) (q (w 0x20c417585570322 0x222c0a8890b016a 0x21d40008509001a 0x227438188f90076) (w 0xc401285b50002 0xc60008206801b 0x4017819d0069 0x2abc0764035801a))))) (q (q (q (q (w 0x8b4025804f03c6 0xc4c100834f0cb6 0x249402387350232 0xb144f689fd11b6) (w 0x1d544228bd5047a 0xd40d0819d0002 0x6a006c02f001a 0x101a00dc001043a)) (q (w 0x7bc066819b0f6a 0xd60e784c7020e 0x3d42d7823b0015 0x191c00e829b04ca) (w 0x6b406f81590c22 0xee41158057022a 0x13ac3aa88031142 0x251406d8365005e))) (q (q (w 0x23e438589170e0a 0x400685b50e06 0xac249874c8017 0x2e9200ec0011376) (w 0x9c09e855701e6 0x3bc43a402b8002 0x16d438188f90056 0x1a54000800b0a1e)) (q (w 0x16141af400b8002 0x288c216402b8002 0x22640158bcb0002 0x222c05a85570eea) (w 0x4005800d0b0a 0x21145ea80288017 0x4841f940298002 0x29e410283b50176)))) (q (q (q (w 0x26540ca86431376 0x33400085851132 0x250436e870311f2 0x2c015c5b50e0a) (w 0xb34553400b801a 0x47401f8302801b 0x137437b853b0242 0xb2c44c89430bbe)) (q (w 0x70c1048755174e 0x2504479839909a2 0xc12017c0011126 0x43aa800d14f6) (w 0xe6440d858507a6 0x224c40188a111e6 0x1a006c0010a46 0x250c18e81210072))) (q (q (w 0x256447e89551236 0xbc006889d03ae 0x23e447982090386 0x1c0c4a089451192) (w 0x16d410187050e16 0x1d5425d80250802 0x134445088031036 0x1e000800b1126)) (q (w 0x1b7401380030239 0x29f40e181150c8e 0x124c090828d0d16 0xb2c4a185df068a) (w 0x1c143aa8ba71132 0x1c0c47c870b1192 0xe00088930b6a 0x1a432c85cb0051)))))) (q (q (q (q (q (w 0x197c4a2881b00ae 0x148c26881c30412 0x232438280cd0002 0x16d438188f90e16) (w 0x232447c82090006 0x6842da870b0e06 0x224c268881b000e 0x25ca001c0010016)) (q (w 0x405540078002 0x2112001c0030017 0x4401400d8002 0x9e00082e6804b) (w 0x215a014c00110e9 0x4449402f8002 0xee000889c8073 0x226201ec0011061))) (q (q (w 0x43aa403f8002 0x11e0008bd48087 0x2e9a024c0011719 0x419f404b8002) (w 0x13e00083a6809b 0x75a028c0011749 0x43ba40558002 0x166000819480af)) (q (w 0x8da02dc0010595 0x41fa405d8002 0x17e00180228003 0xa030c2ff0421) (w 0x4402f400383be 0x3ea001c003014e 0x7bc06687b50226 0x89425480190212)))) (q (q (q (w 0x5ac587810e8023 0xf4200cc00302de 0x46447e831103ba 0x1da41618047004e) (w 0x18342ce80190342 0x70c00682fd0e1e 0x2324268870311f2 0x9e00185b50e16)) (q (w 0x47c33e81810009 0xf4121877913e2 0x22cc17e81c3004e 0x1c2c38188c911f2) (w 0x12ec20885b50e0a 0xe4268800d0086 0x4420340058016 0x285a008c1cf0812))) (q (q (w 0x1c2c464803900aa 0x1aea013c70311f2 0x15615e83e103aa 0x15402fc449005d) (w 0x91c03f831b019e 0x13c40bc829f0cfa 0x106420d82ef068a 0x27f424985570096)) (q (w 0x454013814311b6 0x23e410481c300c2 0x1c1438587031192 0x1344021859d0b6a) (w 0xc01684a90072 0x46012800d0022 0xf446c8243116d 0xe400680250022))))) (q (q (q (q (w 0x16007800b000a 0x1a005c15d0005 0x10d40144005800a 0xbbc5a880e4801f) (w 0x2c0388037161e 0xdd45718065032e 0x4600183e50a0e 0xc0c882a50251)) (q (w 0x2c1138980804b 0xf9428381cf006a 0x4402080f700ba 0x14c0724011804a) (w 0x2c0388b0f16a2 0x141c1ba85751402 0x6a2012c00307ca 0x13fc0ab823303d2))) (q (q (w 0x89c00c82bd0316 0x73c01a859d0016 0x6600183e50a0e 0x9e001859d05dd) (w 0xcc0f681eb02a5 0xf94283802701ca 0x7b400a40278006 0xce40a98749044e)) (q (w 0xaf40b680e1006a 0x73c2ce800b080e 0x2e00183e50a0e 0x4c068857b002d) (w 0x240b1401591de 0x4400c800a8013 0x7c005c0050036 0x26002800b0012)))) (q (q (q (w 0x1dc40278025004d 0xf4121821d0052 0x34002801b0022 0x1d7a005c009008e) (w 0x7e402788ab0926 0x10e421380291502 0x24005802107e2 0xba004c00d000a)) (q (w 0xea004c009008a 0x1a005c0090056 0x23e400e803f002a 0x2401d85b50e06) (w 0x2003c0050016 0xad433e40018026 0xfc027805914f2 0x58a008c6dd0076))) (q (q (w 0xfc400880210002 0x3400280070042 0x16d438188f90e0a 0xa2000c00b0012) (w 0x4f42ab81771536 0xf446c88ad13e2 0x23e4459800b0002 0x3400285b50e06)) (q (w 0xa8401640018062 0x160ce80018002 0x2001cb3f0005 0x27a402d40018b96) (w 0x124c24e88c90052 0x12c2da89430e16 0x4002802d0542 0xbac0018050800b))))))))) (q (w 0x1410e805e8007 0x1e016800f005a 0x15c53c80030099 0x1bbc000803f0092) (w 0x16d438188f90e16 0x1c01d802d0542 0x23000a 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h62 h63 h64 h76 h114 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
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
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4045,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1120 7),Z2117,Z3323⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4138 u62 62),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1378,Z2366,Z3614⟩,⟨(R u6 Z650 6),(R u63 Z1552 63),(R Z2645 u123 123),Z3854⟩,⟨Z913,Z1860,(R Z2857 u127 127),Z3967⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4066,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1158,(R (R Z2222 u105 105) u123 123),Z3384⟩,⟨(R u65 Z405 65),(R u32 Z1394 32),(R u63 Z2396 63),Z3690⟩,⟨(R u7 Z706 7),(R u1 Z1653 1),(R Z2699 u114 114),Z3885⟩,⟨Z951,(R u70 Z1946 70),Z2907,Z3986⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4086,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u57 Z1226 57),(R u44 Z2239 44),Z3483⟩,⟨Z475,(R Z1475 u89 89),Z2464,Z3762⟩,⟨(R u32 Z758 32),(R Z1744 u114 114),(R u50 Z2760 50),Z3920⟩,⟨Z1001,(R u71 Z1993 71),(R (R Z3103 u108 108) u123 123),Z4006⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4118,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1320 u89 89) u122 122),(R u125 Z2316 125),Z3563⟩,⟨Z584,(R Z1528 u96 96),(R u50 Z2548 50),Z3806⟩,⟨Z856,Z1795,Z2813,Z3945⟩,⟨(R u6 Z1063 6),Z2048,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4051,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1127 7),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3333⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4144,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 Z1382 32),Z2371,Z3619⟩,⟨(R u70 Z664 70),(R (R Z1582 u96 96) u127 127),Z2680,Z3861⟩,⟨Z926,(R Z1875 u5 5),(R (R Z2881 u52 52) u64 64),Z3972⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4071,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u32 Z1178 32),(R u44 Z2227 44),Z3390⟩,⟨Z431,Z1410,Z2410,Z3710⟩,⟨(R u71 Z720 71),(R u65 Z1679 65),Z2710,Z3901⟩,⟨(R Z975 u52 52),Z1952,Z2911,Z3992⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4103,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1237,(R u44 Z2243 44),Z3508⟩,⟨Z484,(R u32 Z1484 32),(R Z2484 u108 108),Z3778⟩,⟨(R u1 Z798 1),Z1760,Z2781,Z3928⟩,⟨Z1019,(R u71 Z2002 71),(R u125 (R u121 Z3148 121) 125),Z4010⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4123,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1346 u59 59),Z2331,Z3569⟩,⟨Z599,(R Z1533 u96 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3826⟩,⟨Z866,Z1803,Z2819,Z3950⟩,⟨(R u70 Z1093 70),Z2060,Z3301,(R (R Z4030 u62 62) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4055,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1142 71),Z2170,Z3353⟩,⟨⟨(R u1 Z370 1),Z4155,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1386 32),Z2380,Z3642⟩,⟨(R u70 Z676 70),(R (R u32 Z1609 32) u64 64),Z2690,Z3866⟩,⟨Z933,(R u6 Z1909 6),Z2890,(R Z3976 u62 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4075 u62 62),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1196,(R u44 Z2231 44),Z3417⟩,⟨Z442,Z1428,Z2419,Z3735⟩,⟨(R u71 Z727 71),(R u50 Z1710 50),(R Z2722 u61 61),Z3907⟩,⟨Z981,(R u7 Z1968 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3996⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4108,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1293 u58 58),Z2289,Z3515⟩,⟨Z519,(R u32 Z1493 32),(R u57 (R u50 Z2490 50) 57),Z3786⟩,⟨Z814,Z1775,Z2794,Z3933⟩,⟨Z1031,Z2011,(R u125 Z3186 125),(R Z4016 u76 76)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4128,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1356,(R Z2355 u62 62),Z3575⟩,⟨Z619,(R u63 (R u32 Z1538 32) 63),(R (R Z2618 u52 52) u59 59),Z3830⟩,⟨(R Z894 u114 114),Z1837,(R u63 Z2824 63),Z3956⟩,⟨(R u70 Z1100 70),(R u57 Z2070 57),(R (R Z3312 u96 96) u127 127),Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4060,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1152 71),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3376⟩,⟨⟨(R u1 Z385 1),(R Z4160 u62 62),(R u1 Z385 1),(R u1 Z385 1)⟩,Z1390,(R u63 Z2388 63),Z3663⟩,⟨(R u7 Z694 7),(R (R u32 Z1613 32) u64 64),(R Z2694 u114 114),Z3881⟩,⟨Z942,(R u6 Z1924 6),Z2901,Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4081,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1215 u96 96),(R u44 Z2235 44),Z3445⟩,⟨(R Z468 u76 76),(R Z1451 u61 61),(R Z2434 u127 127),Z3746⟩,⟨(R u32 Z745 32),Z1730,Z2753,Z3912⟩,⟨Z994,(R u7 Z1977 7),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4000⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4113,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1312,(R Z2300 u61 61),Z3524⟩,⟨(R u44 Z534 44),Z1516,(R u57 Z2499 57),Z3792⟩,⟨Z845,Z1783,Z2807,Z3940⟩,⟨Z1043,Z2034,Z3200,(R Z4021 u76 76)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4134,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1374 u89 89) u123 123),Z2359,Z3591⟩,⟨(R u6 Z638 6),(R u63 (R u32 Z1544 32) 63),Z2630,Z3837⟩,⟨Z902,(R Z1849 u108 108),Z2839,Z3960⟩,⟨Z1110,(R u57 Z2078 57),Z3318,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4046 u62 62),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1122 7),(R Z2142 u58 58),Z3327⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4141,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1379,Z2367,Z3615⟩,⟨(R u6 Z651 6),(R u63 Z1553 63),(R (R Z2646 u113 113) u123 123),Z3858⟩,⟨Z916,Z1866,(R Z2858 u127 127),Z3968⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4067,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1163,(R u44 Z2224 44),Z3385⟩,⟨(R (R Z417 u89 89) u105 105),Z1395,(R u63 Z2398 63),Z3696⟩,⟨Z709,(R u1 Z1655 1),Z2700,Z3886⟩,⟨Z952,(R u70 Z1949 70),Z2908,Z3987⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4087,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u57 Z1229 57),(R u44 Z2240 44),Z3496⟩,⟨Z478,Z1481,Z2469,Z3763⟩,⟨(R (R Z786 u76 76) u96 96),(R Z1745 u114 114),(R u50 Z2765 50),Z3923⟩,⟨Z1002,(R u71 Z1994 71),(R u125 (R u121 Z3136 121) 125),Z4007⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4119,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1322,(R Z2324 u105 105),Z3564⟩,⟨Z590,(R Z1529 u96 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3817⟩,⟨(R u50 Z858 50),Z1798,(R u63 Z2814 63),Z3946⟩,⟨(R u6 Z1069 6),Z2051,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4052,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1129 7),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3335⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4145 u62 62),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1383,Z2372,Z3620⟩,⟨(R u70 Z670 70),(R (R Z1583 u96 96) u127 127),Z2681,Z3862⟩,⟨Z928,Z1880,(R Z2882 u52 52),Z3973⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4072,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u32 Z1181 32),(R u44 Z2228 44),Z3408⟩,⟨Z433,Z1416,Z2412,Z3712⟩,⟨(R u71 Z721 71),Z1693,Z2713,(R Z3904 u76 76)⟩,⟨(R Z976 u52 52),(R u7 Z1962 7),(R u57 Z2926 57),Z3993⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4104,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1269,Z2276,Z3509⟩,⟨Z512,Z1486,Z2485,Z3780⟩,⟨(R u1 Z804 1),Z1763,Z2782,Z3929⟩,⟨Z1022,(R u71 Z2003 71),(R u125 (R u121 Z3149 121) 125),(R Z4011 u62 62)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4124,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1347 u59 59),Z2333,Z3570⟩,⟨(R Z601 u5 5),Z1534,Z2594,Z3827⟩,⟨Z873,Z1826,(R u63 Z2820 63),Z3951⟩,⟨(R u70 Z1095 70),Z2061,Z3302,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4057,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1144 71),Z2181,Z3372⟩,⟨⟨(R u1 Z373 1),(R Z4156 u62 62),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1387 32),Z2382,Z3644⟩,⟨(R u70 Z677 70),(R (R u32 Z1610 32) u64 64),Z2691,Z3868⟩,⟨Z935,(R u6 Z1912 6),Z2892,(R Z3979 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4078,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1202,(R u44 Z2232 44),Z3434⟩,⟨Z443,Z1436,Z2421,Z3737⟩,⟨(R u71 Z729 71),Z1715,(R Z2725 u61 61),Z3908⟩,⟨Z984,(R u7 Z1971 7),Z3052,Z3997⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4109,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1295 u58 58),Z2294,Z3517⟩,⟨(R Z521 u76 76),Z1512,(R u57 (R u50 Z2493 50) 57),Z3787⟩,⟨(R u65 Z821 65),Z1777,(R Z2800 u114 114),Z3934⟩,⟨Z1035,Z2025,(R u125 Z3187 125),(R Z4017 u76 76)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4129,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1370 u89 89) u123 123),Z2356,Z3577⟩,⟨(R Z627 u69 69),(R u32 Z1540 32),(R Z2620 u59 59),Z3832⟩,⟨(R Z896 u114 114),Z1838,Z2829,Z3957⟩,⟨(R u70 Z1102 70),(R u57 Z2072 57),(R (R Z3313 u96 96) u127 127),Z4037⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4061 u62 62),Z35,Z35⟩,(R u71 Z1153 71),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3378⟩,⟨⟨Z391,Z4162,Z391,Z391⟩,Z1391,(R u63 Z2392 63),Z3665⟩,⟨(R u7 Z695 7),Z1640,(R Z2695 u114 114),Z3882⟩,⟨Z945,(R u6 Z1925 6),Z2902,Z3983⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4082,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1220 57),(R u44 Z2236 44),Z3446⟩,⟨(R Z469 u76 76),(R Z1452 u61 61),Z2435,Z3756⟩,⟨(R u32 Z749 32),Z1741,(R u50 Z2754 50),Z3916⟩,⟨Z995,(R u7 Z1978 7),(R (R Z3100 u122 122) u123 123),Z4003⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4114,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1317 u89 89) u122 122),(R Z2301 u61 61),Z3545⟩,⟨(R u44 Z540 44),Z1517,(R u57 Z2502 57),Z3801⟩,⟨Z847,Z1786,(R u63 Z2808 63),Z3942⟩,⟨(R Z1055 u69 69),Z2042,(R Z3210 u122 122),(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4135,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1375,Z2360,Z3593⟩,⟨(R u6 Z641 6),(R u63 Z1547 63),(R (R Z2641 u113 113) u123 123),Z3839⟩,⟨Z905,(R Z1850 u108 108),Z2844,Z3961⟩,⟨(R u7 Z1113 7),(R u57 Z2080 57),Z3319,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4048,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1124 7),Z2161,Z3328⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4142,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1380 32),Z2368,Z3616⟩,⟨(R u6 Z653 6),Z1571,Z2678,Z3859⟩,⟨Z919,Z1869,Z2859,Z3969⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4068,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u32 Z1168 32),(R u44 Z2225 44),Z3386⟩,⟨Z421,Z1403,Z2404,Z3707⟩,⟨(R u71 Z714 71),(R u65 Z1670 65),Z2703,Z3897⟩,⟨Z953,(R u70 Z1950 70),Z2909,Z3988⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4088 u62 62),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u57 Z1234 57),(R u44 Z2241 44),Z3500⟩,⟨Z480,(R u32 Z1482 32),(R Z2482 u108 108),Z3775⟩,⟨Z792,Z1746,(R u50 Z2766 50),Z3924⟩,⟨Z1003,(R u71 Z1997 71),(R u125 (R u121 Z3137 121) 125),Z4008⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4120,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1344 u59 59),Z2329,Z3566⟩,⟨Z593,(R Z1530 u96 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3823⟩,⟨(R u50 Z860 50),Z1799,(R u63 Z2815 63),Z3947⟩,⟨(R u6 Z1077 6),Z2054,(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4053,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1130 7),(R (R Z2168 u105 105) u122 122),Z3339⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4153,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1384,Z2374,Z3632⟩,⟨(R u70 Z673 70),(R (R Z1584 u96 96) u127 127),Z2682,Z3863⟩,⟨Z929,(R Z1900 u69 69),(R Z2883 u64 64),Z3974⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4073,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1186,(R u44 Z2229 44),Z3412⟩,⟨Z437,(R (R Z1422 u76 76) u96 96),Z2413,Z3716⟩,⟨(R u71 Z723 71),(R u50 Z1701 50),Z2716,Z3905⟩,⟨(R Z977 u52 52),(R u7 Z1965 7),(R u57 Z2927 57),Z3994⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4105,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1291 u58 58),Z2285,Z3510⟩,⟨Z513,Z1487,(R Z2486 u108 108),Z3783⟩,⟨(R u1 Z806 1),Z1768,Z2783,Z3931⟩,⟨(R Z1025 u5 5),(R u71 Z2004 71),(R u125 (R u121 Z3150 121) 125),(R Z4012 u62 62)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4126,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1348 u59 59),Z2334,Z3572⟩,⟨(R Z602 u5 5),(R u32 Z1535 32),(R (R Z2615 u52 52) u59 59),Z3828⟩,⟨Z876,Z1828,(R u63 Z2821 63),Z3952⟩,⟨(R u70 Z1097 70),Z2063,Z3304,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4058,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1146 71),(R Z2196 u59 59),Z3373⟩,⟨⟨(R u1 Z376 1),Z4158,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u32 Z1388 32),(R u63 Z2385 63),Z3645⟩,⟨(R u70 Z679 70),(R (R u32 Z1611 32) u64 64),Z2692,Z3875⟩,⟨Z937,(R u6 Z1915 6),Z2893,(R Z3980 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4079,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1210 u96 96),(R u44 Z2233 44),Z3437⟩,⟨Z457,Z1439,(R Z2432 u127 127),Z3739⟩,⟨(R u71 Z730 71),Z1721,(R Z2726 u61 61),Z3910⟩,⟨Z985,(R u7 Z1973 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3998⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4110,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1307,(R Z2297 u61 61),Z3519⟩,⟨(R Z522 u76 76),Z1513,(R u57 (R u50 Z2496 50) 57),Z3789⟩,⟨(R u65 Z830 65),Z1778,(R Z2801 u114 114),(R Z3935 u62 62)⟩,⟨Z1037,Z2028,(R u125 Z3188 125),(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4130 u62 62),(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1371 u89 89) u123 123),Z2357,Z3579⟩,⟨(R Z628 u69 69),(R u63 (R u32 Z1541 32) 63),Z2626,Z3833⟩,⟨(R Z897 u114 114),(R Z1846 u108 108),Z2833,Z3958⟩,⟨(R u70 Z1103 70),(R u57 Z2074 57),(R (R Z3314 u96 96) u127 127),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4063,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1155 71),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3380⟩,⟨⟨(R u65 Z396 65),(R Z4163 u62 62),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1392 32),(R u63 Z2394 63),Z3668⟩,⟨(R u7 Z701 7),(R u1 Z1644 1),(R Z2696 u114 114),Z3883⟩,⟨Z947,(R u70 Z1938 70),Z2903,Z3984⟩⟩,⟨⟨⟨Z161,Z4084,Z161,Z161⟩,(R u57 Z1223 57),(R u44 Z2237 44),Z3465⟩,⟨Z472,(R Z1453 u61 61),(R Z2459 u64 64),Z3757⟩,⟨(R u32 Z751 32),(R Z1742 u114 114),Z2757,Z3917⟩,⟨Z998,(R u71 Z1988 71),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4004⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4115,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1318 u89 89) u122 122),(R Z2302 u61 61),Z3550⟩,⟨(R u44 Z545 44),Z1525,(R u57 Z2503 57),Z3803⟩,⟨(R u50 Z849 50),Z1789,(R u63 Z2811 63),(R Z3943 u76 76)⟩,⟨Z1057,Z2043,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4136,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u32 Z1376 32),Z2361,Z3596⟩,⟨(R u6 Z644 6),(R u63 Z1549 63),(R (R Z2642 u113 113) u123 123),Z3840⟩,⟨Z907,(R Z1851 u108 108),Z2845,Z3963⟩,⟨(R u7 Z1116 7),(R u57 Z2081 57),Z3320,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4049,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1126 7),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3331⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4143,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 Z1381 32),Z2369,Z3617⟩,⟨(R u70 Z661 70),Z1572,Z2679,Z3860⟩,⟨Z924,(R Z1874 u5 5),(R (R Z2880 u52 52) u64 64),Z3971⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4069,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u32 Z1174 32),(R u44 Z2226 44),Z3388⟩,⟨Z424,Z1405,Z2409,Z3708⟩,⟨(R u71 Z717 71),(R u65 Z1673 65),Z2704,Z3900⟩,⟨(R Z973 u52 52),(R u70 Z1951 70),Z2910,Z3991⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4102,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1235 57),(R u44 Z2242 44),Z3501⟩,⟨Z481,(R u32 Z1483 32),(R Z2483 u108 108),Z3776⟩,⟨(R u1 Z795 1),Z1754,(R Z2777 u62 62),Z3927⟩,⟨Z1013,(R u71 Z2000 71),(R u125 (R u121 Z3138 121) 125),Z4009⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4121 u62 62),(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1345 u59 59),Z2330,Z3568⟩,⟨Z596,(R Z1531 u96 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3824⟩,⟨(R u50 Z863 50),(R u44 Z1801 44),(R u63 Z2817 63),Z3949⟩,⟨(R u70 Z1086 70),Z2059,(R u63 (R (R Z3237 u59 59) u61 61) 63),(R Z4029 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4054,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1139 71),(R (R Z2169 u108 108) u122 122),Z3341⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4154,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1385,Z2377,Z3641⟩,⟨(R u70 Z674 70),(R u32 Z1601 32),Z2683,Z3864⟩,⟨Z931,(R Z1901 u69 69),(R (R Z2884 u52 52) u64 64),(R Z3975 u62 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4074,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1193,(R u44 Z2230 44),Z3415⟩,⟨Z440,(R (R Z1426 u76 76) u96 96),Z2415,Z3722⟩,⟨(R u71 Z726 71),(R u50 Z1707 50),(R Z2721 u61 61),Z3906⟩,⟨Z979,(R u7 Z1967 7),(R u57 Z2928 57),Z3995⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4107,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1292 u58 58),Z2287,Z3512⟩,⟨Z516,(R u32 Z1492 32),(R Z2487 u108 108),Z3784⟩,⟨(R u1 Z811 1),Z1774,Z2793,Z3932⟩,⟨(R Z1027 u5 5),Z2005,(R (R u125 Z3155 125) u127 127),(R Z4015 u76 76)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4127,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1353,Z2336,Z3574⟩,⟨Z607,(R u32 Z1537 32),(R (R Z2616 u52 52) u59 59),Z3829⟩,⟨Z882,Z1829,(R u63 Z2823 63),Z3955⟩,⟨(R u70 Z1099 70),(R u57 Z2067 57),Z3307,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4059,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1150 71),Z2214,Z3375⟩,⟨⟨(R u1 Z383 1),Z4159,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1389,Z2386,Z3661⟩,⟨(R u7 Z688 7),(R (R u32 Z1612 32) u64 64),Z2693,Z3880⟩,⟨Z939,(R u6 Z1921 6),Z2897,Z3981⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4080,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1213 u96 96),(R u44 Z2234 44),Z3443⟩,⟨Z466,(R Z1450 u61 61),(R Z2433 u127 127),Z3741⟩,⟨(R u71 Z732 71),Z1724,(R Z2749 u113 113),Z3911⟩,⟨Z986,(R u7 Z1976 7),Z3096,Z3999⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4111 u62 62),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1309,(R Z2299 u61 61),Z3521⟩,⟨Z528,Z1514,(R u57 (R u50 Z2497 50) 57),Z3791⟩,⟨(R (R Z840 u89 89) u113 113),Z1780,Z2806,(R Z3936 u62 62)⟩,⟨Z1041,Z2033,(R u125 Z3192 125),(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4132,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1372 u89 89) u123 123),Z2358,Z3589⟩,⟨(R u6 Z635 6),(R u63 (R u32 Z1543 32) 63),Z2627,Z3835⟩,⟨Z898,(R Z1847 u108 108),Z2838,Z3959⟩,⟨Z1105,(R u57 Z2076 57),Z3317,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4065,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1156 71),(R (R Z2221 u108 108) u123 123),Z3382⟩,⟨⟨(R u65 Z399 65),(R Z4165 u62 62),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1393 32),Z2395,Z3689⟩,⟨(R u7 Z704 7),(R u1 Z1647 1),(R Z2697 u114 114),Z3884⟩,⟨Z950,(R u70 Z1944 70),Z2906,Z3985⟩⟩,⟨⟨⟨Z163,Z4085,Z163,Z163⟩,(R u57 Z1225 57),(R u44 Z2238 44),Z3467⟩,⟨Z474,(R Z1454 u61 61),Z2463,Z3758⟩,⟨(R u32 Z755 32),(R Z1743 u114 114),(R u50 Z2759 50),Z3918⟩,⟨Z1000,(R u71 Z1991 71),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4005⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4117,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1319 u89 89) u122 122),(R u125 Z2305 125),Z3555⟩,⟨Z548,Z1526,(R u57 Z2505 57),Z3805⟩,⟨(R u50 Z854 50),Z1794,Z2812,(R Z3944 u76 76)⟩,⟨(R u6 Z1060 6),Z2045,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z4024 u76 76)⟩⟩,⟨⟨⟨Z315,Z4137,Z315,Z315⟩,Z1377,Z2362,Z3613⟩,⟨(R u6 Z647 6),(R u63 Z1550 63),(R (R Z2644 u113 113) u123 123),Z3841⟩,⟨Z911,Z1854,(R Z2856 u127 127),Z3964⟩,⟨(R u7 Z1118 7),(R u57 Z2083 57),Z3321,Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
