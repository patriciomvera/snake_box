import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1643516 : Store4 := (node (node (node (node (node (lf 0x810108044012) (lf 0x27c03f01d00d805c01e) (lf 62129856897103) (lf 0x810108044012)) (node (lf 4093878293) (lf 0x1b00d00648318188088) (lf 0x8003fc1dc0be) (lf 4093878293)) (node (lf 26940786663461) (lf 745555) (lf 3178833) (lf 26940786663461)) (node (lf 483379) (lf 0x2000e106f03601a00a0) (lf 0x7502600d4018) (lf 483379))) (node (node (lf 0x87013805c01e) (lf 0x1fc0bf05d02d815c09e) (lf 0x7f83c41de0af) (lf 0x87013805c01e)) (node (lf 6375858207) (lf 5167996997) (lf 3350935) (lf 6375858207)) (node (lf 0x5d82bc1560a3) (lf 0x2b405e02e016c0a401a) (lf 3375461) (lf 0x5d82bc1560a3)) (node (lf 0x26c03e01c00dc064016) (lf 0xb201b0088024) (lf 0x7502d80d4036) (lf 0x26c03e01c00dc064016))) (node (node (lf 204821) (lf 13624713411) (lf 0x17003881b00a0030) (lf 204821)) (node (lf 15100813469) (lf 5436465227) (lf 3162395) (lf 15100813469)) (node (lf 15906218149) (lf 6510321741) (lf 3441009) (lf 15906218149)) (node (lf 12416639145) (lf 16175145129) (lf 1966192) (lf 12416639145))) (node (node (lf 50031738707987) (lf 1630279) (lf 17248886969) (lf 50031738707987)) (node (lf 95119098552483) (lf 0x1dc0de068033c1940c6) (lf 3522869) (lf 95119098552483)) (node (lf 12819226791) (lf 0x7f83841be09f) (lf 3441021) (lf 12819226791)) (node (lf 0x5e02ec15409a) (lf 7584194667) (lf 0x5e02ec15409a) (lf 0x5e02ec15409a)))) (node (node (node (lf 13020446866) (lf 12819325087) (lf 69826438324327) (lf 13020446866)) (node (lf 12684861595) (lf 1663051) (lf 17249067233) (lf 12684861595)) (node (lf 97318121824393) (lf 0xaa01700a4044) (lf 3473749) (lf 97318121824393)) (node (lf 3691405347) (lf 811075) (lf 0x6402a0090028) (lf 3691405347))) (node (node (lf 13825851550) (lf 17248542905) (lf 0x7f83bc1d60cf) (lf 13825851550)) (node (lf 14966595743) (lf 7315497029) (lf 3547567) (lf 14966595743)) (node (lf 0xba05702b01560a2) (lf 0x6f836c19609b) (lf 3359079) (lf 0xba05702b01560a2)) (node (lf 0x5c02dc14c096) (lf 0x7783a41ce0a7) (lf 0x7302e80cc03a) (lf 0x5c02dc14c096))) (node (node (lf 87421443301523) (lf 4899512387) (lf 0x2000f107703b01d00b0) (lf 87421443301523)) (node (lf 6644129827) (lf 6375989319) (lf 3277089) (lf 6644129827)) (node (lf 4228259887) (lf 0x7083741b609d) (lf 3391859) (lf 4228259887)) (node (lf 1515673) (lf 61030076801099) (lf 0x7803680e005a) (lf 1515673))) (node (node (lf 0x6d827c13a09b) (lf 0x73833c1920c7) (lf 25502253116) (lf 0x6d827c13a09b)) (node (lf 1368103) (lf 62128917192781) (lf 3522871) (lf 1368103)) (node (lf 1450033) (lf 0xfe070037c19c09e) (lf 3359103) (lf 1450033)) (node (lf 4094124061) (lf 925805) (lf 4094124061) (lf 4094124061)))) (node (node (node (lf 13423018121) (lf 17114325175) (lf 0x7883bc1d60e7) (lf 13423018121)) (node (lf 14832378013) (lf 0x6d833c19a0cb) (lf 2105585) (lf 14832378013)) (node (lf 0x1d00b80548298148088) (lf 0xaa0170088014) (lf 3391835) (lf 0x1d00b80548298148088)) (node (lf 3422855189) (lf 7181459491) (lf 0x7502a00d4028) (lf 3422855189))) (node (node (lf 10403094675) (lf 0x10005f02f01700a0) (lf 0x1fc0f007783a81cc0ce) (lf 10403094675)) (node (lf 12819095703) (lf 15906480331) (lf 3260685) (lf 12819095703)) (node (lf 7315365933) (lf 0x6e036c19409a) (lf 3359083) (lf 7315365933)) (node (lf 3825655833) (lf 0x7703a01ce0a6) (lf 0x7303200cc048) (lf 3825655833))) (node (node (lf 0x5b0278130097) (lf 5167980613) (lf 811091) (lf 0x5b0278130097)) (node (lf 93469629776035) (lf 14966989007) (lf 3309867) (lf 93469629776035)) (node (lf 7449600047) (lf 69825498701915) (lf 3539315) (lf 7449600047)) (node (lf 0x27403e01e00ec06402a) (lf 0x7783b41d60cb) (lf 0x7803800e0060) (lf 0x27403e01e00ec06402a))) (node (node (lf 0x6d82ec13e09b) (lf 44535120453701) (lf 69826438225983) (lf 0x6d82ec13e09b)) (node (lf 0x5b82bc1520a7) (lf 0x78834419e0c9) (lf 3440955) (lf 0x5b82bc1520a7)) (node (lf 11879702701) (lf 0x16003081780b8020) (lf 3473791) (lf 11879702701)) (node (lf 12685107373) (lf 0x7883b41d60ad) (lf 12685107373) (lf 12685107373)))) (node (node (node (lf 1417373) (lf 0x7f82fc1760b7) (lf 0x7f83c41de0e7) (lf 1417373)) (node (lf 4228112411) (lf 0x75836c19e0cb) (lf 3187075) (lf 4228112411)) (node (lf 0x25406a01700b0056022) (lf 14564270233) (lf 3408225) (lf 0x25406a01700b0056022)) (node (lf 0x13401e00c8048014) (lf 0xb201b00c4044) (lf 0x6402d8090036) (lf 0x13401e00c8048014))) (node (node (lf 1677893651) (lf 4765294659) (lf 0x1fc0f0077839819c0ae) (lf 1677893651)) (node (lf 1318945) (lf 14832738501) (lf 3244303) (lf 1318945)) (node (lf 15906218155) (lf 6510321755) (lf 3285391) (lf 15906218155)) (node (lf 12416639145) (lf 0x7883a41ce0a9) (lf 1785946) (lf 12416639145))) (node (node (lf 0x1b00b80500264128088) (lf 0x66032018a0c2) (lf 2105577) (lf 0x1b00b80500264128088)) (node (lf 3020234789) (lf 16040714443) (lf 3391797) (lf 3020234789)) (node (lf 16040468655) (lf 0x70837c1b60cf) (lf 3219847) (lf 16040468655)) (node (lf 0x5f82ec15609b) (lf 0xee07603ac1940aa) (lf 0x7f03980fc066) (lf 0x5f82ec15609b))) (node (node (lf 1286173) (lf 0x6c832418e089) (lf 0x17e03f81b80bc03e) (lf 1286173)) (node (lf 0x7382dc14e0a3) (lf 0x7883841a20c9) (lf 3342663) (lf 0x7382dc14e0a3)) (node (lf 16174686381) (lf 0x7083641a20a1) (lf 1245208) (lf 16174686381)) (node (lf 69823216705591) (lf 1957999) (lf 69823216705591) (lf 69823216705591))))) (node (node (node (node (lf 1335443) (lf 0x27c07e01f80e805c01e) (lf 62129856897071) (lf 1335443)) (node (lf 6241624093) (lf 0x1d00d00648318188088) (lf 0x8003fc1bc0be) (lf 6241624093)) (node (lf 0x25003801800a404c024) (lf 680003) (lf 3375445) (lf 0x25003801800a404c024)) (node (lf 417827) (lf 0x2000e106e03601a00a0) (lf 0x7802600e0018) (lf 417827))) (node (node (lf 1433759) (lf 12819341489) (lf 0x7f83bc1d60e7) (lf 1433759)) (node (lf 10805829787) (lf 5436448837) (lf 3449251) (lf 10805829787)) (node (lf 0x7582bc1560a3) (lf 0x2b405c02d814809401a) (lf 3391845) (lf 0x7582bc1560a3)) (node (lf 0x26c03801b80c804c016) (lf 1892455) (lf 0x7802d80e0036) (lf 0x26c03801b80c804c016))) (node (node (lf 237589) (lf 13624729795) (lf 0x8083c41d20d1) (lf 237589)) (node (lf 15100813465) (lf 6376005711) (lf 3195163) (lf 15100813465)) (node (lf 15906349229) (lf 6510321693) (lf 3457393) (lf 15906349229)) (node (lf 12416639129) (lf 15638012073) (lf 2080894) (lf 12416639129))) (node (node (lf 0x23403a00f0070036012) (lf 56630151028807) (lf 15638143161) (lf 0x23403a00f0070036012)) (node (lf 11275640994) (lf 1712209) (lf 3359031) (lf 11275640994)) (node (lf 16040452263) (lf 0x7f837c1b60cf) (lf 3473789) (lf 16040452263)) (node (lf 0x5f02ec15409a) (lf 7584194667) (lf 0x5f02ec15409a) (lf 0x5f02ec15409a)))) (node (node (node (lf 40134926082057) (lf 17114325179) (lf 69826438291535) (lf 40134926082057)) (node (lf 14832345243) (lf 58829040083011) (lf 2105599) (lf 14832345243)) (node (lf 0x7482c4152089) (lf 0xaa01700a4014) (lf 3490133) (lf 0x7482c4152089)) (node (lf 3691405331) (lf 811043) (lf 1376296) (lf 3691405331))) (node (node (lf 1812111379) (lf 12819243169) (lf 0x7f83bc1d60af) (lf 1812111379)) (node (lf 10671579287) (lf 14027432139) (lf 3383707) (lf 10671579287)) (node (lf 0xea05702b01560a2) (lf 0x6f03701b60ca) (lf 3408231) (lf 0xea05702b01560a2)) (node (lf 0x5f02dc14c096) (lf 0x74839c18e0a7) (lf 0x7802e80e003a) (lf 0x5f02dc14c096))) (node (node (lf 0x5b826412e093) (lf 5167947843) (lf 0x2000f107703b01a00b0) (lf 0x5b826412e093)) (node (lf 11208532131) (lf 7449862223) (lf 3408169) (lf 11208532131)) (node (lf 4228243499) (lf 0x6e836819809c) (lf 3424627) (lf 4228243499)) (node (lf 12416524441) (lf 61030076801067) (lf 0x7f03680fc05a) (lf 12416524441))) (node (node (lf 0x6d82ec13a09b) (lf 0x73833c18e0c3) (lf 25502122044) (lf 0x6d82ec13a09b)) (node (lf 56628003282983) (lf 62128917192777) (lf 3178809) (lf 56628003282983)) (node (lf 62125695672361) (lf 1843297) (lf 3383707) (lf 62125695672361)) (node (lf 499771) (lf 893005) (lf 499771) (lf 499771)))) (node (node (node (lf 13423149193) (lf 17114325167) (lf 0x7f83c41de0eb) (lf 13423149193)) (node (lf 12684861589) (lf 0x6d83341960c3) (lf 2105569) (lf 12684861589)) (node (lf 0x1d00b805802a414c088) (lf 15101272265) (lf 3440987) (lf 0x1d00b805802a414c088)) (node (lf 0x13401e00e0064024) (lf 7315677253) (lf 0x7802a00e0028) (lf 0x13401e00e0064024))) (node (node (lf 10403111059) (lf 0x10005f02f01600a0) (lf 0x1fc0f007783a81cc0ae) (lf 10403111059)) (node (lf 14966579351) (lf 14027432133) (lf 3293453) (lf 14966579351)) (node (lf 11879686315) (lf 0x6f036c19409a) (lf 3391851) (lf 11879686315)) (node (lf 31339772715033) (lf 0x74039c18c0a6) (lf 0x7503200d4048) (lf 31339772715033))) (node (node (lf 0x5b027812e092) (lf 598085) (lf 811059) (lf 0x5b027812e092)) (node (lf 1351717) (lf 16040730831) (lf 3178801) (lf 1351717)) (node (lf 11879702699) (lf 69825498701903) (lf 3252619) (lf 11879702699)) (node (lf 0x27403e01e00ec06401a) (lf 0x7783ac1960ab) (lf 0x7f03800fc060) (lf 0x27403e01e00ec06401a))) (node (node (lf 0x6d82ec136093) (lf 0x1480280124088008) (lf 0xbf01fc0dc05e) (lf 0x6d82ec136093)) (node (lf 0x7382bc1520a7) (lf 0x7883841a20cf) (lf 3522875) (lf 0x7382bc1520a7)) (node (lf 11879702697) (lf 0x16003081780a0020) (lf 92369177608216) (lf 11879702697)) (node (lf 12685107357) (lf 0x7803b41d40cc) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 1679517) (lf 0x7f82fc1760af) (lf 0x7883bc1ce0cf) (lf 1679517)) (node (lf 6375596059) (lf 0x75836c1960c3) (lf 3195139) (lf 6375596059)) (node (lf 0x5d82bc15a0ab) (lf 0x700364190098) (lf 3440993) (lf 0x5d82bc15a0ab)) (node (lf 0x13401e00e0048014) (lf 0xb201b00c4024) (lf 1490998) (lf 0x13401e00e0048014))) (node (node (lf 1946329107) (lf 6644342851) (lf 1974385) (lf 1946329107)) (node (lf 0x1200108078038018) (lf 15906611405) (lf 3260687) (lf 0x1200108078038018)) (node (lf 12685025453) (lf 53332555816989) (lf 3309935) (lf 12685025453)) (node (lf 12416639129) (lf 15638257865) (lf 1835104) (lf 12416639129))) (node (node (lf 1269787) (lf 13423386818) (lf 2105561) (lf 1269787)) (node (lf 3020234789) (lf 14966972615) (lf 3424565) (lf 3020234789)) (node (lf 11745452199) (lf 0x7f83841be0db) (lf 3375485) (lf 11745452199)) (node (lf 0x5f02f01760aa) (lf 0x7603ac1940aa) (lf 0x7803a80e006a) (lf 0x5f02f01760aa))) (node (node (lf 6241361947) (lf 0x7483441920c5) (lf 0x8083fc1be0bf) (lf 6241361947)) (node (lf 0xb605702a014e0a2) (lf 0xe006883381980c8) (lf 3457353) (lf 0xb605702a014e0a2)) (node (lf 16174686377) (lf 0x2000e106f03701b00d0) (lf 0x6d02600b4018) (lf 16174686377)) (node (lf 69823216705583) (lf 62129856929895) (lf 69823216705583) (lf 69823216705583))))) (node (node (node (node (lf 1597587) (lf 12819325111) (lf 69826572574799) (lf 1597587)) (node (lf 10805813403) (lf 0x1d00d8068032418c088) (lf 0x7f83b81bc0be) (lf 10805813403)) (node (lf 0x25003801800a404c008) (lf 679955) (lf 3391829) (lf 0x25003801800a404c008)) (node (lf 417811) (lf 843875) (lf 0x5b02a006c028) (lf 417811))) (node (node (lf 1695903) (lf 12819308721) (lf 0x7783ac1ce0cf) (lf 1695903)) (node (lf 10805829783) (lf 6241787981) (lf 3482023) (lf 10805829783)) (node (lf 0x7582ec15e0ab) (lf 0x2b405e02d814809401a) (lf 3424613) (lf 0x7582ec15e0ab)) (node (lf 0x5f02e016e0a6) (lf 0x166037019c0c4046) (lf 0x7f02d80fc036) (lf 0x5f02e016e0a6))) (node (node (lf 10470203538) (lf 0x6503181880c3) (lf 0x7883a41a20b1) (lf 10470203538)) (node (lf 0xe00508278138098) (lf 7449747535) (lf 3277083) (lf 0xe00508278138098)) (node (lf 0x1d80bc05802b41540a4) (lf 761885) (lf 3482023) (lf 0x1d80bc05802b41540a4)) (node (lf 12416524441) (lf 0xf007483981900a8) (lf 0x7003680c005a) (lf 12416524441))) (node (node (lf 0x23405a00f0070036012) (lf 0x146027012008e042) (lf 0x8003a01b00b8) (lf 0x23405a00f0070036012)) (node (lf 11544076450) (lf 62128917192783) (lf 3408183) (lf 11544076450)) (node (lf 16040583343) (lf 0x7f837c1b609f) (lf 3506557) (lf 16040583343)) (node (lf 1548349) (lf 893035) (lf 1548349) (lf 1548349)))) (node (node (node (lf 0x6482a4132089) (lf 12819292335) (lf 69826438291503) (lf 0x6482a4132089)) (node (lf 10805813397) (lf 58829979607107) (lf 17249067233) (lf 10805813397)) (node (lf 0x1d00b805802a414c0a4) (lf 0xaa0148088014) (lf 3539285) (lf 0x1d00b805802a414c0a4)) (node (lf 4094058533) (lf 7181492323) (lf 0x6d02a00b4028) (lf 4094058533))) (node (node (lf 3422724115) (lf 0xbe05e02e01600a0) (lf 0x7f83bc1ce0cf) (lf 3422724115)) (node (lf 12819095707) (lf 13758980293) (lf 3178765) (lf 12819095707)) (node (lf 4094042157) (lf 0x6f03701b609a) (lf 3424615) (lf 4094042157)) (node (lf 1515577) (lf 0x77839c18e0a7) (lf 0x7f02e80fc03a) (lf 1515577))) (node (node (lf 0x5b827c132097) (lf 5167947843) (lf 0x2000f107703a01a00b0) (lf 0x5b827c132097)) (node (lf 11476967587) (lf 14027448523) (lf 3457321) (lf 11476967587)) (node (lf 7449468971) (lf 0x70037419809c) (lf 3473779) (lf 7449468971)) (node (lf 1531963) (lf 0x2d406e03601ac0c404a) (lf 0x7303800cc060) (lf 1531963))) (node (node (lf 0x5d827c136093) (lf 0x67032018e0c2) (lf 0xbe01b00b803c) (lf 0x5d827c136093)) (node (lf 56628540153895) (lf 0x2a00600288138098048) (lf 3359035) (lf 56628540153895)) (node (lf 0x13001880b8058028) (lf 53332690051153) (lf 3408255) (lf 0x13001880b8058028)) (node (lf 499757) (lf 892973) (lf 499757) (lf 499757)))) (node (node (node (lf 368669) (lf 17114325151) (lf 0x7883bc1d60cf) (lf 368669)) (node (lf 14832345237) (lf 0x75836c19a0cb) (lf 17248952545) (lf 14832345237)) (node (lf 0x1d00b805802a4148088) (lf 0x708364192099) (lf 3277151) (lf 0x1d00b805802a4148088)) (node (lf 0x13401e00e0064014) (lf 7315677221) (lf 0x7f02a00fc028) (lf 0x13401e00e0064014))) (node (node (lf 84672462880915) (lf 0x10005f02e01600a0) (lf 0x1e00ef075039819c0ae) (lf 84672462880915)) (node (lf 14966841503) (lf 14832771277) (lf 3162383) (lf 14966841503)) (node (lf 11611234469) (lf 1810525) (lf 3441003) (lf 11611234469)) (node (lf 3825541145) (lf 0x77039c18c0a6) (lf 0x7803200e0048) (lf 3825541145))) (node (node (lf 0x1700a004c8258128088) (lf 630853) (lf 679987) (lf 0x1700a004c8258128088)) (node (lf 2751766563) (lf 13893198023) (lf 3211569) (lf 2751766563)) (node (lf 11879702695) (lf 69825498701855) (lf 3449251) (lf 11879702695)) (node (lf 0x27403c01d80c805401a) (lf 0x7703b01d60ca) (lf 0x7503980d4066) (lf 0x27403c01d80c805401a))) (node (node (lf 0xba04f0270136092) (lf 0x74832418e0c5) (lf 0xbf01fc0dc03e) (lf 0xba04f0270136092)) (node (lf 0x7382dc1520a7) (lf 0x70834419a0c9) (lf 3277119) (lf 0x7382dc1520a7)) (node (lf 16174686383) (lf 0x16003081700a0020) (lf 0x5b026006c018) (lf 16174686383)) (node (lf 0x5e82e815809c) (lf 0x7803b41d40ac) (lf 0x5e82e815809c) (lf 0x5e82e815809c)))) (node (node (node (lf 1679533) (lf 0x7f82fc17609f) (lf 0x7883bc1ce0af) (lf 1679533)) (node (lf 4228112407) (lf 0xda06703301960c2) (lf 3219847) (lf 4228112407)) (node (lf 0x5d82b41560a3) (lf 1794139) (lf 3490145) (lf 0x5d82b41560a3)) (node (lf 1499191) (lf 0xb20188088024) (lf 0x6d02d80b4036) (lf 1499191))) (node (node (lf 172051) (lf 6644392003) (lf 0x17003881b80d8050) (lf 172051)) (node (lf 10805829785) (lf 0x1d80dc06803341940c4) (lf 3293455) (lf 10805829785)) (node (lf 15906250925) (lf 761947) (lf 3375473) (lf 15906250925)) (node (lf 1515703) (lf 15638257833) (lf 1884262) (lf 1515703))) (node (node (lf 50031738724379) (lf 13691822274) (lf 1908953) (lf 50031738724379)) (node (lf 335909) (lf 16040714439) (lf 3473717) (lf 335909)) (node (lf 12819226795) (lf 0x70837c1b609f) (lf 3391869) (lf 12819226795)) (node (lf 0x5f02f017609a) (lf 0x7703ac1940aa) (lf 0x7f03a80fc06a) (lf 0x5f02f017609a))) (node (node (lf 2214830101) (lf 0x7483641920c5) (lf 0x7f83bc1be0bf) (lf 2214830101)) (node (lf 0xe605702a014e0a2) (lf 0xf006883381980c8) (lf 3195211) (lf 0xe605702a014e0a2)) (node (lf 0xf005882b81580a8) (lf 0x1c20de06e03601a00a0) (lf 0x7002600c0018) (lf 0xf005882b81580a8)) (node (lf 69823216705567) (lf 69826572574827) (lf 69823216705567) (lf 69823216705567))))) (node (node (node (node (lf 1597603) (lf 12819325103) (lf 69826572574767) (lf 1597603)) (node (lf 10537361557) (lf 0x1d00d80680324188088) (lf 17249067249) (lf 10537361557)) (node (lf 97318121824421) (lf 5570600981) (lf 3424597) (lf 97318121824421)) (node (lf 3959873587) (lf 876643) (lf 0x5d02a0074028) (lf 3959873587))) (node (node (lf 1695919) (lf 12819308705) (lf 0x7783ac1ce0af) (lf 1695919)) (node (lf 12819112095) (lf 6241755205) (lf 3514795) (lf 12819112095)) (node (lf 0x7582ec1560a3) (lf 0x6f83741b60cb) (lf 3457381) (lf 0x7582ec1560a3)) (node (lf 0x5f02e016e096) (lf 0x166037019c0c4026) (lf 1523770) (lf 0x5f02e016e096))) (node (node (lf 10470228117) (lf 1613893) (lf 0x2000f107703b01d00d0) (lf 10470228117)) (node (lf 2885984291) (lf 7449731147) (lf 3178785) (lf 2885984291)) (node (lf 3288719399) (lf 0x7083741b60cd) (lf 3359091) (lf 3288719399)) (node (lf 1515689) (lf 1925227) (lf 0x7303680cc05a) (lf 1515689))) (node (node (lf 0x5d827c13a09b) (lf 0x73832418e0c3) (lf 25502253148) (lf 0x5d827c13a09b)) (node (lf 11544101029) (lf 62127843418185) (lf 3473719) (lf 11544101029)) (node (lf 0x1dc0be05802bc1540a6) (lf 0xe006f836819c09e) (lf 3539325) (lf 0x1dc0be05802bc1540a6)) (node (lf 4094124077) (lf 7315742797) (lf 4094124077) (lf 4094124077)))) (node (node (node (lf 11275534473) (lf 12819292319) (lf 0x5b80e006f035019809c02e) (lf 11275534473)) (node (lf 12684894365) (lf 0x29406a0270130096042) (lf 17248952545) (lf 12684894365)) (node (lf 0x1d00b00548298148088) (lf 0x15402e0148088014) (lf 3359067) (lf 0x1d00b00548298148088)) (node (lf 4094058517) (lf 7181459523) (lf 0x7302a00cc028) (lf 4094058517))) (node (node (lf 10134659219) (lf 0x10005f02f01700b0) (lf 0x7f83bc1ce0af) (lf 10134659219)) (node (lf 14966579355) (lf 14832738507) (lf 3195149) (lf 14966579355)) (node (lf 4094009381) (lf 0xde06e036c19409a) (lf 3457383) (lf 4094009381)) (node (lf 3825655849) (lf 0x7703a01ce0c6) (lf 1638472) (lf 3825655849))) (node (node (lf 86871620378770) (lf 565315) (lf 0x2000f107603a01a00b0) (lf 86871620378770)) (node (lf 11476983971) (lf 14027448519) (lf 3195179) (lf 11476983971)) (node (lf 4228243495) (lf 1826911) (lf 3506547) (lf 4228243495)) (node (lf 34638710399019) (lf 0x2d406e03601ac0c402a) (lf 0x7503800d4060) (lf 34638710399019))) (node (node (lf 0x6d827c136093) (lf 0x73033818e0c2) (lf 2089087) (lf 0x6d827c136093)) (node (lf 0x7382a414e0a3) (lf 0x70834419e0c9) (lf 3391803) (lf 0x7382a414e0a3)) (node (lf 0x13003800c405c02c) (lf 0x16003081780b8050) (lf 3441023) (lf 0x13003800c405c02c)) (node (lf 499741) (lf 0x7883b41d60cd) (lf 499741) (lf 499741)))) (node (node (node (lf 0x86013005801c) (lf 0x5f82ec16e0af) (lf 0x7883bc1d60af) (lf 0x86013005801c)) (node (lf 14832607389) (lf 0x6d833c1960c3) (lf 3162371) (lf 14832607389)) (node (lf 32438613270563) (lf 15101272217) (lf 3318163) (lf 32438613270563)) (node (lf 0x13401c00c8048014) (lf 7315431461) (lf 0x5d02d8074036) (lf 0x13401c00c8048014))) (node (node (lf 1220629) (lf 0x10005e02e01600a0) (lf 0x1fc0f007783a819c0ae) (lf 1220629)) (node (lf 0x1bc0be050027c134096) (lf 15906513101) (lf 3211535) (lf 0x1bc0be050027c134096)) (node (lf 12684992683) (lf 6510321755) (lf 3457387) (lf 12684992683)) (node (lf 0x13801c80d8050018) (lf 16175145191) (lf 0x7f03200fc048) (lf 0x13801c80d8050018))) (node (node (lf 0x1b00b8050026412c088) (lf 0x66832418a0c3) (lf 0xb901880a4032) (lf 0x1b00b8050026412c088)) (node (lf 303139) (lf 14966972619) (lf 3375413) (lf 303139)) (node (lf 12819243183) (lf 0x2bc06002f816809c01e) (lf 3187075) (lf 12819243183)) (node (lf 0x5e82ec15609b) (lf 0x7703b01d60aa) (lf 0x7803980e0066) (lf 0x5e82ec15609b))) (node (node (lf 0xda04f0270136092) (lf 0x6c83441920c7) (lf 0xbf01fc0bc03e) (lf 0xda04f0270136092)) (node (lf 0x7382bc14e0a3) (lf 0x78834419a0c9) (lf 3547567) (lf 0x7382bc14e0a3)) (node (lf 11879686313) (lf 0x70837c1a20a1) (lf 0x640260090018) (lf 11879686313)) (node (lf 1564735) (lf 0x7803b41980ac) (lf 1564735) (lf 1564735)))) (node (node (node (lf 13691617436) (lf 0x7f82fc16e0af) (lf 0x7f83c41de0cf) (lf 13691617436)) (node (lf 6375596055) (lf 0xea06703301960c2) (lf 3227907) (lf 6375596055)) (node (lf 0x7582ec15a0ab) (lf 0x2b405e02e016c0a404a) (lf 3514795) (lf 0x7582ec15a0ab)) (node (lf 0x26c03e01c00dc064026) (lf 0x1640360188088024) (lf 0x7302d80cc036) (lf 0x26c03e01c00dc064026))) (node (node (lf 1946361877) (lf 13356277955) (lf 0x17003881b80d8030) (lf 1946361877)) (node (lf 15100813471) (lf 1695823) (lf 3326223) (lf 15100813471)) (node (lf 12684992677) (lf 794717) (lf 3408241) (lf 12684992677)) (node (lf 0x5c82dc152099) (lf 16175145161) (lf 1917034) (lf 0x5c82dc152099))) (node (node (lf 50031738740763) (lf 13691846853) (lf 1908921) (lf 50031738740763)) (node (lf 368677) (lf 16040845519) (lf 3506485) (lf 368677)) (node (lf 16040452267) (lf 0x7f83841be0cf) (lf 3416479) (lf 16040452267)) (node (lf 0xbe05e02ec15409a) (lf 1941613) (lf 0x7f03c00fc070) (lf 0xbe05e02ec15409a))) (node (node (lf 4093911069) (lf 0x1d00d8068032418c0c4) (lf 0x8003fc1dc0de) (lf 4093911069)) (node (lf 1384489) (lf 0xf0070034419c0cc) (lf 3260747) (lf 1384489)) (node (lf 450611) (lf 0x2000e106f03701b00a0) (lf 0x7302600cc018) (lf 450611)) (node (lf 69823216672799) (lf 69826572574823) (lf 69823216672799) (lf 69823216672799))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15822f0c24107a9 0x178e23384a38946 0x12da2f2c4b70041 0x4010849b0ab2) (w 0x17a614b82448bcf 0xcaa2f5c1f908e9 0x15ac27145ed86c6 0x125c2ab84ac89c7)) (q (w 0x10c2f7c001002e 0x125c00045f1807a 0x17ce1fd83a6892f 0x5c257c49d095d) (w 0x7a25bc4b70beb 0xf5c1ee81430562 0x17e625285268bef 0x14ba2fdc0730659))) (q (q (w 0x1042be45fd8a8a 0x17fe15883308afb 0xa2300c48708fd 0x15ac298460382ca) (w 0xe1c1f283cc8a63 0x181e20d80288c0b 0x182607783bd0765 0x182e1c383e1079d)) (q (w 0xa2306c12707b9 0x180a307c42f05ba 0xe24000460385ba 0xe6a24ec49d0936) (w 0x94c1ce4611870a 0x18562b585288c27 0x185e0c081eb0325 0x15a2276c4ab09d9)))) (q (q (q (w 0x17e426e46198ad6 0x14162af850489bb 0x186e285851f09bd 0x187629385450a11) (w 0x129c285461f861a 0x1382285c30d094f 0xa6c19944a98952 0x18862af855c89c3)) (q (w 0x1332311c4190901 0x14f421f44cd894a 0x8d2312c5690956 0xfa4308462782f6) (w 0x130e2ac84c28c53 0xb2e23b82cb08e9 0x148a260c5570981 0x157c26c45238abe))) (q (q (w 0x18ae162847289b3 0x11fa0b0c1610051 0x3d41d8462d885a 0x18c610281a68c5f) (w 0x18ce1c283ff074d 0x18d61ff83850749 0x136a31bc4a30a0d 0x186429046398946)) (q (w 0x11ca31ec4770c77 0x1cc0f1463f8816 0x190e1f484668c83 0x7ac0e946458ac2) (w 0x8425084be8c8f 0xb0e161862a8943 0x13d225fc3e908d1 0x80427ac4bb0a72))))) (q (q (q (q (w 0x185429042018042 0x192620986008c57 0xe72325c6190ab5 0x129628484a50a4e) (w 0x111a27dc54509f5 0x11ca293c44f02b2 0x1074303464d87f2 0x193e13483ae8c0f)) (q (w 0x1132328c2110905 0x8ca329c2d9059a 0x1132052c0a50162 0xae412e4655883a) (w 0x16bc18985ba8caf 0x120c10a86028cb3 0x3dc1d8465b88fe 0x15a42f5465d883a))) (q (q (w 0x15a6235855b0956 0x197e12082ad04b9 0x103c25e85170a75 0x1874184440f8042) (w 0x149229dc2530732 0x94c30ec3990bc6 0x198e02081948cc3 0x125a332c3e508cd)) (q (w 0x94c1cc44978932 0x199e020830a8933 0x82256c4ad002d 0x156424d44b7896e) (w 0xe1c1f083988937 0x19ae1f284688cd3 0xe9a336c33f08cd 0x128c292466f8812)))) (q (q (q (w 0x10fa338c46d0947 0x128c33541018202 0x19ce290839a8cd7 0xe6a33ac29f0665) (w 0x3e41da4677870e 0x19ee1fe84728cf3 0x115a33ec2530611 0x184a2a3c4ab0a8e)) (q (w 0x19fe06e819309ba 0xe9a296c5550a59 0x1040cb468181da 0x1a1606e86108d07) (w 0x11ac28cc6210a31 0x192c239468786e2 0x11aa345c4670d13 0x15ac29e468d8c96))) (q (q (w 0x1a46067812a8d1f 0x14a4255855b08cd 0x1a4e0f5846a8957 0x19d600280730ce9) (w 0x147234ac3e308cd 0xfe4225451d8a3e 0x14e426480ba8a3f 0xe9234bc0210976)) (q (w 0x82297c5450a5e 0xf8433b44b98972 0x150e2a285428cef 0x1262188c2530621) (w 0x13a224cc38507d2 0x1fc1b844e989ee 0xfa4255863480ff 0x18d624983808957)))))) (q (q (q (q (q (w 0x15c234cc48b0905 0x1554292452f8a5e 0xc242f185068a4b 0x155428345e384a6) (w 0x178e1f485e28a0f 0xc2234dc56108d9 0x6040c944a5894a 0xe9431583988d3b)) (q (w 0x1a7e120829e8c57 0x12d226ec4dd0325 0xe1c2ea44b58aae 0x13743424557870a) (w 0x5fc2cb44dd81ba 0xc0433e46a18302 0x1a8e10984808cfb 0x1a96210821b0901))) (q (q (w 0x14ea2a4c54908ad 0xadc17d453b870a 0x83c02681a68d4f 0xfec1f1843c809b) (w 0x1fc23543fb85d6 0x1fe2b0851b0686 0x74a28dc0f90355 0x692354c18703f2)) (q (w 0x741fa46ab81ea 0x2242fb43f387e6 0x14fa1fac1e303b6 0x17de21f84690c42) (w 0x1192356c385074d 0x1a3c29446af8786 0x2fc03880b68a53 0x28c04280c4816f)))) (q (q (q (w 0x1ac609381da8d1f 0x100c01084f50405 0xce423342038802 0x3418c80568803) (w 0x13d606781da8807 0x112359c0cd01c9 0x1192018c031010e 0x1352043c3c30632)) (q (w 0x12be0b68017095e 0x7a24dc49b0001 0x2a411a46b58122 0x112415b844c8d6f) (w 0xde61bc844e856f 0x12fa1f1c3e308d1 0x12ca2aec55f0aba 0x652259c0170a2e))) (q (q (w 0x11da35cc03f03de 0x1af60ff86bb86aa 0xd0e1a181ef08d5 0x8235fc35b0905) (w 0xfc400f44b5896a 0x105401446c187de 0x2bc0ee46c3882e 0x1b1e04282308d8b)) (q (w 0x136a299c55f0a65 0x186433d44db8aaa 0x1b2e00680588d93 0xf5229bc5450a6d) (w 0x10f22a2c299084a 0xb4422646cd84e2 0x3402b46cf85be 0x1a7e156869e8da3))))) (q (q (q (q (w 0x13209ac1350d65 0x72c201404d8376 0x21e0e580868377 0x80a201c3850c55) (w 0x127c000420387fe 0x5e25880168003 0x8224fc4bb0041 0x153422b4021897a)) (q (w 0x12ee2a584568963 0x115a25ec54f08ad 0x13dc27944578aa2 0x13de2b5850e89e7) (w 0x1442277c55f09dd 0x157c2a4450f8abe 0x12ee2aa84ba8a23 0x13f2267c559099d))) (q (q (w 0x154c00044fd8ab2 0x13fe29c84fe8003 0x127a00bc539002d 0x145c010449f8a72) (w 0x36e06d86108043 0x4e61ea813907b9 0xfda28bc0dd0c2d 0x1d229cc3d50272)) (q (w 0x4cc1eb45498036 0x15360be813d0a97 0x11da2a7c02306d1 0xf942ed455183f2) (w 0xe1c1cc455387d2 0x155c1f283988aab 0x157e2aa85dc8ab3 0x17722b5c0af00e9)))) (q (q (q (w 0x157e2af862b87ca 0x142337c38d0cdd 0x4e409440518166 0x1ace01382d707ba) (w 0xed2369c6c107a9 0x58c06846d581ee 0xce42e546d782be 0xb9425b46d98ba6)) (q (w 0x49c1fa42e585d2 0xb4416d828485d3 0x12de0c3819e85a3 0x170c2dd83510b71) (w 0x1b762a8859a8db7 0x17922f3c38b0bcd 0x131c05d46df8986 0x179e1c485e68dc3))) (q (q (w 0x1322371c3850b79 0x13fe05d828f09fe 0x5e05d80170991 0x144236fc6df00c5) (w 0x6b40ca46e58302 0x1ba603085ee8dcf 0x9b2375c2cf05f5 0xcdc18546ed85ba)) (q (w 0x3b433746ef8082 0x79c06c81928de3 0xdd605d83748327 0xe742f282a90be9) (w 0x1bd602085728de7 0xc1e22883070739 0x6040c946f7832e 0x1be620883ae8327))))))) (q (q (q (q (q (q (w 0xe8237dc2d70d3d 0x103437946fd81ba 0x1bce06e83850d0a 0x19237fc0f70051) (w 0x133c08c81d50056 0x2a411944cf8986 0x7a402181948e03 0x94c1d047038302)) (q (w 0x1c16161836e8743 0x92e181824b0611 0x19ca383c2530619 0x33c09446738a8e) (w 0xc0c182849a8e13 0x12761c5849c8607 0x1794256824b0935 0xd4c382424b896a))) (q (q (w 0x2ea125c24b0e0b 0x4ec26381f500f2 0xb141188235096a 0xdc4239836f0172) (w 0x158426d851680f3 0x12ea09dc33f0d26 0x14942f2849d060e 0x3740cc803d0ac2)) (q (w 0x136c0fd81fd0302 0x159428e87050ac2 0x1a4c0f5855b0c32 0x37c12542c5867e) (w 0x65401e861901ae 0x7f40c0869d0e06 0x35c181424b83f6 0x6dc02086670332)))) (q (q (q (w 0x1c1425a85e509d6 0x1474162824b0302 0x159428384db0c32 0xcfc34985610ab6) (w 0x7ec0fc81fd03d6 0x92e1df8464836f 0xb1618c83bb08c9 0xc2a0dbc1b70b75)) (q (w 0x662183c305007a 0x1a7606e84eb8086 0x66418580c70605 0x179426280650086) (w 0x141c18e8307093e 0x5340e9856109b6 0x7ac0c084ed03a2 0x11dc1a9835508ea))) (q (q (w 0xcfc349855b0c32 0xc1e01e8198818f 0x46400a80d900ca 0x74c0e880c90796) (w 0x156c26d84bb09da 0x16ea00ac1810ac2 0x31e2e181b7018e 0xb0c1a0801706e5)) (q (w 0xf3200bc3530e0a 0x133c14583e7071e 0x12e42f280010bea 0x6040f5835308e2) (w 0x662064c1fb03fa 0x3740cc40d981b2 0x159428e8370836f 0xd0c31c86b88517))))) (q (q (q (q (w 0x1a4c32584768683 0xdce19c83510687 0xdc425a807d0dc1 0xce42dc407d8e0a) (w 0x145c25485670d26 0xe3e2c585bb018e 0x13fa03cc6db00f1 0xc241b8836f0546)) (q (w 0x186428e80788797 0xcfc349855b0aca 0x7ec0fe81f7039a 0xe3c0d681b5018e) (w 0xb1c03085e680f3 0x186418f832108e6 0x15842ad84bb09ee 0x1b6c19e83010d26))) (q (q (w 0x7f40fd80790b8a 0x1a4a03cc0c70302 0xcfc1a1438f8c96 0xe3a1f3c6db0687) (w 0x171436d8477067a 0x162c063807907ce 0xf2c1c8849680f3 0xdbc05d82c1098e)) (q (w 0x18402f823d06e2 0x1b6c18f832100ba 0x4ec18081b50976 0x141c2e585d30302) (w 0x14742ad84f70ac2 0x165436c86930aca 0xbea02fc0c700f2 0xfb423440618556)))) (q (q (q (w 0x2ee1f680da80f3 0x31e0fe81fb0bc9 0xd5a06dc2e506e9 0xcc211ec49f0a2a) (w 0x17419042c1815e 0xb0419542e58676 0x8fc13a82588583 0x6040f380d884b3)) (q (w 0x79e2b5833081b3 0x134217dc1eb097d 0x14641b7433b8966 0x35406443578d26) (w 0x14bc31f40398072 0x1a4a064c40b04c6 0x6d409d4263867e 0x5c34b83708277))) (q (q (w 0xcfc34e81fb03fa 0x6040f5856109b6 0x159428e855b0c32 0xcfc03e401784c6) (w 0x7ec0fe801701b2 0x156c30c856109b6 0x4ec13185650a3a 0x6540c98038802f)) (q (w 0x136c29b84ed0c2e 0x1a4c2b085630ab6 0xd041a881eb067e 0x36a01cc181036a) (w 0x127c26485650a3a 0x7f4021835303f6 0x8ec184407d8d26 0x45c18180010976)))))) (q (q (q (q (q (w 0x10c03281d500fa 0x12e426181b7007a 0xd4c0fd81fd018e 0x136c2ad84ed0a0e) (w 0x6040f586930ac2 0xe419f83510b82 0x198a00bc491002e 0x3542754039836a)) (q (w 0x54182830300ca 0x127c2f284d1098a 0x74c2b084db0042 0x156c27681d1029a) (w 0x156c30c84750302 0xd541a9833f0d26 0x5c1b981eb0686 0x15742b6401580be))) (q (q (w 0x5600a858a802f 0x8606e83070939 0x11da00ac0150b75 0x542e14017802e) (w 0x17e1458692802b 0x1961b7851908cd 0x184203ec33f0c85 0x35631983e90202)) (q (w 0x3660c081e909d5 0x36e30c867b0b7d 0x11d2080c2530cd1 0x4ee0fd8117880e) (w 0x11cc33d83ff0ba9 0x64e30d830c829b 0x1c1a0dbc0dd0ced 0x129c25e41d18082)))) (q (q (q (w 0x8ee279856683d3 0xa2e2ad84f7063d 0x3741f480210735 0x14940fd81fd0bca) (w 0x6040f5856109b6 0x156c30c8473080a 0x170400b85c105f6 0xec24e401783d6)) (q (w 0xb0c15180c70bea 0xe6c37e8199087a 0x149426d85430c32 0x15842b1855b02d6) (w 0x3741f484690bee 0x5c23881eb0302 0x842f2403b8b82 0x74c09d82cb0136))) (q (q (w 0x136c27686190736 0x11a42b0855b0a4a 0x7ac0c080dd07d2 0x162c00b85c10076) (w 0x8620883b0802f 0x17ca01dc0c300b1 0x2842f240c7871a 0x186c185416b8592)) (q (w 0x7ee0f5833d032a 0x5243198529087d 0x53e1ff83e9029e 0x5ac041812d0be9) (w 0x11d42338469029e 0x14842fc86190ac6 0x10fc17382710732 0xffc1c283e9087a))))) (q (q (q (q (w 0x5ae2fa816a825b 0x4bc1288083029e 0xe64233846908ea 0x149431086190c22) (w 0xfa42a0853f0a7a 0x4b609683ff070a 0x14942a186cd0731 0x4b4239856f0ae2)) (q (w 0x4b61ff838507d2 0xa9c0a38083095d 0x119c234843f025e 0x18441cc863301aa) (w 0x149429686210a86 0xfa42b7856d0ae2 0x99206ac3ff070a 0xbb20a3c2c90472))) (q (q (w 0x158c23382a506da 0x13e40a383990bf2 0x10f425a84a10a02 0x53c050838507d2) (w 0x11cc164812d08ea 0x5aa096c3ff01aa 0x11a41538083025e 0x1884308839908ce)) (q (w 0x4b42a0853f0a4a 0x53c239838507d2 0x4b61ff80d508ea 0x4bc25682c30969) (w 0x1844234843d0106 0xa9c29186210a82 0x100c255852b0a5a 0x2840a7812d074a)))) (q (q (q (w 0xffc06a847508e6 0x1442041c3e9070a 0x1e2050c38b0306 0x60c25d407983da) (w 0xabc00f40d58716 0xcb4096c333012e 0x51e291853e825f 0x68c0cf809d0405)) (q (w 0x148430a84e3074e 0x5fc1c2868501da 0x77409b81e2813b 0x53e2928398826f) (w 0x1bba0b5c23f04dd 0xefc143419f8602 0x80e2a3855a8347 0x8e612a824f0bdd))) (q (q (w 0x9b2128c20b0d31 0xc5c01d42558776 0x9962b084688077 0x184c0cb84510325) (w 0x125a0c9c0dd04a6 0x147a137c3890716 0xe9c1ef816905c6 0x17f41cc810504e6)) (q (w 0x139c29184cd09f6 0xe1407684b709ca 0x2d405781de820b 0x14441c98308815f) (w 0x9c631084670a0a 0x59a139c12507ad 0x7f435d416782e6 0xa8e0ac817c83fb)))))))) (q (q (q (q (q (q (q (w 0x120a0fdc04103f5 0xa9610a848d06c2 0x1c419983d303c5 0x7ee18081fa854f) (w 0x18a161c4bb0d35 0x27c23b40638056 0xed204fc1ff0342 0x3ec1d841a181f6)) (q (w 0x92e248824a83ff 0x78a164c24f0001 0xf5a165c1250436 0x4940f142ed82b6) (w 0xc0419e830a860b 0xc3619e846a860f 0xd0621483630909 0xd0e19582df07a9))) (q (q (w 0xdb614c841507a9 0x92612483890739 0x3740c984530c25 0x3f40b182ec8327) (w 0x7bc01f819a85db 0x94c30f8192807f 0xdbe055804e8327 0x9ca1b8c41107a9)) (q (w 0xf042324273884e 0x64e020819286e7 0x60e06b8183032d 0x8ca1bac0910189) (w 0x22403a408d811a 0x2760d7809c871f 0xe4604b808b03bd 0xe9617c84950705)))) (q (q (q (w 0x120a1e5c42f0d45 0x3cc1d843d3842a 0x1b7a1dcc3b907cf 0xc9418f809900f6) (w 0xaec04b801e80f7 0x8840128436864b 0x52408b440782ca 0x52609383da822f)) (q (w 0xa1a20ac3e10799 0x14a0b5c28502d6 0xbe02c8057005e 0x137221fc4f501f5) (w 0xcfc3304451835e 0x10f40a3839888a7 0x1a52175c2eb04a6 0xfec19f853f0c42))) (q (q (w 0x12160398330887b 0x187224bc33d08cd 0x1cc0f0449f87d2 0x113430c864c8943) (w 0x12be0dc86aa8957 0x3421a2c34508d5 0x90c13644b381ce 0x94c19f849e896f)) (q (w 0x130e1058480897f 0x11204ec3e90139 0xe1422944c58006 0x131e0f5846888a7) (w 0x652264c3530c7d 0x692266c0410362 0xcc1b744cf8432 0x183c0b083b286df))))) (q (q (q (q (w 0x193c01444d1885a 0x13960ad870889c7 0x1aca1dcc41d0771 0xe1c20a44e785be) (w 0x7ee0c081fa882b 0x10ca275c3850cc1 0x1562218c431004e 0x58c0144433878e)) (q (w 0x13e6006811289e7 0xe0227dc0b10c05 0x72411844ff8186 0x145610a80288a03) (w 0x120c23f81650852 0x147e21586a28a33 0x14a60b2841f0a29 0xd321fac12507e9))) (q (q (w 0xccc195808b0572 0xaac17f452f8cbe 0xad41a642ab859a 0xaac199832b0116) (w 0xbfe09081da8557 0x14f619f833d0b89 0xd3229fc03300e9 0x22c03a45418032)) (q (w 0x165a2acc3330656 0x16ac2c385a9013a 0x159e10184668abb 0x195a2c3c2af053d) (w 0x3c0d18285047e 0x92c1bd81c9038e 0x68e1df82f90626 0xc7c0a882c7081d)))) (q (q (q (w 0x186427b847708e6 0x165e1098028881f 0x59e065816701cd 0xec41d782db02c1) (w 0xa2430245c5816a 0x179e34486648b97 0x120a201c2530805 0x121c294c6010a52)) (q (w 0x2cc05a81a68bdf 0x117422c837a8be7 0x12602480088bef 0x1b2a030c2cd00c1) (w 0xf7c03246018396 0x196226844905c6 0x165a302c0b10069 0x107c23f460f842a))) (q (q (w 0xc7c04d8062883f 0x10b401440638646 0x2b4196432388fe 0x2ac29f4611816a) (w 0x185e1de83b08a7f 0x7c1a480690659 0x90c14e4069852a 0x12441b9461b85aa)) (q (w 0x5740944373838e 0x187e0b180fa8253 0x14fa319c0b50d89 0x13ec1d846398116) (w 0x3a27dc1a90766 0xeec141827f0632 0x18fe19f866484ff 0xdfc1c082b505f9)))))) (q (q (q (q (q (w 0x120427981aa8c87 0x193e09f80e48c9b 0x47c330c06b003d 0x76a331c1db03ba) (w 0x7c400f411d823a 0x110c1bf466983e6 0x110e217848086ff 0x120405a835f0b2d)) (q (w 0x48c014459788fe 0x19de04185bc8247 0x1a161d886ed0765 0xcac0358295003d) (w 0x3d40d44689865a 0x8c40bb86b48353 0x1a234cc1c7045e 0xb3c136406986ba))) (q (q (w 0x83c10680288d37 0x12be27d84ae841f 0x6a227dc20503b9 0x8ec0e941b98372) (w 0x1ba211dc1eb098e 0xc042dc405d80ba 0x1a8e10682348d3b 0x7d2359c49509fd)) (q (w 0x1b4a0fac01b003a 0xe6235ac01f052a 0xb8231dc4770c76 0x170a35cc1490862) (w 0x18ec2e1414d829a 0x155c1a7855303ee 0x52413a83bb0d72 0x97432f825b0566)))) (q (q (q (w 0x18ee1058007048e 0x16542ec809d0b49 0x157c0a383fa813b 0x174c2db85dd0bb2) (w 0xfee1df825a828f 0x164231dc63b000e 0xe761ce843301ba 0x1aee29286b98aae)) (q (w 0x170c35d856f08ed 0x1b2e32f83308d8b 0x6c366c0750661 0x197c001800704ba) (w 0xe9a31dc63b004a 0x60432343a7871a 0x1b4e2a983988c8f 0x16b42d480830b55))) (q (q (w 0xc36645a9802a 0x2d4056832e8d9b 0x112a366c6cd0db3 0x6c36646df892a) (w 0x1b36003825d0cbe 0x1b860b2815d07ad 0x3b42908615018d 0x17742ef85a50abe)) (q (w 0xa22cac5950bb2 0xcbc03886e9840e 0x15bc29286d2865f 0x155c2ca86d388ee) (w 0xcbc05a86e88ddb 0xcbe366863b0cbe 0x96a31dc12101a1 0x97a13ac275047e))))) (q (q (q (q (w 0x152213dc27b0566 0xace12d825f000a 0x176431584530ba5 0x154c23445498b6e) (w 0x18ae33b85c08bb3 0x19de2ab86d30a91 0x112c23d86df06d1 0x55c0b2802704f6)) (q (w 0xf0c376447b8046 0x84c10683bb0d9b 0xd3c0fb824708f6 0x197c19882b30656) (w 0xe1c25f447b8046 0x17742db85df0ba6 0x17b62f68028897f 0xf0c2d446d38cbe))) (q (q (w 0xcac1ac83bf0776 0x1b4c36582b30052 0x17b2159c65f0db2 0xaca2d4c65f0db2) (w 0x11ee10382b388f6 0xcaa063c0ed018d 0xd3c36245ed8cbe 0x91c1e083b70656)) (q (w 0x11ec2d4865f03ee 0xcc403980088d8b 0x6861de81a08d97 0xb7c0d086cd0ced) (w 0xd3c102802906b2 0x91c2d486c50bda 0x1b6413a832f03ee 0x9d623d82b30cbe)))) (q (q (q (w 0x177a159c033009d 0x9c1b44147828e 0x16a6120800888f7 0x8ea362c0170b4d) (w 0x16a4195423b8302 0x5941ea45a98bf6 0x1b4e37082748d9b 0x1b7e19582990051)) (q (w 0x1b7c273c4e70051 0x1b4c19782750c22 0x5942f080088c23 0x1b7e16f80288da7) (w 0x121419586d307aa 0x9d4197865f0db2 0x17ec00442758c22 0x27604e85de865f))) (q (q (w 0x22e04580ad00e9 0x18722efc62108cd 0xcca308c5530aae 0x197c32b80050116) (w 0xeec308408b84ea 0x97c19a8247077e 0x177a308c2750572 0x9c11045df8aa6)) (q (w 0xd601a80088443 0x139a30ec0150b4d 0xa2273c657000e 0x2d427346d386c6) (w 0x9d404583270d9a 0x123427f408b8c22 0x13fe068800889cf 0x89e11382290701))))))) (q (q (q (q (q (q (w 0x1702110c0250441 0x16ec2df85bd087a 0xd2400f42298b5e 0x1b3600a85ac887b) (w 0xc9c1ea82df0871 0x9d632b82748873 0x1b7a36cc11f07b5 0x17840ec8333016a)) (q (w 0x178612083db0dc2 0x55e0ae81570289 0x22c13a85e10c21 0x175c20485da8117) (w 0xffc1fe85d484eb 0x128c332427584ea 0xe922eac5dd0abe 0x6fc15943a5817e))) (q (q (w 0xa407881a50356 0x6ae037800881e3 0xf6a068c0e101a1 0x220dfc3d502be) (w 0x16ea159c0290daa 0x24c04645db867e 0x22604486c6811b 0x24e2d385db0d25)) (q (w 0x7540e9814b0231 0xcc41b1869e8233 0x13cc27f41d5865a 0x512091c12307ae) (w 0xa641a1414582e2 0xce019800882e3 0x16f21a1c0170b55 0x8d227fc5bf0812)))) (q (q (q (w 0x122435f45ab888a 0x184619f85d08bc3 0x8bc11981c90189 0x12040fa83650546) (w 0xefc1e1848b0906 0x97412d801b003a 0x96a0fac08b0bc2 0x14fc198469f8776)) (q (w 0x157229fc1bd034e 0x22c29f85c3002e 0x6c32f865703ea 0xeec1e183bf04ba) (w 0x18ac0a341f584b6 0x14fe013854e828f 0x10ca31dc63b0051 0x9cc014466b8cd6))) (q (q (w 0x49e09381e28d7f 0x12041b186d70869 0x6dc2c246c78906 0x18ea36ac17f0b46) (w 0xb7c1da463b8dfe 0xff431246df85b6 0x1c40f146258cf6 0x198237fc0290ddb)) (q (w 0xab6195832d055a 0x11ca330c6fb0d95 0x18642af870384ea 0x157e2b0855b0a4a) (w 0x16fa335c66b0bb9 0x7c40ed470787ca 0x1c2e344811f0e13 0x49a386c32903b9))))) (q (q (q (q (w 0x1b2a387c1490652 0x22c0fa86b10e1a 0x7d404586b1065e 0x1c3c32f86ca865f) (w 0x22358c08b03ea 0x1c409f82990246 0x17ec195832d0d12 0x48e0fa832f0d62)) (q (w 0xe7429086190299 0xf0c2af84670c22 0xed42a981470aae 0xa416d82df06b2) (w 0x198427a81db0242 0xb041a7824707f6 0xbfc014414d8df6 0xb040a683630012))) (q (q (w 0xab20a6c6fb090a 0x22c0a685a9023a 0x176208ec12303ea 0x9d4239856d0c42) (w 0x91c1fd814d8cd6 0x48c0f2869f069e 0x121c35242ad823a 0x96c1e180e685ff)) (q (w 0x1a7c22c86c7027e 0xab41b1802905fe 0x1bec160808b0cc2 0x17b40fa811d0246) (w 0x5c40df8028823b 0x46c0a241238582 0xed20b8c1f1028b 0xbaa0fac15b02be)))) (q (q (q (w 0x96e1f0838707fa 0xe0a156c37f06f9 0xbae247827b08ba 0x170c23986bb0add) (w 0x123c0ba844b07f2 0xd3c12382eb06ee 0x17840df83b70782 0xd6401482410116)) (q (w 0xa2175c11d06ba 0x1732197c36305fe 0x11cc2df84090c7e 0xd3c35d85610ade) (w 0xcbc1e082470a92 0x47412081230582 0xbae17583b7077e 0x79a197c0890ad5))) (q (q (w 0xbac1df825f0036 0x79e08e80050482 0x5163348145003d 0x155429086c90b81) (w 0x154c1a782470b7e 0x76c0a9822e85d7 0x155437e859086fb 0xbae17585c286ff)) (q (w 0xbaa1bfc52506fd 0x48c04585e103ce 0xe62175c11d0482 0x15bc29285530aae) (w 0x6842ca82470e06 0x8fe11f8007048e 0x17641bfc37f0ac1 0x7409581db03ca)))))) (q (q (q (q (q (w 0x3f42a983bb04be 0x91c11f81bd034a 0xef40a3423f800e 0xa416f823f0786) (w 0x173a0a3c34f048e 0x11ec0a3423f867e 0xb040f381230116 0x51e175811d0482)) (q (w 0x38c1e282570289 0xf0c1144145800e 0x122c0148443028a 0x48c045814706c6) (w 0xcc403582c103ce 0x51e175811d0482 0xd6412bc35d0051 0xe7636286cc85d7))) (q (q (w 0x15b40e785330c15 0x5342d385bf0cee 0x12fc13a87030b82 0xbac1ce83c3077a) (w 0xe0a0a6c34f048e 0x15ac197808508c6 0x155c0a741cf8926 0x9ec0e78330829f)) (q (w 0x8c1b48241000a 0x48c045814d004e 0x51c0f3811d0482 0x15ac00d825e829b) (w 0xa8c24041cf83aa 0x9d61e1848b0466 0xe3c00c8085039e 0x5340ea83650ad6)))) (q (q (q (w 0x48c002808b028e 0xcac0f3811d0482 0x77a042c11d0482 0xefc12f411d8cd2) (w 0x51e04282b90247 0x175438185df0ad9 0xbac12f81bf0776 0xd3c15c8335048e)) (q (w 0x5360a38085064e 0x6fe11984610459 0x10e409583910739 0x1c1e183bb0032) (w 0x14fc12e825f069a 0x21415c808b029a 0x9d412f414d828e 0xd3400c8091012e))) (q (q (w 0x17840a380850572 0x97a0a3c14d0116 0xeec12f414d8572 0x7563838466839f) (w 0x16fc2cd80ed074d 0xa20f3c58b0b7a 0x1b6421882e1028a 0xccc1a48071003e)) (q (w 0x197c12c81470a5e 0xf0c091825d04f6 0x48e04282b904be 0xd2403a80a30c69) (w 0x197c0a3852f0666 0x974002827d04f6 0x48c04282b904be 0x1d42f0852e80eb))))) (q (q (q (q (w 0xcca03ac1470116 0x73a045c02900e2 0x1d603a80850572 0xa2042c01d0a81) (w 0x134c0b74123852e 0x10242df4145896a 0x5be20b83f4828f 0xd1c21e41cf8dc2)) (q (w 0x4dc09781dc8483 0x4dc09681dc825f 0xcaa096c0730bf6 0x7a123c3350512) (w 0xcb4195806b0526 0x9761b1841e84b3 0x2213ac66909f5 0x14dc2b8427b8096))) (q (q (w 0xa5e2f5859a84fb 0xd12151c40b0de5 0x103435641ef83de 0x19a433140eb81d6) (w 0xcbe251866c864f 0x81c1a2c2090051 0x2ec1f6832e871f 0xcbe0e780288177)) (q (w 0xcca1c8c2410d11 0x1814014439d80d6 0xa540a443a7825a 0xf8605180288293) (w 0x148c26c86f70a21 0x19a4103823287eb 0xfee0c085468467 0x14aa206c15d03b9)))) (q (q (q (w 0x3740d786f107ea 0x1c0220bc17f070a 0x20c2e04431816a 0xd1c17a837a8873) (w 0x10f604185d085eb 0x22225c11f0941 0x120210dc21b05d2 0x1084240421f843e)) (q (w 0xdb6360836c88c3 0x11460c381eb08a1 0x22231c2af0665 0xcaa23dc21d025a) (w 0xfa42e044858576 0x15a250c62108ce 0x14e225ac0a70162 0x59428a44d38532))) (q (q (w 0x4e614c81388a47 0x15d2246c48d07a5 0xb6414f45338cce 0xcac31c83328a83) (w 0x97430784828a93 0x10242db4555890e 0x51c2e144098b66 0x9842e582e0828f)) (q (w 0x16fc1f281470806 0x94c0a785350b7a 0xbcc2d785bf07ca 0x79a130c555077e) (w 0xe642908615041e 0x16fc0a383e504a6 0x83e2ab85bd0b5e 0x3ac11e809b0c8d))))))))) (q (q (q (q (q (q (q (q (w 0x13c42b7861508f2 0x94c219814f0a42 0x16f42d785bf07ca 0xfe42e185a70b16) (w 0x7dc10782bf04c2 0xefc1b583c1063a 0x3a40d2409b8aaa 0x18540f3866f037a)) (q (w 0x51c12984330a42 0x170c2de85af0b7e 0x15541e083bf0136 0x3a612986b88137) (w 0x2c0fc81b30209 0x155404d861c8017 0xf0430e409b8782 0x2a082c09b0c92))) (q (q (w 0x162c2cd857904a6 0x12c1a480448017 0xc5c02b8059055a 0xefc1e080130186) (w 0x6d433f414f837a 0x15e40c081eb0367 0xe141e0814f0b16 0xbc05885aa83f3)) (q (w 0x30c18b80570702 0xefc1e080130392 0x7e400580b1891e 0xefc2d7848f0782) (w 0x2c2005c1050b4e 0x2c2e140b1829e 0x2e2de809b0c92 0x122c328409b8872)))) (q (q (q (w 0x146204dc09b0b86 0xfa422941058916 0x53e2e085bb0b5e 0x7e614a83470655) (w 0x1704107c0830b85 0x9862468028847b 0xfda156c00b0479 0x19c424c42bf8576)) (q (w 0xcd42d781eb063b 0x53c13082d90656 0x17041f484830426 0x2c156848b08fe) (w 0x11442cd414f8b4e 0x17041f483c30b16 0x2c0a783c30aba 0x6d42ba400b8136))) (q (q (w 0x2c2de409b835e 0x53e0f483088017 0xc402a42ad84a6 0xd260f5867e80ab) (w 0x8da201c2b5089d 0x100a048c0970122 0x2441a640978576 0x71c30e4091812e)) (q (w 0xab61c282ac812f 0x25c048817b0c39 0x3c215dc4910016 0x1aa40fb859b009a) (w 0x156c32984ed03a6 0x6040f5869302f6 0x170c2d3805b002a 0x7dc0e9404d8922))))) (q (q (q (q (w 0x5ec2ad823509da 0x540c081eb0d26 0x1a3c02d85a70922 0xcb419585db009a) (w 0x8f404b800b0576 0x14bc1558286809b 0x13602685bc812f 0x3c62e6843d0ba5)) (q (w 0x148a0e9c5550099 0x191c02d833305b2 0x120c0fb847f09da 0xfa430842bb8916) (w 0xaec2ad846b08d2 0x169c02681d303d6 0x8dc0a08378809b 0x454065864f01ca))) (q (q (w 0x162a065c17b0226 0x15e432c81d38366 0x16f40f58181070a 0xc4c008836b0196) (w 0x2c2478465062e 0x6d40c942bb809a 0xaee15d85a68327 0xe142d783490b15)) (q (w 0x71c35085bd0b4e 0xaec0d681bd0346 0x196215dc04d091e 0xcac19a81eb063a) (w 0x11fc109826105b2 0x20c1f485c30bc2 0xc76249836b0b82 0x84c11382d304c1)))) (q (q (q (w 0x170410785e108fe 0xaec005831d08ca 0x1192005c04d0926 0x13624983170392) (w 0x2e2d3800b0b79 0x83e18b81cb08c9 0xc92113c3190c01 0xb6c13642618286)) (q (w 0x86e215821a8577 0xdf20d1c4910345 0x4d40b3431d840e 0xc9603983a682cf) (w 0x392065c4950195 0x2a40dd416782ce 0xf0c16883690166 0x11820ddc319001a))) (q (q (w 0xd940148213090e 0xf0425542d186c6 0x542ad82e302f6 0x16ec2ed809306ae) (w 0x12441a782d10b86 0x72418c824a85a3 0xb4616885a685c7 0x56426d86e70469)) (q (w 0x17c24085610172 0x7ac10980410d26 0x16ec2ed80290af2 0xd8c1a781810916) (w 0x176c02f434986ca 0x56411a80b90b76 0x72401482130902 0xd94245834f0692)))))) (q (q (q (q (q (w 0x24a1a4c5a706c6 0xffc239856d0c42 0xb441a485c30b82 0x24e2de800b069e) (w 0xb4622686a70891 0xd262df851f0051 0x1b3c1b480b50d6d 0xd5e24881c702f6)) (q (w 0x123c1df82f90a4d 0xde60d684dc86d7 0x32e0e380cb06e5 0x92c1ef83790b15) (w 0xdae189836b06e6 0x16bc00880cb03a5 0x604014857906d6 0x6cc2d741d383d6))) (q (q (w 0xf041df85790b16 0x6ce0f5818103a6 0x1140ba820d0119 0x16402b804b0052) (w 0xb8c1e08013005e 0x13406181c9062e 0x3c0b5404b8926 0xc4c17c8373011b)) (q (w 0x8f402581b282d7 0x6ce1ae835906b6 0x12e02583bf02d5 0x169c00581b30125) (w 0x71c35740938b7a 0x24e371809282d7 0xdb20d9c317005d 0xba20e9c299073a)))) (q (q (q (w 0x11dc23981f707f2 0x8f604282be841b 0xf72101c17f0405 0x10ac092821b0536) (w 0xdae14d808a8437 0x49c011836508f6 0x1cc165436d80e2 0x5fc25d421b8436)) (q (w 0xd9410e84828597 0xde609b812a843b 0x86c1a0836d0051 0xfdc15f85fe8437) (w 0xdb612c80088683 0xc240c581890591 0xa2164c5070976 0xbfc243825d043a))) (q (q (w 0xbfe0de84ce84bb 0x1b0c1e08357054d 0xfbc0a486b505da 0x694193801b003a) (w 0x5260498205037a 0xcb41f88071065d 0xd5c04881d30d12 0x12440bd83c1038e)) (q (w 0x4dc29f8690854f 0xb8c1b7812f03c6 0x8140de81a7034a 0x7a60f4866685db) (w 0x512197c62b0b85 0x1ab407586bd0816 0x132c295856d0206 0x2ec0d780ed07ea))))) (q (q (q (q (w 0x5fc153858b01ba 0xe1404981490b36 0x170c197843b0b7a 0x60c18140bb8b76) (w 0x1040d886670bca 0x11d42bc859b0296 0x186417182ed079e 0x16bc28384db0a6e)) (q (w 0x158c2ad835506a6 0x18fc2f384530ac2 0x2ec2df814707ca 0x176c2de83850126) (w 0x2ee2dd85c3065e 0x8d4117808f0189 0x31c2c581c7010e 0x1a542cd85610a5a))) (q (q (w 0xd2411482ff02b2 0x176c10d84f3086a 0x87424085c106c6 0x122c105825d0906) (w 0x23e04985bd0176 0xcb205dc1430681 0x8fa062c3330b0e 0x31e235846907ca)) (q (w 0x31a075c40d03c1 0xabc08e40ed8c96 0x8c038808b0256 0x6c43414103804a) (w 0x3b607684728257 0x120a0a1c0410331 0x94400541458416 0x8c012836a8017)))) (q (q (q (w 0x4b40938008828f 0x13320a4c14700e2 0x30c0d9414b82fe 0x42c11a41af8392) (w 0x46c1b6410b878a 0x9620d9c5fb0242 0x504072421b8482 0x8761b781e28283)) (q (w 0xf04065820f0021 0x105c2c440cb891e 0x8a62d885990b66 0x3a4290861503cd) (w 0x3a62e184ff0452 0x2720f3c35d0291 0x134046409d8c56 0x236249831302d6))) (q (q (w 0x8a600e83470d11 0x83e24783c1041d 0x976097836f034d 0x162153c4090b61) (w 0x30c18b80b10216 0x4bc12e8031009a 0x6f4102808f0926 0x8d4061836e8063)) (q (w 0x1660ad815503c6 0xc5417a86690461 0x124c12e80310186 0xbac0de8205011e) (w 0x6f431881a500b2 0xc60478493040a 0x16604780cb065d 0x2c60e68031013a))))))) (q (q (q (q (q (q (w 0xd12085c229064d 0xe441f8810b039e 0x16405880e903a6 0x27202cc031011e) (w 0x164189816b0346 0xc40478493039a 0xa40b780e880b3 0x276374832f0196)) (q (w 0xd7404e804b065d 0x23c018805906b2 0xf0c0e584f88063 0xc601880928097) (w 0xc4047835b0015 0xec416e83b28017 0xb6416a83ae8063 0x9b4304800880b3))) (q (q (w 0xecc27983ae8127 0xacc06786ec813b 0x33c37f40b1876a 0x682074c3b101ee) (w 0x109c014410b886e 0xba20e7c2b302df 0x3cc1d9416f82de 0x58c21b41d3877a)) (q (w 0x1afa12ec3b3075e 0x48c19542af8292 0x1512091c027004a 0x1c2412c42b3847a) (w 0x158c2ec42598366 0x10542df42dd8a6e 0x59c1fc85c105ba 0x76c31d801d03ca)))) (q (q (q (w 0x6cc12c8009053e 0xa24038870b0052 0x17ec005832b065a 0x176c333857882cf) (w 0x16fc1f185610a0e 0x9660e381128367 0xef4334843f0769 0x16414882d50cf2)) (q (w 0x16ba148c02705b2 0x31c16ec37f04a6 0xcaa174c55303ca 0x59c09180090522) (w 0xaba091c00b0bf6 0x59e091800b047a 0x71c07981730219 0xa44129837e8523))) (q (q (w 0x16fc33285af01ca 0xa462a9825d04ce 0xeec16ec2dd08cd 0x40c0148291077a) (w 0x2142a983350012 0x59c005812d0246 0x11540a185788523 0x119c2b084db0366)) (q (w 0x794073804b0b82 0x1b5c0af80d303b6 0x9b41d6843702b2 0x154c19a825d01d2) (w 0x12e003800b010a 0x2c40ed815f086d 0xef41dd826d05d2 0x59c14880070096))))) (q (q (q (q (w 0x12e091800b025a 0x14bc069c26b0bd1 0x9fa0a1c00b0012 0xad4174816784d2) (w 0x195c27a80ef0cd2 0x116411741b3800e 0x6fc1ba81c904ff 0xef41dd817d05d2)) (q (w 0xacc0a181b30062 0x2140258025004e 0x12e005812d0246 0x1b04004806b09c1) (w 0x22091c12d055e 0xcb4038809d0486 0x107416841b38656 0x274014826702ea))) (q (q (w 0x240d980850206 0x4b400583b70246 0x1c409741038922 0xedc081865d0052) (w 0x121422341038016 0x2427a84910cd2 0x1641d7826b059e 0xedc081841b0062)) (q (w 0x12e025812d0016 0x40e1e6827d08e9 0xec2091c165086d 0x4be04e81610c06) (w 0x19d20b0c38f0095 0x8f419541bf88c6 0x8f600585450532 0x58419980730285)))) (q (q (q (w 0x68616a81a08287 0x8140a182d900b2 0x584013804b0016 0x2140ec84b28287) (w 0x18320ecc32b0666 0x154c16e427d884a 0xcac19a81670523 0x2c018805901de)) (q (w 0xb82157c52f0556 0xef40ec83ab0752 0xff408141d98016 0xa44308823f070e) (w 0xeec25f81d90512 0x8f42a982af077a 0x5840fb800b0556 0x9f2081c04b0286))) (q (q (w 0x82409741d98532 0x78402a831a847b 0x8ac112822308ca 0x4c0298491089a) (w 0x3bc07c80cf0d36 0x106c01884e3075e 0x1c32e8161004a 0xedc02581430006)) (q (w 0x17ea025c00b0206 0x14e2029c073037e 0x2414d8029084e 0x40e097812d00ab) (w 0x8a4081820903cd 0xe02081c04b0016 0x29c0238459062e 0x51c0f38009064a)))))) (q (q (q (q (q (w 0x50e1c880190046 0x112c014826104e5 0xbf40a180550bf6 0xeec02582290722) (w 0x5ba02ac00b0206 0x15411e81038292 0x82408141438016 0x9b40e7800b00aa)) (q (w 0xc00381430776 0x38a02ac00b00aa 0x124c0b886690d32 0x22c011812f07e6) (w 0x6cc12183470482 0x2c12e80530012 0x77a045c0550096 0x904085811b02ae))) (q (q (w 0xfcc199832d0486 0x14c00483bd01c6 0x7c4014807104ea 0x2410d801d02e2) (w 0xfcc1de805301c6 0x12c02a800b0116 0x119413c80108117 0x13407381c70226)) (q (w 0x5640ed813f0926 0x18ec12e812f01d2 0x1c401480f70242 0xc7207bc007018a) (w 0x117c073c0e7027e 0x18ec07b83bd08b2 0x2c06280710052 0x22c003804b00aa)))) (q (q (q (w 0x82421b80b080ab 0x22e00380030046 0xe4408f83f107ad 0x4bc0ed40b18822) (w 0x3de1db80230236 0xa410480a5016d 0xd1c334817901ee 0x14c00481b30436)) (q (w 0x154058848f076e 0x312029c00b0096 0x1c32e802900e2 0x1541db80b100a6) (w 0xcaa029c04b0016 0x109409c80558482 0x64425d40a58532 0x3a058c525073e))) (q (q (w 0x124c189828502d6 0xb4c12f80b7809a 0x241358245075e 0xcac199834700e6) (w 0x68207bc00b00b2 0x4b4199820505b2 0x1d4069800900e6 0x29401380f707e6)) (q (w 0x3de005804b00a6 0x17da081c2ef02cd 0xb72085c32b059a 0xcac19a86570206) (w 0x1c018805901de 0x14c05280f70aa6 0x16d207bc04b0016 0x40e2c185930326))))) (q (q (q (q (w 0x2942a9833505b9 0xef41dd804b00a6 0x3dc085800b01ee 0x152052c0530096) (w 0x1642268447027a 0xedc247841b05e6 0x12c0058053014a 0x56c0af83b08097)) (q (w 0x5640aa83b080a7 0x3de1bc81e2814b 0xf7419480bb01d5 0x2ee1398427024a) (w 0x3ae16d82df075d 0x17042ec80db0ab5 0x12c1a781e50b86 0x4bc014805303b6))) (q (q (w 0x14e005804b01d6 0x91419482930239 0x16fa06dc20703ea 0x8d40b485c30c4a) (w 0x154c1a7845f0b82 0xa4103849300a6 0xaf41bb804b06b2 0x90c198806b003e)) (q (w 0x14c1f9807501b6 0x2c02583590052 0x7d4320406b8482 0x5c4035800904da) (w 0x12c1ac8029040e 0xef407183f30776 0xda2035c00b00a6 0x13ec07d40d381a6)))) (q (q (q (w 0xda429f82e90dbe 0x1ac069800900e6 0x1d41dd83bd0096 0x1ae005805307e6) (w 0x1ce01480e70c75 0x17042c581b7047d 0x10fc0fb82910c7a 0xd6407c84bf05d2)) (q (w 0x117c03980270dbe 0x12c1a7806b08b2 0x2c02983bb077a 0xd6405d8028804f) (w 0x3ac1b440538016 0x6f40eb827e80d7 0xf742a68341040a 0xb7c2a2813901f6))) (q (q (w 0x2ec1de86df05ae 0x14c03580bb0052 0x14e005804b004e 0x2ec02981d90051) (w 0x9e013804b0016 0x16fc2f383fd0b81 0x22c12a80e880a7 0x8c0128437000e)) (q (w 0x1c4011800b01ee 0x1ae0258027016a 0x17ca039c4a10ad9 0x1a342394075837a) (w 0xcd41fc85c30117 0xa541a082c107aa 0x18cc193813703ca 0x2d4038806b069e)))))))) (q (q (q (q (q (q (q (w 0x8ca013c04b004e 0x5d432a82b706ee 0xda40758257083a 0x9c1db80eb0922) (w 0x3da035c00b0096 0x3b42e140bb8046 0x3a431983f903ca 0xedc075834f0176)) (q (w 0x12c1ae8071016a 0x2ee005802700d6 0x2ec208812703fd 0x2d4038802300ea) (w 0x2c01383b706ae 0x9e025806b06ba 0x82c12884430da5 0x12e013800b0916))) (q (q (w 0x9c025836504a1 0xecc30186aa8097 0xef407a81c10c2e 0x164121809c80d7) (w 0x3d40e084ae80e3 0x276136809c80eb 0xcca05dc42707cd 0xf4a069c0eb00b2)) (q (w 0xeba06dc48b06ca 0x2b401440e38486 0x3a603780c481cf 0xf2a076c1c50da1) (w 0x2ea07bc00b0916 0x3dc01440bb877a 0xc2085c36306ca 0x18b428a411b81de)))) (q (q (q (w 0x47e06780fa823b 0x2c07b810b0645 0xe1c2b340f78916 0x36c07b410b830e) (w 0x3de109848281b7 0x1122090c2190905 0x1052096c3f10a96 0xb7c1c0413787fa)) (q (w 0x14f4185413985a6 0x36c1b4413d8d3a 0x5dc072413f86ce 0x4fa089c1130222) (w 0x16414f41438166 0x5261de8074828f 0x1a720abc0a50ca9 0x50a0b0c5c301b6))) (q (q (w 0x6a4196833105ae 0x59e0f2808a8287 0x5a623384a30df9 0x1442016c02d04e1) (w 0x12b4016818f04de 0xc2409880810552 0x1414180830d08ce 0xc4c0b5402d8c42)) (q (w 0x187c1d940818926 0x43e099810e8263 0x16820b7c3e90801 0x94c2bb41018202) (w 0x61e249846482e3 0x11da0c7c1c50c4d 0x1ea0a8c47302a2 0x6240c58001051a))))) (q (q (q (q (w 0x1ee099817c8003 0x15e42c581930b5d 0x5f606d85b88267 0x8c408384070761) (w 0x8840974189846e 0xc421b412f814e 0x8bc0b981070762 0xd12083c189025e)) (q (w 0x76a094c12902ba 0x43c068412f8412 0x18dc18340d181c2 0x5fc09540e1892e) (w 0x4ae1a8868a821f 0xc3a0aec67d0b69 0x141c25d86130322 0x20c2d841898a4a))) (q (q (w 0x85c182418b8b6a 0xf74158829c8323 0x9342fa41a187ae 0xa2c23341a98936) (w 0x1a603482c08367 0xa20dfc0070d09 0xb7c09f41c186c2 0x7061af81c0838b)) (q (w 0x1942098c131075d 0x5d435141cf8382 0x766041858e83af 0x130a0efc1c50901) (w 0x55422441e18916 0x64c2cc415582c6 0x15fa0f3c5850aea 0x64e2d8858f0326)))) (q (q (q (w 0x12f20e8c1d10ae5 0x1bbc2e641f58302 0x190a0ffc57f0b8e 0xfa40b440a7814e) (w 0x1c20b4c33d04a6 0xb6421b85410046 0x1c4071814680e3 0x38e080859880e3)) (q (w 0x16ec2df825b0b81 0xff42b441018b5e 0x166c2df85a70bb6 0xcfc08541478b82) (w 0x174c2d681610b4a 0x42e2a981470bba 0x1c606d829300e1 0x10da0a3c01104b1))) (q (q (w 0x36c07783b10a9e 0x81e00583bd0236 0x81c049c0810125 0x2c1de80090236) (w 0x2408d8092840f 0x312049c00b077a 0x7940e3822d0d1e 0x24c027851b0216)) (q (w 0x5640918023040e 0x46c07783b1086e 0xef406d80270012 0x7ac2d3404f8016) (w 0x9c0a480938216 0x10da062c0db0016 0x1ac31780250046 0x8e00583bd01b6)))))) (q (q (q (q (q (w 0xbac21b80250ab1 0xef403880db004e 0x99c0a3406b8016 0x1ac0e980f3014a) (w 0x2c02780c5077a 0x193c249810680d7 0x5dc02a40a5877a 0x44052811500ab)) (q (w 0x99c07982eb038e 0x1ac30b8027075e 0x36c06280070046 0x2c1de804f00e2) (w 0x8e3278106800f 0xcb402c806f0139 0x20400283bd00aa 0x972027c1770482))) (q (q (w 0x20402780eb0576 0x13e1de800501b6 0xda405a80a90461 0x94074405581d6) (w 0x4241414059800a 0x16401482690062 0x79402a852f0556 0x524027831b0216)) (q (w 0xef406d802708ca 0x5cc0e380070016 0xc424980c48063 0x39404281428063) (w 0x3d40dc810d06de 0xef406d80270126 0x71c00380030016 0x8c08a404f8062)))) (q (q (q (w 0x124c04080110292 0xc402781c7077a 0xc00580db004e 0x32c18d4007800e) (w 0x39c11a402386e6 0xcb4195868f0ca6 0x8c04083570122 0x71c248817b0772)) (q (w 0x2c1de80db000e 0xa4056818e800f 0xcb41dc865307c2 0x5ec04883570656) (w 0x1340e580db0922 0x12fa011c00b077a 0xef402680db0202 0x9e00380230016))) (q (q (w 0x3418c81bb012d 0x13406d8023004e 0x1e00583bd000e 0x168a006c1bf0225) (w 0x37433940238596 0xd7c279402782fe 0x1224241848106c2 0x4aa018c4cf0432)) (q (w 0x1094271404f8672 0x90403440558052 0x120421581c080b3 0x382034c4890906) (w 0x1ae2dc85790082 0x1da037c33d0b19 0x1403b40038006 0x16002804480e3))))) (q (q (q (q (w 0x6a2004c06d0011 0x12741cd839901ae 0x1b60e08482808b 0x1de0c2803d032d) (w 0xb6282802d060d 0x84410f81630349 0x21624481bd039e 0x138a048c1bd030d)) (q (w 0xbe424a81570c0e 0x8409684e48127 0x2ac03840978822 0x2ac00140338066) (w 0x1c30e40038066 0xb2019c0db0096 0x8140d2402d867a 0x276237801480e3))) (q (q (w 0x29619e87070a75 0x1b6244844300d9 0x16e403680a50b79 0x58418980db0b5e) (w 0x15ea034c06908de 0x87432640a58082 0x2b610580688153 0xe14129850b03e9)) (q (w 0x16bc2bc85bd0082 0x11bc0b08313062e 0x472056c0ad0b4e 0x2b403482130382) (w 0x57c05440698912 0x70c1b081c106be 0x86401881210902 0x122420f40318912)))) (q (q (q (w 0x84c10a80290382 0x2b624485968153 0x3c1a582b90501 0x4e41bd84e70182) (w 0x196c0b2802905de 0x5ac06d8483054a 0x2d6056848900d2 0x7940f581db0b4d)) (q (w 0x1b540bf85a08183 0x1672062c5250976 0x11b40378027067a 0x154c06080c50ac2) (w 0x11bc0b5808502c2 0x11f4034848901b6 0x10bc2ab815f0842 0x2b405a81c10856))) (q (q (w 0x1be01280a6804f 0x169c35081eb0585 0xdec19a81450ca2 0x10a416985570e0e) (w 0x594054806f0052 0x2b403484890906 0x2162378161004e 0x169c01880e30045)) (q (w 0x149425d818102fe 0x9942378161004e 0x57c2ab87070182 0x70423e842b0842) (w 0xa2011c0ad010a 0x10b403681c100de 0x12240118419085e 0x8e01380ad00d2))))))) (q (q (q (q (q (q (w 0x9e00a804b0b4d 0xc604b841107ad 0x572034c1eb0295 0x171423f406d866e) (w 0x216245806f8902 0xe9204bc5e30b5d 0x24c13382870cae 0xbe417180b7001e)) (q (w 0x1742007c3bb0626 0x1a2a049c5c906a2 0xc2a053c6db0a7a 0x14f434e856f0a0e) (w 0xd4404185c68153 0x1272041c0f10126 0xae24f830f0056 0xac150824f051d))) (q (q (w 0x101404c85e509fa 0x141c239847702a2 0x119c2ad86190ac2 0x69a015c32107d2) (w 0x16023800504f6 0x1442049c3bd0099 0x2b60c083850d3a 0x17408c80d90675)) (q (w 0x1b940508389072a 0x13bc26c81eb0302 0x1761f283eb07da 0x7ac056830d0b8d) (w 0x14f434940a18c42 0x16740a4858c815b 0x6042bd80690072 0xbec2e440b583d6)))) (q (q (q (w 0x188405a804d076e 0x17423640b589b2 0x18840f5869d067a 0x1bd202ec0a1016a) (w 0x7ac0c081950a2e 0x188402e80ac8143 0x71c0e480a080bb 0xedc2e040a1835a)) (q (w 0x1d406585a2815b 0xc4c03480390b16 0x6040f580ad08ca 0x15e426c80a10926) (w 0x188417d80ad009a 0xc2034c05d0016 0x73426380c707be 0xbec056806903d6))) (q (q (w 0x17602e800b0c42 0x17403ac6110d25 0x1244310806905f6 0x1a431082fb00ea) (w 0x16140d8857280bb 0x45c0b640698136 0x226044800280eb 0xf5a04dc41900dd)) (q (w 0x212050c1350282 0x1702042c3bd0846 0x1a7429e80ad812e 0xa5c02e856c816b) (w 0x31602580c18b4e 0x14f413840b5816a 0x1742d3804b0d3a 0x5242b6859b02fe))))) (q (q (q (q (w 0x1a7429e8096818f 0x166c2a885a70096 0x170c0a480c70b82 0x34c13640c7810a) (w 0x169c11d805b09c2 0x1b6c2e083e90096 0xebc063834f08e2 0x170c1de80b507f2)) (q (w 0x14e202dc149010a 0x2d61d784d3096e 0x5dc11b864f0229 0x109401480bf00b2) (w 0x3407781f9016a 0x16e419e8096801b 0x3202cc69d0b82 0x4405d805905d6))) (q (q (w 0x71c02d8493009a 0xb3c226400d877a 0x1be40bd80cb05a2 0xef400684110922) (w 0x5ec13b844c801b 0x104412584910df2 0x4600681c7077a 0x4f402cc31f0149)) (q (w 0x15842ad850709ee 0x14f40ee81e508d6 0x12c004869d0db6 0xf5c144812909ca) (w 0x2ec02a802507aa 0x341338081010a 0x261de83b101de 0xfdc15882c100d5)))) (q (q (q (w 0x5dc00483df057e 0xec407780a1022a 0xef405d8055038e 0x29a02dc00d0022) (w 0xf7c1e882bf0582 0x143c02c40a187f2 0x14f4239856d0152 0xa24062869d0db6)) (q (w 0x34406680a107b6 0xfe41d681130222 0x5242e1827900b6 0x21400880bb00aa) (w 0x119400680870102 0x15f202cc3bd038e 0x2a431080a502de 0x1b6c2e084730ada))) (q (q (w 0xebc1fc80c10096 0x170c1de808700b2 0x20404280110292 0x5fc1384059801a) (w 0x16e29e869d0a66 0x2f411380370151 0x15bc2b6850700b6 0x2042e186db08e6)) (q (w 0x3b201bc5c3018a 0x22024c0bd0092 0x12400d801907ee 0xebc13383b101de) (w 0x524008803707f2 0x15402c845b010a 0x6600683bd0176 0x152419682950699)))))) (q (q (q (q (w 0x12c0d5803500a2 0xd630d85388037 0x7400483df00d5 0x64023801b006a) (w 0xec413380ef0092 0x116c01b83f9075e 0x20402a801100b2 0x2ec1de8149001a)) (q (w 0x7241624009810a 0x13dc33d802a801b 0x6cc233855b0c32 0x4619e830107d2) (w 0x78c00cc15300f5 0x3dc014401b846a 0x75c014401d827e 0x124c06185008057))) (q (q (w 0x81404484fa806b 0x15a01bc1bd0c62 0x5f2023c0a30156 0x1262e0832f02de) (w 0x158c09b824708cd 0x6dc29085f90a62 0xd3c2df80070b16 0x17041f4846f0db6)) (q (w 0x15604e85a680a3 0x1b6c025808f0012 0x1661a781050b86 0x14203dc0090029) (w 0xd3c2f7405180b2 0xcc36d40878b86 0xce02c808708de 0x1a542ad816107f5)))) (q (q (q (w 0x170406d83870a7a 0x5142d380590b7e 0xcc02885c30916 0x121c3114033869e) (w 0x6840ad811e80a3 0xec41d7826904ce 0x1a02cc0db0846 0xda043c00b0012)) (q (w 0x204007408983ca 0x23e0e88588801f 0x16204dc4870135 0x6342364059810a) (w 0x151c2fc85610c52 0xfa428185090a0e 0x5bc2e0409d870a 0x1b72050c56d0c42))) (q (w 0x170c02e856d0066 0x141c02d40a38b4e 0xfe4239856f0ada 0x5ec24882e300ca) (w 0x16e41a883c3067e 0x16ec2e180a30096 0x2962e1862b00b7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,0xc685680d605e02d814809c03f01d00dc06602e),(1,0x6d0270136097),(2,0x17c0b805b8288138095),(3,15705268393),(4,15772475561),(5,1884379),(6,0x80039c192099),(7,0x78839c1c20c9),(8,69826572435547),(10,0x7f038015003b),(11,0x7802a00fe03b),(12,0x7802c41560a8),(13,0x8003c017c0bb05c02a014009a),(14,0x10007f838019c09e),(16,0xf107583a01ce0a6),(17,2089185),(19,0x7f03801b60a8),(21,0x4001e20ce05c02dc14009e),(22,3416155),(23,0x3601700b60500278132088),(24,0x4001e20ec07583a01ce0ba),(25,1835103),(26,0x7082f8178099),(27,0x10006d02f01760b7),(28,0x13401e00c8052019),(29,0xe105c0264128088),(31,0x13401c009003a019),(34,0x31216403600b0038012),(35,0x1b00b804f826c132088),(36,0xbe03c01cc061),(37,1794235),(38,15571099801),(39,0x7f03701b00c205b),(40,0x7f83c41ce0be),(41,0xf007501fc0bc05c),(42,0x7002e815007f),(44,0x1fe0eb074039c1920b6),(45,0x1fc0f1070032416c0a9),(46,3416123),(47,0x6102f0170076020),(48,0x7003441960c8),(49,0x15a08d01700b605202500e8038015),(50,0x8003c41dc0e805801840bc05c),(52,0x5b02a0130039),(53,14630977644),(54,0x2a80f006401c00c205b),(55,0x10007f83b81d00e7),(56,0x5d82e016e0a6),(57,25704661084),(58,0x5f826007f03880c4058028),(59,0x9a00e0048013),(60,3113005),(61,0xfe075839c1c003b),(62,25502294113),(63,0xd201840bc01d),(64,15101141161),(65,0x3f81e00e607003680fe05f),(66,0x7f83ac1ce0a9),(67,1794217),(68,0x10006d02ec16e03d),(69,0x7f03701780b803c),(70,0x1d00e6070834019c0c9),(71,0x2a80c805402600a4028),(72,0x7403841b00b7),(73,0x738384152099),(75,0x6401c40b8052),(77,0x7f83c41d00e7),(78,0x155038819c0b8052),(79,0x5f826c07f01c00dc06401f),(80,0xbf83c00c205b),(81,0x7f03801740b6),(82,0x1fc0e6070032416c0a9),(86,0x7803200b8052),(87,0xdf05e02ec15409f),(88,0x34a06c0310148088015),(91,0xe807083401920c6),(100,0xfe067031017809e049),(101,0x7883841900a9),(106,28253503523),(109,2089179),(112,7248502804),(129,0x1e00c805402600e0052),(135,0x9a00dc048019),(147,0xeb05f02ec14609a),(151,0x5e02ec15409f),(152,0x1d00e706302d81500a2),(153,0x6402a0130052),(157,0x17e03f81c407602f),(162,0x8003fc1bc0bb),(164,15503646889),(165,0x9a00f006e019),(166,14832697541),(167,0x6202e0148088032),(168,0xbf01fc0bc02f),(170,0x2000f107603a015e0a7),(171,0x2000f1074039c1a00af),(179,0xbd03f81b80bc05c),(180,62128514474025),(183,0xbe01c40c205b),(184,0x64026008a018),(193,0x9a00e0046014),(196,0x34a06202e0148092044),(197,0xf007303200fe048),(200,0xeb05d82dc15e09a),(201,0x1cc0c805402600cc052),(207,0xaa01840b6019),(208,0x1dc0eb06d03381840aa),(209,0x7883841bc0c9),(215,0xe105b0278132088),(226,0x7783801be09e),(234,25503285340),(236,0xe605401fc0e2028),(239,0x2000ff070037c17c09e),(240,17114710203),(243,0x1900b605402600a4036),(244,0x6202e0148064019),(247,3112989),(253,50031738945561),(254,0x17e03f818407601f),(255,0x5501cc0e006d02600cc052),(256,0x9c03f01d00d805c01e),(257,0xbe81880a4037),(262,0x2fc0eb05d828c0fe05e),(263,0x788384152099),(284,0x450160088038012),(292,0xb20124086024),(305,25502163003),(311,26106159122),(313,0xec075839c1760af),(317,0xc205b8288132097),(337,0xb201fc0de06701600a403c01c),(339,0x1fc0ea07303200de048),(342,0x6702e0148092032),(356,0x34a18d03101700a4037),(357,0xd281880a4037),(369,16174882969),(370,0x5680c205e02d814807601d),(381,25502294075),(390,25502113852),(392,0xaa0170092014),(407,17047617766),(417,0xf005d02a00fe070),(440,0xf107603ac1ce0ca),(464,0xb201b0092024),(519,0x33a07f03801a80cc05e02e016c0a401e),(536,0x10006f82f016009f),(555,0xd801880a4032),(587,25502253147),(594,0x6202e0148088024),(595,3514709),(596,3547445),(598,0xc2013005801c),(600,0xd401880a4032),(602,0x1b00bf05c027c132088),(604,0xc6013805c01e),(605,0xd281880a4032),(608,3186971),(610,10940022933),(611,25502253115),(612,0x17e03f819c0c204f),(616,0x1fe0ef074039c17e09e),(621,3449141),(628,3547447),(629,59380540866633),(633,0x77833814e09e),(635,3383643),(643,3449173),(654,3514721),(658,3449189),(660,0x8003fc1e20de),(665,0x2a80b604c01700a4036),(673,3481969),(675,0xce81880a4032),(680,0x17e03f8178076037),(683,15705358435),(754,0xc4013805c01e),(760,0x4c02100b0044015),(761,0x6f82e016e09f),(762,0xc4813005801c),(766,3481959),(774,0xee07583281760a3),(777,0xb20188092024),(780,3383679),(782,0x7f03801740a8),(784,3416445),(802,28186648668),(819,0xaa01700a4019),(822,25502253153),(830,0xaa01700b6049),(832,0x2cc06e033818806e029),(833,0x13401c00c8048019),(835,0x6102f0170078020),(840,0xea05702b01560a7),(841,25502122043),(843,0x9c02e0108078038018),(848,12483739699),(857,0x1e20e106f03601a0099),(859,0x2000df05f02e016009f),(862,0x17e03f818406e01f),(866,0x7802e815007f),(881,1884259),(885,0xe006883301900c7),(892,0xf107583a01ce0c6),(894,0xb201b0088029),(898,0x2fc16003f81840b804f),(899,1917037)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1643516,get4 s1643516 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1643516 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x29e2dd833f00a5 0x16e41a8805b0012 0x16ec2e180a30096 0x33c0d0405b814a) (w 0x9cc010841101f6 0x99c03583df0e0e 0x1c1c03540a384d2 0x169c02580a30df2)) (q (w 0xeec02d82e3002a 0x13cc0b3812e80d7 0xecc06783f9084a 0x16e2051c131075e) (w 0x1ac02a804b0142 0x2862dd85c300b6 0xec40d0812501f5 0x284239820d07f2))) (q (q (w 0x12c051826904ce 0xcc03580a700aa 0x16c2dd85c3067e 0x442e040558776) (w 0x170c00585b906a2 0xb6016856c80d7 0x7c014806703b9 0xf7c22382f705e2)) (q (w 0xb2425c401f88ce 0x1c141c286bd0053 0x141c28e81ff0a66 0x54418085610aca) (w 0x79400f406786a2 0x5e40ba8067061a 0x11dc1fc81f700ca 0x542d3802d08e6)))) (q (q (q (w 0xd4419f849105c6 0x1ac1df85c30b72 0x15400585bb00b6 0x169c03d800a803f) (w 0x1e01380070096 0x141c310816f00d9 0x1b2013c56f0ada 0xd442b085070022)) (q (w 0x1af420740118b86 0x5bc03685a30a06 0x9c02983c70022 0x170c1a88301067e) (w 0x33c1ec40118746 0x111c0aa806101f6 0xf7c00484110042 0x12441db846703aa))) (q (q (w 0x3ec306861c804f 0xf541f786eb02ae 0x2420886f90042 0x1662010c491076e) (w 0x425d402d8cfa 0x103c16383c90972 0x1544027847702a2 0x84383802d0d7a)) (q (w 0x186427b831f0512 0x9c2b0855b0a0e 0xcfc1d180110876 0x16e41a88301003e) (w 0x62dd85c3000e 0xa2008c67d054d 0x19f42d883850992 0x1af41a881510602))))) (q (q (q (q (w 0x862dd833f0b86 0x9e14483df07a9 0x144c2b0831f08ce 0xc0419f80110042) (w 0x16ec1a8847307f2 0x9c0ea40118b86 0x13dc2b0831f08ce 0xfe400885030a0e)) (q (w 0xd44180833f08e6 0xb2a008c5bb0b86 0x141c33e85b1070a 0xc0419f80110ade) (w 0x2642f240118b76 0x17d423b81510642 0xfac1f6861909ee 0x140c283807f0192))) (q (q (w 0x167c016838509d6 0xd4400080110b32 0xcfc00385b90602 0x600f85bb0b86) (w 0x1ca003c0410aed 0x1f42e04011867e 0x2642028200803f 0xc8423b847302a2)) (q (w 0x16e42e0830106a2 0x67419f81cd0096 0x156c27b85c30022 0x862dd8001003e) (w 0xb9420286970d0d 0x21c04185b908e6 0x4ec00a81fd0292 0x156c27b85c30022)))) (q (q (q (w 0x170401085a703d6 0x7c2b085070cce 0x462dd833f0002 0xc0400a80870b71) (w 0x842d38011003f 0xd441c2840e8023 0x21c2ab85b9078e 0x540fe85470292)) (q (w 0x156c00f81810b86 0xcfc02e82630ada 0x4421d80010b76 0x2641638200802b) (w 0x11dc0a8831f0642 0x22c2ad861909ee 0x124401b81e5061a 0x12c2dc8301033a))) (q (q (w 0x12c2dc83510b4e 0x170c19f80150b4e 0x600880010b76 0x122c24185f303bd) (w 0x460008211037a 0x4006c48b0019 0x1bc10a84d0802b 0x17c0f085a6803f)) (q (w 0x74017842d0172 0x7c22f845d096a 0x42dd833f0026 0x7600a80330022) (w 0x400e83bd003d 0x7424380ac803b 0x16e418085bb067e 0x5600a800101b6)))))) (q (q (q (q (q (w 0x1704180833f012d 0x16e42dd8051003b 0x3400a800101b6 0x67c2bc400d8002) (w 0x16ec33685610a0e 0x1c1c00680db0b72 0x7e0008085002b 0x16e418083bb0265)) (q (w 0x7c006800101b6 0x16ec04d801c801b 0x3400080db0b72 0x402c8014803b) (w 0x3600e800d0022 0x78410586b70389 0x1704350817b0a52 0x16f41c2809d03d2))) (q (q (w 0x71c2458301001a 0x16ec0cf8011067e 0x406d85b90af2 0x16fc2098018802b) (w 0x7941c68431015e 0x166c0bf814b03d2 0x169c0f08145038a 0x122c00a806903f6)) (q (w 0x67c28684a90b7a 0x16e418085bb067e 0x44006800101b6 0x19f42d740158af2) (w 0x5fc2a382e30a06 0xcfc2e0859b0dc6 0x36c2dc83010b76 0x54008800d0002)))) (q (q (q (w 0x1243718202802b 0x16ec00a843b0b36 0x406d85b90602 0x1a42000c00d0022) (w 0x7cc00181e302b6 0xdc0d381a503e2 0x3f2006c1bd040a 0x7cc00181270322)) (q (w 0x81401b81a7034a 0xb6c0464003837a 0xbe400781a3016e 0xeec197400f877e) (w 0x4011800f009a 0x166c06e810e8023 0x191426d85790b16 0x562dc833d0b82))) (q (q (w 0x24400683bb0005 0x5404084930626 0x12c00780810022 0x5c2e140038002) (w 0x20400b400d8b4e 0x169c00080230b86 0xe000800f0006 0x23c0c982a30d01)) (q (w 0x140c2fe84e9013e 0x12c422b856f0a42 0x79c0bf84bb0a8e 0x2242d3400f83de) (w 0x16e419e8693061a 0x136c01c858a8023 0x12c2d381eb0302 0x123c1db8030802b))))) (q (q (q (q (w 0x131c1a183df0e0e 0x401185c305f6 0x5e02585a70016 0x5600b80150ac1) (w 0xfb41f5838b0be1 0x184c12481990033 0x15cc0b880dd0dfa 0x149426d80150aee)) (q (w 0x6040f580170ac2 0x56001804b0b4e 0xc3c30982490031 0x3742bb81710dfa) (w 0xfc0f68238802f 0xc3c0c1819b00ee 0x37400b8041036a 0x149428384db011e))) (q (q (w 0x129c1c9830e802f 0x6626b84df0a8e 0x1a0c1ca8397029d 0x65a00ec0410032) (w 0xdc400740198032 0xf4031826f0512 0x12b406e84c10032 0x79c0bf801d0ae6)) (q (w 0x40c247801100d2 0x7541ef83e907d6 0x7bc03c8693092e 0xcf400b85130ac2) (w 0x170c00a85b90602 0x3e00180010046 0x41f480cb0b05 0x460018041001e)))) (q (q (q (w 0xe142c080090afd 0x125c2b080b1070e 0x1c02082530022 0x21c2dc83010006) (w 0x6341564007801e 0x16d42eb8385094a 0x32c2da40118196 0x11ac0088253002b)) (q (w 0xcf418080030002 0x241f480870b72 0xc4400a40098e0e 0xfa400485610a0e) (w 0x16e419e80030002 0x16e400380e1010e 0x24c003c00f010e 0x1d422040098002))) (q (q (w 0x1142f884d505ce 0xf406a838901be 0xc3c0c483a10086 0x1864004818b04a6) (w 0x156c29285070a86 0xfa424b85610ac6 0x16e42e08301067a 0x170c07f8087041e)) (q (w 0x400380030046 0x62c0b485b88013 0x8c2e1800b03b2 0x170400480030002) (w 0x3e40f980048017 0x1c410280350076 0x8c2e181c30d8a 0xc00480130002))))))) (q (q (q (w 0x6a002c00b000e 0x30c0e484b5008e 0x8c00681af0926 0x240098001062e) (w 0x1600280070006 0x25412284c504f5 0xe0c16b82db029a 0x9417981af0d66)) (q (w 0x72402b803b091e 0x6ba005c3170186 0x724061848f0056 0x8d422286b2801b) (w 0x2c00684b50166 0x13406181c900ae 0x4c002848f062e 0xc00080070012))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

set_option maxRecDepth 65536 in
private def yy_s2438119 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3211569) (lf 286739) (lf 286739)) (lf 0x7582b41560a3) (lf 0x73832418e0c3) (lf 6644342821)) (node (node (lf 0xb404e026012a092) (lf 0x5d02a0074028) (lf 0xb404e026012a092) (lf 0xb404e026012a092)) (lf 11879686313) (lf 14027432133) (lf 8389501005)) (node (node (lf 12684861595) (lf 0x7f03500fc054) (lf 12684861595) (lf 12684861595)) (lf 12416622745) (lf 50583239802900) (lf 0x7883bc1d20d1)) (node (lf 94569275629730) (lf 17114325175) (lf 0x6e836c1aa09d) (lf 0x8083fc1f20e1))) (node (node (node (lf 13423149193) (lf 3227973) (lf 13423149193) (lf 13423149193)) (lf 4094042157) (lf 0x64831c18a089) (lf 0x74039c18c0a6)) (node (node (lf 18143619751945) (lf 1474612) (lf 18143619751945) (lf 18143619751945)) (lf 33538661834789) (lf 7449731143) (lf 62129856929895)) (node (node (lf 6375596055) (lf 0x7303800cc060) (lf 6375596055) (lf 6375596055)) (lf 0x5f82f417609b) (lf 0x708364192099) (lf 0x2000f107603a01a00b0)) (node (lf 0x5b82a414e0a3) (lf 17248542905) (lf 69825364451407) (lf 3195139))) (node (node (node (lf 1204243) (lf 3195229) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 1663051) (lf 0xf807483981900a8)) (node (node (lf 0x1b00b80500264128088) (lf 0x7802d80e0036) (lf 0x1b00b80500264128088) (lf 0x1b00b80500264128088)) (lf 0x3e01c00dc064016) (lf 53331750395977) (lf 0x7f83c41de0eb)) (node (node (lf 0x1200108078038018) (lf 0x7e03c00f8070) (lf 0x1200108078038018) (lf 0x1200108078038018)) (lf 0x27803d01d00d005801c) (lf 0x6f83741b609b) (lf 0x8083e41d20b9)) (node (lf 26940786647049) (lf 0x10005f02e01600a0) (lf 53332690051153) (lf 3211535))) (node (node (node (lf 46730922074131) (lf 98966247473176) (lf 46730922074131) (lf 46730922074131)) (lf 16040452267) (lf 0xda06703301960c2) (lf 0xee07603ac1940aa)) (node (node (lf 0x6d82ec136093) (lf 0x6d03200b4048) (lf 0x6d82ec136093) (lf 0x6d82ec136093)) (lf 31339638497305) (lf 0xf006883381980c8) (lf 0x1fc0f007783a81cc0ae)) (node (lf 11208532131) (lf 0x1f80bd05d02d015809c) (lf 68725718605901) (lf 8523726910)) (node (lf 0x7482e41620a9) (lf 5167980613) (lf 0x1c20de06e03601a00a0) (lf 3178785)))) (node (node (node (node (lf 1335443) (lf 3178809) (lf 1335443) (lf 1335443)) (lf 0x7582ec15e0ab) (lf 0x73032018e0c2) (lf 6577225764)) (node (node (lf 1237015) (lf 0x6d02a00b4028) (lf 1237015) (lf 1237015)) (lf 0xf005882b81580a8) (lf 15906480325) (lf 0x7883b41d60cd)) (node (node (lf 14832378013) (lf 1917034) (lf 14832378013) (lf 14832378013)) (lf 16711622825) (lf 0x6e83641aa0c5) (lf 0x7883b41d20d1)) (node (lf 1368103) (lf 0x5f82ec16e09f) (lf 0x7e83841ba0cd) (lf 17249067233))) (node (node (node (lf 0x86013005801c) (lf 3227975) (lf 0x86013005801c) (lf 0x86013005801c)) (lf 7315365933) (lf 0x7483641920c7) (lf 0x7883a41ce0c9)) (node (node (lf 84122774184073) (lf 0x7802d00e0034) (lf 84122774184073) (lf 84122774184073)) (lf 33538661720085) (lf 14966989007) (lf 69826572574799)) (node (node (lf 12819112095) (lf 0x7e03800f8060) (lf 12819112095) (lf 12819112095)) (lf 0x5f02f017609a) (lf 0xe006c8350190098) (lf 6577340466)) (node (lf 0x7382dc1520a7) (lf 12685090977) (lf 0x7f83841be0db) (lf 3350935))) (node (node (node (lf 5570207763) (lf 3178861) (lf 5570207763) (lf 5570207763)) (lf 3154468903) (lf 0x29405a0270130096042) (lf 61030076801067)) (node (node (lf 50031738707987) (lf 0x6402e809003a) (lf 50031738707987) (lf 50031738707987)) (lf 0x5f02e016e0a6) (lf 0x2a00700288138098048) (lf 0x7883bc1ce0cf)) (node (node (lf 10805813401) (lf 0x7f03f00fc07c) (lf 10805813401) (lf 10805813401)) (lf 12685107357) (lf 0x6f03701b609a) (lf 8389492828)) (node (lf 0x3801800a4048008) (lf 5570601027) (lf 53332622835744) (lf 3326223))) (node (node (node (lf 46731190542357) (lf 0x6a02600a8018) (lf 46731190542357) (lf 46731190542357)) (lf 0x1dc0be05802bc1540a6) (lf 6241755211) (lf 7584194667)) (node (node (lf 1286173) (lf 0x7803200e0048) (lf 1286173) (lf 1286173)) (lf 0x27003901b00d0050018) (lf 6107603027) (lf 0x1fc0ef075039819c0ae)) (node (lf 1351717) (lf 69823216705591) (lf 53332555767837) (lf 0x8083fc1de0bf)) (node (lf 0x1d00b00548298148088) (lf 0x66832418a0c3) (lf 0x2000e106e03601a00a0) (lf 3178789)))) (node (node (node (node (lf 1122313) (lf 3178813) (lf 1122313) (lf 1122313)) (lf 0xea05d02b81580ab) (lf 44535120453701) (lf 60480052543526)) (node (node (lf 87421443301523) (lf 0x7802a00e0028) (lf 87421443301523) (lf 87421443301523)) (lf 3557187603) (lf 5436465227) (lf 0x7e83c41da0cd)) (node (node (lf 0x1b80bc0500274134094) (lf 2080894) (lf 0x1b80bc0500274134094) (lf 0x1b80bc0500274134094)) (lf 1531963) (lf 14832804037) (lf 0x8083c41d20d1)) (node (lf 56628540153895) (lf 0x7f82fc16e0af) (lf 0x1f80dd06d035019809c) (lf 17249050849))) (node (node (node (lf 13691617436) (lf 3195211) (lf 13691617436) (lf 13691617436)) (lf 15906218155) (lf 0x74832418a089) (lf 0x74839c1920a9)) (node (node (lf 88520954912905) (lf 0x5d02d8074036) (lf 88520954912905) (lf 88520954912905)) (lf 0x3c01a80c8048014) (lf 16040714443) (lf 69826438324303)) (node (node (lf 14966579355) (lf 0x7c03980f0066) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 1794139) (lf 2072789)) (node (lf 0x7382dc15e0a7) (lf 17248526497) (lf 0x7f837c1b60cf) (lf 3326217))) (node (node (node (lf 5570256915) (lf 3342701) (lf 5570256915) (lf 5570256915)) (lf 7449468967) (lf 0x75833c19a0cb) (lf 0x6c035818809402a)) (node (node (lf 0x5d827c13a09b) (lf 0x7302e80cc03a) (lf 0x5d827c13a09b) (lf 0x5d827c13a09b)) (lf 0x5f02dc14c096) (lf 0x70834419e0c9) (lf 0x7f83bc1d60e7)) (node (lf 0xe00508278138098) (lf 0x7e82f41760b5) (lf 1810525) (lf 17249050861)) (node (lf 97318121824393) (lf 13624713411) (lf 0x70837c1ba0a1) (lf 3277077))) (node (node (node (lf 0x22805400e006002a012) (lf 0x7302600cc018) (lf 0x22805400e006002a012) (lf 0x22805400e006002a012)) (lf 0x13003800c405c02c) (lf 7315529805) (lf 7315742765)) (node (node (lf 6241361947) (lf 1736788) (lf 6241361947) (lf 6241361947)) (lf 0x5c82dc16a099) (lf 6107586579) (lf 62129789829168)) (node (lf 29140078370853) (lf 69823216672799) (lf 68725718556701) (lf 0x8003fc1bc0be)) (node (lf 1400875) (lf 0x6a032018a0c2) (lf 811043) (lf 3211559)))) (node (node (node (node (lf 0x840120050009) (lf 3309887) (lf 0x840120050009) (lf 0x840120050009)) (lf 3020251173) (lf 43985364631560) (lf 0x74839c18e0a7)) (node (node (lf 86871620378770) (lf 0x5b02d006c034) (lf 86871620378770) (lf 86871620378770)) (lf 3959840803) (lf 5302214727) (lf 0xf007683a81980ac)) (node (node (lf 6375612447) (lf 0x7803680e005a) (lf 6375612447) (lf 6375612447)) (lf 0x3e01e00ec06402a) (lf 0x7083641aa0c9) (lf 0x2000f107703b01d00b0)) (node (lf 0x24c03601700a004e022) (lf 12819341473) (lf 69825498701915) (lf 17248952545))) (node (node (node (lf 1433759) (lf 3178833) (lf 1433759) (lf 1433759)) (lf 12684992677) (lf 0x1d00d00648318188088) (lf 0x7c83a41920a9)) (node (node (lf 0x1b00a004c8258128088) (lf 0x6d02d80b4036) (lf 0x1b00a004c8258128088) (lf 0x1b00a004c8258128088)) (lf 0xbc05c02d4148094) (lf 0x1dc0de068033c1940c6) (lf 0x5b80e006f035019809c02e)) (node (node (lf 0x1bc0be050027c134096) (lf 0x7c03a80f006a) (lf 0x1bc0be050027c134096) (lf 0x1bc0be050027c134096)) (lf 68723570860077) (lf 0x5e02e016c0a401a) (lf 17249018089)) (node (lf 0xe605b02b814e0a2) (lf 0xbe05e02e01600a0) (lf 0xfe070037c1b409e) (lf 3260685))) (node (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 0x6d833c1960c3) (lf 0x7683ac1960ab)) (node (node (lf 0x6d82ec13a09b) (lf 0x7e02e80f803a) (lf 0x6d82ec13a09b) (lf 0x6d82ec13a09b)) (lf 66524279136309) (lf 0x78834419a0c9) (lf 0x7f83bc1d60af)) (node (lf 6644080675) (lf 12685058205) (lf 53332555816989) (lf 0x10007e83b01b80bc)) (node (lf 97318121808009) (lf 4899512387) (lf 0x7083741b20a1) (lf 3277079))) (node (node (node (lf 0x6a827412a093) (lf 0x7e02600f8018) (lf 0x6a827412a093) (lf 0x6a827412a093)) (lf 0x7882c415e0ad) (lf 14027432139) (lf 7584194637)) (node (node (lf 6241361941) (lf 0x7503500d4054) (lf 6241361941) (lf 6241361941)) (lf 0x5c82dc152099) (lf 51132995624981) (lf 0x7883bc1da0e9)) (node (lf 0x24803401600a004a022) (lf 12819325087) (lf 0x7e83841ba0db) (lf 0x8083fc1fa0f1)) (node (lf 0x25406a01700b0056022) (lf 56629748359235) (lf 7181459523) (lf 3195179))))) (node (node (node (node (node (lf 548883) (lf 3244337) (lf 548883) (lf 548883)) (lf 0x7582ec15a0ab) (lf 0x73833c1920c7) (lf 7315431461)) (node (node (lf 0xd404e026012a092) (lf 0x6402a0090028) (lf 0xd404e026012a092) (lf 0xd404e026012a092)) (lf 0x7882c415a0a9) (lf 14832771277) (lf 8389500973)) (node (node (lf 14832345243) (lf 1785946) (lf 14832345243) (lf 14832345243)) (lf 16711622837) (lf 46734747664404) (lf 0x7883bc1d20b1)) (node (lf 98967322140834) (lf 17114325167) (lf 0x7e83741b60cd) (lf 17249067257))) (node (node (node (lf 368669) (lf 3342661) (lf 368669) (lf 368669)) (lf 7315267629) (lf 0x6c83441920c7) (lf 0xee074039c18c0a6)) (node (node (lf 0x38010006402c014) (lf 0x7002d00c0034) (lf 0x38010006402c014) (lf 0x38010006402c014)) (lf 33538661834773) (lf 7449862223) (lf 69826572574827)) (node (node (lf 6375858207) (lf 0x7503800d4060) (lf 6375858207) (lf 6375858207)) (lf 0x5e82ec15609b) (lf 0x7c83841b2099) (lf 811091)) (node (lf 0x7382a414e0a3) (lf 12819243169) (lf 69825364451359) (lf 3219847))) (node (node (node (lf 1543675923) (lf 3277149) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 58829979623499) (lf 0xf807803a41900a8)) (node (node (lf 1269787) (lf 0x7c02d80f0036) (lf 1269787) (lf 1269787)) (lf 0x3801b80c804c016) (lf 62128917192781) (lf 0x7883bc1d60cf)) (node (node (lf 10805829785) (lf 0x7f03c00fc070) (lf 10805829785) (lf 10805829785)) (lf 0x27807c01e80e805801c) (lf 0x6e836c19609b) (lf 0x10007c83a01b00b8)) (node (lf 0x700300148098048008) (lf 0x10005e02e01600a0) (lf 53332690051105) (lf 3244303))) (node (node (node (lf 46731190509587) (lf 0x5b026006c018) (lf 46731190509587) (lf 46731190509587)) (lf 12819226791) (lf 0xea06703301960c2) (lf 0x7603ac1940aa)) (node (node (lf 0xba04f0270136092) (lf 0x7003200c0048) (lf 0xba04f0270136092) (lf 0xba04f0270136092)) (lf 66524279119913) (lf 0xf0070034419c0cc) (lf 0x1e00ef075039819c0ae)) (node (lf 11476967587) (lf 1564735) (lf 68725718605853) (lf 8523595838)) (node (lf 0x7482c4152089) (lf 5704851525) (lf 0x2000e106f03701b00a0) (lf 3211553)))) (node (node (node (node (lf 1597587) (lf 3211577) (lf 1597587) (lf 1597587)) (lf 0x7582ec1560a3) (lf 0x7303381900c7) (lf 7248314404)) (node (node (lf 30238650343447) (lf 0x7002a00c0028) (lf 30238650343447) (lf 30238650343447)) (lf 3691421747) (lf 15906611405) (lf 0x7883b41d60ad)) (node (node (lf 12684861589) (lf 1966192) (lf 12684861589) (lf 12684861589)) (lf 16711622809) (lf 14832836821) (lf 0x7883b41d20b1)) (node (lf 30239321546787) (lf 0x7f82fc1760b7) (lf 0x7e83841ba09d) (lf 17249050873))) (node (node (node (lf 1417373) (lf 3293511) (lf 1417373) (lf 1417373)) (lf 11879686315) (lf 0x6c832418e089) (lf 0x7883a41ce0a9)) (node (node (lf 0x5c826412e095) (lf 0x7c02d00f0034) (lf 0x5c826412e095) (lf 0x5c826412e095)) (lf 0x3c01c00d4064024) (lf 16040730831) (lf 69826572574767)) (node (node (lf 14966595743) (lf 0x7f03800fc060) (lf 14966595743) (lf 14966595743)) (lf 0xbe05e02ec15409a) (lf 0xf807003641a8098) (lf 2072825)) (node (lf 0x5b82bc14e0a3) (lf 17248526521) (lf 0x70837c1b609f) (lf 3178761))) (node (node (node (lf 1812127763) (lf 3195245) (lf 1812127763) (lf 1812127763)) (lf 4228243499) (lf 0x29406a0270130096042) (lf 0x6e03601ac0c404a)) (node (node (lf 0x23403a00f0070036012) (lf 0x6a02e80a803a) (lf 0x23403a00f0070036012) (lf 0x23403a00f0070036012)) (lf 0x5f02e016e096) (lf 0x2a0070030014409c04c) (lf 0x7883bc1ce0af)) (node (lf 0x70828413a099) (lf 16980091067) (lf 0xde06e036c19409a) (lf 8389492796)) (node (lf 97318121824421) (lf 5033746499) (lf 53332488618016) (lf 3178773))) (node (node (node (lf 46732801155093) (lf 1245208) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 7315497035) (lf 68727060930667)) (node (node (lf 2214830107) (lf 0x7c03200f0048) (lf 2214830107) (lf 2214830107)) (lf 0x27007801c80d8050018) (lf 5704933443) (lf 1974385)) (node (lf 29139809902627) (lf 69823216705583) (lf 68725987057741) (lf 0x7f83bc1be0bf)) (node (lf 0x1d00b80548298148088) (lf 0x6a832418a0c3) (lf 843875) (lf 3195173)))) (node (node (node (node (lf 40134926082057) (lf 3195197) (lf 40134926082057) (lf 40134926082057)) (lf 0xea05d02b01560a2) (lf 44535120437257) (lf 56631426072614)) (node (node (lf 0x5b826412e093) (lf 0x7c02a00f0028) (lf 0x5b826412e093) (lf 0x5b826412e093)) (lf 3959873587) (lf 5436465223) (lf 0x7e83c41da0ad)) (node (node (lf 1302559) (lf 0x7003680c005a) (lf 1302559) (lf 1302559)) (lf 34638710399019) (lf 0x6e835418a095) (lf 0x8083c41d20b1)) (node (lf 56628003266595) (lf 0x7f82fc16e09f) (lf 0x1f80e006e835019809c) (lf 0x8083e41e20e1))) (node (node (node (lf 385055) (lf 3244363) (lf 385055) (lf 385055)) (lf 11879686309) (lf 0x7483641a20c9) (lf 0x7c83c41d20c9)) (node (node (lf 0x6c8284132095) (lf 0x6402d8090036) (lf 0x6c8284132095) (lf 0x6c8284132095)) (lf 0x3c01c00d4048014) (lf 14966972615) (lf 69826438324271)) (node (node (lf 12819095703) (lf 0x7e03980f8066) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 52233044189211) (lf 2072757)) (node (lf 0xb605702a014e0a2) (lf 17248493745) (lf 0x7f837c1b609f) (lf 3178765))) (node (node (node (lf 0xa403200d0058028013) (lf 3162479) (lf 0xa403200d0058028013) (lf 0xa403200d0058028013)) (lf 7449600047) (lf 0x6d83341960c3) (lf 0x6e035818809402a)) (node (node (lf 0x6d827c13a09b) (lf 0x7502e80d403a) (lf 0x6d827c13a09b) (lf 0x6d827c13a09b)) (lf 1515577) (lf 0x78834419e0c9) (lf 0x7783ac1ce0cf)) (node (lf 1335331) (lf 0x7e82f41760ad) (lf 53332555817045) (lf 16980484317)) (node (lf 0x7482c41520a7) (lf 13624729795) (lf 0x70837c1a20a1) (lf 3162391))) (node (node (node (lf 86321931657363) (lf 0x7502600d4018) (lf 86321931657363) (lf 86321931657363)) (lf 0x13003800c4058028) (lf 6241755205) (lf 68726792478797)) (node (node (lf 2214830101) (lf 0x6d03500b4054) (lf 2214830101) (lf 2214830101)) (lf 12416639145) (lf 0x2a405a02a014c084012) (lf 0x7103701b00a0030)) (node (lf 3020234789) (lf 0x27c03f01d00d805c01e) (lf 0x5700c005d02d015009801c) (lf 0x10007f83b81bc0be)) (node (lf 58827831877675) (lf 0x6a033018a0c2) (lf 7181492323) (lf 3227943)))) (node (node (node (node (lf 0x6482a4132089) (lf 3350935) (lf 0x6482a4132089) (lf 0x6482a4132089)) (lf 4094009387) (lf 43985364615176) (lf 0x77839c18e0a7)) (node (node (lf 0x5b0278130097) (lf 0x5d02d0074034) (lf 0x5b0278130097) (lf 0x5b0278130097)) (lf 3959840787) (lf 6375989323) (lf 0xfc07683a81980ac)) (node (node (lf 2080595991) (lf 0x7c03680f005a) (lf 2080595991) (lf 2080595991)) (lf 0x3e01e00ec06401a) (lf 0x7083641aa099) (lf 0x1e20ee07603a01a00b0)) (node (lf 0x24c06601700a004e022) (lf 17248542909) (lf 53332690034719) (lf 0x2020fe07e03e01e00e0))) (node (node (node (lf 1695903) (lf 3211601) (lf 1695903) (lf 1695903)) (lf 15906218149) (lf 0x1d00d80648318188088) (lf 0xf807803a41cc0c8)) (node (node (lf 0x1b00b8050026412c094) (lf 0x7002d80c0036) (lf 0x1b00b8050026412c094) (lf 0x1b00b8050026412c094)) (lf 1499191) (lf 1712209) (lf 0x5b80fc07003781a809c02e)) (node (node (lf 1318945) (lf 0x7e03a80f806a) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 0x5c02d814809401a) (lf 17249018073)) (node (lf 1384489) (lf 0x10005f02f01700b0) (lf 0xfe070037c19c09e) (lf 3293453))) (node (node (node (lf 84672462880915) (lf 3187075) (lf 84672462880915) (lf 84672462880915)) (lf 16040468655) (lf 0x75833c1960c3) (lf 0x7783ac1960ab)) (node (node (lf 0x5d827c136093) (lf 0x7f02e80fc03a) (lf 0x5d827c136093) (lf 0x5d827c136093)) (lf 31339772715033) (lf 0x7883841a20cd) (lf 0x7f83bc1ce0cf)) (node (lf 2886000675) (lf 16980091061) (lf 51133398294605) (lf 2089087)) (node (lf 0x7482c41520a5) (lf 46734412128323) (lf 0x7083741a20a1) (lf 3195163))) (node (node (node (lf 99516339658901) (lf 0x7f02600fc018) (lf 99516339658901) (lf 99516339658901)) (lf 11879702697) (lf 13758980293) (lf 7584194605)) (node (node (lf 6241624093) (lf 0x7803500e0054) (lf 6241624093) (lf 6241624093)) (lf 0x7c82e416e0a9) (lf 46734814781461) (lf 0x7883bc1da0d1)) (node (lf 95119098552483) (lf 17114325179) (lf 0x7083741b609d) (lf 0x8083fc1fa0e1)) (node (lf 0x5d82bc15a0ab) (lf 0x146027012008e042) (lf 7181459491) (lf 3244331))))) (node (node (node (node (node (lf 548899) (lf 3309873) (lf 548899) (lf 548899)) (lf 0x5d82bc1560a3) (lf 0x73833c18e0c3) (lf 7248560196)) (node (node (lf 0xd405a027012a092) (lf 0x6a02a00a8028) (lf 0xd405a027012a092) (lf 0xd405a027012a092)) (lf 16174686381) (lf 15906513101) (lf 0x5b00f807003681a809802c)) (node (node (lf 10805813397) (lf 1835104) (lf 10805813397) (lf 10805813397)) (lf 0x5c82d4152099) (lf 0x5c02a8148088014) (lf 0x7883bc1a20b1)) (node (lf 98967590576290) (lf 17114325151) (lf 0x7e83741b609d) (lf 0x8083fc1e20e1))) (node (node (node (lf 630813) (lf 3162439) (lf 630813) (lf 630813)) (lf 4094009381) (lf 0x7483441920c7) (lf 0x77039c18c0a6)) (node (node (lf 0x380100064028008) (lf 0x7302d00cc034) (lf 0x380100064028008) (lf 0x380100064028008)) (lf 29140480991253) (lf 14027448523) (lf 69826572574823)) (node (node (lf 10805829787) (lf 0x7803800e0060) (lf 10805829787) (lf 10805829787)) (lf 0x5f82ec15609b) (lf 0x7c8364192099) (lf 811059)) (node (lf 0x5b82bc1520a7) (lf 17248542897) (lf 0x2bc06002f816809c01e) (lf 3227907))) (node (node (node (lf 1812111379) (lf 3277151) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 58829979639883) (lf 1925227)) (node (node (lf 50031738724379) (lf 0x7e02d80f8036) (lf 50031738724379) (lf 50031738724379)) (lf 0x3e01b80c804c016) (lf 62128917192777) (lf 0x7883bc1d60af)) (node (node (lf 0x70828413e099) (lf 0x7e03e00f8078) (lf 0x70828413e099) (lf 0x70828413e099)) (lf 12685107381) (lf 0x6f836c19609b) (lf 2072701)) (node (lf 0x3801800a404c024) (lf 4765294659) (lf 53332622934096) (lf 3260687))) (node (node (node (lf 46732801122323) (lf 0x5d0260074018) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 1679437) (lf 0x7703ac1940aa)) (node (node (lf 0xda04f0270136092) (lf 0x7303200cc048) (lf 0xda04f0270136092) (lf 0xda04f0270136092)) (lf 66524279119897) (lf 0xf0070034419c0c8) (lf 0x1fc0f007783a819c0ae)) (node (lf 11476983971) (lf 34638576148527) (lf 53332555767885) (lf 69826371108926)) (node (lf 0x1700b00548298148088) (lf 5704884293) (lf 0x2000e106f03701a00a0) (lf 3277089)))) (node (node (node (node (lf 1597603) (lf 3277113) (lf 1597603) (lf 1597603)) (lf 0xba05702b01560a2) (lf 0x73033818e0c2) (lf 1892455)) (node (node (lf 0x11600f006002e012) (lf 0x7302a00cc028) (lf 0x11600f006002e012) (lf 0x11600f006002e012)) (lf 3959857203) (lf 0x1d80dc06803341940c4) (lf 0x7e83b41d60cd)) (node (node (lf 14832345237) (lf 2031736) (lf 14832345237) (lf 14832345237)) (lf 0x7c82e4152099) (lf 14564368581) (lf 0x8083c41da0b1)) (node (lf 56627600613411) (lf 0x7f82fc1760af) (lf 0x1f80e006e83681a80cc) (lf 0x8083f41e20e1))) (node (node (node (lf 1679517) (lf 3342663) (lf 1679517) (lf 1679517)) (lf 11611234469) (lf 0x7483441920c5) (lf 0x7c83a41ce0c9)) (node (node (lf 0x6c826412e095) (lf 0x7e02d00f8034) (lf 0x6c826412e095) (lf 0x6c826412e095)) (lf 0x3c01c00d4064014) (lf 13893198023) (lf 69826438324327)) (node (node (lf 10671579287) (lf 0x7503980d4066) (lf 10671579287) (lf 10671579287)) (lf 0x5e02ec15409a) (lf 0xf806c8350190098) (lf 2040021)) (node (lf 0x7382bc14e0a3) (lf 12685025441) (lf 0x7f83841be0cf) (lf 3211529))) (node (node (node (lf 3422740499) (lf 3244397) (lf 3422740499) (lf 3422740499)) (lf 7449468971) (lf 0x6783341960c3) (lf 0x6e03601ac0c402a)) (node (node (lf 0x23405a00f0070036012) (lf 1523770) (lf 0x23405a00f0070036012) (lf 0x23405a00f0070036012)) (lf 0x5c02dc14c096) (lf 0x68833c19a0c9) (lf 0x7f83c41de0cf)) (node (lf 15100813469) (lf 0x5e82ec16a0ad) (lf 0x6e036c19409a) (lf 8389361724)) (node (lf 92919941079177) (lf 5570617411) (lf 0x70837c1ba0d1) (lf 3195157))) (node (node (node (lf 46732801187861) (lf 0x6d02600b4018) (lf 46732801187861) (lf 46732801187861)) (lf 62125695672361) (lf 5436448837) (lf 8389501035)) (node (node (lf 1946378261) (lf 0x7e03200f8048) (lf 1946378261) (lf 1946378261)) (lf 12416639157) (lf 5704933395) (lf 62129856946257)) (node (lf 2751766563) (lf 69823216705567) (lf 68725987057693) (lf 0x8003fc1dc0de)) (node (lf 0x1d00b805802a414c088) (lf 0x6a83341920c5) (lf 876643) (lf 3227941)))) (node (node (node (node (lf 0x8400a0030009) (lf 3277117) (lf 0x8400a0030009) (lf 0x8400a0030009)) (lf 0xea05d02b81560a2) (lf 43985364631620) (lf 0x7783a41ce0c7)) (node (node (lf 0x5b827c132097) (lf 0x7e02a00f8028) (lf 0x5b827c132097) (lf 0x5b827c132097)) (lf 3691405347) (lf 6376005711) (lf 0xfc07803b41d40cc)) (node (node (lf 2214846487) (lf 0x7303680cc05a) (lf 2214846487) (lf 2214846487)) (lf 33539064487963) (lf 14295802005) (lf 0x7883a41a20b1)) (node (lf 56628540137507) (lf 0x1fc0bf05d02d815c09e) (lf 1826911) (lf 17249018097))) (node (node (node (lf 647199) (lf 3293515) (lf 647199) (lf 647199)) (lf 12685025453) (lf 0x1d00d8068032418c0c4) (lf 0x7c83c41d20a9)) (node (node (lf 0x6c826412a089) (lf 0x6a02d80a8036) (lf 0x6c826412a089) (lf 0x6c826412a089)) (lf 0x5e82d414a095) (lf 16040714439) (lf 69826438291535)) (node (node (lf 14966579351) (lf 0x7f03980fc066) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 51133398278171) (lf 1745077)) (node (lf 0xe605702a014e0a2) (lf 17248493729) (lf 0xfe070037c1b40ce) (lf 3195149))) (node (node (node (lf 10134659219) (lf 3285391) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 0x7583341960c3) (lf 0x7783b41d60cb)) (node (node (lf 0x5d8274136093) (lf 0x7802e80e003a) (lf 0x5d8274136093) (lf 0x5d8274136093)) (lf 31339772813353) (lf 0x7883841a20cf) (lf 0x7783ac1ce0af)) (node (lf 2617548835) (lf 0x7e82f417609d) (lf 53332555817037) (lf 16980484285)) (node (lf 0x7482e41520a7) (lf 0x6503181880c3) (lf 0x8083841be0a1) (lf 3211543))) (node (node (node (lf 99516071190675) (lf 0x7802600e0018) (lf 99516071190675) (lf 99516071190675)) (lf 97318524526761) (lf 7315497029) (lf 68726792478765)) (node (node (lf 4093911069) (lf 0x7003500c0054) (lf 4093911069) (lf 4093911069)) (lf 12416639129) (lf 1744981) (lf 62129789599792)) (node (lf 3557105701) (lf 12819325111) (lf 0x7083741b60d5) (lf 0x10007f83b81bc0be)) (node (lf 58827831894059) (lf 0x6a03301900c5) (lf 6913024067) (lf 3309863)))) (node (node (node (node (lf 11275534473) (lf 3178821) (lf 11275534473) (lf 11275534473)) (lf 7315234859) (lf 0x6c832418e0c5) (lf 0x7703a01ce0c6)) (node (node (lf 0x5b027812e092) (lf 0x6402d0090034) (lf 0x5b027812e092) (lf 0x5b027812e092)) (lf 1482805) (lf 7449731147) (lf 0xfc07803b41980ac)) (node (node (lf 4228112411) (lf 0x7e03680f805a) (lf 4228112411) (lf 4228112411)) (lf 0x3c01d80c805401a) (lf 0x6c8354192099) (lf 0x2000f107703b01a00b0)) (node (lf 0x24c06601b00b804e022) (lf 12819308721) (lf 69825498701903) (lf 3162371))) (node (node (node (lf 1695919) (lf 3342673) (lf 1695919) (lf 1695919)) (lf 15906349229) (lf 0x1d00d8068032418c088) (lf 0xf807803a41cc0a8)) (node (node (lf 0x1b00b804c8258128088) (lf 0x7302d80cc036) (lf 0x1b00b804c8258128088) (lf 0x1b00b804c8258128088)) (lf 34638307680295) (lf 53331750412361) (lf 0x5b80fc06f035019809c02e)) (node (node (lf 53328528793625) (lf 0x7f03a80fc06a) (lf 53328528793625) (lf 53328528793625)) (lf 68723570810925) (lf 0x5e02d814809401a) (lf 16712016089)) (node (lf 26940786663461) (lf 0x10005f02f01700a0) (lf 0xfe06f836819c09e) (lf 3326221))) (node (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (lf 11745452199) (lf 0x75836c19e0cb) (lf 0x7703b01d60ca)) (node (node (lf 0x6d827c136093) (lf 0x6a03200a8048) (lf 0x6d827c136093) (lf 0x6d827c136093)) (lf 66524279136297) (lf 0x7883841a20c9) (lf 0x7f83bc1ce0af)) (node (lf 3422871587) (lf 16980091053) (lf 68725718605909) (lf 69826438225983)) (node (lf 0x7482e41520a5) (lf 5704818755) (lf 0x7083641a20a1) (lf 3244315))) (node (node (node (lf 0x6a8274132095) (lf 98967321215016) (lf 0x6a8274132095) (lf 0x6a8274132095)) (lf 0x7882c415e0a9) (lf 14832738507) (lf 68727060930637)) (node (node (lf 10805813403) (lf 0x7c03500f0054) (lf 10805813403) (lf 10805813403)) (lf 0x7c82e416e099) (lf 51132995510293) (lf 0x7883bc1da0b1)) (node (lf 99517145063587) (lf 12819292335) (lf 0x6e836c1aa0cd) (lf 17249067261)) (node (lf 0x7582bc15a0ab) (lf 0x146033013808e042) (lf 7315677253) (lf 3309867))))) (node (node (node (node (node (lf 0x810108044012) (lf 3326257) (lf 0x810108044012) (lf 0x810108044012)) (lf 0x7582bc1560a3) (lf 0x67032018e0c2) (lf 7248560164)) (node (node (lf 0xd405a0270130095) (lf 1376296) (lf 0xd405a0270130095) (lf 0xd405a0270130095)) (lf 16174686377) (lf 14832738501) (lf 0x7e83c41da0eb)) (node (node (lf 12684894365) (lf 1884262) (lf 12684894365) (lf 12684894365)) (lf 12416524441) (lf 50583239688212) (lf 0x8083c41da0e9)) (node (lf 98967590600869) (lf 0x5f82ec16e0af) (lf 0x7083741aa0cd) (lf 17249067249))) (node (node (node (lf 630829) (lf 3211591) (lf 630829) (lf 630829)) (lf 7315234853) (lf 0x68832418e089) (lf 0x7c83c41d20e7)) (node (node (lf 88520954929301) (lf 0x7502d00d4034) (lf 88520954929301) (lf 88520954929301)) (lf 33538930286629) (lf 14027448519) (lf 62129856897071)) (node (node (lf 10805829783) (lf 0x7c03800f0060) (lf 10805829783) (lf 10805829783)) (lf 0x5f02f01760aa) (lf 0xf807003641a80c8) (lf 679987)) (node (lf 0x7382bc1520a7) (lf 17248542881) (lf 0x70837c1b60cf) (lf 3326211))) (node (node (node (lf 3422724115) (lf 3318163) (lf 3422724115) (lf 3422724115)) (lf 7449485359) (lf 58829979607107) (lf 59930565173291)) (node (node (lf 50031738740763) (lf 0x7f02d80fc036) (lf 50031738740763) (lf 50031738740763)) (lf 0x5f82dc14e097) (lf 0x2a00600288138098048) (lf 0x7f83c41de0e7)) (node (node (lf 15100813471) (lf 0x7f03e00fc078) (lf 15100813471) (lf 15100813471)) (lf 12685107373) (lf 0x6f03701b60ca) (lf 68726792364093)) (node (lf 0x380148098048008) (lf 5033730115) (lf 53332622934048) (lf 3293455))) (node (node (node (lf 29139004497941) (lf 0x640260090018) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 5167996997) (lf 1941613)) (node (node (lf 0xda05d027813809b) (lf 0x7503200d4048) (lf 0xda05d027813809b) (lf 0xda05d027813809b)) (lf 66524279021593) (lf 0xf007003441980c8) (lf 0x1fc0f0077839819c0ae)) (node (lf 93469629776035) (lf 34638576148511) (lf 68725987057749) (lf 0x8083fc1de0df)) (node (lf 0x1d00b805802a414c0a4) (lf 0x288054026012008a042) (lf 0x2000e106f03601a00a0) (lf 3293473)))) (node (node (node (node (lf 13020446866) (lf 3309881) (lf 13020446866) (lf 13020446866)) (lf 0xea05702b01560a2) (lf 1646665) (lf 60480052543558)) (node (node (lf 0x11601b007802e012) (lf 0x7502a00d4028) (lf 0x11601b007802e012) (lf 0x11601b007802e012)) (lf 3557187619) (lf 1695823) (lf 0x7e83b41d60ad)) (node (node (lf 14832607389) (lf 2064508) (lf 14832607389) (lf 14832607389)) (lf 0x1f00b905b02d0150098) (lf 14564368533) (lf 0x7883b41a20b1)) (node (lf 56628003282983) (lf 0x7f82fc17609f) (lf 0x1f80e006e83681a809c) (lf 17249050865))) (node (node (node (lf 1679533) (lf 3162443) (lf 1679533) (lf 1679533)) (lf 12684992683) (lf 0x7483641920c5) (lf 0x7c83a41ce0a9)) (node (node (lf 0x6c8284132097) (lf 0x7f02d00fc034) (lf 0x6c8284132097) (lf 0x6c8284132097)) (lf 0x3801a80c8048014) (lf 14966972619) (lf 61030076833871)) (node (node (lf 12819095707) (lf 0x7803980e0066) (lf 12819095707) (lf 12819095707)) (lf 0x5f02ec15409a) (lf 0xf80700364190098) (lf 2039989)) (node (lf 0x7382dc14e0a3) (lf 17248526513) (lf 0x7f83841be09f) (lf 3293449))) (node (node (node (lf 5570224147) (lf 3309933) (lf 5570224147) (lf 5570224147)) (lf 4228243495) (lf 0x6d833c19a0cb) (lf 0x6e03601ac09402a)) (node (node (lf 87421711769747) (lf 0x7002e80c003a) (lf 87421711769747) (lf 87421711769747)) (lf 0xbe05c02dc14c096) (lf 0x78834419e0cd) (lf 0x7f83c41de0af)) (node (lf 15100813465) (lf 0x5e82ec16a09d) (lf 0x6f036c19409a) (lf 68726725247036)) (node (lf 0x7482a414e0a5) (lf 13356277955) (lf 0x8083841be0dd) (lf 3227925))) (node (node (node (lf 0x22803400e006002a012) (lf 0x7002600c0018) (lf 0x22803400e006002a012) (lf 0x22803400e006002a012)) (lf 0x13001880b8058028) (lf 6241787981) (lf 7315742797)) (node (node (lf 4093878299) (lf 0x7f03200fc048) (lf 4093878299) (lf 4093878299)) (lf 0x5c82dc16a0a9) (lf 6107586627) (lf 62129789829200)) (node (lf 3557072931) (lf 69823216672815) (lf 68725718556749) (lf 0x8003fc1dc0be)) (node (lf 0x1d00b805802a4148088) (lf 0x66032018a0c2) (lf 811075) (lf 3309861)))) (node (node (node (node (lf 0x840120030009) (lf 3277119) (lf 0x840120030009) (lf 0x840120030009)) (lf 1417261) (lf 40136872591368) (lf 0x7783a41ce0a7)) (node (node (lf 0x5b827c12e093) (lf 0x7f02a00fc028) (lf 0x5b827c12e093) (lf 0x5b827c12e093)) (lf 3691405331) (lf 7449747535) (lf 0xfc07803b41d40ac)) (node (node (lf 4228128799) (lf 0x7503680d405a) (lf 4228128799) (lf 4228128799)) (lf 34638576115755) (lf 0xdc06c0354188094) (lf 0x2000f107703b01d00d0)) (node (lf 56628540203047) (lf 12819341489) (lf 53332690034767) (lf 17249018081))) (node (node (node (lf 0x87013805c01e) (lf 3342667) (lf 0x87013805c01e) (lf 0x87013805c01e)) (lf 15906250925) (lf 0x1b00d00648318188088) (lf 0x7883a41920a9)) (node (node (lf 0x1700a004c8258128088) (lf 1490998) (lf 0x1700a004c8258128088) (lf 0x1700a004c8258128088)) (lf 12148056213) (lf 16040845519) (lf 69826438291503)) (node (node (lf 14966841503) (lf 0x7803a80e006a) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 0x5e02e016c0a404a) (lf 2039929)) (node (lf 0xe605b02b81500a7) (lf 17248428193) (lf 0xe006f836819c09e) (lf 3244301))) (node (node (node (lf 10403094675) (lf 3309935) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 0x75836c19a0cb) (lf 0x7783b41d60ab)) (node (node (lf 0x6d8274136093) (lf 0x7c02e80f003a) (lf 0x6d8274136093) (lf 0x6d8274136093)) (lf 31339772813337) (lf 0x70834419a0c9) (lf 0x7f83bc1d60cf)) (node (lf 2885984291) (lf 12685058221) (lf 68725987057755) (lf 16980353213)) (node (lf 0x7482a414e089) (lf 1613893) (lf 0x7083741b20d1) (lf 3227927))) (node (node (node (lf 0x6a826412a093) (lf 0x7c02600f0018) (lf 0x6a826412a093) (lf 0x6a826412a093)) (lf 11879702701) (lf 7315628109) (lf 8389533805)) (node (node (lf 4093878293) (lf 0x7303500cc054) (lf 4093878293) (lf 4093878293)) (lf 16711622839) (lf 51132995625029) (lf 62129655382064)) (node (lf 3557138469) (lf 12819325103) (lf 0x7083741b60cd) (lf 0x7f83b81bc0be)) (node (lf 0x25403a01700b0056022) (lf 1630279) (lf 6913024035) (lf 3162411)))) (node (node (node (node (lf 13423018121) (lf 3195205) (lf 13423018121) (lf 13423018121)) (lf 3288703013) (lf 0x74832418e0c5) (lf 0x7703a01ce0a6)) (node (node (lf 1253401) (lf 0x6a02d00a8034) (lf 1253401) (lf 1253401)) (lf 31339638579221) (lf 6375989319) (lf 1957999)) (node (node (lf 6375596059) (lf 0x7f03680fc05a) (lf 6375596059) (lf 6375596059)) (lf 0x3e01d80c805401a) (lf 0x7c83841b20c9) (lf 0x2000f107703a01a00b0)) (node (lf 96218610196643) (lf 12819308705) (lf 69825498701855) (lf 3187075))) (node (node (node (lf 13825851550) (lf 3277139) (lf 13825851550) (lf 13825851550)) (lf 0x1d80bc05802b41540a4) (lf 0x1d00d80680324188088) (lf 0xf007483981900a8)) (node (node (lf 0x1b00b8050026412c088) (lf 0x7502d80d4036) (lf 0x1b00b8050026412c088) (lf 0x1b00b8050026412c088)) (lf 0x3e01c00dc064026) (lf 62128917192783) (lf 0x7883bc1d60e7)) (node (node (lf 53328528777241) (lf 0x7c03c00f0070) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810909) (lf 0x6f83741b60cb) (lf 16712016057)) (node (lf 31339370061861) (lf 0x10005f02f01600a0) (lf 1843297) (lf 3162383))) (node (node (node (lf 29138736029715) (lf 92369177608216) (lf 29138736029715) (lf 29138736029715)) (lf 12819226795) (lf 0x75836c1960c3) (lf 0x7703b01d60aa)) (node (node (lf 0x6d82ec13e09b) (lf 1638472) (lf 0x6d82ec13e09b) (lf 0x6d82ec13e09b)) (lf 66524279136281) (lf 0xe006883381980c8) (lf 0x1fc0f007783a81cc0ce)) (node (lf 6644129827) (lf 16980091037) (lf 51133398294557) (lf 8523726942)) (node (lf 0x7482a414a089) (lf 46734412161093) (lf 0x2000e106f03701b00d0) (lf 3277083))) (node (node (node (lf 0x6a82d4132095) (lf 0x5b02a006c028) (lf 0x6a82d4132095) (lf 0x6a82d4132095)) (lf 16174686383) (lf 15906480331) (lf 68727060930605)) (node (node (lf 10537361557) (lf 0x7e03500f8054) (lf 10537361557) (lf 10537361557)) (lf 12416622761) (lf 50583239802948) (lf 0x8083c41de0e9)) (node (lf 99517413531813) (lf 12819292319) (lf 0x7e83741b60d5) (lf 0x8083fc1f20f1)) (node (lf 0x5d82b41560a3) (lf 0x67832418e0c3) (lf 7315677221) (lf 3178801))))))
set_option maxRecDepth 65536 in
private def yy_prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16a4a5c3d10cb9 0x1f0401b494d80ba 0x1e8442e87c0929f 0x65c4a8c007006e) (w 0x11641ea4953832a 0x238a4abc3ff12ab 0xda43b0495987c6 0x25761a2832892b7)) (q (w 0x11744afc5b10a8d 0x1a3c346803092c3 0x1e7442d87b292c7 0x259e00389658052) (w 0x198a4b4c06500da 0x1e74003496b88be 0x25b63cf80650f3b 0x1ed24b7c6a10c21))) (q (q (w 0x25ce01489718f46 0x5a40b349758f82 0x8f423f803092ef 0xc24bcc65f0cca) (w 0x5dc4b2497b8b06 0x1e840034965800e 0x25fe3b5832892fb 0xca24acc95911e9)) (q (w 0x3842a4498186f2 0x21bc03588a29307 0x261e3bc876c930b 0x11fc2a649898d9a) (w 0x11fc11880309317 0x263e2f68652931b 0x2646018844f007d 0xfa4c9c77f0ed9)))) (q (q (q (w 0x19b4325499584ce 0x1afc33249978bda 0x266e364803e9333 0x26760d1862f0c41) (w 0x267e2f686690c99 0xfa4d0c20b0cc9 0x26524d1c6dd096a 0x216c40e49a5896a)) (q (w 0x17bc00349a7905e 0x1ca24d4c7a30f42 0xd5c01849ab89d2 0x26be2f58606935b) (w 0xaaa4d8c3e30c11 0x20a24d9c28d066e 0x21643f9482990b2 0x26d62f586088fe7))) (q (q (w 0x1d824dbc5570e99 0xd7401849b98d4a 0x26f62ba85489377 0xf0a4dfc45f0a9d) (w 0xbb416549c1850e 0x27162cc87629387 0x1dba4e3c37b12b9 0xd4419449c98d8e)) (q (w 0x272e14383c086a3 0x26ba4e6c34b0651 0x21743ed49cf8cee 0xdc06687c10fb7) (w 0x1d8c251876093a3 0x2756349803093a7 0x17244ebc4970ebd 0xfdc30749d98b3a))))) (q (q (q (q (w 0x2776131803e93b7 0xca24efc6db0ed9 0x6a430f49e18716 0x27961ba82ca93c7) (w 0x279e2f586a50c21 0x183a4f4c5eb0c25 0x27b635289eb8bd6 0x27524f7c3811385)) (q (w 0x1a4439049d58d22 0x27ce35a875e93e3 0x106a4fac0e1065d 0xa2c15749f7898a) (w 0x27ee33b874893f3 0x153a4fec7270a05 0x13142e449ff81c2 0x280e19b831a9403))) (q (q (w 0x1ea601b87a90f91 0x1f2617f82870771 0x2702502c27b0771 0xbfc4e549c185fe) (w 0x275e24a89d6940f 0x204a504c6770e95 0x215440b481390ba 0x205e01b83730f8a)) (q (w 0x1892505c6c11325 0x53c05f4a0d8312 0x1c8412d8716941f 0x284e14383ba9423) (w 0x18724cdc6cb1335 0x14842f34a158806 0x283e1838a0e942f 0x1dd250cc3810ee1)))) (q (q (q (w 0x1c7a3bac3830d9e 0x25ea50dc4b1094a 0x4cc1df497b8b0a 0x1b2c38f4a1d824e) (w 0x288624383f2943f 0x288e46f851f1209 0x122c018858b0d35 0x289e17982c8944b)) (q (w 0x1b2c514c1ad0c3d 0x26ee1af89ba9457 0x28b617981a903d9 0x28be1e8847b07e5) (w 0x259a417c85b105d 0x215a221c4470886 0xdc35c87c7108e 0x28ce1f186049463))) (q (q (w 0xf0251ac06b0559 0x19b43a44a378702 0xd8c19883be9473 0x1e763cf879c9477) (w 0x1ac280479f8522 0x28fe3d98028947b 0xab2520c3810edd 0x11ac2244a4380ce)) (q (w 0xda329c6530c9a 0xf744be497592ea 0x21743d047a38f46 0x25f633486048f43) (w 0x19b43a54a458bda 0x19bc1f28604948f 0x13b44b34a498bda 0x6443094a4b89d6)))))) (q (q (q (q (q (w 0x293e2b38748949b 0x151a528c66d0e9d 0xf843024a538b2a 0x295e17683c294ab) (w 0x1bda52cc6ad0c21 0x13143774a5b898a 0x27de1f189f694bb 0x153a52fc6ad0c1d)) (q (w 0x17b43034a6188c6 0x29960d7862494c7 0xa4224882f0f65 0x299e3c7871c8f67) (w 0x1d7a534c57f0a8d 0x1a7c3074a6b8d46 0x29be19882aa94db 0x13fa538c69f0e35))) (q (q (w 0x5d41574a7387c6 0x29de0ba89b494eb 0x1d3253cc1750565 0x6543084a7b8662) (w 0x5d41554a7d8bd6 0x2a0626285c494ff 0xaba541c1910c21 0x199c3024a8580d6)) (q (w 0x2a260ba89ae950f 0x183a536c3f714d9 0x1d7a545c6a10be6 0xcdc3a64a8d8d4a) (w 0x2a46373865c951f 0x1d22526c5eb1499 0x19dc3024a938cce 0x2c0708a60952b)))) (q (q (q (w 0x2a5e335874894c3 0x1d8a54cc77d1431 0x1ab43af4a9b86d2 0x2a7e34f871c953b) (w 0x1f1442a87e50281 0x1f0c01b4aa1806e 0x2a8e3348a628f87 0x1db2552c69f0ec1)) (q (w 0xf8c20a4aa78efa 0x2aae18383b89553 0x28ca556c69f0cbd 0x2ac62f58aaf8cee) (w 0x1dc2559c6d10ed9 0x19dc3774ab58efa 0x2ae63c3876c956f 0x1dc255dc0f50b8d))) (q (q (w 0x19ec3034abd8f06 0x2b0614682aa957f 0x2ae2429c85b10a5 0xdec3bb4ac38d8e) (w 0x2b1e1e88462958b 0x24b23dfc85b0f7d 0x22c2564c5eb0bda 0x29ca565c28d0516)) (q (w 0xe0c3b74acd89d2 0x1c7a568c6cf159f 0x1dba569c27d0d9e 0x2b5e3678ad5871a) (w 0x28ca470c3e311c1 0x121426f4ad98bd6 0xdfc04a82ca95b7 0xeac1cd82c895bb))))) (q (q (q (q (w 0x16242c5803095bf 0x15b455d874c95c3 0xa4c1b4831a9577 0x2b960d482c895c7) (w 0x181c30585ef07cd 0x209642d882495cf 0x2ba601b87bf0ffd 0x1a5634a802f0d2d)) (q (w 0xcbc193810112f1 0x2bae2f586108d2f 0x137438f4aed8312 0x19dc47d4aef8f32) (w 0x2bce31c874295e3 0x1bc40b4826b03c9 0x2bde0f8899e95eb 0x2be60a380df0271))) (q (q (w 0x2bee09280fd02a1 0x1d7a57ec20b064d 0x1b443bb4aff8b32 0x2c0e2ab87489603) (w 0x2c1600d8525017d 0x1bda583c165064d 0x6c05b4b09892e 0x2c360b181849617)) (q (w 0x2c3e02b80ff0109 0x207a588c66911f1 0x824193481f90ba 0x91412182be9627) (w 0x1ed442e880104de 0x21644104b158052 0xa41f387b71043 0xa44b88800962f)))) (q (q (q (w 0x1e84003497184de 0x2c660a683be8f43 0xc258dc56b0e91 0x8dc2458b1d8212) (w 0xf0258fc3bb077a 0x121438f4b218256 0x17743904b238e32 0x2c962ab88f28bbb)) (q (w 0x1812593c66b0e95 0x211c3dd4b298e46 0x3e415647bb8052 0x19c19f82ac9657) (w 0x2cbe2cf8762965b 0x94415f4b3186e2 0x15ac0144b3384a6 0x1d2c3a4833f067a))) (q (q (w 0x2cde19f874c966b 0x16a43b84b398ada 0x1efe3df80369677 0xc9a59ec0f90e99) (w 0x1a2c0184b3f8406 0x80c0184b418d12 0x2d16361803e9687 0x17c0514b478d8a)) (q (w 0x2d2e26d85e49693 0xca25a6c1310651 0x19cc0144b4f824a 0x21743da8b350cea) (w 0x2ce435880370f82 0x1f0607e83bc8f6b 0x12e259ac01b0181 0x1b4c32e4b5188ba))))))) (q (q (q (q (q (q (w 0x12ac3904b5388ba 0x12a438f4b558e32 0x5241e14b57896e 0x177c0a7852c96b3) (w 0xd8c3b04b5b8bca 0x2d7e22e866296bb 0x2b1a5b0c01b017d 0x8b45864ac788f6)) (q (w 0x1dd63c38774961b 0x2c125b1c2f515b9 0x1e940034b05861a 0x1e3d380068f4b) (w 0xa23d3c7b90051 0x1ef401447b78f6e 0x1ee63e280368053 0x13ca01bc7c7006d))) (q (q (w 0x216c3e944f3907e 0x1f1642d87f68f7b 0x1faa3e3c85d0f99 0x21743fc47cd90ba) (w 0x1fae42e88308fa7 0x212a3fbc85d1081 0x21643e747f990ba 0x1f5e42c87d68f9f)) (q (w 0x1e923f6c8590fd9 0x21543d347a590b2 0x1ee642a87b88f4f 0x1f9a3d7c8470f5d) (w 0x211c41547e7908e 0x20c642388349057 0x1ec201bc847006d 0x206c40347b19036)))) (q (q (q (w 0x1e40d8006900f 0x2732014c81b0051 0x5cc4d7481b86ea 0x19741188664906b) (w 0x210622f83d4907f 0x14fc2c0883f0061 0x212e0ba89b2908f 0x215632e883f0d39)) (q (w 0x190a42cc02d01c5 0x216e30f86250852 0x8dc42ec22b0cbd 0x15f442349cd8512) (w 0x2d964258898908f 0x2625b3c25d007d 0x1c1c32e4b69826a 0xec2da4b6b8dfe))) (q (q (w 0xe42dd45b58b72 0x2db625b86e70b73 0x225c49a8a4d118d 0x19dc3368936949b) (w 0x2dc62f6860496df 0x2b245b9c66d0c09 0x2dde5b8893c96eb 0x192a5bcc13101c5)) (q (w 0x29ac45f4b7b8d42 0x24f25beca9b1182 0x2dde5bb8b7f8cda 0x103252cc5f314b1) (w 0x12a42724b818966 0x2e0e09a809a89cb 0x2e1625984af07a9 0x8325c3c6290c39))))) (q (q (q (q (w 0xf42578665107e 0x2e2e5a0865c9713 0x2e361058b410cbd 0x59a5c7c1ad0c49) (w 0x5425c8c26104ca 0x4c0e44b938256 0x19b445f4b9585ce 0xb7c16e885e972f)) (q (w 0x21fc17388629733 0x1a843264b999732 0x2e6e484890b120e 0x2e7626184bf12e9) (w 0x171409f813d827a 0x249c49f88770b8e 0x2e861058696973f 0x2e8e25484b30879))) (q (q (w 0x2e9649385571235 0x240a5d3c293057d 0x2ea648889050b32 0x2eae43e82d910fd) (w 0x2eac16e82e31131 0x27642b289749757 0xb8c45049d98b8e 0x3ac29c4bad910e)) (q (w 0x275c3dc87e50282 0x13a42a985c50b8e 0x2ec63f08140975f 0x23da5d9c5eb120d) (w 0x2ede3948bb58bd6 0x15945dcc3e509fd 0xccc3ce8a3f1777 0x17bc2f8806d00ca)))) (q (q (q (w 0xa3439482af1582 0x2efe395890e977b 0x2f060a087a70fc9 0x1ca25e1c7d70f85) (w 0x13a45de4bc5851a 0x228448282e302ea 0x23c448688871206 0x1eda5e3c8cd177e)) (q (w 0x3244b34bc98f9e 0xdb41b589749797 0x253c3378972979b 0x1cc44874bcf8c0e) (w 0x2f1e1888bc717a3 0xb025e9c4b5080d 0x154c2804bd586d2 0x23ea5ecc06b17af))) (q (q (w 0x239a5edc8f914d6 0x29625eec937098a 0x5c41554bdf8322 0x4ec1df4be18666) (w 0x2f9626085c497c7 0x2f9e0c7818d12a1 0x1ca25f4c1410b95 0x2fb62fc8beb89de)) (q (w 0x21425f7c2850e39 0x25ca5f8c6850052 0x2fce304894f08ea 0x217a5fac4f10f49) (w 0x15945f24bf780d6 0x13ac276879c97f3 0x154c2748a3c97f7 0x2ffe352895a97fb)))))) (q (q (q (q (q (w 0x1822600c55512e5 0xabc27dc72309f6 0x2f861468be09807 0x15944b94c0585c6) (w 0x1a944924c078ad2 0x1a8c4ad4c099242 0x303635f861c9817 0x28fc607c55b1771)) (q (w 0x17c403680650f3a 0x1ca460282af0bde 0x13a414681751823 0x30562578ac69827) (w 0x274260bca6311f1 0x5d430549d1849a 0x306e0ba8ac09833 0x2f3e2f686b3179d))) (q (q (w 0x17ac54486b717e5 0x6b401f4bf382ea 0x19e426186ee983b 0x308639888f0983f) (w 0x106a611c3311835 0x4ac1df4c258026 0x30a6610890e984f 0xa3419a806d0559)) (q (w 0x223c34388909857 0x30be100865e985b 0x182a618c5ed1211 0x275c2e24c3387c6) (w 0x1f8c3df8c07186b 0x274418c4c378fc2 0x2f0c04649d18636 0x13fa5e1c2c11666)))) (q (q (q (w 0x14021edc4eb07b6 0x2ef261cc4ed00ca 0xa340ba8bbd9806 0xf6c61c87a49877) (w 0x1f0c4a78a3f180e 0x16741b58c3d8f7e 0x30ac3af87610b3e 0xa145ce8890987f)) (q (w 0x31062a8897b0b8a 0x28fc60383e50a0d 0x30b2621c7bf129e 0x1d6462186a90d62) (w 0xab419883bf1882 0x30dc09d814100d6 0xd8c1b6836b13b2 0x30fc615828d0ec6))) (q (q (w 0xc6a616c17702de 0x1d642a483310186 0x2fec1f28a3e9883 0x2742622c5010a0e) (w 0xa3461c8c450552 0xc7a4e8c16f1856 0x15244a780c3049a 0x1d744e88551180e)) (q (w 0x30b42ca859f0b3a 0x14c40bb816f187e 0x2ef61468bbd051a 0x712126c24d12e9) (w 0x70a123c24704a2 0x130c0ad801704e2 0x3342e5831f0982 0x28fc3ed8c070282))))) (q (q (q (q (w 0x253c3d587e10ffe 0x16741238c3d0f7e 0x30ac3b087630b3e 0xabc035806517c2) (w 0x5044ec41c3851a 0x30ec5de4251986e 0x2ef61f1850293b3 0x1cac616c2e31219)) (q (w 0x2f1c488888713b2 0x59410649d99852 0x23e025808e978f 0x30de27584ed0f41) (w 0x248a4ecc9d9121d 0x241261dc9250d46 0x17c44d449d993b2 0x182414c87a29353))) (q (q (w 0x253a3d1c9a90e52 0xf6c3d04c3f8fd6 0xf6e0348061147e 0x301c1ed8c370a01) (w 0x1d621edc7bf129e 0x17ac4d84c459376 0x31261f18416988f 0xf7451f80630f41)) (q (w 0x30dc28084ff07ca 0x18e3df894f180e 0x312e45386a31151 0x313645486a51149) (w 0x1712627c5ed114d 0x27644504c51973a 0x30d62ce8c3493b3 0x1d0a629c567151d)))) (q (q (q (w 0x18b43a14c558c66 0x314c4824c578a4a 0x1b41584c5993b2 0x192632481f898b7) (w 0x172262ec2e31835 0x1f8c4a789d70282 0x317e3ef80cc8fc7 0x25cc4a7859d0fc5)) (q (w 0x1f8e1b5836d17c2 0xc74066808f1691 0x1f7c3ec8973043a 0x16742e187b9129e) (w 0xdac1b4836d051a 0x1f6632381f8811f 0x275c2b58bc10b91 0x212a5a4c59d186a))) (q (q (w 0x27664ec8bc1985a 0x2d264b98b49129d 0x31644ec872d11e1 0x15ac1138b4893b3) (w 0x2a3c59c874b1582 0x5bc0fc4c2d866e 0x1f143da80cd063a 0x1e9c51f875f0fbe)) (q (w 0x15ac113805f011e 0x2ce43a58ac1055a 0xa3419b8c2d151e 0x2f92047c36b06da) (w 0x27644434be58ad6 0x30b65e4807093b3 0xc643b082270499 0x210a126c28d1582)))))))) (q (q (q (q (q (q (q (w 0x33262cc5730f4e 0x23ea08dc11b0096 0x2a3a630c8f70d4a 0x3cc5d84c638aae) (w 0x3ce61a85c70f7e 0x1d8a5d8c5571205 0x2c92299c31b0a66 0x11e426f4b258ace)) (q (w 0x319e341874a98cb 0x31ae4b98c698672 0x30d419c847112e9 0xdb43a687490b8a) (w 0x2282636c76306d6 0xa4c5ea49d993b2 0x31be341883497ab 0x31c61b6836b129d))) (q (q (w 0xce43a5821d0631 0x2e743f08be898e7 0x243c3c787bf1216 0x2fa61b5859d0b3e) (w 0x9c48682e30fc5 0xb8c61547e397d2 0x1f8e3f1890d17d3 0x70e17181750385)) (q (w 0x27643f18531121a 0x2fa412847e391e2 0x1d8c1b5836d180a 0xc740f8865e98eb) (w 0x3a419a80eb12c6 0x3ae14685c70282 0x3aa63bcc751219 0x2f6c35487bf0fc2)))) (q (q (q (w 0x31dc47f878f11f6 0x1d7c1b6836b0d3e 0x221c4ec87e30ec6 0xabc0b583da81d7) (w 0x1ac170828d180a 0xb841468a748fc3 0x307c51f47e380d6 0xa3419a8a4297b7)) (q (w 0x1d743df8bda9487 0x2f6e2ce859f06d6 0xaa40fc815b038d 0x284066831b063e) (w 0x29d4170828d00be 0x2e743ed87d30b96 0x1d8435186ab129e 0x1e3c47d8a4317b6))) (q (q (w 0x1f8c47f88fd180a 0x167c298828d05c2 0x9bc37942a98b3a 0x2e744b987ff08ea) (w 0xdac3ae8c710f7e 0x1d82379c59d0b3e 0x1e3c44886f313a2 0x30ac15682af0666)) (q (w 0x2214172806b0a0e 0x167415488951126 0xaa6298828d0b3e 0xaba379cc350fc1) (w 0x27c5cf416b82d6 0x1bcc4a2878f17c2 0xb843b1836b06da 0x23ec5218c508de7))))) (q (q (q (q (w 0x23fc47e8c050f1e 0xdac1b682e10de6 0xccc5ce46f38ec6 0x224461582ad0b8a) (w 0x2214172806b0f1e 0xdac37988951126 0x3ac154876306da 0x70a075c28d13b2)) (q (w 0x14c46028c0718e2 0x221c478890d0b3a 0xdb460282508553 0x15a4486876306d6) (w 0x5045ce85c884a3 0x1f8619a8b2a8de7 0x1ee43f28c050de6 0xb8c3c788fb0d52))) (q (q (w 0xa3412888ff11fa 0x1d8c1b5836d0ebe 0x11dc2398c1884a3 0x1aa4521894f12e6) (w 0x23f4602878f11f6 0x94417087e311fe 0x1d8c1b5836d0ebe 0x276407582a9110e)) (q (w 0x24645ce85ca81d7 0x301c3f2878f0282 0x70c1b58c710f72 0x246c3f18c0517d2) (w 0x1674444891d11e6 0x246a0e1c5990b3e 0xdac1b68c75175e 0xcd415642518ec6)))) (q (q (q (w 0x1f9414686f301e6 0xdb43af86a90f72 0x3002079c76306d6 0x31c460280f30ab2) (w 0xb8c3c788fb0d52 0x94447f88fd11e6 0x1712079c7630ebe 0x31c44b98b9d0aaa)) (q (w 0x301447d86a91486 0x23fc47e88f30f1e 0x1d7c07982e10fc6 0x3ce3b1836b06da) (w 0x13a42a98a3d175d 0xdac0798889110a 0x3ac0e1876306da 0x21142d240eb93b2))) (q (q (w 0x3ac48240f38f72 0x70e14687e081d7 0x23a2075cbd101d5 0x88c13742518f1e) (w 0xaa626286ef0dea 0x15562ce859f17e5 0x18922acc1ab0591 0x11bc2e345a58362)) (q (w 0x4c42a646f38b92 0x1f8e42580ea8fc3 0x2a3c3a5856b0499 0x274c2cf8b39066e) (w 0x23e298808f0ec6 0x1f8c0478c631111 0xb8c443408f81d6 0x222a047c08f049b)))))) (q (q (q (q (q (w 0x3ac19b808f18ba 0x1f842a3408f921a 0xf3c20f83ee81d7 0x23c3c5890e8fc3) (w 0x2de42a6478b93b2 0x1f963338c188fc7 0x23a422c82507f5 0xcdc504408f8e5a)) (q (w 0x27463dd87fc91fb 0x23c24eccaa10b8d 0x2cae5478a098ace 0x2caa5cfc2e11469) (w 0x23e482878b011e 0x24d20afc15f0fb1 0x23c488478b8bd6 0x130c23a86ee8fb3))) (q (q (w 0x2ebe19b8c5c9657 0x2b9a3ecc7d91141 0x2f4640f897302e6 0x2f6e1e8847b07dd) (w 0x2fa62fb818d0c21 0x27ea5f9c191174d 0x19fc3a54c018ace 0x1eda631c33918a3)) (q (w 0xcec3a64c759042 0x306263cc56d18ef 0x28fa63dc3e50cf2 0x2f8461582af12da) (w 0xcd462d496d851a 0xa441e4be1851a 0x1ca263ec4c718b7 0x90c1384c7f8be6)))) (q (q (q (w 0x1d82640c1c9038e 0x3240294c838d46 0x14e274828d00ca 0x25b2064c35d15c1) (w 0x13ec39485ef0be2 0x30840ba8c7b055e 0x243448782e3051a 0x29ac484496d9216)) (q (w 0x1544333875898f7 0x53c17a83bc990b 0x32261f18a44990f 0xdac645c6ab0ec1) (w 0x25b64b68886991b 0x1d7c53586a51259 0x32460ba8aa2991f 0x2efc4b64c939212))) (q (q (w 0xf4c256840692db 0x325e0358bbc992b 0x2f3264cc14f0bc5 0x242a64dc5610ac6) (w 0x15744784c9d91fa 0x25b664e896c993f 0x7e2650c6771121 0x712651c1570432)) (q (w 0xef2652c19d04e2 0x13a429c4ca7829e 0x17c42f58ca49953 0x1e8c39487f11002) (w 0x5d4157806509f6 0xccc27dc2e3051a 0x306c1b583690dd6 0xbd406047a385c6))))) (q (q (q (q (w 0x136c2f447f1829e 0x308e1718c229837 0x21dc170806b14e9 0x321e3c688c3190e) (w 0x17a40a78b9f10ed 0xcc44dd858909b6 0x1e8c4a2878d190e 0x25b414687d91852)) (q (w 0x2b823d1c36906c6 0x17662ec83bf050a 0x21de3338687182d 0x5d443b85d90eb1) (w 0x13ec3c683630e62 0xdac1b486eb180a 0x1d7a27dc90f121a 0x308c48645d98b42))) (q (q (w 0x25b43ec87a309f6 0x1afc30f44fb977e 0x21de2d089f28f47 0x13ea5dfc14f0181) (w 0x17cc4b744fb9782 0x17c14882ac92df 0xb0412782c29783 0x308e091894e982f)) (q (w 0xcdc1564c29893e 0x329612789e6990f 0x19dc37784110c09 0x30a2208c6a50bd6) (w 0xf141fd4cab92e6 0x1ea44168605093e 0x329409185eb0cee 0x1d7c24f84110ec2)))) (q (q (q (w 0x89465544118d4a 0x183a652c47301f6 0x10462f586a50822 0x32b62f8828f0e51) (w 0x2592633c33d18cd 0x11f4018496582de 0x32be2a4854f021e 0xc9a658c46707cd)) (q (w 0x1c941554cb38716 0x2f4441d4cb58c0e 0x56c0fb4bd1898e 0x4942f04cb78492) (w 0xca4117832e9973 0x32f61e7840c9977 0x10fa65fc0d90a99 0xac34d4cc18c66))) (q (q (w 0x5dc5314cc3805a 0x331e257854c998b 0x33261f283dd12cd 0x1dba55ec37b1579) (w 0x1a1c32e4ccb8da2 0x2efe2918bbe999b 0x1e72667c7230a05 0x5e2668c5ef0be2)) (q (w 0x26223f4cbfb0fd2 0x5d43034cd38b5a 0x335e0ba8a6299ab 0x172a66cc3811391) (w 0x13fa66dc4c9027e 0xaba2fec7290bfa 0x13dc39444fd89fa 0x17f62fe874899bb))))))) (q (q (q (q (q (q (w 0x1d8266fc2090cbd 0xb3a670c36f1666 0x1d2a671c1a506fa 0x1e2459d4ce5866e) (w 0x9ec1344ce786f6 0x1d7a675c1a719d3 0x1db2676c6a90b3a 0x13a42804cef8ef6)) (q (w 0x33ce1728a3499e3 0xa22597c36d165d 0xd141934cf584b6 0x33e61a5832699ef) (w 0x1ac6434cfb86f6 0x199c1988758990f 0x1dc267ec6070556 0x33fe1c287890b5e))) (q (q (w 0x151a680c65b065d 0x34042a74d038b66 0x20541a04d0181be 0x17b43944d058f4e) (w 0x34261e384489a0f 0x15bc3a44d0b893a 0x284e3c78a129a1b 0x20561a187a71029)) (q (w 0x14e41b180c30651 0xb0229cc5990ec6 0x3142045c3710116 0x1140654c51867a) (w 0x344623987489a1f 0x1d8a689c6811832 0x4861b882c10242 0x1efa68ac49d0a79)))) (q (q (q (w 0x15443a64d178d62 0x6cc3124d198662 0x34760d9861e9a37 0x315268fcc37129d) (w 0x1e846144c558f2a 0x1d8c4e980f29a43 0x34963c2876c9a47 0x349e104838d065d)) (q (w 0x183a694c25d0cbd 0x15742804d2b893e 0x15743a64d2d89d2 0xf8c6678a329a5f) (w 0x172c24a84c8999f 0x34ce24984ca9a63 0xa5e14b84ed0e51 0x1ca2520c7871481))) (q (q (w 0x1e1c66c4d358522 0x34de1c5877699b3 0x34e63bb86ff0ee1 0x46608b81190ec5) (w 0x151c69dc4b70cb9 0x1174361865c9a7b 0x35063bc87709a7f 0x1c5a6a1c38b0edd)) (q (w 0x17bc3044d4589aa 0x1ab43b04d4787b2 0x29d439289b09a93 0x1c4c3cd4d4b82ea) (w 0x13fa6a6c3bd0772 0x9946944d4f8aba 0x3546106865e9a53 0x1d8a694cd290369))))) (q (q (q (q (w 0x158c3a64d538b46 0x355e31589e29aab 0x19726acc12d0131 0x1de43b74d5b8d7e) (w 0x337e36a8cde9abb 0x31526afc6350e85 0x1ac6a54d618a3e 0x5bc14782ae9ac7)) (q (w 0xbcc1ba8ae49acb 0x35a60b689669acf 0x91c3084d6b82e6 0x88c4b94d6d831e) (w 0x35be5f3894f038a 0x35a64d788351ad1 0x35c626e86290871 0x35ac6b48d6d1add))) (q (q (w 0xf744b24d698bd6 0x56c0cd496587ca 0x35ce36886249adf 0xaaa611c4951845) (w 0x5426bac2d90516 0x4141df4d778212 0x35ee08080e29af3 0xf242b58567162d)) (q (w 0x35f639487491672 0x23326bfc7871391 0x229a6c0c90717e6 0x331c2a44d838d42) (w 0xafc34f8a0c998f 0x17a2506c36912b6 0x2b3a6c2c4dd0f32 0x36263be8d878dba)))) (q (q (q (w 0x18826c5c3850ee1 0x3d44ba4d8d8802 0x2f942e285c7097a 0x29563408a54897b) (w 0x18ac5f2c1a70c3d 0x137428c85de9b1f 0x364e07e80e49b23 0xc25fac4ef17e9)) (q (w 0x1b926cac48b021e 0x365e13383950076 0x1ca26ccc01d0871 0xcec51f4d9b8bfe) (w 0x36763a4874d0cfa 0xc2645c2451915 0x198a6cfc34d069e 0x2c0414da18416))) (q (q (w 0x3696334864a9b47 0xee26d3c2870e31 0x59407e81810396 0xae416483270652) (w 0x36a6015837505da 0xdd46d480ff12b9 0xdc3fa81989b53 0x10341e9865c9b57)) (q (w 0x10f465e843e9b5b 0x36c6333871a9b5f 0x30405f80550139 0x5ae147816a9b67) (w 0x15326dacb070365 0x15743a44db781c2 0xcfc59e82b29b73 0x36ee3408748967b)))))) (q (q (q (q (q (w 0xcb26dec66d0c0d 0x7541654dbf81c2 0x1ac4fe4dc185a2 0x151a4fec2e5146a) (w 0x128c3774a3588be 0x19dc6dc4495892a 0x37161798ae49b87 0x371e355836f0ec1)) (q (w 0x13fa552c3631549 0x37262b783df87be 0x38a6e5c5710e99 0x15844b94dcd8012) (w 0x19ec51f4dcf8ac6 0x374e0c381669ba3 0x11c42e54dd5835e 0x2ca427f4dd788ee))) (q (q (w 0x37662f586049653 0x1bba6edc1690c0d 0x2baa6eec4bf0d52 0x377e35b8761049e) (w 0x181a6f0c381144d 0x101a6f1c5f102aa 0x201c1374de587a6 0x379e1bd876e900f)) (q (w 0x2a226f4c6c10f0e 0x1fc59a4deb8cee 0x212182c3050a3a 0x6841644ded8012) (w 0x37c6198874a9bdf 0xae26f9c20b0cbd 0x37d60b4850700ba 0x6024edc9db086d)))) (q (q (q (w 0x16744f9416382c6 0x1ac16b82ac9bef 0x37ee00580e29bf3 0x16a6fec369174d) (w 0x1646ac4dff80ee 0x285650a803e9ab3 0x57a5e3c25d178d 0xf1c658415f843a)) (q (w 0x32c61798ce2843b 0x297a671c6cb1b1d 0x12dc5c44a5f8be6 0x363e2f68da49713) (w 0x23a643c28d190d 0x6ec27d408f8eb6 0x1634016858e89f7 0x1b7c01e86e08b1b))) (q (q (w 0x1b7e3388cc48b1f 0x23a370c64516e9 0x6ec4b6408f853a 0x13ee14e84fa96eb) (w 0x1d22506c2931419 0x99401f4cc5964a 0x380600d81ec9b4b 0x2692701c01b03dd)) (q (w 0x12041f94e058266 0x381e206843b087a 0x1b8a704c14f0bcd 0xc2c1de4e0b84ce) (w 0x383e1c2803e9c1b 0x1dc43b682670dae 0x384e36c876e9c23 0x2b3a70ac6d70ed9))))) (q (q (q (q (w 0xe447094acf8db2 0x99c3668e0e9c27 0x1a5e10486969c2f 0x164a70cc1a50591) (w 0x153c2a38103090e 0x11e42714e1b945e 0x120c2c94e1d894a 0x153c2a381031c3f)) (q (w 0x8141934e219c3a 0x1084213848c9c47 0x23d42ae89128843 0x360c4524427964a) (w 0x38143b64b259152 0x1640714d838ee2 0x389e33b88d49c4b 0x164a714c6771151))) (q (q (w 0x40c0714e2b8056 0x21fa716c54f0a8e 0x5d44404b6596ca 0x22046f588d09c5f) (w 0x1cbc4504e3191aa 0x38d623e84629c67 0x38de44d82931131 0x330421e83cf1441)) (q (w 0x177c1858309003a 0x18cc26e851f18aa 0x38e622f84069983 0x59a5b9c5ed16e5) (w 0x12745184e3b835a 0x1d8c3af853704a6 0x38f61c1803e893b 0x38fe0b08ce9030d)))) (q (q (q (w 0x187c30e84b313b9 0x11044cb4e41826e 0x39160d8861e9c87 0x1dc2723c1a303d5) (w 0x264e3bf89931c2e 0x1c7270bc1a5144d 0x39262e9814d1682 0x392e09a81370595)) (q (w 0x393639e87390bbd 0x3a727c147007d 0x12946324e518122 0x1c7c25d85c498cb) (w 0x3956099805a9ca7 0xa1426d8ae11889 0x2b8272bc7190e2e 0x1ca272cc75317de))) (q (q (w 0xa141e14e5b8526 0x397e1c28e3c9cbb 0x8fa730c2790e39 0x18dc3904e6383e2) (w 0x399e366876c9ccb 0x14ec29b811f1a1d 0x6440ca81789a1f 0x39ae3cc8da69cd3)) (q (w 0x3802736c12f0a91 0x1ab44534e018c6e 0x39c6101865e9cdf 0x15ca739c0d90659) (w 0x210c4a7859f0b46 0x3ec11287a712e6 0x28e4359860714aa 0x210e2f68a470cda))))))))) (q (q (q (q (q (q (q (q (w 0x1782736c1371cd9 0x389273ac5df074e 0x1b743bb4e25825a 0x39e6317861e9cef) (w 0x15ec73dc0d30a91 0x83a73ec4570062 0x152273fc00d08b6 0xf4c2304e818af6)) (q (w 0x1e546af4e83895a 0x97c1064d5f8612 0x1974130820c9d0b 0x15f42a6420d8cc6) (w 0x2d3609b8b4c9d0f 0xe3419382610eed 0x3a2e0818e249d13 0xb343108e050c3d))) (q (q (w 0x3a364b1865e9c0b 0x10e421a85250039 0x159c51c4e8f8c5a 0x8f411d82b89d23) (w 0x1dbc6d282d09d27 0x16c42d9803e9d2b 0x3a6611c81849d2f 0xc26dec5ed1b79)) (q (w 0x188a74dc5810afa 0x18a43648e9d8806 0x26bc11482aa9d3f 0x3640184ea182ee) (w 0xc9c19482031d47 0x13ac27689529d4b 0x3aa61148d049d4f 0xc9a755c6c5007d)))) (q (q (q (w 0x274c5184ead83fe 0x4c401f4a318ec2 0xd541a980309d5f 0xd241a380309d63) (w 0x3ad638885e29d67 0x38f275bc6dd0edd 0x1db43b781370b5a 0x81e103803e9d73)) (q (w 0x242275dc6670e95 0x241a75ec90718fe 0x373c6ce4ebf8822 0x274c2d187bf129e) (w 0x373e6468c630ec6 0x318c64d87bf1b39 0x1aa42ec4c9b86da 0x32346e78c9b0bb3))) (q (q (w 0x221c27d88a09937 0x22dc1648a2705da 0x1cdc3b0895b06c6 0x2f4c3104d9d9222) (w 0x19a44844bd38c3e 0xe4c04a81389b9f 0x8bc1084ec1828a 0x3b160d48de09d87)) (q (w 0x2f1a59fc353167d 0x115c0184ec7907e 0x15242a380d91d93 0x2f5e2748bd69d97) (w 0x8fa4d6c3591359 0x14ea389c7130e0e 0x6a41664ecd8aba 0x3b46366803e9d9f))))) (q (q (q (q (w 0x2792769c3850edd 0x1acc68b4ed585ea 0xef41408b1c9a2f 0x39f258ec3090776) (w 0x60415c4e7d8b56 0x1b6c36e803e9daf 0x3b6e25384069db3 0x2852119c2330511)) (q (w 0x71a76ec61f0362 0x38620e3c2e70026 0x34cc20d4e1985de 0xd640a84d33882e) (w 0x12e424083d49dbf 0x1b346d2444d889a 0xbbe1778ae49dc3 0x1dca771c45f0419))) (q (q (w 0x1eda772c6c70f0e 0x1b4c01f47ed8fda 0xdf401f4ee78daa 0x4dc4ca4ee986fe) (w 0x96438e4eeb896e 0x3bbe7028dc49ddb 0x3b3a778c3750651 0x2541674ecf85e6)) (q (w 0x3a7636d8e9c9de7 0xfa77ac27b03c9 0x3bde1c883938726 0x357277cc16f0f39) (w 0x1e1c3b74d5d8d9e 0x3bf651784389df7 0x525e5c0c51795 0x5fc15c4eff8f5a)))) (q (q (q (w 0x3c0e14d87289e03 0x391a50bc4dd142d 0x11e41ea4e4782fa 0x240a782c3e90872) (w 0x2b1c2a64f0789d2 0xbd40a84f09998e 0xdd406f83bb077e 0xd742c285791036)) (q (w 0x18ac0f64f0b92f6 0xdf41e04f0d850e 0x181a788c27b1e1f 0x121c2f44f138cee) (w 0x1e6460d4f158902 0xd941b3894e9837 0x3c5e3cc8e0886cb 0x3c66016802f06c1))) (q (q (w 0x3c6e09680590139 0x2d0478ecd9f1ce5 0x2e2a78fc65f0d12 0x3c8e0188f2188ae) (w 0x3c962ba87991b21 0xc2793c46f18b1 0x1cc41f94f2986aa 0x3cb652289089e57)) (q (w 0x291449d4f2f9216 0x1822799c9411e63 0x36847974f358bda 0x3ce65b7860a9e6f) (w 0x3cee4a08aa31275 0x3cde1eb8a2f1e6d 0x16541b1876316ed 0xf5c6d085471e66)))))) (q (q (q (q (q (w 0x3cde79b873106f6 0x24dc4488cd71151 0x22b464888949e7b 0xf5c7974f3f9276) (w 0x3cde79b845d1e83 0x24420dbc375036d 0x37ac4574f438ec6 0x22b26f5c897126a)) (q (w 0x29de499889514ee 0x59c7a2c1690c11 0x153419281b71e8f 0x18dc6d08ac9007a) (w 0xf5c51783f10c52 0x18220dbcf37001a 0x2ddc4a44f499592 0x3d260b48f489e97))) (q (q (w 0xc41eb8285047e 0x3d3e3368cd49e9b 0x11741f786291e99 0xc940068547089e) (w 0x3cdc663832101b2 0x16541b187629e6f 0xf5c1bd8f4d9e96 0x1cc479b84af1b42)) (q (w 0x5d444741b7836e 0x2b2430486e1114e 0x3d463b18f4a9e6f 0xfcc01680e30a99) (w 0xec5178009001a 0x159c27f4f53836e 0x241462988a09eab 0x3d662f986109eaf)))) (q (q (q (w 0x30627adc00d07dd 0x24dc4a088910cda 0x339460c88809ebb 0x18c47ae8f3116de) (w 0xa345014f318c52 0x3ccc5b786049407 0x3cc456487871ebb 0x3d6c39a88a10eda)) (q (w 0x151c22784b10e62 0x6dc1eb85b112c2 0x38c6634f319ea6 0x3400483ef005a) (w 0x23627adc03b036e 0x3fc0714f5f8fb2 0x3d8e20888d49ec3 0x234a6eac6311ba9))) (q (q (w 0x23c46c88811e9e 0x2cd404c82cc9ecb 0x3d2c7b281a105e6 0x2b2400485e11ecf) (w 0x3da42d38f669ed3 0x1cd44508dd51592 0xac07e87310422 0x2466380e31ec2)) (q (w 0x84601d803d072a 0x117432e8eeb0a8d 0x3d6c217842d0422 0xf5c0db8f531e62) (w 0x4dc097854a836f 0x37563cc871c8423 0x3cc6133825f0cbd 0x1d8448586a5120d))))) (q (q (q (q (w 0x3d6e1bb803e9ea7 0x15327b3cf351279 0x19a44a04f698642 0x3d427b5cb6f1276) (w 0xe3c01f4f6d8b2a 0x59a7b8c38d1edf 0x2b247a34f73840a 0xb41f7841f171e)) (q (w 0x241eb8f0901c6 0x98c1338039001a 0x3d9a7a3cf3104be 0x5340184f678ec6) (w 0x24f452289429eeb 0x39b47a3803e9eef 0x39b47ad4f47836e 0xfc20dbcf47036e))) (q (q (w 0x1d8a7a3c41f079e 0x12041fa4f798b2a 0x2c42c4f7b885a 0x24fa42cc3f107ea) (w 0x2dfc56c4f7d8822 0x24044778949126a 0x2dbe5b7874a96ff 0x25f649d897d1281)) (q (w 0x3afe4878ebf1215 0x3d427b0c0571ec1 0x16541b183d70706 0x3dda7bfca2f0a8e) (w 0xe642f44f818ec6 0xe0c2dd87910eb2 0x151c42c842f1efe 0x28bc01e80390a9a)))) (q (q (q (w 0x17b45574f7f9ef6 0x24f447789491286 0x257c01f4aaf9202 0x151a7c2ca2f1f07) (w 0xd8c1eb8f851eda 0x3e0a7c2ca2f0422 0x1d627c1ca2f0422 0x3e1e3c78a67072e)) (q (w 0x3e1c7c0c3631f01 0xfc2a38595096e 0xf5c7bf8f851f06 0x3dfe51782111ef6) (w 0x16547a14f8386ee 0x3e0e7c18f849e87 0x15347c2c0e1001d 0x346e3178d1a9f0f))) (q (q (w 0x8fa7b4cf690eb1 0x1e3c7b44f898306 0x3cbc7bf8a2f1f06 0x3ce44be4f6987ae) (w 0x5a40c186311592 0x1e1c1d2839b047e 0x35c01887350eda 0xf41f7800f042a)) (q (w 0x2b1c23d84b107a2 0x3c240db83d70a8e 0x120426f4f399ed2 0x16c471e4f7f885a) (w 0x3c240978f391f07 0x24ec35689329e73 0x3e363368cd69f17 0x234c46c88811136))))))) (q (q (q (q (q (q (w 0x16404c4f8f8fb2 0x3e4e1e784069f23 0x3e5601e8ac70a8d 0x151a7cbc41f1f25) (w 0x3e6e3148f9997b6 0x151c7b2863717b5 0x3e627b2c7351142 0x2b247b24f9d885e)) (q (w 0x3db41eb8f4b1f36 0x3ce47b4836307ae 0x3e6e39a8f8e9ecb 0x3e627b3c1691ecd) (w 0x3da47b287991b22 0x3e642d3803e9f33 0x3d967b28e6d06fa 0xd8c7ccc3d71ea1))) (q (q (w 0xe547ca8f9f8b2a 0x3d967368f391eca 0x1f62737ce6f1149 0x151c5ed86310e6a) (w 0x3d4c7a54f95919a 0x3e561b183d71f2a 0x151c56384a51ce9 0x226a73acf951f3a)) (q (w 0x3e763ec8f959c5e 0x3ce47b28f9f1ce9 0x39d67b487311ed2 0x3e6279cc3d1001d) (w 0x3ce42a3837b0b2a 0x39d478480e10e62 0x39d60db83631ed2 0x3d96469866b11a9)))) (q (q (q (w 0x23347b4c96d1141 0x22ac146831a9f33 0x36044434f9f91ae 0x2dd44564d81916e) (w 0x22ba5bac8d9112a 0x12bc6db4c4b9896 0x3ce42a34fa1807e 0x99c32e4f399306)) (q (w 0x25147be89309f47 0x3cc473a4f7d928e 0x3e9e5f780309f4b 0xfa7d4c3eb001d) (w 0xfa7d5c54708ba 0x39b47d58fad9712 0x3ebe7d281b71cea 0x3ec6133894b001d))) (q (q (w 0x19747d9c4b7007d 0x8446db85471f62 0x3ebc73a81b7145e 0x3ed64c1800e9f63) (w 0x3ebc73a81b7146a 0x37ae6f589429f6f 0x3ea45ed8eeb0cb9 0x3e947d08e75036e)) (q (w 0x3ec47368faf1f6e 0x40c09780e2836f 0x25f63a4897c9ceb 0x39d42a781371f05) (w 0x2b243024f838016 0x39d42a74fa59ed6 0x3ea65178a210016 0x3dac3a44faf836e))))) (q (q (q (q (w 0x3e0c7b68fae9f63 0x2884517836307ae 0x3d1411f4f6d836e 0x9643128ac90eae) (w 0x16c401f89dd04be 0x1d5e09b897b0ed6 0xd8c4dd8f67047d 0x25ec2ca825904be)) (q (w 0x3d9e1428a669e8b 0x3d1401f84b71f02 0x1d5c09b859512f6 0x2c73a8f6d0a9e) (w 0x28bc7a38f7b1442 0x1d5e0db848707ae 0xec0978ac70a9d 0x25f67b5897c9ceb))) (q (q (w 0x3bb27a2c03d0729 0x14443ab4eed84ce 0x16c0074757836e 0x3e0636b803e9edb) (w 0xfa7c1c7d91199 0x3e0a5afc20116be 0x14447d44faf8c62 0x347d64fa9836e)) (q (w 0x16c401f4fad9442 0x4dc2888fac9f6f 0x6dc7d4853f1f46 0x1e2470447578eae) (w 0x3e8e0b3800e9c13 0xe7e1cf83a10bcd 0x33ca7a2c03b1e89 0x2a5c4534fa9851a)))) (q (q (q (w 0x227a7d6ca8f1152 0x1d227dcc8cb12da 0xc27b2cfad1eca 0x4dc01f4fbb8af6) (w 0x198c22e86e69f7b 0x3efe79882030cbe 0x2d427e0ca21036d 0x3f025a8c5b10dae)) (q (w 0x39d27e0c1b70a22 0x18dc1f74e75826e 0x250c54a89489f87 0x37fe6ff800e952b) (w 0xfc2d886cd0971 0x252a7e2c38d071e 0x4dc7a68f31168a 0xf3c7bd8fc507ae))) (q (q (w 0x2d163ab8fc107a2 0x1c0c7a6c4b9007d 0x1c4e389823f1dda 0xc84018896b1e92) (w 0x153c2bd80df064a 0x3dec1eb8b451c36 0x1d5c7e083d1079e 0x6dc24383f50c52)) (q (w 0x153c19287128643 0xfc39984b70306 0x3473a83771ece 0x3dec7e083cf07a2) (w 0xd4c24383f50c6e 0xc843ab81b712f6 0x1c4e1018662879f 0x6dc190897b079e)))))) (q (q (q (q (q (w 0xc867e083d10eae 0x6de1908511036d 0x3d02190c38d1f6d 0x4dc7d941b7836e) (w 0x3cc44a583250a9e 0x3f040db83d10cc6 0x96411f41b78eae 0x14441f943cf84be)) (q (w 0x27fc0074757890e 0xe241c3803e93ff 0x2d162d384b88713 0x39d649786ad126d) (w 0x39d435286a31259 0x22b40ba8f349ceb 0x15d45104f49912a 0x3f0613f871c9f67))) (q (q (w 0x22b27e2c57f1441 0x1b3c77d4fc782ea 0x3f260db8d391d2e 0xfbc7e5c4870a8d) (w 0x37401f4fcd97b6 0x234c7ca8f349f9f 0x22fc5cb8b709fa3 0x3f4e5b988d2972f)) (q (w 0x274c19d8b3312e9 0x2b8c4ad812118e6 0x3f4c7eac29306d2 0x1ab44ad4fd7972e) (w 0x2364499893b118a 0x10bc21685de9fb3 0x3f5e5cc8fd69fb7 0x243c7eb8b731271)))) (q (q (q (w 0x3e6c70d4fd79e96 0x1e647d98fda9fbb 0x3f247e686371fba 0x2e5c1b48fd29fbb) (w 0x23641b488c49fa7 0x3f8637089089fbf 0x1d8a7f1c75f1f16 0x3f667a58fd91fa6)) (q (w 0x3d2c7cd862b1fc5 0x3f962ca83d707e2 0xb3c7f3c2ed1f1d 0x242dd803d036a) (w 0xb45bc8e250262 0x28841f98a2f0a9a 0x16547ec4fe99f36 0x18a431b8fe907ae))) (q (q (w 0x3f747e481b71fca 0x3fa60d882d09fcb 0x3fae2a68e25007e 0x15347128cb1007d) (w 0x2b1c2d58feb0c82 0x3f4c7ef4feb8b4e 0x9fc6ea4f519ea2 0x3d447a54fd38d96)) (q (w 0xb47f585951fdb 0x3ecc0db83d707de 0x3fae7e48fdd1fca 0x1d7a7f7c27f007d) (w 0x9fc38e8ff18d3e 0x3d2c2ca803f0f32 0x10b41eb85ab0b4e 0x3f247ee8fe51fd6))))) (q (q (q (q (w 0x151c3988a2e9fbb 0x3f7439883f09fcb 0x3fce0988f609fd7 0x5b43d084a106c9) (w 0x13ac5268aeb057e 0x64416e87290c12 0x225c46389010526 0x5b646d8947126a)) (q (w 0xf5c39987d91fa1 0x3f747f58fc90c6e 0x2b8c0ba887e928f 0x22d2526cfd11582) (w 0x2eac5264fd186d2 0xb2c0b688a1121a 0x1d6439983310752 0x1044a3878d0bd2))) (q (q (w 0x15345bc8e250186 0x1cc41f98a2f005a 0x10b431486371592 0x3f147f28feb085e) (w 0x3f240db83d71fba 0xea67f78a9e82db 0x3a4a3cacb1c6d 0x6dc77d4a4d985e)) (q (w 0x34e2565c16d0d82 0x356c3204e37836e 0x3fcc2a64d5b97b6 0x6445754efb8a8e) (w 0x37452680309f93 0x81c32f4a4d81a6 0x36145f78f749fbb 0xcdc18e4f758f32)))) (q (q (q (w 0x3e544da88d09fcb 0x3fac7ba87d89fd7 0x143439a842d0c52 0x115c5178bdb1f86) (w 0x2b2c0b683d70cba 0x3faa7bac16d168e 0x51c6c24feb8fb2 0x3fd439a8fea9feb)) (q (w 0x2f6c7e1842f0c52 0x3dd40758457145e 0x1d5c565816d07ae 0x2b2e2588ac682db) (w 0x248a7bacce51145 0x2dc439188f91eaa 0x151c2d48f330c0a 0x3d567b583d7145e))) (q (q (w 0x3f0e3bb8acb0a8d 0x18927fbc16d1e81 0x3e427fcc6dd034e 0x69416482d105f2) (w 0x234c67288a69f23 0x3ac103820c9ff7 0xfcc517802f0cc6 0x182a7fecb531442)) (q (w 0x2dd43ec8f951c4e 0x35cc5b3865e96eb 0x2d4c66585b30ece 0x2dd639a8b7496cf) (w 0x3ff45ba8b671601 0xf5c321863d083e 0x2d9e7fb816d036e 0x197474386d51d5d)))))))) (q (q (q (q (q (q (q (w 0x3ff45ed83ef1f9a 0x24ba5bac63116a6 0x23f44524eaf8cee 0x2bac7fec8d1125e) (w 0x59c0c48aeb1266 0x3c800c17b1fff 0xfc06980dd0062 0x1ddc34f86d90cb6)) (q (w 0x6dc2a385490e6a 0x10b45a88e1b07da 0x2dd40b6863b083e 0x3aba801cff716ce) (w 0x3abe304860b0bd6 0x197a802c0dd001d 0x402636c900783fa 0x402e46a8a8f1151))) (q (q (w 0x1444801500d93f6 0x96c1df50039c36 0x3f401f800f1fba 0x1e6c069810101ae) (w 0x1d2c6ce8e26a01f 0x8fc34f82650662 0xfc13a81fd0cbe 0xe43738a4ca023)) (q (w 0x40440b48eaea027 0x243c0b68ff707ae 0x40560bd8166a023 0xc280bd00d121d) (w 0x1174809900f2022 0x3df43ab85470a92 0x6dc70d83ed2006 0x3fdc5b38b750c76)))) (q (q (q (w 0x3f740074f7d82da 0x403e36c803ea007 0x2e0a808ca2f0cba 0x16c0f28a27060e) (w 0x6142a28bc704aa 0x3f7432e865f001e 0x3a5c80485b30db2 0x16cc80885150e6a)) (q (w 0x107c21881b716a2 0x2d9c5ba863b085a 0x10c67be816d1fee 0x1d7c3c5c78b1529) (w 0x40460a48b34952b 0x404e4688a9b1179 0x1a944608a9b11a9 0x406654a878b2026))) (q (q (w 0x2db42dd845d0cb9 0x2d9c5ba8f7d0862 0x40625b6c16d1fee 0x30bc32f8bc705a2) (w 0x354280dc59507ae 0x8ac1df501d8072 0x40743cd865f045e 0x4d409586e72036)) (q (w 0x10c45b6803b0072 0x6dc5b38b751efa 0xc2218cff702da 0x49407e803f2012) (w 0x10bc21684570bc2 0x25847e685470a92 0x3f7a5b3cfb30b52 0x2db63c587611d5e))))) (q (q (q (q (w 0x2dd616c82e510c5 0x1a7c36a816916d9 0xb2c0fe865f047e 0xedc0188e25007e) (w 0x178407e83b50762 0x10bc216845d08ae 0x3f347ed85470a92 0x2d9c7d981b707ae)) (q (w 0xed60b68ff70862 0x1b5432f825d0c49 0xed42d38f97007e 0x198a5b6cff70862) (w 0x4062757c65d04c2 0x2a527bec25d144e 0xf5c7be865f0d3e 0x169c5b6863d007e))) (q (q (w 0x2d9c0db83b50b2a 0x5b60b68ff70862 0x1524217842d1971 0x3ecc0b685ab1f9a) (w 0x159c490416d8862 0x10c673a875e876b 0x241064a959eee 0xb4017854d01c6)) (q (w 0x2d9e7e283f3145e 0x2d9a5b6c055001d 0x2d9e7fb816d0e62 0x3ac56384571e55) (w 0x5b47e28b670076 0xfc5c7800e82db 0x140c07c84fe96cf 0x1fb63f681789973)))) (q (q (q (w 0xeec1df830715f5 0x282650489049e57 0x35e27bec06b0a05 0x1d9c1df410b8216) (w 0x1f0608087c08ecf 0x38da6bcc6c10ee5 0x28245474e378b66 0x34c0184fb3919a)) (q (w 0xc6c12581f89f8b 0x88c3774fdb863a 0x16c45634ff78dea 0x3e8a80cc5490a9a) (w 0x151a7d1c65f1b4a 0x316280dc45d0b4e 0x8d41b0501d8386 0x34ee22e8d3aa03f))) (q (q (w 0x3e8a810c20702cd 0x9dc11f4fa3840e 0x34f2811c1fd04ef 0x7841df4d3d88ba) (w 0x2a6c44c41e19a9a 0x1bfc38085e4a04b 0x16ac2a48a4d024a 0x40a653588d4a04f)) (q (w 0x40ae09a812d0a95 0x236446785671195 0x40be02c800ea05b 0x40c6469896d114d) (w 0x40ce46a896d1151 0x2df65be902911a5 0x241a814c66b0de1 0x40d63af89090d5a)))))) (q (q (q (q (q (w 0x2ae16480ab05a1 0xfa81bc7150781 0x1e0459d5039812a 0xed61da89328f03) (w 0x2cee4a085671249 0x23da81dca09121d 0xc2c0a8503d876a 0x16cc67a83bb077e)) (q (w 0x1cbc3b8876f1e32 0xbc31986390f06 0x1e041f983f1005a 0xfa81fc1b702da) (w 0x1dbc2d985b10d9e 0x38c444d50419a72 0x5b4396903e9c63 0x410e395816ca07f))) (q (q (w 0x18b4822c72d07e1 0x40fe821903ea08f 0x2a467578d3d1521 0x22a44528bff1131) (w 0x2ffc462504392da 0x412646c89331282 0x1532825c72f02d9 0x413617b82cb1c4a)) (q (w 0x244482490431c61 0x288481f81b7209a 0x18cc1f9802d145e 0x5b41f8862d0c72) (w 0x6c41644e31a096 0x5b43968e30a07f 0x410e75f8f4a9c63 0x38c2824c03d0b71)))) (q (q (q (w 0x1b9a0b6c16d0e56 0xfa718c65d1d5e 0x1e242ef4f739ee6 0x41366ef8974a097) (w 0x3e92674c19f19d1 0x36dc1eb800f1b42 0x413e0b68733145e 0x38dc01f820519ed)) (q (w 0x36dc827800f12be 0x38de0db816d145e 0x6ae01f81ab1ee5 0x3d2c2a385952069) (w 0xf5c6db800f1b42 0x5b45178e370e66 0x413e66f803e9c6f 0x3684828cc311eb9))) (q (q (w 0xf5c71b8629001e 0x5b45178db70e66 0x159c47c4e3787e2 0x38de5108e36a0a7) (w 0x2dce4878b731211 0xcba71bc7351c6d 0xd1c75650558416 0x23ea82cc03120af)) (q (w 0x1e645ad4b3b9676 0x416e3c4877096b7 0x22544568cd71275 0x3f1e7e3889499af) (w 0x1b8a82ec1cf04d1 0x1dc43b785b11722 0x41860ff8166a0bf 0x2c1a60ecc1d1ee5))))) (q (q (q (q (w 0x12dc82886250696 0x151c0c3800f183a 0xbc3188db701d6 0xfcc1f88a2f1e8e) (w 0x5b471b81b707ae 0x190c1f690589e8f 0x18927b9cf0901b2 0x2dba831c4b3096e)) (q (w 0x81419390658662 0x1cc47999063007e 0x3dcc3188fcd0346 0x3c2406f80e1001e) (w 0x5b40db83d71e8e 0x3d265238f489e8f 0x223c45f81751ae9 0x3d247b9c939114e))) (q (q (w 0x418c5328b070662 0x307436484b307ae 0x3c1f7802f030e 0x38dc3158db7036e) (w 0x18a47e68bdb01d6 0xfc4398816d1e8e 0x16a1f7cf470c52 0x3e8451781350a2a)) (q (w 0x3ed400780e11b6e 0x3d1e1f7816d19be 0x356e314862b1ab5 0x3d2601f80df065d) (w 0x2d4c66f8f470416 0xfbe0b681b707de 0x151c2a4847b1d45 0x3d1e60a8f869d47)))) (q (q (q (w 0xd2c3ac50679e72 0x419e833816ca0d3 0x33ec56483d71eb9 0x3f0c2d8803f040a) (w 0x37c83383ef036e 0x3f0a67dc16d2032 0x1e1c7e04fc3836e 0x3f0c74b8fc18d9e)) (q (w 0x33ec1f78641085a 0x67c13e8268885b 0x257c01f86cf040a 0x33ec216863717b6) (w 0x5b40db901901be 0x415c751442da0ce 0x2a562ca8a9492bf 0x419c0db83d712be))) (q (q (w 0x10b61f7842d02da 0x257e49e86e11291 0x243a67dc66d1211 0xfbe1f783d71fc2) (w 0x3f0e44686ad111d 0xd2c7f0c78f0eb1 0xfbc0b6842d2033 0x10b61a3832687df)) (q (w 0x419e76590578406 0x41ae1f7816d036e 0x41b62a683230cc5 0xc2837c5450651) (w 0x151419782030692 0x11ee836847b20da 0x41b66d0854520a9 0x6dc0b6906f20d5))))))) (q (q (q (q (q (q (w 0xfbc835906d1f0e 0x41ac23d81b702da 0xfbe1f7816d036e 0x5b457e906f1f0d) (w 0x6dc57e8fb5036e 0x1cb4517447b82da 0x41b47c383ef1f6b 0x3a7c3c1b702da)) (q (w 0x37c11c845d1f46 0x260c2a385491d96 0x11ee0b6847b1f0e 0x410a7c3c6332089) (w 0xfc25984b70c4a 0x3d1c5838327040a 0x305407583d71f0e 0x3c711803e9f47))) (q (q (w 0x36dc0758fa30b62 0x3ab47514fa3982a 0x6dc3958fa31e72 0x3a8e23d83ef02da) (w 0x257a756cf8707dd 0x16541eb8ead0862 0x257e1f7847b208e 0x61a756c77f15ad)) (q (w 0x1cb411c83f10c72 0x3ab4823873920be 0x3d1c4af85b1007e 0x3ac1f78e37036e) (w 0x5b4751847b182a 0x151a1f8c3ef0e56 0xfbe1f783f11f6a 0x3ac69e8eaf007d)))) (q (q (q (w 0x11ee759823e87e3 0x12a625484b70e39 0x8fa4afc1751125 0x9a260ac1fb20ba) (w 0xf5c5b94e37834a 0x2dce1f783d107e2 0x9de1a381fb04ed 0x190a751cf7f1f81)) (q (w 0x3f845b94f399ff2 0xf5c7978b730696 0x2dce1f783d107e2 0x3d1e44f81751109) (w 0x19a47c3c6a314b9 0xee40ea82689f47 0x29ac8184fb584f6 0xbcc7f64fe1a066))) (q (q (w 0x3fb632082870772 0x1e642d38fef077d 0x3d2c7f38f50a087 0x3f9e6a68fed0c56) (w 0x18dc7f582ed1fb1 0x410c6a68fe70c52 0x3ac6bd83d70b2a 0x15340058b7901fa)) (q (w 0xfbc5b983d107e2 0x3d447bb4fd9836e 0xfc13d83b905e6 0x7827a8c5950b4e) (w 0xae20f0cf510f36 0x3ddc7f08b7d05da 0x341eb81e10302 0x3f40158d7b0b2a))))) (q (q (q (q (w 0x6dc7ec800b16f2 0x2dcc1f88efb01d6 0x7861f783d10a9a 0xf440758fc1007d) (w 0x16a42d88f7f07de 0x9ec3b34f5183c2 0xfac32147679f6a 0x3f46bd87671eaa)) (q (w 0x15345bc802b0426 0x16c401f800d0016 0x7847a883d101d6 0xfbc1e881b707e2) (w 0x16547f141e196e6 0x22d23b3c3d71e96 0xf5c54a4f5185ba 0x21643c787911f5e))) (q (q (w 0x1ccc3be80eb0a9a 0xfc46bd87590e62 0x2dcc0f0854d01d6 0x7861f783d10016) (w 0x24ea42cceb50bc1 0x7842a34a958bda 0x17a20f0c3ef07a2 0x1e4c3968f7b0e7a)) (q (w 0x2dce3af89108e7b 0x9fc38e8eb58d3e 0x165439e85d30f26 0xfc0f081b70f02) (w 0xfa39ec5ab0b4e 0x7827aac5b11d5a 0x3a444904faf8e5a 0x1d7c47889090d5a)))) (q (q (q (w 0x1cbc5bf859514ee 0x3ac7aa863507ae 0xfbc1e883f11f5e 0x1cf40f086270c66) (w 0x1f8a39ec1e10e56 0x1cb41fa87e3805a 0xf440f0873d0c66 0xefa39ec3ef0016)) (q (w 0x2dc44844b7f84fe 0xeea7aacf6b07ae 0x223a7d7c32704aa 0x229a7e0cb711832) (w 0x3d527e0cfc116e2 0xfbc1e883f10e7a 0x3d5682989228e7b 0x24ec4768f871251))) (q (q (w 0x22ec2b388b49f0f 0x3f862d5803e9fb3 0x3e1c4a04fe38b4e 0x1cf42a34f879ed6) (w 0xfbc1e881e10e56 0x150465d8e9a83c3 0x5b424383f307df 0x2dca39ec1e1036e)) (q (w 0x1a7c01f85b30b2a 0x14fc4a58d3b1d5e 0x78229fc73d03c2 0x3a5a1f7c1b707de) (w 0xcaa39ec5b11d46 0x2dce0fd894b9d66 0x34ee7b587491e65 0x3e6a751cff91d2d)))))) (q (q (q (q (q (w 0x15d439e87670c56 0x14fc0f0857f07de 0x15441eb857f1a76 0x3d2a1f7c53f03c2) (w 0x1a7c2d485950ebe 0x14fc1eb82790e3a 0xc42e685cf1fc6 0x3cbc0f084870af6)) (q (w 0x40d213cc53f07ae 0x1cf448883f50c52 0xfbc13c853f0b2a 0x242213cc1e1090e) (w 0x243c2e7c90b152e 0x7842a882790e7b 0x1ccc7c142798a7e 0xfd431b8cbb0ecf))) (q (q (w 0xfc3678e609e97 0x16c42d987791efe 0x78413c857912f6 0x121c0db8f4a9cc3) (w 0x15e44bd83ef0a82 0x9e673081e104f2 0x9e613c853f1e81 0xfbe1df87410771)) (q (w 0xfd229fc48707e9 0xa1423d47418c5a 0x398667d874888f7 0x7827a0c1fb1e99) (w 0x176c1df4f4b8a22 0x22dc0c88f589e9b 0x3dfe44389071212 0x241a7cdcf37121d)))) (q (q (q (w 0x243c5cb88871f92 0xeec34f8f9b05da 0x3acc14287991baa 0x3dec0db83d70c6e) (w 0x15ec018871307ea 0x3d2c51782791c36 0x1c4c7d281e1090e 0x15ec0188a2f07ae)) (q (w 0x121c7a582791c36 0x1e647ae4b9783c2 0x2dac7184f9b9592 0xec09285e71f36) (w 0x3dec1eb8b9701c6 0x153c00583f5085e 0x9e470d857b145e 0x7842438f4b07e6))) (q (q (w 0x4943c485e69f37 0x15ec7cd8b9701c6 0x28bc13c8e1b0a9e 0x2c1fa842f1ef6) (w 0x3d2c0f0848707e6 0x1bfc7a08326972f 0x1a7c7858f7e9e83 0x3d04193822b0e3a)) (q (w 0x3dec3f081b70c6e 0x25ec389835307ea 0x9e45cb854f01be 0x3d2c51781e1090e) (w 0xfc13a8c149e17 0x3c2c31e858f0972 0x6dc1a9871301be 0x153c4bd8f7b0fc2))))) (q (q (q (q (w 0x7842438279172e 0x1d9a785cf4b145e 0x3c2c2bc83f50c6e 0x3d2c0f08487172e) (w 0x3d047188f2e9e83 0xf5c78580e30076 0x2e5c2a785850016 0x78424383f304f2)) (q (w 0x6dc55a8f4b145e 0x2e5c3958279172e 0xc43898fb0972f 0x18a470d890f0af6) (w 0x9e42a88a2f07ea 0x3d2c0f08487172e 0x3d063148f2e9e17 0x243a7a5c3d707ea))) (q (q (w 0x35341768fd71b76 0x847c780b9135a 0x15d41f58d3b0c56 0xf5c7a585090a26) (w 0x38c09280c30aa2 0x153c0818e250016 0x242a05cc48707a2 0x356c48783d193f6)) (q (w 0x6dc785816d0172 0x2e5c13c81e10aa2 0xfd43898f408173 0x2e5c24383d7145e) (w 0x78405c857f12f6 0xfd431885790ece 0x78405c857f090e 0x37c2a740b9972e)))) (q (q (q (w 0x37c01f416d807e 0x144e4d6823e8a13 0x3cba3b3c5510e79 0xf5c05c8b011a72) (w 0x2e65cb8279036e 0x78424385110e81 0x83a05ccb970172 0x6de194832d04be)) (q (w 0xfa0f0c02f1c55 0x1ab4484427988b2 0x2dfe1bb8b7e8e83 0x3cc469dc6c50d2d) (w 0x356e2bb8fba9a9b 0x3a715cf311625 0x10cc2f1495792ae 0x32bc1944f0b8bca))) (q (q (w 0xd1c5839060995f 0x3d066ad8f0a9e63 0x164a657ccbb195d 0x3a6c6ad810f08fa) (w 0x260c65d83290a9e 0x11042a34f4b81c2 0x24ec54589409ef7 0x36422980309eff)) (q (w 0x38c27c7c5490a8e 0x117c1ea865d096a 0x241c6a489089f37 0x3f26366871c9f77) (w 0x260a733c5b11ccd 0x159c4714fa19f42 0xf540074fd791ba 0x3fae7eb88ec9fcf)))))))))) (q (q (q (q (q (w 0xf0a7f6ce9b0a91 0x8c419350438f36 0x39d43b05045868e 0x414e32c832ca08f) (w 0x3bc282eceb30a9a 0xb9c430505f9d66 0xa3418c506185c6 0x7c4556506b866e)) (q (w 0x1522556c3190ec2 0xb6445a506d81ae 0x9bc37a506f913e 0x33943338aaca0e3) (w 0x24c0074aad866e 0x41d64ad88b6a0e7 0x1bba83bc64b114d 0x2f7649b892317ba))) (q (q (w 0xb2a83cc4db0061 0x3394450507b9dd2 0x15447218546a0fb 0x11244c74e439472) (w 0x1f4c3f583c5196e 0x41fe61486090cde 0x1ab43af85951c85 0x22347c688a4a103)) (q (w 0xdd41935081a102 0x42068408908a107 0x127c09184fb102d 0x207c1f350859a92) (w 0x421e41183e6903f 0x63c0c8908514bd 0x3e2c456875f15d6 0x4204499893b112a)))) (q (q (q (w 0x33540ba907ea103 0x1b7c127849f09f6 0x1d7c5758a5f1a92 0xa2c394507f8d5a) (w 0x35941b98c37210b 0x253c615806d1032 0x48c1278cab006e 0x296436f8a491a92)) (q (w 0xb22844ca5f093e 0x422e1698bab16ba 0x422c844d0890ebd 0x22143568a590312) (w 0x1cc4450853120fe 0xfa83fd0811592 0x25ec0fd81ff12ae 0x7fe19380df01c2))) (q (q (w 0x23441a58caf0eb2 0x1d842ca836309f6 0x1b40b5508b8ebe 0x5d42cf8bcf00c6) (w 0x2f3e35886b305c6 0x37543ac83ad0bc9 0x2f3c490857909ba 0x2f3e34f878f0b2a)) (q (w 0xd2c3ac81ff0651 0x1d8c1b184fb11a2 0x23dc3c7908b179e 0x199c33880b90e62) (w 0x41fc44688a519aa 0x7fe8408ac90c82 0x30a45f38c371a69 0x1d7c3b0849f0246))))) (q (q (q (q (w 0x35b45f4860f0c22 0x5d4171860907ba 0x5ac3cf82ae89f7 0x212442787bb00da) (w 0x234a0b5c2e30d0a 0x85c602897b20d2 0x23e41ee878f02d6 0x199c304873108ea)) (q (w 0x229c4478cd502ea 0x1bac840874503fe 0x53c50b416b9592 0x2f9c1e5898e83ff) (w 0xb2218bc29b062e 0xf341fd43cb85da 0xc5c39443cd893e 0x20644148373079a))) (q (q (w 0x6440c780370f86 0x35243568123093e 0x2b242078a5914be 0x32946a44317953a) (w 0x28e45238a5f1bbe 0x22543cfcdbd0dc2 0x1ab418b875f0e66 0x34220b5c16b0c82)) (q (w 0x5ac48343178936 0xf94340860482d7 0x6341fd8612942f 0x167c0314bcf800a) (w 0x5ae0b5890880c7 0x2aec6368ea90e99 0x58a5f3ca4f0ace 0x2a1c5cb4163845a)))) (q (q (q (w 0x4642e4422d87ae 0x25cc41e894f0992 0x15ac6dd4a878052 0x35b64148bce994b) (w 0x12326ddc33f1b95 0x115c4dd4dcb88ae 0x15e43c687590a8e 0x25ec76550698d0e)) (q (w 0x183c24f80f2a0ff 0x17ac6ef875d0246 0x2fec69a87a4a103 0x1edc1ee8827179e) (w 0x36ec3048973147e 0x17ac50b8c6f02ea 0x1a046888dd8979f 0x115c2bb848c9a23))) (q (q (w 0x25ac0074d358d12 0x3d02845c203185e 0x2fba7a0c031029a 0x13743cc8f410d16) (w 0x1d84846c69f1e83 0x1654298908fa102 0x424626e8d350b7e 0x2baa849c4770c09)) (q (w 0x424284ac18f0d6e 0x19042f5816b045a 0x18c6b687c2a123 0x42542f5859d0b3e) (w 0x31bc207890500c7 0x1adb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def yy_delta0 : List (Nat × Nat) := [(3,0xcc8108044012),(20,0xcc813005801c),(27,0xca813805c01e),(41,0xb605501d80d402c013),(49,0x3f819c0c205f02a8120058029),(69,0xfe03801b80c803e019),(71,0xe005401fc076035),(85,0xbe05b8298132095),(92,0x7603a41b60c5),(100,0x7e83841ba0bd),(117,0x6e036c19409f),(121,0xc005f02d013805c01e),(133,0x10005f02c013a095),(140,8523096095),(141,0x11a02d0070036017),(144,0x7f01c00dc06401f),(158,0x3881840a202e0160084038019),(175,0x12a036818c05c02b),(177,11476992165),(181,0x1fc0f807883a81d20e606d82a00fe079),(182,0x1bc0db06703281760ae),(213,0x19c0bb05b829014609e),(219,0x1d40bc05d82b014409a),(225,0x5d01d80e006a01d),(227,0xf20490148098048019),(240,0xfc07003741a80ad),(255,0x2000f10708378192099),(259,0xeb06702ac14609e),(262,0x1d80eb06502e81580a2),(264,0xdc06d832817e09f),(270,0x14402a012c090045),(278,0xe9073036c18a062),(281,0xf005882b81500a5),(291,0x6f01c00bc052024),(294,92367097372725),(296,0x10107e83200e0048),(315,0xec05d82bc15a0a4),(316,0xdb065830c15c09e),(331,53881774465043),(340,0x4c00e206e030812405c028),(375,0xe705f02dc16a0a9),(386,0x1aa0c905a82a4140099),(395,0x29405f02d0130096045),(400,0x1fe0df06d82fc17609e),(424,0xfd05f02ec16a09a),(434,0x18802700fc076037),(452,0x6702fc1760b7),(457,0xff06702fc16e0ae),(463,0x1c20de06c034017e0b9),(468,0x4001e20ec068033813c06f),(474,0x1f80e607001980ba055),(485,0x5f02dc16a0a6),(486,0x14602f814c090047),(487,0x1d80bf05e02bc15a0a4),(488,16107151452),(493,0x30815409c02e016008803c019),(495,0x5c02a814809a049),(503,0x1f20e905f02f01600a0),(504,0xec07583701b60ca),(520,69827377897575),(528,0x3b01b80cd065032418e089),(531,0xe006d03500fa05d),(534,0x5f02ec15a0aa),(536,0xf007503980fe05e),(545,0x1ac0b604b0160088038012),(550,0x1dc0de067833418c0c3),(573,0x3c41d80cc05d82b41540a4),(586,62129655504975),(590,0x7f03801a80cc05e02e016c0a401e),(596,0x2000f1076037c19e0b0),(606,0x7d03081780b804901e80b805801e),(626,0xf0070037c1a20c8),(633,0x32005a02a014c084012),(637,0x3f81e40dc067031015406a029),(638,0x1740aa04501c00d4064024),(644,0xdb06702ec15c09b),(649,0x3b01980b505802b41540a4),(665,0x1fc0ba05b01f00f0076032),(668,0x2f017607f03081700b6052),(671,0x6e83501900c5),(682,0x7f037819c0c205f01a80b005201c),(684,0xbe05c02dc15e0a3),(710,0xfc07003741b40d4),(711,0xfe07803bc1d40e6),(722,0xee073831816e0af),(730,0x7f03801be0da),(732,0xfe070037c19c0af),(743,0x7803a80fa05c),(748,69826572410959),(750,0x8003c41d80e807083641600a1),(766,0x7d02e01540a4032),(804,0x4a80de06301700b0056022),(809,0xa501b80d606202d013808402a),(842,0x7e03c01da0ea),(843,0xee07582f81760af),(879,7181082669),(880,0x7301f40d6044),(889,53332622811168),(905,0xec07583281760ad),(926,0x7e03c01d405c),(928,0x7501fc0de067),(939,14832672962),(947,0x7e03c01d40dd),(954,0x7f83c41bc0af),(960,0xff07c83841b60be),(965,0x1fc0fc07803980fc044),(974,0xc28108044012),(975,0x1cc07f03e81ac0ce05f),(976,0xc48108044012),(977,0xf107583a01ce0a6),(978,0xc68108044012),(979,0xc8813005801c),(980,0xcc813805c01e),(983,3318025),(984,3350793),(985,0x16809c04c025810805801c),(986,0x3f81f40de06b03080d405c01e),(987,0xc6013005801c),(988,0xc8813805c01e),(989,0xca813005801c),(990,3186967),(991,0xc2813805c01e),(992,0x10005f02e013a09b),(993,0xc6013805c01e),(994,3186987),(995,3219733),(996,0x1e20be05e02d41520a0),(998,3219749),(999,3252501),(1001,3219755),(1003,3252503),(1004,0xfe07002d015003b),(1005,3219739),(1008,0x74833018e0c5),(1009,0x37c1b80db0668328174092),(1010,0x76811006a029),(1011,3318049),(1012,0x1540a603401600a004a022),(1013,3219787),(1014,0x13006802c014009404401c),(1016,0x1c20d805b8264128088),(1017,3252519),(1019,3219805),(1020,3219821),(1027,0x19901880b8058028),(1033,3219773),(1034,0xf804c01e80e805801c),(1035,0x9c03f01d00d805c01e),(1037,0x7e82ec16e09a),(1039,0x312054026012008a042),(1040,3252549),(1042,3187015),(1044,3252551),(1045,3318087),(1047,3187019),(1048,3318091),(1050,59380540481577),(1055,0x7703ac1940ad),(1056,0xeb06d83181880c3),(1057,0x3f81f40de06b02f815009c049),(1058,0x185027012008e042),(1059,0x1dc0eb06f83741b60d5),(1061,0x7d01d80e006a029),(1065,3187055),(1066,0x1f80f007703ac1980ca),(1068,0x3c41d20e106f03701b00a0),(1069,0x3e01e00ee07383641500a6),(1070,0xee07603ac1620ad),(1083,69825901322319),(1136,0xda06401680aa045),(1150,68727060521013),(1187,0x5d02d8168033),(1189,0xcc05f02ec15409a),(1190,84672462872597),(1191,0xc4013805c01e),(1192,0x9c042017008803c012),(1193,0x19c09c04201b809c03c012),(1194,0xdb06783181880c3),(1195,0x1b60cf0648310144092),(1196,0xe006a03200c0045),(1197,69826370822199),(1198,0x5f02ec16a09a),(1199,0xf805401e006a025),(1200,0xff07583701b60cf),(1201,0x7e83b41d609c),(1202,0xaa04501a8094038012),(1203,0x980420160088038012),(1204,0x15409804201a80b0044015),(1205,0xec075836c1860aa),(1206,0x7802a0076035),(1207,62129588461606),(1208,0x9803101700b005001c),(1209,0xc4813005801c),(1210,0x9c04c01700b003c01c),(1211,93469629767717),(1212,0xee07582f415409c),(1213,0x7e83741b60ac),(1214,0x1f80f007501880b8044),(1215,0x1fe0ef06f82f017609a),(1216,0x5e02ec13e09a),(1217,0xde06e036c176093),(1218,0x1c00b404c01800aa015),(1219,0xff07e83c41dc0de),(1220,0xff07e83c41bc0cf),(1221,0xed06e036c19a09a),(1222,0x76832c15609c),(1223,60480320782378),(1224,0x1b60cb05702b013c09c),(1225,0x7f83e41e20de),(1226,0x77833817e09e),(1227,68726859587658),(1228,0xf1075839c1940aa),(1229,0x7883bc1ce09e),(1230,0xf907383181520a3),(1231,62129789820970),(1232,0xee07583281760a3),(1233,0xff077839c18e09e),(1234,0x77831c17e09e),(1235,2711877),(1236,26374594578),(1237,53882177364018),(1238,13691756725),(1239,7248601124),(1240,53881774612516),(1241,0x7d01d80e006a024),(1242,6912770084),(1243,68725987041340),(1244,69826572509246),(1245,16980213949),(1246,0xe106f036c1aa09a),(1247,0xeb06f036c18609a),(1248,0x2000f105e02d41520a0),(1249,0x5f02dc16a096),(1250,69825498669118),(1251,0x7f82ec16a09a),(1252,0x10007f83c41ce0be),(1253,0x2000f105f02e01520a0),(1254,0x1e00ee07582c415c0a8),(1255,68727060881444),(1256,0x95813005801c),(1257,8523472958),(1258,0x7e83c41da09c),(1259,8523489359),(1260,0x3081780b804e0170078038018),(1261,0x6c03401920c404401b80ce062),(1262,0x6702fc14e09e),(1263,0x10007f839c1bc0cf),(1264,0xff05e02ec16e09a),(1265,0xee074039c16e0a9),(1266,0x5d82e016e096),(1267,69826572509222),(1268,6912786470),(1269,7382818886),(1270,69826572509254),(1271,0x7f82dc16a096),(1272,0x4001fa0f1074034019a0b0),(1273,69825901346895),(1274,0xdb05f02ec154093),(1275,0x710308154092008),(1276,0x3801b80d4048014),(1277,8389533788),(1278,0xf205502200f006a019),(1279,0x1bc0db06503081760a2),(1280,0x710308178092020),(1281,0x7d01f00ec06a01a),(1282,0x17c0bc05c02bc1520a0),(1283,0x2000f105f02d41520a0),(1284,0x7003500fa05d),(1285,0xff07c83c41d60de),(1286,0x1ce0c603f80ec070037),(1287,0x1c20d8054826412c088),(1288,0x2000f107603a01a00af),(1289,0x1fa0f105f02f01700a9),(1290,0x1dc0e8073832415c09e),(1291,68726054101069),(1292,0x8003fc1bc0b7),(1293,0x2000f1074033c1960b0),(1294,0x10005e02c013e097),(1295,0x4001e20e807383401600af),(1296,0x6e835018a0c2),(1297,0x7c83640c0048),(1298,0xed07503841ba0ac),(1299,0x5f02dc1520a6),(1300,0xee074039c15e0a3),(1301,0xf1074039c15e0a3),(1302,0x1d00e705b82c0152088),(1303,14228742341),(1304,0x1fc0e006a03300f805c01e),(1305,59380205264969),(1306,0xeb06f03701b60c3),(1307,0x2000ff05c02dc1600a0),(1308,8389484636),(1309,0x100058028007e03d),(1310,0x5c02a814806a019),(1311,0xc2013005801c),(1312,0x7f83c41dc0b7),(1313,0x3b01c00d403a019),(1314,7584178244),(1315,8389484604),(1316,7181344845),(1317,0xaa05302600b004401c),(1318,0x7703b01d60db066030813e09b),(1319,68726725288021),(1320,68726658138172),(1321,0x6e036c19405f),(1322,68726054035529),(1323,0x2000bc05b82d41600a0),(1324,69826169856038),(1325,0x710360184092030),(1326,0x7103701b00c2049),(1327,69826169856070),(1328,0x3a81bc0db0670330176093),(1329,7248633892),(1330,0xee073831816e0a3),(1331,0x1fa0f107703b01a00b0),(1332,0xfd06f036c1aa0ca),(1333,69826572542046),(1334,0x77831c0ce062),(1335,0xbd01c00d4064024),(1336,0x1e20ec074034016006f),(1337,50583239802953),(1338,0x3801a80c8052014),(1339,0x1f80e605a02a00f8044),(1340,0x3c01c00d4052014),(1341,12684599388),(1342,60480052191267),(1343,0x3c01c00d4064029),(1344,0x7103081780b8049),(1345,0x6e033818806e029),(1346,0xaa03801a80c8048019),(1347,0xfe070030817809c04c02400b805801c),(1348,59380540547113),(1349,62129588461638),(1350,69826572509278),(1351,68725651234869),(1352,0x7f03c01d80eb07303701b60ca),(1353,15905824860),(1354,0x7e03a80f8063),(1355,68727060914268),(1356,0x7f83f41bc0b7),(1357,69825297080375),(1358,69826169856094),(1359,0x2000f1076034016006f),(1360,0x9c02e0108078038018),(1361,7584178212),(1362,16040583295),(1363,0x7f83f41dc0de),(1364,46734613487686),(1365,0x17c0bc05802a4140099),(1366,0x3ac0fe07d01f00ec06a032),(1367,0x3f81f80f0075035019007e),(1368,0x7d038819c0aa049),(1369,0x10007f83ac1ce0de),(1370,0x7f83f41bc0be),(1371,68727060938832),(1372,0x7f83c41dc0de),(1373,68725987065885),(1374,0x7f83e41bc0bb),(1375,62128984006692),(1376,0x3c01d80e006a024),(1377,0x7f83c41ce0de),(1378,0x7f83b81bc0bb),(1379,0x7503381960c5),(1380,15705358435),(1381,0x7783a81960c5),(1382,50583642480713),(1383,0x8003fc1d60af),(1384,0x8003fc1e20af),(1385,0x4001fe0f1074034015e0a9),(1386,0x10007f83b81760af),(1387,0x10007f83c41760af),(1388,59380540809289),(1389,0xed070034419c0c8),(1390,0x5c02dc13e099),(1391,0x8082f416e0a6),(1392,0x7e83841ba0ac),(1393,0x7f01e00ec06e01a),(1394,0xe705f02e016e0a9),(1395,0x28806c02a0130090024),(1396,0x98813805c01e),(1397,7382818854),(1398,11208081511),(1399,0x1e20ee07403841920b0),(1400,0xf006a01f40da054),(1401,0x2000f906c03241700a9),(1402,0x5c02a414c08803881b80d8025),(1403,94015828377707),(1404,0x3841bc0db05f02ec13e096),(1405,0x700284136098),(1406,0xeb05f02f01760a3),(1407,69826371133531),(1408,0xff075839c1bc0be),(1409,68726725288027),(1410,0x1f20c90548280132096),(1411,0xbe05e02ec14e0a3),(1412,0x7103781b009e030),(1413,0x3241700a9050026412c094),(1414,12080996517),(1415,0x6a02d0136095),(1416,0xea06a01c40da054),(1417,0xeb05f02f01760af),(1418,0x2600e006e03201880b005001c),(1419,0x150098048022810805801c),(1420,0x2000e105f02f016009d),(1421,68726725288013),(1422,0x4001f20dd06602f81780a9),(1423,0x2000ed06e82f81780b8),(1424,0x2000df05f02e016009f),(1425,0x2000f107703a019a0b0),(1426,0x1e00ea07302d00de034),(1427,68727060914236),(1428,59379802611780),(1429,0x71037018409a045),(1430,0xfa03801a80c803a019),(1431,69825498406943),(1432,69825498374175),(1433,0x6f01c00dc06402f),(1434,0x3601920b80548280132094),(1435,68725651185693),(1436,68725986730013),(1437,0x1f80f007003500e005d),(1438,0x7d01c00d404801d),(1439,0xfd07582f81760ad),(1440,0x7883b41d609c),(1441,0xeb06602ec15609c),(1442,0x3b81c20db068033c1940c6),(1443,0x7883bc1d609e),(1444,0x7f03e818409802e0160078038018),(1445,0x4001e20e106f037019a0a0),(1446,0x6f82f017609f),(1447,0xbe05e02ec14209f),(1448,0x1fe0eb06d834019e0c6),(1449,0xec075839c1b60cf),(1450,0x2000f107603a019e0b0),(1451,0x2000f1074037c19e0b0),(1452,0x2000bc05c02c013a099),(1453,0x7c03c41c20de06e03501a00c8),(1454,12818833518),(1455,0x3b01d60db05702b414609e),(1456,0x3601920b80548280132096),(1457,12282224793),(1458,0x2d81680a803e80ec070036),(1459,0x3b81ce0ce063030813c092),(1460,0x6f826012e092),(1461,0x10107883ac1d20ca),(1462,0x61028812e095),(1463,0x7803a80fa03c),(1464,7248633924),(1465,0x1980be05d82bc15a09a),(1466,0xb604c01e4072035),(1467,0xfe07501f80fa044),(1468,0xdf05d0270136092),(1469,0xe206c035819c0c404a),(1470,0x1e00ea05d02d80fe05e),(1471,0x2000f105e02ec15e0a0),(1472,0x73037c18e0c2),(1473,0x6f82d8130097),(1474,0x6f833c1880c3),(1475,0xf1077039c1920c6),(1476,0xeb06f833c1740a2),(1477,0xf107703ac19409c),(1478,0x1e20ee07582ec14609c),(1479,0xee073831815e0a3),(1480,0x7782bc1480a3),(1481,0xe006f8284138098),(1482,0xf204901800a4048019),(1483,0xec07483981b60c5),(1484,0xb605402600f2039),(1485,0x1e00ea07301b00c402a),(1486,0x1c40c205101700b003c01c),(1487,0xaa03c01a80c8052019),(1488,0xee07582f81760a3),(1489,0x1d00df06c033c192088),(1490,0x1f00e006d01f40f005d),(1491,0x3e01d80e006e026),(1492,0x7f03801b405f),(1493,0xb605a02a00f2039),(1494,98967321780281),(1495,0x7d03c80ec06a029),(1496,0x6d01f40c205d),(1497,1884259),(1498,0x7303500c6054),(1499,0xe606a01500a4032),(1500,50583239802957),(1501,53332018872397),(1502,46734747705364),(1503,0x1f20e105c0264128088),(1504,0x3c01c00d4032013),(1505,0x6f02700f80700370190078030012),(1506,53881573171253),(1507,0x5d02b01560a7),(1508,0x8a813005801c),(1509,0x16c09804201d80b004401b),(1510,0x1fc09c04c01f80ec05801c),(1511,0x1f40ce055027012006a029),(1512,0x6c03001500a204e026012005201c),(1513,0xe807383201840a6),(1514,0x7f01d80e006e016),(1515,53332421550100),(1516,0xc205b02a814806a019),(1517,13624737989),(1518,0x3c01d40e006401b80d806a),(1519,0x7f035819c06e029),(1520,0x5501d80d404801d),(1521,0x10005f02f0160021),(1522,0xee074039c15e0a9),(1523,0x1fc0fa06102f0154098034),(1524,60480052076579),(1525,53882177216562),(1526,58829979541554),(1527,0x2000f107703b01a00ad),(1528,0x1f00e006d035013005801c),(1529,0xce03e01d80e006e029),(1530,0xc6816c0a6022),(1531,0x15009802a80d4050015),(1532,0x6102f015409a049),(1533,0xc281540a6022),(1534,0x6102d815406a019),(1535,0x7f038819c076037),(1536,68727060832341),(1537,0xaa05301c00d4064024),(1538,0x7901d80d405a029),(1539,0x18903081740aa02c),(1540,0x1e00e607001fc0de060),(1541,0x7f03881ac076037),(1542,0xf107583a01ce0c6),(1543,50033483989069),(1544,0xf205b02a814807603801a80c8052024),(1545,0x1e40b605501d80e006a029),(1546,0x1dc0ec07482f81780bb05802bc15a0a9),(1547,0x3801b80c805e016),(1548,59378191736873),(1549,0x1e20e106e036019a0a0),(1550,0x1ce0ce05d829014609e),(1551,62129789739085),(1552,2072660),(1553,0x18802f814407e02e),(1554,0x500248110052019),(1555,0x2000df05f02f016009f),(1556,0x18802f811c07e02e),(1557,0x5501d80e006a01d),(1558,0x15009802c00e006002a012),(1559,0xee07603ac15a0a3),(1560,1917027),(1561,59379332751396),(1562,69825498677327),(1563,0xc481540a6022),(1564,50583239565331),(1565,0x1e00ea07001fc0de060),(1566,0x6102a813806a02e016008803c01c),(1567,0xa5813805c01e),(1568,0x10007e83b01bc0dc06d80f8076032),(1569,0x30815409c02e0160078038014),(1570,0x10007e83b01b80cc),(1571,56630553681956),(1572,46734143701000),(1573,0x1fc0f007502d00de034),(1574,0x1e00e605a01fc0de034),(1575,0x7502d00c6034),(1576,68727060471853),(1577,0x7d0308154076035),(1578,0xf907883601920b8),(1579,0x2000f90738324170099),(1580,0x1800ba05a02a013005801c),(1581,0xa8813005801c),(1582,0x7901e00ec06a029),(1583,0x32005a00f0070036012),(1584,0x1e00e606a01fc0de054),(1585,68727060521005),(1586,0x7003441960c8),(1587,8389042221),(1588,8389091373),(1589,0x18903e813007601c),(1590,0x1fc0fa06102f017007601c),(1591,68726389317673),(1592,0x18803f813807e03b),(1593,0x7d01f00ec06402d),(1594,0xa2813005801c),(1595,68725651234845),(1596,68725986779165),(1597,0x7501fc0e205e),(1598,0x1800a204e026012005801c),(1599,58830784970802),(1600,0x4c00e003801600a4048008),(1601,69826572542014),(1602,0x10007e82f00da05d),(1603,0xfa05501d80e006a019),(1604,62129588314185),(1605,69826572066863),(1606,69826572148783),(1607,0xea07301fc0e205e),(1608,62129588052009),(1609,0x7501c406a029),(1610,13624737991),(1611,0x55029012406a019),(1612,0x2000e106f03701b0099),(1613,0x7f03e81c40b603b),(1614,0x7801f4076035),(1615,0x6a01f40ba05b),(1616,0xf005401f40da028),(1617,0x12a03500b8056025),(1618,8389402701),(1619,0x2000e105f02f0170099),(1620,0x5e02e016c0aa01a),(1621,0x17c09804701f80b805801c),(1622,5503361059),(1623,0xde06d82f817609a),(1624,0x5b82bc152096),(1625,0xff05e02ec16e0aa),(1626,0x6c01e00e006a024),(1627,0x12a01d00b0056027),(1628,46734747664413),(1629,0x5f02ec15a09a),(1630,0x73033818e0c5),(1631,0xdc06d832817609d),(1632,0x4001f20f107083781a80c9),(1633,0x7e03b41d409d),(1634,0xda06a01f40d8061),(1635,0x6e036c19e09a),(1636,0xaa0450160088038012),(1637,0x10007f83ac1ce0be),(1638,0xfd07883b81d60ca),(1639,59379332751380),(1640,26106159122),(1641,0xff07e83c41c20cf),(1642,59380205002793),(1643,0x1f80ea05a02a00f806c),(1644,0x7f83c41ce0b7),(1645,0x15003801840b804e026012003a019),(1646,0x6202e815408a032),(1647,0xec075839c1760af),(1648,0x7f01c00dc06402f),(1649,0x78839c15e0a9),(1650,68726724976693),(1651,0x7f83841b60bb),(1652,0x1dc0be05782a81520a3),(1653,0x1dc0e705f02bc1540a9),(1654,69826572460111),(1655,0xff07e83b81c20de),(1656,50583642480660),(1657,0xf205501e00d4064019),(1658,0xf007782c41580a8),(1659,0x5f02ec16a0aa),(1660,0x7e82f81760aa),(1661,15704498285),(1662,0x8003f41b806201c00d4064024),(1663,17114603679),(1664,0x3bc1d60de06d82f817609f),(1665,0xff06e036c19409f),(1666,0x9803d01d00d005801c),(1667,7181320242),(1668,0x29405a0270130096045),(1669,0x29406f02d0130096045),(1670,68726725189709),(1671,0x8d01700b605202500e8038015),(1672,8389451853),(1673,68724644552745),(1674,0xde05e02d814809e01a),(1675,0x18503f81bc0d601e),(1676,14832607357),(1677,0x7c83b81d20e706302d815c0a2),(1678,0x3b81d00e705b02b81500a2),(1679,0xaa05302700b804401e),(1680,0x17c08e04201f80b8044012),(1681,0xfe06002d00f805c01e),(1682,0xff07883b81c20de),(1683,0xff07582ec15e09a),(1684,0x1d80eb07302a014e0a2),(1685,0x6e03381880be04f),(1686,68725584338964),(1687,68725584339004),(1688,0xa801c00c205f02e0130090020),(1689,0x5400e00600260124088008),(1690,0x3c41d60e106d834019a0c4),(1691,0xff07703781760b7),(1692,0xff07883a41bc0be),(1693,0xf107582f81760af),(1694,0xec07583701b60cf),(1695,0xf107603ac1b60cf),(1696,0xff07e83c41bc0be),(1697,0x10007f83b81760b7),(1698,0x4001e20ee07603a01c20cf),(1699,4899495972),(1700,69826169856062),(1701,0xaa04901c00d4052014),(1702,0xf107603ac1760af),(1703,0x7d02d81540a4044),(1704,0x3b81d80eb05d02b81580a2),(1705,69825095778335),(1706,68725584134173),(1707,0xf1077039c16e0a9),(1708,10403119255),(1709,0x7083741b60ac),(1710,0xff07e83c417c0af),(1711,0x7c83c41b00a9),(1712,0xf907883841920b8),(1713,0xaa04901c00d4052019),(1714,30789882634260),(1715,0x7382ec16e0a9),(1716,0x6702701300840380148078038012),(1717,0x980420148094038012),(1718,0x7003240fe07d033817c0aa029),(1719,0x24c06601700ac050027),(1720,0x3c41ce0e10648318188088),(1721,0xff075839c18c0a6),(1722,0x7901e00dc06a024),(1723,0xe006e828413c098),(1724,0x2000ff07883ac1bc0be),(1725,0xbd05d0278136092),(1726,0x7d03601880c204802280d406402c),(1727,0x7f83c41ce0be),(1728,0x1cc0ba05b02a007c038),(1729,0x10007f837818e097),(1730,0x1e20e106e03601920a0),(1731,0x8003fc1ce0af),(1732,0x7f83f41ce0af),(1733,0x8003fc1bc09f),(1734,0xe807383241860a6),(1735,62129789821002),(1736,0x4001e20e106f03701aa0c9),(1737,0xda0508278136092),(1738,0x76837417a0ac),(1739,0x3f81e00ef07502fc1740b6),(1740,0x3a01a00c90630310150098),(1741,59928887050277),(1742,0xfe05301e40dc03b),(1743,0x6602f41760b5),(1744,0xec07583281760a3),(1745,0xd40618270130095),(1746,0x77833814e09e),(1747,0x2000f107703b01d00a9),(1748,0xbc05d82dc16a09d),(1749,0x13806c02e014009c04401e),(1750,0x1dc0ec075839819c0c7),(1751,0x3a01cc0d80680338192088),(1752,0x1e20ee074034016006d),(1753,0x3601700b60500278132088),(1754,0x2f81780bb05b02b81500a7),(1755,0xdc06d8328176093),(1756,68726725238869),(1757,68725181423645),(1758,8389484580),(1759,0xdb05e02ec154093),(1760,0xe905f02dc152096),(1761,68727060783189),(1762,0x7382f816e0a9),(1763,69826572116015),(1764,0x7d02a814809a049),(1765,0x3b01d60dc06d834019a0c4),(1766,0xba051827813809b),(1767,15704399981),(1768,0x18403881b409801c),(1769,0x1680ac05502a014c0a3),(1770,0x1e20ee07603841a00b0),(1771,59929893904416),(1772,7248601156),(1773,11073847394),(1774,0x7f03881b00c204f),(1775,8523669551),(1776,0x7f82dc1520a6),(1777,7248076835),(1778,0x67032c1900c7),(1779,0x8003fc1dc0bb),(1780,0x7f83c41d60bb),(1781,0x3f81e00e605a02a00fc07d),(1782,0xd405a028c138095),(1783,0xbe05c02dc1520a3),(1784,12684599404),(1785,0xee07603ac1760a3),(1786,0x2f01700b502e0154088025),(1787,69825901371471),(1788,0xaa03c01b80d4064019),(1789,0xc305d027813809b),(1790,0x7f01d80e006e026),(1791,0x1aa0c20510268132096),(1792,0x3c41920b805802a414c099),(1793,0x3a01920b805802a4148099),(1794,0x1d00e705f82e016e0a6),(1795,0x7403981b00d40670324184088),(1796,0x1fe0e106f03601a0099),(1797,0x1e00ef075039819c0bf),(1798,0x2000f905f02f0140099),(1799,0x7f833817e0ae),(1800,0x8003fc1d60de),(1801,0x10007f83ac16e0af),(1802,0x10007f83ac1bc0cf),(1803,0x5f02dc15e0a9),(1804,0xbe05b82d415e0a9),(1805,0x1f80e006f036c1a80c5),(1806,0x7803801a20cb),(1807,0x1f80e006e83501a209c),(1808,0x3f01e00e006f036c1a80d1),(1809,0xbe05e02ec15e0a3),(1810,0x5d0270136097),(1811,0xf005d01f40da03a),(1812,0xf005a01f40da034),(1813,0xec07582f01760af),(1814,0x1bc0db06502e813c092),(1815,0xba05400e806a025),(1816,0x3f81e00ec075839819c0ca),(1817,2039860),(1818,0xea06e83381960c2),(1819,0x3b817c0b705802bc1540a9),(1820,0x1d60db067032c1900c7),(1821,0xe705782a81480a3),(1822,0x7f833817e09e),(1823,0x7702f81680af05602a814a0a3),(1824,0xee074039c1be0bf),(1825,0xde06d81f40dc06b),(1826,0xee074039c16e0af),(1827,0x3a01ce0b805a82a4146088),(1828,0x8003c41dc0eb070837c1600a1),(1829,0x6f82e016e09f),(1830,0x1f20e907083781b80d0),(1831,0x70833815c0a1),(1832,0xc2051027c132097),(1833,0x8003c41dc0e805801840bc05c),(1834,0xbf04f8268128093),(1835,0x4001fa0f107703b01d00e1),(1836,0x4001fa0f107703841ba0d0),(1837,53881573171255),(1838,0x2000f105e02e015a0a0),(1839,17114448063),(1840,15704498268),(1841,0x1d80bc05802b414802b),(1842,0x4001e20ec06803241600a9),(1843,0x10007f83c41b60cf),(1844,0x4900ce03701a00b004e025),(1845,0x1e20ee07603a01c20a9),(1846,0x6e036c17e09f),(1847,0x1d40e605a01fc0de034),(1848,0xee07603ac1760ad),(1849,0xdb05e02ec15409d),(1850,0xf007503980fe06f),(1851,0xff073837817c0af),(1852,0xf9077039c1520a6),(1853,0xde06e036c13e09d),(1854,0x1d60e106d832c15809f),(1855,0x19e0cb06182b81580ab),(1856,0xe106f036c13a09a),(1857,0x6d03301960c7),(1858,0xbf05d02b01560a2),(1859,0xdb06a833419409a),(1860,0xff06f02f01760af),(1861,0x6e82e8136097),(1862,0xfd07703ac15409c),(1863,0x3e41ce0d006483181880a8),(1864,68726658179157),(1865,0xed05c02d415a094),(1866,0x4001fe0ce05f02dc13c096),(1867,0x7f837c1b60ae),(1868,0x5e82d014a0a2),(1869,0x6e836c1aa0ac),(1870,0x1fe0e8073833c1920a6),(1871,0xf1073833c1920a6),(1872,0x6701c00d406402d),(1873,0x1fe0e706f836c18c0a9),(1874,0x1d60db06602f81780bb),(1875,0x19c0aa05302700dc04e01e),(1876,0xda04c01e80e806801c),(1877,0xf107783ac19c09e),(1878,0xff07c83c41760af),(1879,0x7603ac1940af),(1880,0x7e833017a0bb),(1881,13691756731),(1882,17047609438),(1883,0x10007f839c17c0af),(1884,0x8003fc1dc0e1),(1885,15905824828),(1886,0x7503980a4032),(1887,0x7e03c01cc07f),(1888,0x3fc1c20de05b827c134099),(1889,0xea05e82e815c0ab),(1890,0x7f839c16e0a9),(1891,0x1dc0eb06502e81560a7),(1892,0xeb06d832c15809c),(1893,0x1d60de06e036c1760ac),(1894,0xfa05b02a814809401a),(1895,0x7382dc152096),(1896,0xff07883bc15c09e),(1897,0x8003fc1dc09f),(1898,0x5d82dc132096),(1899,0x2f01700b505602a0144094),(1900,0x7f83bc1ce09e),(1901,0x68832018e0c2),(1902,0x1dc0e8073832416e09e),(1903,0x1c00bd05a828413c098),(1904,0xff07883bc14e09e),(1905,0x3b01d60db06182e81580a2),(1906,0xff078839c1bc0be),(1907,0x7783ac1ce09e),(1908,13825990839),(1909,16040845503),(1910,0x2000f1076034017e0af),(1911,0x1d00e705c02dc1520a6),(1912,0x5e02ec16e09a),(1913,0x17c0b805b829813e099),(1914,0x1700af0548298148088),(1915,0x7f833817e0b7),(1916,0x18502100d404a012),(1917,0xdc06d8328174095),(1918,0x3a01a80d0065832418c088),(1919,0xc400a0030009),(1920,0x1780b805a82b4152094),(1921,53881573171219),(1922,0x1d00cd0648318186088),(1923,14630428755),(1924,0xea06e036c18a09a),(1925,0x4001d20e106f03701920a0),(1926,0x1e20e705c02a414c088),(1927,0x2000b805b82c015e0a0),(1928,0x2000b805b82bc1520a0),(1929,68727060840484),(1930,0x2000e106c033418a0a0),(1931,0x1e20e106f03601a0099),(1932,0xfc06682f41740b4),(1933,12215083159),(1934,0x1b60cc05d82d415409d),(1935,0x3c41dc0eb06d82ec16a0aa),(1936,0x1e20ee075836c19a09c),(1937,0x1e20ee075836c15809c),(1938,0x1e20e106f036c1aa0c9),(1939,0x1800ba05a02a014405801c),(1940,0xfd06602f41760ac),(1941,0x4001c00be05e02c015209b),(1942,15704399940),(1943,16108044356),(1944,0xbe05d82b41480a3),(1945,0xfc07803a80f8044),(1946,7181205540),(1947,0x1d40e605a02a00fa044),(1948,0x7f83e01e00e9073832018c0af),(1949,0xfc07803a80f8024),(1950,0x1e00ea05a02a00e006c),(1951,0x1f80ea05a02a00f8071),(1952,0xf107703ac1d20e106f036c1980c9),(1953,17047478334),(1954,0xfe06782fc1740b6),(1955,0xd405a02a00a8025),(1956,0x1b60ce05f02ec15c0aa),(1957,0x1f80de06d82f8176093),(1958,0x4001c20dd06882f81780b0),(1959,0x7d035818806a029),(1960,0x1a80b603c8150072029),(1961,0x7803980fe03e),(1962,0x1d40e006a01f40d405d),(1963,0xe005a01f40aa03b),(1964,60480321019942),(1965,0x6702fc17609e),(1966,0xfc07803a80c4044),(1967,0x3f81f80e005d02d015007c),(1968,0x5d0278136095),(1969,0x1e00ba03f81f40ce03a),(1970,0x1e00ea05d02d00fa05c),(1971,0x1fa0f107703b01a00ad),(1972,0x7802d015003b),(1973,0x7e03c01d406d),(1974,0xc2051026812c094),(1975,0xff06702fc1760ae),(1976,0x7f833817e0bb),(1977,0x3e01d40b605a02a00d403c),(1978,0x1c00b403e81b00c003b),(1979,0xfe07803a80fc044),(1980,14966317118),(1981,0x6f03701b604b),(1982,0x55029011006a019),(1983,0x1f80f007501f00ce046),(1984,0xff07783ac15c09e),(1985,0xfe07002e81680a8),(1986,0xdb06102ec14409b),(1987,0x3f01e00ea07003200fe07c),(1988,0x7602f01680b005682a81500a2),(1989,0x1f80ea07301fc0f806f),(1990,68726657818665),(1991,0x1bc0dc06d830c1760ac),(1992,0x17c0b705782a413c09b),(1993,0x67032018e0c5),(1994,0xba05a02a0074025),(1995,0x74833818e0c5),(1996,0x7802e81680a8),(1997,0x7f03c01d80eb073036c1880c3),(1998,0x1fc0e005d02d0150025),(1999,0x3e01740b403c00f807801a),(2000,0x1b80db05d82b813c093),(2001,0x7f03881ac0c2049),(2002,0xfc07803a81cc044),(2003,0x4001e20ee076034019809c),(2004,0xf205501e00ec06a019),(2005,0x1d60de06e036c15c09e),(2006,0x1e00ea05a01f40b803b),(2007,0x2000be05e02ec1700af),(2008,0xfc07803a80fa05c),(2009,0xe006a02e80fa035),(2010,0x7703a417c0bc05782a81520a0),(2011,0xff06f836c15c09e),(2012,0x1e00d405d02d0150054),(2013,0x7503980fe03e),(2014,0x6f833817e0ae),(2015,0xfe07803b01d60e606d82fc1760ad),(2016,0xea05a02a00d8044),(2017,0x1d40e605401fc0de028),(2018,0xdb06602b013e09b),(2019,0xfc05a02a00f8025),(2020,0x4001fe0f1076034019e0b0),(2021,0xde06d83341940c5),(2022,0xde06d832018a0c2),(2023,0xdb06702b8136093),(2024,0x1a80b603f815007e03b),(2025,0x1e20ec07383841a00af),(2026,0x1fc0fa04c01d80e006e01a),(2027,0x1c00d406401f40ba048),(2028,0x1c00d405b01f40ba036),(2029,0x9501a807803b01900b004401a),(2030,0x1dc0ec075833814609e),(2031,0x1f80ba05b01fc0f803f),(2032,0xe106f836c19c0ae),(2033,0x70837c1b60ae),(2034,0xfa03b01a80c805401a),(2035,0xca0630310144092),(2036,0xe705f02dc15e096),(2037,0x1f80e006a03200ba048),(2038,0xde06d835415809a),(2039,0x78833816209e),(2040,16040058974),(2041,0x6f82e8136095),(2042,0x1e20e106e036019209f),(2043,62129789599789),(2044,0xff073831815e0a9),(2045,0x1d40ba05a01f40d806a),(2046,0x1e00e605d02d00fa066),(2047,0xfc07803981740b4055029014606e),(2048,0x1f80f007302e81680ad05502a414606e),(2049,0x3b81d80eb067030813c092),(2050,0xdb061028813e09b),(2051,0xee07603ac15e0ad),(2052,0xff07603ac15e0ad),(2053,0x1e00ba05a01f40e005c),(2054,0xf005d02d00fa05c),(2055,0xff07783ac19c09e),(2056,0x3601920b80548274132094),(2057,0x1cc0ba05b01fc0cc05e),(2058,0xad05502a414c0a3),(2059,0xfc07802e816805c),(2060,0xfd07883b01b80bb),(2061,0xeb07083701b60cf),(2062,0x6002e81680a804c01d80e006a02c),(2063,0x1f80bd05d02d016209c),(2064,0x1d60ce053029014609e),(2065,0x1d80eb05e02bc15a0a4),(2066,0x16c0b403f8178076034),(2067,0x1e20ec07583a41c20dc06d833018409f),(2068,0x7d03881b80d6030),(2069,0xdc06d832813e097),(2070,0x1f80e006a02e80ba03a),(2071,0x610288136097),(2072,0x1e00ea05d02d015006a),(2073,0xf005d02d0150070),(2074,0x7503980fe05e),(2075,0x4001e20e906882f81700a0),(2076,0xce05b82b8132097),(2077,0x7e03801a805d),(2078,0x1f80e607003500cc05d),(2079,0xe705f02e016e0af),(2080,0x2000ff07883a41b60be),(2081,0xfe07e03e01e00e005e02e01600a0),(2082,0x7682f81760ad),(2083,0xf007503980fe03e),(2084,0x7f03801be0af),(2085,0x1fe0e106f03701b00d0),(2086,0x1fc0ce04e02600b003c01c),(2087,0x1d80eb073833817609e),(2088,0x7e03c01d4044),(2089,0x1da0eb06582f017609a),(2090,0xeb05f02ec14609a),(2091,0x7582f81760ad),(2092,0xcc05f02ec14609c),(2093,0x7f83841bc0be),(2094,0x3b41d60dc06d833017609a),(2095,0x6602ec16e09a),(2096,0xb404c01e4072029),(2097,0x73837c19e0a6),(2098,0x7803a817a07d),(2099,0x1d60de06e036c17c0bb),(2100,0x1fa0f107583841bc0db),(2101,0x7d01f00ec06a02a),(2102,0xde06e036c13a093),(2103,0x1a80b605a01e40a8039),(2104,0x4c00e206e02800b8058028),(2105,0xc205b8288132097),(2106,0x5b01fc0dc03b),(2107,0x3a816806e0360188094034),(2108,0xf1070834415809c),(2109,0x6702e016e096),(2110,98964435992635),(2111,0x1fa0eb06f036c1760ac),(2112,0xfe067030017c0b403f),(2113,0x5e02ec16e0aa),(2114,53881573138485),(2115,0x330054026012008a042),(2116,0x3f81b80d60670310154070035),(2117,0x3b81d80eb06d82ec15a092),(2118,0xf107583a41c20de06d833019206f),(2119,0xf107583a41c20de06d833019207f03381800be05a),(2120,0x7f03e01e20e907303841b60a803f81e40ce05f),(2121,53882311516228),(2122,69825900961833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready0 : fits4 (runProg 6 (evenMask 217) (yy_s2438119,get4 yy_s2438119 0) yy_prog0).1 yy_delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank0 : Store4 := carry4 6 yy_s2438119 yy_delta0
set_option maxRecDepth 65536 in
private def yy_prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13243a680f50b95 0x1efc4b988390ada 0x23d42ce859f129e 0x344484a840f1ada) (w 0x35b6375890f18de 0x20e407a84c90b95 0x159c3df8b490e9a 0x19022e5c59d0b3e)) (q (w 0x423a6b6d0911ada 0x1654298822d1a6a 0x423e26e85bf0bd6 0x172c4b9883919b5) (w 0x377c341894f0f7e 0x167c2b38d11149e 0x2254847888b0b3a 0x103c3758d6d110a))) (q (q (w 0x34d22e5c16b0c82 0x179266dc6890172 0xd8c0a383bf1a32 0x1b0c3628761007e) (w 0x1e647a0869f0e06 0x71268cc4dd19b6 0x91c3b08245049e 0x91e2e58906848b)) (q (w 0x13ec83f869f1ce1 0x1ccc3ec88a3119e 0x41a4343840f00c6 0x233a031c5eb0b2a) (w 0x13ee39987d920fe 0x170c394804d0145 0x1eac00b80610a02 0x167c6b487bf09da)))) (q (q (q (w 0x7241ee84fb0b3a 0x20d40b98223136a 0x18c0118027042e 0x17ac2ca9069081e) (w 0x2282026c8f1212a 0x13417180638e66 0x19041238907110e 0x367c752404d82d6)) (q (w 0x134846875e8147 0x5ac32084dd19b6 0x2f3c4d688a0848f 0x9fc72483bf121e) (w 0x1a7c1b1803f0f32 0x13ee3af89f30ec6 0x22d22e1cb411f4d 0x253c06c837120be))) (q (q (w 0x3a45e689731196 0x344463787990b86 0x1d8c27d869f11fe 0x16ac2d3875f13e6) (w 0x1342079095048e 0x5ac32084dd19b6 0x13ee2b88c76848f 0x31de46785cb979a)) (q (w 0x2f3c5f388a30146 0x1d8c1b18d1118de 0x35a60168f20979f 0x2f3a6b6c33b1799) (w 0x190448789f3081e 0x35a4026824702d6 0x1340b5875f0d3e 0x35a663c8bcc979f))))) (q (q (q (q (w 0x39c64f98bcd0ec5 0x31bc84a89f3150d 0x23d4790cd111576 0x103c3758bcf11fe) (w 0x221c123804d0c82 0x1d6466d89ba848f 0x1a1c2bc878d09ba 0x3a9459f8f28979f)) (q (w 0x3a943ec88ce9e53 0x18127a0c9bb0e66 0x20e426483e508e2 0x171c2e281190f7e) (w 0x15443c78c448993 0x1a1c3758f410992 0x1d8c1b189f30bd6 0x13642c1848c988b))) (q (q (w 0x31127a0c68708ae 0x3d04207875f0d6e 0x3e9e2a1832c988b 0x25ec46582030e26) (w 0x26ec39987590fb2 0x3d043438c450f1e 0x91c5e786870172 0x91e026816b0c82)) (q (w 0x16ac2d383a90ebd 0xea63cc84dd1a32 0x1d8c3a58e491475 0xea4333870b0df2) (w 0x2a1a1d4c7991a32 0x30d4340868304a6 0x2aec527875f0ec6 0x1bac1d48921076a)))) (q (q (q (w 0xea649988f7081e 0x317401f8d4d11a1 0x22942d585a70662 0x1e3439990690eb2) (w 0x234237cc6870af2 0xd8c39987d91e52 0x2e47a086f90ec6 0x91c44683a90d0e)) (q (w 0x1360b58641009a 0x3a6c1018fa70cc1 0x260c8458eca848f 0xea62ca8d9f048e) (w 0x3e22123ceb3048d 0x3b2c1428203185e 0x3acc2ca83a9048e 0x1d841b18ea4848f))) (q (q (w 0x91e75982470d3e 0x233c6378b390aa9 0x1cd43ec8f5f1136 0x35a407943a98ec2) (w 0x48c01b881906e6 0x243c6378d11093e 0xea43ae860f1506 0x3c942989095048e)) (q (w 0x19040b5804d0b2a 0x3e72123c8870bd6 0x3a6c76589af0e6a 0x3c9412386670d16) (w 0x19040b5804d0b2a 0xfb42be848c848f 0xdce344845709b2 0x1341b98247120d)))))) (q (q (q (q (q (w 0x37fa123c64102d6 0x117c2a2801d0152 0x36b47ee865d086e 0x406c28b85ab1d56) (w 0x137428c85751e4a 0xc9a054c0b90c82 0x3a6c3a682030662 0x3acc75243a98aa2)) (q (w 0x155237cc8cf0aab 0x3c847af481986e6 0x1d8c1b186f91032 0x1f643758373081e) (w 0x13412380a90e6a 0x206237cc64102d6 0x220440cc76306c6 0x2a437c87350fb2))) (q (q (w 0x19040b5804d048e 0x1f6440c88d08df3 0x13405486f90e6a 0x2a6123864102d6) (w 0x91e28c814d0bd1 0x220237cc0d920b9 0x17ac37c889b19aa 0x1cd43ec8e9b0cce)) (q (w 0x206437c88d09033 0x3a6c12387350fb2 0x1a2c38387091682 0x5ac02683730152) (w 0x13602687310c82 0xfa054ce9b1d95 0x91e1bb816b86f2 0xfa026c04d1219)))) (q (q (q (w 0x5fc11f43739a9a 0xd3414182030df3 0x206626d8d34869b 0x8fc6df817b001d) (w 0x54238841a9477 0x28ee7598a3a950f 0x2064101828312d6 0x31166ad8eca979f)) (q (w 0x2e42ca804d179e 0x11ee0bd847a979f 0x28d4101802f1475 0xc251dc1e10506) (w 0x3642a74c5d9e3a 0x34fc6a6816c98df 0x115c3314d1988be 0xcb262ecc5d1a6b))) (q (q (w 0x164a6d6c0d9021e 0xfa69acdad1a6a 0x3c6d6cf4b1caa 0x43406c854f08ba) (w 0x164c22b89fe9bff 0x34d410582091bfe 0x28ec76585951a32 0x28ee0268595179e)) (q (w 0x36fa5e7cb392099 0x80c68c800f068e 0xbc23d85950152 0x28ec2ca80a90406) (w 0x115c6d0447b809a 0x23b456c88fe9477 0x15447654d359266 0x2a469a86670e92))))) (q (q (q (q (w 0x18dc23d86670d16 0x270223dc595009a 0x368601f8799028e 0x1adc18f811f01e5) (w 0x55c575875d0946 0x13fc39387e902aa 0x23642f583e31362 0x37fe49988ed11fe)) (q (w 0x8fc0fe8d3f1b41 0x37fc0bf828314f6 0x11ec10b85bf053a 0x14c402681bb0c6e) (w 0xc1c0a783c294f7 0x176c5a38dd49b43 0x377c0794e55828e 0x408c1ca8113120e))) (q (q (w 0xd8c0ee82f313a6 0xcc42df83bf0786 0xa0c2a887990e9a 0x77629882831caa) (w 0x141c342806b150d 0x2fec594884d0f56 0x5bc27684eb0f4a 0x17ac1f189b109fe)) (q (w 0x24cc47688ff115a 0x154453d81dd109b 0x13431b81bb0dd6 0x77610b847b0c8a) (w 0x29ee0bd8201047d 0x37401f8b47200d 0x1792543c5492036 0x34fc38086c51c9e)))) (q (q (q (w 0x28d43cc800f185e 0x7742ca8a870b2a 0x2a1e53d800e83bb 0xd5e007835714f5) (w 0x3747d581fd0a25 0xbc0bf83570a92 0x78451a804d0506 0x3f640d0901486af)) (q (w 0xcc43a6902d12b6 0x8046178a7b0d3e 0x34447ea45138506 0x3d5c483906f116a) (w 0x3747d58cb1119a 0x3c2a480c31c4a 0x28d401583570a26 0x774487804d03c2))) (q (q (w 0x3eaa0eec47b0b2a 0x409c1abcb47200e 0x144e0178575146a 0x2f3e44d8bcf11a1) (w 0x3aae4678a8f1145 0x2a3c19d904d1149 0x3aac2ce859f179e 0x3aae3a687490d02)) (q (w 0x144c10b85510e6a 0x7762ca847b03ba 0x1bfc1e081d502cd 0x4bc092817b0402) (w 0xbc071800f149a 0x152451a82830056 0x75406e835683ab 0x11ec02681dd0a92))))))) (q (q (q (q (q (q (w 0x29b45c541d58b2a 0x243a0eec45f07aa 0x1e644e041d583aa 0x144e3628fdc86af) (w 0x20647ee8a4d1d01 0x29b669f8a350172 0x177c2f2814b0a59 0x29b437f87010297)) (q (w 0x20640188637001e 0x16546ad8a350172 0x20646ad803120da 0x3aa237fc0b90b2a) (w 0x232c1f1850701ee 0x3caa536c6811192 0x1c0c3b0854f06c6 0x115c7918b6b0d3e))) (q (q (w 0x347714b6b8062 0xbfc6fa89b09d03 0x238c47a85eb07c6 0x41344834df59242) (w 0xcec6fa859d0b3e 0xcc4114868114da 0xa742a8874d0e92 0x18dc23d81d50dfe)) (q (w 0x29b43a64df5809a 0x232c81688d115b2 0x32e43dd4a6d9192 0x5e43f487ef1dc7) (w 0x54c51989b10d06 0x3c2f58d1107c6 0x54e49088e311ea 0x144e69f8513007d)))) (q (q (q (w 0x3c5b58e7b9cf6 0x40ec740874d0662 0x35c7644b6b8b2a 0x2dac764c5490a8e) (w 0x165402686ff1bea 0x3a37fc1d508f6 0xc483685951cf6 0x2e42ca88191ab6)) (q (w 0x8a47554b6b9d02 0x2ab26fac74d0e92 0x24840a9828d2102 0x319c51f41538a62) (w 0x227c6ef87bf155b 0x31e42b3856b11ee 0x144c08981530b3a 0x15448168ec9001e))) (q (q (w 0x6ec37f8b6b1bea 0x3a042ca804d0c6e 0x3a0a9c47b03aa 0xc406980d70a26) (w 0x3a6c7f6854708ae 0x3a45f845139d02 0x20646ff803108ee 0x191437585310b7e)) (q (w 0x24cc2f589b1044e 0x317a37fc8ff11da 0xc7c18c87b901de 0x55c575875d0d6e) (w 0x1c9c27687e902aa 0x2eec65c8bf08fd3 0x24a42ce859f0fd2 0x191437585310dfe))))) (q (q (q (q (w 0x34d411383e311b2 0x23b449985eb1362 0x212434246ff91fe 0x21343948bfb08ee) (w 0xa743f4c28d02de 0x26c469a82270dfe 0x23b447f88d90bd6 0x1bac28981531266)) (q (w 0x165402686370376 0x75405c847b0c8a 0x52e6ad814a82a7 0x159c2b5904d11ed) (w 0x23d20eac59d0b3e 0x3fac0ea892115b2 0x29b43a587490672 0x339481641d58dfe))) (q (q (w 0x52c0ea8d350e92 0x52e074859507ea 0x167c2b58c67179d 0x41f4467889b0b3a) (w 0x25da0eac7350e92 0x3c01f89af033e 0x19642f281d51266 0x34c06b80fd08ba)) (q (w 0x3a6c7f68547146a 0x13431b81bb0296 0x1c1c333847b0b2a 0x1a245a0868b0e12) (w 0x54699414b82a6 0x54e4b987ad1076 0x32ac6148c371971 0x23e20eac24f02aa)))) (q (q (q (w 0x239223dc8f70f3e 0x24243368a330f3e 0x19c40ea447b88f6 0x35244d883e31492) (w 0x23fc69a8a5914be 0x11ec499893b11da 0x52c564804d0c6e 0x1ac442188e483ab)) (q (w 0x13d42ca8e430d5a 0x234a23dc6371212 0x132289c8a7066e 0x7560ea814b08f6) (w 0x32dc33882190c0d 0x194c0ad819906d2 0x1f0c3e987eb0fe6 0x127c61483f90246))) (q (q (w 0x296452f8d49049e 0x24ec4768f8b08f7 0x6ec29881d51266 0x52c564804d0c6e) (w 0x80c6df8a868297 0xd36345834c83ab 0x292a0a5c14b1219 0x1bfe28384ff00da)) (q (w 0x13267f584c911c5 0xd8c051802d1e45 0xd343af87630d3e 0x2f9a051c14b009a) (w 0xd3646e88e3142e 0xeea383c4db19b5 0xa1c17f8799135a 0x1c1c3b183630e13)))))) (q (q (q (q (q (w 0x13431b834d0f3f 0xd362f5829d0296 0x1e7e0a5879f0099 0x28cc3418be718ed) (w 0x20663b18d110bd6 0x232c421cc691ad1 0x34443b1881911ea 0x52c1a689f30f3e)) (q (w 0x1c221a6c0a3053a 0x12f43a6479f8e0e 0xdb43cf83b51242 0x1d7c3b1836304a6) (w 0x239447b88d118d2 0x52c0268637069a 0x2fe4342434d8146 0x31c43cf87f91252))) (q (q (w 0x26c4113876306c6 0x34d446c85eb13e6 0xd3449988ed11fe 0x13431b86eb0146) (w 0x1552051c6450296 0xa94281434d86c6 0x28fc5fd8729076b 0x1d8a25ecdbb02de)) (q (w 0x23721a6c707069a 0x2f9c45144c98992 0x26c45198227097a 0x23c468885eb07c6) (w 0xd346ef89f30992 0x13262f586370dd6 0x21244278bfb1dc5 0x5bc42684770d0a)))) (q (q (q (w 0x22b41f189b102ee 0x132447688ff1a6a 0x18dc0dd86eb0bd6 0x1c8c6e444c98c8a) (w 0x125c554479f94aa 0x28fc42986b90942 0x1d7c3b182530f3e 0x24cc4528c671b76)) (q (w 0x39c224bc8e511ee 0x22746888c691b76 0x226a40cc8c911ba 0x1d8c34184bd0b96) (w 0xf8c4d88d111466 0x3f6a25ec5eb13e6 0x3e407882b102de 0x1d8c6388bcd0fa6))) (q (q (w 0xcdc6888a8f18d2 0x232c44f85cb851a 0x191440c89f3097a 0x26c411387e8897b) (w 0x23fc69a88d9115a 0x125c2f584bd11da 0x28c24b84c90c8a 0x13431b81bb0dd6)) (q (w 0xfa051c6450296 0x8e426a81e5034a 0x53c01885c3003e 0xf041dd814d028e) (w 0xa1c31b87070f32 0x32fc5a0449785e6 0xd3225ecb9717b6 0x1c44795434d8296))))) (q (q (q (q (w 0x3a1c24686610646 0xa1c2aa868908ae 0xd8c1d484bd0993 0x18dc3af87630d3e) (w 0xd34051814b009a 0x3642c0854c8753 0x132225ec45f03ba 0x3c0708cbb1d36)) (q (w 0x1d8c34f83631742 0x17ac11684bd0ebe 0x52c02683a91266 0x226a1a6c34d0146) (w 0x172c46643a9a04a 0x27cc39a84970752 0xd8c3af869f0c8a 0x125c80943a98ec6))) (q (q (w 0x125c7ef44bd86c6 0x28c02684bd0752 0x1d8c1b1875f0d3e 0x228a1d4c34d0296) (w 0x233224bc8cf0b96 0x1d8c68884971086 0x241c39a890f13e6 0x28c322814b0752)) (q (w 0x2a7448440a3869a 0x52c0519034869b 0xd4c14181d48147 0x52e3438d1920fe) (w 0x378c30484750d09 0xf3461b89e902aa 0x1ccc44e828d0e52 0x1ea44a7882d10a2)))) (q (q (q (w 0x17ac3a286eb0d6e 0xd4e10b859f0b3a 0xea64dd82f31425 0x1d844ad83631166) (w 0x23242c1897b06a6 0xa341288c4086a7 0x1ea441683cc84a3 0x1d741b5860f092f)) (q (w 0x2274146872904a2 0x16742cf83530e66 0x1bac47188dd1192 0x17ac0a586870c8a) (w 0xcc473142518b2a 0x5a4393831b063e 0xf8c4d8811f09fe 0xd4e46788f501e6))) (q (q (w 0x5bc20d80a100dd 0x30dc01284c11bae 0x13fc283868509da 0x17ac1f189b11466) (w 0x105426086848143 0x13cc1ec83f90c0a 0x1ccc44f828d0e52 0x284465800f0082)) (q (w 0x1ea44a787d110a2 0x1d1437585310f72 0x25ec10b85510bd6 0x1adc61783530b3e) (w 0x14c434f875d0946 0x15442f586870c8a 0x22d21a9c97b0506 0xd8c465895b0752)))))))) (q (q (q (q (q (q (q (w 0x13fc0aa8d1e8753 0x127c1d483e31362 0x183c5758123049e 0x16140ee83530ec2) (w 0x17ac0a585510b06 0x299a0aac2510b2a 0x2820eec03f04fa 0x29340ee40a1980e)) (q (w 0x1a1c2a48a350d3e 0x151c22b845d09be 0x49401f41dd8b2a 0x1b1425ec5e506a7) (w 0xc411789790e02 0x1d6469f85490202 0x1a1c2bc878d0e0e 0x2e431b8154845f))) (q (q (w 0x5562ca822f0d0e 0x5dc3e387f90141 0x228448289b11852 0x2bac39983a9049e) (w 0x94422b87610c1e 0x1bac0a5854703ba 0x17ac2ca86450e8a 0x233414688a08143)) (q (w 0x18dc0aa80a08297 0x1cc44838595045e 0x3d9c69f84de8143 0x28c050804c82ab) (w 0x160c34381548143 0x1d7c34f857912f6 0x197423c89ba82ab 0x1e3c143875914ce)))) (q (q (q (w 0x18dc0aa875f0d3e 0x284051804d0d0e 0x1d7423d89088143 0x6ec29888df1f76) (w 0x13431b80a11592 0x13648380a1069a 0x28617f817f03c9 0xefa051cc030e51)) (q (w 0x1d620aaceb306ee 0xc9a0eec69306ba 0x1b14724422f83f6 0x97c194425184fe) (w 0xea673980d9069b 0x309a23dc2470651 0xa643ce44c1826e 0xf7427b87290536))) (q (q (w 0x13ce3448a3a8993 0x1e72026c04d1221 0xfea2e1cbfb1e06 0x6345f489e90942) (w 0x1a1602480708b97 0xd2c1bb8f2b0651 0x242c208890e8e03 0x23ec20888fe8e0f)) (q (w 0x15dc26b85de8e23 0x1ee602687068f1b 0x1ca4127815d1b55 0x67c77a47c78ec2) (w 0x1ee63dc89068fd3 0x41c23fcc4111249 0x206601b8b9d100a 0x15c468284c9147d))))) (q (q (q (q (w 0x13263a58749044a 0xa842398cdd18b1 0x5dc3a58749067e 0x132462c4843915e) (w 0x1d2411280fb08e6 0x14c414e84c98e96 0x1e2c2df86770bd6 0x24d40268943139e)) (q (w 0x273c42187b91292 0x24d42f585310f16 0x1ee44a189490cee 0x2402421c5bf009a) (w 0x250c4a48c010e6a 0xa846be48499256 0x20fc054484d8e96 0x273c0bb884c909f))) (q (q (w 0x22bc33b840f0f16 0x210c495863b1092 0x250c4a489350bd6 0x10323c5c7b9009a) (w 0x363a3dcc44f08a6 0x1ccc3c548439ef6 0x1a9411689da9093 0x1bbc25d884d8bd6)) (q (w 0x1c9c28048518d4a 0x36cc788803e92ef 0x148478585a70b56 0x6c2bc8791029e) (w 0x1344854979860e 0x12ac586866093b7 0x62470e84e303ca 0x1a3c14089e7109a)))) (q (q (q (w 0x6c424858312f6 0x18ec3c58979060e 0x21364ed804d0c7a 0x387421b83f713d9) (w 0x25e400d80b91522 0x13431e863b0f16 0x2142426c84d13b6 0x18ec00d884d0cce)) (q (w 0x21364ed804d0c7a 0xb3a428c4cd1c61 0x3d4c45b83630126 0x3c6df88cd12b6) (w 0x794586896b059f 0x25ec347828114f6 0x2c341674a4b860e 0xc1c1408a7b03ca))) (q (q (w 0x3ca46a842cf8d4a 0x79413d83a50dce 0x99c1dc4a4d830a 0x59c32f81db0dce) (w 0x1d9412788188dcf 0x1bc42ca84bf0cf6 0x34c13585490dea 0x2c3410381e50226)) (q (w 0x3a40a48a4d0dce 0x6ec48282cf0062 0x279c0c486a5060e 0x372c7cd8d3d0eb2) (w 0x1a9457a89ae859f 0x62452582ce8dcf 0x372a167c6a513ce 0x199c16789bb0b06)))))) (q (q (q (q (q (w 0x10bc4f381890dce 0x6c424884d0866 0x18ec3c58979060e 0xb3e4ed804d0c7a) (w 0x279c0c48dcf0dcd 0x18f431d83070036 0xb3e16789db009a 0x2a8c0b48af7047d)) (q (w 0x1104529442f8502 0x241a219cd8f14d6 0x80c46a42cf859e 0x5a44b2823f1486) (w 0x28f439380a30a0e 0x21d447d82e500d6 0x80c6df46e79152 0x23ec61c86e69033))) (q (q (w 0xa040ea46e79152 0x256c24b87c683ab 0x228c44d859f191a 0x25ac0ea4497893e) (w 0x30ac62141d58406 0x167c03582e5191a 0x125c482886b119a 0x23c40ea875f093e)) (q (w 0x1b9c35289e713da 0x15e410b89bb0502 0x15442bf858312f6 0x18ec207863d0376) (w 0xb3c424878b009a 0x38ac01f41d58bd6 0x159428346e79376 0xcd43d289650f6e)))) (q (q (q (w 0x13ac276816f02ee 0xa3439480a3055a 0x23ec46a82e500d6 0x1f1e4548875124a) (w 0x26ec75283790dcd 0x125c3af46e79a7a 0x1a946ce88cc892f 0x10dc0eb86e70f8e)) (q (w 0x1e44271840d0a56 0x1cc43ac8f9b1a7a 0x2e40ea85eb1376 0x18f43c58849059e) (w 0x372a373c04d0c76 0x754373845710a2 0x75605c804d0c76 0x28fc00c813f0149))) (q (q (w 0x30dc5fd83e50f5a 0x1ac51e8d650a0e 0x15e447b82171242 0xb942a8857f12f6) (w 0x75448346e790e2 0x22a421788a683ab 0x323c41383cc885f 0x1ac51e8d65186e)) (q (w 0xb94844484d85ca 0x3482428c875126e 0x30e46f183dd0492 0x29144cf8a9d1a92) (w 0x279c42688730cd2 0x23c4428824993da 0x39d4758842f109b 0x27b424b89e6885f))))) (q (q (q (q (w 0x31c4236881e892f 0x26e43778ddd0792 0x19a41468a4518fe 0x92447a88f91196) (w 0x6ec21787c7092e 0x25ec2bc89071cea 0x18f42a8857f0b06 0x21243c5863b081e)) (q (w 0x1340ea8ac9059e 0x22a421988a6885f 0x39d442888fa892f 0x207e3c887588f8f) (w 0x21cc47c8fa911a5 0x207c198834b0866 0x39d439884970f8e 0x93c7fb83da90a3))) (q (q (w 0x411c67685c10b3e 0x1ac6b28e75191e 0x248c47c82e50492 0x10cc4f38e7510e6) (w 0x125c48587311cea 0x92673a840f10a2 0x92449784331259 0x7545648e75085e)) (q (w 0x21243c5804d0c76 0x1fac61441d5859e 0x35246768d091916 0x363c37889ed0862) (w 0x229c44f8b291492 0x213473a88a91146 0x1b9c45242499cea 0x15e43478ac90492)))) (q (q (q (w 0x14c42a8857f12f6 0x31f21edc6670376 0xf9410f842f8926 0x376437886ef13da) (w 0x227a1f2c5eb0c0e 0x103c2df83e50e62 0x87c6f187ec87cb 0x181c3788c1f13ce)) (q (w 0x22a462683e51146 0x11b421743e58bd6 0x376437789ed02ee 0xfea217c6a5135e) (w 0x12fc01483c5105a 0x1bbc59589ed02ee 0x1a9421789af1bb2 0x3a41f289db0d1f))) (q (q (w 0x75433381bb12c6 0x18ec207878b1092 0x1f1a1f2c04d0c7a 0x20f2373c5eb0e62) (w 0x90c24984c7100e 0x1bc437789ed13ce 0x8e2178023004a 0x199c0dd85bf0dce)) (q (w 0xf6c1f28e75092e 0xb3c31e840f03aa 0x13431d878b1092 0x170454e88f8885f) (w 0x8c37782490ad2 0x39d42f581bb0d1e 0x643d888228493 0x19c1e280a507ce))))))) (q (q (q (q (q (q (w 0x37644f682e5027e 0x8c219802510e6 0x242c12484f50d1e 0xf9473a8497085e) (w 0xf6c33381bb0a62 0x1e2c42482cf03aa 0x13431e863b081e 0x181200cc90d120e)) (q (w 0x8e2f589af12ca 0x3424026c8311009 0x6600c891083ab 0x140a124c6790dfd) (w 0x35941578bfb0c06 0x1bc2167c679147e 0xf6e3538aeb0486 0x1dca1f2c075001d))) (q (q (w 0x38f2217c3850b66 0x117c1f844339cce 0xe345d0800e87e3 0x125e18383c08927) (w 0x1dba347c14d0bc9 0x1e2e36786e78722 0x19423d8cf551275 0x7c4417864d1a16)) (q (w 0x3ec1128327147e 0x19b46de84730662 0x194651c86e1148e 0x23c44828e91121d) (w 0x1f1e3c38ad08dc3 0x34fa403c37b1a71 0xe1421948499682 0x1e1c82080190f0e)))) (q (q (q (w 0x117442744338032 0x213e16e88b6909b 0x11f42a74851910e 0x35e06b899092d7) (w 0x3a25ec4bd0a91 0x19724bcc38f1e96 0x264622e80190dae 0x21544edc48b0a8d)) (q (w 0x6436b845d1322 0x3d8428b49918866 0x292e2ba89bd0a32 0x339419e8d7d119d) (w 0x3d744878a4d8e96 0x103c39a88a1128e 0x2292529ca4b1ed6 0x294a52fcce50e6a))) (q (q (w 0x294e01d8ac90702 0x3d6418d836712a5 0x24cc46c893b118a 0xcc439487490792) (w 0x251c21b81df047e 0x10439a850b042a 0x25f41408dc10012 0x3a6c0618e2501c6)) (q (w 0x151c2a785510b02 0x1a7c25584b50962 0x18f400c8a530eee 0x123c01e803b0c76) (w 0x1a5405c8f6b1592 0x1d221b3c4331322 0x142e7b5890f2076 0x1e241b384331322))))) (q (q (q (q (w 0x389c3a443678032 0xee417f900c8b03 0x1d34198854f024a 0x5a44e7900a92a7) (w 0x254c32d823f0e6a 0x1d341988e9b0502 0xfc2a88a930aa2 0x40524a9c7770db2)) (q (w 0x196c007803115da 0x340c06e80d308ae 0xfc4a98a350a92 0x196e3bb869f0db2) (w 0x297a4a9c2810771 0x196c49788d10cee 0x10cc31e83671cbe 0x397c3bb465b8032))) (q (q (w 0x196e32d890e9323 0x1d22529c12f0eed 0x264400c4a5f8aa2 0x1dda536c3671323) (w 0x3dac52f4a7b870a 0x3d745269076950f 0x110439a8a27128e 0x1b8c1328a870a8e)) (q (w 0x18f4536869f1c16 0x2b241b3863b081e 0x2936219865b1ed6 0x124410e89a71a11) (w 0x25f432586ef183e 0x13d420785310aa2 0x24a449d89411ed6 0x24cc49d86a11086)))) (q (q (q (w 0x2b2431d8a4d1282 0x1dda4bec4330cb6 0x292c01c812f0dc6 0x1a5405c897d137a) (w 0x10cc31d80190cb6 0x40f44fd465b86ce 0x5f415c497d925e 0x40b42c049a785fe)) (q (w 0x132407d8b9c8b03 0x33946ec83db0dde 0x17ac33b89cf0e96 0x16041e88b3b18c6) (w 0x14c44be803f0226 0x6453686d90d3e 0x243c21983670cb6 0x2cec42187b08993))) (q (q (w 0x1a7c7b587490aa2 0x132432d83671322 0x13413743678866 0x124468481f3009b) (w 0x192c32686ef0de2 0x1a841ed8f331492 0x24cc46c893b11fe 0x2b247b583671282)) (q (w 0x18f40dd85310992 0x2fa1b3c65b0866 0x37021edc1290266 0xd9a264c03f012a) (w 0x151a1b3c0190f12 0x1b5c2588f6b14be 0x1dc43b682671c1e 0xd9e00c843306ce)))))) (q (q (q (q (q (w 0x243a2c0c45d10a9 0xe043bb436786ce 0x210e22e883e8cb7 0x362a4c8c5f316f5) (w 0x1e2450c4a4b8f12 0xec01c86e2949b 0x29b62f588a494bf 0x62548c4732125)) (q (w 0x1dc2568c367154e 0x1b5c36c877d1c1e 0x2bb61b3801915a2 0x2c22c80e30a9d) (w 0x1a844854af58076 0x242c6c78af7920e 0x2dae55188d49657 0x12440fa81d504dd))) (q (q (w 0x193437886ef08ce 0x2b24484890b0c96 0x2424551890a83ab 0x2410a823f02d2) (w 0x382c13384b11c5a 0x23340ea86670ee2 0x85c52f869f0a62 0x25ec797835d0502)) (q (w 0x1dc20eac77d0376 0x2dee2a384b11c16 0x64568877d03aa 0x10cc31e8aed06ce) (w 0x15e43bd8b7a83ab 0x12c4231436799de 0x2b463c4876c8ef7 0x2bb62a38e8b0a9d)))) (q (q (q (w 0x26b2217ca5f085d 0x1ab44774b7b89b6 0x1d044884b9791ce 0x23c43368a328e83) (w 0x2b2446f890f1212 0x2e760ea86330e5a 0x3cda5e7cfd11195 0xb6c5f94be787c6)) (q (w 0x1cbc0ea4be986d2 0x18d446687d917e7 0x2fe60ea8b9d1416 0x21aa601c161001d) (w 0x2fa644388b717d2 0x2164049857b0109 0x53c29180bf0182 0xbdc31986350042))) (q (q (w 0x307e1708a7e90b3 0x21ac450828d066e 0x309e31a8859110e 0x179c6d98133206d) (w 0xc2c0a78523017e 0x1e4c31986350042 0x18d46138be91853 0x2fe446681d50e5e)) (q (w 0x216642c8c2897d3 0x243c0ea872d17d1 0x7545ce8a0b1222 0x1e0c7084a0b920e) (w 0x237c55888f0973b 0x3d8c46d4be99216 0x115c2bb854691b7 0x309e208891097f3))))) (q (q (q (q (w 0x292c01f4c299216 0x24041f188ee9497 0x30be7e389ae91df 0x212a620c48b0d39) (w 0x282c5f44c5f85aa 0x2a244434be9921e 0x19dc31c88a118ef 0x2fa448781d51216)) (q (w 0x7543968bf31416 0xb5417088629417 0x1cac505890697d3 0x2c3c05b41d583aa) (w 0x29fe19b8a7e9417 0xf0a5f9c4830e41 0x2fca084c10f0212 0x4242c94bf38916))) (q (q (w 0x3fc041410997e6 0x2a3c466405780ae 0x20e81d8e33121e 0x3fe70d8e21087d) (w 0x24a449087f91255 0xf0c11d85dc8ff3 0x7bc0b08e99030a 0x221a2eec28703da)) (q (w 0x31f64358c1f983e 0x17747198337051a 0x148c28f801f0e5e 0x20c0ea87930e86) (w 0x32ae1708d62991f 0x221a647cc8f1199 0x251c46688a114fe 0xb4c17b83030612)))) (q (q (q (w 0x2ac45114303991e 0x288e2df890b11e2 0xe0c1cf84ab1495 0x242c61387810eda) (w 0xc0c0ea8a230e86 0x1d0a041c0830f2e 0xc0e3cb85230616 0x2402041c083120d)) (q (w 0x20c487439f8e22 0x148c18687428107 0x1e061f188c88e23 0x288e3908b5509bd) (w 0x1a62041c72b0105 0x1147ed469988fe 0x1a9c0c986109497 0x29fe1838e028327))) (q (q (w 0x364a558c23d1b29 0x119c6844c27824a 0x32fe01e8e7e991f 0xc5a66dc4b3080d) (w 0x1e3c0ee431788ce 0x119e1798f1083bb 0xc8266ec5af1d81 0xa347f24321826e)) (q (w 0x28614080a099df 0x395a249c6d90925 0x17541284d038f32 0x64e2fb819284a3) (w 0x3922660c7951981 0x1e6472c45d58baa 0x342e01c8f909a13 0x38fa68cc3771f5d))))))))) (q (q (q (q (q (q (q (q (w 0x9ec3804d21961a 0x34d60708dac8e03 0xb3a2eec7990bb9 0xd3c6d442cf8cf6) (w 0x34e62748ecc869f 0x1322690cd210309 0x1acc3da44c99c32 0x19ec0bb89ae8d67)) (q (w 0x34f603685008f6b 0x2eec3da8973180e 0x1b42b485009a7f 0x27c626c89f09a93) (w 0x138a6a8c0831219 0x30e40114d63890a 0x4d40958b049ad3 0x6c31c8ba30b76))) (q (q (w 0x3ecc4874b058a4a 0x149462a4d7d8e56 0x236c46c4d8b8616 0x1c7c56d871891b7) (w 0x2424567803e95b7 0x16ec09b8b209b27 0x1e54184828716ae 0x18cc26e8a109b2b)) (q (w 0x17746af4a118f26 0x199c63b45dd8612 0x284628f8a111abe 0x284400f85dd183d) (w 0xa3414e803f10d6 0x18d463e4a11866e 0x284619b828d1422 0x21413f837d0215)))) (q (q (q (w 0x30405f8093007e 0x362c31a80211b66 0xc0c0a7830b0a46 0x746d7410b8f2e) (w 0x147c26e8d5f183f 0xa740858a1098fb 0x16ac2d385a91852 0x42c3198c7c9423)) (q (w 0x35f4508890e8217 0x241c466872b1aa2 0x2bce1848af29423 0x1122614ca111219) (w 0x38ca224cd8f1492 0x95c0dc4c299852 0x243263ec1ef03d6 0x148c6d94c299852))) (q (q (w 0x35f65a08dd49aa3 0x212622e8c6f1091 0x1d7c1b1869f1741 0x1b6434b4c6f8ec6) (w 0x7846204697871a 0x24b434b803e9b3b 0x124c22f86648d2f 0x5b2249c6d90412)) (q (w 0x16cc4bc8da988be 0x37c82a89798072 0x124c0708d269b5b 0x349e1c78dac8927) (w 0x4fc2e34dad807e 0xe3c3b8413f8ad2 0x5c40e44dbf8b66 0x5e3d58a3f002e))))) (q (q (q (q (w 0xcaa0b8ccbb041d 0x31044c54dc18a86 0xe7c47b498b8d3a 0x37262498dac873f) (w 0x1b1636282091e3d 0x372e03a809100b5 0x37c19684f31b3d 0x1b1478f86c3007e)) (q (w 0x3e3c00744f38416 0x399c6df803e8d8b 0x34023bfcead0efe 0x34a45a386351b2a) (w 0xbc3448a3b1e46 0xbdc1648555005a 0x28ee39b8c2906ea 0x152434580df06e5))) (q (q (w 0x365408488491d96 0x1e5414386350612 0x1cac38343738e56 0x28a680c911120e) (w 0xdcc443817505aa 0x30a451d88b70516 0x241c2f588f10e6e 0x359461b42d59a02)) (q (w 0x3a444844373929e 0x243c47882d51477 0xb5671989050e56 0x40ec4878a971b25) (w 0x1cac6df890b0b62 0x1e0c1bd877f0ee2 0xb5639b8c2905aa 0xfd23bfcdc10e25)))) (q (q (q (w 0x8f44c54d018912 0x22fc33488c09b27 0x153c71a85489b3f 0x25f64be89329b7f) (w 0x10f421d848109c5 0x97413183269b83 0x1d2c33687b09b9f 0xf8c53b4ddd8e9a)) (q (w 0xcb253bc8ff11da 0x311c499434d869a 0x37d60d281ec988f 0x11f44a54dff84fa) (w 0xe406f816d041e 0xb5c5424e038076 0xb4015869c9c17 0x38661bd87709c23))) (q (q (w 0x36a2041cabd0105 0x3a6d4c0390076 0x36a406f8f4b20aa 0x21c420888749c63) (w 0x37e61458df89c6b 0x354271ecebf1221 0xf026a8c30b029e 0x23420f1c63f03c6)) (q (w 0x7ec362463f91b6 0x3e3a362c983040a 0x8bc01848db9ab6 0x38fe11d8184845f) (w 0x18d42ee8711003d 0x2f7c44145dd8f26 0x2f9c47288b311ce 0x16ac7184bdf9222)))))) (q (q (q (q (q (w 0xffc13c8b4497cf 0x17cc3264b4589a2 0x30be61789329c93 0x30bc6f5cebf1bd5) (w 0x3c5a2803e985f 0x2c340188f3104ee 0x395e12a8326968b 0x147c5798303183d)) (q (w 0x3efc7b54e598f2e 0x3b2a617cc2f0cce 0x1c4272fc02f0aee 0xb2a31ac7930c6a) (w 0x2392388ccaf1ab2 0x78c0604b97972e 0xc0c0a7852310b2 0x1cbc6578711161e))) (q (q (w 0xbdc1ba82d50f2e 0xf040a78d5883c7 0x216612e8257065e 0x14843c68eb30779) (w 0x1e5c38881e3029e 0x3f8c17b837505aa 0xbdc4f282c910b2 0x78e16a879706ea)) (q (w 0x1cac39785dd1c79 0x37ac53b471185aa 0x2166397872b0e22 0x23c2587ce5f0aa9) (w 0x35340b54bdf97be 0x2124622868b161e 0x1c4453b885917be 0x78c397872b05aa)))) (q (q (q (w 0x163c34a8b448e23 0x2c3c19380df01b2 0x163e7598caf1e96 0x13442ef8c2f1ab5) (w 0x163c1bc8377007e 0x147c5798cc10f1a 0x1e5c397872b0e22 0x34ec5ef458f85aa)) (q (w 0x38f42ee8a77007e 0x1c467ad872f0e56 0x16ac388810b1c79 0xb540f1858f0b4e) (w 0x38cc508872f0e56 0x16a4041410b8e6e 0x1882041c10b05aa 0x1872085c61f096a))) (q (q (w 0x3a0f1c4b1095a 0x18722c7c407133a 0x1dfa388c6211b4a 0x25ec2c289630406) (w 0x3d2239bc5831d62 0x1dfe30f81ad02ca 0x23e23c6cc3b1255 0x1b9468d48498d46)) (q (w 0x25ee36a803e90b3 0x25ec5d0499d96ce 0x18bc0d3862092f7 0x187413286e49423) (w 0x38c48274a778c42 0xec13c8546961f 0x30cc4734b45807a 0x2d4c39b8d9c9743))))) (q (q (q (q (w 0x1b142168f8e97bf 0x242c6c78908885b 0x30740178d210d3e 0x10b400784630e5e) (w 0x110406f9067007e 0x260c04185470a92 0x1b1618481ec885b 0x18bc7598db50c49)) (q (w 0x78c22784ad14ca 0x3772617c03d0962 0x151a61dcf870662 0x10b45a2800f185e) (w 0x2c3a216c0831306 0x10b4041872b1b3a 0x242451c8f86968b 0x1d244874c2f955e))) (q (q (w 0x1d9a6a6c5511a77 0x10b45a28db58e56 0x25562028954968b 0x37ae041800f1c36) (w 0x3a3a61dcc3b155d 0x120c61d8e638806 0x1cac58381a31d66 0xeea738c00d1442)) (q (w 0x35dc1858e738e72 0x18b41448c3b07de 0x37ac738810b0c5e 0x2d1401d803d17be) (w 0x1cac7a5842d03c2 0x3644df43ef8106 0x3d2c5878b41001e 0x1c441e9800e885b)))) (q (q (q (w 0x26fe2a3854901be 0x100413f86cb15b5 0x7847018711007e 0x189c216800f137e) (w 0x1e543958f4b0106 0x2c3e06f8cae885b 0x10b45158b45807e 0x1c5a216c0830c4e)) (q (w 0x2c1c3ca8eb313b6 0x187420284a7001e 0x10b4364810b03c6 0x1cac7a580830c4e) (w 0x99c37243ef87de 0x27744d2861e885b 0x91c1f74bdf8e22 0x25ae4b58a609877))) (q (q (w 0x2d4c22e8d9d0a8d 0x3846f54a618106 0x32be61d872b0a9e 0x12c40f184ad1a35) (w 0xfbc0418375195e 0x2992657cc3b007a 0x374a532c4b1095a 0x151c2a781e1064a)) (q (w 0x1b4c4d043258e5e 0x15447318c2e9343 0x42c0f181a30a8e 0x346e70d8e210106) (w 0xc9430c86170971 0x192a192c0830c5e 0x2cec3d885ed0d46 0x2abc1928441185e))))))) (q (q (q (q (q (q (w 0x29847b58d1b0c5a 0x32bc61d80831c42 0x2682192c3ef0e56 0x324c443461788ba) (w 0x26861bc8bde8c33 0x1d0c1968a0b0a51 0x1c7c1d1839d072e 0x8404e872f0f2a)) (q (w 0x68c0d781651db6 0x1b240858a150c3a 0x345158c3b0076 0x189c1f78caf0012) (w 0x260a192c083064a 0x21521cbc0e112d6 0x3c22f803f0daa 0xfbe5ef8f4b073b))) (q (q (w 0x397c1f7837917cd 0xfbe192872b0106 0x21c39c85230bcd 0x2f9c0078d350252) (w 0x1cbc39580391b52 0x21524b5cc450056 0x337a505c00f08be 0x260c40c803f1562)) (q (w 0x3114270896b073a 0x18b4192872b1cbe 0x25ea1cec08307de 0xe744d083ef9c62) (w 0xfba40cc0830e56 0x20c1ce872b06f2 0x20643168407133a 0x20c1ce8009001a)))) (q (q (q (w 0x23a435188e6873b 0x3acc58e818287df 0x2f7c34a879704ee 0x15dc6ad816d0072) (w 0xe5c00789bf07a6 0x1cac0418a770e5e 0xcaa40cc39d064a 0x356c42c81fb079e)) (q (w 0x1a542a7854907a6 0x18bc39781830e56 0x37c82f8397001e 0xbc13b8347007e) (w 0xe5c0c1800f11b6 0x206434a862f0e5e 0xc94395839d0106 0x1d0c215801e84ef))) (q (q (w 0xc0c0c3830903da 0x96c19382390f2e 0x1cbc53b8bdf0efe 0xfc0d68205183a) (w 0x20660068dbf01be 0x346242ccdbd1741 0x1ce439f81870472 0xfc60e88190c5e)) (q (w 0x20c3978dbf01be 0x9dc0068325073a 0x80c345865e830f 0x9de35f8c450473) (w 0xe40fd8bdf064d 0x287457c439d8c4e 0xa141ce803f06f2 0x26fc46d85771d66))))) (q (q (q (q (w 0x1e4c3138397001e 0x20c192818704ee 0xfc06f8dbe872f 0xe5c0068a2b073b) (w 0x20c0c3862704ee 0x356c2a34187864a 0x1174369884304ef 0x1ce60ba8882872f)) (q (w 0x2bcc00e473f87c6 0xc0c3cb851f087a 0x151c2528e4c9033 0x212642488fa894b) (w 0x3dac0f18d4d0a8d 0x20c0c3872b072e 0x32ac47448db864a 0x36d24b5c8751122))) (q (q (w 0x20c1928187072e 0x61c19288db094a 0x1c5c11b8276872f 0x1b2426a81e30e3e) (w 0x61c1cb86270f26 0x187a0c3c3250106 0x187a192c25d04c2 0xcba1cbc25b04ae)) (q (w 0x364c1a6417182e2 0x1b5410486650a8a 0x12dc30e44a599be 0x2dbc48748db8966) (w 0x252a4bdc3270662 0x24424cec54508a6 0x165448589a198f6 0x129401f49bf830e)))) (q (q (q (w 0x2876041872b0b4e 0x39ca515c8db0b75 0x262c1ba82f70646 0x210c0d98665139a) (w 0x418c25784b716a6 0xfc39584a50c5e 0x1cac50e8a2b094a 0x27360418187137e)) (q (w 0x12944e68617007d 0x26fc39581870106 0x185e115820e894b 0x19724e6c2f71c95) (w 0x32ec22b898b1d6a 0x26fc39585950aaa 0x61c252813701be 0x2c8c2e98154894b))) (q (q (w 0x3f84365827f143e 0x236c3ca85bb11b6 0x20c0c384a50c4e 0x174e01c81708aab) (w 0x16542e98eb50efd 0x37c09b862711b6 0x20c2528555030e 0x1afc82a8d1c8ba7)) (q (w 0x37c01c89cd0ba6 0x12943138d95026e 0x61c2aa85ab0106 0x1b6c202861c830f) (w 0x15561c68e76894b 0xfc20386dd171d 0x3adc7db45d3801a 0x20c3c1837b157a)))))) (q (q (q (q (q (w 0x16cc55e46cb830e 0x2bd2365c1870d96 0x1dfe2a785470206 0x2b924dfc6d50cc9) (w 0xbec73c8621134a 0x1c424e6c62f0352 0x3bba50ec1e307a6 0x1c4217dc1a905f6)) (q (w 0x1b545f24a2b880e 0x2af62d889de94c3 0x9d60fe827504d1 0x21324bcc03b12f1) (w 0xfc572c5b10dae 0xb424bcc9790926 0x32f46e04af59ab2 0x2c761e9861c95f3))) (q (q (w 0x5b256acad5007d 0x16cc51544a5894a 0x2d944584b8f8b62 0x252c0fd8e9696cb) (w 0xdec74d857d0a82 0x2e86759832683f7 0x3a5c50e8325091a 0x13942d98695171e)) (q (w 0x1cc40fd837b0b52 0x24e4336894483f7 0x1b1c3c38ad4971f 0x7ee2d885b303f6) (w 0x2d12555c1431555 0x7ec56286db0aaa 0x3e4c38841fb86f6 0x2b560fd85b10b66)))) (q (q (q (w 0x15547e68bdb0949 0x2dca0fdc1fb15aa 0x129674d857d0a82 0x3acc13d8c150061) (w 0x3646c48695091a 0x13947fc83d30a9a 0x12940fd86430dba 0x129639685a9071a)) (q (w 0x69c25284070c49 0x1cb432185b10dba 0x3a8a252ce9703f6 0x1cb432184a51f2e) (w 0x2c3a252c5b103f6 0x15544aa803f071e 0x1b6c1ce4541894a 0x12942aa8541158a))) (q (q (w 0x2f6c5348694873b 0x12940fd839d0172 0xe741908d7e873b 0x15064aa803e894b) (w 0x7ec1ce84a5100d 0x21347b78b0083f7 0x7ec36884931d2e 0x84c1c18fb483f7)) (q (w 0x38c6bd802b01fa 0x101c1e9800b0a9a 0x16cc2e986431ff2 0x7ec39686dd0b62) (w 0xe7633486ee81fb 0x16c42d980fd007d 0x24a454088ec81fb 0x15fc7b587491282))))) (q (q (q (q (w 0x165407e84a58aa2 0x3dd446740fd8b52 0x234c7178b6a900f 0x70420c484d99ca) (w 0x21f452d84c51546 0x201c426889d114e 0x3dac79e8f6b1e7e 0x1cd430f8731034e)) (q (w 0x1c4474b83f71346 0x16a42d985b103f6 0x317c45540fd81fa 0x251444988d71186) (w 0x10663c38d868383 0x330c07140fd81fa 0x3a5a455c0b91e12 0xe0c73b40fd81fa))) (q (q (w 0x2556097803e91af 0x192a4d1cabd0ee2 0x29a67b58bdd0bda 0x12b405b81d70c49) (w 0x3d8428b803f0a5e 0xe141d083a71e36 0x29a434f87770cb6 0x7ec46b87311346)) (q (w 0x11042a4872d0c86 0xe8607e854717b6 0x14be4a08d8f1275 0xe8446b87891345) (w 0x1d9a1d0c0fd0a92 0xe861d087678afe 0x25044948a5d11d9 0x2b0c1d049a38e92)))) (q (q (q (w 0x4bc5ef43a181fa 0x2b562a381e30a92 0x1ddc34f86c714d1 0x151c220873115aa) (w 0x3cea587c3a101fa 0x85411f81691eca 0x1a5471680090e6a 0xe6c1d2803f03c6)) (q (w 0x1ddc3b688d7070a 0x3f40fd876d0f0e 0x15fc74d85510742 0x3dac4d1439b961e) (w 0x15441cd869f0d8e 0x416a1cdcb0f0afe 0x3f41cd857515aa 0x3ce438840fd8742))) (q (q (w 0x117c3f18a0a8737 0xe6c20387310016 0x211c74b81fb0e5a 0x16cc2e980fd0da2) (w 0x7ee74b84190b62 0x25842a488d712a9 0x235c707439b9602 0x1b445808e9b1086)) (q (w 0x7ec1cdc39b0743 0x3746df40fd81fa 0x22b466a889483f7 0x114c7598328874b) (w 0x388a2e9c3d50a8a 0x384246800f1d66 0x1d2c1d247118a8a 0x97458681e70fc7)))))))) (q (q (q (q (q (q (w 0xcbc19883af0756 0x102c2e98711069a 0x18ec56484e50b62 0x1a547b5873501fa) (w 0x3a5c39687310b52 0xf5c3988f5c8817 0x3f4564876f0816 0x984398897a8817)) (q (w 0xc8420585b10dc6 0x16a42ca84a501fa 0x233483e890e8643 0x1cd43988f6b0817) (w 0x407c1e043218642 0x3dc419344a5877a 0x3f9a272c03f040a 0xd3407083290a8a))) (q (q (w 0x16c42d984e5071a 0x1e1c13f8ada8ba7 0x18ee219803f0d9e 0x16cc2d880fd0e5a) (w 0x29a2190c3210b52 0x151c22087770d3e 0xc8439883830eea 0xfc22790588e23)) (q (w 0x36406f8279001e 0x243a13cc37b1306 0x3dac5348b2519ca 0x9e42208735119a) (w 0x151c2a487110e62 0x1dc213cc0fd0642 0x3b443b6497b8f0e 0xc842a4897b025e)))) (q (q (q (w 0x9e613c87110f0e 0x9e43b3837b12f5 0x3eb448747118642 0x15fc3888551119a) (w 0x2a4c51149a384f2 0x268c3c38285121e 0x7542be8e9b0aa2 0x15fc38880fd0642)) (q (w 0x12ec538427984f2 0xa0c0bf81ee8e23 0x9e639a82788507 0x38624d1ca5f14a5) (w 0x19cc62c4a0b8f12 0x35d467281c3044e 0x3d9445082d9066e 0x3d92511c90f119a))) (q (q (w 0x3394113867d203a 0x229c16c83371aea 0x233445b8a23126e 0x14c45058735121e) (w 0x293439885bf09ea 0x3262505c2790642 0xe144bd4a238a36 0x2b444bdc6cd007e)) (q (w 0x9e41908a0b0eea 0xfa13cc72d121a 0x16cc2d883218926 0x242c47e88a09417) (w 0x282c398890f119a 0x23f44644a5384f2 0x294a534c8e9113a 0x16cc2d8863b0e6a))))) (q (q (q (q (w 0x18ee39685a901fa 0x294e36c83830eed 0x25e2538c63b04f2 0x1cc41bd834715fa) (w 0x2a631d82790152 0x15f420484e716a1 0x3f44b0845d0efe 0xfa07ec63b04f2)) (q (w 0x3f431d8a7114f6 0x131455b40fd8152 0x29a434f89051216 0x2a439880fd121e) (w 0x1b0455c40a98e6a 0x2a613c863b0152 0x2584807863b15a2 0x3f6054857504f2))) (q (q (w 0x3f401c87890979 0x25842a3845709c2 0x18ec05482790aea 0x3f43608d2481fb) (w 0x2a631d82790152 0x3a07eca53007d 0x39a213ccdb709ca 0x1a844b786f1043e)) (q (w 0xd1e3988694843f 0x2672204c63103cd 0x100431283d504ba 0x1c943f144bd87d6) (w 0x216c28b805d055a 0x13865d5825d1ed6 0x138445385ed0fc5 0xcc41d58adf0812)))) (q (q (q (w 0x27d41a6825d04aa 0x348460e800f01c2 0x10267b5802f07da 0x10242318eb304f1) (w 0x2a4396876f097a 0x1cc41c685b30b62 0xeac1d88db284f3 0xc9c0f88b9a8813)) (q (w 0x10265648f6b0812 0x2ac0c48613120d 0x145c0408ac90812 0xb41fb84210846) (w 0x3dca204c3ed091a 0x33a479e83a5164e 0x3c19883230356 0x38420483d50ba6))) (q (q (w 0xd1c2d985b10a8a 0x9e456487311ed6 0x2a41f6876f0e5a 0x3861c6802f1a42) (w 0x1de03b851d0a2d 0xab41458b6f1189 0x2c9c45641ab96ea 0x6aa191c8a71152)) (q (w 0xc8c164809b129a 0x81412e800f00ee 0x174c19783310756 0x3842a684530f72) (w 0x1cc42d980a907da 0x26e1c6876f04f2 0x26c75983a9045d 0x16c401f8735071a)))))) (q (q (q (q (w 0x18f46cc409b8b66 0x3cec77c88ac81c3 0xce419e889a8357 0x2dbc403856d0f6e) (w 0x207441081ab1eca 0x3d7439483c907ce 0x6c31e41ab9ed6 0x8165c08435086e)) (q (w 0x3cf479f884d1141 0x187c13cc631045f 0xc8e3988f6b035a 0x1474229800f040a) (w 0x419479f43479c3a 0x189412b825d047e 0x6c0c1863d1e7a 0x341e98435086e))) (q (q (w 0x1a541a384630062 0x387428e87311ed6 0x147428b8efb00fa 0x26c2d880a90e5a) (w 0xc8c59589088307 0x15342208453001e 0xf52191c02d16f2 0x10a430f43478802)) (q (w 0x3c5b381ad0753 0x3bec28b83470813 0xf4c7fc822e8843 0x16c4054842108c6) (w 0x8be3988f6b0b66 0xa2246cffd1265 0x242445086df067e 0x201c2b583e71046)))) (q (q (q (w 0xf244878f6516de 0x8bc5648f5d0e52 0x103c27a89470646 0x26c3988f6b0152) (w 0x21344b788a6845f 0x2b2479e83a5091a 0xb447f48189034a 0x60c5b4822f0722)) (q (w 0x60e3988f6b0136 0x22ac0078a291f49 0x2a40c183d707d6 0x60e398809b0b66) (w 0x11b47b285c51251 0x6ae7ae81ab08e6 0x145a117c9471862 0x16945b6861f0852))) (q (q (w 0x8bc1c88fe90362 0xc8e398840f09ea 0xf2646c8bc51159 0x35640708e1d0a99) (w 0x2a439682d11bc2 0x18444268b24897b 0xf2425e8189034a 0x1c9c4a38391091a)) (q (w 0xc8c5648b810356 0x2a420784f500ee 0x1cc47b5809b0b2a 0x60c020800b0012) (w 0x357 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def yy_delta1 : List (Nat × Nat) := [(3,0xcc8108044012),(11,0x184026012007003501800a4038018),(12,0xfe07c03a41cc0db),(17,0xd806702a80d4038012),(20,0xcc813005801c),(27,0xca813805c01e),(38,0x14b01880b8058028),(41,0xb605501d80d402c013),(43,0x6a026c130095),(49,2072628),(59,0x1b80d50648310132093),(65,0x7c83981b60d4),(69,0xfe03801b80c803e019),(71,0xe005401fc076035),(77,0x1fe0f007703a81be0dc06d8354176079),(80,0xb505682a414c088),(81,0xc405501c00d4064024),(84,0x7f836c1aa0c8),(85,0xbe05b8298132095),(92,0x7603a41b60c5),(100,0x7e83841ba0bd),(107,0x36c1960ae0560278136093),(112,0xf807803981a00c90630310150098),(117,0x6e036c19409f),(121,0xc005f02d013805c01e),(126,0xff075837819c09e),(127,0x1f80f007403801bc0db06c0350192088),(132,0x10007e03c41d00e006e83501700b0),(133,0x74039c19e0a6),(140,8523096095),(141,0x11a02d0070036017),(144,0x7f01c00dc06401f),(158,0x3881840a202e0160084038019),(159,0x6102f015403a019),(165,12483723315),(169,0x70030013009204401600a0038018),(170,0x2000cc05d82c015e0a0),(175,0x12a036818c05c02b),(177,11476992165),(181,0x6702fc1760ae),(182,0x1bc0db06703281760ae),(184,0x1d40be05d82b814409a),(193,0xff07803b81d40e006f83701b60d505a02bc124079),(195,0xfe07c836c1a80bb),(201,62129319567395),(213,0xff07803b81d40e006f83701b60d506202d015e079),(219,0x1d40bc05d82b014409a),(224,0x3f01f00ba05b02d0150078),(225,0x5d01d80e006a01d),(227,0xf20490148098048019),(234,0xe907303781b60ba),(238,0x7e83c41b80ad),(240,0xfc07003741a80ad),(241,0x74039c19e0cb),(253,0x3a81bc0db067030813e093),(255,0x2000f10708378192099),(258,0x1f00f0073037c1b00d00648310184099),(259,0xeb06702ac14609e),(262,0x1d80eb06502e81580a2),(264,0xdc06d832817e09f),(270,0x14402a012c090045),(271,0x9201c40d806b03380dc068025),(278,0xe9073036c18a062),(279,0x3f01e00ea07002e816c0b402f0150090012),(281,0xf005882b81500a5),(284,0xf107703ac1760ad),(290,0x7f01c00bc052024),(291,13825990843),(292,0x3881b40b805502200d4058022),(294,92367097372725),(296,0x1e20eb070837c15e0a1),(314,0x3b81d60be05782b41520a6),(315,0xe106f036c1940ac),(316,0xfc07803a81d20e706482e816806c),(321,0x3c41d00b805a82b4152088),(331,53881774465043),(340,0x4c00e206e030812405c028),(359,0x3881b40aa03801a80c8038014),(362,0xf907303801b60d4),(375,0xe705f02dc16a0a9),(381,0xf9074039c16e0a9),(385,0x7c83a01c2099),(386,0x1aa0c905a82a4140099),(395,0x14a02f8168096045),(400,0x1fe0eb06d833817609e),(402,0x74039c15e0ab),(419,0xe706503241880c3),(422,0x5e02ec15e09a),(423,0x5d82dc16a09d),(424,0xfd05f02ec16a09a),(425,0x6702b814209b),(427,0x1e20e105e02d41520a0),(434,0x18802700fc076037),(435,0x7f83f41e00ea07303841bc0db),(441,0x2a814c09c03801a80b803c014),(452,0x6702fc1760b7),(457,0xff06702fc16e0ae),(459,0x74039c1620af),(461,0x1fe0eb07383781b60d5),(462,62129789821008),(463,0x1fc0fc07803981a8054),(464,0x3fc1d60e706f03741b60d5),(466,0x1f80b405401f00d8062),(468,0x1dc0e706c832418e0a6),(474,0xaa05202200d4066025),(485,0x5f02dc16a0a6),(486,0x14602f814c090047),(487,0x1d80bf05e02bc15a0a4),(488,16107151452),(493,0x1b00bf05c027c132088),(495,0x5c02a814809a049),(498,0xc205a8288132095),(503,0x1e00ea06401fc0de048),(504,0xec07583701b60c3),(516,0xee073836419c0c906102bc13c092),(517,0x7e02e816806c),(520,69827377897575),(524,0x7f83c41ce0af),(528,0xee07383701b60d506703281920c405d02bc13c092),(531,0xe006d03500fa05d),(534,0x1fc0f007783a819c0bf),(535,0x4001fe0f007503981b609f),(536,0xf007503980fe05e),(537,0xf807883a41cc0db),(545,0x1ac0b604b0160088038012),(548,0xa501c40dc06b02d015409c042),(550,0x1dc0de067833418c0c3),(563,0x10005b82bc1520a0),(573,0x6702f017609a),(582,0x1f80f007302e8168066),(585,0xff075836c1760af),(586,62129655504975),(587,0x2000be05802a4140099),(590,0x7f03801a80cc05e02e016c0a401e),(594,0x8003f017c0ba05c02d014009c),(596,0x2000f1076037c19e0b0),(606,0xff07803981c00dc06d835418c0c405f02dc14c098),(608,0x10006f82f016009f),(612,0x3a419c0be05b82d4152099),(626,0x1fe0ce05e02ec14609e),(633,0x1e20eb06d82ec16a0a3),(637,68725181472797),(638,0x1740aa04501c00d4064024),(644,0xdb06702ec15c09b),(645,0xfc07803a81c00d4),(649,0x1d40ba05a01f40d403d),(663,0x1f80f007501f00dc04a),(665,0x1fc0ba05b01f00f0076032),(668,0x2f017607f03081700b6052),(671,0x6e83501900c5),(672,0x1ce0db062030c15c09e),(682,0xff07383781760af),(684,0xbe05c02dc15e0a3),(704,0x3f01e00ee075836c19e0cc),(710,0xfc07003741b40d4),(711,0x3e41ce0ce0640308152092),(722,0xee073831816e0af),(730,0x7f03801be0da),(732,0xfe070037c19c0af),(737,0x30a06202a8108076022),(741,0x28c0670240108052023),(743,0x7803a80fa05c),(746,0x3c41dc0eb070837c1600a1),(748,69826572410959),(750,0x1f20f107083201680a9),(766,0x7d02e01540a4032),(779,0xea05882b81560a2),(780,0x7502a00e2035),(794,0xf90788384152099),(799,0x1fc0fc078039817403a),(804,0x4a80de06301700b0056022),(808,0x39817c0bb03e81ac0c405a),(809,0xa501b80d606202d013808402a),(813,0x7f83b81bc0b7),(834,0x2280540298070030015),(839,0x2000e106f03701a009d),(842,0x7e03c01da0ea),(843,0x3fc1cc0ce05d82780d4066),(844,0xf007683a81960ac),(857,0x1fc0fa06f035818406a01e),(866,0x1f20e805802a414c088),(869,0x7c836c1a80bb),(879,7181082669),(880,0x7e03801a806b),(883,0x10007f83b816e0af),(889,53332622811168),(892,0x3b01780b505802b41540a9),(895,0x1700aa04c02200d4058022),(896,0x2000fd07002ec15e0a9),(899,0x7e03c00fe067),(900,0x1e20e106602f816a0a9),(904,0x1e20ec07402c00de051),(905,0xec07583281760ad),(923,0x1fa0eb06e836c17c0bb),(924,0xc8054012006a025),(926,0x7e03c01d405c),(927,0x1900a802a811406a025),(928,0x7f03a80de067),(939,14832672962),(947,0xf007503741b60d5),(954,0x7f83c41bc0af),(957,0xef07503301960c2),(960,0xc805d015408a03a),(965,0x10007f83c416e0af),(966,0x1fc0f007503800de060),(974,0xc28108044012),(975,68725181620297),(976,0xc48108044012),(977,0xf107583a01ce0a6),(978,0xc68108044012),(979,0xc8813005801c),(980,0xcc813805c01e),(983,3318025),(984,0x1f80ea07003500d405d),(985,0x16809c04c025810805801c),(986,62129319616557),(987,0xc6013005801c),(988,0xe606d83341960c7),(989,0xca813005801c),(990,3186967),(991,0xc2813805c01e),(992,0x10005f02e013a09b),(993,0xc6013805c01e),(994,3186987),(995,17114734767),(996,0x1e20be05e02d41520a0),(998,3219749),(999,3252501),(1001,3219755),(1003,3252503),(1004,0xfe07002d015003b),(1005,3219739),(1008,0x74833018e0c5),(1010,0x76811006a029),(1011,3318049),(1012,0x1700af0548290146088),(1013,3219787),(1014,0x13006802c014009404401c),(1016,0x1c20d805b8264128088),(1017,3252519),(1019,3219805),(1020,0x1fc0fc07803981c0060),(1027,0x1c00ba05a01f40d8060),(1033,3219773),(1034,0xf804c01e80e805801c),(1035,0x9c03f01d00d805c01e),(1036,0x1f20e807083401920c6),(1037,0x7e82ec16e09a),(1039,0xfd07603841b80bc),(1040,3252549),(1042,3187015),(1044,3252551),(1045,3318087),(1047,3187019),(1048,3318091),(1050,59380540481577),(1055,0x7703ac1940ad),(1056,0xeb06d83181880c3),(1057,0xee075836c19e0ad),(1058,0x185027012008e042),(1059,0x1dc0eb06f83741b60d5),(1060,0x1e00ea06a01fc0de054),(1061,0x7d01d80e006a029),(1063,0x5b01e4072029),(1064,0x5b02a00f2039),(1065,3187055),(1066,0x1f80f007703ac1980ca),(1068,0x1d40c803e81b00aa024),(1069,0x3e01e00ee07383641500a6),(1070,0xee07603ac1620ad),(1083,69825901322319),(1131,0x7f839c1bc0af),(1133,0x74039c1be0cf),(1136,0xda06401680aa045),(1143,0xfe06a03200fc045),(1150,68727060521013),(1187,0x5d02d8168033),(1189,0xcc05f02ec15409a),(1191,0xc4013805c01e),(1192,0x9c042017008803c012),(1193,0x17c0bc05c02b41520a0),(1194,0x6702fc15c09b),(1195,0x1b60cf0648310144092),(1196,0xe006a03200c0045),(1197,69826370822199),(1198,0x5f02ec16a09a),(1199,0xf805401e006a025),(1200,0xff07583701b60cf),(1201,0x7e83b41d609c),(1202,0xaa04501a8094038012),(1203,0x980420160088038012),(1204,0x15409804201a80b0044015),(1205,0x3c01900a804c01c00aa035),(1206,0x7802a0076035),(1207,62129588461606),(1208,0x9803101700b005001c),(1209,0xc4813005801c),(1210,0x9c04c01700b003c01c),(1211,50583239548948),(1213,0xff07883bc1bc0ae),(1214,0x1f80f007303801a8066),(1215,0x1fe0ef06f82f017609a),(1216,0x5e02ec13e09a),(1217,0xde06e036c176093),(1218,0x1c00b404c01800aa015),(1219,0xff07e83c41dc0de),(1220,0xff07e83c41bc0cf),(1221,0x1f80f0076836c15809a),(1222,0x76832c15609c),(1223,60480320782378),(1224,0x7103601ac0ce04a),(1225,0x7f83e41e20de),(1226,0x77833817e09e),(1227,68726859587658),(1228,0xf1075839c1940aa),(1229,0x7883bc1ce09e),(1231,62129789820970),(1232,0x7f03a80e205e),(1233,0x3fc1e00ea073037813e09b),(1234,0x77831c17e09e),(1235,0xbc05a82a4146094),(1236,26374594578),(1237,53882177364018),(1238,13691756725),(1239,7248601124),(1240,53881774612516),(1241,0x7d01d80e006a024),(1242,6912770084),(1243,68725987041340),(1244,69826572509246),(1245,16980213949),(1246,0xe106f036c1aa09a),(1247,0xeb073832815e0aa),(1248,0x2000f105e02d41520a0),(1249,0x5f02dc16a096),(1250,69825498669118),(1251,0x7f82ec16a09a),(1252,0x10007f83c41ce0be),(1253,0x2000f105f02e01520a0),(1254,0xf907382dc15209e),(1255,68727060881444),(1256,0x95813005801c),(1257,8523472958),(1258,0x7e83c41da09c),(1259,8523489359),(1260,0x3081780b804e0170078038018),(1261,0xed06f036c19a0ca),(1262,0x6702fc14e09e),(1263,0x10007f839c1bc0cf),(1264,0xff05e02ec16e09a),(1265,0xee074039c16e0a9),(1266,0x5d82e016e096),(1267,69826572509222),(1268,6912786470),(1269,7382818886),(1270,69826572509254),(1271,0x7f82dc16a096),(1272,0x4001fa0f107403341920b0),(1273,69825901346895),(1274,0xdb05f02ec154093),(1275,0x710308154092008),(1276,0x3801b80d4048014),(1277,8389533788),(1278,0xf205502200f006a019),(1279,0x1bc0db06503081760a2),(1280,0x710308178092020),(1281,0x7d01f00ec06a01a),(1282,0x17c0bc05c02bc1520a0),(1283,0x2000f105f02d41520a0),(1284,0x7003500fa05d),(1285,0xff075837c1b60bb),(1286,0x1ce0c603f80ec070037),(1287,0x1c20d8054826412c088),(1288,0xf9073831815e0a9),(1289,0x1fa0f105f02f01700a9),(1290,0x1dc0e8073832415c09e),(1291,68726054101069),(1292,0x8003fc1bc0b7),(1293,0x2000f1074033c1960b0),(1294,0xe8073832c18609e),(1295,0x4001e20e807383401600af),(1296,0x6e835018a0c2),(1297,0x2000e106f03701aa099),(1298,0xed07503841ba0ac),(1299,0x5f02dc1520a6),(1300,0xee074039c15e0a3),(1301,0x1d00e7067032018409e),(1302,0x1d00e705b82c0152088),(1303,14228742341),(1304,0x1fc0e006a03300f805c01e),(1305,59380205264969),(1306,0xeb06f03701b60c3),(1307,0x2000ff05c02dc1600a0),(1308,8389484636),(1309,0x7501f40c2055),(1310,0x5c02a814806a019),(1311,0xc2013005801c),(1312,0x7f83c41dc0b7),(1313,0x3b01c00d403a019),(1314,7584178244),(1315,8389484604),(1316,7181344845),(1317,0x12a03500f0076032016008802a013),(1318,0x7f83841bc0b7),(1319,68726725288021),(1320,68726658138172),(1321,0x7f83ac1bc0af),(1322,68726054035529),(1323,0x2000bc05b82d41600a0),(1324,69826169856038),(1325,0x710360184092030),(1326,0x7103701b00c2049),(1327,0xf007783a81cc09f),(1328,0xeb074039c15e0a9),(1329,7248633892),(1330,0xe7067832c16e0a3),(1331,0x1fa0f107703b01a00b0),(1333,69826572542046),(1334,0x7302d00c6034),(1335,0xbd01c00d4064024),(1337,50583239802953),(1338,0x3801a80c8052014),(1339,0x3f81e00ea074039c19c0c6),(1340,0x3c01c00d4052014),(1342,60480052191267),(1343,0x1d00c905802a4148099),(1344,0x7103081780b8049),(1345,0x6e033818806e029),(1346,0xaa03801a80c8048019),(1347,0xfc07803a81ba07d),(1348,59380540547113),(1349,62129588461638),(1350,69826572509278),(1351,68725651234869),(1352,6577430605),(1353,15905824860),(1354,0x7e03a80f8063),(1355,68727060914268),(1356,0x7f83f41bc0b7),(1357,69825297080375),(1358,69826169856094),(1359,0x2000f1076034016006f),(1360,0x9c02e0108078038018),(1361,7584178212),(1362,16040583295),(1363,0x7f83f41dc0de),(1364,46734613487686),(1365,0x17c0bc05802a413e099),(1366,0x18403e813006a01c),(1367,0x3f81f80f0075035019007e),(1368,15906611389),(1369,0x10007f83ac1ce0de),(1370,0x7f83f41bc0be),(1371,68727060938832),(1372,0x7f83c41dc0de),(1373,68725987065885),(1374,0x10007f839c1b60cf),(1375,62128984006692),(1376,0x3c01d80e006a024),(1377,0x7f83c41ce0de),(1378,0x7f83b81bc0bb),(1379,0x7503381960c5),(1380,15705358435),(1381,0x7783a81960c5),(1382,50583642480713),(1383,0x8003fc1d60af),(1385,0x4001fe0f1074034015e0a9),(1387,0x10007f83c41760af),(1388,59380540809289),(1389,0x8003c41dc0e807003381900b0),(1390,0x5c02dc13e099),(1392,0x7e83841ba0ac),(1393,0x7f01e00ec06e01a),(1394,0x1fe0eb06d835419e0bb),(1395,0x28806c02a0130090024),(1396,0x98813805c01e),(1397,7382818854),(1398,0xde06d8328174097),(1399,0x1e20ee07403841920b0),(1400,0xf006a01f40da054),(1401,0x10007c83601920a9),(1402,0xbe05b8298136098),(1403,0x7803980de06b),(1404,0xf007403981c00d8067032418a088),(1405,0x700284136098),(1406,0xeb05f02f01760a3),(1407,69826371133531),(1408,0xff075839c1bc0be),(1409,68726725288027),(1410,0x3f81f20e006f8324152099),(1411,0xbe05e02ec14e0a3),(1412,0x7103781b009e030),(1413,0x3241700a9050026412c094),(1414,12080996517),(1416,0xea06a01c40da054),(1417,0xeb05f02f01760af),(1418,0x2600e006e03201880b005001c),(1419,0x150098048022810805801c),(1420,0x2000e105f02f016009d),(1421,68726725288013),(1422,0xee074039c1960c3),(1423,0x2000ed06e82f81780b8),(1424,0x2000df05f02e016009f),(1425,0x2000f107703a019a0b0),(1426,0x1e00ea07302d00de034),(1427,68727060914236),(1428,59379802611780),(1429,0x7803980d604a),(1430,0xfa03801a80c803a019),(1431,69825498406943),(1432,69825498374175),(1433,0x6f01c00dc06402f),(1434,0x3601920b80548280132094),(1435,68725651185693),(1436,68725986730013),(1437,0x1f80f007003500e005d),(1438,0x7d01c00d404801d),(1439,0xfd07582f81760ad),(1440,0x7883b41d609c),(1441,0xeb06602ec15609c),(1443,0x7883bc1d609e),(1444,0x7f03e818409802e0160078038018),(1445,0x4001e20e106f037019a0a0),(1446,0x6f82f017609f),(1447,0xbe05e02ec14209f),(1449,0xec075839c1b60cf),(1450,0x2000f107603a019e0b0),(1451,0x2000f1074037c19e0b0),(1452,0x2000bc05c02c013a099),(1453,0x7c03c41c20de06e03501a00c8),(1454,12818833518),(1455,0x3b01d60db05702b414609e),(1456,0x3601920b80548280132096),(1457,12282224793),(1458,0x2e816c0b405401f4070036),(1459,0x3b81ce0ce063030813c092),(1462,0x61028812e095),(1463,0x7803a80fa03c),(1464,7248633924),(1466,0xb604c01e4072035),(1467,0xfe07501f80fa044),(1468,0xdf05d0270136092),(1469,0xf1070834417a0b5),(1470,0x1e00ea05d02d80fe05e),(1471,0x2000f105e02ec15e0a0),(1472,0x73037c18e0c2),(1473,0x6f82d8130097),(1474,0x6f833c1880c3),(1475,0xf1077039c1920c6),(1476,0xeb06f833c1740a2),(1477,0xf107703ac19409c),(1478,0x1e20ee07582ec14609c),(1479,0xfc07c03a80f006d),(1480,0x7782bc1480a3),(1481,0xe006f8284138098),(1482,0xf204901800a4048019),(1483,0x1fc0ea07303200de048),(1484,0xb605402600f2039),(1486,0x7f83e41d60de),(1487,0xaa03c01a80c8052019),(1488,0x6602f81760aa),(1489,0x1d00df06c033c192088),(1490,0x1f00e006d01f40f005d),(1491,0x3e01d80e006e026),(1492,0x7f03801b405f),(1493,0xb605a02a00f2039),(1494,98967321780281),(1495,0x7d03c80ec06a029),(1496,0x6d01f40c205d),(1497,1884259),(1498,0x7303500c6054),(1499,0xe606a01500a4032),(1500,50583239802957),(1501,53332018872397),(1502,46734747705364),(1503,0x1f20e105c0264128088),(1504,0x3c01c00d4032013),(1505,0x6f02700f80700370190078030012),(1506,53881573171253),(1507,0x5d02b01560a7),(1508,0x8a813005801c),(1509,0x16c09804201d80b004401b),(1510,0x1fc09c04c01f80ec05801c),(1511,0x1a80ba05b01fc0a803f),(1512,0x6c03001500a204e026012005201c),(1513,0xe807383201840a6),(1514,0x7f01d80e006e016),(1515,53332421550100),(1516,0xc205b02a814806a019),(1519,0xe8073833817e09e),(1520,0x5501d80d404801d),(1521,0x10005f02f0160021),(1524,0xb604c00e406a029),(1525,53882177216562),(1526,58829979541554),(1527,0x2000f107703b01a00ad),(1528,0x1f00e006d035013005801c),(1529,0x2000f1074037419a0b0),(1530,0xc6816c0a6022),(1531,0x15009802a80d4050015),(1532,0xeb07083781b60cd),(1533,0xc281540a6022),(1534,0x6102d815406a019),(1535,0x7f038819c076037),(1536,68727060832341),(1537,0x61029c14a092),(1538,0x7901d80d405a029),(1539,0x18903081740aa02c),(1540,0x1e00e607001fc0de060),(1541,0x7f03881ac076037),(1542,0xf107583a01ce0c6),(1543,50033483989069),(1544,0xf205b02a814807603801a80c8052024),(1545,0x1e40b605501d80e006a029),(1547,0x3801b80c805e016),(1548,59378191736873),(1549,0x1e20e106e036019a0a0),(1550,0x1ce0ce05d829014609e),(1551,0x7403981b00d00670324150098),(1552,2072660),(1553,0x18802f814407e02e),(1554,0x500248110052019),(1555,0x6d0284136092),(1556,0xe606d8350174078),(1557,0x5501d80e006a01d),(1558,0x15009802c00e006002a012),(1560,1917027),(1561,59379332751396),(1562,69825498677327),(1563,0xc481540a6022),(1564,50583239565331),(1566,0x6102a813806a02e016008803c01c),(1567,0xa5813805c01e),(1568,0xfc07803b41ba0ac),(1569,0x30815409c02e0160078038014),(1571,0x1f80e603e0154092024),(1572,46734143701000),(1573,0x1fc0f007502d00de034),(1574,0x1e00e605a01fc0de034),(1575,0x7502d00c6034),(1576,68727060471853),(1577,0x7d0308154076035),(1578,0xf907883601920b8),(1579,0x2000f90738324170099),(1580,0x1800ba05a02a013005801c),(1581,0xa8813005801c),(1582,0x3b01d60db05d82d41580aa),(1584,0x1e00e606a01fc0de054),(1585,68727060521005),(1586,0x7003441960c8),(1587,8389042221),(1588,8389091373),(1589,0x18903e813007601c),(1590,0x1fc0fa06102f017007601c),(1591,0xeb05d828c0fe05e),(1592,0x18803f813807e03b),(1593,0x7d01f00ec06402d),(1594,0xa2813005801c),(1595,92366225334325),(1596,68725986779165),(1597,0x7501fc0e205e),(1598,0x7403981700b60548290144088),(1599,58830784970802),(1600,0x4c00e003801600a4048008),(1601,69826572542014),(1602,0x10007e82f00da05d),(1603,0xfa05501d80e006a019),(1604,62129588314185),(1605,69826572066863),(1606,69826572148783),(1607,0x14a02d0138096045),(1608,62129588052009),(1610,13624737991),(1611,0x55029012406a019),(1613,0x7f03e81c40b603b),(1614,0x7801f4076035),(1615,0x6a01f40ba05b),(1616,0xf005401f40da028),(1617,0x12a03500b8056025),(1618,8389402701),(1619,0x2000e105f02f0170099),(1620,0x5e02e016c0aa01a),(1621,0x5502480d4052019),(1622,5503361059),(1624,0x5b82bc152096),(1625,0xff05e02ec16e0aa),(1626,0x6c01e00e006a024),(1627,0x12a01d00b0056027),(1628,46734747664413),(1629,0x5f02ec15a09a),(1631,0xcf065830c1580ab),(1632,0x1f20f107083781a80c9),(1633,0x7e03b41d409d),(1634,0xda06a01f40d8061),(1635,0x6e036c19e09a),(1636,0xaa0450160088038012),(1637,0x10007f83ac1ce0be),(1638,0xfd07883b81d60ca),(1639,59379332751380),(1640,26106159122),(1641,0xff07e83c41c20cf),(1642,59380205002793),(1643,0x1f80ea05a02a00f806c),(1644,0x7f83c41ce0b7),(1645,0x6f832018e0c2),(1646,0x1fe0e105b827c134099),(1647,0xec075839c1760af),(1648,0x7f01c00dc06402f),(1649,0x78839c15e0a9),(1650,68726724976693),(1651,0x7f83841b60bb),(1653,0x1dc0e705f02bc1540a9),(1654,69826572460111),(1655,0x7d01d80d405401a),(1656,50583642480660),(1657,0xf205501e00d4064019),(1658,0xf007782c41580a8),(1659,0x5f02ec16a0aa),(1660,0x7e82f81760aa),(1661,15704498285),(1662,0x8003f41b806201c00d4064024),(1663,17114603679),(1664,0x7683501900c5),(1665,0x1fa0f107703b01d00e1),(1666,0x9803d01d00d005801c),(1667,7181320242),(1668,0x1fa0f107703841ba0d0),(1669,0xbe05b82bc15209b),(1670,68726725189709),(1671,0x8d01700b605202500e8038015),(1672,8389451853),(1673,68724644552745),(1674,0xde05e02d814809e01a),(1675,0x18503f81bc0d601e),(1676,0x10005e02ec1700af),(1679,0xaa05302700b804401e),(1681,0xfe06002d00f805c01e),(1683,0x3fc1f80eb06d833817609f),(1684,0x1d80eb07302a014e0a2),(1685,0x6e03381880be04f),(1686,68725584338964),(1687,68725584339004),(1688,0xa801c00c205f02e0130090020),(1689,0x5400e00600260124088008),(1691,0xff07703781760b7),(1692,0x7d02d815409401a),(1693,16912318556),(1694,0x5c02a814806a01d),(1695,0x6240e206703081540a4035),(1696,0xff07e83c41bc0be),(1697,0x10007f83b81760b7),(1698,0x4001e20ee07603a01c20cf),(1699,4899495972),(1700,0x6102a814806a01d),(1701,0xaa04901c00d4052014),(1703,0x7d02d81540a4044),(1704,0x1f20e105b0278132088),(1705,69825095778335),(1706,68725584134173),(1707,0xf1077039c16e0a9),(1708,10403119255),(1709,0x7083741b60ac),(1710,0xff07e83c417c0af),(1711,0x7c83c41b00a9),(1712,0xf907883841920b8),(1713,0xf007683801a20ce),(1714,30789882634260),(1715,0x7382ec16e0a9),(1716,0xd806702e015406a01c),(1717,0x980420148094038012),(1718,0x3f81f409c04c01f80f407602c),(1719,0x24c06601700ac050027),(1720,0x3c41ce0e10648318188088),(1721,0xff075839c18c0a6),(1722,0x7901e00dc06a024),(1724,0x2000ff07883ac1bc0be),(1726,0x3c41dc0eb070834016009c),(1728,0x1cc0ba05b02a007c038),(1729,0x10007f837818e097),(1730,0x1e20e106e03601920a0),(1731,0x8003fc1ce0af),(1732,0x7f83f41ce0af),(1733,0x7c83c4192099),(1734,0xe807383241860a6),(1735,62129789821002),(1736,0x4001e20e106f03701aa0c9),(1738,0x3f81f20f107403801be0a9),(1739,0x3f81e00ef07502fc1740b6),(1741,59928887050277),(1742,0x1f80f007683801ba0d4),(1743,0xf007502d80da036),(1744,0x2000e105e02c0152099),(1745,0xd40618270130095),(1746,0x77833814e09e),(1747,0x2000f107703b01d00a9),(1749,0x13806c02e014009c04401e),(1750,0x3fc1f80eb06d83381760ae),(1751,0x3a01cc0d80680338192088),(1752,0x1e20ee074034016006d),(1753,0x3601700b60500278132088),(1756,68726725238869),(1757,68725181423645),(1758,8389484580),(1759,0x1d40de06d833818409a),(1760,0x7803a01c00d8067032418c088),(1761,68727060783189),(1762,0x7382f816e0a9),(1763,69826572116015),(1764,0x1fe0fc075836c19c0bb),(1765,0xb504f8268132093),(1766,0xba051827813809b),(1767,0x5e02ec15e0a7),(1768,0x18403881b409801c),(1770,0x1e20ee07603841a00b0),(1771,59929893904416),(1772,7248601156),(1773,11073847394),(1774,0x1f80ea07003500fa03c),(1775,8523669551),(1776,0x7f82dc1520a6),(1777,7248076835),(1778,0x67032c1900c7),(1779,0x8003fc1dc0bb),(1780,0x7f83c41d60bb),(1782,0xd405a028c138095),(1783,0xbe05c02dc1520a3),(1784,12684599404),(1785,0xee07603ac1760a3),(1786,0x3a01700b705802bc152088),(1787,69825901371471),(1788,0x5501e00dc06a019),(1789,0xc305d027813809b),(1790,0x7f01d80e006e026),(1791,0x3c41d00b805b82bc152088),(1792,0x3c41920b805802a414c099),(1794,0x1d00e705f82e016e0a6),(1795,0x7403981b00d40670324184088),(1796,0x1fe0e106f03601a0099),(1797,0xaa03701a80c8048019),(1798,0x2000f905f02f0140099),(1799,0x7f833817e0ae),(1800,0x7e03c01da09d),(1801,0x10007f83ac16e0af),(1802,0x10007f83ac1bc0cf),(1803,0x5f02dc15e0a9),(1804,0x8003fc1bc0bb),(1805,0x1f80e006f036c1a80c5),(1806,0x7803801a20cb),(1807,0x1f80e006e83501a209c),(1808,0x3f01e00e006f036c1a80d1),(1810,0x5d0270136097),(1811,0xf005d01f40da03a),(1812,0xf005a01f40da034),(1813,0xec07582f01760af),(1814,0x1bc0db06502e813c092),(1817,2039860),(1818,0x1e00e604c01fc0fa018),(1819,0x3b817c0b705802bc1540a9),(1820,0x1d60db067032c1900c7),(1821,0xe705782a81480a3),(1822,0x7f03f01e00e6),(1823,0x7682d014a0a2),(1824,0xee074039c1be0bf),(1825,0xde06d81f40dc06b),(1826,0xee074039c16e0af),(1827,0x3a01ce0b805a82a4146088),(1828,0x6e03601ac0ce02a),(1829,0x6f82e016e09f),(1831,0x70833815c0a1),(1832,0xc2051027c132097),(1833,0x8003c41dc0e805801840bc05c),(1834,0x3c41d80eb07083741600a1),(1835,0xbe05e02ec1620af),(1836,0x3e41d00e6070834019c0c9),(1837,53881573171255),(1838,0x2000f105e02e015a0a0),(1840,15704498268),(1842,0x4001e20ec06803241600a9),(1843,0x10007f83c41b60cf),(1845,0x1e20ee07603a01c20a9),(1846,0x6e036c17e09f),(1847,0x1d40e605a01fc0de034),(1850,0xf007503980fe06f),(1852,0xf9077039c1520a6),(1854,0x1d60e106d832c15809f),(1857,0x6d03301960c7),(1858,0xbf05d02b01560a2),(1860,0xff06f02f01760af),(1862,0xfd07703ac15409c),(1865,0xed05c02d415a094),(1866,0x4001fe0ce05f02dc13c096),(1867,0x7f837c1b60ae),(1868,0x5e82d014a0a2),(1869,0x6e836c1aa0ac),(1870,0x1fe0e8073833c1920a6),(1871,0xf1073833c1920a6),(1872,0x6701c00d406402d),(1875,0x19c0aa05302700dc04e01e),(1876,0xda04c01e80e806801c),(1879,0x7603ac1940af),(1880,0x7e833017a0bb),(1881,13691756731),(1884,0x8003fc1dc0e1),(1885,15905824828),(1886,0x7503980a4032),(1887,0x7e03c01cc07f),(1889,0xea05e82e815c0ab),(1890,0x7f839c16e0a9),(1891,0x1dc0eb06502e81560a7),(1893,0x1d60de06e036c1760ac),(1895,0x7382dc152096),(1897,0x8003fc1dc09f),(1898,0x5d82dc132096),(1899,0x2f01700b505602a0144094),(1900,0x7f83bc1ce09e),(1901,0x68832018e0c2),(1902,0x1dc0e8073832416e09e),(1903,0x1c00bd05a828413c098),(1904,0xff07883bc14e09e),(1906,0xff078839c1bc0be),(1907,0x7783ac1ce09e),(1908,13825990839),(1909,16040845503),(1910,0x2000f1076034017e0af),(1911,0x1d00e705c02dc1520a6),(1912,0x5e02ec16e09a),(1913,0x17c0b805b829813e099),(1915,0x7f833817e0b7),(1917,0xdc06d8328174095),(1918,0x3a01a80d0065832418c088),(1919,0xc400a0030009),(1920,0x1780b805a82b4152094),(1922,0x1d00cd0648318186088),(1923,14630428755),(1924,0xea06e036c18a09a),(1926,0x1e20e705c02a414c088),(1927,0x2000b805b82c015e0a0),(1929,68727060840484),(1930,0x2000e106c033418a0a0),(1931,0x1e20e106f03601a0099),(1932,0xfc06682f41740b4),(1933,12215083159),(1939,0x1800ba05a02a014405801c),(1941,0x4001c00be05e02c015209b),(1942,15704399940),(1943,16108044356),(1945,0xfc07803a80f8044),(1946,7181205540),(1949,0xfc07803a80f8024),(1950,0x1e00ea05a02a00e006c),(1953,17047478334),(1954,0xfe06782fc1740b6),(1955,0xd405a02a00a8025),(1958,0x4001c20dd06882f81780b0),(1959,0x7d035818806a029),(1960,0x1a80b603c8150072029),(1962,0x1d40e006a01f40d405d),(1966,0xfc07803a80c4044),(1968,0x5d0278136095),(1972,0x7802d015003b),(1973,0x7e03c01d406d),(1974,0xc2051026812c094),(1975,0xff06702fc1760ae),(1979,0xfe07803a80fc044),(1980,14966317118),(1982,0x55029011006a019),(1983,0x1f80f007501f00ce046),(1984,0xff07783ac15c09e),(1985,0xfe07002e81680a8),(1986,0xdb06102ec14409b),(1990,68726657818665),(1994,0xba05a02a0074025),(1996,0x7802e81680a8),(1999,0x3e01740b403c00f807801a),(2000,0x1b80db05d82b813c093),(2001,0x7f03881ac0c2049),(2002,0xfc07803a81cc044),(2005,0x1d60de06e036c15c09e),(2008,0xfc07803a80fa05c),(2012,0x1e00d405d02d0150054),(2014,0x6f833817e0ae),(2016,0xea05a02a00d8044),(2017,0x1d40e605401fc0de028),(2018,0xdb06602b013e09b),(2019,0xfc05a02a00f8025),(2020,0x4001fe0f1076034019e0b0),(2021,0xde06d83341940c5),(2023,0xdb06702b8136093),(2025,0x1e20ec07383841a00af),(2027,0x1c00d406401f40ba048),(2029,0x9501a807803b01900b004401a),(2030,0x1dc0ec075833814609e),(2033,0x70837c1b60ae),(2036,0xe705f02dc15e096),(2038,0xde06d835415809a),(2039,0x78833816209e),(2040,16040058974),(2041,0x6f82e8136095),(2042,0x1e20e106e036019209f),(2045,0x1d40ba05a01f40d806a),(2047,0xfc07803981740b4055029014606e),(2048,0x1f80f007302e81680ad05502a414606e),(2049,0x3b81d80eb067030813c092),(2050,0xdb061028813e09b),(2052,0xff07603ac15e0ad),(2056,0x3601920b80548274132094),(2059,0xfc07802e816805c),(2060,0xfd07883b01b80bb),(2063,0x1f80bd05d02d016209c),(2064,0x1d60ce053029014609e),(2068,0x7d03881b80d6030),(2069,0xdc06d832813e097),(2070,0x1f80e006a02e80ba03a),(2071,0x610288136097),(2072,0x1e00ea05d02d015006a),(2073,0xf005d02d0150070),(2074,0x7503980fe05e),(2076,0xce05b82b8132097),(2077,0x7e03801a805d),(2078,0x1f80e607003500cc05d),(2079,0xe705f02e016e0af),(2081,0xfe07e03e01e00e005e02e01600a0),(2082,0x7682f81760ad),(2083,0xf007503980fe03e),(2084,0x7f03801be0af),(2085,0x1fe0e106f03701b00d0),(2086,0x1fc0ce04e02600b003c01c),(2088,0x7e03c01d4044),(2089,0x1da0eb06582f017609a),(2091,0x7582f81760ad),(2095,0x6602ec16e09a),(2096,0xb404c01e4072029),(2097,0x73837c19e0a6),(2098,0x7803a817a07d),(2101,0x7d01f00ec06a02a),(2103,0x1a80b605a01e40a8039),(2105,0xc205b8288132097),(2106,0x5b01fc0dc03b),(2108,0xf1070834415809c),(2109,0x6702e016e096),(2113,0x5e02ec16e0aa),(2114,53881573138485),(2115,0x330054026012008a042)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready1 : fits4 (runProg 6 (evenMask 217) (yy_bank0,get4 yy_bank0 0) yy_prog1).1 yy_delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank1 : Store4 := carry4 6 yy_s2438119 yy_delta1
set_option maxRecDepth 65536 in
private def yy_prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x342a191cf6b1f81 0x3c24191822f0722 0x60c02081ab07ae 0x2a420784f50e62) (w 0x171204dc09b0b2a 0x2e020c1c47308da 0x1cd404d41ab87a6 0x1d9c2d985b1007e)) (q (w 0x1a5c32889328137 0x3c6ed8b90845f 0x8bc30783f707aa 0x16cc2d8869f0a62) (w 0x151436e8ac91ed6 0x1cc4130876b065e 0x3fec297422f8136 0x323a191cf6b0c96))) (q (q (w 0x207441783230932 0x123430783c507ce 0x2b2439e8f5d08e6 0x13d4298822f0793) (w 0x2a4398869f081e 0x1392117c09b0dba 0xfb400783c91d66 0x13d4298822f07d6)) (q (w 0x1a7c2d985b1081e 0x26c36e80a90e62 0x8bc4fa83c8845f 0x1a7c20784f50a62) (w 0x1b7405487310ed6 0xfc39a809b04c2 0x1cb448685b30b62 0x2644335890e8137)))) (q (q (q (w 0xf262aa803e845f 0x2e440b4874b1e75 0xcc47598453001e 0x12c41e486e31d12) (w 0x37c3988ac51ed6 0x26c2a385491306 0xf9c422881c88db 0x12fc2618f7f078a)) (q (w 0x24cc35086ef148a 0x3dac49d89411252 0x32ea24cc749078b 0xf221c7c38f01be) (w 0x13d424c43c98db6 0xf247b58551081e 0x15fc5628e9b071e 0xe3e054809b08da))) (q (q (w 0xfa1e4c453001d 0x255c1e4803101a6 0x11b654a83228793 0x144a24cc30716c1) (w 0x1a7c2368b6f132e 0xb4071812f0eee 0x151c2a487310882 0x78a261c38f0136)) (q (w 0x34261846304f2 0x3dac2a3838f0792 0x26c2a4873111ae 0x37406b42798152) (w 0x152446b854704f2 0x390c28940d78136 0x151c220846d16de 0x4bc3bb869f0e62))))) (q (q (q (q (w 0x9e604d8549071e 0x196c31286310365 0x1dec25681e30012 0x9e42a0803f01c6) (w 0x235c06b802f0056 0x26c2a48547071e 0x8bc46a40d78152 0x3dac1e28ce511a6)) (q (w 0x2b241918b25091a 0xe3c20784f501ae 0x26c39885470882 0x187206bc7670152) (w 0x1cc456586950172 0x151c06b8ac7095a 0x35c1eb8fa50136 0x1cd406b85110e62))) (q (q (w 0x3d8206bcce70137 0x146428b80d719fe 0x16a42ba80a9137a 0x134482540d78136) (w 0x14642a380d7158e 0x2a404d85750b52 0x16cc2d883210137 0x3f7411d8e3a81af)) (q (w 0x115c0078031040e 0x145c210807d08be 0xd1a03bc51d00ee 0x18c442d407d88be) (w 0x199428b825d064a 0x6c41d4422f9df6 0x102402d8b830b4a 0x262c7ee42798a1e)))) (q (q (q (w 0x206040800f0056 0xee413481a7061d 0xe447f443218706 0x7f411e82370642) (w 0x1545c980312012 0x9e428b808100f2 0x1dc117854508ae 0x1cc42d985b10e5a)) (q (w 0x1b4474b807d01ae 0x15639a80a90136 0x3bec22f8e1d0409 0x9d203bc51d0a2e) (w 0x3c03c80310706 0x3840ef81d72042 0x38740d58437086a 0x143c77d845f08ae))) (q (q (w 0x15403b85b30b62 0x1b6439680a901ae 0x67c81040798136 0x115c007803102f6) (w 0x1f65bc854d08be 0x215434e845f2005 0x10e2040c02d0056 0x18f400e8e1d0356)) (q (w 0x2045bc807d0a9a 0x67e67288cc80fb 0x151475786670815 0x6ae04d8b8300b6) (w 0x34a20ebc1a51bc1 0x75c07084bd1ac6 0x2c5c081ab0722 0x1b6403c807d0012)))))) (q (q (q (q (q (w 0x1dc39885b30b62 0x2a404d80d700aa 0x15639a8e970e5a 0x26c74b86d9108d) (w 0x103421a405580aa 0x14746e4839b03aa 0x387404d8a3512c2 0x1de05487310a8e)) (q (w 0x26c52989610a11 0x3ffa03cc0550a92 0x1ddc0bd82010d3e 0xfc069812f0062) (w 0xe6c20680e1001e 0x115c51a896100f2 0x294c39885471c3a 0x152403b872d0136))) (q (q (w 0x3eaa03bc0a900aa 0x26c529807701ba 0x38a03bc0550a92 0x1da03cc0390926) (w 0x294c04d40778e6a 0x35e5728dac80fb 0x38601d845d1c59 0x1f406b8551202d)) (q (w 0x26c02a80770afe 0x107c51440558e6a 0x1b445b38e97001e 0x123203bc5b30b62) (w 0x3c7ee86671bb2 0x16cc2d88e970db2 0xfac03b87311416 0x26c02a83d70152)))) (q (q (q (w 0x2f7c3f08b6680ef 0x2c0436889611cda 0xfb41f5809b0742 0x3f147f6407d8152) (w 0x38657280e081af 0x8fc0b489b50919 0x38e05d83ab0766 0x2be407190010039)) (q (w 0x1ddc3b8869f0caa 0x49409681d50402 0x349c00780d71cda 0x294c2a38549007e) (w 0x1cc4288850d0a2a 0x26c03b807d01c2 0x1541f683eb07ae 0x328444a40778152))) (q (q (w 0x3f1c0ba8e2880fb 0x1f66ec860900fa 0x27745ef87e10c49 0x2e4192865e81af) (w 0xb0c5b288c48173 0x6c40e08bab128e 0x8c41348189034e 0x35c05c869d046e)) (q (w 0x1f400d8dae8173 0xf5c24685eb045a 0x14341f684e31706 0x18f460f407d8e62) (w 0x2e403e809303ae 0x21542a2805b0112 0x1b64398850d0a2a 0x16cc271803f0926))))) (q (q (q (q (w 0xfb404d872d0b62 0x1f603b80a900aa 0x294c4b08fcf0a91 0x26c03b807d0a22) (w 0x1e202ac73500aa 0x1de01c86d90102 0x1dc03cccff007d 0x26f4398857512c2)) (q (w 0x1de04d80550b52 0x258403b80dd01f9 0x1542d48575137a 0x9f471b40558136) (w 0x1f63e3805480ef 0x2ae402a40819d2e 0x26c4bd80548137 0x222a02ac08100fa))) (q (q (w 0x1f649188a31922 0x2061ee8d6b1b79 0x15420c8d890a15 0x17241988be28137) (w 0x41c1b040a98e96 0xf0475989ad047a 0x13422440b98776 0x39240de8219097e)) (q (w 0x2a8c1ce83dd0de2 0x2bdc4b78f2f0cd2 0x241c12085311216 0x23c448489050136) (w 0x12ec054404d80aa 0x2a638c871f0cce 0x1e1c13f8433121e 0x24140268d5d0d9e)))) (q (q (q (w 0x13604d83830b2a 0x13404187831b0d 0x1df4567404d80aa 0x40ec4fd890e8137) (w 0x13404d80d79216 0x2a2070c41900aa 0x242c3c3827f0866 0x241481d890f13f6)) (q (w 0x26c1c186d90b2a 0x2a6026805501c2 0x35cc332862d1c71 0x16c4131825f17be) (w 0x15404186d90b66 0x38e3178a6081c3 0x20c07087831995 0xfc02680a900aa))) (q (q (w 0x3bf2026c5b10b66 0x1b3c4c340a99c3a 0x3f63e6817881c3 0x41e026838d1569) (w 0x142a0bcc6cf0eed 0x5e4083849300aa 0x1122083c04d071a 0x2bdc595839d0922)) (q (w 0x13ac3d288331216 0xa4c53e82970e52 0x17cc57b8531116e 0x241c484805511e2) (w 0x1344668d891532 0x134070809b020e 0x26c3ba850a8137 0x134529804d00aa))))))) (q (q (q (q (q (q (w 0x3860d1810a8137 0x41e3b889df1c1d 0x5e604d804d0efa 0x1fba0bdc19715d5) (w 0xf7410f83fb1056 0x3cbc3348aa31912 0x38620cbca8b0dd6 0xa5c4b241ab8efa)) (q (w 0x65c55182d91856 0x24244838f2f119a 0xfc24788f1116e 0x1df404d86eb085e) (w 0x6ac6148ac91532 0x5e60bc8055009a 0x1dc41c28989007d 0x1343be81791216))) (q (q (w 0x33418e41798136 0x28fc3ee81f30666 0x22820cbc79d0f4a 0x6e20d5c8b705b2) (w 0x24220deca7f02c2 0x1540bc81c18dc2 0xe140268ab482f3 0x2a9a0efc09b007e)) (q (w 0x1340bc81df0dae 0x7ce0b281b283bf 0x5ea0fec7871af1 0x7f406b417b8d4e) (w 0x1540bc81df009a 0x35a04dc09b1c1e 0x1db402a81df0f0e 0x26c0bc804d0dae)))) (q (q (q (w 0x23fc4fd88fa809b 0x26e0a1849680ab 0x1dc206bc7890099 0x35c02685a90706) (w 0x1dc42bc8e6c82f3 0xfa0efc04d0b52 0x7f60ef8179157a 0x7f41b38cd3007d)) (q (w 0x77c0bc804d0b52 0x34320efc0d7121e 0xe2c3b841fd8cfa 0x19cc33a87b68403) (w 0x5e403c804c840b 0x1342d4854682f3 0x1db47338a870962 0x35c0bc81df0e8a))) (q (q (w 0x2dc20efc04d0b52 0x2063358a490102 0x866345885d0e31 0x16a406b8e1502f1) (w 0x2682026c1df009a 0x35e485804d0b2a 0x45608b81150581 0x226208bc6a31b1d)) (q (w 0x259a0bcc8b119ca 0x179a0efc04701ee 0x316210fc4ab096e 0xcfc39487b717ea) (w 0x28e45238a910542 0x36f40b786df0bda 0xa4402f82ae845b 0x50c585422f85ca))))) (q (q (q (q (w 0x4cc1ca423d8122 0x9d6005809c847f 0x1c848284279881a 0xf5c5178489041a) (w 0x5f40d081ea84fb 0xc8e0078321813a 0xa1c1b3c7331c79 0xf401c8278871b)) (q (w 0xffc19142798372 0x2d8c04981a5007e 0x7b453f816104f2 0xe36183801b071a) (w 0xe3e4d68f010061 0x10f421d81490902 0xe46183801b166a 0x9ec0f689dd0771))) (q (q (w 0x6e21cdc03d0072 0xe6c0f683b9058e 0x109c2a9891c858f 0x7b413281b8873b) (w 0x1ccc71e82870e36 0xe340be84390912 0x1ccc71e863709b2 0xe86183801b0126)) (q (w 0x18dc26c838d0871 0x1ccc1f48e3d0036 0x26b40be83a1001e 0x380453f8161058e) (w 0xc1c00d82870c6e 0x1d321b3c367015e 0x14841c6c90f084e 0xcc41b3804d0a3a)))) (q (q (q (w 0x1e1c4e043a186b6 0x11446c184b88753 0x3ec21d9cb890dae 0xecc1e2cf3b084e) (w 0x16340888031099a 0xe0401f8f1b0e66 0xef413d837b070a 0x5a44d3804d0786)) (q (w 0xece1d482b902fe 0x243c1e4c42707a1 0x1df41d4804d07d7 0x147405783a10766) (w 0xd9c1838521015a 0x2446c6800e86cf 0x28521d0ce9d007e 0xf0c1dc8769070a))) (q (q (w 0x2bc1cd83a10396 0x18c4183801b1c8e 0x3b6450a43a986ce 0x3b9458083c48767) (w 0x69c1d98385026a 0xece026863103da 0xecc13d81cb0741 0x14840b483a906b6)) (q (w 0xc1c00d8e470a3a 0xe321d0c3670c62 0xe8415c833106b6 0x2b42908307009a) (w 0x15341c6435b8a3a 0x410a1d0ca2f0662 0x42c30e81cb0d92 0xe8415c839b007e)))))) (q (q (q (q (q (w 0x3c11e80590e66 0x14941f4841d090e 0x391c057851d0a42 0xd6c31883070036) (w 0x10e21d0c0ad06ce 0xece20183a9899a 0x10041f6c1cb0c41 0x244099800f0772)) (q (w 0x2bc15c839b007e 0x18c4183801b1c8e 0x3c12204c0ad06ce 0x102e048800f0802) (w 0x10660d3827b03d9 0x18c400d83a10765 0x134c3cd43a186ce 0x1ccc1f983c30872))) (q (q (w 0x100c516809d0016 0x26b43188419007e 0xfcc1f682b887e7 0xfc20183a1135a) (w 0x2bc28e85210a4a 0x18c420c835b015a 0x2b600d830706ce 0xec204840b1359)) (q (w 0xd9c3188e47015a 0xc2056c3070036 0x1204057c9ad12a6 0x100403d843d0876) (w 0x4cc0a1800f166a 0x6c72380ad0122 0x272048c631060e 0x10f403a84ab13c6)))) (q (q (q (w 0x24401f84030722 0xc1c00d86310832 0xa041634091815a 0x2db41f489ad0062) (w 0x27413d8df4858f 0xb1c21d83ff007e 0x1ec053832116da 0x2b4183801b00ea)) (q (w 0x69413c409d8122 0x9ec53f81ed02fa 0xe4404883070036 0x1dcc71e41a5815a) (w 0xa1c1db83a304f3 0x24c39981b903da 0xffc25a83230012 0xe440d2803f1746))) (q (q (w 0xc1c00d809d166a 0x31f2049c091015a 0x25400d809d856e 0x24c0a18b350122) (w 0x381a0d2c0ad060e 0x50c18281a5001a 0x2b400d80930076 0x28842f040938122)) (q (w 0x27ea0d2c4d7086e 0x6e64928929084e 0x40ac4788f070a05 0x341eb8a2f1442) (w 0x3c1c1ce8500858f 0xc860dc88f1060b 0x10dc70e84832056 0x3439981a5058e))))) (q (q (q (q (w 0x4cc05781350c6e 0x40ac3998320834b 0x135c2418479058f 0x6945b683e9086e) (w 0x4cc057805d0c6e 0x4d42f082c6834b 0x7547838500858f 0xd442c641d58aa2)) (q (w 0x5b647881d502da 0x5b45708e091c79 0x109420683d3058e 0x1ec057802f034a) (w 0x50c09a8b3500ba 0x6c01d80390266 0x18dc04880ad060e 0x620b6c0931e36))) (q (q (w 0x1ccc1f54019809a 0x5b46d981a5829e 0x18dc05683070036 0x24404986390032) (w 0x69459a416d8e6a 0x6431b80ad060e 0x1cd404880930c72 0x75631b8320834b)) (q (w 0x24c31c82c78032 0x69402e87350122 0xe042d684c88647 0x18dc0488e3d1c12) (w 0x24c0b687330646 0xdf40574091815a 0x24426884d7007e 0x1ec05387330646)))) (q (q (q (w 0xc1c0b68095034a 0x24e05080308123 0x286183807b2021 0x29e2db804d0b75) (w 0x2b60be87e9007d 0x50c00d8a0f014d 0x23fa057c0910932 0x6e418285c7084e)) (q (w 0x18dc31886390032 0x283c2ca80af1746 0xc1c05e807f00ba 0x24424c813b0036) (w 0x18dc1f540af8e66 0x5841ff800e82db 0x134c0f68a7f087a 0xfac183801b050e))) (q (q (w 0x1d403f8a0f02da 0x24400d8307017a 0xa0453f41a58e66 0x133401881b982fe) (w 0x6c3188403087a 0x3c1401843238142 0x584007817f07fe 0x1d405081ed14fe)) (q (w 0x2f403f82d50032 0x24400d8a0f060e 0x3f2c21f43518646 0xa0401884cd089e) (w 0x69416a801906a2 0x2f403f80a1141e 0x2bc00d83070122 0x387c6d741a58646)))))))) (q (q (q (q (q (q (q (w 0xc8e16a80190a8e 0x100401f8cb10139 0x6940a180ad001e 0x6c18380bd00ea) (w 0xc8c0b680910932 0x283c007840107a6 0x2b4399807f0142 0x2bc24c8143034a)) (q (w 0x6c18380bd00ea 0xa0c018409d8122 0x36bc21d8dc10902 0xfa0b6c16d015f) (w 0x6c18386310832 0x69404884990286 0xb5400c80ae8647 0x69404e832302da))) (q (q (w 0x283c050807f0e66 0x244183801b017a 0x2761f4800e80ff 0x28600d84d90872) (w 0xfa42a384830871 0x6405080a9001e 0x29c28e85250036 0x18dc05040af8a42)) (q (w 0x2cc1c780af0642 0x2b403f851d0a42 0xc2057c01b060e 0xc1c00d82830142) (w 0x147429083210143 0x6c18380ad00fe 0x1fc28e852103aa 0xe6c15a8a7e815b)))) (q (q (q (w 0x6c18380b704f6 0x2b400c803f0122 0x2b603f8525015e 0x2be190804d1c79) (w 0x136438d84890871 0xb1c0f68da5015e 0x1d401f838f04f6 0x1494183801b015a)) (q (w 0x2b603f851d0a42 0xc1c00d81bd03d9 0x69614380ae82db 0x5b415a837f1555) (w 0x149416381a514fe 0xe403f851d0a42 0x6c1838143016e 0x52458541bd8122))) (q (q (w 0x756048830700f6 0x3b540b083a704f9 0x5b453f84391386 0x69401784cd03da) (w 0x6c1c78b0b058e 0x14842928091060e 0x2b401e807f0a3a 0x295a13ec1d5037a)) (q (w 0x27bc15a80a10f36 0x7b40b68a7f02c2 0xc1c00d82c7034a 0x147429085250122) (w 0x7540de80ad007a 0x1fc13e80b300ea 0x6244f48906815b 0xfdc05782871c02))))) (q (q (q (q (w 0x14742908307015a 0xeb453f40ad80fe 0x2441838b0b0572 0x29c5918278815f) (w 0x270c0b6803d04ca 0x1fc29083990762 0x2c2c0a181d5071e 0x2bc0e58091060e)) (q (w 0x1dda059c0ad00ba 0xf41328263014e 0x148404889ef02da 0x109c3a441a580fe) (w 0x199c2458547121e 0x28426c871b07a6 0x5b43cd82652092 0xe3c28e89c30776))) (q (q (w 0x72c05981a503aa 0x1745858143015e 0x14840488307015a 0x696007807f0a4a) (w 0x27740dec3ff0751 0x6c00783e9034a 0x2c2c0a181d5071e 0x24418380ad00ba)) (q (w 0xfa40de803e834b 0x6940f6827b001e 0xe3c00d80af02fa 0x174585814303aa) (w 0x6960488307015a 0x6f631b801907d5 0x14742928521034a 0x14741e441a580fe)))) (q (q (q (w 0xf42131c07f0a42 0xe7c3fc82798ace 0x148428e8263009a 0x36c2131c90f00fe) (w 0x9f657589af0d3e 0x9f481e85c71241 0x12d44ed871a84fb 0x386c21c840d0f72)) (q (w 0x1364005827d0b2a 0x27946e7816c84fb 0x2cc02d827d01ce 0x98c1438e010312) (w 0x6940de80af02d2 0xe3c585813b0286 0xc1c00d80ad00ba 0x75428e85210122))) (q (q (w 0x16e399807f0a4a 0x2b602d86310371 0x147429080a9068d 0x1fc00d805b0c62) (w 0x6c3188e47001e 0x3a059c05b060e 0x391c04e80b30802 0x16c183801b0c62)) (q (w 0x2760ea80ad0062 0x18742a386d30789 0x100c054873311b6 0x5a403f851d0a42) (w 0xfc1d98487015e 0x106404e8075047a 0x6c02d8631060e 0x1fe0ea80ad0062)))))) (q (q (q (q (q (w 0xecc36484890e35 0x1004601409d89b2 0x50c05b80750142 0x3c3453f809d007e) (w 0x2b4018807f050e 0x16c31884191c8e 0xc1c00d809103aa 0x7ac140818480b7)) (q (w 0x4d4053407f83da 0x2760f184628123 0x1ca2050c62f05f5 0xa2c4d540a98bf6) (w 0x24a42a988fe815b 0x3742057c427123a 0xe5c50f40b38cf2 0x5b61f188ec81cf))) (q (q (w 0x69669681858a06 0x23c20dccba71199 0x244402681bd9e0e 0x24145d8890e83ab) (w 0x32a424d844a83db 0xe00180451a72 0x1ca211ec0470bf9 0x8f403782a319a2)) (q (w 0x11d451f87a70fa2 0x1d2427f822901ee 0x2bca11ec4e91a5e 0x192a131c7970a3e) (w 0x252213ec4450d5e 0x3a32151c9010ace 0x2a6a163c02b0406 0x18dc57743218b2a)))) (q (q (q (w 0x30d44ec4323850e 0xb740c88dfc868f 0x60e0c184fe86a3 0xaac07b82291029) (w 0x5cc682435b855e 0xe4633b8b0286cf 0x219a1cccba31b81 0xc1c4e5439b87c6)) (q (w 0x1d7c1298762873b 0xaac07b8c2c84a7 0xe860b780011aca 0xe9e4668293116d) (w 0x361a1d4c22b0511 0x1f0480f43b78f12 0x23c21e2c3bd0782 0x21ac44388df1956))) (q (q (w 0xf4602689028793 0x26621f5c403170d 0x37a425790631d8e 0xfb636487871566) (w 0x17942f184dd0a59 0x24042ae891e87e7 0x6a431587a287ff 0xb3e07d82ce8813)) (q (w 0x102e7598379077d 0x103634484db0e2d 0x1a2438d84790cb9 0x326c48144198d7e) (w 0x244420ec8cd1216 0x1074487441f921e 0x108677482ee883b 0x1096315828703cd))))) (q (q (q (q (w 0x10be46082df10e9 0x10ce43d82df118d 0xef40e58d970c3d 0x3d145ef44378786) (w 0x42c372443b8252 0xeec13d81cb0c3e 0xfa21bc4370876 0x74e0d381d31556)) (q (w 0x10ee1dc80b103c9 0x2522222cba90ebd 0x23bc6a744498ebe 0x1d84231c91f1202) (w 0x23b461988fe88db 0x3a1412f816a88f3 0x6f4368846c82d7 0x199434f89a50422))) (q (q (w 0xf54202847902d6 0x5a44d3805b001e 0xbfc1dc83630572 0x97e0978dca8423) (w 0x11b60b589bf007d 0x120669d855d1205 0x73e30e81cf0c49 0x23c47d0848108f1)) (q (w 0xf436986651d0a 0xee4108825f08da 0xae40b489a700b6 0x1074231421185fe) (w 0x4b419581bd08f2 0x195c01f902b0266 0x187c08580b70da2 0x9ec0ed81cb03b2)))) (q (q (q (w 0x16c68086670422 0x5a47498c410e6a 0x38441c7847f0572 0x2c020e5c2ff0e66) (w 0x38c1dd879b014e 0xbfc01f846d04f6 0x1d2423c41d9934e 0xf42598fab015e)) (q (w 0x1cd402d866703b2 0xae40b48e931882 0x1ccc708838f08fe 0x72c0a1814f05fe) (w 0x76477381ce83b3 0xbfc15c81cb0286 0x3c0d181668397 0x195c03a82b707aa))) (q (q (w 0x1cd402d8d010caa 0x61447f41cf8396 0x34ec2ae88e0830b 0x7660de81850a06) (w 0x23cc0edcc9b1195 0x118c0ec821191f6 0xde41c281bd030a 0x3c0e9803f1082)) (q (w 0x187431281a70346 0x1ccc6808667039e 0x1d402e873500b6 0x116c1ea41cf8396) (w 0x1b4c31281a3001e 0x1cd402d8d01039e 0x23820e7c1cb00ea 0x6140e9c5031a5a))))))) (q (q (q (q (q (q (w 0x76607588f1037a 0x16c39a88550916 0xf4c0e5805d0e66 0x73c20281a7007e) (w 0x9ec0ec803e84bf 0x20fc245816b0876 0x1cd412f88550cca 0x72c02e873300b6)) (q (w 0x73c20283d3001a 0x1d7c23141d985fe 0x2ea212fc1bd0892 0x3ac12f85950bc2) (w 0xa0434e8c41090a 0x7ac0f38143016a 0x1b5430a861b007e 0xbfc0ec869f0da2))) (q (q (w 0x72c399805b0e6a 0x2d60e7840507a6 0x76623181d30421 0x6f405781d300a9) (w 0x72c15b80b483a7 0x6f40ec8184816b 0x1e240e9818483b3 0x12cc0ec81bd1566)) (q (w 0x82c6208efb080e 0x5f40b382310cb2 0x73c05a800f0346 0x1cd40e5805d00ea) (w 0x60203ac73300b6 0x1b5413440b58476 0x60601f81ad040e 0x1a3a0c2c5f517d5)))) (q (q (q (w 0xdac3b041ad8f32 0x82c19641cb8d6e 0x74e1458e0a839f 0x27920eccacd11d1) (w 0x11fc23041eb85e6 0x198a103c65f0cca 0x3322108c65f0962 0x180c11782b301f6)) (q (w 0x8ee03582e51aca 0x140c4fe8727059d 0x1ac172867b0476 0x97e73e80ea8477) (w 0x3bca134c00d17a5 0x18ac77742b785f2 0xfa167c2f30352 0xfa17cc4b3026a))) (q (q (w 0x964144436b8b5e 0x29a1e9c3bd0786 0x16b41b54407896e 0x10762cc8a6a86d7) (w 0x171221dc137014d 0x21a209ec5c7027a 0x14842f4439b8736 0xdac50c4449829e)) (q (w 0x118e13f8f0e88b7 0xd76570835d1cb9 0xc9a236ce570511 0x11b61dc846d0456) (w 0x1c5a23cc4070edd 0xf021d7c71b075e 0x116a240c27f0706 0x1e641e144858f16))))) (q (q (q (q (w 0x168c18b4487829e 0x7dc3fe8831006e 0x95c38c43178936 0x25c007426584ca) (w 0x12361c283be812f 0x12466ae836b1a81 0x124e440828d10f9 0x334c248878b0725)) (q (w 0xec01c86e88727 0x125e1e488a08923 0x22ca256cbf50f6d 0x21fc45a88631956) (w 0x2f3c48044bd9132 0x132656e803e8987 0x2492266cc9710bd 0x392270c9230cd2))) (q (q (w 0x32cc197835500b2 0x297c3718e9504c2 0xe2c100876f096e 0x1dec01c8a1c89c7) (w 0x272258c4b10dca 0x242a04ec4b1163a 0x237c48289091f46 0x243c81d874c8963)) (q (w 0x139e641890889cb 0x114c04e450986d2 0x7c362409d809a 0x187c2dc86e488a7) (w 0x18bc070804d0346 0x98c2c7450b8106 0x3c070850b0a1b 0x1432285c0830c5e)))) (q (q (q (w 0x20c317800f01c2 0xee457d8dbe8a1b 0x143427283310612 0x1b9412d842d0a16) (w 0x3c07081a30c3e 0x20c395862f009a 0x233419b88a081c3 0x1cbc0c384e5121e)) (q (w 0x1b9212dc72b009a 0x27344f1803b0072 0x10b6041862f009a 0x3f8c372803b1c59) (w 0x18bc04e804d030e 0x1004229450b8106 0x142c50881a7072e 0x20c070825b0c5e))) (q (q (w 0x3a643cb8436872f 0xa0413b44538c5e 0x7c22981ef04ef 0x10040d38fe30612) (w 0xe5c73c81870c3a 0x13412d800d085a 0x20c31780e1013a 0x3a6421b409d8e5e)) (q (w 0x78c06e8a2a81c3 0x2c31782770a92 0x3761408d5b04c6 0x37446d8cdb14ed) (w 0x18bc005804d04c6 0x4dc09583bc81bb 0x7ea095c8db0b76 0x10e20fdc00b0076)))))) (q (q (q (q (q (w 0xfc201810b03a2 0x4ac70d8e2103f6 0x37429484e50662 0x18bc026872b0e86) (w 0x9ec184809d0106 0x3743cb825a81bb 0x28407081ee81bb 0x18bc3cb8263003e)) (q (w 0x61c06e825b0612 0x243978083009a 0x1774294409d813a 0x25541e040dd9abe) (w 0x15242a38afb1436 0x3741318d950212 0xc243ca828719c6 0x1cac026872f013a))) (q (q (w 0xe7204ec0830c5e 0x286c1a9803f025e 0x36542a3854919c6 0x1343ca82870212) (w 0x20c3178303061a 0x1cac2588aae81bb 0x20c3178303009a 0x386395809d01ba)) (q (w 0x6c2928b0501fd 0x1cac02680dd01c2 0x20c317809d0606 0x3764cd8622813b) (w 0x1d7a03fc26900fd 0x1cb404e40e18d66 0x42609b8bde81ff 0xc12085c3590771)))) (q (q (q (w 0x25044928557047a 0xef2095c8fb1232 0xd435c418786f6 0x31c4ba40358066) (w 0x74612c8232818f 0x7ee1b78b330ec9 0x1c8c3a484f70c09 0xb2412b845a8467)) (q (w 0x1a3439b83f084af 0x164007820f184e 0x8ac01889e51bde 0xeec1de87c10752) (w 0x33e440d834b1a32 0x1b4c50a405986ea 0x14842f0422b807e 0x356c12f4259829e))) (q (q (w 0x97e151892a84b7 0x7461e181d10779 0x116a134cdb91205 0xc163c482779c26) (w 0xf7a085c2ff0215 0x21e2186c4e90ab6 0xd4e434886d1a5e 0xd6644a81c711d9)) (q (w 0x39204cc0090131 0x2c07240098012 0x2e005808481cb 0x3a020c041001d) (w 0x36c007407380e6 0x33e067800e810b 0x2e2a007c0d5001d 0x17cc13e40d58d7e))))) (q (q (q (q (w 0x9f609889a281b7 0x17921cbc04d09c5 0x1e2422443df828e 0x47c0918f9e885b) (w 0x1c9411d8cd4886f 0x28a22dca3d08a7 0xaba258c7230e4e 0x3782271c29100ca)) (q (w 0x13965208b631dc2 0x141a11ec23d1a59 0x171a27bcd0501ee 0x2352285c59f0232) (w 0x3444826450d8722 0x15c403485008a1f 0x13044ca83be8a23 0x28940d6814d096e))) (q (q (w 0x1c84343869313aa 0xa1c26e86370646 0xe0417983ba8983 0x281c0938ede8a27) (w 0x1e1c1c089ef0a26 0x2a445dc4515850e 0xdac4ef80788a2f 0x53c17a83c080f3)) (q (w 0x5bc2588cac8a3b 0x26609980988a4b 0x381221dc4af0875 0x14a60d48dc505e6) (w 0x1e64073899b1429 0xedc03c40e789ba 0x180427e40798f12 0x53c3cc839c876f)))) (q (q (q (w 0x273c150874a89fb 0x34b2297c5eb0e52 0x31922a0cd0501ee 0xa1c6d3871b0f32) (w 0x8645e345458c56 0x4822adc6bf0f46 0x522bfc2d90516 0x11c4283841b00d6)) (q (w 0x2fec3d58a3f08ee 0x28cc0ba817702de 0x16361f187230c12 0x34aa2c7ce050591) (w 0x182a2d2c9f30d6a 0x16a651f80b302ee 0x28da246c1470919 0x4b407245ad8f12))) (q (q (w 0x4b400445b1a05e 0x27944ae85b18b62 0x16ce1a782ed06ea 0x16de3c386c71bcd) (w 0x16e631484d30e2d 0xc22ddc36b0ee5 0xef41dd814d050a 0x243a2e9c799135a)) (q (w 0x14846c245f399f6 0x5f60be84248c27 0x1c62054c2950151 0xa564cd803f04fe) (w 0xa5230ac3851dc9 0xa563cc899b1a8a 0x1cbc365809d1f05 0x157411e4621809a))))))))) (q (q (q (q (q (q (q (q (w 0x1c645aa86e88c47 0x192e3c38fc88c77 0x912328c55d1599 0xf8c6a7465782ea) (w 0x198e61f844a8cb7 0x102a2d7c5af0c29 0x51c3cc870509b6 0x19ae1b5876c8c2b)) (q (w 0x2cda339c78515ae 0x1374732468f8ac6 0x1ca2349c799050e 0x98c2ee4697857a) (w 0x1a9e7b787708d43 0x1f62357c3750591 0xe9c39446b38eb6 0x1ae664488b48d6b))) (q (q (w 0x229c44782e1190d 0x2262362c8f910e6 0xb6e5f4886105b6 0x1b1e3ec86cb1199) (w 0x1b2a353c36b0d4d 0x452546cf8e5a 0x33d437346d780e2 0x14741de82350512)) (q (w 0x8d61c082f5029e 0x1b662ad86bf0cbd 0x1b6e774903f007d 0x256a36ec3e316e1) (w 0x1b8645d892b0f1a 0x762372c3371bf1 0x19fc52d41d98aa6 0x39043b6467f84da)))) (q (q (q (w 0x23c2373c7830ede 0x1552374c8df14e6 0x155601e8039014e 0x1c1601e80390b79) (w 0x3fd21c4c389064d 0x39c200843f0eae 0x13746c58819003a 0x102a073c62d0a3e)) (q (w 0x3dc052440b828e 0x40e416540a581ea 0x334400b4737a07e 0xb8c40a8abf0442) (w 0x924594473d82ea 0x1d5e14c87288493 0x62c16147658be2 0x1d9e2c685028587))) (q (q (w 0x1da631881a91ddd 0x12fe25f85970b89 0x26022cbc62b0031 0xb7444b476b81be) (w 0x41cc1654775918e 0xfa005c0870016 0x3524664415582aa 0x14123bbcc3909fe)) (q (w 0x25cc23584751a1e 0xbc015859088d7 0x240431189488ef7 0xf045588eec8eff) (w 0x9fc3cc814f090e 0x1ee63158da68f17 0x33fc5a38acf0cd5 0x1f1e3228cfa8cd7))))) (q (q (q (q (w 0xa342f581bd0e51 0x3f6c5f089d08f9b 0x32b42f785ff1796 0x1a0c19b828d178a) (w 0x24523eec66d0d02 0xcdc3e688f71a5e 0x1d140578a8e8f9b 0x22e405088888fc3)) (q (w 0xa3443686e5173e 0x24623f1c8f3066e 0x1f8c181862711fa 0xc0c3138c9c8fc7) (w 0x15743ee874e8fd3 0x1f7619b88fb037a 0x156c332840d1d05 0x17b436286bf181a))) (q (q (w 0x358431385dd0e52 0xc4447e81bd0fba 0x1fa43cb828d053a 0x3d1a2adc7cd0fc6) (w 0x26cc14e884b17ee 0x1b1619b828d055a 0x1fa42ad82d30612 0x1b122adc7e10f9a)) (q (w 0x1f3616983090616 0x23023eec6271215 0x2e7c44382fb0bba 0x1d0c28f829d0dca) (w 0x1e5c14683370fba 0x1f74181886b0f9a 0xbee2ad808311fa 0x21a436282e11109)))) (q (q (q (w 0x23ec31383030d42 0x156c041829d11fa 0x199c36c42e185f6 0x1d141888ce51bba) (w 0x23f43ee82e1066e 0x2a3a17dc55b0106 0xbec28fc7451676 0x147c3ca82e111fa)) (q (w 0x332170c2e111fa 0x1cb417042fb8066 0x21fc16b885e8a3f 0x42216bc29d05b6) (w 0x12bc330410991b6 0x4dc83580a703e2 0xb6e3b6876f06c6 0x19dc49289b71231))) (q (q (w 0xc722adc33719ca 0x199c16d46a19796 0x156c6728cfb0d82 0x1342ad8787009a) (w 0x2fd40ab8cee85b7 0x191c350455b8a6a 0x314063464797da 0x3168358a0303ea)) (q (w 0x22fc43983810739 0xb8c16c82e5110e 0x53c43940c79272 0x1e1449c80c705ca) (w 0x7d63c2866a818f 0x16bc14a439d85b6 0x1edc2ad8ebd0c56 0x223c2b0856302ee)))))) (q (q (q (q (q (w 0x31c5d7874f1366 0xe7449c8cfb122e 0x13428f8337051a 0x3c6405c40c785b6) (w 0x19d4323439d8776 0x12041b545af8bf6 0x16bc2ad87288bf7 0x16be23b8337051a)) (q (w 0x339433387c7018d 0x158c2d78204818f 0x26cc19b8ce50e9a 0x31c19b8b271232) (w 0x12ac2f24205809a 0xfc2dd810f821e 0xa0466e836106d6 0x14741e283bd08ce))) (q (q (w 0x230443a8381029e 0xb8c16c82e51122 0xc44593820505a6 0x31c19b8745053a) (w 0x41ba102c2db0f12 0x2dd445c8a231a5e 0x1e24026829d1432 0x2dd21e2c55105b2)) (q (w 0xf040a788731c26 0xf141b5838304f6 0xb8c17288870e9a 0x2b3a13dc78905a6) (w 0x31c5b782db0f12 0x31c5b743c5866e 0x17d448344ab866e 0x156c39481590f4a)))) (q (q (q (w 0x1b5c5e087b71366 0xab43dd87fd1a5e 0x339423b87a70fa2 0x31443a681c3051a) (w 0x5660268903066e 0x1e2475c8cff1f01 0x2acc0ac890a8b5f 0x9ec1e2836b0956)) (q (w 0x1e240638337040a 0x1b4475c40c785b6 0x2b3c2d741598f12 0x31c48642058f12) (w 0x328c83540c78a3e 0xa342ad8d9a84f7 0xb6e19b874d19ca 0x41ac50182fb02bd))) (q (q (w 0x19439480cd023a 0x1d34672828d09f2 0x3f6c2ae8dbb066e 0x1f7c3e887fd0dae) (w 0x319c65687a70f76 0x3e46728477051a 0xcdc15883370e9a 0xa346728cfb0c8a)) (q (w 0x17c6688aac82bf 0x339423b872902be 0xcdc158874d01f2 0x319c3d3405f851a) (w 0x1d3467284770fa2 0x331c053415f866e 0x246c2df81130a92 0x30c29a8c59019a))))) (q (q (q (q (w 0xbee3d387df0aa2 0x57c03882e51219 0x147c02f84f90092 0xac43a680f91582) (w 0xfa02fc28d066e 0x1e6428e415f812e 0x22ec27e8b748563 0xf16171888705b2)) (q (w 0x1a4c01f801f1bfd 0x3ba41e0839d028e 0x1b0c67d439d850e 0x1e6467286670e2e) (w 0x2d4c67d44ab89aa 0x14ca00cc6670032 0x2cb44798533979a 0xa341a982e519e6))) (q (q (w 0xcdc3a684770e8a 0xd4e02f8ce5044e 0xb94596853318b1 0xcdc3a68477051a) (w 0x14ce02f8ce5044e 0x158c29ac2db0f6d 0x13d4299886d0ab7 0x11dc113801906a6)) (q (w 0x147c19b8ce50e9a 0x224a1a9c48f00be 0x2d1c0ba871d050e 0x158c5e680c51272) (w 0x11dc11380191236 0xcdc672874d0cce 0x147c247803b00be 0x135425585bf06a6)))) (q (q (q (w 0x165c4af40198f32 0xd4e0ba805e818b 0x1edc7ed856314a1 0x29545fa8bcb0ff6) (w 0x5bc0c285eb0e52 0x18ac475893102ee 0x246c1a988930c6e 0x147c19b828d018a)) (q (w 0x14d462c435380be 0xa341728cf3165a 0x89c19b874d08ee 0x156a255c05f19ca) (w 0x89c19b874d08ee 0x21b2299c05f19ca 0x12ac42f85330b2e 0x16fc1a98baf0a3e))) (q (q (w 0x13e42998c5886a7 0x1ca411385bf055a 0x1d3467284770bfe 0x12ae146805f066e) (w 0xb4c5ba839d110d 0x12aa1cec799053a 0x1d345d7839d0386 0x6419b87450622)) (q (w 0x6628f890d06a6 0x14406684371535 0x147c14e831115c6 0x11dc11387a70fbe) (w 0x17c67283370e9a 0x3f6c02082fa86a7 0x2e3c0b78a4707e2 0x230c17981e70342))))))) (q (q (q (q (q (q (w 0x17fc143872906a6 0x1eec3fe81751126 0x14c40628c531672 0x5a41468ba5124e) (w 0x154402f82270cce 0x339419b874d08ee 0x31628f87450032 0x5bc7ed8b2f0199)) (q (w 0x1eec62c87df0ffa 0xa341728b2d0f4e 0x1d3423b805f044e 0x21ac17dcce5066e) (w 0xbcc0f381a10082 0x14c4143805f02d2 0x1914062808f0b2e 0x1d342a88cfb07e2))) (q (q (w 0x646728667066e 0xbea047c4f50a3e 0x1ff439486d70092 0x1e9c3dd85ff0fa2) (w 0x23c5ba82ad0386 0x17c113828d09ea 0x31419b874d08ee 0x339467d86450a62)) (q (w 0xb945e082fa8093 0x21ba047c33710d2 0x180c047856713fa 0x17c67d86450092) (w 0xcdc00c874d19ca 0xbea024c531018a 0xb94047cbc1148e 0x1d3405784f510da)))) (q (q (q (w 0x12429983370e8a 0x23a00cc019018a 0x21d429982e519e6 0xcdc1468019127e) (w 0x9ea00cc8fd0a3e 0x1440668033023a 0x1f7c1468a471fb6 0x11dc3dd87fd0f4e)) (q (w 0x339411383370e9a 0xdb4066404980be 0x40ab8319063a 0x17fc39485330092) (w 0x89c14687a70fbe 0xcdc3a6847700be 0xac4482405199ca 0x221c1b18287078a))) (q (q (w 0x3c40e18baf0636 0x1d3464e80510ada 0x14600c8337051a 0x1e640a783630949) (w 0x70c493831b05a6 0xc44074856d01e2 0xcdc3a2828d053a 0x23e28f88fd127e)) (q (w 0xab439484f90d09 0xda40ba85ff05d6 0x20343e8809f051a 0x64028808f0f4e) (w 0xcdc3a68477044e 0x1ca2062c05f19ca 0xa342ff82db0092 0x11dc02f82270f6e))))) (q (q (q (q (w 0x55c67283370e9a 0x1d3404780c520d6 0x14400c805f066e 0x12628c8d848033) (w 0x6606380191221 0x117c1f887131ab5 0x17e71289c280a3 0x171a047c301090d)) (q (w 0x322c13740c59a62 0x3367738624818f 0x10c2078c7c10b61 0x122c32541c38b32) (w 0xe141b5803f0bca 0x89e26d87990902 0x9ee2458a9f0ec1 0xc2158c307194d))) (q (q (w 0x1a444dd400f801e 0x1a9a16dc6930982 0x1e143398ad70d9a 0x123455885e485d7) (w 0xa1c366803f028e 0x2b4c1b583230d26 0x306a17dc63709ba 0x135401f431d8b0e)) (q (w 0x13545ab85de866f 0x1c7c0a3833686a7 0x2ee219bc799077e 0x38fc32f439d8ade) (w 0x1b4437343c5961a 0x2bc37443f18c5e 0x41d44664437837a 0x243a240c6cb08ef)))) (q (q (q (w 0x23c40de80af0bfa 0x23343678436891b 0x1cac39688b71536 0x10de1f889110142) (w 0x242c33b86cb033d 0xfc421b890f1752 0x67e3968e330e56 0x18742c08de510a9)) (q (w 0xf0c74c81ee886f 0xfc0a3825b0502 0x68c5fc84370da6 0x1574374407f80fe) (w 0x23c448781bd1206 0x96c7f1807e84b7 0x1cac396872f01c6 0x67c3cb8303003e))) (q (q (w 0x1c7a03fc62f0612 0x17740cfcadb094e 0x1afc3ca8c0d050e 0x1fe397862f00fe) (w 0x303414384230e3d 0x18bc35f8c550f2a 0x243a12dc07f0612 0xca419884238e9a)) (q (w 0x2f1c3678085015e 0x8ac01d865f02d6 0x1cb4131872b01c6 0x187c0d1807f0802) (w 0x9a4487416b8c5e 0x11fc075826991e2 0x5ac3338c410d3a 0x68c1e281ef0502)))))) (q (q (q (q (q (w 0x8ac184872f0c3e 0x1cac12d862f01c6 0x1112075c07f0e5a 0x10ac075869f0902) (w 0xfc4050872d1222 0xc243a1807f04c6 0x1b3c22240eb8c5e 0x3ac30e869f08ee)) (q (w 0xfc405089110c5e 0x2442075c07f04c6 0x24442408263088a 0x50c728849883df) (w 0xac34e816a8613 0x7bc34f861d005a 0x1cac39680a104b6 0xf1603f862f07e2))) (q (q (w 0x2bb42a484570b25 0x1b2c8028f6d1706 0x10de74188548857 0xbc0b5866704d1) (w 0xf14043842b086e 0x187c20081a30612 0x1cec0f7869f0c3a 0x98c115825b01d6)) (q (w 0x1cbc39680a100fe 0xfc4071862f0e56 0x21e31b8da680ff 0xc2050c72b1219) (w 0x80c04280d108aa 0x154c48240e38416 0x13a423540eb91e2 0x28e4225416b8fb6)))) (q (q (q (w 0x3bc282853b078e 0x1fac0b5802501ee 0x8a42ae84e9129e 0x16842d18db91a5e) (w 0x7be1858c5682d7 0x8d63c484850469 0x2d8c12dc99b1db9 0xc2667d8b0284d3)) (q (w 0x184a1e2c05b110d 0x4dc2de442b829e 0x1e2c1de836b1e8a 0x53c3cc8d851e2e) (w 0x8dc1e944378a42 0x213c1e242378786 0x53c2fd81fe878b 0x15dc2f041ff8f12))) (q (q (w 0x1e2c6c2444589ae 0x1156290814f09ba 0xddc19382550771 0x1d2a240c8cd08d7) (w 0x120419883451c4e 0x165445b89111536 0x16ac01f8455029e 0x2c4a240c3010b4e)) (q (w 0x2a6c46c834506ee 0x120406b87331292 0x169c2d5803f08aa 0x35e45b83010b2a) (w 0xc6418f80ef0235 0xda40908d228237 0x14c446682930633 0xc044d6846b0482))))) (q (q (q (q (w 0x148422285bf1222 0x35c45b83c5029e 0x33841b48d228483 0x233429882931222) (w 0x26b4089876b08d7 0x2d7c02889fe8903 0x1d243338cfb08ba 0x1466ad8551007e)) (q (w 0x2ec0b18f1b0659 0x14448744998572 0x120401f84d10bc2 0x22dc2df84450e66) (w 0x35c2908241078a 0xe9c0904051829e 0xf14028846b1222 0x243a028c5bf116e))) (q (q (w 0x23c4481890b1b86 0x164403d849881af 0x35c26e8d85086e 0x1440a7805b0602) (w 0x35e29089ad0e6a 0x1974120d0351221 0xde401f84b70b72 0x11f42458345077a)) (q (w 0x14842f385950892 0x1ccc06b84d7029e 0xf02222c30108aa 0x19745a38703026e) (w 0x11f424586290482 0x53c29085e70b2a 0x1ccc06b84d70892 0x59c1f242418602)))) (q (q (q (w 0x3b0c24884010c36 0x341064167856a 0x2ec0b386bf1702 0x10d410f82f90b7a) (w 0x179c0178241075e 0x122c290814f1e2a 0x10dc22a844908fa 0x1ccc06b84d7088a)) (q (w 0x107a0b3c30100a2 0xc040b383d3068a 0xbc028814f00b6 0x32a20b3c73301ae) (w 0x3aa46e380ef02d6 0x23c43a689031216 0x244448780ef8e92 0x3bc488416b8622))) (q (q (w 0x161c0b5841e81df 0x14445b829d0aa2 0x1e6439980d708ca 0x1d8c1ff416b82ce) (w 0x243c1dc80ef06c6 0xa7420f8311068a 0x1c1414487350602 0x1e640b582590b2a)) (q (w 0xbc23284d702ce 0x53c028873301ae 0x2332028c8b700b6 0x2aec1a340d79536) (w 0x188c48940ef84a6 0xdc448780ef11ea 0x1ccc5d480af0ec6 0x1ccc3bf40ef813e)))))))) (q (q (q (q (q (q (w 0x27c39a80ef123e 0xb0a077c051116e 0x17f42768c37011a 0x253c3eb8887121e) (w 0x33840908c350f86 0x367462e4167920a 0xae476b816309e6 0xa4c28088cd00ba)) (q (w 0x78447881670e4e 0x210c765416b8aa2 0x1d8401f85950d3e 0xc9c1b183770ec6) (w 0x1743b582b902c6 0x1c9c1498501119a 0x23c40b5903b02ce 0x1654061854a82d7))) (q (q (w 0xa4c1b48a9b0636 0x23620f0c551205a 0x23c43a681670526 0x26b41a2845703c2) (w 0x1ccc0e0816b0662 0x16c180809f1222 0x3bc02888b7078a 0xd140c340518e6a)) (q (w 0xf3c1b585e281df 0x74411b83bd0ef6 0x108a0b3c04d07a6 0x26b426b842d0aa2) (w 0x1e240ff81670662 0x16c180814f0a42 0xa4c24641678e6a 0x3dc0fe8ea882d7)))) (q (q (q (w 0x24142808d2f198a 0xa7448788f11206 0x61e02680af037a 0x61a0dec2550751) (w 0x4ae026812b02d6 0x39400483e51dad 0x1f041dd8143050a 0xd144e3837b01de)) (q (w 0x3be3c3804d0602 0x171c47a823d1225 0x1b343b98595121e 0x4ec0a1827f007e) (w 0x1e1c05783bd0776 0x27c026838d0662 0x62474f8d80815f 0xe1401f88cd174e))) (q (q (w 0x3bc05783630706 0xc0404f81670256 0x22dc028873500b6 0x1922028c733078a) (w 0x1ca4571831f0436 0xdc027804b0ffa 0x338409084a31786 0x256c54d836917aa)) (q (w 0x26416440378526 0x1044448404b859a 0x6f41974099911a 0x17ac49740af8782) (w 0x4ee337835a8257 0x28120b3c0fb18b1 0x5ae01e82f31dd2 0x2ea20c3c6d30cc9))))) (q (q (q (q (w 0xb2a0e0c5950a96 0x118c01f4127824e 0x7864dd881e83a3 0x7fe01e8039014d) (w 0x1972084c1091995 0x2aca10dc76f0876 0x1aa44a741098212 0x1e5c0a78e0c846f)) (q (w 0xdd40788ef0847b 0xfa078c2f713ca 0x375426a84db0816 0x49409680be8483) (w 0x100c269843c824b 0x38f41c883d084ab 0x29d215ac90f1216 0x1c84342c385c6))) (q (q (w 0x1c9414782910c12 0x26e1c2809a800f 0xa1c315819f0c39 0xb2633b8924833f) (w 0x16c2166c5511cc1 0x1f4c4a742e38202 0xc7e4b68e328637 0x221c3978c911141)) (q (w 0x1d6c5d4890901fe 0x1acc46643479216 0x1cbc16a807f06e3 0x2e744888ba90d96) (w 0x1fc3ec42d58b2a 0xb5639682d48707 0x16544c94347868e 0x18845d443859222)))) (q (q (q (w 0x1cb416a83850eb6 0x1342138a96870b 0x242c39683471222 0xb5616a8909070a) (w 0x7ca0b0c1610369 0x100410381f384ba 0x1b4430f861d0806 0xf9c3044347809a)) (q (w 0xe366688608870b 0x276041807f0139 0x3c2042c0850651 0x98c07343a98662) (w 0xebe266888281cf 0xd1a1e2c55314e5 0xe44485434787e2 0x38cc27a82e0879f))) (q (q (w 0x394a1e9c8cd05c3 0x159c14387951fe2 0x1b2c48185990c72 0x241448884f507a6) (w 0xf4e48887451d7e 0x1fc1f3ca3b1209 0x18721e9c3d307e3 0x8240d943ff9fe2)) (q (w 0x31bc34f861f040e 0xffc20184010ebe 0xf9c39783710d96 0xf4c48884f505aa) (w 0x370c48542078c5a 0x13d404182d59206 0xfc068832886e3 0x1c5c26c84d30062)))))) (q (q (q (q (q (w 0x34bc19887490cce 0xd8c729828504fe 0x23343af87630d3e 0x159c39787950fb2) (w 0x18cc48889030b32 0x20c48283d306e2 0x20a103c4f5040e 0x13d436588cd0706)) (q (w 0xf4e27a86c68707 0x1cbc1e9838301fd 0x7661c881d881ff 0x31940d981650cc1) (w 0x1afc3d1871704ca 0x1d24730866700fe 0x159c0ec87950c4e 0x241407f8903040e))) (q (q (w 0x7665668b9680ff 0x1d2422086670cb9 0x13a42b381d90a6e 0x24142cc875f0d3e) (w 0x3fc481807f1222 0x3b4065407f840e 0x9e448240cb808a 0x3c41988d2e81db)) (q (w 0x233436589030f2a 0x3b403f82e109ea 0x1dc4725847880ff 0xe0417b878301db) (w 0x13d437440f180fe 0x1fc3c181ee81ff 0x24142b380fe83b3 0x1fc026890309d2)))) (q (q (q (w 0x33120ecc1d901ff 0x33ec026890509ea 0x13d4316849683df 0x76639783f103b2) (w 0x3c403f834703dd 0x421207fc0ff03b2 0x13a445b88a11766 0x3fc03f804d1206)) (q (w 0x396203fc72f01e2 0x39c66088190966 0x74a073c63309ba 0x39c16a40f182ea) (w 0x3fe03f84f50d96 0xc7a0ecc96d1199 0x3fc466807f04c6 0x39e03f84f501ce))) (q (q (w 0x12f2079c12101e5 0x21aa07fc4f5210a 0x23320e9c17503a6 0x15745478d2f0752) (w 0x189c36c41ef9206 0x40cc3338cfb0f26 0x38cc03f88fd19ca 0x13d436588cd0106)) (q (w 0x2a1430184fe8107 0x19466880fe840f 0x217c51f8175055e 0xb5c25e828b040e) (w 0x1a044b5879303de 0x36ec6338db90cee 0x20c48184e90aba 0x38cc07384f500fe))))) (w 0x107 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def yy_delta2 : List (Nat × Nat) := [(1,0x14a03e81a80b805b02a813002a013),(3,0x15009804802100d4066024),(4,0xda051827813809b),(5,0x6a02f81700b705a0288138095),(7,0x1980c205d82b014409b),(11,0x184026012007003501800a4038018),(12,8389091381),(17,0xd806702a80d4038012),(20,0xcc813005801c),(26,0x2dc07003781a80cc01f),(27,0xfe03b01c00dc044018),(32,13020446739),(36,0x1e20e106e03541920a0),(37,0xb805b8298146098),(38,2089179),(40,0xc905b02d4132079),(41,0xb605501d80d402c013),(42,0xfc07803500b8054),(43,0x6a026c130095),(44,0x2000fd07802ec1700b7),(45,0x6482d4152099),(47,0x17c0ba05b82d413809b),(49,2072628),(57,0xc20510274132095),(58,0x7803b41d60e705e02d4152099),(59,0x3c41dc0be05b82bc1540a9),(60,17114652897),(62,0x1d40e005a02a00e2060),(63,0x7c83800fa055),(64,0x1f40e206b02a80a4038012),(65,0x1f20b405402600fa055),(66,0x1840be05e02ec14409f),(67,0x2000f107703b01920a9),(69,0xfe03801b80c803e019),(71,0x1e20e105e02d4160099),(72,0x70037c19c097),(73,0x1980b50548298138088),(75,0xc205b828813e097),(76,0x1e00e605401fc0fa028),(77,0x2000ff05802a413e099),(78,0x7c836c1a80a9),(80,2072696),(81,0xc405501c00d4064024),(82,0x3d01c0074032008),(83,0x70037c19c09e),(84,58829375463459),(85,0xbe05b8298132095),(86,0x6202d815406e035),(87,0x8003c017c0bb05c02a014009a),(89,0xc201c40da01c),(90,0x7682a014a0a2),(92,0x4001f80ed06602f81700b0),(98,0x5400e006102e0130090020),(99,0x26007f03880c4058028),(100,0x7e83841ba0bd),(101,0x11a01d0078036015),(102,0xeb073831814c09e),(103,0xc2051027c13a09b),(106,0xf1075839c19409c),(107,0x5d01fc0bc037),(109,0x6c035819c0b604f),(110,0x1e20e8073831814c09e),(112,0x1fc0fa06b030817806a01e),(113,0x1d60cb05d82ac13e09b),(114,0xda061827813809b),(115,0x7c83240fa055),(117,0x7003500ba05b),(118,0x2000ff07002f81700b7),(119,0x1fe0f105d82d4150099),(120,0x5501b80d4052019),(121,0x7f030017c0b404e01c00dc06402e),(126,0x31203401600a004a022),(131,0x10007f839c1bc0ae),(132,0x10007f83ac1d00e7),(133,0x17c0b505802a414009d),(135,0x8003bc1c20de06782f414009d),(138,0x3801b80c804201f),(139,69826572542026),(140,8523096095),(141,0x4680b403e01d80c8054017),(144,0x7f01c00dc06401f),(146,0x1b00b804f826c132088),(147,0xbe05c02dc14209f),(149,0x7803980e0063),(157,0x3e01b40d603a01c00d4064024),(158,0x3881840bc05c01700b0038019),(159,0x6102f015403a019),(165,12483723315),(169,0x70030013009204401600a0038018),(170,0x40019c0cc05d82c014009e),(172,0x7f83ac1ce0e1),(175,0x19c0c205b82b8144097),(176,0xe605702a014e0a5),(177,11476992165),(179,0x1800ba05a02a013007a02c),(181,0xbc05b82bc1520a0),(182,0xfc06401f00aa045),(184,0x1d40be05d82b814409a),(188,0x1740b605a01f40d8036),(189,62129319632943),(190,0x3c41ce0b805a82a414c0a3),(192,0x3ac1ce0ce05f02c014609e),(193,0xc205e02e01540a404d),(194,56630956286002),(195,0xeb073833c1940aa),(201,62129319567395),(203,0x1ac0b404c02100ec06a0320110078038012),(207,0x4001e20ee07383801900a9),(210,0x1f80c802d81540a4014),(213,0x5b02d00f2039),(214,0x1e20e106f03701a009d),(219,0x1d40bc05d82b014409a),(220,0xba01f00e006e026),(222,0x7802c41560a8),(224,0x1fc0e006e032813405f),(225,0x1e00ea07301fc0c205b),(227,0xf20490148098048019),(229,69825901060143),(231,0xeb05e02ec14609a),(232,0x4001e20ce05c02dc14009e),(233,0x9802a80dc06a029),(234,14228111443),(235,0x7f82dc15e0a9),(236,0x7802e8150035),(237,0x35017407f03e81c40b6054),(238,0x7e83c41b80ad),(239,0x13008403d01980b0044015),(240,0xfd07603841b80cc),(241,0x74039c19e0cb),(245,0x5d82dc152096),(246,0x7e03801b405d),(249,0x5b02ac1500a7),(250,0x7f83c41d60e1),(253,0xfe05e01c00dc06402f),(254,68727060734029),(255,15034212527),(256,0x10007f83781760b7),(258,17114685665),(262,0x1d80eb06502e81580a2),(264,0x7603ac19e0aa),(268,0x2000f107703ac1d00ad),(269,0x4001fe0ee07603ac1c00df),(270,0x14402a012c090045),(271,0x2000ef070836019e0a0),(275,0x7f83c41c20cd05f82e01600a0),(277,0x1d60e8073832415c09e),(278,0x7d03581800a8035),(279,0x7901a8090032013),(281,68726725189715),(282,0xff07082dc150099),(283,0x31007f03881bc05c01e),(284,0xf107703ac1760ad),(285,0x1e40e206d02e815406a019),(286,0xf907082f8178099),(287,0x1fc0bf05d02d815c097),(288,0x8003c41dc0ec07082ec1600ae),(290,0x7f01c00bc052024),(291,13825990843),(292,0x1c40b805502200d4058022),(294,92367097372725),(296,0x1e20eb070837c15e0a1),(297,8523595823),(298,0x3c41d00e706c033c192088),(299,0x4001fe0e105f02e016e0b1),(300,0x1c20de06e0340192099),(301,0x1e20e8073832416e09e),(303,0x1fc0fc07003500fc05d),(308,0x1e20e8073832416e099),(314,0x6182d813c097),(315,0x10007f83ac1c20b7),(317,0x8003c41ba0d006682c00fe03e),(318,0x1fe0f0075039813e09b),(321,0x3c41d00b805a82b4152088),(330,0x1e20ec074039c1c209e),(331,53881774465043),(337,0x1fc0fc06a01f80c205d),(340,0x4c00e206e030812405c028),(344,0x2000e105f02f0152099),(346,0x7e03c01cc061),(347,0x17c0b7054829813e099),(353,0x7901a80c8052014),(355,0xfd07703ac1760ad),(356,0xf007001f40da060),(358,15705284733),(359,0x78839c16e0a9),(362,0x7803680fa055),(365,0x2000fd07883841920a9),(369,0x6d02f4136097),(373,0x7f83c41c20bb),(375,0xe705f02dc16a0a9),(380,0x6f831c15c097),(381,0x2000ff07883841920a9),(385,0x7c83a01c2099),(386,0x7f83ac1c20b7),(388,0x7501f40c205b),(390,50033483948105),(395,0x7f02f812c08a03a01700b0056022),(396,0x3f81800b403b01c00dc06402e),(397,0x95813805c01e),(398,0x1e20e106c035419a0a0),(400,0x6f81fc076037),(401,0xf107703841920a9),(402,0x74039c15e0ab),(411,0x7883b81d00e105f02f01600ae),(422,0x5e02ec15e09a),(423,0x5d82dc16a09d),(424,0xfe07903380ec06e029),(425,0x8003c41d00e106e036019e0b0),(427,0x1e20e105e02d41520a0),(428,0x7e032015007c03c8098048019),(429,0x3e01b409803a01c00d4064024),(430,0x4001fa0f107083741700a0),(434,0x18802700fc076037),(435,0x13007a03a01a00a404a01c),(437,0x7f83841be0ae),(440,0xf907803980fa055),(441,0x2a814c09c03801a80b803c014),(450,0x5100c40540260120084024),(452,0xce05e02ec16e0aa),(454,0xc28110048012),(455,0x1980b805a82a4138094),(456,68727060832347),(457,0x2000ff07e83c41c20b7),(459,0x8003fc1fa0f007503981760b7),(460,0x7803a01c00df06c032418c088),(461,0xd4064026008a018),(462,68725181661261),(463,0x1fc0fc07803981a8054),(464,0x2a013007003501900b0046018),(466,0x1f80b405401f00d8062),(467,12483739699),(471,0x32015009802a814806a028),(473,0x3a01ce0cf0668324188088),(474,0xaa05202200d4066025),(475,0x18c0ba05502280e006a032),(482,0x6102d81540a4049),(484,0xd406402a0130035),(485,0x5f02dc16a0a6),(486,0x14602f814c090047),(487,0x7801f40c205b),(488,2089050),(493,0x1b00bf05c027c132088),(495,0x2000e106f03701a009f),(498,0xc205a8288132095),(501,0xf1077039c19e0c9),(502,0xff07883ac1ce0cf),(503,0x1e00ea06401fc0de048),(505,0x10007c03c41c20de06e0350140098),(515,0x7783801be09e),(516,0xf1075839c16e0a9),(518,0x4001e20ee07583a01c20cd),(524,0x1e20eb074039c19a0b0),(526,0x7f03881ac0c205b),(528,0xe706702dc16a0a9),(530,0x1e20e705c02a414c0a4),(533,0xf10708370192099),(535,0x1e00b604c01e40e0039),(536,0xf007503980fe05e),(537,0x1fc0b604c01f80f2039),(545,0x1ac0b604b0160088038012),(550,0x1dc0de067833418c0c3),(553,0x3c81c40ba05501a80cc052019),(557,0x3c81c40aa05201a80cc052019),(561,0x2000f105c02dc15e0a0),(563,0x10005b82bc1520a0),(566,0x3c017c0bc05d82e01500a0),(571,0x5d02d80fe06e),(572,0x2000ff070037c17c09e),(573,0x6702f017609a),(578,0x10007f83c41c20b7),(579,0x1e20e105e02e0160099),(585,0xba05a02a0066028),(586,62129655504975),(587,0xd406402d0150098),(590,0x7f03801a80cc05e02e016c0a401e),(596,0x2000f1076037c19e0b0),(598,0xb605302600b004401c),(600,0x5502980e006a024),(607,0x7103081700b604f),(609,0x1fc0d405d02d80a803f),(612,0xce05c02dc15c099),(624,0xf007503800da060),(625,0x5501c00d4048013),(626,0xff07882dc152099),(627,0x7501fc0e203e),(635,0x2e015409804401e80e806802c),(637,68725181472797),(638,0xf107082f8152099),(644,0xea03f81c4076037),(645,69825498677279),(646,0x1e00ba03e81840b603a),(647,0x1fc0fa06702700b003c01c),(648,0x7d02a814803a019),(649,0x2000ff05e02dc1600a9),(650,0x3fc1e20e005b82d4152098),(651,53881774686285),(654,0x2000e105f02dc160099),(658,46733002711075),(660,0x74039c16e0a9),(663,0xfa071036019c0a4035),(668,0x2f017607f03081700b6052),(671,0x6e83501900c5),(672,0x3e816c0aa04c01e80e806802c),(674,0x3c41dc0ec073832c1900a9),(682,0xff07383801760af),(684,0xbe05c02dc15e0a3),(703,0x7f03c80dc06a01f),(710,0x55029812406a01c),(711,0xe807382e016e0a6),(722,69825901379663),(724,0x308071026011006a01c),(726,0x1fe0e105c02dc1600a0),(728,0x6d0270136097),(729,0x6d02ec16e0b5),(730,0x7f03801be0da),(731,0x7f83c41ce0bb),(732,0x4001e20ee076039c19e0c9),(733,0x2000ff077038417c0ae),(737,0x30a06202a8108076022),(741,0x28c0670240108052023),(743,0x7803a80fa05c),(745,0x1e20e106602f81700b5),(746,0x3c41dc0eb070837c1600a1),(748,69826572410959),(750,0x1f20f107083201680a9),(761,16913350765),(766,0x7d02e01540a4032),(778,0x1e20ef070834417609f),(779,0xea05882b81560a2),(780,0x7502a00e2035),(785,68725584338968),(794,0xf90788384152099),(797,0x10007f03c41d80ea07403981600ae),(799,0x1fc0fc078039817403a),(808,68725584339017),(809,0xa501b80d606202d013808402a),(811,0x7f01c00d405e029),(813,0x7d02d81540a4049),(817,0x1a809c04c025810805c01e),(831,0xfa071030812405a029),(834,0x2280540298070030015),(839,68725584076829),(841,0xf107603841920a9),(842,0x7e03c01da0ea),(843,0x6202900fc06e027),(844,0xf007683a81960ac),(855,0x5d82e016e0a6),(858,0x5d02d80c4052),(860,0x1a80b603881ac092036),(877,0xe706702e016e09e),(878,59380809244745),(879,7181082669),(880,0x3f81e00ea07002d80c003b),(889,53332622811168),(892,0x3b01780b505802b41540a9),(895,0x1700aa04c02200d4058022),(896,0x2000fd07002ec15e0a9),(899,0x7e03c00fe067),(900,0x1e20e106602f816a0a9),(904,0x1e20ec07402c00de051),(905,0xec07583281760ad),(923,0x1ce0ce05f02e016e099),(924,0xc8054012006a025),(926,0x3e01e40e204c02400f40740350148070030012),(927,0x1900a802a811406a025),(928,0x7f03a80de067),(939,53881573171235),(946,5503410211),(947,0xaa04902200d4038014),(948,0xe706482e016e0a9),(954,0x1fc0b605401f80f2039),(955,0x1840b805502900d4058022),(960,0xc805d015408a03a),(966,0x1fc0f007503800de060),(974,0xc28108044012),(975,68725181620297),(976,0xc48108044012),(977,0xf107583a01ce0a6),(978,0xc68108044012),(979,0xc8813005801c),(980,0xcc813805c01e),(983,3318025),(984,0x1f80ea07003500d405d),(985,0x16809c04c025810805801c),(986,62129319616557),(987,0xc6013005801c),(988,0x2000f107703b01ce0a9),(989,0xca813005801c),(990,3186967),(991,0xc2813805c01e),(993,0xc6013805c01e),(994,3186987),(996,0x1e20be05e02d41520a0),(999,3252501),(1001,3219755),(1004,0xfe07002d015003b),(1005,3219739),(1010,0x76811006a029),(1011,3318049),(1013,3219787),(1014,0x13006802c014009404401c),(1016,0x1c20d805b8264128088),(1017,3252519),(1019,3219805),(1020,0x1fc0fc07803981c0060),(1027,0x1c00ba05a01f40d8060),(1033,3219773),(1034,0xf804c01e80e805801c),(1035,0x9c03f01d00d805c01e),(1037,0x7e82ec16e09a),(1040,3252549),(1042,3187015),(1044,3252551),(1047,3187019),(1050,59380540481577),(1055,0x7703ac1940ad),(1060,0x1e00ea06a01fc0de054),(1063,0x5b01e4072029),(1064,0x5b02a00f2039),(1065,3187055),(1066,0x1f80f007703ac1980ca),(1068,0x1d40c803e81b00aa024),(1083,69825901322319),(1143,0xfe06a03200fc045),(1187,0x5d02d8168033),(1189,0xcc05f02ec15409a),(1191,0xc4013805c01e),(1192,0x9c042017008803c012),(1193,0x17c0bc05c02b41520a0),(1196,0xe006a03200c0045),(1197,69826370822199),(1198,0x5f02ec16a09a),(1201,0x7e83b41d609c),(1204,0x15409804201a80b0044015),(1206,0x7802a0076035),(1208,0x9803101700b005001c),(1209,0xc4813005801c),(1211,50583239548948),(1214,0x1f80f007303801a8066),(1215,0x1fe0ef06f82f017609a),(1218,0x1c00b404c01800aa015),(1219,0xff07e83c41dc0de),(1220,0xff07e83c41bc0cf),(1222,0x76832c15609c),(1223,60480320782378),(1227,68726859587658),(1228,0xf1075839c1940aa),(1229,0x7883bc1ce09e),(1231,62129789820970),(1236,26374594578),(1237,53882177364018),(1238,13691756725),(1239,7248601124),(1240,53881774612516),(1242,6912770084),(1243,68725987041340),(1244,69826572509246),(1245,16980213949),(1248,0x2000f105e02d41520a0),(1249,0x5f02dc16a096),(1250,69825498669118),(1251,0x7f82ec16a09a),(1252,0x10007f83c41ce0be),(1255,68727060881444),(1257,8523472958),(1258,0x7e83c41da09c),(1259,8523489359),(1262,0x6702fc14e09e),(1264,0xff05e02ec16e09a),(1265,0xee074039c16e0a9),(1267,69826572509222),(1268,6912786470),(1269,7382818886),(1270,69826572509254),(1272,0x4001fa0f107403341920b0),(1275,0x710308154092008),(1276,0x3801b80d4048014),(1277,8389533788),(1280,0x710308178092020),(1284,0x7003500fa05d),(1286,0x1ce0c603f80ec070037),(1289,0x1fa0f105f02f01700a9),(1291,68726054101069),(1292,0x8003fc1bc0b7),(1293,0x2000f1074033c1960b0),(1297,0x2000e106f03701aa099),(1299,0x5f02dc1520a6),(1302,0x1d00e705b82c0152088),(1304,0x1fc0e006a03300f805c01e),(1305,59380205264969),(1310,0x5c02a814806a019),(1311,0xc2013005801c),(1312,0x7f83c41dc0b7),(1313,0x3b01c00d403a019),(1314,7584178244),(1315,8389484604),(1316,7181344845),(1318,0x7f83841bc0b7),(1319,68726725288021),(1322,68726054035529),(1324,69826169856038),(1326,0x7103701b00c2049),(1328,0xeb074039c15e0a9),(1329,7248633892),(1330,0xe7067832c16e0a3),(1331,0x1fa0f107703b01a00b0),(1333,69826572542046),(1334,0x7302d00c6034),(1335,0xbd01c00d4064024),(1340,0x3c01c00d4052014),(1342,60480052191267),(1343,0x1d00c905802a4148099),(1344,0x7103081780b8049),(1345,0x6e033818806e029),(1346,0xaa03801a80c8048019),(1348,59380540547113),(1350,69826572509278),(1352,6577430605),(1353,15905824860),(1354,0x7e03a80f8063),(1355,68727060914268),(1356,0x7f83f41bc0b7),(1357,69825297080375),(1358,69826169856094),(1360,0x9c02e0108078038018),(1361,7584178212),(1362,16040583295),(1364,46734613487686),(1365,0x17c0bc05802a413e099),(1368,15906611389),(1371,68727060938832),(1373,68725987065885),(1375,62128984006692),(1376,0x3c01d80e006a024),(1377,0x7f83c41ce0de),(1380,15705358435),(1388,59380540809289),(1392,0x7e83841ba0ac),(1393,0x7f01e00ec06e01a),(1395,0x28806c02a0130090024),(1396,0x98813805c01e),(1397,7382818854),(1399,0x1e20ee07403841920b0),(1400,0xf006a01f40da054),(1402,0xbe05b8298136098),(1405,0x700284136098),(1406,0xeb05f02f01760a3),(1407,69826371133531),(1408,0xff075839c1bc0be),(1409,68726725288027),(1411,0xbe05e02ec14e0a3),(1412,0x7103781b009e030),(1416,0xea06a01c40da054),(1418,0x2600e006e03201880b005001c),(1419,0x150098048022810805801c),(1420,0x2000e105f02f016009d),(1421,68726725288013),(1423,0x2000ed06e82f81780b8),(1424,0x2000df05f02e016009f),(1425,0x2000f107703a019a0b0),(1428,59379802611780),(1430,0xfa03801a80c803a019),(1431,69825498406943),(1432,69825498374175),(1433,0x6f01c00dc06402f),(1436,68725986730013),(1438,0x7d01c00d404801d),(1439,0xfd07582f81760ad),(1440,0x7883b41d609c),(1441,0xeb06602ec15609c),(1443,0x7883bc1d609e),(1444,0x7f03e818409802e0160078038018),(1445,0x4001e20e106f037019a0a0),(1446,0x6f82f017609f),(1447,0xbe05e02ec14209f),(1450,0x2000f107603a019e0b0),(1451,0x2000f1074037c19e0b0),(1452,0x2000bc05c02c013a099),(1453,0x7c03c41c20de06e03501a00c8),(1454,12818833518),(1457,12282224793),(1462,0x61028812e095),(1463,0x7803a80fa03c),(1464,7248633924),(1467,0xfe07501f80fa044),(1469,0xf1070834417a0b5),(1470,0x1e00ea05d02d80fe05e),(1471,0x2000f105e02ec15e0a0),(1474,0x6f833c1880c3),(1475,0xf1077039c1920c6),(1476,0xeb06f833c1740a2),(1477,0xf107703ac19409c),(1478,0x1e20ee07582ec14609c),(1482,0xf204901800a4048019),(1484,0xb605402600f2039),(1488,0x6602f81760aa),(1491,0x3e01d80e006e026),(1494,98967321780281),(1495,0x7d03c80ec06a029),(1497,1884259),(1498,0x7303500c6054),(1499,0xe606a01500a4032),(1501,53332018872397),(1502,46734747705364),(1503,0x1f20e105c0264128088),(1505,0x6f02700f80700370190078030012),(1506,53881573171253),(1507,0x5d02b01560a7),(1508,0x8a813005801c),(1510,0x1fc09c04c01f80ec05801c),(1512,0x6c03001500a204e026012005201c),(1514,0x7f01d80e006e016),(1515,53332421550100),(1516,0xc205b02a814806a019),(1526,58829979541554),(1527,0x2000f107703b01a00ad),(1528,0x1f00e006d035013005801c),(1529,0x2000f1074037419a0b0),(1530,0xc6816c0a6022),(1533,0xc281540a6022),(1534,0x6102d815406a019),(1535,0x7f038819c076037),(1536,68727060832341),(1538,0x7901d80d405a029),(1539,0x18903081740aa02c),(1540,0x1e00e607001fc0de060),(1541,0x7f03881ac076037),(1542,0xf107583a01ce0c6),(1543,50033483989069),(1544,0xf205b02a814807603801a80c8052024),(1545,0x1e40b605501d80e006a029),(1547,0x3801b80c805e016),(1548,59378191736873),(1549,0x1e20e106e036019a0a0),(1550,0x1ce0ce05d829014609e),(1552,2072660),(1553,0x18802f814407e02e),(1554,0x500248110052019),(1557,0x5501d80e006a01d),(1560,1917027),(1561,59379332751396),(1562,69825498677327),(1563,0xc481540a6022),(1564,50583239565331),(1566,0x6102a813806a02e016008803c01c),(1569,0x30815409c02e0160078038014),(1571,0x1f80e603e0154092024),(1572,46734143701000),(1573,0x1fc0f007502d00de034),(1574,0x1e00e605a01fc0de034),(1575,0x7502d00c6034),(1576,68727060471853),(1580,0x1800ba05a02a013005801c),(1581,0xa8813005801c),(1584,0x1e00e606a01fc0de054),(1585,68727060521005),(1586,0x7003441960c8),(1587,8389042221),(1588,8389091373),(1589,0x18903e813007601c),(1590,0x1fc0fa06102f017007601c),(1592,0x18803f813807e03b),(1593,0x7d01f00ec06402d),(1594,0xa2813005801c),(1595,92366225334325),(1596,68725986779165),(1597,0x7501fc0e205e),(1599,58830784970802),(1600,0x4c00e003801600a4048008),(1601,69826572542014),(1602,0x10007e82f00da05d),(1606,69826572148783),(1607,0x14a02d0138096045),(1610,13624737991),(1613,0x7f03e81c40b603b),(1615,0x6a01f40ba05b),(1618,8389402701),(1620,0x5e02e016c0aa01a),(1622,5503361059),(1626,0x6c01e00e006a024),(1627,0x12a01d00b0056027),(1628,46734747664413),(1631,0xcf065830c1580ab),(1633,0x7e03b41d409d),(1636,0xaa0450160088038012),(1637,0x10007f83ac1ce0be),(1638,0xfd07883b81d60ca),(1639,59379332751380),(1640,26106159122),(1642,59380205002793),(1643,0x1f80ea05a02a00f806c),(1644,0x7f83c41ce0b7),(1647,0xec075839c1760af),(1648,0x7f01c00dc06402f),(1649,0x78839c15e0a9),(1653,0x1dc0e705f02bc1540a9),(1654,69826572460111),(1656,50583642480660),(1657,0xf205501e00d4064019),(1659,0x5f02ec16a0aa),(1660,0x7e82f81760aa),(1661,15704498285),(1662,0x8003f41b806201c00d4064024),(1664,0x7683501900c5),(1665,0x1fa0f107703b01d00e1),(1666,0x9803d01d00d005801c),(1667,7181320242),(1668,0x1fa0f107703841ba0d0),(1671,0x8d01700b605202500e8038015),(1672,8389451853),(1673,68724644552745),(1674,0xde05e02d814809e01a),(1675,0x18503f81bc0d601e),(1676,0x10005e02ec1700af),(1679,0xaa05302700b804401e),(1681,0xfe06002d00f805c01e),(1684,0x1d80eb07302a014e0a2),(1686,68725584338964),(1687,68725584339004),(1689,0x5400e00600260124088008),(1691,0xff07703781760b7),(1692,0x7d02d815409401a),(1694,0x5c02a814806a01d),(1695,0x6240e206703081540a4035),(1696,0xff07e83c41bc0be),(1697,0x10007f83b81760b7),(1699,4899495972),(1700,0x6102a814806a01d),(1701,0xaa04901c00d4052014),(1704,0x1f20e105b0278132088),(1705,69825095778335),(1706,68725584134173),(1707,0xf1077039c16e0a9),(1708,10403119255),(1714,30789882634260),(1715,0x7382ec16e0a9),(1716,0xd806702e015406a01c),(1717,0x980420148094038012),(1718,0x3f81f409c04c01f80f407602c),(1719,0x24c06601700ac050027),(1720,0x3c41ce0e10648318188088),(1721,0xff075839c18c0a6),(1722,0x7901e00dc06a024),(1726,0x3c41dc0eb070834016009c),(1732,0x7f83f41ce0af),(1736,0x4001e20e106f03701aa0c9),(1743,0xf007502d80da036),(1744,0x2000e105e02c0152099),(1745,0xd40618270130095),(1749,0x13806c02e014009c04401e),(1751,0x3a01cc0d80680338192088),(1756,68726725238869),(1757,68725181423645),(1761,68727060783189),(1762,0x7382f816e0a9),(1763,69826572116015),(1766,0xba051827813809b),(1770,0x1e20ee07603841a00b0),(1771,59929893904416),(1772,7248601156),(1774,0x1f80ea07003500fa03c),(1775,8523669551),(1776,0x7f82dc1520a6),(1777,7248076835),(1778,0x67032c1900c7),(1780,0x7f83c41d60bb),(1782,0xd405a028c138095),(1783,0xbe05c02dc1520a3),(1784,12684599404),(1785,0xee07603ac1760a3),(1787,69825901371471),(1789,0xc305d027813809b),(1790,0x7f01d80e006e026),(1800,0x7e03c01da09d),(1801,0x10007f83ac16e0af),(1803,0x5f02dc15e0a9),(1804,0x8003fc1bc0bb),(1810,0x5d0270136097),(1811,0xf005d01f40da03a),(1813,0xec07582f01760af),(1817,2039860),(1818,0x1e00e604c01fc0fa018),(1822,0x7f03f01e00e6),(1826,0xee074039c16e0af),(1831,0x70833815c0a1),(1834,0x3c41d80eb07083741600a1),(1837,53881573171255),(1840,15704498268),(1845,0x1e20ee07603a01c20a9),(1847,0x1d40e605a01fc0de034),(1850,0xf007503980fe06f),(1866,0x4001fe0ce05f02dc13c096),(1868,0x5e82d014a0a2),(1872,0x6701c00d406402d),(1875,0x19c0aa05302700dc04e01e),(1876,0xda04c01e80e806801c),(1880,0x7e833017a0bb),(1881,13691756731),(1885,15905824828),(1886,0x7503980a4032),(1890,0x7f839c16e0a9),(1895,0x7382dc152096),(1897,0x8003fc1dc09f),(1898,0x5d82dc132096),(1899,0x2f01700b505602a0144094),(1901,0x68832018e0c2),(1907,0x7783ac1ce09e),(1908,13825990839),(1909,16040845503),(1910,0x2000f1076034017e0af),(1912,0x5e02ec16e09a),(1915,0x7f833817e0b7),(1919,0xc400a0030009),(1926,0x1e20e705c02a414c088),(1929,68727060840484),(1931,0x1e20e106f03601a0099),(1932,0xfc06682f41740b4),(1933,12215083159),(1939,0x1800ba05a02a014405801c),(1941,0x4001c00be05e02c015209b),(1942,15704399940),(1943,16108044356),(1945,0xfc07803a80f8044),(1946,7181205540),(1950,0x1e00ea05a02a00e006c),(1953,17047478334),(1954,0xfe06782fc1740b6),(1955,0xd405a02a00a8025),(1958,0x4001c20dd06882f81780b0),(1959,0x7d035818806a029),(1960,0x1a80b603c8150072029),(1962,0x1d40e006a01f40d405d),(1968,0x5d0278136095),(1972,0x7802d015003b),(1973,0x7e03c01d406d),(1979,0xfe07803a80fc044),(1980,14966317118),(1982,0x55029011006a019),(1985,0xfe07002e81680a8),(1986,0xdb06102ec14409b),(1990,68726657818665),(1994,0xba05a02a0074025),(1996,0x7802e81680a8),(2012,0x1e00d405d02d0150054),(2014,0x6f833817e0ae),(2016,0xea05a02a00d8044),(2017,0x1d40e605401fc0de028),(2019,0xfc05a02a00f8025),(2025,0x1e20ec07383841a00af),(2027,0x1c00d406401f40ba048),(2036,0xe705f02dc15e096),(2039,0x78833816209e),(2041,0x6f82e8136095),(2042,0x1e20e106e036019209f),(2060,0xfd07883b01b80bb),(2068,0x7d03881b80d6030),(2070,0x1f80e006a02e80ba03a),(2072,0x1e00ea05d02d015006a),(2073,0xf005d02d0150070),(2077,0x7e03801a805d),(2079,0xe705f02e016e0af),(2082,0x7682f81760ad),(2083,0xf007503980fe03e),(2089,0x1da0eb06582f017609a),(2091,0x7582f81760ad),(2095,0x6602ec16e09a),(2096,0xb404c01e4072029),(2097,0x73837c19e0a6),(2098,0x7803a817a07d),(2105,0xc205b8288132097),(2106,0x5b01fc0dc03b),(2108,0xf1070834415809c),(2109,0x6702e016e096),(2113,0x5e02ec16e0aa)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready2 : fits4 (runProg 6 (evenMask 217) (yy_bank1,get4 yy_bank1 0) yy_prog2).1 yy_delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank2 : Store4 := carry4 6 yy_s2438119 yy_delta2
set_option maxRecDepth 65536 in
private def yy_prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fc1f185dd11d1 0x157427480e700fe 0x19dc27a809d1206 0x20c04e89031b72) (w 0x18d416a408389ea 0x1fc04184f5013a 0x6bc1a4800a813b 0x1abc1ba823d177e)) (q (w 0x1fc27a82fd1f32 0x20c073809d0042 0x494057400b86e2 0x1e5c0a7830b07b6) (w 0x148c71981d91aa2 0x39c04e802100fe 0x41ca005c00b0106 0x14fc08683d51bda))) (q (q (w 0x3c5c2f484af0966 0x1e4c01d84d51aa2 0x53c18580bf177e 0x7446a840af8a46) (w 0x3fe185814f0f26 0x4d41e087151e2d 0x2fc05780ff07b6 0x148c181814f0616)) (q (w 0x25405f40af8f26 0x2bc0054095828a 0x1fc041809d0042 0x2e39780e709ea) (w 0x3792021c0430581 0x1ac439407f83c6 0x1c341de4083914e 0xa1c6d0409d8772)))) (q (q (q (w 0x135477485d2815f 0x2d6205fc2ed09b6 0xa2c60b40e7860e 0x4361458d0681ff) (w 0xdd41de879908d9 0x4960a782f1068a 0x10a401884510971 0x2d045a3871717de)) (q (w 0x5344ee8092828b 0x1c244d689c10252 0x24e26a84db0f32 0x3aa2094c4791431) (w 0x1d243a68c6d08e2 0xfa0e8cabb0b8a 0x30d440b41d98412 0xc9410741e38a16))) (q (q (w 0x140c65c806e83df 0x81e2fb87a480df 0x8f66a089891ded 0x121a131c2e3064d) (w 0xa9c3a54265850e 0x143a153c60704f3 0x26b2160c5eb0b4a 0x5345a04227844e)) (q (w 0xbfc1dd42d58482 0x126c3d942d7850e 0x193432785f908d2 0x114465f800e85c3) (w 0x82410180e3007e 0x1d640d689d4801f 0x3d32071c7991a12 0x1e6468181e10e2a))))) (q (q (q (q (w 0x1c3c58c42f189b6 0x1e6407182f113aa 0x17941d6871c85e3 0x26ec2c484db0d22) (w 0x3382178c79905e2 0x2d2c0f042f78516 0x3bac2f242fd8f32 0x26ec2c5814d077e)) (q (w 0x1bf43cc869113aa 0xbd439b43038df6 0xb8e171832e8617 0x11d4612431f8712) (w 0x3344789432588e2 0x319c0ba8a3f045e 0x4060808008868f 0xdc66fb8c690a1d))) (q (q (w 0x3121c1cc79165e 0x3dc07a850707c6 0x204441c8341004a 0x301c77f40258452) (w 0x5bc124841b0476 0x26c46ec817502ee 0x3161f185eb098a 0x1bfc4b485690ecd)) (q (w 0x106c20b847107f2 0x5bc0bb8a3307c6 0x163207ac5eb1362 0x541728f7d1486) (w 0x26c40ba83e301ea 0x4c44bf40f58bd6 0x3864124c76f080e 0xe261a5877d06f6)))) (q (q (q (w 0xd2c1bd82491a81 0x362408342498f1e 0x35bc08d41078efa 0xf4e1bd8b008753) (w 0xd62cf80350ebd 0x386070859d129d 0x1ba1edc2910f49 0x1be3db8cc90f9e)) (q (w 0xf9e39186010a05 0xa4c01b80011785 0x11c021400193a6 0x10e6eb8b1a806f) (w 0x6640ad80050ca5 0x243c00588f0808f 0x2c1a005c72d0e56 0x7da0adc16505c6))) (q (q (w 0xe0407641f78636 0x14040348cc881db 0xe1c03b42e389fe 0x40419740778412) (w 0x2c4864101864e 0x1b34096803e8637 0x2a5c198890b13c2 0x13448481ed0e9a)) (q (w 0x83c01585b083db 0xc24490438782e2 0xc2656486111266 0x5c60b8838704c5) (w 0x19344478cd5114d 0x98418f42639592 0xe2c0268d431d2a 0x7fa01cc039007a)))))) (q (q (q (q (q (w 0xeac19343878f12 0xb2c168803904ba 0x7ac0da425d8716 0x7ae12e838b05a2) (w 0x34dc175869f0611 0xcbc080813104fa 0x13448181eb02ca 0x4061c582d10312)) (q (w 0x3cf403e8b0319ad 0x240c1b581318b66 0x6c40d48f6b009a 0x6c6080838b05a2) (w 0x3dac02681311205 0x4041c582d10352 0x33640d882010f12 0x1e1c01c41018202))) (q (q (w 0x4c40f68a408263 0x4c608082eb121e 0xc7c13083871a6d 0x134080838b007a) (w 0x1342d940398072 0x7ae1b58a4c8363 0x7ac3a4855700f9 0x3cf402689031bc2)) (q (w 0x56c0988f6b1bc2 0xe2c080803902e2 0xe9203ec1b1009a 0x6c403e8a95144e) (w 0x3dac01c817102b6 0x4041c5804d0262 0x177c0d681448073 0x3b4c053407d89aa)))) (q (q (q (w 0x7d43608ac307da 0x2ecc39441018f0e 0x290445b82930263 0x2320a2c1010d82) (w 0xb145d3803305be 0x27a425083650d76 0x214c3ce819514fa 0x8a451f89730f7a)) (q (w 0x2c0c63c89b70d02 0x13bc45b890f120e 0x1bac0a2872709e2 0x134481875b0c8a) (w 0x233408086c11482 0xce6f481f5120a 0x7d4360821b130d 0x2432026c6870ef2))) (q (q (w 0xce005804d0066 0x7a026c07f0c39 0x190203fc1e9060e 0x2c31e41018016) (w 0x56e0058642828b 0x25120b8c00b0a59 0x2c3cd41958016 0x7a6005830e8363)) (q (w 0x149a0f6c00b0a55 0x2c5ad42018016 0x2e00583f28437 0x240a12ec54f1205) (w 0x151c48142618a96 0x94c08c8b4884fb 0x28042b6856b18a2 0x266c6ab42c59502))))) (q (q (q (q (w 0x6ae0d5831a8597 0xe4a184c0331221 0x82c007430f8ef2 0x82e17f838e801f) (w 0xfaa18fc7870909 0x1e4416d432f8d92 0xd965588b1e85b7 0x41ea1c3c6c90b71)) (q (w 0x1e1c17d438b85da 0xe3e3c38a1885f7 0x9521c9c6310a51 0x3ba418542558c52) (w 0x92617582488617 0xd721d2c37d1c2d 0xc7c28a435d8f22 0xfae17a84c88757))) (q (q (w 0x9a20cac3590329 0xe0409442698c52 0xd6619c8d6c8253 0xa1f6c7451bb9) (w 0xbd423640038aba 0xb6616c82f687e3 0x65a17bc0050b95 0x120c13d4197851a)) (q (w 0xfce22b890284f7 0x240a1ffc45f1205 0x1174481440b889e 0x105e2ba89028823) (w 0x240a20dc5771205 0x15ec481441f8af2 0x109e2d389028847 0x240a214c5ab1205)))) (q (q (q (w 0x37c481442d8b06 0x36606c890281bf 0x240a069c0d31205 0x161448144358a86) (w 0x10ee2be8902886f 0x240a222c4591205 0x152448144499f0a 0x11462a68902889f)) (q (w 0x118222ac5310b69 0x14c407244578a62 0x26298800881cb 0xfc20d2c4e90349) (w 0x1c941db43f186ea 0xe8614783a0876f 0x9ca12bc2ed04ad 0x105c13e40c7818e))) (q (q (w 0x11660d7858e84e7 0xb94466801910f1 0x1e840c987a888bb 0x64e1fd8827105a) (w 0x3434684af08ad 0x7cc0d9865f0cca 0x6560ca8878801b 0x11421fdcb1111f5)) (q (w 0xca222bc27d1fe6 0x345c3b0445f81be 0x11a64e9894e88c3 0x26072800907c9) (w 0x185a235c42d0061 0x1abc68c83bb160e 0x9f2193c375064e 0x16640e844418882))))))) (q (q (q (q (q (q (w 0x11ae21b846a88db 0x10920fbc24b03ed 0xfa03fc28700fe 0x2d5430a85db16fe) (w 0x2b841428d030e42 0x92e3c8834b0eb2 0x109626a84270bc9 0x1e6421481470015)) (q (w 0x12dc77483be88e3 0x17442e68d09050a 0x11e63cc875915c2 0x36ba23ec1471335) (w 0xc221ec43d096a 0x170a240c41b0846 0x4b416844858eae 0x1236224844e825b))) (q (q (w 0x12462a88cf1083d 0x21aa24cc41f04f9 0x114224dc31b05ca 0x1a9437844a181b2) (w 0x127c2cf81928947 0x1ca454684eb09da 0xbf20c9c6a50c1e 0x136c7a28eed1f7a)) (q (w 0xd7c1a589d50192 0x9f217ec7991376 0x3de42f2449f87e6 0x1044213827c894b) (w 0x9f2255c481094f 0x104432e44af8816 0x39e1af80e6896b 0x15ac4b882210e95)))) (q (q (q (w 0x1bdc35589fb0ada 0x182a25ec4c514ba 0xf8440085f101fa 0x8844b880c714aa) (w 0x1cc1ff845081fb 0x1ce06c81cf0222 0x9ba088c149086e 0x9e4305426f8d56)) (q (w 0x27543c780e684f3 0x8943f640e7850e 0x1306302860b0be2 0x13163af87110b89) (w 0x13263c8841f0eb1 0x133632e83f30061 0x1d7a25ac6d30969 0x134e6e38b31046e))) (q (q (w 0x21211bc6ab046d 0xfcc123803f1d66 0x37cc32e841107fe 0x308c3b0408599be) (w 0x205226bcdc70ebe 0xfa26cc5690aca 0x337c369824708be 0x13be1a584ed810a)) (q (w 0x1c4c12384351295 0x13f221ac2110406 0x1adc3b042fd85fa 0xffc32e436f86de) (w 0x13ce2a2865c89e3 0x3642788b8d0891 0x13b61a284ec89e3 0x7940f38637003d))))) (q (q (q (q (w 0x1a2c72a83c283cb 0x106c24089ad050a 0x5341d18d7c83cf 0x13e6208827c8747) (w 0xcaa273c4e71215 0x1efa195c451131a 0x2cc5978c8d19da 0x141614682ad066a)) (q (w 0xc7228ac1af0095 0x12a18ec14f0a36 0x244227404b8342 0x147e1f984508343) (w 0x14ea291c9c51209 0x166448245278e4e 0x29940c3452b8ebe 0x7de0fb899e830f))) (q (q (w 0x13c627880df168d 0xca2296c3f308a2 0x56c30e453181b2 0x14ce6b986d10346) (w 0x3dda1edc28f07b5 0x1ae445f453591de 0x7da29dc8b31182 0x320c35184950246)) (q (w 0x3640e741f794d6 0xffc7588031091a 0x73e20f849907e6 0x1332246c9a9046d) (w 0x13a4607449592c6 0xfc06f844e8933 0x14fe36a86d3099b 0x107c29f82c7039d)))) (q (q (q (w 0x150e214803e839f 0x1b5429fc6d30a7e 0xd5406c834c8a8f 0x109c1638495007e) (w 0x107c0e785470852 0x32b436f81f6839f 0x152629281f68a8f 0x6622a5c427007d)) (q (w 0x10a4227415d82ba 0x153620f819981be 0x28c22a7c5ed11f1 0x152c227455b99c2) (w 0x27543aa80d9069a 0x149a1a6c54d083e 0x1a462d4527888e 0x85c1ee896880d3))) (q (q (w 0x1544570849109fe 0x13a42af8d3c8923 0x153636f8a3e8a97 0x263a2afc54b0932) (w 0x296422187c5196e 0x1b7c2a5855f0522 0x1ab427487290a4a 0x18242a58cc88887)) (q (w 0x341c14782910dbe 0x15d60ba84e90bda 0xa4466483b50c11 0x15de2a48922876b) (w 0x1076453841d1145 0x15e65228c8f022d 0x205a2bdcc6115fd 0x64c15e824f051a)))))) (q (q (q (q (q (w 0x17ac2cf859d0ec2 0x14c215ec0c513ce 0xd56163849506aa 0x127a298d0530941) (w 0x29242a6449f885a 0x15f675386968a9b 0x32a22c0c1730c0d 0x1602065c5010196)) (q (w 0x3cd22c0c5ed0ce2 0xa446648503054a 0x17b42928bfb0e52 0x32a152c54d0dbe) (w 0x15940c140cb89d2 0x10dc2168b428307 0x149468f87288a9b 0xc22b2c5eb1bee))) (q (q (w 0x160e24f844f086e 0x94c43b83c70cc5 0x12740c184ff0a6e 0x60e2cc84e90a16) (w 0x2d3405345858aa6 0x367c01188bc8b0f 0x152c394828b0522 0x25a41f382ae8047)) (q (w 0x61410387288b13 0x81e2a582a4830b 0x1f544a7808d01fd 0x166c08a85c6811b) (w 0x242460588b681ff 0x9f48228698822b 0x29ac641859506c6 0x162e1a587591212)))) (q (q (q (w 0x9f22c7cc310e51 0x2a6c5068595192a 0x78406989628b23 0x34e214849f089e) (w 0x1d6419480d112c5 0x23320f0c34b06f2 0x163a194c58b0a12 0x142627483798516)) (q (w 0x22dc19488f11142 0x75408688ae8653 0x1e44194893d118e 0xca648587330e62) (w 0x138a18ccc8d0631 0x22da2c5c06507ce 0x73c4a388cd0632 0x23c22cbc1ab0b7e))) (q (q (w 0x1ca44a789a90b16 0x162e450828b0afe 0x162a2cdc4e911e1 0x162e2cd85d91b8e) (w 0x1cc40d58597116e 0xca6194890b0e66 0x180c2cbca6f0eb1 0xca448845a78cce)) (q (w 0x22a408689368653 0x16ae2cd81ab0b16 0x1b603685251991 0x22dc0d5858b1215) (w 0x1cc4194841f0e66 0x2f142a343299222 0x23e41fd889f0bda 0x151e334854687f7))))) (q (q (q (q (w 0x1d64447866719a9 0x151c469834b1ace 0x22842c78725051a 0x16be39983290f22) (w 0x29ac08b85950881 0x242c08bc41f1212 0x3ba417c84f88883 0x3b3c6e283a5019a)) (q (w 0x23347b480cd8352 0x1ccc22081cf01a6 0x1b20e7c41f0652 0x140461c8f2f042e) (w 0x22842a88ae107f6 0x166c399890b0b5e 0x258a036c1cf0e62 0x1d647f482891632))) (q (q (w 0x1e441a58375167e 0x33442d442899d9e 0x2245e283e300a6 0x1da476788cd11be) (w 0xa2217cc2f31ace 0x16417a84911ab2 0xbe44b688cd1036 0x32b447884990a96)) (q (w 0x166c3c8890b1142 0x1cc4194873300da 0x168c246406d839e 0x1d8c3b088f100a6) (w 0x371476783630112 0x166c450824d178a 0xb4c02c890b119a 0x1cc43c881cf00da)))) (q (q (q (w 0x14e48883290e66 0x242c45b85ab022d 0x2bd2036c7310e66 0x206c02c818905ea) (w 0x24b446989e706ea 0x45a044cbc50a8e 0x2b243c880890b36 0x1b4399890b1142)) (q (w 0x1b648880530e62 0x258c25180e912e1 0x2a0c1a584c90cce 0x145c35287b5119a) (w 0x241c2c5817b17fe 0x23c445b88a11766 0x226399890b0356 0x13244b180d90a61))) (q (q (w 0xc6420f88cd0696 0x22439388b70b36 0x1ccc48581ab0b7e 0x8240da8af48113) (w 0x33e457e82f505e6 0xd2c1ba881b00b2 0x3a620f84a680b3 0x45e4508bb31789)) (q (w 0x3a44b683a5007d 0x166c450841f01a6 0x1ccc08b40e98e66 0x1e4402c88cd01d2) (w 0x1cc403680530112 0x130c64140539222 0x8941a1405991f2 0x1d1403284e3055a)))))))) (q (q (q (q (q (q (q (w 0x20c5de88e680db 0x16a40328cd08113 0x15f2032c3e3177a 0x18444dc8a8d0246) (w 0x229444c8a6d189a 0x2b840f081d881d3 0x1e441238b3f19f2 0x5ee8308886822f)) (q (w 0x22da0dac6e1119d 0x148c3ae80d781ae 0x8ec66741cf8a56 0x256445189850a0e) (w 0x766492886f11c6 0x258c01882030869 0xfa101c437085a 0x1c040f084a10822))) (q (q (w 0x786101875112c6 0x12842c184110b0d 0xae1a5802b01b2 0x249445d8319119d) (w 0x239c0418cce8477 0x2a141f387288513 0x228c4c2828b055b 0xbe60d588bb10de)) (q (w 0x32c3af87db046d 0x154c2cc850b0306 0x13320c1c4e905f2 0xb1c24a42f989f2) (w 0xbe45a684070056 0xae10181e11c56 0xc441a588f10306 0x60e322873100a6)))) (q (q (q (w 0xaf20f0c3ff04b9 0x235444d88d10d4a 0x6e4292819a8407 0x228445b875d11e2) (w 0x1a943e187f301ae 0x323483a8b2f19da 0x73c11d890b119a 0x6ac0dd8183128e)) (q (w 0x15da06bc73100a6 0x248c27088a30dbe 0x136409e4183924a 0x33cc542813f044a) (w 0x21cc453828b03f6 0x6ac3a28a6b117e 0x8943588c42827b 0x22c542813f0ebe))) (q (q (w 0xa2c0fd806b19e6 0x230449b88a910ea 0x152209ec1ab027a 0xdca09fc6690dbe) (w 0xa2c035872905b2 0x24dc45488750bda 0x24220cdc1ab1182 0x16740cd88a1027e)) (q (w 0x23c40c1813d0b3e 0x1cc402981ab0622 0x16447d413d81ae 0x66c08a88cc80b3) (w 0x6d42cf859d00b2 0x1cc406b813d16fa 0xea202cc73300a6 0x37f45ea829306d2))))) (q (q (q (q (w 0x5740c940d797fe 0x22a40788874822b 0x4f6460889111f6 0x221a0c1c551089d) (w 0x1cc445088f103a6 0x114c4bb419b80b2 0x21fc03582c3036b 0x66c45a889910c6)) (q (w 0x1cc409e80590e62 0x14e202cc73300b2 0x32a09ec4e90aa6 0x154c59884d30fb6) (w 0x66e02989048197 0xaa065c5990195 0x32c610402b8696 0x14c01583110336))) (q (q (w 0x1ccc0d541b9916e 0x30642098016839f 0x2cc01381c90dee 0x3dc40883430442) (w 0x5d416187bf1aea 0x371c3a2828b0afe 0x1bbc33c835a83a7 0x5d40e986a913ae)) (q (w 0x222c39988a30516 0xc4404f87451176 0x22140e9889e83f7 0x1764065873103a7) (w 0x26a211dc311013e 0x30dc6a4872900da 0x442036c28b0a4a 0x258c27741118696)))) (q (q (q (w 0x3a4408806c857b 0x2cc40e987bf129e 0x44415e8ced1b8e 0xc4404f823b0e62) (w 0x14c02c81b903f6 0x3a60e78733116e 0x267c531815703ed 0x1e3427088a30dbe)) (q (w 0x166463d41119246 0x15e445341578222 0x253c408883700da 0x371c59887bf0f52) (w 0x55c39888f119da 0x55e02983110222 0x55c45f813f1131 0xc440d5873111e2))) (q (q (w 0x22fa074c73301d2 0x3a44854157840e 0x2a6c06584c281d3 0x232a065c599138a) (w 0x1fcc06b889b00da 0x253c3e188110fb6 0x33b46e381210f7e 0x241439880cb0376)) (q (w 0x14c07481ab128e 0x1ca4032873c80db 0x12c42718bbb1a92 0x3ee4440889b1aea) (w 0x1d1403687d91f2a 0x3a40d58947120a 0x1cc40298059013e 0xccc0bb8ac080b3)))))) (q (q (q (q (q (w 0x2cbc6768525187a 0x226445a8c2b191a 0x241439880591162 0x16602980e90356) (w 0x162032cc2b0549 0x378a02cc90b0e66 0x2f341b68dab0cf2 0x17ac4dc89e70b4a)) (q (w 0x36aa036cc8d0f6a 0x2a342d2824f0246 0x30242f589b915d6 0x14940ec87691242) (w 0x21bc45188f505ca 0x1412065c1bb0576 0x21ac0358ccf05ca 0x228446688df11e2))) (q (q (w 0x35e17987691ace 0xd2c015813d11e1 0x1ac2828cce81d3 0x3184466887111ca) (w 0x35c3af8a8d189a 0x313417288708247 0x35c3af8a8d0246 0x323417285648247)) (q (w 0x241c478886b0296 0x48c2cf88cd1142 0x48e17980cb01ae 0x1ac2928c370559) (w 0x23346388871051a 0x1d8c5468c4d18c2 0x5de67680d70ebe 0x1b20dcc2031195)))) (q (q (q (w 0x21a444f88f71486 0x33cc1998c4280db 0x73e1468c2b00d6 0x2294536811515d5) (w 0x73c4384115989a 0x1b408a828d0aca 0x6e464687c30fe6 0x6ec15d81770b3e)) (q (w 0x3a4091840f01ae 0x1cc417980cb19da 0x227a036c05300b2 0x279a08ac86905ca) (w 0x2294536819302ba 0x21c42f5819282bb 0x4540ae82e5051a 0x323459787c30fe6))) (q (q (w 0xaec676806d119a 0x48c20780d70376 0x1cc417980cb01d2 0x116a036c05300b2) (w 0x1ac0ba82c30962 0x21bc45188f51116 0x3ac1aa40cb82f6 0x1d8c129869f03c6)) (q (w 0x35e1ba82bb0ebe 0x35a074c0d90579 0x14c40d80e90b32 0x2a1403581b481af) (w 0x3ee444088651136 0x127a074c17b1f2a 0x258c018865d096e 0x3ae06f80d9007e))))) (q (q (q (q (w 0x3c075813d0af5 0x2cfc67c80d70412 0x3a41a583751036 0x16403687d90196) (w 0x192036c0530e62 0x228c47a811105ca 0x15e2032c92310de 0x32e47c884915fe)) (q (w 0x35e453841d0af1 0x30ac0e782a510e5 0x32344a787eb0196 0x15e2065cb2f19da) (w 0x45417288730abe 0x1efc3f580d70196 0x23346468b2f129e 0x83a088cd6719da))) (q (q (w 0x33e40b589531bde 0xd2c1ba881b15f6 0x1fac06b411585e6 0x33b40dc8c710196) (w 0x44408a8431208e 0x1cc4036805900ca 0xb9443940cb80a6 0x31c43f580d70af2)) (q (w 0x33b482380cb119a 0x16408881c3022a 0x14c398806d00ca 0x25dc55f84d88197) (w 0xb0c53c81750e4a 0x1d1409f8083111e 0x267c45340d782f6 0x33e40f880d71896)))) (q (q (q (w 0x1f64074837511e2 0x16403680650196 0x3aa032c0530e62 0x2cfc67c8209001e) (w 0x12e2036c3751036 0x237c25d89070806 0x46401f8a010b92 0x1a943b188170226)) (q (w 0x3c34f86ab0d52 0x2bfc2cc84550412 0xdd440d806d19f2 0x16446682bb0622) (w 0x237a036c0530336 0x1eac00a88f113ee 0x32345978ced0f7e 0x6ec17a809f0ed2))) (q (q (w 0xaa41e68bc48197 0x23dc5da875f13da 0x20a43df87ff18c2 0x33b46468b2f0f86) (w 0x3140c940d7913e 0x241c5d988a1051a 0x1f6406581bb01ae 0x14c0cd873100da)) (q (w 0x2332036c06500b2 0x267c48440c59ace 0xdd467c80cb83e2 0x23340368e7500b2) (w 0x3cb2062c059018a 0x101422283d507ae 0x5240d7907301ca 0xc2c76a86af16c6))))))) (q (q (q (q (q (q (w 0xbd41a5881b07e2 0x40c47ca8aa281af 0x33e473a80ca81cb 0x314072837501ae) (w 0x196036806500b2 0x31627383631b89 0x20dc484804713cd 0x1f0c3d489070fe6)) (q (w 0x2bfc6468b2f19da 0x6ec0628e751592 0xaec02980650fb2 0x11e0cd806d00b2) (w 0x2d2029c37519f1 0x1660b18211030e 0x1cda023c733008d 0x16602c80659dd2))) (q (q (w 0x11e48880471215 0xc040a4807b0181 0x12cc2998b8880db 0xe247698631007e) (w 0x1e43be86d10212 0x22d2060c1071b12 0x754060837902ae 0x11c45083d10eb6)) (q (w 0x2b2060c7310356 0x23d449080c58bd6 0x11c45083d11176 0x241c69f808c8197) (w 0x12fc61c8bfd01fe 0x251c5db88b70aa6 0xf443ad81d50712 0x11c06581ab1142)))) (q (q (q (w 0x75401188f0811b 0x2b2445083d10eb6 0x8e023808d040a 0x30648587310182) (w 0x1cc4065c1d50e51 0x396023875b01af 0x3a63be82f301d9 0x30407481d703d5)) (q (w 0x418c01f40c1808e 0xf443688ed3001a 0x360838d890efa 0x30400686191215) (w 0x392006c0471142 0xe2404689470256 0x3600680470e62 0x8a046c519087d))) (q (q (w 0x11c00680790e62 0x332c30c400d9216 0x304006877d0702 0x8e48580471142) (w 0x248447b8bd910e1 0xfdc1cc83c881cb 0x7b400e814513d6 0x384c0ea83eb01ca)) (q (w 0xf443ad83050e62 0x1dbc25b869f1142 0x3454c877d0702 0x3060608023008e) (w 0xe5c466828d01ad 0x3401180c11592 0x11c450877d0eb6 0x1ee2011c733001b))))) (q (q (q (q (w 0x11e3c786bf0d0e 0xd2c060c247077d 0x51c1bf83c081af 0xfc26a8a6681cb) (w 0xbcc1d280e5168e 0x3a634382870f1e 0x22ea075c34b064d 0x16144518921018a)) (q (w 0x3b627483c4818b 0x2ba011c0230635 0x2bfa07fc14f05fa 0x41e3ad89050e82) (w 0xbcc1a583751425 0x21c6328ccc8213 0x1a1c143878f0e3a 0x49c1e0408781d2))) (q (q (w 0x1e3c0438b4706fe 0x21e01182f3050e 0x2bec5ab8a1b04b9 0x39c50983c31dd2) (w 0x18dc4f8863b1376 0xe9417982870f1e 0x3d461b87ac81cf 0x52c4d8872902de)) (q (w 0x237c48288a111e2 0x1d6c39988cd01ce 0x39e3068ac90212 0x8c0738087020d) (w 0x241c18d80870e62 0x86a073c023059e 0xe9401f84d5084e 0xbcc07282db083e)))) (q (q (q (w 0x18a074c78f050e 0x2b2408488cd178a 0xb3c07380e90b36 0x21e39880870046) (w 0x2a6c2cf836f0ac9 0x241445b88a111e2 0x1cc40158947119a 0xae04387330356)) (q (w 0x1bac01580c511e1 0x11c3998645010e 0x1252015c0230e62 0x774069835f168e) (w 0x316343841f0992 0x34e2cd89470261 0x406426a86c31a11 0x31406980e7822e))) (q (q (w 0x1cc402386870056 0xae04380230e66 0xac0118047120d 0x33842bf85648057) (w 0x1c9c48288b71142 0xa9448440478356 0x11c48288a11a92 0x1ccc39881ab11e2)) (q (w 0x11e015831b010e 0x256c67081cf0001 0x23c454d859f0b3a 0x241445b88a106d2) (w 0x64a388cd0356 0x35c1238b4f007d 0xcbc0cf40d38696 0x1c0448380d30d92)))))) (q (q (q (q (q (w 0xa1c3c787310002 0x21c39980470636 0x1e3c07f40018046 0x14942758196808f) (w 0x13c39888f11492 0x13c398859a809f 0x1ca45218bd50116 0x233461888a110d6)) (q (w 0xac4a388b71212 0x1d6c02387330356 0x13e04380230002 0x22e1a5834d0991) (w 0x92c069875306a5 0xa1c3c7862b19c6 0x2424221890681a7 0x22c0698ac91142))) (q (q (w 0xc4439888f102e2 0x11c39981ab009e 0x21c015800105b6 0x4a2000c0230eb6) (w 0x1e3c11e83811642 0x8c14382f31222 0x1424478402b8002 0x22841e887310066)) (q (w 0xac3998911116e 0x2442015c0010046 0x8c0158001061e 0xa2c0ea8ebc808f) (w 0x22840fa873100f2 0x11c3998911116e 0x601180010056 0x40641df828508d5)))) (q (q (q (w 0x37c17a89d502a2 0xdd440d80eb01b2 0x3e0a015c78f0696 0x34a409640478002) (w 0x40c66680d5168e 0x14c80c8afd001e 0x11c1a583751036 0x8c00080330d0e)) (q (w 0xf440158f82801f 0xae00780230002 0x166c564814b0e51 0x11c1c087311392) (w 0xac00780230f1e 0x594142820e8057 0x2bec1688b7f077e 0x14c07582f51ab2))) (q (q (w 0xac1a583751036 0x3e011878f001e 0x1eec00988051901 0x3e399800e8057) (w 0x2a4022844712a1 0x78c65485370a16 0x27142a984e917ae 0x16643af86b104a6)) (q (w 0x3d1c09d8cd4809f 0x14e45a854f0516 0x1d14027889f110a 0x23e2027c1ab0002) (w 0x34375804f0b0a 0x40642a88538809f 0xc441a5804f0d0e 0x166c006800f008e))))) (q (q (q (q (w 0x163a023c911120a 0x11c1248033128e 0x11e006800f0b36 0x5d414585ed0145) (w 0x22ec45188f51246 0x1d7a027c1ab1116 0x12c2043c59d0d62 0xa92054c88702ea)) (q (w 0x242445080a91a92 0x402781ab0002 0x14c47c404f801e 0x1f64027889f110a) (w 0x11c1e881ab0e8a 0xcb2007c001001e 0xd2c27890190a9a 0xf440078f830d0e))) (q (q (w 0x1cc40068001008e 0x30e4664400d8636 0x36399800c801f 0x9c41ad83db1005) (w 0x2e541f083d90486 0x182446e8607038e 0x17b43a2857502ea 0x321427f40478b02)) (q (w 0x227427486dd07c6 0x40bd8047113e 0x1a027c34b0622 0x1d641ad85510a4e) (w 0x5d430386670cde 0xd2c18887450aea 0x30c3c888a10bda 0x1e44027840f1036)))) (q (q (q (w 0x1e000817b0dd6 0xfc38584b30871 0x3441eb8b7f077e 0x275428182f1029a) (w 0x28f42a890190606 0x1374035834b0f22 0x22642ba88b4809f 0x15d44304007800e)) (q (w 0x1e003805390d2 0xdd440d804f0111 0x229c45f887309d2 0x400e800711f2) (w 0x290c1f0802a800f 0x15d4023860911ba 0xae2c085ed02ea 0x4c69980690a05))) (q (q (w 0x22742748a4907c6 0x5ec2c0802b113e 0x2fb458b402b8002 0x232c337828d1486) (w 0x5d42ba86090c0e 0x103c03185810bda 0x1bac00685bf0056 0x34003800102f6)) (q (w 0xa34542402b80a6 0x229c469887302ea 0x34003802b11f2 0xeba003c00102f6) (w 0x442f801d009e 0x1ca424983751036 0x21f444285ed09d2 0x4003888f10fe))))))))) (q (q (q (q (q (q (q (q (w 0xd742d34007801a 0x22d446582f5051a 0x5d42ba86090c0e 0x17b40a787911142) (w 0x1c0008bad001a 0xa3461889aa8057 0xac47c88a711a6 0x11e17a83268057)) (q (w 0x11c45a8575117d 0x1e44015834b00c6 0x4443800d000e 0x229c0788872800f) (w 0x166c683402b91f2 0xac031828b008f 0xcd45e486848057 0x182456082af07c2))) (q (q (w 0x13e0ba85ed0b02 0x11e15d8947008d 0x234c0ba84e91821 0x251c02388f9114e) (w 0x11e00382bb0356 0x28fc1108c33002d 0x138c1558cd106b6 0x23e405184990a96)) (q (w 0x5d4145859b021a 0x27c02383111142 0xaec0d587450056 0x51c1de4017800e) (w 0x11e123803f0057 0x21f444285ed0159 0x40038017111e 0xa340ba80a2800f)))) (q (q (q (w 0x3404588cd00c6 0xa3467e40178bda 0x17b400b889f1e8e 0x233420f87910002) (w 0x132200bc00d0116 0x138c1988cc90fca 0x30ac0ba8c051582 0x5c47c88a70a4a)) (q (w 0x5e006808b119a 0x14e000824d00c5 0x44438007002e 0x135477440078636) (w 0x5e3c884790bce 0x2840318c130189 0x1a1c0734069801a 0x1a1c3c885968113))) (q (q (w 0x224466828d02ea 0x175c5a380e28117 0xefc00b847906fe 0x3243c886871caa) (w 0x2f1200bcae1050a 0xdc03887cb19a2 0xa3456082af066a 0x22d40f4809f0b36)) (q (w 0xf0c1df8363002e 0x32457082851caa 0x18c03481750116 0x31434387910002) (w 0x1c0068089119a 0x444380a100a6 0x639987310046 0x2a003c4e91cb5))))) (q (q (q (q (w 0x15d421481470902 0x1c8444a803f050a 0x199c67d83871fa6 0x426e86290f32) (w 0xa3c1488cc8801b 0x221a00bc7290a22 0xe4c00685ed19aa 0x335439282c2801b)) (q (w 0x24ec447808319f6 0x360008393001a 0x23e42a78f4f11fd 0xe4c450800d110a) (w 0x18ac516400d8002 0xa941444023850e 0x33ec0bd874b067e 0x22147c688f8806f))) (q (q (w 0x8c48788a1006e 0x36000800d003e 0x44568db9113d 0x14e0ba81c4806f) (w 0x2212031c001112a 0xdc0318db900a6 0x25c0a381390852 0x9ac3338b41019e)) (q (w 0x10040c481af0456 0x391438f87171dd2 0x13741978b870f46 0x5ec35f87990c52) (w 0x3420484970812 0xbcc07282ca801b 0xc6a01bc799050e 0x4487400d801a)))) (q (q (q (w 0x140c1db801680a7 0x5e0358d6517f6 0x39842b78a3f10d6 0x6ac3a5833d067e) (w 0x2284478805319f6 0x6b4212854280c7 0x9fc0188481029a 0x1374577840d0432)) (q (w 0x1a63cc86bf0c52 0x1ee43338ccf11bd 0x1afc6968069092e 0x14c435806b0f32) (w 0x23c4450800d00c6 0x18e1a480c0801b 0x22b467d8c4f1465 0x5c51f406b8002))) (q (q (w 0x1c62a8842a802f 0x22b40358e61113a 0x932035c00d0002 0x398201bc1ab006e) (w 0x3f02038c00d00e2 0x20e67d88590e7e 0x1d2c198830704c9 0x34038808319f6)) (q (w 0x1a2035c05300d6 0x1ac006809f0c46 0x195c43f407180a6 0x351c4b4408385b2) (w 0x221c46f81751a96 0x319c0548525073a 0x1ee41988eba8113 0x343cc8089015e)))))) (q (q (q (q (q (w 0x228401b806b0d7e 0xe32006c07100a6 0x344c2718a3f1992 0x5d42928c671b76) (w 0xc6c00688f0806f 0x2fec1da8728801b 0x319c6dd8a17147e 0x17f400b887080d7)) (q (w 0x1c8c39285eb073a 0x319c6dd852500d6 0x228400680530936 0x10ac5588692802f) (w 0x1c6169824d04ca 0x18dc00d843d0645 0x6e29084dd111a 0xdc00d85eb00d5))) (q (q (w 0x1494035401b8a4a 0x3400d8052806f 0x5e450801700e2 0x1ac656858d11bd) (w 0x14c48385eb1b76 0x3445080170037 0x3645a084f0801b 0x1ae5e28864802f)) (q (w 0x1052006c00d11e1 0x1e7426583d907f2 0xa60148a3f107a 0x1ca46338dbb0769) (w 0x3418d40718a4a 0x1c94038890e801b 0x2284044c0010e4e 0x23646b388c48117)))) (q (q (q (w 0xe742c440a18002 0x1afc04240a38bde 0x1d2473086670153 0x1ca481d88cd09d2) (w 0x17c405140ad8002 0x319c05680a38e46 0x228404580530032 0x15a451f408b801a)) (q (w 0x4642858bfb0de6 0x15943948ea10b3e 0x17ac2928ddf0112 0x44a489331252) (w 0x1c9439380708113 0x1c4051803680e3 0x226044807198ce 0x1b7c2a5800f09fd))) (q (q (w 0x24a449d8553195a 0x36e2007c00109d2 0xcc00780a399f6 0x2284045808907a2) (w 0x25da007c8f1001a 0x143a044c567053e 0x142c6b486831bee 0x24142b389071b76)) (q (w 0x22840d5824d0726 0x32a045c00f001a 0x24ac49a80890bd6 0x9341c980530116) (w 0x3400781ab1142 0x2265238872801b 0xcc474c8a7f10f2 0x1e1c1c085131bde))))) (q (q (q (q (w 0x18dc143800d0066 0xb4c450824d05ca 0x23c4000800f0356 0x22840388052801b) (w 0xb2c1bf82b6801f 0x6c011801f0352 0x6ac00688a1049a 0x3618d88f1001e)) (q (w 0x3c0d583930499 0x1e0413c401b9142 0x359c02980191c4e 0x3400781ab049a) (w 0x38f4007c01b1142 0x1e400dc001001a 0x17ac01b88a08047 0xf442ae89fb125e))) (q (q (w 0x34011801b00a6 0xd8408786e2806f 0xef4140836b0b76 0x1ac0a7851d08ce) (w 0x9dc01c83811592 0xb4c0d5824d05ca 0x22840068023006e 0x6c1e884e90f12)) (q (w 0x168c29e401b8002 0x8e161844b008a 0x22a200dc01b11e1 0x445688a31802) (w 0x3e00788f0806f 0x6c00782b51251 0x38f2035c001001a 0x1ddc16440718002)))) (q (q (q (w 0x15746568c670e92 0x1ac03883d109d2 0x34007801b006e 0x1ae2748184806f) (w 0xe7c1e8855700a9 0x3c01b88f511fe 0x36000800d0036 0x253c11b89d7156d)) (q (w 0xa2c0908dc7001f 0x36006831a8037 0xde26e86290e2d 0x266c12a8fef15dd) (w 0x14642158ff5003a 0x89462c408b8c52 0x2b607d86071522 0x118c2128095007d))) (q (q (w 0x1e6417a814f0a36 0x7242098bd0812b 0x894136860b0dee 0x326c1c885611a0a) (w 0x19dc3a580fb0bb2 0x4842ad40c193f6 0x46c5ea40c386d2 0x9c0fc834106d2)) (q (w 0x1f4c40987f70ae6 0x17c4090800f0fb6 0x19dc05687250bda 0x534031400f81f6) (w 0x106438f803109aa 0x12423e8322804f 0x31632c894a80c7 0x32607c80fb0565))))))) (q (q (q (q (q (q (w 0x23631484dd0119 0xf6c1ad804f0e51 0x2344768d470026 0x182464083d70022) (w 0x1eec3db85ed100a 0x44a084f517e2 0x21e428d87f08023 0x13e000805d00ce)) (q (w 0x19e4e2825303c5 0xe842f88b950709 0x9c40e2819d000a 0x221c002c175048a) (w 0x1edc3fa88051042 0x1a3c34186810f76 0x183400684f500a6 0x1272046c2bb1142))) (q (q (w 0x1d1c4a78bf50b42 0x7146ba857f0316 0x25cc3368175000a 0x9c43db88210fea) (w 0x1a3c34087bb100a 0x14c04188870d06 0x183400684f5011a 0x34543af40839142)) (q (w 0x27e44a780450b42 0x9143918cd10afe 0x25cc0ba8cd5000a 0x1eec40287f5147e) (w 0x158463387b71042 0x13d444387490ac6 0x3404180530c1a 0x1d1c68740059142)))) (q (q (q (w 0xe8416182ab17ea 0x5d46a3801307b6 0x1e9c3ef87b7175e 0x1166898c670d1e) (w 0x39aa002c0051221 0x18ac3338cfb0d7e 0x1afc11c80268107 0xa1c3cc8909119a)) (q (w 0x13d4116890b0c56 0x9e2df8019001a 0x2c0c2ab86670989 0x14ac291875d120a) (w 0x236143862b004e 0x25cc2bf8c35129d 0x166465288c104a6 0x23544928d670aae))) (q (q (w 0x640028027011a 0x14c4508c670d1e 0x13d42df822c800b 0xc2449e8949001a) (w 0x24aa013c0011142 0x9c00089491606 0x25244a1830919f6 0x292002c001000a)) (q (w 0x13c43c8a790026 0x9e0008417012a 0x23146ba80f713f1 0x42013c001004e) (w 0x465ca8223064a 0xfc1988b7f11b1 0x16542148d751536 0x2545118425118a))))) (q (q (q (q (w 0x43cc8417029e 0xf8411087b6809f 0x378c60c8cb50f4a 0x6545ca822f0022) (w 0x351c013804f10f2 0x8444a8fc711da 0x4600084170116 0x2cf40428c591525)) (q (w 0x23240ba8d130d7e 0x64116888311ce 0x214466402798ce 0x13e3338cfb0d7e) (w 0x2dfc77881e9008d 0x53406c842500e6 0x220435f82390062 0x11941f08d131f82))) (q (q (w 0x9c3a5833102ce 0x319c00c87990b7e 0x4400c804f0e92 0x3420b84f50116) (w 0x21466f853e8023 0x1d240648c58804f 0x344c49b80270cce 0x22440ba822d18ce)) (q (w 0x228427a89412066 0x3400284170b7e 0x1445080110002 0x344c63a8ae68023) (w 0x3ec633888702ea 0x222a023c74b0e92 0x2d22039cca51a26 0x91401a80138026)))) (q (q (q (w 0x221c0ba8f8d1902 0x28fc3dd8853100a 0x3ec023807302ce 0x319c02787490e96) (w 0x183400684f500a6 0x443ec80051142 0x23639c8ae68117 0x214333801315cd)) (q (w 0x1efc2ce875f0d3e 0x201441080351902 0x28fc3dd87b710a6 0x1cc59c8245126e) (w 0x24940ba8f8d18ce 0x22c4a090331122 0x183400684f50022 0x4600080051142))) (q (q (w 0x4e333802719f5 0xafc35f8363066d 0x6240d388b71212 0x11cc305816900fe) (w 0xcc405681670e4a 0x1d24633874b045a 0xa1c31585bf09ea 0xb3c041841700c6)) (q (w 0x199201ac053001a 0x8c4773844907fe 0x1a7422f8afd0656 0x28c401383631c22) (w 0xcc4306822d126e 0x1d243a5816708ca 0x16fc00c88d50026 0x33842bf800118ce)))))) (q (q (q (q (q (w 0x23546b388c10516 0x3420b84f50032 0x4e482803500a6 0x2d0425080d90189) (w 0x233448480a90d12 0x1efc07089d306c6 0x25cc45b8b3105b2 0xcfc0098ca5147e)) (q (w 0x13c3a4874b0aa2 0x242c167801918ce 0x4400288a100a6 0x5d413740059222) (w 0x131c5738ab70dee 0x1edc402883b1042 0x27ec2b087bb12e6 0x314434785d90cee))) (q (q (w 0x334401187be8023 0x9146a387230e4a 0x4e417817519aa 0x15841168a3f110e) (w 0x13d433b89fb0022 0x314434785d90b7e 0x19f42b087488047 0x2284011800c806b)) (q (w 0x22fa011c053000a 0x22da027c8d31ace 0x8dc2bf88cd1ace 0x25cc40080c70de2) (w 0x314434780190cee 0x1402980351142 0x42011c0230376 0x4c44540118722)))) (q (q (q (w 0xe44008822d147e 0xd43478c510cee 0x6c45d40118bb2 0x314440389731ace) (w 0x27ec01a85570ac6 0x8c02980110cee 0x14450800d09ea 0x59c2398fc08023)) (q (w 0x13d47b58b6f1cc2 0x462886eb001a 0x104412390448027 0x1a7c01388550d3a) (w 0x11bc68986ef1102 0x27ec3a5816708ca 0x3144375896d0cee 0x105c00980010b7e))) (q (q (w 0x1445084f50b7e 0x4e029800d0022 0x3427a840f008d 0x8dc2cf82c48037) (w 0x23425e8a5d068e 0x1edc4b988210036 0x1cc3a58167067e 0x3427a867713f6)) (q (w 0x140298c510022 0x2ba2009c0131142 0x1aac35480c70242 0x11bc55b86f7009e) (w 0x2b40b3822d0e4a 0x27ec00c8c5116de 0x43758f6b0376 0x14450800d09ea))))) (q (q (q (q (w 0x16fc00980530022 0x6041be81788037 0x15fc020803f183a 0x10443df8cd10226) (w 0x5a442a87ff07fe 0x1aac354826b018e 0x2adc37b860b0d3e 0x59c793846508e6)) (q (w 0x31443a580ad067e 0x3427a867713f6 0x14c00286eb1142 0x6c2df80130376) (w 0x22da00dc0010022 0x170434f84d313c6 0x201406386f70de2 0x241465287bb12e6))) (q (q (w 0xcfc62881bb0c62 0x2ba2011c6770e96 0x1aac35480c70afe 0x359c55b86f71176) (w 0x19dc0dd88071e4e 0x1704269402798a2 0x359c06388b30dee 0x1eec4b988c9100a)) (q (w 0x8c0138ca5097a 0x64628874b067e 0x6ec27a867713f6 0x4402980130036) (w 0x1600688a1000a 0x2ccc4b88b090d79 0x1bc2008c7bb10ae 0x461458011162a)))) (q (q (q (w 0x234a002c0051221 0x24da009c03305d6 0x64116801302b2 0x14450800d09ea) (w 0x201a009c5bf00a6 0xcc67d8b030b6e 0x14c002890b07a2 0x15540d940138026)) (q (w 0x56c437861f0616 0x103c1178041170a 0x30645738cd107ae 0x6e445817519aa) (w 0x6ec6b380111175 0xdec3688afd0036 0x1e4403892307a6 0x1edc51f83311042))) (q (q (w 0xe44347874b045a 0x14c33b803518a2 0x3427a80130dd6 0x22841e8875b0c1a) (w 0xc4c18b4005800a 0x20d43a589970ec2 0x98c0c7818d1bb2 0x21f47378aeb0ebe)) (q (w 0x1445788a5114e 0x8b4447401199f6 0x4467d8ac919aa 0x142df800d09ea) (w 0x94401f401180a6 0x6646c88049084e 0x4e4668799082e 0x113c38c84271fdd)))))))) (q (q (q (q (q (q (w 0x6e0cc84f1168e 0x87408e8bf50a79 0x2094410876305ee 0xb0451f87b70b46) (w 0x13d420780130d1e 0x26d46888c670032 0x114640401382ea 0x25cc41788010896)) (q (w 0x5d4633868f147e 0x8c20b801a8047 0x4c08088df1a8e 0x5d45448667119a) (w 0x1bac00c864509ea 0x34442f585a50f32 0x140068887120e 0x14c00888a11c7a))) (q (q (w 0x464888001000a 0x13d4450822d1211 0x4e02985bf001a 0x6e057831d1d65) (w 0x8e63f8b2d0959 0x1d3a00dc7990035 0xa4415080290ac6 0x36c36f8a550046)) (q (w 0x241a011c9af02de 0xfcc0aa4027800a 0x113c22885d5084e 0xa60cc8017168e) (w 0x34442878bcd1aa5 0x10663485eb0b4a 0x104022c33b1aa9 0x1d2c1128606808f)))) (q (q (q (w 0xb541e040498d06 0x233445b82f300ee 0x2e82027c2870f32 0x375412084db0412) (w 0x1d8c1b1804e80c7 0x44c2d1857f168e 0x11c450868f0a1e 0x13e2f580490b4a)) (q (w 0x228400c80291199 0x14c006804f082e 0x4c00882870f32 0x1c1a008c911004e) (w 0x12b40b340138002 0x1d2c548816f01f6 0x19dc4fd852f139e 0x1c2014c5eb18ce))) (q (q (w 0x24b2008c0050022 0x13d4499822d040a 0x31dc027c0010b7e 0x21aa039c03319f6) (w 0x237c46680230036 0xf442df80191212 0x33ec375804f0bd6 0x14c03982fb0066)) (q (w 0x4400680051142 0x13d4014890a8037 0x14450804f0b7e 0x14c008801b001a) (w 0x154428f905e8023 0x97200dc2bb03c6 0x5c00d40238b2a 0x155c48488b7119a))))) (q (q (q (q (w 0x6e54e876303c6 0x13e21d86890a59 0xb042cf8b310035 0x446ef89051672) (w 0x244400c85eb0092 0x6e02980271142 0x6c00082b50ff1 0x248a00dc011000a)) (q (w 0x243c67d8b03045a 0x6c1e888a10066 0x400684f50022 0x1ce1e783d0804f) (w 0x13d403980291249 0x9c00d88a1001a 0x1415a40298022 0x9c01480111252))) (q (q (w 0xcc73040278002 0x155c4fd892f0053 0xf4401389331242 0x400280110036) (w 0x13c00b905e800b 0x6e3cc80628023 0x1a52013c0011129 0x434d404f8002)) (q (w 0x1ce000859280c7 0x252203bc00111d9 0x449440858002 0x23600089328117) (w 0x23fa04ac0011281 0x443c40a58002 0x31600088c48153 0x330a063c0010361)))) (q (q (q (w 0x478c40c98002 0x33e000902c8197 0x3cca068c0012075 0x44be40d38002) (w 0x35e00087b081ab 0x311a06cc0010ff1 0x402a40db8002 0x2e600080b880ab)) (q (w 0x5b2070c0010545 0x40d240e38002 0x3a6000825e81cf 0xad2075c0010be5) (w 0x470840f18002 0xe6000803881eb 0x117207bc0010c7d 0x1418d40018002))) (q (q (w 0x16642ab806681f3 0x974208847a80cf 0x3ba41e040ff802e 0x23d2083c799084a) (w 0x2cbc16041098aae 0x19c482410d98f2 0x6415d88cd0022 0x33ec56482a68023)) (q (w 0x3448880530022 0x4645080f90356 0x87c2f48ab11ba9 0x3ba426a800d0a36) (w 0x6ac27e80af029e 0x19e3cc828701f2 0x21cc3338b470035 0x411682a706ea)))))) (q (q (q (q (w 0x93414380e50b7e 0xb9405482d30f32 0x6ac00684f50bd6 0x21c407c824d00ce) (w 0x3e4172824d00ce 0x618d88a10022 0xe3c04d84a9014d 0x2a2006c2870f0e)) (q (w 0x32c05c800d0112 0x93414385130662 0xe445082d305ca 0x6ac1c087870066) (w 0x3618d800101f2 0x407c831f0355 0xb3c5d64001801a 0xc6c00080f90356))) (q (q (w 0x3628688ce8003 0x25cc4b884d70de9 0x6000890a8023 0x6e0cc84a7007d) (w 0x42f58677054d 0x14c48388a1000a 0x359c00c88cc8003 0x400281ab049a)) (q (w 0x157447a40019142 0x14a002cb030e92 0x134412c40018002 0xc6a01cc4270033) (w 0x19e14e80018002 0x2044c0411255 0x155c236409b8e6a 0x222c1a888ba814f)))) (q (q (q (w 0x1efa057cc69021a 0x37dc3a680250a16 0x33c3758ddf149e 0x3dc46888cb119e) (w 0x8cc242402580ce 0xcec0b383dd147e 0x1243a4874b1bb2 0x2d1c38e40b98bd6)) (q (w 0x394065c66719f6 0x405f879905da 0x1d9403082e281ef 0x186274855d1a5a) (w 0x3e603385411a5d 0x24c0f383df0195 0x1e6467d82ff050e 0x274c079410f8002))) (w 0xda41498a9b19c2 0x1e7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def yy_delta3 : List (Nat × Nat) := [(0,180),(1,0xa501f40d405b02a813002a013),(2,0xe006a01f40d805b),(3,0x6202d8154076037),(4,0x2d413c09c04d826412a05b),(5,0x8003c41c20de06e0350140098),(6,0x1e00e005d01f40b603a),(7,0x3f81f40e206002e81680a803d01c00dc06802e),(8,0x7f03881b809803701700b005001c),(9,16107167847),(11,0xf107582ec13605a),(12,0x1c20de06e033c192099),(13,0x1d60e106e02ec15c05a),(17,0x6502680be05a),(18,0x7f03981c00d405d01fc0fa03a),(19,11275305000),(20,0x7f83c40fa05c),(21,0x2000e105f02f017009f),(25,17114734827),(26,68727060783181),(27,0x4001e20ee076039c1c20c9),(28,0x1c20dc067832413205a),(32,0xfe07d033816c07601c),(33,68725986926624),(34,68725584125981),(35,0x7f03e819c0b603b),(36,8389410861),(37,0xb805b82a4146098),(38,0xee074039c1960c8),(39,16108069098),(40,0xc905b02d4132079),(41,124),(42,0x7803500b8054),(43,0x6a026c130095),(44,0x3ac1ce0b805b82a014a099),(45,0x6482d4152099),(47,0x17c0ba05b82d413809b),(48,0xfa05b02a80ec058019),(49,0x7683a81980ac),(50,0xe706702e016e099),(51,53),(52,0x1e20eb073838419205a),(53,0x31a06702d8154064012),(54,0xd805a8274132088),(55,0x55029013006802c0110070030012),(56,17047617766),(57,0xe006e835019809c),(58,0x7803b41d60e705e02d4152099),(59,13422788680),(60,17114652897),(62,0x10007883ac1c20de06e033c19209e),(63,0x3c41d00e706402a414c0a4),(64,0x1f40e206b02a80a4038012),(65,0x1e20e707082a40fa06d),(66,17046683772),(67,69826169806927),(68,0x7f03800fa067030016c07601c),(69,15033401440),(70,15436054630),(71,0x1e20e105e02d4160099),(72,0x70037c19c097),(73,0x1e20e106882d4152088),(74,16107143280),(75,0xc205b828813e097),(76,0x1e00e605401fc0fa028),(77,213),(78,0x1e20ed05f02f01700a0),(80,0xe705481f0074036),(81,0x7501f40b6055),(82,14228095060),(83,0x7f03e81840b6034),(84,10201563160),(85,0xbe05b8298132095),(86,0x1b00c406002e81680a803d),(87,0x7002d815007f03e81e40ce03b),(89,0xc201c40da01c),(90,0x7682a014a0a2),(92,0x1f40d8067030016809803b),(95,0xf1070834416e0b5),(96,0x3f81f40e205b02a00e0068029),(97,0x3f81c00d406601d80e006e032),(98,12214829110),(99,0x8083f81e00e0),(100,15906717853),(101,0x4001e20d005802780fa06d),(102,0x3ac1ce0dc05b82a413c05a),(103,0xe006a02e80ba03a),(104,15034122333),(105,0x7803a80f8044),(106,0xf007303801a8066),(107,0xea07003500d405d),(108,0xfe07803981c0060),(109,0xe603e0154092024),(110,0x1e20e8073831814c09e),(111,0x5d827c13605a),(112,0xfe06a01f80c205d),(113,0x6401f00aa045),(114,0x2000e105c02dc16009f),(115,0x64016c0aa014),(116,0xfe07003500fc05d),(117,1917037),(118,53332421550153),(119,0x1fe0f105d82d4150099),(120,16108011617),(121,0xfe06002d00ec070037),(122,16108069021),(123,0x1e20e105b82c00fa06d),(124,0xfa05b02a813007402c),(126,0xfe07d036012407a03401880b805001c),(127,0x1e20eb06f02f017605a),(128,0x7483981900a8),(131,0x7883841b80b805b82c014005a),(132,0x1c00d403e81740b6054),(133,0x17c0b505802a414009d),(134,0xfe07d033818407602c),(135,0x7883841bc0a904401f40da05a),(146,0x1c20bb05b82d4150099),(169,0x70030013009204401600a0038018),(173,0x7803a41900a8),(175,0x19c0c205b82b8144097),(176,0xe605702a014e0a5),(177,11476992165),(184,0x6c8350190098),(190,0x3c41ce0b805a82a414c0a3),(193,0x6f02680ba05a),(208,0x1c00dc067026812e05a),(219,0x1d40bc05d82b014409a),(222,0x7802c41560a8),(224,0x1fc0e006e032813405f),(229,69825901060143),(232,0xfe07d03081780b8034),(234,14228111443),(237,0x35017407f03e81c40b6054),(239,0x13008403d01980b0044015),(240,0xeb06f030c13405a),(242,0x3c41700b00548298148098),(243,0x8003c41d60e106e82e016a05a),(246,0x7003641a8098),(247,0x1d40e807382b01560a2),(249,0x5b02ac1500a7),(254,68727060734029),(255,15034212527),(256,0x7003641a80c8),(258,17114685665),(261,0xcc05a82a4138094),(262,0x1d80eb06502e81580a2),(269,0x3c41c20de06e03501a00c8),(275,0xff078838417e0bd05c02d41600a0),(281,68726725189715),(282,0xff07082dc150099),(287,0x1fc0bf05d02d815c097),(298,0x1e20e706c033c192088),(299,0x4001fe0e105f02dc16a0b1),(301,0x1e20e8073832416e09e),(302,0x6f032813405a),(304,0xde06e032813405a),(306,0x1e20e105e02e0152099),(308,0xf1073832416e099),(313,0xe106f035419405a),(314,0x6182d813c097),(315,0x10007f83ac1c20b7),(317,0x4001e20dd06682c00fe03e),(318,0x6f037019405a),(321,0x3c41d00b805a82b4152088),(330,0x1e20ec074039c1c209e),(331,53881774465043),(344,0x2000e105f02f0152099),(352,0xfe07d03380b003c01c),(356,0xf007001f40da060),(358,15705284733),(359,0x78839c16e0a9),(363,0x2000f105f02f016a0a9),(368,0x6e03601ac0be05d02d00b005401c),(375,0xe705f02dc16a0a9),(381,0xff07883841920a9),(386,0x7f83ac1c20b7),(388,16175161470),(390,50033483948105),(397,120),(399,0x7f83c41c20b7),(400,0x6f81fc076037),(401,0xf107703841920a9),(407,0x78839c19e0c9),(423,0x5d82dc16a09d),(427,0x1e20e105e02d41520a0),(428,0x1fc0fa04e02600fc07a03b),(434,0x100076837417c0b8),(435,0x13007a03a01a00a404a01c),(440,0x1fc0fa06703080ec03c01c),(449,0x7f03e819c0c203b),(453,0x6702dc16a096),(457,0x73832416e0a9),(461,0xd4064026008a018),(465,0x3c41dc0eb070834017e0a1),(466,12282355881),(467,12483739699),(469,0x1fe0f105b82d4152098),(473,0x3a01ce0cf0668324188088),(485,0x5f02dc16a0a6),(488,2089050),(498,0xc205a8288132095),(501,0x6702dc15c099),(502,0xea07003500fa03c),(503,0x1e00ea06401fc0de048),(505,0x75833419605a),(511,0x75832c18605a),(516,0xf1075839c16e0a9),(517,0x67833419605a),(520,0x75833c19605a),(523,0x7083741aa05a),(524,0x1e20eb074039c19a0b0),(525,0x70837419a05a),(528,0xe706702dc16a0a9),(529,0x70837413a05a),(530,0x4001e20e106e033c14005a),(531,0x70837c19e05a),(532,0x70837c13e05a),(535,0x1e00b604c01e40e0039),(537,0x1fc0b604c01f80f2039),(546,0x67832c18605a),(548,0xc205d828813605a),(550,0x1dc0de067833418c0c3),(551,0x6f037013405a),(552,0x6e032813405a),(555,0xdc06502e812a05a),(556,0xe807382e016e0a3),(560,0x18503f81ac07c01e),(561,0x2000f105c02dc15e0a0),(564,0x18803f80f805c01e),(568,0x3c41c20dc06a027c13005a),(571,0x5d02d80fe06e),(574,0xf1077839c1c20a1),(576,0x70837415805a),(579,0x1e20e105e02e0160099),(594,0x4001c20dc06802800fe03e),(595,0xeb070837019e05a),(597,0xeb070833c15805a),(599,0xde06e033c19a05a),(602,0xec075839c19e05a),(608,0x1b009804401e80d005001c),(626,0xff07882dc152099),(630,0x1d80eb07382ec16a05a),(633,0x3c41dc0ec075839c1900a9),(635,0x2e015409804401e80e806802c),(636,0xeb06f037019e05a),(637,68725181472797),(638,0xf107082f8152099),(649,0x2000ff05e02dc1600a9),(650,0xe705c02dc146098),(660,0x74039c16e0a9),(666,0x1fc0f0075035019007e),(669,0x1e00ea06a032016c036),(673,0xe106f833815c05a),(674,0x3c41dc0ec073832c1900a9),(679,0x7503500c6054),(684,0xbe05c02dc15e0a3),(704,7181017129),(712,0x73837019007f02d00ec070037),(717,14227824723),(722,69825901379663),(726,0x1fe0e105c02dc1600a0),(731,0x7f83c41ce0bb),(743,0x7803a80fa05c),(745,0x1e20e106602f81700b5),(785,68725584338968),(808,68725584339017),(813,0x7d02d81540a4049),(831,0xfa071030812405a029),(841,0xf107603841920a9),(858,0x5d02d80c4052),(877,0xe706702e016e09e),(892,0x3b01780b505802b41540a9),(900,0x1e20e106602f816a0a9),(946,5503410211),(954,0x1fc0b605401f80f2039),(975,68725181620297),(983,3318025),(987,0xc6013005801c),(989,0xca813005801c),(991,0xc2813805c01e),(996,0x1e20be05e02d41520a0),(1011,3318049),(1042,3187015),(1047,3187019),(1055,0x7703ac1940ad),(1060,0x1e00ea06a01fc0de054),(1063,0x5b01e4072029),(1064,0x5b02a00f2039),(1068,0x1d40c803e81b00aa024),(1143,0xfe06a03200fc045),(1196,0xe006a03200c0045),(1197,69826370822199),(1198,0x5f02ec16a09a),(1208,0x9803101700b005001c),(1209,0xc4813005801c),(1228,0xf1075839c1940aa),(1229,0x7883bc1ce09e),(1238,13691756725),(1242,6912770084),(1243,68725987041340),(1249,0x5f02dc16a096),(1251,0x7f82ec16a09a),(1257,8523472958),(1262,0x6702fc14e09e),(1268,6912786470),(1277,8389533788),(1284,0x7003500fa05d),(1305,59380205264969),(1311,0xc2013005801c),(1319,68726725288021),(1322,68726054035529),(1328,0xeb074039c15e0a9),(1329,7248633892),(1330,0xe7067832c16e0a3),(1333,69826572542046),(1352,6577430605),(1357,69825297080375),(1360,0x9c02e0108078038018),(1362,16040583295),(1364,46734613487686),(1365,0x17c0bc05802a413e099),(1380,15705358435),(1388,59380540809289),(1393,0x7f01e00ec06e01a),(1399,0x1e20ee07403841920b0),(1400,0xf006a01f40da054),(1406,0xeb05f02f01760a3),(1409,68726725288027),(1425,0x2000f107703a019a0b0),(1428,59379802611780),(1431,69825498406943),(1440,0x7883b41d609c),(1443,0x7883bc1d609e),(1444,0x7f03e818409802e0160078038018),(1454,12818833518),(1457,12282224793),(1462,0x61028812e095),(1463,0x7803a80fa03c),(1464,7248633924),(1467,0xfe07501f80fa044),(1469,0xf1070834417a0b5),(1477,0xf107703ac19409c),(1484,0xb605402600f2039),(1498,0x7303500c6054),(1499,0xe606a01500a4032),(1507,0x5d02b01560a7),(1510,0x1fc09c04c01f80ec05801c),(1529,0x2000f1074037419a0b0),(1542,0xf107583a01ce0c6),(1549,0x1e20e106e036019a0a0),(1560,1917027),(1561,59379332751396),(1562,69825498677327),(1572,46734143701000),(1585,68727060521005),(1588,8389091373),(1589,0x18903e813007601c),(1592,0x18803f813807e03b),(1593,0x7d01f00ec06402d),(1596,68725986779165),(1601,69826572542014),(1606,69826572148783),(1610,13624737991),(1613,0x7f03e81c40b603b),(1615,0x6a01f40ba05b),(1618,8389402701),(1628,46734747664413),(1639,59379332751380),(1648,0x7f01c00dc06402f),(1653,0x1dc0e705f02bc1540a9),(1659,0x5f02ec16a0aa),(1661,15704498285),(1664,0x7683501900c5),(1666,0x9803d01d00d005801c),(1667,7181320242),(1672,8389451853),(1675,0x18503f81bc0d601e),(1681,0xfe06002d00f805c01e),(1684,0x1d80eb07302a014e0a2),(1686,68725584338964),(1692,0x7d02d815409401a),(1699,4899495972),(1708,10403119255),(1717,0x980420148094038012),(1720,0x3c41ce0e10648318188088),(1745,0xd40618270130095),(1756,68726725238869),(1761,68727060783189),(1763,69826572116015),(1766,0xba051827813809b),(1784,12684599404),(1787,69825901371471),(1789,0xc305d027813809b),(1810,0x5d0270136097),(1811,0xf005d01f40da03a),(1818,0x1e00e604c01fc0fa018),(1831,0x70833815c0a1),(1840,15704498268),(1890,0x7f839c16e0a9),(1899,0x2f01700b505602a0144094),(1901,0x68832018e0c2),(1908,13825990839),(1926,0x1e20e705c02a414c088),(1933,12215083159),(1939,0x1800ba05a02a014405801c),(1941,0x4001c00be05e02c015209b),(1953,17047478334),(1954,0xfe06782fc1740b6),(1960,0x1a80b603c8150072029),(1962,0x1d40e006a01f40d405d),(1968,0x5d0278136095),(2017,0x1d40e605401fc0de028),(2027,0x1c00d406401f40ba048),(2068,0x7d03881b80d6030),(2079,0xe705f02e016e0af),(2091,0x7582f81760ad),(2098,0x7803a817a07d),(2105,0xc205b8288132097),(2108,0xf1070834415809c),(2113,0x5e02ec16e0aa)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready3 : fits4 (runProg 6 (evenMask 217) (yy_bank2,get4 yy_bank2 0) yy_prog3).1 yy_delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank3 : Store4 := carry4 6 yy_s2438119 yy_delta3
set_option maxRecDepth 65536 in
private def yy_prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3ba43b1859509f1 0x10a4139411186c6 0x174c13f83f3007e 0x105c25382ed01ee) (w 0x444038800119f6 0x2e467d8905082e 0x34442f58049021a 0x13e401f4115808e)) (q (w 0xb043b181130b2a 0x16946888049179a 0x79c47884fb0bd6 0xbb407b879904fe) (w 0x344402380b919f6 0x17ac024810d120a 0x233408a80710002 0x22da05cc9071222))) (q (q (w 0x45646680f381e6 0x2412023c0471199 0x17ac0248025021a 0x942df8114804b) (w 0x11c483809b0172 0x960298911120e 0x113a053c067014d 0x109477440b980ae)) (q (w 0xb40a684230ba6 0x436000879905da 0xec2138dcd04c1 0x45e0248d04822b) (w 0x141e8411980ce 0x94019811b99f6 0x89c132411d8136 0xa1c17f814f09fa)))) (q (q (q (w 0x166c35a41218002 0x47418f8ac907a2 0x14c01280330136 0x3c60788904823b) (w 0x3c2091c62300a9 0x188c47d40f1823a 0xc541e38d38824f 0xc035829903be)) (q (w 0x11d451f87b7105e 0x8a42748d2d09fe 0x155c63c89b700aa 0x1467d86450592) (w 0xeea001c00d01aa 0xe0413b825720ca 0x36000878905da 0x27ec3a585630231))) (q (q (w 0xd44688e270bd6 0xd608e802507a2 0x23ec46085eb000d 0x941e8892f11aa) (w 0x16b2003c11d0136 0xc043c4838104ae 0x23a2035c001029e 0x2eda06ac8fb0ca2)) (q (w 0x370c094c8b50526 0x34003803503aa 0x3c401283d10eb6 0x1e029811d0136) (w 0xda4670897308d1 0x31a45978ca518f2 0x244448288b7074e 0x25c1c5400d919a))))) (q (q (q (q (w 0x3034197825b0802 0x431482ed08b2 0xe2c6ac81a0804b 0x14294801d04aa) (w 0x18a47308cfb0aa2 0x4012826903da 0x1c04d800d006b 0x476581890481e3)) (q (w 0x3c40198cfb07a2 0x96c1bf802a81e3 0x18a467d874b0662 0x43cc82ed004a) (w 0x22d2015c0f1000e 0x2c48088cb0642 0x1d240a685510aba 0x1a401b86671682))) (q (q (w 0xde3cc809b0d7e 0x4191847d06ad 0xfc24483b280d3 0x32413f82850062) (w 0x18a44cd829515de 0x240468b84768257 0x15742b088f9147e 0xce4095811308e2)) (q (w 0xcc4034801d119a 0x39843a5855101f6 0x14404d803719f6 0x400380f10056) (w 0xae078800700f2 0x1d242ae81db1201 0x3c609380378cee 0x1c04f802b096a)))) (q (q (q (w 0x154401c8a088227 0x19404d8cfb0e92 0x402880070602 0x240464d88fa8073) (w 0x4c62ae812d919a 0x44c67d80390e92 0x14418080650136 0xe6000802b000e)) (q (w 0xfc04b813503c1 0xf2c81f8d59035e 0xbb425a8ee90716 0xdc48541138002) (w 0x26c089802b006f 0x244201cc0070072 0x342df88cd01e6 0x233201cc0390273))) (q (q (w 0xac488890b1936 0xb8201cc0390277 0x1a8c5358c830626 0xce407d8909027b) (w 0x20414d8d06827f 0x225c49e81d51202 0xe4c466890b027e 0x33ec7308b6f01f6)) (q (w 0x1c01580390136 0x28c09640818272 0xac01c809b0102 0x3e6e3800e8073) (w 0x19415c841108ad 0x16600082ed00b2 0x115c5b684110715 0x145405a82b91b46)))))) (q (q (q (q (q (w 0x15443a5833100b2 0x199c17683930e92 0xe407a80070136 0x13c09c80010056) (w 0xe609d80390056 0x1e448586770239 0x1c015803907a2 0x33ec03c80048057)) (q (w 0x44c25a80648073 0x30a027c00105da 0x1afc27940598526 0x22dc2c880ce8103) (w 0xac1438007011e 0x2662061c0010aa2 0x7c7868bc7009a 0x199c34587490186))) (q (q (w 0xc2420c89ad0102 0xbfc204862b050e 0xac003809b0d7e 0x7cc31240c38002) (w 0x197432f804f192a 0xac00380c30d7e 0x444082809c819f 0x1b42a885151dae)) (q (w 0x43410089110e92 0x199c01083d105da 0x1a244d6868b1682 0x16446641058002) (w 0x1bac003860d116e 0x30c06781051222 0x191401580070136 0x15c105405987a2)))) (q (q (q (w 0x1c02781388187 0xdfc06640cf87a2 0x1302066c00105de 0x232c0fe811387c6) (w 0x1d2c07d88d51192 0x130208ec0670e92 0x250c48088ef03fa 0x342df811d01e6)) (q (w 0x1c0dd8735019a 0x1d242a8874b01f6 0x16401580cf0cce 0x36000806707a2) (w 0xae422b86550099 0x41768459016a 0x1544006815b0272 0x199c3a587490662))) (q (q (w 0x1640158007019e 0x389c08e400d87a2 0x2d62ae810880b3 0x166c478865b11bd) (w 0x36006802b0136 0x33646486511195 0x234c2f68a910231 0x33ec730874b01f6)) (q (w 0x28fc1ac8460819f 0x2b45488087165e 0x3f5c06b85ed1466 0x1d2c19c833b01d2) (w 0x23bc5bb408799f6 0x10a421386da81af 0x417680bf0436 0x86c03d907881d3))))) (q (q (q (q (w 0xfc0998429016e 0x9fc1428425077a 0x1e64180808f029e 0x3a407940b78002) (w 0x39842a880870b7e 0x3406b80cf000e 0x398464f809b0056 0x44a043c09b001a)) (q (w 0x33ec42483ef0f3e 0xd8c17740f380ce 0x3cc4ad87610a76 0x242a079c0010376) (w 0x33c67d8749027e 0x26c015853516de 0x26c0988087001a 0x3467d80870e92))) (q (q (w 0x3401c80068057 0x1e04d802b07a2 0x3603384f70e99 0x14a015c0fb0279) (w 0x2f342304007800e 0x17c2284087947e 0xae44d683f30222 0x2ca40b4805d0aa2)) (q (w 0x199c07a8c33199e 0x17e00082ed009e 0x15ac19c8b2f010d 0x39843a580e11eaa) (w 0x2482043ccfb18f2 0xb9c43740898112 0x40c5c540cf9116 0x21c2070c25d04fa)))) (q (q (q (w 0x3d65978c7906e2 0x3d416f83711179 0x21ba084cc79165e 0x424089c8bb05be) (w 0x10c63541098866 0x23345978c790282 0xba4405880f0fce 0x6ec15d8007013e)) (q (w 0x35644e1411d80ce 0x4b6000811108a2 0x1cc081802303a1 0x4b4011c0670aa2) (w 0x293c6fb88f68207 0xe2a096ccfb010e 0x41d2804b02be 0x12e025820c8263))) (q (q (w 0x40c1ff84110261 0x1a241f9804a8207 0x23340968103005e 0x1c169811d0136) (w 0x582025c9051222 0x9f415c83cb03fe 0x26b401184570222 0x156483940238002)) (q (w 0x477483eb0716 0x8e01183ff0822 0x1a245b18b470cb9 0x2334096802307e6) (w 0x12c04d800705a6 0xe0c4464023920a 0x33c46680f505ce 0x244402580070046))))))) (q (q (q (q (q (q (w 0x233c02280888047 0x1140538910808b 0xda463940238046 0x10c1748b490526) (w 0x2cbc3df8aa11012 0x27c4668c790396 0x19c4838df7000e 0x219416f88b08087)) (q (w 0x12e0038109008b 0x12c48880431209 0x2332021c0230376 0x1c3ba8907015e) (w 0x23da011c0230086 0x36e42b188cb0082 0x2e410540418e92 0x10e08684af0002))) (q (q (w 0x12e45a82df10d1 0xeea044cbb50159 0x21ea057c71f154a 0x26b205cc89705ce) (w 0x53c13281070836 0x3ba207ac001050e 0xcc40574103884e 0x109c02140af8e96)) (q (w 0x1e646f882d71dd2 0xd92021c00101ea 0x1a4c34f804316ba 0xb5a021c7990646) (w 0x1544198821b0206 0x26c02187490e96 0xa1c07b80bf0f32 0x2444000800705a6)))) (q (q (q (w 0x26c02040438046 0x10c488828701ee 0x3d0c10d40418046 0xd8c4d6841b09b6) (w 0x14439a84fd04ca 0x104011800705a6 0x10a406540438002 0x1a4c00f8093021e)) (q (w 0x414387990cce 0x5a456486068197 0x277413381e50746 0xb5c0a38f45072a) (w 0x24c3a5833106ae 0xa1c3cc82d3003e 0x10c06580070082 0x393a07ac0010046))) (q (q (w 0x1c241ab8f4504ce 0x22f2081c001135a 0x2ba083c87105be 0x32c07a84dd0c6e) (w 0x1c16980430866 0x10414380230f32 0x32e31188f08087 0x10c07ac09f0e6a)) (q (w 0x11c08341098002 0x10402181090866 0x109c2a14041800e 0x26b4142808e8087) (w 0x10c2f2841b0902 0x2fc3cc814f08c6 0xa6c03741098002 0x124394876505ce))))) (q (q (q (q (w 0x1f456488cd1f86 0xdf477487610086 0xeec119856f06c6 0x154407d83310112) (w 0x3dc07287490e96 0x1e642df800705a6 0x3b5a037c0670136 0x102c130811500ae)) (q (w 0x2c23883ad007e 0xa1402184810062 0x424086879904fe 0x26c037800b8002) (w 0xb4c01181090172 0x2ba02bc0070082 0x2fc3cc810101ee 0x15c04d800b0002))) (q (q (w 0x1c16981090172 0x86a005c0410046 0x10c24080b716f6 0x439a827f050a) (w 0x9ec26d84a480af 0x121c1e089ad06c6 0x1440a7802100ae 0xb4c0058b990eea)) (q (w 0x1040118799000e 0x407a800b8002 0x2c02389068047 0x8c02080070172) (w 0xb9c054400b80a6 0xd641f64023804e 0xfd40278465119a 0x123c22283d51a02)))) (q (q (q (w 0x29c47a4041880a 0x10483940478c46 0xd8c1e589c3035e 0x400382d300ca) (w 0x113403981c08083 0xf947b08405088a 0x972037c0010b2a 0x2f48398e25088a)) (q (w 0x1b45b1806500de 0xb32037c0010b2a 0x29946e681c101c2 0x1943648b6300de) (w 0x9a4010820100da 0x1d8c0008595059e 0x27c13480470082 0x26c005800705a6))) (q (q (w 0x356404881828083 0x31c44e1848f186a 0x13a036c00106c6 0x274c043806f820a) (w 0x3294634897300da 0xd446680a718f2 0xb3c0038041019e 0x2444029809b0016)) (q (w 0x4240658052806b 0x1c1698035013e 0x10046b840418136 0xe2c2e9809707d2) (w 0x94095803b06fe 0x1bc16640258002 0x221201dc2cf01d2 0x3341738c6900c2)))))) (q (q (q (q (q (w 0x8c012803b0196 0xb3c0208515003a 0x2c00382d3006a 0x68c0be40258136) (w 0x23bc5b840358002 0xb7c054403b927a 0x133c38d4041818a 0xb7406240618d92)) (q (w 0xb7c45b4027804e 0x144003802510d6 0x8fa036c001004a 0x52408580bb14c2) (w 0x18ac0408b4100f6 0xc2037c001050e 0x8543e481490df2 0x1c6c26f803d1e8a))) (q (q (w 0xc600089ad050e 0x4bc13080e711e1 0x2741ca804d026e 0x17403f80b1034e) (w 0x82c039817f0506 0x26b401880c900c6 0x80403780350c56 0x1b400382d30136)) (q (w 0xc6000800b004a 0x3b6c6fd81c10ec5 0x69c67580dd06c6 0x115a01fc62b007e) (w 0x1360298cfb000a 0x244031c0cb04c1 0x50c02680bb1e36 0xb4029809f007e)))) (q (q (q (w 0x804037802f0426 0xb4c01a80250136 0x1840368545000e 0x2c315871b0906) (w 0x187a016c031050e 0x2f41d882b9039a 0xfe000802f8176 0xfc78d80cb08a1)) (q (w 0x2c8c04f803507ca 0x122c23f82870c56 0x14c67d803b005a 0xb4c012820100de) (w 0x2c036809b000e 0xba01fc0010062 0x2c8c01f8275009a 0x122c23f82870c56))) (q (q (w 0x14c67d803b005a 0xb4c012820100de 0x2c036809b000e 0x18a017c0010062) (w 0x13405d8f1b026a 0x11fc245802f0286 0xec04f8031005a 0x804037805319f6)) (q (w 0x26c00382d3004a 0xfb2016c00b00da 0x1d841b18aab0662 0xec016869f1336) (w 0x26c100806f19f6 0x14c143800705a6 0xb6012800b00da 0x202017c2df1165))))) (q (q (q (q (w 0x159c73087490cce 0xb4089809b0096 0x1c012806d00a6 0x4dc10d402d8016) (w 0x136c5918bf31336 0x1cd427e8265135a 0x1e64143862b00b6 0x37c403440318002)) (q (w 0x5c460d403b8106 0x40c39a848b028e 0x24c38f87211336 0xc4020803b003e) (w 0x18ac143802d0f32 0x94005800705a6 0x2144003400b8002 0x1c4005c00b004a))) (q (q (w 0x27ec04d80d0803f 0x9600580531216 0x972016c9fb085d 0x1044211841b0186) (w 0x1a018c001094e 0x3124478403b808a 0x1a7c31283f711be 0x1ebc00a89110ec2)) (q (w 0x27c02d82e9101e 0x6a415d81bb000e 0x26c00f82ef06c6 0x3ca00ac00100ce) (w 0x39845b788490ae2 0x16544858c9b0062 0xd8c21087630ec2 0xe4c17781bb00b2)))) (q (q (q (w 0x7c005809b004a 0x14c4888001002a 0x31a427d8152802b 0x23a447d83e30f3e) (w 0x3f479386f68063 0x237433b874b0676 0x326c6468c6300aa 0x1304571403f80ce)) (q (w 0x237c08f83e30cee 0xba41b48a9b1a46 0x7f427d87bb101e 0x318c6468c9b007e) (w 0x2444018c0670062 0x14c005800700b2 0x16fc0dd809f00b6 0xfe000809b004a))) (q (q (w 0x13041f1802f0735 0x27ec3a585710ade 0x10bc02580410cee 0x1aa4263404580ce) (w 0x25cc37886f71076 0x15bc19c8c8d12e2 0x27ec207874b0ae2 0xec21780450cee)) (q (w 0xfc21980410096 0x942df80150136 0x5600580070376 0x8c71a82e70131) (w 0x1d24333804e8077 0x10c2f085511cc2 0x1b4c208883e807f 0x40a40df8a62808b)))))))) (q (q (q (q (q (q (w 0x221433b88f91092 0x1484268803e809b 0x129a01fc03d029e 0x23ec02a804d0aa2) (w 0x13e005890a809b 0x237c48483e300bd 0x13ec6318bcd1906 0x13402781fd119a)) (q (w 0xb4c032848f007e 0x2c00a801f000e 0x26c078809b004a 0x12aa01fc09f0016) (w 0xfc0294045808a 0x154400c80d6807f 0x36e44fd8043008a 0x21448089430cee))) (q (q (w 0x26c032803d007e 0xb4c00f80250016 0x213c0184019800e 0x23343ba802700a2) (w 0x26c003809f0032 0x942df800b002a 0x2c01b40198002 0x21d41738890803f)) (q (w 0xc62538908804f 0x40fc6ac8043089d 0xac0188ee90716 0x19dc4fd874b0aa2) (w 0x7c4668c69004e 0x2e40118b990076 0x1c16980250032 0x404d80150016)))) (q (q (q (w 0x230416e88908017 0x667a88884802b 0x1d3433e833b12e5 0x49c05a800518c6) (w 0x1ac04d88cd00a6 0x27c174880b09ca 0x1c15d81bb07a2 0x144a00fc0670016)) (q (w 0xc1412b8b6f0662 0xe041e880030f12 0x26c0058ec50756 0xe0298001003e) (w 0x2a00fccfb0009 0x3b404540258236 0x9405280770057 0x2c1e880330242))) (q (q (w 0xc6000805b0136 0xf4406a80b513f5 0x8142e740378016 0xdc2cd81290aba) (w 0xc00583d1019a 0x402d80310136 0xf4405a8122806f 0xdc03c803b8016)) (q (w 0xc404f809b0016 0xcc00f403180a6 0x12c2ae89fb085e 0x2c1e880410136) (w 0x7e00380310006 0x41c56c802f10cd 0xcc03c82fb19f6 0xc020809b0096))))) (q (q (q (q (w 0x2c00f80070062 0x26c025855d005a 0x1c00180310082 0x92001c00b07a2) (w 0xec005809b0066 0x28a00fc09b013e 0x8d400c83d10066 0xc04d800b003e)) (q (w 0x27ec00a4025800e 0x8d400c855d004a 0xf44003809b003e 0x5602980030016) (w 0x7e1e885570051 0x155c00f89fb004d 0x2c01183d1019e 0x7e0038003002a))) (q (q (w 0x95c0758df10775 0xb4c00f8789060a 0x545cc83810046 0x40058003000e) (w 0x1d8c2ca80fe8007 0x5c4ae891106c6 0x1e0008003068a 0x15c42b789590981)) (q (w 0xfb467d8e61149e 0x188c003400b80ce 0x2e47881bb0016 0x271c1bd87871e55) (w 0x560008287068a 0x99400a800b00a5 0xc041a2809f00b6 0x2e00080030e6a)))) (q (q (q (w 0x1d2c54880fb022d 0xc4467d8e611592 0x2aa00ac0670006 0x2bf45a08ed71a52) (w 0xd3c134801520ae 0xc041a2805106ea 0x5600080030016 0x17b40248a551a09)) (q (w 0xfb47eb80fb1eaa 0x240200bc0671cc2 0x5c0038623008e 0x15a00fc0030622) (w 0x8400f808f0196 0x1cd41a2809f002a 0x4001800b01de 0xf8c006400b80a6))) (q (q (w 0x8a400183110d02 0x13b2006c74d0e92 0x56000834500ea 0x7e005800300e2) (w 0x15bc682822510b1 0x33ec7308b6f0ae2 0x1cd44788311003e 0x19c005805b0006)) (q (w 0x370c093401f8002 0x23c404f801f0043 0x7e000800b0e6a 0xf42011c7890561) (w 0x2c04f801f0042 0x7e000873511e2 0x21400a80130119 0x1bb41fe8aa88027)))))) (q (q (q (q (q (w 0x371c00888250d52 0x1834050867b0166 0x5a406d8c331a8e 0x39c65c805d0572) (w 0x34c00984e9061a 0xc041a28311010a 0x38c00580950376 0x23c402d801f00ee)) (q (w 0x4600080030e6a 0xf441bd80230055 0x23c400f80770022 0xc39a834500b6) (w 0x6f484140118002 0xc041a283750776 0x34143a540138002 0x19fc33b8ca50ada))) (q (q (w 0x237447a805511f6 0x19c0018311110a 0x23a47eb89fa802b 0x3642b3800c803f) (w 0x34140b9888a8047 0x293c3a48c3301f6 0x8c27686670e96 0x19c00183110f3e)) (q (w 0x5400f80210002 0x31c0098051002e 0xc39a809f0622 0x4e000800b0022) (w 0x19dc3a58067001d 0x6447d88b513f6 0xfe46b5400f9202 0x17ac4da89e9052e)))) (q (q (q (w 0x30ca00ac3e30322 0x13b4333874b06ce 0x22444608015125e 0x19c3cf80030622) (w 0xd9c26040158002 0x19dc3a58c33002f 0xf8c0018311002a 0x216200ac0670f3e)) (q (w 0x5467d8b6f002e 0xc188800d0ae2 0x237c033879f07c6 0x14439a85bf001e) (w 0x440018013024a 0x302006c0010016 0x19c44289010032 0x49400681271b86))) (q (q (w 0xc39a809f0026 0x36000800b0022 0xee403d81430011 0x33dc0b181bd0572) (w 0xd141e889c706f6 0x14a004c0010602 0x2c0088009001a 0x153c05640098006)) (q (w 0xc4454881168017 0x17b43a480fb0006 0x363a48f5500ce 0x2007c2ff0001) (w 0x19c6824011868a 0x5667b80008027 0x3e2000c4ed0001 0x1d3427f822908ea))))) (q (q (q (q (w 0x13a42ae80030622 0xddc1048014802f 0x157400b87488033 0x5c0038070802f) (w 0x46200fc09b11e2 0x1d2c73085710ade 0x2b2467d80030622 0x7e04d88f1003e)) (q (w 0x23c4010c01707a1 0x23c200fc09b003e 0x1e04d8007002e 0x841028af10009) (w 0x1604009400587a2 0x10144ee80148043 0x266c30e81ef0c3e 0x85c0db80df0892))) (q (q (w 0xd400b856f0026 0xc44315800f11e2 0x398407d80030022 0x3e00f8cfb0e96) (w 0x1c67d800d0e95 0x4ac42c400d8136 0x2c2b78013044a 0xc4400685bf08e2)) (q (w 0x398407d85510006 0x7400f8cfb0e96 0x2404d8007001e 0x23e401088848013) (w 0x3c00480170ac2 0x33ec730874b01f6 0xc188809b000e 0x154400d8a08800f)))) (q (q (w 0x6400086670e92 0x30c402440018006 0x398407d856f0026 0x23c400b800116de) (w 0x7c04d80030622 0x16dc0014001800e 0x2001c001003e 0xe4001809b000a)) (q (w 0x7c00083d10136 0x31b00a6 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready4 : (runProg 6 (evenMask 217) (yy_bank3,get4 yy_bank3 0) yy_prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h43 h44 h50 h52 h58 h59 h61 h64 h96 h107 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  by_cases h188 : (188 : Nat)-129=(z 0).2.val ∨ (188 : Nat)-129=(z 51).2.val
  · have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
    have u211 := (R u212 Z3335 212)
    have u213 := (R u214 Z3337 214)
    have u137 := (R Z3401 u205 205)
    have u140 := (R Z3437 u213 213)
    have u148 := (R Z3512 u211 211)
    have u154 := (R Z3564 u207 207)
    have u155 := (R Z3572 u205 205)
    have u157 := (R Z3589 u205 205)
    have u164 := (R Z3656 u211 211)
    have u170 := (R Z3708 u207 207)
    have u173 := (R Z3733 u205 205)
    have u176 := (R Z3760 u210 210)
    have u178 := (R Z3776 u207 207)
    have u179 := (R Z3784 u205 205)
    have u181 := (R Z3801 u205 205)
    have u184 := (R Z3828 u210 210)
    have u185 := (R Z3833 u205 205)
    have good : Claims4 f yy_s2438119 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1037,Z1775,(R u50 Z2551 50)⟩,⟨⟨(R Z468 u66 66),Z4034,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u96 Z1200 96),(R u70 Z1944 70),(R u50 Z2770 50)⟩,⟨⟨(R u70 Z667 70),Z4122,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1413 96),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2891⟩,⟨(R (R Z894 u66 66) u114 114),(R u96 Z1567 96),Z2362,Z3296⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3635,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1071 6),Z1829,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z538,(R (R Z4053 u43 43) u107 107),Z538,Z538⟩,Z1274,(R u7 Z1977 7),Z2807⟩,⟨⟨(R u7 Z704 7),Z4141,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1457,Z2267,Z2911⟩,⟨Z926,(R u96 Z1620 96),Z2396,Z3319⟩⟩,⟨⟨⟨Z368,Z3743,Z368,Z368⟩,Z1110,Z1852,(R Z2697 u114 114)⟩,⟨⟨Z579,Z4073,Z579,Z579⟩,(R (R Z1345 u59 59) u155 155),Z2022,Z2834⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4163,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R Z1502 u32 32),Z2306,Z3096⟩,⟨Z963,(R u96 Z1638 96),Z2437,Z3384⟩⟩,⟨⟨⟨Z425,Z4016,Z425,Z425⟩,(R u71 Z1152 71),(R Z1900 u69 69),(R Z2750 u125 125)⟩,⟨⟨Z625,Z4104,Z625,Z625⟩,Z1389,(R Z2060 u72 72),Z2854⟩,⟨(R u65 Z821 65),Z1532,Z2337,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z995,(R u50 Z1705 50),Z2483,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3581,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1045,(R (R Z1796 u67 67) u107 107),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z474,Z4039,Z474,Z474⟩,(R Z1212 u72 72),(R u70 Z1950 70),Z2782⟩,⟨⟨(R u70 Z674 70),(R (R Z4127 u43 43) u107 107),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1419 96),Z2154,Z2897⟩,⟨Z898,Z1572,Z2369,(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3645,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1077 6),Z1833,Z2679⟩,⟨⟨Z555,Z4059,Z555,Z555⟩,Z1286,(R u71 Z1993 71),Z2814⟩,⟨⟨(R u71 Z720 71),Z4145,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1477 u89 89) u125 125),(R Z2271 u107 107),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z933,(R u96 Z1625 96),Z2411,Z3328⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3810,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1122 7),(R Z1874 u5 5),Z2713⟩,⟨⟨Z599,Z4078,Z599,Z599⟩,(R (R Z1370 u89 89) u123 123),(R Z2034 u8 8),Z2838⟩,⟨⟨(R u96 Z777 96),Z4167,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1510 96),(R (R Z2325 u105 105) u125 125),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R (R Z977 u52 52) u148 148),(R u1 Z1649 1),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3390⟩⟩,⟨⟨⟨Z434,Z4021,Z434,Z434⟩,Z1158,(R u6 Z1914 6),(R u50 Z2754 50)⟩,⟨⟨Z633,Z4109,Z633,Z633⟩,(R Z1396 u32 32),(R u57 Z2070 57),Z2858⟩,⟨Z845,Z1547,Z2342,Z3246⟩,⟨Z1000,Z1720,Z2487,Z3488⟩⟩⟩,⟨⟨⟨⟨Z141,Z3598,Z141,Z141⟩,(R Z1054 u69 69),Z1800,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z501,Z4044,Z501,Z501⟩,(R u57 Z1226 57),(R u7 Z1962 7),Z2793⟩,⟨⟨Z682,(R (R Z4131 u43 43) u107 107),Z682,Z682⟩,Z1428,(R u122 Z2160 122),Z2902⟩,⟨Z907,Z1578,Z2380,(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3663,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1093 70),Z1841,Z2683⟩,⟨⟨Z564,Z4063,Z564,Z564⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z2000 71),Z2820⟩,⟨⟨(R u71 Z727 71),Z4155,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,Z2276,(R u122 (R u121 Z2978 121) 122)⟩,⟨Z942,(R u96 Z1629 96),Z2422,Z3359⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3817,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1129 7),Z1881,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z609,Z4084,Z609,Z609⟩,(R (R Z1374 u89 89) u123 123),Z2042,Z2843⟩,⟨(R Z787 u72 72),Z1514,Z2329,(R u122 Z3195 122)⟩,⟨Z983,(R u65 Z1673 65),Z2465,Z3417⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4026,(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1187 u8 8) u32 32),(R u6 Z1921 6),(R u50 Z2760 50)⟩,⟨⟨(R u6 Z642 6),(R (R Z4113 u43 43) u107 107),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1404,(R u57 Z2083 57),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z856,Z1553,Z2348,(R (R Z3260 u123 123) u125 125)⟩,⟨Z1004,(R (R Z1743 u66 66) u114 114),(R u57 (R u50 Z2497 50) 57),Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3611,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u6 Z1063 6),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2630⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4048,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u57 Z1234 57),(R u7 Z1971 7),(R Z2802 u114 114)⟩,⟨⟨(R u7 Z695 7),Z4136,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1450 u61 61) u157 157),Z2260,Z2907⟩,⟨(R Z919 u3 3),(R u96 Z1616 96),Z2385,(R u96 Z3310 96)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3689,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1100 70),Z1848,Z2693⟩,⟨⟨Z575,Z4068,Z575,Z575⟩,(R Z1316 u89 89),Z2005,Z2829⟩,⟨⟨Z735,Z4159,Z735,Z735⟩,Z1490,(R (R Z2299 u61 61) u173 173),(R u122 Z3089 122)⟩,⟨(R Z950 u67 67),(R u96 Z1634 96),(R Z2431 u107 107),Z3376⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3854,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1144 71),Z1889,Z2736⟩,⟨⟨Z616,Z4088,Z616,Z616⟩,Z1379,Z2049,Z2847⟩,⟨(R u1 Z802 1),(R u96 Z1519 96),Z2333,(R Z3208 u125 125)⟩,⟨Z989,(R u50 Z1696 50),Z2474,Z3427⟩⟩,⟨⟨⟨Z454,Z4030,Z454,Z454⟩,Z1193,(R u70 Z1935 70),(R u50 Z2765 50)⟩,⟨⟨(R u6 Z651 6),Z4118,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1409,Z2124,Z2886⟩,⟨(R Z866 u2 2),(R u96 Z1563 96),Z2358,Z3292⟩,⟨(R Z1027 u5 5),Z1749,(R u57 Z2505 57),Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3547,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1039,Z1778,(R u50 Z2560 50)⟩,⟨⟨(R Z469 u66 66),Z4036,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1202,(R u70 Z1946 70),(R u50 Z2771 50)⟩,⟨⟨(R u70 Z668 70),(R (R Z4123 u43 43) u107 107),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1414 96),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2892⟩,⟨(R (R Z895 u66 66) u114 114),(R u96 Z1569 96),Z2363,(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3641,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1073 6),Z1830,(R Z2645 u123 123)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4055,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1275,(R u7 Z1978 7),Z2808⟩,⟨⟨(R u7 Z706 7),Z4142,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1462,Z2268,(R u57 Z2926 57)⟩,⟨Z928,(R u96 Z1621 96),Z2398,Z3320⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3746,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1116 7),Z1860,(R Z2699 u114 114)⟩,⟨⟨Z580,Z4074,Z580,Z580⟩,(R (R Z1346 u59 59) u155 155),Z2025,Z2835⟩,⟨⟨(R u96 Z771 96),Z4164,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1505 u32 32),Z2311,(R Z3103 u123 123)⟩,⟨(R Z972 u148 148),(R u96 Z1639 96),Z2439,Z3385⟩⟩,⟨⟨⟨Z428,Z4017,Z428,Z428⟩,(R u71 Z1153 71),(R Z1901 u69 69),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z627 u69 69),Z4105,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1390,(R Z2061 u72 72),Z2855⟩,⟨(R u65 Z824 65),Z1534,Z2339,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z996,(R u50 Z1707 50),Z2484,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3582,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1048,(R (R Z1797 u67 67) u107 107),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z480,Z4040,Z480,Z480⟩,(R u57 Z1220 57),(R u70 Z1951 70),Z2783⟩,⟨⟨(R u70 Z676 70),(R (R Z4128 u43 43) u107 107),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1420 96),(R u122 Z2155 122),Z2898⟩,⟨Z900,Z1573,Z2371,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3649,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1086 70),Z1834,Z2680⟩,⟨⟨Z556,Z4060,Z556,Z556⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1994 71),Z2815⟩,⟨⟨(R u71 Z721 71),Z4146,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1478 u125 125),(R Z2272 u107 107),(R u122 (R u121 Z2973 121) 122)⟩,⟨Z935,(R u96 Z1626 96),Z2412,Z3351⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3811,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1124 7),(R Z1875 u5 5),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R Z601 u5 5),Z4079,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1371 u89 89) u123 123),(R Z2035 u8 8),Z2839⟩,⟨Z778,(R u96 Z1511 96),(R Z2326 u125 125),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z978,(R u1 Z1653 1),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3412⟩⟩,⟨⟨⟨Z437,(R (R Z4022 u43 43) u107 107),Z437,Z437⟩,Z1163,(R u6 Z1915 6),Z2755⟩,⟨⟨(R u6 Z635 6),Z4110,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1400 u32 32),(R u57 Z2072 57),Z2859⟩,⟨Z847,Z1549,Z2343,Z3257⟩,⟨Z1001,Z1721,(R u57 (R u50 Z2490 50) 57),Z3489⟩⟩⟩,⟨⟨⟨⟨Z161,Z3599,Z161,Z161⟩,(R Z1055 u69 69),Z1812,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z503,Z4045,Z503,Z503⟩,(R u57 Z1229 57),(R u7 Z1965 7),Z2794⟩,⟨⟨Z686,Z4132,Z686,Z686⟩,Z1430,Z2161,Z2903⟩,⟨Z911,Z1579,Z2381,Z3307⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3665,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1095 70),Z1842,Z2690⟩,⟨⟨Z566,Z4065,Z566,Z566⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z2002 71),Z2821⟩,⟨⟨(R u71 Z729 71),Z4156,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1486,Z2280,(R u122 (R u121 Z2979 121) 122)⟩,⟨(R Z945 u67 67),(R u96 Z1631 96),Z2424,Z3372⟩⟩,⟨⟨⟨(R Z391 u137 137),Z3818,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1130 7),Z1883,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z610,Z4085,Z610,Z610⟩,Z1375,Z2043,Z2844⟩,⟨Z792,Z1516,Z2330,(R u122 Z3201 122)⟩,⟨Z984,(R u65 Z1679 65),Z2470,Z3422⟩⟩,⟨⟨⟨Z448,Z4027,Z448,Z448⟩,(R (R Z1189 u8 8) u32 32),(R u6 Z1923 6),Z2761⟩,⟨⟨(R u6 Z644 6),Z4114,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1406 96),(R Z2086 u43 43),(R (R Z2883 u64 64) u184 184)⟩,⟨(R u50 Z858 50),(R Z1555 u32 32),Z2351,(R Z3261 u125 125)⟩,⟨Z1013,(R (R Z1744 u66 66) u114 114),(R u57 Z2499 57),Z3501⟩⟩⟩,⟨⟨⟨⟨Z187,Z3613,Z187,Z187⟩,(R u6 Z1065 6),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2639⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z4049,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R u57 Z1235 57),(R u7 Z1973 7),(R Z2804 u114 114)⟩,⟨⟨(R u7 Z697 7),Z4137,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1451 u61 61) u157 157),Z2262,Z2908⟩,⟨(R Z921 u3 3),(R u96 Z1617 96),Z2386,Z3311⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3690,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1102 70),Z1849,(R Z2694 u114 114)⟩,⟨⟨Z576,Z4069,Z576,Z576⟩,Z1322,Z2011,Z2830⟩,⟨⟨Z739,Z4160,Z739,Z739⟩,Z1491,(R (R Z2301 u61 61) u173 173),(R u122 Z3090 122)⟩,⟨Z951,(R u96 Z1635 96),(R Z2433 u107 107),Z3378⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3866,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1146 71),Z1890,Z2742⟩,⟨⟨Z618,Z4089,Z618,Z618⟩,Z1383,Z2051,Z2849⟩,⟨(R u1 Z804 1),(R u96 Z1520 96),Z2334,Z3211⟩,⟨Z990,Z1698,Z2476,Z3443⟩⟩,⟨⟨⟨Z459,Z4031,Z459,Z459⟩,(R u96 Z1194 96),(R u70 Z1938 70),(R u50 Z2766 50)⟩,⟨⟨(R u6 Z653 6),Z4119,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1410,Z2126,Z2888⟩,⟨Z872,(R u96 Z1564 96),Z2359,Z3293⟩,⟨Z1032,(R (R Z1768 u3 3) u43 43),(R u57 Z2506 57),Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3550,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1041,Z1784,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R Z472 u66 66),Z4037,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u96 Z1204 96),(R u70 Z1947 70),Z2777⟩,⟨⟨(R u70 Z670 70),(R (R Z4124 u43 43) u107 107),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1415,(R (R Z2142 u58 58) u170 170),Z2895⟩,⟨(R (R Z896 u66 66) u114 114),(R u96 Z1570 96),Z2365,Z3298⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3642,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1074 6),Z1831,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4057,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1277,(R u71 Z1988 71),Z2811⟩,⟨⟨(R u71 Z714 71),Z4143,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,Z2269,(R u57 Z2927 57)⟩,⟨Z929,(R u96 Z1622 96),(R Z2404 u43 43),Z3321⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3754,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1118 7),Z1866,Z2700⟩,⟨⟨Z590,Z4075,Z590,Z590⟩,(R (R Z1348 u59 59) u155 155),Z2028,Z2836⟩,⟨⟨Z772,Z4165,Z772,Z772⟩,(R u96 Z1508 96),Z2317,Z3158⟩,⟨(R (R Z973 u52 52) u148 148),(R u1 Z1644 1),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3386⟩⟩,⟨⟨⟨Z431,Z4018,Z431,Z431⟩,(R u71 Z1155 71),Z1905,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z628 u69 69),Z4107,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1391,(R Z2062 u72 72),Z2856⟩,⟨(R u65 Z830 65),Z1545,Z2340,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z998,(R u50 Z1710 50),Z2485,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3585,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1051 u69 69),(R (R Z1798 u67 67) u107 107),Z2594⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z4042,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R u57 Z1223 57),Z1952,Z2787⟩,⟨⟨(R u70 Z677 70),(R (R Z4129 u43 43) u107 107),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1421,(R u122 Z2157 122),Z2900⟩,⟨Z902,Z1575,Z2376,Z3304⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3651,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1089 70),Z1837,Z2681⟩,⟨⟨Z557,Z4061,Z557,Z557⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1997 71),Z2817⟩,⟨⟨(R u71 Z723 71),Z4153,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1479 u89 89) u125 125),(R Z2273 u107 107),(R u122 (R u121 Z2975 121) 122)⟩,⟨Z937,(R u96 Z1627 96),Z2416,Z3352⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3813,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1126 7),Z1879,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R Z602 u5 5),(R (R Z4080 u43 43) u107 107),(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1372 u89 89) u123 123),Z2038,Z2840⟩,⟨(R u96 Z781 96),Z1512,(R (R Z2327 u105 105) u125 125),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z980,(R u1 Z1655 1),Z2463,Z3413⟩⟩,⟨⟨⟨Z440,Z4023,Z440,Z440⟩,Z1176,(R u6 Z1918 6),(R u50 Z2758 50)⟩,⟨⟨(R u6 Z638 6),Z4111,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1402 96),(R u57 Z2074 57),Z2862⟩,⟨(R u50 Z849 50),Z1550,Z2345,(R (R Z3258 u123 123) u125 125)⟩,⟨Z1002,Z1730,(R u57 (R u50 Z2493 50) 57),Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3602,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R Z1056 u69 69),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2626⟩,⟨⟨Z506,Z4046,Z506,Z506⟩,(R u57 Z1231 57),(R u7 Z1967 7),(R Z2800 u114 114)⟩,⟨⟨(R u7 Z691 7),Z4134,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1434,(R u122 Z2163 122),Z2904⟩,⟨Z913,Z1586,Z2382,(R u96 Z3308 96)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3668,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1097 70),Z1846,Z2691⟩,⟨⟨Z568,Z4066,Z568,Z568⟩,Z1312,(R u71 Z2003 71),Z2823⟩,⟨⟨(R u71 Z730 71),Z4157,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,Z2283,(R u122 (R u121 Z2982 121) 122)⟩,⟨(R Z947 u67 67),(R u96 Z1632 96),(R Z2429 u107 107),Z3373⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3823,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1139 71),Z1884,Z2729⟩,⟨⟨Z612,Z4086,Z612,Z612⟩,Z1377,Z2045,Z2845⟩,⟨(R u1 Z795 1),Z1517,Z2331,(R u122 Z3202 122)⟩,⟨Z986,(R (R Z1687 u105 105) u113 113),Z2471,Z3424⟩⟩,⟨⟨⟨Z450,Z4028,Z450,Z450⟩,Z1190,(R u6 Z1924 6),Z2762⟩,⟨⟨(R u6 Z647 6),Z4115,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1407 96),Z2117,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u50 Z860 50),(R u96 Z1561 96),Z2356,(R Z3262 u123 123)⟩,⟨Z1019,(R (R Z1745 u66 66) u114 114),(R u57 Z2502 57),Z3505⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3632,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1067 6),Z1827,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4051,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1269,(R u7 Z1974 7),(R Z2805 u114 114)⟩,⟨⟨(R u7 Z700 7),Z4138,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1453 u61 61) u157 157),Z2264,Z2909⟩,⟨(R Z924 u3 3),(R u96 Z1618 96),Z2390,Z3317⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3696,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1103 70),Z1850,(R Z2695 u114 114)⟩,⟨⟨Z577,Z4071,Z577,Z577⟩,Z1333,Z2016,Z2832⟩,⟨⟨Z746,Z4161,Z746,Z746⟩,Z1499,(R (R Z2302 u61 61) u173 173),(R u122 Z3092 122)⟩,⟨Z952,(R u96 Z1636 96),(R Z2434 u107 107),Z3380⟩⟩,⟨⟨⟨Z421,Z3868,Z421,Z421⟩,(R u71 Z1148 71),Z1892,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z619,Z4102,Z619,Z619⟩,Z1384,Z2054,Z2850⟩,⟨(R u1 Z806 1),(R u96 Z1522 96),Z2335,Z3231⟩,⟨Z992,(R u50 Z1701 50),Z2479,Z3445⟩⟩,⟨⟨⟨Z460,Z4032,Z460,Z460⟩,Z1196,(R u70 Z1940 70),Z2767⟩,⟨⟨(R u70 Z661 70),Z4120,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1411,Z2135,Z2889⟩,⟨Z873,(R u96 Z1565 96),Z2360,(R u96 Z3294 96)⟩,⟨Z1034,(R (R Z1772 u3 3) u43 43),(R u50 Z2547 50),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3551,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1043,(R (R Z1794 u67 67) u107 107),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R Z473 u66 66),(R (R Z4038 u43 43) u107 107),(R Z473 u66 66),(R Z473 u66 66)⟩,(R u96 Z1207 96),(R u70 Z1949 70),Z2781⟩,⟨⟨(R u70 Z673 70),(R (R Z4126 u43 43) u107 107),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1418 96),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2896⟩,⟨(R (R Z897 u66 66) u114 114),Z1571,Z2366,(R u96 Z3299 96)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3644,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1076 6),Z1832,Z2678⟩,⟨⟨Z554,Z4058,Z554,Z554⟩,Z1280,(R u71 Z1991 71),Z2813⟩,⟨⟨(R u71 Z717 71),Z4144,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1476 u89 89) u125 125),(R Z2270 u107 107),(R u57 Z2928 57)⟩,⟨Z931,(R u96 Z1623 96),Z2410,Z3327⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3756,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1120 7),Z1869,Z2707⟩,⟨⟨Z596,Z4076,Z596,Z596⟩,Z1365,(R Z2033 u8 8),Z2837⟩,⟨⟨(R u96 Z775 96),Z4166,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1509 96),(R (R Z2323 u105 105) u125 125),Z3178⟩,⟨(R (R Z975 u52 52) u148 148),(R u1 Z1647 1),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3388⟩⟩,⟨⟨⟨Z433,Z4020,Z433,Z433⟩,(R u71 Z1156 71),(R u6 Z1912 6),Z2753⟩,⟨⟨(R Z630 u69 69),Z4108,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1395,(R Z2063 u72 72),Z2857⟩,⟨(R (R Z840 u89 89) u113 113),Z1546,Z2341,Z3245⟩,⟨Z999,(R Z1715 u2 2),Z2486,Z3473⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3586,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1053 u69 69),Z1799,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z4043,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,(R u57 Z1225 57),Z1958,Z2788⟩,⟨⟨(R u70 Z679 70),(R (R Z4130 u43 43) u107 107),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1425,(R u122 Z2159 122),Z2901⟩,⟨Z905,Z1576,Z2378,(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3661,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1091 70),Z1839,Z2682⟩,⟨⟨Z560,Z4062,Z560,Z560⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1999 71),Z2818⟩,⟨⟨(R u71 Z726 71),Z4154,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1480 u89 89) u125 125),(R Z2274 u107 107),(R u122 (R u121 Z2976 121) 122)⟩,⟨Z939,(R u96 Z1628 96),Z2418,Z3357⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3816,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1127 7),Z1880,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z607,Z4082,Z607,Z607⟩,(R Z1373 u123 123),Z2040,Z2841⟩,⟨(R u96 Z784 96),Z1513,(R (R Z2328 u105 105) u125 125),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z981,(R u65 Z1670 65),Z2464,Z3415⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4024,(R Z442 u2 2),(R Z442 u2 2)⟩,(R (R Z1184 u8 8) u32 32),(R u6 Z1920 6),(R u50 Z2759 50)⟩,⟨⟨(R u6 Z641 6),Z4112,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1403,(R u57 Z2081 57),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u50 Z854 50),Z1552,Z2346,(R (R Z3259 u123 123) u125 125)⟩,⟨Z1003,(R (R Z1742 u66 66) u114 114),(R u57 (R u50 Z2496 50) 57),Z3495⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3610,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1057,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2627⟩,⟨⟨Z512,Z4047,Z512,Z512⟩,(R u57 Z1232 57),(R u7 Z1968 7),(R Z2801 u114 114)⟩,⟨⟨(R u7 Z694 7),Z4135,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1439,(R Z2165 u105 105),Z2906⟩,⟨Z916,(R u96 Z1615 96),Z2384,(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3670,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1099 70),Z1847,Z2692⟩,⟨⟨Z574,(R (R Z4067 u43 43) u107 107),Z574,Z574⟩,(R u122 Z1315 122),(R u71 Z2004 71),Z2824⟩,⟨⟨(R u71 Z732 71),Z4158,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,(R (R Z2297 u61 61) u173 173),Z3052⟩,⟨(R Z949 u67 67),(R u96 Z1633 96),(R Z2430 u107 107),Z3375⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3824,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1142 71),Z1886,Z2730⟩,⟨⟨Z613,Z4087,Z613,Z613⟩,Z1378,Z2048,Z2846⟩,⟨(R u1 Z798 1),(R u96 Z1518 96),Z2332,(R u122 Z3203 122)⟩,⟨Z987,Z1693,Z2472,Z3425⟩⟩,⟨⟨⟨Z451,Z4029,Z451,Z451⟩,(R u96 Z1191 96),(R u6 Z1925 6),(R u50 Z2764 50)⟩,⟨⟨(R u6 Z650 6),Z4117,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1408 96),Z2122,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u50 Z863 50),(R u96 Z1562 96),Z2357,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z1025 u5 5),Z1746,(R u57 Z2503 57),Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3633,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1069 6),Z1828,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z527,Z4052,Z527,Z527⟩,Z1272,(R u7 Z1976 7),Z2806⟩,⟨⟨(R u7 Z701 7),Z4139,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1454 u61 61) u157 157),Z2266,Z2910⟩,⟨Z925,(R u96 Z1619 96),Z2392,Z3318⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3703,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1105,Z1851,(R Z2696 u114 114)⟩,⟨⟨Z578,Z4072,Z578,Z578⟩,(R (R Z1344 u59 59) u155 155),Z2019,Z2833⟩,⟨⟨Z752,Z4162,Z752,Z752⟩,Z1500,Z2304,(R u122 Z3093 122)⟩,⟨Z962,(R u96 Z1637 96),Z2435,Z3382⟩⟩,⟨⟨⟨Z424,Z4015,Z424,Z424⟩,(R u71 Z1150 71),Z1895,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z622,(R (R Z4103 u43 43) u107 107),Z622,Z622⟩,Z1385,(R Z2059 u72 72),Z2853⟩,⟨(R u1 Z811 1),(R u96 Z1523 96),Z2336,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z993,Z1704,Z2482,Z3446⟩⟩,⟨⟨⟨Z463,Z4033,Z463,Z463⟩,(R u96 Z1198 96),(R u70 Z1941 70),Z2768⟩,⟨⟨(R u70 Z664 70),Z4121,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1412 96),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2890⟩,⟨Z882,(R u96 Z1566 96),Z2361,Z3295⟩,⟨Z1035,Z1773,(R u50 Z2548 50),Z3545⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f yy_bank0 := spliceBase (depth:=6) (n:=217) (p:=yy_prog0) (a:=yy_delta0) baseGood baseGood yy_ready0
    have checked1 : Good4 f yy_bank1 := spliceBase (depth:=6) (n:=217) (p:=yy_prog1) (a:=yy_delta1) baseGood checked0 yy_ready1
    have checked2 : Good4 f yy_bank2 := spliceBase (depth:=6) (n:=217) (p:=yy_prog2) (a:=yy_delta2) baseGood checked1 yy_ready2
    have checked3 : Good4 f yy_bank3 := spliceBase (depth:=6) (n:=217) (p:=yy_prog3) (a:=yy_delta3) baseGood checked2 yy_ready3
    exact refute (finish_target 6 217 checked3 yy_prog4 yy_ready4)
  · have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
    have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
    have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
    have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
    have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
    have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
    have u26 := (R (R (R Z4053 u43 43) u90 90) u107 107)
    have u42 := (R (R (R Z4113 u43 43) u106 106) u107 107)
    have u62 := (R (R (R Z4130 u43 43) u107 107) u126 126)
    have good : Claims4 f s1643516 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1555 u32 32),Z2812,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u6 Z650 6),Z1847,(R (R Z3259 u123 123) u125 125),(R u6 Z650 6)⟩,⟨Z952,(R u57 (R u42 Z2070 42) 57),Z3689,Z952⟩,⟨(R u57 (R u26 Z1223 26) 57),Z2486,Z4027,(R u57 (R u26 Z1223 26) 57)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1586,Z2841,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u7 Z706 7),(R u6 Z1912 6),Z3328,(R u7 Z706 7)⟩,⟨Z1041,(R Z2299 u61 61),Z3775,Z1041⟩,⟨(R Z1345 u59 59),(R (R (R u50 Z2567 50) u52 52) u58 58),Z4072,(R Z1345 u59 59)⟩⟩,⟨⟨(R u42 (R u26 Z437 26) 42),(R u65 Z1673 65),(R (R Z2885 u52 52) u64 64),(R u42 (R u26 Z437 26) 42)⟩,⟨(R u96 Z781 96),(R u7 Z1962 7),Z3441,(R u96 Z781 96)⟩,⟨(R u70 Z1102 70),(R u62 Z2343 62),Z3828,(R u70 Z1102 70)⟩,⟨(R u124 Z1410 124),(R u124 Z2691 124),(R (R Z4128 u43 43) u107 107),(R u124 Z1410 124)⟩⟩,⟨⟨Z599,Z1746,(R u124 Z3096 124),Z599⟩,⟨Z872,Z2005,Z3570,Z872⟩,⟨(R u71 Z1153 71),Z2418,Z3876,(R u71 Z1153 71)⟩,⟨(R (R Z1479 u89 89) u125 125),(R u50 Z2754 50),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u96 Z1563 96),Z2817,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z667 70),Z1852,(R u124 Z3296 124),(R u70 Z667 70)⟩,⟨Z983,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3712,Z983⟩,⟨(R u57 Z1231 57),(R u57 (R u50 Z2496 50) 57),Z4036,(R u57 Z1231 57)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u96 Z1620 96),Z2846,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u71 Z721 71),(R u6 Z1924 6),Z3339,(R u71 Z721 71)⟩,⟨(R Z1051 u69 69),Z2317,Z3784,(R Z1051 u69 69)⟩,⟨(R (R Z1372 u89 89) u123 123),Z2627,Z4084,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z501,(R u50 Z1696 50),Z2907,Z501⟩,⟨(R u1 Z811 1),(R u7 Z1976 7),Z3472,(R u1 Z811 1)⟩,⟨(R u7 Z1118 7),Z2359,Z3835,(R u7 Z1118 7)⟩,⟨(R u124 (R u96 Z1420 96) 124),Z2712,Z4136,(R u124 (R u96 Z1420 96) 124)⟩⟩,⟨⟨Z610,Z1778,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z610⟩,⟨Z898,Z2025,Z3579,Z898⟩,⟨Z1163,(R Z2433 u107 107),Z3880,Z1163⟩,⟨(R u26 Z1487 26),(R u62 (R u50 Z2764 50) 62),(R u26 Z1487 26),(R u26 Z1487 26)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u96 Z1567 96),Z2833,(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z674 70),Z1880,(R u124 (R u96 Z3308 96) 124),(R u70 Z674 70)⟩,⟨Z1001,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3735,Z1001⟩,⟨(R u26 Z1277 26),(R u57 Z2506 57),Z4043,(R u26 Z1277 26)⟩⟩,⟨⟨(R u65 Z399 65),(R u96 Z1636 96),Z2853,(R u65 Z399 65)⟩,⟨(R u71 Z729 71),(R u70 Z1941 70),Z3376,(R u71 Z729 71)⟩,⟨(R u6 Z1077 6),(R (R Z2327 u105 105) u125 125),Z3801,(R u6 Z1077 6)⟩,⟨(R u26 Z1378 26),(R (R Z2642 u113 113) u123 123),Z4107,(R u26 Z1378 26)⟩⟩,⟨⟨(R (R Z525 u67 67) u107 107),(R u50 Z1705 50),(R u57 Z2926 57),(R (R Z525 u67 67) u107 107)⟩,⟨(R (R Z840 u89 89) u113 113),(R u71 Z1993 71),Z3524,(R (R Z840 u89 89) u113 113)⟩,⟨(R u7 Z1130 7),Z2385,Z3841,(R u7 Z1130 7)⟩,⟨(R Z1450 u61 61),Z2729,Z4143,(R Z1450 u61 61)⟩⟩,⟨⟨Z622,Z1800,Z3231,Z622⟩,⟨Z929,Z2043,Z3593,Z929⟩,⟨(R u96 Z1191 96),(R (R Z2458 u44 44) u64 64),Z3884,(R u96 Z1191 96)⟩,⟨(R u96 Z1509 96),Z2783,(R u96 Z1509 96),(R u96 Z1509 96)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1573,Z2837,(R u70 Z277 70)⟩,⟨(R u7 Z700 7),Z1892,Z3318,(R u7 Z700 7)⟩,⟨(R Z1027 u5 5),(R u124 Z2269 124),Z3759,(R Z1027 u5 5)⟩,⟨(R (R u26 Z1294 26) u58 58),(R (R (R u50 Z2562 50) u52 52) u58 58),Z4065,(R (R u26 Z1294 26) u58 58)⟩⟩,⟨⟨(R u26 Z424 26),(R u1 Z1644 1),Z2857,(R u26 Z424 26)⟩,⟨Z739,(R u70 Z1949 70),Z3385,Z739⟩,⟨(R u70 Z1093 70),(R u62 Z2332 62),Z3823,(R u70 Z1093 70)⟩,⟨(R u96 Z1406 96),Z2680,(R (R Z4123 u43 43) u107 107),(R u96 Z1406 96)⟩⟩,⟨⟨Z579,(R (R Z1742 u66 66) u114 114),(R u124 (R u122 Z3089 122) 124),Z579⟩,⟨(R u26 Z856 26),(R u71 Z2000 71),Z3564,(R u26 Z856 26)⟩,⟨(R u71 Z1146 71),Z2410,Z3868,(R u71 Z1146 71)⟩,⟨Z1468,(R Z2750 u125 125),Z4157,Z1468⟩⟩,⟨⟨Z633,Z1834,(R (R Z3237 u59 59) u61 61),Z633⟩,⟨Z939,Z2054,Z3651,Z939⟩,⟨(R u96 Z1204 96),Z2479,(R (R Z4022 u43 43) u107 107),(R u96 Z1204 96)⟩,⟨Z1547,Z2806,Z1547,Z1547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1558 u32 32),Z2813,(R u65 Z31 65)⟩,⟨(R u6 Z653 6),Z1848,(R (R Z3260 u123 123) u125 125),(R u6 Z653 6)⟩,⟨(R Z973 u52 52),(R u57 (R u42 Z2072 42) 57),Z3707,(R Z973 u52 52)⟩,⟨(R u57 (R u26 Z1225 26) 57),Z2487,Z4028,(R u57 (R u26 Z1225 26) 57)⟩⟩,⟨⟨(R u71 Z311 71),(R u96 Z1615 96),Z2843,(R u71 Z311 71)⟩,⟨(R u71 Z714 71),(R u6 Z1918 6),Z3333,(R u71 Z714 71)⟩,⟨Z1043,(R Z2301 u61 61),Z3776,Z1043⟩,⟨(R Z1346 u59 59),Z2594,Z4073,(R Z1346 u59 59)⟩⟩,⟨⟨(R u42 (R u26 Z440 26) 42),(R u65 Z1679 65),Z2902,(R u42 (R u26 Z440 26) 42)⟩,⟨(R u96 Z784 96),(R u7 Z1967 7),Z3443,(R u96 Z784 96)⟩,⟨(R u70 Z1103 70),(R u62 Z2345 62),Z3829,(R u70 Z1103 70)⟩,⟨(R u124 Z1411 124),(R u124 Z2693 124),(R (R Z4131 u43 43) u107 107),(R u124 Z1411 124)⟩⟩,⟨⟨(R Z601 u5 5),Z1752,(R u124 Z3098 124),(R Z601 u5 5)⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),Z2011,Z3572,(R (R (R Z895 u66 66) u90 90) u114 114)⟩,⟨(R u71 Z1155 71),Z2422,Z3877,(R u71 Z1155 71)⟩,⟨(R (R Z1480 u89 89) u125 125),(R u62 Z2755 62),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨Z161,(R u96 Z1564 96),Z2823,Z161⟩,⟨(R u70 Z668 70),Z1858,(R u124 (R u96 Z3297 96) 124),(R u70 Z668 70)⟩,⟨Z996,(R (R (R u42 Z2140 42) u44 44) u58 58),Z3713,Z996⟩,⟨(R u57 Z1232 57),(R u57 (R u50 Z2497 50) 57),(R (R Z4038 u43 43) u107 107),(R u57 Z1232 57)⟩⟩,⟨⟨(R u1 Z373 1),(R u96 Z1621 96),Z2847,(R u1 Z373 1)⟩,⟨(R u71 Z723 71),(R u70 Z1935 70),Z3341,(R u71 Z723 71)⟩,⟨(R Z1053 u69 69),(R (R Z2323 u105 105) u125 125),Z3786,(R Z1053 u69 69)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2630,Z4086,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨Z503,(R u42 Z1698 42),Z2909,Z503⟩,⟨(R u65 Z821 65),(R u7 Z1978 7),Z3509,(R u65 Z821 65)⟩,⟨(R u7 Z1124 7),(R (R Z2380 u106 106) u126 126),Z3837,(R u7 Z1124 7)⟩,⟨(R u124 Z1421 124),Z2713,Z4139,(R u124 Z1421 124)⟩⟩,⟨⟨Z616,Z1784,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z616⟩,⟨Z905,Z2028,Z3581,Z905⟩,⟨Z1176,Z2435,Z3881,Z1176⟩,⟨(R u62 (R u26 Z1488 26) 62),(R u62 (R u50 Z2770 50) 62),(R u62 (R u26 Z1488 26) 62),(R u62 (R u26 Z1488 26) 62)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u96 Z1569 96),Z2834,(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z676 70),Z1883,(R u124 (R u96 Z3309 96) 124),(R u70 Z676 70)⟩,⟨Z1002,(R u124 Z2266 124),Z3737,Z1002⟩,⟨(R (R u26 Z1291 26) u58 58),(R u50 Z2547 50),Z4044,(R (R u26 Z1291 26) u58 58)⟩⟩,⟨⟨(R u65 Z405 65),(R u96 Z1637 96),Z2854,(R u65 Z405 65)⟩,⟨(R u71 Z730 71),(R u70 Z1944 70),Z3378,(R u71 Z730 71)⟩,⟨(R u70 Z1086 70),(R (R Z2328 u105 105) u125 125),Z3803,(R u70 Z1086 70)⟩,⟨Z1383,(R (R Z2644 u113 113) u123 123),Z4108,Z1383⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),(R u50 (R u42 Z1707 42) 50),(R u57 Z2927 57),(R (R Z526 u67 67) u107 107)⟩,⟨Z845,(R u71 Z1994 71),Z3545,Z845⟩,⟨(R u71 Z1139 71),Z2390,Z3854,(R u71 Z1139 71)⟩,⟨(R Z1451 u61 61),Z2742,Z4146,(R Z1451 u61 61)⟩⟩,⟨⟨Z625,(R (R Z1825 u44 44) u52 52),(R (R (R Z3232 u59 59) u61 61) u64 64),Z625⟩,⟨Z931,Z2045,Z3596,Z931⟩,⟨(R u96 Z1194 96),(R (R Z2460 u44 44) u64 64),Z4015,(R u96 Z1194 96)⟩,⟨(R u96 Z1510 96),(R (R Z2800 u114 114) u126 126),(R u96 Z1510 96),(R u96 Z1510 96)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1575,Z2838,(R u70 Z278 70)⟩,⟨(R u7 Z701 7),Z1895,Z3319,(R u7 Z701 7)⟩,⟨Z1032,(R (R Z2271 u106 106) u107 107),Z3760,Z1032⟩,⟨(R (R u26 Z1295 26) u58 58),(R (R (R u50 Z2563 50) u52 52) u58 58),(R (R Z4067 u43 43) u107 107),(R (R u26 Z1295 26) u58 58)⟩⟩,⟨⟨(R u26 Z427 26),(R u1 Z1650 1),Z2859,(R u26 Z427 26)⟩,⟨(R (R Z760 u8 8) u32 32),(R u70 Z1951 70),Z3386,(R (R Z760 u8 8) u32 32)⟩,⟨(R u70 Z1097 70),Z2333,Z3824,(R u70 Z1097 70)⟩,⟨(R u96 Z1407 96),(R u124 Z2681 124),(R (R Z4124 u43 43) u107 107),(R u96 Z1407 96)⟩⟩,⟨⟨Z580,(R (R (R Z1743 u66 66) u106 106) u114 114),(R u124 (R u122 Z3090 122) 124),Z580⟩,⟨(R u50 Z858 50),(R u71 Z2002 71),Z3566,(R u50 Z858 50)⟩,⟨(R u71 Z1148 71),Z2411,Z3873,(R u71 Z1148 71)⟩,⟨(R (R Z1476 u89 89) u125 125),(R (R Z2751 u113 113) u125 125),Z4158,(R (R Z1476 u89 89) u125 125)⟩⟩,⟨⟨(R u6 Z642 6),Z1837,Z3247,(R u6 Z642 6)⟩,⟨(R Z945 u67 67),(R Z2059 u72 72),Z3656,(R Z945 u67 67)⟩,⟨(R u96 Z1207 96),Z2482,Z4023,(R u96 Z1207 96)⟩,⟨Z1549,Z2807,Z1549,Z1549⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u96 Z1561 96),Z2814,(R u65 Z32 65)⟩,⟨(R u70 Z661 70),Z1850,(R (R Z3263 u123 123) u125 125),(R u70 Z661 70)⟩,⟨(R Z976 u52 52),(R u57 (R u42 Z2074 42) 57),Z3708,(R Z976 u52 52)⟩,⟨(R u57 (R u26 Z1226 26) 57),(R u57 (R u50 Z2490 50) 57),Z4033,(R u57 (R u26 Z1226 26) 57)⟩⟩,⟨⟨(R u71 Z312 71),(R u96 Z1618 96),Z2844,(R u71 Z312 71)⟩,⟨(R u71 Z717 71),(R u6 Z1920 6),Z3335,(R u71 Z717 71)⟩,⟨Z1045,(R Z2302 u61 61),Z3778,Z1045⟩,⟨(R (R Z1370 u89 89) u123 123),(R (R Z2615 u52 52) u59 59),Z4076,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),(R (R Z1687 u105 105) u113 113),Z2904,(R (R (R Z472 u66 66) u90 90) u106 106)⟩,⟨(R Z787 u72 72),(R u7 Z1968 7),Z3446,(R Z787 u72 72)⟩,⟨Z1105,(R u62 (R u42 Z2348 42) 62),Z3830,Z1105⟩,⟨(R u96 Z1418 96),(R Z2696 u114 114),Z4132,(R u96 Z1418 96)⟩⟩,⟨⟨(R Z602 u5 5),(R (R Z1768 u3 3) u43 43),(R u124 (R Z3103 u123 123) 124),(R Z602 u5 5)⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),Z2019,Z3574,(R (R (R Z896 u66 66) u90 90) u114 114)⟩,⟨(R u71 Z1156 71),Z2424,Z3878,(R u71 Z1156 71)⟩,⟨Z1481,(R u62 (R u50 Z2758 50) 62),Z1481,Z1481⟩⟩⟩,⟨⟨⟨Z187,(R u96 Z1565 96),Z2824,Z187⟩,⟨(R u70 Z670 70),Z1869,(R u96 Z3300 96),(R u70 Z670 70)⟩,⟨Z999,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3715,Z999⟩,⟨(R u26 Z1274 26),(R u57 Z2499 57),Z4039,(R u26 Z1274 26)⟩⟩,⟨⟨(R u1 Z376 1),(R u96 Z1634 96),Z2849,(R u1 Z376 1)⟩,⟨(R u71 Z726 71),(R u70 Z1938 70),Z3372,(R u71 Z726 71)⟩,⟨(R u6 Z1071 6),(R (R Z2325 u105 105) u125 125),Z3787,(R u6 Z1071 6)⟩,⟨Z1375,Z2639,Z4089,Z1375⟩⟩,⟨⟨Z506,(R u50 Z1699 50),Z2910,Z506⟩,⟨(R u65 Z824 65),(R u71 Z1988 71),Z3512,(R u65 Z824 65)⟩,⟨(R u7 Z1126 7),(R (R Z2381 u106 106) u126 126),Z3839,(R u7 Z1126 7)⟩,⟨Z1428,(R Z2721 u61 61),Z4141,Z1428⟩⟩,⟨⟨Z618,(R (R Z1794 u67 67) u107 107),(R u62 (R (R Z3183 u58 58) u61 61) 62),Z618⟩,⟨Z907,(R Z2033 u8 8),Z3589,Z907⟩,⟨(R (R Z1184 u8 8) u32 32),Z2437,Z3882,(R (R Z1184 u8 8) u32 32)⟩,⟨(R u62 (R u26 Z1499 26) 62),(R u62 (R u50 Z2771 50) 62),(R u62 (R u26 Z1499 26) 62),(R u62 (R u26 Z1499 26) 62)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u96 Z1570 96),Z2835,(R u6 Z261 6)⟩,⟨(R u70 Z677 70),Z1886,(R u96 Z3310 96),(R u70 Z677 70)⟩,⟨Z1003,Z2267,Z3754,Z1003⟩,⟨(R (R u26 Z1292 26) u58 58),(R u50 Z2548 50),Z4047,(R (R u26 Z1292 26) u58 58)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u96 Z1638 96),Z2855,(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z732 71),(R u70 Z1946 70),Z3382,(R u71 Z732 71)⟩,⟨(R u70 Z1089 70),Z2329,Z3805,(R u70 Z1089 70)⟩,⟨(R u26 Z1389 26),(R (R Z2646 u113 113) u123 123),Z4109,(R u26 Z1389 26)⟩⟩,⟨⟨Z574,(R u50 (R u42 Z1710 42) 50),(R u57 Z2928 57),Z574⟩,⟨(R u26 Z847 26),(R u71 Z1997 71),Z3546,(R u26 Z847 26)⟩,⟨(R u71 Z1142 71),Z2392,Z3861,(R u71 Z1142 71)⟩,⟨(R Z1453 u61 61),(R (R Z2747 u113 113) u125 125),Z4153,(R Z1453 u61 61)⟩⟩,⟨⟨(R Z627 u69 69),Z1828,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z627 u69 69)⟩,⟨Z933,Z2048,Z3610,Z933⟩,⟨(R u96 Z1198 96),(R (R Z2461 u44 44) u64 64),Z4017,(R u96 Z1198 96)⟩,⟨(R (R Z1532 u90 90) u126 126),(R (R Z2801 u114 114) u126 126),(R (R Z1532 u90 90) u126 126),(R (R Z1532 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1576,Z2839,(R u70 Z279 70)⟩,⟨(R u7 Z703 7),(R Z1900 u69 69),Z3320,(R u7 Z703 7)⟩,⟨Z1035,Z2276,Z3762,Z1035⟩,⟨Z1322,(R (R (R u50 Z2565 50) u52 52) u58 58),Z4068,Z1322⟩⟩,⟨⟨(R u42 (R u26 Z431 26) 42),(R u1 Z1659 1),(R (R Z2880 u52 52) u64 64),(R u42 (R u26 Z431 26) 42)⟩,⟨(R u96 Z771 96),Z1952,Z3388,(R u96 Z771 96)⟩,⟨(R u70 Z1099 70),(R u62 (R u42 Z2335 42) 62),Z3826,(R u70 Z1099 70)⟩,⟨(R u124 (R u96 Z1408 96) 124),(R u124 Z2682 124),(R (R Z4126 u43 43) u107 107),(R u124 (R u96 Z1408 96) 124)⟩⟩,⟨⟨Z590,(R (R (R Z1744 u66 66) u106 106) u114 114),(R u124 (R u122 Z3092 122) 124),Z590⟩,⟨(R u50 (R u26 Z860 26) 50),(R u71 Z2003 71),Z3568,(R u50 (R u26 Z860 26) 50)⟩,⟨(R u71 Z1150 71),Z2412,Z3874,(R u71 Z1150 71)⟩,⟨(R (R Z1477 u89 89) u125 125),(R (R Z2752 u113 113) u125 125),Z4161,(R (R Z1477 u89 89) u125 125)⟩⟩,⟨⟨(R u6 Z644 6),Z1839,Z3257,(R u6 Z644 6)⟩,⟨(R Z947 u67 67),(R Z2060 u72 72),Z3663,(R Z947 u67 67)⟩,⟨(R Z1212 u72 72),Z2483,Z4024,(R Z1212 u72 72)⟩,⟨Z1550,Z2808,Z1550,Z1550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u96 Z1562 96),Z2815,(R u65 Z33 65)⟩,⟨(R u70 Z664 70),Z1851,(R u124 Z3295 124),(R u70 Z664 70)⟩,⟨Z978,(R u42 Z2126 42),Z3710,Z978⟩,⟨(R u57 Z1229 57),(R u57 (R u50 Z2493 50) 57),Z4034,(R u57 Z1229 57)⟩⟩,⟨⟨(R u71 Z313 71),(R u96 Z1619 96),Z2845,(R u71 Z313 71)⟩,⟨(R u71 Z720 71),(R u6 Z1923 6),Z3337,(R u71 Z720 71)⟩,⟨Z1048,Z2304,Z3780,Z1048⟩,⟨(R (R Z1371 u89 89) u123 123),(R (R Z2616 u52 52) u59 59),(R (R Z4080 u43 43) u107 107),(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),Z1693,Z2906,(R (R (R Z473 u66 66) u90 90) u106 106)⟩,⟨(R u1 Z798 1),(R u7 Z1974 7),Z3469,(R u1 Z798 1)⟩,⟨(R u7 Z1116 7),Z2357,Z3833,(R u7 Z1116 7)⟩,⟨(R u124 (R u96 Z1419 96) 124),Z2700,Z4134,(R u124 (R u96 Z1419 96) 124)⟩⟩,⟨⟨Z609,Z1775,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z609⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),Z2023,Z3577,(R (R (R Z897 u66 66) u90 90) u114 114)⟩,⟨Z1158,(R Z2430 u107 107),Z3879,Z1158⟩,⟨(R u26 Z1486 26),(R u62 Z2761 62),(R u26 Z1486 26),(R u26 Z1486 26)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u96 Z1566 96),Z2829,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z673 70),(R Z1875 u5 5),(R u124 Z3307 124),(R u70 Z673 70)⟩,⟨Z1000,(R (R u42 Z2142 42) u58 58),Z3733,Z1000⟩,⟨(R u26 Z1275 26),(R u57 Z2505 57),Z4042,(R u26 Z1275 26)⟩⟩,⟨⟨(R u65 Z396 65),(R u96 Z1635 96),Z2850,(R u65 Z396 65)⟩,⟨(R u71 Z727 71),(R u70 Z1940 70),Z3373,(R u71 Z727 71)⟩,⟨(R u6 Z1074 6),(R Z2326 u125 125),Z3789,(R u6 Z1074 6)⟩,⟨(R u26 Z1377 26),(R (R Z2641 u113 113) u123 123),(R (R Z4103 u43 43) u107 107),(R u26 Z1377 26)⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R u50 (R u42 Z1701 42) 50),Z2911,(R (R Z522 u67 67) u107 107)⟩,⟨(R u65 Z830 65),(R u71 Z1991 71),Z3519,(R u65 Z830 65)⟩,⟨(R u7 Z1127 7),Z2382,Z3840,(R u7 Z1127 7)⟩,⟨Z1430,(R Z2722 u61 61),Z4142,Z1430⟩⟩,⟨⟨Z619,(R (R Z1798 u67 67) u107 107),Z3211,Z619⟩,⟨Z928,Z2042,Z3591,Z928⟩,⟨(R (R Z1187 u8 8) u32 32),(R (R Z2456 u44 44) u64 64),Z3883,(R (R Z1187 u8 8) u32 32)⟩,⟨(R u62 (R u26 Z1500 26) 62),Z2782,(R u62 (R u26 Z1500 26) 62),(R u62 (R u26 Z1500 26) 62)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1571,Z2836,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z679 70),Z1889,Z3317,(R u70 Z679 70)⟩,⟨Z1009,(R u124 Z2268 124),Z3756,Z1009⟩,⟨(R (R u26 Z1293 26) u58 58),(R u50 Z2560 50),Z4063,(R (R u26 Z1293 26) u58 58)⟩⟩,⟨⟨Z421,(R u96 Z1639 96),Z2856,Z421⟩,⟨Z735,(R u70 Z1947 70),Z3384,Z735⟩,⟨(R u70 Z1091 70),(R u42 Z2330 42),Z3806,(R u70 Z1091 70)⟩,⟨(R (R Z1400 u32 32) u60 60),(R u124 Z2678 124),Z4112,(R (R Z1400 u32 32) u60 60)⟩⟩,⟨⟨Z578,Z1720,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z578⟩,⟨(R u50 (R u26 Z854 26) 50),(R u71 Z1999 71),Z3563,(R u50 (R u26 Z854 26) 50)⟩,⟨(R u71 Z1144 71),(R Z2404 u43 43),Z3866,(R u71 Z1144 71)⟩,⟨Z1462,(R (R Z2748 u113 113) u125 125),Z4154,Z1462⟩⟩,⟨⟨(R Z628 u69 69),Z1830,(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z628 u69 69)⟩,⟨Z937,Z2049,Z3620,Z937⟩,⟨(R u96 Z1200 96),Z2470,Z4020,(R u96 Z1200 96)⟩,⟨Z1534,(R (R Z2805 u114 114) u126 126),Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1578,Z2840,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u7 Z704 7),(R Z1901 u69 69),Z3321,(R u7 Z704 7)⟩,⟨Z1039,(R Z2297 u61 61),Z3763,Z1039⟩,⟨(R Z1344 u59 59),(R (R u50 Z2566 50) u58 58),Z4071,(R Z1344 u59 59)⟩⟩,⟨⟨(R u26 Z433 26),(R u65 Z1670 65),(R (R Z2881 u52 52) u64 64),(R u26 Z433 26)⟩,⟨(R u96 Z775 96),Z1958,Z3390,(R u96 Z775 96)⟩,⟨(R u70 Z1100 70),(R u62 (R u42 Z2341 42) 62),Z3827,(R u70 Z1100 70)⟩,⟨Z1409,(R u124 Z2690 124),(R (R Z4127 u43 43) u107 107),Z1409⟩⟩,⟨⟨Z596,(R (R (R Z1745 u66 66) u106 106) u114 114),(R u124 (R u122 Z3093 122) 124),Z596⟩,⟨(R u50 (R u26 Z863 26) 50),(R u71 Z2004 71),Z3569,(R u50 (R u26 Z863 26) 50)⟩,⟨(R u71 Z1152 71),Z2416,Z3875,(R u71 Z1152 71)⟩,⟨(R Z1478 u125 125),Z2753,Z4164,(R Z1478 u125 125)⟩⟩,⟨⟨(R u6 Z647 6),Z1846,(R (R Z3258 u123 123) u125 125),(R u6 Z647 6)⟩,⟨Z951,(R Z2061 u72 72),Z3666,Z951⟩,⟨(R u57 (R u26 Z1220 26) 57),Z2484,Z4026,(R u57 (R u26 Z1220 26) 57)⟩,⟨Z1553,Z2811,Z1553,Z1553⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
    exact refute (finish_target 5 217 checked0 prog1 ready1)
