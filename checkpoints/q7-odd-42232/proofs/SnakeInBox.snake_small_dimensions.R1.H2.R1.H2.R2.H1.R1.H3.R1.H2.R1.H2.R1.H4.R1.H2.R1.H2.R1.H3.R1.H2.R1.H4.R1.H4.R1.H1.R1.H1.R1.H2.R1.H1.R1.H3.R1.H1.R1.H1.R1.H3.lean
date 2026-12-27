import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3277149) (lf 286739) (lf 286739)) (lf 12684992683) (lf 1613893) (lf 131407546245323)) (node (node (lf 118207768879251) (lf 131951596797976) (lf 118207768879251) (lf 118207768879251)) (lf 11363464596172608667668) (lf 981897982156300482) (lf 140203773452495)) (node (node (lf 4228112411) (lf 131954281152576) (lf 4228112411) (lf 4228112411)) (lf 7084382990303170461848) (lf 6241820741) (lf 141304358756543)) (node (lf 56628540203047) (lf 69823350956079) (lf 69825364451407) (lf 3326245))) (node (node (node (lf 147339658756124) (lf 3441003) (lf 147339658756124) (lf 147339658756124)) (lf 7449468967) (lf 56629748359235) (lf 7584194605)) (node (node (lf 101715631349911) (lf 136350717116456) (lf 101715631349911) (lf 101715631349911)) (lf 101717107859607) (lf 15906480331) (lf 132507192107217)) (node (node (lf 8191210140627843104918) (lf 128657088397396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 122060220711062) (lf 1157564759124410608)) (node (lf 1035927981531660455) (lf 140200686117023) (lf 1144036915261587614) (lf 3375413))) (node (node (node (lf 10134659219) (lf 3408249) (lf 10134659219) (lf 10134659219)) (lf 62126769446959) (lf 1035941177416278210) (lf 1135039063399170220)) (node (node (lf 120409073885339) (lf 139650057355316) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136297) (lf 14027448523) (lf 24831082546)) (node (node (lf 3422855203) (lf 1966192) (lf 3422855203) (lf 3422855203)) (lf 68723839311901) (lf 1558296054712582170) (lf 3178761)) (node (lf 128105521160357) (lf 11806208975238779568176) (lf 1892455) (lf 3277117))) (node (node (node (lf 99516339658901) (lf 3408255) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 936859236700815496) (lf 69826438291503)) (node (node (lf 10805813403) (lf 116560715481146) (lf 10805813403) (lf 10805813403)) (lf 106115288719529) (lf 132505178595529) (lf 141304224653501)) (node (node (lf 3557138469) (lf 138555109113976) (lf 3557138469) (lf 3557138469)) (lf 139101174472877) (lf 68725718556701) (lf 3490067)) (node (lf 129205167055019) (lf 9445602264933595545776) (lf 132506789404841) (lf 3342663)))) (node (node (node (node (lf 1597587) (lf 3375461) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 5167980613) (lf 1071986469458493610)) (node (node (lf 118209782145171) (lf 98967321215016) (lf 118209782145171) (lf 118209782145171)) (lf 103366442524836) (lf 5167996997) (lf 8855513644349823500462)) (node (node (lf 6375858207) (lf 116561655005256) (lf 6375858207) (lf 6375858207)) (lf 34638710399003) (lf 14832803989) (lf 1153061708313116862)) (node (lf 100616656707747) (lf 69823216705567) (lf 12913148743045081579550) (lf 3408169))) (node (node (node (lf 13691617436) (lf 3375473) (lf 13691617436) (lf 13691617436)) (lf 11879702695) (lf 12027664488512367419458) (lf 8389500973)) (node (node (lf 720660063086346376) (lf 102266661453876) (lf 720660063086346376) (lf 720660063086346376)) (lf 101167352037526) (lf 14832738501) (lf 141303419347177)) (node (node (lf 35736342732825) (lf 1753174) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026805) (lf 8120885321) (lf 3162371)) (node (lf 10920724719606218145828) (lf 140200551866543) (lf 811043) (lf 3506485))) (node (node (node (lf 1237139) (lf 3506553) (lf 1237139) (lf 1237139)) (lf 11215908654132681343016) (lf 40136939708425) (lf 62129856929871)) (node (node (lf 837756402579759250) (lf 116560447045686) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023605) (lf 13893198023) (lf 17181909224)) (node (node (lf 6644129827) (lf 128658296356966) (lf 6644129827) (lf 6644129827)) (lf 106115557187765) (lf 14832853147) (lf 3178765)) (node (lf 8560118005452542083208) (lf 11806208974138999439392) (lf 1612349146651181094) (lf 3375425))) (node (node (node (lf 810733705035423890) (lf 3539327) (lf 810733705035423890) (lf 810733705035423890)) (lf 3691405347) (lf 1663051) (lf 132507192090831)) (node (node (lf 10805813397) (lf 128655343566906) (lf 10805813397) (lf 10805813397)) (lf 136901614297257) (lf 131955422773448) (lf 140754468831420)) (node (lf 99517413499043) (lf 7084401006900703232156) (lf 139103053766813) (lf 3227927)) (node (lf 1053944579064430763) (lf 1597507) (lf 136905372803273) (lf 3342667)))) (node (node (node (node (lf 40134926082057) (lf 3539301) (lf 40134926082057) (lf 40134926082057)) (lf 8707709976289488486564) (lf 112713432342723) (lf 7584194667)) (node (node (lf 963870386017198226) (lf 109962437656616) (lf 963870386017198226) (lf 963870386017198226)) (lf 846777897163456660) (lf 6241787981) (lf 1657386792662171728)) (node (node (lf 12819112095) (lf 128656283091016) (lf 12819112095) (lf 12819112095)) (lf 11584825526706189451290) (lf 6376054855) (lf 141304359002305)) (node (lf 127005875314855) (lf 106115691405495) (lf 140202699612367) (lf 3162411))) (node (node (node (lf 1695903) (lf 3482023) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 118210990497987) (lf 139104127639757)) (node (node (lf 1269787) (lf 117659824472116) (lf 1269787) (lf 1269787)) (lf 35737953558581) (lf 1695823) (lf 141303419314353)) (node (node (lf 106113677893785) (lf 136353804124246) (lf 106113677893785) (lf 106113677893785)) (lf 33539064504349) (lf 5704851481) (lf 3227907)) (node (lf 97318121824421) (lf 7084410014100092207262) (lf 7181459523) (lf 3424567))) (node (node (node (lf 46732801122323) (lf 3375485) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766697) (lf 114912455614661) (lf 62129856897071)) (node (node (lf 2214830107) (lf 126456051843126) (lf 2214830107) (lf 2214830107)) (lf 35737953443865) (lf 16040714439) (lf 140754200363192)) (node (node (lf 93469629776035) (lf 139653412798566) (lf 93469629776035) (lf 93469629776035)) (lf 103916399665325) (lf 999920078253801626) (lf 3293453)) (node (lf 58827831861283) (lf 141300197744825) (lf 131407143297191) (lf 3522881))) (node (node (node (lf 30238247673875) (lf 102264782405656) (lf 30238247673875) (lf 30238247673875)) (lf 33538930286643) (lf 12175256455500821782594) (lf 132507192058031)) (node (node (lf 14832345237) (lf 139650460008506) (lf 14832345237) (lf 14832345237)) (lf 136902151184565) (lf 1745043) (lf 2089087)) (node (lf 98967590600869) (lf 9298010295745849426076) (lf 995415378645057692) (lf 3277083)) (node (lf 3288703013) (lf 6644392003) (lf 1117024664621465768) (lf 3342673)))) (node (node (node (node (lf 13423018121) (lf 3457383) (lf 13423018121) (lf 13423018121)) (lf 3154468903) (lf 116561655931074) (lf 7315742797)) (node (node (lf 2214797321) (lf 1376296) (lf 2214797321) (lf 2214797321)) (lf 11437260579666835947542) (lf 7315628109) (lf 1657386792661942320)) (node (node (lf 14966579355) (lf 139651399532616) (lf 14966579355) (lf 14966579355)) (lf 103916399583387) (lf 14967038151) (lf 141304224751857)) (node (lf 127005875364007) (lf 106115691372719) (lf 1144036915530088654) (lf 3522863))) (node (node (node (lf 1543675923) (lf 3473779) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 127008023060679) (lf 1135039063399416012)) (node (node (lf 10404224882845128286226) (lf 128654940913716) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953558569) (lf 7449731147) (lf 9445818464107209818288)) (node (node (lf 105563922071704) (lf 126458467762266) (lf 105563922071704) (lf 105563922071704)) (lf 35738221977645) (lf 52233044189259) (lf 3449251)) (node (lf 128105521160359) (lf 9371810785588483047582) (lf 195720318304292) (lf 3391803))) (node (node (node (lf 10182981046451145187346) (lf 3473789) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 864788446912544936) (lf 128106595147913) (lf 61030076833871)) (node (node (lf 6241394717) (lf 138550679928886) (lf 6241394717) (lf 6241394717)) (lf 106115288719541) (lf 62127843418185) (lf 208915598770236)) (node (node (lf 3557072931) (lf 139653681234026) (lf 3557072931) (lf 3557072931)) (lf 139100906021021) (lf 51133398294557) (lf 3244303)) (node (lf 129204227498147) (lf 141300197728433) (lf 1071984270166769830) (lf 3195205))) (node (node (node (lf 47832447049751) (lf 117657945423896) (lf 47832447049751) (lf 47832447049751)) (lf 11363464596172608782372) (lf 129206375243971) (lf 131407411994831)) (node (node (lf 2214846491) (lf 119859653066816) (lf 2214846491) (lf 2214846491)) (lf 106115288604825) (lf 1794243) (lf 1720444884026638398)) (node (lf 30239724216359) (lf 69823350956091) (lf 1826911) (lf 3178789)) (node (lf 7315365933) (lf 1614019) (lf 59930565173291) (lf 3359067))))) (node (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (lf 15906218155) (lf 4899512387) (lf 131407546245291)) (node (node (lf 100615985504407) (lf 136349643374616) (lf 100615985504407) (lf 100615985504407)) (lf 103916265447589) (lf 1053955576194228418) (lf 140203773452463)) (node (node (lf 6375596059) (lf 136352327729216) (lf 6375596059) (lf 6375596059)) (lf 9150449853405299277976) (lf 6241820693) (lf 140754603065566)) (node (lf 10846928735012546469922) (lf 69823350956063) (lf 69825364451359) (lf 3211559))) (node (node (node (lf 1417373) (lf 3457387) (lf 1417373) (lf 1417373)) (lf 7449600047) (lf 56630687899719) (lf 68727060930637)) (node (node (lf 88520954912905) (lf 138549740404776) (lf 88520954912905) (lf 88520954912905)) (lf 105015642742935) (lf 14027432133) (lf 132507192107185)) (node (node (lf 1318945) (lf 131955623329876) (lf 1318945) (lf 1318945)) (lf 103366643761306) (lf 5839167561) (lf 1157564759124345024)) (node (lf 1035927981531652258) (lf 105015911309487) (lf 843875) (lf 3391797))) (node (node (node (lf 10403094675) (lf 3424633) (lf 10403094675) (lf 10403094675)) (lf 35737416605737) (lf 1035945575865442498) (lf 1957999)) (node (node (lf 102815008776339) (lf 102266795671606) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136281) (lf 14027448519) (lf 2039929)) (node (node (lf 3422871587) (lf 2031736) (lf 3422871587) (lf 3422871587)) (lf 68723570810925) (lf 1558297154224209946) (lf 3211529)) (node (lf 6789194545579406164104) (lf 11806208975238779568160) (lf 61029808365607) (lf 3309885))) (node (node (node (lf 117108525703317) (lf 3441023) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 1044945627757707400) (lf 110620845065368920025317422)) (node (node (lf 10537361557) (lf 117660227125306) (lf 10537361557) (lf 10537361557)) (lf 106115288719513) (lf 132505178579145) (lf 141304224522429)) (node (node (lf 10773132750418941878306) (lf 139654620758136) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139101174472861) (lf 12839352759550854397980) (lf 3178773)) (node (lf 129205167022243) (lf 9445602264933595545760) (lf 136904835915977) (lf 3162443)))) (node (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (lf 12684992677) (lf 5704851525) (lf 129758144315562)) (node (node (lf 118209782210711) (lf 100066832859176) (lf 118209782210711) (lf 118209782210711)) (lf 103366442524820) (lf 6241755211) (lf 9372026984762365821102)) (node (node (lf 86441664369572614550798358) (lf 117661166649416) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11584834534455804051498) (lf 121510330671253) (lf 140203706269886)) (node (lf 127004935774371) (lf 69823216672815) (lf 122610245099727) (lf 3424553))) (node (node (node (lf 385055) (lf 3408241) (lf 385055) (lf 385055)) (lf 12819243183) (lf 12027736546106405347394) (lf 139104396091627)) (node (node (lf 828746454143238280) (lf 105565196386356) (lf 828746454143238280) (lf 828746454143238280)) (lf 855785096552431766) (lf 15906480325) (lf 132507057856721)) (node (node (lf 1297054836638056472) (lf 126458199326806) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 35738222026797) (lf 5839069209) (lf 3187075)) (node (lf 10920724715757726105608) (lf 140200551866527) (lf 7181492323) (lf 3522869))) (node (node (node (lf 1269907) (lf 3539321) (lf 1269907) (lf 1269907)) (lf 11216124826914795126824) (lf 5436416071) (lf 62129856929839)) (node (node (lf 981871590655615122) (lf 117659958689846) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339638497305) (lf 14966972619) (lf 140754200363192)) (node (node (lf 11208532131) (lf 131956831289446) (lf 11208532131) (lf 11208532131)) (lf 106115557187757) (lf 121510733373595) (lf 3195149)) (node (lf 8560118009301034123400) (lf 106115691421873) (lf 1612345298024710182) (lf 3408193))) (node (node (node (lf 954848893111279762) (lf 92369177608216) (lf 954848893111279762) (lf 954848893111279762)) (lf 3691405331) (lf 58829979623499) (lf 132507192090799)) (node (node (lf 12684894365) (lf 131953878499386) (lf 12684894365) (lf 12684894365)) (lf 136901614297241) (lf 1761493) (lf 140754468700348)) (node (lf 99517413531813) (lf 9298023808194401697964) (lf 139103053717709) (lf 3162395)) (node (lf 1417261) (lf 4765294659) (lf 136905372803241) (lf 3178833)))) (node (node (node (node (lf 145140366901257) (lf 3359079) (lf 145140366901257) (lf 145140366901257)) (lf 3288719399) (lf 117111478853827) (lf 68727060930667)) (node (node (lf 963870386419851410) (lf 116559507521576) (lf 963870386419851410) (lf 963870386419851410)) (lf 1499191) (lf 7315529805) (lf 1657386792662171696)) (node (node (lf 14966595743) (lf 131954818023496) (lf 14966595743) (lf 14966595743)) (lf 11584834533905444192282) (lf 6376054807) (lf 141304358969585)) (node (lf 100617059360931) (lf 106115691405487) (lf 140202699612319) (lf 3195179))) (node (node (node (lf 1695919) (lf 3359091) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 127007083520195) (lf 139104127639725)) (node (node (lf 50031738724379) (lf 119858847760436) (lf 50031738724379) (lf 50031738724379)) (lf 31339772813353) (lf 5436465223) (lf 9445818464107210014928)) (node (node (lf 88521290514584) (lf 138552827412566) (lf 88521290514584) (lf 88521290514584)) (lf 68723570860085) (lf 8120868889) (lf 3326211)) (node (lf 101716168335525) (lf 9371810785588751548590) (lf 7181459491) (lf 3473719))) (node (node (node (lf 29139004497941) (lf 3391869) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833321) (lf 128106595147973) (lf 69826572574799)) (node (node (lf 1946378261) (lf 128655075131446) (lf 1946378261) (lf 1946378261)) (lf 66524816023593) (lf 16040845519) (lf 140754200363192)) (node (node (lf 1351717) (lf 131957099724906) (lf 1351717) (lf 1351717)) (lf 103916399665309) (lf 1810525) (lf 3326221)) (node (lf 10994520702001000833058) (lf 141300197744801) (lf 130857454854342) (lf 3547567))) (node (node (node (lf 47830433718291) (lf 105563317338136) (lf 47830433718291) (lf 47830433718291)) (lf 31339638579237) (lf 12175328513094859710530) (lf 140203907735759)) (node (node (lf 14832607389) (lf 109964048269376) (lf 14832607389) (lf 14832607389)) (lf 101716973658265) (lf 1794263) (lf 210015244632158)) (node (lf 1368103) (lf 9298023808193998979228) (lf 1135028616763703452) (lf 3490079)) (node (lf 4094042157) (lf 11880144576919061954627) (lf 1080992019110232232) (lf 3424597)))) (node (node (node (node (lf 13423149193) (lf 3539303) (lf 13423149193) (lf 13423149193)) (lf 4228243499) (lf 116561924366530) (lf 7315742765)) (node (node (lf 88520954929301) (lf 126455112319016) (lf 88520954929301) (lf 88520954929301)) (lf 11437233557518980268054) (lf 14027432139) (lf 1657386792527724592)) (node (node (lf 12819095703) (lf 117661971955796) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 14967038103) (lf 141304224751809)) (node (lf 819750800968704162) (lf 106115691372703) (lf 1004422578034032798) (lf 3211569))) (node (node (node (lf 1812111379) (lf 3539315) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715651750) (lf 127008023044291) (lf 1135039063399415980)) (node (node (lf 10404368998033204142098) (lf 131953475846196) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953558553) (lf 6375989319) (lf 9445818464106941382832)) (node (node (lf 1335331) (lf 139652607492186) (lf 1335331) (lf 1335331)) (lf 35738221977629) (lf 52233044189211) (lf 3482023)) (node (lf 128104447402121) (lf 9371806279240076607646) (lf 195719646969892) (lf 3440955))) (node (node (node (lf 99516071190675) (lf 3539325) (lf 99516071190675) (lf 99516071190675)) (lf 1080961229026328744) (lf 128107132035269) (lf 69826438324303)) (node (node (lf 4093878293) (lf 139650191573046) (lf 4093878293) (lf 4093878293)) (lf 101717107974313) (lf 1513254010252525640) (lf 208915598639164)) (node (node (lf 29140078370853) (lf 136355548954736) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138605) (lf 68725718605901) (lf 3260687)) (node (lf 129205167038635) (lf 141300197728417) (lf 130857387475110) (lf 3342661))) (node (node (node (lf 10256777031044749778962) (lf 1245208) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11363464596172608782356) (lf 129207314784459) (lf 131407411994799)) (node (node (lf 4228128799) (lf 1572928) (lf 4228128799) (lf 4228128799)) (lf 136902151184553) (lf 1794195) (lf 1720444884026638398)) (node (lf 56628003282983) (lf 35738356211759) (lf 52232909938767) (lf 3195173)) (node (lf 90673421238059478307651620) (lf 13624729795) (lf 61030076801067) (lf 3391835))))) (node (node (node (node (node (lf 141841429446674) (lf 3342687) (lf 141841429446674) (lf 141841429446674)) (lf 11879686309) (lf 5167947843) (lf 130857723322570)) (node (node (lf 118208171548823) (lf 138548666662936) (lf 118208171548823) (lf 118208171548823)) (lf 103916265447573) (lf 1679437) (lf 9372026984762366017742)) (node (node (lf 4228112407) (lf 138551351017536) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 5704818709) (lf 140754603065534)) (node (lf 10847144912193109418018) (lf 69823216705591) (lf 69825364418639) (lf 3227943))) (node (node (node (lf 1679517) (lf 3285391) (lf 1679517) (lf 1679517)) (lf 91277957943850287122169894) (lf 56630687883331) (lf 68727060930605)) (node (node (lf 101715631349909) (lf 139649252048936) (lf 101715631349909) (lf 101715631349909)) (lf 104465954168998) (lf 14832771277) (lf 141303419363561)) (node (node (lf 35736342749213) (lf 138552693194836) (lf 35736342749213) (lf 35736342749213)) (lf 104466155389082) (lf 8120885333) (lf 1157564758855909568)) (node (lf 1384489) (lf 105015911309471) (lf 876643) (lf 3424565))) (node (node (node (lf 1220755) (lf 3449251) (lf 1220755) (lf 1220755)) (lf 62126769446957) (lf 1646665) (lf 62129856929895)) (node (node (lf 120409073901723) (lf 105565330604086) (lf 120409073901723) (lf 120409073901723)) (lf 35737953542185) (lf 14966989007) (lf 25233924152)) (node (node (lf 6644097059) (lf 2064508) (lf 6644097059) (lf 6644097059)) (lf 68723570810909) (lf 122610379350171) (lf 3227913)) (node (lf 8560118009301034123428) (lf 11806208975238779502624) (lf 61029808136231) (lf 3277119))) (node (node (node (lf 117110136316053) (lf 3473791) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 1044949476249747592) (lf 132507192090855)) (node (node (lf 12684861595) (lf 1523770) (lf 12684861595) (lf 12684861595)) (lf 136902151184567) (lf 114912791199944) (lf 139104127525053)) (node (node (lf 95119098552483) (lf 139654889193596) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971885) (lf 139103053766869) (lf 3195157)) (node (lf 837765199746654370) (lf 9445602264933595480224) (lf 136904835915945) (lf 3195211)))) (node (node (node (node (lf 13020446866) (lf 3424613) (lf 13020446866) (lf 13020446866)) (lf 15906218149) (lf 5704884293) (lf 130857655943338)) (node (node (lf 819742003801809042) (lf 102265856147496) (lf 819742003801809042) (lf 819742003801809042)) (lf 101167217803412) (lf 7315497035) (lf 9372026984762097385646)) (node (node (lf 10805829787) (lf 1638472) (lf 10805829787) (lf 10805829787)) (lf 11584834534455804051482) (lf 120960574849172) (lf 141304359002361)) (node (lf 100617059377319) (lf 69823216672799) (lf 140202699612375) (lf 3457321))) (node (node (node (lf 148439304618014) (lf 3441009) (lf 148439304618014) (lf 148439304618014)) (lf 16040468655) (lf 12027736550504854519879) (lf 132507057873101)) (node (node (lf 828750302635278472) (lf 109963242962996) (lf 828750302635278472) (lf 828750302635278472)) (lf 104465886920854) (lf 15906611405) (lf 141303419347153)) (node (node (lf 88521357631641) (lf 128657222615126) (lf 88521357631641) (lf 88521357631641)) (lf 68723839311931) (lf 8120885273) (lf 3195139)) (node (lf 10920724719606218145800) (lf 140200551833775) (lf 6913024067) (lf 3359031))) (node (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (lf 11216124835161333678124) (lf 5436416069) (lf 69826572574823)) (node (node (lf 981886983818403986) (lf 119858981978166) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279119913) (lf 16040714443) (lf 17181909176)) (node (node (lf 11476967587) (lf 136354877866086) (lf 11476967587) (lf 11476967587)) (lf 106115557187741) (lf 14967070875) (lf 3244301)) (node (lf 8560118009301034107016) (lf 141300197744829) (lf 131407277777095) (lf 3440961))) (node (node (node (lf 954862087519248530) (lf 98966247473176) (lf 954862087519248530) (lf 954862087519248530)) (lf 3959840787) (lf 58829979639883) (lf 140203907735783)) (node (node (lf 14832378013) (lf 136351925076026) (lf 14832378013) (lf 14832378013)) (lf 106115288703145) (lf 1794261) (lf 1153060608667254972)) (node (lf 94569275629730) (lf 9298023808194401697948) (lf 139103053717661) (lf 3195163)) (node (lf 4094009387) (lf 5033730115) (lf 132506789159081) (lf 3211601)))) (node (node (node (node (lf 110512261243017) (lf 3408231) (lf 110512261243017) (lf 110512261243017)) (lf 4228259887) (lf 117111747322053) (lf 62129722712109)) (node (node (lf 1253401) (lf 117659019165736) (lf 1253401) (lf 1253401)) (lf 30239992635415) (lf 6241755205) (lf 13577312605488510795824)) (node (node (lf 10671579287) (lf 136352864600136) (lf 10671579287) (lf 10671579287)) (lf 105016045559979) (lf 5839052823) (lf 141304358969537)) (node (lf 127005338427555) (lf 106115691405471) (lf 140202699579599) (lf 3309867))) (node (node (node (lf 13825851550) (lf 3391859) (lf 13825851550) (lf 13825851550)) (lf 12819226791) (lf 118211393167559) (lf 139104396091597)) (node (node (lf 50029859659795) (lf 1474612) (lf 50029859659795) (lf 50029859659795)) (lf 31339772813337) (lf 6376005711) (lf 9445818464107210014896)) (node (node (lf 105563922088092) (lf 139652339056726) (lf 105563922088092) (lf 105563922088092)) (lf 68723570860077) (lf 8120770585) (lf 3350935)) (node (lf 101716705222823) (lf 9371810785588751548574) (lf 7315677221) (lf 3522871))) (node (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607917) (lf 110514274869385) (lf 69826572574767)) (node (node (lf 6241361947) (lf 131953610063926) (lf 6241361947) (lf 6241361947)) (lf 66524816023577) (lf 8781650092566125297862) (lf 2072701)) (node (node (lf 29139809902627) (lf 136355146301546) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021045) (lf 51133398294605) (lf 3162383)) (node (lf 10994736874783114616866) (lf 106115557171361) (lf 130857454854310) (lf 3490115))) (node (node (node (lf 30238650343447) (lf 109961363914776) (lf 30238650343447) (lf 30238650343447)) (lf 33538661834789) (lf 120410416455883) (lf 140203907735727)) (node (node (lf 8117414157133615939732) (lf 116561118134336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280873) (lf 1761475) (lf 210015244632126)) (node (lf 30239321546787) (lf 1564735) (lf 1135028616763637916) (lf 3178785)) (node (lf 7315267629) (lf 13356277955) (lf 1117020816129196200) (lf 3359063)))) (node (node (node (node (lf 368669) (lf 3359083) (lf 368669) (lf 368669)) (lf 7449468971) (lf 116561924391109) (lf 8389533805)) (node (node (lf 84122774184073) (lf 128654135607336) (lf 84122774184073) (lf 84122774184073)) (lf 11437260579666835849238) (lf 13758980293) (lf 132507192107241)) (node (node (lf 14966579351) (lf 1736788) (lf 14966579351) (lf 14966579351)) (lf 104466222637226) (lf 14430036119) (lf 141304224686273)) (node (lf 1035923583082487970) (lf 140200686117047) (lf 1144036915530088606) (lf 3260721))) (node (node (node (lf 1812127763) (lf 3252619) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 127008023109831) (lf 1080994218401956012)) (node (node (lf 102815008792731) (lf 136351522422836) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023607) (lf 7449731143) (lf 9445818463007429755056)) (node (node (lf 2617548835) (lf 1884262) (lf 2617548835) (lf 2617548835)) (lf 68723839311925) (lf 1558297154291458122) (lf 3547567)) (node (lf 128104984289445) (lf 1581121) (lf 1603340847549022244) (lf 3522875))) (node (node (node (lf 117108257235091) (lf 3359103) (lf 117108257235091) (lf 117108257235091)) (lf 1080969475564880044) (lf 128106595131529) (lf 69826438324271)) (node (node (lf 6241361941) (lf 105565599039546) (lf 6241361941) (lf 6241361941)) (lf 101717107974297) (lf 114912858317001) (lf 1711436585126035516)) (node (node (lf 3020234789) (lf 138554572243056) (lf 3020234789) (lf 3020234789)) (lf 106115557138589) (lf 68725718605853) (lf 3293455)) (node (lf 102816082649251) (lf 141300197630113) (lf 136905372803303) (lf 3211591))) (node (node (node (lf 87421443301523) (lf 126454038577176) (lf 87421443301523) (lf 87421443301523)) (lf 11363446580124630417428) (lf 129207314800843) (lf 140203773485263)) (node (node (lf 6375612447) (lf 126456722931776) (lf 6375612447) (lf 6375612447)) (lf 136902151184537) (lf 981902380739608722) (lf 141304358887647)) (node (lf 56628540153895) (lf 35738356211743) (lf 69825364451415) (lf 3227941)) (node (lf 11879686315) (lf 1630403) (lf 13355938164705535475786) (lf 3440987))))) (node (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 5704818755) (lf 130857723322538)) (node (node (lf 118209782161559) (lf 139648178307096) (lf 118209782161559) (lf 118209782161559)) (lf 103915996881045) (lf 5436448843) (lf 9372026984762366017710)) (node (node (lf 6375596055) (lf 139650862661696) (lf 6375596055) (lf 6375596055)) (lf 34638710399019) (lf 1531274456545656852) (lf 140754602934462)) (node (lf 96218610196643) (lf 69823216705583) (lf 69825364418591) (lf 3375401))) (node (node (node (lf 1679533) (lf 3309935) (lf 1679533) (lf 1679533)) (lf 11879702699) (lf 56630687948871) (lf 8389501005)) (node (node (lf 101715094446217) (lf 100067638165556) (lf 101715094446217) (lf 101715094446217)) (lf 104465954168982) (lf 15906513101) (lf 141303419363505)) (node (node (lf 35736342749209) (lf 139652204838996) (lf 35736342749209) (lf 35736342749209)) (lf 1548349) (lf 5839167513) (lf 1157563659344281792)) (node (lf 26940786663461) (lf 140200551866551) (lf 811075) (lf 3473717))) (node (node (node (lf 10403111059) (lf 3473785) (lf 10403111059) (lf 10403111059)) (lf 62126769446953) (lf 44535120453701) (lf 69826572574827)) (node (node (lf 120409073868947) (lf 109963377180726) (lf 120409073868947) (lf 120409073868947)) (lf 35737953542169) (lf 16040730831) (lf 141303956185273)) (node (node (lf 3422904355) (lf 2080894) (lf 3422904355) (lf 3422904355)) (lf 95509714830349899919622172) (lf 14832853195) (lf 3260681)) (node (lf 8560081976655523119240) (lf 11806208975238511067168) (lf 1612349146651181126) (lf 3350935))) (node (node (node (lf 117110136348821) (lf 3506559) (lf 117110136348821) (lf 117110136348821)) (lf 3959873587) (lf 1044949476249731208) (lf 140203907735787)) (node (node (lf 14832345243) (lf 126456320278586) (lf 14832345243) (lf 14832345243)) (lf 101717107875993) (lf 131955422773452) (lf 140754468831452)) (node (lf 99517145063587) (lf 139100905971869) (lf 139103053766861) (lf 3277077)) (node (lf 1053937981860438178) (lf 9445602263833815416992) (lf 128108608430249) (lf 3244363)))) (node (node (node (node (lf 1122313) (lf 3457381) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 11953868503918762827842) (lf 1941613)) (node (node (lf 963857191877664914) (lf 105564391079976) (lf 963857191877664914) (lf 963857191877664914)) (lf 103366241058964) (lf 5436448837) (lf 1974385)) (node (node (lf 10805829783) (lf 126457259802696) (lf 10805829783) (lf 10805829783)) (lf 11584834534455803985946) (lf 1761367) (lf 141304359002353)) (node (lf 127005338443943) (lf 96114251527134608856825886) (lf 122610245099679) (lf 3522857))) (node (node (node (lf 1433759) (lf 3457393) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 113812943986883) (lf 132507057873069)) (node (node (lf 828750302635262088) (lf 116560312827956) (lf 828750302635262088) (lf 828750302635262088)) (lf 1515577) (lf 8707854109071898132676) (lf 141303419347121)) (node (node (lf 106113677910169) (lf 131955757547606) (lf 106113677910169) (lf 106113677910169)) (lf 33539064504365) (lf 8120868937) (lf 3219847)) (node (lf 10920724719606218129416) (lf 140200551833759) (lf 6913024035) (lf 3408183))) (node (node (node (lf 29138736029715) (lf 3219847) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783081) (lf 44535120437257) (lf 62129856897103)) (node (node (lf 1286173) (lf 1490998) (lf 1286173) (lf 1286173)) (lf 66524279119897) (lf 14966972615) (lf 16712007864)) (node (node (lf 11476983971) (lf 138553901154406) (lf 11476983971) (lf 11476983971)) (lf 139101174472891) (lf 14698504347) (lf 3260685)) (node (lf 1400875) (lf 106115691389105) (lf 131407277777063) (lf 3473729))) (node (node (node (lf 1237015) (lf 100065759117336) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 58829979607107) (lf 132507192058063)) (node (node (lf 12684861589) (lf 138550948364346) (lf 12684861589) (lf 12684861589)) (lf 106115288703129) (lf 1745091) (lf 139104060407996)) (node (lf 98967590576290) (lf 9298023808194401632412) (lf 1135028616763703500) (lf 3244315)) (node (lf 7315234859) (lf 6644342851) (lf 136904835670185) (lf 3244369)))) (node (node (node (node (lf 11275534473) (lf 3424615) (lf 11275534473) (lf 11275534473)) (lf 7449485359) (lf 112163609419970) (lf 8389501035)) (node (node (lf 13745439023113) (lf 119858042454056) (lf 13745439023113) (lf 13745439023113)) (lf 11437260579666835947558) (lf 7315497029) (lf 13577312605488510795824)) (node (node (lf 12819095707) (lf 138551887888456) (lf 12819095707) (lf 12819095707)) (lf 105016045559963) (lf 1540282755446259734) (lf 141304358904001)) (node (lf 127005875298467) (lf 140200686117051) (lf 140202699579551) (lf 3457325))) (node (node (node (lf 1204243) (lf 3424627) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 127007486189767) (lf 139104396091565)) (node (node (lf 50031738707987) (lf 126455917625396) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136309) (lf 7449747535) (lf 8892402629997261095088)) (node (node (lf 105563922088088) (lf 1785946) (lf 105563922088088) (lf 105563922088088)) (lf 68723570860061) (lf 1794139) (lf 3416479)) (node (lf 128104984289447) (lf 9371810785588751483038) (lf 195720318304324) (lf 3359035))) (node (node (node (lf 46732801187861) (lf 3441021) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607913) (lf 114912455614601) (lf 69826438324327)) (node (node (lf 4093911069) (lf 136351656640566) (lf 4093911069) (lf 4093911069)) (lf 66524279021593) (lf 1712209) (lf 208915598770268)) (node (node (lf 2751766563) (lf 138554169589866) (lf 2751766563) (lf 2751766563)) (lf 139100906021037) (lf 68725718605909) (lf 3211535)) (node (lf 102815948431523) (lf 141300197728441) (lf 127558852591782) (lf 3178821))) (node (node (node (lf 47832447000599) (lf 116558433779736) (lf 47832447000599) (lf 47832447000599)) (lf 29140480991253) (lf 129206509478091) (lf 140203773485287)) (node (node (lf 1302559) (lf 117660629778496) (lf 1302559) (lf 1302559)) (lf 136901614280857) (lf 1761427) (lf 210015244501054)) (node (lf 56627600613411) (lf 35738356244535) (lf 1135028616360984732) (lf 3277089)) (node (lf 4094009381) (lf 13624713411) (lf 1925227) (lf 3424599)))) (node (node (node (node (lf 630829) (lf 3391851) (lf 630829) (lf 630829)) (lf 4228243495) (lf 1630279) (lf 7584194637)) (node (node (lf 101715094462613) (lf 131952670539816) (lf 101715094462613) (lf 101715094462613)) (lf 105015777091751) (lf 14832738507) (lf 141303419363565)) (node (node (lf 14966841503) (lf 126458065109076) (lf 14966841503) (lf 14966841503)) (lf 104466222637210) (lf 122609976533143) (lf 141303956250817)) (node (lf 1035927981128999074) (lf 140200686117039) (lf 1144036915530023070) (lf 3309873))) (node (node (node (lf 10109040946669330530323) (lf 3375481) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 35737416622121) (lf 963883583378350274) (lf 1135037413930401964)) (node (node (lf 102814874558611) (lf 138550545711156) (lf 102814874558611) (lf 102814874558611)) (lf 31339772715033) (lf 7449862223) (lf 811059)) (node (node (lf 2885984291) (lf 1917034) (lf 2885984291) (lf 2885984291)) (lf 68723839311917) (lf 1558297154291458074) (lf 3383707)) (node (lf 101716168319113) (lf 35738356260913) (lf 195720318058532) (lf 3178813))) (node (node (node (lf 117110136283283) (lf 3383707) (lf 117110136283283) (lf 117110136283283)) (lf 3691421747) (lf 1044949476249747652) (lf 69826438291535)) (node (node (lf 6241624093) (lf 109963645616186) (lf 6241624093) (lf 6241624093)) (lf 136901614297269) (lf 132505178595533) (lf 141304224653533)) (node (node (lf 3557105701) (lf 139654083887216) (lf 3557105701) (lf 3557105701)) (lf 139101174472885) (lf 68725718556749) (lf 3326223)) (node (lf 129204361715875) (lf 7121298999747529801888) (lf 132506789404873) (lf 3227975))) (node (node (node (lf 100615582834835) (lf 128653061865496) (lf 100615582834835) (lf 100615582834835)) (lf 11363464594523139899412) (lf 129207314768067) (lf 140203773485231)) (node (node (lf 2080595991) (lf 128655746220096) (lf 2080595991) (lf 2080595991)) (lf 136901614182553) (lf 1744981) (lf 141304358887615)) (node (lf 56628540137507) (lf 69823350956087) (lf 52232909938719) (lf 3309861)) (node (lf 11611234469) (lf 1663171) (lf 13355938164705535475754) (lf 3490139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24744b3c5251251 0x24324b5c94312d3 0x222a4b6c9290a52 0x25c6462896f85a6) (w 0x324b9c18b0bad 0x20fa4bac4f509ee 0x1b04362883310be 0x215a4bcc2bd12ef)) (q (w 0x25f636b897b8e72 0x1d5a4bfc7570059 0x14016872d109e 0x260e205890c9303) (w 0x18744c2c33d0db1 0x26261c286f4930f 0xa24c5c349063d 0x1faa4c6c6330c62))) (q (q (w 0x1eb24c7c755109a 0x264e41f899190be 0x84394884d0e91 0x15c4cbc005132b) (w 0x266e23f860a9333 0x144394c7290009 0x19142e4499d8e56 0x1d2e397874a933f)) (q (w 0x268e3ab89a18042 0x183410784a10051 0xd644c649a58c0e 0x26a62b38028934f) (w 0x265600281611329 0x26ae39b87a304f5 0xa5a4c1c9831239 0x1dc14c49ad82fa)))) (q (q (q (w 0x26c639d880e935f 0x165c38549b38b6e 0x20c440c49b58756 0x22d24dbc7b31033) (w 0x21024dcc87b00aa 0x26f640589bb90aa 0x26fe339870f0e05 0x27061d583a90069)) (q (w 0x1e1a4e1c4a10dcd 0x271e40989c590be 0x1c0a4e4c6451279 0x8e401a49cb8e26) (w 0x207642f881c939b 0x185c2fe49cf90a2 0x19bc01a49d18b4a 0x62c2f285d693a7))) (q (q (w 0x169430885fe93ab 0x27660f1860c93af 0x124edc4d11399 0x1cbe397872d0b4e) (w 0xa24e1c49f1385 0x12b430549dd86b6 0x277e0798575093e 0x16ea4f0c5a30b71)) (q (w 0x217c40949e38816 0x984199827893cb 0x10e42f185d693cf 0x27ae1af86e893d3) (w 0xb7c15449ed8e22 0x26ee4dd87a293df 0x1f7a4f8c5530a79 0x10e42eb47df907a))))) (q (q (q (q (w 0xbc438f86ca93e7 0x27de422886293eb 0x1b324fcc80b0b75 0x1c4437349fb85ca) (w 0x1ede39f87b693fb 0xb9436549ff8616 0x1e12501c71b1403 0x168c2dd4785907a)) (q (w 0x210c422882c940b 0x28264f2883e940f 0x20fc505c85f10b9 0x26c43d34a0d8dea) (w 0x284617a86ce941f 0x27e2509c71b0d99 0x1e8c13e49f98e6e 0xa250ac84110aa))) (q (q (w 0x19d401a4a1786c2 0x1cf43d54a198b2e 0x1cfc42e86f48f57 0x287612b83e69437) (w 0x205250fc2d9054d 0xe5c4c54a218e6e 0x28964c887a09447 0x1b9a513c85510a5)) (q (w 0x19b43824a298ad6 0x179417d86ca9457 0x1e8442f8832945b 0x1cec3c64a2f8d82) (w 0x28c619686da8f1b 0x1722519c2df054d 0xc7a51ac8471032 0x217437b4a3786aa)))) (q (q (q (w 0x278251cc7a10e7e 0xd3c18f4a3b8c3a 0x1db6427876c947b 0x1d5e01680bb0eae) (w 0x28fe37b84bf0de9 0x1b12520c5ef1421 0x1b12521c7391086 0x217439f8a45907e)) (q (w 0x1daa524c6f5148f 0x1ce4421476b909a 0x1eb442f87c89497 0x293e2f486c8949b) (w 0x28324fbc9f70de9 0x1e1a506c6c50c9a 0x18dc01447879322 0x294e42a880a94a3))) (q (q (w 0x1e8a523ca470de5 0x28543624a5590aa 0x295e17886cc942b 0x1bca52cc7bf068d) (w 0x29543e544b7896e 0x297616f86cc94b7 0xd252fc5dd0d91 0x28643834a61846a)) (q (w 0x10e42e94a198e0a 0x2996340870294c7 0x294c3c44a678b2a 0x29a63e583c88f13) (w 0x1752535c3a7063d 0xe441534a6d8322 0x168c32685c894df 0x29ce2d185ca94e3)))))) (q (q (q (q (q (w 0x193453ac5a30b8d 0x29e64bd87a494ef 0x294250fc39d143d 0x29e436d4a518c6a) (w 0xeda53dc33d0502 0x202253ec11f046a 0x21143c54a7f9416 0x2a0632f86f28f17)) (q (w 0x1baa3c7c73d0f1d 0x204c5394a8386be 0x1b5a522ca450e7e 0xccc1864a858c3a) (w 0xb439a875e950f 0xa223afc8050e6b 0x18d40144a898692 0x28761768a1c9517))) (q (q (w 0x1b6225bc4b5096d 0x2a3e1968a8d8c3a 0x16ac548c4230b8d 0xd9c1b28a8a9527) (w 0x1d6c41287c49517 0x2a562f587228f8b 0x203c37a873b10c9 0x203e4f288088e77)) (q (w 0x1b3254bc2f70d9d 0x217c3fa4a9985ee 0x1fde42287f68feb 0x202254dc37f0ded) (w 0x199c4e54a9d90be 0x2a865058850953f 0xabc3664aa38dae 0x1cdc42086c4954b)))) (q (q (q (w 0x2aa61bf86f4954f 0x176a555c1970551 0x2a9c3d14aad82e6 0x2a9e33785d28f47) (w 0xaa2557c4350a41 0x61c0e44ab18312 0x2ad642386c49567 0x274a55bc5df0ba9)) (q (w 0x10dc2e949d38ce2 0x2aee1af828a9573 0x1b0255ec39d0e0d 0x214455fc73f1066) (w 0x26a2561c6dd1583 0x1ba41b089a98ad2 0xd8c3754ac58dce 0x18d44d48029158f))) (q (q (w 0x106a564cac50c6e 0x22c01a4acb8952 0x2a9e21e8aa6959b 0x1c0c38383a113b5) (w 0x2b4617082a4959f 0x19c633881950ba9 0x72a50bc363142d 0x15b45284ad38322)) (q (w 0x2b5e37586e915ab 0x2b5c50b86351451 0xa841464a298e3a 0x8c1b542a18296) (w 0x127420d436b86da 0x21343f1436d87ee 0x11bc23589968fc7 0x1d74401882695b3))))) (q (q (q (q (w 0x2032331c02d0cc6 0x9ea413c5b712fa 0xcf436d4adb80aa 0x2b7e30b86d695bb) (w 0x16da394c72b0e51 0x25f4421472b8816 0x1d263a480209087 0xb24130832904f1)) (q (w 0x2b860b985c892fb 0x9ea571c3290785 0x195c5544ae580a6 0x2b9e12f82989553) (w 0x1cb24d1c9a30059 0x18442db472d909e 0x1bd2575c5a515d3 0x27dc3d84aed90c6))) (q (q (w 0x2bc61bf8aef852e 0x16da579c6170db1 0x18662d28619081a 0x1bba57ac17d0b95) (w 0xddc14c4af78c1e 0x10242db4af980ee 0x2bf632b85c895f7 0x203257fc2df0511)) (q (w 0x2c0636e897b92f6 0xa62581c1a70d25 0x25ec5794b0584ce 0x2c2632b85c6960f) (w 0x1f42585c8090b71 0x1c3c373473d8e7a 0x2c3638786e88fa3 0x16e2587c5a50b71)))) (q (q (q (w 0x202e42087371016 0x176a588c1970bad 0xbd43654b13832e 0x2c5e3218702962b) (w 0x1bca58cc4fb0191 0xc9c13c4b1b8c8e 0x2c7e1238692963b 0x9f2590c04b0195)) (q (w 0x91c0d64b2382be 0x2c9e0af8280964b 0x2ca62d1817f0b91 0x2cae13e85050b75) (w 0x57c13c8a0f13c5 0x2cbe4228816965b 0x21143d84b3190c6 0x2a6c14b88630f63))) (q (q (w 0x288441a4b3386fe 0x5f436085c91443 0x2cde0be85c8966b 0x205c39c88630de5) (w 0x2ce632686f28e73 0x27823d6ca9d0f59 0x17c1474a9d82be 0xc9c30786e89677)) (q (w 0x2cfe058853e967b 0x171a5a0c25f04f1 0x9e25a1c6450b56 0xbac0564b4582be) (w 0xb943914b47810e 0x290c42b4b498d9e 0x1b125a5c6db1487 0x2a843794b4d9086))))))) (q (q (q (q (q (q (w 0x2d4655086da969f 0x20a25a9c065015d 0x217642e8b5590be 0x2d5e42d87ab04f1) (w 0x2bd25acc9e510a1 0x18744214b5b8b46 0x271441948438d8a 0x1b5a419c6c10356)) (q (w 0x1b5a39bc73710a6 0x1cfe409873f10a2 0x1b124e2c5eb0d91 0xccc36d4b5d8592) (w 0x2d865218adc96bf 0x1b5a5b1c9cf0bfd 0x1c4455e4b658c26 0x1d663ac802c96cf))) (q (q (w 0x13f6003800b09f9 0x29d25b4c611161d 0xde437a4b6b8846 0x20be418882e96db) (w 0x17525b7c3cd0511 0x2cc437b4b718316 0xd541d84b7394ee 0x1c3c336870296eb)) (q (w 0x168c30e872a96ef 0x2de630e86908e57 0xa623dac7d30f69 0x29da5bdc8570f62) (w 0x2dea39fc61d0e7e 0x2dee12f8add0562 0x297a5bec71f14ad 0xdfc5bd4b7f8e3e)))) (q (q (q (w 0x2e0638a86cc96f7 0x20aa406c8451019 0x1c0a39bc6910e6e 0x21143f94b838cee) (w 0x2e16123869a8fe7 0x9e25c3c70d0e05 0x203c2db4b8984c2 0xfdc241480f8b8e)) (q (w 0x2e3650782789717 0x1d524d9c9b31071 0x28842e34755909a 0x2522510c4230d82) (w 0x120a5c7c5a30b4a 0x2a72241c55107fe 0x1c1a5c6c15f171a 0xd41d78b918b2e))) (q (q (w 0xd44e08b909727 0x139425286e6972b 0x26cc36046ab8d56 0x224c5cbc40b1367) (w 0x230a5cccb8f1122 0xd25cdc26104be 0x18d42724b9d875a 0x2712272c6b50d76)) (q (w 0x165c01a46358e26 0x2e7e2ca89be938b 0x2e8633a83a90e09 0x1c4c52f4b95972a) (w 0x13d422085209747 0x165c3898a4f1746 0x11065cf80350236 0x20d642a88350d81))))) (q (q (q (q (w 0xdd414b8ba58f5e 0x1aac35c862b171e 0x1c4c5cf8a4f09ca 0x2e8c220822b0cea) (w 0x2e9e3898aa502fa 0x18ac30784eb1731 0x1aac35c8267174e 0x110433a822b09ca)) (q (w 0x1c4c5278b9f1746 0x233c5cf89c111ca 0x2e8c49e8441075a 0x19d411584e50bd6) (w 0x2e7c3898a4f0882 0x11065cf87131432 0x1b22272c5eb1629 0xddc14b46ab8e26))) (q (q (w 0xae458ac2671433 0x2dd61af8b749733 0x2e7e474832d11fd 0x2e9e1cd8083054d) (w 0xa3414480ef00d5 0x2eae08f83b69753 0x2eb6012802706d1 0x6fe0e081bf08cd)) (q (w 0x2ebe2b6856b0051 0x2c825d8c9bb04f1 0x2c8618e8323074a 0x239412383790781) (w 0x2ece44c8941128e 0x1bda4fbc9f7102d 0x2ede1c68bb58b0e 0xece1da802f0765)))) (q (q (q (w 0xed601280230c79 0x23125dcc1970559 0x262437a8bbb86f2 0x99c1c2830c977b) (w 0x211440b85c8977f 0x2f060c882a4902f 0x16e42df85a7081d 0x18e4013863a9787)) (q (w 0xc7407289a48c73 0x289c415463b864a 0x17225e2c6930db2 0x17bc3684bc78b46) (w 0x204e5aa88129793 0x11825aac61d1789 0x4ca5e5c40109ae 0x1b3a5e6c10d01c2))) (q (q (w 0x78c18e4bcf8bde 0x263e4c7802c97a3 0xe3a5e9c6570de5 0x193c328802d0f8a) (w 0x1f164b98974871f 0x1b624b9c1ff0639 0x1b625eac85510a6 0x540564bd79542)) (q (w 0x2f6e0a7831c97b3 0x24825eec5ef12d5 0xd3c3744bdf8c22 0x1f6642787d897c3) (w 0x1e6a5f1c1e10639 0x123a5c0210e96 0x1794368472d8e5a 0x2f9e2f586d097cb)))))) (q (q (q (q (q (w 0x2a325f4c6130db1 0x1d42429c85510a6 0x9ea3a8c0211006 0x88414b4beb81ba) (w 0x80c0f34bed8446 0x1d563aa802c97df 0xa25f8c1db0639 0xc7a5f9c62d0c5e)) (q (w 0x39c18f4bf58232 0x2fe607083e297ef 0x210440fc855103d 0x1e9642287a497f7) (w 0x540574bfd84f2 0x208e418882297ff 0x1b3a600c2b5135d 0x19e43024c038bca))) (q (q (w 0x111c3484c0588fa 0x1ad426386bc888f 0x301e09883e68d7b 0x176a604c85d0de9) (w 0x9c1b94c0b887a 0x303e0798577181b 0x16e2608c1fd04b9 0x304e35f826902c6)) (q (w 0x2a225c5c49d1715 0x1c6c5f04c1585e2 0x2e9e1718ba6982f 0x2f2260cc2ff17b1) (w 0x19145494c1b85fe 0x2b2638e8ac89527 0xe3a407c5a3101d 0x16945cb438f8c9a)))) (q (q (q (w 0x1cc63988004972f 0x82002c7330009 0x1d3401047338e9e 0x863a980208e9b) (w 0xb23a7c75b0059 0x1d8401f402d8eba 0x42e3b9810a807f 0x8920fdc79703f5)) (q (w 0x1f541f942258f32 0x1d4e41c86c087e7 0x1b023adc8370d81 0x20c40fd46c19076) (w 0x1d7640387fe83f7 0x42a01fc807007d 0x201c1f9410b900e 0x1d863e987bc87e7))) (q (q (w 0x1fe2112c7d30449 0x21543dc477390be 0x1e6642a87fa8f2f 0x1e423adc8450eb5) (w 0x213c3b24791909a 0x1dee427877a8ecb 0x1f923c9c84f0f25 0x20f43a247b9909e)) (q (w 0x1da641e87688e8b 0x1cc23bec83d0ef9 0x20943a34731907a 0x1e76412879c8e8f) (w 0x1d3a399c8250e65 0x200c016474f904a 0x1e063e38780805b 0x82002c7c70009))))) (q (q (q (q (w 0x89c60840218f8e 0x1f1e1c88a3c8f7b 0x27823e9c25f1825 0x29341e047d582ba) (w 0xae40be82970fcb 0x18323fcc26706ee 0xf023fdc6050406 0x2d123ffc3770572)) (q (w 0x1b3a401c261058a 0x82c0b648078bc6 0x17c412c28d0516 0x20de0af89e69063) (w 0x20e643682eb114d 0x20ee30287fb0c81 0x1b6241ec5a31069 0xccc30e883714f2))) (q (q (w 0x20c60038830908b 0x21ea426c089054d 0x229a427c9290a5a 0xae44374855906e) (w 0xaec435485f85a2 0x24fa42fc85f1116 0x213c4a149c99392 0x293620a8460947b)) (q (w 0x250c486853510f5 0x304e08e808e9823 0x16662ce80310b31 0x1a342cec02f0b41) (w 0x2d6c46d4c1d89a6 0x1bda5adc8a512a2 0x185c4a94c1f870a 0x16942db4c218c3a)))) (q (q (q (w 0x237454d88c29847 0x2e3c30b85b6984b 0x30a66118958984f 0x2562615c6450bf9) (w 0x30a66148c2d8c2e 0x2eee37b8c1f1775 0x30be1bc83851189 0x2bf2612cbbb1849)) (q (w 0x177c2e94afd8b56 0x18343fd81e49863 0x1812619c0330996 0x2fcc3034c3597e6) (w 0x6542ed4c3783c6 0x8cc11b81509873 0x30f608981329877 0xa2a61fc61711a5))) (q (q (w 0x17fa620c06706ba 0x78c31d4c438c8a 0xddc19683c08c77 0x13142678464988b) (w 0x31262ca89c4988f 0x24a2625c267052d 0x31364a389370afa 0x22aa401c3291005)) (q (w 0x2222627c88f059a 0x313e62782d30592 0x200a628c76d12fd 0x2c8a51cc3791472) (w 0x19dc49f4b2380aa 0x1cc43f34c53927a 0x31562d1891e8fcf 0x218262bc5a31669)))))))) (q (q (q (q (q (q (q (w 0x316e60f8c59906a 0x23ec62ec2fd0d99 0x149c43d89471472 0x317e44c8c4d1252) (w 0x2632630c7690eb1 0x318e37386eb06c6 0x317e45a8c5f1239 0x2392628cc510171)) (q (w 0x31964b5870718be 0x25aa633c2611069 0x314a62fc8e518be 0x26b2629c5a30b4a) (w 0x20d4467893d0f5e 0x314c15782eb0bc6 0x2e1c13086cd0d92 0x251444c88b510f6))) (q (q (w 0x314e2918527121a 0x24a23fcc2470ff1 0x25ac1ba891d18a6 0x314e6328c5f11ca) (w 0x317e4c68a170dd1 0x3196631856d0ad6 0x1b22634c5dd1279 0x2dc4cb4c6b8bc6)) (q (w 0x31be17586cc98db 0x195c4a08a5f1279 0x20d443086f31636 0x23ec632893f0b4a) (w 0x9844a388991472 0xb94175887298e3 0x31c445a4c738d9a 0x17743654c71928a)))) (q (q (q (w 0x31c66268c7098eb 0x210449f85a51069 0xb3447d86c518ca 0x251c44c89431472) (w 0x1b1263bc261189a 0xe1c4d14c79859a 0x31dc45a4c7b8712 0xc146298c71128a)) (q (w 0x134421f4c538b32 0x31de43086f298e3 0x1b4a63ec3850531 0xb141e046d385fa) (w 0x1cf44344c7f848e 0x2474291890c9903 0x321607985709907 0x2eca643c7e30e91))) (q (q (w 0x2bf2644c8fb0652 0x56c13c4c8b82fa 0xa9a647c32f191b 0x91c1e04c91810e) (w 0x32562f4895e9927 0x314a64bcc4f0d89 0x283c13e4c9989d6 0x327651288029937)) (q (w 0xb34647c261191d 0x24f43268940993f 0x328e62e887a9943 0x200c02a8ca591f6) (w 0x57c552826104fa 0x14c4635890c994f 0x297c17e8c889953 0x24f4654887b0d9a))))) (q (q (q (q (w 0x295455f87cb0b46 0x9841828ca70f42 0x326448e8899154a 0x32a633285d29913) (w 0x2504655c4390bbe 0x16fc297861f121a 0x24fc3948749081a 0x169402b8051127a)) (q (w 0x9f42d385a90b46 0x294c52a8835193e 0x9840af86c51082 0x32244a18cad859a) (w 0x3264629891d1132 0x26343744c53916a 0x159c2b48c5e9913 0x57c2df4c5f98c6))) (q (q (w 0x32be20085be9933 0x32c60af87a31711 0x6b2659c23d0d35 0x15c13d41ad8022) (w 0x2b1a65ac2610662 0x102c2df4ac78ad2 0x2fb4630807a996f 0xfbc41a4c618532)) (q (w 0x85c11081a887df 0x32ee21e80349973 0x236a585cabf1615 0x79265ec90706ee) (w 0x21c4b54cbf829e 0x8f40d481730556 0xe1446782e307c2 0x24fa660c4ff06ea)))) (q (q (q (w 0x317c661c9410c8e 0x21ec66086f51592 0x1e34505827d00aa 0x2104423883f14aa) (w 0xb3465883270d8a 0x33060af82611286 0x16e440887ab194d 0x317c307893f0b4a)) (q (w 0x329e0af8cc1158a 0x201409585270b11 0x3443aa87350eea 0xf0c081821d097e) (w 0xc3418586f50dee 0x29543db8a0b0f96 0xca41bc82610f42 0x195c49f4775858a))) (q (q (w 0x33064e48940900b 0x23ec3bac7751005 0x251c44c8537194e 0x329c276891c994f) (w 0x1cba629cc53128a 0x177c531472f8b52 0x22ec32688b6994f 0x314e62988b4998b)) (q (w 0x16c405d81d50621 0x1cc455f876b0f22 0x55402887490e9a 0x2e2465a827b0932) (w 0x1e5c5af86d9193e 0x210441f8a2714aa 0x1b1416682610666 0xe2429b8943059a)))))) (q (q (q (q (q (w 0x20da2d8c899070e 0x168c59647918f4a 0x331e40c8752965b 0x16c446789fb11f5) (w 0x16c6629838506f2 0x32d413d80510175 0x17ec0ea4cc984c2 0x332e1668cb08bf7)) (q (w 0x333644c83331286 0x1e943db8cc90619 0x333e130885710a2 0x323c0f789ff0f41) (w 0x157c2b0874913ff 0x1dc46678b5f0db2 0x984199874f0eaa 0x33243b58748999f))) (q (q (w 0x323c5af830d0abe 0x1e945138797196a 0x28fc3b5c86310c2 0x33261308333199e) (w 0x3292668c05104fd 0x3324669c2c50596 0x332666688990a6e 0xc2c66ac7910f75)) (q (w 0x335e1308333043a 0xccc66b876b0de9 0x14dc6648cd304c2 0xc323b5cccd1132) (w 0x984199810319aa 0x1bdc3c888629993 0x33343b58cd31992 0x251c62985b11132)))) (q (q (q (w 0xec3b880ba8b63 0x984647827b0e66 0x17e62fc81d48ed7 0x1b623c8c15b04fd) (w 0x18744f08cc992f6 0x27fe13089fe999b 0x2002658c3331961 0x250a2b1c5630e66)) (q (w 0xe144678cb113f6 0x250a400c37911f6 0x200416682cb1946 0x1eea651c37911f6) (w 0x374186827b0f4a 0x12644ff856301aa 0x9841998b5f0db2 0x335c08187568ac7))) (q (q (w 0x1bdc51f80d30076 0x282c13d830d0dea 0x215c42887a50f6e 0x158e13083330ac6) (w 0xb141658ca51285 0x328c2b18757859a 0x16c429b8c531132 0x321c23945b1928e)) (q (w 0x321e55086f693ff 0xc3437b853b16bd 0x1eac3db8a0b10b6 0x24dc40088370f42) (w 0x16c41308c530666 0x251c44c87571132 0x1d5e31486d88b63 0x99c63e4801866a))))) (q (q (q (q (w 0xe241c3897e98a7 0x16c62d888b498fb 0x2b92651c1cf0c0d 0x752572c2610662) (w 0x12644d04ca58f26 0xcc61988bea9963 0x2fae48e84f312cd 0x22645f58cad1899)) (q (w 0x32444b34beb923a 0x2c8c467887b05c6 0x23ec362884114aa 0x307c37b837506f2) (w 0x250c48e82cd17d6 0xcc2591c2611132 0x2634377433184c2 0x1b144c98c4a97d7))) (q (q (w 0x64c1524cad82fa 0x1dde3a7877699ab 0x150a66cc0951479 0x10ac28b4cdb8f32) (w 0xe02c80030072 0x150a01cc4eb19b1 0xc24215c53f0916 0x9844d0800304f6)) (q (w 0x2cc29f40038eca 0x24a429480030662 0xe427684eb126e 0x29543cc87f5193e) (w 0x1d64420883f0fbe 0x194c32686c518fa 0xde447d871d1282 0x1bdc3798389070e)))) (q (q (q (w 0x226416684ff0b62 0x13ac62640039286 0x2502184c4ed0073 0xc2400143318c8e) (w 0x250a001cb23128a 0x218c525889918f2 0x332c44c40038006 0xe4a180030666)) (q (w 0xcbe130832f0f21 0x1bda245c4c309cd 0xca463f476586f2 0x298a3efc3790f23) (w 0xbf440347f58bc6 0x2b407481349647 0xccc5464c7f8156 0xec19781d4951b))) (q (q (w 0x13b4626432f8002 0x332e53c827a993f 0x1b3a66cc2cb15b5 0x29e45af4cdd8bd2) (w 0x214e429886099bf 0x289c3d74ce18666 0x25fc3238ca499c7 0x1bd40aa8103043a)) (q (w 0xc3418586f7147e 0x1e5c5058c8f1712 0x1f343e587c90f4a 0xde419482c51766) (w 0x1c6c38c88fb1282 0x55644c8261060a 0x154c276853d126d 0x1024026850d08e6))))))) (q (q (q (q (q (q (w 0x326413f84010806 0x214440687a50ee6 0x57c30e86d910ae 0x24f43dc8807121a) (w 0x2c6c329864d18fa 0xccc44c82610de6 0x25044a2833310a6 0x1c8c1c288cf05ca)) (q (w 0xc2400185b102aa 0x15843128c7a8f93 0x2d7c36c86530abe 0x1eac505885b0de6) (w 0x1cba5d9c3330f42 0x32963ad815f19a2 0x1bcc3298c7d123a 0x2a3442b88511416))) (q (q (w 0xccc44c82611766 0xc2d88155128a 0x16144944bb3923a 0x189449b8c7b09e6) (w 0x1b642ab855f0ac2 0x24a2668c33316be 0x16042c2893709e6 0xccc1308ca499cb)) (q (w 0x33943d2891d18fa 0x24745d98cd110ae 0x25044a288990f92 0x1f262d8800302aa) (w 0x214e19988530ded 0x16e25d9c7a504f5 0x57c30e832f0e5e 0x1954323897f0f26)))) (q (q (q (w 0x282c186830b0dea 0x214440687a50f6e 0x24a42c38a8d10ae 0x9844298ce509d6) (w 0x5242fc432f8666 0x40c2ab8cce8293 0x1edc42d830d16be 0xb2c66c87a10f56)) (q (w 0x25fa2fcc33304c2 0x1edc1868103194a 0x2a3442b88510f4a 0x1bdc51f86f50caa) (w 0x1f24197891d19c2 0xccc44c82611282 0x16c40018155128a 0x158c29b8038865f))) (q (q (w 0xb141bc84ff1472 0x157c07c876a8ac7 0x2d7c18683c30aae 0x289c3cb873d196a) (w 0x218c43088690f4a 0x3e6162833304c2 0x1dae5af85570ee9 0x40c095c7770255)) (q (w 0x1cf465a830d0786 0x214442d87a50f6e 0x335c2fc876b10ae 0x3e437b8a3f0dea) (w 0xde41628563123a 0xccc197871f11f6 0xc44c8155128a 0x251c001c2610b62))))) (q (q (q (q (w 0x26840ae8bc281f3 0x5dc2e441558fb2 0x5f462541778b5e 0x187458189e0865f) (w 0x189436c456394e2 0x17743674335866a 0x3e607c88b48b5f 0x23d22d8c3291925)) (q (w 0x187c64c45f98a5e 0x26743a4476b881a 0x2cc2aa89968eeb 0x1dde2a1853d016e) (w 0x1f2626d80210fe1 0x20d2429c5251245 0x84c126499d8b56 0x4c126c1af0356))) (q (q (w 0x2c0e32386f49473 0x1bd25e1c40b15d5 0x1d4a1c3c3870caa 0x29fc58d4c7d9362) (w 0x2522652caeb1927 0x333e3798b1b0c9a 0x24ca5b4c15f16d1 0x1d7c2c44cd18a46)) (q (w 0x1e9c4d88b688b13 0x335e10783688ebf 0x14f256dc2c715b5 0x31ea66cc8510ee6) (w 0x2142670c55b0aba 0x26ec13d4a1b9436 0x33962c086f29377 0x339e29a852b1261)))) (q (q (q (w 0x2a02674c6650ba9 0x16ac4cf4ceb8b02 0x33b600a8462933f 0x33be027826504f5) (w 0x33c625d810912fd 0x3172679c1150119 0xbbc5444cf58e2a 0x29c440986929513)) (q (w 0x193430e821f042a 0x33dc4d08cf099ef 0x1bd40fb840901be 0x27842db86d70db2) (w 0x20a44068a271416 0x168c30e882d1056 0x112c34844098c9a 0x1026326861d0812))) (q (q (w 0x203441784470b6d 0x1024379886310ca 0x102632685a30c3a 0x1dfc124898502c5) (w 0x37c4d087510f36 0x7dc09e84950426 0x158c36b86d90d26 0x20bc4f085b714e2)) (q (w 0x21944068b2f144e 0x168c30e886310c2 0x123c26d44478c9a 0x124426d444b8976) (w 0x16dc4d888590dae 0x1a443aa87eb0896 0x33dc08485a30c3a 0x1bcc25d84090dea)))))) (q (q (q (q (q (w 0xa92225c64d088e 0x1404207456385be 0x10a2280c4950fb2 0xfac28087dd0a22) (w 0x203451385b70dae 0x12ec225882d1056 0x1bcc2d1861d0812 0x136a204c64d088e)) (q (w 0x8425b87f1089a 0x1b6434880df03ee 0x294c513882d13c2 0x1cfc40a8b2f092a) (w 0x111c20485c7101e 0x102630e85a30c9a 0x111e2d482631069 0x2652225c3430ead))) (q (q (w 0x98c3ad450182b2 0xe9c18e473f8b52 0xb7c16e8a3c8eaf 0x1f6635f82788eff) (w 0x20343d288298b72 0xcfc24887c8932b 0x124636c86d70682 0x1f261a081290791)) (q (w 0x55626d81550fd9 0x31f62d28c7d16d1 0x33c658f8a531055 0x33de2d286470b6e) (w 0xcf4162815f1329 0xc8c1188bee99f3 0x281c3624cfb863e 0xcb43fc4a078d22)))) (q (q (q (w 0xa5c082838e99fb 0x27944c885c90536 0x2e340be8809067a 0xe3e12f85a3153a) (w 0x33fe18f82010649 0xc8a4d5c9ab0f5d 0x20542e44d0181ce 0x34161fa84429a07)) (q (w 0x341e1b283670051 0x260621284271301 0x34261fe84c30885 0x18fe01280230c7d) (w 0xbdc685c0650515 0x343e0b08b0e9a1b 0x265a688c70d0d99 0x1c1a689c40d080e))) (q (q (w 0x10fa68ac3970e2a 0x122c2334d178bc6 0x43c09a448b88c6 0xf0268cc0af0156) (w 0x57c12389950f9a 0x1ffe12387fe9a37 0x1ca268ec2ff0d99 0x1b1268fc5a70b52)) (q (w 0x34860af880b9016 0x181a691c37f052d 0x2fb437a4d2583c2 0xe641554d278716) (w 0x35c1e04d29831a 0x8b412d40d7878e 0x19142d58b349a57 0x34be1a4831c9a5b))))) (q (q (q (q (w 0x1b12698c34f0639 0x28d60be82c1146a 0xa6a699cabf107d 0x1ccc3e04d358f6a) (w 0x1d414c47c1868e 0x125436b4075871a 0x34e63138c991a6f 0xe3414c81070ded)) (q (w 0x4c02a840e820f 0x176a1c6c7d70e82 0x17a43684d3b8336 0x5f46814d3d8e3e) (w 0x34fe11983249a07 0x24a6a0c85715b9 0xddc571410f821e 0x1e414c4ae38562))) (q (q (w 0x1e612f82b106fa 0x1eba6a1c33d0781 0x321c56e4d45907a 0x350a643c5570afa) (w 0x9e414b81a7834e 0x21a43d287b10e7a 0xdfc12f82b110c6 0xea41924d47867a)) (q (w 0x8e41dc4d4983c2 0x353611786069a97 0xc9225dc4bb0b8d 0x199c3934d4f83c2) (w 0x323619c8c8c9aa3 0x1b6a6a9c71914bd 0xd541474d558aae 0x356613588349aaf)))) (q (q (q (w 0x1f2a6adc2651069 0xf0436c8d5d944e 0x358611a819c9abf 0x358e171808714dd) (w 0x1bda12ec22b04b9 0x1b2a07dc0fb01fa 0x1c3c38340fd8e36 0x359e2be86f69acb)) (q (w 0x29126b4c3a70e09 0x195c37a4d6b883e 0x67411b8d4c9adb 0x16162c28a809a9b) (w 0x14e1a280530501 0x1bda6b7c08b0559 0x9845c64d718b06 0x5841404d738652))) (q (q (w 0x15f458d4d758672 0x18a419f86d89aef 0x35ee33b87049af3 0x279a692c67b1a49) (w 0xba45f349e799be 0x55e0ab899699bf 0x32e60bd8cb90b91 0x55e4f087d502ad)) (q (w 0x140620684070a01 0x161e2c383830df1 0xa2c14782f502d9 0x97c5d886c49afb) (w 0x39c0654bb1856e 0x360607681329aff 0x12026c1c1ff03c9 0x15f43794d85893a))))))))) (q (q (q (q (q (q (q (q (w 0x362625584169b0f 0x268a1c7c2b3071d 0x1145d44d8b848a 0xcbc4714d8d851a) (w 0x1fe4454432f9256 0x22dc45388bb1156 0x191445c4d8f9112 0x119c68484629b23)) (q (w 0xaa408d808e9a13 0xac414b4d93854a 0x1246094d9584be 0x17c03380ca9827) (w 0x1b144de8aea9b2f 0x366e2da87d89b33 0x24144778a1911b1 0x3ec10b897e9433))) (q (q (w 0x28b210bc6f5147e 0xe7c3824d9d8e2a 0x368638886831b3f 0x2bea6d1c3a10e0d) (w 0x63c2ea4afb8c4e 0x1e943ec85ba9b4b 0xd9c3754da7901a 0xd645284da9931a)) (q (w 0x31426d5c6eb0dce 0x150c29e810101aa 0x12b4079802881ab 0x1d763ae886698a3) (w 0x5a2dac5b51069 0x1d226d6c2f505ee 0x1b5c36d8623066e 0x36be2f28a108c47)))) (q (q (q (w 0xa26d8c20f0051 0xa246d9c35106a6 0xa240778db09b6b 0x78c3054db1851a) (w 0x36e6004806a9b6f 0x36ee1548d61054d 0x230c4788c8b11d1 0x36fe30885fc9b7b)) (q (w 0x1ad26e0c3550639 0x6c41ef4dc384ae 0xc7c0a780e102da 0xb6414882a5063a) (w 0x262a0d8c0230722 0x6c61c881b101c6 0x37162328d0508cd 0x2bc05680410125))) (q (q (w 0x64417381ca9b8f 0x372e5ed819a9b93 0x373641a87af135d 0x1b5a6e7c2b31719) (w 0x18744134dd18aae 0x374e30b85b8904f 0x16ea6eac0c70645 0x6e41534dd7937a)) (q (w 0x7d41e041b9855a 0x376e38e8a829bb3 0x377614680411751 0x1a426efc37f135d) (w 0xf026f0c4b5097e 0xcb436c4de3867e 0x374630e8dd09bcb 0x379e1c086610de9))))) (q (q (q (q (w 0xa026f4c2e11781 0xe2c37a4deb80aa 0x136c34d4ded8caa 0x261467c88569bdf) (w 0x37ce0a783249be3 0x9143494df58772 0x9046c546258c4a 0x37de15e829c9b17)) (q (w 0x1b6a6fcc2eb0d9d 0x156c4d045618ac2 0x14e42fe4dfb8aba 0x37fe06c83c29bfb) (w 0x38061bf82bd1491 0x542701c62b0dcd 0x5f440b4ae195c2 0x30266048b1e9c0b))) (q (q (w 0x27dc2e44e078c8e 0x38261bf85a302fa 0x1b12705c6210e91 0x52c0b64e0d85a6) (w 0x38460a982889c1f 0x169457985b9064e 0xb7c2d74e138c2e 0x385e0b881509c2b)) (q (w 0x92a70cc3830ded 0x1e0c0c24e1b83e6 0x1e0e2f185d2830b 0x293a70ecb510de9) (w 0x2cc437c4e1f8e3e 0x300612f8c009c43 0x105e28684ef082d 0x198437a821f178d)))) (q (q (q (w 0x2ade3368ab6843f 0x4f62d4813d0b71 0x388e3d089911895 0x2ea2712c25f0535) (w 0x1c445414e278296 0x389e0038e269c53 0x92a715c3970e09 0x8561e183c9042a)) (q (w 0x20a21c7c61d071d 0x2ffa1e4ca5314aa 0x2c12716c2f300ca 0x6241524b0586ee) (w 0x2ad64d88ab49c5f 0x1bba718c1e30c0d 0x5340b64e3386aa 0x1b4e38f86d29c6b))) (q (q (w 0x206a71bc7150d91 0xdfc6ca4d359a6a 0x38ee19986d89c73 0x19471ec2f30519) (w 0x1ffe19687fe9c7f 0x390602a82b504f5 0x2ea46ee80071b75 0x1a600380689bbb)) (q (w 0x390e04382dd0551 0x1202722c3a70549 0xb440d74e4787fe 0xac45a04e498022) (w 0x392e1c28c4a9683 0xa92726c2671339 0x1baa727c2d9073a 0x2ae401a4e51869e)))))) (q (q (q (q (q (w 0x394e16288449573 0x395623184c308cd 0x360a679c04719e5 0x8bc65f4d83829a) (w 0x5260f78148997f 0x176a0f7c2e11a51 0x16ac5844d298cee 0x30ce2698c329613)) (q (w 0x35ca646c2c51919 0x16946df4d73858a 0x34861668d209b7f 0x3e2001c6f10005) (w 0x1bc407c4e5784de 0x346e1628d1a9cb3 0x15be2b780250ae5 0x15ce34280330d0d))) (q (q (w 0x343a342c0e30051 0x17dc613461b8c36 0x309e15d8dde8d0f 0x33da001c26f0005) (w 0x69472c4cf78c22 0x377e11b80349a1f 0x73272dc0150395 0x46c4ed4e5d802a)) (q (w 0x1194251841a9cbf 0x28bc4014e6188c6 0x26ae4d589ae9cc7 0x1c12732c2390d11) (w 0x19f43814e678cfe 0xeb47334e698b2a 0x200c52d85b09cd7 0x39b608e8dde8b63)))) (q (q (q (w 0xba4192814f0339 0x3a400a80aa9cdf 0xa9209bc135026e 0x331c5a14e71831a) (w 0x130424d84e69ce7 0x39de11e81c49ceb 0x115622a8457095d 0x115e48e8557126d)) (q (w 0x364645d8d91116d 0x32273cc5a30b6d 0x8c2bb4e7b808e 0x39f608d83b08aef) (w 0x39fe15882c51115 0x223242ac8551115 0xe3c4614e8182be 0x3a0e475888d11ce))) (q (q (w 0x229a742cac10dad 0x203a743c8a904ce 0x2c22407c40b0846 0x11fc21f4e898846) (w 0x3a3668b85d49d17 0x1d92747c6571c11 0x3a4e6f28e919542 0x1bea0a3c14703a9)) (q (w 0x21b274ac83510c2 0x282c5b64e978a62 0x3a6e0c581c89d33 0x1b4274ec1cf0bfd) (w 0x7f412c43cf879e 0x3a8603e800c9d3f 0x1c0a751c1cf0421 0x9141e04ea58ce6))))) (q (q (q (q (w 0x5fc0b14ea7867e 0xebc5ce417f82fa 0x1b142d28d329d53 0x3aae2f68e5a9a67) (w 0x39ea756c0c10645 0x1a0c3854e7b822a 0x3ac6004808e9d5f 0x27ca759c0890559)) (q (w 0x17942ea49f38bce 0x13241fd84809d6b 0xbec38f8be69d6f 0x3ae638d8c5e97cf) (w 0x32226d4cda90dcd 0x159c2b48ebb9a0e 0x3afe04881209d7b 0x182c302823303c9))) (q (q (w 0x19347108a7083cb 0x3b065988bc69c43 0x1d5452c4ec38df2 0x4140f983bf01b6) (w 0x6a413c827d097a 0x172c14b829b1972 0x26443c787ab178e 0x16ec404881113ca)) (q (w 0xacc0be85a302be 0xefe08f8bf4820b 0xea418e82330e15 0x175c72f85d4897b) (w 0x11ec2a84a598552 0xd5c18b80291352 0x26343034bf586b2 0x3b162f1845e9cbf)))) (q (q (q (w 0x3b1e03082ef0515 0xa426aecd5d1bc9 0xdba764c20f041a 0x232765c20b01e6) (w 0x5f449e408d89ee 0xdfc4804ecd919e 0x377c1564ecf92be 0x98c6464ed18e0a)) (q (w 0xd2769c72d1342 0x8341474ed58b26 0x374a76bcd070dd2 0xb244bb4dd38b4a) (w 0x3ac6854ed984c2 0xa340b3800c9db7 0x3b7e27784f11dbb 0x19bc770c4370bb1))) (q (q (w 0x45c6bf4ee38bbe 0x3b96191831d1aff 0x45c1ab81d70639 0x348a773c0cb0052) (w 0x3ba615c826902ea 0x198a6ecc1f91bb1 0x23da331c6f5147e 0xa92775c89505a6)) (q (w 0x133c2ed4eed8722 0x2d8a777c6810e16 0x2d8e2d28af30c2e 0x1432778c4eb1251) (w 0x1342864ef38802 0x3bde23589a29deb 0x3be61ac83570051 0x3bee1a6834b0051))))))) (q (q (q (q (q (q (w 0x3bf619181170195 0xa3a77fc6830e09 0x542780c16906ca 0x77c01a4f03839e) (w 0x25fc6fd862283bf 0x1bdc51f85830eaa 0xe1c4208a27066a 0x188a782c83f1416)) (q (w 0xe2419a8ce10eaa 0xcd43298ce4866b 0x289c50583871e0a 0x175a19ac841107e) (w 0x28ba311c5d518e2 0x1b9a638c8030b46 0xa22670c6eb1516 0x3c161938ce582ce))) (q (q (w 0x2bf2783c71b18c9 0x3f239cc6570e72 0x283c41b40fd8bc6 0x15ac6834f0996d2) (w 0x1aaa785c6e90dce 0x2a2c7854f0d8bd2 0xb0c4624f0f95ae 0xaf44374f1185aa)) (q (w 0x1b3a788cf1110e6 0x3c562f78f1385d2 0x5a5f8c35717e1 0x9e278bc2eb05d2) (w 0x3278cc3c114b6 0x3c7627c8f1b89f6 0x3c7e30687fb197d 0x7d410b80d91961)))) (q (q (q (w 0x350c1e1898515ba 0xcf43e6885710c6 0x85e1ae89dc83eb 0x29424eec1910551) (w 0xa2a658c28b00c2 0x1b946584d4380c2 0x1c1433980349963 0x2fdc0144f219742)) (q (w 0xc82791c4ad0412 0xbf40148203179a 0x3c8c1f283e101da 0x1c2a5e6c4ad0e36) (w 0x1a0c01a4f23874e 0xeb41524f258d02 0x130c21f4f278332 0x3cae102825a9e53))) (q (q (w 0x3cb62ea81991571 0x1ac797c02302d9 0x19f43854f319752 0x277616d89dc9e67) (w 0x65c01a86811815 0x3cde1238bc49e6b 0xc7279cc2db1781 0x2ee44ba4e9d9d3a)) (q (w 0x3cf63be874c9e77 0x1aec359820904b1 0x19ec33c80349e7f 0xe6c1cc80349e83) (w 0x134c08f89cc8733 0x3d0e234853c939b 0xc7a7a2ca591bd1 0x10ec2ed4f478722))))) (q (q (q (q (w 0x3d264e985da8877 0x3d2e1d183a50069 0x21d26b7c3af1add 0x327a6c5330a5e) (w 0x35bc7598f250876 0x3ace0458f249adf 0x70a770c6811dc1 0x3c0c1854f4f849e)) (q (w 0x3d461d780349e07 0x3d4e04382e30555 0x3cd47aac4f50019 0x3d5279ac3ad075e) (w 0x3cd43858eb31772 0x1a0c4e24eb389ee 0x1c1279aceb30b2a 0x16542cb8f35173a))) (q (q (w 0x147c61c4b9d9d66 0x27140cc82ad1ade 0x16545ce87010dfa 0x79a5ceceb30a3f) (w 0x46419283bf0402 0x3ace3088cf09adf 0x8d40cd4f5796d2 0x2ce0598c6c9eb3)) (q (w 0x298a636c16b0521 0x19dc3854f5b8cee 0x3d7e52189869ebb 0x350a74dc1671d35) (w 0x32526a1c029042e 0x128c4ac84650c22 0x183c1b6841b0c0a 0xd9431b86e8992b)))) (q (q (q (w 0xf9417181329ec3 0x1f1c1c880c507c2 0x3d8e4d483610ad2 0x3d9612b85e10395) (w 0x2052739c5ab1ce5 0x28243624f67903e 0xb140d54a09978e 0x9c1b84f6982be)) (q (w 0x11c0494371804a 0x8d41dc4f6b822a 0x46c08a83249edb 0x3ab66d98eac9edf) (w 0x3dc6303862d17e6 0xa27b9c4ad0c09 0x114c26a4f7586b2 0x13b420d84190946))) (q (q (w 0x3de64c288fa9eef 0x13b47bdc4f312d5 0x154418b86ee9efb 0x3e06293887a9eff) (w 0x2a647c1c929123a 0x6840a881711f0b 0x17bc279831b0dfe 0x9c2a88f770bc6)) (q (w 0xcc20d836d0832 0x2c2c88f7d074e 0x32944914f7789da 0x1aa7c3c9271242) (w 0x3e26144828f05e6 0x24f22c5c58b12d5 0xd3c3924f8b8812 0x16da7c6c6ef0dce)))))) (q (q (q (q (q (w 0x34827c7c6f714fe 0x227c4ad88bb0b4a 0x15cc26a4f9192a6 0x1ce44a74f939b6e) (w 0x251a7cac96512ae 0x30841ba8f8f9f1e 0x241a7cbcb8f0af2 0x229464a88c11a36)) (q (w 0x3b0a64ac41912be 0x3e664a589530cae 0x23f444d8cf71291 0x5cc64a8f991c42) (w 0x5c4193831502a2 0x251460b8e330dde 0x15cc7c985791f2e 0x117422985e30bde))) (q (q (w 0x106401384a31b6e 0xdd4200841b06da 0x15ce7be8f770016 0x325648c852b110d) (w 0x257c4a5873912a5 0x325664a89349eef 0xa22082c25f0209 0xbd46724f9785ea)) (q (w 0x15ce27685729f33 0x2c7bd85e90831 0x375c36245738ae6 0x35b453f86869f37) (w 0x29fe4aa894d12c2 0x15ca7cec2ef1a15 0x162c2a8457389da 0x3e7e2c885508b17)))) (q (q (q (w 0x106c01280c90b15 0xc41b680070016 0x30847c7458b8ae6 0x27ec5c7871b128a) (w 0x15442bc84d30c0a 0xedc2c585e90bc6 0x940648f9f0776 0x100420d836d0832)) (q (w 0xc4005800706ea 0xa222b9c5730066 0x3b3444c458b85b2 0x28d62d58a349d9b) (w 0x228c46c894f0c8a 0x3e3e4b0895d12ae 0x1b27cfc5ab0b91 0x3e8605580ad01d2))) (q (q (w 0x239c47e8791116d 0x2bac4ab4fa39136 0x2a1e1308a869f4b 0x25727d3cc210b6d) (w 0x15ca7d2cfa71f4a 0x282c6b6457389da 0x3ea64b689429f4f 0x23aa7d5c0f911dd)) (q (w 0x3e447888e70812 0x8c40a84fab9f56 0x15427d6c03514c2 0x3eb47d7c11f022e) (w 0x3ec600584189f5b 0x3e160b38f850be1 0x30e47c28bdd02e1 0x8e4380858d0d72))))) (q (q (q (q (w 0x3242a880350456 0x38344b14f85800e 0x211c37b88a5120e 0x16ec40489b11416) (w 0x258a7d9cb8f0af2 0x1bdc4a34a7f94fe 0x15e42dd88091416 0x3e1427985a09f6b)) (q (w 0x9c00380c90aa2 0xdb47d780251f5a 0x116c229800b0836 0x181a7c2c5731f62) (w 0x1bd27d6c2390462 0x38344834fb19942 0x27944cf4fb7914a 0x236c614817d1012))) (q (q (w 0x25944a8895912be 0x33dc47e4c29914a 0x254a7dcc94b1292 0x226a7ddc4091ada) (w 0x282c7dd8fb99f72 0x322a7ddc5bb1012 0x3e9c4a74fbd9662 0x16ec7dd880912ae)) (q (w 0x17bc2f48c29171e 0x54461c815312d6 0x8e41c983a90746 0xc6c279803514c2) (w 0xdd47bf8551018a 0x54c0a84f7f9b6e 0x3e9e1ba8db71f66 0x257c46d82bd1b31)))) (q (q (q (w 0x3ed27d9c959120e 0x1b1415781c302a6 0x3ecc37b88631496 0xdd453f8fa70bda) (w 0x29fe6db8b8f0af2 0x1b126ebcb8f1bad 0x149c4414fa79e22 0x3e1c6eb8fa71262)) (q (w 0x17b427980930156 0x5440a981710382 0x1c53f8e3300da 0x77453085791b6e) (w 0xe8c11583a90726 0x25720e0c11f006a 0x29fe61089570c22 0x1bdc431880d1f49))) (q (q (w 0x375e2bc8b8f1852 0x17a46eb8e331c2d 0xe8c61c81c10bde 0xd453081dd0752) (w 0x114c7bf811f139a 0x940138db708ba 0x100420d836d0832 0x3e142b9800b06ea)) (q (w 0x15ce1d580348383 0x27e26ebc1dd02a1 0x13b40e049f982a6 0x3dfe39186cc8383) (w 0x2454498852b1105 0x114c1fa8418922b 0x94013836e87eb 0x116c251841c88a7)))))))) (q (q (q (q (q (q (q (w 0x241440188a2883b 0x239222dc8ef117e 0x308436c493181f2 0x255c574895c9843) (w 0x3e167c5894095d3 0x70478e4f87928a 0x3e2e07c88e08383 0x267a7d2c2d91049)) (q (w 0x13e40064fa782fa 0x34ee2f28d3a9f67 0x327dac2f30515 0xba43664fbb8112) (w 0x3f0602f800c9f7f 0x22a27e1c71f13f5 0xcc1d84fc59d02 0x246429189349f8f))) (q (q (w 0x233c7d388989f93 0x3e9e4a0893d127e 0xcbe465832f1129 0x22327e4cfc9124d) (w 0x35b26dec8e71b7a 0x16344b54fcb9662 0x17a42f1868c9f9b 0x3f4615e86c49f9f)) (q (w 0x2b2a7e9cdb3051d 0x2bac49f4fd589f2 0x3f5e38d8c5c95d7 0x7027ecc71b13f5) (w 0x2a418041c19faa 0x3f760b4800c9fb7 0xeea0e0c4ed0381 0x32b44514fdf9f5a)))) (q (q (q (w 0x23bc46c894f12c2 0x3f8633e8034995b 0x3f8e199832d1155 0x1c0a7f2c2dd0519) (w 0xb6c1464fe78472 0x3c4079828e9fd3 0xa2416e806a9fd7 0x3e44784fed851e)) (q (w 0x3fc638a8a569fdf 0x1a327f9c11b0069 0x3fd6303860b08fa 0x22127fbcfad03b6) (w 0x24cc45f88d91802 0x3fe60ed860a9803 0x106a7fdc2b7119d 0xbc41454ffd89da))) (q (q (w 0x252c32b89529fff 0x19343238948a003 0x2b7c5cf5001a002 0xddc65650038db6) (w 0x228c46c89050582 0x2b2a656c8ef12c2 0x30fc61150058aca 0x43c055500791a6)) (q (w 0x21d2087c0af1062 0x2322804c8790a52 0x64c01a500b870a 0x304a806c2a5001a) (w 0x403e15682a505ba 0x182a5cdcb9b1d0d 0x1040064e8783b2 0x23741bf88c2a023))))) (q (q (q (q (w 0x2e2e2668b8aa027 0x22d27c2cf85128d 0x102448050159c76 0xa2280bc8fd120a) (w 0xbc346501982d6 0x407671d88bca037 0x182a80fc1650385 0x1542810c6050466)) (q (w 0x32606481df09a6 0x324ddc9bb0d89 0x20d2811c0351872 0x3cf40b1502584ce) (w 0x409e09880a89e7b 0x24f2814cc3b1e39 0x21ea4cfc93f133e 0x3945fc502b80ee))) (q (q (w 0x40b619e88dc97f3 0xc44186821b03a9 0x1c2c5c5855083ab 0x24f4548890c8623) (w 0x2e2e16d82889523 0x40be46082c9120d 0x40c647d8b6d11c9 0x2372819c1150aa1)) (q (w 0x474819503586fe 0x32f665e88f0a067 0x22e281bc0470019 0x22ea81cc8e90006) (w 0x1a4a81dc8eb0006 0x38ec45b503d8c26 0x339c296890aa07f 0x27c1564ce7a012)))) (q (q (q (w 0x32446ee409f854a 0x32066408b6ca013 0x184c4758a311201 0x2e7e36d86d7173e) (w 0x22a2820c0830069 0x2372816cfe3205a 0x1b6c7f188a915ba 0x2e660be8b98a087)) (q (w 0x41165188aa116d9 0x1aa748ce911461 0x411e147828905ee 0x948238ff108a5) (w 0x412e6418928a093 0x2724196824716a9 0x25044a2889911f6 0x41240b6814d0c16))) (q (q (w 0x4126472802709f6 0x226445a8e5311f5 0x23948248941128a 0xf9417e81329ca7) (w 0xdc42c98d2b07c2 0x1c5452b87070e0a 0x9c2f485ef1ca6 0x106c20c836d004a)) (q (w 0x23421b8c1c11efa 0x21c2729c8fd06ee 0x19fc01a50498a56 0x413e295887aa09b) (w 0x200c45b50519252 0xdc2829c89b11fa 0x3a0c454437189da 0x13b456586e69d07)))))) (q (q (q (q (q (w 0x106282acf7d0e1a 0x41541b885e309da 0x1fe444e43719efa 0x415647f88d31292) (w 0x415e4448b37114d 0x229448387f911b5 0x4166478895112be 0x235444587911189)) (q (w 0x3e1e7c389468f23 0x10642f185e906e2 0xc4064505b9efa 0x79430584fb1f9e) (w 0xa92064d0210c0a 0x203461141e58332 0x417e3268e08a0bb 0x40c449f86571279))) (q (q (w 0x1676019859ca063 0x23a82dc4ed20b5 0x191c7ab5061a066 0x40ec44688a911ba) (w 0x267a81cc0f92072 0x251c6678863165e 0x15e460e8f1f1eee 0x5cc70785512012)) (q (w 0x307651985631cf6 0x226447d87f9119d 0x3247dc894111ca 0x30742f185ef20b2) (w 0x100420c85ef0bc6 0x1c6436383710382 0xd9419386e70e36 0x1bbc1b38d07093a)))) (q (q (q (w 0x13b482d90051efa 0x3245d68ffc8193 0x401437386ef0e36 0x1a32064cf7d20b6) (w 0xd21b8c6052042 0x87c4d14c1d9bae 0x375e2a68324999f 0x3082583cb070d0d)) (q (w 0x164c1884e7b944e 0x5348234311818a 0x191458f4fb9863a 0x253c4ae8957120a) (w 0x21644158c211146 0x29fc2db89b114a6 0x3ee41938349171e 0x17bc2f1800d1b6e))) (q (q (w 0x10640128f7b0bd2 0x13ec71984010836 0x2b2c06481c106da 0x3ee630b88fe9ef7) (w 0x3dea7fec3491f39 0x25cc7e94f7b89da 0x78c19250099b66 0x416619e8be8a077)) (q (w 0x416e47e837f11a1 0x31f2767cecf11a9 0x178c20c506384be 0x164461d8688a0cb) (w 0x3072833c7070e0a 0xc7c5ed854d1f26 0x41a612f8d2c9f27 0x4d4835c0af1f05))))) (q (q (q (q (w 0x419c363871520db 0x13ec03684f3001a 0x704188817109da 0x9483280c91ef6) (w 0x17a422e841b004e 0x3df427684190bde 0x3e4c1ed906a8623 0x2d3a833c4f309da)) (q (w 0x15e461486d92002 0xc7c2a882a7064e 0x1c8c83380c52066 0x107406481c10d8e) (w 0x1b422e83f506da 0x9c2f78171004a 0x3453f8f7b0836 0xc444a284fb20ca))) (q (q (w 0x13b47be84190bd2 0xbf47c14b4f8802 0x3e4a833c3731853 0x1b34833831f018a) (w 0x3240e0800d169e 0xfd41b6841d09f6 0x17bc0b885e9004a 0x106c0138f7b0832)) (q (w 0x13b47be90650622 0x41446d41c189e6 0x41b2188c8a51182 0x3e847c14b4f80da) (w 0x1b9c3638b4f2066 0x13cc06481c1182e 0x1174012836d09f6 0x106c7bd8f7d0832)))) (q (q (q (w 0x36dc00641c189da 0x13b427d836d0382 0x134c2ed40c98192 0xb347cd41c1899e) (w 0x3dee0628324969f 0xdfc47f4f93806a 0x2c1c4b04f9b91a6 0x10544b5503392aa)) (q (w 0x264471250678052 0x41b680086f2a0d7 0x21fa18cc3190c15 0x2e82837c92d0a4e) (w 0x134c35c50718e26 0x66c0e05073898a 0xb044475075806a 0x24324b8c971057a))) (q (q (w 0x41e648e90778a5e 0x41ee457815f1125 0x21d283ec5a512ad 0x24b449085230a4e) (w 0xc7411383e0a0ff 0x308c64c889c844f 0x420461188b8a103 0x89a840c80d1847)) (q (w 0x2202841c34905e2 0x4216491892f0a4e 0x412a840d08110ad 0x134c34550878bde) (w 0x41861759060a113 0x233a064c4f90191 0x423644c908b8582 0x243c4638b9911e5))))))) (q (q (q (q (q (q (w 0x2b12847c8df1122 0x40e47f74ac58e36 0x40e616f828a9fdf 0x2322848cadf127d) (w 0x233a849c89302fa 0x425644c893f1a5a 0x32f284bc54919fd 0x341c7f64c2f985e)) (q (w 0x240c19e88bc9fdb 0x3f540645033a066 0x82c1b940c989da 0x15de0138576a133) (w 0x1bd26a1c2ef1a85 0xd5c4d44aa39546 0x137e26f86b8a137 0x416a35cc5911d49))) (q (q (w 0x1bdc3798ecf0c9a 0x4a609489a29d9f 0x268e19982610615 0x22d282dc14f1a99) (w 0x64c7fa509d9ff6 0x171a6a6cd4d20b6 0x13b44b545ad8b5a 0x214e429892e9feb)) (q (w 0x3cda82dc07f0019 0x208c4324f37865a 0x23ac4c488d4a13f 0xb4c16a886aa143) (w 0x21dc29a8908a147 0x10c40064f4d9e9a 0x429e0af8dd2a14b 0xa02854c7db081d)))) (q (q (q (w 0x289c70950ab8676 0x7fc71a4e1394a6 0x15861a285609c6b 0x39e2121c2431bc5) (w 0x289c52986271a6e 0xd046ff86da9a6f 0x212c39e8841144e 0x37fe0ed80289bc7)) (q (w 0x42b60bd8661178d 0x37fa857cbf11351 0x37fe18f831d0182 0x3dd66ff8bf11ee9) (w 0x2392858c4b30b8d 0x4c0d74a319462 0xe4c1ca8034a167 0x42de0b982a4a16b))) (q (q (w 0x171e32f84270b8d 0x182a756cead0051 0x36da85ccead08f6 0x102c47a50bb88f6) (w 0x42fe2258748a17b 0x112a2fcc5f911e5 0x852860c61b12f6 0x98445a40d981b2)) (q (w 0xb241e0421591ca 0x213400650c38652 0x70a426c2e11c5e 0x1bb2862c2ed02d6) (w 0x154231bc63706c2 0x3242574b199632 0x431e118831e8193 0x97c2d18cc71915))))) (q (q (q (q (w 0x16ec5078b40a193 0x43360b98a08a197 0x42e60b6814d2171 0x24ca85dc62d2175) (w 0x2492867c92f0812 0xa2a868c9230812 0x2502074c0e901d6 0x78c0a850d38812)) (q (w 0x435615b8ae682a3 0x26127a7c1871e9d 0x3af46d450d7944e 0x3ed4030898c9d7b) (w 0x40644d450d98dde 0x239286dc2ed06be 0x81c0e14bbd977a 0x31645b650dd8416))) (q (q (w 0x43860c481c2a1bf 0xf82633cc6718ed 0x31de4d486df04a2 0x21ea871c5331239) (w 0x213a872c91d0a66 0x16da427d0e509d6 0x1baa873c9e10a02 0x26342b490e9934e)) (q (w 0x439e2d190e6a1d7 0x1a4a238c7e708e1 0x20bc3288bc70426 0x16c00647e79032) (w 0x28c651888faa1db 0x43be1d085930e11 0x1b62878c58d0e05 0x18ec00650f39fc6)))) (q (q (q (w 0x24fa87bc3a921eb 0x379447d50f98c2e 0x239449f861721f7 0x43fe1d68704a1fb) (w 0x4406381869d0fa1 0xa562e58295157d 0x3c8a881cf791169 0xe9c79051058c86)) (q (w 0x367e33a8d9e9e43 0x183c65151078e2e 0x289c3cb8de50616 0x19d43824ca3865a) (w 0x99c1998dcea213 0x2e644db8af49b9f 0x19d41cf8708936f 0x942568b188e13))) (q (q (w 0x443612883dea217 0x443e1cf83a10069 0x3dca888c1170e15 0x409446a4f7388f6) (w 0x44408d80aca227 0x2694100836ea22b 0x446623e883aa22f 0x30aa88dc3291375)) (q (w 0xbc3444c2b8b56 0x8f4751511d8062 0xca486181530616 0x3f1a4bec26112fa) (w 0x2e6444f4ea38062 0x2d527e3c90111aa 0x20ea861c2410ca2 0x3a1a7b9c5471ee6)))))) (q (q (q (q (q (w 0x151e4d485470c66 0x331e1338cc715e9 0x412a877d11d21dd 0x3df4279911f8bd2) (w 0x402c470512189da 0x448e291892ca017 0x35b40b983750ac5 0x384c40a886115fa)) (q (w 0x449e7098814a24b 0x24a44678423198d 0x13cc8254cc79132 0x44ae0a5800ca253) (w 0x4142896c52b10d5 0xbdc087512f98ba 0x148c489410f80ca 0x433c86884092263))) (q (q (w 0x44ce89090d2a19f 0x2c6289ac7151579 0x3aa423e9119004a 0x190c3858f73075e) (w 0x187444c88fb1e6e 0x44cc4a391351282 0x2e627b9cf7d2242 0x235488989010f5e)) (q (w 0x99c4675137913e 0x215c2d191398eb6 0x44dc30e88fb1bca 0x168c4a38f731fe2) (w 0x239489091331efa 0x3e9a7b9cf7d210e 0x340a89bc93f224e 0x340e44f88d52226)))) (q (q (q (w 0x444e1789135226d 0x226447d89c91e6d 0x3dcc53f91131282 0x44847be9133128e) (w 0x3dce4728f7d210e 0x1c1c381867d221d 0x20c6ee51138e2a 0x28cc2b1900d0296)) (q (w 0x2512806c2df1d52 0x3eb41db4f739ee6 0x35344f785630236 0x2c7c4098b369a9b) (w 0x3dce2798f72a267 0x44de493840b1231 0x2092869d0d3128d 0x3ef4850513ba022))) (q (q (w 0x3ef64a9889f11aa 0x22644678cfd11f5 0x4004322895899fb 0x44f65978fa6a143) (w 0x1c1c3818ea31cc9 0x3dce2768f72a27f 0x3eae7b991211f55 0x3f264a290cf1f91)) (q (w 0x3f22867c4ad0c81 0x3f262f7912109e6 0x211280dc0312035 0x3f247d551418566) (w 0x8543ad4fab9efa 0x43cc42b85a31f93 0x451647291438c3a 0x45264a291479282))))) (q (q (q (q (w 0x22ec48082611cc5 0x398e2d188eb113e 0x3dcc89091352291 0x2c5a89acfab1efa) (w 0x23ac7318d030e2a 0x3b342e44d038b46 0x168c2f78835102a 0x450e38a91429cc7)) (q (w 0x450c38186431cc5 0x17bc7418b9b1a06 0x31f44ab4d039efa 0x241464e8a189cc7) (w 0xacc0be8e632226 0x257445188d9117e 0x412c2f78d0311de 0x2e6c7d591211efa))) (q (q (w 0x28662798f73226a 0x215c45a82610eb5 0x28662768a189a07 0x1c0c73583af1fc1) (w 0x1f946ca4e638e0e 0xacc165886e8fcb 0x3dce1238f189d07 0x1baa50cca191279)) (q (w 0x26a46704a8b9516 0x364a7d5c7191ec2 0x36c4145814b00c2 0x34318898d0dc2) (w 0x3eac27d84f91a9a 0x2cca6a6ceb91d7a 0x417c47d4fe18572 0x417e4a38899119e)))) (q (q (q (w 0x3ae436389411a9a 0x28647d584f31d7a 0x8344d44d4d9efa 0x448654184ad1b62) (w 0x44d616f8ac50e36 0x3df450c8fab1281 0x381e3088e06a287 0x2c7a8a5c80d13c1)) (q (w 0x24fc44c914d8c22 0x251c5b68865105e 0x428489a88e511f6 0x3df450c91431f56) (w 0x40047de50a19a9a 0xbc48904fbd92be 0x417c890cac50e36 0x3eac6a690a11f7a))) (q (q (w 0x2c626a6cf7d1432 0x17bc8944b199f5e 0x35367be8d4d1f7b 0x2a0e38d90db1505) (w 0x24fa6a6cd4d1279 0x85444c88b518fa 0x35366a68930a143 0x243486dc5231251)) (q (w 0x3df48438d4ca26b 0x2246dd4d4d89e6 0x341c10686e88113 0x2c62843c5671352) (w 0x1c3438386e7076a 0x44fc16f8ddca287 0x450c8438a992242 0x2e1c3838e65099a)))))))))) (q (q (q (q (q (q (w 0x35343868fab1d7a 0x44fa6eeca191efa 0x341c6ee8a831716 0x13348a18567210e) (w 0x2e1c7d58ebd1cca 0x28647be870d0e0e 0x3f6c3664a839a9a 0x39f408884fb00da)) (q (w 0x44042b48ea90762 0x17a456489bf0036 0x2e1c38687070472 0x2a0c50c8f7d1a9a) (w 0x5c7ea84609593 0x131c8a186cd05fa 0x2b3c62f8e65099a 0x3df43868707170e))) (q (q (w 0x2b242f98d4d1432 0x2e2e33e8ea8959f 0x317e4448b1f1155 0x24b26eec6111171) (w 0x22c447b88951eae 0x3f6e63e888e9fab 0x450c27c900508c1 0x398c73284cd098e)) (q (w 0xebc63789db002e 0x1c3456485f30e0e 0x353450c8f7d170e 0x240464e8fc69cc7) (w 0x227c475894b1176 0x6ac4e38b36993b 0x223c2d1817d02be 0x57c78c49c7918a)))) (q (q (q (w 0x271c44c8fc7848e 0x3e8c52d9052938f 0x363c64e8b9b138e 0x3f147b988dc938f) (w 0x363c00789c7111a 0x110c802832708c2 0x15a427c84e71912 0x2e6c1ba86430ace)) (q (w 0x32743838ea3227e 0x398c5c385f309e6 0xabc5418ac9159e 0x28646a6870d0d9a) (w 0x18042a8400f9efa 0x3c3868b870dce 0x2e1c11c83b1022e 0x1c34731913f0e0e))) (q (q (w 0x3df46a68ac9159e 0x13b47be8fbd1432 0x24342d18cc6801f 0xbc436849c791ca) (w 0x3c3684a19801e 0x24fc86488ce9507 0x2b264a388b51132 0x23ec49f8e8f119d)) (q (w 0x1b3a567c9471132 0xbfc3674cc7801e 0x363e16f86ce9a9b 0x398e02180e300d5) (w 0x2a0a50cc71f1431 0xe147114a838e3e 0x22644678ecd106e 0x25144728947116a))))) (q (q (q (q (w 0x2a0c15782fb05ca 0x44ac5d44a199432 0x2a0e27d84f91b26 0x309a5d4c20b0051) (w 0x309e13388350f5e 0x21ea5d9cbb303e9 0xb7c17b88cf184e 0x364e3ad81f4984f)) (q (w 0xde461388b5042a 0x251c47d89290b46 0x286449e894511ca 0x3e1c2798cc7055e) (w 0x99c5d28b989433 0x286400786aa984f 0x23dc29388729c47 0x388c8a3893c9d1f))) (q (q (w 0x33f667e89409ee7 0xbd416f8e2311ca 0x251449e8f73198e 0x1b4638a86d0998f) (w 0x22bc49188451125 0x286471b8cc69c47 0xad44394a19801e 0xaec57c4cc78562)) (q (w 0xb7c3654af984ce 0x3e8e86889269ee7 0x182a7decea30e15 0x21b26c1d0211b06) (w 0x26aa7e2ccc70576 0x1b224d5c055056a 0x286400790218e1a 0x432638c86c89433)))) (q (q (q (w 0x3e0a564cac91279 0x128431e50d189e6 0x437e86f88faa203 0x437a89fcb8f1069) (w 0x353449850df84c2 0x286650c800f1f06 0x3c50c8a971f05 0x19cc8204a1989e6)) (q (w 0x450e38582a70cea 0x752821cac12085 0xbe472e51478076 0x31461078c509cbb) (w 0x304a1fbc3f71b09 0x1b0c673451b8a36 0x1c2638b87089827 0x3f1231bc71d0c6d))) (q (q (w 0xc146174ce7877a 0x361612890c4985f 0x40227e2c67f21ed 0xe4c8415009804e) (w 0x343e1378d0ea107 0x2f3276bc0271dad 0xbc6b746e58dca 0x89e1c98226979b)) (q (w 0x33263bcc5118ed 0xac43f24d6f9dce 0x3b9e1628fc68fcb 0x18347d684a11d6d) (w 0x29842ed80350462 0x35ec53387030b2e 0x6c2862c67721e2 0xd7476341b186a6)))))) (q (q (q (q (q (w 0x1b963728c1686bb 0x2225e6c11f1799 0x13cc5414089800e 0x26ae12f89aa9507) (w 0x3b9a6b7c0071add 0x5844f04ec78652 0x28644b54ee78c42 0x12fc25a8696a1e3)) (q (w 0x98456090fc896b 0x22642f586b48d2f 0x3de4401822b0c1e 0x21443d088fb006a) (w 0x199c3828261157e 0x1a5c2c885930e26 0x23ec3b289468d2f 0x1a5c3ad88630d6b))) (q (q (w 0x1a5e472857904c2 0x261a87bc4a709cd 0x98455f894110a2 0x1a5e472869711f6) (w 0x43228a7cf0d2095 0x9bc4a280f90bd6 0x23948788697229e 0x296e52d8802a29f)) (q (w 0x44c28a8c2c710dd 0x32761378c9d1836 0x4152898cc1b2269 0xdd430887050cfe) (w 0xd44458ec71ae6 0x2262763c32904c2 0x32748988ec70ff2 0x327619489450e1a)))) (q (q (q (w 0x4524763c70d18dd 0x327647d826f193a 0x1fe444a8c1b2095 0x232a82ac3290e1a) (w 0x23dc386905518de 0x3e0c64e892f1266 0x247434b85910b26 0x437a34bd0f1229e)) (q (w 0x32764a389410c9a 0x168408e81131831 0x415600a85ef188e 0x1a5c64e50dfa096) (w 0x28945cc4697a29e 0x1a5c4724a259006 0x327638991088d2f 0x412c884c2fd1a79))) (q (q (w 0xe7c73351319f06 0x452667a8f829ccf 0x3e0c13790df01f1 0x43c434b88e52292) (w 0x168c49e4697927a 0x246234bc69721e3 0x218429188f30eca 0xbec5e45149906a)) (q (w 0x1a5e34b896aa29f 0x271a8a9d11f0d9d 0xeb464e49c79e1a 0x13944e3803522ab) (w 0x28642c98591116a 0x44e443149c78e26 0x2eee2bc89471776 0x22d45dd82df22a5))))) (q (q (q (q (w 0x22d24e3ca19138e 0x412c67e8bbb9482 0x187487d4cfd928a 0xeb466a8f1ca273) (w 0x164445a82df006a 0x271c67e8a190b26 0x243417a8bc899ab 0x3af41338523212a)) (q (w 0x24a445a88cf1282 0xb7c54c8a829793 0x33543868bc9116a 0x41548a44a83938e) (w 0x15e44678f8304ce 0x1a5c50c891d1506 0x3b341338fe09793 0x251c47d88cf1132))) (q (q (w 0x2a0c50c85791792 0x3e0a5e4c697123a 0x1ec45cc889521be 0x23dc4658ecf10c6) (w 0x28642bc8bc9126a 0x1a5c48e89c71506 0x23ec1bc8e209793 0x22d42b18173128e)) (q (w 0x16745d589410af2 0x2f244e38a831432 0x24f44728697123a 0x3e0a2cec93d0b46) (w 0x447c4fa49c7a212 0x44844a28ff121a6 0x167434b893d116a 0x1a5e54587d08b3b)))) (q (q (w 0x68a2cec59d12d5 0x8a60e681c90452 0x1c1a50cc26718b5 0x2a0e38990710ae6) (w 0x2a0a545c25f1d09 0x41c438986b91daa 0x364a541c59d0d73 0x2eae12f837f0562)) (w 0x149c43d82eb22a5 0xdd4321863a9793 0x62dc6f70de6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,92367500042293),(2,224854557343762),(7,1049465171914481850),(16,224855228514332),(22,222656339492894),(28,139652608204895),(31,15827531609519291531283),(41,93091900048575592447320089),(52,810737553594581141),(58,93696436745360302324047897),(60,11437373174605322559519),(68,8486470648993630453907),(70,968373986047230103),(79,855784545655660693),(89,27505866598602031528951835),(100,71335220530913798463791306),(106,7017946483096804039786753329315858),(107,11806208975238511067165),(108,53175285961242823747539360430483111965),(116,101167217778845),(124,139650057699387),(125,210015244001311),(126,9335174024611331842232),(130,37480500743609352773345321),(131,115463853326510728799469599),(133,129660762420795607546544150),(135,616558824954601489610138919048),(148,193141618117375920195154198553),(149,2877899259225504448536),(155,60755606814114671471345814),(158,195720317820963),(163,10994736877532027912235),(164,1342132618984276011),(168,1058448727910678691),(170,7220805239338911248834310493773852),(171,881445952768691939758376714258),(187,1612349146650714147),(191,88255385108873683681992741),(194,14462706750640181534754),(211,6490680577825688097965428208623653),(214,89463204128345290686382105),(216,869297544702107805),(220,1049443179064270998),(223,7674750865952830988453),(224,127008559980710),(234,6369414459848786694579663816376346),(239,1058459173606678686),(242,1040435979876753583),(247,869295345141883030),(250,126941897095516477280682037),(253,128452353101016640017219620),(266,12483723315),(267,112163139592373),(271,1720571878760570927),(274,130870278536229392593797158),(275,9445602263834016809135),(276,574473698252265855907775398024),(289,96718677547956825762406441),(294,6166585413865649138679527527186440),(302,1080969476504428716),(330,124834799207891880714362903),(336,6752323574330410852500),(388,17047396447),(392,5152182703909684722291474061361210),(396,8707921659766699942043),(407,6288116494234483464275679225823288),(408,131949919068267),(410,13909417057456738754619),(430,106115020071065),(437,1135012671898730676),(438,14228742341),(440,76775645045663053291045066),(451,1720444884227678255),(454,960664442732669702551944470537),(455,37783101291020471216021545),(460,113262651236535),(473,1144019871287689398),(474,131957302050973),(479,122608164495519),(484,15385070979222629425188),(487,9445854489602808078513),(503,229252805451826),(505,15827747808692906000451),(506,128107333345477),(507,119860593516741),(516,69827377897575),(523,990909029701714068),(526,128107333427397),(533,1558297154224234522),(541,1071983719337189542),(544,1148557009912471767),(547,27984830499),(549,208915598319661),(553,1135019818925662394),(554,71334740848004541286244489),(555,119860995530845),(557,93096586134132991183880316),(568,27203708975719462916603922),(577,70730351792736862132076698),(581,8855482102657811251336),(584,114852565035841494197010497),(602,13577312604388126744624),(603,210015244394575),(605,13208364209366475989071),(606,1148539963388158127),(623,77380144857966262764544176),(626,1153058409979224233),(638,119861130461347),(640,3136257270044453732370),(653,14966522007),(655,1148544913539522743),(675,1139539913173852323),(688,1711436583582212125),(689,1121500773102297254),(695,138553297944788),(697,1148531167496462510),(699,138553297895597),(706,1720444883556819023),(707,14093884489945752018975),(708,3505286745255513014302),(709,869298094457921700),(716,139652943790294),(718,1035948325181489338),(726,1612349146650951747),(727,136905372786872),(728,34154552760098472675680297),(730,229255489667109),(739,13208440770560141221967),(764,954873085051215936),(765,90069069184355891866329122),(780,195720251088973),(781,195720250826797),(785,8560329699376322068646),(786,13577366650333440778285),(794,140204444623017),(795,1139543211641413805),(796,138554573168874),(797,1071985916682657955),(799,138554371817629),(817,945824577541351404649922805790),(824,1085495069048692899),(834,112161730027669),(835,1603407919570575428),(843,9445881522748665856181),(853,140204444623080),(858,1720514708517929019),(860,1148554810352165051),(862,9445818463007429746864),(864,28991832114),(872,1148554809747972280),(873,1121528813937238169),(882,9335174019113236807867),(900,1148550411030372527),(916,213859441066002),(917,13134644792563941941321),(918,216058464321554),(919,26374594578),(920,218257487577106),(921,220457182003228),(922,224855362748446),(923,4612194985665668808784),(924,572015983461122086),(925,196271349284926),(926,3547457),(927,28253265955),(930,3252489),(931,3285257),(932,213310356422684),(933,167680623869980),(934,217708402933788),(935,220457316237342),(936,222656205258780),(937,28454961202),(938,213860246470686),(939,1148521271623344298),(940,217708537167902),(941,28253634610),(942,3137883),(943,1391674414445535273),(944,3547451),(946,1720444882952659003),(948,3252503),(949,13134590733973505613865),(950,3219739),(953,3383643),(954,210472778704296257388619726869),(955,7017946483097062294205434597572642),(957,3219749),(958,3252517),(959,117660160811189),(960,3350821),(961,1121527164602753222),(962,3252519),(963,2548009),(964,2924841),(965,3449129),(966,3481897),(967,3547433),(968,6490965342422546231178928872407093),(969,3219755),(971,3416379),(972,3416411),(974,3285297),(977,20737630264),(978,3449141),(981,3547445),(982,2924855),(984,3449143),(986,3547447),(987,3383611),(988,3219787),(990,131954281685163),(992,37479504601416623416770588),(994,1044962121572991145),(995,1139516821147672730),(996,96718677547953526690521113),(1000,1148557009375559900),(1001,107605171330660042675683368),(1002,1603340847884378153),(1004,11363640238757300838436),(1007,96718751551107552183230505),(1009,3187019),(1010,19647332235249081842532390),(1011,1914091971288031279),(1017,3449173),(1018,1121527164602867913),(1019,3449175),(1020,34155954726159423440871465),(1021,130857655943341),(1023,96718677764131257345040425),(1024,208915598368813),(1025,1387144423317872681),(1026,128651384184935),(1027,136904701452472),(1029,544994935116857380),(1030,3449189),(1031,4058770141606545367113),(1033,3023207),(1035,1896075923175522342),(1036,3481959),(1038,3383659),(1039,3416427),(1041,3481963),(1042,828761848514101396),(1043,563012082405703748),(1044,107605761626473150496022564),(1047,3481969),(1048,959367887847751827),(1049,29620748841097194157408264),(1050,27985199154),(1051,11363757331797856657449),(1052,9187311813598091051032),(1053,9298240007917838893258),(1054,27985240114),(1057,563016481458847800),(1058,4612194957624632320041),(1062,7932973756138441334953),(1063,1245305),(1065,1080981572541161584),(1066,762626076966171254961583095862),(1070,3137905),(1071,819747501359243321),(1162,1117010368755073144),(1176,139650460450984),(1203,14362288213),(1204,14363033721),(1205,16644751572),(1206,14362935417),(1207,6715371514092491055158),(1208,864791195288543289),(1209,855787295844180133),(1210,1761442),(1211,66527030607922),(1212,544989435344117810),(1213,3121509),(1214,435613608105202313630284802313653013930037),(1215,215509513912350),(1216,31133049908326391303356434),(1217,14228717637),(1218,1711436585125814325),(1219,1711436585461358645),(1220,1720444884026351671),(1221,869299194237984922),(1222,139104127639708),(1223,185272944148510),(1224,3383607),(1225,3088695),(1226,15532644931812305838116),(1227,2804202360970796040210),(1228,210472778704296257388619669522),(1229,1062978719374139562),(1230,229255355883570),(1231,1612417324895051814),(1232,216059135492124),(1233,11585118262331840045098),(1234,1071985916615409820),(1235,1139541013624758459),(1236,139103053766828),(1237,26297272802366881110859801),(1238,93695551328666912121307177),(1239,93694961032856553415655449),(1240,3481957),(1241,59380205125682),(1242,1148548761293119647),(1243,31133455732202860324511785),(1244,98966247743509),(1245,4464382312605236477972),(1246,3088741),(1247,1148557009375445199),(1248,140201558532283),(1249,140754468577483),(1250,1148540514956066990),(1251,9187564033879525892289),(1252,128658296414319),(1253,1148554810352320734),(1254,16040845503),(1255,3121515),(1256,1630371791967707210),(1257,132507192058014),(1258,1121523314097201315),(1259,1630365194897940522),(1260,1071985917487964323),(1261,131404995747998),(1262,1040432131384615062),(1263,9298217480572712231082),(1264,195720318345252),(1265,1603335349118509092),(1266,3383655),(1267,4612100382032457539620),(1268,1121523315238314150),(1269,1153060608667033781),(1270,1148557009039663285),(1271,1121496924677259414),(1272,1558366973414039626),(1273,1040449724912836774),(1274,1121528813937238197),(1275,197370860912702),(1276,229259248156740),(1277,140754200043703),(1278,1148557009039884481),(1279,32039412254177979615510556),(1280,1153058409375342775),(1281,1139547610493231287),(1282,195719982514212),(1283,4464621033075992297528),(1284,544996034964029478),(1285,3383679),(1286,4686017992406457630776),(1287,2924853),(1288,136904768397481),(1289,139104932602040),(1290,4464364296557258113044),(1291,139101912703165),(1292,572011035054530615),(1293,209465488818238),(1294,77380144655277889508679840),(1295,1148524020133961878),(1296,4058747620859629346866),(1297,1148524020402397338),(1298,3800322045599231156265),(1299,3416445),(1300,139104395894977),(1301,1153061708514517182),(1302,1153058409308233897),(1303,20737441842),(1304,1711473424000327772),(1305,1121500773102297238),(1306,4464607520627506995241),(1307,1139515171880214682),(1308,413832544966538669154628069132443368849432),(1309,1603350194404778020),(1310,16644751512),(1311,210015244378174),(1312,136902688022697),(1313,25569468472),(1314,544992184458739750),(1315,572023680512278584),(1316,572023680512016440),(1317,3449209),(1318,7859249836836194402440),(1319,140754200436937),(1320,139104396091548),(1321,3416421),(1322,3416373),(1323,140754200043701),(1324,8560329686730864517286),(1325,1445691218473689129),(1326,140754199961781),(1327,140754200436967),(1328,113262516822174),(1329,1071984270166909129),(1330,1153061707843354831),(1331,1153061707843297487),(1332,15347983836291233349664),(1333,1148521271623344282),(1334,1071984270166646953),(1335,869297544769233046),(1336,1612358493171146790),(1337,196819494158374),(1338,196819964190790),(1339,1612358493171146822),(1340,3121461),(1341,37782326356631489928790036),(1342,9371950397727291424935),(1343,138554573144173),(1344,1720444883556876367),(1345,77078208564475285976301780),(1346,208915598811228),(1347,11585118262331840045082),(1348,869297544567750809),(1349,4612172461069388144693),(1350,1711436585461309493),(1351,1711436585461358651),(1352,13208904694648879726679),(1353,13208377722364716834889),(1354,77682855991273379860054185),(1355,136904768397465),(1356,140754199945369),(1357,1720444882952658999),(1358,1603340847884443689),(1359,1148554810352296158),(1360,3137917),(1361,4686036005156035461182),(1362,17181909049),(1363,1085495069049020623),(1364,14093884488297558319159),(1365,1040432681274597526),(1366,130857387474983),(1367,999917328669417622),(1368,828762948092846230),(1369,70124486727690471777525896),(1370,23958855736),(1371,1148550411634417830),(1372,8781695141206379839646),(1373,1139516820946329748),(1374,1153061707239137463),(1375,27716763698),(1376,25569280050),(1377,4612172461069388185650),(1378,1139547610761879745),(1379,1153060607526183069),(1380,9371999958213309399208),(1381,121510263562434),(1382,968387181864665239),(1383,9371999937322588373095),(1384,869299193969451174),(1385,70126220762173494508462216),(1386,1139543212782493909),(1387,1153060609002741948),(1388,32342123319906909152313362),(1389,93090424349585941761245209),(1390,1711436584052072501),(1391,208915598762076),(1392,108205133487174328852996194),(1393,11806208973589176557600),(1394,11363460092572981239833),(1395,11437260579666835972118),(1396,107603696185707707914534980),(1397,195728774144068),(1398,230905965559870),(1399,38387453335714659312222246),(1400,38387453349225458194333734),(1401,208915598762044),(1402,13208332681418425950249),(1403,139102986403949),(1404,11437373174605591011353),(1405,1603350193397932105),(1406,1612358492768493606),(1407,1121499673590669476),(1408,1607853793696514108),(1409,1720444884228071486),(1410,11437274092115052650518),(1411,1035896640953155644),(1412,1612358492768493638),(1413,59380204978212),(1414,1148557009375559868),(1415,195720318378020),(1416,1044962120432017571),(1417,1071983718196240547),(1418,11437274092115052650534),(1419,140754602934383),(1420,67103500542403733286764700),(1421,1720444884228071518),(1422,11364045560524539576356),(1423,13577312605488510672937),(1424,8043627195683929669788),(1425,1121523314298724505),(1426,89464679908407982143356936),(1427,11363464596172608708628),(1428,1612349146650828835),(1429,881506398875245757379910189092),(1430,255041340459950029028301619241),(1431,3449191),(1432,3137895),(1433,38386863053415099488682022),(1434,4058747620857481674793),(1435,13208364209366475661353),(1436,1720444884228038750),(1437,959370086870974611),(1438,140754467790909),(1439,1558330689530331227),(1440,11363487116369903132708),(1441,1612350796187099206),(1442,11363464596172608782377),(1443,9187446923243293974664),(1444,77682855991273380330143927),(1445,563016480049299512),(1446,563016481123303480),(1447,4464553455988146249764),(1448,210564866080828),(1449,7859141737248246145160),(1450,563012083210747952),(1451,14056689230934203318308),(1452,3121511),(1453,108208232837426736717086790),(1454,206716306726965),(1455,1711436584052023349),(1456,4612231004564197146677),(1457,563010433741979690),(1458,1711436585461702748),(1459,1148557008100139191),(1460,1603343596931948585),(1461,1612349146651091017),(1462,1720444884026400827),(1463,9482495753630502002852),(1464,1071984270166532259),(1465,4685981958111276613694),(1466,76471605598141849628164254),(1467,1148557009375518942),(1468,1657393389933281360),(1469,38388006873149807222235158),(1470,136905372475573),(1471,136905372786881),(1472,140204444229816),(1473,1153061708111864030),(1474,13577312604387119996969),(1475,1148557009912447198),(1476,11363464597822077575204),(1477,1148549312391143607),(1478,32644797429120939409686569),(1479,15705358435),(1480,1153061706769350815),(1481,9445881501855595815086),(1482,9445881516149851144379),(1483,486447589332951090),(1484,11437445232199628939305),(1485,102266796671027),(1486,140203236450487),(1487,114856808354493030586097756),(1488,1153061708514156719),(1489,140204444623079),(1490,20871659570),(1491,106115154305177),(1492,112162870960284),(1493,4686035998556079710261),(1494,923343489412317364),(1495,139103053717676),(1496,544968543952085028),(1497,2576175524320915724159657292742676),(1498,1720444882482872351),(1499,1720444882482815007),(1500,1040435979809480854),(1501,136902687924276),(1502,14094177265709348806766),(1503,11585127268431583174682),(1504,1040435979876753577),(1505,1603343596932210761),(1506,4612194985665668546608),(1507,196819964190758),(1508,75264524565541074900803669),(1509,905332385880088645),(1510,1053964920901877919),(1511,136902688047273),(1512,1058450378654703779),(1513,1720444883825385566),(1514,229256563884092),(1515,210564866211900),(1516,7416419872882147139734),(1517,855787295844130979),(1518,1049456375150223529),(1519,1053958868621434964),(1520,1153060608667033787),(1521,1058450378654703791),(1522,1153058409308160169),(1523,136905372475561),(1524,1711436585461702716),(1525,1139539913106489500),(1526,11437481256048577101871),(1527,1067481766225600674),(1528,1139539911093215405),(1529,132507057873052),(1530,76473229060259465408258235),(1531,995399983871516829),(1532,9445602264933326889115),(1533,3088747),(1534,15532428756830967447588),(1535,7416419872882147139732),(1536,767598994579597709721581092926),(1537,136904701313193),(1538,1062978720179642575),(1539,77378373745326615895974041),(1540,38387564232380471656824873),(1541,1071983719337287846),(1542,9298082356639026282652),(1543,9298154425228381888692),(1544,16644636824),(1545,117661167190137),(1546,1121502422638174372),(1547,1139547610761666747),(1548,9187383865151929393302),(1549,1153058407294771353),(1550,7600900822769125843102),(1551,1720444882952609847),(1552,1711499815500619836),(1553,13135135721761327120452),(1554,14094177265709348806750),(1555,3800470667685737717801),(1556,1121513969188085945),(1557,13355951675504417628234),(1558,1144042956669296749),(1559,1144019870682701883),(1560,1085498367583789254),(1561,1058468521871622306),(1562,1085498367852232860),(1563,8892402629444485013660),(1564,1071983718196175011),(1565,131403384914083),(1566,122606352302232),(1567,1053942376752324662),(1568,959372835851509917),(1569,109411956125732189210689578),(1570,96718677547955176495046704),(1571,1044957722989633672),(1572,140202699579566),(1573,11437260581316170539046),(1574,139652608213087),(1575,864790095776915513),(1576,15906611389),(1577,11437553315291949621270),(1578,126458065084500),(1579,495452587550982185),(1580,25703497778),(1581,14094370921041806483550),(1582,140754200043673),(1583,911181903994965917928767979572),(1584,421968579764885573702909716409178833223698),(1585,1153060608600146113),(1586,1153060608600088769),(1587,4685968444563615342645),(1588,136905372803174),(1589,140754200355017),(1590,6936804533563641110676),(1591,140754199961753),(1592,3800322045599096913961),(1593,1153058406085951512),(1594,1153058409979633848),(1595,626469296887661860891198423209),(1596,206716306628649),(1597,38386272807148185243189276),(1598,508965585322131497),(1599,7084378473507591471240),(1600,1445725306756800571),(1601,14228717655),(1602,995415378645057725),(1603,314474552268048828302413512757),(1604,1153060608599883932),(1605,13208440772759499759657),(1606,11363487112521276825641),(1607,11363460092572981370921),(1608,968378385838825625),(1609,1607854893543809118),(1610,1144031966519296126),(1611,1693459025088544889),(1612,1603340845535633449),(1613,13171227499348166475796),(1614,1148554810351927471),(1615,139652339769439),(1616,131956831412335),(1617,1032513932520806920036964327474),(1618,572019282264440900),(1619,1085498367583903945),(1620,1085496718383702214),(1621,1085496718316462281),(1622,623996741687014832859635843196),(1623,195726291075108),(1624,76473450488743443375235225),(1625,1657421977235587152),(1626,11363577187812761837597),(1627,1603340846676647972),(1628,886454532439454422123831173156),(1629,1040449724778659998),(1630,9371810782839703584831),(1631,102266125508775),(1632,131957100691567),(1633,131957099847791),(1634,8855473082259450224692),(1635,864774695164502069),(1636,196271215050812),(1637,14056689230934203318292),(1638,563012082740985892),(1639,7748766872050261587590893558546460),(1640,1135024762163732553),(1641,1153058397630144553),(1643,8744621485983115149468),(1644,1715923141249425482),(1645,1878052727767515162),(1646,136905372541112),(1647,1153058409979240617),(1648,1153060609002799285),(1649,3121463),(1650,846777897163497635),(1651,810731500172943415),(1652,1085496718383702182),(1653,1720444883556851791),(1654,8560194582591139291289),(1655,11363464596172608577555),(1656,13171484235866900537385),(1657,100065961246871),(1658,140204444229785),(1659,4685981960308554997801),(1660,15532721519394854182953),(1661,8744810636617775857818),(1663,104466155413658),(1664,995398884292640925),(1665,209469045489723),(1666,1035945575865442501),(1667,139101912670389),(1668,8560325195776761823368),(1669,959370087072440473),(1670,1121513417821560985),(1671,69822948220969),(1672,140204713124024),(1673,3136257265096450080786),(1674,1148554809076883643),(1675,75264229494198190269325506),(1676,7084378472408079827080),(1677,34156139193601260115107881),(1678,140754199847065),(1679,26106159122),(1680,544994935116832809),(1681,93696436785893249061896230),(1682,1062978720179380399),(1683,115463853326510728799469615),(1684,1148547113099509926),(1685,1080995314088116392),(1686,4169446102447027535913),(1687,869299194237984938),(1688,1139516821349032106),(1689,66527634587698),(1690,13245014476742516326422),(1691,229256563843149),(1692,14021128846211247677481),(1693,616566079247609626062098907298),(1694,1121528811856863416),(1695,1076464777096978586),(1696,1891580569146892341),(1697,918840439003775129),(1698,20871700530),(1699,115759333264081156944863273),(1700,1148547110146531482),(1701,9372022455321329320094),(1702,136904768299161),(1703,1058450378587496602),(1704,77682892884760977926348992),(1705,139104932995303),(1706,1711436583985127484),(1707,1139513522209980564),(1708,229254751510547),(1709,229254751494163),(1710,1445724207110955067),(1711,37782916652445147639250992),(1712,1035932928931324066),(1713,968380035307593881),(1714,1148557009375445182),(1715,1720444882751512638),(1716,1153061708312830135),(1717,896282853212880934),(1718,1720444883825385534),(1719,9335034398176925941915),(1720,1720444882751307807),(1721,3984960626420970070057),(1722,11363487114170745593876),(1723,14093884491596361850967),(1724,208915598417965),(1725,1153061708111863998),(1726,9187325324954648723604),(1727,995415377235370130),(1728,121506840690840),(1729,1062978718233215141),(1730,7121258459103539544200),(1731,1720444884026613847),(1732,130305551278274),(1733,34155032438498081972142108),(1734,954864288220348568),(1735,136904768413877),(1736,8855491124149307170868),(1738,11437274093764252966950),(1739,8043739782374401204373),(1740,544997684500004920),(1741,11363685296194319745077),(1742,1148554809680863401),(1743,1153061708514205871),(1744,1148557008704118959),(1745,1153061707239137439),(1746,1071984270166581417),(1747,15532464787827211018276),(1748,1153060608600146101),(1749,1153060609002799291),(1750,136901614280841),(1751,136904701288617),(1752,1067465274222354596),(1753,112162871140533),(1754,918837140670292132),(1755,1062978718233223331),(1756,954870333856481429),(1757,8486331036854419472534),(1758,886441843551989962457528729658),(1759,1630365194897940554),(1760,1139515171880214698),(1761,77380144857966264442167465),(1762,70126184003807081819349128),(1763,64684320570944889677881480),(1764,70126220757666046120501384),(1765,57430913249739798144680103),(1766,29621892593281207156228121),(1767,37782916823580283876319273),(1768,1711436585461571669),(1769,195721459228708),(1770,986391685037899923),(1771,1004423126179078314),(1772,11806407135271785529389),(1773,1139543211641413813),(1774,1053941276435390516),(1775,131405465313438),(1776,1657386792527847503),(1777,13909408017268712341533),(1778,1711436585125814331),(1779,1720444883556638767),(1780,1040437629546848425),(1781,93090424327065744601022489),(1782,1720444884227645487),(1783,911225422852338103480599773232),(1784,563009331411722281),(1785,855786744746107034),(1786,5152207464826607339253062608076954),(1787,93696215424967663082061846),(1788,136904768413849),(1789,1769983379275210796),(1790,896301837887633380293108015195),(1791,8670956115124821655739),(1792,572023680512041015),(1793,1153060609002922204),(1794,15532653962653879164969),(1795,4685981960308353646633),(1796,4685968447310448222249),(1797,1747458785142210588),(1798,206716306726953),(1799,94569275646117),(1800,103366442524709),(1801,1878102211830980715),(1802,1121528813870047413),(1803,6641602579141110317219),(1804,1720444882952658975),(1805,11216124833512066236456),(1806,4686036005154961473596),(1807,136905372541121),(1809,594275298567006647295790243896),(1810,11437233557519181594646),(1811,7822248249101296885912),(1812,1148557007965921461),(1813,1153061708312879291),(1814,7859218298442515480729),(1815,855785096552456355),(1816,1071986469458370723),(1817,1139540462862295221),(1818,11476992165),(1819,140204444549313),(1820,11437553318590417379366),(1821,1711436585125765173),(1822,815244452293714068),(1823,959366237774971033),(1824,93090424327065194845323289),(1825,968374537346662553),(1826,1148520721666203814),(1827,119860593524939),(1828,89463204168877687332700185),(1829,11437553315291949621286),(1830,1878059875398279223),(1831,1148524020133961894),(1832,1153060607593291963),(1833,8486367065097252626491),(1834,1044948926493917320),(1835,139649251500085),(1836,98967321829435),(1837,70125113957525223174881433),(1838,70125113998057619821199513),(1839,1139541563380416668),(1840,8560244123836442230920),(1841,116558635663509),(1842,8855513644349823500479),(1843,1153061708111552687),(1844,1153061708111732943),(1845,1153061708111470767),(1846,1076482920313839767),(1847,5050889501158213557734320394002586),(1848,855785096552505513),(1849,508965588677738546),(1850,16107839691),(1851,8560118005452542083121),(1852,195720318345284),(1853,1878133001713328188),(1854,7084410014100092207255),(1855,819747495520706613),(1856,837761893560393765),(1857,819738698890780713),(1858,563009333626634290),(1859,1062978718233108643),(1860,13208440772759500021833),(1861,71032472540147332377280711),(1862,616566079173746092972782928038),(1863,963875883574796352),(1864,4686035996358868475963),(1865,4686036004055584088123),(1866,4685968444563615367218),(1867,810731501515251764),(1868,1860056472474886203),(1869,70126220762172394527023240),(1870,896326019355865019238262333538),(1871,864788446912536744),(1872,873787398823288983),(1873,932350688801276086),(1874,1153061708514443471),(1875,96718677764131257546375213),(1876,140201558532279),(1877,72845197051658138817970329),(1878,8080592741425252499626),(1879,1148544913472209071),(1880,963877533245440151),(1881,13171484235866833428521),(1882,1121527164602491046),(1883,119860459299015),(1884,1139547610694770881),(1885,9445872505651323117724),(1887,4503224827778176744075024575692946),(1888,210563859537958),(1889,4685968447312394436646),(1890,9187518994583979081924),(1891,1148557009911996569),(1892,1067454278904684692),(1893,9298154414233064259749),(1894,126456052383783),(1895,945862965659049147835735859294),(1896,77380661222659848177696918),(1897,7971749568271332106519407185068050),(1899,1153060604975882388),(1900,544989435344150581),(1901,7859141737248313286809),(1902,7158165462447887122578),(1903,959367887847760020),(1904,9408884439712907468966),(1905,1085494517682479270),(1906,8154442768665032343698),(1907,1603343596663513133),(1908,11437553318590417281059),(1909,7896071247043240837177),(1910,869297544769233062),(1911,1148544912465576102),(1912,1744982),(1913,120960574455877),(1914,120960574849045),(1915,264946674347497482404600463388),(1916,139101912670395),(1917,112163139592379),(1918,65893504672012992762839186),(1919,1153061707843092655),(1920,1139510223138218132),(1921,777476521143998996752282116146),(1922,828761848581218365),(1923,1139547610694721729),(1924,37783101309035419548426281),(1925,1153060608667197621),(1926,140204444623049),(1927,1153060609002741941),(1928,864791194214801465),(1929,136904768413865),(1930,136902688039081),(1931,136901614297225),(1932,160950945671164982053787009060),(1933,14698430626),(1934,1794210),(1935,1071985917487956135),(1936,9445881516147971907742),(1937,1148548761762881719),(1938,140203773452446),(1939,1148544910922014895),(1940,963885232645791938),(1941,1080961229026295973),(1942,8781695141206379913374),(1943,92370051023005),(1944,524942193923181557990164701330),(1945,1148547112495603902),(1946,1148549312122904759),(1947,37783101322573157069447209),(1948,1040435979809628329),(1949,1040449724174753942),(1950,22971509232241996432949276),(1951,633898146676441610717519790248),(1952,131407411994782),(1953,1558357077809397851),(1954,70126220802706441380372646),(1955,869298094726373530),(1956,1085494517078212766),(1957,113262516986039),(1958,116561655562361),(1959,58337459986447837324140680),(1960,1148531167496429742),(1961,7932969250889076621465),(1962,14429733010),(1963,4169459615445604016169),(1964,860287595661549730),(1965,9408897951063156121801),(1966,1148547113099706558),(1967,4612231016109069238325),(1968,1153060609002479789),(1969,633901772826652601057090658480),(1970,72846303896839356083912840),(1971,2974055),(1972,10920765254751643549704),(1973,117659959255191),(1974,9371810785588482990238),(1975,102815747006615),(1976,72846562340426815028764842),(1977,1153058409375260853),(1978,9335110967619680190651),(1979,76775645036653097337471014),(1980,1711473419906547765),(1981,986392784549527711),(1982,2031835),(1983,9372081033455854944440),(1984,10201260117),(1985,14363033752),(1986,139654084739197),(1987,139654890127590),(1988,64080005230591513344573586),(1989,9371900854832117121108),(1990,76776124715054914449670331),(1991,623996742056138889707432247420),(1992,74962256307203669542961260),(1993,8080601750274177351850),(1994,76776087758510867172016166),(1995,1121499673456353444),(1996,1121499673456353443),(1997,8633941017688607113279),(1998,959372836119945369),(1999,1612349146919657510),(2000,64079857652126527008161928),(2001,9372081028506172842068),(2002,7121267470700773654676),(2003,13208949749344904855720),(2004,16644751560),(2005,1139547611097424053),(2006,129758144225455),(2007,990912328102305951),(2008,1720507014486941758),(2009,14698168466),(2010,846776247090618516),(2011,13873095563299326509177),(2012,1053947874310463552),(2013,968380584794800279),(2014,77077802650524625250238646),(2015,140754199961769),(2016,959373385405841557),(2017,136905372475575),(2018,9408897930169482076306),(2019,279794096210731191758800437289),(2020,231459681370210),(2021,1616862092395864126),(2022,1148554259388391636),(2023,76775977100566077822804142),(2024,206716306726967),(2025,918837140468826260),(2026,579420623001267815917592363094),(2027,139104932602009),(2028,139104932602039),(2029,58034637956476552855593010),(2030,873797845123375250),(2031,76775497467182671778463902),(2033,864790092890742843),(2034,824258248618221716),(2035,1153061707239121071),(2036,824258248953856148),(2037,121508182917277),(2038,626461740473937834767331590290),(2039,76775645036632211583303848),(2040,140204444229813),(2041,113262516879511),(2042,16644792534),(2043,5152326321881675633140641840980141),(2044,1062978718233223341),(2045,100063678767157),(2046,959372836052836505),(2047,1121502422705283220),(2048,1080992568865448047),(2049,14020579443897663463516),(2050,1139532216458059970),(2051,13135135722857952739382),(2052,855786745685713044),(2053,7822257256847622438975),(2054,347129391146205195922565300431830515998866),(2055,8228211731660604350630),(2056,106663500767381),(2057,7084387493899240202298),(2058,1711466822836781115),(2059,9298240003516906070080),(2060,846777897163530409),(2061,1144046262788341919),(2062,114857103259166991992062011),(2063,55617081735402543207702664),(2064,140204713124072),(2065,71939609590682877617750162),(2066,229254751543351),(2067,7121150361716091158664),(2068,131406337794212),(2069,83568722632727),(2070,864793395117137981),(2071,9371810779537410564153),(2072,14094366441083625750655),(2073,5111781309110353309970863294971972),(2074,7084387463658375430199),(2075,106663500800151),(2076,1121499673590669460),(2077,1058450378587398298),(2078,13577366650333441122352),(2079,114856439176380337642848315),(2080,927842140230459543),(2081,58035302341014279319945266),(2082,4686036005154961498171),(2083,75263454537274165730443410),(2084,837753099413692474),(2085,14363033800),(2086,1148549312391266462),(2087,10201260105),(2088,14362542153),(2089,93095774477390448622878779),(2091,886420080894709274208111444020),(2092,14020088508102268690485),(2093,873798943896707223),(2094,231454446280772),(2095,9371810780639740698727),(2096,5050864751123136243077158024700050),(2097,508965585456373801),(2098,9187528014428355731650),(2099,9150548941394335334556),(2100,4169446102447027560489),(2101,15237262836703349227542),(2102,14094393464882962882654),(2103,1053959970750283861),(2104,1148554810351902895),(2105,9445818463006825767088),(2106,69823694150352510267965598),(2107,13422764117),(2108,14228717689),(2109,954862088324022309),(2110,138554169589859),(2111,8634040113377983004778),(2112,14057472925446804701252),(2113,9445854468161928601775),(2114,1080981572541415536),(2115,9445872497955748356261),(2116,9372026984762365960366),(2117,100063678767145),(2118,100066833408057),(2119,767592344971126034494074978376),(2120,208922913775708),(2121,7822239234750920949799),(2123,995415926924337325),(2124,9298023808193998921884),(2125,1139532216457994427),(2126,100067638714425),(2127,3137899),(2128,1053944579467051121),(2129,756688308402659385),(2130,968384434159239314),(2131,1603350194001715241),(2132,15052921508301967499330),(2133,93089686439286747301126164),(2134,1612358492499599401),(2135,9335110968720198451387),(2136,13208364209366475874383),(2137,732940295017623062850151153688),(2138,113262651236539),(2139,104465954168871),(2140,584378731015118026148848926885),(2141,8892389109850718036131),(2142,954868679018324032),(2143,14316384837781590286364),(2144,68726657818669),(2145,4612194981814492168239),(2146,1153061708111864023),(2147,846779546028302490),(2148,139104932995304),(2149,29621191630519404098658340),(2150,752167665607172152),(2151,1135039063399309484),(2152,14698578072),(2154,11437526295343385714710),(2155,1878069771338522677),(2156,76473229051235223052034201),(2157,14361993289),(2158,6973698017312745242760),(2160,55617340003330373889319048),(2161,14228070425),(2162,14228324473),(2163,107598382906339412232339474),(2164,9445872506752915439803),(2165,9445872506752915431611),(2166,873797844385079445),(2167,633902377990606257510164209823),(2168,1884259),(2169,14020390286112150356027),(2170,8781708631663558746258),(2171,131957301846222),(2172,15704498285),(2173,1711473419906547771),(2174,1711496514147663997),(2175,1153061708312797359),(2176,1080994218401947820),(2177,1711473423597674604),(2178,1148539963321016431),(2179,140203907358895),(2180,1121528811856863385),(2181,71637046152936537535758494),(2182,58337681405931763935813792),(2183,140201558548671),(2184,1148548761762652315),(2185,1148554809949536449),(2186,860288694569083016),(2187,76171108344352201986490524),(2188,76171182144862937220243660),(2189,36572404385815282674188308),(2190,1080995317913796767),(2191,1121528814004519124),(2192,1139547609620816053),(2193,1053959967663104073),(2194,616549756904145202179428147303),(2195,1616893433443491947),(2196,14698578120),(2197,106663836426386),(2198,756688306121023528),(2199,1153058408167383113),(2200,1121528812729434305),(2201,279807698323495988992821092393),(2202,14362935381),(2203,1144030867007455301),(2204,1711473419906588731),(2205,7158165462447820128407),(2206,15533239502632308359336),(2207,229263879749682),(2208,4612194957624565211177),(2209,77077913330979721121816729),(2210,7084387492799594766439),(2211,52178243255081260601996605983754985491),(2213,231454446247972),(2214,13577312605488443564073),(2215,1153058407294967977),(2216,6715299425711590654005),(2218,1148554810351870127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438909 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ec5d58bc9119d 0x2a0c4a3893d0b46 0x22d44a28929123a 0xa9c73782ac9507) (w 0x3be452886e89757 0x1c646d585670ad2 0x2a0e2ce8a831793 0x433a66ac25f0eb5)) (q (w 0x97c5604cfd8aee 0x250446789871b27 0x3c544844e218b46 0x39140b98a730846) (w 0x224c66a88c905d2 0x261c42b8b2f19f2 0x33e630e85a31236 0x11f433e89d91e39))) (q (q (w 0x3f1423f860c9cdf 0x248a23fc67f03c2 0x167448f88f519f2 0x3af62f78d4c99f3) (w 0x243444c8f151c41 0x18744068a9d0e56 0x215c7bc4e2191f6 0x24f44a0861d1c42)) (q (w 0x3c7267cca8319f2 0x3b560628e21a076 0x31e23f80c71a91 0x251223fc3ab1da9) (w 0x22d45418f8719f2 0x352660d8f8299f3 0x3de6373909b0dd1 0x109c212848708e1)))) (q (q (q (w 0x20ac5a18c2b0d2a 0x98c13289e5103a 0x2da463e880914a6 0x44d46a48899048e) (w 0x24a44a089c9127e 0x23ec48e870d127a 0x43ac3078a830a6e 0x33e42ce870d1ef2)) (q (w 0x33c454e4471916a 0x99419d8f18890f 0x1d5439480210706 0xfac20787d70fb6) (w 0x32e453b85c702ee 0x20343c58b2f0b76 0x187c12382c50b46 0x8632684870c42))) (q (q (w 0x233a207ca831281 0x1d6c12f86959e26 0x1a523ebc5ef0b46 0x1f5c4318fb106fe) (w 0x42aa34ad1350bde 0x101c3948749071a 0x1cfc50281af04ca 0x20343c587a50eb6)) (q (w 0xe360af82c50b46 0x161426d8381131d 0x218c34c85871f62 0x187c310838d105a) (w 0x1a5444c8247090e 0x11c44a3864d0a46 0x24f4207891d1506 0xe3645a88fb1252))))) (q (q (q (q (w 0x270401a85930e0d 0x164c1d58706881f 0x4c0ad81ae88e3 0x16b20adc7410e92) (w 0x33fc0f34425884a 0x16164098b1e890f 0x26348238ff72171 0x37047cc83230182)) (q (w 0x3e1c0f1800706aa 0x161e2ce838d1e3a 0xd22d6cfa3123d 0x161c73780c708fe) (w 0x7847b8447f8b3a 0x42ec6d945878cd6 0x19a401a80c50646 0x161e0f185871ee2))) (q (q (w 0x16741c6847f1e3a 0x36ec27c913a88ff 0x417c4a0469585be 0x381c44c473f927a) (w 0x1f5e4a0893f0e83 0x224a3edc94711f6 0x248c49389211c0e 0xdd43ed481391ea)) (q (w 0xb7c144814d1b82 0x16741aa8f9908fe 0x3e6439f8f1d071a 0x3c741c6859d06aa) (w 0x3754823473f9f0e 0xed44d490870406 0xd5438686e90dd6 0x2a0e1358730931f)))) (q (q (q (w 0x203c615ca411219 0x24f44a0893f0c8a 0xe3439f898f14fe 0x38ba65cc47f0b3a) (w 0x32e448e4cf1874e 0x1a561c686951973 0x3c8c36784c70191 0x36d42c884750a92)) (q (w 0x53c0a5900d064a 0x391434a80070016 0x263c31c82df074e 0x11fc2ce838d0e7e) (w 0x44cc44c40c99972 0x24f447d89c9119e 0x1cfc4c78a7f171e 0x32e423f859d071a))) (q (q (w 0xe32064c9410192 0x1a5606485eb1422 0x251c49f91251289 0x3eac23f893d05be) (w 0x24f21c6c38d0192 0x11fc1c6873f959e 0x3242ce86b90d2a 0xe3670988608193)) (q (w 0x3912064c0c91251 0x3ae47c3447f85ca 0x31c20746958192 0x167434a87151cde) (w 0x306c099440f8192 0x31dc48683e7072a 0x2474564852305f6 0x2b1c4d482091ec6)))))) (q (q (q (q (q (w 0x1c6c562834f1ca2 0x3e1c20780c90b3a 0x1a563728e508267 0x226235cc3970e2a) (w 0x203c1c7890d1a92 0x22d44a08945119e 0x1ae453f891d127a 0x16443218ddf08fe)) (q (w 0xe5c38390ef0e0a 0xc1420781330e2a 0x3b0a099c0c90b3a 0x44847c3440f86ea) (w 0x3caa23fc0c90266 0x1b4484183e1037a 0xbc423f8715072e 0x16740998c150692))) (q (q (w 0x44c406441338192 0x332c36d40c98266 0x32606489288267 0xdca0dec0871561) (w 0x17bc364447f841e 0x1b9610681708b3b 0x2352407c20b02e1 0x2b9a4c7c8d30c22)) (q (w 0x377445d4ab18562 0x1bbc2578ef89593 0x23547ab888a95cf 0x234e45388d3118a) (w 0x31de15882b91111 0x32e64a5914d1135 0x39c2584cfcb1611 0x1b8474e4ccb8746)))) (q (q (q (w 0x1ce447f4cf98c1e 0x32e44a44d4991fa 0x25747ab88a29973 0x37564ab88bf120a) (w 0x251449f90591169 0x24fa6eec8fb1282 0x24744a0890d1786 0x22d41948ada9cdf)) (q (w 0x239448e88fb10f6 0xa64629903495b7 0x218c3d28ada9ce3 0x118c25184e69d3b) (w 0x205c42b4ec388ca 0x3c4e87c86d8902f 0x24327b1c6171171 0x3de643d8f718a62))) (q (q (w 0x24727d1c53110f5 0x431c1914fab9ef2 0x35362f58d4c9f8b 0x23ec4678b991131) (w 0x6340e54fcb91ca 0x1a5638d86949fc3 0x72a7fbc71f1f0d 0x44f4431500d8346)) (q (w 0x190281ac94720da 0x1c1a82ac0250046 0x1b1c2335083872e 0x32627980c8a10f) (w 0x425612f82b10265 0x102643e84091101 0x17f2720c25f1c81 0x1e845a04f679ece))))) (q (q (q (q (w 0x26ae4d58886a137 0x3eca855c5f30d91 0x23027d9c4fb03ba 0x24d649a88db1356) (w 0x1b324d5cfb30649 0x2f5c37b50b98602 0x31442508550a177 0x2a8a18bcdb3062e)) (q (w 0x97c62c50c78c86 0x433e2d585fe98b3 0x2212869c47f0639 0xba466544098812) (w 0x17bc17f8e5a9997 0x437e67391509cb7 0x43ae2ea84d10bad 0x174a84bd0971351))) (q (q (w 0x174a877c4cd0992 0x2f02890c5d71bbe 0x18cc377512585d2 0x1bbc18c8550a263) (w 0xc667ba863108f6 0x3e0a747ce8f11e9 0x1a2c1168f759cb6 0x13e4006818b0baa)) (q (w 0x412c2f284fb0632 0x251a899d0970192 0x53c7bd43318662 0x1b927bdc5db2046) (w 0x40a42a78ae71b82 0x3dec34589ab1f66 0x13e421f8419001a 0xc6427d913309d2)))) (q (q (q (w 0x53c7c94ae78192 0x5c20cac5d5032a 0x40a418e83571b82 0x340ca868b1f66) (w 0xc6457385e309f2 0xc6689980c909f6 0xc62573ccc3128d 0x19ec01a4319a12e)) (q (w 0x3b5427c800d0c76 0x2ea27c9c4fb0192 0x3042a7831d095e 0x1a2c4d58fb32052) (w 0x32400684191ef6 0x3e4c31c84fb09f2 0x10fa274c4e90632 0x1a2a274c4e909f2))) (q (q (w 0x2ea62eb85d3046e 0x30418e82832131 0x1a2c81489ab1f66 0x2ea4219800d032a) (w 0x3e4c27485e30d96 0xc6427d87230192 0x3b5469280348507 0x152469f868a9dab)) (q (w 0x2ea4219800d032a 0x33f482585e31daa 0xc6427d80c90506 0x19e427c90f48507) (w 0x97c45a431989f6 0x234c1bf8aef1a7f 0x3d5c4524fb391f6 0x4266460909792b2))))))) (q (q (q (q (q (q (w 0x2ee415284cd20c1 0x3eca830c1971626 0x42bc67e4fb38c8e 0x91c3f250af980a) (w 0x23fc4a98f9b113a 0x3e6e30889408fcb 0x263e564898f0fca 0x263c4af9097120d)) (q (w 0x1f9445c498f9592 0x22ac67b88888fcb 0x16944d9825f1176 0x241a3f2c8d30fca) (w 0x263c3f2895f2132 0x234e39186c88fcb 0x106c25587e51c66 0x27541938ec50802))) (q (q (w 0x13e4006906117b6 0x43ac0b9843709f6 0x2ae426386790c86 0xcc018904b0bc6) (w 0x3e0a3f2c2830192 0x2b2c762495f9832 0x131c3f28f1d0016 0x412c2f184371572)) (q (w 0xa0c01980310192 0x1c6c728428389e6 0x263e17d8c028fcb 0x11540b882fb0395) (w 0x153c1a48efb0696 0x40a411989ab063a 0x6542e8868b045a 0x18e427485e31752)))) (q (q (q (w 0x32427c8f93001a 0xd2e14187e509f6 0x179477d8dcb0bb5 0x43bc23a84c91626) (w 0x174a22ac033099a 0x3bec25784c70986 0x420223ad0eb17b6 0xc9c1a48f131306)) (q (w 0x176a274c94514fe 0x26ae25784c70986 0x2f6c18e81d70052 0x106423a85e509d2) (w 0x22fa20cc7e50c72 0x257446c88a320c6 0x25748408f1292bb 0x30541938a7f127e))) (q (q (w 0x27548958bdb0802 0x10dc875847520c2 0x154406084190bc6 0x13e4006863908aa) (w 0x13ec3f2834b0632 0x28b218cc2830192 0x178c825434b8e36 0x1a5467e8ed48833)) (q (w 0x115618c80c90506 0x2ea423ac4332095 0x32427d800d0832 0x3dd40b8455188aa) (w 0x30ec119831d0692 0x10fc2e8868b045a 0x1a542bb8ba9032a 0x1a2a5d4c00b0192))))) (q (q (q (q (w 0x13a47bd831d0466 0x2ea42f285e3087e 0x13ec22a85510016 0xc6406482830d2a) (w 0x13a421b8ec488ab 0x2f6c0c58efb094a 0x15460058acb0d2a 0x178c2748549063d)) (q (w 0x3c742a890eb0bca 0x1a5418c8455215e 0xa0e27980c90506 0x24604881390241) (w 0xdcc2b18cdd05ee 0x9407984828273 0x53c2eb843f0272 0x31467f831f064a))) (q (q (w 0x19c40ca80350cca 0x3242ee8f1d0016 0x3afa09ccbc909f6 0x280436582fd07aa) (w 0x19c401a80c5063e 0x177409c871f1e3a 0x412a09cc4fb0192 0xcc33783199572)) (q (w 0x3242ee81390062 0x263209cc4f30506 0x78c37783230182 0x1bd2141cbf50a8e) (w 0x1f6a1eac5fd213e 0x3c7414183750316 0x1a2a22ac0c90272 0xe5422a45478472)))) (q (q (q (w 0xa0c2a385d514c2 0x115609c80c91e3a 0x421442f8fb31269 0x1b4054907f1d1e) (w 0x204c193835906aa 0x4440b9814f0646 0x176c1ca80c50236 0x178c00d843f2046)) (q (w 0xa0c2a384550bca 0x3c740058f4b09e6 0x4e41ba80c909f6 0x29844ed85d480db) (w 0xe544694283a242 0x4e403680c90506 0x11562f1912880db 0xc8a036c0c900da))) (q (q (w 0x26a477c855183ae 0x132458946cb8ace 0x106487547db899a 0xcc01883b9032e) (w 0x3c7406484f300da 0x152436548138272 0x234e78e88130fca 0x24d623e867913b1)) (q (w 0x191c37a8c591169 0x250449f88cf0b4a 0x2c8c7c149db928e 0x52c60a89da9597) (w 0x2ea6064893521d6 0x3ab42a785491355 0x5a40a5814d0646 0x18e427489db182a)))))) (q (q (q (q (q (w 0x2ea42f285e320ca 0x234c4098391126a 0xdd40648f1d0016 0x227a036c06d0272) (w 0x351c37a45498c22 0x233c44c8945116a 0x365445a454f91f6 0x215c3d888fb1027)) (q (w 0x234e4a286d9119e 0x204e47d8813119d 0xc8c1ca832711a5 0xa0c7a581730c1e) (w 0x24d42ea86070182 0x161c33281e3186e 0x3242ee813906ea 0x30678e806d1792))) (q (q (w 0x120c2c3c0251819 0x153c4a348d3981e 0x175421f864312be 0x234c191814f0bae) (w 0x314060800b06ea 0xe5427981110236 0x2f2406485dd0506 0x3c7409c8f4b00da)) (q (w 0x289c78989448a9f 0x251c37a895f90c2 0x53c19183271357 0x17742e985d70c86) (w 0x2ea617a8cdc93b7 0x411c0128feb0905 0x2fd60038323029a 0xc9c2ea86431355)))) (q (q (q (w 0x26ac2e886b69357 0xd4418b84e304b2 0x10fc5d48bf51b66 0x314279854f13b6) (w 0x4e41ba8283072a 0x3c74338800b1792 0x304064806d0bba 0x1c7c1e786ba8183)) (q (w 0x174c0cb8f290772 0x19bc55390eb1572 0x2c33880c10062 0x1b42ee81391e3a) (w 0x1a2c7bd406d8192 0x2c003802f072a 0x220429889128183 0x65c6fa41399246))) (q (q (w 0xcc0188f1d0a9a 0xc5e03680c90382 0xf3e11782330ba9 0xc922a7cbc31231) (w 0x10fc61c4487890e 0xc9414182390bc6 0x3dea440c03503ba 0x40ec34581951a2e)) (q (w 0x1534440802f023e 0x13ec78e800b09e6 0xc5e03680c9062e 0x26ae26784d30ba5) (w 0x25924afc95f0de5 0x190c4af895916c6 0x40ec0ca8327039e 0x31408f83bf064a))))) (q (q (q (q (w 0x26ac78e8671006a 0x32418b85dd1792 0x375a18bc06d0af2 0x26ac01a8283079e) (w 0xc8a338c06d0192 0x22040e0814f09d2 0x13ec279854d001a 0x19c42f285e309f2)) (q (w 0x13a618b806d0192 0x1b2c2678d3b1355 0xe4c2a280352112 0x13a434a87e50722) (w 0xe4e18b806d0192 0x1682274ce350645 0x13ec279800d126a 0x1b4064839309f2))) (q (q (w 0x47c06284868727 0x15160368393005e 0x2c0608d170329 0x151401780310d16) (w 0x47c2c783170192 0x1bca060c06d0726 0x3884060454596a2 0x1b41c980c5023e)) (q (w 0x1b6064831716fe 0x2802060c7b11561 0x129427343178e3e 0x174c21e83188727) (w 0xd4064806d0d02 0x15361d48eae8633 0xc62074c0e90269 0x1b4064854d08aa)))) (q (q (q (w 0x3421985d28633 0x164406480350d06 0x1634825806d0632 0x65222ac06d0632) (w 0x65601a89c10d06 0x3e0c2c7c2f7100d 0x65427d84548ce3 0x1b418c85910192)) (q (w 0x10fc3418c38832b 0x65222ac00b006a 0x32418c858d0832 0xbc243419580da) (w 0x412a18cc0c50756 0xd4c2b180910b1e 0xc9427988d3029e 0x1c3427d8319063e))) (q (q (w 0x3142388d151eba 0x65401885930756 0x1832048c0c900da 0x3cc441240c58cf6) (w 0xba452c8bc0832b 0x19e488c43198322 0x19ee33d8da488e3 0x1b2e38a85931b45)) (q (w 0xafc03b8d3515e9 0x2992440c42302fa 0x414c47348d38b22 0x25667e5893c926b) (w 0x23cc44788811189 0x257e47e887311ee 0x2be24d5c67d1381 0x239443d8ddd19c6)))))))) (q (q (q (q (q (q (q (w 0x1eba4edc929119e 0x21ec57c832d17aa 0x2d4649488cf11ca 0x24325d4c61d1281) (w 0xcf484a4bc98a56 0x2fd6162886a97ab 0x22fa606cd051d85 0x241445188ef0b62)) (q (w 0x303e5b488988b63 0x23ea67fc66d1395 0x31d2682c94516a2 0x1a047de4d158e26) (w 0xd440ff83229a2f 0x450445543519fa6 0x34d646e88c5111e 0x16c646c8c770b61))) (q (q (w 0x22f23afc75f1005 0xcf44dd48bd82be 0x255430b89609a8f 0x372e80a88e49b4b) (w 0x375e4678b1511f5 0x2954513900308b5 0xf7c0d9821088b7 0x83c88041b384a2)) (q (w 0x335e1da8cd68423 0x37764968b6b1221 0x37d6129816b0399 0x2522710d11d2221) (w 0x3d9c5494ddd9bba 0x2a4e2d586450c26 0x3192728c2dd054d 0x2dac4944e8f8e22)))) (q (q (q (w 0x3afe39387049d5b 0x371e1eb83db1b8d 0x273e2fe89cf1841 0x253a5ecc2f917b1) (w 0x40cc4b04c2194ea 0xeb40c982ac9dab 0x3c4e0f387569df7 0xd2770c1911dc1)) (q (w 0x2941f04f299b46 0x335c37340a587ca 0x303c45a43e58dd6 0x13b47e64c0f927e) (w 0x3cc66eb88e499af 0x3d9e5cd8fdb1155 0x3dd6453875f1115 0x412c7c18ebd2141))) (q (q (w 0x3e4e338904a9ef7 0x244064858d1ef6 0x3dee4a084ed19ae 0x1d225a8cb511289) (w 0x3227d9c755067e 0x13b47bd8cd71746 0x3ef60e783129ef7 0x34a430685e31d15)) (q (w 0x163411a82310506 0x32433f85930b22 0x179433d423189da 0x1ffc65187ca8507) (w 0x233c44c826706ee 0x17543638f268b1b 0x8c46bd867f0332 0x25020ccc4ed0192))))) (q (q (q (q (w 0x23944a288fb0b1a 0x1c5438682830332 0x3241188c9d1af6 0x3dec063867f19ae) (w 0x16442c9803509da 0x66612390b2818f 0x362c4d0832b0781 0xa0e133913e8463)) (q (w 0x23ea195c2bd12dd 0x163647288cf06ee 0x16464678fd111f5 0x3c742ea85e308a9) (w 0x324341802f0066 0x324757823509da 0x13cc06384ed1efa 0x164e0c590ea88ab))) (q (q (w 0x179c4b7cb711e39 0x32760418e5096e3 0x1a4a66bc181178d 0x68a30ac2450c2a) (w 0x3d726c5ce5d0296 0x53c0cd4e519ea2 0x19463288cd69d17 0x335e3858d510e0d)) (q (w 0xa66467858d0531 0x2e922a4c5491139 0x21ec1338af90b4a 0x24a4467893f11f6) (w 0x1bac1088fae9aa3 0x173436442118dce 0x31c38680c9170e 0xd2757c4ed1efa)))) (q (q (q (w 0x31c3868a6508aa 0x3c9e2768f7d0192 0x3b147a8c4ed2095 0x8442b3900509ce) (w 0x29943838b7709f2 0x31c5c386770e1a 0x3abc2768f7d0192 0xd2108c4f31e4e)) (q (w 0x1154063870b0d02 0x2dde7be84ed0192 0x1bfc7a885e31571 0x3df427680c908aa) (w 0x299401a4b7796ee 0x13b40648455018e 0x13cc5bb4eaf9efa 0x3fac8234b779d5e))) (q (q (w 0x31dc3d78c4a9d5f 0x230c6ca88a89d8b 0x255e4ae89569e4f 0x229a4aecc771895) (w 0x1f2c793895d0f22 0x23ec338845b0f5e 0x43f4671895c88b7 0x411c7b389571eea)) (q (w 0x2394241802508a6 0x250422d8553127e 0x13ec2ea81732256 0xdd41d7811709f2) (w 0x244063870b16e2 0x2ddc36580310422 0x3247a885e30e26 0x303a22dcf7d09da)))))) (q (q (q (q (q (w 0x3f8c68d4483901a 0x37542c688b51132 0x29fc47d89db1d7a 0x2d42338c94111ca) (w 0x32447d86710b1e 0x2ddc36584ed0122 0x8447be871314fe 0x19c622d86431ea2)) (q (w 0x19c45dc80831f05 0x32422d86ff1e3a 0x116e7be8b7709da 0x32422d8c6b1ea1) (w 0x116e2798f7d09da 0x32446987151a2d 0x3412338c4ed0122 0x2b40a786070c1e))) (q (q (w 0x17943638d3b0036 0x10fc0888d290ba6 0x11543388e7d0762 0x1c540488f5d09f2) (w 0x32422d86770e06 0x8442768f7d018e 0x301488584708ce3 0x3d7472883af08fa)) (q (w 0x33f465f860688e3 0x388c47045778aee 0x1e4669a89048d97 0x23944678ca31d89) (w 0x2e6c4a087910b62 0x8c10790470122 0x53c0a586070c82 0x3c6c23d84fb0316)))) (q (q (q (w 0x17540b985771f5e 0x13e41ba86710bc6 0x84467f84710762 0x3d7433b87030e2a) (w 0x115406380c908b6 0x13cc2768f7d0122 0x83e635904a818f 0x3f42108c67521fd)) (q (w 0x39ec42043b19496 0x1a0c38144558d8a 0x11c62488b8488b7 0x11ee44782d710e5) (w 0x220a248c3a70e0d 0x31c4a345778576 0x19c63c087f08b63 0x348a341c7b103e9))) (q (q (w 0x1ec439e8279034e 0x2b740fa885b0f4a 0xa20d3c33d06fe 0xa2c6da8067041a) (w 0xd7c38d86e88f03 0xbdc76d80ae8f23 0x13c400647f180ce 0x9d441a44f189de)) (q (w 0x374c51385a515e6 0x24049488394a6 0x6240e448d38886 0x255e006809302ce) (w 0x68c019802f11a5 0x85c636802891a7 0x118c09884a312bb 0xbe400a8bff08ca))))) (q (q (q (q (w 0x72c53083de93b7 0x2d46019802f049e 0x72c1ef82a30345 0x115c36d4b5196a2) (w 0x63c12781ca96e3 0x85c8868028831f 0x119423184a316ef 0x345ff843300c2)) (q (w 0x3a6c03e811b025e 0x1f62f382f9002a 0x131c5368a630125 0x10dc4ed846500b6) (w 0x179c0c7807d006a 0x2d4203ec2f9002a 0x104410b802904a2 0x10d47304b51a022))) (q (q (w 0x59c559803512ae 0x93c7f04ab38016 0x10bc21880350126 0x2acc8088b5108c6) (w 0x19402d80610136 0x2ace03e82f9002a 0x63446980812149 0x93c72e81cb02ce)) (q (w 0x276c03e82f9002a 0x8a40b59066831b 0x255c233800700fe 0xd421a842f0986) (w 0x276c0988a41031a 0xbe400a8ab317fe 0x29044b5407f80fa 0x1fc09780851c5a)))) (q (q (q (w 0x25ac3688f8680ff 0x59c1af8f88831b 0x255e5ee807e91a7 0xbe44ab80651dbd) (w 0x99c406900692af 0x115c5b88e8510ae 0x29fc19388e5128a 0x3ccc5448289171e)) (q (w 0xd47c384eb0b2a 0x104480881671e9e 0x545ff806116ee 0x2147be85ed05f2) (w 0x10042f7807d010e 0xa24edc95700fe 0x2c20881a31b0a 0x3d3a559c0331dba))) (q (q (w 0x2574208800d02ce 0x26c0988ab3006a 0x1f417c801513b6 0x255c04280870102) (w 0x137410b828892bb 0x3d3c01a843508c2 0x2ba24edc00d02ce 0x2ace5298a2716e2)) (q (w 0x544ae84f513b5 0x255c042808105f2 0x2ba60988bfe92bb 0x255a5a8c2f900c2) (w 0x2b8449e4b7189ea 0x190c1938ab3102a 0x16540f484d51f12 0x9c01a8f87072e))))))) (q (q (q (q (q (q (w 0xfd41b6841b1e9e 0x276c0b38401083a 0x545c78b71001a 0x2047be85ed05f2) (w 0x1f44ab84eb010a 0x25745a8807f0bde 0xf34672800c80fb 0xe7c01a8e6909ea)) (q (w 0x3d3c54483ba80ff 0xbe427a800d02ce 0x1fc04280870102 0x21404082f9002a) (w 0x1f64ae807d12ae 0x1ba403fc4ad0ae1 0xd7c3888e2903d3 0x3614208802886db))) (q (q (w 0xcc26281a308c2 0x1f44698f548347 0x255c275808116a2 0x43dc25286ee80fb) (w 0x118c23085ed09ba 0x2f7472e40818822 0x204014816b04a2 0x234c006835f0a42)) (q (w 0x2ac02d806516a2 0xeee00a82f900fa 0xd7c052871b12d5 0x10bc01a824f0862) (w 0x2d44469800d025e 0xbe4055805b00ca 0x29603e8bd9002a 0x2945308e5b12d5)))) (q (q (q (w 0x10bc01a824f0862 0x234c0068bd9025e 0x2ac02d806516a2 0xeec03e801505f2) (w 0x166c06385a0814b 0xeee218842f049f 0x68c7be836d0b3d 0x39747f685e70bde)) (q (w 0x204014816b04a2 0x234c00680a50776 0x16c0328b5106be 0x4bc00a82f90156) (w 0x93a040c07d17b2 0x43b405540a589ea 0x68e00a82f900fa 0xdb60b38f4f0069))) (q (q (w 0x4bc1b680a50345 0x5417c807d17b2 0x3e1c2ca896a814b 0x311c2f685e70bde) (w 0xbe40558065014a 0x296040807d002a 0xbe4055806512d5 0x40320d1c07d002a)) (q (w 0x306c6e383dd1f32 0x540d185ef1e2a 0x1f45ec812f05f2 0x94472e41a38066) (w 0x119426e802902d6 0x2d4400a85e7086e 0x29403e8aaf0346 0xeee85285208347))))) (q (q (q (q (w 0x5ac01484e30319 0xd40f78dc50452 0xdb41dd800d0866 0x20405281a3025e) (w 0x2ac02d8b5100ca 0x1f45ec801505f2 0xdb41dd806517ba 0x2945ec812f0346)) (q (w 0x5417c80ab00b6 0x37d4014408180fa 0x37142318ec30946 0x63c01a416b97ba) (w 0x4bc00a82f90bce 0x5ac0d1807d17b2 0x68c1b683bb0102 0x19402d812f014a))) (q (q (w 0x540558b5117b2 0x72a03ec07d05f2 0x20617c80151b16 0x3d9472e818b02dd) (w 0x5403e825705f2 0x82c88a81b2814b 0x4bc052820d03fe 0x95c7b28e5d006a)) (q (w 0x29600a82f9031e 0x4a20b5c11d049d 0x4a61e083c3047e 0x14320b7c5e50631) (w 0x1943718d07082a 0xcf45d9418d9a1a 0x6ce2d988348347 0x994394833b0e91)))) (q (q (q (w 0x295441a84470502 0x8a622c801a83df 0xa221b6c4571289 0x251a1ddc4f52256) (w 0xfd64a0893d1672 0x9f21f5c3eb0851 0x1eac71281ab012e 0x202440889910f1e)) (q (w 0x18744ca409784be 0x6444f9441182be 0x10a60438fa0883b 0x3172217c61f1c15) (w 0x406401444598e3e 0x233c1bf8ab088c7 0x239a251c8b511f6 0x233a26ac8eb14ee))) (q (q (w 0x218a2cdc8fb1536 0x30654d837f0182 0x41722d0c3cf1d15 0x1bd449f88630c2e) (w 0x2a6a2d9c6430cca 0x1ec443186e38612 0xdfc2ea8173053a 0x21ec4948077128e)) (q (w 0xbdc1578f83119e 0xbc447d8d8f0d56 0x9ac4cb478f8d9e 0x2bcc06f849507da) (w 0xf5477489af1af2 0x16943d88a271546 0x24fc43188610c2e 0x190c33285b30dea)))))) (q (q (q (q (q (w 0x284444c82af0f1e 0x251c17888fb06fe 0xbdc43d89290d56 0x25146c788cf0d9e) (w 0x30bc62540df9aa6 0x23341bf88f887ab 0x16ce6168964892b 0x404a3c7cc3f11b1)) (q (w 0x352a469ccbd185e 0x23ae191831d022e 0x13a24abc60f0db1 0x1ba45288feb01ce) (w 0x257638c8dab06aa 0x34942ea8e8b0c0d 0x2b7c307893f0cca 0x3eaa4caca310dae))) (q (q (w 0x282c37a8643194e 0x2a5c1b6899510a2 0x23ec467837f128a 0x16224cbc5dd13ea) (w 0x12fc3d8807517da 0x2654748904510ae 0x233c13388fb0576 0x5cc4f48f7880eb)) (q (w 0xaec48e87b11e62 0x276e467887b11f6 0x309451f81030251 0x1f34431830d0486) (w 0x1d42af89db0f76 0x2444728267065a 0xaec1bf89970a6e 0x21ec467891d128a)))) (q (q (q (w 0x143c47d89471132 0x17744fa8f93152e 0xdb2081cd5300eb 0x154c06387130d2e) (w 0x13ac06f41298206 0x177450881290bba 0x2094020819481bf 0x17746c780de8083)) (q (w 0x21ec57c88e481bf 0x1ec4094c8fb119e 0x214450586e2832b 0x27d447d88cf132a) (w 0x1bc403a80df0bba 0x16bc17a82df0daa 0x37e011857480eb 0x177403a86ab128d))) (q (q (w 0x1b5c4bd8c9880eb 0x11b432c85fc8487 0x15d66ae8c448abf 0x2d1c648811101d1) (w 0xb7c08140e985ee 0xed403f41038b5e 0x1966714879100ff 0x1dac13e85a70ee9)) (q (w 0x1e943ad83390676 0x218c78c8175101a 0xdfc54d825f1666 0x1a5e162824702be) (w 0x16ba371ca950d9d 0x1b8c366477585ea 0x8c0ed8e5e8dc7 0xac412f81a28f23))))) (q (q (q (q (w 0xe7415541a386fe 0x1cdc5e588268557 0x25ee1308c708e6f 0x13c677803f0f51) (w 0xfe13080b700e6 0x2bbc43186bf1c09 0x2d2a039c17d0dea 0x5f472540b78aae)) (q (w 0x7e43e047a98582 0x1f0613e827901b6 0x1ba24cac6111221 0x8a4290499786ca) (w 0x3a472180870376 0xe845c841bb952e 0x8a67338e69006a 0x311c76149db8e2a))) (q (q (w 0x45c0f38dc093eb 0x18c467d80cb005e 0xa2c3c0805f00ce 0xd5417a8f992032) (w 0x298677e8dc09463 0xa2c4188e3500ce 0x23ea418c3550512 0xeec7214a898e36)) (q (w 0x3af427443bb85ee 0x1e6429f8c830162 0x24a4048893710c2 0x2c7c75e889889d3) (w 0x183c4c68ae71cde 0x250427485531c66 0x313438c80611512 0xa24145805b0776)))) (q (q (q (w 0xd5468580910e1a 0x20bc431880d05ee 0xe940654a9590ca 0x2ac61aa8dc10646) (w 0x2ace6bf8c9d0195 0x2acc18f83750df1 0x436423c86050c86 0x38d466581e7131a)) (q (w 0x1c341dd8c4d152a 0x7fc014814d001a 0x342c048805b1562 0xbdc14580610512) (w 0xeee386894706aa 0x298237cc70d128d 0x16c7aa4a6186aa 0xc7a54ac2f70516))) (q (q (w 0x2ac60658fc50772 0x154c54a8c4d09d1 0xbc0f3898d1c66 0x1c6c38683bb1562) (w 0x2984144814d03fe 0x184685809100b6 0x1bcc1aa82f70516 0x263423c86050c86)) (q (w 0x3134558802f03ce 0x1c341dd86f9152a 0x340ff80290e36 0x2440308a61029a) (w 0xa2c02d82891a16 0x1baa1ddc35505ee 0xa41dd86e9095a 0x18402d8a6103fe))))))))) (q (q (q (q (q (q (q (q (w 0x342c144828b0122 0x35f202dc35505ee 0xa475780f1029a 0x12b47728203175e) (w 0xeee1aa86e90dd6 0x11e601180f11af9 0xa467d80431dad 0x12b400384791912)) (q (w 0x13a61aa86e90dd6 0x31c54ac56500d9 0xd5437584e90776 0x11e40358d7c8777) (w 0x11e6757814d03fe 0x2ebc0ff8509051d 0xd5454a8ee508f2 0x11e61dd870d00b6))) (q (q (w 0x8c10184ed14c1 0x1432101c4791c66 0x17546e28d971b12 0x43dc27784eb09da) (w 0x23ac1dc8f6d0066 0x45c16f8dad0d8e 0x13b46cb44e98646 0xc8c08b84e90516)) (q (w 0x1c3438d83551b82 0xeec23c8e330e32 0x35f4033898c89d3 0xd54117814f17de) (w 0x18c40338416952b 0x188c39f4417931a 0x13bc41886c71b1e 0x105c27584ed1462)))) (q (q (q (w 0xeec719870d0e36 0x5c8438830882f 0x12ac25384ed1462 0x35f2311c3bb00b6) (w 0xa431e806703c6 0x13a454a84170c46 0x38cc1dd871906aa 0x1202101c20308f2)) (q (w 0xed41dc860d0066 0x29840058117004a 0x5b46e0832311d6 0x105e1aa820d1c6a) (w 0x34274c4f51f05 0x398c1da832303c6 0x105c14790470c47 0x16c1aa82f505be))) (q (q (w 0x38cc38c870d0e36 0xeec101809108f2 0xa2c311806a882f 0x11e47198203082e) (w 0xeec38c805b06aa 0x120430487d680d7 0x23ac06183b90066 0x9c10681ff06a2)) (q (w 0xa2c6be82f505be 0x24003805f1676 0x40246be40c39f06 0x1c1aa8a370086) (w 0x13b4036420380d6 0x251a1a8c3bb0e1a 0x2a2410183750186 0x1c6438d805b06aa))))) (q (q (q (q (w 0xeec386835100d6 0x16c27b806a80b7 0x1ae01983b880b7 0x3c02061c2f11425) (w 0x1c1a101cbaf0a12 0xd46751870509a6 0x1bda001c5e50005 0xd2111c6f30446)) (q (w 0xeb61d683af1dc2 0x329a1ddc14b0335 0x5cc57744178cda 0x324223cc6430bae) (w 0x1c54500450985ba 0x18f62f0819a8c47 0x291239fc4371861 0x14b444247d782fa))) (q (q (w 0x6442f08ce89063 0x28060b384f08bc3 0x118a518c6010ba5 0x118e1768c41042e) (w 0xc724adc64712b5 0x8343204a89872a 0x128475b8a308c83 0x5b6106816c9463)) (q (w 0x281a54ad0e51285 0x304c48a4ab18c22 0x233c60f88e4922b 0x2b860f183229567) (w 0xbc08d819d0ac5 0x23c257cc2df1b76 0x241c46d88a51732 0x31747bc48db92a2)))) (q (q (q (w 0x1c6c17d8bcf1673 0x2cee048891d0ade 0x19340b98eb51279 0x264437a8d950c86) (w 0x3de25a3c37f1416 0x31225a8c59d1a3a 0x3bfc4e24b718cfe 0x299c4e08a670e0e)) (q (w 0x299e1da86e8938b 0x361a5a8cb511239 0xbfc6014b778c9a 0x2ece75e904a9723) (w 0xc8c18e81170771 0x2ece5d98f828773 0x1d6c4f182770a0d 0x233a13bc80d0fe6))) (q (q (w 0x1bd41ba837f1922 0x19342d1827710c6 0x24346018983127a 0x250447d82ff1d7a) (w 0x1fd449e4bcb928e 0xdfc37a86430c9a 0x25044868f15119e 0x21ec47d8531128e)) (q (w 0x1c643868bb31796 0x2442b78b3b16a2 0x24f2298c91d0aa6 0x1d6c2d1817313e6) (w 0x3c54467825f1a46 0x14c443187b11ef2 0x251c5e5887b058e 0x2cec2a9891d11f6)))))) (q (q (q (q (q (w 0x15bc5a8870d0e32 0x16c45a8bb30122 0x38f2298c0910ade 0x16ec2838153009a) (w 0x1cc22b7c80d0fe6 0x1d3453b82650842 0x5042ac89471e7a 0x15bc13b88b48843)) (q (w 0x16dc310861f0842 0x2034597840b13c6 0x3eac0d285a30eb6 0x3b0a13bc4ff121a) (w 0x2409b80310886 0x542f78fa11832 0xc401983b6826f 0x1c642b58daa8843))) (q (q (w 0xe8c6a7456f9df2 0x2cee1708a6e93e7 0x3de25a8c33d1bd5 0x47c01a4a4f949e) (w 0x2e8638187051742 0x398a5d9cc591535 0x38d4145832309d6 0x30541a482f11797)) (q (w 0x1484264860c97bb 0x33cc01a85950cfa 0xc7419183b9022e 0x2fb40f1897497db) (w 0xa225eecbdd05be 0x12025e5cbdd1796 0x2f76303860d0942 0x8e45f6c4f509e6)))) (q (q (q (w 0x2f2c01981e1063a 0x300e33c8c0a9797 0x301630384cd0c15 0x251a605c6d91289) (w 0x302c4288a0b0dea 0x190c3078375064e 0x71615781c49817 0x1b140a981731146)) (q (w 0x292c4f085c91c1a 0x1bd4431880d165e 0x168c482896512c2 0x35cc66f88a29827) (w 0x24146098f73117e 0x115a60ac94f11de 0x154c07a8faf00ce 0x190c30783751546))) (q (q (w 0x43ca60cc111022e 0xdd460c86f51542 0x2a861cd86430c1e 0x258c879902f1485) (w 0x23046b988a519be 0x5cc0e24c2d920e 0x17243628fb702a6 0x20345978a4b13c2)) (q (w 0x3dcc4b18de510ae 0x30545508907185a 0x1a7434f86a30736 0xe941ba860f0c86) (w 0x435c43041c58b46 0x23c460c86f51152 0x190c307837511ba 0x25424b1c3a50736))))) (q (q (q (q (w 0x30544b18aa1038a 0x1a7c351839b074a 0xdd430786430d3a 0xe6e19183b2838b) (w 0x258e473860f207d 0x258c1788a491299 0xe541f382af1436 0x1a7c32183750736)) (q (w 0x258e08881170d46 0x3d47d7806706d9 0x2a8608881170aa6 0x30561338ba51895) (w 0x183c1ba8aa11545 0x5f404b4aa18c86 0x3a044468871153a 0x292447682fb05fa))) (q (q (w 0x22a615788c31152 0x29543da89ad10a9 0x2e3242ac8151036 0x168c42a90570666) (w 0x183c71d888890ab 0x2156321860f10aa 0x292442a82fb2039 0x286c15786430c1e)) (q (w 0xf9c5508b9b1152 0x190c3078375072a 0xe6c08886a30d3e 0x71408b860312c6) (w 0x19ac33480351816 0x19943158bf30c02 0x199c4a343958cce 0x1ea44b04395872a)))) (q (q (q (w 0x20641f382f10f66 0x23bc50e88a3166e 0x23644b283230766 0x1eb44d6439b8b46) (w 0x245a1d9c25f153a 0x14d4200841f08be 0x294c40c8e791842 0x14d64a787af0f66)) (q (w 0x33c87384eb1249 0x435460080710e76 0x228c17c88850a6a 0x236445f82af0766) (w 0x2582038c375129e 0xecc451807105f6 0x4441ba83e7055e 0x1c645f88d9129e))) (q (q (w 0xe6c03886c91825 0x7141ca8965129e 0xd408b81111816 0x1a8c35086010cce) (w 0x19a4332869d0d3e 0xdd4321866b0c06 0x1c65f9862b0c1e 0x71639684051341)) (q (w 0x1aa1cac2b30765 0x42c4348406b8062 0x336436b439b8c9e 0x390c53e81ba8a6b) (w 0x7ba0ddc2eb1922 0x16ec6ba8497080e 0x168c5298a55153a 0x1c8a0f7c2c502be))))))) (q (q (q (q (q (q (w 0x125e36786cd0bd2 0x96a300c0f11ffd 0x96e1f183e70456 0x4474327c4d3049d) (w 0x1ada334c7070e0a 0x3214374425984b2 0xc4046466b8dce 0x2364fa8ec30a42)) (q (w 0x2e4a34ec63b12e9 0x322234fce691cd6 0x1c6c1af8c630c02 0x1a861b38a668c03) (w 0x26920f4c1e90dd5 0x13341fb46a38c86 0x1c12396cff90f22 0x185c44e473b8c9e))) (q (q (w 0x17dc0d28c0e8f53 0x184458f882d101a 0x10c0718a608f5b 0x21561aa8d570646) (w 0x222a454c7151c55 0x24e24b1c8a7168a 0x117a4b2c92b0afa 0x2e5c48e441b8836)) (q (w 0x272a50dc93f121a 0x19d601a824f0cea 0x2876382811f0e05 0x22744488e891129) (w 0x99c32b8a209493 0x21e443f887510fa 0x15bc56b4a6790e2 0x13b4064456f8e32)))) (q (q (q (w 0x2a8686485dd14fb 0x247c457897b11e9 0x243a56bc8e11126 0x237c44888f312f6) (w 0x25ec49548df915a 0x238c45888f7112a 0x22944bd8950966f 0x23c646088f1120e)) (q (w 0x1d4a5a2d11f2191 0x2e3640c85a31736 0x108c2d18af51131 0x17ac5a2856f171a) (w 0x25ec4614b8da192 0x2e3446288a71116 0x2d142b790c90bd6 0x182c2a98f429187))) (q (q (w 0x2e3c0e78e030c56 0x1edc3b98abf0616 0x24d472983290f42 0x22dc473893911fa) (w 0x2a842f587191186 0x15bc5cd90c90bba 0x2894495430b968a 0x22c447b88cb112a)) (q (w 0x17742f5830b11c6 0xc2e5a2856f2192 0xc2c4878d45211d 0x17ac5a2856f1736) (w 0xc2e86485e90bba 0x183c52a8b1d0dd1 0xdfc69183b30f5e 0x97c0af82b302fa))))) (q (q (q (q (w 0x23cc463890f1232 0x28121d9c8ad1122 0x57c7b484498892 0x294c2d1817d15ea) (w 0x1ecc40c878d0f5e 0x43242f588991187 0x258c59e8a9c9233 0xecc73f89191116)) (q (w 0x17742f4830b0882 0x294c38c90c90bd6 0x6aa4b1c7af14aa 0x2bd40af82b30892) (w 0x168c44788c502fa 0x20643c687af14a6 0x278c46441ab8f66 0x222c5cd815f0ade))) (q (q (w 0xecc0d5891912c6 0x17742f4830b0882 0x168c38c90c90bd6 0x112645a87af14a6) (w 0x2e642b791370621 0x1b545d988a511b6 0x177418584410bd2 0x168c46790c90bd6)) (q (w 0x42f246dc449116a 0xf5446e81050ade 0x223c462817d0566 0x1b5422488b511b6) (w 0x17a418584410766 0x1c6486485eb0bba 0x112663490c88617 0x28a45a2430b8616)))) (q (q (q (w 0x249a46dc4410616 0x1dc19748dda016 0x32546298a67070a 0x2e3c2f48a13055e) (w 0x20546de8c5d0f5e 0x1c6463285dd227e 0x2d1486485eb0ade 0xcbe46d825f0616)) (q (w 0x2e644618f0f1161 0x232c44a892b11c6 0x24b246dc8f71216 0x348a39cc92b0e72) (w 0x97c0be82b91186 0x24e449d88f91166 0xc4248cc897119a 0x5f44618b991a46))) (q (q (w 0x1b5444c825f18ee 0x22d486485eb0816 0xf540824311919e 0x102c0be82b30356) (w 0xc4444788c51156 0x112486485eb0daa 0x4146378fa2820b 0x1c6454c41058e32)) (q (w 0x1c645274105820a 0x2a6446f4105820a 0x257463783b28357 0x17742f587190356) (w 0x293c86485e9020a 0xddc60a41058e32 0x110427f8b448357 0x288449a4105820a)))))) (q (q (q (q (q (w 0x2e3c55f8b370f42 0x15e44e58a9f0c86 0x17742f5830b1736 0x19aa188c4412192) (w 0x293a1d9c6e9175a 0x416082871918ba 0x5f41eac0111065 0x25ec514895e9187)) (q (w 0x57c15988c310e2 0x13ac2d18b9b0bd6 0x21c686485dd0bd2 0x21c443688811161) (w 0x21c627585a31736 0x1dc1598ba50535 0x21c448588ad10ea 0x13ac2d18b9b02fa))) (q (q (w 0x2252438d0c90bd2 0x17ac4388891225a 0x21c686485e909d6 0x231c465852b10dd) (w 0x43242f484eb10e2 0x424c16583d490e3 0x224c43b88af20f6 0x17ac2d188711212)) (q (w 0x2e6c08290c90bd2 0x2544514831087ab 0x247c275832f12ca 0xf5445b890f11a2) (w 0x2a8486485e90bba 0x97c419432f820a 0x424c2d182cb0022 0x232443b88af20f6)))) (q (q (q (w 0x15bc4848893123e 0x17a42ee85eb065e 0x2372197c1052192 0x220460a891b0882) (w 0x424c2d182bf04ce 0x224c464887711c2 0x43242f485eb1212 0x3c3c197805b020a)) (q (w 0xcbe224832f0e32 0x6c08789650615 0xcbc55085e90bd6 0x41486485dd123e) (w 0xf54188895087ab 0x17ac00d84eb021e 0x15bc2f4890f065e 0x41486485dd123e))) (q (q (w 0xc46197871918ba 0x24721eacfd7065d 0x15bc4ac4441820a 0x110486485eb0bba) (w 0x112640d87b507aa 0x2e1c478857d1231 0x236c2248b6b0c86 0x15bc1888aa10e32)) (q (w 0x43c18585790bba 0x17a400d832f09d6 0xf5422090c90bd6 0x15bc275810f11be) (w 0x177419783d50882 0x43242f485eb0036 0x1c6452e88de8617 0x43242f485dd0bd6))))) (q (q (q (q (w 0x297418543118616 0x25ec436432f8e32 0x31bc295886b18e6 0xcbc59b87190616) (w 0x43242f585dd0622 0x1cbc11f818487ab 0xfc7b48e490b52 0xca4130878d0d82)) (q (w 0x57c16587a70f56 0x23f482988b70022 0x2cdc1ea889b10fa 0xa4c86485dd0bd6) (w 0xcbc38c830b18de 0x25ec459403f8622 0xfc44b893911f2 0x43242ee85eb065e))) (q (q (w 0x31bc824403f9542 0x1c64188803f11c6 0x15bc825403f8616 0xfe86485e9007e) (w 0x616082856f1239 0x2b5a11fc0f91119 0x43242ee85eb09d6 0x29740c2803f020a)) (q (w 0x22c201fc30b0e32 0xfa082c86d0a56 0xfe38c830b13f6 0xd4461984cf1625) (w 0x19dc5c1811f049e 0x11b477b41859af6 0xc4662490888617 0x1672197c70d1389)))) (q (q (q (w 0x331c45543d58df2 0x1fc1d9444199ce 0x3e6c49f407f87ca 0xf962758faa8767) (w 0x1126754843d1625 0x14642cb86fd2045 0x4132236c4f709ea 0x77c5f6456f8cfa)) (q (w 0x41a44a041df92ea 0x16764678899127e 0x222237cc5951d49 0x223a38cc8ab05a2) (w 0x1c6638c82cb058e 0x1c644398bf510d9 0x102620488868e33 0x90a3d3cf711239))) (q (q (w 0x22644c182438c3a 0xdb44a28941116a 0x13cc62e8fd70e3e 0x215a40dc3e509d6) (w 0xb144c3833d0822 0x30e40f183b88823 0x3c647a088e5064e 0x33dc1bf893f0006)) (q (w 0x10444a2870d128e 0x91c467815f04be 0x214043851d1306 0x1b3c7d086cd1282) (w 0x13ac27b89750b5e 0x22d447d82c507ca 0x352c0358bec8007 0x2b845e881e3022e)))))))) (q (q (q (q (q (q (w 0xcbc4a38cf7127e 0x25d4193832911ca 0x20ce01f894111f6 0x21c612f837f1e31) (w 0x251c43ac70d2189 0x432c2d2893f10e2 0x13ac4c1815f1066 0x250412388cf058a)) (q (w 0xbac45a88fb007e 0xf9400d88990006 0x1c4c0d389469067 0x2514208894114be) (w 0x233c12f883306da 0x23ec162800305d6 0x13cc45a893d1132 0x206c00d83e509d6))) (q (q (w 0x97c16281a68007 0x13dc1758428834f 0x102c121442989d6 0xc5c8893c8487) (w 0xdfc039400387ca 0x22ac44488c1198a 0x203439540738b82 0xdb44a28add10ae)) (q (w 0x247448688b511f6 0x13de00184eb09e6 0x251c395c64d15e1 0x97c15890ab0e1a) (w 0x170445a88fb1d9a 0x13dc00182930d1e 0x19341bf8aec9037 0x24dc47d894704ee)))) (q (q (q (w 0x206c68e870d123a 0xf9427584f309ee 0x6f446742778006 0x233a27bc97505fe) (w 0x9dc27b801b0852 0xfc4a0427787ca 0x10a40de801a89ef 0x10a61f2897505d6)) (q (w 0x102c0af8da71a81 0x233446c8557067a 0x39fc27588c909e6 0x229c46a8d4d1116) (w 0xf9427b88c5118e 0x2cb2205c2770852 0x226412f82b1067a 0x243445a88fb128a))) (q (q (w 0xc20584eb123a 0x2502205c27709ee 0xf9413b840b1a9a 0x3f5c67a8ff684ef) (w 0xc2e0827718ba 0x8d40d0400387ca 0x222469688b884ef 0xd6402380ca8817)) (q (w 0x3b441198757064a 0x1c14269911d0d12 0x15ca023c3a70922 0x116e3838a6508b6) (w 0x24227bc2ff17c9 0x1b47f7457389da 0x1a2601f84ed018e 0x224240dc4ed21a1))))) (q (q (q (q (w 0x20ce47989111c0e 0x3fba438cb03127d 0x1b4591858f1d7a 0xfc27680c9018e) (w 0x153c5e1883290ef 0x2c0c4a3454f91a6 0x20ce46988091416 0x2504419854f1239)) (q (w 0x3245c88877127e 0x1b440d8fd7007e 0x408a2a7c0c709da 0x2c62419c43f0a8e) (w 0x10840e0871b158e 0xa9404188330fb6 0x13ec00681970552 0x324063806d09f2))) (q (q (w 0x153c27982eb007e 0x153e276881b10ee 0x31c0368b911261 0x3aba40dc4ed0192) (w 0x13e627c84fb1fba 0x26a440d836509da 0x4446c0481b8a9e 0x24c2419c3e707c2)) (q (w 0x32451680c700da 0x20cc178871b09da 0x2b1438d8a170412 0x206c2a785671352) (w 0x23ea344c68910ef 0x3a74438489786f2 0x2f0c5078ada90e3 0x225c43848b3921a)))) (q (q (q (w 0xfc276806d1282 0x239443b881b018e 0x206e06384ed00da 0x16c440d83191735) (w 0x31c03686890bca 0x13e2344c4ed0192 0x153c4d4868906ca 0x36bc064436589da)) (q (w 0x2504459893e89f3 0xc6417d8b9b123a 0x13e403680190396 0x62c2ea868b045a) (w 0x31c06485e50b26 0x8b421c8f82845b 0x13a4064800d13aa 0xcf486f8b56845b))) (q (q (w 0x13ec1164319930a 0x24fc2d28fc8845b 0x1b44a290fd10ae 0x2f9c1b284f9018e) (w 0x2e44064406d845a 0x8b6276806d80da 0x21bc45382c71189 0xad446744418882)) (q (w 0x33242df44e990f6 0x24f4402894689f3 0x10e4588897489f7 0x21c55589748a9f) (w 0x11e4531459385d6 0x2ff223cc5e30872 0x27620fac1f5067a 0xea483a824f0996)))))) (q (q (q (q (q (w 0x35ec5c18185143a 0x57c58546898cee 0x2afc84d468b84be 0x1a2a402c25f02be) (w 0xd9c145481b8b4a 0x144e28986f686cf 0x21be375856d1911 0xd5c4d38baf0dcd)) (q (w 0x14854486f90de 0xa6c28a8a7290e3 0x1a0e3418d948a2b 0x1b3a43bc14b033d) (w 0x1947f2489785fa 0x6c275810e9167 0x2240748fa0821f 0x22604382eb0036))) (q (q (w 0xbbc7858ec9175d 0x3caa460c0651c52 0x12b437448c38456 0x7fc53048c99c52) (w 0x3c45d7856500be 0xd433c8ab880bf 0x43ec472467b8cf6 0xf9c46183e2919b)) (q (w 0x232c1bf88f69187 0xafc46248cb8afa 0x21ce42f8873111e 0x2346178871504b5) (w 0x27ea469c0bd2075 0x44407a48d58e2a 0x3ac0708ae091b3 0x165c2ca81de81c3)))) (q (q (q (w 0x184c79b40eb8a42 0x24e003809291b7 0x32a047c007011d 0x1c06648dd800e) (w 0x2600480ca800f 0x3201bc0370019 0x10c00640498092 0x116022800c8087)) (q (w 0x32025c04b0019 0x2fc006405d80ba 0x2fe75c8364801b 0x40a065c6770c09) (w 0x83c4b540cd8eea 0x83e2d5855e8207 0x2b6a163c2c716a1 0x464710455f842a))) (q (q (w 0x237e2e08b068eeb 0x3b3a1cdc5a30735 0xafc04b48e38de2 0x11e0638046812f) (w 0xc62478c5f7139d 0xac4341431984de 0x2262c980888d07 0x1c12479c19709e1)) (q (w 0x14413e48f98e1a 0xe0437a490984ca 0xe0c5da490b8caa 0xce40b08828921f) (w 0x34dc66743398c42 0xe7417083e09053 0x10e46c7808c87c3 0x246652080170bc6))))) (q (q (q (q (w 0x24ae310815d196d 0x23a371c2e90dc5 0xa944f789358236 0x3ac249cc2df032e) (w 0xb7c15289ef0236 0x20c1ed81349277 0x6c05587f116a6 0x2e4463780651a1a)) (q (w 0xf1a4a8c2df100e 0x43a1bec37d024e 0x5a4aecb910b1e 0x257e21c808d131e) (w 0x258e2f18b4918d5 0x35524d4c2eb100d 0x9d436c49c5867a 0x294c51388351476))) (q (q (w 0x160c70c42758b46 0x273e2008ef49397 0xadc4eac25f020d 0x5060a0816293c7) (w 0x12ea0b1ca590549 0x2225dca810cbe 0x237232fd037022a 0x262c32fc65f022a)) (q (w 0x6c416c839114de 0x177c27086b28363 0x262e30b887e8d67 0x22124fdc7a9057e) (w 0x27ee4fd88a3057e 0x24146d2871f14b9 0xb2c16882d7117e 0x1e3c53f88a3110a)))) (w 0x88593f6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,136903627702452),(2,224854557343762),(3,981886984288174235),(4,981891931754954907),(6,873801142919995547),(7,1049465171914481850),(16,573056609681460785169772687012326843686948),(22,222656339492894),(27,13020446739),(28,139652608204895),(31,16980582641),(32,64079857656638373778096279),(33,106663500800149),(34,13020446869),(35,633902378470248627224138178743),(36,13020446871),(37,13020446875),(41,93091900048575592447320089),(45,139104932552885),(46,959373384130699413),(47,76472712510875412037148821),(52,810737553594581141),(53,1144028117692047542),(54,1121524964774281385),(56,1085498917742534847),(57,5152326308581462196244655236374580),(58,1121528813870030973),(60,11437373174605322559519),(62,905329640121639065),(63,5192923328738889265955121724342452),(64,4706088541220902511881684694409369),(68,616559127149243975961626869913),(70,594281344487525464527787458696),(71,963859941059395735),(72,136903896236219),(73,963870386755453079),(75,107898658781167084682641433),(79,855784545655660693),(82,596757225156414555084433989785),(89,27505866598602031528951835),(91,4612231004015783542840),(95,139104932815041),(96,4685896368825018261526),(97,139104932602037),(98,1058472919582498986),(99,2089179),(100,136904634491092),(101,1148547663124029642),(102,9372067518258322505909),(106,7017946483096804039786753329315858),(107,11806208975238511067165),(108,53175285961242823747539360430483111965),(111,1135028616763637933),(112,1058448727709327517),(116,75263565235754107149688968),(117,9408911463510231793814),(124,139650057699387),(125,210015244001311),(126,9335174024611331842232),(129,140752992256212),(130,963869286504931380),(131,115463853326510728799469599),(133,129660762420795607546544150),(135,75263491484806059574755481),(148,11437846119095173578839),(149,2877899259225504448536),(153,37782326334113491792052244),(155,2776769486508952521464966831838390476363473046),(156,1080980472224481392),(158,195720317820963),(160,10773132754267501035557),(163,10994736877532027912235),(164,1342132618984276011),(168,1058448727910678691),(170,7220805239338911248834310493773852),(171,881445952768691939758376714258),(173,64473561576999749432685049346540142616),(177,1044962119492493478),(181,122609909481623),(182,130303403532450),(183,136904701305001),(187,1612349146650714147),(191,88255385108873683681992741),(194,77380661353286779440464058),(198,77682819084254640201965721),(199,70126220802706440843501704),(202,15533023303458694037591),(204,6004246909176448154298186335551512),(209,4686035980413466746900),(211,38388006873149807222235177),(213,3615854604862202765350),(214,89463204128345290686382105),(216,981890834189705397),(217,229255355449379),(220,1049443179064270998),(221,628948803522208935405306683545),(222,7932928714643200041113),(223,7674750865952830988453),(224,127008559980710),(226,14499451614501533876242),(234,6369414459848786694579663816376346),(239,1071985918360535198),(242,1040435979876753583),(244,9445872496306011209884),(247,126034317106945981642252308),(250,314474551308705530535108558884),(253,128452353101016640017219620),(257,1139532216055275683),(263,13355929156956256428111),(264,1153061708514123951),(266,12483723315),(267,112163139592373),(271,1720571878760570927),(273,210015244501039),(274,130870278536229392593797158),(275,9445602263834016809135),(276,1153061708111732929),(278,136904902926505),(280,534977052211652088030097241057227310350364),(287,1144016572014460968),(289,37783101241495719929880617),(294,6166585413865649138679527527186440),(295,122609909481630),(300,4888650045273935996549749370355880),(301,633897842784581568847280406688),(302,1080969476504428716),(314,15385147569556842930229),(315,1035932929870856359),(321,1878129702909468727),(330,124834799207891880714362903),(332,93698835407627655515095062),(336,6752323574330410852500),(341,9408708773487305867414),(355,93091900179186579851739161),(388,17047396447),(389,32342123319908009335046172),(392,8855513644349353812142),(395,1121528813937238199),(396,450656118093196218896749051940),(405,819747499278868537),(407,9408979025202297626811),(408,139654083764331),(410,13909417057456738754619),(412,107605761648993897411944493),(421,1139547610426122409),(424,9445881497456609804470),(430,106115020071065),(434,139104932937947),(435,1139511872942481556),(437,1135012671898730676),(438,138553096568925),(440,76775645045663053291045066),(446,96716463898131735142195225),(451,1720444884227678255),(454,1724979824500383851),(455,37783101291020471216021545),(457,131956228104398),(458,3984960624771434192937),(460,113262651236535),(461,13578415989046484197455),(470,77077581330124838779936937),(472,231455318351927),(473,16108044397),(474,131957302050973),(476,76773873942032803559751850),(477,819750800968704165),(479,122608164495519),(484,15385070979222629425188),(487,127558852403371),(490,1139547608412659838),(496,77380661164111953510400169),(498,14430044312),(501,12027664488512367419461),(503,229252805451826),(505,15827747808692906000451),(506,1720514711740268638),(507,119860593516741),(516,9372081028507381202968),(517,579410346246055599118494367794),(519,7047228253789777281062),(520,563012080190791721),(523,1148550411634532553),(524,1121524415823790292),(525,70125519893996631152443586),(526,1040449724912951465),(528,1144028117692047546),(530,1612349146651091011),(532,1121514518138511540),(533,1558297154224234522),(535,213312839983132),(541,1071983719337189542),(544,864791196094103609),(547,27984830499),(548,77077802691061419875950755),(549,208915598319661),(553,1135019818925662394),(554,8855491066420986871864),(555,119860995530845),(556,136905372475545),(557,1153061707843354811),(561,959378883769442473),(566,9482774998800249053390),(568,7708226811039650114531746854215721),(570,1040449175895466179),(572,5050891984594594748645059640877106),(573,7084306412612870471737),(575,9298226471827102138524),(577,1896144098064400497),(579,8633932013241286017178),(581,8855482102657811251336),(584,1153061707239088311),(586,8043645207329901330495),(587,9372081033453237698744),(593,11437846116896015900694),(602,13577312604388126744624),(603,210015244394575),(605,14094924830806597451855),(606,1148539963388158127),(618,108207716328594869120974906),(623,77380144857966262764544176),(626,1153058409979224233),(628,100065759141941),(632,1745058),(635,1153058409308037273),(636,563009331613106212),(637,139653682085999),(638,119861130461347),(640,3136257270044453732370),(644,968378385771700377),(649,1720444882482872343),(650,886458763679773533730578513958),(653,14966522007),(655,1148544913539522743),(664,1121517817478733993),(666,4612172458870365184074),(674,4686036005155095937084),(675,9372026984762365821119),(676,1080992564704550952),(678,1148544913472184495),(679,1044962121573015735),(680,846779545894019226),(687,11364149218091686330520),(688,1711436583582212125),(689,1121500773102297254),(695,140203773485214),(697,16711901371),(698,37782916652443498103365680),(699,9150269673678358126647),(706,13245271212161738743849),(707,1135019818925662388),(708,3505286745255513014302),(709,869298094457921700),(710,105565600006207),(711,1121523314298626201),(712,206721072414841),(713,1121523315238166681),(716,139652943790294),(717,1720480622986649694),(718,8855491097760222732341),(720,8560329681782189654183),(726,9372081028507381694548),(727,136905372786872),(728,1794174),(729,1144052859521712237),(730,229255489667109),(739,13208440770560141221967),(752,1085496718316200105),(764,954873085051215936),(765,90069069184355891866329122),(768,1139547610694557877),(778,13577312605488443564077),(780,195720251088973),(781,195720250826797),(785,1148554809747972279),(786,13577366650333440778285),(794,140204444623017),(795,1139543211641413805),(796,138554573168874),(797,1071985916682657955),(798,72846377854951337586122914),(799,138554371817629),(800,1135039063399170213),(807,131406606549150),(808,1612350795918270511),(812,5172640921855542122653868545810613),(815,119857237680279),(817,945824577541351404649922805790),(820,77380661375806427918680254),(821,9445872506202018709708),(824,2760997),(826,9408961006404600709278),(829,8671014676764122488990),(833,38388006751550968015790118),(834,112161730027669),(835,1603407919570575428),(836,633902377806125297176281530536),(837,486442639517196329),(842,1139547607875961019),(843,314470925601261430662104522793),(846,1071985918360404155),(847,1153061708111732919),(848,9445872508402115453085),(849,1058449827690676335),(853,140204444623080),(857,77380144857966264375173321),(858,1720514708517929019),(860,1148557009912078523),(862,9445818463007429746864),(864,28991832114),(869,594275298788421643018084974648),(872,1148554809747972280),(873,1121528813937238169),(881,9372081033452633645225),(882,130304208863397),(892,1153061708514386127),(900,1148550411030372527),(908,864790095777169465),(916,213859441066002),(917,314470925933212747048526692390),(918,76473266012293858630000813),(919,26374594578),(920,218257487577106),(921,220457182003228),(922,224855362748446),(923,4077254595697632827685315170549852),(924,70730646913569858668642342),(925,9445881506254179254430),(926,3547457),(927,1085498367583838409),(928,6198678028048673546302),(930,3252489),(931,3285257),(932,213310356422684),(933,167680623869980),(934,217708402933788),(935,220457316237342),(936,222656205258780),(937,28454961202),(938,213860246470686),(939,1148521271623344298),(940,217708537167902),(941,28253634610),(942,3137883),(943,4169446081556575068201),(944,3547451),(946,1720444882952659003),(948,3252503),(949,13134590733973505613865),(950,3219739),(953,3383643),(954,9408920470160737034395),(955,7017946483097062294205434597572642),(957,3219749),(958,3252517),(959,117660160811189),(960,71636714043979869497786549),(961,1121527164602753222),(962,3252519),(963,2548009),(964,2924841),(965,3449129),(966,3481897),(967,1135035761172521014),(968,1139541563380555949),(969,3219755),(971,3416379),(972,3416411),(974,3285297),(977,20737630264),(978,3449141),(979,14228717593),(980,1053934680170930216),(981,3547445),(982,6641336833773652156457),(984,3449143),(986,3547447),(987,3383611),(988,3219787),(990,131954281685163),(992,51177793126404014430159200165374083108),(994,1044962121572991145),(995,1139516821147672730),(996,96718677547953526690521113),(1000,1148557009375559900),(1001,107605171330660042675683368),(1002,1603340847884378153),(1003,4464575975085996171305),(1004,11363640238757300838436),(1005,1040445327000658083),(1007,96718751551107552183230505),(1009,3187019),(1010,1139547609687924923),(1011,1914091971288031279),(1016,9187437914944326279304),(1017,3449173),(1018,1121527164602867913),(1019,3449175),(1020,34155954726159423440871465),(1021,130857655943341),(1023,96718677764131257345040425),(1024,208915598368813),(1025,1387144423317872681),(1026,3615854605411891453993),(1027,136904701452472),(1029,544994935116857380),(1030,3449189),(1031,103915929796773),(1033,11437846116896015368230),(1035,1715931938080702502),(1036,3481959),(1037,486447587319521321),(1038,3383659),(1039,3416427),(1041,3481963),(1042,828761848514101396),(1043,563012082405703748),(1044,69293758047160790948467864244087668764),(1047,3481969),(1048,1134990677303566423),(1049,77379406785514941327999128),(1050,27985199154),(1051,11363757331797856657449),(1052,9187311813598091051032),(1053,9298240007917838893258),(1054,27985240114),(1057,563016481458847800),(1058,4612194957624632320041),(1062,7932973756138441334953),(1063,1245305),(1065,1080981572541161584),(1066,9335034388832285180068),(1070,3137905),(1071,819747501359243321),(1079,1153060608600088763),(1080,25390246441303527271972882),(1081,864791195288797241),(1082,9408979025202566193367),(1083,1035927981128999077),(1088,255045269985431156882185461785),(1089,229256563875893),(1090,76170960468636442680991801),(1099,136904768495769),(1108,1148554810150625467),(1113,959367338091905177),(1118,1116991671687782437),(1120,77380661434341675719106713),(1121,633897842784581568847011946656),(1124,77380661434337277672652981),(1125,64684615718831922860482623),(1126,1711473424000327788),(1128,5172631015613410544349898503159968),(1129,8670825501387966898333),(1130,140204444229815),(1132,66497967581804913314971796),(1133,37783101322572607313633321),(1134,981874339568910491),(1135,563008784206168124),(1137,115461271246285946395549790),(1141,76775607953990680858509482),(1144,594249001847615632919595925564),(1145,127007888695463),(1148,1148557009912447166),(1156,11363577186163292930067),(1157,1720444884227727407),(1159,1720444882482896927),(1162,136353804779672),(1164,75264487748615771623170200),(1173,13134590733973237112873),(1176,139650460450984),(1178,963875334557728919),(1180,75264155630643657657573528),(1181,75263528355776758612803736),(1192,9187518997331550052505),(1195,208923115102268),(1196,11438017259179817222312),(1197,9150665994297548857451),(1198,9187518997331482943641),(1199,5050914272654343819889796852400280),(1201,76776087826070366322237623),(1202,8486484176281428344927),(1203,14362288213),(1204,14363033721),(1205,16644751572),(1206,14362935417),(1207,1071984270166941865),(1208,864791195288543289),(1209,855787295844180133),(1210,1761442),(1211,66527030607922),(1212,544989435344117810),(1213,463906499706921001),(1214,435613608105202313630284802313653013930037),(1215,215509513912350),(1216,31133049908326391303356434),(1217,14228717637),(1218,1711436585125814325),(1219,1711436585461358645),(1220,1720444884026351671),(1221,1053925884077907992),(1222,139104127639708),(1223,136904701386921),(1224,3383607),(1225,3088695),(1226,1053952271551668296),(1227,1153060608666935469),(1228,210472778704296257388619669522),(1229,1062978719374139562),(1230,229255355883570),(1231,1612417324895051814),(1232,216059135492124),(1233,11585118262331840045098),(1234,1071985916615409820),(1235,1139541013624758459),(1236,1121523314298642585),(1237,1148549312391143611),(1238,93695551328666912121307177),(1239,93694961032856553415655449),(1240,3481957),(1241,59380205125682),(1242,1148548761293119647),(1243,31133455732202860324511785),(1244,98966247743509),(1245,4464382312605236477972),(1246,3088741),(1247,1148557009375445199),(1248,140201558532283),(1249,140754468577483),(1250,14020088496006164389941),(1251,9187564033879525892289),(1252,128658296414319),(1253,1720444882751332383),(1254,16040845503),(1255,120960573808661),(1256,1630371791967707210),(1257,132507192058014),(1258,115463853326510728799494175),(1259,1630365194897940522),(1260,1071985917487964323),(1261,1148554809949479105),(1262,1040432131384615062),(1263,9298217480572712231082),(1264,195720318345252),(1265,115463853326546462927396895),(1266,3383655),(1267,4612100382032457539620),(1268,1121523315238314150),(1269,1153060608667033781),(1270,1148557009039663285),(1271,1121496924677259414),(1272,1558366973414039626),(1273,1058448729051619482),(1274,8855482113103171731592),(1275,197370860912702),(1276,229259248156740),(1277,76170960468636441673932855),(1278,1148557009039884481),(1279,32039412254177979615510556),(1280,117110136447141),(1281,1139547610493231287),(1282,195719982514212),(1283,4464621033075992297528),(1284,544996034964029478),(1285,3383679),(1286,4686017992406457630776),(1288,136904768397481),(1289,139104932602040),(1290,4464364296557258113044),(1291,139101912703165),(1292,572011035054530615),(1293,1053958874459897906),(1294,140754603065503),(1295,1148524020133961878),(1296,4058747620859629346866),(1297,1148524020402397338),(1299,3416445),(1300,139104395894977),(1301,1153061708514517182),(1303,20737441842),(1304,8744815164409612288203),(1305,1121500773102297238),(1306,4464607520627506995241),(1307,1139515171880214682),(1308,413832544966538669154628069132443368849432),(1309,1603350194404778020),(1310,16644751512),(1311,210015244378174),(1312,136902688022697),(1313,25569468472),(1314,544992184458739750),(1315,572023680512278584),(1316,886435798184887008475155849256),(1317,3449209),(1318,7859249836836194402440),(1320,139104396091548),(1321,3416421),(1322,3416373),(1323,140754200043701),(1324,8560329686730864517286),(1325,1445691218473689129),(1326,140754199961781),(1330,1153061707843354831),(1332,15347983836291233349664),(1333,1148521271623344282),(1334,1071984270166646953),(1335,869297544769233046),(1336,1612358493171146790),(1337,196819494158374),(1338,196819964190790),(1339,1612358493171146822),(1340,3121461),(1341,37782326356631489928790036),(1342,16711991515),(1343,138554573144173),(1345,1787965339641208866),(1346,208915598811228),(1347,11585118262331840045082),(1348,869298094726267039),(1349,4612172461069388144693),(1350,1711436585461309493),(1351,1711436585461358651),(1352,13208904694648879726679),(1353,37783101309059610884784201),(1354,16644735128),(1355,136904768397465),(1356,140754199945369),(1357,1720444882952658999),(1358,1603340847884443689),(1359,1148554810352296158),(1361,4686036005156035461182),(1362,17181909049),(1363,1085495069049020623),(1364,14093884488297558319159),(1365,1040432681274597526),(1366,130857387474983),(1367,999917328669417622),(1368,4464621033075925188664),(1369,1720477324451766366),(1370,23958855736),(1371,1148550411634417830),(1372,8781695141206379839646),(1373,1139516820946329748),(1374,1153061707239137463),(1375,27716763698),(1376,25569280050),(1377,4612172461069388185650),(1380,1080992565509857332),(1381,9187518997883252187329),(1382,968387181864665239),(1383,9371999937322588373095),(1384,869299193969451174),(1385,70126220762173494508462216),(1386,1139543212782493909),(1388,32342123319906909152313362),(1390,1711436584052072501),(1391,208915598762076),(1392,1058449279075770522),(1393,11806208973589176557600),(1394,11363460092572981239833),(1395,139654084771951),(1396,60755643707602818621972628),(1397,195728774144068),(1399,38387453335714659312222246),(1401,208915598762044),(1402,13208332681418425950249),(1403,139102986403949),(1404,75264118597542821405933727),(1405,1603350193397932105),(1406,1612358492768493606),(1407,1121499673590669476),(1408,1607853793696514108),(1409,1720444884228071486),(1410,11437274092115052650518),(1411,1035896640953155644),(1412,572015983460925502),(1414,1148557009375559868),(1415,195720318378020),(1417,1071983718196240547),(1418,11437274092115052650534),(1419,140754602934383),(1421,1720444884228071518),(1423,13577312605488510672937),(1424,8043627195683929669788),(1425,1121523314298724505),(1426,89464679908407982143356936),(1427,11363464596172608708628),(1428,1612349146650828835),(1429,881506398875245757379910189092),(1431,3449191),(1432,3137895),(1433,38386863053415099488682022),(1434,4058747620857481674793),(1436,1153058407227859029),(1437,869297544702009494),(1439,1558330689530331227),(1440,11363487116369903132708),(1441,1612350796187099206),(1443,1022613734317566633926076063797),(1445,563016480049299512),(1446,563016481123303480),(1447,4464553455988146249764),(1450,563012083210747952),(1452,3121511),(1453,108208232837426736717086790),(1454,206716306726965),(1455,1711436584052023349),(1456,4612231004564197146677),(1457,563010433741979690),(1458,1711436585461702748),(1459,1148557008100139191),(1460,1603343596931948585),(1461,1612349146651091017),(1462,1720444884026400827),(1463,9482495753630502002852),(1464,1148549312391405783),(1465,4685981958111276613694),(1466,76471605598141849628164254),(1467,14093884491596093415511),(1468,1657393389933281360),(1469,38388006873149807222235158),(1470,136905372475573),(1471,136905372786881),(1472,140204444229816),(1474,13577312604387119996969),(1475,1148557009912447198),(1476,11363464597822077575204),(1477,1148549312391143607),(1479,15705358435),(1480,136904701190297),(1482,9445881516149851144379),(1485,102266796671027),(1486,140203236450487),(1487,114856808354493030586097756),(1488,9445881516151394648251),(1489,140204444623079),(1491,106115154305177),(1492,16107151469),(1493,616563659809352239834249511062),(1495,139103053717676),(1496,544968543952085028),(1497,4685914399167117451317),(1499,1720444882482815007),(1500,1040435979809480854),(1501,136902687924276),(1502,14094177265709348806766),(1503,11585127268431583174682),(1504,1040435979876753577),(1506,4612194985665668546608),(1507,196819964190758),(1508,13422485529),(1509,616565171888968467605315977368),(1510,1053964920901877919),(1511,136902688047273),(1512,1058450378654703779),(1513,1720444883825385566),(1514,4612100385330925314068),(1515,210564866211900),(1516,7416460405278793474198),(1517,855787295844130979),(1518,8781708644858772078762),(1519,1053958868621434964),(1520,1153060608667033787),(1521,1058450378654703791),(1523,136905372475561),(1524,1711436585461702716),(1525,1139539913106489500),(1526,1071985918360535210),(1527,1067481766225600674),(1528,1139539911093215405),(1529,132507057873052),(1531,995399983871516829),(1532,9445602264933326889115),(1533,3088747),(1535,7416419872882147139732),(1537,1058472920455176358),(1538,129758144356522),(1539,77378373745326615895974041),(1540,38387564232380471656824873),(1542,594281345040986337933551771784),(1543,1603410122285318257),(1544,16644636824),(1547,1139547610761666747),(1549,1153058407294771353),(1550,7600900822769125843102),(1551,1720444882952609847),(1553,13135135721761327120452),(1554,14094177265709348806750),(1555,3800470667685737717801),(1556,1121513969188085945),(1557,136901345747016),(1559,1144019870682701883),(1560,1085498367583789254),(1562,1085498367852232860),(1563,8892402629444485013660),(1564,1071983718196175011),(1565,131403384914083),(1566,122606352302232),(1568,959372835851509917),(1569,109411956125732189210689578),(1570,96718677547955176495046704),(1571,1044957722989633672),(1572,140202699579566),(1574,139652608213087),(1575,864790095776915513),(1576,15906611389),(1577,11437553315291949621270),(1578,126458065084500),(1579,495452587550982185),(1581,14094370921041806483550),(1582,140754200043673),(1583,911181903994965917928767979572),(1584,421968579764885573702909716409178833223698),(1586,1153060608600088769),(1587,4685968444563615342645),(1589,140754200355017),(1591,140754199961753),(1594,1153058409979633848),(1595,810740296265965623),(1596,206716306628649),(1597,38386272807148185243189276),(1598,508965585322131497),(1599,7084378473507591471240),(1600,1445725306756800571),(1603,314474552268048828302413512757),(1605,13208440772759499759657),(1606,11363487112521276825641),(1607,11363460092572981370921),(1608,968378385838825625),(1609,1607854893543809118),(1611,1693459025088544889),(1612,1603340845535633449),(1613,13171227499348166475796),(1614,855784546662342809),(1615,139652339769439),(1616,131956831412335),(1618,572019282264440900),(1619,1085498367583903945),(1620,1085496718383702214),(1621,1085496718316462281),(1622,623996741687014832859635843196),(1623,195726291075108),(1624,76473450488743443375235225),(1625,1657421977235587152),(1626,11363577187812761837597),(1628,911196413097328906852962713665),(1629,1040449724778659998),(1631,102266125508775),(1632,131957100691567),(1633,131957099847791),(1638,563012082740985892),(1640,1135024762163732553),(1641,1153058397630144553),(1642,231453774766133),(1643,77078319276467674605420734),(1645,1878052727767515162),(1646,136905372541112),(1647,1153058409979240617),(1648,1153060609002799285),(1652,1085496718383702182),(1653,1720444883556851791),(1654,8560194582591139291289),(1655,11363464596172608577555),(1656,9408681751889541669027),(1658,140204444229785),(1660,7342868654175400082033177663463522),(1663,1148554810352263390),(1664,995398884292640925),(1665,209469045489723),(1667,139101912670389),(1668,8560325195776761823368),(1669,959370087072440473),(1670,1121513417821560985),(1671,69822948220969),(1672,140204713124024),(1673,3136257265096450080786),(1674,1148554810352263352),(1676,7084378472408079827080),(1678,140754199847065),(1679,26106159122),(1680,544994935116832809),(1681,93696436785893249061896230),(1682,1062978720179380399),(1683,115463853326510728799469615),(1684,1148547113099509926),(1685,1080995314088116392),(1687,869299194237984938),(1688,1139516821349032106),(1689,66527634587698),(1691,229256563843149),(1692,14021128846211247677481),(1693,616566079247609626062098907298),(1694,1121528811856863416),(1695,12080046131),(1697,918840439003775129),(1698,20871700530),(1699,37783396267787765082898452),(1700,70730646814490666866311206),(1701,9372022455321329320094),(1702,136905372278937),(1704,8634040102381658767419),(1707,1139513522209980564),(1708,229254751510547),(1709,229254751494163),(1711,37782916652445147639250992),(1712,1035932928931324066),(1713,968380035307593881),(1714,1148557009375445182),(1715,1720444882751512638),(1716,1153061708312830135),(1717,896282853212880934),(1718,1720444883825385534),(1719,9335034398176925941915),(1720,1720444882751307807),(1723,14093884491596361850967),(1725,1153061708111863998),(1729,1062978718233215141),(1731,1720444884026613847),(1734,954864288220348568),(1735,136904768413877),(1736,8855491124149307170868),(1737,209463542210613),(1740,544997684500004920),(1741,11363685296194319745077),(1742,1148554809680863401),(1743,1153061708514205871),(1744,1148557008704118959),(1745,1153061707239137439),(1746,1135043461243666541),(1748,1153060608600146101),(1751,136904701288617),(1752,1067465274222354596),(1753,112162871140533),(1755,1062978718233223331),(1756,954870333856481429),(1757,8486331036854419472534),(1758,886441843551989962457528729658),(1759,1630365194897940554),(1760,1139515171880214698),(1761,77380144857966264442167465),(1764,70126220757666046120501384),(1765,1711470125062791276),(1766,29621892593281207156228121),(1767,37782916823580283876319273),(1768,1711436585461571669),(1769,195721459228708),(1771,11437846116887895146534),(1772,11806407135271785529389),(1773,1139543211641413813),(1774,108207494967681382668419178),(1775,131405465313438),(1776,1657386792527847503),(1777,13909408017268712341533),(1778,1711436585125814331),(1779,1720444883556638767),(1780,1040437629546848425),(1782,1720444884227645487),(1783,911225422852338103480599773232),(1784,563009331411722281),(1785,855786744746107034),(1787,93696215424967663082061846),(1788,136904768413849),(1789,1769983379275210796),(1790,896301837887633380293108015195),(1791,8670956115124821655739),(1792,572023680512041015),(1793,1153060609002922204),(1795,4685981960308353646633),(1796,4685968447310448222249),(1798,206716306726953),(1799,94569275646117),(1800,103366442524709),(1801,1878102211830980715),(1802,1121528813870047413),(1803,6641602579141110317219),(1805,11216124833512066236456),(1806,4686036005154961473596),(1807,136905372541121),(1810,11437233557519181594646),(1811,7822248249101296885912),(1812,1148557007965921461),(1815,855785096552456355),(1816,1071986469458370723),(1817,1139540462862295221),(1818,11476992165),(1819,140204444549313),(1820,11437553318590417379366),(1821,1711436585125765173),(1823,959366237774971033),(1824,11363577188362450542617),(1825,968374537346662553),(1826,1148520721666203814),(1827,119860593524939),(1829,11437553315291949621286),(1830,1878059875398279223),(1831,1148524020133961894),(1834,1044948926493917320),(1835,139649251500085),(1836,98967321829435),(1838,70125113998057619821199513),(1839,1139541563380416668),(1840,8560244123836442230920),(1841,116558635663509),(1842,8855513644349823500479),(1844,1153061708111732943),(1845,1153061708111470767),(1846,1076482920313839767),(1847,1603413424444440776),(1848,767580859659038056000489144342),(1849,508965588677738546),(1850,16107839691),(1851,8560118005452542083121),(1852,195720318345284),(1854,7084410014100092207255),(1857,819738698890780713),(1858,563009333626634290),(1859,1062978718233108643),(1861,819750801170038951),(1862,616566079173746092972782928038),(1863,1148557008972718273),(1865,4686036004055584088123),(1866,4685968444563615367218),(1867,810731501515251764),(1868,1860056472474886203),(1871,864788446912536744),(1872,873787398823288983),(1875,96718677764131257546375213),(1876,140201558532279),(1877,72845197051658138817970329),(1878,1612406321725628489),(1880,963877533245440151),(1881,13171484235866833428521),(1883,119860459299015),(1885,9445872505651323117724),(1886,136902687924377),(1887,77078319276470424458231998),(1888,210563859537958),(1889,8855482103757322895496),(1891,1148557009911996569),(1893,9298154414233064259749),(1894,126456052383783),(1897,7971749568271332106519407185068050),(1898,623996741834759925533552607300),(1900,544989435344150581),(1905,1085494517682479270),(1907,1603343596663513133),(1908,11437553318590417281059),(1909,7896071247043240837177),(1910,869297544769233062),(1911,1148544912465576102),(1912,1744982),(1913,120960574455877),(1916,139101912670395),(1917,1148518522038804630),(1919,1153061707843092655),(1921,777476521143998996752282116146),(1922,828761848581218365),(1923,1139547610694721729),(1924,37783101309035419548426281),(1926,140204444623049),(1928,864791194214801465),(1929,631420149132809441467375648930),(1930,136902688039081),(1931,136901614297225),(1932,160950945671164982053787009060),(1934,1794210),(1935,1071985917487956135),(1936,9445881516147971907742),(1937,1148548761762881719),(1938,140203773452446),(1940,9445881505703886594222),(1942,8781695141206379913374),(1943,92370051023005),(1944,11437846119095172792358),(1946,1148549312122904759),(1947,37783101322573157069447209),(1948,1040435979809628329),(1949,1040449724174753942),(1951,633898146676441610717519790248),(1952,131407411994782),(1954,70126220802706441380372646),(1955,869298094726373530),(1956,1085494517078212766),(1957,113262516986039),(1958,116561655562361),(1961,7932969250889076621465),(1963,4169459615445604016169),(1964,860287595661549730),(1965,9408897951063156121801),(1966,1148547113099706558),(1967,4612231016109069238325),(1968,1153060609002479789),(1969,1053941277240696884),(1973,117659959255191),(1975,102815747006615),(1979,76775645036653097337471014),(1980,13423018069),(1982,2031835),(1983,9372081033455854944440),(1984,10201260117),(1985,14363033752),(1986,139654084739197),(1987,139654890127590),(1989,9371900854832117121108),(1990,76776124715054914449670331),(1991,623996742056138889707432247420),(1992,74962256307203669542961260),(1994,76776087758510867172016166),(1995,1121499673456353444),(1998,959372836119945369),(1999,1612349146919657510),(2002,7121267470700773654676),(2003,13208949749344904855720),(2004,16644751560),(2005,14228717720),(2006,129758144225455),(2008,1720507014486941758),(2009,309508586679025420711510655004),(2010,846776247090618516),(2012,1053947874310463552),(2013,968380584794800279),(2014,11585325427914699063322),(2015,140754199961769),(2016,959373385405841557),(2017,136905372475575),(2018,103366643802266),(2019,279794096210731191758800437289),(2023,76775977100566077822804142),(2024,206716306726967),(2025,918837140468826260),(2026,579420623001267815917592363094),(2027,139104932602009),(2028,139104932602039),(2031,76775497467182671778463902),(2034,824258248618221716),(2035,1153061707239121071),(2036,824258248953856148),(2037,121508182917277),(2040,140204444229813),(2041,113262516879511),(2042,16644792534),(2045,100063678767157),(2046,959372836052836505),(2047,1121502422705283220),(2048,1080992568865448047),(2055,8228211731660604350630),(2056,106663500767381),(2059,9298240003516906070080),(2061,1144046262788341919),(2063,55617081735402543207702664),(2064,140204713124072),(2066,229254751543351),(2067,7121150361716091158664),(2069,83568722632727),(2070,864793395117137981),(2072,14094366441083625750655),(2074,76775645036653102035697758),(2076,1121499673590669460),(2077,1058450378587398298),(2078,13577366650333441122352),(2080,927842140230459543),(2081,58035302341014279319945266),(2085,14363033800),(2087,10201260105),(2088,14362542153),(2090,138554573168797),(2092,14020088508102268690485),(2093,873798943896707223),(2095,9371810780639740698727),(2097,508965585456373801),(2101,15237262836703349227542),(2102,14094393464882962882654),(2103,1053959970750283861),(2104,1148554810351902895),(2105,9445818463006825767088),(2107,13422764117),(2108,14228717689),(2109,954862088324022309),(2110,138554169589859),(2113,1153061707239137467),(2117,100063678767145),(2118,100066833408057),(2120,208922913775708),(2126,100067638714425),(2129,756688308402659385),(2131,1603350194001715241),(2134,1612358492499599401),(2138,113262651236539),(2139,104465954168871),(2140,77380439798676170632134808),(2141,4686036004055584063548),(2143,14316384837781590286364),(2144,68726657818669),(2145,4612194981814492168239),(2146,1153061708111864023),(2147,8818115693112566972478),(2150,752167665607172152),(2151,13355938164705535516714),(2153,623993415739049336377846349980),(2157,14361993289),(2158,6973698017312745242760),(2160,55617340003330373889319048),(2161,14228070425),(2162,14228324473),(2164,9445872506752915439803),(2166,873797844385079445),(2168,1884259),(2171,131957301846222),(2172,15704498285),(2174,1711496514147663997),(2175,1153061708312797359),(2177,1711473423597674604),(2178,1148539963321016431),(2179,140203907358895),(2180,1121528811856863385),(2183,140201558548671),(2185,1148554809949536449),(2186,860288694569083016),(2187,76171108344352201986490524),(2189,36572404385815282674188308),(2190,1080995317913796767),(2193,1053959967663104073),(2194,1121523313560445097),(2195,1616893433443491947),(2196,14698578120),(2199,1153058408167383113),(2200,1139539913106489517),(2202,14362935381),(2204,1711473419906588731),(2205,7158165462447820128407),(2209,77077913330979721121816729),(2210,7084387492799594766439),(2211,52178243255081260601996605983754985491),(2213,231454446247972),(2215,1153058407294967977),(2218,1148554810351870127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438909 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5c6d28fc314fd 0x1e3c442898b0f52 0x262c1688fb913f6 0x448a442c8850f52) (w 0x34624c5c61701d2 0x24843f8c0650fe2 0x337400d89111316 0xb146d2878f1ec6)) (q (w 0x185c47f82d30572 0x1ea444282af14fe 0x24940748cd09317 0x337400d89170fe2) (w 0xb146d2878f117e 0x228c48282d30572 0x22141578a7f1316 0x22fe38f8a989147))) (q (q (w 0x3692482c3990a11 0x2442492c2cd08b2 0x185c490498b8c2e 0x1ea44928f6293f7) (w 0x251444288a314fe 0x221445f8a7e924b 0x24b245fc9251146 0x13ec70e46178c2e)) (q (w 0xdd41ce85530b66 0x383c20a82a50a1a 0x194193835b042e 0x262c4fd88b31a16) (w 0xb043c785290a4a 0x249445f8da50f52 0xabc44288a3128a 0x17d22d9c9450c2e)))) (q (q (q (w 0x1af635e9073155e 0x21c35e83cb0511 0x14246b0814b120a 0x35840a58b6f1c86) (w 0x183c2d985091c86 0x228c44282af14fe 0x22fc6d282c10f1e 0x16ce49289450f52)) (q (w 0x390c35ec19712e9 0xb043c785b3141f 0x24943d488bf1b4a 0x342c4b58945110a) (w 0x249444282af079a 0x137a1e6c8a3117e 0x27ea1e5c2170796 0x262c1e58d0b0a5e))) (q (q (w 0x183c1cc83cd0d66 0x24945d389d3055e 0x3694160878f1146 0x22144a287a9117e) (w 0x262a1e5ca7f0b66 0x185c01a873f0a52 0x274c1e5850903ca 0xb043c785b3174e)) (q (w 0x1ea449288bf1b4a 0xabc44288a3128a 0x9a40d942c194fe 0x24403689308367) (w 0x1b606380c9019a 0x11921e5c6ab01f1 0x13145d043cd89c2 0x390226fc71308b6))))) (q (q (q (q (w 0x25d2270c25f145e 0x2aa294c2e1037a 0xb7468545b380ba 0x22942758a488c2f) (w 0x215c5978df11136 0x22d447d90f9130a 0x1c4c2f5801b0fe2 0x3f0c2d786cf19ba)) (q (w 0x229a359c2eb18de 0x3534087888b1be2 0x1acc87c8459118a 0xbdc6f888388e7f) (w 0x337404a82ff1116 0x1acc39f9109118a 0x3f0c46746b3a1f2 0x1e3e42e8d868e7f))) (q (q (w 0x3dbc5dc47a9963e 0x78c3ed8f4b006a 0x20e669284f11b6e 0x239242ec5e514d9) (w 0x5f40d548859cb2 0x21b415f88a682fb 0x3cbc6dc486d9d06 0x228e4128d8d008a)) (q (w 0x240444f897b1295 0x14ac57a886a914b 0x20dc48b48bf8846 0x20643d088bf1122) (w 0x22fe2d18753157e 0x225449990f91b9d 0x8e47f948bf917e 0x41608288ac918b)))) (q (q (q (w 0x22dc4538c7700e5 0x38c32f40739156 0x1ce3788072914f 0x1c0c38283a91891) (w 0xf3c74f86b6922f 0x2ddc5988a70879f 0x1640009146924b 0x2d945ac8b429267)) (q (w 0x27ee2f38ad29317 0x2622512c6650c0d 0x28b6467894715ce 0x2abc4e684cb0c19) (w 0x32446dd81e31e96 0x262426a49cd810e 0x20fc40c8a0b16b6 0x178c4e444d5908e))) (q (q (w 0xbdc3f84a2f9282 0x11362268b848fe3 0x209c56f8859105e 0x11342db4a498b4a) (w 0x2164226c80d105e 0x158a527c5a510ae 0xf1c467837511e6 0x179444c82d106fa)) (q (w 0x11343e74a5f824e 0x26844bf8a5f0f9a 0x156c5278af3067e 0x24dc52484570aba) (w 0x179444c82470b4a 0xdb44c18826889b 0x1694226887b0fe2 0x192c4a2890d11f6)))))) (q (q (q (q (q (w 0x28bc2f2801b0c92 0x22d2226ccc114fe 0x226447d87cf8822 0x17944a0844d128a) (w 0x3c22226c93f1982 0x25047f888b50596 0x28be32188a911ca 0x28bc524ccf510f5)) (q (w 0x179444c844d0662 0xcc649f89451982 0xcc61988cc30b61 0x1c341b28a5d00fd) (w 0xe742f98b1309e2 0xd426788f9074e 0x2e1c3868a1d21fe 0x226c3af88fc80ff))) (q (q (w 0x3c62226c8a50c8a 0x23fc0af82470652 0x9842268953113a 0x178c52e8d910e32) (w 0x1c341ce837500fe 0x190c47c83a711ca 0xcc43868fbf0662 0x2b9c198870d18de)) (q (w 0x1136104883280ff 0x1bac37488d105e2 0x1a845ba8351187a 0x2296019870d00b6) (w 0x11365d78c510899 0x24fc46790631169 0x1fc2f288d19132 0x43c32c8350945f)))) (q (q (q (w 0x4144517805b06a3 0x178c2f2807f06ca 0x1c3450e8b87049e 0x196657386430662) (w 0xd9402d83511149 0x206c45643518e1a 0x24444488995118e 0x19644a048a59226)) (q (w 0x2e1c1278351114a 0x2b9c47c870d143a 0x179403f83310c86 0x30e44ba407f8bc6) (w 0x2e1c03f8c490a32 0x3304198864315ce 0xcc639186c900ff 0x2c921a8c2f10d9d))) (q (q (w 0x1fc36746598f0e 0x1b4617886d0914b 0xc2c3b880b90a81 0x416449f430b8e9e) (w 0x22d420888988a83 0x251417b82ff1282 0x4084573474f91f6 0x1d3e03f874f115b)) (q (w 0x190c3a787f507c9 0x2b9a1f2c8a51982 0x1fc1f286c90e2a 0x1fc6fc905107cb) (w 0x413c486474f921a 0x2e4408788d08feb 0x1d3c1f287f52096 0xf9449489411982))))) (q (q (q (q (w 0x1fc45689448e9f 0x65c2788f828feb 0xf944d486430baa 0x2296660874f00fe) (w 0x1fd41de86d50661 0x2e7c0ca88568663 0x93c2a64195877a 0xc2a2a6c033005e)) (q (w 0xc2e75389af04d6 0x15e44fa841f0a2d 0x1f2418583750e16 0x1fdc3b9873d06fa) (w 0x215c428885b0f62 0x192c3248b6500ee 0x24fc467893710f6 0x65418280c70c86))) (q (q (w 0x91c3fa874f00fe 0x3ecc36c41959282 0xc2e3e6885706fa 0x71207bc0f71571) (w 0x9ac134897f02ba 0x1d6c07b85b70b72 0x2394185854d101a 0x6542ba855b0aba)) (q (w 0x21ec32586490b4a 0xf9449f88cf126e 0xcc40638941048e 0x5c1de88a510e6) (w 0x1fc660874f14fe 0x3de3fa86d50c86 0x330407b858f0f9d 0x22643fa89410e9e)))) (q (q (q (w 0x23ec38a8c6a81ef 0x1d3c66080f715ce 0x15042d28d9281ef 0x23ec4678bbb127e) (w 0xeb489241959b3a 0x1fc5738195038b 0x1fd43a78cc11282 0x1c8c635407f81ee)) (q (w 0x1fc1f2892881ef 0x6562ce893c80ff 0x1a62185cf4b0639 0x30ec34643318f1e) (w 0xeb62c3830a86fb 0x181c30584cd0901 0x78c4d28ae087cb 0x45c46e448189e2))) (q (q (w 0xb7c49c88a28a9b 0xf9460283ac8aeb 0xeb627784f103c6 0x2c82020ce270081) (w 0x15b45d7835703b6 0x1256465849486af 0x1c6c30086a103d1 0xec397459d86be)) (q (w 0x11ca2dbc8270a0e 0x1ee42db8489080e 0x88c329810112fe 0x215c3f986f30dee) (w 0x187436b88511416 0x16747c345b78a7e 0xd461a885e30192 0x42b4330838113ed))))))) (q (q (q (q (q (q (w 0x1bcc24a86f48b3b 0x1c8c6358f86892b 0x1594377460186a2 0x1a8600583e48c97) (w 0x1cbe0f29041054d 0x1f0c3a28199068d 0x1b9a0ccc7510e9a 0xcb45a54745a1d2)) (q (w 0x1e3e2ae8b4a8e9f 0x1f0e51389871281 0x1b3c1578d9b1069 0x26141308a550666) (w 0x8fc3e185eb144e 0x200c378826f060a 0xdb45af423f94aa 0x2ea3e1ca270daa))) (q (q (w 0x2a344a0402b8056 0x2f9c44c47c9944e 0x1b4c27447cf82be 0x334c44c85eb19be) (w 0x23ec38f87cf1712 0x8fc52a83330f92 0x222c15a886a847f 0x16c215ac26f10da)) (q (w 0x16c63e184e9847e 0x19d211fc23f128d 0x73c30484cb09d6 0x1c141ba811f1346) (w 0x2ea43898a9f0cce 0x43e43cb85b10c1e 0x8fe11f8a271c76 0x289c71d82610b69)))) (q (q (q (w 0x2a1c01581488b6b 0x20d405d81011346 0x38ec3cb826100a2 0x7542ab8a270ac2) (w 0x1dc43b387951266 0x112c22387330ea2 0x38ec24c879704c2 0x289c19986db01ba)) (q (w 0x17dc52a833304fe 0x9845138e3b21f2 0x13c68f90be8057 0x38ec24c88350056) (w 0x9fc51386db01ba 0x16d452a82610666 0x2ee26083f68057 0x1b640a983271f2d))) (q (q (w 0x37640488510b72 0x1b5c1a086270ea1 0x156c3a841018db6 0x176a080c1010aba) (w 0x127c30541499e82 0x9fe5fc865e83ab 0x297224cc71f18e9 0x6c3f8810f0e36)) (q (w 0x19d61af858a8b6b 0x1b4e1288189203d 0x193a3b8ca011c7d 0xbe475547c39892) (w 0xbec50947c984ae 0x2f545c889b88f9f 0x408445a894506da 0x17946ce88fb1b5e))))) (q (q (q (q (w 0x62c06384f1123a 0x233c2f286770baa 0x2f623fac67710ba 0x20ea42ec12f1d42) (w 0x17b46e1483b9d6e 0xc418583b890db 0x25d44b543b9805e 0x1c340ed86ef175e)) (q (w 0x2f44c683bf0e0e 0xeac18f831d17a2 0x22647668b24877f 0x2962445c8fb1282) (w 0x228e0c88f3905b6 0x22da0cac1951169 0x2a0a205c8bb0816 0x78c88b48a584d2))) (q (q (w 0xb9c0de48ad934a 0x420c1138c48837b 0x84462442278692 0x2c8c4b1895e8423) (w 0x10e43e248c78bc6 0x274c79648cb8bce 0x355a499cba71227 0xd249ccdc11c6a)) (q (w 0x1f444c47098e12 0xf9c104825a92c7 0x1dcc58d85b687cf 0x14d436b88511416) (w 0x258a29ac5570c3a 0xd740f445b7a116 0xd745f549638e3a 0x1b6c477435d86be)))) (q (q (q (w 0x41f2477c3270692 0x1b6e51388350db6 0x289c36d826711dd 0x154c19386c51082) (w 0xa347fe849f1b06 0x85c20a850d18a2 0x1941778abb1f3a 0x85e2db88cf12d2)) (q (w 0x7a4374813107cd 0xd7c177871112c6 0x96c1f389968db7 0x176c2f843e786be) (w 0x27455788ef89a6 0x10d41dd845f08c2 0x151c1ef49698066 0x176c30585479a56))) (q (q (w 0xbbc21c8e0f1c6a 0x28d24cbc35f00fa 0x226449e893f15ce 0x127c4b4899706e2) (w 0x15c401384a50952 0x1bbc55d828900c2 0xd7c46782ef0d86 0x1f410b84eb0db6)) (q (w 0x54c5c7880a80c3 0x10e42a385da86e3 0x12ac253896906e2 0xa241068d431c1e) (w 0xd7c2db86c31576 0x183c10b84eb0db6 0xbbc1f386df06ba 0x1352030c06100fa)))))) (q (q (q (q (q (w 0x370411d86c50c86 0xf7443b90ed029a 0x107c21c843107a6 0x167c01a852103d2) (w 0x13ac36d88cf0b6e 0x4bc098807d042e 0x2aec04d835f0512 0x311a11dc06105de)) (q (w 0x10d455783bb11de 0x28c04d823b0066 0xbbc3618abb0512 0x1841af821700fa) (w 0xd7c10b84eb12c6 0x85a030c21709e6 0x26c145423b89e6 0x7b42fd409b8a42))) (q (q (w 0x1e5441a8bbf0626 0x12fc630802d007a 0xe146298d27020e 0x1e5c1338989183e) (w 0x239c3eb888c83db 0x60008c608627 0xe140f68107097e 0xc4c1338989183e)) (q (w 0x2064505899116b6 0x1b144208847107e 0xdc64fc884086bb 0xeee20f843906b9) (w 0x21046de81ed128d 0x264450588471032 0xf7a1e9c6c5107e 0x1c2a1eec3e30d62)))) (q (q (q (w 0x5a46a144a99a56 0x85c17789750512 0x70430683d2897f 0x13562cf84cb09a6) (w 0xe7c2f8846d1dfd 0x13542ca8c49220e 0x28c46e8e610646 0x143c04a86c3025e)) (q (w 0x14644ba813b09ea 0x3e3c53f8b4c8147 0x230c37e846d03be 0x16546248597220e) (w 0x1352236c36d0d86 0x135609d88dd0646 0x1a9c653860707a5 0xf8c1ef87210d5e))) (q (q (w 0x11b426a811f1512 0x143c04a86c30146 0x25d40a5814d0276 0x2a241dd85208147) (w 0x47e2878095010a 0x17c41ee862d1fbd 0x107c290809d1cc2 0x143c04a83d306ba)) (q (w 0x1c8446143bb8d86 0xc8c1dd84391e92 0x94361811f11ba 0x47e0a5814d0276) (w 0x4ee21c8f250bb5 0xeee38b86f90e11 0x10d4557809d1cc1 0x443c25483de813b))))) (q (q (q (q (w 0x4ec1dd85f1013a 0x1c090409d8d86 0x2741d080851512 0x5340138025023e) (w 0xa0c42040078296 0x1c2c36283130cfe 0xc8c01a835d073e 0x237420f8439086a)) (q (w 0x28c003812f0136 0x13d4144828b029a 0x1f4177809512ea 0x13ac28788cf0b6e) (w 0x9411d8061042e 0x2d2c4a24007897e 0x8ec003832706da 0x85c27585b700c2))) (q (q (w 0x1862f3867a800f 0x26e30684cb17b9 0x2761aa8d0103d1 0x240c4508c2711ad) (w 0xebc04740a391da 0x193a08fc9ef0ac6 0x24d415241218232 0x28c4a6413b8552)) (q (w 0x85e5808dd28147 0x28e4a685a30145 0x8ee6db849f0d41 0x2552141c32b0e9d) (w 0x75435043139ba6 0x183c87c81d5829a 0x154c0b38971169a 0xd765978b6a8657)))) (q (q (q (w 0xa7603b82bf0539 0x13e3a6804f0e61 0x247c47e86971135 0xbfc09b439f92ca) (w 0x1cc2d1839e826f 0x412c4a08947026e 0x1ec4251806f0eb6 0x251c62688e310c6)) (q (w 0x22d21cfcf83026f 0x103a1d0c9431376 0xebe15482a702e6 0x25521e9caf312c1) (w 0x25fa1eec07f12b6 0x95441943e38f72 0x95652886ed175e 0x93c01a8fe70e0d))) (q (q (w 0x233c03b84a2881f 0x196203bc87b1252 0x21ec47d88990022 0x21cc4a0890d1bae) (w 0x11b633c860c8023 0x96206fc02701bd 0x13c212cc0330ce6 0x19343d442038406)) (q (w 0x12a63088ddc8947 0xeda0c6c18d1531 0xf8c23944bfa036 0x13560f184f087c7) (w 0x14667e08af91d61 0x26b225fcb8b097d 0x1e140c142bf857e 0x3c41b341838eb2)))))))) (q (q (q (q (q (q (q (w 0xcc017824e81e3 0x1c0c25f870686cf 0x12fe2488a9f1cd6 0x3c8408e81191755) (w 0x1bd22a3c3a722aa 0x78c70b45979d82 0x20e42788633032e 0x2487645b780b6)) (q (w 0xee473180e311ba 0xa2c1448e350646 0xd4c3518bc48773 0x91c6af45fb864e) (w 0x9fc7a346598c3a 0x9fe1728a6f0722 0x420c11381211151 0x48617887151446))) (q (q (w 0x89e37483b503d1 0x2b233dc2e717fd 0x311c0b5824f0226 0x105426e84668cff) (w 0x72410281ca8d2f 0x62482d85b2840b 0xa472a8413040a 0x16ce00a82e70d2e)) (q (w 0x2ac68c86d320b5 0x187c690469785ce 0xa0435f833b0332 0x57c401833904fa) (w 0x13403288b50822 0x2544b6844512d6 0x294c16986c3147a 0x211c3c6884114aa)))) (q (q (q (w 0x2402146a39c1a 0x43408a80ac8087 0x1a9e0af8a14821b 0xa3a1e6c4370799) (w 0x25c45a583270656 0x13c44a28553034a 0x25ac03284ed0406 0x1b0c51e896d000e)) (q (w 0x5cc1338f028657 0xc9c798858d11ca 0x1e5c467828f1fa6 0x1abe41f89911082) (w 0x1ac630783e521f1 0x1abc0a98e350b7e 0x25c4362884114a6 0x26f42df46af834a))) (q (q (w 0xa3c30781530d8a 0x1abc4a28d070dde 0x13c42778401082a 0x25c419584ed0a1a) (w 0x28f4032896d000e 0xcae0d286c312d6 0x341c4a286b109f1 0x185c1938401082a)) (q (w 0x1947f28e3502a6 0x69419584ed09de 0x1b0c4b5896d147a 0x43e410b893e8d5f) (w 0x314410181d5128a 0x13b4357850d0aa6 0x3f94412832702a6 0x694195877f0c2e))))) (q (q (q (q (w 0x1b0c4b58a3d00ca 0x7543b8889883ab 0x7563618a3d12d6 0x85e03180ed17fd) (w 0x25ac5d78b611289 0x23ec164832b8aa6 0x1abe36181d5116a 0x852358c2c914f5)) (q (w 0x197c3d1827d0646 0x82c35889450c96 0x25ac0a981ff041a 0x1b0c0ea88b50592) (w 0x17b412981cc8c97 0x239477c8a6a8d63 0x168c76c8947119e 0x5cc49e8a711c4a))) (q (q (w 0xb240e681c30bce 0x81c3de8322839b 0x264441a81cd042a 0x211c41f85a31032) (w 0x24f432f80df1082 0x122c2f38f7d0d8a 0x1bc32586b11282 0x22d447d82c90aa6)) (q (w 0x1abc013804d03aa 0x25ac10b8d190a16 0x1b0c51e896d002a 0x27241df8946839b) (w 0x29d453b821521ba 0x291440c883502e6 0x107c42088470b46 0x1184362893d01be)))) (q (q (q (w 0x122c27385e71efa 0xc401386c31282 0x85488d88e4840f 0x1ac40ff820b0642) (w 0x4d4088810d040e 0x142c35781cd015a 0x23ec1648d19009a 0x85c00a81d5116a)) (q (w 0x25b4361896b147a 0x27844cd90f8821b 0x110c539881514a6 0x546768e55083e) (w 0x1bc8354111927a 0x2ac40488cf1ff6 0x104c28585bb0d2e 0x251406f81110802))) (q (q (w 0x22d449e85a31452 0x5cc4b5821703aa 0x8340ff81530f92 0x28f42f680150d62) (w 0x446086896d0d86 0x17b408883cd0149 0x1b0c51e896d002a 0x18245754111821a)) (q (w 0x1ebc26084c714a6 0x1bc21b829b08ca 0xadc42e80ab006a 0x1004209850b04be) (w 0x7fc0b2820d02e6 0x3974102848b119e 0x542f389fb031e 0x4d64a08251004e)))))) (q (q (q (q (q (w 0x168c12f82b712ed 0x1c441f0418f927a 0x70c1c88972839b 0x2494633817311ca) (w 0x7344a38c4d0c9a 0x25b400a81d5116a 0x250412886c3147a 0xd8449489370b46)) (q (w 0x7340c788ce839b 0x4d449e8f7d01be 0x28f40ea88b50222 0x4344b686c312d6) (w 0x215c139914a821b 0x210c30e86d71d0a 0x179c4a0893d0b46 0x105425284670bda))) (q (q (w 0x4345d78029128a 0x75445a896b042e 0x1b0c51e896d002a 0xabc195410d8aa6) (w 0x28f408682f911f6 0x44636181d5116a 0xdfc5bd8a0b0a25 0x31c56e894710a2)) (q (w 0x75445a894501be 0x4d649488fb0aa6 0x30d41fb8eb719d9 0x179c00a83cd0cca) (w 0x2954100897c831f 0x21041f288e50b1a 0x122c36284130e5a 0x24fc2f3898d031e)))) (q (q (q (w 0x542d185a5127a 0x63e011802711f6 0x7364a38c4d1765 0x1eec3e6818f12f1) (w 0x97c47d82af0762 0x15944b681d5116a 0xb9c4678111026a 0x25ac51e810d05f2)) (q (w 0x5cc4cf410d8d86 0x83472e81c30bce 0x35dc4318b2f0dde 0x24fc3758711128e) (w 0x9441b0894117d6 0x25b400a82f90c6e 0x1b0c0868023147a 0x2c82088c929126e))) (q (q (w 0x13c44678ef903ae 0x210441a825f042a 0x8c01385a50d8a 0x75445a82c912d6) (w 0x1a8427841358d86 0x9c5f5898d0402 0x4d449f418f8046 0x23ec4b5810d031e)) (q (w 0x25ac27686c30222 0x1b0c7fa41118d86 0x2fcc33e8f86826b 0x76474387fb08da) (w 0x3134523418f8046 0x17440e341ff928e 0x8242458ec3181a 0x59474387fb17e6))))) (q (q (q (q (w 0x13c40c78023004e 0x1b0c4b58a3d002a 0x11920b2c11112da 0x59475b8ced0176) (w 0x1b0c51e896d002a 0x13c205dc135004e 0xadc467839d1c5e 0x2d7436288fb055e)) (q (w 0x3e1c30e82751082 0x17b42f38941127a 0x25ac0ea88b50176 0x4444a2896d0d86) (w 0x1cdc6fd879a8177 0x2d7420f82130492 0x21045a18f9f207a 0x272444188151056))) (q (q (w 0x17b42f38941127a 0x59649f85a51132 0x26cc6cc8271160d 0x16944a0848b0802) (w 0xe648a184fa831f 0x23ec0b985b3178e 0xb24755867f119e 0x210436282af056e)) (q (w 0x24fc00a8883102a 0x540c78253127a 0x43e449f8023004e 0x97c6e488ce831f) (w 0xcf457988570eb6 0x94c1e680a511f6 0x13e2103c5a5002a 0x26cc6cc827304e2)))) (q (q (q (w 0x81c4a0848b0802 0x43e42d28165031e 0x4d449b80bb127e 0x28f400a81d5116a) (w 0x7ac4b686c312d6 0x22640888945004e 0x3df40b289368177 0x1ed440c85148223)) (q (w 0x97c15b86c10ea6 0x62449e88cf0b46 0x22d427881730316 0x25ac494889903aa) (w 0x234c1b541358d86 0x24c17c80f50236 0x24e33d8bff1ed6 0x3aac015823d14d1))) (q (q (w 0xb247af894111ca 0x28407088fb205a 0x1b5404981230262 0xac3e58ae28127) (w 0x38447d88cf11ca 0x2a481382e70246 0x13c400a80930156 0x10540148063026a)) (q (w 0x4340ea88b5147a 0x25b4361896b1132 0x97c6a340938176 0xbe417388fb119e) (w 0x35ac52640a1855e 0xe82054c01509ba 0x44540db83df064e 0x110c01a8ced025e))))))) (q (q (q (q (q (q (w 0x2846a388fb0152 0x24f4467825f056e 0x5cc0c58189030e 0x143402680150d86) (w 0x2b046e540a98016 0x36dc30e80e1842a 0x17b473a90f71282 0x542218ced149a)) (q (w 0x3d62d185c10016 0x183c26889d901c1 0x137423b84af149a 0x38600a85a301ea) (w 0xac0e5882b1965 0x36dc30e88e50142 0x138c253849b1282 0x24f42f3846709ae))) (q (q (w 0xa427880a901c2 0x24c286804d00c6 0x28f400a81d5116a 0x1b0c4b58899021a) (w 0x71a049c0bb12da 0x1b9c6c1836907b2 0x26340c5849b1b6e 0x18c278802917d6)) (q (w 0x179c00a850d08ce 0x19dc15781fe8143 0x4b42ea8bff0c86 0x13b427880610316) (w 0x28420a802900c6 0x4340ea8a3d0bce 0x251405d896d1132 0x186361896b0126)))) (q (q (q (w 0x39e2050c2f915d1 0x23945298ef915ee 0xb243628ed91082 0xa403180a111f6) (w 0x22d451e8401082a 0x24c4a280bb03aa 0x434030893d0b46 0x25b4361896b1132)) (q (w 0x126c2218a4c8153 0x13c40f18db7180a 0x31341fa40e189de 0xda441a8e8f10c2) (w 0x26342f680e1042a 0x18c684802917d6 0x168c054850d09da 0x24c4a28061127a))) (q (q (w 0x43451e801503aa 0x25b4361896b1132 0x319c47240618176 0xd3c4a38ae7189a) (w 0x75445a86ef13fa 0x434030893f0b4a 0x1b0c4b58a291132 0x23743e388ce8127)) (q (w 0x39cc018825f042a 0x107c2f3893d0886 0x24c2538a4d08ce 0x13c42778a291282) (w 0x540ea88b509da 0xa4030893f12da 0x2264086850d00c6 0x2ec3618a3d12d6))))) (q (q (q (q (w 0x17b427184668127 0x2d0c6f4893c8153 0x33b472a841f0732 0xadc4678111002a) (w 0x430440a88410d8a 0x24c4a290f91106 0x18449f81d5116a 0x18c01480a91282)) (q (w 0x28f400a80bb0a1a 0x1b0c4b58899021a 0xb9c678409392da 0x251c12f8215119e) (w 0x24dc2788d77106a 0x210441f8a0b09da 0x24c47d82c90d8a 0x18c01480a91282))) (q (q (w 0x540ea88b50a1a 0x24fc2d280bb147a 0x25ac44c810d00c2 0x24e494896d0d86) (w 0x1b12054cd991281 0x416c0c481c906e2 0x17b400a82e70156 0x3840e688ce81c3)) (q (w 0x2a427684130b4a 0x75445a88fb0592 0x24fc20080630142 0x24c20a80bb0052) (w 0x25ac51e889900c2 0x251207ac96d0d86 0x26cc30790f90fa2 0x169407088cf04be)))) (q (q (q (w 0x23ec16480a90826 0x100405081d5116a 0xa40318061127e 0x2ec4b68093082a) (w 0x25ac44c810d147a 0x2d3a030c0f50d86 0x25ac286815f0802 0x18436181d5116a)) (q (w 0x177c2d08ab68127 0x37fc75b85d88143 0x78c1ba819b0c0a 0x349c47286631a4a) (w 0x2844a380f9176e 0x75445a82cd119e 0x24fc2ef86650d1e 0x1840d28929127a))) (q (q (w 0x11441e740a192da 0x289405089331952 0x16fc3ec860f064e 0x294c52a8a0b1322) (w 0x177c3628841107e 0x169449e893f0cca 0x57c04986bf0b46 0x25b42868401082a)) (q (w 0xb340d28a3d12d6 0x1b0c0ea88b500c2 0x2adc7a589308127 0x2860cb809f1dc6) (w 0x1bd449f8643186d 0x144453a40bb9ada 0x24fc61b8c5b0c86 0xdd404f817315fa)))))) (q (q (q (q (q (w 0x251c07c88e50176 0x211c40c896b00c6 0x24f4362883f1416 0x25b451e81a50142) (w 0x22d403082cd1252 0x2c9a031c6c303aa 0xe9c04f8bdb064e 0x1b144208a55009a)) (q (w 0x22d403082cd147a 0x18e361806303aa 0x210403182151079 0x694050893d0d8a) (w 0x184166896d147a 0x18e36181d5116a 0x97c04fc2cd0d4d 0x75445a8063119e))) (q (q (w 0x24c02e804d00c2 0x1763618a3d12d6 0x2ebc2b281d90d41 0x152c2a640638ad6) (w 0x2b845e88db701ce 0x9e441b832711ca 0x24e166815f0f46 0x189c12687890b71)) (q (w 0x1e743a387330026 0x1643b187671a3e 0x9e406d8343067a 0x1e8c0af82cd04fa) (w 0x1a3c1668095088a 0x25b44a28093006e 0x75445a8a3d12ce 0x4e02e80610d86)))) (q (q (q (w 0x25ac009806309e1 0x34ca009c05d0d86 0x22d4009893f059a 0x1542009c06103aa) (w 0x2ebc2b28ef91ade 0x1d0c51c40598ad6 0x1d444d0878d0f3e 0xd0c19e8627108e)) (q (w 0x2d2c5a686c5068a 0x2544b68445128a 0x57c34782cd147a 0x18436181d5116a) (w 0x15b402c84f080c7 0x25ac009821500c6 0x1742a986c303aa 0x2b542a980628027))) (q (q (w 0x1b0c4b5805d0026 0x99443885ba8027 0x4a031c6bf04c6 0x4e361896b09de) (w 0x23ec1ab86a30a19 0x13b412f88cf1d1e 0x251410a85bb0802 0x57c35f85b90c3a)) (q (w 0x22d41668ab5181e 0x250403081a503aa 0x24e361896b0026 0x24c62689f11f19) (w 0x24dc36288410f32 0x251403184ed07da 0x16ec307861d0c3e 0x259c35f82150b72))))) (q (q (q (q (w 0x2ad40af896d088a 0x1b0c4b588b5059a 0x4c4a0806103aa 0x24e62d84f080c7) (w 0x25ac2768947189a 0x187c65740a18d86 0x32345d781990a1a 0x3a3c33b88fb0f22)) (q (w 0x25b422283050142 0x28f455a8c0f012a 0x1b540098941034a 0x20fc50588470f1a) (w 0x57c52a827901b6 0x13441a85a3127a 0x2104031896b013e 0x22d403082cd0d8a))) (q (q (w 0x23ea050c6c303aa 0x239419480f91d1e 0x210452a82790142 0x2ad4607815f0d8a) (w 0x1b0c4b588b5059a 0x250403081a503aa 0x273a050c0630026 0x210c04f85bf0aa6)) (q (w 0x18c05089450c3a 0xb344b5815f156a 0x18436181d5116a 0x3d12009c0131282) (w 0x24e2030c2e10322 0x3104033846307a2 0x18e632898d0c62 0x21541e8805f1575)))) (q (q (q (w 0x3e345d781db17e2 0x3c1c51484ed00c6 0x24f202fce8f18ca 0x443a031c90d1d5a) (w 0x19e38387030ce6 0x260c29586b310f5 0x226421189b711be 0x17a42f5893f121a)) (q (w 0xcb44948579153e 0x22645208a908143 0x191442b8f37165e 0x17041968be90c26) (w 0x22645108c2a8177 0x233c32187f904ce 0x2ec49f84bf0e06 0x24a447d832d0af2))) (q (q (w 0x23ec05089410b82 0x91c58b8b548177 0x17742f289411132 0x12fc2c640e18af2) (w 0x21443b0830d0a82 0x410c55f86c10a76 0x28445a82151282 0x38449e90f10176)) (q (w 0xcb42bc80c7126e 0x233a050c8fb11ca 0x3e432c82b914ba 0x17742f289411132) (w 0x31344a3800f06f2 0x15e4472832d0142 0x116c626400f91f6 0x3e9a050c5790ae6))))))))) (q (q (q (q (q (q (q (q (w 0x2ee4a088990b0a 0x108c54985391315 0x184c05d85ef121a 0x190c207867d127e) (w 0x1c1c38184910756 0x24f42bc80c7126e 0x3e1c49489410142 0x3132050c6d50142)) (q (w 0x19cc20740e18ae6 0x38438387030756 0x23ec2bc800f0142 0x1784116400f8d92) (w 0x1b5439184ed0192 0x3962050c0c7001e 0x1c8c0508a7d1c2a 0x15cc472800f0daa))) (q (q (w 0x29f2050c0c7128e 0x1b5439180f900ea 0x15cc47280c7001e 0x5cc674822c81c3) (w 0x22d411f87af1c72 0x3842f58a7d00ea 0x15cc47280a1119e 0x1b540638723128e)) (q (w 0x2662050c00f11f6 0x1694561405180a2 0x24fc05089370a72 0x2164411825f1b7e) (w 0x22d4309833d0a82 0x1c4c03f88fb1282 0x5bc46787f5127e 0x284400780a1189a)))) (q (q (q (w 0x18940bf40e18bca 0x44141b740f58b92 0x50436a81eb0c4a 0x2034417877d1476) (w 0x430c42b88590eb2 0xc9c0778abf0db2 0x69457f8fe901ba 0x43630e826f0b46)) (q (w 0x100c20281f11bdd 0x1fac73c8a3b0fa6 0x1d6c417877d114a 0x21643ac8755101a) (w 0x168c36c90c310ae 0xc9c14441118c3a 0x250408688cf0222 0x15e4494857f0af6))) (q (q (w 0x3c626871311f6 0x24f40d280a1126e 0x1d22086c2f501c2 0x194436b87550ab6) (w 0xcfc1a089e510b2 0x28ec08888091362 0x15fc2bd89410c3a 0x313438988fb1252)) (q (w 0x6940508937001e 0x4340a980e1127a 0x29ac4538a328223 0xcb481c88e5074e) (w 0x33344a0412d864e 0x54c08888cf025a 0x313438988fb021a 0x38449e80a1001e))))) (q (q (q (q (w 0x9944c085ca821b 0x15fc66a875b0306 0x37840ac8929165e 0x430c406882f1476) (w 0x261c19e885710b2 0x4344a088b50c3a 0x313438988fb0b46 0x6940508937001e)) (q (w 0x197a070c0e1127a 0x37f436b410d81ca 0x16944158a27103e 0x1fc49f8613163e) (w 0x38444c893711f6 0x28462687131282 0xa7443d4111801e 0x34340bc837b025f))) (q (q (w 0x4b43a488cf0eaa 0x91c5aa8327067e 0x250447d8411116a 0x22640078c4d0e26) (w 0x15742ad845701c2 0x24dc494857b0afe 0x88409741318142 0x1d2446787551a1a)) (q (w 0x23ec193833f025a 0x15fc0708899189a 0x4be05089370af6 0x17cc09ac45d0a19) (w 0x254403286cf0fe2 0xae416888cf10f6 0xdd40978659055e 0x157409886430e16)))) (q (q (q (w 0x154c22b89290ab6 0x104445a87b10af2 0x3134389894111f6 0x22640508937001e) (w 0x1fc443d413181c2 0x196422282d10036 0x1ec427f812f02aa 0x12d420888b5101a)) (q (w 0x1c2c1ba8b85048e 0x21644178b1f0c86 0x187447d81310dae 0x226400787131282) (w 0x284626857901c2 0xcfc0ae81fa825f 0x1fb43aa89a1043a 0x247429184db0fd6))) (q (q (w 0x91c25a8b1f025e 0x1b5c42c882f170a 0x187407088990262 0x3c62687131282) (w 0x28449b857f11f6 0x24f441d8782825f 0x1364247890d1cf2 0x44440686d5090a)) (q (w 0x20bc58f8643170a 0x23ec09886d710b2 0x313438989410c3a 0x38444c800f0142) (w 0x5563c9897e8283 0xc3c186821d028e 0x3444678f2311ca 0xd0406b83c50572)))))) (q (q (q (q (q (w 0x15fc0a0812f003a 0x1cf442887b70bee 0xdd412384b510b6 0x20bc58f86430e16) (w 0x24dc09886d710b2 0x1c4c4a0861d11f6 0x15e40708899001e 0x24a40508c4d0222)) (q (w 0x3460d6890c803b 0x31343898a851281 0x7442b80a1001e 0xa743c380d08223) (w 0x1d540bc887b06ea 0x233c087885f0e16 0x111419f812d0e92 0x11c445a86d90c86))) (q (q (w 0x15ec208861d163e 0x24a42ad855d0afe 0x20b442b811108ae 0x22644a08247003a) (w 0x313449b871301c2 0x15e447d800f0142 0x3c1a8904a801f 0x2863788c9e803b)) (q (w 0x3e405086012095 0x1bc4626822d0daa 0x3442b988e481a3 0x3e2068c6f1189a) (w 0x444c00e40e197ce 0x25ba00ec579001e 0x21844c481118c86 0x251c04888e50056)))) (q (q (q (w 0x444c62680c90bca 0x5bc4678579001e 0x7445a80c9110a 0x444c4a38c4d0122) (w 0x38200ec00f0af2 0x244472801d019a 0x3c8898c4d0192 0x444c4a380a10af2)) (q (w 0x22fa00ec00f0af2 0x2f9c149893d056a 0x1b5470f873f19fe 0x23941308cf5003a) (w 0x15e462687152106 0x28627688b5001e 0x2c5c47885391585 0x24fc87c85a50142))) (q (q (w 0x9841998937003a 0x313438a908311ca 0x22d4007857909da 0x2847f8800e8143) (w 0x34600e80d081c3 0x322a070c0e1128e 0x19c4a3412fa24e 0x226449e873f025e)) (q (w 0x38438f84e50932 0x3c2bc80a105e2 0x22d2033c01d127e 0x215c40690a716fa) (w 0x2f9c44c84572122 0x31c007801d127e 0x3132050c067128e 0x7405086f100da))))) (q (q (q (q (w 0x340c5b2406d80ce 0x31c2d2806708ae 0x239400e893f1282 0x3444a387152106) (w 0x295c007857900da 0x3c06889470e2a 0xe9c31d406780da 0x804723860a80db)) (q (w 0x445c1b78db10cfa 0x2bfc14680ef08a6 0x52c0ce40a1818e 0x181c250864081a3) (w 0x3442b186ff0c1a 0x197c81d40e19c6a 0xe9c7228a33033a 0x2bfc14680a101de))) (q (q (w 0x3a2a070c0c701c2 0x10cc5ee80ef845e 0x19dc2ea85d3086e 0x1ac5ee412f818e) (w 0x50668f85ba8263 0x2bba0a3c93b2275 0x23920aec65502f2 0x5bc06441659cae)) (q (w 0x272c111897e82f3 0x281428281ee830f 0x5e430088848317 0x231c07b41798122) (w 0x57c64d8b6881ef 0x63e496892f112a 0x6662b9834f04fd 0x3e1c1218b911131)))) (q (q (q (w 0x243436a88b51ef2 0x66e37885570d1e 0x6c14883db015d 0x1346d78a5702a6) (w 0x260c30e85070b7e 0x1a3c27f86d51f0e 0x203417886f10aae 0x66c6e888570fe6)) (q (w 0x3de2057c4ff1f56 0x1a3c05787231532 0x22620cdc6d50de2 0x23ec7c3841109ee) (w 0x1bc434780af0e46 0x3eac0cd88b50daa 0xd4c47240af89fe 0xae462282911a32))) (q (q (w 0x233c1238153009a 0x226400d85bf0a0e 0x20343f9873d0b26 0x215c42d893d0bca) (w 0x412c36b85a30d9e 0xbdc4c1861d104e 0x3de447d855709fe 0x23940338e928337)) (q (w 0x187449b809109e6 0x251c06689410336 0x25020d6c4ff11f6 0x31c49b819b1746) (w 0x2a647d541ad835a 0x6de4a084ff0e26 0xee41a988ad12e9 0x3b3415c81ab11ca))))))) (q (q (q (q (q (q (w 0x22643528acf119e 0x2a646a68a970112 0x436c0db8f7905ee 0x24dc2d1819b1282) (w 0x1b540d680c9127a 0xc47d890d09fe 0x134c736419ba26a 0xb942488eed14de)) (q (w 0x23920d5c8a90e2a 0x24dc2c98091145a 0x1b5437880af1f0e 0x202450589411ef2) (w 0x251a0d6c4ff1cde 0x66c17e81ad1702 0x3de40cd84591ef2 0x13fc89441ada26a))) (q (q (w 0x251c4ed904a836f 0x25040db8937015e 0x2be27f81ad0336 0x66c057871f1671) (w 0x271c3b288fa815f 0x239445a85b110c2 0x31c0488947019a 0x66e27f8067015e)) (q (w 0x321c1bf89a9119d 0x22d447d8ba3128e 0x24dc7c0858f2212 0x66e49480af0336) (w 0x22d20d6c4ff1f05 0x233c17b8899034e 0x37e466e8ebd11f6 0x2bc2f481ad2212)))) (q (q (q (w 0x13fc0cd80c908ae 0x251c78680ae8337 0x11e4766419b8336 0x97c34189b91d7a) (w 0x1b3c157826f0346 0x387c47d88cf06fe 0x17a40cd86ab128e 0x351415f41a7815e)) (q (w 0x387c47d88cf06fe 0x24f454b887b128e 0x33436782f51132 0x17a435581a7116a) (w 0x25d20d6c4ff015e 0x38241a98643186e 0x387c47d8acf1796 0x33449e8a97128e))) (q (q (w 0xbd444c86ab09fe 0x66c36781a7116a 0x99c47280af0bd2 0xb1a066c8cf035a) (w 0x271442b87a502be 0xbac43d88fb126e 0x226436782df116a 0x1b5470f80cd0dc6)) (q (w 0x13cc05785e90d56 0x163c43d40cd8336 0x218451385271b96 0x24a403381791566) (w 0x2444a0861d015e 0x1b54063894709fe 0x1b5406380f7019a 0x22620bcc0cd015e))))) (q (q (q (q (w 0x21644178b1f1196 0x3d6c36b88fb00fe 0x1b5463580f70e2a 0x3344a0861d015e) (w 0x4be3fa812e81ef 0x66e6d78a8b1169 0x66c468858f1f01 0x233c097893f0b4a)) (q (w 0x3344a0861d015e 0x5e422b80f71252 0x188c47d412f89fe 0x71445a88990822) (w 0x2504057812f1b1e 0x14d44a3412f819a 0x250407b8067025e 0x24dc27f8457019a))) (q (q (w 0x6ac47240f782f2 0x2a7478a8898825f 0x4ba0bcc8b5101a 0x261c36e88fb0666) (w 0x2bc45a817910ae 0x4be06689410c3a 0x5e627f84571b1e 0x2e1434d82450fa5)) (q (w 0x1fbc1cd877909b6 0x2034597882f0e52 0x1034134826b114a 0x3a1442b8859080e) (w 0x111447d86d7104e 0x25042d1861d015e 0x453c44c419b819a 0x1b4438a88b50d16)))) (q (q (q (w 0x168c0bc88cf0336 0x32449e8f8708ae 0x2bc27f86d501ee 0x3de06689410c3a) (w 0x22d4097868b119d 0x17bc44c89410c3a 0x115c06686d51f0e 0x178c064893d0b46)) (q (w 0x4be27f80af01ee 0x1b547c38ff10335 0x32449e8457019a 0x13fc05780f70bc6) (w 0x31bc0204179825e 0xb7c38a8a1f1c9e 0x3914117819c8083 0x2841a985fb115a))) (q (q (w 0x203451d815315fe 0x2d5442b86431392 0x23ec09682470dae 0x5e446782df0082) (w 0x24f47c38457025e 0x17bc2f188990192 0x13fc36a861d01ee 0x1060668941015e)) (q (w 0x24fc03f86130175 0x34c05c40a19282 0x151c248403b8076 0xbac7c140af8e26) (w 0x3de2248974819b 0x28aa096c4fd1eb1 0x1c4c046412f8e26 0x2362f18c6b0872)))))) (q (q (q (q (q (w 0xc8a0bccac115b9 0x66e5e881e30a9a 0x18ea0d3c4691b6d 0x67c0d08277046e) (w 0x225420888f6833f 0x161c35041ad9162 0x30920dbc1e317a2 0x3e411f86e310c2)) (q (w 0x251c36a826f060a 0x218c3d88076838b 0x4cc13280b8838f 0x61c3b6853f0076) (w 0x1dcc37b8383067a 0x7b2099cadd10a2 0x282c4208e4b02ea 0x27aa0bac83f1322))) (q (q (w 0x6f44ba41c98e3a 0x72e17c8c06837b 0x7360c0837b052d 0x38d20ead0a308f5) (w 0x32c404e8feb05e6 0x31c1aa8b0d03d2 0x1be45ca409d99c2 0x2f346f982ac83b3)) (q (w 0x182418a86e883b7 0x19cc31589bf0996 0x7ae1d583a9006a 0x4ca0f8c73b1579) (w 0x14f42a280d30972 0xcf44f382810a7e 0x377a069cadd14f2 0x182c303901b099a)))) (q (q (q (w 0x5ac08c81da8267 0x76e1d386730c9e 0x7ee6b289bf1d51 0xab20ffc10d0639) (w 0x8dc4f9831d021a 0xd6432f42078466 0x136a104c31d064a 0x2de407a848f0ce2)) (q (w 0x12ec41440f58b46 0x390c009420b8b46 0x4360868324841b 0x38c6ab42138616) (w 0x78c601830a842f 0x7c210ec975032e 0xe7438882ab023a 0x134c80d859e83e3))) (q (q (w 0x88e07288dc8443 0x8b65e8903b0232 0x16211fc4eb0025 0x78c60240598ada) (w 0x368c1dd424392ea 0x367c62442498e2e 0x4c124c7170492 0x8a63888228849b)) (q (w 0x64460183991bd1 0x36845328f2884a3 0x368462442538e22 0x1c3c0f5870484cb) (w 0x56439841eb8cce 0x1c3c04e42718e9a 0x21c2ca8aae813b 0x7b2139c5091d52))))) (q (q (q (q (w 0x651f82670002 0x69418190b715f9 0x9d66ad898083db 0x3eaa13bc33b04f5) (w 0x21ea13cc3d51a3a 0x286c44c84e11836 0x24f448e825f072a 0x17ca13dcb8f116a)) (q (w 0x143481080a7149a 0x42e4386803f0d9a 0x1a427840a78e1a 0x29c68e850d00d3) (w 0xdd426884ab04f6 0xed446783271df2 0x1c1c73284c70c1e 0x1b9c24886eb08b6))) (q (q (w 0x16c3868b870e8a 0x29e01f85530fca 0x13c213dc48310c5 0x2e3c2dc815321c2) (w 0x6413d816f05d2 0x1a4c11e8863101a 0x8f6432882f00fe 0x3134836816f1fa9)) (q (w 0x251c6c3807f128e 0x10a13fc53700fe 0x1004191850d0a9a 0x33e465281cf074a) (w 0x251c5c88b8f0bfe 0x1b8401f83b500fe 0x24fc11e84eb189a 0x9fc430827b103e)))) (q (q (q (w 0x1f9429b805b09d6 0x3bcc6524043807e 0x12ba034c94700d2 0x17f465284690802) (w 0x135c0348b91171e 0x13ac49f8691189a 0x219413d881f105e 0x1fc4a3805b10c2)) (q (w 0x1bbc1ac8ef9007e 0x1a4275827e80d3 0xfc3f2805b0086 0x10e01f89410a6e) (w 0x18a034c16f0b6d 0x9ee431823d965e 0x13ac6268ca10de6 0x251c01f853700d2))) (q (q (w 0x1c3402340a7814e 0x9d453b4047807e 0x9d2120c24104eb 0x98c12083c10702) (w 0xfc8368863165e 0x11c4a3850f189a 0x97c467826111ca 0x9d61b28b8f106a)) (q (w 0x3c5410c89d71139 0x171c2e489950306 0x9d446782c50d26 0x98c40f807f0482) (w 0x21944178863165e 0x313401f894720da 0x233c13088e5008e 0xd945c7883504be)))))))) (q (q (q (q (w 0x41b4431835d0a1e 0x233c0238947189a 0x20d4130825f11ca 0x143c5c7803f00fe) (w 0x1c6c0cc421986ca 0x9067ab88988333 0x24fa130c5e30a9d 0x250447d88b50482)) (q (w 0x98e020891c8483 0x1d140234275928a 0x16c21440478e1a 0x9fe13a8f152096) (w 0x9fc0cc80891f55 0x1484110809a8113 0x3d2c3ab82a3086a 0x13d40f1815117a2))) (q (q (w 0x18cc4d3817112ea 0x81c023868c8443 0x78c7188f4b0476 0x88401f824312ea) (w 0x16c01f827f0122 0x902044c08904c2 0x9fc044820780fe 0x2260cc805b007e)) (q (w 0x22bc48d815f0041 0x892010c8f51126 0x1405a897f02f6 0x123423987e90f72) (w 0x23ec1238177163e 0xc8a002cb2f1132 0x1ea20bdcc05134e 0x24a437788fb0c1e)))) (q (q (q (w 0xc54002853d0aa6 0x17dc058817b039e 0x226432684b106ea 0x1ea43f1842e800b) (w 0x1564494847311f6 0x1429f85430856 0x24f432680211132 0x25042588799105e)) (q (w 0x218c430886510d2 0xe941d18fb1006a 0x17dc0cc805b06ea 0xfc13f85f3088a) (w 0x313427e804907d2 0x24dc38689470112 0x7840ce40058122 0x9fc0488209054a))) (q (w 0x146378eb08043 0x22427e8049074a 0xc41c940058122 0x1b1c75884610e8a) (w 0x1401082eb1e2e 0x17cc02483fd07f2 0x22427e803f04fe 0x58122))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4650225376860451096516206047551847865478529048),(1,136903627702452),(2,5132066194896425857677842082881687),(3,7416460412427028340857),(4,981891931754954907),(6,873801142919995547),(7,1121513967845351519),(8,594271672232332735216141951014),(9,1753209),(14,1121525514193838175),(21,229256563482677),(22,222656339492894),(27,13020446739),(28,139652608204895),(29,1270046982769172501),(31,16980582641),(32,16711131221),(33,2865991526937863013277929498005497676718506075),(34,13020446869),(35,77078356174456672738566327),(37,13020446875),(39,188186835202954492056443232277),(40,25692477869176789232009237),(41,93091900048575592447320089),(44,1139532216055324835),(45,139104932552885),(46,1085488470838231161),(47,9335110964320407085237),(48,1044962120096473257),(49,1612415124798767214),(51,136903559979103),(52,76473745627646922977665207),(53,1144028117692047542),(54,9408911463508352622755),(56,1085498917742534847),(57,594280739175979851533096312884),(58,1121528813870030973),(59,93699647091388504821923967),(60,11437373174605322559519),(62,905329640121639065),(63,136905305702511),(64,4706088541220902511881684694409369),(68,9335174015815976968375),(70,631424684191179097351509966984),(71,963859941059395735),(72,136903896236219),(73,14094370935337068257374),(75,107898658781167084682641433),(77,8781708647608356454570),(78,77078356138417977900310681),(79,544964695325745172),(80,616566683747408409127445045313),(81,74961887183174310477234296),(82,596757225156414555084433989785),(83,42041886268588195452849600411082661979),(84,1080930438203605048),(87,9408961006405674295479),(89,27505866598602031528951835),(91,4612231004015783542840),(93,594281949503752009163234705473),(95,139104932815041),(96,4685896368825018261526),(97,139104932602037),(98,1058472919582498986),(99,2089179),(100,136904634491092),(101,1148547663124029642),(102,1121513969188020407),(104,1035923583082487973),(105,520008948342187202870274350437776786628644),(106,7017946483096804039786753329315858),(107,11806208975238511067165),(108,53175285961242823747539360430483111965),(110,124528546714099962027540578),(111,138553297944749),(112,23478213737686443724132216322394830760262820544680),(116,75263565235754107149688968),(117,9408911463510231793814),(119,100067035119783),(120,1139532214109118621),(122,33618529662161265137456875340924042886228635713573),(123,9408911461311208480951),(124,139650057699387),(125,210015244001311),(126,9335174024611331842232),(128,14943574136288721772588),(129,140752992256212),(130,963880283500904500),(131,115463853326510728799469599),(133,129660762420795607546544150),(134,8043636203982964474007),(135,75263491484806059574755481),(136,1044962121841188975),(143,631424683563845672661119426712),(144,1148554807130677429),(148,11437846119095173578839),(149,2877899259225504448536),(150,65894353330328974287765671),(151,1148554810352263358),(152,5152321369818659685272948833697962),(153,76775645045663053290750119),(154,8597173647378151014537),(155,23204115262114592860139555185512649477432795390002),(156,1080980472224481392),(157,7896035226495579611288),(158,195720317820963),(160,1752095972680564754),(163,41376562260077937493347080601215369367),(164,1058472919313989790),(168,1058448727910678691),(170,164382223220766),(171,881445952768691939758376714258),(173,64473561576999749432685049346540142616),(174,314470924420539200057605742633),(177,1044962119492493478),(178,139650460352565),(181,122609909481623),(182,130303403532450),(183,136904701305001),(186,933445176189055215596311224344),(187,1612349146650714147),(188,4612127421772767600690),(189,9335110961021469409434),(190,31133455709681563451449385),(191,88255385108873683681992741),(193,23576045938032805247467550),(194,77380661353286779440464058),(195,118488824206714809048744001),(197,1032549590962364972152597585956),(198,9335174014715727093913),(199,4868357725498516302447778191523860),(202,8855491124149441953960),(204,1139547607875936439),(205,8670951602728899731612),(207,8671005645374336860327),(209,4686035980413466746900),(211,1062978717226393675),(213,1148554807130677431),(214,64684615709847265607557206),(216,981890834189705397),(217,229255355490339),(219,5111751598851199193895655699808419),(220,1049443179064270998),(221,628948803522208935405306683545),(222,118209782292633),(223,7674750865952830988453),(224,127008559980710),(226,76775976888837514191134773),(227,115762543299355487260311679),(228,1139543212715155637),(229,77378373745322217379700889),(230,93695551342177711003418671),(234,864783497633407033),(236,1153061708514386107),(237,631422266634773353762209095863),(239,1071985918360535198),(242,1040435979876753583),(244,9445872496306011209884),(245,1148557009375551675),(246,487325559393346328502659381616284395167785),(247,126034317106945981642252308),(248,631425892821846298803792437414),(250,314474551308705530535108558884),(253,1148557009375445175),(255,8043636202882311872663),(257,139103053717685),(258,8560118007651766681736),(259,9187559541273672450216),(261,8458710699116307488826641302667292),(262,824258248752439417),(263,13355929156956256428111),(264,9445881516150388089015),(265,65894058083342404176658583),(266,12483723315),(267,9334894773944160854171),(268,38093954886575554497398046027587963024798841741342),(270,8671010164367529828535),(271,1720571878760570927),(273,981888633555632283),(275,77380587588830132275151036),(276,1148557008972734657),(278,8670974137219912523939),(280,534977052211652088030097241057227310350364),(285,71335294322393141763981475),(286,1896141901323108462),(287,1745017),(288,8855491103258586710126),(289,1062978719105802427),(292,140203907539137),(294,140203907358841),(295,122609909481630),(296,8671010164367865340073),(297,1148557008704356545),(298,5192923329040345845004497855938712),(300,5172611207365295094774907828273320),(301,633897842784581568847280406688),(302,1080969476504428716),(304,1121523315238314167),(305,16711843965),(306,9408979015306156105921),(312,22972025781610655969935378),(313,9408807862024956977305),(314,16913473748),(315,93089686439286748240650260),(316,9445872513348441284734),(317,1725005115483029614),(319,1121512867998654633),(321,55012323461490873907814459),(330,124834799207891880714362903),(332,93698835407627655515095062),(336,6752323574330410852500),(352,1135035760232996921),(388,17047396447),(392,8855513644349353812142),(393,13135198801840038674468),(395,1121528813937238199),(396,450656118093196218896749051940),(407,9408979025202297626811),(408,38387564232371127284531248),(410,13909417057456738754619),(412,107605761648993897411944493),(421,1139547610426122409),(424,76775977105058132242473141),(430,1896075923175432265),(434,139104932937947),(435,14967029935),(438,138553096568925),(446,76775645059171101783130275),(451,1720444884227678255),(454,1724979824500383851),(455,37783101291020471216021545),(460,113262651236535),(461,13578415989046484197455),(463,2832533601332347761247504295106524594412380210),(470,5111751598851199288472347386241204),(471,55617339886213690209132638),(473,16108044397),(474,131957302050973),(479,9408979017502830321823),(484,15385070979222629425188),(485,9187564043772982788155),(489,14020660539472852377660),(490,1139547608412659838),(494,1080992561953177711),(497,32039412254177979615526942),(498,8707921668563799654570),(499,633901773527511777319536885920),(501,12027664488512367419461),(503,229252805451826),(505,15827747808692906000451),(507,119860593516741),(516,9372081028507381202968),(517,594281949503743001960288518194),(519,1153061706702373022),(520,563012080190791721),(523,1148550411634532553),(524,1121524415823790292),(525,70125519893996631152443586),(526,1040449724912951465),(528,1144028117692047546),(530,1612349146651091011),(535,213312839983132),(541,1071983719337189542),(544,864791196094103609),(547,27984830499),(549,208915598319661),(550,633901773416957429610569990296),(554,8855491066420986871864),(561,959378883769442473),(566,1058472919918264490),(570,1040449175895466179),(572,5050891984594594748645059640877106),(575,9298226471827102138524),(576,8781708642108717629594),(579,8633932013241286017178),(584,1153061707239088311),(586,115460459517489109137350766),(587,9372081033453237698744),(588,1121528813870129336),(593,314470926117851343815063380009),(596,886435798775245886819891265645),(603,210015244394575),(605,14094924830806597451855),(606,1148539963388158127),(618,129206911983787),(623,77078208564479684828078267),(624,3615944677404438863897),(628,15385706074185893634101),(632,1745058),(637,139653682085999),(638,119861130461347),(640,3136257270044453732370),(644,968378385771700377),(652,338959457099096598894094861594618643013781),(653,14966522007),(655,1148544913539522743),(660,968380035039043737),(664,1121517817478733993),(676,1080992564704550952),(678,981889733067243675),(679,1044962121573015735),(687,11364149218091686330520),(688,1711436583582212125),(689,1121500773102297254),(695,140203773485214),(697,16711901371),(698,616563962926363449020755804312),(699,9150269673678358126647),(707,1135019818925662388),(708,3505286745255513014302),(709,869298094457921700),(710,105565600006207),(711,1121523314298626201),(712,206721072414841),(715,572017632728301606),(716,139652943790294),(717,1720480622986649694),(718,572013781887344681),(726,9372081028507381694548),(727,136905372786872),(730,76473745528550686597644441),(739,13208440770560141221967),(764,954873085051215936),(778,13577312605488443564077),(779,959370087005331609),(780,195720251088973),(781,195720250826797),(794,140204444623017),(796,138554573168874),(797,1071985916682657955),(798,72846377854951337586122914),(799,138554371817629),(807,131406606549150),(808,1612350795918270511),(815,119857237680279),(817,945824577541351404649922805790),(820,77380661375806427918680254),(821,9445872506202018709708),(826,1139516820879220900),(834,112161730027669),(835,1603407919570575428),(836,633902377806125297176281530536),(842,1139547607875961019),(846,1071985918360404155),(847,1153061708111732919),(848,8707921668563799457955),(853,140204444623080),(858,1720514708517929019),(860,1148557009912078523),(862,127008022913191),(869,594275298788421643018084974648),(882,130304208863397),(908,864790095777169465),(917,314470925933212747048526692390),(919,8523323608043005337753),(920,218257487577106),(922,224855362748446),(924,70730646913569858668642342),(926,3547457),(927,136905372475446),(928,6198678028048673546302),(930,1153060608600146107),(932,213310356422684),(933,167680623869980),(937,28454961202),(938,213860246470686),(940,217708537167902),(941,28253634610),(942,3137883),(943,4169446081556575068201),(948,3252503),(949,13134590733973505613865),(952,117110136447129),(953,3383643),(954,9408920470160737034395),(955,7017946483097062294205434597572642),(957,3219749),(960,71636714043979869497786549),(965,3449129),(966,3481897),(967,4612231004014105788445),(968,1139541563380555949),(969,3219755),(971,3416379),(972,3416411),(978,3449141),(979,14228717593),(981,3547445),(982,6641336833773652156457),(984,3449143),(992,51177793126404014430159200165374083108),(993,1148549311585697950),(994,1044962121572991145),(996,8892235973167320187033),(999,139104932602025),(1002,1603340847884378153),(1005,1040445327000658083),(1007,96718751551107552183230505),(1010,1139547609687924923),(1011,1914091971288031279),(1016,9187437920993250844808),(1017,3449173),(1018,1148554809949610153),(1019,3449175),(1023,96718677764131257345040425),(1024,208915598368813),(1025,1387144423317872681),(1026,3615854605411891453993),(1027,136904701452472),(1029,544994935116857380),(1030,3449189),(1031,103915929796773),(1033,11437846116896015368230),(1035,1715931938080702502),(1036,3481959),(1037,486447587319521321),(1038,3383659),(1039,3416427),(1042,828761848514101396),(1044,69293758047160790948467864244087668764),(1047,3481969),(1048,1134990677303566423),(1050,27985199154),(1052,8707921675711229157559),(1054,27985240114),(1057,563016481458847800),(1058,4612194957624632320041),(1062,7932973756138441334953),(1063,1245305),(1065,1080981572541161584),(1078,77380144857966262361792681),(1079,1153060608600088763),(1082,9408979025202566193367),(1088,255045269985431156882185461785),(1093,732933047292489065592445665288),(1099,136904768495769),(1105,1044962119425368233),(1106,218257487749171),(1108,1148554810150625467),(1113,959367338091905177),(1118,1116991671687782437),(1120,77380661434341675719106713),(1122,131405465510039),(1124,77380661434337277672652981),(1125,127008023060649),(1126,1711473424000327788),(1128,1053942380443795569),(1130,140204444229815),(1132,66497967581804913314971796),(1133,37783101322572607313633321),(1134,981874339568910491),(1141,76775607953990680858509482),(1145,127007888695463),(1148,1148557009912447166),(1154,7933027799333500002457),(1156,11363577186163292930067),(1157,1720444884227727407),(1159,1720444882482896927),(1161,8892375605648637223070),(1162,136353804779672),(1163,1153061708313059515),(1164,75264487748615771623170200),(1170,4685981958111075426342),(1173,13134590733973237112873),(1176,139650460450984),(1177,72846340961473636802683033),(1181,75263528355776758612803736),(1192,9187518997331550052505),(1195,208923115102268),(1196,11438017259179817222312),(1198,9187518997331482943641),(1199,5050914272654343819889796852400280),(1205,16644751572),(1206,14362935417),(1208,864791195288543289),(1210,1761442),(1213,463906499706921001),(1215,215509513912350),(1216,31133049908326391303356434),(1217,14228717637),(1218,1711436585125814325),(1220,1720444884026351671),(1222,139104127639708),(1223,136904701386921),(1224,3383607),(1225,3088695),(1230,229255355883570),(1231,1612417324895051814),(1232,216059135492124),(1234,1071985916615409820),(1235,1139541013624758459),(1237,1148549312391143611),(1241,59380205125682),(1242,1148548761293119647),(1248,140201558532283),(1249,140754468577483),(1252,128658296414319),(1253,1720444882751332383),(1254,4766935774263393062232304699900057),(1256,1630371791967707210),(1258,115463853326510728799494175),(1259,1630365194897940522),(1260,1071985917487964323),(1261,1148554809949479105),(1262,1040432131384615062),(1263,9298217480572712231082),(1264,195720318345252),(1265,115463853326546462927396895),(1266,3383655),(1268,1121523315238314150),(1270,1148557009039663285),(1271,1121496924677259414),(1277,69822882502625414641688712),(1279,32039412254177979615510556),(1281,1139547610493231287),(1283,4464621033075992297528),(1284,544996034964029478),(1285,3383679),(1286,4686017992406457630776),(1287,1040449723704975513),(1289,139104932602040),(1291,139101912703165),(1292,572011035054530615),(1294,140754603065503),(1295,1148524020133961878),(1296,4058747620859629346866),(1299,3416445),(1300,139104395894977),(1304,8744815164409612288203),(1305,1121500773102297238),(1307,1139515171880214682),(1309,1603350194404778020),(1311,210015244378174),(1312,136902688022697),(1313,25569468472),(1316,140204444229656),(1317,3449209),(1320,139104396091548),(1321,3416421),(1322,3416373),(1323,140754200043701),(1325,1445691218473689129),(1326,140754199961781),(1333,1148521271623344282),(1336,1612358493171146790),(1337,196819494158374),(1339,1612358493171146822),(1343,138554573144173),(1351,1711436585461358651),(1354,16644735128),(1355,136904768397465),(1356,140754199945369),(1357,1720444882952658999),(1359,1148554810352296158),(1361,4686036005156035461182),(1362,17181909049),(1363,1085495069049020623),(1364,14093884488297558319159),(1365,1040432681274597526),(1366,130857387474983),(1367,999917328669417622),(1368,4464621033075925188664),(1371,1148550411634417830),(1375,27716763698),(1376,25569280050),(1380,1080992565509857332),(1381,9187518997883252187329),(1382,968387181864665239),(1383,9371999937322588373095),(1384,869299193969451174),(1388,32342123319906909152313362),(1392,1058449279075770522),(1394,11363460092572981239833),(1395,139654084771951),(1399,38387453335714659312222246),(1405,1603350193397932105),(1407,1121499673590669476),(1409,1720444884228071486),(1410,11437274092115052650518),(1412,572015983460925502),(1414,1148557009375559868),(1415,195720318378020),(1418,11437274092115052650534),(1421,1720444884228071518),(1423,13577312605488510672937),(1428,1612349146650828835),(1429,881506398875245757379910189092),(1431,3449191),(1433,38386863053415099488682022),(1434,4058747620857481674793),(1437,869297544702009494),(1439,1558330689530331227),(1440,11363487116369903132708),(1441,1612350796187099206),(1443,1022613734317566633926076063797),(1445,563016480049299512),(1446,563016481123303480),(1457,563010433741979690),(1459,1148557008100139191),(1460,1603343596931948585),(1462,1720444884026400827),(1464,1148549312391405783),(1465,4685981958111276613694),(1467,14093884491596093415511),(1470,136905372475573),(1471,136905372786881),(1472,140204444229816),(1474,13577312604387119996969),(1475,1148557009912447198),(1479,15705358435),(1480,136904701190297),(1485,102266796671027),(1486,140203236450487),(1488,9445881516151394648251),(1489,140204444623079),(1491,106115154305177),(1492,16107151469),(1493,616563659809352239834249511062),(1496,544968543952085028),(1497,4685914399167117451317),(1500,1040435979809480854),(1502,14094177265709348806766),(1504,1040435979876753577),(1506,4612194985665668546608),(1508,13422485529),(1510,1053964920901877919),(1511,136902688047273),(1512,1058450378654703779),(1513,1720444883825385566),(1515,210564866211900),(1517,855787295844130979),(1518,8781708644858772078762),(1519,1053958868621434964),(1520,1153060608667033787),(1521,1058450378654703791),(1523,136905372475561),(1526,1071985918360535210),(1527,1067481766225600674),(1529,132507057873052),(1531,995399983871516829),(1533,3088747),(1537,1058472920455176358),(1538,129758144356522),(1540,38387564232380471656824873),(1543,1603410122285318257),(1544,16644636824),(1547,1139547610761666747),(1550,7600900822769125843102),(1551,1720444882952609847),(1553,13135135721761327120452),(1556,1121513969188085945),(1559,1144019870682701883),(1560,1085498367583789254),(1568,959372835851509917),(1569,109411956125732189210689578),(1572,140202699579566),(1574,139652608213087),(1575,864790095776915513),(1576,15906611389),(1578,126458065084500),(1579,495452587550982185),(1581,14094370921041806483550),(1582,140754200043673),(1583,911181903994965917928767979572),(1589,140754200355017),(1591,140754199961753),(1595,810740296265965623),(1596,206716306628649),(1597,38386272807148185243189276),(1598,508965585322131497),(1599,7084378473507591471240),(1600,1445725306756800571),(1607,11363460092572981370921),(1608,968378385838825625),(1609,1607854893543809118),(1611,1693459025088544889),(1612,1603340845535633449),(1614,855784546662342809),(1616,131956831412335),(1621,1085496718316462281),(1622,623996741687014832859635843196),(1626,11363577187812761837597),(1628,911196413097328906852962713665),(1629,1040449724778659998),(1631,102266125508775),(1643,77078319276467674605420734),(1645,1878052727767515162),(1648,1153060609002799285),(1652,1085496718383702182),(1653,1720444883556851791),(1655,11363464596172608577555),(1656,9408681751889541669027),(1658,140204444229785),(1663,1148554810352263390),(1667,139101912670389),(1671,69822948220969),(1672,140204713124024),(1673,3136257265096450080786),(1674,1148554810352263352),(1678,140754199847065),(1680,544994935116832809),(1681,93696436785893249061896230),(1682,1062978720179380399),(1683,115463853326510728799469615),(1684,1148547113099509926),(1687,869299194237984938),(1688,1139516821349032106),(1689,66527634587698),(1691,229256563843149),(1692,14021128846211247677481),(1693,616566079247609626062098907298),(1694,1121528811856863416),(1695,12080046131),(1700,70730646814490666866311206),(1701,9372022455321329320094),(1702,136905372278937),(1704,8634040102381658767419),(1708,229254751510547),(1713,968380035307593881),(1715,1720444882751512638),(1716,1153061708312830135),(1718,1720444883825385534),(1720,1720444882751307807),(1725,1153061708111863998),(1731,1720444884026613847),(1742,1148554809680863401),(1746,1135043461243666541),(1748,1153060608600146101),(1751,136904701288617),(1753,112162871140533),(1755,1062978718233223331),(1757,8486331036854419472534),(1759,1630365194897940554),(1760,1139515171880214698),(1765,1711470125062791276),(1766,29621892593281207156228121),(1772,11806407135271785529389),(1773,1139543211641413813),(1776,1657386792527847503),(1777,13909408017268712341533),(1778,1711436585125814331),(1779,1720444883556638767),(1782,1720444884227645487),(1787,93696215424967663082061846),(1788,136904768413849),(1792,572023680512041015),(1793,1153060609002922204),(1795,4685981960308353646633),(1798,206716306726953),(1799,94569275646117),(1800,103366442524709),(1801,1878102211830980715),(1802,1121528813870047413),(1805,11216124833512066236456),(1807,136905372541121),(1810,11437233557519181594646),(1812,1148557007965921461),(1815,855785096552456355),(1816,1071986469458370723),(1817,1139540462862295221),(1818,11476992165),(1819,140204444549313),(1825,968374537346662553),(1826,1148520721666203814),(1830,1878059875398279223),(1831,1148524020133961894),(1839,1139541563380416668),(1841,116558635663509),(1844,1153061708111732943),(1847,1603413424444440776),(1848,767580859659038056000489144342),(1849,508965588677738546),(1850,16107839691),(1851,8560118005452542083121),(1852,195720318345284),(1854,7084410014100092207255),(1862,616566079173746092972782928038),(1866,4685968444563615367218),(1867,810731501515251764),(1868,1860056472474886203),(1876,140201558532279),(1881,13171484235866833428521),(1883,119860459299015),(1885,9445872505651323117724),(1886,136902687924377),(1887,77078319276470424458231998),(1891,1148557009911996569),(1893,9298154414233064259749),(1894,126456052383783),(1897,7971749568271332106519407185068050),(1898,623996741834759925533552607300),(1907,1603343596663513133),(1908,11437553318590417281059),(1909,7896071247043240837177),(1910,869297544769233062),(1911,1148544912465576102),(1912,1744982),(1917,1148518522038804630),(1922,828761848581218365),(1923,1139547610694721729),(1926,140204444623049),(1928,864791194214801465),(1929,631420149132809441467375648930),(1930,136902688039081),(1932,160950945671164982053787009060),(1934,1794210),(1935,1071985917487956135),(1937,1148548761762881719),(1938,140203773452446),(1944,11437846119095172792358),(1946,1148549312122904759),(1948,1040435979809628329),(1949,1040449724174753942),(1951,633898146676441610717519790248),(1952,131407411994782),(1956,1085494517078212766),(1957,113262516986039),(1958,116561655562361),(1961,7932969250889076621465),(1964,860287595661549730),(1966,1148547113099706558),(1968,1153060609002479789),(1975,102815747006615),(1979,76775645036653097337471014),(1983,9372081033455854944440),(1985,14363033752),(1986,139654084739197),(1987,139654890127590),(1989,9371900854832117121108),(1992,74962256307203669542961260),(1994,76776087758510867172016166),(1998,959372836119945369),(1999,1612349146919657510),(2002,7121267470700773654676),(2003,13208949749344904855720),(2004,16644751560),(2005,14228717720),(2006,129758144225455),(2008,1720507014486941758),(2010,846776247090618516),(2013,968380584794800279),(2014,11585325427914699063322),(2018,103366643802266),(2019,279794096210731191758800437289),(2023,76775977100566077822804142),(2024,206716306726967),(2025,918837140468826260),(2027,139104932602009),(2028,139104932602039),(2040,140204444229813),(2046,959372836052836505),(2047,1121502422705283220),(2048,1080992568865448047),(2055,8228211731660604350630),(2056,106663500767381),(2059,9298240003516906070080),(2064,140204713124072),(2066,229254751543351),(2069,83568722632727),(2072,14094366441083625750655),(2074,76775645036653102035697758),(2076,1121499673590669460),(2077,1058450378587398298),(2085,14363033800),(2090,138554573168797),(2095,9371810780639740698727),(2097,508965585456373801),(2102,14094393464882962882654),(2103,1053959970750283861),(2104,1148554810351902895),(2107,13422764117),(2108,14228717689),(2109,954862088324022309),(2118,100066833408057),(2120,208922913775708),(2126,100067638714425),(2131,1603350194001715241),(2138,113262651236539),(2141,4686036004055584063548),(2146,1153061708111864023),(2147,8818115693112566972478),(2150,752167665607172152),(2151,13355938164705535516714),(2153,623993415739049336377846349980),(2161,14228070425),(2162,14228324473),(2172,15704498285),(2174,1711496514147663997),(2175,1153061708312797359),(2177,1711473423597674604),(2185,1148554809949536449),(2190,1080995317913796767),(2199,1153058408167383113),(2200,1139539913106489517),(2204,1711473419906588731),(2210,7084387492799594766439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2438909 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13f400280cd1b75 0x1613f80910112 0x7a2010c0891f05 0x1064002404997ee) (w 0x37e401040058112 0x1c342484005800a 0x66400282068043 0x9d413f803f00b6)) (q (w 0xe9c09780ae800b 0x251402085ac8113 0x33664990a6815f 0x23fc41c86e502a1) (w 0x223c002826f019a 0x261462f40cd832e 0x21844328a27105e 0x11fc0cd412f9b0e))) (q (q (w 0xf7441c905509e2 0x1436181ad025e 0x4be34786d5126e 0x14307883921f1) (w 0x14275812e8337 0x6c47bf412f8336 0x6b636a82df1c2a 0x4bc27880cd1155)) (q (w 0x5bc4a3800f1282 0x142758005035a 0x4be2758004819b 0x3542ad83ed1da5) (w 0x34c2de8053030e 0x359c32d85a50cba 0x24fc19e815f19de 0x226447d887b1252)))) (q (q (q (w 0x4bc00786f3116a 0x37e40b78719060a 0x1e9440680cd0bba 0x21443b98a0b10ae) (w 0x251c0cd81ad2206 0x23cc6744053926e 0x1406685dd00a6 0xb944798eec80a7)) (q (w 0x28ca029c00500a6 0x13546028f4b0426 0x36cc3c040cd800a 0x1416f80cd0c5a) (w 0x251c0078092819b 0x214450584eb000a 0x334002860f2206 0x1b5400280cd075a))) (q (q (w 0x251c27d86f28127 0xb7c24b40cd801e 0x289c27d80632206 0x3344318861165e) (w 0x24c27590f90daa 0x1b547c38053000a 0x14c7c2409380a6 0x14e04982930e7e)) (q (w 0x2194492882f1971 0x41b46a48f770e72 0x251401f894700fe 0x190c1d7893c8127) (w 0x2c42a184690c1a 0x2f4457082a3053e 0x4cc43089a70f32 0xc24275809318b6))))) (q (q (q (q (w 0x5cc0cb814f0312 0xfc49b8947000a 0x24e02989450332 0x23fa066cc5b20d9) (w 0x44c40b840d396d2 0x81c06ac151101e 0x1640cc805b007e 0x24c0028053128a)) (q (w 0x1fc2548042825f 0x10e4a2803f000a 0x78c0538b3f02f5 0x218459787990086) (w 0x3d2c637894110c6 0x1664152813b019a 0x13ac78a82e9189a 0xfc49b8947025e))) (q (q (w 0x14029894500b2 0x5bc12040438126 0xfc021806900fe 0x14c4a2819900b6) (w 0x10e00284f1000a 0x193c0b58bb91799 0x11c43784eb0d02 0x1438688f90042)) (q (w 0x158c1204021874e 0x1fc0d583a7032e 0x2f6a023c0430112 0x3c8a029c14f021a) (w 0x23a034d11d023a 0x3914175806909d6 0x2241d3800500a6 0x1dd446e40698086)))) (q (q (q (w 0x3bec5ed8bab01ca 0xe9c0238069055a 0x1427880430112 0x24e278800480d3) (w 0x28cc053c47f036d 0x78c2b780e51ede 0x24c0368bd12076 0xe9c0d5802100d2)) (q (w 0x78c4ef40218086 0x14c519406997a2 0x1b602183a70ac6 0x2372049c0f306e5) (w 0x24c535877501ce 0x37c034804700da 0xe9c0d5800500b2 0x13c401080430112))) (q (q (w 0x33c42784021800a 0x10c01082e9000a 0x8c0728f128043 0x1427680208087) (w 0x862b78d4a800b 0x117a023c9571289 0x1d422180631f9e 0x126c36c861d1282)) (q (w 0x289c0238db7093a 0x1bd44318861165e 0x8401883ab128e 0xd4c24086430472) (w 0x13ac57083271b66 0x13bc1ba800509e2 0x11202cc05b128a 0x1641a48fff15c2)))))) (q (q (q (q (q (w 0x1c34437405989de 0x78c628823a80d3 0x1c6038905480db 0x251400e90bb128d) (w 0x26c54f90548113 0x11fc04489c10cfa 0x2c02c84ed06ea 0x183c19384eb03c6)) (q (w 0x2262788ae1134e 0x26945f986791f0d 0x22485a8397069a 0x13c457081e3134e) (w 0x2e440b980d48113 0x13ac00280771026 0x1a3437d88630f62 0x161c4a3803f189a))) (q (q (w 0x301432190b51382 0x2243508e311f5a 0x78c57084eb00da 0xdd4276805909e2) (w 0x2a7c034905480b3 0x845ee809b00d6 0x941f28117000a 0xc6c27684ef0a9a)) (q (w 0x218462d408980b2 0x11a462685430f32 0x16449b80b113b2 0x2241cb84ed128e) (w 0x224783807109d6 0x13b42a6802507ca 0x13c402c84ef0636 0x16431d84f080b3)))) (q (q (q (w 0x22611e885680e3 0x29a04dc75d0de5 0x29e81d8bd101ca 0x173c0d08a4100c5) (w 0xa1414386cf02a2 0x1c432180050a1a 0xc41fb806d005e 0x2cbc5e880e511ba)) (q (w 0x36dc23485430ffa 0x13b449b84eb003a 0x164278903b0162 0x22436c40cd928a) (w 0xa1c0a8819f1482 0x12ac39186770a1a 0x14066860f17e6 0x39419380710c86))) (q (q (w 0x2514276903b00da 0x36cc0f18d2f09d6 0x1b602c84f117a2 0x1e6402381a70a85) (w 0x251c3798861144e 0x1c4321806d0e0e 0x2f440588327045a 0x24dc02c84f12076)) (q (w 0x13ac4a2801d09da 0x11a404d8542808f 0x1b64a3801d0c86 0x2263078bd718b5) (w 0x251c044806d1b6d 0x7402380a72226 0x24dc2758071128a 0x2f440588327045a))))) (q (q (q (q (w 0x164278903b09da 0x11a466d8860803b 0x251c1848db7092a 0x747838069131a) (w 0x2f4481d80e50162 0x13ac276893709e2 0x1402c80710c86 0x3b340df8bce803b)) (q (w 0xac423c8aef06fa 0x23ec001825f06fe 0x190c3868947116a 0x1b9c60b83f70936) (w 0x8ec6db8e31180a 0xfc00288cf0d42 0x24427e81e300b6 0x840984003803a))) (q (q (w 0x2f43a287e50e1a 0x26345e88ae101ce 0x2c0f18003134e 0xe00e8091000a) (w 0x1832010cd3b0ba5 0x740488bdd07fe 0x1661cf88ce808f 0x162034c4750041)) (q (w 0x1a646780691a7e 0xfc048800512ea 0x1b638d870d00b6 0x1b418f804511b1) (w 0x11c0f08035017a 0x26344d38003003a 0x3418f40458dbe 0x114019806b00d2)))) (q (q (q (w 0xfc00e8091000a 0x25d438d870d00b6 0x3600189a7131a 0x14006860311d5) (w 0x3638d870d134e 0x1160778f590641 0x11e0358c2904b5 0x162036ce8d0885)) (q (w 0x1b4010807304be 0x251c02390b500d2 0x860488005119e 0x55c83d85011111) (w 0x20241f6848913c2 0x34fc2d18abf1366 0x344a023c7fd0a7a 0x9a483d88890faa))) (q (q (w 0x1d6c73c89e104be 0x11e2d18047101a 0x33c3078937006e 0x1a245c38579127a) (w 0xc8c30180211152 0x11404880491f8a 0x18cc29880ed01ce 0xc4d3898d12ea)) (q (w 0x16c00687450aa6 0x14467801d007e 0x2d424483e2806f 0x1ff43f3853f0a7a) (w 0x9ac3ad87531366 0xdc1f480470b46 0x24dc2fb88cf127a 0x15e44a080cf0c1e))))))) (q (q (q (q (q (q (w 0x1a244e084b1170e 0xc8c30180211152 0x2440248fc512ea 0x3b400280e7008a) (w 0x269c319898d0aa6 0x14c401f805b0006 0x3600e800d0e8a 0x23ec44c85a31009)) (q (w 0x170402c4021919e 0x1c344d58706806f 0x2442bc8c4d170e 0xc9c0104045803a) (w 0x97c01b870d0dd2 0x1445a803f119e 0x2440068c1700b6 0x16c45a4021803a))) (q (q (w 0xec13b80b8806f 0x3fc1f887310ede 0x1e6429f853d007a 0x218c43081450f4a) (w 0x2a6c0608bb31666 0x23ea01dc25f0562 0x251c01d800d182e 0x24dc00288cf060a)) (q (w 0xdc022801d0122 0x32c4e1866a807b 0x8401e870d127a 0x86006801d0122) (w 0xc1447d803b1169 0x24449b8005119e 0x14c43a2870d128e 0x3460b805b0042)))) (q (q (q (w 0x39da010c045003a 0x5cc0a983c10bca 0x2d04158813705fe 0x22d403b881304be) (w 0x218c3d887a506fe 0x23ec54d88690e7a 0x226201ec947119e 0xf463b83c1048e)) (q (w 0x2a6c4a088690e7a 0x1c344a388fb06fe 0x154c3778745064e 0x1446780450042) (w 0x16c01f801d0122 0xc4ba800d182e 0x349451880c48007 0xc13a400d83c2))) (q (q (w 0x225c4af4003803a 0x7663585e30e3e 0x1aec26781b50bb1 0x2e8426f8f3f1a2a) (w 0x19b467f871320e2 0x1c3408140218bba 0x27a403b403d865e 0x39bc4098ebd02e6)) (q (w 0x1bd4431880d0f62 0xfc03f805b06fe 0xd2c00288cf0006 0x23ec48e8041128a) (w 0x247402089450696 0xc6074045928e 0x16c4a0880d008a 0x24740208945007e))))) (q (q (q (q (w 0x1fc1bf86f510c6 0x1446789470006 0x24740208945007e 0x2404831888e808f) (w 0xc02388ab11fe 0x1044a2805b007e 0x11400288cf123a 0x1c6c1a78226808b)) (q (w 0xfc0488003008a 0xf448e8041128a 0xf648e8041128a 0x1252022c5e50d91) (w 0xfc03f8365038e 0x1438689470006 0xf45c884eb008a 0x11e8158928808b))) (q (q (w 0x110445a87b11c4a 0x251487c910310ae 0x1260018005119e 0x175c20f80470a2d) (w 0x1fdc00785e51252 0x440c024817310ae 0x1144a2800321f2 0x13ac00288cf1722)) (q (w 0x3e6d7898f007a 0x207c1358ad913a1 0x20ac41787530366 0x2c7c2d28341067e) (w 0x22643098247178a 0x233c49f894111f6 0x24dc4a28005001e 0x84001807f018e)))) (q (q (q (w 0xdfc604402180b6 0x250447d88990c26 0x251c03a807f127e 0x3c00188cf0042) (w 0x8602d8945000a 0x1bca022c38d1289 0x15cc49f80450072 0xbc44a3849900fe)) (q (w 0xf400180210242 0x34c447402180b6 0x254c40d889e8073 0x1446788d11176) (w 0xf600780030042 0x97c18c8b7f11f5 0x22640af8005119e 0x251401088b5001e))) (q (q (w 0x7d2022c03d007e 0x2e8c47d894706fe 0x57c1598045112e 0x233c45a889904be) (w 0x1774010800f000a 0xf601e803f128a 0x3c0108c170481 0x2514307803f00fe)) (q (w 0x3e001803d21f2 0x8602080371289 0x20d44308aa911f5 0x2e3c4a3802104be) (w 0x14c43f28003001e 0x144678041128a 0x1bc438682788043 0x24f402089450042)))))) (q (q (q (q (q (w 0x2474001893f001e 0x2e047c3402189d6 0x1160078f86807b 0x224c090838f115d) (w 0x13ac49185ad123e 0x233c18289450082 0x11e010800f000a 0xd3c38d84eb044d)) (q (w 0x11e001804706ca 0xc00280a111f5 0x1260238021001e 0x1244a2805b0481) (w 0xc03f8021008e 0x8401f82748043 0xc9c10c402189d6 0x1e401d85530dde))) (q (q (w 0x25043788c4d060a 0x1cf443088630f62 0xdfc01f8fb110d2 0x840078005119e) (w 0x183c0018365126e 0x16c001803f1592 0x11e007893c8077 0xc03f80050175)) (q (w 0x2cd42a44049801e 0x29fc02d8ac904be 0x2e3c00288cf0092 0xc03f8047001e) (w 0xec1ea89108093 0x84308892d1442 0x1fc023800f171e 0x14467825f0092)))) (q (q (q (w 0xc53f805b1592 0x5540e9403b9282 0x185403c8b2900b3 0x20543f38427219e) (w 0x39cc410882d0f5e 0x97c3ad88350ea6 0xc1402d893f116a 0x3c5c78005119e)) (q (w 0x11c4a0803b00fe 0xe6c07a405b8006 0x20bc4f08e7904be 0x2034597835d0eb6) (w 0xef4881885710b2 0x3744f2806280d3 0x16c4a280691482 0x2e3c0028021119e))) (q (q (w 0x250401d807f001e 0x24a402380030092 0x14567403b8042 0x1260238003077a) (w 0x9ac201855d02ad 0x1a1c57d90911132 0x2e3c5298a27133a 0x3b34539405ba1f2)) (q (w 0x24dc49f805b102a 0x233c2118049018e 0xc023800f000a 0x12601d803f128a) (w 0x2b3c02dcf0d1219 0x11c1de80050092 0x22d2024c03b0006 0x243485d8a41067a))))) (q (q (q (q (w 0x43e400288cf06fe 0xfc4a280670006 0x251a031c03b0042 0xec024806300b6) (w 0xdfc584893e80b7 0x16c2118635128e 0x11c00288cf0092 0x8449480030076)) (q (w 0x1c541cb86688077 0x11e010800f0006 0x112024c003206a 0xec47d8037008e) (w 0x11601d88fa806f 0x2df470f8c5d0209 0xdc01080450e3e 0xbec5f3803c806f))) (q (q (w 0xec00786d511f6 0x25143e788fa807b 0x3a5201dc03b007a 0x251c6268375171e) (w 0xd9435c869500fe 0x3c0108003007e 0x14467803704be 0x14024403d808a)) (q (w 0x19c022803b001e 0xf6010803d128a 0x3174486888110f5 0x24fc44c85ab1c3e) (w 0x3c0018929127a 0x233c01b825f0042 0xf438f803b000a 0xac3d74003808a)))) (q (q (q (w 0x2472002c959116a 0x86020800f89d6 0x2a3a01bc03f128a 0x23944a285a31582) (w 0xee001821511f6 0x2a6401ec8031169 0x23ec00188e51132 0x1c3452a8d1d0e1a)) (q (w 0x34747638958808b 0xc38680450f5e 0x12022c87b0b82 0xc4728c6f1532) (w 0x17a45478940800b 0xbdc3f886cf0036 0x2394513802b116a 0x10448e88fb0006))) (q (q (w 0x3b2c09a404790f6 0x194459801b2072 0x1266fc80030fe2 0x714389803b1281) (w 0x12445a84eb00ce 0x1402387af12b2 0x24742e0800311ca 0x1643d89450082)) (q (w 0x2e4449e80032289 0x24746a689410ee2 0xee43d89450082 0x1262c78049021d) (w 0x1ffc4a085dd0795 0x16e44c800311ca 0xbac2d788451281 0x22d4162805b119e)))))))) (q (q (q (q (q (q (q (w 0x143e5893d0092 0x247401d8899008e 0xc47289450082 0x3e2002c87b11f6) (w 0xc4728c6f0e1a 0x11e86281848077 0x239419482151f8d 0x23ec45a82c50006)) (q (w 0x2264002803f1282 0x21ec002803b0b1a 0x3202024c0030077 0x16d202dc7df0c9a) (w 0x1443d8049031a 0x27fc092810a8093 0x1bc05987771302 0x171c13684930c42))) (q (q (w 0x2dcc1d7842502ee 0x1d6c3cc83310946 0x219c4948c4d165e 0x16740dd886310c2) (w 0xde43268b6d1c0e 0x1c342d1894720be 0xbdc47d82471532 0x250444c893d10f6)) (q (w 0xc4728005007e 0x12448e80c9126e 0x21ec3868a9880c7 0x1248254069800a) (w 0x1b643d80630b1e 0xf1c51f89cb0255 0x1c63e6886301ae 0x2f7405987971f79)))) (q (q (q (w 0x13d42aa87cb0b9a 0x44c28383c70a42 0x2b463f804d0246 0x5cc0378c030156) (w 0x348c77482990b4e 0x1fcc3d8875b1256 0x13cc49b8071101a 0xae40ae8e07127e)) (q (w 0x2a5c467898304ce 0x251c1bc806d01d2 0x163c486801b00d2 0xc47282f700c6) (w 0x23ec44c824710f6 0x2474002803f1282 0xc498401b8092 0xc00d803a8093))) (q (q (w 0x8540dd88ce8037 0x2db4431875b04ce 0x1c344a385a31942 0x23945c88d1d127a) (w 0xfc43d88fb0006 0x3ec201dc01b000a 0x251c1bc8ca104f6 0xc472893d008a)) (q (w 0x6c75e803f11f6 0x2e4401d800510f6 0x24da002c87b0036 0x218c6b38b6d0222) (w 0x2540b781290f62 0x23ec1bc85e5000a 0x24a44a3800311ca 0x289c6d78dca8037))))) (q (q (q (q (w 0x184c0b781290f5e 0x1404a80031282 0x6c3fa893f1252 0x6c2f286ab128a) (w 0x6e2f2801b2042 0x24f449485a31b99 0x233c15d82670b1a 0xc47288fb000a)) (q (w 0x243200dc01b0077 0x24a4002852b1e2a 0x86010801b8036 0xba44678b47128d) (w 0xfc4a088fb116a 0x2514275855f0f42 0xbd4001801b0042 0x3eaa022c005012a))) (q (q (w 0x13ac02286f107aa 0x1404a8021128a 0x2f3c7d540218036 0x1404a802109d6) (w 0x10444a2401b8036 0x24fc03f88da8043 0x1164a0800311ca 0x1364f7811f028d)) (q (w 0x24740208d111289 0x1c3452e803a80c7 0x209428c8dba80d3 0x1c4c070804480db) (w 0x13403681930d9a 0x1a44a2817d119e 0x2542d1897b116a 0x23ec00d889905a2)))) (q (q (q (w 0x18c00188e5000a 0x201c5e44045927a 0x13ac0228929000a 0x13ac3d3404580c6) (w 0x1404a85af1232 0x91c2d78940809b 0x22d4194815f1e32 0x2264168804d042a)) (q (w 0x251c1bc80050036 0xc47288fb008a 0x12cc0938754809b 0x1a641e380d7085e) (w 0x20bc39e8a77163e 0x218c4328869165e 0x2504650824716da 0x13449e859d006e))) (q (q (w 0x1400d889905a2 0x23ec022894706f2 0x404201bc00311ca 0x5cc4f7893b0276) (w 0x40e457f81530352 0x4a41e088b5064e 0x1e943d8873d1006 0x25443188690f16)) (q (w 0x24a41bc800505a2 0x1144a38247006e 0x23ec44c800311ca 0x13b42ba404d8036) (w 0x1ec44018129116a 0x3ec400280950f4a 0x313400d88990d1e 0xde4494804d0dee)))))) (q (q (q (q (q (w 0x251c00188e511f6 0x2432031c037008a 0x10bc5c284d9100e 0x1f3441680d70462) (w 0x3ec44bf875500c6 0x1344858a3f121e 0x2264168868f048e 0x23ec1bc80050036)) (q (w 0xdc494800311ca 0x2f22026c045128e 0x1344a0803f092e 0x1402280371252) (w 0x4a416f803c806f 0x226404a87a50f62 0x23ec01b80050036 0xf6494800311ca))) (q (q (w 0x11600186b511c9 0x218c0228f0d1791 0x144948067007a 0x2474275803f128a) (w 0xf601f89450082 0x11649e8ecd0e55 0x163404a84790021 0xc4728267008a)) (q (w 0xb4401e8941119e 0x23ec00d80051132 0x5cc4f487a68023 0xb4402284eb0022) (w 0x23ec01e8941000a 0x233c133801b1132 0xc472803705be 0x24fc7598e6e8023)))) (q (q (q (w 0x1044a2870d008e 0x226447d8003123a 0xb7c046803d1282 0x5c0088947006e) (w 0x11600280950036 0x10403f88751289 0x251c01e891d008a 0xf1a008c4eb0022)) (q (w 0x1e343e6888b0132 0x444ac87b30f62 0x2504123800505a2 0x6c44c88fb007a) (w 0xc01b82df0b1a 0x3dc7ae82068023 0xc0401e851f1e6a 0x6c00280950022))) (q (q (w 0x296c3ef4045806e 0xc4728045128e 0x226447d803d1282 0x11600d8011116a) (w 0x251c386869f040d 0x239445a893d00b6 0x250447d88990006 0x2540088301007a)) (q (w 0x11401b801b000a 0x226401e89410042 0x23ec00888b50036 0x35ec4bd893c8023) (w 0x24fc4a283750e1a 0x57c3af84111e32 0x22d41948215048e 0x2264168800311ca))))) (q (q (q (q (w 0x6c002803d1282 0xc47280f911f6 0x13b47c140218036 0x218c4a38c1f189a) (w 0x4449481290f62 0xc4728005012a 0xdc01082df119e 0x1c340238d50808b)) (q (w 0x1f343ff89450076 0x25449481290f62 0x23ec00d8899000a 0xf44a0800311ca) (w 0x8416f8011119e 0x2572002c045006e 0x315c435401192a2 0x8606389368037))) (q (q (w 0xde38190ff1891 0x145c08a131f0d 0x3c1c51d89448077 0x21ec0ca815f012e) (w 0x24f444c8ecd116a 0xbc417e88cf1282 0x387c01d82e505f6 0xbc4498403b800a)) (q (w 0x31ac403871505f6 0x243400280030076 0x11ac0e8804e8077 0x323c13e8ae508de) (w 0x20743d58dbf13ae 0x57c5b488091022 0x21f445b889b1292 0x1fc00188e51296)))) (q (q (q (w 0x98469e80ae807b 0x11600282e51fb2 0x2bc3e780c301f1 0x11400e800311ca) (w 0x2df407c401d800a 0xc472801d17ce 0x315450c401d800a 0xfc4a28c4d0082)) (q (w 0x3244a3800311ca 0x3f5c7c1403f803a 0x1401f80af008b 0x1201fc8cf003a) (w 0x7401f803b1596 0x3f413a401d8076 0x2ba01fc00505ca 0x142f78be71406))) (q (q (w 0x17a418b403f807e 0xfc024800506a2 0x63a00ec03b003a 0x21aa01fc87900aa) (w 0x41bc01f852718fa 0x11e02086ca807f 0x2512026ce370009 0x2482023c003008e)) (q (w 0x22bc491804f98fa 0x138400d40559126 0x89c19380550816 0x24dc157803d008e) (w 0xc4728267018e 0x2e3c38a8a570bde 0x144ed807f0bc6 0xec00e804d0bd2))))))) (q (q (q (q (q (q (w 0x33d4002801d1702 0x11a00dc01d000a 0x1438a8aa5008a 0x6c02685e90bde) (w 0x747f8803b003a 0x2354002401b800a 0x243400e801b119e 0x111462e8faa8037)) (q (w 0x2514002871b09fe 0x1200ec01b0082 0x2dda01dc01b225e 0x25044a3802b10c2) (w 0x251445a893d1252 0x239438d871f0e2a 0x6a01ec0050006 0xea022c87b0a56))) (q (q (w 0x740078937007a 0x33bc5728270801f 0x294c52a83c90c36 0x3c27580c8803b) (w 0x1bcc27488608077 0xc4728ca1116a 0x1405f8945128e 0x2514033800f018e)) (q (w 0xec0078005017e 0xec5f380488077 0x3e002800f018e 0x307c430802b1169) (w 0xae033800311ca 0x22d201dc26504a5 0xc4728945108a 0x3c1c7ec88d0807b)))) (q (q (q (w 0xf644c8005007a 0x94c47c85cf03e1 0x1360028a03073a 0x22641658a490091) (w 0x250401e8005116a 0x1565bf8004807b 0x251201ec00f007a 0xd2c4a388cf0056)) (q (w 0x1401e8d9d02de 0x3a015c4eb001e 0xac131403d80aa 0x251401d804c80ab) (w 0x1400782e500aa 0x22bc0278892809b 0x1565c08004809f 0x287409681c1081d))) (q (q (w 0x31c01586771af6 0xec0268d9d0e2a 0x16e002800f04a6 0x16c027803f1d2d) (w 0x15415782fd0272 0xac00d84450076 0x3c0028d9d007a 0xfe001804d1736)) (q (w 0x22bc44982b3008d 0x233c01f89450082 0x3c0028d9d009a 0x3e2a01ec03d0056) (w 0x2514020803d0006 0x2e447d540038056 0x6c222800f0006 0xd2c02440038056))))) (q (q (q (q (w 0x14001800f007a 0xc06182748007 0x2df4001400f800a 0x3fc4002401b800a) (w 0x30c001402b8006 0x6c7c34005800a 0x3a002c02b000a 0x54c2c5401b89d6)) (q (w 0x44022402b864e 0x3c00d8929000a 0xb5444340038006 0x3e0018ebe800b) (w 0xa9c15682af2199 0x46001864312c2 0x6e18e82230649 0x8c32f403d9ede))) (q (q (w 0x1ada011c48703ce 0xc4b5403f898a 0x2ee44ba84f10083 0x172449e4045874e) (w 0x2e3c36288471032 0x253440b83d2808f 0x3c8c321804712aa 0x6c19283270232)) (q (w 0x6745c7814f17b6 0xab40b980c7008a 0xc1d382a7055e 0x11600189428037) (w 0x112008c011129d 0x440c42b8a4b0d8a 0xabc791801121f2 0xa9c16d82ad0322)))) (q (q (q (w 0x434a008cb3b074e 0x93a023c63f17de 0x2f3462481db007e 0x11c0da81b90022) (w 0xb6c59d82ad0312 0x22008c3a7054e 0x443ba804b0086 0x6c0c88189090e)) (q (w 0x461d380c7055a 0x6e243802303fd 0x8e60e86730e4d 0x2b4401e814d022a) (w 0x124479180c700a6 0xe9c71782e70a36 0xc011403f8006 0x25845b189548047))) (q (q (w 0x2d8c43f40438006 0x11e77888310a5a 0x8c04584fd0086 0xf40e7814d064e) (w 0x190c063805315a2 0xb9c28d84911e46 0x29aa011c3a71c5e 0x22e2011c023007e)) (q (w 0x207c2ff889d1a42 0x1145c786c51082 0xfe321867314fe 0x100400980031da9) (w 0x146c27e82e30a1a 0x3f4c01f8f231892 0x307401280e31dde 0x53408a865f01ce)))))) (q (q (q (q (q (w 0xabc01e8023039e 0x4400d80531c8a 0x3a012c0c7074e 0x3074777803f00ba) (w 0x24c1818083010e 0x73c0a681d70016 0xf5c157803d0046 0x14c7228025063e)) (q (w 0x31c1d380110036 0x11947a6400b8006 0x131c04785f109d6 0xc4777867309a2) (w 0x13f2007c003002e 0x3c01a808b008e 0xb7428d8f230c86 0xf401181cf0016))) (q (q (w 0x3914012831f064e 0xe9c008801b00a6 0x403c45e400b818e 0x3c8c4068c490626) (w 0x10c36c864310ae 0x2c4b08da51142 0xf401181cf00a6 0xc9c00880c70036)) (q (w 0xc1d38025063e 0x124408e87c28017 0x2e008800b1ad2 0x84c11983671e45) (w 0x2c0638033074e 0x31c10981dd12ea 0x3e0058033074e 0xc9402580e50011)))) (q (q (q (w 0xab477d822f063a 0x31c005802f001e 0xc48a4009874e 0x235c2bb89028017) (w 0x23ea007c0031e22 0x127c3024011849a 0x1ba46d48d07002f 0x6e315870f0cce)) (q (w 0x3cc1b482011cbd 0x380c00d81eb0cce 0x5c50b401b8e1e 0x18ac7018b0d0036) (w 0x250a00bc6670e1e 0x2f8a008c0030022 0xd200dcc490e02 0x112006c00d154e))) (q (q (w 0x26d40ef40238026 0x13d420d40258cce 0x13ac018d079086a 0x76435486ad004a) (w 0x9631680450046 0x2a5201ecde511c9 0xb54521403f8006 0x250c4a2887b007a)) (q (w 0x4430780250006 0x3f444674043802e 0x289c4668944808f 0x1261de80471082) (w 0x12e21a8ea90559 0x12c026c4eb20f1 0x3ac75b860d197e 0x250c0638049010e))))) (q (q (q (q (w 0x5c00886670086 0x94317862d0c1e 0x250a012c0230006 0xfec264843f009a) (w 0x940658ab71a52 0x25d47d440438006 0x53c0138eb71862 0x181c0638043197e)) (q (w 0xc01280cb0cce 0x3c8c31e8d28804f 0x26d46248cbb001a 0x9c7188d250046) (w 0x360128667018e 0x31243858e7d01d5 0x3ac0438a94804f 0x25d4718802709d6))) (q (q (w 0x199c0128011077a 0x38c44ba40278006 0x1adc0fe82588087 0x132426185f50c12) (w 0x441de8667086a 0x126001800d004a 0x2392025c0030145 0x13ac1b6804b0506)) (q (w 0x1244e08ea9195a 0x31c624870b004e 0x5c00883bd0cce 0x77a013c003001a) (w 0x199c0138033005e 0xc0de8a94804f 0x2512019c4eb005f 0x7341254017802e)))) (q (q (q (w 0x99c15e879f0782 0x16344678101065a 0x5c01e862911ca 0x289c4c8873d127a) (w 0x11c420883f1096 0x6941de80c7126e 0x3401380450066 0x94021868f0022)) (q (w 0x2aaa006c0230cce 0xc2f840118116 0x960018726802f 0x1c92013c00312a9) (w 0xc48140338006 0x10e00188a0807b 0x3e42023c0031821 0xc66b40498006))) (q (q (w 0xe00181ec8097 0x27ec102825d1781 0xb2447d404f8322 0x179c0274053916a) (w 0x1c44460404f802a 0x16e11b831080ab 0x18202ec35f1191 0x179c05240618bce)) (q (w 0xbe017804080c7 0x24ca033c2c90671 0x1b7c22640698bbe 0x1c6054804480db) (w 0xa52039c6470f59 0x13b449b407593ca 0x1e6279893680ef 0x24da03fcf1d126d))))))))) (q (q (q (q (q (q (q (q (w 0x159c49b408388fa 0x2362b489368113 0x172047c5370ae1 0x8d4284405d8e22) (w 0x177c0b140919c86 0x90c4e08bd08127 0x8440fd409792ea 0x3c9455640998e1e)) (q (w 0x21603780850536 0x38d204dc5df0a9d 0x398c145828f05b6 0x2861aa8dc1146e) (w 0xa604680890051 0x3d4a02cc21b00b1 0x2d9c1ce803700b6 0x2b3415340378e22))) (q (q (w 0xb3444c405b83ca 0x20433780628147 0x1f242f68257046e 0x206041860480c7) (w 0x112041c3630395 0x1c7404140a5a13a 0x21b2041c25714a2 0x19e4040406380c6)) (q (w 0x19840c085968103 0x2a449f40a78716 0x2ae0cb813a8153 0x70c08d822b076d) (w 0x2be0c48e2f0552 0x13c43b881890275 0x294401940b189d6 0x59c05740b38dd6)))) (q (q (q (w 0x13ec70088ce815f 0x383205ac94711f6 0x233c44c88e502ea 0x2ee205cc94711f6) (w 0x2cc71940bb9e96 0x2f627580228167 0x250205fcd871251 0x30649f893d1886)) (q (w 0x1e42061c7db08d9 0x2392062c3bf0ade 0x275a063c94706f2 0xb9c027405980b2) (w 0x31e06388fa809f 0x162064cd33127d 0x2c0c3238de10212 0x147405d40599636))) (q (q (w 0x142405040bb887a 0x20bc50580588143 0x20fc0b08159103e 0x1b144058841108e) (w 0x2f7c45785a500a6 0x3365fd86c48197 0x25d403581e317d9 0xd5410e406b8d3a)) (q (w 0x34e15e8b14819f 0x1ac4ba81e311d5 0x2482035c355019e 0x111c02c40cb8196) (w 0x317c3498039048a 0xe640f8a530c8e 0x1afc2d4805104f9 0x34840af876b080e))))) (q (q (q (q (w 0x22e444e8c2300ce 0x20bc505803911fe 0x211c41f8a5314aa 0x325c62780cb1082) (w 0x9c03980428073 0x9e0248039007a 0xe641f86431d31 0x2684217840d1cf1)) (q (w 0xf0a01ec97f0eaa 0x62a021c3c71c36 0x10e42ed404982be 0x33ac485818280a3) (w 0x349c33140679396 0x1ce50589911396 0xa5c2e285c300e9 0x26440398bbd1ce2))) (q (q (w 0x21c00140759416 0x20243d08b2a8007 0x2ce1aa80b28197 0x41e2067c3550dd1) (w 0x251c01380d59196 0x23c03c4027860a 0xed401380b3095a 0x2ce00980bd0c1e)) (q (w 0x2cc06783b3004d 0x9e05e80130066 0x31c49f88cb0e81 0x4c47d894120f2) (w 0x9e0138947017a 0x267c30a813d00b1 0x207c529893f0766 0x211c40c882f1082)))) (q (q (q (w 0x400441f8a0b16da 0x23ec4a380271282 0x31e01788988167 0x23ec36282d3016a) (w 0x9c05e80b3019f 0x383406388ce804f 0x35e47d80b39fa2 0x204a013c0270089)) (q (w 0x41da06ecf3100d6 0x4c06e817300a2 0x3f4415e883f1322 0x23ec01388cf06fe) (w 0x251c32180bd123a 0x37e35e805081bb 0x38e00980e1a0f2 0x37632180bd01ba))) (q (q (w 0x21ec44c804f119d 0x14cc83c8e0d1fa2 0x3cea027c91d11f6 0x4c299887b010e) (w 0x1bd41ba837f119e 0x13c41f8a0b01ba 0x251c05e891d11f6 0x2340448eba81bb)) (q (w 0x28446740899b52 0x1bd4472837506fe 0x20fc50580bf16da 0x251c05e8ca101ae) (w 0xcc013808901ba 0x19c02b81ee804f 0xe0c1bf8589007a 0x12ec37985251dce)))))) (q (q (q (q (q (w 0x111c2d18a09141a 0x24f465088b51216 0x211c40c891d1282 0x2104529883f1416) (w 0x37401380530d8a 0x11447d80bd128e 0x33847b08028804f 0xce03c80128053)) (q (w 0x11bc1f9852f0859 0x212441a88a5080e 0x226201ec5a51082 0x247401e8e0d01aa) (w 0x226201ec5c11252 0xf44674057837a 0x1cd43ac87e101c2 0x160c2c086430cba))) (q (q (w 0xf62be892911f6 0x14cc706805710f5 0x2ee40458f4880af 0xdd44ba81970176) (w 0x282c5b686f511ca 0x38044678057107e 0x24fc47d8027007a 0x15f449480bd123a)) (q (w 0x284001403d8066 0x50c1ba8183055a 0x35b48188de702e6 0x267440c8a0b1f3e) (w 0x33c4208847107e 0x24f427d80b51c02 0x23ec49f8929007a 0xcc2c0857d0b06)))) (q (q (q (w 0x38c4674003817a 0x1bcc54d8643017a 0x2f4c49e883f1416 0xc49f883f1416) (w 0x2f4059400391f6 0x1144a388fb0006 0xf605e891c8007 0x15e05e80790081)) (q (w 0x1ec6ec817f1bed 0x101c8718e790b76 0x1cf43bd8769114a 0x294c6ac88351322) (w 0x20fc425897f0eb2 0x168c36280a71082 0xaf41bf806b127a 0x23ec48e88cf1252))) (q (q (w 0x2f42c0857d0b06 0x251c001826f00ae 0x1ae525859080cf 0x251c033859b10c6) (w 0x1ca033c04511ca 0x210441f88350b46 0x22d412f8fd106fe 0x17dc34788fb119e)) (q (w 0x1ce0228947014a 0x99c7e88075107d 0x17dc34788cf11f6 0xaf447d4075860a) (w 0x251c03a807b919e 0x1cc0338045185e 0x19e02b80270006 0x53c362803917d9))))) (q (q (q (q (w 0x27346dd842111ca 0x21c2848e430136 0x41e4020802f05ba 0xc01380bd007e) (w 0xb4c063403980ce 0x23ec03380bd0072 0x24f201cc045128e 0x247445a88990092)) (q (w 0x325c024c84114a6 0x104655802f11f6 0x9c00180bd20f2 0xe022803900ce) (w 0x25d40a5821715c1 0x25a013c3551806 0x12f401a8027131a 0xefc2b789170036))) (q (q (w 0x3934472402786aa 0xe649f88cf127a 0x229432487ef09b5 0x25042038b1f170a) (w 0x272033c0710766 0x19a039c003017a 0x13c2068847105e 0x226403980710192)) (q (w 0x41e4222803f007a 0x2f447d82bd127e 0x239413380c8807b 0x41e4465803d009f) (w 0xf605e88fb057a 0xecc4f082f31c21 0x294c40c893d1f4e 0x1cc7e88841108e)))) (q (q (q (w 0xf447d803f06aa 0x13c01180bd119e 0xf647d88cf057a 0x5cc7e8899301a5) (w 0x19dc013805111ca 0x233c47d804120f2 0x9e001803d017a 0x39d47da80170061)) (q (w 0x276423b80c50d0a 0x12f44ba803515c2 0xefc2b789170036 0x10401f800d06aa) (w 0x9c00180bd007a 0x25d478283c2802f 0xbcc00a80ad0246 0xddc582806f12b2))) (q (q (w 0x264439e801711ca 0x9c7e8883f1096 0xaf40209079007e 0x5605e88fb119e) (w 0x8c01f827320f1 0x11400180bd002a 0x233c12f80c8802b 0x5e00a8053116a)) (q (w 0x19dc21c808501d5 0x20d44c885a3127a 0x97c3628841107e 0xfc0209079119e) (w 0xc45a80bd002e 0x1b1200bc01500a6 0x23ec0178b9d0092 0x2f402980170082))))))) (q (q (q (q (q (q (w 0xe0228003002a 0xf9a00acabf0195 0x24f200bc00305de 0x13ac83c88cb107a) (w 0x1b1445a825f1082 0x17c83c401b8026 0x213c00d8027800e 0x29200dc8cf0006)) (q (w 0x213c00d8031804e 0x113c0ad401b8006 0x7c0d7869b1932 0x1efc1a381f3085e) (w 0x27c3aa8bb101b6 0x1b5412f89e302be 0x21045298003077a 0x2644423878d105e))) (q (q (w 0x1b1441f8a0b1bda 0x9e0138002803f 0x12dc503861f0f81 0x97c0af801f0ca6) (w 0x233c44c8027116a 0x25400183bd0daa 0x282c4208a55060a 0x6c42786c5107e)) (q (w 0x6e42780030062 0x275c587813f00b1 0x2b9c1d988b50c36 0x20bc41f8a0b127e) (w 0x2104529881f108e 0x6c05283050d8a 0x7e7fe90788037 0x213c001801b000e)))) (q (q (q (w 0x143c000401b9282 0x4c08383851312 0x282c4c888cf11ca 0x2e6c3628841107e) (w 0x6c4278095014a 0xc1af8f9c8003 0x213c000800720f2 0x2f4427840018006)) (q (w 0x6e0018391069e 0x22d44eb82cf0199 0x9e49f887b15ce 0xe4469881cf0036) (w 0x4f200dc0010006 0x31ec1c481830c3e 0x168c5068a710976 0x20644208a531dce))) (q (q (w 0x20fc5058387108e 0x94400940318d8a 0x29545728031127a 0xb3c68786c51082) (w 0x21ec47288b501f2 0x6c00082930006 0x741838b028063 0x20fc1f7848f1416)) (q (w 0x1b140548ab11082 0x22d40138215059e 0x21ec57383b311ca 0xfc00d8031127e) (w 0x766b180128037 0x400d88e50006 0xc60de8040804f 0x411f802701f2))))) (q (q (q (q (w 0x6f4009401b8036 0x460088f40804f 0x38d460280c302d9 0xf61cc872e806b) (w 0x3447214035806a 0x390c35e80498122 0x19d483c807d0026 0xd7c000884f0c2e)) (q (w 0x64a080030036 0x251a00dc39900b5 0xec00940018002 0x74a01dc0010006) (w 0x1f743c989a1196a 0x18645a18b2907d6 0x39e4773820f0182 0xecc49f89c90ca2))) (q (q (w 0x205440487a11042 0x2afc3ad850f0452 0x168c009852f106a 0x233c48e893d04be) (w 0x400188b50042 0x250411f803b014a 0x1c4434f8012809f 0x1460018001009e)) (q (w 0x44745b384eb0c9d 0xc388839d0e0a 0x2d9c3278037007e 0x13c1ce8705223a) (w 0xc00087110076 0x154036403780a2 0xee00189ed1c52 0xdc71482ed01e1)))) (q (q (q (w 0xec04780030002 0x174714802105da 0xee0018001006e 0xc00082031c51) (w 0x5c01f404f806e 0x84027808f01da 0x43888e2900ba 0x601b803b0006)) (q (w 0x4406f4017808a 0x924001401192ea 0x13e0de80628077 0x20c02790790089) (w 0xc00b871d007e 0x13e00180171452 0x13c0018a290081 0x264498804f802e))) (q (q (w 0xfa028c0170046 0x8c0288d631452 0x952011c003002e 0xd7c38e8f9d1882) (w 0x12b404740518006 0xa46ed81c901e2 0xb6402880030e3a 0x5e00180170046)) (q (w 0x560af85a50029 0x24fc3158be102c9 0x22d448e825f002a 0x2940278899119e) (w 0xec001871d002e 0xc5148013006e 0x41e200ac045006e 0xa601f8023800e)))))) (q (q (q (q (q (w 0x1140018017002a 0xc5148000802b 0x502000c045002a 0x34e448487491a26) (w 0x2954223844b0ac2 0x31e44208a53144e 0x44a2400382be 0x5e2818178802b)) (q (w 0x251401bc0031131 0x445a80411196 0x233c4ea88288077 0x14a422585610976) (w 0x289c40c8a0b1322 0x2104423883f1132 0xfc4a386c50006 0x42d189450082))) (q (q (w 0xec020893d0492 0x5c0d1403b916a 0x24f446785a304be 0xc44c88cb005e) (w 0x44a288fb0082 0x251c05b80208007 0x23ec4a2833d0006 0x247400088b50076)) (q (w 0xfc29480408007 0x29445a80a3002f 0x11483c800300a6 0x29403080a28007) (w 0x41e446580368077 0xde00a88b50082 0x13e2ab88431281 0xdc029803b20f1)))) (q (q (q (w 0x3e1a01bc91d116a 0xee000804f0042 0x294051803121c9 0xdc45a80150076) (w 0x8fc022891d0006 0x20a463d8d708007 0x20042d184bb1a6e 0xcdc3c74031944e)) (q (w 0x211c40c88410062 0xc6362883f1416 0x18a436c81f70b71 0x1e7c06c8b4a806f) (w 0x87c105802d0682 0x10a016c5a30976 0x3ec1c18de30e96 0xdc425873d005a))) (q (q (w 0x34dc2d18a53144e 0x211c40c821f1082 0xb6362883f1416 0x9201bc0010c71) (w 0x47c340258002 0x10e0008f948077 0x405a025c0010095 0x4204404f8002)) (q (w 0x14e00082c080a3 0x12a000c0010011 0x39a448b89c116e2 0xe00180448013) (w 0x10c421a83991099 0x15671789748097 0x1b5c02cc5571239 0x176709893e80b7))))) (q (q (q (q (w 0x251c472803100f1 0xa2018c015127a 0xc4009405f89d6 0x28ec01586d88063) (w 0x174420402b8c3a 0xc00682d90d8a 0x1b1401c884080bb 0xe6018805d001a)) (q (w 0x1b144208a2721f9 0xc70988e880bb 0x3401c805c80c7 0xa018c0150062) (w 0x1344b6403984e6 0x239489c894080bb 0x1941508fa480cf 0x1b67278a1f0006))) (q (q (w 0x2502037c4eb12d9 0xae001893d0056 0x24f446785a32049 0x289c4728a530056) (w 0xae01886c51082 0xc4033ca4300cd 0xfa015c0150056 0xac11f802900d2)) (q (w 0x26c01540298006 0x1f1405c40318026 0x10e4287802b21c6 0xa4018802b0bbe) (w 0x4a014c013047e 0xa6014802b082e 0xc0c882db0125 0x383c0a484548063)))) (q (q (q (w 0x3e74459832706b6 0xf421b8ba700fa 0x2382034c00305de 0x2d342ab8927066a) (w 0x1b1404088530c3a 0x4601580290022 0x1e401480690081 0x10600180070056)) (q (w 0x249c038c3351245 0x2d34420855700c6 0x4487c80410d8a 0x1c177803d00d2) (w 0x213c00180290056 0x249c03888e08023 0xb6401a8288807b 0x2ac03f40358006))) (q (q (w 0x1b64193803500f2 0x1843628841144e 0x44015860f05b2 0x1c01f40358006) (w 0xdc0018077006a 0xf201ac0110052 0x1b145a68557047e 0xa400880350c1e)) (q (w 0xd6003884e8023 0x393a01bc0390025 0xdc01f800311e6 0xc0158011006a) (w 0xc2f388a28023 0xa400880668057 0x5400984eb20f2 0x640578fba8023)))))))) (q (q (q (q (q (w 0x6444ee81bd0876 0x117a00cc00305b6 0x5c23184e3082a 0x5e00185ed0096) (w 0x3c7c19380532175 0x132c26982890af2 0x124557894706ea 0x390c2848087120a)) (q (w 0xc0268011055e 0xd616b88988053 0x4401a802910f5 0xa00bc04d002e) (w 0x21ea00bc01700be 0x4a01ac8cf0586 0xba00bc015002e 0xb4c44c4037847e))) (q (q (w 0xdc01ec01111f6 0x144834041802e 0x23ec1698892800b 0x12e77585250093) (w 0x13644d82d311f9 0x104029c07b0021 0x19bc0704017802e 0x4415784eb0036)) (q (w 0x231200dc013002e 0x3ce44ee80190842 0x752018c0030062 0x5c0088031141e) (w 0x5e00980030036 0x14c009800300be 0x6e01d8017802e 0x11a018c41d0025)))) (q (q (q (w 0x17c00d8031004e 0x10a00dc0130006 0x134c78f80df0052 0x5cc55785790996) (w 0x1c7218087120a 0x8fc83c80030036 0x6e11f803f0026 0x9e00d802700a5)) (q (w 0x1402782d500a1 0x231400c800a800b 0x3ce44ee802b0842 0x9c0078017000a) (w 0xf400180110036 0x21c00940058036 0x2e0018005143e 0xc00882af0161))) (q (q (w 0xabc1ce8054802f 0x2c7c180050022 0x1dc40014017802e 0x4400b80348033) (w 0x1f483c8019002f 0xa00bc0170006 0x4234008401980da 0x5e00b80050032)) (q (w 0xc00b800b0045 0xdc029800b909e 0x5a4707820c802f 0xabc03288b3104a) (w 0x5c008800b12e2 0xb4c44840198006 0x14bc02580390bf2 0x5c4b880190092))))) (q (q (q (w 0x1600580050022 0x75415780b10005 0x440058005001e 0x1a002c005007e) (w 0x1e0018005003a 0x1c001801f0009 0xc3b8802e800f 0x232c016893c8017)) (q (w 0x69447d801300f6 0x2c4a3868f000e 0x3272005c01500ba 0x132007c913074a) (w 0x24fc5518b4d0cae 0x32444e6837521f2 0xb7400380050026 0x3a008c0590006))) (w 0x1411f80110bbe 0xf8006 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,140203437547703),(1,180),(2,1523833),(3,12953264249),(4,9445881512851316146363),(5,1144046807845904505),(6,17114734827),(7,4888558421690400337540418525667419),(9,1753209),(10,124),(16,2089050),(18,17248944320),(25,991322),(29,17047617766),(31,1736856),(34,120),(43,90),(44,116556621914203),(45,1711484415022825563),(53,231460084039801),(55,14295826553),(261,8458710699116307488826641302667292),(287,1745017),(717,1720480622986649694),(862,127008022913191),(1036,3481959),(1208,864791195288543289),(1285,3383679),(1445,563016480049299512),(1446,563016481123303480),(1492,16107151469),(1621,1085496718316462281),(1825,968374537346662553),(2108,14228717689),(2147,8818115693112566972478),(2172,15704498285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2438909 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x23ec49e83410415 0x2064505859b0b06 0x2104423883f03f2 0x25c43628b4d1696) (w 0x174a008c059000e 0x32ac1bf90f9218e 0x23ec00988cf0872 0x16400885df000e)) (q (w 0x2c02b800f047e 0x41e4037800b928e 0x215a005c0150016 0x43e4007c05b00d6) (w 0x4010823f0023 0x2c0068007000a 0x390c001400b802a 0x2c010803a8007))) (q (q (w 0x5e005803a801b 0x5c00480010021 0x9400284eb001a 0x600980070016) (w 0x400986bd0005 0x3c0058ba88003 0x8fc0198001000e 0x11411f803f002a)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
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
  intro h44 h48 h50 h52 h58 h59 h61 h64 h105 h112 h114 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3746,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1091 70),Z1693,Z2729⟩,⟨⟨Z504,Z4028,Z504,Z504⟩,(R Z1295 u58 58),(R Z1900 u69 69),Z2849⟩,⟨⟨(R u7 Z700 7),Z4098,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1422,(R u44 Z2128 44),Z3247⟩,⟨Z916,Z1543,Z2396,Z3496⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3805,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1129 7),Z1749,(R u50 Z2766 50)⟩,⟨⟨Z559,Z4045,Z559,Z559⟩,Z1356,(R u70 Z1941 70),Z2888⟩,⟨⟨Z735,Z4118,Z735,Z735⟩,(R Z1478 u125 125),(R (R Z2221 u108 108) u123 123),(R Z3311 u112 112)⟩,⟨(R Z949 u67 67),Z1570,(R Z2433 u112 112),Z3563⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3859,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1172,(R Z1795 u67 67),(R Z2805 u114 114)⟩,⟨⟨Z616,Z4062,Z616,Z616⟩,Z1384,(R u71 Z1988 71),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z800 1),(R (R Z4143 u48 48) u112 112),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1497,(R (R Z2301 u41 41) u61 61),Z3351⟩,⟨Z992,(R Z1609 u64 64),Z2594,Z3602⟩⟩,⟨⟨⟨Z459,Z3882,Z459,Z459⟩,(R u57 Z1223 57),(R Z1847 u108 108),Z2824⟩,⟨⟨(R u70 Z661 70),Z4079,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1406,Z2043,Z3199⟩,⟨⟨(R u50 Z863 50),Z4165,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1522,Z2348,Z3408⟩,⟨Z1045,Z1635,Z2680,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3775,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1099 70),(R u50 Z1705 50),(R Z2750 u125 125)⟩,⟨⟨Z516,Z4032,Z516,Z516⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1912 6),Z2855⟩,⟨⟨(R u7 Z706 7),Z4102,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1431,(R u105 Z2150 105),(R Z3262 u123 123)⟩,⟨Z926,Z1550,(R Z2404 u48 48),Z3509⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3826,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1142 71),(R Z1768 u3 3),(R u50 Z2771 50)⟩,⟨⟨(R Z575 u108 108),Z4049,(R Z575 u108 108),(R Z575 u108 108)⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1949 70),Z2896⟩,⟨⟨Z751,(R (R Z4124 u48 48) u112 112),Z751,Z751⟩,Z1482,(R u44 Z2231 44),Z3317⟩,⟨(R Z973 u52 52),Z1575,(R u57 (R u50 Z2497 50) 57),Z3569⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3863,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R Z1184 u8 8),Z1803,Z2809⟩,⟨⟨(R Z627 u69 69),Z4066,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1388,(R u71 Z1997 71),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u1 Z811 1),Z4153,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1508,(R u105 Z2309 105),Z3372⟩,⟨Z1001,(R Z1613 u64 64),(R (R Z2616 u52 52) u59 59),Z3614⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3886,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 Z1231 57),Z1852,Z2835⟩,⟨⟨(R u70 Z670 70),Z4085,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1410,(R (R Z2062 u72 72) u112 112),(R (R Z3206 u122 122) u125 125)⟩,⟨Z876,Z1528,Z2365,Z3425⟩,⟨(R Z1054 u69 69),Z1640,Z2690,Z3670⟩⟩⟩,⟨⟨⟨⟨Z161,Z3783,Z161,Z161⟩,Z1105,Z1720,(R u50 Z2754 50)⟩,⟨⟨(R Z524 u67 67),Z4036,(R Z524 u67 67),(R Z524 u67 67)⟩,(R Z1321 u122 122),(R u6 Z1920 6),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4108,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1453 u61 61),(R u44 Z2175 44),Z3294⟩,⟨Z933,Z1561,Z2422,Z3517⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3830,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1150 71),Z1774,Z2787⟩,⟨⟨Z580,Z4053,Z580,Z580⟩,Z1376,Z1958,Z2903⟩,⟨⟨Z777,Z4129,Z777,Z777⟩,Z1487,(R u44 Z2238 44),Z3321⟩,⟨Z978,Z1581,(R u57 Z2505 57),Z3575⟩⟩,⟨⟨⟨Z431,Z3873,Z431,Z431⟩,Z1200,Z1826,Z2813⟩,⟨⟨(R u6 Z635 6),Z4071,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1392,(R u71 Z2003 71),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4157,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1512,(R Z2326 u125 125),Z3378⟩,⟨Z1022,Z1620,Z2639,Z3619⟩⟩,⟨⟨⟨Z477,Z4018,Z477,Z477⟩,Z1270,(R Z1874 u5 5),Z2839⟩,⟨⟨(R u70 Z677 70),Z4089,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1414,(R u121 (R u105 Z2100 105) 121),Z3211⟩,⟨(R (R Z897 u66 66) u114 114),Z1532,(R Z2377 u112 112),Z3446⟩,⟨(R u6 Z1069 6),(R u1 Z1659 1),(R Z2695 u114 114),Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3789,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1122 7),(R (R Z1743 u66 66) u114 114),(R u50 Z2759 50)⟩,⟨⟨(R u44 Z545 44),(R (R Z4040 u48 48) u112 112),(R u44 Z545 44),(R u44 Z545 44)⟩,(R Z1345 u59 59),(R u6 Z1925 6),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4112,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1462,(R u105 Z2207 105),Z3301⟩,⟨Z942,Z1565,(R Z2429 u112 112),Z3543⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3839,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1156 71),Z1780,(R Z2800 u114 114)⟩,⟨⟨(R Z601 u5 5),Z4058,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1380,(R u7 Z1974 7),Z2909⟩,⟨⟨(R (R Z791 u72 72) u112 112),Z4134,(R (R Z791 u72 72) u112 112),(R (R Z791 u72 72) u112 112)⟩,Z1492,Z2278,Z3333⟩,⟨Z986,Z1585,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3591⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3877,(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1210 u72 72),Z1835,Z2818⟩,⟨⟨(R u6 Z648 6),Z4075,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1402,Z2023,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u50 Z854 50),Z4161,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1517,Z2336,Z3385⟩,⟨Z1037,Z1628,(R Z2645 u123 123),Z3633⟩⟩,⟨⟨⟨Z493,Z4022,Z493,Z493⟩,(R Z1291 u58 58),Z1884,Z2844⟩,⟨⟨(R u7 Z688 7),Z4093,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1418,(R u121 (R u105 Z2107 105) 121),(R (R Z3236 u59 59) u64 64)⟩,⟨Z903,Z1538,Z2382,Z3488⟩,⟨(R u6 Z1077 6),(R u105 (R u65 Z1675 65) 105),Z2707,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1093 70),(R u50 Z1696 50),Z2730⟩,⟨⟨Z506,Z4029,Z506,Z506⟩,Z1306,(R Z1901 u69 69),Z2850⟩,⟨⟨(R u7 Z701 7),Z4099,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1427,(R u44 Z2130 44),(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z919 u3 3),Z1544,Z2398,Z3500⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3806,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1130 7),Z1754,Z2767⟩,⟨⟨Z564,Z4046,Z564,Z564⟩,Z1365,(R u70 Z1944 70),Z2889⟩,⟨⟨Z739,Z4119,Z739,Z739⟩,(R (R Z1479 u89 89) u125 125),(R u44 Z2225 44),(R Z3314 u112 112)⟩,⟨(R Z950 u67 67),Z1571,(R u57 (R u50 Z2490 50) 57),Z3564⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3860,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1174,(R Z1798 u67 67),Z2806⟩,⟨⟨Z618,Z4063,Z618,Z618⟩,Z1385,(R u71 Z1991 71),Z3052⟩,⟨⟨(R u1 Z806 1),(R (R Z4144 u48 48) u112 112),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1499,(R (R Z2302 u41 41) u61 61),Z3352⟩,⟨Z998,(R Z1610 u64 64),Z2607,Z3603⟩⟩,⟨⟨⟨Z460,Z3883,Z460,Z460⟩,(R u57 Z1225 57),(R Z1849 u108 108),Z2829⟩,⟨⟨(R u70 Z664 70),Z4080,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1407,Z2049,Z3200⟩,⟨⟨(R Z866 u2 2),Z4166,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1523,(R Z2351 u48 48),Z3412⟩,⟨Z1048,Z1636,Z2681,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1100 70),(R u50 Z1707 50),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z519,Z4033,Z519,Z519⟩,(R (R Z1318 u89 89) u122 122),(R u6 Z1914 6),Z2856⟩,⟨⟨Z709,Z4103,Z709,Z709⟩,(R Z1450 u61 61),Z2161,(R (R Z3263 u123 123) u125 125)⟩,⟨Z928,Z1552,Z2419,Z3510⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3827,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1144 71),(R Z1769 u3 3),Z2781⟩,⟨⟨(R Z577 u108 108),Z4050,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1373 u123 123),(R u70 Z1950 70),Z2897⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z4126,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1483,(R u44 Z2232 44),Z3318⟩,⟨(R Z975 u52 52),Z1576,(R u57 Z2499 57),Z3570⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3864,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R Z1186 u8 8),(R u44 Z1804 44),Z2810⟩,⟨⟨(R Z628 u69 69),Z4067,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1389,(R u71 Z1999 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u65 Z821 65),Z4154,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1509,Z2311,Z3373⟩,⟨Z1002,Z1615,(R (R Z2618 u52 52) u59 59),Z3615⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4015,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1232 57),Z1860,Z2836⟩,⟨⟨(R u70 Z673 70),Z4086,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1411,(R u121 (R u105 Z2093 105) 121),(R (R Z3207 u122 122) u125 125)⟩,⟨Z882,Z1529,Z2372,Z3441⟩,⟨Z1057,(R u1 Z1644 1),Z2691,Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3784,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u7 Z1116 7),Z1721,Z2755⟩,⟨⟨(R Z526 u67 67),Z4037,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1322,(R u6 Z1921 6),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4109,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1454 u61 61),(R u44 Z2177 44),Z3295⟩,⟨Z935,Z1562,Z2424,Z3519⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3833,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1152 71),Z1775,Z2788⟩,⟨⟨Z590,Z4054,Z590,Z590⟩,Z1377,(R u7 Z1965 7),Z2906⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z4130,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,Z1488,(R u44 Z2239 44),Z3327⟩,⟨Z979,Z1582,(R u57 Z2506 57),Z3577⟩⟩,⟨⟨⟨Z433,Z3874,Z433,Z433⟩,Z1202,Z1828,Z2814⟩,⟨⟨(R u6 Z638 6),Z4072,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1393,(R u71 Z2004 71),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z845,Z4158,Z845,Z845⟩,Z1513,Z2329,Z3380⟩,⟨(R Z1025 u5 5),Z1623,(R (R Z2641 u113 113) u123 123),Z3620⟩⟩,⟨⟨⟨Z478,Z4019,Z478,Z478⟩,Z1271,(R Z1875 u5 5),Z2840⟩,⟨⟨(R u70 Z679 70),Z4090,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1415,(R u121 (R u105 Z2102 105) 121),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z898,Z1533,(R Z2378 u112 112),Z3465⟩,⟨(R u6 Z1071 6),(R Z1661 u41 41),(R Z2696 u114 114),Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3792,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1124 7),(R (R Z1744 u66 66) u114 114),(R u50 Z2760 50)⟩,⟨⟨Z554,Z4042,Z554,Z554⟩,(R Z1346 u59 59),(R u70 Z1935 70),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4113,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,(R u105 Z2209 105),Z3303⟩,⟨(R Z945 u67 67),Z1566,(R Z2430 u112 112),Z3546⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3841,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1158,Z1786,(R Z2801 u114 114)⟩,⟨⟨(R Z602 u5 5),Z4059,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1381,(R u7 Z1976 7),Z2910⟩,⟨⟨Z792,Z4139,Z792,Z792⟩,Z1493,Z2280,Z3335⟩,⟨Z987,Z1586,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3593⟩⟩,⟨⟨⟨Z450,Z3879,Z450,Z450⟩,(R Z1212 u72 72),Z1837,Z2820⟩,⟨⟨(R u6 Z650 6),Z4076,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1403,(R (R Z2033 u8 8) u48 48),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z856,Z4162,Z856,Z856⟩,Z1518,Z2337,Z3386⟩,⟨Z1039,Z1629,(R (R Z2646 u113 113) u123 123),Z3641⟩⟩,⟨⟨⟨(R Z496 u3 3),(R (R Z4024 u48 48) u112 112),(R Z496 u3 3),(R Z496 u3 3)⟩,(R Z1292 u58 58),Z1886,Z2845⟩,⟨⟨(R u7 Z694 7),(R (R Z4094 u48 48) u112 112),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1419,(R u121 (R u105 Z2109 105) 121),(R (R Z3237 u59 59) u61 61)⟩,⟨Z905,Z1539,Z2393,Z3489⟩,⟨Z1079,(R u65 Z1679 65),Z2713,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3757,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1095 70),(R u50 Z1699 50),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z507,Z4030,Z507,Z507⟩,Z1307,Z1905,Z2853⟩,⟨⟨(R u7 Z703 7),Z4100,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1428,(R u44 Z2132 44),(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z924 u3 3),Z1547,Z2399,Z3501⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3823,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1132,Z1760,Z2768⟩,⟨⟨Z565,Z4047,Z565,Z565⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1946 70),Z2890⟩,⟨⟨Z742,Z4121,Z742,Z742⟩,(R (R Z1480 u89 89) u125 125),(R u44 Z2226 44),(R Z3315 u112 112)⟩,⟨Z951,Z1572,(R u57 (R u50 Z2493 50) 57),Z3566⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3861,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1178,Z1799,Z2807⟩,⟨⟨Z622,Z4064,Z622,Z622⟩,Z1386,(R u71 Z1993 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z808 1),(R (R Z4145 u48 48) u112 112),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1500,Z2306,Z3353⟩,⟨Z999,(R Z1611 u64 64),Z2613,Z3610⟩⟩,⟨⟨⟨Z463,Z3884,Z463,Z463⟩,(R u57 Z1226 57),(R Z1850 u108 108),Z2833⟩,⟨⟨(R u70 Z667 70),(R (R Z4082 u48 48) u112 112),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1408,(R (R Z2059 u72 72) u112 112),Z3204⟩,⟨⟨Z872,Z4167,Z872,Z872⟩,Z1525,Z2361,Z3413⟩,⟨(R Z1051 u69 69),Z1637,Z2682,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3778,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1102 70),(R u50 Z1710 50),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z521 u67 67),Z4034,(R Z521 u67 67),(R Z521 u67 67)⟩,(R (R Z1319 u89 89) u122 122),(R u6 Z1915 6),Z2857⟩,⟨⟨(R u71 Z714 71),(R (R Z4105 u48 48) u112 112),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1451 u61 61),(R (R Z2169 u108 108) u122 122),Z3291⟩,⟨Z929,Z1553,Z2420,Z3512⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3828,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1146 71),(R Z1771 u3 3),Z2782⟩,⟨⟨(R Z578 u108 108),Z4051,(R Z578 u108 108),(R Z578 u108 108)⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1951 70),Z2899⟩,⟨⟨Z766,Z4127,Z766,Z766⟩,Z1485,(R u44 Z2233 44),Z3319⟩,⟨(R Z976 u52 52),Z1578,(R u57 Z2502 57),Z3572⟩⟩,⟨⟨⟨Z421,Z3866,Z421,Z421⟩,(R Z1187 u8 8),(R u44 Z1810 44),Z2811⟩,⟨⟨(R Z631 u69 69),Z4068,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1390,(R u71 Z2000 71),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u65 Z824 65),Z4155,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1510,(R u105 Z2315 105),Z3375⟩,⟨Z1003,Z1617,Z2626,Z3616⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4016,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u57 Z1235 57),Z1866,Z2837⟩,⟨⟨(R u70 Z674 70),Z4087,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1412,(R u121 (R u105 Z2096 105) 121),(R Z3208 u125 125)⟩,⟨(R (R Z894 u66 66) u114 114),Z1530,Z2374,Z3443⟩,⟨(R u6 Z1065 6),(R u1 Z1647 1),Z2692,Z3690⟩⟩⟩,⟨⟨⟨⟨Z187,Z3786,Z187,Z187⟩,(R u7 Z1118 7),Z1730,Z2757⟩,⟨⟨Z527,Z4038,Z527,Z527⟩,Z1336,(R u6 Z1923 6),(R Z2882 u52 52)⟩,⟨⟨(R u71 Z723 71),Z4110,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1456,(R u44 Z2179 44),Z3297⟩,⟨Z937,Z1563,Z2425,Z3524⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3835,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1153 71),Z1777,Z2793⟩,⟨⟨Z593,(R (R Z4055 u48 48) u112 112),Z593,Z593⟩,Z1378,(R u7 Z1967 7),Z2907⟩,⟨⟨(R (R Z789 u72 72) u112 112),Z4131,(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,Z1490,(R u44 Z2243 44),Z3328⟩,⟨Z982,Z1583,(R u50 Z2548 50),Z3579⟩⟩,⟨⟨⟨Z437,Z3875,Z437,Z437⟩,Z1204,Z1829,Z2815⟩,⟨⟨(R u6 Z642 6),Z4073,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1394,Z2005,Z3158⟩,⟨⟨Z847,Z4159,Z847,Z847⟩,Z1514,Z2334,Z3382⟩,⟨(R Z1027 u5 5),Z1625,(R (R Z2642 u113 113) u123 123),Z3629⟩⟩,⟨⟨⟨Z480,Z4020,Z480,Z480⟩,Z1274,Z1880,Z2841⟩,⟨⟨Z682,Z4091,Z682,Z682⟩,Z1416,(R u121 (R u105 Z2104 105) 121),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z900,Z1534,(R Z2379 u112 112),Z3469⟩,⟨(R u6 Z1073 6),(R u65 Z1670 65),(R Z2697 u114 114),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3801,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1126 7),(R (R Z1745 u66 66) u114 114),(R u50 Z2764 50)⟩,⟨⟨Z555,Z4043,Z555,Z555⟩,(R Z1347 u59 59),(R u70 Z1938 70),Z2886⟩,⟨⟨(R u71 Z730 71),(R (R Z4115 u48 48) u112 112),(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1476 u89 89) u125 125),(R u105 Z2211 105),Z3305⟩,⟨(R Z947 u67 67),Z1567,(R Z2431 u112 112),Z3548⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3854,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1163,Z1789,(R Z2802 u114 114)⟩,⟨⟨Z609,Z4060,Z609,Z609⟩,Z1382,(R u7 Z1977 7),Z2911⟩,⟨⟨(R u1 Z795 1),(R (R Z4141 u48 48) u112 112),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1494,(R (R Z2297 u41 41) u61 61),Z3339⟩,⟨Z990,Z1587,(R (R u50 Z2566 50) u58 58),Z3596⟩⟩,⟨⟨⟨Z451,Z3880,Z451,Z451⟩,(R Z1213 u72 72),Z1841,Z2821⟩,⟨⟨(R u6 Z651 6),Z4077,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1404,Z2038,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u50 Z858 50),Z4163,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1519,Z2339,Z3388⟩,⟨Z1041,Z1633,Z2678,Z3644⟩⟩,⟨⟨⟨Z501,Z4026,Z501,Z501⟩,(R Z1293 u58 58),Z1892,Z2846⟩,⟨⟨(R u7 Z695 7),Z4096,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1420,(R u105 Z2112 105),Z3245⟩,⟨Z907,Z1540,Z2394,Z3491⟩,⟨(R u70 Z1086 70),(R u105 (R u65 Z1681 65) 105),(R Z2721 u61 61),Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1097 70),(R u50 Z1701 50),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z510,Z4031,Z510,Z510⟩,Z1312,(R u6 Z1909 6),Z2854⟩,⟨⟨(R u7 Z704 7),Z4101,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1430,(R (R Z2142 u41 41) u58 58),(R (R Z3260 u123 123) u125 125)⟩,⟨Z925,Z1549,Z2401,Z3508⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3824,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1139 71),Z1763,(R u50 Z2770 50)⟩,⟨⟨Z567,Z4048,Z567,Z567⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1947 70),Z2894⟩,⟨⟨Z745,Z4122,Z745,Z745⟩,Z1481,(R u44 Z2227 44),(R Z3316 u112 112)⟩,⟨Z952,Z1573,(R u57 (R u50 Z2496 50) 57),Z3568⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3862,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1181,Z1800,Z2808⟩,⟨⟨Z625,Z4065,Z625,Z625⟩,Z1387,(R u71 Z1994 71),Z3096⟩,⟨⟨(R u1 Z809 1),(R (R Z4146 u48 48) u112 112),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1505,(R u105 Z2307 105),Z3355⟩,⟨Z1000,(R Z1612 u64 64),(R (R Z2615 u52 52) u59 59),Z3613⟩⟩,⟨⟨⟨Z466,Z3885,Z466,Z466⟩,(R u57 Z1229 57),(R Z1851 u108 108),Z2834⟩,⟨⟨(R u70 Z668 70),Z4084,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1409,(R (R Z2061 u72 72) u112 112),(R (R Z3205 u122 122) u125 125)⟩,⟨Z873,Z1526,Z2363,Z3417⟩,⟨(R Z1053 u69 69),Z1639,Z2683,Z3665⟩⟩⟩,⟨⟨⟨⟨Z141,Z3780,Z141,Z141⟩,(R u70 Z1103 70),(R Z1715 u2 2),Z2753⟩,⟨⟨(R Z522 u67 67),Z4035,(R Z522 u67 67),(R Z522 u67 67)⟩,(R (R Z1320 u89 89) u122 122),(R u6 Z1918 6),Z2859⟩,⟨⟨(R u71 Z717 71),Z4107,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1452 u61 61),Z2170,Z3292⟩,⟨Z931,Z1558,Z2421,Z3515⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3829,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1148 71),Z1773,Z2783⟩,⟨⟨(R Z579 u108 108),Z4052,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1375,Z1952,Z2900⟩,⟨⟨Z771,Z4128,Z771,Z771⟩,Z1486,(R u44 Z2237 44),Z3320⟩,⟨(R Z977 u52 52),Z1579,(R u57 Z2503 57),Z3574⟩⟩,⟨⟨⟨Z424,Z3868,Z424,Z424⟩,Z1194,Z1812,Z2812⟩,⟨⟨Z633,(R (R Z4069 u48 48) u112 112),Z633,Z633⟩,Z1391,(R u71 Z2002 71),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u65 Z830 65),Z4156,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1511,(R u105 Z2320 105),Z3376⟩,⟨Z1004,Z1618,Z2627,Z3617⟩⟩,⟨⟨⟨Z474,Z4017,Z474,Z474⟩,Z1269,Z1869,Z2838⟩,⟨⟨(R u70 Z676 70),Z4088,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1413,(R u121 (R u105 Z2098 105) 121),(R (R Z3209 u122 122) u125 125)⟩,⟨(R (R Z896 u66 66) u114 114),Z1531,(R Z2376 u112 112),Z3445⟩,⟨(R u6 Z1067 6),(R u1 Z1650 1),Z2693,Z3691⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3787,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1120 7),(R (R Z1742 u66 66) u114 114),(R u50 Z2758 50)⟩,⟨⟨Z529,Z4039,Z529,Z529⟩,(R Z1344 u59 59),(R u6 Z1924 6),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z726 71),Z4111,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1457,(R (R Z2196 u41 41) u59 59),Z3299⟩,⟨Z939,Z1564,Z2427,Z3531⟩⟩,⟨⟨⟨Z368,Z3837,Z368,Z368⟩,(R u71 Z1155 71),Z1778,Z2794⟩,⟨⟨Z599,Z4057,Z599,Z599⟩,Z1379,(R u7 Z1968 7),Z2908⟩,⟨⟨(R (R Z790 u72 72) u112 112),(R (R Z4132 u48 48) u112 112),(R (R Z790 u72 72) u112 112),(R (R Z790 u72 72) u112 112)⟩,Z1491,Z2276,Z3331⟩,⟨Z984,Z1584,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3589⟩⟩,⟨⟨⟨Z440,Z3876,Z440,Z440⟩,Z1207,Z1832,Z2817⟩,⟨⟨(R u6 Z647 6),Z4074,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1395,Z2011,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u50 Z849 50),Z4160,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1516,Z2335,Z3384⟩,⟨Z1035,Z1626,(R (R Z2644 u113 113) u123 123),Z3632⟩⟩,⟨⟨⟨Z484,Z4021,Z484,Z484⟩,Z1277,Z1881,Z2843⟩,⟨⟨Z686,Z4092,Z686,Z686⟩,Z1417,(R u121 (R u105 Z2106 105) 121),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z902,Z1535,(R Z2381 u112 112),Z3472⟩,⟨(R u6 Z1074 6),(R u65 Z1673 65),Z2700,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3803,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1127 7),Z1746,(R u50 Z2765 50)⟩,⟨⟨Z556,Z4044,Z556,Z556⟩,Z1353,(R u70 Z1940 70),Z2887⟩,⟨⟨(R u71 Z732 71),Z4117,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1477 u89 89) u125 125),Z2214,Z3308⟩,⟨(R Z948 u67 67),Z1569,(R Z2432 u112 112),Z3550⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3858,(R Z391 u41 41),(R Z391 u41 41)⟩,Z1168,(R Z1794 u67 67),(R Z2804 u114 114)⟩,⟨⟨Z612,Z4061,Z612,Z612⟩,Z1383,(R u7 Z1978 7),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z798 1),(R (R Z4142 u48 48) u112 112),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1496,(R (R Z2299 u41 41) u61 61),Z3341⟩,⟨Z991,Z1589,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3598⟩⟩,⟨⟨⟨Z457,Z3881,Z457,Z457⟩,(R u57 Z1220 57),(R Z1846 u108 108),Z2823⟩,⟨⟨(R u6 Z653 6),Z4078,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1405,Z2040,Z3198⟩,⟨⟨(R u50 Z860 50),Z4164,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1520,Z2346,Z3390⟩,⟨Z1043,Z1634,Z2679,Z3645⟩⟩,⟨⟨⟨Z503,Z4027,Z503,Z503⟩,(R Z1294 u58 58),Z1895,Z2847⟩,⟨⟨(R u7 Z697 7),Z4097,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1421,Z2117,Z3246⟩,⟨Z913,Z1541,Z2395,Z3495⟩,⟨(R u70 Z1089 70),(R u105 (R u65 Z1684 65) 105),(R Z2722 u61 61),Z3739⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
