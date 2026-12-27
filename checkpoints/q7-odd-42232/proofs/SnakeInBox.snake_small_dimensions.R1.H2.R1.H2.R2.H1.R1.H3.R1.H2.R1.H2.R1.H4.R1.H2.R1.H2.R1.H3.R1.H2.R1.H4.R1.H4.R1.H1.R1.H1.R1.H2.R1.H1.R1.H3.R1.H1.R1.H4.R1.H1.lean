import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2345425 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3211535) (lf 286725) (lf 286725)) (node (lf 1384489) (lf 12080300084) (lf 1384489) (lf 1384489)) (lf 69823216705567) (lf 139103053766813)) (node (node (lf 270353) (lf 3547567) (lf 270353) (lf 270353)) (node (lf 15906250925) (lf 126458467762266) (lf 15906250925) (lf 15906250925)) (lf 1613893) (lf 136905372803241)) (node (node (lf 32437673631771) (lf 3375481) (lf 32437673631771) (lf 32437673631771)) (lf 31339638579237) (lf 5436448843) (lf 69826438291503)) (node (node (lf 4362346527) (lf 704519) (lf 4362346527) (lf 4362346527)) (lf 9150449853405433594024) (lf 51132995624981) (lf 141303956185273))) (node (node (node (lf 1597603) (lf 3490077) (lf 1597603) (lf 1597603)) (node (lf 128104984289445) (lf 131953610063926) (lf 128104984289445) (lf 128104984289445)) (lf 105015911309471) (lf 140202699612319)) (node (node (lf 10403094675) (lf 3342673) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 138554572243056) (lf 11879702699) (lf 11879702699)) (lf 1630279) (lf 131407546245323)) (node (node (lf 120409073901723) (lf 3359103) (lf 120409073901723) (lf 120409073901723)) (lf 11437233557518980268054) (lf 15906480325) (lf 140203773452495)) (node (node (lf 6644129827) (lf 12080783412) (lf 6644129827) (lf 6644129827)) (lf 104466222637210) (lf 5839167561) (lf 210015244501054))) (node (node (node (lf 1237127) (lf 3260715) (lf 1237127) (lf 1237127)) (node (lf 10994736881380318609451) (lf 12885606464) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 11806208975238511067168) (lf 6913024035)) (node (node (lf 117108525703317) (lf 3514795) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446957) (lf 110514274869385) (lf 8389533805)) (node (node (lf 10537361557) (lf 13422362629) (lf 10537361557) (lf 10537361557)) (lf 31339772715033) (lf 14966989007) (lf 141303419363561)) (node (node (lf 95119098552483) (lf 98966247473176) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311901) (lf 51133398278171) (lf 141304358904001))) (node (node (node (lf 1679517) (lf 3473719) (lf 1679517) (lf 1679517)) (node (lf 3288703019) (lf 139651399532616) (lf 3288703019) (lf 3288703019)) (lf 9445602264933595480224) (lf 131407277777095)) (node (node (lf 819742003801809030) (lf 3195245) (lf 819742003801809030) (lf 819742003801809030)) (lf 7084346957107568115856) (lf 58829979639883) (lf 1135039063399170220)) (node (node (lf 4228112411) (lf 17046683653) (lf 4228112411) (lf 4228112411)) (lf 136901614297269) (lf 132505178579145) (lf 811091)) (node (node (lf 88859811120685952352403462) (lf 105564391079976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9298023808194401697964) (lf 120960977551514) (lf 3326211)))) (node (node (node (node (lf 286739) (lf 3326223) (lf 286739) (lf 286739)) (node (lf 10920724719606218145828) (lf 131953475846196) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 96114251527134608856825886) (lf 6376087639)) (node (node (lf 1319057) (lf 3293509) (lf 1319057) (lf 1319057)) (node (lf 8707709976289488486564) (lf 138553095848026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5167980613) (lf 1117024664621465768)) (node (node (lf 50031738740763) (lf 3473785) (lf 50031738740763) (lf 50031738740763)) (lf 11363464596172608782372) (lf 6241787981) (lf 132507192090831)) (node (node (lf 88521357631641) (lf 15704342535) (lf 88521357631641) (lf 88521357631641)) (lf 1531963) (lf 51132995510293) (lf 208915598770268))) (node (node (node (lf 303109) (lf 3309861) (lf 303109) (lf 303109)) (node (lf 6789194545579406164104) (lf 105565599039546) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551833775) (lf 6376104017)) (node (node (lf 29138736029715) (lf 3408215) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745452199) (lf 139654889193596) (lf 11745452199) (lf 11745452199)) (lf 98530627489893313900199942) (lf 130857723322538)) (node (node (lf 1286173) (lf 3473791) (lf 1286173) (lf 1286173)) (lf 104465954168982) (lf 5436465227) (lf 8855513644349823500462)) (node (node (lf 11476983971) (lf 12885426193) (lf 11476983971) (lf 11476983971)) (lf 1548349) (lf 991319) (lf 141304358756543))) (node (node (node (lf 110512261243017) (lf 3211569) (lf 110512261243017) (lf 110512261243017)) (node (lf 102815948431523) (lf 131954281152576) (lf 102815948431523) (lf 102815948431523)) (lf 106115691389105) (lf 7315431461)) (node (node (lf 1237015) (lf 3457381) (lf 1237015) (lf 1237015)) (lf 91882494649641645491191824) (lf 128107132035269) (lf 68727060930605)) (node (node (lf 12684894365) (lf 704517) (lf 12684894365) (lf 12684894365)) (lf 35737953542169) (lf 16040714443) (lf 132507057856689)) (node (node (lf 774711505958748292) (lf 109961363914776) (lf 774711505958748292) (lf 774711505958748292)) (lf 95509714830349899919622172) (lf 12765570287955625001034) (lf 141303956250817))) (node (node (node (lf 253959) (lf 3440955) (lf 253959) (lf 253959)) (node (lf 3288703013) (lf 128657088397396) (lf 3288703013) (lf 3288703013)) (lf 4765294659) (lf 130857454854342)) (node (node (lf 3825410069) (lf 3309935) (lf 3825410069) (lf 3825410069)) (lf 3691421747) (lf 120410416455883) (lf 62129856929839)) (node (node (lf 6375858207) (lf 11275395112) (lf 6375858207) (lf 6375858207)) (lf 101717107875993) (lf 6107603027) (lf 2072825)) (node (node (lf 100617059377319) (lf 119858042454056) (lf 100617059377319) (lf 100617059377319)) (lf 1564735) (lf 8389369947) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 1204357) (lf 1204357)) (node (lf 101716168335525) (lf 102266795671606) (lf 101716168335525) (lf 101716168335525)) (lf 106115691405471) (lf 8523604055)) (node (node (lf 1543675923) (lf 3342663) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 136354877866086) (lf 4228259887) (lf 4228259887)) (lf 112713432342723) (lf 1925227)) (node (node (lf 87421711769747) (lf 3219847) (lf 87421711769747) (lf 87421711769747)) (lf 11363464596172608667668) (lf 14027432139) (lf 132507192058031)) (node (node (lf 864779649745649808) (lf 16643981319) (lf 864779649745649808) (lf 864779649745649808)) (lf 11584834534455804051498) (lf 14832803989) (lf 1711436585126035516))) (node (node (node (lf 1351813) (lf 3227943) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123400) (lf 126456320278586) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9371810785588483047582) (lf 663585)) (node (node (lf 46732801155093) (lf 3391835) (lf 46732801155093) (lf 46732801155093)) (lf 16040452263) (lf 127007486189767) (lf 1941613)) (node (node (lf 6241361947) (lf 11274616837) (lf 6241361947) (lf 6241361947)) (lf 1515577) (lf 5302214727) (lf 1974385)) (node (node (lf 2751766563) (lf 1187926) (lf 2751766563) (lf 2751766563)) (lf 33539064504349) (lf 696345) (lf 140754602934462))) (node (node (node (lf 368669) (lf 3375413) (lf 368669) (lf 368669)) (node (lf 129204361715875) (lf 116561655005256) (lf 129204361715875) (lf 129204361715875)) (lf 141300197728441) (lf 1603340847549022244)) (node (node (lf 84022336846697872777953286) (lf 3424615) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132503030849709) (lf 936859236700815496) (lf 139104396091627)) (node (node (lf 14832607389) (lf 15704342533) (lf 14832607389) (lf 14832607389)) (lf 66524279119897) (lf 8781650092566125297862) (lf 141303419314353)) (node (node (lf 1368103) (lf 128653061865496) (lf 1368103) (lf 1368103)) (lf 139101174472891) (lf 12765570287405265141786) (lf 1157564758855909568))) (node (node (node (lf 1302663) (lf 3309885) (lf 1302663) (lf 1302663)) (node (lf 7315234853) (lf 139652204838996) (lf 7315234853) (lf 7315234853)) (lf 5033746499) (lf 130857387475110)) (node (node (lf 101715631349911) (lf 3457393) (lf 101715631349911) (lf 101715631349911)) (lf 3959873587) (lf 129207314784459) (lf 69826572574799)) (node (node (lf 14966595743) (lf 12214919222) (lf 14966595743) (lf 14966595743)) (lf 136902151184565) (lf 5839151171) (lf 2072757)) (node (node (lf 127005338427555) (lf 136350717116456) (lf 127005338427555) (lf 127005338427555)) (lf 35738356211743) (lf 8389369941) (lf 3227913)))) (node (node (node (node (lf 1335431) (lf 3162395) (lf 1335431) (lf 1335431)) (node (lf 128104984289447) (lf 12214517814) (lf 128104984289447) (lf 128104984289447)) (lf 140200686117047) (lf 69825364451359)) (node (node (lf 1812127763) (lf 3293515) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 136355146301546) (lf 7449468971) (lf 7449468971)) (lf 918844288368394372) (lf 13355938164705535475786)) (node (node (lf 120407060603027) (lf 3441021) (lf 120407060603027) (lf 120407060603027)) (lf 34638441930791) (lf 14027432133) (lf 131407411994831)) (node (node (lf 2885984291) (lf 17046683655) (lf 2885984291) (lf 2885984291)) (lf 105016045559963) (lf 52232641470535) (lf 2089087))) (node (node (node (lf 188423) (lf 3522857) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 138550948364346) (lf 58827831894059) (lf 58827831894059)) (lf 35738356228145) (lf 811075)) (node (node (lf 117108257235091) (lf 3375457) (lf 117108257235091) (lf 117108257235091)) (lf 62125695688745) (lf 1646665) (lf 7315742797)) (node (node (lf 6241361941) (lf 12214255621) (lf 6241361941) (lf 6241361941)) (lf 66524279136309) (lf 7449731143) (lf 1657386792662171696)) (node (node (lf 3020234789) (lf 16644186232) (lf 3020234789) (lf 3020234789)) (lf 35738221977645) (lf 991257) (lf 141304359002353))) (node (node (node (lf 1286289) (lf 3522869) (lf 1286289) (lf 1286289)) (node (lf 1053937981860438178) (lf 128656283091016) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197630113) (lf 1612349146651181126)) (node (node (lf 100615985504407) (lf 3441003) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766697) (lf 1044949476249731208) (lf 139104127639725)) (node (node (lf 2214846487) (lf 16643981317) (lf 2214846487) (lf 2214846487)) (lf 94300641436780481776779288) (lf 7583965257) (lf 8892402629997261095088)) (node (node (lf 56628540137507) (lf 139648178307096) (lf 56628540137507) (lf 56628540137507)) (lf 139100906021021) (lf 122610245001371) (lf 3195139))) (node (node (node (lf 1695903) (lf 3375425) (lf 1695903) (lf 1695903)) (node (lf 12684992683) (lf 16107044950) (lf 12684992683) (lf 12684992683)) (lf 13356277955) (lf 136904835915977)) (node (node (lf 828746454143238280) (lf 3424627) (lf 828746454143238280) (lf 828746454143238280)) (lf 3959840787) (lf 129207314768067) (lf 61030076833839)) (node (node (lf 12819095703) (lf 13422362631) (lf 12819095703) (lf 12819095703)) (lf 106115288604825) (lf 102157552558725185994768402) (lf 25233924152)) (node (node (lf 8486285992611741450374) (lf 102266661453876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 34638576148527) (lf 121510733455565) (lf 3260685))))) (node (node (node (node (node (lf 155655) (lf 3244303) (lf 155655) (lf 155655)) (node (lf 26940786663461) (lf 119858847760436) (lf 26940786663461) (lf 26940786663461)) (lf 69823216672815) (lf 1135028616763637916)) (node (node (lf 401425) (lf 3178821) (lf 401425) (lf 401425)) (node (lf 12684992677) (lf 128657491050586) (lf 12684992677) (lf 12684992677)) (lf 4899512387) (lf 132506789159081)) (node (node (lf 50029859676187) (lf 3408249) (lf 50029859676187) (lf 50029859676187)) (lf 33538661834789) (lf 5167996997) (lf 110620845065368920025317422)) (node (node (lf 4362346525) (lf 1106006) (lf 4362346525) (lf 4362346525)) (lf 9150449853405433594008) (lf 46734814781461) (lf 140754200363192))) (node (node (node (lf 873787397950718084) (lf 3211553) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716168319113) (lf 136351656640566) (lf 101716168319113) (lf 101716168319113)) (lf 140200551866551) (lf 122610177917086)) (node (node (lf 10403111059) (lf 3227987) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 139654083887216) (lf 11879702695) (lf 11879702695)) (lf 56630687899719) (lf 130307900137643)) (node (node (lf 120409073868947) (lf 3383707) (lf 120409073868947) (lf 120409073868947)) (lf 105015777091735) (lf 15906611405) (lf 140203773452463)) (node (node (lf 87650737709102135901454371) (lf 12214255633) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 855787295844155546) (lf 8120885333) (lf 1720444884026638398))) (node (node (node (lf 1368199) (lf 3309867) (lf 1368199) (lf 1368199)) (node (lf 96218878664867) (lf 119859653066816) (lf 96218878664867) (lf 96218878664867)) (lf 11806208974138999439392) (lf 7181459523)) (node (node (lf 117110136316053) (lf 3375461) (lf 117110136316053) (lf 117110136316053)) (lf 62126769446953) (lf 128107132035271) (lf 7584194637)) (node (node (lf 12684861595) (lf 13422862408) (lf 12684861595) (lf 12684861595)) (lf 66524279136297) (lf 16040730831) (lf 132507192074417)) (node (node (lf 99517145063587) (lf 100065759117336) (lf 99517145063587) (lf 99517145063587)) (lf 68723570810925) (lf 52232909905995) (lf 141304224751857))) (node (node (node (lf 1679533) (lf 3178809) (lf 1679533) (lf 1679533)) (node (lf 3020251173) (lf 14227783764) (lf 3020251173) (lf 3020251173)) (lf 9445602264933327044768) (lf 131407277777063)) (node (node (lf 819742003734659206) (lf 3309933) (lf 819742003734659206) (lf 819742003734659206)) (lf 8855234388183685070992) (lf 58829979607107) (lf 1957999)) (node (node (lf 6375596059) (lf 17046741118) (lf 6375596059) (lf 6375596059)) (lf 106115288719529) (lf 941365585509941392) (lf 811059)) (node (node (lf 96218610196643) (lf 109962437656616) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808194401697948) (lf 122060489179290) (lf 3350935)))) (node (node (node (node (lf 548883) (lf 3178773) (lf 548883) (lf 548883)) (node (lf 10920688686960707141640) (lf 136351522422836) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 96114251522628260181950494) (lf 6376087631)) (node (node (lf 1450129) (lf 3342661) (lf 1450129) (lf 1450129)) (node (lf 1433647) (lf 139652607492186) (lf 1433647) (lf 1433647)) (lf 5704851525) (lf 1080992019110232232)) (node (node (lf 50031738707987) (lf 3506553) (lf 50031738707987) (lf 50031738707987)) (lf 11363464596172608782356) (lf 6241755205) (lf 132507192090799)) (node (node (lf 106113677910169) (lf 15704580202) (lf 106113677910169) (lf 106113677910169)) (lf 34638710399027) (lf 12544200348022960848916) (lf 208915598770236))) (node (node (node (lf 565253) (lf 3326245) (lf 565253) (lf 565253)) (node (lf 8560118009301034123428) (lf 109963645616186) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551833759) (lf 778321)) (node (node (lf 46731190509587) (lf 3424599) (lf 46731190509587) (lf 46731190509587)) (lf 12819226795) (lf 98531217785703672605851654) (lf 1071986469458493610)) (node (node (lf 2214830107) (lf 3539327) (lf 2214830107) (lf 2214830107)) (lf 101167352037526) (lf 5436465223) (lf 9372026984762365821102)) (node (node (lf 93469629776035) (lf 14227767313) (lf 93469629776035) (lf 93469629776035)) (lf 35738222026805) (lf 712729) (lf 140203773386943))) (node (node (node (lf 6198790635083801870468) (lf 3244337) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129204227498147) (lf 136352327729216) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744825) (lf 195720318304324)) (node (node (lf 47832447000599) (lf 3539301) (lf 47832447000599) (lf 47832447000599)) (lf 91882494649641645356941328) (lf 114912455598217) (lf 8389501005)) (node (node (lf 14832378013) (lf 1089622) (lf 14832378013) (lf 14832378013)) (lf 66524816023605) (lf 14966972615) (lf 141303419347153)) (node (node (lf 810740302977712260) (lf 116558433779736) (lf 810740302977712260) (lf 810740302977712260)) (lf 106115557187765) (lf 12765570287955625000986) (lf 1157564759124410608))) (node (node (node (lf 647175) (lf 3522875) (lf 647175) (lf 647175)) (node (lf 4094042157) (lf 131955623329876) (lf 4094042157) (lf 4094042157)) (lf 5033730115) (lf 130857454854310)) (node (node (lf 88520954929301) (lf 3375473) (lf 88520954929301) (lf 88520954929301)) (lf 3959857203) (lf 129206509478091) (lf 69826572574823)) (node (node (lf 10805829787) (lf 12080021511) (lf 10805829787) (lf 10805829787)) (lf 136901614297257) (lf 5704933443) (lf 2040021)) (node (node (lf 127005338443943) (lf 126455112319016) (lf 127005338443943) (lf 127005338443943)) (lf 35738356244535) (lf 6241869853) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3211543) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 105565330604086) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117051) (lf 8523604047)) (node (node (lf 1812111379) (lf 3162443) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 138553901154406) (lf 7449485359) (lf 7449485359)) (lf 117111478853827) (lf 59930565173291)) (node (node (lf 102815008792731) (lf 3375485) (lf 102815008792731) (lf 102815008792731)) (lf 12685090997) (lf 13758980293) (lf 140203907735759)) (node (node (lf 864779649745617040) (lf 16644104312) (lf 864779649745617040) (lf 864779649745617040)) (lf 11584834534455804051482) (lf 14295802005) (lf 1711436585126035516))) (node (node (node (lf 1613957) (lf 3408169) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034107016) (lf 128655343566906) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371806279240076607646) (lf 1585318752055590944)) (node (node (lf 46732801187861) (lf 3440987) (lf 46732801187861) (lf 46732801187861)) (lf 16040583343) (lf 127007486173379) (lf 7584194667)) (node (node (lf 2214830101) (lf 11275378728) (lf 2214830101) (lf 2214830101)) (lf 35737953558581) (lf 6375989323) (lf 62129856946257)) (node (node (lf 29140078338083) (lf 15435874321) (lf 29140078338083) (lf 29140078338083)) (lf 68723570860085) (lf 5704851481) (lf 1153061708313116862))) (node (node (node (lf 630813) (lf 3391797) (lf 630813) (lf 630813)) (node (lf 129205167055019) (lf 13422477384) (lf 129205167055019) (lf 129205167055019)) (lf 141300197728433) (lf 195720318058532)) (node (node (lf 84023517438318590189256710) (lf 3457383) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751783081) (lf 8560226109437932765320) (lf 132507057873101)) (node (node (lf 8117414157133615939732) (lf 15704563818) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953443865) (lf 1712209) (lf 141303419117745)) (node (node (lf 56627600613411) (lf 131951596797976) (lf 56627600613411) (lf 56627600613411)) (lf 103916399665325) (lf 122610379350219) (lf 1157563659344281792))) (node (node (node (lf 1433735) (lf 3277119) (lf 1433735) (lf 1433735)) (node (lf 7315365933) (lf 14630469718) (lf 7315365933) (lf 7315365933)) (lf 5570617411) (lf 136905372803303)) (node (node (lf 6789122479188201341064) (lf 3482023) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691405347) (lf 120410416439491) (lf 69826572574767)) (node (node (lf 10671579287) (lf 12482723847) (lf 10671579287) (lf 10671579287)) (lf 101716973658265) (lf 5839151123) (lf 1745077)) (node (node (lf 127005875298467) (lf 138549740404776) (lf 127005875298467) (lf 127005875298467)) (lf 69823350956087) (lf 8389369933) (lf 3178765)))) (node (node (node (node (lf 1597575) (lf 3195163) (lf 1597575) (lf 1597575)) (node (lf 101716168335497) (lf 119858981978166) (lf 101716168335497) (lf 101716168335497)) (lf 140200686117039) (lf 69825364418639)) (node (node (lf 3422773267) (lf 3342667) (lf 3422773267) (lf 3422773267)) (node (lf 4228243495) (lf 138554169589866) (lf 4228243495) (lf 4228243495)) (lf 954873085387358340) (lf 13355938164705535475754)) (node (node (lf 120409073885339) (lf 3473789) (lf 120409073885339) (lf 120409073885339)) (lf 34638441930775) (lf 14832771277) (lf 131407411994799)) (node (node (lf 6644080675) (lf 17046757502) (lf 6644080675) (lf 6644080675)) (lf 103916399583387) (lf 47834326425623) (lf 69826438225983))) (node (node (node (lf 319495) (lf 3162411) (lf 319495) (lf 319495)) (node (lf 58827831861283) (lf 139650460008506) (lf 58827831861283) (lf 58827831861283)) (lf 35738356228129) (lf 811043)) (node (node (lf 117108525670547) (lf 3408225) (lf 117108525670547) (lf 117108525670547)) (lf 62126769446959) (lf 44535120453701) (lf 7315742765)) (node (node (lf 6241624093) (lf 12214902838) (lf 6241624093) (lf 6241624093)) (lf 35737953558569) (lf 7449862223) (lf 13577312605488510795824)) (node (node (lf 3557105701) (lf 16912449553) (lf 3557105701) (lf 3557105701)) (lf 35738221977629) (lf 12691900401952093700120) (lf 141304359002305))) (node (node (node (lf 1417361) (lf 3359031) (lf 1417361) (lf 1417361)) (node (lf 1053944579064430763) (lf 131954818023496) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7121298999747529801888) (lf 1612349146651181094)) (node (node (lf 100615985488019) (lf 3457387) (lf 100615985488019) (lf 100615985488019)) (lf 132503030833321) (lf 1663051) (lf 1135039063399416012)) (node (node (lf 4228128799) (lf 16644087928) (lf 4228128799) (lf 4228128799)) (lf 106115288719541) (lf 101553901283135817486237712) (lf 9445818464107209818288)) (node (node (lf 56628540203047) (lf 98967321215016) (lf 56628540203047) (lf 56628540203047)) (lf 106115557138605) (lf 122060556427466) (lf 3219847))) (node (node (node (lf 1695919) (lf 3408193) (lf 1695919) (lf 1695919)) (node (lf 15906218155) (lf 16643981398) (lf 15906218155) (lf 15906218155)) (lf 13624713411) (lf 136904835915945)) (node (node (lf 828750302635278472) (lf 3473779) (lf 828750302635278472) (lf 828750302635278472)) (lf 92484965266054652776169490) (lf 981897982156300482) (lf 69826438324303)) (node (node (lf 14966579351) (lf 13422878792) (lf 14966579351) (lf 14966579351)) (lf 136902151184553) (lf 1744981) (lf 17249018089)) (node (node (lf 8486322021408760414342) (lf 105565196386356) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 34638576148511) (lf 139103053766869) (lf 3293453))))) (node (node (node (node (node (lf 286727) (lf 3260687) (lf 286727) (lf 286727)) (node (lf 31338833174565) (lf 126455917625396) (lf 31338833174565) (lf 31338833174565)) (lf 69823216672799) (lf 1135028616360984732)) (node (node (lf 663569) (lf 3195205) (lf 663569) (lf 663569)) (node (lf 15906218149) (lf 131956025983066) (lf 15906218149) (lf 15906218149)) (lf 5167947843) (lf 136904835670185)) (node (node (lf 50029725442067) (lf 3424633) (lf 50029725442067) (lf 50029725442067)) (lf 33538661834773) (lf 7315497035) (lf 132507192090855)) (node (node (lf 4362346521) (lf 15435874311) (lf 4362346521) (lf 4362346521)) (lf 9150449853405433495704) (lf 6241820741) (lf 2072701))) (node (node (node (lf 73733) (lf 3277089) (lf 73733) (lf 73733)) (node (lf 128105521160357) (lf 138550679928886) (lf 128105521160357) (lf 128105521160357)) (lf 140200551866543) (lf 139652943691934)) (node (node (lf 84672462880915) (lf 3277139) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819243183) (lf 138555109113976) (lf 12819243183) (lf 12819243183)) (lf 56630687883331) (lf 131407411765419)) (node (node (lf 837756402579759250) (lf 3408255) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642742935) (lf 8707854109071898132676) (lf 9372026984762366017742)) (node (node (lf 11208532131) (lf 12215001142) (lf 11208532131) (lf 11208532131)) (lf 103366643761306) (lf 5839167513) (lf 141304358887647))) (node (node (node (lf 1630343) (lf 3326251) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 126456722931776) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421873) (lf 7181459491)) (node (node (lf 6641530511650192507012) (lf 3391845) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 91880723694654925561987088) (lf 114912455614601) (lf 7584194605)) (node (node (lf 14832345243) (lf 14227767301) (lf 14832345243) (lf 14832345243)) (lf 66524279136281) (lf 13893198023) (lf 141303419363537)) (node (node (lf 99517413499043) (lf 102264782405656) (lf 99517413499043) (lf 99517413499043)) (lf 68723570810909) (lf 52232909905947) (lf 141304224751809))) (node (node (node (lf 918828892453732484) (lf 3359035) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094009387) (lf 119860995244116) (lf 4094009387) (lf 4094009387)) (lf 9445602263833815416992) (lf 128108608413863)) (node (node (lf 1253401) (lf 3342701) (lf 1253401) (lf 1253401)) (lf 8855301943827497320592) (lf 12175256455500821782594) (lf 62129856929895)) (node (node (lf 4228112407) (lf 1105937) (lf 4228112407) (lf 4228112407)) (lf 106115288719513) (lf 1080978823360118928) (lf 679987)) (node (node (lf 100616656707747) (lf 116559507521576) (lf 100616656707747) (lf 100616656707747)) (lf 9298010295745849426076) (lf 1810525) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 3195157) (lf 548899) (lf 548899)) (node (lf 10920724719606218129416) (lf 138550545711156) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115691405495) (lf 8523604059)) (node (node (lf 1712273) (lf 3211591) (lf 1712273) (lf 1712273)) (node (lf 3288719403) (lf 128658296356966) (lf 3288719403) (lf 3288719403)) (lf 5704884293) (lf 1117020816129196200)) (node (node (lf 10404224882845128286226) (lf 3539321) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363446580124630417428) (lf 7315497029) (lf 140203907735783)) (node (node (lf 106113677893785) (lf 16107044871) (lf 106113677893785) (lf 106113677893785)) (lf 34638576115755) (lf 14832804037) (lf 208915598639164))) (node (node (node (lf 1122437) (lf 3162407) (lf 1122437) (lf 1122437)) (node (lf 8560081976655523119240) (lf 116560715481146) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7084410014100092207262) (lf 6376005665)) (node (node (lf 46732801122323) (lf 3277145) (lf 46732801122323) (lf 46732801122323)) (lf 16040452267) (lf 113812943986883) (lf 129758144315562)) (node (node (lf 1946378261) (lf 1089543) (lf 1946378261) (lf 1946378261)) (lf 855785096552431766) (lf 6376005711) (lf 9372026984762097385646)) (node (node (lf 1351717) (lf 14228267092) (lf 1351717) (lf 1351717)) (lf 68723839311931) (lf 696393) (lf 140754603065566))) (node (node (node (lf 7379382255801213173892) (lf 3309873) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129205167038635) (lf 138551351017536) (lf 129205167038635) (lf 129205167038635)) (lf 106115691323553) (lf 195720318304292)) (node (node (lf 47832446984211) (lf 3359079) (lf 47832446984211) (lf 47832446984211)) (lf 97318524526761) (lf 128106595131529) (lf 8389500973)) (node (node (lf 12684861589) (lf 15435874309) (lf 12684861589) (lf 12684861589)) (lf 31339638497305) (lf 16040714439) (lf 141303419347121)) (node (node (lf 810742502000967812) (lf 10201251864) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115557187757) (lf 12765570287955624935450) (lf 1157564759124410560))) (node (node (node (lf 385055) (lf 3178813) (lf 385055) (lf 385055)) (node (lf 7315267629) (lf 136353669906516) (lf 7315267629) (lf 7315267629)) (lf 5570601027) (lf 127558852591782)) (node (node (lf 101715094462613) (lf 3408241) (lf 101715094462613) (lf 101715094462613)) (lf 3557187619) (lf 120410282221763) (lf 62129856897103)) (node (node (lf 10805829783) (lf 12080701492) (lf 10805829783) (lf 10805829783)) (lf 136901614297241) (lf 5704933395) (lf 2039989)) (node (node (lf 127005875314855) (lf 128654135607336) (lf 127005875314855) (lf 127005875314855)) (lf 35738356244511) (lf 68725718605909) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 3227927) (lf 1597573) (lf 1597573)) (node (lf 101716705222823) (lf 109963377180726) (lf 101716705222823) (lf 101716705222823)) (lf 106115691372719) (lf 8523603999)) (node (node (lf 3422724115) (lf 3195211) (lf 3422724115) (lf 3422724115)) (node (lf 3154468903) (lf 139653412798566) (lf 3154468903) (lf 3154468903)) (lf 117111747289283) (lf 61030076801099)) (node (node (lf 120407194837147) (lf 3391869) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163456660) (lf 14832738507) (lf 140203907735727)) (node (node (lf 1335331) (lf 16912449543) (lf 1335331) (lf 1335331)) (lf 11584834534455803985946) (lf 120960574849172) (lf 17249050845))) (node (node (node (lf 1105927) (lf 3424553) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 131953878499386) (lf 1400875) (lf 1400875)) (lf 1581121) (lf 843875)) (node (node (lf 83418980732527781374738436) (lf 3490139) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8781505959783715651750) (lf 927851487757353094) (lf 68727060930667)) (node (node (lf 6241394717) (lf 12080021509) (lf 6241394717) (lf 6241394717)) (lf 31339772813353) (lf 7449731147) (lf 62129856716849)) (node (node (lf 3557072931) (lf 15704342545) (lf 3557072931) (lf 3557072931)) (lf 68723570860077) (lf 991305) (lf 140203706269886))) (node (node (node (lf 630829) (lf 3424565) (lf 630829) (lf 630829)) (node (lf 129205167022243) (lf 119860189937736) (lf 129205167022243) (lf 129205167022243)) (lf 141300197728417) (lf 1892455)) (node (node (lf 87421443301523) (lf 3359083) (lf 87421443301523) (lf 87421443301523)) (lf 132503030849705) (lf 1044945627757707400) (lf 132507057873069)) (node (node (lf 1302559) (lf 16107044869) (lf 1302559) (lf 1302559)) (lf 66524816023593) (lf 7583965263) (lf 9445818464107210014928)) (node (node (lf 56628003282983) (lf 136349643374616) (lf 56628003282983) (lf 56628003282983)) (lf 103916399665309) (lf 122610379350171) (lf 3162371))) (node (node (node (lf 1695879) (lf 3309887) (lf 1695879) (lf 1695879)) (node (lf 11879686315) (lf 15435874390) (lf 11879686315) (lf 11879686315)) (lf 6644359235) (lf 132506789404873)) (node (node (lf 720660063086346376) (lf 3359091) (lf 720660063086346376) (lf 720660063086346376)) (lf 3691405331) (lf 129206509461699) (lf 69826438324327)) (node (node (lf 12819095707) (lf 12483354682) (lf 12819095707) (lf 12819095707)) (lf 136901614280873) (lf 6107586627) (lf 138555109834932)) (node (node (lf 127005875364007) (lf 139649252048936) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956079) (lf 8389369885) (lf 3195149)))) (node (node (node (node (lf 1335443) (lf 3244315) (lf 1335443) (lf 1335443)) (node (lf 128105521160359) (lf 126456051843126) (lf 128105521160359) (lf 128105521160359)) (lf 140200686117023) (lf 69825364418591)) (node (node (lf 5570256915) (lf 3178833) (lf 5570256915) (lf 5570256915)) (node (lf 7449468967) (lf 139653681234026) (lf 7449468967) (lf 7449468967)) (lf 954875284410613892) (lf 13355929156955920744490)) (node (node (lf 102815008776339) (lf 3506557) (lf 102815008776339) (lf 102815008776339)) (lf 11437260579666835947558) (lf 15906513101) (lf 140203773485263)) (node (node (lf 2886000675) (lf 11274616849) (lf 2886000675) (lf 2886000675)) (lf 105015911211163) (lf 12617996332616565440534) (lf 210015244632158))) (node (node (node (lf 581639) (lf 3195179) (lf 581639) (lf 581639)) (node (lf 10994520702001000833058) (lf 109964048269376) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11806208975238779568176) (lf 7181492323)) (node (node (lf 117110136283283) (lf 3440993) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605737) (lf 5436416071) (lf 68726792478797)) (node (node (lf 85837127663781805736280084) (lf 12483338298) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35737953558553) (lf 14027448523) (lf 1657386792661942320)) (node (node (lf 3557138469) (lf 17046683665) (lf 3557138469) (lf 3557138469)) (lf 68723839311925) (lf 1794139) (lf 141304358969585))) (node (node (node (lf 1679505) (lf 3408183) (lf 1679505) (lf 1679505)) (node (lf 1053944579064422562) (lf 136352864600136) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933595545776) (lf 1612345298024710182)) (node (node (lf 711652314142883974) (lf 3539307) (lf 711652314142883974) (lf 711652314142883974)) (lf 132504104607917) (lf 50032947060803) (lf 1135039063399415980)) (node (node (lf 6375612447) (lf 16912449541) (lf 6375612447) (lf 6375612447)) (lf 101717107974313) (lf 114912858317001) (lf 9445818464106941382832)) (node (node (lf 88858040197222780681601030) (lf 100066832859176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557138589) (lf 122060556427418) (lf 3227907))) (node (node (node (lf 927837191354318982) (lf 3440961) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686309) (lf 16912449622) (lf 11879686309) (lf 11879686309)) (lf 13624729795) (lf 128108608430249)) (node (node (lf 828750302635262088) (lf 3506547) (lf 828750302635262088) (lf 828750302635262088)) (lf 1482805) (lf 1053955576194228418) (lf 69826438324271)) (node (node (lf 14966841503) (lf 14227767303) (lf 14966841503) (lf 14966841503)) (lf 136902151184537) (lf 5704933445) (lf 17249018041)) (node (node (lf 8486322024707362447494) (lf 109963242962996) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216705591) (lf 121510733455517) (lf 3326221))))) (node (node (node (node (node (lf 548871) (lf 3293455) (lf 548871) (lf 548871)) (node (lf 31339370061861) (lf 128654940913716) (lf 31339370061861) (lf 31339370061861)) (lf 96111964126363120197550110) (lf 1826911)) (node (node (lf 1187977) (lf 3227973) (lf 1187977) (lf 1187977)) (node (lf 15906349229) (lf 136354072559706) (lf 15906349229) (lf 15906349229)) (lf 5704818755) (lf 1117024664621465800)) (node (node (lf 50031738724379) (lf 3449251) (lf 50031738724379) (lf 50031738724379)) (lf 33538930286629) (lf 5436448837) (lf 140203907735787)) (node (node (lf 87045020344130017658339344) (lf 15436144742) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9150449853405299277976) (lf 5704818709) (lf 68726792364093))) (node (node (node (lf 172037) (lf 3391779) (lf 172037) (lf 172037)) (node (lf 101716705222793) (lf 139650191573046) (lf 101716705222793) (lf 101716705222793)) (lf 140200551866527) (lf 778333)) (node (node (lf 1220629) (lf 3424597) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 139654620758136) (lf 16040468655) (lf 16040468655)) (lf 56630687948871) (lf 130857723322570)) (node (node (lf 981871590655615122) (lf 3441023) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465954168998) (lf 1695823) (lf 9372026984762366017710)) (node (node (lf 11476967587) (lf 12482723857) (lf 11476967587) (lf 11476967587)) (lf 104466155389082) (lf 712777) (lf 141304358887615))) (node (node (node (lf 79791760533807327459983364) (lf 3178801) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129204361732267) (lf 128655746220096) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744829) (lf 7315677221)) (node (node (lf 7822230220957683957892) (lf 3424613) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 91882494582086001678942224) (lf 128106595147913) (lf 68727060930637)) (node (node (lf 10805813397) (lf 14228168788) (lf 10805813397) (lf 10805813397)) (lf 35737953542185) (lf 14966972619) (lf 141303419347177)) (node (node (lf 99517413531813) (lf 105563317338136) (lf 99517413531813) (lf 99517413531813)) (lf 95507501207548606221221916) (lf 52232909840411) (lf 141304224686273))) (node (node (node (lf 647185) (lf 3391803) (lf 647185) (lf 647185)) (node (lf 7315234859) (lf 126458065109076) (lf 7315234859) (lf 7315234859)) (lf 1597507) (lf 131407143297191)) (node (node (lf 18143619768341) (lf 3285391) (lf 18143619768341) (lf 18143619768341)) (lf 8855301943827497287824) (lf 12175328513094859710530) (lf 69826572574827)) (node (node (lf 6375596055) (lf 11274616839) (lf 6375596055) (lf 6375596055)) (lf 136902151184567) (lf 5839167571) (lf 203416228479026)) (node (node (lf 127004935774371) (lf 11274993704) (lf 127004935774371) (lf 127004935774371)) (lf 9298023808193998979228) (lf 6241869909) (lf 3449251)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227925) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 97318121824421) (lf 139650057355316) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405487) (lf 6376087583)) (node (node (lf 1204243) (lf 3227975) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 131956831289446) (lf 3288719399) (lf 3288719399)) (lf 97926090784102505085681668) (lf 1117024664621220008)) (node (node (lf 10404368998033204142098) (lf 3187075) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464594523139899412) (lf 7315628109) (lf 132507192058063)) (node (node (lf 725166411895472272) (lf 16107233392) (lf 725166411895472272) (lf 725166411895472272)) (lf 34638576115739) (lf 121510330671253) (lf 1711436585126035516))) (node (node (node (lf 1220741) (lf 3211559) (lf 1220741) (lf 1220741)) (node (lf 8560118005452542083208) (lf 12482953274) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9371810785588751483038) (lf 761937)) (node (node (lf 29139004497941) (lf 3359067) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 127007083520195) (lf 130857655943338)) (node (node (lf 4093878299) (lf 1089553) (lf 4093878299) (lf 4093878299)) (lf 104465886920854) (lf 7449747535) (lf 9372022478413690945710)) (node (node (lf 29139809902627) (lf 704529) (lf 29139809902627) (lf 29139809902627)) (lf 33539064504365) (lf 991317) (lf 140754603065534))) (node (node (node (lf 7379454313395251101828) (lf 3195187) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082649251) (lf 139650862661696) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744801) (lf 195719646969892)) (node (node (lf 47832447049751) (lf 3408231) (lf 47832447049751) (lf 47832447049751)) (lf 106114751783085) (lf 1044949476249747652) (lf 110016824881924623630434348)) (node (node (lf 14832345237) (lf 15436128358) (lf 14832345237) (lf 14832345237)) (lf 66524279119913) (lf 16040845519) (lf 141303419314385)) (node (node (lf 810742502202318980) (lf 126454038577176) (lf 810742502202318980) (lf 810742502202318980)) (lf 106115557187741) (lf 12765561280206010400794) (lf 1157564759124345024))) (node (node (node (lf 9961593105864873607174) (lf 3277117) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009381) (lf 138552693194836) (lf 4094009381) (lf 4094009381)) (lf 6644342851) (lf 1071984270166769830)) (node (node (lf 88520954929289) (lf 3441009) (lf 88520954929289) (lf 88520954929289)) (lf 3557187603) (lf 129206375243971) (lf 62129856897071)) (node (node (lf 12819112095) (lf 12214255623) (lf 12819112095) (lf 12819112095)) (lf 106115288703145) (lf 6107619411) (lf 2072789)) (node (node (lf 100617059360931) (lf 131952670539816) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956091) (lf 68725718605853) (lf 3211529)))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 1204359) (lf 1204359)) (node (lf 97318121824393) (lf 116560447045686) (lf 97318121824393) (lf 97318121824393)) (lf 106115691372703) (lf 69825364451415)) (node (node (lf 5570207763) (lf 3244363) (lf 5570207763) (lf 5570207763)) (node (lf 4228243499) (lf 131957099724906) (lf 4228243499) (lf 4228243499)) (lf 117111747322053) (lf 61030076801067)) (node (node (lf 102814874558611) (lf 3416479) (lf 102814874558611) (lf 102814874558611)) (lf 1499191) (lf 15906480331) (lf 140203773485287)) (node (node (lf 2617548835) (lf 16912539772) (lf 2617548835) (lf 2617548835)) (lf 11584825526706189451290) (lf 6376054855) (lf 1153060608667254972))) (node (node (node (lf 73735) (lf 3457321) (lf 73735) (lf 73735)) (node (lf 32438613270563) (lf 136351925076026) (lf 32438613270563) (lf 32438613270563)) (lf 35738356260913) (lf 876643)) (node (node (lf 99516071190675) (lf 3318163) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 1035941177349128326) (lf 8389501035)) (node (node (lf 4093878293) (lf 12080685108) (lf 4093878293) (lf 4093878293)) (lf 31339772813337) (lf 6375989319) (lf 1657386792662171728)) (node (node (lf 29140078370853) (lf 16643981329) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860061) (lf 598041) (lf 141304359002361))) (node (node (node (lf 9887797121271134814212) (lf 3473717) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 837765199746654370) (lf 126457259802696) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197695665) (lf 61029808365639)) (node (node (lf 100615582834835) (lf 3391851) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607919) (lf 1044949476249747592) (lf 139104127639757)) (node (node (lf 2214846491) (lf 16107217008) (lf 2214846491) (lf 2214846491)) (lf 66524279021593) (lf 7583965261) (lf 9445818464107210014896)) (node (node (lf 56628540153895) (lf 138548666662936) (lf 56628540153895) (lf 56628540153895)) (lf 139100906021037) (lf 121510733373595) (lf 3187075))) (node (node (node (lf 1433759) (lf 3350935) (lf 1433759) (lf 1433759)) (node (lf 11611234469) (lf 15704342614) (lf 11611234469) (lf 11611234469)) (lf 6644392003) (lf 132506789404841)) (node (node (lf 828750302635278484) (lf 3391859) (lf 828750302635278484) (lf 828750302635278484)) (lf 3959840803) (lf 129207314800843) (lf 61030076833871)) (node (node (lf 14966579355) (lf 12886007872) (lf 14966579355) (lf 14966579355)) (lf 136901614280857) (lf 6107586579) (lf 2039929)) (node (node (lf 6715398561535624495238) (lf 100067638165556) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823350956063) (lf 68725718556701) (lf 3244301)))) (node (node (node (node (lf 1597587) (lf 3277083) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 128655075131446) (lf 128104447402121) (lf 128104447402121)) (lf 105015911309487) (lf 140202699612367)) (node (node (lf 10134659219) (lf 3211601) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 136355548954736) (lf 7449600047) (lf 7449600047)) (lf 954875284611965060) (lf 13355938164155175485482)) (node (node (lf 120407194820755) (lf 3539325) (lf 120407194820755) (lf 120407194820755)) (lf 11437260579666835947542) (lf 14832738501) (lf 140203773485231)) (node (node (lf 3422904355) (lf 12080021521) (lf 3422904355) (lf 3422904355)) (lf 104466222637226) (lf 712789) (lf 210015244632126))) (node (node (node (lf 1122439) (lf 3244331) (lf 1122439) (lf 1122439)) (node (lf 10994736874783114616866) (lf 116561118134336) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208975238779568160) (lf 6913024067)) (node (node (lf 99516339658901) (lf 3490145) (lf 99516339658901) (lf 99516339658901)) (lf 62125695672361) (lf 128106595147973) (lf 68726792478765)) (node (node (lf 10805813403) (lf 12885991488) (lf 10805813403) (lf 10805813403)) (lf 66524816023607) (lf 14027448519) (lf 1657386792527724592)) (node (node (lf 88253503491431971867082756) (lf 92369177608216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723839311917) (lf 52233044189259) (lf 141304358969537))) (node (node (node (lf 1417373) (lf 3424567) (lf 1417373) (lf 1417373)) (node (lf 1417261) (lf 138551887888456) (lf 1417261) (lf 1417261)) (lf 9445602264933595545760) (lf 1612349146650951718)) (node (node (lf 819738705199775878) (lf 3178861) (lf 819738705199775878) (lf 819738705199775878)) (lf 132504104607913) (lf 58829040083011) (lf 1135037413930401964)) (node (node (lf 2080595991) (lf 16912523388) (lf 2080595991) (lf 2080595991)) (lf 101717107974297) (lf 132505178595529) (lf 9445818463007429755056)) (node (node (lf 88859811084653856798556166) (lf 102265856147496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7084401006900703232156) (lf 999920078253801626) (lf 3260675))) (node (node (node (lf 139273) (lf 3522881) (lf 139273) (lf 139273)) (node (lf 12685025453) (lf 17046683734) (lf 12685025453) (lf 12685025453)) (lf 111063963566275) (lf 136905372803273)) (node (node (lf 1269787) (lf 3252619) (lf 1269787) (lf 1269787)) (lf 33538930286643) (lf 1679437) (lf 69826438291535)) (node (node (lf 1318945) (lf 14228185172) (lf 1318945) (lf 1318945)) (lf 136901614182553) (lf 5704933397) (lf 16712016057)) (node (node (lf 8486322024707295297670) (lf 116560312827956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216705583) (lf 139103053766861) (lf 3162383))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2aae536859f14f5 0x2ab62d785a914c5 0xcfc4fd4aaf9556 0xd2c4fb4ab18672) (w 0x294a559cab11426 0x284a55ac5a90b6a 0xda407d4ab78696 0x2aee23d86a69573)) (q (w 0x1e2455ec7e71231 0x2b06400806e957f 0x1bc3ec89111001 0x7640ed8ac3801e) (w 0x2b1e279847e958b 0xef43c54ac9895a 0x1e7a566c6c11597 0xf2c1d04acf87fa))) (q (q (w 0x2b4e30f85da95a3 0x1b5c0324ad589ee 0x248c42d46d78db2 0xc7456bc9010db3) (w 0x1f5448787f295b3 0x2b760078adb80ae 0x3a56fc4f90d59 0x1b9432d47d58faa)) (q (w 0x2b8e3ed87f495c3 0x2b9e4008ae580ae 0x192574c1ad0355 0x1aa435782870a2e) (w 0x2bb62ff806495d7 0x2b6e00781bd15b5 0x2bbe3f288530615 0xc7a578c54f0bb5)))) (q (q (q (w 0x1fa44644af38196 0x2bd6484864b1193 0x234a57bc1230bb9 0x218643088d391e6) (w 0x231457cc9171205 0x2bf63dc87ac95f7 0x1a7a57fc5170bc1 0x1ef43d64b018c6e)) (q (w 0x2c16159807c9607 0x248c46a4b078a92 0x1a64585c9131613 0x2c3631b86b71596) (w 0x2c3e31b86b70d31 0x1f2588c7050d5d 0x19ec3364b138e1e 0x1acc34d4b1583ce))) (q (q (w 0x9543574b178c6e 0x1c8c2a6807c9633 0x2c162a68b049637 0x2c76449890f1105) (w 0xc7a58fc28d0479 0x217c185843f01ce 0x1fb43f3885110f2 0x39e1748921124e)) (q (w 0x1f6c3ec8639001d 0x2c8631a864c8fb7 0xc22591c9231199 0x2102592c2eb0766) (w 0x19e4336484191ce 0x2be657c8852964f 0x249a447c8ff111d 0x9c1864b29920e))))) (q (q (q (q (w 0x1fb44324b2b8052 0x20c2596c39110cb 0x18d4327483191fe 0x240c3f288c5165f) (w 0x2cce2f4878c9663 0x2cd6482890711dd 0x255259bcb231201 0x248c49049558d82)) (q (w 0x2cee46488569673 0x214c1864b3d8c9e 0x216259fc903122e 0x13e42f148598fd6) (w 0x1fb4490879e9683 0x2d1630687a09687 0x21425a3c7e5119d 0x24543c64b498db2))) (q (q (w 0x24525a5c5e90fca 0x2d3e4818b4d922e 0x178a5a8c70d0f5d 0x248c47a4b5389ee) (w 0x20da5aac76710a2 0xeb43c647e98fd2 0x1fb44758738906f 0xb7c2314b579242)) (q (w 0x1fb449087a096b3 0x2d76378879c96b7 0x2c825afcb5b10a1 0x244440d4b618d82) (w 0x1bc08788011037 0x1e8429d879e96c7 0x1f9c482877896cb 0x2da6480877896cf)))) (q (q (q (w 0x1e7c5b5c9210fda 0x2066487881896db 0x21e25b7c7e71209 0x251242dc85b1246) (w 0x2ca43cf48798ed6 0x2dce48b88c496e3 0x214a5bacb6b0f39 0x2cfc3bc4b77922e)) (q (w 0xf2643683c8967f 0x1f2436c52f0f39 0x1c843d64b79855e 0x2df630887a096f7) (w 0x19aa5bfc4230741 0x10341944b8183da 0x2e1635b86509707 0x2e1e31a86eb0cb5))) (q (q (w 0x19625c4c6350cb9 0x2e363758b8b8c6a 0x2cba5c7cabd10a9 0x193a5c8c02b0052) (w 0x2e4e49087ed1186 0x230a5cacb8f0f19 0x2e663d08b979672 0x1e7241ac9071069)) (q (w 0x1fac41c4b9b8dfe 0x1fb44668b889073 0x48c1d34b6996d2 0x2e7e3608788973b) (w 0x25325d0c2e91269 0x18242e54ba39722 0xecc1c94ba58ade 0x2ea61f48b7c974f)))))) (q (q (q (q (q (w 0x1f8e03787e31011 0x1e2a404c52d10d9 0x128c32c486d8d82 0x21ca5d6c63d1757) (w 0x101c439c80511ce 0x19cc5d14baf80de 0x2ec659188c29747 0x1e82455c9071155)) (q (w 0x2ed63088bb387e6 0x194a5dbc9190f11 0x2c0a4aacba312aa 0xa44aa4ba38e0e) (w 0x25563b4895d0056 0x1de24aecb391225 0x19aa5dcc7e51206 0xfcc3cf4bbb83a2))) (q (q (w 0x2efe1fe8b7c977b 0x1e72429cbb910a5 0x24243bc4bb98dc6 0x2f0e33a866a9783) (w 0x19a2589c7111625 0x10643d84bc58962 0x1c4c2af875c978f 0x1a642e187669793)) (q (w 0x244c3f688d511ea 0x14f43ae48d58f22 0x18045764bcb8a92 0x2bb6388875c8c03) (w 0xc9a5e6c51f0939 0x7c43354bcf86c6 0x8c25e9c71117a3 0x2f5e1b18bd583da)))) (q (q (q (w 0x18dc54887051531 0x17c1f04bd98c6a 0x144c24e43e187c6 0x243c44943e388f6) (w 0x2f6e59d864c9127 0x1c0c40388b711d1 0x2afc463470380de 0x2f7624588e98c96)) (q (w 0x1e325efc0b10615 0x1adc3c44be1877a 0x1f563eb87d497c7 0x2afc48247d785de) (w 0x1fce3f98056957f 0x10fa5f2c67d0cd1 0x1adc5654be78756 0x2fae174831e97d3))) (q (q (w 0x1f62573cae700dd 0x3c41787d99222 0x2fbe359864a97db 0x1adc3c54bf18c6e) (w 0x1ae4246864a97e7 0x75c32e4bf58c6e 0x2fe62f8878897ef 0x32c5fdc3eb063d)) (q (w 0x2ffe2b887d497fb 0x1192600c4890c95 0x1bd432d4c0386b6 0x301e2ac873e980b) (w 0x231a604c5590e6d 0x302e3c88abd957a 0x2fca606c2030e71 0x18443ce4c0f957a))))) (q (q (q (q (w 0x1f9c463864c9823 0x1b9c6084c139232 0x305e37a8658982b 0x1fb460cc8c30c99) (w 0x1fac43f4c1b9242 0x21fe1f78b448fd7 0x19325a2c4fd0bc5 0x23143264c1d8c6e)) (q (w 0x19c2462c9030fca 0x1b8c3d64c1f83e6 0x308e373879c9843 0x1342612c2c30e71) (w 0x6ec5974c278942 0x30ae0dd83109853 0x1d9a616c3a90f19 0xba447ac7ed11ea))) (q (q (w 0x30c61d58392985f 0x16602e80590c09 0x249c02ec90711a1 0x30d6483885e9867) (w 0xfcc5d9831d124e 0x196c5a388f6986f 0x196a5a3c1d70ece 0x1da44dc4c3983ae)) (q (w 0x1ac43254c3b8b5e 0x30ee61d89ac987b 0x23443f389270f39 0x30fe375879c8fcf) (w 0x2c8202ccc3b00b1 0x30c1c24c3b8376 0xba418443858702 0x1b9431e86589883)))) (q (q (q (w 0x31160dd83089887 0x2462623cb4d1175 0x1de25b3c78d16ce 0x25743ce4c49957e) (w 0x1e32626c7891897 0x248c4754c4f92ba 0x26e2629c92118a3 0x21641844c558ed6)) (q (w 0x315e3c681bb123e 0x2afa62cc3bd189d 0x1e2262dc7790d82 0x96262ec7e5122a) (w 0x16a462a4c5f8352 0x1fb4489878898ab 0x315402c47ed919a 0x24545f040599362))) (q (q (w 0xd2c3bc47e58fca 0x31861d9878c98ab 0x192a5cacb950611 0x2c2c34d4c638d82) (w 0x319e2fd8aae98cb 0x2d12634c7070f69 0x1e22635c01f0246 0x230445f4c6d8d6a)) (q (w 0x31be3dd8bc6917f 0x3072401c80300dd 0x128c5c54c718d66 0x31d61f7879e98e7) (w 0xc9a63bc8f311e1 0x79c3354c7987d2 0x1e7459488f898f7 0x28c1d04b298ece))))))) (q (q (q (q (q (q (w 0x31fe37186a898fb 0x320600f80a31689 0x320e48c8c35063d 0x1fb636087ed1719) (w 0xba45f083331905 0x321621687b49907 0x1e22643c907118d 0x31744764c139826)) (q (w 0x1c5c3d64c5d8e6e 0x229e48388a69913 0x1eb2631c63518c5 0x27c0714c8b8f6e) (w 0xcba646c0fb01fa 0xbac1844c8f8846 0x201447388169923 0x26c2068c06f01a2))) (q (q (w 0x1f4a40bc9b90b52 0x1ed43d68c938826 0x19645d8864a992b 0x325e23d84fc9763) (w 0x1ffa59dcb3b0611 0x18dc54647ff921e 0x264c03e4c998c6a 0x6ec59d8c3a9937)) (q (w 0xbac1748a109677 0x1c5421287ae993b 0x2de60218b78993f 0xc7247bc8f70ecd) (w 0xcec1788ca187d6 0x329628e85629947 0x329e51983ad148d 0x32a620b80d90651)))) (q (q (q (w 0x156437286b50e6d 0x18403183de9957 0x1144223832687bf 0x32b657c8308888f) (w 0x1e825b8cb7111a1 0xcba657c4050c3a 0xfbc5094cb183e6 0x2f3a659cacf0f3e)) (q (w 0x234432d4cb583da 0x7b41934cb7920e 0x1bac1f48a671973 0x29ac5388c1116fa) (w 0x123a65dc7c90f7e 0x32f632686530c72 0x1b6e36d80630db9 0xe9c1cf814315d5))) (q (q (w 0x32fe5a688ec8dbb 0x330e39c8cc18f16 0x2992662c6350cb5 0x1b045354cc78ade) (w 0x153c0bd807c9993 0x272a665c7af0f62 0x1efc6654ccd8b72 0x333e34287829997)) (q (w 0x29ac49386eb196d 0x1e0c3e486351976 0x32de1b18a630d0a 0x32dc65dc5a714a1) (w 0x7b453381d114c6 0x233265bc363064e 0x1b0466148cd98a2 0x332c65b8a7098a3))))) (q (q (q (q (w 0x26b44bf832703d2 0xd8c5c18aad14da 0x5ac09f818e955b 0xadc1d4845c996f) (w 0xce43b889fe9997 0x9541cf4cd18ef2 0x335637a879c99a7 0x1bbc03788730811)) (q (w 0x5cc1d044098dda 0x335e371866890e7 0x1ed266cc685155d 0x1b045374cdb8dc6) (w 0xa0c13b839e99bb 0x8c466fc1a5039a 0x1db44e580490466 0x337a670c9470b56))) (q (q (w 0x12411982310eda 0x74442f832099bf 0x73448c822b120e 0xf3417483370f16) (w 0x2b4422d89ff0752 0x38400e80a302da 0x1b0466f89cb01be 0x1f243e28a6b14de)) (q (w 0x2ab450b897f128e 0x337e66c8aaf0192 0x116402488731919 0x25fc5568c7d01be) (w 0x1e2a06fccdf08a6 0x3384531487392ba 0x1e22556caaf19b2 0x12407d4c7d8bd2)))) (q (q (q (w 0x337e2d589ca991b 0x37c5318459191a 0x6a41cf40df955a 0x33860d381cc955b) (w 0x338e0508141018d 0x37e06f8ccf155d 0xe7a442c9111109 0xde46664ce584a6)) (q (w 0x37c666c37b14da 0xa44147831c81bf 0x33a647f888699cf 0x33ae02b848f0fee) (w 0xb1402b8ae31091 0x33b62f48c6c95c7 0x213424788b71111 0x1ce439b82c50a0e))) (q (q (w 0x1f663ec800e9113 0x1e0a444c4691111 0x25746364cef8cf6 0x330439b4cf19846) (w 0x33ce34087829983 0x37e53180df1975 0x299267ac17108c5 0x16d45284cf78bd2)) (q (w 0x33ee35a878a99f3 0x1e2c39c826b0589 0x15c45b87fa99fb 0x1e7c18c8b868ff7) (w 0x234448289210ef2 0x23bc47589071246 0x2bc1e2830a8633 0x33fe30a87a09243)))))) (q (q (q (q (q (w 0xa7418e4d01880a 0x17cc02b4d03853e 0x1e2c3c483c50786 0x17d41e2878c9a0b) (w 0x342613d82589a0f 0xe7a3ffc7ff00dd 0x1b540324d0b849a 0x5dc1d04d0d8da6)) (q (w 0x1afc35e80569a1f 0x200448887f51a0a 0x1afe68386fb00de 0x235a22fc13f08bd) (w 0x241c42a4801922e 0x235e02480fc90ab 0x222246dc8f311b5 0x192c3c5826f0ab2))) (q (q (w 0x2c845c681db0e6e 0x1bac5c386350d82 0x341619b8af29113 0x234448a88f11111) (w 0x241c48b88f3118e 0x1e7c49389251252 0x1f145358a6f0dd6 0x8044d589450f92)) (q (w 0x104c53883e9086a 0x299c06f840d142e 0x27fc19c8b6c9a23 0x344e53786eb0ee2) (w 0x2aba68ac4f70aa1 0xc1c6734d119a22 0xf1c67e8cbd05d2 0x23fc4378849110e)))) (q (q (q (w 0x1fd43fb88e71222 0x1ce413580570ff2 0x1b043c4878b0276 0x19a45838af08feb) (w 0x1e242f285e914ca 0x2df44928917122a 0x25fc4d684b114c6 0x298a437c67b07d2)) (q (w 0x21bc443ca510b4e 0x103c208807d0d82 0x29bc688897f135a 0x29c43e48a6b0f8a) (w 0x1a9a437c0df0826 0x2aba578c4f70e32 0x142439b486f90de 0x245447887890fea))) (q (q (w 0x245c47988c710be 0x249c4928929120e 0x12c433e8cd70f3e 0x8044d589450972) (w 0x1da466e45098d82 0x12ee25d87368feb 0x2344478864b171a 0x24a448388f3118e)) (q (w 0x1bac1f4879f124e 0x18d406f841314e2 0x333c52847f58fea 0x1fd6437837b0fea) (w 0x231c46889151111 0x249c4928907122e 0x26ac4a2879f0632 0x285c1f484350402))))) (q (q (q (q (w 0x104c53886eb081a 0x285c1f48d1301be 0x37c2098a71081a 0x299c53587f514da) (w 0x7340ff822a8633 0x1d5c53486d51632 0x10344a386e30dea 0x2f2c533841314e2)) (q (w 0x37c207841100fa 0x1fd616f897f135a 0x217e3ab85430ebd 0x22262a785410eb9) (w 0x17942f48a650bb6 0x245442f86b10f12 0x1fd43cf8925122e 0xfa43408bcb0eda))) (q (q (w 0x26b4207841100fa 0xc6416f886f12fe 0xc6606f841314e2 0xfa43facb7d14c5) (w 0xc6618c8aae918f 0x29bc468c769155d 0x1e7a18ccccd0632 0x21bc67748f198a6)) (q (w 0x142467c48f38632 0x1f41f484350712 0x25fc4d6840f0822 0x29c418c840d142e) (w 0x142653680df0826 0x249c483890519a1 0x29c42848a6f118e 0x37c2068a170826)))) (q (q (q (w 0x33344798a6d14d6 0x1d7429f86688a13 0x142416f8b130cee 0x104403e886f0632) (w 0x37c4bf89ad081e 0xc6627b85da81bf 0x1814284c06307cd 0xd2421f486f82a2)) (q (w 0x9d417248c7830a 0xf8e01983e291e7 0x338a482c513192d 0x22465b4915805e) (w 0x72e01881ca960f 0x7320e4c0310391 0xcc24f41cd8062 0x12660198498893f))) (q (q (w 0x7e224ec0330939 0x10c0ff41f98086 0x7ee02181fa83ff 0x73a0c8c0890321) (w 0x22c17241cf8062 0x38e02080e285cb 0x7f20fbc04303ed 0x10407041fd8086)) (q (w 0x37602080dc81c3 0x63a582c0451609 0x98458f418f8112 0x13601f804c84c3) (w 0x64a025c03f0095 0x22c17340898112 0xb8604582e08327 0x31a171c08b05c5)))))))) (q (q (q (q (q (q (q (w 0xbc06240c7805e 0x3160468564805f 0x13a173c08d0ac5 0xcc24d404f807e) (w 0x12d602284b48937 0x2f3225bc045096d 0x23465240338066 0x22e04588f2811b)) (q (w 0x156a2b1c27719c1 0x94023455b810a 0x11e015848e804b 0x12a2247c03d0955) (w 0xec0f044a9807a 0x77601d81dc83c3 0x6fa0efc03b03bd 0x20c16241bf8052))) (q (q (w 0x2d601380b4858b 0xb2a0c3c081030d 0x20c16342cb8106 0xb2604182c8858f) (w 0x2c6a069c03901a5 0xd9465444ab808a 0x23ce1bf8c8c8acb 0x2eb2589c37f199d)) (q (w 0xec5624b1b8dca 0x2c7e31a8bb0958b 0x10225c6c6c11825 0xcdc07344098dd6) (w 0x1f763ee800e81cf 0x3a3efc7df001d 0x1fe402b400f8fc2 0x1fde3fb80568fc3)))) (q (q (q (w 0x1ba02bc7fd00ad 0x201c03747f9900a 0x4f6410813c80df 0xbea0d1c8270345) (w 0x228c2bc42fb909e 0x15e645285788ffb 0x1d9a402c8fb0ecd 0x23f43b3480791f2)) (q (w 0x208646088b48ecf 0x21aa09ec8c10279 0x248c45748279102 0x219e48b8866909f) (w 0x68a435c9171161 0x245c47b41a3922e 0x201e48388069103 0x20ea416c90f1059))) (q (q (w 0x2444406483b921e 0x20f6488883c901b 0x238244ac9111129 0x244417d48a39222) (w 0x1fc647f87f085f7 0x2052407c8ff101d 0x23fc3ee481591fe 0x1ff647f87fc8fbb)) (q (w 0x1f823efc8e70fbd 0x239c3fc47e191ce 0x226645b88988ff3 0x20aa037c8b700dd) (w 0x21dc422482b90ee 0x3e43b800e908b 0x8a02bc87700ad 0x1d401140418082))))) (q (q (q (q (w 0xd601a802280eb 0x8a01fc03f0045 0x11401140438086 0x1c60388022808b) (w 0x8a039c0730045 0x25d4011487792ca 0x22be4b48022914b 0x8a458c9870045)) (q (w 0x25ec01148b592da 0x23064c58022916f 0x8a470c99b0045 0x265c01148e79326) (w 0x23e64b8802291ef 0x8a47dc9770045 0x260c01148fd92fe 0x8e4c7802291ff))) (q (q (w 0x1f200bc01700f9 0x6c03e40198032 0x1fc01b80248037 0xde016804c804b) (w 0x13a025c02d0095 0xa84045404d805a 0xc60188562809f 0xfa01ac92d0069)) (q (w 0x24bc43b402d805a 0x1f649e88a4807f 0x22c2045c933115d 0x24dc45a4563929e) (w 0x22964a188b690ef 0x2382457c9531181 0x256c47348b192c6 0x22de4af88f6916b)))) (q (q (q (w 0x23ea460c93b11f1 0x251c47e48e1927e 0x23de4a588fe91cf 0x2c82011c9570045) (w 0x216c21e48f98372 0xcec0eb831d11f7 0x110a47ec2f107d6 0x1aba47fc18506a6)) (q (w 0x11fa483c6a704f6 0xcec21e490f89f2 0xd1c622491187d6 0x241c032491785d6) (w 0x2c92491c5d30bfa 0x6a4193492d8376 0x1b82497ca23116a 0xc82499c6a7120e))) (q (q (w 0x75c440865d0b36 0x10c338459b8c6a 0x184092493b808a 0x24fe5c7878a927b) (w 0x250e1d986c1125a 0x251e50085a91415 0x253e53d85ab13a9 0x254e23d84951265)) (q (w 0x27324abc5a911ed 0x1aa24afc5a90b72 0xb8c140896384ea 0x1642fc892292cb) (w 0x248e49689f680b3 0xaa412b805b002d 0x250c505405b803a 0x1924b4c9f1146e)))))) (q (q (q (q (q (w 0x1324b6c95b1372 0x5ec071404d810e 0x253e4af894e810f 0x13424b8c49309a1) (w 0x16dc52e4975892e 0x16e44e4497793aa 0x3724bbc9770b6a 0x1d1c353497b82f6)) (q (w 0x1c4312497f8e82 0x1dc312498380ea 0x262e2a7872d130f 0x2a5a4c7c3fd0f41) (w 0x192a4c9c6c10d6e 0x266e45789978c6e 0x32645d6c6b70c95 0x2f364cb8a9c9763))) (q (q (w 0x1a62609c1770249 0x1adc54e4c538dca 0x284a5e6cbcd192f 0x2a0a652c3ef07fa) (w 0x18f46024ca98bd2 0x32de2a584b6980b 0x382666c1850c65 0x151c23f40e182f6)) (q (w 0x19d43344ccf8a96 0x1abc483825699a3 0x1a9a66bc07b0a8e 0x34343544cdd9a1a) (w 0x2fcc54c4ce184aa 0x2a6464c8b8499c7 0x33be0f88670970b 0x33f615682b10355)))) (q (q (q (w 0x287a688c5e91515 0xd0c4df4d138d6e 0xd5c4e14d17868a 0x2b9a68bcd1713ba) (w 0x279a68cc5570aaa 0x95436e4d1b8b52 0x15042a584d69a3b 0x34862f48a869a3f)) (q (w 0xc72691c2470d55 0x18245454d2585e2 0x18445394d2794fe 0x245a693cd270c1a) (w 0xce44ee49178756 0xd3c4fb4d2993b6 0x1de4694cd290686 0x34b64938b6f1a57))) (q (q (w 0x34be4f0834f13f5 0x34bc1aa834b13b5 0x34c631d8ac29a5f 0x245a699c81b1581) (w 0x34c25afc3ef16be 0x18245004d318c72 0x18d453a4a039406 0x225e3ee88969a6b)) (q (w 0x29ca69bc63514cd 0x22044924d398b3e 0x29f269ec98f1a77 0x35062cf8d3f8ed2) (w 0x200a6a1c59f13cd 0xffc0684d45902a 0x3526320848e9a8f 0x35066a0876914dd))))) (q (q (q (q (w 0x27fc6a5c59f1401 0x34ce699810c9a9b 0x28b46a7c59f145d 0x354e2cf8a7c9aa3) (w 0x35045574d5594de 0x356617588809aaf 0x28ca47ec2c311f9 0x18d431b8a310e2e)) (q (w 0x357640787f69ab7 0x357e05a87df1021 0x358620083ff15cd 0x2a946b1c5a914f9) (w 0x1dac6b3c76f1acb 0x14fc1734d579aae 0x35ae492879c9ad3 0x2ca631e86f51651))) (q (q (w 0x20726b6c3fd063d 0x55c08780b5101e 0x231c21f812b0126 0x24aa0abc30b0726) (w 0x2df44638d6f8fd6 0x32ee2cf8cba9ae3 0x30126b9c8930fe5 0x6dc1844d7583ae)) (q (w 0x2dd26bcc3af1aef 0x74c5614d7b8dea 0x15d44404d7d83aa 0x36063b78aa89aff) (w 0x1cda6c1c2c90419 0x1de26c2c5590dce 0x15c4724d879a5e 0x143457248e58d9e)))) (q (q (q (w 0x1f726c4c64f1582 0x14a42734d8b8aee 0x226c0c386330a02 0x18ec3ec800f1046) (w 0x363623b8b5f0c6e 0x193a5a4cb49122d 0xc346c7c7610b06 0x35e61758d789b23)) (q (w 0x16bc5534d93869e 0x365e413892a9b2b 0x139a6ccc7050cd1 0x151c4824d9b8c72) (w 0x2d8e14c8b629b3b 0xbac1f783ab02ad 0x2494433892710aa 0x194a0abc92b0fd6))) (q (q (w 0x240c5b98d9f8376 0x6ec4298c909b43 0x368e0c3863290a7 0x18d461d87011b11) (w 0x1ae434d4d898376 0x1b0c2ab87369b4b 0xe5c049810e9b4f 0x36a640d883d047e)) (q (w 0x36ae185812d0725 0x36b600d80170085 0xc2a6d7c61114f9 0xbac1d88db18166) (w 0x36ce2b388068763 0x34626dac24b0d51 0xae639c87370572 0x34a6dbc59f1481))))))) (q (q (q (q (q (q (w 0x351618f8d031a8a 0x36e6149829d0411 0xe4c6ddc0ff0bb9 0x36fe2bd8aae9b7b) (w 0x2a626e0c1e10411 0x20c1064dc38c6e 0x13dc357407f80fe 0x306647a8c189b8b)) (q (w 0x371e52783eb144d 0x29fa6e4c56714fd 0x10046a34dcb8b3e 0x37360d482569a8f) (w 0x1f6261fc611187d 0x1f6a2b5c56b0ada 0x16c44e047db8c76 0x281c3738a089b9f))) (q (q (w 0x374e11f83969ba3 0x24646eac8551259 0x17c46eccc611baf 0x1f6c6c788069bb7) (w 0x321c4c089af1582 0x1b2c56e4d8f9232 0x1ac31d86390d9a 0x363c47a865300ce)) (q (w 0x2cc056857f0b0e 0x6ec3c1830f12aa 0x321c48982eb0766 0x167c035c91910aa) (w 0x17c463083ff0802 0x363e6a18ddb0662 0x36fa6eec8d31009 0x43a6c7cd571b1e)))) (q (q (q (w 0xbac1d8830b015a 0x3786059830e9bbf 0x1a5c11f4de38376 0x15fc40f88071082) (w 0x35e41858ddf035e 0xa6442a82eb1922 0x377c198806a9bbf 0xa6448c85bd0766)) (q (w 0x2df430a8dbf13ce 0xe4c1c8879f0f42 0x318448988651672 0x1ae17583b30be2) (w 0x21426dfc34f10a5 0x2cb66bc8267165a 0x43c6efc0ad061d 0x1a5c11f8051036e))) (q (q (w 0x21941c983910342 0x24644898855100e 0x37544344de585d6 0xbac1d982990722) (w 0x37a66ea89269bcf 0x363c0354deb8f42 0x822035cdcb1aae 0x9b40f088570fd2)) (q (w 0x345cd81b71af2 0x20c43fe87f90fc2 0x274087881d103e 0x363e1ff83fd0802) (w 0x8fc004800d0af1 0x99c3fd87e11086 0x1e7435f8d8f072e 0xffc20082eb0c4e))))) (q (q (q (q (w 0x17cc1d9878b1a0e 0x15e6493886918c2 0x43a6c7c6cd15c9 0xc2c3f08093103e) (w 0x37026f6c2eb1af2 0x43c16480090376 0x2b0440f8b9b0de2 0x2b943f0882f1092)) (q (w 0x37b442b87e90d9a 0xffc1fe84010766 0x24b2417c79d07de 0x210c11f81a116aa) (w 0x20bc1cb82670ff6 0x15e4313879d0d7e 0xffc20085bd05d6 0x17cc1d9878b1a0e))) (q (q (w 0x15e6493886918c2 0x2642417c85312b1 0xecc417857910a6 0x20be0128d828af3) (w 0x2b943f487ef1092 0x6ec49686cd10ae 0xe242d485a712d2 0x1e2c68383ef07fe)) (q (w 0x25a663085f30766 0x15e44b485a912b1 0x15e4072894e8af3 0xecc42989b68af3) (w 0x25a46ea857892d3 0x201c34b83968af3 0x36a405a80970126 0x25a63fc8ac11022)))) (q (q (q (w 0x25f22bccdd70af1 0x341c6c74d838ed6 0x31842f983b30f16 0x29ac33987829b1f) (w 0x37065cd86f114ce 0xffc2008d8f1581 0x28fc1b38dc09b1f 0x1a4c11f4dc1942e)) (q (w 0x1af432186988d27 0x1f745728da909be 0x184c3cd88031582 0xffc20082eb0766) (w 0x363c3b58dc089bf 0xff41f78d830f3a 0x249c630862710f2 0x190e2bc8dd51232))) (q (q (w 0x15e4321876b1355 0x1af63088a7a8c87 0x95a43cc1b7061d 0x1aa415182dd03e6) (w 0x2a4433a87570cd6 0x360e3ce8b9b0dc6 0x2d400480931ba5 0x249442a8867061e)) (q (w 0x204441d8d83124e 0x1f843f98a9f1582 0x2fcc36686c115ca 0x169c52e8ce30376) (w 0x1e2c2f986b114f6 0xecc1c48c611a0e 0x25641ff840105d6 0xfbc52589b71322)))))) (q (q (q (q (q (w 0x363e1fe8a230d7a 0x2d26d4c6f51521 0x1fe44b488110012 0x2a7c36a8d8292d3) (w 0x1e7437d86f11532 0x37060dd830e9b07 0x169c52e8d8312d2 0xe242fe806514f6)) (q (w 0xffc20085bd05d6 0x26dc4c889b912b6 0x1e7442a83ef1496 0xff4511834d0d7a) (w 0x13fc02a834f14da 0x29746c18ac09ba7 0x29ec12f85a715ca 0x25642fc85fd00ca))) (q (q (w 0x26dc4c889b912b6 0x371400c4dd58d7a 0x22d40f981ef170a 0xca419380d7125e) (w 0x165424084930aca 0x29740dd830f014e 0x288c4dc8a7b0b4e 0xe246e98dd4925f)) (q (w 0x288c53683ff0802 0xd3c1f78a4b07fa 0x156c3608cbc970b 0x6ec18781330c66) (w 0x360c3f1888b1142 0x29ec02985a714ba 0x17e42fe8b8500ca 0x1e74371892f0bca)))) (q (q (q (w 0x21544328b39117e 0x2464489891d190e 0x292c4ea86bd1b1e 0x26e44c889b71446) (w 0xecc536895912b6 0xff420083e905d6 0xd3c19883ef07fe 0xe240358643069a)) (q (w 0x2af43c54b859aae 0x29ac53386c11642 0x1e0c33f86790376 0xcc41d98a631976) (w 0x355c5c2876b0c86 0x1dac4f8464380d6 0x190c5c2c9e51a36 0x36fc536464380d6))) (q (q (w 0x357405a4d838766 0x2cb61758b2c9abb 0x21544338ded0725 0x379c3cf8927124a) (w 0x17cc5968ae51582 0xbac1d98c610f16 0x2d8a596c6130c2a 0xe4c1c8879f0152)) (q (w 0x21544328b390616 0xecc59689191226 0x2cb6309861505d6 0x24866838b8f1241) (w 0x298a5b1cde90fe9 0x21946d54d8f8c22 0x341c48c891310aa 0x1b0433f8a6a9b57))))) (q (q (q (q (w 0x2d343c58cbb0f06 0xcc45318b7d124a 0x2d8e1d98d8316c6 0x360e6f5862718c1) (w 0x1c59685b9136d 0x8fc34b88070ffa 0x207c4078841016a 0xa6430a810f103a)) (q (w 0x1e7c3d081af0126 0xc2c1c9839116fa 0x2ce45958c911af2 0x2464489885510ca) (w 0x16f417583b31b06 0xbac1d98daa800f 0x1a5c3b580068d2f 0x1dac35e47fd96c6))) (q (q (w 0x210600c88b4903b 0x6ec18780930169 0x25644db87f7101e 0x17cc133876b1657) (w 0xecc6308d070f16 0xe4c1c88b4d05d6 0x249c492885510ce 0xd3c1a6881d0f42)) (q (w 0xbac1d98b630ffa 0x2cb600c808a8ffb 0x355c32187fd1709 0xecc429464380d6) (w 0x214e0b08dec8ffb 0x2a9a5b1c76b14e1 0x27d43fe8d798ed6 0x1ac3218d5714e2)))) (q (q (q (w 0x57c04c810e9b07 0x35e61a78d789b57 0x190c4fa8a711b06 0x11dc561406b80d6) (w 0x17a46ec46438a6a 0x37166ed8a651b07 0x31846e9c95d0f41 0x376e2f4860d1bab)) (q (w 0x1dac6c187fd150d 0x360e0358d571b8a 0x201c2e4819b0c85 0x2792321c569015a) (w 0x27c43218dc58ed6 0x3244185879d1a36 0x244c42a884f1672 0x318420083ff1232))) (q (q (w 0x27a42f4860d1bb6 0x360c4ce893112ce 0x1ac1758d570766 0x61c28086328c87) (w 0x1fe444d882509ce 0x1a5423b81070fc6 0x17242e5879d0a6a 0x201c4278b39117e)) (q (w 0x318448c8913123a 0x26444db85690c1a 0xbac5368a871a42 0x33da6c1c3ff0802) (w 0x34e45324cf78be2 0x261433c89789bcf 0x1e0c4aa86351b1a 0x172c083810b0b5a))))))))) (q (q (q (q (q (q (q (q (w 0xbac2b488070b92 0x25563068c870802 0x201c33c865714cd 0x298c2b78cbb0b3a) (w 0x285c3c183290192 0x379c306879d12aa 0x22ac4278b39117e 0x318448c8913123a)) (q (w 0xfa41758d8319ee 0x223c6a4859c8caf 0x2b044018d470fb2 0x172c29a84770216) (w 0x15bc2d388070b92 0x213c59c879d14f6 0x318448c89131156 0x34844ac8991136e))) (q (q (w 0xffc20082eb150e 0x355c0358657103a 0xd1c19a834f069a 0x195c3b586430662) (w 0xcd4198806b1aae 0x190c1a68347069e 0x349c67b8dd48caf 0x195c6ed8a870ed6)) (q (w 0x190c0358d57069e 0x1ffc43183588caf 0x16c42e485350b5e 0x2e14306879d0ad2) (w 0xfbc489884f1672 0x318420083fd07fe 0x259c4f485e91bb6 0x355c3218657133a)))) (q (q (q (w 0x16a453f435980d6 0x27d46888dd88c87 0x27d46e58a711af2 0x1ae6ab806b06b2) (w 0x5c00d801910ed 0x61421f43599342 0x14441734657875a 0x14d46988806903b)) (q (w 0x172c2e4810b071e 0xe3e48c8913109e 0x218e0eb8ad90ef1 0x1e2a4aac6111401) (w 0x2ec0a949798d9a 0x2e16035894695b3 0x23e2688c2f11ad9 0x1dac5c24d318d9a))) (q (q (w 0x1ae0358d4b13fe 0x2e1620083ff1581 0xe426a3c76b13fd 0x35261da878b04ce) (w 0x352c4ff876b128d 0x355e11a86a89a97 0xc326b6c5af13c9 0x143c5724d79835e)) (q (w 0x1de456b8d249b07 0x1dbc53e4ad783ae 0x184c30a8d889b1b 0x372e2d489ae9b13) (w 0x37560a080a1005d 0x1a9a6f3c1ef064d 0x7d43384de989b6 0x61c3fc88249bd7))))) (q (q (q (q (w 0x368e68c8da29bdb 0x17826f7c76f155d 0x123c2ce4df182ee 0x37ce05a800b0122) (w 0x172a6b3cd67155d 0xeac4634107820e 0x41e2f581069beb 0x1a5c2bd8579000d)) (q (w 0x359a003c57b0af2 0x346a2bccd1b0ffa 0x37622bcc579069e 0x2aac4f880071a42) (w 0x7d42b28dac800f 0x19d433586a90352 0x2e142938b9b1522 0x338c35886cd15ca))) (q (q (w 0x26e44ad89590f16 0x24ba2f5c9b71322 0x17ac48c8c8710aa 0x17d453d85a714ba) (w 0xecc17585e50be6 0x288c4ea83310f96 0x1e7437187a107d2 0x1c19a834d0d7a)) (q (w 0x359c03587850f9a 0x1aa22f5c57913e2 0x5fc686845b04f2 0x202437d86331532) (w 0x1e841f489b912b6 0x1a5e16e879d0dc6 0x14c099855b0c65 0x1a5c3ff8969113a)))) (q (q (q (w 0x97c2d381bb061e 0x17e42fe896d14f6 0x215443288bf125e 0x2464489891d190e) (w 0xffc37185eb18c2 0x1e843ce83e90802 0x1f2c39883b305d6 0x275419889b71322)) (q (w 0xcd41a686bd0af6 0x1ac3c287cd000e 0x16f42bc89f11ace 0x25c40780b48bd7) (w 0x1b3418788810fee 0xfa449781bb17b2 0x26dc4ac87cb05d6 0x249c42a8c870af6))) (q (q (w 0x17cc1d9878b1a0e 0x24945a68c610bca 0xd344ea83310bd6 0x1f344f88007066a) (w 0x15e40358d670f0a 0x352459583928d2f 0x318468385f30d2e 0x249442a8b4d10ce)) (q (w 0xecc17585eb124e 0x359c003834d0af6 0xe3a003c57913e2 0x2ce453d879d0ade) (w 0x318420083ff1226 0x1c5438d211bb6 0x26dc4c889590d7a 0x15e455585791ace)))))) (q (q (q (q (q (w 0x15e66f885da800f 0x17ae23c84bf0931 0x21e234bc76b000d 0x1e821d7c2eb075e) (w 0x169c52047fd87de 0x24be2d88a3e90f3 0xca223ac475091d 0x297a247cdad01b6)) (q (w 0x1a5c6a0495b8b5a 0xecc4364969800e 0xe5c0d7823e90db 0x4cc095830f12db) (w 0x3462095c05105d6 0x20431949b9810a 0x366c2e44b2b810a 0x155c2dd856f100e))) (q (q (w 0x37b22ddc6330ab2 0x20f444a85bb0256 0x16ee3fc8b85115a 0x22b60138029061d) (w 0x338e15f86c90e71 0x219c592885312d9 0x1e74493892510aa 0x35843fd86f11086)) (q (w 0x25f453586b50d92 0x17c42f489451356 0xecc630878b0be6 0xbac1a6892107fe) (w 0x3322429c34d1bae 0x2486630878b0be2 0x1bc4535496d8766 0x34662f985f11ac2)))) (q (q (q (w 0x2cae4d585f11655 0x32f268cc5f51a31 0x4ac31987330376 0x298c6d185a700a6) (w 0x1fe441e8885104a 0x29ac61186f1170a 0x22b41f783ff0802 0x18ca029c79d05d6)) (q (w 0x208c5c281870a5e 0x2b42bf88070fb6 0xfbc20081bb061e 0xbac1d98855115a) (w 0x34640298de30f3a 0x21544568865190e 0x1e7417583b31232 0x22fc59589131672))) (q (q (w 0x37ca029c96d123a 0x2d453185730b4e 0x2e143f1880d1122 0x17c453586f10dd6) (w 0x37ca095c3ff0802 0x2d42ac8a630ae6 0x37b440688910c66 0x1bc43758b850fc6)) (q (w 0xfbc1ff840114d6 0x14be3788a78830f 0xafc11b81e10415 0x942ad83970dd6) (w 0x1fc44188633021e 0x200c6f6881b1142 0x16b42978b850fc6 0x4ac0c380ad0b3e))))) (q (q (q (q (w 0x14402a81b7075e 0x10041d982eb00a6 0x20d41f783ff07fa 0x219448c88ab10aa) (w 0x2cac4898b390f3a 0x14e4b6891d117e 0x6ec18785871b3d 0x14c4be898d0d82)) (q (w 0xecc48c8855190e 0x16ea029c96d05d6 0xbac5358c230de2 0x21541f783ff0802) (w 0x15a41c7412b8f3a 0xffc20087770256 0x247445f884f10ca 0xbac48c8855115a))) (q (q (w 0x4ae4898b390f3a 0x25f42b4859d1301 0x17a4095803d0072 0x22ac45f8b2b00a6) (w 0x214c4b68919123a 0x2e3c18540538766 0x61e2f88a628257 0x137c0d0857f100d)) (q (w 0x2154456891b11b6 0x2b408783971232 0x184c5c2881b0c1a 0x21941d984010166) (w 0x7861758c611226 0x1b2415f862b0e75 0x31dc3cd8dc103c2 0x318448c88551236)))) (q (q (q (w 0x184453c82eb0766 0x61c53189af1302 0x14e3e480530c22 0xfbc0298db7147d) (w 0x7865c78c6080a7 0x1e844928b4d1241 0xe3e6c782378766 0x15ac08781af1bc1)) (q (w 0x210c40f8de50ada 0x22b403787f91582 0xa641c9891910aa 0xbac48988650722) (w 0x1e7c1d7c981135e 0x17c463089131672 0x18543098611071e 0x8de6ed83b3046e))) (q (q (w 0x28fc1a381570fe9 0x58c1d741579bb6 0x1e845be8b650f3e 0x244c4328b390726) (w 0x1f240ab85f118c2 0x1a5c0298ddb046e 0xecc00382eb00d6 0x18444f3400792d2)) (q (w 0x1a5c6a189e480a7 0x29c07c4007800e 0x6ec6ef87da82af 0xe3e42a830a846f) (w 0x245a0d0c1a10d25 0xebe630891910aa 0x3602069c09101a5 0x143439b43ff800e))))))) (q (q (q (q (q (q (w 0x16bc53844df8aae 0x1c55383ff0a5f 0x15fe0c280b487ff 0x1b0c36287f10fed) (w 0x18c42d3873f004a 0x23fc221818314fe 0x31dc3f4887b041a 0x6ec48b885716ee)) (q (w 0xd1c1d589bd12c2 0x293c3e18aa30586 0x2aa41ff89f50f8a 0x36fa1ffc00700d6) (w 0x17c45b145878766 0x24b442c891f18c2 0x16ee4fa8587154e 0x82a318cc470c65))) (q (q (w 0x338c15f86e31776 0x1f7433c80250fee 0x2cc0568a610fde 0x29c4245848d046e) (w 0x2a5431c863b0ed6 0x30ec6cf864d061e 0x321c41a885518ee 0x1b043c589191236)) (q (w 0x293c3e48aa30376 0x2a9c2dd8347069a 0x27d41ff83b30b0e 0x1c4b08999137a) (w 0x1262105c06b05d6 0x196a11bc47b0a26 0x349215fc64103a6 0x16bc4ff43ff83ae)))) (q (q (q (w 0x2834505876f0b77 0x82c50687690416 0x1a4e10589468c83 0x12bc258848f0085) (w 0x19ac33481f303ea 0x1b8c3758a050cf2 0xae2247c9a1126e 0x338c5cf85f50d82)) (q (w 0x24944948b4d18ee 0x27dc1b3848f0f3a 0x24d41f4840107fa 0x27fa15cc99f12d6) (w 0x123e500876b0b3e 0x27fc34bc5f1173d 0x303459047338ed6 0x1cca3e1cb870d82))) (q (q (w 0xae43d08925169a 0x1b243c542b993fa 0x16b46a343b5876a 0x283c4ed8a090572) (w 0x1e143e7820b0d26 0x1e3215cc06b0c82 0xae2364c5f5076e 0xae61058a0f12aa)) (q (w 0x2d3441b85f11a8d 0x27ec1f787a1124a 0x1a4c15c89550f92 0x1ac1058a0f0c82) (w 0xd3c1a38a4a80d7 0xae631e88808417 0x23d2320c6e70f3d 0x6ec03f46938c6e))))) (q (q (q (q (w 0x1cce2458bf080ff 0x1cf23e2c6f30f3d 0x1cda042c0850106 0x2324402473d98ee) (w 0x1fd65cb8c228fdf 0x1bac54647f997e2 0x31c2411c79d1846 0x151425a48258376)) (q (w 0x159c4f2483588fa 0x215e1a48bde90a7 0x1722450c827123d 0x244a456c913109e) (w 0x1cf448d49219686 0x664131823e8e7b 0x24de57c830a926b 0x19aa4aac2dd0eb5))) (q (q (w 0x6c02049698e0a 0x18f4570496b8032 0x263602484d492db 0x268629b81691581) (w 0xa445c388cd0e71 0x2b8637586c10536 0x4ec5708ae51341 0x1e2c3cf826f0912)) (q (w 0x2c843258b910f12 0x23ac6438b4d1672 0x18d436088ef11da 0x1cda57cc03d0dd6) (w 0x1bac3608af9097a 0x192a25ec4a3135e 0x24a46438c770976 0x1b0425e879d124e)))) (q (q (q (w 0x6fa25dc6eb0c6a 0x212441482c51596 0xa3c09d8ae50ff6 0x1ce413781970a16) (w 0x1f0c3c4878b010a 0x2c843258b91170e 0x321c02e8b4d18ee 0x1b0449389251252)) (q (w 0x12a225ec6eb0c6a 0x1f0e29b84690c22 0x232448d86290f11 0x1f8c44887c30c96) (w 0x18d436080850e6e 0xf43cf8ae102d2 0x12f43ce85370976 0xd8419340858dd6))) (q (q (w 0x22142c280468f87 0x165c25445858a16 0x1e242348585111a 0x23b46438b4d0c96) (w 0x12ec29b808511de 0x12f43ce86350d82 0x18a439b40858dd6 0x19643f6805d11de)) (q (w 0x1bac25e879d010a 0x2202042c6c10c6a 0x25e225dc63b05da 0x74463c44bd8786) (w 0x18a60da8ada8b0b 0x178c0a8851500c9 0x1fbc32547ed8bba 0x23be28180469053)))))) (q (q (q (q (q (w 0xc224bcc423073d 0x21543268adb8ec6 0x1fbc4124ae1990e 0x2dcc47647ef8c6e) (w 0x2b82595cc2515f3 0x2d0e1de83470376 0xa5614a819d0479 0x2cd639b8b350ef1)) (q (w 0x102247ec3ad11f9 0x196c190831d02ca 0x230c1de8b230db2 0x18d461d8b3b03ae) (w 0x9e41d3440985d2 0x9e41f34b638742 0x2bbc42e4b85874e 0x2e1e2cf8a7095df))) (q (q (w 0x21725ddc8cf0cb5 0x15bc4034c0d9102 0x31c6643864a988f 0x11e425b4ce39232) (w 0x350608d85e09a33 0x2b0e25284a71585 0x1b7a6a1c67f09b1 0x30726a3c06100be)) (q (w 0x5c40c84c1d837a 0x36060ba842c9acf 0x244a6cdc5470bc1 0x1b040114da391ea) (w 0x375e33c84b49b83 0x3f407c816d0321 0x2b8443e843c82db 0x24426ecc1bb0586)))) (q (q (q (w 0x24643c549118586 0x24fe49f830a9bb7 0x377e31c863b0fa9 0x6ec462c8c50ef1) (w 0x378e1f9831c9bc3 0x1cfa6f2c2530d51 0xad26f6c2b70aa6 0x37ce0f58df185a6)) (q (w 0xb8a67fc40119fd 0x18f45a34df7854e 0x1a941d34b478dca 0x37ee31085da9bf3) (w 0x178a6fec9571169 0xe826fcc1211bf2 0x11ac2724c2d985a 0xe82700c5351bff))) (q (q (w 0x1e842e583e901fe 0x142c3c44e038c1a 0x381e3658d9f1c0b 0x101418f81670f41) (w 0x38260fb867082cf 0x1e0a705c1f70cd5 0x2eea706c7c90cfe 0x167c4a54bbb83ae)) (q (w 0x383e3b588e69297 0xc2c42a891917c1 0x38461de80b10be2 0x2f9e19983eb17cd) (w 0xc7a6d8c3bb1b61 0xba419983f1019e 0xfc612c83a4819f 0x30da709c3bd0879))))) (q (q (q (q (w 0x80c7094c378c2e 0x1fac184831d0407 0x249c4958855186a 0xef41f982e90666) (w 0x94c21283a69c2b 0x386615984309c2f 0x21ea70dc2a90d51 0x14dc32c47e58fca)) (q (w 0x387e12983a69c3b 0x1f4a710c6770cd5 0x17c46304e238e0e 0x239c3b58dfc9c4b) (w 0x4400a80131296 0x4e1dc8d768023 0x1e3200acb391769 0x15b4440494b8bda))) (q (q (w 0xa3c21e456d85ea 0x10643d74d778536 0x38a60b48bae9c4f 0xcba715c7c11c4d) (w 0xbbc4404e2d83f2 0x38c65a6887a9c5f 0x38ce16183bd1985 0x1ec271ac2af03f1)) (q (w 0xb9271bc7b50e82 0x5743d04e39854a 0x187c3da415d82b6 0x153c3534e3b8e3a) (w 0x12845b44e3d8bb6 0x39063a982329c7f 0x386a721c6f50f3d 0x8a70dc1f90562)))) (q (q (q (w 0xbac59d4e45810a 0x6f41884e478756 0x19dc5c043b98772 0x392e0b980dc9c93) (w 0x393636683bf0f15 0x1eba727c7b90f5d 0x1c6c6f24e518e2e 0x7860f08b249bcb)) (q (w 0x33ca592c59f11ed 0xd8c1964e5386d6 0x6d4176830c9cab 0x2304647807c9caf) (w 0x10c02082e905d6 0x103465c4e598022 0x6c456e4e5b86c6 0x196a0dcc1b90363))) (q (q (w 0x2b9272ec1d51b72 0x35f4560820904da 0x2c8447c81b09cbf 0x6c472e8e5e8363) (w 0x18a20dcc6350372 0x1e4a314c48d090e 0x24ec2b14793877a 0x1de247cc6e30dd6)) (q (w 0x32b619c82e9195a 0x23e272fc14b031d 0x9dc12b48f98022 0x398e31e88069cc3) (w 0x13ea732c1430249 0x17c46754e678a26 0x1e24683846d0be6 0x1022675cb4d1102)))))))) (q (q (q (q (q (q (q (w 0x4436b4409866a 0x2bae0088aea8daf 0x1802032c01100c9 0x4468646018022) (w 0x1b7600886dc9a1b 0x11249dc0111275 0x4402140458022 0x1d600880748087)) (q (w 0x1c2020c0110081 0x4402c40718022 0x33760088cdc80b3 0x1ca4c1c0111305) (w 0x4468e40738022 0x33860088ce09a3b 0x25aa6d6c0111b59 0x443f6496b8022))) (q (q (w 0x29d41ff8a2e8023 0x39a63728a068fdb 0xc72735c14d005d 0x1772736c2e90666) (w 0x2bec5f84d9b9b36 0x191c56d4e6f8ef2 0x39ce25780449ce3 0x39d601580290ca5)) (q (w 0x293451c8ca11449 0x5741498ac09943 0x23025b2c79f16ca 0x269400c80170036) (w 0x39de20d87ae934b 0x10743d84e798e46 0x39f60f5866a9cf7 0x2b6c3274e7f8cee)))) (q (q (q (w 0x34ca740cc8710aa 0x17442e481610262 0x17462ba8d8a8263 0x34ce291815100c9) (w 0x1f126c5c6471101 0x1c7c3da47c58522 0xf540324e83884a 0x9543564e8587a6)) (q (w 0xcac71a83289d0f 0x3a2635986989c6b 0x2f6e0dd8bdb122d 0x116a745c2df0ead) (w 0x6a409f81c9041e 0xc54193839f0742 0x72602f840d06b6 0x10340e4814115a1))) (q (q (w 0x12dc23e86a68393 0x135c68c84d8841f 0x193c3b1830c9d1b 0x3ec04f80e29d1f) (w 0x1bcc3d14e9181fa 0xbb46bc4e938806 0x3a5655681f69af3 0x2f7274bc3351675)) (q (w 0x2be43254e998be2 0x3a6e2ac848b0e6e 0x17c44768b4d18d9 0x48c2f04e9d9956) (w 0x3a86718843e9d3f 0x3a8e464891b1599 0x156a752c6c111d1 0x1b2c3c44ea7913e))))) (q (q (q (q (w 0x3aae35b864c9d53 0x193a756c1230749 0x8741944eaf95f6 0x9b421e421d865e) (w 0x3ace27c85da9d63 0x14b6296853b0e6d 0x1e7a29dc3ad0f15 0x246275ac6f30806)) (q (w 0x3ae65658eb79686 0x1a9a75dc1a9074d 0x17dc3c64ebd8d62 0x3b06174830a9d7f) (w 0x2db61f9833f16d9 0x2eca4d6c76b1359 0x6940e64ec38c1a 0x3092762c2330462))) (q (q (w 0x196a478c6e711e2 0xfcc31a81d716e2 0x3b261aa87789d8f 0x7cc765c1cf0355) (w 0x3b3e1fb87a09d9b 0x167c4d64ed18c2a 0x1e7a40bc8171362 0xba468249ad989e)) (q (w 0x18d45b9864a9363 0xa6c6624d059206 0x2f0a769c7010f3e 0x10645e74bc38e1a) (w 0x2fb65f681dc9dab 0x18ee31d81970c99 0x3b5e24585f11d49 0x136276cc2e90641)))) (q (q (q (w 0x104c3d74edb8d0a 0x1c1c76fc7c11dbb 0x110c14882c69dc3 0x1b042044ee3887e) (w 0xdcc06188d68813 0x3b9e00e80c69dcb 0x2f02774c1e5064d 0x9543544bc19192)) (q (w 0x3a6631a8e989dd7 0x1e2a776c3f31cd9 0x184c5cd4eef8766 0x3bce1d689109de3) (w 0x3bd605883370615 0x49277bc3b3127d 0x108c1934ef9803e 0x31061998c409df7))) (q (q (w 0xff46924efd877a 0x36b600c8dac9dff 0x2925bcc81716f1 0x7b45484f018172) (w 0x1da45114f0393e2 0x6449d4f05944a 0x3c1e40b80170036 0x3c1a725c0a31c95)) (q (w 0x6c4704bc5978a 0x3c2640b8019002e 0x29ac785c3471285 0x3c363b589e5145a) (w 0x6400b801b0ac5 0x14fc26c4f0f902e 0x69c7304f1189aa 0x37361548dcc9cc3)))))) (q (q (q (q (q (w 0x23ba0d0c2670341 0x1c5c338426788d6 0x268601e89a091df 0x305a73fc7111cfd) (w 0x153c66b4c178c7a 0x4e1a3801299af 0x391a708c3491c21 0x18dc7444e47868e)) (q (w 0x37861a78de09d13 0x1a6bec03b1af9 0xf456140078f32 0x18a601486289587) (w 0x3762789c79900d5 0x18d45ee4dd9868e 0x3c56100806a97bb 0x1c96392807b0e4d))) (q (q (w 0x1c9e40b814100c9 0x2ec260ec6bb1839 0xbf40034bb18d22 0x3c5617e8f14800f) (w 0x27326d6c8171b59 0xac46d64f179c22 0x3c6e02482309e33 0x2cea78ec0490465)) (q (w 0x279c1de86c1068e 0x2c1278fca4114f2 0x1a9c4c94f2182f2 0x146424e4f238d62) (w 0x22da792c4d509ae 0x205c00c801b002e 0x3ca65aa89169e4f 0x133a577caef15e5)))) (q (q (q (w 0xacc3944af38d0a 0x3cb63b58d549e57 0x1c7c3d74f2f8ed2 0x29ba799c4291e63) (w 0x5ec78c4f358b3e 0x3ce611a86ae9e6f 0xdac1d381a903f1 0x3cf60a683e69e77)) (q (w 0x3cfe40b82530db9 0x310a7a0c1e9064d 0x147c3024ddd9bba 0xf8c2f185db028a) (w 0x14f428880c49e87 0x51428d86049e8b 0x3d1e7a285e30bb6 0x12da7a4c24f073d))) (q (q (w 0x16b452b4f4b88fa 0x130426285249e9b 0x28247348a049e9f 0x3c367868a3e9cd3) (w 0x29ac7a8c6351d49 0x18d43254f5394ce 0x205c00b896a9eab 0x24be49789c69eaf)) (q (w 0x205c3d88f210f59 0x3d6e05181249eb3 0x28227aec6c11469 0x17c3024f5f8d82) (w 0x3d2e7a584ce9ec3 0x178c2ed81450249 0x3c363b58f0c9ec7 0x27727b2c1790859))))) (q (q (q (q (w 0x6ec4ef49239246 0x28444b984089ecf 0x28d44ef8a31134e 0x3da66d1878892e7) (w 0x17c43608f6b8ace 0x292451f8a410c6a 0xccc5fd4f6d948a 0x3dbe28a84fc97f7)) (q (w 0x27da247c76d091d 0x12d27b8c9f905e2 0x18dc5d64f7389f2 0x3dd60f881aa975b) (w 0x172414f85350e05 0x2ce442787a10f3a 0x3dde5a6853a8e07 0x14ec7bcc95d0ff9))) (q (q (w 0x3df637a8b1e9ef7 0x3dfe3f9883b0479 0x37c60d28df1039d 0x19ac334854b16f1) (w 0x18b409e4f8182fa 0x42c0558107076e 0x15ac3ec826109ca 0x26e4560883d112a)) (q (w 0x6641318555051a 0x193439b8739090e 0x1adc31b8ea517ea 0x31dc48c8c87123a) (w 0x2c5c5878913109e 0x17c45f1891b11b6 0x4f626d8b0e8157 0x19aa131cc4b17c5)))) (q (q (q (w 0x79c1174f8383ea 0x31d44ae853a9f0b 0x3e2611a869a9f0f 0x1e0a7c5c6731f01) (w 0x26c0864f8d8892 0x3e4613a82e09f1f 0x3e4e0bd817d0651 0x1c27cac06b13f1)) (q (w 0x1c27cbc11f1962 0x24945674f9981aa 0x207629e881c9f37 0x2927cec37f11ad) (w 0x1c4c3d64f9f82f2 0x3e8e41d87f29f43 0xefe1df82c10879 0x8a27d2c23b112d))) (q (q (w 0xd144fb4fa78092 0x3ea60248e90868b 0x281a7d5c6831e35 0x46c1d24fad8dea) (w 0x3ec60ba85dc9f5f 0x6b41444fb382fa 0x3d6e0b98f5a9f6b 0x19aa7dbc7230f69)) (q (w 0x13d412c4fb98cf6 0x11f427d4fbb8042 0x1f246794fbd8a8a 0x24a461f4cf386f6) (w 0xaac12b4c3f91a6 0x205c3838cdc9f7f 0x5c00d807c9f83 0x95a7e1c8170032))))))) (q (q (q (q (q (q (w 0x3f1635686a7055a 0x33127e3c5f90bc1 0x3f2e3d18fc99866 0xf227e6c2b103ed) (w 0x9ac21b81370ffe 0xc24186853902ca 0xc741908e5d0412 0x20e442c8cc50cba)) (q (w 0x230c4658b230db2 0x75c31a81bb0c9e 0x5f4687426b866a 0xe7c15687b48793) (w 0x5147ad4437884a 0x19b4790866a9073 0x2cb2687c8170656 0x133a596c8170036))) (q (q (w 0x17c45f14f218cf2 0x3a1640b8e849f9f 0x1b645fb87630641 0xfcc5244fd19646) (w 0x3c641974fd39546 0x1adc5ee4fd58f5e 0x187c3108c9a97bb 0x6c4204c9b902e)) (q (w 0xa0c0e64841902e 0x3aae31b8eaa9faf 0x3f6619380f1065d 0x205c2fe85f900c9) (w 0x64022866e9fb7 0x205c6d680170036 0x19be258866e9fbb 0x6f459082730611)))) (q (q (q (w 0x93408d80649fbf 0x3f8640b839f0742 0x2baa36bc8170dad 0x205c0324aeb902e) (w 0x2c1640b8b0480cb 0x12a01bc817006d 0x205c255404b902e 0x180640b86008957)) (q (w 0x1b72686c8171a19 0x205c00d46dd902e 0x5e40b80168037 0x337200cc8170031) (w 0x205c68e4cdd902e 0x338640b8ce09a3b 0x424b5c81712d5 0x205c6994011902e))) (q (q (w 0xab43848b2c902f 0x5a699c6a70d5a 0xe7a7f1c7090e16 0x9cc7584fe58492) (w 0x3f9e20683269d63 0x31927f4c365129d 0x3fae31b8bf30d6e 0xf661ec83d700c9)) (q (w 0x3fb61e783cd00c9 0x627f7c7230f5d 0x3fa4193425184a2 0x245c31a8b549fd3) (w 0x1bd43f38c0496ab 0x3fc62148fb68fcf 0x301e6038cbf0a75 0x342a7f9c1ed1da9))))) (q (q (q (q (w 0x241c6e64d0b87ae 0x2d9409a8d829feb 0x10fc5658be104da 0x21f448c89271c26) (w 0x13c40324135877a 0x9b62ee85db0236 0xf6e1ee83db00c9 0x2d963a887470511)) (q (w 0x327c3d787131ead 0x384e20e87ae9b07 0x1eb27fbc4230f69 0x10a41934ff98fa6) (w 0x14fc25a4ffb83ea 0x8bc13e82e49ffb 0x2d2c43d4fff8462 0x36ea5a5c3ad0cae))) (q (q (w 0x36ee41b83930bca 0x23da800c7d30f61 0x400e00d80170032 0xe7a661c2c31985) (w 0x13e47e24f899f12 0x5f41598018a00b 0x6c45850078a9e 0x343c65a5009802e)) (q (w 0x403620683a0a017 0x10fa807cf190cd9 0x13e43535011877a 0x38863868e20a027) (w 0x19ba80ac0d90659 0x10ac00d466f8e42 0x7a419750178852 0x406e1d98cfaa033)))) (q (q (q (w 0xe4a80ec7151c9d 0xecc777901f9142 0xf2413c8258a043 0x2caa811c177074e) (w 0xe1a595c8250d66 0xf8c269502581ae 0x102e43a840aa04f 0x1ed2814c1c70629)) (q (w 0x70c7c2502b8e2e 0x1c243858f569f0b 0x366c48285e0a05b 0xb7c33b8230a05f) (w 0x377631e8ddca063 0x196a804c0192011 0x233a819c1d50df2 0x18f432c869b1002))) (q (q (w 0x2b0281ac6b50dca 0x1de281bc3f907f6 0x40e66628b37966e 0xf96030806307c9) (w 0x40ee35986371051 0x40f60b980a301c5 0xe9a81fc2af0861 0x3372820c17902e6)) (q (w 0x1a9a821c06509e2 0xcac4d250458a46 0x1272823c3310672 0x2ac473750498ede) (w 0x412e4fb8a09140e 0x293454d834b1cdd 0x412c505504d9542 0x1e242f88a3ea097)))))) (q (q (q (q (q (w 0x264c5a6904f9596 0x414e8268aa4a0a3 0x187c2ed85490f59 0xba44314c939926) (w 0x176c274904890c7 0x415e2d889cca0ab 0x167c66f505994c6 0xf8c2ed4cdfa0b2)) (q (w 0x324c3b5861f20b3 0x324e010861f20aa 0x415653c8bf114ed 0x29c453487f914d5) (w 0x2aa43fc8a9aa0b7 0x167c53c505d9542 0x41864c98652a0bf 0x418e53c85a9153d))) (q (q (w 0x2ad454c8641154d 0x418c83088c31672 0x418455a8aa4a0c3 0x1a3c0f381ab035a) (w 0x2e5c32550618d0e 0x113404380faa0c7 0xa240f981930892 0x2a9a832c01d0356)) (q (w 0x321c32946438c86 0x190c3d09067924e 0x19f44a79065035a 0x41964c9860707d2) (w 0x70414482190355 0x418483282198d12 0x125c032905d07d2 0x176c3039061099a)))) (q (q (q (w 0x1ec1f484811d0e 0x1dbc08d839d1926 0x41865578d9b0732 0x2824832c6371bc1) (w 0x41a654b89ef153e 0x112422681f31d21 0x1e414481ab0326 0x694338506b80f6)) (q (w 0x86433e894f20d6 0x46c03284cd0a92 0x151401084e90932 0x366c1ce839920c2) (w 0x3a1c39285508433 0x417e82f8a6a8e4b 0x208c5c3cb8714fd 0x414482f892520c3))) (q (q (w 0x2a6c3f38a92a0d7 0x1da4247906b1552 0x6ac0e881fd081a 0x73a835c07b0c0e) (w 0x17841ce906b0eda 0x2e5c60a506b9d0e 0x29f454d86b30c96 0x1c92836caa11552)) (q (w 0x12fc33c868520d6 0xf8c24d80630a32 0x8646498021093a 0x2a3c2518a5a8e4b) (w 0x2a4c61f8b1a9927 0x30fe5548a7d1536 0x41ae551861114f1 0x214837c61114e9))))) (q (q (q (q (w 0x36be6d78aa8a0e3 0x289450682e904d5 0x26544dd8a9313e6 0x29e46498f7c84d7) (w 0x264c5518a8f152e 0x2f3457c8caa9927 0x2be65308a9d152a 0x2be4411d0631045)) (q (w 0x3df664c89931926 0x30fe52f8c3f1541 0x75c3f350639efa 0x8643b58724a0e7) (w 0x325c6f08a0e8433 0x1d6a392caa713ea 0x41de17090758f9a 0x126a392c7251551))) (q (q (w 0x8640108aaf0cfe 0x41ee07a894ea0f3 0x104c0c8907d8b26 0x133400e842301c6) (w 0x8456984e90932 0x41fe6cd811b00f2 0x1de26d4cda91531 0x32646948eaf9d5e)) (q (w 0x390c5cb8bb0a103 0x420e54c8a91154a 0x42160d5832520f5 0x1f340c8875b04fa) (w 0x421e03d80790862 0xa240d690812105 0x164c843840d05ba 0xfa424086430ee6)))) (q (q (q (w 0x3782840c0650ede 0x326475750898d6e 0x326439290831a5e 0x19d434190809d5f) (w 0x152429e8499099a 0x842ed84e909ee 0xe6483f811b073a 0x420610c90791b36)) (q (w 0x29ec7558b9716f9 0x421a845ca99154a 0x18c24c84cd0b26 0x1dbc03d802120ee) (w 0x112c224875aa10f 0x423607c894e8893 0x6ac0fe8675009a 0x1dcc69541fd8b26))) (q (q (w 0x2dbc0fe81ad2116 0x21c22487a1124e 0x741f49087081a 0x181c08d839d00f6) (w 0x41fc32185410a9e 0x42042a38e870432 0x7f683c8d9b0ede 0x1a0c33b8ab52105)) (q (w 0x151c743864303fa 0xfa4240907f2102 0x7f683c876f0432 0x2ec450381bb13d9) (w 0x41fe64c82198c9e 0x249c3d05081990e 0x3f444615081a102 0x2ec40eb80cb0682)))))))))) (q (q (q (q (q (w 0x2a5451389d90946 0x27d454e8aa914fe 0x1dac0fe434194c2 0x4942f041fda0f2) (w 0x12741f180611fa3 0x7f403c8021003a 0x28bc2b38a2ca0f3 0x422e20c8ff8a10f)) (q (w 0x423e534863d14cd 0x4246535856714f1 0x31a849c63d0cb5 0x51e07c80fb028e) (w 0x2c6e58d88cd1955 0x2a6a84ac0210931 0x38c83d4bf197e2 0x426600e8c1f212f))) (q (q (w 0x41fa84dc2eb174d 0x4214216509d96e6 0x96c34187c1039e 0x427e4c9864aa10b) (w 0x2fc684f8bf11541 0x235c4a7509f96e6 0x42143e986890896 0x1dcc3b587ad2132)) (q (w 0x4fc3b79095099a 0x1524092805f0282 0x176c6cd84e90a8a 0x1e400e861f15aa) (w 0x421683c81fd00f6 0x126403081251b35 0x1e40fe8021003a 0x42660358a36a12b)))) (q (q (q (w 0x2ad452e85a714f5 0x428e0358a38a143 0x28d20a0c1410249 0x28ec51890a5810a) (w 0x42a685190a780d6 0x28ca766c67d1d99 0x1c51c89df2112 0x235c06e832aa157)) (q (w 0x420c85581e506c6 0x3b3464c801d0c86 0x96c3b9876b1a96 0x50402f813f0ede) (w 0x741f48d9b024a 0x1e403d8433085e 0x1a9c80385da9d9b 0x421484a8ecd09ee))) (q (q (w 0x7f624081fd20f2 0x3b3621584290031 0x177a7e8c01d1fa1 0x3f4483cc17d02ea) (w 0x293c7648aa69fa3 0x2ce448487a113ea 0x181c32788c31192 0x420c55350859932)) (q (w 0x2ce43d0852ea107 0x4256303864f1186 0xb0c37283ad18a1 0x28ec54e8a4f1546) (w 0x42b64fa8aa9152a 0x3f425c9cb930f41 0x8424e83e300c2 0xacc15586a89fa3))))) (q (q (q (q (w 0x41ac375906ea15f 0x28da858c7a10f3e 0x25b2859c06b1a56 0x2f340eb88c31646) (w 0x2a5454e8aa3144e 0x421285ac9f51552 0x2ba61f48e8715d2 0x2a8c513833f1cdd)) (q (w 0x4252842ca9d149e 0x1de41988229035a 0x42143d0892716de 0xfa48418ae90d06) (w 0x2ba67438c990c0e 0x2a9a84ac3990bc1 0xe643cb5085a10a 0x73c34185e10fa2))) (q (q (w 0x2de457487710356 0xa94212840f049e 0x1f460be8019083e 0x264c54d86b31541) (w 0x249c6438bf095d3 0x42d485bc7a117e3 0x42ee30390b99932 0x19fc85d87711d95)) (q (w 0x107c67787d10d0a 0x645bc824f084a 0x12fc2ed817d200e 0x126c0318e87099a) (w 0xfa4240849d07c6 0x1f467e881fd0042 0x3f4621284270031 0xabc803c24f0355)))) (q (q (w 0x42fe3b5894ea17b 0x38c24c84cd01ea 0x4940a0813f00c2 0x1f44010801d205e) (w 0x42bc0fe8ecd00ee 0x19dc3b981cea183 0x2a6c3fc8aa0a187 0x184092902ea18b)) (w 0x1dc010801d0932 0x218f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,92367500042293),(7,15089733908562725355524),(8,999919526484476058),(9,11363487112521276825641),(10,1860056470931382327),(11,113261375897747),(12,113261375938718),(13,113262785314974),(17,1080970574069645424),(18,145140366901257),(22,106663500726409),(23,810733705035423890),(24,12080996517),(25,121510263562434),(26,106663500726279),(27,13423018121),(31,106663500726289),(32,106663500767378),(33,106663836401810),(34,109414427410578),(35,11953868503918762827842),(37,11275534473),(38,13423149193),(39,131954281685163),(41,92367500337192),(43,15089778950057228369924),(44,8781708647608557986005),(45,7600896321918478827667),(46,3449191),(50,13691617436),(53,139650057699387),(55,14942214005766452543494),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,873800593164091450),(63,1333096279584350225),(66,69827377897575),(67,122607761547410),(68,105563922088088),(69,873790697559441448),(70,130306155331784),(85,2535581008154745324392071835992068),(90,10182981046451145187346),(98,131955422773452),(99,954862087519248530),(103,11437373174605322559519),(104,1582161660512826952449269436645382),(105,10256777031044749778965),(110,86871620378770),(111,954869236425367636),(112,122607761555607),(113,100066162565266),(115,115757045584086491657052185),(131,12765570287405265018909),(149,14056689230934203318292),(152,3858156880637391879129872562009310750438457350),(154,69787045954232404243156014271750520836),(158,1630414673927848043),(160,837756402512601234),(163,64079857652126527008161928),(171,828746454143139861),(174,210015244001311),(179,115463853326510728799469599),(182,7084378472408079827080),(195,116556621914198),(199,88521290514584),(200,105563922088092),(201,1080969475564880040),(208,1342132618984276011),(209,126034132481866612198375459),(216,484580037162635844347011856612615077806084),(220,2194800032385321308686015562851482927395126465505192361988),(223,10773132750418941878306),(228,7121289991998452179101),(229,98967322140834),(230,98967590576290),(231,98967590600869),(238,10846928735012546469922),(239,10847144907794660253730),(240,4612100382032457539620),(251,819750800968704162),(252,1035923583082487970),(253,1035927981128999074),(254,584378126589245836465085604003),(255,1035927981531652258),(257,6490680577825688097965428208623653),(261,1116998264529788969),(263,8781713157805858996423),(268,881484038617951225741583335492),(270,1049443179064270998),(283,13624737989),(296,1058459173606678686),(304,1342104578082299938),(305,4686036005155968368732),(307,1459212463790161989),(309,623991299749885082857206480954),(310,8670969634721742938284),(330,1342104577746755623),(348,1878059875398467634),(351,1612349146650714147),(354,11215908654132681343016),(355,11216124826914795126824),(356,11216124835161333678124),(357,11216124835161333661736),(368,864788446912544936),(369,1080961229026328744),(370,1080969475564880044),(371,114912791199944),(381,118779101842672837326028818),(396,1058467972988494031),(416,42208100612816658185345895686741147716),(418,6715425557287482589209),(428,927840490963058740),(450,74961259993875254596665493),(455,15532428756830967447572),(471,4612100385331193749545),(472,11363577187812761837597),(474,1711436585461309485),(476,11363487114170745593876),(479,96718677764131257546375213),(484,122608164495519),(492,139101912670395),(493,112163139592373),(495,923343489412317364),(496,1135012671898730676),(497,14228742341),(498,1135019818724311220),(504,70729097265496320885670042),(511,93695551328668561455898665),(516,2535581006037317224051904484605958),(517,122106156644342787438133278),(539,1148539963388158127),(547,1157531219791372454),(548,72846562344924367744917689),(559,77378373754336014710841499),(570,12027736557651680100423),(583,2039860),(588,112163609419970),(589,116561655931074),(590,116561924366530),(591,116561924391109),(596,12027664488512367419458),(597,1148549312122773662),(602,113263121064130),(603,126457663250626),(605,229253677752355),(606,208915598319661),(623,1657386792661917765),(644,9298082356639026282652),(662,1657386792527847503),(663,139652204839033),(669,1711436585125814331),(685,12396716465226540220488),(689,1035934577795940454),(690,106115154305177),(693,14499523693536048365572),(694,1878054926387961875),(700,120960977551519),(703,83418980899165915859558418),(706,101167351193639),(707,563016477834649641),(717,8458651263486426340319734364782633),(733,116560313131060),(744,14647124667723489001476),(757,128106796474565),(768,139103053766828),(788,210470662604424519479910858758),(792,1715923141249335328),(797,195720317820963),(800,1720444884228071486),(801,17047683198),(811,96718677547956825963823129),(823,9408884439712907468966),(841,227056332455986),(843,208915598811221),(862,136347965653087),(863,517250301749835605489713145393023891324932),(868,208915598368797),(875,139104127639708),(876,3383607),(877,138554573168874),(878,1071985916682657962),(897,4605276765550311644441555680910001317462802438),(914,628949711434247903126825713762),(915,112161730027669),(921,1603343596932210761),(926,1715933587817988176),(947,235302065684530),(969,14020088505352482988085),(993,1121500773102297254),(994,1720444884227596335),(1000,584378126589245839213864673443),(1002,14351864145614343290884),(1003,117570471166459236979884036),(1004,14499438098204019703812),(1005,1769969080590188548),(1006,14647012050793696116740),(1007,14794586003383372529668),(1008,14794631044877875544068),(1009,15089787958356128956422),(1010,1445724206037213237),(1011,572015983461122086),(1012,3481897),(1013,3547457),(1014,767592344454139750691528695849),(1015,4169446090902021226537),(1016,3252489),(1017,14315015698961427202052),(1018,1607854893543809118),(1019,14610163604140780027908),(1020,572019282264440900),(1021,14942204997467551956996),(1022,1720444882952659003),(1023,14351918195407746891782),(1024,3416427),(1025,14610172612439680614406),(1026,233103042428978),(1027,231453774987314),(1028,210015244394575),(1030,3219733),(1031,3252501),(1034,3252503),(1035,130306960498860),(1036,3186971),(1037,3219739),(1038,14027415752),(1040,3514715),(1041,579425456306167770690660057156),(1042,1603343596931948585),(1043,3547451),(1044,486442641329258546),(1045,3350821),(1046,3186983),(1047,3390116208365884777714713142341984926472372248),(1048,3252519),(1050,13624737991),(1051,1711436584052072507),(1052,121508518387863),(1053,3186987),(1054,3219755),(1056,9150512897751291936888),(1058,3350827),(1063,3383643),(1065,954855485818429480),(1066,3449141),(1067,93090424349585941761245209),(1068,3547445),(1069,2629943),(1071,9445818463007429746864),(1072,2941239),(1073,36573806351875683616464937),(1074,3383611),(1075,3416379),(1077,3416411),(1078,1711436585461309493),(1079,9298154425228381888692),(1081,210564866211900),(1083,873797294629208116),(1084,12885499968),(1087,1720444882751332411),(1088,229254751731762),(1090,3219781),(1091,14228717652),(1092,9445818460807802511536),(1095,3252551),(1097,3187019),(1098,3219787),(1099,12212041833064035303428),(1100,3318091),(1104,3121467),(1105,3219821),(1106,900826588974825544),(1107,3449173),(1109,3449175),(1110,14056842373115293614154),(1111,1053948976305422442),(1112,1144020968852832382),(1114,1116999371088609400),(1115,1135013769598091388),(1119,3514721),(1120,873798394140835894),(1122,544994935116857380),(1123,11806208975238779543577),(1124,3481957),(1126,3023207),(1128,2072788),(1129,3481959),(1130,20771418766623103065175181218470658098),(1131,7416419872882147139732),(1133,3481963),(1136,873803891698974784),(1138,2515296122368746694291070814126084),(1139,954869784503271508),(1140,563009333626634308),(1143,1148547113099509926),(1144,38387564223372722646269993),(1145,9187383865151929393302),(1146,227055728476210),(1147,106663500726358),(1148,7158066364011812626543),(1149,11474167581912007639088),(1150,37783101291024319775170601),(1151,11806208974138462511129),(1154,128656686538949),(1155,130857655943341),(1159,1058466322244468931),(1160,96718234826097957422948393),(1162,116560313409685),(1163,1387144423317872681),(1168,209465488818238),(1169,762626076966171254961583095862),(1174,11363757331797856657449),(1175,116561118691392),(1177,9298240007917838893258),(1178,1342130966160039973),(1179,13909115278344526905364),(1181,1071983717927633042),(1182,923340188796805266),(1183,37782916629923850497703956),(1185,4612194957624632320041),(1187,16644472884),(1189,1711436583985127484),(1191,2031768),(1193,76171182144862936817508547),(1194,77380144857966262831554733),(1195,106663500726393),(1197,138551887888469),(1198,3137917),(1199,1245305),(1201,1071986469458288813),(1202,8855509141296394911912),(1204,1085496718383702182),(1205,927837191354376338),(1206,1612350796187099174),(1208,7859249834636969795720),(1209,594280738954618916048625680437),(1210,7859249836836194402440),(1211,16644636824),(1212,1148521271623344298),(1213,122605748281490),(1215,1157557611157856458),(1217,1144036913919049874),(1219,139652943691951),(1221,1144046262788341983),(1222,8560194582591139291289),(1223,1720444882952609847),(1225,131957099831405),(1227,195720318378052),(1229,107603031895715890569510980),(1232,14462675234789779685392),(1234,927841590474686518),(1238,4686036005154961473596),(1240,11437373172956055117849),(1244,279798931323641768027426439172),(1281,119858847801396),(1365,16644735096),(1366,855787295844130979),(1367,2031828),(1368,864790092622274615),(1369,864791196093849657),(1370,1638521),(1371,7084369445960928378933),(1372,6752269527285920612488),(1373,1071986469458452675),(1374,3121509),(1375,207266331328604),(1376,14462598659850004201478),(1377,2089303612203088261587729672962052),(1378,2089281327771555914135819929124868),(1379,986402131136774339),(1380,986402131338100931),(1381,1711436585125814325),(1382,1711436585461358645),(1383,1720444884026351671),(1384,869299194237984922),(1385,1148538865957069002),(1386,1148547112361484495),(1387,36573806351877332951031849),(1388,66498779238544706291056787),(1389,11363640238757300838436),(1390,1541626551262151142884897198227460),(1391,1062978719374139562),(1392,15532644931812305838116),(1393,1541621601013594069809542570573828),(1394,14499483139698522718212),(1395,1582216129875072045039775274549252),(1396,138554573144173),(1397,1071985916615409820),(1398,77380144830941916288123055),(1399,1764723158218520291320311362822164),(1400,1062978720179642575),(1401,9187415407944057520297),(1402,207265190395972),(1403,999920078253678739),(1404,628944270603823698564965343300),(1405,3088741),(1406,1148557009375576286),(1407,1067474072664383642),(1408,1630363545428901930),(1409,1148554810352320734),(1410,131404995747998),(1411,10805797016),(1412,3383659),(1413,3121515),(1414,4612181473215237333045),(1415,1630371791967707210),(1416,1085496718316355754),(1417,1153058407294771353),(1418,1121523314097201315),(1419,1630365194897940522),(1420,1071985917487964323),(1421,4612194984016065781833),(1422,2711877),(1423,495455339551440964),(1424,195720318345252),(1425,3383655),(1426,106663500726357),(1427,1121523314298765478),(1428,4685954936513512489010),(1429,4169459615445604016169),(1430,7600842277073078861864),(1431,195719982514212),(1432,207264854605860),(1433,208915598630972),(1434,4464621033075992297528),(1435,24093073464),(1436,3383679),(1437,32644797429120939409686569),(1438,169881123717156),(1439,4464364296557258113044),(1440,1058467972921188506),(1441,15532721519394854182953),(1442,70730351788226115544826010),(1443,34156102471260893316792361),(1444,1400655222199984169),(1445,37782289463146641447387161),(1446,3416445),(1447,3121529),(1448,1153061708514517182),(1449,1058467972921286810),(1450,31132865413871204544430121),(1451,1724940787072729136),(1452,77380144655278989221634208),(1453,227057674731582),(1454,1720444884227965007),(1455,4685896368825286697001),(1456,1603350194404778020),(1457,104466155413658),(1458,77682376290325531360313508),(1459,563016480049299512),(1460,544992184458739750),(1461,25703686200),(1462,572023680512041015),(1463,3449209),(1464,197370860912702),(1465,3416421),(1466,572023680512278584),(1467,3416373),(1468,113262516822174),(1469,1153061707843354831),(1470,210015244443710),(1471,1148521271623344282),(1472,1071984270166646953),(1473,869297544769233046),(1474,623979815249787191905165213850),(1475,17047388286),(1476,196819494158374),(1477,196819964190790),(1478,563012082405703716),(1479,3121461),(1480,23891599365),(1481,4685914399167318835236),(1482,37782326334113491792052260),(1483,3137893),(1484,196271349153854),(1485,1720444883556876367),(1486,986392784549527699),(1487,208915598811228),(1488,98959737905157),(1489,1148554810352296158),(1490,1558296054712688666),(1491,94905288805022433649508378),(1492,210019539738711),(1493,13208364209366475923529),(1494,195721459228740),(1495,1582186424452580546205703156662278),(1496,1603407919570575428),(1497,1720444882952658999),(1498,1720444882482896951),(1499,230905831325788),(1500,210022760964190),(1501,15348186521916783648809),(1502,1720444884026400823),(1503,1720444882482847799),(1504,23958855736),(1505,1148550411634417830),(1506,8781695141206379839646),(1507,1153061707239137463),(1508,77380661380308926490812592),(1509,9445818460806728736944),(1510,13135225823437870047300),(1511,869299193969451174),(1512,1071984270166581411),(1513,1085495069048692899),(1514,70126220762173494508462216),(1515,70126220802705891154796680),(1516,1117025214779031651),(1517,3984938108422833217577),(1518,4612167960218540089417),(1519,93090424327065744601137177),(1520,1711436584052072501),(1521,208915598762076),(1522,1071983718397690025),(1523,11806208973589176557600),(1524,1711436585058705461),(1525,11437260579666835972118),(1526,1338772745269375909803418336673796),(1527,1603343596932317252),(1528,14131340999524713513028),(1529,208915598762044),(1530,195720251088973),(1531,13208332681418425950249),(1532,208915598770261),(1533,93694149362605961423241238),(1534,767549120891854861372280422425),(1535,117571246064808974679588868),(1536,1603340847549096009),(1537,77378373745326066475860128),(1538,1612358492768493606),(1539,37783101313546716361220144),(1540,1657386792662171721),(1541,1607853793696514108),(1542,170980635459634),(1543,196271215042620),(1544,210015244632151),(1545,1004404981955256466),(1546,1720444884228071511),(1547,1612358492768493638),(1548,486442641329111076),(1549,210563725279268),(1550,195720250826797),(1551,1071983718196240547),(1552,140754602934383),(1553,1720444884228071518),(1554,13577312605488510672937),(1555,936859236566106183),(1556,1603338096756564009),(1557,11363464596172608708628),(1558,14020381282763132608604),(1559,1860040527677153333),(1560,94903075195733588503314458),(1561,3137895),(1562,3449143),(1563,314464276250909056229360156710),(1564,13208364209366475661353),(1565,1603340847884443689),(1566,195728975347780),(1567,76776087785534671073902716),(1568,11363487116369903132708),(1569,1612350796187099206),(1570,11363464596172608782377),(1571,1896069325300359218),(1572,563016481123303480),(1573,209465488818270),(1574,4686036005156035477596),(1575,210564866080828),(1576,563012083210747952),(1577,109411956125732189210689610),(1578,206716306726965),(1579,37782326334113491792052265),(1580,1724947382934183989),(1581,563016481458847800),(1582,4612194985665668808784),(1583,1053937981860438183),(1584,1711436584052023349),(1585,1603350194404778052),(1586,14056914439506498437162),(1587,139104865722587),(1588,1148550411903025342),(1589,70730351788226115544768659),(1590,1711436585461702748),(1591,1148557008100139191),(1592,231454446207044),(1593,1612349146651091017),(1594,1720444884026400827),(1595,3481969),(1596,101167352037439),(1597,1071984270166532259),(1598,208915598770267),(1599,129758144053359),(1600,70730351788226115544473747),(1601,37782326356634788598030358),(1602,631421359313030172756741046430),(1603,3449189),(1604,1153061708111864030),(1605,1148557009912447198),(1606,7416419872882147139734),(1607,1148520721598955670),(1608,11363464597822077575204),(1609,628946084140262221769155149892),(1610,77078319276470424458477755),(1611,1144042956669296749),(1612,15705358435),(1613,9408956492909703970936),(1614,102266795630643),(1615,1153061708514156719),(1616,6288170956947120013103123057229862),(1617,11437274092114985426982),(1618,864791192536604731),(1619,8633941019887496151101),(1620,1053962167961600093),(1621,13577366650333239763017),(1622,544968543952085028),(1623,1720444882482815007),(1624,1040435979809480854),(1625,14094177263506634424379),(1626,1040437629546848425),(1627,126458804101314),(1628,1040435979876753577),(1629,14228717655),(1630,881511234947454604767563907076),(1631,3121521),(1632,4612194985665668710460),(1633,37783101322573157069455401),(1634,196819964190758),(1635,981901272838471763),(1636,1080980467190964308),(1637,9445602264933326102577),(1638,12986931216839401283609),(1639,122609439637699),(1640,1085498367583789254),(1641,1058450378654703779),(1642,1720444883825385566),(1643,1058468521871622306),(1644,128107333361833),(1645,140202632265839),(1646,1085498367852232860),(1647,1736856),(1648,8892402629444485013660),(1649,209464213651524),(1650,1058450378654703791),(1651,11437233557518980358191),(1652,3252549),(1653,567611759402302391572713949965457681416196),(1654,1711436585461702747),(1655,1071983718196175011),(1656,4686036006805235810396),(1657,136905372475561),(1658,77379480572492335677833375),(1659,119860995530845),(1660,116561655308372),(1661,1711436585461702716),(1662,131403384914083),(1663,210015244214303),(1664,210015244181535),(1665,11437481256048577101871),(1666,207265190436932),(1667,208915598319645),(1668,1067481766225600674),(1669,1139539911093215405),(1670,132507057873052),(1671,8560329686730864517286),(1672,11437553315291949621270),(1673,1053942376752324662),(1674,71939757236704607144108230),(1675,819747501359702073),(1676,126457663250629),(1677,11275280424),(1678,1071985916682657955),(1679,1044957722989633672),(1680,1117012562744901725),(1681,8781713157803979694253),(1682,11437260581316170539046),(1683,17047437407),(1684,819754099503210553),(1685,1693453527530406009),(1686,1724978724921999481),(1687,864790095776915513),(1688,1603350193733214249),(1689,596758434229790089760484769832),(1690,15435849814),(1691,126458065084500),(1692,14630469717),(1693,210563054059570),(1694,38387010757986372278476850),(1695,16711123030),(1696,990912328102273181),(1697,9187564030580252770440),(1698,28317832031714857941190544562782150670487830790150),(1699,138554371817629),(1700,114859537981652103437107245),(1701,1474612),(1702,14228553780),(1703,12482945082),(1704,14228602938),(1705,16912449621),(1706,16913170556),(1707,130857723322411),(1708,1878054926186668085),(1709,1148549309102055482),(1710,1703910586891928834940339568640004),(1711,1703885825068828578298268649308164),(1712,21103076649220553042591711637287256068),(1713,16912449657),(1714,16913465468),(1715,122608432717980),(1716,114912656949447),(1717,228706942304350),(1718,116559507824680),(1719,3137857),(1720,38386604799001366425411609),(1721,12212086874558538317828),(1722,13208440772759499759657),(1723,11806208974138999431207),(1724,11363446580124026429460),(1725,4686017989107923009592),(1726,2089281327771039405301756061679620),(1727,1878054926790713394),(1728,7084410014100092207259),(1729,77380661380285835404099735),(1730,13577375657532561645641),(1731,1693459025088544889),(1732,3969705527225974520862308460256260747385946116),(1733,1878060973500547109),(1734,14295203926),(1735,116556756148308),(1736,881506398395621404264207106084),(1737,11363739317399145783337),(1738,139654620758101),(1739,3137851),(1740,1085496718383702214),(1741,120960977592474),(1742,128657827389637),(1743,1603340845535633449),(1744,1697916437710413865),(1745,209463542431794),(1746,13355938164155175510058),(1747,202317723713613),(1748,9150639029325103300719),(1749,1270064574820999191),(1750,113261375971486),(1751,139654889177183),(1752,93090424349583742737989661),(1753,1896069325031907378),(1754,1071986469458256035),(1755,12885598272),(1756,10920972421984172711972),(1757,63144699026110621330755484294800957490),(1758,777493448171761139395330531378),(1759,544968544220520489),(1760,8855310942778535420013),(1761,136355146301539),(1762,136900472635432),(1763,9371810780636921716795),(1764,139646433140819),(1765,991249),(1766,102266125508775),(1767,98966247743540),(1768,8855491096657959706676),(1769,209465488687166),(1770,98966449619093),(1771,9187528014427953094850),(1772,34156139193601260115107881),(1773,230905831325756),(1774,4169446102448839639090),(1775,1751954682080706564),(1776,544994935116832809),(1777,93696436785893249061896230),(1778,1062978720179380399),(1779,855785096552505507),(1780,130857723322443),(1781,1071983718196240559),(1782,1657439573716639852),(1783,2072824),(1784,4827691387954879765471482304831651),(1785,71939609532131683140452521),(1786,11806208975238712434713),(1787,1080995314088116392),(1788,72241988691608263229661343),(1789,1148538865957027999),(1790,136352462291090),(1791,12175256455500821782597),(1792,12175351037690066329669),(1793,945890769034245210116815806546),(1794,1711436585125912645),(1795,14021128846211247677481),(1796,71939609554645283163668642),(1797,71939646596752218285998242),(1798,1121528811856863416),(1799,1121502970715979860),(1800,4612068860133399478297),(1801,1153061708312879263),(1802,115759333264081156944863273),(1803,1148547110146531482),(1804,9372022455321329320094),(1805,8707921675158453280930),(1806,13208364209366475989071),(1807,1058450378587496602),(1808,1148550411634155686),(1809,77682892884760977926348992),(1810,1711436583582261301),(1811,1153061708312879287),(1812,1927022050338174874423695622930438),(1813,1148550412104114359),(1814,69520245214843587771252886),(1815,1878054926186618899),(1816,3121473),(1817,37783101322573157069398057),(1818,8486331036854419472534),(1819,1148550411768807614),(1820,1080969476504428716),(1821,1148547112294277310),(1822,8707921669664318021834),(1823,896282853212880934),(1824,636374026533547846395690778760),(1825,1720444883825385534),(1826,72542707243241762295095399),(1827,3984960626420970070057),(1828,1085498367583641769),(1829,10403119255),(1830,208915598417965),(1831,1148557009375576254),(1832,1153061708111863998),(1833,1153058409979240617),(1834,7121298996997744017558),(1835,1387139475112747028),(1836,9408713264989821378611),(1837,1040437629345521833),(1838,886454532439454422123831173156),(1839,121506840690840),(1840,102266259726501),(1841,1896074273907949618),(1842,851282594758877330),(1843,981897982089142466),(1844,8855491124149307170868),(1845,851279295821291666),(1846,11437274093764252966950),(1847,544997684500004920),(1848,11363685296194319745077),(1849,1040442028197167250),(1850,23891640325),(1851,1153061708312879279),(1852,1153061707843117231),(1853,1153061707239137439),(1854,1071984270166581417),(1855,132506654728361),(1856,15532464787827211018276),(1857,1148547112495440047),(1858,112162871140533),(1859,1062978718233223331),(1860,1630365194897940554),(1861,77380144857966264442167465),(1862,8560325192478562525320),(1863,107605761446326966176481300),(1864,6789221562228831101064),(1865,14093884491595489140783),(1866,57430913249739798144680103),(1867,32644797429120389653872681),(1868,563009333962121289),(1869,4169459615997574684745),(1870,4612194984016065765449),(1871,990912328102273171),(1872,14056711752231344865312),(1873,1607853794031837237),(1874,563012082405703748),(1875,14462751801482010001480),(1876,208915598639181),(1877,195721459228708),(1878,986391685037899923),(1879,345768760504157710893103882486424923521060),(1880,11806407135271785529389),(1881,1058467972988494019),(1882,1720444884227645487),(1883,14056981993498090053673),(1884,563009331411722281),(1885,855786744746107034),(1886,130857655943277),(1887,1711436583582269469),(1888,11363464596172743024660),(1889,1720444882751332407),(1890,70124486750212318741995656),(1891,4685968447310448222249),(1892,206716306726953),(1893,6641602579141110317219),(1894,1148531167496429731),(1895,1720444882952658975),(1896,210015244263455),(1897,1720571878760570927),(1898,1148524020133863590),(1899,563012082405646409),(1900,11437233557519181594646),(1901,9187415407943923081352),(1902,1153061708312879291),(1903,1148550412104114363),(1904,1148550411902787771),(1905,6491123774564741343056225133461536),(1906,7859218298442515480729),(1907,954862087989067925),(1908,855785096552456355),(1909,1071986469458370723),(1910,11437553318590417379366),(1911,1711436585125765173),(1912,210015244574799),(1913,96718677764131257345040425),(1914,93090424327065194845323289),(1915,37782916625420250870333460),(1916,878304192523108507),(1917,1148520721666203814),(1918,11363757335096324431908),(1919,11437553315291949621286),(1920,959351393294139539),(1921,9150409311109021220904),(1922,100063880609846),(1923,1071983718733037726),(1924,927847088032825408),(1925,4612194960923368529961),(1926,616566682197683740852770996277),(1927,1035941175671111782),(1928,1044948926493917320),(1929,98967321829435),(1930,139641936584745),(1931,45943793218730637587292210),(1932,131405465313438),(1933,70125113957525223174881433),(1934,70125113957525223174865049),(1935,594269253494993049502416805938),(1936,9187518994583979081924),(1937,1080994766009639021),(1938,8560244123836442230920),(1939,1135020367473262716),(1940,29621708139352918076047401),(1941,8855513644349823500479),(1942,16913473660),(1943,2039932),(1944,1153061708111528111),(1945,1153061708111470767),(1946,138552693194839),(1947,1076482920313839767),(1948,130857655943211),(1949,5050889501158213557734320394002586),(1950,9298023808193998979221),(1951,1071985916682657967),(1952,855785096552505513),(1953,1135029166586626245),(1954,16107839691),(1955,9298239999120672194769),(1956,855787295844196515),(1957,70126183976784384342171844),(1958,126457259802709),(1959,71334740848004541286244489),(1960,563012082741248068),(1961,72544035633983503530098756),(1962,195720318345284),(1963,113261375897751),(1964,1153061707239186583),(1965,102265051635863),(1966,1080966173539803194),(1967,1080962875004919860),(1968,1135028616360984749),(1969,8191340768108593004690),(1970,7084410014100092207255),(1971,837761893560393765),(1972,4612172461069388365874),(1973,37782916801080429829070898),(1974,72544035634020339384057906),(1975,1053963822665654466),(1976,837769598329061427),(1977,8670956116225205797063),(1978,1040427732599865507),(1979,1878069771338522683),(1980,1715941283325288507),(1981,4686036004055584088123),(1982,628946084140262221769155002436),(1983,1541606744826354489052078899593220),(1984,1071984270166974655),(1985,1071984270166646959),(1986,70126220762172394527023240),(1987,4686036005156035239995),(1988,896326019355865019238262333538),(1989,9187564047074940674239),(1990,9445854489602808078513),(1991,10404224894390134603803),(1992,864788446912536744),(1993,122607896027295),(1994,1144016572014460980),(1995,571994493996662073095202496662),(1996,873787398823288983),(1997,1873567271356948535),(1998,9187383865151929393300),(1999,860274950338150547),(2000,1153061708514443471),(2001,11031495253841127014404),(2002,819548647207832387062027304964),(2003,60755311630180695435149465),(2004,60755311657202292796670105),(2005,72845197051658138817970329),(2006,8633886944255435137076),(2007,986391685037899933),(2008,999920078253711519),(2009,120960977461407),(2010,8707709976289488486437),(2011,1148544913472209071),(2012,1121527164602491046),(2013,7637866384454172639403),(2014,119860459299015),(2015,860289794953273506),(2016,1148550411902861468),(2017,927843789497942074),(2018,8707921659766498492578),(2019,986405430141468826),(2020,210563859537958),(2021,4685968447312394436646),(2022,1076460377775333538),(2023,208915598762069),(2024,1148531167496462499),(2025,9372026958915654115383),(2026,77380661222659848177696918),(2027,103915929772194),(2028,855784545655726233),(2029,121510733455532),(2030,8781695141206715383966),(2031,107605761603952953134563373),(2032,8670956115124821655739),(2033,1085498917607686291),(2034,855787295844180131),(2035,869297544769233062),(2036,1116998823212146854),(2037,563010433741979690),(2038,112163139592379),(2039,1153061707843092655),(2040,1148544913472151727),(2041,1148544911525994665),(2042,8781708636061336690855),(2043,1148548761762881719),(2044,77078319276470424458477760),(2045,1148544910922014895),(2046,114912388505794),(2047,594281343638898662748470952072),(2048,77078319276470423384490174),(2049,113261375897686),(2050,71335294313373298058428578),(2051,842269348727128227),(2052,1144027566728003710),(2053,70126220802706441380372646),(2054,869298094726373530),(2055,8818588629354134683806),(2056,96718677547956825762471968),(2057,1071986469458632899),(2058,7010591510957521100953),(2059,1148531167764930743),(2060,855784546259771542),(2061,14020088508102268641333),(2062,1148557009375183023),(2063,14056698240332883968026),(2064,37782916638932699019886618),(2065,70730388551099426396192927),(2066,614076294751009683522016436371),(2067,70125519893996081396629640),(2068,6936804533563641110676),(2069,1148547113099706558),(2070,1085498917607686295),(2071,1053963273782206618),(2072,72846303896839356083912840),(2073,13208350698567593484329),(2074,4612194984016065642538),(2075,118477608298068373619736582),(2076,544996034964029478),(2077,508965587268436018),(2078,12215083159),(2079,9371810785588482990238),(2080,102815747006615),(2081,8892402629446632571036),(2082,1071985918763180234),(2083,510083890583760593311727296565),(2084,139101912735938),(2085,614090803668666511792611557428),(2086,623994323982949522102007922741),(2087,14020480364701767532597),(2088,126039372185939345971060789),(2089,623996742056138868812818186293),(2090,1603413424443408452),(2091,10201251925),(2092,999920078253883589),(2093,76775645036643200524779588),(2094,76776087785534663959494724),(2095,16107864176),(2096,115461787773155301506555998),(2097,628949711139100025437410803780),(2098,544994935720812585),(2099,210563725033508),(2100,74962256307203669542961260),(2101,139654083772511),(2102,76776087785534663959527492),(2103,126452360855647),(2104,1035897741673111647),(2105,4685954936513512267817),(2106,5152356036069617338078155467391152),(2107,345768760504175044473128956632009121562792),(2108,990912328102305951),(2109,1116980678585647240),(2110,9150544435593201500296),(2111,107603032057855374236033092),(2112,4746653354080422714823068130771006),(2113,628949711434247930611394707518),(2114,628948502213280389916307472452),(2115,116560715472954),(2116,4612231012812748922921),(2117,631425591512845717163849801911),(2118,1116993872725180552),(2119,1053968770869780564),(2120,131955623329875),(2121,1612349146919657510),(2122,8117553791814090596539),(2123,74960116151612650839752840),(2124,9372062984418702459000),(2125,11585118262331840045082),(2126,126039150806978469150302276),(2127,15385719596536963022916),(2128,2031816),(2129,9372080998817211940988),(2130,8855274894738653503546),(2131,76775645018614514136187005),(2132,76776087785532469097693352),(2133,623992508823224584340339703861),(2134,5152356033651507408378877432889470),(2135,129758144225455),(2136,14094456518576280952894),(2137,113648399106759561259155624),(2138,5152356033651507408373378666446916),(2139,623994323982656773830765740094),(2140,42208100627673148689394718033385652286),(2141,42208100627673148689579373319655292990),(2142,860290344910356643),(2143,1745048),(2144,42373929591257212550656132732559941795),(2145,8892380109249069809829),(2146,76171182126789158706593860),(2147,579422437386211505782035701923)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2345425,get4 s2345425 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2345425 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xacc86384bf19dd 0x432e2dc89d8a193 0x2e4e8418c991726 0x2e4a866c3391cdd) (w 0x73c11288d70c0e 0x4fc02f876f0ee6 0x120481781250282 0x3d8c86490c107d2)) (q (w 0x6b400e81fd120a 0xabc15590c70356 0x42d2112c7d100ee 0x8925c9d0ad082a) (w 0x6485787d10ed6 0x3aaa112c1fd1f66 0x2a9c54c87a1172e 0x1e847919066972f))) (q (q (w 0x430c0d69085218a 0xfa4240849900c6 0x107c20782b30042 0x1dbc48285db0c0e) (w 0x3ecc00c90bd084a 0x3c8e11281fd0fa2 0x43143d08d2d172d 0x19d433e90850ee6)) (q (w 0x120485e81ad1e46 0x176c303841f07d2 0x10943b7840f120a 0x7f43e88fb30032) (w 0x146483a4b97844a 0x3ed47574d2d8932 0x120424b868300ca 0x2dae19f8b6a9d5f)))) (q (q (q (w 0xa22696ceaf1a59 0x1a1c24b80650382 0x2e5c3b98d2d2172 0xacc01083e90902) (w 0x109420782a50556 0x46c7d98019083e 0x7f448285db0c0e 0x1f4481783990ede)) (q (w 0x3a8c5e64225844a 0x2e5e5078aa3149e 0x42bc3e8876b0449 0x7f60fe8fb30032) (w 0x89625f84790935 0x1f462648519093d 0x126c24f801f1279 0x293448b89f29a5b))) (q (q (w 0x29ba751ca39141a 0x21454f4eaf8b5e 0x2a5464b8e989e47 0x3ed65388a611552) (w 0x1ac51685b11389 0x41d64c9878aa0cf 0x421654d8bef1541 0x3ed664c90b71f69)) (q (w 0x1f443ad87a90c49 0x1dc15282b300f6 0x421c48d853aa15b 0x42de32588291192) (w 0x123c4b98c9d2041 0x2d1a85ec0ff1326 0x27cc53e82f10ace 0x29bc5498aa1144a))))) (q (q (q (q (w 0x1a1485e8a391536 0xfa42148aaf0cf2 0x28e25a3c0771a5a 0x1db424790a7000e) (w 0x2abc33c86851726 0x2d1c03b8d2d0902 0x5025a3c3e30bc2 0x1a1485c41418142)) (q (w 0x2d1a85cc6791727 0x2d1e1f185db215a 0xf7c0a18ef90939 0x106c3d487970ee2) (w 0x2fbc54f43df80ee 0x321c82a85a31532 0x2fbe6ca87a1124e 0x1ec3124d959932))) (q (q (w 0x2d1c2ed83df1df3 0xf7e03b83e30bc2 0x3b5a5a3c7c70eb5 0x29845548aa30c6e) (w 0x41b282aca71153a 0x1272856ca9b0c6e 0x24f600d8017127a 0x430656990bd8bc2)) (q (w 0xf8c2f050c387c6 0x42b43b690a6a18b 0x2abc33f86790d0a 0x120486190c51a5a) (w 0x4302861c3e320f2 0x1e5a860c3e320f2 0x11163e38b47088a 0x1d8c519903b1469)))) (q (q (q (w 0xfa45f7806b0ec2 0x1d8c33e8d948ec7 0x1dc43b483e920b6 0x176c303854f088a) (w 0x10bc8628d2d127a 0x12041ef90c32182 0xf7e1f190790fa2 0x2dbc3bc8beb1445)) (q (w 0x2ac455b4445986a 0x288c1998a4a8ec7 0x18942ed493d8ec6 0xf8c83c807b084a) (w 0x75c4b64ab787be 0x8c5968f0f168f 0x210433f86790d0a 0x266c4618b230b46))) (q (q (w 0x239c45786b72006 0x6c00b8f270936 0x12042118ad3134a 0xd02591c3e320f2) (w 0x245413580f32102 0x10343b68449207a 0x1dec3ad82e1089a 0x17842ed854f0c0e)) (q (w 0x127c026801b00c6 0x19fc34086730936 0x41e43e883e90902 0x2abc591838907c6) (w 0xd060fe83df156e 0x48c3bf80411c69 0x24943d044498bc2 0x123c8569051172e)))))) (q (q (q (q (q (w 0xfa4240840d0eda 0x2c8c55790590c0e 0x120485c849a889b 0x19ec70447d18c0e) (w 0x2e5c5c98fb4972f 0x11343e8801b0a9e 0x2abc1a090590c0e 0x7f41f484811646)) (q (w 0xf7c1f19079044a 0x42543cb4225956e 0x11360e582888683 0x8941a0877b155d) (w 0xa22112c3e307be 0x1a0c3e081cb07c2 0x3f44a743418ea2 0x422c216844b089e))) (q (q (w 0x1dcc3b587ad0682 0x974266811900ca 0x11ec03d849900ea 0x176c48285130a92) (w 0x40bc0ba814103fa 0x146417343df844a 0x39bc51a47d18992 0x408255bca33146e)) (q (w 0x24f455b90531326 0x12043b9904b193a 0x106c3ad876b01fe 0x2c8e1f482a50852) (w 0x1dcc6a58e59174d 0x18dc32588c310ca 0x3f0c79388af0d6e 0x1f44591801b002e)))) (q (q (q (w 0xf7c30f87ab0f52 0x120481780ff02ea 0xf7e11281fd07d2 0x2c8e54d86f51525) (w 0x12d25c9c0a301b9 0x42825d3c4bf08f2 0x2fbe3398beb8cea 0x1a0c3b990ab128d)) (q (w 0x32643219083156a 0xfa42408bef0ed6 0x283a5f7c3df044a 0x28126caca270672) (w 0x406c5054e099f5a 0x28dc54c8aa5153e 0x28d430887f89c6b 0x1aa7d6ca33145e))) (q (q (w 0x406e33e8fb58ee6 0x32643218bf12161 0x428480d8fac97e3 0x27e25f8cbf10c86) (w 0x406e0358f679ece 0xfa4240876b17e1 0x29842da8aa697e3 0x2aa457c8aa2a077)) (q (w 0xf7c5f78bf095f3 0xf7e112876f044a 0x2fbe482847b00e9 0x260c5f8c4932141) (w 0x414e211876b20a3 0x2b2c82cc77306b1 0x1adc32588c91236 0x3c9c78488af0c6e))))) (q (q (q (q (w 0x416e2128ad30036 0x1dac3e6875b0d0d 0x11e424986710fa2 0x40fc03d82a500e6) (w 0x414c82d84311c32 0x176c3b78fb30902 0x7f4817812317de 0x418a3e8c22507be)) (q (w 0x1945cb877b12aa 0x152c2a08493092a 0x120431289830a9e 0x103420990510c0e) (w 0x2fbc2ed87d1081e 0x40bc091811b0ede 0x7f41128fb307be 0xf7e03d842c844b))) (q (q (w 0x12565238e431489 0xc8e07a832301f9 0x28d23e8c2eb1861 0x29fa618ca330d6a) (w 0xe4a70cca610b42 0x40fe51b8a0b05d6 0x1fb650c87ed13cd 0x282c17586b52041)) (q (w 0x414651b8a99153e 0x29c26e8cdd1141d 0x1cac7834e199c32 0x416e1759020a0a7) (w 0x29845518e9d1529 0x418e54e8aa914e2 0x17c45348cfb14d5 0x151c74f50818f1a)))) (q (q (q (w 0x2fbc2ed5095802e 0xacc3534bef95ee 0x42e61f190bca163 0x42c485c8cd70bb5) (w 0x2a4285ec3e320f2 0x3c8e5538aa51e46 0x255a860d0af0449 0x255c42050c3802e)) (q (w 0x6c00b876b218b 0x89485e8fb315aa 0x3f12863d0c103fa 0x8dc2f0812500be) (w 0x43242498982a193 0x89485e8fb3218e 0xd8c00350cf83fa 0x3f0c7ab90090656))) (q (q (w 0x10bc2ed84f716f2 0x335c00b432b8866 0x1dcc6a5832b219e 0x89485e8fb3218e) (w 0x5a195d0c103fa 0x2aec03943198632 0x19e439644338566 0x16bc42050bd8cfe)) (q (w 0x126c4738075217a 0x1a9c3d5854f0036 0x41e474f85db0866 0xcac11281fd07c6) (w 0x3d44af88408867 0xb40c8876b0b26 0x1cc7d980750082 0x9b402f84131d66))))))) (q (q (q (q (q (q (w 0x7f4112832b15ee 0x1d485e90c4a0f3 0x8dc83c86a900e6 0x2bdc13685db049a) (w 0xcac11281fd1d66 0x282283cc4331f66 0x28844f78a491c2a 0x24945a6878b0d82)) (q (w 0x22c2049058a18f 0x22d433f86850046 0xd401f8f2712ae 0x8dc4778f0f0ede) (w 0x2aec3538ba716f2 0x108c3d5861f134a 0x42541c4822503fa 0x3ecc19590792182))) (q (q (w 0xe7435640358866 0x189201fc2370bc2 0x7f401f849300ea 0x41e48609095044a) (w 0xd42198fb30656 0x5140ba8124806b 0x52c07a8cde807f 0x405c30280e3029e)) (q (w 0xfc2f1817d0c3e 0xfc2f141fd803e 0xcae019801f044b 0x42b45748c9911d1) (w 0x7f4557867f0cf2 0xcc1f185e50902 0xd428f849f099a 0x3a9454f41fd91a2)))) (q (q (q (w 0x24142f14433954a 0x430a468c07902ea 0x416600d88e98032 0x3a444a750799936) (w 0xd42c681fca183 0x2a441ff8a2283fb 0x2dbc3bc8a3713e2 0x2b5c4f943ff986a)) (q (w 0x28e45128a93154a 0xcae1f1832a95af 0x433e1d983ad13f5 0x228663088a10721) (w 0x10ca868c6111899 0xcaa869ca910c6a 0x6a195c0350b1a 0x1634019802119ae))) (q (q (w 0xcac2e990b102fa 0x6a0fec1fd006a 0x6ac039432b8a9e 0x435e15987aca1ab) (w 0x299a655ccbf1955 0x31b45034cbf9c86 0x29c286ccc611412 0x1e2265fca69197e)) (q (w 0x297a618d0d91862 0x3a7453c50d98b6a 0x3a765298a7714ea 0x436e53885b113b1) (w 0x89286ec5b71395 0x282a112c01f09f2 0x228286fca3718c2 0x304451748a1a19e))))) (q (q (q (q (w 0x438e1ce85e2a1c3 0x240a872c0330069 0x2bd43bc509da13a 0x1c7468a4af595d2) (w 0x16348724d158c3e 0x26c44eb50e5806a 0x439e53e8a0d144a 0x29da468c17d11a1)) (q (w 0x1a0c24c50e98c22 0x2abc2c68034a1d7 0x109430f801aa1db 0x2a6431b8432a1df) (w 0x178c0be832a8867 0x1ab48578abb073a 0x2fc4557432b88f6 0xfc620f83f09577))) (q (q (w 0x2fc615582a50511 0x338a878c67f0931 0x163424e50f39932 0x1db40e550f58a3e) (w 0xe741cc80650512 0x43bc0c985e3028a 0x51601084250826 0x5442f183f12175)) (q (w 0xfa430080650236 0x17c3b486048327 0x1a1433c81450326 0x147c240849f0cfe) (w 0x11ec01090ed006a 0x7f4872832b11a2 0x2a5a01ac0350b1a 0x2a320a2ca8f0dea)))) (q (q (q (w 0x5160a286eb0dce 0x64e3c68be3194d 0x2a640fec5af14d1 0x329e3b98aae8657) (w 0x246c3bc8eef146d 0x41fc35b88c91212 0x27b442c892ca177 0x41fc85d88cb1466)) (q (w 0x379e6f38331128e 0xcbc03282a90681 0x379c03980a30232 0x40bc24b87150f5e) (w 0x329c3ba84810b1a 0xd45f590a10d06 0x38dc30f862120f2 0x326a1a0cd65006a))) (q (q (w 0xd0480e8de791d2 0xd471b86210c3e 0xd0c1f58ad68683 0x2a944f98a25149a) (w 0xe048464ad79472 0x40bc0a0903d0ee6 0x38dc3108aaf0b1a 0x42ee00b8124a0ff)) (q (w 0x439630f862120f1 0x1c54876c2d70eb5 0x41fc3e08e3721ca 0xd0434184cd006a) (w 0xca1a0d0a10992 0x6ec506507f8bf6 0x288c1fe9082a1df 0xfbc52350f7946e)))))) (q (q (q (q (q (w 0xfbc52650f99466 0x147c2ed50fb9472 0x251a87ec2370932 0x47c00b50ff8ee6) (w 0x1ac8558a36a203 0x344c4cb50ab928e 0x2eb45194d13943e 0x289437a8ace975b)) (q (w 0x440e51c8a931536 0x441632187732155 0x42ac39251079e86 0x1a0c64c9106a213) (w 0x441e1a090fd0cea 0x2eb668983fd1759 0xff651c83fd1449 0x2ce48818bad0f41))) (q (q (w 0x2eb6481890116e6 0x2ac6558893d13ed 0x43dc5d68d170ef1 0x344c8658aa69a27) (w 0x1c943b9852e9a27 0xd6c8844d17954e 0x153c0fc9077065a 0x5dc00e862500f6)) (q (w 0x1840318c131eb6 0xcc24e83e30bc2 0x432e64c91051932 0x1de4050833101f1) (w 0x43dc5d68c131eb6 0xf8c68b80610bc2 0x344c64c8033093a 0x42ca689c4810c0e)))) (q (q (q (w 0x344c68b8bad0ee6 0x19d43418c992196 0x120485084cd0992 0x441c3038341006a) (w 0x25ac6d6832e8683 0x7d41974bad802e 0x345e3b783e29a27 0x502859c76f0935)) (q (w 0x37bc1a050cb82ee 0x29dc87c8b7c8683 0x394411b897ea1ef 0x32747b850f98cea) (w 0xeb46df88b49ee3 0x222881c08b00fa 0x17c0a98dcd1fb2 0x5c4b5832e9fb3))) (q (q (w 0x36d41238e1b12d7 0x164c1f08fd92086 0x1aa41f185d90ee6 0x38dc3d7862112fe) (w 0x1a0c56a87071c56 0xd41a090f92142 0x3f666da807092ff 0xfac4f0892d13f5)) (q (w 0x28c2496c923063e 0x1b644968f67165e 0x240c4808b7316ee 0x24b67b88d291a56) (w 0xcec5f3844510f9 0x288c5258a0b07d6 0x3244968a3713e2 0xe040bf808901f2))))) (q (q (q (q (w 0x21dc88188e0888b 0x38482180a51b6a 0xe042228e9102a6 0x17643b9859307c2) (w 0x1a9c71b83e30c42 0x1334383848115ae 0xd0487c90a10d06 0x1eba222c97f006a)) (q (w 0xd4222892d8f82 0x36fa222c3410e0e 0x3f0c4208359219e 0x11124bfc017165a) (w 0x1c143534445a1ea 0x178287cc2370d1a 0x3c9a865c5db2196 0x2cc43bc497f92fe))) (q (q (w 0x293c6088a40a207 0x441e6978b74a20b 0xcbc19390250081 0x47c7ec8064a04b) (w 0x3f6483b5109822a 0x44242ee817b014a 0x3f662bc84f100ee 0xe5a885c2510d51)) (q (w 0xd3c881510d8766 0x277c7b389f91462 0x1dcc33a806b146e 0x13c41f1823721d6) (w 0xd0424086a72207 0x1a0c035510f888a 0x3f0c85c90c90ee6 0x1c2c7f187090032)))) (q (q (q (w 0x42e62228341221e 0x120485c91030af1 0x111687a84450682 0x393a1ffc3ff124d) (w 0xfcc5084e4f8e0e 0x3f8c60950b99452 0x176c2f085790d4e 0x1dbc24e83e300c2)) (q (w 0xd06222907f0682 0x1116144845520f5 0x3f8e321806b1f59 0x299a83fc5491209) (w 0x412a864ca6b010a 0x41fc2ed504b927a 0x111403251038f6a 0x72c3e9903d0232))) (q (q (w 0xaa415181f500e6 0x1c8c3388cef0f5e 0x125c817910321ca 0x111655785930ee6) (w 0x2abc3b984811fc5 0x13343448035088a 0x11161a0868f097e 0x3f8e39181eb0ce1)) (q (w 0xc9c19783691725 0xde46b34b9383d2 0x253c07a80f9027e 0x1a1c2668b93207a) (w 0x187c8728ba71fc6 0x440c2c9902f0c42 0x2a6a7f1d0f5155e 0x2c2448d86991dde)))))))) (q (q (q (q (q (q (q (w 0x51432588c31192 0x2ba432189471f5a 0x136c1f187731932 0x120487e85db0cfa) (w 0x3bba887cfe321ea 0x251c3259111957a 0x19f464c86431f5a 0x2ba455787732142)) (q (w 0x3f8c887860720ba 0x2e4c5d64fad8902 0x43d47d68444975b 0x3f12222c341006a) (w 0x18c356857904a2 0x2bc4019849d07c6 0x194c1a78bc09f5b 0x277c7b389f91eba))) (q (q (w 0x194e851806b2132 0x23bc35482a91e0d 0x2bc472886210f4a 0x194e3b986529f8b) (w 0x194c7e2cfc52055 0x1a3c34484bf1f5a 0x11141a080350902 0x1c6c0bb90ba8ca7)) (q (w 0x43f43538fc700c2 0x2bc47d682370932 0x6486244998cfa 0x28127e3c3191f5b) (w 0x3f8e5188a8f10da 0x3f1c0b5817320f5 0x17742c987b50e3e 0x34547a184cd006a)))) (q (q (q (w 0xd0434384bf0992 0x3f1e22286530932 0x41ee38f82470d51 0x431651a8c611411) (w 0x3f1e7a1858d1f8d 0x425a887c0770e59 0x45408c813f175a 0x1dc3969108a12f)) (q (w 0x3e41bc8190a227 0x7040d5511581ea 0x44662d48a18a22f 0x425c7ad9115129d) (w 0x176c2ee84f72226 0x125c7e390f50b26 0x1a1c26680351e86 0xd0422286530932))) (q (q (w 0x6463180229f8f 0x425e00b8f271e1e 0x348a889c1e30355 0x644ab511b8e3e) (w 0x1a9c38f90baa23b 0x12741f180610bc2 0x2f3c1bc80e0a23f 0xa843e980a50452)) (q (w 0x1cc0e685d91b9a 0x442c35386a90f5e 0x379c83d86210e3e 0x43d488f85930ee6) (w 0x133401a8d150c42 0x126434384c9097e 0x3f1c1a084450ca6 0x1aac03d82569a2b))))) (q (q (q (q (w 0x304c00e898b0c4a 0x18403185e10af2 0x447e019849d07c6 0x444e123911300e5) (w 0x3c3c00c8e452011 0x8a2722c0171e4e 0x13dc35351218382 0x3f1c68a898b0c4a)) (q (w 0xd0422286530932 0x5ec0b8907c9317 0x3f1c68a911f1316 0x194c24c8687099a) (w 0x270a1a0c4450682 0x1ab2222c33906a2 0x29ba24cc6a7055a 0x37bc1a04653a192))) (q (q (w 0x262e1f58a3e8683 0x1de204fc09f0081 0x33bc49d4937926e 0xbc44404cef9e0e) (w 0x3f1e1788a229a2b 0x95a4c5c98b142d 0x41f602f811900e6 0x41f4032907b2175)) (q (w 0xfac3f6507d8d52 0x1fb65178a191482 0x117a079c38101e5 0xef4514445f8286) (w 0x447e83d8064a193 0x3182891c0170232 0x192892ca2f030e 0xa5c11f5127822a)))) (q (q (q (w 0x43a894c3970726 0x187c482512b82c2 0x1cb2896c5dd0bc2 0x1cb63548f1921aa) (w 0xa2286ac2510355 0x13dc71e42cf859e 0x441463a90e09c7b 0x37266e48a70a1c3)) (q (w 0x2a9a2efc1730bbd 0x5ec2ef51058d7a 0x28e42f88a2c8bbf 0x371e6e38a3aa25f) (w 0x1ce2898c0a30081 0x3d5c19651338d6a 0x16bc53351359b5a 0xc9c076832ea26f))) (q (q (w 0x44e606c8f5681db 0x432686790c913f1 0x433c4fc8be11451 0x75c651513b8f1a) (w 0x3de67bc88369947 0x2a8289ec5f11525 0x61c53e513f8be2 0x450689e8a66830f)) (q (w 0x32ec52985ad14c5 0x2dcc4768738a287 0x2a6c84282c30dca 0x44fc2f889f3149a) (w 0x451664c8ae9227a 0x18d40dd8b3d122d 0x17c44f98a4d141a 0x1b047234b3da27a)))))) (q (q (q (q (q (w 0x44f64f28a3f13fe 0x2cf45378a6714d6 0x29e259ed12f0eda 0x354c2cf8a751ea2) (w 0x3d447a98a6e9ea3 0x63a59ecb3d1ea3 0x37dc22e846106fa 0x1ec43d783e50c42)) (q (w 0x1a1459e87bf0eda 0x126c03080630cfe 0xd41a08481093a 0x291448b8a0487cb) (w 0x25cc4fc449d93d6 0x29f42d589d692e7 0xd043b583e4967b 0x3d4e3b4834087cb))) (q (q (w 0x19e48a3c76b0935 0xd047a983e52293 0x241403c814087cb 0xd027a9d0cb205e) (w 0x1a1433c90a90eda 0xf941a0849b0cfe 0x452e0fa832687cb 0xf961f2876b0681)) (q (w 0x1cc03a80711c89 0x324c8388f7c9c8b 0x261a57ccaf9187e 0x177c06e498780f6) (w 0x30fe2cf8a748bbf 0xd061a0876907c9 0x2dd21f2c7072085 0x401c00c4c9386aa)))) (q (q (q (w 0x401e3738a209efb 0x2a645238ec913d9 0x640f78f7ca0e3 0x293437a8c92a29b) (w 0x324e55289f31526 0x239a607cc0f1761 0x17c45344b25964a 0x29343728c24a29f)) (q (w 0x27cc5498aa11536 0x2dcc48d88ed20ea 0x3264574864b1192 0x454e3b68aaea2a3) (w 0x454a8aacb751161 0x9541d351578ee6 0x456e1de8cfaa2b3 0x29aa8aec8010d35))) (q (q (w 0xfcc50e513fa27e 0x3f4c510515f948a 0x1e6c09a8a489fa7 0x456c52751618dce) (w 0x414a8b0d1611546 0x458e039807500e2 0x27cc50690651535 0x36863608da0a0cb)) (q (w 0xad2877d0ef13e5 0x33f439442138426 0x45963d887af0c3e 0x319635a8c6519f5) (w 0x22c28b3c2490355 0x45a601188af0ff2 0x3df67be81f10031 0x33ba8b5c07321c9))))) (q (q (q (q (w 0x2e9c8b580190e46 0x45a25d3d1030c3e 0x45a62408bef0c0e 0xe042c980e32119) (w 0xf34141916703e6 0x125c0328249073e 0x48c090868f099a 0x41d2347d02f0236)) (q (w 0x153c338508d9896 0x1b8c84651678a96 0x8841cf82b50752 0x459c00c8f7d049e) (w 0x19f43b7903b20ba 0x2d5a110c60703ce 0x43f25abcc230dce 0x45a4347867d0442))) (q (q (w 0x40bc0908123174e 0x455c01a8481155e 0x6ec65642218682 0x2a6450389ed143e) (w 0x8865f582208d1f 0xd47e284bf0969 0x36843bc4ba795e2 0x8c04588b7069e)) (q (w 0x2fae57b88b510ee 0x23e46d0c34f16e9 0x21dc01188b10116 0x164c05248f9916a) (w 0x3a7c84a83e302f6 0x2fac30388f90246 0xd046f291570902 0x2dd25f5c221174e)))) (q (q (q (w 0x10445886e3208e 0x181c45a88770086 0x43f474f85790d4e 0x455c5f5867d046e) (w 0x2e9c1a08de515e2 0x144c8244beb8442 0x345c74f4fc58bb6 0x19f485948f991f2)) (q (w 0x2fac7e2860711f2 0x8845d3834122ae 0x19d433b90f891f3 0x2fae09083a6974f) (w 0x2e9c47c82550032 0xd41108af11bca 0xcb446042218682 0x10402183310672))) (q (q (w 0x2aa48b09092865b 0x266454a8a0f153a 0x291a47cc9bd12c2 0x424c4b0ca1f07e6) (w 0x23e40a2879f22be 0x2dbc5a688d31672 0x1de448189091202 0x46c03248f99562)) (q (w 0x26f62ed85dd0a26 0x2fbc6ce8e9f22d5 0x35ec4584ba78682 0x158c457832d174e) (w 0x367474f88b510ee 0x455c01a8bef0c0e 0x2a925d3c2210682 0x2bd468bca99181e))))))) (q (q (q (q (q (q (w 0x70416682290662 0x1204557849700ca 0xea40f1811b1932 0x187c00c824f073e) (w 0x2bd689681212206 0x35ee0328497155d 0x93c1cf8af507ae 0x1334881861f0032)) (q (w 0x88401a86890d0e 0x44b408d8121174e 0xd48814af58682 0x1c543e090eca08f) (w 0x9ac607868ea093 0xf9c16882b503de 0x93c1cf83a92092 0xe2424090e50e2a))) (q (q (w 0x62846d12d0236 0x411c30f908d203a 0x455c01a868d0992 0x44b40908ba70442) (w 0xad2823caf50682 0x1c5412781e305aa 0x1a0c11b8ad30032 0x44b40908af5208e)) (q (w 0x2bd65d38341006a 0x79447c904b16e9 0x190c0a2911703a2 0xf3479186890902) (w 0x26f4124839f07ae 0x411e0a2879c91f3 0x244c6438b39179a 0x9246bd504b9232)))) (q (q (q (w 0x41d41d4908d873e 0x181c240905d2096 0x36742f0811b1bde 0x2e9c8ab803511f2) (w 0x8843438af50682 0x2a4437a8b0c91f3 0x282c54c8aa51496 0x864877864ea0bb)) (q (w 0x361c4818b731932 0xf34392905d2167 0x136c124839f07ae 0x43f42ed89bd0d06) (w 0x32648ab80350902 0x88457a8341174e 0x125c3ba43d791f2 0x178408d83cd00ca))) (q (q (w 0x42cc68b47259b3a 0x423424083a90e4a 0x8845d380350d1a 0xf5c6ce85e10236) (w 0x2aa21ebd1570682 0x4282392ca9d181e 0x23e41eb8af58d06 0x78c15a43d79bde)) (q (w 0x361c0dd8b3091f3 0x22d443b85630116 0x347467e80189663 0x2bdc1e682831662) (w 0x88401a8481073e 0x177409085db09ee 0xf5c1a0826d049a 0x2f0484b4ba7a2ae))))) (q (q (q (q (w 0x21041ac8bad0ec6 0xa0c39681211d06 0x9340908af7079a 0x9345d390eb073e) (w 0x9b47e2851309ee 0xd424085db0bba 0xf5c110834122ae 0x48c70b90948e5b)) (q (w 0x5ec05247638c42 0x17841cd86ac974f 0x22c43718da09783 0x1a9c69988b510ee) (w 0x2dd26d0ce9f0af2 0x8c458832d0dd6 0x3a0e45a88770ac6 0x5347418ba72129))) (q (q (w 0xe9c126825300ca 0x2f042ec91590c0e 0x3a0e2898fe0974f 0x2cc26d0c6071b42) (w 0x36843838763125a 0xd048ab80350902 0x24b6110872d07ae 0xf948218bb92011)) (q (w 0x1de44808b391773 0x21dc0398075065a 0x144c74f8579116a 0x24b4875806100c6) (w 0xd048ab803519a6 0x24b6396860707ae 0x5345988fd92129 0x94c3528065079e)))) (q (q (q (w 0x2f042ec83a7049a 0x9341e780649b43 0x1c1c3b186a91662 0x2f0428983d91b42) (w 0x17648ac4b318902 0x13245984da19d0e 0x368411091570d1a 0xd41a083d70e5a)) (q (w 0x1c1c8aa44c9925a 0xe6c19686ab0dc6 0x3a7c2f088b510ee 0x24b426490eb0a26) (w 0x1cb46d0860722ae 0xcb601a834107ae 0x1cb4264c5d90741 0x37f2496c0350682))) (q (q (w 0x1cb46d0892d1d3e 0x24b601a834107ae 0x36845d387631bf9 0xcb44968bc10a26) (w 0xd048ab80350e5a 0x2ee2110c3d70442 0x15e4878806300c2 0x1d403990fd0c0e)) (q (w 0x6ec59788c31672 0x158c240915710ee 0x3a7c340808b0ce6 0x8841a0867f046e) (w 0x8de01a834119a6 0x132474f91491c89 0xd41a08cd30442 0x1dac5924237846e)))))) (q (q (q (q (q (w 0x334c11082370ec6 0x176a11bc0350682 0xd43b482371d06 0x451a11bc2210682) (w 0xf5e110832d8cfe 0x884264c76b07c5 0x8de11b83411782 0x22c22490731181)) (q (w 0x3a7c45788b10ac6 0x3612224c6730d02 0x19e45b988a511da 0x22c435a8e451336) (w 0x120445788b70046 0x4182289cd9d1d3e 0x44fc10c88c31672 0x125c836904b0f12))) (q (q (w 0x2ba457c8c990d0a 0x642a5854f0ce2 0xe7c124824f00ca 0x12041968513155a) (w 0x178408d85790c0e 0x1b8c58f432d9b3a 0x158c3d786b70946 0x19fc33987bd114a)) (q (w 0x3a942f88e0e8e5b 0x23dc39680230c6e 0x62458c8af116e 0xcb430f88b11e92) (w 0x12046ce8e9f0af2 0x2fbc7f289bc865b 0x455c01a8769065a 0xcb611b82210682)))) (q (q (q (w 0x367430384490a25 0x1ad455e899a8893 0x23dc396802320ea 0x120445788b70892) (w 0x4212224cd9d1d3e 0x24946438b4d20ea 0x1c940a2879d124e 0x181c24083d71932)) (q (w 0xcb411b83a92292 0x1ef464f43d78442 0x126c34281ce8a27 0x1dec8b2876b0506) (w 0x187c00c85132292 0x455c01a844907ae 0x36742bc83a90442 0x1da41a0832d046e))) (q (q (w 0x13242ed42378442 0x23e2110c221046e 0x126400d423785a6 0x287a196c5791c7a) (w 0x1d6a1a0ca471766 0xe7a1ebc5410a9e 0xfcc5254449848a 0x91416744999446)) (q (w 0xd046118fd2859f 0x2aec110449b8f42 0x1c9615182888993 0x1cb64ff81bb13c9) (w 0x22c631b86e71d35 0x41d2496c5af19f1 0xe1c194499b8752 0x26f631b8a9a870f))))) (q (q (q (q (w 0xd063ce86f50681 0x132255dcd2d0bc1 0x19fc8a18b258ed6 0xb3c0324b318992) (w 0xa8422e42cf9fda 0x367c4f64ba7873e 0x265c5034bb9932e 0x2f066438bb99772)) (q (w 0x2e9a5f7cae9124e 0x192a67cc3cb06e2 0x249c6438ae91932 0x2e5c85a8481208e) (w 0x11e623c80210902 0x41d45e0cbc11231 0x9641cf83a91a5b 0x42b433c849f00c6))) (q (q (w 0xc9c3b681f915d2 0x84240847906ce 0x1a1433d8af89b0b 0x6c2a78d8515f3) (w 0x29aa6c2c6070902 0x29ba6feca5b0b5a 0x22c654d8a5f1162 0x22c2707c5f1142d)) (q (w 0x41545748dfd1a5a 0x2e9c1d48fed0922 0x12043bd877f0eda 0x32644118dfc9a5b) (w 0x34b4342867b20c6 0x12045928d8515d2 0x181c19684c9006a 0x88423d85791662)))) (q (q (q (w 0x1a2c24882ce9047 0x450a345c0210396 0x1dac3458b258d0a 0x1efc00d8cf91fde) (w 0x132401a88230c3e 0x178408d85791662 0x132345c22108f6 0x177c0fc80fd0cf2)) (q (w 0x1db41948327018e 0x8400f84790efe 0x178408d876b1ace 0x11ec2bc801b0a9e) (w 0x31e2408af90c0e 0x9142efc3a9073d 0x124433c806522a2 0xd477c80c69047))) (q (q (w 0x15e4598832d0992 0x31e345822108f6 0x2c9424088232285 0x31c30f801b0ed6) (w 0xcb426480350d16 0x178408d85791662 0x1caa063c22108f6 0x1f0c853468b8a9e)) (q (w 0x11e48a1867903f2 0x2c9424090ad0042 0x11e6303868b0ed6 0x2a82345c0771575) (w 0x42a23e1cae91162 0x1a2c34286790eda 0x132401a84790ed6 0x2cc4110847b065a))))))))) (q (q (q (q (q (q (q (q (w 0x1dac24f4479818e 0x44b460980610d17 0x11846fb87ae9047 0x391c51f48b18f7e) (w 0x451424e89e513fe 0x232c42c8f51225e 0x1db464c8ae90c96 0x124c34286791162)) (q (w 0x399402f813f1046 0x11e489686211826 0x7c01a8481018e 0x88423d832d0992) (w 0x13243b485db1662 0xe9a01ac22108f6 0x2d8c7ed40c78492 0x163401a42218baa))) (q (q (w 0x1c92264caaf08f3 0x19fc34547258552 0x1a2e26480350a3e 0x1e06230878108b5) (w 0x337a411c37f01ed 0x19e47a8437786ee 0x17942408479093e 0x132434580350a3e)) (q (w 0x28fc59589fe806b 0xd223cc9e514d2 0xe8a01ac4c90ed2 0x9fc15a449f9fda) (w 0x281c5f08a468993 0x3ce02680f28a3f 0x7e2345cca51b8d 0xef450547258e4a)))) (q (q (q (w 0x22c668b88599496 0x2a444f88c291415 0x6c09085e29197 0x2a4460b8a989577) (w 0x2c961a1886295f3 0x23042b188b50116 0xa0c1f3456390ee 0x28341aa88629183)) (q (w 0x27cc5528a4d144a 0x2ab439248639526 0x254409a8a9a9663 0x2a4a614c9b51312) (w 0x26cc4c2894d026a 0x1e7c7048c291c86 0x25540324495892a 0x20fe3ee883e930b))) (q (q (w 0x24045b78b390929 0x3d8224acd2f1b0e 0x13cc00d4c2980c6 0x13ce2798074994b) (w 0x33e63ff88470591 0x34b627b87090d4d 0x42bc6c2c70b1e7d 0x33968578ce49bef)) (q (w 0x1d2704c0171081 0x441d04e3d9592 0x39165a68cfa8023 0x3e22008cb630021) (w 0x14543024e658752 0xe842f18fdb02a2 0x3a0e0918af716c6 0x3be62f284db0bb5))))) (q (q (q (q (w 0x310e54d8c431541 0x176c08d84ed00c9 0x5f47044f498bba 0x48400c4f51a15e) (w 0x43a27b0c3a7056a 0x2ce45ad906f1c86 0x108420f801896b7 0x3f6630f8fa09f8b)) (q (w 0x21045968b2506b1 0x2b4a420c9a51e1e 0x109c42044f389e6 0x2bda420c3e9084a) (w 0x11fc0394b25a12a 0x402608d83e69fcb 0x108c21280171081 0x3f6c2ee4841884e))) (q (q (w 0x126624c8aa6a08f 0x3fb42f086a30749 0x41767f6900ca097 0x41861a783571381) (w 0x418e1d982eb0721 0x19626d5c81b1b55 0x35c020506d8c7e 0x330e1d68cc2a0e7)) (q (w 0x2b12842c8db1251 0x1f445fd815f0132 0x4f42ed409985e2 0x291209ecbe30bca) (w 0xc420afca0517d2 0x8641de81bb0b12 0x281c4f68a690a3e 0x39922c4cc99148e)))) (q (q (q (w 0x32648558bf30d6e 0x1bd4400849507d2 0x2d345bb858902be 0x34bc6c3890316e6) (w 0x20045a6813c8b13 0x1bd48838607027b 0x361c4818b4d02be 0x2fee053859497d3)) (q (w 0x17942408e658622 0x147c10c83bd0376 0x2fa45238a0713da 0x2dcc6978c990b12) (w 0x361c4818b77169a 0xa542728b008a3f 0x1ae441e889508d2 0x14dc2c4c9a10c9e))) (q (q (w 0xe241fa8c1d1bc2 0x28346028c1721de 0x29344f98c931646 0x26ec5498a9b21f6) (w 0x2dcc40088d30a3e 0x12546c389031212 0x3aaa24acc990b7a 0xcc463c451f8376)) (q (w 0x30143bc8e4303a2 0x1ae64678903124a 0x2fa64f590891409 0x14dc0b48f15175d) (w 0xc0c6754c799c86 0x8647558bf31927 0x1adc5b98b4d183a 0x15c0338dfe99d7)))))) (q (q (q (q (q (w 0x99c441888b1126 0x2c3c285826f0276 0x3aac5c88be317e6 0x2dcc5a688010432) (w 0x279c6f08a0080cf 0x249460b879d0b2e 0x1bd435b8067119e 0x15ec64c84b90b7a)) (q (w 0x92033cc9917d2 0x1fc4164820d0b72 0x963fd87f7109a 0x10d425c87311a0e) (w 0x1b2c3668951136a 0x39744818b4d1bc2 0x1de448488d30fd2 0x11a106c1bb069e))) (q (q (w 0x1e7c4d08469110a 0x24244698b750cb2 0x2fa63bc89011672 0x27b2844c5a914ed) (w 0x19c5468a07041a 0x125464c868d155e 0x2ce463c8c1680cf 0x24040ea81d711a6)) (q (w 0x1de45ba90391212 0x27cc5918a0d069e 0x26544dd8a931536 0x19e24a843500ce) (w 0x3c546f081bb0b11 0x307414d853700fe 0x1a7c35d8294841b 0xbec00584e50d32)))) (q (q (q (w 0x305c1068e428017 0x20043f488d31672 0x240c484890116e6 0xd3c3bc8b752072) (w 0x16ec2de8d6d0dea 0x8360338c990ede 0x19c106876f226d 0x35f42b58e2e841b)) (q (w 0x1e7c29b81691342 0x240459c890316ea 0x234c15f86590cb6 0x39741a787791212) (w 0x121c48488d30fd2 0x1de44818b730c9e 0x10fa17dc1bb069e 0x1ffc3fd815d0776))) (q (q (w 0x3ac436788df11c6 0x3f7c17781b8892b 0x1ffc46f86cf00a2 0xfdc24a41b9869e) (w 0x2ddc17d86ff0372 0x24343f589011672 0x242446987e91cba 0x193c2438de10a1a)) (q (w 0xd3c3bc890316e6 0x1f5c18641b98376 0x238c3fd80b31af2 0xbee1a786cf11be) (w 0x180451983d10f2d 0x1f1c17d825f1b26 0x29a424381b9148e 0x2ddc327876f0a1a))))) (q (q (q (q (w 0x1ac43bc890316e6 0x27b46f081bb069e 0x26244a88a8d140e 0x19c3c2820d136a) (w 0x2fa2033cc990e62 0x26ac5d88be30a16 0x2d345b986f514de 0x2a0dcc7791206)) (q (w 0x43ea005c895107a 0x2c1c4838b17e6 0x2d3401d856b1102 0x3e244d3420d9002) (w 0x110c63a86b70752 0x20404189a91376 0xbf42de820d1582 0x8361f488010076))) (q (q (w 0xe346be84711601 0x21d4440840705f2 0xec4d0806f0ad6 0x20040e981d703aa) (w 0xc9a17dc1690a6e 0x10d417d89a306b6 0x74437a8bf5041a 0x2e440e981d703aa)) (q (w 0x5a41f4853716e6 0x11cc254420d9c86 0x6e217dc5370b32 0x7545ba820d0ee6) (w 0x24343f586f52072 0x24244698c171206 0x1dc43bc89011672 0x83609e86b88373)))) (q (q (q (w 0x8142cb8eab14f9 0x1a7a1c5cc05182e 0x12a44028471071a 0x21d4447840705f6) (w 0xf40b4806f1006 0x225444642fb8a6e 0x369423884a909ca 0x165c17d82971602)) (q (w 0x189c5f142fb8a6e 0xbea1c6cb4d1b5e 0xe2c46188c91612 0x233c4928c171c86) (w 0x326425c85bd071a 0xbee1a183550dea 0x3aac1c5c7731d5d 0x1f9c4938205190e))) (q (q (w 0x26ea102c6f50f3a 0x181c17d89a3041a 0x1dc41a186f5040a 0x6e664c84b90372) (w 0x233c60b859713cd 0x181c37a89f3027a 0x35cc6ff42058ee2 0x142c137813b0a62)) (q (w 0x3aac5d88bf3161e 0x2d344938c8704c6 0x8363ce89251002 0x305c106877113e5) (w 0x8143ce892700ba 0x1bd40dc8931133a 0x6e6033868d0b7a 0x44da102c5331bfd))))))) (q (q (q (q (q (q (w 0x6e603381b90ee6 0xbee24686cb0c95 0x340e984a90cb9 0x17d40c18632801b) (w 0xd20e9cae50ab6 0x3aa21a1c481187a 0x1dcc0fe438d8be6 0x3afa033c0670372)) (q (w 0x13c429241b9878a 0x267c1a7807e83fb 0xf401d865c87a3 0x1b2c7028f54807b) (w 0x3312239cb4d16e6 0x1e320eac1d50e02 0x2b0457285f50782 0x26aa24ac6130c2a))) (q (q (w 0x1844520456b8b5e 0x165e17d8ae48b13 0x1e7c148829b0411 0x342c30042919b72) (w 0x16ee12686a88b33 0x156a35ccd0d1309 0x1b246b046bb913a 0x2e6c6b087a08faf)) (q (w 0x11cc59c8d310d92 0x240c4808b73169a 0x15842ff852491bf 0xe922ffc6d109e2) (w 0x14ac32c48e38bae 0xeec28688e48a57 0x2ddc1848013165e 0xd54764890316e6)))) (q (q (q (w 0x2cb2009c6351bc2 0x238c35548e5802e 0x1252471cfdb049a 0x2d346d78d3108e6) (w 0xf44818b731722 0x242446981d50c6a 0x25461f48fe0892b 0x20c1e884411d0a)) (q (w 0x1fa403384950102 0xd5448687eb1212 0x2040418440892b 0x428c09a89f88103) (w 0x2dbc040877300d6 0x2dcc5c8890d0fd6 0x2424469803d1206 0x4382040c3550c6a))) (q (q (w 0x2abc24a80810f36 0x341c3b989fa8103 0x184c30a8ac115ca 0x29344d48d3108e6) (w 0x2e445a68aaf0102 0x18d401e890316e6 0x20648488d303aa 0x1132220cfed11c5)) (q (w 0x9b416e824d1b6a 0x3fb430387730882 0x1b8c4a8879e8883 0x2712226cfed0882) (w 0x341c6c444958b72 0x428c1e889f91a62 0x2d343cf877300d6 0x240c5b98b910fd2))))) (q (q (q (q (w 0x18d448488d3007a 0xbe617c8ac28b73 0x1bc43a87d7080d 0x26ba0b4c53702d2) (w 0x34c423981690c22 0x1e6c32c8c391b5e 0x20421a844d0b72 0x234c5c8803d03aa)) (q (w 0x240c4848b73169a 0x20631a8067155e 0x1d0c3cf83e908b9 0x3fb422086e30e82) (w 0x5a43b98f9482d3 0x1de4198834f0b12 0x19c55780811d92 0x1de41a790fe8103))) (q (q (w 0x2abc040892716de 0x5a63b98d868103 0x406a029c08100a5 0x5a2040cb210ee6) (w 0x24243bc833108ca 0x9b40a180811192 0x34347ed9047027e 0x1ac436a87470e92)) (q (w 0x19c557860700a6 0x125c2fc852480a7 0x20636984f10ac2 0x2abc040805320dd) (w 0x177a029c68d00ce 0x17947ed878d049a 0x11cc69881d2880f 0x23fc05a41d396e6)))) (q (q (q (w 0xea402882bd0772 0x14341778fe10d9e 0x43bc6f08b2f0026 0x22740e98a39141a) (w 0x2b043ff880d1146 0x2dcc31a869107ee 0x4e3d083e916ee 0x14642687f1105d)) (q (w 0x341c70384bd0049 0x4c4fd8a4d0376 0x1fac5c883d1007a 0x1fa44698b39117e) (w 0x1bfc3808b73169a 0x2424480890b121a 0x361c69791071206 0x15ec25c877300d6))) (q (q (w 0x341c57340138c6a 0x2d3423983f71c9a 0x2dbc37f8701026a 0x34bc88389db1206) (w 0x27cc4f087731b0e 0x4c4988967133a 0x9646f84948027 0x2040e9cfed1fc1)) (q (w 0x1fec02887f6857b 0x34c40128d0701ca 0x2e443f48b4d08e6 0x18d401e890316e6) (w 0xd3c48488d303aa 0xaf47b389f92146 0x2ce41e887a107d2 0x12e448489010fd2)))))) (q (q (q (q (q (w 0x1cc40408013086a 0xd3c4a3402580d6 0x14c3b980250ef2 0x963468067155e) (w 0xf63d083e90579 0x2dbc695840d1fc1 0x277c7f6803d124e 0x4c012877300d6)) (q (w 0x19c557808100a6 0x3992012c7310d1a 0xfa45228407077a 0x2ddc59c87a1007a) (w 0x1de44818901169a 0x281451881bb069e 0x27ac549877300d6 0x19c5578035004a))) (q (q (w 0x412a012c0530d1a 0x37844ef40518236 0x14400942bd93f2 0x3f6c3588635057a) (w 0x4e346877300d6 0x28c475c80511489 0x4c4f58a93140a 0x34347ed877300d6)) (q (w 0x14c01286b10daa 0x19c55780810e62 0x4e557876f0d1a 0x3932012cfdb04d9) (w 0x2fe2029cd31157a 0x1b2c17d8067957a 0x3a1c09188b48773 0x156c0c0863287a3)))) (q (q (q (w 0x8fc1ca44079582 0x17443280ff001a 0x181448c89130bba 0x2b9409486c9076e) (w 0x19a006c83d0d22 0x32033cd310d9a 0x365608803111e 0x343808b7103a9)) (q (w 0x4c882400d8c6a 0xede0098aaa872b 0x110637f84a70cb1 0x4d21dbc773076d) (w 0x288c24c8c4110aa 0x292c4db899112b2 0x5760ae8632889b 0x1dd2239cac10ab6))) (q (q (w 0x438c3554495876e 0x107c70484f70e12 0x404c45a450d8842 0x2d8c82345899a3a) (w 0x1c243858e090242 0x14362868e830b12 0xf5c355827520ed 0x1f3427b87090abe)) (q (w 0x5ec6d08e2c87af 0x261c1eb862502fa 0x2d7c2268a370a1a 0x2a9452588590416) (w 0x282c0dd8495220a 0x1a3400983b713e2 0x3f842068a2287af 0x11c236880705d2))))) (q (q (q (q (w 0x341c70380571116 0x321c5a688cb1a62 0x3fb401e8927124a 0x18d44db89590972) (w 0x2042bd8aa51522 0x27c45058495220a 0xf5c3468013076e 0xf600983b72132)) (q (w 0x40cc15f800b1581 0x1744038801180a 0x390c2468927124a 0x18d44db89912106) (w 0x2e5488a990dea 0x23641e08c870b2d 0xede35b869b1fd6 0xafc0cf82b9119d))) (q (q (w 0x2b0441e83b7047a 0x18742b3800b07ea 0x26dc4c889590c36 0x3b1c55280530c6a) (w 0x29ec5488a990dea 0x2b2a005c5bd0712 0x2c61d8053957a 0x2a4437a8f87146e)) (q (w 0x2e5528a990d6e 0x2f8c24385f70361 0x2d342b68bb105f6 0x18d46ba88cf16e6) (w 0x14dc714419f8d6e 0x249457c90331c86 0x2a444db8991119e 0x18d41c4813d1532)))) (q (q (q (w 0x2a64536819f0dea 0x26444db8a9113e2 0x390a0d8c60712b2 0x233c4928c050b0a) (w 0x288c37a835b027a 0x26dc5488a99033e 0x67e30389591322 0x67c50591111875)) (q (w 0x2c52581b1146e 0x2a6435b89f11522 0x2be2005ca6d154a 0x2564106879d1866) (w 0x2a4454c86f5136e 0x6c62de86bd033f 0xf60098aa5007a 0x101a106c7711415))) (q (q (w 0x37bc01e42b9913e 0x1740ea8ac0807b 0xee4033891915ca 0x29b4309861517f2) (w 0x26444ac8607208e 0x4a43588635136e 0x56c31942bf8236 0x7545cd847282b7)) (q (w 0x17459c88bf113e 0x2464489891d15ca 0x2fe42f883b900ce 0x26444ac84b914da) (w 0x4a43588635136e 0x2a444f88aa5057e 0x14c52542bf8d1a 0x1dcc50580511876)))))))) (q (q (q (q (q (q (w 0x343436982bf1fb6 0x27c454887310daa 0x4c552803d0d62 0x1460098aa50362) (w 0xee40338d610019 0x29b430886130c2a 0x26dc4c889590972 0x181c51b8aa50c6a)) (q (w 0x4a451b89f11f6a 0xfa41ff898e801b 0x11942308a230662 0x14e51b83dd1806) (w 0x227c3198b9b0ab5 0x24745728b39117e 0x17c41dc80671226 0x29b20d8c63517f2))) (q (q (w 0x14c0bf81b10ee6 0x347bd8a4b00d6 0x1cc468686d30252 0x26dc4ac868d0972) (w 0x1d1c35889f11522 0x28dc552803d0e92 0x2a006c01300a2 0x28dc006819f1f6a)) (q (w 0x4c2de8aa500a2 0x321c61d820c8017 0x1bd41ca879d124e 0x1ac400586d11532) (w 0x4c54889f1007a 0x3608d85e28017 0x13e46968df71575 0x3a0c7cf80168027)))) (q (q (q (w 0x1462f888e6807b 0x3a1a029c6831259 0x13e4483419f89e2 0x70412582888363) (w 0xe5609285dc857f 0x442a005caf50015 0x238478483b78e16 0xf0601090048773)) (q (w 0xede69683b70031 0x16521ebc4bd0fe5 0x1d427e43dd8e4e 0xf461e885e287ff) (w 0x101e60e8abd0979 0x3502226c1b52251 0x1b5468684f91fb6 0x11ce68e8589116a))) (q (q (w 0x280224ac7731415 0x1e5a286ca2f05d6 0x3644440455b87b2 0x348a2c2cb7316ee) (w 0x23d22c4cd0d0e16 0xaac1d0459785d6 0x177e7d7811b0b73 0x40e22fbc1991efd)) (q (w 0x7145b2461d83a2 0x17942ca41c58492 0x190a393cbe10d9f 0x25c05a400b8016) (w 0x29e40428a7c8e87 0x29ac0428a6e8e93 0x1fc62d48a748faf 0x3c8c3f885a90e91))))) (q (q (q (q (w 0x324c3c5400b8016 0x241c012482f969a 0x2e0058642907b 0x29aa43ac0c509a1) (w 0x2ef4508489d8b5e 0x2a44fccb31452 0x174602400b9bde 0x232e09180749147)) (q (w 0x7fa46fcd591ad5 0x237a471c2a90352 0x226442648df8ace 0x18a2485cdff11ff) (w 0xa3c39c4931815a 0x234c63b86ef198a 0x259e2788fc092a3 0x1a9a4c2c01711cd))) (q (q (w 0x2656383806509e2 0x1f603e883711c1 0x1eca470c8b700a2 0x3b324d0c41d0c42) (w 0x22da4d1c7af1fb2 0x5c2b1407d80fa 0x2c38385ba8ac7 0x23847d883188b77)) (q (w 0x25fa18cceb31c6e 0x91c18c861f0c42 0x1c1c6da81cb16ca 0x2c61485bb07c2) (w 0x6c00b88e08633 0x1eb43d7862117e2 0x72c1f083191fb2 0x2c2dd87071b6a)))) (q (q (q (w 0x3f0c48b8d328633 0x42c41ac8f09002e 0x1e5c13c8aea91c3 0x1ebc31088e10ba6) (w 0xc643dc8fd90f5a 0x2c383805f0b76 0x38dc5a988408633 0x1ea47f047978016)) (q (w 0x2c032811b0f2e 0x238403083e491c3 0x21043d748e18016 0x21bc4708fd91377) (w 0x2f82470c00b0e0e 0x3c9c1ac8f0900a2 0x1ea41cf82530036 0x1e5c30f86210ec6))) (q (q (w 0x109c8ac49c58016 0x39646224aab876e 0x6c1ac8b2d15cf 0x27141d486a904a6) (w 0x188430f8d2f0e0e 0x2c55587970ec6 0x46c3cb861f1376 0x2c38388e1132a)) (q (w 0x240c5a68b770632 0x156a3cbcca71b0e 0x1e5c3dc85ff0c02 0xc6434680350016) (w 0x361c4818b4d16ee 0x44ec56b455b994e 0x1e5e65387748bff 0x1aa47d983b71f7d)))))) (q (q (q (q (q (w 0x156c3cb86011c9e 0x240c5a68b770632 0x329c00587071b0e 0x156e770800a8633) (w 0xfa420d801b0ac5 0x25542af8e2b0f5e 0x1c1c3e089a1076e 0xfa420d85628c03)) (q (w 0xf047158fd90f5e 0x1f044d083b70c02 0x1a3418c855b0e0e 0x14e0298ca70016) (w 0x1d6a18cc4f90659 0x1eb2196c2db05ce 0x1844b346018e0e 0x180430f82e68f2f))) (q (q (w 0x22dc1de8ae691c3 0xee41db88770116 0x1d8c18c8ad50c42 0x240c7ed826d16ee) (w 0x2c6c38d2f0b76 0x22e57a8053194e 0x17fa1dcc00b0f72 0x1f469680170856)) (q (w 0x361c4818b4d044a 0x72c5b282470bca 0xf8434187071b6a 0x2c3dc8ca70772) (w 0x2c71b80531fb6 0x44241db907c80fb 0x1f47598ad50bba 0x2041dc800b0e0e)))) (q (q (q (w 0x446c4bf407d80a6 0x188430f8fdb0ba6 0x17fe1238b648b77 0x19443bc0bb0b29) (w 0x20403985ff116f 0x16ec18c897f12ab 0x187c31083b70396 0x14c01a868300fa)) (q (w 0x1ee465383b907c2 0x84a03ed0a10016 0x22dc3a885ff048e 0x1f4300421380e6) (w 0x1a0c19643b98016 0x1c1c2fd8fdb0b76 0x1eba196c61f0f2e 0x17fe1f0870717e2))) (q (q (w 0x1cc2ff887707c9 0x25fc1db81cb0632 0x187c01a90a10d06 0x1f41dc832d0c42) (w 0x22c0058ca700a6 0x158a03ec0530ede 0x1ecc1f4841b044a 0x157c02c89a1178e)) (q (w 0x17f435c88e10d06 0x1e5c38389a1076e 0x1d6a045c00b0f82 0x1c1c34688e105be) (w 0x2cb2196c00b0f82 0x5c7e183590b0e 0x158e3e08e768773 0x1a0c2b183b91e4d))))) (q (q (w 0x1e5c0458ad5065a 0x2684029876f194e 0x2c383807d0f82 0x2aba029c07d0ab6) (w 0x1f60298d0d0bfa 0xaf2045d0cf0f15 0x3c9a15eca310c6a 0xaf40458ad71e66)) (q (w 0x1a0c6c38903169a 0x2b543d686212142 0x1d1c36886b1194e 0x1f4029800b0e0e) (w 0xfb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,92367500042293),(5,1144050660432199899),(6,999919527357014173),(7,15089733908562725355524),(8,999919526551707802),(9,72846488553452171605598395),(10,1860056470931382327),(11,113261375897747),(12,113261375938718),(13,113262785314974),(17,1080970574069645424),(18,8670969634171584471212),(22,106663500726409),(23,810733705035423890),(24,12080996517),(25,121510263562434),(26,129758010237125),(27,13423018121),(30,5111716931693953180404876351537299),(31,995400533492850834),(32,106663500767378),(33,106663836401810),(34,109414427410578),(35,11953868503918762827842),(37,11275534473),(38,13423149193),(39,131954281685163),(40,7822293274650800529501),(41,614091105974102074569623560313),(43,15089778950057228369924),(44,8781708647608557986005),(45,7600896321918478827667),(46,3449191),(50,13691617436),(51,563006583974764585),(53,139650057699387),(55,14942214005766452543494),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,5030634339837538939477556066730105),(63,1333096279584350225),(64,8892389109851255054537),(66,69827377897575),(67,122607761547410),(68,105563922088088),(69,14020390286112150356027),(70,130306155331784),(76,28685426388334038499519787541704980108331926552580),(79,106663500767381),(85,2535581008154745324392071835992068),(90,10182981046451145187346),(98,131955422773452),(99,855786745148760218),(103,11437373174605322559519),(104,1582161660512826952449269436645382),(105,10256777031044749778965),(110,86871620378770),(111,954869236425367636),(112,122607761555607),(113,100066162565266),(115,115757045584086491657052185),(118,855784545655660693),(121,41210124826677110246065858751696650388),(131,12765570287405265018909),(149,14056689230934203318292),(152,3858156880637391879129872562009310750438457350),(154,69787045954232404243156014271750520836),(158,15385584476995955048555),(160,102265185853589),(162,1080992568865448047),(163,64079857652126527008161928),(171,828746454143139861),(173,12986931216839401267231),(174,115465402853033813606006815),(175,114856439230453770881949798),(179,115463853326510728799469599),(180,1693470570765942905),(182,7084378472408079827080),(195,138552692940886),(199,88521290514584),(200,105563922088092),(201,14020579443897663463516),(207,8707921669113622519971),(208,1342132618984276011),(209,126034132481866612198375459),(216,1071985918628880557),(220,1711436583582212125),(223,10773132750418941878306),(226,636374026570346760601007923363),(228,7121289991998452179101),(229,98967322140834),(230,98967590576290),(231,98967590600869),(233,8670956115125022998715),(234,1612358492499599401),(238,10846928735012546469922),(239,10847144907794660253730),(240,4612100382032457539620),(251,819750800968704162),(252,1035923583082487970),(253,1035927981128999074),(254,71335294317890093301997764),(255,1035927981531652258),(257,6490680577825688097965428208623653),(258,12175278980096028401733),(261,1116998264529788969),(262,139104864895028),(263,8781713157805858996423),(265,1575585775362624791202996050345456194633749180504989835426),(268,881484038617951225741583335492),(270,1049443179064270998),(272,8228243272802927886523),(274,71032583252144118314819770),(283,71938207566063035659657379),(296,1058459173606678686),(304,1342104578082299938),(305,4686036005155968368732),(307,1459212463790161989),(309,623991299749885082857206480954),(310,8670969634721742938284),(328,115463336817676664395079716),(330,1342104577746755623),(348,4371425195095725532393666776781342634942791686),(351,71335294173751263377039523),(354,11215908654132681343016),(355,11216124826914795126824),(356,11216124835161333678124),(357,11216124835161333661736),(359,71334150498142738969821340),(368,864788446912544936),(369,1080961229026328744),(370,1080969475564880044),(371,114912791199944),(380,17115575191171628675101793922918252548),(381,1603350193397997645),(396,1062978719441445059),(401,7047480482860056608904),(405,136355147055210),(416,115461049714214774791528542),(417,1603409575146987618),(418,6715425557287482589209),(428,927840490963058740),(443,136903426252981),(450,74961259993875254596665493),(451,614076294935477124259111960726),(453,138550612820089),(454,25502392397),(455,15532428756830967447572),(458,67103500542394934978904210),(471,4612100385331193749545),(472,11363577187812761837597),(474,1711436585461309485),(475,8892393622247377756318),(476,510087517877800338755245023353),(479,96718677764131257546375213),(480,8707921669112951423148),(484,122608164495519),(488,5030621960436740207756243849666680),(491,960756323050346804231322861572),(492,139101912670395),(493,112163139592373),(494,8117526771316173406363),(495,7637816842660053696670),(496,1135012671898730676),(497,14228742341),(498,9408924974309382127772),(504,579413671530262612657850040474),(510,9297996782744386895935),(511,8633995072433504403602),(515,68726657818669),(516,2535581006037317224051904484605958),(517,122106156644342787438133278),(537,76171477301774759427276868),(539,1148539963388158127),(544,13208440770560141221967),(546,819738703185780789),(547,1157531219791372454),(548,855787295844196525),(550,52178243255081260602010120081843200026),(559,9445602264933326889115),(569,41210956519377363284966835943816446072),(570,12027736557651680100423),(572,579420018538358008603005010004),(583,2039860),(586,136353737015348),(588,9372062987717371166783),(589,945862965659067162234245341278),(590,93095774477390448622878779),(591,7527140881267734954138),(596,12027664488512367419458),(597,1148549312122773662),(602,113263121064130),(603,126457663250626),(605,229253677752355),(606,208915598319661),(612,71938096881094993976311974),(623,1657386792661917765),(633,9408830389920308936850),(644,9298082356639026282652),(646,102266661683251),(649,1148554810351902895),(655,1603350194001715241),(661,13208364209366475874383),(662,1657386792527847503),(663,139652204839033),(669,1711436585125814331),(689,1148550412104114351),(690,106115154305177),(693,14228070417),(694,1878054926387961875),(700,120960977551519),(703,83418980899165915859558418),(706,126034132639500296744484900),(707,563016477834649641),(708,8892389100502855819420),(715,1860040527677186101),(716,9335110968720198451387),(717,8458651263486426340319734364782633),(732,846779546028302490),(733,23295492576455605095752116212732383414950492012712),(744,14647124667723489001476),(751,986391685037940893),(757,128106796474565),(763,1541606744826354489053728167034884),(768,1153061708514549982),(782,752167665607172152),(788,210470662604424519479910858758),(792,1715923141249335328),(797,195720317820963),(800,1720444884228071486),(801,17047683198),(809,9298240003518248247380),(811,96718677547956825963823129),(823,9408884439712907468966),(837,9371810782839703068731),(839,74962034712087604405026876),(841,227056332455986),(843,208915598811221),(861,14315177848892333588552),(862,136347965653087),(863,517250301749835605489713145393023891324932),(868,208915598368797),(871,117111142907997),(875,139104127639708),(876,3383607),(877,138554573168874),(878,1071985916682657962),(897,4605276765550311644441555680910001317462802438),(914,584377218714082317750443999394),(915,114855812059152071080288309),(918,954862088324022309),(921,1603343596932210761),(926,1715933587817988176),(929,10182981076687983411221),(932,1135039056016367702),(945,77077691974570931257827475),(947,235302065684530),(960,75264229323048209081565344),(969,14020088505352482988085),(993,76171182126835893051318396),(994,1720444884227596335),(1000,11584848046354197815322),(1002,14351864145614343290884),(1003,9298239993616939147348),(1004,14499438098204019703812),(1005,1769969080590188548),(1006,14647012050793696116740),(1007,14794586003383372529668),(1008,14794631044877875544068),(1009,15089787958356128956422),(1010,1445724206037213237),(1011,572015983461122086),(1012,3481897),(1013,3547457),(1014,767592344675951105516994478136),(1015,4169446090902021226537),(1016,15436030054),(1017,14315015698961427202052),(1018,1607854893543809118),(1019,14610163604140780027908),(1020,572019282264440900),(1021,14942204997467551956996),(1022,1720444882952659003),(1023,14351918195407746891782),(1024,3416427),(1025,14610172612439680614406),(1026,233103042428978),(1027,231453774987314),(1028,210015244394575),(1030,3219733),(1031,3252501),(1034,3252503),(1035,130306960498860),(1036,3186971),(1037,3219739),(1038,14027415752),(1040,3514715),(1041,9187239745015581425812),(1042,1603343596931948585),(1043,3547451),(1044,486442641329258546),(1045,3350821),(1046,3186983),(1047,567611759402302391572713949962158676770820),(1048,3252519),(1050,13624737991),(1051,1711436584052072507),(1052,121508518387863),(1053,3186987),(1054,71939757236704607479611579),(1055,11031450212346624000004),(1056,631424381922790167652928487592),(1058,3350827),(1063,3383643),(1065,954855485818429480),(1066,3449141),(1067,93090424349585941761245209),(1068,9150449850652828827709),(1069,2629943),(1071,9445818463007429746864),(1072,2941239),(1073,5111781307900025492770638806351934),(1074,3383611),(1075,3416379),(1077,3416411),(1078,1711436585461309493),(1079,9298154425228381888692),(1081,210564866211900),(1082,72543150154280957008969864),(1084,12885499968),(1087,1720444882751332411),(1088,229254751731762),(1090,3219781),(1091,14228717652),(1092,9445818460807802511536),(1095,3252551),(1097,3187019),(1098,3219787),(1099,12212041833064035303428),(1100,3318091),(1102,131955623403632),(1103,14094177265709348806766),(1104,3894668340097589801419176245870634),(1105,1896085269292834854),(1106,900826588974825544),(1107,3449173),(1109,3449175),(1110,14056842373115293614154),(1111,1053948976305422442),(1112,5111781309110353309970863294971972),(1114,1116999371088609400),(1119,3514721),(1120,9298023808193998921884),(1122,544994935116857380),(1123,11806208975238779543577),(1124,3481957),(1125,8080606256072827879579),(1126,3023207),(1128,1053962722549948575),(1129,3481959),(1130,20771418766623103065175181218470658098),(1131,7416419872882147139732),(1133,3481963),(1135,314470019054511216773187461173),(1137,126456052408487),(1138,927837192025522216),(1139,954869784503271508),(1140,927848187544453241),(1143,1148547113099509926),(1144,38387564223372722646269993),(1145,9187383865151929393302),(1146,227055728476210),(1147,106663500726358),(1148,71938096822548198619160739),(1149,11474167581912007639088),(1150,37783101291024319775170601),(1151,2711857),(1154,128656686538949),(1155,130857655943341),(1157,11252919251815344201797),(1159,1058466322244468931),(1160,96718234826097957422948393),(1162,116560313409685),(1163,1387144423317872681),(1168,209465488818238),(1169,762626076966171254961583095862),(1174,14228717689),(1175,116561118691392),(1176,210470662604424519480112185350),(1177,9298240007917838893258),(1178,1342130966160039973),(1179,4464382312605236477972),(1181,1071983717927633042),(1182,9150449851756030926901),(1183,37782916629923850497703956),(1185,4612194957624632320041),(1187,16644472884),(1189,1711436583985127484),(1191,2031768),(1192,1914091971288031279),(1193,76171182144862936817508547),(1194,192332247935616566865649901020925646724348096634192034),(1195,106663500726393),(1197,138551887888469),(1198,3137917),(1199,1245305),(1200,8633941017688607113279),(1201,1071986469458288813),(1202,8855509141296394911912),(1204,1085496718383702182),(1205,7600914342914527903902),(1206,1612350796187099174),(1208,7859249834636969795720),(1209,594280738954618922648581677114),(1210,7859249836836194402440),(1211,16644636824),(1212,1148521271623344298),(1213,122605748281490),(1217,1144036913919049874),(1218,64080669371927710689116244),(1219,17047478447),(1221,7822284278442500808763),(1222,8560194582591139291289),(1223,1720444882952609847),(1225,131957099831405),(1227,195720318378052),(1229,1711499815501144189),(1232,9445881514500852031647),(1233,77380661380312225830854819),(1234,927841590474686518),(1238,4686036005154961473596),(1240,11437373172956055117849),(1244,279798931323641768027426439172),(1246,138554169589859),(1281,119858847801396),(1366,855787295844130979),(1367,2031828),(1368,9150449851756031451193),(1369,864791196093849657),(1370,1638521),(1371,74962256307206961366515768),(1372,6752269527285920612488),(1373,67103463590368790980288686),(1374,3121509),(1375,207266331328604),(1376,14462598659850004201478),(1377,2089303612203088261587729672962052),(1378,2089281327771555914135819929124868),(1379,986402131136774339),(1380,986402131338100931),(1381,1711436585125814325),(1382,1711436585461358645),(1383,1720444884026351671),(1384,869299194237984922),(1385,1148538865957069002),(1386,1148547112361484495),(1387,623996741687014832859635843196),(1388,66498779238544706291056787),(1389,11363640238757300838436),(1390,1541626551262151142884897198227460),(1391,1062978719374139562),(1392,15532644931812305838116),(1393,1541621601013594069809542570573828),(1394,14499483139698522718212),(1396,138554573144173),(1398,77380144830941916288123055),(1399,1764723158218520291320311362822164),(1400,1062978720179642575),(1401,9187415407944057520297),(1402,136355616989353),(1403,999920078253678739),(1405,3088741),(1406,1148557009375576286),(1407,1067474072664383642),(1409,1148554810352320734),(1410,131404995747998),(1411,10805797016),(1412,3383659),(1413,3121515),(1414,4612181473215237333045),(1415,1630371791967707210),(1416,1085496718316355754),(1417,1153058407294771353),(1418,1121523314097201315),(1419,1630365194897940522),(1420,1071985917487964323),(1421,4612194984016065781833),(1422,2711877),(1423,495455339551440964),(1424,195720318345252),(1426,8117553783566612283539),(1427,1121523314298765478),(1428,4685954936513512489010),(1429,4169459615445604016169),(1430,7600842277073078861864),(1431,195719982514212),(1432,4787218176310778744712854840336548),(1433,208915598630972),(1434,4464621033075992297528),(1435,24093073464),(1436,3383679),(1437,32644797429120939409686569),(1438,16912679036),(1439,4464364296557258113044),(1440,1058467972921188506),(1441,15532721519394854182953),(1442,70730351788226115544826010),(1443,13208377722364716572713),(1444,1400655222199984169),(1445,37782289463146641447387161),(1446,3416445),(1447,3121529),(1448,1153061708514517182),(1450,31132865413871204544430121),(1451,4685981960860928294960),(1452,77380144655278989221634208),(1453,1860115304400543806),(1454,1720444884227965007),(1456,1603350194404778020),(1457,104466155413658),(1458,77682376290325531360313508),(1459,563016480049299512),(1460,544992184458739750),(1461,210564597424183),(1462,572023680512041015),(1463,3449209),(1465,3416421),(1466,572023680512278584),(1467,3416373),(1468,113262516822174),(1469,1153061707843354831),(1470,210015244443710),(1471,1148521271623344282),(1472,1071984270166646953),(1473,869297544769233046),(1474,623979815249787191905165213850),(1475,17047388286),(1476,196819494158374),(1477,196819964190790),(1478,563012082405703716),(1479,3121461),(1480,23891599365),(1481,7010587002960048537755),(1482,37782326334113491792052260),(1483,616566079247609626062098907298),(1484,196271349153854),(1485,1720444883556876367),(1486,986392784549527699),(1487,208915598811228),(1488,98959737905157),(1489,1148554810352296158),(1490,1558296054712688666),(1491,77378373754336014912389295),(1492,210019539738711),(1493,13208364209366475923529),(1494,7600914342914192294043),(1495,1582186424452580546205703156662278),(1496,1603407919570575428),(1497,1720444882952658999),(1498,1720444882482896951),(1499,230905831325788),(1500,13135135721761327120452),(1501,15348186521916783648809),(1503,1720444882482847799),(1504,14057472925446804701252),(1505,1148550411634417830),(1506,8781695141206379839646),(1507,1153061707239137463),(1508,77380661380308926490812592),(1509,9445818460806728736944),(1510,13135225823437870047300),(1511,869299193969451174),(1512,1071984270166581411),(1513,1085495069048692899),(1514,70126220762173494508462216),(1515,70126220802705891154796680),(1516,1117025214779031651),(1517,3984938108422833217577),(1518,4612167960218540089417),(1519,93090424327065744601137177),(1520,1711436584052072501),(1521,208915598762076),(1522,1071983718397690025),(1523,11806208973589176557600),(1525,986392784549527711),(1526,1338772745269375909803418336673796),(1527,115763945468106458602471492),(1528,8707723493685574607012),(1529,208915598762044),(1531,13208332681418425950249),(1532,208915598770261),(1533,120960574849045),(1534,767549120891854861372280422425),(1535,117571246064808974679588868),(1536,1603340847549096009),(1538,1612358492768493606),(1539,37783101313546716361220144),(1540,1657386792662171721),(1541,1607853793696514108),(1542,170980635459634),(1543,1035896640953155644),(1544,210015244632151),(1545,1004404981955256466),(1546,1720444884228071511),(1548,486442641329111076),(1549,210563725279268),(1550,195720250826797),(1551,1071983718196240547),(1552,140754602934383),(1553,1720444884228071518),(1554,13577312605488510672937),(1555,936859236566106183),(1556,138553297895597),(1557,11363464596172608708628),(1558,14020381282763132608604),(1559,1860040527677153333),(1560,114856808354489731648561244),(1562,3449143),(1563,314464276250909056229360156710),(1564,13208364209366475661353),(1565,1603340847884443689),(1567,15435874389),(1568,11363487116369903132708),(1569,108208159095515022501929030),(1571,1896069325300359218),(1572,563016481123303480),(1573,209465488818270),(1574,4686036005156035477596),(1575,210564866080828),(1576,563012083210747952),(1577,109411956125732189210689610),(1578,206716306726965),(1579,37782326334113491792052265),(1580,1724947382934183989),(1581,563016481458847800),(1582,4612194985665668808784),(1583,1053937981860438183),(1584,1711436584052023349),(1585,1603350194404778052),(1586,37783101322572609528234026),(1587,139104865722587),(1588,1148550411903025342),(1589,70730351788226115544768659),(1590,1711436585461702748),(1591,1148557008100139191),(1592,231454446207044),(1593,1612349146651091017),(1594,1720444884026400827),(1595,3481969),(1597,1071984270166532259),(1598,208915598770267),(1599,129758144053359),(1600,70730351788226115544473747),(1601,37782326356634788598030358),(1602,631421359313030172756741046430),(1603,3449189),(1604,1153061708111864030),(1605,1148557009912447198),(1606,7416419872882147139734),(1607,1148520721598955670),(1608,11363464597822077575204),(1610,77078319276470424458477755),(1611,1144042956669296749),(1612,15705358435),(1613,9408956492909703970936),(1614,102266795630643),(1615,1153061708514156719),(1616,6288170956947120013103123057229862),(1617,11437445232199628939305),(1618,986399931912011934),(1619,2031797),(1620,1053962167961600093),(1621,14056981996249688105033),(1622,544968543952085028),(1623,1720444882482815007),(1624,1040435979809480854),(1626,1040437629546848425),(1627,126458804101314),(1628,1040435979876753577),(1629,14228717655),(1630,881511234947454604767563907076),(1631,115461787773155301506318398),(1632,4612194985665668710460),(1633,37783101322573157069447209),(1634,196819964190758),(1635,981901272838471763),(1636,1080980467190964308),(1637,9445602264933326102577),(1638,12986931216839401283609),(1639,122609439637699),(1640,1085498367583789254),(1641,1058450378654703779),(1642,1720444883825385566),(1643,1058468521871622306),(1644,128107333361833),(1645,140202632265839),(1646,1085498367852232860),(1647,1736856),(1648,8892402629444485013660),(1649,209464213651524),(1650,1062978717293699247),(1651,11437233557518980358191),(1652,3252549),(1653,4650023916408029051942623704935856648451391492),(1654,1711436585461702747),(1655,71939609590682877617750162),(1656,4686036006805235810396),(1657,136905372475561),(1658,77379480572492335677833375),(1659,119860995530845),(1660,2271823013599736708748040867020806),(1661,1711436585461702716),(1662,131403384914083),(1663,210015244214303),(1664,210015244181535),(1665,11437481256048577101871),(1666,207265190436932),(1667,208915598319645),(1668,1067481766225600674),(1670,132507057873052),(1671,8560329686730864517286),(1672,11437553315291949621270),(1673,1040435979809579158),(1674,1878054926186668087),(1675,76171477274750962639601724),(1676,126457663250629),(1677,11275280424),(1678,1071985916682657955),(1679,1044957722989633672),(1680,1117012562744901725),(1682,11437260581316170539046),(1683,17047437407),(1684,819754099503210553),(1685,1693453527530406009),(1686,1085497268340744399),(1687,864790095776915513),(1690,15435849814),(1691,126458065084500),(1692,14630469717),(1693,210563054059570),(1694,38387010757986372278476850),(1695,16711123030),(1697,9187564030580252770440),(1698,28317832031714857941190544562782150670487830790150),(1699,138554371817629),(1700,114859537981652103437107245),(1701,1474612),(1702,14228553780),(1703,12482945082),(1704,14228602938),(1705,16912449621),(1706,16913170556),(1707,130857723322411),(1708,1878054926186668085),(1709,1148549309102055482),(1710,1703910586891928834940339568640004),(1711,1703885825068828578298268649308164),(1713,16912449657),(1714,16913465468),(1715,122608432717980),(1716,114912656949447),(1719,3137857),(1720,38386604799001366425411609),(1723,11806208974138999431207),(1725,1117003221728329884),(1727,1878054926790713394),(1728,7084410014100092207259),(1729,77380661380285835404099735),(1730,1085496715564769455),(1731,1693459025088544889),(1733,1878060973500547109),(1734,14295203926),(1735,116556756148308),(1738,9371765743541136859193),(1739,3137851),(1740,1085496718383702214),(1741,120960977592474),(1742,128657827389637),(1743,1603340845535633449),(1745,209463542431794),(1747,202317723713613),(1748,9150639029325103300719),(1749,1769964133459124247),(1750,113261375971486),(1751,139654889177183),(1752,93090424349583742737989661),(1753,1896069325031907378),(1754,1071986469458256035),(1755,12885598272),(1757,63144699026110621330755484294800957490),(1758,777493448171761139395330531378),(1759,544968544220520489),(1760,8855310942778535420013),(1761,136355146301539),(1762,136900472635432),(1763,9371810782839703584831),(1764,139652204838995),(1765,991249),(1766,102266125508775),(1767,98966247743540),(1768,9372026982009962094644),(1769,209465488687166),(1770,98966449619093),(1771,9187528014427953094850),(1772,34156139193601260115107881),(1773,230905831325756),(1774,4169446102448839639090),(1775,1751954682080706564),(1776,544994935116832809),(1777,93696436785893249061896230),(1778,1062978720179380399),(1779,631424381664594305662957502622),(1780,130857723322443),(1781,1071983718196240559),(1782,1657439573716639852),(1783,2072824),(1784,4827691387954879765471482304831651),(1785,71939609532131683140452521),(1786,11806208975238712434713),(1787,1085497268340482223),(1788,72241988691608263229661343),(1789,1148538865957027999),(1790,131955624050800),(1791,12175256455500821782597),(1792,12175351037690066329669),(1793,945890769034245210116815806546),(1796,1117005968963780728),(1797,71939646596752218285998242),(1798,1121528811856863416),(1799,954863184950042678),(1800,4612068860133399478297),(1801,1153061708312879263),(1802,115759333264081156944863273),(1803,1148547110146531482),(1804,139652205445246),(1805,8707921675158453280930),(1806,13208364209366475989071),(1807,1058450378587496602),(1808,1148550411634155686),(1809,77682892884760977926348992),(1810,1711436583582261301),(1811,1153061708312879287),(1813,1148550412104114359),(1816,3121473),(1817,37783101322573157069398057),(1818,940910601334190783687191593080),(1819,1148550411768807614),(1820,1080969476504428716),(1821,1148547112294277310),(1822,8080606259921722556562),(1823,896282853212880934),(1824,636374026533547846395690778760),(1825,1720444883825385534),(1826,1878069771674411068),(1827,3984960626420970070057),(1828,1085498367583641769),(1829,10403119255),(1832,1153061708111863998),(1833,1153058409979240617),(1834,7121298996997744017558),(1835,1387139475112747028),(1836,9408713264989821378611),(1837,1040437629345521833),(1839,121506840690840),(1840,102266259726501),(1841,1896074273907949618),(1843,981897982089142466),(1844,8855491124149307170868),(1845,851279295821291666),(1846,11437274093764252966950),(1847,544997684500004920),(1848,11363685296194319745077),(1849,1040442028197167250),(1850,23891640325),(1851,1153061708312879279),(1852,1153061707843117231),(1853,1153061707239137439),(1854,1071984270166581417),(1855,132506654728361),(1856,15532464787827211018276),(1857,9298158932676165722259),(1858,112162871140533),(1860,1630365194897940554),(1861,77380144857966264442167465),(1862,8560325192478562525320),(1863,107605761446326966176481300),(1864,6789221562228831101064),(1865,14093884491595489140783),(1866,57430913249739798144680103),(1867,32644797429120389653872681),(1868,563009333962121289),(1869,4169459615997574684745),(1870,72544183289042120399831125),(1871,990912328102273171),(1872,14056711752231344865312),(1873,93096586134132991183880316),(1874,563012082405703748),(1875,14462751801482010001480),(1877,195721459228708),(1878,986391685037899923),(1881,1058467972988494019),(1882,1720444884227645487),(1883,14056981993498090053673),(1884,563009331411722281),(1885,855786744746107034),(1886,130857655943277),(1888,11363464596172743024660),(1889,1720444882751332407),(1890,70124486750212318741995656),(1893,6641602579141110317219),(1895,1720444882952658975),(1896,210015244263455),(1897,1720571878760570927),(1898,1148524020133863590),(1899,563012082405646409),(1900,11437233557519181594646),(1901,9187415407943923081352),(1902,1153061708312879291),(1903,1148550412104114363),(1904,1148550411902787771),(1905,6491123774564741343056225133461536),(1906,7859218298442515480729),(1907,954862087989067925),(1908,855785096552456355),(1909,1071986469458370723),(1910,11437553318590417379366),(1911,1711436585125765173),(1912,210015244574799),(1913,96718677764131257345040425),(1914,93090424327065194845323289),(1915,37782916625420250870333460),(1916,122060488286283),(1917,1148520721666203814),(1918,11363757335096324431908),(1919,11437553315291949621286),(1920,959351393294139539),(1921,9150409311109021220904),(1922,100063880609846),(1923,1071983718733037726),(1924,927847088032825408),(1925,4612194960923368529961),(1926,616566682197683740852770996277),(1927,1035941175671111782),(1928,1044948926493917320),(1929,98967321829435),(1931,45943793218730637587292210),(1932,131405465313438),(1933,70125113957525223174881433),(1934,70125113957525223174865049),(1935,594269253494993049502416805938),(1936,9187518994583979081924),(1937,9372081032906099441784),(1938,8560244123836442230920),(1939,1135020367473262716),(1940,29621708139352918076047401),(1941,8855513644349823500479),(1942,16913473660),(1943,2039932),(1944,1153061708111528111),(1945,1153061708111470767),(1946,138552693194839),(1947,1076482920313839767),(1948,130857655943211),(1949,5050889501158213557734320394002586),(1950,9298023808193998979221),(1951,1071985916682657967),(1952,855785096552505513),(1953,1135029166586626245),(1954,16107839691),(1955,9298239999120672194769),(1956,8191345281054673428652),(1957,70126183976784384342171844),(1958,126457259802709),(1959,71334740848004541286244489),(1960,74962108737778321544700024),(1961,8634067138823836876949),(1962,195720318345284),(1963,113261375897751),(1964,1153061707239186583),(1965,102265051635863),(1966,1080966173539803194),(1967,1080962875004919860),(1968,4827755765672994872631162500858019),(1969,8191340768108593004690),(1970,7084410014100092207255),(1972,4612172461069388365874),(1973,37782916801080429829070898),(1974,72544035634020339384057906),(1975,1053963822665654466),(1976,102266796671027),(1977,8670956116225205797063),(1978,1040427732599865507),(1979,1878069771338522683),(1980,4686035996358868475963),(1981,4686036004055584088123),(1982,8523323606392395554974),(1983,1541606744826354489052078899593220),(1984,1071984270166974655),(1985,1071984270166646959),(1986,70126220762172394527023240),(1987,4686036005156035239995),(1989,9187564047074940674239),(1990,9445854489602808078513),(1991,10404224894390134603803),(1992,864788446912536744),(1993,122607896027295),(1995,571994493996662073095202496662),(1996,873787398823288983),(1997,1873567271356948535),(1998,9187383865151929393300),(2000,1153061708514443471),(2001,11031495253841127014404),(2002,819548647207832387062027304964),(2003,60755311630180695435149465),(2004,60755311657202292796670105),(2005,72845197051658138817970329),(2006,9150512908747482054802),(2009,120960977461407),(2011,1148544913472209071),(2012,1121527164602491046),(2013,7637866384454172639403),(2014,119860459299015),(2018,927846539149631651),(2019,1116992771199557683),(2020,210563859537958),(2021,4685968447312394436646),(2022,1076460377775333538),(2023,208915598762069),(2024,1148531167496462499),(2025,9372026958920352137279),(2026,77380661222659848177696918),(2027,103915929772194),(2028,1153061708514418895),(2029,121510733455532),(2030,8781695141206715383966),(2033,114856808336475333139079270),(2034,7453376426268763111570),(2035,869297544769233062),(2036,1116998823212146854),(2037,563010433741979690),(2038,112163139592379),(2039,1153061707843092655),(2040,1148544913472151727),(2041,1148544911525994665),(2042,8781708636061336690855),(2043,1148548761762881719),(2044,77078319276470424458477760),(2045,1148544910922014895),(2046,114912388505794),(2047,594281343638898662748470952072),(2048,77078319276470423384490174),(2049,113261375897686),(2051,8855256880339204530230),(2052,623987975572856566946932818075),(2053,70126220802706441380372646),(2054,869298094726373530),(2055,8818588629354134683806),(2056,96718677547956825762471968),(2058,7010591510957521100953),(2059,1148531167764930743),(2060,855784546259771542),(2062,1148557009375183023),(2063,14056698240332883968026),(2064,37782916638932699019886618),(2065,70730388551099426396192927),(2066,5030517960476306921193488325591202),(2067,70125519893996081396629640),(2068,6936804533563641110676),(2069,1148547113099706558),(2070,1085498917607686295),(2071,1053963273782206618),(2072,72846303896839356083912840),(2074,4612194984016065642538),(2075,118477608298068373619736582),(2076,544996034964029478),(2077,139654621364350),(2078,12215083159),(2079,777501304935034428973220593690),(2080,102815747006615),(2081,8892402629446632571036),(2082,1071985918763180234),(2083,999919528095088794),(2084,9408924974858399916207),(2086,623994323982949522102007922741),(2087,14020480364701767532597),(2088,5030631863653494694638757029068826),(2089,76775645036653653402173598),(2090,76776087785534669865943166),(2091,10201251925),(2092,113261375897721),(2093,4612172441275964235802),(2094,918840439406518426),(2095,16107864176),(2096,810731503931039785),(2097,11585118262331840045098),(2098,76170960522688434302558316),(2099,9371900854832117121176),(2100,74962256307203669542961260),(2101,139654083772511),(2102,1612349146650951747),(2103,126452360855647),(2104,13873068564792917426282),(2105,873798943896707223),(2106,1711499815500619836),(2108,77078171589916297077833886),(2109,1148547663123570861),(2111,131407344656581),(2112,14020606488586916700220),(2114,3137899),(2115,116560715472954),(2116,15704465514),(2117,631425591512845717163849801911),(2119,1053968770869780564),(2120,131955623329875),(2121,1612349146919657510),(2124,9372062984418702459000),(2125,11585118262331840045082),(2126,113949892610832177403240516),(2127,15385719596536963022916),(2128,2031816),(2130,8855274894738653503546),(2132,76776087785532469097693352),(2135,129758144225455),(2137,623992510446646178358049579076),(2139,524942796319785777881630122034),(2140,7084387493899240202298),(2141,7600896323567142273179),(2142,76775977100566077822804142),(2143,1745048),(2144,9150413822957670613128),(2145,7600932352364429688953),(2146,114856808138313647308800092),(2147,7768757147452601521989079912128572),(2148,864793395117137981),(2149,990912328102264981),(2150,4464621031424040296501),(2151,864790092890742843),(2152,4686036005156035461207),(2153,76171477301772560404021316),(2154,8670897547437199876254),(2155,1153061707239121071),(2156,138551887888505),(2157,139652205052030),(2158,116558433779785),(2159,114857103286218826661691484),(2160,14094456492185049096302),(2163,93701048998901009083236414),(2167,1135006073419169829),(2169,1716000116324532292),(2170,14832672962),(2171,14094366420192501686378),(2175,16644743220),(2176,986401579770011795),(2178,139654620708959),(2180,589330793994154389098380648603),(2181,8781713157804248031390),(2182,94905288791508336031121434),(2183,9372026984762097385631),(2184,1607853793696243765),(2185,71031550027285117208395922),(2186,51082945752491039426510984),(2187,779216205366214819),(2188,12214804534),(2190,7600932352364161155193),(2191,9408902456310238666908),(2192,55617081735402543207702664),(2193,5172598827662191161713734290989203),(2194,14020480361403232469045),(2195,986400480124199067),(2196,6369414459848786694579663816376346),(2197,10404369016175146000402),(2199,1135023666812919866),(2200,106663500800151),(2201,13577366650333441122352),(2202,7600914343464887763102),(2204,927842140230459543),(2205,14020390289414376366172),(2206,4300346259357100267581540548640827),(2207,1135039061720694877),(2208,1135033564162474077),(2209,1736904),(2213,1040435979876753583),(2214,7600900832114974679198),(2215,1053958869426716765),(2217,1736885),(2219,181),(2220,1058450378587398298),(2221,14020088508102268690485),(2222,15385080012813586153514),(2223,8486367065098930667583),(2225,76775645036653652596768914),(2227,127008559980710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2345425 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf62128d1d00e5 0x42843418eb91659 0xaf47848f2706b2 0x1784310876309f2) (w 0x329c2fe802515aa 0x1c1c36a86d10d62 0x343403e811b0016 0x118a03ecaaf00a6)) (q (w 0x1ebc005432d86f2 0x1eb430f90590836 0x1d1c03e800b1342 0x14e005870700a6) (w 0x28fa03ec3e91c6d 0x453c35b853b1f9e 0x28ca2adc193225e 0xac4fc89a719d6))) (q (q (w 0x281a2ffcb730432 0x433c35b86491922 0x2dcc10c85ff0116 0x361c697890316ee) (w 0x326485084b90d06 0x5a22ffc0530ee6 0x358a0b4d0a10d06 0x5a44818b4d0bfe)) (q (w 0x192621487ae8bff 0x2d122ffc5ff155d 0x165a35cd0bb0036 0x294c4fe87978ace) (w 0x245c4f2487794a2 0x17fe6f785fe916f 0x1be40da89a91efd 0x142c1e283bd0d3a)))) (q (q (q (w 0x1adc5878eab1722 0x30740af8bb117e6 0x259e8a78a9a91c3 0x1a3a496c7731259) (w 0x281c4bfca47077a 0xba42cd49959536 0x283453e8a2513e6 0x2d345f1859b9526)) (q (w 0x242446989031a5e 0x269e6c389010db2 0x9bc37c899f0bed 0xac285813b0d3a) (w 0x1adc755813d11c2 0x326410c815f17e6 0x240c4008b4d16e6 0x17942ed84db1b0e))) (q (q (w 0x234c4818d2f0b36 0x361c48086d91212 0x3fdc4ca8389134e 0x1d0485086830bef) (w 0x2c02985ff0f72 0x9144b546f9994e 0x46c29280651662 0x17941d089790bb2)) (q (w 0x3aac5f183a9035a 0x358c310861f17e6 0x33ac0dd899c8e83 0x57c7558b91128e) (w 0x57e5a68b731932 0x1d048448d2f0b36 0x428425c86832112 0x2dcc5a688d30db2))))) (q (q (q (q (w 0x5a448189091202 0xd43a785ff00a6 0x1be43d487b90e8e 0x1a720b4caaf0016) (w 0x8d4449869b1c02 0x4ec137839f0fe6 0x3aac015850b0752 0x2f8c5d88bf30d6e)) (q (w 0x4ee65381688057 0x17dc38988411c6d 0x2c3b785ff00a6 0x240a0b4d0a10d06) (w 0x12e48448d8702be 0x57e02990a10d06 0x17fc0af8c9f1e4d 0x188430f813b0ede))) (q (q (w 0x38da09dc00b02d2 0x4ec557415f8846 0x360c7ea413b8ee6 0x4ec55741698846) (w 0x14e02990888277 0x39da137cc210279 0x416400587c10e2a 0x14c137861f0c42)) (q (w 0x358c005813b0f82 0x1c5482c40538ede 0x2f1c7158fd90c42 0x240c3b987c11a56) (w 0x2bd4005813b00a6 0x1f481f4053955e 0x1f62ee877301fe 0x7f43b983e10425)))) (q (q (q (w 0x4ee3a78747006a 0x27c4109c9170929 0x326c1db813b04df 0xc6403e86210f52) (w 0x2ddc43388370bca 0x2a9452583ad169a 0x1f63a38707146e 0x201c11f8571107d)) (q (w 0x22d448c819d011e 0x437c450825f1b6a 0x25642f28fdb044a 0xbac1f48a991322) (w 0x38220ceca371416 0x2b542ee9109215e 0x6720fec31903fa 0x31cc5c4829d0ee6))) (q (q (w 0x18d43418a5d0946 0x10a4704419d94f6 0x328c511842b0a17 0x7f40ce89f11a5a) (w 0x1d3c3838a371522 0x1f4467885d006a 0x292c54c87470016 0x2a646348053154a)) (q (w 0x4ea0cec00b00a6 0xad41238fdb0782 0x29742518b8903a2 0x29ec3a887470d06) (w 0x16ec18c89548277 0xedc01a83e10396 0x1a343b987470c42 0x1ea464d83b70276)))))) (q (q (q (q (q (w 0x1f4467819d0c42 0x2a643838a910e8e 0x3d4203ec00b00a6 0x2a945a6853b0d62) (w 0x4ee029800b0c3e 0x328c0cecaf513e1 0x10a4511813b10ba 0x2c64d8a4b1522)) (q (w 0x1ac46ab413b80a6 0x2d34433853b0722 0x4ec3d741fd875a 0x2a64383807d0c02) (w 0x1f60298a370016 0x246442a8af504dd 0x28dc52583ad17e6 0x1f603e8053154a))) (q (q (w 0x288a09dcfd91c11 0x1c543d742479946 0xc6671b8c9b04df 0x34b203ec07d155d) (w 0xecc74b43c19a1a 0x106c09d459b85e2 0x1f43e08053083a 0x1f43e083190016)) (q (w 0x1f66f780530016 0x4e27b801307a1 0xc2c04881591589 0x24f46418e6d087e) (w 0x26dc4ac8a0b10b2 0x1fac3b98a4b1446 0x247c2b88855186a 0x17945f18f691232)))) (q (q (q (w 0x2cea0acc6b70c6a 0x282c42c89f1127a 0x1945b281c50382 0x46c1cc839d09d2) (w 0x2bdc2ee85db09e6 0x149c1f4815f02b2 0x1d1c0098a990d6e 0x4e21284271c12)) (q (w 0x29ec00982e90929 0x57c5118aa51522 0x2abc005805300fa 0x56627b883c8027) (w 0x109c70480131fb1 0x14c005807d084a 0x2d34400802a8027 0x4c71b402b96e6))) (q (q (w 0x104c71b40138016 0x4e03e800b0026 0x109423982210ec5 0x327a0afcc9b0e2a) (w 0x6720e2cdf70e8e 0x282c56589191686 0x292c5528a990d6e 0x4c64d81c5194e)) (q (w 0x676029800b00fa 0x6743e08c9f00f9 0x14c00580131936 0x1094213813a8027) (w 0x407209dc7b90f62 0x4c09d8c9b084a 0x4e005805300fa 0x192029c5150bc5))))) (q (q (q (q (w 0x1f608c801709d2 0x4ee0b5813f2175 0x1c20cec7152269 0x2fda0e2c4271d06) (w 0xc662518ca310c2 0xe6638a841b0f65 0x29f2123c2471521 0x1a9a1e8ca6f0b4a)) (q (w 0x11ce27b800b0e3a 0x24cc279c5230bb5 0x2c38e84f708e6 0x5042ca44738026) (w 0x16ee7d4895e8b4b 0x1e9c845844b089e 0x113e03c87d30897 0x17de268804912bd))) (q (q (w 0x113c3da85430a9a 0xd434386890016 0x113e00984730db6 0x112a239c049184d) (w 0x1342225c7d3083a 0x2b7c25b421f843e 0x163c143827909a2 0x1240c580fd08b6)) (q (w 0xb64062895f06f2 0x1c7c82c8fdb0bf2 0x87c88b40fd8f6a 0x1a940388065006a) (w 0x4547a284f10d42 0x17746fd84b7023e 0x1c7c82c80fd1d66 0xb6422d40fd8f6a)))) (q (q (q (w 0x1f4c22580fc843f 0x4c3448687089e 0x107479340fd8016 0x5d43da42798836) (w 0x17fe19c91188897 0x1ae4300c41b0f69 0x1772346c5fd0bf2 0x2c34686a58b4a)) (q (w 0x3f436d8035089e 0x1ed2346c0130fa6 0x1f4c005868d083a 0x11cc32c468d8026) (w 0x246402e87f112be 0x17942fc8789018a 0x1b6c01a8ae91932 0x1b8c39480770d4a))) (q (q (w 0x113c34386890d1a 0x4c07e86db006a 0x13c482240fd9ac6 0x424468a8a20889f) (w 0x2a3c8a08b9e8d1b 0x5c00c8dc08d4b 0x3f607e8aae8df3 0x29223a0c8ff0589)) (q (w 0x1e347ae86c1075a 0x1d3e4818b4d0f12 0x1d460b7817901f5 0x153436d80350bed) (w 0x2ac22fbc71d0a86 0x17943a787790ee6 0x10740ba842b0bba 0xacc34485f720b2))))))) (q (q (q (q (q (q (w 0x1a1c07e87b10f5a 0x3f6557800b0026 0x358a2fbc4f71265 0x1dcc50640fd81fa) (w 0x422c3da46878672 0x1d8e27b89068e9f 0x1ca3d9c63d18a5 0x280241ed10b2246)) (q (w 0x15948004841a24a 0x14542ee48618856 0x23860518c810bc6 0x23fe03c80770e51) (w 0x1eb24aac5490e51 0x16c44e1495f8f76 0x3f24caca1712d7 0x10ac3da40fd9bde))) (q (q (w 0x26a621487b4934f 0x287a1efc07907bd 0xb1219fca47067e 0x14a411c890b9216) (w 0x27162a484fc9377 0x27944f3879713b5 0x1e5e4f589ed0c7a 0x28ce02385570e7d)) (q (w 0x2aae15d86ef18a1 0x20fa558cdb314f5 0x66449a846d013a 0xfac1c98391100e) (w 0x26444ac8a2305e2 0x142e28587b488db 0xeb429d83eb203d 0xfa43da483f85e2)))) (q (q (q (w 0x2b7e2f88f6a958b 0x3822573c3ad08d9 0x292c575c41b083a 0x21945b0895115ce) (w 0x246c489874f190e 0x1e2486985f71232 0x2a4431a85e5089e 0x2a943608a370d22)) (q (w 0x292a227c7b5153e 0x288c41f8e090836 0x17743a780ff02ea 0x2c3da844f15aa) (w 0x2a7c55286c1146e 0x1eb2227c0fd0026 0x113c3cac00b0f2a 0x142e4d3850a95cf))) (q (q (w 0xeac55888690725 0x29b454886351416 0xfac17880ff0ede 0x292c51b850b1446) (w 0x2b9c56a844f0bba 0x113c3b880fd0016 0xe4e005844f12be 0xfb408082ef2041)) (q (w 0x15c3f1800f037e 0x14a46ff889b1056 0x1cdc3d9850708d6 0x31dc46d823b16c2) (w 0x319455582c1190e 0x314448c891b1a2e 0x2564552853b075a 0x1b9431a89b71322))))) (q (q (q (q (w 0x40654c86b31522 0x8041c98a4b0f2a 0x4c54f8a370d12 0x8320dfc0fd0b7a) (w 0x1ecc46e88270fa2 0x17742ed80ff09b6 0x2a643598a91037e 0xe4c5258101158a)) (q (w 0x16f454f86890402 0x2c00980fd146e 0x2ce0598930837f 0x1ecc58b82691375) (w 0x246c64388db16c2 0x10cc63685071232 0x1acc39c8737154a 0xb0654f8a990dca))) (q (q (w 0x50420e816b08b5 0x6b41b783a9062a 0x246c5b08e3519f6 0x2c3c46c88db190e) (w 0x17942ee85db09b6 0x23b439c82b70582 0x28dc10085bd027a 0x2a7c54c86b30dca)) (q (w 0x2a44160caa5086a 0x2c1c981bf1bde 0x6fe07e80130d12 0x192c236842b2001) (w 0x2aac643886516c2 0x14ec1d689191226 0x28dc54f8aa50d82 0x292c54886350026)))) (q (q (q (w 0x1c7c38e8e090d22 0xc5607e81bf0016 0x21a43e8436f98ce 0x29b45118ab107d6) (w 0x3fc0b9876f043a 0xbac1b785dd1f66 0x4c3448a371416 0x38245258a910c6a)) (q (w 0x6fc005871f0e3a 0xc543b8831501fa 0xc546338100862b 0x28dc34482011496) (w 0x16f407e8013153e 0x10e41d889b886df 0x9a410687d107da 0x23b459087390e6e))) (q (q (w 0xa2c6438855104e 0x1ca446c88dd1002 0x136c2a48a6d0f66 0x17742ed876f01fe) (w 0x2a444c8895906de 0x2a6435981bf0dc6 0x1a241008a4b0202 0xc542de8a9f146e)) (q (w 0x2b0a080c0fd0026 0x8364a886590ae6 0x26dc4ac8a7b1ed2 0x17448d8a910c6a) (w 0x6d436087891232 0x321c5b0815505d6 0x1b043c48a911232 0xbe218ac013153e)))))) (q (q (q (q (q (w 0x2ac44a8865905ee 0x282c3b98a6d14f6 0x246448d805d062a 0x26dc4ac85e50f12) (w 0x5543718a910c6a 0x2c38e871f1c12 0x2a943608a37037e 0xbde07e8013153e)) (q (w 0x246c02e820d100d 0xafc1d4878b1232 0x29ec51182d905e2 0x22d410e8065032a) (w 0x4540b984f10d42 0x3acc2ee85db023e 0x256455286c105ee 0x1a2451b8a9f136e))) (q (q (w 0x1b8c54886350026 0x1c7c704841d02aa 0x2c07e81bf0e3a 0x1eec3d8420d8202) (w 0x1c7c704841d041a 0x6fc07e800b0e3a 0x9a4485420d8202 0x123459087390f66)) (q (w 0x23ac46c84a712a2 0x377440288291186 0xbc42b388f5100e 0x1dbc5118a6d14f6) (w 0x80400585bd18de 0x1b8c54886350d12 0x28dc0808435037e 0x2a7c1068a990d66)))) (q (q (q (w 0x83416080fd0026 0x4c00586890202 0x178a07ec0fd1522 0x282a080c5db1072) (w 0x23fc4d041bf866a 0x285c18c89e4841b 0x450a15fca3f14a2 0x3f43b580fd0cfe)) (q (w 0x29a437a8a708583 0x296437a8a6085ef 0x32fc2458bcc85f3 0x234c5b989290f3e) (w 0xc5664c8bab119e 0xc6653f86f514ed 0x1aa1b7c5a114ed 0x256c53743938eda))) (q (q (w 0x43dc37a90e08763 0x10ce42989e687db 0x1f5c04285a114b5 0x1efc5e344398e92) (w 0x11b63b680fc889f 0x294c53186c11d31 0x1a345dd448d94f2 0x9e2283c9ef1442)) (q (w 0x1efc3d887ad0e3a 0x142e8528a3a84f3 0x1a3661288cd1871 0x298a3cac48b14c1) (w 0x1b9454e47bb9636 0x1d443a47e3828a 0xb048544827808a 0x10e470c482b88da))))) (q (q (q (q (w 0x148c37048399aaa 0xf461e889d690a7 0x20e634282c11071 0x2aa243ac079221d) (w 0x250a466caa10dd6 0x16b452d48dd866a 0x3f441c882a9217 0x29ac89e8a2c9057)) (q (w 0x28241d78a489073 0xebe51a89ef227e 0x24c650082eb1e3d 0x1e4a4adc6850b3e) (w 0x28a44fc8b431232 0x1b044ad912f13be 0xebe3428839075e 0x3ca24add1431aaa))) (q (q (w 0x27bc5048a4905d6 0x257e31a8a352122 0x11b4160844f12b5 0x30824adc82b01fa) (w 0x28d44af85070f7e 0x166c50b45078c6a 0x257e51689ff13ca 0x28044f3859b1431)) (q (w 0x1b0431a868515be 0x3dc428386c112be 0x141e07e868512e6 0x32823f7c7ef1535) (w 0x1fbc13c8a4d1692 0x28342b3833503ae 0x29bc4f98a7d144a 0x1a142838a391542)))) (q (q (q (w 0x20ac16080fd2286 0x9e6236895b1ee2 0x9e204cc3eb0131 0x39b213cc0fd0ed6) (w 0x30fc533450791f6 0x1ac3428f4c8fdf 0x28c42368a6701fa 0x1684533482b84f2)) (q (w 0x113c19a8a1c91f7 0x28144f5849d1286 0x295c47d8a7492b7 0x246442a895b0d0a) (w 0x2a3c07e914118c2 0x20ac5498a310582 0x1dac13c846d140a 0x167c50b427981fa))) (q (q (w 0x11b635988f08583 0x29da415c59f147d 0x27142f148f18b3e 0x2cac53b49a1803e) (w 0x269e5008a4113ce 0x3f607e876904f1 0x9e607e83710f05 0x11924ddc51b0ebd)) (q (w 0x1e0a51ac1510296 0x148c4dd4a8f81fa 0x26ec51a86049377 0x298c31a82be9377) (w 0x3de452242bf945a 0x28c45498a9520de 0x2ac63088f78946b 0x29bc5388a63147e)))))))) (q (q (q (q (q (q (q (w 0x2b9e2cf8a18958b 0x419a57ac37f19bd 0x1e0c57cc37b06fa 0x2902580c76d01fa) (w 0x246440385671e2e 0x2c8e6a98b1ba276 0x353a562cac51459 0x2bd65628af500d6)) (q (w 0x1db407e87830bca 0x2ac44fd4b019602 0x2c8a558ca01141a 0x3842558cab105d6) (w 0x293c4ec8a0f05d6 0x276631a8ab11552 0x12dc11980210399 0x350c26a855f0ea6))) (q (q (w 0x1d4e03591430092 0x2762558cd4f1589 0x1df47a18ab10ea6 0x179407e8ac50eda) (w 0x1d4e58087c91852 0x1f243a985e51469 0x1f2413c47539602 0x2be43e48a8e84f3)) (q (w 0x18d46d1427984f2 0x283c17585f117c2 0x28ec5388a4f1b92 0x24944338dbc93b3) (w 0xbac1d683ef16fa 0x28b45318a3f13fe 0x1d2c3544a3b93b2 0x443425b8235099e)))) (q (q (q (w 0x3acc07f84f705d6 0x3d0c2ed8ab10dc6 0x123c87083ed0bba 0x450c4898b3910ca) (w 0x1e0c51d85f12276 0x9e43a980fd13b2 0x356449249d98eda 0x283431a85670ffa)) (q (w 0x2aa453e8daf149a 0x9e44ec8a3914de 0x450451a49d98eda 0x276613c89d9146b) (w 0x2c41c7c38f0269 0x17c457a4a8f8692 0x28921bbc3771476 0x35641788a0d06c2))) (q (q (w 0x1ff44938925100e 0x36bc52686350ace 0x28e45378aa914fa 0x9e43a98a3506ee) (w 0x3d1c26c427993b2 0x1d4e02483779e86 0x10e621c89d999be 0x1b0431a82eb15bd)) (q (w 0x29c45518a7f141e 0x4aa21cc50b0872 0x43141d983370162 0x3dc45048a2113a6) (w 0x42a407e84388a17 0x237a21cc2790eda 0x237e5548a7d1b5e 0x283431a8a6f1472))))) (q (q (q (q (w 0x9e43b68439119a 0x14541ca42798fde 0x6c7b189c500c2 0x2c3c5344395802e) (w 0x159c5878a768873 0x246c40388db0872 0x3dc426d855b1232 0x5d420e842b0bc6)) (q (w 0x1ec43b68f2f072a 0x2e8c64c87bd1fb2 0x9e458187150dc6 0x12343a98b1a8873) (w 0x421c2b389311402 0x17c489d8919100e 0x20e44ec9142919b 0x353c175848e9263))) (q (q (w 0x10e407e8931119a 0x1d4c24e48cd8c6a 0x23ec42a89cf14ae 0x29d448c82eb1c22) (w 0x299c52286a5140a 0x10e407e88cd1462 0x1e0a24ecf2f0eda 0x3f413c849d0f7e)) (q (w 0x29ac4a189e48d4b 0xecc5ef48cd93fe 0x34940eb89db137e 0x215461a895b1246) (w 0x3dc42858b9f1232 0x25cc46685f112e6 0xcc41b8837b06fa 0xfa422784390d4a)))) (q (q (q (w 0x9e424e87bf0f62 0xcdc4e342799e5e 0xcf45fe43718666 0xdf43c1443985e2) (w 0x12763eb8a70889f 0x272c32b885b0871 0xcf45318a3f142e 0x262c50b8a3f1396)) (q (w 0x195e1ef87b48a17 0x135c26c8d190a9a 0x42042cb89128d4b 0x27fc51f83ad211e) (w 0x37247318a9c91f7 0x24644898b3907da 0xdc419e89c087db 0x256e1bf87829263))) (q (q (w 0x2c6058833715dd 0x42024b9c57317fd 0x28d65358a691956 0x28ee6fa885b1361) (w 0x285a558c6b31d35 0x298c51f89cb0872 0x31d46cb87d0958b 0x1da413c4aef87de)) (q (w 0x2bd66d1913a84f3 0x335257cc0932251 0x1c043d14b018c22 0xde478e47a387ea) (w 0x17c46d18c609647 0xa1c40b4b2d85d6 0x11ee23d8e66902f 0x352a598c5031bfd)))))) (q (q (q (q (q (w 0x1ec7dd4b458ee6 0x24f617e893c9693 0xe62102c5030409 0x10d449843998f82) (w 0x1a2e1c4868a9263 0x4432112c2251d65 0x19543f14b5385d6 0xaf638f82bc8fc7)) (q (w 0x3bda2c4c05f0b11 0x163c7a94b5f85d6 0x1be600d86f896cb 0x408a5b8cf0d091d) (w 0x1dc5c94bab80ee 0x2e9e2078ba69727 0x37c2041c08319f1 0xbac4504bb18062))) (q (q (w 0x209e01688269143 0x141a2ddc5bb1569 0x39d465e45078666 0x2ef63cc90e09777) (w 0xf25e6c99321e5 0x1e6424d403d8246 0x7261ea81c88937 0x2eaa1eac7310fc5)) (q (w 0xba405847e382fa 0x2eae5d881cc8163 0x4452450c2fd1141 0x10647f44bb18092) (w 0x1afe37e86be97bf 0x20ba37ec3bd151d 0x6f4590482f8052 0x9e455746c58d8a)))) (q (q (q (w 0xfa40ce87ae84f3 0x2b144e5836b118e 0x2fb20ceca3f0f7a 0x1bdc14e8099032e) (w 0x128c6398b891d56 0x1e5c0ce8b1310ee 0x29a448b85710ae6 0x26ac531894512fa)) (q (w 0x1ef417e90cf147e 0x2c4c529409990ca 0x2c6c48b8e990f2e 0x29dc0c38a410d6e) (w 0x201c3f580990ace 0x321c42a8c3500ba 0x156c48c8913123e 0x1ef4175878505fa))) (q (q (w 0x156a04cc61f0c42 0xbac3c2809907da 0x268c80b89848133 0x257a0cbc7071e66) (w 0x1d74358808d1626 0x19fc15f419d8eae 0x10b4152819d0d02 0x1c1c3d781970a16)) (q (w 0x61c58d41978f7a 0x1e1417e8b2d0ace 0x2c4c219419d85d6 0x16b442a8a53122e) (w 0x159c8928a411232 0x65c3de819d165a 0x26430f862105fa 0x43c0aa86248133))))) (q (q (q (q (w 0x1fcc2f088190a8e 0x15cc84d8d4901fe 0x24944038b4d10ce 0x179428785f5124e) (w 0x3de43fe8f7b07de 0x29c44d58a63128a 0xbac30385bd147e 0x29fc7bc8a40832f)) (q (w 0x2cb20cec785030e 0x2640cb819d0ace 0x192a04ccd510c0e 0x25cc0cec88304ce) (w 0x236c3d98c650476 0x246c35a86e5190e 0x420451a8a691232 0x29ac17e90cf11f6))) (q (q (w 0xafe4be894514c6 0x1364107851d0189 0x12424087a509aa 0x450c85b83af1626) (w 0x28fc3c288390d82 0xbf415f8cdf14d6 0x83e30f82eb0132 0x4244360857d216d)) (q (w 0xafe1758f6d165a 0x65a107c099041e 0x354404c820f057e 0x215c48b89be8133) (w 0x3cba0cbc3ab05d6 0x29a204cc2790132 0x6d46af420f8dca 0xafe1998c410616)))) (q (q (q (w 0x22921d7c01911cd 0xfb600b801b0032 0x18940bd817111e5 0x10b602486851a3e) (w 0xeba137c7bd04dd 0x400a1d7c0170036 0xdf470644a38b3e 0x1e5e66f91430a3b)) (q (w 0x236c4b9819d0f65 0x246448d8c87100e 0x1ad43dd90810476 0x29ac53783b318ca) (w 0xbac4be894514c6 0x1b8c38f876914d2 0x28b41d7841b0f5e 0x106c798419d8f7e))) (q (q (w 0x24642be8c708f77 0x61c35a8791165a 0x1da453b8a7914fa 0xa9c38f845d0752) (w 0x167c801841b0f5e 0x6743df8cdf06fa 0x353c3cb861f0c42 0x188430f8797033a)) (q (w 0x29c43b487d6833b 0x15f62cf819d0f2e 0x24945a688411a7d 0x29fc53c86eb0f3a) (w 0x2643cb819d0afa 0x26613c860705fa 0x1fba0cec9250ff9 0x2343ab40998132))))))) (q (q (q (q (q (q (w 0x1eec801408d8eba 0x5f467a427994ee 0xdec16f88890c4a 0x18d43f7457d8f92) (w 0x12c74640998132 0x1fbe340895a8faf 0x2662478099155d 0x28b240cc42904dd)) (q (w 0x167c53348398b3e 0x215e28e8cde9083 0x7fa04cc099155d 0x21de119822f0546) (w 0x3da2444c2f11a79 0x22bc02885670d6e 0xebc00d90031cb2 0x3f442138c99002e))) (q (q (w 0x1ef428987b11746 0xfb433f8f2480a3 0x400c0168cb70b42 0x5c1d7801b0032) (w 0x3cbc7ec80510c42 0x123c04c85130f7a 0x29c462c8bb480a3 0x298c51f8a6f142e)) (q (w 0x13e412a8070914b 0x13f4010825891cf 0x53c01e88e791ce 0x21bc6148605074a) (w 0x4842ee85e30a2a 0x5242ef403d80ee 0x1445c3414f8322 0x128e25183ae91f7)))) (q (q (q (w 0x17744e589151f39 0x38542f280e713ca 0x22945da83f3077a 0x22965318a3f142e) (w 0x3434136886f0bbd 0x24824adcdf70daa 0x28645f0831907e6 0x167c0c38a751482)) (q (w 0xfcc18a48a5914a 0x28fc50b82f714a2 0x294a18aca6314ce 0x61c53a8a7717ba) (w 0x355445283150b3e 0x128c0a7895b062b 0xf4028848f11f6 0x2492452c0990ed2))) (q (q (w 0xbdc5348c11027a 0x3ada47dc59f14ce 0x29dc4f38be10d6e 0x355447d81871482) (w 0x107c4ad8011175a 0xf44528b870946 0x1da4028848f0132 0x53405288e6914b)) (q (w 0x2d8c2f083e700c2 0x5ec0be886f074e 0x18944c383c902ee 0x1443b48099114a) (w 0x239e1748f68914b 0x2aa45138c970be2 0xc54490ca711b92 0x46c1e081911932))))) (q (q (q (q (w 0x123c04c84310022 0x1ec03c876900a2 0x341e04315914a 0xdfc774400d89ee) (w 0x2e1c47d8f3492b7 0x1444528099001a 0x256c47b48fb8ed2 0x279c4e683e90246)) (q (w 0x16c472185e31592 0x2ce426d8a531876 0x244c5868e99190e 0x2f8418c86b71232) (w 0x29d45208a7d14ee 0x2e1c47d818714c6 0x2647a18315001a 0x22943b48051091e))) (q (q (w 0xc664ae8bf2862b 0xbdc53483bd1822 0x3cd4420859f147e 0x35546e9904e9083) (w 0x178443783a107d2 0xf04696811b0d62 0x151c30380991082 0x14418a88a5170e)) (q (w 0x294a1e0c769091e 0x7e4358842d1d32 0xdb41938d1d1a5a 0x273450c83e914ee) (w 0x16c45d987a119aa 0x29f45f089131672 0x61c5318a751482 0x181c2a78b870782)))) (q (q (q (w 0x144452807b062a 0x14604c8769091e 0x1e741f486e31a39 0x215415f43158f42) (w 0xca479d832e8783 0x2d8c79e80a49083 0x1bb440148a58792 0x15cc56187dd0cb2)) (q (w 0xba406788070ae2 0xf247bc05d186a 0x29a247dcf570c42 0x7a44b688fb1c76) (w 0xdac77d832903a2 0x6d447b8a170846 0x1745a18b6113ca 0x2aac5668919190e))) (q (q (w 0x18d44be89ab128a 0x23de3608a3f077a 0x23ee212871f1e7d 0x29aa4adcc2910a5) (w 0x2645318a6711ee 0xba46d148f780a2 0x26162cf88f692bf 0xdfc1198ded09b1)) (q (w 0x1a140d689cd0092 0x12044f38b610b62 0x3a945a18c8718ee 0x18d436089191236) (w 0x290453c848d17c2 0x1444c2818714ea 0x23ec787448d91ee 0x1a143a948f7951a)))))) (q (q (q (q (q (w 0x30fc2cf87488ea7 0x12345c3865311f7 0x1aaa028cd5500a2 0x178c6148853073a) (w 0x38ec27b871d15a6 0x13e4357448d8c3e 0xaf638f8253057a 0x714329c4f91575)) (q (w 0x4848ac80770c42 0xaf40918e16838b 0x261621381c4857b 0x337a028c0511a99) (w 0xaec39c49a39626 0x1463b480508577 0x1ec251ac2e9100d 0xe9a547c621084e))) (q (q (w 0x11bc32c4ac98236 0x1294836446f894a 0x2c365b1825895a7 0x36b47ab8c8f1349) (w 0x38ec0e29002934b 0x214c57f4b1b857a 0x127453348538dc2 0x71257fc59f093b)) (q (w 0x71615e80191fa2 0x2792590c59f075d 0x29ac5388a6908da 0x1db40284b43947e) (w 0x3f64547900280a3 0x3bea5dac5130f7a 0x1da457f4bdd86ce 0xaf45478b2095ff)))) (q (q (q (w 0x1da457f87bf091a 0x285a246c0510132 0x29ac53789e50812 0x26ac4be80df13fe) (w 0x1da42cf838914ce 0x1ebc30f8f1917ba 0x1efc20987b1041a 0x14404c848d15fe)) (q (w 0x15f46fc420d8eda 0x410c70d902d0d02 0x18403186d3033e 0xd9c193832903a6) (w 0x67e0288099081a 0x836106879700a1 0x36b41738fab031d 0x4846fb875f08ca))) (q (q (w 0x18c02f86d5079a 0x26ec006826d0bba 0xb7c340837b0afa 0x1e32006c7690f92) (w 0x1da43a442e78256 0x11961068a7f14ea 0x75468086ff0105 0x233c4928209198a)) (q (w 0xcd40eb85851066 0x344f381bb00ce 0x2640cf8a1905d2 0x18d45318981086a) (w 0x1da453e873114ea 0x83453f805108ca 0x294c28e9056801b 0x3453b86b71d32))))) (q (q (q (q (w 0x1da453e8a7514c6 0x123c106805108ca 0x11740a4818e801b 0xdec589806788c6) (w 0x246402e8b4713ce 0x2f741538c6d1432 0x3c6439482791d3a 0x187c0c38a7d1636)) (q (w 0x1da454787af14f2 0x1efc2098bb50f62 0x8345318a75001a 0x214a006c09900a2) (w 0xa1c1f34051850e 0x8c20c3c39f0133 0xa0c0e7418f854e 0x288459589dc833f))) (q (q (w 0x8364fb8a1f1426 0x9e6199833b13b5 0x29aa143c41f1e81 0x3dbc2ee446388f2) (w 0x36b47ff44658bc6 0x12362d68a1488f3 0x28fc4e5833d142d 0x135428c80c4867b)) (q (w 0x16b486e475f89ae 0x29442d889c88f2f 0x457c3d047978f2e 0x1adc4b343418682) (w 0xd024e4c78d0f16 0x281a1a0c9131672 0x16e41d24a8f8d6e 0x25764ae89c88b73)))) (q (q (q (w 0xb5457fc1e90461 0x96428a849e9637 0x1dc09080711576 0x73c67e451580f2) (w 0x25764ae879c9643 0x19a17bc2f714cd 0xf2033c2d7082a 0x104c3d84b2b80f2)) (q (w 0x1dc03c8652968f 0x3a0c8ac80708ca7 0xb9a329c6530242 0x3bd25dac2e90666) (w 0x1d2453a4bdd85d2 0x2fa64b2845c8e93 0x93c1228f4900e5 0x2641d2424595ee))) (q (q (w 0xdd43c14bed84f6 0x1126224806486eb 0xe7a5fac2850399 0x2fde170827504fe) (w 0x2302439c8730f41 0xba469d4ac99592 0x27cc2368a9a97fb 0x2ffe5548aa1149a)) (q (w 0x4022601c63d0d35 0x3d841cf83a704fe 0x309e2a284ce982f 0x30ce2ee85e321ea) (w 0x29ba61cc36b050d 0x295a61eca7d0b42 0x5e400842f985f2 0xdfc78d4c3f8242))))))))) (q (q (q (q (q (q (q (q (w 0x10c3364c458d0a 0x15343364c51896a 0x15143344c538cd6 0x2c546284c598a92) (w 0x19a258ac67b096a 0x32e2628c66d1e32 0x311466f4c6786d6 0x33bc0d48bea98d3)) (q (w 0x2fac7ee4c6f8ce2 0x2fae33581f10352 0x33ba638c6e714d1 0x1c6c00c4c73a01e) (w 0x19e463980451a3a 0x343298eb32286 0xac43954c799d06 0x31ca640c66d0cd2))) (q (q (w 0x379400d8019008a 0x3dd2329ce830ca6 0x12bc022839f1182 0x31e48298c81048a) (w 0x1da43b6803d1d06 0x450c33c80110236 0x93c7394c73801a 0x194c1cf90531902)) (q (w 0x19e4639895b10de 0x1db4741803d2286 0x1d201ec00d0ed2 0x2bdc38c8eb31a3a) (w 0x27f46e88ab098e7 0x176a63cca0913fe 0x320e03d8079194a 0x1666578859912b5)))) (q (q (q (w 0x25844f682c30a0d 0x141e5038a47152e 0x450c33c8c590bb5 0x38f24b0c03d001a) (w 0xcc7904a979e86 0x1da47418a970042 0x12c45e2854312c2 0x1e400691430cf2)) (q (w 0x450a01ec03d00f6 0x24ec039866d217a 0xf346698043008a 0x2bdc0068eb304da) (w 0xf341cf426d807a 0x2c52122c2451e92 0x18c0e7867b13b2 0x458c27e876d1efa))) (q (q (w 0x4841369053048a 0x2bdc00685db0bba 0x19c2122c03d0ed2 0x307c33d8fed1d2a) (w 0x152462c84e90a8a 0x305452c426d80f6 0x29a24b0ca5314b6 0x122c5318a6b182a)) (q (w 0x244c5e08b3912c2 0x2ba41d483cb1392 0x259c86849d98f86 0x176a54bca771536) (w 0x31cc641916304da 0xf40068af7048a 0x9b633c9142848b 0x343b4895b0ca6))))) (q (q (q (q (w 0x12bc8a14b15848a 0x458c1368c8118e7 0x2c5400687691d06 0xf2c63481ce9907) (w 0xa9c67e82ad073e 0x2fac25a86670e56 0x343b48c291902 0xab439543cb8042)) (q (w 0x12d44ec8c6f073e 0xf2c33d867920aa 0x3a0c58a8c830042 0x914006803d0ed2) (w 0x2b1e2598ac68797 0x2c5600691631e86 0x3c82634c9d920a9 0x146c6348c818962))) (q (q (w 0x1da455681e71fda 0x1172019c0210066 0x397c1be8c838ef6 0x19e41718c690f02) (w 0x2c540198c530cf6 0xf2c03c807b0b32 0x1da474182451852 0xe8a019c00d007a)) (q (w 0x964090876d10de 0x19b433487111e32 0x1da4614800d0ce6 0x24ec08d8b40807b) (w 0x3a0c32987051a1a 0x314423e8044848b 0xf2e2ed85dd0242 0x166602180450cd9)))) (q (q (q (w 0xa8c291851b0eb1 0x1c4408d866b0c0a 0xf423e8abb0bc6 0x19cc12285990796) (w 0xf63b48e83001a 0x64291c1210021 0x19cc01e865397a6 0x1c44046403d801a)) (q (w 0x314400d84af05ae 0x16641e58c290a2a 0x3a0c0068673048a 0xf432987c90ed2) (w 0x450a01ec00d0ce6 0x1ec3878245978a 0x34339803d00f2 0x42143cf40338066))) (q (q (w 0x141c50f403d8d32 0xf2e803820c85af 0x19aa159c2b30e55 0x141e6288b79160a) (w 0x34283876d1655 0x3228ac7690066 0x145628a865384da 0x145420886530a0d)) (q (w 0x31aa28ac033001a 0x256c2ed405380a6 0xfc2329caf109ee 0x48c57b8c2910de) (w 0x1e42188653162a 0x14543b4876d00f6 0x321f8c00d0066 0x48c58a46538ca6)))))) (q (q (q (q (q (w 0x14543b486530bc6 0x31642a28b968f03 0xfc420687810a92 0x145403d8033001a) (w 0x15242a28c1e87e3 0x30a41ce8eca8f03 0xe763b685db0bc6 0x363a582c7191631)) (q (w 0x2ce44b087a10916 0x1f0c3c489131782 0x32044b0cae920aa 0x31640f385db0bca) (w 0x3d0c7a3800d18a6 0x19943318550962b 0xe76006867b073a 0x259c31b86e70079))) (q (q (w 0xe7426d8961227e 0x2c5433d867920aa 0x1db47a3865315d2 0xfc428a83e9001a) (w 0x2c121cec0330ed2 0x2ff463c43f189ee 0x383c31b86e70f3e 0x25843e1913f12ce)) (q (w 0x5447564653a0aa 0x1816614860504b2 0x283c54e86371241 0x178c25988ca8ccb) (w 0x14543878c590cd2 0x1f0e006839d0ce6 0x3552284c0610a11 0x232e4928b4d1392)))) (q (q (q (w 0x10c43e48f8d0eb9 0x2f1433481f31ffa 0x145403c870f18a6 0xcc3e1802117a6) (w 0xce006839d0ce6 0x14e091805315ed 0x293c4fa86c11bb1 0x431c3cf439d9546)) (q (w 0x283a1cec39d0a2b 0x2ffa1cec39d0a2a 0x126a28aca4d07e6 0x28923aece190f36) (w 0x292228acaa90a2a 0xb5c37383cb1cda 0x19ac159839e85af 0x2ee20d3c1a5034e))) (q (q (w 0xe746e882d70f2a 0x10443958c6e85af 0xf2e010801d00ee 0x1e5612686d50d51) (w 0x29aa16bc2d71685 0x16cc52d479b98e2 0x28f22d9ca6b13a6 0x16841068a6107e6)) (q (w 0xe742318fd3134e 0x1e2c4898b390eba 0x246461a8c8705ae 0xea457485150f16) (w 0x28f2106c1d1155a 0x2fbc5a6848b1596 0x3ab216bcae9124a 0x2c94614886f04b2))))) (q (q (q (q (w 0x1b6c01a8ac71306 0x260a1cec07b00f2 0x256c2908b25158e 0x1e41ce8af11266) (w 0x153c334854700f6 0x343b680330a96 0x7cc218820c873b 0x1e43b6839d07e2)) (q (w 0x19e433d916700f6 0xcc2a7854b0cd2 0x19aa106c769001a 0x29821cec2a9055a) (w 0x29c45518a9d0e66 0x244c6438b390936 0xa8c33544639232 0x13e4022448b854e))) (q (q (w 0x1c6c12986af173a 0x1cce58683a68b43 0x414c3aec12102fa 0x261c006820d0066) (w 0x5f445247c38066 0x21bc1d048a582f6 0x22942cc84f90af2 0x1db4019812102fa)) (q (w 0xcc31287c3001a 0xb5c24d486f841a 0x2ba45658a3f149e 0x11b216bc51508c6) (w 0x27dc4fd89db07e6 0xb5c5048a0f140e 0x1b8c37c8e3288c7 0x3c1c79388e50046)))) (q (q (q (w 0x16e21accf0906b2 0x94c35785d900a2 0xd62028cde50e36 0x243a1acc0170036) (w 0x256c35380350cc2 0x229403884f90af2 0x1f0c02883590242 0x834019886f0cf6)) (q (w 0x69a1acc00d0eda 0x3df412780511592 0x2faa0d3c5070032 0x4840be91590e56) (w 0xb5a0d3c1a700ee 0x1440cf839f1f8a 0x181c00c8f7d049e 0x69c33c867b091e))) (q (q (w 0xcc106876d06b2 0x456423142d7801a 0xb5c090817d1f26 0x69c33d86790efe) (w 0x181c006876d06b2 0x69e3b4820d0066 0x8362a5854f0cd1 0xd6633982d78c4a)) (q (w 0xd62231c39d1739 0x3401981a70fc6 0x141c2d08fdc86b3 0x2294639859888db) (w 0x1e54821811b08da 0x1db41ac87051b32 0x69c339820d0ed2 0x1e721acc00d0066))))))) (q (q (q (q (q (q (w 0x3fac554446d9196 0x8d4371846d153a 0xe9c8ac8beb0752 0x64090817d0792) (w 0x1da4106835917a6 0x181c00681a70ce6 0xb5c01941a78066 0x127a236c00d06b3)) (q (w 0x189224dc5d909da 0x40340fb449f958e 0x18944c389d922ce 0x127c8b1812320aa) (w 0x19e433d81a70066 0x3423686db006a 0x3df40cf8ba6893f 0x20944b34515a0a6))) (q (q (w 0x25845cc85b30866 0x38c1f481470ca6 0x7cc82a89d91d2a 0x1dfc28a807b22ce) (w 0x127c00e877b091e 0x69c01986070eda 0x11b433c867b009a 0x320a026c769001a)) (q (w 0x214c20683670736 0x1d8c0fb86af12ca 0x459c2a3854f15e2 0x51e3b480510cf6) (w 0x1be4011855918b9 0x5c1f686e30be2 0x3c1c1d78f270036 0xb5c0288679028e)))) (q (q (q (w 0xcc0d3804d0ed2 0xfc400c4147801a 0xcc0068051028e 0x1d72026c04d0ed2) (w 0x146019804d00ee 0x841e58dd717d5 0x14403b80790e56 0x1340be81a7001a)) (q (w 0xd9c7c940518066 0xb5e627879c828f 0x17943718d55170e 0x13c442985790d4e) (w 0xf240e98b630752 0x48402887690c0e 0xcc02681a702fa 0x1343398358809b))) (q (q (w 0x1c143994051801a 0x19cc01081f70cd6 0xd6603b873283a7 0x147486d895d07a1) (w 0xea40d4866d096a 0x2fac1e483a70dc6 0x8343b4860706b2 0x19cc2be814703a6)) (q (w 0x1dc019812102fa 0x340d3804d00a2 0x1c148ac8e0a83a7 0x48403b814703a6) (w 0x19cc0d3857d02fa 0xcc028800d009a 0x136842869e8067 0x14639084b30cd1))))) (q (q (q (q (w 0x1442838fb70035 0x146019800d0b32 0x3401987210489 0x3eda028c0510032) (w 0x322c3024147884a 0x178c39084f709d2 0x740918af7002e 0x69e0068033028e)) (q (w 0x1d45638c8b1e85 0x74e019800d0e42 0x22bc122c6371561 0xfb401186e30e2e) (w 0x74c00d8f07075e 0x69c0068033028e 0x2dea0e9c00d0cf2 0x1440e980190ef6))) (q (q (w 0xcc0068147034e 0x1cc257866880a3 0x6c2cc41a78e46 0x14430f800d034e) (w 0x2faa0e9d1430066 0xf2e00c8fd10e46 0x74c00b842508c5 0x14430f800d0796)) (q (w 0x146006826d0066 0x144c7ec870d1fb9 0x3402886730f7a 0x109c1ac40518066) (w 0x1884213852283a7 0x3d8a028c03300a2 0x343c65c426d89f2 0xfc60f6836b0797)))) (q (q (q (w 0x39f2219c7190bed 0x188473d44638e36 0x187c5bd446d8f7e 0xc7c42d9010893f) (w 0x283451d8a7c8967 0x28e45268a2513ae 0x12ce1f584b28a27 0x144e51283eb0a25)) (q (w 0x20fc48c812d0781 0xccc1d68eef127e 0x11e478c818e8783 0x11e62d589c6831f) (w 0x330228ac1b512e5 0x4ac3c945238dca 0x5c00d802c8257 0x187c38e81588b33))) (q (q (w 0x16866438b6082b3 0x2ed22d9c5ab14e9 0x188400d45f7877a 0xd1c4df46058c3e) (w 0x1986725832e8ca7 0xffa34fcd190ebd 0x1be67b18ca50f02 0x4ae17483bd0255)) (q (w 0x195a395c70d1605 0x11f45cb46578e42 0x5d423285e30042 0x19a23aec0770f6a) (w 0x5d423285e308fa 0x60c21f47818f6a 0x11940308f5a8f27 0x133a3e1c10109fa)))))) (q (q (q (q (q (w 0x248c5084853895e 0x34ac0dd8a0a90b7 0x21be6438b6f0c9a 0x24fa452c76b2141) (w 0x2a94505827910b2 0xef449b42799446 0x2a6435b8aa49197 0x2f8c437891891cb)) (q (w 0x2a944f888e50c6e 0x2f8c4bf486f9532 0x24862128220921f 0x32b2491cac70035) (w 0x25765128a0d21de 0x243e4878be3140d 0x258630f86211e0d 0x28324b2d0511549))) (q (q (w 0x259e54d89f3104a 0x28dc51188dd1415 0x39f246ecaa513e2 0x3ae44fc497f8e46) (w 0x260e0458a2913be 0xd48178d470249 0x2d340c98ea2930f 0x1f0473c419396ee)) (q (w 0x106c3b787d293a7 0x1dac3918fb70f5a 0x1eb420d87d293b3 0x28263918fb713bf) (w 0xb6422d82110511 0x28ee03c87808423 0x29863da86570a0d 0x17744ec81751e0d)))) (q (q (q (w 0x2766815871715aa 0x28243e9841d1e0d 0x1dac7ed85fb0ec6 0x2ac638b87ad2056) (w 0x47c23249d993b2 0x28346f089f2958f 0x28141d98a929593 0x93c7e8839e9607)) (q (w 0x3f9412c4b058032 0x48c1d0839f0bb2 0x188458284250b72 0xc2c5474b0d8c3e) (w 0x64c4c187871566 0x2ddc5a68f7115ae 0x2c563e087b08f0f 0x1c5438981211349))) (q (q (w 0x269618b8ff716c6 0x1d6413a827f1d59 0x14c4d085e30a7a 0x104c58a427f8246) (w 0x269621189a48a7b 0x112a4aac43712a9 0x107458a444b91fe 0x38c41df4395872a)) (q (w 0x9d43ac43b5876a 0x44ac1cb43bf8d56 0x2c563b78ff891ff 0x9638387950049) (w 0x13c408a8d0d2211 0x2c9675985db0bba 0x27c2300c6011629 0x2c140394b2b922e))))) (q (q (q (q (w 0x1dbc36d4b439d3e 0x11fc154849a972f 0x126e24984af0ce2 0xe7433884c72181) (w 0x114422a84470552 0x48c5ce85b90552 0x18c5d58f7d00e6 0x3fb45a144478fa6)) (q (w 0x1f4c24d844709fa 0x187c452876b0f5e 0x111e3b784250c42 0x1094263c7d30f5d) (w 0x3a425a1c76b0ede 0x27b222ac45108aa 0x8b48348ac9206a 0x2ba411a82a90542))) (q (q (w 0x2b2429189ec9733 0x114422a828720d2 0x37845cc839f0752 0x165401789470fe2) (w 0x2ba425084c31e9e 0x14942a980611932 0x3914481402f892e 0x41a45648d2b0d1e)) (q (w 0xea41cd914d046e 0xbc23f8b0d00e6 0x188430f85d90246 0x32643b78ae9172e) (w 0x125c3d7876b088e 0x2d0c0318bab114a 0x2e42ca402f884a 0x1cc223c94f050f)))) (q (q (q (w 0x178427683a7049e 0x1dac4528497005e 0x177c224402f884a 0x10940178fed0893) (w 0x23a2017c7731686 0x187c01784558c0a 0x2d344c1402f8c42 0x134402486888987)) (q (w 0x23a665b85df899e 0x3bbc4c1c5a9145d 0x240c5b98b4d12ce 0x19f48348d2b128e) (w 0x1cc47481f10cd6 0x3d143b78ae909da 0xa244cd8966961b 0xa8c1548b73169a))) (q (q (w 0x34ac83486711206 0x134402481cb0d12 0x194010847d099e 0x2ba436d8b0d09fa) (w 0x133a4b3cf450ede 0x7bc021868908fa 0x10a407681f503d2 0x432c0608f4512ce)) (q (w 0x187c452876b0b2a 0x12bc23f4967805e 0x2c3686585949337 0x253a5a1cfe31525) (w 0x346a4b3c76b12ce 0x251c0248b979bc2 0x2f4464c869f129e 0x259c249898700e6)))))))) (q (q (q (q (q (q (w 0x188430f88a50ed6 0x259e3b78ae9005e 0x2e664b3876b088d 0x34bc694841b0651) (w 0x2bec5dc4ba78662 0x2bee5748ba70ef2 0x28c57d8bb1129d 0x12045b2902f0232)) (q (w 0x1dac3b789671732 0xbe0178621114a 0x32da4b3c67d1cf9 0x1dcc0174b9988fa) (w 0x18dc28a8596805f 0x187c01784548a2b 0x316c832402f8c42 0x2e9e5748d2920d2))) (q (q (w 0x2d3446987891885 0x1de25d5c9031212 0x19f43f88bab0bfe 0x12426884d90942) (w 0x17fe5748947174e 0xd944bd4bb5929e 0x346a5dccd132296 0x251c5ef8de103d2)) (q (w 0x1ebc3e98bb91932 0x2ba42f28bb50852 0x41a47528ac8976b 0x3a345dcc94f0092) (w 0x1cc5e88bc19932 0x2ed42408493006a 0x3142f288a50ed6 0x2ba436d861f0bf2)))) (q (q (q (w 0x44725dac02f0bf6 0x187c5da8bd38c0a 0x35c0524bb58c42 0x253c05c85ff17bf) (w 0x2adc0f0904c97df 0x8b41988379035a 0xb340f580490462 0x2adc5ef8ba6956f)) (q (w 0x2f04240894f128e 0x2fbc2408b65006a 0x1dac5da80171242 0x3f6c2f28621114a) (w 0x187c2fc80c50baa 0xbc2fd8ae90db6 0xac549402f8ee6 0x148c51048f791ee))) (q (q (w 0x154c6568a25143e 0x8467e88e9035a 0xcc47d34a2195d2 0x234c48487791a56) (w 0x3f5c23f84a10cb2 0x16540768a2100e6 0xea44a789470fe2 0x1b8c1d3839f0bb2)) (q (w 0x188430f8f190f56 0xa9c15688a50ede 0x1dac01787231932 0x3d145cc85de854f) (w 0xa9c4a785952196 0xbc39188a50ed6 0x361c5d68ab2854f 0x3fb484f89030ef2))))) (q (q (q (q (w 0x1245904a21960a 0x304c4a7805f0d3e 0x40bc01a80731442 0xa9c2408493092e) (w 0x1b6c3d586210c3e 0x1c8c64c88a50ede 0x2bea153c76b005e 0x40bc08c80a31762)) (q (w 0x253c05c82870902 0x1dbc310876b054e 0x12487742a7914a 0x12843268c3109a2) (w 0x240c5d58b73169a 0x1de419883269443 0x253c3f885ff1442 0x32643b78ae90442))) (q (q (w 0x2ee434f45ff8bca 0x3142ff8481006a 0x1eac15385e50bf2 0x1b6c310861f1e32) (w 0x3264452876f15d2 0x1dcc3b5802f0e46 0x99c58e8b30805f 0x187c0178454854f)) (q (w 0x67c7be402f8c42 0x67e45a8967160a 0xea446d891b17e5 0x8d426d83a10d3a) (w 0x18dc5ce8e9f0246 0x67c24d87d288ab 0x188430f88a50f5e 0x67e3b58c9b084a)))) (q (q (q (w 0x1cdc25085530bbd 0xac46788ed0cb2 0x67c54886e5129e 0x18dc4db88a50b7a) (w 0x326c2128aa508aa 0x67e3b58a9f0d66 0x11c14a88451115 0x33146d38c0f1fd6)) (q (w 0x233c47683a915a6 0x2a44203802b073e 0x67c3718723055a 0xe24212876f154a) (w 0x229425c857b0b7a 0x18dc53d8c9b136e 0xbc5058a99153e 0x259c452419f8ed6))) (q (q (w 0x220a22ac76b1936 0x137c23780470a2a 0x2a44607864d0dca 0x18dc53d899112b2) (w 0x11be1d98a9f0d66 0x27c4237872308a9 0x321c02e8c77104a 0x38d448c891b1226)) (q (w 0x67c51b876f154a 0x326c45284b90af6 0xbc5058a99153e 0x248464d419f8ed6) (w 0x2c8c4a744558ed6 0x1ebc15a87d304ee 0x1c8c33e81eb059a 0x31040d68bf0859b)))))) (q (q (q (q (w 0x10a452583e11446 0xecc23782cd15d6 0x20944f88455146e 0x321c42a805d18ee) (w 0x2f8c48c891b1226 0x3f6c2fd8aa50db6 0x12e42bd819f0bca 0x2a7c64d861f114a)) (q (w 0x1dac0178a0b1532 0x2a947be8c0e833f 0x2c141d483d90506 0x3a7c08d88b500ca) (w 0x37ca166c6210c3e 0x2d4c3e989f1046a 0x321c4328fef104a 0x259448c891307d2))) (q (q (w 0x1c8c3b78aa51c6a 0x3fc5058a9f1936 0x367481782cd146e 0x12044528493092e) (w 0x1dac0178a99033e 0x369c7d284e487b3 0x2c2447687b31806 0x2dcc2b98571094e)) (q (w 0x20a43728b1f1186 0xbac1ec8a910c96 0x16f481782cd146e 0x18dc53d899112b2) (w 0x282c54c8a9f0d66 0x124c240876b005e 0x67c6ce88a5092e 0x17ec7528aa4859b)))) (q (q (q (w 0x67c24082cd0bca 0xbc54c8a9f0c6e 0x28c2017c7730ed6 0x1664268419f9606) (w 0xb360a384ab0032 0xf665068cad1449 0x115634c8b0b20e9 0x11545038cad143d)) (q (w 0x1cc67e81ad07b2 0xea43e983cd1e92 0x3cac21b87b101da 0x16541668c990e52) (w 0x3d1426d8af7114a 0x3c6483f86e315d2 0x1dbc64a85db0a92 0xbc2ee81210ed6))) (w 0x7b3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,92367500042293),(5,1144050660432199899),(6,136904634491092),(7,15089733908562725355524),(8,999919526551707802),(9,1117025214377279707),(10,1860056470931382327),(11,113261375897747),(12,113261375938718),(13,113262785314974),(17,1080970574069645424),(18,77077913389544110812733627),(21,8458334314571693918699694425063440),(22,106663500726409),(23,9408920470160267763925),(24,12080996517),(25,1144051209248342203),(26,129758010237125),(27,13423018121),(30,38387453542908282603651134),(31,995400533492850834),(32,106663500767378),(33,106663836401810),(34,109414427410578),(35,11953868503918762827842),(37,11275534473),(38,14130701415250976653354),(39,131954281685163),(40,136903896236219),(41,8634076146023695605907),(43,15089778950057228369924),(44,8781708647608557986005),(45,7600896321918478827667),(46,3449191),(50,13691617436),(51,633898145016018457556510032024),(53,139650057699387),(55,14942214005766452543494),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,66196178785715777160044691),(63,1333096279584350225),(64,8892389109851255054537),(65,277322145214811609954594832390),(66,69827377897575),(67,122607761547410),(68,105563922088088),(69,14020390286112150356027),(70,77380144857964063674138800),(76,9298226471827102138524),(79,106663500767381),(85,2535581008154745324392071835992068),(88,26297272802366881110859801),(89,25692219556204164505796614),(90,10182981046451145187346),(98,131955422773452),(99,855786745148760218),(103,11437373174605322559519),(104,1582161660512826952449269436645382),(105,10256777031044749778965),(110,86871620378770),(111,954869236425367636),(112,122607761555607),(113,100066162565266),(115,115757045584086491657052185),(118,855784545655660693),(121,41210124826677110246065858751696650388),(126,1049465171914481850),(128,999919527357005975),(131,12765570287405265018909),(149,309517654212968338040851701780),(152,3858156880637391879129872562009310750438457350),(154,69787045954232404243156014271750520836),(157,927843789497966747),(158,15385584476995955048555),(160,102265185853589),(162,1080992568865448047),(163,1148544913472184495),(167,8080538698229321310366),(171,828746454143139861),(172,9408897943915122516155),(173,12986931216839401267231),(174,115465402853033813606006815),(175,5172628540037113112642078031437944),(179,115463853326510728799469599),(180,77380661380294631497326750),(182,7084378472408079827080),(195,623993415739049336377846349980),(199,4868370110340477774517897425830024),(200,105563922088092),(201,1032518163724583890795063738460),(203,93093486900929089828773941),(206,1873567270283255867),(207,9298194943330571042877),(208,1342132618984276011),(209,126034132481866612198375459),(211,77077581330124837706023058),(216,1071985918628880557),(220,1711436583582212125),(223,9150395774467387613225),(226,77078319217912082282799267),(228,869297544702107805),(229,98967322140834),(230,98967590576290),(231,98967590600869),(233,9408893422719886155930),(234,1612358492499599401),(238,10846928735012546469922),(239,10847144907794660253730),(240,4612100382032457539620),(251,819750800968704162),(252,1035923583082487970),(253,1035927981128999074),(254,1032513932520806920036964327474),(255,1035927981531652258),(257,6490680577825688097965428208623653),(258,1486240109874995269),(261,1116998264529788969),(262,127558852796623),(263,8634031051746929598548),(264,4787126568747871563520468321624224),(265,93096438654719702080118825),(268,881484038617951225741583335492),(270,1049443179064270998),(271,58337681405931763935813792),(272,8228243272802927886523),(274,8670969634170376544442),(283,71938207566063035659657379),(290,508967238213738569),(291,767597786244073872459924201513),(296,1058459173606678686),(304,1342104578082299938),(305,4686036005155968368732),(307,1459212463790161989),(309,623991299749885082857206480954),(310,71032583243123724316295314),(311,1148554810351927471),(316,343045835818848612046422751286439121928212),(319,40047780601113116739883625595343839379),(323,990909029164458131),(328,115463336817676664395079716),(330,1342104577746755623),(339,3320792278522405650501),(345,9372026984762365821119),(348,4371425195095725532393666776781342634942791686),(349,13577312605488510672943),(350,1148547112294113455),(351,28134843239763565523267149969287666836177953013764),(352,116560447070262),(354,11215908654132681343016),(355,11216124826914795126824),(356,11216124835161333678124),(357,11216124835161333661736),(358,42373990433534867405647859062570180766),(359,71334150498142738969821340),(363,4686036005155095937084),(368,864788446912544936),(369,1080961229026328744),(370,1080969475564880044),(371,37782326334113491792052244),(379,9371999958215322099796),(380,9371999958214516793416),(381,1603350193397997645),(394,14094370921041806483550),(396,210564866203708),(401,7047480482860056608904),(405,136355147055210),(406,77378373754329416634466457),(414,7822284278447064383545),(415,8633941017688204460089),(416,115158818430453404587253854),(417,1603409575146987618),(418,6715425557287482589209),(428,8633932013240480686234),(439,128649974685769),(440,864774695164502069),(442,1153058409375244457),(443,623994323909297706028901146760),(450,74961259993875254596665493),(451,614076294935477124259111960726),(453,138550612820089),(454,25502392397),(455,1416267472091390162436849299826904521204875268),(457,139654688211003),(458,42374031018164742631581018850583855278),(460,1148550411030372527),(462,127558852403371),(471,954876382378442836),(472,138552693817468),(474,37783101119885884667658285),(475,8892393622247377756318),(476,510087517877800338755245023353),(479,596759038729742039197922443437),(480,11419185896234242437019197750707860803055238823940),(484,122608164495519),(485,8560329682882506596518),(488,138552693424252),(490,1144042955796766823),(491,960756323050346804231322861572),(492,42374010723371507235980644465975173241),(493,112163139592373),(494,8117526771316173406363),(495,932350688801276086),(496,1135012671898730676),(497,14228742341),(498,9408924974309382127772),(502,927851486079336520),(504,1121523866067722409),(510,9297996782744386895935),(511,8633995072433504403602),(515,68726657818669),(516,2535581006037317224051904484605958),(517,122106156644342787438133278),(534,9372067508360704237721),(537,76171182131349939314876620),(540,11437373174605591011353),(544,13208440770560141221967),(546,819738703185780789),(547,1117013668162732179),(548,8080592743074989826223),(549,77077876491556762013655195),(550,52178243255081260602010120081843200026),(551,1153058409375342745),(554,4868357698597777092816961115078716),(559,9445602264933326889115),(561,1058473471284469929),(562,8634076146023695663258),(566,1148554808875557023),(569,7674750865951757115463),(570,12027736557651680100423),(572,105563317526592),(573,119860593516741),(581,127558852419759),(582,109963377287222),(583,2039860),(586,136353737015348),(588,9372062987717371166783),(590,9372081028507381694548),(591,1153061707843330255),(593,116562058395806),(596,12027664488512367419458),(597,1148549312122773662),(601,2535462150495288024808299012816918),(602,113263121064130),(603,126457663250626),(605,229253677752355),(606,208915598319661),(609,126037601082317893943664748),(611,77078319276470424458231998),(612,71938096881094993976311974),(633,1067475172176011466),(643,1044962120968954014),(644,1135019818925662388),(645,64080152809038354181685307),(646,102266661683251),(649,5111642645317072570514859620835387),(654,1121528811856863385),(655,1603350194001715241),(657,37783101313565410609201212),(661,13208364209366475874383),(662,1657386792527847503),(663,139652204839033),(669,1711436585125814331),(670,1148550411030372539),(685,114857251076361795134767229),(689,1148550412104114351),(690,106115154305177),(693,14228070417),(694,1878054926387961875),(700,120960977551519),(702,76775977109572728462516393),(703,83418980899165915859558418),(706,126034132639500296744484900),(707,563016477834649641),(708,1085496716369977517),(715,1860040527677186101),(716,927837191622869129),(717,37782916823580283876319273),(720,1896084170183860260),(722,8117526766917455691931),(729,15435874329),(732,103366643802266),(733,6789221567176767684729),(744,14647124667723489001476),(751,614090803521164627243542544537),(757,128106796474565),(763,4612100385330925314068),(768,77078171666487937177657519),(770,1148540515224412334),(782,752167665607172152),(788,210470662604424519479910858758),(792,1715923141249335328),(797,195720317820963),(800,1720444884228071486),(801,17047683198),(804,1153061708312797359),(809,6198790591647723200536),(811,77077544396107593316516022),(816,855784545655677080),(818,76776087758500975460384894),(823,9408884439712907468966),(835,9298118348048085491767),(837,1144019870682701883),(838,279807698323495988992821092393),(839,74962034712087604405026876),(841,227056332455986),(843,208915598811221),(847,72544109502069129197691016),(850,42373848454191761765361607935402623112),(860,4746633558828223189341617905713308),(861,14315177848892333588552),(862,136347965653087),(863,63140905975321729185755990396451733508),(866,1603343596663513133),(868,208915598368797),(871,117111142907997),(875,139104127639708),(876,3383607),(877,138554573168874),(878,1071985916682657962),(892,318542681399613903564864835070977213972626),(894,172884213307436646005713292124200135344132),(897,4605276765550311644441555680910001317462802438),(914,584377218714082317750443999394),(915,114855812059152071080288309),(917,1148554810352263390),(918,954862088324022309),(921,8633932013241286017178),(926,1715933587817988176),(928,12212032834112997130280),(929,10182981076687983411221),(932,1135039062928777302),(935,77078319276470424458477751),(936,860288694569083016),(937,5111783786803525583862964728176793),(942,347129391308518950275121737676984262508703),(943,8855482103757322895496),(945,1071985918628978861),(947,235302065684530),(960,5172603779120596576276983425122463),(963,4650048419730305753671468265973675295285125140),(969,11806208975238779568157),(970,1085498367852109997),(971,14228717720),(973,8855491114250145751124),(977,14093884486097931083823),(985,13355951675504417628234),(989,1153061708111552687),(993,70730351788226114873671831),(994,1720444884227596335),(1000,11584848046354197815322),(1002,14351864145614343290884),(1003,70126183976784384207683736),(1004,14499438098204019703812),(1005,1769969080590188548),(1006,14647012050793696116740),(1007,14794586003383372529668),(1008,14794631044877875544068),(1009,1053964920901877919),(1010,1445724206037213237),(1011,572015983461122086),(1012,3481897),(1013,3547457),(1014,767592344675951105516994478136),(1015,1153058409979125913),(1016,15436030054),(1017,14315015698961427202052),(1018,1607854893543809118),(1019,14610163604140780027908),(1020,572019282264440900),(1021,14942204997467551956996),(1022,1720444882952659003),(1023,14351918195407746891782),(1024,3416427),(1025,14610172612439680614406),(1026,233103042428978),(1027,231453774987314),(1028,210015244394575),(1030,3219733),(1031,3252501),(1034,3252503),(1035,15906611389),(1036,1148554810351870127),(1037,3219739),(1038,14027415752),(1040,3514715),(1041,9187239745015581425812),(1042,1603343596931948585),(1043,72543076353791114240868498),(1044,486442641329258546),(1045,116561118158912),(1046,3186983),(1047,69288544848913866158778558344990072848),(1048,3252519),(1050,13624737991),(1051,1711436584052072507),(1052,116560715505722),(1053,3186987),(1054,347127563579462398456408937921504815071387),(1055,4612172442925231693850),(1056,616563659809352239834249511062),(1063,3383643),(1065,8560329696077854310595),(1066,3449141),(1067,1121528812595126465),(1068,9150449850652828827709),(1069,762627285965831912725053636662),(1071,9445818463007429746864),(1072,631425591512845708365139271833),(1073,5111781307900025492770638806351934),(1074,3383611),(1075,3416379),(1077,3416411),(1078,1711436585461309493),(1079,623996741834543746153563750492),(1081,4686036004055584063548),(1082,1144046262788341919),(1083,574473698252265855907775398024),(1084,12885499968),(1087,1720444882751332411),(1088,229254751731762),(1090,3219781),(1091,14228717652),(1092,4685914399168258334775),(1095,3252551),(1097,3187019),(1098,3219787),(1099,12212041833064035303428),(1100,3318091),(1102,131955623403632),(1103,14094177265709348806766),(1104,58033051441885882312204330),(1105,1896085269292834854),(1106,1745096),(1107,3449173),(1109,3449175),(1110,14056842373115293614154),(1111,1053948976305422442),(1112,5111781309110353309970863294971972),(1115,93095110286464620551430197),(1119,3514721),(1120,9298023808193998921884),(1122,544994935116857380),(1123,11806208975238779543577),(1124,3481957),(1125,37783396267787765082898452),(1126,594275298567006647295790243896),(1128,1053962722549948575),(1129,3481959),(1130,20771418766623103065175181218470658098),(1131,7416419872882147139732),(1133,3481963),(1134,623996740063656315077446795377),(1135,628949706858896881407515648053),(1136,8634076146023695310995),(1137,126456052408487),(1138,1135043461243666541),(1139,37782916801080429493280821),(1140,5030631862445934060228158470766745),(1143,1148547113099509926),(1144,15704342613),(1145,9187383865151929393302),(1146,227055728476210),(1147,4650052503783241613765346844416470578604228624),(1148,71938096822548198619160739),(1149,1135039062928777301),(1150,37783101291024319775170601),(1151,52177918696914427649436388845980712978),(1154,128656686538949),(1155,130857655943341),(1157,131954818023509),(1159,7707929738376365126650516145676380),(1160,96718234826097957422948393),(1162,116560313409685),(1163,1387144423317872681),(1168,77077249243705412815380655),(1169,8523382158137434161310),(1174,13423255673),(1175,116561118691392),(1176,810731500172943415),(1177,9298240007917838893258),(1178,1342130966160039973),(1179,4464382312605236477972),(1181,1071983717927633042),(1182,1116998272918429749),(1183,37782916629923850497703956),(1185,4612194957624632320041),(1187,16644472884),(1189,1711436583985127484),(1191,2031768),(1192,1914091971288031279),(1193,76171182144862936817508547),(1194,5172608732391984774789063626948795),(1195,106663500726393),(1197,1135039063399309524),(1198,76169042061304768509190204),(1199,1715925339601297461),(1200,9408911461311745581230),(1201,1071986469458288813),(1204,1085496718383702182),(1205,100065759371318),(1206,1612350796187099174),(1208,7859249834636969795720),(1209,14351958748145626693636),(1210,7859249836836194402440),(1211,16644636824),(1212,1148521271623344298),(1213,122605748281490),(1215,1148545463831879849),(1217,12483239994),(1218,77078319217912082282799263),(1219,5111746646486653051144574516576402),(1221,7822284278442500808763),(1222,8560194582591139291289),(1223,1720444882952609847),(1225,131957099831405),(1226,116560447602742),(1227,195720318378052),(1229,1040442578087477443),(1232,72241951798120116749811859),(1233,1153058408033231017),(1234,77077913330995664241746093),(1235,70729244807920410675757142),(1236,1148548761762848943),(1238,4686036005154961473596),(1240,11437373172956055117849),(1244,279798931323641768027426439172),(1245,5192920853160968376632733330768048),(1246,138554169589859),(1250,1076488967493869762),(1252,14020660531782445146172),(1257,1148550411634352303),(1260,77077876496060911397331157),(1263,631425591512845717163849801903),(1281,119858847801396),(1284,77078319276470423988715695),(1305,7464728953445410921605874303123504),(1306,1896069324696117301),(1309,631421359755932199252561453215),(1328,5172603778516096732432629883125918),(1351,1053941277240696884),(1355,76170960666781081450414186),(1365,4612194981814492168239),(1366,855787295844130979),(1367,2031828),(1368,631421964255730986167071105237),(1369,864791196093849657),(1370,1638521),(1372,6752269527285920612488),(1373,67103463590368790980288686),(1374,3121509),(1375,207266331328604),(1376,14462598659850004201478),(1377,2089303612203088261587729672962052),(1378,93699573304412208104112187),(1379,70730351788226114873450643),(1380,76168968220261088685293666),(1381,1711436585125814325),(1382,1711436585461358645),(1383,1720444884026351671),(1384,869299194237984922),(1386,1148547112361484495),(1387,623996741687014832859635843196),(1388,66498779238544706291056787),(1389,11363640238757300838436),(1390,1541626551262151142884897198227460),(1391,4612172461069052846130),(1392,15532644931812305838116),(1393,1541621601013594069809542570573828),(1394,14499483139698522718212),(1395,12214509622),(1396,138554573144173),(1397,9408956483562110443640),(1398,77380144830941916288123055),(1399,4685968426419324624922),(1400,1062978720179642575),(1401,9187415407944057520297),(1402,475425196777588976188991881266),(1403,999920078253678739),(1404,52178243255081260601996605983754985491),(1406,1148557009375576286),(1407,70124486763723117825433736),(1408,1720444883825385559),(1410,9408767322481753350302),(1411,10805797016),(1412,3383659),(1413,3121515),(1414,8117553797862142804154),(1415,1630371791967707210),(1416,1085496718316355754),(1417,1153058407294771353),(1418,77078171666487937177657536),(1419,1630365194897940522),(1420,1071985917487964323),(1421,72846340749794557503545480),(1422,2711877),(1425,70125113998057619821199513),(1426,72846562340428466511110303),(1427,1121523314298765478),(1428,4685954936513512489010),(1429,93096438452057718848446517),(1430,4612127417925617803317),(1431,195719982514212),(1432,1486237360290619461),(1433,208915598630972),(1434,4464621033075992297528),(1435,24093073464),(1436,3383679),(1437,32644797429120939409686569),(1438,16912679036),(1439,4464364296557258113044),(1440,1058467972921188506),(1441,114857251103393288100937830),(1442,1744948),(1443,1153061707239137467),(1444,932356736383549611),(1445,37782289463146641447387161),(1446,3416445),(1447,3121529),(1448,1153061708514517182),(1449,11585118260682169860122),(1450,31132865413871204544430121),(1451,4685981960860928294960),(1452,77380144655278989221634208),(1453,1860115304400543806),(1454,1720444884227965007),(1455,4612172439626495467540),(1456,1603350194404778020),(1457,104466155413658),(1458,8634062631925674623125),(1459,563016480049299512),(1460,544992184458739750),(1461,210564597424183),(1462,572023680512041015),(1463,3449209),(1464,75264487572959441022066772),(1465,3416421),(1466,572023680512278584),(1467,3416373),(1468,113262516822174),(1469,1153061707843354831),(1470,210015244443710),(1471,1148521271623344282),(1472,1071984270166646953),(1473,869297544769233046),(1474,623979815249787191905165213850),(1475,17047388286),(1476,196819494158374),(1477,196819964190790),(1478,563012082405703716),(1479,3121461),(1480,23891599365),(1481,855784546259771547),(1482,37782326334113491792052260),(1483,756671265100283957),(1484,126458804134087),(1485,1720444883556876367),(1487,208915598811228),(1488,98959737905157),(1489,1148554810352296158),(1490,1558296054712688666),(1491,5111781310923889568309403345428572),(1492,210019539738711),(1494,7600914342914192294043),(1495,1582186424452580546205703156662278),(1496,60754758146786543157821588),(1497,1720444882952658999),(1499,230905831325788),(1501,107606351922296704683540516),(1502,1720480623255085166),(1503,1720444882482847799),(1505,1148550411634417830),(1506,8781695141206379839646),(1507,1153061707239137463),(1508,77380661380308926490812592),(1509,9445818460806728736944),(1510,14057499976735543763012),(1511,869299193969451174),(1512,1071984270166581411),(1513,631416825730589197251181166713),(1514,70126220762173494508462216),(1515,70126220802705891154796680),(1516,1117025214779031651),(1517,3984938108422833217577),(1518,11363577188362450542617),(1520,1711436584052072501),(1521,208915598762076),(1522,1071983718397690025),(1523,11806208973589176557600),(1524,42540164232752674546865943332806574248),(1525,589329584920760822978772951203),(1526,623993415739035821730203664538),(1529,208915598762044),(1530,130304208838818),(1531,7084405511049885106344),(1532,208915598770261),(1533,120960574849045),(1536,1603340847549096009),(1537,13355938164705535516714),(1538,1612358492768493606),(1539,37783101313546716361220144),(1540,1657386792662171721),(1541,1607853793696514108),(1542,170980635459634),(1544,210015244632151),(1545,1004404981955256466),(1546,1720444884228071511),(1547,343044174831538364949651838591279958376611),(1548,486442641329111076),(1549,210563725279268),(1550,195720250826797),(1551,1071983718196240547),(1552,140754602934383),(1553,1720444884228071518),(1554,13577312605488510672937),(1555,8560226112736803233988),(1556,138553297895597),(1557,11363464596172608708628),(1558,14020381282763132608604),(1559,1860040527677153333),(1561,574471281692015826292610449562),(1562,3449143),(1563,314464276250909056229360156710),(1564,1121499123834806441),(1565,1603340847884443689),(1566,138552693194825),(1567,999919526350151831),(1568,11363487116369903132708),(1569,108208159095515022501929030),(1570,9187383869000824176793),(1571,1896069325300359218),(1572,563016481123303480),(1573,209465488818270),(1574,4686036005156035477596),(1578,206716306726965),(1579,37782326334113491792052265),(1580,127558852665547),(1581,563016481458847800),(1582,4612194985665668808784),(1583,1053937981860438183),(1584,1711436584052023349),(1585,1603350194404778052),(1586,37783101322572609528234026),(1587,1121523313560445097),(1590,1711436585461702748),(1594,1720444884026400827),(1595,3481969),(1597,1071984270166532259),(1598,208915598770267),(1599,129758144053359),(1602,631421359313030172756741046430),(1603,3449189),(1604,1153061708111864030),(1606,7416419872882147139734),(1608,11363464597822077575204),(1610,77078319276470424458477755),(1612,15705358435),(1613,9408956492909703970936),(1614,102266795630643),(1618,986399931912011934),(1619,2031797),(1620,1053962167961600093),(1622,544968543952085028),(1623,1720444882482815007),(1624,1040435979809480854),(1626,1040437629546848425),(1627,126458804101314),(1628,1040435979876753577),(1629,14228717655),(1632,4612194985665668710460),(1633,37783101322573157069447209),(1635,981901272838471763),(1636,1080980467190964308),(1637,9445602264933326102577),(1638,12986931216839401283609),(1639,122609439637699),(1640,1085498367583789254),(1641,1058450378654703779),(1642,1720444883825385566),(1643,1058468521871622306),(1644,128107333361833),(1645,140202632265839),(1646,1085498367852232860),(1647,1736856),(1648,8892402629444485013660),(1649,209464213651524),(1650,1062978717293699247),(1651,11437233557518980358191),(1652,3252549),(1654,1711436585461702747),(1655,71939609590682877617750162),(1656,4686036006805235810396),(1657,136905372475561),(1659,119860995530845),(1663,210015244214303),(1664,210015244181535),(1665,11437481256048577101871),(1666,207265190436932),(1667,208915598319645),(1668,1067481766225600674),(1670,132507057873052),(1671,8560329686730864517286),(1672,11437553315291949621270),(1677,11275280424),(1678,1071985916682657955),(1679,1044957722989633672),(1680,1117012562744901725),(1682,11437260581316170539046),(1683,17047437407),(1684,819754099503210553),(1685,1693453527530406009),(1687,864790095776915513),(1690,15435849814),(1691,126458065084500),(1692,14630469717),(1695,16711123030),(1698,28317832031714857941190544562782150670487830790150),(1699,138554371817629),(1701,1474612),(1703,12482945082),(1706,16913170556),(1708,1878054926186668085),(1709,1148549309102055482),(1710,1703910586891928834940339568640004),(1713,16912449657),(1714,16913465468),(1715,122608432717980),(1716,114912656949447),(1719,3137857),(1720,38386604799001366425411609),(1723,11806208974138999431207),(1725,1117003221728329884),(1727,1878054926790713394),(1728,7084410014100092207259),(1730,1085496715564769455),(1731,1693459025088544889),(1733,1878060973500547109),(1734,14295203926),(1738,9371765743541136859193),(1740,1085496718383702214),(1741,120960977592474),(1742,128657827389637),(1743,1603340845535633449),(1745,209463542431794),(1747,202317723713613),(1748,9150639029325103300719),(1749,1769964133459124247),(1750,113261375971486),(1752,93090424349583742737989661),(1754,1071986469458256035),(1755,12885598272),(1757,63144699026110621330755484294800957490),(1759,544968544220520489),(1761,136355146301539),(1762,136900472635432),(1763,9371810782839703584831),(1764,139652204838995),(1765,991249),(1766,102266125508775),(1767,98966247743540),(1770,98966449619093),(1772,34156139193601260115107881),(1773,230905831325756),(1775,1751954682080706564),(1776,544994935116832809),(1777,93696436785893249061896230),(1778,1062978720179380399),(1779,631424381664594305662957502622),(1780,130857723322443),(1781,1071983718196240559),(1786,11806208975238712434713),(1790,131955624050800),(1793,945890769034245210116815806546),(1796,1117005968963780728),(1798,1121528811856863416),(1801,1153061708312879263),(1806,13208364209366475989071),(1807,1058450378587496602),(1808,1148550411634155686),(1809,77682892884760977926348992),(1810,1711436583582261301),(1811,1153061708312879287),(1813,1148550412104114359),(1816,3121473),(1818,940910601334190783687191593080),(1820,1080969476504428716),(1822,8080606259921722556562),(1823,896282853212880934),(1824,636374026533547846395690778760),(1827,3984960626420970070057),(1828,1085498367583641769),(1832,1153061708111863998),(1833,1153058409979240617),(1834,7121298996997744017558),(1835,1387139475112747028),(1837,1040437629345521833),(1840,102266259726501),(1844,8855491124149307170868),(1845,851279295821291666),(1847,544997684500004920),(1848,11363685296194319745077),(1850,23891640325),(1852,1153061707843117231),(1855,132506654728361),(1856,15532464787827211018276),(1857,9298158932676165722259),(1858,112162871140533),(1860,1630365194897940554),(1861,77380144857966264442167465),(1862,8560325192478562525320),(1863,107605761446326966176481300),(1864,6789221562228831101064),(1865,14093884491595489140783),(1868,563009333962121289),(1871,990912328102273171),(1872,14056711752231344865312),(1874,563012082405703748),(1875,14462751801482010001480),(1877,195721459228708),(1881,1058467972988494019),(1882,1720444884227645487),(1884,563009331411722281),(1885,855786744746107034),(1886,130857655943277),(1888,11363464596172743024660),(1889,1720444882751332407),(1890,70124486750212318741995656),(1895,1720444882952658975),(1896,210015244263455),(1897,1720571878760570927),(1898,1148524020133863590),(1899,563012082405646409),(1900,11437233557519181594646),(1901,9187415407943923081352),(1902,1153061708312879291),(1903,1148550412104114363),(1904,1148550411902787771),(1905,6491123774564741343056225133461536),(1906,7859218298442515480729),(1907,954862087989067925),(1908,855785096552456355),(1909,1071986469458370723),(1910,11437553318590417379366),(1911,1711436585125765173),(1912,210015244574799),(1913,96718677764131257345040425),(1916,122060488286283),(1917,1148520721666203814),(1918,11363757335096324431908),(1919,11437553315291949621286),(1920,959351393294139539),(1921,9150409311109021220904),(1922,100063880609846),(1923,1071983718733037726),(1925,4612194960923368529961),(1928,1044948926493917320),(1929,98967321829435),(1932,131405465313438),(1936,9187518994583979081924),(1937,9372081032906099441784),(1938,8560244123836442230920),(1939,1135020367473262716),(1942,16913473660),(1943,2039932),(1945,1153061708111470767),(1947,1076482920313839767),(1948,130857655943211),(1950,9298023808193998979221),(1951,1071985916682657967),(1953,1135029166586626245),(1954,16107839691),(1955,9298239999120672194769),(1957,70126183976784384342171844),(1962,195720318345284),(1963,113261375897751),(1964,1153061707239186583),(1965,102265051635863),(1967,1080962875004919860),(1969,8191340768108593004690),(1970,7084410014100092207255),(1972,4612172461069388365874),(1976,102266796671027),(1977,8670956116225205797063),(1978,1040427732599865507),(1979,1878069771338522683),(1980,4686035996358868475963),(1984,1071984270166974655),(1985,1071984270166646959),(1986,70126220762172394527023240),(1987,4686036005156035239995),(1989,9187564047074940674239),(1991,10404224894390134603803),(1992,864788446912536744),(1993,122607896027295),(1995,571994493996662073095202496662),(1996,873787398823288983),(1997,1873567271356948535),(1998,9187383865151929393300),(2000,1153061708514443471),(2001,11031495253841127014404),(2005,72845197051658138817970329),(2006,9150512908747482054802),(2009,120960977461407),(2011,1148544913472209071),(2012,1121527164602491046),(2014,119860459299015),(2019,1116992771199557683),(2020,210563859537958),(2021,4685968447312394436646),(2022,1076460377775333538),(2027,103915929772194),(2029,121510733455532),(2030,8781695141206715383966),(2035,869297544769233062),(2037,563010433741979690),(2038,112163139592379),(2040,1148544913472151727),(2041,1148544911525994665),(2042,8781708636061336690855),(2043,1148548761762881719),(2045,1148544910922014895),(2047,594281343638898662748470952072),(2053,70126220802706441380372646),(2054,869298094726373530),(2056,96718677547956825762471968),(2058,7010591510957521100953),(2060,855784546259771542),(2066,5030517960476306921193488325591202),(2067,70125519893996081396629640),(2068,6936804533563641110676),(2069,1148547113099706558),(2071,1053963273782206618),(2072,72846303896839356083912840),(2075,118477608298068373619736582),(2076,544996034964029478),(2077,139654621364350),(2078,12215083159),(2080,102815747006615),(2083,999919528095088794),(2084,9408924974858399916207),(2088,5030631863653494694638757029068826),(2090,76776087785534669865943166),(2092,113261375897721),(2093,4612172441275964235802),(2094,918840439406518426),(2095,16107864176),(2096,810731503931039785),(2097,11585118262331840045098),(2100,74962256307203669542961260),(2101,139654083772511),(2104,13873068564792917426282),(2105,873798943896707223),(2106,1711499815500619836),(2108,77078171589916297077833886),(2109,1148547663123570861),(2111,131407344656581),(2121,1612349146919657510),(2124,9372062984418702459000),(2125,11585118262331840045082),(2126,113949892610832177403240516),(2128,2031816),(2135,129758144225455),(2137,623992510446646178358049579076),(2140,7084387493899240202298),(2141,7600896323567142273179),(2143,1745048),(2145,7600932352364429688953),(2148,864793395117137981),(2149,990912328102264981),(2150,4464621031424040296501),(2154,8670897547437199876254),(2155,1153061707239121071),(2156,138551887888505),(2163,93701048998901009083236414),(2175,16644743220),(2176,986401579770011795),(2178,139654620708959),(2180,589330793994154389098380648603),(2181,8781713157804248031390),(2184,1607853793696243765),(2185,71031550027285117208395922),(2187,779216205366214819),(2190,7600932352364161155193),(2191,9408902456310238666908),(2192,55617081735402543207702664),(2195,986400480124199067),(2196,6369414459848786694579663816376346),(2200,106663500800151),(2201,13577366650333441122352),(2204,927842140230459543),(2205,14020390289414376366172),(2207,1135039061720694877),(2209,1736904),(2213,1040435979876753583),(2214,7600900832114974679198),(2217,1736885),(2219,181),(2220,1058450378587398298),(2221,14020088508102268690485),(2222,15385080012813586153514),(2227,127008559980710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2345425 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6421bcdd50b29 0x17743b78c9520fe 0xf66017876b0bb6 0x2b2454984731885) (w 0xb3a237cc9915d2 0xce459b42cf835a 0x11be5068a2508de 0x1de455982cf0c99)) (q (w 0x11bc5db8c8716de 0x31464c8ae90db6 0x17f42fc85fb00f6 0xb3e45283d90bca) (w 0x175c0908abb2239 0x15342a185de88df 0x28348668a2488e7 0x2d8a24dca9b1542))) (q (q (w 0xb32253c4270242 0x1ca2166c721018a 0x129c1668473059e 0x1dac2fd8c951fb6) (w 0xbc1ec85f90b1a 0xb3e3b5894f114a 0x25e439482491c79 0x1ec43e98fed0892)) (q (w 0xb3416784231d06 0x17ec2c68c95094e 0x1dac1ec8fdb0bf2 0x2c3a124c02f114a) (w 0x179426d8c6d1616 0x382409085dd0bc6 0x51c64a86e30e42 0xb363b58aa5153e)))) (q (q (q (w 0x246c46d82a7161d 0xb3e31b8c6d1d4a 0x11541d489551929 0xb3c2f285db09b6) (w 0x4f447687370aaa 0x2a941668a910dca 0x2a7c31b86b30ede 0x15ec2de82491532)) (q (w 0xbc45284b90ed6 0x92600d8826827b 0x49209ec7730279 0xb3603084ed00e2) (w 0x1941ff81150035 0x32321ecce3d059a 0x199c267447386f2 0x11cc0e781ab0cc6))) (q (q (w 0x1ed43e985951baa 0x3d6c09d81750f62 0x3d1403084e9024a 0x1dbc50483d904b6) (w 0xbc2ed85dd0ed6 0x17741ee88a5027a 0x47c03e425b805e 0x1dbc50485db04b6)) (q (w 0x1f63b5802f0bba 0x1ce41d482b70511 0x24245a68c7720ea 0x41a40e58d2b1206) (w 0x358c2ca8dd508e6 0x3d6c3b78ae90db6 0x134a12dc5dd00be 0xcbc2b2804b0cc6))))) (q (q (q (q (w 0x1b8c12e825b196a 0x1ed401084af0fa6 0x5d40b584fd0f62 0x28242ed8f4500f2) (w 0x18c452876b0ede 0x4f403e805f1eb6 0x7da12dc02f0bba 0x743a786710cfa)) (q (w 0x4944e2854518b2 0x17c12d89232176 0x1dac504807d00c6 0x17743b785db027a) (w 0x169203ec8a5005e 0x177409e807d0896 0x336c22a407d805e 0x414431b83b307d2))) (q (q (w 0x2a645058aa5146e 0x3fc3b78ae900fa 0x1dac2ed85dd09b6 0x253a03ec13d005e) (w 0x32c43e98ba708e6 0xfc413816b0f62 0x1dac2fc85e51ec6 0x4f47ad802f0bf6)) (q (w 0x1f42eb899b0bfa 0x19f45d3403f914a 0x1c843a78bc504b7 0x179401f811f002e) (w 0x1dac03e85fb1412 0x12a01fc8a5005e 0x133c33e8ba710c2 0xffc35c84af12e2)))) (q (q (q (w 0x17e42fe85e51c7a 0x1dac2fd8a09027a 0xfc2f18f45114a 0x96a025c07d005e) (w 0x13f403c8c330df2 0x17e42f2804b0042 0x1dac2fd8a09027a 0xfc2f18f45114a)) (q (w 0x30ca025c07d005e 0x268427e874f04b6 0x178c7a2804b003e 0xbc452876b007e) (w 0x1f42fd85f90bca 0xfc2258f62807f 0x12e09e802f0bc6 0x253c4a38bb1172d))) (q (q (w 0x404025811f0142 0xbc452876b0bc6 0x17ec57485fd027a 0x12e01f8c9900fa) (w 0x2862a2847d08c9 0x12c7a285d7099e 0xbc452803f01fa 0x1cea01fc07d027a)) (q (w 0x212c40182c50aaa 0x8ec3da87dd0dc6 0x20fc1f483f907f6 0x26444ac905116a6) (w 0x282c54f8a99136e 0x3d14267404b946e 0x12c07f85e30142 0x288c2cb85730ae2)))))) (q (q (q (q (q (w 0x2a945748fdb04be 0x246c63b8637146e 0x27c433e891310ca 0x38d448c8c87104a) (w 0x2a7c03e85fb027a 0xbc53d8a0b1532 0x12e3b5803f114a 0x4043d88e550fa5)) (q (w 0x1a6470484db0856 0x1d3c78186e30e42 0xbc32a8a090096 0x246c46d863715d2) (w 0x2464643882513e2 0x1f42fd813d1c6a 0xfc5058a99153e 0x14a4167404b8ed6))) (q (q (w 0x2a4437287b30a46 0xecc48d88db0096 0x282c5528a371c6a 0x2ba401f8a99153e) (w 0x16f403e85e50bf6 0x229425c876b0af6 0xd4334403f827a 0x15143b7907f0db6)) (q (w 0xbc2ed803f120a 0x16a41d98a2e8097 0x12c5e69075128e 0x176c83f874f0936) (w 0xfc240802f0ed6 0xfc2c6813d0ede 0x1dbc6718e34805f 0x2a6454f86370d66)))) (q (q (q (w 0x1dac01f8481005e 0x430a017c773027a 0xaf40e28c9b0c0a 0x188430f802f0ed6) (w 0xa147ba403f8ede 0x24ec03282512216 0x2c3406084f909e2 0x1dac4a782870b2a)) (q (w 0x258401f86210c3e 0x2702025c02f0e2e 0x406203ec445068a 0x3d14474411f8852) (w 0x4f62ca90cb09f2 0x7a47998ed50fa5 0x1dac09e894e8477 0x12c01f802f114a))) (q (q (w 0x24f45598a0a807f 0x1c7c30288e88097 0x1dac85f80590e2e 0x17e4062802f114a) (w 0x180201fc61f007e 0x12dc267413d8e3e 0x7144ec80fd04b7 0x3acc56a8287104e)) (q (w 0x176c7a2802f09e2 0x177421b88a50ede 0x8aa12ec773007e 0x277c3da422b8706) (w 0xbc2fd876b0e3e 0x7144c28248850f 0x92601788a502b2 0x2d344698b8b1685))))) (q (q (q (q (w 0x2a7a167c9031212 0x13dc7b1434591ba 0x261400b438380f2 0x34ac1a243d982b2) (w 0xb3c4a780490aca 0x6c43d886e30fa6 0x3f6c25b822504da 0x133c25084d90ed6)) (q (w 0x3f44528383018a 0x17e42fd82870492 0x974017803f1562 0x1d8c20e80168493) (w 0xbc3b58b150f6a 0x1c74062825a84db 0x7c1ec80fd04da 0x3f6c45282870492))) (q (q (w 0x97455885fb0bf2 0xfe3b9802f007e 0x258449d84bf17a1 0x188430f871719de) (w 0x7144ab8c9a8493 0x3d5212dc61f057a 0x28dc5528a912222 0x3d545a1425d9416)) (q (w 0x9b64818b73169a 0x187c00c871f00b1 0x3d5c5d840598c42 0x1b84142805f2226) (w 0x125c24980350d12 0x7bc1368d2a850f 0x1b84142825d21aa 0x94438f86a90d62)))) (q (q (q (w 0x1a7c01680490032 0x188430f8497050e 0x9243b7825b0b26 0xfc24088a50926) (w 0x1dac4a7876b005e 0x141c2f58cee805b 0x40ac38b8ad51f66 0x125c249802f1562)) (q (w 0x449c823425b914a 0x2a94360825c84db 0x5641c1425d953e 0x2d345978b4282b3) (w 0xa2448181ad16e6 0x11cc22884571a56 0x1f4c4a780f70aca 0x92c3da87b10d42))) (q (q (w 0x3ecc0b5817304ba 0x3eb44c2807104da 0x164c09e85db0bba 0x96c0ac876f0b1a) (w 0x1204017876b005a 0x229401f84970926 0x141c2f58670805b 0xe74354415996f2)) (q (w 0x216c512424b806a 0x24045bb86d90642 0x96e3bc8f711206 0x7ac0fa83451a52) (w 0xa0413d82b503a2 0x5660ac824b0dc2 0x2842136c0491d19 0x1de419c8a251dde))))))) (q (q (q (q (q (q (w 0x1ac446489091236 0x29f213dc0350686 0x16a45b98a7918c6 0x3a340248d2b1206) (w 0x251c3f8863504f6 0x314070848104ba 0x1f5a070c76f092e 0x38406b823b0d12)) (q (w 0x176405280c902b2 0x1c7c3b785931266 0x18840628017057a 0x125c017876b0c3e) (w 0x38601688a5007e 0x4f456a91010bb9 0x1dac01680e10b1a 0xb63b9803f005e))) (q (q (w 0x1de2017c6c11669 0x9e4525403f9a0a 0x2f0c0f8807281c3 0x26cc47b413d9336) (w 0x240c48488d30cba 0x8b40acc1d10ef2 0x3a342b084491182 0x22942de82d50092)) (q (w 0x10943b786210c3e 0xb43b580130182 0x27b211dcab31932 0xac3fb8a07036e) (w 0x267c03f899c84bb 0x17d4674825c80ff 0x39d4326890f008e 0x2d345b98c990432)))) (q (q (q (w 0x13fc29286b11592 0x1fa403f89031932 0x8665598d871212 0x1124032839b0991) (w 0xe1474884c50432 0x15ec2de823b03f6 0x1c543b788a50972 0x18840a78425005a)) (q (w 0x12843b585d90182 0x3b46978158829f 0x187c2de814f175a 0x3264212876f0c42) (w 0xba449f414f8942 0x27c45c98a23127a 0x2fcc48c8c871876 0x2a9447288591522))) (q (q (w 0x11fa0acca991416 0x17640108467029e 0x1dbc21280a702b2 0xac4ae414f8ed6) (w 0x3264559868f00fe 0x361c48487e91206 0xea44608049229a 0x1cc65b8b0509aa)) (q (w 0x4f40098159029e 0x22943b585bd0bb2 0x188430f802d0ede 0xae06080a7084a) (w 0x3040158b850b71 0x16e2015c4250ede 0x16540158dd51cd6 0x19d40f881a68057))))) (q (q (q (q (w 0x240c6c3407f9786 0x2e6426a80490f0e 0x253c2ca80a72196 0x1dac009876f114a) (w 0x1c94032414f805a 0x133c0e584ed0e96 0x2e640f7804303d2 0x165486580c101da)) (q (w 0x25ec08f83868087 0x1dac21487af0086 0x1dbc1f08715114a 0x2fec5af4043805a) (w 0x28dc55288e5127a 0xac021814f1416 0x229403f80130ede 0x1c542b1802d0ed6))) (q (q (w 0x10e490802b805a 0x1fe5d8838101ed 0x53e6b380870b22 0x5661b480491635) (w 0x69e6c381931205 0x47a0a7c14f129d 0x69c0a7815912f6 0x10e41e0411f8bca)) (q (w 0x5644a7414f85d6 0x27c461a814f1446 0x15c42b98e471232 0x2a445f182eb15ea) (w 0x2a9453d88e51496 0x264454c8a0b146e 0x15ec021811f12b2 0x17f42f2876f0c42)))) (q (q (q (w 0x4f464c876b0026 0x2294016802b0ba6 0xae01687150ac6 0x1dac0158bd31935) (w 0x3a42015c6210c3e 0x78c3ac83810996 0x305c01a82d103de 0x93c04c83e71ace)) (q (w 0x1dac2128b050236 0x1c54310861f0ede 0xe0201ac8a5005a 0x10e07b80f50092) (w 0x22c45524087810e 0x4fc04381592166 0x2d944c38c1317a2 0x1dac3b78621006a))) (q (q (w 0x1cc01687150902 0xac81788a50926 0x1c542b1876b129e 0x7bc15a4035805a) (w 0x109406340998852 0x359c043894e818f 0x34ac55f8ac8810f 0x27c42cd8a90823f)) (q (w 0x282c51b8aa51446 0x32643ab86b1023e 0x1f0420d82370026 0x264063808713a6) (w 0x17542c782d10486 0xd42f285fd1fb6 0xb43b7871500e6 0x229401584930ed6)))))) (q (q (q (q (q (w 0x188430f876b20f2 0x4124284402b8ee6 0xe8427e85610a2e 0x22940918e9f084a) (w 0xd600f802d0ede 0x21e3b584470055 0x28dc525824713e1 0x1240c981a710ba)) (q (w 0x31e0098cb709aa 0x18dc5118de113b9 0x24f483886b11db2 0x251c144885d1206) (w 0x39fc0e881cb0326 0x31c5e18675073a 0x17943b588a501ae 0x1dbc1f08fdb05a2))) (q (q (w 0x5c00f8921005a 0x32400e861f0c42 0x21c2ea8591014a 0x158c3b5894f0056) (w 0x188401580170e2a 0x21e3b9802d0c3e 0x27c2063c4c31205 0x28dc5258a911c8e)) (q (w 0x31c3bc411f9416 0x3264358811f1592 0xcc41c08deb0eb2 0x2ec426684c10996) (w 0x19416880f501ee 0x19d4009413d892e 0x359c09e894e8027 0x3674865876b0e2a)))) (q (q (q (w 0x4643b780350146 0x5c4528087205e 0xb430f86210056 0xac00b87150ac6) (w 0xae016861f0c42 0x21a01ac0490459 0xae3b9802b0b1a 0x1692043c8e5023d)) (q (w 0x1dc2ee87b5084a 0x28e015802d0e2a 0x292c511893d0255 0x47e5058aa511ca) (w 0xac38a84250f69 0x69c043412b805a 0x4f44c6894e827b 0x19a42f283990ede))) (q (q (w 0x3d8c2fe81250142 0x28c03b802b0256 0x229401680130e2a 0x64403f41258ed6) (w 0x5040a7c94f00ff 0x49400f88e108ca 0x28c2fe812b1352 0x1ec03b87150732)) (q (w 0x1dac016802b114a 0x4962af8c268147 0x1142cc856112e9 0x3294092801909fa) (w 0x176c2ee8af70242 0x4ae21387b4808b 0x6c704846f08c9 0x1de45a7890e8327))))) (q (q (q (q (w 0x24f4053811f1ac6 0x38c4a3804900fe 0x1dbc0c9855f09b2 0x3f6c4d285fd0bca) (w 0x1dac00980a3008a 0x116015802d114a 0x14c09181250bc5 0x2843a284ce823f)) (q (w 0x109c09585e30f62 0x4c08f80450242 0xac3b588a5005a 0xb429e876b129e) (w 0x1c347a540458056 0x5d43d887b50e8a 0x17742ca81250282 0x1dac45280130bb6))) (q (q (w 0x47e022802d0056 0x178a092c02b0f69 0x4940ba80a18142 0x321451d813d131a) (w 0x1dac01680130ede 0x179402280a30056 0x3d2092c8a5023e 0x1ec47ac816f0b22)) (q (w 0x263402484d90e8a 0x1c34389813d0d72 0xb4009876f024a 0x114051802b0ed6) (w 0x47c2fc85fd0bca 0x12c409e4125914a 0x157c26c84cf0092 0x1d14136813c8283)))) (q (q (q (w 0x10ac3da87b10e1a 0x1dbc09281410d72 0xac3b5802d0026 0x17f42f280450146) (w 0x47e452811f0bf2 0x42fa092c1ed0cdd 0x1f043d6411f823e 0xe520d3c02d0283)) (q (w 0x47c0d3802d0e26 0x11601580a3008a 0x28e559909d0ef1 0x239451182e901c1) (w 0x12413580a31416 0x253c03f84d7014e 0x48408d855f207a 0x1774482854518b2))) (q (q (w 0xb43b780130bb6 0x229402284810ed6 0x28e0158ff70712 0x40f40718bed04fd) (w 0x53c7fb802d0ede 0x17f47ed858f0256 0xac0098ff70146 0x11424b876b005a)) (q (w 0x4840c940a3914a 0x1c4c2ed85e300a6 0x1dac051907f0e2a 0x14e022802b005a) (w 0x1245e290b3010d 0x12043b5801309ae 0x1e42a280530ede 0x2414016855f00f6)))))))) (q (q (q (q (q (q (q (w 0x229401580450bb6 0x1fa043c76b129e 0x3c0203fc3df0f86 0x175c33786f9064a) (w 0x132c0248551027a 0x10a419186b90982 0x1ed4468819100fe 0x1dac01680130ede)) (q (w 0x229424b84930056 0x17f42f2805316ca 0x1fe85f8045010e 0x42fc043c04901e9) (w 0x40409d85e5027a 0x1c5438985db0bc6 0x2d9403f870d20fe 0xb43b7876b00a6))) (q (q (w 0x14e45280450056 0x1b7a03fc53d0059 0x157c5e4875505ba 0x28e3e0907f120a) (w 0x2f2485d88d10f61 0x178c2fe8fdb05ba 0x1f0403f80a30bb6 0x11424b80530732)) (q (w 0x229401680130ede 0xae3b9802b0ed6 0x7141ec860512ad 0xac3b7815f057a) (w 0x11630f876b005a 0x304686907b07c9 0x2b62029c02d0b2a 0x14c85f407f8232)))) (q (q (q (w 0x188430f90790056 0x8b41dc40538ed6 0x3c9c2cc8e6104ea 0x16243558c9b1b5a) (w 0x3f6c02c85d31a1a 0x1dbc02280530bfa 0xb4009802b0e0e 0x188430f876b114a)) (q (w 0x7141ec8956808b 0xac3b7815f057a 0x124c30f876b005a 0x1aa2029c8a5008a) (w 0x447a02cc74d0542 0x31c69540a39a1a 0x94447c809915ae 0x187c383824900e6))) (q (q (w 0x1dac016876f0c42 0x96a04cc8a50926 0x8cc55982b503a2 0x3bc07880d70d46) (w 0x2940e685e10192 0x26400e811900fe 0xf843b580130d62 0x164c3d4876f00a6)) (q (w 0x17c3838059008a 0xac45280810146 0x16a43f64099805a 0x2acc69589010db2) (w 0x3c0402d80d7045a 0x92c03981cd0996 0xedc3ac883d0d52 0x188430f80130132))))) (q (q (q (q (w 0x11402984930ed6 0x28c02f870700b2 0xb401588a50102 0x27c4231826c80b3) (w 0x14ec48c8855122e 0x288a02dc6b10e96 0x32406b893d0966 0x1cc0a98f0102fe)) (q (w 0xbac02d83b7107a 0x282c51b8aa51496 0x187c009870700b2 0xf84249876b0c42) (w 0x1142c9876f00a6 0xac45280810146 0x9443574059805a 0x1fc0a980730bb2))) (q (q (w 0x164c05180590112 0x187c01580810e0e 0x229402284930c42 0xb43b7805307c2) (w 0x194168875680b3 0xfc3f8405b9a1a 0x7f443d9010807f 0xfc51b8aa51496)) (q (w 0x24f42ec815302fe 0x352c7c086af0d62 0x1ebc1f482ab215e 0x3dc402d90bf0182) (w 0x20438380591e66 0x12043b580130056 0x14c1f088a5008a 0x379a01fc02d0ede)))) (q (q (q (w 0x124c3b586210c3e 0x1622022c8a5008a 0x11401f8fdb0ba6 0xfe3b9802b005a) (w 0x11601687c10f75 0x41e2029c2dd0ead 0x187c310803f008a 0x40aa01fc76b0056)) (q (w 0x11603b807b0a0e 0x43540e782230b75 0x1d2c15780730d4a 0x1ed402f8119027e) (w 0x204051883d0f5a 0xe6415e807700f6 0x1c1c4d48013008a 0xfc2ee802b1d66))) (q (q (w 0x116452876b005a 0xfac82d86b11079 0x28dc5528a4b1446 0x2043b7876b1416) (w 0xaf403b807b114a 0xb438389a90732 0x177407f802b1d66 0x1163b98045007e)) (q (w 0x20402285fd0145 0x116452802d0056 0x2c9402cd0591c11 0x11401f802d0e0e) (w 0x16e0158ad50ed6 0xefa012c0250059 0x343402c855f09ee 0x16c3838fdb0bfa)))))) (q (q (q (q (q (w 0x22940168013008a 0x10a03fc02b0ed6 0x10ac7b2894f0172 0x1fc03887b502de) (w 0xfc3b588a5004a 0x34346da81b1008a 0xb401587070bfa 0x1ed2012c05b1fb6)) (q (w 0x442405e80a502f2 0x204012807f00e2 0x36d40d8803f114a 0xac38385fd1a1a) (w 0x9602d8fdb005a 0x343401287c100a5 0x4c02d85fd1fb6 0xac38388a50ed6))) (q (q (w 0x965578013805a 0x2f6c4f2867b12fd 0xb60f58fb88057 0x28fc31b86b30055) (w 0xd847fd402b93fe 0x28b43b6802a807f 0x94028800d14d2 0xfac6ec402b8026)) (q (w 0x279c50c83ab0d66 0x353c2cf8a011482 0x450c33c802d1f06 0x144006876d0e46) (w 0x23c40158013004a 0xae009905f0056 0x29ba021c3ab1b7d 0x44ea022ca2d0a16)))) (q (q (q (w 0x3e2c13740538be2 0xac38a8025001a 0x1efc73c402b8026 0x4c0158025001a) (w 0x1abc33c8f728057 0xabc155850711de 0x3438f86210c3e 0x19ec231405b8026)) (q (w 0x24440fe887a80ff 0x1c7c50b898b05e2 0x28b43db8a6f075a 0x29ac03f89e5057a) (w 0x39443df8a3f04de 0x94006802b00b6 0x3c2c4ff40818026 0x29bc4f28081007e))) (q (q (w 0xaf45168a6b147e 0x39443db87bf04de 0x4c006807f00b6 0x34201fc02b004a) (w 0x1dec33540818072 0x16c728871f03ea 0x279a044c013001a 0x290450c8a791de6)) (q (w 0x22c48f87eb0b3e 0xe74354876d0d62 0x450c6a78d550cf2 0x1edc03f803f0112) (w 0x16c1378e510f7e 0xaf438f8025001a 0x188425180130056 0x409a015c0130c3e))))) (q (q (q (q (w 0xeb46dd403f9e8a 0x298202dcb4d10ce 0x1eb4214841b0ef6 0x22603b87231f6e) (w 0x284c1788adf1481 0x144044408b949a 0x4c012800d0056 0x22bc12280228113)) (q (w 0xebc00d801907da 0x26638681408047 0x28e59181a503fd 0x3c1a05ed0931535) (w 0x31e81587170856 0x1ec2068c1a903ed 0x2812070c7b51c46 0x1192077ca9318c2))) (q (q (w 0x1da401240f18242 0x36b459380228203 0x4c8a14023802e 0x1c8425580228233) (w 0x1ec43da87bd0dc6 0x4c00680890056 0xb3427e4023804a 0x5c2328f63002e)) (q (w 0x47e33c8bc4802f 0x3404487a70232 0x8e01180250026 0x2dec00d8019002d) (w 0x14400680890056 0x5e01180250026 0x4c006875d0f01 0x663da842b00f2)))) (q (q (q (w 0x22a00dc47d0969 0x8e5238a290c6e 0x9400b802b0031 0x28e46ad8ade8033) (w 0x19e4429408b945e 0x144c41f89948257 0x28fa022c0450116 0x3dc02240238046)) (q (w 0x1db43be8f71122a 0x119407f816b0046 0x144006812b0f86 0x2ba400b846d00f2) (w 0x3d1c7a180190232 0x1ef401580130202 0x3e5c2324023804a 0x8c03c812b0f86))) (q (q (w 0x340158f431e8e 0x1ef400b801300a2 0x1e9c08c8101004a 0x28479040198032) (w 0x1c340ba88d11e8e 0xac00c87b10f5a 0x3408c8101002e 0x195a00bc0250026)) (q (w 0x144006849f0f7e 0x38c43c740198026 0x19a2011c3ad1de6 0x89400c84b50ef6) (w 0x1c5c3d680512056 0x94015800d002e 0x13cc21940198026 0x11606384f715e2))))))) (q (q (q (q (q (q (w 0x30a44ad8dcd0d51 0x31e4668a2c8117 0x19e4335808b0bb9 0x1cac0228d810032) (w 0x1c5c3d687bf0202 0xac00680172056 0x4c01280510112 0x5e38a86488027)) (q (w 0xcb200cc2df1645 0x2cc49b40258316 0x11639187ac8057 0x26a2044c4230f61) (w 0x43c894408b8e3e 0x1b544b187568203 0x29345b58c228233 0x2aa45528a9b144a))) (q (q (w 0x181c009876f0257 0x4f43b78aa0827b 0x283c0598ec0827b 0x15ac5388999144e) (w 0x24045bb8b391846 0x2acc3bc88c51206 0x160c18540b38c6e 0x249c492888110aa)) (q (w 0x282c61182e9127a 0x2cc5368aa71446 0xba401540b38c6e 0x287c19f8a07195a) (w 0x29a44c489b51532 0x308c297402b8166 0x2acc3bc89011672 0x18a2059c6070026)))) (q (q (q (w 0x15b401585850776 0x1fe4174893d124a 0x288c5258a0b1846 0x26444db8a6d154e) (w 0x4c31b86b30166 0xae3b8832b0c0e 0xaa059c0130a5d 0x181c009812b027a)) (q (w 0xac44e8a9e8057 0xa343a0402b827a 0x81c13485291662 0x19347448b170e6e) (w 0x2d5c643880118ee 0x2dd449389251252 0x308c3fc86370d66 0x16f4195812b8dce))) (q (q (w 0x227405984350c0e 0x2a82059c02b0ede 0x2cc5548a9b0256 0x10d430380130b7a) (w 0xa9c3fc402b8056 0x1acc39b85550ab2 0x2004744892918ee 0x15ec3738c23124a)) (q (w 0x2a9c54f86070b7a 0x225a059ca990026 0x15542438b310332 0x18dc39b87f90c9a) (w 0x31dc4938c870d66 0x200458b8e891252 0x15b43738c23124a 0x25642de80b314da))))) (q (q (q (q (w 0x249431b8a231322 0x2a9c54f86071846 0xae0158a990026 0x2cd2059c6e71d11) (w 0x2db4095862b0d0e 0x28945508ae90dce 0x16f43b78aa91536 0x2d7c505412b8026)) (q (w 0x80c6f1413d946e 0x215461a87eb0612 0xfcc5f08135123e 0x1f9421e4141877a) (w 0x38a0a7c3bd0586 0x8ba0a9c4b7003e 0x57e07181c303ca 0x1d2453f41938082))) (q (q (w 0x1ec03b8152834f 0x40a4032415383fe 0x13540c6851907b6 0xde402488d709ae) (w 0x8c45bc845a8363 0x71603d807705a6 0x8c422d832503fd 0xb4c11841c5838a)) (q (w 0x87c03241cb83d6 0x135c26a851907b6 0x1c446b84af017e 0x3e1406a81790316) (w 0x35633e83790092 0x2dc2a18b8101c5 0x3d5c25881b109ae 0x12433e81cb01aa)))) (q (q (q (w 0xb640e240d586f2 0x27c24883db00ca 0x73e1698afe838b 0x13542568f5701c6) (w 0x3ac0af809f038a 0xde402480b7017e 0x7a40a940b781aa 0xb4c59182310386)) (q (w 0x6c406a83790092 0x21dc0e38d7a817f 0x64c26c801d01ae 0x2fc7ab84ad0a7e) (w 0x235c0d8818d0eda 0x3541bc8049016e 0x62c7729152816f 0x159c53940b7816e))) (q (q (w 0x336405b40bf8ad2 0x2e009800a816f 0x2a6205bc773016d 0x35654f8a9112da) (w 0x189206bc18d11ad 0x2aba075c6230026 0x1241bc80f90186 0x2de17e848f016e)) (q (w 0xde402480a30461 0x2c8c0f381cc8147 0x2dc16f83792062 0x1d4410840b78092) (w 0x2dc14282770506 0x40c45918dad0316 0x1241bc81cb05be 0x54e0bd80ea816f)))))) (q (q (q (q (q (w 0xe3a0afc67b07e1 0x179c5374193877a 0x2b820d8ccf71512 0x37d20e1c1bb0d82) (w 0x3cf41d041c59ade 0x7a476a41c796c6 0x7be1d6878e839b 0x28fa0f8c48b15d9)) (q (w 0x331a0fdca4d0bda 0xfcc52141fd817e 0x1a2c85c42039436 0x2fc53142079b8e) (w 0x372400980bf83fa 0x29f42f48a7283fb 0x86611c83908423 0xb5a10fc60d1ef1))) (q (q (w 0x2b846ed42258752 0x289c0098a1a846f 0x1a6211cc6110c12 0x19b211dc4e10dee) (w 0x1dac25142439f9a 0xbac5aa405980b2 0x8b613a822c848b 0xb9209ac34b0269)) (q (w 0x14dc32f42478502 0x31f2124cb9b0dfe 0x347c3af424b8d82 0x9460248eda849f) (w 0x1d4039807100b1 0x1ce2b785ca80e3 0x1ec203ac07b0861 0x96e1ef87af0a9e)))) (q (q (q (w 0x1cb2107c20f14d5 0xbf41d58309032e 0x9762158058832f 0x9ae2ac85e918b9) (w 0x1e82136c37916b1 0x25ba137c79d053e 0xe601c803b1db2 0x1aba01dc84f1225)) (q (w 0x49402c42779b9a 0x290a092c4290856 0x357213cca4f0026 0x2472b8309026e) (w 0x138c098427b836a 0x4c617982f50fba 0x9fe51782f11431 0x8aa143c27505c5))) (q (q (w 0x12c4668422b806a 0x459c7fa8b108513 0x1f046448ee10a8e 0x1c3c02c428d8e1e) (w 0x19dc4b4429f8e22 0x4542f042a783da 0x1d642888cdc822b 0x18638280610da6)) (q (w 0x2a7a155c6a10cd1 0x104402c42af8dce 0x1c6438d8058856b 0xb36208839e857b) (w 0xaae28b8fbd0555 0x9de38b827711dd 0x8b60e0822d222d 0x63e7ff8077031d))))) (q (q (q (q (w 0x31f2167c63f1afd 0xb562f482d1915a 0xe8216ec915038d 0x2ec03842e39fda) (w 0xbce3068c4c8177 0xbd6213842500b1 0xe941cf81750861 0xc962d68a528647)) (q (w 0x2e0a195c41f1c3d 0x145c27d432d86c6 0x349219fc6a90d5e 0x2b921a1c2f1181a) (w 0x1d21a2c7d9090a 0x14ac39b407580f2 0x1c2c02c43618dda 0xda480a43838e12))) (q (q (w 0x7b433b83ca870b 0xe3e0bd8058870f 0x153c07543958a96 0xe6e0be80ea8733) (w 0x280c3088013141d 0x90c33443a59402 0xebe1cc87ae8487 0xe8a1dbc6b713d9)) (q (w 0x1e342e583a901fe 0x19a1d1cb4d10d6 0x107402c406780ee 0x1bc30c82048773) (w 0x14cc11e88431132 0x8f63df8edc840b 0xefe15882a30ead 0x2902020c0db0081)))) (q (q (q (w 0x36e50089e71c8e 0x1cba052c0a500e1 0x2eca1e0c07900ee 0x28045208a19038a) (w 0x7161038a2f139a 0x278c51e824514ad 0x299a1e5c9fd1456 0x29921ecca810ad2)) (q (w 0x15ec8a143db8c1a 0x25ec00e81f887bb 0x307a1efc329064e 0x3ac12d8cd70a96) (w 0x394438b8c8902fa 0x29340298a3e84b7 0x24c41b889fa80a7 0x1c7438f805886e3))) (q (q (w 0xf9635a826a87c3 0xd4e4fd835313b5 0xd4c1a6834913c1 0x271c32989c086a7) (w 0x70c48c435386a6 0xfb61a38acd077a 0x50617483470281 0x2dec022842700b1)) (q (w 0x4c5c340458f62 0x28e446f8a0c87e3 0x2b1a1fcc9bd14de 0x9b21fdc01f00f2) (w 0x2f2c09d805902ea 0x15f42ed85dd1cfe 0xcc3e482df1376 0x3433d837f0026))))))))) (q (q (q (q (q (q (q (q (w 0x12421683768277 0x1da4009813b2286 0x4ee006867b19be 0x24945a6855b07f1) (w 0xfea0bac665113e 0x79c2578071085a 0x4c5e2866b0cd2 0x1da40ba426d8cf6)) (q (w 0x57c3b6813b0066 0x9b2019c00d0026 0x450c01986e3005a 0x1dac019c00d19be) (w 0x5d611c8a188277 0x270c4fb83491425 0x30c0b6423986e2 0x183c2bb810684db))) (q (q (w 0x1ffc3ea805704c2 0x41e441888b1076 0xfa130c59f134d 0x91c03186ad1f7a) (w 0x8bc02782a305ca 0x1dac82f403f8466 0x91e3b58dfc809f 0xa8e1de82e918ad)) (q (w 0x3062172c6790f05 0x2b721b8c2e90376 0x172c2e4812d08d6 0xfe63b5800c86ef) (w 0x3b8a151c33b0545 0x153c78c433b9096 0xc9c3d887af0aca 0xfee1be87bf0832)))) (q (q (q (w 0x59c0ea82490105 0x217446789250412 0xbca041c1d71066 0x4c54241678bd2) (w 0x926483827683ab 0x75630481d520d5 0x9de02c87191789 0x9da179c3fd21cd)) (q (w 0xfcc52043fd88c6 0x28fa1ffc6171432 0x299451689cb1696 0x23f4520441b94de) (w 0x29f453a8a2f13ce 0x10c653c84259432 0x10ce6048c251479 0x1eb43d8871d0771))) (q (q (w 0x2ae21dcc7bf0f76 0x3ac04544378092 0x290a045c07b00ee 0x74071443983f6) (w 0x37600e80dc81c7 0x49a00ec01d024d 0x23c038401f803e 0x48e0918070811f)) (q (w 0x1c205cc0b900e1 0x444038411d823a 0x1c608b80708223 0x1a9a08bc17b187d) (w 0x4741ac41278e2e 0x8ee31e823a86b3 0x112a124c7170491 0xd1c0a7444582ee))))) (q (q (q (q (w 0x111e31a868c829f 0x10c21b0c63506c1 0x1a4422a4431886a 0x7163cc81c48893) (w 0x299a1bbc02706ed 0x112e52b8a931dae 0x10602081110149 0x1f6440190370431)) (q (w 0xd12088c2f10fba 0x1f6c326864b036a 0x1c4c1c783288433 0x38ac1b18419178e) (w 0x1dac41c4017802e 0xd164c18a37145e 0x2d721c7c1ed065d 0x151c1cd44558c36))) (q (q (w 0x394420c825a8737 0x1c347098bc488af 0x3b3a22dc7c113a6 0xfcc09a44638c32) (w 0xb7c40e8758826b 0x4646e644658cee 0x6d4327446d92d2 0x11f633e800a88df)) (q (w 0x387223fcd0f064d 0x15fa242cb9b0dfe 0x5cc00f448b812e 0x5cc00e401fa262) (w 0x2e0c568801f803e 0x7260e4835b081a 0xd6e3e0870d1db9 0x124633a855f0ea9)))) (q (q (q (w 0x239224dc6b713a1 0xd341ab8a0d0eda 0x239224fc9f313ae 0xd341ab84a3891e) (w 0xd5e24f849b076e 0xd561aa83470945 0x127e1db86b7148e 0x127c4f983551499)) (q (w 0x105420b805886ab 0x1db41c588e4882b 0x297c3b58c3c8717 0xd3c472851d093f) (w 0x2ba44f9838b141a 0x29621c5c35506ae 0x1adc53444a38d6e 0x128c35b836e894f))) (q (q (w 0x1dac253851d06df 0xedc547834f11ca 0xe2c1ab835515d2 0x29da1abc76d06ab) (w 0x1dcc25343b78d6e 0xd541ab88e50b46 0xd561c583b70716 0xd121abc29f0eb1)) (q (w 0x144019838b80d6 0x135a251c0130eda 0x16a41db44ab8abe 0xedc2cf84a68967) (w 0x1e1425988e50ed6 0x12fe3b58050896b 0x2e407c44c1868a 0x1e0c1be849a8987)))))) (q (q (q (q (q (w 0x129c4c987c90b62 0x126e3c284b311ca 0x264c24d867f06dd 0x129c3c284b311ca) (w 0x1e1425988e50ed6 0x126e750878c86df 0xa7632e829d0cb1 0x1d6a136c37304d9)) (q (w 0x2c021b9c443056e 0x1a547b444a7924a 0x12ce2f4856f05aa 0x24644938d010d7d) (w 0x13267898344898b 0x3e8a058c3ab0161 0xc2c099823f0d8e 0x21445f383911596))) (q (q (w 0x76443d88691232 0x220440388f503b6 0x4ce19983b50686 0x29dc53e86b701b5) (w 0xe7c1a240db94ea 0x287211fc3a90766 0xd14180842316c2 0x1fac17582e92022)) (q (w 0x246448f8f69190e 0xd121a1c3e9159a 0x132e03583b580a2 0x2be2266c67d1701) (w 0x9e2268c0b50012 0x2b8a13cc6090c22 0x1cdc39f82690526 0x134e33e8bd48527)))) (q (q (q (w 0x139a26fc7050d51 0x151c35744e9963a 0x4c3b4905489db 0xf5454a86790ed6) (w 0x450a279c0131546 0x1b9454d45078ed6 0x123a285ca931542 0x92c48c8c870a3e)) (q (w 0x2a544f580131502 0x142c0a286850dca 0x30ec24745138cf2 0x2a0c1258919190e) (w 0x2a7454689ed0026 0x142c0a286850a26 0x5160278ae90cf2 0x1b9452c4513848e))) (q (q (w 0x1dac225451594ae 0x1dac107444b9932 0x1454285844b1dae 0x112e0a285131932) (w 0x37121eac3d51529 0x142e4f186371dae 0x2992123c6e7048d 0x145e76b85138ed6)) (q (w 0x6ec3b5876d13fd 0x145c2f485ad171a 0x1db44fe4517809e 0x92c48c8c87104a) (w 0x51428b8a5b14aa 0x142c4f745178c6e 0x112c33d81450a2e 0x29a2225c145093e))))) (q (q (q (q (w 0x127e52c876b0b5a 0x127a225c1450896 0x514123449f828a 0x1da422584f3093e) (w 0x91e3b58a62828b 0x2912107c20f14cd 0x112e5248a470dca 0x1dac37388f10f35)) (q (w 0x1efc713449f809e 0x1ed4303863289e7 0x404422183e90e6a 0x1fac37183bd030a) (w 0xd2448e891f117e 0x145e2d6820e8a17 0x14665f0915b1951 0x32a42f486e51501))) (q (q (w 0x13c1f6844a8a4b 0x1dac28b444b93d6 0xca41ca824e8a2f 0x28742118c391fee) (w 0x2cb47b48a3105d2 0x145c28a80491932 0xdfc3b5820f07b2 0x514371848f0896)) (q (w 0x127c1ea80130a4a 0x93e0278a8d0d6a 0x93e12785b3139d 0x13c37288f1041d) (w 0x1efc227420f8ed6 0x127c1ea8145049e 0x299a1cac20f009e 0xe544e78bdd0ed6)))) (q (q (q (w 0x2874077891910aa 0x13cc1a28e69033e 0x83c127823d0eda 0x4c37187850a4a) (w 0x3cbc027849f07aa 0x8e35a802281df 0x67e3d78f810f59 0x3e4c3da420f8f7e)) (q (w 0x3e0c5e2877d0856 0x3ac0a3424f833e 0x123a0a3c07b00ee 0xe56797804f07da) (w 0x1db44ed82e90965 0x27721eac6090d6a 0x4c4f483d5049e 0x1b8c1ca89ed13ea))) (q (q (w 0x3bc027849f028a 0x2e1a1cacf2f0a0e 0xbc41a2882b047a 0x1dac30486e30966) (w 0x2a2c1078a4287ab 0x289c1078a1287b3 0x2a741078a468897 0x1b8c1ec844b07aa)) (q (w 0xe54077849f028a 0x1dac1f843959e5e 0xe5624f839507ab 0x1b8c3b5824f170d) (w 0x127c0778507072a 0xe567978993028a 0x29a2092c12518cd 0xba440386370b3e))))))) (q (q (q (q (q (q (w 0x49428c89190582 0x123c009876b03fa 0x1b8c107882a824b 0x1dac092814501de) (w 0xe54797804f093e 0x4960a280ef0a0e 0x127c160c76b170d 0x142c28c4125824a)) (q (w 0x4c53985e91402 0x290453f89cd0eda 0x12bc7cc8156872b 0x19a45e285f703ce) (w 0x124016848f1ffe 0x514371839506fe 0x17a4027850701de 0x127c53f801314e6))) (q (q (w 0x2802016c1251482 0xb44f3804f07da 0xb63b681251482 0x83c016824f1431) (w 0x141c07781450dc6 0x34fc092849f14fe 0x107c02c402d824a 0x7ea077c39f0842)) (q (w 0x1b046608c5d077a 0x1ab42a484fa824b 0x168448c41578d52 0xffc10141fb8496) (w 0x162c04987da8407 0x121c273424f9d4a 0x2b0444a824f0a06 0x1e8413786f102c2)))) (q (q (q (w 0x2ce448c88a70f3a 0x172c36087891226 0x1e74101879e849f 0x2ba41318a968407) (w 0x840ab4263893e 0x452c89c832882af 0x45427c80a4872b 0x172208ac151029a)) (q (w 0x53625485310a6e 0x2d9a1ecc6770015 0xfa424d43f1875a 0x4c1ea864287ff) (w 0x112e5a68e24883f 0x21b2243c5c11101 0x1dac4db449f969a 0x112c4d584b39b96))) (q (q (w 0x2d34566804e89e7 0x18d42438a6489f7 0x137c3b58a67001a 0x8d427d84b50896) (w 0x2f8435890632136 0x2d341758acb07de 0x6c4630444b90ce 0x14a243cb4d0f0a)) (q (w 0x2d343c282fd0712 0x19cc02740538896 0x1c1423686a88897 0xe2477789c90d62) (w 0x21b422583b30f0a 0x112e243800d169a 0x11b63c2913f18c1 0x1f245a6886d0896))))) (q (q (q (q (w 0x14c5a6886d08da 0x112e036810e80a7 0x121c1ea876b00a5 0x2d4a1eac76b00a7) (w 0x11b62e085d10332 0x362a243c93520c5 0x3bbc43382eb08da 0x11b65a683b30f1a)) (q (w 0x418c84d844b0341 0x2b4440810f02c2 0x3bbc43382eb0b02 0x2d340dc83b30f1a) (w 0x210c26891290bda 0x1f843fd881f1022 0x219c17584bd0976 0x3bbc287802709e6))) (q (q (w 0x2d341d9878d0272 0x1a445bb83b3061e 0xbac5a68eef096a 0x26446ef83d6815b) (w 0x220405683510152 0x9c64883d509e6 0x1e3409c8eef0a1e 0xbac1d9830f169a)) (q (w 0x12f43f040ad96ee 0x3bbc28784f31022 0x6865a683b30f1a 0x25c0d080e90169) (w 0x9c64880ad0b02 0xc3c5a6878d0272 0x25e5bb82eb0766 0x13cc2f7846d0fed)))) (q (q (q (w 0xecc3c6850f0052 0x25c5a68eef04e2 0x2ccc5f98100815b 0xe0018069000a) (w 0x43c0368161090d 0xbac5f99129013a 0x210c3f0881f10ce 0x143c27980290ff6)) (q (w 0x3bbc13883b30f1a 0x43a002c097169a 0x6641c883970802 0xc05680050012) (w 0x207c42186471102 0x219c17587e10ff6 0x25c138802909e6 0x3bbc1d9878d0a1e))) (q (q (w 0xecc3c685f5169a 0x144404003969a 0x2644175864708da 0xa427987f707aa) (w 0x1e34287809704e2 0x1a65a68eef0766 0x426c0cc85c10009 0x1e3404b886720c6)) (q (w 0x1b22036cb4d0766 0x66447f409d969a 0x220403680050012 0x143c3f08647103e) (w 0x2ccc777878d04e2 0x219c5a683b305d6 0x27404b802909e6 0x40c30785cc800b)))))) (q (q (q (q (q (w 0x211c44987ff09ce 0x1b61348293058a 0x7a04bc7c50589 0x12d4624409d88be) (w 0xb640f29120815b 0x40616c912081d3 0x192081c6b50a45 0xde47d5407180e2)) (q (w 0x1c340cf413985be 0x26ba0d0c7bd0333 0x6e625989ab0b3e 0x337a01fc049007d) (w 0x1ef40cf42698ed6 0xc45fa86a884e3 0x1db48a1803f0527 0x9a43b5837f04e2))) (q (q (w 0x1c5c107866b03ce 0x390201fc67b0026 0xf8c35482511cc2 0xb743e78cdd1a1a) (w 0x3e6447980f90312 0x1da401f866b03ce 0x1d44589876b0eda 0xdfc33d807f04ee)) (q (w 0x199c0c7420f8092 0x12bc258820f0e0a 0x63e1bf867b0092 0x80e1018051113d) (w 0x83e5cf8acd0871 0x29f41748333186d 0x83c5448a4d144a 0xd1443683b084a3)))) (q (q (q (w 0x1dac247825100a2 0x63c28342698ed2 0xf541da820e831f 0xf441018925169a) (w 0x1bf44e1420f809e 0x3bfc01c8a131272 0x6e41ea885d158a 0x29bc0588a7c8073)) (q (w 0xe45268a2513ae 0xe61a28207193a 0x30d44978eed1329 0xe425f82511232) (w 0x83c371866b03a2 0x2c611c82c1009e 0x2ddc4408e710f15 0xef4776885d169a))) (q (q (w 0x265449782e90472 0xe425f83d1017e 0x8e4058896903a2 0x123c160867b031e) (w 0xfc3b5815f0eda 0x1f3c58940398ed2 0x80c4928b4d04d2 0x13c24782c10162)) (q (w 0x1da43b6876b1b32 0x19b40e8815f007e 0x19ec01c86690dc6 0x8cc0f38fd68073) (w 0x1e72058c4530462 0x38320c7cacf02ea 0x80e283803906f6 0x249461a83d505e5))))) (q (q (q (q (w 0x63e1a2818f124e 0x83e283876b1345 0x35541a2812900d1 0x27c1d081951dce) (w 0x3e7423984af122a 0x62c3a8875f0162 0x1e744928cdf0092 0xb0433d87771a4e)) (q (w 0x1d4a034c07906f6 0x1a4028818f085a 0x3e6423940698582 0x12bc0f38cdf0316) (w 0x1a437186690cd6 0x141c13b8203041e 0x1db43b5815f0072 0x1fc33d8769091e))) (q (q (w 0x1a0c7454039807e 0x1e4077832280d3 0x13bc032407f80ee 0x954126811d0226) (w 0x25f42cf8980813f 0xdf417241138ed6 0x6562d48980831f 0x2642101c4b518f9)) (q (w 0x93a089c113032a 0x244c59c884f1846 0x15a436082d10f12 0x6560dc81130bda) (w 0xff2107c2a1050d 0x3f1c51b42398cfa 0x23946058eaa849f 0x2862128caa51532)))) (q (q (q (w 0x279c5208a7d0282 0x6e408989491402 0x9a613c8a408283 0x9c60dc81130d7d) (w 0x2b9213bc1b90fe5 0x6e43fb42798372 0x15e0dc8056850f 0x1f82150c1b90ff5)) (q (w 0x6e403742f38372 0x44c3ff406f8226 0x6e4401430f8372 0x6e456043518226) (w 0x44c3ea437b8226 0xec608987dc872f 0x1f7a1dac1130fb1 0x44c00743d18226))) (q (q (w 0x44c0dc8d44801f 0xf8e08989b887af 0x10221fec1130fb5 0x2b0a200c1130372) (w 0x44c2e844098372 0x44c0dc8702885b 0x6e408980aa8873 0x44c0dc82b88157)) (q (w 0x112e0dc882e8573 0x25ca15fc113057d 0x6e404044538226 0x44c0dc81928103) (w 0x9ee0dc827a8327 0x4c60dc81130261 0x81608981b90409 0xdde08981b906ed)))))))) (q (q (q (q (q (q (w 0x117e08981b9175d 0x862041c1130105 0x44210cc1b90226 0x41a088c1130372) (w 0x1312083c1130372 0x4ca236c1130372 0x6e409a41338372 0x6e403641358226)) (q (w 0x3394191406d8226 0x6e618782768227 0x207a191c3bb0f25 0x288a1ddc47707a2) (w 0x6fe69489f1037e 0x2a1a1e8d15d11d9 0x29ec88286090026 0x15c08283b488ef))) (q (q (w 0x224444686c5036a 0x456408a8064890f 0x4841d08b6309e2 0x12ee5f98aa48967) (w 0x1e72157c2af1531 0x2a9c54c8dc3009a 0x41a43738fea809b 0x19d4347802b15d2)) (q (w 0x2dd4026402b8016 0x133c25b8beb0dc6 0x253c23981bf0056 0xcbc28486432142) (w 0x181c00987730ede 0xf241d4817b02e2 0xd640d48235205e 0x144426d8121074e)))) (q (q (q (w 0x5f4110857909fa 0xae3b5807901e2 0x13611084b30af1 0x3c6015817d02f6) (w 0x3dc07a821b0701 0x26b45b38aa68437 0x1b8c0d5821b167a 0x1644354893d014a)) (q (w 0x205c141876b168a 0x104403f83a907a6 0xfa40b781790842 0x17942fd8b63049a) (w 0xac07885dd208e 0x253a015c1210026 0x5bc2ee85910436 0x45c3b9812102fa))) (q (q (w 0x4541f3407f8ed6 0x1dc5b183a10e66 0x108403f40f18242 0x1dcc3b7811701e2) (w 0x2cf203fc02b0042 0xf6443780f3015a 0x19c433682b30cea 0x2d6c81d40ad8026)) (q (w 0xe0411382230456 0x244c4a780f701ea 0x45625a878881e7 0x218c16d80870119) (w 0x454552812b167a 0x2b400583c101e6 0x24f42f2859100fe 0x17748238b410142))))) (q (q (q (q (w 0x5f40b78421168a 0x1e43e680f107d2 0x1dcc01580210242 0x4c3b7876b022e) (w 0x4402687328017 0x1dc08b800b0822 0x2e01580210242 0x2a645038339143d)) (q (w 0x6dc1e18cac8023 0x13601682ae8057 0x234c39c828f1809 0x44ca03fc6eb18ee) (w 0x19043e2829707a2 0x18f4375807f1252 0x236214825c80ff 0x14a42db82790571))) (q (q (w 0xdea050cccd0a02 0x435c3d840ad912a 0x29e2078c0eb00b2 0x19845bf40f383aa) (w 0x21d421741178846 0x2b605684e68257 0x2343d387a90aa1 0x4ac38e808c82fb)) (q (w 0x6ae02b888a8257 0x8a0dbc88f06a1 0x29f44f38a770422 0x772011ca191482) (w 0x9220eac3511062 0x104c57585470a96 0x3aa0eecc891ca2 0x1ec203bc07b00ee)))) (q (q (q (w 0x86e79987ad0256 0x8863d7839b0d4d 0x86e0448ba30435 0x5a40bd81771081) (w 0x108c3d7854f1032 0x88e7e4879e82d3 0xdea113cd390a25 0x17d40dc422b8de2)) (q (w 0x27480642498be6 0x2761b38b83081a 0x2cec5bb86cd0105 0x6ec17483350612) (w 0xa0e1b488d684bb 0xd2c1de862716cd 0x17746cd80ea851f 0x304141813f0312))) (q (q (w 0x5c407d413f8bfa 0x5c668f815301d6 0x143453e834b0325 0x1dbc1f780a7128e) (w 0x28bc07c8a4104da 0x252400580d90316 0x4c53f8aaf027e 0x1ddc4a783690092)) (q (w 0x73c0c84193956a 0x1241b4819300b2 0x11f4557894f027e 0xc9a0c8c777156a) (w 0x64e0f48231054a 0x73e24b855d09b1 0x9b6117827d0461 0x9b40f290730985)))))) (q (q (q (q (w 0x73c0328f110926 0x10da0e7c04906d2 0x64402c827d81b2 0x4fc23e8193039e) (w 0x2ad40248369155e 0x135209fc777129e 0x251c249834b1c7e 0x62c06180b91482)) (q (w 0x3e453a81d103ca 0x3641c7838501f6 0x1241b48aaf0ea2 0x6463bb894f156a) (w 0xb4c15280ed02d9 0x73c02c81e90462 0xffa076c04906d2 0x29f41088ee9077a))) (q (q (w 0xd2c249876f20e6 0x6344a385951482 0x3e40bf87730296 0xda455780c10506) (w 0x1ddc4a78ab50092 0x644076414b827e 0x1ddc557894f156a 0x3a4839418d8296)) (q (w 0x3a61b480f902da 0x55c1a58e6f14ed 0x40413a82811482 0x251c0f281c10452) (w 0x19407480c30172 0x2abc24084970926 0x1ddc4a7804906d2 0x1a0c53c814b027e)))) (q (q (q (w 0x99a074cab5031a 0x300c6d38739020e 0x3632080c6e50f66 0x31544818b4d0496) (w 0x41e53c8a731482 0x28ca007c00f1115 0x212c1cb82c51106 0x254421685750aee)) (q (w 0x6d4180880718ee 0x3a9448c891b037a 0x1b0412581fb18b6 0x10d43b78a7d0422) (w 0x16bc0618947020e 0x2abc4a484b9129e 0x4fc53982010eee 0x29e433e8d3514ea))) (w 0x41e55a818d0d06 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1878070871990951989),(2,229256563482677),(3,92367500042293),(5,120410818961567),(6,136904634491092),(7,1463706165060976644),(8,9150639002940380889145),(9,2089179),(10,1860056470931382327),(11,9445881516148374560937),(12,72846340826361248324288665),(13,113263322398919),(14,981874339568910491),(15,119857237680279),(17,5111746641952148043272453345689659),(18,77378373754329416634458265),(21,4612230984222426636329),(22,136905305702511),(23,4612231016112089333816),(24,12080996517),(25,1121524964774281385),(26,70125113921492577663877273),(27,13423018121),(28,136904970133673),(29,3121499),(30,38387453542908282603651134),(31,1148554809949610153),(32,7158160948402228273300),(33,544971292999589929),(34,1153061707843354811),(35,11953868503918762827842),(37,1116998272919437369),(38,1080992561953177711),(39,16712073328),(40,136903896236219),(41,15385706070337602936885),(43,1842014031989407748),(44,13825851550),(45,1032509096227232651161559851058),(46,3449191),(48,8892389116999288594608),(50,13691617436),(51,77380144655275690619691160),(52,77380144857966262361792681),(53,139650057699387),(54,151403794983923315560005381318577195667009541162095061324414623748),(55,222656339492894),(56,7527145383217088184475),(57,12765570287955625041946),(58,1144028117692047542),(59,1826991),(62,819754098429468729),(63,38388006967749042387083311),(64,23576045938027306682605586),(65,566250962322759599344496967418058132234276),(66,69827377897575),(67,7416352313939464470676),(68,1153061707239088311),(69,140203504623791),(70,140201558532279),(71,13020446739),(75,945878073062303178507988336680),(76,1148550411634589889),(78,77380439915775808794747063),(79,8670884048183659585691),(80,479136183723396651758895032078049887854596),(81,4706088541220902511881684694409369),(82,873787398487720084),(85,37783101322572608655572996),(86,32039412254177979615526942),(88,5213153742139295092640780224110728),(89,1630372891680661578),(90,10182981046451145187346),(91,596757225156414555084433989785),(92,959373384130699413),(93,959373384130732181),(94,108208159068432950658654246),(95,14631469139),(98,131955422773452),(99,594275298788421643018084974648),(103,11437373174605322559519),(104,819750801170038951),(105,10256777031044749778965),(106,108208011521562439939194918),(107,60755643707602818621972628),(109,623992510446646178358049292347),(110,89620802109591),(111,954869236425367636),(112,77078319276467674605420734),(113,100066498166935),(115,115757045584086491657052185),(116,887309743248318550),(117,14966964382),(118,574468560944726295839132319897),(119,927844889882189994),(120,140754602803358),(121,16107044959),(126,1049465171914481850),(128,151404599881235030769198111991806663833254538265028754042201063428),(129,4612194984016065724476),(131,824251650541559894),(136,427412432859333708665878816354712972050436),(137,628944875251164951908651024554),(138,208922913775708),(139,9408686257138436456600),(140,9445818464107142906029),(142,873801142920011931),(143,9187550532425754198174),(145,986394983572717723),(146,5111692164729929484559129466503221),(147,1148547663124029642),(149,4868370111248057582948256797089966),(152,36267367550848847772746870389987736727366463242244),(153,93546427826571144408896362869977702020325166515896324),(154,1039908021006723185111680327684),(156,8892235973167320187033),(157,136904902926505),(158,614074481177551579073395228692),(159,986388935050469462),(160,623979814954598743880248295510),(162,1121528264315969647),(163,140203236221103),(165,824251651078430806),(166,7018520887577743580537522093613122),(167,37783101241484724075405353),(169,14966964375),(172,72846340826355751168843929),(173,12986931216839401267231),(174,115465402853033813606006815),(175,136904701305001),(179,572025879535648859),(180,633902378322679176034596118711),(182,7084378472408079827080),(184,8560293663431403446408),(186,12214591542),(190,77682892686577302802784439),(195,623993415739049336377846349980),(198,1044935730206285910),(199,9445854489053589151897),(202,38388006967741344731799556),(203,6247507095281864018591558796746802),(204,1153061708514525415),(206,1873567270283255867),(207,1153061708313198823),(208,1148554810352271591),(209,126034132481866612198375459),(211,1144052859925217366),(213,1463711663290286084),(216,138553096568925),(219,179775386009630),(220,23576857594774246886965252),(223,1116992775226982457),(225,127244054709397895025958953),(226,475425196851623680152498323542),(227,76169411041232688092758165),(228,981890834189705397),(229,70126220802706440843501704),(230,1148524020133912745),(233,9408893422719886155930),(234,23576045938032805247467550),(238,77380661411835774760394872),(239,10847144907794660253730),(240,4612100382032457539620),(247,14020088505352482988091),(248,9445818460808339390639),(251,819750800968704162),(252,1035923583082487970),(253,563012082741239844),(254,14228111443),(255,1035927981531652258),(257,208922913775707),(258,2576101250941131395784070798860322),(259,1144019870952112191),(261,1116998264529788969),(262,127558852796623),(263,131953275003048),(264,138553095594070),(265,93096438654719702080118825),(268,973128469260990032959909281796),(269,633902378322652154436764827831),(270,1049443179064270998),(271,4686035995259289739323),(272,9445881514501993226463),(273,572017632728301606),(274,6973441285741746045020),(275,16711893082),(277,14462819373070820950046),(278,8560068465856640999560),(283,4612172440176251281444),(284,1058472919515340958),(285,13355929156956256428111),(286,1148554810150625467),(287,855777396077862965),(289,8560329690579020873890),(290,3800398610091699773481),(291,16710811732),(292,37782363308660934341541892),(293,208915598811227),(295,1116994974384062515),(296,76171477274690487620960292),(301,9445881512852389888186),(302,2576175538527306755662191945752617),(304,70729244807920410675757141),(305,5111783786803968274148802020753500),(307,1459212463790161989),(308,12885680192),(309,4612194985665668800585),(310,8560118007651766681736),(311,210015244501039),(312,940872817863847750213086461956),(315,1747438439814627332),(316,1769956437951479812),(317,51176981748309780735544665969199874052),(318,7416415369282519818393),(319,102266795900979),(323,1783467236833591300),(324,1085498367583838409),(326,9408924974310187720897),(327,563016480250667061),(328,115463336817676664395079716),(329,1071985916011389090),(330,1342104577746755623),(334,1612345298024710191),(335,132507192058014),(336,1823999633479925764),(337,4612100385330925314089),(339,1085496718316200105),(341,8744815164409612288203),(346,927847638929727662),(349,13577312605488510672943),(350,131407411994782),(351,3434429106416450869539447017735310893088129028),(352,17047691390),(354,11215908654132681343016),(355,11216124826914795126824),(356,11216124835161333678124),(357,11216124835161333661736),(358,869298094726267039),(359,1878057675569782834),(360,37782916783066031587999818),(362,4612172458870298001482),(363,4686036005155095937084),(366,76170148920004485466980501),(368,864788446912544936),(369,918840439607877786),(370,1153058409308299448),(371,37782326334113491792052244),(377,1805985234970443780),(378,140201558532283),(379,9371999958215322099796),(380,9371999958214516793416),(381,1603350193397997645),(391,213860246470686),(394,14094370921041806483550),(396,210564866203708),(401,11806208975238511108125),(402,13422477397),(405,1058448729051619482),(406,869297544702009494),(413,8032626518523525427445013003173920),(414,7822284278447064383545),(415,8781708644858772078762),(416,115158818430453404587253854),(417,2843658104328075694304606800384642101419614240),(418,1523770),(424,217708537167902),(425,864790095777169465),(426,1135035760232996921),(427,72846488539946319787458718),(429,1148550411634352315),(432,13578415989046484197455),(439,128655813484653),(440,3984938117768413618217),(441,53174312725014208473401163096372215840),(442,1153058409375244457),(443,470966416113736319603704212603372017197074),(445,215509513912350),(449,132507192090782),(450,7010586999661312336025),(451,1085494516138827945),(453,139650460450984),(454,25502392397),(457,139654688211003),(458,8523323608043005337753),(459,1751936541212688388),(460,16040845470),(462,127558852403371),(465,8458235278461229534261077261115474),(466,12080373812),(471,1153061707306221726),(472,1787965338231652356),(474,1769950939722170372),(475,128651249950806),(476,1148554809949536449),(477,10441303043316683784196),(479,9445818463007429484711),(485,569512871446643150714812645448),(490,1878137942200246325),(491,421968579764885573702909716409178833223698),(493,981901275522916436),(494,1638485),(495,569519822696309952988145057944),(496,140203773485214),(497,34155142983842989261160452),(498,4612194985665601691721),(502,563012080190791721),(504,4612231004564197171256),(508,16711991515),(509,1148554807130644633),(510,216060678782980),(512,37783101291020471216021545),(515,68726657818669),(516,255041944849009797557095907332),(517,122106156644342787438133278),(522,113262651236535),(525,5111707026057502199687313281761336),(527,1794174),(530,623991300118846993628696289366),(534,1787979085415464964),(536,623994323835348579803558756417),(537,111228554966928626138578985),(540,68623971425746554798507030023783464990),(544,13208440770560141221967),(546,9408920470160737034395),(547,34156213174254879254175785),(548,594249001847615632919595925564),(549,8458074322377180927585273235472421),(550,52178243255081260602010120081843200026),(551,1153058409375342745),(553,1751948089373245444),(554,1720444884227907663),(555,9445881512852389839031),(557,9408924972660920230081),(559,23576414949485369715179550),(561,1720444882751332383),(562,596759038729724008855957414057),(566,1039908021006678172205150806020),(567,1603335347977494563),(569,7416460405278793474198),(570,12027736557651680100423),(571,16643981407),(572,105563317526592),(573,119860593516741),(575,1044962119492493478),(578,14094924830806597451855),(579,484616424981911408774748528937828031356932),(581,83418980980248301673873429),(582,109963377287222),(583,2039860),(584,77380144857966264375173321),(586,136353737015348),(588,9372062987717371166783),(589,37782326356634788933599264),(590,9372081028507381694548),(591,1878069771674017845),(593,136904902926548),(595,1873567271155982423),(596,12027664488512367419458),(597,8892375592454497812616),(602,15704498285),(603,126457663250626),(605,14020660539472852377660),(606,208915598319661),(607,16711901371),(608,16711901242),(611,77078319276470424458231998),(612,102266662355071),(613,9372067506162419269800),(614,1071983718397567145),(617,69822882502625414641688712),(623,1085497268340842666),(628,11990861072357764194370),(630,1071985918897414314),(644,1135019818925662388),(652,114856586921469713494581301),(654,1121528811856863385),(655,1603350194001715241),(662,1657386792527847503),(690,106115154305177),(707,563016477834649641),(715,1860040527677186101),(763,4612100385330925314068),(782,752167665607172152),(792,1715923141249335328),(797,195720317820963),(801,17047683198),(841,227056332455986),(843,208915598811221),(861,14315177848892333588552),(862,136347965653087),(871,117111142907997),(875,139104127639708),(876,3383607),(877,138554573168874),(878,1071985916682657962),(915,114855812059152071080288309),(917,1148554810352263390),(918,954862088324022309),(921,8633932013241286017178),(926,1715933587817988176),(929,10182981076687983411221),(932,1135039062928777302),(936,860288694569083016),(943,8855482103757322895496),(947,235302065684530),(970,1085498367852109997),(971,14228717720),(977,14093884486097931083823),(985,13355951675504417628234),(994,1720444884227596335),(1000,11584848046354197815322),(1009,1053964920901877919),(1011,572015983461122086),(1012,3481897),(1013,3547457),(1015,1153058409979125913),(1018,1607854893543809118),(1022,1720444882952659003),(1024,3416427),(1026,233103042428978),(1027,231453774987314),(1028,210015244394575),(1030,3219733),(1031,3252501),(1034,3252503),(1037,3219739),(1038,14027415752),(1040,3514715),(1041,9187239745015581425812),(1042,1603343596931948585),(1044,486442641329258546),(1046,3186983),(1048,3252519),(1050,13624737991),(1051,1711436584052072507),(1053,3186987),(1055,4612172442925231693850),(1063,3383643),(1066,3449141),(1067,1121528812595126465),(1068,9150449850652828827709),(1071,9445818463007429746864),(1074,3383611),(1075,3416379),(1077,3416411),(1081,4686036004055584063548),(1083,574473698252265855907775398024),(1084,12885499968),(1087,1720444882751332411),(1088,229254751731762),(1090,3219781),(1091,14228717652),(1092,4685914399168258334775),(1095,3252551),(1097,3187019),(1098,3219787),(1104,58033051441885882312204330),(1105,1896085269292834854),(1107,3449173),(1109,3449175),(1115,93095110286464620551430197),(1119,3514721),(1123,11806208975238779543577),(1124,3481957),(1125,37783396267787765082898452),(1129,3481959),(1130,20771418766623103065175181218470658098),(1131,7416419872882147139732),(1133,3481963),(1137,126456052408487),(1138,1135043461243666541),(1139,37782916801080429493280821),(1143,1148547113099509926),(1145,9187383865151929393302),(1146,227055728476210),(1149,1135039062928777301),(1155,130857655943341),(1157,131954818023509),(1163,1387144423317872681),(1174,13423255673),(1177,9298240007917838893258),(1178,1342130966160039973),(1182,1116998272918429749),(1183,37782916629923850497703956),(1185,4612194957624632320041),(1187,16644472884),(1189,1711436583985127484),(1191,2031768),(1192,1914091971288031279),(1193,76171182144862936817508547),(1199,1715925339601297461),(1204,1085496718383702182),(1205,100065759371318),(1210,7859249836836194402440),(1211,16644636824),(1212,1148521271623344298),(1221,7822284278442500808763),(1222,8560194582591139291289),(1223,1720444882952609847),(1227,195720318378052),(1229,1040442578087477443),(1240,11437373172956055117849),(1246,138554169589859),(1306,1896069324696117301),(1365,4612194981814492168239),(1366,855787295844130979),(1367,2031828),(1370,1638521),(1374,3121509),(1380,76168968220261088685293666),(1381,1711436585125814325),(1382,1711436585461358645),(1383,1720444884026351671),(1389,11363640238757300838436),(1391,4612172461069052846130),(1392,15532644931812305838116),(1395,12214509622),(1396,138554573144173),(1399,4685968426419324624922),(1401,9187415407944057520297),(1406,1148557009375576286),(1408,1720444883825385559),(1411,10805797016),(1412,3383659),(1415,1630371791967707210),(1416,1085496718316355754),(1417,1153058407294771353),(1420,1071985917487964323),(1428,4685954936513512489010),(1429,93096438452057718848446517),(1430,4612127417925617803317),(1431,195719982514212),(1433,208915598630972),(1435,24093073464),(1436,3383679),(1437,32644797429120939409686569),(1439,4464364296557258113044),(1443,1153061707239137467),(1444,932356736383549611),(1446,3416445),(1448,1153061708514517182),(1449,11585118260682169860122),(1456,1603350194404778020),(1457,104466155413658),(1460,544992184458739750),(1463,3449209),(1464,75264487572959441022066772),(1465,3416421),(1467,3416373),(1468,113262516822174),(1469,1153061707843354831),(1470,210015244443710),(1471,1148521271623344282),(1473,869297544769233046),(1476,196819494158374),(1477,196819964190790),(1479,3121461),(1480,23891599365),(1482,37782326334113491792052260),(1485,1720444883556876367),(1487,208915598811228),(1488,98959737905157),(1489,1148554810352296158),(1490,1558296054712688666),(1492,210019539738711),(1497,1720444882952658999),(1501,107606351922296704683540516),(1502,1720480623255085166),(1503,1720444882482847799),(1505,1148550411634417830),(1511,869299193969451174),(1515,70126220802705891154796680),(1516,1117025214779031651),(1520,1711436584052072501),(1521,208915598762076),(1522,1071983718397690025),(1523,11806208973589176557600),(1524,42540164232752674546865943332806574248),(1530,130304208838818),(1531,7084405511049885106344),(1532,208915598770261),(1536,1603340847549096009),(1537,13355938164705535516714),(1538,1612358492768493606),(1539,37783101313546716361220144),(1540,1657386792662171721),(1544,210015244632151),(1546,1720444884228071511),(1549,210563725279268),(1550,195720250826797),(1552,140754602934383),(1553,1720444884228071518),(1554,13577312605488510672937),(1557,11363464596172608708628),(1558,14020381282763132608604),(1559,1860040527677153333),(1562,3449143),(1565,1603340847884443689),(1568,11363487116369903132708),(1570,9187383869000824176793),(1571,1896069325300359218),(1572,563016481123303480),(1573,209465488818270),(1574,4686036005156035477596),(1580,127558852665547),(1581,563016481458847800),(1582,4612194985665668808784),(1583,1053937981860438183),(1586,37783101322572609528234026),(1587,1121523313560445097),(1590,1711436585461702748),(1594,1720444884026400827),(1595,3481969),(1597,1071984270166532259),(1598,208915598770267),(1599,129758144053359),(1603,3449189),(1604,1153061708111864030),(1608,11363464597822077575204),(1612,15705358435),(1619,2031797),(1622,544968543952085028),(1623,1720444882482815007),(1624,1040435979809480854),(1626,1040437629546848425),(1628,1040435979876753577),(1629,14228717655),(1633,37783101322573157069447209),(1636,1080980467190964308),(1637,9445602264933326102577),(1638,12986931216839401283609),(1639,122609439637699),(1640,1085498367583789254),(1641,1058450378654703779),(1642,1720444883825385566),(1647,1736856),(1648,8892402629444485013660),(1651,11437233557518980358191),(1652,3252549),(1654,1711436585461702747),(1656,4686036006805235810396),(1657,136905372475561),(1659,119860995530845),(1663,210015244214303),(1664,210015244181535),(1665,11437481256048577101871),(1667,208915598319645),(1668,1067481766225600674),(1670,132507057873052),(1672,11437553315291949621270),(1677,11275280424),(1678,1071985916682657955),(1679,1044957722989633672),(1680,1117012562744901725),(1682,11437260581316170539046),(1683,17047437407),(1687,864790095776915513),(1690,15435849814),(1691,126458065084500),(1692,14630469717),(1699,138554371817629),(1701,1474612),(1708,1878054926186668085),(1714,16913465468),(1716,114912656949447),(1720,38386604799001366425411609),(1723,11806208974138999431207),(1730,1085496715564769455),(1731,1693459025088544889),(1734,14295203926),(1738,9371765743541136859193),(1740,1085496718383702214),(1743,1603340845535633449),(1745,209463542431794),(1748,9150639029325103300719),(1749,1769964133459124247),(1752,93090424349583742737989661),(1755,12885598272),(1761,136355146301539),(1766,102266125508775),(1767,98966247743540),(1778,1062978720179380399),(1780,130857723322443),(1793,945890769034245210116815806546),(1801,1153061708312879263),(1808,1148550411634155686),(1810,1711436583582261301),(1813,1148550412104114359),(1820,1080969476504428716),(1828,1085498367583641769),(1832,1153061708111863998),(1833,1153058409979240617),(1837,1040437629345521833),(1847,544997684500004920),(1850,23891640325),(1855,132506654728361),(1856,15532464787827211018276),(1858,112162871140533),(1860,1630365194897940554),(1861,77380144857966264442167465),(1863,107605761446326966176481300),(1864,6789221562228831101064),(1865,14093884491595489140783),(1868,563009333962121289),(1875,14462751801482010001480),(1877,195721459228708),(1882,1720444884227645487),(1884,563009331411722281),(1885,855786744746107034),(1886,130857655943277),(1889,1720444882751332407),(1890,70124486750212318741995656),(1896,210015244263455),(1897,1720571878760570927),(1898,1148524020133863590),(1900,11437233557519181594646),(1903,1148550412104114363),(1904,1148550411902787771),(1908,855785096552456355),(1909,1071986469458370723),(1910,11437553318590417379366),(1912,210015244574799),(1916,122060488286283),(1917,1148520721666203814),(1918,11363757335096324431908),(1919,11437553315291949621286),(1921,9150409311109021220904),(1922,100063880609846),(1928,1044948926493917320),(1932,131405465313438),(1937,9372081032906099441784),(1938,8560244123836442230920),(1942,16913473660),(1943,2039932),(1947,1076482920313839767),(1948,130857655943211),(1950,9298023808193998979221),(1951,1071985916682657967),(1962,195720318345284),(1967,1080962875004919860),(1972,4612172461069388365874),(1976,102266796671027),(1979,1878069771338522683),(1987,4686036005156035239995),(1991,10404224894390134603803),(1992,864788446912536744),(1993,122607896027295),(1996,873787398823288983),(1997,1873567271356948535),(2000,1153061708514443471),(2011,1148544913472209071),(2014,119860459299015),(2021,4685968447312394436646),(2027,103915929772194),(2030,8781695141206715383966),(2035,869297544769233062),(2037,563010433741979690),(2038,112163139592379),(2040,1148544913472151727),(2041,1148544911525994665),(2043,1148548761762881719),(2047,594281343638898662748470952072),(2053,70126220802706441380372646),(2054,869298094726373530),(2066,5030517960476306921193488325591202),(2069,1148547113099706558),(2076,544996034964029478),(2080,102815747006615),(2093,4612172441275964235802),(2094,918840439406518426),(2096,810731503931039785),(2097,11585118262331840045098),(2105,873798943896707223),(2106,1711499815500619836),(2124,9372062984418702459000),(2128,2031816),(2148,864793395117137981),(2156,138551887888505),(2175,16644743220),(2201,13577366650333441122352),(2205,14020390289414376366172),(2209,1736904),(2219,181),(2220,1058450378587398298),(2222,15385080012813586153514),(2227,127008559980710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2345425 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1644ba84ad20e5 0x10640e6851b1dd2 0x16543b781a70c06 0x2abc08380f902da) (w 0x1ddc4a7804906d2 0x19f4341814b027e 0x3a60748ab5031a 0x1bb437781b70951)) (q (w 0x119c1a5903916d2 0x30c05c8a41128e 0x3e40e881e50316 0x1d4406c838501f6) (w 0x29e453a80e902aa 0x1240c686830cfa 0x1ddc4a78aaf06d2 0x3632061cab50972))) (q (q (w 0x316c53e40e987da 0x41e4f3834f0ede 0x1cfc3e5840d1995 0x1b040098a2f0f16) (w 0x29e453e82111286 0x31dc083862f0ede 0x1de44818909169a 0x30c4f38aaf069e)) (q (w 0x1ddc4a7836514f2 0x41e3bb8aaf21fe 0x29e408380e91481 0x30c3b9894713ce) (w 0x1c9a074c777155e 0x2b6c053864f0902 0x7e2083c3bd0622 0x361468e80590512)))) (q (q (q (w 0x15942068fe70706 0x29dc0838a4106ca 0x2dcc5a68b770a3e 0x6ec2c38903145e) (w 0xd3c3b78a7d0ef2 0x1dcc4a380e913ce 0x2abc4a78ab50186 0x5cc07d40c38eee)) (q (w 0x6ec59f40e982d6 0x12c425540fb93ce 0x3d40b580a4820f 0x12408380591f32) (w 0x3d60f581e70cfa 0x12d41f9828f10e5 0x25a453e83bd14fe 0x2dc3b78a411c42))) (q (q (w 0x12450c810701ea 0x54a09fc6830926 0xfa407080871a3e 0x110c21e8a7f02fe) (w 0x290415b83bd026a 0x25243bb8139006a 0x29f434180490672 0x238c63f9038806b)) (q (w 0x29f425a803503a2 0x24343f58b6f0ede 0x286419c8a750ef2 0x20541a840878d62) (w 0x340c29c816501a6 0x197481c831d1db2 0x1b6448488d305d2 0x38619c87791202))))) (q (q (q (q (w 0x3d5432781ad010d 0x34d43bc890316e6 0x286419c813f14ea 0x2c11c40878902) (w 0x28bc7aa8a7314ea 0x29f424f86c10496 0x240c5b98b4d0ede 0x29e4737877914ee)) (q (w 0xce42408593010e 0xa3c16b400b9432 0x19ac1de8a7f0dc6 0x2dc07a8a411c42) (w 0x3c44257851b018a 0x12433e898d09b2 0xd2043c5950bca 0x840e886e30526))) (q (q (w 0x128425b8b691716 0xbf4341898d1e22 0x24244698b6f0092 0x2f8c53b890d0fd6) (w 0x29d43bc8903169a 0x16542f28a7d010e 0x107c53940358672 0x31653c87490496)) (q (w 0x1de44818b4d006a 0xd653e8339010e 0x62043c0c514f9 0xc340d680870d06) (w 0x240c5208b4d16ee 0x6653e87791196 0x1b8c2b0802f14f1 0x79c116866b00ca)))) (q (q (q (w 0x136425785530172 0x30400c867d131a 0x1dbc53e8035014e 0xba419c80490016) (w 0x1b3c62d400b9432 0x663608d9f0902 0xe3416482a11099 0x74453f82090522)) (q (w 0x252433a896908b6 0x382017ca791482 0xd653a8d3503ae 0xef400c802f14ed) (w 0x4dc053851f0056 0x2d345b981bb195a 0x2ce448487e91206 0x3ec01a87791202))) (q (q (w 0xba419c800b13ce 0x43fc6c680e51432 0x253c5578ab50186 0x1c2c354400b8eee) (w 0x35a00cc1ff11c6 0x158426c402b86f2 0x624071402f8d06 0xd602488d701f2)) (q (w 0x402a005c5a90015 0xaa05cc36303da 0x30244f1402b8182 0x107401240c18866) (w 0x30e25f8d26804b 0x1eb4213871301e1 0x111c4f340c58f62 0x1ad41358a530d0a)))))) (q (q (q (q (q (w 0x1c4c38e80f314ee 0x109c3718a1901e2 0x29d43d887ad0112 0x89c3048607008a) (w 0x51466140458026 0x279c21886c10436 0xd143c286790d0a 0x1b0439e81ee81af)) (q (w 0x35c52985591842 0x17a4304860701e6 0x1141a28013044e 0x1dcc53140d784d2) (w 0x294c1db80db1d32 0x19fc3408ba314ea 0x1141a280d70ce6 0x181c00982270c12))) (q (q (w 0xfe2022c2690f0a 0x35e0228d270ce6 0x279c52982c3180d 0xd1407e867b0cf2) (w 0x349c13486070186 0x1b0407982c10c22 0x11602280d701e6 0x18241608013044d)) (q (w 0x1b0407940c38c22 0x36e0618a7681af 0x183c4a480ab048d 0x36c11380f30186) (w 0x1eb421380f10e3a 0x181c6938c210f62 0x18d409940ab897e 0xdd41d2905b0b8a)))) (q (q (q (w 0xfa4212817504fe 0x4c3d8821b044e 0x35c02287850c0e 0x9a40558345075a) (w 0x30c53a894901e6 0x30c3c281a701b6 0x38e01c84c881c3 0x2ac00982c10eda)) (q (w 0x349a078c0e101b6 0x36c07080f11912 0x171c22440e18c0e 0x5d41d68637107e) (w 0x181c3d88b7b011a 0x2ac1a280d704d2 0x89c0708691005a 0x3e1c13440f18026))) (q (q (w 0xb4055834501ae 0x3d616080e10d22 0x29d207cc0c313cd 0x18b41a140fb8186) (w 0x1ec42df85c3024a 0x13c224876b091e 0x3c411380fb0c7a 0x1a4401680f50026)) (q (w 0x2ac1a283ad01c2 0x9a43c2860701ae 0x3e8404687b08157 0x12d464c8f6881af) (w 0x1dac39580bf19ee 0xe247b880e18d22 0x2ac69380d70eda 0x3141a240d78c0e))))) (q (q (q (q (w 0x2ac3038d2701ae 0x35c348813a81af 0x123c17580e081af 0xe9425a8eb881c3) (w 0x3e434882690eda 0x1db41d240d781ae 0x21743588f7681e3 0x7446e68eff09be)) (q (w 0xfe41c489690232 0x5d43b683a50666 0x2e8c1608d27008a 0x2ac30380d701b6) (w 0xa9c1fc404584d2 0x2e8c693876d00d6 0x16c49240f58c0e 0x11417886e3177a))) (q (q (w 0xe241f780f502ea 0x2e8c69382c104d2 0x35c06d80ab0c0e 0x36c5d18d270982) (w 0x11630380ab01ae 0x1dac00682a70275 0x4c02287850f9e 0x1db400383a480b7)) (q (w 0x4c16084bf068a 0x4c1c9400780b6 0x4ea02dc4bf068a 0x217477681d112d2) (w 0xfe43b683a507aa 0x1c0ba805b0d02 0x1f3c16084bf068a 0x11413487850026)))) (q (q (q (w 0x16fc31b88d4800f 0x349c3de802d044e 0x3a2406d8045000e 0x146448d88db05d2) (w 0x13c1d286b5077a 0x36c3de802d04d2 0x349c0af8175007e 0x16e3b68045000e)) (q (w 0x11a41da82ef11e9 0x3ec0ea865c8157 0xdec21680ab146a 0x14b40da860f06a2) (w 0x31dc7aa8b611722 0x244c5558c8700ba 0x2b341de89191236 0x1db402783a50d82))) (q (q (w 0x349c3de82690c6a 0x8040038227008a 0x7a02dc05b01f6 0xfb407840ab8286) (w 0x3e402287bd01e6 0x1c693826900b6 0x2cc77c8788800f 0x230c4648b091236)) (q (w 0x3e43b683a5104a 0x349c30380db0276 0x11607986c10f32 0x1443b680e30019) (w 0x181c1dc82c11a4e 0x11406bc76b000e 0x3140708344808b 0x181c06b80db0f92))))))) (q (q (q (q (q (q (w 0x3161608013000e 0x3143cc84a31a4d 0xe92062c76b01ae 0x31b448981fd0b2e) (w 0x4c31b876b19ee 0xd1406b80db01e6 0x11416087bf168e 0x1db40038607018a)) (q (w 0x127c47680c0808b 0x276c66189fa8183 0x19cc0cc40c18182 0xaa406840c58f7a) (w 0x12c4257833f01a3 0x4c38b866b0cd2 0x202418786ba81b7 0x38e0af800c81c3))) (q (q (w 0x3c6231826f06f5 0x3cda079c11d0741 0x2247f38b830a9e 0x3d611e87bf06ce) (w 0x36a07cc57b19bd 0x544e640db807e 0x2f842d8896b1226 0x5616085f11b6e)) (q (w 0x2494022898f15cd 0x123c160857b00a6 0xc408940fb868a 0xc643b8fd717ea) (w 0x249425b80750745 0x8418a82551e4a 0xc62b4857b0062 0x12401883410229)))) (q (q (q (w 0x1a142f8801506fe 0x89c306848f05fa 0xb042bd80fb00a2 0xc467988fa8063) (w 0x98a018c2c10f0a 0x1d62f8857b0f0a 0x89c3068cf30072 0xb042bd80fb00a2)) (q (w 0xd41f340fd8062 0x380c5b1873305ba 0x2ce442780e90ea2 0x454083891300b2) (w 0x2c4c01c87cf1cfe 0x3f400a837f0092 0x14411385690062 0x1a1424782fd01f6))) (q (q (w 0xb043c2857b0be2 0x1db42cf8140802b 0x5416087850be2 0xc42bd88568063) (w 0x3c6411282cc806b 0x19b40d486e30e32 0x13a07dc2430cd2 0x89c4928b4d0496)) (q (w 0xd43b684c900a2 0x3f62bd82c1002a 0x19ac19f825303ed 0x3f43ce83150dc6) (w 0x14407d84b1095e 0xd403a876d0992 0xb042bd85f1008a 0x560188679002a))))) (q (q (q (q (w 0x13c042894d0329 0x15ec00682270c1a 0x15ec00a88570582 0xef424740158062) (w 0x2d343c685ad147a 0x28f2018c5f1124a 0xb042d68a151d86 0x206c1bd40358062)) (q (w 0x2df41924075821e 0xd469c8051040e 0x54160857b0062 0xd62bd84ca8063) (w 0x3401a80390275 0x45201ac76d0af6 0x65207dc02d1896 0x183448585ad1282))) (q (q (w 0x6a435540fd8582 0x1d541df881d03ee 0x1ac401c870512d2 0x1f243398789022a) (w 0x7dc58c838a820f 0x1a9c3698d6903e2 0xe43828d9912d2 0x4c2087c7c90ce6)) (q (w 0x1a541a888071742 0x1e8413784390a6a 0x1234680898f02ce 0x172426d810f096a) (w 0x24644898b39109e 0x1db407e8731020e 0xc400a85f10caa 0xd4113860d0ad2)))) (q (q (q (w 0x16b417c40fd8582 0x201c174848e820f 0x15a42d68a570c6a 0x1e2426d8ebc821f) (w 0x43c45989190b92 0x1b8c2b485f1020e 0x41e160860d0f3a 0x201c44482e9078d)) (q (w 0x295c150863510e2 0x4bc13985ad1282 0x1e342e485cb0a0a 0x24945a6886b0f12) (w 0x10d42f88107124e 0x1234160860d0ad2 0xc401a822701fa 0x4b40864015802a))) (q (q (w 0x2e7c02740318126 0xd62f88925169a 0x89a07ec697009d 0x41e16080511c06) (w 0x24cc22f84350a11 0x9bc0b086e30de2 0x41c07d87a10f3a 0x18342e485cb09b6)) (q (w 0x144113804f0ad2 0xd418b85f10712 0xb043c2857b0eda 0x5407e8913109e) (w 0x1ac0af88fa806b 0xd1416087850eda 0x34e201ac015006a 0x15ec2b4806b01c6)))))) (q (q (q (q (q (w 0x18d421c40fb8eda 0x326411386910c1a 0x33fc47a815f01c6 0xbac3b682c100d6) (w 0x244c07d80e3891e 0x15ec0298e25124a 0xd439880150be2 0x14d422f4053891e)) (q (w 0x9bc2e485cb02c2 0x2ce442787a101f7 0xea44a582d71226 0xc5c21a87c9013a) (w 0xd1402882270ad2 0x58422f40fd8af6 0x1e841378ef10b96 0x41e3068b39109e))) (q (q (w 0x140c177869309cd 0x4a42c5810d08d6 0x206c44a80650062 0x3fc284837b16c6) (w 0x172c70183e90a6a 0x1e8413784630b92 0xb5c4538b39109e 0x2f841de89191226)) (q (w 0x18342b485f10f0a 0x1e8407d879c821f 0x36da07dcb39109e 0x89c30680fd021e) (w 0x123c029834500a2 0xb042bd85f10eda 0x22200ac035002a 0x3d7a01ac7bd02d2)))) (q (q (q (w 0x26fa029cc7d17c2 0x373c1de85b10386 0x17c40298919009e 0xd4c00a8013044e) (w 0x27840dd81fa80a7 0x14c5248a4513f6 0x14e00a8013044e 0x3f652481fb1489)) (q (w 0x1e5c2d687ef0795 0x4c11385690af6 0x337a087c0150f7a 0x43c33f878306da) (w 0xd43de876d0af6 0xf7c3d8410f802a 0xd9c00b83fb00ce 0x543de810f0832))) (q (q (w 0x1ec47c983ae802f 0x10641b387bf00cf 0x86c09584ec821f 0x2cb44508c99046a) (w 0x108c0468429068a 0x89c2b485f107d2 0x123c00b810f0026 0xdac0294113802a)) (q (w 0x54087801706da 0x44c03340538eda 0x3da2089c053002a 0x3f436086350606) (w 0x53207ec3bd148a 0xbec0fd8471090e 0x34d453a89491712 0xc9c0e885ad0b3e))))) (q (q (q (q (w 0x172448c805d190e 0x252c489884f0b96 0x326208ac5690be2 0xd1459690631e72) (w 0x4541f484230f4e 0x219442785c909b6 0x44c07e894b1226 0x17c4247804f00a6)) (q (w 0x11400982270ad2 0x5e00b8015021e 0x450a022c7b50029 0x10ac2bd8053823e) (w 0x5c7f88015002e 0xe52022c015008a 0x540228721011a 0x11600b80f906da))) (q (q (w 0xdb43d287ab00cd 0x3e402287af01fb 0x8341ca410f802a 0xdb400b810f0ef6) (w 0x13a087c04501f2 0x57c33981450182 0x12d4172876d033e 0x1ea41a2845706da)) (q (w 0x3f408784230832 0x5400b80f9008a 0x23cc2cf8022802f 0x109c0b78179068a) (w 0x19a433584b116f2 0x36c00987bf0f4e 0x8e33c81a1009e 0xb94589837d04c1)))) (q (q (q (w 0x684016804f0046 0x543c2867901b6 0x8e1ee876d002e 0x982022c7bd16a1) (w 0x5c06d802d0eda 0xf7433c81a1009e 0x1efc0c740c1802a 0x3ffc333875e81b7)) (q (w 0x5c43da8fb70e42 0x8c060837f0092 0xf7406d86790342 0x8e2bd8cdf002a) (w 0x34d41748da317c1 0x17c42cf8a191402 0x5400982270ad2 0xc92060c0170046))) (q (q (w 0x3042cf8a410a3a 0x257a060c0f9009e 0x286450080871a6a 0x1e1406087310b3e) (w 0x5400982270ad2 0x563b68023002e 0x5e294853518b9 0x7c1d382a918bd)) (q (w 0xca419383cd079e 0x8e1b3840d013a 0x7c8ac832b03f1 0x2741948327079e) (w 0xca043c367081a 0x1d6a019c00d0072 0xc7a01cc6a91f22 0x316400d40918122)))))))) (q (q (q (q (q (q (q (w 0x38402a82c68037 0x1bc6668443109a 0x16dc59c88bf0fd6 0x247c38086ff07ee) (w 0xb5c24d8913123a 0xf6c0c2834917c2 0x299c4e5808519ee 0xef400a876b0066)) (q (w 0xbbc08640558402 0x10b42e5803105ce 0xef407883511036 0x213c3d083f704de) (w 0x282060cbe11226 0xc242e680b50366 0x24176810d0616 0xfdc13783bd0182))) (q (q (w 0x213c48c88550f42 0x2f8448e88bf1226 0x26078880d1036 0x2863f18ebb065d) (w 0x138440386450221 0x1724084810b09c6 0x244c432884f0b96 0x138c08040b59232)) (q (w 0x30206dc7b30476 0x172416b812d0a6a 0xc443b282ed0b96 0x2e3c1de8b9503c2) (w 0x5478240c197c2 0x3e63b58777142e 0x18d45c4829d03a9 0x406037840a81fb)))) (q (q (q (w 0x282086c0151e59 0x1c4c1cc815302ee 0x2c54340a18846 0x4b403a410f844e) (w 0x1f4414c81630126 0x2154433830b0722 0xeac175887d10f6 0x446055839e80eb)) (q (w 0x1e2a089c63b03bd 0x9f208ac64d060e 0x3b601580ed0316 0xad208cc6cb04f1) (w 0x2d240384125881e 0x93404f805909d6 0xd941ca407184a6 0x2ae05583a6813f))) (q (q (w 0x50c00e40ef81de 0x4a617783b0803b 0x2072048c0950121 0xb8401c87570cea) (w 0xa9c6f287950d4e 0x4ae13c8ea6812b 0x2a9a097c6e90575 0xa418841318582)) (q (w 0xfdc21f4027804e 0x5479741338302 0x450c2a08af2826b 0x1b8c2508ff702a6) (w 0x3bec0e8865b0cba 0x108c1948c6714ce 0x18d47aa848106d6 0x1b042118c6714ce))))) (q (q (q (q (w 0x127209bcf2d002a 0x321c02e813702be 0x1440d887891232 0x3cb400a8a6b0d82) (w 0x52416e88d6826f 0x1e8470183e907ce 0x213c05f88870f2a 0x244c37182f71672)) (q (w 0xef45f0805505ae 0x43c1b5876d091e 0xb041ed81b1147e 0x5406f8137006a) (w 0x4dc1c380511e5a 0xed202ac76906d6 0x3c408284e3035e 0x242e585c90182))) (q (q (w 0xb5c59c884f0df6 0x2f841de83471226 0x11401a400999e2 0x5424e40458846) (w 0x21c01140c19e5a 0x14407a849d0f92 0x1da4796801500aa 0xbb469383768047)) (q (w 0x3a04615876505de 0x213c1a38b95006a 0x244c36586cd10aa 0x29ac5f08eb91232) (w 0x28fc1de83ed0362 0x144087848f0046 0x3cb400a872d13ca 0x8e3b680550ed2)))) (q (q (q (w 0x244c59c84630871 0x43c0d88be10012 0xe2405f83db128a 0x1444f283ed0caa) (w 0x11479682c1002a 0x279424783ed14d6 0x1543b48f2d002a 0x1f2404e40098046)) (q (w 0x92c3c68a6b0752 0xe240d880fb1226 0xf6c05f810f062e 0x2451f80f50582) (w 0x1443b48f2d002a 0x8e3fa851e8013 0xd60d480ab1559 0x123a004c76b0011))) (q (q (w 0x2ecc4928b4d17c2 0x2407c82c107b6 0x11651f80510362 0x172404983bb0061) (w 0x213c067819b0b96 0x244c5ca8c35100e 0xef419985f71232 0x1db44ff82e917c2)) (q (w 0xe2405f80d714c6 0x43c0d8800901f2 0x1dac51f894500a2 0xc63b48f2d002a) (w 0x494208871900a5 0x14e3b58031081e 0x15635884db05a1 0x1b8c3828cc902cd)))))) (q (q (q (q (q (w 0x24e38b823c810f 0x1dec3bf867317d1 0x8fc12980d10cd6 0x1cb45ca83a900a6) (w 0xba406f89e5066a 0x21c0d8876d13fe 0x299c01880930582 0x43c3b48f2d002a)) (q (w 0x2407c876b00a2 0x9ec2db804680a7 0x9dc02b83971116 0x2204597838d0aee) (w 0x2dcc5a68b77059e 0x9741e283c30106 0x10045358ee10582 0x27fc39682e9066a))) (q (q (w 0x2794029876d0c6a 0x2514018843501be 0xe243b48f2d002a 0x144087800901f2) (w 0xdbc79740318ed6 0x29a44ff863706e2 0x2fc06f89e50062 0x1db400480f900a2)) (q (w 0x1163c2804500a7 0x69433381d3023d 0x124622823309ae 0x16ac07f89cb06fe) (w 0x298c00381470b96 0x309415b89e5017e 0x31dc42786792266 0x246c4898a510aa6)))) (q (q (q (w 0x1ad4676826b18ba 0x6c4062802d14d6 0x1440878785008a 0x14c51f803114d2) (w 0x1e3b581351e5e 0x1db40d888e713fd 0x14405f800901f2 0x1dac0038c991e5a)) (q (w 0x1da40188f2d096a 0x11b46084007826a 0x1c1c54009924e 0x17a405a878e805b) (w 0xc617883ad0d6a 0x1c1a2898b0835 0xcf2022cf2d002a 0x1167968045002a))) (q (q (w 0x22da028c013021d 0x5400383450fde 0x14e3de87691e5a 0x272c1a48e53032d) (w 0x4c43de8053008a 0x43c48c8855043e 0x6c451f883705d6 0xd143bb89ff001a)) (q (w 0x3cb400a876d000e 0xb2022c76b0ed2 0x140ce402d8eda 0x249402d87fc80a7) (w 0x1dac4ff8a3f000a 0x5400383450eda 0x1ac16087691e5a 0x31400383450eda))))) (q (q (q (q (w 0xfbc6b84045808a 0x3cb400a8b7080b7 0x114003815f0ed2 0x1da45668f2c8107) (w 0x28fc69b88071232 0x3405f804f026a 0x1dac24782eb0106 0x20e0228007068a)) (q (w 0x29ac4ff814f13c9 0x1143b680150bd2 0x3e4003834507d6 0x1d463a40878106) (w 0x540438a3e80eb 0x3cbc0168013021e 0x29c411802d8ed6 0x3dc468880c90616))) (q (q (w 0x5fc42a8c350eda 0x2efc49587eb17ce 0xccc00383450756 0x21e04180f9091e) (w 0xafc2b886391ab1 0xc8c0438cdf0af6 0x2efc492892b0fd6 0xc2c048802700b6)) (q (w 0xfac61a876d1ee2 0x1c1a283ab10aa 0x123c04180f90666 0x2f9c0bf80f680b7) (w 0x714495837f0fd6 0xc2c053802d131e 0x344406483ab10aa 0x1c7b88c35068a)))) (q (q (q (w 0x3e424783330eda 0x36aa043c05b0106 0x298c57788131b62 0x3943b583d701a6) (w 0x215418580911a22 0xccc3b68f710756 0xd141f58c35091e 0x16c04180f9000e)) (q (w 0x21c30a86130c1a 0x231c07380748123 0x18343098091139a 0xeac1f5805b010e) (w 0x3e41998007068a 0x43a02dc48f0106 0x249c43f876b0066 0x1c1a2802d00b6))) (q (q (w 0x24645998f2e8067 0x4c087848f0756 0xd143bb80330262 0xc4797405b800e) (w 0x9c022804f13a2 0x26c406183ab10aa 0x30d4009810f0ade 0xfac247833300b6)) (q (w 0x1c1a2808301f2 0xcc098802d007e 0x12465d40278eee 0x1dac64881ad045e) (w 0xb433d802706fe 0x34940e888550756 0x123c199805b186a 0xd1404180f907d6))))))) (q (q (q (q (q (q (w 0x1dac69b4027800e 0x1c7b8859f100e 0x43c2b780830eda 0x1ddc01981310026) (w 0x91a013c02700b6 0x9c3b48f2d002a 0x28fa018c879004f 0x2c4c3b587b7021a)) (q (w 0xb40138031147a 0x24940028f2e805b 0xd1401682c1177e 0x27ec04180f9000e) (w 0x11e40138a410eda 0x123a013c0271482 0xd145df8925000a 0x5453182c1000e))) (q (q (w 0x3e43b48f2d0ed6 0x24945d48bce805b 0x27fc035800503da 0x298c1608007068a) (w 0x9c3b48f2d002a 0x38c48940318eda 0xecc39889250f1a 0x123c79680c1000a)) (q (w 0x3405f87690362 0x1c1a2802d0062 0x113c013400d8ed6 0xc600a80c6805b) (w 0x9c3df802d19bd 0x1c0188f2c805b 0x5419a89e4800f 0x1da42478f2f000e)))) (q (q (q (w 0xb433f86850eda 0x19a003c76b001a 0x3e41b380158832 0x9c00687bf000e) (w 0x1dac09a8a50800f 0x12e48a14007800e 0x162003c76b000e 0x1f4c728400d8e2a)) (q (w 0x1c2634027800e 0x1aa403886a6805b 0xcbc198861c8063 0x1c3718aa50652) (w 0xe7c00e83a68067 0x2a4c59b80bc803b 0x74478c83310e42 0x2a94211832f0652))) (q (q (w 0x7201fc0070dc6 0x17c00f4045a082 0x1d6200fc73304b2 0x1c557404f8a82) (w 0x196c1018a9280b7 0x240c4848b4d11a6 0x1d6202fcc990ef2 0x147a033c35b17ee)) (q (w 0x282c6768075957a 0x1c5528a9913e2 0xa5c11d81008107 0x61448d849b11b6) (w 0x34844ea878b1fd6 0x2a644728a911496 0x4c0878799154a 0xcc5494087800e))))) (q (q (q (q (w 0x1de442c80868067 0x12d463e891916de 0x1c4c02c81550066 0x4c0878ff70dc6) (w 0x7b41988389062e 0xca41b4835d065e 0x21e003832d0846 0x2466a38d09030d)) (q (w 0x1f8c050804f01d5 0x24410a821d010e 0xd74196832f03ca 0x442027c4230652) (w 0x3fda00fc733003e 0xcbc158808780ee 0x1de406a40918846 0x24e003805d16de))) (q (q (w 0x40e411a869b1519 0x41d41d4885912f2 0xfc04988d91232 0x2ba4222802d0dc6) (w 0x7e4196804f06ba 0xcc419781d10e66 0x24464c84230652 0x6ec128403f800e)) (q (w 0x17c69089f11416 0x5dc7fb86e30066 0xe9c00e83a90626 0xfc0d48aad03ca) (w 0xcbc0e88013021e 0x1c21183290662 0x29ec4278072803b 0x3fdc63e86071226)))) (q (q (q (w 0x4c087870d1a42 0x7240164033800e 0x43c3f180830732 0xcc54f81ed0026) (w 0x1ccc07f8aa511ca 0x108c19781f51962 0x1f4a01fc007003a 0x4c08780830392)) (q (w 0xfc0448007153e 0x32c439980ff0066 0x7b44728aa503ea 0x1c211832f003a) (w 0xd48b3401d8016 0x5ec03b80eb003e 0x108c009870d1fee 0xfe0038d648067))) (q (q (w 0x30ea027c715010d 0x2a444f88a0b190e 0x374005891906d2 0x43c7fb817b0406) (w 0xd477d84b50066 0x7401f804f003e 0xce00380130846 0x1c4c02c80d9129d)) (q (w 0x1c00e804f0066 0xd7c18981168067 0xfe00f80351df6 0xcc02784230026) (w 0x17a46244033803a 0x17e33e839c809f 0x1ec07782ad010d 0x1ce009801d0846)))))) (q (q (q (q (q (w 0x4c211801d007e 0x21643718c64807f 0x1de0038a9f005a 0x2a7c03b8ed50105) (w 0xcc0878a991b86 0x7c0228235006a 0x4c211801d00e6 0x43a03bc007007e)) (q (w 0x2ba403b8013009e 0xd477d83310066 0x108c00e8073003e 0x1b8c34d404f8026) (w 0x2f3c481802d1002 0x2a6c4de8ac90ef2 0xcc401f804f154a 0xd40228efb046a))) (q (q (w 0xcc5748073003e 0x1c00e84230026 0x1a0c0248170803b 0x2154109401f86d2) (w 0x2a941d68b331232 0x27c4009810f0f72 0x91424a402d800e 0x292c016825b1522)) (q (w 0x15bc1c487071c56 0x27c4009810f14f6 0x202016c007003e 0x2a4431a859d053a) (w 0x42c0be84a10962 0x17242e584db0212 0x244c455805d109e 0x2ccc293855f1232)))) (q (q (q (w 0x2a940468d21075a 0xb457e87b50f5a 0x29ec23b8aaf0ade 0x1c1c7158a4b062e) (w 0x1c0728013021e 0x1722016c0072142 0x15bc23b8aa51a42 0x1c009810f14f6)) (q (w 0xa3470980ea8067 0xd63e087070132 0xfe58c80551dd5 0x5ec0798f3d0149) (w 0x3f7425787b5023a 0x19d4668814705ea 0x88457e40458512 0x13e36887b90e0e))) (q (q (w 0x1d9c4108de90065 0x15bc3838e2b049e 0x18d4009810f14f6 0x2c52580351522) (w 0x292a02ac007009e 0x154003800b1dc2 0x34841278f6880ab 0x1543588edf000e)) (q (w 0x29ec548856f0c6a 0x292c5528e2b006a 0x1c1c009810f0016 0x282a01ac007009e) (w 0x3da451182e922ae 0x2a9435880131a42 0x297202ac007009e 0x29ec21a85a7008a))))) (q (q (q (q (w 0x7c4a74045800e 0x30ec52e89f1000e 0x282c0228a910b4e 0x1547fb8b7f1d0a) (w 0x11dc01f85cb01fe 0x1b54369870714f6 0x244c4278919190e 0x4c690810f18fa)) (q (w 0x13c55286b1006a 0x10b419d4055800e 0xafc0da81bd030a 0x282c02582a31dfa) (w 0x1d944ac843510b2 0x288c2ba85770ad2 0x15bc53d4073800e 0x1de0038013021e))) (q (q (w 0x11dc01f8ca70089 0x13c55280351a42 0x1c009810f0e0e 0x1dc02a86351522) (w 0xfe00580070daa 0x3da2016c02d146d 0x29ec12786350ade 0x1c5528a911a42)) (q (w 0x2c01640458016 0x13c358803f008a 0x253c0038013021e 0x3734588402d800e) (w 0x96c3a382ab12d2 0x4c36a803f005a 0x361a016c035086a 0x4324599403f925a)))) (q (q (q (w 0xfc4818b4d125a 0x10d4009810f21b2 0x245c24a8a6c807f 0x20dc48c88550b5a) (w 0x28dc6908a5d13e2 0x2f0c710803f154a 0x1c02780350026 0xcc01d8836807f)) (q (w 0x4c5528a371a42 0x33448504045800e 0xfc6e680631f7a 0x49c38386a90026) (w 0x19a201fc007005a 0x85c017401b8036 0x3ef4030851100ce 0x19d466882f508f6))) (q (q (w 0x49c00982891786 0xb401f8de50e0e 0xcc01d878c805f 0xea40058aa51a42) (w 0x19dc47781f716fe 0x4c017801b106a 0x379409384db009e 0x1c1c01f8eeb0062)) (q (w 0x27ca00dc007005a 0x1c5528a390086 0x361c5958a36805f 0x44ec48c885516de) (w 0xbe0038435005e 0x28344fc8d2f07e1 0x1c21a802f1416 0x10b40c1833a805f))))))))) (q (q (q (q (q (q (q (q (w 0x201c0da81bd00e6 0x288c02582e91882 0x282c548863512b2 0x21643c6891910aa) (w 0x2a4201dc007086a 0x3fda01fc0070016 0xda4341804902e2 0xbac01d8a5d068a)) (q (w 0x247c40387eb0b4e 0x18d42b7878d1232 0x29ec42c8a0b1a42 0x1c1c398800b154a) (w 0xd400d803f086a 0x1dcc009810f009e 0x1c4a780070402 0x108c0fc90248077))) (q (q (w 0xbc5118eeb0116 0x27c45058d210546 0x1dcc01d800b154a 0xd421a87070026) (w 0x1c00d802d009e 0xbd448e8c2c8037 0x11469088210062 0x840098aa50066)) (q (w 0x1c35384f509b6 0xd4383801b0016 0x3e3a009c02d009e 0x6e2e485cf02c6) (w 0x4e0038013155d 0x86768826f061d 0x2752016c0071521 0x1c505402f800e)))) (q (q (q (w 0xee0038a6c806b 0x1f4a01fc00714f5 0x1c5524043800e 0x13e0038774808b) (w 0x1f2a02ac0070f99 0x1c54f4061800e 0x19e0038a2280c7 0x292a039c0071531)) (q (w 0x1c4ac4077800e 0x20e00389f08103 0x253a043c00717b1 0x1c4bb4089800e) (w 0x23600386bc8117 0x3c0a048c0070415 0x1c8504093800e 0x27600386428133))) (q (q (w 0x3c8a050c0072131 0x1c49e40a7800e 0x2d600388588157 0x239205ec0070931) (w 0x1c09e40bf800e 0x30e0038dc28183 0x12ea062c00703b9 0x1c23b40c7800e)) (q (w 0x33e00381be8193 0x42025c0070095 0x1c6d44011800e 0x263c0018924800f) (w 0x1141a58a4c8007 0x38e465c40d1941a 0x19f40f684d304da 0xa7c72440d38092))))) (q (q (q (q (w 0x35e68d808281ab 0x4c206cc5b50101 0x95403840df9b2a 0x38e341815880e3) (w 0x2e2072c70f0921 0x105404f40b98cfa 0x2de33e80b6813f 0x2c2073ce750431)) (q (w 0x413d40b188a2 0xa6014806c8003 0x40c132824918b9 0x185477880d91806) (w 0x1fc4758b390f3a 0x20041f28051013a 0x1b942ac873711da 0x13c4087406d8d6a))) (q (q (w 0x27627c810e80ff 0x43a06cc4f7021d 0x46c08740ef8242 0x3d62fe810e81e3) (w 0x43a07bc5f9021d 0x177408740f98246 0x3fe2ed810e81f7 0xc2080c5e1021d)) (q (w 0x1d9400d40319dd6 0x617680008037 0x1cfa04bc0970595 0x15ec02d40298052) (w 0xee3b7803a8207 0x2fe05f81038206 0x2ac0488e490105 0x6040dc4105806a)))) (q (q (q (w 0x159c01f41098306 0x4361a6802e8217 0xba41a2801d00cd 0x44619b802e821f) (w 0x19a08bc403061d 0xd5c051411b8016 0x1a0c16f807b0abe 0x28c38780b680f7)) (q (w 0x4e434182df0562 0x47e06c86a6823b 0xb7c745885f0019 0x2d3408a400d8f82) (w 0x148426c411596e6 0xb6439f86e10aa6 0x34741498233056e 0x2df4371834507d2))) (q (q (w 0x23b4492879d177e 0x18c3588331022a 0x1b6c0228049006a 0x223c23a859c8243) (w 0x2df474983510636 0x22a449284551a02 0x222c5dd41238ec2 0xe346838057060e)) (q (w 0x2d3425e878b17f2 0x1ac4090812316e6 0x21425c80350102 0x1942090c063008a) (w 0x15c183888b008e 0x1e2c1c68d070ae2 0x2dcc5a68881097a 0x324090412395be)))))) (q (q (q (q (q (w 0x486053867d007e 0x48436b802b00b5 0x33c08d800b01be 0x6d4102402b8096) (w 0x307434d80b30f8a 0x1ce46118acf0c9a 0x23b449288c311b6 0x220447a88051052)) (q (w 0x42c01d40b385d2 0x42e2b7803e8077 0x134061803b0165 0x12c090802b0022) (w 0xd4358811b019e 0xae06f800b00c6 0x18d401dc10b1ed1 0x2ce02880c5005a))) (q (q (w 0x23d481586350059 0x3a442b7841d02f6 0x1440248473007e 0xb433e8ec48243) (w 0x136c47a8635120e 0x14401f80330ade 0x11640c583e1109e 0x2cc12589130092)) (q (w 0xba402280510bd2 0x92c4898121006a 0xba403186b1008a 0xac028811b006a) (w 0x2c198804b019e 0x2ce3b7805a8057 0x40c36d402b8056 0xae04c802b0016)))) (q (q (q (w 0x24cc65784ff0159 0x1bc431c84db1672 0xb4448986e30de6 0x18c3c48c4d1ed2) (w 0x185c2b78691008a 0x1f40888034815b 0xa14119407d8236 0x26402486831d8a)) (q (w 0xcc4067804b05be 0x1a2015c07d0056 0x1fc0324069823a 0x1ea081c6a70f2a) (w 0x47a03cc0b700f2 0x17d4318407b8e32 0x8ac3ce40b79a0e 0x8aa088ceb51a02))) (q (q (w 0x3fb4079411f8de6 0x27403f812500b2 0x379477586a701b2 0x49606c81248243) (w 0x1ec07d80e900b1 0xd1203dc5e50bd2 0x1b8c59c8121131e 0x1e240568c4d1226)) (q (w 0x19f40e5817100f6 0x12c19880a70d82 0x46c01a82e90056 0x1f406780990092) (w 0x2cc02280630f32 0x32203dc00b007e 0x249203dc07b0016 0xfc60880ad8246))))) (q (q (q (q (w 0x1ec05f804d0186 0x46c01a82e90102 0x2cc02280990972 0x49c016407b8016) (w 0xcc061863509b6 0x14402285e90076 0x1b041258913109e 0x46c01a82e90056)) (q (w 0x144059804500c6 0x1ee005807b0262 0x68a074c0051f35 0x201c216812383b2) (w 0x9046808927124a 0xa1c13c884306f6 0x76c11141278542 0x1a9a09ac4030e02))) (q (q (w 0x1a0c04c4137813a 0xb7c3e08025001a 0x37c30b8002801b 0x46c01a807b001a) (w 0x12c067807d0056 0x49a012c00b007e 0x24683838d1de2 0x3b1414581ad04be)) (q (w 0x12434180a30466 0xb7c04083310132 0xac03d800d01be 0x9402580cf00fa) (w 0x15bc40389271232 0xd408d82e9007e 0x262004c6550016 0x1ec004802d00f2)))) (q (q (q (w 0x12c067807d0056 0x6403940098016 0x28c01681e30c7a 0x26403c86830272) (w 0x2c015807d0012 0x33c025807b05be 0x1f1c03480988013 0xac03e8009008a)) (q (w 0x33c025807b0016 0xb423286a68013 0x12c0618635010e 0x1ec005802b019e) (w 0x2ca43548072801b 0x47409c802d11c6 0x12c006876100f2 0xba4015807d019e))) (q (q (w 0x37c03d811b006a 0x2c064800900a2 0x2fc0568b00801b 0x1f1c02280190022) (w 0x28c034802d03c6 0x26403c86830272 0x14406f800d0b4e 0x1ec16f803f0012)) (q (w 0x2c040803505d2 0x33c08d807d0056 0x338407c40098096 0x1392006c0f1026e) (w 0x4634e869b0df6 0xc9c197836501b9 0x3fa00cc40d03e6 0x124c4cd402581b2))))))) (q (q (q (q (q (q (w 0x12e307837a8057 0xe0a034c36901a5 0x404006c00d01de 0x274015407980fe) (w 0x1f63618c0080f7 0x122a015c4f50055 0xbb4094407f8306 0xbc0348082810f)) (q (w 0x1dc1a480ab0122 0x19f40f6847e80d3 0xe633b80388147 0x12a020c04101d5) (w 0x15cc1da404b8c16 0x3ec07780588157 0x19f40764025804a 0x33e2ac8046815b))) (q (q (w 0x2f5a051c0a30131 0x32069c2df0cee 0x43a006c0f11a1a 0x48206ec0b305d6) (w 0x105c1c240df8e0a 0x34c01b81ed01aa 0x13e059804e806f 0x34e1e181bd15c1)) (q (w 0x35606180dd11e9 0x1a9a01bc0b9006d 0x114c44040b9903a 0x37c25a40eb8606) (w 0x54c05240df8d62 0x3bac07a80fb0176 0x1c1407281030062 0x2e43aa40a580f6)))) (q (q (q (w 0x8e421380268173 0x17a408340278166 0x3dc36980788177 0x39600682e300f3) (w 0x15d42f484e70b99 0x3ae0da80ea81e3 0x3d603c800d20b9 0x3407281250201)) (q (w 0x17d405782e681ef 0x462057c3b305d6 0x321c07340fb8d9a 0x8dc48c80a9037a) (w 0x2bc07d878b0182 0xd41a283b30102 0x1132054c0b3008a 0xb9c5ca8865025a))) (q (q (w 0x3ec68385f51226 0x2be1d982eb0d9a 0x21945a9812d0e85 0x24644898935100e) (w 0x2bc3c580c1046e 0xdec40788430152 0x3b4c67f835100de 0xecc4678925090a)) (q (w 0x2041a282eb000a 0x2cc31a8035008a 0xc0c1338e8e80df 0x2ddc5b9801b060a) (w 0x11bc216401b90d6 0x6c1678881008e 0x6e674863516e6 0x1e84095815b06f5))))) (q (q (q (q (w 0x24942428ed3008f 0x18d400d88bb119e 0xbcc40f82870c1a 0x58407881068037) (w 0x3ec44d837b1a02 0x1b2c36685e900ae 0x183459c87a1109e 0x33fc0da81d48153)) (q (w 0x8dc2428c051da6 0x3a459d88cf124a 0x18d417580050766 0x249414a915c815f) (w 0x2362060ccd50fce 0xf4587829b1146 0x185407f837b09b6 0x210c06086070c26))) (q (q (w 0x341c2f282a104f2 0x101c31a838d17c6 0x2cc021403d82ce 0x11605980448087) (w 0x18202ac0b300a9 0x2cc49940618166 0x39e05989528183 0x71a053c0b3014d)) (q (w 0x2cc1aa40e98166 0x31e05980c681e3 0xca00ec0b30039 0x2cc06840338166) (w 0x10e40b085ca8167 0x9bc02340d1909e 0x11e45e89271de2 0x2a41bd88b902b9)))) (q (q (q (w 0x1b34778826f0256 0x3ec30685e90d96 0x1e7c30981168153 0x40e68082710f3a) (w 0x31dc4cb8c090895 0x24944948c1b190e 0x43e20386c1124e 0x1bc35b86f5015d)) (q (w 0x1be01a8045068a 0x10d407285a70151 0x2a635b83890e62 0x17a42d3801b0f19) (w 0xe24398857b01ea 0x341c07d86cb0d9a 0x3bc4657830e8037 0x114c0da8122815f))) (q (q (w 0x2bc4938925100e 0x19c17481350482 0x341c13b883b0036 0x2fc1c486350102) (w 0x11436586cd0d6e 0x15bc61781068037 0xfa405480e50bea 0x6c4898b390f42)) (q (w 0x10d40228081017e 0x3da00dc3890c6a 0x2a63c48c7d0bca 0x15bc7b482e9020d) (w 0x1e841f480e50bd2 0x10d405489131672 0x2d3401e40af8712 0x1cc0038b01124a)))))) (q (q (q (q (q (w 0x1bc1c4801b015e 0x2042bd802d0c6a 0x19a003c035008a 0x114001806b006e) (w 0xe8200dc131006a 0x1e843c683e90752 0x21ac4108925123a 0xc435384db0b92)) (q (w 0x37c38285e90ade 0xc602286b1017e 0x3942f4856f01a1 0x244c59c87a107d2) (w 0xf639886910152 0x119c4618b090021 0xe7c07c851f046a 0xdc80680190106))) (q (q (w 0xfa4138806702aa 0x30c3d0879d0206 0x224c63e80c70752 0x101c0408d0704ee) (w 0x1954018803d00e6 0xe3401a804f007e 0x3ac7554011808a 0x444938925190e)) (q (w 0x31c1c68d0704ee 0x1cc20380c30102 0xfc32a8031007a 0x4601a8045009e) (w 0x23d41bd85710155 0xdc03382e9195e 0x1e740da80830df6 0x2ce4755851f04de)))) (q (q (q (w 0x4448c8913190e 0xc401e80730186 0x1c32a801b068a 0xd40228081009e) (w 0x2c01f80c90262 0x19c1b180a2800f 0x1141a280a10006 0x660648131006a)) (q (w 0x16602c80e7199d 0x55479f80f9004a 0xfa422f86e3201a 0x1e7422a831500ce) (w 0x10d408887a104de 0xe3468382790712 0x1e2c1d484bd0102 0x1b0463e87890bca))) (q (q (w 0x3fa037c04500c6 0x3e412982bd00b2 0x334c1cf80ef00e2 0xc7202cc40d201a) (w 0x1bcc08f8113080a 0x1ce467382c480e3 0x2eea038c84900e2 0xba403881bb0b4e)) (q (w 0x30d463b805900ce 0x1bc4938929190e 0xea42f2882d1116 0x31f413b827900ae) (w 0xe34683878b0f12 0x10d4040857b097a 0x11403180850d82 0x40341b28b0680af))))) (q (q (q (q (w 0x83c1d4845d08c2 0x396c04186dd0386 0x3da202cc063008a 0x41fe83b10ae2) (w 0xf8c06580cd0bea 0x44c39f83210aae 0xba404286c1012e 0xd44418830f108e)) (q (w 0xb52000c455195e 0x122404c807b04ce 0x1d841fe8279011e 0x70c6cf864d078a) (w 0x44444280010376 0xfa4371805900ce 0x1e84137879d062a 0x30d40698c771672))) (q (q (w 0x246c4898c8710aa 0x2042bd80571232 0xfc06484350262 0x11403186c100c2) (w 0x1340878c148003 0x6400080730186 0x13c0038063014e 0xfc0988035008a)) (q (w 0xfa465a40018016 0xecc001887300ce 0x341c13c4003808a 0xdca003c4bd071a) (w 0x2dc48f85530fd6 0xdec3718277000e 0x1e8c3ce80210212 0x1b343588ed11de2)))) (q (q (q (w 0x207401c40198d96 0x1c146f286a70172 0x15cc2f98f688073 0x12942048109010e) (w 0x1743f580fd0886 0x247c0de81b5058e 0x2b2c11b88471232 0x6401083511d72)) (q (w 0x3bc47688bb304de 0x3f2a00cc6350e62 0xdec1fa87011aee 0x1fac22080070266) (w 0x2494495805d169a 0x6631a8019124e 0x863588095017d 0x20c65c83690111))) (q (q (w 0x2f41a280211d72 0x2df43fe86e307d2 0x1dc09880451822 0xb401f80c900aa) (w 0x17a405280388043 0x2f841a280730d62 0x2d3400280c70f16 0x640168021124a)) (q (w 0x20402780c9007e 0x2d403b8131006a 0x402a800b008a 0x27406c8040800b) (w 0x1940a880250202 0x340748b630742 0x1334045400d80f2 0xfa43718cb906d2)))))))) (q (q (q (q (w 0x2ecc3d0879d00ce 0x2ce41f680830192 0xd40318acd1226 0x29c03b8131008a) (w 0x60058001000a 0x1442f480dd0075 0x4c05f8045006a 0x2c00080130186)) (q (w 0x1f42418028800b 0x26c00740198ab2 0x2e94133846b100e 0x6401f80330ade) (w 0x17a4040857b0d22 0x18d421a8913109e 0xd8461d8f5512a2 0x17448d8c770d82))) (q (q (w 0x24646438b61036a 0x3e02280510496 0x3c039806d01b5 0x25445b08f55036a) (w 0x31dc64380810af6 0x244c427891b11b6 0x144125891901a6 0x2c2007c0450d82)) (q (w 0x16ac079802f0092 0x12bc63d841d04ae 0x2f9433e823900be 0xfc06287170106) (w 0x2eec1e281aa8033 0x13fc00c81bb0386 0x136c48386af0182 0xfc01980990b4e)))) (q (q (q (w 0x321c040857b0e2e 0x24640698913109e 0x11436080510496 0x14031800f005a) (w 0x2c02780350002 0x3c08580d4801f 0x4028824b1226 0x11401a800500c6)) (q (w 0x13a4133400f8016 0x169c00cc50308d6 0x3d541b0803f0066 0x246402e8c870d82) (w 0x244c427891b18ee 0x1a4402880450496 0x96c01380988043 0x10c0318021005a))) (w 0x43 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,17047126072),(1,4685714514380501916922066187542581),(2,16174710840),(3,1770123569154924548),(4,12215287865),(5,121),(6,328071252104789532666227395459098783006810),(7,12953485368),(8,7707912406309157682621838481358942),(9,17114734827),(10,1153061705292906679),(11,4612194984565083332683),(12,3911088088881111302213),(13,628946386260870016802526838843),(14,140203437547703),(15,8892335056758108397721),(16,77077876496039467363008596),(17,38388006967748491758444585),(18,8670969634719595348058),(21,8671010163269293383875),(22,15436021862),(23,10201530392),(24,4888632701115772868570846696554583),(25,190232625348682),(26,12080578612),(27,1085494516742807721),(30,328071252104792007637397730971465915547735),(31,983126),(34,1015928),(35,4683690075546529209238421122168531237340413956),(37,215510655131694),(39,1736884),(40,2089050),(41,4686035996357056487477),(45,212),(49,16107110512),(52,72544072477968890566484021),(53,139650057699387),(57,15704457322),(58,1715940184685977641),(59,12885884992),(63,10182981076690466512917),(64,983045),(65,11275272232),(67,1787965339506991108),(68,152),(70,8523808863),(72,105556941905961),(73,824250549083619368),(76,200),(79,1040444776573755545),(80,1144016572014461048),(83,139654084739192),(86,69823325301049875364126873),(87,22016489039810200588825085641672698512927554723893),(89,105565196877881),(90,864790092891226173),(93,8376949640860850673789035398774838),(95,15704457325),(100,983135),(103,97927160731292525530751042),(106,15238159151439983296565),(107,1376296),(110,1148546555893424179),(112,945824577541238800366258470942),(113,8892235967670164725913),(118,70125556755953532657803417),(120,128654135631929),(122,72846451560868887318159450),(130,72846562322397572642046009),(134,684613117883621417),(138,15385147566807392395317),(151,13577312604388931936303),(152,17046683768),(253,563012082741239844),(257,208922913775707),(293,208915598811227),(335,132507192058014),(394,14094370921041806483550),(396,210564866203708),(418,1523770),(424,217708537167902),(445,215509513912350),(450,7010586999661312336025),(459,1751936541212688388),(474,1769950939722170372),(595,1873567271155982423),(977,14093884486097931083823),(1027,231453774987314),(1042,1603343596931948585),(1063,3383643),(1081,4686036004055584063548),(1119,3514721),(1146,227055728476210),(1183,37782916629923850497703956),(1227,195720318378052),(1374,3121509),(1392,15532644931812305838116),(1408,1720444883825385559),(1446,3416445),(1473,869297544769233046),(1485,1720444883556876367),(1520,1711436584052072501),(1571,1896069325300359218),(1595,3481969),(1603,3449189),(1612,15705358435),(1667,208915598319645),(1701,1474612),(1743,1603340845535633449),(1837,1040437629345521833),(1877,195721459228708),(1884,563009331411722281),(1896,210015244263455),(2035,869297544769233062),(2041,1148544911525994665),(2096,810731503931039785),(2105,873798943896707223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2345425 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x1fc3198557019d 0xed440588830096 0x24fc2bb8575072e 0x37406a8997025e) (w 0x20c0da802100e6 0x1dc05a8eb915c2 0x204027857b001e 0x244c36085e9006a)) (q (w 0x246c63b8919190e 0x18c125891d117e 0x40288045000a 0x1a0c07640018016) (w 0x11c17f8806800b 0x244c68380070f1a 0x15bc05d86cb0d9a 0x1cc407a80af0bd2))) (q (q (w 0x3e21a8635062e 0x3c40398115094d 0x140358345001e 0x20402280010012) (w 0x18d40278131006a 0x137407040058972 0x22fc04385c90c66 0x244c48e8807109e)) (q (w 0x1c2f4856f1232 0xd441f4843b001a 0x1e845cd831506f6 0x243988ed10f46) (w 0x92003c6350002 0x2d345f085e50bd2 0x2c02003c007124a 0xd1400380730632)))) (q (q (q (w 0x20c071801f00a6 0x140488077016a 0x11400080090972 0xfc09880350102) (w 0xb404c804f0192 0x52002c0890016 0x2400287c10662 0x311c01f40078002)) (q (w 0x2cc10180dd1232 0x464c80070016 0x146a5801300a2 0x3aac55e8010800b) (w 0xfc018803d00e6 0x2340dd801b068a 0xd40228655009e 0x14004803701ae))) (q (q (w 0x1e00581310002 0xd141d980750f21 0x742f48073017e 0xd400380510026) (w 0xdc06b800b008a 0x1e0008009000a 0xe141f480c910e5 0x24c01780bf0262)) (q (w 0x1c14386829f0106 0x41401a83470692 0x2c0598077016a 0x19540008009000e) (w 0x43401a4005800a 0x2c0534007a0c2 0x15bc47a400d800a 0x7ec4898301007e))))) (q (q (q (w 0x18c01a86350496 0x14401680050002 0x360058045001a 0x1cc0f9802b20e5) (w 0x8c7f38b83013e 0x11405680830142 0x141988063006a 0x13c0008009001a)) (q (w 0x26400580c90262 0x396c0018344801f 0x32400780070106 0x2400680350262) (w 0x1403186c10002 0x62001c00b008a 0x20c4128d9f002e 0x1b04027857b006a))) (q (q (w 0x3fcc022800500c6 0x213c01f80330b4e 0x92c48c8913190e 0x11400180510bd2) (w 0x14000800900c6 0x262001c00d0016 0x2c01a800100d2 0x1dcc0018005001a)) (w 0xb6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h48 h50 h52 h58 h59 h61 h64 h107 h112 h114 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2345425 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3384,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z951,(R Z4053 u107 107),Z951,Z951⟩,Z1550,Z2365⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3620,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1099 70),Z4134,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1693,Z2691⟩,⟨⟨Z583,Z3858,Z583,Z583⟩,Z1271,(R u6 Z1909 6),Z2824⟩,⟨⟨(R u48 Z749 48),(R Z3959 u107 107),(R u48 Z749 48),(R u48 Z749 48)⟩,Z1423,Z2124,Z3096⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3456,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z990,Z4073,Z990,Z990⟩,Z1572,Z2424⟩,⟨⟨(R u65 Z399 65),Z3696,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1139 71),Z4163,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1746,Z2729⟩,⟨⟨Z622,Z3880,Z622,Z622⟩,(R Z1346 u59 59),(R u70 Z1950 70),Z2849⟩,⟨⟨(R u1 Z811 1),Z3984,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1477 u89 89) u125 125),(R u44 Z2225 44),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3522,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1028 u5 5),(R Z4092 u107 107),(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1612 u64 64),(R u57 Z2503 57)⟩,⟨⟨Z460,Z3763,Z460,Z460⟩,Z1178,Z1829,(R u50 Z2764 50)⟩,⟨⟨(R u70 Z664 70),Z3915,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1383,(R u71 Z1993 71),Z2890⟩,⟨⟨Z872,Z4016,Z872,Z872⟩,Z1497,Z2283,Z3299⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3577,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1060 6),Z4112,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1637,Z2626⟩,⟨⟨(R Z525 u107 107),Z3811,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1210,Z1866,(R Z2805 u114 114)⟩,⟨⟨(R u7 Z700 7),Z3937,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1405,Z2049,(R u57 Z2926 57)⟩,⟨⟨Z924,Z4035,Z924,Z924⟩,Z1529,(R (R Z2327 u105 105) u125 125),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3390,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z973 u52 52),Z4059,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1558,(R u48 Z2383 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3639,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1105,Z4138,Z1105,Z1105⟩,(R u50 Z1705 50),(R Z2695 u114 114)⟩,⟨⟨Z596,Z3862,Z596,Z596⟩,(R Z1291 u58 58),(R u6 Z1920 6),Z2835⟩,⟨⟨Z766,Z3969,Z766,Z766⟩,Z1428,Z2135,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3495,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z998,Z4077,Z998,Z998⟩,Z1578,(R u48 Z2437 48)⟩,⟨⟨Z424,Z3718,Z424,Z424⟩,⟨(R u71 Z1148 71),Z4167,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1768,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z633,Z3884,Z633,Z633⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1962 7),Z2855⟩,⟨⟨(R u65 Z830 65),Z3989,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1481,(R u48 (R u44 Z2229 44) 48),Z3247⟩⟩,⟨⟨⟨Z187,Z3546,Z187,Z187⟩,⟨Z1035,Z4098,Z1035,Z1035⟩,Z1618,(R u50 Z2560 50)⟩,⟨⟨Z474,Z3780,Z474,Z474⟩,Z1187,Z1837,Z2768⟩,⟨⟨(R u70 Z673 70),(R Z3919 u107 107),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1387,(R u71 Z2000 71),Z2898⟩,⟨⟨(R Z894 u114 114),Z4020,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1505,(R Z2297 u61 61),Z3308⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3593,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1069 6),Z4118,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1644 1),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u44 Z543 44),Z3824,(R u44 Z543 44),(R u44 Z543 44)⟩,(R u57 Z1220 57),Z1880,Z2810⟩,⟨⟨(R u7 Z706 7),Z3946,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1409,(R u57 Z2070 57),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z929,Z4039,Z929,Z929⟩,Z1534,(R u48 Z2332 48),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,Z4063,Z979,Z979⟩,Z1563,(R u48 Z2388 48)⟩,⟨⟨(R u1 Z370 1),Z3651,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1118 7),Z4155,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1720,Z2700⟩,⟨⟨Z607,Z3868,Z607,Z607⟩,(R Z1295 u58 58),(R u70 Z1935 70),Z2839⟩,⟨⟨(R Z789 u112 112),Z3973,(R Z789 u112 112),(R Z789 u112 112)⟩,(R Z1450 u61 61),(R u122 Z2162 122),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3501,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1002,Z4084,Z1002,Z1002⟩,Z1585,(R u48 (R u44 Z2453 44) 48)⟩,⟨⟨Z437,Z3735,Z437,Z437⟩,(R u71 Z1155 71),Z1778,Z2753⟩,⟨⟨(R u6 Z642 6),Z3905,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1375,(R u7 Z1971 7),Z2859⟩,⟨⟨(R u50 Z849 50),(R Z3996 u107 107),(R u50 Z849 50),(R u50 Z849 50)⟩,Z1487,(R u48 (R u44 Z2236 44) 48),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3563,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1043,Z4102,Z1043,Z1043⟩,Z1626,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z495,Z3787,Z495,Z495⟩,Z1193,(R Z1847 u108 108),Z2781⟩,⟨⟨(R u70 Z679 70),Z3929,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1391,Z2005,Z2903⟩,⟨⟨Z898,Z4027,Z898,Z898⟩,Z1511,(R Z2302 u61 61),(R Z3315 u112 112)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3603,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1076 6),Z4122,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1653 1),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z559,Z3829,Z559,Z559⟩,(R u57 Z1229 57),Z1886,Z2814⟩,⟨⟨(R u71 Z721 71),Z3950,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1414,(R u57 Z2078 57),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z937,Z4045,Z937,Z937⟩,Z1540,(R u48 Z2341 48),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3441,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z984,(R Z4067 u107 107),Z984,Z984⟩,Z1567,Z2398⟩,⟨⟨(R u1 Z379 1),Z3668,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1126 7),Z4159,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1742 u114 114),(R Z2721 u61 61)⟩,⟨⟨Z613,Z3876,Z613,Z613⟩,Z1327,(R u70 Z1944 70),Z2844⟩,⟨⟨(R u1 Z798 1),Z3977,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1457,Z2181,Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3515,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1019,Z4088,Z1019,Z1019⟩,Z1592,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z451,Z3758,Z451,Z451⟩,Z1170,Z1799,(R u50 Z2759 50)⟩,⟨⟨(R u6 Z651 6),Z3909,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1379,(R u7 Z1977 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u50 Z858 50),Z4010,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1492,(R u48 (R u44 Z2242 44) 48),Z3292⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3570,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1053 u69 69),Z4108,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1633,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z506,Z3805,Z506,Z506⟩,Z1200,(R Z1851 u108 108),Z2788⟩,⟨⟨(R u7 Z691 7),Z3933,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1400,(R u48 Z2028 48),Z2908⟩,⟨⟨Z913,Z4031,Z913,Z913⟩,Z1517,Z2317,Z3319⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3614,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1091 70),(R Z4128 u107 107),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1670 65),Z2681⟩,⟨⟨(R Z577 u108 108),Z3837,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u57 Z1235 57),Z1895,Z2819⟩,⟨⟨(R u71 Z729 71),Z3955,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1418,Z2086,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z947,Z4049,Z947,Z947⟩,Z1545,Z2360,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3385,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z952,Z4054,Z952,Z952⟩,Z1552,(R Z2379 u112 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3632,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1100 70),Z4135,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u50 Z1696 50),Z2692⟩,⟨⟨Z584,Z3859,Z584,Z584⟩,Z1274,(R u6 Z1912 6),Z2829⟩,⟨⟨(R u48 Z755 48),(R Z3960 u107 107),(R u48 Z755 48),(R u48 Z755 48)⟩,Z1424,Z2126,(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3470,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z991,Z4074,Z991,Z991⟩,Z1573,(R (R Z2430 u107 107) u112 112)⟩,⟨⟨(R u65 Z405 65),Z3701,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1142 71),Z4164,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1754,Z2736⟩,⟨⟨Z625,Z3881,Z625,Z625⟩,Z1354,(R u70 Z1951 70),Z2850⟩,⟨⟨Z814,Z3985,Z814,Z814⟩,(R Z1478 u125 125),(R u44 Z2226 44),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3524,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1031,Z4093,Z1031,Z1031⟩,(R Z1613 u64 64),(R u57 Z2505 57)⟩,⟨⟨Z463,Z3775,Z463,Z463⟩,Z1181,Z1831,(R u50 Z2765 50)⟩,⟨⟨(R u70 Z667 70),Z3916,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1384,(R u71 Z1994 71),Z2892⟩,⟨⟨Z873,Z4017,Z873,Z873⟩,Z1499,Z2287,Z3301⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3581,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1063 6),(R Z4113 u107 107),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1638,Z2627⟩,⟨⟨(R Z526 u107 107),Z3816,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1212,Z1869,Z2806⟩,⟨⟨(R u7 Z701 7),Z3938,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1406,(R Z2059 u112 112),(R u57 Z2927 57)⟩,⟨⟨Z925,Z4036,Z925,Z925⟩,Z1530,(R (R Z2328 u105 105) u125 125),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3412,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z974 u52 52),Z4060,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1560,(R u48 Z2384 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3641,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1110,Z4139,Z1110,Z1110⟩,(R u50 Z1707 50),(R Z2696 u114 114)⟩,⟨⟨Z599,Z3863,Z599,Z599⟩,(R Z1292 u58 58),(R u6 Z1923 6),Z2836⟩,⟨⟨Z771,Z3970,Z771,Z771⟩,Z1429,(R Z2142 u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3496,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z999,Z4078,Z999,Z999⟩,Z1579,(R u48 (R u44 Z2440 44) 48)⟩,⟨⟨Z428,Z3719,Z428,Z428⟩,(R u71 Z1150 71),Z1769,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z635 6),Z3886,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1965 7),Z2856⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3993,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1482,(R u48 (R u44 Z2230 44) 48),Z3257⟩⟩,⟨⟨⟨Z188,Z3547,Z188,Z188⟩,⟨Z1037,Z4099,Z1037,Z1037⟩,Z1620,(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨Z484,Z3783,Z484,Z484⟩,Z1189,Z1838,(R u50 Z2770 50)⟩,⟨⟨(R u70 Z674 70),(R Z3920 u107 107),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1388,(R u71 Z2002 71),Z2899⟩,⟨⟨(R Z895 u114 114),Z4021,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1508,(R Z2299 u61 61),(R Z3311 u112 112)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3596,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1071 6),Z4119,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1647 1),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z554,Z3826,Z554,Z554⟩,(R u57 Z1223 57),Z1881,Z2811⟩,⟨⟨(R u71 Z714 71),Z3947,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1410,(R u57 Z2072 57),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z931,Z4042,Z931,Z931⟩,Z1535,(R u48 Z2333 48),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3424,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z981,Z4064,Z981,Z981⟩,Z1564,(R u48 Z2390 48)⟩,⟨⟨(R u1 Z373 1),Z3661,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1120 7),Z4156,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1721,Z2707⟩,⟨⟨Z609,Z3873,Z609,Z609⟩,(R u122 Z1308 122),(R u70 Z1938 70),Z2840⟩,⟨⟨(R Z790 u112 112),Z3974,(R Z790 u112 112),(R Z790 u112 112)⟩,(R Z1451 u61 61),(R u122 Z2163 122),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3509,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1003,Z4085,Z1003,Z1003⟩,Z1586,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z440,Z3737,Z440,Z440⟩,(R u71 Z1156 71),Z1784,(R u50 Z2754 50)⟩,⟨⟨(R u6 Z644 6),Z3906,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1376,(R u7 Z1973 7),Z2862⟩,⟨⟨Z850,Z4003,Z850,Z850⟩,Z1488,(R u44 Z2238 44),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3564,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1045,(R Z4103 u107 107),Z1045,Z1045⟩,Z1628,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨Z496,Z3789,Z496,Z496⟩,Z1194,Z1848,Z2782⟩,⟨⟨Z682,Z3930,Z682,Z682⟩,Z1392,Z2011,Z2905⟩,⟨⟨Z902,Z4028,Z902,Z902⟩,Z1512,Z2304,(R Z3316 u112 112)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3610,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1077 6),(R Z4123 u107 107),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1655 1),Z2678⟩,⟨⟨Z574,Z3830,Z574,Z574⟩,(R u57 Z1231 57),Z1889,Z2815⟩,⟨⟨(R u71 Z723 71),Z3951,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1415,(R u57 Z2080 57),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z939,Z4046,Z939,Z939⟩,Z1541,(R u48 Z2343 48),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3443,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z985,Z4068,Z985,Z985⟩,Z1569,Z2399⟩,⟨⟨(R u1 Z385 1),Z3670,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1127 7),Z4160,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1743 u114 114),(R Z2722 u61 61)⟩,⟨⟨Z616,Z3877,Z616,Z616⟩,Z1328,(R u70 Z1946 70),Z2845⟩,⟨⟨(R u1 Z802 1),Z3978,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1462,Z2185,Z3231⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3517,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1022,Z4089,Z1022,Z1022⟩,Z1593,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z454,Z3759,Z454,Z454⟩,Z1172,Z1800,(R u50 Z2760 50)⟩,⟨⟨(R u6 Z653 6),Z3910,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1380,(R u7 Z1978 7),(R Z2883 u64 64)⟩,⟨⟨(R u50 Z860 50),Z4011,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1493,(R u44 Z2247 44),Z3294⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3572,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1054 u69 69),Z4109,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1634,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z512,Z3806,Z512,Z512⟩,Z1202,Z1852,(R Z2800 u114 114)⟩,⟨⟨(R u7 Z694 7),Z3934,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1402,Z2034,Z2909⟩,⟨⟨Z916,Z4032,Z916,Z916⟩,Z1518,(R (R Z2323 u105 105) u125 125),Z3320⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3615,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1093 70),(R Z4129 u107 107),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1673 65),Z2682⟩,⟨⟨(R Z578 u108 108),Z3839,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1237,(R Z1900 u69 69),Z2820⟩,⟨⟨(R u71 Z730 71),Z3956,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1419,Z2117,(R u122 Z3089 122)⟩,⟨⟨Z948,Z4050,Z948,Z948⟩,Z1546,Z2361,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3386,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z953,Z4057,Z953,Z953⟩,Z1553,(R Z2381 u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3633,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1102 70),Z4136,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u50 Z1699 50),Z2693⟩,⟨⟨Z587,Z3860,Z587,Z587⟩,Z1275,(R u6 Z1915 6),Z2833⟩,⟨⟨(R u48 Z758 48),Z3967,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1426,(R u44 Z2128 44),Z3158⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3472,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z992,Z4075,Z992,Z992⟩,Z1575,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3703,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1144 71),Z4165,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1760,Z2742⟩,⟨⟨(R Z627 u69 69),Z3882,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1365,Z1952,Z2853⟩,⟨⟨(R u65 Z821 65),Z3986,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1479 u89 89) u125 125),(R u44 Z2227 44),Z3245⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3525,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z4096,Z1032,Z1032⟩,Z1615,(R u57 Z2506 57)⟩,⟨⟨Z468,Z3776,Z468,Z468⟩,Z1184,Z1832,(R u50 Z2766 50)⟩,⟨⟨(R u70 Z668 70),Z3917,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1385,(R u71 Z1997 71),Z2893⟩,⟨⟨Z876,Z4018,Z876,Z876⟩,Z1500,Z2289,Z3303⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3589,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1065 6),Z4114,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1639,Z2630⟩,⟨⟨Z527,Z3817,Z527,Z527⟩,Z1213,(R Z1874 u5 5),Z2807⟩,⟨⟨(R u7 Z703 7),Z3941,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1407,(R Z2061 u112 112),(R u57 Z2928 57)⟩,⟨⟨Z926,Z4037,Z926,Z926⟩,Z1532,Z2329,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3413,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z977 u52 52),Z4061,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1561,(R u48 Z2385 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3644,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1113 7),Z4153,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u50 Z1710 50),(R Z2697 u114 114)⟩,⟨⟨(R Z601 u5 5),Z3864,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1293 u58 58),(R u6 Z1924 6),Z2837⟩,⟨⟨Z777,Z3971,Z777,Z777⟩,Z1439,(R u122 Z2160 122),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3498,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1000,Z4079,Z1000,Z1000⟩,Z1581,(R u48 Z2444 48)⟩,⟨⟨Z431,Z3729,Z431,Z431⟩,(R u71 Z1152 71),Z1773,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z638 6),Z3897,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1373 u123 123),(R u7 Z1967 7),Z2857⟩,⟨⟨Z845,Z3994,Z845,Z845⟩,Z1485,(R u48 (R u44 Z2234 44) 48),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z189,Z3550,Z189,Z189⟩,⟨Z1039,Z4100,Z1039,Z1039⟩,Z1621,(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨Z490,Z3784,Z490,Z490⟩,Z1190,Z1841,(R u50 Z2771 50)⟩,⟨⟨(R u70 Z676 70),Z3927,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1389,(R u71 Z2003 71),Z2900⟩,⟨⟨(R Z896 u114 114),(R Z4022 u107 107),(R Z896 u114 114),(R Z896 u114 114)⟩,Z1509,(R Z2300 u61 61),(R Z3313 u112 112)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3598,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1073 6),Z4120,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1649 1),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z556,Z3827,Z556,Z556⟩,(R u57 Z1225 57),Z1883,Z2812⟩,⟨⟨(R u71 Z717 71),Z3948,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1411,(R u57 Z2074 57),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z933,Z4043,Z933,Z933⟩,Z1537,Z2335,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3425,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,Z4065,Z982,Z982⟩,Z1565,(R u48 Z2392 48)⟩,⟨⟨(R u1 Z376 1),Z3663,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1122 7),Z4157,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1724,Z2712⟩,⟨⟨Z610,Z3874,Z610,Z610⟩,(R Z1316 u89 89),(R u70 Z1940 70),Z2841⟩,⟨⟨Z792,Z3975,Z792,Z792⟩,(R Z1452 u61 61),(R (R Z2165 u105 105) u108 108),(R u122 Z3196 122)⟩⟩,⟨⟨⟨Z88,Z3510,Z88,Z88⟩,⟨Z1004,Z4086,Z1004,Z1004⟩,Z1587,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z443,Z3739,Z443,Z443⟩,Z1158,(R Z1794 u107 107),Z2755⟩,⟨⟨(R u6 Z648 6),Z3907,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1377,(R u7 Z1974 7),Z2869⟩,⟨⟨(R u50 Z854 50),Z4005,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1490,(R u48 (R u44 Z2240 44) 48),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3566,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1048,Z4104,Z1048,Z1048⟩,Z1629,Z2594⟩,⟨⟨Z501,Z3801,Z501,Z501⟩,Z1196,(R Z1849 u108 108),Z2783⟩,⟨⟨Z686,Z3931,Z686,Z686⟩,Z1393,(R u48 Z2019 48),Z2906⟩,⟨⟨Z905,Z4029,Z905,Z905⟩,Z1513,Z2306,Z3317⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3611,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1086 70),(R Z4126 u107 107),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1656 1),Z2679⟩,⟨⟨(R Z575 u108 108),Z3833,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u57 Z1232 57),Z1890,Z2817⟩,⟨⟨(R u71 Z726 71),Z3952,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1416,(R u57 Z2081 57),(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨Z942,Z4047,Z942,Z942⟩,Z1543,(R u48 Z2345 48),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3445,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,Z4071,Z986,Z986⟩,Z1570,Z2401⟩,⟨⟨(R u1 Z386 1),Z3689,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1129 7),Z4161,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1744 u114 114),(R Z2725 u61 61)⟩,⟨⟨Z618,Z3878,Z618,Z618⟩,(R Z1344 u59 59),(R u70 Z1947 70),Z2846⟩,⟨⟨(R u1 Z804 1),Z3981,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1468,(R Z2196 u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3519,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1025 u5 5),Z4090,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1609 u64 64),(R u57 Z2499 57)⟩,⟨⟨Z457,Z3760,Z457,Z457⟩,Z1174,(R u44 Z1804 44),Z2761⟩,⟨⟨Z656,Z3912,Z656,Z656⟩,Z1381,(R u71 Z1988 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u50 Z863 50),Z4013,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1494,Z2276,Z3295⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3574,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1056 u69 69),Z4110,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1635,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z522 u107 107),Z3809,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1204,Z1857,(R Z2801 u114 114)⟩,⟨⟨(R u7 Z695 7),Z3935,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1403,Z2038,Z2910⟩,⟨⟨Z919,Z4033,Z919,Z919⟩,Z1519,(R (R Z2325 u105 105) u125 125),Z3321⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3616,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1095 70),(R Z4130 u107 107),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1679 65),Z2683⟩,⟨⟨(R Z579 u108 108),Z3840,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1269,(R Z1901 u69 69),Z2821⟩,⟨⟨(R u71 Z732 71),Z3957,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1420,(R u44 Z2119 44),(R u122 Z3091 122)⟩,⟨⟨Z949,Z4051,Z949,Z949⟩,Z1547,Z2362,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3388,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z962,Z4058,Z962,Z962⟩,Z1555,Z2382⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3635,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1103 70),Z4137,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u50 Z1701 50),(R Z2694 u114 114)⟩,⟨⟨Z590,Z3861,Z590,Z590⟩,Z1280,(R u6 Z1918 6),Z2834⟩,⟨⟨Z760,Z3968,Z760,Z760⟩,Z1427,(R u44 Z2132 44),Z3178⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3479,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z994,Z4076,Z994,Z994⟩,Z1576,(R u48 (R u44 Z2436 44) 48)⟩,⟨⟨Z421,Z3710,Z421,Z421⟩,⟨(R u71 Z1146 71),Z4166,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1763,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z628 u69 69),Z3883,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1370 u89 89) u123 123),Z1958,Z2854⟩,⟨⟨(R u65 Z824 65),Z3987,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1480 u89 89) u125 125),(R u48 (R u44 Z2228 44) 48),Z3246⟩⟩,⟨⟨⟨Z163,Z3545,Z163,Z163⟩,⟨Z1034,Z4097,Z1034,Z1034⟩,Z1617,(R u50 Z2548 50)⟩,⟨⟨Z472,Z3778,Z472,Z472⟩,Z1186,Z1835,Z2767⟩,⟨⟨(R u70 Z670 70),Z3918,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1386,(R u71 Z1999 71),Z2896⟩,⟨⟨Z882,Z4019,Z882,Z882⟩,Z1502,Z2291,Z3305⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3591,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1067 6),Z4117,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1640,Z2639⟩,⟨⟨Z528,Z3823,Z528,Z528⟩,Z1214,(R Z1875 u5 5),Z2808⟩,⟨⟨(R u7 Z704 7),Z3945,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1408,(R u57 Z2067 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z928,(R Z4038 u107 107),Z928,Z928⟩,Z1533,(R u48 Z2330 48),Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3415,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z978,Z4062,Z978,Z978⟩,Z1562,(R u48 Z2386 48)⟩,⟨⟨Z368,Z3645,Z368,Z368⟩,⟨(R u7 Z1116 7),Z4154,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1715,(R Z2699 u114 114)⟩,⟨⟨(R Z602 u5 5),Z3866,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1294 u58 58),(R u6 Z1925 6),Z2838⟩,⟨⟨(R Z787 u112 112),Z3972,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1440,Z2161,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3500,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1001,(R Z4080 u107 107),Z1001,Z1001⟩,Z1584,(R u48 (R u44 Z2446 44) 48)⟩,⟨⟨Z433,Z3733,Z433,Z433⟩,(R u71 Z1153 71),Z1775,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z641 6),Z3901,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1968 7),Z2858⟩,⟨⟨Z847,(R Z3995 u107 107),Z847,Z847⟩,Z1486,(R u48 (R u44 Z2235 44) 48),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z190,Z3555,Z190,Z190⟩,⟨Z1041,Z4101,Z1041,Z1041⟩,Z1623,(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨Z493,Z3786,Z493,Z493⟩,Z1191,(R Z1846 u108 108),Z2777⟩,⟨⟨(R u70 Z677 70),Z3928,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1390,(R u71 Z2004 71),Z2902⟩,⟨⟨(R Z897 u114 114),Z4026,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1510,(R Z2301 u61 61),(R Z3314 u112 112)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3602,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1074 6),Z4121,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1650 1),(R Z2645 u123 123)⟩,⟨⟨Z558,Z3828,Z558,Z558⟩,(R u57 Z1226 57),Z1884,Z2813⟩,⟨⟨(R u71 Z720 71),Z3949,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1412,(R u57 Z2076 57),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z935,Z4044,Z935,Z935⟩,Z1538,Z2339,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z983,Z4066,Z983,Z983⟩,Z1566,Z2394⟩,⟨⟨(R u1 Z377 1),Z3665,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1124 7),Z4158,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1730,Z2713⟩,⟨⟨Z612,Z3875,Z612,Z612⟩,Z1322,(R u70 Z1941 70),Z2843⟩,⟨⟨(R u1 Z795 1),Z3976,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1453 u61 61),(R u44 Z2175 44),(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3512,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1009,Z4087,Z1009,Z1009⟩,Z1589,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z450,Z3756,Z450,Z450⟩,Z1163,(R Z1798 u107 107),(R u50 Z2758 50)⟩,⟨⟨(R u6 Z650 6),Z3908,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1378,(R u7 Z1976 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z856,Z4009,Z856,Z856⟩,Z1491,(R u48 (R u44 Z2241 44) 48),Z3291⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3568,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1051 u69 69),Z4107,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1631,Z2606⟩,⟨⟨Z503,Z3803,Z503,Z503⟩,Z1198,(R Z1850 u108 108),Z2787⟩,⟨⟨(R u7 Z688 7),Z3932,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1395,(R u48 Z2025 48),Z2907⟩,⟨⟨Z907,Z4030,Z907,Z907⟩,Z1516,Z2311,Z3318⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3613,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1089 70),(R Z4127 u107 107),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1659 1),Z2680⟩,⟨⟨(R Z576 u108 108),Z3835,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u57 Z1234 57),Z1892,Z2818⟩,⟨⟨(R u71 Z727 71),Z3954,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1417,(R u57 Z2083 57),Z3052⟩,⟨⟨Z945,Z4048,Z945,Z945⟩,Z1544,Z2348,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3446,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z987,Z4072,Z987,Z987⟩,Z1571,Z2422⟩,⟨⟨(R u65 Z396 65),Z3690,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1130 7),Z4162,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1745 u114 114),(R Z2726 u61 61)⟩,⟨⟨Z619,Z3879,Z619,Z619⟩,(R Z1345 u59 59),(R u70 Z1949 70),Z2847⟩,⟨⟨(R u1 Z809 1),Z3983,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R Z1476 u89 89) u125 125),(R u48 (R u44 Z2224 44) 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3521,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1027 u5 5),Z4091,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1610 u64 64),(R u57 Z2502 57)⟩,⟨⟨Z459,Z3762,Z459,Z459⟩,Z1176,Z1828,Z2762⟩,⟨⟨(R u70 Z661 70),Z3914,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1382,(R u71 Z1991 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z866,Z4015,Z866,Z866⟩,Z1496,Z2278,Z3297⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3575,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1057,Z4111,Z1057,Z1057⟩,Z1636,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z524 u107 107),Z3810,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1207,Z1858,(R Z2804 u114 114)⟩,⟨⟨(R u7 Z697 7),Z3936,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1404,Z2043,Z2911⟩,⟨⟨Z921,Z4034,Z921,Z921⟩,Z1528,(R Z2326 u125 125),Z3323⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3619,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1097 70),(R Z4131 u107 107),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1687 u105 105) u113 113),Z2690⟩,⟨⟨Z580,Z3854,Z580,Z580⟩,Z1270,Z1905,Z2823⟩,⟨⟨Z739,Z3958,Z739,Z739⟩,Z1421,(R u44 Z2121 44),(R u122 Z3093 122)⟩,⟨⟨Z950,Z4052,Z950,Z950⟩,Z1549,Z2363,Z3382⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
