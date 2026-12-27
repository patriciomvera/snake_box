import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2442162 : Store4 := (node (node (node (node (node (lf 286739) (lf 1613893) (lf 2072763) (lf 286739)) (node (lf 6375596055) (lf 16175079633) (lf 3473717) (lf 6375596055)) (node (lf 102815948431523) (lf 123709890928797) (lf 3441021) (lf 102815948431523)) (node (lf 104465954168982) (lf 13355938164705535475786) (lf 123159664394326) (lf 104465954168982))) (node (node (lf 148439304618014) (lf 127008023109831) (lf 210014103650366) (lf 148439304618014)) (node (lf 2885984291) (lf 14765695124) (lf 3211591) (lf 2885984291)) (node (lf 3154468903) (lf 123710025162911) (lf 128654135607336) (lf 3154468903)) (node (lf 136901614297257) (lf 8389501005) (lf 131956831289446) (lf 136901614297257))) (node (node (lf 46732801187861) (lf 1053955576194228418) (lf 3482023) (lf 46732801187861)) (node (lf 99517413499043) (lf 794711) (lf 3424613) (lf 99517413499043)) (node (lf 1369121227842879528) (lf 811075) (lf 126456051843126) (lf 1369121227842879528)) (node (lf 33539064504365) (lf 7449960527) (lf 33539064504365) (lf 33539064504365))) (node (node (lf 10404368998033204142098) (lf 7449731147) (lf 3277083) (lf 10404368998033204142098)) (node (lf 127005338427555) (lf 53332555817045) (lf 3482023) (lf 127005338427555)) (node (lf 11363464596172608782356) (lf 130857454854310) (lf 1785946) (lf 11363464596172608782356)) (node (lf 4228341791) (lf 1657386792527724592) (lf 4228341791) (lf 4228341791)))) (node (node (node (lf 1335443) (lf 14295802051) (lf 138554170359994) (lf 1335443)) (node (lf 12819112095) (lf 5704933443) (lf 3424567) (lf 12819112095)) (node (lf 4094009381) (lf 6510338139) (lf 3383707) (lf 4094009381)) (node (lf 31339772813353) (lf 1941613) (lf 136353804124246) (lf 31339772813353))) (node (node (lf 13825851550) (lf 15638077637) (lf 141303956250849) (lf 13825851550)) (node (lf 11476983971) (lf 6376054855) (lf 3195211) (lf 11476983971)) (node (lf 7449468967) (lf 1008928926440472734) (lf 102266661453876) (lf 7449468967)) (node (lf 1531963) (lf 139104396091597) (lf 136355146301546) (lf 1531963))) (node (node (lf 116558702747794) (lf 6241787981) (lf 3195149) (lf 116558702747794)) (node (lf 1368103) (lf 991317) (lf 3424615) (lf 1368103)) (node (lf 3691421747) (lf 7315677221) (lf 138550679928886) (lf 3691421747)) (node (lf 68723570860061) (lf 132507192090855) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 837756402579759250) (lf 14027448519) (lf 3309863) (lf 837756402579759250)) (node (lf 1035927981128999074) (lf 68725718605853) (lf 3473779) (lf 1035927981128999074)) (node (lf 103366442524836) (lf 136905372803303) (lf 1966192) (lf 103366442524836)) (node (lf 105015911309487) (lf 9445818464107209818288) (lf 105015911309487) (lf 105015911309487)))) (node (node (node (lf 1376393) (lf 1630279) (lf 208915598770236) (lf 1376393)) (node (lf 14966579355) (lf 6107586579) (lf 3440955) (lf 14966579355)) (node (lf 12685025453) (lf 6376087639) (lf 98967321215016) (lf 12685025453)) (node (lf 66524279136297) (lf 7315742797) (lf 136354072559706) (lf 66524279136297))) (node (node (lf 10403094675) (lf 127556637982856) (lf 3162371) (lf 10403094675)) (node (lf 3557072931) (lf 14899929286) (lf 3424599) (lf 3557072931)) (node (lf 11745452199) (lf 141302345490653) (lf 123157382692916) (lf 11745452199)) (node (lf 33539064487979) (lf 1957999) (lf 138555109113976) (lf 33539064487979))) (node (node (lf 118208171532435) (lf 13758980293) (lf 3326221) (lf 118208171532435)) (node (lf 56628540153895) (lf 12765570287955625001034) (lf 3441003) (lf 56628540153895)) (node (lf 3691405331) (lf 195720318058532) (lf 123157785346106) (lf 3691405331)) (node (lf 11658900734477227884572) (lf 131407411994799) (lf 11658900734477227884572) (lf 11658900734477227884572))) (node (node (lf 6241361941) (lf 14966972615) (lf 3309867) (lf 6241361941)) (node (lf 10920724719606218145828) (lf 105180088500219139439820828) (lf 3424633) (lf 10920724719606218145828)) (node (lf 1499191) (lf 136904835915945) (lf 119860995244116) (lf 1499191)) (node (lf 105015844126878) (lf 2039929) (lf 105015844126878) (lf 105015844126878)))) (node (node (node (lf 1679517) (lf 15503843527) (lf 7449862207) (lf 1679517)) (node (lf 8191210140627843104918) (lf 6241820741) (lf 3350935) (lf 8191210140627843104918)) (node (lf 1433647) (lf 123710025195735) (lf 116559507521576) (lf 1433647)) (node (lf 8120639541) (lf 8389533805) (lf 131956428636256) (lf 8120639541))) (node (node (lf 3556941843) (lf 58829979639883) (lf 3227907) (lf 3556941843)) (node (lf 3557138469) (lf 6510272597) (lf 3277149) (lf 3557138469)) (node (lf 16040452263) (lf 1153045214564843680) (lf 136351522422836) (lf 16040452263)) (node (lf 11584825526706189451290) (lf 7584211023) (lf 11584825526706189451290) (lf 11584825526706189451290))) (node (node (lf 117658348609682) (lf 6376005711) (lf 3260687) (lf 117658348609682)) (node (lf 100617059377319) (lf 14967087323) (lf 3375473) (lf 100617059377319)) (node (lf 1482805) (lf 1612349146650951718) (lf 136351925076026) (lf 1482805)) (node (lf 1135011022429847708) (lf 1076488969238724782) (lf 1135011022429847708) (lf 1135011022429847708))) (node (node (lf 10805813397) (lf 1712209) (lf 3195187) (lf 10805813397)) (node (lf 8560081976655523119240) (lf 139103053766869) (lf 3219847) (lf 8560081976655523119240)) (node (lf 11437260579666835849238) (lf 16175145129) (lf 131955623329876) (lf 11437260579666835849238)) (node (lf 5570617411) (lf 17181909176) (lf 5570617411) (lf 5570617411))))) (node (node (node (node (lf 548883) (lf 5704818755) (lf 1925339) (lf 548883)) (node (lf 6375858207) (lf 1080987069898670284) (lf 3522869) (lf 6375858207)) (node (lf 1053944578930204834) (lf 139103053717709) (lf 3473789) (lf 1053944578930204834)) (node (lf 101167352037526) (lf 13355938164705535475754) (lf 126458199326806) (lf 101167352037526))) (node (node (lf 1433759) (lf 14027382981) (lf 141304224751857) (lf 1433759)) (node (lf 2886000675) (lf 14295793812) (lf 3227975) (lf 2886000675)) (node (lf 4228243499) (lf 122610245099727) (lf 136350717116456) (lf 4228243499)) (node (lf 136901614280873) (lf 8389500973) (lf 136354877866086) (lf 136901614280873))) (node (node (lf 117110136283283) (lf 5167996997) (lf 3547567) (lf 117110136283283)) (node (lf 99517413531813) (lf 991319) (lf 3457381) (lf 99517413531813)) (node (lf 1369155862660497452) (lf 811043) (lf 128655075131446) (lf 1369155862660497452)) (node (lf 33539064504349) (lf 7449927759) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 87421711769747) (lf 6375989319) (lf 3359011) (lf 87421711769747)) (node (lf 127005875298467) (lf 68725987057755) (lf 3359091) (lf 127005875298467)) (node (lf 11363446580124630417428) (lf 127558852591782) (lf 1835104) (lf 11363446580124630417428)) (node (lf 4228309039) (lf 141303419363537) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 1597587) (lf 117111747289283) (lf 2072701) (lf 1597587)) (node (lf 14966595743) (lf 5704933395) (lf 3473719) (lf 14966595743)) (node (lf 7315234853) (lf 6510338135) (lf 3408255) (lf 7315234853)) (node (lf 3825655861) (lf 7584194667) (lf 138552827412566) (lf 3825655861))) (node (node (lf 1812111379) (lf 14027366537) (lf 141304157634800) (lf 1812111379)) (node (lf 93469629776035) (lf 52232641470535) (lf 3178833) (lf 93469629776035)) (node (lf 7449600047) (lf 1843297) (lf 1474612) (lf 7449600047)) (node (lf 34638710399027) (lf 139104396091565) (lf 138554169589866) (lf 34638710399027))) (node (node (lf 1237015) (lf 6241755205) (lf 3244301) (lf 1237015)) (node (lf 30239321546787) (lf 991329) (lf 3457383) (lf 30239321546787)) (node (lf 3959857203) (lf 195720318304324) (lf 1523770) (lf 3959857203)) (node (lf 68723570810925) (lf 132507192058063) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 1946378261) (lf 14966989007) (lf 3408169) (lf 1946378261)) (node (lf 1384489) (lf 68725987057749) (lf 3252619) (lf 1384489)) (node (lf 103366442524820) (lf 16175145191) (lf 2031736) (lf 103366442524820)) (node (lf 105015911309471) (lf 811091) (lf 105015911309471) (lf 105015911309471)))) (node (node (node (lf 630829) (lf 1468220762757849154) (lf 208915598639164) (lf 630829)) (node (lf 12819095703) (lf 1744981) (lf 3277117) (lf 12819095703)) (node (lf 12684992677) (lf 6376087631) (lf 100066832859176) (lf 12684992677)) (node (lf 8120639543) (lf 7315742765) (lf 138553095848026) (lf 8120639543))) (node (node (lf 10403111059) (lf 127557309087880) (lf 3187075) (lf 10403111059)) (node (lf 29140078370853) (lf 14899929238) (lf 3359067) (lf 29140078370853)) (node (lf 12819226795) (lf 141302345490641) (lf 126455917625396) (lf 12819226795)) (node (lf 34638576115755) (lf 62129856929895) (lf 34638576115755) (lf 34638576115755))) (node (node (lf 118209782145171) (lf 14027432133) (lf 3162383) (lf 118209782145171)) (node (lf 10847144912193109418018) (lf 12765570287955625000986) (lf 3285391) (lf 10847144912193109418018)) (node (lf 3959840803) (lf 1892455) (lf 126456320278586) (lf 3959840803)) (node (lf 103916399665309) (lf 1080995317913796814) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 6241624093) (lf 16040714439) (lf 3178801) (lf 6241624093)) (node (lf 101716705222823) (lf 123709890978005) (lf 3449251) (lf 101716705222823)) (node (lf 11437260579666835947558) (lf 15638257833) (lf 123159530176596) (lf 11437260579666835947558)) (node (lf 4765294659) (lf 25233924152) (lf 4765294659) (lf 4765294659)))) (node (node (node (lf 1679533) (lf 15503909063) (lf 25636487262) (lf 1679533)) (node (lf 10805821596) (lf 121510330671253) (lf 3178821) (lf 10805821596)) (node (lf 3288719399) (lf 123710025195727) (lf 117659019165736) (lf 3288719399)) (node (lf 8120639529) (lf 7584194637) (lf 136354475212896) (lf 8120639529))) (node (node (lf 46732801122323) (lf 58829979607107) (lf 3350935) (lf 46732801122323)) (node (lf 10773132750418941878306) (lf 8120885333) (lf 3318163) (lf 10773132750418941878306)) (node (lf 16040583343) (lf 1153045214430625952) (lf 138550545711156) (lf 16040583343)) (node (lf 11584834533905444192282) (lf 7584210991) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 466965) (lf 7449747535) (lf 3293455) (lf 466965)) (node (lf 127005338443943) (lf 14967070923) (lf 3408241) (lf 127005338443943)) (node (lf 33538661834789) (lf 131407277777063) (lf 138550948364346) (lf 33538661834789)) (node (lf 1564735) (lf 1974385) (lf 1564735) (lf 1564735))) (node (node (lf 12684861589) (lf 1513262256791076940) (lf 3375413) (lf 12684861589)) (node (lf 10994520702001000833058) (lf 121510733455517) (lf 3375485) (lf 10994520702001000833058)) (node (lf 101717107859607) (lf 16712016041) (lf 136353669906516) (lf 101717107859607)) (node (lf 13356277955) (lf 16712007864) (lf 13356277955) (lf 13356277955))))) (node (node (node (node (lf 548899) (lf 5704884293) (lf 1925307) (lf 548899)) (node (lf 10805829787) (lf 5839167571) (lf 3359031) (lf 10805829787)) (node (lf 3020251173) (lf 139103053717661) (lf 3539325) (lf 3020251173)) (node (lf 104465886920854) (lf 13355929156955920744490) (lf 128657222615126) (lf 104465886920854))) (node (node (lf 1695903) (lf 15637995717) (lf 141304224751841) (lf 1695903)) (node (lf 87650737709102135901454371) (lf 6376054867) (lf 3342663) (lf 87650737709102135901454371)) (node (lf 7449468971) (lf 122610245099679) (lf 138549740404776) (lf 7449468971)) (node (lf 101717040857256) (lf 132507057873101) (lf 138553901154406) (lf 101717040857256))) (node (node (lf 117110136348821) (lf 6241755211) (lf 3383707) (lf 117110136348821)) (node (lf 94569275629730) (lf 8120967253) (lf 3359079) (lf 94569275629730)) (node (lf 132503030833321) (lf 7181492323) (lf 131953610063926) (lf 132503030833321)) (node (lf 68723570860085) (lf 7449927727) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 120407194837147) (lf 7449862223) (lf 3227941) (lf 120407194837147)) (node (lf 127005875364007) (lf 68725718605909) (lf 3391859) (lf 127005875364007)) (node (lf 11363464594523139899412) (lf 1071984270166769830) (lf 1884262) (lf 11363464594523139899412)) (node (lf 4228309023) (lf 141303419363505) (lf 4228309023) (lf 4228309023)))) (node (node (node (lf 1597603) (lf 14295867589) (lf 68726792364093) (lf 1597603)) (node (lf 10671579287) (lf 6107619411) (lf 3359035) (lf 10671579287)) (node (lf 11879686315) (lf 6510338127) (lf 3441023) (lf 11879686315)) (node (lf 66524279136309) (lf 68727060930667) (lf 123159932829786) (lf 66524279136309))) (node (node (lf 5570256915) (lf 127557309087940) (lf 141304157634784) (lf 5570256915)) (node (lf 1351717) (lf 12617996332616565440534) (lf 3211601) (lf 1351717)) (node (lf 12819243183) (lf 6510338141) (lf 116560312827956) (lf 12819243183)) (node (lf 34638710399019) (lf 1135039063399416012) (lf 136355548954736) (lf 34638710399019))) (node (node (lf 5838921751) (lf 7315497029) (lf 3260685) (lf 5838921751)) (node (lf 56627600613411) (lf 1794139) (lf 3359083) (lf 56627600613411)) (node (lf 3959873587) (lf 195720318304292) (lf 116560715481146) (lf 3959873587)) (node (lf 68723570810909) (lf 132507192058031) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 6241361947) (lf 13893198023) (lf 3457321) (lf 6241361947)) (node (lf 26940786663461) (lf 68725987057741) (lf 3375481) (lf 26940786663461)) (node (lf 101167217803412) (lf 132506789404841) (lf 2064508) (lf 101167217803412)) (node (lf 105015844192430) (lf 811059) (lf 105015844192430) (lf 105015844192430)))) (node (node (node (lf 147339658756124) (lf 15503777987) (lf 17249050861) (lf 147339658756124)) (node (lf 14966579351) (lf 51132995625029) (lf 3309885) (lf 14966579351)) (node (lf 15906349229) (lf 6376087583) (lf 102265856147496) (lf 15906349229)) (node (lf 3825639465) (lf 68726792478797) (lf 126458870415456) (lf 3825639465))) (node (node (lf 84672462880915) (lf 127557309071496) (lf 3195139) (lf 84672462880915)) (node (lf 3020234789) (lf 14430027926) (lf 3391835) (lf 3020234789)) (node (lf 16040452267) (lf 1153045214564942032) (lf 128654940913716) (lf 16040452267)) (node (lf 11584834534455804051498) (lf 7584211051) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 118209782210711) (lf 14832771277) (lf 3211535) (lf 118209782210711)) (node (lf 100616656707747) (lf 12765570287955624935450) (lf 3309935) (lf 100616656707747)) (node (lf 3959840787) (lf 1612349146651181126) (lf 128655343566906) (lf 3959840787)) (node (lf 139100905971885) (lf 1080995317913796782) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 10805813403) (lf 16040845519) (lf 3211569) (lf 10805813403)) (node (lf 101716168335497) (lf 123709890977949) (lf 3473785) (lf 101716168335497)) (node (lf 11437260579666835947542) (lf 16712081641) (lf 126458065109076) (lf 11437260579666835947542)) (node (lf 5033730115) (lf 141303956185273) (lf 5033730115) (lf 5033730115)))) (node (node (node (lf 13691617436) (lf 118211393151171) (lf 25636487230) (lf 13691617436)) (node (lf 15033704604) (lf 14765695172) (lf 3195205) (lf 15033704604)) (node (lf 4228259887) (lf 123710025195679) (lf 123156577386536) (lf 4228259887)) (node (lf 101717107974313) (lf 68727060930637) (lf 138553498501216) (lf 101717107974313))) (node (node (lf 3557007381) (lf 12175256455500821782594) (lf 3416479) (lf 3557007381)) (node (lf 95119098552483) (lf 712789) (lf 3375461) (lf 95119098552483)) (node (lf 8781505959783715651750) (lf 843875) (lf 102266795671606) (lf 8781505959783715651750)) (node (lf 855787295844155546) (lf 7449960551) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 50031738740763) (lf 5302214727) (lf 3326223) (lf 50031738740763)) (node (lf 127005875314855) (lf 999920078253801626) (lf 3441009) (lf 127005875314855)) (node (lf 33538661720085) (lf 131407143297191) (lf 1736788) (lf 33538661720085)) (node (lf 4228341815) (lf 1657386792662171728) (lf 4228341815) (lf 4228341815))) (node (node (lf 14832345237) (lf 15101206735) (lf 3391797) (lf 14832345237)) (node (lf 10994736874783114616866) (lf 123709890928845) (lf 3391869) (lf 10994736874783114616866)) (node (lf 105015642742935) (lf 1117024664621465768) (lf 138552693194836) (lf 105015642742935)) (node (lf 13624713411) (lf 2072811) (lf 13624713411) (lf 13624713411))))) (node (node (node (node (lf 141841429446674) (lf 1459212463857246274) (lf 1794235) (lf 141841429446674)) (node (lf 10805829783) (lf 6107603027) (lf 3408183) (lf 10805829783)) (node (lf 7315234859) (lf 1826911) (lf 3359103) (lf 7315234859)) (node (lf 1515577) (lf 13355938164155175485482) (lf 131955757547606) (lf 1515577))) (node (node (lf 1695919) (lf 13356277897) (lf 141304224686305) (lf 1695919)) (node (lf 11208532131) (lf 5839151127) (lf 3162443) (lf 11208532131)) (node (lf 4228243495) (lf 1008928926708908190) (lf 100067638165556) (lf 4228243495)) (node (lf 136351858475176) (lf 132507057873069) (lf 131957099724906) (lf 136351858475176))) (node (node (lf 98966516703378) (lf 5436448837) (lf 3178765) (lf 98966516703378)) (node (lf 98967590600869) (lf 794709) (lf 3408231) (lf 98967590600869)) (node (lf 131953275011240) (lf 6913024035) (lf 136351656640566) (lf 131953275011240)) (node (lf 68723570860077) (lf 110620845065368920025317422) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 120407194820755) (lf 14027448523) (lf 3211559) (lf 120407194820755)) (node (lf 1035923583082487970) (lf 68725718605901) (lf 3424627) (lf 1035923583082487970)) (node (lf 101716973625493) (lf 130857387475110) (lf 1917034) (lf 101716973625493)) (node (lf 11732412989545260630046) (lf 8892402629997261095088) (lf 11732412989545260630046) (lf 11732412989545260630046)))) (node (node (node (lf 13020446866) (lf 116561924366530) (lf 208915598770268) (lf 13020446866)) (node (lf 12819095707) (lf 6107586627) (lf 3391803) (lf 12819095707)) (node (lf 11879686309) (lf 6510338079) (lf 3473791) (lf 11879686309)) (node (lf 3825655849) (lf 8389501035) (lf 126458467762266) (lf 3825655849))) (node (node (lf 10134659219) (lf 114362498449544) (lf 141304157569248) (lf 10134659219)) (node (lf 29139809902627) (lf 122609976533143) (lf 3342673) (lf 29139809902627)) (node (lf 16040468655) (lf 53332690051153) (lf 117659824472116) (lf 16040468655)) (node (lf 34638710399003) (lf 1135039063399415980) (lf 138554572243056) (lf 34638710399003))) (node (node (lf 100615985488019) (lf 7315628109) (lf 3293453) (lf 100615985488019)) (node (lf 56628003282983) (lf 51133398278171) (lf 3391851) (lf 56628003282983)) (node (lf 3691405347) (lf 195719646969892) (lf 117660227125306) (lf 3691405347)) (node (lf 11658617006051033448476) (lf 131407411994831) (lf 11658617006051033448476) (lf 11658617006051033448476))) (node (node (lf 4093878293) (lf 16040714443) (lf 3195179) (lf 4093878293)) (node (lf 31338833174565) (lf 68725987057693) (lf 3408249) (lf 31338833174565)) (node (lf 103366241058964) (lf 16712016103) (lf 117661971955796) (lf 103366241058964)) (node (lf 105015844192414) (lf 203416228479026) (lf 105015844192414) (lf 105015844192414)))) (node (node (node (lf 1417373) (lf 14430101703) (lf 1153060608667254972) (lf 1417373)) (node (lf 14966841503) (lf 46734814781461) (lf 3277119) (lf 14966841503)) (node (lf 8707709976289488486564) (lf 6376054815) (lf 1376296) (lf 8707709976289488486564)) (node (lf 66524279119913) (lf 68726792478765) (lf 128657893703776) (lf 66524279119913))) (node (node (lf 1220629) (lf 58829979623499) (lf 3219847) (lf 1220629)) (node (lf 3557105701) (lf 122060220711062) (lf 3440987) (lf 3557105701)) (node (lf 12819226791) (lf 1013431976714698912) (lf 131953475846196) (lf 12819226791)) (node (lf 11584834534455804051482) (lf 7584211047) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 100066162565266) (lf 14832738501) (lf 3244303) (lf 100066162565266)) (node (lf 127004935774371) (lf 12765570287405265141786) (lf 3342703) (lf 127004935774371)) (node (lf 92484965266054652776169490) (lf 1612349146651181094) (lf 131953878499386) (lf 92484965266054652776169490)) (node (lf 139100905971869) (lf 1080995317913600174) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 10537361557) (lf 8781650092566125297862) (lf 3309873) (lf 10537361557)) (node (lf 8560118009301034123428) (lf 121510733455565) (lf 3187075) (lf 8560118009301034123428)) (node (lf 11437233557518980268054) (lf 136905372803241) (lf 128657088397396) (lf 11437233557518980268054)) (node (lf 5033746499) (lf 17181909224) (lf 5033746499) (lf 5033746499)))) (node (node (node (lf 385055) (lf 127008023044291) (lf 25636356158) (lf 385055)) (node (lf 1335331) (lf 120960574849172) (lf 3227973) (lf 1335331)) (node (lf 7449485359) (lf 123710025162959) (lf 126455112319016) (lf 7449485359)) (node (lf 136901614297269) (lf 68727060930605) (lf 128658296356966) (lf 136901614297269))) (node (node (lf 5704687637) (lf 120410416455883) (lf 3449251) (lf 5704687637)) (node (lf 99517145063587) (lf 8120967255) (lf 3391845) (lf 99517145063587)) (node (lf 62125695672361) (lf 876643) (lf 1490998) (lf 62125695672361)) (node (lf 1548349) (lf 61030076833871) (lf 1548349) (lf 1548349))) (node (node (lf 10404224882845128286226) (lf 6375989323) (lf 3195163) (lf 10404224882845128286226)) (node (lf 100617059360931) (lf 1810525) (lf 3457393) (lf 100617059360931)) (node (lf 11363464596172608782372) (lf 130857454854342) (lf 1753174) (lf 11363464596172608782372)) (node (lf 4228341807) (lf 1657386792662171696) (lf 4228341807) (lf 4228341807))) (node (node (lf 4228112411) (lf 16174948559) (lf 3424565) (lf 4228112411)) (node (lf 96218878664867) (lf 139103322218709) (lf 3416479) (lf 96218878664867)) (node (lf 104465954168998) (lf 1925227) (lf 119861129461846) (lf 104465954168998)) (node (lf 13624729795) (lf 2072795) (lf 13624729795) (lf 13624729795))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ec2c482b90b35 0xb1415d85808573 0x15bc15f85728b67 0x140215cc2b90b66) (w 0x16d620785b3887e 0x11522dbc4550041 0x1c010843509f2 0x16ee10d82b08b73)) (q (w 0x12122dec1dd0839 0x10c400344858a12 0x16fe1d983568863 0x542e0c4370891) (w 0x1a2e2c4550b87 0x3440b945c7886a 0x172e02681748b93 0x132a261c4410985))) (q (q (w 0x122e24585cd89c2 0x12fc2e7c4ff09dd 0x174e100834e8ba3 0x13322eac13b0051) (w 0xe3c1c044cd8a12 0xe2c1c145d7867e 0x9cc2ea45d9867e 0x129c27b849a8bab)) (q (w 0x10d41a080068937 0xcf41a645db886e 0x177e28484c48bbb 0x17860a581c502bd) (w 0x60a2f1c42907ed 0x173c23e45e5833e 0x128e27584a28b9f 0x14322f3c21b06c5)))) (q (q (q (w 0x86c15a45e989e6 0x1236222848c8bd7 0xcf41a745ed836a 0x17be277843d097e) (w 0x13b22f8c2e30825 0x142428345f38bbe 0x12022fbc4ed0beb 0x68c1fd45f98986)) (q (w 0x17f60ce81828bf7 0x13bc27f847d02c5 0x110e22184828bff 0x11ea241c309083d) (w 0x13fc27e4601890a 0x1114283841a89fb 0x82e105829c8c07 0xfbc23d850909c5))) (q (q (w 0x1106220846c8c0b 0x11b62228507083d 0x115422fc4f908bd 0x1072303c02100c2) (w 0x17ea304c41f04ca 0x13c41f9460b86f6 0x13b41f9460d887e 0x13c2307c507088a)) (q (w 0x83414e4611887e 0xade10d82b68c27 0x107230ac37507ed 0xeac00e45e98bd2) (w 0x185e27f84be8757 0x11f230cc60f0835 0x17fc1f9461b89fe 0x96e12d841a8bff))))) (q (q (q (q (w 0xfda30ec19f07f1 0x4dc014461f86d2 0x188e10d835e8c43 0xd5a312c30b083d) (w 0xd52313c33d076e 0x18ae1db8629867a 0xeaa2d9c5b308fd 0x17d425e43a98752)) (q (w 0x18b61e1841a8757 0x106a317c14902c5 0x7140db46318756 0x8421d845c8c67) (w 0x96e12c825a8877 0x125a22ec3990821 0x840f3845909a6 0x11662ef84bc83cf))) (q (q (w 0x13ea24bc4f30961 0x61c1fc44b18bea 0x111428384208c6b 0xfca31bc4bd076e) (w 0x11f421e863989de 0x18ee10c835e88fb 0xb7231ec257041d 0x3841b0406580ca)) (q (w 0x944107463f879a 0x13dc253464183fa 0x116c25d84d4894f 0x130222dc021078e) (w 0x190e1a584d58b6a 0x103a322c03f02c1 0x10cc2184647871e 0x10ce2da84f08863)))) (q (q (q (w 0xd7a223c4470029 0x171401044f186e6 0x10dc10185c68b6b 0x10d627c8434886f) (w 0xcfc2e2c38b0695 0x5cc2f484888b8f 0x19261c784108bd3 0x5a2325c3bd06ad)) (q (w 0x3b41ef464d833e 0x193e185841a81db 0xef41aa4651876a 0x111425e834c8ca7) (w 0xcfc1a645078a0e 0x10f425f834c8cab 0x141c20d443d89de 0x38c1b344bf876a))) (q (q (w 0xcfc1c584be8a0f 0x195e1da841a897f 0x104a32cc0b702c5 0x138c1f7465b837e) (w 0xdbc1fb44e3888a 0x197e27984c88cbb 0x13cc24446618a1a 0x58a331c50d0913)) (q (w 0xdbc1194665807e 0xe241a546678436 0x10fc286841a8cd3 0x2dc2ee443f8992) (w 0xdc10082a28993 0xecc1a283548cd7 0x19b616c83268767 0x104c337c60d0a01)))))) (q (q (q (q (q (w 0x19ce21983f28ce3 0x103c33ac4b10835 0x136628484d88cef 0x10ca33cc5df09f5) (w 0x103a219c3f30732 0x1116262844509f6 0x103a33dc1c50825 0x132c1aa438d871a)) (q (w 0x115c01044cb89c2 0x19f61c5865488af 0x5fa26fc4e109bd 0x35c1b044e183b6) (w 0x1a061cc83dc8cff 0x11161cc84450c55 0x143a341c1a507f5 0x13cc26044cb8996))) (q (q (w 0x1a160a5815e8983 0x11661aa84590695 0x57a343c1fd0481 0x13dc22945f98bf2) (w 0xcf419f859e88a7 0x2dc2fc84c889ef 0x52c0a4853c8bf3 0x139627283ee8d13)) (q (w 0x5b40b4807b0091 0xc14181801c8d17 0x173e2e7815e860b 0x132e1f684cb0839) (w 0xc5e0f28317083d 0x7b60f7802303d9 0x14fa0f7c0e30309 0xff42bb468d8b7a)))) (q (q (q (w 0x3740bf468f8afa 0xd441a082068d23 0x6c1d74693869a 0xcf41ab43ad875a) (w 0x15be161856e875f 0x8ba262c4d90989 0x9e6100821104f2 0x84420d83070561)) (q (w 0x1a56165857289b3 0x1a5e18483bd0835 0x103a34cc37307f5 0x13e424e469b85c6) (w 0x127e275849e893b 0x11d20fcc1f90425 0x17060a080150b82 0x13c221ac435000d))) (q (q (w 0x12ec227469d8436 0x1c40b0444f802a 0xf40e6816080e3 0x12ee187841e807b) (w 0x1a7e095812902e5 0x7340e582ed0029 0x104a350c411081e 0x1a9617786a3839a)) (q (w 0x72229c4530041 0x521d2c3a5074e 0x11243508397072a 0xf04010845509f2) (w 0x13fc26740218d4a 0xe5e279847e872b 0x1a1a1d3c50d0c49 0xcf422c425184a2))))) (q (q (q (q (w 0x1e21c80068893 0x5221cc44d0029 0x114400a444b8896 0x29623180a4802b) (w 0xfba0abc47902ad 0x139c1f7444d89d2 0x114628484b287df 0x123a052c5090149)) (q (w 0x13fc25a445589fe 0x118e27f84e488b3 0x11ba1f7c4f307dd 0x13e4254446f89f2) (w 0x55e27c815688f3 0x1a232c4eb08c9 0x134c21c400789d6 0x5624c80148873))) (q (q (w 0x31223fc36f07f5 0x44e0b6816b0226 0x2dc2f0448f8086 0x12a62d984108933) (w 0x12ce0e283990932 0x12d62cd82c10b11 0xa72247c009091d 0x160203ec2a300fa)) (q (w 0x14e2267c2cb0586 0x134e29185590966 0x8ba25ac4cf0969 0x25402c44e58412) (w 0x13a60ee841e89cf 0x13ae1cc838f0b4d 0xd2a279c33f0695 0x13fe27b84f9871e)))) (q (q (q (w 0x13a42a286570a85 0x1786274853e8a13 0x152a312c1dd0a7d 0xd1432546878bc2) (w 0x38607083668c97 0x1a8609a81390155 0x144a353c38f0a85 0x8ca289c1930336)) (q (w 0x5ca354c26b04e2 0xc2c2bf46ab829a 0xc442c0457f8612 0x14aa2bfc57f0b1a) (w 0x16da356c517032e 0xfc32c445f88be 0x1ac616385808d5f 0x165202fc45f00bd))) (q (q (w 0x195c1de85990c3e 0xcfc231850b0836 0xb040a583fd0b2e 0xb04298445f851a) (w 0x167222fc45f0d67 0x157c2b0845f0582 0xcfc231445f8afe 0x1ad60cb83f28aff)) (q (w 0x1ade0f081df0b69 0x12d215fc2bf0b15 0x7740ba445f88be 0x129e25384468d73) (w 0x57a35dc0d10c95 0xc9a059c1c10166 0x17ac3118275012a 0x3342dc46bd8b76))))))) (q (q (q (q (q (q (w 0x19ac0b146bf819e 0x19ae30b861b069e 0x19aa360c36b0d79 0x13bc19f86c3816e) (w 0x1b160cb814b07e6 0x2dc19f814b0cd5 0x1b042d146c7832a 0x18542d046c18b5a)) (q (w 0x106c1de86c10cba 0x2dc25f86c70a16 0x16ec2c744bf8d8a 0x61c33584c70ca6) (w 0x2dc15883f90422 0xc1c1848591067e 0x117c0a586c5097e 0x1ab41f944bf8a2e))) (q (q (w 0x1b061fe85668b1f 0xcf433546c58ada 0x9342e1466b816e 0x1324316834f0b6e) (w 0x1b12126c0b7067a 0xa4400344bf897e 0x1b160cd83f28993 0xaca25fc4bf0a55)) (q (w 0x158a363c3070096 0xa2c21844bf897e 0xb1c2ae42898512 0x18ae108862a8517) (w 0xa5e1f58297069d 0x65c059c14b0165 0x1b2e25f828a8d93 0x2dc31a814b0cc9)))) (q (q (q (w 0xcf432e85948ccb 0x52c332847b09c6 0xed42de46658a3a 0x163414386648d9b) (w 0x199625f86cb0ae6 0xdac367c3c906bd 0xe6c2cc86d18436 0x10c4223820506a2)) (q (w 0x10401d85950b2e 0xd041a1833d067e 0x186c23186c902c6 0x2dc1f984ef0c2e) (w 0x166c0cb82870296 0x15cc28e858d0cca 0x10625f845f0d96 0x10429882c70a59))) (q (q (w 0xbe41504041897e 0x117e0928606840b 0x10425fc3ff0ad9 0x58401b82a08083) (w 0x2dc1a84573872e 0x2dc23e86848b1b 0xcfc1c8838288fb 0x58403581b68723)) (q (w 0x159c1da856880d7 0x19961db85648c0f 0x47e08f812901e1 0x4a60b1833f0c09) (w 0x1432302c3bd0b2d 0xd0c2ed45738ae6 0xd3c0a984368bb7 0xd9a21bc5db09c6))))) (q (q (q (q (w 0xdac31146cb8436 0x1b561cb84988da7 0x1b6633d86d78a02 0x158a36dc5cd0899) (w 0x65c23e46dd858e 0x41c2f6847a8dbf 0x1b5424841078166 0x52c0e28125036a)) (q (w 0x17b636a850c8923 0x182370c3a30b85 0x58421c802b08c2 0x168a059c14b0166) (w 0x170c2db862d0da6 0xec426983a30b5a 0xb2c19684b50836 0x7840d482ed0822))) (q (q (w 0x71433d86a503be 0x134e36b86d50a1a 0x71420886a50dc1 0x7842db867b05da) (w 0x18542b446d783be 0xcb420d86d70772 0x1b54280850d0cf6 0x145c020819509a6)) (q (w 0x41e0a5810689a7 0xe5c22a80b3036d 0x124420e850d0a16 0xbb408385c30b6e) (w 0x52c0e2867b0822 0x117a059c30d061e 0x6dc0da841d0072 0xe5c24685f502c2)))) (q (q (q (w 0x2cc083c50109f6 0xc34187814b038a 0x1a942d9803c8167 0x52c2f6841f0166) (w 0x1234035403d859a 0x1a9428084fb072e 0xf60ca803c80d7 0x1aa059c32d0cf5)) (q (w 0x107a035c14b038a 0x19ec16f80b30ae6 0x2ca196c14b038a 0x714187830d020e) (w 0x3f2059c06b0296 0x11840308649003e 0xbb4227843908e2 0x6d408280a10056))) (q (q (w 0x1a140b0867b036e 0x142c1cb84fd08aa 0x1ac059841f0a1a 0x148a035c14b038a) (w 0x61c059c19907f2 0x104269803d00d6 0x10e425c403d859a 0xf42b1406b85e2)) (q (w 0x41e258841e807b 0x141433d82e30ac1 0x104178c4990886 0xf628b8563007a) (w 0xf40c380b3032a 0x1061d18410807b 0x53435c40b3838e 0xf601e852a88bf)))))) (q (q (q (q (q (w 0x12360f081df0b6d 0x1c2248c0370cb1 0xa82038c14b0386 0xc402344918922) (w 0x37c0bf44b980ee 0x15ce072836689a7 0xb5a2d9c2cb0ad5 0x158a122c2d3048a)) (q (w 0x7742e545b38b66 0x15ec163859a8bdb 0x90613682408b37 0x7ec16e80190806) (w 0xa8414e84b9008e 0xc2432b86c083f7 0x1ae621185610ad2 0x157a134c2690505))) (q (q (w 0x1b5e35e86d58582 0x1b5c335c66b0ac9 0x1b5e28581950296 0x52c36b836f0cd5) (w 0x16cc35c850b032a 0xf625f856d007a 0x84a25fc14b0cb1 0xf414545b38942)) (q (w 0x71422e403d8a2e 0xa8401781fa88bb 0x65425941fb8566 0x4fc1cf83de8967) (w 0x842018566827f 0x77c0f084430a0a 0x65424c847b0c06 0xcb2010c19505e2)))) (q (q (q (w 0x8420f850b09fa 0xb7c36c4021832a 0x157c15881fb032a 0xc1c184830b0ac2) (w 0x1912010c03d0042 0x19ec2808397032a 0x7140a5855d05d6 0x158c28b803d0042)) (q (w 0xd1c06683568043 0xbc6010852a807b 0x189c1cc80ed0bb9 0xcb61cf841081db) (w 0x72420941c7838e 0xda41fd434785de 0x7ee0fd82b0873f 0x58c1a680390bb5))) (q (q (w 0x70c35b80b70736 0x185c30d86c908fa 0xee41f9848d09de 0x106c2b586ad0ad2) (w 0x163c2b5439b8296 0xe6e1cd850d0c22 0x143430886b50ad5 0x162a1cdc39b083e)) (q (w 0x18ac2b244438b76 0xb0c2af85bb0562 0x15ac1f984f50b9a 0x157a23dc195060e) (w 0x15a2282c5650b76 0x65c2b5447b88f6 0xe6e23d839a8c07 0x11ee0a582ff0921))))) (q (q (q (q (w 0x1072248c3ff0ae1 0xbfc150462b876a 0x196603c833a8c8b 0x19ae0ef83bb0839) (w 0x1462226c4c30899 0xeac32b45198576 0xa235ac5c70cf7 0x145a35cc321063e)) (q (w 0x2dc33e439b8736 0xa82360c6c10cfb 0x52c35746c985e6 0x1b0223dc47b0aba) (w 0x18d423d84810986 0xbc42b68569084a 0x1ada1cdc5170736 0x15a223dc2e705d2))) (q (q (w 0x3f21cdc39b0966 0x145a082c0a1020a 0xbcc2c944818736 0x174c14f44b385fe) (w 0x3c22c9c3eb053f 0x11d42e9c0d30286 0x118c2ed834308ce 0x185c1ed84b30b26)) (q (w 0x12ce27a844109de 0x12fa248c4910af9 0x13bc30d84bf832e 0x57412684b28b27) (w 0x12442c980370072 0x77c0ee81e10296 0x185c0e081c3032e 0xa7c347403989de)))) (q (q (q (w 0xb7c25f803702ba 0x98416b82d507d6 0x106c25b81af0782 0x93c16a415d8a1a) (w 0x1afc1e38237070a 0xa3c21a80af014a 0x135c12283eb0522 0x57424686b70876)) (q (w 0x13b430b861b0072 0x7841ed814b09de 0x6bc0e081c303be 0x106c26884b7035a) (w 0x18340cb83f30a1a 0x9d41ec4039832e 0xbc401c847c814b 0x15b201cc1970902))) (q (q (w 0x186c0b180370c8a 0x52c05b83f309de 0xe4435b40af832e 0xff42b885770626) (w 0x13bc1ca841907fe 0x70c0e081ad07e6 0x2bc23e857d032e 0xe617881970072)) (q (w 0x15aa057c02f008d 0xa1c16940398072 0xd0c19e85d282bb 0x10dc231846708ea) (w 0x11040b1803b052e 0x13d427686170c36 0x52c05b83f309de 0x7741ed81c1032e)))))))) (q (q (q (q (q (q (q (w 0xee0cb847d03be 0x16a414380b70251 0x6541ff83fd0b22 0xe401d85b1007e) (w 0x106a01cc4810296 0x10a430a403b8626 0x6b6100829c8253 0x120417881290071)) (q (w 0x180c23e856a8073 0xd8201cc039038a 0xd142df41af8792 0x98c04185b68387) (w 0x189c26283de83bf 0xedc1cc8127023a 0x9162e181de846f 0x92c08d80730b81))) (q (q (w 0x103c20883df0212 0x17741a5862701da 0x130432f84fd09be 0xe64286850b0a1e) (w 0x9ea076c3b7067a 0x7cc12382130616 0xcbc13d411b84c6 0x130c281840f0492)) (q (w 0x12ac252811b0696 0xe641ee84530876 0x107411b8083067a 0xedc076841b04c6) (w 0x8de0cf817e8237 0x92c24e8299040d 0x12841548212848f 0xd2c20781f3048e)))) (q (q (q (w 0x137426d84c109fa 0xcf41cc82630236 0x46e1db80ed0836 0x96c19784af04f5) (w 0xf740398109002a 0x13f426e85dd0822 0x131c32f824b0c2e 0x46c1aa8449088a)) (q (w 0xcf41db80ed0836 0x72c02040158732 0x3b606484e08083 0x81a08dc44d0695) (w 0x22c04d41f38486 0xd341f6815e8117 0xcfc226867c8427 0x48405180fa848f))) (q (q (w 0x7540eb801c8147 0x2e605c86548243 0x75611882690469 0x10c20ebc4a902c1) (w 0xfca124c3410686 0x8d2126c0b7087a 0x1a7c20e42358502 0xc3420d41e383c6)) (q (w 0x78425d425b8772 0x10e424981ce84d3 0xa5e0fa823c839f 0x103a14cc1cb0659) (w 0x20420f429f8496 0xb5a040c1e502ea 0xed42ec417584c2 0xb56131835483cb))))) (q (q (q (q (w 0x39a186c4290c3d 0xc4420f432d826e 0xe161de841c865f 0x195a1e3c315083d) (w 0xddc2f143d98622 0x106602a818087bf 0x6340a485cf07e5 0x10ee188841a886f)) (q (w 0x10f61f985d10b8d 0x16ec2f5809500ad 0x113606d8360888b 0xb4403f806d00bd) (w 0x1d4034405f85ae 0x1b616e8407010a 0x118a16bc28f0991 0x68c00844678692))) (q (q (w 0xe740e4844688eb 0x17ea1cec40f0826 0x45400e447d86e2 0x1ee0b6816900f6) (w 0x4560c1832d0301 0x13fa196c38b0701 0xd32246c38f09aa 0xbc3454491871e)) (q (w 0x9941ee449382da 0xb9c2e1425984b2 0xddc2fd426585d2 0x129605380c48943) (w 0x2b40b444a982fe 0xcfc324834d037e 0x185c1a544ab871e 0x107409383ae895f)))) (q (q (q (w 0x5240bb44b3878a 0x12de104829c82ef 0x29e00480a70d15 0x84e30b861b0425) (w 0x75a25dc1c50821 0x2408a44bf838a 0x1aaa249c68b0926 0x18ec01444c383ba)) (q (w 0x7ce0fa81f2898b 0xcb20fac3450ca5 0x65c126432d867e 0x12060ac8480849b) (w 0xf5201cc0eb0071 0x2e21e9c3d3004e 0xdfc27f40b98726 0x860ac802086ff))) (q (q (w 0xe21cdc0eb0735 0x154159403982b2 0x132609c802887ab 0x5fa268c0930ba9) (w 0x1b6c1d944d581b2 0x135e19e834a8767 0x145226dc03300d1 0x53429344e1816e)) (q (w 0xcfc27c44ff8a52 0x4ac130845a89f3 0x114420f841b05a2 0x19d4323445b8bea) (w 0x118c28584208a07 0x15c610881f48843 0x3a29bc0150a6d 0xef429a459180a2)))))) (q (q (q (q (q (w 0xc7c10b82b08b27 0x170603c809a8b7f 0x16226dc08d09b5 0xdcc2f345cf8016) (w 0x176e1b883608ba7 0xbf617e83010039 0xd822eec02f00ad 0x13460c1836309a2)) (q (w 0x12422f3c2eb0c8d 0xbdc00e4491867e 0x69c0b442f785f6 0x180e337841085f7) (w 0x114c2db82650739 0x71c20f8609062a 0x17d433584ef09fa 0x114c1ce426589da))) (q (q (w 0x71e0f081c708f6 0x9940e383b90075 0x13b427e85f50cd6 0x6c41c1403b89de) (w 0x1434285839507de 0xef421f864a8363 0x996072817e838f 0x22e19d808b0669)) (q (w 0x1ea0c9c1930a7d 0x6841fd4315833a 0x3740c1438386f6 0x10fe1b98364873b) (w 0x11ee1b080e50989 0x312262c4fd0d35 0x18263458049002e 0xa21cec19d0739)))) (q (q (q (w 0x67434846158442 0x1196232844a8c3f 0xf3e1e883cf0051 0x13962dd826b09c9) (w 0x189e151807d008d 0x138a21fc21b087d 0xd141d9463582aa 0xebc2f983f28767)) (q (w 0x18ee2e083368be7 0x194e17982810d92 0x19562c385c70b09 0x19ae2bb86b50af1) (w 0x1a2e2d786b50b55 0x1a3e191831b0571 0x107c34fc3ab0695 0x143426083508d5f))) (q (q (w 0x16ac0e385a48d7f 0xd2c1d586508d83 0x162c2d5859d0716 0xc2c2cc46518b5e) (w 0x13041a746d78b0e 0x1b6e19a82b88db3 0x16c41c283ab06fd 0x932370c5a90b46)) (q (w 0x13e42d846e3871e 0x2dc29046e58b52 0x13dc1a7837f0a6a 0x107a374c4c10dcf) (w 0x1ba637486eb8a1a 0x1b6637584f70db1 0x7c2357c4eb0d5d 0x101c375c027004a))))) (q (q (q (q (w 0x1bbe11282b08ddb 0x18ca378c5c70b55 0x13ac1a546338296 0x1bc637885ae8de7) (w 0xbc42ad46f38de6 0x1de03b80688deb 0xbc42a980150aad 0x155237ac6f50def)) (q (w 0x842ad85150dc6 0x188409980aa8043 0x23c16e46e38052 0x1b8e37186f9812e) (w 0x1b82236c46d0979 0x11b41a746fb8576 0x2b40ed86d88dfb 0xc1c37e46d9860e))) (q (q (w 0x38427b80ad0dfb 0xa409d81db0052 0x2403482dd0806 0x190437c80190dc6) (w 0x8940068201041e 0xe6c29c400d8dda 0x1b8e164854c8a73 0xaa42bb81f50ae9)) (q (w 0x177c20f855f0df6 0x13dc1a784bd0bea 0x1bee0c983f28df3 0x16ba2c4c2bd0b11) (w 0x1bfe27585ab0716 0x107c28684c10de5 0x1c0618384f70de7 0x382006c4070019)))) (q (q (q (w 0xa82381c13b044a 0x1b62382c2dd00ee 0x94438287030402 0x4cc05580090dda) (w 0x100c0068023026e 0xb742018250801b 0xa236cc097011e 0x101c37686d9001a)) (q (w 0x6400d81d8801b 0x157c15d85768ddb 0x15f2382c4ab0e07 0x61c2af87050576) (w 0x142c30884fd07e6 0x11b420f83190a1a 0x1c1e1ff86e1060e 0x1c1c384c06d066d))) (q (q (w 0x2c11483e9085a 0xffc3208201041e 0x5ba385c22506ce 0x136c01885fd018a) (w 0x1c1c16e44db80d2 0x1bb41f4842d09b6 0x1c2c00c801b04a6 0x190400681db0402)) (q (w 0xd9c1ff812d0046 0x7b411281370276 0x185c373856c801b 0x136e35683f309de) (w 0x8041ff83790dc2 0x15f4162859c8bfb 0x76c00685fc8dcf 0x89409b813b06ce))))))) (q (q (q (q (q (q (w 0x10ac15886da801b 0x1b6e18386f28bfb 0x13dc1ff81db0bfa 0x17f609b813b06ce) (w 0x17f2379c0150b59 0x8941148201001a 0x1bda2fec375001b 0x13dc21786510c3a)) (q (w 0x1b401981828def 0x1bdc19a833707ea 0x10421fac2dd0562 0x17142d746f789d6) (w 0x2b432647078b56 0xdec36d83f48c9b 0x8a432081db0402 0x4ec1b384f707fe))) (q (q (w 0x17f40f68225026e 0xcc02c400d801a 0x1de01880768067 0xaec2d485c50b59) (w 0x107c28684c10caa 0x16ac19f865087eb 0xb7404b81f08b8b 0x7c22fec00d0c82)) (q (w 0x3600685fd011e 0x143430883f30dc9 0x70a047c46d083e 0xc8c15c41c381a2) (w 0x36203800c88db 0x16ac2fec3bd0b49 0xb7403b82a08c23 0x9c01182510ca3)))) (q (q (q (w 0x9436c46db801a 0xfa41ba842c8db3 0xbc02c46e58452 0x23c0c382a10306) (w 0xc6418381370402 0x1b6c0ed81ed0dca 0x1b640f8813b025a 0x1ba42b6400d801a)) (q (w 0xddc1b484290c3a 0x76c10086e5001a 0xc1c096813b03da 0x3636c81f10db6) (w 0x1a2c1b384f70d5d 0xc1c00682250402 0x7c409d81370db6 0x3a006c6d903b6))) (q (q (w 0xac40148053043a 0x164c299421d8566 0x155c18586b48b27 0x1abe2aa854f0aa2) (w 0x32270c4e10a51 0x1592006c40707fe 0x153a36cc567070a 0xe6c29d46db8586)) (q (w 0x148a1cdc55b0a4a 0x1492291c5590a72 0x16ac2a485a50d76 0xa8401782b48a73) (w 0x16c437985a28d77 0x36201800c8dcb 0x196c27d85f50db1 0x2b417a801d022e))))) (q (q (q (q (w 0xfa416f86f9085a 0xac4100822903b6 0x4dc1b3812d0266 0x3412b813b044a) (w 0x95e37f86428267 0x13dc10082df0266 0x4ec112813706ce 0xaec2d84133801a)) (q (w 0x4cc17ac57d0b16 0x190a099c2250562 0x196e37f864389ee 0x4cc1ba86d98ada) (w 0xb7c09d813706ce 0x4ce00682250402 0x1b84321838f0e05 0x165a374c36b03b6))) (q (q (w 0x10ac19c86d70b8e 0xec413b80290112 0x195420f841d0616 0x140427d84c10bea) (w 0x76c37486ff081e 0xbd615882df05ea 0xbd41ba836f0db1 0x89411482df0266)) (q (w 0x4ce100800d0c82 0x190c275842d07d1 0x4ec16f831906ce 0x103a09bc12d026e) (w 0xcc41f486ff020e 0xb7c0ed81370652 0x4ec0138097060e 0x3bc37e4107825a)))) (q (q (q (w 0x169429281c7011e 0x1a2c19f836b06f2 0xc1c0ed81070b56 0x1c1c31b85a481df) (w 0xdbc27b865b0b5e 0xb7c0ed80ef06ea 0x196c2e240ef860e 0xc6c191837506de)) (q (w 0x25c07780290d1e 0x89416f82010266 0x3be1ff800d0452 0x89415882f30969) (w 0x156a083c0ef001a 0x4b61788555091a 0x7b4099c42f0c39 0xdd41bd836f025a))) (q (q (w 0xbcc16f8201020e 0xb6400680ef05f2 0x714295400d801a 0x36201800c81df) (w 0x153a083c5890af5 0x6740b6412d809a 0x126024816e826f 0x5b62a684810a59)) (q (w 0x169a006c4070019 0x167a0e3c5a1077a 0x71e0e383b7076a 0x94217ac6470acd) (w 0xbcc31e4331804a 0xfa605b853a8673 0x15642a381dd0dc1 0x123637784b4885b)))))) (q (q (q (q (q (w 0x6416e80850135 0x194a275c20f0c82 0xa84021806d0662 0xcdc2b584eb09b6) (w 0x804114836b06f2 0xcdc04286508663 0x40c09e44db85ba 0x214004802901d2)) (q (w 0x6c16e806d04ee 0xcc2074c20f0c82 0xae2081c48d0672 0x1a9c279413d8dde) (w 0x13e42aa42778a86 0x15241de85bc8663 0x13ae2ad85a50b56 0xcc219ac2290669))) (q (q (w 0x152213bc27703ba 0x107a198c55b03ba 0x185c2fa84eb04ee 0x12227cc4ef09da) (w 0x106c05685930dda 0x13b430b85f5069e 0x13dc01083f309de 0x134c2cd81870032)) (q (w 0xad40298029001e 0x12d41838323064a 0x72024c201041e 0x164c055804501fe) (w 0x17d41a7841b015a 0xfcc27784ed0c2e 0x15ac27b82010042 0x3c26980df030e)))) (q (q (q (w 0xc9415a80530052 0x83415084b50646 0x8616c83070092 0x10b427c851307e5) (w 0xdac1bc80210093 0xc1c0068201044a 0x185c13b40218206 0x23c1f9833109de)) (q (w 0x13ca216c513011f 0x151c1c784e90756 0x134e2ac85a90b62 0x17f420d442d885a) (w 0x13b430b85f506fe 0x13e61f9856709de 0x61c35684a90925 0xc1c107801b09f2))) (q (q (w 0x1640c044938402 0x13e40c386ad091e 0xc6418384930402 0xef43184181863a) (w 0x16a42d885a306fe 0x12410083070302 0xc1c010836b06f2 0xffc00682010206)) (q (w 0x40e34484fe8043 0x158a0c0c5ef07e5 0x1862247c55f0c9e 0xbc00744938d5a) (w 0x6e227fc2b50953 0x65c0c04513838a 0x145427085290aa6 0x820c0c2f10ab2))))) (q (q (q (q (w 0x11b416e40218806 0x1a4070846d8052 0x1bb40b74069801e 0x31600d80c50a8f) (w 0x154e15c83250ddd 0x18f4062800900d2 0x89410780190c82 0x1dc236401986fa)) (q (w 0x18f400780e10aa6 0xae2034c2250c82 0x64034800909fe 0xa200cc22506fa) (w 0x384384831d0636 0xb242694069801e 0xc6c335802901ca 0xc416e8307063a))) (q (q (w 0x80400c854700d2 0x1294320863d0452 0x6c1be822506ce 0xbc43574019841e) (w 0x148c164816c8063 0x106a00cc01902db 0x3c05580ad0d7e 0xae610083070dfe)) (q (w 0xae4004802f0189 0x8c09a8329056a 0x89409e827507ae 0x641ad83b1041e) (w 0x10ac19a40c586fa 0x16a419f81b08573 0x1bdc14282bb0ab2 0x142c26084fd0caa)))) (q (q (q (w 0x1a2c335841b0a1a 0x31415c83070632 0xec431e86ff0402 0x3a00cc16d0032) (w 0x111425a40c58a0e 0x3c0b386a082db 0xd6c13a817f07ae 0xa84021816d018a)) (q (w 0x8941be848d05b2 0xb6c15c40c58032 0x1a6114822500d2 0x2aa0b3c26f04a1) (w 0xf5c09a800f0182 0xd6c0b384db0636 0x114021801d00d2 0xdf406283390d92))) (q (q (w 0x1a600c820d0452 0x1a840638017008d 0xa8401784ff01c2 0xc9419182d90052) (w 0x80401886ef056a 0x1a400c822506fa 0xa4072842c8063 0xae4183831d0636)) (q (w 0x139a023c37d0402 0xc642168185005e 0xd9c0b384db060e 0xc419c86c9008e) (w 0x8a4112837d0402 0x66010800d0032 0x14c2018c69f0835 0xeac13b40478976))))))))) (q (q (q (q (q (q (q (q (w 0x31600a856880d3 0x1512070c5650ada 0x13e42b5416d802a 0x9de07f80aa8363) (w 0x8400c837301c1 0x36401981848033 0x2f405540218052 0xae6165859c8067)) (q (w 0x151200cc4030031 0x44a15dc5430d6a 0x1ad42ab4323834e 0xfd415d81dd0aaa) (w 0x661ff801883bb 0xcda05dc4650175 0x48c07e43298452 0x15ba0dbc1b9036e))) (q (q (w 0x5a2083c1070592 0x19942b44335833a 0xeae32b855686b7 0x23604a808d05b9) (w 0xfd62aa84810a69 0x5fc18381870c31 0xa401080d905ba 0xc64377402184a2)) (q (w 0x14241d585548857 0x159c1de85648757 0x14e433084ea885b 0xd6e1ad841a88cb) (w 0x152a236c5190a35 0x12d6209848d81de 0x15b2269c5710561 0x18ea273c56305d6)))) (q (q (q (w 0x94416d802504ce 0x152c240852a84cf 0x1294376816885b7 0x129600d819f046e) (w 0x3a631e80e9066d 0xc1c38080690755 0x100c1e9846501d2 0x83c252801b028e)) (q (w 0x894114800d0402 0x641b7837b06ea 0x157427382568037 0x187420184f708ca) (w 0xdd400d8201085e 0x6e00c836f06f6 0x641bd837505b5 0xc1c018401b8036))) (q (q (w 0x13dc0e3826709b6 0x8a410084030dfe 0xdd400d86c90672 0x6e00c836f0032) (w 0x1304018c37f0acd 0x1bba034c4650a1a 0x1a42478687060e 0x18741008403038e)) (q (w 0x6c00c837b085e 0x641bd801b0dea 0x157a00dc01906ea 0x162034c5630616) (w 0xdbc00d408d811a 0x16d200cc3ff0032 0x13f437b401b8966 0x51e175857681d3))))) (q (q (q (q (w 0x62107c38f0acd 0xed42d74225880e 0x95e1f485248453 0x1482055c1010155) (w 0xd3c05b851f077a 0x185c27b84930b26 0x15a2080c58f09de 0x13ca133c5670cae)) (q (w 0xe2c2d485ad0cf6 0x106a175c5a90b5a 0xb142b1430b885a 0x1c1436042c585d6) (w 0x5fc26084fd0192 0x1240c3850d0a16 0x15ac0d8830b0202 0xc64104836b06f2))) (q (q (w 0x100c183800d0402 0x159a024c225080e 0x130427e86e70956 0xc2c0c3850d0a16) (w 0xde40c0856b0362 0x804024820906d6 0x100c2038307044a 0x39404681848093)) (q (w 0x71c01081dc811b 0x100c17584f706fa 0x64423640218402 0x23417582bb011e) (w 0x824335802106e6 0xc6c18c831d0052 0xc1c0fe800b0402 0xb1433540218806)))) (q (q (q (w 0x1240108209060e 0x89400682010806 0x4f2006c3ff080e 0x1b419440218412) (w 0x16aa005c00b03fa 0x2c0104049867e 0xdd4005c225001a 0x13cc2c68520801b)) (q (w 0x8427985348043 0x1b60a385968043 0xf5a046c2c70b39 0xdbc070408f84ea) (w 0xb641ff800d0016 0x101c10480188017 0x2c3778106801b 0xdd4070400b801a))) (q (q (w 0x2a006c3ff0016 0x50a005c00d06de 0xa7200cc45308e6 0x71c20e40e585e6) (w 0x7140a581b48203 0xc543768334827b 0x101c2708490828f 0x163c27786170ace)) (q (w 0x145c36f852a8303 0x6062b6818101de 0x131c28584d903e9 0xe4c0514191877a) (w 0xc11e8381070e 0x1d404d400382ae 0x109c20b4075810a 0x26e1ff8180810b)))))) (q (q (q (q (q (w 0xe23c846f0005 0x28e0d586490ad9 0x55e13182ab03f1 0xc00980fb0721) (w 0x128c0ab84630146 0x13f40ef845708de 0xb340418263072a 0x344067861902b2)) (q (w 0x13bc1de85f3019a 0xe1427a85cd03ea 0xffc1f984ed0bea 0x185c27e84aa8007) (w 0x13dc0cd80028027 0x92c03982448007 0x7d425983850212 0x12441bf86470c92))) (q (q (w 0x185c27e85cd0bea 0x28e27784f509da 0x84415482b10a35 0x61c00984c703ea) (w 0xc1c29280a307e6 0x129c14b40a387fe 0x92c084807304ba 0x12441bf86490bae)) (q (w 0x13f428684c10a06 0x33620d850b072a 0x7d406683ff0a49 0x28c20d850d0cbe) (w 0x26c16683bd0006 0x26e12f82968007 0x15da001c0030ac9 0x1b1429040a38592)))) (q (q (q (w 0x804334800c819b 0x3941658596801b 0x3342778617001a 0xe27b80030146) (w 0x185c1d0829f09ad 0x93c1a5400d89fa 0x33c1e283ae8147 0xe2018002819b)) (q (w 0x107408e812701e1 0xb2c2b140cf823e 0x192c076838481f7 0x642076c4c70a16) (w 0xc2b5411d89fa 0x52c298400386f2 0x18d4218411f8aa2 0x542c541278512))) (q (q (w 0x542be41578b0e 0xb2c2cc41818af2 0x5615c80150357 0x5600a82cb0b29) (w 0xc0c082c90dc9 0x6c621580e48303 0x6040d882c302ad 0x15d20c0c0030dca)) (q (w 0x160a0d8c1b10592 0x60437281b10586 0x5437241818006 0x152a001c0030302) (w 0xb2434a40158d1a 0xe1ff80028303 0x158a077c0ef0821 0xbd4036855d0bce))))) (q (q (q (q (w 0x15f415e858a80db 0x103c1cc85688363 0x77633c83ae836b 0x28a0efc0c30669) (w 0xdd400140a38496 0x5ba001c56d018a 0x8da0fac10f0222 0xc2b240e781ce)) (q (w 0x7e6212861c8007 0x1572001c3ff0005 0xc1fb41fd8dba 0x8960cf83fa8007) (w 0xa11ec2bd0abd 0x159406281fd0852 0x1acc29740038ada 0xa2621183f6848b))) (q (q (w 0xa14fc42507ed 0x90c14b400387fe 0x26e121809a852f 0x12fa154c14b0a25) (w 0x85c27242bb8296 0xb161bb8288857b 0x13520b6c16d0a91 0x117c2a541e983d2)) (q (w 0x8c4129828285d7 0x198c34342318466 0xc56068851684a7 0x14ea063c0c70d41) (w 0x150218dc5330a6e 0x3142b2416d82da 0x55e0ab8582818b 0xca61b0827306c5)))) (q (q (q (w 0x9b6137826d06bd 0x9be1b184c906bd 0xf5a11ec23d0ab9 0x4e61b1835f0272) (w 0xac219ac42f07ed 0x4ec1eb43398442 0x18842ea83608277 0x88c19b437f84de)) (q (w 0x8cc07a83fa870b 0x4c409a8360870f 0x9c413a835e8263 0x9c631f8028826b) (w 0xe1a1c8c6090225 0xca6194821904fa 0x6841c3c4d10d21 0xf4422643ab81ba))) (q (q (w 0xf161bd83f6875f 0xeb21e9c0db06c9 0x1542005c00b07fe 0x9342924047808e) (w 0x126c14b43ad8a76 0x19f428e429783e6 0xf4a1f4c5970a62 0x2840dc43d386e6)) (q (w 0x9cc15841b980c2 0xfcc07484ee84e7 0x66e0cd851681d3 0xcb20b9c18b02e5) (w 0x12ec293432d876a 0x12c425a44178a7a 0xb5c03544238d0e 0x56c0e684630896))))))) (q (q (q (q (q (q (w 0xcfc32386490146 0x124405880b909fa 0xdc41d540a38c2e 0x9d407a843e8163) (w 0x14410283270d52 0x11142f585bb005e 0x2e6175853e80a3 0x54286815b8912)) (q (w 0xb141fe8401038e 0xdec1fd81a1030e 0xd542b241cd8096 0x1a1c0e3850d0cbe) (w 0xc1c1fe84f70802 0x73415a82b30422 0xdec1fd81a1058a 0xfec0d0842500a2))) (q (q (w 0x152a028c37b078a 0x40c2958161038a 0x14341cb856d02c3 0xb7c21141cd8d0e) (w 0x7360e680370542 0x582102c15b0a01 0xa8401b80b90c02 0x12c10284b505be)) (q (w 0x2e60e683070566 0x15720b0c2bb0a95 0x5e20e6c56d05ca 0x152a096c6ab025a) (w 0xcfc2b341798c4a 0xaee2028596840b 0xa2c162c30d0ac5 0x1224096853e8517)))) (q (q (q (w 0x44c01783908757 0x13ec2fa8686805f 0x25433686ba8723 0x86c2f5844504fe) (w 0x11d418686670b76 0xa2e1cf819f0516 0x1a1c1cfc4050acd 0xa2c36a82c4878b)) (q (w 0x8e41df83808517 0x4b424483a68473 0x1734269412d8a9e 0xfcc30c84f5060e) (w 0x9bc04a82b4858b 0x2541374381826a 0x11432242af855e 0xddc21743a78752))) (q (q (w 0x3e21bbc3f907f6 0x98c1ac410d821a 0x1a6a131c62d0786 0x1aa411843598732) (w 0xc441ec83c48463 0x106c095841e877f 0xf16363845e8257 0x1a1a211c1930c71)) (q (w 0xc440c9842b8c1e 0x11160c9860c885b 0x544003823b00bd 0x8142314007829e) (w 0x4ac1e08457000e 0x143419783170876 0x6a42028567088a 0x116429f8311085a))))) (q (q (q (q (w 0x108a003c28d0846 0x53420185670afe 0x1c2b084070a96 0x94c175405f8a7e) (w 0x101c02f82a7054a 0x64c29f80070ac2 0x12141e284e8800f 0x14fc37d84ed0bea)) (q (w 0x17e003855f0326 0xaba0a7c3bd0589 0x14142f5836b026a 0x159c2af814f0aca) (w 0x64c02f854b080a 0x3242f44007800e 0x19ba0a7c3b106c6 0x6b421e41518326))) (q (q (w 0x5441c682df039a 0x101c2b3856d0ac2 0x17c2a584050802 0x1e0c980070ad2) (w 0xa8410680450039 0xf2c014405f853a 0xdb40d74151879a 0x86c08341cd81ba)) (q (w 0x8ee09a826e840b 0x14c00481a7005d 0x94c1b9823a84a7 0x81415a82b1012a) (w 0xe041584253820e 0x6060c0859a84df 0x9940c386190ad5 0xdac1d883d10276)))) (q (q (q (w 0xa402b823b0ae6 0xc1c04a831f04a6 0x41c10282b50562 0x9cc1eb41078302) (w 0xa8209dc6a1011e 0xcda0c0c0450602 0xabc1584205810e 0xac418f8253856a)) (q (w 0xb0c2c3421f843e 0x854104822c84cb 0x2f40868032845b 0x8c04980e68067) (w 0x19da011c19f022a 0x12c407740bd8612 0x21c0c240e7883a 0xdd421740878112))) (q (q (w 0x187a044c3fb07f2 0xe1a086c19d09a2 0xb720c2c0dd06da 0xac2139c29d04a2) (w 0xbfc04242318462 0x16ec13a8252810b 0x3a129c36f0436 0xd4007404f809e)) (q (w 0xa261ba828884eb 0x14aa152c0d70ba5 0x11f4001418b8316 0x5e4073854a854f) (w 0x2c437f856d0c0e 0xa9c001840707fe 0xfbc163811e81cf 0xcfc2ae86b1050a)))))) (q (q (q (q (q (w 0x15b403685010ace 0x39c0018407061a 0x14aa08fc3ff054e 0x1404244853f02e6) (w 0x3242f1856d00da 0x40c073837107fe 0xc15380b102f2 0xc940a84173880e)) (q (w 0x47c0b985bb087e 0x188a073c0e70006 0x36c2ed411f84a6 0x9f413f842e82e7) (w 0x8641b280f50466 0xb640f6809884fb 0x1f4254809d080e 0x3c033829d0546))) (q (q (w 0x5e41d5850080fb 0x3bc09684168133 0x101c0bc8099008e 0x1f411183e70712) (w 0xfdc1ff856d085e 0xbcc18e8272808f 0x8540078067008e 0xd7c06480d701e6)) (q (w 0x9f4014811f06c2 0x11f41b883f702e6 0x1a640d0818707fe 0x58c295404781ce) (w 0x99c04cc50d072e 0x4bc11380f9015a 0xc7411d810301b6 0xb742038307011e)))) (q (q (q (w 0x10a401b84b902ce 0x11f436480e505e6 0xfdc34c81a1030e 0x23e02380e706e2) (w 0x2b424781030131 0x89c01b840701f2 0xb6404cc29d0542 0x6841d8818708fa)) (q (w 0xffc34c842f07ca 0xdc4073804707ee 0xbdc032801c813b 0x59c10682270066) (w 0x56a019c0090c4e 0x12d401a85010096 0x19c04c82df0536 0x101c019800f00fa))) (q (q (w 0x61c23e8363013a 0x5440d0856d0762 0xf8c116825307ca 0xffc34c808f085e) (w 0xdc4073804707ee 0x3d41ae82328067 0x23c21783e30066 0xdc41fb83ff0d32)) (q (w 0x62c29f4033808e 0xc642fd81fa806b 0xaac08d404785e6 0x18442d286b50892) (w 0x1bfc27b85ab0b5e 0x1961ff83348097 0x55c025840702c1 0x39402380370402))))) (q (q (q (q (w 0x5b40a480650d92 0x61c0d181a10636 0x39c37f803307f6 0xde1ef837b07fe) (w 0xcd2023c6050b29 0xdbc08f404b80a2 0x19604b837e80a3 0x19e10d814f0c45)) (q (w 0x6203ec6630b91 0x3c404080cd04c6 0x11ac24384c70a16 0x624361401981a2) (w 0x2f2047c149067a 0xa541a5409785c6 0x157a04cc3eb081e 0x63c29f409d8622))) (q (q (w 0x2402c40bd8a2e 0x26004805680b3 0x3a029c053001d 0x10c007405780c6) (w 0x10e1a28238801f 0xe2031c14d0bd9 0x15c13a403987e2 0x3400d404f809e)) (q (w 0x8c419982b08037 0x1974333836f0436 0x336305801100af 0xa2425080350171) (w 0x3460d083768173 0xd4206dc2df0359 0x24c02c40e58c9a 0x3be212865c81cf)))) (q (q (q (w 0x2060c681490101 0xb52079c4d102fd 0xf9a07ac62d0786 0x9fc119411b82a2) (w 0x4b60be8366823f 0x62097c2e90d45 0x23e0a480b7011e 0x103a0a7c32107a9)) (q (w 0x185c27e834b01b6 0x7942d540db8322 0x122c2e441578b5e 0x586222850c82b7) (w 0x58e1dc83130c31 0x8cc0bd83e306c9 0x15b20b3c5eb0436 0xfd20b6c56105c6))) (q (q (w 0x10042a541738802 0x106c04e856082f7 0x384066823c813b 0x62e1c881b482fb) (w 0x220a9c15309c5 0x262dd85eb012a 0x83a0c8c2e90ce1 0x158427e84bb0806)) (q (w 0x158c27e81c50be2 0x145c0ca84988343 0x6560d0861b07be 0x65427e845d0ad1) (w 0x19609a8064832b 0xb3c16b80a10551 0x416082813c826b 0x11540a5813508cd)))))))) (q (q (q (q (q (q (q (w 0x13f40e284130976 0x59402d8684826b 0x16e30d814b038a 0x93c17481350895) (w 0x12ec08581c50826 0x41209ac05b09fa 0xb4030801f00fe 0x11540a58649036e)) (q (w 0x113c238843908c2 0x42c0e28413049e 0x7e02d84fd0976 0x6542b5402d859e) (w 0x18cc050802c80c3 0x104c02d8455027a 0x6e2016c4fd038a 0x78409a801f0002))) (q (q (w 0xd242308463005a 0x42c22a814b0872 0x714209824f00b6 0x1c2000c4fd0976) (w 0x104c30d80010332 0x603084fd038a 0x184a00fc403006d 0xa82016c01d05fa)) (q (w 0x1541e74037801e 0x36435c821c80b7 0x1c606e810c80c3 0xce2050c15108f5) (w 0x101429040d9863e 0x17e17e805e820b 0x39e0c180e702fd 0x1aa085c1c70c31)))) (q (q (q (w 0x11e42db406b80e6 0x436160852e80e7 0x173a09ac15b0385 0x16da011c00f0046) (w 0xe9c042413d893a 0xdac1e582ae82b7 0x59636985bb0bd6 0x63c03186630d99)) (q (w 0x186c1d1801882ff 0x5240c4815f0bf2 0x2dc2ff4019816e 0x47e10c811e82bf) (w 0x63e1f985d106a1 0x10f42cc40ad815a 0x57e0cb815e832b 0x65e14086590751))) (q (q (w 0x99421e82c30b09 0xa7410081970343 0x105426782ff07fa 0xa7410081a0832f) (w 0xbfc04283fd0347 0x8ea042c197099e 0x65e2dd821b064a 0x16ca0dbc4050ab5)) (q (w 0x10141cd41b9886a 0x716103834e8387 0x159428b814d0269 0x5e42b385690a7e) (w 0xa2420083fd0a96 0xfe40c3829f06f6 0x6e209ac0ef084a 0x1334314803d0086))))) (q (q (q (q (w 0xa3414782910bbe 0xe2c33e8247097a 0x15941da83ff0ac2 0x52c0bd403d81de) (w 0x5cc0fc852b007a 0x4d40fc829f06f6 0xa242b4828907fa 0x12040bd403d8ada)) (q (w 0x4d40fc803d0a22 0x15b414f837b0512 0x10e200856c807b 0x83a077c40505e9) (w 0x19d417a4135880a 0x9840f341738c0e 0x4ac16882d300fe 0x17d4228841f0836))) (q (q (w 0x4a402880c480ff 0x10140b9412b8dba 0x1584172855f0622 0x1b740958129080e) (w 0x5ee240854a8257 0x2c41cc803503ad 0x52c01f840b01c2 0x12342a5817b0ad2)) (q (w 0x102c149817d0256 0x102c149817d0a56 0x6f201fc6dd0252 0x382095c37f0262) (w 0x23a098c40b0252 0x157400c81cb0312 0x145c06283db007e 0xb042b140198aca)))) (q (q (q (w 0x5b20a5c131011f 0x47417a416d880e 0x152c202856702da 0x158c0ac80d105e2) (w 0x101c2b040d18816 0x13ec2fa8697023b 0x2e4202856705ea 0x102c0448563034a)) (q (w 0x56401f855d01a2 0x34400c853e82f7 0x52c2af81310aca 0x2e40b6817a8033) (w 0x52c2af80d10032 0x158c2ae8565018a 0x66098803f0816 0x812068c4050065))) (q (q (w 0xf241f34095812a 0xcf407a801a8297 0x5ee105803682db 0x17ac15083210bb9) (w 0x5240f1417d8b76 0xde25b80368293 0x60e0c180a70229 0x157208bc145022d)) (q (w 0x626200856d007e 0x8040df80e50041 0x130427e829d0822 0x5cc286850b05be) (w 0x181c10783110876 0x2c418680510abe 0x15840c484050262 0xb8c184817281cb)))))) (q (q (q (q (q (w 0x15842028563034b 0x59c1fd41b981ca 0xda4058801107ee 0x6f634d856282cf) (w 0xb8c2af828d00fd 0x6a40b380690ac6 0x6f427d81b902e2 0x1fe2b080e5026a)) (q (w 0x4d620d80190b25 0x4d609a819f0111 0x6f20b3c0690816 0x15840b3850b09fa) (w 0x36c2ca4167841e 0x5c627b820f0b2e 0x83c262850b0269 0x5c418485610816))) (q (q (w 0x15840c4840502ce 0x101c02180e500fe 0x1e603c82a080ff 0x39636a804d0b01) (w 0xd4122848902ee 0x158410781bd0a02 0x101403f853f0ada 0x84407282ac806b)) (q (w 0xdc42af828d06c6 0x324280849700d2 0x158410781bd006a 0x14fc200856d080a) (w 0xce202803300fe 0xd61b883290051 0xdc401a80270255 0x84402682ac804f)))) (q (q (q (w 0xc4401380250272 0xa8425c855f051a 0x125c2b083710a7e 0x6fc17a82df0a1a) (w 0x10042b6820f0822 0x34404e850b09fa 0x10140c4830d0c0e 0x11f4028807f0066)) (q (w 0xa2c20281a4804b 0x158c08e84010ada 0xc1c1888504804f 0x4fc0e7403386a6) (w 0xb9c17485170ad2 0x5640d481730822 0x13f401286070ada 0x99c28784df0a16))) (q (q (w 0x1004013830d0066 0x15b4107811d080a 0x1a0a013c4050802 0xdbc03f8027004a) (w 0x9e02180c5004b 0x159a019c0250ac9 0x9427b803301b6 0x9c144856d041e)) (q (w 0xf2013c189080a 0x9601280338262 0x9c01ac08f0abd 0x9e16d8025804a) (w 0xf4205805701c1 0x1582021c02708ea 0x14341df804d8806 0x5fc03185670912))))) (q (q (q (q (w 0x15a4021855f0a2e 0x942a5819f0a7e 0x11fc0704027804e 0xf420580270087) (w 0x9c0c38042804f 0x172a013c03d0816 0x1584197850d0912 0x5e40818187003e)) (q (w 0xcc05886990a7e 0x9c3058027004a 0x61c033855e803f 0xdc429f81790206) (w 0x9401980b10d32 0x4a4013801f0c16 0x142a013c563003f 0x8c08a40338002))) (q (q (w 0xb0401340238226 0xa2c00f8334807b 0xb8c184818a8087 0x15e01280270ac2) (w 0x17d434684030c0d 0x18e012854b09f6 0x2e14e84030015 0xb7c005840300d9)) (q (w 0x7c02b8063036a 0x4cc021828b0ada 0x1582005c28b003e 0xf42af404387fe) (w 0xf414480cc807b 0xff4044400b8016 0x145a01ec01f033e 0xc242b2868700fa)))) (q (q (q (w 0x53405e80270ac2 0x940bc854b0a7e 0x2c01e840300af 0x2c02b403d8c16) (w 0x8a02bc60b059a 0x24c19382b100b2 0x8442f282370dd6 0x197c1ab83550192)) (q (w 0x94184835b0a1a 0x2c27b8027003e 0xf4303819f059a 0x182c2ae822506ea) (w 0xc542f4402380ae 0x5e40a68567077a 0x2240c3819f0a7e 0x942a583ff0c16))) (q (q (w 0xd2a02bc03d003e 0xecc1c583dd04f2 0x181c00885670ad2 0x137401f856d0512) (w 0x53427184bd07de 0x2c27b80250a96 0x8c143803d0a7e 0x16630580570ac2)) (q (w 0x1740fb825d0b71 0x132c22c815d05a2 0xd6c210850b02aa 0x24c0f881190612) (w 0x27c053823703b6 0x67c1c18183005e 0x15b4144860700b2 0xa4c01f82e1050e))))))) (q (q (q (q (q (q (w 0x152c02b85610046 0xf427b8027004a 0x2e00585650016 0x1a408680330bc1) (w 0x9c00f80250a96 0x6429540238016 0x66144856d0016 0xa242b680b90045)) (q (w 0x157400c80b1004a 0xbc4144856d007e 0x942a5800b003e 0x152c1c182f08033) (w 0x8e005801f004a 0xedc19e82870841 0x158418485650aba 0x5e408180270006))) (q (q (w 0x9400585690046 0x12a001c0510032 0xc00c801f06f6 0x7c012854b05e2) (w 0xe01386d50016 0x15aa005c201095d 0x83c0de40198006 0xc0c9856a803f)) (q (w 0x96001837c8047 0x69a013c0030b61 0xc17d402f8006 0xf600181068067) (w 0x14aa001c0030645 0xb742b0403f8332 0x1e00380188097 0x9a028c3030c25)))) (q (q (q (w 0xdac08f40578572 0x9e1d6802680b3 0x52202ec1970d79 0x8fc2b04063831a) (w 0x1a6179856080cf 0x1582036c3190ac1 0xbe42b0407d863a 0x226166832680ff)) (q (w 0x62047c2cd0811 0x3ca049c55f0586 0x7fc120409d86d6 0x29e08e854a813f) (w 0x4f2058c153024d 0x176412c81f30246 0xcfc1c5834b065a 0xed420e86570106))) (q (q (w 0x13bc1ca86170526 0x13b42fa84f509be 0x95413582828173 0x86c2dd8011045e) (w 0xeec0a040bd853a 0xd0c08480ba818b 0x3da05dc34b06a2 0x6542cb40cd86f2)) (q (w 0x36e184861881a3 0x39a072c17b0039 0x30c0cd40e781aa 0x5ac0b48045003a) (w 0x14400c81870242 0x120c023801481e7 0xc44133401582f2 0x3de184830a808f))))) (q (q (q (q (w 0x3040b780c30005 0x3cc042400382de 0x11c2af40858032 0x5e40b08100808f) (w 0x56c00c82ff02fa 0xa406f82768203 0x1004080814f0b7e 0x7417f80370182)) (q (w 0x37e022808500a2 0x34606883090215 0x89c1f380a50561 0x2a407f80f90456) (w 0xea41bc8145022e 0x3cc004803301a2 0x30410080430032 0xa74028801d006e))) (q (q (w 0x2602280df010a 0x4ec068821b0a0d 0x17d407b8562814b 0x2a60b283f309da) (w 0x8040608009014a 0x3cc14e80370086 0x214028801d0032 0x9ba004c0df008a)) (q (w 0x10e10d80bd06e6 0x10c0e380db0ac5 0x52052c01901e6 0x10041f984ed0bea) (w 0x6407980a502ca 0xa6c03f80df010a 0x940ea40158012 0x77c00880a90086)))) (q (q (q (w 0x2403f829b002a 0x214028801d01be 0x2600c80f3008a 0x5600486450069) (w 0x22200ec0090541 0xacc13a82170122 0xc0608053056a 0x54151820902de)) (q (w 0x191400e807f060a 0x482001c3fd0012 0xcea001c00300a2 0x26140808b00f2) (w 0xc1fe803f0341 0x6417f829d0402 0xfcc2fb835a802b 0x17ac1598307003b))) (q (q (w 0xa940638506804b 0xe1415840358436 0x5c01a801c8087 0xfc01280af00a6) (w 0xa402183070032 0xbfc14e85bf0412 0x1c0a785c10006 0x22001c0150c8a)) (q (w 0xe001842705fe 0xfc21583090ac5 0x14c00882bc8013 0x15428384f10112) (w 0x562f585bb0436 0xe00c800301f5 0x16ea00bc4050a99 0x86c1e9801d8d72)))))) (q (q (q (q (q (w 0x86c2b9801c804b 0x7402d82b6803b 0xd41e886b8806b 0x1b4158401d803a) (w 0x10e164855c806b 0xd32001c0190006 0x14619f8393016a 0xa5a029c37300b9)) (q (w 0xcb421e825b0612 0xe5428e85210cae 0xfcc27685f509de 0x1760cc852c80b7) (w 0x15da038c37300e1 0x13bc0518001002e 0xc0d8401787e6 0x15f4195801680f3))) (q (q (w 0xb24296805d0006 0x15b200bc1fd0032 0xc070405d8006 0x216026820e80ff) (w 0x2262f5859102a1 0x712045c36b0469 0x3c406980050686 0x1605b80cf0286)) (q (w 0x16dc16b831308b5 0x10dc04080cb081a 0x185c05b800501e2 0x12142fa84f50882) (w 0x11a42e1838f09da 0x11dc0a1844b093e 0x13f409783a1089e 0x18c1d183f309de)))) (q (q (q (w 0x110430b8517000a 0x13b424285f509ea 0x127c227847708d2 0x13bc27e812f0896) (w 0xd4c1d183a107e6 0x14ac00b829300ba 0x107409280fc80c7 0x74401580390376)) (q (w 0x111c23884950862 0x6da01cc06f089e 0x162a037c0030382 0x90c16883110da2) (w 0xe2048c0030496 0x13bc22a852500de 0xc1f984ed0bea 0x57c22c82130122))) (q (q (w 0xcfc1a1834109de 0x63c1f583ed0092 0x149412b802707e6 0xc031852b0b5e) (w 0xc4c0ba8618804f 0x20431785b70056 0x1406783eb0492 0x116430d80b7049a)) (q (w 0x12142fa84f50882 0x11a422385c309da 0x112c24f844f08ee 0x185c17384fd0082) (w 0x19cc17483f309de 0x140828514800b 0x13bc17180010146 0xd4c14983f30ce6))))) (q (w 0x14ac00b8063004e 0x9e0018056800b 0x8b415280890049 0x133a012c36d0502) (w 0x14c267402b82ca 0x1ae42c882b28073 0x1b3c1d7867f0c2a 0x1061b6821f0792)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,229256563482677),(1,253),(2,69822107667282635646525496),(3,182),(4,8264979114620208750683),(5,229261395722338),(6,229256563843149),(7,959373385405841557),(9,1878102211830980715),(10,71939609671757018034528347),(11,1736884),(12,120),(13,8458710699116233602757410766962716),(14,1058472921126330551),(15,1711496516294647899),(16,13135135721761327120452),(17,1491001),(18,8892371098751414739113),(19,1835132),(21,132506655129721),(22,123709353722012),(23,12416630952),(24,1603410125640409156),(25,846776797651861668),(26,123709488152666),(27,120960574726306),(28,127008626778233),(29,1697925786579460155),(30,15503884469),(31,12080586809),(32,8892389116449130209449),(33,1736825),(35,1720507014756089947),(36,138554169589859),(37,999920077112557658),(38,1925210),(39,7158160948402228273300),(40,195720250761257),(44,132506654990472),(45,579423644430107394335939428392),(46,124),(47,123709353795756),(48,68010010277526237934272670),(50,127558852796607),(51,113813212455002),(52,123709890928730),(53,29017651170518961222033452),(54,123710025162842),(56,127005875413161),(57,181974409265182),(58,1319067),(59,102265185853589),(60,14363033724),(61,1067465274222354596),(62,123710024704090),(63,1966310),(66,8389501018),(67,100616455331999),(69,1085494518890397832),(70,138553498501205),(71,138554170097755),(73,214),(74,1013430876397363351),(75,563010433809391707),(76,14021128846213328314451),(77,1486240109874995269),(78,1085494516138827942),(79,128656552321223),(80,1085495069048758430),(81,15385147566257502584885),(83,737338),(85,842268249215500451),(86,743160466217926712),(88,124835942883499306549526587),(89,208915598368813),(92,207272236949611),(93,881445951772531728233001189404),(98,11216129364599484284968),(102,8892159402627806052516),(108,127008694264015),(109,544996034561663032),(114,8117526758670178992284),(115,963871487609348259),(116,8855491066420986871864),(118,1873598612337680487),(119,208919759659100),(122,1720571877149917263),(125,1835129),(141,72846488539946319787458718),(142,1531994),(150,8781690619464139595927),(151,1711436583984865309),(155,824258248953856148),(163,76171071230182724486897828),(165,72846488553457669969150128),(167,123709488029855),(171,13356577748428912558122),(177,544997683426353208),(182,1032557458388212109709316177948),(192,123709353795741),(194,1085494516138827945),(200,4612231004014105788445),(205,11275280441),(209,72544183244013826613387320),(213,131956428710000),(214,14765695045),(215,1085496718383702182),(218,208923316428892),(225,9298240006264880169084),(230,1085496718316200105),(231,2804179850670448672796),(238,209464347910182),(244,842274297670394025),(247,1040435979809480854),(250,99517682000020),(254,1835220),(263,15704498285),(276,1135039055815106667),(278,1044962121438855363),(296,128656686538949),(306,131955757621360),(308,210013230948383),(310,127558852665547),(312,8892375605648972603550),(332,1711436585461260333),(349,123157852536928),(351,1135024762164027489),(378,208922913775708),(382,123709890928812),(406,199019188805706),(407,210012828524606),(408,1135009372893577279),(419,1711436584387567645),(428,1711436585461620827),(458,3416427),(462,1040432131384615062),(463,1532010),(466,132507057873052),(483,210012828319775),(487,131407411994782),(492,1720437187243892823),(500,107603032030833776471711840),(524,968378385838825631),(537,563016481458847800),(545,1135034114589556822),(547,213310356422684),(549,217708402933788),(551,222656205258780),(561,229254751731762),(578,3383607),(582,102266662002749),(591,3252549),(609,1396148323836420134),(615,15034138745),(619,195720318345284),(623,3481969),(635,15705358435),(638,3416445),(713,1053968768722395188),(734,210014103363639),(737,216059135492124),(742,3481959),(743,117660831694999),(757,15503909014),(762,3383679),(769,563016481123041336),(779,3416421),(780,66527836225592),(783,1040435979809628329),(789,210014305083454),(811,210014305083486),(825,563016481123303480),(832,1657393389933281360),(841,13135541006139734458404),(846,130857387614377),(850,1711436584387518493),(859,2878034383708946268188),(869,130857387614374),(877,117660227412026),(881,116560715784250),(888,13135216819544397938756),(891,1711499815500619836),(893,25234423929),(895,138554573144173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2442162,get4 s2442162 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2442162 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x104029c0a30acd 0xcac00b82930126 0x73420280088083 0x13f42b48041003e) (w 0x174002852b09de 0x94414e400587e6 0x1d4025804d04da 0x180a004c069066e)) (q (w 0x474246804d041e 0x312002c00500ba 0x1a4c34083e1016e 0x11dc256849f04f6) (w 0xb9c22785c30896 0x185c0b183990866 0xa6409784f509be 0x7e1f984ef09fa))) (q (q (w 0x195c1ec83070885 0x7c02e40418006 0x1429580170526 0xf6c0e140578656) (w 0x1a7415f40638006 0x8a42d580630006 0xf6c2ce80db0762 0x15e0018057000a)) (q (w 0x13bc27e8359003d 0x5c149805707e6 0x1ca00fc0050a56 0x48c12f809b0106) (w 0x55c19686570c56 0xc1ed85ab0de2 0xe5427685f5009a 0x15e1f984ef0c2e)))) (q (q (q (w 0x82031c005003e 0x1bdc17a806b0496 0xf6c00b82930dfe 0x13bc27e82990c2e) (w 0xcac026800307e6 0x18c00f80050a56 0x16c05b86928043 0x127c1f984ef0c2e)) (q (w 0xbd435282ed0896 0x5c14986ff07d2 0x13f414c861707b6 0x1403183f309de) (w 0x1600180210a56 0x16002801f0099 0xa4c1f9805309dd 0xcac031852b002e))) (q (q (w 0x1401c801f009a 0x6c35b83c6800b 0x2cc19e80f5001a 0x7240c8401b89fa) (w 0x13d42e684ef0036 0x6e1f984ed0bea 0xe8c20881090699 0x860028564803f)) (q (w 0x14ac2a580a3073d 0x13bc19582930036 0x4053403987e6 0xfcc27780390a56) (w 0xe602e80170042 0x14e00182c30b15 0x164a013c039004d 0x9a430c8529080a))))) (q (q (q (q (w 0x13d42e6816d061e 0x13f400f84ed0bea 0xcf41f984ef0c2e 0x3bc294405b8a62) (w 0x9c02d834705de 0x141f984ef09fa 0x1601c85310042 0xa4c05182bb0aa1)) (q (w 0xb2c1f984ef0002 0x9c00280170072 0x16001855a8003 0x162a00bc00303b1) (w 0xc2d740218006 0xe6001857c804f 0x16aa02dc0030a91 0xc19840638006))) (q (q (w 0x1ce001814680df 0x55a024c0030091 0xc04740758006 0xe001808c8103) (w 0x2041c1eb0831 0x564000c019007e 0x944033809e807f 0xd403b804b009a)) (q (w 0xc201ac06d029e 0x1a414e8201009a 0x3ec1f984ef0c2e 0xc400d85648063) (w 0xbf407240318a96 0x12e00080c3017e 0xa72018c03100b9 0xd603482a1006a)))) (q (q (q (w 0x2c2033c03103f9 0x1ac10184470132 0x19cc20884d70392 0xcf427e801f09da) (w 0x2141f984ef0c2e 0xc4371401b8036 0xfcc277800d0036 0x362b280670656)) (q (w 0x3401882c90071 0x6e01b8000801b 0x39a00fc2e30ac5 0x32018c001033a) (w 0xf400040678056 0xe940fa814a80d7 0x6c007804f05fa 0x8b40d780a101c6))) (q (q (w 0x13e000828106d6 0x406e819d0139 0x6c03e827080db 0xa041b580690012) (w 0xcdc03281ee80ef 0x38c1388087012a 0x196140836b0036 0x4402c808100ed)) (q (w 0x19c01e806d009e 0x24a027c001001a 0x960068067004a 0x1de00081810749) (w 0x17c088810f0065 0xa041b580770296 0x44408d405f8002 0x834019807b00fa)))))) (q (q (q (q (q (w 0xb4060802f0012 0x1a40c0801b053a 0x204000828106d6 0x19c027802500be) (w 0x4006803d001a 0x1541e780148013 0x1b6a00ac5eb003a 0x6aa012c2650076)) (q (w 0x159c0d180350172 0x13f40da82df009a 0xbe00483f309de 0x9201ac0710001) (w 0x241f9802f002a 0x1ac0178081001a 0x133a003c007001a 0x9a012c0010302))) (q (q (w 0xbe003800900ae 0x104031801500a5 0x9c1f984ed0bea 0x3401780070012) (w 0xe00e8002802b 0x1d431581b308c5 0xe5401380630092 0xe40018078803b)) (q (w 0x5401c8287003a 0x17d42778005001a 0x1c00483f309da 0x1b2c0104003805e) (w 0x130c19783b10192 0xc02d806f0b7a 0x13b42fa8485005e 0x1c002800d07e6)))) (q (q (q (w 0x33406a80608007 0x12c0b48017028a 0x16000814f0302 0x12c06a81450199) (w 0x40128037005a 0x3241d881dc800f 0x6fc06683e70826 0xb7c0b48073028a)) (q (w 0x12c1bc8281005a 0x61c0028025000e 0x3ec2b280010006 0xc0cd805d0086) (w 0x1e0118002800b 0x1600180050045 0x61c00281850335 0x1fa002c0070006))) (q (q (w 0xc0118005006a 0x474001c0030336 0x1e0ce8000800b 0x2004c0bf0001) (w 0x5ac000400d83a6 0x5e0b78000802b 0x200ec0450001 0xe7400040218c3e)) (q (w 0x9e0198000804b 0x2017c1370001 0xfc0e740138026 0x600780008067) (w 0xa007c03f0175 0xde1078035880a 0xa72007c1ad001d 0xfcc16f84ef0016))))) (q (q (q (q (w 0x4c076400b8ce6 0xe600385670aca 0x13dc01c80230015 0xde0218037006a) (w 0x83c01b819b0015 0x2e021803509ee 0x2a019c0510065 0x74016402b8056)) (q (w 0x35c0df80170156 0x13f400d84110012 0x1bec33984ef05be 0xac001806d0046) (w 0x2601a820f0016 0x66c339801f0009 0x5e01a820f0012 0x80403280ad004d))) (q (q (w 0x44005808b00b2 0x10440df867305be 0x66c1f984ef09fa 0x5c01a820f0012) (w 0x145c01985668013 0x2c004806a8023 0x165c009850a8013 0x4b41d88097083a)) (q (w 0x76c014822101b2 0x9401081e90106 0xd41078003000e 0x3a009c00b000a) (w 0xb7c17482e70c2e 0x1bec33980e909de 0x83c00480130046 0x3e0758005006a)))) (q (q (w 0x54006804b099d 0x7ac2e78001005e 0x1c01280210062 0x17d402340018006) (w 0x3c00086fb09da 0x1401a80090016 0xb9c30b80108003 0x19cc07484ef05d2)) (w 0xc0d4819b07e6 0x1401a820f0012 0x174005806b0002 0x32)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h63 h64 h76 h96 h100 h114 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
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
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u12 := (R (R (R Z4019 u32 32) u76 76) u96 96)
  have good : Claims4 f s2442162 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1693,(R u125 (R u121 Z3138 121) 125),(R u1 Z15 1)⟩,⟨(R u7 Z704 7),(R u100 Z2054 100),Z3568,(R u7 Z704 7)⟩,⟨Z1035,Z2368,Z3876,Z1035⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z2721 u61 61),Z4124,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1789,(R u63 (R (R Z3237 u59 59) u61 61) 63),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u1 Z798 1),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3644,(R u1 Z798 1)⟩,⟨(R u7 Z1122 7),Z2415,Z4043,(R u7 Z1122 7)⟩,⟨Z1410,(R u50 Z2770 50),Z4154,Z1410⟩⟩,⟨⟨Z440,(R Z1901 u69 69),Z3335,Z440⟩,⟨Z876,(R u44 (R u12 Z2230 12) 44),Z3778,Z876⟩,⟨(R (R Z1184 u8 8) u32 32),(R u57 (R u50 Z2496 50) 57),Z4071,(R (R Z1184 u8 8) u32 32)⟩,⟨Z1486,(R u63 Z2820 63),Z1486,Z1486⟩⟩,⟨⟨(R Z602 u5 5),(R u7 Z1974 7),Z3446,(R Z602 u5 5)⟩,⟨Z937,Z2330,Z3830,Z937⟩,⟨(R Z1292 u58 58),(R (R Z2642 u113 113) u123 123),(R (R Z4093 u32 32) u96 96),(R Z1292 u58 58)⟩,⟨(R u63 Z1550 63),(R (R Z2885 u52 52) u64 64),(R u63 Z1550 63),(R u63 Z1550 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u100 Z1721 100),(R (R u125 Z3155 125) u127 127),(R u65 Z31 65)⟩,⟨(R u71 Z720 71),(R u57 Z2072 57),Z3575,(R u71 Z720 71)⟩,⟨(R u6 Z1074 6),(R u63 Z2385 63),Z3881,(R u6 Z1074 6)⟩,⟨Z1377,Z2753,Z4129,Z1377⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u100 Z1837 100),Z3307,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u65 Z830 65),(R u44 Z2175 44),Z3663,(R u65 Z830 65)⟩,⟨(R u7 Z1129 7),(R Z2433 u127 127),Z4049,(R u7 Z1129 7)⟩,⟨Z1428,Z2793,Z4159,Z1428⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),(R u6 Z1920 6),Z3373,(R (R Z469 u66 66) u76 76)⟩,⟨Z898,(R u44 (R u12 Z2239 12) 44),Z3787,Z898⟩,⟨(R u57 Z1220 57),(R u50 Z2548 50),Z4075,(R u57 Z1220 57)⟩,⟨Z1491,Z2833,Z1491,Z1491⟩⟩,⟨⟨(R Z627 u69 69),(R u71 Z1991 71),Z3505,(R Z627 u69 69)⟩,⟨(R Z948 u67 67),Z2339,Z3839,(R Z948 u67 67)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2678,(R (R Z4098 u32 32) u96 96),(R (R Z1317 u89 89) u122 122)⟩,⟨Z1571,Z2909,Z1571,Z1571⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z1746,(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,⟨(R u71 Z727 71),(R u57 Z2083 57),Z3593,(R u71 Z727 71)⟩,⟨(R u70 Z1097 70),(R u63 Z2394 63),Z4032,(R u70 Z1097 70)⟩,⟨Z1384,(R u50 Z2759 50),Z4137,Z1384⟩⟩,⟨⟨(R u65 Z399 65),(R (R u100 Z1849 100) u108 108),Z3317,(R u65 Z399 65)⟩,⟨(R u50 Z854 50),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3719,(R u50 Z854 50)⟩,⟨(R u71 Z1148 71),Z2464,Z4055,(R u71 Z1148 71)⟩,⟨Z1433,Z2806,Z4165,Z1433⟩⟩,⟨⟨Z513,(R u70 Z1938 70),Z3380,Z513⟩,⟨Z907,(R Z2297 u61 61),Z3805,Z907⟩,⟨(R u57 Z1232 57),(R (R (R u50 Z2567 50) u52 52) u58 58),Z4082,(R u57 Z1232 57)⟩,⟨(R Z1505 u32 32),Z2845,(R Z1505 u32 32),(R Z1505 u32 32)⟩⟩,⟨⟨(R u6 Z651 6),(R u71 Z2002 71),Z3524,(R u6 Z651 6)⟩,⟨(R Z973 u52 52),Z2351,Z3860,(R Z973 u52 52)⟩,⟨Z1322,Z2682,Z4114,Z1322⟩,⟨(R (R Z1584 u96 96) u127 127),Z3052,(R (R Z1584 u96 96) u127 127),(R (R Z1584 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u100 Z1778 100),(R u63 Z3231 63),(R u70 Z278 70)⟩,⟨Z735,(R u44 Z2128 44),Z3613,Z735⟩,⟨Z1110,Z2409,Z4037,Z1110⟩,⟨(R u12 Z1391 12),(R u50 Z2764 50),Z4143,(R u12 Z1391 12)⟩⟩,⟨⟨(R u12 Z424 12),Z1866,Z3321,(R u12 Z424 12)⟩,⟨(R u50 Z863 50),(R u44 Z2224 44),Z3746,(R u50 Z863 50)⟩,⟨(R u71 Z1155 71),(R Z2486 u108 108),Z4060,(R u71 Z1155 71)⟩,⟨(R Z1453 u61 61),(R u63 Z2814 63),(R Z1453 u61 61),(R Z1453 u61 61)⟩⟩,⟨⟨(R (R Z522 u67 67) u76 76),(R u7 Z1967 7),Z3386,(R (R Z522 u67 67) u76 76)⟩,⟨Z929,(R u125 Z2305 125),Z3826,Z929⟩,⟨Z1269,(R (R Z2619 u52 52) u59 59),Z4087,Z1269⟩,⟨(R Z1531 u96 96),(R Z2858 u127 127),(R Z1531 u96 96),(R Z1531 u96 96)⟩⟩,⟨⟨(R u70 Z670 70),Z2011,Z3555,(R u70 Z670 70)⟩,⟨Z1000,Z2361,Z3868,Z1000⟩,⟨(R Z1347 u59 59),(R u100 Z2692 100),Z4119,(R Z1347 u59 59)⟩,⟨(R u1 Z1655 1),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u1 Z1655 1),(R u1 Z1655 1)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u50 Z1701 50),(R u125 (R u121 Z3148 121) 125),(R u1 Z16 1)⟩,⟨(R u7 Z706 7),(R Z2061 u72 72),Z3570,(R u7 Z706 7)⟩,⟨(R Z1055 u69 69),Z2372,Z3877,(R Z1055 u69 69)⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z2722 u61 61),Z4126,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z311 71),(R u100 Z1826 100),Z3301,(R u71 Z311 71)⟩,⟨(R u1 Z804 1),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3645,(R u1 Z804 1)⟩,⟨(R u7 Z1124 7),Z2419,Z4045,(R u7 Z1124 7)⟩,⟨Z1416,(R u50 Z2771 50),Z4155,Z1416⟩⟩,⟨⟨Z457,(R u6 Z1912 6),Z3339,Z457⟩,⟨Z882,(R u44 (R u12 Z2233 12) 44),Z3780,Z882⟩,⟨(R (R Z1187 u8 8) u32 32),(R u57 (R u50 Z2497 50) 57),Z4072,(R (R Z1187 u8 8) u32 32)⟩,⟨Z1487,(R u63 Z2823 63),Z1487,Z1487⟩⟩,⟨⟨Z607,(R u7 Z1976 7),Z3477,Z607⟩,⟨Z939,Z2332,Z3833,Z939⟩,⟨(R Z1293 u58 58),(R (R Z2644 u113 113) u123 123),(R (R Z4094 u32 32) u96 96),(R Z1293 u58 58)⟩,⟨(R u63 Z1552 63),Z2893,(R u63 Z1552 63),(R u63 Z1552 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1724,Z3158,(R u65 Z32 65)⟩,⟨(R u71 Z721 71),(R u57 Z2074 57),Z3577,(R u71 Z721 71)⟩,⟨(R u6 Z1076 6),(R u63 Z2388 63),Z3882,(R u6 Z1076 6)⟩,⟨(R u12 Z1378 12),(R u50 Z2754 50),Z4130,(R u12 Z1378 12)⟩⟩,⟨⟨(R u1 Z373 1),(R u100 Z1838 100),(R (R Z3312 u96 96) u127 127),(R u1 Z373 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z2181,Z3689,(R (R Z840 u89 89) u113 113)⟩,⟨(R u7 Z1130 7),Z2435,(R (R Z4050 u32 32) u96 96),(R u7 Z1130 7)⟩,⟨Z1429,Z2794,Z4160,Z1429⟩⟩,⟨⟨Z474,(R u6 Z1923 6),Z3375,Z474⟩,⟨Z900,(R u44 (R u12 Z2242 12) 44),Z3789,Z900⟩,⟨(R u57 Z1223 57),(R (R (R u50 Z2562 50) u52 52) u58 58),(R (R Z4077 u32 32) u96 96),(R u57 Z1223 57)⟩,⟨Z1499,Z2838,Z1499,Z1499⟩⟩,⟨⟨(R u6 Z638 6),(R u71 Z1993 71),Z3509,(R u6 Z638 6)⟩,⟨Z951,Z2341,Z3854,Z951⟩,⟨(R (R Z1318 u89 89) u122 122),(R u100 Z2679 100),(R (R Z4099 u32 32) u96 96),(R (R Z1318 u89 89) u122 122)⟩,⟨Z1572,(R u57 Z2926 57),Z1572,Z1572⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z1768 u3 3) u36 36),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 Z263 6)⟩,⟨(R u71 Z729 71),Z2117,Z3602,(R u71 Z729 71)⟩,⟨(R u70 Z1100 70),(R u63 Z2396 63),Z4033,(R u70 Z1100 70)⟩,⟨(R u12 Z1385 12),(R u50 Z2760 50),Z4138,(R u12 Z1385 12)⟩⟩,⟨⟨(R u65 Z405 65),(R (R u100 Z1850 100) u108 108),Z3318,(R u65 Z405 65)⟩,⟨Z856,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3733,Z856⟩,⟨(R u71 Z1150 71),Z2469,Z4057,(R u71 Z1150 71)⟩,⟨Z1439,Z2807,Z1439,Z1439⟩⟩,⟨⟨Z516,(R u70 Z1944 70),Z3382,Z516⟩,⟨(R Z924 u3 3),(R Z2299 u61 61),Z3823,(R Z924 u3 3)⟩,⟨(R u57 Z1234 57),Z2594,Z4084,(R u57 Z1234 57)⟩,⟨Z1513,(R Z2853 u127 127),Z1513,Z1513⟩⟩,⟨⟨(R u6 Z653 6),(R u71 Z2003 71),Z3545,(R u6 Z653 6)⟩,⟨Z982,Z2356,Z3861,Z982⟩,⟨(R Z1344 u59 59),(R u100 Z2683 100),Z4115,(R Z1344 u59 59)⟩,⟨(R u1 Z1644 1),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u1 Z1644 1),(R u1 Z1644 1)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u100 Z1780 100),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u70 Z279 70)⟩,⟨(R (R (R Z786 u72 72) u76 76) u96 96),Z2161,Z3632,(R (R (R Z786 u72 72) u76 76) u96 96)⟩,⟨(R u7 Z1116 7),Z2410,Z4038,(R u7 Z1116 7)⟩,⟨(R u12 Z1395 12),(R u50 Z2765 50),Z4144,(R u12 Z1395 12)⟩⟩,⟨⟨Z431,Z1869,Z3328,Z431⟩,⟨(R Z866 u2 2),(R u44 Z2226 44),Z3756,(R Z866 u2 2)⟩,⟨(R u71 Z1156 71),(R Z2487 u108 108),Z4061,(R u71 Z1156 71)⟩,⟨(R Z1454 u61 61),(R u63 Z2815 63),(R Z1454 u61 61),(R Z1454 u61 61)⟩⟩,⟨⟨(R u44 (R u12 Z543 12) 44),(R u7 Z1968 7),Z3388,(R u44 (R u12 Z543 12) 44)⟩,⟨Z931,(R u125 Z2316 125),Z3827,Z931⟩,⟨Z1274,Z2627,Z4088,Z1274⟩,⟨Z1534,Z2859,Z1534,Z1534⟩⟩,⟨⟨(R u70 Z676 70),(R (R Z2033 u8 8) u36 36),Z3563,(R u70 Z676 70)⟩,⟨(R Z1025 u5 5),Z2362,Z3873,(R Z1025 u5 5)⟩,⟨Z1356,(R u100 Z2693 100),Z4120,Z1356⟩,⟨(R u65 Z1670 65),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u50 Z1710 50),(R u125 (R u121 Z3149 121) 125),(R u1 Z17 1)⟩,⟨(R u71 Z714 71),(R u57 Z2067 57),Z3572,(R u71 Z714 71)⟩,⟨(R u6 Z1063 6),Z2374,Z3879,(R u6 Z1063 6)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z2725 u61 61),Z4127,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z312 71),(R u100 Z1828 100),Z3302,(R u71 Z312 71)⟩,⟨Z814,(R u44 Z2171 44),Z3651,Z814⟩,⟨(R u7 Z1126 7),Z2421,Z4046,(R u7 Z1126 7)⟩,⟨(R (R Z1422 u76 76) u96 96),Z2782,Z4156,(R (R Z1422 u76 76) u96 96)⟩⟩,⟨⟨Z466,(R u6 Z1914 6),Z3341,Z466⟩,⟨(R (R Z894 u66 66) u114 114),(R u44 Z2235 44),Z3784,(R (R Z894 u66 66) u114 114)⟩,⟨Z1202,(R u57 Z2499 57),Z4073,Z1202⟩,⟨Z1488,(R u63 Z2824 63),Z1488,Z1488⟩⟩,⟨⟨Z610,(R u7 Z1978 7),Z3491,Z610⟩,⟨Z942,Z2335,Z3835,Z942⟩,⟨(R Z1294 u58 58),(R Z2645 u123 123),(R (R Z4096 u32 32) u96 96),(R Z1294 u58 58)⟩,⟨(R u63 Z1553 63),Z2894,(R u63 Z1553 63),(R u63 Z1553 63)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u100 Z1730 100),Z3178,(R u65 Z33 65)⟩,⟨(R u71 Z723 71),(R u57 Z2076 57),Z3589,(R u71 Z723 71)⟩,⟨(R u70 Z1086 70),(R u63 Z2390 63),Z3883,(R u70 Z1086 70)⟩,⟨Z1379,Z2755,Z4132,Z1379⟩⟩,⟨⟨(R u1 Z386 1),(R (R u100 Z1846 100) u108 108),(R (R Z3313 u96 96) u127 127),(R u1 Z386 1)⟩,⟨Z845,(R Z2196 u59 59),Z3690,Z845⟩,⟨(R u71 Z1144 71),(R u44 Z2436 44),Z4052,(R u71 Z1144 71)⟩,⟨Z1430,(R Z2800 u114 114),Z4162,Z1430⟩⟩,⟨⟨(R u12 Z484 12),(R u6 Z1924 6),Z3376,(R u12 Z484 12)⟩,⟨Z902,Z2276,Z3801,Z902⟩,⟨(R u57 Z1229 57),(R (R (R u50 Z2563 50) u52 52) u58 58),Z4079,(R u57 Z1229 57)⟩,⟨Z1500,Z2839,Z1500,Z1500⟩⟩,⟨⟨(R u6 Z642 6),(R u71 Z1997 71),Z3512,(R u6 Z642 6)⟩,⟨Z952,Z2343,Z3858,Z952⟩,⟨(R (R Z1319 u89 89) u122 122),Z2680,(R (R Z4100 u32 32) u96 96),(R (R Z1319 u89 89) u122 122)⟩,⟨(R (R Z1582 u96 96) u127 127),(R u57 Z2927 57),(R (R Z1582 u96 96) u127 127),(R (R Z1582 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u100 Z1775 100),(R u125 Z3186 125),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u71 Z730 71),Z2122,Z3603,(R u71 Z730 71)⟩,⟨(R u70 Z1103 70),(R u63 Z2398 63),Z4034,(R u70 Z1103 70)⟩,⟨(R u12 Z1389 12),Z2761,Z4141,(R u12 Z1389 12)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R u100 Z1851 100) u108 108),Z3319,(R (R Z417 u89 89) u105 105)⟩,⟨(R u50 Z858 50),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3735,(R u50 Z858 50)⟩,⟨(R u71 Z1152 71),(R Z2482 u108 108),Z4058,(R u71 Z1152 71)⟩,⟨(R Z1450 u61 61),(R u63 Z2808 63),(R Z1450 u61 61),(R Z1450 u61 61)⟩⟩,⟨⟨Z519,(R u70 Z1946 70),Z3384,Z519⟩,⟨Z926,(R Z2300 u61 61),Z3824,Z926⟩,⟨(R u57 Z1235 57),(R (R Z2615 u52 52) u59 59),Z4085,(R u57 Z1235 57)⟩,⟨Z1525,(R Z2854 u127 127),Z1525,Z1525⟩⟩,⟨⟨(R u70 Z661 70),(R u71 Z2004 71),Z3546,(R u70 Z661 70)⟩,⟨Z985,Z2359,Z3862,Z985⟩,⟨(R Z1345 u59 59),(R u100 Z2690 100),Z4117,(R Z1345 u59 59)⟩,⟨(R u1 Z1647 1),Z3096,(R u1 Z1647 1),(R u1 Z1647 1)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1783,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R (R (R Z791 u72 72) u76 76) u96 96),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3633,(R (R (R Z791 u72 72) u76 76) u96 96)⟩,⟨(R u7 Z1118 7),Z2412,Z4040,(R u7 Z1118 7)⟩,⟨Z1403,Z2767,Z4145,Z1403⟩⟩,⟨⟨(R u12 Z433 12),(R Z1874 u5 5),Z3331,(R u12 Z433 12)⟩,⟨Z872,(R u44 (R u12 Z2227 12) 44),Z3775,Z872⟩,⟨Z1158,(R u57 (R u50 Z2490 50) 57),Z4063,Z1158⟩,⟨(R Z1475 u89 89),(R u63 Z2817 63),(R Z1475 u89 89),(R Z1475 u89 89)⟩⟩,⟨⟨Z596,(R u7 Z1971 7),Z3390,Z596⟩,⟨Z933,(R Z2324 u105 105),Z3828,Z933⟩,⟨Z1286,Z2639,(R (R Z4091 u32 32) u96 96),Z1286⟩,⟨(R u63 Z1547 63),(R (R Z2880 u52 52) u64 64),(R u63 Z1547 63),(R u63 Z1547 63)⟩⟩,⟨⟨(R u70 Z677 70),(R u100 Z2042 100),Z3564,(R u70 Z677 70)⟩,⟨(R Z1027 u5 5),Z2366,Z3874,(R Z1027 u5 5)⟩,⟨Z1365,(R Z2695 u114 114),Z4121,Z1365⟩,⟨(R u65 Z1673 65),(R u125 (R u121 Z3136 121) 125),(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z1715 u2 2) u36 36),(R u125 (R u121 Z3150 121) 125),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u71 Z717 71),(R u57 Z2070 57),Z3574,(R u71 Z717 71)⟩,⟨(R u6 Z1067 6),Z2382,Z3880,(R u6 Z1067 6)⟩,⟨Z1375,(R Z2726 u61 61),Z4128,Z1375⟩⟩,⟨⟨(R u71 Z313 71),(R u100 Z1829 100),Z3304,(R u71 Z313 71)⟩,⟨(R u65 Z821 65),(R u44 Z2174 44),Z3661,(R u65 Z821 65)⟩,⟨(R u7 Z1127 7),(R Z2432 u127 127),Z4048,(R u7 Z1127 7)⟩,⟨(R (R Z1426 u76 76) u96 96),Z2783,Z4158,(R (R Z1426 u76 76) u96 96)⟩⟩,⟨⟨(R (R Z468 u66 66) u76 76),(R u6 Z1918 6),Z3372,(R (R Z468 u66 66) u76 76)⟩,⟨(R (R Z897 u66 66) u114 114),(R u44 (R u12 Z2236 12) 44),Z3786,(R (R Z897 u66 66) u114 114)⟩,⟨(R (R Z1215 u72 72) u96 96),(R u57 Z2503 57),Z4074,(R (R Z1215 u72 72) u96 96)⟩,⟨Z1490,Z2829,Z1490,Z1490⟩⟩,⟨⟨Z619,(R u71 Z1988 71),Z3500,Z619⟩,⟨(R Z947 u67 67),Z2337,Z3837,(R Z947 u67 67)⟩,⟨Z1309,(R (R Z2646 u113 113) u123 123),(R (R Z4097 u32 32) u96 96),Z1309⟩,⟨(R Z1555 u32 32),Z2908,(R Z1555 u32 32),(R Z1555 u32 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z1744 u66 66) u114 114),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u71 Z726 71),(R u57 Z2081 57),Z3591,(R u71 Z726 71)⟩,⟨(R u70 Z1095 70),(R u63 Z2392 63),Z3884,(R u70 Z1095 70)⟩,⟨(R u12 Z1383 12),(R u50 Z2758 50),Z4134,(R u12 Z1383 12)⟩⟩,⟨⟨(R u65 Z396 65),(R (R u100 Z1847 100) u108 108),(R (R Z3314 u96 96) u127 127),(R u65 Z396 65)⟩,⟨Z847,Z2214,Z3696,Z847⟩,⟨(R u71 Z1146 71),Z2437,Z4053,(R u71 Z1146 71)⟩,⟨Z1431,(R Z2801 u114 114),Z4163,Z1431⟩⟩,⟨⟨Z512,(R u6 Z1925 6),Z3378,Z512⟩,⟨Z905,Z2283,Z3803,Z905⟩,⟨(R u57 Z1231 57),(R (R (R u50 Z2565 50) u52 52) u58 58),Z4080,(R u57 Z1231 57)⟩,⟨(R Z1502 u32 32),Z2844,(R Z1502 u32 32),(R Z1502 u32 32)⟩⟩,⟨⟨(R u6 Z650 6),(R u71 Z2000 71),Z3519,(R u6 Z650 6)⟩,⟨Z953,Z2345,Z3859,Z953⟩,⟨(R (R Z1320 u89 89) u122 122),(R u100 Z2681 100),Z4113,(R (R Z1320 u89 89) u122 122)⟩,⟨(R (R Z1583 u96 96) u127 127),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R Z1583 u96 96) u127 127),(R (R Z1583 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u100 Z1777 100),(R Z3210 u122 122),(R u70 Z277 70)⟩,⟨(R u71 Z732 71),Z2126,Z3610,(R u71 Z732 71)⟩,⟨Z1105,(R u63 Z2401 63),(R (R Z4035 u32 32) u96 96),Z1105⟩,⟨Z1390,Z2762,Z4142,Z1390⟩⟩,⟨⟨Z421,Z1860,Z3320,Z421⟩,⟨(R u50 Z860 50),(R (R Z2221 u108 108) u123 123),Z3737,(R u50 Z860 50)⟩,⟨(R u71 Z1153 71),(R Z2483 u108 108),Z4059,(R u71 Z1153 71)⟩,⟨(R Z1451 u61 61),(R u63 Z2811 63),(R Z1451 u61 61),(R Z1451 u61 61)⟩⟩,⟨⟨(R (R Z521 u67 67) u76 76),(R u70 Z1949 70),Z3385,(R (R Z521 u67 67) u76 76)⟩,⟨Z928,(R Z2302 u61 61),Z3825,Z928⟩,⟨Z1237,(R (R Z2616 u52 52) u59 59),Z4086,Z1237⟩,⟨Z1526,(R Z2856 u127 127),Z1526,Z1526⟩⟩,⟨⟨(R u70 Z664 70),Z2005,Z3550,(R u70 Z664 70)⟩,⟨Z999,Z2360,Z3866,Z999⟩,⟨(R Z1346 u59 59),Z2691,Z4118,(R Z1346 u59 59)⟩,⟨(R u1 Z1653 1),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u1 Z1653 1),(R u1 Z1653 1)⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),Z1786,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u7 Z295 7)⟩,⟨Z792,(R (R Z2165 u105 105) u108 108),Z3635,Z792⟩,⟨(R u7 Z1120 7),Z2413,Z4042,(R u7 Z1120 7)⟩,⟨Z1405,Z2768,Z4153,Z1405⟩⟩,⟨⟨(R u12 Z437 12),Z1880,Z3333,(R u12 Z437 12)⟩,⟨Z873,(R u44 Z2229 44),Z3776,Z873⟩,⟨Z1176,(R u57 (R u50 Z2493 50) 57),(R (R Z4064 u32 32) u96 96),Z1176⟩,⟨Z1481,Z2818,Z1481,Z1481⟩⟩,⟨⟨(R Z601 u5 5),(R u7 Z1973 7),Z3443,(R Z601 u5 5)⟩,⟨Z935,Z2329,Z3829,Z935⟩,⟨(R Z1291 u58 58),(R (R Z2641 u113 113) u123 123),(R (R Z4092 u32 32) u96 96),(R Z1291 u58 58)⟩,⟨(R u63 Z1549 63),(R (R Z2881 u52 52) u64 64),(R u63 Z1549 63),(R u63 Z1549 63)⟩⟩,⟨⟨(R u7 Z700 7),(R u100 Z2043 100),Z3566,(R u7 Z700 7)⟩,⟨Z1031,Z2367,Z3875,Z1031⟩,⟨(R (R Z1370 u89 89) u123 123),Z2700,Z4123,(R (R Z1370 u89 89) u123 123)⟩,⟨(R u65 Z1679 65),(R u125 (R u121 Z3137 121) 125),(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
