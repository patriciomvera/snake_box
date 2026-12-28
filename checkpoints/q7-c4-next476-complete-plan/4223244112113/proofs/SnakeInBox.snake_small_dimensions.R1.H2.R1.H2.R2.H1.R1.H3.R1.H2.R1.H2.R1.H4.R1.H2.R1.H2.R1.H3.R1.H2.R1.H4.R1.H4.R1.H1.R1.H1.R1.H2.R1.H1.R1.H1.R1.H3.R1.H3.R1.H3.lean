import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2466517 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3227913) (lf 286725) (lf 286725)) (node (lf 100617059360931) (lf 12215058456) (lf 100617059360931) (lf 100617059360931)) (lf 9371810785588751548590) (lf 8523620447)) (node (node (lf 139273) (lf 3178809) (lf 139273) (lf 139273)) (node (lf 3288719403) (lf 116561118134336) (lf 3288719403) (lf 3288719403)) (lf 56629748359235) (lf 128108608430249)) (node (node (lf 119307817394325) (lf 3457381) (lf 119307817394325) (lf 119307817394325)) (lf 11363464596172608667668) (lf 14027432139) (lf 69826438291535)) (node (node (lf 12819095703) (lf 16107044869) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 1531270608053633044) (lf 25502392428))) (node (node (node (lf 73733) (lf 3227925) (lf 73733) (lf 73733)) (node (lf 6789194545579406164104) (lf 105564391079976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691389105) (lf 1144037465621479630)) (node (node (lf 3422773267) (lf 3457347) (lf 3422773267) (lf 3422773267)) (node (lf 16040452267) (lf 138551887888456) (lf 16040452267) (lf 16040452267)) (lf 1477224663142154308) (lf 109411845445267746617638954)) (node (node (lf 10404369013426501148690) (lf 3408241) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1515577) (lf 6375989323) (lf 9372022478413690945710)) (node (node (lf 123708011454623) (lf 12885426183) (lf 123708011454623) (lf 123708011454623)) (lf 68723570810909) (lf 119311307448473) (lf 1720444884026638398))) (node (node (node (lf 1122313) (lf 3178785) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 119858847760436) (lf 102816082665643) (lf 102816082665643)) (lf 4765294659) (lf 15101206689)) (node (node (lf 99516071190675) (lf 3260747) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318524526761) (lf 128657893703776) (lf 97318524526761) (lf 97318524526761)) (lf 7969930299079227113608) (lf 68726792478797)) (node (node (lf 4093911069) (lf 3416479) (lf 4093911069) (lf 4093911069)) (lf 106115288703145) (lf 53331750412361) (lf 141303419314385)) (node (node (lf 11208532131) (lf 16912449543) (lf 11208532131) (lf 11208532131)) (lf 139100905971885) (lf 1558295504352788506) (lf 141304358772929))) (node (node (node (lf 1679517) (lf 3244331) (lf 1679517) (lf 1679517)) (node (lf 4094009381) (lf 16107618416) (lf 4094009381) (lf 4094009381)) (lf 5167947843) (lf 1603340847549022244)) (node (node (lf 100615582834835) (lf 3473751) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959840803) (lf 139654083887216) (lf 3959840803) (lf 3959840803)) (lf 129206509478091) (lf 1080994218401956012)) (node (node (lf 4228128799) (lf 12080021509) (lf 4228128799) (lf 4228128799)) (lf 34638710399003) (lf 8265082710607389065360) (lf 2039991)) (node (node (lf 99517413531813) (lf 14227767313) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405495) (lf 16980386005) (lf 3187075)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1384489) (lf 116558433779736) (lf 1384489) (lf 1384489)) (lf 9371806279240076607646) (lf 6376087631)) (node (node (lf 1187977) (lf 3440955) (lf 1187977) (lf 1187977)) (node (lf 3154468903) (lf 128655746220096) (lf 3154468903) (lf 3154468903)) (lf 6912794691) (lf 136904835670185)) (node (node (lf 6789122479188201341064) (lf 3408231) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366442524820) (lf 14027432133) (lf 140203907735787)) (node (node (lf 1318945) (lf 16912449541) (lf 1318945) (lf 1318945)) (lf 68723839311931) (lf 14295802005) (lf 208915598770236))) (node (node (node (lf 1122437) (lf 3227927) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123400) (lf 123156577386536) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728441) (lf 1843297)) (node (node (lf 10403111059) (lf 3342661) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 126458065109076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147973) (lf 130857723322570)) (node (node (lf 102815008776339) (lf 3359091) (lf 102815008776339) (lf 102815008776339)) (lf 35737953443865) (lf 7449862223) (lf 1657386792662171696)) (node (node (lf 123708011454617) (lf 14227767303) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187741) (lf 136904298930329) (lf 141304358887647))) (node (node (node (lf 79791760605864921497911300) (lf 3178789) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129205167038635) (lf 131953475846196) (lf 129205167038635) (lf 129205167038635)) (lf 5570617411) (lf 876643)) (node (node (lf 99516339658901) (lf 3211601) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030849705) (lf 139653010145376) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443753096) (lf 68727060930637)) (node (node (lf 10537361557) (lf 3539325) (lf 10537361557) (lf 10537361557)) (lf 136901614280873) (lf 62128917192777) (lf 9445818464107210014928)) (node (node (lf 1351717) (lf 10200743953) (lf 1351717) (lf 1351717)) (lf 9298023808194401697948) (lf 14698504347) (lf 141304224686305))) (node (node (node (lf 253959) (lf 3178801) (lf 253959) (lf 253959)) (node (lf 11879686315) (lf 105565599039546) (lf 11879686315) (lf 11879686315)) (lf 5704851525) (lf 61029808136231)) (node (node (lf 819738705199775878) (lf 3440987) (lf 819738705199775878) (lf 819738705199775878)) (lf 33538930286643) (lf 129207314800843) (lf 62129856929895)) (node (node (lf 6375596059) (lf 12482723845) (lf 6375596059) (lf 6375596059)) (lf 11584834534455804051482) (lf 6107603027) (lf 139654621610166)) (node (node (lf 810742502202318980) (lf 15033573472) (lf 810742502202318980) (lf 810742502202318980)) (lf 106115691372719) (lf 16980287693) (lf 3260675)))) (node (node (node (node (lf 1204359) (lf 3162383) (lf 1204359) (lf 1204359)) (node (lf 10920688686960707141640) (lf 128653061865496) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 35738356162593) (lf 69825364451359)) (node (node (lf 1204243) (lf 3350935) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 139650862661696) (lf 7449468967) (lf 7449468967)) (lf 127007083520195) (lf 1117020816129196200)) (node (node (lf 7969822190145161576584) (lf 3359083) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091735) (lf 15906480325) (lf 132507192058031)) (node (node (lf 53328528777241) (lf 10201653272) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860077) (lf 188022797254678) (lf 140754468831420))) (node (node (node (lf 73735) (lf 3522841) (lf 73735) (lf 73735)) (node (lf 58827026571307) (lf 16644374568) (lf 58827026571307) (lf 58827026571307)) (lf 106115288670369) (lf 1585320401457250336)) (node (node (lf 29139004465171) (lf 3375433) (lf 29139004465171) (lf 29139004465171)) (node (lf 62126769446959) (lf 138552693194836) (lf 62126769446959) (lf 62126769446959)) (lf 119311039013061) (lf 130857655943338)) (node (node (lf 837756402579759250) (lf 3506547) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107974297) (lf 16040730831) (lf 132507192107185)) (node (node (lf 8265006124671490523280) (lf 15033491552) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139100906021045) (lf 1117015867454554264) (lf 140203773386943))) (node (node (node (lf 7379454313395251101828) (lf 3309863) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 837765199746654370) (lf 12483739706) (lf 837765199746654370) (lf 837765199746654370)) (lf 13356277955) (lf 6913024067)) (node (node (lf 7822122132367603810436) (lf 3391829) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132504104607917) (lf 138553901154406) (lf 132504104607917) (lf 132504104607917)) (lf 58829979623499) (lf 110016824881924623630434348)) (node (node (lf 12684894365) (lf 3441023) (lf 12684894365) (lf 12684894365)) (lf 136902151184537) (lf 114912858317001) (lf 9445818464106941382832)) (node (node (lf 29140078370853) (lf 12080021521) (lf 29140078370853) (lf 29140078370853)) (lf 1564735) (lf 16980386011) (lf 141303956250817))) (node (node (node (lf 9961593105864873607174) (lf 3227955) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686309) (lf 123157785346106) (lf 11879686309) (lf 11879686309)) (lf 117111478853827) (lf 16040927463)) (node (node (lf 18143619768341) (lf 3375457) (lf 18143619768341) (lf 18143619768341)) (lf 33538661834773) (lf 1053962173263995074) (lf 62129856897071)) (node (node (lf 86441664369572614550798358) (lf 13422362629) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105016045559979) (lf 680003) (lf 16712016089)) (node (node (lf 56628003282983) (lf 16107315312) (lf 56628003282983) (lf 56628003282983)) (lf 105015911309487) (lf 1135030266031145116) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 3293455) (lf 1597587) (lf 1597587)) (node (lf 101716168335497) (lf 139648178307096) (lf 101716168335497) (lf 101716168335497)) (lf 11806208975238511067168) (lf 140202833862875)) (node (node (lf 5570207763) (lf 3522881) (lf 5570207763) (lf 5570207763)) (node (lf 12819243183) (lf 126457259802696) (lf 12819243183) (lf 12819243183)) (lf 1035941177349128326) (lf 59930564976683)) (node (node (lf 50031738740763) (lf 3342701) (lf 50031738740763) (lf 50031738740763)) (lf 12819292327) (lf 5436465223) (lf 140203773485263)) (node (node (lf 87046200935750735069642768) (lf 1490951) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723839311925) (lf 123709622493385) (lf 210015244632126))) (node (node (node (lf 1122439) (lf 3277083) (lf 1122439) (lf 1122439)) (node (lf 58827831894059) (lf 102266661453876) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595545760) (lf 123710025179345)) (node (node (lf 46732801155093) (lf 3539273) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446953) (lf 131956025983066) (lf 62126769446953) (lf 62126769446953)) (lf 128106595131529) (lf 62129722712109)) (node (node (lf 2214830107) (lf 3187075) (lf 2214830107) (lf 2214830107)) (lf 136902151184567) (lf 16040714439) (lf 141303419347177)) (node (node (lf 3422871587) (lf 16107044871) (lf 3422871587) (lf 3422871587)) (lf 106115557138589) (lf 50033349713947) (lf 141304359002305))) (node (node (node (lf 630813) (lf 3457321) (lf 630813) (lf 630813)) (node (lf 3288703019) (lf 14631223386) (lf 3288703019) (lf 3288703019)) (lf 1613893) (lf 7315677253)) (node (node (lf 1677910035) (lf 3539285) (lf 1677910035) (lf 1677910035)) (node (lf 8855301943827497320592) (lf 138554169589866) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 12175256455500821782594) (lf 139104127639757)) (node (node (lf 1548445) (lf 1089543) (lf 1548445) (lf 1548445)) (lf 9150418326558640242840) (lf 123709085556937) (lf 679987)) (node (node (lf 88253503491431971867082756) (lf 12482723857) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823350956063) (lf 14698586269) (lf 9482770506747171569856))) (node (node (node (lf 1433759) (lf 3424565) (lf 1433759) (lf 1433759)) (node (lf 15906218149) (lf 16644522042) (lf 15906218149) (lf 15906218149)) (lf 954875284410613892) (lf 136905372803303)) (node (node (lf 119307280507029) (lf 3514795) (lf 119307280507029) (lf 119307280507029)) (lf 11363464596172608782372) (lf 7315497035) (lf 61030076833871)) (node (node (lf 14966595743) (lf 15033475168) (lf 14966595743) (lf 14966595743)) (lf 104466222637210) (lf 1744981) (lf 141303956054201)) (node (node (lf 100616656707747) (lf 17046683665) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866527) (lf 6510338139) (lf 3547567))))) (node (node (node (node (node (lf 286739) (lf 3326217) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 102264782405656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588751548574) (lf 6510338079)) (node (node (lf 270353) (lf 3211577) (lf 270353) (lf 270353)) (node (lf 3288719399) (lf 119859653066816) (lf 3288719399) (lf 3288719399)) (lf 56630151028807) (lf 136905372803273)) (node (node (lf 101715094446217) (lf 3506533) (lf 101715094446217) (lf 101715094446217)) (lf 103916265447573) (lf 13758980293) (lf 69826438291503)) (node (node (lf 14966579351) (lf 16107217008) (lf 14966579351) (lf 14966579351)) (lf 35738222026805) (lf 1531270608053633044) (lf 208915598770236))) (node (node (node (lf 172037) (lf 3277077) (lf 172037) (lf 172037)) (node (lf 8560118009301034123428) (lf 109962437656616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744825) (lf 1144037465621479582)) (node (node (lf 5570256915) (lf 3178821) (lf 5570256915) (lf 5570256915)) (node (lf 12819226791) (lf 139651399532616) (lf 12819226791) (lf 12819226791)) (lf 1477220814650114056) (lf 13355929156955920744490)) (node (node (lf 102815008792731) (lf 3441009) (lf 102815008792731) (lf 102815008792731)) (lf 35737953542185) (lf 7449731147) (lf 1974385)) (node (node (lf 106113677893785) (lf 12886007872) (lf 106113677893785) (lf 106113677893785)) (lf 95507501207548606221221916) (lf 136903762026649) (lf 17249067247))) (node (node (node (lf 40134926082057) (lf 3211553) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204361732267) (lf 123157382692916) (lf 129204361732267) (lf 129204361732267)) (lf 5033730115) (lf 123709622460577)) (node (node (lf 117108257235091) (lf 3293515) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751783085) (lf 131956428636256) (lf 106114751783085) (lf 106114751783085)) (lf 8560226109437932765320) (lf 8389533805)) (node (node (lf 4093878293) (lf 3441021) (lf 4093878293) (lf 4093878293)) (lf 106115288703129) (lf 62128917192783) (lf 141303419314353)) (node (node (lf 11476967587) (lf 16912539772) (lf 11476967587) (lf 11476967587)) (lf 139100905971869) (lf 12765570287405265141786) (lf 141304224751857))) (node (node (node (lf 1679533) (lf 3260715) (lf 1679533) (lf 1679533)) (node (lf 7315234853) (lf 2031798) (lf 7315234853) (lf 7315234853)) (lf 5704818755) (lf 195720318058532)) (node (node (lf 100615985504407) (lf 3490135) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959840787) (lf 16913465468) (lf 3959840787) (lf 3959840787)) (lf 129206375243971) (lf 1135037413930401964)) (node (node (lf 6375612447) (lf 12080685108) (lf 6375612447) (lf 6375612447)) (lf 34638576115755) (lf 8855378520966094717072) (lf 2089191)) (node (node (lf 774711505958748292) (lf 14228267092) (lf 774711505958748292) (lf 774711505958748292)) (lf 106115691405487) (lf 15101239453) (lf 3195139)))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 119856968712216) (lf 26940786663461) (lf 26940786663461)) (lf 1581121) (lf 8523604059)) (node (node (lf 1319057) (lf 3522875) (lf 1319057) (lf 1319057)) (node (lf 4228243499) (lf 131954281152576) (lf 4228243499) (lf 4228243499)) (lf 6912860231) (lf 1117024664621465800)) (node (node (lf 7969714099905612644488) (lf 3424615) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101167217803412) (lf 1712333) (lf 132507192090831)) (node (node (lf 35736342749209) (lf 16912523388) (lf 35736342749209) (lf 35736342749209)) (lf 33539064504365) (lf 118761551593620) (lf 17249050861))) (node (node (node (lf 1220741) (lf 3277079) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034107016) (lf 126455112319016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557105825) (lf 53332689952801)) (node (node (lf 84672462880915) (lf 3211591) (lf 84672462880915) (lf 84672462880915)) (node (lf 1450033) (lf 128657088397396) (lf 1450033) (lf 1450033)) (lf 119311039013063) (lf 130857723322538)) (node (node (lf 120407194820755) (lf 3391859) (lf 120407194820755) (lf 120407194820755)) (lf 1405158271937216536) (lf 14027448523) (lf 1657386792661942320)) (node (node (lf 7084274890716363292816) (lf 14228185172) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472891) (lf 136903761928345) (lf 141304358756543))) (node (node (node (lf 110512261243017) (lf 3227941) (lf 110512261243017) (lf 110512261243017)) (node (lf 102816082649251) (lf 16644472884) (lf 102816082649251) (lf 102816082649251)) (lf 6644359235) (lf 811075)) (node (node (lf 117108525703317) (lf 3244369) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607919) (lf 128658296356966) (lf 132504104607919) (lf 132504104607919)) (lf 1663051) (lf 68727060930605)) (node (node (lf 12684861595) (lf 3359103) (lf 12684861595) (lf 12684861595)) (lf 136901614280857) (lf 101553310987325458780586000) (lf 9445818464107210014896)) (node (node (lf 29139809902627) (lf 10201735192) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401632412) (lf 122060489179290) (lf 141304224686273))) (node (node (node (lf 385055) (lf 3211569) (lf 385055) (lf 385055)) (node (lf 11611234469) (lf 109963645616186) (lf 11611234469) (lf 11611234469)) (lf 5704884293) (lf 1612349146651181126)) (node (node (lf 819742003801809030) (lf 3490139) (lf 819742003801809030) (lf 819742003801809030)) (lf 31339638579237) (lf 129207314768067) (lf 69826572574827)) (node (node (lf 4228112407) (lf 12483338298) (lf 4228112407) (lf 4228112407)) (lf 11584834534455803985946) (lf 5704933443) (lf 17249018089)) (node (node (lf 1368103) (lf 15435874321) (lf 1368103) (lf 1368103)) (lf 106115691372703) (lf 16980287645) (lf 3293443)))) (node (node (node (node (lf 1335431) (lf 3211535) (lf 1335431) (lf 1335431)) (node (lf 10920724719606218129416) (lf 131951596797976) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 11806208975238779568176) (lf 8523604047)) (node (node (lf 1543675923) (lf 3375425) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 116561655005256) (lf 7449600047) (lf 7449600047)) (lf 127007486189767) (lf 1925227)) (node (node (lf 7969822190145161560200) (lf 3391851) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819308727) (lf 1941709) (lf 140203907735759)) (node (node (lf 53330676293661) (lf 11275395112) (lf 53330676293661) (lf 53330676293661)) (lf 68723570860061) (lf 188021991850006) (lf 2089087))) (node (node (node (lf 188423) (lf 3162395) (lf 188423) (lf 188423)) (node (lf 32438613270563) (lf 138549740404776) (lf 32438613270563) (lf 32438613270563)) (lf 141300197630113) (lf 1585320401457250336)) (node (node (lf 46732801122323) (lf 3408201) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416605737) (lf 139652204838996) (lf 35737416605737) (lf 35737416605737)) (lf 128107132035269) (lf 1941613)) (node (node (lf 981871590655615122) (lf 3539315) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297269) (lf 14966972619) (lf 141303419363561)) (node (node (lf 2617548835) (lf 15435874311) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 1794139) (lf 1153061708313116862))) (node (node (node (lf 237573) (lf 3375401) (lf 237573) (lf 237573)) (node (lf 1053937981860438178) (lf 12886392896) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624713411) (lf 6913024035)) (node (node (lf 7822230220957683957892) (lf 3424597) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607913) (lf 139653412798566) (lf 132504104607913) (lf 132504104607913)) (lf 58829174300739) (lf 139104396091627)) (node (node (lf 1319069) (lf 3473791) (lf 1319069) (lf 1319069)) (lf 136901614182553) (lf 123709085573321) (lf 9445818463007429755056)) (node (node (lf 3020234789) (lf 12080783412) (lf 3020234789) (lf 3020234789)) (lf 35738356244511) (lf 15101288605) (lf 141303956119745))) (node (node (node (lf 1302663) (lf 3277107) (lf 1302663) (lf 1302663)) (node (lf 12685025453) (lf 126456320278586) (lf 12685025453) (lf 12685025453)) (lf 117111747289283) (lf 16040911015)) (node (node (lf 10330428900450345598996) (lf 3408225) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 29140480991253) (lf 1679437) (lf 69826572574799)) (node (node (lf 10805829787) (lf 13422862408) (lf 10805829787) (lf 10805829787)) (lf 105016045559963) (lf 679955) (lf 16712016057)) (node (node (lf 10846892702916925472774) (lf 2031633) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 105015911309471) (lf 1135026967093543068) (lf 3449251)))) (node (node (node (node (lf 1597603) (lf 3326223) (lf 1597603) (lf 1597603)) (node (lf 97318121808009) (lf 98967321215016) (lf 97318121808009) (lf 97318121808009)) (lf 11806208974138999439392) (lf 123710025195679)) (node (node (lf 1812127763) (lf 3547567) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 128656283091016) (lf 16040468655) (lf 16040468655)) (lf 1646665) (lf 61030076801067)) (node (node (lf 50031738707987) (lf 3285391) (lf 50031738707987) (lf 50031738707987)) (lf 12819292311) (lf 6376005711) (lf 9372026984762366017742)) (node (node (lf 123705863954589) (lf 1491079) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311917) (lf 136904298930389) (lf 210015244501054))) (node (node (node (lf 1237127) (lf 3440925) (lf 1237127) (lf 1237127)) (node (lf 58827831861283) (lf 105565196386356) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595480224) (lf 123710025113761)) (node (node (lf 46732801187861) (lf 3162443) (lf 46732801187861) (lf 46732801187861)) (node (lf 91880723694654925561987088) (lf 16644784218) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128107668971721) (lf 8389501035)) (node (node (lf 1946378261) (lf 3219847) (lf 1946378261) (lf 1946378261)) (lf 101717107875993) (lf 16040845519) (lf 132507057856721)) (node (node (lf 3422904355) (lf 16107233392) (lf 3422904355) (lf 3422904355)) (lf 139101174472885) (lf 1558297154224275530) (lf 141304358969585))) (node (node (node (lf 630829) (lf 3522857) (lf 630829) (lf 630829)) (node (lf 3020251173) (lf 15033876576) (lf 3020251173) (lf 3020251173)) (lf 46734143692867) (lf 195720318304324)) (node (node (lf 2080579607) (lf 3359063) (lf 2080579607) (lf 2080579607)) (node (lf 3959857203) (lf 139653681234026) (lf 3959857203) (lf 3959857203)) (lf 12175328513094859710530) (lf 139104127639725)) (node (node (lf 1302559) (lf 1089553) (lf 1302559) (lf 1302559)) (lf 9150449853405433495704) (lf 132505178579145) (lf 203416228479026)) (node (node (lf 95119098552483) (lf 12885426193) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705583) (lf 16980336845) (lf 9482770506746634698944))) (node (node (node (lf 1695903) (lf 3473717) (lf 1695903) (lf 1695903)) (node (lf 15906349229) (lf 138550948364346) (lf 15906349229) (lf 15906349229)) (lf 954875284611965060) (lf 132506789404873)) (node (node (lf 119307817394327) (lf 3375461) (lf 119307817394327) (lf 119307817394327)) (lf 11363464596172608782356) (lf 5436448837) (lf 61030076833839)) (node (node (lf 10671579287) (lf 15435874309) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 46734814781461) (lf 136904835801273)) (node (node (lf 127004935774371) (lf 17046839422) (lf 127004935774371) (lf 127004935774371)) (lf 140200551833775) (lf 69825498701915) (lf 3383707))))) (node (node (node (node (node (lf 548883) (lf 3178765) (lf 548883) (lf 548883)) (node (lf 8486322024707362447494) (lf 105563317338136) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9371810785588751483038) (lf 69825498701903)) (node (node (lf 401425) (lf 3359035) (lf 401425) (lf 401425)) (node (lf 4228259887) (lf 123158187999296) (lf 4228259887) (lf 4228259887)) (lf 6912811079) (lf 136905372803241)) (node (node (lf 119309428007061) (lf 3539301) (lf 119309428007061) (lf 119309428007061)) (lf 103915996881045) (lf 1679563) (lf 110620845065368920025317422)) (node (node (lf 14966841503) (lf 2031621) (lf 14966841503) (lf 14966841503)) (lf 35738222026797) (lf 186922681532436) (lf 25502392380))) (node (node (node (lf 303109) (lf 3326229) (lf 303109) (lf 303109)) (node (lf 8560081976655523119240) (lf 116559507521576) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744801) (lf 1144037465621381278)) (node (node (lf 10134659219) (lf 3195205) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 119860995244116) (lf 16040452263) (lf 16040452263)) (lf 1477224663142154248) (lf 13355938164155175485482)) (node (node (lf 102814874558611) (lf 3457393) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542169) (lf 6375989319) (lf 62129856946257)) (node (node (lf 123705863938201) (lf 13422362631) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187765) (lf 136904298930377) (lf 17249067231))) (node (node (node (lf 79790579942186610048679940) (lf 3277089) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102815948431523) (lf 126455917625396) (lf 102815948431523) (lf 102815948431523)) (lf 6644342851) (lf 9445746397715736690848)) (node (node (lf 99516339626131) (lf 3342667) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 16644833376) (lf 132503030849709) (lf 132503030849709)) (lf 8560262138234951729288) (lf 7584194637)) (node (node (lf 10478020867438799962132) (lf 3473789) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 136902151184565) (lf 53331750395977) (lf 132506789224625)) (node (node (lf 11476983971) (lf 17046683655) (lf 11476983971) (lf 11476983971)) (lf 7084401006900703232156) (lf 14967070923) (lf 141304224751841))) (node (node (node (lf 918828892453732484) (lf 3309867) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315365933) (lf 16912924796) (lf 7315365933) (lf 7315365933)) (lf 46734412161093) (lf 1892455)) (node (node (lf 100615985488019) (lf 3359067) (lf 100615985488019) (lf 100615985488019)) (node (lf 11289668610479358230546) (lf 17047683198) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 129207314784459) (lf 1135039063399170220)) (node (node (lf 2080595991) (lf 1490949) (lf 2080595991) (lf 2080595991)) (lf 34638576115739) (lf 8855446076609906966672) (lf 2089143)) (node (node (lf 810740302977712260) (lf 14630469649) (lf 810740302977712260) (lf 810740302977712260)) (lf 106115691405471) (lf 16980385997) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 1335429) (lf 1335429)) (node (lf 31339370061861) (lf 123155503644696) (lf 31339370061861) (lf 31339370061861)) (lf 35738356260897) (lf 6376087583)) (node (node (lf 1450129) (lf 3277117) (lf 1450129) (lf 1450129)) (node (lf 7449468971) (lf 16644571200) (lf 7449468971) (lf 7449468971)) (lf 98531217785703672605851654) (lf 1117024664621465768)) (node (node (lf 7969822190145161576596) (lf 3457383) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366241058964) (lf 15906513101) (lf 132507192090799)) (node (node (lf 53328528793625) (lf 17046683653) (lf 53328528793625) (lf 53328528793625)) (lf 33539064504349) (lf 188022797254726) (lf 17249050813))) (node (node (node (lf 1351813) (lf 3408153) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 128654135607336) (lf 1400875) (lf 1400875)) (lf 141300197728433) (lf 193520556818512)) (node (node (lf 1220629) (lf 3227975) (lf 1220629) (lf 1220629)) (node (lf 35737416622121) (lf 131955623329876) (lf 35737416622121) (lf 35737416622121)) (lf 128107132035271) (lf 1071986469458493610)) (node (node (lf 120409073901723) (lf 3424627) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719541) (lf 14027448519) (lf 1657386792527724592)) (node (node (lf 8264866511433774596240) (lf 14630469639) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103916399665325) (lf 1117015867454554312) (lf 17114718399))) (node (node (node (lf 6198790635083801870468) (lf 3211559) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167055019) (lf 138550545711156) (lf 129205167055019) (lf 129205167055019)) (lf 6644392003) (lf 811043)) (node (node (lf 117110136316053) (lf 3342673) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751766697) (lf 131956831289446) (lf 106114751766697) (lf 106114751766697)) (lf 50032947060803) (lf 8389501005)) (node (node (lf 1286299) (lf 3383707) (lf 1286299) (lf 1286299)) (lf 106115288604825) (lf 101553901283135817486237712) (lf 8892402629997261095088)) (node (node (lf 2751766563) (lf 11274616849) (lf 2751766563) (lf 2751766563)) (lf 9298010295745849426076) (lf 15101288661) (lf 141304224555201))) (node (node (node (lf 647199) (lf 3309873) (lf 647199) (lf 647199)) (node (lf 12684992683) (lf 116560715481146) (lf 12684992683) (lf 12684992683)) (lf 97926090784102505085681668) (lf 1612349146651181094)) (node (node (lf 819742003734659206) (lf 3539291) (lf 819742003734659206) (lf 819742003734659206)) (lf 31339638579221) (lf 981897982156300482) (lf 69826572574823)) (node (node (lf 6375596055) (lf 12885426181) (lf 6375596055) (lf 6375596055)) (lf 11584825526706189451290) (lf 5704933395) (lf 17249018073)) (node (node (lf 25841275035683) (lf 15704342545) (lf 25841275035683) (lf 25841275035683)) (lf 140200686117039) (lf 1135030266031145164) (lf 3326211)))) (node (node (node (node (lf 1597575) (lf 3244303) (lf 1597575) (lf 1597575)) (node (lf 97318121824421) (lf 16644243480) (lf 97318121824421) (lf 97318121824421)) (lf 11806208975238779568160) (lf 8523603999)) (node (node (lf 1812111379) (lf 3408193) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 119860189937736) (lf 11879702699) (lf 11879702699)) (lf 1035937878814244998) (lf 61030211084363)) (node (node (lf 1269787) (lf 3441003) (lf 1269787) (lf 1269787)) (lf 12416639143) (lf 1695823) (lf 140203907735727)) (node (node (lf 53330676293657) (lf 12080021511) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977645) (lf 188022797156374) (lf 69826438225983))) (node (node (node (lf 319495) (lf 3195163) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 139649252048936) (lf 58827831877675) (lf 58827831877675)) (lf 7121298999747529801888) (lf 193520556703776)) (node (node (lf 29139004497941) (lf 3424585) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695672361) (lf 123159932829786) (lf 62125695672361) (lf 62125695672361)) (lf 114912455598217) (lf 7584194667)) (node (node (lf 981886983952629915) (lf 3252619) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288719529) (lf 16040714443) (lf 132507192074449)) (node (node (lf 2885984291) (lf 15436144742) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 52232909905995) (lf 141304359002361))) (node (node (node (lf 368645) (lf 3408169) (lf 368645) (lf 368645)) (node (lf 1053944579064422562) (lf 13423263816) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624729795) (lf 7181459523)) (node (node (lf 7822230220957885309060) (lf 3473749) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7084346957107568115856) (lf 131957099724906) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 58829979639883) (lf 132507057873101)) (node (node (lf 12684861589) (lf 3506559) (lf 12684861589) (lf 12684861589)) (lf 7084382990303170461848) (lf 132505178595529) (lf 811091)) (node (node (lf 3557105701) (lf 1490961) (lf 3557105701) (lf 3557105701)) (lf 69823350956091) (lf 14698586317) (lf 141303419248833))) (node (node (node (lf 1433735) (lf 3375413) (lf 1433735) (lf 1433735)) (node (lf 15906250925) (lf 128655343566906) (lf 15906250925) (lf 15906250925)) (lf 117111747322053) (lf 15503777959)) (node (node (lf 10330428900450345582600) (lf 3440993) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 33538930286629) (lf 5436448843) (lf 69826572574767)) (node (node (lf 10805829783) (lf 14227767301) (lf 10805829783) (lf 10805829783)) (lf 105015911211163) (lf 6107586627) (lf 16711884985)) (node (node (lf 10847144907794593103878) (lf 2031761) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 140200551866551) (lf 1135030265628426396) (lf 3482023)))) (node (node (node (node (lf 873787397950718084) (lf 3178773) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104984289445) (lf 12215189544) (lf 128104984289445) (lf 128104984289445)) (lf 106115691421873) (lf 140202699612367)) (node (node (lf 3422740499) (lf 3391811) (lf 3422740499) (lf 3422740499)) (node (lf 11745452199) (lf 131954818023496) (lf 11745452199) (lf 11745452199)) (lf 44535120453701) (lf 13355938164705535475786)) (node (node (lf 10404224882845128286226) (lf 3309935) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12282290327) (lf 7449747535) (lf 9372026984762366017710)) (node (node (lf 106113677910169) (lf 12482723847) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311901) (lf 123709622493337) (lf 1720444884026638398))) (node (node (node (lf 1368199) (lf 3522845) (lf 1368199) (lf 1368199)) (node (lf 10994520702001000833058) (lf 109963242962996) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933327044768) (lf 141302345490593)) (node (node (lf 83417800140907063963435012) (lf 3195211) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91882494582086001678942224) (lf 139652607492186) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 119311039013001) (lf 7315742797)) (node (node (lf 4093878299) (lf 3375485) (lf 4093878299) (lf 4093878299)) (lf 136901614297257) (lf 8781650092566125297862) (lf 132507057856689)) (node (node (lf 6644129827) (lf 2031623) (lf 6644129827) (lf 6644129827)) (lf 139101174472877) (lf 1558297154224275482) (lf 141304358904033))) (node (node (node (lf 9887797121271134814212) (lf 3162411) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315234859) (lf 15436529766) (lf 7315234859) (lf 7315234859)) (lf 4899512387) (lf 195720318304292)) (node (node (lf 10256524826167014998022) (lf 3408215) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557187619) (lf 16644964464) (lf 3557187619) (lf 3557187619)) (lf 12175328519692063703115) (lf 139104396091597)) (node (node (lf 2214846491) (lf 10201636888) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 132506252353741) (lf 2089209)) (node (node (lf 99517145063587) (lf 12886089792) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705567) (lf 16980336797) (lf 9482770504547611443392))) (node (node (node (lf 1695919) (lf 3506485) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486564) (lf 139650460008506) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630279) (lf 132506789404841)) (node (node (lf 101715094462601) (lf 3391845) (lf 101715094462601) (lf 101715094462601)) (lf 11363446580124630417428) (lf 7315529805) (lf 69826438324303)) (node (node (lf 12819095707) (lf 15436128358) (lf 12819095707) (lf 12819095707)) (lf 103366643761306) (lf 186922681647172) (lf 1153058409375531192)) (node (node (lf 100617059377319) (lf 92369177608216) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833759) (lf 53332690034719) (lf 3178761))))) (node (node (node (node (node (lf 548899) (lf 3195149) (lf 548899) (lf 548899)) (node (lf 8486322024707295297670) (lf 109961363914776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588483047582) (lf 69825498701855)) (node (node (lf 663569) (lf 3391803) (lf 663569) (lf 663569)) (node (lf 7449485359) (lf 126456722931776) (lf 7449485359) (lf 7449485359)) (lf 56630151012419) (lf 132506789159081)) (node (node (lf 101715631349897) (lf 3359079) (lf 101715631349897) (lf 101715631349897)) (lf 103366442524836) (lf 15906480331) (lf 132507192090855)) (node (node (lf 8191210140627843104918) (lf 2031749) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026781) (lf 14564368581) (lf 208915598770236))) (node (node (node (lf 565253) (lf 3162391) (lf 565253) (lf 565253)) (node (lf 8560118005452542083208) (lf 119858042454056) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557171377) (lf 1144036915530023070)) (node (node (lf 10403094675) (lf 3227973) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 123159530176596) (lf 16040583343) (lf 16040583343)) (lf 1477224663142137864) (lf 131407411765419)) (node (node (lf 120409073885339) (lf 3482023) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 7449731143) (lf 1657386792662171728)) (node (node (lf 123708011454621) (lf 13422878792) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187757) (lf 123709622395033) (lf 17249067199))) (node (node (node (lf 79791760533807327459983364) (lf 3457315) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129204227498147) (lf 128654940913716) (lf 129204227498147) (lf 129204227498147)) (lf 5033746499) (lf 843875)) (node (node (lf 117110136283283) (lf 3178833) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783081) (lf 138553498501216) (lf 106114751783081) (lf 106114751783081)) (lf 8560262142083443769480) (lf 7584194605)) (node (node (lf 10805813403) (lf 3506557) (lf 10805813403) (lf 10805813403)) (lf 101716973658265) (lf 62128917192781) (lf 141303419117745)) (node (node (lf 93469629776035) (lf 17046757502) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401697964) (lf 14967070875) (lf 141304224751809))) (node (node (node (lf 253969) (lf 3457325) (lf 253969) (lf 253969)) (node (lf 90673421238059478307651620) (lf 17047142526) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5167980613) (lf 61029808365639)) (node (node (lf 711652314142883974) (lf 3391835) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1482805) (lf 139654889193596) (lf 1482805) (lf 1482805)) (lf 129206509461699) (lf 1957999)) (node (node (lf 4228112411) (lf 1491077) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051498) (lf 696403) (lf 1892535)) (node (node (lf 810742502000967812) (lf 15033171985) (lf 810742502000967812) (lf 810742502000967812)) (lf 140200686117051) (lf 16980385949) (lf 3227907)))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 1597573) (lf 1597573)) (node (lf 10920724719606218145828) (lf 126454038577176) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 35738356228129) (lf 69825364451407)) (node (node (lf 1712273) (lf 3277119) (lf 1712273) (lf 1712273)) (node (lf 4228243495) (lf 138551351017536) (lf 4228243495) (lf 4228243495)) (lf 113812943986883) (lf 1080992019110232232)) (node (node (lf 7969822186296669536392) (lf 3506535) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163456660) (lf 1679557) (lf 132507192058063)) (node (node (lf 53330676293663) (lf 17046741118) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860085) (lf 1540282755110715414) (lf 16980484285))) (node (node (node (lf 1613957) (lf 3424537) (lf 1613957) (lf 1613957)) (node (lf 32438747504683) (lf 131952670539816) (lf 32438747504683) (lf 32438747504683)) (lf 141300197728417) (lf 193520556818464)) (node (node (lf 29138736029715) (lf 3342663) (lf 29138736029715) (lf 29138736029715)) (node (lf 62125695688745) (lf 16644735060) (lf 62125695688745) (lf 62125695688745)) (lf 128107668906183) (lf 129758144315562)) (node (node (lf 120409073868947) (lf 3473779) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974313) (lf 14966989007) (lf 132507192107241)) (node (node (lf 8265006124671624773776) (lf 15033171975) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103916399665309) (lf 1008925627771322520) (lf 17114587327))) (node (node (node (lf 7379382255801213173892) (lf 3227943) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129205167022243) (lf 139650057355316) (lf 129205167022243) (lf 129205167022243)) (lf 97322144410151951708749891) (lf 7181492323)) (node (node (lf 117110136348821) (lf 3375445) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030833321) (lf 16644882534) (lf 132503030833321) (lf 132503030833321)) (lf 58829040083011) (lf 8389500973)) (node (node (lf 10805813397) (lf 3408255) (lf 10805813397) (lf 10805813397)) (lf 136902151184553) (lf 101553901350691461298487312) (lf 9445818464107209818288)) (node (node (lf 3557072931) (lf 11275477032) (lf 3557072931) (lf 3557072931)) (lf 9298023808193998979228) (lf 15101288653) (lf 141303956250849))) (node (node (node (lf 647215) (lf 3195187) (lf 647215) (lf 647215)) (node (lf 15906218155) (lf 119859250413626) (lf 15906218155) (lf 15906218155)) (lf 112713432342723) (lf 1612345298024710182)) (node (node (lf 1253401) (lf 3318163) (lf 1253401) (lf 1253401)) (lf 33538661834789) (lf 1053955576194228418) (lf 62129856897103)) (node (node (lf 6375858207) (lf 12885991488) (lf 6375858207) (lf 6375858207)) (lf 11584834533905444192282) (lf 745555) (lf 17249018041)) (node (node (lf 56627600613411) (lf 16107044881) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117023) (lf 1008926177527169180) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3260687) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 138548666662936) (lf 128104447402149) (lf 128104447402149)) (lf 11806208975238779502624) (lf 123710025195727)) (node (node (lf 3422724115) (lf 3440961) (lf 3422724115) (lf 3422724115)) (node (lf 11879702695) (lf 123158724870216) (lf 11879702695) (lf 11879702695)) (lf 1035941177416278150) (lf 61030211084331)) (node (node (lf 50031738724379) (lf 3457387) (lf 50031738724379) (lf 50031738724379)) (lf 105015642742935) (lf 5436465227) (lf 131407411994831)) (node (node (lf 87045020344130017658339344) (lf 12080701492) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738221977629) (lf 1540282755110715414) (lf 210015244632158))) (node (node (node (lf 581639) (lf 3244315) (lf 581639) (lf 581639)) (node (lf 58827026554915) (lf 12215287860) (lf 58827026554915) (lf 58827026554915)) (lf 9445602264933595545776) (lf 17248821471)) (node (node (lf 46731190542357) (lf 3490121) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446957) (lf 126458467762266) (lf 62126769446957) (lf 62126769446957)) (lf 128107668906181) (lf 68727060930667)) (node (node (lf 1286173) (lf 3449251) (lf 1286173) (lf 1286173)) (lf 106115288719513) (lf 14966972615) (lf 132507192074417)) (node (node (lf 2886000675) (lf 15704342535) (lf 2886000675) (lf 2886000675)) (lf 106115557138605) (lf 52232909905947) (lf 141304359002353))) (node (node (node (lf 368669) (lf 3424553) (lf 368669) (lf 368669)) (node (lf 1417261) (lf 14228570196) (lf 1417261) (lf 1417261)) (lf 111063963566275) (lf 7181459491)) (node (node (lf 1237015) (lf 3490133) (lf 1237015) (lf 1237015)) (node (lf 8855234388183685070992) (lf 16644915306) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 58829979607107) (lf 132507057873069)) (node (node (lf 1286293) (lf 3539327) (lf 1286293) (lf 1286293)) (lf 9150449853405433594024) (lf 132506252353743) (lf 811059)) (node (node (lf 3557138469) (lf 1491089) (lf 3557138469) (lf 3557138469)) (lf 69823350956079) (lf 16980336853) (lf 9482770506747171700960))) (node (node (node (lf 1695879) (lf 3391797) (lf 1695879) (lf 1695879)) (node (lf 12684992677) (lf 131953878499386) (lf 12684992677) (lf 12684992677)) (lf 918844288368394372) (lf 1071984270166769830)) (node (node (lf 88520954929301) (lf 3490145) (lf 88520954929301) (lf 88520954929301)) (lf 31339638464533) (lf 5167996997) (lf 69826438324327)) (node (node (lf 12819112095) (lf 14228168788) (lf 12819112095) (lf 12819112095)) (lf 104466222637226) (lf 6107586579) (lf 141303956185273)) (node (node (lf 96218610196643) (lf 16912449553) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866543) (lf 1826911) (lf 3514795)))) (node (node (node (node (lf 1089541) (lf 3195157) (lf 1089541) (lf 1089541)) (node (lf 101716705222793) (lf 102265856147496) (lf 101716705222793) (lf 101716705222793)) (lf 141300197744829) (lf 140202699612319)) (node (node (lf 5570224147) (lf 3424579) (lf 5570224147) (lf 5570224147)) (node (lf 12819226795) (lf 16644636744) (lf 12819226795) (lf 12819226795)) (lf 44535120437257) (lf 13355938164705535475754)) (node (node (lf 10404368998033204142098) (lf 3375473) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855785096552431766) (lf 5302214727) (lf 9372026984762097385646)) (node (node (lf 123705863954585) (lf 12483354682) (lf 123705863954585) (lf 123705863954585)) (lf 68723570810925) (lf 136903762026697) (lf 1720444884026638398))) (node (node (node (lf 1630343) (lf 3522847) (lf 1630343) (lf 1630343)) (node (lf 10994736874783114616866) (lf 116560312827956) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602263833815416992) (lf 15101272273)) (node (node (lf 83418980732527781374738436) (lf 3244363) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91882494649641645491191824) (lf 126458870415456) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8560262142083443769540) (lf 7315742765)) (node (node (lf 2214830101) (lf 3391869) (lf 2214830101) (lf 2214830101)) (lf 136901614297241) (lf 1712209) (lf 132507057660081)) (node (node (lf 87650737709102135901454371) (lf 2031751) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139101174472861) (lf 1558297154224209946) (lf 141304358904001))) (node (node (node (lf 1417373) (lf 3195179) (lf 1417373) (lf 1417373)) (node (lf 3288703013) (lf 15704965226) (lf 3288703013) (lf 3288703013)) (lf 46734412128323) (lf 195719646969892)) (node (node (lf 87421443301523) (lf 3424599) (lf 87421443301523) (lf 87421443301523)) (node (lf 3557187603) (lf 138554572243056) (lf 3557187603) (lf 3557187603)) (lf 113813212455107) (lf 139104396091565)) (node (node (lf 2214846487) (lf 11275378728) (lf 2214846487) (lf 2214846487)) (lf 34638710399027) (lf 132506252353737) (lf 2040039)) (node (node (lf 99517413499043) (lf 13422362641) (lf 99517413499043) (lf 99517413499043)) (lf 11732417495893935505438) (lf 15101239501) (lf 3162371))) (node (node (node (lf 927837191354318982) (lf 3522869) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1433647) (lf 109964048269376) (lf 1433647) (lf 1433647)) (lf 4899528771) (lf 136904835915977)) (node (node (lf 101715631349909) (lf 3424613) (lf 101715631349909) (lf 101715631349909)) (lf 11363464594523139899412) (lf 7315497029) (lf 69826438324271)) (node (node (lf 14966579355) (lf 15704342533) (lf 14966579355) (lf 14966579355)) (lf 104466155389082) (lf 186922681647124) (lf 2072701)) (node (node (lf 127005338443943) (lf 98966247473176) (lf 127005338443943) (lf 127005338443943)) (lf 7084410014100092207262) (lf 6510338127) (lf 3211529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x442574c0cd0b15 0x114c3544aeb8676 0x2bbe3f9894295db 0x204c0384af18f02) (w 0x1f8c49d881295e7 0x1e0a57ac00900e2 0x2be63618af78732 0x19257dc3a506f1)) (q (w 0x197257ec6db0db2 0x24e44024aff8392 0x24580c05d0fbe 0x1aba582c0bb1607) (w 0x1f7c0044b0789d6 0x2c263f080b30fbf 0x201a585c6e90cd9 0x204c403c05d0fca))) (q (q (w 0x9ec28380649027 0x192586c6ab0d62 0x75c5804b0f8bb6 0x1fec4674b018012) (w 0x2c4e3f180089623 0x1e4258ac7e50166 0x2c4446d47a38f46 0x2c663fa8900962f)) (q (w 0x15fa58dc4630cb5 0x249c4864b1d815a 0x141c1378064963f 0x2c8632486a48a0f) (w 0x24f4591c94d1221 0x1aec57b869d164b 0x1aec34e4b278c92 0x1ad434f4b298c92)))) (q (q (q (w 0x24e44514b2b8c92 0xa0411e4b2d9176 0x1f8c3258008965f 0xedc0324b318fca) (w 0x2cd6323865c9667 0x19259bc4690cbd 0x25344834b398a1e 0xb6c1c782f89677)) (q (w 0x218e48d8862967b 0x160259fc3bb0f21 0x122c2c64b418ad2 0x22b2304c56f0c12) (w 0x2d0e40a88ad926a 0x237c5a2c93712a1 0x1634294866a968f 0x1fdc45b4b498916))) (q (q (w 0x9401182fc916f 0x22163fd88849697 0x197a427c935109d 0x25344a54b4d8c8e) (w 0x2d4658c887a969f 0x22cc5a9c94111a1 0x2d5e47c887c96ab 0x2d6e17e8b5991ae)) (q (w 0x2d76480892711a9 0x2d8632f8b5f8b02 0x1925b1c7f711ad 0x1fe443f4b65877a) (w 0x2d9e169843e90ff 0x24225b4c5fb0f35 0x8c5a047f18fe2 0x250449f4b41804e))))) (q (q (q (q (w 0x21d44a6892896d7 0x1fd442c4b6d8eb6 0x2dbe1c4878490b3 0x8c5b8c5670b01) (w 0x247c3944b73804e 0xde25bac94b0ff6 0xb4c21e4b778762 0x1fec4a5879a96f3)) (q (w 0x1634293879696f7 0x2dfe1d5837896fb 0x2cd25bdcb7b10e9 0x24ec41a4b818d86) (w 0x1e6c2948798906b 0x20ce49c88329707 0x1925c2cb450f31 0x250447e4b878dbe))) (q (q (w 0x21da5c4c8b311fb 0x14743cb48779282 0x2e3643b88949717 0x252a5c7c47d0cd5) (w 0xa8c03f4b119622 0x2e4e5a788f09723 0x19b25cac6010f35 0x19ba5cbc6470dda)) (q (w 0x191c3354b998c8e 0x234a5cec6ed1737 0x2bbc43c4b9f95de 0x2e1e36e8b869743) (w 0x2d325d1c6dd0ea5 0x2cda5d2c027004a 0x23ec32f4ba796be 0x2ea63cc894b0ff6)))) (q (q (q (w 0x23ea5d5cba10f09 0x24dc42b4bad969e 0x2ebe380879690af 0x1e0242dc7f910b5) (w 0x25044794bb18d86 0x1d844b248d191a2 0x2ed65d2897a9767 0x2e525dbc9011749)) (q (w 0x1fbc40d4bb987a2 0xb4c21a47ef80e2 0xe94183481b8682 0x2d9e1a08b669777) (w 0x21025c5c51b1715 0x1e0a413c8271272 0x12143354bbd8d86 0x223a5e0c64f177f))) (q (q (w 0x1c41ef88171236 0x223e5d9898487bf 0x2ed25e1c1890221 0x2cec47d4bc58cf2) (w 0x2f264a688da978f 0x2eda5e5cb170b19 0x2ede5b988d50fea 0x16325e6c93711bd)) (q (w 0x18045ca8bcf968e 0x252c5ca4bd1890a 0x19fc5da4bd38ff6 0x2f565a7893c976b) (w 0x252c3d04bd78f02 0x2f6647d86ed0ff6 0x23543fa89010cbd 0x1d4c14d87488feb)))))) (q (q (q (q (q (w 0x2f6e16984369203 0x19125eec3bb0611 0x6a40884bdf8b4e 0x16d43ad4be1869a) (w 0x1fec48889290d3a 0x24462ee8b0e8b6b 0x2442587c791077a 0x11e25f1cb0f0dbe)) (q (w 0x179c3714be58a1e 0x2d925f3c51300ca 0xe0421f4b65877e 0x2fa617e82ff0642) (w 0x1924567870715ad 0x17ac5c34beb8c8e 0x17a45b24bed8f22 0xf1a5f7c7cb17da))) (q (q (w 0x11e21e3c3c900be 0x22ea1e4c4530a06 0xf543ce48bb9272 0x135c2688b028f3b) (w 0x16f42dd81170236 0x24725f8c2350476 0x1c4382881911de 0x24765ae857c8e0b)) (q (w 0x23fa5f9c4690cb6 0x2fde32d8bf595e2 0x2e417d4bf988d2 0x2ff61cc878497f7) (w 0x2ffe4a38b630afd 0x1632600c6bb0f01 0x1f843ef4c03890a 0x1f865af865a8fbf)))) (q (q (q (w 0x196a602c2df0fbd 0x2e42bf4c0788d2 0x172605c5671813 0x2e45b84805900a) (w 0x303605a82fa96e3 0x1a9434f84f909b1 0x204e4098070981f 0x118c5894c118326)) (q (w 0x24ec3f147e58fca 0x2c4e004884d0fc7 0x1924609c6b50cb5 0x305e3b089d6982b) (w 0xc2a60cc6bb0f05 0x11ac32d4c1b815a 0x27d260ec6490d7a 0x15c43ef4c1f982e))) (q (q (w 0x308e233865a9843 0x19b2612c32d087d 0x12143374c278dee 0x30ae2a4872c9853) (w 0x1e5a577caef11fd 0x30be3758c2d8c02 0x19aa618caef1831 0x23ec32e4c338dee)) (q (w 0x30de4a587fb186b 0x2d7a3fcc7f91131 0x2da244ccc0708d2 0x13bc2e54b6987aa) (w 0x30ee324865c9873 0x30f63758c370f2d 0x15fa61fc18d0c65 0x1ad461e4c418ace))))) (q (q (q (q (w 0x1bac3cb4c3d8c92 0x3116373866a9887 0x1524623c5f90c59 0x312e2b3857c9893) (w 0x15f2626c6e70e99 0xae43944c4f88d2 0x314e58b859098a3 0x18ba62ac1950c5d)) (q (w 0x236e46d87fb11e2 0x310262bc1d51699 0x235c6204bcb9796 0x1fde17e887d0fee) (w 0x15f262cc3810f09 0x1214234858d162e 0x25044954b178ace 0x24a43ad4c5b91ba))) (q (q (w 0x24dc48549298ff6 0x24aa62fc95118bb 0x152431647f18fe2 0x2d0e5a1807098c3) (w 0x1e5a631c6b30cb5 0x1fce48587f312a2 0x2cd2632c6ed0f2d 0x3341ad4c6783aa)) (q (w 0x1034317435786ae 0x31a6063830c881b 0x16f2622c47d1889 0x193c3354c6b822a) (w 0x75417c4c6d8dd2 0x31c65b588f298df 0x1e5a639c62f0f0a 0x31de3c08c7597aa)))) (q (q (q (w 0x247a63ccbd50f09 0x252e4a58c7b929a 0x24f43c04c7d8e4e 0x23c23fdc9070ff6) (w 0x31641bc4c7f9792 0x320e1c787849903 0xc325d5cbab05f1 0x1b0c32d4c8595fe)) (q (w 0x2c96592869e990f 0x30e600c812f1871 0x23da644c1c90cbd 0x2e4c31748f791f2) (w 0x249c486866a9917 0x32362c688e1121b 0x20540384c8f890a 0x8b44438366902b))) (q (q (w 0x1ad461d4c919282 0x32562428b9a9927 0xbea64bc3d50f31 0x1aba46bc8d716ae) (w 0x249c4924b5789da 0x32664a9872b124b 0x326e3758c7d1885 0x32765ce8c5f0f35)) (q (w 0x1d6c3cb8b451259 0x327e32386ed168b 0x1e62470cb1f11c1 0x11a42504ca187a2) (w 0xd3421a4ca38a92 0x329e2348584994b 0x301a654c6e70d55 0x18ba603c6470d86))))))) (q (q (q (q (q (q (w 0x24dc45a4cab8282 0x1b0c3fd8b9c916b 0x243648689528ff7 0x23fa417c937105d) (w 0x2bc446948ff926e 0x11a4656c57d15e3 0x234e49b88d2995f 0x1cb2657c6c3195d)) (q (w 0x3c46204cb18572 0x32d60e48b349967 0x11a42508b550af9 0x15f25aac549090a) (w 0xb6c17c4cb78fea 0x205c48d882a9973 0x163265dc07101ba 0x196a62dc75b18b6))) (q (q (w 0x13ba65ec66b178e 0x2d4417c44ef88a6 0x204649c8810997f 0x12143ad87f10cd5) (w 0x192456547f185b6 0x26fc03f4cc18c8e 0x75465f8c669987 0x331616d8a50997f)) (q (w 0x313a663c469196d 0x29ac5378cc98ad2 0x1c543a84ccb94da 0xf45c84ccd8592) (w 0x2e265c484a29723 0x1d6a667c49d0c59 0x191c5f9492b9256 0x3346286856097e7)))) (q (q (q (w 0x334e53a83891511 0xc2c183815501a1 0x1ba435b872699ab 0x14642c64cd78a92) (w 0x19266cc5ff0c66 0x19266dc5e50bce 0x242a66ec5eb0bd2 0x24343cc490b970a)) (q (w 0x18543cd4b858eae 0x23d4655878499bf 0x1e42004cab9286 0xf5452944018806) (w 0x11b2670c7990807 0x338e32e86630c96 0x1ff603888110ff9 0xdfc1bb814b1619))) (q (q (w 0x7ac06b831e8297 0x339e5b5892099cb 0x19b2674c7290f06 0x157c3a84ceb8c8e) (w 0x15bc5524ced8faa 0x241e63d890699df 0x130263dc6c319d1 0x1d845574cf18a7e)) (q (w 0x684096818699e7 0x5cc0a381ac99eb 0x33c623e8cf099ef 0x33e615581eb0441) (w 0x1e5a67dc24f06ed 0x33fe2fd8cfd8dee 0x1e0a680c26b06ed 0x442681c941127e))))) (q (q (q (q (w 0x295a682c04b0b56 0x12c0844cf399e6 0x34260e181e69a0f 0x237e49b88df0b21) (w 0x342e34485ab0ef9 0x2292686c3ab0f21 0x9341bb48a59276 0x229e49a88a69a1f)) (q (w 0x1ffc3f1c7e30011 0x344e5b588dc9a23 0x1d4268ac1790879 0x1d4a68bc74b0a1a) (w 0x1adc3c14d198c86 0x250449f8bbc9a37 0x34763aa865a927f 0x182c68fc56f0b19))) (q (q (w 0x174477880c9a43 0x2d41d082fa901b 0x3496303879a9a47 0x94a693c3a10f09) (w 0x13843544d2984de 0x204640880709a57 0x1e42696c24906ed 0x1b5c0324d2f95fa)) (q (w 0x5fc1bc4d318daa 0x244e4a089129a67 0xbe443cc93710f1 0x34de02581129a6b) (w 0x1aba48bc927122d 0x13a429e4d398492 0x34f602584c69a77 0x34fe27487170d51)))) (q (q (q (w 0x35063a585310ea5 0x350e29d852f0ea1 0x1e626a2c6d30f21 0x13a43574d479296) (w 0x352e02581109a93 0x35360ca83250829 0x94a16cc26905b1 0xf226a7c1dd03c2)) (q (w 0x140c27743c9805e 0x33de0458cf689df 0x78a0f2c02d03c9 0xb40f341e3805a) (w 0x11ee017847a83cf 0x11e223bc02f08ed 0xf41014479805e 0x81e01e82068407))) (q (q (w 0x7a20d7c08b035d 0xac06a41e9805a 0x3b601d80ec81ab 0x3a2102c03d0409) (w 0xec07540e98076 0x39e01d80e681d7 0x2cba0d6c08b0359 0xe40274b2f84b2)) (q (w 0x6c604581b0809f 0x6aa026c0390099 0x23416a408b8116 0xb5604682d68357) (w 0x342069c02b01a5 0x23c2b1402b8056 0xb5e047856481a3 0x1422b0c08f0ac1)))))) (q (q (q (q (q (w 0xfc24b40518072 0x125601f8494892f 0x2f9224cc03f0931 0x23c668402f805e) (w 0x23604682d8811f 0x343216cc3451775 0x9ac68445638f8e 0x2f601180bc8acb)) (q (w 0x1532024c0210091 0x21c2a7454d810e 0x11601080448a9f 0x152a023c021008d) (w 0x9c236454b810e 0x123601b848c88db 0x7ca0fac03503e9 0xcc06e41f3806a))) (q (q (w 0x76601281d881bb 0x2fa15dc0850575 0x20c0cc40bf8046 0x65e04181968333) (w 0xafa15ec0850579 0xd4c68242bf810a 0x2f961a98d0a9777 0x2f8a668c6e91781)) (q (w 0x191c65e4be38f96 0x1f9e3f38008997b 0x223f4c7e90011 0x1fb400447eb8fd6) (w 0x1fb6405805c8013 0x172404c80900b9 0x205c038405d901e 0x1c640c80709017)))) (q (q (q (w 0x512407c83b0289 0x20fc0b84145907a 0x6fe42381be82e3 0xb92133c86704cd) (w 0x21bc172481790e2 0xb9643982e49033 0x113a41dc89f089d 0x2284227483d913a)) (q (w 0x20fe497875a889f 0x1d6a423c92d0eb5 0x24cc3ad48679262 0x6fe49381be8eb7) (w 0x113a133c92704cd 0x23e4471444f924e 0x21c647c88ea90df 0x222a418c89b1061))) (q (q (w 0x226c0a248739136 0x5c644d8170828b 0x221a445c94d11c9 0x250447348879282) (w 0x20f64a0883c9137 0x20ea44ec9411255 0x24dc423483b926e 0x217649c885c908f)) (q (w 0x217a40fc93b103d 0x24ec45e485f9276 0x206649d8818913f 0x2082400c9351001) (w 0x24d44144821926a 0x212e49a884a9053 0x205a3f3c9350fcd 0x246c4604817926a))))) (q (q (q (q (w 0x1fa648d87e89143 0x202a3f6c91b0fd9 0x23bc461480b9236 0x1fae47787ea917b) (w 0x2092038c8ef00e1 0x224440148259122 0x2644880089007 0x7202ec89100b9)) (q (w 0x1dc00e403b8076 0xe601c801c80ef 0x7201ec03d0039 0x1cc00e403f807e) (w 0x1d603a801c80e7 0x72448c99f0039 0x26d400e48c19326 0x238e4c8801c9187))) (q (q (w 0x72472c9970039 0x271c00e48e7934e 0x23be4df801c91d7 0x7247cc9b10039) (w 0x266c00e491b9386 0x24ae4d1801c924f 0x72496c9ab0039 0x4403f401d9376)) (q (w 0x4e009807e8023 0x12200ac01500fd 0xc402240498062 0x11e0188046808b) (w 0x112024c0810091 0x20402340458102 0x13e014804e808f 0x142026c0290099)))) (q (q (q (w 0xa5404640518052 0xb6016856480ff 0x2dfa014c0290071 0x25ac448403987c2) (w 0x15964af88c0811b 0x238a448c97d1185 0x258c47248c192ba 0x238e4b988e69187)) (q (w 0x23ba472c98f11d5 0x25e447c48e7930e 0x23be4c5891a91d7 0x24aa47cc967124d) (w 0x25dc496491b92de 0x764c1801c924f 0x1ac2495c1d31669 0x115a496c6a904de))) (q (q (w 0xc8c637492f89d6 0x9dc0f1493185b6 0x31c499c30b0612 0x17644968064926b) (w 0x75459e49378b8a 0x27fc19f8a369273 0x25065d087829277 0x25361c786c31272)) (q (w 0x1aaa49ac0171269 0xb5413a895d84d2 0x307c2ea893692c7 0x25ae0ab858a926f) (w 0x28c453c894d1495 0x261c4fa806492e7 0x28741948a0092fb 0x22604480509317)))))))) (q (q (q (q (q (q (q (w 0x39a4c8c4710981 0x1ce435440e78306 0x1cc31249938e66 0x1ec310499780ee) (w 0x1e431246218c46 0x266e29d871f0c47 0x267e36186bb15a9 0x196a4d1c6490cb5)) (q (w 0x26ae66089a78d76 0x1a724d8c9a315b5 0x310c52f49b58dd2 0x1aec56d49bb94c2) (w 0x1e6a4d8c9b1137f 0x309a4e1ca510806 0x14dc24c49c78c9e 0x309e0c180ea96ff))) (q (q (w 0x14cc358892d04a1 0x34c4354492d80fa 0x93c69886aa9a0b 0x342e0bc81ac9a13) (w 0xc226a8c6bb14bd 0x204a6a9c0cf0772 0x52a6aac5470a86 0x14dc2634d57849e)) (q (w 0x17e455e4d598a5e 0x182c55a4d5b9592 0x24c26adcd5b0c02 0xd842de49318706) (w 0x357e2b785909abb 0x2bca6b0c64d15e9 0x2dec4984d63906a 0x192426d4b7b87aa)))) (q (q (q (w 0x222c49485bb0c96 0x2d9465c84f310ea 0x2bcc21c889f0702 0x18b43178b8b0312) (w 0x1e6c1ed83dd05b6 0x226c6ae8cb89acb 0x359447a88f310f2 0x234c4744d5d8f36)) (q (w 0x4e409f85bd0afe 0x2e2c4058845032e 0x35962b4862d0c5e 0x16f404a852715e9) (w 0x15fc2c6864b0c9a 0x234c5e688471136 0xc9c6b288f511e6 0x1e5c1ee83db1aba))) (q (q (w 0xb6c2b481d50f36 0x21040cb4d5d96f6 0x2e43ef81191acf 0x16f431780950276) (w 0x2c0a6b4c64b0c9a 0x192c6b04d6b8716 0x285405c87f69ac3 0x298c6ae8321066e)) (q (w 0x26f44fa8987130a 0x2a3416d81d513e6 0x31023fbca7916f6 0x211c44d88f71ad2) (w 0x25444a7895511a6 0x15a416d8b7b0fee 0x2aec53c8ae31496 0x26145628a31137a))))) (q (q (q (q (w 0x1fde6ad8ae5155e 0x22fa6aec6471139 0x1d945314d698fce 0x15f23fbc7f71adb) (w 0x1f7c4028d6f88d6 0x193405d80b30716 0x227417e8cb90c96 0x35c616d8b5310ee)) (q (w 0x22ba6b9c76114b1 0x147c6bac48d0012 0x22844224d77806e 0x18bc28b819709b6) (w 0x16345e488f10c5a 0x2e405981191aee 0x1924234846b0176 0x16ec323864b0c9a))) (q (q (w 0x15f462089310b7a 0x21dc44d889d1682 0x35e62b482db16a6 0x65c6bdc7ed1089) (w 0x13d405c838b1afb 0x31044988cb9022e 0x2d8c43f85bd0b76 0x211c433875b11d2)) (q (w 0x21c0ea856905b6 0x11a40598d749aff 0x191c01b857d1882 0x35aa6bac64d0c96) (w 0x32e408b811b09ea 0x222c43f85bd0b76 0x19346ba88cf11b2 0x7542b48d7f0c96)))) (q (q (q (w 0x35ae0438519006e 0x46c0cb882701b9 0x211a413c15f022e 0x16f447488d31aea) (w 0x35ac1918327104e 0x18bc28c888f02be 0x23cc2c685910c5a 0x15a416d8d7911ba)) (q (w 0x141428784569ad7 0x35fe3b08a5a9af3 0x253a6c0cd5b1ad6 0x1d8450e4d83913a) (w 0x191c3af8a2a9b0b 0x35cc6c08d849b0f 0x36261ed8cba9b03 0x198a6c5c76114ad))) (q (q (w 0x35dc26d846709f2 0x36046c54d8d8a3e 0x363e3b08a369b03 0x3646323864d1aed) (w 0x202426d86bf1255 0xb843f38d77117e 0x23f428f8d91113a 0x36066c08d8e9aef)) (q (w 0x8e4133c6bf04cd 0x111c1c082ab09b6 0x10f445d8811100e 0x2104421858f0872) (w 0x13d428b8197104e 0x23cc316862f0312 0x163e08b811911ba 0x15f424d84630919)))))) (q (q (q (q (q (w 0x29b453785691996 0x26c09c811c904f 0x1bb42a64d9382be 0x15f4413849b08d6) (w 0x16f447488d31996 0x22bc46688391b26 0x57c14987ef1016 0x18bc3cd87970a32)) (q (w 0x253c2c685910c5a 0x27644ce88dd11e6 0x29b45388a6f0ad2 0x22be3f38836904f) (w 0x59444e811d05ba 0x364e2c685911b22 0xa4c6b1cd630239 0x1e5c31781610a46))) (q (q (w 0x2f244aa88f10f36 0x2ec0598d9310de 0x16f42dd849b08c6 0x226c665857d1882) (w 0x29bc2b4882716a6 0x25a44ce89d91472 0x36045388a6d14fa 0x2fc434f4d819ab6)) (q (w 0x36026cac88b1646 0x35d23fbc7f70eba 0x2d042c685bb0a3e 0x234c5e688471136) (w 0xb6c2b38951129e 0x2b246b58a349b03 0x35da6c0cd810f36 0x11ac231813f0126)))) (q (q (q (w 0x16442dd862f08d2 0x23dc2be8c410b1a 0x25544698bcd1136 0x27443cd8951129e) (w 0x286c5218961132a 0x35cc2b38d81149e 0x36342c64d819ab6 0x16ec08d87e7117e)) (q (w 0x192c32686490b7a 0x2f34423889b0c8e 0xb6c4a8894f11fe 0x28fc3cd81d50ade) (w 0x28944ba89a9154a 0x36066ad8d811566 0x118c05d80b31b25 0x31042de85bb0936))) (q (q (w 0x226c5e68ccb1896 0x209c2b4895116a6 0x267451c8a6f0f36 0x356c5368a7d12d2) (w 0x332e16d889c904f 0xdc6bb8d911436 0x111c27b8469010e 0x18b4317813f0126)) (q (w 0x2d042bf85bb0afa 0x16342c88aaf1136 0x23dc5628abb0ade 0x253c4aa88d3179a) (w 0x3604572879b12a2 0x28c2413cd5b104e 0x2b145258abb1ad6 0x2b125a0c75d155e))))) (q (q (q (q (w 0x2d043ae8abb0bf2 0x16f46c985ba9683 0x1d7453c4d6b9136 0x1fdc1e888271682) (w 0x2bf45b287908fef 0x2d062f585e9104f 0x35de04380830c65 0x1e5c2938b430919)) (q (w 0x2d025a1c03707b6 0x360652f896713ae 0x1d84533835d1386 0x32e26c8c94f0c92) (w 0x365e1b08197064e 0x36063b08d810805 0x27ec56d8b411521 0x24c46c08d99931e))) (q (q (w 0x36063248d9110ee 0x36046c8c75f15a1 0x45c6cb4d818c8e 0x202c42285bd0c5e) (w 0xdc1ed87970a4e 0x20226cbc16b1aee 0xc842c74d9b9042 0xd8417f8cb901e2)) (q (w 0x15bc2de85bb0c5e 0x24c46bb81d505b6 0x16444478d971522 0x21c44a780371262) (w 0x316c478887510de 0x24a4433889d107e 0x75416d856f1b02 0x46c6b48d8c8b1f)))) (q (q (q (w 0x16f42dd8037111e 0x23fc5e6889b0b1a 0x191c2b78951129e 0x35a6324864d0c96) (w 0x9b42dd84cb0d5d 0x2bf443a87911116 0x366456d8cdd1262 0x307c6b4879b131e)) (q (w 0x7542b786490bd6 0x10e419c8a669b03 0x36645f883670702 0x1e6c0c48a91111e) (w 0xdc6bb862f1262 0x21d4438894f1112 0x22744238c5b11e2 0x15bc6c0892910ce))) (q (q (w 0x35a44234d8185b6 0x36045738b9512a2 0xb6c2b781d50b1e 0x2fbc6218a2e8b1f) (w 0xf545108b41145a 0x361c44e894f0f36 0x28d451989cf12be 0x163e2b782db0b1e)) (q (w 0x363a4afc11b1605 0x1d84200458f8b1e 0xf446b48b94939f 0x218411f4a2183aa) (w 0x46c15682b30fce 0x22541b483670826 0xe0c43a8877110a 0x27146cc89310646))))))) (q (q (q (q (q (q (w 0xb6c1e88a21131a 0x361c324864d0c96 0x2bcc0f681be9443 0x46c40388090fce) (w 0x111c268815f022e 0x16f45f8825709aa 0x366466e85bb0c5e 0x27ec51a81d51262)) (q (w 0x16443cd888f131e 0x21c44a780371aee 0x316c478887510de 0x24a4433889d107e) (w 0xf442b782db1442 0xacc11a8266837f 0x363a0f6c1d3070a 0x191c6c841bf837e))) (q (q (w 0xb6c5ca8951108e 0xf440df8a4d15ce 0x35cc2b78d7f0b1e 0x192444e41bf9ab6) (w 0x163e6cb859084cf 0x261c4fa8b4115ad 0x2dec5468649131f 0x27ee6ad8ae51462)) (q (w 0x21d4478858f18b5 0x219c438886f1252 0x22744a7879b07aa 0x7542c7c2db0ade) (w 0x204a510cae51462 0x2aea6c0c3dd07b6 0x356c56289fb1442 0x1fdc0df8ae31496)))) (q (q (q (w 0x253c3cb41bf86ba 0x193c37b8b448fef 0x2fc410883693f7 0x4e404a815d023e) (w 0xbec1b48d4d082a 0x28861a8877c82bb 0x2d1615c83230825 0x31826c3c7f912ad)) (q (w 0x2fc41b34d8d98fe 0x18b26c8c88911d2 0x74417c4d9791ee 0x104a6cec38b1b33) (w 0x2d1456e4d9f8572 0x15143164da19462 0x7c40f78af48a8b 0x36960cb86349b47))) (q (q (w 0x19546d3c5751139 0x1ad42a48c9a9b53 0x1b4402e89189937 0x24662bb87e68da3) (w 0x36ae2b5856d0fbd 0x18c427a851709b5 0x2442188c5032e 0x2dec324864d0fc6)) (q (w 0x45c08d8119089a 0x3024226c5bd0b76 0x2e45ad8c089b5b 0xbea6d7c32716b7) (w 0x222c43f85bd06c2 0x2e460488cf11b2 0xd862b482db064e 0x211c44d88f71b59))))) (q (q (q (q (w 0x25444a7895511a6 0x1d542bd865e9b5b 0xb6c6ce457b85fa 0x36c60ea8d709b3b) (w 0x209e2ed85dd104d 0x2f8c5568c3d1556 0x278c0ea8b7b1502 0x175c512860112ee)) (q (w 0x278c2eb8ab293c7 0x36ce3b08a6493c7 0xb6c1ea838302b9 0x253c443895110f2) (w 0x36ca0aec9570ff2 0x32e24f1c1bf13c6 0x7543314db583aa 0x1b142a387269b6f))) (q (q (w 0x36ee2eb8aae9b73 0x8fc1b68095023d 0xf26dec83510be 0x2b8a6dfc0150022) (w 0x278e0df89e31b76 0xe346ddc0bb05f5 0x159c4234dc185b6 0xe0c0c784149b87)) (q (w 0x371e2b385909b8b 0xbea6e4c2470d55 0x2e3605c8d4d171a 0x372e2b58655108d) (w 0x2a2432481d50cb9 0x1acc2ee896f15fa 0x35dc6be862e9b9b 0x254447f866308d6)))) (q (q (q (w 0x2e4359895511ee 0x2d2c3c881d505fa 0x2dec43c8dc105b6 0x35f66c2879712a2) (w 0x21e46be83811b69 0x35f66c2879712a2 0x1acc32e87551ae1 0x75465c83810f22)) (q (w 0x36746be806700d2 0x253c47f88791696 0x361416d879712a2 0xd4419c8a0080cf) (w 0x35f63b0896680d3 0x18040334db59222 0x2a243758a8a80cf 0x37463768a869b9f))) (q (q (w 0x2d3c6e9c7611385 0x1e441c08cb910ea 0xe0c6e64dd586ba 0x373647f88791972) (w 0x25bc5c38afd1b9d 0x25443cd83d50bba 0x36140ea8dd51b9a 0x19e0338601183e)) (q (w 0x7ac18f80d71b8d 0x62421e82ab041e 0xf444b383390c5e 0x2f245a788f70f36) (w 0x21ec43a887d10b2 0xef460f8cb91222 0x26da42cc7910702 0x35dc6b8895915fa)))))) (q (q (q (q (q (w 0x2d2c32e87550c92 0x255447f887911ee 0x177416d8951129e 0x256c6d84d718d66) (w 0x2444479801f12b2 0x10dc0c482750c5e 0x159c6d780690872 0x1e6c1e882db0f1e)) (q (w 0x7e6c288591ae2 0x7a42cc7611375 0x7540338601183e 0x1d84529401f9b0a) (w 0xef460f8db480cf 0x1d8452f49598f22 0x19246be8afd12b7 0x35c635985dd0cba))) (q (q (w 0x23fc4ac8c1f03aa 0x2566300879712a2 0x36be3c883bd1b69 0x1f8c23480b30b01) (w 0x112c3268af31686 0x24a401b85270cce 0x159c5b9858d1aee 0x23dc3cd83dd07b6)) (q (w 0x240c5e48b4f16c6 0x7546d78d7111f6 0x305c16d8d8512b2 0x7c19180670c02) (w 0x372c11f401f9b0a 0x20dc41c87e710c6 0x2cc08f89bd0a4f 0x32e417d82ad036a)))) (q (q (q (w 0x3714209836906ce 0x253c44383d50706 0xb6c5a589570ff2 0x254443c8d9d1b82) (w 0x2e2c3164667951a 0x25661ea8a8c90c7 0x18042d986670f36 0x15f2333c01f1462)) (q (w 0x36c222fc56b08be 0x253c47f88790af6 0x26f44c282db12a2 0xa441074b4b93e6) (w 0x2d2c5ca4c17850e 0x314c6254d7183aa 0x2e423580dd0ace 0x367417e88050166))) (q (q (w 0x27cc4c282db1b82 0x36be3248ad698a7 0x159c2c68d751251 0x21d443e8bc916c6) (w 0x204440a882918a6 0x27cc4de898505b6 0x2b72629c1d50c02 0x1e5c62986f317c6)) (q (w 0x261c0ea8b4b0c02 0x35c41ee83db13ea 0x20404282129697 0x199c5a58a3098a7) (w 0x1d9c5674667803e 0x159c44e86471697 0x2b5a6b8c94f14c6 0x2c3c56e8afd0dd6))))) (q (q (q (q (w 0x27d44c385dd17c6 0xb6c3008d710f2e 0x199c00f8323151a 0x30d200fc01f1462) (w 0x235c62046679252 0x35d63b08a669ae3 0x19245b64db595ca 0xe0c5c64dcd85fa)) (q (w 0x6fc00f8db4971b 0x36cc571401f93c6 0x36261ee8d8893c7 0x9426e7c76115c5) (w 0x180463241c5838a 0x15ac2b687e29bab 0x278a6eccc091baf 0x159c494401f803e))) (q (q (w 0x2b04324865d11f6 0x75458788270d66 0x25e64f4897905b6 0x20444208c0b0331) (w 0x5a414685290272 0xd9c3cc879b082a 0x2d3c5b1889506d2 0x21d443e8877110a)) (q (w 0xc8c1c183d505b6 0x26bc4bc8a851262 0x6665648a2913ce 0x2b1c0cc85d7154d) (w 0x371a00fc1bf003e 0x193459841998c02 0x201422f87e2837f 0x25e623484a288bf)))) (q (q (q (w 0x7c4d7cd8f1495 0x204422f8af2803f 0x218e302886288bf 0x21041e68137032d) (w 0x10e421e881104e6 0x1e5c31681890a3a 0x21e449c451d8c5e 0x2eba420cc831286)) (q (w 0x2df2598c613179e 0x2c7c41f4b7d8c26 0x15b4059857e9bb7 0x15fc0e58dd69bbb) (w 0x47a6efc0bb05fe 0xb6c6e082fb0166 0x378e05d82fe9bc3 0x2f4c49e4de583aa))) (q (q (w 0x2cc17f4de79906 0x15c0e8811f1bd3 0xd9c0de869b047e 0x21e4423888506d2) (w 0x37ae16d8943127a 0x33626f6cd7f1589 0x5843174def832e 0x20e408f4df182de)) (q (w 0x15cc04d85909be7 0x211c34d836c9beb 0x36f405f8099012a 0x37de4058af31046) (w 0x29726fcc7611331 0x37f63b08dfb8ebe 0x133c36086550d39 0x2bcc3f388071b7a))))))))) (q (q (q (q (q (q (q (q (w 0xe3c3028795102a 0x133e1ed83dd05b6 0xbfa32ac76113a9 0x23dc28e46c183a2) (w 0x320c49e8947169e 0xf741e8877f0a3b 0x27cc4de832107b6 0xc9c30083d5151a)) (q (w 0x37fe00f835d1082 0x2fa700c6f7159d 0x202c6fb88230006 0x380e0ea82fe9bef) (w 0x1642702c6c319c5 0x1e0a049c0930ae6 0x24c05f4e0795de 0x180428e4e0985fe))) (q (q (w 0xd743b0840313aa 0xf6c1ee83d10efe 0xf541938df90642 0x147600f88411bfe) (w 0x16542c6809f01b9 0x251c47b862e813f 0x28743b08a309bff 0x2fa28ec51d1c17)) (q (w 0x2e846914d9b9b36 0x4c4734d239a4e 0x383e5b58c829c1b 0x384e3cd8e11929e) (w 0x379a2b2c0130ac9 0x7e6f6801f0a3a 0x26e0b2809b023d 0x2b9200fc01f1b69)))) (q (q (q (w 0x2f543cd451d8ec2 0x38562fd8e129bcf 0x18bc408813f1acd 0x320a6b3cd7710c6) (w 0x2aea70bc87f1292 0x230a70cca590ec2 0x274c00880150026 0xe240ca84149187)) (q (w 0x148c6b0884693a7 0x16f42dd811b06ca 0x35864a1893d1116 0xe4470dc6cf0f05) (w 0xe4427e88129c3b 0x1e143c0862d10c6 0x387e3cd83db07ba 0x274a710c01f1495))) (q (q (w 0x1b3c49549d387aa 0x7c6c78e209c47 0xf741ed8af2803f 0x36966aa8da49c43) (w 0x2d2a712c7671365 0x1f2c56e8b4b8dda 0x1e6c1ea8ae3151a 0x389e00f86010f2e)) (q (w 0x18d407a882f11e9 0x38a604380830102 0x30325c6c2db1719 0x298a606c2db071a) (w 0x217c11f4e279c4e 0x112c2a48b429c57 0x24a447b858d0c66 0xf7443a887d1792))))) (q (q (q (q (w 0x38b63cb86ed0f36 0x38be0cb8d550c65 0x16ec22284f709b5 0x234c423889b0afa) (w 0x15a46b288f511e6 0x389c5624d65913e 0xda444388949c4f 0x38c616d83831a9a)) (q (w 0x38ce0cb880b1089 0x16f42c8811b1b11 0x23d44798bcd1136 0x202c42283d51c5e) (w 0x38d62b783dd07b6 0x23b4116887306d9 0x45c57e85bd0d56 0x38de16d8137071a))) (q (q (w 0x136c46e889b0b85 0x2fc002811b0126 0x16c1c581d105fe 0x310c16d8e351c5a) (w 0x15bc710889f103e 0x202c42283d5032e 0xf741ed87970de6 0x170e2b78e370f36)) (q (w 0x298a716c1170b79 0xc8c0ae4e358ece 0x38de2eb8ae282bb 0xf5471cc3831a99) (w 0x65c2a38d7a9c77 0x35ee317862d02be 0x25445e6806d1bdd 0x35726f7c95511ee)))) (q (q (q (w 0x2b3c16d894f0ade 0x389c71b8abb1c6a 0x22ac6f7848c9c6f 0x159c6d848439086) (w 0x27cc4de8985129e 0x389c71b8aaf1462 0x16b45e186329157 0x16b624d85490112)) (q (w 0xdb417f82331629 0x26c6bd838b03a2 0x35c2d68843106a 0x16346e3889d0896) (w 0x2f3443c82db0ace 0x23dc4a7888712a2 0x26f44c28a3112aa 0x74650a8aaf13e6))) (q (q (w 0x234c0e880bb1881 0x19942d98aaf12a2 0x15a4226889c83a3 0x226c16d81d11576) (w 0x28c44aa88f7129e 0x74655789bd130a 0x11364a785671ab9 0x2abc0e882db159e)) (q (w 0x2a343e5860115ba 0x22ac1908323064e 0x7c71b8a3115c6 0x28c20e8cac51c4e) (w 0x359c70145ad9082 0xf6c1ee89bd05b6 0x251c43c88f70f36 0x102c1c78c831286)))))) (q (q (q (q (q (w 0x16b456283270c02 0x74400f877f0fb2 0x7460e88e111462 0x12a622884a908ed) (w 0x16b63768767150d 0x1d8420148439516 0x7446d987c71157 0xe2c3604bc3803e)) (q (w 0x1b1c394438b85b6 0x2e540ae8a528d83 0x1f1c2d985790ec2 0x36cc5e1801f03a2) (w 0x2bc08f415d83a2 0x21e441c8c0d05f6 0x38c437a88971016 0x2a0c55c83831c76))) (q (q (w 0x17ec30389ad13ca 0xb6c3cd87991706 0xc9c3e187c71156 0x7546b4858e9787) (w 0x1fe471d8a830bf6 0x7443e38bc312ae 0xf543cd458f803e 0x2ae45b48a8a9787)) (q (w 0x1b9c2e18a889abb 0x26842fd87971886 0x25b44b789dd13b6 0x35742c785791506) (w 0x7c0e887c70f86 0xf546ad879a8b87 0x36a411f45c38b86 0x2fc40e885d0fbe)))) (q (q (q (w 0x64c15680950396 0x32e41b483671b3a 0xc8c20a841305f6 0x260454583d50706) (w 0x221c16d8ab91372 0x25be3238846903b 0x2d124eec7c700cd 0x27745a2c3d50706)) (q (w 0x255c43c87f9103a 0x163c2e18951129e 0x74400f87c70f86 0x222c478458f8af2) (w 0x5742c78db28b87 0xf545ca415d83a2 0xf542d6458f9516 0xd743cd87971386))) (q (q (w 0x37822c7c58f0c02 0xab404a81cb0a4e 0x32e41b483671b3a 0xc8c6e2841305f6) (w 0x260454583d50706 0x21e416d8aad1372 0xab45a28066855b 0x253c4ab88870ff2)) (q (w 0xab62d9858f12a2 0x2ae454585fb16f5 0x1bcc6b28af28a4f 0x310c1ee83db06c2) (w 0x276c16d879b0f2e 0x15a46d685fb1342 0x2a0c4b689a10bf6 0x2bca1b0c2db1502))))) (q (q (q (q (w 0x1bac4d689e51b7a 0x72c0b485fb0dea 0x1e6c3cc8b830276 0xbec65c8d9d06d2) (w 0x224c43c8887169e 0xae42098897112a 0xd841ea83830646 0x1f1c3e182ad0a4e)) (q (w 0x159c2c642ad85b6 0x5741568db286c3 0x7420aec1d1003e 0x2e320aec15d1b0a) (w 0x1d8453042ad864a 0x1f44193894d0a4f 0x163e0e8815d003e 0x16b61c789431779))) (q (q (w 0x207c2bc81d51c11 0x20761c782db1c42 0x35dc3618d0311e5 0x31840ea8e04903f) (w 0x164693894711ee 0x388440e88a500a6 0x23fc2bc838f103e 0x1bcc2d68bcd10f2)) (q (w 0x1f44293879b0f2e 0x16b63b08a5c80a7 0x8fa40ec38f1779 0x4e417f836d0396) (w 0x4e602b82db027e 0x3552029cdf900a5 0x3844029481f810e 0x74400f815d0b1e)))) (q (q (q (w 0x320c638862c80a7 0x2d0c6c485968b1f 0x133a5a1c79b07ba 0xbfa267c0af0396) (w 0x1caa5a2c023004a 0x1804029420d841a 0x2e362b8858c80a7 0x2eba681c8ab1c25)) (q (w 0x120e3808483121a 0x340a420c3271081 0x5740e880530c02 0x1c940ea8ce280a7) (w 0x318402c81390c62 0x217c45288451c5e 0x310c3798e211016 0xf541ed83dd155a))) (q (q (w 0x4e63cb82db168a 0xf744318e330c5d 0x4e46f283d507b6 0x250c43c888511fe) (w 0x24f45a782db071e 0x320c4a388f71aee 0x4e46b3838a8273 0x21e41ea83db07ba)) (q (w 0x23dc49e8b4f1286 0x389209ccc83128e 0xdc4dc8999173a 0x320c4a18c5d0272) (w 0x367426741399082 0x22145a28b3d05f6 0x251449e8879122e 0x17ec1c78c831286))))))) (q (q (q (q (q (q (w 0xe2e16d83271a46 0x133e4f080b91c51 0x320c486cba105f5 0x133c1c589a90172) (w 0xe2e1c782db064e 0x251c47b83d51b49 0x21144a18879168a 0x2ec30283db1016)) (q (w 0xb6c641838f07ba 0x211c222857c899f 0x133c1198dd70fce 0x2cc05d811f06da) (w 0x388440a88351c06 0x234c30283db07ba 0x21e45a2893d110a 0xb6c1c78c831286))) (q (q (w 0x19546fc85fb0a4e 0x1f4409c838b1b16 0x8ce1938bfa8273 0x378a09cc1391155) (w 0x15b46eb811f0396 0x2bcc43288391bd6 0x21e45a280711016 0xd9c14683691286)) (q (w 0xe2e16d893d110a 0x1e640b48df90caa 0x2d3c1b4879b1706 0x362c641893d110a) (w 0x7c02981391c2a 0x5741c781d105b6 0x14e49f894e803f 0x7e0e8801f1b09)))) (q (q (q (w 0xa3457986eb1c55 0x2e0c3cc81cb02d2 0x7546f481be8273 0x14e029879a82bb) (w 0x7e00f8d7f03a1 0x320c4a188791261 0x11163238ad283a3 0x2b9223fc47f1719)) (q (w 0x121425044cf803e 0x7c6ba84ce927f 0x133e47b8630803f 0x18c24f0cdff1905) (w 0x140c23b4ba198e2 0x7bc3364bfb88a6 0x7c5254ce38ca6 0xca40ca84189a07))) (q (q (w 0x326664c87989a47 0x7e00f8d8f1a05 0x31c63168c710f01 0x2f344698cb31b8d) (w 0x340e1c987849967 0xabe37a82af1931 0x16324e9c32913a5 0x121464cc66b0eaa)) (q (w 0x35763e68ae29aab 0x359654683831b41 0xd9a6b3c3831b3d 0x367465c83690272) (w 0x224c43c8887169e 0x2a3209cc897112a 0xc8c5464d699262 0x21dc44a8d649af7))))) (q (q (q (q (w 0x35744acc9591ad2 0x361c3cd4d5d803e 0x2a346b2c3d51ace 0x2ae26b4cd7b15ba) (w 0x159c2b78aad0bae 0x2d2e5a58a629b3f 0x175c55d856f04cd 0x302c5574267931e)) (q (w 0x25444a788d304ce 0x368616d8b4b0f2e 0x263c133894f1885 0x10e41c0815c84cf) (w 0xf6c379833715e6 0x1e5c53183d107ba 0x26f44c282db0f36 0x369600f81a913e6))) (q (q (w 0x36a623586c51b6d 0xbf4584cb091009 0x36b616d8d9d1b82 0x36c616d838d1bc5) (w 0xaba6e0c25719b5 0x7d41e8806f0a96 0xaac1c082110872 0x11c0598be905fe)) (q (w 0x1ffc42688c90fbe 0x36c46e08807100a 0x19346d48dad0642 0x18a40ea864b0c8e) (w 0x27d44c3898505b6 0x28540d489f3137a 0xabe02e88cc80df 0x36944a8885700dd)))) (q (q (q (w 0x126c47e8877113a 0x99c5578567142a 0x258a037c01f05b6 0x10f41df8b0d052a) (w 0x1b9c56b83370872 0x1e5c6218a6307a2 0x99e4fa89870f36 0x6a4133806f129d)) (q (w 0x2b8c00f8da1142a 0x2272037cd5d15ba 0xcc2c942678c9e 0xef466d43bf806e) (w 0x2aea5f4cd2f12c7 0x2b8c6d0c60b0ba2 0x1be4ac801f00de 0x1e5a4bbc5e112ed))) (q (q (w 0x1b1c5844b4b9696 0x16046d8864b0c9a 0x21e44238da91b6e 0x2d2c4a888ff11a6) (w 0x263c557856708d2 0x27cc4de898505b6 0x75461e8a9f03aa 0x6a419b8438931f)) (q (w 0x2d2e0ea8c529613 0x1bd61ed86f50f31 0x30f604380850e55 0x263a629cb19107d) (w 0x2b74571801f1b42 0x359a037c06f1aba 0x1bc4ac41398272 0x25665d68c4280df)))))) (q (q (q (q (q (w 0x179c5f4498f982a 0x1be0378a3097d3 0x367c4fd875f1599 0x27c45f48ad505b6) (w 0x260e56f87d31306 0x1e5c62186ed1595 0x2d665ac858093e3 0x1f4c6be8c1f17d1)) (q (w 0x324e0ea8c929abb 0x254447f8d5d12b6 0x260c6d98d5d10b2 0x2a2a42cc06f003e) (w 0x2f346aa495b96f6 0xc8c6b2498398ba 0x1bc42c895b00ce 0x256e2e88a5890b3))) (q (q (w 0x1ad464985b511f5 0x2fa452f86eb0c92 0x1d8460f896712b6 0x16d629387d305b6) (w 0x36ca4adc04312f1 0x6f471545b58b6a 0xacc4948af30d36 0x1e6420985b7051a)) (q (w 0x2d3c44a836706d2 0x24c443a8877110a 0x174455c860f0c22 0xf544f789b905b6) (w 0xa3654583230706 0x4ec57986eb1b79 0xda437a87990396 0x2d3c65c82fb1b3a)))) (q (q (q (w 0x22544498879110e 0xe0c1918d67112e 0x2a0c4d689e507aa 0xb6c30a86130c16) (w 0x4e20e5c28d0ba2 0x2a3c1ea83830646 0x72c4e089f715be 0xb6c00f88590b6a)) (q (w 0x159c512413980de 0xa365b188668397 0x1be03781391b09 0x16ea09cc35d12e5) (w 0x380a2dac93d1116 0x23722dbc38f05b6 0x43406b85911c1e 0x2aec2b785b7015a))) (q (q (w 0xc9c50a83210b9a 0x112c5a1469b929a 0x250c5e688470b2e 0x3624028849b1906) (w 0x16dc05680b30226 0xb6c3cb86ed0de6 0x1a6c5578e110ace 0x27cc4de89f50642)) (q (w 0x1464a68327142a 0x14443f89491779 0x28540d48053071e 0x2b741c7894d064e) (w 0x237a028c01f00de 0x320c05989431b12 0x159c3cb86f30b6e 0x16745578e111c2e))))) (q (q (q (q (w 0x26f44a68327142a 0x14456e8e1313e6 0x146037801f1ad2 0x2aba09cc13915b9) (w 0x6f41b645b78b9a 0x160c0598dbd023e 0x20d416d805909f6 0xb6c6ef8d80823f)) (q (w 0x195c58a469b9c42 0x13ec08f85831b96 0x173c4be82570d36 0xf744c282db0ba6) (w 0x388455d88d307b6 0x47e2b389bd13e6 0x1b2c6c0820d1b61 0x24a408f87270d92))) (q (q (w 0x2aec30985b70ace 0x26f44c2838f05b6 0x24944a1879513e6 0x207449e8885128a) (w 0x250c43c860b15ba 0x47e56e8139103a 0x2d3c3cc838b0b6d 0x1854309881d127a)) (q (w 0x27cc4de838f1576 0x14408f860b15ba 0x842028c06f003e 0xad4236872d093e) (w 0x2c40fa8df700b6 0x205445281bf109e 0xbfc5a2885715e6 0x19346db887905b6)))) (q (q (q (w 0x23fc0ea865d0c96 0x22144a289251ac2 0x21e416d8b45127a 0x23fc0ea865d0eaa) (w 0x214396411f9286 0x1b0c6fc811f010e 0xc9c1ed83dd071e 0x1bb44a28925129a)) (q (w 0x24f45a787970de6 0x1b0c0ae865c823f 0xf6c1ee8af303aa 0x250c43c8b4511fe) (w 0x1e5c37982db071e 0x207408f893d169e 0x19743aa8596823f 0xdc01981d50d86))) (q (q (w 0x250c5e688ff023e 0x1cb208fc527103a 0x47c04380850d86 0x149c40e8945124a) (w 0x14e1c7852700a6 0x388440380b1037d 0xbfc3938b8b09f6 0x2d3c32e8db7168a)) (q (w 0xad447f8879124a 0x33a44a18945127a 0xb6c0ea86c30f06 0x19546fc8795071e) (w 0x30f2058c52700a6 0x2bd208fc6ed1a8e 0x6f43258169012a 0x197417f836706d2)))))))) (q (q (q (q (q (q (q (w 0x24f447f8879110a 0x75436187831286 0x383c4a786f51706 0x4e66fc838f05b6) (w 0x2ecc09c811f1bf9 0x14402985270162 0x96c11f405180de 0x1447054053836a)) (q (w 0x2c6168874e80df 0x2b8c5578bef1519 0xf54037898713ea 0x4e62b485bc823f) (w 0x10f413981590799 0x37320aec1a9066e 0x2aec56b856903aa 0x27d44c38be317d2))) (q (q (w 0x2c2450a80b9064e 0x2a344b18a630f92 0x47c4c389f515c6 0xf4403782db003e) (w 0x182c4fd411f87aa 0x2fa46b98a5f0ad2 0x1d844b38a5d17c6 0x1f3c3af8c1f05b6)) (q (w 0x307c5f741f59156 0x7d44bb8d8b1156 0x1bc00f811f1b66 0x298c5848a14823f) (w 0x836420811e83eb 0x7c3ea83d103ea 0x7d61ea8a8d00de 0x285212dc60f175d)))) (q (q (q (w 0xf44531820d02ba 0x1dfc0fa83c70faa 0x1bc00f835d023e 0x4c00a803a823f) (w 0x7d63278b0a82bb 0xbea106cd531665 0x2bca15ac0af05be 0x1ca21c5c52502de)) (q (w 0xa3c1428b97120e 0x1e021e3c6ed0d86 0x1b0c5eb449f96d6 0x13ec300854a8b6f) (w 0x20444638bf70a4a 0x191c3618c3d0e4e 0xdc3cc83c702de 0x16dc3cb8525090a))) (q (q (w 0x19544f943c78dda 0xf1c24f89208b6f 0x37e44de43c78d86 0x1fea32bc8110cab) (w 0xb7444e43c7878e 0xe7c70d469b8c9a 0x1b2e0e78b008d93 0x1bce32682dd108d)) (q (w 0x27a4009801111d5 0x1fee629865a8e5b 0x314240ec4f708d9 0xbe23cec79d1296) (w 0x21e432e88418eae 0x314c649485991fe 0x23f449048938c92 0x196c46fcc511157))))) (q (q (q (q (w 0x2162475c6490dd6 0x241e1cc832303aa 0xde41be829f1a51 0xa240db823c9297) (w 0xde4136837e929b 0xdfc13683ce92c7 0x23fc32d496786f2 0x12624bbc94312e7)) (q (w 0x157c263497988a2 0x261e2b48c0892fb 0x1e441e083c31671 0xf041e18064935b) (w 0x12242458af493cb 0x27be34184c893d3 0x164c470c8e10cdd 0x2c061c0830c93eb))) (q (q (w 0x2c26030805f0dc5 0xd2c585c0cd0611 0x2cce0eb8c3a962b 0x18ba59cc6011385) (w 0x24a449e4b438312 0x2ece2318b02968b 0x36c6d14c3b88d6 0x23443174c538cde)) (q (w 0x33a60ca8c0b1973 0x35762b38d8d1805 0xbea6b0c9430f05 0x1d545ac49419282) (w 0x7542348b3705fa 0x192c32687de96b3 0x36ac42481d88c97 0x35c0c481089acb)))) (q (q (q (w 0x227432c857c9acf 0x35a65b5878116a6 0xc7a6b9c24d0d55 0x31026c4c1fd07d2) (w 0x4fc6204d8d8286 0x104a09fcd8d082a 0x34926cec4190282 0xf4c6e24d2587ba)) (q (w 0x36861d583769b3f 0xe8e3f6888d0745 0x2f6a446c44309b1 0x4541bc4bdb8f96) (w 0x17ec3cd85bd07a2 0x36b637e88109b4b 0x36de3e886830ef9 0x235e05c88d71815))) (q (q (w 0x21e46dec94317f9 0xbee1cc80b905f6 0x3b26e0c4630fcd 0xe5c6dd4dc582ea) (w 0x372e129837c9b77 0x101a6e6c3990825 0x14943354ddf854e 0x36661ca8d989bc3)) (q (w 0x15f26f1c5690afd 0xa0c2094de588c6 0x6e40d982f89bd3 0x37a61478de89bd7) (w 0x1e6a6f7c16f07bd 0x1aa20b1c16102c6 0x1c2c3544df78a76 0x14e43d94df989d2)))))) (q (q (q (q (q (w 0x2c6be88e69c07 0x1642005c00f001a 0x1e6a006c56f0bf2 0xf64409400f8c16) (w 0xbec3ac8c089afb 0x3ce0ca80f285f7 0x1e62702c60b0b21 0x1d5c59b4e098dee)) (q (w 0x38125acc1d516b2 0x1d0c3eb4e058ade 0x662708c439086a 0xf1c00e4e13979a) (w 0x386e3098bae9c2b 0x38961d080b50601 0x389e1c182db197d 0x5c24adc48512b5))) (q (q (w 0x16320b8c11907a6 0xf4e242856f0bf2 0xe561ca81d70601 0x2d662348b5f16b1) (w 0x2d7e367839b0f05 0x1df259ece171679 0x2e45ac4e178d0a 0xc7a715c5671c53)) (q (w 0xb7417e4e2f866a 0x9944044e31839e 0xb7c6c6865d0fce 0x118c17e83010eae) (w 0x159c2c081d51c62 0x38ce0e68b029b1b 0x1f345f44e3783a6 0x7c460b866c97d3)))) (q (q (q (w 0x2cd44958e32982f 0x11ac23186ca9257 0x38ce300862c8d97 0x38f630a83d90f3d) (w 0xc225f4c00b17d1 0x1d8447c4e3f82ae 0xc341a481e29c83 0x39160ab8e438612)) (q (w 0x4ca723ce4111cd 0x54c0d64e49829a 0x39360a7843a9c97 0x1b82727c6df0f21) (w 0x9ac1864e518a26 0x395613582509ca7 0x42a281c50309d9 0x182c3cb4e578b42))) (q (q (w 0x37643ff80489cb3 0x2e40ca8e3101ea 0x2bf60058afc9bb3 0x192586c00b1619) (w 0x2c28340658016 0x244600589108a0f 0x2d925f1c00b17c5 0x2c5f74b658016)) (q (w 0x2e1e0058b8697df 0x2fb25f3c00b17cd 0x2c66a4bed8016 0x34c60058d3099ab) (w 0x336a0a5c00b0295 0x2c66e4cdb8016 0xfe005803e99bb 0x1da01ec00b0079))))) (q (q (q (q (w 0x2c01d40778016 0x1ce00580728077 0x341249bc00b126d 0x2c4cb4d058016) (w 0x1d60058074932f 0x34226abc00b1aad 0x2c6df4d098016 0x2c3e0058b0e9b7f)) (q (w 0x2d02413c00b104d 0x2c6974b418016 0x576005815c9a5f 0x8324f2c00b13c9) (w 0x2c4d6420d8016 0x11062208b8c8017 0x38ca4d6c1930c5d 0x4446045478a8e))) (q (q (w 0x23064e58013002a 0x228626d88a11071 0x2ec4d688d11881 0x9c012866291a3) (w 0x1f2c16987528cc7 0x4400a88f89397 0x204a4ebc9d70026 0x18b431785410282)) (q (w 0x1b3461141418a8a 0x21e4420865e8a83 0xecc3c8484191fe 0x179c66d8b87171b) (w 0x474170889c9847 0x2bcc41c87e7037e 0x4ec149880b102a 0x1e6c2918167012a)))) (q (q (q (w 0x396e44d85bb0272 0x19248cc5751231 0x255272ec51302b2 0x302c51b4e5f90e2) (w 0x130a730c34500d2 0x2c0a731c5af009a 0xd2c0264e6585be 0x2f2464c4e678692)) (q (w 0x15cc6294c999676 0x165438087550ae2 0x2cec5e48c990b1a 0x564136806498a7) (w 0x192734c37906fe 0x1aba1d7c3ad075e 0x1ad434e4e6b849e 0x39be1d883769cdb))) (q (q (w 0x2942738c2d30e95 0xcb41844e738712 0x126422a86a89ceb 0x131c4bc84c89cef) (w 0x197c3ab82fc9cf3 0x44405280ec9cf7 0x1fa41724e7d8226 0x15bc6c1800e85cb)) (q (w 0x3a0630087f29cff 0x32b2741c567191d 0x2fd44d54cad8d6e 0x1b0c5fb4e858d76) (w 0x3a26464854c9d0f 0x1e02157c2af0a99 0x1aec32e4e8b8d9a 0x3a3e097837c9d1b))))))) (q (q (q (q (q (q (w 0x1c9a748c18d0c5d 0x1e0a28dc51b0a52 0x2d3c5be4e938712 0x18542c84b7d9792) (w 0x241c4a14e9581b6 0x11942be4e9795ee 0x3a661ce878488cb 0x3a6e3cd816b0b21)) (q (w 0x3a762b7860b1805 0x254274fc29115e5 0x81c1104ea19306 0x1bac6a38c509d47) (w 0x25445e68dc69a8f 0xe040e483069d4b 0x1aec3248c190cba 0xbee19282fa9d4f))) (q (q (w 0x1e6a754c7ff008d 0x3ab63038eab87b2 0x3abe4f78979098d 0x15f2758cc790f31) (w 0x317c3cf4d1d9a3a 0x3ad61a18b0a9d67 0xa3e3cc828f19d5 0x227446e4eb78e06)) (q (w 0x2c4e58981f29d73 0x3aee32681b30cb9 0xaf275ec6890991 0x3afe20a841b050a) (w 0x11602280b31a21 0xd1c2d080cd1a6d 0x2d4c47e8d1c9a23 0x2e3e5c784c09a3b)))) (q (q (q (w 0x32ba760c1c303c5 0x191c5fc4caf8ace 0x3b0e1c7878297f3 0x2502762c605175d) (w 0x2d4c6254941871e 0x30460c78c109d8f 0x12142508c991161 0x20c446c4c998c02)) (q (w 0x36fe0098dbe9063 0x246a5c8cc1f1721 0x307c0098011002a 0x4400a88909237) (w 0x1322448cc1f0026 0x3952296c4c50a5a 0xa740e24e558386 0xa763ae8d74838b))) (q (q (w 0x362240ec4431039 0xdc1c54d89866a 0x30ce3278c328717 0x3662496c53b1259) (w 0xc8c7134d998646 0x39b63248e6c9c4f 0x1ba6d1c0351b45 0xdc4f4406f85ce)) (q (w 0x1b2e01286ca93d3 0x142012c0251c6d 0x82408f40518f26 0x35ae2b78d6a823f) (w 0x17c26c9cdf51b25 0x1c722f6c5ed00c2 0x2cca2f8c71b00fa 0x1a4c4d5471b8d7e))))) (q (q (q (q (w 0x1be3c9806e8e3b 0x23aa4d5c40b1671 0x82402848eb8d6a 0x47e173811e80a3) (w 0x28aa599c3bf1b25 0x307c6df4907920e 0x8a26c9c2a51673 0x12c1154dbf8096)) (q (w 0x3b2622c84c49c6f 0x1314263850908f1 0x23ba766c4991d97 0x307c00980150022) (w 0x3b3e4f4858c91df 0x3ca768cb6d1261 0x3022079c0b9064a 0x31b2769c1951972))) (q (q (w 0x143c2fa4ed59bb6 0x3b5e1e485cb029a 0x14ae295850105ad 0x53476cc50b0be9) (w 0x2c1276dc52b0b96 0x88a76ec56b039e 0x3b7e0e481eb0556 0x3a1a770c8b50941)) (q (w 0x440ae4ee38c8e 0x2a4098415d983e 0x3b9e3618a769dcb 0xffa774c05f0be9) (w 0x75450f4eeb8302 0x3bbe5a287809ddb 0x3bce3618ef18ace 0x3bd634185a5097d)))) (q (q (q (w 0x32f277bc56717e5 0xba77cc469090a 0x27bc2638efb88a2 0x36dc1a8834f009a) (w 0x307c341855f0b4a 0x3bfe32489a69dfb 0x16ec14985230e09 0x2d3c445879b0f2e)) (q (w 0x1c165ea8bc28a47 0x1bdc65e4f019d26 0x165a782c4851e07 0x3c1e30a879b02d6) (w 0x1e8263acc751801 0x89a784c89d129e 0x19245fb41fb83f6 0x325c5ea8e929e17))) (q (q (w 0x3c3e116869e9e1b 0x1d3a788c0a10239 0x307c31d81a71a62 0x1d2c13481aa8c77) (w 0x3c561e38a489e27 0x34da78bc01f1471 0x87c0264f1986a6 0x3abe757821f983e)) (q (w 0x1d2c29f86b318e1 0x1b3c1574c718ea2 0x38cc23581430916 0x31042c687810f0a) (w 0x2f345b588f71896 0x25444a7895511a6 0xabe3008b170ace 0x3c6e359853f0e91)))))) (q (q (q (q (q (w 0x312a78ec1810155 0x10fa78fc94311a6 0x1a1c3a94f2185a2 0x16c602585b09e47) (w 0x36fa792c1a90c89 0x1bdc5234f278d0e 0x3cae093837c9e53 0x3b92796c1c904f9)) (q (w 0x39451b4ee582f6 0xd3c3e88e169e5f 0x2c7c4a98dd49c2f 0x307c3e388269bab) (w 0x17744f28d2e9e63 0x942799cc1f0bb6 0x1eb43544f35853e 0x4400a808c9e6f))) (q (q (w 0x1b02046cc1f0026 0xa8412846c1856e 0x33aa128c6af0d52 0x19279cc79f18be) (w 0x3cee60f85df0bc6 0x3b92699c1851a65 0x542b24f3d829a 0x307c4884565983e)) (q (w 0x307c57e86aa9223 0x3241a183089e7f 0x3d0e0ac83ca9e83 0x2c2c185820d04ee) (w 0x307c1d7420d983e 0x191428580d0875f 0x201c16e8d9881a3 0x187c6614d998fc6)))) (q (q (q (w 0x3832661cc1f0c3a 0xc32706cc1f002a 0x27943c88f4584f2 0xc9415a4f47983e) (w 0x3d2e13b81e69e93 0x832746c6491d19 0x192106c331019a 0x3d3660f85d90baa)) (q (w 0xdf41bb817d1c91 0x3d3e13283a29c93 0x2c3257ecc1f15f9 0x307c0324b0d983e) (w 0x13e60f804e80cb 0x141a026cc1f0099 0x307c5f14507983e 0x2d9660f8b6497c7))) (q (q (w 0x2e1a5f7cc1f17dd 0x307c5f34b87983e 0x2fb660f8bec97cf 0x52a698cc1f1a61) (w 0x307c66d414b983e 0x337660f8cdc99b7 0x4200acc1f0029 0x307c0094011983e)) (q (w 0x341660f8d048027 0x34226abcc1f1aad 0x307c5874d09983e 0x209e60f8826961f) (w 0x34ba5a0cc1f1681 0x307c4f24d2f983e 0x2e60f800a93cb 0x308a5f4cc1f17d1))))) (q (q (q (q (w 0x307c7314c23983e 0x39a660f8e689cc7 0x3972733cc1f1ccd 0x1c340084c1f983e) (w 0x1aec5924e5d8e16 0x308a7a8c6491832 0xd5c1864c238f92 0xecc0324357860e)) (q (w 0xe9c0324f53876a 0x5f40994f558752 0x191c5b64f5786fa 0x1b744f24b6d9262) (w 0x3d6e0ee83069eb3 0x34c2691c2b91a45 0x1f1c5a04f5d8bc6 0x1bdc3f989c69ebf))) (q (q (w 0x1e4413c8e508fe7 0x2c0a728c3bb060e 0xb8417183930722 0x24e27b0c36f06d6) (w 0x17a44f2493996a2 0x3d647b1c79116a3 0xecc6964f5997da 0xee41db80649a5b)) (q (w 0x1d0c39c827c9ecb 0x1d0e06483088e73 0x1926d6c6ff1b59 0x10dc21c82cd02a6) (w 0x5341bc4f67869e 0x3da6289827500ca 0x1947b5c26f06ed 0x1f1c7b4843b02a6)))) (q (q (q (w 0x159c62d4f698a26 0x1c34164874c9edb 0x3dc613882d49edf 0x942787cf0f06ed) (w 0x212c4044f7389d6 0x1d2413a81aa9097 0x237c32e4f758ea2 0x544724f778d6a)) (q (w 0xa643a74f798022 0x3df61f083789ef7 0x8827bfc4eb0d51 0x20cc08e4f81858e) (w 0x1ad446f4833900a 0x1edc7ac4f839926 0x3e1e1e484c29f0b 0xc3a4afc11712bd))) (q (q (w 0x157c5ef4f8983c2 0x7ee0ee81fa97bf 0x3e2e0328f650e85 0x11bc261850108ad) (w 0x393e1e08e4e9f1b 0x10dc21d83370359 0x174401c83e1025a 0x3e3e48883bd0bba)) (q (w 0x37742c28edd0af9 0x19f41144edd966e 0xfa421e4f9185a6 0x3b563278ed49f27) (w 0x19b27bcc0131ef1 0x3e5e0f88f958df6 0x159c25088b710cd 0x19243fd44a1890a)))))))))) (q (q (q (q (q (w 0x2a40764f998d6a 0xa8c20340a982f6 0x3cae1d78f2a82f7 0x3e6e35586d51a62) (w 0x3e7603284e51a09 0x1927cfc5130d51 0x1fe448243b5876a 0x263c56c4d239a46)) (q (w 0xaa7d0cadf15ce 0x3e8e183830d068e 0x2b127d2cbad0cb5 0x32b45574fa78c02) (w 0x30ba656cadd15ae 0x1ad432d8fa9975a 0x2b7c5738ad9158e 0x2b342428a9c9f57))) (q (q (w 0x2b446ea8cd09f5b 0x3ebe5738ad9158e 0x3ec657086011585 0xf1c7d9c601157d) (w 0x18045634fb594ce 0x3ec47da8fb795ce 0x2b547d68f029f6b 0x3c0e4cf8ae1159a)) (q (w 0x2b4c4d888ab19ad 0x22ae5648aa315b6 0x27c27dcc349060d 0x267c78188ab1f4a) (w 0x3ebc56f48ab9982 0xd247ad49f19542 0x22ae45589f09e07 0xc660e383190ed1)))) (q (q (q (w 0x3d6e0d587d90e9d 0x1da27d2c71d15ad 0x380456b4faf87c2 0x2ea66608ba91c03) (w 0x2b8c7048bad0e39 0x3eee5728ad7159e 0x2b147468bad1729 0x1d3a5d6cad715c6)) (q (w 0x2b8a211c4230842 0x28b277fcad71dfe 0x197c38e8a4703aa 0x3efe47f8fbd9982) (w 0xc1a7e0c56714d9 0x3f167b28fc3865a 0x3f1e555864f1551 0x284a7e4c5671559))) (q (q (w 0x2a2c5248ac3055a 0x38e450742ad94ee 0x2afc5398a87148a 0x291c6688a3c9c73) (w 0x305456c4cd1948a 0x3f364cf865a9f97 0x3f2e7e68fcb15bd 0x30a65698c291545)) (q (w 0x33427e6c01f14f5 0x290c5278a491baa 0x5240984cd1948a 0x33c0ef80649f9f) (w 0xf1c53b4fd19f8a 0x7c53e8a731fa7 0x2b927ebcfcd1fab 0x3f6647d8b4f0f36))))) (q (q (q (w 0x31ea7edc7d50e9d 0x2b8415c86e90712 0x2b4c53e8adb1522 0x292a7eeca3515ce) (w 0xa7c3554fdf80a2 0x1bb47d94fe1854e 0x3f8e3cd87991f62 0x2b3456588eb150d)) (q (w 0xfc453148eb9456 0x2b6435a8ade9fcb 0x23fc7e5499f933e 0x299c3cd8fcb92a2) (w 0x71a7f3c5f71982 0x361c4e9424b8496 0x3f741f48a669fd3 0x12cc284847a9fbb))) (q (w 0x26c64d88ae69fd7 0x2b7a7f6c3c715b9 0x32b27f7cad91826 0x32b65578ae30ace) (w 0x2c647e089451d25 0x7f8c65b0ff6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,15089733908562725355524),(5,1153060608667066549),(6,188022998654998),(7,210015244476478),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,1144037462735388731),(18,188186834760201105790816354310),(20,106663500726409),(21,954848893111279762),(22,12080996517),(23,14228693186),(28,1139516821147672730),(29,106663500767378),(30,106663836401810),(31,109414427410578),(34,14124386225482306836784080913900290052),(35,145140366901257),(36,145140367032329),(38,11275534473),(39,13423018121),(40,8855247873136459685929),(41,1342130966160039973),(46,15089778950057228369924),(50,13691617436),(51,16711680064),(52,136902151184408),(55,1080956278068961333),(56,14942214005766452543494),(57,106663500832914),(58,106664373272722),(59,113812473921682),(63,131954281685163),(68,13423149193),(69,864779649745649816),(70,927843789497942074),(71,1067476271016558792),(73,188022796754963),(77,1270064574820999191),(79,12618824998795486674968),(84,12215083159),(88,77380144857966262831554733),(94,10182836931263069331474),(95,10182981046451145187346),(104,633897843965326329546490314912),(105,954862087519248530),(106,954862087519273109),(110,1252017190694215698),(115,122605748281490),(116,100065759912082),(117,100066162573463),(118,100066162565266),(121,84628386424216047893815318),(143,76775939702581303783628841),(156,1558297154224300058),(159,102770500966292360578662429),(160,479133691420857509088199139048465979457540),(162,15975150601404246343700),(165,1071985916682657962),(174,113261375897751),(177,210015244001311),(184,1072084487135500449676905406486),(189,9371810785588482990238),(203,10625612834976808796184),(204,1540300898059329558),(213,864788446912544936),(214,1008894837821505688),(215,1008911880453079196),(216,1008911880453062808),(223,1769969080590188548),(226,102266125508775),(229,116559507513384),(232,562985691509071913),(236,10773132750418941878306),(241,94569275629730),(242,98967322140834),(243,98967590576290),(244,98967590600869),(246,15680214383551335211049),(249,1324083581899038754),(250,1612350796187099174),(253,70126220762172394527023240),(257,1035923583082487970),(258,1035927981531660455),(259,1035927981531652258),(262,76170185867533629122846873),(271,101716705083529),(281,93090424327064095132295193),(293,842269348727128227),(296,8707921659766498492578),(301,1720444883556851791),(307,1878059875398467634),(326,187473309876274),(327,14094924830807067254831),(334,2039934),(342,4868332960049303093139618782683198),(343,7768477352751632656515387906719748),(346,11363464596172608577555),(349,11215908654132681343016),(350,11216124826914795126824),(351,11216124835161333678124),(362,1080961229026328744),(363,1080987069898670284),(364,1121502422638174372),(370,163425616528745694349412581380),(381,12544348966809523101721),(396,76775940166522441596960931),(427,614082641869839596455638401188),(432,188022797279302),(453,14462675234789779685392),(458,11363487114170745593876),(465,1541621604640814286542195166150660),(471,112162871140533),(474,1139522868595876012),(479,22951903239),(483,69827377897575),(484,14228742341),(489,1540287703919845449),(495,193137991266184144307630505990),(512,1144019871287689398),(513,864791192536604731),(518,12986944728736788373565),(529,72846562344924367744917689),(544,188022797148227),(546,139653412798563),(550,210563389628466),(551,128451984265228652957433923),(559,3791242392715865111832347824879312316426928132),(562,1531270608053706825),(566,11953868503918762827842),(571,112163609419970),(572,116561924366530),(573,116561924391109),(575,188022797180995),(577,4685936919366223913033),(582,12027736546106405347394),(586,126457260597442),(587,126457663258823),(588,126457663250626),(591,27985420396),(592,31133455799765102011908146),(596,128106796474565),(615,1932097572764778528),(631,128656686538949),(641,981897982089142466),(643,130305752391836),(653,1657386792527847503),(654,17047150718),(657,562167573919715776909369585446283225726982),(659,16712073328),(661,131956429430987),(662,8560262141533687939208),(672,1603350193397932105),(674,1585320401457225801),(675,1585336895406874701),(677,12396644407632502292552),(678,12396716465226540220488),(679,12396716473473078771788),(688,1008921229322191048),(689,1139547610761666747),(690,7600842277073078861864),(701,881506398395621404264207106084),(711,4612122919273658540085),(726,16711991398),(728,74961665934849711573115017),(730,1715923141182242890),(731,17),(737,2892123),(758,138553499271380),(760,1144046262788374758),(772,188023401308239),(784,139653010940122),(785,1144037465621381295),(797,5192893617573520432040601749684385),(805,1751954682080706564),(810,7),(811,1751943139087859728),(817,23891640325),(819,486442641329111076),(845,229253677752355),(864,1657386792661819437),(868,208915598319661),(869,210470662604424519479910858758),(872,2515296122368746694291070814126084),(889,231452701007907),(890,1720444884227678255),(898,1715941283325288507),(909,195720250826797),(910,1603407919570575428),(918,8265069193209423577184),(924,77682376290325531360313508),(929,846777897163399321),(941,237501088940082),(974,314470926191660839755829436457),(977,1148557009241342140),(1007,14351864145614343290884),(1008,3984938119419493122068),(1009,14499438098204019703812),(1010,118780098034396914232901636),(1011,14647012050793696116740),(1012,14794586003383372529668),(1013,14942159955973048942596),(1014,14794631044877875544068),(1015,15089787958356128956422),(1016,33249260510079334830530613),(1017,572015983461122086),(1018,187473309761572),(1019,228706942304350),(1020,3547457),(1021,486442641329258546),(1022,9777125665127778091014),(1024,3252489),(1025,3350793),(1026,14315015698961427202052),(1027,14499483139698522718212),(1028,14610163604140780027908),(1029,14794640053176776130566),(1030,14942204997467551956996),(1031,15495535255487798001684),(1032,14351918195407746891782),(1033,1582216129875072045039775274549252),(1034,14610172612439680614406),(1035,14646976031894496624658),(1036,14499402079304820211730),(1037,72844901930781155104465056),(1038,1459212463790161989),(1039,2292152470062705267505270049783812),(1040,3252501),(1042,3350805),(1043,1153060608600137921),(1044,3252503),(1047,3449113),(1048,2793753),(1049,1541606744221375002852857072451588),(1050,3219739),(1053,127243058445614023782727747),(1054,126034132625999394608021571),(1055,233103042428978),(1056,15532464787827211018276),(1057,8855301947122877587520),(1059,231453774987314),(1061,10810134324956612395012),(1063,3252519),(1067,3449129),(1068,15532644931812305838116),(1069,3547433),(1070,3186987),(1071,3219755),(1073,1720568580225638479),(1075,235302065684530),(1079,3514711),(1080,3514715),(1081,3547451),(1083,3416373),(1084,3449141),(1087,3547445),(1090,3383611),(1091,3416379),(1093,3383643),(1094,12175256455500821782597),(1095,5),(1096,1035941175671111782),(1097,4169446090902021226537),(1100,3984938119419493163028),(1101,3416411),(1102,229254751731762),(1103,3219787),(1104,10441334570166161858626),(1106,3219781),(1107,3252549),(1109,5152356033651507408396470557851716),(1110,3252551),(1111,10441154401987918348292),(1114,3449161),(1115,3514697),(1117,3187019),(1118,3318091),(1120,927837191354384408),(1121,927840490963058740),(1128,3579091735398232530973),(1129,3449173),(1131,3136216739298148761625),(1133,188572754493472),(1135,13171484235866900537385),(1136,1544791303614152742),(1137,900826588974825544),(1138,1144020968852832382),(1139,136352462291090),(1141,594281949503797045160649211972),(1143,1135020367473262716),(1147,3514721),(1148,106664843034770),(1150,3416421),(1151,3449189),(1152,9445818463007429755055),(1155,1042415032511587050742912393269),(1157,197370860912702),(1158,14056689230934203318292),(1160,16980336812),(1161,3416427),(1163,3481963),(1164,14647124667723489001476),(1165,927847088032825408),(1166,196268530483268),(1170,3481969),(1171,954869784503271508),(1172,227055728476210),(1173,484580037162635844347011856612615077806084),(1174,1058468521871622306),(1175,1058466322244468931),(1176,1387144423317872681),(1177,828761848514101396),(1178,959367887847751827),(1179,1071985918897512661),(1180,13171538251021392715817),(1181,1121498024120844312),(1183,1477237307995660356),(1184,37782916625420250870333460),(1189,8744810636617775857818),(1190,1342104577746755623),(1196,1607854893543809118),(1197,12101528029849228484633),(1198,1071986469458288813),(1199,15121510078609214046209153087049875460),(1201,104466155413658),(1203,76169411041232688092774554),(1205,118761551593629),(1207,231454110531634),(1209,231454446207044),(1211,209464213651524),(1212,126457663250629),(1214,72846340934460285912662152),(1217,1896075923175489609),(1219,1531273906789720089),(1221,819747501359243321),(1223,572019282264440900),(1224,65289853509024612403929224),(1225,1157557611157856458),(1227,9371954918369550155922),(1229,9372026984762097533151),(1231,138554573144173),(1233,195720318378052),(1235,1603350194002083908),(1237,14094150241908870094913),(1238,1585320401457127453),(1239,1474612),(1240,13135225833340722462788),(1242,109411956125732189210689610),(1245,14094393464879741657182),(1247,1144042956669296749),(1249,14094177265709348806750),(1251,1612358492768493606),(1253,76473450484245892672528553),(1255,1144051207436230842),(1257,792320013149539043741066928153),(1259,113261912899742),(1262,141304224751680),(1264,4612122919272249204768),(1265,2064508),(1266,139101912670389),(1268,255037108223340089959562477572),(1271,75264524574546076341141640),(1272,628949711139100025439022284924),(1274,3800470677032324612118),(1277,4685954936513512489010),(1296,9445854489604351598745),(1396,972894630655205529),(1397,65288746528717261354745992),(1398,1071986469458452675),(1399,3121509),(1400,22885146732),(1401,14462598659850004201478),(1402,1582191371073917402547305542893572),(1403,1711436585125814325),(1404,1711436585461358645),(1405,869299194237984922),(1406,139104127639708),(1407,195724143591522),(1408,99516809379901),(1409,1541626551262151142884897198227460),(1410,115708633757849303062952939926953771712516),(1411,1062978719374139562),(1412,138554371817629),(1413,959370087072440473),(1414,1071985916615409820),(1415,1153060608667246785),(1416,3137877),(1417,163421989308510949497330778116),(1418,1121513417821560985),(1419,56631157760073),(1420,3481957),(1421,1603340847549161539),(1422,186926976639058),(1423,3481959),(1424,1630363545428901930),(1425,3383659),(1426,14056914439506498437162),(1427,4612181473215237333045),(1428,1630371791967707210),(1429,1630365194897940522),(1430,2711877),(1431,1342104578082299938),(1432,572013783028457542),(1433,4650170895791675062601245092696206872808742916),(1434,195720318345252),(1435,1603335349118509092),(1436,113261375971486),(1437,3383655),(1438,562982392772861988),(1439,1153060608667033781),(1440,1153060608600088769),(1441,193524851810398),(1442,209463542431794),(1443,3137879),(1444,13209409044480025837647),(1445,1333096279584350225),(1446,195719982514212),(1447,3383679),(1448,139102516650165),(1449,3416405),(1450,4169428084751996698697),(1451,71335294308875746953150634),(1452,25692699261632521009700884),(1453,25692699185069677875593241),(1454,2924885),(1455,208915598417965),(1456,3615944689499939045396),(1457,3514709),(1458,139101912703165),(1459,77380144655277889508679840),(1460,14093884482799194873915),(1461,3416445),(1462,31132865413871204544430121),(1463,208915598417979),(1464,1531270607113986073),(1465,22817710085),(1466,1724940787072729136),(1467,1139515171880214682),(1468,77380144655278989221634208),(1469,4685896368825286697001),(1470,227057674633295),(1471,126458804101314),(1472,1603350194404778020),(1473,210015244378174),(1474,4685968447310783823923),(1475,139104396091548),(1476,1607825203843858440),(1477,210015244394575),(1478,1153060608666984621),(1479,7261637491075828389910521844654178),(1480,113262516822174),(1481,3137889),(1482,210015244525630),(1483,1612358493171146790),(1484,196819494158374),(1485,196819964190790),(1486,1612358493171146822),(1487,3121493),(1488,1715924790650994720),(1489,77380587593332631719747760),(1490,23891599365),(1491,29621818896386251586568212),(1492,74962034928231242749427748),(1493,4611956265194912890916),(1494,76171477274747664574431268),(1495,1720444883556876367),(1496,25502392433),(1497,14124589089193633536458116562071633924),(1498,1603418372179566597),(1499,6912909317),(1500,210019539738721),(1501,9187383865151929393302),(1502,208915598811196),(1503,1612349146651181129),(1504,1612349146919657545),(1505,1720444882952659003),(1506,1603418372716699653),(1507,2941285),(1508,3383639),(1509,423385099720507412),(1510,3449175),(1511,210562785624134),(1512,4685936918815662743614),(1513,227057674756158),(1514,3137917),(1515,25703719020),(1516,13171547287910615859262),(1517,76473450290568017609162921),(1518,1139516820946329748),(1519,77380144799411770624311449),(1520,68010047216050380687458440),(1521,139104395944129),(1522,1153058407294771353),(1523,130307833209004),(1524,139103993340097),(1525,136355617038435),(1526,1153060609002741948),(1527,139104395894977),(1528,57491281268285435705404506314727538692),(1529,486445390309769289),(1530,23958888556),(1531,68726725296196),(1532,563009333962121289),(1533,13624737989),(1534,208915598417973),(1535,209462670016532),(1536,25502392427),(1537,1540287703718445129),(1538,117570471166459236979884036),(1539,13134644792563941941321),(1540,1531270608053510169),(1541,186922681409561),(1542,11363460092572981239833),(1543,7343049350197241128486661276581930),(1544,16118471665027722502496899308154044420),(1545,1603343596932317252),(1546,195720653922372),(1547,886454532439454422123831173156),(1548,208915598762044),(1549,101167217803285),(1550,195720251088973),(1551,15906349228),(1552,14351940706808008589316),(1553,139104395993275),(1554,77378373745326066475860128),(1555,122607761555607),(1556,108208232837436629502935078),(1557,13577312604388260913200),(1558,210015244632161),(1559,1720444884228071521),(1560,196271215042620),(1561,1612358492768493638),(1562,226506643882020),(1563,210563725279268),(1564,70730351788226115544768659),(1565,1724175665335251888982071854546948),(1566,202317723713553),(1567,12986944728737794744345),(1568,22817710100),(1569,1720444884228071518),(1570,1612420071593664610),(1571,193520556793936),(1572,1585329197751689289),(1573,22817710148),(1574,8892393620597372223599),(1575,186922681647177),(1576,13577312605488510672937),(1577,68623971403460006133080992851739852804),(1578,1585320401457127449),(1579,1603338096756564009),(1580,25502916733),(1581,441404446032314418),(1582,3449191),(1583,3137895),(1584,1585329197751713865),(1585,195728975347780),(1586,1720444884228038750),(1587,1603340847884443689),(1588,959370086870974611),(1589,1558330689530323026),(1590,1612350796187099206),(1591,11363464596172608782377),(1592,633898146676441593120836821086),(1593,563003286043983904),(1594,572025879535640670),(1595,572025879535648862),(1596,25703718972),(1597,563012083210747952),(1598,1724940787072729168),(1599,2892119),(1600,1711472324556046461),(1601,208915598368821),(1602,13134928556726881714274),(1603,1603350194404737092),(1604,195724143509572),(1605,210562987048992),(1606,4058747620860099182662),(1607,4058747620860099182665),(1608,15385354707098933878834),(1609,1603343596931948585),(1610,196819964190793),(1611,1720444884026400827),(1612,38387453520384785700692036),(1613,4685981960310501392457),(1614,4685981958111276613694),(1615,4685981958111276711986),(1616,210019539738734),(1617,12101573072443377524806),(1618,58337681405927365620793497),(1619,186922681573396),(1620,129758144053359),(1621,1891580569482674205),(1622,9298276037814302441540),(1623,68727060734025),(1624,13577312604387119996969),(1625,1896067125874008089),(1626,195724143591527),(1627,441399498229973028),(1628,187473242865696),(1629,193132549882357634578994298886),(1630,495455339551440964),(1631,32644797429120939409686569),(1632,15705358435),(1633,1148554259388391598),(1634,102266795630643),(1635,441399498230013988),(1636,186923084324937),(1637,1878054926186668085),(1638,77380661380308926557708457),(1639,12986944728737325310021),(1640,628946084140262234968328405044),(1641,8633941019887496151101),(1642,7822248249101095469202),(1643,111225787599529900138831945),(1644,12988048112295902568480),(1645,16980385964),(1646,16980287660),(1647,210015244238879),(1648,14094177263506634424379),(1649,1612349146650714147),(1650,855785096551391255),(1651,3121521),(1652,3579091735398232530969),(1653,196819964190758),(1654,72846562326919315621159088),(1655,119860995194963),(1656,7969898771128894758983),(1657,1736788),(1658,557140121141952939102823506070),(1659,123156108107928),(1660,6789163017631221293095),(1661,1058450378654703779),(1662,1720444883825385566),(1663,14093884488297558581339),(1664,855787295844180133),(1665,208915598368797),(1666,1085498367852232860),(1667,60755311598650549368701076),(1668,8892402629444485013660),(1669,1008928922883293336),(1670,1153060608667033787),(1671,1058450378654703791),(1672,7859218298442515480729),(1673,3121495),(1674,77379480572492335677833375),(1675,9445818464106941358256),(1676,633898146602654643770208157857),(1677,1711436585461702716),(1678,229255422844996),(1679,188022797328454),(1680,188025011920966),(1681,107900798801651214345117721),(1682,1720444883153936415),(1683,208915598319645),(1684,1067481766225600674),(1685,1071986469458534605),(1686,1139539911093215405),(1687,1153060608599883932),(1688,132507057873052),(1689,122608164495519),(1690,15532428756830967447588),(1691,65289410679062857581273236),(1692,1062978718233223341),(1693,71939757236704607144108230),(1694,70125667467947571359850649),(1695,1062978720179642575),(1696,9445818463007429746864),(1697,9445818460807802511536),(1698,1153060609002922172),(1699,38387564223372722646269993),(1700,1062978719374237866),(1701,65289410679062857581273238),(1702,96717644530288698296016921),(1703,8633891473697612832933),(1704,128655075287149),(1705,959372835851509917),(1706,13209409048328652177481),(1707,1071985916682657955),(1708,8560293671679284551816),(1709,139653010899039),(1710,4169428084752600703049),(1711,188022797328406),(1712,230905831325756),(1713,1582171564033141253508066162376710),(1714,1724210330074572507794143667339268),(1715,6789090951241090211863),(1716,1878069769795158066),(1717,4650170895791857596858224038117881882857226244),(1718,2089208),(1719,186922681647181),(1720,3136216739298148761620),(1721,1071986469458370735),(1722,17047691390),(1723,193520556818449),(1724,13758939331),(1725,1116998264529788969),(1726,172876403910419723494068121908872589918212),(1727,16711942240),(1728,21103076649220553042591711637287256068),(1729,210563054059570),(1730,16711483432),(1731,3137857),(1732,869295345141883030),(1733,16711843924),(1734,3969995480534465426223052429172059877222170628),(1735,16711581748),(1736,4683302148164747874172463977097869418901323780),(1737,131405465313438),(1738,4605253625684767295239665535438140985753780228),(1739,235851754487888),(1740,4382515672016318803437522207894360869488869380),(1741,1703910586891928834940339568640004),(1742,11806208975238511067165),(1743,96717644530287048760139807),(1744,1139516821349032106),(1745,2089281327771039405301756061679620),(1746,945890769034245210117151350866),(1747,1878054926790713394),(1748,13134590733973505613865),(1749,14351949740946371952644),(1750,117572721930475793989894150),(1751,16644915299),(1752,11363577187812560371741),(1753,16913473660),(1754,2080894),(1755,9187564034978299257016),(1756,1657386792662081613),(1757,93090424349583742737989661),(1758,230905830973493),(1759,70125113957525223174881433),(1760,119989023854011543407607812),(1761,231453775011890),(1762,100066363891858),(1763,188022797279254),(1764,1071986469458256035),(1765,70729097265496320885670042),(1766,96718677547956825762471984),(1767,16912932988),(1768,8486367034861421453376),(1769,14094433974186912243806),(1770,1616862092798517345),(1771,14499523693536048365572),(1772,31060344489174630292875169702933444581400336449540),(1773,197368914526258),(1774,186922681409555),(1775,9372022455321329320094),(1776,13208364209366475989071),(1777,186923084324884),(1778,186922681647171),(1779,209465488687166),(1780,11806208974138999431207),(1781,11363464596172608692259),(1782,1835104),(1783,235232183879171737600011665414),(1784,193520556564511),(1785,14757800599428658323474),(1786,188022796804115),(1787,1062978719642673354),(1788,1085497268340744399),(1789,16711598182),(1790,2039910),(1791,209463475421216),(1792,1117021365884412015),(1793,9445881505703953752254),(1794,188025011920918),(1795,196271215050812),(1796,1720444883825385534),(1797,1376296),(1798,1117005968963780754),(1799,229256563482677),(1800,42208100647479886865194521586801508512),(1801,1896085268621598742),(1802,72542707243241762295095399),(1803,1121528812863496361),(1804,1785946),(1805,210015244574799),(1806,208915598368813),(1807,4259959620605676836568078430114822400486981636),(1808,118479416146543790858043398),(1809,1603350193733214249),(1810,93091900048575592447320089),(1811,3984960626420970070057),(1812,25692699261632521009700889),(1813,3136275286093304504345),(1814,12765570287405265018909),(1815,7121298996997744017558),(1816,1387139475112747028),(1817,193522570109008),(1818,2031847),(1819,70125113957525223174865049),(1820,6490940593293536096501609198829630),(1821,96718751479049958145302553),(1822,1720444884026400799),(1823,103366442524829),(1824,136902218104978),(1825,9187325324954648723604),(1826,9187325324954648723613),(1827,13020446866),(1828,981888085410529426),(1829,123156108132504),(1830,77378373754336014173970581),(1831,1153060609002479789),(1832,77380587588830130597200053),(1833,846776247359201428),(1834,102266259726501),(1835,64382716206256697879199880),(1836,210015244632155),(1837,38094646038151463995753657945095232084282968162308),(1838,1085498917607686291),(1839,3137883),(1840,12544907472544999063637),(1841,4706073690776835459157389982630040),(1842,12629004730227601394751159520540540932),(1843,136901614280841),(1844,112162938249370),(1845,1062978718233223331),(1846,1630365194897940554),(1847,1139515171880214698),(1848,77380144857966264442167465),(1849,837769594638180413),(1850,869298094457921684),(1851,8781713157805858996423),(1852,70126184012814281074090120),(1853,107605761446326966176481300),(1854,65288783480752204265234568),(1855,572011034853228594),(1856,197370860912737),(1857,4058747620860099207241),(1858,1053968765031374916),(1859,68727060840516),(1860,14462751801482010001480),(1861,25502392397),(1862,195721459228708),(1863,986391685037899923),(1864,1585320401456848921),(1865,1711436585125814331),(1866,1540300897052254233),(1867,563009331411722281),(1868,208915598417949),(1869,14094852773211955413023),(1870,1540300898462031945),(1871,118478825850720236066701318),(1872,1724939137335410761),(1873,4665409825786960047547858786992264),(1874,210562785648662),(1875,14021128878653820608619),(1876,215509111078921),(1877,1720444882952658975),(1878,1720444883153985567),(1879,338961285152716275955120182048623160598680),(1880,572025879535271996),(1881,1616862092597116990),(1882,959372836119945369),(1883,1720571878760570927),(1884,188572821504050),(1885,195720317820963),(1886,75263602201309745218134152),(1887,6491123774564741343056225133461536),(1888,94569476980901),(1889,1711436585125765173),(1890,1720444883556900943),(1891,27985092676),(1892,8560262138234951237701),(1893,70125667485961969869537416),(1894,574473699432992604957456220296),(1895,56826586140751841750898603635475873796),(1896,29621708139352918076047401),(1897,29319919496391667548069913),(1898,4169446102448839639090),(1899,9298167941526634266821),(1900,1135030265628467356),(1901,76171182081805395611517137),(1902,3969995445642230536874149253636865319810154500),(1903,8560118005444689322021),(1904,1896059428487610436),(1905,68727060881476),(1906,102265051635863),(1907,1080966173539803194),(1908,1135030265628426413),(1909,7084410014100092207255),(1910,837761893560393765),(1911,563009333626552370),(1912,563009333626576946),(1913,563012082405646386),(1914,75264524615078472987492548),(1915,59380540809289),(1916,495455339551563849),(1917,14228709573),(1918,9187564039926839845057),(1919,1603420022453911620),(1920,4686036004055584088123),(1921,1121499673456353443),(1922,4685959442312767021124),(1923,14094852773211150008351),(1924,38387453497865138430525490),(1925,68726725369924),(1926,4686036005156035239995),(1927,896326019355865019238262333538),(1928,10404224894390134603803),(1929,5192893617573557357036902855041192),(1930,8855247873140889280564),(1931,9371954898027645567028),(1932,75263602169766953224446100),(1933,9445818464106940571729),(1934,860274950338150547),(1935,25569173572),(1936,77380144655277889710039200),(1937,77380144848943669944123561),(1938,77379554490087314971697305),(1939,72845197051658138817970329),(1940,8633886944255435137076),(1941,8080592741425252483229),(1942,8707709976289488486437),(1943,810735354235740212),(1944,1139547610694770881),(1945,1153060608600137909),(1946,860289794953273506),(1947,1148547663123792063),(1948,4685968447312394436646),(1949,15101239468),(1950,12483518615),(1951,1139541563380416668),(1952,869298094323507353),(1953,1135012671898730668),(1954,1067456477927940244),(1955,9445872488607349317780),(1956,11363487116369768685587),(1957,103915929772194),(1958,14698586284),(1959,2210970833029067331860461986643972),(1960,563010433741979690),(1961,139101912670395),(1962,112163139592379),(1963,65893504672012992762839186),(1964,1153060609002741941),(1965,2832537686050201964323873003097296572324872360),(1966,1085497818096607445),(1967,1139547610694721729),(1968,427415423581759406123752360328824545656836),(1969,1153060608667197621),(1970,112163139592373),(1971,77380439852725414145786025),(1972,76473745636633229967982779),(1973,1067457577909444781),(1974,441404446233641010),(1975,72846488553457668425375913),(1976,1080961229026295973),(1977,71335294313373298058428578),(1978,633898146676441610717519790248),(1979,34156213169748530847621156),(1980,1144027566728003710),(1981,77380144857966262831538351),(1982,869298094726373530),(1983,1071986469458632899),(1984,58337459986447837458366600),(1985,4169459615445604016169),(1986,1148557009375371445),(1987,70125519893996081396629640),(1988,6936804533563641110676),(1989,7527140877968797434009),(1990,8560212598639050645640),(1991,77380587494231998031388848),(1992,72846303896839356083912840),(1993,77378373727311667630825632),(1994,13208350698567593484326),(1995,13208350698567593484329),(1996,508965587268436018),(1997,72846562340426815028764842),(1998,8892402629446632571036),(1999,130857655967946),(2000,76776087785534663959494724),(2001,64080005230591513344573586),(2002,13135198801847085146180),(2003,136354475270239),(2004,1607854893543809121),(2005,628949711139100022133775679556),(2006,1080990367828803655),(2007,9372063008608830873787),(2008,1144046261780742239),(2009,1035951068121186399),(2010,76776087785532471647846495),(2011,1144052858850607199),(2012,1121499673456353444),(2013,76776087821563468091785278),(2014,107603032057855374236033092),(2015,127248076626593098325008452),(2016,116560715472954),(2017,869298094457921700),(2018,918840439138066596),(2019,1053968770869780564),(2020,131955623329875),(2021,14131340999524713513028),(2022,76776087713450685401202812),(2023,837756402512601234),(2024,64382827035356422594650261),(2025,8855274894738653503546),(2026,628946083992661239888824565885),(2027,628949711139082007739427618984),(2028,1607924721591763006),(2029,72846562344933714600403120),(2030,42208100627673148689435260331073273982),(2031,9150666023435076329513),(2032,129758144225455),(2033,115461787800176900076199998),(2034,136352261169327),(2035,5152356033651507408395919593865278),(2036,948300458099496958378356580377),(2037,128107333427397),(2038,1117024657507065959),(2039,107603696185707707914534980),(2040,524942796319785777881630122034)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2466517,get4 s2466517 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2466517 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b727e7c0a71f9d 0x254447f8ad71826 0x3304609cae50f36 0x3fd63e5874e9fe7) (w 0x2dac56b8c0115c5 0x17dc572879b129e 0x2b643248faa9fef 0x3fe600f8a6c9f57)) (q (w 0x29da7fdc32d1265 0x1d543ab8a751f32 0x304e1e88c13003e 0xf4460986811fe5) (w 0x3bfe7ec8efe9827 0x1582706c0111c19 0x2b427ccc4b30a12 0x3fce56c8fd98dee))) (q (q (w 0x2a327fec01f14f1 0x2f0a7ffc9451d26 0x1f43124fe99fd2 0x2b3c35d8f04a003) (w 0x3c1656b8ae3153e 0x3ff2794cf291489 0x18044c75003865a 0x401653a8a7114ee)) (q (w 0x33045728fcb1fc5 0x3bb67768a389f97 0x401e22c83d11dfd 0x17dc77f50098bee) (w 0x1d848044eff88b2 0x7847dc500987ea 0x1dac05888aaa017 0x11c423980650ebe)))) (q (q (q (w 0x18944cb853b0a5e 0x2a1a239c5f708b2 0x2b82806ca891c12 0xda2807cadb0d6e) (w 0x404653c8a4b05b6 0xc32809c28d1895 0x3f7c51850159eca 0x29427efca7915ca)) (q (w 0x31a280bca3700de 0xa9c35450199eca 0x2b8c7f68acea037 0x444734fed95ca) (w 0x407e1d7830ca03b 0x4c2810c6710e3d 0x3fba811c14d02fa 0x409647e8b6b0f02))) (q (q (w 0x6481187af0b95 0x2fde6608bf6a04f 0x408c2e55029933e 0xbc816c0192057) (w 0x379c572502f8792 0x18dc3a7899f0f02 0x6142fb83d10c4a 0x2b8c14c82a700fa)) (q (w 0x3fbc5ec8ad08c6f 0x3f74660902915be 0x18dc34186890cfe 0x3eaa31bc5f707a2) (w 0x185c341867f2052 0x61431b80151fee 0xf4422c9027205e 0x11ec0178feb0792))))) (q (q (q (q (w 0x312c55746378a1e 0x379e4818b6317b3 0x3eae2e881852001 0x4427eec2d11fe9) (w 0xc24212802b0636 0x3f746098791065a 0x1014204853b16ca 0x244400c8fab002a)) (q (w 0x6142fb85dd0ba2 0x1d8420444258f5e 0x1094609c62500fa 0x17442e581850f5e) (w 0x12dc25c90230c6e 0x3fac017847b0032 0x109628784590792 0x18de5718e8715b9))) (q (q (w 0x1d743a78fab9982 0xa9c14c87a70ec6 0x109425985d708b2 0x5f427785ca8f4f) (w 0x448154fef80f6 0xffa7facfef09de 0x1c4c05850018eca 0x267c81250238f7e)) (q (w 0x18dc3b18cc0a04b 0x3fd43ae90012046 0x116423b84b30f4e 0x3fbc7a685d70a1e) (w 0x114c81547a7884a 0x1e9e3d787a70032 0x3f2a3d7c07d0811 0xfa43ec874f0ece)))) (q (q (q (w 0x3fd614c82a707a2 0xf4431b867b1f75 0x2eb60e48baca003 0x172c00f81312032) (w 0x330433d8681200a 0x2b947fa84012002 0x2992200c07907a2 0x172c09889351faa)) (q (w 0x1a2433f87610ee6 0x116423b84010d06 0x143c2ec87a70bae 0x1f47cc84ef00f2) (w 0x2c2200c4250b9a 0x2fdc4f84fd58fa2 0x10027fac99f13e3 0x100603e84ef205a))) (q (q (w 0x2b5c5718beb134d 0x1b9c3cc895111fe 0xb3c1868ffc934f 0x269c3a7827104e6) (w 0x2fec8168476934f 0x1f644d350018a1e 0x39d24d3cae507a2 0x1022811c50f1eca)) (q (w 0x3ff481190279fde 0x3d342c48687134e 0x11642eb85cd0802 0x109480084b30f4e) (w 0x408e7f78404934f 0x3d9481390030611 0x4014340801f2046 0x2b9480089a71f96)))))) (q (q (q (q (q (w 0x16242e683d108b2 0x143c21287a70bae 0x3a1453d44018802 0xc224d3c01f14ea) (w 0x273c1a28e859eca 0x4004344867f134e 0x173428784590802 0x1e9c21285d70b12)) (q (w 0x269e1538f7a8803 0x26c24e7c4050fb2 0x24f447f8b4f0f36 0x267c7d087811286) (w 0x10942eb90069ef7 0x304c20085f70f4e 0x17343d38401030a 0x3f842044401884a))) (q (q (w 0xff41fd8e0c884b 0xff6055807287f7 0xffc77587a782fa 0x304e3ae83fb1fc2) (w 0x372460987bf0161 0x11e42c48f4d1a76 0x143c254870915da 0x304e20090010966)) (q (w 0x444488ee30039 0x34ec6e48ee391de 0xffc77583fc9f43 0x372479b8fe10b92) (w 0xe3c1c48a3a87fb 0x3d343d683fc9dd7 0x372480e43fd8eca 0x4c80e47ad9a76)))) (q (q (q (w 0x3b8a79bc7ad0e32 0x19fc7d087190026 0xff41f783ed1e6e 0x143c25484591826) (w 0x3d342eb85890966 0x1004800902f08e2 0x1e9e0c087a687fb 0x23420f8309003d)) (q (w 0x273c1f480b10846 0x107e69d8dc90f4e 0x91c18c81df1ff9 0x7a18cc9cf0f4e) (w 0xfac04680131ff6 0x107c386870b0632 0x1a0c33d86870ed2 0xc667a685d70b9a))) (q (q (w 0x4a20fcfe10f59 0x1aba211c2471a92 0x43c67b843f04da 0x172c16683351dca) (w 0x4469f84e90d1a 0xa9c202842311ce 0x372220fc7d7083e 0x1ec03c87a72042)) (q (w 0x1e9c3b0841e8f4f 0x2b3c3238636883f 0x3d343d384248f5b 0x11c41fe8319083e) (w 0x17642c485d71e9a 0x12e4259902f0b9a 0x143c2549001096e 0x24b400a43198802))))) (q (q (q (q (w 0xffa1fec02f0036 0x1ec430e80b107f6 0x18921fdc1850f56 0x108c34183fb125a) (w 0x1ec449b43fb830a 0x40641108fd687ff 0x39541348311062e 0x34fc29d86ad0156)) (q (w 0x18942048405132e 0x12e425983fb07fe 0x17342e3850f08ee 0x3d3421185d70b12) (w 0x171480d818507fa 0x52188c4010632 0xc4457683fb8a76 0xc640c285c52036))) (q (q (w 0xcc418543118802 0xff63e08f248633 0xc2a1ffcce719ad 0x1ec3d74401865e) (w 0x55c0ac830c880b 0x2d3c3cc8ae4883f 0x1e145714425927a 0xa32212c4250f4f)) (q (w 0x159c625864f05b6 0x29e456b8acf1496 0xcc401547ab955e 0x28fa3d7c30d060e) (w 0x1ec65368ab300de 0x28623e0c5d300c9 0x2acc5278a911da6 0x7c53e49379592)))) (q (q (q (w 0x29e46418a4a939f 0x1aa429d871e9827 0x6040ae4cd78b8a 0x34fe1ba85ca99cf) (w 0x1c7a6a4c0770e3d 0x92435586af09d2 0xfd45314ee39fc2 0x187438c8d3a9e4b)) (q (w 0x34ee79283108e33 0x239a79bc12f11cd 0x92421186ab1cba 0x1da41e883f31f76) (w 0xc4422c87d9134e 0xbc7a685d70b9a 0x11dc33d84b31a76 0x11dc33d8faf0a1e))) (q (q (w 0x3e8669d83110a1e 0x3f2e03e8f99134d 0x3dee5728fa71ef5 0x3dec12486710d55) (w 0x3e841e884590d1a 0x3d3469d85cd0bae 0x3fba7bdc311005e 0x36bc31b4fa1830a)) (q (w 0x3fbe34384768c6f 0x321e5708c8715cd 0x3d341e88ee31f75 0x116423b86810bae) (w 0x143c7bd8fef0622 0x14f269dc02f1a76 0xfe400a861d0e26 0xf447fb4f7b87ee))))))) (q (q (q (q (q (q (w 0x2bb438580149fef 0x3dec0c28ff71fc2 0x34ec22984511fd6 0x14f400a4ff78622) (w 0x9f44d387371ff7 0x2c1c7dd50018e72 0x11647fb85cb06ea 0x11447f58f7b07a2)) (q (w 0x19ec1888d3b08a6 0x28527fbc50f08f6 0x2a345628a4b19d2 0x17dc0158309155e) (w 0xc4c18d853d0222 0x6bc00a87910e66 0x3f94203801907e6 0x3e845f183b31ef6))) (q (q (w 0x3fac69d845108a6 0x143c23d84b9096e 0xc4448885dd0ba2 0x3fdc4888d391fee) (w 0x3dee69d84530622 0x3f963ec8fcb080d 0x172c1ba8bad04f9 0xe9c1688ae51dfe)) (q (w 0x3c941e887671fca 0x114c2e68f4d1f42 0x3dec2eb83111a76 0xdd41b98f2c975b) (w 0x402457285cb1752 0x3e8479283d11fca 0xc4422985cd0bae 0x2eb434882cf08b2)))) (q (q (q (w 0x3dec7a68d3b08e2 0xc447928bad1f5e 0xc447bd8f4d1a72 0x196a5d4cd3b08a6) (w 0x2b525d6c99f1bce 0x24843948adf1802 0x196c58c88fd128a 0x2b5c60a8adc9dff)) (q (w 0x3c9622c8c159bce 0x6141fd4f2d9752 0x3f8457683750b96 0x18da1fdc4530d5e) (w 0x11645d48f2d0bae 0x18de1888d3b07f6 0x40025d4c3f11b95 0xdd41b9827d0e8a))) (q (q (w 0xa6413e43738b96 0x1a0c23b4375853e 0x372e5fb8a649a77 0x253c7f18bf715cd) (w 0x33044cf83d1204a 0x2fdc1fa8dca97ef 0x17342eb867f133e 0xc4422c847908ee)) (q (w 0xfd628786371a76 0x191c32d8d231181 0x159400e8e570d86 0x1cb40ae88ef1236) (w 0x6bc21188910022 0xfdc1f383f90e32 0x1a2433f8ee307a2 0x175c7a684b90966))))) (q (q (q (q (w 0x11dc2e685d90b12 0xc4422c84a908f2 0xfd428786371a76 0x172c5d48fe6803b) (w 0x2444032812702b2 0x1dac3c843f587a2 0x267c6e543f78766 0x108e30b853c87f3)) (q (w 0xfd43b083f707f1 0x1a0c33f801b0eba 0x18dc287845908f6 0xc4400e83fb08a6) (w 0xfe63b58fca87eb 0x6c00c847306e5 0xfe420385d70bb2 0x114c228875d0b9a))) (q (q (w 0x743b083fb1f42 0xfd47a683110c6e 0x7941a2830886e7 0xfe420383a706e6) (w 0x3e8400d86850eba 0x3d342c485cd07f6 0x18dc00e83f50ec2 0x1d7c4f843738622)) (q (w 0x11c41b9899f0eba 0x11641fa85cd0bae 0xc4400e83fb0c6e 0x2b3437b8ad4803b) (w 0x1bb43758aca8623 0x300466943118622 0x1e943a743738f0a 0xfe6287847687eb)))) (q (q (q (w 0x1c7458c8fff14f1 0x2b8c22c8ad70d76 0x173401743fb8ec6 0x3ad467b843a88e7) (w 0x4409846379eca 0x10f472b83588e33 0x2a431b871902e6 0x13bc2ec85890b96)) (q (w 0x11d438a87130e6e 0x1a1c25c8ed70f66 0xb2c3a743598f7e 0x1efc1ac8cc30e2a) (w 0x11cc3b2801d07f6 0xba1acc3f90966 0xd661ac83fb8bae 0x2a2225cc1d51499))) (q (q (w 0x3eea277ca7507aa 0x18de53c8a8d07aa 0x1cb653d83d5151d 0x1e9622c863715c9) (w 0x27c61fc867b06b2 0x2b5652f8d511345 0x3d9419685890611 0xfe476b84751ffa)) (q (w 0x26c45778c009753 0x43a4d8cadb15ce 0x2fde08989351b8a 0x1a1c2398ba914c5) (w 0x27c61ac89f107f2 0x2ea653187670d21 0x2b945d4867d1e09 0x16241854ba988b2)))))) (q (q (q (q (q (w 0x265c073831f0382 0x7a073cffd126a 0x24d653c8637065a 0x24d4073820d1ff9) (w 0x1164017847515ca 0x2ea433d868714c6 0x11cc4f88359003a 0x13bc5ca40e787f6)) (q (w 0x331451b420d9582 0x1a4438386a886b3 0x30b4542493597f6 0x25743a749979522) (w 0x1c2c00988e693e3 0x1f644f8870d1cba 0x27c63ec89f09753 0x2aa691c2470d5d))) (q (q (w 0x1cc09585cb0306 0xc54102412b9a46 0xc560ef81c70616 0x24cc07280df06b5) (w 0x3ff418a80730156 0x27c409585c90d4e 0x12cc33d8ba900f2 0x3d3423984771fde)) (q (w 0x39c287802f0b12 0xe3c1b640e59ada 0x1aac13590148257 0x143c0178f4d0b12) (w 0x10dc1a18e4a862b 0x7418a87330876 0x3d34168847301ce 0xc562878f65005e)))) (q (q (q (w 0x1cc80c826b0d55 0x1da21adcffd1b92 0xd6c3998437065a 0x19ec7fe8f65062a) (w 0x11cc23b8fef05a2 0x394287802f1e9a 0xfec073801d1ada 0x39471a868c81cb)) (q (w 0x11dc3408faa81cf 0xf1c55443158a1e 0xf1c530435b955a 0x2ea60f0830693e3) (w 0x39422c831501cd 0xc565778ec281cf 0x19c4355826d1ca5 0x3d343b1868d1fbe))) (q (q (w 0x394346802f0b12 0x1a041fc40e781ce 0x29dc6418a489a47 0x348c22c87ac9b8b) (w 0x6ba072c0e501ce 0x39e72b810f069a 0x22440098e151ef1 0x111464348ef91de)) (q (w 0x23be00888ee888b 0x321e52e86ed14c1 0x348e35482a10d5d 0x29821adc35b1561) (w 0x1d9c5728a5f131e 0x29401d47638ec6 0x3961fd80e4814b 0x33da425c84b03b1))))) (q (q (q (q (w 0x372e21b843b069a 0x39324f3cd7713cd 0x300c549415582aa 0x24fc52e4e159552) (w 0x300c52e493f94aa 0x36645794e4d94aa 0x296c2a4893e9ca7 0xa2c11f493f94aa)) (q (w 0xc1a11fc36d06d2 0x2f0c7bc436d865e 0x2a2a48dc91b011a 0x13a46fb4dd19ba2) (w 0xb0e161827c9bef 0x325c72bcc2d14e1 0x321c3cb4997932e 0x3cb62b38ab2990f))) (q (q (w 0x2a1a7bccfa715c9 0x291a7bdca7307aa 0x29227d0ca7500de 0x3dea7d7ca7700de) (w 0x13be3cd84ef0dee 0x28423a2c7450879 0x2b045448a2d13a6 0x1e5a4e9ca7515b2)) (q (w 0x2a2a6e8cbc31ba2 0x334c35b8a7716de 0x29a2669c7850f02 0x1e147758a3917fa) (w 0x2dbc5ea8c969f97 0x1c163828b6e9fc3 0xc34183834b0055 0x28fc3618e269fcb)))) (q (q (q (w 0x32da713ca251502 0x24c45224fe78ace 0x3927f7ca2b150e 0x1dcc1854ff78eba) (w 0x250c47f8ad49fff 0x400e80b8a66a003 0x23fc3fc871d13a5 0x274e532895112ae)) (q (w 0x1dcc7ff82770611 0xbc2c48f4d200b 0x3fdc2398fd701ca 0x23ba7fbc0e50d12) (w 0x1de03a807700e6 0x3eca1fccff707f1 0x265c10689c30dee 0x1f4311420d93a6))) (q (q (w 0x274e00f8a508c47 0x3941fc850f1a75 0x29a43758f8287f3 0x3e847d78a1f1472) (w 0x1d7c1fc4ff7803e 0x1c7a072c3fb01ca 0x4a1fcc6a91a46 0x30c438e424b8496)) (q (w 0xc3408283069863 0x401e12288e6820b 0x407a804c3a51d69 0xdfa680c3af1a02) (w 0x244c34f5015849e 0x12e625c8a32a02f 0x346a10bc2170551 0x2dd2592c6b7164a)))))))) (q (q (q (q (q (q (q (w 0x2b8a5bacc430dd6 0x1e5a621cad71862 0x159c4fd4d1b8622 0x406e1c08c42a033) (w 0x407656d8c3115cd 0x297a782cf0515c9 0x408e3cb90218dee 0x2efa813c6b516e9)) (q (w 0x406c1bb502998ba 0x14bc29d874ea057 0x40be1208376a05b 0xdda818c26906ed) (w 0x85c13e5033852a 0x159c60142178482 0x3f666188fd8a06b 0x1bdc5688399150d))) (q (q (w 0x90416150379e52 0x2b744ac89a28587 0xb141fa495995ae 0x2b7435a895887eb) (w 0x754512495995ae 0x13bc3cb5039947e 0x10d419a8a6289df 0x292a81dc69105a6)) (q (w 0x1aec19689a31272 0x2b8c56b8a3114c6 0xc8481d867d14f2 0xe2454849399c22) (w 0x407653e8ae7203a 0x3c123d2ce350f49 0x3d541bb503b88b2 0x233c5e48e4ca07b)))) (q (q (q (w 0x1bdc7598bc0a07f 0x2b645508ad10e5a 0x297c81b8fd88e5b 0x29947df89510f2e) (w 0x30c66188a749fb3 0x1cb47df895109dd 0xb0c03244efa03a 0x38ac50842c39eaa)) (q (w 0x2a6c5168a471556 0xddc14a84368e5b 0x28b64f88a649423 0x28461d283451421) (w 0x23fc4cf8cc10cb5 0x1164715cd1b12a2 0x40de3b0875f14ce 0x794347846f0585))) (q (q (w 0x186c00a42c38036 0xac49950418c2e 0x171c73480e4a087 0x39a2822c50f003a) (w 0x1e5c57250478b8e 0x2b8c7e5893d169e 0x2a7c4c18acea093 0x260e57289c312a2)) (q (w 0x24d421d90490802 0x17dc00e89930e0e 0x16240bc8aed0dce 0x9a4136824908e2) (w 0x175c5838f4d04d6 0x348c6fb80150c3e 0xfe249ad0450b8a 0x187c57689350ce2))))) (q (q (q (q (w 0x17146918df7002a 0x234c5ec4671a08a 0x17dc572879712a2 0x264c3c8461f8c3e) (w 0x54338861e926b 0x2bb46fb8d230dce 0x187e82285c508b2 0x171c287801d1cd1)) (q (w 0x24e475a8d0a8ce3 0x1e9433e8ffd1eca 0x19f623884592076 0x2b8c53c838f1885) (w 0x1c541fa47a59496 0x19f430e8cc31f32 0x3d342ec850f003a 0x175c33890450b9a))) (q (q (w 0x17dc3b143f58c3e 0x116423883f50d16 0x3e921fac61f208a 0x2b8c23d8de70cf6) (w 0x143c1fa861f08b2 0xfd430f8459195a 0x27940e487ae8ce3 0x2abc3d58fe714c6)) (q (w 0x11ec33d8cc112c6 0x143c00e801908b2 0xfd430f90450b8e 0x19c633885dd1222) (w 0x3c9233ec18f15e5 0xfd61fa86710c3e 0x265c5358ea114e5 0x10ec7ff89cf003e)))) (q (q (q (w 0x9b4135862502f2 0x264c37387370492 0x745768b071bee 0x34ec33c85c50bee) (w 0x17347a685890d0a 0xfd4287868308f6 0x3f341c08c308c3f 0x79400f82d104fa)) (q (w 0x39a412a900509de 0x7422c86230c3e 0x1a1433c85c70bee 0x3d342c48d3b0036) (w 0x1a0c23d85cd0bae 0xfd43ae83f50a1e 0x187e4b180e489df 0x348c33f8e2b1361))) (q (q (w 0x11cc2e6904108f6 0x17142fb850f08b2 0x392338c4ef07ea 0x171457686ad0492) (w 0x171c00e861e8b8b 0x266c2e288aa8c3f 0x11c427785f708b2 0x17163388f4d0c3e)) (q (w 0x187e21d87770869 0x17161fa875f0b89 0x11ec33f8cd7206d 0x143c33886230b8a) (w 0x171627783f50bee 0x273a338c7c7161d 0x1dac00547639fee 0x258c33888ab8ec6)))))) (q (q (q (q (q (w 0x11ec344867f19ae 0x24442e885d70c46 0x171c287801d0b8a 0xfd43ae84ef07ea) (w 0xdee7aa837a87eb 0x11ea277c50f08f5 0x3d5413e45c58d06 0x17244b145c785a2)) (q (w 0x171a33fcf4d0d5e 0x3d541248cfb03ca 0xddc097900683cb 0x740728f5506f2) (w 0x372a2e3cf4d0a1e 0xb44583899304da 0x11c42e586911e0a 0x7422c85c708a6))) (q (q (w 0x175c2e68f4d07ea 0x3d34124867e8b8f 0x239c122902a8cff 0x39433f8963025e) (w 0x175c7a6801d08b2 0x266e7bc90489273 0x266c2008f791305 0x2c1c69c86e704d6)) (q (w 0x1a44782845315da 0x11642e3893908e2 0x175c2e68f4d0b12 0x171e1208ffa8803) (w 0x11c4072867f1f55 0x7422c84010d16 0x172473444018bae 0x14f24c1cf4d1a72)))) (q (q (q (w 0x1c4e38987b30e82 0x5438a901b042d 0x175c22c8d39025a 0x11c434882cf0b96) (w 0x24e422987131e9a 0xfd4200850f0952 0x1c245764713803a 0x1d0622c87a48e2b)) (q (w 0x1d040f0901b0619 0x11c434887130e2a 0x3d342c484591272 0x3eaa200c4010bae) (w 0x1a2c23880e51306 0x143c00e84590802 0x2f544cb44018bae 0xc347e689cf1f96))) (q (q (w 0x9ac00a81730c3e 0x1b9c385873704da 0x2bb45838d231a72 0x175c7a68589003a) (w 0x143c3428d3b0b9a 0x1a0c5fd83f50b96 0xd4467b461f8802 0xb447aa843b086e)) (q (w 0x300456047138fa2 0x3efc7ec89430c02 0x1c4c6808a6714ca 0x1d8410647138ec2) (w 0x1c840858fd5203a 0x1ec03c81731f32 0x187c3898ee50262 0x161c00e84590b96))))) (q (q (q (q (w 0x175c7a685890bb2 0x1a140448bfb0b9a 0x143c69d80190d06 0xaa2106c40107ea) (w 0x3ed41bb820104e6 0x14f468d824511de 0x1724096894f00ee 0x40942598471025e)) (q (w 0x33047fa89631362 0x7422c867f0be2 0x173410685d71e9a 0x8061fa850f0952) (w 0x4c403d83f91fe9 0x6422984710b96 0x176422c820101ca 0xfd42e6820d0bae))) (q (q (w 0x108a072c4010eba 0x2ff454442018aae 0xebc7f2420d948e 0x2a9c2a48a928803) (w 0x12ce4f281048847 0x34230fc40314cd 0x292a068c7710ed6 0x310c33fca8d0732)) (q (w 0x379c7d2471395c6 0x19469c845915c6 0xf241fa8ed70ba6 0x18da38ac50f01ca) (w 0x33045d689b10faa 0x18dc4c983f88c6f 0x4c403d81730c8a 0x12dc7f584590e2a)))) (q (q (q (w 0xf242e5801908f6 0x11e41fa8ed70ba6 0x1eb231bc50f01ca 0x4c40b986450f7a) (w 0x172c2e986370e2a 0xf241fa84591dae 0x6423d84b71fd6 0x18de072850f08f2)) (q (w 0x7ac15482ab1dfd 0xc4447589090cda 0x267c66089b1204a 0x284416147158be2) (w 0x5412087150fa6 0x19469c85f10a7a 0x3b5c2e585d3025a 0x12a41fa801d08b2))) (q (q (w 0x171423c8feb0792 0x143c23d86370d12 0x40041b942c381ca 0x1ddc3e9831f14ca) (w 0x5cc1fc82030c8a 0x3b94098807b00f2 0x116476b85cb0ba6 0x3fac1e483f5003a)) (q (w 0x11e400d8019096e 0x11ec31b86890b8a 0x1d7416180e50a1e 0x171c1bb42c38c6e) (w 0x315c52543738e66 0x379c25bcacf1462 0x741b987908b8f 0x24441d98feb0952))))))) (q (q (q (q (q (q (w 0xfd416185cb025a 0x3941e4850f08f2 0x54160821686e7 0xdcc34685f10a7a) (w 0x741d98d39025a 0x172c4888feb0952 0x143c23c83f50586 0x1ce200ec0e50792)) (q (w 0x1eac00589e51912 0x116466082551bce 0x24d210bc4790036 0x244410b8b0704da) (w 0x177400e813100f2 0xfd416185cb0032 0x3941e4850f08f2 0x85c1fc8c14842f))) (q (q (w 0x116400e813100f6 0xb0c2e585dd0032 0xf24287847907ea 0x2c2e3401d81ca) (w 0x11ec22c87b70d0e 0x2c1c13687a2842f 0x7410b8c1515da 0x11e4161891108b2)) (q (w 0x244200ec0e50a1e 0x85e00e82c307ee 0x4c403d83f91155 0x17442ee8019042e) (w 0x1a242e283c90b96 0x394287847b08f2 0xb0c00e867107ea 0x38d400ec01d0eba)))) (q (q (q (w 0x5409685ca81cb 0x743af80e4842f 0x9561a2893281cb 0xb0e5678c3315ad) (w 0xf3a1b9c12f15f5 0xa7c12943f584ee 0x3ba21fbc37906fa 0x1bdc64644a980c6)) (q (w 0x171e38188108b8b 0x35ca2f8c5cf0f81 0x14142fa46378e1a 0x172c7a685f102b2) (w 0x1c56097896306f2 0x1c7a39ccbd70f31 0x71c27486ab054a 0xfe23a0ce6b049e))) (q (q (w 0x13ac22b86a90a72 0x1e966898bfc8f47 0x300c3d5c56714ad 0x1ece1d38f6a8f5b) (w 0x33923dbcf551ef9 0x18543d047bd87a2 0x129427d854e8f83 0x8b4654454f8946)) (q (w 0x22244a883670f32 0x1fbc466854e9157 0x23ae58388e68a9f 0x14944918c5d1865) (w 0x1944335451b8a36 0x24e6070803a926b 0x254a4c1c5a115d1 0x2dac6004993922e))))) (q (q (q (q (w 0x26c61f083769337 0x1a7435286bf1299 0x1640c800509b2 0x1f5440cc1a917bd) (w 0x227c42f800495d3 0x23f45b58ea6800b 0x2c3e290888c95db 0x196a31ac1930c69)) (q (w 0x35f25d6c46b0d9a 0x9ac7604bd99d32 0x1164631801c97f7 0xdc01a866e803b) (w 0x305612480649803 0x1f542f886d70161 0x1c0c67540b18abe 0x2eb44034c3183e2))) (q (q (w 0xddc0938c149887 0x315e1d78c1586f2 0x3d6c3a782950d59 0x32267aa8d0e98c7) (w 0x3602661c8c70a99 0x34b41da4ce59a06 0x13f432d43b5982a 0x2044463854d08d6)) (q (w 0x342e317862d02c6 0x1aaa2b2c0110ac9 0xf4460a4d0f8492 0x34ee7aa8c149a27) (w 0xdf447385c91cd5 0x17c41248b071d1e 0x118c41d4d73875e 0xb8426e87e313d2)))) (q (q (q (w 0x2bcc494889f05c6 0x23fc5d686150ace 0x250c49e85290e06 0x26142d987851fc2) (w 0x1a4c32389f3137a 0x2d7a41dca790712 0x20ea6bece2315de 0x2fd45d6483b9ae6)) (q (w 0x4dc2fa4dcb8d9a 0x26143818af3100e 0x315c65089f3137a 0x2abc41d8f789943) (w 0x39ac79b483b95c6 0x20ec2e78f789bcf 0x35ce2e78d729077 0x1534715c18f0c61))) (q (q (w 0xfc47064ea195e6 0x3a8428a8a6307e6 0x3a6402e8807119a 0x31745b588f71862) (w 0x1e6c4a8894f12aa 0x27cc4de898507a2 0x318e3ec8c629d4f 0x253c0968b6b1901)) (q (w 0x1c2c38687971c1a 0x13942ad8c630dce 0x372c7538c5700c6 0x126c3918d73158a) (w 0x2b8c5468d7d0c8e 0x1c1453c4c639462 0x2b8c546883b18c6 0x3094531483b955e)))))) (q (q (q (q (q (w 0x1c2c3868e0d0342 0x1f542f880b105a2 0x3832631c5cf1eca 0x37e4640c3e307ca) (w 0x9346fc80149ae7 0xddc2728de7025a 0xe946b98c5715f6 0x388c3678bf49d4f)) (q (w 0x20ec6318f7897eb 0x342a760cacf0d22 0x250c4a388ff11ee 0x1e5c3cd870319ca) (w 0x372c4f989bd130a 0xabc5d78647158a 0x27cc4c2849b0e46 0x29e47608ac517ea))) (q (q (w 0x2abc41d8c631d4e 0x2b8c5678a310d22 0x318e2e68f789077 0x260c685cc551429) (w 0x2a32753c5cd158a 0x255447b8ea71ae6 0x315c1e88c630f36 0x80c18f4d738baa)) (q (w 0x6b40ba8fd100f2 0xcb46a98e110612 0x3d943cd83d114c6 0x28545628fe9151a) (w 0x30fa708ca3115c6 0x19aa61fcaf30a9a 0x30fa753c7010916 0x30fe02e8807119a)))) (q (q (q (w 0x30c46818ea71d16 0x31745b588f71c46 0x25444a7895511fe 0x35cc53c8c631c22) (w 0x260c2e68a15158a 0x126c391883b0baa 0x27cc4de89850d22 0x39456786471462)) (q (w 0xf5c5ec483b95c6 0xb7c05d8e529307 0x211c1808c3108c6 0x36f443c8c5d1082) (w 0x1e9a6b9c1d50c8e 0x35cc3d3cbad15de 0x35ec30986150ace 0x26f44c28a8d0cfe))) (q (q (w 0x292c571864713e6 0x32040f24d73955e 0xe3c08f842483cb 0x1b9c38581e514f2) (w 0x173c6b980b10be2 0x3de45258ae31462 0x118c16f8b048163 0x210437988470602)) (q (w 0x1e9c3238dbd10f2 0x27cc4de89850ace 0x35f45578ae30c8e 0x2b3c546867f1af6) (w 0x28c452581d515c6 0x3d54689879a83cb 0x349c5d943018b9e 0x211c5b584b705be))))) (q (q (q (q (w 0x25444a788ff0de6 0x191c4f989bd130a 0x29e2212ca4b159e 0x47e3cd8301023e) (w 0x23fc7118bad0849 0x28c42b3811f12a2 0x2abc5258ae30c8e 0x1a4456780b103ca)) (q (w 0x58c318411f9076 0xc06579854d03cb 0x1744038703119a 0x25446938baf0f2e) (w 0x27a2212c8f51286 0x3774379879b02d6 0x159c15781990b1a 0x234c5e68c5d1862))) (q (q (w 0x2b146e58bf5084a 0x1c8c55780b1023e 0x26f44c286910936 0x2b3c3238a3113e6) (w 0x2c641d8a4b15c6 0x13a43858d3f0d59 0x47e1f983f11c1a 0x10966ab8f7f11cd)) (q (w 0x4b425bc9631e99 0x1c2c3868e0d0f4f 0x2c1608f8715084a 0x40b435682691eb5) (w 0x1f64274870b0aaa 0x18940c287a689d3 0x1734582862309d2 0x2a345bd8a6314f2)))) (q (q (q (w 0x28c452580b118c6 0x298a274c6911076 0x17547aa8c1507c2 0x7a274c4e90162) (w 0x2c42748a790b9a 0x1457940b19076 0x244c4e38f9719c6 0x25444a78c5d108e)) (q (w 0x26f47dd8e0908d6 0x2b5c37b864713e6 0x23fc6214005959e 0x1a7c7a88915073a) (w 0x99c48444e98d76 0x13a411e8ce30376 0x141eb8af310be 0x261430986150ace))) (q (q (w 0x35f432389f3137a 0x2b3c56b86f715c6 0x2bda002c5b306ba 0x29e40028c6715de) (w 0x1aec56786f71e1a 0x37ba002cae315ae 0xb0c7cb8e090a4a 0x27cc4de8909129e)) (q (w 0xd744cd8ad7159e 0x2b3c5188ad70c8e 0x2c3c48a8b2884cf 0xb8c3fd884708d6) (w 0x5bc44f89e909d3 0x338c704838b1bae 0x24244a782c31f2e 0x191c2d9832d15da))))))))) (q (q (q (q (q (q (q (q (w 0x2b5c53186bb0dee 0x26144de89f3159e 0x292c18a8c6682df 0x2a341338a7902de) (w 0x1aec5188acf000a 0x165578ae315ae 0x2b5c0b7c6f718e9 0x17347d34267959e)) (q (w 0x16133800504ce 0x3de2058cae30162 0x47c1da43158ba2 0x47e05885db14c6) (w 0x6141f88df91c19 0x176c08f8a63076a 0x9ac475411f8162 0xcc418483070182))) (q (q (w 0x1ccc6e48a631a16 0x1e4447b8ac51222 0x292c4aa85d113ca 0x47c53c8b7b1786) (w 0xc542ed8a31151a 0x47e0588be30162 0xe2e0588c231ef1 0x14641dac8c91d41)) (q (w 0x14964d6862d100e 0x26f44c2891104ae 0x2a346118ac513e6 0x2abc60e849b0e46) (w 0x24441688f8e8e67 0x23dc16187330f96 0x255453188ff18ba 0x1fcc3cb81f112a2)))) (q (q (q (w 0x2c451886910716 0x2b3c08f8ad70dee 0x2a321c5c0b10bae 0x30fc05e473397c6) (w 0x1f9c23184870b02 0x36ac41189fb05c6 0x26b440287ed1012 0x2dec0f685d1158a)) (q (w 0x27cc4de89850e46 0x23dc4a888d312a6 0x2abc37b879712aa 0x126c5578c1d0e66) (w 0x1fcc0f781f114f2 0x317416188ff1462 0x2b3c37b879712a2 0xe2c18a85d715ae))) (q (q (w 0x2c634880b1023e 0x201c62e8c3115e5 0x1e046e58bf51286 0x17c456286050c0e) (w 0x26f44c28f4d155e 0x4dc359864713e6 0x7b60b08630823f 0x23246188baf0601)) (q (w 0x201c62e8b4f11ee 0x2fd44a1893d128e 0x17c456287811b96 0x26f44c2849b155e) (w 0x4dc359864713e6 0x2b3c5188ae3023e 0x1b5c6988f4d0d22 0x2b8c00280b10e46))))) (q (q (q (q (w 0x1436f8910800b 0x78413e40058162 0x2c61d682cf0492 0x3cac032411f8be2) (w 0x7c427286ae83e3 0xc0671f80648587 0x13ac6fc8637042d 0x1c5478e8010862b)) (q (w 0x121e2728e6a8717 0x18de1a681a9087d 0x6843208e5d1fb5 0x76c123827c8e67) (w 0x115c6228d0483b7 0x1ccc015424789d6 0x1f545b38637061e 0x6c7b9427d8682))) (q (q (w 0x202c09e8df28e67 0x1e54381836f06ce 0x35940d981b519d6 0x3e8a3d3c7590ada) (w 0xeb45d4483b83c2 0x2dbc13e8a8c91d7 0x379c2e5427d98b2 0x18143038ca109ca)) (q (w 0x17dc18a811f158a 0x3a3c0ed88e6823f 0x171c3cc4b058492 0x181c6818ce5100a) (w 0x1b5c05845c78c0a 0x7240568b008163 0x2dac59b85850f0a 0x25444a788ff11a6)))) (q (q (q (w 0x372c5fc86cf023e 0x11a45718acf0c8e 0x143438a9f155e 0x47c3598bf8823f) (w 0x143438a9f159e 0x3b7208fcaaf15c6 0x250c47f88d30a82 0x2c141d38a8d17fa)) (q (w 0x26f44c28257059e 0x11a4567864713e6 0x292c0028687153e 0x2d4c76e4585862a) (w 0xa3a580c46911fa 0x1c0c5808909129e 0x1b2469388051022 0x234c76e428f8c8e))) (q (q (w 0xa3c367894311fe 0x18143038dcb17f2 0x17c2147c4690c8e 0x1b5c2f845858b0a) (w 0xa3c56285851603 0x26142fb811f1496 0x2a7c56789f3137a 0x2abc57180050d0e)) (q (w 0x17c13e8a78823f 0x1e9a13ec1e1059e 0x1e542948f6102d2 0x15ac0d981b519d6) (w 0xa3e59b857d1aca 0x234c62e88850a82 0x9f44a1893d11fe 0x26f44c282090b66)))))) (q (q (q (q (q (w 0x11a4567864713e6 0x143438a9f155e 0x3de412b82e714f2 0xa3a13ec11f15c6) (w 0x23fc4698c5d110e 0x11a43238951129e 0x3174442828e8b0b 0x250c49e88ff11a6)) (q (w 0x2fe436785850b8e 0xa3e23486471b96 0xa3c562827d0be1 0x2abc08f8a7905ce) (w 0x2b3c3438a9f15c6 0x8244c289bd13e6 0x2b1458085b3000a 0x8242d982e7051e))) (q (q (w 0x2b3c4f989bd130a 0x2b8c0028687153e 0x9f608f8a79155e 0x329a147cc8314f1) (w 0x73c3f388090176 0x150459b856d0ad6 0x250c47f88d3108e 0x29e416d8647051e)) (q (w 0xa3e4c289bd13e6 0xa3c36486cf12ed 0x11a408f827d1496 0x143438a9f155e) (w 0x318c5718acf0c8e 0x9f64848bc0823f 0x1bdc5718a9f1336 0x2bb413e428f959e)))) (q (q (q (w 0x1c6c57786c884fb 0x47c1478ad68ad7 0x339208fc0050d0e 0xbcc2c0428f9c3a) (w 0x16160e7823e8adb 0x2f6421283731519 0x1e6c373870307a2 0x27cc4de89850f2e)) (q (w 0x25445e6903486e7 0x98c35983730e37 0x2dac59b8bad0cb6 0x191c241846911fa) (w 0x40d2131c687153e 0x2a7c131837391ba 0x1e6a131cae30d0e 0x27cc4de898519ca))) (q (q (w 0x2dac5d68e1d0e36 0x1a1c54f848311fa 0xdcc557864714f2 0x2abc3438a9f04c6) (w 0x120441e426395c6 0x137444e82df0fce 0x201440488bb1b56 0x2eb43648d27039e)) (q (w 0x191c47e8b6b166e 0x40d454f437388d2 0x292c1b988dd155e 0x2abc323848304c6) (w 0x27cc5678a9f15c6 0x1a1c2d98985137a 0x98e349811f000a 0x21c04084850949))))) (q (q (q (q (w 0x91e2ec82468103 0x120651c8bc31475 0x3d3238dc5cd04c5 0x109621287958dae) (w 0xf44212812f096d 0x47c3cb879b0dce 0xe04582442584c6 0x3d343c286d7059e)) (q (w 0x31745b5801d048e 0x10944a8894f11fe 0x2b8c567864704c6 0x15041474247800a) (w 0x3602212c8fd16d6 0x1514317809f0322 0x202c46e88f31056 0x1e6c6928703084a))) (q (q (w 0x121432384830f2e 0x1c0c0af8140813f 0x35542ca87850c5e 0x2f3462e8b6b11ee) (w 0x27c4a8894f12aa 0x27e2428f4d04ae 0x1c6c562824714f2 0x27cc5678a9f15c6)) (q (w 0x1a1c1318985137a 0x2a6a0afc11f000a 0x99c571416f82de 0x2a5a08fc11f02be) (w 0xb6c521415f8c02 0x17447d3424794e2 0x2c5c5574263823e 0x2b3c131811f0bae)))) (q (q (q (w 0x160028687153e 0x1e5a08fcfa7162d 0x2542131c6f71ef2 0x7841104267a052) (w 0x5c01544258682 0x21dc2bd889c896f 0xf8c21d457b91fa 0x2d74633471b9eaa)) (q (w 0x25de0568c408f4f 0x18ee165870d0c75 0x24a254dc2db11ad 0xa7c1bc4b2985b6) (w 0x160028ae496bb 0x2d9e0f181c30585 0x2fa243c6d5090d 0xf1c55840998132))) (q (q (w 0x5441844bb3955a 0x7dc7c04bd9829e 0x30561e38ac283ef 0x3fb261fcba900c9) (w 0x2b47a34c43800a 0x3240d28d36988b 0x298a1a3c5a7068e 0x2ea44884c6386da)) (q (w 0x318a640c3410776 0x176c48889e503c2 0x318e0028c430d1a 0x3cfc35785350e3d) (w 0xb0636d807f0582 0x2e3a650cce114a1 0x14fc32386ed003a 0x23fc62e89250e4e))))))) (q (q (q (q (q (q (w 0x310a00ec95112a6 0x1e446214b8f8ba2 0x33962ee8afc994f 0x310c5c787dd194e) (w 0x370c4a84d0b800a 0x3d4a69fcc971a27 0xa245894d658bb6 0x40441b380a3036e)) (q (w 0x221c5cb8b9d0892 0x25444a78c5d108e 0x29e41ea82db192e 0x191c52589bd130a) (w 0xe046b280a38dda 0x2b3c56e8a8d1a16 0x310c002868d0412 0x74131444998c6))) (q (q (w 0xc44345868d0096 0x112456b86b5159e 0x98e5c7800515ba 0xb7c59a89ad0d95) (w 0x25544fd88ff11ee 0x256468d856712a2 0x98c2d08aaf1f4e 0x2b5c35a8b8f158a)) (q (w 0x2b3c56e8a4b151a 0x1a2c22489bd13e6 0x29e2131cc63000a 0x23cc3568ccb0492) (w 0x14ac16b8e330a62 0x323423e84c10a7e 0x176c4888aaf0ace 0x2b743768ac50bae)))) (q (q (q (w 0x332c3fb44499f4e 0x11262248ace8fef 0x244416687a31609 0x1fdc53c89598756) (w 0x11242d08aaf0ace 0x2b74376804b01ca 0x310c2e88fa7159e 0x1126002868d0d16)) (q (w 0x1bb4025801d0f2d 0x1a2c2e88fa715ba 0x112435980050d1a 0x318c5258acf0c8e) (w 0x1e7a00ec2631886 0x1edc5314b0592a2 0x159c3fb8a79024e 0x2bf400e85a1155e))) (q (q (w 0x17447d384490db2 0x292c3458c4304c6 0x2b74376864718c6 0x88200ecacf000a) (w 0x7ac15588ff196a 0x346c3f98b7512a2 0xb3421b44498d6a 0x112236cc9110f16)) (q (w 0x2b7400e8ad71ef2 0x98c1a685d1159e 0x14345868d0096 0x3d4c3c8401d9886) (w 0x92474742638bb6 0xb5c29886a89627 0xe040514cb58a56 0x1f745468ca704c6))))) (q (q (q (q (w 0x318c621868d0412 0x2e3c0028add159e 0x98e2b387f68147 0x28c4ac8a791f4e) (w 0x318c5258c430d1a 0x1456e86ed0c8e 0x2e3c55780e5159e 0x2cd4365865a8147)) (q (w 0x310c2eb80a292b3 0x256632389588147 0x28e6218ce50145 0x377436587591b75) (w 0x21dc68e8b351812 0x329e19288fd16a6 0x5b402482830ff9 0x18bc5cb872910c6))) (q (q (w 0x24844a780f301ea 0x329c41688f31212 0x26f42eb8aaf0172 0x65419286ed13e6) (w 0x3aec6d58c088093 0xaec47f88d310d2 0x33f45ba89510506 0x95c30086b50fe6)) (q (w 0x175c4888049155e 0x2b3c4de89850412 0x2e3c5628ad70d6a 0x2b745258a150146) (w 0x126c3468c63003a 0x1662180050d16 0x239200ec0b30d95 0x1261248b13160e)))) (q (q (q (w 0x1bc467582830e51 0x2b92051cb1f124a 0x2dbc53840f3800a 0x3bac3c1416d950a) (w 0x2aa464a8a928577 0x29ac7e08c028d17 0x159c594468d94e6 0x26b2365ca93147a)) (q (w 0x2044ef47fd8c06 0x35b4079408193d6 0x27ae6988df8905b 0x2e3648886df1719) (w 0x5ce0b981470e31 0x3e7a38cc2cd0869 0xd047424b8f89ca 0x1b0c1c48a8a9887))) (q (q (w 0x318e3c087851dce 0xf2e586826d0795 0xdb24dac64f1369 0x30245004ca783c2) (w 0x6ba672ca57146e 0x1bc463d4147828e 0x2ec00e4c7b8562 0x3cf42e5401d8afe)) (q (w 0x34763ae882c9a17 0x359655586f71565 0x2efa6b9cf29149d 0x11a452b4dab9216) (w 0x2efc48488fd15aa 0x299c8108a5514ca 0x16b43b08dbb9982 0x347441686830b9a)))))) (q (q (q (q (q (w 0x379e2348fbc9baf 0x20b468e86831b75 0x2c5a6f7c82d0ec2 0x11a47854df38c02) (w 0x2aa454c8ad10d76 0x20b43418def1596 0x2c7c4a98e569bdf 0xd1413e4e11977e)) (q (w 0x330470886f7003e 0x20b43428d1d1bae 0x57c0b7427d8dee 0x9f4133899682df) (w 0x3474660816f0dee 0x99e41686831bae 0x2b0404fc601013d 0x29d44bf89b713da))) (q (q (w 0x375c6f7816f04ce 0x20b46ba882d0d06 0x16b44168db31a3a 0x171c70f416f905a) (w 0x21c23489a904cf 0x340c70e84a50946 0x27543808812810f 0x295a13ecc010cd6)) (q (w 0x18ba251cb53189e 0x1fb442281970c02 0x23dc4a980811a4a 0x340c4878b1f116e) (w 0x30c4242827c832f 0x349450e827d8c8e 0x9f430387ac8b8f 0x171e2e38951179a)))) (q (q (q (w 0x72c6818e1d032e 0x23f42518bc50a82 0x65e34186470d0a 0x23743d6c6010f59) (w 0x1eb20cbc197108b 0x65c3d6c943179a 0x21c01b8266832f 0x2040218d031c3a)) (q (w 0x254c5e285410396 0x2dac25188b711ee 0x24244878b1f11fa 0x1a143238a5b0d06) (w 0x15042e381ca810f 0x387447e84a3178a 0x1a143238a5b1a06 0x21c3d68a5b108a))) (q (q (w 0x1a0c52a8a5b032e 0x29ac6f98a70810f 0x1d84043419794da 0x20b434181970816) (w 0x72e6f98a80810f 0x72c133c3d517a1 0x29fc0af87048397 0x296c3d581ca8947)) (q (w 0x65c04384a30ec2 0xf2043c82d0d06 0x7245d341cb8382 0x11a41848307015a) (w 0x1eac3238a570947 0x39f40c084388b8f 0x1eb60d485a90222 0x3d943b085c714a9))))) (q (q (q (q (w 0x174c0694845868a 0x16a4088811301c2 0x1a0c34280890352 0xc9c59e49978672) (w 0x289451f90391412 0x24a447d8b36936f 0x27fc4fe82db03aa 0x256c76388b2974f)) (q (w 0xa345b84bc588d2 0x2e9c5e28a1b05b6 0x1a144db84690ace 0x1d124cbc9970c8e) (w 0x4443228e7d0302 0x2241a881a90b52 0x1d163e786830d0a 0x2f144678b711435))) (q (q (w 0x11a42b38ba71252 0x1d14323868514ae 0x320a4cbc99706b2 0x265c3658a3d127a) (w 0x20b434185cf108a 0x3d9425149978c8e 0x16a40884ba7868a 0x280c06b80690352)) (q (w 0x22cc46e895b0b26 0x2cc45d38a3906e6 0x3f044ce8a6b090a 0x25a44ec8a1f14da) (w 0x1a1404485b3132e 0x20b434185cf0d26 0x174c1e540698c8e 0x9f21b9c34b0b8e)))) (q (q (q (w 0x35f42a0813f1e0e 0x2cec5e487f91316 0x294c47e8b53169e 0x22cc45888b912ca) (w 0x100c3238a0112b6 0xdcc09fca1d090a 0x295c3d58dab0dce 0x1a452a84030c8e)) (q (w 0x5bc04386830ec2 0x1d84528882d0d0a 0x744540427d905a 0x3f2a1b9ca25147e) (w 0x1d841ac88471286 0x1a141b986470ace 0x29ac7768cc686e7 0x9f41b98a6d1f82))) (q (q (w 0x21c342864700d2 0x1a6416868302de 0x27544cc809f14b5 0x1a42e6876112ca) (w 0x1d845284069905a 0x1a64168069010f 0x1a404fc76114a9 0x2fda034c82d0d06)) (q (w 0x5be066834b0b46 0x1a413ecdb31059 0x1a6416875d1aea 0x1a41b9c5ad1059) (w 0xf2e3b089f080d3 0xf1c54e8fb1162d 0x306a2e3c7931766 0xccc5c0857f0392)))))))) (q (q (q (q (q (q (w 0x250c53388ff11a6 0x2acc79686c30f02 0x10467c48b995c2 0x12945cc8c2b0392) (w 0x22d462e89251702 0x3a4c4a1894511fe 0x2a042a486c3090a 0x12965538aad1526)) (q (w 0x2a742348f1f18c5 0x1d844f88a6692b7 0x265e7e98a7c9317 0x1d7441680691315) (w 0xf1c5334069905a 0x28963b0882c9317 0x2f1664a8ec71211 0x1a413e4bf788d2))) (q (q (w 0x2a9c3008d5480d3 0x2aa13ecc5d179a 0x2f6421c40eb81d6 0xc443748ada9837) (w 0x313e1e38a649857 0x235e55988d71431 0x3a8a372c5130dc9 0x90e016824300fe)) (q (w 0x318e56f86ed15cd 0x2b8267cc2a3040d 0x18544084d1d9f5e 0x36a46c088050f42) (w 0x23ec6188ea71b62 0x24a4484894f10fe 0x191c2b38ccb0eb6 0x2b9c25c8c6305b6)))) (q (q (q (w 0x27dc56f8ab11466 0x12e653d89891382 0x1b2a252c4a514d9 0x250c49e88ff180e) (w 0x1b2e36186470576 0x1b0c3658bf914d5 0x29b2252c4a512b6 0x2a2a365caad1c4e)) (q (w 0x29dc5178a4903a2 0x943fe8af283a3 0x28ec4e887e31692 0xb8c16d82e11436) (w 0x2f342b38847048e 0x9662e86471802 0x196c5d684630146 0x23fc47b8bb51702))) (q (q (w 0xaec4a18945128e 0x1d6e36186470d12 0x287c5348e971471 0x1b2c0e886c30eb6) (w 0xb6c76841d18d12 0x3f245178a491516 0x2a8a3adc64714ee 0xc9c50047fd992a)) (q (w 0x1a6034837290ff 0xdce5548caf15a1 0x256e3e18e4f1221 0x66404e89ad1605) (w 0x12245e6884711ee 0x32344a8895503de 0x325c30085671e72 0x27544cc86ed0806))))) (q (q (q (q (w 0x191c5338a5712ca 0x1e72201c6c70d8a 0x1e7653386ed0c02 0x296c5298a1d0806) (w 0x149c3b0840394a2 0x256c7998f310f8a 0x351a50dc82d00d2 0xae48134bb58d6a)) (q (w 0x29c453a8a690c02 0x2b02603ca7d143e 0x3142657caab0332 0xd147284d478d6a) (w 0x100a6aac95b0f8e 0x28945308d550ba2 0x20b4034895b1436 0x36ae6ea8c949437))) (q (q (w 0x29826ebc6011ab9 0x11a449f4def92b6 0x31743458a55116a 0x24fe3768ce112a2) (w 0x24fc5358dab14e1 0x1f1449fca670dda 0x38466f78f331e62 0x28944168def00d1)) (q (w 0x289450d8a5c9bdf 0x3206640893e9437 0x18cc05680411acd 0x320452e4d678332) (w 0x28946f78a1b0d12 0x286e034882d0ba2 0x286c4e7801f032d 0x2a2a0cbc0690ba2)))) (q (q (q (w 0x319c49886b30ce2 0xb6c49488fb10ea 0x29245178fc90c8e 0x20b40cb868314ee) (w 0x3db2498ca1b00d2 0x1ec2517cfb11f5a 0x3ea46494def8e46 0x3e8450f8a711c3b)) (q (w 0x389e3918f17003e 0x3cb456d82db1125 0x389c53e8a4f146a 0x38f406e81989127) (w 0x2d4c5a78bc91bba 0x11c109885510a6 0x11ac40488011052 0x3f9c67488d104ae))) (q (q (w 0xae419186011222 0x3bb45388a690dda 0x273c4b489d9143e 0x224c7988f17003e) (w 0x29ca400c6471bde 0x20064008829803e 0x273e5538dd50d15 0x57e535815f04c5)) (q (w 0x2a5a6eac6471df2 0x37544e74bf797ee 0x2a8c79687f09bab 0x33446158dd514fa) (w 0x19c43e388270d66 0x28f23f8c6470e46 0x152464c48279bae 0x2fdc413815f08d2)))))) (q (q (q (q (q (w 0x57e32386ed139e 0x23dc2c08d67094d 0x209e46988b5179a 0x29147d98b7b150d) (w 0x2f8c5398ad31456 0x286c034868f032e 0x1a3e4988acc832f 0x20a44498f310805)) (q (w 0x20b40cb86830d1e 0x65e5128a1b00d2 0x2b345568647145d 0x1a3e3f8893e8807) (w 0x1a1452e83590806 0x1a441681970d12 0x2e420cbca251436 0x1fc621f840502ee))) (q (q (w 0x65e03485d1032d 0x24444f282790f21 0x1d740cb48938bb6 0xab45564197905a) (w 0x28fc77b8a3c855b 0x11a48094931948a 0x1a42eb8196927f 0x2cec61687fc80d3)) (q (w 0x296c62088cf169e 0x4240568a5d14ae 0x172c68586e702e6 0x14145c789eb1a46) (w 0x16bc7c580610daa 0x5ce1a284a90112 0x130a3fec3b91c7d 0x27ac399855b0932)))) (q (q (q (w 0x1343fe8d310bea 0x1df476b81730b56 0x1a43b084a9068a 0x5cc3b089d282e7) (w 0x280c43f8b5a82e7 0x3f0450f8a391dda 0x16ac1ac8ff9003e 0x280a399c7610efa)) (q (w 0x3f0451c8eed16b6 0xd441ac8ff9003e 0x286e285875293a7 0x10fa512cd310bea) (w 0x2894517c15902a6 0x1a40b982d3069e 0x4c400b825482e7 0xa6c390807b1f9e))) (q (q (w 0x142c2e587490ea6 0x1ff42fa85130a0a 0x36ea098c06902e6 0x1d8409888290e66) (w 0x286a098c06902e6 0x28bc2fa41738a26 0x4c4169825582e6 0xd3c4e9413180d2)) (q (w 0x1d840988321068a 0x299c6f98a548263 0x3ecc3828a868beb 0x1cce5398ad115a6) (w 0x2acc54086010e09 0x191c49f47fd9562 0x294c15789aa927f 0x1ff4532896513aa))))) (w 0x296c4d5c73314ce 0x1c8c098876114a2 0x3f2c6e189428263 0x1ff63fe8a6c93a7)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,9372063010260581572735),(4,15089733908562725355524),(5,1153060608667066549),(6,188022998654998),(7,210015244476478),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,841824919413302203403563302918),(15,1144037462735388731),(18,2580985908952407209494678556072819389529359998378634944516),(20,106663500726409),(21,954848893111279762),(22,12080996517),(23,14228693186),(28,1139516821147672730),(29,106663500767378),(30,106663836401810),(31,109414427410578),(34,14124386225482306836784080913900290052),(35,145140366901257),(36,5152316418058539410215648904888446),(38,11275534473),(39,13423018121),(40,8855247873136459685929),(41,1342130966160039973),(46,15089778950057228369924),(50,13691617436),(51,16711680064),(52,1049465171914481850),(55,1080956278068961333),(56,14942214005766452543494),(57,106663500832914),(58,106664373272722),(59,76776087785532469634416786),(63,131954281685163),(64,180335343632401),(67,16711630906),(68,13423149193),(69,864779649745649816),(70,927843789497942074),(71,1067476271016558792),(73,188022796754963),(76,10182981076687983411221),(77,1270064574820999191),(79,16711745608),(81,1914091971288031279),(82,106663500767381),(84,12215083159),(88,8892389092256921264297),(94,10182836931263069331474),(95,10182981046451145187346),(104,616566683710492424974672396448),(105,954862087519248530),(106,954862087519273109),(110,1252017190694215698),(114,129758010237125),(115,304928894237698004548296326711805285138568),(116,100065759912082),(117,6715326496243998425235),(118,100066162565266),(121,1144050660432199899),(130,977384485380456601),(143,9150593936702369865801),(149,94905288791508336031121434),(152,348491351827690944771512503079592827453626),(156,1558297154224300058),(159,261367101140006032349410569645326965743675),(160,479133691420857509088199139048465979457540),(162,15975150601404246343700),(163,1008911880453079195),(165,1071985916682657962),(170,9445602264932790018197),(174,113261375897751),(175,4665508870057932022844347944673383),(177,210015244001311),(182,14020534407901389758560),(183,75263491403740715653734536),(184,1072084487135500449676905406486),(185,1153054011328929968),(189,9371810785588482990238),(203,8597218688323435528378),(204,1540300898059329558),(213,864788446912544936),(214,1008894837821505688),(215,1008911880453079196),(216,1008911880453062808),(223,1769969080590188548),(226,102266125508775),(229,106663836426386),(232,338961119019484355954632177843086522556519),(236,10773132750418941878306),(237,71335294173751263377039523),(241,94569275629730),(242,115465402853035463007666207),(243,98967590576290),(244,98967590600869),(246,12986944728737795006495),(248,8080592741425252499626),(249,1324083581899038754),(250,1612350796187099174),(251,58337459986447837324140680),(253,70126220762172394527023240),(256,72846562295390820097409222),(257,1035923583082487970),(258,1035927981531660455),(259,1035927981531652258),(262,14020579443897260810346),(267,67103463590368790980288686),(271,101716705083529),(281,93090424327064095132295193),(287,6369414459848786694579663816376346),(289,2676409327467780016217121454974130179030663304),(291,1008908583192756275),(293,7600900822769125843102),(296,8707921659766498492578),(298,5192920853160968390143532212879536),(301,1720444883556851791),(305,38387453497865138631827509),(307,38387195238937909195710523),(318,1042413220746180115584424509513),(326,187473309876274),(327,63140905975311754404091089074960515076),(334,2039934),(342,4868332966094153579178642782421054),(343,7768477352751632656515387906719748),(346,11363464596172608577555),(349,14020390286112150356027),(350,11216124826914795126824),(351,11216124835161333678124),(352,42208120910083054572565086587309072540),(353,71335294313368899676373162),(362,1080961229026328744),(363,1080987069898670284),(364,1121502422638174372),(370,163425616528745694349412581380),(381,12544348966809523101721),(384,918837690426106028),(392,1080992568865448047),(394,72846488553452171605598395),(396,824258248618221716),(419,8301940156211544694937),(427,614082641869839596455638401188),(428,102266796671027),(429,9298240003518248247380),(432,188022797279302),(438,846777347407683748),(441,9298194957619725910089),(442,8707723493685574607012),(445,7527140881267734954138),(453,5111716931693953180404876351537299),(458,11363487114170745593876),(465,1541621604640814286542195166150660),(471,112162871140533),(474,4371425195095786384574237888934135576293146630),(479,22951903239),(483,69827377897575),(484,14228742341),(485,1121528257134436455),(489,1540287703919845449),(495,193137991266184144307630505990),(506,9298023808193998921884),(507,8633923006041897058458),(508,76775645045663053291045066),(509,139102919368898),(510,77077323035183657678020761),(511,115154796513277444956627017),(512,616558220159672806966648078482),(513,628946083992661254183817445426),(514,1144028117624897718),(518,12986944728736788373565),(527,12148048029),(529,8265096218101628436561),(530,58337349310489194053025928),(544,188022797148227),(546,107603770026730503929839684),(548,326709956828387455570597242065455250464862),(550,210563389628466),(551,128451984265228652957433923),(559,3791242392715865111832347824879312316426928132),(562,1531270608053706825),(566,11953868503918762827842),(569,123709756580034),(571,112163609419970),(572,116561924366530),(573,116561924391109),(575,188022797180995),(576,115459500160689885913268276),(577,4685936919366223913033),(579,8892389109850718036131),(582,12027736546106405347394),(586,126457260597442),(587,126457663258823),(588,126457663250626),(591,27985420396),(592,31133455799765102011908146),(593,56826302738912110654931017),(594,326708294928348972594451570777881419161703),(596,138553499222189),(601,9335029894578506596505),(603,954852741670437013),(604,345768760341843951403535170676678965239852),(615,1932097572764778528),(628,3679793117220088994813703430062510863804751891),(631,14228717765),(641,981897982089142466),(643,130305752391836),(653,38387564223372725196677199),(654,17047150718),(657,562167573919715776909369585446283225726982),(658,32154284995056160251293003609293091215759063957508),(659,16712073328),(661,131956429430987),(662,8560262141533687939208),(672,1603350193397932105),(674,1585320401457225801),(675,1585336895406874701),(677,12396644407632502292552),(678,12396716465226540220488),(679,446469076539516715548335977590522587971590),(688,1008921229322191048),(689,1139547610761666747),(690,927837192025522216),(693,68726657818669),(694,102761830983068566870712357),(701,126034132639500296744484900),(706,52178243255081260602010120081843200026),(711,4612122919273658540085),(726,16711991398),(728,74961665934849711573115017),(730,1715923141182242890),(731,17),(737,2892123),(738,38387342839920894138794054),(739,623994323614104754402209276007),(758,138553499271380),(760,15101288620),(762,9371846809432397455445),(772,188023401308239),(783,1144019870682701883),(784,139653010940122),(785,139653010940079),(794,1585320400517603357),(795,77379554359467530467483801),(797,633898146565729629324275212449),(805,1751954682080706564),(810,7),(811,1751943139087859728),(817,23891640325),(819,486442641329111076),(824,1139547610761879745),(830,970574310128848625043851313158),(831,1116998272784769085),(837,13208904701251989389396),(838,103371644034197785479462970),(839,23204159875855155252246459964228722908811148271719),(845,229253677752355),(864,1657386792661819437),(868,208915598319661),(869,4868303249488360244021818169286740),(872,2515296122368746694291070814126084),(876,626469296813757789356646924457),(882,138554573168812),(889,231452701007907),(890,1720444884227678255),(898,572025878461554747),(905,76171477274750967472357444),(906,9298158932676165722259),(908,58337681405931763935813792),(909,77378779596215884910551200),(910,1603407919570575428),(918,579420018833505913784975048760),(921,76776087740493174691807334),(924,572025879535648830),(928,5152326321881675633140641572356259),(929,846777897163399321),(930,616566985941947328631093510297),(941,594275299009809600100319494247),(945,628946084140235195777438613672),(970,1085497818096558293),(974,5152182683657963530859952852131881),(977,628946084214071732561113546947),(978,188574633304117),(979,1535786853473886249),(981,14228570195),(982,5192913420683590391220636287705224),(983,64080005239605309669081234),(984,76775644937549720843518036),(985,1067459227311104173),(987,918840439406518426),(990,828762940978290711),(992,1720444884026376223),(1007,14351864145614343290884),(1008,3984938119419493122068),(1009,14499438098204019703812),(1010,118780098034396914232901636),(1011,14647012050793696116740),(1012,14794586003383372529668),(1013,14942159955973048942596),(1014,14794631044877875544068),(1015,15089787958356128956422),(1016,42540448075059223766066435597719175335),(1017,572015983461122086),(1018,187473309761572),(1019,38387453497865138430500917),(1020,3547457),(1021,486442641329258546),(1022,76776087659410788809711700),(1024,2832539047345600006377741694789085332696342600),(1025,3350793),(1026,14315015698961427202052),(1027,14499483139698522718212),(1028,14610163604140780027908),(1029,14794640053176776130566),(1030,14942204997467551956996),(1031,15495535255487798001684),(1032,14351918195407746891782),(1033,1582216129875072045039775274549252),(1034,14610172612439680614406),(1035,14646976031894496624658),(1036,77380144799411770624581785),(1037,72844901930781155104465056),(1038,1459212463790161989),(1039,2292152470062705267505270049783812),(1040,3252501),(1042,3350805),(1043,4784082911166060950420397572667396449527996484),(1044,76775276056711442180931686),(1046,136355080093915),(1047,3449113),(1048,2793753),(1049,1541606744221375002852857072451588),(1050,3219739),(1053,64080005230593712703373458),(1054,126034132625999394608021571),(1055,233103042428978),(1056,15532464787827211018276),(1057,8855301947122877587520),(1058,75263454609342207075197031),(1059,231453774987314),(1061,1541591888941272553707278082113540),(1063,3252519),(1067,3449129),(1068,15532644931812305838116),(1069,3547433),(1070,3186987),(1071,3219755),(1073,1720568580225638479),(1075,235302065684530),(1079,3514711),(1080,3514715),(1081,3547451),(1083,3416373),(1084,3449141),(1087,819738698890780713),(1090,3383611),(1091,3416379),(1093,3383643),(1094,12175256455500821782597),(1095,5),(1096,1035941175671111782),(1097,1153060607526084773),(1100,3984938119419493163028),(1101,3416411),(1102,229254751731762),(1103,3219787),(1104,10441334570166161858626),(1106,3219781),(1107,3252549),(1109,1039940968293618399921624801330),(1110,3252551),(1111,10441154401987918348292),(1114,3449161),(1115,3514697),(1116,628948804444636208330726940775),(1117,3187019),(1118,3318091),(1120,927837191354384408),(1121,927840490963058740),(1128,3579091735398232530973),(1129,3449173),(1131,628937618633790439944874270770),(1133,188572754493472),(1135,13171484235866900537385),(1136,1544791303614152742),(1137,900826588974825544),(1138,1144020968852832382),(1139,136352462291090),(1141,842274297536159913),(1143,628949711139081997844359790750),(1147,3514721),(1148,106664843034770),(1150,3416421),(1151,3449189),(1152,9445818463007429755055),(1155,1042415032511587050742912393269),(1157,197370860912702),(1158,14056689230934203318292),(1160,16980336812),(1161,3416427),(1163,3481963),(1164,14647124667723489001476),(1165,945862964404499410738574770270),(1166,196268530483268),(1170,3481969),(1171,954869784503271508),(1172,227055728476210),(1173,484580037162635844347011856612615077806084),(1174,1058468521871622306),(1175,1058466322244468931),(1176,8486457146990639546420),(1177,828761848514101396),(1178,1612349146650951747),(1179,5152286700545276938076911628435538),(1180,873798943896707223),(1181,1121498024120844312),(1183,463917496366866482),(1184,37782916625420250870333460),(1189,8744810636617775857818),(1190,1342104577746755623),(1196,7220805245081456353340006162628614),(1197,1139547611097424053),(1198,1071986469458288813),(1199,15121510078609214046209153087049875460),(1201,104466155413658),(1203,76169411041232688092774554),(1205,118761551593629),(1207,231454110531634),(1209,231454446207044),(1211,22818234453),(1212,126457663250629),(1214,72846340934460285912662152),(1217,517250301749753892078388006708163721084932),(1219,1531273906789720089),(1221,1144014369299767399),(1223,572019282264440900),(1224,65289853509024612403929224),(1225,3137899),(1227,9372026955617991974970),(1229,27985420395),(1231,138554573144173),(1233,195720318378052),(1235,9445818463005819003055),(1237,345768760139049573786421946013342430404667),(1238,1585320401457127453),(1239,1474612),(1240,869298094726373546),(1242,13355951675504417628234),(1243,64079710024130190369259579),(1245,14094393464879741657182),(1247,1144042956669296749),(1249,14094177265709348806750),(1251,1612358492768493606),(1253,76473450484245892672528553),(1255,4665508870057931757095135149350996),(1257,58035302341014279319887922),(1259,113261912899742),(1262,141304224751680),(1264,4612122919272249204768),(1265,2064508),(1266,139101912670389),(1267,193529079644177),(1268,255037108223340089959562477572),(1269,1085496717511090332),(1271,75264524574546076341141640),(1272,1080963974650896487),(1274,3800470677032324612118),(1277,4685954936513512489010),(1288,77380439803184168775884975),(1296,9445854489604351598745),(1298,5192920853161079106643369833922716),(1302,1135039059707551847),(1357,3136216740947617554457),(1386,1603410122419183684),(1396,8892344075503443386521),(1397,65288746528717261354745992),(1398,1878102211830980715),(1399,3121509),(1400,22885146732),(1401,14462598659850004201478),(1402,1582191371073917402547305542893572),(1403,1711436585125814325),(1404,1711436585461358645),(1405,869299194237984922),(1406,139104127639708),(1407,195724143591522),(1408,1085497818096607451),(1409,1541626551262151142884897198227460),(1410,1891581669866717246),(1411,1062978719374139562),(1412,138554371817629),(1413,959370087072440473),(1414,1071985916615409820),(1415,12175278980096028401733),(1416,3137877),(1417,8670956106328527184019),(1418,1121513417821560985),(1419,56631157760073),(1420,3481957),(1421,1603340847549161539),(1422,186926976639058),(1423,3481959),(1424,1630363545428901930),(1425,3383659),(1426,37783101322572609528234026),(1427,4612181473215237333045),(1428,1860040527677186101),(1429,1630365194897940522),(1430,2711877),(1431,1342104578082299938),(1432,572013783028457542),(1433,4650170895791675062601245092696206872808742916),(1434,195720318345252),(1435,1603335349118509092),(1436,113261375971486),(1437,3383655),(1438,562982392772861988),(1439,1153060608667033781),(1440,1153060608600088769),(1441,193524851810398),(1442,209463542431794),(1443,3137879),(1444,13209409044480025837647),(1445,1333096279584350225),(1446,195719982514212),(1447,3383679),(1448,139102516650165),(1449,3416405),(1450,4169428084751996698697),(1451,71335294308875746953150634),(1452,25692699261632521009700884),(1454,846779546028302490),(1455,208915598417965),(1456,3615944689499939045396),(1457,3514709),(1458,139101912703165),(1459,584378731015118026148848926885),(1460,14093884482799194873915),(1461,3416445),(1462,31132865413871204544430121),(1463,208915598417979),(1464,1531270607113986073),(1465,22817710085),(1466,4685981960860928294960),(1467,1139515171880214682),(1468,77380144655278989221634208),(1469,4685896368825286697001),(1470,227057674633295),(1471,126458804101314),(1472,1603350194404778020),(1473,210015244378174),(1474,4685968447310783823923),(1475,139104396091548),(1476,1607825203843858440),(1477,210015244394575),(1478,1153060609002791099),(1479,130857656082637),(1480,113262516822174),(1481,3137889),(1482,210015244525630),(1483,1612358493171146790),(1484,196819494158374),(1485,196819964190790),(1486,1612358493171146822),(1487,3121493),(1488,1715924790650994720),(1489,77380587593332631719747760),(1490,23891599365),(1491,616555801902178140853889548361),(1492,846777897163530409),(1493,4611956265194912890916),(1494,1603350193397997645),(1495,1720444883556876367),(1496,25502392433),(1497,9298239993616939147348),(1498,4685981960308353646633),(1499,6912909317),(1500,210019539738721),(1501,9187383865151929393302),(1502,208915598811196),(1503,1612349146651181129),(1504,1612349146919657545),(1505,1720444882952659003),(1506,495452589564436548),(1507,2941285),(1508,3383639),(1509,423385099720507412),(1510,3449175),(1511,210562785624134),(1512,4685936918815662743614),(1513,227057674756158),(1514,3137917),(1515,25703719020),(1516,101167217778845),(1517,76473450290568017609162921),(1518,1139516820946329748),(1519,77380144799411770624311449),(1520,68010047216050380687458440),(1521,139104395944129),(1522,1153058407294771353),(1523,130307833209004),(1524,139103993340097),(1525,136355617038435),(1526,1153060609002741948),(1527,139104395894977),(1528,57491281268285435705404506314727538692),(1529,486445390309769289),(1530,68726389317673),(1532,563009333962121289),(1533,11476992165),(1534,208915598417973),(1535,209462670016532),(1536,196819494387719),(1537,1540287703718445129),(1538,117570471166459236979884036),(1539,628944270382426773871666274362),(1540,1531270608053510169),(1541,186922681409561),(1542,11363460092572981239833),(1543,7343049350197241128486661276581930),(1544,16118471665027722502496899308154044420),(1545,1711504210326356093),(1546,8855446031524493582432),(1547,886454532439454422123831173156),(1548,208915598762044),(1549,77378373754336014711038109),(1550,195720251088973),(1551,15906349228),(1552,14351940706808008589316),(1553,139104395993275),(1554,77378373745326066475860128),(1555,122607761555607),(1556,108208232837436629502935078),(1557,76775645036653097404719207),(1558,210015244632161),(1559,1720444884228071521),(1560,1612358492499599401),(1561,1612358492768493638),(1562,226506643882020),(1563,210563725279268),(1564,70730351788226115544768659),(1565,1724175665335251888982071854546948),(1566,202317723713553),(1567,7527118359970660556956),(1568,22817710100),(1569,918840439003750548),(1570,9445872488607349317653),(1571,193520556793936),(1572,1585329197751689289),(1573,22817710148),(1574,8892393620597372223599),(1575,1135007170179244135),(1576,13577312605488510672937),(1577,68623971403460006133080992851739852804),(1578,1585320401457127449),(1579,8670956115124821647541),(1580,25502916733),(1581,441404446032314418),(1582,3449191),(1583,3137895),(1584,1585329197751713865),(1585,9372081028500267327591),(1586,1720444884228038750),(1587,1603340847884443689),(1588,959370086870974611),(1589,1558330689530323026),(1590,1612350796187099206),(1591,11363464596172608782377),(1592,633898146676441593120836821086),(1593,563003286043983904),(1594,572025879535640670),(1595,572025879535648862),(1596,25703718972),(1597,4612194981814492168239),(1598,1724940787072729168),(1599,2892119),(1600,23204159849992698343828915248005241752216314716263),(1601,208915598368821),(1602,13134928556726881714274),(1603,14094393462680718401630),(1604,8670888555083097137327),(1605,210562987048992),(1606,4058747620860099182662),(1607,4058747620860099182665),(1608,15385354707098933878834),(1609,1603343596931948585),(1610,196819964190793),(1611,1720444884026400827),(1613,4685981960310501392457),(1614,4685981958111276613694),(1615,4685981958111276711986),(1616,14094177265709348806766),(1617,12101573072443377524806),(1618,58337681405927365620793497),(1619,846777347407716521),(1620,129758144053359),(1621,1891580569482674205),(1622,9298276037814302441540),(1623,103371791662200163794763798),(1624,13577312604387119996969),(1625,1896067125874008089),(1626,8855500134100294574284),(1627,441399498229973028),(1628,187473242865696),(1629,193132549882357634578994298886),(1630,495455339551440964),(1631,32644797429120939409686569),(1632,15705358435),(1633,14315177848892333588552),(1634,102266795630643),(1635,441399498230013988),(1636,186923084324937),(1637,1878054926186668085),(1638,77380661380308926557708457),(1639,12986944728737325310021),(1641,14020606488585575022717),(1642,7822248249101095469202),(1643,628946084214071732561382170798),(1644,12988048112295902568480),(1645,16980385964),(1646,16980287660),(1647,210015244238879),(1648,14094177263506634424379),(1649,1612349146650714147),(1650,12544740833311136612434),(1651,113262516879511),(1652,3579091735398232530969),(1653,196819964190758),(1654,72846562326919315621159088),(1655,119860995194963),(1656,7969898771128894758983),(1657,1736788),(1658,557140121141952939102823506070),(1659,123156108107928),(1660,1035932929870848162),(1661,1058450378654703779),(1662,1720444883825385566),(1663,14093884488297558581339),(1664,7527127368819182772372),(1665,208915598368797),(1666,1085498367852232860),(1667,60755311598650549368701076),(1668,8892402629444485013660),(1670,1153060608667033787),(1671,1071986469458370733),(1672,7859218298442515480729),(1673,210563054084146),(1674,77379480572492335677833375),(1675,9445818464106941358256),(1676,633898146602654643770208157857),(1677,14094393464882962882654),(1678,9372026955621683495024),(1679,188022797328454),(1680,188025011920966),(1681,129758144315567),(1682,1720444883153936415),(1683,208915598319645),(1684,1067481766225600674),(1685,1071986469458534605),(1686,1139539911093215405),(1687,1153060608599883932),(1688,132507057873052),(1689,122608164495519),(1690,15532428756830967447588),(1691,65289410679062857581273236),(1692,1062978718233223341),(1693,8670956115125022998715),(1694,70125667467947571359850649),(1695,38387453497860189487325234),(1696,9445818463007429746864),(1697,9445818460807802511536),(1698,1153060609002922172),(1699,13577312605488443564073),(1700,628946084324729659211004526738),(1701,65289410679062857581273238),(1702,96717644530288698296016921),(1703,8633891473697612832933),(1704,128655075287149),(1705,959372835851509917),(1706,9335174026261807243445),(1707,1071985916682657955),(1708,8560293671679284551816),(1709,139653010899039),(1710,4169428084752600703049),(1711,188022797328406),(1712,230905831325756),(1713,1582171564033141253508066162376710),(1714,9371999948312939389012),(1716,1878069769795158066),(1717,4650170895791857596858224038117881882857226244),(1718,2089208),(1719,186922681647181),(1720,3136216739298148761620),(1721,9371999958213174616116),(1722,17047691390),(1723,193520556818449),(1724,13758939331),(1725,1116998264529788969),(1726,563006582632587305),(1727,16711942240),(1728,21103076649220553042591711637287256068),(1729,210563054059570),(1730,16711483432),(1731,3137857),(1732,869295345141883030),(1733,16711843924),(1734,3969995480534465426223052429172059877222170628),(1735,16711581748),(1736,4683302148164747874172463977097869418901323780),(1737,131405465313438),(1738,4605253625684767295239665535438140985753780228),(1739,235851754487888),(1740,4382515672016318803437522207894360869488869380),(1741,1703910586891928834940339568640004),(1742,11806208975238511067165),(1743,96717644530287048760139807),(1744,1139516821349032106),(1745,2089281327771039405301756061679620),(1746,945890769034245210117151350866),(1747,1878054926790713394),(1748,13134590733973505613865),(1749,4685981961960171511881),(1750,117572721930475793989894150),(1751,16644915299),(1752,11363577187812560371741),(1753,16913473660),(1754,2080894),(1755,9187564034978299257016),(1756,1657386792662081613),(1757,628949710917721072258782773351),(1758,230905830973493),(1759,70125113957525223174881433),(1760,119989023854011543407607812),(1761,231453775011890),(1762,14020606462196490150000),(1763,188022797279254),(1764,1071986469458256035),(1765,68726054101069),(1766,96718677547956825762471984),(1767,16912932988),(1768,115461271246285942704291899),(1769,14094433974186912243806),(1772,31060344489174630292875169702933444581400336449540),(1773,197368914526258),(1774,186922681409555),(1775,9372022455321329320094),(1776,13208364209366475989071),(1777,186923084324884),(1778,186922681647171),(1779,881484038617951225741583229001),(1780,11806208974138999431207),(1781,11363464596172608692259),(1782,1835104),(1784,193520556564511),(1786,188022796804115),(1787,1062978719642771663),(1788,1085497268340744399),(1789,16711598182),(1790,2039910),(1791,209463475421216),(1792,1117021365884412015),(1793,9445881505703953752254),(1794,188025011920918),(1795,196271215050812),(1796,1720444883825385534),(1797,1376296),(1798,136353267695774),(1799,229256563482677),(1800,2832539047345701433281040424628822062000414823),(1801,1896085268621598742),(1802,103371644034197779305365586),(1803,1121528812863496361),(1804,1785946),(1805,210015244574799),(1806,4685981960310501056553),(1807,4259959620605676836568078430114822400486981636),(1808,118479416146543790858043398),(1809,1603350193733214249),(1810,93091900048575592447320089),(1812,25692699261632521009700889),(1813,12986944728737795022879),(1814,12765570287405265018909),(1815,7121298996997744017558),(1816,1387139475112747028),(1817,193522570109008),(1818,2031847),(1819,70125113957525223174865049),(1820,6490940593293536096501609198829630),(1821,96718751479049958145302553),(1822,1720444884026400799),(1824,136902218104978),(1825,9187325324954648723604),(1826,9187325324954648723613),(1827,13020446866),(1828,981888085410529426),(1829,123156108132504),(1830,12618608884295005880402),(1831,1153060609002479789),(1834,102266259726501),(1836,210015244632155),(1837,38094646038151463995753657945095232084282968162308),(1838,1085498917607686291),(1839,3137883),(1840,12544907472544999063637),(1841,4706073690776835459157389982630040),(1842,12629004730227601394751159520540540932),(1843,136901614280841),(1844,112162938249370),(1846,1630365194897940554),(1847,1139515171880214698),(1848,77380144857966264442167465),(1849,837769594638180413),(1850,869298094457921684),(1851,8781713157805858996423),(1852,70126184012814281074090120),(1853,107605761446326966176481300),(1854,65288783480752204265234568),(1855,572011034853228594),(1856,197370860912737),(1857,4058747620860099207241),(1859,68727060840516),(1860,14462751801482010001480),(1861,25502392397),(1862,195721459228708),(1863,986391685037899923),(1864,1585320401456848921),(1866,1540300897052254233),(1867,563009331411722281),(1868,208915598417949),(1869,14094852773211955413023),(1870,1540300898462031945),(1871,118478825850720236066701318),(1874,210562785648662),(1875,1612358492500017231),(1876,215509111078921),(1877,1720444882952658975),(1878,1720444883153985567),(1879,338961285152716275955120182048623160598680),(1880,572025879535271996),(1881,1616862092597116990),(1882,959372836119945369),(1883,1720571878760570927),(1884,188572821504050),(1885,195720317820963),(1886,75263602201309745218134152),(1887,6491123774564741343056225133461536),(1889,1711436585125765173),(1890,1720444883556900943),(1891,27985092676),(1892,8560262138234951237701),(1893,70125667485961969869537416),(1894,574473699432992604957456220296),(1895,56826586140751841750898603635475873796),(1897,29319919496391667548069913),(1898,4169446102448839639090),(1899,9298167941526634266821),(1900,1135030265628467356),(1901,76171182081805395611517137),(1903,8560118005444689322021),(1904,1896059428487610436),(1905,5152326321881675633140641840980141),(1907,1080966173539803194),(1909,864790092890742843),(1911,563009333626552370),(1912,563009333626576946),(1913,563012082405646386),(1914,75264524615078472987492548),(1916,495455339551563849),(1917,14228709573),(1918,9187564039926839845057),(1920,4686036004055584088123),(1921,1121499673456353443),(1923,14094852773211150008351),(1924,38387453497865138430525490),(1926,4686036005156035239995),(1927,896326019355865019238262333538),(1928,10404224894390134603803),(1929,5192893617573557357036902855041192),(1930,8855247873140889280564),(1932,75263602169766953224446100),(1933,9445818464106940571729),(1935,25569173572),(1936,77380144655277889710039200),(1937,77380144848943669944123561),(1939,72845197051658138817970329),(1942,139652204838995),(1943,810735354235740212),(1944,1139547610694770881),(1945,1153060608600137909),(1946,860289794953273506),(1948,4685968447312394436646),(1949,15101239468),(1951,1139541563380416668),(1952,869298094323507353),(1953,1135012671898730668),(1954,1067456477927940244),(1955,9445872488607349317780),(1956,11363487116369768685587),(1957,103915929772194),(1958,14698586284),(1959,2210970833029067331860461986643972),(1960,563010433741979690),(1961,139101912670395),(1962,112163139592379),(1963,65893504672012992762839186),(1964,1153060609002741941),(1966,1085497818096607445),(1967,1139547610694721729),(1969,1153060608667197621),(1970,112163139592373),(1971,77380439852725414145786025),(1972,76473745636633229967982779),(1973,1067457577909444781),(1974,441404446233641010),(1975,72846488553457668425375913),(1976,1080961229026295973),(1978,633898146676441610717519790248),(1979,34156213169748530847621156),(1980,139654621560927),(1981,8486367067297953923135),(1982,869298094726373530),(1985,4169459615445604016169),(1986,1148557009375371445),(1987,70125519893996081396629640),(1988,6936804533563641110676),(1990,8560212598639050645640),(1991,77380587494231998031388848),(1992,72846303896839356083912840),(1993,77378373727311667630825632),(1994,13208350698567593484326),(1997,72846562340426815028764842),(1998,8892402629446632571036),(2001,64080005230591513344573586),(2008,1144046261780742239),(2009,1035951068121186399),(2011,1144052858850607199),(2012,1121499673456353444),(2015,127248076626593098325008452),(2016,116560715472954),(2017,869298094457921700),(2018,918840439138066596),(2019,1053968770869780564),(2020,131955623329875),(2021,1711473424000778365),(2025,8855274894738653503546),(2026,75264524673640661775818925),(2027,628949711139082007739427618984),(2029,72846562344933714600403120),(2030,76473450493255290950525101),(2031,9372063014105919160488),(2032,572025879535296571),(2033,115461787800176900076199998),(2034,75263454537274165730443410),(2037,128107333427397),(2038,1144052860462170342),(2039,93095774477390448622878779),(2040,524942796319785777881630122034),(2041,9298212981914779746415),(2049,9372026955621817811112),(2050,1121524412468011156),(2052,959372836052836505),(2053,1121499673456386217),(2054,115461049885357058189426750),(2055,9372026982006338330733),(2056,94909827262577441050689562),(2057,441399498229973042),(2058,1058450378587398298),(2059,15385080012813586153514),(2060,4685954936513512513586),(2063,918837140468826260),(2064,1053942376886558823),(2065,14094366414690983927902),(2067,572019282264440880),(2070,9445818463006825767088),(2071,855787295844196525),(2072,855787295844212909),(2073,855787295844212911),(2074,1540287703718469705),(2076,954862088324022309),(2078,918840439607877802),(2079,12581715396147586777170),(2081,524942193923181557990433161362),(2083,1004423127118627003)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2466517 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x374a4d5c7611355 0x29f453d8601055e 0x1ff44d5896913b2 0x26ae39181310fa2) (w 0x2f343798ddd1d9d 0x250c38183d911a6 0xabc7e58797172a 0x29ec7e08a690c02)) (q (w 0x1ff44b489d914fa 0x286e58e83088ffb 0x296c1998a2f8eb2 0x250c4698dc3048e) (w 0x2b1c553816d0c8e 0x1f447a187331356 0xaa098c4a90262 0x3c6a0a4c0a70292))) (q (q (w 0x3254250865b0dce 0x191c41f8b1908d2 0x332c4a7416d8ace 0x159c250cbc3048f) (w 0xb841718dc08953 0x234c42388150afa 0x250c38087030c2a 0x191c5b78fe10e0a)) (q (w 0xf2c45c47338ace 0x13221e5cdb30262 0x250a4d5ced71db6 0x284c6e289e11966) (w 0x265c1e386011492 0x12c4d549e19766 0x171e2e389e10b56 0x1b0c32382db1de1)))) (q (q (q (w 0x171c5598ae1149e 0xf2c7eb8069132e 0x3edc13145c78262 0x293432389ab95ce) (w 0x171c53d8ab118c6 0xf2e2d681310796 0x2b1c55f8c151591 0x22e64f888b88b8f)) (q (w 0x4c609883cb0b8d 0xf2e54c85ab141d 0x2786365833d14ad 0xbec50182db13a5) (w 0xe643c2894311a6 0x2e0419e802485f7 0x23dc1ac846b08c6 0x3bc463d8e8711fe))) (q (q (w 0x1b0c7758943128e 0x29244b08a391762 0x2a6a012c64705f6 0x29a451d8a051dd6) (w 0x3bca012c321004a 0xd4c19f875b06b2 0x964f08647004a 0x1cca098c75d0261)) (q (w 0x294c4b289d51332 0x295c52e875d14ce 0x1cce6ed816c85f7 0x295217dc76105f5) (w 0x2274484816d82da 0x10f23adc6470ace 0xa9415187510c86 0x8a411581c1040e))))) (q (q (q (q (w 0x173c422464385a6 0x169452b875b06b2 0x1a409887cf0efa 0x9e468c484594ba) (w 0x7047a581e7087e 0x79e16982290456 0xbee17d87611089 0x159c422c3271c51)) (q (w 0xbee17d808692c3 0x29524e9c33914ad 0x1d6c1ac8349027e 0x159c3ae813f94ce) (w 0x1a43e785a50b52 0x278609882fb1b16 0x1d4c3a886d70e41 0x1ec03c8eaf140b))) (q (q (w 0x19140a985f10116 0x4fc54dc7cf0abe 0x159c3e780690eba 0x131c2288472827f) (w 0x157c5ef810713de 0x24240b684738f9e 0x4fc1a58359113a 0x362c3e780690ace)) (q (w 0x4c417d89e10c8e 0x5b63ae8ad2827f 0x1d84528813f14b9 0x283c4b08a98827f) (w 0x1d6c4f0ca451456 0xd141a7835106b2 0x362c09f83391dfa 0x4c403487cf05f6)))) (q (q (q (w 0x29843ae898a8263 0x4c66fe87610262 0x4fe3e985a91441 0x2a6a17dcbb31565) (w 0x1f3c2d2877d08e6 0x159c323873288e7 0x4c60988db28e67 0x3f1c6698b291279)) (q (w 0x361c5ca498b947e 0x28fc50483d51c76 0x28865538a811566 0x2a6e6918e550d5d) (w 0xb6c05c83251ae1 0xd4c3be4b1d8706 0x16a41a5877c96b7 0x2fde2d48b5a9763))) (q (q (w 0x29d653a860113f5 0x302a60ac5ab1e31 0x32665078c83173e 0x308213ec6ed04f9) (w 0xffc3c24c218ae6 0x1e621ffcaad1556 0x28dc668c8d71a26 0x1c8415282230642)) (q (w 0x35041c082770dce 0x2e1c16787910e96 0x288466085dd1222 0x256c3e1801f17c6) (w 0x2f8c0348a510c3e 0x4c44ad83590eba 0x1d4c6a085609a17 0x34665f2801e8ac3)))))) (q (q (q (q (q (w 0x2e1c3c882730ac1 0x359e2ed85dd1222 0x359c68ccd1914a1 0x1f0c3ae80691a16) (w 0x17443b0813112b6 0x12f41154d0b8262 0x1d5467244bd8efa 0x235c4558cd111a6)) (q (w 0x39740558a571e5e 0x131410c81c70052 0x2c1c25e83210eea 0x7c3a586e70ea6) (w 0x294430f86af0b92 0xe042ee8be301aa 0x9cc6a0849904ee 0x256c1ac85d11ace))) (q (q (w 0x24441368b0707f6 0x3563e186d30f22 0x71c2e480ab0051 0x131407e81030d5e) (w 0x2f942d582050efa 0x1c3413b83fb01aa 0x9cc6a084990e96 0x9b458385d11ace)) (q (w 0x1b4c3e187911222 0x4c40348d0b0ec2 0x2e452740298eba 0x233c7f1857f1432) (w 0x159c44e8929129e 0xd645288a210c3e 0x356660875d0052 0xd3c36c87f10445)))) (q (q (q (w 0x9d413c85db16ca 0x3f680189110ce2 0xa4098806901aa 0x31142bf42198eba) (w 0x299c670895111a6 0x295c5308c2b0ace 0x12f66038a7687f7 0x3ee46aa8a5d07f6)) (q (w 0x1d7410c889313ca 0x4c448885db0052 0x2acc6b289ce8433 0x2d5455143fb9552) (w 0x1b665698ac91e5a 0xd64201868f14e5 0x1a3c6898ce08d1f 0x100c1fd86d90622))) (q (q (w 0xd64660876317ca 0x12cc3be40fd81fa 0x86407e834b1126 0x176c014875d00d2) (w 0x4c42e887610262 0x1f143e380d481fb 0x112206ac13101fa 0x2aa45538aab0c02)) (q (w 0xfea10cca610ace 0x298410c804b0ace 0xd646708951108e 0xc443b183531982) (w 0x1d7406a8a6714a2 0x3f43e287c70052 0x2c7454840d58262 0xab210cca19149e))))) (q (q (q (q (w 0x2b82156ca8b07aa 0x100a1fdcab30db2 0x352201ca7705b6 0x65452940d58ec2) (w 0x296c300862f1402 0x12ce670895511ee 0x402c25e468f8622 0x1f1c6ba87610d1e)) (q (w 0x1d743c689110f8a 0x35407e81310052 0x234c4bb83088d1f 0xc44670895114ae) (w 0x12f236cc34b1aea 0x1d841a586d91752 0x24443c680d50d1e 0x1f143e380290eba))) (q (q (w 0x29d206ac13101fa 0x3f65398a711f82 0x3f2454582671539 0x1aba133cac314ee) (w 0x32d412184c90792 0x1e343c582c103b6 0x3cc42ed85dd1222 0x16ac3b0804b17ca)) (q (w 0x191c71c41db86a6 0x255c2b388470ff2 0x187c5108fe312a2 0x98a121c35914a2) (w 0xb6c69f8a850c02 0x90e3b0824284c7 0x4c406a8f310052 0x3472160c29d0eba)))) (q (q (q (w 0x1a416081db1002 0x1d7409880d50052 0x1f8c74442c18936 0xb8c3198cd90912) (w 0x23dc6b7858d05c2 0x25544698bcd108e 0x191c0ca8bc312a2 0x3f245458a131f62)) (q (w 0x26044dc8acd155a 0x12ca25ecac314ee 0x1a3e52e84b38dda 0xa425e876114a2) (w 0x126c14e875d1e62 0x352225ec13101aa 0x77c58386ab00ea 0xc2418380c104d6))) (q (q (w 0xd2c488878d0f16 0x4c41608f33097a 0xb0606a80290eba 0x112201c4031491) (w 0x1bcc2c084a708fe 0x254446988b5179a 0x1447f1854908d2 0x3dec7d98a990ace)) (q (w 0x26cc5548abf148a 0x100c0af8a7312f6 0x2b32022c24301de 0x1d84347405184ce) (w 0x3cc414e82c100a2 0x57e014813101aa 0xb0402287611c21 0x354798875d053a))))))) (q (q (q (q (q (q (w 0x2552121c0290262 0x11a41a58951104e 0x57c2a485671fc6 0x2afc7bd8fb31532) (w 0x1441218a731552 0xa414e82c1008a 0x1d7409880d51e62 0x33f2014c1310ba2)) (q (w 0x37d445740458c02 0x194c80889ad0136 0x221c47b81990ca2 0x253c4aa8bcd108e) (w 0xe0c1ea8bc312a2 0x2b947bc856705b6 0x2abc5628a4b151a 0x1464c289bd159e))) (q (q (w 0x3561eb87030f3d 0x180c098c18f0c5d 0x63c3158ece82bf 0x1466b680508487) (w 0x38da133c0290b66 0x2d1464142c1869a 0x2f8c56e440385b6 0x159c2018ae308ff)) (q (w 0x12f66b68ae4894f 0x307a329c94f1a4a 0x114c281468f84f6 0x140e27b888c88a7) (w 0x2c3a36cc32d17b9 0x157c77a476389ee 0x4ae16d812a8f17 0x30aa3f8c6df1fb9)))) (q (q (q (w 0xb3421248018cca 0x209e16d8940884b 0x2842446c0631a01 0x18f431d489387c6) (w 0x18f619c8e608c77 0x3da2455c0631e8d 0x54477478f8f1e 0x1d163a2813e91af)) (q (w 0x39a477c48b1661 0x4bc1c540e78b42 0x79e3ea81e68717 0x502495c6631255) (w 0x20c12141419aee 0x90e5b98d8c8107 0x14924a0c0231cb5 0xc946ec45259aee))) (q (q (w 0x26066bb8e1e92ef 0x26e63e48e4f19b5 0x34e2400c7231001 0xee47a049cf8db6) (w 0x1e3e3c785629423 0x2502073c04b01cd 0xdc29249418ad2 0x29e417382668a4b)) (q (w 0x1bd425e42678052 0x1b1c0eb8b34897b 0x2d2425e8af28deb 0x27cc46e894f0ca6) (w 0x15fa25ec567137a 0x1bd440386538176 0x1bb43fb4a219ade 0x29de5728f7914eb))))) (q (q (q (q (w 0x332c4848a210979 0x2ca447d88cf094e 0x159c56789f3130a 0x156c5d144a7958a) (w 0x29e42538266897b 0x2b3c3238029155e 0x24f45b742678052 0x2abc2b382db1252)) (q (w 0xa4571802914f2 0x34f2253c029151a 0x129a542c5a70abe 0x17440148acf0c8e) (w 0x302c50a44a784ce 0x1f543998a9f1032 0x2abc2b38929119e 0x20666b68fec8e67))) (q (q (w 0x1cce16d8acf0e66 0x1cca545c917107d 0xa453c81970ba2 0x2b3c32384a704ce) (w 0x122462d41978052 0x1a143a542678ae2 0x2a043828ab2894f 0x159c20145718bee)) (q (w 0x1d742b8c5710e67 0x29c43ae87fc953b 0x1dfc1738723153a 0x367c40f86328ffb) (w 0x28241928195181a 0x2a764d48975154e 0x3084451881d0cb5 0x245c4da8b250476)))) (q (q (q (w 0x251435b86e911fe 0x334c1ff8aab1286 0x2ab41738eeb1316 0xffe4d48975154e) (w 0x23dc3fc81d71539 0x251c4a4885910f2 0x2be43618c7b1286 0x3bac2fb8a09064a)) (q (w 0xb5a35bca8105ce 0x13142648e770a1a 0x2f9402584590f52 0x12947f881d10b56) (w 0x2a0401286cb0d86 0x2ab41ff86b7155a 0x187416d87fd05ce 0x2562012c5710e66))) (q (q (w 0x250c47f88d31bba 0x27644ce8ee70f0a 0x29c453488d10732 0x17dc3fe802514da) (w 0x299c68989c2804b 0x2b9a0e8c2db0ec2 0x7421ffca8f0952 0x65c6c585f70eba)) (q (w 0x12963b08d1883a3 0x29b2254c76106b1 0x29aa286ca7119d2 0x143450184a5162e) (w 0x29b453487c30eba 0x17dc17381d114f6 0x249a012c197004a 0x4c47141d18026)))))) (q (q (q (q (q (w 0x98a252c011002a 0xb9c10c82ad0dda 0x91e1238dd08433 0x18940c181791775) (w 0x16ac02586891ab2 0x2b846ae8aa284c7 0x98c2b382471592 0xb9c3ae801f0432)) (q (w 0x65c0128d8b0bee 0x540e84025810e 0x1ccc53241d18022 0xab66058a188433) (w 0x2f8c6c587610431 0xd442d58db68433 0x86610c80868a1b 0x3b7a2b8caf11815))) (q (q (w 0x2e5c5ba8689069e 0x2aac35987b10cba 0x23fc1738f310ce2 0x1bb43cb895118ba) (w 0x2a4c5d98ab3155a 0x1bb43cb895104fa 0x8642fb8aad1566 0x318c4d5427d8eba)) (q (w 0x1fdc533461d8e66 0x3cc43b08a611002 0x8642fb85670c3a 0x29ea13ec27d0eba) (w 0x331407e461d932e 0x29f430e8f310ec2 0x943ae821904fa 0x2f9454c4025832e)))) (q (q (q (w 0x8664a78bc281fb 0x2a1c3ae84a115a5 0x2aa42b38a730bee 0x2b2c6178acc84fb) (w 0x2b4230ecf3117c6 0x2d8c329861d1302 0x219c479894f1286 0x1d745698ccb108e)) (q (w 0x29cc2b382db04fa 0x26cc55f8aa912f6 0x960cb85f7004a 0x23e3a8808f0e95) (w 0x345213ecf311981 0xb4c6a18625030a 0x163230ec7d1069e 0x234c5e68c4b093a))) (q (q (w 0x320c13189431532 0x1d744148c990b1e 0x1d542fb82e715a2 0x191c5548abf14e6) (w 0x26c0de88ae8b1f 0xda41b3844b1bea 0x2f3444381990b1a 0x2f0c4688951129e)) (q (w 0xe0c3ae8ad31ef6 0x29cc2c7827d150e 0x26cc55f8aa912f6 0x943aa87570c8e) (w 0x960cb85f70b66 0x2a0455987051561 0xda616484a6837b 0x112e53f8bc31545))))) (q (q (q (q (w 0x1f3c341855f1201 0x91c3618ae0894f 0x246c359844b094e 0x24f44a790350576) (w 0x219c494889d10de 0x159c16d82e707fe 0x274c3be41bd837a 0x91e3e986830b4a)) (q (w 0x79e1a781e71c2d 0xaee02789b70d0a 0x10f404483e91cf9 0x6a41a885a90d0a) (w 0x1f4c12382bb027e 0x2ac45598bb30596 0xfa40aa424783a2 0x3840ae80d30596))) (q (q (w 0x22473e81130222 0xd442d4850d0d0a 0x5563e9813f0352 0x385c15dc04d1cf1) (w 0x91a1ffc5a50abe 0x17dc17381bd0e66 0x112e30d86170c32 0xffe0aa868307fd)) (q (w 0x1df434486f50971 0xffc56f8a650672 0x23ec81a8aa10b4a 0x159c433892910de) (w 0x6f43e982470896 0x185c30d85f705ce 0xb6c0cb80250c32 0x1df43b08354837b)))) (q (q (q (w 0x942e881bc848f 0x287c4f48c52837b 0xcfc19e83d91406 0xb741ac82df0f36) (w 0x250c49e8847169e 0x1a0c359877d15ee 0x267417387cf094e 0x29ec13f89d912d2)) (q (w 0x29ec7e985a514d2 0x137422d883c867b 0x1fbc57988c50fc6 0x11943cd8cfd07b2) (w 0xb7416f8b5312a2 0x3db447788dd179a 0xcf45358485206a 0x9fc4ec8969133a))) (q (q (w 0x29b42d985d114d2 0xffc7e9433d94fa 0x3db21ffca7b05ce 0xffc53584850952) (w 0xcf42e88a6d05ce 0x6f47e08a7d011a 0x186430b861b0bee 0x2d6a046c197004a)) (q (w 0x24f43c241bd8d0a 0x100c539433d9252 0x2b421ffcaa90ace 0x9404683ff0ba2) (w 0x2a1c3828ad0811b 0x18642fb864715a6 0x1a243be43ff8ba2 0x18ec21e444b869e)))))))) (q (q (q (q (q (q (q (w 0x297419c83e91982 0xce644887d30596 0x371c52e80d71b11 0x1bc5de8943179a) (w 0x2b441c78339159a 0x191c554889115a6 0x186c2fb83ff04fa 0x29ca037c6190c2e)) (q (w 0x94046806f0c8e 0xb9c0284025832e 0x1460128a790b66 0x11fa037c40315c5) (w 0x29dc56e408d8e46 0x1446b6806f011a 0x29e45578567159e 0x945678647004a))) (q (q (w 0x2b942508a8c80a3 0x159c56785f70c8e 0x14430c8a79155e 0x1e1a037c025032e) (w 0xb2c2af87530d66 0x237481a8a9f0faa 0x2361c785671996 0x2b8c0468a7515b9)) (q (w 0x185c70685670bee 0x23630c8ae50c36 0x9f67368c1d09b1 0x227c13e8be915ad) (w 0x3a9c3d084891c42 0x2f8c56e86ed173a 0x24544a188fb011a 0x370c4948909129e)))) (q (q (q (w 0x27cc2fb85b31996 0xb6c2b38acf137a 0x191c30c8ae5000a 0x2b3c53c805100de) (w 0x160cb8025155e 0x2994529870514cd 0x1be3b080518bee 0x25443b08359108d)) (q (w 0x293c2408567011b 0x17dc3ae806f12b6 0x3164517406f8052 0x65e5a98b6b113a) (w 0x144014427d91ba 0x360c24040518eba 0x159c2fb8a4f06b2 0x98c2598a668673))) (q (q (w 0xce40288a611902 0xa46c5806f0eba 0x2ed452f4051800a 0x1acc66b426394ce) (w 0x294c50e82630f3a 0x1d7430f862314c2 0x140148d8b00de 0x2542028ca5b00a2)) (q (w 0x1d84028406f9c26 0x16b432385ad010e 0x7c342861c80a3 0x2343cb42638eba) (w 0x29243ae8a4f0dda 0x28e451f856704c6 0x3552046c0290bee 0x3c450042639e62))))) (q (q (q (q (w 0x23dc6208dc70c5e 0x250c4a388d3179a 0x2ffa078ca5b0f0a 0x2240848785015a) (w 0x17dc2b380f10a1a 0xe0453282d30052 0x5e43b08439087a 0xd1401481850306)) (q (w 0x5e66c587d104c6 0x14441c08c1b00c9 0x36ea078ce6301e2 0x3c42868a1113d6) (w 0x1df46a1874905a2 0x98c1a285f70c3a 0x14ec29785370fa2 0x1d7431184090c4a))) (q (q (w 0x3c66c581790052 0x1a0c0bcc5f514b5 0x29946c5875d01e2 0x1d7445c876104c6) (w 0x2343b0826314ca 0x14400286470b5a 0x2366b680518b5a 0x8ac1138297040d)) (q (w 0x105c0c789e881e3 0x26c1b58259045e 0x1f9c4028837070a 0x227417182e10fbe) (w 0x26f44f989851ade 0x12244438aaf0ace 0x255c3fc88d30b66 0x6644aa88f7135a)))) (q (q (q (w 0x25445e6858d158a 0x159c1ea8bc3129e 0x2b947bc8acf155e 0x2b3c0468647151a) (w 0xa3a04dc05114f2 0x8be5a98b6b1ade 0x23cc7198dcb0a99 0x1c0c40888c7045e)) (q (w 0xabc3cb8d250f36 0x27cc4c283c7023e 0x159c4778ac5137a 0x2544469857e823f) (w 0x2b7405686ed0f2e 0x47c5718be30db2 0x2abc2b38acf14c6 0x14525809b1ef2))) (q (q (w 0x1440468ae514f2 0x1460288acf0c8e 0x40d435984a714a9 0x275c5328bcd1e02) (w 0x299c3cd895114a6 0x186c2fb87610c3e 0x362c01486190c2e 0x29846278a66811b)) (q (w 0x1cac362854a8137 0x2343b0809a823f 0x16b42e880290c32 0x1df47338e78811b) (w 0x1a0c3e785a50abe 0x2360468086845f 0x3f6a19cc5a91cf9 0x15743738ad51a62)))))) (q (q (q (q (q (w 0x2e9c74188fd00c2 0xb2c81a846911ba 0x159c53289d714aa 0x98c30d85f70c8e) (w 0x362c0148617045e 0x8be3b08a5d0ec2 0x8bc52e82630135 0xa601487610c32)) (q (w 0xefc6bb87e50769 0x23dc6b78c4b16e6 0x250c4a388d3179a 0x26e300856717fa) (w 0x3062117c2f30cb9 0x20c31743b597aa 0x377406a862d0107 0x1bcc5a788f716e6))) (q (q (w 0x24f44a388d3179a 0x18042b38bfd1286 0x10266bf806707ff 0x2e5423483d70135) (w 0x2d3c5be8c4b1bba 0x250c49e88d30de6 0x102455f8a8717fa 0x1d746ba85670e46)) (q (w 0x26e6c78db31b16 0x2e54616829307bd 0x25b44d089db055e 0x10262b383ff11de) (w 0x23d220bc3d117a5 0x2e546f8816b1c26 0x10244b689db055e 0x1f0c5c643ff87fe)))) (q (q (q (w 0x2e0204dc0510136 0x23fc4698445003a 0xe6436187891286 0x27e47968a9115c2) (w 0x10265698ab3138a 0x241a1ffc3c707fd 0x283c4a18a9917ca 0x33a45fe86c306e6)) (q (w 0xffc7d98a87159a 0x171c3ed840906b6 0x1bd46b78e6486b7 0x23fc46986f3108e) (w 0xdce323879712a2 0x38f440886c11009 0x248c4a8854701aa 0x159c646848b11ea))) (q (q (w 0x12241b943ff8c8e 0x2b9c7db88d1191a 0x318c56f85670c8e 0x111627582168813) (w 0x1a8459d894d03e9 0x194c3f08763119e 0x217c44f80bb11a2 0x191c2b38af3103e)) (q (w 0x256222dc5430dd2 0x2534001866d178e 0x231426c86a1047a 0x203402e848910ca) (w 0x116c30188d1191a 0x1c9c15b82b10a86 0x27dc204445b8e52 0x2ac454789891382))))) (q (q (q (q (w 0x1d742e3835b15a2 0xd6e04d805106ba 0x29241e3875d149d 0x26c1ad8a45149a) (w 0xcc01a89f486b7 0x21e44bb4035806e 0x319a01bc8d3105e 0x1a240ed440991be)) (q (w 0x11fe04d852683b7 0x196c02585ab1d91 0x2b6c01b86b51432 0x1a2424d82090c8e) (w 0xdca240c8ff174a 0x194c47f8ba5006a 0x19ac244856711a6 0x27b21b9cc5d0c8e))) (q (q (w 0x18041b98085204e 0x2004335847d0902 0x31743238567006a 0x1d8401b8a00810b) (w 0x159c3238209006a 0x23fc5d2808503b6 0x1ad422d40378936 0x159c01a898d15b6)) (q (w 0x30f46dc89150c8e 0xffa042c9231002 0x180461788d112fe 0xd44008c3d010a) (w 0x254449186470ace 0x279c44783fe810b 0x35d430086ed11a2 0x1d741ad803711ea)))) (q (q (q (w 0x159c23f80350136 0x328a01bc6471b16 0x22d404f809b890a 0x30a474f8c94813f) (w 0x23f45a98b3b1442 0x17fc30188b31162 0x27e45518d5d0136 0x191c2b38035131a)) (q (w 0x279c4b883fe8137 0x180437688d11aba 0xdc04f88f50136 0x159c23f80350eba) (w 0x3aa201bc6471b16 0x90c51082130172 0x234c42b88791b52 0x191c2b3803511fe))) (q (q (w 0x1a6c602409f83aa 0x36c02341db913a 0x305c1098dc715e6 0x76c42a88dd1212) (w 0x122440388050ffe 0x1cac64686c70a86 0x159c01a84091b72 0x27c49181d50c8e)) (q (w 0x76e46883230572 0x216c2c68669041d 0x83e47d89051792 0x1c94403867d0c65) (w 0x83c6338da90dea 0x23440ed86f10dde 0x7543238567006a 0xc8c15c809f11ea))))))) (q (q (q (q (q (q (w 0x33ec024891083b7 0x106c20c838107a2 0x102439586b30c56 0x3102107c2b90646) (w 0x24a45b1841b05e2 0x32c447d89030c56 0xc8c323856718ce 0x18d440342438572)) (q (w 0x90c36286c70e4a 0x180c10786f115e6 0x248c04281db0bfe 0xae404f889711ea) (w 0x26344fc8a350646 0x159c01a835d0b66 0xae404f40858c8e 0x2d2a04fcd850646))) (q (q (w 0x2e9404f89cd0646 0x21204fc8ff10ae 0xffa042c09b0936 0x357404f88f513ce) (w 0x21430086ed11a2 0x14401a8037176e 0x362c2b3875d06b6 0x37f46bf847f0c8e)) (q (w 0xde0c8862e806b 0xd66c7803500cd 0x38ca033c12706fd 0x122449a408591ee) (w 0x27e4b182528137 0x34b20edc1e11221 0x76c0f182791dc6 0x90e3b78306841f)))) (q (q (q (w 0x83e1d88f33041e 0x1e8c6918cd71dad 0xc021adc6e509d6 0x1c542e5837109ca) (w 0x13941d74301825e 0x37dc31283f91a66 0x1dc37282c30602 0x1441a481e106b6)) (q (w 0x9dc77183768587 0xb0c0f18bfb04f2 0x37dc1fc42c380a2 0x1dc09786e50b96) (w 0xebc1d684e506b6 0x3145c7806486e3 0xd6c03d80730e3e 0xde4124824d080e))) (q (q (w 0xc341a5814906fa 0x83c1618371060e 0x83e02880350ec2 0x2bf47f28ee316cd) (w 0x39bc781837d024e 0xb0e12780170762 0x7740ef86e516cd 0x14401a820f0586)) (q (w 0xbee17d8aa88587 0x52a1adc68f1f71 0x1d8410282a3054a 0xb0c3a081c706b6) (w 0x14401a820f049e 0x78c13b8e8e8297 0x309c2e541c797f6 0xebc18184e50156))))) (q (q (q (q (w 0x1d740a54205825e 0x27ac0308c568297 0x2992107c015080e 0x23745b582c38f0a) (w 0x143c497847d0b1a 0x17dc6998381075e 0x144107807b042e 0x13ac01a814b12b6)) (q (w 0x1c341268f9a841f 0x23e43d5820e8607 0xd40a583030ec2 0x37c055420f80a2) (w 0x309c1c5435b8182 0xc02055c12f0156 0x2ac1828e8f1a66 0xc06097807b06b6))) (q (q (w 0x441bc868f1bf1 0xb0a1b8c12f080e 0x295c62088d31286 0x3ee405682c38702) (w 0x1ec1ad83010156 0x2c4107812f06e2 0xc0c3b0895b0692 0xc0602880350296)) (q (w 0xc1a1b9c5671795 0xd6c05580ad0586 0xc0c1b8807b025e 0x2c4c0d58a248587) (w 0xb0c3b782050ee6 0x1ec1ad80ab018a 0x83c0978371038e 0x1443b083030602)))) (q (q (q (w 0x2ae01a814b12b6 0x4b41be8487075d 0xc0c7cd870b0026 0x1d7405540c5849e) (w 0x14401a814b018a 0xec40ed8fb88157 0x2fec200414b80a2 0xfdc1be806300be)) (q (w 0x76e188879e838f 0x11640ed8b4d15a5 0x11f45a78b1908ae 0x31041b988cf11aa) (w 0x83e3008a66840b 0x1dbc49980ad040a 0x1e4403a85c914b6 0x39bc13c83d1080e))) (q (q (w 0x3f940e48bfb03c6 0x295c0e3812d024e 0xec4055814b0ec2 0x1e420a5c051006a) (w 0xfdc4a5826b0486 0x2ac0a5812f1d1e 0x52e02880350762 0x2b0c5608bb51451)) (q (w 0x76e30081da838f 0x2d3c5338601190d 0x1d845328781127a 0x52c102c99f0b8e) (w 0x77c7f2414b8156 0xec400b85dd1222 0x8140a58051006a 0x303a0a5c75d0156)))))) (q (q (q (q (q (w 0x201440b88bb0376 0x26b404e84891012 0x244c47b81990b1a 0x25444a78955179a) (w 0x1e5c4fd86bf0d7a 0x27dc56c8ff311de 0x2a3c4c48ae71f6e 0x14942c641998ace)) (q (w 0xabc46e88f301aa 0x25fc4f68197162e 0x1b3436786011512 0xb9c0cc89bf0d76) (w 0x2b1a0ccc5671982 0x6660cc8ac10d76 0x31040568aff0615 0x1e044a188ff11a6))) (q (q (w 0x666660819914ca 0x1c8c028835d0b66 0x256c05587610692 0x1d8452e80350296) (w 0x2ac43008c74840b 0x2a9c5598d651556 0x2ac3ae82051552 0x81601a814b12b6)) (q (w 0x24aa161c04514bd 0x27e451a8a19016e 0xefc23180970586 0x2d3c6258d6f1882) (w 0x24f447f88d3179a 0x354477887811286 0x330452d81990696 0x1d8452e8a650ace)))) (q (q (q (w 0x2ac028835d0b66 0xd40a5895b0e46 0x253a0ccc75d040a 0x114199820595da) (w 0x2ac43ae8ab314ae 0x6645548aa71556 0xd4055814b12b6 0x2ae7528cfc806b)) (q (w 0x1e6c0a5cb111881 0x180468d41998c02 0x250c3c0900f0587 0x310446788d3169e) (w 0x2b9c3b08a2c8603 0x27c452e435b95a2 0xdc61ad876114ce 0xe2e3ae80351e62))) (q (q (w 0x6243008c8b03b5 0xeac21b843f07a2 0x234c31e43f78f8e 0x1e3c1e881db12a2) (w 0x3e3c1c58a6707ee 0x1f1c338891104ea 0x3e3c52b803500a2 0x1f1c338891104ea)) (q (w 0x3e3c52d803500a2 0x1f1c338891104ea 0x293a0edc03500a2 0x23fc5a782c3045e) (w 0xc043c08943127a 0x171c17d835b1de2 0xe2c66081db133e 0x98c53241db8eba))))) (q (q (q (q (w 0x3d3a117c03503b6 0x1e044f3888f1956 0x1b347d889430f0a 0x23cc4a18b810f02) (w 0x23545a988d31632 0x102c1ae822f1882 0x2b416c81c905ce 0xd1402883a50612)) (q (w 0x76c13182fb0b8e 0x2bc4620422f806a 0xbec5668ad10d86 0xb0c3b0822e8587) (w 0xe9418480ad04c6 0x76c01a834500a2 0xd3c12a41db8eba 0x2f8c3e882d30d0a))) (q (q (w 0x9564698ce4845f 0xaba131cc2d12a2 0x2e5401180b91392 0x18469d83d10332) (w 0x1b9c63882d11f3a 0x159c3918a6704c6 0x17d42868683146e 0x144532820f0fa2)) (q (w 0x76c3b0803517c6 0x1d8452b876114b6 0x98a011c76114ba 0x159c2fa850d2042) (w 0x1d8452b8a5b14ce 0x37f4011803503b6 0x191c25140238eba 0xdf41178bfa841f)))) (q (q (q (w 0xc2416c850d0292 0x122131c345074a 0x233c1bb86d7082e 0x8bc6208bfb03c6) (w 0xc2405682d9018a 0x2fea024c345074a 0x66455142c39a9e 0x5241e8850d041e)) (q (w 0x124161837d06ee 0x76c3e8889305b2 0x1441d28309015a 0x159c0118035068a) (w 0x2a5c0318ba68093 0x314117826303c6 0xd401182d903b6 0x2a5a0f1c0510ace))) (q (q (w 0x1aec0a48ef90a1a 0xb0c560837d0dee 0x2b24563864703c6 0x224c16c8be30092) (w 0xe9418481db0fa2 0x8c01a834500a2 0x2d0c21c404999e6 0x6645a983d111e6)) (q (w 0x2afc5698fb31882 0x76c3e880491552 0x1441d28309015a 0x8e0118035068a) (w 0x8a01acbfb06ed 0xa3460440238eba 0x14648687848093 0xf3a0ccc51108f5))))))))) (q (q (q (q (q (q (q (q (w 0x408c52e41db84f6 0x297c35a8a6083c7 0x2b346a38a2a841f 0x24945cd8a871596) (w 0x78c4a8895318ba 0x142416b422f8622 0x3fca131c4c7098a 0xb0e3cc8e09041a)) (q (w 0x8363c086bb0419 0x6aa180cbc7138d 0xd6e3a987490536 0x8a21c5cb5d06f9) (w 0xfde16483cf83fa 0x30ca1fcc2070451 0x3c5452644099212 0x111220bca45149e))) (q (q (w 0x1ca20cc07900f6 0x10640968715202a 0x299c5168a5c888b 0x8c2e8837088b7) (w 0x12060b1841488ff 0x284a243c4851709 0x1eb2250ca0f078e 0x10fa251c7d306a2)) (q (w 0x6a419c414f829e 0xa46c7433986a2 0x1d42012c025011a 0x66c4b340298532) (w 0x308c38a80e9030e 0x1f3c3428bf70ec2 0x121c3ad408d825a 0xa7452b8a5d14aa)))) (q (q (q (w 0x17c4167874b0dce 0xf443e786850ec2 0x236011847f011a 0x36f424284691dc1) (w 0x294c52e8a55146e 0x2320c3ca6514ae 0x236011847f1602 0x1d2c13781db06f9)) (q (w 0x1f3c2e985f1059e 0x1c8409686851846 0x11fc011807b011a 0x9bc0ed8376811b) (w 0x174c2f882cf1a82 0x308c046840713ae 0x11fc3e786850ec2 0xb3c502408d8046))) (q (q (w 0x66e03d85f10c7e 0x3354243c1e10be1 0x1df40cd84070e2a 0x1d84611808d0692) (w 0x11fc3e7868517ee 0x49c1fa408d8046 0x364c1bf8377044a 0x66e03c807d0542)) (q (w 0x49c03281db205d 0x66c1b48d171cd2 0x308c0cdc2c90d0a 0x1f3c3428bf7009e) (w 0xfd623f808d0046 0x894254c2790be1 0xfd46ef817b06d2 0x1a145fb804f0ec2))))) (q (q (q (q (w 0xb2403c80230f9e 0x8aa0bdc47f011a 0xb240bd8349090e 0x1a145fb804f011a) (w 0x236011847f0f9e 0x5ee61187cf0335 0x1d440c3c53f030d 0xb24027817b1bbe)) (q (w 0x23430b861b13ae 0x1f3c3b0868517ee 0x5ee23f80231846 0x8a431c82a50ea1) (w 0xb240bd83490efa 0x23430b861b13ae 0x1a143b08bf7009e 0x23623f80230f9e))) (q (q (w 0x155c734812d13ad 0x1c820bdcf751a2e 0x3daa0cdc07b088a 0x275c6a085f10d1e) (w 0xdda0bdc17b0336 0xb260d5826904e6 0x3ac414e417b82f6 0xe04139874b0dce)) (q (w 0x34c61c8b131a62 0x42c2e785d30be2 0x101c03d819f0302 0x1d84532817b07a2) (w 0x8c61187cf0b52 0xda6046808908fe 0x12940e889611185 0x285a1fac8c10aca)))) (q (q (q (w 0x2a845268a3312c2 0x9cc1be44459562 0x3dd450287210d4e 0x4b42e585f10c7e) (w 0x1d840bd840700f6 0x308c3e78369048e 0x5ee046847f0046 0x1b8c58482791fc9)) (q (w 0x345c3a583af18ae 0x17c4015888c848f 0x275c6a0870b1612 0x1c5416482470336) (w 0x2ec43b0808d1846 0x8c23f87cf02f6 0x3c4c13785f0848f 0x3dd42ae83af06fa))) (q (q (w 0x17c41d78b1286d3 0x106406280730b9e 0x1ec09683690e42 0x5ec3b08247080e) (w 0x23423f80230f9e 0x74458b889082f7 0x17dc30b861b094a 0x4b42e78e6883a3)) (q (w 0x8021b4c023048f 0x141c00d8013092a 0x76c1bb82019a52 0x1f3c3a78b011612) (w 0x155c4eb41db8046 0xda4164802303b6 0x11fc611808d0ec2 0x2d8c62541db8046)))))) (q (q (q (q (q (w 0x11a46f383699206 0x275c3858a5514ae 0x76c0cd876114ca 0x11fc611808d03a2) (w 0x2fe44f041db8046 0x16a43598a5514ae 0x8c3e786450e9e 0x250c4a882c28833)) (q (w 0x11a40858fbf13c2 0x30e452a8a5701a6 0x174c2f8863f1a1e 0xf44044855d0e76) (w 0x101c0bb818100f6 0x1d845328a6703b6 0x8c61181d102f6 0xdf2069c08d08fe))) (q (q (w 0x10642f8827304d2 0x101c096817701a6 0x2340e8876114ca 0x76c011847f1846) (w 0x5dc3b8864481a7 0x34c39a8761080e 0x7440bd87cf03b6 0x1ca069c02308fe)) (q (w 0xc5420381ab1626 0x2c041d78c570e9e 0x410a0edc0c50b9e 0x1dec61c840103be) (w 0x173c2e985f10b52 0x1ec12381770c8a 0x9e420042478f9e 0x173c2e985f10587)))) (q (q (q (w 0x101c38a82c90e9e 0x308c3e781db048e 0x92461c8fe483b7 0xdf42e985f117f6) (w 0x155c4eb83af025a 0x7440bd81db0aba 0x11fc04680d30ec2 0x2c4c2f841db8046)) (q (w 0x173c49783af00e6 0x1ec24b8721018a 0x1002062c72f01ca 0x173c2e983af006a) (w 0x76c06284070e2a 0x7440bd80d30ec2 0x23423f80231846 0x1d4416285f0806b))) (q (q (w 0x24bc03a40c58f9e 0x7a412540d39aae 0x1f449786d700ea 0x35cc3cc407580f2) (w 0x3964a8894315ee 0x308c3b081870189 0x31601a847f0046 0xb143a7868f06ed)) (q (w 0x5ee3e785f10482 0x8320e8c8ff1bcd 0x295452b81d11286 0x3fac069876114ca) (w 0x8c611871502f6 0x1f424b808d08fe 0x294a062c0c5006a 0x295452b81d101ca))))) (q (q (q (q (w 0xf444d386b31602 0x29940c383f114ce 0x308c3e780c507e2 0xd4046847f0046) (w 0x1aac0338d30818b 0x7444a84067849a 0x299c52a8a5703c6 0x308c033876114ca)) (q (w 0xd4046847f0046 0x1d2069c0c50bee 0x295a03ac5cf08f6 0x3a3c03a8a551bce) (w 0x125c35987830702 0x74452a407580fa 0x1d452b86ab01cb 0x25444a788ff16d6))) (q (q (w 0xa7c5328a670f36 0x34c1e883f10546 0x8c61180c50bee 0x1d601a808d08fe) (w 0x295c52e8d511df1 0x1c343b08a6514aa 0x8c61180750dce 0x3f9203ac03508fe)) (q (w 0xddc093812f17f6 0x15740bd40c586f2 0x31601180c5075e 0x7c4747805f0585) (w 0x34e68b874b075e 0x1a3c74784a91fc9 0xc0c4d38b09053e 0x1d404687cf018a)))) (q (q (q (w 0x11fc0118c23006a 0x204232881282f7 0x185474c83bf16e6 0x1e6c8068b830ace) (w 0x2f245b188b7128a 0x23ec4818b19169e 0x330452a8a57166e 0xdd40e48a6514ce)) (q (w 0x1cec1d781f104ae 0x34c181817b0aba 0x3141e88299053e 0x1d8401a827f1846) (w 0x11fc3e7808d00ea 0x173c1d740818046 0x20415082a706ee 0xd6011803500ea))) (q (q (w 0x1f3c1a786431c2d 0x79c5fb804e80eb 0xfd2040c7cf0d0a 0x17c2046c6170c36) (w 0x173c69d40c585a2 0x1d1430d833881a7 0x155c7ea85f082f7 0x8042e7903c830f)) (q (w 0x33d41fa81871612 0x5ec046871501d2 0x204044876101a6 0x11fc0118c23006a) (w 0x3174072868a81a7 0x3a448a8f0e81d3 0x1a3c21b83210e5a 0x1b9c0628d410d66))))))) (q (q (q (q (q (q (w 0xfd43858cc114ca 0x2240bd808d0336 0xd43e780810ec2 0x11fc0118c2301a6) (w 0x245435d869e818b 0x295c074ccc101ca 0xc843968377045a 0x1cdc2e78f55086e)) (q (w 0x66c1fa870b018a 0x1d84532817b011a 0x34c37380810112 0x8c61180350f9e) (w 0x190438d408d88fe 0x3161658fdb0aba 0x3582069cef91595 0xc046f340e581ca))) (q (q (w 0x34e52a80d313c2 0x396359838101c9 0xaa20cdc6f713c1 0x34c07481eb045a) (w 0x10dc190872d0336 0x3143598a6701ca 0x111416587cf00ce 0x554611876114ae)) (q (w 0x8c040807d00f2 0x19e23f8035011a 0x379c47d8b3b177d 0x3166608a5513c2) (w 0x295c03386e70e1a 0x55404084450ec2 0xd4046807d00f2 0x19e23f80231846)))) (q (q (q (w 0x299c062819b14bd 0x1c2c5808186811b 0x5ec1fa8a57011a 0xf8c040808914ca) (w 0x308c03383e507c2 0x19e01a847f0046 0x2bec21c81a90291 0x1a140444081874a)) (q (w 0x1d2046c13f0946 0x5241be8bfb0d0a 0x2041f0808d009e 0xb641d283450612) (w 0x11fc3e7803500ce 0xd601180250046 0x411a033c64f0d3d 0x11fc34184730b9e))) (q (q (w 0x101a03ac023006a 0x11cc30d8ddf0052 0x1f3c3b0855f00ea 0x8c01a847f0d06) (w 0x299c2b884a08053 0xdc203ac2fb14ca 0xaea040c0290f1e 0x1f4c2d2844b027e)) (q (w 0x1d603a8416811b 0x1d43598ee3133d 0x154c32285f10352 0xf941f188d70c2e) (w 0xd42d287610102 0x8c01487d30ba2 0x6a40a4837c80eb 0x3dc421f830917f6))))) (q (q (q (q (w 0xb641d283451126 0xd42d2844b00ea 0x3bf401180290fa6 0x9401180350052) (w 0x1a145fb40258046 0x3d5421c40298f9e 0x1a241a98dbe806b 0x2063ae802480eb)) (q (w 0x1aaa062c24506f9 0x2aca069c2490dae 0x112c02640e5855a 0x4fc3e985a5098e) (w 0x5563af808081d3 0xdf204fc09f06fd 0x31e43cb417b97f6 0x66e28582d6830f))) (q (q (w 0x29ca0e8cbd9035d 0x54c0d741db9fde 0x78e4bc8262835f 0xdf20d7c1af1cf9) (w 0x79e80f83ad04d6 0x2b8a0f4c1930829 0x32920f8cad70d76 0x31c0f34201833a)) (q (w 0x9063ae8d6c841b 0x892123c0890211 0x784115424b809e 0x1ee45a042a9859e) (w 0x99e3288266855b 0xaee214842f1cf9 0x115a161c04d0985 0x13ec31642c58922)))) (q (q (q (w 0x2074596850285b3 0xc061a68d4a85f7 0x2732181c68f1e89 0xfda18ac9d11696) (w 0x10da1b8c33b0096 0x2a9a07fc43b01fe 0x108c55643759882 0x290c6498a28877f)) (q (w 0x5441e643f59582 0x10f47aa8f6504f6 0xcc65d4151886e 0x9ee1c288068067) (w 0x12fa1c2c52b1f0d 0xf2429583850b62 0xfde2348a9e879b 0x1ca2200c23d0d45))) (q (q (w 0x94a15bc2b70d72 0x704103441784d6 0x3f92211c2c10833 0x8b40334429883e) (w 0x1b5c4ae874a888b 0x11961fb8aae88af 0x292a239c6eb1cd9 0x3f2a23dca79104e)) (q (w 0x279223fc9c317aa 0x1f143c884878bca 0xeec3e38790892b 0xa5414c8376892f) (w 0xd146a944a18356 0x14c429d86448947 0x12a62488f8c894b 0x12ce06f819d1a0d)))))) (q (q (q (q (q (w 0x32b225cc4591959 0xf3422c851104a2 0x34dc2a885a70986 0x10ac0088be51a22) (w 0x12c16982c7085a 0xc241db83a517ba 0x298a1e6c34d0966 0x12c60a8109063a)) (q (w 0x6407644b3869a 0xa9468b82630932 0xc7618e820700fa 0x19d459c8551098d) (w 0x12c07d831d03fe 0x154425c84c281f7 0x19d459c8b0d1a2e 0xe940e281ff0ce6))) (q (q (w 0x39c5ee8be5076e 0xc2421780fb0772 0x77410a81a9033a 0x12c1a68c430616) (w 0x9443a98cac863b 0x12fe22c83c90a22 0x130c29c8d171fd9 0x2ce43b28551097e)) (q (w 0x9043b444bf840e 0xc7425f81fd09f7 0x10bc5f280fb01ce 0x2f7402581a9033a) (w 0xee41db83a51886 0xc2c10a81dd0612 0x12e2073c4b3069a 0x154433b84c30e2e)))) (q (q (q (w 0x12a401d40fb8926 0x2f7407d815d01be 0xb4c18581dd1886 0x34442168be5058e) (w 0x39c114842b0212 0x3ee1a683090096 0x380a18ec0e309f5 0x3b400c83cd16fe)) (q (w 0x3ec18e815d0eca 0x77420e842d17ca 0x4241638c430616 0xc2407382290856) (w 0x3e321dcc04b069a 0x1da4070803b091e 0x3ec18e815d0772 0x10b42158be50212))) (q (q (w 0x7740738229058e 0x12c184830b1886 0x7e4113403b869a 0x3ee07680e783ba) (w 0xc767b28f8900c9 0x131c26281a30a12 0xee61a6804b1a6e 0xb1c1148b910869)) (q (w 0x81a1e6c07d00f2 0xf341148435062e 0x3fb4343803a862f 0x3e42d5834d17ba) (w 0x10b61a68bdc883b 0x35b207cc0f90075 0x3e220ec41d0b56 0x130a07cc41d0d02))))) (q (q (q (q (w 0x10be249841d8aa2 0x7fe0ff82c70451 0x12a67b2871900c9 0x32426384c50a12) (w 0x6740398d370922 0x7ec07c80df0302 0x1ce340834d0096 0xee4060876701d9)) (q (w 0x7fc039815d0926 0x3e41a6804b0d02 0x194166831680e7 0x37e052846f1eca) (w 0x57407682c7079d 0x29406f84c5091e 0x30406480f701f6 0x1cc07c834d0096))) (q (q (w 0x1d7422d40df8076 0x784285806481f7 0x12c03d8e7901e2 0x34dc064807301c6) (w 0x3e41a680df033a 0x57400d8ecc82bb 0x37c03d819d1a22 0x37e03980f90096)) (q (w 0x5760ee83bb1f45 0x130218bc01b005d 0x12a418b83b98a16 0x11bc1dc43178302) (w 0x12a418b80a50773 0x26ec57240a58302 0x1ee45a78d5b04a2 0xeec2bf8439119e)))) (q (q (q (w 0x1a603485ed0ace 0x1a410b8b770bd9 0x3fb2034c01b155e 0x144c0348cdb07fa) (w 0x294256849908aa 0x2b406484a900c6 0x6040ce81831a6e 0xd34025807b00f2)) (q (w 0x2a4343807301f2 0x32034c0df0d12 0x2b1455d85f911b6 0x39f4006c1890352) (w 0x35c1a6804b00d2 0x37c344882d01f2 0x143c621406980e6 0x1a4052c0cd0b16))) (q (q (w 0x3e4052406981f2 0xd340068d36814b 0x1a2441680f901ae 0x1302006c07301be) (w 0x1d947f640a9891e 0x87418d843481f3 0x3e210bc3bb0f5e 0x85c344868700e6)) (q (w 0x29400680c901ee 0xd3406f806901c2 0x2b3c0fa8ad6801b 0x68c69b406995ba) (w 0x2961a680c900e7 0xeec1dc883b00c9 0x334052815d1c8e 0xd34006810f0182)))))))) (q (q (q (q (q (w 0x1f1c3b440df8096 0x12441dd80ff0f72 0x123c00a8d89058e 0x2940ae8e47033a) (w 0xd3408780c1019a 0x38600683010096 0x2b9456e8c9d159d 0xfb45c88d5b00ea)) (q (w 0x11f45f080e107a2 0x123c00a82c70922 0x5747238301033a 0x43c06080cd014a) (w 0x1d6006804b069a 0x244407981e101e1 0x2f6a070c2410046 0x38403a8f270546))) (q (q (w 0x123c00a82c71b12 0x6745f080df0922 0x57472383bb0602 0x43c06080cd014a) (w 0x1d6025834d001a 0x4e0ee81f70025 0x2aec62085f91971 0x2f8406fcac5155e)) (q (w 0xd3408780cd015a 0x3418081890096 0x10cc78183f881c3 0x1a243b08be50576) (w 0x6741a6804b01c2 0x38603e800d0602 0x3ce0f082cd0581 0x124c263855100ca)))) (q (q (q (w 0x3de052804b0d02 0x7842478f8d00c9 0x8a416081c1007a 0x8c41680c1014a) (w 0x2f841a6810f019a 0x3e607b800d0096 0x1942a8850f0991 0x8c41680f9059a)) (q (w 0x3340528be101c2 0x12c1a6800d021e 0x3b6473c40e181ee 0x37a07bc023105a) (w 0x784032855b01f6 0x6240568e7901e2 0x124407b80151b12 0x3840ce8013007e))) (q (q (w 0x2f8405280cd00ea 0x12c1a6810f0182 0x37a078c00d0602 0x3dc07880f98d12) (w 0x2945f0803f0922 0x1d40c480cd015a 0xc040ce80e10026 0x12c1a6810f0182)) (q (w 0xaa4032403f801a 0x39e426282630a12 0x3b2a078c0f900eb 0x33434081ff002a) (w 0x674025834d021e 0xfc070800d0602 0x8c416807481ef 0x38401f80f701e2))))) (q (q (q (q (w 0xc0405680cd0312 0x12c0878be1014a 0xf201fc00d069a 0x156c79384c308de) (w 0xf61a6804b05a6 0x20b401e8f8d00ed 0x37c2d5804b0482 0x169c2d58101063a)) (q (w 0xd34009803f0b42 0xf403240758096 0xf61a6804b0552 0x16842d385ab01bd) (w 0xc141604077807e 0xd3408482c7079a 0xf446b800d0096 0x1d403b8241105a))) (q (q (w 0xd34009803f0b56 0x144426140138096 0x364c40c855b0e9a 0x20b406f40758452) (w 0xc74163807500ef 0x12c00980c10022 0x16842d385ab069a 0x108c1144011807e)) (q (w 0x2062009c34d0096 0xfac100407585a6 0xb040098305014b 0x169c2d5807700ea) (w 0x42403c803f0b42 0x34025834d033a 0x3240d18d0681bf 0xea070c00d069a)))) (q (w 0x16842d385ab00ee 0x1f5c61240f1807e 0x7043b28305007a 0x1d411480130582) (w 0x16ac1a6804b00ee 0x4403e85a10b4e 0x40406080e101be 0x8c03f01e2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1035948325047058485),(4,15089733908562725355524),(5,1153060608667066549),(6,7416460411876467220631),(7,210015244476478),(8,41875347319145434622719681823663980564),(9,4706088541220902511881684694409369),(10,113262785314974),(14,841824919413302203403563302918),(15,1144037462735388731),(17,1121522766086627540),(18,1144051209986597076),(20,1121528813467279513),(21,954848893111279762),(22,12080996517),(23,14228693186),(25,23575750718061234689818640),(26,77378779596217534916264096),(27,1585320401456832537),(28,1139516821147672730),(29,70125113998060368600178836),(30,328070753400917054265899376729178722476178),(31,7969898769482647937177),(34,1720444883825385569),(35,145140366901257),(36,3615944689498932527129),(38,11275534473),(39,13423018121),(40,4611956265194912890900),(41,1342130966160039973),(46,15089778950057228369924),(50,13691617436),(51,13355938164705535516714),(52,13208985781440727531558),(55,1724948482781519894),(56,14942214005766452543494),(57,534850852614991881575043637396),(63,131954281685163),(64,136904634491092),(65,3925396678335115588948163741735607855342567428),(66,235853767778384),(67,16711630906),(68,13423149193),(69,864779649745649816),(70,616564265748172723577484288193),(71,633898146676441619514552549552),(73,188022796754963),(76,10182981076687983411221),(77,196819964190787),(79,8633932013241286017178),(81,1914091971288031279),(82,58337607596433072645726361),(84,65289669037080275546824840),(85,4685954936513512513558),(88,8892389092256921264297),(94,10182836931263069331474),(95,10182981046451145187346),(98,846779545894019226),(104,616566683710492424974672396448),(105,1085498367852109997),(106,14093884486097931083823),(110,1252017190694215698),(112,7416460411876467253401),(114,12544930000986281328693),(115,70124486763725866201800840),(116,75264192573685146215563457),(117,6715326496243998425235),(118,100066162565266),(121,70125113998060368868745369),(126,77380439969805807834153032),(130,977384485380456601),(143,7464758664006427670311952148135984),(149,11585118260682169860122),(152,1585320401457127455),(156,1558297154224300058),(159,1121523865665151129),(160,58487999441022645152368058965877112836),(162,15975150601404246343700),(163,1008911880453079195),(164,116558635663509),(165,25703391252),(167,77378373745326615895974037),(168,633901471185425953764293410992),(170,16711901396),(174,626461740068100451349329838226),(175,193520556580895),(177,210015244001311),(182,136904633729126),(183,75263491403740715653734536),(184,1072084487135500449676905406486),(185,1153054011328929968),(188,9371954905724360646741),(189,846779545558491290),(195,572025879535534140),(203,126037305911864475186274386),(204,130306356609221),(205,131956429430990),(213,864788446912544936),(214,1008894837821505688),(215,554662426678488039832308359304),(216,1008911880453062808),(222,9445854494552153727129),(223,1769969080590188548),(226,102266125508775),(227,594281949282328007343008653374),(229,106663836426386),(232,8265006137317552038046),(236,10773132750418941878306),(237,93095774477393747963609190),(241,4868352778576129060271875627196552),(242,115465402853035463007666207),(243,7527113854721228750996),(244,96717644530288698296041501),(246,12986944728737795006495),(248,138555110015085),(249,1324083581899038754),(253,70126220762172394527023240),(255,70126220802706440843501704),(257,1035923583082487970),(258,1724979824500383851),(259,1035927981531652258),(262,64382827008333724781854867),(263,131957100298349),(268,1873567270283255867),(271,101716705083529),(279,4868357730335105457028974793965638),(281,93090424327064095132295193),(287,6369414459848786694579663816376346),(288,255),(289,1157562006049824932),(291,60453080139243292447654036),(293,70125077028004430244774040),(298,15533113373252083974226),(301,1720444883556851791),(307,56631157612594),(317,973043842867233055622014566404),(318,103672178248993835454210130),(326,187473309876274),(327,63140905975311754404091089074960515076),(334,2039934),(342,1148557008972718273),(343,7768477352751632656515387906719748),(346,11363464596172608577555),(347,13577312605488443564077),(350,11216124826914795126824),(351,11216124835161333678124),(352,70125113998057619821199513),(353,70125372288515545213763736),(354,1040442578087477443),(356,7084405511049885106344),(362,1080961229026328744),(363,1080987069898670284),(364,1585320401457225797),(370,163425616528745694349412581380),(381,3320792278522405650501),(385,130304276013204),(392,1080992568865448047),(394,1333164457022914577),(396,824258248618221716),(398,61662338072320388378099860),(412,75263934175138629668774024),(414,563003834994491442),(419,8301940156211544694937),(427,614082641869839596455638401188),(428,102266796671027),(429,633898146602654634422681567400),(432,188022797279302),(436,23958560836),(438,846777347407683748),(440,72846340826355751168843929),(441,51682751332372),(442,1531347032836145172),(445,7527140881267734954138),(450,594281344819616400200514977928),(453,103366643802266),(458,11363487114170745593876),(465,1541621604640814286542195166150660),(471,112162871140533),(474,210564866203708),(476,7969916788280344993928),(479,8855446078258770772049),(483,69827377897575),(484,14228742341),(485,9187514495925509226520),(486,574462515836017383675710931080),(489,1540287703919845449),(495,193137991266184144307630505990),(506,107603032030833776471711840),(507,136352864313413),(509,76775645018635407004860542),(511,38365834231082217119950820412246909968745502916612),(512,60153611234756722313895573175625154594),(513,563003834994483253),(514,1144028117624897718),(516,1873567271155982406),(518,12986944728736788373565),(523,1053937981793280162),(524,1035927981531652261),(526,70125335413043445706031240),(527,12148048029),(530,7121258459103539544200),(532,9187433415194600308882),(534,9334921795542260588692),(535,70126220865768382243831944),(544,188022797148227),(546,13356212885382383886439),(548,326709956828387455570597242065455250464862),(549,9445854480807251943593),(550,210563389628466),(551,128451984265228652957433923),(553,119860593516741),(555,9445818464107142906029),(559,3791242392715865111832347824879312316426928132),(562,136353670561861),(566,11953868503918762827842),(569,1630372891680661578),(571,112163609419970),(572,116561924366530),(573,74960263815619088436625428),(575,58035302350051717090877534),(576,945882908765365463143800045599),(577,4685936919366223913033),(579,139103321956533),(582,12027736546106405347394),(586,1139547610761928885),(587,1139547610761666741),(588,126457663250626),(591,27985420396),(592,7084396503850630348968),(593,1121513418157105309),(594,9445809449759787311264),(595,9187564045975026213039),(596,505137873709823067874733064348),(603,954852741670437013),(606,77380587593332631518388400),(615,1932097572764778528),(628,3679793117220088994813703430062510863804751891),(631,14228717765),(641,1486237360290619461),(646,1121528811856863385),(653,38387564223372725196677199),(654,17047150718),(657,562167573919715776909369585446283225726982),(659,16712073328),(662,8560262141533687939208),(672,1603350193397932105),(674,1585320401457225801),(675,1585336895406874701),(677,12396644407632502292552),(678,12396716465226540220488),(679,446469076539516715548335977590522587971590),(688,633898146602654643219580125360),(689,1139547610761666747),(693,68726657818669),(694,102761830983068566870712357),(701,126034132639500296744484900),(706,52178243255081260602010120081843200026),(730,1715923141182242890),(731,17),(737,2892123),(738,38387342839920894138794054),(758,138553499271380),(762,9371846809432397455445),(772,188023401308239),(783,1144019870682701883),(784,139653010940122),(795,77379554359467530467483801),(805,1751954682080706564),(809,1531270608053510173),(810,7),(811,1751943139087859728),(817,23891640325),(819,486442641329111076),(831,1116998272784769085),(838,103371644034197785479462970),(839,1941693),(845,229253677752355),(868,208915598319661),(872,2515296122368746694291070814126084),(876,1139516820879220884),(889,231452701007907),(890,1603343596663513133),(898,572025878461554747),(905,76171477274750967472357444),(910,1603407919570575428),(918,579420018833505913784975048760),(924,572025879535648830),(929,846777897163399321),(930,75264524615086169031884953),(945,1486240109874995269),(965,9187564039926101622980),(970,1085497818096558293),(978,188574633304117),(979,1535786853473886249),(985,1067459227311104173),(987,918840439406518426),(990,828762940978290711),(992,1720444884026376223),(1007,14351864145614343290884),(1009,14499438098204019703812),(1011,14647012050793696116740),(1012,14794586003383372529668),(1013,14942159955973048942596),(1014,14794631044877875544068),(1015,15089787958356128956422),(1016,9335137999663073337517),(1017,572015983461122086),(1018,187473309761572),(1019,38387453497865138430500917),(1020,3547457),(1021,486442641329258546),(1024,1144042955796766823),(1025,3350793),(1026,14315015698961427202052),(1027,14499483139698522718212),(1028,14610163604140780027908),(1029,14794640053176776130566),(1030,14942204997467551956996),(1031,15495535255487798001684),(1032,14351918195407746891782),(1033,1582216129875072045039775274549252),(1034,14610172612439680614406),(1035,14646976031894496624658),(1036,138555110064358),(1037,72844901930781155104465056),(1038,1459212463790161989),(1040,3252501),(1042,3350805),(1046,136355080093915),(1047,3449113),(1048,2793753),(1049,1541606744221375002852857072451588),(1050,3219739),(1054,126034132625999394608021571),(1055,233103042428978),(1056,15532464787827211018276),(1057,8855301947122877587520),(1058,3136315827835799674905),(1059,231453774987314),(1061,1541591888941272553707278082113540),(1063,3252519),(1067,3449129),(1068,15532644931812305838116),(1070,3186987),(1071,3219755),(1073,1720568580225638479),(1075,235302065684530),(1079,3514711),(1080,3514715),(1081,3547451),(1083,3416373),(1084,3449141),(1087,819738698890780713),(1090,3383611),(1091,3416379),(1093,3383643),(1094,855786745685713044),(1095,5),(1100,3984938119419493163028),(1101,3416411),(1102,229254751731762),(1103,3219787),(1104,10441334570166161858626),(1106,3219781),(1107,3252549),(1109,1153060604975882388),(1110,3252551),(1115,3514697),(1118,3318091),(1128,3579091735398232530973),(1129,3449173),(1133,188572754493472),(1136,1544791303614152742),(1138,1144020968852832382),(1139,136352462291090),(1141,842274297536159913),(1143,69825901248591),(1147,3514721),(1150,3416421),(1151,3449189),(1157,197370860912702),(1160,16980336812),(1161,3416427),(1163,3481963),(1164,14647124667723489001476),(1166,196268530483268),(1170,3481969),(1172,227055728476210),(1173,59152836567704570843141095777907113990),(1174,1058468521871622306),(1176,8486457146990639546420),(1179,5152286700545276938076911628435538),(1180,873798943896707223),(1181,1121498024120844312),(1183,463917496366866482),(1184,567654461237064957555437951453100645679110),(1189,8744810636617775857818),(1190,1342104577746755623),(1196,7220805245081456353340006162628614),(1199,15121510078609214046209153087049875460),(1201,104466155413658),(1205,118761551593629),(1207,231454110531634),(1209,231454446207044),(1212,126457663250629),(1214,72846340934460285912662152),(1216,520014602124716410713876761488625781227524),(1217,517250301749753892078388006708163721084932),(1219,1531273906789720089),(1223,572019282264440900),(1224,65289853509024612403929224),(1225,3137899),(1229,27985420395),(1233,195720318378052),(1238,1585320401457127453),(1239,1474612),(1240,869298094726373546),(1242,13355951675504417628234),(1244,139104395993269),(1249,14094177265709348806750),(1251,1612358492768493606),(1253,76473450484245892672528553),(1255,1139539911898521773),(1259,113261912899742),(1262,141304224751680),(1265,2064508),(1266,139101912670389),(1268,255037108223340089959562477572),(1269,1085496717511090332),(1271,75264524574546076341141640),(1277,4685954936513512489010),(1282,42540448193913860576739585414705561773),(1293,12544632748019657908306),(1302,1135039059707551847),(1303,12544632748019657908275),(1346,72846340934452039373889689),(1349,199567937781810),(1357,1062978718233215141),(1396,8892344075503443386521),(1397,65288746528717261354745992),(1398,1878102211830980715),(1399,3121509),(1401,14462598659850004201478),(1402,1582191371073917402547305542893572),(1403,1711436585125814325),(1405,869299194237984922),(1406,139104127639708),(1409,1541626551262151142884897198227460),(1410,1891581669866717246),(1412,138554371817629),(1413,959370087072440473),(1418,1121513417821560985),(1419,56631157760073),(1420,3481957),(1421,1603340847549161539),(1423,3481959),(1424,1630363545428901930),(1425,3383659),(1427,4612181473215237333045),(1428,1860040527677186101),(1429,1630365194897940522),(1431,1342104578082299938),(1433,4650170895791675062601245092696206872808742916),(1434,195720318345252),(1435,1603335349118509092),(1436,113261375971486),(1437,3383655),(1438,562982392772861988),(1439,1153060608667033781),(1440,1153060608600088769),(1443,3137879),(1446,195719982514212),(1447,3383679),(1448,139102516650165),(1449,3416405),(1451,71335294308875746953150634),(1452,25692699261632521009700884),(1455,208915598417965),(1456,3615944689499939045396),(1457,3514709),(1458,139101912703165),(1460,14093884482799194873915),(1461,3416445),(1462,31132865413871204544430121),(1463,208915598417979),(1464,1531270607113986073),(1465,22817710085),(1466,4685981960860928294960),(1467,1139515171880214682),(1468,77380144655278989221634208),(1469,4685896368825286697001),(1470,227057674633295),(1475,139104396091548),(1476,1607825203843858440),(1477,210015244394575),(1481,3137889),(1482,210015244525630),(1483,1612358493171146790),(1484,196819494158374),(1485,196819964190790),(1486,1612358493171146822),(1487,3121493),(1488,1715924790650994720),(1492,846777897163530409),(1493,4611956265194912890916),(1494,1603350193397997645),(1495,1720444883556876367),(1496,9445854489604955480217),(1498,4685981960308353646633),(1500,210019539738721),(1503,1612349146651181129),(1504,1612349146919657545),(1505,1720444882952659003),(1506,495452589564436548),(1508,3383639),(1510,3449175),(1511,210562785624134),(1512,4685936918815662743614),(1515,25703719020),(1516,101167217778845),(1517,76473450290568017609162921),(1518,1139516820946329748),(1519,77380144799411770624311449),(1521,139104395944129),(1522,1153058407294771353),(1523,130307833209004),(1524,139103993340097),(1525,136355617038435),(1526,1153060609002741948),(1527,139104395894977),(1528,57491281268285435705404506314727538692),(1529,486445390309769289),(1530,68726389317673),(1533,11476992165),(1534,208915598417973),(1535,209462670016532),(1536,196819494387719),(1537,1540287703718445129),(1540,1531270608053510169),(1541,186922681409561),(1542,11363460092572981239833),(1543,7343049350197241128486661276581930),(1544,16118471665027722502496899308154044420),(1545,1711504210326356093),(1552,1751945887061426180),(1553,139104395993275),(1554,77378373745326066475860128),(1558,210015244632161),(1559,1720444884228071521),(1560,1612358492499599401),(1561,1612358492768493638),(1562,226506643882020),(1563,210563725279268),(1565,1724175665335251888982071854546948),(1566,202317723713553),(1567,7527118359970660556956),(1568,22817710100),(1571,193520556793936),(1572,1585329197751689289),(1573,22817710148),(1574,8892393620597372223599),(1575,1135007170179244135),(1576,13577312605488510672937),(1577,68623971403460006133080992851739852804),(1578,1585320401457127449),(1579,8670956115124821647541),(1581,441404446032314418),(1582,3449191),(1583,3137895),(1584,1585329197751713865),(1586,1720444884228038750),(1587,1603340847884443689),(1588,959370086870974611),(1589,1558330689530323026),(1590,1612350796187099206),(1591,11363464596172608782377),(1593,563003286043983904),(1594,572025879535640670),(1595,572025879535648862),(1598,1724940787072729168),(1599,2892119),(1602,13134928556726881714274),(1603,14094393462680718401630),(1604,8670888555083097137327),(1606,4058747620860099182662),(1607,4058747620860099182665),(1608,15385354707098933878834),(1609,1603343596931948585),(1610,196819964190793),(1611,1720444884026400827),(1613,4685981960310501392457),(1615,4685981958111276711986),(1616,14094177265709348806766),(1619,846777347407716521),(1620,129758144053359),(1621,1891580569482674205),(1623,103371791662200163794763798),(1625,1896067125874008089),(1627,441399498229973028),(1630,495455339551440964),(1631,32644797429120939409686569),(1632,15705358435),(1633,14315177848892333588552),(1634,102266795630643),(1635,441399498230013988),(1636,186923084324937),(1637,1878054926186668085),(1638,77380661380308926557708457),(1639,12986944728737325310021),(1645,16980385964),(1646,16980287660),(1647,210015244238879),(1649,1612349146650714147),(1650,12544740833311136612434),(1651,113262516879511),(1653,196819964190758),(1654,72846562326919315621159088),(1655,119860995194963),(1656,7969898771128894758983),(1657,1736788),(1659,123156108107928),(1660,1035932929870848162),(1662,1720444883825385566),(1663,14093884488297558581339),(1665,208915598368797),(1666,1085498367852232860),(1667,60755311598650549368701076),(1668,8892402629444485013660),(1670,1153060608667033787),(1679,188022797328454),(1680,188025011920966),(1682,1720444883153936415),(1683,208915598319645),(1684,1067481766225600674),(1685,1071986469458534605),(1686,1139539911093215405),(1687,1153060608599883932),(1688,132507057873052),(1689,122608164495519),(1690,15532428756830967447588),(1691,65289410679062857581273236),(1692,1062978718233223341),(1696,9445818463007429746864),(1697,9445818460807802511536),(1698,1153060609002922172),(1702,96717644530288698296016921),(1704,128655075287149),(1705,959372835851509917),(1707,1071985916682657955),(1708,8560293671679284551816),(1709,139653010899039),(1710,4169428084752600703049),(1711,188022797328406),(1712,230905831325756),(1713,1582171564033141253508066162376710),(1716,1878069769795158066),(1717,4650170895791857596858224038117881882857226244),(1719,186922681647181),(1721,9371999958213174616116),(1722,17047691390),(1724,13758939331),(1725,1116998264529788969),(1726,563006582632587305),(1728,21103076649220553042591711637287256068),(1729,210563054059570),(1733,16711843924),(1736,4683302148164747874172463977097869418901323780),(1738,4605253625684767295239665535438140985753780228),(1739,235851754487888),(1740,4382515672016318803437522207894360869488869380),(1741,1703910586891928834940339568640004),(1742,11806208975238511067165),(1744,1139516821349032106),(1745,2089281327771039405301756061679620),(1746,945890769034245210117151350866),(1747,1878054926790713394),(1749,4685981961960171511881),(1750,117572721930475793989894150),(1751,16644915299),(1752,11363577187812560371741),(1754,2080894),(1755,9187564034978299257016),(1756,1657386792662081613),(1758,230905830973493),(1761,231453775011890),(1763,188022797279254),(1764,1071986469458256035),(1765,68726054101069),(1766,96718677547956825762471984),(1767,16912932988),(1774,186922681409555),(1775,9372022455321329320094),(1776,13208364209366475989071),(1777,186923084324884),(1778,186922681647171),(1780,11806208974138999431207),(1781,11363464596172608692259),(1782,1835104),(1784,193520556564511),(1786,188022796804115),(1789,16711598182),(1790,2039910),(1791,209463475421216),(1792,1117021365884412015),(1794,188025011920918),(1795,196271215050812),(1796,1720444883825385534),(1797,1376296),(1798,136353267695774),(1799,229256563482677),(1802,103371644034197779305365586),(1803,1121528812863496361),(1804,1785946),(1805,210015244574799),(1806,4685981960310501056553),(1808,118479416146543790858043398),(1809,1603350193733214249),(1810,93091900048575592447320089),(1813,12986944728737795022879),(1814,12765570287405265018909),(1815,7121298996997744017558),(1816,1387139475112747028),(1817,193522570109008),(1818,2031847),(1821,96718751479049958145302553),(1824,136902218104978),(1825,9187325324954648723604),(1826,9187325324954648723613),(1827,13020446866),(1828,981888085410529426),(1829,123156108132504),(1830,12618608884295005880402),(1831,1153060609002479789),(1836,210015244632155),(1839,3137883),(1843,136901614280841),(1844,112162938249370),(1846,1630365194897940554),(1847,1139515171880214698),(1848,77380144857966264442167465),(1849,837769594638180413),(1850,869298094457921684),(1852,70126184012814281074090120),(1853,107605761446326966176481300),(1854,65288783480752204265234568),(1855,572011034853228594),(1856,197370860912737),(1860,14462751801482010001480),(1861,25502392397),(1862,195721459228708),(1864,1585320401456848921),(1866,1540300897052254233),(1867,563009331411722281),(1868,208915598417949),(1869,14094852773211955413023),(1870,1540300898462031945),(1875,1612358492500017231),(1877,1720444882952658975),(1878,1720444883153985567),(1880,572025879535271996),(1881,1616862092597116990),(1882,959372836119945369),(1883,1720571878760570927),(1884,188572821504050),(1885,195720317820963),(1886,75263602201309745218134152),(1887,6491123774564741343056225133461536),(1889,1711436585125765173),(1890,1720444883556900943),(1891,27985092676),(1897,29319919496391667548069913),(1898,4169446102448839639090),(1911,563009333626552370),(1916,495455339551563849),(1917,14228709573),(1921,1121499673456353443),(1923,14094852773211150008351),(1924,38387453497865138430525490),(1926,4686036005156035239995),(1928,10404224894390134603803),(1935,25569173572),(1936,77380144655277889710039200),(1937,77380144848943669944123561),(1939,72845197051658138817970329),(1946,860289794953273506),(1948,4685968447312394436646),(1949,15101239468),(1951,1139541563380416668),(1956,11363487116369768685587),(1958,14698586284),(1959,2210970833029067331860461986643972),(1960,563010433741979690),(1961,139101912670395),(1962,112163139592379),(1963,65893504672012992762839186),(1964,1153060609002741941),(1966,1085497818096607445),(1967,1139547610694721729),(1969,1153060608667197621),(1970,112163139592373),(1971,77380439852725414145786025),(1975,72846488553457668425375913),(1976,1080961229026295973),(1978,633898146676441610717519790248),(1979,34156213169748530847621156),(1980,139654621560927),(1982,869298094726373530),(1985,4169459615445604016169),(1986,1148557009375371445),(1992,72846303896839356083912840),(1993,77378373727311667630825632),(1994,13208350698567593484326),(2017,869298094457921700),(2018,918840439138066596),(2029,72846562344933714600403120),(2031,9372063014105919160488),(2032,572025879535296571),(2038,1144052860462170342),(2050,1121524412468011156),(2052,959372836052836505),(2057,441399498229973042),(2059,15385080012813586153514),(2060,4685954936513512513586),(2070,9445818463006825767088),(2072,855787295844212909),(2073,855787295844212911),(2074,1540287703718469705),(2076,954862088324022309),(2079,12581715396147586777170)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2466517 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d610a80a5040d 0x1de5578f7906e5 0x1d943df8ccd0025 0x12ac40c82d300ee) (w 0x16ac008847d095e 0x4601f85a10b4e 0x16842d385ab00ed 0x72a009c03f0482)) (q (w 0x3c9c01e82c10036 0x3841a682d30d0e 0x4c23e82411fda 0x424060803f0b56) (w 0x12c1a680110312 0x123c20e4011801a 0x1e02009c46f002a 0x2b8c36185f91bfe))) (q (q (w 0x20b45628add1576 0x341c0c4803b0d0e 0x341a68011015a 0x4601f85ab0b4e) (w 0x2e1c4e5850b0bdd 0x16842d3868717c6 0x4a03bc0e1007e 0x4040e583cd00ea)) (q (w 0x441dd803f0182 0x7741a6804b0452 0x38416081e100ca 0x1d6008834d17ba) (w 0x2963dc83ef0871 0x2943b483eb063d 0x391c0098105042a 0x10b4060810102ba)))) (q (q (q (w 0x1d416682c700ca 0x16ac006834d0096 0xeec070803f0b42 0x1e7c57240138022) (w 0x159c2bf88cf169e 0x356c29e8cf30dce 0x87421f87b90c42 0x5405683bb069a)) (q (w 0x10d41e880c11c8e 0x5426f8105043a 0x391c08083bb069a 0x2b9200ac0c102ba) (w 0x2b5c56e8acf0892 0x2bf427186a880eb 0x356c03d871f00ea 0xd3400a882d014a))) (q (q (w 0x391c080882d0776 0x1d200ac0c102ba 0xa7c1f68d5b1e7e 0x541638435054e) (w 0x20b41dd834d0202 0x33e200ac34d17ba 0x10940ae84a906da 0x194060810103c2)) (q (w 0x12ec2578015063a 0x441dd80770026 0x169c2d5834d0096 0x46070803f0b42) (w 0x4e008868101e5 0x16842d383850589 0xfc02580110d02 0x7ec01f85ab11ce))))) (q (q (q (q (w 0x441a6804b0d02 0x1d623788e6802b 0x1d400a849111cd 0x1a040fd803f0b56) (w 0x194008834d0096 0xea00ac0e10026 0x4434080150182 0x1c3c288874c802b)) (q (w 0x72a01dc55b085e 0x424060803d0922 0xb0401d8b39033a 0x19400a82d31f22) (w 0x1a040ff81fb0026 0x12c00680e10022 0x1a3c7b1400d869a 0x1e441d98cda8023))) (q (q (w 0x2b2200ac7c50027 0xee5618abf18ca 0x3aec12f820b1095 0x336a01ecb350e52) (w 0x38ec528403f8db6 0x296c51b8a0114a6 0x1de41880f480eb 0x2992052c56719dd)) (q (w 0x187c52840df9aa2 0x3c61e8837701c3 0xdf41bb817d1bbd 0x294c7398a6481e7) (w 0x2e545a3836081ef 0x5340bd40f98c02 0xec43c88b87083e 0x3b1c46e40fb8f86)))) (q (q (q (w 0x4161c3827a81ff 0x35820aec381030d 0x3a045df417b90b2 0x68e28280648313) (w 0x36aa0c1c1830221 0x365c4aa41cb8dda 0x18041208a6683eb 0x25e04b8d6883ef)) (q (w 0x2f4178864b1139 0x20143f68823012e 0x15f4132814309fe 0x2d4c2b487850f02) (w 0x1be434e409796d6 0x54c04541fb89aa 0x39e403d8d590c8a 0xce403d80d08117))) (q (q (w 0x1d8409f81a90e8a 0x118c4a0879681a3 0x7fe05b857e827f 0x2a542b485fb1da5) (w 0x29fc2bc8a0702aa 0x882100caa3147a 0x17ca016c02d00fe 0x1064115407f82b2)) (q (w 0x39e43a38f270417 0xd4c0d7807b00f2 0x6be2d1804b17ca 0x25f210ac7cb1a89) (w 0x275a10bc5a50d06 0x1d7c0d7421d8ec2 0xb6c5b641af8d06 0x87610e8e0c8457)))))) (q (q (q (q (q (w 0x946169868719d9 0x97e2af8687098d 0x153a01fc03f0025 0xf043c842638086) (w 0x226c5a78da484cb 0x369213dc8f311e2 0x39ba151cb4f1116 0x12c75e42a99eae)) (q (w 0xb062bf83be8577 0x18b416085ab0575 0x9ac032850f0a16 0x16f408a837d17f6) (w 0x2b418387c30f8a 0xec41a583090192 0x253c44d895111a6 0x2a9215dc95511ee))) (q (q (w 0xdd215dc2bb1882 0x3922160c95111a6 0x2c2c0aa830717f6 0xec41a583090182) (w 0x12c23e83b8858b 0x1d7c3b683fb06e6 0x3c0c0f088e500ca 0x2b41838d5b058a)) (q (w 0x1f0c18480c10192 0xec458581551566 0x7863e287b50696 0xde2154c3b10551) (w 0xb16099838b080e 0x2946ad80ad0575 0x2c2c0aa87b50f8a 0x234c1d8834b0612)))) (q (q (q (w 0x1f1405682c112a2 0xec41a583091616 0x138c35486e70f2e 0xb1403c825315fa) (w 0x1ed43b081e11ab6 0x9ac03287c50f8e 0x32415481c31c82 0x3041838b0b02aa)) (q (w 0x7861d8834b0612 0x1940f085130f21 0x32406082a904d6 0x2c2c183830902aa) (w 0x390a0f0c3b10696 0x19421481570386 0x144c724826f19ba 0x3912137c3b10f22))) (q (q (w 0x29c45542a980be 0xaa469780651296 0xec43c88513002e 0xb062eb81548577) (w 0x390a137c2bb04de 0x70c13582a90056 0x9ac121402b8852 0xb04724802b19ba)) (q (w 0xae13781e10762 0x295c52c814b001d 0x3124246414b94ce 0x65441b8a13115a) (w 0x18bc28c811d088e 0x311c0af85bd0b76 0x226c47b858d135a 0x25444a78955179a))))) (q (q (q (q (w 0x15bc2de4243801e 0x253c44d8bb5144e 0x71c52f8a61185e 0x101c03e84ed0d5a) (w 0x79c07981150252 0xccc031827904d6 0x31a41848e430692 0x3ce00c8017018e)) (q (w 0x296c052824314b1 0x2441ae80f30ec2 0x223472140919ab6 0x5c1d88b77014e) (w 0xccc53340f38056 0x286a0e3c0c70612 0x299c47a833311a6 0x6540e38ab30c5e))) (q (q (w 0x2b2455e8a190ade 0x277407983d10122 0x1f0c3e381e10762 0x1ed41608d5b0056) (w 0x17ba048c26f0f8a 0xec4721806300be 0xac00b826f0f8a 0x1d840a541c78582)) (q (w 0xb043da81c7015a 0x52e07983d104de 0x78c0e3c07d080d 0x162c10684770252) (w 0x399c3bb877900c6 0x31c1848e430666 0x24433280f30296 0x1f0c01580170032)))) (q (q (q (w 0x9bc3e287c70f6a 0x4d4075402b8762 0x39040f1809180f6 0x11c445581df0eee) (w 0x162c7338cdd0bd6 0xac184830d0bae 0x31f465040eb962a 0x1acc530880114ce)) (q (w 0x1ddc29f87911a5e 0xd1473384c51322 0x1312079c4710056 0x9e402687910ed6) (w 0x337407983071752 0x33c58a8471091e 0x2982079c66501d6 0xc444a989250e4e))) (q (q (w 0x8bc67886651386 0x199435986db14ce 0x4a43b787908253 0xd142eb85891ab6) (w 0x3c0c02681df060e 0x2c5401580f31c82 0x19940758cdd018e 0x399c3b98e7881d7)) (q (w 0x199466e806305ae 0x1e443b58e7881e7 0xc1c5d48279009a 0x18c58a82d701e6) (w 0x1d74075866519ba 0x3ce2f38d2e81d7 0x2ec406690051e75 0xd143e9877c8253))))))) (q (q (q (q (q (q (w 0x52e72c8a66826b 0x2de20f0c60b0b89 0xa4c3cd41e3869a 0x50c6cd41e78f2e) (w 0x73c0018e3105f2 0x182c5e7800e8007 0x169c025825e841b 0x2b8c0c38ae4845f)) (q (w 0x211c3238dfa8487 0x356c66289c312a2 0x2bca12fc0a50f26 0x872137ce210f82) (w 0x8a2149c7110e1e 0x168c3b0804f0416 0xf9421d420b8d0a 0x15743a442bb9eaa))) (q (q (w 0x3d9461f42c58daa 0x38d2163c3411aa6 0x15bc10642cd8ebe 0xb5e3758adc841b) (w 0xa7c17cc3e50439 0xf941bb429f9e6a 0x2a5c2fd8aa28603 0x2a347f08a78860b)) (q (w 0x369a18bcae315ca 0x16d43c0431b8ca2 0x6b65ec81ac863b 0xcce3c08b9f1bc5) (w 0x299a1b6cb351551 0x3d541bc43759386 0x1ecc0a68064870b 0x17ec63b43b386f2)))) (q (q (q (w 0x318407e8a0e8773 0x255446988f7130e 0x2b342fd879b12a2 0x2afc55b8a4515a6) (w 0x15a45e68e4c81fb 0x2c5c3cd8aa2877f 0x2f946ad83bf12a2 0x54c21f82d301fa)) (q (w 0xf9c1f0834f0bde 0x144c1d58f6707a2 0xac3e3875f0ac6 0x280467981550bda) (w 0x144c1d58f6707c2 0x5542f687c70ac6 0x3bc2b4825481fb 0x25443cd8a6684ab))) (q (q (w 0xf441f383e104aa 0x158c28983ab1ece 0x5542f6802b0f8e 0xf9c6ad8cf301fa) (w 0x158c28983ab1ece 0x29640aa85ed0f8e 0x1f1c2898f6707c2 0x5542f683ab0ac6)) (q (w 0x1d740aa8d5a81fb 0x2ad47698a0a84ab 0x3b4a1dfca411506 0x296451b8a010ad2) (w 0x1d742fa8dfc879b 0xf3e6c5876117ca 0x1d841e783cd14a5 0x17b401580fd04aa))))) (q (q (q (q (w 0x1d8452d8d8b02aa 0x47428b88a084ab 0x16ec2a3815f0c5a 0x312c6ee84410272) (w 0x234c5e6889b11ee 0x23444a8894f12aa 0xf9e3768e58879f 0xde20cdc19b1cf1)) (q (w 0x1f42038e7d028e 0x12c2d5819b00f6 0x101a0a3c3530d12 0x5f61be837702fa) (w 0x295452e8d5d14c1 0x295c52d81471ab6 0x1e343da87c301fa 0x1d840aa85ed04aa))) (q (q (w 0x9ec31741478ebe 0x290451d819b832a 0x9ee05289ff1486 0x284c3b386ed141d) (w 0x294a1e6ced3079a 0xf3672c83cd1086 0x16ec2208ccf1665 0x194c625858d0272)) (q (w 0x2f3444d88f716e6 0x25444a7895511a6 0xea1e6c35d079a 0x302c4678b4f0ece) (w 0xefc1e68a5b141a 0x66c504403b9ab6 0xec5408aa7154a 0x2940a3893704f6)))) (q (q (q (w 0x1f0c07e802b1ab6 0x17b412a878d0f6a 0x1b1c01e403b82aa 0x2fc4597403d8dea) (w 0x136c35a8b751656 0x147c3f38861117e 0x4e42dd8c3d0142 0x254c44d8913124a)) (q (w 0x30043cb81b9129e 0x2e5c3768b9d108e 0x11ac0138c5d0ad2 0x3d4a07ec64708c6) (w 0x14d435741478bd2 0xf4439c419b8d56 0x147412ac6e70d66 0x954533427b9b9e))) (q (q (w 0x299438486d304f6 0x956369870904f6 0x9ee3f18461100d 0x8720e3c07b038d) (w 0x1d0a1dfc70b0e1a 0xcc418443cd8696 0xc221f7c0c907db 0xeec5c3873d029e)) (q (w 0xfe672f85ba829f 0x30ba1fdce5f0b79 0x7d45e1406f80de 0x3cc347849483eb) (w 0x10661658f9287fb 0xef666d83bd1e41 0x10d4818903305a9 0x144c34783b285ab)))))) (q (q (q (q (q (w 0x6a43ea843e8767 0x107e3248f76883b 0x22f403886110ec5 0x108e290823d10ca) (w 0x5542e68c2f07e9 0x8f21fac6930412 0x217c20f81d3039a 0x2cac73684d515e6)) (q (w 0x1ad462889211226 0xf5c1ec899513a2 0x29020e9cf83176a 0x3e0c52581d307ea) (w 0x248c48f8b4f11fe 0x1d2a0e9c6b518a2 0x8a14bc2a5052e 0x2872011c75f0bae))) (q (q (w 0xd64152ca3718de 0xfd40d7807487eb 0x25444ab88790ff2 0x1df4190829d0f42) (w 0x8c2f78d5b0b3e 0x1d843ae80e10ac2 0x8e3e1874b0dce 0x81c390801b16ad)) (q (w 0xa41254207852e 0x21e44b781da8497 0x182c55b429786b2 0x242464a8a5487eb) (w 0x1e841fa8647113a 0x81c125829712a2 0x17442af80a5053a 0x350437380230bc2)))) (q (q (q (w 0x3841ac87530e96 0x3d4c136827704e6 0xe0403289e516ca 0x1d743e1879102b2) (w 0xf12011c7610ebe 0x92e0ac835b0076 0xb0a123c2470b5d 0x11f406b82470a1a)) (q (w 0x15fc05683610b22 0x219c5b1886f14ae 0x37f43b083590c8e 0x109c169842b0efa) (w 0x1d746ad824b0ac6 0x242125c7c3014a 0x86c3908e470212 0xa6c1858a9b03ba))) (q (q (w 0x2b46208d8a8123 0x35c23e8d790122 0x1e440ac85910b1a 0x2942f28d5b0a0a) (w 0xd2401585e90bb6 0x1e844a88bcd11a6 0x356c24b80e10dce 0xac3e185db0bca)) (q (w 0x2463b0875d0ebe 0x4043908a9b0615 0x2440e881b100f6 0xd6c1a4877d14ce) (w 0xa6c12584970056 0x176c2f4850b0e92 0x18c28281730bca 0x1f0c3c881590046))))) (q (q (q (q (w 0x8e3b0875f0eba 0x13bc012855f0bdd 0x21e415240258a1e 0x12d43d0822512a2) (w 0x1df42b08321053a 0x161c2f08d5b040e 0x350437380250bae 0xd6407087530e96)) (q (w 0x3d4c136827704e6 0x2c287806516ca 0x1d743af87610046 0x1f0c3c8838102b2) (w 0x32bc37b81da8017 0x254443788750f42 0x38414b88671252 0x3b40c08e6906b2))) (q (q (w 0x33041aa810b01ae 0xd648098a568047 0x9621d829f06fa 0x8c01d825f146d) (w 0x1df4154829d004a 0x155425a80190036 0x11640cc802f0962 0x55c0a9814d0d1e)) (q (w 0x356c3af8cc10ec2 0x8e0528be70eba 0x3392012c3490611 0x941ac886716c6) (w 0xdd2017c03b17ca 0x25445b18ce50a1a 0x33041ac884710ce 0x297c37b8dfc8123)))) (q (q (q (w 0x1d746ad87610f42 0x291c6b9869e8203 0x42c6338a1c8217 0x253c47f89131bfa) (w 0x1d843ae810112a2 0x8b4533875f1982 0x2441bc837d07a2 0x1d746ad87610ebe)) (q (w 0x1264262410b814a 0xc2400d804d0eea 0xbc08582a9079a 0x1a3c35987c30aaa) (w 0x1d845c38157029a 0x1b4c5f3875f1982 0x1b7c66e8911014a 0x2fcc52a41738016))) (q (q (w 0x19a0c0ca5714ba 0x66637b87a11326 0x10141be822d1bfa 0xd54396843b07a2) (w 0x1d7414e83210ec2 0x4066c181008363 0x39a41ac81d181c2 0xa740d88351038e)) (q (w 0x1d746ad8cc10ec2 0x299a0d8c75f014a 0x71c734835903a2 0x1d843ae81b1087e) (w 0x6c6052875f1982 0x1f0c01181730301 0x1d845c386dd0d66 0x244405286d30ebe)))))))) (q (q (q (q (q (q (q (w 0x8e00586df19ba 0xd64433886f1c99 0x33043e1803b005e 0x299a017c0a51ab6) (w 0x3c4080c3590202 0xa9c150838b0876 0x1d843ae81b10e42 0x42c052875f1982)) (q (w 0x1a3c36e86b3005e 0x2e1c0ab8153029a 0x2f9c3ae87610ebe 0x1b7c66e89110da6) (w 0x1f0c01187510016 0x1dd423c89ee805f 0x940c0801b009a 0xbc15483cd0612))) (q (q (w 0x1d7c3b080a50046 0x244434786dd0d66 0x2e1c0ab86df19ba 0x1e9c07240238016) (w 0xbe5278a3515a6 0x297a072c17914b9 0x91c2d5802f0332 0x1df400b8dfd01da)) (q (w 0x10841f2822d04a6 0xe2c1bc837d07a2 0x316a017c3590942 0x6c278853d08fa) (w 0xdf41f28253043a 0x29473484a10716 0x3b666086211ab6 0x3c64fe85ab1445)))) (q (q (q (w 0x11a40788c670795 0x20fc58c8c0b2026 0xdb2078c86716c6 0x20fc58c80f12072) (w 0x3c666080a5146e 0x197418a801d1c29 0x2c645b189990ff6 0x219c498885511ba)) (q (w 0xc84048889d107e 0xbc078877d01da 0x766608d5b014a 0x6ac03e8e790301) (w 0xc2473383450eea 0x1f0c3af8761003a 0x53434786dd0d66 0x1cc45c3815702a6))) (q (q (w 0x337405280230e7e 0x1b4c36f8be71222 0x3304080401d8016 0x384052875f004a) (w 0x7416987610076 0x24443698be70d1e 0x2e1c0ab86df19ba 0x2e3ae80230016)) (q (w 0x7654183d514dd 0x8e3e1814717d9 0x295c500884514a9 0x202012ca37143a) (w 0xbe00586790bae 0x288c53f822b1531 0x2b4a01dca3d14d6 0x29f45488a350456))))) (q (q (q (q (w 0x40fc6254091949e 0xbc052867908d2 0x1a0c52a800b0d06 0x8aa076ca570016) (w 0x28745288a590ade 0xbc3428a53146e 0x297407680230016 0x2962076c00b0cf2)) (q (w 0x1d8401780f18ade 0xeec0a787908203 0x182c048410b868a 0x3b452c8d5b1846) (w 0xbc00586790d0a 0x1a32076c7610202 0x233c5a78bc916d2 0x2afa0a7c5791992))) (q (q (w 0x356c533814f162e 0x19e43b08a531372 0xac017800b0d06 0x2f4455a414f81da) (w 0x2adc55e801d1372 0x19e4076802b029e 0x76080802f0016 0x30c417182e10105)) (q (w 0x317442388f703ea 0x2f0c4a88955179a 0x191c511897114d6 0x20e53f8a971532) (w 0x2d4c43b8ddd1b31 0xacc023821310aa 0x232446688071006 0x37746b540ed8646)))) (q (q (q (w 0x23d447988d3179a 0x11ac076854d188e 0x32dc47788d108c6 0xd7407d8a3d03aa) (w 0x1c8c54b83050106 0x288c4b889a50202 0x191c53f89df0d0a 0x2a5455186791532)) (q (w 0x2c341802f003a 0x26e401d408381de 0x1a14041803b9846 0x1a0c00e86790202) (w 0x40401d40838016 0x1a14341801d0cf2 0x2d3c5b4403b8016 0x18bc01588f114d6))) (q (q (w 0x2a5c18281950402 0x2a8c0418a070076 0x1a0c00e8a7f152a 0x763ae802f0016) (w 0x42a017c5e516c9 0xee005801d0f86 0x19e43b0868301c9 0xef2041c75d0016)) (q (w 0x743e181a906a2 0x15e4012401d8106 0x1a143b0803b003a 0x76080800b0d06) (w 0x28dc1158bef14a5 0x2c3428a1d14a2 0x297400e8a570202 0x295a005c00b0cf2)))))) (q (q (q (q (q (w 0x2e00e800b0046 0x1f0c7ac801d14ad 0x182c52c400b8016 0x12144708c02803b) (w 0x2e3b0800a8047 0x7d2012c12306fd 0x5dc725403b8a92 0x296a041c43f086e)) (q (w 0x1f404740e583ee 0x1f44169859f0416 0x23e342834f1c2e 0x38b2076c5cd02a9) (w 0x17459785fd0aee 0x22a442e88110fbe 0xe6469a40fb9146 0xf0c18441019b7a))) (q (q (w 0x53e2f58d2e8217 0x1d745704147828e 0x336066831882ab 0x3420b7c08902dd) (w 0x3460d483390306 0x12142b7864f03c1 0x3461a880d082e7 0x3dc20bbc52715b9)) (q (w 0x9d403241798532 0x144c21c843702a6 0xf841d587910303 0x10fc0bc84388307) (w 0x6660258aea82f3 0x4ca00bc0170265 0x29c72340198032 0x4be0978e46814f)))) (q (q (q (w 0x391a060c0c11c8d 0x49472340c38186 0x31e0638e46824b 0x7ea099c7071a09) (w 0xa40d741b18c9e 0x7461e382ae835f 0x15fa01ec05b0079 0x191c011407780ee)) (q (w 0x196c0e7827a8047 0x15ea0dfc1bf0cba 0x378a0edc7550eb2 0x3a4204bcb53012e) (w 0xf6466f41dd8c0e 0x14a4143881083c3 0x6a419b843c83ef 0x73c0ed869a83f7))) (q (q (w 0x806467857e83b7 0x254446980fd0af9 0x81e2fd856907ce 0x385c286808901a1) (w 0x36c2a740d18b36 0x22cc46e85930c12 0x53a10dc4850ade 0x236c1e940118022)) (q (w 0x181c715414f8bf2 0x91e0b5879a844b 0x78e0d487d503c5 0x197a125c6111d55) (w 0x21c53c4253839e 0x2ebc3808de084bf 0x18bc27e8c1084e7 0xb3c79142758c5a))))) (q (q (q (q (w 0x69c168806484f7 0x1f547b28439086e 0x7c43b080de8533 0xfa41f5821c81bf) (w 0xa6e30a8e9a83e3 0x1632150c2d11e75 0x3c8a152c56f0f4a 0xaa63ea82d30abe)) (q (w 0x98a157c0c3021d 0x98e45b89531c36 0x1202159c3311615 0xa4433542c387b2) (w 0x24e408742918cde 0x2a1426484510182 0x12c073855f0b4e 0x106c155874e81cf))) (q (q (w 0x1df410f808a821f 0x1a0c2af85a50ea6 0xaae3bf80de843f 0x299c52d86f70311) (w 0xc2e3ae80d1060b 0x5bc50e8e97146d 0x294c2d182ab037a 0x29543af8a5d0616)) (q (w 0x5be3b08a5f0c92 0x5bc3dd87cf0609 0x297c324875f14ba 0x24ea0b7c76114aa) (w 0xc1650e834b1d2e 0x168c07781bd0efa 0x3bc1a98304837b 0xc2e4a78044860b)))) (q (q (q (w 0x3a5c51b8aed1bfa 0x296c18281af143a 0x1d7453381bd0f9e 0x5bc341850d14a6) (w 0x5be155876114be 0x28dc52d82051859 0x297474b87cf0dee 0x167c3af8a670efa)) (q (w 0x6be52986830eba 0x1d745338aed0811 0x297452a8a5f090a 0x6bc5298e97146e) (w 0x6be50e875f14be 0x6f63e7859b0ef9 0x2dac5768af7146d 0x1d745338045129e))) (q (q (w 0x1d7c52e81bd14b6 0x297c15581af0d0a 0x303420041af94a6 0x21743ef81bf0886) (w 0x106c434886b050a 0x3d240e78d4d1d7e 0x216448b87f90cb6 0x25144a488ff10f2)) (q (w 0x6542b58af71286 0x52a102c3990c92 0x1d7437b899b129e 0x3b414e8a5d14b2) (w 0x28dc1028a5b0ebe 0x1c8c15582090692 0x26644b289d514be 0xc84529816f1402))))))) (q (q (q (q (q (q (w 0x85c52a40ed835e 0x1bdc6198bc108fa 0x73414584228297 0x1a740338cfd1c12) (w 0x244c4a98e8d0cb6 0x52c4848b1f11fa 0x299c37b8d7d1e1a 0x19244cc89d50eba)) (q (w 0x134529875f14ba 0x127c18541af943a 0x1d7c52e875d14ce 0x3b40d7820594b6) (w 0x3b652f816f0556 0x21bc2e68e9d14b1 0x1d7c52e814b121e 0x8142cd8e17009a))) (q (q (w 0x11f422c8cbc8297 0x29542af821713de 0x1d7453386f70296 0x166c52e8e17009a) (w 0x297c07682050ebe 0x28da076c16f0556 0xa9c673414b90fe 0xf9c62f8b9682df)) (q (w 0xeec0bc8306835f 0x81623489a282f3 0x55201fc7c5007d 0x1d7440041558622) (w 0xa14188816c850b 0x5c20aac75f02aa 0x2d1c74a416d81b6 0x9f4702417183c2)))) (q (q (q (w 0x3fe07f836084fb 0xa1606d80d915e9 0x1f3c25382c90ea5 0x1d7c045428b8abe) (w 0x1f3c34185a5009a 0x14e47ba408b8abe 0x1aba153c97900fa 0x2814390873104d2)) (q (w 0x9a67ba84a509da 0x9a403e80790c4d 0x41c2e68f3b0c8a 0x11c423a82a7042e) (w 0x16943be855f0eba 0x1f3c341875f0116 0x162c08189ee842f 0x1f3c3be855f042e))) (q (q (w 0x40e04585a50d06 0x38607082971609 0x38414586d51cd1 0x5fc7ba86e70e42) (w 0x2943138079030a 0x1d743af8081053a 0x17dc081833f1762 0x27bc08386450a6e)) (q (w 0x1694341877d0116 0x41e3c587cf0abe 0x3dd404886e701c1 0x29431380791a66) (w 0x71c16440918bee 0x6c496807d1a86 0xd6c23c8b090122 0x17cc0d2864500be))))) (q (q (q (q (w 0x1d743af808100fe 0xcfc5d8855f0016 0x1a0c3e7877d0116 0x1f608381030b4a) (w 0x1f4031851106b5 0x1a0c3e7855f020e 0xfcc1f8821c80fb 0x61a045c37700ff)) (q (w 0x68415d40918c16 0x40e5c48b4c81c3 0x21dc58f82910435 0x1f9a083c48510f6) (w 0xafc1cc82b51bd6 0x1b3c404880d10da 0x1c120bfc2830d9a 0x169409a41858c16))) (q (q (w 0x263c07e8950834b 0x1c0c1eb890a838f 0x743cb42179862 0x19341708928803b) (w 0x4c62fe81308437 0x2d0211fc38d047d 0x2dac5fe42698f9a 0xb9c0a58a1c8507)) (q (w 0x26f44c28af48297 0x4342d380888517 0x1b3440641098212 0x4363c28781073a) (w 0x3f6a14bc3430839 0xa760d08641077e 0xff2153c26d19b5 0x2d9410a42b58f8a)))) (q (q (q (w 0x115c14a85010356 0x1aac354874b0e92 0x1aa20d5c7070da6 0xeec7e142158a0a) (w 0x1f341d98012852b 0xde409280648027 0xeac1d98790824b 0xb262ab821c8577)) (q (w 0x16dc01080311025 0x2e430583728043 0xc65008a5714b2 0xc1655c800b1575) (w 0x19ec3698e710355 0x19245678ad70357 0x1f2c0058beb0c8e 0x6ae3e581aa862b))) (q (q (w 0x371c1b3816b0065 0x3a9c36880b304ba 0x36c411982ff1862 0x2374484860b0cba) (w 0x222418288fb10ea 0x370c00289291996 0x2614391877f0ace 0x75433282db155e)) (q (w 0x1a4c2db800b14f2 0x2d941d584f30702 0x1618a87cb1682 0x2d9436987090429) (w 0x5ac0028ae482d7 0x1c1c0d540058016 0x28c434389ca82d7 0x156c0b58acf000a)))))) (q (q (q (q (q (w 0x165b286d30016 0x11a456786472025 0x1b4c59f8a4b05b6 0x1f2c5a08aaf0ad2) (w 0x29e43918be3060a 0x2a7c3c8800b0756 0x5ae00586d30f96 0x1b4c354850516c9)) (q (w 0x1b4c3e587910e0e 0x12616d80488357 0x6ac0b580050f21 0x2c3e58b3f1496) (w 0x22c0be40058da6 0x136a0b5c07900f6 0x5f6221889f0d76 0xb920d5c70b1aad))) (q (q (w 0x254c00e42338caa 0x1b9c52e8c95163e 0x9763ae8d7514aa 0x97612e85cd0101) (w 0x7461685cd14b5 0x295c58b8dfc803b 0x1d7c0408a590c16 0xb963b0875d1aea)) (q (w 0xf7c65989431301 0x23cc06d80370c5e 0x65c13e879b03ce 0x296c477864703a2) (w 0x14340d283451402 0x2944b28dfd0816 0x20452c860b14ae 0x1a0c3ae8d750ebe)))) (q (q (q (w 0x19543b082e514aa 0x251c4c141a58b6e 0xc742dd86cf10e2 0x182c2448dcb09b6) (w 0x9f62db86550c8e 0xd8407f813f11b9 0x1fbc462827d06e6 0x1e6c67e81e70496)) (q (w 0x16dc32a88ef0c16 0x296c1a4807c827f 0x4fc4a781d1032e 0x295c52c80a512ca) (w 0x1d7c04082e514aa 0x694529875d1aea 0x16dc6fe86470ec2 0xa4286807c832f))) (q (q (w 0x3a4359821e8053 0xc405c847d0666 0x1f3c2af80291402 0x295c341808114b2) (w 0xa6c63f8df08063 0x79c09f83df00fb 0x296c0e884030f36 0x28dc32388ef0062)) (q (w 0x2944b28dfd032e 0x295452c860b14ae 0x35d43af808105ca 0x16dc32a87610eba) (w 0x1dfc3b08dfd145a 0x35d2018c75d1aea 0x1d846fe875d189e 0x2c7c13140818efe))))) (q (q (q (q (w 0xefc5cd815b121e 0x85c24284570dce 0x177c50e8a5500ca 0x4d41a48a53043e) (w 0x35d46fe875f037a 0x4a450086290eba 0x178c0768d310f9e 0x20453080310b36)) (q (w 0x2962db86550ec2 0x226c68284cb0b75 0x3a7464788dd0dce 0x295452c80f10c16) (w 0x191c05286830b9a 0x35d46fe85e301da 0x20453080310eba 0x5fc10940a58ec2))) (q (q (w 0xb7c47d88531256 0x314c712846708ba 0x41c081802318b6 0x25940a58a010086) (w 0x12143238a1d03aa 0x8e2db86550c16 0x972074c0d31e75 0x21c07487610ebe)) (q (w 0x8c0688a5316f6 0x295452c80f10c16 0x1a0c2e68a1d01da 0x37f43ae8d750d0a) (w 0x20453086290062 0x8e3b080a5146e 0x2e6c58f89530039 0x12143ae8d750dce)))) (q (q (q (w 0x766fe87610062 0x74162845700c9 0x1f3c01880ed0bc6 0x2954011808114c2) (w 0x1c2c046401d8ec2 0xa410f80ed0e92 0x1d7c011801d0abe 0x20453087cf0062)) (q (w 0x3d74076401d8ec2 0x1d840408a610062 0x6ac092401d803a 0xa3c1c0808701a6) (w 0x251c5ca878507a2 0x226c43886cd129e 0x139c27085bb063a 0x35d407289650996))) (q (q (w 0x3b438585150eba 0x3c4018808114c2 0x1d8400e8a5b14b2 0x358a011c6550b6e) (w 0x16f41b280a102ce 0x2d3c4458b9503ce 0x1acc3c08eef127a 0x8c68286a9026e)) (q (w 0x296c0728a5901e2 0x191c3ae8d75003a 0x3b438585151bfa 0x1d84018808114c2) (w 0x27aa011c5b70caa 0x298407680230bb2 0x8e3b080310102 0x204530879501d9))))))))) (q (q (q (q (q (q (q (q (w 0xc2014c7610062 0x225403a408d8bb2 0x28dc00f8e0f011e 0x21c6ba80c70186) (w 0x7c047847e80eb 0x9240438075061a 0x1946e4826b04da 0x1aa427284eb011a)) (q (w 0x74072875f0d56 0x2984076875d1aea 0xa43b080310102 0x36dc1a28a3680eb) (w 0xdf404380f71c1e 0x1dfc2e487850702 0x29542cf894f16d6 0x30b44a88c5d192a))) (q (q (w 0x7452d875d1aea 0x1d435386e71bfa 0xc40408a6101da 0xd1400f408d8ec2) (w 0x21c3e8844b1b6e 0x3d343c2824901ee 0x29542cf808d0d5e 0x253c62e8b6b192a)) (q (w 0x1d43738c2d12a2 0x296c3bf8dfd0052 0x3b43ae8d75003a 0x1d84018808114c2) (w 0xc1c373815c8053 0x2fec25183451a0a 0x1d63ae8d75003e 0xb4c386859f0415)))) (q (q (q (w 0x2360478e17069e 0x1d42518d310d5d 0x1c14529808d003e 0x1d746ba80e50ebe) (w 0xc40408a6101da 0xefa03ac761003a 0x1ac46988255004a 0x5646d240258d5e)) (q (w 0x35d449e8b4f1116 0xa452c80f10eba 0x2363b0801d14b6 0xe6451b80cf1c85) (w 0xe041bc829f14a6 0x924091808d0f0a 0x94126821d049e 0x29840768075010e))) (q (q (w 0x8c3b080310102 0x28409e8832811b 0x226c3c085bd0d9e 0x25444a7884716d6) (w 0x1b9c2798c2d030e 0x56c0468d0500ca 0x94124824d043a 0x3944b28075010e)) (q (w 0x2984076875d1aea 0x37f432380310102 0xa452c80f10046 0x16dc3b0801d14b6) (w 0x34c4b581a2804b 0xd7c373859f010e 0x2e54616878514aa 0x211c4a7894707a6))))) (q (q (q (q (w 0x23a444d8871179a 0x9426584530b76 0x8c0148a5901e2 0x296c07280ed0c8e) (w 0xc40408a61003a 0x1d846fe875d1aea 0x182c1fc83e6803b 0xb04011ca5901e2)) (q (w 0x37f43ae8d750996 0x74532800b14c2 0x17a452b40258ec2 0x158c0328a53079e) (w 0xfc57e89cf14b6 0xac51b835d0d26 0x37f40058a6107ce 0x1d746ba8a590c16))) (q (q (w 0x299401282c101e2 0x2dd2012c761003a 0x1bb43598067165e 0x28c0f9402994c2) (w 0x1bb410781af03a6 0x297c53083e712a6 0x2134014856314a6 0xb743f387e310c2)) (q (w 0x297c4fd84d705be 0xf9c4a78913004a 0x296407880230c16 0x37f43ae8d750582) (w 0xd740058a6112ca 0x74532802b146e 0x1b82011c6550ec2 0x560058015007e)))) (q (q (q (w 0x26c16f8db91605 0x211c37989250dea 0x25444a988ff18ba 0x195432386ed07ce) (w 0x9653089650b6e 0x17c00a8a5b01e2 0xac51b813700c2 0x2c01182c114b2)) (q (w 0x37f43b0801d14ca 0x3aa00ac75d1aea 0x2c6fe8b510b3e 0x8e3b0801d14ca) (w 0x28dc011820714ad 0xf4c7168a55004a 0x3c45308dfd0c52 0x253c44d8951179a))) (q (q (w 0x1d7c00a8087190e 0x1d746ba8a590c16 0x1d8400e8a650016 0x295c07e898e8047) (w 0x254415a85e114be 0x8c52d860b190e 0x1d746ba8a590ebe 0x29940058a611bfa)) (q (w 0x28da011c761003a 0x37f432380231996 0x21c643894f01e2 0x2964305875f002a) (w 0x2994005875d1aea 0x29941608761003a 0x3252005c761003a 0x2fc200ac95118ba)))))) (q (q (q (q (q (w 0x368a00ec6550b6e 0x16dc40240238b6e 0xa62db8806804b 0x172015c5b71011) (w 0x16dc40640318b6e 0x1762db87ec807f 0x1c632a85b700e1 0x1d632a85b71015)) (q (w 0x20632a85b70fdd 0x2052043c5b70cad 0x2bca046c6550b6e 0x1f7a047c6550b6e) (w 0x19543f340a38caa 0x16dc32a8d90814b 0x33e32a87e28187 0x22068c6550fd1))) (q (q (w 0x19543f540098caa 0x3a632a898081cb 0x3ae32a85b708bd 0x3b62db86551b01) (w 0x3c632a85b71c41 0x50207bc5b713d1 0x195462940fd8caa 0x195448c41038b6e)) (q (w 0x19542db8d94820f 0x19542db85228247 0x4a62db8f4e824b 0x36b209ac5b703a1) (w 0x257a09bc6550b6e 0x260a09ec6550b6e 0xe8a0a0c6550b6e 0x19544ac414b8b6e)))) (q (q (q (w 0x195414741598b6e 0x16dc1ff415d8b6e 0x1954610417f8caa 0xce2db8032832f) (w 0x68e32a85b71875 0x6962db865504dd 0x412001c5b70005 0x16dc01e41058b6e)) (q (w 0x19542db8422807b 0x19542db83de8357 0x16dc32a81f6835f 0x16dc32a81be837b) (w 0x19542db80fa837f 0x19542db827481f7 0x19542db828483a3 0x19542db809683a7))) (q (q (w 0x7de2db828a812f 0x10da086c5b70219 0x21c012420b9eaa 0x87e0518024841f) (w 0x20e20f4c39703d1 0x9047bc424d81a2 0xcc40608308849f 0x2b5a12ac27703be)) (q (w 0xaac3c0425d85ae 0x8741f9809e84c7 0x5560aa825c813f 0x244c335851f1369) (w 0x1e5c4a8894f18ba 0x97632786ed0a36 0x20a135c89f011d 0x136a041ccdd05a2))))) (q (q (q (q (w 0x2fec358426b84d6 0x9be1e88bd084db 0x7ca13ac8ad0119 0x34ba13ec08d109e) (w 0x55c0854285890e 0x1574070821c8217 0x2dba070cfdb0aae 0x1a1c07341579e3e)) (q (w 0x11d42a884c881cf 0x89c13882288517 0x7e449c82ae844f 0x1942968471044e) (w 0x8a6025833b0516 0x13220ccc0e30331 0x89c03284750a16 0xcec114821d03fa))) (q (q (w 0x3ec40e42278096 0x26d40338db90e52 0x54c69b42718dd2 0xd34039428b8196) (w 0x72c56240738196 0x3d7c54f82691ebe 0x5dc5728f5f159e 0xa3e1568f5f17de)) (q (w 0x23320e0c1c10405 0x3674101c54b0062 0x2e2c0438cc2853f 0xabe09b8024855b) (w 0xad612581e7011d 0x234c2bf813b0b79 0xb064a7889b12a2 0x2182162c46b1895)))) (q (q (q (w 0x184404742d7814a 0xb8c1b180cf0f42 0x23c3088f0885cb 0x7fc014430581e2) (w 0xb9449488cf060a 0x134411c823b046a 0x1a7434f84d509ae 0xb961c980ec846b)) (q (w 0x25e3178195012d 0x472182c835011d 0x6ba18ac0950276 0x79c76285bd02ce) (w 0x17ec5a7888b0f36 0x23dc5b980968633 0x25444a7895511a6 0x16f441a811c812f))) (q (q (w 0x2d3c4458b7d056a 0x19642c143238c16 0x21d443e892916c6 0x38c08842fd85fa) (w 0x12241354111833e 0x30c47538e950b76 0x2cec5e4888b0206 0x22fa081c60b0c8e)) (q (w 0xb7c08e419f814a 0xcce0c98c7284d7 0x336a19cc2d30c6d 0x1f2c59f433b8fe2) (w 0x155c0f88298867f 0x16ea1a1c32d0aba 0xdc410e434589a2 0x2c56743498452))))))) (q (q (q (q (q (q (w 0x10e43ea82d48697 0x6a419883a507c2 0x30e42380c285ab 0x1e1407484fd0251) (w 0x2544655862d0f02 0x33c2074c8f51286 0x2e7439584590082 0x3174492865f0426)) (q (w 0x25444a988ff10ae 0x9f2020c6470dda 0x4a63238b990522 0xc3a109c00b14c5) (w 0xaf2148c42b0862 0x50c0a542bd90d2 0x197417a87828287 0x6660ce81988297))) (q (q (w 0x6762d086870691 0x16840398199044d 0x177c7b28eb480e7 0x89e2ef82c68333) (w 0x1e418f87670381 0x7c421a81ad02ea 0x9e45f34175865a 0x6b63e68be9167e)) (q (w 0x10da0e0c6cd0051 0xbe213cc2d30682 0x15cc44e42f587c6 0x9d613a848c85f3) (w 0x33721a0c2df0149 0x13621a4c3770492 0xb64236434d833e 0x27941f78c3e869f)))) (q (q (q (w 0x3dc16f82f886a3 0xd4e0148e8885f3 0x106c27981930049 0x87a1aac3811ea6) (w 0xbfa1acc4d709a2 0xf6420a40bf817e 0x96c15a435b831e 0xd8e6958064856b)) (q (w 0xd9e2b78eb90b21 0xdaa1b6c1c3082d 0x77407e43718232 0x776302848281fb) (w 0x16fa10cce0f0431 0x45c1ac4373827a 0x261453c8ad70236 0x34c43a4411b8016))) (q (q (w 0xd6616f835886eb 0x2c5718f5115ad 0xe2e005871286ff 0x39e21c6c1170049) (w 0xe66343804b0b4e 0x37424480d11055 0x219c43885bc81a3 0x357c2b7809d1bea)) (q (w 0x23cc27a862c81bb 0xe8e366849f063a 0x3c42199c39d0665 0x5a62dd85c102d2) (w 0x25c2b38985027d 0x4fe00582411b6a 0x24f4478840d0f09 0x3ab43cd813f024a))))) (q (q (q (q (w 0x36d43498723012e 0xd4a04bc5670482 0xb64316849d0a32 0x255446988f71896) (w 0xf443cd80f912a2 0x102c33f839b18ae 0xca09fc00b130a 0x164404982d983ce)) (q (w 0x2f345a78b7d0afe 0x24f40ca818f11a6 0x159c3c28c731286 0x3ab40f380868127) (w 0x2b3c47781350757 0x13cc27280250266 0x24c1cd813f00c2 0x1c1412f80971c32))) (q (q (w 0x1c8c12785670666 0x2abc1208db5130a 0x1860058ac515c6 0x1da204bc00b0d21) (w 0x2c50a41338016 0xece0058a9e827f 0x2b5a1dec00b0fb1 0x2c3ee43c38016)) (q (w 0xf1e0058a8c878b 0x35ea1e5c00b17d5 0x2c7ef43cd8016 0xd5e0058356879f) (w 0x3fb21efc00b1825 0x2c33f43e38016 0xfa600583f687cb 0x11ea1f7c00b08c9)))) (q (q (q (w 0x2c03443f18016 0x90e005824280d3 0x36ba18bc00b062d 0x2c0fb43f38016) (w 0x93e005824e83ef 0x2caa005c00b1c01 0xd2c1e18cfd1326 0x6ba188c31102ee)) (q (w 0x9046da416182c2 0x606347818087eb 0x68a1a8c33106a1 0xcc40734027804e) (w 0x68e44781d281cf 0x5f20b5c30102d5 0x15a41a2417d89fe 0x5b6306816c83a7))) (q (q (w 0xb92114c5a10451 0x15a416042e58722 0x576745815c8583 0xa0dfc663037d) (w 0x15401e40018002 0xf6376817e8007 0x386202ac25901f5 0x173470c40fb89d6)) (q (w 0xc062e78e1882ff 0x38621a2c5d11c31 0x176c70c43f78ba6 0xff62eb8e1887f3) (w 0x3862096c12d1c31 0x172470c4127824e 0x10062ee8e1887ff 0x3862202c5d91c31)))))) (q (q (q (q (q (w 0x4bc70c44098baa 0x662d98018825f 0x17ba00bc5b3002d 0x16cc2f9440d8b66) (w 0x5b60c5816c882b 0x20b4c75902d1 0x17e4152400185ba 0xe02b80028317)) (q (w 0x15201ec6010079 0x3d4c04540558502 0x13042ac8553005a 0x1caa02bc5a70096) (w 0xcf2045c72909fa 0x6d402a42818ad2 0x36e439484d7103a 0x197434e8b2b0362))) (q (q (w 0x23f444d89131246 0x31b465e890918ba 0x193c6f48f9480ab 0xf0c35a8176854b) (w 0x4e4170813c867b 0x3fa20bc89b113a 0x16ea07fc48908c6 0x105e44d841709ae)) (q (w 0x46e12f82e10235 0x4da20dc94f16d1 0x83a09bc69706e2 0x16fc08c8117822e) (w 0xdc637e86ff0d2a 0x16ec11d857506e5 0x16e41b743738d4a 0x46c784436f8eb2)))) (q (q (q (w 0x17ec1b8411b8b7a 0x19241b9441f9136 0x1afc20f89131136 0x17ec44783c30d7a) (w 0xdce1208db51bda 0xdcc34c836f0235 0x223c443889b083e 0xf0c35f86bd0c92)) (q (w 0xf541ae8ded0bf6 0x106c1208db5078e 0x37b41208db5078e 0xdbe166800a8237) (w 0x83a1b9c2411b6a 0x7420c7c193031e 0xd2c67e895511ee 0xf0c35f888f059a))) (q (q (w 0x9046da85fb078e 0x15bc2dd41939bda 0x17ec3cb894f1136 0x36d40c983c309aa) (w 0x64e1b98ded0482 0x41c2df826b108d 0x1ae03586a5046e 0x37b2107c359108d)) (q (w 0xaca11bc3c718aa 0x83c035426b8762 0x1740158839020e 0x21e4324800103d2) (w 0x1684145819c8003 0x1d9c1a58c950766 0x419083cd1c16 0x4fc109826b135e))))) (q (q (q (q (w 0x33cc447807b046e 0x244c4a88c5d04be 0x255c3fc895511ee 0xf5c3cf894f1136) (w 0x37b46da85fb078e 0x15bc635809e80d7 0xf3418f8e0b03f2 0x38c4d780010642)) (q (w 0xf0c447807f04d6 0x87412f83c719e6 0x2544109813f04fe 0x226c4ab87f91226) (w 0xf1c1eb879f129e 0x1ac62a8db50bf6 0xf5c3cf895511ee 0x17ec08d83730326))) (q (q (w 0xcf435f86bd1bda 0x37c1e182411b6a 0x1d9c1a54001878e 0x2c00a804480d7) (w 0xb3400ac3c30696 0x33cc00083fc80f7 0x37c6798bef01be 0x122410f4001867a)) (q (w 0x37b444780f9135a 0x36d41e383d50696 0x325c4aa88f7049e 0x2c17082e3078e) (w 0x26bc166833f1b6a 0x40646da407f85b6 0x1af419e807f0696 0x1afc12080010d66)))) (q (q (q (w 0x2d9203fc0df0786 0x1f2c04fc79107f2 0x93c166807e8237 0x26b4157879680ff) (w 0x254408d83c703c2 0x93c2b3884711ea 0x19246f6888f0d66 0xcf406f86bf0d7a)) (q (w 0x41e182411b6a 0x4740b387a08237 0x16ec09c8695012a 0x15a442388e912a2) (w 0x4e409d805d1072 0x223c2bf884711d2 0x17ec35f86bd0c92 0x192414685691b6a))) (q (q (w 0x90408d8ded0ad2 0x46e03f80010786 0xc24186832f17f5 0xec47378b770292) (w 0x841cb81448327 0x302403b860511b2 0x6541ec83d71da6 0x482010c0b9064a)) (q (w 0x842fd8605060a 0xb7c1ec83d71da6 0x37b409f8193135e 0xf442bc875904be) (w 0x134c5904021878e 0x9443280a3047a 0x234c4898653007e 0x18143cb8951129e)))))))) (q (q (q (q (q (q (w 0x17ec4d6403f8dfa 0x234c40788f30242 0x194c05d839716a6 0x21c03a80251072) (w 0xf641eb803f031e 0x37b444782dd05be 0xfe201fc3c70eb2 0xd4403c80a70032)) (q (w 0xc245fd836d0386 0x39bc5bb814d060e 0xfc4d783b10662 0xf0c1e882130042) (w 0x1aa010c25f1b6a 0x28bc4678b4f1c12 0x846da82130762 0x1afc12080010236))) (q (q (w 0x97c06f83c30d7a 0xfe4032403f80fe 0xcc4189819280ef 0x97c4d785790426) (w 0x403f89af007e 0xb341a5403f81be 0x2102090ce09014f 0xbcc17680bb004e)) (q (w 0x2544469857f05e2 0xfc16e82df0242 0x37c35f86bd0042 0x41e182411b6a) (w 0x608d875900fe 0x97c00087cb1a19 0x1acc06f833d00fe 0x17ec1fd87968003)))) (q (q (q (w 0x17ec07440218eb2 0x93c16c8590807f 0x2df41d5407f8eb2 0x100403b411b969e) (w 0x51612790188243 0x5362dd85c30c5d 0x37a0c9cc230001 0x37a017c001005e)) (q (w 0x70e000819d8bc2 0x155c387833b01bd 0xfdc03241e98002 0x2ca410041f98602) (w 0x4fc1a580b90c9e 0x26bc19b825f03d2 0x309421f83e103e2 0xbc3ea83c30876))) (q (q (w 0xb441a285690426 0x7a600080df19b6 0x26ba024c5690091 0xf8412f80491372) (w 0xd2c32781a9027e 0x97a024c1a10526 0x75417e82db0026 0xcb470589af0172)) (q (w 0x12421b8321066a 0x6a4320813f0676 0x336c2b482d103d2 0x84c1e180df068a) (w 0x4e01780010faa 0x4009819d19e5 0xf544b1825e8027 0x45434a8f0907a2))))) (q (q (q (q (w 0x211c47485bd0b76 0x160c0b680bc805f 0xac013808f1042 0x1262b38387020a) (w 0x1241b581370719 0x23a447688d310e6 0x1a5c37f86fd06e2 0xb8c170894f0f42)) (q (w 0x97c1ea841705b6 0x36d4305802f0326 0xd1466d86bd0d7e 0x223c06f83f30eca) (w 0xf1c10980010786 0x70c67985670026 0x18c02f8414805f 0x17e30590348093))) (q (q (w 0x105a031c11506f9 0x1e844a7889b03a6 0x232a06fc56907aa 0x182c06f4105814a) (w 0xbe017833c81bf 0x4de47e8b6b0295 0xd2a0a5c19f0a05 0x2e84693416d8c8e)) (q (w 0xbd41ff837a8327 0x6760cd82491a72 0x67e7458aef0a81 0x70e36781d70cb9) (w 0x4ba0e9c0fb0d51 0x4be09381d31a12 0x8841118687009d 0x74e1e586aa809f)))) (q (q (q (w 0xb4436b829d087d 0x7a618081f91eca 0x33cc1f783690409 0x80601783c30766) (w 0x30d2107c3e10425 0x93c64d421f9652 0x37b467f8db48443 0x1a4c0178bf28447)) (q (w 0xd142f08cf30ad2 0x319c4d7426b8766 0xbc49488fb1372 0x178467985690d26) (w 0x9ec705864f068a 0x336c36f87c90abe 0x111c16b427f84d6 0x30cc34e8067047a))) (q (q (w 0x23ec59d8b231862 0x26bc16e82df18ce 0xbc447835d1372 0x8f637b864f0d26) (w 0x97c16d8265135d 0x9ec705827f047a 0x95c3e4826b0abe 0x80211eccdb0dbe)) (q (w 0x37a100c5e10abe 0xb4437383c7111e 0xd143e487530e92 0x1b7c12b85e119e6) (w 0xfcc611825f19b6 0x37e34982010d26 0xecc1f7891d0409 0x8f41a580df0cf6)))))) (q (q (q (q (w 0xd142f08cf30ad2 0x1a7a06fc693005e 0x211c48b88e9003a 0x1a4c017888f107e) (w 0x16f200eccf30ad2 0x7ea100c75906ca 0x32541a541fb8542 0xf0465342058016)) (q (w 0x9dc66e423d99ba 0x382a066c0cd0566 0xf1c09f8329047a 0x33610980cd0426) (w 0x321211ec7651b69 0x23fc41780f5015a 0xecc021862f11ea 0x9d2021c13f1bda))) (q (q (w 0x2d3c6908cff03ce 0x23c426b84d5179a 0x5c4317814d11ea 0x17ec021849b0ade) (w 0xbc0668f851b6a 0x382c1f983c307fa 0xacc09f8195194e 0xf1c1098cdd0782)) (q (w 0x2dd2021c5e11bda 0xff41e18db50bf6 0x5dc6538e0b0572 0x84c66e83c10086) (w 0xf1c01785e11bda 0xc8a021c2130eca 0x40c06e8b6900b2 0x23d44788bcd169e)))) (q (q (w 0x191c2b781710c5e 0x329c3b38e0b0696 0x36d41fe8cdd0bf6 0x6540218693111e) (w 0xacc09f83c71bda 0x178410987650426 0x4602180110f1a 0x6403c8d2902d5)) (q (w 0x5a00cc01b1296 0x5e12280c502d6 0x5dc1e182211bd9 0x93c01d401b8766) (w 0xecc0bb825f1bda 0x3b878e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15705309293),(1,111234309995293603218694183),(2,139104396075201),(4,1842008533760098308),(5,128658296529007),(6,905329640121639065),(7,210015244476478),(8,139102516674741),(9,132506856202349),(10,1053968765165510729),(11,76773726363568916399358043),(12,628945177445739878217407496283),(13,1080992568463392895),(14,524919826065085275080013340722),(15,1144037462735388731),(16,4685968444013658136602),(17,255039224581425708654999519236),(18,1747438439814627332),(19,3136257265096450080786),(20,1769956437951479812),(21,1783467236833591300),(22,594269254085536595229594140808),(23,1917037),(24,1842014031989407748),(25,2877899257575834312722),(26,77378779596217534916264096),(27,1585320401456832537),(28,1139516821147672730),(29,8855446071661164970111),(30,8518926504459634934936025732186116),(31,1039908021006615113014878568452),(32,63641171796367519533005032812469100580),(34,1720444883825385569),(35,145140366901257),(36,138552693596251),(38,11275534473),(39,72844569826326987182211224),(40,4611956265194912890900),(41,1342130966160039973),(42,1260141845905173836389917334615779166837587972),(43,189339001126963258716273835095102778988166230624747673),(46,1805985234970443780),(47,12618144960200965791817),(48,9298244509867460689985),(49,103366643761179),(50,13691617436),(51,13355938164705535516714),(52,1612420623699329062),(53,1499238),(55,4685981960310501318678),(56,222656339492894),(57,70125556755953532657803417),(58,220457316237342),(59,139099764916314),(61,128651384070217),(62,14093884482798590877727),(63,7748727287286341024778647496753170),(64,224855362748446),(65,5192923329040751763448861061218456),(66,235853767778384),(67,213860246470686),(68,13423149193),(69,1657386792661917744),(70,217708537167902),(71,215509513912350),(72,572025879535509564),(73,38388006895683750291054652),(75,128108541313192),(76,10182981076687983411221),(77,196819964190787),(79,1153060608667033690),(81,1751936541212688388),(82,1787965338231652356),(83,102),(84,65289669037080275546824840),(85,4685954936513512513558),(88,8892389092256921264297),(94,10182836931263069331474),(95,51180875990761931410651758470491209746),(96,873797844385079445),(97,17780412352524641137382975011207659524),(99,959373385405841557),(103,1769950939722170372),(104,255037107780600214493824434180),(105,1085498367852109997),(106,14093884486097931083823),(110,1540284954939449363),(111,1139543211976417387),(112,5192893617573557325512256091717806),(114,1823994135250616324),(115,72846082571938719637774489),(116,1039908021006615114664146010116),(117,56493914018807785389309344066371207172),(118,314460346836157933512206548996),(120,1765480878152605755),(121,1153060608600187068),(123,31132459499919444575141892),(124,572010484694827070),(125,129206240960602),(126,58488607920744742241535448699868749828),(127,56631157760067),(128,4611978783193049743396),(130,1517749360589422596),(131,1787979085415464964),(132,68008866511834724789567636),(133,139100570427549),(134,14943574136286976770052),(135,53174312725014208473401163096372215840),(136,68010047175525681025196168),(139,1845892415550198023570510305255428),(141,124835943014110293618475073),(143,7464758664006427670311952148135984),(144,16979951706),(145,68623626614880074489707731238575890436),(146,8376949636931952490052127621267486),(147,102814874558554),(148,108202661236107751830339614),(149,11585118260682169860122),(150,102815008776282),(151,72846562344939210748944474),(152,1585320401255800863),(153,17047535798),(154,115759333264102050484625412),(155,15385147566807392395317),(156,1558297154224300058),(158,225328059175747842285173432324),(159,1245208),(160,7707630123939423145031750302138372),(161,188186231035255650212670251012),(162,8264713361005340172338),(163,1153060608600088763),(164,116558635663509),(165,222852783892173330467636002820),(167,463924094040612896),(168,633901471185425953764293410992),(170,131957099847791),(171,562996687229427771),(172,107598382906339412232339474),(174,114852638899377332426334212),(175,193520556580895),(176,2877980340513350729761),(177,210015244001311),(180,104582487770191247712870428),(182,1884259),(183,131405465510039),(184,572002237015121945),(185,572015983461097545),(186,37222562536257678115416183782436544664),(187,1966192),(188,633901773527511777319536885920),(189,4612172440176251281444),(190,14499703851817747701829),(191,15101239386),(192,1153051809688305848),(193,9445872482560438108343),(194,572025878260228155),(195,572025879535534140),(196,4685968447312663158857),(197,4612122917623720058933),(199,240183944479044117070688296964),(201,37782510954689810357551133),(203,213860581916676),(204,1013427027100213401),(205,129758144356522),(206,584378730461742728833928609882),(207,68726054035529),(209,2877989338365145849879),(210,118488824206723604269195310),(213,2576101250941131395784070798860322),(214,1139534413736353957),(215,2877980340513350729758),(216,13355929156956256428111),(222,1751961284318208030),(223,118790096345335697382801426),(224,14499703851815465615364),(225,1603350193397735469),(226,102266125508775),(227,948300457656820157498671194197),(229,572019281996030025),(232,7139678080733871666986483494256644),(233,1085497268340342883),(236,10773132750418941878306),(237,1878047777616207907),(238,4685936919366425239625),(240,210015244263455),(241,8892344059559786389657),(242,115465402853035463007666207),(243,210015244501039),(244,633898146565729612830996865114),(246,12986944728737795006495),(248,113262651236535),(249,1324083581899038754),(250,4685909895568496795707),(251,2877989338365145890834),(252,15100903514),(253,633898146196740688161680056473),(255,1531270608053313561),(256,12765570287403989950515),(257,237708971168674597677161480196),(258,1612417324895166537),(259,4685981958111478112341),(261,77378779596217534916264112),(262,69825095843902),(263,12953575611),(265,182),(266,130857723322573),(267,572013781887344681),(268,4686035996357056487477),(269,227054654545955),(270,13825851550),(271,3984938117768682053668),(273,14094456509771933343835),(274,12987079838375883579423),(275,1013427027100213417),(276,574468561166168297214259200153),(277,3800398610091699773481),(279,8892344063958369771673),(281,19949416080169152142262276),(282,34897388199037962686445561363583082366148811104260),(283,1585390227022397465),(286,1499262),(287,52178243255080958149180773441946755098),(288,255),(289,1144052851199950908),(291,1720444882952380439),(293,1720444882751332383),(294,1274554980711415812),(295,1835103),(296,8892402623947866644649),(297,1603335347977494563),(298,7158160958848528326809),(301,1720444883556851791),(302,4685981960860928368719),(303,1523770),(305,25503285373),(307,56631157612594),(308,1139539913442238657),(310,1071985917487808677),(311,7047228249941083832393),(312,1240306482227077372061270933445048130124329326200811916878740459896836),(313,14094924830806597451855),(316,77380144655278989490167977),(318,2877899263074399174686),(320,4612127421224354021426),(321,229256563531829),(322,9445872505652732403868),(327,9335110973667598205121),(328,7121258461302227214484),(330,1139516820879220900),(331,72846082535912671397937305),(332,72846082585455016682127541),(333,1720563082667376671),(334,72846488553453819128053921),(335,3568249913653813016475691937403954669386301444),(337,124828527693225132896772178),(338,886461786141968585435367538735),(339,139103321956523),(340,8892393616748611903657),(341,15704498285),(342,945824577541238800366258470942),(345,959370087005331609),(346,118488824206719757052502081),(347,13577312605488443564077),(349,1153060605781328059),(350,14315177831297999798312),(351,11216124835161333678124),(352,1724930340437008413),(353,115464222261397151128420383),(354,22817710157),(355,959378883769442473),(356,1085491219281592478),(358,231),(362,68009198638809090744451225),(370,314474551788383930695167729668),(380,8458019849992141612055585842511876),(381,3320792278522405650501),(384,15101173850),(385,130304276013204),(389,1873567271155982433),(392,8855491124145750261802),(394,1270046982769172501),(395,1144052856703631470),(396,1022576859644963049924278616122),(397,1878057675569782834),(398,4612172458870298001482),(409,563003286044024861),(412,77380144799395826833367193),(415,1139543212715155637),(416,14647012061241271402500),(417,8892344068356080853173),(418,16980385882),(419,8301940156211544694937),(420,9335110964320205766843),(421,1884262),(422,222852783929093840212819329028),(423,871607714227388233341081264194),(425,277323052425806766473933455364),(426,528171407713045519509657062118060819054596),(427,64382384290980105672786084),(429,96718751479049958212435999),(432,188022797279302),(433,8781713157804315213980),(435,441404446636130326),(439,15704514671),(442,77380144857965714686476444),(447,1135035756340281386),(450,918840439607877786),(453,9298212981919142281284),(458,11363487114170745593876),(460,596756620472152828833902698649),(465,4612122919274396926029),(469,117582129842005486636482625),(471,112162871140533),(473,1638472),(474,210564866203708),(476,4686036005156035502171),(478,1157564759124213952),(479,132507192090782),(481,1917034),(482,1157564758318907584),(483,1572928),(484,14228742341),(486,105556941905961),(487,1144046259231162536),(489,1540287703919845449),(495,208919693000829),(497,139654890127590),(498,105565196886077),(499,1720444884228038747),(500,13422469189),(502,846777347407552660),(503,14228717637),(504,6862999512079604842516),(505,1917027),(506,126),(508,16980222042),(510,16980287578),(512,16979828826),(513,563003834994483253),(514,14295474266),(516,14295867482),(518,1008922878455021659),(522,1135023668021395547),(524,77380144655275690619691168),(526,72846082535912671599263897),(546,13356212885382383886439),(550,210563389628466),(551,128451984265228652957433923),(566,11953868503918762827842),(569,1630372891680661578),(577,4685936919366223913033),(591,27985420396),(594,9445809449759787311264),(603,954852741670437013),(606,77380587593332631518388400),(615,1932097572764778528),(628,3679793117220088994813703430062510863804751891),(641,1486237360290619461),(674,1585320401457225801),(677,12396644407632502292552),(678,12396716465226540220488),(694,102761830983068566870712357),(706,52178243255081260602010120081843200026),(819,486442641329111076),(839,1941693),(845,229253677752355),(868,208915598319661),(876,1139516820879220884),(889,231452701007907),(890,1603343596663513133),(898,572025878461554747),(910,1603407919570575428),(924,572025879535648830),(987,918840439406518426),(990,828762940978290711),(1017,572015983461122086),(1018,187473309761572),(1019,38387453497865138430500917),(1020,3547457),(1035,14646976031894496624658),(1037,72844901930781155104465056),(1038,1459212463790161989),(1040,3252501),(1042,3350805),(1054,126034132625999394608021571),(1055,233103042428978),(1059,231453774987314),(1073,1720568580225638479),(1083,3416373),(1084,3449141),(1090,3383611),(1093,3383643),(1095,5),(1100,3984938119419493163028),(1101,3416411),(1102,229254751731762),(1103,3219787),(1106,3219781),(1107,3252549),(1128,3579091735398232530973),(1129,3449173),(1141,842274297536159913),(1143,69825901248591),(1147,3514721),(1150,3416421),(1151,3449189),(1161,3416427),(1163,3481963),(1170,3481969),(1172,227055728476210),(1183,463917496366866482),(1189,8744810636617775857818),(1190,1342104577746755623),(1209,231454446207044),(1223,572019282264440900),(1229,27985420395),(1233,195720318378052),(1238,1585320401457127453),(1239,1474612),(1240,869298094726373546),(1244,139104395993269),(1251,1612358492768493606),(1265,2064508),(1266,139101912670389),(1277,4685954936513512489010),(1349,199567937781810),(1357,1062978718233215141),(1396,8892344075503443386521),(1398,1878102211830980715),(1403,1711436585125814325),(1405,869299194237984922),(1406,139104127639708),(1419,56631157760073),(1420,3481957),(1421,1603340847549161539),(1423,3481959),(1425,3383659),(1427,4612181473215237333045),(1428,1860040527677186101),(1429,1630365194897940522),(1431,1342104578082299938),(1434,195720318345252),(1435,1603335349118509092),(1437,3383655),(1438,562982392772861988),(1446,195719982514212),(1447,3383679),(1449,3416405),(1452,25692699261632521009700884),(1455,208915598417965),(1456,3615944689499939045396),(1458,139101912703165),(1460,14093884482799194873915),(1461,3416445),(1463,208915598417979),(1464,1531270607113986073),(1466,4685981960860928294960),(1475,139104396091548),(1481,3137889),(1482,210015244525630),(1483,1612358493171146790),(1484,196819494158374),(1485,196819964190790),(1493,4611956265194912890916),(1494,1603350193397997645),(1495,1720444883556876367),(1500,210019539738721),(1505,1720444882952659003),(1506,495452589564436548),(1508,3383639),(1510,3449175),(1512,4685936918815662743614),(1515,25703719020),(1517,76473450290568017609162921),(1519,77380144799411770624311449),(1524,139103993340097),(1527,139104395894977),(1529,486445390309769289),(1530,68726389317673),(1533,11476992165),(1534,208915598417973),(1535,209462670016532),(1537,1540287703718445129),(1543,7343049350197241128486661276581930),(1553,139104395993275),(1559,1720444884228071521),(1560,1612358492499599401),(1563,210563725279268),(1568,22817710100),(1571,193520556793936),(1573,22817710148),(1574,8892393620597372223599),(1582,3449191),(1587,1603340847884443689),(1593,563003286043983904),(1594,572025879535640670),(1595,572025879535648862),(1604,8670888555083097137327),(1606,4058747620860099182662),(1607,4058747620860099182665),(1608,15385354707098933878834),(1609,1603343596931948585),(1611,1720444884026400827),(1615,4685981958111276711986),(1619,846777347407716521),(1620,129758144053359),(1625,1896067125874008089),(1631,32644797429120939409686569),(1635,441399498230013988),(1636,186923084324937),(1637,1878054926186668085),(1639,12986944728737325310021),(1645,16980385964),(1646,16980287660),(1649,1612349146650714147),(1653,196819964190758),(1657,1736788),(1659,123156108107928),(1662,1720444883825385566),(1663,14093884488297558581339),(1665,208915598368797),(1679,188022797328454),(1682,1720444883153936415),(1683,208915598319645),(1686,1139539911093215405),(1687,1153060608599883932),(1688,132507057873052),(1696,9445818463007429746864),(1705,959372835851509917),(1710,4169428084752600703049),(1719,186922681647181),(1726,563006582632587305),(1742,11806208975238511067165),(1744,1139516821349032106),(1754,2080894),(1758,230905830973493),(1761,231453775011890),(1765,68726054101069),(1766,96718677547956825762471984),(1774,186922681409555),(1777,186923084324884),(1778,186922681647171),(1780,11806208974138999431207),(1782,1835104),(1794,188025011920918),(1795,196271215050812),(1796,1720444883825385534),(1797,1376296),(1799,229256563482677),(1805,210015244574799),(1806,4685981960310501056553),(1809,1603350193733214249),(1815,7121298996997744017558),(1817,193522570109008),(1831,1153060609002479789),(1836,210015244632155),(1839,3137883),(1844,112162938249370),(1850,869298094457921684),(1853,107605761446326966176481300),(1855,572011034853228594),(1861,25502392397),(1866,1540300897052254233),(1867,563009331411722281),(1868,208915598417949),(1870,1540300898462031945),(1875,1612358492500017231),(1878,1720444883153985567),(1880,572025879535271996),(1881,1616862092597116990),(1882,959372836119945369),(1883,1720571878760570927),(1889,1711436585125765173),(1890,1720444883556900943),(1898,4169446102448839639090),(1911,563009333626552370),(1916,495455339551563849),(1917,14228709573),(1923,14094852773211150008351),(1924,38387453497865138430525490),(1926,4686036005156035239995),(1948,4685968447312394436646),(1949,15101239468),(1961,139101912670395),(1966,1085497818096607445),(1970,112163139592373),(1975,72846488553457668425375913),(1982,869298094726373530),(2017,869298094457921700),(2018,918840439138066596),(2029,72846562344933714600403120),(2052,959372836052836505),(2057,441399498229973042),(2059,15385080012813586153514),(2070,9445818463006825767088)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2466517 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf146da81470035 0x17846da803b0bc2 0x36d403d8dec8037 0xefa01dc5e10766) (w 0xd2a021c12f025a 0x84c3b38d2d04de 0x17841d98ded0ade 0xec6da8cdd07fa)) (q (w 0x253c64881d280b3 0xe0c1ea8bc31cfe 0x26bc12f824f05b6 0x178401d86d3078e) (w 0xff402c801b0022 0xdbc3cb401b9b6a 0x104a01dc5e1049e 0x207433082ef05d6))) (q (q (w 0x28c43088a3165e 0x1a7c34e84d7014a 0x126c2bc87670016 0x23fc017888f06ba) (w 0x255c3fc894f1226 0xb7c1e382130de6 0xf0c1fe856f108e 0x444d7803b12a2)) (q (w 0x135c26a81f680b3 0x1641eb83d90b76 0x15bc379884705be 0x25444a7889b07fa) (w 0x6c1e183f30076 0x93c00889af078e 0x1e341a4401b8bc2 0xee0a3879b07a2)))) (q (q (q (w 0x1e342de824900c5 0x226c02cc14719ba 0xff42b7803b129e 0x36d42f0824f0036) (w 0x39fc32380a68037 0x97c1ea82db07fa 0x444d783c70036 0xaa008c2411b6a)) (q (w 0x41c09e8861047e 0xb741a0401b85b6 0x12dc0a4894a8077 0x1e674a813e80c7) (w 0x2f1203dc2030e55 0x36d4166834b0dda 0x33cc1d983e902ee 0x34b466d40c58022))) (q (q (w 0x640608062819b 0x336c1a28303002e 0x71c72c40178762 0x5541a583450c16) (w 0xf0c6da817719e6 0xa7a00cc011059a 0x332031c72b0116 0x29a060c79907a2)) (q (w 0x3812066c1770dda 0x327c0dc8233013a 0xb341a58b970136 0x182c4a88bcd18ba) (w 0x6417383450182 0x159c0bb888f06ba 0x306066801119e6 0x20f432d84f909b9))))) (q (q (q (q (w 0x227417c803b08c6 0x191c2b388fd0d36 0x3d6047889f011a 0xd1203dc08b00f5) (w 0x1b1c03d41039cb2 0xf5c1588d9d0e52 0x3641ca802680f7 0x381416080b916e2)) (q (w 0x21e44698cf3027e 0x3663058951179a 0x21340f982b900c5 0x370c1ec82df019e) (w 0x1bd42b3869b01ea 0x1ec04d8b9711fe 0x31741a586471d4e 0x159c03c4063911e))) (q (q (w 0x18a4031407999e6 0x4467986930936 0x18e1e389af02ee 0xf2432d86b30d5d) (w 0x12c02b802d08b2 0xc941e6813f1c16 0x26bc1e380110642 0xae40ea8040805b)) (q (w 0x169c067884d03e6 0x1a6c6e180d905be 0x84c016807b00c6 0x26c753847d03d6) (w 0xd2c3238b9b172e 0x317449287f9059a 0x253c4a9895711fe 0x3044d7810312a2)))) (q (q (q (w 0x5dc6798567019a 0x18a4008888f078e 0x6600c80c50936 0x7cc59a82b1023d) (w 0x2124463885103b2 0xb8417180a301ca 0xc753889d1996 0xd2c3238b970136)) (q (w 0x223c24d82090ece 0x254462e88ff129e 0x5dc64b8953124a 0x152c1718104805b) (w 0x26c6718ea7113a 0x22c3b3834b0c8e 0xb470582b90e56 0x254c62e89250426))) (q (q (w 0x33464b8951129e 0x5dc679825f0ace 0x4400c888f078e 0x36d4062849b0c52) (w 0x183c28f85ba8033 0x1066118018805b 0x1aac3e482a701e5 0x1d2202bc6d30e0e)) (q (w 0xecc373855f0d0e 0x17e305805f0f42 0xb7c013856d0cbd 0x6406f83c280c7) (w 0x17c1a2407b9b6a 0x332c11588dd1c16 0x1f246e1856712a2 0xf541a586470da6)))))) (q (q (q (q (q (w 0x26e44d7825f05b6 0x33cc03d80570082 0x4400c83c71b6a 0x1061d887908033) (w 0x5dc6da8c2f0785 0x9a02bc0191bda 0x1bc4d6889d013a 0x33cc6f6824f0ace)) (q (w 0x268c32e82b7036a 0x249447b89130d3e 0x253c4a9895511fe 0xf1c1f9805712a2) (w 0x554017801102ee 0x15e00c8db50786 0x10041fc89e51a5d 0x1be0668db480bf))) (q (q (w 0x327a03dc019049d 0x1bd46b7802b0076 0x234401e88ff11a6 0x323402f8489135e) (w 0x36d41278567040e 0xf1c4478057078a 0x33cc0bb80191bda 0xd2c323806f0022)) (q (w 0x393c090403d859a 0x15fc18a813880af 0x22fc607405f9136 0x3dc05282390df6) (w 0x6ec1a6406f8912 0xd84033869d0912 0x234c5e689131ade 0x23bc04e8951129e)))) (q (q (q (w 0x93c0a280ab008a 0x33cc045cded111e 0xf0c00c80110002 0xb34005834b07e6) (w 0x1d640a2409d9b6a 0xb341a58cf3013a 0x36d41e180190022 0x6ec11881f6813b)) (q (w 0x4c4316846306a6 0x35bc2be81b100ce 0x284469891311ee 0x25444a789550582) (w 0x33fc4fd8bf30042 0xf0c447834b0016 0x1c8c16685690bf6 0x36d401e8001078e))) (q (q (w 0x37b40088cf3013a 0x2d4c02f40018032 0x23dc098405f8ad2 0x924200806480cf) (w 0x10c1fc8f5306fa 0x3ec54d409d8da6 0x4fc198830704aa 0x2794200823700ca)) (q (w 0x1e6c4aa88f70da6 0x97c00c83c707aa 0xf40008213013a 0xb8406840ab9b6a) (w 0x159c07c859105c6 0x33cc6f6888f1b86 0x1e6c4a88bcd0696 0x15341128633032a))))) (q (q (q (q (w 0xb842448009119a 0x3e45e888ef05c6 0x37b44478dc30ace 0x23dc4a8834b19e6) (w 0x13cc1ea879b12aa 0xd2c323824f0156 0x1c8c00c80110ece 0x27412f8db5078e)) (q (w 0x2601e80010426 0x1d9c1a5844d0f35 0x244d782db00f6 0x84c04e825f07aa) (w 0x441e38db519e6 0x4fa004c001007a 0x15fc11b80ad07da 0xec415188cf11e2))) (q (q (w 0x37b46da85fb0426 0x4467985690032 0x2094462407b8012 0x25428b84db017a) (w 0x4e42dd823708c6 0x23dc2bf857d1ade 0x255416088d31136 0x2da40fa8951129e)) (q (w 0x4349807b04be 0x37b42fd83c705ce 0x33cc2b48db50032 0x17a03dc0090022) (w 0x15f4231869b049a 0x2cda04acb530ad2 0x4940c7864703ae 0x79c431862f0a8a)))) (q (q (q (w 0x2d3c58c88f30496 0x332446788d516a6 0x25204ec5690bf6 0xd5204acb531bba) (w 0xb1446782a3081e 0xeac20882ad00b6 0x23cc431862f0c5a 0x79c3cd8095112a)) (q (w 0xd742b485fb0496 0x2554033809480b7 0x17ec1ae805b129e 0x253c0b6889c80b7) (w 0x97c5b482db0ece 0x1a4c391809d00b6 0x36d44d78ded111e 0x1ec1e38cf30ad2))) (q (q (w 0xf400080090426 0xa12000c0110032 0x90400040098bce 0x46545869e8003) (w 0x2fa43e680170081 0xa5200bc5e70002 0x2fa40004019835a 0x1061f082ba807b)) (q (w 0x2bf403282490339 0x16e000840107f2 0x1da033c5690545 0xf8401c8d2d024e) (w 0xf846d040778002 0x244c239407b8002 0x27c36f8120812b 0x6841f5843c813b))))))) (q (q (q (q (q (q (w 0x2ae3058366813f 0xf46f6824f1ab9 0x41d9828f19e6 0x22a05ec34b02ee) (w 0xaa060cded040e 0x35bc6758003006e 0x249447b80a5027e 0x3447f88d318ba)) (q (w 0x254c4aa82e305c2 0x1e5c64f89af12a2 0x16c244825f0fee 0x37b41278207191a) (w 0x223c00080bd007a 0xb341a586ed0c8e 0xe679856702ee 0x7416d8019135d))) (q (q (w 0x1a200cc0010c16 0x641a2403784fa 0x191c3e6818304be 0xf0c0008213066a) (w 0xb341a586ed0006 0xbc1e180c102ee 0x191c67985670006 0x5dc166834b0dda)) (q (w 0xb6c02c825e8007 0xeec6538cdc8033 0x9a41278019135e 0x226c44e856f0002) (w 0x191c2b783e7129e 0xb340bb834b0426 0x6600183fd0006 0x9744a782fb0129)))) (q (q (q (w 0x93c0e58c2f131e 0x15e40bb85e11bda 0x244c4928270807b 0xa2412c84891136) (w 0x2dd44a78953036e 0xc4402a898f04ba 0x37b411181cb0fe6 0x1bb43c98647111e)) (q (w 0xf0c01781770696 0xf7401b40558c16 0x2424245823b0472 0x332c76a80111e12) (w 0x5dc1a586ed05b6 0x3cea008c3c3005e 0x444d783bb194e 0x1543e6818304be))) (q (q (w 0x82401e856f0c16 0xcd4166834b0c8e 0xc2bc80010426 0x8f400c83c3005e) (w 0x2fbc00040038426 0x54c5c340118006 0x2f6c21f81f11a82 0xecc34384bd16ca)) (q (w 0xb4c3e586f71df2 0xc00283c30026 0x33cc0358001066a 0x272001c2130022) (w 0x8f2008c0010f96 0x327a001c2130006 0xe408a86ed0042 0x1dc2b780010c02))))) (q (q (q (q (w 0x36d46f6817700d6 0xf0a00cc003079e 0x382c0bb80191c3a 0x26bc6da8ded0006) (w 0x866208cf28033 0xff409f81a31c09 0x26c75380211d6a 0x2f3462e8c3119c6)) (q (w 0x18043cb895111a6 0xeec6f680031c16 0x1bb432380ad0002 0x1b640bb87670696) (w 0x1d946da80190002 0x14009821e8033 0x4e0018e0b03aa 0x2008c0110031))) (q (q (w 0x442b780190026 0x44020825e8023 0xfcc00c80010f96 0x400c8005135e) (w 0x2c327801c800b 0x3ad404140118696 0x4e00083bb0f96 0xcfc08585130819)) (q (w 0x4c00087cb00ae 0x400c8005065a 0x441e140058426 0x90406f8db48023) (w 0x10ea009c3c3000a 0x2fa40094019853a 0x97a009c001000a 0x23ec594821300f6)))) (q (q (q (w 0x159c0018e0b1926 0x2c8c0aa8b2b045a 0x382c1e18c9311f6 0xfcc1fa81770006) (w 0x2fa40098cf3135e 0x142f08001000a 0x4fc5918234803b 0x197461b81a911f6)) (q (w 0xa5419681c902f2 0xfcc1e1802f111e 0x246da81550006 0x5c12f80010f9a) (w 0x33cc2b480130482 0x84c002801d068a 0x3f6a000c0050bc2 0x13c1df81fd0592))) (q (q (w 0x1f541698335013e 0x49c69880428007 0x1b246938062800b 0x2d4c5b581db113a) (w 0x1fd45b8400991fa 0x4a4231803303aa 0xb7c07b81f70b26 0x159c323888f05ba)) (q (w 0x349c5d680248027 0x24a44a188fb0d92 0x3adc04380131b86 0x2374484894f0536) (w 0x278c44788ef0012 0x159c6da834b0c8e 0x2ffc69340098002 0xe7c0eb817a8027)))))) (q (q (q (q (q (w 0x33cc00489ae802f 0x4c4f14009859a 0x4e000875905da 0x9c3678e0702b1) (w 0x33cc4f18b610026 0xb7c16e87590c8e 0x417482ed05d6 0xafc10840138696)) (q (w 0x2ff41958c3103de 0x21ac4418027008e 0xbdc014865f0ffe 0x223c05d80b90166) (w 0x15fc000864713c6 0x215424d89af0e46 0x24f447d889d1212 0x191c49488cf1ade))) (q (q (w 0x24a447d81c319e6 0x432389af13c6 0x36d400480130ace 0xb341a58cf3135e) (w 0xbcc66340098482 0x4e3ac864719e6 0xf1c1f081e30005 0xbc46981c91b7a)) (q (w 0x16045b08e0b0d66 0x278c0098b591132 0x1d6410982db04be 0xe000864719e6) (w 0x1d6417582ed16c1 0xe3238cf30006 0xc1a58567127d 0x26bc00483b307de)))) (q (q (q (w 0xe166834b19e6 0x37b44f1824f0125 0x33cc1f280011b6a 0x41e3800313c6) (w 0x1f40d740098482 0x23bc201879b03ce 0x223c1278567026a 0x432389e31bda)) (q (w 0x36d42058cf3135e 0x1d94166834b0006 0xf8a001c0090426 0x400182cd0482) (w 0x26165821c8007 0x7c436b82d12059 0x4e57481fb1e76 0x2200ec56f02fd))) (q (q (w 0xefc3a4874b0aae 0x98432e40098faa 0x3222010c6cf0f06 0xce7ed80e10aba) (w 0xe1200dc5750035 0x16fa01bc0050812 0x1eda01cc57509b6 0xca01ec409000a)) (q (w 0x3d7415440338faa 0xb6c05a80508083 0x1b3c0e04043871e 0x75c47f81be808f) (w 0xfc40bd8943015e 0x223c02180470f06 0x278c4d7825f071e 0x4ec2c240438002))))) (q (q (q (q (w 0x24f40288bab110a 0xb6c36780471a4e 0x4ec04c4051871e 0x14c42388850256) (w 0xfc40bd8943127a 0x219402180510f06 0x234038808f1042 0x253c1398eb71a4a)) (q (w 0xb6c707838f1212 0x26bc4f1888f04be 0x39ea021c0010c8e 0x5a417882ef103a) (w 0x14644d887711fa 0x22742368253020d 0x191c47e80510636 0x7b40474051914e))) (q (q (w 0x3adc029c79b06a6 0x23cc484894f04e6 0xac2fd864700a2 0xc62028c05d1072) (w 0x231404781670072 0x1b343678031008e 0x17ec5a7879b1116 0x34940e7827c8073)) (q (w 0x5ec13989c71d6e 0xe3c65f8909129e 0x15632382db1c1e 0x1fcc4a7894d202d) (w 0x44f1405799fa 0x16e00083bc80b3 0x542031c00107c5 0x412140698002)))) (q (q (q (w 0x1c6000831680d7 0xe2a03bc00106fd 0x4030407b8002 0x1f6000841480c3) (w 0x14a000c0010091 0x23d44a88ec503ce 0x23c47881e48093 0x3b140f383530072)) (q (w 0x11c2fd86cd0d9e 0x6341a986308073 0x1aec02a405380da 0x26bc02c825f0086) (w 0xdc0a780388087 0x3b140f3808702c6 0x1aec1ae87230816 0xe636686cf004a))) (q (q (w 0xf41e980510f09 0xf8401c8951179a 0x1b3c1ae87230af2 0x84c69380470d9a) (w 0xe602c802f111e 0xf4401b856f0631 0xde49e8b4f0f36 0xd74205802f0072)) (q (w 0x102c01b87808073 0x266c4a7403786ba 0xe401b83c3008a 0x1642bc834b0086) (w 0x37b400182cd135e 0x18a01cc24f1b6a 0xe601c8043859a 0x1b247458d270051)))))))) (q (q (q (q (q (q (q (w 0x14fc3fc810e8053 0x9401481931292 0xeac0c7808f0dce 0x3ab476280d50f2e) (w 0x14636686cf0d66 0x3bba02ac1ab19f9 0x122407b803b0ae6 0x250c0e78c5d0252)) (q (w 0x23474b8af702f6 0x3b1475681e700a2 0x37a479c40518c8e 0xd6c04783d70e06) (w 0x2dac3fc8ea70052 0x25444a7895718ba 0x93c053864700a2 0x36d46f689af111e))) (q (q (w 0x16c02c83e5078e 0x1473440398072 0xe402140518812 0x221400d40398482) (w 0x250c49e81cf108e 0x97c1ef82db167a 0x6e4d78059111e 0xe402dc17f0005)) (q (w 0x6e323801a80db 0x1b9c10983e10065 0xb4c15483b3191e 0x20e2b786470072) (w 0x3cec16883a70031 0x6c10983e10faa 0x1acc36786cd00da 0x1a4c01c80590006)))) (q (q (q (w 0x7442340198696 0x191c16d8ec31286 0xcd4109401b80b2 0x69c1d4843f003b) (w 0x182c16980831a62 0x6400d825f02fe 0xe44d787d50696 0x122478340838006)) (q (w 0x386c75b803b035e 0x2f24494802b001e 0x23ec1d08b4f1676 0x382c0ea8c6702f6) (w 0x191c205888f0106 0x5fc2b78059002e 0x26bc1a580190036 0x25ca00dc0030072))) (q (q (w 0x1e0418e894309ee 0x5fc305856f0036 0xc1a586470032 0x10c166803900b2) (w 0xdbc72c40199b6a 0xf0c4cd894f00da 0x666da801900b2 0x6a42ef83370069)) (q (w 0x75c15e401b87c2 0xb0c0de828703aa 0x1e6c6e687990202 0x383c1ea8895129e) (w 0xa9402a403585b6 0x73c44a8909129e 0x5ec4cd8b2700ee 0xf0c005807b002e))))) (q (q (q (q (w 0xf941e389af005e 0x32a200bc34b00b2 0x3cec03586d70492 0x36d4305805907ca) (w 0x97c00b805582fe 0xf1c1f28723006a 0x1644d78db50032 0xd8a00bc0030072)) (q (w 0x1d9c00b401981a6 0x1a200bc0430426 0xb4c19a83e10bbe 0x5a01ac7d50552) (w 0x102403240178482 0x157c1cc4039880a 0x1a634380728087 0x1e1402482e9108d))) (q (q (w 0x1b3c49e8d270052 0xdc2b783190d9a 0x102c3238723007a 0xf0c09b830a806f) (w 0xde12f8037005e 0x5c1098069003e 0x36d44d7888f00b2 0x126c32380031bda)) (q (w 0x18c426682ac8093 0x222c47b803b0b76 0x250c49e8947108e 0x103c02880290ade) (w 0x2ebc047808d07a2 0x1c8c75680d50f36 0x253a01dc647002e 0x11201dc03b0506)))) (q (q (q (w 0x97c01d83c3076a 0x1241e383e50432 0x26bc44780590936 0xc1278ded1b6a) (w 0x2d3c12385948077 0xa44a1893d179a 0x1164408883010e 0xf40a781610419)) (q (w 0xcac104801f04be 0x36d400b82130816 0x14200fc4851bda 0x2fa024c79b07a2) (w 0x15cc0cb81b31046 0x2e6402e80250eb2 0x31745b580211806 0x253c47f8879179a))) (q (q (w 0xccc12f804912a2 0xf1c1f2818b0432 0x6243818045003e 0x12140cf801503ba) (w 0x15e4323803b0766 0x26bc44780590006 0x93c6f6834b1b6a 0x2d4023401f81de)) (q (w 0x33c0e7866105fe 0x23fc43c88470ae6 0x5744528943069e 0x253c3cd8baf01e2) (w 0x383c1c7826711e6 0x16401b864705b6 0x15e419283c7111e 0xf4471740218c8e)))))) (q (q (q (q (q (w 0x2e643cd80d703d6 0x2374484894f0b2a 0xf40c6814e806f 0x383c014825f011e) (w 0x120c381803716d6 0x8424280150312 0x16410980030c8e 0xc9c705834b111e)) (q (w 0x26bc00b8325078e 0x37b4127801f027e 0x1a3c7ed40159b6a 0x155c001859d094a) (w 0x78c19c81a903e2 0x7e3ea82d30426 0x4a010c3e10415 0x178c11440138faa))) (q (q (w 0x1e82014c0430d0e 0x4c1e885f70016 0x4e3ea81fb15d2 0x44c00480cb1a61) (w 0x22404b82050222 0x24244a780130766 0x167400d825f1c1e 0x5c10983210006)) (q (w 0x1f546da89af00b2 0x2600a81a9003e 0xf5416d8e7f02fd 0x15412f40138c8e) (w 0xc1e38db50026 0xd2c00a89af0012 0x8144cd89088027 0xa41d980130786)))) (q (q (q (w 0x16400a82130006 0x241e68e0b1b6a 0x30a004c9af002e 0x6042b7860b07a2) (w 0x97c16d838f02fe 0x10415480350786 0x223c02c82130642 0xf1c3ea83271c16)) (q (w 0x26bc00b813f064a 0x3a740bf40138006 0xca001c00311ba 0x97c1f080210daa) (w 0x1641df80031c1e 0x84c169809f135e 0xe00b83210faa 0xc1e1817300b5))) (q (q (w 0x36d432380130766 0xf1c1938e0b0696 0x5c004813f064a 0xb341208015135e) (w 0x2612481f88007 0x84c001876500c5 0xb9c001c2130ece 0x56023808e8027)) (q (w 0x1acc15583bf0e9d 0xd0c3ea832d013e 0x50c6f140178006 0xfa00dc0130f0a) (w 0xe4c3c3401f8026 0xa675a80028043 0xa5a019c2c70005 0xc040fc8f6505a2))))) (q (q (q (q (w 0x2fec18740358006 0x1f40f880c90336 0xc0cc8f650532 0x874347902c806f) (w 0x2f7c20c809f083a 0x31a01dc1a90faa 0x7c40ef85890152 0xedc14c8fc51cea)) (q (w 0xd0c2cc8f3b0bbe 0x89c001403d8006 0xb8c170814a807f 0x244c44e865b0d3a) (w 0x1ef43d0404191fa 0x24244a7859119d6 0x122c244804111ba 0x102022c647191a))) (q (q (w 0x1ba020c8fd1636 0xb8c17088fb1646 0x13c0e48667166a 0x24245cd8ceb03d6) (w 0x11430986150082 0x32408440498c8e 0x6a414c806502de 0x241be404f8006)) (q (w 0xcbc0014009800a 0x1561d2800280a3 0xa02dc3ad0005 0xc3c00140698612) (w 0x1b6183800280d7 0xa037cafb0005 0xcb400140738192 0x1ee40d800280ef)))) (q (q (q (w 0x205a03ecd530005 0xebc00140838026 0x2267b28002810f 0xa049cfc50005) (w 0x4024001409586ae 0x27647580028133 0xa053c0b10005 0xd1c00140a995da)) (q (w 0x360068002815b 0xa057c0e70005 0x3f0c00140b18566 0x2d60cc80028167) (w 0xa05cc2d50005 0x5d400140bb8686 0x4e00980e8817b 0xa05fc2790005))) (q (q (w 0x7a400140c18522 0x1ee67b807a8007 0x1544d88bfb0165 0x254189806c8187) (w 0x21c1be837917f6 0x4ca036c409000a 0x52403440878186 0x256281869c80d3)) (q (w 0x3160e681071251 0x260fc805b0011 0x222063c4090065 0xc2a014c0290812) (w 0x2f2054c0590152 0x1945fd82d10336 0x34c420480890126 0x37b401480a90786))))))) (q (q (q (q (q (q (w 0xd2c063807700fa 0xd7c63940299b6a 0x4c423879b1966 0x4fc1278567026a) (w 0xd2c3238db5001a 0x1646f68cf30816 0x93c58b400d911e 0x97c1a5800d0766)) (q (w 0x1fa006c02919e6 0xb8c17080eb03fe 0x34940f388d3179a 0x4d4009884711de) (w 0x382c5fa824f0ace 0x36d40148cf3001a 0x37b4205834b0c8e 0x84c02c888f04be))) (q (q (w 0x3df403d80c2801b 0x4e04c805507c2 0xa600680c7010d 0xf4448b844506ed) (w 0x2c1318e09128a 0x1641a583c3005e 0x145dc806e80cb 0x33cc09a805500ca)) (q (w 0xd2c6f6800d0052 0x1644780591b6a 0x1f54001400d82fe 0x159c024400380ee) (w 0xd412f8cf305a6 0x13a2014c88f00ee 0x26c0d28023113e 0x24244a78c31138e)))) (q (q (q (w 0x11430a86130082 0x2c0148e0b0ace 0x1dc00183c3005e 0x141a586471b6a) (w 0x16412f800d19e6 0x1a2001c213111e 0x15403b8f7d006a 0x1400680030426)) (q (w 0x2e545c98c468007 0x33c46380f10a9a 0x300c17084890146 0x2f344238d1f01ba) (w 0x191c2b7801f11de 0x223c6da8ded0bf6 0x2c63a400580b2 0x3602c8db50786))) (q (q (w 0x1c8c01984f30009 0xc1a5825f0816 0x251c0c884ce803f 0x1e6c156815d01da) (w 0x223c36686cf1a4a 0x14c00a402380b2 0x25545b588f71a06 0x1b3c3668023129e)) (q (w 0x23200ac059111e 0x1e6c59a8201018a 0x253c47f888b1a4a 0x1e0424f8943127a) (w 0x1c0c38085fb0c8e 0x31ca011c059111e 0x16407682e50322 0x3f43c24029911e))))) (q (q (q (q (w 0x253c4aa8b6b11ee 0x1b3400a80290f36 0x1c0438180230d9e 0x223c02c825f0bf6) (w 0x2d3466780148047 0x19ac0e48107005a 0x2cc0158c3119c6 0x23fc62e889b11ee)) (q (w 0x253c4aa83810726 0x61c36786cd12a2 0x191c01183b90f2e 0x164447825f0bf6) (w 0x222c1008b94802b 0x250c49e8847169e 0x2c41c0856f0f0a 0xd2c3238015027e))) (q (q (w 0x97c6da8ded0bf6 0x7c10980591c16 0x1200ac0030e46 0x15a42fd87230746) (w 0x36d42058ded19e6 0xd2c12f801500b2 0x4c10940058006 0x3a2c367801a8027)) (q (w 0x19c467893d0f02 0xd7402a801319e6 0x102c6da8ded000a 0x1602c888f0006) (w 0xdd40054013807e 0xecc04b8c8f0dce 0x1dc05d807d007a 0x2d402687d50c8e)))) (q (q (q (w 0x182c00982130696 0x140018db50ade 0x841c8802a8027 0x24f40528d6f0f0e) (w 0x48c17182e1119e 0xefc07f83c30022 0x5c04f82510dce 0x182c58b82130766)) (q (w 0x191c6da801d05a6 0x97c00287d50696 0xc0098cf30ad2 0xda00ac88f00b2) (w 0x9b200bc077042a 0x1cc0f8806b0a66 0x5c69881810d1e 0x1aba00bc0770faa))) (q (q (w 0x13c18f8505038a 0x1c2c39880e307d6 0x5e03b8017077e 0x388c38e8021004d) (w 0xb8c17088fb127a 0xbc008800b0246 0x15a43238db50786 0x223c02c834b19e6)) (q (w 0x2ba400080168023 0x4e2000c0770076 0x381408c88dd1136 0xb8c17081a303ee) (w 0x388c08b40178c16 0x23ec06d846b0272 0x24a4055901311d2 0x1c0438180171b86)))))) (q (q (q (q (q (w 0x182c07f85690c8e 0x164447834b1b6a 0xf6c7598c308037 0x2c7c67181a2803b) (w 0x7400b883f0156 0x3fc00d8c8d0916 0x33cc2b48647027e 0x5e6da860b0696)) (q (w 0x4400b80010425 0x382c3058b170766 0x97c0098cf3002a 0x14001834b1b6a) (w 0x1f5410780be8003 0x524060400380aa 0x3df421b843917f6 0x1dc1f080b91362))) (q (q (w 0xc009821300aa 0x600287d50002 0xf1c6da824f0e09 0x3c32001c05904be) (w 0x1646da802f0016 0xe0008002800b 0x97c6da818502fe 0x4602c8001078e)) (q (w 0x8bc0258efb0991 0x7da009c55f0d0e 0x1c0c30888d31bca 0x1c438289430e02) (w 0x15a43c282e305c2 0x97c1c486470502 0x1646798db5078e 0x1b5c1678c4c802b)))) (q (q (q (w 0x157c34381f900e2 0x5c1f78156802f 0xc1e3825f000a 0x4008801519e6) (w 0x113a008c0590696 0x3dc0fb84dd08c6 0x370c10d88c505c6 0x250c4a2893d0102)) (q (w 0x1c145b787010c2a 0x97c002869300e2 0x36d46e583c7042e 0x223c2b3834b0c8e) (w 0x5fc679400580b2 0x382c0018001000a 0x36d412f81850022 0xe02c8001078e))) (q (q (w 0x140a002cbd71c11 0x23c38e869d113e 0x251430288ff122e 0x191c131800d1286) (w 0x2c01783c30696 0x1ce2008c0591b6a 0xbc005801107b2 0x16ea008c0591b6a)) (q (w 0x222c05b858302fa 0x250c49e804711a6 0xf642b48141011e 0x19aa00ac88f00b2) (w 0x253c62e889b005a 0x5e12d870112a2 0x84c028809d0071 0x5fc6f6401b8006))))) (q (q (q (q (w 0x382c03682170022 0xf1c1a58db50036 0x182008c0030002 0x191c04540098012) (w 0x4a00dccf30ace 0xecc1e1801b0b4e 0x33cc6da800b1df2 0xc0088009005e)) (q (w 0x4e1a58001078e 0x1602c83d70009 0x234c48b80951895 0x227c1318943128a) (w 0x23bc01783c30c8e 0x6e02c8cf30ace 0x23bc00d8005011d 0x159c009813f02e2))) (q (q (w 0xf0c017800b19e6 0x441e380030012 0x161a58db50002 0x1854309801b011d) (w 0x147058217001a 0x36d400880090016 0xc00083c70696 0x9408d88f0800b)) (q (w 0x16444786cf03a2 0x57c1568e328013 0x2374479894f07a6 0x182c1d18009093e) (w 0x2602c856f11de 0x25541cd83530109 0x1c0c06a8eb117a2 0x23bc199800907ae)))) (q (q (q (w 0x182c2b78ded0746 0x29c79d8059111e 0x461e38db50e46 0x16430583330011) (w 0xf1c70582171bda 0x397c00740099b6a 0xddc08a83d10b7a 0x3cec02d824906fa)) (q (w 0x246da860b0ade 0x15a004c7230022 0x2dac5af810d10ca 0xbc0058cfd129e) (w 0xd2c32380090786 0xc1ae8001078e 0x223c6da80050c16 0x34c400c400980b2))) (q (q (w 0x1840018043015a 0xecc00083c7001a 0xd2c0048cf3162e 0x2e6da80050c16) (w 0x3c18e86cf0029 0x17c6e5894f09b6 0x1d40408839118a 0x2c09f817101fe)) (q (w 0x191c37387010e06 0xc1ae83c70696 0x33cc00686930ade 0x36d4002860b0012) (w 0x101a005c0590002 0x4740ad8079015e 0x4e408a80a106f2 0x370c44d8f6f1072))))))))) (q (q (q (w 0x1acc366805d179a 0xe6c1ce8951129e 0x24472c8c770702 0xd7432386870016) (w 0x2c5c1d9855f0006 0x33cc00680610696 0x246da80050c16 0x1644478001078e)) (q (w 0x136c00380828017 0x222c09c85bb0142 0x227c4a1893d1b86 0x3c15a808d0282) (w 0x182c2b7834b03c2 0x165a003c059111e 0x23140b284db0912 0x16ec0238031011e))) (q (q (w 0x226c3c08e990272 0x25444a78bcd16d6 0x85c6e58017000e 0x1a4c0058e0b1afa) (w 0x182c0048cf3001a 0xc1ae80050ade 0xd2c3238001078e 0x90402c888f1b6a)) (q (w 0x1d9403182130ece 0x2cd0426 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  intro h27 h43 h44 h50 h52 h58 h59 h61 h64 h110 h114 h123 h125 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u107 := (R u43 Z2170 43)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466517 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3353,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,(R Z4017 u27 27),Z935,Z935⟩,Z1582,(R u43 Z2388 43)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3581,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1113 7),Z4091,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1749,Z2683⟩,⟨⟨Z566,Z3780,Z566,Z566⟩,(R Z1295 u58 58),(R u70 Z1935 70),Z2823⟩,⟨⟨(R u71 Z729 71),Z3931,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3415,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z998,Z4035,Z998,Z998⟩,Z1618,(R Z2429 u107 107)⟩,⟨⟨(R u1 Z385 1),Z3627,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1152 71),Z4111,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1820 u44 44) u52 52),Z2723⟩,⟨⟨(R Z606 u5 5),Z3827,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1375,(R u7 Z1973 7),Z2858⟩,⟨⟨Z775,Z3953,Z775,Z775⟩,Z1500,Z2264,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨Z141,Z3469,Z141,Z141⟩,⟨Z1032,Z4054,Z1032,Z1032⟩,(R u1 Z1644 1),(R u110 Z2476 110)⟩,⟨⟨Z450,Z3666,Z450,Z450⟩,⟨Z1190,Z4142,Z1190,Z1190⟩,Z1847,Z2761⟩,⟨⟨(R u6 Z647 6),Z3875,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1412,Z2016,Z2902⟩,⟨⟨(R u65 Z821 65),Z3975,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1525,(R (R Z2301 u46 46) u61 61),Z3300⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3521,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1074 6),(R Z4073 u27 27),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u50 Z1699 50),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z503,Z3721,Z503,Z503⟩,⟨(R u57 Z1234 57),Z4164,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1881,(R Z2802 u114 114)⟩,⟨⟨(R u7 Z694 7),Z3907,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1431,Z2059,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z882,Z3993,Z882,Z882⟩,Z1561,(R u110 Z2367 110),Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3375,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z951,Z4021,Z951,Z951⟩,Z1586,(R u43 Z2393 43)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3593,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1122 7),Z4097,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u43 Z1760 43),Z2693⟩,⟨⟨Z574,Z3786,Z574,Z574⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1944 70),Z2834⟩,⟨⟨Z739,Z3935,Z739,Z739⟩,Z1485,(R u110 Z2161 110),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3425,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1002,Z4040,Z1002,Z1002⟩,Z1626,Z2435⟩,⟨⟨(R u65 Z405 65),Z3641,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1158,Z4117,Z1158,Z1158⟩,Z1828,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z618,Z3833,Z618,Z618⟩,Z1392,(R u7 Z1978 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z784,Z3957,Z784,Z784⟩,Z1510,Z2268,Z3245⟩⟩,⟨⟨⟨Z164,Z3488,Z164,Z164⟩,⟨Z1039,Z4059,Z1039,Z1039⟩,(R u1 Z1655 1),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z459,Z3690,Z459,Z459⟩,⟨Z1196,Z4146,Z1196,Z1196⟩,Z1851,Z2767⟩,⟨⟨(R u70 Z664 70),Z3879,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1416,Z2028,Z2906⟩,⟨⟨Z845,Z3979,Z845,Z845⟩,Z1530,(R u110 Z2311 110),Z3304⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3545,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1086 70),Z4077,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u50 Z1707 50),Z2613⟩,⟨⟨(R Z524 u107 107),Z3737,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1270,Z1892,Z2807⟩,⟨⟨(R u7 Z701 7),Z3911,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1451 u61 61),(R u57 Z2070 57),(R u123 (R Z3050 u107 107) 123)⟩,⟨⟨(R Z897 u114 114),Z4000,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1565,(R u110 Z2372 110),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3382,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z974 u52 52),Z4027,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1595,Z2398⟩,⟨⟨Z368,Z3613,Z368,Z368⟩,⟨(R u7 Z1129 7),Z4101,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1775,(R Z2697 u114 114)⟩,⟨⟨Z578,Z3801,Z578,Z578⟩,Z1354,(R u70 Z1950 70),Z2839⟩,⟨⟨Z752,Z3944,Z752,Z752⟩,Z1490,(R (R (R u43 Z2193 43) u44 44) u59 59),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3439,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1008,(R Z4045 u60 60),Z1008,Z1008⟩,Z1630,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z427,Z3652,Z427,Z427⟩,⟨Z1172,Z4121,Z1172,Z1172⟩,Z1836,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z627 u69 69),Z3840,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1404,(R u71 Z1994 71),Z2889⟩,⟨⟨Z791,Z3964,Z791,Z791⟩,Z1514,(R Z2272 u107 107),Z3257⟩⟩,⟨⟨⟨Z190,Z3505,Z190,Z190⟩,⟨(R Z1051 u69 69),(R Z4063 u27 27),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1670 65),(R u57 Z2502 57)⟩,⟨⟨Z469,Z3708,Z469,Z469⟩,⟨Z1204,Z4156,Z1204,Z1204⟩,Z1860,Z2777⟩,⟨⟨(R u70 Z673 70),Z3883,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1420,Z2038,Z2910⟩,⟨⟨Z856,Z3983,Z856,Z856⟩,Z1534,(R u110 Z2358 110),Z3308⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3557,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1095 70),Z4082,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1721,(R u123 Z2625 123)⟩,⟨⟨Z528,Z3758,Z528,Z528⟩,Z1275,(R Z1903 u69 69),Z2813⟩,⟨⟨Z709,Z3915,Z709,Z709⟩,Z1456,(R u57 (R u43 Z2078 43) 57),(R u123 Z3086 123)⟩,⟨⟨Z905,Z4008,Z905,Z905⟩,Z1571,(R u110 Z2378 110),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3388,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,Z4031,Z985,Z985⟩,(R Z1612 u64 64),Z2411⟩,⟨⟨(R u1 Z377 1),Z3619,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1144 71),Z4107,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1798 u107 107),Z2710⟩,⟨⟨Z596,Z3817,Z596,Z596⟩,(R u123 Z1366 123),(R u7 Z1965 7),Z2846⟩,⟨⟨Z761,(R Z3949 u27 27),Z761,Z761⟩,Z1494,Z2260,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3446,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1019,Z4049,Z1019,Z1019⟩,Z1636,Z2466⟩,⟨⟨Z437,Z3660,Z437,Z437⟩,⟨Z1181,Z4136,Z1181,Z1181⟩,Z1841,Z2757⟩,⟨⟨(R u6 Z635 6),Z3866,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1408,(R u71 Z2003 71),Z2896⟩,⟨⟨(R u1 Z806 1),Z3971,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1519,Z2294,Z3294⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3512,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1060 6),(R Z4068 u27 27),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1693,(R u50 Z2547 50)⟩,⟨⟨(R u43 Z478 43),Z3715,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨Z1213,Z4160,Z1213,Z1213⟩,(R Z1874 u5 5),Z2787⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3897,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1425,Z2048,(R u57 Z2928 57)⟩,⟨⟨Z866,Z3987,Z866,Z866⟩,Z1544,(R u110 Z2362 110),Z3313⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3566,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1102 70),(R Z4087 u60 60),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1744 u114 114),Z2678⟩,⟨⟨Z557,Z3763,Z557,Z557⟩,(R Z1291 u58 58),(R u6 Z1915 6),Z2818⟩,⟨⟨(R u71 Z721 71),Z3924,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1477 u89 89) u125 125),Z2117,Z3097⟩,⟨⟨Z926,Z4013,Z926,Z926⟩,Z1576,(R u43 Z2383 43),Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3359,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z947,Z4018,Z947,Z947⟩,Z1583,(R u43 Z2389 43)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3582,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1116 7),Z4093,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1752,Z2690⟩,⟨⟨Z567,Z3782,Z567,Z567⟩,Z1307,(R u70 Z1938 70),Z2824⟩,⟨⟨(R u71 Z730 71),Z3932,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1482,(R (R Z2142 u46 46) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3417,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z999,Z4036,Z999,Z999⟩,Z1620,(R Z2431 u107 107)⟩,⟨⟨(R u1 Z386 1),Z3632,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1153 71),Z4112,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1823 u44 44) u52 52),(R Z2725 u61 61)⟩,⟨⟨Z609,Z3828,Z609,Z609⟩,Z1386,(R u7 Z1974 7),Z2859⟩,⟨⟨Z777,Z3954,Z777,Z777⟩,Z1502,Z2265,(R u123 Z3242 123)⟩⟩,⟨⟨⟨Z161,Z3470,Z161,Z161⟩,⟨Z1034,Z4055,Z1034,Z1034⟩,(R u1 Z1647 1),Z2479⟩,⟨⟨Z451,Z3668,Z451,Z451⟩,⟨Z1191,Z4143,Z1191,Z1191⟩,Z1848,(R u50 Z2764 50)⟩,⟨⟨(R u6 Z650 6),Z3876,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1413,Z2019,Z2903⟩,⟨⟨(R u65 Z824 65),Z3976,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1526,(R Z2302 u61 61),Z3301⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3522,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1076 6),(R (R Z4074 u27 27) u60 60),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u50 Z1701 50),(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨Z506,Z3722,Z506,Z506⟩,⟨(R u57 Z1235 57),(R Z4165 u60 60),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1884,(R Z2804 u114 114)⟩,⟨⟨(R u7 Z695 7),Z3908,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1439,Z2060,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R Z894 u114 114),Z3994,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1562,(R u110 Z2368 110),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z952,Z4023,Z952,Z952⟩,Z1587,(R u43 Z2394 43)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3596,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1124 7),Z4098,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u43 Z1763 43),(R Z2694 u114 114)⟩,⟨⟨Z575,Z3787,Z575,Z575⟩,(R (R Z1319 u89 89) u122 122),(R u110 (R u70 Z1946 70) 110),Z2835⟩,⟨⟨Z745,Z3936,Z745,Z745⟩,Z1486,(R (R Z2167 u105 105) u122 122),(R u110 Z3198 110)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3427,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1003,Z4042,Z1003,Z1003⟩,Z1627,Z2444⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3644,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1163,Z4118,Z1163,Z1163⟩,Z1830,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z619,Z3835,Z619,Z619⟩,(R (R Z1400 u27 27) u60 60),(R u71 Z1988 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z786,Z3958,Z786,Z786⟩,Z1511,Z2269,Z3247⟩⟩,⟨⟨⟨Z187,Z3491,Z187,Z187⟩,⟨Z1041,(R Z4060 u60 60),Z1041,Z1041⟩,(R u1 Z1656 1),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z460,Z3691,Z460,Z460⟩,⟨Z1198,Z4153,Z1198,Z1198⟩,Z1852,Z2768⟩,⟨⟨(R u70 Z667 70),Z3880,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1417,Z2033,Z2907⟩,⟨⟨Z847,Z3980,Z847,Z847⟩,Z1531,(R (R Z2328 u105 105) u125 125),Z3305⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3546,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1089 70),Z4078,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u50 Z1710 50),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z525 u107 107),Z3739,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1271,Z1895,Z2808⟩,⟨⟨(R u7 Z703 7),Z3912,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1452 u61 61),(R u57 Z2072 57),(R u123 Z3083 123)⟩,⟨⟨Z898,Z4003,Z898,Z898⟩,Z1566,(R u110 Z2374 110),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3384,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z977 u52 52),Z4028,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1609 u64 64),(R u43 Z2399 43)⟩,⟨⟨(R u1 Z370 1),Z3614,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1130 7),Z4102,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1778,Z2700⟩,⟨⟨Z579,Z3803,Z579,Z579⟩,(R u123 Z1355 123),(R u110 (R u70 Z1951 70) 110),Z2840⟩,⟨⟨Z755,Z3946,Z755,Z755⟩,Z1491,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3441,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1009,Z4046,Z1009,Z1009⟩,Z1633,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z431,Z3653,Z431,Z431⟩,⟨Z1174,Z4122,Z1174,Z1174⟩,Z1837,Z2753⟩,⟨⟨(R Z628 u69 69),Z3841,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1405,(R u71 Z1999 71),Z2890⟩,⟨⟨(R u1 Z795 1),Z3967,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,Z2276,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3508,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1053 u69 69),(R Z4064 u27 27),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1673 65),(R u57 Z2503 57)⟩,⟨⟨Z472,Z3710,Z472,Z472⟩,⟨Z1207,Z4157,Z1207,Z1207⟩,Z1864,Z2781⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3884,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1421,Z2042,Z2911⟩,⟨⟨(R u50 Z858 50),Z3984,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1537,(R u110 Z2359 110),Z3309⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3559,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1097 70),Z4084,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1724,(R u123 Z2638 123)⟩,⟨⟨(R Z550 u44 44),Z3759,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1277,Z1905,Z2814⟩,⟨⟨(R u71 Z714 71),Z3916,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1457,(R u57 (R u43 Z2080 43) 57),(R u123 Z3087 123)⟩,⟨⟨(R Z919 u27 27),(R Z4009 u60 60),(R Z919 u27 27),(R Z919 u27 27)⟩,Z1572,(R u110 Z2380 110),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3390,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,Z4032,Z989,Z989⟩,(R Z1613 u64 64),Z2412⟩,⟨⟨(R u1 Z379 1),Z3620,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1146 71),Z4108,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1799,Z2713⟩,⟨⟨Z599,Z3823,Z599,Z599⟩,(R u123 Z1367 123),(R u7 Z1967 7),Z2853⟩,⟨⟨Z769,(R Z3950 u27 27),Z769,Z769⟩,Z1496,Z2261,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3454,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1022,Z4050,Z1022,Z1022⟩,Z1637,Z2470⟩,⟨⟨Z440,Z3661,Z440,Z440⟩,⟨Z1184,(R Z4137 u60 60),Z1184,Z1184⟩,Z1842,(R u50 Z2758 50)⟩,⟨⟨(R u6 Z638 6),Z3868,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1409,(R u71 Z2004 71),Z2897⟩,⟨⟨(R u1 Z809 1),Z3972,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1520,(R (R Z2297 u46 46) u61 61),Z3295⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3515,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1063 6),(R Z4069 u27 27),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1695,(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨(R u43 Z481 43),Z3716,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u57 Z1223 57),Z4161,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1875 u5 5),Z2788⟩,⟨⟨Z686,Z3901,Z686,Z686⟩,Z1426,Z2049,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z872,Z3989,Z872,Z872⟩,Z1549,(R u110 Z2363 110),Z3314⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3568,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1103 70),Z4088,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1745 u114 114),Z2679⟩,⟨⟨Z560,Z3775,Z560,Z560⟩,(R Z1292 u58 58),(R u6 Z1918 6),Z2819⟩,⟨⟨(R u71 Z723 71),Z3927,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1478 u125 125),Z2126,Z3098⟩,⟨⟨Z928,Z4014,Z928,Z928⟩,Z1578,Z2385,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3372,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z949,Z4019,Z949,Z949⟩,Z1584,Z2390⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3589,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1118 7),Z4094,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u43 Z1754 43),Z2691⟩,⟨⟨Z569,Z3783,Z569,Z569⟩,Z1312,(R u110 (R u70 Z1940 70) 110),Z2829⟩,⟨⟨(R u71 Z732 71),(R Z3933 u60 60),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1483,(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3420,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1000,Z4037,Z1000,Z1000⟩,Z1623,(R Z2433 u107 107)⟩,⟨⟨(R u65 Z396 65),Z3633,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1155 71),Z4114,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1824 u44 44) u52 52),(R Z2726 u61 61)⟩,⟨⟨Z612,Z3829,Z612,Z612⟩,Z1387,(R u7 Z1976 7),Z2862⟩,⟨⟨Z778,Z3955,Z778,Z778⟩,Z1508,Z2266,(R u123 Z3243 123)⟩⟩,⟨⟨⟨Z162,Z3472,Z162,Z162⟩,⟨Z1035,Z4057,Z1035,Z1035⟩,(R u1 Z1650 1),Z2486⟩,⟨⟨Z453,Z3670,Z453,Z453⟩,⟨Z1193,(R Z4144 u60 60),Z1193,Z1193⟩,Z1849,(R u50 Z2765 50)⟩,⟨⟨(R Z656 u46 46),Z3877,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1414,Z2022,Z2904⟩,⟨⟨(R u65 Z830 65),Z3977,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1528,(R u110 Z2304 110),Z3302⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3524,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1077 6),(R Z4075 u27 27),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1704,Z2594⟩,⟨⟨Z512,Z3733,Z512,Z512⟩,⟨(R Z1237 u27 27),(R Z4166 u60 60),(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1886,(R Z2805 u114 114)⟩,⟨⟨(R u7 Z697 7),(R Z3909 u27 27),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1440,Z2061,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R Z895 u114 114),Z3997,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1563,(R u110 Z2369 110),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z962,Z4024,Z962,Z962⟩,Z1590,(R u43 Z2395 43)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3602,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1126 7),(R Z4099 u60 60),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1769,(R Z2695 u114 114)⟩,⟨⟨Z576,Z3789,Z576,Z576⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1947 70),Z2836⟩,⟨⟨Z746,Z3937,Z746,Z746⟩,Z1487,(R (R (R u43 Z2191 43) u44 44) u59 59),(R u110 Z3200 110)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3433,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1004,Z4043,Z1004,Z1004⟩,Z1628,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨Z421,Z3645,Z421,Z421⟩,⟨Z1168,Z4119,Z1168,Z1168⟩,Z1831,(R Z2750 u125 125)⟩,⟨⟨Z622,Z3837,Z622,Z622⟩,Z1402,(R u71 Z1991 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z787,Z3961,Z787,Z787⟩,Z1512,(R Z2270 u107 107),(R u123 Z3255 123)⟩⟩,⟨⟨⟨Z188,Z3500,Z188,Z188⟩,⟨Z1045,Z4061,Z1045,Z1045⟩,(R u1 Z1659 1),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z463,Z3696,Z463,Z463⟩,⟨Z1200,Z4154,Z1200,Z1200⟩,Z1857,(R u50 Z2770 50)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3881,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1418,Z2034,Z2908⟩,⟨⟨(R u50 Z849 50),Z3981,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1532,(R u110 Z2356 110),Z3306⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3550,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1091 70),Z4079,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1715,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z526 u107 107),Z3741,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1272,(R Z1900 u69 69),Z2811⟩,⟨⟨(R u7 Z704 7),Z3913,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1453 u61 61),(R u57 Z2074 57),(R u123 Z3084 123)⟩,⟨⟨Z899,Z4005,Z899,Z899⟩,Z1569,(R u110 Z2376 110),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3385,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z978,(R Z4029 u60 60),Z978,Z978⟩,(R Z1610 u64 64),(R u43 Z2401 43)⟩,⟨⟨(R u1 Z373 1),Z3615,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1139 71),Z4104,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1796 u107 107),Z2703⟩,⟨⟨Z580,Z3805,Z580,Z580⟩,(R u123 Z1357 123),Z1958,Z2841⟩,⟨⟨Z758,Z3947,Z758,Z758⟩,Z1492,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3231⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3443,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1013,Z4047,Z1013,Z1013⟩,Z1634,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z433,Z3654,Z433,Z433⟩,⟨Z1176,Z4132,Z1176,Z1176⟩,Z1838,(R u50 Z2754 50)⟩,⟨⟨(R Z630 u69 69),Z3854,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1406,(R u71 Z2000 71),Z2891⟩,⟨⟨(R u1 Z798 1),Z3968,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,Z2287,Z3291⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3509,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1056 u69 69),(R Z4065 u27 27),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1679 65),(R u57 Z2505 57)⟩,⟨⟨Z473,Z3712,Z473,Z473⟩,⟨Z1210,Z4158,Z1210,Z1210⟩,Z1866,Z2782⟩,⟨⟨(R u70 Z676 70),Z3885,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1422,Z2043,(R u57 Z2926 57)⟩,⟨⟨(R u50 Z860 50),(R Z3985 u27 27),(R u50 Z860 50),(R u50 Z860 50)⟩,Z1538,(R u110 Z2360 110),Z3310⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3563,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1099 70),Z4085,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1730,(R u123 Z2640 123)⟩,⟨⟨(R Z553 u44 44),Z3760,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1280,(R u6 Z1909 6),Z2815⟩,⟨⟨(R u71 Z717 71),Z3917,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1468,(R u57 Z2081 57),(R u123 Z3088 123)⟩,⟨⟨(R Z924 u27 27),(R Z4010 u60 60),(R Z924 u27 27),(R Z924 u27 27)⟩,Z1573,(R u110 Z2381 110),Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3412,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z990,(R Z4033 u27 27),Z990,Z990⟩,Z1615,Z2422⟩,⟨⟨(R u1 Z382 1),Z3623,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1148 71),Z4109,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1800,(R Z2721 u61 61)⟩,⟨⟨(R Z601 u5 5),Z3824,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u123 Z1368 123),(R u7 Z1968 7),Z2854⟩,⟨⟨Z771,Z3951,Z771,Z771⟩,Z1497,Z2262,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3458,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1025 u5 5),Z4051,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1638,Z2471⟩,⟨⟨Z442,Z3663,Z442,Z442⟩,⟨Z1186,Z4139,Z1186,Z1186⟩,Z1843,(R u50 Z2759 50)⟩,⟨⟨(R u6 Z641 6),Z3873,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1410,Z2005,Z2898⟩,⟨⟨(R u1 Z811 1),(R Z3973 u60 60),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1522,(R (R Z2299 u46 46) u61 61),Z3298⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3517,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1067 6),(R Z4071 u27 27),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u50 Z1696 50),(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨(R Z495 u27 27),Z3718,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u57 Z1225 57),(R Z4162 u60 60),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1876 u5 5),Z2793⟩,⟨⟨(R u7 Z688 7),Z3904,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1428,Z2051,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z873,Z3990,Z873,Z873⟩,Z1550,(R u110 Z2365 110),Z3315⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3569,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1105,Z4089,Z1105,Z1105⟩,Z1746,Z2680⟩,⟨⟨Z561,Z3776,Z561,Z561⟩,(R Z1293 u58 58),(R u6 Z1921 6),Z2820⟩,⟨⟨(R u71 Z726 71),Z3928,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2138 u44 44) u46 46) u58 58),(R Z3104 u122 122)⟩,⟨⟨Z929,Z4015,Z929,Z929⟩,Z1579,Z2386,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3373,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z950,Z4020,Z950,Z950⟩,Z1585,Z2392⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3591,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1120 7),Z4096,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1758,Z2692⟩,⟨⟨Z570,Z3784,Z570,Z570⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1941 70),Z2833⟩,⟨⟨Z735,(R Z3934 u60 60),Z735,Z735⟩,Z1484,(R u110 Z2154 110),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3422,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1001,Z4039,Z1001,Z1001⟩,Z1624,(R Z2434 u107 107)⟩,⟨⟨(R u65 Z399 65),Z3635,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1156 71),Z4115,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1825 u44 44) u52 52),Z2742⟩,⟨⟨Z616,Z3830,Z616,Z616⟩,Z1389,(R u7 Z1977 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z781,Z3956,Z781,Z781⟩,Z1509,Z2267,(R u123 Z3244 123)⟩⟩,⟨⟨⟨Z163,Z3483,Z163,Z163⟩,⟨Z1037,Z4058,Z1037,Z1037⟩,(R u1 Z1653 1),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z457,Z3689,Z457,Z457⟩,⟨Z1194,Z4145,Z1194,Z1194⟩,Z1850,(R u50 Z2766 50)⟩,⟨⟨(R u70 Z661 70),Z3878,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1415,Z2025,Z2905⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3978,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1529,(R u110 Z2306 110),Z3303⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3531,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1079,(R Z4076 u27 27),Z1079,Z1079⟩,(R u50 Z1705 50),Z2606⟩,⟨⟨(R Z522 u107 107),Z3735,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1269,Z4167,Z1269,Z1269⟩,Z1890,Z2806⟩,⟨⟨(R u7 Z700 7),(R Z3910 u27 27),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1450 u61 61),(R u57 (R u43 Z2067 43) 57),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R Z896 u114 114),Z3999,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1564,(R u110 Z2371 110),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z973 u52 52),Z4026,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1593,Z2396⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3610,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1127 7),Z4100,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1773,(R Z2696 u114 114)⟩,⟨⟨Z577,Z3791,Z577,Z577⟩,(R Z1321 u122 122),(R u110 (R u70 Z1949 70) 110),Z2838⟩,⟨⟨Z749,Z3938,Z749,Z749⟩,Z1488,(R (R u43 Z2192 43) u44 44),(R u110 Z3204 110)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3434,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1006,Z4044,Z1006,Z1006⟩,Z1629,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z424,Z3651,Z424,Z424⟩,⟨Z1170,(R Z4120 u60 60),Z1170,Z1170⟩,Z1833,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z625,Z3839,Z625,Z625⟩,Z1403,(R u71 Z1993 71),Z2886⟩,⟨⟨Z789,Z3963,Z789,Z789⟩,Z1513,(R Z2271 u107 107),(R u123 Z3256 123)⟩⟩,⟨⟨⟨Z189,Z3501,Z189,Z189⟩,⟨Z1048,Z4062,Z1048,Z1048⟩,Z1661,(R u57 Z2499 57)⟩,⟨⟨Z466,Z3707,Z466,Z466⟩,⟨Z1202,(R Z4155 u60 60),Z1202,Z1202⟩,Z1858,(R u50 Z2771 50)⟩,⟨⟨(R u70 Z670 70),Z3882,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1419,Z2035,Z2909⟩,⟨⟨(R u50 Z854 50),Z3982,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1533,(R u110 Z2357 110),Z3307⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3555,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1093 70),Z4081,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1720,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z527,Z3756,Z527,Z527⟩,Z1274,(R Z1901 u69 69),Z2812⟩,⟨⟨(R u7 Z706 7),Z3914,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1454 u61 61),(R u57 (R u43 Z2076 43) 57),(R u123 Z3085 123)⟩,⟨⟨Z902,Z4007,Z902,Z902⟩,Z1570,(R u110 Z2377 110),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3386,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,Z4030,Z981,Z981⟩,(R Z1611 u64 64),Z2410⟩,⟨⟨(R u1 Z376 1),Z3616,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1142 71),Z4105,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1797 u107 107),Z2704⟩,⟨⟨Z590,Z3806,Z590,Z590⟩,Z1365,(R u7 Z1962 7),Z2844⟩,⟨⟨Z760,Z3948,Z760,Z760⟩,Z1493,(R (R u43 Z2196 43) u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3445,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1017,(R Z4048 u27 27),Z1017,Z1017⟩,Z1635,(R u110 Z2464 110)⟩,⟨⟨Z434,Z3658,Z434,Z434⟩,⟨Z1178,Z4134,Z1178,Z1178⟩,Z1839,Z2755⟩,⟨⟨Z633,Z3861,Z633,Z633⟩,Z1407,(R u71 Z2002 71),Z2892⟩,⟨⟨(R u1 Z804 1),Z3969,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1518,Z2289,Z3292⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3510,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1057,(R Z4066 u27 27),Z1057,Z1057⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2506 57)⟩,⟨⟨Z474,Z3713,Z474,Z474⟩,⟨Z1212,(R Z4159 u60 60),Z1212,Z1212⟩,Z1869,Z2783⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3886,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1423,Z2045,(R u57 Z2927 57)⟩,⟨⟨(R u50 Z863 50),(R Z3986 u27 27),(R u50 Z863 50),(R u50 Z863 50)⟩,Z1543,(R u110 Z2361 110),Z3311⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3564,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1100 70),Z4086,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1742 u114 114),(R Z2643 u113 113)⟩,⟨⟨Z554,Z3762,Z554,Z554⟩,Z1283,(R u6 Z1912 6),Z2817⟩,⟨⟨(R u71 Z720 71),Z3918,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2083 57),Z3096⟩,⟨⟨Z925,Z4011,Z925,Z925⟩,Z1575,Z2382,Z3337⟩⟩⟩,⟨⟨⟨⟨Z35,Z3413,Z35,Z35⟩,⟨Z994,Z4034,Z994,Z994⟩,Z1617,Z2424⟩,⟨⟨(R u1 Z383 1),Z3625,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1150 71),(R Z4110 u60 60),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1812,(R Z2722 u61 61)⟩,⟨⟨(R Z602 u5 5),Z3826,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1369 u89 89),(R u7 Z1971 7),Z2857⟩,⟨⟨Z772,Z3952,Z772,Z772⟩,Z1499,Z2263,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3467,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1027 u5 5),Z4052,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1639,(R u110 Z2472 110)⟩,⟨⟨Z443,Z3665,Z443,Z443⟩,⟨Z1187,Z4141,Z1187,Z1187⟩,Z1846,(R u50 Z2760 50)⟩,⟨⟨(R u6 Z644 6),Z3874,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1411,Z2011,Z2901⟩,⟨⟨Z814,(R Z3974 u60 60),Z814,Z814⟩,Z1523,(R (R Z2300 u46 46) u61 61),Z3299⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3519,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1069 6),(R Z4072 u27 27),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1698,(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨Z501,Z3719,Z501,Z501⟩,⟨(R u57 Z1226 57),Z4163,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1879,Z2794⟩,⟨⟨(R u7 Z691 7),Z3906,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1429,Z2054,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z876,Z3991,Z876,Z876⟩,(R Z1555 u27 27),(R u110 Z2366 110),Z3317⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3570,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1110,Z4090,Z1110,Z1110⟩,(R u43 Z1748 43),Z2681⟩,⟨⟨Z565,Z3778,Z565,Z565⟩,(R Z1294 u58 58),(R u6 Z1924 6),Z2821⟩,⟨⟨(R u71 Z727 71),Z3929,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3158⟩,⟨⟨Z931,Z4016,Z931,Z931⟩,Z1581,(R u43 Z2387 43),Z3352⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
