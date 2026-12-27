import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit003456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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
private def s2722557 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 131956831289446) (lf 286725) (lf 286725)) (lf 11611185293) (lf 14966972615) (lf 3293467)) (node (lf 113809185431687) (lf 846776247694688404) (lf 140202699514015) (lf 3473761)) (node (lf 100615985488019) (lf 35738356244535) (lf 68726792233005) (lf 98966515908636)) (node (lf 1351717) (lf 11953940561512599404548) (lf 9372081034554964132026) (lf 131953475846196))) (node (node (lf 9463472261) (lf 16040468655) (lf 7583965201) (lf 3211569)) (node (lf 6493974569610265067656) (lf 855784546461073558) (lf 1062977070778040484) (lf 3449251)) (node (lf 102815008792731) (lf 106115691372719) (lf 69826572574767) (lf 105563719991326)) (node (lf 56628540203047) (lf 1035941177349128326) (lf 141304358985967) (lf 13087801408))) (node (node (lf 9597689991) (lf 106114751783081) (lf 188022797295686) (lf 3440961)) (node (lf 14161240211) (lf 1548349) (lf 1044962122311188646) (lf 98965710602256)) (node (lf 846764701413228692) (lf 9371810785588751483038) (lf 62129856946225) (lf 786467)) (node (lf 1035923583082487942) (lf 1679555) (lf 17249050817) (lf 15435874371))) (node (node (lf 92918464454791) (lf 8855301943827497320592) (lf 53332555702301) (lf 3293515)) (node (lf 12147990677) (lf 139100906021045) (lf 15638241449) (lf 12214255640)) (node (lf 122606218043535) (lf 141300197630113) (lf 2056371) (lf 15436415078)) (node (lf 483363) (lf 14027432077) (lf 3383707) (lf 17046683734)))) (node (node (node (node (lf 9518817198302440767492) (lf 16108052592) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709976289488437388) (lf 16040714383) (lf 3522847)) (node (lf 113811198828687) (lf 34638441930775) (lf 1585320401457348688) (lf 3359079)) (node (lf 100065692762246) (lf 35738356211743) (lf 139104396091565) (lf 10469687324)) (node (lf 125905692598437) (lf 1026932878448541828) (lf 139105067180221) (lf 12214362166))) (node (node (lf 10000375941) (lf 12819226767) (lf 131955422773452) (lf 3391797)) (node (lf 7674638256168252850312) (lf 35737953542169) (lf 61029808136231) (lf 3416479)) (node (lf 1286173) (lf 140200686117039) (lf 132507192058063) (lf 126454441230366)) (node (lf 100617059377319) (lf 5436383241) (lf 1153061709118554334) (lf 126456722931776))) (node (node (lf 10134610055) (lf 132504104607919) (lf 1540282755446259734) (lf 3547567)) (node (lf 29138736029715) (lf 35738221977645) (lf 62129454243941) (lf 9664462864)) (node (lf 10551960965571011592206) (lf 11806208975238779568176) (lf 13577312605488510795824) (lf 1925155)) (node (lf 128104984289447) (lf 1925327) (lf 3162371) (lf 16107724912))) (node (node (lf 1155085) (lf 12550856883) (lf 53332690034775) (lf 3359063)) (node (lf 17044108140563) (lf 139101174472885) (lf 909419) (lf 704536)) (node (lf 8191210140627843104910) (lf 1153027620231053472) (lf 137454121795762) (lf 16912810108)) (node (lf 1532079) (lf 1062963875027648652) (lf 3457297) (lf 1925216)))) (node (node (node (node (lf 1204359) (lf 17047576702) (lf 1204359) (lf 1204359)) (lf 3288719375) (lf 7583965263) (lf 3309863)) (node (lf 44533509398537) (lf 1396146674501730326) (lf 193520556802128) (lf 3539303)) (node (lf 1261021641035644936) (lf 69823350956063) (lf 139104127393965) (lf 10469859356)) (node (lf 125906229502117) (lf 5839052807) (lf 140754468946108) (lf 125356540198966))) (node (node (lf 7231862348606289805445) (lf 1450033) (lf 1728659) (lf 3424567)) (node (lf 1812111379) (lf 12819341499) (lf 13208364209916567142438) (lf 3383707)) (node (lf 10478020865789331144716) (lf 140200551866527) (lf 140203773452495) (lf 139648580960286)) (node (lf 127005875314855) (lf 1477224662940811272) (lf 1148555359906676926) (lf 138551351017536))) (node (node (lf 13355901063) (lf 132503030833321) (lf 1558297154291458074) (lf 3424585)) (node (lf 29139004465157) (lf 68723839311917) (lf 132506789404901) (lf 131951059927056)) (node (lf 88521357582479) (lf 1441187618913452080) (lf 132507192107185) (lf 12080971828)) (node (lf 1044931881915957412) (lf 6241787981) (lf 3252619) (lf 17047249022))) (node (node (lf 95117487743109) (lf 1482805) (lf 53332690001951) (lf 3490135)) (node (lf 30238650343447) (lf 103915996946589) (lf 2056427) (lf 876568)) (node (lf 106113677910173) (lf 1614019) (lf 2105577) (lf 12080144436)) (node (lf 1417261) (lf 5436465167) (lf 3326229) (lf 126459138850916)))) (node (node (node (lf 1089541) (lf 7449468967) (lf 62128917192781) (lf 3244331)) (node (lf 97316510998665) (lf 104465887019174) (lf 130307766132901) (lf 3457393)) (node (lf 1261038683667202056) (lf 96111964126363120197550110) (lf 1957999) (lf 10603487262)) (node (lf 1026919682362613892) (lf 98531217821735768159698950) (lf 210015244632158) (lf 131953610063926))) (node (node (lf 4764803079) (lf 62126769446957) (lf 14161584277) (lf 3244351)) (node (lf 14161191059) (lf 12819325083) (lf 127008828350631) (lf 3539327)) (node (lf 103914386186381) (lf 140200551768223) (lf 9372026984762366017742) (lf 12885426211)) (node (lf 127005338427527) (lf 647245) (lf 17249067249) (lf 786499))) (node (node (lf 13745036271623) (lf 106114751733905) (lf 1126021967331868826) (lf 3162443)) (node (lf 10537312403) (lf 106115557187765) (lf 132506789404841) (lf 10603446296)) (node (lf 87421577519247) (lf 141300197744801) (lf 8892402629997261095088) (lf 1597608)) (node (lf 1044931881915941000) (lf 7315628109) (lf 3350935) (lf 876630))) (node (node (lf 774704907479523460) (lf 103915996881045) (lf 52232909938719) (lf 3318163)) (node (lf 47832447000599) (lf 7084401006900703232156) (lf 62129722662957) (lf 17046683672)) (node (lf 105563922088092) (lf 1613893) (lf 16980598971) (lf 125356405981236)) (node (lf 11879686309) (lf 14027448519) (lf 3473689) (lf 138553766936676))))) (node (node (node (node (node (lf 155655) (lf 138553901154406) (lf 155655) (lf 155655)) (lf 15906218149) (lf 16040714439) (lf 3391773)) (node (lf 96217938927759) (lf 103366241058964) (lf 139652943790286) (lf 3490145)) (node (lf 100615985488007) (lf 35738356244511) (lf 139104396091621) (lf 100066027552796)) (node (lf 10773348923200854310916) (lf 15369609413) (lf 2072701) (lf 138550545711156))) (node (node (lf 10000343173) (lf 12819226791) (lf 62128917192721) (lf 3244337)) (node (lf 7674566190327676371080) (lf 35737953558581) (lf 1044961022799544484) (lf 3187075)) (node (lf 120407194837147) (lf 106115691372703) (lf 69826438291535) (lf 10603905054)) (node (lf 56628540137479) (lf 126457193447558) (lf 141304358887615) (lf 12885606464))) (node (node (lf 10134560903) (lf 97318524493969) (lf 188022797295638) (lf 3473729)) (node (lf 7748434236364146507923) (lf 35738222026805) (lf 1071984270166769830) (lf 100065222246416)) (node (lf 846764701413228684) (lf 9371810785588483047582) (lf 62129856716849) (lf 15301640227)) (node (lf 1035927981128999046) (lf 1794253) (lf 141304224686273) (lf 15436636262))) (node (node (lf 92918464454789) (lf 12282405043) (lf 68725987057693) (lf 3342667)) (node (lf 12147925125) (lf 139100906021021) (lf 16175145129) (lf 12885426200)) (node (lf 7010483411371519295630) (lf 869299194305052832) (lf 1859795) (lf 1376363)) (node (lf 10994736881380318609442) (lf 15906480325) (lf 3293453) (lf 15301640288)))) (node (node (node (node (lf 1106053) (lf 16912449643) (lf 1106053) (lf 1106053)) (lf 1433647) (lf 8781650092566125265038) (lf 3227941)) (node (lf 927837190414786694) (lf 11437260579666835849238) (lf 1585320401457348688) (lf 3424615)) (node (lf 13745439023113) (lf 69823350956087) (lf 139104127590605) (lf 10469769244)) (node (lf 99517145063557) (lf 1630279) (lf 141304224653501) (lf 13087719478))) (node (node (lf 11074117765) (lf 16040583343) (lf 131955422773392) (lf 3506485)) (node (lf 7674638256168252833928) (lf 1405158271937331252) (lf 1612349146718330950) (lf 3473789)) (node (lf 51131384569883) (lf 140200686117023) (lf 132507192058031) (lf 10604077086)) (node (lf 96218610196615) (lf 7046995977) (lf 1153061709118554302) (lf 12885778496))) (node (node (lf 11208351879) (lf 132503030849681) (lf 1794139) (lf 3178821)) (node (lf 15944596496389) (lf 35738221977629) (lf 7047274597) (lf 125353990062096)) (node (lf 10551960982613777399830) (lf 1441187619047702584) (lf 13577312605488242360368) (lf 16107044899)) (node (lf 128104984289445) (lf 1794243) (lf 3187075) (lf 16912449603))) (node (node (lf 9887652997286160605188) (lf 12282388627) (lf 69825498701915) (lf 3408215)) (node (lf 30238247673875) (lf 106115557073053) (lf 1941739) (lf 786456)) (node (lf 8191210140627843072142) (lf 1153027620096835744) (lf 1024101) (lf 17047027838)) (node (lf 1925295) (lf 1695823) (lf 3178773) (lf 16107044960)))) (node (node (node (node (lf 1597575) (lf 138554572243056) (lf 1597575) (lf 1597575)) (lf 7449485359) (lf 62128917192783) (lf 3326247)) (node (lf 10035389090457605750792) (lf 11437260579666835849238) (lf 15504023779) (lf 3211631)) (node (lf 1261038683667218452) (lf 69823216705591) (lf 8855504637150434525356) (lf 131951865233436)) (node (lf 125906229436549) (lf 6912794631) (lf 139105000063164) (lf 126456051843126))) (node (node (lf 1105927) (lf 35737416622097) (lf 14698569875) (lf 3506487)) (node (lf 1812127763) (lf 12685107379) (lf 131407277777095) (lf 3441023)) (node (lf 10478164998020038606868) (lf 105015642808479) (lf 140203773452463) (lf 1376291)) (node (lf 127004935774343) (lf 1477237857080344584) (lf 17249067261) (lf 139650862661696))) (node (node (lf 13356032135) (lf 106114751766673) (lf 14967070875) (lf 3457353)) (node (lf 10182728842672787832836) (lf 68723839311901) (lf 15638257893) (lf 138548129792016)) (node (lf 105014166282391) (lf 106115691421873) (lf 141303419363505) (lf 12215189558)) (node (lf 8560081976655523119240) (lf 5436448781) (lf 3260675) (lf 786518))) (node (node (lf 95118293082253) (lf 11363464596172608667668) (lf 69825498701903) (lf 3539287)) (node (lf 47830836387863) (lf 139100905971885) (lf 1941613) (lf 1925144)) (node (lf 106113677910161) (lf 1630403) (lf 2097384) (lf 13087703092)) (node (lf 3288703013) (lf 5302181903) (lf 3375385) (lf 15301697636)))) (node (node (node (lf 1409359877) (lf 7449600047) (lf 53331750395921) (lf 3309867)) (node (lf 114908697043081) (lf 104465887019158) (lf 128108474179749) (lf 3482023)) (node (lf 10404369013426366930962) (lf 106115691405495) (lf 69826572574823) (lf 11275583518)) (node (lf 1026919682631049348) (lf 127007486173319) (lf 210015244632126) (lf 138550679928886))) (node (node (lf 2617368583) (lf 62126769446929) (lf 1613973) (lf 3350935)) (node (lf 10403111059) (lf 16845889723) (lf 131407143297191) (lf 9663873040)) (node (lf 103914386137229) (lf 7084410014100092207262) (lf 8855513644349823500462) (lf 548899)) (node (lf 127005875298439) (lf 745549) (lf 17249067201) (lf 1597536))) (node (node (lf 1677795335) (lf 132504104607913) (lf 68725987057755) (lf 3195211)) (node (lf 12147925139) (lf 106115557187741) (lf 15638257833) (lf 286744)) (node (lf 105014032031895) (lf 106115557105825) (lf 9445818464106941382832) (lf 1376342)) (node (lf 385069) (lf 100344827939109294114897932) (lf 3449251) (lf 1925206))) (node (node (lf 918828892453707908) (lf 103366241173668) (lf 69825364418639) (lf 3375457)) (node (lf 47832446984211) (lf 9298023808194401697964) (lf 68727060930637) (lf 86871887822876)) (node (lf 105563922071696) (lf 6778626117) (lf 17114816731) (lf 126455917625396)) (node (lf 12685025453) (lf 14966989007) (lf 3490073) (lf 139653278580836))))) (node (node (node (node (node (lf 286727) (lf 139653412798566) (lf 286727) (lf 286727)) (lf 15906349229) (lf 13893165199) (lf 3522845)) (node (lf 113810124972175) (lf 1499191) (lf 122610177917086) (lf 3514795)) (node (lf 86871553228934) (lf 69823350956091) (lf 132507057823949) (lf 105563585773596)) (node (lf 99517413531813) (lf 13758931077) (lf 1711436585126035516) (lf 139650057355316))) (node (node (lf 11074084997) (lf 11745419407) (lf 132505178595473) (lf 3309873)) (node (lf 7674638247921714299016) (lf 31339772813337) (lf 1062977070777794724) (lf 3219847)) (node (lf 102815008776339) (lf 140200686117047) (lf 110621361578709332567638062) (lf 10603986974)) (node (lf 10846928735012479320070) (lf 4765294601) (lf 141304358756543) (lf 12885688384))) (node (node (lf 11208302727) (lf 132503030849705) (lf 188022327394326) (lf 3506497)) (node (lf 1220629) (lf 35738222026781) (lf 1071983720075411622) (lf 105562780467216)) (node (lf 846763051944411276) (lf 1581121) (lf 62129722499121) (lf 15435874339)) (node (lf 1035927981531652230) (lf 1695939) (lf 17248952513) (lf 1925187))) (node (node (lf 79174032212100) (lf 12550840499) (lf 12839492372788972978204) (lf 3457357)) (node (lf 810733704834072708) (lf 106115557138605) (lf 1080992019110461608) (lf 548888)) (node (lf 8191075032088930599054) (lf 1153027620231151792) (lf 1859763) (lf 1925288)) (node (lf 1433773) (lf 13758931085) (lf 3293455) (lf 15435874400)))) (node (node (node (node (lf 1204357) (lf 16913358972) (lf 1204357) (lf 1204357)) (lf 3288719399) (lf 1712209) (lf 3211559)) (node (lf 26939175854089) (lf 1396149973103861798) (lf 193520556818524) (lf 3457383)) (node (lf 31337759301653) (lf 35738356146207) (lf 139104127590573) (lf 125354795368476)) (node (lf 125906229469349) (lf 5839118407) (lf 140754468946156) (lf 12214517814))) (node (node (lf 11074183301) (lf 16040452239) (lf 131955422757008) (lf 3522869)) (node (lf 1204243) (lf 4228358203) (lf 1612349146718330918) (lf 3506557)) (node (lf 51131384569877) (lf 105015911309471) (lf 140203907735759) (lf 131951999451166)) (node (lf 127005338443943) (lf 7047094281) (lf 1153061709118423230) (lf 15772155968))) (node (node (lf 13355835527) (lf 106114751766697) (lf 6376104027) (lf 3227975)) (node (lf 29139004497941) (lf 68723839311925) (lf 7584161895) (lf 126453501706256)) (node (lf 10551960982613777367054) (lf 1441187619047702576) (lf 13577312604388730732592) (lf 16912449571)) (node (lf 128104447385737) (lf 1053962173398220994) (lf 3195139) (lf 16913031292))) (node (node (lf 9887797121270329483268) (lf 12550824083) (lf 53332690001999) (lf 3424599)) (node (lf 47830433718291) (lf 139101174472877) (lf 1958123) (lf 15301640216)) (node (lf 8191210140077751713934) (lf 565315) (lf 1024053) (lf 100067638165556)) (node (lf 1925307) (lf 5436465223) (lf 3227925) (lf 16912449632)))) (node (node (node (node (lf 1597587) (lf 139654083887216) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 6510223437) (lf 3162411)) (node (lf 10035389090457605734408) (lf 1396149973036613654) (lf 1053968771944571074) (lf 3285391)) (node (lf 10330428896601853558792) (lf 34638307647519) (lf 9298240007368015970476) (lf 138548935098396)) (node (lf 810742502202318980) (lf 56630687948871) (lf 140754468831420) (lf 12214689846))) (node (node (lf 1006706695) (lf 62126769446959) (lf 1728709) (lf 3522871)) (node (lf 10134659219) (lf 12685107355) (lf 131407277777063) (lf 3473791)) (node (lf 10478164998020038557708) (lf 140200551833775) (lf 131407143362735) (lf 12080021539)) (node (lf 100617059360903) (lf 1477237857751449608) (lf 141304359002353) (lf 704579))) (node (node (lf 7305658333200028598407) (lf 132504104607917) (lf 14698569883) (lf 3490121)) (node (lf 10182836931262867980292) (lf 68723570810909) (lf 128108608659625) (lf 139647641436176)) (node (lf 122606352326807) (lf 106115691421857) (lf 141303419347121) (lf 12886278208)) (node (lf 1044928033423917192) (lf 6241755205) (lf 3293443) (lf 15301640278))) (node (node (lf 112710479126669) (lf 103915996995749) (lf 69825498701855) (lf 3359067)) (node (lf 30238247673863) (lf 139100905971869) (lf 68727060930661) (lf 16107044888)) (node (lf 106113677893777) (lf 1728707) (lf 17114833147) (lf 12080300084)) (node (lf 3288702989) (lf 7449731087) (lf 3408153) (lf 15772450916)))) (node (node (node (lf 4630585349) (lf 11879702695) (lf 7584096337) (lf 3326251)) (node (lf 114910844559501) (lf 100617260679318) (lf 130307497435301) (lf 3539313)) (node (lf 10404369013426501148690) (lf 106115691405471) (lf 62129856897071) (lf 98966650126366)) (node (lf 1368103) (lf 126457663250626) (lf 210015244501054) (lf 139650191573046))) (node (node (lf 2617434119) (lf 11215908654132681342992) (lf 14094467220) (lf 3375425)) (node (lf 14161207443) (lf 16845856923) (lf 1071984270166999238) (lf 85771570872336)) (node (lf 6936696433977169445004) (lf 9371810785588751548590) (lf 9372026984762365821102) (lf 1597475)) (node (lf 819750800968704134) (lf 12175328519692063703106) (lf 141304358904001) (lf 15301640259))) (node (node (lf 1677795333) (lf 132503030800529) (lf 53332555816989) (lf 3244363)) (node (lf 99516339626117) (lf 139101174472891) (lf 16175145189) (lf 1376280)) (node (lf 122606218076311) (lf 141300197728433) (lf 2056419) (lf 1376352)) (node (lf 876589) (lf 14027432133) (lf 3514795) (lf 16107044950))) (node (node (lf 9961593105863934074886) (lf 103366241173652) (lf 69825364418591) (lf 3408225)) (node (lf 47832447049751) (lf 9298023808194401632412) (lf 68727060930605) (lf 10469269532)) (node (lf 303139) (lf 5167947781) (lf 17114816699) (lf 12080472116)) (node (lf 15906250925) (lf 16040730831) (lf 3522841) (lf 15435915366))))) (node (node (node (node (node (lf 286739) (lf 16107044971) (lf 286739) (lf 286739)) (lf 15906218125) (lf 16040845519) (lf 3490079)) (node (lf 113810124955783) (lf 34638441930791) (lf 53332690051153) (lf 3539297)) (node (lf 100066162565266) (lf 35738356211759) (lf 132507057823917) (lf 13087506460)) (node (lf 95119098552453) (lf 15369543813) (lf 141304224768189) (lf 105565330604086))) (node (node (lf 13221568645) (lf 16040452263) (lf 132505178579089) (lf 3375413)) (node (lf 7674638256168252850316) (lf 35737953558553) (lf 1892455) (lf 3391869)) (node (lf 981886983818403986) (lf 106115691307167) (lf 140203907735783) (lf 125354929586206)) (node (lf 10847144907794593103878) (lf 5436399625) (lf 140204578824383) (lf 125357211287616))) (node (node (lf 13355786375) (lf 106114751783057) (lf 1540282755446259734) (lf 3522881)) (node (lf 15944596496403) (lf 68723839311931) (lf 1908841) (lf 9664380944)) (node (lf 846764701413179532) (lf 35738356260913) (lf 13577312605488510992464) (lf 876579)) (node (lf 128104447402149) (lf 1794255) (lf 1157564759124345024) (lf 16107044931))) (node (node (lf 92368171745412) (lf 12148170899) (lf 1826911) (lf 3359055)) (node (lf 1237015) (lf 106115557138589) (lf 893035) (lf 1597464)) (node (lf 8191210140627843104918) (lf 1153027620231151776) (lf 1728691) (lf 16107503728)) (node (lf 1532077) (lf 15906480269) (lf 3326223) (lf 876640)))) (node (node (node (node (lf 1597573) (lf 17046683755) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 6510223439) (lf 3227943)) (node (lf 44533509398543) (lf 1396149973103861782) (lf 193520556818512) (lf 3506535)) (node (lf 31337759301641) (lf 69823350956079) (lf 130307497500845) (lf 126454307012636)) (node (lf 125905424130181) (lf 6912925767) (lf 1153060609606910140) (lf 12214599734))) (node (node (lf 13221798021) (lf 8781505959783715618958) (lf 1794259) (lf 3359031)) (node (lf 1543675923) (lf 4228341787) (lf 1612345848116068390) (lf 3359103)) (node (lf 51131384569869) (lf 140200551866551) (lf 140203907735727) (lf 138549069316126)) (node (lf 100616656707719) (lf 1477237857751449668) (lf 1153061708313116862) (lf 131954281152576))) (node (node (lf 11208417415) (lf 97318390276241) (lf 6241869851) (lf 3375433)) (node (lf 29138736029701) (lf 35738221912093) (lf 7584161893) (lf 9664552976)) (node (lf 105014166282395) (lf 1441187619047669808) (lf 141303419363565) (lf 17046683683)) (node (lf 792726454291169416) (lf 1679437) (lf 3227907) (lf 17046683715))) (node (node (lf 86321394720901) (lf 837769598330101906) (lf 69825498701911) (lf 3473751)) (node (lf 17044108140551) (lf 139101174472861) (lf 1925347) (lf 15435874328)) (node (lf 88521357631633) (lf 581699) (lf 827445) (lf 105565196386356)) (node (lf 128655344124076) (lf 7449747535) (lf 3277077) (lf 17046683744)))) (node (node (node (node (lf 106662426886276) (lf 139654889193596) (lf 106662426886276) (lf 106662426886276)) (lf 3154436111) (lf 7583965261) (lf 3195179)) (node (lf 97316511015053) (lf 105015642742935) (lf 1876069) (lf 3375473)) (node (lf 1261038683667218440) (lf 69823216672799) (lf 9298226494919463764140) (lf 139648446742556)) (node (lf 1026915284316102788) (lf 56630687883271) (lf 2089087) (lf 15772074038))) (node (node (lf 2617319431) (lf 35737416605713) (lf 1728661) (lf 3211577)) (node (lf 12013707411) (lf 16845873339) (lf 128108608413863) (lf 3506559)) (node (lf 86322065875085) (lf 140200551833759) (lf 140203773255855) (lf 12214255651)) (node (lf 127005875364007) (lf 1477237857751433224) (lf 141304359002305) (lf 1597526))) (node (node (lf 1122313) (lf 132503030833297) (lf 16846119067) (lf 3539273)) (node (lf 99516339626131) (lf 68723570745373) (lf 16175145191) (lf 10469212184)) (node (lf 122608365609119) (lf 141300197744817) (lf 9445818464107210014896) (lf 1376323)) (node (lf 1044931881915957384) (lf 7315497029) (lf 3326211) (lf 15435874390))) (node (node (lf 112711552966797) (lf 103915996995733) (lf 69825364451415) (lf 3277149)) (node (lf 47830433718279) (lf 139100905906333) (lf 62129722662989) (lf 16912449560)) (node (lf 88521290514576) (lf 1859779) (lf 16980599003) (lf 12080382004)) (node (lf 7315267629) (lf 100949364644900102929432590) (lf 3424537) (lf 131956697071716)))) (node (node (node (lf 2483134469) (lf 12819243183) (lf 6510223377) (lf 3178801)) (node (lf 97317584773257) (lf 104465886920854) (lf 1062977070778040516) (lf 3252619)) (node (lf 87421711769747) (lf 140200686117051) (lf 69826572574799) (lf 100066161770526)) (node (lf 30239724199943) (lf 113263053914246) (lf 1720444884026638398) (lf 12885450816))) (node (node (lf 4765048839) (lf 11216124826914795126800) (lf 52232641372183) (lf 3408193)) (node (lf 12013756563) (lf 9224227824150620029082) (lf 1071984270166999206) (lf 11275468816)) (node (lf 720662262378037388) (lf 9371810785588751548574) (lf 1974385) (lf 704547)) (node (lf 1035927981531660455) (lf 1695949) (lf 17249050865) (lf 15302418532))) (node (node (lf 1677860873) (lf 8855301943827497320616) (lf 68725987057741) (lf 3260747)) (node (lf 10537312389) (lf 103916399665309) (lf 132506789388457) (lf 12080021528)) (node (lf 122606218076303) (lf 141300197728417) (lf 2056403) (lf 15302197348)) (node (lf 385059) (lf 15906513101) (lf 3547567) (lf 16912449622))) (node (node (lf 87420906365063) (lf 99517749035156) (lf 140202699612319) (lf 3440993)) (node (lf 47832446984199) (lf 1564735) (lf 62129722466349) (lf 11275567132)) (node (lf 319523) (lf 6778560517) (lf 16846119099) (lf 15772057652)) (node (lf 12684992677) (lf 14027448463) (lf 3277083) (lf 15772467302))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x110240cc3090695 0x1a8433f481b871e 0x98c14d481d8bee 0x208618b859c903f) (w 0xc7e18f832903dd 0x17cc2f08669088d 0x11c42234823822e 0x209e3588668904b)) (q (w 0x1ac431748298c9e 0xa3c416c5f31057 0x2082418c113105f 0x1aa4353482188ea) (w 0x512419c67d0d4f 0x159425f483587ca 0x20e607c8112906f 0x17ca41dc51b0b35))) (q (q (w 0x20fe221883d904e 0x19b42ed86b30b39 0x210e07e828e9083 0x1aba422c5750b19) (w 0x210422148478d62 0x49a424c0fd08fa 0x2092425c26b04d2 0x16cc422482581e6)) (q (w 0x1fb42e087a4909b 0xc7419381ee909f 0x180e354860290a3 0x214e2ba85b70b21) (w 0x21562dd85b30f61 0x215440b85c10f65 0x21662ba859090af 0x1be442dc2e910a5)))) (q (q (q (w 0x1ac433d485d8dee 0x123c430c6af10bf 0x219633d848e90c7 0x219e346869b0cdd) (w 0xa6a434c337053d 0x217c334486b866e 0x21be334844090db 0x1302438c86d0881)) (q (w 0x1a1434148738362 0x167243ac6450d07 0x15d42c7487790c6 0x21ee131886a90f3) (w 0x6140c687f503dd 0x21fe185859c90fb 0x18f2440c6b10c79 0x6140f748839056))) (q (q (w 0x221e12681ee910b 0x1652444c6b10d2d 0x21c4247488b8a06 0x223e441834e911b) (w 0xef430d86790cc1 0x99c13e489183c6 0x5a44ac0db1127 0xfcc220489781b6)) (q (w 0x226e17485909133 0x18760f185d90c39 0x7ba44ec2f50b21 0x98c13e489f8af2) (w 0x228e0fc81ee9143 0x130a314c6a90c51 0xbd413e46a98362 0x6a414f48a581c2))))) (q (q (q (q (w 0xcbe19781ee914f 0x10f2440c8810d5d 0x16cc2b948a98ace 0x1a2635886889157) (w 0x1aba30dc61b03c5 0x6cc0eb48899112 0x9340c281d8915b 0x22c6440883a915f)) (q (w 0x22ce2f086690885 0x22de24788b58cf6 0x22da45cc4630269 0x220c1a548b788de) (w 0x225e07188969177 0xb2c3ef85c10f45 0x220c14542d585aa 0x22f6185828c8517))) (q (q (w 0xa3245fc63d0695 0x1bda460c30b1176 0xf8c28a48c38ada 0x114e2298482918b) (w 0x120e0b581630802 0x1b7a2bfc57f0ad1 0x16c437c48c78ada 0xa3422082ff08de)) (q (w 0x1102464c62f0cd2 0x232e31985dd0ce2 0x2336185846f051a 0x1acc467c6a10cd9) (w 0x1942469c44111a3 0x235e33f88d58d42 0x236e24788d9876a 0x18c246ec5750b51)))) (q (q (q (w 0x237e35986318d42 0x21ba470c59d051a 0x15ac1c0486f88de 0xef432c85cb0c96) (w 0x122400e845f08b6 0x193c33d83b5075e 0x1b94378886f0bc2 0x145232cc41d08de)) (q (w 0x238e24f84a30406 0x14540fe820303b1 0x239e20e886491cb 0x2fc09285810ad1) (w 0x39c17f86d902da 0x1abc223859d1042 0x5c47385e10cd2 0x1bb44718435070e))) (q (q (w 0x6c43708659099e 0x1b8c2e086f70dba 0xfac1e383bf0de6 0xe7c20284010ae6) (w 0xe2c02984b906e6 0x1ba42378597096e 0x10ec14140bf8a7e 0x63425084a30b16)) (q (w 0x196617981ee824b 0x62c13f828304ca 0x9fa357c43b0712 0x10c42b448a99152) (w 0x7bc00b82650af2 0x22a2474c1850316 0x49435788e9112e 0x1b8446682a30dbe)))))) (q (q (q (q (q (w 0xe2c1b981b1035a 0x12e425b8053033a 0xb8432c46af8de6 0x1b72474c27d0cb3) (w 0x2fc1a285c70d5e 0xe7c2b983bf0a7e 0x165c25b805306e6 0x234c43f40bf8dd2)) (q (w 0x1b8c36e81b10dc2 0x11bc05f86f50b8a 0x12dc1c586e90ae6 0x1abe42f862e817f) (w 0x1b7242fc88504fd 0x63446348858362 0x15c36e88e50942 0xde437b864f0762))) (q (q (w 0x2322472c6f311c6 0x1b7c0f782a30afa 0x2326379818d0312 0x14541028283118d) (w 0x6740d688c90942 0x23942f086f30dee 0x1b8436e86f5083a 0xe2c471843b110a)) (q (w 0x1bcc25c84bb096e 0x2216131827e8de7 0x1bcc463c56b0dd9 0x16ec2dc86f70dc6) (w 0x15cc05f86f90b66 0x1ba41cf83bf0802 0x2fe25b805306e6 0x762379c46f0881)))) (q (q (q (w 0x48c22c48c980c6 0x239613281ee88b3 0x7ba475c2a30519 0x1672476c2e305ee) (w 0x11d443b48ef90c2 0xae419e48778622 0x175a0b2c16b02ca 0x155446245d78bb2)) (q (w 0x12840ec84a303fa 0x7fc0f745d9831a 0x207c13f827d065a 0x35c00b48c584c6) (w 0x23ce134856891e3 0x224a47ac6850ce1 0xbfc2ce489381ae 0x23e613481ee91ef))) (q (q (w 0x15ca47dc30b11d5 0x107424748fd896e 0x240618d836691ff 0x1234481c8750695) (w 0x21c6438848c920b 0x1232483c41d0921 0x19c4222490990da 0x2a2485c6330bba)) (q (w 0x18cc148490d82de 0x111c487c6710bba 0x244e2be81ee9223 0x2232488c0f91221) (w 0x8c41a8488d883a 0x19563428654922b 0x17f2488c9110f0d 0xbac42845fd8bbe))))) (q (q (q (q (w 0x245e0b8836b06d2 0x123a48cc0e7022d 0x173c004491b8846 0xf7c28b45cf8ba2) (w 0x59a2e8c5570ab6 0x39c08941678242 0x1db40d88750923b 0x6dc47c829a923f)) (q (w 0x248e131827a9243 0x247a31ac5df0c69 0x99c00b491f854e 0x249e0d681ee924b) (w 0x18b2494c2a71179 0x64449145df8bbe 0x24ae46b84908c5b 0xeba496c41d0ecd))) (q (q (w 0x18640f1492f883a 0x1dac0d8879c8c33 0x19741de4931854e 0x24ce16c81ee8cbb) (w 0x24d617882df03dd 0xa0c13e818b1249 0x158415b885e924b 0x107c36a485f89e2)) (q (w 0x1a6634d8698926f 0x12442a689398d02 0x16cc2dc88129277 0x205c2df8814927b) (w 0x11fc22c493f927a 0x5bc05549418af6 0x2516016827c9287 0x9f24a3c02500cd)))) (q (q (q (w 0xa9c3b6494983fe 0xa943b7494b8552 0x15ca4a6c94b0f0e 0x17042b9494f8b7e) (w 0xc2c447892892a3 0x194e34d865292a7 0x255e08c89558bf2 0x19ec2f0862f1251)) (q (w 0x19041a74929891e 0x256e02f86be92b3 0x224aec50d0941 0x15ca2e4c5cb0b92) (w 0x243c22245cb8b8e 0x23c24afc0f9121f 0x24d4491827d005a 0x13c448948f184c6))) (q (q (w 0x23c60db88f09227 0x1d524b0c17306c5 0x215a4b1c753054e 0x6c43aa49319262) (w 0x259e0d8876a92cb 0x19042fbc6a10bed 0xd3c4b5c11312d3 0x25be02b891892db)) (q (w 0x1bca4b8c3090525 0x16aa4b9c46f1212 0x3cc38f49758aea 0x1e8c237891092ef) (w 0x25e602e81189223 0x25bc054497b819e 0x1b1c2f9816f02ca 0x8c411d85e10e12))))))) (q (q (q (q (q (q (w 0x254c0d6862f05aa 0xc2c3ad88eb1182 0x1f74391840507f2 0x1e8c1cf87750f1a) (w 0x119c029819d06e6 0x17044a6847508de 0x1d6a0b2c5bf0b66 0x59623781650362)) (q (w 0xb5633d85e110dd 0x230620e886f891e 0x17043aa48eb8716 0x1cc0b7814692fb) (w 0x1d6c475876692ff 0x2fc47e81650b7e 0x23343ed48eb8362 0x123a4c0c7970f5a))) (q (q (w 0x23043cc45438a86 0x1f72460c38b0f1a 0x23044668929083a 0x253448848c18716) (w 0x594475894d1182 0x170405f819d0716 0x1f820b2c8fd0b7e 0x6741c5879d12be)) (q (w 0x160c0b285b31262 0x5944b380bf11fa 0x24920b2c8fd0b66 0x1dac460c1ad0cb2) (w 0x14c44b85b31022 0xdcc1cf48eb86e6 0x6f413188e89223 0x1d6c237886e91d3)))) (q (q (q (w 0x21be1c58767083a 0x1e5c3d682a71301 0x23ac43781b11182 0x17042df8165112e) (w 0x6741c5837311fa 0x5a0b2c0bf00a6 0x159c133843d004e 0x6140fd827f03b2)) (q (w 0x5a3cbc897124a 0x9fc2b4818b0862 0xf243cb88e5112e 0x6b4492885f073e) (w 0x14c44b84b9096e 0x25cc3b5479786e6 0x7bc15b82b10b62 0x9f437f81ff08c6))) (q (q (w 0x6f413188f1110a 0x12ec029838b06e6 0x15ac3af41bd8eca 0x10c400b819310bf) (w 0x1afa437c3730ad2 0x25c402f871b121a 0x17742f98633022e 0x3e433486710bc2)) (q (w 0xbf43aa8963088a 0x251c43785810b76 0xdcc44b838b04fe 0x1d4c07c87650ed2) (w 0x1d541af816a8b03 0x1acc410887f0e36 0x11bc223866d0bb6 0x99c2d881090ed6))))) (q (q (q (q (w 0xf1c1c585810ac2 0xe7c20083f9080a 0x1d6c3a980f906e6 0x176e33d848c8b03) (w 0x99c00b802f0879 0x160413e82830ace 0x7a4111821d036e 0xe7c20081bd03ca)) (q (w 0x12e425d819d0eb6 0xdcc0298897017e 0x5943cb876911fa 0xe7e1c384a2837b) (w 0x45a2c0c6690889 0x176a2eec35112d2 0x18bc148466d88c6 0x15b43cd45e18bc2))) (q (q (w 0x19c608f81408c5f 0x18ba410c073014d 0x257c3ef486f82ca 0x2fc0ce838b0ada) (w 0x1ec2437c86f02ca 0xc8c24148978ada 0x111c436848e9183 0x45a475c46f11cb)) (q (w 0x118c37f48f192aa 0x24962b68768921b 0x24a643781b102ca 0x24c63ad846f0ed5) (w 0x257e218826b0ad1 0x259e06c811f0185 0x24a60de89290ea1 0x23ae3c0841d11d5)))) (q (q (q (w 0x3e42dd85c50f0a 0x16c24b9c7750eda 0x1cc48981ef0662 0x1c74380816f0146) (w 0x2394248847108c6 0x16e43608781083a 0x45c3c2805700be 0x19ec4b9876f119a)) (q (w 0x3e42c086b10be6 0x21bc3ba87830eda 0x67449481b1035a 0x59405f84bb0716) (w 0xfe420083c9037a 0x5c442540a3880a 0xc8c460829b02da 0x3e438e876d0b03))) (q (q (w 0x1e1447580e701e6 0x247c3b785bb0b8a 0x6f405f838b0eea 0x28c2028401078e) (w 0x6c42c0871a837b 0xf1e2028401078e 0xde426788e30f21 0x1a8432883b1076a)) (q (w 0x1e6420e848f0cfe 0x39c08780f3078e 0xf2425c84b70716 0x23fc3cc43c7877e) (w 0x1d9a25cc67b0793 0x12e40d8858191fe 0x111c33486b10cf6 0xf1e1c585c7078e)))))) (q (q (q (q (q (w 0x1d6a25cc9650f0d 0x1e72328c931078e 0x6c43c683c708de 0x12e42e285bb0ca2) (w 0x28c0de82a50552 0x12dc2b98165017e 0x1de2051c0531222 0x107447240bf8ad6)) (q (w 0x6f62df855a82cb 0x5021e3c3171091 0xad417d44b78246 0x22e112808a856b) (w 0x24ca25cc90b0529 0x7fc17e465185ca 0x21262b687768cd3 0x1282145c28b069d))) (q (q (w 0x15b440b484b87c6 0x230605187ee90df 0x1d72466c96b06a1 0x1fb442480a30f2e) (w 0x28c47e88c10b66 0x11f4188859c8f2f 0x156c1ef85569093 0xd9c12386509183)) (q (w 0x7e413d48eb86d2 0x242e04180a891fb 0x1aca48fc51b0b31 0x79c12f49298d42) (w 0xd0212fc21f0682 0x1302499c1e503ce 0x4124b2c4d30926 0x41a4b5c00d0016)))) (q (q (q (w 0x7fc13e826704c6 0x41e4b58199032e 0x248a0ccc53303dd 0x7ba4a2c263128a) (w 0x9ea175c2db05d6 0x79e0f38265032e 0x25ce1da89550221 0x14e02880530539)) (q (w 0x12fa4c0c4030a79 0xc8417549838926 0x24024c2c36906d6 0x95412481ef05d6) (w 0x24a43454901930a 0x1a3634d868c9253 0x26160ce80e70539 0x9fc13e82b10cd1))) (q (q (w 0x214410e83688cd3 0x21424c3c2e50ca2 0x26261b3836b04a6 0x91c4c5c083045d) (w 0xb94328898710a2 0x158413e49879312 0xc8412a81ee931b 0x263e1b3836b0636)) (q (w 0x26460ce838b0981 0x7ba4c9c1b70531 0x48415f49958636 0x265e4688442857f) (w 0x5024ccc3250531 0xe3c3ee499b8242 0x228e10f88a2933b 0x16aa4cfc0470981))))) (q (q (q (q (w 0x159413d49a18aba 0x26962b2827e9347 0x1ea4d3c2210b55 0x175c00449a987ce) (w 0x26ae041816a8baf 0xcba4d6c2b10681 0x7a417e432f866a 0x26c60c9827e935f)) (q (w 0x16ac4d9c2270531 0xa724dac575066a 0x26de131881f0446 0xd344dcc8810b3d) (w 0x26dc4d649bb8a36 0x252413f49ad903e 0x191e32486469293 0xccc14f822502d5))) (q (q (w 0x26f6210854c844b 0x21224dfc38f095d 0x26b24e0c47d132e 0x98c13e89b7118a) (w 0x26b6192881e918b 0x270e13189b50cb1 0x2824e2c9130b55 0x15a24e3c0450096)) (q (w 0x13c14c49c98172 0x273626986ec9397 0x146c25889290b3d 0x1a8434549cf871e) (w 0x1a8611089128d17 0x274617682dd03dd 0x274e4e8822112e9 0x244a304c6490c11)))) (q (q (q (w 0x27562d785ad0a5e 0x244c0f783310b59 0xac100819693af 0x12e025808a93b3) (w 0x14ea045c4ed0a71 0xdcc1ce453989da 0xe861b983a0873b 0xe2224ac3770929)) (q (w 0xdcc1d1438986e2 0x14ee276853c8747 0x1452289c4eb0a25 0x13ac28b451589d6) (w 0x14f627689808a2f 0x69a0d2c17f0349 0xdb41c041a782fe 0xe661b783988703))) (q (q (w 0x60a292c4e90a49 0x132c4df417d82fa 0x25c607e89708307 0x22624c0c1731311) (w 0xa9c4a9489988f6 0x26261ae89d292a7 0x261a4dfc4cd139d 0x1754004498782e6)) (q (w 0x17362e680088bab 0x78a004c5d30011 0x185c0f145d38c2a 0x185632d83bc83c7) (w 0xef230bc65f0779 0x198c1de465b8cc2 0xf6e33283da877b 0x11421fbc66707ed)))))))) (q (q (q (q (q (q (q (w 0x1ac41fb44518cea 0x1146358845087ef 0xf6a2f4c69b0bd1 0x1a142fd43db8d36) (w 0x181e34286068bf7 0x174a302c6490c09 0x1a942e645d38d46 0x78e35281e28b9b)) (q (w 0x17b230ac6a50c29 0x1a7c30545ed8d3e 0x183e34f860e8c17 0x22324c69f0c99) (w 0x1a5430b40098d2a 0x178e33c85e28c2f 0x18022f2c6790bc9 0x19e42ea46018cf2))) (q (q (w 0x193633c865a8bab 0x184a2f3c63b0bcd 0x18ec2f846138c76 0xf161e280168be3) (w 0x5a1bac375002d 0x1cf400b437186e2 0xdce1b980168c77 0x5a1bbc377002d)) (q (w 0xf2c00b43c18782 0x196e3ac80168797 0x5a32fc7bf002d 0x1f3400b46618f42) (w 0x19963e880168cc7 0x5a333c7c9002d 0x1e2c00b46758f6e 0x1a163e180168cf3)))) (q (q (q (w 0x5a34ac6e7002d 0x1dcc00b469b8f76 0x5e38380168d3f 0xf3200ac0150799) (w 0x4c1e6400f801e 0xf36490829e8027 0x17621a9c3531311 0xc2442145d989c2)) (q (w 0x1a9631a828e8d47 0x8142c846b18d72 0x982383c5130dcf 0xbf413e4261843e) (w 0xbf62b0857d1292 0xa6a39ec26704fd 0x13d44de4759865e 0xe3c3bd47738476))) (q (q (w 0x16b4115833a8f17 0x9fa19dc57511ba 0x1c1c2c647a18316 0x1a860fd86a08e0f) (w 0x27441a9832906d1 0x91c12989948f6f 0xda23ddc36b06ce 0xde421e47bf8642)) (q (w 0x1ede3db83668f87 0x79c132802d04f5 0xa0c4ec814683cf 0x1f3620e83b68f93) (w 0x227a3e8c92b076d 0x227e2ca859103fa 0x65a490c5750b59 0x9ec13e802d0406))))) (q (q (q (q (w 0x24ae2ca85910ac2 0x79e13281e704f9 0x91e129824703dd 0x1672129c0eb0b9d) (w 0x10641de498988d6 0x13dc2a349958826 0x273e13282be937b 0x274e28c84670b51)) (q (w 0x276636181750e05 0xa3a4edc8610919 0x11ac24649dd81d6 0x27862bc859093bf) (w 0x277a004c0090bdd 0x5bc38245ef88ba 0x31c2ea49df8d8a 0x279628d84aa93c7))) (q (q (w 0x3c00980150cc1 0x27a62db892093cf 0x94a4f5c0730141 0x31421e40f581ea) (w 0x27b628d854684a7 0x12424f7c8470b39 0x84c2cf45458a8a 0x16dc43c4213841e)) (q (w 0x262e199898a93e3 0x3524f9c3371241 0x103c32e40098012 0x27de174892293eb) (w 0x173c33b80c708c9 0x16624fcc65d0c2e 0x8440a649fb89d2 0xfbc2cc4211841e)))) (q (q (q (w 0xd2a1f7c473091e 0x197a181c2c70606 0x27f600780150026 0x279a4ffc0e30cc5) (w 0x142443c47ad8f5a 0x79c0f7487985e6 0x14ac0db84be93cf 0x280e2da88789403)) (q (w 0x5400780130ce9 0xc841b24a058fb6 0x235e46b83b6940f 0x23642484a09891e) (w 0x279e32c89e691b3 0x282e2fb86410695 0xd3a506c9690231 0x20ac14749b99372))) (q (q (w 0x17e432983b6941f 0x92418f89c49423 0xeca4e2c5bd04aa 0x38445043b386fe) (w 0x17ec08b4a1385ce 0x276e4ed859c942b 0x285e4918945032d 0x12fa50cc52b0985)) (q (w 0x16e429385a90aba 0x157425e4a1b89ae 0x286c29380a30b52 0x275250dc5b909ae) (w 0x287617889350672 0x287e239846b0c99 0x20b608b882d0525 0x2886239846b0cb9)))))) (q (q (q (q (q (w 0x2482511c2031245 0x8ac3284a258b66 0x5cc4c0898711d6 0x106e20d849091d7) (w 0x92612a824903dd 0x16ba12ac879063d 0xb94328831f0a66 0x158447e81ee85cb)) (q (w 0x16bc2d683650a66 0x207424742e585ca 0x235c24448798232 0x384071801691af) (w 0x23f61738282802f 0x5a4c3ca0f0c79 0xc2c507401781b6 0x25662fb8958944f))) (q (q (w 0xd3a24ac4ef0929 0x28a61858a270c7a 0x1662515c22b0a71 0x28b6246886190c2) (w 0x244c0f783310b55 0x51a517c2570496 0xce42d54a3180ea 0x270c50b4a338a5e)) (q (w 0x264e1998992946b 0x28de070893504f9 0x163a51cc07f0141 0x15d44e18a351446) (w 0x28bc2ad4a238b66 0x28d60788722945f 0xa3a51dc3fd0a75 0xe2251ec0f10612)))) (q (q (q (w 0x16c1cc4a3f87c6 0x5321ccc3b7075e 0xa32520c0f10612 0xa42146c3070342) (w 0x18642ea80f50346 0x1a4c2924a438c36 0xdbc1b683ae8a4b 0x2a401080a68d27)) (q (w 0x291e11b8350948b 0x12fa524c1a90531 0x165c25e8a4b8f2e 0x293e238871a949b) (w 0xd0a528c41f091d 0x1d4219fc33f03d2 0x1da21a1c75f0ade 0x211c41d4a538ad6))) (q (q (w 0x295e23e844294ab 0x163252cc4670881 0xc943db4a5b8a06 0x274412487be8f6f) (w 0x12aa124c98f05ba 0x151a3dfc66f0d1a 0xe3c3b0498f8d32 0x297e42f876894bb)) (q (w 0x267a4e2c5271389 0x22d4246499f808a 0x1d841c7887094c3 0x1acc34584ac94c7) (w 0x27c2533c59f14cb 0x14bc4e883650aa2 0x293c3ad452f92ea 0x1ede2db87b68aa3))))) (q (q (q (q (w 0x9224f8c5b712e9 0x209c40d42498b86 0x110c144859c8b87 0x1532144c827108e) (w 0x24c45304a698846 0x11c41c788e494d7 0x16e43b34a6d883a 0x29c628d859e94df)) (q (w 0x65a539c31108ea 0x12aa24dc02f0936 0x274e1c7881b13a6 0x65e13f8949032d) (w 0x29d628381910941 0x10f4017849d147d 0x9f42b085670b26 0x135c2b9449d8506))) (q (q (w 0x12f405184be94ef 0x29e6238848e8147 0x128253dc38b0de5 0x17c41de4a7d8926) (w 0x29fe26e85728be3 0x124c24f4a818b72 0x39c2214a8389a6 0x1bfc51b89b70eb6)) (q (w 0x19ac33e848d08c6 0xd144b182630eca 0x19ae36e82a90ea2 0x196a4d9c22b1365) (w 0x64c542c1010206 0x15ac4e0875f0e36 0x26dc442876b01ce 0x258c1318765146e)))) (q (q (q (w 0x1bfc070875b068a 0x1b74154875108c6 0x554015813e950f 0x16c4082865b02ba) (w 0x29ba015c55f0862 0x10f424d8573083a 0xcd414c81b50056 0x2524442848f150e)) (q (w 0x28dc4d980e1136e 0x98c3b284630dfe 0xd144b182a90ea2 0x1d6c07388b50dba) (w 0x118c37f8a37136e 0xd144b182630eca 0xae36e82a90ea2 0x6d60738a610eb5))) (q (q (w 0x1d441a28963136e 0x29be01586dd0552 0x38c543c9b110bd 0xac0da4a8984c6) (w 0x44404686be836b 0x5e4079814d138e 0x8c43b5886b0e36 0x1824423834d0b3a)) (q (w 0x1a1c33d86470bfa 0x196c17f829d091a 0x4d40348a8901b6 0x6d440f8669018a) (w 0x28dc37f82d30b06 0xd144b1826314de 0x1b7415487510eca 0x1d6c33586030056))))))) (q (q (q (q (q (q (w 0xa640ce81828057 0xccc3af868d0ec2 0x41424c866f1326 0x157c218858d0886) (w 0x22142b9849b087a 0x19644db80e71292 0x98c13e875b0eca 0xaa43a8834512c6)) (q (w 0x259408340698dba 0xe3c3b08993036e 0x1d9c20e88e50716 0x39c3ad80690b7e) (w 0x221413e8659136e 0xd144b182630eca 0x1da436e82a90ea2 0x36c32d40698056))) (q (q (w 0x1d44034808d81c6 0x207a034c6dd0552 0x20ea083c2631396 0x1d8428d84c914ca) (w 0x40c14e819d0376 0x1dac2df87671266 0x1d7c50b8a231256 0xbfc13183450eca)) (q (w 0x1a0c47f41b5820e 0x29cc335c6b70933 0x164c38d85030ece 0x26dc0f782bb065a) (w 0x1d940c8832f0ed6 0x272e05486be938f 0x16fc53f4a17883e 0x103421189ca94cb)))) (q (q (q (w 0x16cc4e185908847 0x97c21149c38aea 0x87c50b425f8a7e 0x97c3b38a6513ce) (w 0x5e44998877081a 0x12408180430e36 0x229403481070eca 0x258c131802b0ed2)) (q (w 0x1b741548751068a 0x271c3b0425f8ed6 0x19640dd8923036a 0x270c12f89b7053a) (w 0xac3b482630eca 0xaa43a88069020e 0xae36e834512c6 0x1ec034c0a502ed))) (q (q (w 0x214c17682ef06a6 0x12402183c30852 0x554082896b090a 0x6d612a852e8093) (w 0x107c3e481750d7d 0x3e43a888e501c2 0xac3aa86dd054a 0x97e40d875a84ab)) (q (w 0xb6e16d8247122d 0x123c33d882704bd 0x134c3b38761083a 0x1d542dd85731502) (w 0x108e2b5875f0056 0x122452c2ef10a5 0x1d4c14f89b504d6 0x14bc15282270a6e))))) (q (q (q (q (w 0x1d441b489f11242 0x27441748353063e 0x16dc36e876505da 0x1d54211876910a6) (w 0x124c05140498056 0x146c3b0835389a6 0xd4c12f87608847 0x15ac516875f0a32)) (q (w 0x19ec41380490ed6 0x29943b3452f891a 0x272e2cc851b138f 0x1d844f3c4d30ae5) (w 0x29824e5c5c11396 0xabc18c410d821a 0x26242288a2d0436 0xe342e786390cba))) (q (q (w 0x3e407980ed01ee 0x1a1c2fe811111b2 0x86e246867b108e 0x86c08783a5088d) (w 0x19ec413837f06f6 0x2982086c10d091a 0x1d6c08688d7021e 0x1d8426b8767083a)) (q (w 0x1d7c2b984c704be 0x14bc3b485c11396 0x123433d8827108e 0x1b743b187570e66) (w 0x1243b5802b0eaa 0x209c221875a821b 0x123c504867b021e 0x24aa087c6dd083a)))) (q (q (q (w 0x15bc3a8821b85d2 0x1d9c01587550b8a 0x97e24b84c7021e 0x170c35f867b14a1) (w 0x17143b2890102ea 0x135c3b0802b0eaa 0x95417387508633 0x1bfc18c8753054a)) (q (w 0xe3c12f876908c6 0x1d9c26b87610eb6 0xac3aa86dd021e 0x9562638497021a) (w 0x1adc0c182870b39 0x111c33788f50d1a 0x44212fc38f01f2 0x18dc07982ab019a))) (q (q (w 0x1afc0b986150e36 0x294412483a9081e 0x17cc33d8769091e 0x1bfc2e1846308ba) (w 0x139412f87530632 0x1d8c3ab8765094e 0x1dac01587550dba 0x4341ea84970092)) (q (w 0x175a124c2550eb6 0xef422180ed01ee 0x16540fe836484bf 0xbfc07382ef079a) (w 0x11744c484430dfe 0x22641fb42ab8eca 0xc66413851f071a 0x1da414482ab0ea5)))))) (q (q (q (q (q (w 0x211c18c825f08b6 0x1074247867b104e 0x9243b084d70ece 0x1d8c3ab87330eb6) (w 0x1dac01587550dba 0xdfc08683d50092 0x97a124c57104aa 0x116c1bf831908be)) (q (w 0x1d9c20e84cf021e 0x15cc2e085c50ed2 0x1d8c3ab8733104e 0x43401587550dba) (w 0x436024876b0492 0x15ca087c7bf088d 0x10743b382558b8a 0x1d54086867b091e))) (q (q (w 0x4363ad82490056 0x108a124c4f3131d 0x19ec42385990a32 0x17143b3841d091e) (w 0x146c26987608513 0x19ec42385990ae6 0x1d7c144841d091e 0x1d54024876b021a)) (q (w 0x29fc3b342ab8056 0x4343af82890556 0xac3aa80490ed6 0x5d4123836a8057) (w 0x43643384ae8093 0xa64073819d088e 0x22242a342898536 0xb6e16d89808557)))) (q (q (q (w 0xd9c2d7822105d5 0xea648b81710656 0xf3601584710eb5 0x16bc2d689b31225) (w 0x12d40e043f7865e 0x16bc08382990847 0x7941e6871b066e 0x119c3b2857307ee)) (q (w 0xaa43a882630056 0xf3636e89630eaa 0x16cc3b4808d150d 0x21ac080865b079a) (w 0x258c19b810704c6 0x1b743aa82a90ea2 0xac498802b0aa2 0x5cc1238362879b))) (q (q (w 0xc4e189859a848f 0xb942318a5d11b1 0x15f43b4841f00be 0x16b449086ff0d7e) (w 0x1c6c19583a911d6 0x1b743b2875b08e2 0x15cc263802b08ce 0xac49883cd0b76)) (q (w 0xfde2dd85ac85cb 0x119c14d85611262 0x1dac23a871a88a3 0x154225ac3250646) (w 0x2662228c4510206 0x16bc2b089b30846 0x24c42dd85730b5a 0xa943a984b508a2))))) (q (q (q (q (w 0x119c36e82e50ea2 0x1112015c3cd0056 0xe3c22242e5904e 0x108e18d88a2879b) (w 0x1d72228c21d0381 0x108c491402b8056 0xb9432783b48847 0x116c2348a60896b)) (q (w 0x154607c84448a5f 0x44a31bc4930ad1 0xa9c0894639819a 0x22262b587bc8f7f) (w 0x210244cc2a7069d 0x1f3c46bc46f0616 0x15442e085b30f3e 0x138c3ab490186de))) (q (q (w 0x131c1d7841d0f8e 0x15cc329836d06de 0x15b43b849818cde 0x272e28c8352931f) (w 0x19ca50bc36f0aa1 0x170444d46a58d4a 0x8e41648350945b 0x2a1e177859094df)) (q (w 0x2a2629684810b5d 0x163a545c8270aa1 0x163e286857505da 0x44a417c82f0f7d) (w 0xa3a546c449107a 0x15ca547c0f1054a 0x261c1a54a918b76 0x2a4e28c84aa930f)))) (q (q (q (w 0xaf615e82b90b59 0x232e18488cb1085 0x1122444c8890f95 0xc5c547444981f2) (w 0xf8e1f18512951f 0x2a561b6836f125d 0x52c54bc6070c65 0xa9c0788a3d0612)) (q (w 0x2a6e2ae8a4c9533 0x45a54ec4e10ae5 0x28ac2d64a9f80be 0x131c2b94a2b8b52) (w 0x2a8e50b86e49543 0x21fa552c25d0ab5 0x1f3c3cf8aa788de 0x1bcc46885b90b8a))) (q (q (w 0x1e7e1b785b90f9e 0x49a554c46f123d 0x145222bc57908ae 0x124c2514aab840e) (w 0x2abe185828e955b 0x2ac611d84210a95 0x1ee2559c2050a29 0x2a5632984c7152a)) (q (w 0x1a24444857513a5 0x1bcc34987cf0c9e 0x136c27087c10f6a 0x2a54337841d0eae) (w 0x15cc3dc836f098e 0x14641a988888d27 0x1adc55485990f82 0x11bc1b7844111ea))))))))) (q (q (q (q (q (q (q (q (w 0x17042dd87cf0f72 0x240437248898d26 0x14fc3dc85970b8e 0x222644487890d26) (w 0x263a480caa30f11 0x1d5c3de84930bb2 0x133426780570f82 0x19bc32983af0762)) (q (w 0x16cc3e5841d1202 0x1f141b788890f9e 0x1ed434987b906da 0x1a4e185859a86db) (w 0x15ca3dec8630b3d 0x10ec13f47c589c6 0x1e7c4c08a1690c7 0x1e243dc836d0f8e))) (q (q (w 0x1d4055436d8dca 0xdb43da4427884e 0x1e26233848e86db 0x29f23cfc4710919) (w 0x6c40ea4889831a 0x140c2da858c9203 0x6c414e49818aea 0x274e26b894e931f)) (q (w 0x221250bc51912e9 0x10ec2514a7d831a 0x273e19889ce952b 0x92c0f78913126a) (w 0x88429d425784ae 0x221e12088869547 0x2aa60d6824503ad 0xf661ec844d0779)))) (q (q (q (w 0x127c0ff802f0329 0x222c2c6855d0942 0x6920cac5bf0a06 0x113625584af0432) (w 0x9fa257c49310e5 0x25d2445c26301c2 0x3e41474ab5865e 0x7ba55cc82b156f)) (q (w 0x16442c682050562 0xb401181ce9577 0x61c12781d2957b 0x13542574abf80c6) (w 0x8b42048538895f 0x2b062378442845b 0x1cca561c56d0e69 0x1d342b5874309c2))) (q (q (w 0x18d435c883a958b 0x18f44238848958f 0x23d435b88489593 0x1ccc53e87429597) (w 0x60c4338446959b 0x281c0f74867871e 0x24ac0e585790406 0x15cc4fb85910b2a)) (q (w 0x27de3a485c105d2 0xe3c4df82ff0511 0x136c27187450e96 0x98c39984c702fe) (w 0xfbc2f880d48513 0x17f433d86b70226 0x118c339882711ea 0x4530844308be))))) (q (q (q (q (w 0x11bc3a3873b000e 0x6138874d0a5e 0xbfc3a281b10531 0x19ec423859d123e) (w 0x1ccc3a5841d091e 0x11bc1318289129e 0xb4c51b86fc8513 0x167435c86470696)) (q (w 0x39c40f89b705fe 0x1d24144874d0002 0x1bf2000c46f04c6 0x248c24682f108c6) (w 0x7bc35b81850d06 0x1c6417f832d0b3a 0x39c079881f136e 0x4015846f0e92))) (q (q (w 0x17c62b587428513 0x118c37e80e114fa 0x4015846f091a 0x62378289116a) (w 0x251413e80b50c75 0x41c14c81a90cb2 0xa261318749103e 0x46c095808f0699)) (q (w 0x23dc144408f80fa 0x179c047411b88de 0x113c30b83bd0bfe 0x123c24683d107e2) (w 0x7840ef8007000a 0x5340a587470e76 0x1adc32386090d06 0x1d12002c4750d72)))) (q (q (q (w 0x11f43a1800790ce 0x75c39f84e109b6 0x23e073817f0086 0x1e0bf84db000d) (w 0x163a080050235 0x1d3c39980e70e7e 0xccc19a87390e32 0x46e17f8321136e)) (q (w 0xd141a0800503cd 0x40c38c80e705fe 0x9f405a863b0e7e 0x46c32c894504c6) (w 0x1ce2002c5970e92 0x288a002c00513ee 0x196413d832f030a 0x4ae13187490236))) (q (q (w 0x18ec24a82bb1391 0x6140d781b103de 0x1ccc0efc2630e92 0x4ac3a78005053a) (w 0x196413d827d128a 0x1613187490236 0x9ec002818d0e65 0x98c3a4811b0cb2)) (q (w 0x141448732800b 0x29620680a4800b 0xbc413d81850e65 0x1cfc4e0874f065e) (w 0x18ec08181070e32 0x39c131874901ba 0x282c08940dd816a 0xcbc047874e8237)))))) (q (q (q (q (q (w 0x41c3a481850396 0x23e0818719009e 0x61449181fb039d 0x46c3a7802b065e) (w 0xbfc39f87410002 0x1d240838043009e 0x1bf416980c501ce 0x6002874d01ba)) (q (w 0x18ea06ec4e10be1 0x605a800101c6 0x143a6856b1599 0x107446c40018002) (w 0x23c21181d68237 0x18ec0838043009e 0x251413e827b016a 0x2922047c2630e92))) (q (q (w 0x23c328812b8642 0x1d2400087390e66 0x36c334400184c6 0x1d24328881f126a) (w 0x98c0008005136e 0x8c06e81d8811f 0x1d340d7808f0c76 0x98c49a8669053a)) (q (w 0x7fc0fd80050ca2 0x26dc40f82b103de 0x1639987490002 0x9ec399818d03bd) (w 0xa74002894504fa 0x98c000881f136e 0x38c3d040018db6 0x62c01181d4800b)))) (q (q (q (w 0x37607989c0811f 0x260a0e5c4670885 0x159c13f41df836e 0x18d417f829483c3) (w 0x60c3a78691144a 0x1c3a2846708de 0x1e0bf857309b6 0x3e40038a9d0e85)) (q (w 0x1cfc3a080010e6e 0x25d2003c7330db6 0x103424742898a4e 0xbc62e08006852b) (w 0xc2c470846f0e7d 0x1cdc0bf85b30e9e 0x1ce400387410002 0xa9c36d400785e2))) (q (q (w 0x1ce40008737000e 0x88441b400785e2 0xd0646f859a85e3 0x138c1a6c5b90ae5) (w 0x108e0038ac487e3 0x17c607c82a70521 0x17fe003856b0e99 0x17620bfc17f0be1)) (q (w 0x31402b8573134a 0x18cc2fd87bf022e 0x1c3a4817f054e 0x1cfc07c818d0846) (w 0x1d12003c0010e6e 0x17c62cc891f1396 0x16ec3a7846f132e 0x1cfc07c87410ae6))))) (q (q (q (q (w 0x1c39c80010e6e 0x17fc3a184230db6 0x17fe2378598800f 0x1d2a003c0070e65) (w 0x18ee211800704aa 0x23d4560834d0e9d 0x1b6c07c817f0c66 0x1c3a5863b0e72)) (q (w 0x1cdc39f87410846 0x118c24840018002 0x5fe0d68a18800f 0x108e25f84031221) (w 0x293231dc0011585 0x9a414c46918a4e 0x1bf62af843c8db7 0x1c66000856f0e69))) (q (q (w 0x1d2c38c85f10e85 0x16cc3a7846f0b7e 0x1d0431d874d0ae6 0x1074247867b108e) (w 0x1d3c23785bf0e96 0x18ec3a685730b66 0x235c56045f18e82 0x1d0a38cc0f90c77)) (q (w 0x439a84e10ade 0x242a000c7330be2 0xc441a545f18486 0x1cd61e884648e67) (w 0xa5215fc269057d 0xc944f8429588ce 0x1ce62dc8a768e6f 0x1cfa348c4d70d21)))) (q (q (q (w 0xf9c55540018002 0x163e2db858e8e77 0x2aa2144c5b50511 0x139c1ec45b589b2) (w 0x5fe26c817e87b3 0x1dca39fc4c913c9 0x15d417e4741899e 0x1d0e1538a3c85fb)) (q (w 0xc623a2c2a71031 0x16f40da431988f6 0x10b41df842a836b 0x10b62d988588857) (w 0xc620cac4dd0329 0xf940a143198822 0x406589e28823 0xbd44c6889c8e8f))) (q (q (w 0x138c4a7474981c2 0x15cc27187548e97 0x20f42a8474d8b7e 0x111607684448e9f) (w 0x20fc0894773871e 0x12ae1c784aa8f43 0x15a241ec7f513f9 0x3b4221483f8aea)) (q (w 0x20a6414855090b3 0x219a44ec0fb0521 0xe2421e48df81ce 0x26362b5880c9307) (w 0x265e23a84710fc1 0x265c391846f0e61 0x26fe29984c2932f 0x16c22d0c5a10ad1))))))) (q (q (q (q (q (q (w 0xefc4c149c18a66 0x278e07e8a569393 0x6624f2c519045d 0x23720ccc4c509da) (w 0x8642a549f78b66 0x11dc2cc420d841a 0x3cc23c844293fb 0x281e2b1843c88f3)) (q (w 0x282e24783d10919 0x17322e4c0010b91 0x42eb45cd8002 0x173e00085ce8baf) (w 0x186a2eac0010ba9 0x430e461b8002 0x186600086188c3b 0x78a2e9c0010ba5))) (q (q (w 0x444841e38002 0x27e600089f89123 0x3d2004c0010011 0x452140f58002) (w 0x6000825e9433 0x66a12fc40f1121 0x11d42ce4a3d9266 0x282c1de4a438622)) (q (w 0x175430881a69493 0x185e30b867694af 0x2c40a546778e6a 0x253c37b40af815e) (w 0x29f641b829c8e6b 0x123c20e856f0fed 0x138c35b868308ea 0x191c1a5802b09c2)))) (q (q (q (w 0x2aa61888a430d72 0x107437a856d0e69 0x1adc3418475091e 0x191c1a582a91552) (w 0x1cd61888a430d72 0x299a521c41f0da5 0x1e6a533c51b0992 0x152a4fbc79d13ee)) (q (w 0x4c34d4aa9883a 0x2aae3f48015001e 0x742561c5d70779 0x51a012c1d7004a) (w 0x130a562c207040a 0x11540934acd924e 0x3cc3d040c18182 0x7940f482f888ab))) (q (q (w 0x11b4234865c85f3 0xa6c0d488f8959f 0x220c40c48f9853e 0x2ada40cc309051e) (w 0x11c4884883854a 0x2b4627e8890956f 0x18e2569c5bb0b55 0x13ac2c64ad58bf6)) (q (w 0xe3c1d744f189e2 0x2b6607c85e095af 0x28a256dc0fb0885 0x235c2234a2981f2) (w 0x27bc31e48d788de 0x1fd443e84a093df 0x13bc27581ed03d6 0x7b61c782e483d7))))) (q (q (q (q (w 0xa62275c3071121 0xb2430e487d84c6 0xb444484add8586 0x7ae0f5876495bf) (w 0x17fa45dc8bb1105 0x19ae237851b0cd6 0x3e418586b10b3d 0x19ac3ff4ae188de)) (q (w 0x202427784ed0146 0x1fa42d988110b7e 0x7aa276c7db0ae6 0x20342b6877f0ad6) (w 0x175430841eb89da 0x2382277c44d09db 0x2b8423788d70952 0x1dfe07c830b054e))) (q (q (w 0x17fc35988cf1035 0x11bc24447db88de 0x13c44c64489883a 0x15c40f584e10fea) (w 0xd420f5c1eb0eca 0x1ac443f44f1941a 0x247a3b2c30b01f2 0xe823f4c38f11a6)) (q (w 0x11bc224404d809a 0x9ac08089668893 0xc142cd47f58862 0x123c22d89948fff) (w 0x3dc2eb4809891a 0x8e41a4480d81da 0x211c48f434985a2 0x234e231848c9023)))) (q (q (q (w 0xd2a470c37b075d 0xdc14849678616 0xc1430d498d81f2 0x146c2554305861e) (w 0x12c60ce84b0861f 0x117c20d4ae3853e 0x2b9607f85ce8837 0x1b7a573c1710e49)) (q (w 0x23dc14d485d90ba 0xc6c19081ee91ef 0xd9a574c1eb0536 0x1fc02a4aeb8646) (w 0x2ad60f58ab495db 0x27a2197c1eb065d 0xc942d649e9864a 0x1b6036813095df))) (q (q (w 0xd2a578c0fb051d 0x7ac18f412d825a 0x7be0f581ee863f 0x245a428c1eb10a1) (w 0x7ac2ec491783d6 0x17460f585d08bb3 0x24d2476c1eb11d9 0x7ac471493583d6)) (q (w 0x19460f5865091c7 0x23a2175c1eb05d5 0x7ac45148e983d6 0x27460f589d09147) (w 0x275a32cc1eb0cb1 0x7ac46249d783d6 0x1d660f58758918b 0x1eea007c1eb001d)))))) (q (q (q (q (q (w 0x7ac44f47bb83d6 0x4e0f58012913f 0x287200ac1eb0029 0x7ac51b4a1d83d6) (w 0x6d60f581b4946f 0x28ba475c1eb11d5 0x7ac5114a2f83d6 0x270e0f589c29447)) (q (w 0x1eda4e2c1eb1389 0x7ac12347b783d6 0xb6e0f582da848f 0x1221d4c1eb0751) (w 0x7ac55d404983d6 0x221e0f588869577 0x23e212bc1eb04ad 0x7ac56648f983d6))) (q (q (w 0x7ae0f58926959b 0x186a493c103053d 0x543314af3860e 0x1ebc0b8871295eb) (w 0x5cc0b886bc95ef 0x93418f46bd93be 0x12824efc36706d6 0x2be626f81890a0e)) (q (w 0x137c0c485070949 0x214444383628a0f 0x3c00a865a95f7 0xc7c443836895fb) (w 0x16dc4ef82ed05ba 0xf5e1eb854693bf 0x275a57fc241113d 0xce40f74a339466)))) (q (q (q (w 0x2ab626a8aac9603 0x2bd6007801315e9 0x2c0e16182c90c35 0x2702582c2d30dfd) (w 0x63455649c18672 0x23b412180a0955b 0x1bc09f814702b2 0x2c1e04180a082b3)) (q (w 0x2aea02cc059022d 0x9440f74b09866a 0x4840f74b0b848a 0x51c0a08073161b) (w 0x6344914b0f91da 0xccc19681ee9623 0x217642e86e2865b 0x2c4e23f84810f59))) (q (q (w 0x164258ac1ff0b29 0xbb41b24b178cb2 0x2bf60098afc9633 0x263a18dc31b03dd) (w 0x266c0f74b1b84c6 0x263c2b288729337 0x2c7e10a81a6963b 0x2bea590c89d15e2)) (q (w 0x249a57dc1410242 0xc8418d4927835e 0x404081869a8637 0x2c9619988a69647) (w 0x59e196816703dd 0x2baa571c2ff15c5 0x136458e4aeb85de 0x136c21184c0963b))))) (q (q (q (q (w 0x2c9e29e84be8847 0x21022a5c9390a95 0x2ba44624b2985fe 0x1942595c2631292) (w 0x1964334412b8256 0x98c0954b2d84fa 0x2cbe55b81d68257 0x14f420181ef04a2)) (q (w 0x136c41b88730456 0xa741348565053e 0x2cce26d85729663 0x2cd6337868d0955) (w 0x247c2cc89cb0ef5 0x247e0c4895c8b33 0x273a4e5c52b097d 0x15424e7c1ef1226))) (q (q (w 0x21b41e6410d821a 0x136c2998a4c90db 0x1a76323869c966f 0x23ba16ac2d50911) (w 0x90c0e84b398616 0x21b44834b3b835a 0x9940c281ee967b 0x24d459fc27d0506)) (q (w 0x1a6c01985d49683 0x104c1ca88e48d37 0x16ec4024b4388da 0x15ac3d34b458f52) (w 0x2b4627d8ad0968f 0xd3a5a4c99f0845 0xcac1fb4b4b8d3a 0x2d3e2388a60969b)))) (q (q (q (w 0x17c11d8959022d 0x2d4611a834e92b3 0x16c2357c6af120d 0x284408b4b538a6e) (w 0x2d5632983b49423 0x7ba5abc1ed0be5 0x7ac4e54b5984ca 0x1a941e649cb83de)) (q (w 0x100c5858b2e8d4b 0x263c58e8269106e 0x14642614b1d8362 0x2d760d88b3096b7) (w 0x108a5afc3911585 0xcb447c4b618362 0xa7c2d1883696c7 0xd425b2c1b1131e))) (q (q (w 0x2d9e248887590ea 0xdca59acb351035 0x136c5b2405380a6 0x2da60ce829096cb) (w 0x2dae08081030cc5 0x1b6a25ac38f0969 0x13c21abc88706ae 0xd2a278c05f0476)) (q (w 0x183c56746db941a 0xe5c1ca8ac2941b 0x2b0e1c58b5a872b 0x2a25adc55d123d) (w 0x1a642a64b6d810a 0x93c12181ee96df 0x2dce11c835096e3 0x243e0d18397121d)))))))) (q (q (q (q (q (q (q (w 0x29a2557c2a3155d 0xc045794a698476 0x14cc19c897495e7 0x29c61888a7096eb) (w 0xed24ddc23b1375 0x3cc0894b77883e 0x2dee476859096f3 0x24e62a38939091d)) (q (w 0x227a487c0ff121d 0x13cc5b74b7d843e 0x163e2c7831e96df 0x15d42d584071241) (w 0x1c4c57b8aea96ff 0x2d414e4aeb8e5a 0x2e06113853895ef 0xa242ab8509063d))) (q (q (w 0x75a2abc9c50a4e 0x14cc4f849c5910e 0x2e0e29984be93e3 0xa62593cb270981) (w 0xc7c4f84b858636 0x164a4f8c9d105da 0x3e43c74b878a26 0x7bc0f58b829713)) (q (w 0x142628481ee9707 0x7ba485c24b1215 0x22ac37c42bf857e 0xcc61988b009717) (w 0x2ad243fc84710fd 0x14e44ba4ab58a66 0x2e362ea8b029603 0x164c286832d057d)))) (q (q (q (w 0x2e3e285858c857f 0x23b25c8c47f15f9 0x2c025c9c59116ea 0x2c544ae4b0196fe) (w 0x8d45814b158a1a 0x2e5e55c85f2972b 0x273a5ccc53303bd 0x16f42ab49cf926a)) (q (w 0x16f61538a288aaf 0xe52514c4e715a1 0xa9445d436f86de 0x22ee1538ae0872b) (w 0x23da3b2c2a70ec9 0xc59048f78ac2 0x2b4626c8b1c8007 0x1272570c17115f5))) (q (q (w 0x12aa24ec2f501c2 0x3cc5a744ab8996 0xafe47682be95f7 0xa3a0acc16f02b1) (w 0x134c4554b1d85fe 0x2186430848e9643 0x16442ca85790a11 0x17c08c450991da)) (q (w 0x1dec4e98780969f 0x1ae03583da9737 0x59e19689ab02cd 0x2d4a1edc5e10be5) (w 0x29324d5c4810672 0x2d4e24984d30a62 0x18f24dcc5211371 0x2e7e1a78b9d9572))))) (q (q (q (q (w 0x17dc5d0c98d022d 0x18f43208ba39056 0x2e9e26388aa974b 0x2ea611c82350c39) (w 0xa6a5d5c659167d 0xc2c3a94bad8aca 0xa8417f859e975f 0x130426185650a32)) (q (w 0x1bcc221838b01ce 0x2ec62378827108e 0x7ba5d9c1030cc9 0x2b324f0c65913c2) (w 0x7a429585b5156e 0xc144dc861a8b6b 0x2ade07687a09373 0x2e5416182c91371))) (q (q (w 0x26e627988448587 0x2182479c42f11e5 0x2bf2430c76b1262 0x2c5428581ef11e6) (w 0x2e645a985b30b1a 0x1d9c20e88610aea 0x1d7405181950a32 0xd0c249875309a6)) (q (w 0x142e2a5848e832b 0x15ca2a5c32516fd 0x44a430c583109e 0x23ce247881d903a) (w 0x1842566c47101e6 0x27c442945e58bca 0x23de23788f690a7 0x1b9e2ba86e71089)))) (q (q (q (w 0xd3a22ac47108a9 0xc14422c34b172a 0x1bc06f814693e3 0x2e56042816a962b) (w 0x2140b583fb0151 0xd9c5be836a9733 0x6c45b28b3086d7 0x2d84028887296fb)) (q (w 0x80c0cd4b6189b6 0x2b325dac1d1004a 0xd3c3d78721083a 0xcb408985fb0c8a) (w 0xbfc5da823103fa 0x159424985930532 0x2df40738b610aba 0x7f60d884db0e96))) (q (q (w 0x2cca5dbc46f14c1 0x7ba0fec19503fa 0xa641588bb9843e 0x7445b081fb0aca) (w 0x2eee0d884db16fa 0xb0413981811666 0x2df20fec19503fa 0x18ac2fd8b33123a)) (q (w 0x2ed20fec19503fa 0x19141a785930462 0xcb248ec1130bf6 0x247255fcb23157e) (w 0x25ac499819b1776 0xbfc4ac86c9157e 0x15742b284930532 0x1fac5988b6101ce)))))) (q (q (q (q (q (w 0x136c3a58b331156 0x6540d881fd0f4a 0x107423788f283fb 0x1e04598878501ce) (w 0x1ddc26d874b1156 0x7f60ca81b103fa 0x1074479c0e7116d 0x1ebc5be8857123b)) (q (w 0x2afe2c1874b1666 0x22ac5be891d0f09 0xaa45cd84db1666 0x1e9255fc4a7157e) (w 0x7f455f87770552 0xb0c5b941fd832a 0x17432385d513e2 0x107424788790d0e))) (q (q (w 0x1e643ca836d01ee 0x1e843ce846f156e 0x16cc2df879d08de 0x1e3c4a687871666) (w 0x7f60ca81fd0eda 0x1cca161c4170a8d 0x2d542fc4ac99592 0x2d3c02f84211663)) (q (w 0x2d562e08b32969f 0x7f25b9c41d116d 0xc120fec19516aa 0x18c0ac4bb58472) (w 0xddc1b9887282b3 0xcb40c389009777 0x2ef608181011776 0x2efe16282cf0c35)))) (q (q (q (w 0x2ed61a58bb506a1 0x27f41de84f70585 0x13de4138ac08587 0x27c45da81db1605) (w 0x2bb24f8c5d503b7 0x247437c49fd80c2 0x22ac37a8b7d0dd6 0x1b8426d874b1666)) (q (w 0x1efa0cac19503fa 0x36434f41fd81f2 0x19c606c8670923b 0x2f0607c82a50225) (w 0x1e92459c0f91165 0x20ac4138aaf1582 0x65407c8bc10be6 0x1fbc0e58a249783))) (q (q (w 0xe441ea83b08397 0x183c20a81a70922 0x11a423686191122 0x9cc0f983508763) (w 0xec422141f38592 0x186430781a7131a 0x69e07c828506da 0x201c1d8c46711fd)) (q (w 0x69c4078289144a 0xa9414884a703e6 0xc1c18082ff01f2 0xbfc07c81cb1106) (w 0x194c32286871106 0x17f4314882b104e 0x17d42f985f90bf6 0x72e0ca8bc103fa))))) (q (q (q (q (w 0xa2423388ff0f5d 0x1a1c44182ff0b5a 0x44c2f985fd1056 0x215c3d287b30aea) (w 0x3e42c18bc10396 0x15420e5c195054a 0x11bc45943d5807e 0x8bc58681689167)) (q (w 0x17ca586c3fd07f6 0x2d540e54bc19166 0x2f1618483949787 0x1e02417c0f9105d) (w 0xbfc14489210762 0x1a1c3c285b3105e 0x1efc2f985fd1166 0x2d544a6876f0eee))) (q (q (w 0x65407c82851786 0x20be429876a8763 0x20bc5e0802b1071 0x72c0ca83b10eba) (w 0xa0e5c3b10ea2 0xec630c85d50c1e 0x15bc3768a7b12c9 0x23ec0ce86b3119e)) (q (w 0x1b8c55386b90c6a 0x6540e586df0dd6 0x6545aa86dc832b 0x27345c541958396) (w 0x72c0ca86df0ade 0x72e06686fe832b 0xe0c009801506e1 0x6c45d8482f870e)))) (q (q (q (w 0x3dc4f844d989b2 0x2d7a47dc0c9019e 0x24861db83b506f6 0x273602d83911045) (w 0xb0c5da8521177d 0x27c607b89cc8a43 0x154222cc42f08b1 0x3e45604a7b8716)) (q (w 0xa640138bbc954f 0x40c2118565140e 0x2df40d887251646 0x21843c788490ae6) (w 0x209c560884709b6 0x136c5be85729093 0x126624c86449583 0x1e3c3cc88fb08de))) (q (q (w 0x2b041b687950f0e 0x2d54062884901ce 0x124c2b787e29093 0x2d7e3c78ac116c2) (w 0x2ef4480896b1479 0x159424980570532 0x6c45608b61022e 0x39c5aa84db0b2e)) (q (w 0x2d7c23783c91582 0x65442485f30cf6 0x176e23785da8793 0x21821e4c74b0791) (w 0x136c4a68abf0552 0xf261e4884996aa 0x126447d48618eba 0xac3ab87550ece))))))) (q (q (q (q (q (q (w 0x11bc42389fb08de 0x19ec2c0449989ee 0xf240ca849908de 0x1d7224cc9d310c2) (w 0xbb4574458189ee 0xde421e85910ace 0x15cc47b84c71412 0x10743a9846f0b82)) (q (w 0x2184575879890c3 0x160407380f30216 0x1d742e08345108e 0x23fa2c0c0c5019a) (w 0x1eea430c67b08de 0x1c4c36882ef02ea 0x170452888610f32 0x1d742c0867b08de))) (q (q (w 0x65424c89d3019a 0x19c434d41758792 0x1f9c1608b03162a 0x2c3c105839502de) (w 0x3144ac86c902de 0xdb415280c9019e 0x1c94066870b050a 0x2abc31988f513c6)) (q (w 0x3e45aa87a50616 0x1fac0ca81750eba 0x126645988e68793 0x18ec3d7458188de) (w 0x1a6e5aa80f90b02 0x1d9a3ddc8b310c9 0x5d41e4869b0b02 0x2b043a8417593a6)))) (q (q (q (w 0xf263bb8b7301ce 0x1db407c8b730eed 0x5d42538b9b0792 0xf262ba8b9282eb) (w 0x15d43738ab516f5 0x1d0e31a87428d37 0x218623888b514f1 0x27e2473c0f912ed)) (q (w 0x123c505803907da 0x209423c879f022e 0x1f3c4cb873101e6 0x18f43a24039901e) (w 0xbc01389008e8b 0x2d840818665140e 0x1dac26d8ac10202 0x93c4b5819a91ef))) (q (q (w 0x6c425781d71202 0x1dac36a84db1582 0xaa47dc05700be 0x31447b48499092) (w 0x45a47bc175032a 0x1a1c1c585fd11f6 0x3cc4cb848f11ca 0x14ac0de48fb8e62)) (q (w 0x1b5426b85090496 0x107420f893f102a 0x212447b88fb081a 0x5d438b87ef0b06) (w 0x10a20dec195019a 0xe5403a82ff161a 0x17c40d68b030142 0x20c0f2820b0486))))) (q (q (q (q (w 0x175436a816f161e 0x203c02b805b00be 0x29bc0d345098f9e 0x220c1488301060e) (w 0x209c32986450d0e 0x17e42fd85fd1056 0x129c28481170be6 0x205415280f9101e)) (q (w 0x1dac5aa87b30fde 0x1c5c06280c9019e 0x6f43ce8195019a 0x1a0c01c41a782ea) (w 0x1daa01cc5fb11ea 0x1a8c42b85099666 0x69c39880390c66 0x6f43ce82a513a6))) (q (q (w 0x33c0ba85830fde 0x1a6c0e54039832a 0x1c2a0d3c5b31666 0x295c2f041bd8792) (w 0x273424783070cf6 0x275c1608467072a 0x3e42ba86e70b22 0x10744298705054a)) (q (w 0x33425387130e06 0x2dd41b680c9019e 0x3342d981bd0792 0x6f455d8288837b) (w 0x69c2d9857516ea 0x1c143a18686837b 0x1bfc20e8b55091e 0x72e37d84710e26)))) (q (q (q (w 0x18cc58186070421 0x1c144218b9f072a 0x135c144855705fe 0xa944e685d50396) (w 0x1c2c37d870308e2 0x72e473836d0e22 0xa261df83c30909 0xa2459089d30e0d)) (q (w 0x22942c882e30676 0x16cc0d381bd0396 0x33c06680390aea 0x1d4201cc1950192) (w 0x5d43c285b31666 0x11dc22141758072 0x17242f580d2832b 0x5bc58740d38dca))) (q (q (w 0x123c2f789f4834f 0x23cc56041bd9416 0x1be436e86eb083a 0x1bca0e5c1750dea) (w 0x22f42cf819d1586 0x11bc4158827108e 0x2d5437188650616 0x107437c846f09b6)) (q (w 0x1b7437086f50dd6 0x1b8c5aa802a85c7 0x72c37082e30546 0x72e4e981750dbe) (w 0xb8e2d98b330db9 0x72a1e4c2890675 0x9820bac17505c6 0xe2c4fe41cb9266)))))) (q (q (q (q (q (w 0xb8e144870684c3 0x1e820bec01f02f9 0x3e41528557819a 0x17ae2b382988bc3) (w 0x220c1528ad50c65 0x105447045f181fa 0x58c229816a8c0f 0x232a229c0831732)) (q (w 0x61413d469b8546 0x1a8e41586a28dcb 0x1d423a1c0b11531 0x2dc1374843953a) (w 0x2aea05bc569087a 0x21262ba826f8672 0x237a2f8c3170be1 0x214e14c829b033a))) (q (q (w 0x1be245ecb310231 0xed2465c79d054a 0x15dc52d48df91e2 0xd4c5418529105e) (w 0x2da426045038a06 0x23c602f86d491c3 0x146431a8b1d12e9 0x3e4223810f0ce6)) (q (w 0x23ce3af84cb071e 0x119c2388a330e35 0x23dc4c088f291ef 0x6d44b18a030aea) (w 0x1d820dac2850dba 0x1d4a0dac1b50e72 0x1dac54081b51446 0x1d34532821a836b)))) (q (q (q (w 0xf9c1ef806891e7 0x7341b283270452 0x9ec44381ef0a26 0xdac2b085790dca) (w 0xba42b98a2d0b2a 0x26140c140698e92 0xe3c4138689088e 0x6e41cd84c4839b)) (q (w 0x4c1ba41b98a6a 0xc245cb8b78864f 0x1d9c26687608737 0x130c4138a7a898b) (w 0x20b408b819d0be6 0x119c087451381f2 0x9740eb46e58a32 0x221e2408b90905b))) (q (q (w 0x105447bc4610921 0x1e7e33d879e91f7 0xbfc47749778d46 0x32c4fc4981891a) (w 0xcae195871a930b 0xd441a5823915e5 0x23de20c88f6939b 0xfba232c61708c9)) (q (w 0x99412343ef908e 0x92e1258452848f 0x123c246845d1329 0x2efc1838b508c2f) (w 0x27d632689e3939a 0x173a07dc0fb15c9 0x12ac3fe49f9806e 0x86429244e989d2))))) (q (q (q (q (w 0x13a425581830c2a 0x13a65df89cc8307 0xed41d7801d0701 0x1c7c4f48720803b) (w 0x149620e88148703 0x10fe1c5843f11c1 0xf32470c8f713e9 0x3e431c49e981f2)) (q (w 0x33c06485d68c73 0x123c1d3844693f7 0xc9a501c8fb159e 0x4045d94327801e) (w 0x28b60ba86ee9413 0x2efa519c5d5177d 0x10bc4a04a3d8e8e 0xece02e83b29283))) (q (q (w 0x296e089874709d1 0x13be1c7877309dd 0x27a2537c36f05c9 0x1d1c4bc49e9904e) (w 0x184630686110b9a 0x258253dcba114b5 0x25e42ea496184b2 0x10844b949798e8e)) (q (w 0x3dc07689789533 0x21f60d8887c955f 0x23320e9c22103a5 0x1fa43d74ab58462) (w 0x1daa55fc46f0f52 0x1d8449887670fd2 0x1a242774ad58eba 0x17433d84ef904e)))) (q (q (q (w 0x236c2478ae580b6 0x16cc56a48db871e 0x73417f88be95ab 0x3e446b41cd90a6) (w 0x734160892a95d3 0x11bc574875304c6 0x1d743af802b036a 0xd0c36e88f3071e)) (q (w 0x6d42728572836b 0x7362e185f2836b 0x6d456a85bf0369 0xd0e32289f4836b) (w 0x2caa0dac1b50ec1 0x1a1c06285fd1232 0x6d2272c48f10f2 0x2782479c5bf14ee))) (q (q (w 0x164417083c916ea 0x288c2ba86e70e0e 0x23cc0ba83450ed6 0x1d240ba43c9836a) (w 0x24ae59c848e9233 0x14824f0c1750369 0x16c02e85d50bae 0x2164553875309ca)) (q (w 0x209c42383190d32 0x1a1c33d86810c8e 0x1bfc20e84cf091e 0x1d7c3ab87670dba) (w 0xac23785970ec6 0xf244f081b51232 0x23a21e4c75d11e6 0x41c14c81b7011a)))))))))) (q (q (q (q (w 0x1daa290c17504c6 0x6d417f8521175e 0x24c43dd87528a43 0x1eee36e892d0ed6) (w 0xd2c42c82351465 0x19ec3238827069e 0x123c02d805d0d0e 0x1b74498841d09ca)) (q (w 0x1d8c3ab87670dfe 0x1274290802b0f76 0x1d742d981b502ea 0x25f41e4c3c911e6) (w 0x5d410d875489cb 0x6d60da84e50792 0x86e26d8b650ae5 0x140a1e4c0e31361))) (q (q (w 0x170c43244e58b7e 0x14862ec8a9c8a07 0x1c1a2ecc69d0a91 0xcf21e1c5770786) (w 0xbb42ca469d8456 0x11cc28f859e85db 0x167e2668ad68a3f 0x1eee08b801b0225)) (q (w 0x21960d183970219 0x175a474c30b130d 0x20ac2fb89dd0f76 0x25c2479c63d0c82) (w 0xd401b8a41152e 0x1eec08b8009006b 0x1a8c1cd85f30e86 0x123a48cc0f908e2)))) (q (q (q (w 0x17cc33d81170122 0x45a048c0f91572 0x277414987bb13f2 0x106c34386350bfa) (w 0x1874048846d077a 0xb4416382330c32 0x3e4297834b069e 0x134c25e4091973a)) (q (w 0x26941cf42338926 0x10644de441b8326 0x25c64f7834a925b 0x1cd24bec4d30945) (w 0x2b2c22349b1859a 0x170c33d49bd88e2 0x5961c7816493c3 0xa6a4f7cb57022d))) (q (q (w 0x2d408249f98ac2 0x28ce0fc83649447 0x240240dc4771035 0x944196490189b6) (w 0x2d5c0894a41804a 0xaa4565c0cd152f 0x2b5e3288b3e95ab 0x260a28bc5170ab1)) (w 0xefc006840306a6 0x2f405a80511222 0xab3 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,56826646987983072070380302455355416580),(1,93702598165064096762224659),(2,99517749076101),(3,1585335794821365789),(4,19949194611137382822494212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,99515802632220),(14,99143871166988698312605766),(18,1044931881915957381),(21,1376313),(26,1906761923957203527807877240659975),(28,9335092931772841107481),(36,9445602263833949479057),(37,113260906021007),(38,126457663250575),(41,896316943107244164),(44,10330428896601853534215),(52,77380587588826832062292137),(53,578524555094182224912445523076310490021892),(54,47193029724323313617874886896212115460),(69,1144046262788341966),(70,99517077823622),(71,8560104494653659848837),(72,170158797699022534937725346075079180754961),(81,1071984270166999137),(82,6493907013966452818001),(87,10551960982613777358867),(91,75566202600099326507532468),(95,125356406186036),(96,116010960257179),(105,1033125766064871882756),(110,572004985794191385),(122,14647012062339038109700),(125,14647106643980540108804),(131,104465887043719),(134,31435871731111196889497625),(135,33249297426092078395867158),(141,4169432588352093732872),(146,77682819007702244307411113),(149,869298644213735593),(150,96717496956336108350971925),(172,626448742861052900785783971973),(178,4169428084752600719382),(179,549700692145356836058130727057),(186,139103724535895),(190,1315106069726666765),(191,1085494517078286505),(193,487322567291523635773375323645597236953154),(202,1540300897656692758),(203,8412530547011919970436),(204,77077544414117043620905126),(210,1324087980348203014),(211,9334836215053907296401),(218,139103523110999),(220,1040455772629491847),(222,980554901272097694702830632989),(229,76775644847480476873769104),(230,154488296685655),(233,72241877799447149084442760),(237,1000352270494138392211066650677),(239,8781695141208258961583),(240,116010624778388),(241,1769972931565568044),(243,1026924081684324520),(245,1040433780048076967),(246,227056064061462),(247,12483674284),(249,96725429056284504722087956),(254,10330568530182749233172),(262,13577312602188096593959),(264,10551960975468025602070),(265,1720444882952527919),(269,1148544910854791318),(274,8191178623676855869590),(278,131957436235919),(281,130857387729094),(291,58337681405930115070943377),(292,15680799877894595477584),(293,5152328783856893353759148967338120),(297,14094467093),(298,16175136961),(299,77077913146324987896111249),(303,2150175605558518084890695901233196),(304,51083240913905368058355783),(311,9445881522749269598367),(324,14966956190),(325,19647332217234682997424150),(326,11437445232199427612719),(330,193529013477473),(341,14130714927699797540944),(346,9298023808193998979227),(350,1153061707239088283),(351,76473782494087081736003741),(353,4549872033103966266778950729452905511210565698),(362,4685981954812607651910),(365,1153027618150523025),(369,77380587633869427754918046),(370,227054990180374),(373,106115557081245),(374,1153060608667033773),(376,8560329680133324923046),(380,864795044384989340),(382,9408969986663605567636),(385,11806479192865622130719),(386,14905541226988472623148),(391,13208440776058102145111),(393,1720444884026351671),(396,1860056472676393039),(397,106115691372716),(399,140200686117036),(403,981900731069595794),(405,1148524020670726174),(406,105015642783903),(407,140200551833772),(408,140200551743647),(413,633902378470167539338148495518),(415,1144019871287656606),(416,170982581846078),(417,582582189664245382157008212443590168076317),(420,96718677764131257546375213),(422,17114734824),(425,130857387728993),(427,9482495749231985631398),(437,1153060605781311648),(438,1491011),(439,262474421489161483201370275844),(440,108311694327940),(441,109411205955716),(442,116008275722372),(443,124804368744580),(448,77078356052819889910890526),(452,125358017388676),(458,26296534932603932728795161),(460,6653437518339196800118881595719705),(461,26296534905579584574660628),(462,15436726471),(463,1044961022799282309),(464,126457663250566),(465,15436669062),(468,9445881505703013900445),(472,36997716954740925359774937684685196073509790466052),(473,12101532542244747419653),(478,15053020595190753755202),(480,112709740839044),(481,1153060608935755995),(482,113809252466820),(483,69824827285535),(484,125906229543045),(485,120406322233476),(486,188023401275414),(490,12617964789824101752839),(491,111225344864159681416372293),(492,15053034108739421585474),(493,1265542285307985942),(497,1080994217999245484),(503,1860180168674123855),(504,17114734761),(507,1148555358832697534),(520,7564052382712339865754),(525,1044961019779252357),(529,1040455770079281286),(531,72845344589573134576918664),(533,16107839632),(534,17114833084),(543,6288121451134050686827150770110519),(546,1540278906014343187),(548,103367843486942513972305945),(550,108209708009455643145977862),(552,1035925232349929606),(553,5152202509741645876319907145195656),(554,3579060194255640403988),(555,1139548704904274066),(556,1126021967331451037),(562,307041169708493860410606764060),(572,1540281106178498585),(577,76774132205442189797539982),(580,12987079847173117673559),(586,15436906723),(588,38387564173825981395951641),(589,1049447026616762533),(590,16980025501),(597,1612349146651205719),(599,1040457421293019305),(600,13208620918393929523270),(602,3837386685927330594824),(603,8080520668986331078804),(604,3210048754887929675798),(610,131956831748201),(620,1022611318753575902177330470999),(626,1139543212379906145),(628,8194885795656482901272291365470237),(629,17614096554156082120668585983862038572),(630,1328598175166021636),(631,8376892688969361130000184407801860),(632,34154552751089622072852497),(635,1860056471602651158),(641,463924094242054224),(643,1085493417432424617),(644,140754535899262),(645,34156213156237184156172336),(649,4827787959666002072814626214715400),(650,1135039063399170220),(651,5111763979158803083382923770331308),(655,14093884491595690663998),(656,9298190461721243885704),(658,1144046255203950673),(663,563003285842878486),(668,1080995317645164718),(669,1144046262788145326),(670,1144046262788087982),(673,12987016795678822875185),(674,12987016794579311231025),(677,9445881522746383933623),(680,1540278906014588953),(683,28412966746643329204822038),(684,1040440925464191073),(703,1017933926403367090),(704,4685981954812271845401),(711,1148557008569901247),(716,945855407658603353360214769716),(719,12101573075742046683204),(720,9482775003198496850098),(730,72846340961476384373702825),(734,4685864843627626627097),(737,227056064118871),(740,1751936540138848260),(741,1144052859925233856),(742,1769950938648330244),(743,1787965337157812228),(744,633901471333153050184327233708),(745,1751958533056086060),(746,1823994134176776196),(747,1842008532686258180),(748,11843318662559812943920),(749,1855552871975321687),(750,19647258430254538324885512),(751,3547445),(752,3468379729265103708185),(753,3318029),(754,2416911),(755,3350799),(756,3481873),(757,116011228913830),(758,3252501),(759,1585336894333083677),(760,38386604753960420403027993),(763,3449113),(765,3514649),(766,3547417),(767,1720444884026662999),(768,3318043),(769,3416349),(770,3547421),(771,12101532542246559785030),(772,3547423),(773,3252517),(775,3252519),(776,730469250420969821486102757382),(777,3350823),(778,14499618272979467206722),(779,1010265461698437987236542169117),(780,1783483730447679532),(781,1819512527466643500),(782,1842030525603495980),(788,3416373),(790,1031427681043259565),(791,138550679355445),(792,3449143),(794,3547447),(795,1126026915805282482),(796,84628017358724686950932505),(797,4685909891719199383574),(803,3547457),(804,3252551),(806,14942340130748496445506),(808,106115557138606),(809,3481929),(810,3514697),(812,139100905971886),(813,92368775725188),(814,14610298737421724516418),(815,1026900988382969956),(816,864771401797632064),(817,1134987379439861884),(818,1143994578694602878),(819,1080944183911415920),(820,76169411045732989051043988),(821,572019281996030039),(822,1855551772463710237),(824,846764701547470995),(826,80273342496854),(827,2515281262251981717995589676318748),(828,819735405523927094),(833,3514721),(834,1035908187637710950),(836,3383655),(837,3449191),(838,3481959),(840,140203907670242),(841,1720444884026400823),(842,80273342496792),(844,3481969),(845,28412966809700322802835487),(846,9372022455321329352886),(847,810728206269186100),(848,1148555909729329329),(849,15237402453789557317663),(850,3800421126440367874070),(851,3416445),(852,8781695141206178586793),(855,170981642215516),(856,1724912745901907990),(862,725166955476254736),(877,19647332235249629719068680),(882,72241545438261959583121430),(883,140754603188397),(889,1540300898059345990),(894,16845930644),(899,9445872513900076630220),(908,4685909891719199383577),(921,11806488200064943980575),(922,4685909879624235917343),(923,1148557009173881015),(924,17114734823),(925,138554573168781),(926,99516809379987),(927,13208440776058035019846),(928,13577366650332836798481),(929,28412155085388391460806675),(930,15200409883701489688601),(931,14942159953224739758086),(932,140754468380829),(933,16980517033),(934,139104395722816),(935,1265559328744988697),(940,1148518522240204950),(946,4685896380920317272089),(953,1540287703248216083),(959,38387195238940657437827097),(964,193529012559952),(965,1035926876180766772),(971,127006949040254),(975,1855536378965319711),(976,3468379729812980416532),(982,981897982156210240),(987,1148557006153900192),(989,1261038683667218437),(990,4685968444013859700798),(991,10330469445491375652884),(993,14094073925),(994,17181843625),(996,68915708509049480019157140),(998,12101573076292473487368),(1000,3837359667078345818120),(1005,572017632728588375),(1012,572019281996005463),(1018,100615985537171),(1023,1720444884026400827),(1028,1010265462141191375150966882370),(1030,15089828501747556081668),(1032,1860056472676524126),(1036,2398346976349900759062),(1037,1540300898462031959),(1038,1589801456465264660),(1039,104465887043734),(1040,62870636653085369849487502),(1041,28412966809695372986990600),(1042,12618009843414641926169),(1043,3383639),(1044,1481732110858772505),(1045,3383607),(1046,8892375571561427640456),(1047,125908712800453),(1048,2287648496957364813844),(1049,3121505),(1050,7564052382712138514580),(1051,1071984270166614182),(1052,10330568525234946908180),(1053,1720444884228038718),(1054,1026940575633997924),(1055,1148557008368713906),(1056,188574767759422),(1057,140752857759796),(1058,1000352269977598010409617915957),(1059,3383679),(1060,1153061709319495839),(1061,8560320698774472663204),(1062,17114833132),(1063,141295566454848),(1064,106115691282591),(1065,57430728741723228793978967),(1066,141304357945408),(1067,141295700901952),(1068,1540282755445891091),(1069,140204712665269),(1070,567521727064997912),(1071,15302197373),(1072,436896997979709462),(1073,108314043498660),(1074,3837386685925652897799),(1075,3800484194429417340950),(1076,1148518521434792086),(1077,1148518522240098454),(1078,194070715228182),(1079,139654889193525),(1080,436900847076171846),(1081,8560329705973257527465),(1082,1589806406616678448),(1083,572010484359241759),(1084,29319919473859373075431432),(1085,1148518522441425046),(1086,1040435979809628329),(1087,1860056471401144375),(1088,3137857),(1089,11437373172956055117849),(1090,100617461989524),(1091,1148540514217558175),(1092,8707908164913420738729),(1093,100617461989533),(1094,508960090515759174),(1095,1400655222401335344),(1096,262470492037476332793191841836),(1097,103366241001619),(1098,12617949331),(1099,138551350526005),(1100,11806208975238443958297),(1101,1153060609606557877),(1102,11437373169657520111635),(1103,1153060605445677230),(1104,103366375415956),(1105,105015844151461),(1106,140204712665245),(1107,855784546259771542),(1108,107764287570068),(1109,17114833128),(1110,8560329678483520290951),(1111,8560158544446727987336),(1112,1445725306958438462),(1113,15237582615368918556697),(1114,194070111248406),(1115,572010484829126678),(1116,85838345315539249942134796),(1117,38387453493357689371549721),(1118,31435023104314913990017032),(1119,1855518784765788216),(1120,9445818464106941358256),(1121,16911867928),(1122,9371810781190369230996),(1123,15301845016),(1124,8560081976655388745861),(1125,1144014369366417461),(1126,19647258430254538324885524),(1127,3449175),(1128,3137879),(1129,1585335794821480477),(1130,3449161),(1131,38386973832966430800666646),(1132,3837359667078345834504),(1133,2109625643747786017824910711635993),(1134,1153061709319880926),(1135,31435023104314913990033416),(1136,3925366735148544090211014647609288722303344669),(1137,76171182117838041390874820),(1138,3579091736498750930966),(1139,819741999438700567),(1140,4685765761687112572950),(1141,1153027619626934417),(1142,139100905914525),(1143,194072325898302),(1144,1143993478645227529),(1145,8296300305348318089669249761198086),(1146,3514711),(1147,1585329197751574557),(1148,855784546058444950),(1149,193520556679197),(1150,869294244891959444),(1151,193521630584926),(1152,1040432130579267720),(1153,1589806406750928952),(1154,29319919527907518889558072),(1155,193521630584924),(1156,188572754493532),(1157,72845455265533977341075592),(1158,756690507694612573),(1159,463918594133516295),(1160,13826056326),(1161,140204578291884),(1162,1441249191900184632),(1163,1153027619291390109),(1164,16118654181955354950807540851892518937),(1165,1585329197751713809),(1166,6641535013599545688116),(1167,9335097462319832473769),(1168,3657466509564609364549745593785629328673931268),(1169,103366375415972),(1170,16912810037),(1171,855784545857036423),(1172,3137895),(1173,4685909895568496795703),(1174,111225344864159682825822285),(1175,12101573076292473503812),(1176,139649251811423),(1177,1144019871287582878),(1178,103915996954781),(1179,1143993478645817425),(1180,34156213174255431157792848),(1181,34156139369260889183748144),(1182,141304357945456),(1183,141295700902000),(1184,140202430685341),(1185,62870636590033324993511560),(1186,103366375415941),(1187,92370050818182),(1188,99517749108884),(1189,819754092590473241),(1190,864791196093325337),(1191,16980517096),(1192,16980443329),(1193,4685765758937796493337),(1194,2695449),(1195,1481715065408356360),(1196,34154552760096821327609873),(1197,92368640614409),(1198,9335097462319832473764),(1199,137454121574547),(1200,7121298999746523029649),(1201,864791195288018969),(1202,127008962560166),(1203,11806488200064943980599),(1204,2629913),(1205,10604437637),(1206,19647332217230833163091988),(1207,1261090917986009113),(1208,4685896368825488080952),(1209,31435023104297871358459912),(1210,1153061709319880894),(1211,29319845718413225511804959),(1212,1002816059063753481963910086662),(1213,1261038685546291205),(1214,1040457423172173988),(1215,6936754981872038215825),(1216,860257354326458460),(1217,1026936177452810372),(1218,168797668150216573936684183444274720972806),(1219,2398355985748246061078),(1220,1720444883154198590),(1221,71937838568131166416920721),(1222,93694961005834403882016775),(1223,1040432131183288470),(1224,1044962122310148135),(1225,1040432131183337631),(1226,123314603042287727034376258),(1227,139648580722783),(1228,1148524020133937318),(1229,56825933763532329644695700),(1230,131948912369735),(1231,1044962122310688903),(1232,1153061708313157822),(1233,124807187701924),(1234,124806717800596),(1235,9445881521095975510191),(1236,1067447680156934276),(1237,1148555357825917087),(1238,1148524020133961878),(1239,9298023808193663434908),(1240,4686035998006323879967),(1241,131403921899695),(1242,9445881522744773197999),(1243,100617462079638),(1244,140754603188333),(1245,314470925933343356385992605713),(1246,38386973832966430800470038),(1247,9408884439712303276198),(1248,9408965504507206557855),(1249,140204712583349),(1250,8560158547195238596744),(1251,139103590219888),(1252,1026936177654136964),(1253,72846340961487380228178089),(1254,1000352269977598010409483698231),(1255,9408654724793481027741),(1256,139101174472878),(1257,16980517095),(1258,9445881516150320775340),(1259,9445881505701738938527),(1260,7121262956098378498064),(1261,572010485298987070),(1262,11437260579666835742739),(1263,1148557006153785504),(1264,194070715285591),(1265,1000352269977598010409215254557),(1266,7010555477762455486575),(1267,17181761765),(1268,1860043276791767065),(1269,53199119357155448965939336),(1270,111225861386506744800010320),(1271,3800421123139752345608),(1272,423386197486936071),(1273,9445881522747390484639),(1274,435580207154399965940830382033066300727325),(1275,8781650078267037679670),(1276,138001461469334),(1277,15089733919008555704326),(1278,59848063818106017361830023),(1279,9297974246605583335548),(1280,8892375605650314944687),(1281,65803926046316848081207774373524717577),(1282,119860593524822),(1283,15235317908),(1284,9371770235597569949822),(1285,193520556818509),(1286,89162190343223924555874370),(1287,1860020734723022870),(1288,31435023095307714735292424),(1289,106115154485405),(1290,1932075028145422344),(1291,1153061709319487599),(1292,3456759802610970293229149224906298101430632452),(1293,1148550411634589793),(1294,633902378027445679919516082333),(1295,122408425186410819356295234),(1296,119688342092277903713206338),(1297,86871553253510),(1298,140204712902846),(1299,15237582597774652137494),(1300,309519165997544756919495245870),(1301,77380661420845722727334094),(1302,1139509668617052184),(1303,633902378027517761154865946769),(1304,7564011834922329342097),(1305,9445602264933595455653),(1306,711616023815725079),(1307,99517749117085),(1308,53198639737299335484866695),(1309,1144046262788169902),(1310,2150098845719558013830939430526982),(1311,130307430326404),(1312,596757223680571428802242273413),(1313,1134986279256858705),(1314,7674638256168252850309),(1315,11806208974138999414801),(1316,1010265461440143036158426333250),(1317,8781695141208057766014),(1318,1148548762434330850),(1319,756691605327175767),(1320,193520556818449),(1321,16912810085),(1322,1860056472676524094),(1323,30830043577577798159613956),(1324,188031454339142),(1325,29233155004771096109321830248753300217136857399302),(1326,126455112196167),(1327,16913301672),(1328,436900847076171798),(1329,8486258931976414920791),(1330,16980517093),(1331,38387564200851427920691238),(1332,111225344855152483302383633),(1333,9371702647514339139606),(1334,4169428084752130498582),(1335,8376897640729629046573412863066116),(1336,115457101755155197461012511),(1337,115457101755155197662339103),(1338,8892375604550803300525),(1339,17181843687),(1340,1585320400987488287),(1341,239480747976776573400703100599740999241584087641825302),(1342,8781695141205171814550),(1343,17181843685),(1344,17114734821),(1345,129757876101316),(1346,824251101457080452),(1347,1153060609606557853),(1348,9445881516149314142367),(1349,1860034479557894169),(1350,28412966809695372986990612),(1351,11437553313092724842521),(1352,17114661057),(1353,1612420065218322502),(1354,1044961022799282325),(1355,3800421123139752345620),(1356,279805883532462694891736145928),(1357,1148555909662572775),(1358,17181745321),(1359,1261038683667218449),(1360,2097257),(1361,1144046262788145329),(1362,77380144857964063808102545),(1363,12618144956902162227225),(1364,13577312605488242499632),(1365,119860593524832),(1366,1040457421158785193),(1367,1002816059838561783899660427287),(1368,13577312605488242237457),(1369,1135039063399170237),(1370,53497365864923688868167700),(1371,3468379729812980400147),(1372,15237402452140289875993),(1373,1153060609606541486),(1374,792726454291046533),(1375,72544035543912610829885504),(1376,127005875314838),(1377,1044962118283944007),(1378,1067448230181314708),(1379,1400689310684733502),(1380,4685864843627962236959),(1381,31133049840776244847910934),(1382,29319661219442341544402964),(1383,119687567288493311217205314),(1384,1085494516071604374),(1385,1148555359906439358),(1386,31133049881308641494245398),(1387,869294245563146388),(1388,15237402448841687744537),(1389,1540282755446136851),(1390,15089914069593136472110),(1391,20771337592410081520240230993746149422),(1392,58337607546889627782848660),(1393,886420382019098321365909422143),(1394,874017103607209583076580728841),(1395,869283249305419806),(1398,59847953106111429574983815),(1399,9445881521098123124919),(1400,11437373172956122243091),(1401,14905446628856175190060),(1402,1135026966690889852),(1403,824256599484965011),(1404,1085493419445690537),(1405,436899747228540953),(1406,119860593524904),(1407,9445872482560505159849),(1408,77380661434356521609183406),(1409,14905446628856040955950),(1410,756690507694350397),(1411,53199193144132843315757192),(1412,9445881522749269598391),(1413,132503634845865),(1414,34730280319139297086324911542025560206),(1416,1031427681043259561),(1417,9408843892471847182400),(1418,846764701413154949),(1419,1153060609606459566),(1420,9445872482560639369389),(1421,1040432131384615062),(1423,1324114369768120326),(1425,824246153117728864),(1426,824254950418931862),(1427,76775645027646455489609894),(1428,188579062997086),(1429,1144014922813980820),(1430,58035486812987758201766036),(1431,8560217101137689780390),(1433,17181761705),(1434,495453140528382039),(1435,1148544913740521641),(1437,8560329677933764706449),(1438,4169428084752466501654),(1439,846776247426293908),(1440,815247201408360596),(1441,4169428084752130891798),(1442,1157551556527964224),(1443,125357211492416),(1444,8560329705971311231113),(1445,1661864000788824112),(1446,1148555358832697503),(1447,34155991642163367691583505),(1449,140203236565199),(1450,139103724642473),(1452,99517816225964),(1453,9335183032362221281449),(1454,1144041311227420822),(1456,1040455771018829975),(1457,824253301151490198),(1459,29319845686888028388655152),(1461,9297983259302731743356),(1462,62871780364728738858016904),(1463,15680799877894192627760),(1464,102266461036689),(1465,572019281593294870),(1467,12101532540045724098568),(1468,10330568525233336295444),(1469,1153060609606402205),(1471,1153061709319626942),(1472,1080995317645164711),(1473,77077581330138582339649705),(1474,869295345343234214),(1475,76473782543651418662207660),(1476,819707914578239511),(1478,2150098845719558045365482201071620),(1479,1153060609606852813),(1482,67103020796430335752716433),(1489,1042470337879151102570193403911),(1490,97019507009774634112565255),(1491,17114833001),(1492,15089945617330784911409),(1493,1139510223205376148),(1494,124807321936022),(1499,572010485164728342),(1500,105015844151468),(1501,70126220757662196286144644),(1502,574474000741979680196294533256),(1503,14905446628856040898589),(1506,26296534923593984560586777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722557,get4 s2722557 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722557 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c02574c56f0d3d 0x15ac32f4aeb8b66 0x2c7620e8006961f 0x2aa21d0c3f90741) (w 0x287c1824aa99696 0xde01b81149643 0x2cc64e682d115e5 0x2c3a59cc4db1775)) (q (w 0x89c29d4b4b89c2 0x2c3a5a8c4c1097a 0x27e45774b5791c6 0x1a841b349f9864a) (w 0x4f2350c5af06d2 0x11b44484b5f80e6 0x10f25b2c45f08b6 0x196a00bc463002e))) (q (q (w 0x133c342883d155a 0xf141b883cb099a 0x1abc1484b698782 0x2aac07c82a7002e) (w 0x2a4434a86630cc2 0x2d4433c819d1156 0x14fc59c842309b6 0xdd41b9837106ee)) (q (w 0xf2c1e083c5140a 0xddc29f8b568cc3 0x2d2c33183c106e2 0x138447146af8cc6) (w 0x16cc2338a2a91c7 0x19ac33281650aea 0x14fc07c86af1556 0x281434a86610d0a)))) (q (q (q (w 0x1a561e583c1078a 0x15c2b585211079 0x198c00b841d11b2 0xddc3358665107e) (w 0x2da43308685071e 0xf14502837106ea 0x19e413183cb0782 0xf041e28aab0d2a)) (q (w 0x148632d80178796 0x160c471865f15d2 0x14fc1bb83710782 0x16cc54e87068cc3) (w 0x2aac33586650aea 0x14840ba86850a7e 0xf2c1e083c5140a 0xf0632d86610cc6))) (q (q (w 0xa9c32385fd14b5 0x26b402789988797 0x3242e6452184c6 0x2bc444180088b9b) (w 0x2d92330c28506da 0x1244247820f0602 0x2b6a33cc3510696 0x110a342c003141a)) (q (w 0x34c2e780f9159e 0x1a562b5881681a7 0x13a2357c56b127d 0x1f82075c0eb12f2) (w 0x1a434a44e993d2 0x1a63fd84e30ae2 0x7bc4cb831d12c1 0x6740d588670ca2))))) (q (q (q (q (w 0x1b5412c806903ae 0x4443d9805700be 0x1fec27485f30f7e 0xc763f787e101f2) (w 0x1a563fd82e90d29 0x1ecc3df84e90be5 0x36c133827d0d2a 0x1be407c831d0cca)) (q (w 0x43a18ec7850fc2 0x156c4758519132e 0x205436a84e30b8a 0xe3c206841d083e) (w 0x1a44e244e98fc2 0x132c02b810d033a 0x7a43f0838f0ff6 0xed2034c0c515ae))) (q (q (w 0x90427480691052 0x1fbc3c287b315ae 0x3e41c787fb0996 0x60a034c0c50fc2) (w 0x10542f984690d12 0x45c411841d081e 0xe3c26584a711be 0x13a6271882c8307)) (q (w 0x241c1bd856b08c9 0x193c33d88e1075e 0x2d0c23489e90c7a 0x13a440a841d02ca) (w 0x60c02b805f0daa 0x1a4153810d033a 0x1f3c40780f9063a 0x1fec26587ef0df2)))) (q (q (q (w 0x13ba034c7e1071e 0x2d8a0c1c05d00b6 0x179403e431d9412 0x119602d805f034a) (w 0xecc0d280af09d9 0x17f4329803b0222 0x18240a683f508ca 0x19cc33782ff0432)) (q (w 0x20944298867021e 0xc74398899701e6 0xe3c034879d04c6 0x1e1437c87cf0996) (w 0x1a63f087ef0ff6 0x26cc0628a371659 0xe2c2fe84c30222 0x107c52888e50d0e))) (q (q (w 0x156433240af84c6 0x26cc0eb84c30086 0x136c3f781ef16e2 0x1e140d882631582) (w 0x149424743f58f3a 0x17f4030868709d2 0x31406d81110cca 0xfd40f482b1167e)) (q (w 0x136c3f080af0daa 0xc6c56080e70362 0xc744cb878510fa 0x142a057c7ef0f3a) (w 0x133c20e88e51586 0x1b54118825d102a 0x2bc02b805f03ae 0xc740d880e7132e)))))) (q (q (q (q (q (w 0x1f843f7879d1582 0x2dbc2fc40af89b6 0xa9c06281130b26 0x10745d582e10af2) (w 0x20542e387b3099e 0x8c45b8824304b2 0x3e43f781d709d2 0x2eac2e342e18fc2)) (q (w 0xa9c2ee43f595ae 0x13b62b5885688cb 0x13b415387c31421 0x13be07c86af099e) (w 0x1fbc277841d0d5d 0x22b2277c7e11666 0x1abc599452580c2 0x15c2b184ee8ab7))) (q (q (w 0x6b429282e10846 0x156c29f83f50486 0x1be40c687fb04f2 0xfd636a84db1666) (w 0x199403081b305c1 0x62c36a83f5112a 0x2ccc37c818d0ff6 0xbc459f42e189b6)) (q (w 0x119442b42f184fa 0x2542488463025e 0x17e42fe85e90d0e 0x31407081110e2e) (w 0x2ccc26d823105e2 0x24fc15388e0812b 0x11a4236846310ae 0x19143438a510922)))) (q (q (q (w 0x44438b85fb0bfa 0x1f3c40780c501c2 0x4be02f841f01f2 0x6b44cf809503ad) (w 0x9f459f86650aca 0x19e204ac4db112a 0x17ec2fe86450d0e 0x8ec11b8117127e)) (q (w 0xb042768465054e 0x107c02f812f012a 0x2ccc05780f905c2 0x1fbc3f08069100a) (w 0x6340c581850ff6 0x1be43c287cf101e 0x11b41c6882280d3 0x2be22f8490812b))) (q (q (w 0x1a43b5412f882a 0x2ac1ff80a080d3 0xb862e28a7e846f 0x1374178c505093d) (w 0x13be2b787fa87eb 0x15b442b450589c2 0x17762b6893e8ab7 0x1796236840f11c9)) (q (w 0x68c34ac3db022d 0xc1c25c41a380b6 0x15ca25cc0f90342 0x1dac2ad85058a0a) (w 0x13be27780688ab7 0x12a420c84ff0a91 0x1a64148855101a6 0x18f4321882b104e))))) (q (q (q (q (w 0x175457989cd0472 0x24fc0ba8805121e 0x32406680cf102e 0x1f3c40782730ada) (w 0x1be41ca82a904e2 0x17544e685dc81a7 0x45c3dd80c9131a 0x189c41580f90226)) (q (w 0x18a431f862b0bf6 0x203c07c80d30552 0x6043f086f90f9e 0x1e742ad87ef0a0a) (w 0x13bc0c78189063a 0x2e32069c0690ed6 0x2a5c25c80c9019e 0x3e4154838f0346))) (q (q (w 0x205c3f08175100a 0xc743ce80d3059a 0x156c277818f0312 0x1dac13887cf101e) (w 0x2012069c0690df2 0x9c4079817514da 0x1fbc2c1893f0df2 0x29b43f741818fc2)) (q (w 0x20142b984e3102a 0x6043f080f302ea 0x1cc43b586f904e2 0x216418a8a568303) (w 0x68e55c8ad90f76 0x1a4069818110dd 0x16c01e811680d3 0x2d405d813c807b)))) (q (q (q (w 0xb5c27e85848177 0x3dc02c823e81a7 0x186c0f185d50c42 0x1661a8834b041e) (w 0x60609f82b5028d 0x2bb215ac49312f9 0x1fc2418453043a 0x124c525823285af)) (q (w 0x2b644c884468467 0x1db218ac0f9104e 0x43c07380f911f2 0x5d43bd878b0996) (w 0x146437381b50dbe 0x16cc512897508ce 0xc763bc87750f06 0x1db43b78a8b0e89))) (q (q (w 0xcbc18f82c10e3a 0x15d437385911092 0x16cc36f81750f16 0xc7618e87830eea) (w 0xc72241cab90f3d 0xc763c185b31086 0x1e0433581750ef5 0xc743c28a650953)) (q (w 0x1d2c25444b98f06 0xc743c284b9036a 0x39218ec7750f06 0xc743bb44a98016) (w 0x12e63bc856b063b 0x1dd2277c5c50f89 0x1de227fc77708de 0x19ec423856b0b32))))))) (q (q (q (q (q (q (w 0xeda244c31d0912 0x1de41bf805d099e 0xc6446a85990002 0x19ec33f8827108e) (w 0x117c20e877d0ee2 0x618e848908b6 0x10743ba86df091e 0x1ddc277878109fe)) (q (w 0x16ec54e80be876f 0x1d441db8785063a 0xede4d080a2817f 0x173a244c6b10b39) (w 0x236227fc05d00b6 0x60e248867b0306 0x247223ac475091d 0x44254450581be))) (q (q (w 0x152651081bc8953 0x19341688bbf0ced 0xd441868ade8aa3 0x2372181c303069e) (w 0x15d42d68abb0456 0x156e27f865c861b 0x8ac29d4599818e 0x188618588988c37)) (q (w 0x189e24984d5123d 0x18ae53889290e7d 0xd2a2e6c0cf0b99 0x7ec5dc46439102) (w 0x1ac60e786af8562 0x6c426d808f1109 0x334384408f8316 0x145a3a2c7750dd2)))) (q (q (q (w 0x5fc2da83bf07f2 0x28c2b28a37048a 0x3bc2e7451789c6 0x10cc2bf40e981d2) (w 0x77c11582a081df 0xac445041df836e 0x10cc05e881e8867 0x2d440f40b98172)) (q (w 0x15a415b82bb1142 0x2e613184930172 0x64425082051245 0x2e424981b703de) (w 0x6dc1318af6836f 0x128410282808867 0x26cc0f742818322 0x6dc25f84330502))) (q (q (w 0x2e613184930172 0x4a0dbc0dd0e5d 0x15a4217882f05e2 0x244402882a10576) (w 0x29d40f782630976 0xbc629484931402 0x10ce251839f06e1 0x10cc0c984af0cb5)) (q (w 0x2e417884c10376 0x64c21942f18926 0x12fc25e81bb06e6 0x199a257c0b90926) (w 0x10cc0c984bb8782 0xa0421c84a28327 0x169c19785690322 0x1440ef82a10a7a))))) (q (q (q (q (w 0x124c0c981bb0982 0xbc425780b904c6 0x15f40cc40b9895e 0x2e626980b88323) (w 0x64e18d86510c59 0x98c4a487591189 0x6ee417849e8333 0x15b43ef41df8a1e)) (q (w 0xf9c1f28a828503 0xbc613488a28543 0x2e0a176c51105d9 0x8ca1f2c55d0afa) (w 0xdc149423389a6 0x17b407a85cf01aa 0x123c22d825e806f 0xa4206aca0b091a))) (q (q (w 0x5a212fc28f163e 0x16dc2a542938242 0x10ce070850487cf 0x27e220dc0e30835) (w 0xc840c944398b76 0xc3e266830e8327 0x59a0c8c55d0321 0xa9c1cd416782de)) (q (w 0x127e15286388737 0x12d21c6c38d0bc9 0xf4433b44af899a 0xffe1ff8b0c87a3) (w 0xb0a25ac0e10f91 0xa9c52d42c3899e 0x1cec56281808a0b 0x152e19789d48a23)))) (q (q (q (w 0x2d022bfc2d1148d 0x3c25d417f82fe 0x16d60f289ae8b4f 0xa3a2dbc56d1005) (w 0x190c34942ad855a 0x28cc13d45e58616 0x14cc2b081910ca2 0x6462d785ad0966)) (q (w 0x1e6c259c56b0f21 0x18b627f86188bdb 0x18e61c38a070945 0x2be40f74643831e) (w 0x19de5d688a70ccf 0x199e2b282690ccd 0x19de14d82690ced 0x4523bcc56f0ff1))) (q (q (w 0xa9c352411592aa 0x8ec31046a58616 0x1e7e02f86d28f07 0x10fe26a8493087d) (w 0x13560eb88af03d5 0x17cc2fe868707dd 0x1f0e0ce889c87df 0xeda3e2c55d14e9)) (q (w 0x16b21dbc5b90a4e 0x2ba3e4c57b08fe 0x11b423483bd132a 0xb1c4c340af9012) (w 0x1a0c47980ae9013 0xa2c322819f1053 0x67e07c8235069e 0xa2e07c88290c89)))))) (q (q (q (q (q (w 0x17f457887bb006d 0xb4c05786870c6a 0xd241a586190c3a 0x252c0cf80f91012) (w 0xc7405f876f0eda 0xa2a01bc77d0ee2 0xdc31e86411746 0x252c18e87710efa)) (q (w 0x1db407c80bf0ede 0x20a607c8ba4806f 0x24ea416c4930971 0x45c2c283ab068e) (w 0x1a1c33e85fd0d4e 0x1aa1d5c41d120e 0x16142f1864d05a2 0x191c1e586a71662))) (q (q (w 0x241c343867d0d02 0xc1c1808a29083a 0x45c02d87bb153e 0x118c342800880d7) (w 0x1eec02d806b08be 0x17dc31887bf022e 0xe343b8877d119e 0x1ddc18e80f90a5e)) (q (w 0x1932035c0bf0ede 0x19fc598890708be 0x118c5b343cb8c82 0x2d8410d463185a6) (w 0x2210dc7850eda 0xe9402d8463088a 0x1efc3dd81170756 0x28a446785f700d6)))) (q (q (q (w 0x14bc18083070796 0x3e41538037071a 0xc743b8877d050a 0x1ae05f876f0eee) (w 0x1e04035821b0ea1 0x129c36f85970d22 0x447f406b8eea 0x2b02000c77708de)) (q (w 0x1db43a8821b96c2 0x1dd403587850e32 0x2fc3b787770dbe 0x190c34f406b905a) (w 0x118c38087f50866 0x1d440c184e1124e 0x1ddc20e831d0ee2 0x60e19b876d099a))) (q (q (w 0x2234238871d0eda 0x18c400443a58eee 0x75c3b987bf0462 0x15c02e88cf0bee) (w 0xdc46f819d0796 0xa1407c8865021a 0x133420e877d074a 0x1384446846908da)) (q (w 0x2fc3b787770ea2 0x253201bc771063a 0x1dbc01b82a70306 0x3cc5364037817e) (w 0x1ddc01b871d0307 0xdc5408780806f 0x1fd438040378dbe 0x276c0d784630d3e))))) (q (q (q (q (w 0x141c17f829d070e 0x2c945b186770cce 0x232218ec31d0eee 0x107c0c786c104ba) (w 0x40c08088e50d3e 0x1ddc237831d01ce 0x3cc4de431d89ba 0x1e043a8831d0e3a)) (q (w 0x1e143bf80010eda 0x1ddc36f878b006e 0x1ac3bd80bf0ede 0x16c2000c7750972) (w 0x52201bc55f14b2 0xdba035c07d0162 0x164a058c4470f76 0xf3434240bf96b6))) (q (q (w 0x26a207dc0fb0bae 0x1140e24149840e 0x42c1568618840f 0x132085c9dd09fe) (w 0xf8403d404d880a 0xab6328800080f7 0xdda174c2e90001 0x36c4ff431d81b6)) (q (w 0x124c2688a7486df 0x268c54a8282874b 0x10bc15980c28757 0x1fc41e81ef0cbe) (w 0x30e0b180850106 0x20f422c82b703dd 0x1cc04281610106 0x40c32f416180ea)))) (q (q (q (w 0x15b43fc42b78fea 0xf3617382ef0002 0xf361e6863b0f4d 0x10164a084811079) (w 0xadc3c880e70799 0x5840b484050ff6 0x1cc037813b0186 0x1f5403a813902de)) (q (w 0x1dfc37640c38fc6 0xdd441e81b90fe2 0x260c2b1842f0862 0xcf43fd87e30faa) (w 0xcc415887a70f22 0x4ec0618851065a 0x30e037807500e6 0x1e4204dc09b0815))) (q (q (w 0x8c44f241398e32 0x102a09dc5bd1176 0x1fec29b822f013a 0x1bb43c887e30276) (w 0x56c15b8051009e 0x20c338865f0026 0x1d403780c302de 0x11c04d409d8246)) (q (w 0x1541fc80a88137 0x88c115821f0136 0x48c009809d02d6 0x5bc33881410cbe) (w 0x20c061806f00ea 0x4ec3c8409b8faa 0x87416b82b70dda 0x20c037816f043e)))))))) (q (q (q (q (q (q (q (w 0x2763f187fb0faa 0x114376898b0271 0x27405441398132 0x1fec3ea80830272) (w 0xfec20387e3080a 0x5bc06184b7107a 0x1bb204ec09b00ea 0x197c3fa87910e32)) (q (w 0x10143fd87e3013a 0x1bc03a87d50136 0x5bc06180731336 0xd8c12c875e8137) (w 0x214404ec0c302de 0x26e039809b0f4e 0x1e4431d809d0f4d 0xadc3fd87e30faa))) (q (q (w 0x5a40b1840501ce 0x1fc09b807502de 0x1bc04d80d90cbe 0x1f8c38c87d48137) (w 0xcc43d387910ff6 0x1bb404d8851065a 0x36409f409b80e6 0x26e08f809b02de)) (q (w 0x2761538903120d 0x2061c56d0001 0x15b4409413785fa 0x4ee2b587f68273) (w 0x384173824704f9 0x5862318a60827f 0x36606f80d90975 0x7120b1c5270465)))) (q (q (q (w 0x114458341b98446 0x10c14f41c18382 0x6340614247808a 0xad215bc79b0187) (w 0x18bc00042d78876 0x5d415b82d6867b 0xade3c682d7031a 0xad425083830a29)) (q (w 0x208216bc4d30926 0x79451d853b0812 0x19ec42385fe86c7 0x22ac3ce846f091e) (w 0x1e6420e80a30a32 0x124c269878d09ca 0x89c17543758f1e 0x14941b18ae10846))) (q (q (w 0x276438f870304b2 0x246c23a88d30d86 0x11bc20e86b70d06 0x1e7415b87990bfe) (w 0x1e6c54e85bb0b8a 0x1e3c051851906ea 0x9663c684d30926 0x171c2a780c30941)) (q (w 0x1e3c05183750f36 0x30e12c84d30926 0xcf212cc5d906a1 0x81416b433d86ea) (w 0xcf40c68b3f0942 0xadc0618739166e 0x15cc1ba84d30926 0x1da2061c75309a6))))) (q (q (q (q (w 0x3bc00a42b79666 0x410d892481df 0x10a216bc4930172 0x124c10d433d87fa) (w 0x2e416b81750eb6 0x77c3d640b98186 0x171a061c9130af6 0xb5e3e981df82ea)) (q (w 0xd8e14c85650435 0x136c2b981b10b46 0xd8e0d8836286eb 0x2aa21e6c2a912d9) (w 0x1f7437482a9099e 0xb5c0ba87d50f46 0x2e1a16bc5c70002 0x171c16b827b03f2))) (q (q (w 0x6c41ab86af0462 0x14f4439855d0aca 0xdd4115861b077e 0x15cc1b182ff0a32) (w 0x29a16bc4db0172 0x806499820106b2 0x7bc0cd82b1167d 0x2eec08080b50402)) (q (w 0x7440eb804300ca 0x15cc0d882d7004a 0x263c30d84091476 0x8ac29e88730aca) (w 0x136c05c837506c6 0x1ba43a283cc8403 0xbfc16bc5c702ea 0x15cc1ab823106c6)))) (q (q (q (w 0xd6600081b109b6 0x2ec1ac81df0f45 0x66c480809f0132 0x72c49980b51142) (w 0xd5c073896b020a 0x1abc0d884db0ae6 0x33454c409986c6 0x1e9c38286c5099e)) (q (w 0x416b86e30f5e 0x18c0108949027a 0xcb402980570046 0x4040ad8153177a) (w 0x8c41ab86af0132 0xe2c17f85730362 0x136c1b1805101ce 0xdcc05a89828043))) (q (q (w 0x158c0d88021004a 0x14426d8911077e 0x7ec0ff81d08043 0x2662b687ec804b) (w 0xdcc05a89c91221 0x158c010833712d6 0x12fc53e883700a2 0x6c41b182010d52)) (q (w 0x111a010c4db0172 0x6b44df409f9212 0x2c5433883c08177 0x56e2dd8b3282a7) (w 0x72e01080b90bd9 0x6b4002831d1755 0x12f4261856503bf 0x1b0c28c82310a4a)))))) (q (q (q (q (q (w 0x80653485470a9a 0x150416187ff0c39 0x77a161c4f9046a 0x12f426185650366) (w 0x804161850b0a32 0x211c267879506da 0x1a0434c867b0632 0x77e20e846f091e)) (q (w 0x11741de880d088d 0xecc1d782d506f6 0xc6446a81df0716 0x123c33d867f104e) (w 0x12743ce870308de 0xdb426d81751156 0x2e43c884cf0f2a 0x1e1c3708799083a))) (q (q (w 0x76a0efc02116aa 0x77c3c64201943e 0x86010878f0396 0x12ca0e5c23b04b1) (w 0xf8419e41df8172 0x1e745a6871e84b3 0xb0e233846f08e2 0x294a16ac0b910bd)) (q (w 0x2e43ad875f036a 0x15ac3f640218042 0x2e43f1874b05af 0x14a18cc75d0042) (w 0x1abc35488a1016a 0x2c6c43e82630aa6 0x1a4429389a080a7 0xc762958516816b)))) (q (q (q (w 0x77c3cd89d30041 0xcf602f887883bf 0x25aa1abca770041 0x28dc0cc81971326) (w 0x2d1a1acc26301c2 0x17142df87b10172 0x1ec21b9c02106ae 0xebe3d383758ad6)) (q (w 0x5fe2ac817f0cd1 0x75c0218bbb01b6 0x23c43e8b1b00a6 0xc6426b800104c6) (w 0x841ab85c50b7e 0x2eea029c1df0362 0x40408183631482 0x16e426b8b5d0e46))) (q (q (w 0x77c0d8802106ae 0xdcc18c80531362 0xd5c2df87df05aa 0x5fc00040538042) (w 0x4441548663018a 0x149402b896f00c6 0x294436984e904ba 0x17cc33d80e70aca)) (q (w 0x13645ae821b06c6 0x11bc2dc85c50362 0x77c26b80530dee 0xdcc01083570b7e) (w 0xd5c2df87690632 0x5fe2b6808f8042 0x222c51b81850639 0x16fc18c80b906b2))))) (q (q (q (q (w 0x77c13183570b8a 0x15ac386421b8042 0x2984073881e85ab 0xb5423189db05fe) (w 0x23c0bf80010436 0xc6405c805308de 0x267c332405383be 0xcb44b58064811f)) (q (w 0xd8c128825d0086 0x1a40e8890115a2 0x14c3b581b109ae 0x77c01083570b72) (w 0x14e26b82548043 0x8c412e88f108c9 0x15c0ce86948173 0x2e40bfc1d903a2))) (q (q (w 0x5d440b85c7059a 0x3e43d982a704e2 0x9c04741b18df2 0x7640fd81ea811f) (w 0x994133808f03aa 0x44d2827f0506 0x136c03480210362 0x1f843b584db0ae6)) (q (w 0x11a4221408f8876 0x23c5aa886e83bf 0x6b412081d08437 0x86c0008ad704a3) (w 0x1a43b584db0876 0x153c250408f811e 0x95607088fc8437 0x2c2c0bf42d58002)))) (q (q (q (w 0x6cc0e8417f84ca 0xb0406d86650172 0x5fc13d827f000a 0x11744704005854e) (w 0x17f43228687120e 0x1c5c06281fd0bf6 0x20542e3849d1152 0x6c41c68001000a)) (q (w 0xa141b68345054e 0x15c4034808f101e 0x1be407c87ef0a12 0x13b43b580210fc2) (w 0x23c15a87fb0a12 0x269459b400580d2 0xeaa047c0e11682 0x128415a83831566))) (q (q (w 0x1ce45a380b98926 0xa940008a910f62 0x136c4558021054e 0x5fc0c68b4682ff) (w 0x22ac0008a910f62 0x136c01082a5054e 0x26ac1218b2e82ff 0x2d041f281ad0176)) (q (w 0x136c04780e1030a 0xc6654d85b08363 0x286c12e88c11625 0xacc0a143578a4e) (w 0x7bc21b81210ad2 0x2ab415082030a22 0x20bc3d681bb056a 0x58c5a98b370186))))))) (q (q (q (q (q (q (w 0x144a084db0926 0x136c2dc83568187 0xf42228a568243 0xa4421f87bb042a) (w 0x17f441383151106 0x129c343867b0c6a 0x124c07c828506da 0x1c1435e80c2807b)) (q (w 0x1e9c01e849108c6 0x9c401c87b10ad6 0x10740bf84db0042 0x1436281210f5e) (w 0x16c308825e807b 0x44c061c117018e 0x124434386350bfa 0x6c43d8870508c6))) (q (q (w 0x107401e80011156 0xdb425381210f5e 0x8407c84db050a 0xf6362800502fe) (w 0x19ec2fe88270345 0x3e4142836d0d0e 0x16e42938aa48243 0x136c206841d0f5e)) (q (w 0x11c44f88121091e 0x129c362803d0e42 0xf6002817f0042 0x67401984930845) (w 0x15ac148825f0f4e 0x5fc01080f9094e 0x2ccc42a80af0c26 0x123c2338a1b0f5e)))) (q (q (q (w 0x17cc2fe882b0d0e 0xdb401e8a9f083e 0x5fc01080f9050a 0x72a01ec7ab000a) (w 0x6040b786d3083a 0x2bd4279850f0e76 0x8cc5a981bb0a32 0x204c2b787f90926)) (q (w 0x1cbc17f8941076e 0x31426d8bc5072a 0x5fc01e856d0e2a 0xe40668021000a) (w 0xec049412184e2 0x175441585e90522 0x2a7c57985f30bf2 0xa141b6805f12b2))) (q (q (w 0xcc0a94093883a 0x2bcc39785d502de 0x202c142836d0612 0x68e447888282c7) (w 0x202c0b180930da5 0x14c424083188127 0xedc049881282c7 0x8407c81a305fe)) (q (w 0x28c2049c2710072 0x2bd411d86d302de 0x25041db81631026 0x51c0a781448347) (w 0x2144f5407780ee 0x204c11d86d302de 0x1dc57a84811436 0x8c44a081a30662))))) (q (q (q (q (w 0x11e41f683d0828b 0x25dc238869b14f2 0x45c02b81450e5e 0x18cc2fd88f50d06) (w 0xb2404983471106 0xa141b681210582 0x32406280f909b6 0x15b438a880b019e)) (q (w 0x84002817f007a 0x24e1388039019a 0x78c30683d504bd 0x9c401c84a71016) (w 0xc1c0bf8291104e 0x17cc41588830602 0x15b401080f90f7e 0x17ec314864503e6))) (q (q (w 0x3e404987bf0bea 0xf4002817f0042 0x2bc20f823e8127 0x174c30e86790c3e) (w 0x17f4343828506da 0x19141a58301060e 0x63405c41218bf6 0x15ac0a2c7f30173)) (q (w 0x48626d80210242 0x8407c87bf119a 0x1874183819e829f 0x68e142836d015e) (w 0x2d0413e8565166d 0x1c440d141bb81c2 0xb4c16381bb0e26 0x22ac39c814f0582)))) (q (q (q (w 0x17f4343817f09b6 0x53e01080f90f7e 0x1b4445c81b10e25 0x233411c81f50e5a) (w 0x19140a782d1148e 0x17cc2fd86030d46 0x8407c87bf0bea 0xd420a7c73902fe)) (q (w 0x1a9c322858503ee 0x72e16885f50bf6 0x14042c2883311f5 0x72c08b84ff0cba) (w 0xb440ee8463018e 0x15fc4b48a9e83c7 0x1b440d8872c83eb 0x78c38981f51232))) (q (q (w 0x5fc142836d071a 0x8407c852f0e72 0x1a142eb41e38002 0x1a0c2c280af08be) (w 0x6c41588270d4e 0x18f431f86451052 0x8e427e835108ca 0x129c0ee82d103c6)) (q (w 0x8407c828506da 0xc040d1401b82fe 0x1914414828b0d06 0x20220eec28506da) (w 0x42c1a541e38602 0x774142836d033e 0x1a1c31a85fd022e 0x42e07c81e30346)))))) (q (q (q (q (q (w 0x42c18383b115e5 0x17f408b87bb131a 0xdb40d186870c6a 0x42e07c81e3050a) (w 0xe2c20e846711c9 0x14cc05d83e50b62 0x1c440478b41030a 0x8407c84db018e)) (q (w 0x484232419f818a 0x6ec02e87bb0582 0xa141b687110012 0x1ce40bf802101f2) (w 0x400d84db1156 0x241c419858483bb 0x139c0ee846305a6 0x840bf801b0216))) (q (q (w 0x133c0a241dd894e 0x77402d839111be 0x3e417f819f083a 0x22ac00d810b0e72) (w 0x840bf800109b6 0xb4c04e4145894e 0x6c4395409d88c6 0x1b3c04e89190e22)) (q (w 0x3e4142836d12b2 0x514000817f0042 0x5fc01084a70216 0x119c04f409d8036) (w 0x22442d8838b08be 0x14cc05d833907ca 0x23c5a081850416 0x14bc26d828506da)))) (q (q (q (w 0x9f20a2c02101f2 0x22ac59b85b50aca 0x48402c419f89b6 0x78c142836d06a2) (w 0x166403802101f2 0x1a0c2e78a03022d 0x191441488270bee 0x31c02c863d0c82)) (q (w 0xa141b682d30196 0x166403802101f2 0x246438981450e59 0x274403838d00b2) (w 0x53c062801b03c6 0x8407c828506da 0x136c455873902fe 0x2704397401b8002))) (q (q (w 0xe2c472846708e2 0x2d040c280bb07ca 0x8407c808f01c2 0x22ac39c8813083a) (w 0x19ec53c405989b6 0xb044e6409d8d46 0x67c3a38b3f0177 0x1efc08b80c500b6)) (q (w 0xa141b686470bfa 0x1eec07d41218042 0x1904414882b0bee 0x2b3c4fa83bd0c7a) (w 0x241c24788fb08ba 0x1c5409086730d0e 0x204c1c6841d00b2 0x22ac39c801b1016))))) (q (q (q (q (w 0xdb401e80930002 0x8407c84db050a 0x140ad800502fe 0x3fc1c884468037) (w 0x16600386d6807b 0x231a049caad118d 0x13cc44440ff86a6 0x118c2b585850dda)) (q (w 0x2d0459f86d70582 0x3fc29980930876 0x1d0435d409389b6 0x1b640c681b10dda) (w 0x1a0c02c8a79011e 0x24c35586ad0d32 0x1b8c20e856d0002 0x14fc2e5405982b6))) (q (q (w 0xeaa049c4db0b06 0x15ac37b40ff831a 0x24a0a2cb550243 0x16637586e900b2) (w 0x16cc002846f1255 0x8420e80590dee 0x1b8c3758b330dd2 0x253c0904059828a)) (q (w 0x16626d80590dea 0x12842a7858b1565 0x2ab40c680ff0706 0x164376849306a6) (w 0x1663758b3309b6 0x16400081751185 0x9b431b40598dd2 0x74c25f40938af2)))) (q (q (q (w 0x1bda0a2c1eb03de 0x134c0da414f918e 0x14cc5ac85a082eb 0x74e42582b48363) (w 0x2720eec27d0001 0x16cc186409d883a 0x16602c86dc83ef 0x5a2101c8ef0a85)) (q (w 0x2d7a041c0830672 0x47c04189cf126a 0x1cc4e740d781ae 0x28d209ec083027a) (w 0x2c143b4416981f2 0x1d8c4e68766842b 0x8ee45985da8467 0x1d6c3b3810b0ed1))) (q (q (w 0x13ac048410b8ec6 0x1afc0f1838d0a5e 0xdb43b187550ed2 0x1d52048c0f9050a) (w 0x4c2d34215842a 0x9b616b87e284bf 0x45a145c01504bd 0x124c0e9429181e2)) (q (w 0x2d400241d389a6 0x2d601082ff0616 0x6344e582b310c5 0x124c1d280ff155a) (w 0x9b62c1826c8543 0x1d7400084d70542 0x274c3f642c98fd6 0x492164c7eb0592))))))))) (q (q (q (q (q (q (q (q (w 0x6cc59341258926 0x38c06d89a30976 0xc3659d8bab0cb2 0x90c4b680c51755) (w 0xb044c343158462 0x149425d88950633 0x1b24186818b062a 0x22ac002830b12b2)) (q (w 0xa9c000875d09b6 0x1643e980f90f4a 0xc36164853f0042 0x9b218ac96504d9) (w 0x15c0ec8347831a 0xc540ce83db022e 0x1f4c07c82a70002 0x1e9402c84db0042))) (q (q (w 0x1c2a18ac30d0fda 0x6ee16082d30376 0x15cc2e38347011d 0x1fb4164853f09b6) (w 0xc52047c001061a 0x6c401281fb0f2e 0xd1c4d281e1149a 0x165c047819f167e)) (q (w 0x14fc26d85730b8e 0x418687ed0592 0x1b2455a8524804b 0x38c06d84f10976) (w 0x171c0dd8025018a 0xa9c00084db0ae6 0x1643e980f90f4a 0x1fb4164853f0042)))) (q (q (q (w 0x1d72012c75d061a 0x14c05c408f89b6 0x6cc25d419f8002 0x2b5c59380e301b6) (w 0x6c612886511346 0x213c3ae819f04d9 0xd14047857312a2 0x267c26a4025804a)) (q (w 0x12ec0f482410aca 0x3844498ad704fa 0x56c0d8818b05ce 0x1f52047c05309b6) (w 0x6c63ef815b8ad6 0x1d6c26d8b55033e 0x7865b988128377 0x7842b581610e19))) (q (q (w 0x6c0cf808f08de 0x402984db16aa 0x1640dd802101f2 0x4fc35f408f804a) (w 0x2a7c46986ff0e36 0x12242f9867b05fe 0x1da423783c71166 0x45488951000a)) (q (w 0xac01281bb01f2 0x4fe0108059011e 0x1449087c30321 0x119c237846906fe) (w 0x241c24588070fee 0x17f441586530d0e 0x25450885f30bf2 0xdb402f841f153e))))) (q (q (q (q (w 0xac07c8053050a 0x15c426984c70042 0x9402c81bb027e 0x293a04ac001011e) (w 0x209c35f844311d6 0x2543b389070cf6 0x15c401080f900a6 0x9402c81bb027e)) (q (w 0x1da44868001011e 0x940dd813f02ea 0x23c37f4053811e 0x2edc1958004812b) (w 0x8401580f90906 0x254231805305fe 0x6ec09f81750ed2 0x14e047802500b2))) (q (q (w 0xbfc1478a150c65 0x7e424d843c812b 0x1244ad809506ca 0x95413e81e70ace) (w 0x15c402982e701c2 0x23c015813f09a6 0x16401081bb01f2 0x107c36840538002)) (q (w 0x117c07d8ace811f 0xdb4248848f015e 0x256413882b050a 0x297a057c64d0465) (w 0x3ee000874913ce 0xd2209fc0530ea9 0xa141b681a30796 0x1a1c2fd86450bee)))) (q (q (q (w 0x2520b0c7630bfa 0x16c168823910ea 0x45c3dd810b0ec6 0xe3420e81610226) (w 0x1d9c07c81e30a5e 0xedc24e84a7027e 0x16401088b3000a 0x407d8571004a)) (q (w 0x256000849d0ed2 0x42c1e782d1015d 0x58c4a083b704be 0x2438d8005015a) (w 0x16c48c852f0e32 0x1eec3aa87630ed2 0x18f42f98113022e 0x15c41c6849d012a))) (q (q (w 0xa141b684a701f6 0x3e409480530002 0x25601280590042 0x7942e382a10639) (w 0x15cc00d8b410b2e 0x1274070805309b6 0x2be000802500b2 0xa1405789630129)) (q (w 0x25602980590042 0x127400040fb8eb6 0x4fe02987a28217 0x43a581e50639) (w 0x2d020b0c02501f6 0x40b0816381c2 0x86c1a9416181f6 0x15cc0128493031a)))))) (q (q (q (q (q (w 0x5840bac4db0002 0xbd42e3416181f6 0x14d459784c08323 0x3845a081ad0442) (w 0x9f42998190833f 0x67c2b280e11682 0x136c000857300a6 0x20b0c16101f6)) (q (w 0xbd40d8419181c2 0x28c2b2819104fa 0x404a802502c2 0xd4a04ac0fb09b6) (w 0x40128493033e 0x25604a80fb09b6 0x145a057c0af027d 0x28c0c885651292))) (q (q (w 0x43a584db004a 0x14ac0b140fb82ea 0x58a07dc00101f6 0x15ac393413f8456) (w 0xce42fb82910e5e 0xd2c2e380570c82 0x87c16082f503ae 0x15945a0827d035a)) (q (w 0x4fc1a980a30322 0x15cc05782a701f6 0x402c802109b6 0x25417f8053004a) (w 0xd4c24e8a5e8147 0x2be05180250002 0xcc44a080770515 0x1dc48c871a80ef)))) (q (q (q (w 0x1d5445d80050a62 0x941b680e10eb6 0x16405189630252 0x1464010828500a6) (w 0x404a822b126a 0x23d456d4077815e 0x44c33080090c66 0x144c4f885f300ba)) (q (w 0xa141b680f91572 0x25417f81290eb6 0x14c02c80a312c6 0x149c26b8021050a) (w 0x1dc0128a1b08ce 0x14c0518754815f 0x4fe41a83f481f7 0x462077c0ef064d))) (q (q (w 0x1044062816f12b6 0x10bc07783f5027e 0x1644b184930c6e 0x2bc0108285067e) (w 0x99402980a300ee 0xae415d82b10002 0x1ae42fe885f012a 0x1464294869d0d26)) (q (w 0x28c03b8021050a 0x1407d8053012a 0xd4c42f4077815e 0x1de01280a300ee) (w 0x127403b80a30ed1 0x2ae401040778002 0x23843b3409580b2 0x1d8c3aa828506da))))) (q (q (q (q (w 0x17f434385fb0c8a 0x2542dc80b48147 0x13fc00281170146 0x20ac4138003154e) (w 0x94142836d094e 0x1d54010805901f2 0x183c03b86ff00a6 0x45c06384fe8007)) (q (w 0x197400185f303fa 0x16407c828506da 0x1d8c02987550042 0x2982001c0770dfe) (w 0x7f204ac46908ba 0x1a1c31a85fd0186 0xe3404a800311f6 0x129c07c87550dfe))) (q (q (w 0x1dc010828506da 0x1d6c012805900a6 0x1c1423187b08007 0x45c24783a711ae) (w 0x11bc11d85f30cf6 0x140d880f91166 0x840ba87390e96 0x9402c805300ee)) (q (w 0x16043d740af8006 0x4b408940b58f46 0x3be31e80c38be6 0xc2c07c88b30476) (w 0x17bc23989f481f7 0x18f433d88f7091e 0x1f4209fc28506da 0x11841bd861909fe)))) (q (q (q (w 0x27d411c8235058a 0xa141b686210696 0x147c41589dd099e 0x107409f88471312) (w 0xdfc07a41618616 0x192427f8399022e 0x17dc34188f70cba 0x584320864511aa)) (q (w 0x211c4ee851f1312 0x133c20e813f1056 0x3ec3ea87d90fba 0xc2c142836d094e) (w 0x1c242c0871281f7 0x16401080b501f6 0x2bc03b8053004a 0x14c2e38125000a))) (q (q (w 0xc26d80010ae6 0x2e40004077815e 0x165c00d81b109b6 0x136c03b88ab00b2) (w 0xe01280af0006 0x15cc2c1817f0b8d 0x164001896309b6 0x14fc010828500a6)) (q (w 0x2be07c88b680ef 0x215c012841d0f46 0x136c2b982a700ee 0x14c02c800312c6) (w 0xeba012c021050a 0x943d781750e96 0x14c00182a712c6 0xe02c8021050a))))))) (q (q (q (q (q (q (w 0xe4012c56f0fa9 0x14e001805904e2 0x1de21785770c6d 0x2a8c5a88227165d) (w 0x10c404940b58a76 0x25940f781b3078a 0x63c05a84030a6a 0x279c2d9875b0c4e)) (q (w 0x13941a984d30926 0x9c401c80530fa6 0x1d6a05ac0590006 0x7bc04983710366) (w 0xd4c201853512ca 0xc13880390fa6 0x134c4ae839f00b2 0x2d415a84350926))) (q (q (w 0xe43ad409380a6 0x2e602c800304e2 0x7a4159842d0a75 0x7ac5a4814481f7) (w 0x281403b80b901f6 0x2d40e9895d0126 0x134c3e9835309ca 0x9c401c80530926)) (q (w 0x20c201cc0590006 0x15b40014053854a 0x24e01c87df00ef 0x16401080af0035) (w 0x1fb420e87690126 0x1da203bc03900ee 0x1fb404985970036 0xada00dc03900b2)))) (q (q (q (w 0x1431d87b10b8a 0xe43f688130036 0x8402c809301f2 0xe001856d00ee) (w 0xd2a002c2a70bc9 0x36c39e401b854e 0x2a3c18b8ac68043 0x1bc0e082988073)) (q (w 0x40c542832d128e 0xc44281991292 0x5bc509826300b3 0x1afc4ad8b7680ef) (w 0x2be17380008127 0x2d62b582e10ebd 0x125c3b481b50eb5 0x2e4532875e8173))) (q (q (w 0x70a05ac0b50ed2 0x19ac3ad404f809e 0x1d9c3ae80030ec2 0x26e449c40b9816a) (w 0x16ac233851901f7 0x15d40da858f07ee 0x131405c876b0b76 0x1d7420e875b0006)) (q (w 0x72092c0b50ece 0x8f200ec4f509f6 0x742a3854d0a3a 0x13fc2e486230c96) (w 0x235434c80d30ee6 0x17402d86a7104e 0x19ec33f868100be 0x118c248811b0cfa))))) (q (q (q (q (w 0x1c6a00ec38f083a 0x2354412809305b6 0x2e43b585bb119e 0x1da400e86ff071e) (w 0x131436e875b024a 0x1d8405a87670eba 0x24e3ab83450006 0x24c3ae867f11fd)) (q (w 0x1c6a049c0b50ece 0x24c23384710752 0x4943b4801d0dfe 0x1d5c26286dd0eb6) (w 0x1d9c0018761068a 0x1dac2dd875d016a 0x2074248401d8172 0x31441c86dc8127))) (q (q (w 0x216c00040b58056 0x34e2408b948173 0xe840548a4500cd 0x19c432d404d809a) (w 0x8440354067962a 0x16c27f80e90226 0xa540b5406b80ba 0x1fc02380510152)) (q (w 0x8fc1638350808f 0x11c026405181aa 0x10041ce404782de 0x1ccc3b585b913aa) (w 0xbfc11880470e36 0x7c42a8834b06a2 0x743aa802b00a2 0x1d9c23186ff0006)))) (q (q (q (w 0x189420f86bf083a 0x117c3ab840f0c9a 0x642023c45b0ec6 0x1d542c18215059a) (w 0x39c43d8930809b 0x44c469871b0ea6 0x17dc3418b791072 0x1d6c01586410c8a)) (q (w 0x1a1c23688d280a3 0x2542fe81cb1122 0x1d4c07c8301016a 0xd4417f820f020e) (w 0x1bfc23180510696 0x134070808d0dba 0x1d8c0158757018a 0x43ad801d0eaa))) (q (q (w 0x15c12b894281ab 0x24643b5871b1046 0xac3ab80f90efe 0x1d5400080030ec2) (w 0x1daa074c6ff003a 0xb040cb87331502 0x1dc13e896b0e36 0x3a43a982630332)) (q (w 0x29443b386bf00ea 0x1bfc206838f083a 0x1d8401588d3091e 0xf3c06a80010006) (w 0x3a63ad801d0eaa 0x39c07c81990ea5 0x2164058411b803a 0x1a1c33d85fd104e)))))) (q (q (q (q (q (w 0x14bc3b1802b01d2 0x41e780d50236 0x2c63ad80030ec2 0x1d4a074c00314b9) (w 0x14e44e685b51142 0x16c42d685b90ece 0x85417e834b05fe 0x1d5400187630056)) (q (w 0x2ec3a94125803a 0x1d40b78077028e 0x107426688df12b6 0xc3b087630056) (w 0x256a05dc01d0eaa 0x287425a89ef02de 0x2ec3b385b91502 0x19341df802b024a))) (q (q (w 0x14bc3b1875708da 0x1c6c00187610236 0x119c49880e908e2 0x1da41e780d50162) (w 0x2c636e875b0002 0x45c1c687730ab5 0x17dc36e811b0a5e 0x2c431e8641104e)) (q (w 0xac3ab800101aa 0x1d6c1e787690ec6 0x1da42b680030ec2 0x2ee40f80008163) (w 0x3143ad802b08a9 0x16e405180b481d3 0xbfc40f87c90ea6 0x35402883b90696)))) (q (q (q (w 0x1d6c3aa802b0002 0x1bfc225801d009a 0x314074871b1282 0x16e415e41258ada) (w 0x1d4c09380b50146 0xd2c17f881f02da 0xeec37f808700a2 0x354070808d01b6)) (q (w 0xfac240856d0002 0x3a438d812515fa 0x1343ad87550056 0x352028c01d018a) (w 0x15b409a849107a6 0x74062804d08c6 0x17f434385f50c06 0x15b400080e10dfe))) (q (q (w 0x207c22f8980809b 0x24c42b6800101aa 0x3e402887530ed6 0x1d6c026811301ce) (w 0x1da436e80c50056 0x25242a5404d8162 0x2028c5b904c6 0xc531408784ce)) (q (w 0x5740af8054811b 0xa340a08067008e 0x242c3a981bf126a 0x1d84015816f00ee) (w 0x119c00e87550006 0x11e20684630dfe 0x11c38d806b0605 0x18d42fe86090cf6))))) (q (q (q (q (w 0x19cc41385e70c8e 0x197420f805712b6 0x208c2238767077a 0xe340b2845f11ca) (w 0x46c297808d071e 0xac3ab80010dba 0x1d8400e87550ec6 0x1da42b684670006)) (q (w 0x1d9a023c75b009a 0x2b240b2876b00a2 0x1d4c131827d0582 0x46c57d84631232) (w 0xac3ab80010dba 0x743aa80030ec2 0x15638d856d08e2 0x162033c5c3117d))) (q (q (w 0x1d4c4ad826302de 0x1dac49887651046 0xe3c00e87550056 0x1b743ad80030ec2) (w 0x5bc12b8b6c80b3 0x1d9c02b895b081a 0xac0b2882311ca 0x2a14027406b871e)) (q (w 0x2a4037807307fe 0xbfc11880d30142 0x19cc323834b06a2 0x1d5c02b84ff0ee6) (w 0x1d5400187610056 0x28ba027c085003a 0x13142dc852d084a 0xac02788df098e)))) (q (q (q (w 0x13e0018761071e 0x24426280510ea5 0x1afc4ad81f511be 0x743aa87690056) (w 0x1d841c78047009a 0x13a03bc75b0006 0x1ac243807702de 0x197402c894115fa)) (q (w 0x436e811b071a 0x1d843b187570ada 0x11c02a80b10006 0x117c22d804d0eb6) (w 0x13e3b484630dfe 0x273c243897f00ed 0x224457e820b00d6 0x46c02c838d1282))) (q (q (w 0xb4416380010dba 0x1d5c02782c1059a 0x1d5400187610ec6 0x11c02a80b1003a) (w 0x117c22d804d0eb6 0x13e3b484630dfe 0x1d6c4a089310119 0x1663ad805515fa)) (q (w 0x1d82035c5b91511 0x408d8003167a 0x13402786dd124a 0x1f1419840778eb6) (w 0x14b42dc806b0b52 0x29843af893109ba 0x1d9c035c75b0ad6 0x2494000811b00ee)))))))) (q (q (q (q (q (w 0x15405880590dba 0x1da4026875b008e 0xbfc4c34059809e 0x16e402885ad0ea6) (w 0x743aa802b0af6 0x46c0358afd14d6 0x436e875b00aa 0x1612028c56d0ece)) (q (w 0x17f435386870a8a 0x15646681130bea 0x1a9c2c284fb14dd 0x31c483867d0cf6) (w 0x46c29780550196 0x14449280010dba 0x13c02c86ff042a 0x2c4026875b008e))) (q (q (w 0x1d843b487630056 0x7600e87550006 0x7ca015c9450001 0x6140004047819a) (w 0x13e13d8000809b 0x2028c27f0001 0xa0c000405585b2 0x1ae13880e480b3)) (q (w 0x203bc0db0001 0x62c000408d81c6 0x28e13180008123 0x2058c2750001) (w 0x99400040b584ee 0x35616f800081a7 0x66a06dc18d0001 0x9c417d40e184e2)))) (q (q (q (w 0x39613c800081c7 0x2074c2f50001 0x248c000411b85e6 0x4fe138894c824b) (w 0x20a0c9350001 0x19a40004145910a 0x57632c8000828f 0x20afc9b70001)) (q (w 0x22840004161934a 0x5ae51b800082c7 0x20bac8eb0001 0x270c0004107820e) (w 0x61644d800082ff 0xbe20c5c7490001 0x2cac000418d84e2 0x4ae0958000832f))) (q (q (w 0x2da0cccb110001 0x2eac00040b784e2 0x67e1388a2c8337 0x20d1c41b0001) (w 0x9c40c041ad962e 0x5e00b80008303 0x20d8c8950001 0x64c00041b38a42)) (q (w 0x6ee13884a88327 0x20dfc3c90001 0xdbc00041c18756 0x3fe07f80008387) (w 0x206bc0d70001 0x84000413d827a 0x40c08086748003 0x40e4ab87cc8043))))) (q (q (q (q (w 0x72e0d0823512a5 0x33c02e837d0205 0x27741898a191122 0x11cc266882b108e) (w 0x146c20e87bd08d6 0x151c56e83d88207 0x19ec34b834b120e 0x8e423981030c7a)) (q (w 0x13340e58aa90f7a 0xa8c20e830b0a36 0x15f406985688207 0x74e0b084a28397) (w 0x20e09e80830281 0x219a063c0c7156d 0x197209ec0fd08e2 0x78606785cf1416))) (q (q (w 0x4920f1c2cb130d 0x5a43c641e782ba 0x7c139416991ce 0x7e30186290262) (w 0x4c62ba85a51611 0x78a0f5c41d0f79 0x720f1c30901fa 0x271a0fac75d03ee)) (q (w 0xc3b081b50cd6 0x7d43b5801d0eb6 0x29940da41f58eba 0x1d72108c76703f3) (w 0x119c38d80f302ca 0x1d6c001876103ea 0x8545c78886842b 0x1fa43b585750b66)))) (q (q (q (w 0x7d423380030ec2 0x84436e875b036a 0x743ae41f58eb6 0x7d6120801d83ea) (w 0x84615280f91595 0x7210ac421095d 0x3e4546421b953a 0x8ae07c86a4843f)) (q (w 0x18f20f1c2a303c5 0x6342c8423390fe 0x14a0c6c5751602 0xa6211ac0f1062e) (w 0x17042ca423d8d62 0x62400e423f93a2 0x1434190823e8313 0x1d2c00e423f8636))) (q (w 0x19ac3a586f48483 0xc37786e9036a 0xc9411f86f90dd6 0x4863768121036b) (w 0x64a11fc66b0de9 0x6d437b81210ada 0x243 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11007057972),(1,231),(2,4685968426419391750169),(3,1585335794821365789),(4,19949194611137382822494212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,6235657096135562895412),(13,11806208975238779559961),(14,168),(15,1032460128717575411683874209797),(16,824246153117728854),(18,15301525557),(21,103366375022644),(26,1906761923957203527807877240659975),(27,103372566488501108851007558),(28,38387564200826136401535001),(30,1540282755446136839),(35,792374714829082662683344609305),(36,9445602263833949479057),(37,113260906021007),(38,95119098552372),(39,103366039732276),(40,97867541938228),(41,2287643992258225815572),(42,106115557187636),(44,103365100077108),(51,31133308234811464514764856),(52,17047003262),(53,702643465285042229),(54,47193029724323313617874886896212115460),(59,10000425012),(61,941346890590560388),(65,5172564142671518223299024740556852),(67,12013690932),(69,1144046262788341966),(70,10000310324),(71,1080943082923106385),(72,92919806599220),(73,29319845686883078237241364),(74,436899197472710678),(76,16912220213),(77,8412431456273836417124),(78,34155733464312479306145823),(79,3579091739247999762454),(81,12282388532),(82,6493907013966452818001),(87,106115556941876),(88,103915862663220),(90,103915862532148),(91,75566202600099326507532341),(92,140204712665140),(93,104465886789684),(95,76473265998789106457747625),(96,116010960257179),(97,8357145066439554520065878691880982),(99,3468379729813248876563),(105,12550823988),(106,103916399468596),(107,631416521322206814367086944308),(108,131951932645510),(109,125905424130100),(110,572004985794191385),(112,1026915284114505781),(113,9298023808194401632309),(114,103914923008052),(116,139100905775156),(117,29233155004771096109321830248753300217136857407494),(119,1020090702294815370192600899606),(122,14647012062339038109700),(125,5192928284423590722709788667134032),(127,1044961020249186356),(129,21103786607845173868427161714087600153),(131,104465886666804),(133,16979828788),(134,31435871731111196889497625),(135,33249297426092078395867158),(138,12138209815825389617160),(141,139100905906228),(144,106115691372568),(146,103366375276596),(149,869298644213637172),(150,96717496956336108350971925),(151,193522435891277),(152,1148557008167231671),(155,9408969986661927780404),(156,138554572144693),(157,131956697178224),(158,31133566534276586880155679),(159,864791187838902297),(160,103915527053364),(162,100616321007668),(163,76169411045731338307141684),(164,130302598029444),(167,16913301528),(169,56825417196149820414279793),(172,626448742861052900785783971973),(173,15301845078),(174,139100905914420),(175,100617059221556),(176,124805576818740),(177,103366375145524),(178,4169428084752600719382),(179,67102135271649454511538321),(180,100066161532951),(181,97868213100596),(186,1153027618150424628),(190,1315106069726666765),(191,140204712583220),(192,623979814585573784367605579829),(193,4169428084752130498585),(194,1153060609606557748),(196,15369347237),(197,140754468184116),(198,5192928284428276736184850930958389),(200,10537312308),(202,1540300897656692758),(203,1144014920733589556),(204,1031427681043161140),(205,1139506374578962484),(207,1139466786656657432),(209,127558717841460),(210,1324087980348203014),(211,9334836215053907296401),(214,1153060609606402100),(216,12617670708),(217,1148524020133584948),(219,76168156378874258460778521),(220,1035932929870848134),(221,85771907293237),(222,980554901272097694702830632989),(223,125906027847732),(224,1044961020249145396),(225,1134989028707237940),(229,1148542163887808564),(230,154488296685655),(233,8560320682279046381620),(237,1000352270494138392211066650677),(238,103366039601204),(239,1540284404982276118),(240,3925075450783760369066426662858031348259635206),(241,3210026233041367851037),(243,1139511322716962868),(245,4685981961959768834110),(246,227056064061462),(247,12483674284),(249,96725429056284504722087956),(250,12953460911),(251,17114833118),(252,139104395526231),(254,10330568530182749233172),(256,435582533445409076593525453312685498630197),(257,38387564236878025916399665),(259,1035927981531652233),(262,13577312602188096593959),(264,3800421122591875637273),(265,1720444882952527919),(266,4169428079250210168840),(269,2097381),(271,28412966809695375000281108),(274,8191178623676855869590),(277,4685936913316963606553),(278,131957436235919),(281,1445725305683058743),(282,4685720721840870203412),(283,7637744768020833730696),(285,4685909894469454848025),(286,57128497286855859746668680),(287,8855009169164619931672),(288,2072817),(291,104465886683271),(292,15680799877894595477584),(293,5152328783856893353759148967338120),(297,14094467093),(300,131957436063885),(304,51083240913905368058355783),(310,15301845088),(311,9445881522749269598367),(320,16912138293),(324,14966956190),(325,131956026753228),(328,10330428913095131996168),(329,67102393593621030745907342),(341,14130714927699797540944),(342,106115557081140),(351,76473782494087081736003741),(353,75564984988835240177492022),(362,106113879220276),(363,16912261216),(368,16175112385),(369,77380587633869427754918046),(370,227054990180374),(372,139101174472756),(373,106115557081245),(374,1153060606586658989),(376,860288146155643045),(386,14905541226988472623148),(391,1612358493171146839),(396,6973162027926608601110),(397,106115691372716),(399,140200686117036),(406,105015642783903),(407,140200551833772),(408,140200551743647),(413,633902378470167539338148495518),(414,29319919473859373075431441),(416,170982581846078),(417,582582189664245382157008212443590168076317),(422,17114734824),(437,1153060605781311648),(438,1491011),(440,108311694327940),(442,138551350829120),(443,124804368744580),(448,77078356052819889910890526),(452,125358017388676),(454,53332153065494),(458,26296534932603932728795161),(461,3210026233039891406868),(465,15436669062),(473,12101532542244747419653),(478,15053020595190753755202),(481,1153060608935755995),(488,307041169708493862060008423452),(491,111225344864159681416372293),(497,1080994217999245484),(499,1148557007093506231),(503,154489907322959),(504,17114734761),(507,1148555358832697534),(531,72845344589573134576918664),(533,16107839632),(534,17114833084),(540,1148539963723669654),(548,103367843486942513972305945),(550,108209708009455643145977862),(553,5152202509741645876319907145195656),(555,1139548704904274066),(570,1585336894332993567),(577,240188176125227632593824112665),(586,15436906723),(588,38387564173825981395951641),(591,10330568524685056909337),(597,1612349146651205719),(599,4169428079254102523912),(600,13208620918393929523270),(601,125356540403766),(605,131951194325124),(631,16174817449),(632,34154552751089622072852497),(635,1860056471602651158),(639,1787965337627672585),(641,463924094242054224),(642,3568500366793346693032449944603238202729480198),(676,980554901272097694701622673437),(683,28412966746643329204822038),(704,4685981954812271845401),(716,2150158270771006118225883240243209),(719,12101573075742046683204),(730,1135012671898640540),(731,138553900974133),(734,4685864843627626627097),(737,227056064118871),(742,14499438108649850052614),(744,633901471333153050184327233708),(746,1823994134176776196),(747,1842008532686258180),(750,141295700803637),(751,3547445),(752,3468379729265103708185),(753,3318029),(755,3350799),(757,116011228913830),(760,38386604753960420403027993),(763,3449113),(765,3514649),(766,3547417),(768,3318043),(770,3547421),(771,12101532542246559785030),(772,3547423),(773,3252517),(775,3252519),(778,14499618272979467206722),(779,1010265461698437987236542169117),(780,1783483730447679532),(782,1842030525603495980),(784,11806488200064608370713),(788,3416373),(789,314470925933374897526839713823),(790,262463237744553761984097697801),(791,138550679355445),(792,37782510891631169438613533),(794,3547447),(796,1044961018638401669),(801,1044961018973945989),(803,3547457),(810,3514697),(814,14610298737421724516418),(817,1134987379439861884),(821,572019281996030039),(822,1855551772463710237),(826,80273342496854),(833,3514721),(836,3383655),(837,3449191),(838,3481959),(844,3481969),(848,77380661425339424266764448),(849,15237402453789557317663),(855,12819341489),(877,19647332235249629719068680),(882,72241545438261959583121430),(883,140754603188397),(889,1540300898059345990),(894,16845930644),(899,9445872513900076630220),(908,4685909891719199383577),(922,4685909879624235917343),(923,1148557009173881015),(927,13208440776058035019846),(929,28412155085388391460806675),(931,14942159953224739758086),(933,16980517033),(934,139104395722816),(935,1265559328744988697),(940,1148518522240204950),(953,1540287703248216083),(956,138553766936629),(959,38387195238940657437827097),(961,96718751551107551914565649),(964,193529012559952),(975,1134986279256268809),(976,3468379729812980416532),(987,1148557006153900192),(989,1261038683667218437),(990,4685968444013859700798),(996,1153061707037786271),(1005,572017632728588375),(1012,572019281996005463),(1018,100615985537171),(1030,15089828501747556081668),(1032,1860056472676524126),(1036,2398346976349900759062),(1037,1540300898462031959),(1040,62870636653085369849487502),(1041,28412966809695372986990600),(1042,12618009843414641926169),(1043,3383639),(1044,11843201539279130140679),(1045,3383607),(1052,10330568525234946908180),(1053,1720444884228038718),(1056,188574767759422),(1058,1000352269977598010409617915957),(1059,3383679),(1062,17114833132),(1063,141295566454848),(1064,106115691282591),(1065,57430728741723228793978967),(1066,141304357945408),(1067,141295700901952),(1068,1540282755445891091),(1070,567521727064997912),(1072,436896997979709462),(1074,3837386685925652897799),(1075,3800484194429417340950),(1076,1148518521434792086),(1077,1148518522240098454),(1078,194070715228182),(1080,436900847076171846),(1083,572010484359241759),(1084,29319919473859373075431432),(1099,138551350526005),(1103,1153060605445677230),(1106,140204712665245),(1109,17114833128),(1112,1445725306958438462),(1114,194070111248406),(1117,38387453493357689371549721),(1118,31435023104314913990017032),(1121,16911867928),(1123,15301845016),(1125,1144014369366417461),(1126,19647258430254538324885524),(1128,3137879),(1130,3449161),(1132,3837359667078345834504),(1133,2109625643747786017824910711635993),(1135,31435023104314913990033416),(1138,3579091736498750930966),(1139,819741999438700567),(1140,4685765761687112572950),(1142,139100905914525),(1146,3514711),(1149,193520556679197),(1154,29319919527907518889558072),(1155,193521630584924),(1162,1441249191900184632),(1163,1153027619291390109),(1174,111225344864159682825822285),(1175,12101573076292473503812),(1179,1143993478645817425),(1180,34156213174255431157792848),(1181,34156139369260889183748144),(1182,141304357945456),(1183,141295700902000),(1184,140202430685341),(1192,16980443329),(1198,9335097462319832473764),(1199,137454121574547),(1203,11806488200064943980599),(1205,10604437637),(1208,4685896368825488080952),(1209,31435023104297871358459912),(1210,1153061709319880894),(1212,1002816059063753481963910086662),(1213,1261038685546291205),(1218,168797668150216573936684183444274720972806),(1219,2398355985748246061078),(1227,139648580722783),(1230,131948912369735),(1235,9445881521095975510191),(1242,9445881522744773197999),(1245,314470925933343356385992605713),(1254,1000352269977598010409483698231),(1256,139101174472878),(1259,9445881505701738938527),(1262,11437260579666835742739),(1263,1148557006153785504),(1264,194070715285591),(1265,1000352269977598010409215254557),(1270,111225861386506744800010320),(1272,423386197486936071),(1273,9445881522747390484639),(1274,435580207154399965940830382033066300727325),(1275,8781650078267037679670),(1277,15089733919008555704326),(1278,59848063818106017361830023),(1287,1860020734723022870),(1288,31435023095307714735292424),(1291,1153061709319487599),(1296,119688342092277903713206338),(1297,86871553253510),(1298,140204712902846),(1299,15237582597774652137494),(1301,77380661420845722727334094),(1308,53198639737299335484866695),(1310,2150098845719558013830939430526982),(1311,130307430326404),(1313,1134986279256858705),(1316,1010265461440143036158426333250),(1322,1860056472676524094),(1330,16980517093),(1331,38387564200851427920691238),(1334,4169428084752130498582),(1337,115457101755155197662339103),(1341,239480747976776573400703100599740999241584087641825302),(1344,17114734821),(1347,1153060609606557853),(1350,28412966809695372986990612),(1352,17114661057),(1353,1612420065218322502),(1355,3800421123139752345620),(1358,17181745321),(1360,2097257),(1367,1002816059838561783899660427287),(1368,13577312605488242237457),(1369,1135039063399170237),(1372,15237402452140289875993),(1374,792726454291046533),(1375,72544035543912610829885504),(1382,29319661219442341544402964),(1383,119687567288493311217205314),(1385,1148555359906439358),(1386,31133049881308641494245398),(1389,1540282755446136851),(1393,886420382019098321365909422143),(1394,874017103607209583076580728841),(1395,869283249305419806),(1397,9408979020254427988142),(1399,9445881521098123124919),(1407,9445872482560505159849),(1409,14905446628856040955950),(1411,53199193144132843315757192),(1412,9445881522749269598391),(1415,1026900988382969981),(1420,9445872482560639369389),(1422,1585335795895246877),(1424,2576128492272046993798201755557932),(1425,824246153117728864),(1426,824254950418931862),(1428,188579062997086),(1434,495453140528382039),(1442,1157551556527964224),(1443,125357211492416),(1446,1148555358832697503),(1447,34155991642163367691583505),(1457,824253301151490198),(1461,9297983259302731743356),(1468,10330568525233336295444),(1469,1153060609606402205),(1471,1153061709319626942),(1472,1080995317645164711),(1474,869295345343234214),(1476,819707914578239511),(1479,1153060609606852813),(1491,17114833001),(1492,15089945617330784911409),(1494,124807321936022),(1499,572010485164728342),(1506,26296534923593984560586777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722557 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x720c9c4df0039 0x3d42a441b58332 0x46408988fb00ba 0x1d6a128c5fb0d06) (w 0x2e3c14542558e96 0x16cc2ba8b7f0f92 0x1f4c20e80fa84af 0x14643ee87d7099a)) (q (w 0x119c00185750b56 0x3ee2d98255144a 0x3ea12fc3c30909 0x2a7412f426385fe) (w 0x16cc5128b7f003a 0xc64216425f84aa 0x1ba40b482a904c6 0x15d412f8b090f1a))) (q (q (w 0x9bc07d425f8b66 0x97e2d9857504be 0x277c216835501f5 0x97e00e825f0f46) (w 0x98e42684f31271 0x16ac512851908ce 0xce4171833a84cb 0x3ec0d681e90652)) (q (w 0x16cc12f817f153a 0x3ee00e82550aea 0xba40d2801b0f45 0x19742ca860f0582) (w 0x24b41c9820d09e6 0x1a6439f84ad0a8e 0x11ac23986470d16 0x1ef435c86b30d6a)))) (q (q (q (w 0x1f643e9841d0b36 0x1f8428d86e90f6a 0x1f5c12a87dd01f6 0x1f5426382ff0006) (w 0x7a600e8573153a 0xa640d481c703cd 0x1e8a0e3c5730146 0x146c16082e9000a)) (q (w 0x1f840f481c70f1a 0x1f7400187d701f6 0x79e374801d04aa 0x165427982ab0b35) (w 0x107407d87e10a36 0xc3eb84cd0fa6 0x8360f382550fba 0xc2c3d18aff06c9))) (q (q (w 0x71c3c681e7041a 0x7407d87e103d2 0x2ec0158020838f 0xc2c188878d0e46) (w 0x40451141e785fe 0x40608380bb0976 0x183430a844f120d 0x53410b83f3034a)) (q (w 0xa7449680e70296 0xfc30486990d06 0x1ae435a86b7033a 0x265c539862b14ce) (w 0x1324080832d0e46 0xac0b187d5009a 0x1e340cc80a3024a 0x1f7428d87b50fb2))))) (q (q (q (q (w 0x1f840f380030fae 0x146c1a0828e8057 0x79c00187d70fba 0x1f4c01582a70fc2) (w 0x1ba412a801d01f6 0xfe0e385c10f46 0x1e0c39f82610d8d 0x12ea0a5c6470d16)) (q (w 0xe2c55e89fd0362 0x1cfc11886c7033a 0x1a2c3108783095a 0x146c35c86b30c8e) (w 0x146c2cd87dd0992 0x3fe27080fe82c7 0x1f5c37481e702c5 0x52a0b1c7dd0006))) (q (q (w 0x5c35c86b30356 0x77404880871076 0x1f540b1819b00b2 0xfc073816901fe) (w 0x1f5c0f3802b050a 0x9543ee86e90006 0x1e8c00e80fb0fc2 0x5e0e387d30b82)) (q (w 0x6e18588b10035 0x10c054807b0141 0x8a44dd81050d8e 0x5e405e82ff0d5e) (w 0x842b48299132e 0x6c3c681a902be 0x1f5c06d80b1092a 0x1ba43d187e10006)))) (q (q (q (w 0x1e32015c2c10fa6 0x146c0a28005800a 0xfe37480030fae 0x288a015c0910055) (w 0x57c11e832d0086 0x1ee05a81a90202 0x1ba4001801b0fad 0x17043d180170582)) (q (w 0x1f7407d87e1038e 0x8c11e401b84aa 0x6c3c681a900f6 0x3a4015803f016a) (w 0xb042c3811b02ba 0x71c2e087a3002e 0x1f8400e82550fba 0x23ec100401781f6))) (q (q (w 0x204400dc6450d0e 0x44c2f985fb0bfa 0x3341548b6301ce 0x76427080248057) (w 0x17ec2fe801a807f 0xfc02b88790232 0x13c4363802b049e 0x1f5c3da87d9083a)) (q (w 0x1cd439182a90006 0x7fc37480cd0582 0x1f5c3da87d90056 0x1cd439186e90006) (w 0x146c37480050582 0xb0400187d70fba 0x1ed43ec8102800b 0x9543ee80030fae)))))) (q (q (q (q (q (w 0x1ba400b80fb0fc2 0x1b1c02f8a108037 0x37c21e815906f2 0x39c01084cd083a) (w 0x6a41998b250bd6 0x1c24476801b0f1a 0xaa439a8723000a 0x1f7437480030fae)) (q (w 0x3ec3f0801d04aa 0x92002c2c1002e 0x5c00e85c1153a 0x1f4c00287a30037) (w 0xae28680be800b 0x63c2fc82490949 0x39c0108113070e 0xfe27086e916c6))) (q (q (w 0x1c8c4cb831103d5 0x314321407b8fc2 0xaa45b1803f0042 0x40c3c6841d099a) (w 0x1ec00b87d90f6a 0x1f8428d801b0f46 0x1f7407d80030fae 0x7427086e904aa)) (q (w 0x7400284e10056 0x163e98017004a 0x7200bc0910039 0x13400e401b83b2) (w 0x96270801c8043 0x142015c0db0039 0x1074047403f810e 0x1ee0e7801c809b)))) (q (q (q (w 0xd92043c56103b9 0x23e18f81ef134e 0x72048c3f10039 0x4ac00e40a189de) (w 0x16ec35083f68163 0x16341af8592816b 0x2fe0ea801c817b 0x114a05dc32d0175)) (q (w 0x7206dc29f043a 0x8409240e9835e 0x1cc4335872481f7 0x1c8c001817f0e52) (w 0x90439640ff8e5e 0x12ea07fc72f01fe 0x138c00e41038326 0x7e43a584ba8257))) (q (q (w 0x52e33a86630976 0x2baa0acc0031689 0x28c5c241638006 0x666153829082f3) (w 0x54a0cdc4cb1669 0x34400f415382de 0x20e0b78082803f 0x720d2c24d0039)) (q (w 0x61c00e41af849e 0x73e12d801c830f 0x720eac25d0039 0x90c00e41d9848a) (w 0x7260e4801c83cf 0x72031c0630039 0x6a400e406180c2 0x6ae0d5801c8353))))) (q (q (q (q (w 0x720c7c18f0039 0x75c00e41d183a2 0x75e01584a2803b 0xddc0eb856d0295) (w 0x52c587810306e2 0x52e09585728207 0x1c34393809b0d95 0x6bc03180aa8137)) (q (w 0x3a408141d780e2 0x7ae00186ee83d3 0x29a01dc03b00f9 0x1c9203ec0ab0082) (w 0xbc400e40398072 0x7ba053c29f053a 0x9a414f81f98352 0x7a2100c759065e))) (q (q (w 0x836435886904d6 0x146c3448ae314a9 0x8760158144842f 0x4ac1a680dd0fdd) (w 0x2c8c05d42298dd6 0x40a05dc0170042 0x2c8c14e80e900ee 0x1c9405d81450146)) (q (w 0xaa4153878f0452 0x2ec0a2808d0dd6 0xa9c3c782290e4a 0x1292114c6eb0552) (w 0x40419782050876 0x6d42b985c70346 0x1f8c012821d0056 0xd142c182290ad6)))) (q (q (q (w 0x1bac15482a70f1e 0x4940af815c840b 0x5120afc0bb1646 0x1c9405d815f011a) (w 0x1fac05dc7e908fa 0x1fb40bf87ef0482 0x1e3c00187e5040a 0x57e37582a9054e)) (q (w 0x1f940bf80bb0fdd 0x2ee12087eb0006 0x81610b863d03b5 0x16cc114c6e70401) (w 0x3b42ea82050fde 0x1c2c56a80e701ee 0x1bac3f387b901be 0x9043f584cd02be))) (q (q (w 0x2ec00187e5071e 0x9431c40198032 0x642b787e3031e 0x8940d340198176) (w 0x2abc102418f82de 0x1b240c7870b15aa 0x85c2f986971562 0x119c23e87251646)) (q (w 0x1f9c3dc851b0fd2 0xe3c266815f0dd6 0x896591820c831f 0x9411282e303ed) (w 0x90445585750b66 0x18451c42258032 0x90e0d78073047b 0x5bc3fa81670206))))))) (q (q (q (q (q (q (w 0x2b407b897882cf 0x1c2c0358ad5040a 0x1b2410b85f302ce 0x3143928b4f1646) (w 0x1fa40c7846708fa 0x2ec00c82250fde 0x9043f584cd071e 0x57c37587e70f72)) (q (w 0x74200cc0030fca 0x13fa035c2990d5e 0x2240b640ad8ee6 0x7bc010801a8177) (w 0x40a0c7c1ab008a 0x3e0078013002a 0x742009c02300c9 0x6242504015831e))) (q (q (w 0x61c0f440238a1a 0x46c07d40a7814e 0x46e17f884481f7 0xa2a0c7cba90779) (w 0x1f405480750102 0x1f6042800e80eb 0x20614b86af00f5 0x8dc10483df0851)) (q (w 0x2aa0f4c0730156 0x2ae0b78073035e 0x20e23f81230105 0xff419881af1041) (w 0x28ac2d685a9010a 0x18403184ba810b 0x81602b807a8247 0x2a2075c0eb0a09)))) (q (q (q (w 0x1f60b7842700fa 0x109c03e8425001d 0x6a44e8407d83aa 0x7c413481f88153) (w 0x7ca0f8c29b053e 0x1f20f9c6470bbe 0x148c3de407d82de 0x69a0fcc473081e)) (q (w 0x1334377420981b2 0x3c60788818842f 0x25e42f180b300d9 0x18140f981db0226) (w 0x16c02e86470bfa 0x13c424788790d0e 0x107415482cb019a 0xa8c119896680db))) (q (q (w 0xaa407841f38596 0xbfc0f8830481e3 0x7bc134829a83e3 0xb40f44225865a) (w 0x8f408f81230206 0x7940b781a70286 0x47e03981af05ee 0xa7c01181a90449)) (q (w 0x1840814023975a 0x7a620f833c8287 0x86a119c1e7160d 0x2e042d542458b82) (w 0x92614d829f0ac2 0x3d627f80f5022d 0x2a614f80a906c9 0x83c15780b30c59))))) (q (q (q (q (w 0x4cc1a880930232 0xb2c066834b008e 0x123447d8b208167 0x191434380470696) (w 0x17d42fd85fd0c52 0x21441b340478596 0x7260e4829e8267 0x245c0b881a50265)) (q (w 0x177c30280b28267 0x5c62dd821a8167 0x16da107c2311275 0x133c3f8424d8006) (w 0x81c00d424f899a 0xf5c2cf420783a2 0x1a3c34486550d2e 0x209c0564255882e))) (q (q (w 0x20e446f8acf0be6 0xe3c15280f90bc2 0x278430b40ad819a 0x17427f880d159e) (w 0x2b5423080ed117a 0xe3c20e82a9019a 0x96e154855680bb 0x46427f89e10379)) (q (w 0x334154846f039a 0x65208ccad501da 0x17cc1f783d1104e 0x3cc5668b79176e) (w 0x27ec0ef8a48832b 0xfbc1cb88270d0e 0x45c41185f30bfa 0x7d41ad889e839b)))) (q (q (q (w 0x7d417541df86c2 0x7ba099c9170266 0x7d44e8425d834a 0x7ca12fc36706d2) (w 0x11bc033426188de 0x92e199824a84cf 0x8dc01883850851 0x6bc0eb8071030e)) (q (w 0x47422e81348063 0x7c305827302fa 0x175430c80d10ade 0x180418383010472) (w 0xd2c1a88adb007a 0x177c3028827139a 0x1a1c33e867b0c8e 0xa8c165841d091e))) (q (q (w 0xf62318870803f 0x204c401866b102d 0x15b4038c0030fbe 0x2e2402f821481a3) (w 0x1fac3f287d3023b 0x4d600180d10dd6 0x1e20bec17b048a 0x2dc2c483e90052)) (q (w 0x4240b64029886e 0xa421e84310182 0xd9416e89d10356 0xefc176804b10a2) (w 0x224113840a8053 0x1bf40dd83a3038a 0x12540148707001e 0xa62e083c30006)))))) (q (q (q (q (q (w 0xb417f8b1901c1 0x1e4a016c6fd0b3a 0x12e00181eb01f2 0x110c02589ed1339) (w 0xb42c684f30882 0x1a0441388470d32 0x1a4237848f0cf6 0x142e0802900f6)) (q (w 0x2ea014c4c7009a 0x49c08481c50372 0xe242bc800d0016 0x1e4a005c707001e) (w 0x3600181eb093e 0x1a1c33d85fd0b86 0x2b2016c46f091e 0x27dc37c8805101e))) (q (q (w 0xefc1e7808b005a 0x160c1b680030016 0x382005c5c1000a 0x1ec017838905da) (w 0xf0c26380290016 0x2e02681df0b82 0x1c4c387866b0e2d 0x170400585728053)) (q (w 0x2e00180050052 0x24e2009c1bb0025 0x34379899d0a36 0x1a1c33d85fd104e) (w 0xb6002846f091e 0x201440780ad0f39 0xf3c279802d0df2 0xc37e87070b1a)))) (q (q (q (w 0x5b2016c00506da 0x10c020885108ae 0x19417680bd0022 0x460138389147e) (w 0x4c0088aa10059 0xc02680290016 0x1f92005c5c1000a 0x4637587eb023a)) (q (w 0x4e37a849f0f31 0x10ac0bb817d0015 0x4d400280030022 0x19ac009400b82f6) (w 0x123c34385fd001a 0x19ac364401388de 0x1b1c36886cd0daa 0x15841df8706804f))) (q (q (w 0x6a411782990116 0xd9405489d102a2 0x2a2016c32303be 0x86c016402f8392) (w 0xb606885c10006 0x193c14f86890961 0x133425783b501ce 0x17c210851b071e)) (q (w 0x1fac3f787e50fa6 0x2c191802d0dd6 0xc013817b02ee 0x17c06688788017) (w 0x13400986f91196 0x4d400280110052 0x2c2338003004e 0x170401785728023))))) (q (q (q (q (w 0x1f943f487d28027 0x4c06887eb0fde 0x119c0aa81570022 0xc0bb817b0016) (w 0x1ca406682348017 0x4600181eb0f26 0x19ac3cc85f10e59 0x29b2008c011047e)) (q (w 0x201440a873111ce 0xc01480110df2 0x1e3c2f887248023 0x4437587ef0e16) (w 0xe43c74011800a 0x1bac3f587ef0fca 0xc0b9801101a2 0x4643c940118016))) (q (q (w 0x11bc1b681f30f2a 0x4c13086e08027 0x3e456a4013957e 0x1be440287b30f3a) (w 0x1e3a009c0290026 0x1e943f2802d8456 0x1400986eb0fde 0x34404c40138006)) (q (w 0x11d2008c0110026 0x1074017c0f3116a 0xe600188010e52 0x6f402d860f0899) (w 0x17f4346867b0222 0x3cc339866f104e 0x1f1c403872d104a 0x33401c866b071e)))) (q (q (q (w 0x1bba02dc2850083 0xc02d8065847e 0x1cc4079816480b7 0x1be4402881500f3) (w 0x265c2b984c700b6 0x1400181730b82 0x24144bc81f080b7 0x20040368461008e)) (q (w 0xb2c00187c10ffa 0x201c08c40478552 0x39c023866b0f8e 0x11bc12d80f701da) (w 0xc55f804780ca 0x191c2fe80b280cb 0x17602e84910d0e 0xaa420e806d899a))) (q (q (w 0x1f3c40788150f66 0x16c03286f9100a 0x4400580030052 0x643d2405b800a) (w 0x11f4392817300cb 0x1fac3f787e50fd2 0x2c001800500b6 0x264068800b8022)) (q (w 0xc023400b8016 0x11e191825e8023 0x443d485c10072 0x1a1c2fe849f0f26) (w 0x19ac20e819f091e 0x46002846f0006 0x10201cc2a5043d 0x1e642b984c7008e)))))))) (q (q (q (q (q (q (q (w 0x4643d785c10072 0x201c37a899d019a 0xc00888010f8e 0xa4005800508de) (w 0x97a008c003000a 0x170407c805305fe 0x33400580130f3a 0xc00880290df2)) (q (w 0x265c03c4013800a 0x11e2e080468083 0x11c3d982a900b9 0x107426680130082) (w 0x20143e7880f102a 0xc01480110df2 0x127a008c0050016 0x11c03240138e9e))) (q (q (w 0x1c941c780130f1e 0x1bac3f587e908fa 0x143f780030fca 0x2e00580110e16) (w 0x2e005809901a2 0xfda008cabf0f65 0x17f417f86870f12 0x12c00680cd00a6)) (q (w 0x1b62006c575033e 0x119c2388b4d0026 0x341c785030aea 0xb0c281400d883a) (w 0x15d4001800d0f26 0x95c394400d883a 0x14c0f187f105fe 0x1ea4066856f01f2)))) (q (q (q (w 0x11e0068003033e 0x3e4378801f0dc5 0x7dc233816501fa 0x7e006836d008e) (w 0x1e4c3c3813f00d9 0x3400f87950dc2 0x361b68003083a 0xbfc23383f70f5d)) (q (w 0x3e4029803915aa 0x1bd44ce8799019a 0x14001800d1002 0x131c131400d8aea) (w 0x1cdc23385730a32 0x7e2ba85b315de 0x1ca401cc3370319 0x1ea406682a9159a))) (q (q (w 0x16cc0028003033e 0x11c44f98380808f 0x7da025c28508ce 0x11c281805388ce) (w 0x34002841d003e 0x10c052401f8016 0x4140a488e502ee 0x2134073815512d6)) (q (w 0x924116822104d6 0x12c0b187b7136a 0x2bbc19283e70e6e 0x16cc0028003068a) (w 0xe439640478aea 0x11c3d78ad501e6 0x7c40086f5133a 0x2c2d98003001a))))) (q (q (q (q (w 0x14c0b2400d800a 0x1bec0238038803f 0x7c07c80f30e06 0xe3c36b87130b66) (w 0x3400280030e1e 0x8443f2400d8016 0x5c438340398006 0x1edc12481550512)) (q (w 0xc577832507ce 0x643d285750b66 0x1bac38580390f1e 0x360058005001a) (w 0xe3c0098171029d 0x1ec2009c0030b6e 0x230c2b680f915aa 0x2c00185b70026))) (q (q (w 0x34317800d0502 0x5cc3cf89728027 0x10e405a872f01ce 0x1f2c46d846708e2) (w 0x15b4192838f050a 0xe606684cd083a 0x10743e5880b00b9 0x225c2b682a9099a)) (q (w 0xe612688c30072 0x118c46c8ae5000d 0x2c01c8138800f 0x2e00682810026) (w 0x34005856d0e29 0x2c00680988017 0x3600282808017 0x1ca2002c0050fbd)))) (q (q (q (w 0x2014099846f005e 0x1ea420e88a50b82 0xc3f2880303d6 0x11f45734013800a) (w 0x213c177836b0fd2 0xbe002866b0fda 0x1be442b81330081 0x4c002802f0fde)) (q (w 0xbc00887a4805f 0x1cba008c0050006 0x4cc3f686f70306 0x1e1a017c855114a) (w 0x7c07380f90402 0x1e943d886e70dc6 0x4c0088855005e 0x2392008c0050016))) (q (q (w 0x124396804d01e6 0x11bc2e082ef0266 0x2a1c4528579102a 0x1bd4409838f0b82) (w 0x4440087eb0f5e 0x46002800b0006 0x76c42c897b0ba9 0x19ec32385fd104e)) (q (w 0x11bc4f8848f0d0e 0x24e2009c41d0552 0xbfc4ba8519174e 0x123c34386470696) (w 0x2134160846709e6 0x20142d9842d03ee 0x1ff43e0841d0026 0x200c37782a90006)))))) (q (q (q (q (q (w 0xb2009c0030fca 0xb6009866b0032 0x79c0d380c5152d 0x9c03d80f90552) (w 0x674034805700be 0x43400f88df0e62 0xaa400180f9013a 0x4c266838f005a)) (q (w 0x107400580050022 0xce450b8938805f 0x2dec23384f302d2 0x16cc0fb884d003e) (w 0x1074017879d0aea 0x2c0168013099a 0x822017c011000a 0x2fc01381a901d2))) (q (q (w 0x46a013c05700be 0x195c2ea80230c8e 0x33c06480e701ee 0x9c45e88df076a) (w 0x1a42b787fb004a 0xc02087cf101e 0xe3c017802d0552 0x140088013099a)) (q (w 0x802013c41d0016 0x16cc373801f01ce 0x440028013004e 0x2a4c4ba4027805e) (w 0x1c9433783310d1a 0x119c07c8bc5088e 0x7dc373878f0582 0xe3c26685b3085a)))) (q (q (q (w 0xb401387ef0032 0x9e00280110026 0x8cc2d7825900e9 0x275c198815303ce) (w 0xb60b7894101c6 0x3c06c83dd0879 0x2ac0d78237047a 0x157c2be802d00e6)) (q (w 0x3e0b78941010a 0x8cc03a8259045d 0xcc414981ef03ce 0x5bc121807f02de) (w 0x38c04b8292805b 0x2fc00e81ff0302 0xb041ca857105fe 0x3c01680d902a6))) (q (q (w 0x17c4a086d302de 0x1cbc0ce846700ae 0x274086816511be 0xaa4001879b01f2) (w 0x1074266838f068a 0x44009866b102e 0x9c3f6800b000a 0xbe5b58166801f)) (q (w 0x37c03780310301 0x17c369816f005e 0x237c397846700ae 0xd141548a6d02ca) (w 0x4400984cd071e 0x1fb420e800b000a 0x1de2017c00f004e 0x37c2b3843d070e))))) (q (q (q (q (w 0x3cc397820d10d6 0x205c007802f01ce 0x1400880130cd6 0x3e01387ed0016) (w 0x9e23381f70df1 0x9c017c41d0a05 0x1bac00280130cd6 0x3c37b8011001e)) (q (w 0x14640cd87f6801f 0x1cb417f897504ae 0xb0423380f1072a 0x205449f842d03ee) (w 0x204c00188010efe 0x1a34306844c8027 0x27c41d6866f0b9a 0x2a3441188e5088e))) (q (q (w 0x9e15487c708de 0x6a43d085eb04a5 0x2dec233813107c6 0x7dc42686e70436) (w 0x9c40a893f0aea 0x1e6415480031002 0xafa013c8130026 0xccc0c4895d0aba)) (q (w 0x8e0128023065a 0x47c112832d01b5 0x236c026812302de 0x8a2018c59708de) (w 0x132c0188815127e 0x1cb43fa80230fee 0x267401380e701e6 0x1e643e380031002)))) (q (q (q (w 0x1fac409800b0026 0x1bd400780050022 0x17c46f400b801e 0x4608a83b4801f) (w 0x52c005c56d0015 0x16fc2e287b08027 0x8e2b6800b0026 0x6c12580a70449)) (q (w 0x18c0a1402783aa 0x1f43694027804e 0x1fb2018c05700be 0x16fc2b6879b0e32) (w 0x34011800b0026 0x2c009853f0bba 0x5bc3fa80268073 0x65407386d30e5e))) (q (q (w 0x1f2c4058a8d03d2 0xf42013c71508de 0x27c47280310896 0x1f2c405838d039a) (w 0xc638a838f08de 0x78410988d11035 0x18f433d8b03069e 0x7c42e181f900ce)) (q (w 0x32406785d501ce 0x10623782a913e2 0x9c0208031036d 0x202c3e5838f0232) (w 0x4ac00187ed1006 0x16fc2dc80230552 0xe4006800b0026 0x14fc00985dd0ada))))))) (q (q (q (q (q (q (w 0x2c2df86f70016 0x942005c0130ada 0xa62006c28506da 0x7d412e40138352) (w 0x9e27f81bc8047 0x1140e1803f0205 0x73c0d181d10036 0x6e005802b0326)) (q (w 0xd0a018c1ab0409 0x20e404985fb08c2 0x3a40e1403981f2 0x28c0da821d00d6) (w 0xfe00580250056 0x1060ce8057017d 0xe3c022c10d11be 0x2a04409841d099a))) (q (q (w 0xc401877f102e 0x3e4012802b0fda 0x5c403840478016 0x1e6c02387b10036) (w 0x1fb437b8005007e 0x1be4532823e808f 0x1bbc01288ab0dd6 0x11c024c0050006)) (q (w 0x574111806a8097 0x28c0da821d0202 0x13600580250056 0x209c411867b004d) (w 0x201c3cc844901f2 0x31c1b687e9071e 0x1264400402788de 0x11bc01480270f26)))) (q (q (q (w 0xba40e040278b2e 0x1f943c7822b0f4a 0x42c0d1804d004e 0xc015802514ca) (w 0x2c02380050096 0x133420e80448053 0xac01288ab102a 0x2c1c78a6501f2)) (q (w 0x22ac026879c808b 0x14e00580250346 0x12c0148a65008a 0x86a022c005008e) (w 0x1143f7804b8b66 0x2012022c0470052 0x11c01480450096 0x6c3d840298006))) (q (q (w 0x1e6c33582a71026 0x1bdc014803f000a 0x6e00188030fda 0x5c43cd82a70f61) (w 0x205c37b8029007e 0xfe024801b8036 0x1e62022cabf0f49 0xa9c0af87930cd6)) (q (w 0x14a023c003008a 0x254402387b3054e 0x1445581a3009a 0x6c014802514ca) (w 0xb5200dc00b007e 0x2c00040298016 0xfe4368b1c8003 0x74405f86af048d))))) (q (q (q (q (w 0x155400a404781d2 0x14410d84a101a6 0x13fc36d80c502c2 0x1a0c4ee812f1442) (w 0xd2c31e86451056 0x2443f0830b12e2 0x68c081801b0fb2 0x2c0158001004a)) (q (w 0xe0c55984a08093 0x6c2c181d302c2 0x8c4103404b8016 0x1c24026c5b50c62) (w 0x1f7420e804b0322 0x940e082c10092 0xc00d85830056 0x1f4c3c6834506da))) (q (q (w 0x52024c00b0dd2 0x52029c35d00aa 0x15602a82ad03ea 0x1e8c0d181030382) (w 0x2c01580250002 0x99a024c04900b7 0xac0e082c10616 0x1bac00186ef004a)) (q (w 0x13436b405d8016 0x1bd4025841d0322 0x1bac02e86f90122 0xc00d85830dc2) (w 0x9401581c10092 0x23a2026c00b068a 0x76400a405d81f2 0x56005814101aa)))) (q (q (q (w 0x8c40ea89370c61 0x5438b85b5040e 0x6c2c180910fde 0x40c1a281c10006) (w 0x940d1802b0002 0x191448a40638016 0x44c2da85fb040e 0x18c02580c50322)) (q (w 0x6c2c180f900ba 0x13416080490006 0x941a2802b0382 0x54381405d8016) (w 0x19ac2378799007a 0x1c3814065871e 0x1e640c884cd083a 0x19403180078096))) (q (q (w 0x1743c9878f071e 0x7040d18103009a 0x6c01580250002 0x2c001804906da) (w 0x17617086e2809b 0x19ac37c4063809a 0x1bd40f586e302e2 0x134024806300cf)) (q (w 0x13dc336870480c7 0x40c0e0846f002a 0x24400081a30f66 0x13400d802b05c2) (w 0x1374024806301f2 0x5c440a406b8016 0x104008406d8f5e 0x1b4266841d021a)))))) (q (q (q (q (q (w 0x134001838f004e 0x314024806301f2 0x1ac0e0804b0322 0x46005802b004a) (w 0x86c008802702b1 0x940e0804b0322 0x18c02680030056 0x46005806b0092)) (q (w 0x68c08180550f49 0xac01280010382 0x13400880418016 0x4417087868023) (w 0x5c43ce4055809a 0x12402a87990cd6 0x443c380030f26 0x46008878f009a))) (q (q (w 0x6d400080470205 0x2c05181bf0056 0x460088047804a 0x4437482a70f19) (w 0xf400a86d68093 0xe3c335846f0dea 0x81c279820e809b 0x1b5c2da84a508c6)) (q (w 0x64421d8217083a 0x1be4048804b0dea 0xd142c186ef009a 0x40c02480030036) (w 0xac0e081a30002 0x1a026c00b004a 0x1941c7879d0122 0x40c02682a70f26)))) (q (q (q (w 0x9400081c10346 0x6c1b680110056 0x1e00580030092 0x174033404d80b6) (w 0x27a02ac04d000e 0x16e07c846f08c6 0x1ea43d98705071e 0xb8454080150f0e)) (q (w 0x15400380030036 0x408181c1009a 0x2c01281a30056 0x267402d8712802b) (w 0x6c3cc880100da 0x13402a80070006 0x70400a804b0322 0x16e005802b004a))) (q (q (w 0xfa029c00b00a5 0x1ea4382805d81f2 0x86c02d80530f0e 0x40c00a804b0322) (w 0x9400081c10346 0xc003801b0056 0x1e005804d00aa 0x1c008815f0091)) (q (w 0x1e02380070082 0x2c36981750e5d 0x56005804e8023 0x77200dc00b00a1) (w 0x2c02c40258016 0x10600581908057 0x232023c00b00ed 0x2c05140498016))))) (q (q (q (q (w 0x13600580d28097 0xba2027c00b01c9 0x2c09240518016 0x156005814480a7) (w 0x51a02cc00b0559 0x2c0ae405b8016 0x196005813680c7 0x22033c00b0171)) (q (w 0x2c0b540098016 0x1b6005810680d7 0x62a037c00b0309 0x2c0cb40738016) (w 0x1de005885c80eb 0x6b203cc00b02fd 0x2c085407d8016 0x21600581b080ff))) (q (q (w 0x5e2044c00b0365 0x2c057408b8016 0x25e00580d6811b 0x3fa04cc00b0395) (w 0x2c0e3409f8016 0x21e00580868147 0x8200bc00b002d 0x2c07d40218016)) (q (w 0x29e00580b0814b 0x92005c00b0105 0x17cc0754083811a 0x3d42a440a98c7a) (w 0x1a0c00688fb0196 0x11c0248102801b 0x12400b801a808f 0x17dc4ee800c8157)))) (q (q (q (w 0x18f432086451056 0x694010807a801b 0x2be00b802a815b 0x2ba058c021040d) (w 0x40a024c1030092 0x10404140af802e 0x12604280488107 0x1c3ea856b0009)) (q (w 0xa740748046810b 0x3a403180488167 0x90437a40b58352 0x1dfc40140b78dee) (w 0x3406140b98f62 0xa9c513870f0ffa 0x1d343bf823b0616 0x3e4142836d0006))) (q (q (w 0x1eba006c07f010a 0x2e400688010efe 0x360018085016e 0x1ac19980dd013d) (w 0x18400e40b98096 0x2e402d804701d2 0x214c46d8a4303aa 0x1f2c401804b0996)) (q (w 0x11bc3d887f90f36 0x904003812b0006 0xec0a6401d810a 0x19cc1de86090bce) (w 0x25420f84150432 0x1cb4433810f088e 0xcb407388db03f2 0xa6414e84cb05fe))))))))) (q (q (q (q (q (q (w 0x2d40528713133a 0x204c3cc807f0096 0x1f1c40387f71002 0x2dc001846f003a) (w 0x360038085001a 0x760068007118d 0x21400e8719168d 0xa6200ec007001a)) (q (w 0x39c0d484471652 0x12c03a838f00d6 0x1042cb87f10f22 0xc237856b000e) (w 0x1c341c7803c8077 0xec2b580070fe2 0x34042800308de 0x4ac4a8400d803a))) (q (q (w 0x17440f280b0803b 0x1f6c28c81cf0256 0x7ac0018285003a 0x214a00ec0070b8a) (w 0x74370804b0242 0x11bc0f586f50dda 0x2843fb401d800e 0xa1c420403b800e)) (q (w 0x20044ce88670892 0x284409807f004e 0xa14001846f0076 0x34042801d01f2) (w 0x9e003813a803b 0x76006801d0142 0xee05a80a50115 0x214c02980210635)))) (q (q (q (w 0x1e64400804b014e 0xc23780a10fee 0x214006801d000e 0x16f410188ba801b) (w 0xc2c006808508de 0xc33587f0803b 0x19ac042403d800e 0x16e00186ef001a)) (q (w 0x21402d801d0089 0x76001800d0a7e 0x16e001866b0ddd 0x11600180450109) (w 0x10741968877013d 0x12c05a80a50532 0x11433580030f26 0x7429f859700e2))) (q (q (w 0x11a00ec085001a 0x15ac01e404580da 0x34042801d007b 0x16e2c0805a803b) (w 0x19ac401803b0f25 0x34042800300b6 0x34042803d003a 0x68451e81fc801b)) (q (w 0x4344c388650be6 0x3e41c784cb141e 0x1bac3f1830b003b 0xc3f287e70f72) (w 0x1cc01dc15f0e16 0x343f680850b7e 0x643c7403d800e 0x1fb4042803d0033))))) (q (q (q (q (w 0x2843d2403d801a 0xf600687eb007a 0x2143f6807f0075 0x1fb400c8007001a) (w 0x175a00cc00d010a 0x23d41de83b30ee6 0x1a3c12a80330caa 0xe3c024847b08ee)) (q (w 0x1e9402887e9061e 0xf428d84c90032 0x1f8c3f680030fca 0x1f9c3dc80850dd6) (w 0x1d200cc007001a 0x62019c04b0166 0x1c00687e30ad6 0x660538048801b))) (q (q (w 0x14641bc80370879 0x1a2446a84ab0b3e 0x107431e8641104e 0x18f40964037871e) (w 0xc2424186a30736 0x1d0c3dd80088077 0xec351839b0be6 0xe2004c0f908e2)) (q (w 0x278c4fa87470832 0x40c032895e8077 0x12c19a8012807b 0xf6023803c8027) (w 0xcbc010808100a5 0x3a414e82990086 0x12c055806b007a 0x3f443040138026)))) (q (q (q (w 0xd40cc403d883a 0x11c400486a30be6 0x3e455c80ee8013 0x18d42fe8a7a806b) (w 0x12607c86870c8e 0x2334029c8291309 0x18740c789f5059e 0x12424786170826)) (q (w 0x25401a83070602 0xe201ac46101f2 0x121c23689f500a6 0x3e404a8461006a) (w 0x40c0218080806b 0x60258001002a 0x99201cc00d0df1 0x1f42d985750672))) (q (q (w 0x107401e86d90087 0x15d42d986eb0dd2 0x1bd400186ef0992 0x53c00386ed0122) (w 0xe600380390dc2 0x82c01a8049120d 0x203c01580630fc2 0x1fbc03f8717054e)) (q (w 0x1f8201ec00d102e 0xd40494049801a 0x12401ac2a701f2 0x205420e803d018a) (w 0x1fc3f787170482 0x1e7401c836d102e 0x1a42b5800d101e 0xf6003800d0ff6)))))) (q (q (q (q (q (w 0x44c08b86070b31 0xe3404a85f30c9e 0x28c4ce80f905ca 0x132c03f87eb0e26) (w 0x201c409893d054e 0xc3fb87991002 0x7ba024c00706da 0x1ec02681fb03ce)) (q (w 0x40a00dc01b0056 0x2c0b7802d012e 0xcc401b803b0e2a 0x1fe400d8021002e) (w 0x1cbc1c688651016 0xbc2348467013a 0x67446f805706da 0xe3c00786d3021a))) (q (q (w 0xc12782a71006 0x10743cd800501f2 0x1c01c80910092 0x10401a87148017) (w 0x202c002800b018a 0x12420e836d0f36 0x22002c0390122 0x7c3c98729054e)) (q (w 0x10c1b6800311ce 0x142ba85b30146 0x244024824f083a 0x1c0018039007a) (w 0xb9418380a8800b 0x3e41c78865003a 0x1f8c3f3870b02be 0x1fc3e9878f0fca)))) (q (q (q (w 0x12412780050fda 0x24401c836d0006 0x56c002c007007a 0xb4057400b800e) (w 0x26c36580570036 0x3c46f8467033a 0xe3c0178941021a 0x93c04887f10e4e)) (q (w 0x4a407c841d0006 0x15ac002400f800e 0x9c2b5800e802f 0xdb4004803d0122) (w 0xe400282a70016 0x1fc401f870c8013 0x140018017000e 0x22007c03901f2))) (q (q (w 0x9c005800f0082 0x12cc002803d0122 0x141368007000a 0x2443fb4005800e) (w 0x2600680070ff6 0x2ac02a80010089 0x1402580690066 0x12541a28013001a)) (q (w 0x600380050006 0x1584002c021011d 0x2e041808d0052 0x7a007c0890031) (w 0x1ec405186e301f2 0x1ebc00187a910ae 0x3400087b30122 0x1e943c387a70ad6))))) (q (q (q (q (w 0xdd2009c0070002 0x1ecc3d3801300f2 0x4e003800d0002 0x14400a856100dd) (w 0x4c0008857102e 0x1fec2b5800d00d2 0x4a00ac007001a 0x134005401780ce)) (q (w 0x2e00985bb0106 0xac043804d0009 0x1600985bb004a 0x131c1fb86e515a5) (w 0x193a00cc0131522 0x15ac409401b83da 0x540488009002e 0x1c3402e87f08013))) (q (q (w 0x1e443fc87e30faa 0x2c00b80030dda 0x1da005c007002a 0x600680010ad6) (w 0x4f418f819d0159 0x17c011801106ca 0x10dc4b9809900ae 0x16ec24a8005018a)) (q (w 0x200c1c78a91098e 0x4c3ef80f90006 0x24ba002c007002e 0x131c21e83790036) (w 0x157c1c780131522 0x13c0188972800f 0x2a4426380c5008e 0x1c009805903ea)))) (q (w 0x1402c83290032 0x1f7c401838f01f2 0x5c00980030f36 0x540058001083a) (w 0x2c16b800b0ad6 0x60048015002e 0x54000800f0025 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h20 h36 h44 h58 h64 h81 h92 h106 h108 h110 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u107 := (R u124 (R u108 (R u106 Z2252 106) 108) 124)
  have u112 := (R u124 (R u108 (R u106 Z2261 106) 108) 124)
  have u76 := (R u124 (R u108 (R u106 Z2265 106) 108) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722557 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4150,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1108 85),(R u101 Z1995 101),Z3447⟩,⟨Z333,(R Z1339 u122 122),Z2428,Z3761⟩,⟨Z550,Z1554,Z2773,Z3944⟩,⟨Z883,(R Z1737 u42 42),Z3155,Z4046⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1159 85),(R u36 Z2030 36),Z3546⟩,⟨Z400,(R Z1393 u123 123),(R Z2589 u122 122),Z3861⟩,⟨Z647,Z1584,Z2815,Z3966⟩,⟨Z954,(R Z1814 u100 100),Z3239,Z4066⟩⟩,⟨⟨(R u65 Z115 65),Z1213,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3616⟩,⟨(R u65 Z450 65),Z1500,(R Z2644 u123 123),Z3901⟩,⟨(R Z720 u110 110),Z1603,Z2863,(R Z3999 u112 112)⟩,⟨(R Z985 u81 81),(R u101 Z1890 101),(R u124 Z3303 124),Z4089⟩⟩,⟨⟨Z173,Z1232,Z2344,Z3668⟩,⟨(R u106 Z504 106),Z1533,(R u124 Z2688 124),(R Z3924 u76 76)⟩,⟨Z768,Z1652,(R u121 Z2941 121),(R Z4027 u20 20)⟩,⟨(R u21 Z1053 21),(R u101 Z1935 101),Z3341,(R Z4132 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4155,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1128,(R u101 Z2000 101),Z3467⟩,⟨Z346,Z1347,(R (R Z2456 u44 44) u64 64),Z3784⟩,⟨(R (R Z562 u76 76) u107 107),Z1559,Z2794,(R Z3951 u107 107)⟩,⟨Z922,(R Z1761 u100 100),Z3193,Z4051⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1169 85),(R (R Z2058 u100 100) u112 112),Z3564⟩,⟨Z404,Z1406,Z2613,Z3875⟩,⟨Z671,Z1588,Z2838,Z3974⟩,⟨Z967,(R u36 Z1831 36),(R Z3258 u123 123),Z4072⟩⟩,⟨⟨(R u65 Z125 65),Z1217,(R (R Z2196 u41 41) u59 59),Z3620⟩,⟨Z462,Z1511,Z2648,(R Z3909 u112 112)⟩,⟨(R Z746 u16 16),(R Z1628 u64 64),(R Z2883 u64 64),Z4006⟩,⟨Z1022,(R u101 Z1896 101),Z3317,Z4096⟩⟩,⟨⟨Z247,(R u121 Z1274 121),Z2383,Z3716⟩,⟨Z513,Z1539,(R u37 (R u21 Z2716 21) 37),(R (R Z3930 u76 76) u107 107)⟩,⟨Z774,(R Z1657 u92 92),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4032 u20 20)⟩,⟨(R u85 Z1066 85),(R Z1957 u110 110),Z3395,(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4161,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1132 21),(R u36 Z2017 36),Z3505⟩,⟨Z372,(R (R Z1365 u25 25) u59 59),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3792⟩,⟨(R (R Z587 u16 16) u44 44),Z1563,Z2799,Z3955⟩,⟨Z927,(R u36 Z1774 36),(R (R Z3207 u110 110) u122 122),Z4057⟩⟩,⟨⟨Z87,Z1182,(R u121 (R u106 Z2100 106) 121),Z3575⟩,⟨(R u1 Z411 1),(R u85 Z1475 85),(R Z2619 u59 59),Z3881⟩,⟨(R Z692 u16 16),Z1595,Z2849,Z3980⟩,⟨Z971,(R (R u36 Z1840 36) u44 44),(R Z3263 u123 123),Z4077⟩⟩,⟨⟨(R u65 Z129 65),Z1221,(R (R Z2299 u41 41) u61 61),Z3654⟩,⟨Z476,Z1515,Z2674,Z3914⟩,⟨Z755,(R (R Z1632 u16 16) u64 64),Z2889,(R Z4017 u20 20)⟩,⟨(R Z1037 u92 92),(R u37 Z1907 37),Z3322,Z4102⟩⟩,⟨⟨Z285,Z1288,Z2389,Z3722⟩,⟨Z518,Z1543,(R u101 (R u85 Z2746 85) 101),(R Z3934 u76 76)⟩,⟨Z806,(R u101 (R u65 Z1692 65) 101),(R u124 (R u108 Z3095 108) 124),Z4036⟩,⟨Z1076,(R u37 Z1962 37),Z3420,Z4141⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1142 21),Z2025,Z3521⟩,⟨Z391,(R (R Z1389 u92 92) u123 123),Z2580,Z3829⟩,⟨(R (R Z591 u16 16) u44 44),Z1574,Z2806,Z3961⟩,⟨(R Z933 u81 81),Z1791,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4061⟩⟩,⟨⟨(R u1 Z92 1),Z1197,(R u106 Z2152 106),Z3609⟩,⟨(R u65 Z441 65),(R u85 Z1487 85),Z2636,Z3886⟩,⟨Z705,Z1599,Z2853,Z3987⟩,⟨Z981,(R u37 Z1873 37),(R u124 Z3295 124),(R Z4085 u112 112)⟩⟩,⟨⟨Z146,Z1225,(R Z2325 u110 110),Z3661⟩,⟨(R u106 Z492 106),Z1527,Z2680,(R Z3919 u76 76)⟩,⟨Z761,Z1642,Z2908,(R Z4021 u20 20)⟩,⟨(R Z1041 u92 92),(R u37 Z1913 37),Z3328,(R Z4127 u107 107)⟩⟩,⟨⟨(R Z294 u69 69),Z1331,Z2395,Z3756⟩,⟨Z522,Z1547,Z2766,(R Z3939 u76 76)⟩,⟨(R (R Z826 u76 76) u112 112),Z1712,(R u121 Z3138 121),Z4042⟩,⟨(R u85 Z1103 85),(R u101 Z1985 101),Z3436,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4152,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1109 85),(R u101 Z1996 101),Z3452⟩,⟨Z334,(R (R Z1340 u92 92) u122 122),(R (R Z2429 u107 107) u112 112),Z3762⟩,⟨Z555,Z1556,Z2790,Z3945⟩,⟨(R Z906 u20 20),(R u106 Z1755 106),Z3158,Z4048⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1166 85),Z2031,Z3547⟩,⟨Z401,Z1395,(R Z2591 u122 122),Z3866⟩,⟨Z648,Z1585,Z2823,(R Z3971 u107 107)⟩,⟨Z956,(R (R Z1815 u100 100) u107 107),Z3246,(R Z4069 u107 107)⟩⟩,⟨⟨(R u65 Z116 65),Z1214,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3617⟩,⟨Z455,Z1501,(R Z2645 u123 123),Z3902⟩,⟨(R Z721 u110 110),Z1604,Z2869,Z4001⟩,⟨(R Z986 u81 81),(R u101 Z1891 101),Z3305,Z4090⟩⟩,⟨⟨Z179,(R u121 Z1265 121),Z2345,Z3670⟩,⟨(R u106 Z505 106),Z1536,(R u124 Z2691 124),(R Z3925 u76 76)⟩,⟨Z771,(R Z1653 u92 92),(R u121 Z2942 121),(R Z4028 u20 20)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1937 101),Z3378,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4158,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1129,Z2009,Z3491⟩,⟨(R Z349 u69 69),(R Z1362 u25 25),(R (R Z2457 u16 16) u44 44),Z3787⟩,⟨Z567,Z1560,Z2796,(R Z3952 u112 112)⟩,⟨Z923,Z1765,Z3199,Z4052⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1170 85),(R (R Z2062 u100 100) u112 112),Z3569⟩,⟨Z405,(R (R Z1416 u20 20) u60 60),(R (R Z2615 u49 49) u59 59),Z3877⟩,⟨Z681,Z1589,Z2839,Z3975⟩,⟨Z968,(R u36 Z1834 36),(R Z3259 u123 123),Z4073⟩⟩,⟨⟨(R u65 Z126 65),Z1218,Z2276,Z3632⟩,⟨Z470,Z1512,(R u36 Z2650 36),Z3910⟩,⟨(R Z747 u16 16),(R (R Z1629 u16 16) u64 64),(R Z2884 u64 64),Z4009⟩,⟨Z1028,(R u101 Z1898 101),Z3318,Z4099⟩⟩,⟨⟨(R Z268 u5 5),(R u121 Z1277 121),Z2385,Z3718⟩,⟨Z515,Z1540,(R u101 (R u85 Z2736 85) 101),(R (R Z3931 u76 76) u112 112)⟩,⟨Z775,(R Z1658 u92 92),(R u58 (R u57 Z2951 57) 58),(R Z4033 u20 20)⟩,⟨(R u85 Z1068 85),Z1958,Z3412,(R Z4137 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4163,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1133 21),Z2019,Z3506⟩,⟨(R Z378 u16 16),(R Z1366 u59 59),(R u121 Z2516 121),Z3820⟩,⟨(R (R Z588 u16 16) u44 44),Z1566,Z2802,Z3957⟩,⟨Z929,(R u36 Z1775 36),(R (R Z3209 u110 110) u122 122),Z4058⟩⟩,⟨⟨Z88,Z1190,(R u121 Z2109 121),Z3578⟩,⟨(R u1 Z417 1),(R u85 Z1478 85),Z2626,Z3883⟩,⟨(R Z694 u16 16),Z1596,Z2850,(R Z3981 u20 20)⟩,⟨Z972,(R (R u36 Z1842 36) u44 44),(R u124 Z3291 124),Z4078⟩⟩,⟨⟨(R u65 Z130 65),Z1222,(R u101 Z2317 101),Z3656⟩,⟨(R Z481 u42 42),Z1516,(R u124 Z2675 124),Z3916⟩,⟨Z756,Z1634,Z2894,(R Z4018 u20 20)⟩,⟨Z1038,(R u37 Z1909 37),Z3323,(R (R Z4124 u107 107) u112 112)⟩⟩,⟨⟨Z287,(R Z1309 u25 25),Z2390,Z3724⟩,⟨Z519,Z1544,Z2753,(R Z3935 u76 76)⟩,⟨Z811,(R u101 (R u65 Z1698 65) 101),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z4037⟩,⟨(R u21 Z1077 21),(R u37 Z1971 37),Z3432,Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1144 21),Z2026,Z3524⟩,⟨Z392,(R (R Z1390 u92 92) u123 123),Z2583,Z3830⟩,⟨(R Z643 u5 5),Z1580,Z2811,(R Z3963 u20 20)⟩,⟨(R Z934 u81 81),Z1810,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4063⟩⟩,⟨⟨(R u1 Z100 1),Z1202,(R u108 (R u106 Z2158 106) 108),Z3613⟩,⟨(R u65 Z443 65),(R u85 Z1488 85),Z2639,(R Z3895 u76 76)⟩,⟨Z714,Z1600,Z2855,Z3989⟩,⟨Z982,(R u37 Z1875 37),(R u124 Z3297 124),(R Z4086 u112 112)⟩⟩,⟨⟨(R u36 Z150 36),Z1226,Z2332,Z3663⟩,⟨(R u106 Z495 106),Z1529,(R u124 Z2682 124),(R Z3920 u76 76)⟩,⟨Z762,Z1646,Z2910,(R (R Z4024 u20 20) u107 107)⟩,⟨(R u21 Z1044 21),Z1931,Z3333,(R Z4128 u107 107)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1336 u92 92) u122 122),Z2399,Z3758⟩,⟨Z528,Z1548,Z2767,Z3940⟩,⟨(R (R Z829 u76 76) u112 112),(R u36 Z1724 36),(R u121 Z3143 121),Z4043⟩,⟨(R u85 Z1104 85),(R u101 Z1986 101),Z3437,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4153,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1111 85),(R u101 Z1997 101),Z3458⟩,⟨Z335,Z1341,(R (R Z2430 u107 107) u112 112),Z3763⟩,⟨(R (R Z560 u76 76) u107 107),Z1557,Z2791,Z3946⟩,⟨Z920,(R u106 Z1756 106),(R (R Z3182 u61 61) u64 64),Z4049⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1167 85),Z2047,Z3550⟩,⟨Z402,Z1397,(R Z2593 u122 122),Z3868⟩,⟨Z656,Z1586,Z2830,(R Z3972 u112 112)⟩,⟨(R Z957 u20 20),(R u36 Z1822 36),Z3247,(R Z4070 u112 112)⟩⟩,⟨⟨(R u65 Z117 65),Z1215,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3618⟩,⟨Z459,Z1503,(R Z2646 u123 123),Z3903⟩,⟨(R Z722 u110 110),Z1606,Z2875,Z4003⟩,⟨(R Z988 u81 81),(R u101 Z1894 101),(R u124 Z3308 124),Z4092⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u121 Z1268 121),(R Z2354 u42 42),Z3675⟩,⟨(R Z506 u76 76),Z1537,(R Z2696 u100 100),(R Z3926 u76 76)⟩,⟨Z772,(R Z1654 u92 92),(R u121 Z2943 121),(R Z4029 u20 20)⟩,⟨(R u85 Z1060 85),(R u101 Z1938 101),Z3388,(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4159,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1130 21),Z2011,Z3500⟩,⟨Z359,(R (R Z1363 u25 25) u59 59),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3789⟩,⟨Z568,Z1561,Z2797,Z3953⟩,⟨Z924,(R u36 Z1770 36),(R (R Z3205 u110 110) u122 122),(R Z4055 u107 107)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1171 85),(R (R Z2063 u100 100) u112 112),Z3570⟩,⟨Z406,(R u21 Z1449 21),(R (R Z2616 u49 49) u59 59),Z3878⟩,⟨Z690,Z1591,Z2840,Z3977⟩,⟨Z969,(R u36 Z1837 36),(R Z3260 u123 123),Z4074⟩⟩,⟨⟨(R u65 Z127 65),Z1219,(R u37 Z2278 37),Z3645⟩,⟨Z471,Z1513,(R u36 Z2653 36),Z3911⟩,⟨(R Z749 u16 16),(R (R Z1630 u16 16) u64 64),(R Z2885 u64 64),Z4013⟩,⟨Z1031,(R u101 (R Z1904 u69 69) 101),Z3319,Z4100⟩⟩,⟨⟨(R Z270 u5 5),(R u121 Z1280 121),Z2387,Z3719⟩,⟨Z516,Z1541,(R u101 (R u85 Z2742 85) 101),(R Z3932 u76 76)⟩,⟨Z776,(R u37 (R u1 Z1666 1) 37),(R u58 (R u57 Z2953 57) 58),Z4034⟩,⟨(R u85 Z1073 85),(R u37 Z1959 37),Z3415,(R Z4139 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4164,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1140 21),(R u36 Z2022 36),Z3517⟩,⟨(R Z379 u16 16),(R (R Z1367 u25 25) u59 59),(R Z2537 u81 81),Z3823⟩,⟨(R Z589 u44 44),Z1570,Z2803,Z3959⟩,⟨(R Z930 u81 81),Z1782,(R (R Z3210 u110 110) u122 122),Z4059⟩⟩,⟨⟨(R u1 Z89 1),Z1191,(R u108 (R u106 Z2145 106) 108),Z3579⟩,⟨(R u65 Z434 65),(R u85 Z1481 85),Z2627,Z3884⟩,⟨(R Z697 u16 16),Z1597,Z2851,Z3983⟩,⟨Z979,(R (R u36 Z1843 36) u44 44),Z3292,(R Z4083 u107 107)⟩⟩,⟨⟨Z139,Z1223,(R u101 Z2320 101),Z3658⟩,⟨(R Z484 u42 42),Z1519,Z2677,Z3917⟩,⟨Z757,Z1635,Z2900,(R Z4019 u20 20)⟩,⟨(R Z1039 u92 92),(R u37 Z1910 37),Z3325,(R Z4125 u107 107)⟩⟩,⟨⟨Z288,Z1319,Z2392,Z3733⟩,⟨Z520,Z1545,Z2764,(R Z3936 u76 76)⟩,⟨Z817,(R u101 (R u65 Z1703 65) 101),(R u121 Z3132 121),(R Z4040 u107 107)⟩,⟨(R u21 Z1079 21),(R u37 Z1974 37),Z3433,Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1156 85),(R u36 Z2028 36),Z3525⟩,⟨Z395,(R (R Z1391 u92 92) u123 123),Z2586,Z3832⟩,⟨(R Z644 u5 5),Z1582,Z2813,Z3964⟩,⟨Z936,(R (R Z1812 u100 100) u107 107),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4064⟩⟩,⟨⟨(R u1 Z102 1),(R Z1203 u20 20),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3614⟩,⟨(R u65 Z447 65),(R u85 Z1493 85),(R Z2641 u123 123),Z3896⟩,⟨Z718,Z1601,Z2856,Z3990⟩,⟨(R Z983 u81 81),(R u37 (R Z1888 u5 5) 37),Z3299,Z4087⟩⟩,⟨⟨(R u36 Z156 36),Z1227,Z2333,Z3665⟩,⟨Z502,Z1530,(R u124 Z2684 124),(R (R Z3922 u20 20) u76 76)⟩,⟨Z763,Z1647,(R u121 Z2939 121),(R (R Z4025 u20 20) u112 112)⟩,⟨(R u21 Z1048 21),(R u101 Z1932 101),Z3337,(R Z4129 u107 107)⟩⟩,⟨⟨(R Z323 u5 5),(R (R Z1337 u92 92) u122 122),Z2401,Z3759⟩,⟨Z531,Z1550,Z2768,Z3941⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1725 36),(R u121 Z3144 121),Z4044⟩,⟨(R u85 Z1106 85),(R u101 Z1987 101),Z3439,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4154,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1112 85),(R u101 Z1998 101),Z3465⟩,⟨Z344,Z1346,Z2437,Z3764⟩,⟨(R (R Z561 u76 76) u107 107),Z1558,Z2792,Z3948⟩,⟨Z921,(R u106 Z1758 106),Z3188,Z4050⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1168 85),Z2053,Z3563⟩,⟨Z403,Z1400,Z2594,Z3874⟩,⟨(R Z669 u69 69),Z1587,Z2837,Z3973⟩,⟨(R Z959 u20 20),(R u36 Z1825 36),Z3252,Z4071⟩⟩,⟨⟨(R u65 Z118 65),Z1216,(R (R Z2195 u44 44) u59 59),Z3619⟩,⟨Z460,Z1504,Z2647,(R Z3908 u107 107)⟩,⟨(R Z723 u110 110),Z1608,(R Z2880 u64 64),Z4005⟩,⟨Z1019,(R u101 Z1895 101),(R Z3314 u112 112),Z4095⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u121 Z1271 121),Z2382,Z3680⟩,⟨Z512,Z1538,(R u37 (R u21 Z2710 21) 37),(R Z3927 u76 76)⟩,⟨Z773,(R Z1655 u92 92),(R u121 Z2944 121),(R Z4030 u20 20)⟩,⟨(R u85 Z1062 85),(R u101 Z1941 101),Z3390,(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4160,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1131 21),(R u36 Z2016 36),Z3501⟩,⟨Z363,(R (R Z1364 u25 25) u59 59),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3791⟩,⟨Z573,Z1562,Z2798,Z3954⟩,⟨Z925,(R u36 Z1773 36),(R Z3206 u122 122),(R Z4056 u112 112)⟩⟩,⟨⟨(R u65 Z71 65),Z1180,(R u121 (R u106 Z2096 106) 121),Z3572⟩,⟨(R u1 Z408 1),(R u21 Z1461 21),(R (R Z2618 u49 49) u59 59),Z3880⟩,⟨Z691,Z1592,Z2841,Z3979⟩,⟨Z970,(R (R u36 Z1839 36) u44 44),(R Z3262 u123 123),Z4075⟩⟩,⟨⟨(R u65 Z128 65),Z1220,(R u37 Z2285 37),Z3652⟩,⟨Z473,Z1514,(R u36 Z2659 36),Z3912⟩,⟨Z753,(R (R Z1631 u16 16) u64 64),Z2887,Z4015⟩,⟨(R Z1036 u92 92),Z1905,Z3321,Z4101⟩⟩,⟨⟨Z284,(R Z1282 u81 81),Z2388,Z3721⟩,⟨Z517,Z1542,(R u101 (R u85 Z2745 85) 101),(R Z3933 u76 76)⟩,⟨Z805,(R u37 (R u1 Z1672 1) 37),(R u58 (R u57 Z2955 57) 58),Z4035⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1961 37),Z3417,(R Z4140 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4167,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1141 21),(R u36 Z2023 36),Z3519⟩,⟨Z382,Z1384,Z2541,Z3826⟩,⟨(R (R Z590 u16 16) u44 44),Z1572,Z2804,Z3960⟩,⟨(R Z932 u81 81),Z1785,Z3211,Z4060⟩⟩,⟨⟨(R u1 Z91 1),Z1196,(R u108 (R u106 Z2147 106) 108),Z3582⟩,⟨(R u65 Z440 65),(R u85 Z1482 85),Z2630,Z3885⟩,⟨Z702,Z1598,Z2852,Z3985⟩,⟨Z980,(R (R u36 Z1844 36) u44 44),Z3294,(R Z4084 u107 107)⟩⟩,⟨⟨Z141,Z1224,(R u101 Z2322 101),Z3660⟩,⟨Z491,Z1520,(R u124 Z2678 124),(R Z3918 u76 76)⟩,⟨Z760,Z1641,Z2907,(R Z4020 u20 20)⟩,⟨(R Z1040 u92 92),(R u37 Z1911 37),Z3327,(R Z4126 u107 107)⟩⟩,⟨⟨Z293,Z1320,Z2394,Z3746⟩,⟨Z521,Z1546,Z2765,(R Z3938 u76 76)⟩,⟨(R (R Z825 u76 76) u112 112),(R u101 (R u65 Z1704 65) 101),(R u121 Z3137 121),(R Z4041 u112 112)⟩,⟨(R u21 Z1080 21),Z1983,Z3434,Z4144⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u85 Z1157 85),(R u36 Z2029 36),Z3545⟩,⟨Z396,(R (R Z1392 u92 92) u123 123),(R Z2588 u122 122),Z3854⟩,⟨Z645,Z1583,Z2814,Z3965⟩,⟨Z953,(R (R Z1813 u100 100) u107 107),(R (R Z3236 u59 59) u64 64),Z4065⟩⟩,⟨⟨(R u1 Z104 1),(R Z1205 u20 20),Z2188,Z3615⟩,⟨(R u65 Z449 65),Z1496,(R Z2642 u123 123),(R Z3900 u20 20)⟩,⟨(R Z719 u110 110),Z1602,Z2859,(R Z3997 u107 107)⟩,⟨(R Z984 u81 81),(R u101 Z1889 101),(R u124 Z3301 124),Z4088⟩⟩,⟨⟨(R u36 Z159 36),Z1230,Z2343,Z3666⟩,⟨(R u106 Z503 106),Z1532,Z2686,(R Z3923 u76 76)⟩,⟨Z765,Z1648,(R u121 Z2940 121),(R Z4026 u20 20)⟩,⟨(R u21 Z1049 21),(R u101 Z1934 101),Z3339,(R Z4131 u107 107)⟩⟩,⟨⟨Z331,(R (R Z1338 u92 92) u122 122),Z2424,Z3760⟩,⟨Z532,Z1553,Z2769,(R Z3943 u20 20)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1728 36),(R u121 Z3150 121),Z4045⟩,⟨(R u85 Z1107 85),(R u101 Z1988 101),Z3446,Z4149⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
