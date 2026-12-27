import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2742961 : Store4 := (node (node (node (node (node (lf 155653) (lf 101716168335497) (lf 15101206733) (lf 811091)) (node (lf 11610988677) (lf 132503030800529) (lf 4501428942933745877018) (lf 69827176415294)) (node (lf 118209782161559) (lf 12819325083) (lf 1859683) (lf 3178801)) (node (lf 1319057) (lf 15638143173) (lf 13429734148748914294828) (lf 126455112319016))) (node (node (lf 11074084997) (lf 3288703013) (lf 14430134419) (lf 16712130791)) (node (lf 7674638256168252833928) (lf 32988906012708) (lf 1810651) (lf 141304358969569)) (node (lf 17593863946248) (lf 1135011022429913260) (lf 1062977070778040484) (lf 3162443)) (node (lf 99517413531813) (lf 14631420108) (lf 69826572574823) (lf 138550679928886))) (node (node (lf 11208302727) (lf 4228259887) (lf 52232641470487) (lf 2056315)) (node (lf 1243006692703223812) (lf 34088551759894) (lf 69825364451415) (lf 3293443)) (node (lf 14698111123) (lf 178125984538628) (lf 9076843046387410583718) (lf 3342691)) (node (lf 56628540153895) (lf 1695823) (lf 132507191861423) (lf 126458870415456))) (node (node (lf 92919001325703) (lf 8781505959783715618958) (lf 123709622509721) (lf 68727664902236)) (node (lf 47830433718291) (lf 136901614280873) (lf 1843297) (lf 3178785)) (node (lf 10805797007) (lf 15503843527) (lf 16712016101) (lf 138548129792016)) (node (lf 127005875298439) (lf 13893165199) (lf 141303419363565) (lf 127005875298439)))) (node (node (node (lf 1204359) (lf 8560118009301034123428) (lf 16175079633) (lf 2056439)) (node (lf 11745239183) (lf 3959857203) (lf 16846151899) (lf 141304358887615)) (node (lf 12282159239) (lf 1548349) (lf 1876069) (lf 3277119)) (node (lf 15100813457) (lf 1044953874766020804) (lf 132507057823917) (lf 139649252048936))) (node (node (lf 11074183301) (lf 7315234853) (lf 14832787653) (lf 17114783959)) (node (lf 3025491222364862709779) (lf 101716973625493) (lf 15101305037) (lf 141304224686305)) (node (lf 6789122479188201341064) (lf 1432179320012849198) (lf 1892455) (lf 3293515)) (node (lf 125905424130181) (lf 7315529805) (lf 69826572574767) (lf 1867876))) (node (node (lf 13355901063) (lf 7449468967) (lf 47834259308566) (lf 8523833435)) (node (lf 1220755) (lf 9076653869361651925158) (lf 15101321431) (lf 3211529)) (node (lf 14832328845) (lf 1876165) (lf 136904835916005) (lf 3244399)) (node (lf 10846928735012546469894) (lf 6375989319) (lf 140203773255855) (lf 126459138850916))) (node (node (lf 9731907717) (lf 62125695688721) (lf 1843417) (lf 141304224653533)) (node (lf 47832446984211) (lf 1116994424628740264) (lf 53332555735073) (lf 3309861)) (node (lf 10403111055) (lf 15503777927) (lf 136905372803241) (lf 1245208)) (node (lf 26940786663461) (lf 1712209) (lf 132507191877809) (lf 26940786663461)))) (node (node (node (lf 2483101701) (lf 8560118009301034107016) (lf 1728595) (lf 2056419)) (node (lf 13892968591) (lf 12282405043) (lf 1810525) (lf 9445881521099733975230)) (node (lf 1253401) (lf 1423205656064114732) (lf 59380406698020) (lf 3178821)) (node (lf 55528357437477) (lf 1044953874766020744) (lf 139104127590605) (lf 131953475846196))) (node (node (lf 1105927) (lf 11879686285) (lf 14832672917) (lf 16577650871)) (node (lf 14161191059) (lf 846776247694688404) (lf 2072797) (lf 1157564759124345056)) (node (lf 7969822190145161576584) (lf 17114325179) (lf 61029808136231) (lf 3260753)) (node (lf 810742502202318980) (lf 14027432133) (lf 69826438094895) (lf 2064508))) (node (node (lf 13745036271623) (lf 11879702695) (lf 9076798002144061571222) (lf 16980598971)) (node (lf 10268876933) (lf 9076653868811560468630) (lf 140202699612375) (lf 3227925)) (node (lf 14832279693) (lf 13758931077) (lf 16175145191) (lf 3187075)) (node (lf 96218610196615) (lf 7449731087) (lf 1144045712428351662) (lf 138553901154406))) (node (node (lf 10268844169) (lf 11215841098488869093392) (lf 1777817) (lf 1139548160517701820)) (node (lf 10268893331) (lf 4228358203) (lf 53332488618016) (lf 3309863)) (node (lf 999903581619568782) (lf 1035945575865442438) (lf 1941613) (lf 126454038577176)) (node (lf 26391030841380) (lf 62128917192721) (lf 9445818464107210014928) (lf 26391030841380)))) (node (node (node (lf 4630683653) (lf 1532077) (lf 1761491) (lf 1859763)) (node (lf 7674566190327676371080) (lf 12282388627) (lf 1567320846287716428) (lf 141304359002361)) (node (lf 18143619751945) (lf 12685058221) (lf 130307766132933) (lf 3211591)) (node (lf 55528894341157) (lf 181425459019852) (lf 1080994217999302828) (lf 123157516910646))) (node (node (lf 2617434119) (lf 15906218149) (lf 120960373522580) (lf 1153058410315186360)) (node (lf 7748434236364146507923) (lf 34638307581975) (lf 69825498701915) (lf 3187075)) (node (lf 155037179789339) (lf 17114325167) (lf 60480052314150) (lf 3277149)) (node (lf 1368103) (lf 15906480325) (lf 132507192058063) (lf 126458199326806))) (node (node (lf 22541666230281) (lf 11745419407) (lf 1777879) (lf 1144052860663316666)) (node (lf 1482901) (lf 101717107875993) (lf 14967038159) (lf 3244315)) (node (lf 990895282853200020) (lf 56630687883271) (lf 15638257833) (lf 1179664)) (node (lf 127004935774343) (lf 16040730831) (lf 62129789829200) (lf 139654620758136))) (node (node (lf 9731940485) (lf 132503030849681) (lf 16711884953) (lf 69827243532351)) (node (lf 12282175639) (lf 4501284810151336230938) (lf 8302034753247350751392) (lf 3244331)) (node (lf 53328528744465) (lf 14564335815) (lf 68727060930637) (lf 1376296)) (node (lf 97318121824421) (lf 16174948559) (lf 9445818463007429755056) (lf 97318121824421))))) (node (node (node (node (lf 155655) (lf 101716705222821) (lf 16174948557) (lf 811059)) (node (lf 13758472325) (lf 1080961229026328744) (lf 14967087323) (lf 69826371108926)) (node (lf 12282159251) (lf 12550824091) (lf 6913040483) (lf 3178813)) (node (lf 1843361) (lf 14564237449) (lf 13429788191944442740780) (lf 131952670539816))) (node (node (lf 13221568645) (lf 4094042157) (lf 14698569875) (lf 16712130775)) (node (lf 1543675923) (lf 32988906012692) (lf 15101305037) (lf 141304358904033)) (node (lf 17593863929864) (lf 1564735) (lf 1044961022799544484) (lf 3195211)) (node (lf 125905692598437) (lf 1679437) (lf 62129856897103) (lf 139650191573046))) (node (node (lf 13355786375) (lf 7449485359) (lf 52232641372183) (lf 8523849851)) (node (lf 1243022085866012676) (lf 101717107957927) (lf 69825364418639) (lf 3326211)) (node (lf 14698373275) (lf 1679557) (lf 9076870068535266164902) (lf 3309933)) (node (lf 56627600613383) (lf 5436465223) (lf 140203773452495) (lf 131956428636256))) (node (node (lf 10268778631) (lf 1450033) (lf 16711885015) (lf 68727664902204)) (node (lf 30238247673863) (lf 136901614280857) (lf 53332690051153) (lf 3244321)) (node (lf 14966595739) (lf 13893165191) (lf 136904835899561) (lf 139647641436176)) (node (lf 819750800968704134) (lf 16040845519) (lf 132507192107217) (lf 819750800968704134)))) (node (node (node (lf 9798992004) (lf 8560081976655523119240) (lf 15101206673) (lf 2023651)) (node (lf 13892722831) (lf 3557187603) (lf 14967070875) (lf 140204578824383)) (node (lf 14429642887) (lf 68723570860085) (lf 59930162520101) (lf 3309887)) (node (lf 15100813465) (lf 972891882010476680) (lf 139104396091597) (lf 1474612))) (node (node (lf 13221666949) (lf 7315365933) (lf 14161584277) (lf 17114783927)) (node (lf 10134659219) (lf 846777897163571364) (lf 16980386013) (lf 141303956250849)) (node (lf 7969714099905612644488) (lf 1432213954964701230) (lf 61029808365639) (lf 3342667)) (node (lf 125906229502117) (lf 6241755205) (lf 69826438291535) (lf 1884262))) (node (node (lf 13356032135) (lf 4228243471) (lf 51682885550102) (lf 8523833403)) (node (lf 12147925139) (lf 9076653869361651925142) (lf 140202833862863) (lf 3227913)) (node (lf 14832607387) (lf 1613957) (lf 15638257893) (lf 3285391)) (node (lf 10847144907794660253702) (lf 7449731143) (lf 1144046262788341966) (lf 136354743648356))) (node (node (lf 92919001325701) (lf 26941055115281) (lf 16711950553) (lf 139104127525053)) (node (lf 47832446984199) (lf 1116994424628740248) (lf 53332622934096) (lf 3211559)) (node (lf 12819062935) (lf 127008023109831) (lf 16175145129) (lf 117657945423896)) (node (lf 22542605918217) (lf 62128917192783) (lf 141303419347153) (lf 22542605918217)))) (node (node (node (lf 4630585349) (lf 483373) (lf 6107619411) (lf 2056403)) (node (lf 26940249612297) (lf 12550840499) (lf 68725987057755) (lf 9445881521099197104318)) (node (lf 18143619768341) (lf 12685107381) (lf 55531914428452) (lf 3227973)) (node (lf 29139809902597) (lf 1044953874766004360) (lf 139104127590573) (lf 139650057355316))) (node (node (lf 1543577607) (lf 15906250925) (lf 120960776290500) (lf 2039929)) (node (lf 10403111059) (lf 846777897163456660) (lf 16980353229) (lf 1157564758855909600)) (node (lf 7969822190145161560200) (lf 12819292335) (lf 60480052543558) (lf 3293521)) (node (lf 1026919682631073957) (lf 14832771277) (lf 13503521126143398363182) (lf 2080894))) (node (node (lf 22541666164743) (lf 12819243183) (lf 9076770979996205891734) (lf 17114816731)) (node (lf 12147957909) (lf 101717107974313) (lf 14967070935) (lf 3211543)) (node (lf 14832607373) (lf 15369543813) (lf 132506789404841) (lf 3219847)) (node (lf 127005338443943) (lf 4058707078566841466894) (lf 1974385) (lf 136355548954736))) (node (node (lf 11342585993) (lf 11216124826914795126800) (lf 16711884953) (lf 1153060608667254972)) (node (lf 100615582834835) (lf 4094124083) (lf 141302345474257) (lf 3326247)) (node (lf 999903581619536014) (lf 14027382981) (lf 68727060930661) (lf 136349643374616)) (node (lf 22542538801160) (lf 12396644407632502292496) (lf 9445818464107210014896) (lf 22542538801160)))) (node (node (node (lf 4630814725) (lf 1532079) (lf 1794259) (lf 1728691)) (node (lf 7674638247921714299016) (lf 1482805) (lf 15101305051) (lf 141304359002353)) (node (lf 144128933447761928) (lf 139100905971885) (lf 128108474179749) (lf 3227975)) (node (lf 55528894275589) (lf 1695949) (lf 1135039063399170220) (lf 125356540198966))) (node (node (lf 4764917767) (lf 15906349229) (lf 120960776175764) (lf 1153058410315055288)) (node (lf 1220629) (lf 34088551858214) (lf 53332690001999) (lf 3195139)) (node (lf 1269907) (lf 1144019321196298414) (lf 9076870068535266394310) (lf 3293533)) (node (lf 30239724216359) (lf 15906611405) (lf 132507192058031) (lf 131955757547606))) (node (node (lf 9740061023700435124228) (lf 16040452263) (lf 16711885015) (lf 2072701)) (node (lf 12147925125) (lf 136901614297257) (lf 17114587351) (lf 3277083)) (node (lf 990895282853200012) (lf 1468220762757849094) (lf 136905372803301) (lf 117657408552976)) (node (lf 100617059360903) (lf 14027448463) (lf 62129789829168) (lf 139654889193596))) (node (node (lf 11611021453) (lf 97318390276241) (lf 1794139) (lf 69826438225983)) (node (lf 14429659287) (lf 12819341499) (lf 9445746397716005191840) (lf 3260715)) (node (lf 158331889188880) (lf 14564253833) (lf 68727060930605) (lf 117659019165736)) (node (lf 101716168335525) (lf 14027448465) (lf 1007715) (lf 101716168335525))))) (node (node (node (node (lf 141838207991812) (lf 97318121808009) (lf 14027432081) (lf 679987)) (node (lf 9731956871) (lf 1466419) (lf 16846135515) (lf 141304358985967)) (node (lf 14429642899) (lf 16845856923) (lf 194620404039779) (lf 3211583)) (node (lf 10805780625) (lf 15637979273) (lf 139104396091621) (lf 136350717116456))) (node (node (lf 11074117765) (lf 7315267629) (lf 14832836819) (lf 16712130743)) (node (lf 5570207763) (lf 29140413874196) (lf 16980386013) (lf 141304224751857)) (node (lf 88520954929301) (lf 69823216705591) (lf 1062975421309026468) (lf 3244363)) (node (lf 99517145063557) (lf 5436448837) (lf 62129856897071) (lf 1753174))) (node (node (lf 11208351879) (lf 4228243495) (lf 51682885648454) (lf 8389615707)) (node (lf 10268876947) (lf 101717107859607) (lf 140202833862875) (lf 3350935)) (node (lf 12684894363) (lf 15369609413) (lf 9076870067985174806694) (lf 3342701)) (node (lf 56628540203047) (lf 6376005711) (lf 140203773452463) (lf 138553498501216))) (node (node (lf 11342520455) (lf 26941189333009) (lf 14564384921) (lf 68727664771132)) (node (lf 47830433718279) (lf 136901614182553) (lf 53332690051105) (lf 3178789)) (node (lf 10805764239) (lf 15503909063) (lf 15638241449) (lf 92369177608216)) (node (lf 1035923583082487942) (lf 16040714383) (lf 141303419363537) (lf 1035923583082487942)))) (node (node (node (lf 1089541) (lf 8560118005452542083208) (lf 16174948497) (lf 2023635)) (node (lf 11745222791) (lf 3959873587) (lf 14698569883) (lf 9445881521099734106334)) (node (lf 14429905047) (lf 68723570810925) (lf 59930162274341) (lf 3326271)) (node (lf 1351717) (lf 1044949476048404616) (lf 139104396091565) (lf 123157382692916))) (node (node (lf 13221798021) (lf 11879686309) (lf 14832836805) (lf 16577781975)) (node (lf 10403094675) (lf 846777897163571348) (lf 16980353229) (lf 1157564759124410608)) (node (lf 7969822190145161576596) (lf 12819325111) (lf 61029808365607) (lf 3178833)) (node (lf 125905692565637) (lf 7315497029) (lf 69826438291503) (lf 1966192))) (node (node (lf 7305658333200028598407) (lf 7449600047) (lf 9076798002144061571270) (lf 17114833147)) (node (lf 10268876933) (lf 9076626847213796245654) (lf 15101321423) (lf 3260685)) (node (lf 14832377997) (lf 15369543813) (lf 128108608659625) (lf 3342703)) (node (lf 10847144912193109417990) (lf 5302181903) (lf 1080995317645164718) (lf 139653278580836))) (node (node (lf 10268778629) (lf 62125695672361) (lf 15101272217) (lf 1153060609606910172)) (node (lf 10256632912558071889926) (lf 1116994424628641944) (lf 53332622934048) (lf 3227943)) (node (lf 855771900466610318) (lf 127007486173319) (lf 16712016041) (lf 123155503644696)) (node (lf 26940786663433) (lf 62128917192781) (lf 141303419347121) (lf 26940786663433)))) (node (node (node (lf 2483134469) (lf 163831125229612) (lf 5839151123) (lf 2056371)) (node (lf 2951695242168969035784) (lf 12148170899) (lf 68725987057741) (lf 9445881518900173848766)) (node (lf 13745439023113) (lf 139100906021045) (lf 59380406452260) (lf 3260741)) (node (lf 55528894308389) (lf 745549) (lf 130307497500845) (lf 1490998))) (node (node (lf 2617319431) (lf 12684992677) (lf 120960776290452) (lf 141303956054201)) (node (lf 12013723795) (lf 1499191) (lf 1826911) (lf 1157563659344281824)) (node (lf 155035032051730) (lf 140200551833775) (lf 60480052543526) (lf 3277139)) (node (lf 1026915284316102788) (lf 15906513101) (lf 13503584177088541343790) (lf 123159664394326))) (node (node (lf 13745036271621) (lf 16040468655) (lf 9076798002144061472918) (lf 17114816699)) (node (lf 12147925125) (lf 101717107974297) (lf 17114587355) (lf 3227927)) (node (lf 846764701211852940) (lf 1630279) (lf 16712016103) (lf 98965710602256)) (node (lf 100616656707719) (lf 14027448519) (lf 62129856946225) (lf 139654083887216))) (node (node (lf 11342651529) (lf 97318524493969) (lf 15101272217) (lf 2089087)) (node (lf 118207768879251) (lf 4228341811) (lf 141302345474209) (lf 3162411)) (node (lf 999903581216882830) (lf 14564253893) (lf 62129722662989) (lf 138548666662936)) (node (lf 26391030841352) (lf 12396716465226540220432) (lf 8892402629997261095088) (lf 26391030841352)))) (node (node (node (lf 2508919334607006007301) (lf 12483674284) (lf 1728659) (lf 1126035161941164210)) (node (lf 7674638256168252850316) (lf 33538661834789) (lf 15101305051) (lf 141304359002337)) (node (lf 17593863946260) (lf 16980091061) (lf 130307497435301) (lf 3293511)) (node (lf 10773132750418941878276) (lf 1794253) (lf 1135037413527748780) (lf 131953610063926))) (node (node (lf 4765048839) (lf 15906218125) (lf 1761367) (lf 1121531562716496056)) (node (lf 29138736029715) (lf 34088551858198) (lf 69825498701911) (lf 3227907)) (node (lf 1532059) (lf 1613893) (lf 9076870068535266394278) (lf 3318163)) (node (lf 56628003282983) (lf 15906480269) (lf 140203907735759) (lf 138552827412566))) (node (node (lf 92918464454791) (lf 16040583343) (lf 14564384921) (lf 68727732019293)) (node (lf 1237015) (lf 136901614297241) (lf 17114587343) (lf 3293467)) (node (lf 990895282450497676) (lf 1468229558850871302) (lf 16175145189) (lf 126453501706256)) (node (lf 127005875364007) (lf 14966972615) (lf 62129789599792) (lf 127005875364007))) (node (node (lf 13758505101) (lf 132503030833321) (lf 6376104027) (lf 69827176546398)) (node (lf 100615582834823) (lf 12685107355) (lf 9445746397716005126304) (lf 3309867)) (node (lf 158336117121040) (lf 15637995657) (lf 68726792429645) (lf 123156577386536)) (node (lf 101716705222823) (lf 132506252353743) (lf 1007699) (lf 101716705222823))))) (node (node (node (node (lf 1106053) (lf 128105521160357) (lf 132505178579089) (lf 67076786634802)) (node (lf 113809185431687) (lf 3691421747) (lf 14832853147) (lf 141304358887647)) (node (lf 118209782145171) (lf 9224227824150620029082) (lf 15504023779) (lf 3244351)) (node (lf 15100813465) (lf 14564335753) (lf 132507057823949) (lf 138549740404776))) (node (node (lf 13221601413) (lf 4094009381) (lf 14564352149) (lf 17114783975)) (node (lf 5570224147) (lf 32988905898004) (lf 1843421) (lf 141304224751841)) (node (lf 101715094462601) (lf 69823216672815) (lf 1062977070777794724) (lf 3260747)) (node (lf 125906229469349) (lf 6241787981) (lf 69826572574799) (lf 1835104))) (node (node (lf 11208417415) (lf 3154436111) (lf 51682885648406) (lf 8389615675)) (node (lf 12147925139) (lf 7010591510958326464662) (lf 15101321435) (lf 3178761)) (node (lf 10403094669) (lf 13758931077) (lf 132506789404901) (lf 3211631)) (node (lf 56628540137479) (lf 7449747535) (lf 131407143362735) (lf 139653010145376))) (node (node (lf 92918464454789) (lf 62125695688745) (lf 136903762043033) (lf 68726725247036)) (node (lf 47832447000599) (lf 833265998702641304) (lf 53332689952801) (lf 3227941)) (node (lf 12819112087) (lf 14430036103) (lf 16712081641) (lf 100065759117336)) (node (lf 1384489) (lf 8781650092566125265038) (lf 141303419363505) (lf 1384489)))) (node (node (node (lf 1409359877) (lf 8560118009301034123400) (lf 8855446076609906966672) (lf 2023603)) (node (lf 13892706439) (lf 3691405331) (lf 9224371956933029675162) (lf 9445881521099734106302)) (node (lf 118209782145159) (lf 1423171021246464044) (lf 59380406698052) (lf 3350935)) (node (lf 29140078370853) (lf 1044953874094915720) (lf 132507057627309) (lf 126455917625396))) (node (node (lf 7231862348606289805445) (lf 12685025453) (lf 14832836757) (lf 16577781943)) (node (lf 12013707411) (lf 828761849185206420) (lf 1810637) (lf 1157564759124410592)) (node (lf 7969822186296669536392) (lf 140200551866551) (lf 56631493189671) (lf 3211601)) (node (lf 125906229436549) (lf 7315628109) (lf 61029808201775) (lf 2031736))) (node (node (lf 1122313) (lf 4058562945784431820814) (lf 8191327264458147414166) (lf 16980599003)) (node (lf 1253525) (lf 9076653869361651826838) (lf 17114603743) (lf 3178773)) (node (lf 12684796045) (lf 15369609413) (lf 136905372803303) (lf 3252619)) (node (lf 100617059377319) (lf 7449862223) (lf 1144046262788145326) (lf 136354877866086))) (node (node (lf 11342520453) (lf 62125695639569) (lf 2040025) (lf 1153060609606779068)) (node (lf 10256777044238822162438) (lf 1116994424494424216) (lf 53332622835744) (lf 3260711)) (node (lf 999887088542466190) (lf 127008023044231) (lf 9150666052579048063144) (lf 125354526933016)) (node (lf 26940786647049) (lf 53331750395921) (lf 132507057660081) (lf 26940786647049)))) (node (node (node (lf 2483200005) (lf 1433773) (lf 1522266157846519826) (lf 1859795)) (node (lf 6493974569610265067656) (lf 12550856883) (lf 1567305453124927564) (lf 9408965512754617893054)) (node (lf 18143619768329) (lf 16980091067) (lf 130307497681061) (lf 3342661)) (node (lf 55528088969221) (lf 745551) (lf 139104127393965) (lf 117659958689846))) (node (node (lf 4764803079) (lf 11611185293) (lf 118761350267028) (lf 1153058410315186392)) (node (lf 14161207443) (lf 34638307680295) (lf 53332690034775) (lf 3162371)) (node (lf 155037179535378) (lf 17114325175) (lf 56631426072614) (lf 3178845)) (node (lf 1026919682631049348) (lf 14832738501) (lf 140203907735783) (lf 125358687682646))) (node (node (lf 22541666164741) (lf 12819226791) (lf 15101272279) (lf 16846119099)) (node (lf 1220741) (lf 136901614297269) (lf 140202699579599) (lf 3195163)) (node (lf 990879889287708812) (lf 56630687948871) (lf 136904835915945) (lf 100065222246416)) (node (lf 127005875314855) (lf 14966989007) (lf 62129722499121) (lf 138555109113976))) (node (node (lf 1207006484530069517) (lf 132503030849705) (lf 136904298930329) (lf 69827243663455)) (node (lf 10268893319) (lf 8254906427) (lf 9445746397716005191888) (lf 3195179)) (node (lf 1318945) (lf 13356277897) (lf 62129722662957) (lf 139648178307096)) (node (lf 26391030824968) (lf 15101206735) (lf 9445818464106941382832) (lf 26391030824968)))) (node (node (node (lf 10000343173) (lf 1417261) (lf 14698602707) (lf 17114800375)) (node (lf 7674638256168252850312) (lf 33538661720085) (lf 16980353243) (lf 141304358969585)) (node (lf 13745371906056) (lf 16980091053) (lf 1062977070778040516) (lf 3342663)) (node (lf 10773348923201055662084) (lf 1794255) (lf 1957999) (lf 136351656640566))) (node (node (lf 10134560903) (lf 3288719399) (lf 52232641470535) (lf 1153058409375531192)) (node (lf 29138736029701) (lf 30239925518358) (lf 69825498701903) (lf 3252619)) (node (lf 1794203) (lf 178127595208773) (lf 8781695141208057757862) (lf 3309923)) (node (lf 30239321546759) (lf 8707854109071898083468) (lf 140203907735727) (lf 125359358771296))) (node (node (lf 9731907719) (lf 16040452239) (lf 15101272279) (lf 68726792364093)) (node (lf 30238247673875) (lf 101716973658265) (lf 9371954918371161194702) (lf 3326235)) (node (lf 990895282853150860) (lf 14430101703) (lf 132506789388457) (lf 136349106503696)) (node (lf 127005338427527) (lf 16040714439) (lf 62129655382064) (lf 127005338427527))) (node (node (lf 112711552868493) (lf 132503030833297) (lf 8255152219) (lf 69827176546366)) (node (lf 118207768879239) (lf 16845873339) (lf 9445746396616225063072) (lf 3326251)) (node (lf 1319065) (lf 14564335813) (lf 68726792429613) (lf 125355600674856)) (node (lf 128104984289447) (lf 132505178595473) (lf 1007667) (lf 128104984289447))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f761ab84bb0889 0xb3a3efc4b10ce1 0x1a02163c2c70c1e 0x17f434042cf8c86) (w 0x18c036800a8fc3 0x18a426b844c8fc7 0x1f9624a84ec89af 0x85419381bb0575)) (q (w 0x1afc37286f9033e 0x1435b86bd0d72 0x183c30c853c8fcf 0x1fae2d0867e8fd3) (w 0xe823f6c5ff0579 0x111a3f7c4cd098e 0x32400547f18c0a 0x10cc21a802b0fe7))) (q (q (w 0x1fde30984348feb 0xa1c15e47f98cda 0x1ff6326866c8ff7 0x1ffe07d862908a1) (w 0x200607880f70015 0x113e227860d08a9 0x36c22ac34b086d 0x1bba402c6131007)) (q (w 0xb943bc46ef8e96 0x1a9c3d342e58f5e 0xb7c3bc48078f62 0x2026281853285bf) (w 0x1dca405c46f0f5d 0x10d23b9c47108de 0x1a643d8480d81a6 0x1c8a408c7b3101f)))) (q (q (q (w 0x193433748138ea6 0x205e19c821c902b 0x1eba40cc6990c6d 0xcdc163481b9022) (w 0x18ac19b82ca903b 0x1de42b287a8903f 0x208e2b2851e9043 0x1da43bc82d90f29)) (q (w 0x1ecc40f8794904b 0x20a61b28452904f 0x1142172c2e50ed1 0x17f433e482b8992) (w 0x1da2417c445105b 0xd0c21942df85be 0x20ce1b3844e9063 0x1b5a41ac69d1029))) (q (q (w 0x1b4c07646d78ea6 0x1b4e2b3863e81db 0xaea41bc60f0559 0x10ea123c24b048e) (w 0x102427f424b8686 0x20ee14382a49073 0x20f624885710ce1 0x1ca241fc5850ce5)) (q (w 0x8541cc86fd0e7a 0x210e2df821c9083 0xab2422c6250c75 0x2a423c0cb052a) (w 0xf4441748498196 0xd9c00543cd879a 0x85436286fe87a3 0x212e31582ca8dff))))) (q (q (q (q (w 0x19ba426c6030a25 0x136c3ff484f863a 0x21460bf812a8fff 0x10d236ac74f0da9) (w 0x12bc1d048538962 0xe4242bc4a110ab 0x87242cc38f0762 0xd9c229485b845a)) (q (w 0x12bc064843a90bb 0xc74156485f8686 0xcbc10e486181b2 0xac430d8438865f) (w 0x19ca431c1a70692 0x192434048658ae2 0x183430d82cc90cf 0x1bf637e821490d3))) (q (q (w 0x1a0a435c61f0c75 0x764107486d8b42 0xf7c2e8486f8ab2 0x108c0a0848e90e3) (w 0x108e19b81728283 0x2122439c8570fe9 0xa1c151484981b6 0xd0c06b843a90eb)) (q (w 0x10741d0800b095e 0x92a439c8730836 0x3140054877895e 0x1c4095487981a2) (w 0x21f6321866490f7 0x4ca43fc1950541 0x122c26f4881819a 0x122e0b9816d07ba)))) (q (q (q (w 0xa9a441c3490a45 0x17fc33248858176 0x222630282a2910f 0x12c1b0846f10e5) (w 0x223625e84449117 0x16cc1cc88130e8d 0x204e24884ea8e8f 0x1af2447c2870575)) (q (w 0x224600286f90e9e 0x147c29182390b35 0x225618d821c9127 0x225244bc19503e1) (w 0xd4c4494315862a 0x22662b985de912b 0x144244dc2870541 0xa44157489d8bf6))) (q (q (w 0x22862c8851e913f 0xc5e18b831f0439 0xcea451c1950a25 0x5be0b9816f0602) (w 0x2e2180c6c50d85 0xa5c10e433b852a 0xf542c783a08d87 0x17c22c7c5f70be6)) (q (w 0x17c42ce85f70466 0x229623786368d8b 0x7f612881fd03c5 0x112a128c6550439) (w 0xa1c15f48a781ce 0x229e25e88a69153 0x13c2455c3f109dd 0x1af400248ad87d2)))))) (q (q (q (q (q (w 0xed42ce46bd8d7e 0x48235fc5f30bee 0x37408e48af80b2 0x22ce1d686609163) (w 0x1b0e0ee86c30595 0x87245ac2910555 0xc8c33f48b783a6 0x224644882149173)) (q (w 0xaea37cc6f90429 0x17ec28748bb8c06 0x1c963928398917b 0xc4e18c83130439) (w 0x135445fc13f091d 0x8d415648c18ca6 0x23162c985209187 0x12463c5ff0d01))) (q (q (w 0x112235bc6b90d6e 0x37422546b981ce 0x232e26a86969193 0x472466c0e30241) (w 0x193434748cf8176 0x234e05f812291a3 0xafa46ac46f0c79 0x235e07384490c0a)) (q (w 0x5d246cc3530a45 0xcdc34b4145828a 0x236e09d815882eb 0x13aa46ec8870545) (w 0xd5446448df897a 0x2386302888c9193 0x272471c4bd09d9 0xd4c21d48e584fe)))) (q (q (q (w 0x1dec25e878891cf 0x107414c861c91d3 0x23b609d80b891d7 0x107414c88ef8192) (w 0x23ce198869691e3 0x1e5447ac1d70ef1 0x23e6239863c91ef 0x107442948fb85ba)) (q (w 0x23fe239863691fb 0x1982480c13f02b1 0xc0c30e49038ae6 0xc343314303860a) (w 0x37422443058af6 0xbf617e8320920b 0x18f2190c65511e5 0x188431b465585c6))) (q (q (w 0x241e235863691e7 0x10ea484c4770ca9 0x180c288490b867a 0x14ca487c2a5121b) (w 0x244e22489118c02 0x19f248ac089013d 0x102c1c549178b42 0x152428385409233)) (q (w 0x1ec0af491b8c42 0x41c2108452923b 0x140c29a491f8c62 0x248e06e88269243) (w 0x173a492c18d0565 0x16b4420492787be 0x180429b49298b56 0x24b6283853c9257))))) (q (q (q (q (w 0x14e2497c5550c79 0x34c15749318382 0x24d620084fe9267 0x13ea49bc6430cf9) (w 0x1b44404939893a 0x24ee2b986629103 0x167c49ec3550a89 0x2506248843a927f)) (q (w 0x250e31085490c79 0xb224a2c08904c1 0x24ac224494783ba 0xc1e09e83069257) (w 0x144a4a4c4a50ce5 0x4f40ac494b867a 0x216e129885a929b 0x10da4a7c0430a81))) (q (q (w 0x168449b495181a6 0xc06180800492a7 0x27a4aac6430cc1 0xcd41974957810a) (w 0x25662d085dc865f 0xaba4adc3690721 0xc8c16348c39186 0x16842ed495d8372)) (q (w 0x2496184892492bf 0x14da4b0c4f50265 0x22c1f349638a06 0x10242a8839092cb) (w 0x25a6252843492cf 0x25ae2c383450a3d 0x1eb24b6c5070a75 0x19fa4b7c75904de)))) (q (q (q (w 0xda44b349718c86 0x1a442df825092e7 0x3e440f49758d2a 0x205c4ba49778522) (w 0x25e631385b70642 0x25ee33686110a49 0x94410e83310d21 0x1a4c304869492fb)) (q (w 0x9411b81b48d27 0x25de16a89768d2b 0x1b0a437c06510dd 0x39c49146c38c5e) (w 0xf3626183cc9247 0x12360c6c10009 0x1bd410a40058d76 0x1bd637b82148d77))) (q (q (w 0xe6210ac6fb0429 0x1c8c1cc46f78e42 0x1c8639383988df7 0xe62391c7290731) (w 0x1cd420b43998e56 0x1c9e3a08504882f 0x1aea282c73f0a09 0x1d4437b46bb8ea2)) (q (w 0x163a980048def 0x1bea37ac7530de9 0x1d3c36546fb8ea6 0x1b463a786d08d97) (w 0x1bb2373c74f0dcd 0x1d3c38946ed8e9e 0x1c6e3a7871a8e27 0x1b3238ac74b0e29))))))) (q (q (q (q (q (q (w 0x1d2c39846cd8e96 0x8563a582148e53 0x1b72390c74b0e41 0x1cf438e46dd8e7a) (w 0x1cae39e87328e3b 0x1b02398c73d0e75 0x1cf439146c18e7a 0x1c36387870c8e47)) (q (w 0x1bca36fc70f0dbd 0x1b0c16346f38e1e 0x1c3e30182a48d87 0x1452399c195121d) (w 0x21341504735832a 0x18c4b9473b832a 0x1cfe1a5800a8e7b 0x10d421d8741883a))) (q (q (w 0xa24448474b894a 0xa8c0c9874f8516 0x24341504751854e 0x213631785408ea7) (w 0x132c1d0490d83ae 0x19ba4bfc4c5121f 0x260e2cc89818476 0x10d421d83b90c26)) (q (w 0x261e25289858ff2 0x21bc106822d036d 0x1e3a437c1d90ab2 0x19b23c7c7910b42) (w 0xcf428747919306 0x9bc02c81f69307 0x262e258866e9313 0x21fa4c6c33d0871)))) (q (q (q (w 0x19fa4c7c93b0bfe 0x184432085450b3e 0x264e22c84369323 0x57a155c0290555) (w 0x17ec33049958d2a 0x8e42cc49978a22 0x6f40e188909333 0x267632686909337)) (q (w 0x14d24cfc0df0d79 0x268628185a10382 0xe62433c4b910cd 0x12024d1c3eb07da) (w 0x185433849a58c92 0x1ec03e82b10b32 0x17624d3c15f0d2a 0x184c22949a98aea))) (q (q (w 0x26b60e089209357 0x20f6278883d0bbd 0x2e24d7c293060d 0x4ec14a8421020a) (w 0x1d0c2c140b9818e 0xa3c15e45838e46 0x17724d9c0df1363 0x181415e49b58b3e)) (q (w 0x26e602781f6936f 0x26ee37b87370931 0x1f7a4dec1810eb1 0x70429b49bf8ae2) (w 0x10d24e1c5031383 0x271e25889c581b2 0xe8226bc35f09ad 0x12b441849c9893e))))) (q (q (q (q (w 0x273626983a09397 0x168429949cf89b2 0x6fc15f49d18a06 0x1e403480a093a7) (w 0x255e02f895693ab 0x2144ebc07b012d 0x267e071899e93b3 0x116422849db857e)) (q (w 0x16842ec49dd8832 0x20ce085883293bf 0x24ea4f0c5730a1d 0x1c0c18749e38c86) (w 0x854384430f8d76 0xbc44f3c32b13cb 0x2176085885c93d3 0xd9c1d084d9089d))) (q (q (w 0x12bc1a5800b0216 0x116421a84370942 0x2e606c80b90832 0x1e924f5c6470cc9) (w 0x6f429a40b98172 0x90c33f49ed8b4a 0x90c34149ef8482 0x255c00549f18482)) (q (w 0x2ec091495793aa 0xac414882ec93e7 0x1aec38049f58566 0x6428a427384e6) (w 0x27e637b872c93ef 0xd9422649fb87ea 0xc0438b49fd8c5a 0x30a38bc0190682)))) (q (q (q (w 0x2512061c6b70d9e 0xcdc4ce49458666 0x43c083800a93ff 0x280612082ba820f) (w 0x15f41d288bd0cc1 0x142e28586069407 0x1442502c03b0a6d 0xe45024a078a06)) (q (w 0xe961d28340940b 0x27da504c5030a1d 0xe541fa49f7832e 0xebc28a4a0b872e) (w 0x18543374a0d8756 0x192c3404a0f8562 0x284e34d87ac9423 0x14ea50ac7b10f66))) (q (q (w 0x140c5024a1786ca 0x286e2b8866c9433 0x12fc27783c70cf9 0x15fc1118662943b) (w 0x142e32e850a943f 0x2a32ec8bd0cc5 0x227450f4a21805a 0x7741684a1f8afe)) (q (w 0x233602988cc9447 0x1ad2512c01703e5 0x289e34886970b6e 0x28a60cb805703ed) (w 0x28ae20c84591051 0x27d2516c1eb057d 0xc8c3404995932a 0x265606c8994945f)))))) (q (q (q (q (q (w 0x872518c64b0cfd 0x167c45c4a3384f2 0x205634d88149173 0x28d639187430b01) (w 0x14f251bc74d0b65 0x1a5a51cc5bb03ba 0x43c2294a3b8c22 0x2722087c63106ce)) (q (w 0x194433849c98966 0x28fe2818512947b 0x27f2520c3a90cc1 0x19f24fec4590832) (w 0x59404d4a438b3e 0x96c10e409b8142 0x184432885410a76 0x596339866f0b1a))) (q (q (w 0x29162a883650721 0x291e1fc84030741 0x22c1ff81810131 0x29262dd854287ff) (w 0x292e34686110a75 0x293625f84b90e45 0x293e25f84b90e49 0x294620c845b0869)) (q (w 0x13c2529c4b509dd 0xd7c1d04a5587de 0xac434a815494af 0x296e322866094b3) (w 0xd7e1af84d90899 0x78a52ec05f0721 0x297e2a0853b04b6 0x298602f840d0721)))) (q (q (q (w 0x298e1c880230711 0xab2532c0cb086d 0x9742e642ab8556 0xd1c202838a94cf) (w 0x273c2264a6980d2 0x1966242865894d7 0x144449081e90bb5 0x29b6210800a83d3)) (q (w 0x57a362c5bd0d89 0x12b43fe4a6f80fa 0x26d4349458b8b16 0x9e4044809c936b) (w 0x16fc19c868e94e3 0x251e199894694e7 0x29d606c83130559 0x29de30f869f1149))) (q (q (w 0x18da53cc3551385 0x229253dc61f0d3e 0x16840f44a7d8d32 0xf642e741e98a06) (w 0x1dfc169879a94ff 0x2a060e382be8eff 0x1bf437c86c1133e 0xf1c1e185329507)) (q (w 0x21403c800a950b 0x2a543c09f0142 0xb22033c05d00ce 0x13442264a89839e) (w 0x2a36114819c9517 0x14f2547c59f0a69 0x187c548c53b1116 0x2a561a481b49527))))) (q (q (q (q (w 0x10e2369c46f0da5 0x1a844354a978a3a 0x2a66062812c90d7 0xdc20a8c1510131) (w 0x15cc2ed4a9b87ba 0x2a7e27a843a953b 0x10ea550c6a90cd9 0x16143364aa3894a)) (q (w 0x118407d882a954b 0x20ae020894e88c3 0x2a4a7c5710a1d 0xfc42784aa780c6) (w 0x2aae07b81309553 0x146e016851b0369 0x2ab6096803f0265 0x6d254ac34b1529))) (q (q (w 0x1ec0504aaf9186 0x2ace20d84389563 0x148255ac57312a9 0x141c28f4ab78a0e) (w 0x2a5421d4ab98a92 0x79255ec46f1577 0x141c5484abf808e 0x19f2560c6210a92)) (q (w 0xf341e94ac38b4e 0xf4e28189e0879b 0x2b1623183650711 0x10ca563c55511a9) (w 0x118c4974ac98832 0x2b2e1a48432925f 0x11a455d4acd88d2 0x21ae235886a9577)))) (q (q (q (w 0x10d2567c5070c39 0x2882568c4330056 0x10e415982ad052a 0x2b56143860695a7) (w 0x20322dfc5bf0d25 0xd2c21d480d88da 0xd8429d4ad781ae 0x2b6e31385c315b3)) (q (w 0x2b7631385b70d19 0x1ffe20c845d0ffd 0x285e283862d142d 0x1a4e2de84cb0d25) (w 0x114a56fc3db02e5 0xd2421b4ae18c5a 0x2b9611c81b095c7 0x264a414c62d1051))) (q (q (w 0x1b9c0cf49938692 0x2ba6283888295cf 0x21ea575c3490a4d 0x11ac4b44185830a) (w 0x29462588a5090f7 0x10da576c55511e5 0x21621dbc435076e 0x13ea577c3650aaa)) (q (w 0x106423044fb894e 0x18842a7863688c3 0x23ce2a488f295e3 0x18da579c1af11b1) (w 0xe8257ac6a10c3e 0x114c22783d7083e 0x188c231839110b2 0x13da42cc041008e)))))))) (q (q (q (q (q (q (q (w 0x18da57bc3e9096a 0x1fe4551860d0a32 0x1a3453386908a33 0x1fe607382bc8c6f) (w 0x272a533c2810bed 0x22aa57cc41908b2 0x33c4294afb82f2 0x2bfe1fc839295fb)) (q (w 0x121e24684870869 0x115e26484571065 0x10ea246c40109f1 0x2c0e0698b018692) (w 0x166a582c41d0869 0x10745714b07847a 0x2c2e28385229613 0x56a586c4cd09f1))) (q (q (w 0x60c27c415b80fa 0x2c462ab863c961f 0x1502414c4211051 0xd943118a5f10b2) (w 0x159c53b48598aaa 0x101c03e80a094ef 0x2c4e2e085f2880f 0x2b22581c4711605)) (q (w 0xb7431e4ac98692 0x2c5e20f8450962b 0x147a58cc0d1025d 0x2b9630b852315ca) (w 0x4b258dc4090725 0x83258ec187019e 0x3145844b1f83ae 0x2c8e19b82d09643)))) (q (q (q (w 0x19b2592c6a9107d 0x2c9e32685850d36 0x18e2594c6990c75 0x153c47c4b2b8d4a) (w 0x129434e87fc965b 0x2cc60eb82cc965f 0x23ea599c1870259 0x153c59548fb8c4a)) (q (w 0x2cd637681cc9657 0x5d211bc2370361 0x18ac59141758c56 0xb4c0d3889e9647) (w 0x2ce6034838a966f 0x2cee3ca80e705c9 0x1a8c1cd83fd0d89 0x1b163f882be87fb))) (q (q (w 0x9441898331135d 0x9fc13c89af843a 0x11441b78a6c967b 0x173a536c62d089e) (w 0x9dc2f94b3f84aa 0x2d0633983170b76 0xdc25a1c62f0591 0xe241c983df0086)) (q (w 0x2d1e313853a968b 0x150a515c62d1455 0x21025a4c5b70c4e 0x6c25a5c325064e) (w 0x147c11a8b4d805a 0x19b43088521169f 0x2d463528585107e 0x14cc29b82490391))))) (q (q (q (q (w 0x2d56283890c96a7 0x28f24b2c3fb12c9 0xe8251ec21d062e 0xaf25abc3f70802) (w 0xa8a5acc0e70fe2 0x107c545474f8e9e 0x3dc4284a8b8c52 0x2d76186866496b7)) (q (w 0x20c25aac54d16a9 0x2d7e30b88318946 0x17325b0c2290ccd 0xa822e6c25f07ca) (w 0x11225b0c30d16c2 0x2d8e07582bf007a 0x21825b2c46f0869 0x251a430c2d30522))) (q (q (w 0x5e427749478c5e 0x2da619982c696cf 0x111a4a5c94b0871 0x2db634b8b6b896a) (w 0x1442496c1dd1259 0x20b42234b6f8ae2 0x2dc602c8122905b 0x264a5b9c61b055d)) (q (w 0x189c46849938832 0x1c8420b4b758b6e 0x190c25e8916882f 0x23e4307893296ef) (w 0x190c25e867c96f3 0x29260e98a4896f7 0x10e25bec1130895 0xda42a04b7f8692)))) (q (q (q (w 0xd544824b8183b2 0x2e161da851e9707 0x1b12596c6211659 0x16dc5494b8781ce) (w 0x189416d863c9713 0x219618488649717 0xef45c6c23d0b31 0x22161848884971f)) (q (w 0x10e25c8c42d1571 0x2ec4854b938c26 0x2c563128b149217 0x24524c5c64d1315) (w 0x1d40954b9584ea 0x12661d38498972f 0x13fe204846909fd 0x28741e185fd1119))) (q (q (w 0x24b6317892c943b 0x20b25ccc297060d 0x37430c844b127e 0x12f431782c70592) (w 0x2e262a78b88927f 0x166a414c0f51051 0xef45834b9b8776 0x2dd634d8b74960f)) (q (w 0x2b22594c61f1651 0x11c45904ac988b2 0x2d7e2348b5e9643 0x1cf2414c4651051) (w 0x1884548473d88ea 0x24be310892e973b 0x2b3a577c46315dd 0xb8c5bc4b9f8c42)))))) (q (q (q (q (q (w 0x29262a98a4896f3 0x21ba3a5c4690e95 0x18244c8486f800e 0x287e1108a1e9323) (w 0x289a543c181150d 0x154c5a04a278c4e 0x14fc30585429683 0x150e032886e8a7f)) (q (w 0x280a2adc55b16a1 0x65441d486f874e 0x2d4628188a29407 0x19cc5078613152d) (w 0x36418e84b10cde 0x17dc2e083a0952f 0x1664103820306fe 0x87401683b9036a))) (q (q (w 0x8e421a8439055a 0x184c30a86510c9e 0xc744278a0f0ce6 0x57a103c4b101b2) (w 0x2814448437f971e 0xa8412082f10146 0x223c15f81f1054a 0xa82427c1c1050e)) (q (w 0xa1c42781f10446 0x3c152484f8382 0x7040f98287109e 0xd02427c1950a06) (w 0x1c4e39283418e26 0xa92507c7270c0d 0x14c0f94b8f8336 0xb6c31c4ba18386)))) (q (q (q (w 0x1cac3a146398c4a 0x1d0e16b88448e57 0x1122422c1c10d89 0x27fa5d1c41501c2) (w 0xbcc15d49ff8c56 0x22ec29a42f385e2 0x47a120c2430482 0x95453f424381ce)) (q (w 0x2e96315861c9177 0x2e9e204846909ed 0x48c09080a30e2d 0x2eae07084469753) (w 0x10e45d6c3750869 0xa3c15f4baf9092 0x2abc499428f81d2 0x171429f4aaf81a6))) (q (q (w 0x2ece2e286969763 0x22762b9889d1275 0x177249dc0f10015 0x2b0a5dac23f0492) (w 0xd2c59c4ac38bfa 0x1924260867c9673 0x1fb63f6867e976f 0x210238fc71f06b9)) (q (w 0x27fa5dcc4c10986 0x185c21c4bbb8d3a 0x13bc1d384ec977b 0x2e2e2b18b8a977f) (w 0x72a5e0c34b071d 0x1ce25e1c6c10de2 0x1ee224cc4990e42 0x14f239cc7b715d2))))) (q (q (q (q (w 0x2ba628381d70a9a 0x28ac1b282c50a7d 0x17d2497c555125e 0x1b1a5e2c239045a) (w 0x1ba25e3c05b0d6e 0x7225e4c19f0d82 0xe625e5c6f90dda 0x180c29a4bcd8602)) (q (w 0x223a5e8c2bf179f 0x57a5e9c1c5064e 0xa920b1c15d02c6 0x841044bd5832a) (w 0x18543364bd7841e 0x8f411d815e97b3 0xa8c00b8bc897b7 0xf142ec4bc98542))) (q (q (w 0x3b25eec5a70cfa 0xb4c45a40ed800a 0x12ec25b872497bf 0x2f8e197869697c3) (w 0x10ea598c62f1661 0xd2c0688be588e2 0x1fae32187ea97cf 0x2ba23fcc2870ff1)) (q (w 0x12f41674be98c5e 0x2fb62a3853c97d7 0x2fbe392871b06b9 0x147a5f8c1c103e9) (w 0x27e41f94bf38aba 0x2fd62bd884093f3 0x39c5fbc1c11151 0xb2455f82ca97f3)))) (q (q (q (w 0x2fee02c81f4957f 0x21d25fec67b0581 0x2ec5bf4bff8616 0x189c3474c01823a) (w 0x30161aa853e9807 0xb4238fc3010e3d 0x18bc2a288c99192 0xafc30286b8980f)) (q (w 0x14845a6851e9813 0x302e20a8606969b 0x303603c8353005d 0x111a607c3530a49) (w 0x11c0f14c1181d2 0x3d4062812e9827 0xac056800a81eb 0xa4416a8aae8057))) (q (q (w 0x39c4db86b8815b 0x89c1158510936f 0x305635e8a4e955f 0x24ae1ac80eb1255) (w 0x16d62da86ff0e99 0x149a60bc43f0c0d 0x21020fcc1ff03f2 0x65450341ff8b4a)) (q (w 0x190c3314c198ae6 0x30764d185de9837 0xa9a60fc4931251 0x29343404c21831a) (w 0x3096067843a9847 0x309e05f80bd1505 0x143a614c99f0df1 0x2f32546c513151a))))))) (q (q (q (q (q (q (w 0xa241504c2b817a 0x30be06e8446985b 0x30c625f85ab0cf9 0x107414c810311dd) (w 0x70c1ac896291df 0x30ce00b85128387 0x111261ac46909f1 0xfca61bc3c31586)) (q (w 0x9140fa43f380b2 0x1be40df86bc9873 0x2b262588ac89877 0x11f6322847d0cc1) (w 0x268a61ec7f10549 0x30fe27684ef0926 0x310607080e50601 0x310e323830b0cc5))) (q (q (w 0x3022622c2231081 0x311e0738037006a 0x1762624c6f50dd5 0xe9e2bc8661074e) (w 0x1762624cc490395 0x4ca625c9a30af2 0x35c4734c4d8046 0xdf41bb852691cf)) (q (w 0xdf60dc82c086ef 0x14d2627c4a70875 0x168448b8c518bf6 0x1aec381831098a7) (w 0x1c0e24a8a548623 0x30252ac4b70731 0x24aa35bc6b70d9e 0x93429a46cf838e)))) (q (q (q (w 0x11945cb492b848a 0x315e0db820a98ab 0x316602980e5023d 0xdc62dc03d03e9) (w 0x133c5dd4c5d86ba 0xc041ac84489777 0x15e42ef4c5f9882 0x318e1e5893698c3)) (q (w 0x1e9c3ca8bbb0f65 0x7dc11f81cc98cb 0x130c63241cd83e6 0x31a601e81f298cf) (w 0x2a1a635c7050655 0x2c8a636c00b00be 0x31be3ca87b30522 0x31c63ca89ff0f65))) (q (q (w 0x2102188c2230621 0x1be2639c357037a 0x25744364b35966a 0x7842a0495d98a6) (w 0x190451782ca98eb 0x3c5124c778c12 0x3c00b81f6944b 0x31ee2a88b4898f3)) (q (w 0xe62132c2650df1 0x63c3f346498c92 0x164c29247e7850e 0x1f9e0ca87e698fb) (w 0x1a0263fc0850099 0x2d1a640c64b05e2 0x2d1e2a385b70a0e 0x181a641c7230a09))))) (q (q (q (q (w 0x18ac16845058a0a 0x9b413386f8990b 0x32261978c84990f 0x149a132c26b04c9) (w 0x30b2135c5850aba 0x17fc3304c2d8616 0xc24610897a9917 0x31a241fc585107e)) (q (w 0xcc0f9497b806e 0x25ee4bd84490072 0x8da610c6a90f4d 0x1a743d34025804a) (w 0x5d43ca42378f66 0x27fc3ca41758c9a 0x70433c8a0e98d3 0x14e2507c2bf057a))) (q (q (w 0x16dc5f64c8d837a 0x14125f6c6270a0e 0x147a282c6770b42 0x151c28f46778c22) (w 0x26c607489b0991f 0xd72648c5930361 0x141c6474c938382 0xade15b8606991f)) (q (w 0x4b264ac0a301d9 0x199a49dcaad1276 0x25c2492c997124a 0x166264bc249048a) (w 0xef633883bd17b6 0x57a64cc15f102a 0x193464c43bd877a 0xd542244c99863a)))) (q (q (q (w 0x24962b989249937 0x149a64ec28716c5 0x327e2af81a30b12 0x16fa4beca7312f9) (w 0xcbc34845bf8672 0x28145a94a738c56 0x328e03c802e9943 0x2c2a652c5ff0541)) (q (w 0x11d45cb4b0b8a9a 0x189c19c8bb2972f 0x329e32f85da9767 0x2c2a654c5730a29) (w 0xcbc5444cab834e 0xc5c13a80969513 0x1e40ab815f02d2 0x1460288120812f))) (q (q (w 0x5a613b827d0439 0x56403d813d0439 0x2f7a0acc31702be 0xcb410e4bdf834e) (w 0xfc43ac432d8666 0x135426e83a0995b 0x744046804c995f 0x32c611a8672811b)) (q (w 0xe82659c18d0a21 0x3540054cb58b22 0x16dc13e85f2996f 0x253410e4cb98aa6) (w 0x243265dc317129b 0x32f62ac8b310c32 0xa3c4d882450395 0x424081800a997f)))))) (q (q (q (q (q (w 0x330e0b4820e9983 0x19fa662c1090015 0x249c5744cc78b52 0x330a574c62f16aa) (w 0x32f4598837b052e 0x176a65ec56b03ae 0x161433b4cc38b52 0xa9233bcaa50abe)) (q (w 0x1bb43924cc9833e 0x2cca666c1c91997 0x249c29e4b3381f2 0x3346115830e999f) (w 0x17340b84cd3849a 0x206040815499ab 0x18f412e8cbd124d 0xb1c2ab87e9121a))) (q (q (w 0x32f631282cd0c32 0x14f266bc1a31189 0x12741d045bb8b76 0x9dc0e8820e99b3) (w 0x336e073811c83a3 0x13f266ec4cd0741 0x133c3c8866d076a 0x276266fc64d0d3a)) (q (w 0x1aa455249d980ba 0x338e2c9821c99c3 0x166a45ec8bd1205 0x330a672c5210772) (w 0x18845884cc393de 0x276613d89d89623 0x339e25d83570895 0x1694674c1c50a69)))) (q (q (q (w 0x2fd62bc8bf499d7 0x33b624e84a90741 0x33be2ef83c70bb5 0x149a678c5c90d2d) (w 0x1112679c587068a 0xf541b84cf586aa 0x14fa67bc38f0726 0x173434b4cf98b3e)) (q (w 0x182c29145cd82e6 0xb1c34487e899f7 0x2cc62ab81d71662 0x2c7a67ec0350a6d) (w 0x9144f44b1f8a9a 0x1fe467fc2bf13d3 0x340e4d184ea9a03 0xb42554c1791551))) (q (q (w 0x75c5748d058666 0x342625a87f09a0f 0x342e02783550719 0x83a2b1c5630c71) (w 0xdee0eb890d06f6 0x2f361ac83571799 0x341a67cc35519f1 0xce44684d078c5e)) (q (w 0x3102468c6270b8a 0x1544694d0d80aa 0xa5c2dd821c9a1f 0x18bc19682d10c32) (w 0x292418b81648b77 0x3941ac891282cb 0x344618b866e9493 0x7da3f3c1930fcd))))) (q (q (q (q (w 0x15c439a4d1384c6 0x326c29d4d158ce6 0x18842aa88fe9a2f 0xf8c1f2816e9a33) (w 0x3744ae416f8b8e 0x5e4457495d888e 0x2dc60bc8b70915f 0x7340fb86ed190d)) (q (w 0x34762aa89069a37 0xe8268fc9170f55 0x348e3c88d218c9e 0x219615388650e65) (w 0x2e52692c5b90a7d 0x8d40d84d2780e6 0x34ae12f848a9a53 0x324628f8c910a45))) (q (q (w 0x14f2696c0470a81 0x6a45854d2f8b8a 0xd8429f434d869a 0x87469585409617) (w 0xb0e14b82c30fd2 0x32e2692c3611a49 0x22dc6974cb98b1a 0x228245bc627043a)) (q (w 0x163410e48a1868a 0x194451c86731a57 0x17ca697c66f0c22 0x24522f9c58d045e) (w 0x16e456c427984f2 0x2e665cc821c922b 0x205a67cc1b919f1 0x6e429f43318662)))) (q (q (q (w 0x194451c821c902f 0x151c55b4d318c22 0x34ce1fd8098956f 0x27fa511c32d1445) (w 0x188468e49ff896a 0x34d619686c29a3b 0x34d419686190585 0x34de07c81308587)) (q (w 0x2e62671c65119c5 0x2e663388593065a 0x148a69cc7e70541 0x48269dc0230042) (w 0x234418b4d3d80a6 0x338c3394d3f8cde 0x3412671c3170cde 0x32c44624d0583ba))) (q (q (w 0x171449648c58b26 0x7fe2d181fe9963 0x12cc202807d077d 0xa82259c591068a) (w 0xb0c5114d41831e 0x18bc28388c519c6 0x288e3178d048587 0x3492679c55d19e5)) (q (w 0xeac38b4d058aa2 0x3d622e80f49a4b 0x245222ec62f1471 0x18ac5f149158aa2) (w 0x2f8e25d8c669473 0x5ba598c2db1661 0x15641bd416f8b86 0x9060e2824086f7))))))))) (q (q (q (q (q (q (q (q (w 0x32fa633c61518ed 0xf1461b40038006 0x5962a98164986f 0xe0c1c081d10b31) (w 0xa4c10e84350772 0x2b4c0038239036a 0x19c430d84390a3a 0xacc25882ad0c2a)) (q (w 0x81a0e8c31d01b2 0x6044ec4207952e 0x2a5e18b8b9893b3 0x2caa04bc181012d) (w 0x1a9c68e4ad38c42 0x19cc3288d2a9657 0xe325ccc3170cde 0x2d142f84c7786c6))) (q (q (w 0x14fc1ed85ce968b 0x764026808d0722 0x18c1c8408d86d2 0x32fe0df8bee87b7) (w 0x347626e85c312c9 0x269a695c1930549 0x13c1c649a7863a 0xce46784d438242)) (q (w 0x22c6994cf189ba 0x15242e18a929a67 0x171c5484a938a0e 0x10346934a918742) (w 0x35163528af09a4f 0x150240cc61f1031 0xfdc5864d4799ea 0x182c30c82ca961b)))) (q (q (q (w 0x141c5a78ab69a93 0x2d3e1b4800a956f 0x1a6c5ba8cb9065d 0xb44191868296eb) (w 0x150429f86190b3e 0x2234223835501ba 0x19ba65cc4bd0c5e 0xa5c45b4d4b8c22)) (q (w 0x75c1978b430c32 0x353e12e8ae89a9b 0x21926a8c3cb17dd 0xa2c1524865832a) (w 0x23b620e88ec9aa7 0x241a6aac0e5088d 0x1f2c3df8d578d4e 0x19a40148abc8f97))) (q (q (w 0x229428f8c910472 0x141c334c3491106 0x156a55ec5490c42 0x156e6a285851722) (w 0x11a464880291545 0x141c2a583491106 0x161455b8b249723 0x186c4a34ab78a8e)) (q (w 0xd841a183a0964b 0xe441c9847b1923 0xc0427783e91346 0x48c027805300ae) (w 0x15540ca8d53097a 0x193c4754d5988de 0xd2c1a1800b0742 0xe441c9836906c2))))) (q (q (q (q (w 0x11bc2ee83e91372 0x22940ca86a50f5a 0x15545ce859f0c42 0x356e5688b4e9373) (w 0x193c20d854111d6 0x101453f83a103ba 0x1a942378a7d07b2 0x29f63108555114a)) (q (w 0x255a47ec0c911f9 0x2e744dc8a7d04c6 0x204425e8afb0eb2 0x5dc35287ad0cb6) (w 0x155445288fd0962 0x31fa4abc46f0c42 0xda408489b980be 0x2b440058a7d83c2))) (q (q (w 0x12c447e89570c2e 0x2bec3ac846f1ab2 0x1eb432d8811097a 0x18842aa88a50d4a) (w 0x235417387a90f16 0x22924abc6210aaa 0x201c6acc6210aaa 0x1de455e865b12ae)) (q (w 0xa421d48078ed2 0x2af61a988d912af 0x34ba403c8070f5d 0x319a6aec62f0aa2) (w 0x26043fe4d5f897a 0x152c46249818c9a 0x21943d48d350a0e 0x1e2c177811d01ba)))) (q (q (q (w 0x24fc3d948c58c66 0x338c0ee88d10666 0xbbc25888650f52 0x1e543bc86330f16) (w 0xe0456d48d1900e 0x35c56883a10872 0x165c35988c10016 0xa640f087df0b1a)) (q (w 0xb1c18f86150c36 0x18bc3618d490596 0x209a18fc63305de 0x19c21c0c6151abe) (w 0x163669a83170b1a 0xc7c19b83810d66 0x85c46884b109c2 0x47406e82ef1a6a))) (q (q (w 0x16321c0c8070c66 0x2874277458d9abe 0xe061c087948b2f 0xcdc359858d0f65) (w 0x138469a831f042e 0x1b0e31984b105de 0xd2c18b8b250871 0x2c03c80d702be)) (q (w 0x12c436181090206 0x5dc31982ef0eb2 0xa2415246c382f2 0xda44dc48279a36) (w 0xf2c38f49b983c2 0x23443618380964b 0x3b21c0c795100e 0xe043b440ed92f6)))))) (q (q (q (q (q (w 0x1de425888c48703 0x1aa434d87c68d87 0x234606b800a918b 0x1d8c4dc874b11e2) (w 0xcdc18f49b98d66 0x12c446289b9106a 0x1fc1df431f8c66 0x131c1d085710686)) (q (w 0x1ea427c8b0d0e66 0x11a45c8840b0312 0x308435987591a6a 0x12c4177831f0cea) (w 0x2e443d4407f8c66 0xa9c3d3831f832a 0x37402c807f0612 0xe043bc86c30246))) (q (q (w 0x4743ca878b100e 0x1d441918cc680ff 0x19b418482cb0c82 0x164c3d6894917b2) (w 0x219410f87a9156e 0x1e9c63284a51a6a 0x1b0e317863305de 0x209a0e6c1930399)) (q (w 0x1e9c61087ad063e 0x14a462c83810d86 0x201c06e807f022e 0x12d461e431f8f16) (w 0x102c3d484f9032a 0x1d6425284691722 0x35c0af46c38f4e 0xe04361480780f2)))) (q (q (q (w 0x47c02c807f02ee 0x10444e546c3863e 0x13e425a87ef088e 0x1d5425284690816) (w 0x47c02c86c30f1a 0x1fc0bb8381063e 0x5ca03fc7950ef2 0x152c441431f8116)) (q (w 0x8842ef43818a0e 0x1fc3b442218452 0xb6c5988cbc80ff 0x8e40db46c383ae) (w 0x23520dbc20917ae 0x18bc2ab875585b6 0x209e59f820a8fdf 0x2c8a129c2530439))) (q (q (w 0x288c49348b19162 0x352c30a853d121a 0x26e60eb862f0cde 0x186c14c8d5b1219) (w 0x85c62b4ab78c32 0x9c5c94b31967e 0x35c1bf815f0ce2 0x25a013c4a50306)) (q (w 0x12c46ae409781ae 0x1ecc4448cb886ff 0xc24444c78b0f4e 0xdfe0eb8b7506fe) (w 0x14f44d188131a95 0x89c2cf85a90dfe 0x17f420982a50cfa 0x12f465c8c810c0a))))) (q (q (q (q (w 0x1e9c31787b31112 0x3422409c98b0f16 0xcbc644869101ba 0x193414284b11302) (w 0x204c18488890546 0x18bc1bf878b0f5a 0x8cc3ef437f83ae 0xa9445b818d0416)) (q (w 0x75c1428619052e 0x8cc10548138c9a 0x204c59148898472 0x6a446c481383ae) (w 0x1fa44644b3f8a0e 0x19f4191859f0a7e 0x12f465c85fd0fc2 0x32b441e48c98c5e))) (q (q (w 0x634105826304f6 0x186414b82a5116e 0x3740278b23050a 0x196c50a811d0246) (w 0x75c46487b30c9a 0x23c40338812907b 0x2c03380969027 0x204c04bc1090206)) (q (w 0x20f40bc87590962 0x204e0eb88c90f66 0xc5c2e282751289 0xa1445881790eb2) (w 0x1ecc40983090546 0xdfc3c587a71192 0x209a1bfc07f03ae 0xa94486818d07be)))) (q (q (q (w 0x75c14286190fd2 0x14fc2f488ba8fd3 0x12d41aa820b09fa 0x47c3f88449009e) (w 0xeb45dc44fd8c0a 0x231c66385130a22 0xa762ff8603053a 0x1fa4415806f0015)) (q (w 0xeb631786190532 0x17ca2f4cd4f17d1 0x18bc2dd82d11172 0x4740bb84fc8b77) (w 0x17fc0c685bb01ba 0xc2415182a7050a 0x75c31786a91a5e 0x333c4c844fd9776))) (q (q (w 0xa94144829c8b77 0x18442dd429d854e 0x9c032800a8b77 0x19c4119820b11e2) (w 0x1d3a2f9c4a503ae 0x13c663811f01ca 0x8bc151820b0bfe 0x66c2dd85f30612)) (q (w 0xcb410f829d031a 0xb4451187a90646 0x1eb40eb862f1a0e 0x2eec25284fd075a) (w 0x2f8c01b871e843f 0x181414587f10892 0x2cfc01383090546 0x40c08f800b001a))))))) (q (q (q (q (q (q (w 0x13f410f80dd0212 0x1294270852918ca 0x9e1bf807f0f16 0x87e26084131349) (w 0x9e03f8559004d 0x1e5203fc323060d 0x1b5c09c4027804e 0x424032808c853b)) (q (w 0xa24151408d8ab2 0x9e0138768860f 0xc8c2a286191685 0x20b43f083550b3e) (w 0xdfe31784470896 0x1f842cf893d0889 0x30144db43ad8d06 0xdf407387ed0b3e))) (q (q (w 0x10545e1437d81ce 0x89c1788c4889fb 0x90c43a8245188e 0xa1c41d87f9057e) (w 0x33e441645bb81ce 0x1a0e45386c50be7 0xa1c41d8a2d0b75 0x14a4121878b01ce)) (q (w 0x56c2cc4027804e 0x9d410e8a3d027a 0x32446d413d84f6 0x1d3e3108d5682b7) (w 0x1b14223832709f9 0x34fa27ec0e716b2 0x39c34147e98962 0x18845634683897a)))) (q (q (q (w 0x9e01387689027 0xafc413c03d0895 0x12c4688483d81d6 0x22de0e98b989163) (w 0x2c0245cc469130d 0x129445c88bb88d2 0x2ec2528ba7118f 0x261246dc4b5004e)) (q (w 0xdd421c493d8962 0x18443098945921a 0x326c48649858ab2 0x10e45de8c410822) (w 0x1e441d183430732 0x12c449e8559130a 0x185c5d68bbc927b 0x5945cc845d130b))) (q (q (w 0x596258862f0aa6 0x97c4dc81450585 0x2fa457485e91982 0x59449e854d167e) (w 0x130c46d87990962 0x2ec21e84b50982 0x51601380bf0cea 0x18543208a43180d)) (q (w 0x97e3208a2f0c22 0x20ba161c0bb1171 0x2d545f483550b3e 0x129445d82c2905f) (w 0x13fa46dc0270176 0x236c27fc4a50306 0x15642088d4691b7 0x1e441dc8439177a))))) (q (q (q (q (w 0x20bc49ec4b10cda 0x18bc0eb825f02ca 0x9c05d88db0f32 0x6543a94145828a) (w 0xd3e1a783a082cb 0x9c27f8b910585 0x24f20a2c1450f4e 0x75c12f88c90a9a)) (q (w 0xb0e3ca84bd0c5e 0x6da3a9c1d71191 0x2e6445b858504ee 0x154c17584b11682) (w 0x2ec16185530ea6 0x22c20dbc145004e 0x12f412f893f0666 0x10e4081873e8587))) (q (q (w 0x774458861318ce 0x12c425e82c303c2 0x6dc17787950176 0x1d4a0a2c145004e) (w 0x2343a541b78aa6 0x23633a80bb08d2 0xbac45d85430e95 0x1acc25280bb011a)) (q (w 0x23601381450cea 0x78438f890510d1 0xb0e20885290062 0xb0a199c0bb0e95) (w 0x106c19983a10782 0x11a421d89690686 0x129405e80bf0176 0xbbc01386750d66)))) (q (q (q (w 0x308404681450f2a 0x6dc3ca408d828a 0x6de33a84e10d66 0x31b2161c0dd0b19) (w 0x56c4038cbb0462 0x1d644de840d02be 0x22ba118c3170962 0x1de425882310586)) (q (w 0x2ec2a888c903ba 0x1e5433a84e10d66 0x2340db82ef036e 0x2c92046c027028a) (w 0x484225882d00a6 0x6de0728d3c828b 0x97a118c08d0f15 0x11a43d3425f83ba))) (q (q (w 0x104445388530587 0xc9c5e18b63007a 0xa1c07387f9057e 0x193c20d88be8667) (w 0x19ec0a2458d8962 0x8ac0fb85db0232 0x1af415086fd190e 0x1eb40df87e70d82)) (q (w 0x1fe415f8327064a 0xa1c07380bb0666 0x51629480bd017e 0x1a0c018874b0f4d) (w 0x14a40f385531786 0xcce61084fe8063 0xf2c62e47538f4e 0x1d4c25e844b105a)))))) (q (q (q (q (q (w 0xa8438c86fd0446 0x6fc3f380050d82 0xc9c19280310ef2 0x39c29487f9057e) (w 0x2fc05e8145050e 0x8c4013878b0176 0x1b1441384fc8063 0x1d543cc414581ce)) (q (w 0x8c62ab874f0c42 0x12f4223841116c9 0x1b0c31c42318462 0x8c406e87950aae) (w 0x1cfc21d42318176 0x8c401344fd91fa 0x11bc6a242318062 0x8c625882308c73))) (q (q (w 0x1a9c23588f3130d 0xc401380bb0f4e 0x19b419e894e8d87 0x11746988501177a) (w 0x12c45cc87cb042e 0x1a942a782e70ab6 0x18cc05d86c315a6 0x8c401380310c42)) (q (w 0x104423788528ab7 0x1c6625e80bb088e 0x78405d84b109f9 0x13f62aa846f1192) (w 0xe4c21a83690e81 0x1d062aa846f0722 0x185c20e882b0015 0x1d0421a843b0046)))) (q (q (q (w 0x8e310855508de 0x13f43a0c2e7158d 0x8c40188621004e 0xb9c46a42318ab6) (w 0x1b0c073871889fb 0x18e411880270062 0xf641d040318062 0xdcc63a800a8463)) (q (w 0x8c1a58617083a 0x1554310843b086a 0x156e34e88c686e7 0x2ada34ec64d0fd1) (w 0x2c8c30c861b128a 0x1eca361c1d70ab2 0x2ec01887a70ab6 0x1a743e3455b804e))) (q (q (w 0xc42ad88c509fe 0x156e01887b289ff 0x2ef42088b831219 0x424005834b0872) (w 0x12c42ac86c30206 0x251c0ac46c38176 0x78439f84388e33 0x23c442582c70c36)) (q (w 0x1c623a7c3370962 0x10e43ac89bd0c36 0x2c3bc834b115e 0x37408181090962) (w 0x2ec36182ef0e9e 0x1b0e2ad802709fe 0xc5c3ef88890b31 0x2dfc1ba83431762))))) (q (q (q (q (w 0x12c4326843910a6 0x10e442983830ab2 0x2e340ae43758962 0x2c18b813b0fbe) (w 0xd2c1a1854303a6 0x193421c8b7f06ea 0x9145e143758962 0x1fe420882bf193a)) (q (w 0x14a43ca8375050e 0x1e521bac1e705d6 0x2fc05d837501ce 0x311c5e34375817a) (w 0x10441a184388707 0x17145d98b6d195e 0xc8c3ac89bd02b2 0x1de407387f9115e))) (q (q (w 0x193405d83750f2a 0x9c27f84b10c4e 0x1a721bac6c30ab6 0xdd61ba855b0d36) (w 0x2ec258846f06e5 0x29fa1b9c02706ea 0x106c1a18d171522 0x214c21d84110c2e)) (q (w 0x18842ab846f0046 0x18843a080e70962 0x1e8c01380bb06ea 0xdd431c803106e6) (w 0x9c34c8d58804f 0xdce3c5802786ea 0x13041bac413088d 0xe840c18b0c89ff)))) (q (q (q (w 0x156e20a8c108a87 0x5621b9c3730ed1 0x105422346c38302 0x1ada38cc6b7192a) (w 0x6ec44747418146 0x33c1b9474f864e 0x15141f2804c8ea7 0x18c1a183a106da)) (q (w 0x2a026c62f03c2 0x129402683e597ce 0x106c20e86171546 0x1d4c07c846d12d2) (w 0x262026c7a706e6 0x61c5cb4755810a 0x134174875306e6 0x1361b9846d163a))) (q (q (w 0xf92118c3b10461 0x13425280f101ee 0x91437f404d86e6 0xa3c4d8855b141e) (w 0x280c3f3841501d2 0x20ec43a8227050e 0x3de07589d281d3 0x1412074c28701d2)) (q (w 0x26c40df84410d82 0xbcc5188c81057a 0x280c0c980e9064a 0x1e9a074c2871076) (w 0xc2439d404d809a 0x1efc2b881648763 0x26321f2caa50cda 0x219439d85058176)))))))) (q (q (q (q (q (q (q (w 0x1cec48582a68ea7 0x1bfc51b47cb832a 0x209e143887e8fd3 0x1c5a417c2e30f15) (w 0x10ca425c2a70516 0x222624f88698836 0x22c240ec0f91039 0x19342c58caf0b7e)) (q (w 0x183430d82c88b17 0x180422245bf886e 0x14162828734916f 0x231620886011295) (w 0x1e4a463c0e7115d 0x183457e48db840e 0x242e2b388a4920b 0xd3a486c23f04e5))) (q (q (w 0x19de55286770c9e 0x10b41a7864f1549 0x16145608ab90b72 0x184c1f2442d9a8a) (w 0xcf439a43e58ea6 0x184c2b884390e6b 0xc243378673127b 0xf9643280bb07ca)) (q (w 0x184c3018b6f1541 0x654252875310fe 0x252449e866e927f 0x219405d893f0612) (w 0x2ec41f493d894a 0x131456e483f8872 0x2a8c0168932927f 0x11b414882d5015a)))) (q (q (q (w 0x2c4c10e40ad81a6 0x18443288cd702d2 0x1d220b4c55f0b0a 0x5a433b42d58dda) (w 0x157e23889ca82d3 0x1b3c675828d1121 0x281c0cb82bf051e 0x65e07381c10a06)) (q (w 0x19d4503819118ca 0x22460e088d68cef 0x171c0ef836d0a89 0x10445b5899c83bf) (w 0xc8c05d84390c1a 0x151607387f910ea 0x2ec08e817719bd 0x319245cc4a51172))) (q (q (w 0xfdc27b48d78cea 0x100427b494588d2 0x24f43c5440188d2 0x129428c887a927b) (w 0x132c65a451988d6 0xc9437e487b965e 0x1e36103878c9293 0x156c35b831118f1)) (q (w 0x3dc25e874f1902 0x12c41f24311850e 0x107455343e58efa 0x34524a5c4350256) (w 0x2efc27687170922 0x26362c587b2929f 0x28c4a787170761 0x2ec462844712f6))))) (q (q (q (q (w 0x2efc276849110ca 0x2f9c4a543b1832a 0x44c3b4894b88e2 0x2ec462844701ba) (w 0x12c40bb819510ca 0x252a1d8c4bd0762 0x1e2a462cbe71002 0x1de41d8894f840e)) (q (w 0x1efa1d8c7a9131a 0xec43c683b107ca 0xf960bf88c48763 0x23121edc47107b5) (w 0x12c4462478d819e 0x33c4a5498d819e 0xc9469c494b82fe 0x264614380f70ab6))) (q (q (w 0x2a943098349107d 0x28443f3483f929e 0x156c4c882a101ee 0x12c441f4991850e) (w 0x11c457143b18762 0xc240b287a8907f 0x5963bc878b0ae2 0x1f343c487530f25)) (q (w 0x1f362af83728f27 0x1e0c1d089170f02 0xc243a987a88f03 0xe843e6878e8ea7) (w 0x12f433e87810ea6 0x184c320864f0f26 0xc240b287fd0cda 0x1e2a0b2c3b1040e)))) (q (q (q (w 0x1e4430987790ea6 0xec40b282070736 0x44c00c80ec82cb 0xa9c302828b0fe2) (w 0x264439d819510fe 0x596258816481db 0x184c4a7850510c9 0x1ea4339866f0ae2)) (q (w 0x5960b287790962 0x1c42088cf50715 0x29ca282c55f08e2 0x1ada3a9c795195e) (w 0x3dc5fc81c1051e 0x1a743d540f7850e 0x21d451280f68d3b 0xc743c540f78382))) (q (q (w 0x3de07b869c8f03 0x3da34ec55b0d6d 0x260432687530612 0x1ecc3c087fd0b22) (w 0xa0e117828281ef 0x3da35bc6270f55 0x262c3bc81650962 0xbdc19440f78f66)) (q (w 0x286a17bc86d122e 0xd8c1d047538c82 0x2f9c444838b0016 0x11c40388b210a0a) (w 0x17f44ae45058692 0xbbc3d58783922e 0xa6c4c8879506e6 0x12c44a5478f8c66)))))) (q (q (q (q (q (w 0x1e3c3ca80f90f27 0x1eb418484bd1322 0x1e3e1d880f70ef2 0x20fc0c28411185d) (w 0x1e3c3c0418588e2 0x264418880e88f1f 0x77c1d040e9897a 0xc460e08c5283bf)) (q (w 0x2b623e6c04f1a25 0xe843d5859f0a96 0x190432789170cfa 0x19bc6a585910c12) (w 0x1ff627684910ce6 0x97c3ca80e9129d 0x194448b821d0f56 0x19cc33785930c82))) (q (q (w 0x3a608884bd0cb6 0x1c404581510309 0xe841f483f10eb2 0x124424f84ad09d6) (w 0x12f43fe817701d2 0xdcc3208d1e81d3 0x3a425882070cde 0x1e3c3bc87ad097a)) (q (w 0x3a60b283b101ee 0x1e3207bc1c117a1 0x596258815182fe 0x61648b875312bd) (w 0x2e1a074c0e90f4d 0x1bbc384425f97fa 0x91407382f70392 0x2484436882d06b2)))) (q (q (q (w 0x282a1d8c5a113a2 0x36464c46519a1e 0x3743c9466f8962 0x287424c8413088e) (w 0x12f45df84ed09de 0x3a432d85d3142a 0x28344dd467389c2 0x19cc0bb898c8ea7)) (q (w 0x1cec69282a68ce7 0xd0c1df478d832a 0x30c4fb83a10ae2 0x26f40b08b7107ce) (w 0x1a540af815d02c6 0x1e043c580d913ea 0x57625887690f52 0xc2463389bf140d))) (q (q (w 0x2343c682ef0f56 0x1e540ae829b032a 0xec06e80e701c2 0x2234223859f06aa) (w 0x26ec23d8413176e 0x13b427783e9143a 0x1da425e8633177e 0x196c50a87a90ce6)) (q (w 0x138407487790ba6 0x1e044ca878a811b 0x319c3ef415d8962 0x2c3ca85710212) (w 0x56c403884f140e 0xc417783090f56 0x57414d819501da 0x2340bb81790eb2))))) (q (q (q (q (w 0x12f433987690962 0x196c2e98a150f52 0x1de427080e90c66 0x21fc425873a8063) (w 0x12c41de408d832a 0x58602b8c4081db 0x58e2d183571011 0xef625880d9134d)) (q (w 0x281c1d285d71451 0xdcc0ca87ab16a2 0x1c440bb866f02ba 0x26ec37b84ed09d6) (w 0x18cc35987ad0cb6 0x138407487790062 0xdca1d2c1650ed2 0x13bc3d581770cde))) (q (q (w 0x2f522ebc3eb02c6 0x248c5a882850e2e 0x1e2c1b982ef0f56 0x26f2142c76901c2) (w 0xa1433781771156 0x104c22284470076 0x1de42eb8675074a 0x138407486330d66)) (q (w 0xa1601881650f5a 0x5dc3a9819502b9 0xe541f68bbf09d6 0x1eb435985d7050a) (w 0x1de40b286330cb6 0x1ea401884e101d2 0x1f7c184808c850b 0x1eac50381c30ae2)))) (q (q (q (w 0xef40ae8373032a 0x26ec5548759137a 0x19343b484b70976 0x196c25e8a150d66) (w 0xc43bc8165050a 0x57627080e90c66 0x65c1de83730f55 0x9bc0ba8759137a)) (q (w 0x17642ef859f04da 0x1da40ae83ed0aea 0xc40b286330d66 0x12f450a84b50ef2) (w 0x1384074865b050a 0x12f42cb40318f52 0x21b412282f682bb 0x6343e6419798a6))) (q (q (w 0x157413585f5071a 0x11142cf83550692 0xfa424c8413176e 0x12f42cb84ed09de) (w 0x196c2e98585142a 0x1de401884e101d2 0x19f412685b2850b 0xe562fe87e105ef)) (q (w 0xe4a1d2c5050eb1 0x26f421143bd8a96 0xe843ca84dd0116 0x1d643b484b301ce) (w 0x111c06e83a50d66 0xfc424c847b0826 0x18cc32d8a1507d6 0xe961f4849109c2))))))) (q (q (q (q (q (q (w 0xd24211c4711849 0xe9433a86b28a0b 0xa1431984ed09de 0xe9627080e90062) (w 0x110620884411801 0x1b0c04f825512c9 0x112405d804f06aa 0x16ce045811d0242)) (q (w 0x39c0b9868902e9 0x22c22085b301ba 0x26f41f484b30742 0x163455484f10eb2) (w 0x1acc3b489bb0962 0x12ec25b8a1502ca 0xa141d284b5097a 0x138407486330cb6))) (q (q (w 0xfec2d941738062 0x16344de80e70742 0x1da43ac81750882 0x9bc2cf85050d66) (w 0x12441d785df0bb2 0x28542e983ed09e2 0xe8c5df84b5097a 0x3a4319865b02e6)) (q (w 0x5ce3bc803109c2 0xd2423884b11849 0x172454b42858062 0xe84326879502ea) (w 0xe962588caf0b1a 0x2a5c338814f14e1 0x103428f8611177a 0xe9435985850aba)))) (q (q (q (w 0x12cc25883490f2a 0x1e2c5fc87aa829f 0xad417681d106e6 0x1da40bc8759029e) (w 0x3a431982850ef2 0x5cc0bb803109c2 0xd542218d428063 0x5ce1a48be4829f)) (q (w 0xe4a142c5a1176d 0xd2423880750aca 0x11062588b26874b 0xafa259c69b0b15) (w 0x1a6c6344505902e 0x185c45045b3896a 0x175e37980028b93 0x196c50a858b0f59))) (q (q (w 0x39c3b4458b8cea 0xfac4dd8413088e 0x196c27784ed177e 0x83c28788208cdf) (w 0xafc02781b90a5a 0xbac3d580e70242 0x177c2ec82630ed2 0x13c44dd83af0756)) (q (w 0xad40f386330cb6 0x2f41c1450f86e6 0x39c08e8121017e 0x12dc28783f10ed2) (w 0xc40f3866f0976 0x5942c582870536 0x17641d789ba8707 0x1eac29883570a1f))))) (q (q (q (q (w 0x21d2296c65b09d6 0x1c3405f832b05e2 0xfb44d18bef179a 0x111c209852d07d6) (w 0x19d441e855b0896 0x9142c5829b06e6 0x1fe414380e7057e 0xc02296c1650ed2)) (q (w 0x21d4337c0bf017a 0x19ce386832b05e2 0x2640b881470d85 0xe841fd808b172a) (w 0x1cc33983990746 0x1d6436784b10b1a 0x12d425d84b70f56 0xafc19182450a5a))) (q (q (w 0x1da40bc80e70ff2 0xa1c1b9838302ee 0x19d40b280310536 0x14c435b86968133) (w 0xebc3d685d90b3e 0x13c424889bb102a 0x26f20a3c64d0cb6 0x218c50980ed1552)) (q (w 0x1e2c2588207102a 0x12dc191814709c6 0x26cc22484b50976 0x30c20a855b051e) (w 0x2ec0078c470f02 0x39c326811d0242 0x3644318c9881db 0x5dc3c0878b0962)))) (q (q (q (w 0xc404c876901da 0x143c278409982ca 0x51e25e87b281db 0x16ea1c1c1650ed1) (w 0xf2c298871f017e 0x20b43d943af807a 0x156c01881e7075e 0x236a1d7c0e70896)) (q (w 0x72a287c65b142a 0xf2c298839505aa 0x79c1d7850f105a 0x112c01e84470062) (w 0x1c7437842d581ce 0x2b0c48b81cb06ba 0xf42fe82d50f66 0x1b142258447048a))) (q (q (w 0x26401881e716b2 0x2640a3838301ce 0x15941a4838c8133 0xc6c5448314828f) (w 0x72e315829105a6 0xb56300843f0a65 0x48420a80bf178d 0x112c1ac8447023a)) (q (w 0x2a1c18b813c872b 0x1d640338147172a 0x12441aa89bd11e2 0x32821d7c0dd0ba6) (w 0x111430084131996 0xfc43ca8395075e 0x2efc1f4858b07d6 0xc40f384ef09da)))))) (q (q (q (q (q (w 0xe563c583830132 0x1c2400287290ca1 0x181c14483290e0a 0x93429580e501c2) (w 0x219c5db8447088a 0x165c24c841308fe 0x13bc2768bbf0f66 0x2641c183950cb6)) (q (w 0x1c145db86fa875f 0x1ecc23fc1970b42 0x13bc5df83af07d6 0x1eac3c583950132) (w 0x1e721cac16506e6 0x32821d7ca1313fe 0x110c62080110e1e 0x3b21f5c11d0246))) (q (q (w 0xfaa076c4b70976 0x2f462f43eb8de6 0x3b21f5c3eb017e 0xb541f584b71346) (w 0x16cc1d781750b3e 0x26401881e70cb6 0x1e2c3d98383096a 0xdcc3d58395097a)) (q (w 0x2643ca40ed82ca 0xc443080ec82eb 0x159444140ed82ea 0xe84657858c872b) (w 0x19345ca8cf1080a 0x27642cc43af80e6 0x4f40058a87076a 0xc5c06b80c90fbe)))) (q (q (q (w 0x1cc1d78159152e 0x18ac25884b30eb2 0x5e40bb80310c9a 0x4f60ba838301da) (w 0x28f21d7c1771a4d 0x19c54389d90bd6 0x2e6406b80c90016 0x12c414083af02b2)) (q (w 0x5dc01887590f5a 0x19e1c180ed02f2 0x1c2401c86ef0391 0x65c629882d13e2) (w 0x1acc25885a1030a 0x4f403385d30f66 0xc40f384e10c66 0x285463840398132))) (q (q (w 0x25c2e640678cb6 0x18ac19b84b10eb2 0x174c3d981770c9a 0x19e25a84bd00ce) (w 0xdcc03380390f55 0x5e404c81650062 0x21840ba838301da 0xe3a018c03102ea)) (q (w 0x1d45908349169e 0x157a01ccb3f08e2 0xe3c1ea83a10b92 0x11c403a83a51112) (w 0x7ec16840678692 0x25e30c860b1a92 0x18445de88850ce1 0x69c1b94099831a))))) (q (q (q (q (w 0x1ea201cc3810072 0x308407440ed927a 0x1aa407640e98062 0x2d12076c0e90ef2) (w 0x4f62c283490aba 0x102409e820701d9 0x10f407486a908d2 0x192c13689e481d3)) (q (w 0x245c0c28197037a 0x11b44c340ed98a6 0x2ec5ea413d81a6 0x59601887a682b3) (w 0x192c51882f5182d 0x15dc2ba8c7308fe 0x27444d08921176e 0x140c11b85a103d2))) (q (q (w 0xfcc0fb417582c6 0x160c37d82290e5e 0x257c2ee83a9186e 0x23020cbc5a1176e) (w 0x4f43c541bd8836 0x2ec3d488650ed2 0x4f623484a5130e 0x28c4178808d0f15)) (q (w 0x2edc3ca8c73015a 0x70c4e889a11242 0x16840f485770aea 0x4f411b87690f52) (w 0x5943bc80310f5a 0x15c433b40ad81d2 0x4f63d68031165e 0x16840c28af70bb9)))) (q (q (q (w 0x47c22180ec830b 0x2684490818503da 0x4f43d985a113a2 0x261c05d84a50ef2) (w 0x59405687ad08d2 0x1ea2056c7a901d2 0xc405687ad02ea 0xe22056c77901d2)) (q (w 0x3b209ec3930086 0xfa427b84b50622 0x3b63d985a10bb2 0x12941a484230ed1) (w 0x21ec4a283a082eb 0x164423483491112 0x129456686130cda 0x19b42b887ad01da))) (q (q (w 0x1294566861308d2 0xe8c1ab847e81db 0x12d41d08311088a 0x102c0c484f9161a) (w 0x1eb40cb826f0eb2 0x196c0ba80ed046e 0xd2444485090062 0x1294566841108d2)) (q (w 0x5d608482d081db 0x1de40b280ed0159 0xcca056c7ab01d2 0x61c4c640e98062) (w 0x592076c76902ca 0x19e415b40e981d2 0x151446b41858fda 0x1e9c25288350612)))))))))) (q (q (q (q (q (w 0x39c45c41898062 0x6243c581cb0f2a 0x2cbc41a87910772 0xc43d384a50c9a) (w 0x25142008d22832f 0x65c3d983b1096a 0x1e9c25287ad03ce 0x33320cbc7a90062)) (q (w 0x7262ec8bb50aea 0x11a40e483e9161d 0x110c21f8359030a 0x27444908bb7096a) (w 0x65c11b85a10762 0x1ea4252850302c6 0x3b407487a70f5a 0x3b605681e70062))) (q (q (w 0x65e07283590895 0x33820e4c4151755 0x19a0b4c4a502d2 0x3b4018876d0aca) (w 0xae429c4067815a 0x1aa40b441cb9226 0x185c450854282d3 0xd242b28acd1112)) (q (w 0x2b403384a508d2 0x185c1ca406781da 0x7b60d381e9959a 0x8dc3d983490311) (w 0x5a43d641898062 0x14bc16a818482d3 0x5a42d081cb105a 0x39c14387f9057e)))) (q (q (q (w 0x5d20b4c1650312 0x6a4005832d03aa 0x183430d841d0346 0x5a43ca8acd03d2) (w 0x1e2a0b4c165094a 0x19ec225417583da 0x61607389b71226 0x594252816902e9)) (q (w 0x1eac05680ed00ce 0xf741f0817080cf 0x3b61fd809c815b 0x19c01886330099) (w 0x18342ac8b808063 0x2664158404d8c2e 0x77c18a41698ce2 0xee433841758e96))) (q (q (w 0x5d40b4418982d2 0x186c30b841b0686 0x25a4551860d0c26 0x3a406c8469094a) (w 0x3a60b2803100ce 0xac20b4ccb30561 0x6bc60741758a3a 0x2d5c1b483888397)) (q (w 0x2aec44480cb0016 0x6bc0b284a508d2 0x147c01c85930062 0x141c1c083490a96) (w 0x1b12018c06701d2 0x186c0c44039896a 0x18d44e3843b0c26 0x12c406c81d1063a))))) (q (q (q (w 0x192c192868080cf 0xd942ac854081d3 0x6262a78a7a82cb 0x27f449786871ab1) (w 0x7a60368b1883bf 0x10b20f6c5b912d9 0x6ec61d41fb8d4a 0x131c24d84f8840f)) (q (w 0x133456f84f8846f 0x2a141e288b68503 0x2fc10389da856f 0x248217ac287017a) (w 0x12c0f14311838a 0x1e9218ac53d0a76 0x12c168431d8062 0xcce30489aa8097))) (q (w 0x4720dec4a10379 0xe62007c121001e 0x9fc05043a38e06 0xc346a043af881a) (w 0xf8634e87188763 0x1f5c22703e1 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,10847144930335655264275),(2,216055242866692),(7,17593863946245),(17,1121523315573915796),(18,98967322140813),(19,76473081297118850762317849),(21,108312298430598),(24,16979533911),(28,1004350549350727702),(37,74356280566225577106915463),(38,127007754363015),(40,144128933447737351),(51,9482766001497739919541),(63,1126003273486450751),(64,6936754982421592703109),(70,3726584609449915523078),(75,8375677594009993519254),(76,76473265976266161055375413),(77,7674638251220450508936),(86,932354537024651418),(92,1482838),(97,234198726703366148),(116,69825297080375),(118,7637744768020833747084),(122,968375085223272584),(123,495452587550908438),(131,118209782145156),(135,972895731106373767),(158,1044953874766004359),(160,1126021967399051411),(162,314467601055266492132563820548),(163,1031438677166071944),(167,574467049602587974962543591449),(168,1802393),(172,671091873372586025),(173,120958896832659),(174,572010484829118496),(176,15089828488003660734473),(177,508963389520404559),(178,9076838540038265708710),(180,56826192044964358849863778),(183,8818584112558756855958),(185,125908846583956),(186,71637304308265030409142420),(194,4685936913317299150873),(196,1148554810352263384),(203,463922444504342535),(219,391835709717291015),(222,2089179),(225,463926292795170823),(228,51682885181459),(229,1062975421308903557),(230,727939572700690847966047551493),(232,16980050101),(239,1148554809681043639),(244,972878684850667653),(246,74357830281905344760897734),(252,8707894634869595381927),(253,1139547611097522405),(254,833265998501306502),(255,34156250045217882449068076),(259,17531453724441157293981700),(266,220455974060076),(271,572007736318550042),(272,62127776047141),(280,131406270963909),(283,1013430327178821792),(288,56628540219439),(289,391843405828882440),(291,30239925592079),(293,120960776249492),(296,140204578291884),(297,105015844151468),(303,38387490341792246518718486),(306,1783457341564592145),(309,1139543212245418148),(313,4132331908230449299472),(316,8892267488468502978696),(320,68010194893606654997430422),(321,1080967826297438376),(322,572019281995980887),(327,47832447107091),(334,216060075130907),(341,846777897163571333),(347,463918595811434566),(353,1777760),(355,855785096552431766),(359,69827377741886),(362,495452590235639891),(367,101716972601368),(370,101712878960664),(377,33539064520742),(378,982941922646356913473246666773),(379,906210496653181138927253831743),(382,1135011022027194523),(384,224851335888900),(385,1108009767241474203),(386,563017031214342189),(387,32989308690452),(391,274751466596843564),(392,495452590638030895),(393,12685058222),(394,609138438975003871658447847592),(395,16980091054),(398,16980295801),(399,8191286718314249896081),(400,1148553160883421371),(406,12819292332),(407,140200551833772),(408,17114325164),(409,1130522268155822230),(413,7748447747163028619411),(416,218258158952452),(422,127008962322565),(423,125908712800453),(431,1108004270019068111),(441,1139537711398584407),(442,51683154124822),(443,1062975419496824969),(445,69823804988448438048129193),(446,70126220505415531538866201),(447,571983915489803958286568579094),(448,15504023716),(449,2072600),(458,125909249368228),(460,224306412503116),(465,123315045723609250320875537),(466,125908041408665),(467,563017031214809165),(470,609136323133165828765366542398),(471,8892109854234201129096),(472,562979093835259945),(475,118761350340756),(478,8523427205129696739464),(486,38387453479846891496267846),(488,118210855846020),(489,563012082741321796),(493,1044949476048052359),(496,3468379712220525805572),(498,14765203604),(501,274745968568901670),(510,77078319244940828349309135),(511,1085481319381696648),(512,1153045214564942029),(515,8892253978219376681096),(523,3320801288470640820242),(529,14765555865),(544,140204713058533),(551,999917878962077846),(554,118761349873797),(555,15101255815),(558,8892375605650314944687),(560,135255031472281),(574,68726725271643),(579,120411020026004),(581,628941247698974383220416757902),(582,8302034753247350726816),(619,1148536666665402575),(637,1153045214564909216),(638,75264709114030112413909144),(639,69825095983126),(642,71939646596761006392098838),(645,37782953708079925550268453),(652,9445872513349582594196),(653,1049447026616762533),(671,1071984270166769830),(685,51682885427219),(689,1153058409173934249),(711,633898146676441616215547707565),(730,38085295888475773427105836),(733,30830818381368988665061396),(735,65289226238651966130798740),(747,15089896067288852135955),(756,76775645023141754001875113),(761,574473998380395573308752715798),(795,633902378359595187678180262094),(796,139104932995303),(804,1837538475210555468),(810,9187586561773535666329),(812,1144052860663341242),(814,563009333827764284),(820,626472924587516475052981125288),(823,1842001386330562566),(833,70126220505421030774726681),(841,9445881516150522241214),(860,391858252256043033),(861,213858904293420),(862,218254266122244),(863,633901471333153050184327233708),(864,222652312633348),(866,423386197419933718),(869,3252489),(870,3285261),(871,56630687752199),(872,3252501),(873,140754200436920),(874,3252503),(875,3219739),(878,3318043),(879,3350811),(883,3252517),(886,3252519),(889,3350823),(890,216057927548972),(891,213861052039244),(892,217707194990636),(894,222105241501740),(895,224854020571180),(897,563003284902903825),(902,3350847),(905,405366852517666820),(906,3285317),(909,3252551),(910,3318087),(912,220458121805900),(913,222657145061452),(914,217709342736460),(915,224307217989731),(917,2990417),(920,3318109),(921,486444288650321940),(922,887268506998317097),(924,8560253110688288637014),(926,1085494518890045575),(927,13221642374),(928,108099036849946628),(929,1153058408301519029),(931,33854018585810625662386222),(935,571987392802971689),(936,18135842856281025699545094),(938,7674566190327542120583),(953,14563606552),(959,8412548563055132721192),(960,16980090932),(961,55617339782623201728381015),(968,77380587633869427754893516),(997,8117540225481078906921),(1006,463924093772251215),(1007,139105000063164),(1009,10268852361),(1010,563003286044123168),(1011,314454301432251563378183651334),(1012,33854018585804027250196524),(1013,572025879736934462),(1015,136904701305001),(1016,51682885394454),(1017,10000318596),(1018,120960776290438),(1019,138003475005588),(1020,391847256133115929),(1021,34088551882774),(1023,17114521753),(1024,10268893316),(1025,118761350144133),(1026,138003206283397),(1027,990895282853126277),(1028,60480052568134),(1029,1777784),(1030,1013430876531761305),(1031,141304358969468),(1032,141303955308668),(1033,16711999672),(1036,1148557009912398040),(1037,141295700902008),(1038,1148519072331514009),(1039,1148519072331612310),(1040,15637184552),(1041,1062975421309026473),(1042,101708449775640),(1043,454896551404675113),(1044,127008022667411),(1045,9076843046387410083975),(1046,572017632124526614),(1047,136901614051380),(1048,123709555359949),(1049,122060287959175),(1051,1112492474403037332),(1052,9445818456959310561440),(1053,30240126828564),(1054,423386197420032007),(1055,125908175495316),(1056,3320765255823988736044),(1057,1148550412171165868),(1058,3800452665381587591190),(1059,103366442524819),(1060,12147925126),(1062,8560329705973257527462),(1063,463926290647785513),(1064,972861642219094152),(1065,139102718148756),(1066,14832845006),(1067,1810638),(1068,9187519004480523124904),(1069,105015844151461),(1070,1108004270019068039),(1071,14497194131),(1073,8449599681043237249172),(1074,77380587498685011130130452),(1075,69825498669118),(1076,120960977666244),(1077,140204444491960),(1079,68726255394893),(1080,1144045712428294318),(1081,14497202310),(1082,32989040254996),(1083,14497194132),(1084,10268876934),(1086,69827377725500),(1087,454896551270432809),(1088,972878685320454277),(1089,127558718603428),(1091,68725651243059),(1093,136904701436071),(1094,572010484829143110),(1095,34088551882790),(1096,3800421130838347161625),(1097,76171182117838041390874820),(1098,76171182117838041390874757),(1099,454892702644117542),(1100,563012082606932016),(1101,32989040255012),(1102,563012082606768164),(1103,828762948898160788),(1104,1139538264443338957),(1105,454917442998018089),(1106,140754200477928),(1107,4685909891719534927897),(1108,30240126844950),(1110,114905475416096),(1111,436871705521209361),(1112,140754468946094),(1113,563017029805252677),(1114,846777897297813668),(1117,125909182677140),(1118,4612194984565687418948),(1119,1126021967399051474),(1120,140202498285778),(1121,828761849185280148),(1122,120957017727124),(1123,3579060193706555678737),(1124,70126220757660545743331415),(1125,9408965512754617868478),(1126,247720521641435143),(1127,81915763957782),(1128,10000416902),(1129,238708374114467845),(1130,136905708339384),(1132,1044961022799282309),(1134,563000534983155732),(1135,572010485164728400),(1136,572010484829044787),(1137,572010485164728352),(1138,72845455256526777146785932),(1139,125908847100037),(1140,9371909852130196578344),(1141,1126035161940942995),(1142,97866602414227),(1143,1499283),(1144,12282151059),(1145,1153058409308528856),(1146,127005875298344),(1147,127004800630824),(1148,1121531562716233881),(1149,136904768413849),(1150,16980312211),(1151,1153058410315186329),(1152,990912327162527892),(1153,563017031214735452),(1154,139104798572697),(1155,1153058410315186401),(1156,9187586561774139646105),(1157,140754200477937),(1158,4132331908230315040784),(1159,1148541615004664012),(1160,60480052420678),(1161,495452589698629654),(1162,1108018014988288207),(1163,572024230469492830),(1164,8302007719553615929480),(1165,1121523316177813670),(1166,8117414164280642797713),(1167,972895730301067411),(1170,55617266090229096805867612),(1171,1144046262788087982),(1172,38387490413869084560539692),(1173,56631426015279),(1174,8781695141208258961583),(1176,495452588557656105),(1177,828761849185206425),(1178,9445746396616225038496),(1179,69827377872990),(1180,9445746397715938082976),(1181,7969822190145161560196),(1183,77380661420846272550281435),(1184,118760410349661),(1185,1121523316177961144),(1186,1153045214564942031),(1187,1040432681274720431),(1188,14905541203348301398060),(1190,8117414164831204016276),(1191,17181941812),(1192,972892981387763865),(1193,572025879736934494),(1194,69827377856604),(1195,990910678431998085),(1196,572019281995890736),(1197,8560329700476370092167),(1200,636369190424472543453699539080),(1201,56631627399206),(1202,1071978770998018193),(1203,8892371098751481725064),(1205,1085495068914893005),(1207,131951059410985),(1208,69827377872958),(1209,8892371098751481217159),(1210,77380661402831873436532908),(1211,140200014946457),(1212,9445881516150925017260),(1213,391858250309730311),(1214,77380661420849022000414892),(1215,140202833862860),(1217,108309143920738),(1218,124809335333012),(1219,77380587588826834210062484),(1220,508929300297359377),(1223,4612194980714644938793),(1225,15369691284),(1227,563009333827960868),(1229,31131979875570177766735876),(1231,1787959290313760772),(1232,4685981958111746252841),(1233,1837530776884428881),(1236,508967237811044429),(1238,495452590638030889),(1239,140199880671404),(1242,77380661294717437517365296),(1243,391851654649405465),(1246,1318928),(1248,463924642386993193),(1249,463926291654434857),(1250,120960776290485),(1252,16980353230),(1253,139102718148813),(1254,122609976590540),(1255,14967038156),(1256,572019281996062790),(1258,936845490254913669),(1259,6494033124651959435400),(1262,135254830145686),(1263,572019282331623504),(1264,563012082607079492),(1265,572025879736918076),(1267,567488191557648428),(1268,567488191758958631),(1269,68725651243067),(1270,508963389318750249),(1271,69827176046639),(1273,81915763957768),(1276,3542180230654153293840),(1277,4132476041012858945552),(1278,15503966423),(1280,247725470584791078),(1282,56631425687559),(1283,59380540940324),(1284,59380540940356),(1286,55531578957860),(1291,1071984270167023831),(1292,56631627014151),(1295,68726255132717),(1296,108312969494662),(1298,22542538678277),(1299,631425591586668718407550746814),(1300,454889953395154949),(1301,15503909014),(1304,69826370846779),(1305,1085469776657350801),(1306,33853944789827131569438764),(1308,9408965508355497320620),(1309,9408947493957323702462),(1311,56631627382820),(1312,563017029805285453),(1314,8892371093803612373128),(1315,16175022289),(1316,495452589698260999),(1317,633902378211985201893505482950),(1318,1824027674583752780),(1319,1783495277937418316),(1320,139104932782228),(1321,122602056712224),(1322,15052980065543490486348),(1323,119861197504711),(1324,564557484106178380711456882836),(1325,68726725247067),(1326,8560262142083242008711),(1327,609136625549358428175966994566),(1328,8892375597402098376839),(1329,1044953874766020741),(1330,972892981387763859),(1331,77380144857964063808102545),(1332,972890232742617221),(1333,9076770979996205940934),(1334,8523395679932774531204),(1335,8117490733720645304465),(1338,101167217918126),(1339,17114800369),(1340,896272957474005033),(1342,127005875118215),(1343,1144046262788169902),(1344,463901001544548359),(1345,2089231806845254059076751080964100),(1346,56631426162767),(1349,1148538315999994054),(1350,88255311515560969450618884),(1351,131398552535078),(1353,1148554809681158351),(1354,108313439436965),(1356,7969822190145161576595),(1357,1035950524204638342),(1358,563012083211083824),(1359,9482639882563278348436),(1364,508960090381033489),(1365,7969822190145161461895),(1366,7969822190145161560199),(1367,55531914371117),(1368,7674638263316085088392),(1369,120960977502356),(1370,572025879736918108),(1372,1121526065091354820),(1374,8560320698775479451781),(1375,609136019573626447386241253544),(1378,9187523510828929777860),(1380,16980418775),(1381,125908847100114),(1382,125909182677202),(1383,9224480049372071608498),(1384,120960776290437),(1386,549493036112338997),(1387,14765719685),(1389,1148545463832297679),(1392,8523368657784919343254),(1393,125908578615444),(1394,70126147096801536703266948),(1395,14647165178680061501444),(1397,129757943210148),(1398,140754200355032),(1399,1121523315238346888),(1400,1153058409979633880),(1401,1044961022799421573),(1402,1148554809748234456),(1404,16980304077),(1405,508960090515251217),(1407,8892375597402702774408),(1409,125908846813337),(1410,120960775782547),(1411,138554573168781),(1412,125908578107539),(1413,1071984270166843558),(1414,1013430876934627488),(1415,1013431976714764496),(1416,1121523315305283753),(1418,1121523865061089433),(1419,9076798003793396162710),(1421,8892375602351109079176),(1423,69823915520293541906776200),(1424,15369183379),(1425,1148518522240155798),(1426,4095636590559383044100),(1428,1148557009912266936),(1429,139104932913377),(1430,1121528813870055577),(1432,2832521351001025697565294186248716243516326020),(1433,8302007711856162185364),(1434,30829748465705265861550086),(1435,1031424932129874068),(1436,972891882010058885),(1437,6826115028381251993623),(1438,1148550408278778001),(1441,8523251547150365376678),(1443,1148550411634647238),(1444,9408924972660920205478),(1445,38386715538020300621275180),(1446,71335183677961894102401192),(1447,127006948868228),(1449,88859848212345678522023942),(1450,1040457421293019305),(1451,15101280465),(1453,972861642084778119),(1454,563017029805056045),(1455,15235555533),(1456,563000534513369133),(1457,391858251249369095),(1458,136903963328660),(1459,436900846270357521),(1460,828762948495523990),(1464,436871705521192977),(1465,950360688592978068),(1467,4686036006804967399511),(1468,1121523862712123545),(1469,572025879535558743),(1470,3468379737510098706453),(1471,125908847050900),(1474,8560320698774741164228),(1475,423386197419933721),(1476,1148554810352263394),(1477,1121522215793647785),(1479,454892702778163205),(1481,138003474841748),(1485,1135039063399309484),(1486,1121527164670107874),(1487,9224493560170953719986),(1488,463893304023654407),(1489,47833453633555),(1490,9408965501757622247602),(1491,1153054010859307228),(1492,2804215865172004241414),(1495,990907380098572422),(1497,1148555359436914863),(1498,62127776063527),(1499,69826371084375),(1502,124809335308436),(1504,1044953874094424197),(1505,30829305680793252013326340),(1506,8892402627796626940069),(1507,1475820599486753849348),(1508,247606143699950350403966746630),(1509,17531416839961858464342022),(1510,31133160660864922755940356),(1511,60480052158502),(1512,495452587550883862),(1513,572013781216305199),(1517,1067474069577007252),(1518,572024230469533775),(1519,1031427681043259561),(1520,1783478785128718412),(1523,14765203589),(1524,1071983720276615337),(1525,572025878663061566),(1526,1148550411634647206),(1527,3763541157889266212870),(1528,463901001410486280),(1529,1085497267938148548),(1530,37783101318059662709833774),(1531,463901001746030614),(1532,3800421122591875735577),(1533,216195324652494865),(1535,562982392705753108),(1537,9445881521099197178046),(1540,3210048751038498021398),(1541,549493036447842323),(1542,8449347457471455756421),(1545,819750800968704151),(1546,38386973868998523199995908),(1548,4612194981816908029993),(1549,69827377856572),(1550,15053052130285025181744),(1551,2576175538225075449395465706487852),(1553,14942434723934132338750),(1555,2089231806845364757556692634509333),(1556,17531453733450004876681220),(1557,222852783928994738480156295172),(1558,68723436593188),(1560,572024229798355023),(1561,454917442997755909),(1562,1013431976714698912),(1564,283753167957860360),(1567,15053106176229332729888),(1568,1842020078028251140),(1569,68726724976693),(1570,27203708975711765798461486),(1571,391843405828792327),(1572,30829748429675369062522886),(1573,123315045795677840750624845),(1574,65289263105105319632732293),(1575,123709555245204),(1576,67627347927078),(1578,7932861148003331915924),(1580,391835709247488007),(1581,319781964573900807),(1583,123616465476733266517180420),(1584,563012081197621296),(1585,572025878461669447),(1589,1765480327390117934),(1591,815242802086527030),(1594,74357498236005667501957255),(1595,8560226112736332939399),(1597,1148550411634393254),(1598,9335083949869669654692),(1599,7305658333200229924999),(1600,69825297096763),(1601,3763586205431351590988),(1602,9408695262138332397718),(1603,1783487578738401321),(1605,68726725247027),(1606,495452588557590569),(1607,1085497268072390852),(1608,127008224370885),(1609,98530332310453589293457414),(1611,69827377356839),(1615,1085493417432424617),(1616,88859848212345678522023959),(1617,7231862348606625349765),(1618,67623992074276),(1619,4612194985664661921840),(1620,563012082606833700),(1621,1040457421158785193),(1623,17114587340),(1624,9408884439714383716527),(1627,99515802730630),(1631,252566971723193293342576549927),(1632,12282159236),(1633,572024230469533743),(1634,100615448576132),(1635,572024230469156911),(1636,722987208043732522256977526788),(1640,490925898380771374),(1641,4095668111361614233652),(1642,72544367756494956485935258),(1644,123709890871500),(1645,391843406298685460),(1646,123710025187532),(1650,623994323909329235073576566948),(1651,463924093772226582),(1652,495452590436704303),(1653,508963389318815791),(1654,15101305038),(1655,62129655373872),(1656,1148555360443424943),(1657,132506520756388),(1659,70126184012817578937352326),(1661,1112516666678870180),(1662,463924642386616327),(1663,38083487882363923601915926),(1664,2555799030065094259274660068925462),(1665,15053052124237509918810),(1666,132506654990502),(1669,1044949475913162761),(1670,15089828479207433445385),(1676,140754200354969),(1678,1148544912465641617),(1680,139105066926284),(1683,1085463728806428817),(1684,851279296895164548),(1685,238718270792957957),(1686,74357498236005667501695111),(1689,932333093527847048),(1691,7969822202790015082632),(1693,1044961022799061125),(1698,1139547611097522392),(1700,1022421581367271574),(1702,77077581330115492394139817),(1704,4095636601008636354566),(1705,29139474219027),(1706,423386199231766535),(1708,17181909223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742961,get4 s2742961 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742961 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26a21f9c4930731 0x1524291440b87da 0x7fe0ff85d8885b 0x7c223fc6ab15e1) (w 0x6460c88a07044a 0x1982112c69f1215 0x129c2194499892a 0x10ec2488666894b)) (q (w 0x1232259c33d0a1a 0xf24420448d8952 0x4b462a82e88953 0x13de2518934899b) (w 0x296a286c3251461 0xc24333450f8926 0x14f457a89268a3b 0x14ae31085491236))) (q (q (w 0x35520b2c62d02c9 0x125c36084130982 0x14b639880bf017a 0x1982230c62d08c1) (w 0x96c2e745438af2 0x10da2a2c5410a76 0x155452f455f88b6 0x15de03d81548aeb)) (q (w 0x177a2c1c0bb1281 0x16361f8858b84de 0x32922c8c5730e65 0x164e182830d0332) (w 0x15d22cbc2911749 0x11bc21945758c42 0x129623584a48b33 0x11222d9c46d189d)))) (q (q (q (w 0x2e1444945c98bfa 0xe322efc3890b9b 0x8e41da81b10042 0x1231ac8930a3e) (w 0x17c3aa4005817a 0x19b6443887e8ca3 0x14662358519130d 0x22ea339c49509e1)) (q (w 0xb44ab4677894e 0x2b8c1a48ae48cf3 0x1a6e2698b168d2b 0x34401089610cf1) (w 0xb4014855e8cf3 0xf741a7402d8832 0x106453684530906 0xf8c22644838c5a))) (q (q (w 0x113a2afc62d0a76 0x297a34ec3df07c6 0x12841d046a99a5a 0x202412485b48d67) (w 0x13b22dac5030a6e 0x107453246b794aa 0x2fc18582068d87 0x20ec44d83b1017a)) (q (w 0x2fba377c287057e 0xbf40af46fb8792 0x33fc15e415782ae 0xaf6283842c82bf) (w 0x16ca17ec4a10869 0x129c61a442d819e 0x107406584348b67 0x1b41de83708e13))))) (q (q (q (q (w 0x13d462643bd800e 0x4ca387cad1086e 0x10d44a884f5070a 0x2ab428d8a9e870b) (w 0x107400588c31266 0x1c3a1c2c3850c36 0xe161c2867916e6 0x3212066c0cd0255)) (q (w 0x295c229451b8212 0x106457c89dd09a6 0x1a96352890a8cf3 0x2fea086c10d0cf1) (w 0xc9c187467984de 0x188431e470f864a 0x1c5e2cf89368e23 0x2bc22884890c39))) (q (q (w 0x2d430e40af8156 0x10d421b84850906 0x141c3168419015e 0x2d62c38c8e815f) (w 0x32421c4451869e 0x120e13185f48873 0x1a5a244c1a90729 0x1624647471999aa)) (q (w 0x1ca65028a808e3f 0x141c2a5825b0a81 0x172c2e7862d06ca 0x20e04183be84b7) (w 0x172e206856b14cd 0x24da17bc2f70d01 0x21f4178866119a6 0x2b82398c643059e)))) (q (q (q (w 0xd8c0a3473b86de 0x107421c414780ca 0x33c42844398692 0x1d4e06b87f28e97) (w 0x1452085c10b0e75 0x24ac33f4227844e 0x93464083288a2b 0x1c2c3218681126e)) (q (w 0x128445f47558e46 0x10cc015848e8edb 0x276042809c8057 0x28e231bc6530c6d) (w 0x9742e7478d9086 0x1605f80048f1f 0x94a15bc3c3056d 0x20ea117c2fb045e))) (q (q (w 0x94e46980bf0022 0x328217dc4050ca1 0xf0e22584450c02 0x1946317836918e9) (w 0xa4415682c50675 0x24b412e82d0855b 0xe8212ec62f03ba 0x14f41ef892712d6)) (q (w 0x18741288657109a 0x18bc2838291083a 0xab210cc2190436 0xc0c17f82190196) (w 0x141c317841d0c3a 0x32c15842198522 0x6ac290823b0437 0xa4428381dd043a)))))) (q (q (q (q (q (w 0x16243c741dd8432 0x874154868b0a42 0x97416882cd0c3a 0x86414880ab0162) (w 0x77429e884d07be 0xac2058c62f0a0e 0x8ee0d585210476 0x2eba156c8a11a41)) (q (w 0x2dc30e82ad0cb2 0x8ec10e8cb104ba 0x213429e83df0162 0x18bc004821903ba) (w 0x2a058c2910a0e 0x2de00581af11b2 0x2c605885070ca2 0x776317836f18e9))) (q (q (w 0x2c8a058c54b0161 0x12b433842198212 0x9760d58c7c8477 0xab62ca834f0a3d) (w 0x10ca17fc025077d 0xbba181c41b0942 0xdbe16882c70522 0x7a21dfc29710b5)) (q (w 0x18c3a541e988e2 0xd2438f44ad88e2 0xef61de81b08b2b 0xe4a11bc187046d) (w 0x2a30ec3430806 0x21e4095806d11e2 0xbc466844ad895a 0xe6c1ce84de8cb3)))) (q (q (q (w 0x1c7e0db86bc8d17 0x24da3a5c6ab11e5 0x78a3c7c2cf049a 0x18bc022825984b2) (w 0x11629d853f07ce 0x20c2200c4a30801 0x151c0f6479388d2 0x1466353851883db)) (q (w 0x30323b6c41b0ed9 0xdac2af47cd81ae 0x14ae283852a86d7 0x13322afc0bd1aa5) (w 0x2f6c0ab44cd88ca 0xd340054157960e 0xbfc67947e18532 0xd1405a42ff8b0e))) (q (q (w 0x1a8c329893e816b 0x18ac19789748fdb 0x87e09a821e8ffb 0xbda40acc830c0d) (w 0x19243a683990982 0x306c114889a8c93 0x125c4aa474d861a 0x125e37b873717ea)) (q (w 0x7b239bca0103e1 0x2c1d0889306da 0x10dc36183bb0836 0xbea0f6c5070876) (w 0x32458242fb80fa 0x1ae437d844686db 0xb8458846fb81ce 0x20c61e48c62902f))))) (q (q (q (q (w 0xf161e383c5126d 0xf1e122824d0a71 0x24e2171c2e30c75 0x8041c8463b898e) (w 0x210e4158b5a906b 0x228a036c06d0199 0x129c56b40cd867a 0x4fc24e848e9097)) (q (w 0x106c24d8acc893b 0x11a42538b0e909b 0x216e0bc876090a3 0x12f4430c5311059) (w 0xeba0c2c0e7030a 0x12f442243af80f6 0x4fc38c484581ce 0x135434847198ca6))) (q (q (w 0x64c18046918ca6 0x21ee16b863c90db 0x2b3c31388a70fb5 0x1e840058485052a) (w 0x2c457988491566 0x106c1aa83490a0e 0x106c0148ae290ff 0xfe41b483a10016)) (q (w 0x2c843f18393071e 0x2d41a4838108e2 0x195c20d8ace910b 0x245410e83a1052e) (w 0x1654283862f08ba 0x28ac354845d816a 0x18b631683650a0e 0x16e402281b90071)))) (q (q (q (w 0x1f1201ccd0507f2 0xe41d0884d0d06 0x221405a877501ce 0x11743d0862d0f7a) (w 0xe62838b470fb6 0xa4022c4a116fd 0x106c3e2887f0362 0x2d43ba83a1109a)) (q (w 0x1ef41c08595110a 0xe41b2836106d2 0xe041a486348073 0x126c406445d8a0e) (w 0xd8c1c8462d8836 0x4740b081228c6b 0xe644d1867282c3 0x195e61f84bb096e))) (q (q (w 0x19ce2bf8aaf1835 0x1aa625e84930e61 0x2e9a406c4bd0f1d 0x1ac46ac487f8d46) (w 0x221e1b48a5c910b 0x32a2444c5551589 0x1aac48348a3867a 0xd4421d48ab8a9e)) (q (w 0x9fe13f8a3286a3 0x22de30b8d3b15c9 0xef245cc6031381 0x224c2ef8239076a) (w 0x2dea1dec2bd1572 0x19922efcb9d0b3e 0x196632189550cb2 0xdda45dc07b11c9))))))) (q (q (q (q (q (q (w 0x68c1048b1f0466 0x75c5aa854d1a9a 0xdde234884a8467 0x22fe24a8a4109d5) (w 0x235e009801b03ed 0x1b1222ec54b08b9 0x236e0738185830a 0x2142472c4bb09d5)) (q (w 0xe7c31b4851899e 0x97e073825e8c6f 0x22ca0ddc1bb0e6d 0x289406147378756) (w 0x6600c87129167 0x167c3e885470a7d 0x20b41aa81b90382 0x151e07388a7170e))) (q (q (w 0x24021f0c83d07c1 0x13740b848f18942 0x11441d049018662 0x2d0c11985e888a3) (w 0x1cec00541d783ae 0x17a620d83a08467 0x2aaa39dc877086a 0x35c22a490780c6)) (q (w 0x5ec1f7858088ab 0x1bfc35d87450dc2 0x20ec08a81f282f7 0xc9406f80e30fce) (w 0x37e0e0888f17ee 0x236a071c4c70939 0x9041274115897a 0xc9c12385ad038a)))) (q (q (q (w 0x91e129899e8483 0x194c268814107a1 0x2fc5ff832a8283 0x22fc3918bcd0e16) (w 0x112c2fe841306ae 0x7143fc84470392 0x93e14380e7057e 0x12541f7c30b13d5)) (q (w 0x654377432b8656 0x131e248866c893b 0x124432f87350875 0x904618884089a3) (w 0x92e251824a8bfb 0x264a377c3630711 0x1164086470b8176 0xa2c605410d8c62))) (q (q (w 0x1d161dd859c8e6b 0x92a2cec2170b39 0x1c14194424b88d2 0x12fc2d889368e0b) (w 0x8a611482a68b63 0x16023f3c30d1836 0xea61d483f50e56 0x1ed22c0c0310f71)) (q (w 0x125460f472b8062 0x1c1637a870491b7 0x246e25e880d059e 0x15242838ce50579) (w 0xab41d049218362 0xaa40f68ab8855b 0x18841c0834915e6 0x7b64a185490a0e))))) (q (q (q (q (w 0xdea154c0bf1855 0x141c16d85630bce 0xd4c1dd8ab886f7 0x15242838abd112a) (w 0x2f222b1c00b0777 0x158a44ac2a3017a 0x158e283862111d6 0x288414c8421173d)) (q (w 0x10862a4850703ba 0x1e921bdc37b1715 0x2e742cf845b16f6 0x1ecc0fd87b10a92) (w 0x2882491c5071712 0x2dec3d281dd015e 0x178428f852106a6 0x11443d8892311e6))) (q (q (w 0x1ecc2dc859f03f6 0x15242838b9d1712 0xb1422940af8f2a 0x158c34286b083f7) (w 0x141c328846f1ab2 0x2c408883730a92 0x13842a48507173a 0x94432982ac858b)) (q (w 0xb1447d876884a3 0x171c12d42ad8a92 0x20642b1425b8b8a 0xdac12d85cf04a2) (w 0x1e940ee845b0832 0x141c5ce8795055a 0x6c2057c0af0a92 0x2ae415e8239005a)))) (q (q (q (w 0xd4c083402d8162 0x152450b4251805a 0xccc342892684b7 0x14845a68421042e) (w 0x23cc05885490a0e 0xee434d83a0855b 0x96c22d869d055a 0x1e54310802d04a2)) (q (w 0x8e41dd81b0805b 0x94615e80b11572 0x96e1b986a70f69 0x23cc12d834904a1) (w 0x11bc0588549162a 0xb63ca80af005a 0x946237847f0f4d 0x1f82016c0af005a))) (q (q (w 0x2fa41bd81d70ca2 0x15243ca802d05b6 0x56c005402d8a0e 0x1fbc3ca40af900e) (w 0x1ccc05d84d082b7 0x2a0ebc195132e 0x263a12dcad706da 0x34c1c242ad83ae)) (q (w 0xb1616e8768857b 0x60c0718b0d0741 0x1944308861716be 0x129c235855504b6) (w 0xab62b982ac8667 0x1f2a199c3330f29 0x41c1194353898e 0x106425888fd15a2)))))) (q (q (q (q (q (w 0x23bc005410788b6 0x56e0ad87788467 0x75a1b5c3010cad 0x1ec44c785731016) (w 0x18cc3d487a5004e 0x1e2c16e87ad005a 0xb140ad879505ae 0x1e54083815b8f2a)) (q (w 0x1e540ef815a820f 0x41e0838333110a 0x204a0adc0b90f15 0x77e1288107820e) (w 0x341410080b905cd 0x29141a181270742 0x23542318a471112 0x28ac31081070a9e))) (q (q (w 0x1e5c4fe84d30f2e 0xe4c6488390824f 0x804020825884a3 0xe842dc8d0507ce) (w 0x18841c488d50686 0x41c2a78a4704a2 0x21dc00f87f284b3 0x96402183610742)) (q (w 0x41c523854f04a2 0xe442f2853e84b3 0xda4173806503b2 0x2d9400580d9019e) (w 0x2354250845506da 0x41c310890b0a9e 0x11bc12c82c58836 0xb1623782c484b3)))) (q (q (q (w 0x7f40f1859d0be9 0x341412880410402 0xb1426f8a470b72 0x242c237869f0d16) (w 0x153c016862111aa 0x41c32d81df09c2 0xb612c8127087a 0xb43d08639020d)) (q (w 0x188444581fa805b 0x18844854127805a 0xd1c44441fb820e 0x24541d085e50016) (w 0x185c20f8b9d03ba 0x41c0fd854f0c42 0x118c0168365123e 0x1c44093853e83bb))) (q (q (w 0x43c0058a630bca 0x118c1b2891f03ba 0x41c0fd802d0a9e 0x185c48a8856824f) (w 0x23220eec45515ae 0x774477800b03c2 0x49c3d2802d0a9e 0x1884083846f03be)) (q (w 0x7ec34f87b2805b 0xdb2016c02d020e 0x49e1d081078942 0x14fc2f382550505) (w 0xa5410d41dd83fa 0x19e033878a83bf 0x2f9c21d80db05cd 0x78625b837481b7))))) (q (q (q (q (w 0x202a0fdc5731179 0x170c28241fd8c66 0x128425783a106c2 0x10cc46082308437) (w 0x7641c8853f009a 0x86c12d836900ca 0x205c3c5828701ce 0x1ecc016855703fa)) (q (w 0xe8442b835083fb 0x94604589d68437 0xe42001c0030181 0x3061c7853f0462) (w 0x96c1b4806503b2 0x294447e88d084b3 0xb92085c4190216 0xa0e40981e70c66))) (q (q (w 0x1e9a162c0d90f15 0x228c21642dd9656 0xaf432a4333832a 0xd1e23b878b105e) (w 0xa0410b85cf0629 0x15241dd88011242 0x188419987a90a0e 0x61c23b802d056a)) (q (w 0x1aac3d687790536 0x35643108347094e 0xc8c3d382dd0f62 0x1e9c3508d188503) (w 0xa063b482830502 0xaf648482bd05c5 0x1e9c14183330ef1 0x22ac3d642dd8ed2)))) (q (q (q (w 0xb763d3862105ba 0x85c29581b9111d 0x1ea43a583bb1242 0x11dc140802d05ba) (w 0x1e9c141829b0cb6 0x20bc15e42818ed2 0x11dc31082810f16 0xa0614187690f4e)) (q (w 0x1e9c1408b2b0f61 0xa1c0ac84348503 0xf641ed4159805a 0x2e7400583690a8a) (w 0xaf63108617083a 0x2f9c15e8159105d 0x1de43d485551026 0x2bb43d886990506))) (q (q (w 0x19a20acc7b10962 0x152428382830c42 0x1ec40ac85490caa 0x1ac447f41598c42) (w 0x1884270865b0cea 0xaf62aa828102b2 0x18842aa86550779 0xb7654983490a0e)) (q (w 0x1e2c16e82ad0f51 0x1de431085550caa 0x1eb40ac865b0506 0x1eca0acc2bd0f66) (w 0x11cc0ac82bd0ffe 0x2c30b884282b3 0x33c1b684350436 0x153c3108473095e)))))))) (q (q (q (q (q (q (q (w 0x86e0ac839d0736 0x1ea406780cd086d 0x177c30b85010a0e 0x62441787b10f66) (w 0xa042398b2d1a8a 0x5642a782830ef2 0x185c53540cd8f4a 0xad4310885906ca)) (q (w 0xa0c06684670436 0x7b2066c769005a 0x14040b4415988de 0xbf20b4cadb0c32) (w 0xd8468e41ed8836 0x1974259889c8437 0x20ac4ad42818ae6 0x34e069878a8507))) (q (q (w 0x5c6044833902e1 0x5c44d783130aed 0x26ba15ec0c70276 0x5560b8815500f6) (w 0x1ea216ec4c913f9 0xcf417ec7ad13c2 0x151424d88690a02 0x1e4c0ac83690742)) (q (w 0x11fc59587b115ea 0xc563c585550c42 0xc540058cd90e11 0xc563c588030f26) (w 0x12443d68ab50f51 0x5643d8800b0e12 0x2bd43d9847f1656 0x13d40b741598aaa)))) (q (q (q (w 0x39c3d2416f856a 0x13e405d81770236 0x14fc1f1816f086a 0x13c0ac803f0082) (w 0xc541fb83610722 0x155457680cd1006 0x5663c582dd005a 0x18841418cb70045)) (q (w 0x5be20e86170aaa 0x15d425183610741 0x106c5ab828302de 0xad431081590c2e) (w 0x15543c58817005a 0xda4415838e82b3 0x15d41b0885482df 0x185c20d842902de))) (q (q (w 0x155440b802d056a 0x212421b42838c42 0xb741a186b285bb 0xb76141836106d2) (w 0x16e40ef8bc51529 0x21f4358830907f2 0x14740b443158cea 0x1ecc0c487c30ae6)) (q (w 0x15540658aed062a 0xd243df87b1102e 0xe8424884b10d86 0x5a636183430942) (w 0x203a18ac17714b1 0x13c1c88a7f05fa 0xb407385550242 0x238c3d942fd819a))))) (q (q (q (q (w 0x14fc18a82fd0d3e 0x77c54a82171826 0x32c14a855515da 0x14043618349067a) (w 0x205c15a80090aea 0x14fa059c0b3005a 0x32bc5d98c1305fa 0x155447187b30312)) (q (w 0xe8217ec02d056a 0x54c3ac808901da 0x5dc0bc831303da 0x33405981dd05fa) (w 0x18842aa863d15da 0xd0c19e80cb0922 0x140430886c30692 0xb415a80090aea))) (q (q (w 0x85c54a40b3902e 0x14fc0a581e303be 0xe8434187b30b86 0x2e4059833b090e) (w 0x1b0c065834302d2 0x33401682b50012 0xb741418555102e 0x10445683908013)) (q (w 0x1aca059c5c30a7e 0x1a0c3d980b3076e 0xb42aa8491019a 0xecc02f840e8197) (w 0x32a076c389071e 0x2c05980ed0862 0xb434187b30312 0xa0c4018491019a)))) (q (q (q (w 0x564004855505ba 0xfec44340b38f16 0x7b425787590742 0x2cc0bc800b01b2) (w 0x200c2aa80cd0172 0x1e2c0ac80090506 0x302004c1590f4e 0x36a023c03f008e)) (q (w 0x8c429d40b38696 0x10d421d86170836 0x2e62aa862101b2 0x2d3c05c80d90045) (w 0x18f400487090166 0xb415a86210aaa 0x5d2004c78b102e 0x1e2a011c61b0856))) (q (q (w 0x11bc00440b38626 0x2e62d38bf48013 0xa6c013810b0f49 0x11bc06681110012) (w 0xe8420d8454804f 0x30609383690016 0x7641008bc10015 0x49c17380c10a82)) (q (w 0x334088802d056a 0x188431e80090536 0x2b6c35840c18aaa 0x188457680c1122a) (w 0xd7a060c555004e 0xd9422689cd0c42 0x14fa065c6170c42 0x3661b485550e2e)))))) (q (q (q (q (q (w 0xad406c81d905cd 0xb4004829b0222 0x14fa06cc4b5019a 0x1ecc34382e703b2) (w 0x44401682b501b2 0x2bb4004829b019a 0xda42aa86210c7a 0x3041d086110eda)) (q (w 0x2b44083800a81b3 0x185c1d080d90942 0x7f43d240d98182 0x1ac433a80cd01b7) (w 0xa6c08882b505ce 0x9c066802d0012 0x2bb42aa86210c7a 0x3062e980c10196))) (q (q (w 0xd8468283f91069 0xb415a82e70f5a 0x2414d80cd0222 0x3642aa86210c7a) (w 0x30601387b10182 0x3041a184af0b31 0x5941008aee8197 0x1bc42f800a81b3)) (q (w 0x1554060834302de 0x19d406d40ed8c42 0x3b41c984030d62 0x9c06680d90686) (w 0x2bb440980c10aaa 0x9c30b80ca804f 0xad431084fc804f 0xa6c0668111005a)))) (q (q (q (w 0x9e01385550012 0x213429f8b310b9d 0xda40ec8065073e 0x129c425825b04b2) (w 0xad440982e708fe 0x444004829b005a 0x9c2aa8af5019a 0x267c3fd400988de)) (q (w 0x2d22016cb4b004f 0xbd437c40c18372 0xa1c1d888750197 0x366170878a819b) (w 0x18d206dc4a706d9 0x1742076c3a116ae 0x5e43ac85cb1a4e 0x1c34a410782ee))) (q (q (w 0x18343f1865519ee 0x158423c8009086e 0x33da085cb210692 0x12c456b41278696) (w 0x127c01584348297 0x131431b402b8c9e 0x1e420a9c0090c3e 0x33c43b41599596)) (q (w 0x5a65b089e882cb 0xc7a0b7c2ab0f15 0x184c21b417589ba 0x1aa42098ad48313) (w 0x1fa4420891b0a06 0x190c4aa88bf0afe 0x21f4640880d16f6 0x13b44068c8102f6))))) (q (q (q (q (w 0x21f44aa822b11be 0x77616f878a82f7 0x77e1678b4b0ea9 0xe9c2618327092d) (w 0x2edc49b89710a1a 0x1a8417141fd8c86 0x8c630f890a8403 0x1a4212cc2950f15)) (q (w 0xe9c1cc4283866e 0x16a44f785dc852b 0xa244f188948557 0xb7632183050616) (w 0x28aa14ec29d0d91 0xc643c540ff81fe 0x6860d0878a85bf 0x1e2a157c2af0f15))) (q (q (w 0xac43c542d785ae 0xace159878a8563 0x1e2a06ac0d50f15 0x6943c540c7818e) (w 0xb4e169878a834b 0x1e2a148c2910f15 0x69c3c542938526 0x6ae0d5878a834f)) (q (w 0x1e2a0d7c1af0f15 0xa6c17742e1900a 0xb9e14d82e685df 0xba2175c29b05d5) (w 0xa6c0d842e98536 0x6ce14d81b28363 0x1e2a17ec31b0f15 0x22d43c5431390c6)))) (q (q (q (w 0xc664bb878a862b 0x1e2a18dc8c30f15 0x1dfc3c5431f94ea 0xcee581878a8667) (w 0x1e2a1a3c29b15c9 0x227c3c54351966e 0xdd659e878a86e7 0x1e2a1bdcb790f15)) (q (w 0x31bc3c543859092 0xe76492878a8723 0x1e2a1cfccab0f15 0x211c3c543b7935e) (w 0xeee5ef878a8773 0x1e2a1dec8370f15 0x2bcc3c541d183a2 0x72e0e5878a87c7))) (q (q (w 0x13321fbc7430f15 0x165c3c5440f8536 0x108614d8d28883f 0x92214c6c30f15) (w 0x2c43c540258536 0xbfe14d82fe8163 0x1e2a05bc0b70f15 0xa6c0ab425d84ba)) (q (w 0x10ae316878a82af 0x22da228c29b08b9 0x21ec3c5429b8536 0xb8e171878a88b7) (w 0x1e2a15ec2bd0f15 0x8c3c5415582aa 0x11764e2878a8047 0x2a100c2010f15))))))) (q (q (q (q (q (q (w 0x47a026c41d009a 0x2ef42924467933e 0xafc3a78c2888f3 0x2fc695447f850e) (w 0x223c192847e890f 0x31120c7c193031e 0x176c23e82f113de 0x24dc4b88c1b17ba)) (q (w 0x251223ec643074e 0x92c1d084cb094e 0xeda23fc6a102a6 0x2b8a24bc0b3123a) (w 0x10c1c280b70c2e 0x10e21483890726 0x5560aa81710165 0x5c620c845909ad))) (q (q (w 0x185c06884210a49 0x2a068c4330876 0x32422f8ad708ae 0x129c20c845f086a) (w 0x1b142f9844a8843 0x70412f8bd0886b 0xdf433d843488af 0x2dec0fe437d81ce)) (q (w 0x12542498a3483fb 0x190c33286631862 0xaec1ad88b888bf 0x1ec215dc1c1119a) (w 0x183c157449b8062 0xd142c38bf28947 0x12ce5d086c0868b 0x13162b281a70a4d)))) (q (q (q (w 0x131e2ae8a470725 0x128e41784a305c5 0x1326124824d111d 0x166a265c25911d9) (w 0xfa45b344cd8cd6 0x15ac2e585f70eb6 0x135e067883e89a3 0x4ca097c2e9025d)) (q (w 0x4be097816705d2 0x6b4292823d005d 0x1a5c51c812e835b 0x223421687a6825f) (w 0xd5420887b30f4a 0x2c30b81ad025e 0xf7c1b183dd10f2 0xd241c583930ac2))) (q (q (w 0x106459087e3074a 0x4be238860d0c26 0x6bc0e584cd0561 0x2c0b981ad025e) (w 0x186c1cd836310f2 0xe4c2ae838b0c2e 0xd2459087e308e2 0x198a097c41b10aa)) (q (w 0x4bc21141738bfe 0xed42cd412f8692 0xe5441181a3148e 0x4bc20d86170692) (w 0x33c08587ae8347 0xe820d1c1a30832 0x1a343d941ad87aa 0x1ad44b785dd0b42))))) (q (q (q (q (w 0x1eb431988210f56 0xfa4309860d0a12 0xf5c1fd83d916ae 0x11441a486171126) (w 0xecc1d083f907aa 0x108c0d1812f0836 0xed40d641a38692 0xd242b28823071e)) (q (w 0x1f8c20d861708e2 0x6b20e5c12f1642 0x6b630b838f1142 0x27241da80d10475) (w 0x8ee20d86130742 0x184c25880d10ce1 0x1d7c137895881a3 0x8f63c287d30f9e))) (q (q (w 0x1dec3dd858b0eb5 0x162c3af438b8062 0x15c41c587850fa6 0x157411d83fb01a2) (w 0xd240d181ad0ac2 0xfa43f1841908e2 0x72c590841b025e 0x1f64198869681a3)) (q (w 0x1f620d1c25d047a 0x68c35a868d12b2 0x1d7c13787cf07d2 0x25620d1c7850fa6) (w 0x1f043e187c712de 0x237c3d941ad8efa 0x1e9424883e9035a 0x1e9401886b4835b)))) (q (q (q (w 0x152c0d181ad0d1a 0xfec1ea83d7071e 0x42c1d083f907b2 0x34419d80d30766) (w 0x1f8c0978b570396 0x184c30b841b0832 0x11c459083490c1a 0xa6c57140d189ae)) (q (w 0x42e1a4806f003e 0x2d61cd80b506e1 0xd140328aff0741 0x185c20d83470016) (w 0xd2421988e706da 0xfe40a3412f8aba 0x10741d083470016 0x1bba0a3c55d0692))) (q (q (w 0x2b8a0d1c3a107f2 0x12840d181470fe6 0xd242ae812f095e 0x6b408584c6835b) (w 0x15741a4812f0942 0x185c0d180b68217 0xb1443b8ae303da 0xd2408584290aba)) (q (w 0x68c201813c816f 0x6f446f87628217 0x4be0bc875b0742 0xe840de88df0eed) (w 0x112097c12f0ed6 0x1161d0841b058a 0x1164068812f09e1 0x1f9c3aa8750825f)))))) (q (q (q (q (q (w 0x2ec3218c31101a 0x12540de8b7f0ec6 0x65c5fc847b0836 0x1d6c3ae83a10ec2) (w 0x124402284e502f2 0x77c22f413d88b2 0x1ddc3218c310fce 0x106c5bf80bb037a)) (q (w 0xe843b884950926 0x1394022813d0eea 0x174c06885090ef2 0x100c1fc812f0922) (w 0x4f605b83e9081a 0x13bc25e81bd0eed 0x1d8a0d1c76b0742 0x23a45b8875b097a))) (q (q (w 0x2dfc05d84ef037a 0x4f40d184910836 0x100c1fc840d025e 0x34405b845907d2) (w 0x4be1fc84030742 0x127c0bc89f316fd 0xe843ad861700b2 0xc428f876b0ef6)) (q (w 0x3441a4812f0b0a 0x103405b84590aba 0xb12097c3f90806 0x12445bf80290362) (w 0xa40d8413d89e2 0x25542488b7f008a 0x178c01c853b0c1a 0x16543d985710b0a)))) (q (q (q (w 0x141c1c08b47191e 0x100c2ae8349025e 0x4be05b837907f2 0x2dfc05d883b11ed) (w 0xe040c689550922 0x1dd434187a08347 0x13429f81a30f7a 0x1ecc2b885850bc6)) (q (w 0x2d1c6478b55069a 0x15740688349073e 0x79c05b837908b2 0x12f43d2404d825e) (w 0x13bc08387688347 0x19d41fc83e90346 0x116402680d10bd6 0x236a0d1c12f016e))) (q (q (w 0x5e405d875d0fce 0x2dec24884ef177a 0x1db20d6c8df097a 0x6b43ad817914a6) (w 0x1f9a0d6c611185a 0x128446d8bbd0176 0x1dac3b888df16f6 0x147c1d08c2d035a)) (q (w 0x11642ae80d10346 0xfe4201840d07d2 0x63405b804d0692 0xe820d1c12f034e) (w 0xfe420181ad837a 0x1120d1c1a30f66 0x344347832f05d6 0xb145bf404588de))))) (q (q (q (q (w 0x12444aa87b28397 0x5e43bb41cb8396 0x8ee4aa84f10ec6 0x13445c381790ead) (w 0x1f9c14385fc847b 0x1dc43bb87670c86 0x8f624a84e5047a 0x209212ec4b50ed9)) (q (w 0x13bc11e82b5020e 0x2dfc05d823b04ba 0x1140e58c430942 0x11ec10582110372) (w 0x15c42f785e30bd6 0x220c29386110742 0x157406881a319f6 0xfe4201840d07d2))) (q (q (w 0x4bc64f81e7070e 0x2dc22c804d0692 0x13642d8774808b 0xc43b581790eb5) (w 0x26428f404d809a 0xd242c2826b098a 0x6f43ed40998aba 0x2643de83a1097a)) (q (w 0xfa427884ef0922 0x13409783f90806 0x2dc22c840d008a 0xfe42f487a701a2) (w 0x11605b84690806 0x31da04cc2c3016d 0x4be005810780ca 0x232a03fc07f0439)))) (q (q (q (w 0xb420d1c6910bc2 0xfe1c68041007e 0xf9c19080910439 0x12a020c5bd09ba) (w 0x6ac29340498092 0x14c43a3404b8b12 0x2e1c453882d1062 0x255419384950926)) (q (w 0x24607384bd17d6 0x174c04885470f0d 0x72e25e85850ae2 0x704494822307d5) (w 0x24c11182728417 0x63415c81f303e2 0x1d1c1c0843502ba 0x15742e9820b0ee2))) (q (q (w 0x2dec25e80e901a2 0x124c60d880d059e 0x1dd43b28955092a 0x15c404c84bd0396) (w 0xb12049c0d10b0a 0x17a45bf80bb1076 0x1ce43a3818d0782 0x11642ae85d30a12)) (q (w 0xc9c10581cb816e 0x82e0748937059e 0xd6c498867b0575 0x24542f44223919a) (w 0x1ce4283813d0c1a 0x2642ae85090f72 0x2dc22c85890b0e 0x293c272871b0446))))))))) (q (q (q (q (q (q (q (q (w 0x306c10584e3097e 0x255424884950926 0x24c3b587bd0ef6 0x26405b845901a2) (w 0x24e2c285870ae2 0xa1c3a68c430bf9 0x255424984950c86 0x82e1628312827b)) (q (w 0x293c27282530059 0x16c40e5402d897e 0x4f401681df126e 0x306c184820b0e9a) (w 0x255424884950926 0x1164068876b0f7a 0x161c2b88099016e 0x1da2016c0930b0a))) (q (q (w 0x15c42e980d10122 0x1f42048c099005a 0x2e1c453882d0a62 0x2443ba80e70d06) (w 0x3442c2802d097a 0x512016c0990aba 0x39c5c388a710c2 0x24e05f8091897a)) (q (w 0x79c3d280310eea 0x1ee45e98a82827b 0x51614380bf0122 0x104c61888bf03bd) (w 0x5143b58771097a 0x1d346168607014a 0x20ec150813d0c86 0x3440f384c5050e)))) (q (q (q (w 0x323c04c80b708b2 0x149c0c6851f0a02 0x2962ae8349005a 0x237c15b817b0ee9) (w 0x1dac3b88031097a 0x20b40e08b24827b 0x2e1c4538091107a 0x1ee2048c4bd01ce)) (q (w 0x2f4048877b01be 0x2dfc248813d017e 0x174c143883b0176 0x323c04c80b708b2) (w 0x149c0c6851f0c2e 0x2942ae8349005a 0x342c29b409181a2 0x1ee406fc1c103e6))) (q (q (w 0x39c22b413d8ef6 0x20b40df8d50828b 0x1b1445f88a703c2 0x12f40a287d10c86) (w 0x5ee018877901ce 0x1cc424882c51779 0xc425e817b0eea 0x6340528091027a)) (q (w 0x147c64785270a02 0x15740688349005a 0x26402280b708b2 0xd2406f87aa805b) (w 0x2463bc80450aba 0x14bc37d84990fa1 0x39c35c82bf03c2 0x29630085fb0c06))))) (q (q (q (q (w 0x125424982f31889 0x6ec330866303e2 0x1dc43ba81c10fba 0x147c2b880a50eca) (w 0x17ec300850116c6 0x15741a480910c06 0x24601880d10132 0x322c35c84e5029d)) (q (w 0x39c5c382bf0c0a 0x25f42f08696814b 0x37e3c48caf0662 0x29406f81c10f55) (w 0x16243b487b10ae2 0x33cc44185270c22 0xd24048818d19f6 0x264022855d01a2))) (q (q (w 0x1da2048c031005a 0x15c45f681b9014a 0x24464780390f66 0x264022855d0692) (w 0xe601880d1005a 0x1e92048c60b1475 0xe4052c0b708b2 0x37e26e80908073)) (q (w 0x327c198413d8b7a 0x4f609e83490072 0x149c09e81a30741 0x1844305855d19e6) (w 0xd2401c8c9f0662 0x6340b482a0827b 0x1ec40a7c1a7050e 0x39c0d388a90ff6)))) (q (q (q (w 0x2ec5de84910ed2 0x4f40c681a71076 0xe41a4802d01a2 0x1eca09ec0a50062) (w 0x51a09ec13d005a 0x1463541478836 0x12440a787d1038e 0xbc40dc8bed16fe)) (q (w 0x1fe445482a1048a 0x634018883b0176 0x51c143802d0f66 0x12242ae8883034e) (w 0x39c09e83450072 0x160688769014a 0xe32016c0d10ed1 0x17c4102827710e2))) (q (q (w 0xb2201cc6af0bf2 0x215209ec1f90406 0x128409e85f50b7a 0x186401c8795065e) (w 0x147c64785270c16 0x1402284690aba 0x11bc2588349193e 0x41c1194039816e)) (q (w 0x1aca09ec4850742 0x4f428b88eb025e 0x161c0d480050f2a 0xd242ae80450072) (w 0x1ecc4aa87b0827b 0x143ca813d0c56 0xe42b884b10922 0x5240a680ac827b)))))) (q (q (q (q (q (w 0x2c037802f071a 0xcb4359810711de 0x161c09e8795085e 0x15741a48c9f0072) (w 0xbe0028045016e 0xcc41d085bd0d2d 0x25543d184a1195e 0x28e201cc4910f42)) (q (w 0x12841d085bd09ba 0x12444aa87b30c22 0x15c42c480390f62 0x9ac44185270c22) (w 0x15741a48cfb19e6 0x1abc2f84039800a 0xffc02684ec815b 0x15c44aa87bd097a))) (q (q (w 0xe3401283df015a 0x15741a481b10042 0x3440178459008a 0xe43d9849108de) (w 0x215c05b84690132 0x1e1c4578760809b 0x17b406e809b0cc2 0x190428f82cb0ae2)) (q (w 0x1a5c04882ef0c2a 0xe841ef83dd0ffa 0x134197862b0942 0x1c010838d016a) (w 0x11642ae83490362 0x3442488099008a 0xe401280b708de 0x2afa012c02d005e)))) (q (q (q (w 0x1abc026c68905de 0x147c2fc860b0c32 0x16542c4822d178a 0x15741a48025042e) (w 0x11bc068804508d2 0x12c40178039016e 0xbe45f8754804b 0x9600280250f29)) (q (w 0xc425e87310f41 0x26422c87970f46 0x9405b8491000a 0x167c03f867e8073) (w 0x17e42f8861104aa 0x19942b883090a3e 0x1ec4248864312aa 0x1fe357804b0f66))) (q (q (w 0x14d40f8859f0905 0x3304196836f0372 0x6bc3bd860b0a02 0xc42c0851f031a) (w 0xa4403f858504d6 0x34401c80b106a2 0x114234846f08b2 0x9402580b7085e)) (q (w 0x2a01cc3490aba 0xe8447780410092 0x109420f83e3090a 0x12c1978291016e) (w 0x9431583490aba 0x1062c380450072 0x10418485170561 0xa442b887b10cce))))) (q (q (q (q (w 0x9401c8441085e 0xe82020c0b70922 0x1fe25784a119e2 0x10428f8611076e) (w 0x18ac1a4855d0096 0x143ca8039004a 0x160028794804b 0x6c444182ef1a91)) (q (w 0x2dc237855d01a2 0xe60028cc1066e 0x23bc0de812f0741 0x142ae83490072) (w 0x50c3c64039808a 0x10632984d5091e 0xbfc04b80ab1989 0xd2401c834519e6))) (q (q (w 0x1419b8025008a 0x2a6c2de80908073 0x33cc441838d0742 0x1c014801f0702) (w 0x15741a480410072 0x109c012804508b2 0x7e0028337016e 0x8b45e2804d0bf1)) (q (w 0x162428f85270c32 0xd2410b8c9f0b2a 0x2dc237855d01a2 0x7c002862b008a) (w 0xe6024803e803f 0x1fca01fc8e10549 0x1062ae88830052 0xe341aa803f0f49)))) (q (q (q (w 0x16240d8804100ca 0x147c0c680290f66 0x1142ae83491106 0x116400f80bb0132) (w 0x25c0d8403f816e 0x167c19180dd178a 0x12f433e86810fe2 0x157415285ff014a)) (q (w 0xfc05d8005008a 0x7c3d98029031a 0xcb401c401f8132 0x182c06480298016) (w 0x149c2c480d70c32 0x15741a4803f003e 0x1bfa00fc005008a 0xc341cc88db191a))) (q (q (w 0x255460d8493092a 0x1ef43dc877b1886 0xf7c51c87b3111a 0x841c683551536) (w 0x16241e08915000e 0x51c0d485710b0a 0x183430984110bd2 0x2dfc441851f068a)) (q (w 0x15741a4801f177a 0x26402280b708b2 0xa200fc005004a 0x2dfc1f1860d083a) (w 0x12c0128045177a 0x7c14883490aba 0x202c00f82c5000a 0x17042fa4005816e))))))) (q (q (q (q (q (q (w 0x860648b08803f 0x11e2012c5a11059 0x39c08d40298ae2 0xfe2438bcc8073) (w 0x19ba020c2c51325 0x11632b8161036e 0x168c1ab89110889 0x3c1b540498976)) (q (w 0x13625e882c8097 0x1a4a012c4bd0049 0x39c19440978d46 0x1924209870d088e) (w 0x6ac15840998e8e 0x2962578a6e8137 0x116a055c4a708b9 0xf45e540ad8c4a))) (q (q (w 0xaac5da8c50816b 0x17fc5b040b78b42 0x41e11582268193 0xf142d584c30799) (w 0x4be1dd87788237 0x4f6193874d1291 0x1de20a1c2110ef1 0x2ac41db4147834e)) (q (w 0x1de20a6c27906ea 0x8343bc406180c2 0x586414800a829f 0x14f41aa81b91811) (w 0x3020b4c0e70a76 0xc8c4db82c106aa 0x16dc07381690122 0xac52b40918c4e)))) (q (q (q (w 0xae1b3841915f2 0x277a060c3cf0fd1 0x5c3a041698af2 0x68e16b886a82f7) (w 0x282206dc46901b5 0x1e5a0d3c57d0e6e 0x15ac3bc41ab8062 0x6fe00487aa8377)) (q (w 0xa0a0a9c6a102a5 0x60417d41cb8c56 0x7e623484f683e3 0x253a100c4770401) (w 0x24513406780ce 0x8162d683108407 0x2e2057c181015d 0x135438c40b98b52))) (q (q (w 0x5560c081548417 0x46a106c181092d 0x75c1a9411b86ae 0x8462b4877883af) (w 0x1de210bc27b0ef1 0x6843bc422384fa 0x89e2b687788343 0x1de2115c54d0ef1)) (q (w 0x154c3bc42338aca 0x8f62ac87788477 0x1de2129c2db0ef1 0x9d43bc425584ee) (w 0x1ce039877884bb 0x1de203ac0750ef1 0x1743bc406b80d6 0x196032877880bb))))) (q (q (q (q (w 0x1de20d2c1a50ef1 0xb4c3bc426b85b2 0x73e0e7877884e7 0x1de20e9c1d30ef1) (w 0x6a43bc41d983b2 0x1be03787788353 0x1de20eac1d50ef1 0x8243bc40d981b2)) (q (w 0x83e10787788413 0x7920f1c1e703c5 0x79c0da41e583ce 0x6c60f381b0836b) (w 0xbb20d9c1e70365 0x79c2b7427583ce 0x9ee0f382ee84ef 0xba213ec1e705cd))) (q (q (w 0x8e40d841e783ce 0x15020d8c51f0a46 0x1d41c7423991ea 0x16b428a428388ca) (w 0x34606887a88537 0xac63ca81d50015 0x8e215cc4c919d1 0x197c28842398c5e)) (q (w 0xaee15282a70c06 0x7dc0f98a1f1219 0x234302897a8587 0x1f9c382408d8542) (w 0x3a41e580988597 0x20345bd88a7117e 0xb4632184bd17d6 0xa92169c4691231)))) (q (q (q (w 0xb6605f811f0022 0xcc40b582df0101 0x2102040c0d502ce 0x125425f84e30556) (w 0x95410e41678c86 0x79c03a416b8446 0x49a16dc12d0256 0x22a2003c00708e2)) (q (w 0x180407386b90a5e 0xc8c30c83ac824f 0xdfc06e82c7059a 0x1f12173c62f11ea) (w 0x1f0c3cc82ad021a 0x14b437e410d88b2 0xc2c2c88cc3141a 0x15cc2c98ab513c6))) (q (q (w 0x1ed439587c50c86 0x4363e18195021a 0xba601b803b023d 0x502175c85715ad) (w 0x5c41758a8b0942 0xda40ec853e8283 0x141c0d488d883b3 0x89c31e41a98456)) (q (w 0x185c0d8422b84a6 0x42e181810a8363 0xb1c16683bf041d 0x50e111814284a7) (w 0x232111c14706e5 0x92444b408d832a 0xc1a124c267153a 0xf2422342cd8616)))))) (q (q (q (q (q (w 0x21b41cc42ed8892 0xbbe5fa8579185a 0x53a178c22711a9 0x8bc104425384a6) (w 0x11bc11542098592 0xbac005422b8c4a 0x216042808b045f 0x15841a481b10b31)) (q (w 0x24dc49584a88363 0x140c494867f1012 0x66428842f38c86 0x12f40cb41998afe) (w 0x6ec2db81d885f7 0xac614c82b083b3 0x13ea17fc63b19b9 0x7e44bf830388d2))) (q (q (w 0x184035800a860f 0xbf40d0831480c3 0x21c1d0406b84e6 0x1f604e809f00fa) (w 0x7fa043c08b0741 0x27624984950cbe 0x50a0ffc2470239 0x4c51f41438342)) (q (w 0x47468681228027 0x4cc07880608343 0x1ec10b80a08267 0x189c525407b8302) (w 0x9540e9820e8143 0x85c12842478476 0x2840b5858e842f 0x189c267832112f2)))) (q (q (q (w 0x1a8c3f6823b0b6e 0x22412e82608143 0x5ae2e281d30672 0x20ea044c08903c9) (w 0xb7c04d41d383d6 0x2c8c044816c8137 0x29a400582990276 0x5d41d081f106e2)) (q (w 0x29a2044c62b0416 0x1e469983a106e2 0x424081800b00d2 0x1e6315820b0112) (w 0x22626a813f02a9 0x2f342ff84e50a85 0xa3c15f80570096 0x1b3c5f88891170e))) (q (q (w 0x40e07381e10382 0xb0415f828d13cd 0x4fe23386f88277 0x7a422980f507a1) (w 0x1064135810100ea 0x217c52b40f588b2 0x1164175814107a2 0x18a422c844d02e2)) (q (w 0x28d462141018832 0x136c08041418426 0x6ec03a861c8203 0x11c1d987f482db) (w 0x10641b28a2b0712 0x27a023c34308b2 0x21e0c08407010e 0x17602e81d518fd))))) (q (q (q (q (w 0x177204fc06d0015 0xc3437c417184d2 0x7964cf81758616 0x23bc087835f045d) (w 0x43e22c84190c62 0xe82105c4f30725 0x31403040e381c6 0x3d631880f4818b)) (q (w 0x4b609880c50259 0x10641af885d10e5 0x4c63d784630c46 0x12e452689a302d1) (w 0x84e21087a682d3 0x8be2d384c3126d 0x1c12012c0e70049 0x94626082cf0f1e))) (q (q (w 0x340212ec01b0e25 0x482130c0e7050e 0x29f40574037806e 0x9a60f08d02815f) (w 0xa360de8b5710a1 0x14214cc7351505 0x261429e405182f2 0x18ac2db88f518f6)) (q (w 0x3a410342bf8376 0x4a2103c6c50ab6 0x3e40bf88ef00c2 0x12b2030c0cf04d6) (w 0x4a60bf80f908e2 0x34da16fc5c31615 0x9ac0c38b33018a 0x11d40b240c588da)))) (q (q (q (w 0x5664e5815884d7 0xbae45286090c1a 0x1ea213ec27d044d 0x9f440c42fd9832) (w 0x21943d4427d9652 0xc4e09887a48623 0xbc2175c22705d5 0x941728769120a)) (q (w 0x1ec43ca88190f66 0x8ac23781bf0f4e 0x4c43d787a5044e 0x17fc205803e804b) (w 0x157c4e88285122e 0xfe0ca85a1097a 0x5640ed861b0431 0x1ecc326827d1162))) (q (q (w 0x1e94088803f1022 0x4c400487ab0f4e 0x52c0d887a904b6 0x12c401287af08de) (w 0x1eb43d883830f62 0xfe1fd83a0804b 0xe4c2cc86170b99 0x4b20acc46f0692)) (q (w 0x33c239817f0266 0x4ce56b81b0825b 0x11ac35384ab05d5 0x6c409983108363) (w 0x2ec23586a70956 0x1ebc01287b10a32 0x6c624983ee804b 0x229c16c81e11799)))))))) (q (q (q (q (q (q (q (w 0x12f40e4828701ce 0x6fc5bb87a68433 0x9f618987af004a 0xe3c3d4833d07a5) (w 0x196c12d806502b2 0x1cea175c46f044e 0x96c1758363119e 0x8ac3ca80e708de)) (q (w 0xbac2488aa885d7 0x19400542eb82f2 0xd8c42b406580de 0x1940ac838f19ee) (w 0x89c00483490042 0xfec31a402188de 0x2402037c1f10742 0x22c10b8d330292))) (q (q (w 0x1cc037825b10ae 0xbac0de8759137a 0x6fc23782270f66 0xc4c3d7802504fa) (w 0x1af2037c7ad0f4e 0x322c2e4848701ca 0xfbc37c8bf50cc2 0x22e25b804509ca)) (q (w 0x1e543ac833700f1 0x12f403ccbf90f66 0x6fc23780090262 0xc4c022817902ee) (w 0x6fa0acc7af004a 0x4c40ac807912a6 0x5dc0df846f0012 0x1bc189804502f2)))) (q (q (q (w 0x1eb43d387af004a 0xb94096876880df 0x4b603780798f5e 0x4b40df802d05f9) (w 0x1eb43d7802500de 0x17a44c184a480df 0x12d40c1848d161a 0x1ecc281857312a6)) (q (w 0x11ac00487a90f56 0x89c0108af5094e 0x11ac012865b0262 0x6fa010c7af00de) (w 0x84099802505fa 0x1ebc037846b094e 0x2c084805c8043 0x8601087ac804b))) (q (q (w 0x125427281c91799 0x265c14f866680bb 0x12d427389b480df 0x4ce25e8184825b) (w 0x8ac36987951676 0xc4c00487a70f56 0x1eca0acc7af0042 0x843d781590462)) (q (w 0x45608a879482b3 0x1e9c3d587b30456 0x1ebc00481590d3e 0x20e20acc3130042) (w 0x1aac2358183094e 0x5663d7802102b2 0x243d58bf90f29 0x6160ac83130f5e))))) (q (q (q (q (w 0x1eba0f8c0050f7d 0x3945d44217837e 0x42c67b804f0242 0x4c43f28513067a) (w 0x6542b3880b0012 0x143d4850302b2 0x12f435287b1042e 0x189448586ab0f4e)) (q (w 0xc4c3d78021030a 0x2ce4530800a8217 0x35c6514217881a 0x424005834b00d2) (w 0xcb40d982170916 0x23bc20680851176 0x42c0bb81790eb2 0x1448586ab0f4e))) (q (q (w 0x564098880b0ace 0x8433a81850c4a 0x8943d940858f5e 0x1ebc0c286250042) (w 0x1e603c8085810a 0x23ea06bc29704fd 0x2143b441098ace 0x6fc42780d08217)) (q (w 0x1e52085c7af0216 0x1ebc08587690212 0x8603c80850042 0x1c8a03cc0930b75) (w 0x1bf424a849317ba 0x190c1858ab50ae6 0x4dc4cf86d8810b 0xc9417c84b90ff6)))) (q (q (q (w 0x226c00b864b01d2 0x24e14382a3017a 0x19f2084c16912a5 0x332085c5a7097e) (w 0x30e466340cd8126 0x160c1f7413184ce 0x279c0134137859a 0xa1c1f78b610df2)) (q (w 0x4fe166813e804f 0x2d629980b50a69 0x1af20acc1cf0591 0x1c120b4c6ed039a) (w 0xb343f587e7078e 0x94407282dc830b 0x6ce321830509fe 0x25c20b9c1730545))) (q (q (w 0x30638282cf0182 0x306a0dfc4170a15 0xbda0e6c30d0afe 0x7d210bc749149e) (w 0x89632189ef192e 0x8ae3f382cd0181 0x8c63d981010f49 0x309a049c30b0125)) (q (w 0x6fc0a0427d850e 0x30b462183ef0926 0x6ac3d041418512 0x6fe18e87b08357) (w 0x8a6186822902e5 0x190c4f78c97112d 0x474019812284ff 0x5c61f881708067)))))) (q (q (q (q (q (w 0x16a000c00101dd 0x139c36581230066 0x10e400540ef949e 0x11c1d041a98352) (w 0x11e4fe84d909a6 0x6a628386510351 0x141c0d48adb10ad 0x170c06f41a9847a)) (q (w 0x1d4c15f40df95b6 0x23d468281d910ae 0xfe202803e83b3 0x252144c18d0701) (w 0x1640bc826f07e2 0x22a40e98242812b 0x52c00541d381ce 0xac419844f020a))) (q (q (w 0xc7457c8459139e 0x16ac1ad402b8042 0x1bf438e80b516a6 0x1efa082c6f50dd6) (w 0xd44b1414b8e16 0x41450c82e9023e 0xae01587b0806b 0x11a418181f905fd)) (q (w 0x2c02f807c820b 0x11c3d2407d93aa 0x2552023c7ab047a 0xb3c43380b902ce) (w 0x1b5400040b992e2 0x293c0778033023a 0xe9c49b817109ce 0x2e438285a90556)))) (q (q (q (w 0x63f382cd0c86 0x30b2077c2cd0595 0x1c1439289e315ce 0xc1408581b303be) (w 0x3bc05f8643117e 0x59e40684bd059e 0x12f44188b7d02b9 0x1d1c0d8809882e3)) (q (w 0x22fc077816702e2 0x12f44068b7b059e 0xac321804700f2 0x9a03cc231008f) (w 0x311c41e812109ca 0x2f445482451786 0x16ec3fc80e7017e 0x68432b4099850e))) (q (q (w 0xc24057875902f2 0x1ea442b857302e6 0x6a419b80df0f5a 0x8f43ca87b303b2) (w 0x20c4de815682cf 0x12d4005837915f6 0x2ef410186510472 0xe841a188771726)) (q (w 0xcdc16f87ad10ae 0x23bc3d981d9037a 0x59c05d879511ea 0x26411e84e10cb6) (w 0xac02380790f56 0x1e606f81ac808f 0x2e3c394805b027d 0x1d3414382410a06))))) (q (q (q (q (w 0x26600287a88107 0x4240bc87ad0106 0x1bfc37e86c703fe 0x90413e86bb0df2) (w 0x8c4049874d050e 0x37e1198aea8107 0xd2000c0830001 0xd63cd85030536)) (q (w 0xd4084c10f0f49 0xb3400087ad000a 0x11c32180830fce 0xec01b40018056) (w 0x1c1405b83c709ce 0x1ba435e819f185a 0x11f45268a4f0ae6 0x1fac48b8305074e))) (q (q (w 0x1ba01ac6430b42 0x236c43383990afa 0xa6c05a87050dfe 0x190c618879b0a06) (w 0xfbc24a8140806f 0x4243cd81cd006e 0x2f401a87ad000a 0x30c40418001017e)) (q (w 0x8c401580470c86 0x5d4249887c8003 0x2fc33786bd0732 0xb3c45f821901de) (w 0x30c440684bd0392 0x336a01ac64305f6 0x12ec27284950552 0xb640f0824f004e)))) (q (q (q (w 0x22a40e281c7050e 0x329a013c03501ce 0x110c29a84ed047e 0x180c37f8b530b4a) (w 0x4415382a5061a 0x48c01986f31882 0xce1668657023a 0x4d201bc49507e5)) (q (w 0x104c32284810392 0x2fd460e403b896e 0x1c0413880370076 0x1bfc37e86bb0dba) (w 0x2ed45e782a28107 0x169416684e9013a 0x47c0548bc6813b 0x14d4221860305b2))) (q (q (w 0x139c16a8bb50a72 0x2d62d28a4902f2 0x1e543ac88ef0049 0xf0c35e8355001a) (w 0x1b6c09c80b50392 0x1c8c39087250de2 0x169452481790092 0x1ea40c680de801b)) (q (w 0x1c5403b833f003a 0x1b6435e85710d9a 0x45c33089030db6 0x784322803b0392) (w 0x1694524800d096e 0xb340bc8083013a 0x3601380330092 0x342bc83ed0bb1))))))) (q (q (q (q (w 0xb3402480830b4a 0x4013803302f2 0x5ca006c02b008e 0xac006830d0af6) (w 0xd643008cfc801b 0x31043378c5f0242 0x7605e80bf0cae 0x784272805d0895)) (q (w 0x19bc6258bcc804b 0x2f405f8a491226 0xce00e811303c2 0x20c5fa830d0ccd) (w 0x941f780330b4a 0x740bc811303c2 0x124015800d017e 0x13ba006c0470002))) (q (q (w 0x2d4a00ec4bb056e 0x13bc15284430c06 0x310439683f50022 0xdc37b86f30342) (w 0x39409184950926 0xa92019c01d023a 0x15400883a91916 0x31041d18bc68023)) (q (w 0x12dc22185b50022 0x7401984ed09e2 0x39409182cd006a 0x46013811d01c2) (w 0xaea019c0990f59 0xdc18080330336 0x14cc2d786f480ab 0x1f741e186010dd6)))) (w 0x65c0e4805506ae 0x44166802709ca 0x66c00940278452 0x27)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,436896446412029977),(1,5963711797206095015914076960366596),(2,1974501),(3,8560325195773540106373),(4,2040039),(6,508960087763910681),(7,17593863946245),(8,170159794741738596393743504124999089987604),(9,463926290513207301),(12,405366852517666837),(14,463924093772226592),(15,72846488539933675336630447),(16,983093),(17,8744788131264694026292),(18,2535556245424434203213814294560772),(19,20771459319059887476609698813031161876),(20,8449599685440142737517),(21,1015861),(22,1875992),(23,2576175541549400078894363406999606),(24,16979533911),(25,917604),(26,38388006922706997456838681),(27,1837537373954220110),(28,3209981184398831288328),(29,698235964667900163703804739609),(31,14631444625),(32,15369691188),(33,8560320693277115842612),(34,309519165554809374606010613785),(35,459420491862835225),(36,508963389251969103),(37,2535581004224998302188050009178118),(38,572017632325853206),(40,436862909226819591),(48,12282175528),(50,9799016488),(51,1139547611030388788),(53,1139511322648936488),(54,972865490711134341),(55,4612172462718655569941),(57,9731907624),(58,10268778536),(60,1148545463832117438),(61,936843839980765224),(62,8043717261627619426449),(63,1148555360443539631),(64,1148522918474457140),(66,2576175538829464572208891725987884),(67,8892312542607792283784),(68,1148538311436017716),(69,11419241665796740741210629545439697639747717636114),(70,3726634157842379481129),(72,631422266376505425373113540633),(73,38388006895664506824204313),(74,4169401032363879833612),(75,1148550411231813822),(76,1974372),(77,1031422182813761588),(79,7969714099905612628102),(80,1148550411634614312),(82,923341288442593425),(85,123709555359796),(86,1121523865061089332),(87,1040452472819605649),(88,127008962437172),(89,12685000756),(92,38388006967742992052863020),(96,314474553042879618548479934508),(97,234198726703366148),(98,123707340300328),(99,10000425012),(100,563017579560869933),(101,143617669242685874627529613333),(102,2576175533992248471580747978055705),(104,1253476),(105,10268876852),(106,10000310324),(107,1085468127524167825),(108,136901613223976),(109,1843347),(111,129757741350952),(113,1126023615995297996),(116,69825297080375),(118,70125999554385141145075847),(119,38388006742539370580262932),(122,118209782161448),(123,495452587550908438),(127,127008022667399),(128,2089175),(129,2535581006038756214205941887082521),(130,17181712544),(131,55529901105197),(133,572024230469443663),(134,39881383447772037872493786493538869273),(135,1761463),(138,6715186856614311944217),(141,572025879065714767),(147,3800475183379724541977),(148,1499289),(150,633902376145386841458451284001),(151,1031427681042202664),(152,4686022496002326732808),(153,38387195238940656766492694),(155,972885280040640565),(157,4648827229846032924694),(158,14905541237433698803765),(159,2535437389880744603344391999913988),(161,72846340749789057327202344),(162,4685936913316292403225),(163,125905154768936),(165,1008924520742649877),(166,77077913267912831046582324),(167,8560118003803140194344),(168,1802393),(169,1148554810285105371),(170,9408839361381476212788),(172,74355948497810652570968104),(173,704564),(174,572010484829118496),(175,4648854256392002174998),(176,1040449721691324548),(177,508963389520404559),(178,14497194137),(180,982955220793479184595938246662),(181,1148544910317723688),(182,1085486271210659880),(183,846777896961876020),(184,38388006895679901597376533),(186,1783494176009527342),(189,166646381895917574),(194,314474553079777616892596232212),(196,138003206406292),(199,38385424153325907137044505),(200,463926289976598566),(203,463922444504342535),(204,563005485335617581),(209,1148554809278128180),(210,90718635196456),(211,563017030543646797),(213,963870384137904182),(215,125905155432500),(218,1026915284114505769),(219,391835709717291015),(221,16175145000),(222,2089179),(223,14362312825),(225,463926292795170823),(228,51682885181459),(229,140754602909879),(230,572025878931218477),(231,100617059360808),(232,16980049972),(233,3209981195944777162772),(234,100616522227752),(235,7969556449176353939497),(238,101708315557912),(239,314474552378742799696000426028),(240,53332421566486),(241,819750800901324841),(242,309503447969474755998441988100),(243,1116994424627699753),(244,101165338640517),(246,14698610836),(248,132506184351840),(253,563012082607030340),(254,4686036006805437079607),(256,9408961009154117541940),(257,77078319285472674971369662),(258,572013784303329327),(259,314465182945228724606957961220),(260,4990047223805073543605530114949160),(261,77682044212921552397172872),(262,9408830365177337749556),(263,8560118009300832550952),(264,136905372803112),(265,1761376),(266,220455974060076),(267,980486899010303955421402611788),(269,140203236384913),(271,85233956170207278378991634),(272,62127776047141),(273,8449437548705657290792),(274,572025875307241480),(275,16712015912),(276,68723033874452),(277,314474553042879616349389570068),(279,572025879736803407),(280,1032278),(281,15638241320),(283,1013430327178821785),(285,132506789404712),(286,15638257704),(291,8892371076208741384232),(292,4612194980714175127593),(293,15101173908),(296,38388006868658302424105004),(297,609136623815170812868958421032),(298,132503030849576),(300,12013690932),(301,14765719686),(302,405366852517666853),(303,4685972942113311342617),(304,38084373326079461861720089),(306,1783457341564592145),(308,123314603001753681254866966),(309,15101173913),(313,101717106917416),(314,1116994424628510761),(315,9150666052579048063017),(316,8892267488468502978696),(317,1116994422614433833),(319,4686036000204541780009),(320,7969660041314437996604),(321,8560257632985922347048),(322,572019281995980887),(324,15504023589),(326,2089185),(327,47832447107091),(328,12282388532),(329,12550823988),(330,123315045836211887536816206),(332,1360485669730347099899032106072221965416079364),(334,145691330953243),(341,572024230469304367),(342,7969556451925133008937),(343,828760198978109492),(344,6752314567129074941992),(345,846777896022474804),(348,463924641380343855),(350,9408839364679943987252),(353,309518863470797812551794163720),(354,1220660),(355,855785096552431766),(358,68723436593172),(359,69827377741886),(360,314474553042879639991171342361),(361,1013418780964036744),(363,136901614297140),(364,238718269719232517),(365,614083548195143309218762883125),(366,314474553079579449162203340806),(368,138003205890100),(369,9445854497300932665396),(371,69822255308792517060386856),(374,47834259382294),(375,20771479616322655425964912011175411718),(376,136905707946024),(377,314474552710833739215743172652),(378,982941922646356913473246666773),(384,224851335888900),(386,563017031214342189),(387,140754602959008),(391,274751466596843564),(395,16980091054),(396,140200014716980),(397,828760199582089268),(399,101167016558644),(405,787367950760942625581515055150),(406,12819292332),(407,140200551833772),(409,8412548518521824772136),(416,218258158952452),(423,125908712800453),(425,7969556445325311778857),(442,1148550408010080308),(443,1843333),(445,1121523861571182644),(446,70126220505428727356121113),(448,15504023716),(450,10000318516),(456,747680009971744820),(460,224306412503116),(462,55616048501530842670792756),(467,563017031214809165),(471,1085462628690698376),(472,562979093835259945),(475,140199410892852),(476,103366442246196),(478,1112492474402766900),(489,563012082741321796),(493,1044949476048052359),(496,28412966742138079974432772),(498,14765203604),(503,68725651234869),(507,1153058408301518900),(510,77078319244940828349309135),(512,140752589668557),(519,614083245963688405561469206581),(528,1843415),(533,123709756219444),(554,14497235077),(558,120960776290356),(560,127008694263961),(574,572025879736991852),(575,1148554810285105300),(579,238718270792998917),(589,8322490455),(590,37782658352987170354176022),(593,77380439906752664272273460),(601,122407539449927765715992580),(613,82473305399348),(639,69825095983126),(647,68726725288027),(653,9408695262138332397703),(685,51682885427219),(687,29139474259987),(710,508966138030661649),(712,4612194980714175078420),(729,123709957996704),(730,311994743623349224523654709292),(733,30830818381368988665061396),(735,65289226238651966130798740),(742,76171182117838041390915780),(747,15089896067288852135955),(756,14161658060),(811,15053106176229332672544),(812,4686035995257410584622),(814,563009333827764284),(822,4612140932571314167849),(823,1842001386330562566),(825,572025878931587117),(827,15369773204),(828,508929300431577105),(859,123314012683421475182051360),(861,213858904293420),(862,218254266122244),(863,633901471333153050184327233708),(864,222652312633348),(866,423386197419933718),(871,56630687752199),(872,3252501),(875,3219739),(878,3318043),(879,3350811),(883,3252517),(886,3252519),(892,217707194990636),(894,222105241501740),(895,224854020571180),(897,563003284902903825),(898,283758665985802284),(903,4685756755037546512428),(905,405366852517666820),(909,3252551),(911,119989097514885949637672964),(914,217709342736460),(915,224307217989731),(920,572025878461775924),(921,486444288650321940),(922,549493036447866899),(926,1085494518890045575),(927,13221642374),(930,1135037413527888044),(931,33854018585810625662386222),(934,572025875844210733),(935,571987392802971689),(953,14563606552),(960,16980090932),(961,55617339782623201728381015),(967,69827377741871),(998,1031414484353220741),(1007,139105000063164),(1013,572025879736934462),(1019,138003475005588),(1020,391847256133115929),(1021,34088551882774),(1024,10268893316),(1029,1777784),(1030,572025878663061551),(1034,302088200883787143912926838834),(1037,141295700902008),(1038,1148519072331514009),(1039,1148519072331612310),(1042,101708449775640),(1043,454896551404675113),(1047,136901614051380),(1053,30240126828564),(1054,423386197420032007),(1058,38387195238940656766623769),(1065,139102718148756),(1067,1810638),(1079,68726255394893),(1083,14497194132),(1084,10268876934),(1087,1148550411231936732),(1088,972878685320454277),(1089,127558718603428),(1099,454892702644117542),(1100,563012082606932016),(1101,32989040255012),(1107,4685909891719534927897),(1108,30240126844950),(1111,436871705521209361),(1113,1918646052142645919750),(1119,563017030140936269),(1122,120957017727124),(1123,3579060193706555678737),(1129,238708374114467845),(1131,37936372719621),(1133,314474553005990655443782287404),(1134,563000534983155732),(1138,436899747228942415),(1143,1499283),(1144,120409141018772),(1147,127004800630824),(1148,1121531562716233881),(1153,563017031214735452),(1155,972878685320454279),(1159,1148541615004664012),(1173,56631426015279),(1179,69827377872990),(1181,7969822190145161560196),(1186,1153045214564942031),(1187,1040432681274720431),(1190,8117414164831204016276),(1193,572025879736934494),(1194,69827377856604),(1202,1071978770998018193),(1203,8892371098751481725064),(1209,8892371098751481217159),(1215,140202833862860),(1220,508929300297359377),(1223,4612194980714644938793),(1225,15369691284),(1229,31131979875570177766735876),(1232,4685981958111746252841),(1233,1837530776884428881),(1238,495452590638030889),(1246,1318928),(1249,463926291654434857),(1258,936845490254913669),(1264,563012082607079492),(1265,572025879736918076),(1267,567488191557648428),(1270,508963389318750249),(1276,3542180230654153293840),(1277,4132476041012858945552),(1283,59380540940324),(1284,59380540940356),(1286,55531578957860),(1296,108312969494662),(1300,454889953395154949),(1316,495452589698260999),(1319,1783495277937418316),(1339,17114800369),(1340,896272957474005033),(1346,56631426162767),(1350,88255311515560969450618884),(1351,131398552535078),(1356,7969822190145161576595),(1367,55531914371117),(1380,16980418775),(1414,1013430876934627488),(1415,1013431976714764496),(1421,8892375602351109079176),(1434,30829748465705265861550086),(1451,15101280465),(1454,563017029805056045),(1460,828762948495523990),(1464,436871705521192977),(1467,4686036006804967399511),(1469,572025879535558743),(1475,423386197419933721),(1481,138003474841748),(1485,1135039063399309484),(1489,47833453633555),(1492,2804215865172004241414),(1502,124809335308436),(1507,1475820599486753849348),(1510,31133160660864922755940356),(1513,572013781216305199),(1518,572024230469533775),(1520,1783478785128718412),(1523,14765203589),(1525,572025878663061566),(1530,37783101318059662709833774),(1532,3800421122591875735577),(1537,9445881521099197178046),(1546,38386973868998523199995908),(1549,69827377856572),(1553,14942434723934132338750),(1558,68723436593188),(1560,572024229798355023),(1561,454917442997755909),(1568,1842020078028251140),(1569,68726724976693),(1572,30829748429675369062522886),(1580,391835709247488007),(1581,319781964573900807),(1583,123616465476733266517180420),(1584,563012081197621296),(1597,1148550411634393254),(1603,1783487578738401321),(1609,98530332310453589293457414),(1620,563012082606833700),(1623,17114587340),(1631,252566971723193293342576549927),(1632,12282159236),(1636,722987208043732522256977526788),(1645,391843406298685460),(1651,463924093772226582),(1653,508963389318815791),(1654,15101305038),(1655,62129655373872),(1661,1112516666678870180),(1662,463924642386616327),(1666,132506654990502),(1689,932333093527847048),(1691,7969822202790015082632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742961 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x16c145829d0151 0x10fc08f8013178e 0x4e1ac84b70886 0xfd401d86d70e5d) (w 0x4c275886f13f6 0x8a416680350b6a 0x15654288e48027 0x9c04c85030026)) (q (w 0x8a400881790f5a 0x19bc62080508023 0xdc35b4013817e 0x482009c7030026) (w 0x317c620860119fa 0x124c01b8bcd0cde 0x7405e80bf092a 0x27ec4378098804f))) (q (q (w 0x9c27684f1096e 0x443d6801d0026 0x1bc2be8bcc8027 0x2fc3d680990b6a) (w 0x2d7200ec3ef017a 0x15400e40278192 0x9401380990a06 0x2fc009811303c2)) (q (w 0x343d680350022 0x602380010056 0x3600082130f49 0x2c343fb85e901c5) (w 0x60c25384690496 0x4e210814a8023 0x60c00ec6ad0209 0x196c31986750f4e)))) (q (q (q (w 0x1eca012c5d30042 0x11e3d38027851a 0x33b45874025804a 0x1eac47b8d0508d2) (w 0x1e3c25a87a70812 0x943d685bb0456 0x1eac05087b280ab 0x943d680550f4e)) (q (w 0x1561be81fc804b 0x16e05d80110f4d 0xac000800d004a 0xc9416c8298804b) (w 0x39c0938bd30e9a 0x17632182870ff2 0x110c30182d91991 0x19bc37f81851256))) (q (q (w 0x1c941cc82dd0dce 0x11f41d38a490ae6 0xa142d08953060a 0x17408d86430fd6) (w 0x1417987a880ef 0x69c3d440838f5a 0xb3412880050106 0x1eb402e86430452)) (q (w 0x94023805b00ee 0x6000802b001a 0xd72006c66f0529 0x104c27f844501ca) (w 0x42012c3970982 0xa343ea405b8176 0x1de087879880bb 0x1443f83fd19d9))))) (q (q (q (q (w 0x10843d240838376 0x27617a81748133 0x28609f81eb031d 0x5d402b80530d79) (w 0x9fc1a9855f0586 0x1dc5b887a9032a 0x1eb400287a508b2 0x61440a40b5859a)) (q (w 0x4741ad828b014e 0x293c273871b0d7a 0x14c49b83a70972 0x8942d482ab00ae) (w 0xb3411480b90e0a 0x1dc321810b0b22 0x302053c0b50f4a 0x73461686fd0966))) (q (q (w 0x2d63db819504fe 0x1c1437e857d1845 0x65413f81d7185a 0x3260e687a8816f) (w 0x190c08780b70f35 0x1dc06480b788b2 0x2fc3d68005016a 0x21205ac0a7017a)) (q (w 0x190c182898f0492 0x2e638280b8810b 0x310c248818d0051 0x3052014c3ef185a) (w 0x16a40298937074e 0xd2401480b9044a 0xc143da80850f6e 0x2dc03b40858c86)))) (q (q (q (w 0x2d418280851326 0x29c05d80bf017a 0x79441340778c86 0x2161438487093a) (w 0x24e06680930139 0x143a780850f51 0x1d3c050883a813b 0x28614384870e9a)) (q (w 0x28404980130f69 0x1dc3a6874f010a 0x4e01580990002 0x1d3c3a680930141) (w 0x9442be82f280ef 0x7340eb8c2d0182 0x11a4019819504fe 0x1b0402b81688067))) (q (q (w 0x1be43f587270e6a 0xb3407786fd0dfe 0x216321830518b2 0x130c02c83a713f1) (w 0x1e3c09885a90556 0xc141668251010a 0xab402d80858c86 0xce23484e10066)) (q (w 0x1d3c3a683250195 0xce01987f903a6 0x16e0e985910109 0x6dc14f898902f9) (w 0x2fd437086bd1836 0x190c18286bb0df2 0x21605e80bf045e 0x4c42d480530019)))))) (q (q (q (q (q (w 0x4a006c251010a 0xce01580010066 0x1ccc2be82f30181 0x14e166822904fe) (w 0x7c440680350455 0xb3412887ad00a6 0x1af2029c1d30452 0x30b406086f90386)) (q (w 0x1efc0ca827f039a 0x2f405f87c3000a 0x1d1c38d8024810b 0xd40b888bf042e) (w 0x190c4068b7b097a 0x1f0c04e8084804b 0x32012c053004a 0x4343df83490052))) (q (q (w 0x8bc32183050ba6 0x81a006c0210176 0x1fe407381fd0cf6 0xc1402d80bf001a) (w 0x316a006c643004a 0x78422582ef0baa 0x72408981191886 0x1dc5f580ef0172)) (q (w 0x1144068b7b097a 0x8bc3218305001a 0xac0098033004a 0x25c1d0400d8002) (w 0x133c0e583370802 0x3411840138d46 0x2fc1d58340804b 0x1644654817500de)))) (q (q (q (w 0x263c0ca82490ae6 0xec42ff83048053 0x9e00680268067 0x6543368a0d0119) (w 0x13c2068086806b 0x1c7a027c2c30eb2 0x1640bc826511a6 0x30b42af8263009e)) (q (w 0x35c0274053832a 0x6e402c82c90eb2 0xcdc029889703ee 0x18cc3d3827b037a) (w 0xc3413087950c56 0x30b400687b3006a 0x9c3d6802b032a 0x1ea40008021004a))) (q (q (w 0x1f201ac7ad000a 0x4640fb404f807e 0x44c1344053854e 0x65c180803711ba) (w 0x64c1c087ab0092 0x4b40e48053031a 0xcdc477804f04c6 0x5e43ac8177037a)) (q (w 0xa243d54053808a 0x14c3ca8bf91136 0x196c31986b50f52 0xa43d380210ba6) (w 0x9401380350f66 0x14e0158001001a 0x1b6c330803b17e9 0x27b437f8215006e))))) (q (q (q (q (w 0x12401985ff0c06 0x266c64381f4806f 0x316408f80e10d7a 0xe644d18c608077) (w 0x4e420a80a880b7 0x78402d86df0602 0xa9401d81ef022e 0xde0248037090e)) (q (w 0xf422584bb0115 0x7cc133899b166a 0xa7c089811903ee 0x2ba01dc0bf017a) (w 0xcdc2a58079095e 0x5e43ca87590f56 0x1140198c59006e 0x1ecc02287a90076))) (q (q (w 0xcc130830b0612 0xd401487a700a6 0x4012800d004e 0x1cfa000c7690056) (w 0x6ec0328b1b12e6 0x1184000400d88d2 0x963d387ab0f4a 0xd841d0846d046d)) (q (w 0x1d4204896702da 0x9e3d3800108da 0x1e9c01380c50f39 0x3c416d40278002) (w 0x11b40108633001a 0x1cf443c8001030e 0x9c15a87a70002 0x18cc00e400d8f5a)))) (q (q (q (w 0x61c01085d30cea 0x1e9c01080310002 0x82a006c00d004a 0x762368be70696) (w 0x11a012c0cf0001 0x582006c7ab001a 0xd9407f82830696 0x1840004027847a)) (q (w 0xa840bd82a28053 0xa015c0010222 0xaa001c6d10dda 0xf82015c28701d6) (w 0xa8400b80010222 0x2f82019c2870546 0x22a412280330656 0xc383802b0ff6))) (q (q (w 0x44415082a3002e 0xe00682870002 0x57c0bf80dd05b5 0xa1c15a8633004a) (w 0xc186800108e2 0x8c401887b10042 0x16fa001c5290042 0x3f4092832f1442)) (q (w 0x34dc129822d01e6 0x1e54313820f029e 0x44441287b311ee 0xc11e807508e2) (w 0x11c416d40038002 0x31240bf86c501ba 0x1ec4012880d0e9a 0xad401880010c66))))))) (q (q (q (q (q (q (w 0x12f40748287107a 0x14a40018021001a 0x12f41738794802f 0x2094294800d0006) (w 0xe0008111002e 0xc00080270f49 0x4dc4f340038f56 0x37440087fb0696)) (q (w 0xad4319817f05b6 0x9400084710042 0x34428182b90332 0xc43d880030002) (w 0xac2006c7a50042 0x3e440e881f03d2 0x1ecc3ca8111104a 0x87a006c001001a))) (q (q (w 0x30c446d81df0dba 0x156c01980e9027a 0x1a045bd80030e9a 0x22fc3ca84bd0c86) (w 0x72001c643097a 0x41440086ad0376 0x18cc0c3802505b6 0x1d423880310cea)) (q (w 0xc3d380210002 0x126c0104003801a 0xe3d280290006 0x9407d817f081d) (w 0xc00080210c66 0x3407a8000801b 0x220449d40038006 0x4238802502fe)))) (q (q (q (w 0x84001863303ce 0x360a48d328007 0x5e47880a50741 0x600181290001) (w 0xe00087810fbd 0x11a42a585cd0085 0x7600085070692 0x822010c0010081)) (q (w 0x51c1a4823319f6 0x409782730522 0x6fc56487b0804b 0x8c21d40278f5e) (w 0xb143c088530006 0xb143fb80010962 0x10da001c0010962 0x10c2e68617058a))) (q (q (w 0x11bc011c3490ac2 0xa60028001004e 0xa4013846f0005 0x9e00084ca8007) (w 0xa600081af0f99 0x1714015c3391805 0xd3c42b80b31726 0xce00081bd002e)) (q (w 0xd6073813305a1 0x2ef201bc0050f59 0x196c162809b1736 0x220c00086190006) (w 0x51c1a4823301be 0xee01b80010ba6 0x324a01ec2c50021 0x10541478ba305da))))) (q (q (q (q (w 0x106073871b0d7a 0x32fa010c0210f49 0x229c25e825f117e 0x10e32180e7009a) (w 0xf6000803d0f81 0x10c01e854b00a9 0x39c27f8037045e 0x8401d8003028a)) (q (w 0x9b409d403d805a 0x70407b85a50206 0xb14019404381ce 0x1ad43ac821b137a) (w 0x4001865b0f66 0xec46380430f56 0x1384001802d0042 0xce01e80370ba6))) (q (q (w 0x1b8a01ec0011165 0x47c02b817d0082 0xa3c33c803d19b6 0x10607381c10d9e) (w 0x1043d5801d0f4d 0xcc2e980030cb6 0xec01b802d0042 0xe140ea8024803b)) (q (w 0x19da012c2730446 0x30a019c001058a 0x2dc40db80e1002a 0x5e445780951312) (w 0x743ca40158002 0x960008024803b 0x146a01bc1b90079 0xee000829103b6)))) (q (q (q (w 0xec00580690051 0x1d643d988ef076e 0x1e9c00a832d16ee 0x1eac00280330f5a) (w 0xa4405882c50136 0x84016801d004a 0x8a00ec0010006 0x400e80030cb6)) (q (w 0xe00e846f000a 0x532002c0010155 0x2a00ec0010302 0xaba010c05f00d2) (w 0x415940238002 0xa600082c4804b 0x352016c001018d 0x412c40338002))) (q (q (w 0xf6000819c8077 0xa4a020c0010521 0x417040458002 0x12600081dc808f) (w 0xc62026c0010165 0x418d40538002 0x15e000815a80ab 0xcca02dc001063d)) (q (w 0x40b7405f8002 0x1a6000837480c3 0xe42037c00106f5 0x41ce40778002) (w 0x21600083b680fb 0xc3a043c0010779 0x41dc408b8002 0x24e00083f6811b)))))) (q (q (q (q (q (w 0x1c3a033c00100cd 0x454640958002 0x2660008730812f 0x2b204dc0010cb1) (w 0x422e409d8002 0x29600081d08143 0x34a053c0010855 0x417140a98002)) (q (w 0x2b600082d68157 0x20ba058c0010401 0x40aa40b38002 0x2de00082bc816b) (w 0x128a05cc0010419 0x406c40bd8002 0x30600081a4817f 0x9ca061c0010345))) (q (q (w 0x403540c58002 0x31e000814280d7 0x222040c0010101 0x187c05840018002) (w 0x200454c800a8113 0x872058c9071102 0x5fc0584045808a 0x18400540b188e2)) (q (w 0x3040114061811a 0xc5c03040338066 0xcb416381cf03aa 0x186062804100d6) (w 0xc3b789a10ee1 0x23600187a880d7 0xc9433988db0135 0x12f41678937040a)))) (q (q (q (w 0x1ebc0df850300ae 0xc02b843d0f52 0x31c022805a8183 0x1eac03a823b048e) (w 0x30402487690f5a 0x1ebc01a849a808b 0x2da2022c057008a 0x330402d80c5039e)) (q (w 0x6ac06280410066 0x33040304075887a 0x1e7c06280410066 0x15c02280750fae) (w 0x15412a86be8067 0x6ec2cf802900b6 0x10432d84bd126e 0x1eb402b8003018a))) (q (q (w 0x196c35780450f2a 0x1ec2019c6750066 0x11601980bf014a 0x215c3a283f9003d) (w 0x16c050805504aa 0x183430780030052 0x84405f846f05e2 0x11432d80330f5a)) (q (w 0xce24d87ae803f 0x5443b4404580ae 0xb3c126809b0922 0x11402b84bd126e) (w 0x140c5d48c3280c3 0x1d1c02c8b710602 0x13bc0ae89fb0732 0x1d625e81c9036e))))) (q (q (q (q (w 0x9e41d7804d1299 0x5e43ac840d0042 0x1eb43d4807502ee 0x1e5401488ef0006) (w 0x12442498495049a 0x2641678937006a 0x15c00f84bd00c2 0x1540da4035808a)) (q (w 0x2cc04388f880ab 0x8d422a81b480c3 0x1bc03080758c1a 0x2a4059846f11f2) (w 0x452030c5670006 0x1eac2378567013a 0x1eb403087690012 0x7e01a801f00ae))) (q (q (w 0x2a403e849107c9 0x1da40468049006b 0x1804557809480c3 0x15cc16784471836) (w 0x12f403080e70f52 0xc022801f00ae 0x278c287802e80c3 0x15cc32184bd17ba)) (q (w 0x16c4a387c8805f 0x1e6c02f80410f06 0x1840178003097a 0x17e022801f00ae) (w 0x9b408388d70e25 0x2f7404a8493092a 0x12f41678c1b12aa 0x15c3d485730c86)))) (q (q (q (w 0xc00f805f008a 0x17c017808c80bf 0xbe022801f00ae 0xc00f85d300cd) (w 0x18fa02fc02f0f62 0x2fc3198773044e 0x2f403a808680c3 0x1ac05980a90156)) (q (w 0x18cc004877300c2 0x2fc31f40618006 0x1eac422846f044e 0xbc004805700c2) (w 0x174c02f865b0d62 0x1863ca8675003e 0x1ac4030846f0125 0x174c33a805f0cb6))) (q (q (w 0x7e3d3802f003e 0x7c008c0290021 0xc02a8022803f 0x1aec372803c8047) (w 0xf62678082805f 0x1c4c01783ed0441 0xcd40ac401b8036 0xbe31580c50082)) (q (w 0xbc062804100b5 0x5ac03d8084805f 0x96a01fc073007e 0x31ea02ac06501da) (w 0x2e1c22581b906aa 0x15202fc091096a 0x36c25381ed0496 0x17a02ac4690052)))))))) (q (q (q (q (q (q (w 0xbc202fc0e70476 0x10ea030c61f017e 0x1eca032c18900fe 0x9745034067803e) (w 0x1ae2b983d302c6 0x1c9400c86e7012d 0x1c0c6738cdb001e 0x3e28180e702f2)) (q (w 0x1d64039840d0039 0x17c3d581e1001e 0x1ea4024800f81ce 0x3c3b440198006) (w 0x1ea401980190162 0x1e9400180670f2a 0x3e3d680670202 0x281c0d386470035))) (q (q (w 0x33ac0b1806b1412 0x662b9850f0a06 0x14432b85d70095 0x1eac01f875902f2) (w 0x6607381bd0032 0x4043d487a50092 0xd43d4401b8006 0x643b440358006)) (q (w 0x1ea4019801b006a 0x40400787a50f2a 0x1e9a007c00300ce 0xc400787ad007a) (w 0x1ebc03381010f4a 0xcf450487aa8033 0x129c02a843b047a 0xc23487a90052)))) (q (q (q (w 0xc240c680248037 0x962b98281140e 0x1ea401985730035 0x6400787a70f4a) (w 0x3e00180670202 0x2784083860302bd 0x6600f85730cba 0x184033802f001d)) (q (w 0x24ac09d400f80ce 0x3c00f81c10582 0x374013809e8037 0x32bc1f3808f0036) (w 0xa40f683a102fe 0x2a00dc47102ca 0x1b40958063004e 0x2e0bf84710052))) (q (q (w 0x5941d083f90035 0x140c014847103da 0x26b42cf81c10322 0x23400789c306aa) (w 0x78c12b80788037 0x1544682836107b6 0x5941d083f90f56 0x3c014847103da)) (q (w 0xec011401b8036 0x9e00e89d50042 0x19c3d6801b0ed1 0x6e03380530f2a) (w 0x7620680210039 0x16ca00dc01b0ed1 0x29c1358b57121e 0x186c011402f8316))))) (q (q (q (q (w 0xa4002837704ea 0x9a002c00f08d2 0x1d644de8069081a 0xa4319811104ea) (w 0x3c02b88c7001e 0x1e9c033801b0f2a 0x29dc3d740278f5a 0x9e01387ad00ce)) (q (w 0x374072803700ed 0x1d645b888af0146 0x3c15a88ef003a 0x15c0138067003e) (w 0x763d387ad0036 0x16c011834b00c9 0x3c31580410052 0x29dc08880048047))) (q (q (w 0x1600e80670036 0xe200dc01f00b9 0x1400d402780b2 0x740338013003a) (w 0x1600f801d00ba 0x170c2e2804d002d 0x1c400388008027 0x1dc413b875d0016)) (q (w 0x80a003c003001e 0x200426e80470102 0x2314238800b10ae 0x84006825a8017) (w 0x259405a80b706c6 0x21dc1d084dd0302 0x2a006c02903da 0x1c4de87690052)))) (q (q (q (w 0x163428785d300d6 0xc43d885730f4e 0x1403381010f4a 0xc00787af0f52) (w 0x99c323808a800f 0x2264481866704da 0x15cc00383ed092a 0x143d380310f62)) (q (w 0x19c08087a50f52 0x1e001800f0f5e 0x1c033802f0ed1 0x2e4c01580b8800f) (w 0x26f419e84910026 0x1eac3ac801900fa 0x9d400a80430052 0x174c3d487a70d6a))) (q (q (w 0x11432d80050222 0x7c003805701ce 0x1e540338003001e 0x4e463800e8017) (w 0x1eac1848491015d 0x1c4c035865d03f6 0x22646778a2907da 0x23bc0c0804f04c6)) (q (w 0x1ecc3ac80290002 0x15cc2c6850f000e 0x7c0078005011a 0x15c00580450f4e) (w 0x9440d40018022 0x2a423980b30156 0x1ecc30f87a90c66 0x400487ab000a)))))) (q (q (q (w 0x32003c003003e 0x1ecc0098759151e 0x70402b87a90a06 0x18cc40580090f56) (w 0x7c00780030002 0x1e9c3ca80070ed2 0x18cc4058022800f 0x1ecc0038001015a)) (q (w 0x9c3ac4007803e 0xb4a005c00f00ae 0x243d587a914f2 0x5dc05d800b0042) (w 0x1e543b486a1060e 0x22423f802d0186 0x174c00387b30002 0x7c001800f000a))) (q (w 0xe844bf89448007 0x11fc00183430862 0x1ecc00386a102a6 0x7c00080050ba6) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h52 h58 h59 h64 h78 h79 h96 h100 h106 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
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
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2742961 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1023,(R u100 Z2048 100),(R u57 Z2926 57)⟩,⟨(R u78 Z290 78),Z1227,(R Z2299 u173 173),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z548,(R u85 Z1487 85),Z2488,Z3545⟩,⟨(R u79 (R u78 Z805 78) 79),(R u100 Z1858 100),(R Z2776 u53 53),Z4027⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1077 21),(R u121 Z2106 121),(R u121 Z3027 121)⟩,⟨Z405,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u106 (R u78 Z2362 78) 106),Z3296⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1548 u96 96),(R Z2589 u122 122),Z3661⟩,⟨Z920,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2811,Z4063⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1131 21),Z2183,Z3105⟩,⟨(R (R Z481 u14 14) u42 42),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2394,Z3325⟩,⟨(R u78 Z651 78),(R (R (R Z1734 u33 33) u36 36) u42 42),Z2644,Z3774⟩,⟨Z945,Z1958,Z2842,Z4134⟩⟩,⟨⟨Z175,Z1180,Z2256,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z516,Z1435,Z2435,Z3469⟩,⟨(R u79 Z752 79),(R u100 Z1797 100),(R u100 Z2687 100),Z3916⟩,⟨Z982,(R u101 Z1997 101),Z2887,Z982⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1037,(R u100 Z2054 100),(R u121 Z2935 121)⟩,⟨(R u79 Z334 79),(R u57 Z1242 57),(R u101 Z2316 101),Z3246⟩,⟨(R u79 Z555 79),Z1500,Z2541,Z3610⟩,⟨(R u79 Z812 79),(R u100 Z1865 100),Z2792,Z4033⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1083 21),(R u106 Z2148 106),(R u121 Z3037 121)⟩,⟨(R Z429 u137 137),Z1328,(R u78 Z2370 78),Z3304⟩,⟨Z612,(R (R Z1574 u15 15) u32 32),Z2594,Z3668⟩,⟨Z925,(R u37 Z1908 37),Z2815,(R (R Z4071 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1142 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨(R u106 (R u78 Z492 78) 106),Z1389,(R u79 Z2415 79),Z3352⟩,⟨(R u78 Z706 78),(R u106 (R u100 Z1752 100) 106),Z2675,Z3821⟩,⟨(R Z957 u17 17),(R u37 Z1969 37),Z2852,Z4141⟩⟩,⟨⟨(R u100 Z180 100),Z1192,(R u106 (R u100 Z2260 100) 106),Z3198⟩,⟨Z528,(R Z1442 u96 96),Z2450,Z3495⟩,⟨(R u79 Z761 79),(R u100 Z1801 100),Z2691,(R (R Z3925 u32 32) u96 96)⟩,⟨Z990,Z2011,Z2895,Z990⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1041,Z2064,(R u121 Z2939 121)⟩,⟨(R u79 Z346 79),(R u121 Z1265 121),Z2329,Z3260⟩,⟨Z565,(R (R Z1524 u14 14) u32 32),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3632⟩,⟨Z896,(R u100 Z1869 100),Z2796,Z4046⟩⟩,⟨⟨Z88,(R u85 Z1105 85),(R u106 Z2161 106),(R u121 Z3041 121)⟩,⟨(R u65 Z441 65),(R Z1339 u122 122),(R u106 (R u78 Z2374 78) 106),(R Z3314 u96 96)⟩,⟨Z616,(R u79 Z1595 79),Z2613,Z3692⟩,⟨(R Z930 u81 81),(R u101 Z1932 101),Z2826,(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨Z146,(R u85 Z1156 85),Z2219,(R u121 Z3138 121)⟩,⟨(R u106 Z500 106),Z1393,Z2420,Z3415⟩,⟨(R u78 Z715 78),(R u106 Z1756 106),(R u100 Z2679 100),Z3866⟩,⟨Z968,(R u37 Z1974 37),(R Z2858 u117 117),Z4152⟩⟩,⟨⟨(R u100 Z185 100),(R Z1203 u32 32),(R u106 (R u100 Z2264 100) 106),(R Z3209 u122 122)⟩,⟨(R u79 Z539 79),(R u21 Z1449 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3505⟩,⟨(R u79 Z774 79),(R Z1817 u97 97),Z2753,Z3933⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2031,Z2906,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1062 85),(R u121 (R u106 Z2093 106) 121),(R u121 Z2943 121)⟩,⟨Z401,(R u121 Z1277 121),(R (R Z2354 u14 14) u42 42),Z3291⟩,⟨Z576,(R u78 Z1543 78),Z2579,Z3644⟩,⟨Z901,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2802 u117 117),Z4056⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1109 85),(R (R u106 Z2168 106) u122 122),(R Z3100 u122 122)⟩,⟨Z455,Z1358,Z2385,Z3318⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u79 Z1599 79),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3746⟩,⟨Z936,(R u101 Z1937 101),Z2838,Z4126⟩⟩,⟨⟨Z158,(R u85 Z1167 85),(R u106 (R u100 Z2251 100) 106),(R Z3155 u117 117)⟩,⟨(R u106 (R u78 Z504 78) 106),Z1428,(R u79 Z2426 79),Z3445⟩,⟨(R u78 Z720 78),Z1785,(R u100 Z2683 100),(R (R Z3903 u32 32) u96 96)⟩,⟨Z972,(R u101 Z1987 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4166⟩⟩,⟨⟨(R u78 Z284 78),Z1218,(R u100 Z2269 100),Z3227⟩,⟨(R u79 Z544 79),(R Z1470 u157 157),Z2483,Z3521⟩,⟨Z795,(R u100 Z1849 100),Z2767,(R (R Z4019 u32 32) u96 96)⟩,⟨Z1016,(R u100 Z2043 100),Z2911,Z1016⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1026,(R u100 Z2049 100),(R u57 Z2927 57)⟩,⟨(R u78 Z291 78),(R Z1230 u96 96),(R u101 Z2304 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z550 79),(R u85 Z1490 85),(R u57 Z2490 57),Z3598⟩,⟨(R u79 (R u78 Z807 78) 79),(R u100 Z1859 100),(R Z2778 u53 53),Z4030⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1078 21),(R u121 Z2109 121),(R u121 Z3028 121)⟩,⟨(R u1 Z408 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u106 Z2366 106),Z3298⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1553,(R Z2591 u122 122),Z3663⟩,⟨Z922,Z1905,Z2812,Z4064⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1133 21),Z2188,(R u57 Z3106 57)⟩,⟨(R (R Z484 u14 14) u42 42),Z1369,Z2399,Z3327⟩,⟨(R u79 Z660 79),(R u106 (R u100 Z1749 100) 106),Z2645,Z3816⟩,⟨Z946,(R u37 Z1959 37),Z2849,Z4137⟩⟩,⟨⟨(R u100 Z176 100),Z1182,(R u100 Z2257 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z520,Z1436,Z2437,Z3471⟩,⟨(R u79 Z754 79),(R u100 Z1798 100),Z2688,Z3917⟩,⟨(R Z983 u81 81),(R u101 Z1998 101),Z2888,(R Z983 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1038,(R u100 Z2055 100),(R u121 Z2936 121)⟩,⟨(R u79 Z335 79),(R u57 Z1245 57),(R u101 Z2317 101),Z3252⟩,⟨(R u79 Z556 79),Z1507,Z2548,Z3611⟩,⟨(R u78 Z816 78),(R u100 Z1866 100),Z2793,(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1085 21),(R u106 Z2152 106),(R u121 Z3038 121)⟩,⟨(R u65 Z434 65),(R Z1336 u122 122),(R u78 Z2371 78),Z3307⟩,⟨Z613,(R (R Z1577 u15 15) u32 32),Z2606,Z3670⟩,⟨Z927,(R u37 Z1910 37),Z2823,(R (R Z4072 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1143 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨(R u106 Z495 106),Z1390,Z2416,Z3353⟩,⟨(R u78 Z707 78),(R u106 (R u100 Z1753 100) 106),(R u100 Z2676 100),Z3823⟩,⟨(R Z959 u17 17),(R u37 Z1970 37),(R Z2853 u117 117),Z4145⟩⟩,⟨⟨Z181,Z1194,(R u106 Z2261 106),Z3204⟩,⟨Z532,(R Z1443 u96 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3500⟩,⟨(R u79 Z762 79),Z1808,(R u100 Z2692 100),Z3930⟩,⟨Z992,Z2019,Z2899,Z992⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1046 21),(R u57 Z2076 57),(R u121 Z2940 121)⟩,⟨Z370,(R u121 Z1268 121),Z2332,Z3261⟩,⟨Z566,(R u78 Z1532 78),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3635⟩,⟨Z897,(R u100 Z1870 100),Z2797,Z4049⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1106 85),(R (R u106 Z2164 106) u122 122),Z3052⟩,⟨(R u65 Z443 65),(R Z1340 u122 122),(R u78 Z2375 78),(R Z3315 u96 96)⟩,⟨Z617,(R u79 Z1596 79),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3694⟩,⟨(R Z931 u81 81),(R u101 Z1933 101),(R Z2829 u53 53),(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨Z149,(R u85 Z1157 85),Z2220,(R u121 Z3143 121)⟩,⟨(R u106 Z501 106),Z1422,(R u79 Z2421 79),Z3424⟩,⟨(R u78 Z717 78),(R u106 Z1758 106),Z2680,Z3868⟩,⟨Z969,(R Z1983 u167 167),Z2859,Z4162⟩⟩,⟨⟨(R u100 Z186 100),(R Z1206 u32 32),(R u106 Z2265 106),(R Z3210 u122 122)⟩,⟨Z541,(R u21 Z1452 21),Z2475,Z3506⟩,⟨(R u79 Z775 79),(R u100 Z1845 100),Z2764,Z3937⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z2033 u36 36),Z2907,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1066 85),(R u121 (R u106 Z2096 106) 121),(R u121 Z2944 121)⟩,⟨Z402,Z1288,(R u106 Z2356 106),Z3292⟩,⟨(R (R Z586 u28 28) u140 140),Z1544,Z2583,Z3645⟩,⟨Z903,(R u101 Z1889 101),(R Z2803 u117 117),Z4057⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1111 85),(R (R u106 Z2169 106) u122 122),(R Z3101 u122 122)⟩,⟨Z459,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2387,Z3319⟩,⟨(R u79 (R u78 Z645 78) 79),(R Z1601 u96 96),Z2641,Z3747⟩,⟨Z941,(R u101 Z1939 101),Z2839,Z4129⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1168 85),(R u106 Z2252 106),Z3158⟩,⟨(R u106 Z505 106),Z1429,(R u79 Z2427 79),Z3446⟩,⟨(R u78 Z721 78),(R (R Z1787 u33 33) u36 36),Z2684,Z3908⟩,⟨Z979,(R u101 Z1988 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4167⟩⟩,⟨⟨(R u78 Z287 78),Z1220,Z2276,Z3231⟩,⟨(R u79 Z545 79),(R u85 Z1475 85),Z2484,Z3522⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u100 Z1853 100),Z2768,Z4024⟩,⟨Z1017,(R u100 Z2044 100),(R u57 Z2923 57),Z1017⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1027,(R u100 Z2050 100),(R u57 Z2928 57)⟩,⟨(R u79 Z331 79),Z1235,(R u101 Z2310 101),Z3239⟩,⟨(R u79 Z551 79),(R u85 Z1493 85),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3608⟩,⟨(R u79 Z808 79),(R u100 Z1860 100),Z2790,Z4031⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1080 21),(R u106 Z2144 106),(R u121 Z3029 121)⟩,⟨(R u1 Z415 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u106 Z2367 106),Z3301⟩,⟨Z592,Z1566,(R Z2592 u122 122),Z3665⟩,⟨Z923,(R u37 Z1906 37),Z2813,(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1140 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩,⟨(R u106 Z489 106),Z1375,Z2411,Z3328⟩,⟨(R u78 Z700 78),(R u100 Z1750 100),Z2646,Z3817⟩,⟨Z954,(R u37 Z1960 37),Z2850,Z4139⟩⟩,⟨⟨(R u100 Z177 100),Z1188,(R u100 Z2258 100),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z521,Z1440,Z2439,Z3488⟩,⟨(R u79 Z755 79),(R u100 Z1799 100),(R u100 Z2689 100),Z3922⟩,⟨(R Z985 u81 81),(R u101 Z2000 101),Z2893,(R Z985 u81 81)⟩⟩⟩,⟨⟨⟨Z35,Z1039,(R u100 Z2056 100),(R u121 Z2937 121)⟩,⟨(R u79 Z343 79),(R u57 Z1248 57),(R u101 Z2320 101),Z3258⟩,⟨(R u79 Z557 79),Z1518,Z2560,Z3612⟩,⟨Z883,(R u100 Z1867 100),Z2794,Z4041⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1103 85),(R u106 Z2154 106),(R u121 Z3039 121)⟩,⟨(R u65 Z437 65),(R Z1337 u122 122),(R u106 Z2372 106),(R Z3312 u96 96)⟩,⟨Z614,(R u79 Z1591 79),Z2607,Z3689⟩,⟨Z928,(R u37 Z1911 37),Z2824,(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨Z139,(R u21 Z1144 21),Z2217,(R u121 Z3132 121)⟩,⟨(R u78 Z496 78),Z1391,(R u79 Z2417 79),Z3376⟩,⟨(R u78 Z712 78),(R u100 Z1754 100),Z2677,Z3825⟩,⟨(R Z962 u17 17),(R u37 Z1971 37),(R Z2855 u117 117),Z4147⟩⟩,⟨⟨(R u100 Z182 100),Z1195,(R u106 Z2262 106),(R Z3205 u122 122)⟩,⟨(R Z533 u15 15),(R Z1445 u96 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3501⟩,⟨(R u79 Z771 79),Z1810,(R u100 Z2693 100),Z3931⟩,⟨Z995,Z2025,Z2900,Z995⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2080 57),(R u121 Z2941 121)⟩,⟨(R Z379 u136 136),(R u121 Z1271 121),Z2343,Z3262⟩,⟨Z567,Z1533,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3637⟩,⟨Z898,(R u37 Z1875 37),Z2798,(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1107 85),(R (R u106 Z2166 106) u122 122),Z3097⟩,⟨(R u65 Z446 65),Z1341,Z2382,(R Z3316 u96 96)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1597,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3703⟩,⟨(R Z932 u81 81),(R u101 Z1934 101),(R Z2830 u53 53),Z4124⟩⟩,⟨⟨Z152,(R u85 Z1159 85),Z2221,(R u121 Z3144 121)⟩,⟨(R u78 Z502 78),Z1423,(R u79 Z2424 79),Z3425⟩,⟨(R u78 Z718 78),Z1765,(R u100 Z2681 100),Z3901⟩,⟨Z970,(R u101 Z1985 101),Z2863,Z4164⟩⟩,⟨⟨(R u100 Z187 100),Z1214,(R u100 Z2267 100),Z3211⟩,⟨Z542,(R u21 Z1458 21),Z2477,Z3517⟩,⟨(R u79 Z776 79),(R u100 Z1846 100),Z2765,Z3938⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z2034 u36 36),Z2908,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 (R u106 Z2100 106) 121),(R (R u121 Z2945 121) u122 122)⟩,⟨Z403,Z1293,(R u78 Z2359 78),Z3293⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u78 Z1545 78),Z2586,Z3649⟩,⟨(R Z904 u17 17),(R u101 Z1891 101),(R Z2804 u117 117),Z4061⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1112 85),Z2170,(R Z3102 u122 122)⟩,⟨Z462,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2388,Z3321⟩,⟨(R u79 (R u78 Z647 78) 79),Z1712,Z2642,Z3756⟩,⟨Z943,(R u101 Z1941 101),Z2840,Z4131⟩⟩,⟨⟨Z173,(R u85 Z1170 85),(R u106 Z2253 106),Z3166⟩,⟨Z512,Z1430,(R u79 Z2428 79),Z3447⟩,⟨(R u78 Z722 78),(R (R Z1788 u33 33) u36 36),(R u100 Z2685 100),Z3911⟩,⟨Z980,(R u101 Z1995 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z980⟩⟩,⟨⟨(R u78 Z288 78),Z1221,(R u37 Z2278 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z546,(R u85 Z1481 85),Z2485,Z3524⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u100 Z1854 100),Z2770,Z4025⟩,⟨Z1020,Z2045,(R u57 Z2924 57),Z1020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1030,Z2053,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z333,(R u57 Z1239 57),(R u101 Z2311 101),Z3245⟩,⟨Z554,Z1496,(R u121 Z2516 121),Z3609⟩,⟨(R u79 Z810 79),(R u100 Z1862 100),Z2791,Z4032⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1081 21),(R u106 Z2147 106),(R u121 Z3036 121)⟩,⟨(R u1 Z421 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u106 (R u78 Z2368 78) 106),Z3302⟩,⟨Z599,Z1571,(R Z2593 u122 122),Z3666⟩,⟨Z924,(R u37 Z1907 37),Z2814,(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1141 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3112 57)⟩,⟨(R u78 Z491 78),Z1388,(R u79 Z2412 79),Z3351⟩,⟨(R u78 Z702 78),(R u100 Z1751 100),Z2674,Z3820⟩,⟨Z956,(R u37 Z1961 37),Z2851,Z4140⟩⟩,⟨⟨Z179,Z1189,Z2259,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z522,(R Z1441 u96 96),Z2444,Z3491⟩,⟨(R u79 Z756 79),(R u100 Z1800 100),(R u100 Z2690 100),Z3924⟩,⟨Z989,Z2009,Z2894,Z989⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1040,Z2061,(R u121 Z2938 121)⟩,⟨(R u79 Z344 79),(R u57 Z1251 57),Z2325,Z3259⟩,⟨Z558,(R (R Z1521 u14 14) u32 32),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3613⟩,⟨Z894,(R u100 Z1868 100),Z2795,Z4043⟩⟩,⟨⟨Z87,(R u85 Z1104 85),(R u106 Z2156 106),(R u121 Z3040 121)⟩,⟨(R u65 Z440 65),(R Z1338 u122 122),(R u106 (R u78 Z2373 78) 106),(R Z3313 u96 96)⟩,⟨Z615,Z1592,Z2610,Z3690⟩,⟨Z929,(R u37 Z1913 37),Z2825,(R (R Z4076 u32 32) u96 96)⟩⟩,⟨⟨Z141,(R Z1154 u151 151),Z2218,(R u121 Z3137 121)⟩,⟨(R u106 (R u78 Z498 78) 106),Z1392,(R u79 Z2418 79),Z3412⟩,⟨(R u78 Z714 78),(R u106 Z1755 106),Z2678,Z3854⟩,⟨Z967,(R u37 Z1972 37),(R Z2856 u117 117),Z4151⟩⟩,⟨⟨(R u100 Z183 100),Z1201,(R u106 (R u100 Z2263 100) 106),(R Z3207 u122 122)⟩,⟨(R Z538 u15 15),(R Z1446 u96 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3503⟩,⟨(R u79 Z772 79),Z1811,Z2695,Z3932⟩,⟨Z1001,Z2026,Z2901,Z1001⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1060 85),(R (R Z2086 u33 33) u42 42),(R u121 Z2942 121)⟩,⟨Z400,(R u121 Z1274 121),(R (R Z2351 u14 14) u42 42),Z3263⟩,⟨Z570,(R u78 Z1536 78),Z2574,Z3641⟩,⟨Z899,(R u37 Z1879 37),Z2799,Z4055⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1108 85),(R (R u106 Z2167 106) u122 122),(R Z3099 u122 122)⟩,⟨(R u65 Z447 65),Z1352,Z2383,Z3317⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u79 Z1598 79),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3742⟩,⟨(R Z934 u81 81),(R u101 Z1936 101),Z2837,Z4125⟩⟩,⟨⟨Z155,(R u85 Z1166 85),(R u106 Z2250 106),(R u121 Z3150 121)⟩,⟨(R u106 (R u78 Z503 78) 106),Z1424,Z2425,Z3443⟩,⟨(R u78 Z719 78),Z1782,Z2682,Z3902⟩,⟨Z971,(R u101 Z1986 101),Z2875,Z4165⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z1215,Z2268,Z3225⟩,⟨(R u79 Z543 79),(R u21 Z1462 21),Z2482,Z3519⟩,⟨Z777,(R u100 Z1848 100),Z2766,Z3939⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u100 Z2042 100),Z2910,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1076,(R u121 Z2102 121),(R u121 Z3026 121)⟩,⟨Z404,Z1305,(R u106 Z2361 106),Z3295⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u78 Z1546 78),(R Z2588 u122 122),Z3651⟩,⟨(R Z906 u17 17),(R u101 Z1895 101),Z2806,Z4062⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1130 21),Z2181,(R Z3104 u122 122)⟩,⟨Z473,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2390,Z3322⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R Z1733 u33 33) u36 36) u42 42),Z2643,Z3773⟩,⟨Z944,Z1957,Z2841,Z4133⟩⟩,⟨⟨(R u100 Z174 100),(R u85 Z1171 85),(R u100 Z2254 100),Z3178⟩,⟨Z515,Z1434,Z2429,Z3449⟩,⟨(R u78 Z723 78),(R u100 Z1796 100),Z2686,Z3915⟩,⟨Z981,(R u101 Z1996 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z981⟩⟩,⟨⟨Z289,Z1224,(R u37 Z2284 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z547,(R u85 Z1482 85),Z2487,Z3525⟩,⟨(R u79 (R u78 Z804 78) 79),(R u100 Z1855 100),Z2771,Z4026⟩,⟨Z1022,Z2047,(R u57 Z2925 57),Z1022⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
