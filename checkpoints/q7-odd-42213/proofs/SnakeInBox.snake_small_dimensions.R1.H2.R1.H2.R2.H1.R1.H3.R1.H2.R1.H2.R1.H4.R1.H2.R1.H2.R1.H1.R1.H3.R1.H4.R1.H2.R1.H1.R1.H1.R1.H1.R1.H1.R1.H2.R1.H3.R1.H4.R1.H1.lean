import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2696019 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335403) (lf 57349) (lf 57349)) (lf 90673421238059478307602444) (lf 14966972559) (lf 16712016089)) (node (node (lf 112161729937549) (lf 15302418532) (lf 112161729937549) (lf 112161729937549)) (lf 92484965266054652776169490) (lf 104576584825608357357961242) (lf 3473689)) (node (lf 18790662164) (lf 68723570810925) (lf 123710025179345) (lf 3227975)) (node (lf 99517145063557) (lf 55531042086981) (lf 110016824868412175078228012) (lf 3309935))) (node (node (node (lf 2483101701) (lf 11275165736) (lf 2483101701) (lf 2483101701)) (lf 7449468967) (lf 62128917192721) (lf 1711436586065559612)) (node (node (lf 1812111379) (lf 15772319828) (lf 1812111379) (lf 1812111379)) (lf 1396149973036711958) (lf 8389402717) (lf 3211559)) (node (lf 4093861909) (lf 4362592303) (lf 1603340847750594628) (lf 3359055)) (node (lf 88859811120685952352403462) (lf 963883583311200390) (lf 7449731119) (lf 3416479))) (node (node (node (lf 4765048839) (lf 16644472884) (lf 4765048839) (lf 4765048839)) (lf 35737416622097) (lf 1744981) (lf 141304224686273)) (node (node (lf 3556941829) (lf 131956428636256) (lf 3556941829) (lf 3556941829)) (lf 136902151184567) (lf 53332690034775) (lf 3457327)) (node (lf 105014032031887) (lf 1581121) (lf 127558852591782) (lf 3391835)) (node (lf 1333091880732508196) (lf 1695939) (lf 1657386792527724592) (lf 123154966773776))) (node (node (node (lf 73733) (lf 116561118134336) (lf 73733) (lf 73733)) (lf 132504104607919) (lf 122060287959238) (lf 3350935)) (node (node (lf 47832446984211) (lf 16913358972) (lf 47832446984211) (lf 47832446984211)) (lf 12819325083) (lf 123710025195735) (lf 3424567)) (node (lf 811043) (lf 9445602264933595480224) (lf 893035) (lf 3391845)) (node (lf 1433773) (lf 15906480269) (lf 811059) (lf 131951999451166)))) (node (node (node (node (lf 1204357) (lf 16912449571) (lf 1204357) (lf 1204357)) (lf 12684992677) (lf 6510223439) (lf 1153058409375531192)) (node (node (lf 113811198828687) (lf 1597547) (lf 113811198828687) (lf 113811198828687)) (lf 33538661720085) (lf 1810525) (lf 3277083)) (node (lf 1269787) (lf 139101174472891) (lf 123709890961569) (lf 3424585)) (node (lf 1368103) (lf 1026937276964839618) (lf 132507057627309) (lf 3441009))) (node (node (node (lf 4630683653) (lf 100067638165556) (lf 4630683653) (lf 4630683653)) (lf 11879702695) (lf 132505178595473) (lf 1153060608667254972)) (node (node (lf 84672462880915) (lf 123159664394326) (lf 84672462880915) (lf 84672462880915)) (lf 105015777091735) (lf 8389369933) (lf 3375401)) (node (lf 1279072875734843412) (lf 4228341791) (lf 1062977070777794724) (lf 3391829)) (node (lf 127005875314855) (lf 5436383241) (lf 131407143362735) (lf 3539325))) (node (node (node (lf 13355786375) (lf 13087719478) (lf 13355786375) (lf 13355786375)) (lf 26941055115281) (lf 1531270608053633044) (lf 141303956119745)) (node (node (lf 116560313360530) (lf 15301697636) (lf 116560313360530) (lf 116560313360530)) (lf 136901614280873) (lf 6510338135) (lf 3244337)) (node (lf 8191210140627843104910) (lf 175926223028284) (lf 128108608659625) (lf 3318163)) (node (lf 101716168319113) (lf 1679437) (lf 132507057856721) (lf 10940039198))) (node (node (node (lf 2751602697) (lf 126456722931776) (lf 2751602697) (lf 2751602697)) (lf 132503030833321) (lf 122060220711062) (lf 3482023)) (node (lf 100615985488019) (lf 4362575931) (lf 123710025097375) (lf 3211583)) (node (lf 29140078370853) (lf 565315) (lf 1941739) (lf 3539301)) (node (lf 1532067) (lf 7449747535) (lf 2040037) (lf 12080021539)))) (node (node (node (node (lf 1335431) (lf 105564391079976) (lf 1335431) (lf 1335431)) (lf 15906218125) (lf 6510223437) (lf 1007707)) (node (node (lf 44531361882121) (lf 2031811) (lf 44531361882121) (lf 44531361882121)) (lf 1387137825643986964) (lf 68725718605909) (lf 3490077)) (node (lf 10404369013426501148690) (lf 1564735) (lf 9445746397716005191840) (lf 3162443)) (node (lf 30239321546759) (lf 6912925767) (lf 1957999) (lf 3391859))) (node (node (node (lf 11074084997) (lf 116560312827956) (lf 11074084997) (lf 11074084997)) (lf 16040452263) (lf 1080987069898670284) (lf 210014909087806)) (node (node (lf 5704425491) (lf 15772336214) (lf 5704425491) (lf 5704425491)) (lf 104465954168998) (lf 139103322218701) (lf 3506473)) (node (lf 17044242358287) (lf 96111964126363120197550110) (lf 1612349146651181094) (lf 3539285)) (node (lf 6715398561535624495238) (lf 180325276221448) (lf 1974385) (lf 3441023))) (node (node (node (lf 13356032135) (lf 125356540198966) (lf 13356032135) (lf 13356032135)) (lf 62126769446953) (lf 1761367) (lf 3162371)) (node (node (lf 3691175955) (lf 15435915366) (lf 3691175955) (lf 3691175955)) (lf 1116998273120764072) (lf 6376087639) (lf 3375413)) (node (lf 123705863954577) (lf 106115691421881) (lf 136905372803301) (lf 3473761)) (node (lf 8560118005452542083208) (lf 5436448781) (lf 8892402629997261095088) (lf 105563719991326))) (node (node (node (lf 92368641532038) (lf 16644571200) (lf 92368641532038) (lf 92368641532038)) (lf 132504104607913) (lf 136904298930389) (lf 3178765)) (node (lf 118208171532423) (lf 8389107771) (lf 1843297) (lf 3408193)) (node (lf 55528088969221) (lf 1614019) (lf 62129722662989) (lf 3457383)) (node (lf 4094042157) (lf 7449862223) (lf 2072789) (lf 548899)))) (node (node (node (node (lf 873787397950718084) (lf 117659019165736) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 53331750395921) (lf 68727731888189)) (node (node (lf 6493974569610265067656) (lf 123159530176596) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1499191) (lf 68725987057749) (lf 3178789)) (node (lf 102265185853586) (lf 35738356211759) (lf 6913040483) (lf 3293515)) (node (lf 56628540137479) (lf 56630687883271) (lf 7584211023) (lf 3187075))) (node (node (node (lf 4764803079) (lf 126455917625396) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 6107603027) (lf 141304224751857)) (node (node (lf 696341) (lf 125359358771296) (lf 696341) (lf 696341)) (lf 106115288719541) (lf 1135030266232520908) (lf 3244331)) (node (lf 10551960982613777399830) (lf 106115691372703) (lf 131407143297191) (lf 3473751)) (node (lf 26940786663461) (lf 12175328519692063703106) (lf 62129722499121) (lf 92368640737296))) (node (node (node (lf 73735) (lf 16644489270) (lf 73735) (lf 73735)) (lf 91882494582086001678942224) (lf 1540278906820018198) (lf 3252619)) (node (node (lf 5838725143) (lf 16107044971) (lf 5838725143) (lf 5838725143)) (lf 4228341787) (lf 52232641437727) (lf 3506485)) (node (lf 123156108132496) (lf 106115557171377) (lf 1117024664621465828) (lf 3228003)) (node (lf 483373) (lf 7315496973) (lf 1007715) (lf 123155906297886))) (node (node (node (lf 3020038157) (lf 14362001475) (lf 3020038157) (lf 3020038157)) (lf 3959857203) (lf 6376104027) (lf 3277079)) (node (lf 963857191810515078) (lf 4362575917) (lf 1585320401457348688) (lf 3522881)) (node (lf 55528894275589) (lf 6778626117) (lf 68726792429645) (lf 3244397)) (node (lf 3020201997) (lf 14966989007) (lf 1745077) (lf 14362632278))))) (node (node (node (node (node (lf 155655) (lf 16107462768) (lf 155655) (lf 155655)) (lf 11879686309) (lf 16040714383) (lf 16712016057)) (node (node (lf 87420906365063) (lf 15435874371) (lf 87420906365063) (lf 87420906365063)) (lf 1482805) (lf 14967087323) (lf 3490073)) (node (lf 153933104447496) (lf 8389107765) (lf 123710025179297) (lf 3342663)) (node (lf 125905424130181) (lf 55531042021381) (lf 139104396091621) (lf 3342703))) (node (node (node (lf 4630585349) (lf 131952670539816) (lf 4630585349) (lf 4630585349)) (lf 4228243471) (lf 101553901350691461298487312) (lf 14020088513050138345532)) (node (node (lf 1812127763) (lf 131955623329876) (lf 1812127763) (lf 1812127763)) (lf 1396146124410372118) (lf 68725718556749) (lf 3227943)) (node (lf 6241345557) (lf 4362592287) (lf 1603340847750594596) (lf 3457359)) (node (lf 100617059377319) (lf 1035941177349128326) (lf 110620845065368920025317422) (lf 3441021))) (node (node (node (lf 9597689991) (lf 138550545711156) (lf 9597689991) (lf 9597689991)) (lf 62126769446959) (lf 51132995510293) (lf 141304224555201)) (node (node (lf 5704687637) (lf 16644833376) (lf 5704687637) (lf 5704687637)) (lf 136901614297257) (lf 6510338139) (lf 3522863)) (node (lf 7010483411371519295630) (lf 35738356260913) (lf 130857387475110) (lf 3440987)) (node (lf 1333088032240467976) (lf 1794255) (lf 132507192107217) (lf 126453501706256))) (node (node (node (lf 2751537157) (lf 117660629778496) (lf 2751537157) (lf 2751537157)) (lf 132503030849681) (lf 999917878962077846) (lf 3416479)) (node (node (lf 47832447049751) (lf 16644964464) (lf 47832447049751) (lf 47832447049751)) (lf 104466222637210) (lf 123710025195679) (lf 3473719)) (node (lf 1351843) (lf 9445602264933327044768) (lf 909419) (lf 3424613)) (node (lf 1532077) (lf 1695823) (lf 679987) (lf 16644292638)))) (node (node (node (node (lf 1335429) (lf 16912769148) (lf 1335429) (lf 1335429)) (lf 15906218149) (lf 7583965263) (lf 1024123)) (node (node (lf 927837190414786694) (lf 16107044931) (lf 927837190414786694) (lf 927837190414786694)) (lf 11363464594523139899412) (lf 53332555817045) (lf 3375389)) (node (lf 2080595987) (lf 106115557138605) (lf 123709622460577) (lf 3457353)) (node (lf 30239724216359) (lf 1630279) (lf 139104127590573) (lf 3457393))) (node (node (node (lf 4630814725) (lf 105565196386356) (lf 4630814725) (lf 4630814725)) (lf 16040468655) (lf 132506252353741) (lf 8255168575)) (node (node (lf 1220629) (lf 125358687682646) (lf 1220629) (lf 1220629)) (lf 101717107859607) (lf 123709890978005) (lf 3408169)) (node (lf 1279072875734843404) (lf 34638307647519) (lf 1892455) (lf 3424597)) (node (lf 127004935774343) (lf 180325276237892) (lf 1080995317913796782) (lf 3359103))) (node (node (node (lf 11208351879) (lf 116560447045686) (lf 11208351879) (lf 11208351879)) (lf 62125695672361) (lf 12544200348022960848916) (lf 141303419248833)) (node (node (lf 116560313360516) (lf 131956697071716) (lf 116560313360516) (lf 116560313360516)) (lf 136902151184553) (lf 53332690001951) (lf 3309873)) (node (lf 8191210140627843072142) (lf 1441187619047702576) (lf 136905372803303) (lf 3375457)) (node (lf 6789194545579406164104) (lf 5436448837) (lf 132507057660081) (lf 92369580261406))) (node (node (node (lf 335881) (lf 12885778496) (lf 335881) (lf 335881)) (lf 106114751766673) (lf 123709622509781) (lf 3514795)) (node (lf 118208171532435) (lf 68723839311931) (lf 122610245099679) (lf 3277119)) (node (lf 55528357437477) (lf 581699) (lf 1958123) (lf 3359079)) (node (lf 1053944579064430754) (lf 6375989319) (lf 2040021) (lf 12080930868)))) (node (node (node (node (lf 1597575) (lf 11274838056) (lf 1597575) (lf 1597575)) (lf 8707709976289488437388) (lf 7583965261) (lf 1007675)) (node (node (lf 44533509398541) (lf 16912449603) (lf 44533509398541) (lf 44533509398541)) (lf 11363464594523139899412) (lf 6241869909) (lf 3522845)) (node (lf 120407194820755) (lf 35738356244535) (lf 9445746397716005126304) (lf 3195211)) (node (lf 56628540153895) (lf 5839052807) (lf 7584211047) (lf 3506547))) (node (node (node (lf 11074117765) (lf 117659824472116) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 1008921229322190992) (lf 210014908956734)) (node (node (lf 3556941843) (lf 131955757547606) (lf 3556941843) (lf 3556941843)) (lf 104465954168982) (lf 9298167940976811344076) (lf 3522857)) (node (lf 34636696870935) (lf 106115691405495) (lf 1612345298024710182) (lf 3359063)) (node (lf 8486285992611741450374) (lf 647245) (lf 62129856946257) (lf 3473791))) (node (node (node (lf 7305658333200028598407) (lf 126456051843126) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695639569) (lf 52232641372183) (lf 3187075)) (node (node (lf 5838659603) (lf 131956831289446) (lf 5838659603) (lf 5838659603)) (lf 4228358203) (lf 52232909938719) (lf 3391797)) (node (lf 123708011454623) (lf 106115691421857) (lf 132506789388457) (lf 3490145)) (node (lf 8560118009301034123400) (lf 6241755205) (lf 9445818464107209818288) (lf 13087522846))) (node (node (node (lf 92368641532036) (lf 138551351017536) (lf 92368641532036) (lf 92368641532036)) (lf 132503030800529) (lf 123159866687700) (lf 3244301)) (node (lf 118209782210711) (lf 35738221977645) (lf 1585320401457348688) (lf 3440961)) (node (lf 29140078338053) (lf 1630403) (lf 62129722662957) (lf 3506535)) (node (lf 3288702989) (lf 7449731087) (lf 2072757) (lf 1335363)))) (node (node (node (node (lf 1089541) (lf 123156577386536) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 7584096337) (lf 68726792364093)) (node (node (lf 7674638256168252850316) (lf 125358553464916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 34638307680279) (lf 6510321749) (lf 3227941)) (node (lf 119857371898002) (lf 35738356211743) (lf 106993846205060452603936802) (lf 3342667)) (node (lf 88858040197222780681601030) (lf 98531217821735768159698950) (lf 7584210991) (lf 3219847))) (node (node (node (lf 1543626759) (lf 12080472116) (lf 1543626759) (lf 1543626759)) (lf 35737416622121) (lf 5704933395) (lf 141304224751841)) (node (node (lf 3556941829) (lf 126458870415456) (lf 3556941829) (lf 3556941829)) (lf 101717107974313) (lf 1135028616763703500) (lf 3309867)) (node (lf 10551960982613777399822) (lf 106115691307167) (lf 130857454854342) (lf 3490135)) (node (lf 22542605918217) (lf 1695949) (lf 1657386792662171728) (lf 98965710602256))) (node (node (node (lf 2751537159) (lf 138550679928886) (lf 2751537159) (lf 2751537159)) (lf 91882494649641645491191824) (lf 1540282755446259734) (lf 3260675)) (node (node (lf 3691175943) (lf 2031723) (lf 3691175943) (lf 3691175943)) (lf 8254906427) (lf 6376054815) (lf 3522869)) (node (lf 303139) (lf 7121298999747529801888) (lf 1080992019110461608) (lf 3309923)) (node (lf 483375) (lf 100344827939109294114897932) (lf 1007699) (lf 125354929586206))) (node (node (node (lf 5167521805) (lf 14362894422) (lf 5167521805) (lf 5167521805)) (lf 3557187603) (lf 6241869851) (lf 3375385)) (node (lf 1543675913) (lf 68723839311917) (lf 193520556818512) (lf 3547567)) (node (lf 88255274378863047984037892) (lf 6778691653) (lf 68726792429613) (lf 3309933)) (node (lf 7315234853) (lf 16040730831) (lf 17249018089) (lf 15033720928))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2031651) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685025453) (lf 8781650092566125265038) (lf 16711884985)) (node (node (lf 96217938927759) (lf 15436636262) (lf 96217938927759) (lf 96217938927759)) (lf 33538661834789) (lf 14832853147) (lf 3522841)) (node (lf 18790662152) (lf 8389107757) (lf 123710025113761) (lf 3375433)) (node (lf 8412526040113757855906) (lf 97926681115943859833552900) (lf 132507057823949) (lf 3375473))) (node (node (node (lf 2483134469) (lf 16644374568) (lf 2483134469) (lf 2483134469)) (lf 7449600047) (lf 132506252353743) (lf 14020088513050138345532)) (node (node (lf 10134659219) (lf 16644735060) (lf 10134659219) (lf 10134659219)) (lf 1396149973036613654) (lf 6241820749) (lf 3309863)) (node (lf 6241624091) (lf 34638576148511) (lf 1603336999258325028) (lf 3293521)) (node (lf 127005338443943) (lf 5436399685) (lf 132507192058063) (lf 3473789))) (node (node (node (lf 10134560903) (lf 105565330604086) (lf 10134560903) (lf 10134560903)) (lf 62125695688721) (lf 1531274456545771588) (lf 141303956250849)) (node (node (lf 46732801122309) (lf 138553498501216) (lf 46732801122309) (lf 46732801122309)) (lf 106115288703145) (lf 53332690034719) (lf 3178801)) (node (lf 8191075032088930599054) (lf 1441187619047702576) (lf 132506789404901) (lf 3490139)) (node (lf 1333091880732508168) (lf 1794243) (lf 141303419363537) (lf 16644177936))) (node (node (node (lf 2751602697) (lf 123158187999296) (lf 2751602697) (lf 2751602697)) (lf 106114751766697) (lf 122060287959190) (lf 3449251)) (node (node (lf 47832446984199) (lf 138554572243056) (lf 47832446984199) (lf 47832446984199)) (lf 1548349) (lf 123710025162959) (lf 3506487)) (node (lf 1368227) (lf 9445602263833815416992) (lf 876643) (lf 3457381)) (node (lf 1433763) (lf 5436465223) (lf 1666398938913718322) (lf 138549069316126)))) (node (node (node (node (lf 1597573) (lf 98967321215016) (lf 1597573) (lf 1597573)) (lf 12684992653) (lf 62128917192783) (lf 8389615707)) (node (node (lf 927837191354310790) (lf 16107724912) (lf 927837191354310790) (lf 927837191354310790)) (lf 1387141674136125476) (lf 68725987057755) (lf 3391773)) (node (lf 3959676955) (lf 139101174472877) (lf 9445746397716005191888) (lf 3490121)) (node (lf 25841275035655) (lf 5839118407) (lf 8855504637150434525356) (lf 3482023))) (node (node (node (lf 78582687194285503361908741) (lf 12080144436) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12819226791) (lf 123709085556881) (lf 7449862207)) (node (node (lf 172051) (lf 126458199326806) (lf 172051) (lf 172051)) (lf 105015642742935) (lf 139103322218715) (lf 3424553)) (node (lf 1279072875734794252) (lf 4228309039) (lf 61029808365639) (lf 3473749)) (node (lf 127005875364007) (lf 180324605132808) (lf 1080995317913600174) (lf 3383707))) (node (node (node (lf 11208417415) (lf 117659958689846) (lf 11208417415) (lf 11208417415)) (lf 62126769446957) (lf 1531274456545656852) (lf 1157563659344281824)) (node (node (lf 1237015) (lf 16644866148) (lf 1237015) (lf 1237015)) (lf 864792845495992488) (lf 6510338127) (lf 3326257)) (node (lf 8191210140077751713934) (lf 175926223028272) (lf 132506789404841) (lf 3408225)) (node (lf 8560118009301034123428) (lf 6241787981) (lf 9445818464107210014928) (lf 98966650126366))) (node (node (node (lf 92918464454791) (lf 15772155968) (lf 92918464454791) (lf 92918464454791)) (lf 132504104607917) (lf 136903762043093) (lf 3547567)) (node (lf 118209782145171) (lf 4094124085) (lf 122609976598687) (lf 3350935)) (node (lf 29139809902597) (lf 680003) (lf 1941613) (lf 3408231)) (node (lf 1417261) (lf 7449731143) (lf 2039989) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 13087604776) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 5436448785) (lf 2072701)) (node (node (lf 10035389090457605750792) (lf 16913031292) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1387141674136010772) (lf 8389369947) (lf 3359007)) (node (lf 120409073901723) (lf 35738356244511) (lf 9445746397715736690848) (lf 3244363)) (node (lf 56627600613383) (lf 6912794631) (lf 62129856897103) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 123157382692916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452239) (lf 1080978823360118928) (lf 210014103650366)) (node (node (lf 172037) (lf 16644751446) (lf 172037) (lf 172037)) (lf 101167352037526) (lf 1008927827197329612) (lf 3162411)) (node (lf 52228882915351) (lf 106115691405471) (lf 1612349146650951718) (lf 3408215)) (node (lf 8486322024707295297670) (lf 745549) (lf 62129856946225) (lf 3506559))) (node (node (node (lf 1122313) (lf 12214689846) (lf 1122313) (lf 1122313)) (lf 62126769446929) (lf 1540282755446358086) (lf 3195139)) (node (node (lf 2080563207) (lf 16644882534) (lf 2080563207) (lf 2080563207)) (lf 4094124083) (lf 6376087583) (lf 3424565)) (node (lf 123708011454609) (lf 106115691389105) (lf 136904835899561) (lf 3514795)) (node (lf 8560118009301034107016) (lf 5167947789) (lf 9445818464106941382832) (lf 116558836432926))) (node (node (node (lf 1155085) (lf 14227767363) (lf 1155085) (lf 1155085)) (lf 132504104607889) (lf 136354006221012) (lf 3326221)) (node (lf 118209782145159) (lf 4362575925) (lf 1585320401457348688) (lf 3473729)) (node (lf 55528894341157) (lf 1613893) (lf 68727060930637) (lf 3539303)) (node (lf 7315267629) (lf 100949364644900102929432590) (lf 1876181) (lf 14227767331)))) (node (node (node (node (lf 872488965) (lf 125355600674856) (lf 872488965) (lf 872488965)) (lf 4228243495) (lf 6510223377) (lf 1711436586065690716)) (node (node (lf 7674638256168252833928) (lf 126458065109076) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34638307581975) (lf 68725987057741) (lf 3309861)) (node (lf 119859250970779) (lf 4362592311) (lf 1876069) (lf 3391821)) (node (lf 88859811084653856798556166) (lf 127008023109831) (lf 7449927759) (lf 3375485))) (node (node (node (lf 2617434119) (lf 15772057652) (lf 2617434119) (lf 2617434119)) (lf 26941189333009) (lf 6107619411) (lf 141304224751809)) (node (node (lf 5704425477) (lf 15033262176) (lf 5704425477) (lf 5704425477)) (lf 136901614297269) (lf 1135030266232471756) (lf 3326251)) (node (lf 88521357615255) (lf 105015911309471) (lf 130857454854310) (lf 3539287)) (node (lf 26940786663433) (lf 1679555) (lf 1657386792662171696) (lf 100065222246416))) (node (node (node (lf 1140924421) (lf 12885450816) (lf 1140924421) (lf 1140924421)) (lf 106114751783081) (lf 119311441649815) (lf 3293443)) (node (node (lf 5838659591) (lf 2031851) (lf 5838659591) (lf 5838659591)) (lf 8254873627) (lf 6375989279) (lf 3359031)) (node (lf 319523) (lf 9445602264933595545776) (lf 1117020816129425576) (lf 3342691)) (node (lf 876603) (lf 14832771277) (lf 1007667) (lf 126454441230366))) (node (node (node (lf 9887797121270329483268) (lf 15033983072) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3959873587) (lf 6376087579) (lf 3408153)) (node (lf 153933104447496) (lf 8389140541) (lf 193520556802128) (lf 3227973)) (node (lf 99517413531813) (lf 5704818693) (lf 110016382146554406048989228) (lf 3244399)) (node (lf 7315365933) (lf 14966972615) (lf 17249018073) (lf 15302156388))))) (node (node (node (node (node (lf 1106053) (lf 2031779) (lf 1106053) (lf 1106053)) (lf 15906250925) (lf 1712209) (lf 141303956054201)) (node (node (lf 113810124972175) (lf 876611) (lf 113810124972175) (lf 113810124972175)) (lf 29140480991253) (lf 122060556427418) (lf 3244315)) (node (lf 18790645768) (lf 106115557187765) (lf 123709890961617) (lf 3408201)) (node (lf 8412526040113556504708) (lf 125908377247941) (lf 139104396091565) (lf 3408241))) (node (node (node (lf 2483200005) (lf 138549740404776) (lf 2483200005) (lf 2483200005)) (lf 91277957943850287122137102) (lf 123709085573265) (lf 1711436585126035516)) (node (node (lf 10403111059) (lf 138552693194836) (lf 10403111059) (lf 10403111059)) (lf 105015777091751) (lf 8389369941) (lf 3326247)) (node (lf 1279072873453092876) (lf 4228341815) (lf 1603340847750348836) (lf 3375445)) (node (lf 100616656707719) (lf 4765294601) (lf 132507192058031) (lf 3506557))) (node (node (node (lf 11208302727) (lf 12214362166) (lf 11208302727) (lf 11208302727)) (lf 35737416605737) (lf 1531274456545771540) (lf 141303956250817)) (node (node (lf 116558232961156) (lf 126459138850916) (lf 116558232961156) (lf 116558232961156)) (lf 136902151184565) (lf 53332690001999) (lf 3211569)) (node (lf 8191210140627843104918) (lf 1441187619047702576) (lf 136904835916005) (lf 3211615)) (node (lf 1333091880732491784) (lf 1053962173398220994) (lf 141303419363505) (lf 138548129792016))) (node (node (node (lf 139273) (lf 125357211287616) (lf 139273) (lf 139273)) (lf 97318390276241) (lf 118761685827734) (lf 3457285)) (node (node (lf 84023517546408279781031942) (lf 16913465468) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35738222026805) (lf 123710025162911) (lf 3522871)) (node (lf 1351717) (lf 1597507) (lf 1007723) (lf 3506533)) (node (lf 1532079) (lf 6376005711) (lf 2072825) (lf 11275624488)))) (node (node (node (node (lf 1204359) (lf 100066832859176) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 53331750412305) (lf 8389615675)) (node (node (lf 1187857) (lf 2031683) (lf 1187857) (lf 1187857)) (lf 1387141674136125460) (lf 6510321755) (lf 3440925)) (node (lf 6107160603) (lf 1135011022429913260) (lf 8302034753247350751392) (lf 3539273)) (node (lf 56628003282983) (lf 6912860231) (lf 9298226494919463764140) (lf 3359091))) (node (node (node (lf 9463472261) (lf 13087703092) (lf 9463472261) (lf 9463472261)) (lf 11745419407) (lf 132506252353681) (lf 210014909087838)) (node (node (lf 3556941843) (lf 14362173526) (lf 3556941843) (lf 3556941843)) (lf 855785096552431766) (lf 123709890928845) (lf 3457321)) (node (lf 1302559) (lf 4228309023) (lf 1612349146651181126) (lf 3490133)) (node (lf 127005875298439) (lf 180325276237832) (lf 1076488969238724782) (lf 3408255))) (node (node (node (lf 13355901063) (lf 123157516910646) (lf 13355901063) (lf 13355901063)) (lf 35737416572945) (lf 990910679573102740) (lf 1157563658807279808)) (node (node (lf 2080563219) (lf 138553766936676) (lf 2080563219) (lf 2080563219)) (lf 1116994424628740264) (lf 6510338079) (lf 3309875)) (node (lf 106113677910161) (lf 175926223011888) (lf 136904835915945) (lf 3440993)) (node (lf 8560081976655523119240) (lf 7315529805) (lf 9445818464107210014896) (lf 100066161770526))) (node (node (node (lf 92918464454789) (lf 131954281152576) (lf 92918464454789) (lf 92918464454789)) (lf 106114751733905) (lf 136904298930391) (lf 3383707)) (node (lf 100615985488007) (lf 68723570860085) (lf 1008928926708908190) (lf 3375425)) (node (lf 55528894308389) (lf 811075) (lf 68727060930661) (lf 3424615)) (node (lf 3288703013) (lf 5302181903) (lf 2072805) (lf 12886237248)))) (node (node (node (node (lf 1597587) (lf 116559507521576) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 62128917192781) (lf 68727732019293)) (node (node (lf 114909770817679) (lf 117661971955796) (lf 114909770817679) (lf 114909770817679)) (lf 846777897163456660) (lf 53332555767885) (lf 3490079)) (node (lf 120409073868947) (lf 4362592315) (lf 9445746396616225063072) (lf 3260747)) (node (lf 56628540203047) (lf 56630687948871) (lf 62129856897071) (lf 3449251))) (node (node (node (lf 1543577607) (lf 125356405981236) (lf 1543577607) (lf 1543577607)) (lf 8781505959783715618958) (lf 5839167571) (lf 1720442135247568958)) (node (node (lf 434197) (lf 138552827412566) (lf 434197) (lf 434197)) (lf 104465886920854) (lf 1135030266232520916) (lf 3195179)) (node (lf 52231030431771) (lf 106115691372719) (lf 128108608413863) (lf 3424599)) (node (lf 1384489) (lf 745551) (lf 62129856716849) (lf 3539327))) (node (node (node (lf 2751537159) (lf 131953610063926) (lf 2751537159) (lf 2751537159)) (lf 91880723694654925561987088) (lf 1540282755446358038) (lf 3227907)) (node (node (lf 3691241495) (lf 138553901154406) (lf 3691241495) (lf 3691241495)) (lf 8254890043) (lf 6376054863) (lf 3473717)) (node (lf 105563922088080) (lf 106115691323553) (lf 136905372803241) (lf 3539297)) (node (lf 385069) (lf 7315628109) (lf 9445818463007429755056) (lf 117658348077086))) (node (node (node (lf 1140957189) (lf 14228676692) (lf 1140957189) (lf 1140957189)) (lf 3691421747) (lf 136354476007636) (lf 3457297)) (node (lf 819742003734659206) (lf 68723839311925) (lf 193520556818524) (lf 3506497)) (node (lf 55528357404677) (lf 5704884293) (lf 68727060930605) (lf 3178861)) (node (lf 4094009381) (lf 14027448519) (lf 1876149) (lf 14228414548)))) (node (node (node (node (lf 1409359877) (lf 126455112319016) (lf 1409359877) (lf 1409359877)) (lf 3154436111) (lf 7583965201) (lf 1711436586065690684)) (node (node (lf 1543675923) (lf 14227955796) (lf 1543675923) (lf 1543675923)) (lf 1396149973036711974) (lf 6510321741) (lf 3326245)) (node (lf 119859250946194) (lf 35738356146207) (lf 59930162274341) (lf 3490125)) (node (lf 88859811120682653817520134) (lf 127008023044231) (lf 7449927727) (lf 3391869))) (node (node (node (lf 4764917767) (lf 131953475846196) (lf 4764917767) (lf 4764917767)) (lf 62125695688745) (lf 5839151123) (lf 141304224686305)) (node (node (lf 5704687637) (lf 15772418144) (lf 5704687637) (lf 5704687637)) (lf 106115288719529) (lf 1826911) (lf 3391789)) (node (lf 105014032031895) (lf 105015642808479) (lf 1071984270166769830) (lf 3359067)) (node (lf 10920688686960707141640) (lf 1794253) (lf 1657386792661942320) (lf 116557896908816))) (node (node (node (lf 2751537157) (lf 13087801408) (lf 2751537157) (lf 2751537157)) (lf 106114751783057) (lf 122609976533143) (lf 3326211)) (node (node (lf 5838921751) (lf 16912449643) (lf 5838921751) (lf 5838921751)) (lf 12685107355) (lf 105784551419033653416149022) (lf 3408183)) (node (lf 417827) (lf 9445602264933595545760) (lf 1117024664621449384) (lf 3375461)) (node (lf 10994736881380318609442) (lf 15906513101) (lf 811091) (lf 10604077086))) (node (node (node (lf 95117487743109) (lf 15301640259) (lf 95117487743109) (lf 95117487743109)) (lf 3691405331) (lf 8255135771) (lf 3424537)) (node (lf 153933104447496) (lf 4094074925) (lf 123710025212065) (lf 3342661)) (node (lf 95119098552453) (lf 6778560517) (lf 110016824881924623630434348) (lf 3285391)) (node (lf 7315234829) (lf 16040714439) (lf 17249018041) (lf 15436374118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1152474c31b0691 0x1e5c3a748eb8722 0x13dc477c67f11db 0x23ce305863291e3) (w 0x10dc22b48f5865e 0x18742ed844491ef 0x19a43d1872d11f3 0x149c3b187650cca)) (q (w 0x18ca47dc56f06f6 0x1e843b048fd8bb6 0x19bc399845a91ff 0x240e08289018cf6) (w 0x9dc482c0bf051d 0x24263d68732920f 0x1eb436e490b8e0a 0xa84487c67b121b))) (q (q (w 0x2fc488c2770202 0x245626788f49227 0x1d3448bc7a10f3d 0x13dc48dc61d1233) (w 0x247e2bc849d123b 0x248602b805f0009 0x77c196818b053d 0x196434c86b902f6)) (q (w 0x1432886570ca6 0x249606f81009247 0x19ea493c5930c61 0x24ae22b89299212) (w 0xa82496c067020a 0x1ec437286330bba 0x1cdc39d86650cd6 0x24c62f18456925f)))) (q (q (q (w 0x111a499c2770541 0x1eb43d54935886e 0x18cc49cc79d126f 0x2e407e493b8c42) (w 0x24fe48b8786927b 0xa3a4a0c5bb0c3a 0x178c17a8943816e 0x19bc3d58634928b)) (q (w 0x25262f988e6928f 0x18ec432494b8bda 0x1924439494d8c7a 0x1f924a6c94d118a) (w 0x253e462887302a6 0xcd619a833b03d5 0x1a324a8c5190a5d 0x251c377468d8f42))) (q (q (w 0x1ccc3d68726928f 0x1f8c0a9887092a7 0x1e5c34749559186 0xa2c09689578daa) (w 0x25663d086f08517 0x1c4a4adc2cb0c11 0x1eb43a547138f36 0x13ec4afc7ab12bb)) (q (w 0x258e4a9844892c3 0x1e3e337878f0bc9 0x1bbc33787ab0c65 0x259e3cb86d492cb) (w 0x25a63b8878d0e71 0x1ca24b5c90d0da1 0x25be3a6896d8f42 0x1d4a4aec95d0e65))))) (q (q (q (q (w 0x25ce37b89718eaa 0x13e24bac9590da5 0x4424bbc7b512e2 0x18ba16ec47f05ba) (w 0x7c148447f8c16 0x25e63cb872a803f 0x25ee096844b0d1e 0x1cbc33586d90521)) (q (w 0x25fe273846492fb 0x11544c0c5db0c5d 0x198c3a684fc9307 0x258431949858e52) (w 0x26263058630930f 0x182c4c5c31d0c65 0x14e0d58052931b 0xd320d5c7ad0ddd))) (q (q (w 0x1eac337898f8dde 0x264e3d6879c9323 0x11ee23e847b09f1 0x13e24cac90d0ddd) (w 0x9940f549978992 0x88c10f829e9333 0x88e18e834c843f 0xa424cdc6dd053d)) (q (w 0x1eb43c2499d84ee 0x17b42f38842933f 0x1a4633586909343 0x179c4d1c5f11149) (w 0x269e13885ce934b 0xee435d87490e31 0x179c42049a983be 0x69c15a49ab8be6)))) (q (q (q (w 0xfbc1f98982935b 0x260e18882b287e7 0x1af60ef86610d79 0x14924d7c8fd08a9) (w 0x164c31a49b18bc2 0x26d63d086d29367 0x224640388910031 0x1cbc4dbc7550db1)) (q (w 0x25f64be84489373 0x26ee3b2878d0e59 0xaba4dec5250892 0x6ac3d549bf8346) (w 0x27064c886348357 0x112a4e1c975069d 0x11324e2c2930bc6 0x1d543974985930a))) (q (q (w 0x27262b68628938f 0x18ca4e5c7ad0ed5 0x177431949cd8c22 0x2746258850c939f) (w 0x77a4e9c5e30891 0x267c3d546bb8d76 0x16ba4eac631133f 0x264449349d787fe)) (q (w 0x276647e84569323 0x1f263e487d30031 0x1e8a3e9c9950691 0x188414789db92ce) (w 0x277605b84a10606 0x278613b89df8c16 0x18824f1c7970f45 0x279e14a89e593b6)))))) (q (q (q (q (q (w 0x5bc12889c30529 0x27a618e83489387 0xa3c36986630de2 0x128431049eb84ee) (w 0x22dc31e886293db 0xa3a4f7c30305ea 0x182c31049f192ea 0x24ee305893a93e7)) (q (w 0xd224fac31d053d 0x1f4c14f49f78dde 0x27ee13b89f9863a 0xd244acc9590f3d) (w 0x27fe3d086aa93fb 0x1e5c3794a018da6 0x132422a4a038d5a 0x281e3378733140b))) (q (q (w 0x26ba504c5e3051d 0x199433587b10e76 0x132414f86e10dca 0x1e5c39b49af863a) (w 0x1154505c7b10e6f 0x17742f1898b141b 0xd324d7c4c9135e 0x1e5c3844a0f8646)) (q (w 0xebc509c74f1423 0x1e5c3704a1589f6 0xeba50cc7b1142f 0x195a50dc6650e12) (w 0x1435c8a1d8f2a 0x28863cb86ac943f 0x288e2e081c10f12 0xee40028a1d0e29)))) (q (q (q (w 0x246e48d84f2943b 0x24643104a25893a 0xa32514c4fd144f 0x281c3934a2b84ee) (w 0x1ca43d08706940f 0x266e337899a945b 0xa7a517c49b09f9 0x9dc14f4a318bc2)) (q (w 0x28d60b785249467 0x261a51bc95f0c65 0x197a4c3c323099e 0x1e64388465f8cc2) (w 0x1482330c3b90ce2 0x1d842228a398bbe 0x1cea3b0c6630e52 0x28f63728a3b8eaa))) (q (q (w 0x13da51fc16f0381 0x1154399866f0e96 0x290e24c84371483 0x28ca522c60b0c39) (w 0x30c2234a47863a 0x5bc2934a498936 0x293620d84fa9497 0xd22527c91909f9)) (q (w 0x219a4b9c4f712e6 0x25bc27b4a5186f6 0x2956172836094a7 0x295e428856f10ad) (w 0xa3c52cc9750691 0x297620d84fc94b7 0x297e3cf86630e9a 0x1732513ca2709ed))))) (q (q (q (q (w 0x163c530c5d5040e 0x256430f4a638b9a 0xbdc533c34f14cb 0x9dc17b89f894d3) (w 0x28f651e82a293f3 0x13da535c5770c3d 0x1d543864a6d8942 0xebc538c6b114df)) (q (w 0x29d62da861e94e7 0x212c41889f910c1 0x6240d482c90596 0x1a16336868494ef) (w 0x212c53cc27713b9 0x29f630582c114f7 0x1f541d084eb08c9 0xfdc1ef8987078e))) (q (q (w 0xdcc2ea85cf080e 0x29a2275c60b1142 0x225a4c3c2510ade 0x13ec25f84c908ca) (w 0x173433584070ea6 0x29a41a7856d0dee 0x261c45184eb0472 0x218416682f70556)) (q (w 0x182c53b881714fa 0x17a430288311136 0x14dc02885ed0bd6 0x1ac50d44eb8a72) (w 0x8e4203834f0de6 0x1d4e1c585cf0b9a 0x1c1c53bc06b075d 0x1e7c2ea8663080e)))) (q (q (q (w 0x15b4534861f0472 0xe2c4c388a30ea6 0x27ec425475385ee 0xbdc3a988170352) (w 0x182c29c85370312 0x182c0d48a7a8ea7 0x29ee11c8a3e93f7 0xacc53ec0cd0209)) (q (w 0x7ac3df833300ca 0x29fe450826d04ea 0x228c2b7841b0b81 0x19a43c4868114fe) (w 0x29ec35686af0cca 0x59411c82290362 0x29ee40b80510312 0x182c3d283030c3d))) (q (q (w 0x148c2f089dc94ff 0x182c53f86690eca 0x27ec40b856f02de 0x29ce53981c294ff) (w 0x228c2ea840700d6 0x205c0b78a7b14fe 0x14e40c4838b13f6 0x17a444d875310c2)) (q (w 0x14dc2f585ed1062 0xdec22644eb89d6 0x15bc4d3883e8ea7 0x173c41f49a78ada) (w 0x111253dc56d0ade 0x8e41114a7f86f6 0x18744d38a7b1056 0x269e30586f30f46))))))) (q (q (q (q (q (q (w 0x1cac53dc0b90ea5 0x17b441489a70cca 0x6a424c85390a6e 0x2a0620384fc934f) (w 0x269c541c5e9106d 0x2a164bc87a2934f 0x2a1e31085db088d 0x199433587a30e5e)) (q (w 0x2142397c6d50db2 0xdec0bd4a898ea6 0x1432886530d32 0xac54482a301b6) (w 0xa3c148830102b6 0x111c1b485e30876 0x1b7436a872b089a 0x1e743d1866f0cca))) (q (q (w 0x195c00246d5817e 0xc0c3104a8b8cb2 0x6dc0d486d5151b 0x17a430584990312) (w 0x111a36ac5ed134e 0x1e8c2f186650e56 0x269e3978621051e 0x111a547c67d020d)) (q (w 0x1ca2503c437140e 0x8a41ae49ff93fe 0x178c223422d845a 0x2a4e0c481c29523) (w 0x12643058303134d 0x41a54ac4eb017e 0x101c2e648f191e2 0x1d4c51683ac952f)))) (q (q (q (w 0x203441b806b06f6 0x163a54cc38b0bda 0x2a6e2e785d507be 0x1b5424c85e91531) (w 0x2a3a36aca9509d6 0x2e436a4a9580d6 0x132452044eb89d6 0x290603281048dab)) (q (w 0x13dc06684bf08c9 0x198c33e874d020a 0x1ac1d64a998f3e 0x2a7e1bd8836953b) (w 0x2a8605f82f7134d 0x19942e8874f1501 0xeb430e87090ada 0x12641c5806b1532))) (q (q (w 0x2a6635e87829503 0x1874203856d0ba1 0x1d343d18aa389fa 0x1ca439586630cca) (w 0x3340804aa58932 0x1d2c3ce8aa2954f 0xdec4284aa38932 0x2a8c11c834c9553)) (q (w 0x17b454f4aa38dde 0x12643058aa10bd2 0x6a41bd881c9557 0x2fc4144aad9552) (w 0x199438483aa955f 0x1eea558c4fd0e9e 0x23b43564ab3883a 0x1ace33686b291db))))) (q (q (q (q (w 0xeb411c870f038a 0xe2c406806b1502 0x1b9e33686e69503 0x14dc0c485fd1501) (w 0x18541a0864f0a72 0x12645508aab09e2 0x1bc41a64a818c16 0x1ca455286630472)) (q (w 0x1b7414f85e3088a 0x20a418e8aa30cde 0x14dc0c48a810352 0x18541a0864f0a72) (w 0x12645508aab09e2 0x20da327c5ed0c16 0x193c2754a818a42 0x113405f8a808c9f))) (q (q (w 0x1e8c332872b0ec6 0x191c41f4a818c3a 0x2a8e41b882b0ade 0x2042552ca351045) (w 0x15bc5528647146a 0x2a9454e881c954b 0x198c33487070eca 0x2fc22687290e5a)) (q (w 0x177c2f48a811546 0x19a60d4860b0716 0x2074323856f1045 0x18742f48a9d1022) (w 0x198c33287070f46 0x19a422287290e56 0x19a60d4860b0716 0x13f2540c3110c61)))) (q (q (q (w 0x2a9638486650e9e 0x1264035841b075e 0x2aac1bd88ca9557 0x2ad620d83ae9557) (w 0x191c5554ab780d6 0x19a42f48aad14a2 0x19a624c838b0532 0x1b6a4cec0bf1339)) (q (w 0x1cc44ce866d8cda 0x19943d1861c8db7 0x2a24323872b14ae 0x287c0ef472b908a) (w 0x2fc4f0872a943f 0xeaa395c4990c16 0x1e7c20d86630e0e 0x2a7c323861d107e))) (q (q (w 0x17a4395882b1546 0x1264305838b0cd2 0xa3a327c64f09d6 0x1cae2ee86698e5e) (w 0x295e55082f7017e 0x111a35cc6b903bd 0x178c544c61d150a 0x17642904aa18bba)) (q (w 0x1c5638a83b89557 0x193a556c30703d5 0x2564313464f8bda 0x2aee2ed86209573) (w 0x198c394879f088a 0x1e2e3c6878a957b 0x13f42e08abf8ea2 0x2b0e1bd83aa9583)))))) (q (q (q (q (q (w 0x19f2562c49b1309 0x1c1a563c6d30f42 0x274c1484ac991fe 0x2b2e33186d30e52) (w 0x1aaa566c1070cfa 0x2b2c3834acf91fe 0x2b4605f82909597 0x2b4e06b832f1225)) (q (w 0x1a04385c78d0e15 0x112256bc10715ab 0x17744c54ad9945a 0x19bc36e87ab13ea) (w 0x1ac03387b88f57 0x1ac56b8ab495b7 0x41c47784fc95af 0x2b7e24d84f695bb))) (q (q (w 0x2fc519890f020d 0xa94487810495c3 0x2b964b6867c95c7 0x2b9e36e8a331341) (w 0x2ba642d831d0312 0x194632986510009 0x194e13b85ed1085 0xdec575c5e9119d)) (q (w 0x2bbe24d844c95db 0x12fc0ea860708c9 0x3340b388fd104e 0x2b44224805500d6) (w 0x210c05f8ae11226 0x19943d88aed0bda 0xc740c489f50dc2 0xd3411c865310b6)))) (q (q (q (w 0x19bc36886ef0e4e 0x216c18e853715d2 0x17542038a2e8c0f 0x1bbc3a5834d0472) (w 0x19bc5734653863a 0x216c18e86070ca6 0x239429c85370312 0xdec0b78acc8c0f)) (q (w 0x17a44d088cf017e 0x6a4413865380d6 0x10ca303c6070dc3 0x83c2c48365029e) (w 0x9c42e785d51536 0x2b4c41387e50596 0x13c42f489a10ca6 0x1b8442d864711c2))) (q (q (w 0x21cc1ce85390a6e 0x2bba303c8e50c0e 0x2b0c38386630e52 0x268446780bf06f6) (w 0x181c20d838b0bd2 0x194e19c835a8c0f 0x181e32785e70c0d 0x111a327c49b140d)) (q (w 0xe2c50346e18936 0x181c45b80b90936 0x27d648486d08e53 0x1a04357c78d0d5d) (w 0x2a6e4948458945f 0x2b3621b80df124a 0x281a570ca3d08b1 0x290a573c499017e))))) (q (q (q (q (w 0x33422d4a438992 0x290e1c58a4295d3 0x1ea4578c66d15a1 0x182c2b7861d1542) (w 0x5bc43186471166 0x206445580bf14ae 0x12640d48a431066 0x19a2521c5e90bda)) (q (w 0x213405f827713de 0x290c2f684991066 0x18744d78aa293df 0x1e7437282a30bba) (w 0x1ccc39d866f0cd6 0x2b9c41480df08b2 0x17a452189ef086e 0x12640c4838b0bda))) (q (q (w 0x26be57281008e77 0x1cec27549ef888e 0x27ca303c6070e52 0x27a437886630f3e) (w 0x1cee06d81048e53 0x196432b8921000a 0x19663cb867e8caf 0x2486080867f8de6)) (q (w 0xc6c1524a43869a 0x181e2f386069543 0x2b9e43182c11099 0xe82579c0d90f9d) (w 0xc5c54c43a186e6 0x18bc31982250b46 0x2bd605b81069533 0x2bde0838ac70521)))) (q (q (q (w 0x115257cc061020d 0x198c39986d3128a 0x5bc53947338cde 0x2bee33f810494e7) (w 0x226a57ec06b0209 0x17fc1594aff8bd2 0x2c0e05d81069603 0x2bfa580c3111601)) (q (w 0x1ac457fc1c302de 0xe2c55a870d0cd6 0x29cc44d466b80d6 0xe2c2e885e9080e) (w 0x2ad60b781c294e7 0x4141a480cd1601 0x1e7c331867d0de2 0xbdc035856d0c3e))) (q (q (w 0x2c06305864710c2 0x1bcc33286ad15fd 0x2c045398239069e 0x218417b89f91096) (w 0x1ac33588a30c8e 0x20c429c85370312 0x179c45384eb0bda 0x1b7415144eb8c0e)) (q (w 0x27ec40b45378cde 0x181c453883109d6 0x1882275c5ed0bce 0x1e7c29cc28f0bba) (w 0xa3a303c6630da6 0x13ea331c683136e 0x19f2332c45b12ba 0x412335c1290d1a)))))))) (q (q (q (q (q (q (q (w 0x1ac083466f95aa 0x1ab60358ab48d1b 0x2ad2369c4c91031 0x1b760358a9d14e2) (w 0x1b56246843d0da9 0x1e7e42281a91021 0x1ca2275c5eb09d5 0x26de250895d85fa)) (q (w 0x14e2311c60b0c45 0x193a29cc7a70db2 0x1eb4354464f8186 0xc0c061866893f3) (w 0x27ee52c828c8cd3 0x29662508303144d 0x29ce2678a718c16 0x187a57fc56f0c39))) (q (q (w 0x1d1a580c5770602 0x22a389c3b90e26 0x93c1a7422f845e 0x2c163d38afe8e8f) (w 0x246a556c30b1559 0x2c263058b078942 0x267e317899f0b79 0xa3a585c59b047e)) (q (w 0x26541524b0d92d6 0x243c0804b0f869a 0x1b761bd86dc9623 0x2b32589c375089d) (w 0x24841a74b158172 0x2c5e17e834e9243 0x18ca334c4a70cd1 0x269a58cc4db0646)))) (q (q (q (w 0x148a58dc303094e 0x2c7e1488b1d8bc2 0x24d4590ca850c41 0xc0c06184a71647) (w 0x17541ef85ce964b 0x2c9e03581c48bab 0x116a4eac9d50b79 0x14ba594c39109b6)) (q (w 0x2ab2595c4590bbe 0x2cb61b1835f04be 0x2cbe05c84a71269 0x129c590cb21088d) (w 0x18ba599c60b1663 0x129c2234b358b26 0x43408789a8966f 0x2cee3cb87b09673))) (q (q (w 0x3e259ec5470a81 0xd7a07cc009000e 0xec2102c363040a 0x278c3b14b3f945a) (w 0x11825a0c61f13c7 0x13842304b4389ca 0x2d1e0768466968b 0x119a5a4c0ed1121)) (q (w 0x1872281c4690a06 0x2e45994b4b8bb2 0x23dc4a98446969b 0x2d463aa8772969f) (w 0x1daa5a9ca510891 0x14c430f89939326 0x11625aac5190ade 0x1c325abc53512d2))))) (q (q (q (q (w 0x2b5407f470d96a2 0x264e4c9852e95ab 0x2d4602780510569 0xeb25acc3ff0b59) (w 0x167c4d44b5b9592 0x177c2994b5d8b3a 0x1e263cb878896bf 0x2d56305859316a9)) (q (w 0xe4449a895308b1 0x136c47a4b61886e 0x2d8e2c9852e91eb 0x30c18184a71389) (w 0x2d962c985bc938b 0x112c5b3ca850c49 0x1d8e3cb876296d3 0x14825b5c7550ecd))) (q (q (w 0x2cec3b74b6d9376 0xd9413683349677 0x1e343b84b6f86be 0x4de09b81288ee3) (w 0x2dc621b8a9f0891 0x14525b9c4250a29 0x139428a4b7589ce 0x27e43b54b77884a)) (q (w 0x27e62b7861e8ed7 0x2de62c8838b0a85 0x2dee45b84db0fc9 0x271639686d71389) (w 0x6245bec0cd0569 0x1d963c6876496ff 0x19145c0c54b0c11 0x1c263c487089707)))) (q (q (q (w 0x1a420f83b10b82 0x1e26114836280d3 0x2e161858aad066a 0xd7c1b2826b0669) (w 0x97c0428236970f 0xc2c5568b85066a 0x9b40f54b85970e 0xd7c1b28333066e)) (q (w 0x2e2e1c585409713 0xccc0f54b8d8312 0x2e4650588f6971f 0x22725c9c46b08c9) (w 0x22ca5cac8a30b26 0x2e4447a4b978722 0x150247ac0e309b6 0x24fc2e04b918092))) (q (q (w 0x1ebc3184b998c3a 0x2e7620f83b09737 0x2e6232fc65f0009 0xc441af4b9f8c16) (w 0x9845564ba185ca 0xcdc3c482b09747 0x2e960d782b48f13 0xd941b183371559)) (q (w 0x2ea61c88534974f 0xac25d5c4a70c41 0x14642984bad8462 0x62418882ae975f) (w 0x1be637d86f89763 0x14ca5d9c3110561 0x2d5a5dac3910a32 0x1a0a5abc5930722)))))) (q (q (q (q (q (w 0x10dc5994b6b96d6 0xcd41b14bb78172 0x1c0634bb982a6 0x2eee59d8634818f) (w 0x7aa3b7c7970edd 0x2cda3cbc30d0612 0x79c1874bbd8186 0x10dc5a741e783c2)) (q (w 0x2d3e3058b24861f 0x2e225dfc60b1631 0xd925d1cba71746 0x233a185c30b04da) (w 0x136c4794ba786f6 0x12e025822e9783 0x16aa117c56b0b5d 0xdcc1d145ab8ad6))) (q (q (w 0xdc61b883888747 0x6d20d8c1650361 0x5940d941b582ca 0xe262b585ac8367) (w 0x163a2c6c5690b19 0x58c0c345698ad2 0x6160b18184830f 0x2d622c7c56b13ad)) (q (w 0x15842c0456b8ad6 0x15fe2b0857e8b03 0x67a2bec5610af9 0x5740cd419f82ba) (w 0x6860ae81a08337 0xa020aec15d0339 0xda41c2419d82be 0xe161b5839a8503)))) (q (q (q (w 0x146a1cdc5630b45 0x56c0bd451b8aca 0x168e06c8b2882f7 0x2e1a2d6c0c31635) (w 0x135c1f945af829e 0x1a6129806887e7 0x2e124ebc56316b9 0x56c4914b1b829e)) (q (w 0x197632e800482b7 0x1232ac6550009 0x199c01640058cb6 0x196e35a81de805b) (w 0x8020efc6b703bd 0x1b0411342018d7e 0x89e36182268ccf 0xee20cec6cf0339))) (q (q (w 0x1c5c1dc46b58e22 0x1afe38c83b88d6f 0xf6a1dcc71b0771 0x1c7c1ed46c18e3a) (w 0x1b0e39083f487b7 0x12021fac72307e9 0x1d0424046cf8e7e 0x1c5e3a284808e23)) (q (w 0x146a240c7430901 0x1d7428d47198eb2 0x146e3ad851a8e37 0x179238ec7910bc9) (w 0x1eb434a45e58f26 0x1b0e3d686c28d2b 0x802367c7ad0d9d 0x1e8436042018f42))))) (q (q (q (q (w 0x1c463d087108d83 0x19da38ec7a10e39 0x1e3401646778f1a 0x199e3c68666805b) (w 0x1a0a1fac78d07e9 0x1d5434b46838eaa 0xf6e3aa83da8d2f 0x1a4a38bc7550e2d)) (q (w 0x1bec11346938df6 0x196e3cc865a844f 0x195235ac7990d69 0x1e6c0ef46558f36) (w 0x1a6e3ca869a83bf 0x1bf2351c7950d45 0x1e5438046fb8f2a 0x1c063ca87188dfb))) (q (q (w 0x1ada002c77f0009 0x1d2439246b78efe 0x19763a4865c8e33 0x1a7a35fc7490d7d) (w 0x1bb4353469f8dda 0x19d637686748d4f 0x62366c6ed0d99 0x222400c43c18782)) (q (w 0xd9e1b380188ddb 0x621b9c3730031 0xf1400c43bd877a 0x1c7e40a8018878b) (w 0x62390c8810031 0x217c00c472390ee 0x1cfe44a80188e4b 0x623a0c88d0031)))) (q (q (q (w 0x212400c474390f6 0x1d2644280188e8b 0x623aac87d0031 0x5c1e34019905e) (w 0x3600683c6802f 0x1bb2009c013078d 0x1fcc1b343c79002 0x1bb60b0871a86cf)) (q (w 0x1c0228dc1610a35 0x1f9c38f416182c2 0x1c6e3fe87208e03 0x1c9238fc7f70e45) (w 0x202c39f47218fde 0x1c9640187408e47 0x1d1239fc7f90e85 0x1ffc3a447418fda))) (q (q (w 0x1d163fd87548e87 0x2c7a00cc7eb0031 0x26c4146474982de 0x9e450f475582de) (w 0xa3c0b6875984f6 0x23fc3aa475b852a 0x5c4484755936a 0x1d7646e800d0026)) (q (w 0x176437888ff0a45 0x5bc2b78987069e 0x1d8c58e828c8eff 0x187c3d487a30cda) (w 0x15023c6c16f0ade 0x1b9c15047918352 0xe4441c47938f6e 0x10fc1c98a8a8f2b))))))) (q (q (q (q (q (q (w 0x1b023ccc45708b6 0x12a41bc807b082a 0x134c35f44158af2 0x164c41c44d989b2) (w 0x109428646c1907e 0x1e8649788f68f37 0x1eb636b87650a45 0x5bc3c6828d0bb2)) (q (w 0x9ac5c747ed8ade 0x20561b2835f04be 0x97c417c33706c5 0x1dfa424c8150f2e) (w 0x1fb23bfc25105ee 0x18c23c6c78d0bba 0x2d2c29147ed8b22 0x287242fc8ff122e))) (q (q (w 0xec243bc43b0872 0x2e44c2487b8836 0x2b94226487d8936 0x2e4442c1071103) (w 0xec2446c49b1113 0x274c1474895954a 0x269a491c9b512da 0x65450f472b8e56)) (q (w 0x97c0f54987831e 0x344545425f84d6 0x164c0c98530934f 0x130c4e649b18a32) (w 0x103420b83b8939b 0x130c308862e954b 0x1af258fc5b7154a 0x16dc55286310c26)))) (q (q (q (w 0x2d408345b7939a 0x2d2e0c98bae9653 0x7125acc4c509ed 0xd3a5aec105053a) (w 0x1a145ae4b8584a2 0x1433c4b5d8d66 0x1dec2c040e781ce 0x36c32f45818d7e)) (q (w 0x17c02b865e8cf3 0x2e3e4af84f6970f 0x2f0e24584c3139a 0x197c13e80d10541) (w 0x5ac0c8818b0d7a 0x2f160e381c502e2 0x3445e3c27f0541 0x2f245c38bc49793))) (q (q (w 0x2f1619c82b2970f 0x1f8c15c8bcb81e6 0x130c27b4bcd90b2 0x2d625e8c48b179f) (w 0x33c080448b8916 0x23f42234b598162 0x1d343a5896d126e 0x178c1504bd389ee)) (q (w 0x19ec4b6890d088e 0x2f5606b81010cfa 0x412247c48f179d 0x2b40804bcf81ae) (w 0x1ac0e34bd781a2 0x2f6e056865c97b3 0x1c825b1c51916c5 0x2f760068013002e))))) (q (q (q (q (w 0xec25efc5dd053d 0xaca5f0c06b06f6 0x105c27e4be38572 0xca43194be58936) (w 0x15c06a81048653 0x269e06d89a697cf 0x2fa623480cd15f9 0x4a409580b500f9)) (q (w 0x1f4607987d08257 0x2c7c2db83270d79 0x2c7e06b82a08b6f 0x2f5c08280b50cf1) (w 0x6441c24679820e 0x1c2c14f89b1156e 0x19ec340890d1396 0x9f4193806b0cf2))) (q (q (w 0x1afc1dc86fd0d76 0x13ec24f84cd0e2a 0x223c46d880509fa 0x6f433c49b1891e) (w 0x1a1413e8327053e 0x2a943db86bd0dce 0x26c4125823f0b6e 0x2014125823f091e)) (q (w 0x14822dbc88f11b6 0xdbc43f88930ade 0x126427e49b186d2 0x2fae30589f897af) (w 0x183416b86bd1549 0xb5e313861d09fa 0x18725f6c4cf09f5 0xb5e16b8bef8ace)))) (q (q (q (w 0xb5e16b85b909f9 0x2f322dcc60f0c41 0x22d412888710b6e 0x1af4178812a8b6f) (w 0x131459c8aa50cea 0x103420b86930b6e 0xb5c27b84fd0f52 0x94c44788db100a)) (q (w 0x2912095c24b047e 0x15bc095874d122e 0x4ae2f988e7119a 0x3f2129c56f1489) (w 0x128409542d780aa 0x2b02095c5f311ce 0x3c444844c58836 0x3d45a445b781d6))) (q (q (w 0x23342b784c48ceb 0x128409585f311ce 0x18c2095c5f311ce 0x1112262c2190436) (w 0x15fa522c36d06d2 0x15fe2b086b50eee 0x2f7c2624ac183ea 0x1b1259cc219042e)) (q (w 0x2f7e12d8b498cb6 0x2a725f8c0290a4d 0xa925f9c36b06d2 0x70a5fac219042e) (w 0x15845f74bf782e2 0x2fe60f8862697df 0x2fee2bc83810ec1 0x14ca5fec2eb0b71)))))) (q (q (q (q (q (w 0x85c5d74bff807e 0x2f40834c018436 0xe0443b4c0380be 0x29165228447089a) (w 0x1b225ffc03d17fd 0x146429046c99516 0x2fc60b88bf0980b 0x2a2a603c4090e29)) (q (w 0x18ba604c715015a 0x18ca605c5670ac6 0x18ba606c3170c26 0x303e26684fb07d2) (w 0x187a608c3170691 0x10241d74aab9556 0xbac18a83489827 0x305e0d682b6982b))) (q (q (w 0x13da39dc0570e75 0x10441dc4c19899e 0x2fe60fa8bf89837 0x71a60ec6830201) (w 0x11a260fc107145e 0x2f72610c2b700a2 0x1df41cd486d90da 0x308e18f834c97bb)) (q (w 0x30962b085650a41 0x26a613c6130c61 0x2a02214c0870852 0x1dec2be4a818b22) (w 0xbac608477b8d7e 0x8ec12386ba9823 0x34009873e9853 0xec2458c8b1002e)))) (q (q (q (w 0x30ae27d8a139426 0x30b65fe89591821 0x1192617c2e513e5 0x1f8c07985f908ee) (w 0x22d427884bf099e 0xbf45134c3190b2 0x12843058c311867 0x2fdc5454c3190e2)) (q (w 0xb214ec29d0d72 0xf440b8805f17e2 0x1cec27e8a8b0796 0x1a143b189711792) (w 0x1e8c3d287a70dce 0x26a42bc861d0f52 0x2fc611d82470d72 0x18745c385790771))) (q (q (w 0x1bcc48689171442 0x2fc41a686ef0de2 0xc7430584cd0986 0x2e3c4c54bf1985a) (w 0x30c430584a117e2 0x233444788db100a 0x1be41a44bf190e2 0x30c624d88a497ef)) (q (w 0xd2261ac1950a65 0x30344d4496592ca 0x30de21c8444981b 0x30e632c86f30691) (w 0x1a1438a8bc90cad 0x1d5c1bf83790dce 0x195e03584fd112a 0x41a5f8cbf11295))))) (q (q (q (q (w 0x3cc3f1467f8cfe 0x2f4e05c8bd29877 0x13f261ec6850209 0x1c2c1d84c3f92e2) (w 0x17643124c418d02 0x7d40f781f10a46 0x1af4621c91711fe 0x1d34193832d0772)) (q (w 0x225427e865706f2 0x2ce412d4c4580d6 0x1c143738c43126e 0xeb2623c70f0e0e) (w 0x2fd412d4c4986fe 0x19f433d8c43121a 0x2b3c0e1425b820a 0xe1428c81930a4a))) (q (q (w 0x2a2c0b8837f075a 0x311c12d80d101b6 0x1c541dc86fd0d9a 0x1ac622841d0822) (w 0x195c5ae875684b7 0x1af232bc06b09fa 0x2e1c2bd8327065a 0x245c48686af0c3a)) (q (w 0x182c33e867b0d02 0x195c20883b90cf2 0x133c5e684a104b6 0x236c40284cd0986) (w 0xd0409588b5111e 0x4ae03588cd17e2 0xa5c15a81671525 0x41c08280ab019a)))) (q (q (q (w 0x1d5c17286850d66 0xae425084f7144e 0x894193829c84b7 0x18bc47980d10af6) (w 0x24dc39d81050c3a 0x1d2c34286b3122e 0x128427b87570e9a 0x182c095825b10b2)) (q (w 0x2fc444788db100a 0x70a095c06b119a 0x4ac4a5425b8326 0xa764f185208257) (w 0x195e13a814f06c1 0x239a33cc32d0d75 0xc441ae46cd8942 0x286448a46fd85ca))) (q (q (w 0x24561e184b88e77 0x23ca4fec9fd13e5 0x133c3f24a93971e 0x2d765b58106959f) (w 0x2f9c5ac8c031515 0x2e1e3058a2696d7 0x2f9e1728b8f899e 0xd225f8c6e70ee9)) (q (w 0x130c35f4a6594ca 0x130c38a4c43899a 0x12244424c45899a 0x2f4e24d8bd2988f) (w 0x18c24cdc99b0d51 0x1edc31a4c4b926e 0x1b9434180fc989b 0x28be5178104989f))))))))) (q (q (q (q (q (q (q (q (w 0x196407e4c51838a 0x2f5605c8bd498a7 0x2c6c59682331559 0x13da58dc14f0b5e) (w 0x106427e4b2d8932 0x9840f54419892e 0x23bc27d426d84da 0x35c42d4c55820e)) (q (w 0x4ae2f6812a98af 0x1d82509ca1309e5 0xa823b0c4990ade 0x187262cc6ef121a) (w 0x2ae41a74c5b8c1a 0x317617d85771573 0x111a4acc959069d 0x317e27b896f92de))) (q (q (w 0x18ba4c8c60b1321 0x26a630c4f712be 0x23ca131c263010a 0x35c3eb4c6392be) (w 0x23ee24c88fa98cb 0x1482633c0590209 0x1182634c3790af2 0x2d2412c4c6b8716)) (q (w 0xc640cb829e9693 0x269c0cc82a298db 0x31be35d86b90cba 0x31c61f483e50a5d) (w 0x31ce1b583690755 0x2a8263ac1a30561 0x2f42264aa181ae 0xbdc30f4c778706)))) (q (q (q (w 0xff422f83a098f3 0xefc25b445f809e 0x191c30444b7897a 0x31ee06682ae897b) (w 0x31f62c9860b1281 0x267e2c9860b133d 0x27562b7860b13a9 0xc243cb826d105d)) (q (w 0x177c5b44b899712 0x176c3124b698bb2 0x1d944e387a50896 0x112a63fc5210ece) (w 0x14842ed8767138e 0x2e42640cb690c4a 0xe4450a4b91808e 0x1d2c48484569907))) (q (q (w 0x321e26787ca990b 0x13da644c5db08ad 0xc0c49d4c85990a 0x19045c4493b8942) (w 0x16541c7852e9713 0x16fc55f84fc9917 0x293e5278626957f 0x14f25afcb5f11d5)) (q (w 0x2eb2646c53b09d6 0x101c2e94bad8466 0x1340d94c8f8ada 0x28de51b84f68367) (w 0x18ba648c5471919 0x37432f4c938b32 0x1c541dc879901a6 0xe341f986c2992b))))) (q (q (q (q (w 0xfce49b89090b32 0x1b0e30485eb08e5 0x116c64bc9690a5d 0x326e4b485329933) (w 0x321a64ec1090251 0x19c5ce4c878672 0x24244e58b2a993f 0x328638283ae9657)) (q (w 0x2122651cb6d0891 0x129c53d484982aa 0x2d5e21b8b56994b 0x3212653c5190a45) (w 0x32a624684c1087a 0x15d452e89190c4d 0x2fe41a74919893a 0x37c22c4bf985f6))) (q (q (w 0x32b613b828e9957 0x1b62657c31d0541 0x32ce1478cb1983a 0xeb265ac06b1119) (w 0x1a140804cb78e16 0x32ee2f588749973 0x32f637187710a65 0x126c440c8810201)) (q (w 0x129c3944cbf8172 0x2dc0804cc185fa 0x2bbe05c8aee9987 0x1e741a38a750c61) (w 0x1c743c786f10f5e 0xdbc1b6827705ee 0x324253ac31d0c16 0x132456f4cc58b22)))) (q (q (q (w 0x33264dc828e998f 0x144a665c96d15dd 0x27ca666c63f085e 0x19c403e4ccf85fa) (w 0x334e044814a99a3 0x33561b783691469 0xda41b680c30891 0x334e2748cd299af)) (q (w 0x1da266cc4270a29 0xff42334cdb8cda 0x11b42324cdd88ca 0xa3c4ab812899bf) (w 0x25fe237897e99c3 0x1bc2671c277163d 0x332e18e83491996 0x27e262ccc590691))) (q (q (w 0x29bc54e4ce585ee 0xcbc6714ce78ee6 0xdb413b85e499d3 0x1192675c60b06de) (w 0x241a676c461009e 0x271c6754cef85ee 0xda41b680bf0892 0x1a5e34b86e499d7)) (q (w 0x17b443a8ceb1059 0x179c4494ceb8bd6 0x119a423c84719d6 0x2b244d8404d809a) (w 0x26c61b4836b0756 0x2632675c0670209 0x1a5c1504cf18992 0x138424346978272)))))) (q (q (q (q (q (w 0x33d6664844899e7 0x29aa67bc9f5051d 0x9dc6574a6b85f6 0x2d3267cc0df195f) (w 0x29bc6394cfb85fa 0xdbc1b5852f0ee6 0x16b2639c8830b26 0x1b9c6264cfd8c16)) (q (w 0x1c36386852e989b 0x324267fc9610c69 0x211c44747ed8fda 0x221c3f88b48908f) (w 0x15760db855c8fe3 0xada443c3a308c1 0xbd43134b498622 0xa1e143871c9a03))) (q (q (w 0xad2681c48309dd 0x1a8c0d04d058352 0x342617b83489a0f 0xa8a685c0bf1249) (w 0x20c0294d0d9262 0x8ac1c44053873e 0x8ae12e89988107 0x97624d8a531491)) (q (w 0x2ed41c881bb0759 0xf5c23c83b89333 0xc9c19689a894a7 0x1264305891c9a1f) (w 0x14cc110819a9a23 0x182c6304d138a5e 0x12b46794d158932 0x37c49882a099e7)))) (q (q (q (w 0x72a68bc909121a 0xa3a017c033005e 0xc0c4f640338eb2 0x99c0e747598c16) (w 0x1e424f6c06f02fe 0xbd41a44d198a92 0x2ed44b4845a9a37 0x128461949698722)) (q (w 0x40268ec60b1867 0xdec2924c399872 0x26b607a89ac9a3f 0x2012690c48f0afd) (w 0x1540ea4d238bda 0x26064c084569a4b 0x116a51eca3d08ad 0x1b40294d2781be))) (q (q (w 0x263e486898e80a7 0x18c25ddcbbb0a61 0x13243174d299432 0x126449a4d2b8c16) (w 0x14f41ff83a09a5b 0x34be05b829087ff 0x1fd63fa85eb1009 0x348c3f4815f0cd1)) (q (w 0xb944e4415f8fea 0xf84108858c8cd3 0x57c2f388088fd3 0x2ac589415f900a) (w 0x20161fc85168feb 0xa52404c3230691 0x126439549c985ea 0x175c1fd822e8e57))))) (q (q (q (q (w 0x10bc5ba43fb8b9e 0x348e17283649627 0x146a698c0550761 0xdbc0b0451b86de) (w 0x1bb61b786ec82c3 0x294a029c0f100a5 0x128c5fd40f18ac2 0x2e8e15c8ba294a7)) (q (w 0x21222c0c5610b01 0xeec48a48498c86 0x2fee1268c5c922b 0x1ca1f9c4d707e5) (w 0x32a038c071000e 0xfca004c0c90012 0x146451a40738816 0x57c05a8bda8193))) (q (q (w 0xfce3e888448197 0xb4c04f8bff143d 0x704148828d0432 0x1acc3368a330546) (w 0x57c0c982770dce 0x7040f8828c8fa3 0x9dc359866d0fa2 0x266c0e047d18326)) (q (w 0x2d2c0c98c01044a 0x2ffc04f865c9337 0xa4429282a30052 0x1aa44da88ff121a) (w 0xa6442382770d56 0x57c0c9816f0a32 0x19b400f87d08053 0x7e14c884704ee)))) (q (q (q (w 0x7c3b483a70a49 0x1aec01481c3003f 0x266c28c81930a66 0x2d2c2b1816f04ee) (w 0x158c00f402982be 0x64c29981c31696 0x275c0b0401f8a32 0x7f411282d30d72)) (q (w 0x2fbc30e88f30c5e 0x245c38e87110f6a 0x28447b87351476 0xa64423827f01c2) (w 0x19e2050c15f086e 0x187447981fd05a6 0x28ec48b87b517de 0x1ae20b0c15f0e6a))) (q (q (w 0x1e74605861d03fa 0xcb438e878f0f5e 0x19e60af829b05a6 0x2fbc1dc81210e2d) (w 0x18cc3d787b5122e 0xe341c886ed0cf2 0x197432f816108aa 0xa6442380e51516)) (q (w 0x484240467982be 0x1ddc2be85990d7e 0x7f4169832d0cb6 0x2fbc30e88f30c5e) (w 0x1cdc0b089170f6a 0x19e447b87351476 0x10dc14c88470142 0x57c1bb837d06f6))))))) (q (q (q (q (q (q (w 0x486376878e8143 0xe44070829b0cbe 0x115422b88f30726 0xa644238909126e) (w 0x284223416182be 0x5843ce87270c42 0x28621b837b06fa 0x1e0c376856f0735)) (q (w 0xcb40fe85e50d7a 0xe341c8829b05a6 0x18bc605861d0c42 0x1e9c22a845711e6) (w 0x1c9c4e38909126e 0x57c21b80a1088a 0x5860bc82908143 0x10dc1bd8b3f0889))) (q (q (w 0x2e403588848537 0x1d944cc85248903 0x1c9c39689cb0e16 0x179628c843714fe) (w 0x19e648689091a19 0xe4421f80d308b1 0x1c5e11c8c8e8ddb 0x1c761488cdb0a49)) (q (w 0x23da3e8c4750a21 0x2d824cdc1011252 0x178c5904a1f81be 0x1fc43644a358bba) (w 0xa7a364c15f04b2 0x14c216ac2d305aa 0x86c10c87f19462 0x106c2b78a4e9463)))) (q (q (q (w 0x2c861c8852e949f 0x37c0814b3f8a32 0x116401e85349697 0x197c28d83930b26) (w 0x177c03983b90d7e 0x146e0af89cb1212 0x28725edc0d308ad 0x23dc22a80d3072e)) (q (w 0xe4422c4a1d82be 0xde42b885209803 0x9fc1514c5d8bbe 0x20142884c8f81c2) (w 0x324e2ed8c92900b 0x160266dc8ff0e91 0x16062dd85bf03ea 0x1882686c9611669))) (q (q (w 0x13443174d3385f6 0x5440a24d358c22 0x3642698456828b 0x134426b89a89a6f) (w 0x9e44824d3982be 0x34f606c81049a77 0x34fe27d83cd09ed 0x275a54cc15f1531)) (q (w 0x57c3ad49d782be 0x261e0af89868eb7 0x12328c15f0ca1 0x57c32a400582be) (w 0x21de0af88768cab 0x2a2a32fc15f0cbd 0x57c32e4a8b82be 0x1aee0af86ba8cbb))))) (q (q (q (q (w 0x1ae235ec15f0d79 0x57c32d46b982be 0x77e0af81de8cb7 0x29123ccc15f0f31) (w 0x57c0734a4582be 0x30360af8c0c81cf 0x30a24d4c15f1351 0x57c5ef4c2982be)) (q (w 0x2dae0af8b6a97bf 0x269a604c15f1811 0x57c63749a782be 0x32560af8c9498df) (w 0xca687c15f1a1d 0x101c2eb403382be 0x350620489a882bf 0x350e4d483790a41))) (q (q (w 0xc8c26789cf14b5 0x1974352815c9a8b 0x4ec01d865e9a8f 0x30409180b30272) (w 0x13ec69f83e90772 0x1bbc34a856309ee 0x223c059c6f712e2 0x133c4e686350692)) (q (w 0x1aea091cd450646 0x2a2c3be41398cba 0x28141f683930736 0x335c65d413b91d6) (w 0xd2437880b312da 0x18d44e68d450246 0x296a059c4cf0646 0x152429e4123817e)))) (q (q (q (w 0x5bc40c43e98352 0x2fdc3db46959156 0x2ce19180b30efb 0x2eee28c85931775) (w 0x1a760bd865d0d39 0x66e35c86a30335 0x266a5fbc4d70c69 0x4c3a24cbb81be)) (q (w 0x22fe45f8017001a 0x28ca66bc65f0771 0x65c2cf832d1a52 0x351607684649a53) (w 0xa426a4c5830bad 0xc40e64d4b82de 0x2d6c2904d4d83a6 0xa3c013869c96b7))) (q (q (w 0x81c1b04d4f851a 0x3644cd4207841e 0x354e16182b29aa3 0x2412474c99511d1) (w 0xddc66b490585ea 0x9dc06f82a0932b 0x292c3b289c49aab 0x15bc1bd89c582de)) (q (w 0x35660d485429aaf 0x31fa6adc16f038d 0x31fe18184a70ade 0x18c26aec1931465) (w 0x19c0834d5f93ae 0x249a6b1c0bf1ac3 0x359e49b8d658c16 0x40a4eac59313a9)))))) (q (q (q (q (q (w 0x15dc4d44d69817e 0xc9c0fe80289ad7 0x26d413b8d5d051a 0x148c35489cb121a) (w 0x14640b786ab11fe 0xac40d982b28053 0x17961bd85e48367 0x7026b6c6831985)) (q (w 0x6241584d6f8052 0x35ce0aa85169ae3 0x2ba233cc0df0cf1 0x2c9a574c2b70716) (w 0x38422b4d758312 0x35e61f38cd69aef 0x148a6bdc46f0741 0x1af20fec1f703fa))) (q (q (w 0x23aa6bec2e705e6 0x35fe484893711fa 0x35be0c9816f1add 0x360613c827b130d) (w 0x31126c1c49914ad 0x33b44434d859516 0x1c0e32f8702910f 0xada6c3c2fb1351)) (q (w 0x2d7a6c4c311019a 0x3644814b5f8722 0x363607984689b17 0x13263dc31118f5) (w 0x272c5af404d80a2 0x1441d14b5f9212 0x363e05f892280a3 0xd3a2cbc5971351)))) (q (q (q (w 0x1f4c6aa42898512 0x17b467e883c8fa7 0x17ac45085e711c2 0x17644e58b20907b) (w 0x106c27d8d0d0e96 0x21f2450c4c90b26 0x2dc52d48e186f6 0xa8404f8d4e9a1b)) (q (w 0x66413b8d5d051e 0xbdc5238a6b13f2 0x1edc33686e70c16 0xc746b287af122e) (w 0x36464848c00813f 0x344c6c9c65d0d49 0x365e181878c9b2b 0x15bc6ccc41b18f9))) (q (q (w 0x329c0dc85309b37 0x2d8a6cec8ff0ede 0x106c4cb4d9f8722 0x16f41a18926932f) (w 0x245c3c287b313f2 0x15bc3b689cb0ee2 0xeaa6d0c60b0b26 0x21f26d1c5211592)) (q (w 0xd3a6d2c37b0836 0x24c43c94da78cfe 0x26346d4c92f0f27 0x29fa6d5c31d01be) (w 0x2cd26d6c61d150a 0x1dbc5904a0d941a 0x2cd450687b10bbe 0xa32506c3910b26))))) (q (q (q (q (w 0x280c0e34daf82de 0x28646b24a03869e 0x36c61bd84489433 0x349a6d9c9a70d71) (w 0x3440804d278992 0x36de0c48bae9b6b 0x18ba6dcc2790519 0x2c0a6ddc4cd0b3a)) (q (w 0xdec4914dbd80be 0x124461b4dbf817e 0x134422a4c3786f6 0x1dda6e0c391087a) (w 0x261c29947778cb6 0x371632e8c289b87 0x371e0b58247038d 0x10441d883d309f9))) (q (q (w 0x372e18b8c269b93 0x37361f28c9308a9 0x26a26e7c06b0761 0x106c2794dd185e2) (w 0x1ae40c88a8a9ba7 0x13ec2468aa49bab 0x37432f4dd789ee 0x17c5454dd981a6)) (q (w 0x183c177861e9bb7 0x377e3058b349bbb 0x16ea6f0cd050745 0xd8a6f1c5bf03ea) (w 0xe8c2344de5857e 0x125c27e4de79a0a 0xf9c1f583aa9bd3 0x20f641e88dc9bd7)))) (q (q (q (w 0x237619083170d75 0x1d6a6f2c3391bc9 0x174a6f6c29502d2 0x2f442bf4def885e) (w 0x37c62ec85308aff 0x14c26f9c593166a 0x40a6fac21d044a 0x23726fbc05701ba)) (q (w 0x39432f4df98cba 0x37ee21b8db081cb 0x6826fec57b0c3d 0x37fe0e181c7042e) (w 0x2362307c60f0c3d 0xc743184e018b76 0x11541d381069c07 0x11641d381029c0b))) (q (q (w 0x27221d3c4370892 0x1a1434649c982de 0x67632e819c8d1b 0xdac6ec838d0771) (w 0xbcc0ba82949c0f 0x382e21b8a489c13 0x1aea6fec2fb1bf9 0xe3466b4e0d84fa)) (q (w 0x6bc2a04e0f86fa 0xcdc0b281ea9c23 0x20f415982b50666 0x159c2b2878e9c27) (w 0x385e3508dfe9c2b 0xa5211ec23d0d71 0xca270cc16905e6 0x18441dc43298c26)))))))) (q (q (q (q (q (q (q (w 0x9dc0b4815a8c27 0x8fc35c4e1b82de 0x124438a423f8496 0x92411e4e1d8946) (w 0x36e61778db8847b 0xc5618a831f0d71 0x1e3a211c7190845 0x383a16dc29f05b6)) (q (w 0x1e3a38cc3770726 0x5941584285850a 0x387e13d865e9c1f 0xa840c9862b0241) (w 0x16c1d641218546 0x7ec0e3405b8726 0x3860708bc68c57 0xcd20f5c83d03d5))) (q (q (w 0x20f45564335907a 0x298e41e8a62955b 0x2e8a5b7c83d16dd 0x20f42d74ba3907a) (w 0x2ee641e8bb88b5f 0x323cbc83d0f2d 0x20f440a400d907a 0x97e41e825e902b)) (q (w 0x5a009c83d0025 0x20f458d4017907a 0x9b641e826c9637 0x21225c4c83d1711) (w 0x20f41154849907a 0xb6e13e82da8457 0x6241ec64b1745 0x9442e04bc7801a)))) (q (q (q (w 0x388e18c86ba9c43 0x389600680170e81 0x3792713c0170e45 0xc2c5dc4e2984e2) (w 0x3002715c64b04e2 0x4c5e3495392a6 0xc241154bc7802e 0x3400b87009c5b)) (q (w 0xd7c199822a9c5f 0x8ac4174e3186ca 0x20be71883090f2e 0x11625ffcbff1a25) (w 0x4c71340398072 0xbcc35d4d13801a 0x2fc41a4e2785ce 0x160e2c185289c67))) (q (q (w 0x20da71ac5190a49 0x15bc2934e37817e 0x38e6126817a8a4f 0x384a71dc1530f9d) (w 0x7aa71ec29702fa 0x379219ec33f067a 0x18343884e2d9c5a 0x344e2168d129c7f)) (q (w 0x3892717c0131c5d 0xbcc34e4e258026 0xccc0f5469d8056 0x390e1c18cd69c83) (w 0x323c070821d02b9 0x323e0d482b082bb 0x38c271dce3b109d 0x38b632181531c5a))))) (q (q (q (q (w 0x2ee2132c2650669 0x38c618683090456 0x2652720c3371c81 0x2f432f499586fa) (w 0x166c3184e458162 0x34642b583e89c8f 0x138c2748bc69c93 0x18fc21285129c97)) (q (w 0x192c31f88729c9b 0x394626283469c9f 0x38a2729c59b0b79 0x23943f2894f1c9e) (w 0x364198494f89e2 0x381e70384549c9f 0xeaa72ac1f702f5 0xc9c35c4e57879a))) (q (q (w 0x6a429888d09cb3 0x396e2b285630312 0x2ef4253830316cd 0x153c1ff854096cf) (w 0x39762b5853c87ff 0x15aa72fc7070759 0x2a1457f4e618466 0x126c4b74e6394fe)) (q (w 0x2cc24b7c437198e 0x25ea598c60b05fa 0x1ee252838100f6 0x2e421b8b311295) (w 0x399621b8b30998f 0x38f2063c0a5018d 0x7ac44882e3014e 0x390415881a3034e)))) (q (q (q (w 0x30bc14b817d0302 0x129c59b89c70f4e 0x5f640385f311ce 0x17dc4718aff1199) (w 0x1e9c46189551c56 0x2cdc18789c70992 0x4bc473860b094e 0x31c44880f90be6)) (q (w 0x114422080cd014a 0x10dc438817d100e 0x1f8c49b8bc0814b 0x2cdc18883390e4e) (w 0x29421b894b17c6 0x2e466385ed10e2 0x132424c830e814b 0x10dc59889a0818f))) (q (q (w 0x5f605288410172 0x155c1ae8a810b9d 0x188441f82e504e2 0x1e9c2b68aa30ade) (w 0x1c9c4e38a89126e 0x20dc2538b370c16 0x60641585e91342 0x60214bc49b061d)) (q (w 0x2940be8841086e 0x331441c40a58172 0x21020becb350c5e 0x2940c0c2c30576) (w 0xaee49f89f8814b 0x2a2249fc43719f5 0x3212540c4a70172 0x2a2621b84c90932)))))) (q (q (q (q (q (w 0x54c7158e6311c5 0x2a2259bc4a7100e 0x21c459b88c301be 0x182c47a87e3127e) (w 0x23d60528859086e 0x2a26213842d0eb9 0x10dc2248ae51249 0x2cde64d8caa95cb)) (q (w 0x39325e0c4e90eb9 0x2e44f74be389d2 0x10dc4a98a7e985f 0x23d647a894892a7) (w 0x1a0c4a4ca3b074d 0x321636f86e512da 0x326e039838d1941 0x23d647a85f71199))) (q (q (w 0x32862ab86450c11 0xeaa662cd670f39 0x164454b45b38b66 0x2a5e1c88b3f0756) (w 0x3072663c4c51ca5 0x282c4934c1d81be 0x2e45724e2b9802 0xb5e16b81d09c7b)) (q (w 0x2eba47ac5ed11e9 0x1b945e44bf197e2 0x357a733c65f183a 0x15d46b54d5f9a1e) (w 0x39a671e88289ad7 0x54c5dc820906c9 0xffc00381868413 0x2a7c73442038406)))) (q (q (q (w 0x39ae2bd8d389cd3 0x39a647a80a51cd1 0x80e0e8820303a5 0x23d442085e91cd1) (w 0x2db65b6844491eb 0x2db44e385d91609 0xa92582c56f088a 0x307473380410dca)) (q (w 0xe0c22183b9162a 0x211c71e80df0702 0xc743d084d109ae 0x216406f82c510e2) (w 0x23d416488cd014a 0x216406f8437185e 0x110e47a82c9014a 0x2f2457287191599))) (q (q (w 0x1e8423c80df190a 0x30ba3d0c0df0172 0xd32572c0df086e 0x17dc2214b158486) (w 0x10dc2538c2e8887 0x310662081049c7b 0x20a2733c4d71329 0x110c05288470f42)) (q (w 0x20ac0528829063a 0x110c42088f50596 0x23d638583ae8f43 0x110c0528ae51051) (w 0xdec5b640a58f42 0x1e8624d89ee8887 0x3942572cb4f0149 0x5e40198b6d8642))))) (q (q (q (q (w 0x1cc433682951c12 0x112449186f10f5e 0x39a657288e69ca3 0x394a598c0c31661) (w 0x1640814e538486 0x19f4737c0dd1cdb 0x10dc1bd8dbf1ca2 0x241c4b58d549ce3)) (q (w 0x2dec6a84e73863a 0x39c25bdc4510fca 0x39c605280bf1126 0x1b644e38ba70891) (w 0x10dc73885dd051e 0x39c657280a5017e 0x11244de82850e4d 0x135c1cb8c98850b))) (q (q (w 0x39d66ec83b8872f 0x39c605282f51ce1 0xc7473bc0df1225 0x2cc40524e7990b6) (w 0x32146aa4b31886e 0x233a73dc31d01be 0x335a738ce7115ca 0x271c1d34e7d8726)) (q (w 0x1b4436c89090d06 0x39fe0d483fe874f 0x84491867d0205 0x354a740ccd70056) (w 0x19ec16b4d53867a 0xe445ab8b2b0312 0x39fc0c188d70b26 0x2dec07480ef0e46)))) (q (q (q (w 0x155422882c3017e 0x26d448242d7819a 0xc7415086df1d07 0xb5c742c85b04ee) (w 0x38aa16bc0a5019a 0xabc59083110bb2 0x2d5c39c81890ee2 0x2d5e2c984371802)) (q (w 0x2c8403084130a35 0x1db439383ad0756 0x26546c784490e0e 0x2fc21b84d709a2) (w 0x33da28dc3910b26 0x146c50684550bba 0x146e1c880bf086e 0x249c67bc3210335))) (q (q (w 0x1c9c4e589370a6a 0x135c26889950892 0x164c0db8437141a 0x399c22a4e2b8722) (w 0x1dcc4b68a3b0892 0x17643088b210eda 0x146c17982e71c56 0xe445ab80d301ba)) (q (w 0xb0c68288d70b26 0x224c28e84370532 0xb5e05282d7017e 0x2fc16b8e7b10b5) (w 0x39a43228ae511ca 0x2b0a16bce71014a 0x30c4b7451b8e0e 0x2312561c0a512df))))))) (q (q (q (q (q (q (w 0x2cc416b8b5792de 0x8a40da42d7814a 0xa8a598c1d503a2 0x12444d44e2b8312) (w 0x25344734e678946 0x2c1216bc2d715ca 0x1ddc2be4b0586f6 0x271c3d387588eef)) (q (w 0x23ac2ec8c969ce3 0x13f264bca0d0722 0x25bc16b44218842 0x9546d342d7814a) (w 0xada4b7c7c500ce 0x6a47248e7b867e 0x399605f8e649c93 0x145a539ca730fc5))) (q (q (w 0x10dc4f74e878856 0xd22744c0d9017e 0x3bc73f467f8cfe 0x2b1c4834e8b9a0a) (w 0x3a2e1618e8a9d1b 0x146454b856d1945 0x272c3858e8b11ae 0x2e9c22487270e5a)) (q (w 0x10dc2288aeb0bd2 0xb5c5bd8e790aae 0x21cc0528e69017e 0x153c30442d795ca) (w 0x39fc5c88202952f 0x17a42a782c30352 0x2cfc2d98ca28407 0x80c46b85190722)))) (q (q (q (w 0x1c9c39689cb0e16 0x17a44678ba70892 0x244a2d9c43708a2 0x16cc73c4aeb8636) (w 0x2fc572887311ca 0x39a4052828305ae 0x2dee264830e85af 0x2e4624c80bf01be)) (q (w 0x57a5b4cb6918fd 0x17645b3415f8ada 0x2eb4212822e9947 0x2d9a73cc5cf0bae) (w 0x253a745c5d70ada 0x80c2d988d70b46 0x216a2d9c34108a2 0x1a1448485b31a16))) (q (q (w 0x2fc14187310e4e 0x16cc57684488b67 0x2b9473482d7086e 0x2945ab80a5017e) (w 0x1c242dd42d795ca 0x1c261c08e428b67 0x21c432184c91185 0x3a0c33e8100929f)) (q (w 0xa147284ae5817e 0x1c24142c5e10bba 0x15c47294d0b84f6 0x197c54583b90d72) (w 0xbcc173866d02c2 0x1c242248cf50e62 0x2b943c380d30e13 0x2fc21b8d0b1d06))))) (q (q (q (q (w 0xe40814ae5814a 0xe606e867d0e6a 0x1afc17a88dd1871 0x25b470484490702) (w 0x2b9406e8039136a 0x253c05f888f086e 0x135c31f88e3014a 0x2b9616b88c309a2)) (q (w 0xa5413d84a51d01 0x223c17a8905185e 0x2fc21b83a7017e 0x134426b80a5129e) (w 0x1a745684cf585ae 0x39d234ec0bf051e 0xeac1d6841300c2 0x2654224872d0e16))) (q (q (w 0x33d422980d3086e 0x238c05280bf111e 0x230c26884d70c7e 0x38e44904ad185ae) (w 0xee417a869f052a 0x25b4224844707a6 0x406e8039074e 0x135c2688ae515a2)) (q (w 0x10dc461863f11c6 0x253c05f888f036e 0xe626480a505ae 0x29434fc0bf1335) (w 0x3a0c3c387089243 0x9341a747099a16 0x296c4da88dd0de2 0xe0c32e82f5120a)))) (q (q (q (w 0x34c05f84370892 0xd0c2df494f81ba 0x1e2c1478dcd17ee 0x1cb43368909126e) (w 0x16644a787310e4e 0x248406980dd0e12 0x16fe21b80a5017e 0xfbc0cf8243044d)) (q (w 0x115450e86bb11ba 0x19b439b86a11c12 0x1edc3d886550cba 0x9e4142862f0706) (w 0xecc2cc85bf0bba 0x2fc0db84370e12 0x37406980df014a 0x2fc6fd419f9242))) (q (q (w 0x5846fc8632844f 0x1c9c33689371c12 0x34c05f82270e62 0x2702113c61101ba) (w 0x1aec46e82430b36 0x5d42b987ac8767 0xe0c32e83b31c12 0x89c2f08279050a)) (q (w 0x248406980dd033e 0x67e05280bf086e 0x23544d98cf71be5 0x24dc22a838b1a32) (w 0xb9c39389091396 0x1a74147844905e6 0x29405f81b7086e 0x18fc471819f119a)))))) (q (q (q (q (q (w 0xb5c461864310e2 0x374069888f0072 0x1122113c0df10b2 0x24244e384550e32) (w 0x223c21b86d10db2 0x283446a4285817e 0xa1411385dd1c92 0x33406f80d310b2)) (q (w 0x2fc6a887e30d3e 0x238c0cf88cd014a 0x230c32188710c7e 0x89e447803905ae) (w 0x164446a83e910b1 0x184469a8b351316 0x1cdc7028448850b 0x1ebc3d8868512da))) (q (q (w 0x233411382850f6e 0x18fc43888e3033e 0xb5c21b88c30c86 0xe405280bf111e) (w 0x29421b803904ba 0x12b4258875c8073 0xa161898e22844f 0x35421d9c3231365)) (q (w 0xfbe3f183e989b6 0x237435e82410689 0x26d437b8e091a76 0xbd405f867d0d06) (w 0x41c02e8dd88483 0xee435f82410202 0xbd405f843700f6 0x51202ec4d109ae)))) (q (q (q (w 0x1cc40438693193a 0x30bc223875d019a 0x1f4424484ad0962 0x12fc02e87c502a2) (w 0x223c21b84510882 0x145a02ec2f5017e 0x138c3ae842b08ea 0x145203dc7d117c6)) (q (w 0x1d74274842508ea 0x110403d84ad0962 0x19c547407b88a2 0xbd405f837b1b1e) (w 0x238c03d81510f8a 0x223c16b805d033e 0xfbc05288c30072 0xada02ec0a5017e))) (q (q (w 0x2b0c02e407b867a 0x5162f788cc80bb 0x3fa02ec05d05ae 0x23dc39e868500ce) (w 0x21243e280a5017e 0x38b43f184db01b2 0x1744388807057e 0xbfc483419f85ae)) (q (w 0x114422087d08483 0xd164618153097e 0x27ba1f7c31114a9 0x2fc21b83450912) (w 0x90435d434581be 0x1364192832b136a 0x330c25289130cfa 0x223c1a287e31d12))))) (q (q (q (q (w 0x67c42c8cbb01be 0x29405f80391186 0x13d20cfc05d10e2 0x126c4b6874d083a) (w 0x10dc0a787c51492 0x132440382bf105e 0x161c720835c8483 0xa5a192c2bf04e2)) (q (w 0x132412087e301b2 0x37c3d04241817e 0x67c1208859052f 0xe405f805d10e2) (w 0xe616b80a5086e 0x341202ec2d70bce 0x164c64b419f8586 0xd94132835e8483))) (q (q (w 0xb5e0a98e3104cb 0x7a132c15304c9 0x5b470d432b9396 0x5bc1bd897c868b) (w 0x1d7c359832a89b3 0x14640b785230ed2 0xb6e48682da8657 0xa5e05f8437052d)) (q (w 0x15ce26c85e11379 0x9dc05f843709b1 0x19ec35e812089b3 0x1ac4ce810302d2) (w 0x1a140dd81028243 0xe9c51e873d133a 0x10dc06f827711ee 0x1a8c11f41bb817e)))) (q (q (q (w 0x4822dfcdff038e 0x32141d38327065a 0x10dc06f82771cee 0xdec2b94121817e) (w 0x4840dd43a782de 0x6ee1b489948243 0x6ca090c4d90241 0x20a2116c2b1045a)) (q (w 0x323226cc2c70582 0x19b414a45738b22 0xa5433487488d3b 0x1a7e1a282908cd3) (w 0x40a384cbb3139d 0x54c3e54719958e 0x1e863cb83608e93 0x1eb64e589371be5))) (q (q (w 0xe2490ce5d0a81 0xe641285e711b6 0x1f4625f84890fa1 0x38ea4a7c2bf1c59) (w 0x241a4c5c0df01b2 0x1a644cac99d1caa 0x287624d8c5e9337 0x51251ecac70529)) (q (w 0x210405f8437074e 0x17cc2f380390bce 0x8a611485ce8073 0x8a21d3c765194d) (w 0x6ac4e742298462 0x9ec13c8dc294ab 0x2b4619e82b29587 0x412572c65d1c4d)))))))))) (q (q (q (q (q (q (w 0x10dc50e4be380ae 0x2fde0358c54943b 0x2fda617cd930341 0x6b473d4c558836) (w 0x325e0358da6990b 0xbd464b4c9d84a2 0x33d613b89049977 0xc5267bc2431c4d)) (q (w 0xc6e18d831f1a0e 0xa3218fc5950b2d 0x24dc4e7459582d2 0x295652a8a5a8b2f) (w 0x34da43bc36d10ed 0x58c1044d07887a 0x82615f882e82c7 0xc92417c5611ad5))) (q (q (w 0x35c57543258c82 0xc7e2b1831e95d7 0x28c2050c60b0141 0x30c63f4a31832e) (w 0xe001815c98ff 0x7a0aec40b1935 0x302c54c401f82de 0xb5e32182d69533)) (q (w 0x2d2a1f4c0b907d1 0x20ec0524b4b80d6 0xe9e1d386d69817 0x326e4e586af003d) (w 0x19ea5e0c4e31781 0x5b414845378a6e 0x295652a83489a17 0x37c59b85e115c1)))) (q (q (q (w 0x6fe61481be966f 0x249a68cc4270a25 0x31346364d379be2 0x1af2626c31d0b3e) (w 0x35461268c6d8486 0x2e2e4848b8b1409 0x2bda6b5c0391349 0x19a257bc06b02de)) (q (w 0x19a60b789b511fe 0x4026c9c5eb0e3d 0x32c4148492b9256 0x24aa658c27b01a6) (w 0x4026e1c43f01a6 0x5e401949019202 0x336a6e6ce09052a 0x8ec4d44cdb936a))) (q (q (w 0x37e604287969be7 0xd22702c1650569 0x33dc1a64e1b9306 0x2b4267bc8dd0692) (w 0x21c0a54ad19c0a 0x136c6444e0589d2 0x13c3c84b199632 0x61a644c54f1cfe)) (q (w 0x388e0e68d4d0416 0x16ea716c2f51871 0xc8c52a4e318826 0x23d647a86809c73) (w 0xbd40808d890691 0x390e12688dc9b13 0xc442c88ae90a7d 0x2e2c2ed88fd0c5e))))) (q (q (q (q (w 0x14fe49b89090992 0x3732574c3730f21 0xbe435d4b8b9c4e 0x390c1a74e4985d2) (w 0x104c1ed4e438692 0x38c21edc57106f2 0x15c669a83b90ae2 0x38c617682ff0d75)) (q (w 0x1e6421e8c5d0e29 0x13240398e5188ae 0x75c7134e539212 0xa3a0ebccf71c86) (w 0x2de44c04cf784f2 0x2de6484893708b6 0xd3a59ece5d1679 0x7be179829503de))) (q (q (w 0x2d2a72ac5eb1061 0x10fc34f4b4b8d06 0x211c264832708ae 0x9dc15181910532) (w 0x39760a88ccc8d3f 0xec41d783791cf9 0xdac1b684549cd3 0x1e641f68bdc86db)) (q (w 0x240a1f6c45b1302 0x2c625eec0590726 0x4ea58cc909126e 0x10f469a89cd0642) (w 0x4ee2648409192a 0x2f8a70bc6551c2d 0x3745ee4be381ba 0x115c11288fc97bb)))) (q (q (q (w 0x71a1f6c3ed1302 0x1abc37b82898512 0x94408286810d06 0x242449b83ec91fb) (w 0x39d633d810487db 0xd3c1a483171851 0x39ee02c8d469cef 0x2bca47ec06b11f9)) (q (w 0x1acc1444af381be 0x114c27d42898df2 0xa243878757156e 0x1ac20d825111fa) (w 0x134421e84568513 0x23f621f8d768e1f 0x34fc27d848f180d 0xcb40c58a32891f))) (q (q (w 0x1d543fa8294980f 0x1fd6060865c8eab 0x71c6bbca010529 0x30606081609cfb) (w 0x1b8c3578771003d 0x5ee012817a803f 0x1b8e0808ac71959 0x26d44848931051d)) (q (w 0x39fe661867d0cf6 0x1152740c0d9016e 0x35b43724e838bbe 0x3a2603387c49adb) (w 0x2812747c43d0771 0x19b44848daf0bc6 0x25a2502c7690ebe 0xac41598189019a)))))) (q (q (q (q (q (w 0x242434f8d169d23 0x19f433d89b5121a 0x23d4083469f8202 0x2ed43b58ab491eb) (w 0x28f651e81069d27 0xeba74ac2f5016e 0x177c65e466f8cde 0x150265ecae10546)) (q (w 0x132434f4e2b9c56 0x178c65e469f81be 0x37dc6f64b37966e 0x136c7404cbd816e) (w 0x3a5e0358d3c9d03 0x24aa74cc1931769 0xdfc292492b89b6 0x2dfc5da452582e2))) (q (q (w 0xe4448489cb08b6 0x3a6e13e813896ff 0x64c1c880df166d 0x2c365868d54966f) (w 0x174a74ec16f1d29 0x13a428a4e9f845e 0x178c6004ea1884a 0x362e26d8d8a9d47)) (q (w 0xee2752c2610f2d 0x402753c4110812 0x127c27e40b5816a 0xd32754c411093f) (w 0x1e4c4ec4eab8476 0x38e19780e3125e 0x2a723c9c3211d55 0x81c2c6492f8722)))) (q (q (q (w 0x28342ed8240840f 0x38e26d80e28483 0xd3c1a4824d0509 0x105e20b849e850b) (w 0x18e031837f10f5 0x39224fc05f1bb1 0x2ca2072c36d11fa 0x8941cd48fd80be)) (q (w 0xc6458a462f8c5e 0xa1635f82851c92 0x380218cc38d1ca1 0x38aa4ecc5610ac6) (w 0xa12506c38b08a6 0x2bc32f4285882e 0x2ec60444178176 0x24244a288ea962b))) (q (q (w 0x8de04482369653 0x2042604c0b71b11 0x54428947498e92 0x380607782b69b13) (w 0x3122715c6851985 0x10fc5ed4c4980c2 0xe443768d94887f 0x3741cc8b2a97b7)) (q (w 0x19540658af89b2b 0x116a728c6a10d4a 0x2be432e43198632 0x6bc70040cb8196) (w 0x18e43208870835f 0x24244e58bda95f3 0xa261448ad697b7 0x9446cf876b038d))))) (q (q (q (w 0x2dfc18889f68ed7 0x149409d49f79d22 0x26a209dc909126e 0x18446064e01862e) (w 0x9e44fd4c0d9532 0x3aae1238c2911ba 0x1be449b87931819 0x1d5c3a58379071a)) (q (w 0x132427d8c2b142a 0x388428f81c6981b 0x1abc20d825110f6 0x1d82756c78b0e16) (w 0x178c4de476186f6 0x26f60b7837b0e3a 0xdec6d889bb1809 0x52c6fc86569377))) (w 0x179c46d4df98672 0x30961bd8c249d5f 0x758c3f708c1 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,93702598165064096694992915),(2,1805979735667294212),(4,14228553877),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,810728206269186100),(15,11474338740137988890665),(20,10957829906074121445417),(22,128450877253388956818538501),(23,6789194545579405975685),(25,51177427936563469212387987540404125700),(28,16979255381),(37,113260906021007),(38,118761685573767),(40,126457663250599),(41,8523364128893101547655),(45,1477228511097069575),(46,92915846799445),(49,12101573074643205824517),(52,508966136084504593),(56,11275468937),(57,227056735150159),(61,6752283041383941660822),(65,131957436039345),(79,37783101291024869933637685),(80,4612109407375734775863),(82,761166616981053492),(89,436884902009806879),(90,18790662149),(96,1387164214124494853),(99,4612122915425703084052),(100,13134545706772720951337),(101,1824111785142272006),(112,1396163717401862163),(113,5838921759),(114,123625283051928447866822660),(115,212945636025492529259076435972),(120,15053034108739421585474),(124,117658348609669),(144,3911101603526941777961),(145,3136239260595290284082),(149,1026920227353051177),(155,85837238488378480580091924),(156,262463237744553761983627837444),(157,309075809883860047686389148921276479370763812882161682),(162,16980574308),(173,3456759802112509794809503356636015011421011972),(174,62128246087688),(175,9445818460804647592017),(176,11363649242107861958661),(177,77379554359465331444195487),(189,10773348923201055662093),(190,7748497031952146771630088902131764),(192,101717107875892),(194,1026919682631073957),(195,1026919682631049348),(205,262460819745340580137078677510),(206,163425616602537183589726994436),(207,1121523313090568342),(208,10847144912193109417990),(213,3137857),(215,1040435979809448071),(216,819750800968704134),(217,8486358059002946240680),(218,1035927981531652230),(221,32039855016569794759639046),(223,8194826372417464354146006098804744),(235,14906410425567597305909),(239,1769972931565568044),(243,138551150149807),(245,102266259734690),(247,11807303351597028188180),(254,1603336999258267693),(256,126034501461787381667758092),(257,9187518997881305858217),(258,9445602264933327020192),(259,633897844408075202315341512864),(260,77380587377132908953485472),(271,1396146124410445839),(273,175926222970928),(275,1139547060267884750),(276,9445818463007429484711),(277,869296994543542434),(278,633894820470041541673427067048),(279,131407076245678),(283,71938724074897649618436255),(286,14610298719827592028177),(287,14610330271413866733609),(288,62129319952471),(297,1711436585461653596),(301,10920936392636995239944),(302,436900846606368821),(303,869296994543485073),(305,72845455265533977341075596),(306,633893309312758013987673882783),(310,1085473625552068770),(320,11953940565911115702276),(322,58492522465415955934092620724578033719),(323,126035018141776923609833493),(324,34155733464315228689178665),(325,27807507699143586621849612),(331,436896998315450421),(333,3726656681889508229128),(334,1715930838434857028),(349,13614260143428863828028),(362,1396149423549374502),(363,76472859994754359093379231),(365,15237452002731508555814),(366,1270082716897075218),(389,77380144655275690485457056),(391,3468402264857574031380),(394,14610298723676822274079),(396,59157582676319694354885823030234365956),(397,262474118335261271873208705030),(399,279808000370424893023302664236),(402,626470506403660189539518193826),(404,210013029621791),(405,3984960646211910934569),(410,869299742987010207),(414,860288145685758111),(418,51509734935509093791522631834990166022),(435,80273342496835),(438,188022797295683),(440,125358554316997),(441,896305396087570564),(450,12027736550504854511622),(452,131957436039342),(459,4058747620859629395990),(461,13503521126143398363182),(464,117661570228358),(465,126457663250566),(467,1391671665398423588),(473,14093821435703147896863),(476,15053020595190753755202),(478,923326993851793540),(480,932334193106534532),(482,986377388634980484),(483,80273342496875),(493,15827815377532200001548),(500,5839167519),(502,1022572326136232493918474911748),(503,9445602257235134111805),(505,7932964725840985636894),(506,128452427041132916653998094),(509,77380144848956866029813934),(511,9187518997880366219398),(522,1878069770868858897),(523,1842008535035191302),(524,1585320400853245969),(528,1585329197751697425),(529,122407871739043814562168848),(532,72845418376549429549342860),(543,188022797295635),(545,3984951637365872042066),(559,14966907031),(573,1585320401255923739),(575,210015110414430),(576,50583239688233),(581,1585320401255964703),(583,14611406631727425896514),(591,15089828501748629823497),(603,138553499295956),(606,9187564043775398912184),(610,210014908588079),(620,1121502422502916148),(629,1121523314164293729),(641,1013428126947221654),(653,1873552976028237894),(658,1603336999258103813),(659,13134644792563807584292),(667,1265541735216627734),(668,15790975927630359339028),(671,124830151204892793897754711),(686,1117020816129425449),(692,1135037413527748780),(693,131957435981998),(696,67798376576657329583401236832008650818),(697,1121523866067132513),(702,13429734148748914294828),(703,58488547110658666822460959487943000108),(704,61147003104704680988997221355635703874),(705,9335137996365947764900),(710,1080994217999302828),(711,131407076188334),(714,11363464594523139973161),(715,227055459876915),(721,188023401275423),(725,131957436235950),(726,68727664713781),(727,77378373745326614956466321),(729,1481746407194722384),(731,1117010915759415428),(732,1711436584052031547),(735,49183728018801218013165088064927760390),(746,9445818464106941358256),(754,3800484193329906098217),(771,15385147558008749203476),(775,1711436585125773371),(777,15053097165180512075842),(785,1711436585126035516),(789,10920963410386737242120),(791,945896811228035281817214500927),(807,436896998315573301),(808,1751936540138848260),(809,58337607600940521033564319),(810,1769950938648330244),(811,77380144655278989489987729),(812,3449113),(813,1751958533056086060),(814,1823994134176776196),(815,1842008532686258180),(816,9924825742699498405954),(817,1265544484197122068),(818,3579091736498750930966),(819,128452426897000134244352014),(820,1032519373351505834276999733268),(821,1265562076852731924),(822,3547445),(823,43985162911752),(826,1117010917370028164),(827,3481873),(828,1860038328989442086),(831,292768064666238984),(833,3514649),(834,3547417),(838,29058474004),(840,3514653),(841,3547421),(842,8412679160296561352741),(843,28412044404934394966654998),(845,3252517),(846,1950091627557322772),(847,32040113279981380490829844),(849,3252519),(851,3350823),(854,1333121018595975206),(855,3481897),(857,3547433),(858,14352044320389790793794),(859,14794766178158820032578),(860,1783483730447679532),(861,1819512527466643500),(862,1842030525603495980),(863,14942340130748496445506),(864,1080990366486618164),(865,9445854489604888641720),(868,18610368442077862137924355328336510980),(870,138555108892765),(871,124826092304153396034289690),(873,963862685744357416),(874,563003285842878534),(877,1535774205868941348),(878,3726625147344119996454),(880,1531277205324840980),(881,270246217768943636),(883,3547447),(886,188023401275411),(892,3547457),(893,3252549),(894,9445602261634254364733),(896,756685010740740136),(897,1472713363241877508),(900,14094141235261988388915),(901,3481929),(902,1481744757457436742),(903,188022595969046),(904,126035018123768025208995866),(905,12950091770787864870978),(906,14610298737421724516418),(907,9445818464098685952049),(908,169876023050248),(909,1026900988382969956),(910,30528992813381748808515604),(911,954843394345042004),(912,864771401797632064),(913,1134987379439861884),(914,1080944183911415920),(916,563000535318757431),(917,4612122914324513988628),(919,11400650838089163833364),(921,126045754128816173979541557),(923,3449175),(925,1400688210098970655),(927,963850593599782998),(928,819735405523927094),(929,1035908187637710950),(930,1008886589873487968),(931,1441187618913329169),(932,8301791526421677801502),(937,1531279404817883156),(938,69292256807205571728195901653097193508),(940,208915598680117),(941,51177427936563469212387987541813526534),(942,136354073264332),(944,15385147569556373119061),(945,3449189),(946,3481957),(949,279805582444985170622241079304),(951,3449191),(952,3481959),(955,277331515939669825596911108140),(957,2271899778577775274351287710793772),(958,210560839303228),(959,4612194980714980483113),(964,9445602261634725044384),(965,3481969),(966,4612194980714644938793),(967,1860053722890649650),(968,1044962120432017577),(969,175926222905385),(970,1035926876180766772),(971,1139516821281816738),(972,119998505593084561080893444),(973,77380144799411771899838671),(975,8523260544995784310824),(976,633901771793504319193440600224),(981,1860038327513047078),(982,1860048775423967270),(996,711649014467035166),(1000,633900261816929527805709639773),(1001,3210026236890128506933),(1012,131957302001805),(1014,115461603292203209733185598),(1016,108210298332287599078989862),(1018,14942159966418610831366),(1026,9445746396616225054880),(1028,175926223011871),(1034,633883637721715641268445642897),(1047,309519165997544756919495245870),(1054,72846082535909922618753184),(1059,1491011),(1060,76472859994754360032903313),(1071,15385147566807594008612),(1078,981897982156210240),(1083,32039670540121858879045636),(1085,1477242806694608904),(1086,53332018856004),(1088,414377899525849108),(1090,414377899525832712),(1091,1035949974583173326),(1092,50583239688200),(1094,53332018757640),(1096,136349240836228),(1098,436899746759081992),(1104,62129319977047),(1112,981902380337037398),(1119,1008926177124515936),(1134,1819512527936544812),(1136,55531847458896),(1140,1400655222267109407),(1141,1540287703718486098),(1142,2892073),(1143,2892057),(1144,436900847075622920),(1145,210015110283326),(1146,43985162895368),(1147,1540282755446382614),(1148,114860497212369227316109380),(1149,4612194980717128228900),(1150,18790817797),(1151,3416421),(1152,423386198426435604),(1153,423386198426435592),(1154,1387155418836803634),(1155,1387155418501275701),(1156,3383639),(1157,2810185),(1158,3383607),(1159,2547993),(1160,279253417023684628),(1161,382840056878374934),(1162,138553499295951),(1163,3416445),(1164,563012082338471996),(1165,37783433354953239219109968),(1166,4612235516962065334364),(1167,4612235513113774637133),(1168,1080991469421314214),(1169,15384967400829514850324),(1170,153937466810388),(1171,1720442135448969278),(1172,2810137),(1173,391858249638526996),(1174,423386199231741969),(1175,1477237308465381417),(1176,1540282755446104086),(1177,1396149973036736534),(1178,1531274456680013844),(1179,3383679),(1180,3137917),(1181,563003286044000309),(1182,153937332322312),(1183,68725315903553),(1184,37783433377478385121067088),(1185,169328817643570),(1186,169330361245749),(1187,176478999003198),(1188,129669839200694831606317076),(1189,1482876),(1190,1157562001754161216),(1191,76472859994753809337565343),(1192,1612349146651205702),(1193,3800484193329906098198),(1194,1116981224716894238),(1195,2531613),(1196,209461327659056),(1197,9445854489604351598761),(1198,68725651284023),(1199,3137889),(1200,210562987049040),(1201,1544781406935744532),(1202,549490835948290108),(1203,3449141),(1204,3800484194429417340950),(1205,2548021),(1206,3416405),(1207,9150233641033048490004),(1208,3514721),(1209,3579091739246523301948),(1210,2629941),(1211,1724931989905834064),(1212,3449173),(1213,27808430166961558508437516),(1214,25692699239112873404039188),(1215,1121520016703086742),(1216,14094852763866106617878),(1217,101167351906367),(1218,3579082728199984545812),(1219,2150190453584585897409895756611588),(1220,210015110414398),(1221,7121262956101197553687),(1222,1720443783441031223),(1223,170978420703280),(1224,4612194981814492184624),(1225,1715931938080702534),(1226,762659319474357768217977749508),(1227,1585329197751697495),(1228,886464203846024866999950450725),(1229,960734561463297070718536450052),(1230,1387155418165714980),(1231,4612194984565821653040),(1232,16711122996),(1233,16980574292),(1234,2072660),(1235,1787965339640979460),(1236,262470492037476332793191841836),(1237,2072628),(1238,968375087236718727),(1239,22884302868),(1240,1135032458006888515),(1241,1720437186975481918),(1242,3416373),(1243,68725986828343),(1244,2793781),(1245,3984960646213924438036),(1246,3726683702385613021204),(1247,7010591510958125162646),(1248,495447640419844144),(1249,34155880939183128199897108),(1250,37782916814587379145154601),(1251,3514709),(1252,11363649248705133223956),(1253,3383655),(1254,210013231210558),(1255,210013029646387),(1256,77380587521269540660576461),(1257,1531270607113969684),(1258,4612194981816908103728),(1259,33551491928950896100589612),(1260,202326246514768),(1261,3121461),(1262,563017030140600370),(1263,68725986730034),(1264,68725986746421),(1265,3121509),(1266,1391681012522254396),(1267,37783433282875301464145940),(1268,175926223011895),(1269,292766964819337236),(1270,8560068465856640852101),(1271,414377900465373204),(1272,1445688469291941908),(1273,208915598639164),(1274,2810165),(1275,455617246613751504877038084156),(1276,14020088513050473963580),(1277,2398355985748044693540),(1278,563000535318773820),(1279,2793769),(1280,2531625),(1281,2398346971950914764808),(1282,883919717005766987618804211753),(1283,3579082729299831734292),(1284,1387154318989631508),(1285,3137879),(1286,767592950577297070781524009010),(1287,175926222913567),(1288,3449161),(1289,3579091739247529984008),(1290,436900846270726152),(1291,3449143),(1292,1400688211173105726),(1293,231452566929416),(1294,436900846740611092),(1295,3800443658184346230804),(1296,3449129),(1297,34156139261147556669079588),(1298,37783433354953239219011661),(1299,4612235510914550038588),(1300,4612235510914415722556),(1301,1387141674270367780),(1302,2793801),(1303,19931512840),(1304,13209264929289064030255),(1305,1396149973036736550),(1306,4612100396326377119764),(1307,549492487162134590),(1308,1603340847750471748),(1309,3514711),(1310,270245117116448776),(1311,10920927384338698674214),(1312,153934379532305),(1313,292768063860949012),(1314,6896281739058667973788143892611076),(1315,1396151622304178214),(1316,1531277205324841013),(1317,13134568224770857803817),(1318,193521630584926),(1319,4612194980717128286268),(1320,1026926273861558336),(1321,1878069770868924493),(1322,3468280653922062213140),(1323,563000536660975669),(1324,563017030140936245),(1325,2398355985748044693524),(1326,193521630584924),(1327,209464549187676),(1328,9445818464106941382829),(1329,633901471333153050184327495884),(1330,4612235516959917588540),(1331,4612235516959917572144),(1332,4612235516959917514800),(1333,14020088513050473668653),(1334,193522435891294),(1335,3514697),(1336,68725987065909),(1337,1116979577395879989),(1338,4612194962023282827317),(1339,180325276237865),(1340,563017030140616757),(1341,186923755470933),(1342,18791718920),(1343,1531279404817883218),(1344,563017030879060050),(1345,136901278072884),(1346,3121493),(1347,114860497212360430753120276),(1348,1117016417277452433),(1349,1787965337157812228),(1350,1711436586065559605),(1351,27917451272),(1352,1531274456545517588),(1353,563003286044246078),(1354,27917623316),(1355,9445854489054595711145),(1356,945823066384058867567972327468),(1357,1265559329550417942),(1358,180324605132841),(1359,1026919676791791668),(1360,1396151622304055327),(1361,636376444237482486235549663284),(1362,123314603042287727034376258),(1363,18791718932),(1364,1026920776303419446),(1365,114861087508179586625601596),(1366,869298644079460514),(1367,819754093932625941),(1368,436899746759098436),(1369,810727104274112564),(1370,10920927384338228887560),(1371,1477242806694625321),(1372,4612172457769041362992),(1373,1711436584052219964),(1374,15385147558010427047996),(1375,4169459609949858037808),(1376,307042983687519092713074475057),(1377,487301963791058876397327453678848872620036),(1378,436895898468384788),(1379,2531609),(1380,2924873),(1381,12138340443856163864596),(1382,391859901523484692),(1383,1134993975838253151),(1384,828762948294140054),(1385,46732935602207),(1386,180871139328008),(1387,508960088904769556),(1388,1481731012152557588),(1389,11275468809),(1390,436899746758688776),(1391,193520556818517),(1392,26297162157928486757777430),(1393,279253416017051656),(1394,2150098845719558045365482201071620),(1395,9187442420738211446838),(1396,574474000446768720772995268740),(1397,382841706145816607),(1398,1135044003617218629),(1399,186923486978116),(1400,1950105371452784676),(1401,100066162040855),(1402,18790916104),(1403,454892702778335252),(1404,141304224686144),(1405,21542125576),(1406,18790817814),(1407,14020088513050473963612),(1408,14020088513050473570349),(1409,153935184723973),(1410,4612194980716792684626),(1411,4612235516962065334352),(1412,563009333559541840),(1413,4501514520122959978537),(1414,26296424243129542303432724),(1415,2398355982998929981462),(1416,20871036948),(1417,633898146196754211053176610961),(1418,262470492037476332792856092678),(1419,175930249584688),(1420,1860034479222153238),(1421,77378373727310567179542673),(1422,1603340847750209572),(1423,1396149973036711967),(1424,1612349146651181143),(1425,37783433282890147018801172),(1426,563017029469773877),(1427,162730942472230),(1428,124832954533482311876878389),(1429,15237506057473788264470),(1430,1585335794821480533),(1431,186925366042709),(1432,574473698252265855907775185030),(1433,562996688168910868),(1434,1720442135448969310),(1435,56630687752233),(1436,1720545485649223727),(1437,3137895),(1438,75264487753128169222553766),(1439,1612349146651205719),(1440,1607853794636169276),(1441,1013428677844263110),(1442,1013430327178879174),(1443,972895730301067411),(1444,100616455241791),(1445,1932092072589074452),(1446,68725181661244),(1447,68725315903541),(1448,109413756493959),(1449,102767107247278954608328724),(1450,4612194981816908087334),(1451,9298167887641705095221),(1452,153937332396051),(1453,3984951637364395507720),(1454,23958028296),(1455,1860043277261791270),(1456,3800443658184345960468),(1457,1612350795918647366),(1458,1657386792527913008),(1459,4612235516961259929653),(1460,20771479613850100410051053039454167060),(1461,14647975849154721423391),(1462,14094753691269427855407),(1463,633898145016036472503902929055),(1464,102767107193236858792738836),(1465,77380144799411771631329440),(1466,77379554463065167451390111),(1467,77380144799408473029337248),(1468,15238051027663786270742),(1469,3579082729299831341076),(1470,101167352037399),(1471,124828380101244950839803991),(1472,9445854494553160745144),(1473,9187564043226247266488),(1474,1441214007528095785),(1475,563003286044246076),(1476,76473450290564718738555040),(1477,67132261031769992436841700808414363654),(1478,127558851551271),(1479,563003285909766175),(1480,4612122915425703354421),(1481,1013431976379195542),(1482,1080990368634101844),(1483,1080981565830127687),(1484,37783433377477284535599152),(1485,228706606759998),(1486,1477242804748034056),(1487,4612194984565083340848),(1488,9445602261633180622909),(1489,77380144655275140729553056),(1490,1040432681274491015),(1491,1135032458745126981),(1492,1612349146651090982),(1493,1711436586065502268),(1494,131403989049519),(1495,1612349146651205670),(1496,828762946816958503),(1497,101167352037439),(1498,1612345298226176038),(1499,68725315903548),(1500,633893309312739995191319216287),(1501,4169428086951623770150),(1502,1531292598487629877),(1503,1720443782971269151),(1504,1117016417612955807),(1505,53332421550142),(1506,869295895434485910),(1507,981897982156111924),(1508,170428463505427),(1509,968380035106267295),(1510,9150553440594841485342),(1511,153935319130120),(1512,193520556793941),(1513,53332622876734),(1514,414377899123466271),(1515,1585335794821406800),(1516,162730942472228),(1517,8376890211578125284721349147803652),(1518,6308945927),(1519,277330607695589446404865884176),(1520,1477236208819634217),(1521,153937466695687),(1522,1585329197751640141),(1523,851249055560073247),(1524,1261129955884449833),(1525,1711436585461653564),(1526,193520556703775),(1527,208915598762076),(1528,1400679964164792358),(1529,22012256297),(1530,1396146124343336982),(1531,436900846270488596),(1532,14020966716625669070893),(1533,563012082002829357),(1534,1711436584052072507),(1535,886453927976544622506294968343),(1536,1540287703248683030),(1537,153937332477957),(1538,1603340847884836932),(1539,1396146124611772457),(1540,11807177315686231318581),(1541,810740847498403892),(1542,1248986027790995083648819602054934626006540296),(1543,1720568579890094159),(1544,175930249584699),(1545,1477234009393643528),(1546,1441220604597854239),(1547,1040435979809579158),(1548,193520556802079),(1549,123314344747334449559617602),(1550,235851083079700),(1551,216195324518236168),(1552,8191322747112812363911),(1553,1441187618108071967),(1554,195720251220053),(1555,210014103388219),(1556,14905446628855839596585),(1557,436900846270709768),(1558,68725651284027),(1559,252559717282696764445979361284),(1560,136353669718109),(1561,563017030140936257),(1562,13208332681418425835527),(1563,1531292599561445461),(1564,292768064666255380),(1565,1117010917370028062),(1566,29058318344),(1567,235851754471504),(1568,43985028694024),(1569,14942340134597927993410),(1570,14610298741271156064322),(1571,995342251456626696),(1572,180326685523973),(1573,227057339318334),(1574,3800452653286959759407),(1575,170975534678024),(1576,216195324652470280),(1577,231448674205704),(1578,508960090515382292),(1579,1135007169977245719),(1580,2398355985748178911254),(1581,1711436585126035547),(1582,1603343596529541197),(1583,3579091739247865643028),(1584,549499634189058140),(1585,194072191680574),(1586,963857187447693335),(1587,18790662151),(1588,1603350193599430733),(1589,122060287959111),(1590,123616834497173789994262572),(1591,421967749342159459622661963987299036446724),(1592,1612345298024800335),(1593,126451421151299),(1594,855785096552505513),(1595,1531279404817883141),(1596,14020088513050138124341),(1597,828762947890700311),(1598,4612194984565821636688),(1599,37783101282035264207224885),(1600,7707625167042179892444456842395668),(1601,3800466180030908203016),(1602,1040432130981879958),(1603,58337718276893112024162344),(1604,9187518997881305768087),(1605,1612350795918622799),(1606,1121527164670107745),(1607,1040435979876753577),(1608,1121527164602982497),(1609,1720437186371412047),(1610,6936846556150277352341345514569732),(1611,292766964349476884),(1612,33249260510085932839911446),(1613,128463605808585524549951529),(1614,508942496047636500),(1615,180327490813969),(1616,9187564039927108141225),(1617,4612172461618674417717),(1618,186925366157397),(1619,1603340847884836900),(1620,563003285842878486),(1621,1540278906820018231),(1622,1387141674270367764),(1623,1396151622304178198),(1624,391842307055452179),(1625,270245118055989268),(1626,53332018757673),(1627,233650919079944),(1628,29058318356),(1629,292763116058779668),(1630,6247675436386458554056759809785897),(1631,53332018757654),(1632,68725181521975),(1633,18790916118),(1634,1715940185089040446),(1635,14094969864054763257903),(1636,1535760461839351828),(1637,3579051193655737417783),(1638,76473450434700800018350225),(1639,208915598639169),(1640,14315015698960621871108),(1641,68009715161149554038136982),(1642,1603336997177827369),(1643,262470492037476332790507159556),(1644,77379554490087314904318097),(1645,15385071001762416369684),(1646,118761685901462),(1647,1121518367436087446),(1648,3394471154680613519380),(1649,1396149973036736543),(1650,114852565098909482709688373),(1651,197367035363369),(1652,170427993727007),(1653,18790662161),(1654,122060287959175),(1655,11363757346092111814709),(1656,14093875475599671697463),(1657,1139534415481462938),(1658,1387155418836820021),(1659,1387141674538803220),(1660,1396163717603188789),(1661,68725181661249),(1662,8389304373),(1663,495449291633590334),(1664,14020088505352482988085),(1665,1008928926910234782),(1666,1040432681274646678),(1667,188022595969055),(1668,1441220604597878837),(1669,11363433067675876753413),(1670,292768064666509362),(1671,262470492037476332793527459884),(1672,563009333559541845),(1673,76170628652454438862200956),(1674,563010433071169621),(1675,1860038328989499447),(1676,77379554490089513927573649),(1677,175926223028277),(1678,68725987065921),(1679,1603336999258464292),(1680,7139715223469075539847342918746156),(1681,9445602261634255159357),(1682,8560118009301034106889),(1683,1540284404713701431),(1684,549495783079452719),(1685,1720443784515035223),(1686,12544348973408069525524),(1687,169328347856932),(1688,180329101525060),(1689,14020088513049064382509),(1690,210014103625815),(1691,115465624150921100168511526),(1692,262472003526792244406432153644),(1693,1387155418501308469),(1694,153937466613768),(1695,193520556818509),(1696,2150175605558518084890695901233196),(1697,484580037223544979833145699940831188074540),(1698,999917878961954963),(1699,252559716987521837668862312452),(1700,77380587593332633129058480),(1701,11363649242107862130708),(1702,8560118009301034123397),(1703,51177306242105847302383458256748167174),(1704,15089945617330784911409),(1705,75262384554053699334561942),(1706,1396163717401862197),(1707,4612194980716322660393),(1708,1071983718196240553),(1709,10920927384338698674184),(1710,11437445230550093045801),(1711,519971729532320152977977012202963535847468),(1712,18790645777),(1713,153937332576273),(1714,1720443784716410942),(1715,1860055373164896318),(1716,1261054628464869384),(1717,2072663),(1718,20871290902),(1719,3800484172986658979881),(1720,104465954168871),(1721,77379554481080115716956305),(1722,162738928484393),(1723,1337602078234935316),(1724,2150170653798360943369593620054020),(1725,9187491977934352736390),(1726,15089914069593136472110),(1727,1860043277261791294),(1728,2150190453584401461496005454520324),(1729,563003285440045109),(1730,262472608284849956897687650308),(1731,20771337592410081520240230993746149422),(1732,77379554490089513994674321),(1733,47833453682696),(1734,999917328065290399),(1735,1878047778421571637),(1736,1860043276791988246),(1737,1121476580557750356),(1738,1860047126156468231),(1739,563012082606710825),(1740,4612194984565821677660),(1741,4612194981816908390492),(1742,8539926918379562255679575762018345),(1743,1612350795918647383),(1744,13245325257006199382081),(1745,3984951637365066612804),(1746,62129185759317),(1747,292766964349304840),(1748,14130629346659406372886),(1749,563001636306821175),(1750,37783433354955438108090450),(1751,11363649245956354228265),(1752,1531279404348096532),(1753,262463237744594295481530769412),(1754,153935319040019),(1755,1612380483202375781),(1756,1387177408666705956),(1757,1720442134777831503),(1758,153935184994309),(1759,1878056575655444533),(1760,188023401308247),(1761,51682885140499),(1762,2150098845719447346883892655210500),(1763,10920927390935567114248),(1764,1585447395251560456),(1765,210014103412795),(1766,51177428023221085793878941840464576518),(1767,180325276221481),(1768,2535563670948496279326199803920428),(1769,1585329197751713884),(1770,17613609726801645310645872814238875652),(1771,1010265462141191375150966882370),(1772,1842020080779714564),(1773,14647012054641986838534),(1774,1711436585125765173),(1775,1720443784716410974),(1776,62267022343057686991650950),(1777,1657386792661942317),(1778,77378373722804219242872991),(1779,549710364806400449689779617926),(1780,1585320400853270605),(1781,180326282944580),(1782,6247244621162532862840330308976646),(1783,77380144857966263972266129),(1784,1612356293946564646),(1785,17614096554156082120668583234478899241),(1786,1612345298024652847),(1787,1261055727171174407),(1788,348491185451018102745894496329701396758673),(1789,1531279404482338836),(1790,14020088513049668362285),(1791,732949363068065805943653335046),(1792,2150158270771006118245676999884844),(1793,1720442135247331383),(1794,68009715161141307633746065),(1795,6936846556150277352343544537473028),(1796,11363649248705133256724),(1797,1531277205459083317),(1798,14905446623357811671084),(1799,104465954168995),(1800,1044962120432017543),(1801,869295895434592406),(1802,227056332455986),(1803,49183504813245866964854251157456994308),(1804,11363487112520941248532),(1805,11806744970120930009148),(1806,119688268305299409180672066),(1807,15089733919010300411908),(1808,13577312604387119996969),(1809,586853704731351957705168593062),(1810,981897982156128310),(1811,14905446628856040955950),(1812,77380144655275139924230303),(1813,29058572310),(1814,292768064196493332),(1815,981897982156013608),(1816,1819512527668027438),(1817,1008905279020638229),(1818,1603338098971279396),(1819,1026919677798555669),(1820,3468280652822080643092),(1821,7121262956101197283358),(1822,68725315903510),(1823,126035128804232467466305562),(1824,869299743725289634),(1825,14906410425567597305916),(1826,1842018981268070406),(1827,1720442135448633391),(1828,1819512527936528430),(1829,8302039248048468779060),(1830,76473450434700800018735264),(1831,787356161483545473121201274903),(1832,1328715826131517446),(1833,68628616100021671072724894395131936772),(1834,136901277941812),(1835,1477231810236170308),(1836,14610298722576773791788),(1837,1612389283255345259),(1838,76473450434700800018342033),(1839,228703116754952),(1840,131957435982015),(1841,37783433377473436244942930),(1842,562997787881906229),(1843,2535563671855448907461402672087084),(1844,446468079719961639672241948649216935002116),(1845,20771398479259925756917312190813782062),(1846,153933104447495),(1847,153937466523655),(1848,187475121938485),(1849,3210116310531943358517),(1850,27649032200),(1851,14906410421716555104297),(1852,5192893616968946864287941949579440),(1853,252559716987521837668862337028),(1854,18135842865286575351300104),(1855,3468379732013882720276),(1856,47832782774303),(1857,1540285504695230534),(1858,76169041809057555683909654),(1859,77380144799410672119685280),(1860,16644177929),(1861,42540184500298836850347336461907017781),(1862,1265558228562272309),(1863,123314344702294604793872450),(1864,57430765657729374349934679),(1865,31133566489221897969254408),(1866,35737684967432),(1867,153937466695711),(1868,13208332683068834242601),(1869,2150098842696874529921138170052612),(1870,454899300049428488),(1871,633898146602645627224366383278),(1872,77380144799408472492081311),(1873,1540287703248429078),(1874,9335137974922786513058),(1875,15053020599039849799746),(1876,23623114829),(1877,1000287590675154024491852832804),(1878,128452537753131901211975688),(1879,2072683),(1880,999917878962168015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696019,get4 s2696019 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696019 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18743d187631849 0x237c25385670ac2 0x3ad62f488c89d67 0x236c2f5889f1d66) (w 0x26f475a4eaf9d5e 0x159441d8821017e 0xb045e2456591b6 0x17ac2b2889e978b)) (q (w 0x1dbc72d456591b6 0xad418886310f62 0xb0c2b185670566 0x179c46f456381e6) (w 0x133c2f5889f1a22 0x15842b285630fbe 0x2824223456391b6 0x1f7e05f81008acb))) (q (q (w 0x12f272dc56f1a21 0xc4449d44bd8582 0x1324538493b8992 0x3ade17a80b29d67) (w 0x37523f6c7ed1071 0x19144724dd58316 0xf6403e4eb9918a 0x31c41f38e8287b3)) (q (w 0x38a63258e289d07 0x119423384ed0745 0x2cfc0ba831e89db 0x1ce447f8771194e) (w 0x176c30684590e6a 0xe442b7861f0c1e 0xc7e3ce875f18d2 0x169422e8b510741)))) (q (q (q (w 0x183e29e8541056a 0x2ec6ea89a70545 0x149a75dc277015e 0x1b5c4d3876506fe) (w 0x1ae475d8d4b0206 0x301c3c6830105de 0x149e13b816f00d6 0x129c14789db0c49)) (q (w 0x9b2312c3030186 0xc2c5b78bb9060e 0x1a0c4e38948860f 0x30c6648bbc8617) (w 0x5b41be897c9293 0x29c16f8118977b 0x4f42324cc9827a 0x268c01c88b519e6))) (q (q (w 0x4f62f384ad0a22 0x14f20f4c1e90231 0x17242e1835d0556 0x46431483330b96) (w 0x33b40538cc901ee 0xf0c679888708ca 0x12b4288813d0a1a 0x17bc2c6842f02ae)) (q (w 0x332408c862903c6 0x14441df8465014e 0x33cc09e84ad0a1a 0x170e2f388b4827b) (w 0x4f64d28039027a 0x172631485ef040d 0x26fa2e5c9b91b61 0x268e1a987971992))))) (q (q (q (q (w 0x78c08c80a71bcd 0xc942f789ad0b1a 0x163615f89a30c52 0x30820f4c01503d1) (w 0x61401a83c501ea 0xb8404085ef06e2 0x7a41df811903c6 0x390460b81ea806b)) (q (w 0x233436e88248103 0x14f40c485ef134a 0xe2c2c3856b0abe 0x17bc0f083c30746) (w 0xe8c040830d0c52 0x3c053811708d2 0x7a42c68071006a 0xf0c0a981550012))) (q (q (w 0x33cc25685f3077e 0x138409e846b08de 0xc3431441858c86 0xe8c04081e98b0e) (w 0x3c053811708d2 0xf0c21a8071006a 0xd62f98009077e 0xa9c2af853d0745)) (q (w 0x4641b085ef001e 0x78c186826b0712 0x2041d1407183c2 0x3e1e1800f022e) (w 0x20608c82df0b91 0x11740388e41001e 0x212423783bf0786 0x144c1048035199a)))) (q (q (q (w 0x190c679813d08d6 0x202007c4e1095a 0x3c23480ed0552 0xefc01a8849199a) (w 0x144c09e846b19e6 0x190c10484e1095a 0x21412f87a0801f 0xd402582b6806b)) (q (w 0x45419c80f30296 0x190c679800f0786 0x4f4237880709c2 0x2102007c64309c2) (w 0x3c2f9846f030a 0x3e32184e1027a 0xd641880391065 0x170a025cd6b1169))) (q (q (w 0x19c3df400f801e 0x20606c892a80e3 0x22aa007cd6b001d 0x179c40341178bde) (w 0x2ad410b81c6830b 0x4720f1c16f00d6 0x3b415980a90666 0x23545b188e28153)) (q (w 0x41c33d89cb119a 0x4741058d24823b 0x18a42c583250ab2 0x14427284650a12) (w 0xafc2f385030716 0xd5c32180b90412 0xacc70982b506a6 0xafc32182091a0a)))))) (q (q (q (q (q (w 0xd74171822a80a3 0x5fc0178212823b 0x2e72017c46106e6 0x23343e288e306f6) (w 0x15407f86810e16 0x179c192820b0396 0x17bc05c82bf1092 0x13fc284802e82ff)) (q (w 0xd5c156817f0c52 0x46c104811d1c82 0x253c32182bf0152 0x14407a80cd001e) (w 0x1461bd8c04805f 0xbc1a98c750f2d 0x190c10485f30012 0x201c15f89a50882))) (q (q (w 0xe42e140098bce 0x26004802f934a 0x19a46a584891521 0x41c33e89b512da) (w 0x17bc4d588cd017e 0x269432180650bce 0x1c0a054c5e70f8a 0xfc1c28bbd019e)) (q (w 0x177c28c810307ca 0x1c1c1d883ad0bc2 0x19a41bd89bd0cfa 0x51403580bf0072) (w 0x190c28984e70fc6 0x2a240aa888f134a 0x212415c8841001e 0xbc2f388070152)))) (q (q (q (w 0x63426281c4801f 0x21dc14786bf1c62 0x111c2f185db0872 0x26d44b689370d5e) (w 0x19ec340837d06ee 0x2fc08388850cfa 0x122411383e300d6 0x212415c8841001e)) (q (w 0x223c4d28eaf0152 0x2441285e7100e 0x15b451c40098bce 0x25b447f86290892) (w 0xfdc00983a2801f 0x2a62728cd8807f 0x3da08dc4e10279 0x113208ec46709ce))) (q (q (w 0x1a1405e81070046 0x4f63a6896d0eae 0x280a0bbc1770a45 0x29120bfc24705f6) (w 0x31dc0808107006e 0x7162a3853a831b 0x267c3d78d9d0f61 0x15bc28c8ddf0b26)) (q (w 0x826186833483d7 0x26a2105c3010b29 0x17040e083cd03ee 0x7de25489a88383) (w 0x21da0e0c1c10496 0x113422380370046 0x361a109c101020e 0x8ae48b8abd17fa))))) (q (q (q (q (w 0x2c4a135c37308c1 0xe442542a782a2 0x15cc23f42a9909a 0x2ce17b80b2855b) (w 0x360216fc519063d 0x1d7c6e38daf0a4a 0xb8628c86a90da2 0x20c2171c5ed0405)) (q (w 0xc7e3bf830d8bda 0x4ea192c2c10561 0x228428c82e1140a 0x240c0698a150822) (w 0x3a4c264839100d6 0x27dc161881700d6 0x132444f887505ee 0xb0449d8e908277))) (q (q (w 0x229c418813b10c2 0x132444d85e70bda 0x1edc06c8c3c8277 0xc4419c88f30faa) (w 0x31a44d443538992 0x177c21e822505a6 0x18cc1c68daf0416 0x116c49884571302)) (q (w 0x26d447f8909126e 0x33455a86ab0d52 0xd4c15882b30312 0x132444f88750582) (w 0x229c30585ed1062 0x2702169c06b0bce 0x1afc2c88eab11ba 0x152c2468409191a)))) (q (q (q (w 0x247c4518a27181a 0x218418f82f702fe 0x205c035816f05a6 0x229c41882030c16) (w 0x227c43a85e70bda 0x4ec44e84c908a2 0x3a74418413b9136 0xc0c6bb8ab485a7)) (q (w 0x2e0c3078189016e 0xb046cb88a30a96 0x20c40b782d310c2 0x1ac2f385ed114e) (w 0xb4e44d813b1132 0x29dc65385910e2d 0x1c2c3b28b3f038e 0x1b4436b89cb0d5e))) (q (q (w 0x2dc18188a3052a 0xe44035816f1b2e 0xb4c44e889b061a 0x226401788a70c92) (w 0xee218fc4510276 0xde432f859d1b82 0x32429286ed167e 0x1aa447f89091396)) (q (w 0x2b921a9c5190d56 0x24246d783578dda 0x1da43af8d810cda 0x14645ad8ca706fe) (w 0x63c0ca816f0722 0xd5a1b8c06b1d26 0x23fc51d82e10a4a 0x2cfc3b687731396))))))) (q (q (q (q (q (q (w 0xdc42b685d30b22 0x8e412787bf085e 0x19141a98dc7038e 0x6540c7876b1146) (w 0x227c43a816f1d26 0x2184186851900d6 0x226c169889d063e 0x742169c13b1132)) (q (w 0x32640c48b950aae 0x22741c8851912d2 0x9cc038810485c3 0x367c6d0886080e3) (w 0xc3632288a30c92 0xb7c43082e504c9 0x2e546cf8b2b1b42 0xe443fb88751146))) (q (q (w 0x54c7144265913a 0xc7e4a28c0085bf 0x1dd43b9866d1476 0x3534134833c86a7) (w 0xd4c5da81890562 0xc3413282df10c2 0x22643fb85e7114e 0x197a132c89d0586)) (q (w 0x300462e83b918ce 0x19ec3af8a3b0dda 0xe5c595877309a2 0x228c5ca8d9f1932) (w 0x6c07c82650aae 0x334228889f10ea 0x3e644e83910a32 0x2e54134855703a5)))) (q (q (q (w 0x136c1708c99030e 0x69c07780450faa 0x14641c880f90e3e 0xb0c09d889b113a) (w 0x17b441882d3102e 0x205c22882e3019a 0x16432f404585a6 0x31741dc810500c2)) (q (w 0x1d7c51d86ed1802 0x2cac3b984d10cf6 0x2e546cf8c99072e 0x146444f88751146) (w 0x1f52077c89d0722 0x25a438f84db04ca 0x155c15a8189034e 0x3e644e82c301de))) (q (q (w 0x27cc47984d701e1 0x1ecc32f818798f2 0x1db43b8801b122e 0x6240d38bb50e3e) (w 0xad430582f70622 0xb7c45388610566 0x6e16188750bce 0x90432f84d70ae1)) (q (w 0x29bc3c287b31892 0x367c3b989cb0ee2 0x1f5400d88a3172a 0x3e406980dd01b2) (w 0x1140cf889d0722 0x226444d889f10ea 0x20c416988170276 0xbdc0c3401b8bda))))) (q (q (q (q (w 0x1ecc2f388a70c16 0x2ed43b68771122e 0xad443083110312 0x21d40748bc50566) (w 0x388c2e740458586 0x1644038c67b00e2 0x2dfc32285570312 0x136c07789691932)) (q (w 0xe4402287d501b2 0x226444d852b0a32 0xb4c40b82c30276 0x11600d85ed1062) (w 0x312207cc45105c5 0x37640c3c77314de 0x21d445180ef1b3e 0x2ffa077c89d0722))) (q (q (w 0xe4428c8dd9030e 0xb7c3ea41878d4e 0xd4c51d88610b46 0x1c20d3c8990ee6) (w 0x3a43ea84db16fe 0x2cfc0c48591056a 0x155c0c381a7176a 0x227402280ef0c8a)) (q (w 0x17b4418801b01f2 0x226416988170586 0x226c14c88750276 0x1162378ca08037) (w 0xc7a038c2771619 0x19f433d89b51212 0x2032074c0b70202 0x3be4188a9f1b9e)))) (q (q (q (w 0x3e64de85df1b61 0x333a09dc5471679 0xf4c72b41878912 0x99638984de834f) (w 0x147c22784890c45 0xe3c1d542d386ea 0xbd46c742df98e2 0xc361f589a885c3)) (q (w 0x31aa18fc43b088d 0xfdc1d14353897e 0x359463d8b2a86af 0x39a1b8c9370b26) (w 0x310c46e43858082 0xeae6b386ee872f 0x541dfc5eb1121 0x309a1e9c0110016))) (q (q (w 0x2fc07c43eb864e 0x1fdc470871a81f3 0x106c00880150016 0xcb441743d387a6) (w 0xddc2ba88f8889f 0x2c00a889088bb 0xf4e1e985e90022 0x58226fc48d18b5)) (q (w 0x5e44da88ff163a 0x140e1288c1e89ff 0x14263688c9b0dad 0xa8228fc2771a5d) (w 0x27d4655456b931e 0x17b44e280188ae3 0x15bc2f587f706f6 0x1c6c2b9c5e71016)))))) (q (q (q (q (q (w 0x162e008800b002a 0xffc05f89bb0e85 0x5942288437014a 0x54008800b1002) (w 0x1d0c28c8c7e87ff 0x18242f6854f0032 0x15bc1ff873f08de 0x1fdc1bd85e71016)) (q (w 0xf4c3fd86490bd6 0x1f9c00a80110016 0x2c00a871b0b16 0x1b6c07c43d38022) (w 0xc0c51543ff82de 0x1fcc293458b82de 0x1b6448686831002 0x17c4405858b0da2))) (q (q (w 0xb043a083ff0e3e 0xb1c00c82cb0e02 0x54005871b07a6 0xffc6c943d38022) (w 0x149e0a98b7487ff 0x24821e9c5e907a5 0x162e0f281650b62 0x4400580150ae5)) (q (w 0x16361ee85108ae7 0x162c2a785730e01 0x5940f2813b0e36 0x4400580150b62) (w 0x182c15d85bc8277 0x309a0b2c56f0b26 0x383c0cd89370622 0x934020879d0586)))) (q (q (q (w 0x25444fc8741042e 0x182c04f8b5502ca 0x20043f98da10b26 0x1f9c17b813b0e86) (w 0x541e987210efe 0x17b400c80110016 0x4400580151016 0x4ec2f487fc8277)) (q (w 0x12ac288413b8bce 0x2faa15dc4e103cb 0x9541a743d3922e 0x162e1978b1e8ae7) (w 0x54005813b1121 0x11bc230413b8022 0x6242a1874288c3 0x9dc17b8c588b2b))) (q (q (w 0x1c6c5f087008b47 0x164464681c50a9e 0x28441d986350e86 0x13ec3a5874f126e) (w 0x9ac236871f0836 0xf1427884cf09de 0xc8c09d83c106e6 0x35d42a141c58f92)) (q (w 0x1bcc3a185911442 0x9441a689911382 0x2ba22e1c13b06e6 0xe9429045c98a9e) (w 0x1c6c67280188be7 0x1ebc48b85e90bda 0x1c042e487430766 0x179c391860b0b86))))) (q (q (q (q (w 0x71445f8461097e 0xdcc1e287c90646 0x71609d83bd0782 0x1d0c4d98bb10f59) (w 0x24dc09d82c30b92 0x41405883848b87 0x1ac62a8ab7164e 0x170c38082511806)) (q (w 0x1d3c34286b31422 0x106c27d87570e96 0x12fc23688bf0e3e 0x3cc234846712fe) (w 0xd9c14c81c5025e 0xef41e08373078a 0x16520e2c4510276 0x27043d589b30b22))) (q (q (w 0x1bbc49b813b06e6 0x2fa21c2c31d069a 0x1bcc32c8385097e 0x4ec1b98251069a) (w 0x16560e28741063a 0xa9408280b51cf5 0x24dc32c89271c8e 0x1bcc2ee827f121a)) (q (w 0xc741a6856b0dde 0xa8402c8e9a8ad7 0x285c08280b51792 0x1d3c14245c38cb2) (w 0x93412185c30de6 0x33426184cd0ad6 0x12fc2308469117e 0xdcc1e28367078e)))) (q (q (q (w 0xc7409d83bd0782 0xa162ca81c50e82 0x16443a1854f0a75 0x4ec1b986351366) (w 0x170e06685c28ad7 0x119c2378a4d117d 0x1ec43da89710b86 0xe1412682430ad6)) (q (w 0xc742ca8701050a 0xd9c1e381c50e82 0xef41e08373078a 0x35620e2c8910276) (w 0x26cc31a87430b22 0x1172142c13b06e6 0x2e410943858946 0x2c405e865c878f))) (q (q (w 0x151e2a3889088bb 0x150429d82310711 0x139c230855e8463 0x1d041ff87008b2b) (w 0x4ac00c889107ff 0xcbc3e48595117e 0x6b40d287410e02 0x1c6c22883bd078a)) (q (w 0xdcc1e082310a8e 0x22420d6c5b10276 0xf0411881b10a9e 0x6b42d8813b06e6) (w 0x8fc02b8dda835b 0x28fc0e1827b04f2 0x157a02bc16f1a96 0xdcc1e082310a8e)))))))) (q (q (q (q (q (q (q (w 0x6b40d485b10276 0x8fe2f680188363 0x16562f5871f017e 0x1ac55a89ff01f1) (w 0x1b6e2f387228b87 0x2ad43558cdb0ade 0x1ac2ca85ed0032 0x6b40d487010362)) (q (w 0x8c42a3871b0312 0x16c409d83730782 0x714192886c835b 0x6b418883bd078a) (w 0x151c2af813b0782 0x4ec1b983c10462 0x172444841ad8b62 0xffa0d6c13b035a))) (q (q (w 0x1c6c0d688910a9e 0xf041b982310a8e 0x22420d6c5b10276 0x6b40d8c0190bda) (w 0x8c624c8d9a835b 0x17a4391871f0e36 0xf143ae85e70bd6 0x1d0c09d83bd0782)) (q (w 0x1dbc6db4325835a 0x3dc3d882c10562 0x119c391871b1bbe 0x179c2f484bf09ce) (w 0x21b41b9846108de 0x1d0c2c98311038a 0xf0419288bf035a 0x224409d83c5077a)))) (q (q (q (w 0xc960358d68835b 0x1c046488be10e35 0x18d42b587430b22 0x1d3c49b8a111366) (w 0x1c7c20d84fb0e96 0x13bc267826b08da 0xf041e280f30f92 0xffe27881ad0276)) (q (w 0x12fc277cbd30e3d 0xffc233846908da 0xffe09d81ad06e6 0xa143d7896d1949) (w 0x1c7c38d8d570e02 0x1c8c25f85e90032 0x2423085ed0bd6 0x21b41b983ff117e))) (q (q (w 0xef41e283c1038a 0x4720e2c1ad0276 0x4ec1b9846108de 0x23cc36d411d838a) (w 0x1b9c499823e850b 0x119c06682850f6e 0x7143a081ad06e6 0x11b427742858276)) (q (w 0x47445f81ad050a 0x4ec1e283bd0782 0x1c7c489823e823b 0x11a413580cd08da) (w 0x7143a0811d097e 0x22440d6813b06e6 0xdec2538b68823b 0x129c6d641ad8ade))))) (q (q (q (q (w 0x17b45a78018838b 0x47445880390e46 0x4ec1e283bd0782 0x106c3b0851a823b) (w 0x47608e8d92847f 0x157a135c5931641 0xa162a1853b0352 0x33b208ec11d1121)) (q (w 0x138467643ff89ca 0x192c2178d7289df 0x924315861e8a37 0x17642214305860a) (w 0x1952221c61d0bb6 0x15c44834547815e 0x28d4149455f886e 0xc0c4a442938e5e))) (q (q (w 0x2bc0b78cb08ad7 0x18402c8bda8ae3 0x71e51781c68b2b 0x27ea2e4c49d09f9) (w 0x102433245d985ee 0x14dc082462b898e 0x27e229bc0590332 0x19b43d2828d0bba)) (q (w 0x15bc65387690eca 0x96e035825a8c6b 0xf602c803d0209 0x1192332c39d1685) (w 0x12bc74346db89c2 0x2dc18182948dbb 0x1c0e1e582808e03 0x1c4e32285510c11)))) (q (q (q (w 0x1c5e21286450a19 0x1360e8804d1661 0x34320e8c5e70289 0xbf418e872f84ee) (w 0x26a46148c228ed7 0x122c20884090d7e 0x1d5c5fe8bf909fa 0x1a0c34289170dee)) (q (w 0x15f23d0c4990cfa 0x30dc306861d1a66 0x104420d84090e2a 0x245c4b687790932) (w 0x2fe418a834c8afb 0x15f427e87570df2 0x126448b8bfd1852 0x13f42458ea6862b))) (q (q (w 0x197432f83150e9a 0x2d646018afd01aa 0xc5624c87a116d6 0x122e3c98c430d75) (w 0x2f1a2bec4c9170d 0xfe624183f907ba 0x120e27d88ef15f9 0x242433c8b8d08b5)) (q (w 0x2e844ea467981be 0x331430f46bb82ca 0xd941b182e50622 0x182c2b786bb0472) (w 0x10b42138bc68d77 0x23611a808c8ef3 0x8d63d1876300a1 0xbf43d0c32313f9)))))) (q (q (q (q (q (w 0x14842ef8dac8f57 0x1fce57f87a30ec6 0x20e23fbc4a70bc9 0x20fa3fec54b0bca) (w 0x203430587fd1cc6 0xd421b80a51086 0xd6228883b1062 0x1dbe373876f0fe1)) (q (w 0x14ca3f8c0f30599 0x2f1a3fec51919ce 0x311a400c4250856 0x5445ba48438172) (w 0x11841ab85149093 0xffe23784e507fe 0x144428b84e10ef1 0x182c17e8a6690db))) (q (q (w 0x2a1453d48b184a2 0xbf405c84a71902 0x15bc2f58831153e 0x17a441589a1106e) (w 0x26842538e54917f 0x200442487ba91df 0x2c5c40686db049e 0x1be43e682c301e6)) (q (w 0x1ca43d483231052 0xbf447789f313fa 0x268441588bf107e 0x149c5e787cc9093) (w 0x22fe53e86db1002 0x20dc2f58a7b1061 0x22fc33e896d0bd2 0x1364165880d00d6)))) (q (q (q (w 0x1eea26cc8ef1092 0x101c20f851502aa 0x368c2ef81c49093 0x31ac4d08837153e) (w 0x20dc2b785eb1062 0x182c32485e91092 0x2a5a424c46f1342 0x210c43648bf8596)) (q (w 0x2a7c03487bb02aa 0x22fc4068e5500d6 0x19242f488370ade 0x2122034c46f1342) (w 0x2a0c4d081eb097e 0x20fa0f5c80d1072 0x7ae16581eb09b2 0x203454f88ef0901))) (q (q (w 0x129c63e4481808a 0x1aec0aa87bb083e 0x180c240883f0ade 0x17a441b86491072) (w 0x107e2f588311342 0x11bc20f81eb0c11 0x1fdc40641eb8c92 0x107e41b88311342)) (q (w 0x107c2f58c0b1061 0x20cc41c85eb0bd2 0x6241b841eb83d6 0x3cc5c943718a6a) (w 0x1734130822e883f 0x1d8c2f9895084c3 0x14643ce87a31396 0xc4455e8b9a8903))))) (q (q (q (q (w 0x182c1b2836305ca 0x17ce559887c86cb 0x5f23fbcc4b0e4d 0x13cc41b874b126e) (w 0x268430584991cb6 0x5f441b48438836 0x1d2c48b893715fe 0x182c4cb88498e9a)) (q (w 0x1841d8486d9342 0x325441b837f11f3 0x24dc0398a1102fa 0x20b43a5874f1212) (w 0x127420d860b1076 0x5f64d0886d091a 0x174a493c4cf1a29 0x10742b687bb04ea))) (q (q (w 0x133c5098d11080e 0x3232495c8310932 0x1284436493b8a96 0x2684305884890db) (w 0x24742ed8c5e9093 0x98613085d6923b 0x26824a4c8491ba5 0x2a7c65a494f8942)) (q (w 0x17ac41889818bd2 0x263e42082cb101a 0x357a4c8c57b1a1d 0x18842bd857905aa) (w 0x1b9c48b87b30c3a 0x182c3ba876d0ee2 0x1edc3b787b0933f 0x20bc6cc476f8c62)))) (q (q (q (w 0xc9c41684c3099a 0x2684305876f065a 0x20fc0c98949107e 0x1dbe42089a10942) (w 0x126461b8dbb133d 0x1dc4418896d0f66 0x20dc5d785eb0eda 0x1dbc32386090aa2)) (q (w 0x2684305883b105a 0x1dbe0c9898f1082 0x1db44cf896d186d 0x9fc2928138933f) (w 0x1e3c16d87650af6 0x10e4393872d1b5a 0x26440284139986e 0x1b9c3b282a518d2))) (q (q (w 0xb6e28c87310e5a 0x23fc529852510ed 0x29fc2f182a30dbe 0x119c066813905b6) (w 0x267c299838b072a 0x20b42f588310932 0x26840c9860b1076 0x39474741398a32)) (q (w 0x28ec2928c6911d6 0x2d7c4b487730ebe 0x4e441984c91d32 0x18242a888370a32) (w 0x1b042ce859f0c8e 0x20b429581930ede 0x263c42089a11076 0x148454f8e5481cb))))))) (q (q (q (q (q (q (w 0x1afc3c0839b0ade 0x2684634883b105a 0xb540e04139906e 0x1e1c3d28aff13f2) (w 0x23fc3b286e70d66 0x20ec41681390ed2 0x268441b856f0c16 0x92c51141398b32)) (q (w 0x289468741c182d6 0x395216dc60b0c5a 0xb6c14f86df0ec2 0x20ec41681390bc2) (w 0x106c0e0859b0b32 0x4e64d088370ade 0x4e424684c31235 0x268441b856f0c16))) (q (q (w 0x164449d883f0836 0x210407288390bd2 0x1e8c0de8a1a8273 0x1284305861d173e) (w 0x26842f488370ade 0x24ec41f841b0272 0x210407288390b22 0x4e40c485430716)) (q (w 0x4e607288390b22 0x15bc5518b81107d 0x6f62f488371342 0x25020e0c6471701) (w 0x20fc4a782db8836 0x20e409c81bd0382 0x2684305834101ca 0x1192072c98f1082)))) (q (q (q (w 0x133c3e6813981e6 0x3cc5e241bd897e 0x128442484f88737 0x210c41845439342) (w 0x6f420d85428edf 0x6f607288291082 0x150e41984c910d9 0x6f642089a1037a)) (q (w 0x1ac49385911255 0x1794419839b0f9a 0x20dc418849906f6 0x7042f488390bd6) (w 0x20a40de883f0c8e 0x263c42089a101ca 0x20c424c82da81cb 0x153c64685eb0b22))) (q (q (w 0x268441b856f0c16 0x2bfc2408940837b 0x39542b7860b0932 0x20dc0de88390d82) (w 0x39440688411342 0x6f642085e90b62 0x20fc32385570c11 0x263c072880d037a)) (q (w 0x17a442040e59082 0xb6e2f58840837b 0x20e42b682350885 0x9c4323893b0b9e) (w 0x8d64d084990aae 0x133c3e6814f0be5 0x8d42c883651a2a 0xb6c418849906f6))))) (q (q (q (q (w 0x20dc13882cb0c8e 0x6f642089a1037a 0x210211acda911e5 0x20c40de880d1302) (w 0x35943f641bd85b6 0x17021b2c9a10c16 0x11b42a1424b8496 0x20fc42089a101ca)) (q (w 0x18b44a045e5837a 0x1794418876f0932 0x20b4417860b0836 0x268419681bd107e) (w 0x25222f2c3271082 0x21044d0848d0986 0x20cc1c68d268be7 0x13cc24c883108da))) (q (q (w 0x1ec43da873712e2 0x166420684cd08fe 0x1792206c8411342 0x6f441f840d0be6) (w 0x37c11a440d81ca 0x268423688330992 0xd9457f8836846b 0x1c9c4e389370f4e)) (q (w 0xa722f2c9a10c16 0x15bc53f8aff0bbe 0x1ed214ec837153e 0x106c14e8365187e) (w 0x20c424c85e50c16 0x10344d080e5046a 0x8d642081bd107e 0x1dbc267839b0f99)))) (q (q (q (w 0x6f441f80e508da 0x150c42082351052 0x21040de883f1342 0x17342c8847e81cb) (w 0x15b4203883f126e 0xd414d8b050e4e 0x17a441b8a7f1b5a 0x20a4101880d00d6)) (q (w 0x19244d0860b0142 0x20d4220845103d6 0x129c21b884101ca 0x210472a88411342) (w 0x11bc26c81c0806b 0x39441a81eb0c92 0x1a441f40a19082 0x39441a81eb0142))) (q (q (w 0x182c0e240699082 0x20cc2f58831086e 0x17a441b856f00d2 0x28641f88411342) (w 0x1c2c1d684531279 0x29fc398872d0d0a 0x129c0358837086e 0x20cc01a8a9f1342)) (q (w 0x21042f5883100d2 0x37c2538880837b 0x9c46f288290172 0x268454f81bd101a) (w 0xd426d87cd02a6 0x17ac41880691066 0x20d442086490142 0xd642085e901ca)))))) (q (q (q (q (q (w 0x2a2a034c4030119 0x2e62046c06100b2 0x9542f488370ade 0x20043bc883f0f76) (w 0x20ac3058489080e 0x28642089a1006a 0x20c417e80b91645 0x182c24480a10956)) (q (w 0x21044d080351056 0x188465c87a88143 0x20c417e80b9019a 0x182c24484ab08ca) (w 0x3ac45e340e59342 0xfe4050883301ca 0xd4415884107ba 0x183a050c8350a0e))) (q (q (w 0x2eb411780e58352 0x164470188290586 0x182c2ab82730b9e 0x17a407741bd9342) (w 0x284430e856d037a 0x1d2c3a78917126e 0x13f421884330e9a 0xf74244840708da)) (q (w 0x268430583c309e2 0x210401a882b0142 0xc8c63184f881df 0x257441441bd899e) (w 0x6f60de87cd01e6 0x122420380ef08ca 0x28442089a107f2 0x61a077c0351056)))) (q (q (q (w 0x132427c874d122e 0x122420380ef1066 0x268401a882b0142 0x18541ee84b91082) (w 0x21044d080a109e2 0x53404b814681df 0x24545e38433090a 0x1f3426488f30622)) (q (w 0x1ac57e8d3d019a 0x13c430a83dd07f2 0x1d2c49b87570d0a 0x284203848909fa) (w 0x20da04bc8411342 0x17a441c84c916fe 0x2842ab85c5191a 0x3be42082c301de))) (q (q (w 0x10c41e185eb0965 0x1d2c04b880d01de 0xf74244840709fa 0x268405084f10c2a) (w 0x33c204bc8291082 0x101c24484c912ee 0x20ac42089a10142 0x337a04bc097006a)) (q (w 0x12dc4d08489037a 0x13c420380351056 0xfe44d086150142 0x25e04b88331082) (w 0x126c56f84cd0319 0x3be31786328143 0x536266840909e5 0x25e28a80970a21))))) (q (q (q (q (w 0x61e05e88770889 0xac20dec0ed0569 0x192c6f741c59c82 0x12fc50a41eb84ea) (w 0x80e23384650716 0x1b7211ac48912b9 0x13945e342558c96 0x27b403d429b89c2)) (q (w 0x123a1b2c1a90a9a 0x282452443dd988a 0x1d5c33680c307f3 0x2aaa201c74d12da) (w 0xe22206c8ff122e 0x2cec5b142338466 0xf5c35f43898766 0x187c31084d711ba))) (q (q (w 0x1ea469a847f0c62 0x182c368866d126e 0x10c605d85468767 0x225a1f2c3e51d05) (w 0x2dc419401b8036 0x11160798d048867 0x121606780d51515 0x14f2259c5df0e39)) (q (w 0x47439242338466 0xe7e1cf8e10823b 0x2e1209dc13b1005 0x3d45d244b795f6) (w 0x12e657d8a0e81eb 0x13e640b80391031 0x22d22a1c4370ad5 0x2c5a2a3c8a50072)))) (q (q (q (w 0xf3c4d445c5849e 0xd3c1a486270432 0x2a22e6cbf917fa 0x2f8c54540a982aa) (w 0x12346a045cf91fa 0x179669f84f709f6 0x2d1a2f9c43b1b61 0x189e4d680ed1bc2)) (q (w 0x26b468283a308cd 0x61e0c3844c8c5f 0x1b06479822508fd 0x12ae25584af0eb9) (w 0x107a0ffc1ff07b1 0xa0c05243d989ce 0x1c960a88e04883f 0xc1a04fca75013d))) (q (q (w 0xe3431543078c96 0xd9600583648c57 0x14da3a7c36d0f31 0x1ac2ca453781b6) (w 0xc661b683188b2b 0xee21b6cbef0b99 0x37c6ec819d1c2a 0x77463c80dd01a6)) (q (w 0x37641dc85610ace 0x776006811c833b 0x1e0c1dc84d101dd 0x11e431045678c26) (w 0x6ac40445cd8c1a 0x36c7224613977e 0x37a23b9c107020a 0x39146da47798822))))))))) (q (q (q (q (q (q (q (q (w 0x1dcc03080590cbe 0x1e0e18189428ee7 0x14260b785091455 0x1df618e877d1c05) (w 0x1636273858d16e9 0x87610e82250a69 0x8961d787030759 0x229a0f2c4e303c9)) (q (w 0x139c3f285eb15d6 0xc7417a872e875f 0x19c56a8c9e89c7 0xb8433e8cc28a6b) (w 0x14d43e3815510e6 0x138468942e1817e 0x22dc28888050a2e 0x36c422684370912))) (q (q (w 0x2fc29a87c7135e 0x258c600470385c2 0x1804381472f886e 0x17ec5d3855711ca) (w 0x17a446785eb114e 0x18bc62b45fb9342 0x18044bf8cdd0fca 0x17ee2fd80cd0c06)) (q (w 0x22da301cbc50fc9 0x237c2fd870380ba 0x26822fdc5eb114e 0x30e2f588a70186) (w 0x3b44868caf10b5 0x1bc08187230cf6 0x1c72076c05500da 0xa6413b804d02ce)))) (q (q (q (w 0x38b2026c5190a56 0x216c07987e50646 0x14d43e380ed009a 0x17ec27886091d72) (w 0x1cbc45b846f119e 0x17ac45385e9174e 0xebc443404d9342 0x17fc16183ff10b6)) (q (w 0x11bc29589a1009a 0x17a45d3872f116e 0x256a026c5eb114e 0x11bc0268873129a) (w 0x17ec278872f116e 0x17ac45385e9174e 0x11bc39788b6809b 0x17ac45385e9174e))) (q (q (w 0x13c41708eb881db 0xb862f588a71342 0xb2c1618e8510e5 0x13407682e10c12) (w 0x229c2f489a1174e 0x30c41385fb0bd6 0x1b7c17a8dbe809b 0x229c2f488cf195e)) (q (w 0x22fa076c9a10bd6 0x8ca170c873129a 0xb0c0d48c8f1942 0x199417080ed10b6) (w 0x3b62fd84f108de 0x242433c8a0d1955 0x9dc39887270dce 0x322421b885b1b62))))) (q (q (q (q (w 0x233c4d080ed116e 0x17ec2f588a70bd2 0x209c061804d11ae 0x216c161862e809b) (w 0x209c27882e1075e 0x13466e84651342 0x2eec75c40c388de 0xacc30481890622)) (q (w 0x3ae2076c2c3056a 0x21ca119c94d0712 0x8cc30482cb075e 0x30c46b80ed10b6) (w 0x25fc1c584bf0fca 0x13c4237846708ca 0x17ec2f488cf1342 0x172026c04d104e))) (q (q (w 0x209c2f588a711be 0x1f92026c04d116e 0x37c06b88b712fe 0x33441382c310b6) (w 0x341462b40c3809a 0x12fc3f2823311ae 0x11944bf86090716 0x334278846f08ce)) (q (w 0x17ec02680c30e06 0x17a42f588cf114e 0x39d2026c82711be 0x17ac45340c39a2e) (w 0x3004494832481db 0x2b644974233886e 0x178457842e1886e 0x5bc07c89bd0e62)))) (q (q (q (w 0x26841c4c0bf01f3 0x17a407688cf009a 0x33406c860281db 0xffe07688e6875f) (w 0x10dc12e89a111cd 0x9761ff88c50992 0x2d5a2fdc16d0cbd 0x228446b43ff87fe)) (q (w 0x10e421d81ba8bff 0x229a301c44d088e 0x339c4a8462f8936 0x23c22cec59d071e) (w 0x127c083466580d6 0x30b4415449f8202 0x15ec55c4703806a 0x17223c3c24705f6))) (q (q (w 0x131c26083b9154a 0xb6c41844c19bae 0x8441f08568898f 0xf8626486c08423) (w 0xe8e5e383a31689 0x22c22b4c9a11081 0x20aa2b4c5690ade 0x261a2b4c569006a)) (q (w 0x15ec3fe80b1017a 0x20ec54f82e116b6 0x1464035851d105a 0x2a741698bd88b93) (w 0x245c5088a210156 0x93c37886f3192e 0x54417e87bb0b8a 0x25c36e8e4a8157)))))) (q (q (q (q (q (w 0x1f3441884710156 0x1ac3ca8d8b0b92 0x15a441f88410c8a 0x25e29580351056) (w 0x63c4b68e67030d 0x15e42bd8707032a 0x1ac5ad8a9d0ffa 0x108c62040ab8a32)) (q (w 0x1f3425c824f1852 0xa6c27380cd0792 0x2ac1c5846108ce 0x11bc4188a9f0b3a) (w 0x20ec04b883305b6 0x13c4035851d105a 0xd441585691082 0x11bc26c8b82812f))) (q (q (w 0x30dc6f940ab8c8a 0x1acc4b68b271b8e 0x61e03587b70f5e 0x26a418586b11b8d) (w 0x34d42298e450642 0x61c23f85670c62 0x14ec2a085910312 0xe4c1c5860b00d6)) (q (w 0x20e42b4882d1076 0x15e42518dac830f 0x116405e819c832b 0x245c4848c3716e2) (w 0x2a74383870512da 0x147454f882d030e 0x61e3058437032a 0x135c54e890b08a9)))) (q (q (q (w 0x20cc21b8187071a 0x17ac4188a9f0156 0x20ac04b88390a96 0x20fc28e8841006a) (w 0xe3460940978ad2 0x6562648daa830f 0x676175827d18b1 0xd44158cfb1341)) (q (w 0x93e2f58831086e 0x18541e182db0975 0x191414d850d1342 0x9f6127883308de) (w 0x2f1c27780ab0745 0xa6e127883308de 0xf4364427d84fa 0x33ac05a8dfd17ea))) (q (q (w 0x6741a682a51792 0x1be43738685122e 0x1f343db87af01ae 0x16c425f84e7131a) (w 0x2684305824f1066 0x2d601a882b063a 0x20a405a82350a19 0x1142f482c3106e)) (q (w 0xd441589a1036e 0x1914127883308de 0x23cc0d58c14816b 0x139c3e68323012e) (w 0x26840558887097e 0x20dc23780351056 0xeec12788330bd2 0x25e05a880d04fa))))) (q (q (q (q (w 0x25c21584250535 0x2ae5428252812f 0x129c41b860b053a 0x268404b883f0bd2) (w 0x20aa04bc2db1062 0x20d44d08035136e 0x133c51b40b5812e 0x29743b0874c846b)) (q (w 0x8d61918234849f 0x9f622280f309d9 0x182c13e82350f99 0xd44158097106a) (w 0x1c4d082c311de 0x189a003c0b51052 0x645a38d4507fa 0x1e00382c3135a))) (q (q (w 0x1e00380b51051 0x2d672d8353047d 0x20ac04b8c331069 0x268430584bf006a) (w 0x2af41a18c50847f 0x20a46ea867d15c6 0x2f40588703020a 0x119444280cd01e6)) (q (w 0x23bc41b8a9f0f0e 0x20c418a87cd00d6 0x20ac41d823f05b6 0x25c41a882d006a) (w 0x17a4003880d1342 0x91c4ac8dfc800f 0x6ac1f040b185f6 0x15f441940bd8f26)))) (q (q (q (w 0xd441582fd000e 0x25c41a89a10942 0x8fe2648c32800f 0x20d4264817d1499) (w 0x6840df417d812e 0x127c05e8c11004e 0x600086a7032a 0x23400082e31019)) (q (w 0xee435f8715192a 0x25c421f84fb0812 0x1be434286b30e6e 0x1ec43da848d093a) (w 0x16446958c610f6e 0x5f441f854b191a 0x182c0ca84c91052 0x2684416883b1066))) (q (q (w 0xd44158097106a 0x24dc15640018a56 0x2cb441f874b0a96 0x20c404b88350ede) (w 0x1d343bc40279342 0x9a46a68018817b 0xb0c0d48d53037a 0x662a587eb01e6)) (q (w 0x1a1452987730771 0x20a470187b70f5e 0xd4415882d1076 0x122a0bec9a10c16) (w 0x27f43db82eb0df2 0x104462188dd0c62 0x20340358787112a 0x16440be839f0032))))))) (q (q (q (q (q (q (w 0xdec41f854b191a 0x20ac416883b049e 0x26843058831006a 0x133c3e684c3099a) (w 0x1c23688ef004e 0x45418097106a 0x1a0c37b82228003 0x20a40be87730436)) (q (w 0x6601a882b105a 0x2d442c7835714c1 0xcfc6c686010bfa 0x9e07982b3067a) (w 0x1dca05eca530179 0x64414822b0cfa 0x133426183b9004e 0x1f3405e8d1d097e))) (q (q (w 0x11cc1278235107e 0x1fac2208499153e 0x20d4003882d1076 0x20dc01a882b012e) (w 0x131c00089a10c16 0x2ac2000c0070c0a 0x2003c409071e 0xf3c30e40018bd2)) (q (w 0x116a00cc49d09e6 0x15dc125402781b2 0x11e02381b4806b 0x11a204bc0db1cd9) (w 0x442040bd819a 0x2f520becaad0003 0x1e410041a1894e 0x15ec0fe816b0492)))) (q (q (q (w 0x1144095407991fe 0x6d623582ba82d7 0x18ba0dfc4cb0905 0x18fc4e842018942) (w 0x13141f88e668457 0x24dc1a388f30c62 0x8d63d4879d0df2 0xfc44d48e470ef5)) (q (w 0x1dea124c8f30c62 0x23da125c9a90486 0x22ac12584d71c0e 0xd1c01588cd12fe) (w 0x1ec437c89230e6e 0x31e412487b70f5e 0x34ec14785e3046a 0x360c45c887f1192))) (q (q (w 0x1dea11aca570946 0xd1c63c83f10b6a 0x1bc43d488f30c62 0x1b444da866d126e) (w 0x92411a82948493 0x21fc4648a570946 0x29242ed8a28846b 0x13f43a6896d0606)) (q (w 0x2f143f042498932 0x22dc12e88a68497 0x9f60328bde84d3 0x306214dc499088d) (w 0x75214ec96d0e9a 0x2fc39542ad84de 0x301c16a827c8577 0x14240e1856103ea))))) (q (q (q (q (w 0xcac6b78029003e 0x3572014c19302de 0x2b1c57a401f803e 0x269c62241f58f06) (w 0xb4e2f5881684fb 0xc3a16ac2770a85 0x1c643c142db817e 0x26d43c142eb816e)) (q (w 0xc3e39d8ce885f7 0xc563c1896b19d1 0x352c24485e313dd 0x1f7c33e89b50cd2) (w 0xbec33e432b817e 0x1c0219fc27705f7 0x1b621a1c56d074e 0x9dc05b8783183a))) (q (q (w 0x65c51886668747 0x87e196821f0b3e 0xe9e18184a713c9 0x35e20d0c32f0341) (w 0x10e401183cb01b6 0x40427e81070876 0xf3e3708aef15be 0x50e0a384010285)) (q (w 0x20a3c2b90001 0x5bc34e42b9816e 0xff65d1800087c3 0xcdc13685891d3d) (w 0x9b61dd83331c82 0x219bc3031d01 0x1ba4198440199fa 0x24dc69541df83be)))) (q (q (q (w 0x128e2f6840088b3 0x1c9a25ccd830001 0x113222ccd2d08b2 0x10245fb44bb945a) (w 0x122e3c9848b1352 0x122c173c2e71a75 0x1d5c70c877917a2 0x1a0c34289b50dee)) (q (w 0x1ac05f81070cfa 0x1e4c7138e768917 0xa3c0578d4e898f 0x13b63058a6889b3) (w 0x13ce37c86851811 0x46a284c2ab08cd 0x1c022a1c63b08de 0x177463c4567936a))) (q (q (w 0x163e07688c48ad3 0x14f22cec9db18f1 0x153c15887911cc2 0x7522dac1a90586) (w 0x59c38382391a62 0xdec24c8761173e 0x11b4425841b11f6 0x2c1a164c2c90ade)) (q (w 0xb2442684c90836 0x21442b7854f0c16 0x215c427885b0bd2 0x296400042c98b6a) (w 0x132442d860b0592 0x1d4a2e2c5b5109e 0x212c55784990156 0x21442e2884d08da)))))) (q (q (q (q (q (w 0x216c42788570bd2 0x110a055c2c90b6a 0xbdc52742c9950a 0x13fc383887a8887) (w 0x13fe030837f0176 0x391a2e2cc4303ad 0x36c471388dd0bb6 0x26d44b68d8f1c12)) (q (w 0x310c37786f1126e 0x106c4c284970b8a 0x10ec32e449786f6 0x1be44b681d71b62) (w 0x1d5c3a6805900c2 0x106c24b84fb1856 0x2384425449786f6 0x106c6b5884d08da))) (q (q (w 0x17a4428884f0156 0x1482055c5b510ae 0x37ec39687651946 0x29412e8aaf0ade) (w 0xaa41bd8437083e 0x11c4237884b109a 0x17a442888550156 0x2132055c5b510ae)) (q (w 0x1e7449b8d2b016a 0x212c24c859104a6 0x19242f5884f191a 0x153c2f388bf10b6) (w 0x16d442b85e910a2 0x2d442d441f8156 0x215402e884d0bce 0x2ac42b85e910a2)))) (q (q (q (w 0x212a055c5b5109e 0x16d405580b58bd6 0x2abc55484488157 0x17267378dcc8b8b) (w 0x1d8c29085df0b89 0x2aa45f587a312f2 0x4425856f05ee 0x179c2f685eb009a)) (q (w 0x2ac2f48851036e 0x16d442b841f108a 0x16fc0208ab68157 0x1ac3558707156a) (w 0x2c2c4d4441f82de 0x3a290c15d0992 0x41c442867d0912 0x16d62f3885a801f))) (q (q (w 0xe242e2c5ed0001 0x2ac40788510bfb 0x1a0457a46018bd2 0x189e0958ead0002) (w 0x2aaa05ac6010169 0x1cb44e387650f4e 0x176c2ce828e8c03 0x36c22cec2f70bc6)) (q (w 0x18062b7837b0c02 0x29ea2b4c569051d 0xb262b784a70592 0x226a317c2430b91) (w 0x205a31dcd9719fa 0xc0c31d881d035a 0x17b400085eb0572 0x225a0d6c0ab0bd2))))) (q (q (q (q (w 0x18ee27c88ab0712 0x199e1c48c9d10cd 0x199c44d89c310c1 0x219c1c488608ccf) (w 0x3b234ec8110cd3 0x6b60d686a78bce 0x2364c6f11a35 0x208c46586e18712)) (q (w 0x26d43aa47039146 0x17ac381472b82de 0x129c44447038bda 0x17a40d687028e77) (w 0xe2445141ad8156 0x232c2f680010bd6 0x1c0e05588230bd2 0x25c427d8453096d))) (q (q (w 0x1bdc20d806b0512 0x1dfc17b8b851156 0x114c3a884fa896f 0x1ac1448ead038e) (w 0x233c45b816f0836 0x140a144c4b704a2 0x35ac34a806b0866 0x1482144c0010512)) (q (w 0x217c26f849d0c32 0xbbc180841f122e 0x35ac439878d0ade 0x2174573816f00d6) (w 0x14ac144886710d6 0x416087030156 0x107e2f480b5057a 0x1c1a229c1871cd1)))) (q (q (q (w 0x3f21e9c2f707a6 0x34c13d80af0cc6 0xbdc20d83d308a6 0x110c246856f09fe) (w 0x170463684c087a7 0x245c3c587571bba 0x114e33e86810d0a 0x3ec046862b0e29)) (q (w 0x18bc1a740fb815e 0x13043ab86f90cda 0x13fc17b81011bb2 0x26d470444b78ade) (w 0x3ec25b867d08a6 0x110c48c848d07a6 0x35ac41382f70ade 0x207440888190836))) (q (q (w 0x17a420f88211026 0x416087030156 0x205a07dc0b5057a 0xf4e409881d092e) (w 0xb0405585e90d39 0x107e05a82bd0002 0xae41e982f50ccd 0x1c0c05585e9083e)) (q (w 0x2d415e80010582 0xe2c56b43d39d5e 0x3adc3ed87f108ce 0x17a400082f51386) (w 0x11b415e87030156 0x2d416080fb07a6 0x2d415e8001016e 0x13ac5a48a54883f)))))))) (q (q (q (q (q (q (w 0x1fc466f8467097e 0xbd405b8eb70f96 0xaf400080ab083e 0xb0407d83d308da) (w 0x12fc62a441f816a 0x133c62a444399be 0x204405b844307e6 0x438180ab083e)) (q (w 0xb0407d83d3057a 0xd4c33740fb816a 0x1ac10180cd0906 0x93a1a9c41b057b) (w 0x209c169881d0932 0x1c0c05585e90bce 0x2ad44768bec849f 0x106c00082b50312))) (q (q (w 0x226c3ea85ed00d6 0x36941e9c39b08da 0x2d438180fb049e 0x38dc62a43f38bd2) (w 0xfcc3ed84cf0bda 0x17a4381839b07a6 0xf4e05a80fb049e 0xf4c20d806b0405)) (q (w 0x2101c24f0e06 0xf4e095806b1d3a 0xfce035862710c1 0x1c0a20fc12b0001) (w 0x107a1a9c24f06a6 0x93c2f484510712 0x4ac24580008887 0x17a4221887f10ce)))) (q (q (q (w 0x80c12784511d5e 0x110c1f9889a8887 0x17a4101835308da 0x80e12784510e06) (w 0x71e0358251038d 0x218415ec46d0579 0x106c066816f038e 0xd4c15e889a86a7)) (q (w 0x1c0c0b580010836 0x5ae12785e90406 0x31440b480410635 0x9440e38ad71486) (w 0x1ac1c488670fb6 0x14ac0b5841f017e 0x3342288eaf0e06 0x17a405a820301e6))) (q (q (w 0x133c241416b849e 0xc6e3ed81c78836 0x106c1c482bd114d 0x71c3ea42bd919e) (w 0x17ac31e831b0656 0xaf20e3c0f3019a 0x1c0c12781c71b2e 0x5ac2f680010bd2)) (q (w 0x3cc18d80b50406 0x17a41278203019a 0x6fa0b5c703016a 0x3acc46741bf81b2) (w 0x17a40b588ab1ad6 0x80e6cb8702838f 0x2adc0578041185d 0x40c0f18ab500c6))))) (q (q (q (q (w 0x1d9c34286b314de 0x1aa2031c06b0ed2 0x10c43508dff1ca6 0x1ac0b78ab70726) (w 0x78e05d806311be 0x2ec0f18e530e09 0x15a031c06311be 0x1a044da86af1ae2)) (q (w 0xce403181030cfa 0x21cc4d888df0fca 0x106c2958d6b037e 0x1042df406380d6) (w 0xa4402b8ab704f2 0x1a044da86af0e16 0x1ac0b781030cfa 0x18c75788790866))) (q (q (w 0x80c07d80b50a56 0xa0c0b58289038e 0x15e2f480ab0e06 0x18e6b583af10e5) (w 0x15c03185eb112d 0x71c1018389016a 0x1c0c141816b0512 0x206202bc5e90156)) (q (w 0x1b4c58440639ad6 0x18c413841b0ade 0x15c40e870302d6 0x15e2e280ab0bd2) (w 0x17b400083891171 0x17ac44c40639036 0x15c2f48063016b 0x226202bc0ab035a)))) (q (q (q (w 0x22e42f580638712 0xd9457440ab8bd2 0x1f643e0805301e6 0x1bc433e88091ac2) (w 0xa0c3fd8e331b7e 0x152c2f581bd1132 0x163c16182f70352 0x17a445c82e30bce)) (q (w 0x15c42780ab1036 0x219407281c080a7 0x2ac40d82c300a6 0x171442780570a96) (w 0xeec2128a6280a7 0x152c2f4853b1af6 0x2ae02b8b830c8a 0x11bc07dc4010035))) (q (q (w 0x17b42f585e91706 0xe24455416b80ae 0x24f43a387be835b 0x18843d486f90d0a) (w 0x55c03585110912 0x1f6a0abc66905ee 0x27f419187d50712 0x55c217850d0912)) (q (w 0x11bc079854108be 0x19a417b860b019a 0x19142f585ed0002 0x55e2f480570a96) (w 0x17a40ab85ad0035 0x17b4000860b0bd6 0x55e0b582c10556 0x55c42885fd1095)))))) (q (q (w 0x55e35385eb0bd2 0xb0c2f584a3102d 0x5ae0ab85e701da 0x206405f89af1bf5) (w 0x11bc171801b103a 0x17b4000816b1706 0x55c06685eb0bd2 0x16b4000415780ae)) (w 0x182c0ab884b0bda 0x55e2f585e701da 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(1,93702598165064096694992915),(2,1805979735667294212),(3,463924094107770948),(4,139103321989303),(6,119860593524869),(7,633901771608636008054615343112),(9,119860593524871),(11,119860593524883),(12,114860939934234693262360653),(13,9187505487084369928276),(15,3800484176835083935785),(19,1540282755446259743),(20,33853723433387551487336489),(22,128450877253388956818538501),(23,2072790),(25,51177427936563469212387987540404125700),(26,13577366650331427348521),(28,16979255381),(30,18790801415),(31,1035947775090065607),(34,9187564039927041032361),(35,1035927981531652233),(37,16980574422),(38,1135044010395533352),(40,1603340847884836949),(41,1121523315841433654),(43,136905305677878),(45,1477228511097069575),(46,92915846799445),(49,8265096163674661756969),(52,131402243891334),(56,3210012724991399206932),(57,227056735150159),(60,126035128835760960305438737),(61,6752283041383941660822),(64,47834258989076),(65,131957436039345),(70,218257487446025),(75,153935319040007),(79,4612194981814492127285),(80,871612556682229075378531115028),(82,761166616981053492),(84,77379554463065167384551569),(85,623997044213793303522360475702),(88,4612235513111626752041),(89,563003284097769503),(90,136904230830164),(94,122060220710935),(96,1387164214124494853),(97,3468379733113528565768),(99,4612122915425703084052),(100,13134545706772720951337),(101,1824111785142272006),(112,1396163717401862163),(113,5838921759),(114,72846340961482432291725481),(115,212945636025492529259076435972),(116,463918594737479702),(118,138555177050236),(119,115465919339359775612452942),(120,15053034108739421585474),(122,1040449723772100743),(124,454910295165706260),(125,75264044950195158453223549),(139,139102583029846),(141,9445872500154771898583),(142,131951194325124),(144,3911101603526941777961),(145,3136239260595290284082),(149,1026920227353051177),(155,85837238488378480580091924),(156,999917878961954975),(157,1966243),(158,194069977014277),(161,7637807818416556556438),(162,16980574308),(163,106115288719412),(166,193520556802127),(171,1121523315908993078),(173,3456759802112509794809503356636015011421011972),(174,62128246087688),(175,9445818460804647592017),(176,11363649242107861958661),(177,77379554359465331444195487),(178,4612194981816908087344),(187,13134568224772871004165),(189,10773348923201055662093),(190,869298643609600052),(191,4611978777144930369544),(192,101717107875892),(194,2072739),(195,1477234009930588168),(198,841883855432596268745663037460),(202,563003285574262839),(205,262460819745340580137078677510),(206,4611978786491987320854),(207,1121523313090568342),(208,68725181440031),(211,180326148710470),(213,3137857),(214,8412679115216517505065),(215,1040435979809448071),(216,80273342496820),(217,8486358059002946240680),(218,9445746396066402181280),(221,32039855016569794759639046),(222,968375087236694163),(226,7121271975400181121186),(232,2072676),(235,14906410425567597305909),(238,8855419053362740609158),(239,262462633466165444101101944862),(242,77379554476576516424859807),(243,138551150149807),(244,9445872508950931841197),(245,8892402629996791210129),(247,11807303351597028188180),(250,68723033915400),(251,2535563671855633374902139767603244),(254,1603336999258267693),(255,1207024624592855044),(256,138552692973661),(258,9445602264933327020192),(259,633897844408075202315341512864),(260,9334921801041160978591),(261,11363757328498919055401),(264,138554371768461),(265,841883855432555732500256227348),(270,1612345296145604655),(271,128461577598983638876569647),(273,175926222970928),(274,99143871148965503038455812),(275,1139547060267884750),(276,9445818463007429484711),(277,76473450434700799750308045),(278,633894820470041541673427067048),(279,131407076245678),(280,4612194981816908390485),(281,3800421139084550152214),(282,170624380480707310253187606132135062614104263474118676),(283,71938724074897649618436255),(286,14610298719827592028177),(287,563017030140878913),(288,62129319952471),(292,563003285440167989),(293,75264487577461390173929502),(297,1711436585461653596),(298,72846082639509208333557920),(301,1333122118241820708),(302,138546787311701),(303,869296994543485073),(304,633898146602654646518383493313),(305,72845455265533977341075596),(306,2150173131189928875084353894891550),(308,138552828133500),(309,1612350795918622807),(310,5192893615154672578542877728497826),(318,262472608284849956900170817540),(320,11953940565911115702276),(322,74962256325246109626187959),(323,126035018141776923609833493),(325,27807507699143586621849612),(329,37782326446705681499455508),(331,436896998315450421),(333,12544348973407935283220),(334,187473242849311),(339,77380144799408473028944017),(340,1139528367697477686),(342,70124818809616195195641992),(348,1474581),(349,563003285440004149),(356,68727060865109),(361,136900472635432),(362,562997787881824309),(363,76472859994754359093379231),(365,3468402264857574285334),(366,1270082716897075218),(367,13209345994085242626116),(368,3800421139085556785172),(369,1121523315171057833),(371,1387155418836852789),(373,562979093835071496),(381,154489772744754),(386,940923894979775973805952999432),(387,596755108134178589692453453983),(389,1932092074602184724),(390,2150170653798176453410861072367660),(391,563003283426680863),(394,562980193548255263),(396,7221384604042931439805398318759940),(399,1531274456545263635),(402,1261054628465025046),(404,210013029621791),(410,869299742987010207),(411,68725315641375),(414,860288145685758111),(415,154489772761141),(417,8744319697523376037924),(418,51509734935509093791522631834990166022),(427,126457864577158),(435,80273342496835),(438,63144820480369490933441471402446692412),(440,68628656840651636662133108715886927942),(441,896305396087570564),(450,14021056788619625930829),(452,55531041890345),(459,262472608284849956900842233900),(461,1121514517668749471),(463,1044962121572868231),(464,117661570228358),(465,68725315657781),(467,1391681012522197045),(469,1445724207446810686),(473,6267574085787558647063809985314860),(476,15053020595190753755202),(478,923326993851793540),(479,117107787350148),(480,932334193106534532),(482,986377388634980484),(483,102769025321356900939972684),(487,58492928527080002088827122533456601108),(489,8412170214506005798953),(492,1013428127954034847),(493,15827815377532200001548),(494,14611406631727425749058),(496,15975335264383742058516),(498,13209409044479287631951),(500,5839167519),(501,210014103363639),(502,1022572326136232493918474911748),(503,9445602257235134111805),(506,128452427041132916653998094),(508,102770058298488782059905044),(509,77380144848956866029813934),(510,77380144655275139454468148),(511,1134975281657454645),(513,1589824000480477237),(518,15385147566807593812028),(522,1878069770868858897),(523,1842008535035191302),(524,1585320400853245969),(527,1026874047126208553),(528,1585329197751697425),(529,122407871739043814562168848),(532,72845418376549429549342860),(536,1769950940997263366),(543,188022797295635),(546,8523364137141049565343),(551,2535581007851886648684505389809719),(556,4612181467718551773204),(558,1824004582758588422),(560,1121520017173307590),(573,1585320401255923739),(575,210015110414430),(576,14056914439506230026321),(578,1787965338030366724),(583,14611406631727425896514),(591,15090697708023262289940),(597,1117016417478811854),(601,30528439411059537521967124),(604,810716658913681473),(605,1481734860644581396),(606,9187564043775398912183),(610,210014908588079),(611,14906410421716555046953),(620,6247229765882061438279230744231942),(625,4362526773),(629,1121523314164293729),(630,563009331411722288),(631,1013430327178879111),(633,1950159255105970229),(636,1139528367697362984),(644,7969961822626478743719),(653,8892344074404938391697),(655,169328482099236),(658,1603336999258103813),(659,77379554463065167451660447),(666,508944142764769297),(667,56628540227591),(668,15790975927630359339028),(671,124830151204892793897754711),(673,1139547610023682263),(675,139104865665236),(686,1117020816129425449),(687,3210116313280722427957),(689,968374537279070305),(690,102770058275970783923052564),(691,229256563433508),(692,940927521757171778295085572116),(693,562996688168853554),(696,454911394677334035),(697,1441214007528095761),(702,563003285909987388),(703,58488547110658666822460959487943000108),(704,61147003104704680988997221355635703874),(705,9335137996365947764900),(709,170427993702431),(710,77379554463065167250063519),(711,138555176222816),(714,124825391345890243123789833),(715,227055459876915),(718,4612172452821238980628),(721,4611978786491718869014),(725,131957436235950),(727,77378373745326614956466321),(729,1481746407194722384),(730,136901412487222),(731,1117010915759415428),(732,1711436584052031547),(737,454910295165706278),(738,2039860),(740,419274401176634167214013700959865403719700),(741,1391667815899611156),(742,1711436584253612092),(743,14647975850254233051154),(746,9445818464106941358256),(748,4611978786491584626724),(754,7139717697535322645810782765695020),(761,1531279404347588627),(765,123615100264526885496700934),(767,9298194909241214246999),(768,37783101282028117180252180),(769,102762605791365006471888902),(771,15385147558008749203476),(775,72846340961482432291725478),(777,562997786539687967),(785,1711436585126035516),(786,4612235516961259692082),(789,53332153065494),(794,37783101291044111051563044),(797,76472970769809786620526645),(807,436896998315573301),(808,1751936540138848260),(809,58337607600940521033564319),(810,1769950938648330244),(811,77380144655278989489987729),(812,3449113),(813,1751958533056086060),(814,1823994134176776196),(815,1842008532686258180),(816,9924825742699498405954),(818,436900847075794964),(821,1265562076852731924),(822,3547445),(823,43985162911752),(826,1117010917370028164),(827,3481873),(828,15238055566997541543991),(831,292768064666238984),(833,3514649),(834,3547417),(838,29058474004),(840,3514653),(841,3547421),(842,8412679160296561352741),(843,28412044404934394966654998),(845,3252517),(846,8412670166296949162037),(847,32040113279981380490829844),(849,3252519),(851,16711950460),(854,1333121018595975206),(855,3481897),(858,14352044320389790793794),(859,14794766178158820032578),(860,1783483730447679532),(861,633883637574033570398586331237),(862,1842030525603495980),(863,14942340130748496445506),(864,210015110283311),(865,9445854489604888641720),(868,228702781161525),(870,138555108892765),(871,124826092304153396034289690),(874,563003285842878534),(877,1013430327178879126),(878,77380144799408472895103136),(880,98962825191465),(881,270246217768943636),(883,3547447),(886,188023401275411),(892,3547457),(893,3252549),(894,9445602261634254364733),(896,169333179719716),(900,14094141235261988388915),(901,3481929),(902,1481744757457436742),(903,188022595969046),(904,126035018123768025208995866),(905,9187564042126735638712),(906,14610298737421724516418),(907,75264524615086170844102863),(908,169876023050248),(909,1026900988382969956),(910,30528992813381748808515604),(911,954843394345042004),(912,864771401797632064),(913,1134987379439861884),(914,8301967182756440096913),(916,563000535318757431),(917,1032508491654038715962998825001),(919,3800421139085556629524),(921,126045754128816173979541557),(923,3449175),(925,68725181546504),(927,963850593599782998),(928,819735405523927094),(929,1035908187637710950),(930,1008886589873487968),(931,1441187618913329169),(932,8301791526421677801502),(935,14648255077280829849604),(937,1531279404817883156),(940,208915598680117),(941,51177427936563469212387987541813526534),(942,136354073264332),(945,3449189),(946,3481957),(949,68723839262773),(952,3481959),(953,1842126184927215671),(955,277331515939669825596911108140),(957,2271899778577775274351287710793772),(958,549499632041295927),(961,169333179719730),(964,9445602261634725044384),(965,3481969),(966,4612194980714644938793),(967,1860053722890649650),(968,1044962120432017577),(969,175926222905385),(971,1139516821281816738),(973,77380144799411771899838671),(975,8523260544995784310824),(976,563000535318757407),(981,68725651283999),(982,1860048775423967270),(996,711649014467035166),(1000,633900261816929527805709639773),(1001,3210026236890128506933),(1007,153937332576278),(1012,131957302001805),(1017,309521886228293919864236187716),(1018,14942159966418610831366),(1019,187474920718398),(1028,175926223011871),(1034,633883637721715641268445642897),(1047,309519165997544756919495245870),(1054,72846082535909922618753184),(1059,1491011),(1083,32039670540121858879045636),(1086,53332018856004),(1088,414377899525849108),(1090,414377899525832712),(1091,1035949974583173326),(1094,53332018757640),(1096,136349240836228),(1104,62129319977047),(1119,9445854489054595784873),(1134,1819512527936544812),(1140,1400655222267109407),(1141,1540287703718486098),(1145,210015110283326),(1146,43985162895368),(1147,1540282755446382614),(1148,180325276221445),(1151,3416421),(1152,423386198426435604),(1153,423386198426435592),(1154,1387155418836803634),(1155,1387155418501275701),(1156,3383639),(1158,3383607),(1159,2547993),(1160,279253417023684628),(1161,382840056878374934),(1163,3416445),(1166,37782916796577930048872468),(1167,4612235513113774637133),(1168,1080991469421314214),(1169,15384967400829514850324),(1170,153937466810388),(1174,423386199231741969),(1176,1540282755446104086),(1177,1396149973036736534),(1178,1531274456680013844),(1179,3383679),(1180,3137917),(1183,68725315903553),(1186,169330361245749),(1187,176478999003198),(1189,1482876),(1192,1612349146651205702),(1193,3800484193329906098198),(1194,1116981224716894238),(1195,2531613),(1199,3137889),(1200,210562987049040),(1202,549490835948290108),(1203,3449141),(1206,3416405),(1207,9150233641033048490004),(1208,3514721),(1209,3579091739246523301948),(1210,2629941),(1212,3449173),(1213,27808430166961558508437516),(1214,25692699239112873404039188),(1215,1121520016703086742),(1217,101167351906367),(1218,3579082728199984545812),(1219,2150190453584585897409895756611588),(1220,210015110414398),(1221,7121262956101197553687),(1222,1720443783441031223),(1225,1715931938080702534),(1226,762659319474357768217977749508),(1227,1585329197751697495),(1228,886464203846024866999950450725),(1229,960734561463297070718536450052),(1230,1387155418165714980),(1232,16711122996),(1234,2072660),(1235,1787965339640979460),(1236,262470492037476332793191841836),(1237,2072628),(1240,1135032458006888515),(1242,3416373),(1244,2793781),(1251,3514709),(1252,11363649248705133223956),(1253,3383655),(1254,210013231210558),(1255,210013029646387),(1257,1531270607113969684),(1259,33551491928950896100589612),(1260,202326246514768),(1261,3121461),(1262,563017030140600370),(1263,68725986730034),(1264,68725986746421),(1265,3121509),(1266,1391681012522254396),(1267,37783433282875301464145940),(1268,175926223011895),(1269,292766964819337236),(1271,414377900465373204),(1272,1445688469291941908),(1273,208915598639164),(1276,14020088513050473963580),(1278,563000535318773820),(1280,2531625),(1283,3579082729299831734292),(1285,3137879),(1288,3449161),(1291,3449143),(1292,1400688211173105726),(1294,436900846740611092),(1295,3800443658184346230804),(1299,4612235510914550038588),(1300,4612235510914415722556),(1305,1396149973036736550),(1307,549492487162134590),(1309,3514711),(1310,270245117116448776),(1312,153934379532305),(1315,1396151622304178214),(1316,1531277205324841013),(1317,13134568224770857803817),(1320,1026926273861558336),(1323,563000536660975669),(1325,2398355985748044693524),(1326,193521630584924),(1327,209464549187676),(1330,4612235516959917588540),(1332,4612235516959917514800),(1333,14020088513050473668653),(1334,193522435891294),(1335,3514697),(1336,68725987065909),(1337,1116979577395879989),(1339,180325276237865),(1340,563017030140616757),(1341,186923755470933),(1344,563017030879060050),(1347,114860497212360430753120276),(1348,1117016417277452433),(1349,1787965337157812228),(1350,1711436586065559605),(1351,27917451272),(1353,563003286044246078),(1354,27917623316),(1356,945823066384058867567972327468),(1357,1265559329550417942),(1360,1396151622304055327),(1362,123314603042287727034376258),(1363,18791718932),(1367,819754093932625941),(1370,10920927384338228887560),(1373,1711436584052219964),(1375,4169459609949858037808),(1376,307042983687519092713074475057),(1377,487301963791058876397327453678848872620036),(1378,436895898468384788),(1379,2531609),(1380,2924873),(1381,12138340443856163864596),(1382,391859901523484692),(1383,1134993975838253151),(1384,828762948294140054),(1385,46732935602207),(1389,11275468809),(1390,436899746758688776),(1392,26297162157928486757777430),(1393,279253416017051656),(1395,9187442420738211446838),(1397,382841706145816607),(1398,1135044003617218629),(1399,186923486978116),(1401,100066162040855),(1402,18790916104),(1403,454892702778335252),(1404,141304224686144),(1406,18790817814),(1407,14020088513050473963612),(1408,14020088513050473570349),(1409,153935184723973),(1415,2398355982998929981462),(1416,20871036948),(1418,262470492037476332792856092678),(1419,175930249584688),(1420,1860034479222153238),(1421,77378373727310567179542673),(1426,563017029469773877),(1428,124832954533482311876878389),(1429,15237506057473788264470),(1430,1585335794821480533),(1431,186925366042709),(1433,562996688168910868),(1434,1720442135448969310),(1435,56630687752233),(1436,1720545485649223727),(1440,1607853794636169276),(1445,1932092072589074452),(1446,68725181661244),(1449,102767107247278954608328724),(1450,4612194981816908087334),(1454,23958028296),(1456,3800443658184345960468),(1458,1657386792527913008),(1459,4612235516961259929653),(1462,14094753691269427855407),(1463,633898145016036472503902929055),(1465,77380144799411771631329440),(1467,77380144799408473029337248),(1468,15238051027663786270742),(1469,3579082729299831341076),(1470,101167352037399),(1473,9187564043226247266488),(1476,76473450290564718738555040),(1477,67132261031769992436841700808414363654),(1479,563003285909766175),(1480,4612122915425703354421),(1481,1013431976379195542),(1483,1080981565830127687),(1487,4612194984565083340848),(1490,1040432681274491015),(1492,1612349146651090982),(1493,1711436586065502268),(1494,131403989049519),(1495,1612349146651205670),(1497,101167352037439),(1499,68725315903548),(1500,633893309312739995191319216287),(1504,1117016417612955807),(1505,53332421550142),(1506,1121502422369558678),(1508,170428463505427),(1509,968380035106267295),(1510,9150553440594841485342),(1513,53332622876734),(1515,1585335794821406800),(1518,6308945927),(1521,153937466695687),(1522,1585329197751640141),(1523,851249055560073247),(1525,1711436585461653564),(1528,1400679964164792358),(1529,22012256297),(1533,563012082002829357),(1535,886453927976544622506294968343),(1536,1540287703248683030),(1538,1603340847884836932),(1539,1396146124611772457),(1543,1720568579890094159),(1548,193520556802079),(1549,123314344747334449559617602),(1551,216195324518236168),(1554,195720251220053),(1560,136353669718109),(1562,13208332681418425835527),(1564,292768064666255380),(1565,1117010917370028062),(1569,14942340134597927993410),(1570,14610298741271156064322),(1572,180326685523973),(1574,3800452653286959759407),(1575,170975534678024),(1577,231448674205704),(1580,2398355985748178911254),(1582,1603343596529541197),(1583,3579091739247865643028),(1584,549499634189058140),(1586,963857187447693335),(1588,1603350193599430733),(1591,421967749342159459622661963987299036446724),(1593,126451421151299),(1595,1531279404817883141),(1598,4612194984565821636688),(1600,7707625167042179892444456842395668),(1601,3800466180030908203016),(1602,1040432130981879958),(1603,58337718276893112024162344),(1605,1612350795918622799),(1606,1121527164670107745),(1609,1720437186371412047),(1610,6936846556150277352341345514569732),(1614,508942496047636500),(1615,180327490813969),(1620,563003285842878486),(1622,1387141674270367764),(1625,270245118055989268),(1627,233650919079944),(1629,292763116058779668),(1630,6247675436386458554056759809785897),(1631,53332018757654),(1632,68725181521975),(1633,18790916118),(1635,14094969864054763257903),(1636,103914654621847),(1637,3579051193655737417783),(1640,14315015698960621871108),(1641,68009715161149554038136982),(1642,1603336997177827369),(1643,262470492037476332790507159556),(1647,1121518367436087446),(1648,3394471154680613519380),(1649,1396149973036736543),(1652,170427993727007),(1653,18790662161),(1654,122060287959175),(1655,11363757346092111814709),(1657,1139534415481462938),(1658,1387155418836820021),(1659,1387141674538803220),(1660,1396163717603188789),(1662,8389304373),(1663,495449291633590334),(1664,14020088505352482988085),(1665,1008928926910234782),(1667,188022595969055),(1668,1441220604597878837),(1669,11363433067675876753413),(1671,262470492037476332793527459884),(1672,563009333559541845),(1674,563010433071169621),(1676,77379554490089513927573649),(1679,1603336999258464292),(1680,7139715223469075539847342918746156),(1681,9445602261634255159357),(1684,549495783079452719),(1685,1720443784515035223),(1690,210014103625815),(1691,115465624150921100168511526),(1692,262472003526792244406432153644),(1697,484580037223544979833145699940831188074540),(1699,252559716987521837668862312452),(1700,77380587593332633129058480),(1701,11363649242107862130708),(1702,8560118009301034123397),(1704,15089945617330784911409),(1706,1396163717401862197),(1709,10920927384338698674184),(1713,153937332576273),(1714,1720443784716410942),(1717,2072663),(1718,20871290902),(1723,1337602078234935316),(1726,15089914069593136472110),(1727,1860043277261791294),(1728,2150190453584401461496005454520324),(1729,563003285440045109),(1730,262472608284849956897687650308),(1732,77379554490089513994674321),(1733,47833453682696),(1736,1860043276791988246),(1737,1121476580557750356),(1738,1860047126156468231),(1743,1612350795918647383),(1744,13245325257006199382081),(1747,292766964349304840),(1752,1531279404348096532),(1753,262463237744594295481530769412),(1756,1387177408666705956),(1757,1720442134777831503),(1758,153935184994309),(1759,1878056575655444533),(1761,51682885140499),(1762,2150098845719447346883892655210500),(1764,1585447395251560456),(1765,210014103412795),(1766,51177428023221085793878941840464576518),(1768,2535563670948496279326199803920428),(1770,2150098843603716459575852614696964),(1772,1842020080779714564),(1774,1711436585125765173),(1775,1720443784716410974),(1777,1657386792661942317),(1781,180326282944580),(1782,6247244621162532862840330308976646),(1784,1612356293946564646),(1786,1612345298024652847),(1787,1261055727171174407),(1788,348491185451018102745894496329701396758673),(1789,1531279404482338836),(1790,14020088513049668362285),(1791,732949363068065805943653335046),(1792,2150158270771006118245676999884844),(1796,11363649248705133256724),(1797,1531277205459083317),(1798,14905446623357811671084),(1801,869295895434592406),(1803,49183504813245866964854251157456994308),(1804,11363487112520941248532),(1805,11806744970120930009148),(1806,119688268305299409180672066),(1807,15089733919010300411908),(1808,13577312604387119996969),(1810,981897982156128310),(1811,14905446628856040955950),(1813,29058572310),(1815,981897982156013608),(1816,1819512527668027438),(1817,1008905279020638229),(1818,1603338098971279396),(1820,3468280652822080643092),(1821,7121262956101197283358),(1822,68725315903510),(1823,126035128804232467466305562),(1824,869299743725289634),(1825,14906410425567597305916),(1827,1720442135448633391),(1828,1819512527936528430),(1830,76473450434700800018735264),(1831,787356161483545473121201274903),(1832,1328715826131517446),(1836,14610298722576773791788),(1838,76473450434700800018342033),(1839,228703116754952),(1842,562997787881906229),(1845,20771398479259925756917312190813782062),(1848,187475121938485),(1849,3210116310531943358517),(1852,5192893616968946864287941949579440),(1854,18135842865286575351300104),(1855,3468379732013882720276),(1859,77380144799410672119685280),(1860,16644177929),(1861,42540184500298836850347336461907017781),(1862,1265558228562272309),(1866,35737684967432),(1867,153937466695711),(1870,454899300049428488),(1872,77380144799408472492081311),(1873,1540287703248429078),(1874,9335137974922786513058),(1876,23623114829),(1879,107),(1881,68725987008565),(1882,16710983780),(1883,53330676457503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696019 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2c16386e1101d 0x215402e82cc82d7 0x6fe035873a80bb 0x18ea0abc15700a5) (w 0x1f6a0e0c0011ad6 0x2fc21b85c30102 0x2041f487ca8103 0xf8411a40818036)) (q (w 0x295c31884910f6e 0x2b4434e81ed05ee 0x182c1598311178a 0x6240768081017e) (w 0x2e9405585910c1e 0x6c0cf81ad0bce 0x17ac0ab8b8308de 0x152c02985ed0002))) (q (q (w 0x37ea040c5e900ae 0x206440e80bf0fee 0xc4430585910102 0x67c5d282b30156) (w 0x2e0c076846f0036 0x17ac0ab85e90bce 0x15c02985ed0002 0x70407d80ec8103)) (q (w 0x17ac2f680810586 0x1f2a055c0530bd2 0x2fc71c87db0712 0x165c2ec40fb85ee) (w 0x5bc40483230dde 0x3ec40b889b0faa 0x25fc34e84bf05ee 0x11bc2f380ed08ca)))) (q (q (q (w 0x17ac0ab85e90156 0xb0402985ed0002 0x2132040c0810586 0x38e202ec84b00ba) (w 0x1f3c23282f7097e 0x11bc2f3897f009a 0x41c48aaf00ba 0x17ac425816b108a)) (q (w 0x17a4029815710a2 0x2db42e4405d8102 0x2154423884505ee 0x4a2055c60b0002) (w 0x38942438109094e 0x109421585070a02 0x9c4745850b1a46 0x19b434989370156))) (q (q (w 0x1cc439386f90d0a 0x213430584371bf6 0x179c5c1804501da 0x2abc1c4880f00ba) (w 0x212c2f488510002 0x152c32285eb0102 0x1162f6805300ae 0xdec05f8e710899)) (q (w 0x4425849900a7 0x17a442885ed0bd6 0x182202ec5b5008a 0x152c02e82c301ca) (w 0x1164431408180ae 0x1b0a055cd83017e 0x15c2a5804509e2 0x3ee16080aa81cb))))) (q (q (q (q (w 0x131c5f187f50529 0x15c437c86850cda 0x34ac17b816f0f6e 0x21d444b8861102e) (w 0xb0407d889b113e 0x42f4826901ca 0x17ac040805d0bda 0x11464685910bce)) (q (w 0x310a072c0570a96 0x131c3c985e51b92 0x1aaa07dc06b02fe 0x1ac0b781c30ace) (w 0x62467e889b102e 0x42f486090c1e 0x2042a5805d0bda 0x14220abc0570bd6))) (q (q (w 0x5ae02e804509d6 0x12fc18889471a11 0x1f520bfc465056e 0x5fc0798d830166) (w 0xb04302816b0d3a 0x17b400085e902ae 0x16442f5808100ba 0x15c2a58045191a)) (q (w 0xe2445340e581ca 0x179c07288cf104e 0x17b400085e90bd6 0x36e407d40818102) (w 0x26d438586f70eae 0x19f434086830d0a 0x2ad401e8e1681cb 0x1a742e2403d80d6)))) (q (q (q (w 0x20432385e90bd6 0x1720abc1b700ae 0x35341b9416b85c6 0x32343c8839f0b8e) (w 0x20402280570a96 0x5fe02e82c3037a 0x55c408879f02d6 0x15c04086470fde)) (q (w 0x1142f684b882af 0x2fcc01e416b82ae 0x5bc33e86ab0e0e 0x25c437a80fa833f) (w 0xf435886af14de 0x23fc6dc8cd501ca 0x2bc05d819f136a 0xbdc035816f147a))) (q (q (w 0xf42f5889a807b 0x17a4295812b0002 0x1140ab816b1d5e 0x6a01ec16b05a6) (w 0x174072c5e90bd6 0x17ac22287d481f7 0xb0c2e280b301f6 0x5ac0ab805d008a)) (q (w 0xf4c467403d807a 0x15c04086390bd2 0x6a40bf40b3808a 0x202c45b80b3104e) (w 0x20431c805d007a 0x9a201ec15700ae 0xf4228805d8bd6 0x15e02b80810c72)))))) (q (q (q (q (q (w 0x182c022823f0079 0x23ca01ec15700ae 0x22fa022cd090356 0x167430040578c92) (w 0x20605f856f05ee 0x67202bc46f00ad 0x7f46a140b38626 0xdec2b787f281f7)) (q (w 0xcbc51b412b8c16 0xdec40b4157899e 0x5fe20d8ac482d7 0x209a0cec0df18c9) (w 0x6ae408819f85fa 0x6b600b801303b9 0x311438a859919fd 0x70e17e8a648383))) (q (q (w 0x71e01c893f04b9 0x776432846f10c5 0x126468a8599078d 0x133426183b883c7) (w 0x245c3b9838503c6 0x1d5c3a6868512da 0x106c14c884717ae 0x7f62fc800083c7)) (q (w 0x1ed430e844f0c61 0x182c14c88470f4e 0x2c0c56381608407 0x12cc4be423580c2) (w 0x271c2f9808c847f 0x241c33e86d90206 0x2fc14c88471b7e 0x8d605d8234849f)))) (q (q (q (w 0xc92134c4bf19bd 0x37544d382a3121e 0x9dc14c88470d72 0xaae0a9858c8513) (w 0xade06b8b1119d1 0x182c01e8a790b89 0x205c2af8818857b 0x271c4b883ce859b)) (q (w 0xf414c88470d06 0xab2171c5e711be 0x209c3e3854f0596 0x179c02a806b00ce) (w 0xab4576888c855b 0x24144ce887302ce 0x229c24d82e30db2 0x179c01e8277057a))) (q (q (w 0x163a156c5c5016e 0x9dc2f382ad03ea 0x28ca15ec03d0b8a 0x76c16c80651a8e) (w 0x19cc343811103fe 0x36c4d38129025a 0x2dc14c884701ae 0x1a44368890d0606)) (q (w 0x40413b87830db2 0x10e421d80230c4a 0x129c2b5844d0bb6 0x271c34180b70a56) (w 0x171413b87830db2 0x1dac43041db807a 0x225c035881700ae 0x163c15e81db1132))))) (q (q (q (q (w 0xf42e285e7055a 0x276c65640578bd6 0x1ac17541db8c3e 0x2dc18181da855b) (w 0x11442f3805c83b7 0x249401e405d80ae 0x171414182b900ae 0xf42e2827705f6)) (q (w 0xc742d1403d80ba 0x17649c8bea80af 0xeac40442b99bbe 0xcbc50c42bd8646) (w 0xbd43e942e399d2 0x2fc452342fb863a 0x18242f4855a8627 0x814709431b807a))) (q (q (w 0x203c06682c10672 0x81605f8a1f16c2 0xdf436c865b1335 0x1cbc185819702d6) (w 0x2fc177830115c2 0x13e4166843707fe 0x37c13b8821102e 0x209a166c8190722)) (q (w 0x12242b6861b0c52 0x36fc226805105ca 0xcae05f896d11fe 0x209a1a9c2c70001) (w 0x321c51b43658bce 0x203c160822d0622 0x182c01e864704ee 0xb4a1b9c60b13ba)))) (q (q (q (w 0xb941b943ab8576 0xdce00083650756 0x1a1408380b905a5 0x2b6c20e84fd0eae) (w 0x191c3f38b1b0f72 0x2f9c11643ab858e 0x28dc188832f101e 0xb1c1d587cb099e)) (q (w 0x191c1b2860b06e6 0x1104169422d807a 0x206c250822c86e7 0x2ddc717422d86ca) (w 0x33a43e587490556 0x20741bd832b0dbe 0x13e423785e90a86 0xf440f85f1102e))) (q (q (w 0x203c1a0822d0c8e 0xeae16380010582 0x101c2178adb0761 0x1c1c67487cb0a4e) (w 0x20741bd832b0dbe 0x1104166846f0bd2 0x8b4323803d103e 0xb1c00082c1101e)) (q (w 0x9547508e2e859b 0xd043e5874903ca 0xb3440b8471062a 0x413b83ab104e) (w 0x191c16082c7101e 0x129c1b24255845a 0x55405c8adb110a 0xb362f58817045a))))))) (q (q (q (q (q (q (w 0x203c3c4826d0365 0x1b7c7178ce90856 0x4443832b09c2 0x207c3f385ed16ee) (w 0xdec1668647007a 0x8b412a8713103a 0x20620d9c5eb102e 0x17ac40b81b307d2)) (q (w 0x139c5bb88868367 0x129c102426d807a 0x206427c825d040b 0x1f2c183800104da) (w 0x20741bd82cd0366 0xf440f87e70e26 0x205c12a822d0c8e 0x81400041b38bd6))) (q (q (w 0xf440f87e7060e 0x206412e82550c8e 0x8b40d9846f09f2 0x205a102c5eb102e) (w 0x11bc40c85eb07d2 0x8120d9c22d0366 0x8b40d987cb0e92 0x3345e241b38682)) (q (w 0x129c50f8b61101e 0x207c01c88270172 0xd5a102c2d3007a 0xaac230803f09de) (w 0x2064237852709ce 0xfe324803d040a 0x35c67180bf1621 0x24407832f1342)))) (q (q (q (w 0x205c01f87cb104e 0xb0418d420586e6 0xf440f82e3101e 0x1f2c32481b31046) (w 0x42378205007e 0x136c12042058bda 0xfc3e582051032 0x6cc411803d103e)) (q (w 0x203c11c8652807f 0x1f2c20d81e3157e 0x164c3058c61099e 0x208c01e881f1042) (w 0xfc40d84990366 0x182c20d8a2883c7 0x206c24c81b31046 0x78e0f182e5007e))) (q (q (w 0x15dc2ba82451ba1 0x31f455f8a290f72 0x133c3e5841b029e 0x182c63084cd0986) (w 0x208440981e30b26 0x6cc411803d103e 0x78e01f881b0932 0x26a4101897117c9)) (q (w 0x318469484cd0986 0xbbc24c85930c16 0x203c00082bb0602 0x204c0f182c1058e) (w 0x206c01e881f1042 0xb4c0d98823007e 0xe0c0bc871c807f 0xfe01f83648367))))) (q (q (q (q (w 0x40a0f1c5db18c1 0xd7a101c0610176 0x205a102c3631d4a 0x2fc109422d8172) (w 0x9562e6836c848b 0x3a1a136ce390f95 0xaee5bb8e2f0962 0x8aa163c4e50e2d)) (q (w 0x360c40b422b8856 0x209c01f88110bd6 0x123451342cd8b8a 0xbdc39442d38c1a) (w 0x7a632081e885c7 0x2a1a18ac0b703dd 0x4b218dc7310f52 0xc6e253831b0d26))) (q (q (w 0x2195c5f70001 0xa0c16842c5858a 0xb3e14182ce85a3 0x79a1abc94b0001) (w 0x2f3400041e78506 0xd9658d800086bf 0x21b6c2831c65 0xc1c0004373907a)) (q (w 0xa0e14185628003 0x5861c189d302c1 0xc1e452803d1139 0x2bd2132c3f104c9) (w 0x301c6d943ab80ce 0x14c21d7c2770546 0x352c08b43c78bbe 0xd4c1a08ae704ee)))) (q (q (q (w 0x45e05b82cb1032 0xf1c22343cf86a6 0xf4e2f488aa878f 0xf8636b86af04b5) (w 0x45a1f8c3270689 0x45e1a986df136a 0x36c1a283e1079d 0x28cc151832701a2)) (q (w 0x9dc43c88af022e 0xd04573819306a6 0xf445682cb1032 0xb2c1f08818822f) (w 0xd04573803d115a 0xa8c06880db07e2 0x22bc368890d1466 0x64c1a9827710f2))) (q (q (w 0xb2c40c834115ce 0x22dc3c1803d115a 0x2b9c1a98277022e 0x313c15141178682) (w 0xd4e05d8d0a868b 0x5a45198327075d 0x17a434a43af82da 0x1f5a1e7c51f036e)) (q (w 0x96a1f0c2d715a6 0x1b5c48686af075e 0x64c1e7825b8da2 0xf44568879115e) (w 0xf3c1f08818879f 0x17ac44b87f9022e 0xc040ba8634822f 0x30144f18c80879f)))))) (q (q (q (q (q (w 0xfc60568dc287c3 0xfce4da89170ad1 0x225a1ffce390fc5 0xe412e44019ad6) (w 0x10ce1818baa84bb 0x110e4da896d0ac9 0x1904102820916dd 0x2ebc0c482b4840b)) (q (w 0x3592104c5931b42 0x1d9471a405d80ba 0x60a98000888b 0x113e18184a10c0d) (w 0x3f2229ceb311cd 0x67442644598266 0x37c371419d95e6 0x38e07187e288bf))) (q (q (w 0x127a233c9df11cd 0x2b632c85cf015a 0x105a0c7c18f1bd9 0x221a241c49f17c6) (w 0x17ac412448b89c2 0xecc3d48b00891b 0x16f21d9c60b0cda 0xbcc126828d03f6)) (q (w 0x12462178d8885e7 0xcac2f78cfd104d 0x122a24bc48d102e 0x85c6f8448b88de) (w 0xf0c245449f898a 0x110c364448b807a 0x205c05c85c505ea 0x128e01f8811091a)))) (q (q (q (w 0x128a259c2f513d5 0x128e01f88110646 0x84e22683cb0425 0x9561f382f704a9) (w 0x5821e5c32311e5 0x46c15d4161818a 0xf9e30d844c8577 0x2ccc116c48d0459)) (q (w 0x97421b8039033e 0x20920cfc48d102e 0x67e0cf8811007e 0x206425f84e704d9) (w 0xf82136c2f5033e 0x209c0d584a70ade 0x208c0b5822d0bce 0x123440b8497103a))) (q (q (w 0xf8601f803d103e 0x178c2ed83a71209 0x171429c89c70896 0x204440b88270356) (w 0x2074246816b007e 0x2b6c44241ab892e 0xaec25187cb02a2 0x12340b588170356)) (q (w 0x20642378497103a 0x6ae1f08645033e 0x14416f8ac1069d 0x23fc4e5870b0dee) (w 0x19f433d86810d06 0x1464007810705ca 0x143413685c4801f 0x204c0078adb085e))))) (q (q (q (q (w 0x5ac2d8803f1022 0x124c2448497103a 0x129c4138645094a 0xf8424688170356) (w 0x207c0cf881908de 0x123440b80b9007a 0x347c0fd8d20801f 0x10443b2874d00a2)) (q (w 0x1d4c4c2872d12da 0x126c30a8007045a 0x5ac007881b059a 0x146424688171026) (w 0x125c40e803d103e 0x3e41283e10b62 0x12b430183e30359 0x346201fc4890962))) (q (q (w 0xebc4ce416b89d2 0x19f44b6803e833f 0x236c13b83ab0a6e 0x33429a403f817e) (w 0x9bc47187c508d2 0x317447141ab84e2 0x25c24488771c9a 0x1a0c0b0844d0892)) (q (w 0x1b944da896d11fe 0x2fc46d83e30dbe 0x2f4499409786f6 0x190c3cb83610622) (w 0xd042788955012e 0x3c403839d0356 0x139405f837b0712 0x7442f88547114a)))) (q (q (q (w 0x69419d8236817b 0xe740d580bd0b52 0xdec05f854709ca 0x22941c4800f0fc6) (w 0x47a05ec1d10be2 0x224669814901d6 0x190c1b083090f2e 0x18a2044c4e50786)) (q (w 0xd6410387c5007e 0x190c044827104de 0x25542a3851d0776 0x1f8c16b834109e2) (w 0x22941c4800f100e 0x2f446a81d10be2 0x101404387c48113 0x301201fc507007e))) (q (q (w 0x101c2b683b11592 0x15401f85130c52 0x190c2ac85ab039e 0x146438e81670a3a) (w 0x2f446a837b017e 0x201c16b835506a2 0x62419d8389001e 0x3342318277053e)) (q (w 0x1f8c04483111266 0xd042788955012e 0x151c27281d1114a 0x24dc1f5403f8be2) (w 0x174c30185910e4e 0x109472685870912 0xeb2043c3e30c86 0x73c1c580550e1a)))))))) (q (q (q (q (q (q (q (w 0x238c2ac803f0b26 0x65c0cc8c6f010e 0xd5414f8bc90312 0x5d40448311066a) (w 0x146438e81b302ce 0xb5c04b80bd11aa 0xa6442387e312aa 0x147413b834109e2)) (q (w 0x151c27288db100e 0xe24007837b017e 0x2b4c0e885f1114a 0xfe2f385f1114a) (w 0x2292043c4e10eb9 0x3a341d5408995a6 0xd843e2809785ca 0x190c27383350922))) (q (q (w 0xfc11381e9100e 0xb3a017c02f114a 0x2554017820504e2 0x13c414c80890fc6) (w 0x179c2f888070682 0x2f661288c8805f 0x13c42f3808912a9 0x2243f140eb8682)) (q (w 0x6b2044c5e70be2 0x190c23785430556 0x12403783c4823f 0x4fc0a084690132) (w 0x45412f87e9040e 0x3962024c1130276 0x52c0668933049e 0x36fc10a80850dbe)))) (q (q (q (w 0x18a4172879706a2 0x8fc16b81750092 0x23341c4837b001e 0x6b421a8cf30bde) (w 0x144c46d813b04ee 0x139c32180eb044e 0x47c2f888a5017e 0x126044803f005e)) (q (w 0xf7c3e280970c51 0x22942898049085a 0x224273811f044e 0xbc01f864301d6) (w 0x45c45a402f8be2 0xbc200802f0072 0x21c2017c9ab0be2 0x37c074403f8bce))) (q (q (w 0xfc27189aa8093 0x1114396403f805e 0x131a042c75306f6 0x34da044cdbd0cba) (w 0x25e2c989cb126e 0x26606880db0ca1 0x28f2075c443151d 0xf72089c0bb00be)) (q (w 0x4047548061134e 0x4563418971020e 0x45e1dd83c30969 0x30e41c0838304f9) (w 0x4ee0f18c5e823f 0x3a09fc0bf1965 0x10744c2414183aa 0x62c587414986f6))))) (q (q (q (q (w 0x1f8c250815682c3 0x10ca0abc60b10b2 0x35dc6ad41998c16 0x91c35e41a582de) (w 0x35f41a4834f062e 0x128451441ab8f26 0x7562f882a8835b 0x1c8a0f1c5e91121)) (q (w 0x31347134185830a 0xf142f3875c83f7 0x6141e083bd0e46 0x1362f3804c830b) (w 0x5aa103cb2f04b9 0x2c9412e416b82a2 0x89e5db825c842b 0xa12116c5610eed))) (q (q (w 0x15843bd4237807a 0x31606281b2848f 0xfca0d9c21b093d 0x182c5b6421b85ee) (w 0x14430b8286849f 0x3c052851912a6 0x1ce43b8870b1332 0x38d4397851d017a)) (q (w 0x10dc600873511fe 0x3a052c37b04ba 0x99c00740bd8aae 0x99e138800e84bf) (w 0x3a136c555001d 0x1524007426f8aa6 0x9f62a6800e84e3 0x3a142c2c3001d)))) (q (q (q (w 0xafc00742878596 0xaa6162800e853f 0x3a139c273001d 0x1b4007406f80de) (w 0x6060c0800e80db 0x3a0d1c1a3001d 0x60c00741a98352 0x7260e4800e8307)) (q (w 0x3a0e6c1cd001d 0x74c00741cb8396 0x3e0e7800e83a7 0xb3a0e7c1b705a1) (w 0x2e405041b7836e 0xaae13381d28143 0x1c6a15dc1a90a81 0x36fa15fc38903c6))) (q (q (w 0x2fc1bd805107ce 0xec2161c8ff12da 0x1d9402a805102be 0x1c1c0b3872d0282) (w 0xdec16180850ea6 0x1c8413382870c8e 0x2fc0c28d830932 0xf43a1811d017a)) (q (w 0x25fc3418aa6858b 0x2bac67787c90db2 0xa1c14287210e82 0x1d14322846f0c12) (w 0x1c6c05f8185058a 0x47415f80bd03c6 0xaba08ecd931122 0x22420f1c1a9053e)))))) (q (q (q (q (q (w 0xa7c1b1411d823a 0x2f143e442bf84ce 0x1c6c05280cd01b2 0x1c7c08e873f0bd2) (w 0xb1601e8743077e 0xe441628acd0e81 0x1c7c05f811d0e7e 0xb1601e8743077e)) (q (w 0xbdc08e8e730e7d 0xb2e0c283bf0e3e 0xe4439385951cbd 0x37ec28c837b0586) (w 0x1c8416585e90e36 0xd9c01e8743058a 0xefc38f80bf030a 0x6c4448811d0e7e))) (q (q (w 0x61610885d2823b 0x1041c882031a8d 0x40c01082908083 0x9f400741b18176) (w 0x6f408e42118352 0xaaa018c0310392 0x39445ff41c9853e 0x97c037809c8557)) (q (w 0xc7c32e407f80fe 0x9bc2e8425f88ba 0x4441d4847a858b 0x28c01b80050d12) (w 0x13d4207807c800b 0x21dc0028c4503b2 0x271c5778a4907aa 0x2a2c48386710db2)))) (q (q (q (w 0x41c01b80e70ca2 0x2fc20184430cfa 0x255c48340058146 0xdc00280e7025a) (w 0x2fc221867d020e 0x178c4bd40058146 0x84011801d0516 0x25e44b383f8803b)) (q (w 0x7400281290d1e 0x2fc221867d020e 0x6342668636800b 0x301c51989950442) (w 0x243449b897912ce 0xcb405f868b0d1e 0x285c53d815a803b 0x8617f82ed12f2))) (q (q (w 0x91462285a10c6d 0x2352011caef07aa 0x6240cb800f04fa 0x1b9c6038a3304ce) (w 0x843d880230e62 0x2fc083805502ce 0x1974718832d1516 0x8a007c2f510e2)) (q (w 0x1b4436c8937138e 0x21f41ea81c08043 0x197c00788e3154a 0x38c419680210522) (w 0x3e05f8a8b0cba 0x1b9c4b687b70045 0x19c3e140218dbe 0x1f7431e82870b5e))))) (q (q (q (q (w 0xf446b88690ffe 0x8c5e1800e8047 0x845198197180e 0x9dc18182f505ca) (w 0xbb417f86b9065a 0x18da007c0bf020e 0x1b9c49b8a330442 0x11f412287310e4e)) (q (w 0x49c08883b7076a 0x1a1c05f801d001e 0xbb417f86b9065a 0x1f404884f4801f) (w 0x13f200ec673188a 0x1d34093801d07a2 0x111c398896d0d26 0x41c00785db05ba))) (q (q (w 0x3e34382ff017e 0x176c1108c450c6d 0x2924519815b0702 0x243449b829115de) (w 0x19f433d89b512da 0x1ae434c832d001e 0x36c13b89a70132 0xbfc17680bf01a2)) (q (w 0x3044dc8c76801f 0x3c002401d84ee 0x1d5c607400581ae 0xbfc68785db126e) (w 0x27bc1c0867b0d0a 0x22043ef813f1226 0x2e413b801d000a 0x22d41c88026801f)))) (q (q (q (w 0x239c17b83fe8043 0x9e27280868047 0x12fc23280cd00ad 0x11bc2e2804d131a) (w 0x15e23782c6809b 0x1f644b84e70fa9 0x21e2c283870a51 0xa7c1d0804f0565)) (q (w 0x175a027c2bb1c82 0x1614133864b04de 0x249415540918856 0x272c32c86ed0202) (w 0xe4437786f31212 0x274021809a8133 0x30619f81048087 0x2de2071c0e310b1))) (q (q (w 0x732088c1a916fa 0x4d431941278306 0xa3c09485dd0266 0xa418e801e8267) (w 0x4fe18182b8826b 0x74a0adc5930765 0x33da0c1c1a904fa 0x17ec1dc418d85de)) (q (w 0x70641785751b72 0x766190859f1311 0x37da122c7190529 0xa2e06e83991536) (w 0x17e02f816d1cf9 0x24dc04b8dcb130d 0x94446e83470dde 0x1bc404440978b26))))))) (q (q (q (q (q (q (w 0x386436c89b50d06 0x94402f865d012e 0x11fc6fa830c80bf 0x14644eb863112a2) (w 0x5d429140898c16 0x15ec5a080978af6 0x13943cd42518602 0x9433081fe8523)) (q (w 0xaae094812d021e 0x216a15cc5251929 0x472163c8d7166e 0x3600b8013001a) (w 0xd842e981e7045d 0x5e36e800c8027 0x16340f28b770019 0x5a165c46b02a6))) (q (q (w 0x5e2358b77036a 0x178c21e83531929 0x13a400642cd91d6 0x35441dc42cf83ca) (w 0xb5e6be83b885a3 0x25b448b8abb0535 0x10ec3c7429b8932 0x9dc105427f84fe)) (q (w 0xb7617785b88417 0x61e03581870599 0x5400580110239 0x463ac87e48017) (w 0xee200ac1a30f2d 0x6ae26184110356 0x7be37c866d03dd 0xdd40b3826f0b05)))) (q (q (q (w 0x36fc4918295119a 0x1bda166c9b5017e 0x369a08ac9e9022a 0x9ec13c808d05a2) (w 0xb464f882798e2a 0x1752176c49b1349 0xbb43664309845e 0xc7e1428608861b)) (q (w 0x17ac100433b9096 0x32176c2ed061a 0x163a186c427085a 0xf2c03e433f8bce) (w 0x1b442868937097e 0x226c00689c90856 0x17a402b86450916 0x1f5202bc46f08a2))) (q (q (w 0xaf4425807d0272 0x114402b88a313d6 0x212a02bc46f05ee 0x191430482850ed6) (w 0x226a03ec46f017a 0xa1407985e90412 0x1dac15e884b0faa 0x2dc02b807d1146)) (q (w 0xcfc17b83071132 0x129c19f40578bd6 0x15e176848900ae 0xffa03ec4a70b1d) (w 0x2dc17a84bf09ce 0x22941ec88588413 0xbb446184a70ed6 0x51447342bd80ae))))) (q (q (q (q (w 0x11ac45284a70712 0xd1e02b82ed1186 0x8ac08d82910019 0x334629411b8c7e) (w 0x1f8c40484650de6 0x82405b82f5057a 0x8ae02b82ed1186 0xd1c08d88e700d6)) (q (w 0x15c17688c30412 0x387c1dc43478912 0x8c19184dd14b6 0xaf403080590fc6) (w 0x239c24a84a90456 0x223c46d811b0047 0x230c10480b705ea 0x46e244805705da))) (q (q (w 0x239c16686f11011 0x1f1472e87e305ea 0x239c166867d1ac6 0x46c23588a5094e) (w 0x230c10482f5068e 0x46e244805705da 0x2dc1ec84b310b1 0x143c544896e8457)) (q (w 0x1bcc32c8d62857b 0xaf40a887c50ae6 0x27ac42c80f30db6 0x2dc17a822b114a) (w 0x38240a242098412 0xb9c2ee8e471352 0x17c445284a50246 0x11e426e8937136a)))) (q (q (q (w 0x202471c86ef0de2 0x236c10487e30646 0x230c05b82f5111e 0x46c471848905da) (w 0x223c46d802300ae 0x8e02b80b705ea 0x37ac0198c930b95 0x934121803700c2)) (q (w 0xd3c08081070d7e 0x19f438387af03ae 0xbd41bd8dbf0de2 0x129c47381d1016e) (w 0x11ac4528493094a 0x230c44788db0046 0x15c08d88e305da 0x219424c88728047))) (q (q (w 0x2f4143860880af 0x7c425411b8c8e 0x226200fc3071136 0x96a03ec20100fa) (w 0x17ac03e41238326 0x1ac5ae407d8bce 0xe5458a40c98192 0xac1404145871e)) (q (w 0x80614f8bca83a3 0x1a5c4da8125051d 0x33a406b832f0dbe 0x2352092c0b704ee) (w 0x8260c481a90f5a 0x1f446185f11861 0x1f603e88c30d9a 0x8ae20489611b75)))))) (q (q (q (q (q (w 0x146419482510111 0x96e49b89cb0c16 0x26017800910b1 0x3344fc8e2b0f51) (w 0x182c2fa8b93119a 0x239c25388a50606 0x1f401188710012 0x8243848782805f)) (q (w 0x1ea43ce866d126e 0xa7c2fa88cd13f2 0x139c3f1812510b2 0x2294181860b097e) (w 0x21c400488e7094e 0x238c03e802f0046 0x4740418126805f 0xe7c0de853d073a))) (q (q (w 0x2292041c1a90576 0x2447384a70bea 0x47603e802310e2 0x20a093c37d11f1) (w 0x1e34466408384e2 0xbc08e81bd8606 0x21c400488e711c6 0x26a2017c07d0046)) (q (w 0xa7c1ae411d89ba 0x46466480f70666 0x2e4c6768487014e 0x1434148842b0eba) (w 0x229423582cb002e 0x244738489094e 0x21c4133807d0c96 0x8ba053c02f0046)))) (q (q (q (w 0x187c2b685d3175a 0xc0c305825b0f3a 0x236c0928859053e 0x12fc133864b111e) (w 0x125421583c909ca 0x2447384e70fc6 0x9c04888cd11aa 0x21c4017807d014e)) (q (w 0x6a40e240918046 0x216207bc00b053e 0x175c2c480f7024a 0x99c325809104fa) (w 0x1f8c25f802310e2 0x29c013842b09ce 0x982013c07d005e 0x23342ae816f0686))) (q (q (w 0x235444385f50a0a 0xa4400b800911ce 0x19f200bc64b08d6 0x33446680fd0e56) (w 0x2dc0358b930bea 0xdfc016409188d6 0x33c06a8e1700ee 0x19f435586d701fa)) (q (w 0x23340b7872b0e02 0x24425f85f5024a 0x1f8c3e280170a56 0x229423582cb0a36) (w 0x122425380b70606 0x192c00488e7111e 0x21c4017802700d6 0x221a00bc07d0046))))) (q (q (q (q (w 0xf4230850d07ee 0x4fc44d402788de 0x12fc25383071146 0x17ac2f480ed004e) (w 0x1f400b86490bce 0x129c43040278912 0x9c016c6a70bd6 0x9e03e80170046)) (q (w 0x226c181816f1479 0x2dc08d806b0bd2 0x11bc2f585e701da 0x129c00b807d004e) (w 0x1f400b85e701da 0x8c03e8017005a 0x1a140028100802f 0x27ba011c757027a))) (q (q (w 0x7400780050872 0x2dc011400f816e 0x25b453d89a4803b 0x17bc52e88cd0e9a) (w 0x8e46188e3002e 0x238c00b8a5f0eb1 0x8e461802311ce 0x2434637802b1339)) (q (w 0x9e21d82ff136a 0x2334203826f1a91 0x223c00e800f09fa 0x3e228801711b6) (w 0x19ec193832d004d 0x244465989ef0cfa 0x9dc05b8cbf0202 0x17c400788a4803b)))) (q (q (q (w 0xd0457c8267001f 0xd72013c27708ce 0xce400ac2af002a 0xae005829f01e6) (w 0x56005829f0029 0x7a408b8d03110d 0x2332016c00b1c82 0x72c1378167010a)) (q (w 0x19d40d1806f03a6 0xb41ae80150f2e 0x17c445288d508ee 0xd0457c802b02b2) (w 0x2c14f8b8904ce 0x1ad4668812c802b 0x13343498411083a 0x29c43d48a290986))) (q (q (w 0xb618187590c16 0x54473820114e5 0x2dc461802710b2 0x230a00ac0170046) (w 0x2be40158859001e 0x3e01182670682 0x7340ac806d0061 0xa7c0d481831712)) (q (w 0x9e005827d04ce 0x1f8c01382b710b1 0x8c00a80b7001e 0x73407a8030801f) (w 0xa7c0d48183004f 0x1ea43368cad10b2 0x3c47383030eb2 0x230c05b801504fa))))))))) (q (q (q (q (q (q (q (q (w 0x32b2007c02304ce 0x107456e401593ca 0x452015c7c51d12 0x21c417a888f11b6) (w 0x3aa41cb402f816e 0x1d5c18a834909ee 0x1a0c34289b50dee 0x3382018c2f50cfa)) (q (w 0x184073827b0146 0xc40808107006e 0x114405b82f51d6e 0xbc44788db002e) (w 0x3e461800f10e2 0x53410b841105ad 0x27341a4822309fa 0x24dc37b8757148e))) (q (q (w 0x19ec3418685121a 0x104427e402f863a 0x269c37b8c4512e2 0xc7462c834912e6) (w 0x13dc12a84fc806f 0x1a1448b86f70eae 0x37e2036c67d0d06 0x53c10281b701e6)) (q (w 0xc457c87e310e2 0x113c3ab88e71832 0x41c25f867d0d0a 0x5c015806b0cca) (w 0x8c007888f11b6 0x3e00580b71186 0x1d5c27e84090355 0x41c34186850dee)))) (q (q (q (w 0x1be40d540238cca 0x28a451387a90812 0xae17b860b13e6 0x187421c8377048d) (w 0x25b448b8447089a 0x4c411e80948063 0x19403b80fd090a 0x4dc59a406f821a)) (q (w 0x20c3f188d51aca 0x1a4c49b829f07b2 0x543d4879d10b2 0x238c00b860b0c42) (w 0x244738303016e 0x4cc6614077801e 0x19b434280b700fb 0x1e7449b87a90d26))) (q (q (w 0x145a041c3030c46 0x2a40da84ab1512 0x1f8a048c15508d6 0x32b442c83d90106) (w 0x188c3d480b70cda 0x239c18188e30ade 0x233400b800f0012 0xe54301407780ee)) (q (w 0x272c4bc852f1916 0x2467e88e68107 0x1de03b88a5001e 0x2561be84bb024d) (w 0x3f203bc07710e1 0xf6433687e30266 0x1a0c34887af0f52 0x14e4303862110b2))))) (q (q (q (q (w 0x3c00b8303002a 0x3c00488e70c16 0x2292051c06b016e 0x2447380a319fa) (w 0x1de4388077001e 0xcd2051c4e70271 0x2c0be40a78016 0x33e00583fc8153)) (q (w 0x205206ac00b1771 0x2c72040e78016 0x3de005833c81eb 0x1ea086c00b06e5) (w 0x2c1b2407b8016 0x60058000822b 0x52005c00b009d 0x5c05b83030c16))) (q (q (w 0x3c438800911ce 0x2f2c03e87e2809f 0x1a4c3368685016e 0x18843ce89370f52) (w 0x239c18180170c16 0xa7c00788710012 0x13e438804f10b2 0x10c04d806903d5)) (q (w 0xce407a820d041e 0x10bc0aa80e706c6 0x24c03740438c96 0x1a0c3488129025a) (w 0x1c0436b86d90cee 0x2dc035816f034a 0x17d446640698606 0x1f8c3e2806900df)))) (q (q (q (w 0x236c00b82cb0122 0x192c00488e7111e 0x13c007887100ee 0x1f62218a9480ef) (w 0x2447380170606 0x229405f800f10e2 0x97a027c04f00ee 0x93412180331372)) (q (w 0x110c37881d7069e 0x41c019c05900c2 0x17c445284430cfa 0x238c44788db002e) (w 0x1de02782f5016e 0x1a6c0bd860b13cd 0xd2412182d90d72 0x1bc4094812d162e))) (q (q (w 0x14e43038bfb0d22 0x5c28e807711ce 0xbd405b88e311b6 0xcc4424077809e) (w 0x236c00b89a506f6 0x13c17a80b7111e 0x16422c4033919a 0x19b41ec8dcd0fc6)) (q (w 0x1ea4121812910b2 0x1a0c348801514ca 0x22943058d0114d2 0x239c040856f0a72) (w 0xbd403b88cd0066 0x223c46d8017016e 0xce471804f001e 0x1f8a03bca571149)))))) (q (q (q (q (q (w 0x1dac3d0885907b2 0x13c17a800f002e 0x17bc4738077001f 0x3012040c04f002e) (w 0x84433988d503fe 0x216413d8167011a 0x241414a812d04e6 0x3a24030806719ea)) (q (w 0x19b4349876500aa 0xdec398872d110a 0xbd405b888f14f6 0x3e00788e68123) (w 0x233404888a5134a 0xcc02780170102 0x1f603e88a48067 0xbd403e85f1001d))) (q (q (w 0xcc0278017016e 0xce4c189ce801f 0x1d34208857f1809 0x25b44c280070eca) (w 0x1d4c1bd81750e5a 0x940164007810a 0x9618d829303f2 0xb66dd895f0299)) (q (w 0x245c16e83851351 0x1400e404f92da 0x76267813a800b 0x6b2040c5e7001d) (w 0x106c30580858606 0x235a048c8a3114e 0x13c2c0409b8492 0x1e2c0d989d91bc6)))) (q (q (q (w 0xdec1bb89cb126e 0x1d2c3a884cd0986 0x4ec4c28abf0e9a 0x13e2c9841b14ba) (w 0x31cc01e841b0136 0x3c01e80170836 0x239418180248137 0x2dc04d888b11b2)) (q (w 0x5c007846d0122 0xdec1808030804b 0x2f5c4c28a290e9a 0x9604080248063) (w 0x1e743d185df0105 0x2fc1818199169a 0x230446280838b26 0x9445e88991176))) (q (q (w 0x11bc236803d002e 0x3612012c081001e 0x29dc27a843b072a 0x25b43858757088e) (w 0xddc33e86810d0a 0x2540358885020e 0x180c2ef8c34812b 0x10244b689cb088e)) (q (w 0x2541d2867d0cf6 0x2560358885020e 0x19b43738193033d 0x179c2f5809081cf) (w 0xf404d88d28123 0x3c04880bf0bce 0x26c405f804e8137 0x39c43a9404f8836))))) (q (q (q (q (w 0x26c02788e51196 0x179c00b8091017e 0x13da027c00f0bd2 0x4043a680cd04d2) (w 0x2fc04a40918c0e 0x22641b68752812b 0x94c2408c7c8137 0x45e2c980f58ade)) (q (w 0x227208cc5eb001d 0x226a092c8c70256 0x164c75780f50106 0x163c01e85e9024a) (w 0x3c0278081002e 0x63463740f58232 0x182c13b827f043e 0x3fa092c9cb017e))) (q (q (w 0x43c0338715090a 0x1f8418181290556 0x215c46c888b0146 0x25c6348179024a) (w 0x1d9416f8d1f00a2 0x19b434989cb0e16 0x1c9c39686e70d0a 0x14641bd844d0e62)) (q (w 0x228c05f85e91196 0x234c460888b11b2 0x9401e801701ea 0x3c02780810b1e) (w 0x1dd41e340258232 0x13e07381930e62 0x6341a980d10511 0x48c1a2859f0416)))) (q (q (q (w 0x1ac13b8193009e 0x277c46b404f817e 0x167c208822c80cf 0x19a04bc2ef0602) (w 0x19e13b803d0bce 0x17ac45380c50009 0x114446788df0a32 0x179c14c884704ee)) (q (w 0x5c4f085e900ce 0x179c46b4005801e 0x13d2073c03d00cf 0x1d943a6805102be) (w 0x1d4c567872d12da 0x233c45380bf1796 0x191c2f385eb10b6 0x3d605e828704ce))) (q (q (w 0x39c07a85e710e5 0x1d4c14e87dc81cf 0x17ac44e80bf1796 0x21a44638853050e) (w 0x14c42540f5807a 0x2472091c39b10a2 0xb40188b8f012e 0x182c05f84cf003a)) (q (w 0x7643f889b0fb6 0x133c5c786fd1525 0x271c3d380108063 0xc43ea80bf0ea6) (w 0x17ac091801d0c2a 0x16c414382670c8e 0x17ac02988608023 0x39c07a801110ce))))))) (q (q (q (q (q (q (w 0x3c01285e9000a 0x5d40924005802e 0x1c7437380118cda 0x1cc4393872d018a) (w 0x26c28c80bf06f6 0x22e445d88bd1132 0xf408d85eb08de 0x7614c884704ee)) (q (w 0x1cc439380110e59 0xb0c226823f0dbe 0x218405f8a51018a 0x21ac43385190bd6) (w 0x9dc423801d10d2 0x163c2f4803d0532 0x8a41fd40118bce 0x1440b3856d039a))) (q (q (w 0xdec39687651c6a 0x22e445d88990136 0x46c32385eb08de 0x2f401e828704ce) (w 0x2114322831e803b 0x4400e81dd10ca 0x5c22885e9000a 0x160078025017a)) (q (w 0x460e680470281 0x7646383891139 0x25444d4031807a 0x1abc356404790fe) (w 0xdfc0f886811b02 0x28f460f810715ee 0x146035816f0192 0xe2443a8053816e)))) (q (q (q (w 0x17a40188eaf008e 0x3c00280170bd6 0xa601488b8808f 0x3b4464804f1135) (w 0xa409a88470bce 0xa62d880310532 0x10a018c0631171 0x1a40d287bf0472)) (q (w 0x28c3ea80b70606 0x21d444d884b0582 0x13e2378eaf00d6 0x13c05f830301d5) (w 0xa401885e701da 0x18e2a885eb00d6 0x13c034c38910a1 0x179c0768029097a))) (q (q (w 0x17ac2f4803108de 0x3c00b804700c6 0x14a014c005004a 0x21a4433886b10ba) (w 0x3c01485e9007a 0x1a44254005800a 0x214c17188d68053 0x197425f81fa808f)) (q (w 0x3440308cdf006e 0xbc4888107019a 0x9dc29b88df063a 0xbdc0368090805f) (w 0x360c033402f805e 0x235a027c03d113a 0x264a029c8830056 0xdac1b78a270c5a))))) (q (q (q (q (w 0xac30589fd13e6 0x2fc011402b85ee 0x18e0358883113a 0x2fc011c06b0045) (w 0x18c0158893114e 0x167c0cb831280c7 0x2bc01b865d1c4e 0x9dc29b802f046a)) (q (w 0x211c467885b11be 0x2542017c03d008e 0x130c31689cb028a 0x21443ce84110122) (w 0x27f40368a271d5e 0xb8c30589f31452 0x11c423802f05ee 0x2fc003402f807a))) (q (q (w 0xde468889f1192 0xc8420884c31351 0x28a45138251062e 0xbdc30589fd005a) (w 0x21d444d88a70a32 0x233c4498006805b 0x13c0168d83017e 0x17ac2f385b11d5e)) (q (w 0x13419d40078bd2 0x2f444c846f0c8a 0x27cc3ce893714ae 0x17ac2f3858f05ee) (w 0x3a744674007800e 0xbc14180530056 0x3c01e801700d6 0x9400385e90102)))) (q (q (q (w 0xae0028017001e 0xc7401180bf003d 0x5c4238029006e 0x942d8800f007a) (w 0x2dc011401f8c2a 0x21d41c4887e8047 0x17a400f82830046 0x140158017000e)) (q (w 0x18a00fc025001e 0x1c01e801f1d5e 0x5c0078025000a 0xa9c3ea401f8056) (w 0x11bc3228a570f7e 0x1be43a388090062 0x163c17b89f30f52 0x17a400f81190bce))) (q (q (w 0x5c0078025000e 0x35ac3664005800a 0x343a003c005116a 0x1c4368857700e6) (w 0x1254254878303b6 0xc0c13b860b016e 0x230c00488e7001f 0x1445a88e3000e)) (q (w 0x5e438888f11b6 0xe442c989cb06e1 0x7842d4800a803f 0x9c40d489210a7a) (w 0x17d410388a48017 0x2c46a801f0e4e 0x244738005116a 0xa7c47180071186)))))) (q (q (q (q (q (w 0x377466380fa8047 0x1d7c3c287b313f2 0x11e426b87710f3a 0x9046cf8519003e) (w 0xac2012c56f0c16 0x23ca014c29f0672 0xc6451d87b51766 0x44433d875f0406)) (q (w 0xa43f180d909b6 0x239c00288b511b6 0x233414f88e30012 0x3a2407e40298352) (w 0x9401488d48057 0x216414f8023119a 0x230c00488e7002e 0x238c46d888f000e))) (q (q (w 0x1e0028871116a 0x69a00bc0050095 0x8e1eb83cd0b66 0x6ec0b68acb024d) (w 0x3740698dd9080e 0x11d405f82330a1e 0x8c1dc85f5114a 0x12fc23c84db12aa)) (q (w 0x164c1c882411186 0x236c44788d51142 0x1445a815d0912 0x1c2c02d402380d6) (w 0x1a040b681d11516 0xbac081824504f6 0x1bec18180b700d6 0x1c045008dfe804b)))) (q (q (q (w 0x9406e8dd902da 0x12a438a83b90d46 0x574220806b092a 0x1474295800f00d6) (w 0x223c46d8005116a 0x854452400f91c6 0x239c3058023001e 0x1447188b5002e)) (q (w 0x5c47381bd000e 0x239a003c8e3000e 0x3e00288b51ad6 0xbdc05b82790f05) (w 0x5c4ba81d6802f 0x223c25484950d7e 0x238c003800f11b6 0x178c53b84d8802f))) (q (q (w 0xfd422d84550076 0x22d4447838d0816 0x284453589f9000a 0x1ec43d989170e6e) (w 0x135c1d9847f0f5e 0xbdc30580170b32 0x236c4478007001e 0x1e00288b511c6)) (q (w 0x1afc05b82d103ad 0x216465e800a802f 0x223c2cd862d1aaa 0x22d443888e311b6) (w 0x5b46ec4023800a 0x892012c701004a 0xc0d8808d0082 0x9dc06f832d0546))))) (q (q (q (q (w 0x2624012800b10b2 0x21c445a888f0046 0x1a14373800511aa 0x1e7449b87a90cda) (w 0x1bec35187a31422 0x6347274003919a 0x325405d8203195a 0x1adc37586c111e6)) (q (w 0x1ea433686850006 0x1c541dc89371212 0x1e7403988db111e 0x110400288b511c6) (w 0xa40ed88588007 0x265c46188710f1a 0x1c31087a712e2 0x147400288b50c16))) (q (q (w 0xc00788e30ade 0x3c305862111aa 0x2dc3ad4003800e 0x8e53b80350726) (w 0x18b46aa88590016 0x236c4478cc70b76 0x104c2ba88710c16 0x9600288b511c6)) (q (w 0x9c4005867910b1 0x331c0128023116a 0x1b9c43888db111e 0x1e7449b87a90cda) (w 0x1e943c587a31422 0x1445a860b0c42 0x233447184130aea 0x216421880148017)))) (q (q (q (w 0x16412b80290d8e 0x292c64f83b103e6 0xde41ed8cc7173e 0x15d4209800b0a3a) (w 0x2354438888f0006 0x1d8c508879d126e 0x230c3d2878b0f46 0x18843d38971132e)) (q (w 0x238c003800f0c16 0x24d2001c005116a 0x25e400188a5017e 0x1445a86210f46) (w 0xe007860b000e 0xe0018303001d 0x1ba432a81730e01 0x37c06e833103be))) (q (q (w 0x10fc47986c105b2 0x24dc367870f1a0e 0x1ea43ce866d1212 0x134430588db111e) (w 0x2a3400288b5087a 0xc007860b000e 0xa340dc8b648007 0x2164157829f0382)) (q (w 0x17840c48311043a 0x2ea46b280cd01be 0x2cac3c586ed04d6 0x24244e589371b2a) (w 0x1ea43ce87a50cda 0x182c46d888f0c42 0x135c26883910b26 0xc0c00288b50482)))))))) (q (q (q (q (q (w 0x3c003800310e2 0x223c00b400391c6 0x27cc3ce807311b6 0x1445a82f711c6) (w 0x21640d484f28017 0x27cc3d486e719f2 0x388400288b505ee 0x238c00585750826)) (q (w 0xbdc4f987a50f16 0xe2c2fa82368017 0x10f469a84550b22 0x242403b800b09a2) (w 0x33e442c879d126e 0xbdc4f987a90dce 0x66a005c005116a 0x2ea42f081cf05e6))) (q (q (w 0x9ac00f8dcb1b2a 0x236c00588d50b26 0x272c336834111c6 0x24dc12787a50f16) (w 0x33e442c86f90f3a 0x1c4f987a90dce 0x22d4001800f05ee 0x105c73f4003800a)) (q (w 0x1e5ee862b0772 0x2e33d85e31b21 0x132400289011169 0x22d400488c3016e) (w 0x114c00bc871000a 0x1445a88d50722 0x10bc0b580128047 0x15b474483110912)))) (q (q (q (w 0x76c1758071002a 0x239c30580b70606 0x2cdc13382770c96 0xc00288b511aa) (w 0xac00582ea8027 0x2dc00288b51d12 0xbac0058102802b 0x9d4021829f00d6)) (q (w 0xc45a80b7002a 0x25540098859000a 0x4bc43880231186 0x23541c8801711ce) (w 0x114a005c005116a 0x4e00288b51ad6 0x3a242b6842f0bad 0x9dc00182eb03b6))) (q (q (w 0x99c30588590c96 0x35ac473827d0006 0x560028003116a 0x5442c82770559) (w 0x1445a8d6b11ce 0x1c040b7806e802b 0x1445a8d6b11ce 0x2dc081867d136a)) (q (w 0x5419c82bf00d6 0x4c46189550c96 0x4bc43880030016 0x192c13383ee8017) (w 0x25540908d55120e 0x2e4437286d91186 0xc46d88590616 0x22d412e80bf10e2))))) (q (q (q (q (w 0x2fc0634015800a 0x5e00288b504ba 0x242422387d111ed 0xc9433e867b12da) (w 0x230c4aa864b057e 0x10dc00a8339002e 0x22d400588a5017e 0x1409788710006)) (q (w 0x1d5c00c81868017 0x26d448b89090e16 0x19f433d86810d0a 0x5a44e58ac2802b) (w 0x28f433d85e102da 0x2dc03583ab03ea 0x79c18440178606 0x17d413a86570aba))) (q (q (w 0x1c9425584911782 0x236c44780170f8a 0x2447380030c96 0x1445a88d50722) (w 0x122433583aa8047 0x50c28987c50212 0xc21284e90e4a 0x21c5e04025816e)) (q (w 0x233404585450296 0x59c0b781af190a 0xc0c05b8003147a 0xec41c684228053) (w 0x37fc1bf8c490d4a 0x1b5c357870b1c2e 0x17d4466816f0e02 0x23c2488bc10792)))) (q (w 0xc0c01284ab0052 0xafc03580230a56 0x2554004864b11ce 0x16c444780131186) (w 0x374066812f0006 0x37c42c833901a6 0x21c400288b50016 0x27))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8892344059559383654452),(1,16644964405),(2,1761333),(3,17614238570641620954675165954608373782),(4,139104865755329),(5,1116980123057692694),(6,14631420108),(7,16644014133),(8,574473698252265859756737200168),(9,1117009816247074869),(10,382498152081285418310598419891666681241641),(11,309517050155909423843435159569),(12,114860939934234693262360653),(13,9187505487084369928276),(14,8486529211176512299049),(15,124828380101257046273089623),(16,12618689956779578343455),(19,4706091021331889414403708922437672),(25,14094141235260914647091),(28,16979255381),(30,2040039),(31,16980385847),(34,563001634830401589),(36,463918594737496117),(40,32040334703966707102588948),(43,9298167925025503092800),(46,4612194981816908103740),(47,153825244208459952529327438605452329500678),(54,84931650950845872730546229),(60,126035128835760960305438737),(61,824253300950163606),(62,74961222649958416305692692),(63,7674624745369370665000),(65,37783101304556011593048117),(66,563017030140821557),(68,520010942143569022035702651878717310582828),(70,218257487446025),(76,794788638677022901087708020742),(79,4612194981814492127285),(80,106398017173123666428043349),(82,463926292795531286),(83,106115691282591),(84,106115557081140),(85,64684615462117398385696821),(86,15534000700569934118953),(88,4612235513111626752041),(89,562985691509088278),(90,136904230830164),(94,136905372803112),(96,562980193548025864),(97,3468379733113528565768),(101,1824111785142272006),(103,9445818439364641030196),(106,77379554359465331444252831),(112,1396163717401862163),(113,136351656951895),(114,136903560454228),(116,463918594737479702),(119,115465919339359775612452942),(120,15053034108739421585474),(123,105015642783903),(124,454910295165706260),(134,8892344059559316553780),(137,270245117452124165),(138,9445602261633114185780),(139,563012082741321820),(141,1121528812863496232),(142,2150170653798176430888464083681311),(143,1182076985717175573915747223606686069387878420),(158,194069977014277),(163,106115288719412),(164,3726679202636423659537),(171,1116992773750235233),(173,51343966918199321262849399550065999925),(176,19647332212727235012272150),(177,77379554359465331444195487),(178,4612194981816908087344),(187,13134568224772871004165),(191,508960089911623700),(192,101717106917416),(193,72846303856306410151280680),(194,633901471333153047983961800845),(198,1387177408666705940),(199,51177428028172845766521490408034435078),(202,563003285574262839),(206,117659959279639),(208,68725181440031),(212,127005875298344),(223,68725181546537),(225,563017030878896190),(227,5839167553),(228,72846340790326953545629736),(234,139102583701558),(236,1720443784045010991),(241,8523265061247782141992),(242,77379554476576516424859807),(247,1950094376336465940),(251,2535563671855633374902139767603244),(254,1744948),(259,22817726549),(265,841883855432555732500457570324),(269,15385147566805177770004),(274,99143871148965503038455812),(275,5839167548),(277,549495785898360911),(280,4612194981816908390485),(281,3800421139084550152214),(288,62129319952471),(293,75264487577461390173929502),(295,14094753692918695297071),(302,8322211925),(305,72845455265533977341075596),(306,2251609938311388875172779078991902),(307,132504104607784),(310,136904835899432),(313,132503030603816),(318,132506789404712),(322,136901614297128),(323,136902151184424),(325,3800421137434477232135),(331,436896998315450421),(333,15385147560759206051860),(335,106115288719400),(340,106115287646248),(348,3969998169230718473196140661183904215261003817),(351,77380144655278989154451496),(354,72846562344935913623519272),(355,9298194941127789568041),(356,68727060865109),(357,77380144799407923139190943),(359,633893310419688775145080750239),(361,563003286044237884),(362,562997787881824309),(365,3468402264857574285334),(368,3800421139085556785172),(381,47833118335029),(386,940923894979775973805952999432),(390,123709689569425),(391,563003283426680863),(394,1441321209911746605),(397,562996686692188172),(405,1876020),(411,68725315641375),(415,16711123040),(425,1387137825644027909),(427,1015860),(431,9150553440586318643230),(465,68725315657781),(469,18790916113),(476,15053020595190753755202),(487,4612194981816908029997),(489,136903559774294),(492,1013428127954034847),(498,13209409044479287631951),(500,5839167519),(502,1022572326136232493918474911748),(504,6308945939),(518,15385147566807593812028),(522,1878069770868858897),(524,1585320400853245969),(527,1026874047126208553),(528,1585329197751697425),(532,72845418376549429549342860),(545,15384998935372755279892),(559,391846156621488148),(575,210015110414430),(577,15090697708023262388265),(583,14611406631727425896514),(584,77380144799411771899371665),(597,1117016417478811854),(601,35737819324436),(630,563009331411722288),(668,15790975927630359339028),(671,124830151204892793897754711),(693,562996688168853554),(702,563003285909987388),(709,170427993702431),(711,138555176222816),(714,124825391345890243123789833),(731,1117010915759415428),(738,2039860),(740,419274401176634167214013700959865403719700),(743,14647975850254233051154),(754,7139717697535322645810782765695020),(767,9298194909241214246999),(777,562997786539687967),(789,53332153065494),(807,436896998315573301),(811,77380144655278989489987729),(812,3449113),(813,1751958533056086060),(814,1823994134176776196),(815,1842008532686258180),(822,3547445),(823,43985162911752),(831,292768064666238984),(833,3514649),(834,3547417),(838,29058474004),(840,3514653),(841,3547421),(847,32040113279981380490829844),(849,3252519),(851,16711950460),(855,3481897),(860,1783483730447679532),(861,633883637574033570398586331237),(863,14942340130748496445506),(874,563003285842878534),(878,77380144799408472895103136),(901,3481929),(904,126035018123768025208995866),(906,14610298737421724516418),(916,563000535318757431),(921,126045754128816173979541557),(925,68725181546504),(935,14648255077280829849604),(958,549499632041295927),(961,169333179719730),(967,1860053722890649650),(981,68725651283999),(1059,1491011),(1086,53332018856004),(1134,1819512527936544812),(1140,1400655222267109407),(1141,1540287703718486098),(1146,43985162895368),(1151,3416421),(1153,423386198426435592),(1156,3383639),(1158,3383607),(1163,3416445),(1167,4612235513113774637133),(1174,423386199231741969),(1176,1540282755446104086),(1178,1531274456680013844),(1179,3383679),(1183,68725315903553),(1186,169330361245749),(1194,1116981224716894238),(1202,549490835948290108),(1206,3416405),(1208,3514721),(1221,7121262956101197553687),(1236,262470492037476332793191841836),(1237,2072628),(1242,3416373),(1251,3514709),(1253,3383655),(1273,208915598639164),(1278,563000535318773820),(1283,3579082729299831734292),(1285,3137879),(1294,436900846740611092),(1300,4612235510914415722556),(1312,153934379532305),(1320,1026926273861558336),(1330,4612235516959917588540),(1334,193522435891294),(1336,68725987065909),(1341,186923755470933),(1344,563017030879060050),(1349,1787965337157812228),(1356,945823066384058867567972327468),(1360,1396151622304055327),(1393,279253416017051656),(1401,100066162040855),(1406,18790817814),(1407,14020088513050473963612),(1420,1860034479222153238),(1428,124832954533482311876878389),(1430,1585335794821480533),(1435,56630687752233),(1436,1720545485649223727),(1445,1932092072589074452),(1449,102767107247278954608328724),(1450,4612194981816908087334),(1459,4612235516961259929653),(1465,77380144799411771631329440),(1469,3579082729299831341076),(1477,67132261031769992436841700808414363654),(1479,563003285909766175),(1483,1080981565830127687),(1505,53332421550142),(1508,170428463505427),(1513,53332622876734),(1518,6308945927),(1525,1711436585461653564),(1549,123314344747334449559617602),(1565,1117010917370028062),(1569,14942340134597927993410),(1601,3800466180030908203016),(1605,1612350795918622799),(1614,508942496047636500),(1620,563003285842878486),(1622,1387141674270367764),(1627,233650919079944),(1629,292763116058779668),(1631,53332018757654),(1632,68725181521975),(1637,3579051193655737417783),(1643,262470492037476332790507159556),(1653,18790662161),(1660,1396163717603188789),(1662,8389304373),(1671,262470492037476332793527459884),(1672,563009333559541845),(1692,262472003526792244406432153644),(1717,2072663),(1718,20871290902),(1727,1860043277261791294),(1733,47833453682696),(1744,13245325257006199382081),(1752,1531279404348096532),(1762,2150098845719447346883892655210500),(1772,1842020080779714564),(1790,14020088513049668362285),(1791,732949363068065805943653335046),(1792,2150158270771006118245676999884844),(1797,1531277205459083317),(1798,14905446623357811671084),(1805,11806744970120930009148),(1806,119688268305299409180672066),(1818,1603338098971279396),(1821,7121262956101197283358),(1822,68725315903510),(1823,126035128804232467466305562),(1825,14906410425567597305916),(1828,1819512527936528430),(1842,562997787881906229),(1845,20771398479259925756917312190813782062),(1852,5192893616968946864287941949579440),(1855,3468379732013882720276),(1860,16644177929),(1866,35737684967432),(1867,153937466695711),(1873,1540287703248429078),(1879,107),(1882,16710983780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696019 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1445a83910c9d 0x19b40c785328047 0x110c39885e10eda 0xc0c25382070ad6) (w 0x9612e8437017e 0x230c4aa864b057e 0x223c46a83910046 0x374097800311b6)) (q (w 0x2c06f88590672 0x4c4528871116a 0x129c03e4023800a 0x229412e80bf0606) (w 0x8c0f18005116a 0x37c42c83390026 0x1445a800b019a 0x102466b400b90e2))) (q (q (w 0x13d4087810b07a2 0xc0c2508129025a 0x16403085f111ce 0x236c44780b701fe) (w 0x2c3f184cb01b2 0x382c4528005116a 0x1a14349896d0e96 0x8439e87351212)) (q (w 0x2c3f184cb11aa 0x2162009c005116a 0x239c00587e3061e 0x8600288b51ad6) (w 0x1e043a78a0b01dd 0x3fc35f87150176 0x1e7433d874b0032 0x182c29f862b1952)))) (q (q (q (w 0xa7c0d4818300aa 0x223c133827d0042 0x21c400185b111b6 0x2c3f184cb01b2) (w 0x4c6b588e70a56 0xfb200cc005116a 0x26d4484893106a6 0x6457e867d0cf6)) (q (w 0x16c444780130a56 0x1f8c26580d90006 0x4e00288b50016 0x22d400583370fc5) (w 0x230c00488e7000a 0x2d9a005c8710026 0xc0c73f4013886e 0x2ca200cc0d9016e))) (q (q (w 0x8633e867b136a 0x1d2c0f788dd1afd 0x32c046848f0eae 0x2dc2648021020e) (w 0x8607480d301ba 0x22d400588db111e 0x8e46a88c3000a 0x1d2c03d81ed0bc9)) (q (w 0x6a4003853f019a 0xc5c42c82d3093a 0x13242be80450642 0x9f446d888f032a) (w 0x35ac47382f70006 0x1e0058005116a 0x1c014c6130fc5 0x8c6b588e705ee))))) (q (q (q (q (w 0x2c4618005116a 0x12840368106800f 0x1c035800f016e 0x1e447800b1186) (w 0x41c33e87330cf5 0x2c00288b5016e 0x93c18a81f68047 0xbdc26884d713e6)) (q (w 0x1bdc33d8937122e 0x26d405b818d0d06 0x236c447802b8cfa 0x2c0078005116a) (w 0x14e4348812c805b 0x134426b87150952 0x23404e807505ee 0x1540a8842f04e6))) (q (q (w 0x40408387c501a6 0x236c447802d0756 0x22d405b80070006 0xa4005800f000a) (w 0x3c17b8005116a 0x3a8c14740298016 0x19f433d89b51212 0xac083402d8206)) (q (w 0x22d446d888f016e 0x1ac00780050016 0x7b454c40298052 0x8c0d4838d00f6) (w 0x1e0c47585dd11aa 0x26d44848937128a 0x2164066867d0cf6 0x117c73f81070fc6)))) (q (q (q (w 0x16c445a80b70032 0x3c17b80050006 0x371200cc0290016 0x259465d816d062e) (w 0x2dc74a83f117ba 0xa417b88db111e 0x182c00288b50032 0xb1200cc00f0016)) (q (w 0x11fc2b688cd0b22 0x1ea43db861f1bfa 0x259432e88dd03de 0x236c44780b707e2) (w 0x18402c802905ee 0x3a241398007085e 0x22d400c806b0006 0x3c005860b000a))) (q (q (w 0x2e2c10c834e8007 0x1a0c32e89b50dee 0x41c33f81790cfa 0x1e05b82f51d2a) (w 0x2e269810f1c7d 0x3e473800910e1 0xf445b85ff11c9 0xf406f88528033)) (q (w 0xa62f380028047 0x12cc42a802110a5 0x212010c847016e 0x132430588b30836) (w 0xc002801914e2 0xc0c11380b48033 0xa400c88a90b1e 0x108200cc003000a)))))) (q (q (q (q (q (w 0x5b4089402f92e2 0x225c25380828063 0x179c45688b70bd6 0xf400288b3115e) (w 0x1a9c00c40358006 0x38ec35d40378006 0x9b4120885109b6 0x214c27884710c12)) (q (w 0xee1438649007a 0x211401d82271095 0x1b6201dc3030746 0xb3a020ccad1696) (w 0xc3428a8517095e 0x94425847103ca 0x262c06e819d0f7a 0xe44324802d002e))) (q (q (w 0x2154429884500d6 0x2dc27880050082 0xc01e8035108e 0x117c42b40178606) (w 0xdc18180170076 0x6401a80b70006 0x17a4113801a802f 0xc18180050bd6)) (q (w 0xde2f58002805b 0xc01a802d0d4d 0x163a00bc019002e 0x179c456884d013e) (w 0x13c4001803d000a 0xf417d8852805b 0x37c0ea40358006 0x163c01a800501d2)))) (q (q (q (w 0x6400b802d09e2 0x117c42940358006 0x32c04c8e428077 0x17c3c1802b0bc2) (w 0x2dc17a815b0482 0x215407480dd01a6 0x211c05b82f508be 0xf401680350076)) (q (w 0x2dc17a80190006 0x12442b402b802e 0x1401588d31166 0xae00b8003007a) (w 0x12a464582171c01 0x1740b283cf092a 0x45c28c8b551b42 0x22bc43c83d305ea))) (q (q (w 0x14001803d115a 0x13c400185e70b1e 0xd63538002805b 0x90c33e866d0b91) (w 0x2fac276821b0f52 0x23442f488c70ade 0x386a01dc03d1106 0x1a020c2f50dde)) (q (w 0x102003c5190b2a 0xec07480cd003e 0x2dc17a8c9d050a 0x7e01a802d0006) (w 0x1042f480071195 0x33446c888b0532 0x234c07480dd01a6 0x892003c285007a))))) (q (q (q (q (w 0x376434086ff0e16 0x1ac0188025020e 0x3a406e800700a2 0x222c46c88b3172e) (w 0x2dc015801f11a6 0x64001803d000a 0x22da003c01705ea 0x17a400d40178bce)) (q (w 0x1b542418c1a8033 0x8aa00dc06b1906 0xdc44b401f899a 0x784008402b800a) (w 0x5a008c16301aa 0xac001800519fa 0x2184239811a802f 0xc0038005006e))) (q (q (w 0xb600186a70057 0x6442583a3002d 0xc002811b08e2 0x17ac4304031800e) (w 0xc016802b0062 0x974181845e8057 0x129c16d402d817e 0x443e78af309b6)) (q (w 0x11cc12e80bd007a 0xb400284410236 0x1c1338003050e 0x15b40094011802e) (w 0xf430580111cf2 0x99c00b825d017a 0x110408d8473050e 0x460018007000a)))) (q (q (q (w 0x5c12e82d51089 0x32da009c02b0022 0x1c9c39683910b2a 0x219c5288b530a32) (w 0x21a400982990bd2 0xc01e801110ba 0x5c01580bf086e 0x1e3c14280328023)) (q (w 0x334422852d126e 0xa5c26480ab0e4e 0x182c2238b7b140e 0x191c02b886510d2) (w 0x10dc05f80110c8a 0x14015803904ba 0x5c0038003007a 0x446b68cf88023))) (q (q (w 0x212a009c01701be 0x140728013006e 0x399412e40138006 0x460098011002e) (w 0x2bf405d83ed0cf5 0x234442980230d3e 0x1c2d88003007a 0x5c26488470022)) (q (w 0xf401482c68027 0xae00b80110006 0x7c42a80150035 0x182c0098b370722) (w 0x132442380110056 0x8c0604013802e 0xa4163806b10a6 0x44001803d002e))))))) (q (q (q (q (q (q (w 0x11c471d8514802b 0x212c25f84db080e 0x1ac11989030cde 0x6e59b884f0722) (w 0x7941678b730019 0x3872006c4710dba 0x24244e5893507ca 0x19f433d8a8b12da)) (q (w 0xb8408388f506fa 0x674006884b017e 0x6c06980dd1316 0xe440358847000a) (w 0x4459b884f10aa 0xc0038647002e 0xb1c00a8b37108a 0xf400b80110052))) (q (q (w 0x212a003c0130006 0x2cdc19f80371cca 0x4401e8021002a 0x1e0038003002e) (w 0xc01e85e90039 0xe44012400d8022 0xda405f84370516 0x2fc07c82e11d6a)) (q (w 0x44001800d0032 0xdc0028017000e 0xa7c01381c88007 0x160d4827d04ce) (w 0x7f2003c0030655 0xc4d5400d8006 0x4e00185c48023 0xa94150818b1c19)))) (q (q (q (w 0x10f424a800a802b 0x5e4748aa08017 0x211c35f8d0f0029 0x362c3f140158532) (w 0x6600181470002 0x51a00dc6cb04b1 0xc1ab401d8006 0x8600180a8803f)) (q (w 0xd7a011c003019d 0xc20f40258006 0xa6001810c804f 0x2015c0030229) (w 0xc15440018006 0xe0018180805b 0x22d2018c02d0001 0x163c4734033966e))) (q (q (w 0x10e40878710806b 0xde30884d50926 0x238a01cc0131149 0xc8c61d403b8026) (w 0x13f2020c3110566 0x19ec393874b0426 0x11600688a48087 0x26a432e813d0831)) (q (w 0x11e24d82e91c92 0xc745e9811f1995 0x36c1c08cbe8093 0xbe417480471352) (w 0x19644b880a0808f 0x1bc437986f712da 0x1b140bf82588097 0x26a432d80470702))))) (q (q (q (q (w 0xbe4025834d1672 0x24dc5e4804905d2 0x2f4c2668043121a 0x9c5e180b90936) (w 0x236c46688c3063a 0x1c423804510b2 0x24c00d404390e2 0xf441a581d91886)) (q (w 0xc6c51486f10f5e 0x8c430582fd0536 0x7b400888d511ce 0xacc15a80f70352) (w 0x2f4c26787e301e6 0xc05c849b0082 0x223c46688c3004e 0x1140218eaf10e2))) (q (q (w 0x119200dc8b5000e 0xd6c053807f0b6e 0x29b431084bf05ca 0x101c0a7874d0f4e) (w 0x21f43e2896d138e 0x11dc1bd814914f6 0x128400688a50172 0x182c471826702ae)) (q (w 0xb446188e7119a 0x1e9a021c0070532 0xac57f87c5005e 0x16c432681570942) (w 0x182c46682990086 0x1c01688c311ce 0x22400288d48057 0x272c49b82f111c6)))) (q (q (q (w 0x2e3c2bd856f006e 0x1264688874d0e96 0x133c452891f165a 0xac42c8025001a) (w 0x233430588db111e 0x9c00388c311ce 0x1c00d88b51186 0x2872002c0130022)) (q (w 0x132400688a50172 0x39aa002c013000a 0x4c461401b8952 0x4c4664005800a) (w 0x88408e4027800e 0x259425484950af6 0x1ca453280170efa 0x11200bc0b305fa))) (q (q (w 0x2292015c01f1982 0xc43f1800d0342 0x178c2c5402d800a 0x19ec4b6890d1b62) (w 0x2e406b81030cfa 0x1ac3f1800d114a 0x7c0158871005a 0xdec0df402f804e)) (q (w 0xb401782cb114a 0x1401588710c96 0xae009801f004e 0x112016c37b0e75) (w 0x2292017c7ab094e 0x3a24006802d805a 0xbc438802902aa 0x9c00288590fc6)))))) (q (q (q (q (q (w 0xa6009802b003e 0x1043d4868d0005 0xbf425389fd13e6 0xf6443888a50172) (w 0x140978859004a 0x7c01580290026 0x35c3058016804b 0x12541324017865e)) (q (w 0x1ca43be89650952 0x1427882fd063a 0x216444788db0c16 0xae00988b48053) (w 0x2592012c03b004a 0x2cc3948a650036 0x223c46d802505fa 0x6e013860b063a))) (q (q (w 0x7c006893f1149 0xfa40224037804a 0xdc43880310fc6 0x2018c025000a) (w 0x38c0124001803a 0x6c11d8160803b 0x1401f88e7063a 0x9442c80df0062)) (q (w 0x216406f80c28037 0xde018806b004a 0x197c2f0857b02ed 0xee407082a1002a) (w 0x64447f8415121a 0x33ac571867d0cf6 0x61200ac06b01be 0x124425584290b4a)))) (q (q (q (w 0x543e2842f04ea 0xdc25f84d709a2 0x239c44788db004e 0x192c01988d50012) (w 0x6c438801d02a6 0x11440188859000a 0x343a00ac007004a 0x10f41c6841500f2)) (q (w 0x24b4481867d0bbe 0x9c01280df19d6 0x614131403780d6 0x9d432b80210b4e) (w 0x1c0a9864b085e 0x1abc18289a88043 0x135c2688917082a 0x33ac01b867d0d02))) (q (q (w 0xcb419380210f8a 0x1ac46a80150622 0x236c01884510066 0x9442c80df111e) (w 0x9c00488e70c16 0x1400d8871003a 0x5471e88a4802b 0x6c438800911ce)) (q (w 0x94002885901be 0x2c6433d8e96802b 0x6e43887e301b2 0x177c1c684150571) (w 0x23fc005890908ae 0x290400c867d0cf6 0x239c0aa87c500ca 0x6c004864b0046))))) (q (q (q (q (w 0x143f184db01b2 0x236c0188025004e 0x1c52004c015111e 0x15e437980f1015a) (w 0x27f41a484d709a2 0x182c012896514ca 0x37fa005c2fd004e 0xdfc47f86af1c6a)) (q (w 0x2a2c33e868102e2 0x1ac1f88bdd0b9e 0x34c2e740198d46 0xde4206867d020a) (w 0x1ae400c8d390af2 0xbf40058321062e 0x44473860b0162 0xc4012802700d6))) (q (q (w 0x21c414c888f11b6 0x5400280090002 0x2647180018026 0x71c451400b8bd6) (w 0x4601280010016 0x37c06c824b10ad 0x4443780a5019a 0xf4469800b1146)) (q (w 0x9c01280010012 0x211c00b80288003 0x1c466885911b6 0x1040e14009803e) (w 0x23342b7860b0006 0xb2001c0070002 0x1ac01787e307b2 0x2400f88cd0006)))) (q (w 0xac0098007000a 0xd42f3800e8007 0xe001800509e2 0x9c00682c90071) (w 0x2a02001c0030002 0x400f856f0c16 0x344528437119a 0x980070006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h16 h28 h36 h44 h52 h58 h59 h63 h64 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696019 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4007,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1102,(R u101 Z1999 101),(R u122 Z3092 122)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4088,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1256,Z2299,Z3436⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1518,Z2466,Z3645⟩,⟨Z923,Z1729,Z2778,Z3824⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4028,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1142 21),Z2031,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4119,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1364 u28 28) u59 59),(R u14 Z2345 14),Z3500⟩,⟨(R u14 Z677 14),(R u63 Z1562 63),(R (R Z2562 u52 52) u58 58),Z3680⟩,⟨Z962,(R Z1813 u100 100),(R u63 Z2826 63),Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4047 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1190,Z2117,Z3305⟩,⟨⟨(R u14 Z476 14),Z4137,(R u14 Z476 14),(R u14 Z476 14)⟩,Z1427,Z2383,Z3540⟩,⟨Z764,Z1606,(R (R Z2644 u113 113) u123 123),Z3735⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1894 101),(R (R Z2885 u52 52) u64 64),Z3909⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4068,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,Z1217,(R (R Z2217 u105 105) u123 123),Z3328⟩,⟨⟨Z528,Z4159,Z528,Z528⟩,(R u85 Z1487 85),Z2409,Z3575⟩,⟨(R u21 (R u1 Z849 1) 21),Z1656,(R u37 (R u21 Z2710 21) 37),Z3776⟩,⟨(R u85 Z1060 85),(R u101 Z1941 101),(R u57 Z2927 57),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4013,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1107 85),(R u36 Z2016 36),(R Z3103 u123 123)⟩,⟨⟨Z346,Z4093,Z346,Z346⟩,Z1305,Z2329,Z3446⟩,⟨Z618,Z1530,Z2474,Z3654⟩,⟨Z936,(R Z1759 u100 100),Z2795,Z3828⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4034,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1156 85),Z2047,(R Z3208 u125 125)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4124,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1373,(R u14 Z2349 14),Z3508⟩,⟨(R (R u14 Z694 14) u16 16),(R u63 Z1569 63),(R Z2590 u113 113),Z3708⟩,⟨Z971,(R u36 Z1831 36),Z2851,Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4052,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1194,(R (R Z2141 u44 44) u58 58),Z3309⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4142,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,Z1435,(R u63 Z2388 63),Z3547⟩,⟨Z774,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2677,Z3756⟩,⟨Z1029,Z1905,Z2897,Z3962⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4072,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1221,(R (R Z2222 u105 105) u123 123),Z3335⟩,⟨Z550,(R u14 Z1503 14),Z2417,Z3608⟩,⟨Z894,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2736 85) 101),Z3783⟩,⟨(R u85 Z1069 85),(R u37 Z1961 37),(R u122 (R u121 Z2974 121) 122),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4019,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1112 85),(R u36 Z2022 36),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z366,(R Z4098 u60 60),Z366,Z366⟩,(R (R Z1312 u28 28) u58 58),Z2335,Z3456⟩,⟨(R Z644 u5 5),Z1553,Z2484,Z3661⟩,⟨Z944,(R u36 Z1773 36),Z2806,Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4039,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1168 85),(R Z2058 u100 100),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u12 Z463 12),Z4128,(R u12 Z463 12),(R u12 Z463 12)⟩,(R (R Z1389 u89 89) u123 123),Z2369,Z3514⟩,⟨Z735,Z1574,(R (R Z2616 u52 52) u59 59),Z3715⟩,⟨Z983,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2859,Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4057,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1200,Z2170,Z3317⟩,⟨⟨(R u12 Z515 12),Z4148,(R u12 Z515 12),(R u12 Z515 12)⟩,(R Z1446 u76 76),(R u63 Z2394 63),Z3563⟩,⟨Z812,Z1633,Z2684,Z3761⟩,⟨Z1039,(R u37 Z1909 37),Z2908,Z3966⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4076 u60 60),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,Z1226,Z2261,Z3372⟩,⟨Z556,(R u14 Z1510 14),Z2435,Z3615⟩,⟨Z899,(R u101 (R u65 Z1692 65) 101),Z2765,Z3789⟩,⟨(R u21 Z1078 21),(R u37 Z1972 37),(R u122 (R u121 Z2978 121) 122),Z3989⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4024,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1131 21),Z2026,Z3168⟩,⟨⟨Z400,Z4115,Z400,Z400⟩,Z1341,Z2341,Z3488⟩,⟨(R (R Z665 u69 69) u78 78),Z1558,(R u57 Z2490 57),Z3668⟩,⟨Z956,Z1785,(R u63 Z2814 63),Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4043,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,(R u57 Z2070 57),Z3301⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4133,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,Z1421,(R Z2379 u78 78),Z3521⟩,⟨(R Z747 u16 16),Z1585,Z2639,Z3721⟩,⟨Z990,(R u37 (R Z1888 u5 5) 37),Z2875,Z3900⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),(R Z4062 u60 60),(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,Z1205,(R (R Z2194 u44 44) u59 59),Z3322⟩,⟨⟨(R u12 Z519 12),Z4154,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u21 Z1461 21),Z2400,Z3569⟩,⟨(R (R Z825 u76 76) u78 78),Z1643,(R Z2694 u100 100),Z3769⟩,⟨(R u21 Z1046 21),(R u37 Z1915 37),(R u57 Z2923 57),Z3972⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4083,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u57 Z1242 57),(R u37 Z2278 37),Z3427⟩,⟨(R Z560 u76 76),(R u14 Z1514 14),(R (R Z2459 u16 16) u64 64),Z3619⟩,⟨Z903,(R u36 Z1724 36),Z2770,Z3813⟩,⟨(R u21 Z1082 21),(R u101 Z1986 101),(R u122 (R u121 Z2982 121) 122),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4010,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1103 85),(R u101 Z2000 101),(R u122 Z3093 122)⟩,⟨⟨Z331,Z4089,Z331,Z331⟩,Z1288,(R u101 Z2304 101),Z3437⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u14 Z1519 14),Z2468,Z3651⟩,⟨Z925,Z1732,Z2790,Z3825⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4030,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1143 21),Z2035,(R Z3182 u64 64)⟩,⟨⟨(R u1 Z417 1),Z4120,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1365 u28 28) u59 59),Z2346,Z3501⟩,⟨(R u14 Z678 14),(R u63 Z1563 63),(R (R Z2563 u52 52) u58 58),Z3684⟩,⟨Z967,(R Z1814 u100 100),Z2829,Z3876⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4048,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1191,Z2135,Z3306⟩,⟨⟨(R u14 Z478 14),(R Z4138 u60 60),(R u14 Z478 14),(R u14 Z478 14)⟩,Z1429,(R u63 Z2385 63),Z3543⟩,⟨Z771,Z1608,(R (R Z2646 u113 113) u123 123),Z3737⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1895 101),Z2888,Z3911⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4069,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1218,(R Z2218 u105 105),Z3331⟩,⟨⟨Z531,(R Z4162 u60 60),Z531,Z531⟩,(R (R Z1496 u89 89) u125 125),Z2412,Z3577⟩,⟨(R u85 (R u65 Z862 65) 85),Z1657,(R u37 (R u21 Z2716 21) 37),Z3778⟩,⟨(R u85 Z1062 85),Z1958,(R u57 Z2928 57),(R Z3978 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4014,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1109 85),(R u36 Z2017 36),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z349 u69 69),Z4095,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1309 u28 28),Z2330,Z3451⟩,⟨(R u14 Z619 14),Z1537,Z2479,Z3656⟩,⟨Z941,Z1765,Z2797,Z3829⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4035,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1159 85),Z2051,(R u63 Z3227 63)⟩,⟨⟨Z459,Z4125,Z459,Z459⟩,Z1375,Z2356,Z3509⟩,⟨(R (R u14 Z695 14) u16 16),Z1570,Z2594,Z3710⟩,⟨Z972,(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z2854 u127 127),Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4054,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1195,(R Z2142 u58 58),Z3310⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4144,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,Z1438,Z2389,Z3550⟩,⟨Z775,(R (R Z1630 u16 16) u64 64),Z2678,Z3758⟩,⟨Z1036,(R u37 Z1906 37),Z2901,Z3963⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4073,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,Z1222,Z2250,Z3337⟩,⟨Z551,Z1504,Z2421,Z3610⟩,⟨Z896,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2742 85) 101),Z3784⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1969 37),(R u122 (R u121 Z2975 121) 122),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4020,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1128,(R u36 Z2023 36),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z369,Z4099,Z369,Z369⟩,(R Z1313 u58 58),(R u14 Z2336 14),Z3458⟩,⟨Z657,Z1554,Z2485,Z3663⟩,⟨Z945,(R u36 Z1774 36),(R u63 Z2811 63),Z3840⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4040,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1170 85),(R Z2059 u100 100),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u14 Z465 14),Z4129,(R u14 Z465 14),(R u14 Z465 14)⟩,(R (R Z1390 u89 89) u123 123),Z2376,Z3515⟩,⟨Z736,Z1580,(R (R Z2618 u52 52) u59 59),Z3716⟩,⟨Z985,(R u37 Z1873 37),Z2862,Z3884⟩⟩,⟨⟨⟨Z139,Z4058,Z139,Z139⟩,Z1201,Z2188,Z3318⟩,⟨⟨(R u12 Z516 12),Z4150,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u21 Z1449 21),Z2395,Z3564⟩,⟨Z813,Z1635,Z2686,Z3762⟩,⟨Z1040,(R u37 Z1910 37),Z2909,Z3968⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4077,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,Z1227,(R (R Z2271 u76 76) u100 100),Z3375⟩,⟨Z557,Z1511,(R (R Z2456 u44 44) u64 64),Z3616⟩,⟨Z900,(R u101 (R u65 Z1698 65) 101),Z2766,Z3791⟩,⟨(R u21 Z1079 21),(R u37 Z1974 37),(R u122 (R u121 Z2979 121) 122),Z3991⟩⟩⟩,⟨⟨⟨⟨Z35,Z4025,Z35,Z35⟩,(R u21 Z1133 21),(R u36 Z2028 36),Z3178⟩,⟨⟨Z403,Z4116,Z403,Z403⟩,Z1353,(R u14 Z2342 14),Z3491⟩,⟨(R (R Z666 u69 69) u78 78),Z1559,Z2511,Z3670⟩,⟨Z957,Z1791,(R u63 Z2815 63),Z3868⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4044,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1187,(R u57 Z2074 57),Z3302⟩,⟨⟨(R u12 Z473 12),Z4134,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1422,(R Z2380 u78 78),Z3524⟩,⟨(R Z748 u16 16),Z1587,(R (R Z2641 u113 113) u123 123),Z3722⟩,⟨Z992,(R u101 Z1889 101),(R (R Z2880 u52 52) u64 64),Z3901⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4063,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1206,(R (R Z2195 u44 44) u59 59),Z3323⟩,⟨⟨(R u12 Z520 12),(R Z4156 u60 60),(R u12 Z520 12),(R u12 Z520 12)⟩,(R u21 Z1462 21),(R u63 Z2401 63),Z3570⟩,⟨(R u21 (R u1 Z836 1) 21),Z1653,(R Z2696 u100 100),Z3773⟩,⟨(R u21 Z1050 21),Z1931,(R u57 Z2924 57),Z3973⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4084,(R u14 Z262 14),(R u14 Z262 14)⟩,(R u57 Z1245 57),(R u37 Z2285 37),Z3432⟩,⟨(R u12 Z567 12),Z1515,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3620⟩,⟨Z906,(R u36 Z1726 36),Z2771,Z3816⟩,⟨(R u21 Z1083 21),(R u101 Z1987 101),(R u122 Z3089 122),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4011 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1104 85),Z2009,(R u122 Z3094 122)⟩,⟨⟨Z334,Z4090,Z334,Z334⟩,Z1293,(R u101 Z2311 101),Z3439⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u14 Z1520 14),Z2470,Z3652⟩,⟨Z931,Z1737,Z2791,Z3826⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4031 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1144 21),Z2045,(R Z3183 u58 58)⟩,⟨⟨(R u65 Z434 65),(R Z4121 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1366 u28 28) u59 59),(R u14 Z2347 14),Z3505⟩,⟨(R u14 Z681 14),Z1565,(R (R Z2565 u52 52) u58 58),Z3694⟩,⟨Z969,(R u36 Z1819 36),Z2838,Z3877⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4050,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1192,(R (R Z2138 u44 44) u58 58),Z3307⟩,⟨⟨Z479,Z4139,Z479,Z479⟩,Z1431,Z2386,Z3545⟩,⟨Z772,(R (R Z1627 u16 16) u28 28),Z2674,Z3739⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1898 101),Z2893,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4070,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1219,(R (R Z2219 u105 105) u123 123),Z3333⟩,⟨⟨Z532,Z4163,Z532,Z532⟩,Z1500,Z2413,Z3578⟩,⟨(R u85 (R u65 Z868 65) 85),Z1658,(R u37 (R u21 Z2719 21) 37),Z3780⟩,⟨(R u85 Z1065 85),(R u37 Z1959 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4017,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1110 85),Z2019,(R u57 Z3111 57)⟩,⟨⟨(R Z352 u69 69),Z4096,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1310 u28 28) u58 58),Z2332,Z3452⟩,⟨(R u14 Z621 14),Z1541,Z2482,Z3658⟩,⟨Z942,(R u36 Z1770 36),Z2802,Z3830⟩⟩,⟨⟨⟨Z61,Z4036,Z61,Z61⟩,(R u85 Z1166 85),Z2052,(R u63 Z3231 63)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4126,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,Z1384,Z2358,Z3510⟩,⟨(R (R u14 Z697 14) u16 16),(R u63 Z1571 63),Z2606,Z3712⟩,⟨Z980,(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z2856 u127 127),Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4055,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1197,(R (R Z2143 u44 44) u58 58),(R Z3311 u127 127)⟩,⟨⟨Z512,(R Z4145 u60 60),Z512,Z512⟩,(R Z1441 u76 76),(R u63 Z2390 63),Z3551⟩,⟨Z776,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2680,Z3759⟩,⟨Z1037,(R u37 Z1907 37),Z2906,Z3964⟩⟩,⟨⟨⟨Z173,Z4074,Z173,Z173⟩,Z1223,Z2252,Z3339⟩,⟨Z554,(R u14 Z1506 14),Z2426,Z3613⟩,⟨Z897,(R u37 (R u1 Z1677 1) 37),Z2753,Z3786⟩,⟨Z1076,(R u37 Z1970 37),(R u122 (R u121 Z2976 121) 122),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4021,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,(R u36 Z2024 36),Z3158⟩,⟨⟨(R Z378 u16 16),Z4100,(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R Z1314 u28 28) u58 58),(R u14 Z2339 14),Z3460⟩,⟨Z660,Z1556,Z2486,Z3665⟩,⟨Z946,(R u36 Z1775 36),Z2812,Z3854⟩⟩,⟨⟨⟨Z87,Z4041,Z87,Z87⟩,(R u85 Z1171 85),(R Z2060 u100 100),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R Z4130 u60 60),(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,(R (R Z1391 u89 89) u123 123),(R Z2377 u78 78),Z3517⟩,⟨Z737,Z1582,(R (R Z2619 u52 52) u59 59),Z3718⟩,⟨Z988,(R u37 Z1875 37),Z2863,Z3885⟩⟩,⟨⟨⟨Z141,Z4059,Z141,Z141⟩,Z1202,(R (R Z2191 u44 44) u59 59),Z3319⟩,⟨⟨(R u12 Z517 12),(R Z4151 u60 60),(R u12 Z517 12),(R u12 Z517 12)⟩,(R u21 Z1452 21),(R u63 Z2398 63),Z3566⟩,⟨Z823,Z1637,Z2688,Z3763⟩,⟨Z1041,(R u37 Z1912 37),Z2910,Z3970⟩⟩,⟨⟨⟨Z247,Z4081,Z247,Z247⟩,Z1228,(R (R Z2273 u76 76) u100 100),Z3380⟩,⟨Z558,(R u14 Z1512 14),(R (R Z2457 u16 16) u44 44),Z3617⟩,⟨Z901,Z1712,Z2767,Z3792⟩,⟨(R u21 Z1080 21),Z1983,(R u122 (R u121 Z2980 121) 122),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4026,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1140 21),(R u36 Z2029 36),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z405,Z4117,Z405,Z405⟩,Z1358,Z2343,Z3495⟩,⟨(R (R Z668 u69 69) u78 78),(R u63 Z1560 63),Z2541,Z3672⟩,⟨Z959,Z1808,(R u63 Z2823 63),Z3873⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4045,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1188,(R u57 Z2076 57),Z3303⟩,⟨⟨(R u12 Z474 12),Z4135,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1424,(R Z2381 u78 78),Z3525⟩,⟨Z751,Z1591,(R (R Z2642 u113 113) u123 123),Z3724⟩,⟨Z995,(R u101 Z1890 101),(R (R Z2881 u52 52) u64 64),Z3902⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4065,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1213,Z2205,Z3325⟩,⟨⟨(R u12 Z521 12),(R Z4157 u60 60),(R u12 Z521 12),(R u12 Z521 12)⟩,(R u21 Z1467 21),(R u63 Z2402 63),Z3572⟩,⟨(R u21 (R u1 Z842 1) 21),Z1654,(R Z2697 u100 100),Z3774⟩,⟨(R u21 Z1057 21),(R u101 Z1933 101),(R u57 Z2925 57),Z3974⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4086,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1248 57),(R u37 Z2291 37),Z3433⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R u14 Z1516 14),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3635⟩,⟨Z920,(R u36 Z1727 36),Z2776,Z3821⟩,⟨(R u21 Z1085 21),(R u101 Z1995 101),(R u122 Z3090 122),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4012 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1106 85),Z2011,Z3097⟩,⟨⟨Z335,Z4091,Z335,Z335⟩,Z1296,(R (R Z2325 u105 105) u125 125),Z3445⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1527,Z2472,Z3653⟩,⟨Z934,Z1755,Z2794,Z3827⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4032,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1154,Z2046,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4122,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1372,(R u14 Z2348 14),Z3506⟩,⟨(R (R u14 Z693 14) u16 16),(R u63 Z1566 63),(R (R Z2567 u52 52) u58 58),Z3707⟩,⟨Z970,(R u36 Z1822 36),Z2839,Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4051,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1193,(R (R Z2140 u44 44) u58 58),Z3308⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4141,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1433,Z2387,Z3546⟩,⟨Z773,(R (R Z1628 u28 28) u64 64),Z2675,Z3752⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 (R Z1904 u69 69) 101),Z2894,Z3916⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4071,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1220,(R (R Z2220 u105 105) u123 123),Z3334⟩,⟨⟨Z538,(R Z4165 u60 60),Z538,Z538⟩,Z1501,Z2415,Z3579⟩,⟨Z883,Z1659,(R u37 (R u21 Z2720 21) 37),Z3782⟩,⟨(R u85 Z1066 85),(R u37 Z1960 37),(R u122 (R u121 Z2973 121) 122),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4018,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),Z2020,(R u57 Z3112 57)⟩,⟨⟨Z353,(R Z4097 u60 60),Z353,Z353⟩,(R (R Z1311 u28 28) u58 58),(R u14 Z2333 14),Z3454⟩,⟨(R u14 Z622 14),(R Z1551 u78 78),Z2483,Z3660⟩,⟨Z943,(R u36 Z1771 36),Z2804,Z3833⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4037,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1167 85),Z2057,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u12 Z462 12),Z4127,(R u12 Z462 12),(R u12 Z462 12)⟩,(R Z1388 u89 89),Z2366,Z3512⟩,⟨Z724,(R u63 Z1572 63),(R (R Z2615 u52 52) u59 59),Z3713⟩,⟨Z982,(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z2858 u127 127),Z3882⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4056,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1199,(R Z2165 u105 105),(R Z3314 u127 127)⟩,⟨⟨(R u12 Z513 12),Z4146,(R u12 Z513 12),(R u12 Z513 12)⟩,(R Z1444 u76 76),(R u63 Z2392 63),Z3560⟩,⟨Z811,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2682,Z3760⟩,⟨Z1038,(R u37 Z1908 37),Z2907,Z3965⟩⟩,⟨⟨⟨Z179,Z4075,Z179,Z179⟩,Z1225,Z2255,Z3341⟩,⟨Z555,Z1507,(R Z2432 u127 127),Z3614⟩,⟨Z898,(R u37 (R u1 Z1678 1) 37),Z2764,Z3787⟩,⟨(R u21 Z1077 21),(R u37 Z1971 37),(R u122 (R u121 Z2977 121) 122),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4023,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1130 21),Z2025,Z3166⟩,⟨⟨Z388,Z4114,Z388,Z388⟩,(R Z1335 u89 89),Z2340,Z3465⟩,⟨Z663,(R u63 Z1557 63),Z2487,Z3666⟩,⟨Z954,Z1782,Z2813,Z3861⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4042,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1180,(R u57 Z2067 57),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4131,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,(R (R Z1393 u89 89) u123 123),(R Z2378 u78 78),Z3519⟩,⟨Z740,Z1584,Z2630,Z3719⟩,⟨Z989,(R u37 Z1879 37),Z2869,Z3886⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4061,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1203,(R (R Z2193 u44 44) u59 59),Z3321⟩,⟨⟨(R u12 Z518 12),Z4152,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u21 Z1456 21),(R u63 Z2399 63),Z3568⟩,⟨(R (R Z824 u76 76) u78 78),Z1640,Z2691,Z3764⟩,⟨(R u21 Z1044 21),(R u37 Z1913 37),Z2911,Z3971⟩⟩,⟨⟨⟨(R u14 Z258 14),Z4082,(R u14 Z258 14),(R u14 Z258 14)⟩,(R u57 Z1239 57),(R (R Z2275 u76 76) u100 100),Z3395⟩,⟨(R Z559 u76 76),Z1513,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3618⟩,⟨Z902,(R u36 Z1723 36),Z2768,Z3810⟩,⟨(R u21 Z1081 21),(R u101 Z1985 101),(R u122 (R u121 Z2981 121) 122),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4027,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1141 21),(R u36 Z2030 36),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4118,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1363 u28 28) u59 59),(R u14 Z2344 14),Z3496⟩,⟨(R (R Z669 u69 69) u78 78),Z1561,Z2560,Z3677⟩,⟨Z960,Z1811,(R u63 Z2824 63),Z3874⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4046,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1189,(R u57 Z2080 57),Z3304⟩,⟨⟨(R u12 Z475 12),Z4136,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1425,Z2382,Z3528⟩,⟨Z762,Z1596,(R Z2643 u113 113),Z3733⟩,⟨(R Z1010 u28 28),(R u101 Z1891 101),(R (R Z2884 u52 52) u64 64),Z3907⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4066,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1216,Z2214,Z3327⟩,⟨⟨(R u12 Z522 12),Z4158,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u85 Z1481 85),Z2404,Z3574⟩,⟨(R u21 (R u1 Z847 1) 21),Z1655,(R Z2699 u100 100),Z3775⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),(R u57 Z2926 57),Z3975⟩⟩,⟨⟨⟨Z285,Z4087,Z285,Z285⟩,(R u57 Z1251 57),(R u37 Z2296 37),Z3434⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R u14 Z1517 14),Z2465,Z3641⟩,⟨Z921,(R u36 Z1728 36),Z2777,Z3823⟩,⟨(R u21 Z1086 21),(R u101 Z1996 101),(R u122 Z3091 122),Z4004⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
