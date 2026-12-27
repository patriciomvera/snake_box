import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2710907 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3539325) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338427527) (lf 15906480325) (lf 7315693645)) (node (node (lf 918828891648401540) (lf 12214255651) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226791) (lf 1761367) (lf 16443547861)) (node (node (lf 30238650327047) (lf 14228676692) (lf 30238650327047) (lf 30238650327047)) (lf 16711622825) (lf 139103053652125) (lf 3187075)) (node (lf 105014032031887) (lf 1859779) (lf 8634112179769926238370) (lf 3162443))) (node (node (node (lf 11074084997) (lf 116557896908816) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034123428) (lf 16040730831) (lf 7449927727)) (node (node (lf 1187857) (lf 1335403) (lf 1187857) (lf 1187857)) (lf 1466419) (lf 8120967253) (lf 8389615675)) (node (node (lf 17044376608787) (lf 17046683715) (lf 17044376608787) (lf 17044376608787)) (lf 139100905971885) (lf 69825364451415) (lf 3457297)) (node (lf 6509830173) (lf 56630687883271) (lf 9003074085041039229092) (lf 3227993))) (node (node (node (lf 9597689991) (lf 13087506460) (lf 9597689991) (lf 9597689991)) (lf 1417261) (lf 14027448465) (lf 7449747505)) (node (node (lf 10403094675) (lf 15436415078) (lf 10403094675) (lf 10403094675)) (lf 1387137825643986964) (lf 9224371956933029675162) (lf 141304224653501)) (node (node (lf 51129237069845) (lf 136353804124246) (lf 51129237069845) (lf 51129237069845)) (lf 8523341871) (lf 122610245099679) (lf 3227943)) (node (lf 417827) (lf 15638077637) (lf 1071984270166999238) (lf 3359079))) (node (node (node (lf 11342520453) (lf 10603749406) (lf 11342520453) (lf 11342520453)) (lf 8707709976289488437388) (lf 8043744303020015894674) (lf 2007251)) (node (node (lf 99516339626131) (lf 136351522422836) (lf 99516339626131) (lf 99516339626131)) (lf 1396149973036613654) (lf 105181121531399715726917660) (lf 141304358887615)) (node (node (lf 6936696433977169445004) (lf 15772467302) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1144019321196232862) (lf 12986944728738600452128) (lf 3424567)) (node (lf 125905692565637) (lf 1794243) (lf 16712016101) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (lf 8486322024707295297670) (lf 15906480269) (lf 68726792429645)) (node (node (lf 43432789811215) (lf 1597603) (lf 43432789811215) (lf 43432789811215)) (lf 16040583343) (lf 5839052823) (lf 25233924200)) (node (node (lf 10256777031044682629126) (lf 15033983072) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12819341499) (lf 9298167940976811278492) (lf 3260675)) (node (lf 8191210140627843104910) (lf 14295867589) (lf 59930162274341) (lf 3293515))) (node (node (node (lf 13221601413) (lf 126453501706256) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034107016) (lf 13893165199) (lf 69826438291503)) (node (node (lf 114908697043081) (lf 16912449571) (lf 114908697043081) (lf 114908697043081)) (lf 3959873587) (lf 1794139) (lf 16980599003)) (node (node (lf 87421711769747) (lf 125358553464916) (lf 87421711769747) (lf 87421711769747)) (lf 1135011022429913260) (lf 69825364418591) (lf 3162395)) (node (lf 123705863954589) (lf 13893165191) (lf 9003074085041038983332) (lf 3375457))) (node (node (node (lf 13355835527) (lf 125354795368476) (lf 13355835527) (lf 13355835527)) (lf 7315234853) (lf 123709085556881) (lf 1657385143260479536)) (node (node (lf 14161240211) (lf 16912810108) (lf 14161240211) (lf 14161240211)) (lf 103915996881045) (lf 68725718605909) (lf 9445872513900345131196)) (node (node (lf 10478164982626875817996) (lf 126458870415456) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 69823216672815) (lf 140202699579551) (lf 3244331)) (node (lf 1466531) (lf 114362498449544) (lf 1071983720075411622) (lf 3539303))) (node (node (node (lf 1187977) (lf 123155906297886) (lf 1187977) (lf 1187977)) (lf 7449485359) (lf 6241820693) (lf 2056371)) (node (node (lf 12147990677) (lf 13087719478) (lf 12147990677) (lf 12147990677)) (lf 101167352135846) (lf 139103053766869) (lf 1153061709118423230)) (node (node (lf 8117414157133615890572) (lf 16643981419) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 21475344416) (lf 123710025113761) (lf 3522875)) (node (lf 8412526040113556504708) (lf 5436448837) (lf 1117020816129425576) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 86871082516496) (lf 1335443) (lf 1335443)) (lf 128104984289447) (lf 6376005711) (lf 139104127590573)) (node (node (lf 113809185431687) (lf 14362632278) (lf 113809185431687) (lf 113809185431687)) (lf 401455) (lf 122060220809414) (lf 140754200461544)) (node (node (lf 12416458889) (lf 15436636262) (lf 12416458889) (lf 12416458889)) (lf 16845889723) (lf 69825498701915) (lf 3416479)) (node (lf 18144022470673) (lf 14295801989) (lf 130307766132963) (lf 3391829))) (node (node (node (lf 7231862348606289805445) (lf 139647641436176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532077) (lf 8781650092566125265038) (lf 131407143362735)) (node (node (lf 7674638247921714299016) (lf 12080971828) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12148170899) (lf 104576584825608357357961242) (lf 16846119099)) (node (node (lf 102815008776339) (lf 136353669906516) (lf 102815008776339) (lf 102815008776339)) (lf 1564735) (lf 123710025195679) (lf 3490077)) (node (lf 10805813393) (lf 118211393151111) (lf 13208364209916567371814) (lf 3514795))) (node (node (node (lf 9731907719) (lf 136349911810076) (lf 9731907719) (lf 9731907719)) (lf 11879686285) (lf 6107619411) (lf 1007715)) (node (node (lf 46732801122323) (lf 13087703092) (lf 46732801122323) (lf 46732801122323)) (lf 9002839869819446395028) (lf 53332555767837) (lf 9445872510601273245884)) (node (node (lf 121506572230805) (lf 138553498501216) (lf 121506572230805) (lf 121506572230805)) (lf 140200551866527) (lf 9371954918371161129118) (lf 3375413)) (node (lf 55528894275589) (lf 127557309071496) (lf 8121032807) (lf 3375473))) (node (node (node (lf 24740957921293) (lf 15771877406) (lf 24740957921293) (lf 24740957921293)) (lf 4228243471) (lf 121510330785941) (lf 1126034062429536434)) (node (node (lf 14295670933) (lf 125356540198966) (lf 14295670933) (lf 14295670933)) (lf 12416639157) (lf 139103322218709) (lf 141304359002337)) (node (node (lf 52228882882575) (lf 17046683755) (lf 52228882882575) (lf 52228882882575)) (lf 1597507) (lf 141302345375905) (lf 3440961)) (node (lf 10846928735012479320070) (lf 7315497029) (lf 876643) (lf 3187075)))) (node (node (node (node (lf 4630618117) (lf 98965710602256) (lf 4630618117) (lf 4630618117)) (lf 128105521160357) (lf 7449862223) (lf 1135037413930401964)) (node (node (lf 113810124955783) (lf 15302156388) (lf 113810124955783) (lf 113810124955783)) (lf 97318524493969) (lf 122060220809414) (lf 1153058410180968632)) (node (node (lf 12349243528) (lf 16643981379) (lf 12349243528) (lf 12349243528)) (lf 103916399665309) (lf 53332690001951) (lf 3383707)) (node (lf 53328528793617) (lf 125908377182341) (lf 130307766132933) (lf 3424599))) (node (node (node (lf 4764852231) (lf 11275567132) (lf 4764852231) (lf 4764852231)) (lf 1925295) (lf 53331750395921) (lf 1144045712696787118)) (node (node (lf 1543675923) (lf 14228455508) (lf 1543675923) (lf 1543675923)) (lf 6863008549520194945170) (lf 14967070931) (lf 208915598884972)) (node (node (lf 981886983952629915) (lf 125358687682646) (lf 981886983952629915) (lf 981886983952629915)) (lf 4228309039) (lf 140202833862863) (lf 3178789)) (node (lf 1008894837821505680) (lf 14027382981) (lf 13208364209366475784230) (lf 3424613))) (node (node (node (lf 1122439) (lf 10940039198) (lf 1122439) (lf 1122439)) (lf 15906218149) (lf 14295916691) (lf 679987)) (node (node (lf 10182981046450943836164) (lf 125356405981236) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11437260579116744491030) (lf 68725718556749) (lf 1720444884831944766)) (node (node (lf 121506840682645) (lf 136354743648356) (lf 121506840682645) (lf 121506840682645)) (lf 140200551768223) (lf 53332690051153) (lf 3506485)) (node (lf 125905692598437) (lf 1794253) (lf 128108608659625) (lf 3482023))) (node (node (node (lf 95118293082253) (lf 1376291) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 990909030104334484) (lf 16712114357)) (node (node (lf 7822230220957683957892) (lf 136351656640566) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16711622839) (lf 139103322218653) (lf 141304291885280)) (node (node (lf 105014166282395) (lf 139654889193596) (lf 105014166282395) (lf 105014166282395)) (lf 811075) (lf 1153045214564843680) (lf 3547567)) (node (lf 127005338443943) (lf 14832771277) (lf 1925347) (lf 3416479))))) (node (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (lf 127005875298439) (lf 13758931085) (lf 7315693613)) (node (node (lf 918828892453707908) (lf 12215148598) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745419407) (lf 5839151127) (lf 16443547829)) (node (node (lf 47830836371463) (lf 14362001475) (lf 47830836371463) (lf 47830836371463)) (lf 1116994424628740264) (lf 9298167940976811344076) (lf 3195139)) (node (lf 855771900802187406) (lf 1613893) (lf 1876069) (lf 3195211))) (node (node (node (lf 13221568645) (lf 117657408552976) (lf 13221568645) (lf 13221568645)) (lf 8560081976655523119240) (lf 14027448463) (lf 8523735119)) (node (node (lf 82209907429036952849072140) (lf 1925283) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3691421747) (lf 189122443133012) (lf 8523833435)) (node (node (lf 32437673631771) (lf 17047249022) (lf 32437673631771) (lf 32437673631771)) (lf 139100905971869) (lf 69825364451359) (lf 3490067)) (node (lf 6509830161) (lf 12027664488512300269574) (lf 8707908163813707907236) (lf 3359067))) (node (node (node (lf 11208302727) (lf 116558702215196) (lf 11208302727) (lf 11208302727)) (lf 3288703013) (lf 123709085573265) (lf 7315726385)) (node (node (lf 12013707411) (lf 1376363) (lf 12013707411) (lf 12013707411)) (lf 1387137825643986964) (lf 1810525) (lf 141304224522429)) (node (node (lf 51129505521685) (lf 138552827412566) (lf 51129505521685) (lf 51129505521685)) (lf 8523341855) (lf 140202699612319) (lf 3309863)) (node (lf 811043) (lf 15637979273) (lf 1071984270166999206) (lf 3408231))) (node (node (node (lf 1122437) (lf 13087522846) (lf 1122437) (lf 1122437)) (lf 1433647) (lf 1744981) (lf 2007219)) (node (node (lf 117108525670547) (lf 138550545711156) (lf 117108525670547) (lf 117108525670547)) (lf 11437260579116744491030) (lf 123709890978005) (lf 141304358756543)) (node (node (lf 8117288054694580748428) (lf 136354877866086) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1144019320927797406) (lf 141302345490653) (lf 3473719)) (node (lf 125906229436549) (lf 1925339) (lf 136904835899561) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (lf 128104447402149) (lf 8707854109071898083468) (lf 68726792429613)) (node (node (lf 9961593105863934074886) (lf 14227767331) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16040452239) (lf 52232641372183) (lf 141303956283625)) (node (node (lf 10805747849) (lf 15301640259) (lf 10805747849) (lf 10805747849)) (lf 12685107355) (lf 9298167940976408625308) (lf 3293443)) (node (lf 999903581619609742) (lf 15369609413) (lf 13134568226422340206660) (lf 3342667))) (node (node (node (lf 11074183301) (lf 15771762704) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318609442) (lf 16040845519) (lf 110621361574202983892762670)) (node (node (lf 114910844690577) (lf 16912769148) (lf 114910844690577) (lf 114910844690577)) (lf 3691405331) (lf 6376104027) (lf 16980598971)) (node (node (lf 102815008792731) (lf 126458065109076) (lf 102815008792731) (lf 102815008792731)) (lf 1135011022429913244) (lf 69825364353055) (lf 3326235)) (node (lf 10805829777) (lf 15503909063) (lf 1892455) (lf 3408225))) (node (node (node (lf 13356032135) (lf 126454307012636) (lf 13356032135) (lf 13356032135)) (lf 7315234829) (lf 15101206673) (lf 1657385143260282928)) (node (node (lf 945853788618653843) (lf 17047027838) (lf 945853788618653843) (lf 945853788618653843)) (lf 6936804533563976614036) (lf 68725718605853) (lf 9445872513900345000124)) (node (node (lf 10478164982626875768844) (lf 15033262176) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 69823216672799) (lf 140202699514015) (lf 3309867)) (node (lf 1859747) (lf 1044949476048404616) (lf 1908841) (lf 3309933))) (node (node (node (lf 11342585993) (lf 125354929586206) (lf 11342585993) (lf 11342585993)) (lf 4228243495) (lf 5704818709) (lf 1859795)) (node (node (lf 14295474325) (lf 116560447045686) (lf 14295474325) (lf 14295474325)) (lf 104465954168998) (lf 121510733455517) (lf 1153061708313116862)) (node (node (lf 1302559) (lf 16644923512) (lf 1302559) (lf 1302559)) (lf 175926021586976) (lf 141302345490593) (lf 3350935)) (node (lf 1368103) (lf 6241787981) (lf 1925227) (lf 3473785)))) (node (node (node (node (lf 1597587) (lf 9663963152) (lf 1597587) (lf 1597587)) (lf 128105521160359) (lf 7449747535) (lf 130307497500845)) (node (node (lf 96217938927759) (lf 15033172003) (lf 96217938927759) (lf 96217938927759)) (lf 3288702993) (lf 14899929298) (lf 140754200461496)) (node (node (lf 101165808386184) (lf 1925187) (lf 101165808386184) (lf 101165808386184)) (lf 12550824091) (lf 53332690034719) (lf 3449251)) (node (lf 2214846493) (lf 15369543813) (lf 128108474425541) (lf 3424597))) (node (node (node (lf 1105927) (lf 86871887822876) (lf 1105927) (lf 1105927)) (lf 1925293) (lf 1712209) (lf 140203773255855)) (node (node (lf 7674638256168252850316) (lf 12215189558) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550856883) (lf 14967087323) (lf 9372081034554964132026)) (node (node (lf 120407194820755) (lf 138552693194836) (lf 120407194820755) (lf 120407194820755)) (lf 4228341815) (lf 123710025162959) (lf 3522845)) (node (lf 15100813469) (lf 127007486173319) (lf 108202919607636519910162470) (lf 3539297))) (node (node (node (lf 92918464454791) (lf 138548935098396) (lf 92918464454791) (lf 92918464454791)) (lf 15906250925) (lf 102157552558725185994768402) (lf 1007699)) (node (node (lf 29139004465157) (lf 116560312827956) (lf 29139004465157) (lf 29139004465157)) (lf 9002857884217955877012) (lf 68725987057741) (lf 2089087)) (node (node (lf 103914386186381) (lf 139653010145376) (lf 103914386186381) (lf 103914386186381)) (lf 105015642808479) (lf 9371954918370892693662) (lf 3391797)) (node (lf 10773132750418740527108) (lf 12175328519692063703106) (lf 8121032805) (lf 3408241))) (node (node (node (lf 42333143965709) (lf 136350046027806) (lf 42333143965709) (lf 42333143965709)) (lf 7449600047) (lf 117112149942421) (lf 16980582645)) (node (node (lf 117108525670533) (lf 126456051843126) (lf 117108525670533) (lf 117108525670533)) (lf 136901614297269) (lf 123709890928797) (lf 141304358969569)) (node (node (lf 86441664369572614550798358) (lf 17047576702) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 565315) (lf 1153045214564942032) (lf 3473729)) (node (lf 10847144907794593103878) (lf 5167947789) (lf 1007723) (lf 3219847)))) (node (node (node (node (lf 2483200005) (lf 100065222246416) (lf 2483200005) (lf 2483200005)) (lf 128105521225897) (lf 7449731087) (lf 1957999)) (node (node (lf 927837190414786694) (lf 15435874339) (lf 927837190414786694) (lf 927837190414786694)) (lf 97318390276241) (lf 6510272597) (lf 2056315)) (node (node (lf 12349341832) (lf 16644595832) (lf 12349341832) (lf 12349341832)) (lf 139100906021045) (lf 69825498701903) (lf 3178761)) (node (lf 6509830175) (lf 8412670172895966150788) (lf 128108474179749) (lf 3490135))) (node (node (node (lf 2617434119) (lf 98966515908636) (lf 2617434119) (lf 2617434119)) (lf 1532067) (lf 6510223377) (lf 7449976881)) (node (node (lf 1812111379) (lf 14362673238) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 14967070875) (lf 208915598884956)) (node (node (lf 981886983818403986) (lf 126458199326806) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228309023) (lf 123710025097375) (lf 3227941)) (node (lf 1335331) (lf 15637995717) (lf 131407277777095) (lf 3457381))) (node (node (node (lf 11342520455) (lf 11275583518) (lf 11342520455) (lf 11342520455)) (lf 12684992653) (lf 14698602707) (lf 1666398938913718322)) (node (node (lf 10537312403) (lf 126455917625396) (lf 10537312403) (lf 10537312403)) (lf 1396149973036711974) (lf 51132995575837) (lf 1720444884026638398)) (node (node (lf 121508719763613) (lf 138553766936676) (lf 121508719763613) (lf 121508719763613)) (lf 860289795624386718) (lf 6510338129) (lf 3522869)) (node (lf 99517145063557) (lf 1695939) (lf 16712016103) (lf 3539313))) (node (node (node (lf 112710479126669) (lf 1376419) (lf 112710479126669) (lf 112710479126669)) (lf 12819243183) (lf 1098999269653364884) (lf 16980549861)) (node (node (lf 30238650327059) (lf 138550679928886) (lf 30238650327059) (lf 30238650327059)) (lf 12416622761) (lf 139103053717709) (lf 141304291852512)) (node (lf 122606352326811) (lf 1614019) (lf 1153045214430625952) (lf 3211591)) (node (lf 100616656707719) (lf 15906513101) (lf 2056427) (lf 3441021))))) (node (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (lf 6715398561535624495238) (lf 15906611405) (lf 8389501005)) (node (node (lf 1171471) (lf 1597475) (lf 1171471) (lf 1171471)) (lf 16040452263) (lf 6376054855) (lf 16443416757)) (node (node (lf 47832447049751) (lf 14362894422) (lf 47832447049751) (lf 47832447049751)) (lf 4228341787) (lf 8265136760400524181660) (lf 3227907)) (node (lf 999887088878043278) (lf 55531042086981) (lf 59930162520101) (lf 3244363))) (node (node (node (lf 10000375941) (lf 123154966773776) (lf 10000375941) (lf 10000375941)) (lf 8560118005452542083208) (lf 14966972615) (lf 8523735087)) (node (node (lf 82209907429036952849072136) (lf 16643981347) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3959857203) (lf 189124053745748) (lf 8523833403)) (node (node (lf 50029859676187) (lf 117661971955796) (lf 50029859676187) (lf 50029859676187)) (lf 139100905906333) (lf 69825364418639) (lf 3178773)) (node (lf 10805829789) (lf 14430101703) (lf 9003056068993060733092) (lf 3277149))) (node (node (node (lf 13355786375) (lf 117658213859356) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 15101206733) (lf 7315529777)) (node (node (lf 14161191059) (lf 1925288) (lf 14161191059) (lf 14161191059)) (lf 169328347742228) (lf 53332555817045) (lf 139104127525053)) (node (node (lf 51129237020685) (lf 139652339056726) (lf 51129237020685) (lf 51129237020685)) (lf 69823216705591) (lf 140202699579599) (lf 3162411)) (node (lf 1351843) (lf 15638077577) (lf 1044962122311188646) (lf 3424615))) (node (node (node (lf 11342520453) (lf 116558836432926) (lf 11342520453) (lf 11342520453)) (lf 3288719399) (lf 5704933445) (lf 2056419)) (node (node (lf 117110136283283) (lf 139650057355316) (lf 117110136283283) (lf 117110136283283)) (lf 855785096552530086) (lf 139103322218715) (lf 1153061709118554334)) (node (node (lf 8117414157133615939732) (lf 138553901154406) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 175926021586976) (lf 123710025212065) (lf 3506487)) (node (lf 6641602578041397330052) (lf 1053962173398220994) (lf 15638241449) (lf 3408249)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (lf 101716705222823) (lf 1695823) (lf 110016824868412175078228012)) (node (node (lf 87420906365063) (lf 14228414548) (lf 87420906365063) (lf 87420906365063)) (lf 1450033) (lf 12617996332616565440534) (lf 141303956283577)) (node (node (lf 12416458901) (lf 15302418532) (lf 12416458901) (lf 12416458901)) (lf 12819325107) (lf 1826911) (lf 3326211)) (node (lf 999903581552459918) (lf 13758931077) (lf 13134568226422340206628) (lf 3211601))) (node (node (node (lf 13221666949) (lf 136349106503696) (lf 13221666949) (lf 13221666949)) (lf 1433773) (lf 14966972559) (lf 140203773452495)) (node (node (lf 6493974569610265067656) (lf 17046683683) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282405043) (lf 6376087635) (lf 17114816731)) (node (node (lf 120407194837147) (lf 14227955796) (lf 120407194837147) (lf 120407194837147)) (lf 1135011022429847708) (lf 123710025195735) (lf 3391773)) (node (lf 15100813471) (lf 14430036103) (lf 61029942616103) (lf 3473761))) (node (node (node (lf 891803995215036551) (lf 10469859356) (lf 891803995215036551) (lf 891803995215036551)) (lf 11879686309) (lf 1008921229322190992) (lf 1657385142991847472)) (node (node (lf 1220629) (lf 100067638165556) (lf 1220629) (lf 1220629)) (lf 9002857885867424759972) (lf 53332555767885) (lf 9445872513899808129212)) (node (node (lf 88521223397525) (lf 15772418144) (lf 88521223397525) (lf 88521223397525)) (lf 105015911309471) (lf 8265145767599913156766) (lf 3326251)) (node (lf 1351717) (lf 127556637982856) (lf 7047274597) (lf 3285391))) (node (node (node (lf 1384585) (lf 126454441230366) (lf 1384585) (lf 1384585)) (lf 3154436111) (lf 51132995510293) (lf 1859763)) (node (node (lf 12147925125) (lf 117659958689846) (lf 12147925125) (lf 12147925125)) (lf 104465887019174) (lf 139103053766813) (lf 1148555359906676926)) (node (node (lf 52229017165851) (lf 16912449643) (lf 52229017165851) (lf 52229017165851)) (lf 175926021586976) (lf 123709890896033) (lf 3375425)) (node (lf 56628540203047) (lf 7315529805) (lf 893035) (lf 3506553)))) (node (node (node (node (lf 873787397950718084) (lf 10939924496) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716705222821) (lf 6375989319) (lf 139104127393965)) (node (node (lf 113810124972175) (lf 15033720928) (lf 113810124972175) (lf 113810124972175)) (lf 401453) (lf 14430126278) (lf 136905574121656)) (node (node (lf 10738630792) (lf 1597547) (lf 10738630792) (lf 10738630792)) (lf 16845856923) (lf 53332690001999) (lf 3514795)) (node (lf 53328528793629) (lf 125908377247941) (lf 130307497681093) (lf 3490133))) (node (node (node (lf 1006706695) (lf 10469269532) (lf 1006706695) (lf 1006706695)) (lf 1433763) (lf 6510223439) (lf 1144045712696983758)) (node (node (lf 7674638256168252850312) (lf 1376323) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282388627) (lf 16846135515) (lf 2072701)) (node (node (lf 837756402579759250) (lf 139652204838996) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228341791) (lf 140202833862871) (lf 3359007)) (node (lf 123705863938193) (lf 127008023044231) (lf 13208337187768711561254) (lf 3375461))) (node (node (node (lf 9731907719) (lf 139648446742556) (lf 9731907719) (lf 9731907719)) (lf 12684992677) (lf 14430150867) (lf 1007667)) (node (node (lf 46732801187861) (lf 117659824472116) (lf 46732801187861) (lf 46732801187861)) (lf 9002857885867424645268) (lf 53332555702301) (lf 1720444884832075870)) (node (node (lf 121508719730843) (lf 126459138850916) (lf 121508719730843) (lf 121508719730843)) (lf 140200551833775) (lf 9371950412022486253726) (lf 3424565)) (node (lf 10773348923200854310916) (lf 1695949) (lf 136904835916005) (lf 3441009))) (node (node (node (lf 9887797121270329483268) (lf 138549069316126) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449468943) (lf 121510330671253) (lf 16712114405)) (node (node (lf 117110136348821) (lf 12214689846) (lf 117110136348821) (lf 117110136348821)) (lf 12416639145) (lf 139103322218701) (lf 141304224751841)) (node (node (lf 86441664369572614550798350) (lf 138555109113976) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 581699) (lf 1013431976714698912) (lf 3506497)) (node (lf 100617059377319) (lf 7315628109) (lf 1941739) (lf 3375485)))) (node (node (node (node (lf 4630814725) (lf 9664225296) (lf 4630814725) (lf 4630814725)) (lf 128104984289417) (lf 14027448519) (lf 8523735143)) (node (node (lf 927837191354318991) (lf 15436374118) (lf 927837191354318991) (lf 927837191354318991)) (lf 97318457409704) (lf 8120885333) (lf 8523849851)) (node (node (lf 101165808386184) (lf 16912449603) (lf 101165808386184) (lf 101165808386184)) (lf 139100906021021) (lf 53332689936415) (lf 3293453)) (node (lf 2214830097) (lf 1630279) (lf 130307497435301) (lf 3539287))) (node (node (node (lf 4764917767) (lf 100066027552796) (lf 4764917767) (lf 4764917767)) (lf 1925307) (lf 12396644407632502292496) (lf 7449944145)) (node (node (lf 5570207763) (lf 15033761888) (lf 5570207763) (lf 5570207763)) (lf 169328347856932) (lf 14698569883) (lf 208915598770268)) (node (node (lf 981886983952621714) (lf 14362173526) (lf 981886983952621714) (lf 981886983952621714)) (lf 8523341879) (lf 140202833862815) (lf 3309861)) (node (lf 303139) (lf 13356277897) (lf 128108608413863) (lf 3506533))) (node (node (node (lf 9731907717) (lf 98966650126366) (lf 9731907717) (lf 9731907717)) (lf 15906349229) (lf 14430134419) (lf 2056437)) (node (node (lf 12147925139) (lf 12080472116) (lf 12147925139) (lf 12147925139)) (lf 1396149973036711958) (lf 68725718556701) (lf 141304358985967)) (node (node (lf 121506572181645) (lf 139653278580836) (lf 121506572181645) (lf 121506572181645)) (lf 1144019321196298414) (lf 6510338081) (lf 3359031)) (node (lf 125906229469349) (lf 1794255) (lf 136904835915945) (lf 3359091))) (node (node (node (lf 112711552868493) (lf 12080021539) (lf 112711552868493) (lf 112711552868493)) (lf 11879702671) (lf 1098995421161226388) (lf 16980549845)) (node (node (lf 47830836371475) (lf 139650191573046) (lf 47830836371475) (lf 47830836371475)) (lf 136901614280873) (lf 121510330736797) (lf 141304157634784)) (node (lf 122606352326799) (lf 1630403) (lf 6913040483) (lf 3227975)) (node (lf 127005875314855) (lf 14027432077) (lf 1941613) (lf 3473789))))) (node (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (lf 8486285992611741450374) (lf 14832738445) (lf 8389500973)) (node (node (lf 25840603766799) (lf 1335363) (lf 25840603766799) (lf 25840603766799)) (lf 12819226767) (lf 6376054807) (lf 2039929)) (node (node (lf 47832446984199) (lf 15033172035) (lf 47832446984199) (lf 47832446984199)) (lf 11585104751532957909018) (lf 9298167940976811344028) (lf 3252619)) (node (lf 999903581619609754) (lf 55531042021381) (lf 59930430971941) (lf 3260747))) (node (node (node (lf 11074117765) (lf 125353990062096) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034123400) (lf 16040714439) (lf 69826438291535)) (node (node (lf 82209907429036952849055752) (lf 16644333688) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3557187603) (lf 189124053827670) (lf 17114833147)) (node (node (lf 10404369013426366930962) (lf 123159530176596) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 851282596235411612) (lf 52232641437727) (lf 3277079)) (node (lf 88521357631633) (lf 15503843527) (lf 9003074083391570215076) (lf 3318163))) (node (node (node (lf 11208351879) (lf 123155772080156) (lf 11208351879) (lf 11208351879)) (lf 3020201997) (lf 14027432081) (lf 1657385143260479568)) (node (node (lf 12013756563) (lf 16644374648) (lf 12013756563) (lf 12013756563)) (lf 103916265447573) (lf 68725987057755) (lf 9445872513900345131228)) (node (node (lf 10478164982626875818004) (lf 125359358771296) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 69823216705567) (lf 122609976598687) (lf 3195179)) (node (lf 1368227) (lf 127557309087940) (lf 1071984270166769830) (lf 3457383))) (node (node (node (lf 11342585993) (lf 117658348077086) (lf 11342585993) (lf 11342585993)) (lf 4228259887) (lf 6241820741) (lf 2056403)) (node (node (lf 10537312389) (lf 12214362166) (lf 10537312389) (lf 10537312389)) (lf 104465954169010) (lf 123709890977949) (lf 1153061709118554302)) (node (node (lf 8117414157133615939724) (lf 139653412798566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 21475344432) (lf 141302345490641) (lf 3522871)) (node (lf 8412490009117514285188) (lf 1679437) (lf 16712016041) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 85771570872336) (lf 1597575) (lf 1597575)) (lf 97318121824393) (lf 5436465223) (lf 139104127590605)) (node (node (lf 96216999387271) (lf 14362001443) (lf 96216999387271) (lf 96216999387271)) (lf 3288719377) (lf 122609976631495) (lf 141303956185273)) (node (node (lf 12416360585) (lf 15435874371) (lf 12416360585) (lf 12416360585)) (lf 12819325083) (lf 53332690034775) (lf 3350935)) (node (lf 1318945) (lf 15369674949) (lf 13134550210374361710628) (lf 3277139))) (node (node (node (lf 13221798021) (lf 138548129792016) (lf 13221798021) (lf 13221798021)) (lf 1417379) (lf 16040714383) (lf 140203773452463)) (node (node (lf 7674566190327676371080) (lf 17046986878) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550840499) (lf 8255168603) (lf 17114816699)) (node (node (lf 120407060603027) (lf 15772319828) (lf 120407060603027) (lf 120407060603027)) (lf 1135011022027194524) (lf 140202833862875) (lf 3440925)) (node (lf 123705863954577) (lf 15503777927) (lf 13208364209916567371846) (lf 3490145))) (node (node (node (lf 145136138895364) (lf 15771861020) (lf 145136138895364) (lf 145136138895364)) (lf 12685025453) (lf 5839167571) (lf 1657384043480219696)) (node (node (lf 29139004465171) (lf 12080144436) (lf 29139004465171) (lf 29139004465171)) (lf 9002857885867424759956) (lf 68725987057749) (lf 9335178535360133824700)) (node (node (lf 103914654638235) (lf 136354475212896) (lf 103914654638235) (lf 103914654638235)) (lf 140200551866551) (lf 9371954918371161194654) (lf 3457327)) (node (lf 55528894341157) (lf 127557309087880) (lf 66527500755045) (lf 3342703))) (node (node (node (lf 1155085) (lf 10604077086) (lf 1155085) (lf 1155085)) (lf 7449468967) (lf 12544200348022960848916) (lf 1728691)) (node (node (lf 14295408773) (lf 123157516910646) (lf 14295408773) (lf 14295408773)) (lf 101717107974313) (lf 123709890928845) (lf 141304359002361)) (node (node (lf 52229017165847) (lf 16913358972) (lf 52229017165847) (lf 52229017165847)) (lf 21475229728) (lf 141302345474209) (lf 3408193)) (node (lf 56628540137479) (lf 6241755205) (lf 909419) (lf 3539321)))) (node (node (node (node (lf 872488965) (lf 11275468816) (lf 872488965) (lf 872488965)) (lf 101716168319113) (lf 5302181903) (lf 1067481769849749676)) (node (node (lf 96217938911367) (lf 15301640227) (lf 96217938911367) (lf 96217938911367)) (lf 401425) (lf 14899929286) (lf 140754200363192)) (node (node (lf 12349341844) (lf 1925315) (lf 12349341844) (lf 12349341844)) (lf 9224227824150620029082) (lf 69825498701911) (lf 3547567)) (node (lf 2214846481) (lf 125907840311429) (lf 130307497681061) (lf 3359063))) (node (node (node (lf 1543626759) (lf 10940022812) (lf 1543626759) (lf 1543626759)) (lf 1532079) (lf 6510223437) (lf 1076488969238724782)) (node (node (lf 7674638256168252833928) (lf 1597608) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824083) (lf 14832853147) (lf 1711436586065690716)) (node (node (lf 981871590655615122) (lf 123159664394326) (lf 981871590655615122) (lf 981871590655615122)) (lf 8523341883) (lf 123710025162911) (lf 3522847)) (node (lf 15100813457) (lf 8486466157489704943750) (lf 13208364209916567142438) (lf 3391845))) (node (node (node (lf 11342520455) (lf 10603487262) (lf 11342520455) (lf 11342520455)) (lf 11611185293) (lf 14698586323) (lf 811059)) (node (node (lf 46732801122309) (lf 123157382692916) (lf 46732801122309) (lf 46732801122309)) (lf 1499191) (lf 68725987057693) (lf 1720444884832075838)) (node (node (lf 103914654638229) (lf 15772450916) (lf 103914654638229) (lf 103914654638229)) (lf 140200551833759) (lf 1843297) (lf 3473717)) (node (lf 99517413531813) (lf 1679555) (lf 15638257893) (lf 3457393))) (node (node (node (lf 86321394720901) (lf 139648580960286) (lf 86321394720901) (lf 86321394720901)) (lf 91277957943850287122137102) (lf 1098999269653364932) (lf 16712114389)) (node (node (lf 117110136283269) (lf 15772074038) (lf 117110136283269) (lf 117110136283269)) (lf 136901614297257) (lf 123709890863261) (lf 141304291885304)) (node (node (lf 86441664369572614550765582) (lf 139654620758136) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 680003) (lf 1153045214564941984) (lf 3522881)) (node (lf 96218610196615) (lf 14027432133) (lf 1958123) (lf 3391869)))) (node (node (node (node (lf 10000343173) (lf 13087408144) (lf 10000343173) (lf 10000343173)) (lf 6789194545579406164104) (lf 14966989007) (lf 7449927759)) (node (node (lf 927837191354310790) (lf 1925155) (lf 927837191354310790) (lf 927837191354310790)) (lf 97318457409680) (lf 8120967255) (lf 8389615707)) (node (node (lf 1269787) (lf 16913031292) (lf 1269787) (lf 1269787)) (lf 103915996946589) (lf 69825498701855) (lf 3244303)) (node (lf 53328528777233) (lf 56630687948871) (lf 9003074085041039229124) (lf 3178841))) (node (node (node (lf 4765048839) (lf 10469531676) (lf 4765048839) (lf 4765048839)) (lf 1053944579064430754) (lf 15101206735) (lf 7449944113)) (node (node (lf 82814444134824463330082835) (lf 15302197348) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 169328347856916) (lf 16846119067) (lf 141304224653533)) (node (node (lf 1286173) (lf 15772336214) (lf 1286173) (lf 1286173)) (lf 4228243487) (lf 140202699612375) (lf 3211559)) (node (lf 319523) (lf 15637995657) (lf 131407143297191) (lf 3539301))) (node (node (node (lf 9731907717) (lf 100066161770526) (lf 9731907717) (lf 9731907717)) (lf 15906218125) (lf 14698569875) (lf 2007267)) (node (node (lf 14295408787) (lf 15772057652) (lf 14295408787) (lf 14295408787)) (lf 1396146124410372118) (lf 68725718491165) (lf 141304358887647)) (node (node (lf 121508719730829) (lf 15435915366) (lf 121508719730829) (lf 121508719730829)) (lf 1144019321196298398) (lf 6510321697) (lf 3408183)) (node (lf 125905424130181) (lf 1925327) (lf 15638257833) (lf 3391859))) (node (node (node (lf 112710479093893) (lf 12080930868) (lf 112710479093893) (lf 112710479093893)) (lf 16040468655) (lf 1098999269653250196) (lf 16980549813)) (node (node (lf 47832446984211) (lf 14227767363) (lf 47832446984211) (lf 47832446984211)) (lf 16711622837) (lf 139103053717661) (lf 3162371)) (node (lf 122608365609119) (lf 1728707) (lf 15504023779) (lf 3293511)) (node (lf 127004935774343) (lf 14832738501) (lf 8389501029) (lf 3506557))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64c4bdc33b06d1 0x23b424f88ee92fb 0x26062e888f292ff 0x260e492849f124d) (w 0x260c250849d126d 0xb2c33182d49307 0xb5615682e68597 0xd2c4c2c69d0db1)) (q (w 0x262632986d8930f 0x521e5c5df0795 0x1eda4c5c05900c6 0x26363e987b78ff2) (w 0x1b324c7c4030101 0x1242366c6d10cba 0x20143cb46d18a8a 0x2646402875c8f2f))) (q (q (w 0x1fda4c9c51f130d 0x265e3d589958ff2 0xd54373828505d9 0x1b3418e8325047e) (w 0x168c32f85a89333 0x16a6145809a8b47 0x1b5a4cdc66d0b85 0x199c372499d8c3a)) (q (w 0x5340608134933f 0x5a4185813c9343 0x195416e49a382c6 0x20243b289a58db2) (w 0x1e643cd87130e2a 0x11fc3308478934f 0x11fe333847a88f3 0xb724d4c67d0d8e)))) (q (q (q (w 0x26b608289ab8546 0x19f44d7c6a70d8d 0x26ce40288029363 0x1aec36c89b58fea) (w 0x26e634e8529136f 0x14cc4ddc3a5092d 0x26fe1c8847c937b 0x26543e949c181ee)) (q (w 0x271632386b71387 0x26be33986ef135d 0x271e33c867f12e9 0x16ba4e4c1ad0235) (w 0x1fe439649cb8afa 0x200c40287e28e5b 0x273e078847a939b 0xc042f386730d31))) (q (q (w 0x22c447186998dea 0x1dba4e8c8e111ae 0x1a9c36549d38ff2 0x1c643ee865a93ab) (w 0x275e33b86908fbb 0x27662f386ef0d2d 0x276e17d82ff118d 0x1bc435383210d95)) (q (w 0x277e377869093bb 0x19324f0c7e90ea9 0x27644a749e38ba2 0x27664a988bd12a2) (w 0x1d424f2c3ad0099 0xd5c17549e79322 0x27ae2f3869693d3 0xb9a4f6c8b311f2))))) (q (q (q (q (w 0x1fe43c849ef86ae 0x167a4f9c7ab13e3 0x1c643a849f58bca 0x27de1d585c48e33) (w 0x1d4a3d7c7b10f5d 0x1eac2b049f993a6 0x1c443a982c093f7 0x27fe1d5849493fb)) (q (w 0x1e4a500c6730d25 0x52c237872f0fd2 0x1e4e29b84928e5f 0x2382501c38908ed) (w 0x276e4ed88b10602 0x125a502c6a70d91 0x28262a48a07875a 0x1b62505c685139d))) (q (q (w 0x14d45034a0d867a 0x2846402876c941f 0x251a509c6f113a9 0x20143fa4a158b9e) (w 0x28664c8876c942f 0x286e42883011071 0x287641d80f11085 0x9b6138826d05b5)) (q (w 0x612138c38908f1 0xa8c1604a1f834a 0x288e07888b09443 0x20143e84a259172) (w 0x238a514c7c1144f 0x125a515c6790ce6 0x3c44754a2d8a92 0x179c34a4a2f919a)))) (q (q (q (w 0x238407889309463 0x1c5638a87309467 0x1cc6339867d1261 0x24d251ac67d11a5) (w 0x28d251bc8e501e2 0x26343274a358cfe 0x28ee30e89e29473 0xf4c3a587a70f11)) (q (w 0xac41674a3d8456 0xeb400a4a3f81ca 0x8ac387874c9483 0x290e33084948e9b) (w 0x1f92522c3ad0d2a 0x11ea523c7530ff2 0x7ec1754a4988aa 0x293615a82e69497))) (q (q (w 0x293e191867f0d95 0x2352528c5490925 0x452529c8bb05f6 0x3ac4694a55834a) (w 0x11ea50eca1d01d2 0x216a52bc4ff0cfa 0xbd44664a59834a 0xbc44594a5b9162)) (q (w 0xf3a52dca5b05f6 0x8fa52ec3cd07ee 0x1fe43a94a5f849a 0x229c48d801494c3) (w 0x230c17a88f49237 0xbd418088f894c7 0x299e17c88b294cb 0x29a63ca87b10eb1)))))) (q (q (q (q (q (w 0x11e2535c3ad0929 0x29b61c484fd01c6 0x8fa537c2b50029 0x2844401434f869e) (w 0xdba538c36d1423 0x1ec43ca4a7393f2 0x29061be8a408f2b 0x29d624b8569079d)) (q (w 0x1b2a53bc66f0929 0x6944344a798ad6 0x71c1124a7b8366 0x1fa43f34a7d838a) (w 0x1a24540c77114ff 0x281a542c36d1507 0x13c42bb4a878a5a 0x6cc08a4a89835a))) (q (q (w 0x2a3629b84969517 0x232a547c8050f81 0x1a8c36c4a918602 0x2a5633782e89527) (w 0x8aa54bc6a90981 0x13c4509474b8e96 0x14f42bc4a998cfa 0xc044a74a9b835a)) (q (w 0x289c4014a9d917a 0xeac2ef8a74944f 0x2a7e51386d694eb 0x2a862ef81ff044d) (w 0xa7a527c4f9149d 0x29bc1744aa3849a 0x2a8a537c1fd075e 0xbac113822506aa)))) (q (q (q (w 0x2a9633186c69547 0x4bc26049999332 0x218c00a4aa788be 0x135c0a5486390b2) (w 0x72417488829553 0x28641b44aab838e 0x2abe4f087fa955b 0x1aea558c7e90ff5)) (q (w 0x17fc35e4ab3955e 0x2ade26b86ba956b 0x11e255cc4fd04e1 0x262c1c483d107f2) (w 0x2aee22b845907ca 0x13a425a86ed0df1 0x11ec1c483e50966 0x2aee1be8abb08fa))) (q (q (w 0x2aec07780df0029 0x27e415f4abb86fa 0x2afe0348114957b 0x1a54560c3011175) (w 0xdba561c3ab0b7a 0x8a408e828d031e 0x3340e688bb00da 0x22ea562c2bf057a)) (q (w 0x2b1415188ed03fa 0x1c44389876f0eaa 0x1c4e55a87f70ff6 0x1c4a562c19f0ac1) (w 0x249449c84cf1582 0x19dc33a894311aa 0xeac56186730cf2 0x26d435c47138b7a))))) (q (q (q (q (w 0x25f450c82d89583 0x26443fa42d98676 0xda42af86ba9587 0x1d74402876d0fea) (w 0x2b1e34e833d05b6 0xcf435d8ac305b5 0xbfc4694ac38d3a 0xbe417f88cc9593)) (q (w 0x2b3617c88ea9597 0xda2567c33d05b5 0x36c00a4ad18eda 0x2ab416d4ad381ce) (w 0x274c3fb4aad867a 0x1af456bc36915ab 0x2b662ff819b0676 0x1b9c1518ac71269))) (q (q (w 0x19cc10289330502 0x2b2417c83010cba 0x71c34b8691159a 0x33408c4ac983d6) (w 0xa8c3a982bf159b 0x2b7614b836e95b7 0x46c0d5818f1042 0x1dbc16d833b10ca)) (q (w 0x1b456d87110ebe 0x234c151868d1172 0x126c47581eb0cf2 0x2b7e073811c95b7) (w 0x46c08b80db1315 0x2b6c0fe88b89317 0x16fc389849b1592 0x22e2564c04b0b7a)))) (q (q (q (w 0x126c56486950602 0x1e72389c5bd0e26 0x2b263b3848d0e2e 0x12c0e383a71575) (w 0x8e414085bf0b7a 0x155c17c8301040a 0x1a4434a804b038e 0x1c4e2de87130cee)) (q (w 0x11e255dc38f0b49 0x1fa43cc4adb89fa 0x2b861a1836c8f33 0x1a9c3724ae38336) (w 0x20243f4876095cb 0x2b9e36c82db0ec3 0x43a487e10e09 0x169412c861895d3))) (q (q (w 0xc8411f4aeb8b3e 0x1fdc35d4aed8636 0xa8c15e4aef8e22 0x2bce328858c95e3) (w 0x2bd609684ed0981 0x167a57bc2af047d 0x1aac3384af98c1e 0x195c16d4afb856e)) (q (w 0x2bfe15182da95fb 0xc7618e8325047d 0x62c0c2830f06b9 0x1c36387870c864b) (w 0xb3c1a68255047d 0x1c3e15682d505a2 0x8fa3cdc7b10f35 0x1a7435b4b018566))))))) (q (q (q (q (q (q (w 0x2c1619e8afe9607 0x19c2573c33d15cd 0x1fd435d4b078d52 0x2c2e2ff88f09613) (w 0xda2586cad70d75 0x2c4615f8b0f93f2 0x2c4e373865d0d21 0x1ae258acad50d71)) (q (w 0x18ec35c4b178c0e 0x1c1c38280009633 0x1c1e33a859e8e0b 0xb3258dc3f10d6d) (w 0x1c5c3b34b1d855a 0x2c7e0fc823e8ecf 0x8aa590c7170eb5 0x1d241154ae995d2))) (q (q (w 0x2c8e19886ec8e93 0xf4a592c6510b15 0xc6411f47858f0a 0x2b5435e4319863e) (w 0x1f5e3ec87d6863f 0x2b564ad86ef12b9 0x1ab42a1812d0981 0x2ca614d823e964f)) (q (w 0x1f6a57dc45d15f5 0x1c5e3bb864f0e2e 0xb3a595c02b059d 0x31c15c4b2d84aa) (w 0xae61798b1c818f 0x1682597c2f305a9 0x195436c4b318c22 0x259acacf1667)))) (q (q (q (w 0x1b9a37fc7010dfe 0x274c3c847018d4e 0x274e261847a8f23 0x2c3259bc3990b49) (w 0x1bb259cc69d067a 0x1a341734b3b86ae 0x14342494b3d8cc6 0x2d060948164967f)) (q (w 0xafc5a1c6550d75 0x1c443a987f7168b 0xa841988b108e23 0x1ca63f887288fef) (w 0x232a5a3c2a105cd 0x32a5a4c8bb0a2e 0xad40718b4b8252 0xd443764b4d88b2))) (q (q (w 0x2d4632a82be969f 0x2d4e3ff87591689 0x1a525aac05d015d 0x13fc23d4b578cee) (w 0x2d6e18088c896b3 0x45a5aec3010d2d 0x21545afcad3034a 0x63c08b4b6190ee)) (q (w 0x2d9619d8afe96c7 0x1b625b3cb0f0579 0x17fc35b4b698686 0x2db61808b5696d7) (w 0x19c25b7c4550925 0x262a5b8c3150626 0x1dc5aa498b85f2 0x2dce185832896ab))))) (q (q (q (q (w 0x2d3a5bac163049e 0xa0c04d46af8d5e 0x2d3e036811c8507 0x262c1028b778602) (w 0x12c1be81c715a6 0x2b4e14b836a9317 0x1a52568c18f15a1 0x2dee17f8b798cf2)) (q (w 0xcba5bec2550659 0x2832195c32b0462 0x2dfe28b832f8d3a 0x8125c0ca910d2d) (w 0xa0434b82f90602 0x12c0e38b811626 0x279e4f382be9627 0x2e061b68a1905c1))) (q (q (w 0x16fe2de85bf1625 0x1a52589c5370ae9 0x2d945b04a919522 0x1d7c3fd86bd09ba) (w 0x1d4c3aa87f90fd2 0x12c1be81c703d6 0x21540d9898a8ea7 0xa8c3a982bf01aa)) (q (w 0x232c0fe81f911fa 0x1a344ae89350bfe 0x16f454886750cee 0x1c4c4a986f512f2) (w 0x2dec47247538b7e 0x1a523a9c5bd0ea6 0x2a7434a4b618cea 0x1bcc38985bd0d0e)))) (q (q (q (w 0x1ed25c1c5bf0ea6 0x63c1b44b85900a 0x2014568898a970f 0x2d9416c875d108e) (w 0xa8c0f5833b020a 0x262e0d28b768ebb 0x1d563aa8ab10d79 0x33442382bf09ba)) (q (w 0x71c036811916be 0x24dc3ae88690546 0x7e4025837d0756 0x1a3445e81fd11de) (w 0x251c2ff8677124e 0x2e0c33c88d70cea 0x1d4c37786f312a2 0x2da22dfc7130b7e))) (q (q (w 0xbe417347538a52 0xb0432b858c8ebb 0x1de43f4875b0f72 0x19223adc8010ff6) (w 0x187436a4a9f953e 0x48c0928a3c95a3 0x2da65c2880296bf 0x1a4a5c1c7e91011)) (q (w 0x8c41b04b858cee 0x15fc2e24b89845a 0x8fa5c6c5d51717 0x2ac43dc4b8f8c5e) (w 0xae25c9c6b91723 0x124215cc2ad1656 0x1252595c45b0a5a 0x14f43744b9588ba)))))) (q (q (q (q (q (w 0x2e662f083ce972f 0x16c435c8a170f81 0xba23e0c57d0bfe 0x109c31c4a178096) (w 0x2e7612b81689737 0x2e7e31386291479 0x1f525d0c5db0d29 0x2e8e3e286490fd2)) (q (w 0xb9c5d2c281040d 0x16c25d3c66f152a 0x10c08d4ba39746 0xb9c50b8ba49753) (w 0x3e25d2c49505d2 0x10c08d81190366 0xa04103800b0006 0x1f025d5c2e905ce))) (q (q (w 0xb423e0c69d0c3a 0x2eb6076811d0042 0x19225d7c529130d 0x19442d74bb1931a) (w 0x2ed6222857a9767 0x1fa43dc4bb789ea 0x1c6638c88028f73 0x1f1a401cb830f89)) (q (w 0x2aac5d247c78fb2 0x14b427385769707 0x21e0438b5e974b 0x21d25dcc5ff0d71) (w 0x2eee4a189790a52 0xba2534ca6908dd 0x1eea5dec4950b7a 0x7c08b47bb8fb2)))) (q (q (q (w 0x130c23c401f8236 0x2f062ea8b60977f 0xb44167830916f9 0x1f9e55887e696fb) (w 0x24aa095c12b062d 0x9ec52f4ab18c3a 0x2f0e02285c494bf 0x193a5e2c0f108f9)) (q (w 0xb325e3c6b71386 0xb425e4c65f0cda 0x2f125e5c65f0cda 0x15ea5e6c68508aa) (w 0x10240414bcf87f6 0x1c36386800097a3 0x51c0a5807116bd 0x1a745e340718322))) (q (q (w 0x2f5629a849697a7 0x2d25ebc20305d1 0xc241b04bd9811a 0x26e61a189b897b7) (w 0x1aea1a7c355069d 0x8dc1964bdd89ba 0x2f8626e86bc97bf 0x2f8e34181e305a1)) (q (w 0xd54373828505c9 0xa041744be58d4e 0x1b6a5f3c2ad05aa 0x2fae1b58be99422) (w 0x15f42d84bed8c3a 0xb545f38bda97df 0x2fc61d783ce97b7 0x124a596cb2d05a1))))) (q (q (q (q (w 0xd0c5f64bf38a6a 0xcc41754bf58a52 0x19225fcc1eb17ef 0x186c3764bfb8c3a) (w 0x1e441b54bfd8662 0x26e626e89b897ff 0xb923bbc7790eed 0xd3c16a4c018662)) (q (w 0x30162be85b49807 0xb3c5f3870f17b5 0x1a7435d470f855a 0x302604a8430980f) (w 0x302e1568be515d9 0x303602180470159 0x2aaa3e2c7e90f89 0x13c423d47e985ae))) (q (q (w 0x30462868576981f 0x304e2ff831f06d5 0xd0c34e8a710ea5 0x1cde3bc873694e3) (w 0x1b9260acac11309 0x1a7436b4c178b76 0x306e34e87529833 0xb44596859d0c2d)) (q (w 0x11e44d4866f0802 0x167607884f1139e 0x13c42ce85f51351 0x41447d459d81e2) (w 0x19942d349cf90ea 0x21b408288f2983b 0x16a621785a8983f 0xa0a4c7c029131d)))) (q (q (q (w 0x17ec3594283808e 0x18d62fb86348d67 0x18da1dbc37d076d 0xe042c046378bee) (w 0x11861bf84608b03 0x8121cdc37b0735 0x71c1044205838e 0x81e0e382068413)) (q (w 0x185a31cc5f70c71 0x17d430c46178bea 0x79e0e281e68c33 0x7a20f2c1c503c9) (w 0xc4c06341e9838a 0xc4e0e28a5e818f 0x183252fc5f71735 0x6fc0f8460d8bda))) (q (q (w 0x7ce0df81f283e3 0xe8a229c37708a5 0x6f40e943a386ea 0x18ae2f7862a83a7) (w 0x27720eac1bd03a9 0x16c55049dd8cfe 0x2aee3408aba9543 0xae2598c67b1661)) (q (w 0x6c45aa42b985e6 0x2cde3408b3696ab 0x1f025cdc6851789 0xdf453747c18b9a) (w 0x2e7e2f78b9e94df 0x26625c1c2d71705 0x1c2c00049998d4e 0x1c0e38180008e17)))))))) (q (q (q (q (q (q (q (w 0x2fa000c7090001 0x1d1411540bf8e46 0x8ae3a3822a8e13 0xc1a13bc74f04ed) (w 0x1e041e943078ed2 0x1d163c183d28e47 0xf4a3a3c78707a5 0x1e2c1e9474f8f12)) (q (w 0x114e3c7845287a7 0x196a258c7a30961 0x201439a465b8fbe 0x12c640284b08e6b) (w 0x1c8232dc7f90cb5 0x1f6413b47218fb2 0x2fe3d880be84ef 0xc1a399c7790e65))) (q (q (w 0x1fc438443078ef2 0x1c8e3f887228e13 0x8aa381c7f30e05 0x1fcc3a2422b8fe6) (w 0x1cee3f0873a8e8b 0x1df23a0c7e10e81 0x1f843d047698fc2 0x63e680008ef3)) (q (w 0x1c723a3c7cd0e8d 0x1e9c3bf471d8f4e 0x1c2e3d3870a8efb 0x1caa3a7c7a70e9d) (w 0x245c00a472b8ed6 0xf6e1ed80148ed7 0x521bfc37f0029 0x221400a437b86f6)))) (q (q (q (w 0x1e0648a80148eff 0x521b8c3710029 0xe0400a437d86fa 0xf5e1eb80148703) (w 0x521f0c3e10029 0x243400a4783916e 0x1e2648080148f0f 0x523c5c91f0029)) (q (w 0x241400a478f9246 0x1e8e47480148f43 0x523d3c9110029 0x234400a47b19212) (w 0x1f6640f80148f9b 0xf9200ac8410029 0x22241f240138026 0x2600483e48fbf))) (q (q (w 0x1f7a007c00f07c9 0x228c3b543e59146 0x16060e585808ed7 0x1dfa063c1c9018d) (w 0x22843c0477f8376 0xdc644383708f03 0xae21c0c1cb0701 0x21ec3c142b98cf2)) (q (w 0x1e1e44c87868f07 0x1e2a3c4c88d0f11 0x22bc3c7478b9156 0x1e8644887a08f1f) (w 0x1e9a3d1c8830f45 0x22543d847a7913a 0x1f3643f87cc8f63 0x523ecc8150fb1))))) (q (q (q (q (w 0x17f42d34015906e 0x11f4261866b0d7a 0xdba3efc68108f2 0x28641b247e19506) (w 0x2a121b2c33b135a 0xe441bf47f18686 0x13c423d847908b2 0xa9457447f38cfa)) (q (w 0x840f342a7854e 0x246a3fcc2d1165a 0x25ac004800f0026 0xdbc388876e900b) (w 0xb7240ac0d509ba 0x171240fc33b020a 0x1d9c16e484183fa 0xa8c1a58baf101a))) (q (q (w 0x14e40074883820a 0x97436548858a5e 0x199c45bc6171113 0x11ec23c88d18802) (w 0x23a627889a90cfa 0x201c480c9951771 0x242634e8baf120b 0x2a84112824d03d1)) (q (w 0x26b2486c1ff0bbe 0x291c15f49118696 0xb9a48ac2a30d12 0x2a041b44917869e) (w 0x248e1a1891f8d12 0x291e06f80ef0f05 0x2b94374828906b5 0x187446d4a818d4e)))) (q (q (q (w 0xd0c19d88fc95d3 0x2f16151881e975f 0x25f2542c2971509 0x174c46c4a839506) (w 0x308e2e9895c9843 0x256a612c5d311e1 0x174c4944c278ba6 0x2a540fd837e9853)) (q (w 0x22de45b86c69857 0x11e4505845906f5 0x11dc20088b6985b 0x19f44d886a7185f) (w 0x21c0bb4c3189e2 0x21e0bb808902e6 0x279e15189e71359 0x7f42e14c338676))) (q (q (w 0x29ce53982bc986b 0xb3261bc6a51419 0x194435b4c398056 0x30ee3db89950b1a) (w 0x1ba261ec2590c2d 0x14445494c3f8d4e 0x10d421b83d29527 0x310e33486ce9883)) (q (w 0x1252622c6010c8d 0x116c57a4c478cce 0x32a57ac6a90a82 0x4a4624c2b108ba) (w 0x1f2c30640e181c2 0xaac16e460d8e9e 0x312e20286168f97 0xf22626c5490921)))))) (q (q (q (q (q (w 0x3d423d4c4f8752 0x1b2a628c67f09fe 0xe943684c53880a 0x315e27d8a0298ab) (w 0x201262cc0f708f5 0x16ba62dc5470a82 0xb6a62ec57d0c3a 0x3c3c74c5f8caa)) (q (w 0x2da630c9730012 0x2f62631c07700be 0x110405b4bd980aa 0x319603b805f0012) (w 0x225a633c3470db1 0x31a60de81c30b1a 0x2692635c73702e5 0x17fc2c54c6d9366))) (q (q (w 0xde4485891d18df 0x1ae44b64c7186e6 0x2ee2639c5ed0be6 0x24cc4948c758d3a) (w 0x31e62f986b698ef 0x1aea63dc547092d 0x1a144e04c7d8d42 0x99c13486d69383)) (q (w 0x99c1328c5f18ff 0x32061d5849098bf 0x2bb2641c5f10b19 0x32160e385f7050a) (w 0x1ada63cc5ed18f1 0xf42da4c87964a 0x9a41328bee807b 0x322e3dd87ea9913)))) (q (q (q (w 0x1ba201ec03b0079 0x323635383570a92 0x1b62647c57d0b15 0x1702648c3370d4a) (w 0x15f401e4c938756 0x325e2a4885e992b 0x1ae2641c5ed1905 0x325c47e4b25964a)) (q (w 0x3266017837a992f 0x1e1a64dc33506d1 0x32760048013001e 0x326264fc2450d79) (w 0x143424b4c99838a 0xcfc1b64ca1873a 0x329635286d69947 0x329e23e83ff0a11))) (q (q (w 0xdf2654c7c70fd5 0xcc43734cab8026 0x2400787a0995b 0xda2657c93f0026) (w 0x1dc41b44cb18eee 0x140427688049967 0x32de40186da996b 0x31b262dcc5b092d)) (q (w 0x26cc36c4c6d9322 0x32ee5c8858a9973 0xfa630483e90d6e 0x125a65ec4551901) (w 0xeac1e74cbf873a 0x2b5e56b8c069983 0x19e458e82b903cd 0x2cbc5ed8b8905e6))))) (q (q (q (q (w 0x330e0078c988573 0x2c32662c7670f91 0x2c541b44b0d89ae 0x146c2888784998f) (w 0x25cc0098c609993 0x24d42a4886498c3 0x2cd64d98b349997 0x2182666c61b0db5)) (q (w 0x2812667c9210a92 0x19ac2e24cd18dde 0x133c47d4cd38932 0xe941d68caa99ab) (w 0x1db44c882dc9957 0x3366072837c99af 0xf424e0c4551381 0x1ada66dc447071a))) (q (q (w 0xc7c1b746b78d3e 0xeac24b4cdd8c0e 0xe942a3849099bf 0x338e02a83ce99c3) (w 0x339652e839b0799 0xdf40e48b0707c9 0xcf46364b078702 0x1704142820498db)) (q (w 0x17c66d4ce78b8a 0xf3c52e844c99b7 0x33ae2c0867099d3 0xf1a2c0c5f90b01) (w 0xf1a676c3cf0046 0x1db41b64cef8736 0xb5c5558ba699e3 0x30e661c82ce99e7)))) (q (q (q (w 0x2b9467ac2890c6d 0x314c6684cf7987e 0x33e622e837e98a7 0x10c67dc39b0791) (w 0x10cc2b04cfd86fe 0x340634e86d499ff 0x2faa681c24d0159 0x18e2682c51f0686)) (q (w 0xa3c6514d078842 0x3226644836c9947 0xe8a684c73b03a5 0x7b416d4d0b807e) (w 0x7bc16f4d0d8672 0x104c20785ae9a1f 0x344629f8490881f 0x1b4c2e085bf0b85))) (q (q (w 0x142c1ec85069a27 0x142e1c781e68a0f 0xf1634b83c50af5 0x14ec68ac43f0af1) (w 0x187434e89c49a2f 0x614143809a9a33 0x196c4034d1b830e 0x347e31b86e69a3b)) (q (w 0x472690c6f51401 0x8dc1b14d2380d2 0x1bcc349435f86be 0x349633b847c86c7) (w 0x2a7e2ff869d153d 0x374693c0590f05 0x2e52694c1170236 0x3b408e4d2b8756))))))) (q (q (q (q (q (q (w 0x22c46948d2d80c6 0x29e62b28a789a53 0x11e2697c0430f05 0x166445b4d3189e2) (w 0x2ef65de8b829a67 0x2c9269ac50d1419 0x1e542374d378bfe 0x2f0a69dc7bd1a73)) (q (w 0x19d41b14bc38086 0x34fe06a88389a7b 0x4624cbc9970ac1 0x1af26a0c2e90086) (w 0x29aa65dc5ff1976 0x174c45f4d4388aa 0x1a7457788069a8b 0x351e26b898515df))) (q (q (w 0x46a6a4ca950929 0x193a697c01f1a5e 0x1641bf4d4b8876 0x353e2f08b609a9b) (w 0x354602881ab0235 0x147c6a9c61d0db5 0x166c0f34d558686 0x2e4435e4d57805e)) (q (w 0x142e1c8850a9723 0xb446accb2d03cd 0x357634282ce9ab7 0x357e06d80e70f05) (w 0x35862e087130b85 0x358e2ea857f0e0d 0x11e26b2c4550929 0x3943c14d678a16)))) (q (q (q (w 0x15fc6b04d6981ee 0x15f46374d6b8baa 0x35b61ea850498df 0x11da513ca270c8d) (w 0x115423b4d6f8706 0x35ce1c784769ae3 0x26da6bacd6705a1 0x1b5a4dbc69d09ba)) (q (w 0x93c0564d779006 0x15f42e6858c9af3 0x327e64f836e9af7 0x35f60df81c105b5) (w 0x11da6bfc57f0ce1 0x12f42494d818722 0x19dc6c04d838976 0x361e56b89209b0b))) (q (q (w 0x1ba46c34d898de6 0xc3c0c9833b1b12 0x12fc09f84dd026a 0x2b7a6c3c8610976) (w 0x4b44304adf80c2 0x269c2464d89907e 0x3041b849a78a52 0x19dc6c2847b1b17)) (q (w 0x33aa6c2c4b7097a 0xbfc2ed85e1018e 0x12f425f86930d22 0x126c47f4ceb9226) (w 0x34e45a94d8d9b0a 0x241c37a891d09ba 0x20fc1b983771b1a 0x34e66c288ff119e))))) (q (q (q (q (w 0xd9c58ccb190dad 0x1f743b788070fea 0xde41bb82a30cb6 0x20fa6c6c33d0d3a) (w 0x6cc6c7c8611372 0x233c17f8d2d035a 0x1bd4490891d1b1a 0x126c4834d918de6)) (q (w 0x23fc4818ceb1b22 0x364e4738d831b0a 0x361447f849b1205 0x363c48e4d959b06) (w 0x1bd455381331242 0x364c67583710de6 0x361447f8903097e 0x12dc6c18d95120e))) (q (q (w 0x3546194ceb8976 0x2a9c099883f10c2 0x363e25b84bb097e 0x3540d68d390aed) (w 0x361447f883f1b0e 0x34e625d84b7119e 0x34e40d98d910aed 0x233c48e8d8f06e2)) (q (w 0x241c67586790ce6 0x239c6c288ff1b2a 0x360c48184b70976 0x34e60d6857699d7) (w 0x301c3fa89b31339 0x3bc6c54d8589ba 0x362e1c884789b0f 0x128447f4d8f81e6)))) (q (q (q (w 0x364e48e867d1b23 0x36446cacd8708f5 0x364e6c984b7097a 0x322e3448c8b0b15) (w 0x365e1bc83730ba6 0x6d46ccc44b0ae9 0x248419e83689b37 0x364c48384b71426)) (q (w 0x21826cec777123a 0xa5c19d881d035e 0x1b043f083690aee 0x241c25b84bb1b3a) (w 0x36763bb891d1b26 0x23fc24e8c811205 0x32062e8890f1ae6 0x32043448d9d0fdd))) (q (q (w 0x12dc2fe8d971216 0x242a6cec4bd0976 0x29fc34485d31902 0x248419e83690ee2) (w 0x12fc6ce86c70de2 0x241c25b84bb097a 0x3652640c91d1b26 0x36226cac4b7097a)) (q (w 0x36626c4c197033a 0x20746cec4b70976 0x241c640818f1b12 0x124c4814c819b26) (w 0x12ec25e8d93893a 0x2474640867d11fe 0x3206675891911ce 0x23fa6cfc5d10d11)))))) (q (q (q (q (q (w 0x365a6c9c9191b26 0x368e4858da18bfe 0x364e48c8d930d02 0x33ac64084bb097a) (w 0x20fc2e88a829903 0x2a126d2c90f10c2 0x367440e8d890ba2 0xeac4878da50366)) (q (w 0x23fc24e89030922 0xcec25d84bd1b2a 0x33ac48c88e710c2 0x127447f4d9d9902) (w 0x1e4c4818d951b4b 0x33ac48c84bd1b3a 0x137456b4c819902 0x63c0d9883f1b2b))) (q (q (w 0x369e24f89029b3b 0x246464089071b06 0xe9c2e04c8199d6 0x7741654ceb8c5a) (w 0x31ac3ce4d8385f6 0x31ae22a8a508f3b 0x4dc1c88adb0011 0x2a0a56dc91306e2)) (q (w 0x1a0441f890b0b9e 0x11e423e890f09fa 0x4c24a83890756 0x31ac62a886115b6) (w 0x2b6e6c384551226 0xddc15187dd1611 0xe3c6d14b0986f2 0x1a7458488cf1736)))) (q (q (q (w 0x130c56d892108aa 0x1f8c5478c5c95b7 0x32ac24a4b098d12 0x13ec23e83911b53) (w 0x221c56d891d0cfa 0x2b6e6c384551226 0x11e41c883891b51 0x23fc22a8d8715b6)) (q (w 0x241c24f89030942 0x32044738913110e 0x1a046d1891c95b7 0x11546c3847b0cfa) (w 0x268e03f89a29b53 0x244c1b881370012 0x6cc0d681369b57 0x15d422280089b5b))) (q (q (w 0x15d26d7c537137a 0x36aa6d8c533087e 0xdc46d7813701ce 0x324a6d5cdb11226) (w 0x1b445a4daf8afe 0x36ac06081151b67 0x365e6cb890a9b57 0x29e4366867b0bfa)) (q (w 0x367448e84930ad6 0xc5419d8bf31242 0x4e443080c90616 0x36ac0d981ad1b5a) (w 0x269a6cecda911fe 0x269e082837706ea 0xddc1ba879d0919 0x127413888fe8f3b))))) (q (q (q (q (w 0x1fcc6c9891c9b53 0x143424e88ff08f6 0x32419d81050f3a 0x6b46d688610182) (w 0x1a1c08f8887031e 0xc0a6c9cd9d1206 0x36ae08a811700da 0x11e44438391185a)) (q (w 0x2b6c6c986871b0e 0x240c6d288e71902 0x2b6c4738c811b3a 0x364e29c86ea985b) (w 0x3676009800906e1 0x29a606a8a69057d 0x36d61b983770546 0x24726dbc49d1205))) (q (q (w 0x4c27a8db9980e 0x265424e8903137a 0x4526ddc4c31226 0x22d4487806d14ea) (w 0x1a2424e85d11206 0x12745f9890294eb 0x29d43f28dbb1242 0x18c08a4a758192)) (q (w 0x29d41b88dad1b77 0x78c181811c94eb 0x19ac2d3802103be 0xe64118847d0c32) (w 0x32041b88dad0276 0xe3c23e4dbd8d02 0x1a046de80c91b7f 0x13cc48e8da11216)))) (q (q (q (w 0x29d447f84f109de 0x320456d8c2d0d0e 0x3b46da88ce94eb 0x361c1b8883f11fe) (w 0x130c53a80c102a2 0x240a53ac8e7185a 0xafa56dc49d137a 0x1f943444c2d81aa)) (q (w 0x370612c81e49b7b 0x4623efc38f0fbd 0x4a441f4dc380da 0x19f427f86ce9b8b) (w 0x33be6768cee9b8f 0x372606080f306e1 0x303a6e2cdc510c1 0x14643ce4dcb8cfa))) (q (q (w 0x13fc6c5479d820a 0xc0408c4d8b81de 0x11bc3c883689b9b 0x1e461b9837701aa) (w 0x22d46e7c3011461 0x4526e9c6731ba3 0x375e0738dd580ba 0x171a6ecc3011169)) (q (w 0x39c6dd4ddb8756 0x29d46e989189b77 0x377e0d68d169bbb 0x12526f0c4430af1) (w 0x6ac55f4de3874a 0x66c0d08dc49bcb 0x379e3a882be9b8b 0x20325b4cb690b15))))))))) (q (q (q (q (q (q (q (q (w 0x37ae36c8de99962 0x6ac6f6c0670225 0x37c63778c3e9bdf 0x29a26f9c5db0d21) (w 0x233a534c37306ee 0x371426882ff0f22 0x333c4838117067a 0x4e40b5879302f6)) (q (w 0x32424980c1107e 0x11ec1ff847c8f23 0x329e653847a9beb 0xc046fbc0610231) (w 0x37ee03181189bf3 0x3241bf8df91169 0x19dc4438d87194e 0x218419d879c9bf3))) (q (q (w 0x18c08a818f034a 0x240c1b88dc9023e 0x19dc4df88e708aa 0xdc46e48a751232) (w 0x29d448c8ddd1bf2 0x240a4dfc9071902 0x2b5c3ce892118aa 0x130c08f8dc50676)) (q (w 0x4c064867708f6 0x32409488611bea 0x19dc6fc8dc9137e 0x246464088e71226) (w 0x241c6ee891d14ea 0x26fe66b83688f3b 0x36e24ddc5471375 0x1e4266bc7950ffe)))) (q (q (q (w 0x18c1b881290262 0x335c23780cd022a 0xdcc1bb817b199e 0x240c0b5891d099e) (w 0x124c3308dd08263 0x462098c9030262 0x18c09b80e71bb2 0x36cc08c417b800a)) (q (w 0xdc40608dd90f23 0x176c52e417b82f6 0x4c40bd4ccf8756 0x29d448c8c8111ce) (w 0x37743ce88ff120e 0x241c3ce88ff0936 0xc5418786e88263 0x36345bd88ce82f7))) (q (q (w 0x1a5a3cec5cb123a 0x24843798c819bb2 0x26b23cec5cb0f3a 0x240c19d81051592) (w 0xdd429e853510c2 0xcba66bc50d06ee 0x335c490869d1a3a 0xa8c1bc83770a1a)) (q (w 0x37162f086909b73 0x130c69c4dc98cea 0x1ba41448cbb06b6 0x5ec32e890b0dca) (w 0xdcc37983631a7a 0x1e7448e8dd906f2 0x29d448c8ddd0262 0x200c2d7417b91ce))))) (q (q (q (q (w 0xdd430e899d1a7b 0x1ddc1b34df986f2 0x37fe2ee88b49bfb 0x19e46fc890f0d2a) (w 0x1a7419e8d8d119e 0x37643ce817b1242 0x24646ee891d0262 0x31c20bdc8e714ea)) (q (w 0x1a746fc890f1782 0x2ee4485479d923a 0x353c4854e019782 0x1e74700890f0b9a) (w 0xcf453a89191bb2 0x283440389950f6e 0x247434e817b0a1a 0x233a3cec8e71bba))) (q (q (w 0x24841b186791b72 0x239c6ec817b0f3a 0x24640988ddd123a 0x34f4568413194ea) (w 0x1a741bc83750c3a 0x1e762ea869082f7 0x29d621984c30ae9 0x1a4269ec3930b49)) (q (w 0x16408d4ddd8de6 0x380e2f388b49c03 0x3e21d8c3b1092d 0x2d5c08c811b029a) (w 0x22d45bd830100ae 0x380c09880030016 0x8042158638829b 0x3a702c5c50b82)))) (q (q (q (w 0x125424b841f08b6 0x381e02183cf14ba 0xed4704c66b0929 0x2f5470284969c17) (w 0x381c2e24e05876a 0x38360d985769c0f 0x26362c5898d0c8d 0x15da707c5db16f5)) (q (w 0xcf416e4e118352 0x1a4270ac2a31c27 0x16664d48d310b32 0x385e0058dad0315) (w 0x1ba270cc52902f5 0x1a5270dc6e519ea 0x387645a85cb05fa 0x167a70fcd171c35))) (q (q (w 0x19cc3484e21871e 0x389615182be9c47 0xc04713c6771461 0x22d424d88ff1c53) (w 0x38b606682be9c57 0x11e433786c3059d 0x2462717c0f11736 0x1a046df4e31893e)) (q (w 0x315e33e8c569b7f 0x12fc09d4e3388aa 0x3ac5ac44bf8d56 0x2d6622a86ab8cfa) (w 0x38d648785cf1215 0x24640988d431b21 0x53448c8da7029a 0xc9c25e8a0a9c6f)))))) (q (q (q (q (q (w 0x1b1c185825d0276 0x19f427884bf0d96 0x38e61d783cc897f 0x1744485890f071e) (w 0x233c48a85cb0ba6 0x16408a80cd01e2 0xcf44d38861035a 0x2c25f86f11242)) (q (w 0x239c0a689190262 0x24646d28e37120e 0x127448c44bf829a 0x7fc2e24e3b829a) (w 0x45271ec3af0afe 0x23fc0758e3f80b2 0x12fc09881b31c76 0x4da25fce37120e))) (q (q (w 0x365a71dc4bb0a6e 0x29aa6cbc5fd0c1e 0xc546cb86cf0cc2 0x4f400784f90616) (w 0x12ec29b85331c76 0x240c503800b1226 0x53448c8131097e 0x2b7209ece37120e)) (q (w 0x15d4225881d1b12 0x207a25fc4b70976 0x218441f897d1432 0x36fa6c4c1ad0366) (w 0x368415f890b019a 0x362425f876f14c2 0x23fc50588cf0546 0x12f448c891d093a)))) (q (q (q (w 0x12fe5438903096e 0x233a6cbc537140d 0x125c6dc8e3b01d2 0x16400583ad022a) (w 0x4540788da49c77 0x36e602c8db9119e 0x12404c8a5d001d 0x245418785cb1c2e)) (q (w 0x3ac46781370276 0x33424e88ff01e2 0x240c6dc80591226 0x4540058dad1c76) (w 0x246448e8dad00b2 0x241c09e84bf0016 0x239c098814d1c6e 0x4de22285748263))) (q (q (w 0x4f6222838b0791 0x3c40a6c38f08f1 0x36b622a8d72897f 0xf426dcc4551415) (w 0x1f8c3444e179b66 0x312271dca8f1c6f 0x2a1c0074c4981ba 0x116423d4e41937a)) (q (w 0x391622a89fe9c87 0x3676489800f1b39 0x1b407882fb0239 0x392622283c89c8f) (w 0x1641d6813d1c81 0x392e4898db7027b 0xe3c6ce843f189d 0x23fc25f84e309de))))) (q (q (q (q (w 0x1862725c0591c96 0xc42d38e4d84be 0x19ac22c837f03c6 0xe3c07884f11736) (w 0x393e34184bf09de 0x168c728c5e51169 0xe946db4e539c9a 0x130272ac43f0792)) (q (w 0x1694729866509ca 0xdc407681e30062 0x4c4624845b0a5a 0x23fc72a8d9d0d06) (w 0x39444438e4b1c9e 0x392c72788ff1b6e 0x39441e84e53910e 0x36da729ce53088a))) (q (q (w 0xe4c6dbc3711892 0x221c72788ff1ca6 0x36fa727ce4b0262 0x240c6d28e5388b2) (w 0x18c1b880dd1892 0x31260988e4b1c9e 0x15d26d2c57f0b49 0x21840d68e4b8a76)) (q (w 0x10fc490833d134e 0x23a41c4800f0de2 0x24742788d310fe6 0x115422b89031b42) (w 0x269e4858913110e 0x269c6078da11239 0x2a5a4d3c6851216 0x3c44d34c0f8a5a)))) (q (q (q (w 0xdc24d3cc4911ce 0x393e0168a6b01ba 0x1641d68e491c81 0x244c07680dd06e2) (w 0x46a724ce4f1c83 0x1b1c367856b058e 0x125c333840107fe 0x39041d68e490736)) (q (w 0x16433f849d1206 0x23fc06e80ed06e2 0x34ea163cc49134e 0xb1c48e8c7109ba) (w 0xddc06680e9107e 0x312448585d306e6 0x2a12163c9a711fe 0x6dc430881d0676))) (q (q (w 0x34ee2e9818f035a 0x45402c80631b6d 0x239c69d88ff0262 0xb1c4d38c491216) (w 0x14b42998d9c858f 0x312619e8366934f 0x265415e81cd0fbd 0x3343f787e51642)) (q (w 0x242c15189150d12 0x34ee278891d1b42 0x243c1c783a7078d 0x242c69d85cb0ba2) (w 0x3674278891d1b42 0x20fa69dc4ef09c6 0x20fa6dac1b31b6a 0x36de26184f714d2))))))) (q (q (q (q (q (q (w 0x139c56dcadb1b39 0x36dc2618a69107e 0x34ee1518d3b11fe 0x36726dbc43f1b39) (w 0x29a441f843f09ce 0x36da534c3f90986 0xfe453488ff09c6 0xf3a534c2a31a76)) (q (w 0x22d41d28d3b80da 0x362454189030b96 0x6cc0d6883f10c2 0x10fc2ba88cf0546) (w 0x24426dbc8cf14d2 0x240c564c1051592 0x14e429988611242 0xdd46db850d0a76))) (q (q (w 0x2b226dbc8cf06ee 0x2452564c37706ea 0x390602c83d10b96 0x33407780df06e2) (w 0x36746d484450712 0x36dc4678a690a62 0x2482724c8e7058e 0x39244308ac919ae)) (q (w 0x143447382c7119e 0x1a7468e89869593 0x247266bc37906ee 0x24846ce8cd71c66) (w 0x14dc29a852d10c2 0xa8c2868ac91206 0x239c1638db7119e 0x367422b8a969593)))) (q (q (q (w 0x1f740668de699af 0x130432e869b08f6 0x34761bc837708ae 0x3bc1bf84451c81) (w 0x280c23c8459019a 0x36844858681072a 0x2b244438d1d1b3a 0x233c1518a691b6e)) (q (w 0x347609888e7058e 0xa8c2228d890ae9 0x38cc4814d8994d2 0x347448e8cd71b12) (w 0x29a40988db71592 0x2b2647382c7119e 0x240c66bc45b0925 0x2b6c56488ff093a))) (q (q (w 0x240c4d38ac911fe 0x347656488ff093a 0x24526c4c0630791 0x376a6d0cdb508d2) (w 0xc0c30e890f0bbe 0x7ac30d8da10236 0x1d9c4d98aff0db6 0x1a1c34487ef0fc6)) (q (w 0x143429b88610696 0x127448185351242 0xb1c4678ac911fe 0xeac71a4da191ce) (w 0x172c70b83cf0716 0x111424e89031b42 0x36cc56488ff1a3a 0x218419d8b109b43))))) (q (q (q (q (w 0x63c6da81ad08d2 0x34742228da10aea 0xa8c5348ac911fe 0xb1e47382c7119e) (w 0x1a4a534c1ad0aa9 0x2472564c2ff0cf2 0x1bcc37a89211b1a 0x36860d485749a3b)) (q (w 0xc0448c4db589ee 0x22d26dbc8b5058e 0xb1c48c8db713d6 0x1a7470e8df89b6f) (w 0x2dea6edc679123a 0xcf46ed890f1bfe 0x1bd468e8921119e 0x24644738db70de6))) (q (q (w 0x37c1b842c7858e 0x115c6c0847b1a3b 0x177434a4d8189c6 0x376e17f86929b6f) (w 0x241a640ce031901 0x339a6ffc2c71c56 0x381e2ed83ab1c0e 0x347270bc0e9022d)) (q (w 0x19dc6e84d1d81de 0x38d62bf8e069c3b 0x29444858ad910c1 0x376434a86610cea) (w 0x1ad42678e030df2 0x23fc6ff89031902 0x239c16389071c3a 0x2b646e9891c95b3)))) (q (q (q (w 0x1fe603687f895b3 0xf1a640c07b016d 0xe9c1e74dd3871e 0x37fe0d083689bb3) (w 0x107c1e44e038662 0xf6a70ec49700b2 0x11546f14e4180b2 0x13ec6ce849f1206)) (q (w 0x2464163890709d2 0x36fc6d14e4995b2 0x240c22a8e49123a 0x24641638907093e) (w 0x172c1e64e4995b2 0xdc402c83ad122a 0x3bc06f8475119e 0x240c47380cd01e2))) (q (q (w 0x24641638907093e 0xeb41b848e795b2 0x4c609884950196 0x241c6c888e71c91) (w 0x239e56c8919058e 0x4c2724c1ff0449 0x11e423d83910cc6 0xdc2098c45511ce)) (q (w 0x239e07780df14d6 0x128447f84550262 0x2b6448c82c7120e 0x246416389071b4e) (w 0x173c344413195b2 0x2b660cd8368858f 0xf32727c67d1491 0x32ac6ce8b951c82)))))) (q (q (q (q (q (w 0x2e0a720c913110e 0x43e4ff806d021e 0x1eac0878cff07a1 0x13440ca846f13e2) (w 0x36c06f883f11fe 0x218415a80cb019a 0x269c2a08371120e 0x124c535850d0976)) (q (w 0xdcc1bb8e4108b6 0xbe45b044bb8262 0x76448b855099ff 0xb9c08d8b8302fe) (w 0xf641ea8913110e 0xbb2720c1310926 0x8b454282070662 0xbc417a81e50346))) (q (q (w 0xad422e85d11c82 0x241c2d18371121e 0xfec1d683ab103a 0xf441e68447088a) (w 0x12ec0988cff1232 0x20760cb87f08977 0x335a25dcdb30975 0x39062228d9d134e)) (q (w 0x4c472ac2f51169 0x4640778d909caf 0x107472089071cae 0x12ec03183d1079a) (w 0x12ee0988cff1232 0x167a6c8c68108ed 0x198433585a51b82 0x390621f83d09b83)))) (q (q (q (w 0x369a72cc49f120e 0x8926d3c9070976 0x30ac6e04e5b83fa 0x11e425f845901de) (w 0x395c09888871ae6 0x394c1ed4e5d8d02 0x3674031810b00b2 0x15b427184ef07a2)) (q (w 0xf6a72ec8871cba 0x18c02c811701be 0x397472b88871cb2 0x12ec481849d11fe) (w 0x37c7294e599b4e 0x3bc2778da89ca7 0x38046c083711b3a 0x1a0472e8e591ca6))) (q (q (w 0x240c6d3849d11fe 0x246225dce570976 0x12ee72b84bb16c2 0x12ea6c0c1b3022d) (w 0x14d457244bb9ca2 0x239c23e4da78de2 0xcc41b348e788aa 0x39460c987e09b53)) (q (w 0x396633986ef0d25 0x36f2718ce2b1c61 0x1b45c14e5d8f6e 0x347423e81190cc6) (w 0x23fc22a8a6b13fe 0x240c72b81310942 0x7f445a4e5f9c62 0x246433b88e69cc3))))) (q (q (q (q (w 0x239e71889031cbe 0x374672f8dd11231 0x3342b089f308dd 0x46c08c8433031e) (w 0x179c03684cf07a2 0x27fc5c1891d0a1a 0x198433186730926 0x246447388ff1ba2)) (q (w 0x38c44818e571cbe 0x239e098837306ee 0x15ac08b810f0235 0x241c33084930d2e) (w 0x4c417c866311ce 0x43c2f38bbc821f 0x4c417c86610cc6 0x1eec3fe8bb8821f))) (q (q (w 0x248434e89f398e2 0x374634a83630b96 0x247425d890b021e 0xbe447389071a42) (w 0x3744485410f8262 0x241c690891d0976 0x374609882f911ce 0x20fc0d983c50235)) (q (w 0xddc23784c309ba 0xbe4690891d06e6 0x172c63843c58262 0x45c0d9883e98e3) (w 0xbe41e280cd01aa 0x31c43de87950262 0x239c4838d210d16 0x233c25d813105f2)))) (q (q (q (w 0x374433b88ff0cf2 0x1a2e03689c8878b 0x26cc60d8861116a 0x248434e8bb90fea) (w 0x240c1e286970de6 0xbe4690891d021e 0x241c25d890b0262 0x1b41e8410f91ce)) (q (w 0x12ec2e9890a878b 0x368a3dec10f1232 0x31c608789190976 0x1b1a6d1c3ab17a9) (w 0x109c6ce84f50c2a 0x1bc461f8ae5069e 0x199c0988913110e 0x3676247845b0cc2))) (q (q (w 0xbd448781fd1529 0x1f8c54788b518ba 0x4c41ba85d30d12 0x43c48c84bb1216) (w 0x31c448e8d9d1242 0x2b6a1bac8e7120e 0x2464473890709ea 0x116c638891d021e)) (q (w 0x7a56dc45511fe 0xbd461586c70ad6 0x1edc2c588b50bfa 0xdcc44386890fca) (w 0x239c483813106f2 0x12ec485810f1232 0x19843338c71123a 0x117456d8375092e)))))))) (q (q (q (q (q (q (q (w 0x63c49143758f7a 0x46a56dc10f1232 0x22d417a8adb1b66 0x21845f989210f7a) (w 0x239c48383750f26 0x19f423b43758262 0x1bc44d84d9d89e2 0x23fc4908dd189e2)) (q (w 0x2724430849d15b6 0x22d42fe82f50236 0x1a243f287b70b16 0x4c41bc83731b66) (w 0x43c48c88e7120e 0x31c448e84bb1216 0x43e1ba89030f7a 0xb421b9c1fd05d1))) (q (q (w 0x27fa1bac0f10d0a 0x300c38743798cc2 0x221c0788685165a 0x12ee09882ad1226) (w 0x46464c83bd1729 0x2e240f347bd9a82 0x4f45078d9703f6 0xbc3de80dd1932)) (q (w 0xba416a810f1226 0xb320f3c131055a 0x283c6cb866117b6 0x4623dec2ad14d6) (w 0x462473c023005a 0x2e5406e8adb877a 0x79c3de88e706e2 0x12ec47f849d1206)))) (q (q (q (w 0x2e520f3c10f0262 0x43c473837115b6 0x15ac18486cc8977 0x24741de811b06c2) (w 0x36c47f883f136e 0xffc20084bb1a3a 0xa04490850d134e 0x2fcc24987930662)) (q (w 0x11745ca82e705d2 0x4c44738371056a 0x11cc53544bb821e 0x239c08d81b301f2) (w 0x35223dec00b021e 0x46241fc043008a 0x4c425d883f0f7a 0x1fdc17544bb83ce))) (q (q (w 0x7ec45a47bd85d2 0x63c06687bd0262 0x4c402c8e010232 0x1ef468e87908f7b) (w 0x12ec481849d11fe 0x4c472a81e7119e 0x347472b811883cf 0x115424a8a6b077a)) (q (w 0x127c250890311fe 0x79e08781e7120e 0x1b8c25dc3d90aa1 0x2d5c34b817f0736) (w 0xeec1d2811b19fe 0x2e541738493077a 0xbe447382b508ba 0x1b8c0bf85508f23))))) (q (q (q (q (w 0x33f434982e707aa 0x19bc22a845b152a 0x38042f083c10cc2 0x291453583ad140e) (w 0x221c473879106e2 0x79c48c82f9021e 0x38ac48147918262 0x241c0f389190f22)) (q (w 0x1a541dd84948f23 0x117461588b48777 0xbe447388870776 0x43c09881e71232) (w 0x243c2e6817a8777 0x242c490850d0756 0x19d45f98493092a 0x348448e83bb0cc2))) (q (q (w 0x79c48c82f90f22 0xedc52e43bb8262 0x2eac2f3806d03f6 0x19e41dd8791110e) (w 0xe6c1ea866305d2 0x246417c88e70cea 0x3984087813103ce 0x246417c866305d2)) (q (w 0x21823dec13103ce 0x248448789c91c32 0xd8c5d085cb0786 0x247408787bd0d2a) (w 0x1e441dd89031a42 0x4c40f3891905f2 0x172c4f9890a821f 0xd8c490869d16ae)))) (q (q (q (w 0x348448e810f0cee 0x79c48c82f90f22 0x10c6c343c38262 0x27240c382eb022e) (w 0x14344308331035a 0x243c0bd8e191bf2 0x248434e83c31782 0x19dc5ab83630b96)) (q (w 0x24741dd8903021e 0x246417c87911a42 0x2d5a087c13103ce 0x178467f417b85f2) (w 0x77406e82d083cf 0x1b408d43bb8d06 0x1e463fc81188787 0x7923dec5350dc9))) (q (q (w 0x17c1e447f784ae 0x24009878880bf 0x1e223fcc92f001e 0x33e2430c0dd01da) (w 0x23fe24b8493076a 0xb32481c27f0c71 0x1a52485c1dd055e 0x11d41cd49218ce6)) (q (w 0xbc0f249a7805a 0x16d413781f093e7 0xbdc4f54adb8b5e 0x2eae2bf88409713) (w 0x20425edc4411811 0x1c32604c1a30336 0x303a638c0d101ae 0x4ea607c4e508b6)))))) (q (q (q (q (q (w 0x11140074cf9861e 0xc2411f4cfd887e 0x1b2c363825d1a3b 0xa9e15382be9b0f) (w 0x34426cbc6811b59 0x33e40c24d1188b6 0x2ade34e8ab69b5b 0x280a5d5c5d91755)) (q (w 0x92435e4a0389de 0xa2c21786369b67 0x29846d982bc9bf3 0x8dc1944db3932a) (w 0x70415e4e19845a 0x21f45878e2b837a 0x38c60c78114961f 0x21e272ac06d10f1))) (q (q (w 0x37360668e551b9a 0x158272bc5dd16f5 0x373c43c4e5f8c8a 0x1d72731c6791cc3) (w 0x12844454e658662 0x39a630e85b09ccf 0x2cb4105834f05c9 0xab444f81bb05a2)) (q (w 0x64c48f4e6b85de 0x17fc72e8c689cdb 0x172c43c85e5112e 0xba2737ce63114a) (w 0x3b43bf8e7183f6 0x19fc1568e6b01ba 0x39ae1778e6f1152 0x16c2737c5cb0d11)))) (q (q (q (w 0x226c30e86891952 0x172c0e181bf0bbe 0x229443c8e6b115a 0x12744454ca99cc6) (w 0x39ce45280f11cd7 0xb2c114824f1a39 0x227c0dd81db00c2 0x39de03682289ceb)) (q (w 0xc64184832d049e 0x6ec16882cb0cfe 0xb545f38ca9113e 0x32a73cc2ef055a) (w 0x8fc187870f0cc2 0x1dfc73c81d71806 0x32a444f81bb1cea 0xba40fd82d517ce))) (q (q (w 0x1dfa187c2ef055a 0xc3c601c0dd01da 0xbbc15682e903f6 0x30ee61d87e4861f) (w 0x36fa73ac19306d1 0xbc45f34e7988aa 0xeac602889a97cf 0x81a602c1bf073a)) (q (w 0x164174877f1a56 0xc3c15682f100c6 0x285c6724e7b97ce 0x46460180f101da) (w 0x39ec65482ad05e2 0x222c25088929cfb 0x46460180f1027a 0x398c452889f05e2))))) (q (q (q (q (w 0x2273dce7b1cfa 0x35043bf80631c82 0x138c2778b9b08b2 0xdd45968d750a16) (w 0x222c178868501e2 0x223c24f849d1126 0x2294156889f1cf6 0xc3e1878ca91cc6)) (q (w 0x18da285c05710f1 0x2b9447f8427046e 0x1bc429a8bd51502 0x32a6001830f0376) (w 0x26446bac76d15a5 0x39060e081bf159e 0x39ee45286f50d25 0xcec6548e411159))) (q (q (w 0x63c0db88571026 0x2204285811b1392 0xbec43c450b861e 0x2bda285c50b1953) (w 0x281416582cf04b2 0x2b9461f828915da 0x227c0dd86f10a6a 0x32142e04af78cfe)) (q (w 0xeac2bf8d830b8a 0x17442e9889b112e 0x1f8c34488790b96 0x2bdc4568acf1322) (w 0xc3c44081c1037e 0x39ec654850b1806 0x39a2285c67f1952 0xb4257bc1c3037e)))) (q (q (q (w 0x16747354c858cde 0x2294285888f0cfe 0x272442b450b9a42 0x300c08b459d820a) (w 0x167442b8057035a 0x16761878881020a 0x7e411f86c11215 0x7741128b310b42)) (q (w 0x226c44b806d0afe 0x6ec2e585d10ba6 0x21e4344867f113e 0x22b456789910fc6) (w 0x3484452850b0de2 0xc3c44081c1037e 0x142e29e8a8883f3 0x2400780130efd))) (q (q (w 0x7e665481f89513 0x12844478e451115 0x6fc5674c03893e 0x11743bf4ca98382) (w 0x114e3a384529c83 0x1b4734c0f10231 0x21e417d84a11116 0x16c20fcc1f91126)) (q (w 0x19fc6e74cb7996e 0x7e60fc88a510f2 0x39ae19e87610dad 0x126637686670931) (w 0x124a73dc5e716f5 0x179c43c4e7d8cce 0x37be17d8dee9cff 0x3a06731849f1149))))))) (q (q (q (q (q (q (w 0x2292739ce631ce5 0xb6441a4e83893a 0x2d3c0d681b310ae 0x7040df82fb0b3a) (w 0x224c739830f1102 0x2b9a16cc8791d02 0x143429a88ad0d3a 0x7e445481c1037e)) (q (w 0xb64447830f1102 0x398c2e888a483f3 0x152424c459d9136 0xcec30d839d10ae) (w 0x16c42da88ad0662 0x1d9c5478ca91afa 0x167434487ef0fc6 0x22940e181bf1136))) (q (q (w 0x223c18788811cc6 0x300c449430f85b2 0x16761878e63114a 0xb644478cdf061d) (w 0x3a0fcc59d03f2 0x30ec34442d98856 0x17fc634430f8bfe 0x15c089459d912e)) (q (w 0x21f45308e2a906b 0x38ac43e4ae783f2 0x174c2ce4c0383f2 0xebc2e2459d912e) (w 0x174c44b4c3b83fe 0x127c4494c69871e 0x35f61fd83d09953 0x15fc0368aeb0b3e)))) (q (q (q (w 0x225c44d8681071e 0x172c2e985d110f2 0x222c35a889f0d12 0x167a731cae70fca) (w 0x19dc7304e7387f6 0x222c73188a51cc3 0x224c3798b969cc7 0x1d443ee869b0936)) (q (w 0x38ac42b88ad0662 0x6fc5b28b0515fe 0x7e443e81c30382 0x224a715ce63089e) (w 0x12747314e818936 0x38ae71588a51d0b 0x2b9e7158ae70ebd 0x229417c8e7f0d2d))) (q (q (w 0x38ae57388811d0a 0x1a743ee87f51771 0x70c0e086f3115a 0x3a14452844f1d02) (w 0x225a715ce2b1cc6 0x3a144528e2b03ce 0x1a52573cae71102 0x97c30b4e2b85ee)) (q (w 0x2c8415e4e638812 0x22b43af8b049cff 0x6fc34d86a70cb6 0x7e443e81c30382) (w 0x7046e682c09d03 0x3a160fc887d037a 0x215a743c2f91a41 0x2d944568331172e))))) (q (q (q (q (w 0x1d444c88b0515fe 0x3a1c4408e811806 0x6fc24d88930dea 0x3a0c0fc887d089e) (w 0x1a425cbcae71152 0x22a45cb888b0cfa 0x27f43af4e8195ce 0x6f40e081bf159e)) (q (w 0x22024fec1f910fa 0x22b46e689fd02f6 0x2b9c4548e810dde 0x21e42f38b971116) (w 0x127c285889293fb 0x2b9c4548b05115a 0x27f44528b971116 0x41442b81f910fa))) (q (q (w 0x142e0e081bf05be 0x32a26e6c06d0229 0x142c58288ad0de2 0x229457388a9037e) (w 0x142e0fc887d13fa 0x127c4498c691a61 0x222c57388a90d12 0x3344fe88a5172e)) (q (w 0x264453087e31442 0x21f40de850b0ebe 0x107c2bd450b83f2 0x2b9e1a183689443) (w 0x31a607780df0efd 0x222c17a8b4f1c02 0xa5c5394b97972e 0x2e5c0c781b71026)))) (q (q (q (w 0x21f40de81c110f2 0x32a4285888103f2 0x2c3a285c9fd114a 0x2fcc447481383f2) (w 0x2e0a4fec6610a16 0x215a587c6610cc6 0x1a5242bcb6f0a92 0x27f44564b978602)) (q (w 0x1ae4267869d1126 0x225c45485ff0d7a 0x222c5cb86750ce6 0x21e459088011cc2) (w 0x27f674288790bce 0xf32544c89f1511 0xb62654c39300c6 0x27fc24b8a5d08b6))) (q (q (w 0x32a4695877f1786 0x227c2bf83ab0b82 0x2bda16cc50b111e 0x34443f188ad151e) (w 0x297420f800f0d12 0xeb402c8497079e 0x1744285888f113e 0x27f445282d91136)) (q (w 0x174471d8af68eff 0x229244fc9fd114a 0x125257bc9fd1c76 0x16d41ce8ca91c82) (w 0x17440e181bf15ee 0x226c3bf89fd114a 0x70e285888f05b2 0x15145448e5514b9)))))) (q (q (q (q (q (w 0x301430d8d1115ca 0x225c2e981bf17de 0x22b44fe88a50386 0x70e285888f113e) (w 0x7040e18e7f0f91 0x70e0fc887d037a 0x125c22d841f1511 0x39541e78a5d13fe)) (q (w 0x226c285888f0756 0x13fc72741c38386 0x70473f87ee8eff 0x1a240fc887d037a) (w 0x27f445281c30b96 0x225e22a8dca8387 0x226a0e1c1c31151 0x21e42f282d91b3e))) (q (q (w 0x29843dd87e50b3a 0x22940e18c030eae 0x1acc33841c393fa 0xb665b880c7025a) (w 0x37322cec80315a1 0x1d4415e46b38366 0x7e443e81bd0382 0x220417a8dc2913f)) (q (w 0x6fc44f8991159e 0x22a6066889f8382 0x2bde2858a6b111d 0x1284449856b0785) (w 0x124c57b8c691116 0x227c285888f0386 0x2644567888105ea 0x6f445482c10ea2)))) (q (q (q (w 0x7e443e81bf0382 0x2e1a44fc9fd114a 0x30ac173801f0662 0xbd444f866f08ba) (w 0x26443b78acf1102 0x22a4160875114c2 0x6f40dd81c1037e 0x7e443e850b111e)) (q (w 0x7c0c78812837b 0xbd41738c2b0662 0x223c22e866f0376 0x3bc73341c18a16) (w 0x7ec1eb80610232 0xb9c1758a89056a 0x224c371853f0a8a 0x70417a8bf30926))) (q (q (w 0x2294285888f0376 0x6f445681c313fa 0x17441d5889a8377 0x29843f2868917aa) (w 0x223c25088931806 0x22940de88ad0a16 0x2d9442b41c193fa 0x6fc60187511322)) (q (w 0x142c44781bd115a 0x6ec44081f910fa 0x6ee43c81c11116 0x269a0dec4091c99) (w 0x19cc66841bf87fe 0x70e33b8a488383 0x32520fcc0f110c1 0x1a046b943ff8b9e))))) (q (q (q (q (w 0x204e3428c588a17 0x242a42bc5db1241 0xbec1dd48618d06 0x20d617a88348777) (w 0xd9243cc5cd18b9 0x1a9c62943658326 0x22060cb8ca290fb 0x30c2445c0031219)) (q (w 0x17b4306488f8de2 0x224e0d08b0c8c1b 0x34121f4c3eb07d1 0x1a1471743eb8336) (w 0x227e14a8cdc9137 0x154a15cc2f30571 0xeea2a7c54f07ba 0x1bbc43e43bb8562))) (q (q (w 0x21f602d888a8aa7 0x222e1e6802d19c9 0x2296463806b1059 0x2e5424a8aab1855) (w 0x131426683d29153 0x242e0098cc2915b 0x2b92160c1d10581 0x112c2bd490d8de2)) (q (w 0x8a413c8b28934f 0x21860ee8861044a 0x32724fecafd0b61 0x7ec1124a4992ae) (w 0xfec30b4a8980ae 0x2c00180f8959f 0x2bf607b8cd895ef 0x62c0c681a50275)))) (q (q (q (w 0x3fc15582de961b 0x2ca606e81168557 0x3c43428d5906e9 0x147c28c894496e3) (w 0x219c28b88769807 0x2bcc5dc4c039806 0x35ea602c5ff15e7 0x67c4194c319722)) (q (w 0x664407419f9022 0x2e3a0ccc19f032a 0xbd41b9419f8bee 0xa8c5634b8f8cc6) (w 0x28865108576958f 0x1b3a629c6ef15c9 0x9bc3264c5989f2 0x96c68e4c5d84ca))) (q (q (w 0x287c0b18165050e 0xec0844287830e 0x125a084c2dd05b6 0x11424b4c698096) (w 0x27364e68688992b 0x16341f886031479 0x2caa1f8c1bb0b1e 0xe4402f4c9d8756)) (q (w 0xc02a8cfa80bf 0x1a8c29086d49947 0x14842928a3c9953 0x37f440045218376) (w 0x112422180089987 0x22dc30886c699a3 0x19b3 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372529668),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(15,12349341829),(30,13208337187768711176199),(47,959381083127947397),(56,3166850113202627131669032778891504861430579217),(67,26125523834744210752942738446213621525698821931025),(95,129660319644891343849947155),(99,100067639189659),(112,968373436358566035),(132,767606847874518221259964399634),(135,67),(149,75564874335441879278280861),(152,1491011),(155,1013431976714674336),(158,1053968221987332231),(166,125908847075476),(189,136904768659639),(204,711654512695975969),(207,9408915964908889538722),(221,35),(222,16913375373),(223,125359158239381),(224,1148557009912430780),(225,1121517267924459668),(233,1315079681447600132),(234,1315106069726666756),(242,810742502202318980),(243,16711983287),(244,1026919682631049348),(248,1324087980348203014),(249,1324114368627269638),(252,99515802632276),(258,819750800968704134),(259,1035923583082487942),(260,1035927981531652230),(277,14499618255385133416482),(310,1396146124410445839),(312,120960574922900),(315,128452426897000134244352014),(321,113260906021007),(323,4746633559128831132593560606687380),(339,51177427936561353333940232210601787396),(341,1396163716931960851),(348,76775977050998992453042334),(352,11363649242107861958661),(355,206716307038309),(357,846777897163456660),(362,104465954169013),(364,42208100637574250414168774627279741083),(387,15975429841075831193626),(391,4612231011163683127332),(393,1053947328648847525),(396,8633927506343123763357),(398,9335106447525364908189),(399,176480005750876),(402,76774980719648480066527374),(405,138551150149788),(407,1720444885033271351),(423,9408893424920318804130),(431,139650796011678),(433,1148554810553540792),(434,3209981195945246973981),(440,80273342496835),(441,1040432681274720425),(442,959367887847833764),(444,16443564247),(445,887298196832829572),(446,896305396087570564),(447,950348591616016516),(448,124804368744580),(461,1026937276964839556),(465,1468220762757849094),(472,122060220784775),(475,1035945575865442438),(477,125906229469331),(481,12349415584),(482,127557309071529),(485,8523332619641111781512),(489,15053020595190753755202),(491,923326993851793540),(493,932334193106534532),(496,986377388634980484),(498,119860593524899),(500,37783433336941040001228877),(501,572017632325533727),(504,484579704875981214396874133141171615416356),(511,13208413748962577801223),(519,13208337187768711651407),(553,2150158273189152981948456065581074),(560,981902380739747986),(572,120960574849172),(575,1130537661654278292),(588,9408911456363406213310),(600,124826092304153396034289690),(605,9371954918370355814558),(607,125908847075509),(643,1135030266232471708),(645,125908847075538),(656,2576128491667288936085707345477676),(679,1144037465621446814),(681,9408979025203169960124),(704,15436906723),(716,5192923331459341344516256164389012),(718,1616862093402497118),(721,1062977070777794724),(724,131401304367238),(735,1121523314164293758),(774,307042076661112988414421516332),(779,130307430383788),(780,138554371571884),(789,13503584176538181550126),(794,139654017630414),(795,131407076245678),(796,139654017433774),(813,1878068121400131634),(837,123707407540383),(844,139104932864169),(853,139102516822173),(855,1148548761762881695),(857,123706400809108),(859,1711436585126035547),(870,1153060608667254972),(872,1148536116574019782),(895,14351864145614343290884),(896,1153061709319880894),(897,14499438098204019703812),(898,14647012050793696116740),(899,9187541525778134745284),(900,14352044302795457003554),(901,14942159955973048942596),(902,15089733908562725355524),(903,628947293065874661473380483220),(904,1878069770264682516),(905,1121523314164293729),(906,3514653),(907,1445714860993806384),(908,3137845),(910,3318029),(912,3481873),(913,14352044320389790793794),(916,3186971),(917,3350811),(918,3416349),(919,227806659927749071908561387532),(920,139104663568468),(921,3547421),(922,3383583),(923,3547423),(925,3252517),(928,3252519),(930,14499618272979467206722),(931,14794766178158820032578),(932,14610298719827390726178),(933,14905446625006743552034),(934,15089914065743839068194),(935,14942340130748496445506),(937,1720444884831887391),(938,169882935984220),(941,115154169283443240294711316),(942,136901949841586),(944,3137847),(947,3547447),(948,3252551),(949,129202415255684),(955,3547457),(956,3252569),(958,3318087),(959,1139528917520195732),(960,80273342496875),(961,92368775725188),(962,14610298737421724516418),(963,1026900988382969956),(964,954843394345042004),(965,1134987379439861884),(967,1143994578694602878),(968,9003038029852519579796),(969,123709488251039),(970,3514709),(971,3383639),(972,3449175),(973,3514711),(974,1153058410180960485),(976,963850593599782998),(977,819735405523927094),(979,1035908187637710950),(983,3514721),(984,1008886589873487968),(987,3416421),(988,3449189),(989,3481957),(990,9445881521099197128919),(992,572025879065829414),(994,3449191),(995,3481959),(997,1396149973036482579),(998,810728206269186100),(1003,3481969),(1004,657604719426961424),(1006,1860053722890649650),(1007,14020556937442922496125),(1008,66527433195552),(1011,3121529),(1012,12349530275),(1016,4686017987454964072479),(1017,9335065928322052685958),(1019,810740302977540228),(1020,981901280825409620),(1025,3137895),(1026,1117012568181407864),(1033,990909030104211589),(1034,4612068853535994019869),(1038,4686017987454964064273),(1039,1396163716932059167),(1050,824251651279978631),(1055,968375087236456583),(1056,8560329705973257527465),(1067,139104932913336),(1072,38884624962770200765417829327782944904),(1073,711649014467035166),(1084,1612358492500041798),(1086,8523422683936004055175),(1088,175925014814737),(1089,4686035992508094652447),(1090,9408893443614701092999),(1092,77380587633871627382128813),(1093,8560316187477793742984),(1095,9408979013657022865618),(1097,563017030140674077),(1099,1139534415213011092),(1101,9482765981703577469109),(1103,68725651120160),(1106,136348636741648),(1108,64987068543702455215489078),(1110,123314344747336099095494722),(1115,77380587633871626778149068),(1128,633901773675283912484691009733),(1139,13221953669),(1140,9445872501804441968788),(1151,1040453574143000708),(1152,229256563998821),(1153,139654017433777),(1154,210564866326629),(1156,4686036000206823546911),(1157,8634058124478226407589),(1158,1148557009174143198),(1160,11437553330685045284895),(1162,544992733207896084),(1163,77077654905422054654574754),(1165,1116972980930379896),(1167,66527433310240),(1168,139104932921528),(1169,572023680109117471),(1213,175925551693855),(1214,175925551685661),(1215,1008923976489967670),(1216,1035927977974374454),(1217,123159665344633),(1218,1720444885033271358),(1219,14093884498192558907423),(1220,1720444882952806462),(1221,1121489226619396244),(1222,33249445004552116728627268),(1223,108313439240333),(1224,3383607),(1225,14093884498192760234015),(1226,3416445),(1227,14056855885013754445856),(1228,5192928284428129180262052457103517),(1229,1071984270166614182),(1230,1720444884832018494),(1231,1153061708313116883),(1232,837758051981418645),(1233,4462669916623847844076646281920645),(1234,115463853326531619990200342),(1235,1153045214430232721),(1236,9445872506202152935572),(1237,1396149973036736534),(1238,11437373172956055117855),(1239,1148557009912430812),(1240,9445881522748330311893),(1241,3383679),(1242,3137917),(1243,4686035996358398689309),(1244,4686035992510107738141),(1245,14430101663),(1246,15101255887),(1247,279253416822439958),(1248,118211795656837),(1249,3121521),(1250,37783433363966486458892368),(1251,134702322122872),(1252,123707407458440),(1253,13208364209916567396422),(1254,25703686248),(1255,9297978755151536250903),(1256,810716110701461556),(1257,1098995421160833117),(1258,9445881522748867182780),(1259,140754200363221),(1260,8264970076630870327392),(1261,12416122932),(1262,9408979012007419617453),(1263,1148557009912496360),(1264,3449141),(1265,13577348634285194215472),(1266,968365188880334983),(1267,3210012722242485739540),(1268,1148519072331514015),(1269,140754199969961),(1270,1153022671891398710),(1271,1148519072331612319),(1272,3416405),(1273,887308094182588581),(1274,9003074083391570215081),(1275,1044962122311327910),(1276,2629941),(1277,15348127970173423058976),(1278,886458763938104537795170590758),(1279,15503909074),(1280,140754468937912),(1281,1099002018432434381),(1282,9445881522748867313852),(1283,14899929223),(1284,140202162249863),(1285,120960574963893),(1286,1720444884831944759),(1287,140202833797255),(1288,3137857),(1289,9408979022453115945148),(1290,8412724170455587283040),(1291,896317493198864519),(1292,2629943),(1293,101715295535132),(1294,81919253839900),(1295,999886538988011662),(1296,1153045214430617760),(1297,117109263867956),(1298,92368976642100),(1299,1724939137671037008),(1300,3023207),(1301,136905640345652),(1302,140202162569375),(1303,819737051435286580),(1304,136905573728425),(1305,1116974629257904180),(1306,139104663273524),(1307,1143996227424780340),(1308,1607844447579144240),(1309,13577375661930272391216),(1310,2150158270771006118241827568320546),(1311,9002970478057333629075),(1312,968383332164452484),(1313,16443433158),(1314,1121523864993988743),(1315,117109263868038),(1316,1026940575633997924),(1317,855785096552456327),(1318,104465954168979),(1319,9445872513899069612189),(1320,140202162667679),(1321,117660160016436),(1322,87421711712392),(1323,1139527817807241364),(1324,92369782546462),(1325,12415582260),(1326,127557107761288),(1327,139654017376430),(1328,3416373),(1329,12416016438),(1330,101716167950390),(1331,136901614174262),(1332,76775091584784699926102177),(1333,14430126215),(1334,117111746961555),(1335,69822808715649119333662852),(1336,4686035992507624718367),(1337,238718271262851104),(1338,1013431972687224913),(1339,14430027955),(1340,76473782561664169179316385),(1341,88521222914078),(1342,1044936279962443912),(1343,3449209),(1344,77380661434346623051677854),(1345,544992733207715869),(1346,544992733677486097),(1347,123709756727431),(1348,8560118013149324804231),(1349,123705595429000),(1350,123709488152735),(1351,3383655),(1352,1144051210926227582),(1353,1720444883154198590),(1354,116010826260646),(1355,9335052421375286984858),(1356,1148557008301629628),(1357,1153061707440586911),(1358,123157718433888),(1359,38388006954236044078727216),(1360,1040432680804884615),(1361,631419544522307659467483906184),(1362,9445872513899808129203),(1363,9224371956933029240979),(1364,85838345315523856779345932),(1365,12349366326),(1366,571987392601571360),(1367,3121461),(1368,1035944471051493460),(1369,169882936098908),(1370,208915598712924),(1371,1711437685778554909),(1372,117111746961556),(1373,1044961022799683748),(1374,176475173437460),(1375,10738630801),(1376,210564866326636),(1377,4686035995256873697318),(1378,106389051217826614903808017),(1379,4686035998005652791334),(1380,17181909173),(1381,136901613240372),(1382,12349145109),(1383,130307430424748),(1384,1720444884832018526),(1385,175926021455889),(1386,9482747975546707083364),(1387,572025878327312416),(1388,175928370511903),(1389,886453928013460644046087569414),(1390,21475098641),(1391,828755250907422853),(1392,1441221702968410143),(1393,1441221706256875551),(1394,1153061709319880926),(1395,175930383532063),(1396,1035926878865449012),(1397,623995532908949338447685451972),(1398,9335106447525834768546),(1399,210565000568924),(1400,169328482099236),(1401,114861087508179586827198500),(1402,1139531116677685405),(1403,954862087519248519),(1404,76473561146694288360972484),(1405,9335151503865355395219),(1406,7859209291242790887558),(1407,1396149973036736550),(1408,8633900483645847994530),(1409,1711437685778645084),(1410,1396185707164639270),(1411,5132053807939250390002940544860292),(1412,4686017987458655625286),(1413,1026920778988101686),(1414,67103426624814251013980302),(1415,9039940542241825022120),(1416,279252317310812180),(1417,8302025743298779676831),(1418,176480005865580),(1419,208915598884909),(1420,115466435870718985784246321),(1421,14020088513049064480837),(1422,9002857885867559002276),(1423,70730683680981960566825122),(1424,3547445),(1425,1148555359906676799),(1426,114861087508179586827198532),(1427,9408830389920510238877),(1428,101167217770643),(1429,123709756727494),(1430,9002839869819446468756),(1431,136901949841589),(1432,9335097462319832473764),(1433,1720444882952634419),(1434,124833028428544996094173222),(1435,8560320698775009263749),(1436,572025878327255072),(1437,9408965508355497320607),(1438,1157562009875103927),(1439,14430126175),(1440,66497856775239681491239059),(1441,208915598639155),(1442,14020912673430140526612),(1443,104465954168883),(1444,1144031964371361887),(1445,7748434239113395339411),(1446,959367336615452819),(1447,101166412464276),(1448,169333045501972),(1449,1927609366165757972),(1450,936835043887792261),(1451,136904768659640),(1452,139102651064477),(1453,138555176722556),(1454,140754200363177),(1455,17613853160286055090968586459025743899),(1456,136904768790712),(1457,12349243425),(1458,1396146124611698719),(1459,279252317310844960),(1460,14130692406402655993924),(1461,1711436586065633372),(1462,136904768659625),(1463,14899929301),(1464,68916630859771112412479620),(1465,1135011022027194523),(1466,5111711970865893116038532394287244),(1467,136900540366996),(1468,136904768422069),(1469,16712007861),(1470,623995531322313148935049543828),(1471,14093884498192760496183),(1472,2287643989510319243286),(1473,69521167673649961752740008),(1474,140754200207544),(1475,21476155454),(1476,140754199961769),(1477,1044962122512515238),(1478,1121523316177813670),(1479,134705678049449),(1480,196271215050844),(1481,196271215165548),(1482,14430027923),(1483,136905574121641),(1484,1121522215256899720),(1485,117112082825397),(1486,66497856833789775383339156),(1487,2576140873485644109582156943425570),(1488,136905574113464),(1489,33249445004553216239992870),(1490,9445746396066401747101),(1491,69521019982603231002116230),(1492,101166278246535),(1493,1040457421293019305),(1494,9002839869819446362245),(1495,139650191056927),(1496,1607845547359404080),(1497,13208422760010325221446),(1498,1153045214430601376),(1499,1153060607928934560),(1500,208915598884965),(1501,9372081014208897974367),(1502,70427862038360933633769640),(1503,117111142907997),(1504,136904701681848),(1505,1044962122310688903),(1506,1396163716932083743),(1507,37783433354957087375491120),(1508,1022420481855627428),(1509,1022418282630906004),(1510,118211795779765),(1511,9445800442560800989344),(1512,1067447680156934276),(1513,38388006945228844220153904),(1514,140202833797318),(1515,1040432681274720391),(1516,7674638256169192398983),(1517,8781650092015765151889),(1518,1711436586065502237),(1519,1135011021691650204),(1520,1711436585125978141),(1521,8449437547608159715461),(1522,77380661434325732129390767),(1523,12282405039),(1524,1445725306757038142),(1525,4685968442362444513312),(1526,4685936917165052919840),(1527,13208364209916567396390),(1528,1044962121102721159),(1529,140202833797330),(1530,4685936913315822567455),(1531,101167352037439),(1532,101167351193639),(1533,13577375654783514107952),(1534,1148555358832025663),(1535,187470893678624),(1536,828762948696850495),(1537,1144031963700273247),(1538,14021128846213060010020),(1539,208915733127260),(1540,86871083065377),(1541,5192928284428055190603983178080418),(1542,6494006103054195196039),(1543,1139534415481462938),(1544,1153045214430232671),(1545,4612140932571448344608),(1546,4686036011753105244222),(1547,77380661420841874503745735),(1548,1720444885033402430),(1549,1720444885033213983),(1550,9261364533069014925476),(1551,8486322015906839584791),(1552,1026919679208005684),(1553,1144039658134380649),(1554,1026920778719633462),(1555,1135032458745421929),(1556,1026937271394050132),(1557,63777626210742465494925444),(1558,1387155418031472669),(1559,5192923331761572835450359744471250),(1560,4612172463818771496996),(1561,391843407708020756),(1562,8781695141208057634985),(1563,1720444882952609847),(1564,9002857885867424759941),(1565,1044962122310951047),(1566,130307430383781),(1567,1153061709319749822),(1568,15053020599039849799746),(1569,9335151509363249086643),(1570,13577299091390624038989),(1571,16846086342),(1572,175930383720496),(1573,130307430523052),(1574,1148536116573946015),(1575,936862535100989575),(1576,1139527817807437981),(1577,1148557009912447198),(1578,140202162667727),(1579,139102516822221),(1580,76473782561670216627486877),(1581,9150553446643297149048),(1582,1657381842846081063),(1583,14094708658021262041135),(1584,1144034165945630846),(1585,7674638256169058181253),(1586,579421832369791269522193391749),(1587,14093884496543291498527),(1588,122060220457095),(1589,140202162692255),(1590,1860056471401062422),(1591,13134644787616139747396),(1592,123615801299355078483943430),(1593,25503432811),(1594,208915733127269),(1595,14020660528483910279252),(1596,208915598762076),(1597,118211393142943),(1598,208915598639163),(1599,1720444884831576111),(1600,62871706577752443885592712),(1601,1603340298196131876),(1602,9002961468658854166676),(1603,940942028867007175288410570820),(1604,886461786031288140784453672992),(1605,4464598511778850947140),(1606,9445881522746920722591),(1607,13134568226422474448964),(1608,210015244501051),(1609,1071984270166999255),(1610,122060220211335),(1611,8228216230858358964254),(1612,108312969494662),(1613,175925820129311),(1614,127008694296791),(1615,14020966716625668907040),(1616,14429184071),(1617,68916594074382001775976583),(1618,1720444884026376251),(1619,623995532539951397781544075412),(1620,1720444884026613847),(1621,70730204196258027511496836),(1622,1153061709118554175),(1623,981902380337037398),(1624,29058646048),(1625,28186230816),(1626,9335169515514481582200),(1627,314470019275912684102266372134),(1628,1860056473280430142),(1629,4612154448320549060676),(1630,127008492937429),(1631,14899929159),(1632,1044962121573073032),(1633,25568985136),(1634,2941239),(1635,563017030878871584),(1636,119688342092277903713206338),(1637,8228216247351033626654),(1638,1720506457818644542),(1639,1121523315238346888),(1640,8634089656273022886021),(1641,8560329703775375245478),(1642,9297978721614351212598),(1643,14899962071),(1644,77380587633871626241147053),(1645,127557107327109),(1647,15503966423),(1648,118211594543263),(1649,1044949476047986823),(1650,8560316187477793636484),(1651,70126220951332925597876358),(1652,8560298169780749336712),(1653,1148545463832297679),(1654,127557309087877),(1655,8560316187478465282246),(1656,226503556464672),(1657,8486452634595120971910),(1658,131407076245695),(1659,9445881522747927675086),(1660,981889732597473426),(1662,1053966022494265479),(1663,136904768790711),(1664,1720444885033402462),(1665,52292129844532700460974216),(1667,139654017458350),(1668,1787957642321502212),(1669,1468220762757849127),(1670,1396172513025081391),(1671,11437445226701466550279),(1672,140202431144134),(1673,9408961004756541432034),(1674,1153045214564835488),(1675,1153045213557817503),(1676,38388006945228844958449744),(1677,67102983767833649421090950),(1679,77380661420840223558320302),(1680,139104932864184),(1681,101165808386193),(1682,1121513419298078868),(1683,92368775749764),(1684,101166345355316),(1685,15503909011),(1686,101167217770629),(1687,828754701621395602),(1688,1139534415078654100),(1689,5192923331761572835453108523466949),(1690,1720497661725851703),(1691,14021128846213060010052),(1692,1153045214564941983),(1693,127557309087913),(1694,9003056068993060470917),(1695,756690505009897493),(1696,828762948696703111),(1697,14430150791),(1698,125355600846953),(1699,4686035998008270110749),(1700,968382783885336742),(1701,13577290084191100600337),(1702,950348591616041092),(1703,16711983288),(1704,101165741252743),(1705,1720444883556876350),(1706,1720444883556900895),(1707,1049447026616762533),(1709,604183654732200676539210301572),(1710,7859159753297432559764),(1711,92369514045574),(1712,9187550532977523703905),(1713,1121526065091354820),(1714,14430150854),(1715,8117526753722108256404),(1716,959366237707739270),(1717,1121527164602982497),(1718,8265136760400524206236),(1719,1098999269653364805),(1720,1098999269787607236),(1721,1099004217925476562),(1722,226503556333585),(1723,1616862093402554430),(1724,57128128270896396512624776),(1725,1603340847884836900),(1726,1067480668794552456),(1727,9224471042172816867506),(1728,123707407442068),(1729,1031427680908943508),(1730,38388007008278688777617437),(1731,5192923331761572821935160869372066),(1732,114362498449541),(1733,139102516387973),(1734,572025876649533493),(1735,120960574529669),(1736,1031445275242807492),(1737,9445881514501254799550),(1738,4686035991409052614685),(1739,125908847091925),(1740,1013431976714305681),(1741,1013431976714281105),(1742,1139534415078768836),(1743,25233924199),(1744,8302034753246813479069),(1745,140203236532439),(1746,9003056070092773687460),(1747,1148557009174143191),(1748,21476401200),(1749,1116992775226917012),(1750,549711270947254738864305225870),(1751,1071984270167023831),(1752,1013430876867518624),(1753,15385147558008279416877),(1754,8302034746649542385821),(1755,1121530463137497257),(1756,120960709206197),(1757,10738704517),(1758,27918278760),(1759,125908377288852),(1760,70126147096801536703266948),(1761,12349415572),(1762,140754200461541),(1763,9335178530960543547549),(1764,17181909221),(1765,1139534415078768788),(1766,11342708884),(1767,16712106153),(1768,1148557009039925461),(1769,1044961021927227590),(1770,87970863521925),(1771,87971467501701),(1772,1044962121103302792),(1773,140754200461493),(1774,1148554810553598177),(1775,140752589545631),(1776,9445746397715132317841),(1777,14430126287),(1778,10671521937),(1779,226502952501268),(1780,25703202848),(1781,572024229194088480),(1782,828755250907349137),(1783,815244451958128785),(1784,1148557009912316094),(1785,140754200461543),(1786,1098995421161300116),(1787,101166412365957),(1788,16040902799),(1789,12349243525),(1791,175928370511901),(1792,12349341831),(1793,175934679031837),(1794,8560329705975069728903),(1795,75264266387692935362035880),(1796,15235473606),(1797,127008828481671),(1798,1153045214564941981),(1799,16711999669),(1800,9445746397716004724893),(1801,1396185707164614678),(1802,1396185707164639254),(1803,101167217770653),(1804,138551150149807),(1805,9445881521098660233422),(1806,968387732627292295),(1807,633902378359523121837267746975),(1808,9003074085041039229141),(1809,140754468937960),(1810,169328482099220),(1811,136903493353641),(1812,16711852201),(1813,1121530463204597929),(1814,169334790332466),(1816,9933226017),(1817,139102651064525),(1818,75264266387694584629477544),(1819,27649843304),(1820,1044962120297414791),(1821,24093073512),(1822,1044962122512277639),(1823,10738630791),(1825,1098999269652856979),(1826,15503909077),(1827,117110136447136),(1828,70126220762165797121491079),(1829,8302025739450421870751),(1831,1139531666433941652),(1832,544992732737953821),(1833,15369674899),(1835,136904701288617),(1836,140204713124024),(1837,70126220762173494038659208),(1838,23958855784),(1839,106389493953196283132256288),(1841,15906668685),(1842,136901480038463),(1844,117110337872008),(1845,1400689311288770615),(1846,544992733677477917),(1847,25234841721),(1848,828762948696875143),(1849,73753035317191154398240964),(1850,175926021447709),(1851,1044936280432255140),(1852,125908511531156),(1853,16711590057),(1854,16846143703),(1859,139104932864183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2710907,get4 s2710907 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2710907 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c25afc1bb16bd 0x6ec5cf40718376 0x1bfe0dd86fe973f 0x1c0a000c1bb0001) (w 0x6ec38647038376 0x1c160dd87048e1b 0x1d2a385c1bb0e15 0x6ec043474b8376)) (q (w 0x1d360dd874c810f 0x1c223a4c1bb0e91 0x6ec11547098376 0x28f60dd8a3c8457) (w 0x31c2153c1bb054d 0x22b42b041bb8376 0xa5432086230e9a 0x89a456c2690bde))) (q (q (w 0x22da638c05703f6 0x130c1f382270bb2 0x158451e806703fa 0x188c37d882d12c6) (w 0xa5414b8d550c82 0x23e445689310cfa 0x66c2ab86d312ea 0x1a6c54989850bde)) (q (w 0xa3408786d90d4a 0x147c1a186db04d2 0x19065ac884a84d3 0x2fb4456c5df12c5) (w 0x36c073891a99bb 0x7f44cd82e899f7 0x2ccc0cd8b109a0b 0x258a68ec3430a3e)))) (q (q (q (w 0x341630d8d050c3a 0xb5c682826919b9 0xda43ba87af0db6 0x9a61a1851f0336) (w 0x89410f828d19b9 0x23e458281eb19bb 0x26440e6851f04d2 0x66c1a183690eda)) (q (w 0x1d0c30e81f284d3 0x2e4080826f0e16 0x9a45328c6d160a 0x6c28f86db00da) (w 0x34741b4876d1322 0x9a6087819b0686 0x1d0e385874303e5 0x2e4080826f0b5a))) (q (q (w 0x264428f8c6d160a 0x25fc72788ea9a0b 0x173c479497f85ea 0x18f42b04d5991e2) (w 0x12842ab897f0986 0x18f417a88fa8c7b 0x9a43448d051b86 0x147c4c286db021e)) (q (w 0x29fc3b6801b019a 0xda43ba87af0ee2 0x9a60cd83431a3a 0x49c0b9803702e9) (w 0x278415e41bb8376 0xd0c28f8b3304d2 0x9a61a1819b1966 0x125421284b30aa1))))) (q (q (q (q (w 0x19f45b7847b0c7b 0x128445d88b908aa 0x1b4c46488c7093e 0x25fe066855702d6) (w 0x25fa4f0c5d71b5d 0x9a41a1851f130a 0x179c71542699a3a 0x32ce385874a92ff)) (q (w 0x1e12682c6731b9d 0x36be21b84a50ef2 0x2ee05c80bb02e5 0x36409387290e49) (w 0x17bc21b8722824f 0x66c0bb841b1526 0x1c8e28f83430db6 0x22a394c6870949))) (q (q (w 0x1c1438f87850872 0x1e7c394848d0072 0x49c0a085610e46 0x5cc0bb82750836) (w 0x1e5c00d85ef1312 0x2a4c39a819b0176 0x147c36c86a50db6 0x17bc62040398686)) (q (w 0x1e1420d81748117 0x22c2b084d50282 0x17bc08187050e1a 0x1c9406c8a930db6) (w 0xd0c28f819b0176 0x1a1c3cf84a50036 0x15842098dae8117 0xdc0ba81270282)))) (q (q (q (w 0xe404586ff0206 0x2ec00d86870bde 0x1b6c54987350336 0xd0c28f86d90d4a) (w 0xf4c39581ba806f 0x3542b08413086e 0x1a942f7803708d2 0x2ec36d8a930db2)) (q (w 0xd0c28f819b0e6a 0x1db43ba87af021e 0x34741a1819b06d2 0x2ccc0cd8b6704d2) (w 0x38aa01bc3430a3e 0x170a01ccb8f0bba 0x22e2bf81fd0bb2 0xda05dc5e71ced))) (q (q (w 0xde0cd83431bd2 0x15f430e85cd196d 0x754385873c8207 0x6c4033811a824f) (w 0x1d243a081f08283 0x6ee2f18cfe82eb 0x4c004800f0f61 0x1c341e941f1929a)) (q (w 0x9d622e849284d3 0x170a20dc6691549 0x5a221cc66d0bbe 0x2c7a252c25f04ba) (w 0x12f409d44d5838e 0x325408a471f8192 0xafc00d81268e47 0x8dc1934127857a)))))) (q (q (q (q (q (w 0xbbc58e4729845a 0x7fc1da85c48e57 0x14542878784876b 0x245c0fa8b008e7b) (w 0x3545a2474185d6 0x26264ca8a6109ba 0x2a4e07682f117c5 0x15d2552c34f0dd9)) (q (w 0x25f2580c40507f6 0x2c7e19d82dd1432 0x2d161c880ef08f1 0x45a5c7c5d71c41) (w 0x1a744ce4be381e2 0xe3c340859e996f 0x2a7a68ec5f90bea 0x32fc2db4a9f8c3a))) (q (q (w 0x36be3038a3c997f 0x16826f4c5e51a39 0x27cc2cf4dfd839a 0x17d411989f38b42) (w 0x33448a4e218bf2 0x3906526876a9c5f 0x393606e80ed0ed5 0x395607480dd0275)) (q (w 0x8e411985df0539 0x399e0c987f09cc3 0x253473bc1b70235 0x39fe1d5893f093e) (w 0xa7a740c0df0231 0x8cc107820d1cfe 0x39842e085c30472 0x1a22730c5f90bee)))) (q (q (q (w 0x398414e4e7f94fe 0xa72730c2390466 0x39844b54e838466 0x2bfc480875e9cc3) (w 0x255c33c869d11be 0x1a5447b833d12de 0x25342df8d211782 0x17040f5820d03fa)) (q (w 0x17dc2ee85c31ac2 0x8cc14e8e610bf2 0x1241924e618472 0xb4060837c9d0b) (w 0x39c06d837c805b 0x1b1a744c1b1022a 0x3a2e2fa85fb0cfa 0x30d62fc85f71869))) (q (q (w 0x1fbc3f187671669 0x3a3622a8d9c966b 0xbaa747ca950925 0x10cc3274e9185ea) (w 0x1ac1e84e93851a 0x25cc2a486ec9d2b 0x17ec29a86ec9d2f 0x3a5c4384e998bee)) (q (w 0x17ec198833b067a 0x2ca43b54e978bee 0xa343f04e9b80ae 0x25340db829e9d3b) (w 0x46c734892f0942 0x1b417d82390466 0x7a4015811c9cd3 0x33408a4e9f842a))))) (q (q (q (q (w 0x23dc751c9151d43 0x63c74f822505ea 0x34744ab85cf0fc2 0x24fc24e806d125e) (w 0x39844b0828d0466 0x23da734ce6911be 0xd9c1988e971d22 0x34744ab4e9f851a)) (q (w 0x29fc6cf4d1d8b9e 0x25847348e9f0ee2 0x17ec3de47719cc2 0x19cc4ef47bd8bee) (w 0x14f417b835a93bf 0x1bcc37386e50d2e 0x8f411c85f70bf6 0xf443eb8e929cd3))) (q (q (w 0x1af41c187fd00da 0x17fc2be84cf1976 0x19dc4ab892f0b9a 0x253418086950cea) (w 0x25bc73089611cd2 0x39a63b8896b13be 0x2a7a4fcc9f906cd 0x19cc5cb4a9f8b9a)) (q (w 0x25841468a9f12de 0x25ac73489731cc2 0x198c1724e938ee2 0xcf447b82f71c56) (w 0x85434a4e9f8662 0x3a4c4ab86750b42 0x25ac73489731d3e 0x1dc62fc85f50ee2)))) (q (q (q (w 0x24ba734c069079d 0x127c49f4e93893a 0x8cc3b8829c9d4b 0x63c08d47718472) (w 0x179c74e896a9d4f 0xa7410e821b1d4e 0x1dc42e582390466 0x1dc639d8748843b)) (q (w 0x32b2753c53d0dd9 0x1a22656c5f70bf6 0x3c47494ea9966a 0x3ab624e896a9d57) (w 0x46c757c18f0fc1 0x39844b085d1051a 0xa7410e820d041e 0x39da758c2390466))) (q (q (w 0x14d45b74eb380d2 0x10c10782069d6b 0x3ade0258494841f 0xaf23e7c74d0f9d) (w 0x188451e4eb9839a 0x8441068b789d77 0x2de6758896b043a 0x2ea275ec28d06dd)) (q (w 0x24bc616884f034a 0xb5c11c8209041a 0x2d94438876f14c2 0xa8c3b689911cc2) (w 0x2de446f821d03d6 0x844758896b16ae 0x2ea25bcc21d041a 0x8245bc8ebd031e))))))) (q (q (q (q (q (q (w 0x834730823905ae 0x5fc1b04b79843a 0x198459e84930dc6 0x83c11e8e2b0236) (w 0x83410882391cc2 0x25ac5bc88f7043a 0x222c08c4ebd9d62 0x2d5c11c820f1d7f)) (q (w 0x7ec75e83b7041a 0x8440dd83df1cc2 0x25ac5bc88f7043a 0x3ac44b586971d62) (w 0x3a0c10e820d0422 0xc04462420d8472 0x84634e86b8841f 0x248210ec20f0d2d))) (q (q (w 0x1b8c2494921841e 0x2ec0e6875a96f3 0x1af465d88c508d6 0x255c2ff85cd0afa) (w 0x258410686950cea 0x133c2fc85f71ac2 0x2dec46f8b57125e 0x2ee107892112de)) (q (w 0xafc16e80b9024d 0x2c5c5dc81ef0546 0x2c843b3869d160a 0x32dc4038995101a) (w 0x7ac582420d867a 0x30d42e188f7041f 0x3a7a3adc5f90bee 0x25843e08cb703d6)))) (q (q (q (w 0x26cc40087670eb6 0x25cc34e8bb90fea 0x25345bd88df0de6 0x874490896f0176) (w 0x2e5c71040bb918a 0x2dec05d89570cea 0x1a7448087c28177 0x1d6e033882a843b)) (q (w 0x2312480c0eb0a11 0x282a05dc0bb0bce 0x1b0e165866f0d86 0x248630186011479) (w 0x2e5e0d6801f11fd 0x2ee25dfc383177d 0x28441b34c359986 0x7342d34cc3996e))) (q (q (w 0x146c31386d49c43 0x6c05c8cb29cc3 0x3a7e19b8ca49d07 0x17ec33f832318b1) (w 0xd5c75345f58bea 0x3a9e35086b898b3 0x1ef2745c4f11d15 0x17ec62c47bd8de2)) (q (w 0x1a745684c598bee 0x3af64e689849d63 0x1cfa760c29506cd 0x3ae410f4ec38456) (w 0x7ce76181f29d73 0xcdc3a54ec38c4a 0x2ecc4ce4ec58682 0x2f8e5f1892e9d8f))))) (q (q (q (q (w 0x13c407884bf0f21 0x2ec4b5849d125e 0x3b2615682f10cfe 0x6b45d68ba90ed5) (w 0xba416a845d06c2 0x17ec764893f0ce2 0x1b4c2fc823d0472 0x2eb615682f10cfe)) (q (w 0x20ac03382fb1391 0x1ddc1b38297118a 0x25ac3f786889d93 0x31b471b4ecb8176) (w 0x3b244388529020a 0xcf405d896b1d96 0x3b264b78bad11ee 0x26a745ce8b1d25))) (q (q (w 0x4ec74280dd157e 0x14dc1928187092e 0x17d41f183df035a 0x8e411e835d12de) (w 0x19c17d811a9d0b 0x2a1441588c5036e 0x21c40c980bb12d6 0xcf4764893f1d0a)) (q (w 0x213c3698bad11ee 0x4ea2fac96f0bea 0x10c0c2811301d2 0x8e4103800b008e) (w 0x2f8a09dc3e3047a 0x306c43881ad093a 0x17d434487e31366 0x2eb617880bb12d6)))) (q (q (q (w 0x272400f8e9b0275 0xd840d68537172e 0x2eb449f82d505d2 0x8e445182f1055a) (w 0x26a09dc6d3047a 0x8e46f7811300ae 0x61c72a82fb07be 0x8f41ae83e3064a)) (q (w 0x1b4c0d688c50472 0x4ec47b832f0a1a 0x25ac34487e31366 0x3a6a04dc5f50176) (w 0x231417d811b003e 0x4ec0c78ae68277 0x1fbc3bb809b10e2 0x26e05d896b0d12))) (q (q (w 0x4ee05d8eab12d5 0x46c00f8c950ed5 0xf8e05d8eac87bf 0x23122fac0df125e) (w 0x17d43b548a385ea 0x228c700801f022e 0x2eb614b87f08beb 0x6b40db88711056)) (q (w 0x2f8e05d896b031e 0x33414b875b0229 0x1fbc3bb89151892 0x2f8c05d896b0d12) (w 0x253404dc09b11be 0x2f8c2fa88f7118a 0x1e4c1b045f5929a 0x20fc3b58e41018a)))))) (q (q (q (q (q (w 0x228c08d801f022e 0x1b4c11e823917c6 0xd8676186da818b 0x31447b809b1189) (w 0x26e4a685f5127e 0x37c4278989125d 0x8c23c40c581b6 0x2ea4062876a8beb)) (q (w 0x316175801f022e 0x1dac3adc05114a9 0x5a40948029131e 0x13cc075847902ca) (w 0x7ac2db48a38466 0x263e0ce8a848b6f 0x2ec4b586f11d15 0xbc46e188c494ab))) (q (q (w 0x25f44274be38276 0x32560d681b310e2 0x325446282fb169d 0x1fbc3bb8be311ee) (w 0x25ac4a686890276 0x65c1b4413b8176 0x3140a083311056 0x3120a0c2f50366)) (q (w 0xcc465686ed0ad6 0x504427819306d2 0x1f943bb88c505ea 0x29544b786890fde) (w 0x17dc2fd8c5910e2 0x31605d896b11be 0x36cc1218a750c9d 0x1a845dc41418492)))) (q (q (q (w 0x17ac0a081270e92 0x1c1415e89951226 0x2bfc16e82650076 0x1d9c3f2891306ce) (w 0x1ddc64a87eb0fae 0x1fbc59082bd0036 0x25ac48a82a30d12 0x17ec59181418176)) (q (w 0x207c438853d0bee 0x25bc34487ef0ece 0xa8c05d896b14aa 0x24bc451884f019e) (w 0x325440f887107c6 0x24543f787770ece 0xa8c52a83290d12 0x8f411980c511ee))) (q (q (w 0x237c04d8973129a 0x31605d896b0276 0x393433081b316f9 0x9d450b849307be) (w 0x1ef45ea82f1055a 0x231209dce990a6a 0x294422e83df05f6 0x8e409d835b035a)) (q (w 0x4ee74c8535047a 0x63c0db8a851055 0x14d413a82f507be 0xcc446280bb12d6) (w 0x3440a042339d32 0x237c11988f7122a 0x14d405d896b0276 0x3a6419887bd12de))))) (q (q (q (q (w 0x31449f8eb5125e 0x26e4a6809b12e6 0x26c05d85d112d5 0x255c6f48e92818b) (w 0x231405d896b0ba6 0x324c49f413b8136 0x25842fc85f70276 0x26e04d85cb018a)) (q (w 0x2b44062c6510b61 0x41c382413b8c3a 0x25ac24f809a8283 0x9cc2d842338176) (w 0x3bc08c423984d6 0x29ac077876a847b 0x1b422a81191d02 0x231417a84a1125e))) (q (q (w 0x24fc04d80bb12d6 0x439342738466 0x3ac6f240018212 0x21c4427882b0213) (w 0xda40cd81a10346 0x24bc34487ef0eee 0x9cc47b8e970942 0x24fc04d80bb12d6)) (q (w 0xad45a542338466 0x2ec250896a84e7 0x19ec2d043298136 0xf8e06b870487bf) (w 0x2ec4b58ea50135 0x24bc68e89611926 0x25ac11985cb0652 0x26e2fb85f90176)))) (q (q (q (w 0x2ee20c84110c99 0x1382119c6f1187d 0xb12194c7470f4a 0xbc416a44e1839e) (w 0x17de66685c68bd7 0x354a2fcc2f105d1 0xab42fc45fb97f2 0x6b40db88108e4f)) (q (w 0x1a963528c668e8f 0x1323b5c6250db5 0x13243c247a5811a 0xcfc3a447bd89b2) (w 0x50c0514335866a 0x6b4419482b828a 0x1fde01387f6909f 0x3f405f48718b4e))) (q (q (w 0x19942cf40bf8242 0x486317890c81fb 0x792317c0ff0f95 0x26c11f46658c22) (w 0x1f2e04d8998847f 0xc6218ec09b0639 0x26c57543198136 0xc4e04d83129147)) (q (w 0x2bb21a7c09b069d 0x26c38748c58136 0x237e04d8c0a8e1f 0x2247bc09b122d) (w 0x26c00740098136 0x4e04d8012801f 0x3192442c09b1109 0x26c65549138136)))))))) (q (q (q (q (q (q (q (w 0x4f604d813c922f 0x381a497c09b1b0d 0x26c71a493f8136 0x255e04d8cfc929b) (w 0x3342430c09b10c1 0x26c14349618136 0x242e04d890a850f 0x13524b5c09b1549)) (q (w 0x26c3a044d58136 0x1a8415487dc8137 0x1f7600487cc8e83 0x185a4b7c3390e95) (w 0x27742b986c7088a 0x25ce33f86f10d4e 0x266600480130f45 0x1e2a52ac0691391))) (q (q (w 0x10fc6304a758026 0x3c3d34aa5888a 0xf1a575c0090026 0x3c3ee4aed8bbe) (w 0x19a43744b238026 0x1e0a5a5c35713de 0x8fa5f1c0090026 0xabc5404c0b86b2)) (q (w 0x1b2c0eb8c4a855f 0x1a9c6c182cb140a 0x36b40c54c598cfe 0x195415e4c658132) (w 0x324e2ec8da498cf 0x29d6004800f14e9 0xaf4093824306cd 0x32ae0d98b4e992b)))) (q (q (q (w 0xb42633cc670d75 0x62a656c1c9038a 0x213c4234ccd9bf2 0x2a14407484f94f6) (w 0x33460c781b3036e 0x17e252cca591071 0x1bc42bb45f983f6 0x36c07387b099fb)) (q (w 0x360e39c81d49a3b 0x1caa6c3cd99102d 0x8fa395c68303ba 0x1b921a6c353069a) (w 0x36961db8425084e 0x30fc380842b0a99 0x26e1a7809a8a9b 0x25e0fb80970099))) (q (q (w 0x24009800f0029 0x7f42a58d1e9b5b 0x27bc4f48b4b0cd2 0x4a41434b4b86ae) (w 0xf242f28ace850f 0xaf2567c06d079a 0xad41b94d1f839e 0x15a431b8ae49bd3)) (q (w 0xf341e485df087e 0x6cc0db880e9bdf 0x2f8e0078be29c0f 0x3c4cc4e35976e) (w 0xdcc33688409333 0xa5c3f04e418bbe 0x395631286d69c9b 0x3a42143c011050d))))) (q (q (q (q (w 0x9ec10f4e85869a 0x297c0454e8b918a 0x92415e4bab9756 0x1b5c31d83668493) (w 0x3a4e31286488c77 0x32aa537ca6f1c81 0x6b408b4cab81d2 0x3a6652f85c29d2f)) (q (w 0x3a6e2d181bd0061 0x10e4175828914bd 0x10e60fe8e4106e6 0x1cba720c2c91d15) (w 0x136e26d838500e6 0x3b406e85f91235 0x1cbe37989ea8bf3 0x17e24eac6ef13a9))) (q (q (w 0x17e624e8dc3055a 0x17e62fc86791461 0x20ec745c1b30235 0x1cbc42e88e51372) (w 0x235c03689d10d16 0x126c2fc8ea591c2 0x76459845f9893a 0xbdc17788e09d57)) (q (w 0x2ee2177c49d0bf2 0x112440245f99386 0x150c40249c38886 0x3b0e6bd89629d5b) (w 0x3b264a786f10ae5 0x2eca765c2311501 0xa5c6094bb38c3a 0x2d3c0db882d1d9b)))) (q (q (q (w 0x21cc47c833b1d9f 0x87c0db8ba89da3 0x304c766828d105a 0x3b4406e80ed1236) (w 0x1b447c833b0326 0x214426e868b10e6 0x3b4624d894f1956 0x1fec55087b91d85)) (q (w 0x17fc60986bd051a 0x64c76780dd1236 0x32ac42884dd0676 0x23e476881cd03b6) (w 0x126c4a7868b10e6 0x26545a182e29827 0xdac3b6876f1322 0x7ac146833b0326))) (q (q (w 0x7742f282250452 0x1b426e8c1312b2 0x21cc0828cab10a2 0x23e424d894f0d16) (w 0x23140fb8cdc85c7 0x2da46a94b43914e 0x177c7244b698afa 0xb342fe8c429827)) (q (w 0x258c2948b4316d2 0x1e5c2464b699826 0x2b3c2c5839d0f6a 0x1b1c28684010bfa) (w 0x1bc44ee8973116e 0x119c5b489770d4e 0x64c2c1844f0986 0x15f44398cab10a2)))))) (q (q (q (q (q (w 0x3b448d8c1312c6 0x253c3458dc301ba 0x1ed624e806d0936 0xe141c3841704d1) (w 0x5dc23786a3091a 0x27c432d8799017e 0x202440582a10e6e 0x354c166880d100e)) (q (w 0x64c22785291686 0x304c4b1857d0066 0x5dc0448070817f 0x143426d87350e5a) (w 0x1bac416876d0ede 0xa3413f829906d6 0x98c0fb821f1c82 0x3340c988a7118a))) (q (q (w 0x13d444282ae84d3 0x1bc41348a13059a 0x1ed406680bf12ee 0x370c06e80ed1236) (w 0x1b4098844f0676 0x21cc0828cab10a2 0x23e424d894f0d16 0x12741718975138e)) (q (w 0x9a60db83c2817f 0x222a157c297105a 0x258a166c5df075e 0x246c15782cd17da) (w 0x1b42948dc301ba 0x21440c988f90676 0x76c2c188731956 0x18042358070855f)))) (q (q (q (w 0x258c2be8d7b0b1e 0x149c4b981210986 0x127424d894f0a1a 0x22b2090c2630b06) (w 0xe741f88ce50afa 0x123404481250246 0x1edc090817702e6 0x1dbc39a87970e5a)) (q (w 0xa5c131836b0eda 0x6dc62c882d118a 0x64c036844f169e 0x1a2c4398cab10a2) (w 0x126c4a785830de2 0x22624e8463114e 0x284c50284f50c2d 0x25dc37880890592))) (q (q (w 0x7340eb81db055e 0x4c42318583017e 0x25d419d89c7020a 0x1a2c43988f905c6) (w 0x22624e849b129e 0x2f244308b31053d 0x8941148279118a 0x774090c5e5017f)) (q (w 0xb8c4ba808912b2 0x127445382ef00da 0x77403681208113 0x48e02b878e8243) (w 0x49607483190595 0xf5420e839b07a1 0xe0c1e8417399ca 0x15ec5348572855f))))) (q (q (q (q (w 0x1b1c1ea83d907f6 0x1ddc3ed42c9916e 0x154c30b81c0859b 0x77453e80be8383) (w 0xb8e14b8bf4817f 0x1922044ce7b0111 0x195436b42ef8486 0xc663b389b305ba)) (q (w 0x304a1c2c9570ae9 0xe6c1e5441780b6 0x9fc4818d0707aa 0x7fc55083af0b8e) (w 0x7b42d8405b80b6 0x18146d7427f8c42 0x149e37a89ea8797 0x185e27384f70025))) (q (q (w 0x1274044849b1d49 0x193c20986488113 0x188627c8e108827 0x22624e89db0111) (w 0x3b22375c62d1219 0x1a9c36388b707f6 0x14bc29c88048f2f 0x1ed62a58eac8f33)) (q (w 0x202e27284f51645 0xeda430c2911d25 0x22b61e683d1083a 0x240c113490d8706) (w 0x1bb24b9c3a70b86 0x28160c589dd9bf2 0x33406a86b310a1 0x4b41c2891a94d3)))) (q (q (q (w 0x3040d680e702a2 0x54650b837c8183 0x5cc20e88e707a1 0x9e41044385876e) (w 0x2a86114822504f3 0x2e1a567c1eb05bd 0x1d546164b318eee 0x132451e475589ba)) (q (w 0x178c5b044c989b2 0x301c4da8b7e9687 0x26c1168b4a96c3 0x14bc4024b4b85ea) (w 0x2e1e29e8e1e96d3 0x27aa5e4c3570eb9 0x73416149eb8602 0x310e52f88409827))) (q (q (w 0x83e1138991041d 0x1f4462cc43b0c99 0xacc0cf899a9957 0x68c569419f85ca) (w 0x33762f28e3c9337 0x2d26d7c71706cd 0xa6411f4e11812a 0x1dc40ea4e1f8536)) (q (w 0x139427a88048ee3 0x345c27288049c7b 0x253a720cbb70aee 0x177c72d4e49976e) (w 0x345c29888049d27 0x14bc30a88049d4b 0x6cc67e87cb0a72 0x229c17a809b09f2))))))) (q (q (q (q (q (q (w 0x1f2e14b8d4a8c2b 0x2b924b7c33312dd 0x6b47204ead8c5a 0xd0c6a94e41929e) (w 0x2fb614b8bec9d87 0x6b47208e491d49 0x3f43634e41929e 0x3f633d860f0716)) (q (w 0x1712752c31d0d95 0x10ac61f4ec9874e 0xbaa373c6a70dce 0x30045994ecf850a) (w 0x9540f24c018542 0x167c33285a49da3 0x16448d46658cf6 0x37402d891a9da7))) (q (q (w 0x14045f1405b81da 0x174c4a34ed589da 0x29f60368a7c9daf 0x3b661c981df1925) (w 0x4ea76dc39d19c9 0x1c276eca8f1366 0x1712038c14b00e6 0x17444aa40739d32)) (q (w 0x2be61c58af89d33 0x2cca769c0631da5 0x2ab41b48b339422 0x9342d04edf867a) (w 0xcdc5cf4ee193e6 0x302a36ac6d90daa 0xbe43494c0b86a2 0x3b9631b87009dc7)))) (q (q (q (w 0x6cc3638bcf116d 0x2ec65d88d7a979f 0x2edc510853117c5 0x188627c81a90c42) (w 0xa725c3c1ad170d 0xa7605b80af04fa 0x45a773c2f90235 0x14043634ee985f2)) (q (w 0x150c5f14eeb8c1e 0x3bbe1f6860c9ddb 0x10fc29c8a9b1501 0x70450982311016) (w 0x22da540c6731b8a 0x6cc2bd4dc587f6 0x3b963738ee49de3 0x1b1a779c309064d))) (q (q (w 0xa8c6164dc59b8a 0x3aee30f8eba9deb 0x2cee1ab8ccd1675 0x1404223807b0815) (w 0xf22666c60f0716 0x201422283d10b76 0x30fc37387010a5e 0x2da42bb45bb8de2)) (q (w 0x3bde01585a48e03 0x3be60318393022a 0x2da2599cb331621 0x183c49786e90dce) (w 0x229c50986c70e52 0x2da637886a70cf6 0x32606484bd08c1 0xa8c19e89f9057d))))) (q (q (q (q (w 0x154e339855288c3 0x292a4fcc2ad1525 0x19d43ce4a4b85ea 0x2a2617a8a888f3b) (w 0x3662549c2f518e1 0xbd43454c71836e 0x3bf618083c29df7 0x2fea775c67b1dd5)) (q (w 0x19cc0e04bfb8ba2 0x48617d81208383 0x2e5a454c2d71151 0x2c6324b978a6e) (w 0xf2e2f683ca98cb 0x3aea490c5ed1241 0x32b43874ebb8bde 0x2ec62e68bb08e1f))) (q (q (w 0xfc2043c191010d 0x19bc23d43f19906 0x3d433f84ff059e 0x1bd45c24c838646) (w 0x31961ee8c649dff 0x37ba143c0db050d 0x1bd46f94def8de2 0x6c408e4f018ce6)) (q (w 0x30460c78c109e07 0x1702782c49b1179 0x38ac4774f07883a 0x3c2e2e689469e13) (w 0x216a786ce871165 0x1a9c5c388b11866 0x3c3437a8f011196 0x388e37a8e229e1b)))) (q (q (q (w 0x3c3624d8f0d1179 0x3b0a787c2f90d29 0x345c71a4f118a52 0x38d67118f049a2f) (w 0xb22789cf011181 0x345a164c6a909ca 0x1d847884d17835a 0x345c42d8761935a)) (q (w 0xb2474388b3067a 0x19cc36986f50b06 0x3c1478988b10902 0x178445f4f0d9e1a) (w 0x38d67868e351e27 0x3c122dac4890b69 0x38d671a82ff1a42 0x1d82786c1a51df9))) (q (q (w 0xa341074761867a 0x211c61684610ea2 0xa8c3b088691e1a 0x25242f3806d1e12) (w 0xc043398db713b2 0x1ad424d8e3513a2 0x83e71a83010a4e 0x252405f8f0b0111)) (q (w 0x149c2f3806d1296 0x2fe6db82fd0576 0x126c71a820f05fa 0x108c31c420f8ce6) (w 0x13404b83cf0b8e 0x16ea04bc3af03fe 0x9341a781e9005e 0x258c0fe8e5b044e)))))) (q (q (q (q (q (w 0x172c45385830b9a 0x16ee6d283ce8847 0x7645b4856d1cb6 0x26c30a83c315ee) (w 0x1b421189591b86 0x1bc435385cb114e 0xf3a211c8f914ca 0x16c4b1461580b2)) (q (w 0x111421f800880b7 0x152c3168bda9c6b 0x258c756880497b7 0x1e5c2e684e509ea) (w 0x19fc453812112b2 0x18aa3cbc94f0de2 0x10041e8462b8f9e 0x61a756c6c70f9f))) (q (q (w 0x28843804f15825a 0x3c5e29c8d148e03 0x1bc472487011c7a 0x83c4634701929e) (w 0x2cce59983689c93 0x26cc5308c011825 0x1dbc2ef81fd1cb6 0x2fd41b589630eda)) (q (w 0xbd41e14c01852e 0x6dc600882c9827 0x14a41a18c13031e 0x1b477d82f510e6) (w 0x122443c4c0191c2 0x20243b387c51c2a 0x331470a4489901a 0x354c24284870b5e)))) (q (q (q (w 0x15f430e85cd0912 0xa41cd4489867a 0xf44662c0b70806 0xa3414b882d0896) (w 0x126c4a7846308c2 0x177c47c897700da 0x2c4272dc20f1c92 0x12244b18e5b031e)) (q (w 0x300447c82a3067a 0x392424d894f0b06 0x122610788e112ee 0x3a2404182570445) (w 0x2340f583930716 0x2c141e883cf016e 0x20b44c8844b016a 0x21cc14682970ea2))) (q (q (w 0x229c6198461057e 0xa8c2f2897700da 0x12244ac8c1311f2 0x238424d894f1c92) (w 0x3b645374c01841e 0x304e5f6896294df 0x30cc47c8a6514de 0x21cc41685290686)) (q (w 0x30040c781ad036e 0x238424489590cf6 0x392424d894f114e 0x370a244c20f12ee) (w 0x39242448a6f85f6 0x30042e6805a9803 0x4844ac82fb08c6 0xaec04485cb114e))))) (q (q (q (q (w 0x122410789691c92 0x177c0fe8aa280b7 0x369475f448980da 0x2a8a600c06d0006) (w 0x30046728da503f6 0x37ba551c1b700da 0x1b404d88e7045a 0x122435380031b4a)) (q (w 0x23e45328481114e 0x1bc472088731866 0x16c38081b711c2 0x83c24d894f1c92) (w 0x2a3c2da80869803 0x15cc2868cf10e6a 0xcc41e081bf03d6 0x30c7728def05d2))) (q (q (w 0x3e411682411b4a 0x30046e1809b15ee 0x256426d857d1546 0x1b448c8969089e) (w 0x118c211818f0d4e 0x12244b1882d052e 0x23e45328481114e 0x21cc0d988511866)) (q (w 0x6dc47086f11c82 0x253c724805b0e02 0x16ea043c20f0936 0x2da46e1856d15ee) (w 0x299424480870bca 0x12044708c3311f2 0x1a9c724806d08c6 0x1bc47208873036e)))) (q (q (q (w 0x253c02d87010366 0x2012043c20f0936 0x14bc2b285691d5a 0x2242e587970a72) (w 0x1c0404382bb0cfe 0x1b402d86a70de2 0x25a424d894f1c92 0x17841e6405b841e)) (q (w 0x18b468940878726 0x3482107c57f0baa 0xb242aa424185fe 0x6cc2bb8a210c42) (w 0x19cc37a848109f2 0x108e06a884a8593 0xb2441c80d513a1 0x3c142ab805b0d6a))) (q (q (w 0x1bd427c8bce8593 0xd6a244c6730d4e 0x136e3948ee50612 0x2e1c26d8d3f1501) (w 0x1a9c2448e871be6 0x19cc78286f50592 0x906782824100b6 0x904164c6f51b91)) (q (w 0x15c408e42419e0a 0x15a6062899c8913 0x1f72120c241118d 0x14e429788850026) (w 0x3c243b0884e8adb 0x27644a485e716ee 0x274406a89eb0dea 0x1ad4180849b1b6e))))))))) (q (q (q (q (q (q (q (q (w 0x19cc120805b019a 0xbf424d80be8b6b 0x2fe12086730b6a 0x253c02d8a6913b5) (w 0x370c12080bf0936 0x16e02d80cd0482 0x2fe45f85cf1181 0x16a120c43f1c95)) (q (w 0x19b417342fd893a 0x16ee1d7837c8b6b 0x18864ae85cf12cd 0x252204dc2f50135) (w 0x173c44e4735942a 0x174c74c47979132 0x27462e988488fbb 0x236a4ecc5d31131))) (q (q (w 0x7441534a158ba2 0x22da153c4e1058a 0xac6b344e18d52 0x1c1c33282590d7e) (w 0x1afe1c78abb0d22 0x2aec332802b1a61 0x29a62bf85d7071e 0x2f8a540c4430ae9)) (q (w 0x295a551c4e909f6 0x1d2a5b4c0e308b2 0xac23c471d8e3a 0x2f3e1cc8b37170f) (w 0x19f435388891361 0x2d1e1988b469113 0x5a2600c3411ca9 0x62a079c07701e6)))) (q (q (q (w 0x13d43fc4cf1812a 0x175c55d4da589ca 0xe542d34def8afe 0x2012720c67d0c1e) (w 0x8fa724c4e909f6 0x77c59b4e4b84f6 0x310c2e14b378afe 0xe041be88409887)) (q (w 0x72c11a8c429083 0x30bc20d4c4383fa 0xf4220dc6690cde 0x396e1c78c2f8896) (w 0xdba5a0c0e31681 0x2d5a74cc2c50486 0xa542304ead8bb6 0x121c64883609d7f))) (q (q (w 0xcf470a8b05020e 0x3c2622c847686c3 0x3a9633e84ff1d49 0x295c23c88d11351) (w 0x295e27f867d11a3 0xf94007801306f5 0xdf278cc399072a 0xe2422c845707ca)) (q (w 0x11ec1d383af0722 0x3c6e2ed83cf07a2 0x17145e181c706fd 0x8c1de866b08b2) (w 0x176c78d847b08f2 0x13fc0a68a569e37 0x3c76553801294af 0x3c7e27484fb1645))))) (q (q (q (q (w 0x8e0148023015d 0x2c1408382910e85 0x1d9c3bb8e151892 0x1bfc39280d89e43) (w 0xcc466840d9821e 0xbd402b8a4b0236 0x300632a8c008e4b 0x205a21cc2f50871)) (q (w 0x6dc3f08cd1852e 0xbd46f44f23831e 0xcc454288249bd3 0x20d4525818f0362) (w 0x3c96067870a906b 0xecc2e4842f0099 0x37c07787b09e4f 0x3cae71287a29e53))) (q (q (w 0x25a796c08d015d 0x39343a340978bbe 0x10840074f2f831e 0x3347124f3187ee) (w 0x38940698f209e67 0x1d9c70a80ff1642 0xaf400d8f209e6b 0x3fc59082a31c4a)) (q (w 0x43c2d587671c2a 0x7f47484f2192a6 0x3cde1808db69d23 0xb0279cc0df08f5) (w 0x115c23b42c181a6 0x3cf633e84e91e77 0x26e27488890135 0x72c1f284570ce1)))) (q (q (q (w 0x8c41ad4f3f8392 0xc045c2435b845a 0x22dc20084789e83 0x26c6353867d1362) (w 0x3d0e27484fb03e1 0x3d1627880f11361 0x42c1e483af06fd 0x17227a3c45901de)) (q (w 0x80631882010766 0x136c0ff829f043d 0x6dc086872903d2 0x3bc06f810b06fe) (w 0x26c4447857b01d6 0x37144448a131536 0x42e278867d0d4e 0x42c42c8c3310fd))) (q (q (w 0x371454d8f4505ae 0x26c4066867d0d4e 0x2aac08543b389e2 0x4341d98ef305ce) (w 0x106c4d8857b01d6 0x37144448a131e8a 0x42e278867d0d4e 0x15ca1d9c43f0ae5)) (q (w 0x19f42cc441b888a 0xf941bf459989e2 0x3bcc3948ee49e93 0x19f4509888902ae) (w 0x14e43754f4b89e2 0x45422c8d4c8dd7 0x13fc7a6cb4508f6 0x1a41e84f4f81d6)))))) (q (q (q (q (q (w 0x806100800e9ea3 0x1f527a9c49f1179 0xa544b747d59cfe 0x1e0a7aac36f06d2) (w 0x2f660d38c6317b2 0x318e30f839f1395 0x11e27abc5d707a1 0x11045f14f5981d6)) (q (w 0x19f47a74f5b888e 0x3d7606f878e9e9f 0x4627afc74f1ea9 0x34c48a4f6181d6) (w 0x1b42f283d09ec7 0x3fc0a04f65871e 0x5061ab8e9081ff 0x2be26ecc4411bb1))) (q (q (w 0x6947a74e918cd6 0x38462208e109e9f 0x2aea7b3c08d0f1d 0x16ec1e64f698bca) (w 0x2cdc0368e53071e 0xdec22c8f388b77 0x2d141e783d1075e 0x3ce62e589d900da)) (q (w 0x3dae1fd83f70b3d 0x3db66f781c50b75 0x315a7b7c0f114dd 0x10741db800f1d22) (w 0x1b47b28f3d079a 0x1f74748c38f0cfa 0x241bf4f718b96 0x3a1674281b89ee7)))) (q (q (q (w 0x3dd641c897d10b5 0x3dde45f88791195 0x15ea7bcc0ef1b81 0x26c47a28dc51e96) (w 0x13c433e86a70de2 0xa9c60082be9363 0x3d340668a251803 0x3c441d0885b035a)) (q (w 0x26cc4d888cb1eee 0x1fbc3f18b21151e 0x19f417e88bf0d12 0x230c43d88b50ba2) (w 0x3c4624f88bd09e2 0xbb446583311aa5 0x22cc28686f11366 0x15d42bd87e30096))) (q (q (w 0x3c8c34483c9122a 0xdfc066895700b2 0x394c79e88b10cde 0xe3c25f850b029a) (w 0x21ec2e88b451e22 0x3c4624f88bd09e2 0x3d32593c457164d 0x1141e34f23915e)) (q (w 0x3b443674f4587a2 0xea4007860f1c82 0x1f3402c89570792 0x3cf433e8b45097e) (w 0x11643358667071e 0x230225fc4f10a16 0x38c47aa4e419e22 0x3d8c48a80cf0e16))))) (q (q (q (q (w 0x252c7998a57108e 0x211a52bcb210eee 0xcc41aa8ea51cea 0x1b0c1ba454d8a9a) (w 0x226c1c1858f039a 0x295c0838d0e8d87 0x1fbc3b3849f0546 0xbec08c489b8d12)) (q (w 0x1b444d88d701e2 0x3fc687489b893e 0xccc4b787490e16 0x295c718836894af) (w 0x211c7b18915019e 0x347c40f88691e9e 0x22544a58f330546 0x2c843b38777093e))) (q (q (w 0x1b0a752c6890fde 0x3a9446b80f105f6 0x1edc547827f1136 0x15f434487e50fc6) (w 0x1b0e036849f128e 0x26c5a5854d10d1 0x26e44a84810d4e 0x21e45f784850bf5)) (q (w 0x26cc04d89530c3a 0x1fbc3f18777151e 0x26e17a849f0d12 0x1b45258f290231) (w 0x3d84423454d85ea 0xcc41ab88691cea 0x1bec3f787770a9a 0x23bc17a809b0d12)))) (q (q (q (w 0x1cd44a3806d0d86 0x43c720849f0d0e 0x19f47178f228137 0x21dc0d68e468a9b) (w 0x17ee19e833b11ca 0x63c0db8a851061 0x1532361c8e51c8e 0xcec2fd854d9e5e)) (q (w 0x26b42a645fb89e2 0x1fbc3b385fb0d86 0x354a2a6c4f10d12 0x1d9c4d98e15090e) (w 0xcf434487ef0fc6 0x14a40828c6c8bf7 0x21e42428d528d87 0x1a243f18a8f1366))) (q (q (w 0x2fb24d6c33d1137 0x6dc43588270a52 0x2364723818f035a 0x153419e85fb135a) (w 0x26b604d8e411362 0x2d2e5a28f5d0fe5 0x6cc5b48adf0f1d 0xbd473a88550e4a)) (q (w 0x48e06f812298db 0x3cbc74b801f0236 0x2d2a752c2f510ee 0x1ddc63683311496) (w 0x23f475286890fde 0x13c472089b1115e 0x2fea457c9ad0136 0x24841f881750486))))))) (q (q (q (q (q (q (w 0x318c5f78ca90742 0x15f447a861d10f2 0x26cc54787e50f6e 0xfc63f587d70fc6) (w 0x292c77d8e8110c5 0x1b45a283f105ea 0xcc419b83410686 0xfc644d84f10d12)) (q (w 0x63c0db8e4d104d 0x23c417a806d0236 0xa545fd43f187e2 0x26b41f888ae9137) (w 0x1f7404d810f1c82 0xfc62f28e908137 0x26e720809b0902 0x9a647e82f504d1))) (q (q (w 0x92614a824917f5 0x259c085c6f10215 0x26c24f89491c82 0x2da456f87a6915f) (w 0xbd442587250366 0x212c7a78c1e8e4b 0x243c16b8f351c2a 0x26b63b3809b113a)) (q (w 0x1c9443683431ce9 0x1ddc4d688f31df6 0x252445786890fde 0x1c9604d8e41093e) (w 0x63c0d6892310d9 0x22bc39288db1c8e 0x127c04d89491c82 0x26e2408e4107e2)))) (q (q (q (w 0x26c72084811ee1 0x20946ec8f428137 0x19f40c7819d1e9a 0x41c56743f1912a) (w 0x3d54146870b0446 0x177c03683f10fc2 0x1d9c7a9894b120e 0x33c7b1809b1e66)) (q (w 0xaf40e68777122a 0x1a243f78b210546 0x3ae21f8c49f11ae 0xa343d882a100c2) (w 0xcc43f08a4b05ca 0x5044348e750326 0x23bc17a81fd1bd2 0x2c843bb8f5307e2))) (q (q (w 0x235c04d86890fde 0x21a20a0c49f12a6 0x2254151881f1e9e 0x235c34487ef0ece) (w 0xfc624f8141108e 0x37a441a8b450f61 0x13fc07583f111de 0x127c7a98141108e)) (q (w 0x127c79041418136 0x3d0a1f8c6d30136 0x32645a283cd074e 0x37a4749887d1082) (w 0x1b42ef889505ea 0x1c941f888ee8e4b 0x3d4c04d88d70282 0x3dbc24f86890fde))))) (q (q (q (q (w 0x50624f8ed71ea6 0x23a454d80eb1ee9 0x19f435386f11b8a 0x16479543f189e2) (w 0x45c08d80cd01be 0x2d1445882d71e5e 0xc0c1f888cb0d86 0x1f8c278868705ae)) (q (w 0x1a243f78b210eee 0x2aac7a343f18282 0x23a4239857b021a 0x1a9c378888f1b8a) (w 0x11ce46584f10cfa 0x22cc10180591e4d 0x115c1c48be30f06 0x372c698866b08b2))) (q (q (w 0x3002392c4f1168a 0x22fc52388358066 0x1c94066810f1186 0x1f8c1f884731366) (w 0x50434487ef1642 0x5021f8c8b10136 0x3cbc75144738216 0x1c9634487e30d86)) (q (w 0x3d3406f80970f99 0x1c9443f885d035a 0x2d14239854d0d86 0x19f434487e300da) (w 0xfc40a0809b09e2 0x153621c88fc812f 0x1c9633585df1875 0x1c943f98c430f45)))) (q (q (q (w 0x22be2ef8dcb08b2 0x23d447888350f45 0x1fbc3f18b211366 0x37c21c88cd0d12) (w 0x11cc2a688af019a 0x43c1f88097168a 0x25e0a084f10136 0xfc63678c3d05a5)) (q (w 0x21ec3f982011189 0x19ac22b838907e2 0x282c69886670cde 0x13c404d867d01e2) (w 0x32b2100c141012e 0x372c39287f305f6 0x3cfa239c0f10cfa 0xe243f981c71d92))) (q (q (w 0x34c4333866b0e4a 0x15362ef867d1b96 0x26c04b84730401 0x174c41340978282) (w 0xa8c4e88b11033a 0x308c21c8c25067a 0x3ce4610810b0896 0x35142a680cd01d6)) (q (w 0x25c278809b0cfa 0x11cc6a2410b8282 0x26c0a080970216 0x42e05c80d8812f) (w 0x5060f183990b4d 0x175c7b68a691ea5 0x3d4a100c0970136 0x26c2eb8f6d097e)))))) (q (q (q (q (q (w 0x25e10082bb012e 0x203a04dc1a116cd 0x22ca100c1a10346 0xfc21ccc8cb067a) (w 0x199c3378dc70802 0x3d41918c5108f2 0xaf207ac67d09fe 0xb74083874303a2)) (q (w 0x1d9c5908aff0c5e 0x109c31b43f18546 0xeac2ef85c488e7 0x15365218f0e897f) (w 0x24b42508da31295 0x230a392c9ff08aa 0x1c944b4895f0072 0x25c449e88f512be))) (q (q (w 0x19845bc8b3c8e4b 0x230c5c4897f101f 0x8f6031823c906b 0x370c74080ef0f01) (w 0x29ac53188c300da 0x25a4250892d08aa 0x25c447a893d106a 0x1ddc73a884c906b)) (q (w 0x16e400f87c90366 0x7ac43783310f02 0x3a3c4f782e7142e 0xe7413a85f10bde) (w 0x2fcc337853517aa 0x1a222dcc8f514c6 0x16e44a548af8fce 0x1c944b8893d106a)))) (q (q (q (w 0x12441aa84728b73 0x197433086e90dca 0x1c9629a86f306c6 0x20d62f685f30d71) (w 0x115424849ad932a 0x292e2f388c29363 0x3a3c198850d0db5 0x292c7874a6985d6)) (q (w 0x292a567c6731497 0x292e17c82e70cc6 0x17cc2f68ac10db5 0x25b452583310bde) (w 0x35dc2d945ed959e 0x3c3c2e585bd12be 0x125c249839d0cc2 0x17bc2f985ed0a1a))) (q (q (w 0x292c19881eb0be2 0x29a44d688068b67 0xbe4567896d0b66 0x284436b45b38bde) (w 0x21bc42683431cea 0x17bc2f981ad0366 0x29ac3c045bd8786 0x370c22a80df01de)) (q (w 0x16f44a584a1125a 0x298c2d989691186 0x198424845b391ea 0x24f42d985b88b7b) (w 0x16e62ed85c08b67 0x66c1b4833b1165 0x147628e85608bdb 0x17c617f83011161))))) (q (q (q (q (w 0x1e143de84cb01b1 0x2c623dec10f0e0a 0x1d4459089b31002 0x1a7415182bf08c2) (w 0x2d9c2bf8dfc909b 0x2ee40a185fd117e 0x26b634e8c070d72 0x2c1472a803b0e85)) (q (w 0x1fd43b389b31c2a 0x33c06989ad1002 0x1a7410688c1109a 0x20e445e86f31196) (w 0x1a34180810f1192 0x26b62f882a30d1e 0x28461cc8ddd1179 0x292e23c8f7908ed))) (q (q (w 0x26b2531c53b1501 0x1a3c34683011422 0xbe418088b305f2 0x17f41c785a28d1b) (w 0x265415e86bd039a 0x6841b7876f14c2 0x26b63438a1b0546 0x26440e1881f1089)) (q (w 0x17b4588876d019a 0x135c419833b0336 0x1dc22f6c2a30986 0x26c58886a10036) (w 0x216c0d0833b1126 0xa5414888c31072 0xbe418085ed135a 0x22cc46485830546)))) (q (q (q (w 0xc0434782f90be2 0x265435e47718d1a 0x22fc3b789ad8bfe 0x1dc446485ed1eea) (w 0x17c418082f91166 0x26243b745ed8d1a 0x1a1c50d8f751172 0x17c418082f91166)) (q (w 0x35458847718bda 0x21d449981a10676 0xa8c2f6877110a6 0xc0417c868d1166) (w 0xab417445ed8be2 0x28460ce8d748ee3 0xe42e58ab10c99 0x2adc49986731c56))) (q (q (w 0x1dbc3b989950fae 0x68414b843b06d6 0x198c6e74a81924e 0x2b3e17b82e71583) (w 0x272456783311501 0xbdc42181ab1042 0x27ba540cee7034a 0xbdc54089351582)) (q (w 0x12c1024a8180da 0x33da560c5c30b82 0x142c6e24acf8de2 0x2b7e22b84e50d52) (w 0x192a5a5c9310e62 0x37246e242cd859a 0x19f456f4b798ce6 0x30062728d3895bf)))))))) (q (q (q (q (q (q (q (w 0x2f2c1db81110799 0x15fc2c885970b2a 0x371466c8671064e 0xf641ee86cb0d8e) (w 0x174c3f041118d52 0x164617e867b1272 0x4d4158800b0221 0x336418583271342)) (q (w 0x12f435483d90d96 0x6cc0c784e50b22 0x24ec5d588ba8017 0x11843f888ed0ba2) (w 0x30fc46a894501aa 0xbf411b83090636 0xc9c09088ba8223 0x1b2c6e28cd90222))) (q (q (w 0xa5c00584c10cc2 0x335c448884510ce 0x63c35483d90366 0x15cc17e8c010aee) (w 0x335c411400b89ca 0x13942b9844b0016 0x335c4a0400b85fa 0xbf42b986a916f2)) (q (w 0x22e2005c4e50016 0x223419381118242 0x15dc260830b029e 0x33646e2800b15be) (w 0x1394365857307b2 0x22c49541218d52 0x17444758d071172 0x3bcc3f08365187e)))) (q (q (q (w 0x44442188d30e52 0x24945a581b3052e 0x3364090845b1b92 0x1aa41ec86cb1b8a) (w 0x21944108577031e 0x112c56f888d1802 0x22e00584e50ae6 0x20842bb818f1c99)) (q (w 0x22c398867b1852 0x13942b9844b15be 0x1984497400b8016 0x1d638e80748117) (w 0x23f2088c28906b9 0x2352090c87712f6 0x1cc209ac8d305fa 0x1e2202dc94100b6))) (q (q (w 0x12420a7c09705fa 0x14cc1d9431b874a 0x168412b89f2864f 0xc6e299831a86bb) (w 0x1fe21d9c5331a29 0x124225eccaf05fa 0x164633d85a50cd6 0x4c1f2837b1d19)) (q (w 0x11244b087f9001e 0x165e2998de08b2b 0x245238ec52d0015 0x290c363496181aa) (w 0x12e42a849a1988e 0x1b6a25cc497092a 0x2c9a2a8c51b0c46 0x17fc0934a4389d6))))) (q (q (q (q (w 0x31f43a441278c0e 0x14d41194adf993e 0x1b3c35386fa8467 0x13bc23b46cd8d9a) (w 0x19bc6fa4b279e32 0x19bc2484b4b8cc6 0xcf434e8c3496f3 0x1fec72e8b249757)) (q (w 0xbf44754bcb9cfe 0x10dc6224c0191da 0x19e46e788b8983f 0x30ee65c876c986b) (w 0x3c3a61ec5d50b49 0xe445c4c3f8ce6 0x7ec1c2888a9887 0x1984331849305d2))) (q (q (w 0x33fc7878b3d0dc6 0x1b408c8c430d2e 0xdc49a85e705f2 0x28421c2cc3511a6) (w 0x2ac41a186d71366 0x24d2508cc430d3a 0x210c4108a110e5e 0x3a1c0d981b71266)) (q (w 0x1b408d8385124e 0x1a7c1e5438585f2 0x135c63e86bb0797 0xf2e35083ca9423) (w 0x22e21c2c3851171 0xe161c288651502 0x89454480611081 0x21066f482f503fa)))) (q (q (q (w 0x2a0617e8097124d 0x3343358e210589 0x130c2fe814d1ae6 0xe3c34086bb0d72) (w 0x2ac0758e849563 0x2a4c700811903b2 0xf34456804b1512 0x17941c785bb1eca)) (q (w 0x17122ddc06d05ea 0x22441d581c70396 0x151429f8b229513 0x235404b81349527) (w 0x2a84033829e986b 0x714006822f0442 0x1d0a110c235038e 0x8be01d80b90036))) (q (q (w 0xa7e3d182f90fd1 0x88618085e70441 0x21ea3a1c6ef1dc9 0x229c2d582d70442) (w 0x1c00688a7053e 0x177453e42218022 0x88444e87830602 0x340038011114e)) (q (w 0xa7e17887e88443 0x1b5a3f4c2f50fd1 0x1e0a621c69d139a 0x1c0088c458bbe) (w 0xf1443d4c51801a 0x2f2c32383830866 0x1e1c3f587d70bfe 0x12743c48def0d12)))))) (q (q (q (q (q (w 0x1c0088c511512 0x27625e5c1c5001a 0x1c00887891bde 0x12745e581c5001a) (w 0x22745e585cb1512 0x2a26215849693b3 0x53c3d084bf0f05 0x71c30d89d91156)) (q (w 0x3400380110396 0x2ee43c349d9913a 0x314624e888c9797 0x31b623c84c30d79) (w 0x22744ec8c450b85 0x1c00881cb038e 0x2ac45e549d9801a 0x3c43e682bf0caa))) (q (q (w 0x340038011019a 0x34dc5df86bc9563 0x2ac43ef87870bfe 0x1f9459087b7132a) (w 0x127434487890fde 0x53c45581c50b96 0x1f7e00680070022 0x1204456806d0f05)) (q (w 0x4400689d90b56 0xe0c6374ab1800e 0x1a243f287b71562 0x71455d87870f2e) (w 0x22ac4ec85ab0396 0x340038011029e 0xdd23cbcc510fbe 0x1f7e0e281c905f6)))) (q (q (q (w 0x31b23cbc7970441 0x34dc2c4c3830b12 0x1fbc590878915e2 0x1a243f289950f6e) (w 0x3400880070b9e 0x1e8c3f487829563 0x440038ab11577 0x1fa443d4ab1801a)) (q (w 0x4448a8aba8fd3 0x2ac255dc00d000e 0x2ac62e78abb019a 0x1c00883a5160d) (w 0x38cc33e8495001a 0x11544ec8ab11156 0x4400387a10f12 0x3da43c14ab1801a))) (q (q (w 0x72c0e28ab11132 0x3400380110f12 0x21fc3ef87828397 0x1c00887890396) (w 0xbec3c141cb801a 0x7140e482d10fbf 0x44006800710fe 0x128434588948393)) (q (w 0x72c3d18a8310b2 0xbec00680070022 0x21fc074801510f6 0x2ac60038011001a) (w 0x172c43d82fb14f9 0x2ac643f8ab114fb 0x1f6255dc33d196d 0x63c0cb811d00d2))))) (q (q (q (q (w 0x2944431833b06d2 0x1c0088abb0f1e 0x26cc3f78777001a 0x29f445586890fc6) (w 0x198433f87df13b2 0x1e843d18ab10392 0x1e5c00680070022 0x21fc14f822110fe)) (q (w 0xa7e30785a68393 0xf923efc535159d 0x1e0a455c53f0a8a 0x29f6008800d000e) (w 0x209bc4f7026d 0x2ac615180d101ae 0x245255dc4151479 0x3400387a30ba2))) (q (q (w 0xffc16f4acf8022 0x1cec38281d503de 0xffe45088870e92 0x1c161b7818f1b99) (w 0x7bc04f816b1561 0x19c03d8aff015a 0xffc3ec83330362 0x8d41468243052e)) (q (w 0x2bc453e83d5110e 0x34406b8c2d106e 0x2a3c1518d0d159e 0x1fbc59087670fc6) (w 0x72c4ec85d10d12 0x1e5c0e487e90f46 0x4400680070442 0x3343bb8a7d0e0a)))) (q (q (q (w 0x174434487ef159e 0x8844ec81c90fd2 0x10a4217849887ff 0xf9666b83e48933) (w 0x2164455818b0932 0xcc419d818f0f1e 0x1e841b3836f1892 0x1c160068011000e)) (q (w 0x2c321f2c8ab07c9 0x22ac1f283dd0932 0x44198833d0f1e 0x8ee11d800d000e) (w 0x172c43d806d0445 0x63c6d580cd122a 0x71442c823b06d2 0xaec3d08687038e))) (q (q (w 0x1e8c1ff8705051a 0x8843cb81c90fd2 0x71e00680070022 0xe6c08e85e50605) (w 0x36c473483c902ba 0x2dc05a809f0852 0x34003844b00d2 0x65c44a87d9046a)) (q (w 0xda441b818f0336 0x71c0b5833b12fa 0x1e843438705051a 0x1e8c15d81cb08c6) (w 0x1c11087970fd2 0xffc0e48011001a 0x21ec3598894838f 0x389441b80cd0942))))))) (q (q (q (q (w 0x71c3b78a61185a 0x1fa43d182a30396 0x3400382210f2e 0xf8a003c1c90022) (w 0x13bc5da400d81a2 0x71e1a28ca48023 0x16ba0e4c61d07d5 0x1ada0e5c5b11a16)) (q (w 0x13cc23c4221898e 0x170c6ee8a5e846b 0x8ee33a85d5171a 0x187434e85f90c91) (w 0x15da1a2c5ff0b9a 0x2c6462443e389c6 0x2c4a1f2c69d067a 0x273476143ff8896))) (q (q (w 0xdfc1be84948853 0x26fa2fcc0070933 0x133c06c46b78546 0x1e5e4e68d528e0b) (w 0x17142e082850c71 0x1e8e3b481ca8b83 0x172c2e988a31491 0x1f643418a488fb3)) (q (w 0x176c67347d98ba6 0x1a7c26f8eba8fd3 0x2ee435e8647039e 0x26543eb8d7b1d4e) (w 0x17fc3f287eb0f6e 0x177c3d388378d12 0xf241e680150866 0x1e2c2e9806d1eb2)))) (w 0x11dc33b867d1236 0xdec1b88d910f0e 0x1e0c003837f06fa 0x10b3)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,51509329287318229683920250671667920900),(3,163),(4,119860593524869),(5,1153060607929073883),(6,14647097636781151133702),(7,119860593524871),(8,1153045213960839328),(9,119860593524883),(10,702641815212294172),(15,12349341829),(17,7674732831760427630725),(22,7342691439533838475398),(27,69825498357791),(28,136904701305001),(30,13208337187768711176199),(45,1139547061610004600),(47,959381083127947397),(56,386578382959305066760764996040463898279953),(57,9371990951566763212966),(58,262466260059102798556430442500),(67,1121522214585303173),(68,6235476935654773530676),(69,633901773896568270827745034402),(75,139102516093015),(77,3578947602616963858461),(93,1657381843852976176),(95,1035953269896061033),(96,614086269753972466630901538936),(98,13208422760010325221414),(99,100067639189659),(100,117661972979867),(108,3099179116718851145732),(112,968373436358566035),(121,66498779238544706290983045),(122,1139536064345972893),(126,9445872504003733717197),(127,14647106643980540108804),(129,4685936921015491215398),(132,117108659953809),(133,3099179117818564100100),(135,67),(136,1144045709810942134),(144,11807060221545627500576),(145,76774648619694612699709566),(146,6789217066326187851933),(147,762608847153344681284072521734),(149,75564874335441879278280861),(152,1491011),(154,1139528367697461300),(155,1013431975707672733),(157,115465624213968196417077286),(158,125909182636167),(160,73753182891143744342892677),(166,125908847075476),(167,9334710100518767632471),(168,60150848751903525773131908),(185,8560316187478397616260),(186,32038674285319895036256262),(189,136904768659639),(204,711654512695975969),(207,5172588922931881048809895034667170),(221,136904567087273),(222,16913375373),(223,125359158239381),(224,9408979025202096079020),(225,1121517267924459668),(227,1720444884026351671),(228,572013784034836511),(229,886463599641382996314285588558),(233,1315079681447600132),(234,1315106069726666756),(242,810742502202318980),(243,16711983287),(244,1026919682631049348),(248,1008926177124515936),(249,32040297616812779986280454),(252,99515802632276),(256,85771571437601),(258,819750800968704134),(259,1035923583082487942),(260,1035927981531652230),(262,4686036001304925888565),(263,1148554809681158351),(264,208915733127276),(270,197370861035621),(272,1711436585126076507),(277,1769972931565568044),(279,30830043577577799434821653),(281,1148557008301646014),(282,1013427027301343380),(284,13208337187768711503919),(285,75264155698221294521008294),(286,14295695493),(287,102266259734690),(288,1013430876330262687),(292,911216960888168195677751754797),(308,9371959392279074947126),(310,1396146124410445839),(312,120960574922900),(313,7748456757111532191891),(314,14899929235),(315,128452426897000134244352014),(316,1035927981732978822),(319,13208337187768711438383),(321,113260906021007),(323,8191345248616664244371),(334,62870489056614781230874760),(335,76473561133181838802059428),(339,762603104460553606615871422470),(341,1396163716931960851),(343,127557308579909),(348,76775977050998992453042334),(352,11363649242107862032389),(355,206716307038309),(356,139104932896993),(357,846777897163456660),(358,1445715960773869616),(362,104465954169013),(364,42208100637574250414168774627279741083),(369,4685936913314748817425),(375,13577299093589848334373),(382,16979255381),(387,15975429841075831193626),(391,4612231011163683127332),(393,105015844151461),(396,130881457555906122228359190),(397,123709488251087),(398,1139514621251829917),(399,176480005750876),(402,76774980719648480066527374),(403,1153045214430683343),(404,2515281263158786803703400460992540),(405,138551150149788),(407,1720444885033271351),(410,1783483730783207455),(418,572025879065829424),(422,860288145685758111),(423,1148522920622260386),(429,105015575683230),(430,604186074354943536044874989709),(431,139650796011678),(432,7748648029806600979641384609161260),(433,1148554810553540792),(434,3209981195945246973981),(440,80273342496835),(441,1040432681274720425),(442,959367887847833764),(444,16443564247),(445,887298196832829572),(446,896305396087570564),(447,950348591616016516),(448,124804368744580),(450,136903426236500),(460,139650191917119),(461,1026937276964839556),(465,1468220762757849094),(472,122060220784775),(473,1153045214095073440),(474,8560329705974398263431),(475,1035945575865442438),(477,125906229469331),(481,12349415584),(482,127557309071529),(485,4612240021110173220910),(489,15053020595190753755202),(491,923326993851793540),(493,932334193106534532),(495,9335115478367811158180),(496,986377388634980484),(497,9445746397715938058400),(498,14095024016102882517047),(500,37783433336941040001228877),(501,572017632325533727),(504,8782535928677774487155115309834286),(511,8302025743295558443153),(519,13208337187768711651407),(521,1657384043480211504),(523,1040432680335081607),(525,1153045214564942029),(529,8486204891529061244949),(532,4686017987458655567903),(540,139653480374441),(553,2150158273189152981948456065581074),(560,571987392802979860),(569,131407076188334),(572,120960574849172),(575,1130537661654278292),(580,9482639878714182238344),(588,968362990125498500),(594,8744747577974843482260),(600,124826092304153396034289690),(604,9371954913972309246110),(605,9371954918370355814558),(606,9335034403677772824780),(607,1040455773166313638),(612,2535563671855448907461402672087084),(618,1040433780048076967),(621,5192928284427907616650293788524700),(624,77380587606841232384024780),(643,1135030266232471708),(645,125908847075538),(654,106389051208812818512216095),(656,2576128491667288936085707345477676),(659,1139547610023395497),(678,1121523864994103479),(679,1144037465621446814),(680,1720444883154100286),(681,1148557009912176828),(692,945894393560854487196821340198),(694,9408852910117267865652),(704,15436906723),(708,114855811842966642972205093),(712,626467786025548770678129852580),(714,626465669999504546960073957460),(715,9445746393866841620625),(716,77380587629359780612186260),(718,1616862093402497118),(721,1062977070777794724),(724,131401304367238),(729,7181353014),(730,124807321944247),(731,13208620918393929523270),(732,1121527164602958022),(733,69219268278169972659003554),(734,134705074331846),(735,1121523314164293758),(736,9371990951566763475142),(757,12752183477),(758,9482761497894420988060),(760,16711622708),(762,990909025943101573),(763,945856316234855744563084771390),(764,118207298977924),(765,38387859353261305942695989),(774,307042076661112988414421516332),(778,127557309087879),(779,1013431426018943123),(780,138554371571884),(784,9371981942711529709673),(789,311994441502579288907440308268),(791,1396163717401862163),(794,139654017630414),(795,131407076245678),(796,139654017433774),(797,14094753694022032531518),(798,76775054691298201841582238),(800,9335088447423123341340),(813,1878068121400131634),(818,626467786025566774630070681732),(837,123707407540383),(838,9482761497894420971616),(844,139104932864169),(850,1720444882952609823),(853,139102516822173),(855,1148548761762881695),(857,123706400809108),(859,279253417023766550),(863,5132066197616472053826709005697192),(865,1860056470931300383),(870,76473708774693921722433724),(872,1148536116574019782),(874,7748194942240954539450896461873196),(883,1153061709319626942),(885,1148557008704381135),(895,1751936540138848260),(896,9408979024647776305248),(897,1769950938648330244),(898,309514329703691233527890755588),(899,9187541525778134745284),(900,1751958533056086060),(901,1823994134176776196),(902,1842008532686258180),(903,9372044968920882782356),(904,1878069770264682516),(905,1121523314164293729),(906,3514653),(907,1445714860993806384),(908,3137845),(910,1153060607929049303),(911,116010960257179),(912,3481873),(913,999917325514866823),(914,77078208514932941027475639),(915,12282405030),(916,103915929854108),(917,1031427681043259561),(918,3416349),(919,1148554809278136489),(920,139104663568468),(921,3547421),(922,8486529217774857560160),(923,3547423),(925,3252517),(926,119687567288493311217205314),(928,15237573608719084118071),(929,9408979025202230313134),(930,14499618272979467206722),(931,123705862897680),(932,1783483730447679532),(933,1819512527466643500),(934,1842030525603495980),(935,14942340130748496445506),(937,1720444884831887391),(938,4612172453919945277469),(941,716158662347989127),(942,136901949841586),(944,4685936913316292501535),(947,3547447),(948,3252551),(949,1720444882952634415),(952,101167352160422),(955,3547457),(956,3252569),(958,3318087),(959,1139528917520195732),(960,80273342496875),(961,92368775725188),(962,14610298737421724516418),(963,1026900988382969956),(964,954843394345042004),(965,1134987379439861884),(967,1143994578694602878),(968,9003038029852519579796),(969,123709488251039),(970,3514709),(971,4686017987458655567934),(972,9408956494009484279928),(973,3514711),(974,140754200355045),(976,963850593599782998),(977,983032594112199574789814927438),(978,7305658338148032249991),(979,1035908187637710950),(983,3514721),(984,1008886589873487968),(986,9408956492908697215096),(987,3416421),(988,3449189),(989,3481957),(990,2535563671855190644012429787316228),(992,572025879065829414),(994,3449191),(995,3481959),(997,1657384043480358929),(998,810728206269186100),(999,1067480668995952776),(1002,24764162152),(1003,3481969),(1004,5111726834912036085116708355776617),(1006,126459139006569),(1007,9408979014756534509774),(1008,66527433195552),(1011,3121529),(1012,75264155684695099590377606),(1016,4686017987454964072479),(1017,9335065928322052685958),(1019,98967322140813),(1020,981901280825409620),(1025,3137895),(1026,1117012568181407864),(1029,9335065932723052249140),(1031,9482775008697330098359),(1033,990909030104211589),(1034,4612068853535994019869),(1038,4686017987454964064273),(1039,1396163716932059167),(1045,673467491848248150193405566990),(1050,25502392427),(1051,2535600813381837659187021967958045),(1055,968375087236456583),(1056,8560329682331811217570),(1062,4686035978764199305236),(1063,88517128732700),(1067,139104932913336),(1068,8117526739426175123509),(1072,1657394489109315631),(1073,711649014467035166),(1080,604186074244249544311061151885),(1084,1612358492500041798),(1086,8523422683936004055175),(1088,175925014814737),(1089,4686035992508094652447),(1090,1148541615004549255),(1092,9445881522747256512685),(1093,8560316187477793742984),(1095,9408979013657022865618),(1097,563017030140674077),(1099,1139534415213011092),(1101,13577375661930608123949),(1103,68725651120160),(1105,76171329691790631067287748),(1106,136348636741648),(1108,7932991765588678615172),(1110,8560325195776425787526),(1111,25569468520),(1115,77380587633871626778149068),(1122,1139514621721690274),(1128,633901773675243375689527959700),(1135,633902378470018916152197423266),(1139,13221953669),(1140,9445872501804441968788),(1147,9408668240540568223906),(1151,1040453574143000708),(1152,76170591772482038597779605),(1153,139654017433777),(1154,210564866326629),(1156,4686036000206823546911),(1157,981897982156251301),(1158,8560325195772399239237),(1160,11437553330685045284895),(1161,65893984233300869403254917),(1162,544992733207896084),(1163,8043748802220791185540),(1165,1116972980930379896),(1167,66527433310240),(1168,32946955232168386186657838),(1169,572023680109117471),(1175,633901773896676362166604251298),(1183,9187519004480523124904),(1190,9187519006129790566568),(1195,123709689569415),(1200,4464580486931893624861),(1205,77078245444448234050519202),(1207,1819512527802261548),(1209,5152306513329557611513798836142216),(1213,175925551693855),(1214,175925551685661),(1215,136905573720233),(1216,1035927977974374454),(1217,123159665344633),(1218,1720444885033271358),(1219,14093884498192558907423),(1220,1878069769794920477),(1221,1121489226619396244),(1222,33249445004552116728627268),(1223,544992733677461521),(1224,3383607),(1225,14093884498192760234015),(1226,3416445),(1227,14056855885013754445856),(1228,981897982156128310),(1229,175928370511889),(1230,1720444884832018494),(1231,1153061708313116883),(1232,9445872506202152952006),(1233,4462669916623847844076646281920645),(1234,115463853326531619990200342),(1235,1153045214430232721),(1236,9445872506202152935572),(1237,1396149973036736534),(1238,229256563826780),(1239,1148557009912430812),(1240,122060220833990),(1241,3383679),(1242,3137917),(1243,4686035996358398689309),(1244,4686035992510107738141),(1245,14430101663),(1246,15101255887),(1247,279253416822439958),(1248,118211795656837),(1249,9150598490336890331256),(1250,37783433363966486458892368),(1251,134702322122872),(1252,123707407458440),(1253,13208364209916567396422),(1254,25703686248),(1255,9297978755151536250903),(1256,1026906485068472348),(1257,1098995421160833117),(1258,9408979025203170083004),(1259,140754200363221),(1261,12416122932),(1262,9408965503957450866831),(1263,140204713124072),(1264,130857387729111),(1265,13577348634285194215472),(1266,968365188880334983),(1267,3210012722242485739540),(1268,1148519072331514015),(1269,17181909161),(1270,1153022671891398710),(1271,1148519072331612319),(1272,3416405),(1273,604186074354943536044875022504),(1274,9003074083391570215081),(1275,1044962122311327910),(1276,125906363785349),(1277,15348127970173423058976),(1278,886458763938104537795170590758),(1279,15503909074),(1280,140754468937912),(1281,1099002018432434381),(1282,77078245408419437501218975),(1283,14899929223),(1284,140202162249863),(1285,120960574963893),(1286,1720444884831944759),(1287,140202833797255),(1288,940872212810579066202964213789),(1289,9408979022453115945148),(1290,1035926878462746676),(1291,896317493198864519),(1292,2629943),(1293,101715295535132),(1294,81919253839900),(1295,999886538988011662),(1296,1153045214430617760),(1297,117109263867956),(1298,92368976642100),(1299,1724939137671037008),(1300,3023207),(1301,136905640345652),(1302,140202162569375),(1303,819737051435286580),(1304,136905573728425),(1305,1116974629257904180),(1306,139104663273524),(1307,1143996227424780340),(1308,1607844447579144240),(1309,13577375661930272391216),(1310,262470492037476332793191841836),(1311,9002970478057333629075),(1312,968383332164452484),(1313,1148538315798208669),(1314,1121523864993988743),(1315,117109263868038),(1316,1026940575633997924),(1317,604184865318402917431044898984),(1318,104465954168979),(1319,9445872513899069612189),(1320,140202162667679),(1321,117660160016436),(1322,123707407458449),(1323,3456759802611396243639982158753626492445540356),(1324,92369781506076),(1325,12415582260),(1326,127557107761288),(1327,139654017376430),(1328,3416373),(1329,8302025738897511932049),(1330,101716167950390),(1331,136901614174262),(1332,115460348701911729182859374),(1333,14430126215),(1334,117111746961555),(1335,12148088980),(1336,4686035992507624718367),(1337,238718271262851104),(1338,1135026966690889852),(1339,14430027955),(1340,76473782561664169179316385),(1341,88521222914078),(1343,3449209),(1344,1139533859148005463),(1345,544992733207715869),(1346,544992733677486097),(1347,123709756727431),(1348,131406069620934),(1349,123705595429000),(1350,123709488152735),(1351,3383655),(1352,1144051210926227582),(1353,9408843898519966613556),(1354,116010826260646),(1355,9335052421375286984858),(1356,1148557008301629628),(1357,1153061707440586911),(1358,123157718433888),(1359,4686036001307274756144),(1360,574473698252265855907775185030),(1361,1139532216055480488),(1362,1144038015041675390),(1363,9224371956933029240979),(1364,85838345315523856779345932),(1365,12349366326),(1366,571987392601571360),(1367,3121461),(1368,51509329334361160360861263422269071366),(1369,169882936098908),(1370,208915598712924),(1371,1711437685778554909),(1372,117111746961556),(1373,2150170653798176453410861072367660),(1374,176475173437460),(1375,10738630801),(1376,71939646596776408078729384),(1377,4686035995256873697318),(1378,106389051217826614903808017),(1379,4686035998005652791334),(1380,17181909173),(1381,136901613240372),(1382,12349145109),(1384,1720444884832018526),(1385,175926021455889),(1386,9482747975546707083364),(1387,572025878327312416),(1388,175928370511903),(1389,886453928013460644046087569414),(1390,21475098641),(1391,980563370873363782899528482848),(1392,1441221702968410143),(1393,1441221706256875551),(1394,1153061709319880926),(1395,175930383532063),(1396,1035926878865449012),(1397,1035947774888738918),(1398,1040445876421034153),(1399,210565000568924),(1400,169328482099236),(1401,114861087508179586827198500),(1402,1139531116677685405),(1403,954862087519248519),(1404,9335151507164830122189),(1405,9335151503865355395219),(1406,7859209291242790887558),(1407,1396149973036736550),(1408,1067476821644779680),(1409,1711437685778645084),(1410,1396185707164639270),(1412,4686017987458655625286),(1413,1026920778988101686),(1415,9039940542241825022120),(1416,279252317310812180),(1417,8302025743298779676831),(1418,176480005865580),(1419,208915598884909),(1421,14020088513049064480837),(1422,9002857885867559002276),(1423,247725469376684054),(1424,3547445),(1425,981897982156111924),(1426,114861087508179586827198532),(1427,604183958476455246671172452557),(1428,101167217770643),(1429,123709756727494),(1430,9002839869819446468756),(1431,136901949841589),(1432,29059457086),(1433,4685896367175616430100),(1434,13909417040410885677094),(1435,8560329707623531487365),(1436,572025878327255072),(1437,77078245408419437031456927),(1438,1157562009875103927),(1439,14430126175),(1440,66498779238544706425299091),(1441,136904567095465),(1442,14765695109),(1443,101167351193651),(1444,1144031964371361887),(1445,117111747141780),(1446,959367336615452819),(1447,101166412464276),(1448,169333045501972),(1449,1927609366165757972),(1450,936835043887792261),(1451,136904768659640),(1452,139102651064477),(1453,138555176722556),(1454,140754200363177),(1455,2150128559605231334346751075393563),(1456,4686035998008136097847),(1457,12349243425),(1458,1396146124611698719),(1459,279252317310844960),(1460,139102516387987),(1461,1711436586065633372),(1462,136904768659625),(1463,14899929301),(1464,68916630859771112412479620),(1465,1135011022027194523),(1466,5111711970865893116038532394287244),(1467,136900540366996),(1468,122060220711091),(1469,16712007861),(1470,623995531322313148935049543828),(1471,14093884498192760496183),(1472,2287643989510319243286),(1473,69521167673649961752740008),(1474,140754200207544),(1475,990909029164556421),(1476,140754199961769),(1477,1044962122512515238),(1478,1121523316177813670),(1479,9003074084491283415253),(1480,196271215050844),(1481,196271215165548),(1482,14430027923),(1483,8523409190179820552351),(1484,1121522215256899720),(1485,117112082825397),(1486,66497856833789775383339156),(1487,314470321470415540720478142508),(1488,136905574113464),(1489,33249445004553216239992870),(1490,9445746396066401747101),(1491,69521019982603231002116230),(1492,101166278246535),(1493,572025878931234864),(1494,4686017987453890322449),(1495,139650191056927),(1496,4058770141607484588068),(1497,13208440781555660283974),(1499,1153060607928934560),(1500,208915598884965),(1501,9372081014208897974367),(1502,70427862038360933633769640),(1504,136904701681848),(1505,1044962122310688903),(1506,1396163716932083743),(1507,37783433354957087375491120),(1508,1148554806459515039),(1510,118211795779765),(1511,8560320698775479427205),(1512,1067447680156934276),(1513,38388006945228844220153904),(1514,140202833797318),(1515,1040432681274720391),(1516,62870636630566821956829329),(1517,9408879922918536241297),(1518,1711436586065502237),(1519,1135011021691650204),(1520,1711436585125978141),(1521,119860593524904),(1522,77380661434325732129390767),(1523,12282405039),(1524,1445725306757038142),(1525,4685968442362444513312),(1526,4685936917165052788753),(1527,13208364209916567396390),(1528,1044962121102721159),(1529,140202833797330),(1530,4685936913315822567455),(1531,101167352037439),(1532,101167351193639),(1533,13577375661930608123952),(1534,1148555358832025663),(1535,187470893678624),(1536,1139528367697477686),(1537,1144031963700273247),(1538,14021128846213060010020),(1539,208915733127260),(1540,86871083065377),(1541,1148522919883980959),(1542,6494006103054195196039),(1543,1139534415481462938),(1544,1153045214429700129),(1545,614087777406189935886229307409),(1546,4686036011753105244222),(1547,77380661420841874503745735),(1548,1720444885033402430),(1549,1720444885033213983),(1550,9261364533069014925476),(1551,13577299091390624178253),(1552,1026919679208005684),(1553,1144039658134380649),(1554,1026920778719633462),(1555,1135032458745421929),(1556,1026937271394050132),(1557,63777626210742465494925444),(1558,1387155418031472669),(1559,1044958821762605192),(1560,4612172463818771496996),(1561,391843407708020756),(1562,1139528365549494324),(1563,1720444882952609847),(1564,9002857885867424759941),(1565,1445725307562344510),(1566,75264635322576059558822052),(1567,139104932921527),(1568,15053020599039849799746),(1569,4686036011203483729982),(1571,16846086342),(1572,175930383720496),(1573,130307430523052),(1574,1148536116573946015),(1575,936862535100989575),(1577,1148557009912447198),(1578,140202162667727),(1579,139102516822221),(1580,13577299091390355341329),(1581,9150553446643297149048),(1582,1657381842846081063),(1583,14094708658021262041135),(1584,1144034165945630846),(1585,13208337187768913027151),(1586,8191286701821508419719),(1587,14020912673430140526628),(1588,122060220457095),(1589,140202162692255),(1591,13134644787616139747396),(1592,123709958094993),(1593,25503432811),(1594,208915733127269),(1595,14020660528483910279252),(1596,208915598762076),(1597,118211393142943),(1598,208915598639163),(1599,1720444884831576111),(1600,62871706577752443885592712),(1601,1139527816062607517),(1602,9002961468658854166676),(1603,940942028867007175288410570820),(1604,886461786031288140784453672992),(1605,4464598511778850947140),(1606,9445881522746920722591),(1607,13134568226422474448964),(1608,210015244501051),(1609,9003051565391419875492),(1610,6491133674458315069748234611212294),(1611,8228216230858358964254),(1612,108312969494662),(1613,175925820129311),(1614,127008694296791),(1616,14429184071),(1617,68916594074382001775976583),(1618,1720444884026376251),(1619,623995532539951397781544075412),(1621,15200612569876795883537),(1622,1098979476296196244),(1623,981902380337037398),(1624,29058646048),(1625,262463237744553761983627837444),(1626,9335169515514481582200),(1627,1720444885033345086),(1629,4612154448320549060676),(1630,127008492937429),(1631,108207052178212438181470246),(1632,1044962121573073032),(1633,572025879065509936),(1634,564564738657305821257787383944),(1635,563017030878871584),(1636,119688342092277903713206338),(1637,8228216247351033626654),(1638,1139536613564719249),(1639,1121523315238346888),(1640,11275468849),(1641,8560329703775375245478),(1642,9297978721614351212598),(1643,14899962071),(1645,127557107327109),(1646,127008962322567),(1647,15503966423),(1648,118211594543263),(1649,1044949476047986823),(1650,8560316187477793636484),(1651,70126220951332925597876358),(1652,8560298169780749336712),(1653,1148545463832297679),(1654,127557309087877),(1655,8560316187478465282246),(1656,8191286718314249969809),(1657,8486452634595120971910),(1658,131407076245695),(1659,9445881522747927675086),(1660,981889732597473426),(1661,1116979029250982008),(1662,9408979012007554154656),(1663,136904768790711),(1664,1720444885033402462),(1665,52292129844532700460974216),(1666,16980582569),(1667,139654017458350),(1668,1787957642321502212),(1670,1396172513025081391),(1671,11437445226701466550279),(1672,140202431144134),(1673,9408961004756541432034),(1675,9445872500154704396447),(1676,38388006945228844958449744),(1677,67102983767833649421090950),(1678,1008892638194090080),(1679,1387164214124494893),(1680,139104932864184),(1681,101165808386193),(1682,1121513419298078868),(1683,92368775749764),(1684,101166345355316),(1685,15503909011),(1686,101167217770629),(1687,828754701621395602),(1689,5192923331761572835453108523466949),(1690,1720497661725851703),(1691,14021128846213060010052),(1693,127557309087913),(1694,9003056068993060470917),(1695,756690505009897493),(1696,828762948696703111),(1697,14430150791),(1698,125355600846953),(1699,4686035998008270110749),(1700,968382783885336742),(1701,13577290084191100600337),(1702,950348591616041092),(1703,16711983288),(1704,101165741252743),(1705,1720444883556876350),(1706,1720444883556900895),(1707,1049447026616762533),(1708,8486529194685113376822),(1709,604183654732200676539210301572),(1710,7859159753297432559764),(1711,92369514045574),(1712,9187550532977523703905),(1713,1121526065091354820),(1714,14430150854),(1715,8117526753722108256404),(1716,959366237707739270),(1717,1121527164602982497),(1718,8265136760400524206236),(1719,1098999269653364805),(1720,1098999269787607236),(1724,57128128270896396512624776),(1725,1603340847884836900),(1726,1067480668794552456),(1727,9224471042172816867506),(1728,123707407442068),(1729,1747451633954234372),(1730,38388007008278688777617437),(1731,8302034753244129132560),(1732,114362498449541),(1733,139102516387973),(1734,572025876649533493),(1735,120960574529669),(1737,9445881514501254799550),(1738,4686035991409052614685),(1739,125908847091925),(1740,1013431976714305681),(1741,1013431976714281105),(1742,1139534415078768836),(1743,25233924199),(1744,8302034753246813479069),(1745,140203236532439),(1746,9335065932723455115348),(1747,1148557009174143191),(1748,21476401200),(1749,1116992775226917012),(1750,981897982155915292),(1751,486445939729874992),(1753,15385147558008279416877),(1754,8302034746649542385821),(1755,1121530463137497257),(1756,120960709206197),(1757,10738704517),(1758,27918278760),(1759,125908377288852),(1760,70126147096801536703266948),(1761,12349415572),(1762,77380587633871626778149073),(1764,17181909221),(1767,16712106153),(1768,1148557009039925461),(1769,1044961021927227590),(1770,87970863521925),(1771,87971467501701),(1772,1044962121035686024),(1773,140754200461493),(1774,1148554810553598177),(1775,140752589545631),(1777,14430126287),(1778,10671521937),(1779,226502952501268),(1781,572024229194088480),(1782,828755250907349137),(1783,127008962683044),(1784,1148557009912316094),(1785,140754200461543),(1786,1098995421161300116),(1787,101166412365957),(1788,16040902799),(1789,12349243525),(1791,175928370511901),(1792,12349341831),(1793,175934679031837),(1794,8560329705975069728903),(1795,123705862881296),(1796,15235473606),(1797,127008828481671),(1798,1153045214564941981),(1799,16711999669),(1800,7637744768021773295752),(1801,1396185707164614678),(1802,1396185707164639254),(1803,101167217770653),(1804,138551150149807),(1805,9445881521098660233422),(1806,968387732627292295),(1807,837766848812695697),(1809,139104932921569),(1810,169328482099220),(1811,136903493353641),(1812,16711852201),(1813,1121530463204597929),(1814,169334790332466),(1815,671102871911456821),(1816,9933226017),(1817,139102651064525),(1818,123709689569413),(1819,27649843304),(1820,1044962120297414791),(1821,24093073512),(1822,9335169517714511872120),(1823,10738630791),(1825,1098999269652856979),(1826,15503909077),(1828,9335169515514951745656),(1829,860289795288826018),(1830,66527433064465),(1831,1139531666433941652),(1832,544992732737953821),(1833,15369674899),(1834,1720444884831682607),(1835,136904701288617),(1836,140204713124024),(1837,8560320698225253294216),(1839,106389493953196283132256288),(1840,14093884496543895789647),(1841,15906668685),(1842,136901480038463),(1843,4686017987454964064285),(1844,127557309087889),(1845,1400689311288770615),(1846,544992733677477917),(1847,25234841721),(1848,828762948696875143),(1849,73753035317191154398240964),(1850,175926021447709),(1851,123707407343752),(1852,125908511531156),(1853,16711590057),(1854,16846143703),(1856,117110337593480),(1857,2150098843603384418180325745795078),(1859,139104932864183),(1860,7342533810797430243462),(1861,123707407442056),(1862,1139534415213011140),(1863,999917327125766310),(1864,76473118415829319271751849),(1866,1044949475913965713),(1867,123707407458452),(1868,11807303344999421444116),(1869,623991905946860888497117528197),(1870,97314900082720),(1871,210015244632123),(1872,10738532373),(1873,5903570659663812157493),(1875,208915598770235),(1876,38387859353256356462649382),(1877,9335097462319832473769),(1878,136904701550776),(1879,88518807060528),(1880,1720444885033345118),(1881,15101001873),(1882,140202833797333),(1883,118211594215559),(1885,33551491928950896100589612),(1886,4686036011203080994878),(1887,571987392802955284),(1888,21475344429),(1889,1720444883556876319),(1890,1819524075560099884),(1891,945894393560854487196821405758),(1893,77380661434346622783168670),(1894,4612140932571448213521),(1895,1076464776895717551),(1897,136349240860792),(1898,1139532215585407133),(1899,1026943868463816800),(1900,1099005318040723589),(1901,8560316187473632854087),(1902,15237582619218283315238),(1903,572008833413857312),(1904,604186074354943536044875063464),(1905,140754200461495),(1906,9445881522747927412910),(1907,136901479891080),(1908,136901479891092),(1909,9445872513899338244253),(1910,9408843893572164190367),(1911,307042076661112990063823175724),(1912,1153045214430625949),(1913,860291444757594268),(1914,1387155418165714973),(1915,73753035317191153525366917),(1916,9003056068993060438149),(1917,123707340431519),(1918,16711491744),(1919,1139547610023633080),(1920,139104932913377),(1921,828748653032251528),(1922,123156577312853),(1923,8781695141208057848015),(1924,1098999269653250195),(1925,1026943867390058592),(1926,136900540358813),(1927,136905574121655),(1929,136904835399780),(1930,8191340761509778415773),(1931,1153061707440578720),(1932,1031444175731146949),(1933,75264635322571110884180116),(1934,75566055071188231870718099),(1935,9335047913926496256052),(1938,122406174444905658178387972),(1939,8523413689380193239175),(1940,1008923424519667808),(1942,62870046294216368882516103),(1944,1076480171736342663),(1945,169334790348853),(1947,136905574113449),(1949,1098999270056042692),(1950,139102919499972),(1952,140754200207529),(1954,127557309071495),(1956,65894242622850078675615876),(1958,9003002016997144002708),(1959,1139527814586032285),(1960,127557309071505),(1961,123156577591383),(1962,1819630178432114720),(1963,1040457421964214408),(1964,120960574849181),(1965,119860794556561),(1967,792313664997628419433094897696),(1968,117110337675400),(1970,125908377272489),(1971,76772656267749662018011262),(1972,1031448573777354916),(1973,9003056068993060839629),(1974,1044962122512638121),(1977,65894242622850079749456006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2710907 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17fc26188af0d79 0x246c3c3878b0ba6 0x216433b86810cfa 0xf34035844c910f) (w 0x53c48048a1878e 0xdec45085e71236 0xf842fc8caf06fa 0x1e0c00383d707b6)) (q (w 0x20dc48d48a190b2 0x172c2f285e70f0e 0x1b41e483cd0866 0x3674279878b002a) (w 0xdec1b8847d1142 0x21643c1837f06fa 0xf321b8c007110e 0x1e9c2ef883780da))) (q (q (w 0x1c1be837b06e2 0x127465743718f06 0xf5c1ed83e10bf2 0xdc61b88789000e) (w 0xdc440285e7106d 0xf841be837b0f06 0xdc600383d707b6 0x179c1be837b106d)) (q (w 0x2e6c3c447a7800e 0x246c0a787d90112 0xdec3c083810f4e 0xf842fc8caf06fe) (w 0x1f3400383d707b6 0x2e720a7c78306e2 0x17745b6437184aa 0xbd43318e708703)))) (q (q (q (w 0x14ec0d68c648f03 0x1e9e0cb8a708f13 0x228a3ecc6f10015 0x1d2a41bc3c71ce6) (w 0x11f242ccec50ed6 0x265463a488781de 0x3c46ae48a18fca 0x15c03087a09157)) (q (w 0x15f411c8c888f43 0x2a3c3f787771203 0x240a749d98fc6 0x11144ab801314fb) (w 0x28842bd852f159f 0x3cb2583c6f30aee 0xe9c6774b0d80aa 0x26546334b198bb6))) (q (q (w 0x11246304b9d94c2 0x16644744bb58886 0x100469986908b33 0x11ec23c89a90cce) (w 0xbc5c349a98cfa 0x36fc1c78dc0970f 0x2b406f8f66977f 0x335a5e5c1ab022a)) (q (w 0x48c08b4c458a82 0x8408e41238236 0x48e0d6812301de 0x23f45d782a316cd) (w 0x232c714897698a3 0x31b632a8bb898cf 0x1eec59087fd057a 0x32262ff8d7b0f7e))))) (q (q (q (q (w 0x24d264fc8010d79 0x308c6024c6798ce 0x1e3a602c97912ba 0xac22a8e5314d6) (w 0xb12654c9351cf2 0x109c54442c5819a 0x13f427580089513 0x27fc31086889973)) (q (w 0x15f42c787b70fca 0x7344ff89670c42 0x163e1c1895d08aa 0x24d2310c28b0c71) (w 0x163e6338ca90b1e 0x130c33e830f12f1 0x28da187c47908fa 0x1fbc59082c5858a))) (q (q (w 0x11540e6830f0d12 0x32a42c78c2312ba 0x1af2187c93518ce 0x13cc6b3458f8c0e) (w 0x9a456e88309953 0x4640e682c484d3 0xbd4134876f14c2 0x3012134c06d11fa)) (q (w 0x23943db899503ba 0x21dc0908c510ede 0x48616b8097039a 0x301472d82971061) (w 0x1eec3b7880106de 0x2bc43ab8a611642 0x48c10c82fb11ca 0x254c03682690242)))) (q (q (q (w 0x251404b81cd093e 0x232c6338935061e 0x8660d282868243 0x13cc65481b306e1) (w 0x2514075849f12a6 0x9a66338935061e 0x2bc12680270105 0x31845da8095016a)) (q (w 0x340a013c4ef09c6 0x1e3c3fb81e5011a 0x2e1c08a80df01e2 0x21dc4a98069004e) (w 0x6740c981a11062 0x63c49a826910aa 0xff47b242698242 0x2f2c12b808303d2))) (q (q (w 0x48c5c3821505f6 0x21dc4a98067004e 0x6740c981a11062 0x38c2013c18f10aa) (w 0x5a2013c02701d6 0x21da10ac16316e6 0x68c0cb89530246 0x9c10b80671062)) (q (w 0x9e49a812104d2 0x335a090c19d06dd 0x15fc61e41238a5a 0xbcc34a42178cea) (w 0x1ff463682c284af 0x35ec3df87bb1642 0x3aec5d142698bfe 0x1af4753869f09b2)))))) (q (q (q (q (q (w 0x17342be85ff1772 0x89475b8aa0850f 0xb161c888868587 0x8d2179c4eb08f5) (w 0x13cc2ba423581d6 0x1164072847a861f 0x30c1be40e58d0a 0x3d5c1db40c38056)) (q (w 0x1b5a1b8c00300c6 0x26cc3de832f0832 0x1db400d80cf0076 0x2d9c58889bf09be) (w 0xa8c5568b3906d2 0x16f226cc33d0d3a 0x1c941b1865d182e 0x1422392c5350de6))) (q (q (w 0x374a3c7c3d507ba 0x107c22647bd8bc2 0x245c1d280088f7f 0x1f3457d84d4910f) (w 0x3b641da8eab097e 0x22c450a867b0afe 0x2c6225fc5cb1842 0x16e42e083d50842)) (q (w 0x16e64ed869489ab 0x12cc20f83f91645 0x2b7636f86f8922f 0x283436c8e651199) (w 0xcf46614afb8d3a 0x2dce4da8cb69633 0x2e8e5658aef065d 0x238a5dac0891161)))) (q (q (q (w 0x178c34a4bcb9402 0x19d434388b113b6 0x305e3378792980b 0x268e1ec84f71345) (w 0x29c261ec5f10d29 0x217446a8c51852e 0x6dc0d684931032 0x1a5c00f818f0ad6)) (q (w 0x30f451586610be2 0x1bcc4ed8696987b 0x1a1c61e88e518c3 0x319e145809e987b) (w 0x2f2a630c68718c1 0x2f2e47186f513b6 0x32a640589bd0269 0x2daa661c31f0241))) (q (q (w 0x336634e8987136a 0x30f661e85e71161 0x340e6638655137d 0x23747a0808911a5) (w 0x1bcc63085cb1162 0x239429a88d511ca 0x23745da88d28113 0x64c56b4bb58b96)) (q (w 0x14dc42e8ad78686 0x2bea630c0891076 0x2e8c34a866315de 0x1f3257dc50d0112) (w 0x45c06f8d0b9c02 0x2bec5da8b850ad6 0x2e8c61e8c6111aa 0x34d257dc50d0112))))) (q (q (q (q (w 0x1a745b587f51366 0x2e8e60288d90112 0x2ed66c080db1a15 0x2bec0d98ba31596) (w 0x6cc5da4afb987a 0x26125d1cc3d1596 0x1f344d98ba917ee 0x45c5dc80df0fea)) (q (w 0x13744698b850ad6 0x23345658ba31076 0x2bec34e850d187a 0x2bee0448c0511b2) (w 0x236434e8905065d 0x2bec044850d180a 0xcbe31184c88113 0x22634380891795))) (q (q (w 0x19cc09a8e7d1b89 0x4d60448573180a 0x238c2ff84dd1985 0x206441d8297026a) (w 0x23642bb81b70366 0x4d64698089180a 0x206441d82971985 0x23642ff81b70366)) (q (w 0x176c67a44c9980a 0x1a6c37286e90842 0xa5c5e98bc711ca 0x10cc2e588d90bfe) (w 0x15e434b8c051032 0x4d404484c30992 0x130c26485790896 0x276c4718089026a)))) (q (q (q (w 0x4d609a8ca90d0e 0x2e12264c33b1b5d 0x4d609a86e58be2 0x21e2482c6771e75) (w 0xe7446d8afb843a 0x2e8e43f849711fe 0x6dc42e82e31031 0xb8e08d89c9031e)) (q (w 0x1a40368cd10689 0x239437a88e311b6 0x301446c81350de6 0x235446d85f105c6) (w 0x22437a88e31746 0x239460288d9187a 0x3602171c1350de6 0x33440904bb581b6))) (q (q (w 0x1a2c3bb8819178f 0x2ee442e880114aa 0x1f345da883b1372 0x197c46984d5075e) (w 0x1a745d085db1d5a 0x1bd44718ba311aa 0x22409a86f311ca 0xb8c60288d9187a)) (q (w 0xcf408140898be2 0xb8e2f089de826b 0x24fa5d1cdcf1161 0x2b425e5c3ab1c12) (w 0x1da43a28cc90d46 0x29dc17647698ef6 0x16c42d781eb073a 0x1e8e3d1874894ef))))))) (q (q (q (q (q (q (w 0x235a5e9ca2b1745 0x221c24a4bf78112 0x11547198b6f0a82 0x1d9c3e289fc980b) (w 0x30f60da857a93fb 0x180c5fd82431af5 0x32a626788d298c3 0x236a664c5cd191d)) (q (w 0x342e1ce83ab10f2 0x202268ac6771be5 0x27f636b880d13fa 0x34c66b0865f0d29) (w 0x26cc3b4c7690395 0x176c34b4d33951e 0xb6606482d89a6b 0x2c9e3408b271645))) (q (q (w 0x32f41d58917078d 0x172c1c78d97142a 0x2a4c2494cbd9842 0x319e2178c669a73) (w 0x234c6aec4a111ad 0x35ce24e88d49acf 0x35d621f8c9d1645 0x138c6bbc43f1645)) (q (w 0x15fc4514d9187f2 0x172c610838f0d02 0x36be44384969b3b 0x2354469891716dd) (w 0x235a6d8c49f0942 0x2c8a6c8cdb11b22 0x235421f8dc599ae 0x235c6c888d3093a)))) (q (q (q (w 0x36461fc89171b62 0x2062368c99f0da1 0x23826d8c8d91d9a 0x1b425fbcd9117ee) (w 0x234a6e3c421083a 0xcf436b4dcb8936 0x2e164ed8b849b9b 0xfe459184eb1b95)) (q (w 0x19dc5d14dcb97ee 0x1ad46e585071747 0x23845e98bf70aae 0x2e8c28145079b22) (w 0x155c1fc850707ba 0x23845e986b517ee 0x26c428145079b22 0x37141fc83dd083a))) (q (q (w 0x2fdc2ab850711aa 0x36444708bd30d6a 0x2362281c91707f2 0x140c2ff85078a16) (w 0x235248bc8d308ae 0x115c1ec849f1a72 0x2e8e3ea864e9363 0x112c40c8bf7852e)) (q (w 0x23944d888d71b8b 0x234c21985d11a32 0x17342834917922e 0x11dc1e085b88a0f) (w 0x140c48b88e10cee 0x3aea1e0c8d308ae 0x193c32382951d4e 0x1edc3dd87d30ffa))))) (q (q (q (q (w 0x23642ff85cd191e 0x134c23b838f0706 0x140c21988cf11ae 0x16e633b84570952) (w 0x17fc64782971471 0x142c22588d91032 0x24141c185030866 0x16e4283850308ae)) (q (w 0x2fda283c4570a06 0x112c46c88190bfe 0x174428184330a16 0xf0428388e108ae) (w 0x127c46a450791a6 0x28740d881148b73 0x113426b883b00d2 0xf741e0850711ae))) (q (q (w 0xa5c40e43c187b2 0x2a3c4d98ec68a0f 0x14b424949058c3a 0x1bea48bcc3508ae) (w 0x365c1dc88b71a22 0xf642818f3d122e 0x28d44708c350d52 0x234c1e088e317a6)) (q (w 0x245e4578c068783 0x6dc19885e51b61 0x296c08d82e7174e 0x221c222838d07a2) (w 0x53c337845b00c6 0x2a0c46682750926 0xeb426e887f0326 0x26c624e88d50a6a)))) (q (q (q (w 0x940158e1f04c1 0x2c041818d1b047e 0xd6467c83511b56 0x281459d8887003e) (w 0x199c22e845b06fe 0x26c442e81ad14a2 0xcac343887f0a6a 0xeb41d286b5027e)) (q (w 0x2392012c49d11aa 0x13740128261922e 0x23945778eb0804b 0x9424b8bd50a1a) (w 0x236c24e88d509ba 0x2f5413040259aba 0x941d584a111ae 0x9626e849d11aa))) (q (q (w 0x2174322851d1421 0x26543d78c6b0d7a 0x1f943f688e50522 0x235434489170fc2) (w 0x233c26b81a1093e 0x2172130c02511a6 0x1c2463582911ca2 0x245c2c78c7d11ca)) (q (w 0x1a243f2899511ba 0x22844724359997a 0x130c28588d917e6 0x235c251879f06b2) (w 0x1154240846304c2 0x236a130ccbd0d12 0x3d644ff8383191e 0x3154472435988aa)))))) (q (q (q (q (q (w 0x13ac27e8b031646 0x23642ff83590986 0x98441d8a1d1cf2 0x26543db845508c6) (w 0x98665e86890fca 0x399a1acc43b1589 0xf468744a3851a 0x191625088d2807b)) (q (w 0x2f4c47084bf1869 0x278457444bf8d6a 0x3b640a7479f8c36 0x2be46888b229143) (w 0x27842bf85d70c5a 0x238461a867b0756 0x3c7a4d8c6b517a6 0x30d422a8d9718aa))) (q (q (w 0x284635a8bd311c2 0x23946d388d70c8a 0x238461a861b0f3e 0x16ba3cfc6b517a6) (w 0x2a1440c4a35873a 0x33d41d9818f036e 0x369c11986f10662 0x284446984a111ae)) (q (w 0x2f4c4708c351362 0x17124d8c4bf0d6a 0xeac2bf85d7050a 0x30d231ac6350c72) (w 0x1ad45e988e1137a 0x14dc214885c8c73 0x12fc40c8c710a1a 0x278446d880b11ca)))) (q (q (q (w 0x238461a89b10c6a 0x2c4a214c6b517a6 0x207442e4a11835a 0x26c447284bf1422) (w 0x1ad45e988e1186a 0x207621482971016 0x207421987d50c99 0x12fc31c8429052e)) (q (w 0x1ad45e988e10f3e 0x18e602c83c88853 0x3bc443879f829e 0xe3c2748e531b22) (w 0x234c6cb8e791c66 0x21fc21488d70942 0x1ad45e988e1186a 0x238424b8c348853))) (q (q (w 0x1f5628686b517a6 0x1f5440ece3b1a15 0x10a446c84bf186a 0x1f5635a8bd311c2) (w 0x236425f881d1869 0x1ad45e988e10852 0x2a346028d668853 0x1b6c1a1885d10fe)) (q (w 0x10a434487e31366 0x238461a87d5097e 0x22c2214c6b517a6 0x2cd40f585c70bbe) (w 0x10a457483ab0c36 0x1a24466833d186a 0x1ad45e988e1097e 0x10e445844bf8faa))))) (q (q (q (q (w 0x1b4c2148ae9097e 0x10e664c83cc8853 0x30d422a8e331a71 0x12fe35a8bd311c2) (w 0x19123eac0631a99 0x238421488e5097e 0x22a25fc6b517a6 0x26f45f9880b0512)) (q (w 0x235c6d382330de2 0x238461a887f097e 0x239435386b517a6 0xf5425d408b8852) (w 0xe3403f840a8467 0x10a612d808280ff 0x12ee2bc85030aed 0x2f625680bd08a5))) (q (q (w 0x17d2229ca831075 0x28a432344ad81de 0x17d604588e2897f 0x17d2322c0eb1515) (w 0x350c1be426184c2 0x34e46fa80ef01be 0x19dc24a887f11ca 0x191e13088e108aa)) (q (w 0x22435a86f91709 0x23845e986470da6 0xb4260426184c2 0x2fe409d402d88ee) (w 0x1ab470d413b9aa6 0x202e33b84768c8f 0x1ba4497828915c9 0x6d42ba42898d4e)))) (q (q (q (w 0x1edc4ca8b24903b 0x1407389a2925f 0x200c43c40058366 0xeac21c48039d86) (w 0x93c72544399a56 0x2bdc6e1424f8612 0x268e2238b0c8613 0xbb2205c8710815)) (q (w 0x125c337839d0b6e 0x13cc4d345b78926 0x260c4a04871836a 0x241cb829e934f) (w 0x232a14fc68303c6 0x23dc38743979836 0x22ea4d8c2ad165a 0x167a508c8b905fa))) (q (q (w 0x35cc4704a299e32 0x1a045144a3991a6 0x24c417e89409453 0x100c1fe840a958b) (w 0x1a221fec4070812 0x1f9436b83670c7e 0x1d4453089b30ede 0x1ddc31d44038d3a)) (q (w 0x1ae43f189b30fde 0x10263f289950d3a 0x205a31dc5db02f5 0x3bc1ed4ae5978e) (w 0x13bc5f14b0381be 0xacc1894b2589c6 0xdcc17582270627 0x177c42082f500da)))))))) (q (q (q (q (q (q (q (w 0x2cd61b881e49083 0x2e1606f80ef029d 0x35fa420c1fd1081 0x11743e64bc78d02) (w 0xd9c12286b897ef 0x138c277880497f3 0x16e339805a9933 0x369265ec5d11181)) (q (w 0x176459b4cf589e2 0x33e633b8ee2966f 0x1f6251fc685147d 0x71406147d98a5e) (w 0x71633d8af88187 0x3db257cc4ef0835 0x1a0c0a04d0b8bca 0x6be0d783fe8283))) (q (q (w 0x371a1ffc6f50b31 0x363410645998a8a 0x343e33b8f1a841b 0x35d22cac4430b29) (w 0x15143684d19888a 0x342e6858e908da3 0x26c211dc57f0475 0x1a0452549b1995a)) (q (w 0x1afe33a86be9497 0x1c226dc4db0655 0x31e456f40718322 0x2ac60878ab08323) (w 0x2dc057827d013d 0x2b7e1c583d084fb 0x31e643685cf10d5 0x32b64b285cf12b5)))) (q (q (q (w 0x2592450c4171141 0x17444364d1b8ba2 0x85412a81689a73 0x129410a47f78fee) (w 0x1c1a744a5837a 0x2f7e1168bde9a9b 0xe9c3188d07078d 0x2daa1e3c5db1ac2)) (q (w 0x175c69e46318d3a 0x15fc2eb89f69a7b 0x268e03d89a293ef 0x288267ec53519f9) (w 0x38c7214d678dee 0x20045908c2c81c7 0x35d62248aea9ae7 0x35fe17e80971255))) (q (q (w 0x13e42bd8ba50b29 0xe245754595836a 0x35fc49d892b1d1a 0x36462968d989b1b) (w 0x6d46bf893b1b1a 0x13e46c84d8d89f2 0x36460da82fd1276 0x2e8a6bac4431ae9)) (q (w 0x24843c68295087a 0x18943118745147a 0x324436c86db0d46 0x2842ab895f121e) (w 0x27344b3886d0686 0x258c66689550fba 0x14dc57583e70dea 0x15d42bd850d0a66))))) (q (q (q (q (w 0x13e467e8d911aea 0x28617e893b036a 0x363422185330ae9 0x13e42ca86f512c6) (w 0x21c22cac0a1036a 0x24ec04b89630dea 0x286050892b0b2a 0x23022cac43f15d5)) (q (w 0x35fc4b186f51e82 0x1b6649d82fd1256 0x3bc23a2c32715d5 0x1d12438c6f509f2) (w 0x1c7427c8871088a 0x2b9a438c6d90dea 0x21b40cb83431876 0x259c20d850d0a6e))) (q (q (w 0x20a427c869b0d4e 0x247a34dc6d90142 0x259c0cb83430fba 0x20a429b853510da) (w 0x258c77586d90142 0x13e4706869b10e2 0x1b6427c871d0e8a 0xf8407386b28d37)) (q (w 0x1fc43ee8cbd027a 0xa5c4388963113a 0x20a40cb86f112ce 0x1b64607812f0142) (w 0x6cc2ba843f15d6 0x15d2097c69b09f2 0x21b40d48af50b2a 0x4be36c84f9025e)))) (q (q (q (w 0x4bc299852d15d5 0xe2c1e2412f8db2 0x1fc42e587dd197a 0x159c29b886d032e) (w 0x259c43889630db2 0x20a434d82970de2 0x4da050c12f0142 0x28409783e18366)) (q (w 0x232404b88b88143 0x150c0d28f14825f 0x2f4c5158dda8b2b 0xf8e29883e28d37) (w 0xfe42cc8cd714e9 0x14d437985770af2 0x29843b78ad28b33 0x21d4417833b185a))) (q (q (w 0x6cc0d681b710a6 0x3ad44998599031e 0x1c9434b45998546 0x1a6c2cc88fb05f2) (w 0xfe42bc45998de6 0x64c59946b38aee 0xcc408146d98696 0xbdc17482e703d6)) (q (w 0xde440189648e4b 0x25e41ce850d10ea 0x166424a84930f26 0x1d1633a895b0cc2) (w 0xc244738173076d 0x15c40d9888b07a2 0x1a5c77e806d1b86 0x1a1c4e385ab16b6)))))) (q (q (q (q (q (w 0x23242f386770cea 0x1a2c5dd41738e8a 0xe743b2879b091a 0x1cbc4bc84d51c2a) (w 0x179c51586750cbe 0x23ec33b8933089e 0x25945ad89430072 0x5ce464874502e6)) (q (w 0x17e45da86d910a5 0x23ec08b801f019a 0x200c4b28e0506e6 0xe74286856b10ea) (w 0x124c3c9869712f2 0x2592184c599092a 0x273c5dd80390e4a 0x2d7437989790d16))) (q (q (w 0x256c2f383091286 0x19843318a2b0cea 0x23240b98b5b0cbe 0x5cc51888c882e7) (w 0xc260db8dec82e7 0x5ca1b9c2a31621 0x186c6e6417396b6 0x1434503448d8b86)) (q (w 0x1b667058e048b33 0x1302392c137110d 0x142a3a2c12d09ce 0x1d723b2c45709c6) (w 0x1b8c173475d856a 0x19bc3478ba7140e 0x12744ba479b8bb6 0x126c4a8487182e6)))) (q (q (q (w 0x343452b487190e2 0x10c4458d40913b 0xba41408207142e 0x198c0f382f9167a) (w 0x12844a8490f9e1e 0x25d424f89509243 0x115c2718a0a939f 0x13bc07882709457)) (q (w 0x3c453788c89463 0x3b406e815094af 0x2eb44174aeb855a 0x21d450781b712f2) (w 0x2794250817d12a2 0x1b40ee888b0416 0xeb424b83c3031e 0x250c17d80dd0f16))) (q (q (w 0x3b452b893310e2 0x82e541885282fb 0xeb445488fb01d2 0x3b417d80dd0f16) (w 0x21c44a18e7b12ea 0x2482454ca571266 0x346c4548875035a 0xbec1e18e7b12ea)) (q (w 0xbec20b8a571266 0x105e07680dd0f16 0x7740be85cb1115 0x3743c583ad082e) (w 0x39ec4ba806d01da 0x295c49988711286 0x105e05581b882fb 0x32120bec17d14dd))))) (q (q (q (q (w 0x5f4464478b8cc2 0x22a61a589a482fb 0x2ef2490c45d17e5 0x2dec17f82ad0f36) (w 0xea41e749a59592 0x1e8e74f87a294af 0x29be2e7857d1915 0x17fc16881cd1861)) (q (w 0x234c13085b89747 0xcc448f45b98942 0x23647b288b0974f 0x140c45786bd0bfe) (w 0x238401288d30986 0x20625d6c8d70112 0x15cc0c7844b1c9a 0xa5c09044bb8976))) (q (q (w 0x48463888188243 0x2eee34487ef0eee 0x235a607c5b911c1 0xebc67145b98b72) (w 0x30ee26e8b389863 0x322e1c9806507a1 0x373a666c3fb0b45 0x8241134ce38cea)) (q (w 0xe340f4824d045a 0xf4433082c3075a 0x373c1808ccf079e 0x17e2104c5e700da) (w 0x152447242c384ea 0xe741d68afb0586 0x1be434842c397a6 0x125c24a85490cc2)))) (q (q (q (w 0xeac16188da99fb 0xb5c10442c399fa 0x1ad4161420999c6 0x3b32161c08917a6) (w 0x117440588d3099e 0x68c5e983ad0bf2 0x33f619d808911ae 0x217467e806d14b9)) (q (w 0x338c46c85e70586 0x111c40c83f70a06 0x187c7af4cfd8412 0x265454782210b5e) (w 0x1f6c3e987d10eee 0xe742be85cd1a96 0x19466783cd11b6 0x20640d1829719fa))) (q (q (w 0xf9c104844707ee 0x22446b88cf11ba 0x338c46c85ff0bce 0xc04550420997a6) (w 0x23945498cd68443 0xeac44388db15f6 0x338c46c887f073a 0x882467c20917a6)) (q (w 0x2a4c37c42218b56 0x197c33586910922 0x23760448bd30d6a 0x13543168d110011) (w 0x88446d88dd1ac2 0x233c1e68391005e 0x22446b800300ca 0x82467185e705ae))))))) (q (q (q (q (q (q (w 0x9846548cd8805f 0x2f4c2868a9311ca 0x221a032c08911ae 0x2174032849719ae) (w 0x2364104802f0586 0xbe2f3887f19c6 0x124c59e86e30df1 0x23344bf8b890cc2)) (q (w 0x2245e986b5005e 0x1e6c3308692805f 0x19617c854d092a 0x8261d680691d11) (w 0x7a2017c02f1161 0x89c112824d0056 0xae2f3888b0e26 0x234c044849b11ad))) (q (q (w 0x2cd2017c02f11aa 0x228c41b825907f6 0xba044c2171ac6 0xbe2f888b11c4e) (w 0x19c20f4c33d1bfd 0x245a064c0c9018e 0xbc60742218986 0x21fc42088b08587)) (q (w 0x1c4e3098a288a9b 0x2f540d981230e49 0x20ec25088d70a6a 0x285451c887f004a) (w 0xbc23188e10a9a 0x32846a9488b8bea 0x236c467c9b3120a 0x239471b83430a9a)))) (q (q (q (w 0x153450a8a391116 0x222e01788e108c6 0x236c0178d9f11c1 0x241419885b691bb) (w 0xe7459d88e515d2 0x14dc0d68a8d0cce 0xbc47085d10f26 0x3574547854d11b6)) (q (w 0x238451c88dd0fc6 0x217401784630a9a 0x16e447047939116 0x198c36745b9805e) (w 0x238c11084ba9117 0x23844698261186a 0x27345684221805e 0x1a7446d82210a1a))) (q (q (w 0x30d437b8a1511c6 0xbc47088d304c2 0x153416188d70da6 0x2eb441d42218f26) (w 0x1e0450142c389e6 0x37c3e68bbb110a 0x22c452d8dc3143a 0x88447282d7168a)) (q (w 0x28543c988d30b72 0xb0c01788e10a9a 0x16e42ab854d142a 0x234c1308c3511c6) (w 0x88601788e10f26 0x296c61580ef1bed 0x116416b887f1162 0x8863c988d30442))))) (q (q (q (q (w 0x2f42130c3390e11 0x15b42dc42c384be 0x30842ff8dc48977 0x115c23d868111b2) (w 0x140c2198c3511c6 0x238446a849d11a6 0xfdc6bb85b9005e 0x235424e88d308f2)) (q (w 0x140c01788e10b72 0x153621f85b887ef 0x31c5e38c211775 0xf0422b84c111b6) (w 0x12ec2a68b230d5a 0xfdc50e85030442 0x238446a849d11a6 0x16e422285b9005e))) (q (q (w 0xfde279881c8783 0x884466823508a5 0x16e446a849d11a6 0x22c211ac02f11c2) (w 0xe2411a85cb1d2a 0xf0429e84bb10ba 0x238446a849d11a6 0x396a11ac5b9005e)) (q (w 0x172c4588c2100d6 0x1ae2dc802f11c2 0x20ec0358bad1775 0x234c2ab823507ee) (w 0x238c2dc88d5093a 0xf0401788e1186a 0x14f40d4830e80d7 0xcec0cb8a84846b)))) (q (q (q (w 0x217429e8da0861f 0x48441d84f3061e 0x233434487ef0eee 0x235424e88d30442) (w 0xf0401788e10b72 0x1f32035c06b1032 0x1a0464584ef1e12 0x30846ce838f19ba)) (q (w 0x30d42e588b1142a 0x238446a849d11a6 0x1ac1e085b9005e 0xf74323406b91ca) (w 0x114e0d985b88783 0x12ee66b872517a9 0x16e429a887f08a6 0x2852229c8e500d6))) (q (q (w 0x22c47180250756 0x3ad4469802f11c2 0x20ec2dc88e500d6 0x1ac29a849708a6) (w 0x22c2012c5b911ca 0x16e4222838915da 0x23842fa86b51b3a 0x2fdc18d406b805e)) (q (w 0xed468c85c11916 0x1ac469849d11aa 0x172c4588c210afe 0x1b4c2dc802f11c2) (w 0x2854621406b804a 0x17d401788e115d2 0x9411088cd067a 0x26544d983e4876b)))))) (q (q (q (q (q (w 0x1fbc3f287e30eee 0x1ac229c68907cb 0x88446685f5076a 0x1ae01788e1004a) (w 0x9411084531199 0x1f321dac02f11c2 0x2cdc3b28b2708b2 0xebc46a849d11a6)) (q (w 0x22c461083ab074e 0x1ac2dc802f11c2 0x114e19e8c4280d7 0x1ae2fa806b0769) (w 0x2334045845311c5 0x28540128ae90442 0x9601788e100d6 0x2c6a017c4150b5d))) (q (q (w 0x14e4657406b87de 0x12c1e6408b8a5e 0x7341c182251542 0x942678c891976) (w 0x389c5bd8937124a 0x22ec03685e70e5e 0xb5c2d5857d0b9a 0x24e44a28e591286)) (q (w 0x2dda110c9411a9e 0x1af401588011662 0x24dc45d84cf00da 0x249433c86970de6) (w 0x24ec7568ba10bb6 0x353c49c85ff0442 0x25044a28e591286 0x1af46b988448443)))) (q (q (q (w 0x219c267802b1316 0x884397833b126e 0x249403682a3128a 0xc0442b89431c4e) (w 0x25042ed8b7b004a 0x331c0c78b4e8443 0xcf4426869d019a 0x215c4a185ff0442)) (q (w 0x2dec01285830602 0x3a110c9410bb6 0x1ba21daca870636 0x134449943ef8d5a) (w 0x25c24e892888a7 0x198417889b08a07 0x3ec08080d88a9b 0x2d9c58889bf0036))) (q (q (w 0xc0a06cc33b0546 0x15b608a811700ce 0x25622dcc49f128d 0x14ec52445f5893e) (w 0x150452446478a62 0x2a421846e98a8e 0x21046a240a9808a 0x126c4a344318fba)) (q (w 0x24e408489290c8e 0x4aa084c07b0dd2 0x1ac455382b702be 0x234524823f0f0e) (w 0x1e444c80950126 0x62c084807700f6 0x132095c109034e 0x9ec05480b5083a))))) (q (q (q (q (w 0xd3411f81110502 0xc92054c8991816 0x302c1a680a9046e 0x4b40c240a99132) (w 0x1ec0d380a91492 0x2a603c812b0212 0x2a43c381290309 0x2a60848077034e)) (q (w 0xc34065815d0981 0x8fc3c3845f0622 0x24c04681811492 0x42409580a9012a) (w 0x226403c807b00ee 0x24e5d98ad080ef 0x2a64a188711265 0x3052084c53f0781))) (q (q (w 0x14c43a241118d3a 0x363c6708cb88257 0x317c13b412d829e 0xd24136862903da) (w 0x34ac1d5879e82bb 0x60602c814e82bf 0x335a0d3cdbb022a 0x137455942378a7e)) (q (w 0x53a13bcef504db 0x13bc138427b81b6 0x2ca4700814e84e3 0x11745c142819a5a) (w 0x7c0a782b51a56 0x10c215bce010786 0x10c1e4430d800e 0x22bc10843118096)))) (q (q (q (w 0xc9624e89348423 0x12744214349928a 0x12743fc43c3908a 0x12744954431995e) (w 0x3a9c51e445f9276 0x133c26b88428983 0x1ac66bf893a8c8f 0x24e2374ca81126d)) (q (w 0xe5430c45038a06 0x15fc33a82170b42 0xc045e042178baa 0x85e0f28216872b) (w 0x1c96476849b11d5 0x228a389c7131331 0x15fc38983d9071e 0x18642028bce8e27))) (q (q (w 0x1c9438989f3042e 0x1e7433a86f9041e 0x23bc2ea857f072a 0x12943fb85a0842f) (w 0x12960d984f301d6 0x297c68386150409 0x17542bf8ac10476 0x59a102c79d0de6)) (q (w 0x1014580855505b2 0x6f430c83d507b2 0x8141168e1913e6 0x1bcc34681b3094a) (w 0x15fc33a82170aae 0xe545e0879d0baa 0x59c15d8aca82cf 0x2c541b341679782))))))))) (q (q (q (q (q (q (q (q (w 0xe544a68166840b 0x118c4a68c0082cf 0x266210bc167072a 0xe3c0e283c71e7a) (w 0x23bc2ea89df0afe 0x23ac3ce81670dea 0xb341b74167842e 0x8ee2ea8cfe842f)) (q (w 0x59a166c61913e5 0x1bd438e41678476 0xb6632a86b88477 0xfba1cac17312a1) (w 0x29340a743c78a5e 0x129617e893687df 0x27ac6988add0b79 0x17741d583011e6e))) (q (q (w 0x23b230ac03911de 0xe447786150936 0x1c4e3398f368c2b 0x2db447546158c2a) (w 0x185601c85dd0c2a 0x26cc60d868b10bd 0xeac4768c750fea 0x1cbc32f84d511fa)) (q (w 0x23ec1808f3716da 0x59c47885dd1e02 0x53a01cc6150072 0x15ea30acd8f01c6) (w 0xe4459468b8892 0x1c9633c8ba08e3b 0x2e82397c0eb1b01 0x64c41c474585f2)))) (q (q (q (w 0xcc45da869d198e 0x7c17384991196 0x2ef442d86d917e6 0xbe401c8007172e) (w 0x126633186610e3a 0x26cc60d8a5510b5 0x34d236ccc750fea 0x22ec36c88cb0de6)) (q (w 0x17fc01c81b70932 0x81224cc71d05f2 0x1bcc465869d1cca 0x198c17c85ff1a6a) (w 0x1d1424c8cd10e8a 0x1c7224cc71d0072 0x126445f463b8c76 0xafa24cc03902ce))) (q (q (w 0x11245f142d985b2 0x126478081728db3 0x1c7617c871c8933 0x1b7c2ed83ab09a9) (w 0x34c432f85bd0d2e 0x16f62ed8ba10756 0x16f23a2c6ef1919 0x59e0b3871d1d5a)) (q (w 0x22e22dec49b1251 0x22ec31d871d8936 0x2bca0b3c1670072 0x18ee2ff87b7132a) (w 0x59c24c80391179 0x1a40d58ee68073 0x9433c825682cf 0x13dc273800884af))))) (q (q (q (q (w 0x1e1e5578c068933 0x25ca3c9c4590fa9 0x2f0432f84d50b7e 0x118c1808f3700da) (w 0x341c1e744d58bba 0x2e343f482850086 0xa162bf803905ae 0x30f226ac4d51195)) (q (w 0xe0449a45bf89f2 0xdfa26ac8cb09aa 0x1e7e08a8dd700a2 0x85610a80951af1) (w 0x19dc17f878b08f5 0x1edc4ca8c868f17 0x19dc6b847cd8bfe 0x206613283f08ff3))) (q (q (w 0x1fd40f589b30919 0x123634e8c071586 0x33414b83091041 0x1ad437c884d1756) (w 0x24a401c833d0da6 0x17741808b6d1782 0xc262ee83010d2e 0x1c2a40ec5dd16b9)) (q (w 0x347c4b781070036 0xb7c15582bd057e 0x4c43b38b2115fe 0x632083c2a305ae) (w 0xac08c42ab8192 0x1bcc49382bb00da 0x13545b68bc1103a 0xae2ee83010612)))) (q (q (q (w 0xae0158e570049 0xac1c087131265 0xcec0c789be8057 0x34744348b77020a) (w 0x17fc3aa88471e1a 0x9443e89470546 0x24dc1808e571782 0x135216fc02b0072)) (q (w 0x36dc379865f091a 0xe415185dd0d2e 0xe063798b5c8613 0x135419e84691099) (w 0xc045ae83090de6 0xe416f802b0bba 0xcf442642df804a 0xb7e72b82de8613))) (q (q (w 0xb7e16f87130729 0x2f0434382211271 0xac24d83010072 0xec558402b85be) (w 0x20043b38e150443 0xcf45638037180e 0xb7411082da85bf 0xda40cd82218546)) (q (w 0x334a16dc7770ece 0x3cda246cb0503d6 0x249a015c02b06f2 0xce43154379894a) (w 0xcf426a44a5867a 0x18b46c945dd8072 0x18b629e885a8c57 0x216c0d686b317c5)))))) (q (q (q (q (q (w 0xf1c315833b0c5a 0xf1e19880390de6 0x22f2315c6731be5 0xf1e01585dd078e) (w 0x22f22eece0f0049 0x2b24012462d8056 0x20765bd80248e27 0x20ee01c82d71795)) (q (w 0x3c00985f90979 0x210627a84f10012 0x1a742ff8b63198d 0x9445f884d019a) (w 0xe5401c8bc10e4a 0xac1e3862d1e02 0x1a340d987f68e4b 0x15fc2ea879d0b42))) (q (q (w 0x17f426188bf0cea 0x1a7435c86bb18ea 0x8ba3fbc39505fe 0x385458282bd1caa) (w 0x1fd43b38b211366 0x213406687f71002 0x1c9417f80250546 0xb5c09885ab0d3a)) (q (w 0x18b478083950072 0x22e2117c02b078e 0x1e0c59284991a7e 0x248439185970aee) (w 0xafc45d80cd0a6a 0xa440c78b2107e2 0x814663880119a2 0xa8c16b81311772)))) (q (q (q (w 0xec74142058bfe 0xb7415e82bf0522 0x2c841b38ec115fe 0xb5c09887770ece) (w 0x14bc36c44998546 0x6dc2bb857b1442 0x6cc3aa88388db3 0x130c68a8b071172)) (q (w 0x1a8424c88010d7a 0x230c45f85ff040a 0x94151879d0b56 0x135401c86f31592) (w 0xf1c7808395045e 0x222102c62d0056 0x15fc33a85db16f6 0x8be107838f0113))) (q (q (w 0xb5c49f865f0d21 0xbca1e3c5db0072 0xe9c5ed42f388ae 0x24bc2c4863a8933) (w 0x2c322c4c9950bfe 0x126c102462d8356 0x197e1298ee08c77 0x1a45bd80b7053a)) (q (w 0xac33a857f0baa 0x1a460d582050b7a 0xe441bd80df0229 0x6ac2ed8f5100d2) (w 0x18b4348837b800e 0x2dec0de835c8723 0xd762ea857f0cea 0x47c0a4462d8056))))) (q (q (q (q (w 0x302c3b781830e5a 0x2d4146825106de 0x1bc0d5808d00a2 0x5241bd85bc8293) (w 0x68426b8b3909aa 0xe4431680771092 0x81435a80070072 0x5265e18bf080ef)) (q (w 0x1b7c36e86e10555 0xe416b8def0df2 0x8146b5857f0aae 0x17545bd86751be6) (w 0x150c370818c8307 0x2dfc48584d50266 0x1d446b189b30716 0x7340f282bd04b2))) (q (q (w 0x16a40c183a706fa 0x94151814919ce 0xe416b8df316f6 0x19d435a80070056) (w 0x8146b585d50afe 0xdc61c983708307 0x60c0018ce7074e 0xe416b857f0baa)) (q (w 0xac45f41838056 0x1de03b818306f7 0x1b7437080470555 0x1be45c687e90dbe) (w 0x37cc5bd838f0772 0x17546b584210112 0x1dc1bd86750afe 0x155c015803905ae)))) (q (q (q (w 0x303203bc6b5040a 0xebc5c68ce90362 0x60e2ea857f1786 0xaae3b38bc510b5) (w 0x7345b3833b10b5 0x200435e85fd0b42 0x2c42618c090556 0x319c1dc83bd1e3a)) (q (w 0x197c0c187e9029e 0x2241c58393059a 0x83c36f86dd0546 0x2dec37c85ed004a) (w 0xb5c6f98ba106ba 0x1ad42ab802b0072 0x35ac2ea857f0cea 0x1adc2ee4089840a))) (q (q (w 0x21ac19d819b020a 0x81401c80770112 0x22ea03bc02b1176 0x6ac08b40898056) (w 0x83e26789ac8307 0x1c72155c0eb1071 0x8140158ba10cee 0x18ec04442cd8112)) (q (w 0x13ac24c8be286bb 0x3d3450d881709fa 0xe460c781a10346 0x344c35e866b13a5) (w 0x85c3b7861b132a 0x81414b843b06de 0x379440b43bd8cee 0xac3438391077a))))))) (q (q (q (q (q (q (w 0x176c33b8007040a 0x2c8426b8c9e8723 0x33407582bf1072 0x34541c886f8877b) (w 0xef435a82050aae 0xac2ff835d1172 0xe41518077040a 0x1de16682ff004a)) (q (w 0x66c166c105137d 0xd76151885b0676 0x81404480770bba 0x385a03bc0390056) (w 0x313437c408985fe 0x24fc1d583c70cd6 0x155c015803905ae 0x1de03b86b5040a))) (q (q (w 0x1de03b802b10b5 0xb5c09881270d79 0x1dbc4ca8a610546 0x135c382439186d2) (w 0x6c05c81010722 0xa8c19d8b1116ce 0x9405cc6b70336 0x1dc0cd80390676)) (q (w 0x18aa03bce0f040a 0x1dc1c8c95b15aa 0xe416b894d0da6 0x8bc05443bd8056) (w 0x175403b802b13be 0x1b4c03b83bd0722 0x29d435f84bc845f 0xe440e286f88723)))) (q (q (q (w 0x25343ce8285084e 0xe416b857f1ad6 0x1dc10285570056 0x176c5bd88bf0bb6) (w 0x228a117c02b045e 0x19d41ec838f0d7e 0xa1450880a8850b 0x8bc2bf85d516f6)) (q (w 0x25341bd802b00ee 0xac01c82d706f6 0xa163778288845f 0x3582044c0890049) (w 0xe24687800f0842 0x3ac17986150cd6 0x81427f86ab1eb2 0x21621bdc6770bb6))) (q (q (w 0xec4d9870b186e 0x7440e780cf0eda 0x2ccc1b48aad137e 0x20e404dc1a10136) (w 0xb5c09888c306f6 0x135419e802b040a 0xe41518d150dde 0x8bc2ed8b7b004a)) (q (w 0x1bbc26a82050a2e 0x391445d42059a2a 0xac464802b040a 0x20ec054420580ee) (w 0x1de10280770056 0xb5c1028bcb1421 0xae03b802b0072 0x3dca01cce3519d9))))) (q (q (q (q (w 0x1de222843f12ae 0x8161d78bc30799 0x3212117c0091e91 0x3de40980f7170e) (w 0x2d405782510105 0xdee0078a7c84a3 0xe4627b861709ce 0x1a2a1bdc01306f5)) (q (w 0x165c1bd43bd836a 0xf1e0da83bd174a 0x8ba24cc28d1701 0x12cc1bd422f801e) (w 0x1bbc33985530d96 0x14041bd44bd8d4e 0x13ec1bd44d589da 0x98c039454389d2))) (q (q (w 0x1ce2d581eb03e6 0x154e34e8e6b1c29 0xdea2cbc33b0d6d 0x15dc51085a98a5e) (w 0x3c5c1c843bd877a 0xe022dec6f3160e 0x19ac4fa43818bce 0x1374475838f0a16)) (q (w 0x1ae435d85fd0986 0x1a745688807132a 0x6ec479883d11fa 0x23c22eac02b0cea) (w 0x2f7463b45db98ea 0x1a742ed82f716ae 0x137449a45db8bce 0xbdc2ff8b570d7a)))) (q (q (q (w 0x179c2ed88fd12ba 0x33241c183c48bb7 0x25745c485ff0ace 0x179c015896711fa) (w 0x109415b83b6878b 0x198c03683cf142e 0x2e2471585670ad6 0xf1475888f305ee)) (q (w 0x1fd43fd89b30f72 0x5cc2ea85e70bb6 0xf1601583810a1a 0x3ac42edc9b518e9) (w 0x212c42488550bbb 0xe0401585d5078a 0x24aa1e2c1730a1a 0xcf442589b71c52))) (q (q (w 0x5cc012802b041a 0x17561e2850d1cf6 0x1dbc298897d10ed 0x1094497837b0c2b) (w 0xf441e783830712 0x185c2b389d68c2f 0xa8c3aa893500da 0x17342ff8e7b004a)) (q (w 0x159e01589670bce 0xa5c0ce88151269 0x112c55288310eca 0xdec4c486148c2f) (w 0xe3c1c58425126a 0x1b430b83d1079e 0x159c4ae8e7b004a 0x179c1c085d510aa)))))) (q (q (q (q (q (w 0xafa1e2c3c502e6 0xa8c26c8c070286 0x1b41808e8a8287 0x1af21e2c3c509b3) (w 0x265449782bf08da 0x1a641e2446d94c2 0x1df41218ec4878b 0x72c65b8d7b0c92)) (q (w 0x103c4d987b90fae 0x27143fa87fb0ffa 0x187410e857d0c62 0x103e34e85cd0bfe) (w 0xf3421983831319 0x2bec1ce806d1a76 0x159e2be85ff0b9a 0x159a2eac6f516b9))) (q (q (w 0x3a2c42445678c3a 0x21ac24989391372 0x24a47158efb0cc2 0x1b418085e711e2) (w 0x5cc2f385671a9e 0x39ec01245678602 0xf142b3820d0c2b 0xa5c57043c582e6)) (q (w 0x6b4414886d0acf 0x1ddc77e818f036e 0x212c26e8c071002 0x5cc1e2892b09b2) (w 0x179c0158e290baa 0x12c2b88d3a878b 0x9c1128aa11752 0x179c015846302f6)))) (q (q (q (w 0x13664f5806d0602 0x2ebc7668d4f12b9 0x32ea2eac52702e6 0x257430bc57d0b9a) (w 0x13741c185d50376 0x20c442a887707a2 0x6dc0d981ad0ae2 0xac4b385e7031e)) (q (w 0x149c0b989eb00da 0x3bf426c89350602 0x2a0ddc381078a 0x31b4236400b8dea) (w 0x2c421c0c5ff132a 0x295a1e2c2a3067a 0x34ca236c37b12ae 0x2dac4e287f5086e))) (q (q (w 0x15f430e85ff0b9a 0x12fc3b444d98d3a 0x398426c84d30ab2 0x1a742e6857d1d62) (w 0x2ec225fc61d0bfe 0x136614a8603039e 0x1f5c2a88c1f0ed1 0x1d443ab8a8f1366)) (q (w 0x149e2e6857d0c3a 0x1d243b3880d038d 0x1be22a8c00d0442 0x1b4c0dd89eb1a0a) (w 0x15c622d84948ab3 0x175645e8ddd1195 0x20e45e28a7b0b79 0xa8c1c087550ebe))))) (q (q (q (q (w 0x1bcc6e488bf0bfe 0x6cc2de462b917a 0x2c1c78b8b248c5b 0xd9442d463b8de6) (w 0x18ec0db81ad19a2 0x18b441c862b1172 0x2be45f14365917a 0x22e429a8109137a)) (q (w 0x20e41b287551176 0x22fc2ff82a30c5a 0xd9645e86f31b92 0x2efa130c33304c1) (w 0x1f545bd88ad0006 0xe3c2f0802b1a4a 0x380c0c6462b9ca6 0x1dbc25984b7117a))) (q (q (w 0x216c530800f164a 0xafc1fc841d0092 0x20e41e883cd1866 0x3ac02c82a31496) (w 0x3345238a2501e2 0x79c1c788b30c56 0x120445c887b0bc2 0x197e2258ae48c5b)) (q (w 0xb9c1748353040d 0x2f8a103c783056a 0x15ec2bb84450a5a 0xb423d43538766) (w 0xb635484e90cfa 0x386a1d9c3d909c1 0x198432e8c550a6a 0x1a2e2e68c6e89c3)))) (q (q (q (w 0x12fe25f89b50c61 0x18e21d9c4e90765 0x11dc52383f9075a 0x11de1c48455194e) (w 0x18e633386ad194d 0x22e4348c0eb1571 0x277405a46998942 0x1afe65c8b448d5b)) (q (w 0x9236ec54b1dd9 0x152c67846df9872 0x10fc3b28be28dc3 0x1c164638d45088a) (w 0x13bc3c180e503c9 0x167c45180210c26 0xe3c6f7857f07a2 0x351465e87050d02))) (q (q (w 0x38720f2c8c70b96 0xbbc2c6459f874a 0x127445d42ef8c06 0x1e0a385c8b90c07) (w 0x4ba079c0f31682 0xac463412f893a 0xe3c52547259182 0x1a042bf8b8e8eaf)) (q (w 0x1da62fe85ff117e 0x35923cec5891b79 0x282c01247e9873a 0x1fbc18c87e28fef) (w 0x2fc3444319867a 0x20ee65e86889027 0x231a426cc3b1071 0x2a0c41c48579076)))))))) (q (q (q (q (q (q (w 0x6cc1818e0090b3 0x22f441c8d5f05ae 0x1a7434384a104ee 0x834460485d8576) (w 0x217642e88c70056 0x21f641c81931099 0x21fe06683c51449 0x22e443f81930555)) (q (w 0x3a442e802490ff 0x380242ec87f10fa 0xa8c588887d831e 0x3a46af80250606) (w 0x21fe19d80cd05ae 0x24840768a0f0f05 0x262445e88bb004a 0x25f43b784a1093a))) (q (q (w 0x232c463887f1072 0x64659487f90ba 0x2aa423786bd0496 0x27c44ca80fb1a1a) (w 0x1dbc58f89910e5a 0x195432986a10eda 0x22f401988931bfe 0x3b433c83630f06)) (q (w 0x22d401289db01ba 0xcec46580cd1186 0x21fc01588c10d0e 0x20e426e885d0326) (w 0x33441c819306e6 0x2b6445e424b8676 0x22ec530876f141e 0x9415189e7057e)))) (q (q (q (w 0x33412580e91abe 0x92e42e833b1196 0x28946198eb51175 0x22e442e88cb019a) (w 0x298471246a18496 0x66c1b4876f144a 0xcec12586a1117a 0x378c5f1424b819a)) (q (w 0x37d4396c2370d43 0x92c40f88bb08aa 0x2dc242ec0250d0a 0x231c4ed862d01ee) (w 0x130c6dc88bb093e 0x217415086550d76 0x26cc4c988cb1322 0x2176012868508c6))) (q (q (w 0x276c6a7820f117d 0x217445c84a1118e 0x21fe5308e25132a 0x32f2442c6f31591) (w 0x2214463891f19be 0x298471280250a6a 0xa02449c3690ede 0x14342bb86f705fe)) (q (w 0x21344c284c30366 0x1ad444988cb1672 0x3894012876d1366 0xbfe1b4876f14c2) (w 0x1b0c46388851195 0x1db417f88bb093a 0x1dbc5308e25004a 0x1e0a17fc33b06d2))))) (q (q (q (q (w 0x2d1403b80bf0292 0x231c48f85cb029a 0x282c072866b110a 0x232c32a86bb0986) (w 0x92c43d86c3103e 0x1dbc4ca876d1322 0x2136515833b06d2 0x2c9459c8c551195)) (q (w 0x22ec22a8db90986 0x9417f88b9109a 0xda43b78a611c4a 0x1dbc43f88bd0676) (w 0xbfe19d83690eda 0x3a3c24b804b19e5 0x17341c0484d8926 0x68c1b788bf0ede))) (q (q (w 0xfec40b8cd10e0e 0x386c34783d119b6 0x276c459820d1196 0xac460868705f2) (w 0x1d5243fc38d07aa 0x17fc01288390546 0x22cc45f80ed01ce 0x21fc4268d4f0232)) (q (w 0xac24b83ad0f06 0x21ec3ea866b0cce 0xda243fc49308ba 0x22cc19d820f0ede) (w 0x22fc464887b134a 0x22ca449c19b1a9e 0xbfc1b482bf168e 0x2004235876f1642)))) (q (q (q (w 0x9435e8cbb0702 0x294442d819b1126 0x17fc2e6857d1196 0x22d46a788bf097e) (w 0x120401588c11186 0x2e217fc8c9099e 0x294442d819b0676 0x276c459820d1196)) (q (w 0x1a1c46482ff05f2 0x276a17fc02b1182 0x92c19d81190172 0x19442d88b30336) (w 0x22fc25f88cb0a92 0x123c3ea8a5d0bc2 0x133c43f82ff08ba 0x21ec46188b51172))) (q (q (w 0xac46086871192 0x3ac23b40b98902 0x11546fa83d90aae 0x334205cc0b90cee) (w 0x22cc4be885b0306 0x2df40d082e706de 0x355c23c84fd1072 0x2d2c1ba8b2d16f6)) (q (w 0x9433b868713b6 0x14341ac43d99446 0x60c31b88170d5e 0x2dfc42e88cb10b6) (w 0x2f7c19682e71166 0x130c27e883916fa 0x2cb45bd8d5708f2 0x276c5a588ab06ea)))))) (q (q (q (q (q (w 0x22ec1ea802b0d0e 0x2e451180250cee 0x26543b689b31192 0xf643ba87af0ede) (w 0xf667ad8bd886eb 0xedc02480b119a1 0x11643ea83f90792 0xac43d8df508f2)) (q (w 0xa341c4867707aa 0x2c842ff8c9e88ef 0x291c019848f854e 0x2aa4133806f08ee) (w 0x1dbc38a836906de 0x230c45a871116a6 0x135c231862d117e 0x1be45d86911072))) (q (q (w 0xdbc2e585890edd 0x101c1fc847707a2 0x37d423c84590faa 0xe2445f806f019a) (w 0x19dc231887b0c5a 0x38c3cf406f9176 0x205c07584fd1bea 0x63c0d081a31072)) (q (w 0x21ec33b837500de 0x22ea037c0b91192 0x3a401240e38936 0x22ec037871c81d3) (w 0x99c247406f8172 0x1c443b7836906de 0x20e445f84d70342 0x291c075862d0066)))) (q (q (q (w 0x22d424d88b9144a 0x2e606688c91186 0x1504465803710b5 0x124c6f18be30a7e) (w 0x99e45c8a2508aa 0xdd662289bb17c5 0x1be443d879b05fd 0xbe45878f0f1dc6)) (q (w 0xdd442d824b1166 0x22ec13385570056 0x2e6464806f0172 0xdd442d88930df1) (w 0x99e564806f0aae 0x99a203cb2f0049 0xdc343802513b6 0x1bc45c837510b6))) (q (q (w 0x221c2a2849684cf 0xbfa23bc87b17c6 0x232c037847708b6 0x2f8a133c8b904ce) (w 0x115439642ff846e 0x2f8a23bc26700de 0x103c45f448f8a8e 0x130c23b88cb1cf2)) (q (w 0x230c24082670386 0x2e401588c11192 0x11f43c983c88387 0x92133c67710f6) (w 0x185c46042b18562 0x22fc13383830056 0x130c05c88c90f7a 0x12cc5f1841f084a))))) (w 0x26780de 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,51509329287318229683920250671667920900),(2,1013422626704695429),(3,163),(4,119860593524869),(5,1139547610023706843),(6,14647097636781151133702),(7,119860593524871),(8,1153045213960839328),(9,119860593524883),(10,702641815212294172),(15,12349341829),(17,7674732831760427630725),(18,1474612),(19,139649050722388),(21,2040039),(22,626464763342024317485643481222),(23,108202919607636519910367311),(27,69825498357791),(28,1044958823239434373),(30,886458763716739102561779728391),(45,139104664338552),(47,959381083127947397),(50,77078208447364101062328482),(53,1711436586065436741),(55,1135044009053716577),(56,47189744013587044282319945255830585361),(57,5152306513329557192609755868487686),(58,262466260059102798556430442500),(59,8302016733900568805522),(63,8707854109071897763973),(67,1121522214585303173),(68,136899936362548),(69,9408852910117939150934),(73,115465624213968196417077318),(75,139102516093015),(77,172881056715544448323342363025822066294813),(80,1139537164662710374),(84,138552828133500),(92,1135044006570532961),(93,1657381843852976176),(94,2150170652589545835751205056823317),(95,1035953269896061033),(96,614086269753972466630901538936),(97,896314743211597958),(98,13208422760010325221414),(99,100067639189659),(100,619043772456578838026641637531),(108,3099300731501915922460),(112,968373436358566035),(113,117659019255893),(114,120960574726291),(116,10537312308),(121,4462657532085815413825202021343366),(122,1139536064345972893),(123,9003002016998620569733),(126,9445872504003733717197),(127,14647106643980540108804),(129,4685936921015491215398),(131,130870131137938629398536230),(132,1153061707776221399),(133,3099179117818564100100),(135,67),(136,572025879401316414),(144,21475074065),(145,15101288663),(146,6789217066326187851933),(147,762608847153344681284072521734),(149,9224385467181551575197),(150,64987622063105061868945542),(151,92367299223639),(152,1491011),(154,4685936921015491158054),(155,1013431975707672733),(157,945894395664112087016959434846),(158,125909182636167),(160,8707894651364685815941),(161,940927521831035338323241902109),(164,1044962122311270535),(166,125908847075476),(167,9798992004),(168,60150848751903525773131908),(174,1052364497245899770231578312751),(175,1040449725382819972),(179,136901479882897),(185,138555177050236),(186,32038674285319895036256262),(189,136904768659639),(190,16912916604),(192,9799016580),(193,101165741277329),(200,119697677108564913964826656),(204,711654512695975969),(207,5172588922931881048809895034667170),(211,87971467526290),(215,1013430876867125393),(221,16711950505),(222,16913375373),(223,125359158239381),(224,9408979025202096079020),(225,1135044009724805217),(226,1139538264443338957),(227,1720444884026351671),(228,572013784034836511),(229,886463599641382996314285588558),(233,1315079681447600132),(234,1315106069726666756),(242,76171477234209223366197353),(243,16711983287),(244,1441221706256932893),(248,1008926177124515936),(249,32040297616812779986280454),(252,99515802632276),(256,85771571437601),(258,1044962122311172231),(259,69520023853911404117540996),(260,968383332164542609),(261,76168082578385516613787679),(262,572025879065452597),(263,1878069770869022805),(264,572025880273846376),(266,2810193377895357153737913691397613306426523784),(267,495455338007756832),(268,999920074226901139),(270,197370861035621),(272,767548819398283230912360726549),(277,1769972931565568044),(279,981900731069595794),(281,1144037465621373086),(282,9408852904619977990301),(283,17114554583),(284,13208337187768711503919),(285,1139547610023682263),(286,14295695493),(287,102266259734690),(288,1013430876330262687),(292,911216960888168195677751754797),(293,756686659403571231),(295,105016045478050),(296,515044717463179285298995593348),(299,136904768413748),(304,1751958533391704108),(307,76171514118694572597248097),(308,4612149944717901332500),(310,1391681012522197021),(312,123709353992340),(313,7748456757111532191891),(314,14899929235),(315,4612235504314862706717),(316,1035927981732978822),(317,86321663099012),(318,515045321926098099812703469702),(319,13208337187768711438383),(320,12349513888),(321,113260906021007),(322,77078356174464369454448802),(323,7707625165531022586390526279647270),(324,77380661434358720095813794),(334,62870489056614781230874760),(335,76473007717344430653874309),(339,762603104460553606615871422470),(341,117109263867932),(343,127557308579909),(344,12013690932),(347,118209849516192),(348,76775977050998992453042334),(352,11363649242107862032389),(353,130302598029444),(354,134154714497157),(355,206716307038309),(356,139104932896993),(357,846777897163456660),(358,3210012722242284421151),(362,104465954169013),(364,14020912673431214268436),(365,1072085393645487793555049455637),(367,2576175533993429202830646627966997),(369,140204713124069),(375,111234309981779505667915821),(377,1098998719897116820),(382,16979255381),(383,1148536116305559720),(387,15975429841075831193626),(388,572025875844210708),(390,125356607479913),(391,544992733207715857),(392,114362363994247),(393,860288146155643045),(396,1697926885889466390),(397,123709488251087),(398,1139514621251829917),(399,176480005750876),(402,1144030862041358423),(403,1153045214430683343),(404,2515281263158786803703400460992540),(405,138551150149788),(407,21104030009140724628202379155176013868),(410,1783483730783207455),(418,572025879065829424),(420,1144031967324389497),(422,860288145685758111),(423,1148522920622260386),(425,9445746396616157626528),(428,12986944728738600034321),(429,105015575683230),(430,6198817630839686750261),(431,139650796011678),(432,7748648029806600979641384609161260),(433,1148554810553540792),(434,5172631012590173374340527265603637),(440,8449572670442267271301),(441,279253417023766548),(442,118211191570591),(444,1139533865390080096),(445,14631420108),(446,896305396087570564),(447,950348591616016516),(448,15385147564608570695733),(450,136903426236500),(456,123709890871453),(458,138555176222816),(459,14094456478986815594527),(460,139650191917119),(461,1026937276964839556),(465,1468220762757849094),(472,122060220784775),(473,9445872510600736366805),(474,1013428127752880263),(475,1035945575865442438),(477,125906229469331),(478,77380661308244732228640913),(480,1153061707776245979),(481,963886878959804444),(482,571987392802848788),(483,9445746396616157536401),(485,4612240021110173220910),(489,15053020595190753755202),(491,923326993851793540),(492,65892951179603394893594769),(493,932334193106534532),(495,9335115478367811158180),(496,123709957972125),(497,9445746396066267529375),(498,207266465685559),(500,37783433336941040001228877),(501,572017632325533727),(503,855785096552169604),(504,8782535928677774487155115309834286),(507,8302034749398522765457),(510,73752924623204366440267917),(511,1139547610023633044),(513,1391682112235446334),(515,136901949841460),(516,207266465685566),(517,40546241087151246336802813209816236200),(519,38388006936221095813677142),(521,1657384043480211504),(523,8265082694661584437404),(525,1153045214564942029),(529,8486204891529061244949),(532,918838238302544004),(536,8043744303019680432249),(540,8560329699923728597126),(553,9298113844446847803421),(559,1035945576267456614),(560,571987392802979860),(566,8560302679977849061511),(569,131407076188334),(572,120960574849172),(575,1130537661654278292),(580,9482639878714182238344),(582,6288121451133903653367543031586869),(583,8228229759804418359455),(588,6530426655509198405654),(593,6530719425773290381341),(594,274854729019061315146927759404),(598,120960574365829),(600,124826092304153396034289690),(604,9371954913972309246110),(605,77077323035183104834928797),(606,9408979025201760682172),(608,63140865368411048762361011645593272364),(612,3984965138266666172447),(618,139103053660317),(620,495452590638014509),(621,633902377621468687661844906140),(624,9445881518349881188567),(641,1139536064412590180),(643,572023680109109265),(645,125908847075538),(654,106389051208812818512216095),(656,2576128491667288936085707345477676),(659,6267579036338679351573276772548670),(673,139103053717710),(678,116010759135380),(679,1144037465621446814),(680,95042731471617848091569129998354697651034540340322310),(681,4686036005152478371862),(684,16711491711),(691,1441221701894660113),(692,945894393560854487196821340198),(694,9150404814658904162449),(696,14698602694),(704,15436906723),(708,15385543905566645878885),(711,208915598639149),(712,626467786025548770678129852580),(714,1148538314254704797),(715,247727118711250966),(716,14429511775),(718,1616862093402497118),(719,118211393126535),(721,1062977070777794724),(724,1148541615004565708),(729,7181353014),(730,124807321944247),(731,886432171444276624983973494887),(732,1026943868463775831),(733,69219268278169972659003554),(734,1148554809277939869),(735,9445872500154033217681),(736,9371990951566763475142),(746,9187577554571059249248),(749,210565000568933),(750,572025879065829470),(757,12752183477),(758,9482761497894420988060),(760,16711622708),(762,1117018058625130583),(763,945856316234855744563084771390),(764,118207298977924),(765,38387859353261305942695989),(769,117659019452501),(774,307042076661112988414421516332),(778,16711491636),(779,563006585048891460),(780,138554371571884),(784,139654017433743),(789,75264081843683854621360276),(790,1121522212571635796),(791,1396163717401862163),(792,1711437685778587740),(794,1144045712361316558),(796,631425591623544188307430932628),(797,9408960997608440266912),(798,76775054691298201841582238),(800,9335088447423123341340),(802,123709353599112),(803,954848891298914397),(813,1878068121400131634),(815,1441275589843812381),(818,626467786025566774630070681732),(837,1603350193733673028),(838,9482761497894420971616),(840,14295867549),(844,923330293124767841),(845,140754199478324),(848,981902930361286824),(850,1720444882952609823),(853,139102516822173),(854,42374213537564627495379690592186540168),(856,1139537163924217958),(857,1153045214564819104),(859,279253417023766550),(863,117111814070405),(865,1860056470931300383),(870,76473708774693921722433724),(872,9445881514500583710918),(874,7748194942240954539450896461873196),(876,9445881507354093355153),(878,1148540514217558175),(879,9002857885867223064628),(880,9408771827179080376465),(882,140754200207412),(883,1153061709319626942),(884,1139533865389334624),(885,1148557008704381135),(895,1751936540138848260),(896,9408979024647776305248),(897,1769950938648330244),(898,9150598487588111450217),(899,9187541525778134745284),(900,1751958533056086060),(901,117661972627577),(902,1842008532686258180),(903,9372044968920882782356),(904,1878069770264682516),(905,17181909044),(906,3514653),(907,1445714860993806384),(908,3137845),(910,116559507628119),(911,116010960257179),(912,3481873),(913,999917325514866823),(914,11275272294),(915,12282405030),(916,103915929854108),(917,1031427681043259561),(919,123709353820317),(920,139104663568468),(921,3547421),(922,8486529217774857560160),(923,3547423),(925,3252517),(926,119687567288493311217205314),(928,15237573608719084118071),(929,9408979025202230313134),(930,9408979025201223622815),(931,123705862897680),(932,1783483730447679532),(933,1819512527466643500),(934,1842030525603495980),(935,14942340130748496445506),(937,1720444884831887391),(938,4612172453919945277469),(939,8560320695476474511528),(941,716158662347989127),(942,136901949841555),(944,4685936913316292501535),(946,125909182669013),(947,3547447),(948,1040448623186255981),(949,1720444882952634415),(952,101167352160422),(955,3547457),(956,3252569),(958,3318087),(959,1139528917520195732),(960,134702456709255),(961,92368775725188),(962,14610298737421724516418),(963,169883070341212),(964,1013423726283423879),(965,9187469457735514620052),(967,1135030266232430748),(968,9003038029852519579796),(970,3514709),(971,4686017987458655567934),(972,9408956494009484279928),(974,7858979576872717582437),(976,963863238788849750),(977,4259929638372505564529667108889528488354496556),(978,7305658338148032249991),(979,4686035992507624710161),(983,3514721),(984,1008886589873487968),(986,9408956492908697215096),(987,3416421),(988,3449189),(989,3481957),(991,1008928926104912016),(992,572025879065829414),(994,3449191),(995,3481959),(997,1657384043480358929),(998,15385147564608570753092),(999,1067480668995952776),(1002,116009349562505),(1003,3481969),(1004,140204712927451),(1006,126459139006569),(1007,9408979014756534509774),(1008,66527433195552),(1011,3121529),(1012,14430150727),(1016,4686017987454964072479),(1017,9335065928322052685958),(1019,120960574963764),(1020,1121517267924459716),(1025,4685936921015491280927),(1026,1117012568181407864),(1029,1121517267790217412),(1031,9482775008697330098359),(1033,1693479919030698105),(1034,4612068853535994019869),(1036,71946534327728328598774704618162495527),(1038,16712007732),(1039,1396163716932059167),(1045,673467491848248150193405566990),(1050,25502392427),(1051,76171329691790631067238596),(1053,206723622436985),(1055,968375087236456583),(1056,1139534415615705294),(1062,8486502191233519509672),(1063,88517128732700),(1067,206724830904488),(1068,6198808636835712393247),(1072,1657394489109315631),(1073,711649014467035166),(1080,138546787311701),(1084,1612358492500041798),(1086,12349136929),(1088,175925014814737),(1089,4686035992508094652447),(1090,140204444491957),(1091,981902929958592674),(1092,9445881522747256512685),(1093,9335178530961013309619),(1095,9408979013657022865618),(1099,1139534415213011092),(1101,13577375661930608123949),(1102,421967749342211455522458759613479662010372),(1103,68725651120160),(1104,73752998423679914550263954),(1105,76171329691790631067287748),(1106,136348636741648),(1108,115463853326531619520241686),(1110,8560325195776425787526),(1115,77380587633871626778149068),(1122,1139514621721690274),(1127,15237978948629942820926),(1128,633901773675243375689527959700),(1135,633902378470018916152197423266),(1139,13221953669),(1140,9445872501804441968788),(1147,9408668240540568223906),(1151,1040453574143000708),(1152,108210667240147478122979360),(1153,139654017433777),(1154,15237582619218283118654),(1156,4686036000206823546911),(1158,8560325195772399239237),(1159,77682671433750203447304360),(1160,11437553330685045284895),(1161,65893984233300869403254917),(1162,544992733207896084),(1163,572025880273813596),(1165,1116972980930379896),(1167,66527433310240),(1168,140202833797267),(1169,572023680109117471),(1175,15385147566807795408964),(1195,123709689569415),(1200,4464580486931893624861),(1205,77078245444448234050519202),(1207,1819512527802261548),(1213,175925551693855),(1214,175925551685661),(1215,136905573720233),(1216,1035927977974374454),(1217,123159665344633),(1218,1720444885033271358),(1219,14093884498192558907423),(1220,1878069769794920477),(1223,544992733677461521),(1224,3383607),(1226,3416445),(1227,14056855885013754445856),(1229,175928370511889),(1230,1720444884832018494),(1231,1153061708313116883),(1232,9445872506202152952006),(1233,7563885733583007129735),(1235,1117015867253227606),(1236,9445872513348978516116),(1237,1396149973036736534),(1239,1148557009912430812),(1240,1098979476430561428),(1241,3383679),(1242,3137917),(1244,4686035992510107738141),(1245,14430101663),(1246,15101255887),(1248,118211795656837),(1249,9150598490336890331256),(1251,134702322122872),(1252,123707407458440),(1253,13208364209916567396422),(1255,1135043460572610647),(1256,1026906485068472348),(1258,9408979025203170083004),(1259,140754200363221),(1260,13909313462569875660832),(1261,12416122932),(1263,140204713124072),(1264,130857387729111),(1265,13577348634285194215472),(1266,968365188880334983),(1268,1148519072331514015),(1270,1153022671891398710),(1271,1148519072331612319),(1274,9003074083391570215081),(1275,127008962699430),(1276,125906363785349),(1277,15348127970173423058976),(1278,314473646274736963220564008998),(1279,15503909074),(1280,140754468937912),(1282,77078245408419437501218975),(1283,14899929223),(1284,140202162249863),(1285,120960574963893),(1286,1720444884831944759),(1287,140202833797255),(1288,139102583947432),(1289,9408979022453115945148),(1291,896317493198864519),(1292,2629943),(1295,999886538988011662),(1299,1724939137671037008),(1301,123709756711093),(1302,140202162569375),(1303,819737051435286580),(1304,123709353992373),(1305,1116974629257904180),(1306,13208765033582005379170),(1307,1143996227424780340),(1309,13577375661930272391216),(1310,262470492037476332793191841836),(1311,959370087072440467),(1312,968383332164452484),(1313,1148538315798208669),(1314,1121523864993988743),(1315,117109263868038),(1319,9445872513899069612189),(1320,140202162667679),(1321,117660160016436),(1324,92369781506076),(1326,127557107761288),(1328,3416373),(1329,8302025738897511932049),(1330,101716167950390),(1331,136901614174262),(1332,115460348701911729182859374),(1333,14430126215),(1334,117111746961555),(1335,544994935452770372),(1336,4686035992507624718367),(1337,238718271262851104),(1339,886430054901723530367471509602),(1340,76473782561664169179316385),(1341,88521222914078),(1343,3449209),(1344,1139533859148005463),(1345,544992733207715869),(1346,544992733677486097),(1348,16040779983),(1349,123705595429000),(1350,123709488152735),(1351,3383655),(1352,1144051210926227582),(1354,116010826260646),(1355,9335052421375286984858),(1356,1148557008301629628),(1357,1153061707440586911),(1358,123157718433888),(1359,4686036001307274756144),(1361,1139532216055480488),(1364,85838345315523856779345932),(1365,12349366326),(1366,571987392601571360),(1367,3121461),(1370,208915598712924),(1371,1711437685778554909),(1372,117111746961556),(1373,2150170653798176453410861072367660),(1374,176475173437460),(1375,10738630801),(1378,1139547059529613432),(1379,4686035998005652791334),(1382,12349145109),(1383,123709689569486),(1384,1720444884832018526),(1385,175926021455889),(1387,572025878327058461),(1389,886453928013460644046087569414),(1391,1044961021591658632),(1393,1441221706256875551),(1394,175933135912989),(1395,175930383532063),(1397,7342632904285299687573),(1399,210565000568924),(1400,169328482099236),(1402,1139531116677685405),(1403,954862087519248519),(1405,572025879065829446),(1406,7859209291242790887558),(1407,1396149973036736550),(1409,959380530956247174),(1410,1396185707164639270),(1412,4686017987458655625286),(1413,1026920778988101686),(1416,279252317310812180),(1417,8302025743298779676831),(1419,208915598884909),(1420,572025879065452592),(1422,9002857885867559002276),(1423,247725469376684054),(1424,3547445),(1426,1013431426489106600),(1429,123709756727494),(1433,4685896367175616430100),(1436,572025878327255072),(1439,14430126175),(1441,136904567095465),(1442,14765695109),(1443,101167351193651),(1444,1144031964371361887),(1445,117111747141780),(1446,959367336615452819),(1448,169333045501972),(1449,1927609366165757972),(1450,936835043887792261),(1451,136904768659640),(1452,139102651064477),(1453,138555176722556),(1455,2150128559605231334346751075393563),(1456,4686035998008136097847),(1457,12349243425),(1458,1396146124611698719),(1459,279252317310844960),(1460,139102516387987),(1463,14899929301),(1465,1715941285405974590),(1466,5111711970865893116038532394287244),(1468,122060220711091),(1472,2287643989510319243286),(1474,14295408774),(1477,1044962122512515238),(1480,196271215050844),(1481,196271215165548),(1482,14430027923),(1484,1121522215256899720),(1485,117112082825397),(1486,1878069770264682532),(1487,314470321470415540720478142508),(1489,4949363559935925648437974187941980),(1491,105011481477152),(1492,101166278246535),(1499,1153060607928934560),(1500,208915598884965),(1506,1396163716932083743),(1508,1148554806459515039),(1510,118211795779765),(1514,140202833797318),(1515,1040432681274720391),(1518,1711436586065502237),(1520,1711436585125978141),(1521,119860593524904),(1522,77380661434325732129390767),(1523,12282405039),(1524,1445725306757038142),(1525,4685968442362444513312),(1526,4685936917165052788753),(1527,13208364209916567396390),(1529,140202833797330),(1530,4685936913315822567455),(1532,14020966716627682312237),(1533,13577375661930608123952),(1534,1148555358832025663),(1535,187470893678624),(1536,1139528367697477686),(1537,1144031963700273247),(1538,1139528917520236703),(1539,208915733127260),(1541,1148522919883980959),(1544,1153045214429700129),(1545,614087777406189935886229307409),(1547,123709487997087),(1548,1720444885033402430),(1549,1720444885033213983),(1550,9261364533069014925476),(1551,13577299091390624178253),(1553,1144039658134380649),(1554,1026920778719633462),(1555,1135032458745421929),(1556,1026937271394050132),(1558,1387155418031472669),(1559,1044958821762605192),(1560,1044962121102794887),(1567,139104932921527),(1568,15053020599039849799746),(1569,4686036011203483729982),(1570,14698602655),(1571,16846086342),(1572,175930383720496),(1573,130307430523052),(1575,936862535100989575),(1576,4686035992506550968337),(1577,1148557009912447198),(1578,140202162667727),(1579,139102516822221),(1580,13577299091390355341329),(1581,9150553446643297149048),(1582,1657381842846081063),(1584,111234310058350045316292653),(1585,13208337187768913027151),(1586,8191286701821508419719),(1588,122060220457095),(1589,140202162692255),(1592,123709958094993),(1593,25503432811),(1594,208915733127269),(1596,8486529181490973843486),(1597,118211393142943),(1598,208915598639163),(1599,1720444884831576111),(1600,62871706577752443885592712),(1601,1139527816062607517),(1604,563006585048571940),(1607,13134568226422474448964),(1608,210015244501051),(1609,9003051565391419875492),(1610,6491133674458315069748234611212294),(1611,8228216230858358964254),(1612,9150598491986426708088),(1613,175925820129311),(1614,127008694296791),(1617,68916594074382001775976583),(1618,1720444884026376251),(1619,623995532539951397781544075412),(1621,15200612569876795883537),(1622,9298194966416557285481),(1624,29058646048),(1626,9335169515514481582200),(1627,1720444885033345086),(1629,4612154448320549060676),(1630,126455112474729),(1631,108207052178212438181470246),(1632,1044962121573073032),(1633,4612172457767900258321),(1634,564564738657305821257787383944),(1635,563017030878871584),(1637,8228216247351033626654),(1638,8560320689428623818916),(1640,11275468849),(1642,9297978721614351212598),(1647,15503966423),(1648,118211594543263),(1650,8560316187477793636484),(1653,1148545463832297679),(1654,127557309087877),(1655,8560316187478465282246),(1658,1139534415615606868),(1659,9445881522747927675086),(1660,140754200207543),(1661,1116979029250982008),(1664,1720444885033402462),(1665,4612172441275695628310),(1668,1787957642321502212),(1669,9335097462319027495081),(1670,1396172513025081391),(1672,140202431144134),(1675,9445872500154704396447),(1678,1008892638194090080),(1679,1387164214124494893),(1680,139104932864184),(1681,101165808386193),(1683,92368775749764),(1684,101166345355316),(1685,15503909011),(1687,828754701621395602),(1691,14021128846213060010052),(1692,1035914783834841118),(1694,9003051565393433100421),(1696,828762948696703111),(1697,14430150791),(1698,125355600846953),(1699,4686035998008270110749),(1700,968382783885336742),(1702,140200551833772),(1703,16711983288),(1704,101165741252743),(1705,1720444883556876350),(1706,1720444883556900895),(1708,8486529194685113376822),(1709,604183654732200676539210301572),(1711,92369514045574),(1714,14430150854),(1715,76776087821558519619510432),(1716,959366237707739270),(1718,8265136760400524206236),(1719,1098999269653364805),(1725,1603340847884836900),(1726,1067480668794552456),(1729,1747451633954234372),(1730,38388007008278688777617437),(1731,8302034753244129132560),(1732,114362498449541),(1733,139102516387973),(1735,120960574529669),(1738,4686035991409052614685),(1739,125908847091925),(1741,1013431976714281105),(1743,25233924199),(1745,140203236532439),(1747,1148557009174143191),(1748,21476401200),(1749,1116992775226917012),(1750,981897982155915292),(1751,999918978473754786),(1753,15385147558008279416877),(1754,8302034746649542385821),(1756,120960709206197),(1757,10738704517),(1758,27918278760),(1759,125908377288852),(1760,70126147096801536703266948),(1764,17181909221),(1766,1720444884832075831),(1767,16712106153),(1768,1148557009039925461),(1770,87970863521925),(1772,1044962121035686024),(1774,1148554810553598177),(1775,140752589545631),(1777,14430126287),(1778,10671521937),(1779,226502952501268),(1781,572024229194088480),(1784,1148557009912316094),(1786,1098995421161300116),(1788,16040902799),(1789,12349243525),(1791,175928370511901),(1792,12349341831),(1795,123705862881296),(1800,7637744768021773295752),(1801,1396185707164614678),(1802,1396185707164639254),(1805,9445881521098660233422),(1807,837766848812695697),(1809,139104932921569),(1810,169328482099220),(1811,136903493353641),(1814,169334790332466),(1815,671102871911456821),(1817,139102651064525),(1820,1044962120297414791),(1822,9335169517714511872120),(1823,10738630791),(1826,15503909077),(1828,9335169515514951745656),(1830,66527433064465),(1831,1139531666433941652),(1833,15369674899),(1836,140204713124024),(1839,106389493953196283132256288),(1841,15906668685),(1843,4686017987454964064285),(1844,127557309087889),(1846,544992733677477917),(1847,25234841721),(1850,175926021447709),(1851,123707407343752),(1856,117110337593480),(1859,139104932864183),(1860,7342533810797430243462),(1863,999917327125766310),(1867,123707407458452),(1868,11807303344999421444116),(1869,623991905946860888497117528197),(1870,97314900082720),(1871,210015244632123),(1872,10738532373),(1873,5903570659663812157493),(1875,208915598770235),(1876,38387859353256356462649382),(1879,88518807060528),(1880,1720444885033345118),(1881,15101001873),(1885,33551491928950896100589612),(1886,4686036011203080994878),(1887,571987392802955284),(1888,21475344429),(1889,1720444883556876319),(1893,77380661434346622783168670),(1894,4612140932571448213521),(1895,1076464776895717551),(1897,136349240860792),(1898,1139532215585407133),(1899,1026943868463816800),(1901,8560316187473632854087),(1902,15237582619218283315238),(1903,572008833413857312),(1905,140754200461495),(1906,9445881522747927412910),(1908,136901479891092),(1911,307042076661112990063823175724),(1913,860291444757594268),(1914,1387155418165714973),(1915,73753035317191153525366917),(1916,9003056068993060438149),(1919,1139547610023633080),(1921,828748653032251528),(1922,123156577312853),(1923,8781695141208057848015),(1925,1026943867390058592),(1927,136905574121655),(1929,136904835399780),(1938,122406174444905658178387972),(1939,8523413689380193239175),(1940,1008923424519667808),(1944,1076480171736342663),(1945,169334790348853),(1954,127557309071495),(1958,9003002016997144002708),(1959,1139527814586032285),(1960,127557309071505),(1961,123156577591383),(1962,1819630178432114720),(1964,120960574849181),(1965,119860794556561),(1967,792313664997628419433094897696),(1968,117110337675400),(1970,125908377272489),(1972,1031448573777354916),(1973,9003056068993060839629)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2710907 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x63c23bc9db022d 0x166c6ad44bf8d0e 0x282c23c866f0d2a 0x1a1c4ed878b01ee) (w 0x350207bc0250cee 0x152c465454785f2 0x151c459820d06ba 0xac4608b450f06)) (q (w 0x19dc23d84590cde 0x3dc23d845717c6 0x1bc464867704ce 0x1c740e188bb0172) (w 0x1d7a133c1c31176 0x22cc1c1881f0f9a 0xa8433782ad1736 0x22fc5ab85cb1746))) (q (q (w 0x276c07b84c30c5a 0x19e401588c10d0e 0x152e24d88b9004a 0x19bc2cdc33105cd) (w 0xe0c3b7847d06d2 0x22cc65d858905f2 0x22fc1ae857d0b9a 0x22e433b819b0c5a)) (q (w 0x230442d854b0936 0x363c3c1435d8056 0x19bc22c88b30a8e 0x135c23d883901b2) (w 0x22e433b835d0986 0x216c0cd854b0936 0x1ff414a84c086bb 0x1f0c3dd836f1202)))) (q (q (q (w 0x17fc2c48c8f0ede 0x2f8c45f840d0b9a 0x11e41798383071e 0x230403788c3116a) (w 0x131c26180b90056 0x19dc26b883909a6 0x130646484cf1172 0x852263cb750159)) (q (w 0x3cc5f184ad0052 0x1d6c23c82f30f06 0x12fc40b82bb0432 0x19dc260818f0346) (w 0x133c26b88b91072 0x99c1ae806f0986 0x232405c81c31176 0x12b401484c6842b))) (q (q (w 0x11e407982bb0f06 0x1d6c0c784bf0432 0x70c45d826706ba 0x205c0d088391192) (w 0x287a014c0b90346 0x3d6c5aa40f382aa 0x3cc0b081290f06 0x20e43ad83dd00f2)) (q (w 0xd7404a80290342 0x63c05c88c904ce 0x70c45d81a3102e 0xa460586e08053) (w 0x85443d8b611196 0x70c45d835d1166 0x63c05c8ee91192 0x22ec38e81a3102e))))) (q (q (q (q (w 0x1c7445d40298386 0x1e433b82f280f3 0x20e4014807997c6 0x70c05c806f0342) (w 0x38e0e180e28053 0xa34668845907b1 0x1dbc1c1836f08fa 0x15f42e685891976)) (q (w 0xac460862d117e 0x22e433b83dd1176 0xd74037807901c6 0x232405c81c31176) (w 0x2ada037c029042a 0x232c5a48eb1136a 0x17fc31688be80f3 0x26544c486bd01c7))) (q (q (w 0x1a431c86ac81e7 0x22e421986770356 0x1584198828d19a2 0x1eac1b4836f0936) (w 0xd742ab80f30ede 0x85401480791176 0x1bc41c80b904ce 0x232401588c10386)) (q (w 0x19dc31c8a0481e7 0x230441c80790aae 0x6ac1b483310056 0xdbc66888bb06ba) (w 0x99c014806f0ede 0x1e646480b90386 0x18140ea873b0e79 0x2e7435e80d30bfe)))) (q (q (q (w 0x22e403c89950e22 0x22d444f80f30936 0x1bc41c88bb1186 0x23240e182150052) (w 0x33440718cc28053 0x276c24d8183102e 0x20e401488bb0d0e 0x22ec1ae821500de)) (q (w 0xa646480b90386 0xbaa037c2f91099 0x6b417c875d1a5e 0x2e632e8c1c80f3) (w 0x38e1508e2d1695 0x3ce3128c7f0c99 0x5564b680971259 0x53c1bd807700fd))) (q (q (w 0x283c5f982370722 0x9203fc007137a 0xb44012416183ae 0x75e16a80248307) (w 0x9210ac2cf0049 0xb4c01240f181e2 0xb2e165802484cf 0x9207cc2bb01f1)) (q (w 0x3b401240dd81ba 0xb3e33f802481db 0x92168c6850049 0xbec01242d38d06) (w 0x76e0ed802485ab 0x92178c2f10049 0x77401242ad855a 0x78e0f1802483bb)))))) (q (q (q (q (q (w 0xcaa17dc2bb0605 0xc8c01243038576 0xc8619080248647 0x92195c9c70049) (w 0xaec063435d963a 0xf665cd8024818f 0x92256cbcd0049 0x1c3c01244bf918a)) (q (w 0x131e46f80248983 0x92070c0e10049 0x293c01244d39ad2 0xae615c80248a8f) (w 0x920fcc1f90049 0xaec6e0454b8f22 0x18de4e080248c5b 0x9231ccdb90049))) (q (q (w 0x2bf401243bb8776 0x19fe15d8af68cf3 0x92341cbe70049 0xaec394468593f2) (w 0x1abe39380248d5b 0x92370c72b0049 0x320c0124125824a 0x199615d86648e1f)) (q (w 0x3bca26dc2bb09b5 0x504012471d8576 0x17ae2f580248283 0x36aa07ac0f50049) (w 0x39401247278576 0x1ca651f802481cb 0xff2395c9b10049 0xa7c01243fd8576)))) (q (q (q (w 0x102e15d840a853f 0x92396ca2b0049 0x5f4012475b8ee2 0x32615d80c882fb) (w 0x923aecaeb0049 0x153401242818502 0x15b615d856c8a9b 0x1d5a3b8ca310049)) (q (w 0x221401242bb8576 0x24c4015892a804b 0x165e08285968eaf 0x19943c5c57f1a79) (w 0x1996649857f0bae 0x13ae27584fd06f5 0x13f604b82fd10c9 0x177430e84851395))) (q (q (w 0x219417e8866890b 0x1d5c17e893a8f23 0x1e6e09088268f27 0xf023cfc43f159d) (w 0x14d42bc879f193a 0x1ef628b8edc8f77 0x57e1d58d8902bd 0x62418581530659)) (q (w 0x96c60586ed1bf2 0x2e42d3866d04ce 0x78c3c58031037a 0x2ada05cc39305a6) (w 0x31520a9c4d7132e 0x265416c418988aa 0x161c5b341bd94c2 0x1a7419e82a3198e))))) (q (q (q (q (w 0x37c00383d684b7 0xb661388d43168a 0xeb44de8b2b001d 0x11541da814e8617) (w 0x4a196cb4505b2 0xb6418d832d0246 0x1c443f2401388aa 0xc6c1bd42d98d12)) (q (w 0x4c27784e308aa 0x139427a88868027 0xcb617e88708637 0x124a1dac63513c1) (w 0xd2c08147c38a9a 0xf0c42841038a3e 0x39c06d83d68f9b 0x217633989d487af))) (q (q (w 0x21c64a081bb1175 0xbac1988b730d71 0x1a7410e8bef03d6 0x32da43fc5ff0c3a) (w 0x1f1c06245db8bb6 0x2c1430e876313fa 0x130c6084763867a 0xb7c3c382be8f8f)) (q (w 0x250216fc4cf0546 0x389c49246158c2a 0x3c0a3c3c9410602 0x2c84411806d1c5a) (w 0x1f4c42288010f96 0x17341c087550d7a 0xc04015893b0bfe 0x21c449b84cf1282)))) (q (q (q (w 0x2bc41308d82910b 0x35e06b8b2105b6 0xc044428b431271 0x25043c386150546) (w 0x39642ac894484c3 0x9844a189410602 0x133c1c1861684c3 0x1e044928943115a)) (q (w 0x389c036893900b6 0x24ec0f385e71b9e 0xc0443889370056 0x16e4a0826111da) (w 0x54a130cc9b1d75 0x16c45d4153832a 0x1566362861880b7 0x394c6df87d50231))) (q (q (w 0x85230ac0f11122 0x3a408e46c58562 0x16c4e489828f03 0x18561dd87a10c2a) (w 0x64c08980e91089 0x174449d4787831e 0x16c16987e11142 0x1854433878703ba)) (q (w 0x23b2438c3bb0f42 0x247c198833b03ae 0x21c414682290b96 0x1e840ee805b0f0e) (w 0x75e30a88670776 0xeee1ea844304a1 0x36fa0ebc1d71175 0xbec08c461581d6))))))) (q (q (q (q (q (q (w 0x169c12f80308f0f 0x25ac3c3403183c2 0x232c48b812e83c3 0x231c261825f9176) (w 0xc40f0814d0b96 0x2c0c1be86810cd6 0x178421383a9084a 0x3d941c783c907a2)) (q (w 0x199c22a8e530faa 0x156413341e1800e 0xc40f081e30282 0xea4581837d029a) (w 0x19ac337868107aa 0x394c00387d50792 0x3d4c45d4031871e 0x1dc40f0c8c70283))) (q (q (w 0x115c11785e11eca 0xe3c1e884550062 0x78e72980070faa 0x1dbc5ce89cf1285) (w 0xbec176833106d2 0x4642d3818f039a 0x13ec2778405022a 0x178433784c308e2)) (q (w 0x175c22a83b70622 0x1f541c783c907a2 0x8bc34081e3000e 0x19ac72984570062) (w 0x6f44a842679eca 0x247c34481990fca 0x155437b86b3118e 0xcc41a6834f053a)))) (q (q (q (w 0xedc50b82ed021a 0x24544594199819a 0x183c0668199118e 0x102c7ac85fd0c26) (w 0x78c1fe8267029a 0xc411783b70622 0xf242e585e10bae 0xe3c3408f6507a2)) (q (w 0x115422b866b0cde 0xc672980070faa 0x231a0ccc3f90a11 0x66415d81e38bc2) (w 0x394c22b803100ee 0xfec30c4267800e 0x1a047b489f503b2 0xa76018866b071e))) (q (q (w 0x99c075862b118d 0x99e14e8455000e 0x502004c41d0011 0x1c018807708aa) (w 0x5061338e5308ae 0x8ba133c4d70e21 0x27d41e683fb083a 0x19ac1c786810bca)) (q (w 0x394c00387d508ae 0x714004429d8062 0x2633583cd0c5a 0x231c15dc0971175) (w 0x50400485e108aa 0x1c01887d5071e 0x2614e8e5308ae 0x24078862b03c1))))) (q (q (q (q (w 0x11540188077053a 0x26729800708ae 0xfe422682bb0f1d 0x211413389428063) (w 0x1de2a18f53126e 0x1f9401883c90752 0x313c1bd40318d12 0xe3c3b284ef12ae)) (q (w 0x394c0a780590a16 0x5063408009058a 0x1dc0f0c441189d 0x33401886890fca) (w 0x175c71c403180b2 0x150c259819880ef 0xeb42cf84970792 0x32f4018429d80b2))) (q (q (w 0x2ac1134031853a 0x76404142bb8236 0xc5c70f8223015a 0xaec086818506be) (w 0x19b437e83030782 0x228c25984b7096a 0x6640258049089a 0x3d941e6878f07f2)) (q (w 0xc42f285bb1a16 0x36fc1ec80070d0e 0x50414e805900ee 0x1a041628e53029e) (w 0xe3c00486150a16 0xf0410689768063 0x1bf4532896312ea 0x113425982bb1b9e)))) (q (q (q (w 0x1e3c1fc81990096 0x17946858f65079a 0xa7402c807707b2 0xb14729814f0282) (w 0x2430a850b0d02 0x54a041c031071e 0x25d443989771806 0x37241e0894f10a2)) (q (w 0x65428c89fa82a7 0x21444ba887304ce 0x6140a985ed129e 0x65602d80cd021a) (w 0x353c6a886fd02a5 0xdec25984b7032a 0x10740248543089a 0x1dc2618dbf07b2))) (q (q (w 0x53c0a0829d00b2 0x185434082c51ca6 0xfe42198031071e 0xf3203bc0090a16) (w 0xc402c807703c6 0x1a041628e53029e 0x1de041838f0012 0x20c03b81e307a1)) (q (w 0x394c0a780590062 0x2434082c5071e 0xc63b7897c8013 0x8ba03bc4f10dd1) (w 0x782041c45908ae 0x127c463405580aa 0x54e45d88bd0052 0x6846f8833106d1)))))) (q (q (q (q (q (w 0xda20cac097118e 0x6560d081950732 0x6840b38cd106dd 0x6660ca8097118e) (w 0x7866f883311ce9 0x6840f08ae71195 0x78642d8097118e 0x9420f1c009017d)) (q (w 0x3ac07780510122 0xf5443d8b03036e 0xe9c2f440518886 0x8c004805f1ea2) (w 0x6dc22186870776 0xc544b5402380d2 0x32c09c825f0462 0x21ec1ed8459056a))) (q (q (w 0x216c42c88b307ba 0x2442ba84c31baa 0x8c216842f012a 0x6dc02884430026) (w 0x14e41cb885a8047 0x8c27983f714c6 0x1a243f189b3036e 0x110c00988bb025e)) (q (w 0x1ddc09088388047 0x8c40b86890fde 0x216c0d48d668047 0x146369869d0ea6) (w 0x14e40d9879f0ae9 0x8c27980511196 0x1a1c34487e31366 0x4c45d812f012e)))) (q (q (q (w 0xe3c7a2402387ba 0x1a1c0f28d450e0a 0x172c00988bb012e 0x3342011c02300a3) (w 0x2c942b587e10db2 0x17e0c780510046 0x6cc6388ae51071 0xe0c69b88be812b)) (q (w 0x32e5928479029a 0x1ddc592805f0129 0x8c02886890fde 0xc4407182ec80bf) (w 0xe244598a4701e2 0x14bc42d837b0496 0x15ec2ba86e30a7a 0x1fbc5908b2500be))) (q (q (w 0x1f943db89950196 0x4bc01180510d12 0x230202fc0131176 0x15cc3b4850d1d62) (w 0x17c46586f70422 0x26cc59280970d0e 0x8c02886890fc6 0x17e00988bb025e)) (q (w 0x32c02f865f0555 0x1edc3f787770046 0x14434487e5132a 0x8e00988bb025e) (w 0x17fc0ea40519ea6 0x1ddc6ff83350e76 0x8c45e88c30fde 0x25600488be80bf))))) (q (q (q (q (w 0x34c02f86890b0e 0x135c1338b9d1b66 0x78a02fc023117a 0x17c3f286891c8a) (w 0x1aec32a8c6b10b6 0x8c45e84d70d7a 0x17e46580511176 0x22f462a869905fd)) (q (w 0x14445d84550046 0x17e465805f1072 0x1a92065c541091d 0x32c5b740e38a3e) (w 0x20e434c803710b6 0x8c45e805f156e 0x1a8202fc0511176 0x11540788df505e6))) (q (q (w 0x17c16880511176 0x329c2598492825f 0x3c431c86b5025e 0x1154011805f05a2) (w 0x1a2202fc0511176 0x1fec53f80091a8a 0x26ec551405f80be 0x14445d805f1192)) (q (w 0x1fc43d78e5e825f 0x2fc1c18a6f0fda 0x391425688c11026 0x4bc42d80370a3e) (w 0x6844658009117e 0x13fc55188390312 0x22ec01188bd0986 0x4be02f88c900a2)))) (q (q (q (w 0x8c45e80370c71 0x8e02888bb025e 0xeb4443853f0059 0x4e662b887b1aca) (w 0x22ec22a805f1192 0x8c465414d80a2 0x281c5234023829a 0x393c011885b0196)) (q (w 0x17c4648c57025e 0x8e02888bb08aa 0x32c1bd802d0921 0x21ec62b8ce114d6) (w 0xdc269405188aa 0x32e22a813880bf 0x17c4018dbf117d 0x1fa406588cb0a3e))) (q (q (w 0xac4608013117a 0x216c01188c708aa 0x154551405f80a2 0x22fc6688d97071e) (w 0x1fa430e880307d6 0x4c06588bd1196 0x14442d802b1182 0x231c02f84930a1a)) (q (w 0x22f2028c4550046 0x231c02881c30026 0x3c423b40518046 0x5ec0d688b3041a) (w 0x8c463802b1182 0x32e07880f680bf 0x1b4c1cc85db1e25 0x8c463802b1182)))))))) (q (q (q (q (q (q (q (w 0x1b5c198807881ef 0xac460861d0d3a 0x17c07b8023118e 0x265463a8f1280f3) (w 0x231c02f8079100e 0x6b42bc405f8046 0x232c0d6863a80f3 0x17e01188c700be)) (q (w 0x2c07bc79f0ae5 0x17c0b986f509e2 0x232a005c023118e 0x33e446486f318a2) (w 0x205c2cb88b31d0e 0x22ec0c781b70196 0x216c01188c700a2 0x1ddc573405f8016))) (q (q (w 0x22ec097cc1b101a 0x361a09cc8c900a2 0x1bcc4658139032e 0x231c02f85770dea) (w 0x17e005885b0046 0x9417c85971165 0x19dc1b180511176 0x4bc4658023118e)) (q (w 0x23240c980511176 0x17c27884f31072 0x1602005c00b10b6 0x291c338847d0b26) (w 0x614632871f018e 0x2a8c21786a70056 0x19dc377887b0512 0x276c17c89df18a6)))) (q (q (q (w 0xa46f883511cb2 0x8c463800b117a 0x205c6688c5880bf 0x1dcc3eb805f0356) (w 0x22cc2cb8dff10b6 0x277c2e582f913b6 0x4fc02888bb1cb2 0x186c6f883310342)) (q (w 0x2c45e802918a6 0x78202fc023118e 0x231c014876d0332 0x22f402888bb0046) (w 0x26cc09d40c78016 0xbe42e580c7151e 0xac46086771e1e 0x1445a48023118e))) (q (q (w 0x2c45e805f1196 0x20343bb8194818f 0x22ec01588c11aa6 0x1445a488cb0052) (w 0x31c1cc800b117a 0x17e01188c700be 0x1d84063cf4f10b5 0x32c4d486ef1196)) (q (w 0xac460887b01d6 0x17c41c88b309fe 0x22ec00588bd0052 0x32e01188c700a2) (w 0x232c07a8037018d 0x17c41c84ff050a 0x19dc00588bd0052 0x31e01188c710f6))))) (q (q (q (q (w 0xe3c12b862d1015 0x32c6c580c70bc2 0xa402f883909fe 0x8c463800b117a) (w 0x1e7c086857a8017 0x1bd427883ff0766 0x8c46386771dfe 0x37fc41c405f8012)) (q (w 0x354c4068f4f0eee 0x21ec369833d0a9e 0x1434028802b1182 0x22cc01188c70016) (w 0x1b92063c05f117a 0x231c06388cb0dde 0x165c42d40cb8046 0x13ec41c86dd0342))) (q (q (w 0x2c02888bb09fe 0x1ab438e874281eb 0x217444489a901d6 0x232c37780cb01ea) (w 0x22cc02f88bd018e 0x17e01188c70056 0x7ac1b787bd0ed9 0x5fc0d582eb19a2)) (q (w 0x1bbc70088cb0a9e 0x68467c82f9148e 0x2c02888bb1072 0x230400488bf0b9a) (w 0x17c01188c70056 0x231a063c0eb0aae 0x81a065c02319f2 0xbe408c823d00b2)))) (q (q (q (w 0x31c06586ef0a9e 0x17c00580510056 0x31e2ab8023118e 0x17c0638e871179) (w 0x385202fc023118e 0x201c3b3865b0906 0xe6434e8985101a 0x143402888bb1196)) (q (w 0xac460857d0016 0x17c4648023118e 0xd92028c8b30546 0x22cc0288ddd0b96) (w 0x19dc0158cf90dca 0x17c01488bd1192 0x372445f8023118e 0x232a028c023118e))) (q (q (w 0x22f402886f30bba 0x2324005850d0052 0x231c01588c100be 0x3342005c0950046) (w 0x2c644ed80e91a46 0x6cc011c8b3041a 0x133c45e868703ce 0x265460384dd1072)) (q (w 0x2c45c8eb1100e 0x17e074811680a3 0x29fc6cf8051118d 0xab2028ceb11012) (w 0xfc17681750492 0x19541988399067a 0x1b6c04981eb04d6 0x3b743eb8c9115a2)))))) (q (q (q (q (q (w 0x1fac5908a8f1366 0x17446cf87ef0fc6 0x24e30e86d31186 0x2b443288a8f14ed) (w 0x187436d83990662 0x3ba204ac8bb0da6 0x30b415f80cd14b2 0xe6420380950ea2)) (q (w 0x2b4436d86550662 0x231c30e86d31d86 0x2c45c832d0126 0x24c0f388c6818f) (w 0x3d601f81748197 0x17c41e38ef51071 0x2c45c8d210dea 0x22406b8e24821b))) (q (q (w 0x43445e8dff1072 0xd9c1b48cd1031e 0x22ec46485831186 0x2c8400588b9065a) (w 0x22cc1cc87771d82 0x1b4c063880d0196 0x2260288093118e 0x8242b88f5b1cd1)) (q (w 0x266c77a88171072 0x354c40687771642 0xbe440e88b30732 0x172c6a78e23117a) (w 0x22ec04988c70112 0x21ec028832d1192 0x146369800b1172 0x22600584a11171)))) (q (q (q (w 0x151429f860f17c5 0xa41428a11135e 0x21ec04488c70cea 0x31e02888cb0016) (w 0x19ec37885350511 0x32e005887b1422 0x2f8a06bc5350835 0x16ac06b8109064e)) (q (w 0x43629a8c7081af 0x4e641c8121102e 0x1ddc09c853507c1 0x231c65e86890fde) (w 0x31c45e80d70de6 0x5362d580511196 0x216c254819704c1 0x181445a83750f3e))) (q (q (w 0x10cc4f1864f0c0e 0x4342ba881719a2 0x1f5c09c814d0366 0x1a243f787eb0eee) (w 0x35c37988c7197a 0x14d406588c90b56 0x31c45e80511196 0x35e3798dc88197)) (q (w 0x32c45d849d118e 0x14446580c7117a 0x1daa028c00b1172 0x90c57840c78682) (w 0x436546885a8197 0x22e40158603118d 0xe43c1414d8016 0xe609e8d2b193a))))) (q (q (q (q (w 0x2c45c84a1117a 0xeac2eb802b118e 0xeac2eb803882f7 0x84666844c8073) (w 0x33b41e68f5b0842 0x3cc40a441958726 0x2e540ca8783040a 0xeac4f085d70afe)) (q (w 0x5ec0a641958072 0xe62028c0511182 0x666198814d8b6e 0x18740798c5d0189) (w 0x1f5c3f189b3151e 0x14340a640f38fd6 0xcc434487e3151e 0x148c29583d2829b))) (q (q (w 0x18740a68cb68387 0x1a243f189b30da6 0x5360bd88c100a2 0x8ac328877b0395) (w 0x3120e5cca50dae 0x72a062cc7f04ca 0x120428688c30332 0x1f8c4d98a8f0da6)) (q (w 0x33420ccc61d0d12 0x146c05d88bd035e 0x1a243f587d70332 0x3abc58940bb90b6) (w 0x278c21984a1117a 0x1f5c30e885b048a 0x2c45c86890fd6 0x1a243f587d71136)))) (q (q (q (w 0x12bc1a086d68333 0x10445fd83ed0c1a 0x66405d80f3018a 0x26cc54788b50c3a) (w 0x1a243f587d70fc6 0x5ec46080510b06 0x3bbc43040bb829a 0xd0c76081cb01e6)) (q (w 0x26cc54787ef0eee 0x18743f587d70fc6 0x53405d85230a56 0x160c45a88c30d12) (w 0x5ec460848100a2 0x124a05dc17b197a 0x316028850d0cd6 0x1642079cb3f00a1))) (q (q (w 0x19d404388370042 0x35f20a6c3930bc2 0x5342d288870042 0x16641bf83930e0e) (w 0x314079845d08b6 0x2ec46386750bc2 0x2ee028850d10f6 0xa142f080290ba9)) (q (w 0x232c028850d10f6 0xf447b58886818b 0x19842d28021079a 0x3ce1c9845b0cd6) (w 0x68c4f18bfd06d9 0x1e7c40b8cd1117a 0xa7a0a6c4331eb6 0x120ccc60f0816))))))) (q (q (q (q (q (q (w 0x66437e81391b6a 0x19ac1d288871c36 0x1fac3eb814d0726 0x172c34487ef0eee) (w 0x314463887b01e6 0x232c333845b0cc2 0x14340bd88c10176 0x1f5c0a68d8900a2)) (q (w 0x1a243f787eb0eee 0x21ec1c980f30b96 0x199c46580510a1a 0x198406288c708b6) (w 0x2ee0bd88c10176 0x117405d8a0706fd 0x124c028850d10f6 0x1c2c05dc0510a1a))) (q (q (w 0x35c45e40c58016 0x284406288c70052 0x8a06bc00b0176 0x22e419681a903ce) (w 0xa445e802b1182 0x2c50880c5118e 0x35c465852910b6 0x8e02880bb1176)) (q (w 0x1ddc0d6865f0ae9 0x20e426e86bb1002 0x14a434e885b0046 0xa445e80d71196) (w 0x284419680c5118e 0x14428680bb1176 0xcb2011c00b1172 0x3541e240519372)))) (q (q (q (w 0x2bfc01d89aa8177 0x26604c804c818b 0x79c06bc4a1118d 0x1e0a079c00b1172) (w 0x36ec07480e11c7e 0x3b544644139834a 0x8c4dd813905be 0x3cc459849b1176)) (q (w 0x1e0a09cc00b1172 0x24c463414d972a 0x6544608063010e 0x107c5cc82fa810f) (w 0x1641d8811902f7 0x5ec1d8414d829a 0x5646af8e0100b2 0x20720a6c023029a))) (q (q (w 0x21c0a641598bc2 0x13b428084d5110e 0x1284463802902b2 0x22ec09c885b0a3e) (w 0x22e443d80f30936 0x22ca043c0230016 0x22e40f381590176 0x20e40d080d70016)) (q (w 0x21e00588b9010e 0x22446382e30051 0x2b42043c0871196 0x230401184c315de) (w 0x17842ea869d0056 0x21c24e88c70cea 0x2ee00588b9065a 0x22cc10689db1a51))))) (q (q (q (q (w 0x14a442d81ad03ce 0xac460832d0176 0x231c33a85e10baa 0x22f400588b9093a) (w 0x139c5f140bb810e 0x21c45e802309ee 0xb243468dc881e7 0x4e604388bd1a9e)) (q (w 0x130c60387e710ad 0x2ec45d80390046 0x216a0a6c087117a 0x18c07688590172) (w 0x232c4908783197a 0x21ec45982fb029a 0x2ec45d813d0072 0x158c4648139118e))) (q (q (w 0x8c04388bd0ade 0x3be43f28e6e80c7 0x1984335837f1312 0x18c249827505e2) (w 0x8c43d85630ade 0x2c45c8839027a 0x2ec45d8139118e 0x18e4648087117a)) (q (w 0xbc44c487e51075 0x231c00588b91072 0x22f446480390272 0x2e605d88bb010e) (w 0x6b442d8cbd10b1 0xe40a688cb0f76 0x2ec45d8087117a 0x5364648139118e)))) (q (q (q (w 0x18c0a680b91165 0x21342b282b680c7 0x21c45e80390046 0x258205cc0bb1176) (w 0x5342b78281197a 0x22e403180b91166 0x22ec01c80230016 0x20e404388bd0176)) (q (w 0x2f8a01cc139118e 0x13d42728063937a 0x22ec04388bd0046 0x3ca011c0390176) (w 0x2ec45d8023137a 0x18a011c087117a 0x22ca01cc4f709ce 0x1bd448788c9041a))) (q (q (w 0x18e460800b103a 0x18c46380bf1611 0x22fc1a9839d077e 0x232c24a88c10046) (w 0x1e0c22e8d2b1242 0x6cc6af8dbb022a 0x31c15340638072 0x1fbc3f18b211366)) (q (w 0x1a3c28688c70d12 0x33407488cb0b96 0x38045078ce5092e 0xcc1d680591c7e) (w 0xe41a980630006 0x2c45a88c30366 0x339201cc023117e 0x8c0058b951a4e)))))) (q (q (q (q (q (w 0x2c06b88b880c7 0x2e601c88bd010f 0x1f6c55f87cb102d 0x66c58880cd05b6) (w 0x22cc42d82a30676 0x17c417c85490bfa 0x21ec72c8285135e 0x19cc240800b1172)) (q (w 0xac46080290b9a 0xafa05dc023117e 0x1d8c29381ef0aa2 0x98c45983990546) (w 0x1b0418e80371dc6 0x19cc45a887b1186 0x187426c85cd0052 0x22e401588c11196))) (q (q (w 0x2fe01188bf0016 0x18c623868f0d95 0x357c07383ad1c02 0x8c73180bf02d2) (w 0x2ec01486730902 0x2fe01c88bd0172 0x18c3c1868f1c01 0x2a3c6554063972a)) (q (w 0x82443c881719a2 0xe445e887b073a 0x187401188bf0b9a 0x3cc03189a081e7) (w 0xac46080bf1b76 0x2e405d88cb0052 0xa02031c039117a 0x2e4343806313b6)))) (q (q (q (w 0x17f426488b280c7 0x232c72c89af05f2 0x1734668843b0392 0x22fc01580291182) (w 0x296406b88170046 0x2c45c80630362 0x18e01c88bd027e 0x1bbc0e085451d95)) (q (w 0x7241d288cb00ca 0xac01488c109aa 0x29640448cd1118e 0x21ec0d8815b034a) (w 0xe445e813f0046 0xc740e0408980c6 0x194373863306b6 0x8c43d86ef0da2))) (q (q (w 0x22f401484d5074a 0x1e0a032c0630072 0x33447ad89131946 0x19446581c9051a) (w 0x13b428083a5172a 0xac01488c109aa 0xe445e80230016 0x35c0b5808900c6)) (q (w 0xe445e800b1172 0x135401480d680cb 0x22e4032885b1376 0x18c01c88bd0016) (w 0x337c2f48cee8073 0xe941ea80230016 0x307c1778a3c80c7 0x240474f85110a36))))) (q (q (q (q (w 0x2a3c4d980950fae 0x1ecc3d487ad0eee 0x17342be88b51186 0x19630e8023117e) (w 0x22fc6a285cd0e49 0x1edc03240898046 0x87424240658f56 0x22fc04485bd1196)) (q (w 0xac460832d0046 0x22ec0d9849d118e 0x3c1400588b90072 0x2c45c80391176) (w 0x3acc77a8a668073 0xe7457d88cb004a 0xe0c034844b0792 0x1ee4090868b102e))) (q (q (w 0x20043fd87771642 0xac46081530d7a 0x13742ff870b118e 0x22fc24082fd065a) (w 0x20e400588b90046 0x2c8477a40958072 0x1af44658801004a 0x230c46485ff081e)) (q (w 0x2c45c8023117e 0xac46080391072 0x29840184025812a 0x1a6c68b8ef510b6) (w 0x22e435a86f50476 0x22ec01c88390016 0x13740124031812a 0x2c45c80311192)))) (q (q (q (w 0x232a012c0391072 0xbe4464853510fe 0x944598e8700de 0x25445d8023117e) (w 0x96044802b1182 0x19cc67b8d6d0509 0xc601586ef0212 0x12f42a484db0e25)) (q (w 0x21ec37780310a8a 0xa404a88bb0056 0x2e601c88bd0016 0x1ddc1d1877d1ea9) (w 0x1584406803f086a 0x147c6aa88030206 0x6ac694403f8342 0x18745f58cd10be2))) (q (q (w 0x22d41cc85271dea 0x684032803f10b6 0x22e426888b31196 0xac46088bd0016) (w 0x22fc01c8839012a 0x152a01fc8c30046 0x19bc22e837f01da 0x143450385f10926)) (q (w 0xe642938ef5007e 0x230c45980b91196 0x8c45f88b510f6 0x25445d802b1182) (w 0xe441c800b1172 0x9445e80290ce6 0x14341ac8816807f 0x22e4268806f02ce))))))))) (q (q (q (q (q (q (q (q (w 0x1d1446580650016 0x20e40d088bb0052 0x25401588c10072 0x19601f8025117a) (w 0x1bbc15c80371195 0xfc032885b1dc6 0x9445e80290ce6 0x9b461640258046)) (q (w 0x1e5423786590ca6 0x94043402996a6 0x187420a87a2807f 0x24c630890110f2) (w 0x8c45f88c30afa 0x1fbc3bb8089012a 0x26cc54787e50f6e 0x231c3f587d70fc6))) (q (q (w 0x368c45d4065804a 0x2ad4464406f812a 0x18a043c023117e 0x9404a88bb0842) (w 0x1bc43ec80f680c7 0x1a466240938a6a 0x399c1468cd1036e 0x1e7c546815f10b6)) (q (w 0x20e40118c9d0756 0xfc45e80890072 0x231c00580951176 0x64c0864069804a) (w 0x230443c8065073a 0x1a243f18a8f00d2 0xe441c8023117e 0x22f404480951176)))) (q (q (q (w 0x8e01288c7007e 0x22e446484dd010d 0x2e01c88390016 0x2c6d380630fbd) (w 0x1bc34487e5132a 0x22ec01188cb0a6a 0x22401288c7012a 0x2102005c03f117a)) (q (w 0x14b4402402389ca 0xe62108f06804b 0xb5c09882a31929 0x3c42a687f6807f) (w 0xb0c35486ce80c7 0x2b422489c30852 0x64c2cb4065816a 0xab4178854a80d3))) (q (q (w 0x1ab4365406f81e2 0x21e2043c6a71dca 0x312c36540898b3a 0x26d460d40958d92) (w 0x26cc2b440ad98ea 0x2a05cc61d151e 0x335447540bb8dc2 0x191c2298852817f)) (q (w 0x24d417e894481af 0x23ac24e88ec81e7 0x208417e882281ef 0x426343805a8207) (w 0x4361ea83dd0a09 0x1b1a09cca270dad 0xa20a6c6a70de2 0xb1c358402981aa))))) (q (q (q (q (w 0x566114800a82a7 0x56e20083fb0791 0x3c9c2e4828b0139 0x774005409d809a) (w 0x1984337821482bf 0x374158818282cf 0x5ee06e86c482d3 0x37ea0c1c08d1235)) (q (w 0x59c24a419581da 0x2562022c119008a 0xe1449841678012 0x15e02b800a8333) (w 0x23c20d7c69d17b9 0x6ec00541c18012 0x72626b86bc8377 0x3a0eac2250015))) (q (q (w 0x53a0eec4fb09d2 0x206457f41e19a56 0x27dc4a441e38ece 0x7c20f2c5d11dae) (w 0xb444341e794ba 0xb61d684551c66 0x2082085c01b0215 0x816411882d093a)) (q (w 0x81e3d881a10029 0x8560d0819b1065 0x37400a819310c5 0x2ea4174401581da) (w 0x63c1568b63002a 0xbc443e401585e2 0x3b406e814e843b 0xbc400a821d1d2e)))) (q (q (q (w 0xab402182e8802b 0x8761788b628087 0x211a00ac01501d2 0x4941008825033a) (w 0x44c02e80210d06 0x1c178818f01da 0x9cc3d84021802a 0x3a4089854d0086)) (q (w 0x3544103404385e2 0x209410e80dd00bb 0x21a40218847033a 0x8400a82f1031e) (w 0x85402e82008087 0x5417880e901ba 0xbc40218b630042 0x66c02f88468043))) (q (q (w 0xbc400a80210326 0x25fc0054015831e 0x115401684908043 0x23b404b8c00805b) (w 0x14fc2a2837a8087 0x17e0d889a280bb 0x22a0aac32d02a9 0x1ac43c9408b8a6a)) (q (w 0x81e2e68c628403 0x337a10ec67d0765 0xbc43ae42258a8a 0x8be00388fe8453) (w 0x2f2118c67b0cc9 0x17bc25240bd86ee 0x9160da83bc8477 0x159a124c1931245)))))) (q (q (q (q (q (w 0x24037424b832e 0xb5c55588f680df 0x95e180800a84a3 0xa6c005425f8d2e) (w 0x5860b0800a84c3 0x2a131c5e30015 0x176400542658bce 0x9ae2f2800a84cf)) (q (w 0x2a136c5df0015 0xa64005427385ee 0x86e10d800a850b 0x2a033c0670015) (w 0x184005406d80da 0x14e029800a80c3 0x2a0edc1db0015 0x84c005428985ea))) (q (q (w 0x7d60fa800a8427 0x2a0fbc1f70015 0x7f400541ff83fe 0x7660ec800a83fb) (w 0x2a0efc1df0015 0xb5400541fb83f6 0x87e10f800a8517 0x2a113c2270015)) (q (w 0x95c34a400b8446 0xf3214cc6750447 0x1b4113429b80da 0xa2403681d4853b) (w 0xa9e14482e8853f 0x4ce0998531030d 0x257a155c1fb029d 0x36ba158c9690056)))) (q (q (q (w 0xae61ee83d5114e 0xaee19d819b1961 0xeb4161c1fb1a91 0xa24036811919f6) (w 0xb1e21a851c858b 0x3a6a164cabd1ea9 0x920efc1df0726 0x7ec17240258a66)) (q (w 0x2dc02080b285ab 0x250c10889448083 0x194451a84968167 0xd2c3cb86d70a1a) (w 0x1a243f189b3151e 0x7ec17542db8c3a 0xb96033811a85c7 0x46c08b883f04f5))) (q (q (w 0x18d42108cec84f7 0x27840ff81e10756 0x174476b81e51292 0x33b40a741e58b96) (w 0x15fc31a84210292 0xbbe1d589e10bae 0x7c611b818903e1 0x1e72179c5890fc9)) (q (w 0x244a380eb1dae 0x2ae40f886e912a2 0xa2c08c41f181d6 0x1b408c42f580da) (w 0x209217dc28905ef 0xbf653d81b1061e 0xbf417fc6870e4d 0x79a17dc2fb11de))))) (q (q (q (q (w 0x25241d582251a22 0x79e2e585d100da 0x260c0f382fb05e9 0xbf447742f583e2) (w 0x79c10981fb1752 0x125c2a2800f14ba 0x84e1d68059046e 0x2094223807b0081)) (q (w 0xbf4700821b061e 0x297410982a711de 0x21a43378545001e 0x282411b8495092e) (w 0xbd468e83ad00b2 0x3e0f8898303ce 0xdca02cc33b123d 0x98c14c41f18676))) (q (q (w 0x4645228d1c8427 0x253c12b806d04ca 0x203c34a4263801e 0x99434b429984ca) (w 0x60214cc29905eb 0x297422e818180c2 0x99440e42fb892a 0xc06007894f05fb)) (q (w 0xc0e23584690c2d 0x23bc34581fb1219 0x20043fd81070f72 0x5640f5828d050e) (w 0x9a40e681cf03aa 0x9945ab89270606 0x252c483825700da 0xa1e49b802b1292)))) (q (q (q (w 0x3c4a782630602 0xc0410989468603 0x22da180c00f129e 0x13fc2f080eb1572) (w 0x277c1bc86a70dde 0x253c18083950ce6 0x2d5a007c263001e 0x98e4ef89d70d1a)) (q (w 0xb6606a84dd05b1 0x267a14cc2f90531 0x1bf44c18a510a92 0x2f2447742f9929e) (w 0x1a5406a8e250cc6 0xbe412b8265103a 0x1924400861b1642 0x137435a84630d7a))) (q (q (w 0x386a180c00f108e 0x29442a486671512 0x253c37e82f91306 0x734036815885f3) (w 0xc042c68265051a 0x1fec3fe87d70f72 0x251c2be85ff0d7a 0x16ac17c82570426)) (q (w 0x211c26e86b508c6 0x38bc47742f9801e 0x19bc4f78119032a 0x2454477430194a2) (w 0xc04145828901aa 0xc44a7806d1482 0x29442a48a2d08ba 0x118c17c895106f2))))))) (q (q (q (q (q (q (w 0xc60078847112a 0x2ee40668b5101e1 0x2a17cc9950b12 0x2c8417c4301851a) (w 0xc0e34487ef0fca 0x1ba40048951128e 0xc44938c6b129e 0x994131431190d2)) (q (w 0x249c007831104c7 0x3c2a018c8690062 0xc42e8894f0426 0xebc0ff85c68063) (w 0xac76b894e8623 0x28b218ac0311292 0xac4a789830756 0xc541818950862f))) (q (q (w 0x31ac00486e9128e 0x2524015894f062e 0x89a018c8690062 0x23bc0fe82891d3a) (w 0x9b403681931506 0xc5600488471dae 0x1f840e6828d043d 0x3ca4078826903f6)) (q (w 0x244a3806d019a 0x2a0c477879d0512 0x254418a89490e6a 0x251c42381930dd2) (w 0x29046b242698012 0x2254740811901de 0xa2454188ee862b 0x1b40048735062a)))) (q (q (q (w 0x9a642382691c8a 0x98e1348263129d 0x46408b80670371 0x3c131803084d3) (w 0xc560f888ee84c7 0xa6447743178512 0x354018819303e2 0x98c493800f108e)) (q (w 0xc9e1508c2c863b 0x1fbc1988b2105ce 0xc540f38689123e 0x3540c9831d129e) (w 0x3c4238031124e 0x64c06a831704c6 0x249c00788470062 0x79c541431584c6))) (q (q (w 0x3740fd87b083cf 0x23bc17b875b01da 0xa2c17e894f03ce 0xc40078847062a) (w 0xbf41438946801f 0x260c196894f0426 0x98c493800f126e 0x1a2406682f2801f)) (q (w 0x7ac65f4031922a 0x26cc09d8a690a1a 0x84209dc61d151e 0x254c54089510bfe) (w 0x79e4a38ed7001e 0xa244ff81fd1529 0x2522143c73504c7 0x1f8c14482630276))))) (q (q (q (q (w 0x79c49b82870d12 0xafa0f3c00f12a6 0x7ec15342878542 0xab407680dd0f62) (w 0x922153c2f10232 0x254c43482f38ba2 0x29041614315801e 0x36c68e80e70587)) (q (w 0x98c4a48315108e 0xc5644a82890232 0x198433588e71ded 0x124c13a849702a2) (w 0x2c442e5850d0542 0x546066891f1666 0x30c473826b0b49 0x19bc15a849501f2))) (q (q (w 0xb9c2da8f290cc6 0x6940a8833105c6 0xa9c08c811b031e 0x3c4a988950512) (w 0x260a061c31503ce 0x79c06180f98012 0x5460c7891e8187 0x79607c800f03c9)) (q (w 0x233c4a48d2b05dd 0xcf40f286890fc6 0x3c4a980c311de 0x79676b80f981f2) (w 0x3b414581510239 0x38b40a8811483cf 0x2c8419e82a302a3 0x30c47786890fde)))) (q (q (q (w 0xcf40f3800f12a6 0x254c06188ef03ca 0x233c4a441e7801e 0xb8e7168114854f) (w 0x1fbc590833d02a1 0x3c4a981e50d12 0x54606188ef0546 0x2904672826d054d)) (q (w 0xa2c08c80f101ba 0x1a243f181e702a2 0x23bc19e889503ca 0x3e400789530186) (w 0x1824035858a82a3 0x195c154826f0a42 0x265470982e117f2 0x121c3bb87670f6e))) (q (q (w 0x3af462187ef0fca 0x3b5c34e833d0d12 0x54449b86e912a2 0x30c47780f9128e) (w 0x3c4a9894b120e 0x2a74132869480d7 0x1ac4a789510ce6 0x3e6132825e8187)) (q (w 0x54600786b50df2 0x7960f5828d044d 0x30c0358151129d 0x3b40ed82ca80d7) (w 0x54622e8a408187 0x13020f3c8cf0ed9 0x1aa137c2d105e2 0x19dc010406b80da)))))) (q (q (q (q (q (w 0x56413c81d48043 0xba4189822684f3 0x7d411f42a785d6 0x23dc1a782b305d6) (w 0x27a415a82aa8553 0x78c64a42b593de 0x3141b3862f1a1a 0x1d9c3bb83390546)) (q (w 0x5bc48f41e39642 0x7f41338b8a82df 0xb861328b568597 0x15c153c2a703a9) (w 0x18a460c42ef83f6 0x8e455d43138682 0x2e7c36b89cb1a02 0x163211cc69d0afa))) (q (q (w 0x182c5c9860b039e 0xc5e0048cac862b 0x2f5218ec2290f85 0xcd600380930636) (w 0xce61f1853b06f5 0x15e42bb84e30f3d 0xd3e030814e8697 0x94e129825902b1)) (q (w 0x1caa0b0c16106b9 0x3b4155435181ba 0xa2c1a8872b0d5e 0x7ec029821e8557) (w 0xbc40fd875a80a7 0xbc4190816086a7 0x2ec04a4161859e 0x1a9c16784c702c2)))) (q (q (q (w 0xaaa04ac2f1000e 0x7bc01f42ab85a6 0x46a01fcb650676 0xe0447842f18512) (w 0x1bc427c82448643 0x75e14581d6848b 0x6cc391834f0239 0xdea1a7c28b01d2)) (q (w 0x10405a807b0122 0x1124221837a8083 0xb9a020c0410123 0xbc4337818f174e) (w 0x21921acc2890926 0x6b41adc91f0676 0x24540668115031e 0x24840c0835911d6))) (q (q (w 0x6041ac435d8a6a 0x53a1acc5351242 0xbdc06d80e70586 0xf5c1bd42c38512) (w 0x26ec5048727046e 0xa5c62c435f800e 0xd96250800e86c7 0x9ac2fc80e703bd)) (q (w 0x1b441e8321027a 0x214c0d9872681cf 0x77e19a82d70d0e 0x77a190c79f1625) (w 0x23ec7128ef5019a 0x1a243f78b2106b2 0x39c6de41df866a 0x1b409f81b305e2))))) (q (q (q (q (w 0x39c16c883c81cf 0x1fe490807e81cf 0x1fc211803d024d 0x1aec35e86510bfa) (w 0x1d9c5908995151e 0x11a43f787e50fc6 0xa8c48a868901a2 0x43c0ef835901ce)) (q (w 0x1e7a03fc3351242 0xe4c1e880e78246 0x172c3ee813d029e 0xd94036892100fe) (w 0xafc5a38dfe80ff 0xb0c17b8843019a 0x2c843bb80070512 0x63c0d2835a824f))) (q (q (w 0x1a1c48a80cd0e4e 0x379441041df91d6 0xafc4328297019a 0x1ddc0d0897d0fc2) (w 0xa8c34487ef1642 0xd640ef884286b3 0x1fbc493812711d6 0x1fc49585d10d12)) (q (w 0x49c2e8835c824f 0x260c03fc07f1256 0x77e0d983c2824f 0xb8a1acc06d05e1) (w 0xd6e07b82e38546 0x3b921acc1b306b1 0x39d4150833117ca 0xa241ac87cd185a)))) (q (q (q (w 0x219c59087770d0e 0x1bc43ec879f1536 0x91410242a1893a 0x3dc77a830f0786) (w 0x1e7c54d88670542 0x1fbc59086870fb2 0x916378849d0d12 0xf0c0d9835906b5)) (q (w 0x1b412280a905b2 0x174434487ef1642 0x91603f812708be 0xafc1608f2512dd) (w 0xa5c08142a19bfe 0x1b9c67a857b036e 0x64c73a87e10662 0x2f1447583590f9a))) (q (q (w 0x1f643cf8a9b10ca 0x1ddc49286870de2 0x40e34487ef0ece 0x1ddc0908e771041) (w 0xa2403686890fde 0xd6e34383590f9a 0x21941aec1ad0e4d 0x23ac7128bc5019a)) (q (w 0x1d9c590812706b6 0x249434386890fde 0x24ac2e8824500fe 0x6540a8407f848a) (w 0x2f52093ca2d14a2 0x2f8441e4151863a 0x14d4490834f02a2 0x4f413c4195800e)))))))) (q (q (q (q (q (q (w 0x1b413582ab02be 0x14d40a842458516 0x11ac0384151800e 0x1ee43eb868b0826) (w 0x1fec3fe833f0e66 0xa5c0ca8ecd1002 0x206c4788b0b09ba 0x544479885f107a)) (q (w 0xd3c0c781b7048a 0x24841458281024e 0x5f408780070a6a 0x21aa0cac49d0b66) (w 0x3422155c84912fa 0x119c1c38191113e 0x17fc34589011af6 0x64402c886c8323))) (q (q (w 0x9141a7818f0556 0x24841458281024e 0x1fbc3bb80070a6a 0x2a3c3f289950f6e) (w 0x5f40ca86890fc6 0x64603f8365066a 0x1f3454d897d10cd 0x1f642a380f70f3e)) (q (w 0x1a1c37886a7012a 0x1a1c5f087cc812b 0xaae0d98780832b 0x25405485ff0329) (w 0xaac24e81d71272 0x1fbc3bb806d0516 0x25634487e5132a 0x64603f83650322)))) (q (q (q (w 0x64403f82450fb9 0x7dc13c419586ca 0x1b4145812503aa 0x9162e886b0824b) (w 0x117c2e781d71271 0x1fc0c88195093a 0x9ac0af81248323 0x4960c8888d00fe)) (q (w 0x30c0bd8045029d 0xc8c167828b01d2 0x6c4140404580fe 0x17fc3e588210516) (w 0x1fac3eb80451266 0x1fc09289290d12 0x644493892b0ba2 0x1160c8888d0586))) (q (q (w 0x23ac1a981f905ed 0xa2c09388651506 0x223403f80451086 0x1160c8892b0ba2) (w 0x2194475830f1041 0xa040938151036e 0x1744446807f0516 0x260c02281911256)) (q (w 0x1b414582aa808b 0x49e03f8045024b 0x24ac2e88a8311d5 0x272443281271086) (w 0x1fc036828b008a 0x7ec0fc40458322 0x11414586af0232 0x1160c8807f00da))))) (q (q (q (q (w 0x12e0ea804b04f1 0x3a3a03fc19b12f5 0xe4c0f041278512 0x7fc1d5826d0536) (w 0x29741bd415193ee 0x9b40368d11044a 0x35340cf41918756 0xa2414f8227049a)) (q (w 0x6560fe826d00da 0x67e3ec81c50861 0xf0c0f0c0cd1515 0xa8c0368c2d1c4a) (w 0xd946d1819501ee 0x8120fcc007008a 0x7c41e181971d12 0x896003868712fa))) (q (q (w 0xe4410c8dbb029d 0x112c1574219835a 0x1374102865308de 0x864422812104ee) (w 0x1a1c11288670a7a 0x65407b806d093a 0x15fc675819f0152 0xebc003826d1b46)) (q (w 0x77c08a419f808a 0x368c0cf80cd01aa 0x1dbc0cfc06d008a 0x7e43ac8a610f2a) (w 0x9b41b2857f0b8a 0x112c14141df808a 0x14f40d683cf0316 0x2d941988867033e)))) (q (q (q (w 0x26443ca876f15fe 0x7e43a8875914c2 0x15fc67581df03d6 0x65407b806d093a) (w 0x11413683651b46 0x1e7c2bd419f800e 0x1bac01187d90366 0x30b405483c30de2)) (q (w 0x1fbc3f28b210702 0x67c49c85d30d12 0x368c0ca80f70546 0xd9424e8007008a) (w 0xd946d18044833f 0x114003819483bf 0x12740cf81d6832b 0x24e42e9809483f3))) (q (q (w 0x12740cf81df03f2 0x644022409586ca 0x30a20efc983033f 0x1f64081837b01fa) (w 0x77c37886eb0046 0x1140cf826d012a 0x15d4297843081fb 0x30c413e839100f6)) (q (w 0x210c410844b1bb2 0x165c0348197031e 0x77c0ca88eb02d6 0x1b4022826d124a) (w 0xb8a081c095033e 0xcc42ca416b80da 0x31c4410829706ce 0x14f409b83910862)))))) (w 0xfcc865035a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,51509329287318229683920250671667920900),(2,1013422626704695429),(3,163),(4,1876181),(5,1044931881714614408),(6,14647097636781151133702),(7,17114595424),(8,1153045213960839328),(9,15101255893),(10,12281348129),(15,12349341829),(16,16711852215),(17,139103322218702),(18,9150598493086072537208),(19,139649050722388),(20,4612100396326914007069),(21,2040039),(22,1139532765945569442),(23,108202919607636519910367311),(24,64379912125490167235928117),(27,69825498357791),(28,1044962122311278799),(30,886458763716739102561779728391),(31,6491138689083980061429391352389650),(32,557138910629564697202163515527),(33,1139528365683712054),(34,140203169316985),(37,70126183936239891658342536),(40,572004987136368669),(41,6789226074624954081415),(42,113812608000135),(43,1122439),(44,544992733207724063),(45,14362280022),(46,140202699579596),(47,923325345322639495),(48,1122437),(49,120960574742580),(50,23112760264852499306148624005555839033456899162232),(51,1187977),(52,391843407708020765),(53,1835104),(54,137),(55,134154714275892),(56,47189744013587044282319945255830585361),(57,5152306513329557192609755868487686),(58,262466260059102798556430442500),(59,9335047914476721348704),(60,1153045214564843679),(63,175928370454559),(65,117112150016204),(67,5192928284428424310152833770160181),(68,4686022490508392906822),(69,1148541615004549206),(72,123709689569425),(73,1148557008301686999),(74,140201960611925),(75,139102516093015),(76,7637843850512110256263),(77,172881056715544448323342363025822066294813),(78,571996609764312251149975617671),(80,1139537164662710374),(84,138552828133500),(86,572025878931496991),(89,76776087668378950167232598),(92,15237582619218283053094),(93,125906699345972),(94,262472003489934794403223273493),(95,9298113876332685008950),(96,614086269753972466630901538936),(97,103366442131508),(98,1396149973036736519),(99,210015244501039),(100,619043772456578838026641432629),(101,1387138925357047853),(107,1135023664799686749),(108,3099300731501915922460),(110,10000425012),(112,968361341596360756),(113,1720444883153936415),(114,120960574447668),(115,15101255889),(116,10537312308),(118,10000310324),(120,14295408692),(121,1144053407936053374),(122,32039153918684608174850087),(123,963886880704634934),(124,2097401),(126,1148557007428460597),(127,14647106643980540108804),(129,1148534461332627487),(131,130870131137938629398536230),(132,16711860310),(133,3099219652964123844614),(134,1008927826794635420),(135,67),(136,572025879401316414),(144,21475074065),(145,15101288663),(146,15100780596),(147,122060220588198),(149,9224385467181551575197),(150,64987622063105061868945542),(151,572025877991522335),(152,1491011),(153,8302021225952035725459),(154,4685936921015491158054),(155,1013431975707672733),(156,38387896273773801046147134),(157,124829523803925102669398119),(158,125909182636167),(160,15369773269),(161,940927521831035338323241902109),(164,1044962122311270535),(166,9408979022453854183644),(167,9798992004),(168,15504023767),(169,13873091080593507033189),(170,68177841971287),(172,1044936280432214152),(173,130305886830728),(174,1052364497245899770231578312751),(175,15369281588),(176,139100503253044),(179,136353737015396),(180,1098979475155214388),(181,169335528546357),(183,4464580492429921345559),(185,138555177050236),(186,32038674285319895036256262),(189,1098981675520647220),(190,16912449588),(192,1196169),(193,74959267538327718255951992),(196,140202162692303),(200,17114652887),(202,140201961119865),(204,116560514449492),(207,140202162684025),(211,87971467526290),(215,1711437685778456605),(221,2040033),(222,1878069771338424340),(223,125359158239381),(224,117110202990646),(225,123315119551120690450546719),(226,1139538264443338957),(227,1720444884026351671),(228,1711436585126076445),(229,4259929638372505564529667108835480893705797676),(233,1315079681447600132),(234,1044936279761125512),(235,125908443381812),(236,15369347237),(237,11074052148),(238,1139532216055480455),(239,140202766663801),(240,123705595330581),(241,15975272217287628070959),(242,1044936277746917415),(243,11843778039067385323582),(244,1441221706256932893),(248,247727118711250964),(249,32040297616812779986280454),(250,12282355879),(251,11745419399),(252,53174292402983269124228210421616246814),(253,12282290311),(254,15503646887),(255,15503515783),(256,1139537163924963430),(259,1612345298226176079),(260,968383332164542609),(261,76168082578385516613787679),(262,572025879065452597),(263,1878069770869022805),(264,572025880273846376),(265,2040037),(266,86871888371745),(267,495455338007756832),(269,15637881009),(270,1153060608130375893),(271,828759099600830600),(272,767548819398283230912360726549),(273,16712106216),(275,1044936280432230536),(276,896316942033526836),(277,1769972931565568044),(279,127008492937348),(280,9335092958718191763509),(281,1144037465621373086),(282,9408852904619977990301),(283,17114554583),(284,34897343597550057887119129673395410492580658888748),(285,33551454981412405790564396),(286,14295695493),(287,102266259734690),(288,1013430876330262687),(290,1139537163924217961),(292,572023680109109277),(293,175930383523857),(295,105016045478050),(296,1148519072331612332),(297,1067480667385077896),(299,2039993),(301,38388006931716393587351584),(303,17181909224),(304,11879686289),(305,15503909047),(306,2040041),(307,15638257893),(308,1008907482205225108),(309,1908965),(310,1908967),(311,1144031415622598708),(312,123709353992340),(313,16711622839),(314,14899929235),(316,70126183868684796527968390),(317,7932928714642596012164),(318,515045321926098099812703469702),(319,13208337187768711438383),(320,12349341748),(322,11879702673),(323,169336803598356),(324,1515703),(325,1515572),(332,140204444410039),(333,15570878660),(334,127555698294950),(336,3568538477255266006533122862596337091345620998),(339,1044936280901992584),(340,1148519072331563170),(342,12282388532),(344,8053940326),(346,1148519072331456644),(347,118209849516192),(348,1117014767808667768),(349,238050777423903),(352,11363649242107862032389),(354,1117010917370077304),(355,12986944727638216015903),(356,122105418738548292989485076),(357,127008962560183),(358,3210012722242284421151),(359,16980549684),(360,16443416628),(361,16443547700),(362,855785096552530055),(364,4612231011162609066013),(365,64984448822273776795705375),(367,38388006895679352244461621),(368,16711852216),(370,12349341841),(375,127555698352263),(376,12282232968),(377,572023680042000413),(378,17181909176),(379,1507476),(380,15385971783265373978725),(381,127557778907334),(382,2039860),(383,819743103044755509),(384,1044926384022028337),(385,959335448227676261),(387,15975429841075831193626),(388,572025875844210708),(389,123709488201863),(390,125356607479913),(391,544992733207715857),(392,130857454854279),(393,1720444885033345071),(394,37783433336941040000999469),(395,9298194958170220077161),(396,1697926885889466390),(397,9335065932723656384674),(399,176480005750876),(400,8302025744948516880543),(402,1144030862041358423),(403,1387207097225486365),(404,2515281263158786803703400460992540),(405,134698496884788),(406,8322211925),(407,21104030009140724628202379155176013868),(410,140204712927447),(412,77379554494589265062920351),(418,572025879065829424),(420,1144031967324389497),(421,1153045214564884640),(422,860288145685758111),(424,1098979476430282804),(425,12282028084),(428,15100993693),(430,9150598470542325612597),(431,631424381369279742006275579957),(432,7748648029806600979641384609161260),(433,1657385142991986705),(440,8449572670442267271301),(445,14631420108),(447,950348591616016516),(448,15385147564608570695733),(450,136903426236500),(456,123709890871453),(458,138555176222816),(461,1026937276964839556),(465,1468220762757849094),(474,1144041314314805454),(481,963886878959804444),(482,571987392802848788),(485,4612240021110173220910),(489,15053020595190753755202),(495,9335115478367811158180),(497,9445746396066267529375),(498,207266465685559),(500,37783433336941040001228877),(503,855785096552169604),(504,8782535928677774487155115309834286),(513,1391682112235446334),(516,207266465685566),(523,8265082694661584437404),(536,8043744303019680432249),(540,8560329699923728597126),(559,1035945576267456614),(560,571987392802979860),(566,8560302679977849061511),(569,131407076188334),(575,1130537661654278292),(580,9482639878714182238344),(582,6288121451133903653367543031586869),(588,6530426655509198405654),(593,6530719425773290381341),(600,124826092304153396034289690),(604,9371954913972309246110),(605,77077323035183104834928797),(607,1139514621251829812),(608,9372044968920882511924),(620,495452590638014509),(624,9445881518349881188567),(629,121510330744989),(638,1139497575264215070),(641,1139536064412590180),(643,572023680109109265),(656,2576128491667288936085707345477676),(673,139103053717710),(681,4686036005152478371862),(694,9150404803662982553653),(708,15385543905566645878885),(711,208915598639149),(715,391843407708028959),(717,101167352135743),(719,118211393126535),(721,1062977070777794724),(724,1148541615004565708),(729,7181353014),(732,1026943868463775831),(735,9445872500154033217681),(736,9371990951566763475142),(749,572025879065829438),(750,572025879065829470),(757,12752183348),(762,1117018058625130583),(763,945856316234855744563084771390),(765,38387859353261305942695989),(779,563006585048891460),(784,139654017433743),(791,1396163717401862163),(792,1711437685778587740),(795,118211795263540),(796,120960709206068),(798,76775054691298201841582238),(800,9335088447423123341340),(802,123709353599112),(813,1878068121400131634),(828,7859209280796557885492),(831,954848892909838389),(833,12282355764),(834,125906363392052),(837,1603350193733673028),(840,14295867549),(850,1720444882952609823),(853,139102516822173),(856,1139537163924217958),(857,1153045214564819104),(859,279253417023766550),(863,117111814070405),(865,1860056470931300383),(870,76473708774693921722433724),(874,7748194942240954539450896461873196),(879,9002857885867223064628),(884,1139533865389334624),(885,1148557008704381135),(895,1751936540138848260),(896,9408979024647776305248),(897,1769950938648330244),(900,1751958533056086060),(902,1842008532686258180),(903,1139527816062410804),(906,3514653),(907,1445714860993806384),(908,3137845),(910,860291444220592181),(912,3481873),(915,1116992773884641333),(916,959370087072161844),(917,1098979476430290996),(918,123709756710964),(919,123709353820317),(920,139104663568468),(921,3547421),(923,3547423),(926,119687567288493311217205314),(928,15237573608719084118071),(931,123705862897680),(932,1783483730447679532),(933,1819512527466643500),(934,1842030525603495980),(935,14942340130748496445506),(938,4612172453919945277469),(939,116556286443604),(941,101167352037428),(945,4685941425712012894246),(947,3547447),(955,3547457),(956,3252569),(958,3318087),(959,1139528917520195732),(962,14610298737421724516418),(964,1013423726283423879),(965,1099005318040682629),(968,1139528367697281054),(971,4686017987458655567934),(972,9408956494009484279928),(973,1441277234748620829),(975,15101280465),(978,7305658338148032249991),(979,4686035992507624710161),(983,3514721),(986,9408956492908697215096),(987,3416421),(988,3449189),(990,124826276816636177120157734),(991,1008928926104912016),(992,572025879065829414),(994,3449191),(995,1153045206041075745),(997,1657384043480358929),(998,1117010369560412188),(999,1067480668995952776),(1002,116009349562505),(1003,3481969),(1004,140204712927451),(1006,126459139006569),(1008,66527433195552),(1017,9335065928322052685958),(1019,120960574963764),(1020,1121517267924459716),(1026,1117012568181407864),(1034,4612068853535994019869),(1039,1396163716932059167),(1045,673467491848248150193405566990),(1050,25502392427),(1063,88517128732700),(1084,1612358492500041798),(1088,175925014814737),(1089,4686035992508094652447),(1091,981902929958592674),(1092,9445881522747256512685),(1093,9335178530961013309619),(1095,9408979013657022865618),(1099,1139534415213011092),(1102,421967749342211455522458759613479662010372),(1103,68725651120160),(1106,136348636741648),(1108,115463853326531619520241686),(1127,15237978948629942820926),(1128,633901773675243375689527959700),(1139,13221953669),(1140,9445872501804441968788),(1152,108210667240147478122979360),(1153,139654017433777),(1154,15237582619218283118654),(1156,4686036000206823546911),(1160,11437553330685045284895),(1162,544992733207896084),(1163,572025880273813596),(1165,1116972980930379896),(1167,66527433310240),(1168,140202833797267),(1169,572023680109117471),(1175,15385147566807795408964),(1205,77078245444448234050519202),(1207,1819512527802261548),(1214,175925551685661),(1216,1035927977974374454),(1217,123159665344633),(1219,14093884498192558907423),(1220,1878069769794920477),(1223,544992733677461521),(1224,3383607),(1226,3416445),(1229,175928370511889),(1230,1720444884832018494),(1232,9445872506202152952006),(1235,1117015867253227606),(1241,3383679),(1245,14430101663),(1246,15101255887),(1249,9150598490336890331256),(1252,123707407458440),(1256,1026906485068472348),(1259,140754200363221),(1260,13909313462569875660832),(1263,140204713124072),(1264,130857387729111),(1266,968365188880334983),(1270,1153022671891398710),(1280,140754468937912),(1283,14899929223),(1284,140202162249863),(1286,1720444884831944759),(1287,140202833797255),(1289,9408979022453115945148),(1292,2629943),(1303,819737051435286580),(1305,1116974629257904180),(1307,1143996227424780340),(1309,13577375661930272391216),(1312,968383332164452484),(1313,1148538315798208669),(1320,140202162667679),(1321,117660160016436),(1326,127557107761288),(1328,3416373),(1333,14430126215),(1334,117111746961555),(1336,4686035992507624718367),(1337,238718271262851104),(1340,76473782561664169179316385),(1345,544992733207715869),(1346,544992733677486097),(1350,123709488152735),(1351,3383655),(1352,1144051210926227582),(1354,116010826260646),(1355,9335052421375286984858),(1356,1148557008301629628),(1359,4686036001307274756144),(1364,85838345315523856779345932),(1366,571987392601571360),(1367,3121461),(1378,1139547059529613432),(1379,4686035998005652791334),(1382,12349145109),(1384,1720444884832018526),(1385,175926021455889),(1387,572025878327058461),(1389,886453928013460644046087569414),(1391,1044961021591658632),(1393,1441221706256875551),(1395,175930383532063),(1400,169328482099236),(1402,1139531116677685405),(1405,572025879065829446),(1410,1396185707164639270),(1413,1026920778988101686),(1416,279252317310812180),(1419,208915598884909),(1423,247725469376684054),(1424,3547445),(1429,123709756727494),(1433,4685896367175616430100),(1436,572025878327255072),(1442,14765695109),(1446,959367336615452819),(1449,1927609366165757972),(1451,136904768659640),(1452,139102651064477),(1453,138555176722556),(1455,2150128559605231334346751075393563),(1456,4686035998008136097847),(1458,1396146124611698719),(1460,139102516387987),(1463,14899929301),(1468,122060220711091),(1472,2287643989510319243286),(1474,14295408774),(1480,196271215050844),(1492,101166278246535),(1499,1153060607928934560),(1506,1396163716932083743),(1515,1040432681274720391),(1518,1711436586065502237),(1524,1445725306757038142),(1525,4685968442362444513312),(1526,4685936917165052788753),(1527,13208364209916567396390),(1529,140202833797330),(1530,4685936913315822567455),(1532,14020966716627682312237),(1535,187470893678624),(1538,1139528917520236703),(1541,1148522919883980959),(1545,614087777406189935886229307409),(1547,123709487997087),(1548,1720444885033402430),(1549,1720444885033213983),(1553,1144039658134380649),(1554,1026920778719633462),(1555,1135032458745421929),(1556,1026937271394050132),(1559,1044958821762605192),(1560,1044962121102794887),(1567,139104932921527),(1568,15053020599039849799746),(1569,4686036011203483729982),(1570,14698602655),(1571,16846086342),(1572,175930383720496),(1579,139102516822221),(1581,9150553446643297149048),(1582,1657381842846081063),(1584,111234310058350045316292653),(1588,122060220457095),(1589,140202162692255),(1592,123709958094993),(1593,25503432811),(1594,208915733127269),(1596,8486529181490973843486),(1597,118211393142943),(1598,208915598639163),(1600,62871706577752443885592712),(1604,563006585048571940),(1611,8228216230858358964254),(1612,9150598491986426708088),(1613,175925820129311),(1614,127008694296791),(1619,623995532539951397781544075412),(1626,9335169515514481582200),(1627,1720444885033345086),(1632,1044962121573073032),(1637,8228216247351033626654),(1647,15503966423),(1650,8560316187477793636484),(1653,1148545463832297679),(1661,1116979029250982008),(1665,4612172441275695628310),(1670,1396172513025081391),(1679,1387164214124494893),(1692,1035914783834841118),(1699,4686035998008270110749),(1703,16711983288),(1704,101165741252743),(1705,1720444883556876350),(1706,1720444883556900895),(1708,8486529194685113376822),(1714,14430150854),(1719,1098999269653364805),(1725,1603340847884836900),(1730,38388007008278688777617437),(1733,139102516387973),(1738,4686035991409052614685),(1741,1013431976714281105),(1745,140203236532439),(1748,21476401200),(1750,981897982155915292),(1757,10738704517),(1758,27918278760),(1766,1720444884832075831),(1768,1148557009039925461),(1772,1044962121035686024),(1775,140752589545631),(1777,14430126287),(1778,10671521937),(1779,226502952501268),(1781,572024229194088480),(1786,1098995421161300116),(1788,16040902799),(1791,175928370511901),(1795,123705862881296),(1800,7637744768021773295752),(1802,1396185707164639254),(1810,169328482099220),(1814,169334790332466),(1815,671102871911456821),(1817,139102651064525),(1822,9335169517714511872120),(1826,15503909077),(1828,9335169515514951745656),(1830,66527433064465),(1831,1139531666433941652),(1844,127557309087889),(1846,544992733677477917),(1850,175926021447709),(1856,117110337593480),(1867,123707407458452),(1868,11807303344999421444116),(1871,210015244632123),(1872,10738532373),(1873,5903570659663812157493),(1875,208915598770235),(1876,38387859353256356462649382),(1879,88518807060528),(1881,15101001873),(1886,4686036011203080994878),(1887,571987392802955284),(1888,21475344429),(1889,1720444883556876319),(1894,4612140932571448213521),(1895,1076464776895717551),(1897,136349240860792),(1899,1026943868463816800),(1901,8560316187473632854087),(1903,572008833413857312),(1914,1387155418165714973),(1919,1139547610023633080),(1945,169334790348853),(1958,9003002016997144002708),(1959,1139527814586032285),(1967,792313664997628419433094897696),(1968,117110337675400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2710907 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c43218da90265 0xdc41c586bd029e 0x30c41e783d10986 0x484410844b18e2) (w 0x15fc67581f90f9a 0x1f9440086891852 0x5ac5308b210ede 0x40c432853d035a)) (q (w 0x77c0ca88eb0d0e 0x67c036804504da 0x3f604a80fd1266 0x1b1c3cf87cf0861) (w 0xb3c37580230fb2 0x77c07e86f10d4e 0x67c036804504da 0x57c16985a08047))) (q (q (w 0x340c61485fd0afe 0xcec01189331cda 0x1f344328193020a 0xa2c03681251392) (w 0x1a1c0cf892504da 0x23ac0ef80fd008a 0x25aa011c095032a 0x25611683551d9e)) (q (w 0xb9c376847316f1 0x40e0d2835e81fb 0x256334809501f9 0x3f62bf85d70389) (w 0x15e2099c5350975 0x1f645db879f0116 0x334393416b8de2 0x19f47998df4832b)))) (q (q (q (w 0x38cc02e802c833f 0xbe447d402d800e 0x2dbc01141c58382 0x12547408a4083bf) (w 0x1154144806d047a 0x1c04a82e683f3 0x29045368886812b 0x1c0c486bf046e)) (q (w 0x23ec10588748313 0x20cc10a8058840b 0x7f4175420b907a 0x8660788df4842b) (w 0x812112c2d108aa 0x8c3488e3303f2 0x151429f837b0a92 0xdea102c00703be))) (q (q (w 0x77c2a2853f0d22 0x2c840e2424d8046 0x1a2454187ef0fca 0x152401181f90416) (w 0x93400386b503be 0x243ee420b840a 0x82c126c0230322 0x325c018886a8417)) (q (w 0x7e4004824d040a 0x152401186d30416 0x862102c00703be 0x8c22a820505a2) (w 0x77c2a2853f06f6 0x3e0ef8535001e 0x17cc2f78dcd0b65 0x61c094818083bf))))) (q (q (q (q (w 0xb141328c3e8253 0x19c12b811a840b 0x95c500420b834a 0x69408d42198dde) (w 0x23e410c88fc849b 0x9944ef8a908433 0x3458842778ce6 0x1db44c88b6503de)) (q (w 0x1334262878506d2 0x3619d819b0546 0x66c19d84691621 0x9dc4bb810310e6) (w 0x86610282190546 0x19cc111c2650445 0xa0e23483c484ef 0x3794402805f19f5))) (q (q (w 0x20b44398af51376 0x23e414181a30336 0x17e102821904ee 0x8163bb8b211d31) (w 0xdc1b48a190441 0x19a44454219867a 0x86610c83c48507 0x24c214fc19112c5)) (q (w 0x25da155c05f16b2 0x95c12642af805a 0x208410588648587 0x88a0d1c1a30336) (w 0x17e02f82ab0e62 0x38cc10e888718b5 0xdc37d88730012 0x24c42ab82af0da6)))) (q (q (q (w 0x17340b3420b800e 0x1344105416792c6 0x17e13b805f10a2 0x3592105c25705c1) (w 0x62601b89770312 0x39144bb85dd12c5 0x21cc5b7850d0a92 0x214400489590312)) (q (w 0x25d426784d71262 0x17437c418980be 0x1fe413289d70712 0x1762ab84c316de) (w 0x4fc0cc80d9017d 0x17406b84cf0346 0xb0a05fc05f0312 0x282413a814f00c2))) (q (q (w 0x219406b89351996 0x1a5a0ccc05d099e 0x83437c88eb04e6 0x99405f81990da6) (w 0x1742ab84cf0eae 0x23ea05fc05f0312 0x19320ccc9790532 0x1f243ed8bef03ca)) (q (w 0x3415d84350c3e 0x256c12685cd10ea 0x6645ad8d4f00da 0x25944b6891d01ae) (w 0x99402e89330056 0x1b4c37c825e801b 0x155c05f8265001a 0xb9a006c18900be)))))) (q (q (q (q (q (w 0x1c1a6823f0566 0x17e075884a80bb 0x1f2a05fc19b01b1 0x23aa06bc82d0fa6) (w 0x2844a440d9870a 0x626009806a8143 0xca20ccc33d119d 0x1b408d41a387ea)) (q (w 0x340dd806a83cb 0x88e0098930843b 0x229441681b51901 0x2fac3cf828d052e) (w 0x6d6286852d004a 0x39e29b80e70ae9 0x124734423f8366 0x2dc057827d0436))) (q (q (w 0x270c03d80670236 0x9429685330366 0x344a784c3047e 0xa2413d4049843a) (w 0x1a8c4c38328815f 0x1db431189b3141a 0x2bc47c836d17d6 0x1244168197052e)) (q (w 0x25dc1f380050686 0x25a42868535004a 0x21cc0d9813f1232 0x130c006894f047e) (w 0x337c4b14005843a 0xa2400f80ae804b 0x12ac29581a2803f 0x9430e8ec30c96)))) (q (q (q (w 0x1db43b989b30fae 0x20b40cb829706da 0xd0c37b86b51b36 0x4fc48c89690da6) (w 0x10cc2bb823f10e6 0x6cc26180050aea 0x9610e800d129e 0x20b40cb8ea103e1)) (q (w 0x25dc49081811b36 0x1400f88f9004a 0x130c0d9823f10e6 0x16006821d129e) (w 0x7e4ba84dd0445 0xd0c0c9850d1665 0x24c2012c53710e6 0x12606680d5112e))) (q (q (w 0x49a057c1ad0641 0x26cc4ce896303fa 0x39d4588876d0caa 0x23e405788730686) (w 0x20b2057c123078a 0x63c0ce85750896 0x130c0248025015e 0x8744a7800510a2)) (q (w 0x14428801f001a 0x126006821d129e 0x1244bb8093003d 0x8744a7800510a2) (w 0x4e2002c4c3001a 0x26cc11c400d8c3a 0x85404a401f951e 0x24e312832e8093))))) (q (q (q (q (w 0x11545a68a6b0259 0x4b6622837a824f 0x4e64de81231009 0x68e4de812306f5) (w 0x1fca10ac007097d 0x1c1bf421d800e 0x8e600388868447 0xd3211fc0070cf1)) (q (w 0x1c7a7424d800e 0x9ce0038f4c84bf 0x1f5213bc0071815 0x1c127427b800e) (w 0x8260038208849f 0x3012114c0070451 0x1c18d427d800e 0xabe0038a408557))) (q (q (w 0x4ca154c0070551 0x1c0fc4133800e 0x641f98074800f 0xda40a3814b060a) (w 0xa5c148876f0e2a 0x2054014898916a6 0x664ba8969113e 0x7a203ac0df0301)) (q (w 0x25f20a5c1990eda 0x25d443985ff063e 0x52c4bb802d18d6 0x14004816712b2) (w 0x47c0c6402d92c6 0x152437681471bf2 0x21cc35383310e2a 0x6458889770eb2)))) (q (q (q (w 0x35410c8ef503e2 0x1204151802d1262 0xd8a016c1a1000a 0x47e30e813b0fa2) (w 0x4ee12981d90b45 0x25640fa838b00ba 0x47c2e585cd054e 0x31140d58805105a)) (q (w 0x1b401b88731376 0xd5c04a411f8512 0x151415c40958a92 0x1f422380b0828f) (w 0x9840a38805013e 0x8dc11680950372 0x19fc08f89770552 0xa2415b80070232))) (q (q (w 0xb447c896300da 0x21ca003c851129e 0x29744bb803718b6 0xeac036826d0322) (w 0x20b2003c94f000e 0x6740128e3d18e2 0x8341e28975137a 0xb6009893101aa)) (q (w 0x163c25387790e91 0x25dc19a897518fa 0x142408d0d005a 0x2644151855712d2) (w 0x3bd459088010ea2 0x214400380131262 0x2a344be8872805b 0x1dbc01689630756))))))) (q (q (q (q (q (q (w 0x4c4988ef514c2 0x2ba016c851000e 0x9471e8575031e 0x21cc0d686b2804b) (w 0x267456883430a1a 0x6bc34e87f51366 0x1b4c01289750dee 0xcc4766402581aa)) (q (w 0x6dc0248959105a 0xbc4144826b031e 0xf4419a89750a6a 0xe342228bf304f6) (w 0x68c5078921029e 0x144b1802512ee 0x11144de80131262 0xb447c82630346))) (q (q (w 0x2003c851000e 0x615180cf01a6 0x46c08b80db0301 0xabc0ad89a0804b) (w 0x36ec65a880501b6 0x6944dd8af5022a 0x12601b8872805b 0x23e41068975005a)) (q (w 0x1bec003806d058a 0x1c32016c94f12ee 0x29405183d3002e 0x7bc07d81710a26) (w 0x2d9416e82c70ac2 0x1dd44c887210f5e 0x266c21d876d0ee6 0xcec0cd82a3052e)))) (q (q (q (w 0xbec10d80b6802f 0x824223807b03ca 0xf9c00b882d0362 0x140a38237100a) (w 0x23e403689691232 0x40c4398007058a 0x258c0168007058a 0x297462d4017929e)) (q (w 0x1c9c6dd80db055e 0x2012016c007034a 0x4e203ec147046e 0x2560d98537026e) (w 0x86c0cb80411059 0x281c5958a5d036a 0x36c67d82af0616 0x7940368dbb0e4e))) (q (q (w 0xd6447c833b0366 0x1c00b809510e6 0x4cc4bb89630c3a 0x1e00380170366) (w 0xdc4a78c9d0f3d 0xf3c4bb802d10e6 0x9b4036819104c6 0x3d2003c0070756)) (q (w 0x10341e540179d3e 0x1060f3836c805b 0x2560d78aaf1de9 0x1a4a04fc067185d) (w 0x28e01586f309c2 0x19cc17a81bb0df1 0x29612b82650d2a 0xe0c0e6804b0535))))) (q (q (q (q (w 0x1b43458d7b015f 0x2b340f840b18bfe 0x21d447d80fb8336 0x2944339806d072a) (w 0x95c13286950cc2 0x23c2081c0a50532 0x21b207dc86b01f6 0x1ee405888f300fe)) (q (w 0x1af440087fb0eee 0x3ee03680fb0bfe 0x251c05885ff1721 0xa6408180fb1292) (w 0x198405280a314a2 0x84c12b82650d2a 0x1600280070056 0x259c49582df12c9))) (q (q (w 0xe7c2928088800f 0x197423f40898d3a 0x2963cf82348147 0x15fc0fe82670b85) (w 0x3ee38b836e8163 0x27204cc3a90131 0x2f5c1d782030cda 0x2d1408c80df1236)) (q (w 0x40e0c08112813b 0x20630786110101 0x62c06f80ef0305 0xa8c04d40ef9bca) (w 0x3ac468409b867a 0x256404d885109fe 0x25a448c86fb0012 0x2b144bb85170aae)))) (q (q (q (w 0x250419689750e62 0x157c6f54113800a 0xcf4089869d16c2 0x144a089770a2e) (w 0x6945a681028227 0x452081c0eb0512 0x24c45a680eb1da6 0x2a5c402411f834a)) (q (w 0x351c4ba81dd18ae 0x2a54198817f02f2 0x246c0fd809905d6 0x8f408c811b01be) (w 0x24c428b828900da 0x21cc00289410936 0x44c47c8977006e 0x214408f80488133))) (q (q (w 0x44c47c849b0132 0x126002894112ee 0x298435b8d1f12dd 0x1cf43a7876f01fe) (w 0x143c15181a11ebe 0x34c16440998a2a 0x143c15180990e9e 0x9b44b140998a2a)) (q (w 0x33c005889d01a7 0x173411d40ff839a 0x29cc07d8217039e 0x3ba089c3330546) (w 0x44c14b882d0356 0x156c30086b70662 0x143428a8099090e 0x23e44a089691232)))))) (q (q (q (q (q (w 0x3be0048959000a 0xd437f871b009d 0x33c4158145014e 0x1c843d782bf0ac2) (w 0x1dcc3ba81d114c2 0x10ec1b78a730ede 0x1ed201ac2a3052e 0xcc405a818b088e)) (q (w 0x3345c28b11011a 0x1247088e4904e6 0x118c39881ab0546 0xafc0668de4809f) (w 0xa341b7876f14c2 0x20b403682a3009e 0x7ac14680fe809f 0xdbc57882bf0582))) (q (q (w 0x1d9c59081071bfe 0x227c0e488010eee 0x13c4ba84d70bfe 0x25a448c80ef006a) (w 0x23e415180051282 0x13e036800912b2 0x3ac053c1a50e4d 0xb32027c04f10a2)) (q (w 0x250402788730676 0x13e47c82a3000a 0x3be6a88b850239 0x68442880eb0e4d) (w 0x24c2027c04f031e 0x250402780ff8936 0x8f415a404f800a 0x13c02481078512)))) (q (q (q (w 0x144a0851910e6 0x44e002894101fe 0xba412c82550505 0x2e1413081fb00a6) (w 0xa2403681190552 0xbac0fd8b8480a7 0x15208ec28904d2 0x392408c8b8508ea)) (q (w 0x14e144806d00a6 0x41c0298f610371 0x14e03682890236 0x2d7c34f84510961) (w 0xcfc3a684371882 0x39d464d82c70ac2 0x1fd43ff87770f5e 0x135c0e4889f1002))) (q (q (w 0x1547b0885080ab 0x144a089691232 0x63c08388730226 0x17fc03682890236) (w 0x124027805312ea 0x3fc00489590aae 0x2e12024c0051282 0x2012027c11905de)) (q (w 0x6b41f18ddf0022 0x20b4046806480a7 0x2e14230828d052e 0x13c41398b45019a) (w 0x118c02986f70e62 0x21440348873035a 0x1244a780051282 0x254196405392ee))))) (q (q (q (q (w 0x25dc03680531262 0x214447c80051282 0x3340de876e80a7 0x31c441687270242) (w 0x23e40348873035a 0x25642ff80051282 0x156024894f0282 0x32643c48b850e4d)) (q (w 0x1c044ba853d00aa 0x21440348873035a 0x253c002894111f2 0x27a02ac04900a6) (w 0x6744ac882d04d6 0xa400c85ff0706 0x24c406a84dd0eaa 0x14c380897500aa))) (q (q (w 0x21440348873035a 0xa8c024894f1282 0xd9a00cc00511f2 0x4a408a4029852e) (w 0x253c322893080a7 0x76418040558092 0xcc413b804706ce 0x14f40608187030a)) (q (w 0x29843b7830912ee 0x1c9c0668cfb1c4a 0x1244a781b304d6 0x640368055065a) (w 0x11e002894111f2 0x366c19880291059 0x1af406084c3030e 0x25dc3b788010a7a)))) (q (q (q (w 0x389418481bd1642 0x6cc47c8727019a 0x25642ff8049129e 0x1b402a832d008e) (w 0xa600289410032 0xe4435e802d0d75 0x1ec3cc8d9b0986 0xa341488977016e)) (q (w 0x20b41b38c1b0896 0x65c4ca876d101a 0x165c3af89910ece 0xa44398bc50676) (w 0x6cc0368055065a 0x144a089190032 0x6647c8049129e 0x3a5c014c0750235))) (q (q (w 0x11e144802d835a 0x25d44b184f10139 0x63c43980ad17ea 0x46c0db882d052e) (w 0x19bc444825080ab 0x504278888f0de2 0x130c6b7892e80cb 0x198c1b58ecd0ede)) (q (w 0xbac17485cb0662 0x2e140fd82ef152a 0x1b408d818f0232 0x25d42ff82970512) (w 0x20b402a897700ca 0x11c08d8959036e 0xa2400289410282 0x64024894f00da)))))))) (q (q (q (q (q (q (q (w 0x11bc1988bfe80ab 0x1961c188e707de 0x258a03ac26b0275 0x2a3c0fe8071040e) (w 0x20043fa82eb0e66 0x3b3435e8331067e 0x19403a89590bfe 0x464416867f052e)) (q (w 0x25a448c82a91d66 0xcb426e80d5089e 0x21cc02889770326 0x2144144806d1392) (w 0x64024894f06b2 0x15449880051282 0x1260c9812e8033 0x6ac033825701dd))) (q (q (w 0x196002805a80ab 0x18040ac828d01f5 0x95c132806d086e 0x244ae85cd0132) (w 0x25c447e8935004e 0x4c4196851712ce 0x26c4aa40278056 0x257c10089670012)) (q (w 0x640158131000a 0x21dc02a883080e3 0x1c44b24055926a 0x7a2038c0190056) (w 0x1ee30e833d17d2 0x154004803512b9 0x64034807b126a 0xcb4038813100ca)))) (q (q (q (w 0xd60328019004e 0xd043e881750f79 0x206c5f68363066e 0x46c5c281ab0066) (w 0x217c12b806d0232 0x7042e684d9006e 0x23f447988eb0c3a 0xcb4015803511ea)) (q (w 0x68400c8065004e 0x2a45ad82e0804f 0x64002826513be 0x841c24027804e) (w 0x9c00c832d0043 0x2bc644402780ca 0x95c03689290c2e 0xac105892b0426))) (q (q (w 0x126c00c826509ae 0x82013c065004e 0x9c03280190936 0x2d5c24d88428043) (w 0x14422826504ae 0x8603580210032 0x82013c6f501f1 0x2722010c0190376)) (q (w 0x6ec00c403580da 0x196105801880ab 0x92038c2570e5d 0x2fc43281a504ae) (w 0x4fc00c838511d6 0x16c24d80650042 0x1602a800500d6 0x259200cc0c503e5))))) (q (q (q (q (w 0x25c42240218d62 0x5b4183402590a6 0x1fbc15286a5068e 0x15634e87e31366) (w 0x1962d780f50b61 0x236476800f11f9 0x2664b3800f1275 0x26e4bc800f1285)) (q (w 0x276433800f10ed 0x27e49b800f12a5 0x882021c04311f5 0xcf470a8a0d02de) (w 0x1f8c4d987ef0ece 0x3122057c0050d12 0x2bc08540b78196 0x50c7128af1018a))) (q (q (w 0x2be34e833d1c2a 0x212a05fc57d0629 0x196a050c9650142 0x2c843f282bd0b0a) (w 0x1dfc49a40c18fde 0x2c12065c94510aa 0x330200cc33d0032 0x3ee64e80ef8f3e)) (q (w 0x41e4ae800f1271 0x44e133857f07bd 0x47e49482cb11d5 0x12340f5850d0bed) (w 0x1fbc3b3833d160a 0x292090c7e31366 0x8c07940a59486 0x1b6c328802e81e7)))) (q (q (q (w 0xcf40ef8dcd0396 0x2b6c31383a2805f 0x1cfc3a5877d00ca 0x4c49a41298456) (w 0x21a099c00f12a6 0x22c13881570e3a 0x5ac12e879f0ae6 0x53450987d90de2)) (q (w 0x25c33e8077128a 0x1409980f30dd2 0xd2c008833880ef 0x215400788448023) (w 0x22e0118934810f 0x28c041812b06f5 0x6a427982710482 0x1f8c19b801e8147))) (q (q (w 0x247c05f84cb09be 0x142e789170d12 0x28c424401f8d3a 0x8e463d40a390d6) (w 0x2fe72784e90a86 0x6f2095c0b7005d 0x4de2ff8589019a 0xed209cc49f0009)) (q (w 0x98c49c413b937a 0x4fe00285d30fba 0x1b40118903044d 0xb2c213806b0282) (w 0xa2400281fd0162 0x68c3cf8ade8283 0x252449d806d0246 0x4fe2e5813f0282)))))) (q (q (q (q (q (w 0x1cc2e1861b038d 0x1b407d407383d6 0x174c2e58ed71272 0x78442240fb800a) (w 0x249403680950612 0x1400480230692 0x18fc0e38018812b 0x11844c889b30522)) (q (w 0x3bd406a87511d7e 0x31476080728033 0x26444d9876f160a 0x1ce19e875114c2) (w 0x3561d3843f079d 0x2041dc86c10b7d 0x58c11881130f16 0x2bc471681cd02ca))) (q (q (w 0x13e40d9867b0546 0x15fc03985c10192 0x8c1a488ed127a 0x1aa433d80050012) (w 0x132039c0fd06f6 0x53c1d783110c42 0x7ac6dd872701b6 0x1b40028687160a)) (q (w 0x211406a8072809b 0xd2404a89430032 0x240368023124a 0x172c49e806b11da) (w 0x54407d8005027e 0x6cc0ca407381f6 0x64050884b0612 0x2644a4895f0d0e)))) (q (q (q (w 0x24495813f11e6 0x1cc00285d312aa 0x1ce12488668033 0x43c1248001057d) (w 0xcf406282a31642 0x1434487ef0ece 0x2561468eae8103 0x326036826d01dd)) (q (w 0xd0c1738c1710d9 0x263c05040db8662 0x3acc41480db0812 0x36e00286890512) (w 0x23cc05780810141 0x1d9c590899501b6 0x6434487ef0fca 0x36e002809912be))) (q (q (w 0x11c492832705d1 0x1fbc590824910ce 0x3be14480050d12 0x7f407783591089) (w 0x35402640ef80d6 0x1b413681b3009b 0x3bc4768081108a 0x1b4c34487ef0ece)) (q (w 0x36f206ac00500d6 0x3ee00280ef826e 0x1c740ff82ed0119 0x3340758b85122a) (w 0x2a64474866f04ba 0x250c6e886f1111e 0x2514011893901f6 0x24ec035800501aa))))) (q (q (q (q (w 0x327406440d58032 0x35406dc0db0193 0x99c0a040d580d6 0x1b4c036804c81d7) (w 0x99c04088450366 0x1434487ef0ece 0x24ec07588ed0032 0x24011401981aa)) (q (w 0x3540028019128a 0xfc200cc06b01b6 0x161c35c880103c6 0x42026c10f10d6) (w 0x1436986870dee 0xa5c3d34011835a 0x3acc023882710d6 0x1461285d30512))) (q (q (w 0xd0c023886a81ab 0x84420485ff1616 0x6403580d50d12 0x141c43a40d5800a) (w 0xa247598047105e 0x35461388fb01b7 0x1400c806b012e 0x1a240268af081ab)) (q (w 0x220c1f280110806 0x6404b806b0d3a 0x1e2008c33d000a 0x31c43a84330a1a) (w 0x1b0c3eb8b0518ba 0x1fac3b383f11366 0x256c34487ef0fc6 0x35419e8011184e)))) (q (q (q (w 0x1b4c08786870dee 0x640358005012e 0x219425183c28023 0x7f44e48359044e) (w 0x9b403680050512 0xfc424380c6809b 0x134021833d1c2a 0x1d9c4ca89b318ea)) (q (w 0x1a243f787e50fc6 0x1ac24e8481021e 0x24a461480050032 0x1400c849d0022) (w 0x13618680048023 0x10c4788c2501dd 0x89a03cc0050902 0x1b4136811b012a))) (q (q (w 0x1340fe8289000a 0x1e943b7879a809b 0x38940ff83af14c2 0x274408a80cd170a) (w 0x1b42e981ad014a 0x37642d44095800a 0x13cc348882718e2 0x1a42cb89d1032e)) (q (w 0x308c036809510d6 0x13403c85cb0ba6 0x256002849d0116 0x6b4002806d1d45) (w 0x3567178004814b 0x13403c80950149 0x1ac24e80110116 0x21d2052c0050032))))))) (q (q (q (q (q (q (w 0x207c052886b026e 0x1a243f787e50ece 0x13403c82a3012a 0x1274008808b012e) (w 0x4600c806b000a 0xa408b404d8012 0x109c481829c8053 0x47c14481fd0162)) (q (w 0x8c133858301ee 0x1a44324095800a 0x12040d981ad0786 0xd82034c005093a) (w 0x3afc6f389911366 0x24d43438727019a 0x1a415182d7125a 0x12742408011012a))) (q (q (w 0x14026802300d6 0x1f7472640118032 0x3acc08d8829031e 0x14008806b0512) (w 0x1f74018404d80da 0x8422f804d11e6 0x255400280190902 0x4422f80090022)) (q (w 0x4600c8481000a 0x23b414481fd054d 0x136036826d1c8a 0x1a640d81ab0ad9) (w 0x16ac008849f0099 0x127c008404d800a 0x1fc0084095800a 0xaf408582be80ff)))) (q (q (q (w 0x161c2ae8110814b 0x379441140b184b6 0x1f8448a8297019a 0x2449c80050ba6) (w 0x174c54140eb8342 0x16ac00880eb013a 0x2449c8005009a 0x33ac04140eb9c8a)) (q (w 0x21c34886ab0cd6 0x2514136800501d6 0x174c01840eb9c8a 0x13449c80eb1286) (w 0x127c7228009000a 0xc600285ab0022 0x1db401d89910001 0x7a435b8aad078a))) (q (q (w 0xa8c08781a1006e 0xe40a44001867a 0x362c33580830446 0x9434886ab16d2) (w 0x1a2201cc0051286 0x102420182bd0162 0x4449c80010072 0x2400282a30b56)) (q (w 0xc419e826d1c8a 0x44002849f009a 0x155c4c140318b56 0x1401885ab0022) (w 0x8c25089348073 0x1a242508c288077 0xc401d404d8242 0x13400285ab0022))))) (q (q (q (q (w 0xe40a8826d0756 0x1401885ab0022 0x1364dd812c8077 0x98c041c4a111d5) (w 0x44018803b0072 0x28a018c0050b56 0x1c9a01cc00905f2 0x1416b8687031e)) (q (w 0xda4121889c8077 0xe4067803b0fc2 0x2f145788c730036 0x1ddc3b38b21132a) (w 0x35448a87ef0fca 0x254151810f0d12 0x1ac3ee8005012e 0x1400480310272))) (q (q (w 0x4e41ae806a8037 0x1d9c5e288750073 0xc5c34480d50fde 0xb5c01886870036) (w 0x3ba01dc005012e 0x26400481070b9e 0x25600280310076 0xa8c68f810f0541)) (q (w 0x219c0cd80588147 0x1dc051802504be 0x24f423180951286 0x1d9c01e8b210eee) (w 0x1f8c547857d0fde 0x2408385cf0d12 0xc401d80990546 0x2403c8025800a)))) (q (q (q (w 0x16614b8e068077 0x1ddc02c81370f35 0x1a243f087ef0fca 0x3acc014818f0012) (w 0x1409c806b0512 0x1401887dd0076 0x1b4027403b8012 0x3934417404f8512)) (q (w 0x63c09c806b1d66 0xc5c02182890052 0x25c01280310076 0x6ac08e403b800a) (w 0x37fc14b83311046 0x155c7b088450fc2 0x1ddc09b894300ee 0x63c34487ef0fca))) (q (q (w 0x13c01481070b96 0xc4231800900da 0xec4768289000a 0x6c03c4025804a) (w 0x35401c401b8012 0x1d9c48888750d0e 0x25c02186890fde 0xc400d8317000a)) (q (w 0x6e0028097004a 0x132c29089b30da9 0xa4c19b87e30c12 0x1a241088917051e) (w 0x1a7408787e1123e 0x20444358c79000a 0x11c097886f1066 0x4403583591d66)))))) (q (q (q (q (q (w 0x24014818f0272 0xa2401280050062 0x36c03540398036 0xc5c00d80250272) (w 0x1404b80310072 0x30420c80bc8037 0x245475e8c430c12 0x24e42e786890422)) (q (w 0x118c151833d0012 0xe6002869d127a 0x248c43381031089 0x24e40c785cf003e) (w 0x23b414480090052 0x94002810f0072 0xc400d893b127a 0x2dc30e802e803f))) (q (q (w 0x2a3c59087770b9e 0x26cc3f7876702ba 0x24ec01282a30fc6 0x2449c81530fd6) (w 0x1400d801f1286 0x37c0a740258062 0xbac11e811903f6 0x63c036891f0662)) (q (w 0x9402182890052 0x2449c85cf003e 0xc400d893b000a 0x6c02283248037) (w 0x3da00fc0050062 0x6c09c8011041a 0x2412008c005003e 0x12012c7970916)))) (q (q (q (w 0x8402185d10bf6 0x7c00280310022 0xa6250806a8023 0x27241e1804910c9) (w 0x1ac24e806d06b2 0xa2400d80050272 0x1e42017c01f0022 0xd644e483c305e6)) (q (w 0x8409c86e900da 0xc4002802f0152 0x7c00882890036 0x2514106893a8023) (w 0x6c0028031008a 0x2fe43a6401f8022 0xd0c49181c300aa 0x1ddc002869d021e))) (q (q (w 0xbe3f289950fde 0xf0c43384dd15ad 0x24dc03683591392 0x1144a289250942) (w 0xa2400280310036 0x7e008801f11da 0x2c8454789b30255 0x7b43f787e30eee)) (q (w 0x91430e87630d12 0x4449d8045128a 0x6c00f80a90062 0x1cc1e14039800a) (w 0x1b41ac82451392 0xe402182891306 0x140188045128a 0x6c00f80a90022))))) (q (q (q (q (w 0x26c05180ca8023 0x41c2be8137007a 0x25c423184810012 0x3c71280cd0546) (w 0x259c0468133000a 0x1d9c3bb87e50902 0x1f8c54787ef1642 0x14018800f0d12)) (q (w 0x214a00dc01108c6 0x1a1c06a8875014e 0x1400884810102 0x334034401f8036) (w 0x1434382050526 0x2e1401981288073 0x1ad405781c48067 0x26543f78b210ece))) (q (q (w 0x1f8c4d981df0fca 0x44240801b0d12 0x1504503403b800a 0x26ec05f8dad170a) (w 0x7c5ac819f1066 0x20401d84551642 0x1a2400d87ef0902 0x1fa00fc011000a)) (q (w 0x1fbc3bb801f05b6 0x14008801b0d12 0xe401980be803f 0x27641b7885f066e) (w 0x20f40d080371bfe 0x7045ac8c570afa 0xec00f88f311f6 0x1fbc3bb848103be)))) (q (q (q (w 0x1a243f189b3151e 0x4422a80050062 0xbc75e401b8036 0x1ae435d83f50686) (w 0x1f944ca80050d3a 0x4400d8188803f 0xa8c25080a48037 0x385459084810102)) (q (w 0xcf43f78767018a 0x20c00280110d12 0x12017c0050036 0xbc49a80338942) (w 0x1400d8011001e 0xe60cc87e2805f 0x64002803b8d12 0xf60088481005e))) (q (q (w 0x3d46cd88811035 0x2e47608e9f0a1a 0x13e430e8ec3120a 0x1ddc1248343107a) (w 0x1f8c4d981df0fde 0x1400884810d12 0x10cc14b8a3a808b 0xaac63885751036)) (q (w 0x217c54681ad0a6e 0x1a243f587d7008a 0x23bc2408019000a 0xbc01e88fb0022) (w 0x1a1c7178726807b 0x6cc0028481011a 0x6c49a8ef5010e 0x3c34487ef1642))))))))) (q (q (q (q (q (q (q (w 0xf4017809f011a 0xf600280110902 0x130c42f884f01cd 0x23bc48b801f05b2) (w 0x1d9c057831311d6 0x1f944ca87ef1642 0x1434487e31366 0x6c00884810032)) (q (w 0x265401e8835005e 0x7e00286890fca 0x1f943bb8381007d 0x2c8471280d10ece) (w 0xfe00286890fde 0x88429b833100a5 0x3340d9803f013a 0x27c77a8e25010e))) (q (q (w 0xf400f8935011a 0x2c8400d802f0032 0x120434487ef0ece 0x6e0028011001e) (w 0x24aa00fc5d10009 0xcc00f89650c82 0x120400080110062 0x6200fc01b0022)) (q (w 0x1400d80198ba2 0x7e00f80110902 0x1400884810031 0x1400f89808033) (w 0x29200fc01b0062 0x16b42a98c190e32 0xbe19e82a303de 0x17c0d282ff0009)))) (q (q (q (w 0xbc003886d1096 0xb7c56380370002 0xc4008800f0902 0x7c35a801b000a) (w 0xc44c0801b0032 0x259a000c01b000a 0x6c00080078ba2 0x14008800f0062)) (q (w 0xb9c59082868003 0x247c34483310fde 0xbc408c818f019a 0x4144800500da) (w 0x1341c580748033 0xdc69c87dd00ba 0x1403682a703ea 0x4400082890062))) (q (q (w 0x603580190b96 0x1e7c1e8838b0fb9 0x172c018806d0346 0x400280110246) (w 0x3c00c80070032 0x600880050062 0x10ac2cf89e10735 0x391411784b90466)) (q (w 0x75a001c3ab0006 0x3c413740058002 0x414540078002 0x53c0308278801f) (w 0x297405587be8023 0x7540258c69079e 0x1b4140801102b2 0xb4c0b4815104d6))))) (q (q (q (q (w 0x3c2ab800102be 0x3fc24f8019800a 0x6610980190012 0x37200dc32d0211) (w 0x4076401f8002 0xc600081d2805f 0xb42019c001059d 0x416940378002)) (q (w 0xfe00082ac807b 0x28ba022c0010fed 0x419540478002 0x13e0008a328097) (w 0x852029c00114a5 0x407040558002 0x17600086de80b3 0x18e202fc0010c6d))) (q (q (w 0x411f40618002 0x1ce000868480d3 0x28da03ac0010981 0x42f540778002) (w 0x1fe00080e480f3 0x1caa040c0010e51 0x407840838002 0x25e000875a812b)) (q (w 0x8a204cc00102f9 0x4387409b8002 0x296000872c8147 0x57a053c00101d1) (w 0x40bd40ab8002 0x2c600081da815f 0x18a00ac0010029 0x403740638002)))) (q (q (q (w 0x2de000868280df 0x2ea05ec00102d1 0x406140bb8002 0x3060008124817f) (w 0x582061c00106a1 0x417e40c58002 0x33600083528197 0x42000c0010449)) (q (w 0x3c05e826b027a 0x1aa008c0ab007a 0x64c59c40cf8032 0x4406740d189ba) (w 0x33c36980d58276 0x3761ca897481b7 0x7ac08281931701 0x5640ea8865051a))) (q (q (w 0x1b419e83c31392 0x2494055800f0182 0x1206fc00904d6 0x36c06780df093a) (w 0x24109893081bf 0x396007803481c3 0x3443e640e790e6 0xcb410980e70182)) (q (w 0x38406d800900b6 0x2b12067c0cf01be 0x79206dc0a90036 0x22c49840df8366) (w 0x35601180d48117 0x253a070c0050012 0x368c00840e9813e 0x3a400280e112ee)))))) (q (q (q (q (q (w 0x26545ee40058032 0x12008c76f0caa 0x7ac24c4005819e 0x7540ac833b0326) (w 0x30403681050f9a 0x9ac24080e7001e 0x22c24e894f0156 0x140048019019e)) (q (w 0x33e0ce8ad2800b 0xdb2002c2130009 0x2c7a070c33b0326 0xcb4082897d0022) (w 0x84c06a88f88023 0x24002801911de 0x241400b80b88033 0x23e200bc9b30c3a))) (q (q (w 0x2400c80f70426 0x2f40a74005800a 0xa24055803d00e6 0x260c4984009800a) (w 0xb54127821e8033 0xfc004805703f6 0x1405d82890156 0x266ca8850800b)) (q (w 0xf605480f301b5 0x9d2000c0010099 0x2540a7847b0c7a 0x1b4c01b805f14d6) (w 0x1740a7405788aa 0x329a02ec0370102 0x9f40938a6b00d2 0x115401b8c451aca)))) (q (q (q (w 0x7ec02a805c80bf 0x31412682eb03ea 0x9a202ec289007e 0x60008095001e) (w 0x18422a8de309d5 0x4040f940018002 0x355475480c7052a 0x147c57188a901c6)) (q (w 0x1fbc3b38777067a 0x1a634487e31366 0x20840d5800f03c9 0xcf43f787771336) (w 0x30a403488650d12 0x24c4002892d11d6 0x14c0f240018002 0x24f403488670356))) (q (q (w 0x1fbc3bb899b1046 0xcf449c85d30d12 0x44768941000a 0x17c02b400180d6) (w 0x98c49540538002 0x30a434487e30172 0xba40f580790662 0x24c4002803f0512)) (q (w 0x219a029c00100a6 0x31d4573809900ba 0x26543f78777002a 0x24e42e986890fca) (w 0x14c4928941000a 0x29c0d340018002 0xa4000405380b2 0x2144029887280af))))) (q (q (q (q (w 0x14e0c781a10336 0x1b2a02cc0a70231 0xabc62384b9021a 0x17600780bf015e) (w 0x9b400184390015 0x3b7c142896303d6 0x12c02e805500f6 0x21440dc80d10132)) (q (w 0x3c03681e500b2 0x14c23188730a3e 0xe36986fb129e 0xa5c672804101a5) (w 0x7c017882d055e 0x1b40f281190356 0x118c0018005001e 0xe4a78053067a))) (q (q (w 0x2c4026841702b1 0x33941e78a5d00b2 0x1b44b181e50756 0xc2e585cd001e) (w 0x144ac88f908c6 0x53a001c0570002 0x46400f800b805e 0x106066828900da)) (q (w 0xa24041809b092d 0xfc2cd404b8066 0x269c0208002809b 0x6065800108c6) (w 0x24c2001c0050be9 0x25417b4057893e 0x15c02ec00f00b3 0x256a02bc001065a)))) (q (q (q (w 0x17e00289590a06 0x17fc28b833d0221 0xe02b80010006 0xdc24f806f11f1) (w 0x62001c0030002 0xc00cc4810936 0x1b41e740038002 0x82c001403784ca)) (q (w 0x1be407c800280af 0x3b6c43c40698d6a 0x20240ea87c50162 0x4d46a9806d03d6) (w 0x95c4948517067a 0x1a1c00d875704ca 0x15c00084810006 0xc00d80d9000a))) (q (q (w 0x1a402b80010902 0x21aa000c06b0da6 0x1cbc42480491d2e 0x1404a8001001e) (w 0x29e45d4814e8007 0x25c6238055005e 0x1d4061809b0096 0x130c030401b816e)) (q (w 0x3440c989311672 0x394060887310a2 0x37c00440498002 0x1c144804d1262) (w 0x436988f9002a 0x265c2821c800f 0x282025c0c10001 0x174c34480390192))))))) (q (q (q (q (q (q (w 0x21244228851107a 0x1400085570096 0x25642e8803a809b 0x208a01dc0051272) (w 0x1a2454280391d66 0x1db202bc5cd0002 0x20b414b80e10332 0x15c02d81e5036e)) (q (w 0x17340c983430002 0x3244aa403b8076 0x20a202bc0051272 0x3240db8963150a) (w 0x16a030c00103ca 0x1861a180611246 0x174c02d80c912c5 0x15e000805700c2))) (q (q (w 0x79454281b71035 0x16ac01d88f91ab2 0x64c1a1800100ae 0xee026800f000a) (w 0xe443680c90001 0x21cc42f85d30d12 0x1401d886b10ce 0xe407280008073)) (q (w 0x245c3e3891e8073 0x1f7201dc0011d7a 0x14000803b0192 0x1b4c35a86f70092) (w 0x174c0594049867a 0x12449c805b0bfe 0x1436980390d6a 0x1362e982108093)))) (q (q (q (w 0x1447888f91616 0x6a01cc0390092 0xa2401980010da6 0x318448080168037) (w 0x2724433834300ae 0xb5c2d9801500da 0x1ddc00080390512 0x2a3c3f287b70fde)) (q (w 0x1a243f587d70fc6 0x6c00289390ba6 0xe400d805b0072 0x1c186803a802f) (w 0x1416b80790662 0xe400b86f70132 0x3612003c0cb0da6 0x21244aa8929067a))) (q (q (w 0x5e002869d11e2 0x2c5c3188ea70125 0x1dbc4d989951832 0x6e2ff869d0eda) (w 0x24046308e9f00c9 0x1f943db861d0afa 0x1f5c3f189b3151e 0xc201cc6890fd6)) (q (w 0x1f8a018c7090e72 0x1a2418c833d004a 0x17c30e85d3000e 0x9634380070902) (w 0x1a243f787770071 0x17c2e98155002a 0x120401280430d0e 0x39427e4015800e))))) (q (q (q (q (w 0x1b0c00380010132 0x17c2e986890fc6 0x9634380070902 0xa2401cc1fd05d1) (w 0x840128043007e 0x560038481002a 0x1c24e80031251 0x132001c005002a)) (q (w 0xe00180150bfe 0x6dc04880670169 0x5dc1468827010a 0x64c0828a710496) (w 0xb4424886b0a52 0x1ddc0038071014a 0x5cc65b880d0e6e 0x255400082571dfe))) (q (q (w 0xcf400189590056 0x5600288f1000a 0x6dc1368c131059 0x14a40c9811708da) (w 0x1fc439827b0012 0x294016804504e2 0x23e4428833d009e 0x1c0078eff0146)) (q (w 0x427884630006 0x1e3400e87028013 0x10f4317868b0b1a 0xa5c1f487670f6e) (w 0x2a7c006880d100e 0x42ab833d1b9a 0x187404485ff0d3a 0x1c57d83a10afa)))) (q (q (q (w 0x1b42448036801b 0x3447c89ed008e 0x118c0988afb073a 0x155c00480dd002a) (w 0x76001800f0002 0xac01680ad10d9 0x42ab80dd000e 0x23e2010c003001e)) (q (w 0x1c01688731212 0x155c00480dd002a 0x96001800f0002 0x9401085cd0039) (w 0x32004c009002a 0x9c498400d8b9a 0x42ab832d01ba 0x39a00ac003000e))) (q (q (w 0x24c402587cd00a2 0xc00384810002 0x1d1c172401d8012 0x6c02880cf1052) (w 0x34158892b1096 0x3c0038001067a 0x3601580150006 0xd0419b829501e9)) (q (w 0x2bec2ed83450f82 0x5c00688f511e6 0x5400e802b0096 0x18c004c0090262) (w 0x374196893109e2 0x1c00180010aae 0x1c29485dc801b 0x140018959001a)))))) (q (q (q (q (q (w 0x6001800101ce 0x4003c03912c5 0x24144803f0006 0x1cbc42440018196) (w 0xcec24f8e6d128e 0x14083895d0046 0xd42dc40038002 0x3c3ee800310d6)) (q (w 0x144ac81070b56 0xe00288f10002 0xbda004c0950231 0x118c027800d801e) (w 0x7940db8028802b 0x8c007830f1062 0x173c045832d011a 0x5e000805d0006))) (q (q (w 0x5c43b80e50051 0x402e808b0046 0x7dc04789e4802f 0x56c0df86cd00aa) (w 0xabc0a784470792 0x29c00f802f0372 0xcd4036807d0232 0x25dc007803303ca)) (q (w 0x2a00dc001000a 0x281c036811904ea 0x5c4bb801b0a92 0x174045803d001e) (w 0x22a005c0010132 0x5e000805d0942 0x21c54180350139 0x27c000800f0182)))) (q (q (q (w 0xc2e7808d002e 0x83c06b40178002 0xc200dc5ff0362 0x11ac3a08aa9048e) (w 0x1a2c6bd838708ca 0x1ccc54787b904fe 0x1af440087f50ff6 0x25a42be801b10a2)) (q (w 0x2c2ff84cf11f2 0x2404585cd0006 0xc036805303ca 0x400b8941001e) (w 0x22c26e8ecc8013 0x64c47c833b0026 0x30442880e510e6 0x7940db882d0002))) (q (q (w 0x5c4a0800901d2 0x4001800b001e 0x2c2e783028013 0xc004849d0116) (w 0x2e00a80038002 0x4e00485570032 0x2c045801101cd 0x4c03580c110a2)) (q (w 0x400188f90012 0x32401440038082 0x259c72280010116 0x2600089450006) (w 0x127400080770019 0x16401140098012 0xa7a004c009001e 0x244bb89410006))))) (q (q (w 0x2400a400b8002 0x2c2ab8019001b 0x3b34759882c8023 0xcec42884dd0326) (w 0x23e44ac80e70182 0x1d5c01e8011129e 0x2c2408003001a 0x140008009001e)) (q (w 0xa2401f80068003 0x32c00180090002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h30 h32 h44 h56 h58 h59 h64 h75 h76 h100 h120 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2710907 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3879,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z981,(R u101 Z1937 101),(R u56 Z2765 56)⟩,⟨⟨(R Z296 u69 69),Z3985,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1166 85),Z2170,(R u121 Z2980 121)⟩,⟨⟨Z529,Z4082,Z529,Z529⟩,(R u76 Z1440 76),Z2375,Z3318⟩,⟨Z764,(R u101 (R u65 Z1704 65) 101),Z2537,Z3661⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3907,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1037,(R u101 Z1987 101),(R u56 Z2813 56)⟩,⟨⟨Z353,Z4007,Z353,Z353⟩,Z1235,(R u44 Z2235 44),(R u57 Z3112 57)⟩,⟨⟨Z619,Z4101,Z619,Z619⟩,Z1544,Z2394,Z3395⟩,⟨(R u32 Z793 32),Z1785,Z2589,Z3727⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3948,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1076,(R u100 Z2044 100),(R u56 Z2869 56)⟩,⟨⟨(R u65 Z437 65),(R Z4027 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1312 u28 28) u58 58),Z2325,Z3199⟩,⟨⟨Z678,Z4130,Z678,Z678⟩,(R u32 Z1562 32),Z2421,Z3501⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1856 100),(R Z2641 u123 123),Z3784⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3967,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1128,Z2112,(R u121 Z2933 121)⟩,⟨⟨Z491,Z4047,Z491,Z491⟩,(R (R Z1366 u28 28) u59 59),Z2353,Z3246⟩,⟨⟨Z718,Z4149,Z718,Z718⟩,(R Z1603 u96 96),(R Z2459 u64 64),Z3575⟩,⟨Z928,(R u101 Z1898 101),(R u100 Z2687 100),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,Z988,(R u101 Z1941 101),Z2770⟩,⟨⟨Z309,Z3992,Z309,Z309⟩,(R u85 Z1170 85),(R u44 Z2179 44),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z534 u12 12),Z4086,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u85 Z1475 85),Z2379,Z3323⟩,⟨Z774,(R u100 Z1749 100),Z2560,Z3668⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3911,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1041,(R u101 Z1997 101),Z2824⟩,⟨⟨Z392,Z4013,Z392,Z392⟩,(R u57 Z1248 57),Z2276,(R u121 Z3137 121)⟩,⟨⟨Z645,Z4116,Z645,Z645⟩,(R Z1548 u96 96),Z2401,Z3441⟩,⟨Z807,(R u100 Z1798 100),Z2593,Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3953,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1083 21),Z2052,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u65 Z450 65),(R Z4032 u20 20),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1331,Z2335,Z3206⟩,⟨⟨(R Z695 u30 30),Z4134,(R Z695 u30 30),(R Z695 u30 30)⟩,Z1571,Z2427,Z3521⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u100 Z1866 100) u108 108),(R Z2646 u123 123),Z3792⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3972,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u21 Z1133 21),(R u44 Z2130 44),(R u121 Z2941 121)⟩,⟨⟨(R u76 Z497 76),Z4052,(R u76 Z497 76),(R u76 Z497 76)⟩,(R (R Z1391 u75 75) u123 123),Z2361,(R Z3260 u123 123)⟩,⟨⟨Z723,Z4156,Z723,Z723⟩,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2470,Z3596⟩,⟨Z934,(R u37 Z1906 37),(R Z2695 u120 120),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3897,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1022,(R u37 Z1960 37),Z2797⟩,⟨⟨Z333,Z3998,Z333,Z333⟩,(R u56 (R u32 Z1191 32) 56),(R (R Z2217 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R u76 Z608 76),Z4090,(R u76 Z608 76),(R u76 Z608 76)⟩,(R u85 Z1488 85),Z2385,Z3331⟩,⟨Z779,(R u100 Z1753 100),Z2568,Z3708⟩⟩,⟨⟨⟨Z87,Z3917,Z87,Z87⟩,(R u85 Z1062 85),Z2009,Z2851⟩,⟨⟨Z402,(R Z4017 u20 20),Z402,Z402⟩,(R u121 Z1271 121),Z2299,(R u121 Z3150 121)⟩,⟨⟨Z656,Z4121,Z656,Z656⟩,Z1553,Z2412,Z3456⟩,⟨(R u76 Z814 76),Z1809,(R Z2616 u59 59),Z3763⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3958,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1105 85),(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨⟨Z469,Z4037,Z469,Z469⟩,Z1338,Z2342,Z3210⟩,⟨⟨Z704,Z4139,Z704,Z704⟩,Z1595,Z2432,Z3563⟩,⟨Z903,(R (R u100 Z1870 100) u108 108),(R u56 Z2652 56),Z3826⟩⟩,⟨⟨⟨Z261,Z3976,Z261,Z261⟩,(R u21 Z1143 21),Z2150,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u76 Z501 76),Z4057,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u76 Z1423 76),Z2367,Z3293⟩,⟨⟨Z742,Z4160,Z742,Z742⟩,Z1659,Z2481,Z3616⟩,⟨(R Z957 u20 20),(R u37 Z1911 37),(R u37 (R u21 Z2719 21) 37),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3901,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1030,(R u37 Z1972 37),(R Z2803 u120 120)⟩,⟨⟨Z344,Z4002,Z344,Z344⟩,Z1214,(R (R Z2222 u75 75) u123 123),(R Z3104 u108 108)⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u108 108),Z4097,(R (R u76 (R Z615 u75 75) 76) u108 108),(R (R u76 (R Z615 u75 75) 76) u108 108)⟩,Z1532,Z2389,Z3341⟩,⟨Z786,Z1758,Z2579,Z3719⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3943 u20 20),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1068 85),Z2026,(R Z2856 u120 120)⟩,⟨⟨(R u1 Z408 1),(R Z4023 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1282,(R u101 Z2313 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z668 u69 69),Z4125,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u32 Z1558 32),Z2416,Z3488⟩,⟨(R Z827 u96 96),(R u100 Z1845 100),(R Z2620 u59 59),Z3778⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3962,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u85 Z1109 85),(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨⟨(R Z481 u12 12),Z4042,(R Z481 u12 12),(R Z481 u12 12)⟩,(R Z1362 u28 28),Z2346,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z710,Z4145,Z710,Z710⟩,Z1599,Z2437,Z3569⟩,⟨Z922,(R u101 Z1891 101),Z2677,Z3830⟩⟩,⟨⟨⟨Z287,(R Z3981 u20 20),Z287,Z287⟩,(R u85 Z1156 85),(R Z2165 u108 108),(R u121 Z2976 121)⟩,⟨⟨Z510,Z4062,Z510,Z510⟩,(R u76 Z1430 76),Z2371,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z753,Z4167,Z753,Z753⟩,(R u37 (R u1 Z1678 1) 37),(R Z2486 u108 108),Z3620⟩,⟨Z969,(R u101 Z1933 101),(R u101 (R u85 Z2745 85) 101),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,Z982,(R u101 Z1938 101),(R u56 Z2766 56)⟩,⟨⟨(R Z298 u69 69),Z3986,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1167 85),(R u44 Z2174 44),(R u121 Z2981 121)⟩,⟨⟨Z530,Z4083,Z530,Z530⟩,(R Z1442 u96 96),Z2376,Z3319⟩,⟨(R Z771 u75 75),Z1712,Z2541,Z3663⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3908,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1038,(R u101 Z1988 101),(R u56 Z2814 56)⟩,⟨⟨Z377,Z4008,Z377,Z377⟩,(R u57 Z1239 57),(R u44 (R (R Z2245 u12 12) u36 36) 44),(R u57 Z3117 57)⟩,⟨⟨Z621,Z4102,Z621,Z621⟩,Z1545,Z2398,Z3408⟩,⟨(R u32 Z797 32),(R Z1787 u36 36),Z2590,Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3950,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1077 21),Z2046,(R u56 Z2872 56)⟩,⟨⟨(R u65 Z440 65),(R Z4028 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1313 u30 30) u58 58),Z2329,Z3200⟩,⟨⟨Z684,Z4131,Z684,Z684⟩,(R u32 Z1563 32),Z2424,Z3505⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1860 100),(R Z2642 u123 123),Z3786⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3968,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1129,Z2117,(R u121 Z2934 121)⟩,⟨⟨Z492,Z4048,Z492,Z492⟩,(R Z1367 u59 59),Z2356,Z3247⟩,⟨⟨Z719,Z4151,Z719,Z719⟩,(R Z1604 u96 96),Z2464,Z3577⟩,⟨Z929,(R u101 Z1901 101),Z2688,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1019,Z1957,Z2771⟩,⟨⟨(R Z323 u5 5),Z3995,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1171 85),Z2188,Z3089⟩,⟨⟨(R u76 Z602 76),Z4087,(R u76 Z602 76),(R u76 Z602 76)⟩,(R u85 Z1481 85),Z2381,Z3325⟩,⟨(R Z775 u75 75),(R u100 Z1750 100),(R Z2562 u58 58),Z3670⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3913,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1998 101),Z2832⟩,⟨⟨Z399,Z4014,Z399,Z399⟩,(R u57 Z1251 57),(R u37 Z2278 37),(R u121 Z3138 121)⟩,⟨⟨Z647,Z4117,Z647,Z647⟩,(R Z1549 u96 96),Z2402,Z3449⟩,⟨(R u76 Z808 76),(R u100 Z1799 100),Z2594,Z3759⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3954,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1086 21),(R u100 Z2055 100),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z455 u75 75),(R Z4033 u20 20),(R Z455 u75 75),(R Z455 u75 75)⟩,Z1335,Z2339,Z3207⟩,⟨⟨(R Z697 u30 30),Z4135,(R Z697 u30 30),(R Z697 u30 30)⟩,Z1572,Z2428,Z3524⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1867 100),Z2647,Z3816⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3973,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1140 21),(R u44 Z2132 44),(R u121 Z2942 121)⟩,⟨⟨(R u76 Z498 76),Z4054,(R u76 Z498 76),(R u76 Z498 76)⟩,(R (R Z1392 u75 75) u123 123),Z2362,(R Z3262 u123 123)⟩,⟨⟨Z724,Z4157,Z724,Z724⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2471,Z3613⟩,⟨Z936,(R u37 Z1907 37),Z2700,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3898,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1024,(R u37 Z1961 37),Z2798⟩,⟨⟨Z334,Z3999,Z334,Z334⟩,(R u32 Z1196 32),(R (R (R Z2219 u75 75) u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R u76 (R Z612 u75 75) 76),Z4092,(R u76 (R Z612 u75 75) 76),(R u76 (R Z612 u75 75) 76)⟩,(R u85 Z1490 85),Z2386,Z3333⟩,⟨(R u32 Z780 32),(R u100 Z1754 100),Z2570,Z3710⟩⟩,⟨⟨⟨Z88,Z3940,Z88,Z88⟩,(R u85 Z1064 85),Z2011,Z2852⟩,⟨⟨Z403,(R Z4018 u20 20),Z403,Z403⟩,(R u121 Z1274 121),(R u101 Z2304 101),Z3155⟩,⟨⟨Z657,Z4122,Z657,Z657⟩,(R u32 Z1554 32),Z2413,Z3458⟩,⟨(R u76 Z816 76),Z1810,Z2617,Z3764⟩⟩,⟨⟨⟨Z173,Z3959,Z173,Z173⟩,(R u85 Z1106 85),Z2086,(R u57 Z2924 57)⟩,⟨⟨Z476,Z4039,Z476,Z476⟩,Z1339,Z2343,Z3211⟩,⟨⟨Z705,Z4140,Z705,Z705⟩,Z1596,Z2433,Z3564⟩,⟨(R Z904 u20 20),(R u37 (R Z1888 u5 5) 37),(R u56 Z2658 56),Z3827⟩⟩,⟨⟨⟨Z262,Z3978,Z262,Z262⟩,(R u21 Z1144 21),Z2152,(R u121 Z2973 121)⟩,⟨⟨Z503,Z4058,Z503,Z503⟩,Z1424,Z2368,Z3296⟩,⟨⟨Z747,Z4161,Z747,Z747⟩,(R u37 (R u1 Z1666 1) 37),(R Z2482 u108 108),Z3617⟩,⟨(R Z959 u20 20),(R u37 Z1912 37),(R u37 (R u21 Z2720 21) 37),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3902,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1033,(R u37 Z1974 37),Z2806⟩,⟨⟨(R Z349 u69 69),Z4003,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1220,(R u44 Z2224 44),Z3105⟩,⟨⟨(R (R u76 (R Z616 u75 75) 76) u108 108),Z4098,(R (R u76 (R Z616 u75 75) 76) u108 108),(R (R u76 (R Z616 u75 75) 76) u108 108)⟩,Z1533,Z2390,Z3351⟩,⟨(R u32 Z787 32),Z1763,Z2583,Z3722⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3944,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1069 85),(R u56 Z2031 56),(R u56 Z2863 56)⟩,⟨⟨(R u1 Z411 1),(R Z4024 u20 20),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1288,(R u101 Z2317 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z669 u69 69),Z4126,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u32 Z1559 32),Z2417,Z3491⟩,⟨Z830,(R u100 Z1847 100),Z2626,Z3780⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z3963 u20 20),(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1110 85),(R u121 Z2102 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u76 Z486 76),Z4043,(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R Z1363 u28 28) u59 59),Z2347,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z713,Z4146,Z713,Z713⟩,(R Z1600 u96 96),(R u44 Z2440 44),Z3570⟩,⟨Z923,(R u101 Z1894 101),(R u100 Z2681 100),Z3832⟩⟩,⟨⟨⟨Z288,(R Z3982 u20 20),Z288,Z288⟩,(R u85 Z1157 85),(R Z2166 u108 108),(R u121 Z2977 121)⟩,⟨⟨Z524,Z4063,Z524,Z524⟩,(R u76 Z1434 76),Z2372,(R (R Z3315 u96 96) u120 120)⟩,⟨Z754,(R u101 (R u65 Z1692 65) 101),(R Z2487 u108 108),Z3644⟩,⟨Z970,(R u101 Z1934 101),(R u101 (R u85 Z2746 85) 101),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,Z983,(R u101 Z1939 101),(R u56 Z2767 56)⟩,⟨⟨Z300,Z3990,Z300,Z300⟩,(R u85 Z1168 85),(R u44 Z2175 44),(R u121 Z2982 121)⟩,⟨⟨Z531,Z4084,Z531,Z531⟩,(R u21 Z1461 21),Z2377,Z3321⟩,⟨(R Z772 u75 75),Z1729,Z2548,Z3665⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3909,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1039,(R u101 Z1995 101),(R u56 Z2815 56)⟩,⟨⟨Z378,Z4011,Z378,Z378⟩,(R u57 Z1242 57),(R u44 (R (R Z2247 u12 12) u36 36) 44),(R u57 Z3118 57)⟩,⟨⟨Z622,Z4114,Z622,Z622⟩,Z1546,Z2399,Z3412⟩,⟨(R u76 Z804 76),(R u100 Z1796 100),Z2591,Z3746⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3951,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1080 21),(R u100 Z2048 100),(R u56 Z2875 56)⟩,⟨⟨(R u65 Z441 65),(R Z4029 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2330,Z3204⟩,⟨⟨Z689,Z4132,Z689,Z689⟩,Z1566,Z2425,Z3517⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1863 100),(R Z2644 u123 123),Z3787⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3970,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1130 21),(R u44 Z2119 44),(R u121 Z2939 121)⟩,⟨⟨Z495,Z4049,Z495,Z495⟩,(R Z1389 u123 123),Z2358,(R Z3258 u123 123)⟩,⟨⟨Z720,Z4152,Z720,Z720⟩,(R u32 (R (R Z1627 u28 28) u30 30) 32),Z2465,Z3578⟩,⟨Z930,(R u101 (R Z1904 u69 69) 101),(R u100 Z2689 100),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1020,Z1958,Z2778⟩,⟨⟨Z331,Z3996,Z331,Z331⟩,Z1182,(R Z2196 u59 59),Z3091⟩,⟨⟨(R u76 Z603 76),Z4088,(R u76 Z603 76),(R u76 Z603 76)⟩,(R u85 Z1484 85),Z2382,Z3327⟩,⟨(R Z776 u75 75),(R u100 Z1751 100),(R Z2563 u58 58),Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3915,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1060 85),(R u101 Z1999 101),Z2849⟩,⟨⟨Z400,Z4015,Z400,Z400⟩,(R u121 Z1265 121),(R u37 Z2287 37),(R u121 Z3143 121)⟩,⟨⟨Z648,Z4118,Z648,Z648⟩,(R Z1550 u96 96),Z2409,Z3452⟩,⟨(R u76 Z810 76),(R u100 Z1800 100),Z2601,Z3761⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3955,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1103 85),(R Z2061 u120 120),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z459,Z4034,Z459,Z459⟩,Z1336,Z2340,Z3208⟩,⟨⟨Z698,Z4136,Z698,Z698⟩,Z1591,Z2430,Z3525⟩,⟨Z883,(R (R u100 Z1868 100) u108 108),(R u56 Z2648 56),Z3823⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3974,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u21 Z1141 21),Z2135,(R u121 Z2943 121)⟩,⟨⟨(R u76 Z499 76),Z4055,(R u76 Z499 76),(R u76 Z499 76)⟩,(R (R Z1393 u75 75) u123 123),Z2365,(R Z3263 u123 123)⟩,⟨⟨Z728,Z4158,Z728,Z728⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2476,Z3614⟩,⟨Z954,(R u37 Z1908 37),(R u37 (R u21 Z2710 21) 37),Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3899,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1026,(R u37 Z1969 37),Z2799⟩,⟨⟨Z335,Z4000,Z335,Z335⟩,(R u56 (R u32 Z1197 32) 56),(R (R (R Z2220 u75 75) u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u108 108),Z4093,(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,(R u85 Z1493 85),Z2387,Z3337⟩,⟨Z781,Z1755,Z2573,Z3713⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3941,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1065 85),(R u56 Z2019 56),(R Z2853 u120 120)⟩,⟨⟨Z404,(R Z4020 u20 20),Z404,Z404⟩,(R u121 Z1277 121),(R u101 Z2310 101),Z3158⟩,⟨⟨(R Z665 u69 69),Z4123,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u32 Z1556 32),Z2414,Z3460⟩,⟨Z818,Z1811,(R Z2618 u59 59),Z3775⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3960,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1107 85),(R u121 Z2093 121),(R u57 Z2925 57)⟩,⟨⟨Z478,Z4040,Z478,Z478⟩,Z1340,Z2344,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z707,Z4141,Z707,Z707⟩,Z1597,Z2434,Z3566⟩,⟨(R Z906 u20 20),(R u101 Z1889 101),Z2675,Z3828⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3979,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1145 21),Z2161,(R u121 Z2974 121)⟩,⟨⟨Z504,Z4059,Z504,Z504⟩,(R u76 Z1428 76),Z2369,Z3302⟩,⟨⟨Z748,Z4165,Z748,Z748⟩,(R u37 (R u1 Z1672 1) 37),(R Z2483 u108 108),Z3618⟩,⟨Z967,(R u37 Z1913 37),(R u101 (R u85 Z2736 85) 101),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3904,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1034,(R u101 Z1985 101),(R u56 Z2811 56)⟩,⟨⟨(R Z350 u69 69),Z4004,(R Z350 u69 69),(R Z350 u69 69)⟩,(R (R Z1230 u96 96) u120 120),(R u44 Z2226 44),(R u57 Z3106 57)⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4099,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,Z1536,Z2391,Z3378⟩,⟨(R u32 Z791 32),Z1765,Z2586,Z3724⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3945,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1073 85),(R Z2033 u36 36),(R u56 Z2865 56)⟩,⟨⟨(R u1 Z415 1),(R Z4025 u20 20),(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u101 Z2320 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z670 u69 69),Z4127,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u32 Z1560 32),Z2418,Z3495⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1848 100),Z2630,Z3782⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3964,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1111 85),(R u121 Z2106 121),(R u121 Z2931 121)⟩,⟨⟨(R u76 Z488 76),Z4044,(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R Z1364 u28 28) u59 59),Z2348,Z3239⟩,⟨⟨Z715,Z4147,Z715,Z715⟩,(R Z1601 u96 96),(R u44 Z2442 44),Z3572⟩,⟨Z924,(R u101 Z1895 101),Z2682,Z3833⟩⟩,⟨⟨⟨Z289,Z3983,Z289,Z289⟩,(R u85 Z1158 85),(R Z2167 u108 108),(R u121 Z2978 121)⟩,⟨⟨Z525,Z4064,Z525,Z525⟩,Z1435,Z2373,(R (R Z3316 u96 96) u120 120)⟩,⟨Z759,(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),Z3645⟩,⟨Z971,(R u101 Z1935 101),Z2753,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,Z985,(R u101 Z1940 101),(R u56 Z2768 56)⟩,⟨⟨Z308,Z3991,Z308,Z308⟩,(R u85 Z1169 85),(R u44 Z2177 44),Z3052⟩,⟨⟨Z532,Z4085,Z532,Z532⟩,(R Z1470 u30 30),Z2378,Z3322⟩,⟨(R Z773 u75 75),Z1732,Z2554,Z3666⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3910,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1040,(R u101 Z1996 101),Z2823⟩,⟨⟨Z379,Z4012,Z379,Z379⟩,(R u57 Z1245 57),(R u44 (R (R Z2248 u12 12) u36 36) 44),(R u121 Z3132 121)⟩,⟨⟨(R Z643 u5 5),Z4115,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1547 u96 96),Z2400,Z3427⟩,⟨Z805,(R u100 Z1797 100),Z2592,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3952,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1082 21),(R u100 Z2050 100),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u65 Z449 65),(R Z4031 u20 20),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1326,Z2332,Z3205⟩,⟨⟨(R Z694 u30 30),Z4133,(R Z694 u30 30),(R Z694 u30 30)⟩,Z1569,Z2426,Z3519⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u100 Z1865 100) u108 108),(R Z2645 u123 123),Z3789⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3971,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1131 21),(R u44 Z2128 44),(R u121 Z2940 121)⟩,⟨⟨(R u76 Z496 76),Z4051,(R u76 Z496 76),(R u76 Z496 76)⟩,(R (R Z1390 u75 75) u123 123),Z2359,(R Z3259 u123 123)⟩,⟨⟨Z721,Z4153,Z721,Z721⟩,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2469,Z3579⟩,⟨Z932,Z1905,(R u100 Z2693 100),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3896,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1021,(R u37 Z1959 37),Z2796⟩,⟨⟨Z332,Z3997,Z332,Z332⟩,(R u32 Z1190 32),Z2207,Z3096⟩,⟨⟨(R u76 Z605 76),Z4089,(R u76 Z605 76),(R u76 Z605 76)⟩,(R u85 Z1487 85),Z2383,Z3328⟩,⟨Z777,(R u100 Z1752 100),(R Z2565 u58 58),Z3703⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3916,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1061 85),(R u101 Z2000 101),Z2850⟩,⟨⟨Z401,Z4016,Z401,Z401⟩,(R u121 Z1268 121),(R u37 Z2290 37),(R u121 Z3144 121)⟩,⟨⟨Z651,Z4119,Z651,Z651⟩,(R Z1552 u96 96),Z2411,Z3454⟩,⟨Z812,(R u100 Z1801 100),(R Z2615 u59 59),Z3762⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3956,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,(R u85 Z1104 85),(R u57 Z2067 57),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z465,Z4036,Z465,Z465⟩,Z1337,Z2341,Z3209⟩,⟨⟨Z700,Z4138,Z700,Z700⟩,Z1592,Z2431,Z3540⟩,⟨Z901,(R (R u100 Z1869 100) u108 108),Z2649,Z3825⟩⟩,⟨⟨⟨Z247,Z3975,Z247,Z247⟩,(R u21 Z1142 21),(R Z2142 u58 58),(R u121 Z2944 121)⟩,⟨⟨(R u76 Z500 76),Z4056,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1422,Z2366,Z3291⟩,⟨⟨Z731,Z4159,Z731,Z731⟩,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2477,Z3615⟩,⟨Z956,(R u37 Z1910 37),(R u37 (R u21 Z2716 21) 37),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3900 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1029,(R u37 Z1971 37),(R Z2802 u120 120)⟩,⟨⟨Z343,Z4001,Z343,Z343⟩,(R u56 (R u32 Z1202 32) 56),(R (R (R Z2221 u75 75) u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R (R u76 (R Z614 u75 75) 76) u108 108),Z4094,(R (R u76 (R Z614 u75 75) 76) u108 108),(R (R u76 (R Z614 u75 75) 76) u108 108)⟩,Z1496,Z2388,Z3339⟩,⟨(R u32 Z785 32),Z1757,Z2574,Z3716⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3942,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1066 85),(R u56 Z2025 56),(R Z2855 u120 120)⟩,⟨⟨Z405,(R Z4021 u20 20),Z405,Z405⟩,(R u121 Z1280 121),(R u101 Z2311 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z666 u69 69),Z4124,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u32 Z1557 32),Z2415,Z3467⟩,⟨(R u76 Z821 76),Z1817,(R Z2619 u59 59),Z3776⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3961,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1108 85),(R u121 Z2096 121),(R u57 Z2927 57)⟩,⟨⟨Z479,Z4041,Z479,Z479⟩,Z1341,Z2345,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z709,Z4143,Z709,Z709⟩,Z1598,Z2435,Z3568⟩,⟨Z920,(R u101 Z1890 101),(R u100 Z2676 100),Z3829⟩⟩,⟨⟨⟨Z284,Z3980,Z284,Z284⟩,Z1154,(R Z2164 u108 108),(R u121 Z2975 121)⟩,⟨⟨Z505,Z4060,Z505,Z505⟩,Z1429,Z2370,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z749,Z4166,Z749,Z749⟩,(R u37 (R u1 Z1677 1) 37),(R Z2484 u108 108),Z3619⟩,⟨Z968,(R u101 Z1932 101),(R u101 (R u85 Z2742 85) 101),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3905,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1036,(R u101 Z1986 101),(R u56 Z2812 56)⟩,⟨⟨(R Z352 u69 69),Z4006,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1232 u96 96) u120 120),(R u44 Z2229 44),(R u57 Z3111 57)⟩,⟨⟨Z618,Z4100,Z618,Z618⟩,Z1543,Z2392,Z3385⟩,⟨Z792,Z1782,Z2588,Z3725⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3947,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z2042 100),(R u56 Z2866 56)⟩,⟨⟨Z429,(R Z4026 u20 20),Z429,Z429⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u101 Z2322 101),Z3198⟩,⟨⟨Z671,Z4128,Z671,Z671⟩,(R u32 Z1561 32),Z2420,Z3500⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1854 100),Z2639,Z3783⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3965,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1112 85),(R u121 Z2109 121),(R u121 Z2932 121)⟩,⟨⟨(R u76 Z489 76),Z4045,(R u76 Z489 76),(R u76 Z489 76)⟩,(R (R Z1365 u28 28) u59 59),Z2349,Z3245⟩,⟨⟨Z717,Z4148,Z717,Z717⟩,(R Z1602 u96 96),(R u44 Z2448 44),Z3574⟩,⟨Z925,(R u101 Z1896 101),(R u100 Z2683 100),Z3835⟩⟩,⟨⟨⟨Z291,Z3984,Z291,Z291⟩,(R u85 Z1159 85),(R Z2169 u108 108),(R u121 Z2979 121)⟩,⟨⟨Z528,Z4081,Z528,Z528⟩,(R u76 Z1436 76),Z2374,Z3317⟩,⟨Z760,(R u101 (R u65 Z1703 65) 101),(R u121 Z2516 121),Z3649⟩,⟨Z972,(R u101 Z1936 101),(R u56 Z2764 56),Z3878⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
